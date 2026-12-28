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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 0x810108044012) (lf 3441023) (lf 0x810108044012) (lf 0x810108044012)) (lf 11879686309) (lf 1679437) (lf 69826572574767)) (node (node (lf 30238650343447) (lf 0x6b03500ac054) (lf 30238650343447) (lf 30238650343447)) (lf 12416639143) (lf 0x6e83641aa0c5) (lf 0xbf01fc0dc05e)) (node (lf 14832345237) (lf 68723570810925) (lf 68725718556701) (lf 3178789)) (node (lf 56628540203047) (lf 56629748359235) (lf 0x7883a41ce0a9) (lf 3408215))) (node (node (node (lf 1679533) (lf 0x7e02600f8018) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 14832738501) (lf 0x17003881b80a0030)) (node (node (lf 0xd605b026012e092) (lf 0x7f03580fc056) (lf 0xd605b026012e092) (lf 0xd605b026012e092)) (lf 8120639543) (lf 0x15602f015c0a4016) (lf 0x8083f81f00f0)) (node (lf 10805829783) (lf 4228309039) (lf 69825364451415) (lf 3457325)) (node (lf 26940786663461) (lf 0x73835c19e0c7) (lf 61030076801067) (lf 3424613))) (node (node (node (lf 10403094675) (lf 0x6402d0090034) (lf 10403094675) (lf 10403094675)) (lf 0x26007001880b8058028) (lf 13893198023) (lf 25233924152)) (node (node (lf 0x1b00b80500264128088) (lf 0x7803a80e006a) (lf 0x1b00b80500264128088) (lf 0x1b00b80500264128088)) (lf 0x5c82dc152099) (lf 0x7c83641ae099) (lf 3383707)) (node (lf 1335331) (lf 0x14001f00f0060020) (lf 0xfe06f836819c09e) (lf 3391803)) (node (lf 0x1d00b805802a414c0a4) (lf 0x68832418e089) (lf 8389501035) (lf 3342703))) (node (node (node (lf 0x22805401a007002a012) (lf 0x7302d80cc036) (lf 0x22805401a007002a012) (lf 0x22805401a007002a012)) (lf 0x13401e00e006a014) (lf 6107619411) (lf 0xbe01f40d805c)) (node (lf 4093878299) (lf 0x9d00f805401a) (lf 0x2b405e02e016c0a404a) (lf 3178773)) (node (lf 3557138469) (lf 5167947843) (lf 0xb20188088024) (lf 3424585)) (node (lf 0x7502b81560a2) (lf 0x1d00d80680324188088) (lf 0x7e83b41d60ad) (lf 3449251)))) (node (node (node (node (lf 13020446866) (lf 92369177608216) (lf 13020446866) (lf 13020446866)) (lf 15906218149) (lf 6241787981) (lf 69826438324303)) (node (node (lf 47832447049751) (lf 0x7503500d4054) (lf 47832447049751) (lf 47832447049751)) (lf 0x5c82dc14e097) (lf 0x6e03601aa0c4) (lf 0x8083fc1be0bf)) (node (lf 2214846491) (lf 0x7e02f41680ac) (lf 0x6e836c1aa0cd) (lf 3211559)) (node (lf 96218610196643) (lf 56630687883331) (lf 0x7c83c41d20c9) (lf 3539287))) (node (node (node (lf 1695903) (lf 0x6402a0090028) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 1695823) (lf 0x8083c41da0b1)) (node (node (lf 18143619751945) (lf 0x7f03680fc05a) (lf 18143619751945) (lf 18143619751945)) (lf 3825639465) (lf 0x6f83641ae0c7) (lf 3195139)) (node (lf 12819095707) (lf 8523341855) (lf 69825364418639) (lf 3391797)) (node (lf 0x25003801800a404c008) (lf 0xe606b033818e0c2) (lf 0x2d406c035818809402a) (lf 3359079))) (node (node (node (lf 1269907) (lf 1474612) (lf 1269907) (lf 1269907)) (lf 0x7882c415a0a9) (lf 1712209) (lf 25233924152)) (node (node (lf 6107160603) (lf 0x7c03c00f0070) (lf 6107160603) (lf 6107160603)) (lf 0x7c82e416a0a9) (lf 0x7c8364192099) (lf 3244301)) (node (lf 11208532131) (lf 4765294659) (lf 811075) (lf 3375425)) (node (lf 0x1d00b805802a4148088) (lf 0x6c83441920c5) (lf 68726792478765) (lf 3457393))) (node (node (node (lf 0x6a827412a093) (lf 0x7e02d80f8036) (lf 0x6a827412a093) (lf 0x6a827412a093)) (lf 12416622741) (lf 6107586579) (lf 0x17c03e81b00b803c)) (node (lf 6241394717) (lf 499741) (lf 0x6f03701b60ca) (lf 3277079)) (node (lf 99517413531813) (lf 5704884293) (lf 61029808365639) (lf 3342667)) (node (lf 4094009387) (lf 0x29405a0270130096042) (lf 0xfc07803b41d40ac) (lf 3187075)))) (node (node (node (node (lf 11275534473) (lf 0x6a02600a8018) (lf 11275534473) (lf 11275534473)) (lf 3288719403) (lf 7315628109) (lf 0x5b80e006f035019809c02e)) (node (node (lf 0x5b827c132097) (lf 0x7f03500fc054) (lf 0x5b827c132097) (lf 0x5b827c132097)) (lf 0xbe05c02dc14c096) (lf 0x6e0354188094) (lf 0x8003fc1bc0be)) (node (lf 2080595991) (lf 516143) (lf 0x7e83741b609d) (lf 3408169)) (node (lf 0x7382dc1520a7) (lf 0x28c06602b013808e042) (lf 0xf807803a41cc0c8) (lf 3490139))) (node (node (node (lf 1543675923) (lf 1376296) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 5302214727) (lf 0x10007883b01d00b0)) (node (node (lf 0x5c826412e095) (lf 2031736) (lf 0x5c826412e095) (lf 0x5c826412e095)) (lf 66524279119913) (lf 0x6c035c18c096) (lf 3293443)) (node (lf 14966841503) (lf 0x7f82fc16e09f) (lf 0x6f836c1ae0cf) (lf 3522869)) (node (lf 0x5c82c41520a7) (lf 0x148028012408c044) (lf 0x7603ac1940aa) (lf 3539303))) (node (node (node (lf 46731190509587) (lf 0x7c02d00f0034) (lf 46731190509587) (lf 46731190509587)) (lf 1499317) (lf 0x150038014409c04c) (lf 0x7c83a41b20b9)) (node (node (lf 0x6d8274136093) (lf 0x7f03e00fc078) (lf 0x6d8274136093) (lf 0x6d8274136093)) (lf 0xf805c82d81680a8) (lf 0xf806c8358190098) (lf 3162383)) (node (lf 1368227) (lf 13356277955) (lf 6913024035) (lf 3547567)) (node (lf 7181000739) (lf 0x6c832418a089) (lf 68727060930605) (lf 3424627))) (node (node (node (lf 0x6a82d4132095) (lf 0x6d03200b4048) (lf 0x6a82d4132095) (lf 0x6a82d4132095)) (lf 0x5e82d414a095) (lf 51132995624981) (lf 0x8083f41ba0bd)) (node (lf 10805813403) (lf 8389107765) (lf 0x6f036c19409a) (lf 3162395)) (node (lf 1368103) (lf 0x6a83341920c5) (lf 0x74839c18e0a7) (lf 3342675)) (node (lf 4094009381) (lf 0x75836c19a0cb) (lf 62129856929895) (lf 3416479)))) (node (node (node (node (lf 630829) (lf 0x7302600cc018) (lf 630829) (lf 630829)) (lf 3154468903) (lf 15906480331) (lf 62129856946225)) (node (node (lf 0x6b82dc12e093) (lf 0x7503580d4056) (lf 0x6b82dc12e093) (lf 0x6b82dc12e093)) (lf 31339772813337) (lf 52232641470487) (lf 0x8083fc1f20f1)) (node (lf 6375596055) (lf 4228309023) (lf 0xfc06e836819809c) (lf 3195179)) (node (lf 0x7382dc15e0a7) (lf 0x73833c1920c7) (lf 0xf807803a41900a8) (lf 3342687))) (node (node (node (lf 5570224147) (lf 0x7c02a00f0028) (lf 5570224147) (lf 5570224147)) (lf 7583703087) (lf 7449862223) (lf 811091)) (node (node (lf 0x1b00a004c8258128088) (lf 0x7803980e0066) (lf 0x1b00a004c8258128088) (lf 0x1b00a004c8258128088)) (lf 8120639513) (lf 0x7c83641ae0d5) (lf 3449251)) (node (lf 0x1200108078038018) (lf 0x7f02fc15c09e) (lf 0x7f837c1b609f) (lf 3473719)) (node (lf 97318121808009) (lf 0x6c832418e0c5) (lf 7584194667) (lf 3178861))) (node (node (node (lf 46732801155093) (lf 0x6a02d80a8036) (lf 46732801155093) (lf 46732801155093)) (lf 1499283) (lf 5839167571) (lf 0x7c83a01b00b8)) (node (lf 0x6d0278136092) (lf 0x13a01f00f005401a) (lf 52233044189259) (lf 3293455)) (node (lf 3557072931) (lf 1613893) (lf 7315677221) (lf 3211591)) (node (lf 0x7582b41560a3) (lf 0x1b00d00648318188088) (lf 0x7e83c41da0eb) (lf 3252619))) (node (node (node (lf 0xd405a027012a092) (lf 0x7803200e0048) (lf 0xd405a027012a092) (lf 0xd405a027012a092)) (lf 0x13601f00e006e026) (lf 0x15402e01540a4014) (lf 0x8003f41b80bc)) (node (lf 10805813397) (lf 4094074909) (lf 51133398294557) (lf 3408159)) (node (lf 56628003282983) (lf 0x6a033018a0c2) (lf 0x74039c18c0a6) (lf 3473749)) (node (lf 11879686315) (lf 0x75836c1960c3) (lf 69826572574823) (lf 3539325))))) (node (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 5167996997) (lf 69826438324327)) (node (node (lf 47830836387863) (lf 0x6d03500b4054) (lf 47830836387863) (lf 47830836387863)) (lf 12416639127) (lf 0x6e83641aa095) (lf 0xbf01fc0dc03e)) (node (lf 14832607389) (lf 0x7e82f416a0ad) (lf 0x2b805d02d015009801c) (lf 3195173)) (node (lf 0x24c03601700a004e022) (lf 47834058006599) (lf 0x7c83a41ce0c9) (lf 3424599))) (node (node (node (lf 13691617436) (lf 0x7f02600fc018) (lf 13691617436) (lf 13691617436)) (lf 7449600047) (lf 15906480325) (lf 0x17003881b00a0030)) (node (node (lf 0xd605b027812e092) (lf 1785946) (lf 0xd605b027812e092) (lf 0xd605b027812e092)) (lf 31339772715033) (lf 0x15602b814808c016) (lf 0x8083f01f00f0)) (node (lf 12819112095) (lf 4228309023) (lf 52232909938719) (lf 3440943)) (node (lf 22542605918217) (lf 0xd6067032018e0c2) (lf 0x2d406e03601ac0c404a) (lf 3457381))) (node (node (node (lf 1220755) (lf 0x6a02d00a8034) (lf 1220755) (lf 1220755)) (lf 97318524526761) (lf 14966972619) (lf 25233924152)) (node (node (lf 1269787) (lf 0x7c03a80f006a) (lf 1269787) (lf 1269787)) (lf 0x7c82e416e0a9) (lf 0x7c83641aa0c9) (lf 3211529)) (node (lf 2617548835) (lf 0x14001f00e0060020) (lf 0xfe06f835819c09e) (lf 3440955)) (node (lf 0x1d00b00548298148088) (lf 0x7483641920c7) (lf 7315742797) (lf 3375473))) (node (node (node (lf 99516071190675) (lf 0x7502d80d4036) (lf 99516071190675) (lf 99516071190675)) (lf 0x13401c00d4048014) (lf 5839151171) (lf 0xbe01f40d803c)) (node (lf 6241361947) (lf 1548349) (lf 0x2b405e02e016c0a401a) (lf 3227925)) (node (lf 0x24803401600a004a022) (lf 5704818755) (lf 0x1640360188088024) (lf 3457353)) (node (lf 1417261) (lf 1663051) (lf 0x7e83c41da0cd) (lf 3473785)))) (node (node (node (node (lf 40134926082057) (lf 98966247473176) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 7315529805) (lf 69826438324271)) (node (node (lf 0x22c03600f006002e012) (lf 0x7803500e0054) (lf 0x22c03600f006002e012) (lf 0x22c03600f006002e012)) (lf 12819292311) (lf 0xdc06c0354188094) (lf 17181958366)) (node (lf 2214846487) (lf 0x7e02f416809c) (lf 0x7e83741b60d5) (lf 3227943)) (node (lf 0x7382a414e0a3) (lf 56630687948871) (lf 0x7c83c41d20a9) (lf 3359067))) (node (node (node (lf 1695919) (lf 0x6a02a00a8028) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 5436465223) (lf 0x8083c41d20d1)) (node (node (lf 0x23003800c8058028008) (lf 1884262) (lf 0x23003800c8058028008) (lf 0x23003800c8058028008)) (lf 3825639449) (lf 0x6f83641ae097) (lf 3219847)) (node (lf 14966579355) (lf 69823216672815) (lf 69825364418591) (lf 3424565)) (node (lf 0x25003801800a4048008) (lf 1646665) (lf 0x2d406e035818809402a) (lf 3408231))) (node (node (node (lf 1220629) (lf 0x7302d00cc034) (lf 1220629) (lf 1220629)) (lf 97318457409704) (lf 62127843434569) (lf 0x8083e41d20d9)) (node (node (lf 6107127827) (lf 0x7e03c00f8070) (lf 6107127827) (lf 6107127827)) (lf 0x7c82e416a099) (lf 0xf806c83581a80c8) (lf 3260685)) (node (lf 11476967587) (lf 5033730115) (lf 811043) (lf 3408193)) (node (lf 1400875) (lf 0x7483441920c5) (lf 8389533805) (lf 3482023))) (node (node (node (lf 0x6a82d412a093) (lf 0x7f02d80fc036) (lf 0x6a82d412a093) (lf 0x6a82d412a093)) (lf 12685058197) (lf 0x5480b405602a014c084012) (lf 0x17c03e81b00b803c)) (node (lf 4093878293) (lf 1024061) (lf 0x6f03701b609a) (lf 3375385)) (node (lf 94569275629730) (lf 0x288054026012008a042) (lf 0x166037019c0c4046) (lf 3178833)) (node (lf 7315234859) (lf 0x29406a0270130096042) (lf 0xf007683a81980ac) (lf 3219847)))) (node (node (node (node (lf 13423018121) (lf 0x6b02600ac018) (lf 13423018121) (lf 13423018121)) (lf 3288719399) (lf 14027432139) (lf 0x5b80fc06f035019809c02e)) (node (node (lf 0x6b827c132097) (lf 0x6d03580b4056) (lf 0x6b827c132097) (lf 0x6b827c132097)) (lf 1515577) (lf 0xdc06c0354188094) (lf 17114579134)) (node (lf 4228112411) (lf 516127) (lf 0x7e83741aa0cd) (lf 3457321)) (node (lf 0x5b82bc14e0a3) (lf 0x6b832418e0c3) (lf 0xf807803a41cc0a8) (lf 3277149))) (node (node (node (lf 1812111379) (lf 0x7302a00cc028) (lf 1812111379) (lf 1812111379)) (lf 0xbe05802bc1540a6) (lf 7449731147) (lf 0xf107603a01a00b0)) (node (node (lf 0x5c826412e089) (lf 2064508) (lf 0x5c826412e089) (lf 0x5c826412e089)) (lf 66524279119897) (lf 0xde06c035c18c096) (lf 3326211)) (node (lf 0x1bc0be050027c134096) (lf 0x5f82d815c09e) (lf 0x7f837c1b60d7) (lf 3359031)) (node (lf 0x5c82a414e089) (lf 0x1480248118088008) (lf 0x7603ac1940aa) (lf 3359083))) (node (node (node (lf 46732801122323) (lf 0x7e02d00f8034) (lf 46732801122323) (lf 46732801122323)) (lf 1482915) (lf 0x78834419a0c9) (lf 0x8003e41d00d8)) (node (node (lf 0x6d827c136093) (lf 0x7f03f00fc07c) (lf 0x6d827c136093) (lf 0x6d827c136093)) (lf 0xf805c82d8168098) (lf 0xf806c8350190098) (lf 3211535)) (node (lf 1400995) (lf 13624713411) (lf 7181459523) (lf 3195205)) (node (lf 0x25406a01700b0056022) (lf 0x74832418a089) (lf 8389501005) (lf 3473779))) (node (node (node (lf 0x6a82d413a095) (lf 1638472) (lf 0x6a82d413a095) (lf 0x6a82d413a095)) (lf 0xbc05c02d4148094) (lf 46734814781461) (lf 0x7e83b41ba0bd)) (node (lf 10537361557) (lf 8389107757) (lf 1810525) (lf 3195163)) (node (lf 30239321546787) (lf 0xd4066032018a0c2) (lf 15571148998) (lf 3375445)) (node (lf 7315234853) (lf 0x6d833c1960c3) (lf 69826572574827) (lf 3441021)))) (node (node (node (node (lf 0x86013005801c) (lf 0x7502600d4018) (lf 0x86013005801c) (lf 0x86013005801c)) (lf 4228243499) (lf 14027432133) (lf 0x17003881b80d8050)) (node (node (lf 0x6b82dc13e097) (lf 0x7803580e0056) (lf 0x6b82dc13e097) (lf 0x6b82dc13e097)) (lf 66524279136309) (lf 47834326425623) (lf 0x8083f41f20f1)) (node (lf 6375858207) (lf 8523341879) (lf 0xfc06e835019809c) (lf 3244331)) (node (lf 0xb605702a014e0a2) (lf 0x73835c1920c7) (lf 1925227) (lf 3514795))) (node (node (node (lf 5570256915) (lf 0x7e02a00f8028) (lf 5570256915) (lf 5570256915)) (lf 3288703017) (lf 14027448523) (lf 24831082578)) (node (node (lf 0x1b00b8050026412c094) (lf 0x7c03980f0066) (lf 0x1b00b8050026412c094) (lf 0x1b00b8050026412c094)) (lf 66524279021593) (lf 0x6c835c1aa099) (lf 3482023)) (node (lf 10805821596) (lf 4228358193) (lf 0x7f837c1ae0cf) (lf 3506487)) (node (lf 0x7482a414a089) (lf 0x74832418e0c5) (lf 68727060930667) (lf 3309933))) (node (node (node (lf 46732801187861) (lf 0x6b02d80ac036) (lf 46732801187861) (lf 46732801187861)) (lf 0x5b02d0144092) (lf 6107603027) (lf 0x10007c83a01b00b8)) (node (lf 1286173) (lf 0x9d00f807802a) (lf 52233044189211) (lf 3326223)) (node (lf 29140078370853) (lf 42336097181763) (lf 6644342821) (lf 3227975)) (node (lf 0x7582bc1560a3) (lf 0x1d00d00648318188088) (lf 0x7883b41d60cd) (lf 3375481))) (node (node (node (lf 1237015) (lf 0x7c03200f0048) (lf 1237015) (lf 1237015)) (lf 0x13601f00e006e016) (lf 0x15402a8148088014) (lf 0x7e83b01b80bc)) (node (lf 12684894365) (lf 8389107765) (lf 68725718605901) (lf 3522847)) (node (lf 56628540153895) (lf 0x6a03301900c5) (lf 15503769766) (lf 3490133)) (node (lf 11611234469) (lf 0xda06703301960c2) (lf 62129856897103) (lf 3359103))))) (node (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 7315497035) (lf 61030076833871)) (node (node (lf 47832447000599) (lf 1736788) (lf 47832447000599) (lf 47832447000599)) (lf 0x5f82e416e0a7) (lf 0x6c835418a095) (lf 0xbf01fc0bc03e)) (node (lf 0x1b80bc0500274134094) (lf 0x7e82f416a09d) (lf 0x2b807c02e816809801c) (lf 3309861)) (node (lf 0x24c06601700a004e022) (lf 56630151028807) (lf 0x7c83a41ce0a9) (lf 3473751))) (node (node (node (lf 0x87013805c01e) (lf 98967321215016) (lf 0x87013805c01e) (lf 0x87013805c01e)) (lf 0x4b80dc03e01800bc054026) (lf 15906611405) (lf 0x8083c41da0e9)) (node (node (lf 1253401) (lf 0x7303680cc05a) (lf 1253401) (lf 1253401)) (lf 66524279136297) (lf 0x15602f015c08c016) (lf 3162371)) (node (lf 14966595743) (lf 8523341879) (lf 69825364451407) (lf 3309873)) (node (lf 0x25003801800a404c024) (lf 0xe6067032018e0c2) (lf 0x2d406e03601ac0c402a) (lf 3506533))) (node (node (node (lf 10403111059) (lf 0x6b02d00ac034) (lf 10403111059) (lf 10403111059)) (lf 0x7882c415e0ad) (lf 14966972615) (lf 25233924152)) (node (node (lf 1946378259) (lf 0x7e03a80f806a) (lf 1946378259) (lf 1946378259)) (lf 0x7c82e416e099) (lf 0x6c8354192099) (lf 3178765)) (node (lf 2885984291) (lf 0x14001e00e0060020) (lf 843875) (lf 3522875)) (node (lf 0x1d00b80548298148088) (lf 0x6c832418e089) (lf 7315742765) (lf 3408241))) (node (node (node (lf 0x6a826412a093) (lf 0x7802d80e0036) (lf 0x6a826412a093) (lf 0x6a826412a093)) (lf 0x26803c01c00d4048014) (lf 5839151123) (lf 0xbe01f40b803c)) (node (lf 2214830101) (lf 499765) (lf 0x6f83741b60cb) (lf 3277077)) (node (lf 95119098552483) (lf 5167980613) (lf 0xb201b0088024) (lf 3162443)) (node (lf 3288703019) (lf 58829979623499) (lf 0x7e83c41da0ad) (lf 3506553)))) (node (node (node (node (lf 0x8400a0030009) (lf 0x5b026006c018) (lf 0x8400a0030009) (lf 0x8400a0030009)) (lf 0x1d80bc05802b41540a4) (lf 6241755205) (lf 69826438291535)) (node (node (lf 0x22c05600f006002e012) (lf 0x7c03500f0054) (lf 0x22c05600f006002e012) (lf 0x22c05600f006002e012)) (lf 12282290327) (lf 0x6e03601aa094) (lf 17181958334)) (node (lf 4228128799) (lf 1564735) (lf 0x6e836c1aa09d) (lf 3309863)) (node (lf 0x5b82bc1520a7) (lf 0x28c056027012008e042) (lf 0x7883a41920a9) (lf 3391835))) (node (node (node (lf 13825851550) (lf 0x6b02a00ac028) (lf 13825851550) (lf 13825851550)) (lf 11745452199) (lf 6376005711) (lf 0x8083c41d20b1)) (node (node (lf 0x230038010006402c008) (lf 1917034) (lf 0x230038010006402c008) (lf 0x230038010006402c008)) (lf 8120639541) (lf 0x6f03601ae0c6) (lf 3227907)) (node (lf 12819095703) (lf 69823216672799) (lf 0x2bc05f02d015809c01e) (lf 3473717)) (node (lf 97318121824421) (lf 44535120453701) (lf 15839617226) (lf 3424615))) (node (node (node (lf 29138736029715) (lf 0x7502d00d4034) (lf 29138736029715) (lf 29138736029715)) (lf 0x7802c415c0ac) (lf 62127843418185) (lf 0x8083e41d20b9)) (node (node (lf 0x23405a00f0070036012) (lf 0x7f03c00fc070) (lf 0x23405a00f0070036012) (lf 0x23405a00f0070036012)) (lf 0x7c82e4152099) (lf 0xd906b0350190098) (lf 3293453)) (node (lf 1351843) (lf 5570601027) (lf 7181492323) (lf 3440961)) (node (lf 7181017131) (lf 0x68832418a089) (lf 7584194637) (lf 3359091))) (node (node (node (lf 99516339658901) (lf 0x6a03200a8048) (lf 99516339658901) (lf 99516339658901)) (lf 12148056213) (lf 1744981) (lf 0x8083f41da0dd)) (node (lf 6241361941) (lf 4094074925) (lf 0xde06e036c19409a) (lf 3408153)) (node (lf 98967322140834) (lf 0x6a832418a0c3) (lf 0x166037019c0c4026) (lf 3211601)) (node (lf 4094042157) (lf 0x6d833c19a0cb) (lf 0xfc07683a81980ac) (lf 3375485)))) (node (node (node (node (lf 13423149193) (lf 0x6d02600b4018) (lf 13423149193) (lf 13423149193)) (lf 4228259887) (lf 13758980293) (lf 1974385)) (node (node (lf 0x6b82dc132097) (lf 1753174) (lf 0x6b82dc132097) (lf 0x6b82dc132097)) (lf 3825655861) (lf 1761367) (lf 0x8083fc1fa0f9)) (node (lf 6375596059) (lf 1040447) (lf 0x7e83741aa09d) (lf 3522857)) (node (lf 0x7382bc14e0a3) (lf 0x73832418e0c3) (lf 0xf007483981900a8) (lf 3342685))) (node (node (node (lf 5570207763) (lf 0x7502a00d4028) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 6375989319) (lf 0x10007883b01a00b0)) (node (node (lf 0x6c826412a089) (lf 2080894) (lf 0x6c826412a089) (lf 0x6c826412a089)) (lf 3825541145) (lf 0x6f035c18c096) (lf 3350935)) (node (lf 2214846489) (lf 0x7f02fc16c0ae) (lf 0x6f836c1ae09f) (lf 3408183)) (node (lf 0x7482e41520a7) (lf 0x1480280124088008) (lf 15772237994) (lf 3391851))) (node (node (node (lf 29139004497941) (lf 0x7f02d00fc034) (lf 29139004497941) (lf 29139004497941)) (lf 1482899) (lf 0x6883381980c8) (lf 0x8003e41d00b8)) (node (lf 86871888846994) (lf 0xf805c82d8150098) (lf 1794139) (lf 3244303)) (node (lf 1351717) (lf 13624729795) (lf 7181459491) (lf 3342661)) (node (lf 96218878664867) (lf 0x748364192089) (lf 8389500973) (lf 3506547))) (node (node (node (lf 0xb404e026012a092) (lf 0x7303200cc048) (lf 0xb404e026012a092) (lf 0xb404e026012a092)) (lf 1499191) (lf 51132995510293) (lf 0x8003f41d80dc)) (node (lf 12684861595) (lf 8389107741) (lf 51133398294605) (lf 3244315)) (node (lf 56627600613411) (lf 0x66032018a0c2) (lf 15571148966) (lf 3391829)) (node (lf 7315365933) (lf 0x75833c1960c3) (lf 62129856929871) (lf 3473789)))) (node (node (node (node (lf 1417373) (lf 0x7802600e0018) (lf 1417373) (lf 1417373)) (lf 7449468971) (lf 14832771277) (lf 0x17003881b80d8030)) (node (node (lf 0xb604f026012e092) (lf 0x7c03580f0056) (lf 0xb604f026012e092) (lf 0xb604f026012e092)) (lf 3825655849) (lf 52232641372183) (lf 0x8083f81f80f8)) (node (lf 0x4780bc03e010007c034016) (lf 8523341871) (lf 1826911) (lf 3260715)) (node (lf 0xe605b02b814e0a2) (lf 0x73833c18e0c3) (lf 61030211084331) (lf 3375461))) (node (node (node (lf 0x22405200d0058028013) (lf 0x7f02a00fc028) (lf 0x22405200d0058028013) (lf 0x22405200d0058028013)) (lf 7583703085) (lf 14027448519) (lf 2039929)) (node (node (lf 0x1b00b804c8258128088) (lf 0x7e03980f8066) (lf 0x1b00b804c8258128088) (lf 0x1b00b804c8258128088)) (lf 0x5c82dc16a099) (lf 0x7c83641ae0c9) (lf 3514795)) (node (lf 10805821592) (lf 0x14001f00f0070030) (lf 0x7f837c1ae09f) (lf 3522871)) (node (lf 0x5c82c4152089) (lf 0x64831c18a089) (lf 62129722712141) (lf 3285391))) (node (node (node (lf 0x22803400e006002a012) (lf 0x6d02d80b4036) (lf 0x22803400e006002a012) (lf 0x22803400e006002a012)) (lf 1482805) (lf 5704933443) (lf 2072701)) (node (lf 2214830107) (lf 0x9d00f807801a) (lf 52232909905947) (lf 3490067)) (node (lf 3020234789) (lf 4899512387) (lf 0xb201b00c4044) (lf 3342663)) (node (lf 95669055742114) (lf 0x1d00d80648318188088) (lf 0x7883b41d60ad) (lf 3408249))) (node (node (node (lf 30238247673875) (lf 0x7e03200f8048) (lf 30238247673875) (lf 30238247673875)) (lf 0x13601c00dc04c016) (lf 0x2a805c02a8148088014) (lf 2089087)) (node (lf 14832378013) (lf 8389107757) (lf 68725718605853) (lf 3178785)) (node (lf 56628003266595) (lf 1630279) (lf 0x7c83c41d20e7) (lf 3539285)) (node (lf 12684992683) (lf 0xea06703301960c2) (lf 62129856897071) (lf 3383707))))) (node (node (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 5436448837) (lf 61030076833839)) (node (node (lf 47832446984211) (lf 0x7303500cc054) (lf 47832446984211) (lf 47832446984211)) (lf 0x5f82e416e097) (lf 0x6e835418a095) (lf 0x17e03f81b80bc03e)) (node (lf 1302559) (lf 0x5e82d015809c) (lf 0x5700f805d02d015009801c) (lf 3162407)) (node (lf 0x24c06601b00b804e022) (lf 56630687899719) (lf 0x74839c1920a9) (lf 3490135))) (node (node (node (lf 1433759) (lf 0x5b02a006c028) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 0x1d80dc06803341940c4) (lf 0x7883b41d20d1)) (node (node (lf 18143619768341) (lf 0x7803680e005a) (lf 18143619768341) (lf 18143619768341)) (lf 66524279136281) (lf 0x2ac05e02b814808c016) (lf 3187075)) (node (lf 10671579287) (lf 8523341871) (lf 69825364451359) (lf 3375413)) (node (lf 0x2500380148098048008) (lf 0xe606b03381900c7) (lf 0x2d406e03601ac09402a) (lf 3539301))) (node (node (node (lf 1237139) (lf 0x6d02d00b4034) (lf 1237139) (lf 1237139)) (lf 0x7882c415e0a9) (lf 0xde068033c1940c6) (lf 25233924152)) (node (node (lf 6107144219) (lf 0x7f03a80fc06a) (lf 6107144219) (lf 6107144219)) (lf 0x5c82d4152099) (lf 0x7c83641aa099) (lf 3195149)) (node (lf 2886000675) (lf 1597507) (lf 876643) (lf 3350935)) (node (lf 0x1d00b805802a414c088) (lf 0x74832418e089) (lf 68726792478797) (lf 3441009))) (node (node (node (lf 99516339626131) (lf 0x7c02d80f0036) (lf 99516339626131) (lf 99516339626131)) (lf 12685090997) (lf 6107586627) (lf 0x17c03e81b00b803c)) (node (lf 4093911069) (lf 499757) (lf 0x6f836c19609b) (lf 3227927)) (node (lf 99517145063587) (lf 5704851525) (lf 1892455) (lf 3195211)) (node (lf 3020251173) (lf 58829979607107) (lf 0xfc07803b41d40cc) (lf 3539321)))) (node (node (node (node (lf 0x6482a4132089) (lf 0x640260090018) (lf 0x6482a4132089) (lf 0x6482a4132089)) (lf 1433647) (lf 7315497029) (lf 69826438291503)) (node (node (lf 0x6b826412e093) (lf 0x7e03500f8054) (lf 0x6b826412e093) (lf 0x6b826412e093)) (lf 0x5f82dc14e097) (lf 0x6c0354188094) (lf 0x8003fc1bc0be)) (node (lf 6375612447) (lf 516151) (lf 0x7e83741b60cd) (lf 3375401)) (node (lf 0x7382bc1520a7) (lf 0x28c066027012008e042) (lf 0x7c83a41920a9) (lf 3440987))) (node (node (node (lf 1204243) (lf 0x6d02a00b4028) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 7449747535) (lf 0x10007883b01d00d0)) (node (node (lf 0x2300380100064028008) (lf 1966192) (lf 0x2300380100064028008) (lf 0x2300380100064028008)) (lf 31339638497305) (lf 0x6f03601ae096) (lf 3260675)) (node (lf 14966579351) (lf 0x7f82fc16e0af) (lf 0x2bc07e02f816809c01e) (lf 3506485)) (node (lf 0x7482a414e0a5) (lf 40136939708425) (lf 15839617194) (lf 3457383))) (node (node (node (lf 46730922074131) (lf 0x7802d00e0034) (lf 46730922074131) (lf 46730922074131)) (lf 0x7802c415c0a8) (lf 0x1500288138098048) (lf 0x8083e41b20b9)) (node (node (lf 0x6d827c13a09b) (lf 0x7e03e00f8078) (lf 0x6d827c13a09b) (lf 0x6d827c13a09b)) (lf 0xb905b02d0150098) (lf 0xf806c83581a8098) (lf 3326221)) (node (lf 11476983971) (lf 5570617411) (lf 6913024067) (lf 3522881)) (node (lf 7181033515) (lf 0x7483641920c5) (lf 7584194605) (lf 3391859))) (node (node (node (lf 0x6a8274132095) (lf 0x6b03200ac048) (lf 0x6a8274132095) (lf 0x6a8274132095)) (lf 0x5e82e416a095) (lf 51132995625029) (lf 0x8083f41da0bd)) (node (lf 6241624093) (lf 4094074909) (lf 0x6e036c19409a) (lf 3424537)) (node (lf 98967590576290) (lf 0x6a833418a0c3) (lf 0x166033818808c026) (lf 3342673)) (node (lf 7315267629) (lf 0x6d83341960c3) (lf 0xfc07803b41980ac) (lf 3391869)))) (node (node (node (node (lf 630813) (lf 1245208) (lf 630813) (lf 630813)) (lf 7449485359) (lf 14832738507) (lf 62129856946257)) (node (node (lf 0x6b827c12e093) (lf 0x7303580cc056) (lf 0x6b827c12e093) (lf 0x6b827c12e093)) (lf 31339772813353) (lf 52232641470535) (lf 0x8083fc1fa0f1)) (node (lf 4228112407) (lf 4228309039) (lf 0xdd06d035019809c) (lf 3162411)) (node (lf 0x7382dc14e0a3) (lf 0x6b833c1920c7) (lf 0xf807483981900a8) (lf 3318163))) (node (node (node (lf 1812127763) (lf 0x7802a00e0028) (lf 1812127763) (lf 1812127763)) (lf 3288719401) (lf 7449731143) (lf 0x10007883a01a00b0)) (node (node (lf 0x1700a004c8258128088) (lf 0x7503980d4066) (lf 0x1700a004c8258128088) (lf 0x1700a004c8258128088)) (lf 8120639529) (lf 0x6c835c1aa0c9) (lf 3416479)) (node (lf 2214830105) (lf 0x7f02fc16c09e) (lf 0x7f837c1b60cf) (lf 3424567)) (node (lf 0x7482a414e089) (lf 0x68832418e0c5) (lf 1941613) (lf 3457387))) (node (node (node (lf 46731190542357) (lf 0x6402d8090036) (lf 46731190542357) (lf 46731190542357)) (lf 1499299) (lf 0x78034419c0cc) (lf 0x8003e41b00b8)) (node (lf 0x6d0270136092) (lf 4228358187) (lf 52233044189267) (lf 3260687)) (node (lf 29139809902627) (lf 0x6503181880c3) (lf 7315677253) (lf 3162439)) (node (lf 0x7582bc15a0ab) (lf 0x1d00d8068032418c0c4) (lf 0x5b00f807003681a809802c) (lf 3539315))) (node (node (node (lf 0xd404e026012a092) (lf 0x7503200d4048) (lf 0xd404e026012a092) (lf 0xd404e026012a092)) (lf 0x26c03e01c00dc04c016) (lf 0x15402e01540a4044) (lf 0x8003f41d80bc)) (node (lf 14832345243) (lf 4094074925) (lf 68725718605909) (lf 3277083)) (node (lf 30239724216359) (lf 0x6a032018a0c2) (lf 0x74039c18c0a6) (lf 3424597)) (node (lf 0x4b00d803c01800b4054024) (lf 0x75836c19e0cb) (lf 62129856929839) (lf 3506557)))) (node (node (node (node (lf 1679517) (lf 0x7c02600f0018) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 15906513101) (lf 0x2e007103701b00a0030)) (node (node (lf 0xd604f026012e092) (lf 0x7e03580f8056) (lf 0xd604f026012e092) (lf 0xd604f026012e092)) (lf 3825655833) (lf 0x15602f015c0a4046) (lf 0x8083f81f80f0)) (node (lf 10805829787) (lf 8523341855) (lf 52232909938767) (lf 3309867)) (node (lf 1384489) (lf 0x73835c18e0c3) (lf 61030076801099) (lf 3391845))) (node (node (node (lf 10134659219) (lf 0x5b02d006c034) (lf 10134659219) (lf 10134659219)) (lf 7583703081) (lf 14966989007) (lf 3080313)) (node (node (lf 0x1b00b8050026412c088) (lf 0x7f03980fc066) (lf 0x1b00b8050026412c088) (lf 0x1b00b8050026412c088)) (lf 0x7c82e416e0b5) (lf 0x6c835c192099) (lf 3547567)) (node (lf 10805805208) (lf 0x14001f00f0070020) (lf 0xdf06d035819c09e) (lf 3359035)) (node (lf 0x1700b00548298148088) (lf 0x6c83441920c7) (lf 62129722712109) (lf 3309935))) (node (node (node (lf 0x22805400e006002a012) (lf 1490998) (lf 0x22805400e006002a012) (lf 0x22805400e006002a012)) (lf 0x13401e00e006a024) (lf 5704933395) (lf 68726792364093)) (node (lf 1946378261) (lf 0x9d00f005401a) (lf 52232909840411) (lf 3522835)) (node (lf 3557105701) (lf 46734412128323) (lf 0xb201b00c4024) (lf 3408201)) (node (lf 0x7502b01560a2) (lf 0x1d00d8068032418c088) (lf 0x7e83b41d60cd) (lf 3424633))) (node (node (node (lf 47830433718291) (lf 0x7f03200fc048) (lf 47830433718291) (lf 47830433718291)) (lf 0x26c03e01c00dc04c016) (lf 0x15402e0154088014) (lf 69826438225983)) (node (lf 12684861589) (lf 8389107741) (lf 68725718556749) (lf 3277089)) (node (lf 56628540137507) (lf 47833655337027) (lf 0x7883a41ce0c9) (lf 3359063)) (node (lf 15906218155) (lf 0xea06d03381980cb) (lf 69826572574799) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x235615082ad107d 0x191a46bc2b7104d 0x1c424746478542 0x236e0c8857691b3) (w 0x15da46ec0950961 0xd4c2d648df8316 0x1f343fe87da91c3 0x1fca471c63b0c82)) (q (w 0x239e33088e58d72 0x1b4a474c6d30049 0x401286a90fd6 0x23b60bf818111d7) (w 0x21ca477c3f306ad 0xe6c25648f186ce 0x23d617d866291e7 0xc9434148f78b96))) (q (q (w 0x23ee29b84e891f3 0x177c01148fd87ee 0x1fa43b548ff8bc2 0x18fa3b2c7651203) (w 0x1b42481c6c10fb6 0x5542af49019202 0x1ff439949058b6e 0x9e4484c7db120f)) (q (w 0x1fa4362490b8c8a 0x4486c01b0d4a 0x16ca488c05b121f 0x1a94000491387f2) (w 0x24562f8856c8d4b 0x1b1e00d86ab0d8d 0x1a5434749178da6 0x82c20c80229233)))) (q (q (q (w 0x8a48dc5af0b6a 0x584486491d8a1e 0x1b043b9490d8002 0x1adc3ba8478923f) (w 0x1adc39482609243 0x14e429b802c9247 0x23c64788884924b 0x9e2493c91f0efd)) (q (w 0x21413d492982f6 0x24b635d87a29257 0x1f2c3d7492f8aba 0x2122499c7391263) (w 0x23b249ac81700b2 0x1f7249bc089010e 0x24ee3cf89398fe2 0x19d249ec6970d15))) (q (q (w 0x1ff4387493f8832 0x250e20c84ee9283 0x1a2a4a2c5f11155 0x1ff43d949478d32) (w 0x168a4a4c7ed0f67 0x16924a5c5470b82 0x12ba4a6c5470b72 0x1524000494f8972)) (q (w 0x24fa355c6ab0d52 0x116c31d493f882e 0x254e2a2855e92a3 0x8a4aac3670ac1) (w 0x1ff43d449578842 0x256e178825e92b3 0x1c7637b87bd0e39 0x25761cd84bd0961))))) (q (q (q (q (w 0x191449cc9390e51 0x258625b84b092bf 0x20023adc7d90eb5 0x25963c189638fc2) (w 0xe2c24f84390ad5 0x25a61cd896092cf 0x19224b5c57f0af1 0x25be360896d8fb6)) (q (w 0xb6c39fc6c10e7d 0x1c2e3ec870a92e3 0x15aa4b9c5450ac1 0x14cc25a4975870a) (w 0x1f7c3f087c692ef 0x25ee4ac87da92f3 0x1f6c4bec7fd0ff5 0x2606324868312ff))) (q (q (w 0x15844c1c92d0e59 0x261e1648658930b 0x1d7c4c4c7f10ee9 0x262e3cd872e8ebf) (w 0x1f2c3bc498d8ef6 0x264623d898f8f46 0xb6a35ec6bd0ef5 0x25fc321499385ca)) (q (w 0x265e3ee8642932b 0x97a398c6bf0e61 0x1474257499992be 0x267635b87aa9337) (w 0x194a4cfc9070e4d 0x25043fd49a1897a 0x269625c86569347 0x1c9a4d3c4b90cb1)))) (q (q (q (w 0x1fc43f749a992fa 0x192433287dd1357 0x26be1fb84f0935b 0x18ec39387fd0f99) (w 0x1c4e35d87129363 0x18724d9c2eb0cc9 0x26d63fd86c10f86 0x26de36087fb0d09)) (q (w 0x26e624f84370d01 0x26ee321897f0d09 0x254a4dbc9b70e4d 0x1fac37949bd8b96) (w 0x9406686d30de7 0x1a1421c86828da7 0x27062c78986937f 0x1f7a378c7e90de1))) (q (q (w 0x1ff43a449c38d72 0x162432949c58e66 0x258e4b18682938f 0x8a4e4c9070e1d) (w 0x1fc43cf49cb8bca 0x273e4ca8680939b 0x1d2c394c7f10e51 0x274e15f865693a3)) (q (w 0x1fea4eac57d0ca5 0x8c4016491f923e 0x240e48187fa93af 0x1a2a4ecc39b0ae5) (w 0x6442ba49db8a76 0x15142fc856c93bb 0x27862a2856e93bf 0x17e44f1c5450ad5)))))) (q (q (q (q (q (w 0x279e472877693cb 0x272a4f4c8e50e55 0x25f43ce49cb8bc6 0x27b6306868093d7) (w 0x278238ac6bf0e29 0x25b64b686c10f52 0x19824f0c2bf0cb1 0xd441d249ef8b96)) (q (w 0x27ce17882dc93e3 0x1ad601286b50db5 0x178c01146db8f32 0xbac2e5866293eb) (w 0x27e61c3856a93ef 0xc0c4fa49fb8a9a 0x25643ce49f5860a 0x27fe11f81aa93fb))) (q (q (w 0x127a3bfc7fd0efd 0x1f843c14a01924e 0x25964b2849e8f07 0x1fb2501c31b0d09) (w 0x1e8c2b04a0592fa 0x195235dc7790d76 0xb2c32b47a38596 0x28264c487dc940f)) (q (w 0x18fa505c17104f1 0x1f2c3b14a0d8fc6 0x283e48186848ec7 0x1adc508c7dd0c7d) (w 0x285623d87751427 0x18fa50bc1890389 0xab43214a199276 0x28762bf85749437)))) (q (q (q (w 0x15ca50fc4bb0961 0x144448e4a218732 0x12bc1df84b4923b 0x11428880d49447) (w 0x289627884e9096a 0x289e45084b91121 0x2252514c42106f1 0x28b64398a2b897a)) (q (w 0xdca517c39f0ae5 0xe842b943738842 0x28ce0ca85749463 0x27251ac191038d) (w 0x14544e54a37808e 0x28ee33c86771473 0xc26185801d0611 0xc2e1a9841506f1))) (q (q (w 0x243a51ec9830abd 0x31c06583e707ca 0x7340e884e309c2 0x1b643cb87be947f) (w 0x11da308c0250c22 0xd9c3dfc55d131e 0x284e50987ee931f 0x239c3d04a418cc2)) (q (w 0x982522c55d1487 0xbec3324a4780b2 0x1f9435e84789493 0x292e2e086608fcb) (w 0x1a92526c387093d 0xd9c2ae46a58d4e 0x293e02c84788d4f 0x239c3ef4a5188b2))))) (q (q (q (q (w 0x294e15986428fbf 0x97a362c6c50035 0xcfa52ac2ad05ca 0x1541304a5785ca) (w 0x296e2e088f494b3 0x16ac2d2840507d1 0x16ae04284a2880b 0x9252ec37d0945)) (q (w 0x1fac3544917922e 0x297e00087090d53 0x151c530c5b90ab9 0x9e44b1873694c7) (w 0x19d2533c31b14cb 0x17043314a698d36 0x1ccc3fe86ea94d7 0x15f434d86548dd7))) (q (q (w 0x170c1b4855c94db 0x242413d45c38a8e 0x29be0bd856e9213 0x9ea538c5b70cf5) (w 0x29d60428a73861e 0x1a9253bc51d09d1 0xd942ae4a7988c6 0x29f6301856c94f7)) (q (w 0x1872472c8e50f41 0x23945354a7f8342 0x2a0e301856a9503 0x264235fc6bf0e9d) (w 0x19d23a7c6a706ce 0x1a5c33b4a858d2e 0x2a261fe84f0950f 0x157a545c5470abd)))) (q (q (q (w 0x190c3ee86b70f3e 0x65e0cb857a8f3f 0x157a546c45911c5 0x116423c4a8f9432) (w 0x2a4e16486549523 0x1a2a54aca1912a9 0x17cc3404a978a3a 0x2a6e3bf87269533)) (q (w 0x19d254ec45908ed 0xd9c23b4a9f89e6 0x2a8e11f861c9543 0x128254dca9b04c1) (w 0x24b43534aa5810a 0x2a9e2a385b90fc6 0x302554c77f0fb5 0x8fc0d44aab8596))) (q (q (w 0x28065008a90955b 0xd9c24f892708ed 0x1f3a557c459070e 0x18ea558c7810fe2) (w 0x1cea360c6c10f9a 0xb72559c7870f36 0x5fc2b64ab585ca 0x1f943224ab78a8a)) (q (w 0x25523f2c0590c8b 0x2ae60af825f1306 0x200455dc7e10f59 0x1cde3f08736957b) (w 0xc6c50182791002 0x15b44ce87ce957f 0x98a4cec17b0c76 0x12f432c4ac180b2))))))) (q (q (q (q (q (q (w 0x2b162db855c9587 0x1dd635b87751541 0x1eb435c88010d01 0x2a862608a068d73) (w 0x123a563c15f12a5 0x25450f4ac986b2 0x2b2e186868c943f 0x2b22399c73304f2)) (q (w 0x15342b54ac98096 0x57c12f4acd8be2 0x2b4616280be959f 0x1992569ca050d01) (w 0x1c40604ad5940a 0x2b663fe87c295af 0x2b6e30d87fb8ff6 0x1f323efc5cb0fbd))) (q (q (w 0x1f3631d81a71282 0x1ade35b87ef0cc1 0x9ea4a0c5cb0ab9 0x16ec3304add80f6) (w 0x2b860aa856095bf 0x1ebe3e587af0ad5 0x18fa571c49f0f0a 0x1b5401247df8fbe)) (q (w 0x9ec49b82788dab 0x18fc3ba87dc95cb 0xc6c559827a8eeb 0x2b9e042829f154a) (w 0xe1c574c9650d01 0x16e45454aeb8bf2 0x278e1c389e295db 0x982577c3150d05)))) (q (q (q (w 0x11da4c5c77b1316 0x1f22504c63f1412 0x2af434247c98f96 0x2b742574af193ca) (w 0x2bce003825a95bb 0x2bde1d28af5800a 0x1e124b7c96f0f51 0xd9c1d84af99262)) (q (w 0x2bf61b3847e95f7 0x2bfe2a285cb0d4d 0x141cf809d0969 0x2c0e02480d49603) (w 0x2c1600280451511 0x260618d82a11301 0x9ea39ec7510e79 0x2c263f98b078e6e))) (q (q (w 0x1d82585c4b711e5 0xa5458447618fc2 0x1ebc4014b0d9492 0x1bbe3f086ee8f5f) (w 0x1e1c3cd88050d01 0x1e863f087a0900b 0x11dc473c8e70eed 0x1dda588c367161f)) (q (w 0x172c58847778fc2 0x2c4e27989b29623 0x15ba58ac23f0c45 0x1a543454b1782e2) (w 0x2c6e0aa89529633 0x1a4a35dc6bb08ed 0x1ef43744b1d861a 0x22e012808b0dae))))) (q (q (q (q (w 0x210a374c6a30d15 0x27d44224b1f93ea 0x123425c88509643 0x272c591c0ff060a) (w 0x2a1433c8b1f1642 0x18ec558849e963f 0x2c9607f89ca9643 0x27f62b589fd0ab9)) (q (w 0x97a593c35307f9 0x24bc3e94b299306 0x1b42595c63b125f 0x2ac455246d18fd2) (w 0x3d42774ab18c76 0x15142a388b6965b 0x2bde57b84b4965f 0x2b1a598c12d0969))) (q (q (w 0x1a3a594c15f1652 0x2cce01683310a7a 0x19d259ac2951651 0x2cde3138455083a) (w 0x24be1b3892f12a1 0x20aa59cc4b90919 0x2cbc414882f125e 0x221c55c88749677)) (q (w 0x2cbc59d82a91652 0x17645928b39167b 0x8ac31a85b70ce6 0xb2339c2e30666) (w 0x2cdc3398b3f865e 0x14cc2be85890b16 0x1a34345853b0a7a 0x2cfc16746738d32)))) (q (q (q (w 0x178c22a4b4184ba 0x8ac5a1c6310c6e 0x12f45a082c30666 0x19cc32a86530982) (w 0x1a2c346853b0a7a 0x80c18346738d32 0x271e25e89c69683 0x28ec59ec2e51679)) (q (w 0x194c2c5868b0a66 0x2a1c2ec85b713aa 0x2d1634c89c70ce6 0x14f45a3c53b0059) (w 0x15f425485729693 0x17642db8b3d127a 0x1a644e38673150e 0x18da59ecb450972))) (q (q (w 0x4b457b4b45848e 0x974016853d0d1e 0x2d2e29d893c95ef 0x11541618b4515ed) (w 0x2a1c2c584250caa 0x271c3398b3d0cf2 0x1f52339cb4b0d32 0x11dc3bd89510f36)) (q (w 0x275c2bc477b88b6 0x1a3429e8af78952 0x1a6449e89d50afa 0x19ce3398b3d9696) (w 0x19cc5a6c5330d15 0x1a645a646738d32 0x1d7e3af83b2969f 0xb434c853d0d15)))))) (q (q (q (q (q (w 0xd9c4384b519696 0x22124a8c9510aba 0x2c7c4e581031476 0x1fc43ce87cf12a2) (w 0x9e439987350ffa 0x2d3c339863d092a 0x176459785b7061a 0x271c5a18b370c6a)) (q (w 0x2d4411586991696 0x1cce14e817b167a 0x272c51d81031645 0x25462ec85b71676) (w 0x25423e7c7cf0c75 0x2cdc31a863d0e66 0x2d3c5a8822b1686 0x271c5a58b3d0ce6))) (q (q (w 0x24bc42c47338d32 0x21744e583051476 0x16dc399883f10ae 0x2cdc31a85d9165e) (w 0x2d44115832f1686 0x2d2c59e8673169e 0x1efa399c699138e 0x13cc443836708b6)) (q (w 0x272c18286791476 0x1ccc42588a510ea 0x2d3c3398b3d165e 0x2cdc31a85d90b6e) (w 0x1a645a589c71686 0x2d0c2c58b510456 0x1a644e38b510456 0x19ce34c868d1696)))) (q (q (q (w 0x9e2399c58b1525 0x254614e87bf861e 0x11524c7c545131d 0x1a64329441f883e) (w 0x7c0108306963f 0x145428980229647 0xe8c21e8632966f 0x8fc18a833c9677)) (q (w 0x2cf641888af116a 0x23e23d6c9630f59 0x14ac342496395b6 0x12925a1c32d15b7) (w 0x2d2e1c3863f1552 0xcd619b80270669 0xcde0968131129d 0x82c07a893f0045))) (q (q (w 0x19e45a7c4eb09d2 0x742f54b518a16 0xc9416e4b53803e 0x15942a4836a96ab) (w 0x1fa43ab4b578abe 0x179c01085e88eaf 0x198c4d587c48bcf 0x15142b645e98c3a)) (q (w 0x2d6e230888296b3 0x17a23d4cad90f51 0x5c40df4ad98b96 0x14cc3494b5d846a) (w 0x2d861c984ac96bf 0x1a02480c9010049 0x1fbc3314b638c06 0x281433147ef8fe2))))) (q (q (q (q (w 0x3c26480be96cb 0x2da600780b696cf 0x196a5b5c14b02dd 0x1d4a5b6c58f0992) (w 0x1aa400047538fd6 0x2dbe4d587808d53 0x15725b8c5bb0cc5 0x1e5c3664b738c72)) (q (w 0x3b413046cd8036 0x88c110827896eb 0x1b46368802496ef 0x2de62ed85dd0045) (w 0x1ed25bdc7ef0fb9 0x1f8439547b58fe2 0x190a5bec25f0e57 0x1f2c3db4b7b96f6))) (q (q (w 0x2dfe14c892a8f6f 0x16b2223c3f7088d 0xeb430d4b8187ee 0x2e1621f86369707) (w 0x13a23fdc7fb0d05 0x7e41264b8787ee 0x2c9e20a8b269713 0x2d9a5b5c1fb16d5)) (q (w 0xb345b64b67859a 0x2e2e2f889fa96db 0x27f23f2c2b30fc9 0x151c49749fd8a8a) (w 0x1ab63568000971b 0x2357c6af0001 0x1acc00046b18d62 0x1ace365801a8003)))) (q (q (q (w 0x6a364c6c90035 0x1b5c012401b8d9e 0x9636c80248d97 0xf2367c6dd0079) (w 0x1be408e403d8dbe 0x47637d811c8daf 0x8920fbc72103ed 0x1dc423542258e46)) (q (w 0x1b663e9863a88d7 0x18ea36ec7d10c75 0x1f5c31d46df8faa 0x7de3e581f68c77) (w 0x1e4237cc79b0f0d 0x1e6c36746fb8f36 0x1c863a887448d9f 0x47201ec7510079))) (q (q (w 0x1ff43c5411d8ea2 0x1d063f887408e47 0x1f3a3a2c7f10f19 0x1f8436e47518fe2) (w 0x1c1e3f487068dbb 0x1c0a38bc7e90e2d 0x1fac38c47038fd6 0x1d9e3f587668e33)) (q (w 0x1b9a371c7d90dc5 0x1f6435646e78fb2 0x1abe3de86ae8d5b 0x1b2a359c7bd0d65) (w 0x1e5c35846cb8f7a 0x963cb80248d63 0x6a000c7470001 0x89c5c4401b8e8e)))))))) (q (q (q (q (q (q (q (w 0x1dc60ae89528e8f 0x5ec13c89c50679 0x16d23c3c30f053a 0xd5a3c5c5ad03fe) (w 0xa7419e478d87f2 0xaa45674791861e 0x1e6e2c186588f2f 0xdd424447bd8986)) (q (w 0x1f2e1fc83f109ca 0x1394286878b0045 0x1f460af895a8f9f 0x1f4e2d6878b0bdd) (w 0x1d442b7849b04f9 0x35224dc54502f6 0x27a433147d5803e 0xbc42e587d10faf))) (q (q (w 0x15ec1e185988fb3 0xdbc3e947e18aea 0x7e42d747e986a6 0x1f3e28487ce8fd7) (w 0x1fc624781010911 0x1ff615a829d1019 0x1ff4413829f1011 0x9cc129816a8ffb)) (q (w 0x25164a288ac938b 0x27a567c12f0145 0x18942d64b89825e 0x2e460138542971f) (w 0x2e4e2e585c11181 0x29aa5cac5470ab9 0x17042ae4b9785d6 0x231a5cdcb2f1733)))) (q (q (q (w 0x4ac06a4b9d972a 0x2e862f885a2973f 0x280c4328a9910c5 0x2e962e088c69747) (w 0xc543424b9d973a 0x29f62a68a7c974f 0x15ca5d4c4450751 0x1e2c0ee4bab8afe)) (q (w 0xac2218bad8b6a 0x2ec65bc85ac975f 0x218a5d9c1950af5 0xa944044bb58b82) (w 0xaec40642a7854e 0x18ca153c2a7104e 0xb7215dc3c9079e 0xbac19e43c9861e))) (q (q (w 0xf7a5dcc30f176f 0x12c25ddc43f088a 0x16c25dec48f06a2 0x148444a4bbf83ae) (w 0x1e5a5e0c8b51146 0xa6c413479785ca 0xac441f4bc3904a 0x19045e1cbc3054a)) (q (w 0x1f6c4be8ba6978b 0x20925e4c643178f 0x1e5a5e5c2b7055a 0x1d424dbc315136e) (w 0xda423b4bcd8a8a 0x2a7e2db8a9e979f 0x2f4631d87310f2d 0x2f4e5e089b71169))))) (q (q (q (q (w 0x280c5eac7510ffd 0x2f663ff8ba697af 0x1b525e9cbd31061 0x2f4c42446e78dce) (w 0x2f6e162865497a7 0x1e1a5eec6ad0de9 0x1f6c50d4bdf847e 0x132432b4be18d82)) (q (w 0x15f44554be3858a 0x2f9e2c1865297cb 0xc3c4354be98986 0x2fb6065890e97d7) (w 0x131c5f7c2c50cad 0x1ab438d81d297e3 0x2fd62be865497e7 0x1abe02f86af0dc9))) (q (q (w 0x2fde3cb89391435 0x245a5fcc2b10c81 0x9ea5fdc329064e 0x1b8c37a4bfd864a) (w 0xcf237ac0cd00be 0x9e25ffc23f0552 0x1afc4034c018e6e 0x301608185169807)) (q (w 0x1d0c3c78a3f05b5 0x28fe1728b3c8f1f 0x97a603c17b14f9 0xcf20adc2ed02b6) (w 0xb9413042ed847e 0x302e23387509813 0x2542574c0d8aa6 0x98a608c4bb181f)))) (q (q (q (w 0x273439485611592 0x304e25c86529593 0x280a194c3290d09 0x19024bfc64112fe) (w 0x103c3634c159796 0x26ea60bc56111d2 0x1ab24ddc315056e 0x180c5f24c1988d2)) (q (w 0xc541728683167a 0x1ec4a74c1b916a 0x1ffc60d4c1d8a3a 0x57c2a38ac90e96) (w 0x306e14984b91062 0x2cf40e585d90b5d 0x1ca439f874b05b6 0xc543cb82e50e4e))) (q (q (w 0x304c1498c1b115a 0x20c445a84b90cae 0x306c5fb88b09837 0x2f4c45988311092) (w 0x117422f86a49837 0x30863958796983f 0x2f22611c99f0f2d 0x11cc2b04c258562)) (q (w 0x56a613c2630c72 0x17e44574c298562 0x130440b4c2b9156 0x30b614982af0cae) (w 0x19d417185d91679 0x275451f4c2f8cf2 0x13cc52788170982 0x151c45588ad185e)))))) (q (q (q (q (q (w 0x1b0435e874b0a8a 0x1e5c393872f0e52 0x201a51fc831185a 0x28fc5e94c2d8e42) (w 0x2214451845b1166 0x13d45e74a3f9836 0x14c35286c5179f 0x98c2a4854b00b6)) (q (w 0x262439487511852 0x116c0af86410fba 0x228c51f88b10562 0x212460d88851062) (w 0x8c1a98b2c947f 0x1244261842306ea 0x2f4e105850b091a 0x24fc2778041173d))) (q (q (w 0x2d445e980ff0046 0x142c33c86750416 0x2d462218b26927f 0x19d25e9c8ff0ced) (w 0x1b4a5a7c679169e 0x57c2b24c1b843a 0x30c60af8998985f 0x1514563860f182d)) (q (w 0x2c0d44c1782be 0xbbc02d82609867 0x30de22c86dc986b 0x16ba61cc4590941) (w 0x12f41f04c3b83b2 0x30fe2648be6987b 0x74a620c5471131 0x2f9a38ec0cd0e3a)))) (q (q (q (w 0xd9c2b24be7897a 0x2ddc373808c9887 0x270c3a1408d84f6 0x11741af84768dcf) (w 0x117c029864486bf 0x85c11081a4988b 0x312606184ea988f 0x22625c3a10059)) (q (w 0x313e12b8c4d84b2 0x22825f7c4c117dd 0x1ec4cd4c5188b2 0x1cd43ff827b0d0a) (w 0x314e0a781dc9337 0x315622e845f0d51 0x315e45785f31159 0x1194548840d08f5))) (q (q (w 0x4e4066852d00b2 0x1bf436286f30f32 0x8ec36888e90d6a 0x45410e843901ba) (w 0x1a0c342833f067a 0x1af43a582dd05b6 0x1cbc394873f12fa 0xaa417283150e4e)) (q (w 0x1bf630188ac8de7 0x1e5a62cc945115d 0x20c426a86f38de6 0x14746124c5b916a) (w 0x142c49f8b4f1162 0x22cc4188c5b110a 0x1aaa51fca3f116a 0xd7c35446ab8a96))))) (q (q (q (q (w 0x15fc4ec435f8d8a 0x316e02b80ae984b 0x212262ec5471099 0xd7c4744a3f947e) (w 0x1cac3e8435f8da2 0x318652487f318bf 0x318e294896513d9 0x26e2632c437093d)) (q (w 0x151455c49b98a52 0x31a649886d898cf 0x31ae22f805308f1 0x30d413080530199) (w 0x303e2608c0e98db 0x30c2637c5a103a5 0x31b416e4c718562 0x1fcc3f6872b0e7e))) (q (q (w 0x7ac4b8872698e7 0x1404362897182b6 0x31cc524866309fe 0xbc436586d10dee) (w 0x1bc637886c498e7 0x292416e84ff18da 0x26ac3a08c3502b6 0x31b640087ff0e56)) (q (w 0xaa41788c73137e 0x1d0a63ac83109aa 0x87416d8c7798be 0x31b43414c7985e2) (w 0x31d415482f118f2 0xb72636c83109aa 0x31d6178811518ee 0x31d43428c5f1001)))) (q (q (q (w 0xc544188c6d0552 0x30a262fc8b5147e 0x1bdc0664c6d92be 0x56c13086b30066) (w 0x119401b84a098eb 0xc423284a098ef 0x31f6263865698f7 0x140c3c9c6b30f25)) (q (w 0x98439587428a07 0x38c07682dd18ff 0x198c20889710a06 0x1b4a4b8c2f11492) (w 0x37c0198c79022a 0xb743418685137e 0x1cac39f897d04c2 0xbc44b887f30fda))) (q (q (w 0x20c418a82a90da7 0x25c662f84d5147e 0x317e08880370199 0x1a124b8c9711169) (w 0x136c5244c81940a 0x25f43fc82dd0d0a 0x1f4439387310e7e 0x28fc17888a3062a)) (q (w 0x20c4154883112e2 0x174c3634971916a 0x104c22a4a3f91d2 0x242e0bd890a9907) (w 0x190c3ed890715b9 0x32162ea866295bb 0x1a40824c8785e6 0x1dc62ea87709913))))))) (q (q (q (q (q (q (w 0xbcc33181eb05b5 0x25c64b8884883d7 0x30d2636c2b118d9 0x322e15886431272) (w 0x2962646c1cb0b5d 0x1c640e94a5985de 0x323e20886c68e33 0xd7a177c2ef16e9)) (q (w 0xb740ab821d022a 0x295434189bf05b6 0x31b4645831505ca 0x1ca44c482b1188a) (w 0x22145fc87dd0e82 0x45460d435f9062 0x98416e82db00a6 0x1524208890e96eb))) (q (q (w 0x11d43a885650a96 0x57c131805308e2 0xd7c3ee89cd0e52 0x22146458c6d17f2) (w 0x22c45d388310562 0x11d618a8ab486bf 0x306e079804100e9 0x1bfa645c1990af5)) (q (w 0x4ac27746ff8d96 0x324e60d84ee9923 0x29c264ac3f90011 0xac46188c2f05c6) (w 0xd6452987dd139a 0x142c2758c1b0922 0x15ea538c0a51162 0x241cf84b5051a)))) (q (q (q (w 0x1a0a618c25904ae 0x30a44e68315182e 0x19043ee872914b2 0x22c461888ab0562) (w 0x29c445185270a4a 0xd6c1d94c178a3a 0x1b1c25a86a906fa 0x23a403d807d02e6)) (q (w 0x29645bb827b04f2 0x1f6c3948763120e 0x294c63687dd0fc6 0xac458588730016) (w 0x242c455435b9162 0x217c19288f906b6 0x2f042928527182e 0x22c41588a711146))) (q (q (w 0x16f430d435b8a3a 0x1d0423a45bd889a 0x13ac0618bf90fba 0x20c428e88b30a16) (w 0x217c18a8adc88eb 0x11d45e08c110976 0x2e9c28e835b102e 0x22cc41888b10562)) (q (w 0x1c5c0e9435b86be 0x20c45fc88b086bf 0xd6e1ad88011386 0x25c41ad865d0d39) (w 0x11d664884e886b7 0x296659c8c1b09d5 0x29c61a883bb06e9 0x2ffa56ecb9f09dd))))) (q (q (q (q (w 0x2ffe18a8bf985ca 0x13a2479c4bd11e5 0x2b4260bc5ad0cda 0x1e6a568c0950982) (w 0x160c4ec479b8992 0x30c622c849e9853 0x4ea636c4610ea1 0x324605e80bf01f2)) (q (w 0x127a64bc9ab1335 0x1ebc4f64c9988c6 0x9821c2c60d070a 0xabc52347af93d2) (w 0x27a64f48a489937 0x1c6264ec9ab0e69 0x45410e88e90be6 0x1a144df868302ae))) (q (q (w 0x56c12f82dd05b6 0x1d24395874112fa 0xaa459e874d0e96 0x1a6c457831505ca) (w 0x1cac13041579062 0xb740258c7e82b7 0x1c6627984db1672 0x292408a84f718e5)) (q (w 0x1cc439f87f905ba 0xbc41578c9b0e4e 0x292461087f2967b 0x1b4c26a8bc10e32) (w 0xc54178846d136e 0x42463a46d38552 0xb7419f84f709fe 0x1d0435f8c351492)))) (q (q (q (w 0x1ffc403872b1356 0x1c6615482f11002 0x1bce52484f70de5 0x45409cc6ff0271) (w 0x1afc61a82dd067e 0x1fb43fc872b0e7e 0x31e459e86f30fe6 0x1c6434289bf0d06)) (q (w 0xc5415486d3110a 0x20c40ab88b305e2 0x12320abc97106b6 0x12ec246435b8a16) (w 0x1bce2a288be8da7 0x326237fc4b70911 0x154c356471986fe 0x25c61c383b08aa7))) (q (q (w 0x31c20abc1571169 0x306c2484b3d85e2 0x2d5a63ac4eb18e7 0x1d4e3a986c702ba) (w 0x2d5e1a9841506e9 0x5d42b64c798912 0x173431141758aa2 0x55e0ab88488aa3)) (q (w 0x277c2e58a7f12a5 0xbcc2e8866294ff 0x17462be865885e7 0x31fe2b58639093d) (w 0x1dba176c2e505d9 0x1d4264cc44f0036 0x17cc3414c9b8a9a 0x32861b38a62993f)))))) (q (q (q (q (q (w 0xc9e19386010d05 0x1b62651c7c90c35 0x27ac54c4ca5925a 0x22da654ca63194f) (w 0x32ae3408a990bf2 0x2bb24c6c98d08f5 0x11041d14aed82be 0x1b6c2964cad86aa)) (q (w 0x1cb44968aec8a5b 0x32be10583068db7 0xcf2523c2ab148d 0x1af436f4cb18472) (w 0x1c8639087f89967 0x32d63f6872309c1 0x1fd265bc2a90fb1 0xe0c5744cb99946))) (q (q (w 0x79c0e94ae98bfe 0x24e413041e7828a 0x1d249cc05914a6 0x116c2714cbb807e) (w 0x12c422289f0997b 0x1bfe1b886fe997f 0x98248ac54d1229 0xb0c0e24cc1809a)) (q (w 0xdfc2514cc38322 0x87c13e437f88c6 0x46c4744cc584f6 0x49c04e4cc7886a) (w 0x332e29d86929993 0x8544ef87a90c39 0x8562fc85cb043e 0x331c07781ed0d8d)))) (q (q (q (w 0x1a0c3308663042a 0x1e74496897d0fea 0x187422683ad0aba 0x17e42a285cb0c36) (w 0x1ea63638cc683db 0x7c41b280ef042a 0x157433086630d06 0x1e844d5897d12a6)) (q (w 0x172c3e387c50f86 0x7b60f685f90a8a 0x1e843e48b830ab9 0x7b434088011006) (w 0x7b62fc85450b96 0x1b3438288f502c5 0x7c40a1840d01de 0x277c53f86610cc6))) (q (q (w 0x26ac3e489530aba 0x1ffc40187a11576 0x17e42a285cb1002 0x10d4203844e94ff) (w 0x1984204844e9707 0x2e0c2ae892d0fea 0x172c30d86d10ed6 0x1a0c10a811b0a8a)) (q (w 0x29fc340843503da 0x7c43d441ed8bf2 0x198c3d4c40d01de 0x26ac4a9855d0cc2) (w 0x7b43e387c50f42 0x85434085450b96 0x7b62fc8a7f0d06 0x1f1c331833b0c39))))) (q (q (q (q (w 0x15ac3d58abb1356 0x17e453f868303da 0x1d420f6c5cb0a8a 0xc0464242158a96) (w 0x24360ac890c8603 0x32621b5c40306d5 0x198417f82fd0812 0xc643684a7f8cc6)) (q (w 0xd125c1c27b198a 0x1db2642c2ff026e 0x2bb23a9c44f0ea6 0x1f12666c547194a) (w 0x1574667caa3139a 0x2df2668c5470be6 0x334e17d82a902be 0x335630d89790c81))) (q (q (w 0x1cd266bc2eb17bd 0x21441149239246 0x336e3a8873499b3 0x33763f987a10ab9) (w 0x9ea66fc3510751 0x255a670c30f19b6 0x19dc33a8303060a 0xc0c182802292af)) (q (w 0xe241c588ea99c7 0x7c00e85ec99cb 0x2a2e0b08a8a8bdb 0xcca673c1250275) (w 0x110c2774ce98252 0x2a944938a4e99d7 0x293e36087ec924f 0x33b61b48363121d)))) (q (q (q (w 0x31ac0b0815900b6 0x33c62c7865899df 0x4ea679c5830745 0x33d606080bd0242) (w 0x33de5be874d0679 0x2a9267cc15f047e 0x2a6e22c80591536 0x1d0427580c316a9)) (q (w 0x1b7c37c85aa99f7 0x8fc3c845ab870e 0x1f5e3eb82608f23 0x11ea67ec2fb04c1) (w 0xb3432b4cff8c72 0x2632681c4c11a03 0xd9c4aa82630c72 0x152c352498d82be))) (q (q (w 0x24c09d4d058a92 0x18d2683c0c1017a 0xed42db82350892 0x1c4c3b1855d0352) (w 0x9e439a8739139a 0x58a0d4c54502f6 0x1e7a224cc1f0e02 0x155c23b470182be)) (q (w 0x26ac33089890ea2 0x1e7e18d82788aaf 0xcae1958b770d05 0x34260b082f704bd) (w 0x2ba2685c2eb0cc5 0x2ddc30e4ae98a52 0x12fc2574d0d8472 0x3bc0758a909a1f))))))))) (q (q (q (q (q (q (q (q (w 0x3a40728a9081d7 0x2a72688c0eb067e 0xcf2689c4070812 0x11e2073c34301ce) (w 0xacc49c4d1588b6 0xc3428e86929273 0x17c42a6899c9a2f 0x346636087da933b)) (q (w 0x238a68dc53909d1 0x1cf413e48e38a8e 0x347e2e08b7a9a3b 0x34861c385451641) (w 0x128a691c50b0921 0x20413d4aa99552 0x10343304d25865a 0x9ec08c86849a4f))) (q (q (w 0x66c2bd432d865a 0x2ac375827c9a53 0x1644c58a508157 0x262e4f482608dd7) (w 0x14b2695c6a9198d 0x1962696c685137e 0x4840514d2f8b0a 0xa541878a569a63)) (q (w 0x14a41c1849e94af 0xc64044827a8707 0xbec19e4d33852a 0x34de5e687349a6b) (w 0x13dc2908c811491 0x9e40d08d349903 0x1cac39b86bf04be 0xc6c14a8801100e)))) (q (q (q (w 0x10d42b541a185f6 0x34ee2c085749a73 0x34f605c8ce7095d 0x11e269fc18f0af1) (w 0x27526a0c45b09ee 0x13dc3324d438d36 0x351e0428c389a8b 0x33fe1b38cff0d4d)) (q (w 0xed41d9842b08a1 0x3526109833c88a3 0x35226a5c14304bd 0x26ac3a54d49843e) (w 0x1a126a6c33d0cc6 0x1a4a6a7c10d021e 0x16146614d518a6e 0x354e29086849987))) (q (q (w 0x140a6aac31f122d 0x14842504d578ba6 0xd742a485609ab3 0x357630186829ab7) (w 0x27b26acc4611ab1 0x149c3424d5f8a52 0x358e1728b289ac3 0x47606483130239)) (q (w 0x9926b2c535095d 0x263217bc2f702c2 0x1a324c6c3671322 0x27a44ad49918d2e) (w 0x263602c898c93d3 0x5641314d6788b2 0x5e4623856c9ad3 0x128c21a84a0988f))))) (q (q (q (q (w 0xda41b1890c9ad7 0x19ae17d866a9adb 0x2662573c45915cd 0x3d406a429b8536) (w 0x35be101824c9333 0x18fa6b8c4c50171 0x131403a4d739a32 0x35de2a38d729aeb)) (q (w 0x1f8a6bcc5210d01 0x108c1ba4ca39946 0x33be6778a909af7 0x6fa6bec23d122d) (w 0x24a444b4d7f8ca2 0x20fc5ef884e9b03 0x21326c1c8251096 0x3fc03a4d858be2))) (q (q (w 0x362614a82789b0f 0x298a675cceb09d5 0x97a6c5c6411276 0x1efc4344d8d8ab2) (w 0x353c10b88e89b1f 0x2726c8c683137e 0x364e5858969025e 0x15d26cac5d314f5)) (q (w 0x36662c08d97831e 0x366e47f83050cf1 0x23a46cec6ab0ea1 0x10cc08980330446) (w 0x1d142708cbd0d0a 0x30662338c188867 0x32f621281030045 0x426cfc4b90911)))) (q (q (q (w 0x31fa6d0c2c90596 0x261a63fc9590efe 0x1ad43e04da38b0a 0xdcc00280768f83) (w 0x1afc19e43738202 0x369e2dc85a29b4b 0x162c6d4c2c30ca9 0x57c51e87969b57)) (q (w 0xea41aa85ac947b 0x36b6038848c8753 0x30405f803f0145 0x36c61be85729b5f) (w 0x36ce3a887351255 0x2c3a6dac77f1499 0x172c5224b0f8b76 0x36e603284d09b6f))) (q (q (w 0x157a371c6e300b9 0x24ec2b04dbb8b82 0x16e44fe4dbd8c7e 0x19ec171833c9b7f) (w 0xcf230cc5b70c32 0x16e45474dc183de 0xd1611f83449b87 0x24aa6e2c3f909d1)) (q (w 0x17cc5774dc78636 0x372e17e833c9b93 0x27fe00582b513fd 0x26e63bf897d1371) (w 0x992632c43918c9 0x1e64297426580b2 0x364419f452f8d6a 0x23d466987f28f33)))))) (q (q (q (q (q (w 0x373e22c87749b9b 0x35f26e8c4591411 0xb1432c4d7d8472 0xbfc28086649ba7) (w 0x1ade35b87809bab 0x375e34281170941 0xcfa26cc4d90b45 0x176433a4dd981d2)) (q (w 0x37761aa83a49bb7 0x1fee2f987fb1545 0x15140bd87ad0ad9 0x173c3624ddf8636) (w 0x378e15b86409bc3 0x1b1a0a4c14902d5 0x131c2e84de585fa 0x61e38481869bcf))) (q (q (w 0x11da6f4c5830ae5 0x2af43434b7396e6 0x2c5e55d8b169bd7 0x37b62a289cd0ab9) (w 0x87c5ac4def8fba 0x370a6f8c60f0d06 0x297c0c14dc38a8e 0x184e3e0861294bf)) (q (w 0x1f062a581430abd 0x2dce4c489cd16e5 0x12326f9c04b04e5 0x52c0b54df5898a) (w 0x37de1aa8bac8297 0x1f5a6fcc4591621 0x34743d84dfb85f6 0x37f618d8d888f63)))) (q (q (q (w 0x1e4246fc3a311bd 0xad40d54dff85d6 0x262454e41ab8016 0x380e14a825e9c03) (w 0x3322510ca210059 0x11046ee4cc9808a 0x314e1168c529c0b 0x2a0a1b5c34b06d5)) (q (w 0xaa46b14a838a9a 0x369e2a38da69ac7 0x1c0254dc2991535 0xaa467c47018562) (w 0x381e079802299f3 0x2e6a2e2c5c51515 0xa7c6e34a8b8b36 0x33462dc8cd09737))) (q (q (w 0xbec2e582a91651 0x371e44d882d1653 0x1a32491c9231255 0x27441764e09865e) (w 0x1cf457242ed8f2e 0x2c8431d838b0712 0x15141878e0b88b2 0x108428d4e0d852a)) (q (w 0xc2c27884e901ee 0x10ec20984569c1f 0x3dc20e851a9c23 0x384e70884f109d2) (w 0x385622e81591221 0x385e44284f71145 0x36164278d851095 0x157270cc5451b6d))))) (q (q (q (q (w 0x11406a4e1b8a8a 0x387e02c8dfa9c3b 0x352710c01d0a35 0x388e27884e901ee) (w 0x360a712c12d0665 0xaa44134e2785d6 0x293c3304e29852a 0x38b614a8a729c57)) (q (w 0x27f2717c41707f9 0xfe41d14e31870e 0x2e662a38b989c67 0x342a71ac6031bbd) (w 0x28145d34e379356 0x27f271dcd0b1c73 0x38f61c389fd8c06 0x252a6f2cde511d1))) (q (q (w 0x2b4c525494b87c6 0x38fe0cc857495a7 0x39065778a051a15 0x211a3afc00b0ebd) (w 0x116422d88450a66 0x39160fc824a9c87 0x42723c43b1905 0x116468c41bd837a)) (q (w 0x392612286349a33 0xd7a725c1cb0419 0x16ec3628d49028e 0xb7416d841101c6) (w 0x26cc68582f304f2 0x1f743a089ab05d6 0x1f9c35f87db120e 0x58c358870485e7)))) (q (q (q (w 0x11341b283b086bf 0x393e4d589f69c9b 0x13aa728c331167d 0x23c05d4e538252) (w 0x180c4264e5580ca 0x39661cb84ac9caf 0x1a9a72dc1311ca5 0x49c70e4e5d8a8a)) (q (w 0x144062803c9c3b 0x15d201ec6c70d52 0xd541fd40518b0a 0x2be425240c58882) (w 0x19d257cc3871716 0x338c5e94d9b9b36 0x77272fc50f0a22 0xa845724e61845e))) (q (q (w 0x14242774e63861e 0x17e46f589de9ccb 0x69419d825e9ccf 0x241c38a873104f2) (w 0x57c2b0879d0f4e 0xcee14b817b0a8a 0x12bc38ac03f0139 0x39ae07b8e1c9cd3)) (q (w 0x39b6278897709d2 0x42737c8ff0b5d 0x160c1ed83d70992 0x82c10482729ce3) (w 0x2b34499827a9ce7 0xa8417986409ceb 0x217c0bd88aa85e7 0x39e618d88cc9cef))))))) (q (q (q (q (q (q (w 0x5ba73dc5390059 0x151c6dd4e7d840e 0x39fe07e848c9b77 0x12ec2474e8180e2) (w 0x143428480229d07 0x3a1e2ec85b09d0b 0x97a744c3990af1 0x3a2e0b0895303ea)) (q (w 0x117622e845f11d9 0x1e7a746c0651be9 0x3702747c29d02e6 0x26fc30841f583ea) (w 0x257c52a4dc18d06 0x76c0164e91855a 0xbce18782f283b7 0x3a4e33c89f50ce9))) (q (q (w 0x1ae630186b914f9 0x338a74ac32f0d25 0x3a5e33b86750a26 0x3a662618589163d) (w 0x3a6e51d89f51d2d 0x3a7615c82a11019 0x163c26182c30cb1 0x3a8625c84ac9d3f)) (q (w 0x3a8e16282c30021 0x1e8c50384c90b29 0x36440748c8e9d4b 0xcfc47a8a4903de) (w 0x1d343f988011a6a 0xfc401140e985f6 0x18b4312820c83df 0x1164554863e991f)))) (q (q (q (w 0x3a9e22c8b209553 0x954754c2530011 0x5440a681c29d57 0x3abe12386329d5b) (w 0x2f2758cb490969 0x15e2759c0150996 0x8041264eb58b0e 0x1da75bc1c7038a)) (q (w 0x13cc6244eb98202 0x1a3a75dc9b305ba 0x8fc2f44ebd8d46 0x3afe1fc85ac8bd3) (w 0x18dc31782050495 0x3b0e04c84b49d83 0x138262dc13718b5 0x8ac31a4ec587c6))) (q (q (w 0x3b261cf857a9d8f 0x2d1c7614ecb8012 0x3b361cf8008968f 0x2d1a767c0590fad) (w 0x3a225a3cec30a7a 0xe5446d4ed18b0e 0x6341484ed38b0e 0x1d276bcb491dab)) (q (w 0xb276cc48f0fe2 0x12dc72c4edb8662 0x3b7612b80089cb3 0x23d476fc72105b9) (w 0x95c7654ee185e2 0x333a765c2590332 0x1a5c74d4ee38b72 0x3ad61cd8eb49dcb))))) (q (q (q (q (w 0x3a0a5f6c0c717d9 0x5a41394ee780e2 0x108459b8ce31dd3 0x12ec7738071091a) (w 0x3bb625d8dac9dd7 0x12c4afc95f04c1 0x2c9c2774eef8922 0x179433b4ef199d6)) (q (w 0x385423b4ef38606 0x170c4aa8c6b08fe 0x11fe1b389cd1312 0x23a270ac7b50f55) (w 0x2d62190c3210646 0xaa40d3432392de 0x151c59541a782be 0x143459c496f8b72))) (q (q (w 0x49c02280a29deb 0x3be61f88bb09def 0x2dfc44e4efb8046 0x1f7431f8867103e) (w 0x298c44c4b7f8e6a 0x32a44624efd9136 0x22c277fc8cb11a6 0x7b44554f018c7e)) (q (w 0x3c1635086749e07 0x21e2783ccd1116d 0x2302784c8b9070e 0x3c2e46688b90d72) (w 0x230444d8f0913f9 0x27f65c988cd1172 0x3c36125869d0c69 0x270c31f8a8b1185)))) (q (q (q (w 0x57c6de4f0f8f42 0x20044e18f009b7b 0x24ec5ce4f118d0a 0x24ee46888d30c7e) (w 0x233c6ae89eb1515 0x233a789c8c31176 0x20d278ac8c31732 0x1584545884d02be)) (q (w 0x3c663d08f17965e 0x35419c853709d9 0xc1bc830b003e 0x3c6e0158029000e) (w 0x3c761e783bb0959 0x226a73bce771061 0x15b278fc88b08b2 0x3e403c4f218a9a))) (q (q (w 0x212a03cc0bd017e 0x15ea791c83317f2 0x2e2c4204f2582a2 0x3c9e4258845109a) (w 0x2312794c00706e9 0x2e4c2ae4f2b94c6 0x3cb479588ca9e5b 0x1232796c9cd1e57)) (q (w 0x3cc7948f2f879e 0x13a467583ed01aa 0x3c6c01480030a6e 0x3ca607980d49e37) (w 0xa4798c02b0671 0x4a42764f1b9e36 0x3542774f338262 0x19044684f358006)))))) (q (q (q (q (q (w 0x24b44be87e30d0a 0x3c4c4684f378f3a 0x3ccc00f8f349e27 0x3cd600383790616) (w 0x22aa79cc22f0b5d 0x30ac3414f3b8bf2 0x20ac2f98dde9e7b 0x222442c888b110e)) (q (w 0x1e744ac89149e7f 0x23344358b9d02f6 0x20f446988bf118e 0x20cc78388b892b3) (w 0x3d0655e8c069e0f 0x232a7a1ce9d0c81 0x3d165c988c50b72 0x1a1440087a11e55))) (q (q (w 0x147459789591e57 0x3d2679783749e8f 0x3bc406a8f29003e 0x9c79a80070006) (w 0x1a7c32b4f359e72 0x3d3625483a29e97 0x2084434808515f1 0x231445e889f1196)) (q (w 0x3cd40164af990fa 0xdda78dcf1b1cb6 0xdea79ac3bb06a2 0x1f527a7c3cb0836) (w 0x1f561bb837b000a 0x3d4642987971075 0x23225cecb9d11a5 0x23946854f5383da)))) (q (q (q (w 0x3d5e5c986629eab 0x29864628a611195 0x22d27accf03115d 0x302795cb2f1e56) (w 0x27e022809f1e52 0x18d42c486890d39 0x9c3ea822b1e9e 0x3d7679a857a9eb7)) (q (w 0x3cb631f8f2d0fb9 0x3d865978f5f9162 0x342a7aec3591eba 0x3d542ae4f638fea) (w 0x2cbc1ac8b931ecb 0x267622c899c9ecf 0x232c434883b113e 0x3d9c462888f117a))) (q (q (w 0x14cc7ae85830b1e 0x9c3ea8231065e 0x3d9e14584b09ebb 0x13a42a183cf1e6a) (w 0xcd418584ef0faa 0x13a47ae80270056 0x3ca27aec30b09de 0x3d6c7ae4f698082)) (q (w 0x3d6e18584ef09d2 0x19ea7aec6890ce9 0x150c2588e1d01ea 0x231c53188cc9ed7) (w 0xac79a8f6a9edb 0x13a47ae87d5079e 0x9c18584ef1eb6 0x3d764cc867a9eb7))))) (q (q (q (q (w 0x1474788cf111275 0x3a9e1c38ea69ed7 0xce418588fb0059 0x3cce7ad830b1e66) (w 0x20044e186411e29 0x3c5679b8b9d0d0a 0x3cde156829510cd 0x34a27adc17b1229)) (q (w 0x5b41064f6f8b0a 0x10541a98f489ee3 0x3bc40948f6909d2 0x106c22a4f499e66) (w 0x1240044f738796 0x2e4c5978f649eeb 0x164424684c715f2 0x3dd41a8836d0af6))) (q (q (w 0xd64115832f0c6a 0x3dcc01681291ed2 0x14dc344853313ae 0x3bc40948f490a3a) (w 0x1a725c9cf331e36 0x3d267b986350c96 0x3dd646286031179 0x13a27bbc3510745)) (q (w 0x3bc27bcc02b164e 0x1a7459c8f7b9ed2 0xac7b985430c6a 0x2e4c19c822b1ef2) (w 0x12327becf331cb6 0x12a42bd4f7b9ef6 0x2640044f7b9ef6 0xeec1b689611eff)))) (q (q (q (w 0x12e416186569f03 0x3dec7c085910b2a 0x3dee015869f0a86 0x227c0c3bb1eed) (w 0x3df47bd4f8380d6 0xce419a82311ef2 0x2e4c7998e5b1e36 0x22ec2e08e3c9727)) (q (w 0x230c467887b113a 0x395e72b884a9c7b 0x3bc478dc0f51605 0x2e4e72d8b930cf6) (w 0x1642788c3591e21 0x3c42799c69d0c6a 0xac1994f118a3a 0x217c7ad88309ef3))) (q (q (w 0x3dee45788ab115a 0x360642d8d811059 0x12d425684c11991 0x22f4603883a9efb) (w 0x3572603c8c510d2 0x3d4c45d4f85957a 0x2e4a7a9c8d1119e 0x3da47974f879e72)) (q (w 0x3e2627484eb16ae 0x3e1c7c5c8fd0059 0x396c19c8b931cb6 0x2e1c0164b939f0e) (w 0x3e1e1b68008970f 0x3e3607b812901a9 0x27344d5866114c1 0x227c22c8b2a9f1f)))))))) (q (q (q (q (q (q (q (w 0x18d47a28f65111e 0xb42bd822b165e 0x1a24299853713ae 0x147c684f10262) (w 0x227c6e888ce9f23 0x2cbc5224f93911e 0x3e342784a459e8a 0x28a47cbc0051f2b)) (q (w 0x3e6e5c98f998616 0x160c522ca451165 0x3e447cd8f6b0b12 0xc2c279830d06b2) (w 0xdec5148f4f1e6a 0x22727a7cb930842 0x1f8c31f888d153a 0x3dae3d2892d0d7a))) (q (q (w 0x394433b8ce304b5 0x1c00286890a6e 0x150c7b383349f23 0x4c419c81310056) (w 0xa2c19a4f679f22 0x3cc679885429f23 0x3e347a78f6709e1 0x28a41bd8005079e)) (q (w 0x2e4c210830b1e6a 0x233c6db88c89e6b 0x2c9c58184f09e9f 0x3cd4286802b004e) (w 0x2c9c2784f679726 0x2a2a7cdc0290252 0x3e762e08f63125a 0xcca7cfc8c3119e)))) (q (q (q (w 0x3d147c74fa1989e 0x3d3e7a78a111f1f 0x3d9e7cd8f671f41 0x3d9c00283531f29) (w 0x15ec5974f679726 0x8ac31a8f4e9f43 0x14dc3448131005a 0x3e9605c82ce9f47)) (q (w 0x28e00480a304a6 0x28c12a80471f49 0x232c5ef883a8147 0x28a7d2c869117a) (w 0x28e1ba83d30b1e 0x15ec12d82c90b29 0x28c002800706da 0x8ac19786350276))) (q (q (w 0x3e847d1802d0cae 0x14dc7c089d71ee6 0x3d9c09886890a66 0x143421084f306b2) (w 0x3cd42858481090e 0x387427840a39726 0x6442bd44b38966 0x2d5c7cb83749f43)) (q (w 0x3e8e538857a9f2f 0x120425880a31f21 0x2e4c2108a711e6a 0x28c7b381311e62) (w 0x3cc627285ac8147 0x219a79ac4211f2d 0x190441c88bb1252 0x20ea7b3c7371386))))) (q (q (q (q (w 0x21a445e88cf1216 0x3d9c3f989b29217 0x48c05c87fd1216 0x394479c83331c4a) (w 0x251c2bf858d061a 0xde4243850b088e 0x108453884f311c2 0x3cd41e583d3079e)) (q (w 0xb27b3cb930146 0x3e46198832f088e 0xb6a7cbc50b0dd1 0x389c1788a490e42) (w 0x3e961728fa48e43 0x16bc0e5872110a6 0xc3461d800904aa 0x1c86742850b09e6))) (q (q (w 0xb3a7d3c2550011 0x160c3904fa99d56 0x3d9c7c88f970b1e 0xdb41e5842114e2) (w 0x2e4c0518f351f32 0x1c8462783348e43 0x2e4c79a8f9906da 0x28e0518b931e62)) (q (w 0x1c8643989711155 0x227c45e8b8b1195 0x213a4b8c8c510fa 0x116444f4b8b9e4e) (w 0x275c2bd4b93911e 0x141fc8f949e4f 0x9cc12a80769e6b 0x3e4671388529ecf)))) (q (q (q (w 0x3d3a7cac5330959 0x14dc2234f4f965e 0x3e5e0988f9a888f 0x234a7ccc58d06e9) (w 0x23224a0c8cd1282 0x3bf46e888c314c6 0x298c4444efd9ed6 0x3bf67b58efd1116)) (q (w 0x26ac7cdc6611165 0x8327d5c63f0fba 0xdd27d6c22f0456 0x180c4604faf8b12) (w 0x17cc45b4fb19172 0x2c0a7d8cfb10bf2 0x1a4c00f8e650a72 0x15fc5ab837506ee))) (q (q (w 0xe1c74e896c9f67 0x21f445e88cf113e 0x2e5c1e4886292db 0x3c3c3a187f305d6) (w 0x339c4b6c0b712da 0x6d40db818d0d2e 0x91c119863502e2 0x14cc001802d03be)) (q (w 0x30c7b480d51c3a 0x399447d8d1b09d2 0x7c010841b0842 0x2d5c1ba83770b2e) (w 0x2e5e0518fb306b2 0x22cc68dcf9d1159 0x3c5c2e08f549e1f 0x24b450688c29f3b)))))) (q (q (q (q (q (w 0x9441ac8f171f3a 0x28c7d98b970b1a 0x20ec6de8852941b 0xd641288a0d119e) (w 0x3ecc5cb858d165e 0x283605189910146 0x3e246dec029164d 0xc3c4854f1789d2)) (q (w 0x233c41d8869054a 0x242c1ac8d1a9217 0x28342c680a31f66 0x142c5144a0d972e) (w 0x28365068a85172f 0x3c4a7cec15f10a5 0x180c5774f13862a 0xdd421084e89f67))) (q (q (w 0x3aac0ab4fb596ae 0x3ed47dcc58d1f6f 0x170451e4fbb941a 0x20e446788510a8e) (w 0x3c5c1854fbd9186 0x2ed45ca4fbf89d2 0x180c47c4bb590c6 0x3f0645e88c510d2)) (q (w 0x234c5ce88e51495 0x34c405e4b9d918e 0x2ed2698c0c104aa 0xc944344fc3864a) (w 0x2a2c4564fc39f86 0xa8479b883e9f8b 0x2f1e5e3863e9f8f 0x1245cf4fc99e26)))) (q (q (q (w 0x399600f8e651f97 0x3f365ab837506ee 0x3f3278ac3151e29 0x28367dd8a0d1f72) (w 0x170450189eb1729 0x27ae46188cf10ce 0x3c5414982731795 0x3ee67e584ee9e2b)) (q (w 0xd6c7ddc12b1ed1 0xc9442c4fcd9de2 0x22f4526887c9f9f 0x2d5c2d64fd1913e) (w 0x227eaca0d1fa7 0x10c0044fd780d2 0xc2c0a9848d1fb3 0x28343468b8f0b5e))) (q (q (w 0x3f567ea83cf0146 0x1047edcc3b0011 0xb27eec4eb1c0e 0x14e47efc4e5177e) (w 0x1a4a7f1c6931fc3 0x3a147f08fe58146 0xdd41e584471452 0x28347ea842114e2)) (q (w 0x3ee67dc84e89fab 0x3f9e1bc830b003e 0x3fa62748fbb09dd 0x1ac7f5cfdb0045) (w 0x3f5c0114fed80e6 0x3fbe0eb802c9faf 0x3f5e2d781db1fae 0x273a7f6cfed02ad))))) (q (q (q (q (w 0xc2c2d64ff19796 0x3fa41fb8fd69fe7 0xf3c7f98371091a 0x3c327ebca0d1fa6) (w 0x3c3601383790042 0x3c341b88fed0919 0x3f4c1e583cf1faa 0x3faa1e5cfd7141a)) (q (w 0x3d22786c0cf01a6 0x774246802b048e 0x3fa45cf80030b62 0x10541bb8fb509de) (w 0x3e642c6801f0042 0x7767ea8a0d0796 0x3eda1bbc1d90b65 0x3f540ee84211f32))) (q (q (w 0xf2e0ed85ae83bb 0xb7a7a4c03f0011 0x338c0ab4fd585e2 0x264433d8ff306e2) (w 0x3f4c05181dd172e 0x10547dc4a0d941a 0x28347cc801f1faf 0x1a320eec1dd172e)) (q (w 0x14e47b44a0d8d46 0x3e6678b8ef1091a 0x3fb60ee80a31419 0x12327faca291fcd) (w 0x3fde78b8ef11f76 0x3d3a7dbcfed1f6d 0x13cc21083750b0e 0xdd400f8b029e9f)))) (q (q (q (w 0x3bc47fb812b079e 0x3edc7a78fe71e2e 0x22b2095c1dd06b2 0x1f744e68f17972a) (w 0x3d141ac88b10c7e 0x3f9e0c7857a9e9f 0x15747fcc8e511e9 0x15ec0eb8c529ff7)) (q (w 0x14d47fec02d0b5e 0x3ff27ffcb81095a 0x3ff63498b810a72 0x3af27e9c5871fa5) (w 0x212a75ec1dd0146 0x22800c8b911ee 0x75c2d7500381a6 0x1f7c524884ea00b))) (q (q (w 0x1f7e31f87dd1356 0x35c2803cfdd0919 0x1f7c45950098276 0x401c2798eab1ea6) (w 0x16447078371079e 0x4ac7db8fd31d7a 0xf2c00447df83ba 0x401e0358ea89d7b)) (q (w 0x2182379c6f31281 0x280c43249419406 0x1bca4a0c9410bf2 0x1f6c4e6897d174e) (w 0x16ba379c63f0fba 0x1474379500b82a6 0x3f4c3ef8fed1ea6 0x4ac0ee83591f6e))))))) (q (q (q (q (q (q (w 0x13bc78d867a8257 0x2e5c7df8537164e 0x77478246f38256 0x1bce379812b172e) (w 0xc2c00f8b0309dd 0x3ff42a147df86f2 0x3e241e783bb1ffe 0x2e047f98fd30b32)) (q (w 0x4ac5cb81dd0146 0xc3c16c4f1b8de6 0x1f7e5cb87de9ea7 0xc1c7dbc1fd1cdd) (w 0xd6c67180ff1fa7 0xf3c3ef867b06e2 0x2e5c0ee8f1b0b22 0x3f72379c6f30256))) (q (q (w 0xa459383f10a72 0xc2c5ab83cf06b6 0x4ac5cb86f308ea 0x2e5c0ee86750d42) (w 0x2ecc004412b8256 0x3b450441dd805a 0xc3c42c46f3942a 0x3c6e02c8a148fbf)) (q (w 0x221c4408a4d10d9 0x216c1878d809fbb 0x3fce75482d09fdb 0x8a7ffc2d1016d) (w 0x86c0e9500da00a 0x22ba10dc2df05ba 0x217a1a2c831068a 0x2f7c4334f539ea6)))) (q (q (q (w 0x404641c88bb201f 0x13ac2778537164d 0x22ec80788c8a027 0x3c4581500f9072) (w 0x25064a08680a02b 0xe92628cc511121 0x180c4555017888a 0x27e280dc8ad2033)) (q (w 0x22aa4bdc60312f6 0x2af47e04fb39f66 0x300c5774abd980e 0x223c6e8889e9807) (w 0x3f064d98970980f 0x25427f9c2551fe5 0x2814577495182f6 0x38e44d94a059366))) (q (q (w 0x254470087349c73 0xbac11f8ad89c03 0x22bc4598831128a 0x57c4c2879695b3) (w 0x20ec42989858a8a 0x20ac5948842a03b 0x1aee22c86baa03f 0x3ee2810c30f10c1)) (q (w 0xdd4811c01f0842 0x1a64346502596ae 0x40a60218edca04f 0x3e442a285cb1ff5) (w 0x26144274ffba052 0x212a7fdcffb106e 0x3fec45c8833196e 0x409c7558359091a))))) (q (q (q (q (w 0x212a7fdc58f079e 0x213a814c8330f2e 0x40a470c88370f2e 0x13cc4d987f30e56) (w 0x409c75583591ff6 0x4ac2c780a31fea 0x386480e88bc9c33 0x4ac75583590b1e)) (q (w 0xdd47328fb49c33 0x38667fa8e1916ae 0x1a5449f8a290ce9 0x160c8124a298256) (w 0x4ac5148e191ccb 0x20f466b886a9453 0x3da270cc8bf119a 0x3bc45938ff58052))) (q (q (w 0x2fe44134ffb9fd2 0x3864469501d90ca 0x20043d08fc49c33 0x3d6470c4abd957a) (w 0x3f162fc8dde9eb3 0x22f4465883b10d2 0x274c70c8f592057 0x4ac2c783cf0d3e)) (q (w 0x163c51481571452 0x3fa42464e198256 0x22cc78189fc9eb3 0x38648124f03916a) (w 0x2af480d8aee9c33 0x2e460158b90957b 0x16247d78b572045 0x4ac732812b1c32)))) (q (q (q (w 0xc147eb8ce29c33 0x399670c8b970cf6 0x2c8c1ba858f02ad 0x38645cb867b1cca) (w 0x2162095c12b1452 0x221c41588891c6a 0x226471a885a972f 0x245a70cc897105a)) (q (w 0x2a045454e359be2 0x39962a388ac9503 0x15344bd4f5f9ebe 0x227c462887d0c7e) (w 0x25ee46788d3117a 0x21825b8c2fb16e1 0x39e44324fd78636 0x154e2a986d49cf3))) (q (q (w 0x8ca7cecf9d1075 0xcec43541af835e 0x26d219dc83d10aa 0xa6a4daca990be6) (w 0x213441a886302be 0xc6c431501b9186 0x230c54088cea047 0x40b67d88680a04b)) (q (w 0x40be4638a8111a5 0x20d2818c5c11159 0x15840af88330c06 0x27345978ff11cae) (w 0x298272bcc150fba 0x1ffc3d089ab1eae 0x40bc7d886811002 0x280c4314a61965e)))))) (q (q (q (q (q (w 0x40ce21f86349fe3 0x40d601682470c69 0x40de31a82290af5 0x40ce016824b2065) (w 0x293246bc2a111ad 0x22dc44c903988b2 0x634119503b9112 0x3fc454c8e78a07b)) (q (w 0x329c5ca4ff18d0a 0x1662653c8c31192 0x40ec43b503f9fce 0x23242dc8ca6a077) (w 0x57c4154ca79186 0x8b42bd50419086 0x234c175902ea087 0x14741ac8fc9205f))) (q (q (w 0xac7b990369f93 0x3f242c0869d2066 0x145cf801d06a2 0xd4c23a85ad09de) (w 0x3c547894fc98256 0xd647e48f5e9e27 0x3c5609583530b5a 0x2dea1e4c65f0791)) (q (w 0x26cc1e48f5f85d6 0x2dc1498d8f176a 0x1d044838ff709a2 0x1f743ed89cd1356) (w 0x3f2600a83590c7e 0x17047b1892d1729 0x3bdc7e488cf1186 0x165c2bd81710332)))) (q (q (q (w 0x25b27b1c0c306b2 0x6d40db818d1dee 0x1604123823302e2 0x30c1ac837b1ec6) (w 0x6d42bf8f0e836b 0x3fa41a880a306b2 0x740ef80f1003e 0x16b400284ef173e)) (q (w 0x11d40168533000e 0x3c5429b812b06a6 0x4ac1a985ad1e9e 0x25f47e18684836b) (w 0x18fc3ee87db139a 0xc54788496d93d6 0x3d724f5c3591276 0x6d4787c4ef08ea))) (q (q (w 0x6d60958353000a 0x1f744e68b991159 0x3c46458863f1166 0x13a278ac5471189) (w 0x6d60958353036a 0x27ea3eac7d509dd 0x227c18a86031bd6 0x27ee462887d117a)) (q (w 0xdec56ec01f15b9 0x3c644008ba69bd7 0x3fda4fdd02f13f6 0x3c6609583530b5a) (w 0x40bc55e825113f5 0x12e4325868d13f7 0x162428e83591e32 0x6d42d6857d0b16))))) (q (q (q (q (w 0x37ac051812b06a6 0xd4c0da8589000a 0x29a60da8a690256 0x21344448d671035) (w 0x359e43b88351132 0x37ae5ca8c2f1069 0x3d1c81581ed1cf1 0x213278cc9591e0e)) (q (w 0x1e846f5cdeb172a 0x15727a3cf451002 0x20043d08f45165e 0x3dbc4ac8359205a) (w 0x25661a8800706b2 0x3fc2781c5851e05 0x27140ab4f4f9e8e 0x3bd4328801d1e06))) (q (q (w 0x3fa47fb8b9f1332 0xdb41ac84ef08ea 0xb277ac353000a 0x55a781c5310a6a) (w 0x25664ac8f5d84a2 0x1ffc16b87b51299 0x27f453088ad1e56 0x161445a8fb1205a)) (q (w 0x3c0c45989590b1e 0x1f5216bc51d06b2 0x9447a347d5804e 0x147478c902f205a) (w 0xd643ea858f0b06 0x6d477a82d706a6 0x29a409583530b5a 0x3e64325868c85af)))) (q (q (q (w 0x404c5cf801f06f6 0x163c2c18ad88fab 0x1405182d70faa 0x4ac1a985ad036a) (w 0x9447b741b594d2 0x6d427442d782ae 0x4ac00283531e1e 0x55c3508956836b)) (q (w 0x2566470812a8fab 0x24ec77f8a41194d 0x3f9c49249fd9e8a 0x16442cc851d13fa) (w 0x29864d988b29483 0x18fc534c7dd1356 0x233c178902495b3 0x322c77acad910a2))) (q (q (w 0x2b647cf4eff84b6 0x26cc4728dba9e1f 0x2b640aa88cf1186 0x3c3c2bd822d041a) (w 0x30043f94f0f848a 0x26cc2c087fd061e 0x2b64467902510ce 0x99c11980bb02e2)) (q (w 0x2b3c78782e303fa 0x9146738eff04a2 0x28c1ac89eb124a 0xd44003800509e6) (w 0x3a14243850d0902 0x25640da850b0256 0x24ee4b6893a84cf 0x12c41468fa31de9)))))))))) (q (q (q (q (q (q (w 0x25b628e83591276 0x3e544b682511275 0x1084279835904ce 0x4ac4ac83510a3a) (w 0x29040da850b0902 0x13cc1ac836d0a16 0x25640958351036a 0x15fc68d8f9284cf)) (q (w 0x2564279835906f6 0x24ee0da842104ce 0x15fc2c6816b1e25 0x24ec299837b173a) (w 0x1c28e84f306b2 0x40400e89590256 0x1084133851b0206 0x2b7c456416b836a))) (q (q (w 0x22bc31f87dd1356 0x27f249dc8b1180e 0xd640b5893b0a66 0x25640da851d09e6) (w 0x3924016416b84ce 0x14dc29c86971ee6 0x5ae0da816b123a 0xa8412889bb104d)) (q (w 0x2e9c40089c30c82 0x147445a83591cae 0x377c12888669277 0x22ec41c81570c06) (w 0x163449d88c311a2 0x99c210837b0afe 0x5ae4ac816b036a 0x256427983591df9)))) (q (q (q (w 0x99e0da826702d6 0x27344be902d1ed9 0x234249dc7dd0fb6 0x24ec31f88d1994e) (w 0x322c5d1493b8a3a 0x1f6c4e6897d1eda 0x24ec28e863f0fba 0xd4428e835911a2)) (q (w 0x14cc0958f0302d6 0x22ca0b5c95904ce 0x254442b42679c72 0x3eba468c82910ea) (w 0x5ac49dc42111c2 0x14741ac89fb036a 0xdec285858b0afa 0x6d40b584210b12))) (q (q (w 0x2746738aaa92db 0x14d45de815704a2 0x1434243902712da 0xdec00a80050902) (w 0x28c2c4858b1f5e 0x25b60b581b50842 0x27ae8168f8f0ffd 0x22d44568fb115a5)) (q (w 0x147427989591166 0x22d24acc1b512da 0x161416b49fb84ce 0x4ac003895905af) (w 0x6d42108a7102d6 0x1aec70c49599722 0x21aa35dcb2f1e7e 0x2284448883d1c02))))) (q (q (q (q (w 0x9440aa88ab0d76 0x93c0ab8ce3041a 0x160c79886bb83c2 0x2e44003837b0b1e) (w 0x256448e850b0256 0x6d421084f306b2 0x3f024acc96d02d6 0x2cbc7c787ab19ba)) (q (w 0xdb40168bbf1e8a 0x139427983591452 0x6d474285390a6e 0x3e6a4fec96d12b2) (w 0x37fa514c92d0fea 0x1fe441a88c10d7e 0x28a44d98b95176a 0x3d140168c8b1166))) (q (q (w 0xd644fe85851ffa 0x5ac4b681b509e6 0x14dc7c085390146 0x2a7444f49fd92b2) (w 0x1af43fa89b3111e 0x3d142ae87a5125a 0xdec2c185ad165e 0x1084279835913fa)) (q (w 0x5ac4b681b509ca 0x290634a868c93fb 0x5ac051895913fa 0x2cbc28e89ea92b3) (w 0x3d3c5ce49eb916a 0x195c141809d0596 0x57c15789e893fb 0x20dc465884f103a)))) (q (q (q (w 0x161434f89fc9557 0x12c400285ad13d6 0x13cc1ac8a7106ea 0x25b4272851d0842) (w 0x5ac4ac85350a66 0x27ae0da850b0902 0x27ae4f5836d0255 0x22e4432817b1e15)) (q (w 0x24cc4a849fd906e 0x20f4463886b1eb6 0x10841bd4ad3917e 0x27ae4f581b51723) (w 0x16e441a817b10c5 0x1e8455d855d16b2 0x3ec47838ff11002 0x27f456989fd165e))) (q (q (w 0x160c2d6815704a2 0x256429989eb0b1e 0x139428e835912da 0xdea0b5c16b036a) (w 0x160c1bd49598b12 0x26ac818866092db 0x25ec71e863f0fba 0x4ac1b688e1173a)) (q (w 0x6d428584f306b2 0x25ec53884ac92f7 0x6d4240816b0842 0x25ec0b58fe492f7) (w 0x25ec49d81b492f7 0x40bc7ae8abc9277 0x162c28583591276 0x291249dc97b036a)))))) (q (q (q (w 0xd6409583530b5a 0x6d449d850b09e6 0x24ee4d589b286a7 0x5ac051869306a5) (w 0x20ac0bd885886a7 0x22b44ce885e92f7 0x3c824cec8851062 0x225c44c885b02f6)) (q (w 0x547ff49eb905a 0x291618a8bea93fb 0x383a55ec2fb10a1 0x323a5cec35302d6) (w 0x55c4ab8ce315c2 0xd6459781e11ed6 0xdec2c68379000e 0x2e3c4ab815695c3))) (q (q (w 0x2474279858d15c2 0x29c41bd83cf0966 0x1428880d5004e 0xde40b58b9d09e2) (w 0xd4c18581b50842 0x255c2d68efc92af 0x29c427983590966 0x2e74288837b079e)) (w 0xc2c0da842102d6 0x5ac051869306a6 0x967 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,0xcc8108044012),(13,0xcc813005801c),(18,0xca813805c01e),(30,0x1b10c481540a404c02100b0044016),(40,0x7c839c1520a6),(60,0x6c03501700b404c8258124088),(69,0x13806c02e00f006002e012),(70,0x26c06f02b013807c03801b8078030012),(79,0x6c03581700a004f026c12e088),(81,0xec074836c18a0bf),(85,0xe006e02600c8058028008),(98,0x6d03301960c7),(115,0x14001f00e006001d),(116,0x34807f03e80f8070035),(117,0x15402b815407a01d),(142,0x36205e02d808003e016),(149,0xec074836c18a0c2),(156,0x9c02e0108078038018),(164,94569275646117),(165,94569476980901),(171,17047126184),(173,0x1a501e00e006a014),(181,0xec074837c1b60c5),(186,0x166037019c052023),(195,0x31006601b00b804e022),(203,0x73831816e0a3),(208,0x2fe07f03e80dc06a029),(211,0x12801a80a404c008),(212,0x2000f1033812408803e01c00dc052008),(213,0x25004901800a4048019),(215,0x3a417c0b005782a81520a5),(218,0xec07483701b60c5),(222,0x5c82c4130089),(237,0xeb06702ac14609e),(238,0x1ce0ce063030813c092),(243,0x12a03500b8056025),(245,0x17c09d01f407c02d),(246,69827377897575),(247,0xeb06d832c15809c),(250,0x14003680f807002d),(251,0x6a40d803c01800b4054024),(266,27985068067),(269,0x4e825406a01e00b004401a),(274,0x6900dc03e01800bc054026),(306,0x4d00aa03c01c00d4048019),(307,0x7e01fc0bc05c),(333,0x7901e00dc06a024),(339,0xb605402600f2039),(349,0x1e20ec06c832418a0b0),(363,0x3f81f20e9073831815c0a2),(374,0x7101f00e006a029),(375,0x13402e80e006a01d),(377,68727597834295),(379,0x13401c00d405a014),(384,0xbe01f406a02d),(388,16912982196),(389,14228742341),(400,0xc4013807e037),(401,0x79037019c070026),(403,0xbf01fc0e202f),(404,0xbf01fc0bc01f),(405,0x2fc13603f80e006e02f),(406,0x2fc13603f80e006e01f),(410,17047216310),(411,0xf906b835417e09f),(413,0x3f816c0b405401f80ce044),(418,0x2800f005400f0070020),(425,0x1d80e9073036c1aa0c5),(429,0xfd06d83601aa094),(431,0x10806802c0140094044012),(437,0x14402a012c090045),(441,0x1ba0d40640314130095),(443,0xec075832815a0a3),(447,0x15602b8124086016),(449,0x2ac07f02b814809e049),(450,0xfe067031017809e049),(468,0x1d80eb073035819c0c7),(484,0x27407d036817406e01a),(485,0xec075833814609e),(514,0x16a0a501b80d606202d013808402a),(527,0x76834419c0c8),(537,0x34217e03f81bc0bc05c02d81540a4015),(547,0x1fe0eb06d834019e0c6),(548,0x1540a603401600a004a022),(552,0x5402900700260124088008),(558,0x19c0aa05302700dc04e01e),(565,0x6600b405602a014c084012),(570,0x6e036c19409f),(575,0xd081ac0c405c02a812406a02c),(589,0xd0859826c06702b80e006e029),(601,0x1f00ec07483981b60c5),(620,0xb501b80d806b031017c0ba05b),(641,0xba05a02a013005801c),(662,0xbe05a02b013805c01e),(663,0xfc05f02d013805c01e),(680,0x170038814009a030),(681,0x1ac0c604e017008803c012),(683,0x1a103e81700aa052),(725,0x19c0c4057029012406e019),(734,0x2e007103701ac09a049),(737,0xb201ac0aa04d),(738,0xb201ac06a02d),(744,0xf9078839c1b00b8),(755,0x7e03c01da0ea),(756,0xfa07103701b0078029),(758,0x7e03b41d409d),(776,0x1c00de06a033013805c01e),(777,0x1f80de06a033013805c01e),(780,0xa003f41b807103781b407c038),(797,28991832146),(802,0xf205c02a8148070014),(803,25233924151),(821,0x17c03e81b00b8035),(825,0xff07e83e41e20d7),(850,0xc28108044012),(851,0x16403601880aa049),(852,0xc48108044012),(853,26374594578),(854,0xc68108044012),(855,0x15008402200e006002a012),(856,0xca8108044012),(857,0xc8813005801c),(858,0xcc813805c01e),(859,0xab81f40d805c),(860,0x7f035819c0bc026),(861,0x3f81fa0f007603a81cc0d606a033015c0ad05402880b8044),(862,3514709),(863,3547457),(864,27716763730),(866,0xc2013005801c),(867,0xc4813005801c),(868,0xc6013005801c),(869,0xc8813805c01e),(870,0xca813005801c),(871,0x35a05200d0058028013),(872,0xc2813805c01e),(873,0xdc06b8354132094),(874,0xc6013805c01e),(875,0x6800bc03e010007c034016),(876,28454961234),(877,0x13503881ac06a029),(878,28253634642),(879,28723396690),(881,0x31a03400e006002a012),(883,3088699),(884,0xff07e03e01e00de),(885,0x1700ae05501e00e006a019),(887,3449113),(888,0x8d813005801c),(889,0x7902a814808801d),(890,0x2d015003c01c00d806002a012),(892,3514711),(893,3514715),(894,0x7501fc0de067),(895,0xdc06b835419a0c9),(896,0x79036018806a029),(897,3219749),(899,3186983),(901,3252519),(905,3481897),(906,0xb604f026012e095),(907,3186987),(908,0x15602f015c092043),(910,0xd405a01700b005602200f0070036012),(912,0x2900e6064015c0a0044),(913,3383643),(916,3416373),(917,3449141),(920,3547445),(921,0x10007c83c416a0a9),(923,3449143),(926,3547447),(927,3383611),(928,3416379),(930,3416411),(931,16107577515),(935,0xd806202a8148092014),(936,27985199186),(937,0x16403601500a204e026012005201c),(939,3187015),(941,3252551),(943,0x2aa0490230110052019),(944,3449161),(945,3481929),(946,2761035),(947,3219787),(952,0x16403e819c05a029),(954,0x7902e01540a4049),(955,3449173),(957,0x6202e016c0aa044),(959,3383639),(961,3449175),(963,0x6701e00dc060029),(965,15772237997),(966,0xeb06d83181880c3),(967,0xd201ac0bc05c02d814807c03c),(968,0x14003880f006e029),(969,0xae813005801c),(971,20669964329),(972,0xc405f828007f01f00f0070031),(973,0xf90738324170099),(975,0x13603f80e006e026),(976,3449189),(977,0x10007c83a016a099),(980,0x2f817408e04501f80f405c025),(982,0xb381fc0dc03e),(983,0x17d01e00e006a014),(984,0x16701c00dc04c016),(985,3383659),(986,3416427),(987,3481963),(990,0xf907383541920b8),(991,0x9b00e006e026),(992,0xb201b004e023),(996,3481969),(997,0x3ac1be0db06c03541960c8),(998,0x1880a40380148098048008),(999,0xeb06f83741b60d5),(1000,0x13403e80e006a029),(1001,0xfc07803ac1980ca),(1002,0x3f81fa0f807803b018a0a8),(1003,0xfa06c01e00e006a014),(1004,0x7d03880e006a029),(1007,0x6a02d80a803f),(1008,0x1f00f007383641500a6),(1010,0xf205c02a814806a019),(1012,0x1f80f0075835418a0c3),(1013,0x7603ac1620ad),(1015,0xd081f40d803c),(1016,0x6c035418809d),(1021,0xfe07103601ac07c029),(1022,0x5b02a0130039),(1026,0xab81fc0dc05e),(1128,0x26c0e606402d8150048),(1130,0x5b02d00f2039),(1131,0x5b02a00f2039),(1132,0xd806a831016a099),(1133,0xe8073831816e0a9),(1134,0xd806b831816e099),(1135,0x74039c1ac0ce06403081520a3),(1136,0x7603ac18a0c3),(1137,66527634800696),(1138,3121509),(1139,0xaa81f40d805c),(1140,0xc4013805c01e),(1141,0x9c042017008803c012),(1142,0x19c09c04201b809c03c012),(1143,0xdb06783181880c3),(1144,14228717637),(1145,0xf907383781ae0c9),(1146,0xbe01f40d8035),(1147,0xbe01f40e2035),(1148,0xbf01fc0dc037),(1149,0xff06e036c19e0ca),(1150,0xff07583701b60cf),(1151,0x7e83b41d609c),(1152,0xa8813805c01e),(1153,3137657),(1154,0xb203b414a062),(1155,3383607),(1156,0x17901f00e006e016),(1157,0x1f80f807302d815007c),(1158,0x9804201a8094038012),(1159,0x980420160088038012),(1160,0x2a8130084035016008802a012),(1161,0xec075836c1860aa),(1162,0x16603881ac0ce026),(1163,0x9c04c01700b003c01c),(1164,0xff07e83e41bc0be),(1165,0x7582f415409c),(1166,0x7e83741b60ac),(1167,3137877),(1168,0x1a102e01540a4014),(1169,0x2b80f807803801b80d4032014),(1170,0x7f837c1b60ae),(1171,0x2f01700ae05502900dc06a019),(1172,0x26c06701f00e006e029),(1173,0x26c05701f00e006e019),(1174,3481957),(1175,0x6c031016c0aa049),(1176,3481959),(1177,2941239),(1178,98966247743509),(1179,0x19c0ae04e02100dc04e017),(1180,0x7902a80f006a019),(1181,27985420380),(1182,0x7f83f41e20de),(1183,0x10007e83e41b60d5),(1184,0x2fc0f007302d80fe05e),(1185,0xed06e036c19a09a),(1186,0x7503980e206f),(1187,0x7f83e41e20de),(1188,3121515),(1189,0x16a06581f40dc06b),(1190,0x16a03881b80d602a),(1191,0xf906f035c1aa096),(1192,0x9b019c06e029),(1193,0xb201b00ce024),(1194,0x1640310154092024),(1196,0x1f20f107483501980c5),(1197,0x13403e80e006a024),(1198,0xf9073835c192096),(1199,0x7901e00e006a014),(1200,0xd706a832418c096),(1201,0xfe07103701b00a0037),(1202,0x17f02f015c0a4046),(1203,0x5982ac067031015c0a404f),(1204,0xe706b8354192096),(1205,0xf1073832418c0a6),(1206,0x1f20e907383501980c5),(1207,62129588289604),(1208,0xb303f01e00ea073035819007c),(1209,0xb2019c088024),(1210,0x2cc06e033818809e049),(1211,0xff06d835c18c096),(1212,3088753),(1213,0x1a80b6054019c0a8027),(1214,3383679),(1215,0x7f03c8178070037),(1216,69827109437495),(1217,2924853),(1218,56629412667433),(1219,0xf9074036016a0a9),(1220,3416405),(1221,0xfa05c01e00e006a014),(1222,0x1540a404901c00d4052019),(1223,0xd806702e01540a4049),(1224,0x7f83f41e20be),(1225,0x9d00f806a02a),(1226,25703686200),(1227,27918278712),(1228,0x5e8278136092),(1229,0x6801b00d703f80f8070037),(1230,0x3a81a80b605401c40ce057),(1231,2548021),(1232,0x10007c83a01ae0c9),(1233,3137833),(1234,0x10007c835c1aa0b8),(1235,0xf9074035c1aa0b8),(1236,3137845),(1237,3416445),(1238,0x7d03c8170078038),(1239,0xeb06f036c19e09a),(1240,20737441874),(1241,25502392412),(1242,0xfe07103601ac0bc030),(1243,69825297031209),(1244,0x19d03f815c0a404f),(1245,69827109306409),(1246,0x16403e81c40ce024),(1247,0xbf01fc09e03e),(1248,0xf906c032416a0a9),(1249,3449209),(1250,0x1780b805a82b0150094),(1251,0x10007c83c41ae0c9),(1252,2548009),(1253,0x7e83c41da09c),(1254,3416421),(1255,0x7f03c81b80bc038),(1256,2629941),(1257,0x10007c836016e0b5),(1258,0x10007c83c41ce0d8),(1259,0x6702fc14e09e),(1260,0x74039c1ae0c9),(1261,0x8003fc1ae0cf),(1262,0x74039c16e0a9),(1263,0x16603f81c40ce026),(1264,0xf9074036016e0b5),(1265,0x166037019c0ae049),(1266,0x16603f81c40ce046),(1267,3121493),(1268,0x7d02e00e006a024),(1269,0xb303a81cc0d605b02a00dc056),(1270,0x17e03f819c0bc04f),(1271,0xbe01f40e205c),(1272,0xe6067032018e0c5),(1273,0x13a03e80f806a01a),(1274,0xfd07883b417a0b5),(1275,25502392433),(1276,0x2cc06e03381880ae049),(1277,0x7f03f00bc05c),(1278,0xf806402d81680a8050026412c094),(1279,0x25007102480a4048019),(1280,0x1780b805702a814808c014),(1281,0xbf01fc0bc037),(1282,69827377872988),(1283,0x10007c836016a099),(1284,0x7902e01540a4044),(1285,0x13605380f8070037),(1286,0xff07e03e01e00be),(1287,69827109306430),(1288,3407993),(1289,3121273),(1290,0x7902a8148088014),(1291,0x3a01700af0548290146088),(1292,2924665),(1293,25233924149),(1294,0x78839c1920a6),(1295,0xd706a831816e099),(1296,0xe8073832415c09e),(1297,0xde06b8344192096),(1298,0x3f41bc0db06b832818c09e),(1299,0x1fc0f906c81f80ac054),(1300,0xb283f00d805c),(1301,0x7c8364192056),(1302,0x7c83640ac048),(1303,0x74039c1ae0c3),(1304,0x74039c1ae0cf),(1305,0x74039c15e0a3),(1306,0x3a01ce0b805b82c0152088),(1307,0x5b0278130097),(1308,0xfd07883b41ba0d5),(1309,0x10007e83c41aa0bc),(1310,59380205002793),(1311,0x1f40da04e01700b003c01c),(1312,0x7f83f41f20be),(1313,0xb281f40d805c),(1314,17047142463),(1315,0x13402a80f006a019),(1316,0xbe01f40b8035),(1317,0xbe01f40d605c),(1318,0x2ac06702f015c0a4049),(1319,25569280082),(1320,0x2a805c02b815406a019),(1321,0xbc01e406a019),(1322,0x9a01e406a024),(1323,0xa000dc06a020),(1324,0x7c83781b80db06b8354168098),(1325,0xbe01f40d6035),(1326,0x156063815c0a4016),(1327,0x10806c02e014009c044012),(1328,25503432796),(1329,0xb201c40d6044),(1330,0xfe06e01f00e006e026),(1331,0x7f03700e006e026),(1332,25302106204),(1333,0xbe01f40d603c),(1334,0xfd07c83c41ce0b8),(1335,0x2cc067031011806e029),(1336,0x74833018e0c5),(1337,0x9b00e006e016),(1338,0x13602b80e006e019),(1339,0x6e036c19405f),(1340,0x18502b814c044012),(1341,0x164036018809a049),(1342,0x16603f81ac0ce026),(1343,0x2f807d036014409c048),(1344,0xe603e81ac08803c),(1345,0x16603f81ac0ce046),(1346,0xff07e83c41d80dc),(1347,0xff07e83c41d80bc),(1348,0x3a81bc0db067033018409a),(1349,0x16407301f40d6044),(1350,0x79031015c0aa038),(1351,66527702040612),(1352,0x15402e015c0aa014),(1353,0x10007c83a016a0a9),(1354,0x790310154092024),(1355,17181958239),(1356,0x17e03f81c40d605e),(1357,0x1780ae05501e00dc06a019),(1358,0x15402e015c0aa044),(1359,0x8003f40da05d),(1360,0x10007c835c16a099),(1361,0x17003881b80d8029),(1362,0x2ac05e02b814806e019),(1363,0x17903881ac0aa049),(1364,0x7902b815408c016),(1365,0x3f01e00b405402600e005c),(1366,0x25007101c00a404c008),(1367,0xce05e02e015c0aa049),(1368,0xc405e02b814806e019),(1369,2810167),(1370,0x9d00f806a01a),(1371,0x166037019c06e023),(1372,0x1880aa04901e00e006a029),(1373,3449191),(1374,0xf805a01f40f003d),(1375,0x7f02f00e006e026),(1376,0x26805501c00d4048019),(1377,0xf9074035c1920b8),(1378,0xb203b40c4044),(1379,0x164036019c06a029),(1380,0x6841b00d503100e006a024),(1381,17181958207),(1382,0x16603881ac0ce046),(1383,0xdf06b02d812e092),(1384,0x1f20d705b8280132088),(1385,0x3f81d40e605b02a00fc071),(1386,0xbf81f40b803c),(1387,0x3601aa0b805a8280132088),(1388,16912425052),(1389,0x17e03f815c07c01f),(1390,0x1be0dc06d8334194092),(1391,0x17c03e81c40d605c),(1393,0x1b80ce06202f015c0a4046),(1394,0x9b019c0ae04e02100f8070037),(1395,0xfe05e02b815406e019),(1396,0xfe07102b814809e049),(1397,0x1fc0e206702f015c0a4049),(1398,0x16403881ac06a029),(1399,25636626542),(1400,0xfe071033817808c03e),(1401,0x6182d8168092),(1402,13087719604),(1403,0x74039c1be0d906b833817e09e),(1404,0x1f80f007503981ac0c805b02600f805e),(1405,0x14802a8140092046),(1406,0x15402e0154092014),(1407,0x2c807d038819c0aa049),(1408,0x39c1bc0d706182d813c098),(1409,10604478619),(1410,0x3a81bc0db067033012e093),(1411,0x1a501f00e006e016),(1412,0x17d01f00e006e016),(1413,0xe706f035c1aa0c9),(1414,0xfa05c01f00dc06a016),(1415,0x1f40e206b02e01540a4044),(1416,0xfa07102e01540a4049),(1417,25503178877),(1418,0x17003881b00a0029),(1419,0x1a5053819c0c4046),(1420,0x7f83f41f20de),(1421,0xb202940d8067),(1422,17114579007),(1423,0xff07c83c41d00d8),(1424,0x6202f015c0a4046),(1425,13758865588),(1426,0xfd07883b417a095),(1427,0x7503381960c5),(1428,0x7d038819c06a029),(1429,59380205240388),(1430,0xdc06d832817a09d),(1431,15705358435),(1432,0xde06b831817e09f),(1433,0x2000ff06b833816e0ae),(1434,0xd806701e00dc06a029),(1435,0x7e83741aa0ac),(1436,0xf906e035c1aa094),(1437,0x7883b01d00d6064031c1840b0),(1438,68727597342761),(1439,0xff06702fc16e09e),(1440,0x5e82d016209c),(1441,0x17e03f815c06e01f),(1442,0x2000f1074034015e0a9),(1443,0x1fe0d706302dc15c093),(1444,0x7f837c1ae0ae),(1445,0xf206702f015c092016),(1446,0x8003fc1b60d7),(1447,0x10007e83781b80db),(1448,0x75037c1960c5),(1449,0x7803b41d409d),(1450,0x13a03f80f006e01a),(1451,13624737989),(1452,0xb301b80ce026),(1453,0xda06a015c0a8053),(1454,0x1700a90520220062027),(1455,0x7f836c1ae0be),(1456,0xde06c035c1920c3),(1457,0x17e03f81ac0ce05e),(1458,0xbf81f40d803c),(1459,0x1f20c90548280132096),(1460,0x3241700a9050026412c094),(1461,12080996517),(1462,0x10007c8324152099),(1463,3121495),(1464,0x17c03e81c40d6035),(1465,0x1a103601700aa044),(1466,0x9d04d00de05f02d015409c03e01e00e006a01c),(1467,0x13603780e006e02f),(1468,0x7883b41d609c),(1469,0x7d03c81b0078038),(1470,0x1a501e00e006a024),(1471,0x6801f00d605b026007c035),(1472,0x7603ac1b60cf),(1473,0x30a13602700e006e016),(1474,0x2000f1074037c19e0b0),(1475,0x1d60de06e036c15c09e),(1476,0xdf06b026012e092),(1477,0xb303c01d40e606b0320168034),(1478,0x6c035816c0aa049),(1479,0x10107883ac1d20ca),(1480,0x6e83501900c5),(1481,0xfc06b03500f8053),(1482,0xb201b00d6044),(1483,0x3a81cc0d405b02a00fe054),(1484,0xb201f40d6044),(1485,0x13603f815c06e019),(1486,0x1f80ec07483981b60c5),(1487,0x6f8270136092),(1488,0x5a80e206c035819c0c404a),(1490,0xfe07501f80fa06d),(1491,25636626526),(1492,0xe606f835818e0c2),(1493,0x78839c1920c6),(1494,0x75832815c0a2),(1495,0x75837c19e0a2),(1496,0x7883ac19409c),(1497,0x73831815e0a3),(1498,0x2c80ea05b01f4088036),(1499,0x14003e80f8070030),(1500,0x14003e80e006e030),(1501,0x1d00df06c033c192088),(1502,0x1b00d706a830c12c094),(1503,0xec075832815e0ad),(1504,0x7f03681ac05f),(1505,0xb605a02a00f2039),(1506,0x17805b02d0150079),(1507,8523817054),(1508,69827109306424),(1509,98967321780281),(1510,27985240146),(1511,0x15402d81540a404d),(1512,53881573122089),(1513,0x10007e83ac17809c),(1514,25703497810),(1515,0x7f03101780a4037),(1516,27918327902),(1517,0x10007c83a016e099),(1518,0x8d8108044012),(1519,0x7103380f006e029),(1520,66527030820917),(1521,0x10007c832416e099),(1522,0x7c83c41d2066),(1523,0x10007c839c1ae0c9),(1524,0x10007c839c1aa0c9),(1525,0x7f02d80fc03f),(1526,0xb604c02100b004401b),(1527,0x10007c835c16e099),(1528,0x10007c835416e099),(1529,0x1a808402e01600ac044012),(1530,0x10007c83c41ce0b8),(1531,8120606761),(1532,0x14003880f806a029),(1533,0xfe04e02600fc05801c),(1534,0x13603f80e006e016),(1535,0x14003f81c406a029),(1537,21542985838),(1538,0xdd06d03501980bd),(1540,0x9a00e006a014),(1541,0xd081880b6043),(1542,0xd081ac0b6043),(1543,0xf906f035c16e099),(1544,0xde06b835416e099),(1545,0x10007c83a01ae0d5),(1546,0xbc02d0150079),(1547,0x2020fd07583781b60ca),(1548,0xc6816c0a6022),(1549,98966449619093),(1550,0xf906b83540be017),(1551,0xc281540a6022),(1552,28253265961),(1553,20871290921),(1554,0x78839c1ae0c9),(1555,0x59026805502980e006a024),(1556,0x7c839c1ae0c9),(1557,0x7803980fe06f),(1558,3137851),(1559,0x164036011006a029),(1560,0x15602f015c0aa046),(1561,0x4a009203801800a404c019),(1562,0x13402a80e006a01d),(1563,0xd281880ae055),(1564,0x15602f015c0aa016),(1565,0x7603ac15a0a3),(1566,0x3e41d00d70680324188088),(1567,0x10007c839c192099),(1568,0x7503580c6056),(1569,0x1640360154092024),(1570,0xf205c02a80e006a013),(1571,0xb304a00ce06201c00bc052024),(1572,0x6f03701b601b),(1573,0xe706b831c15c09e),(1574,13020618914),(1575,1589431),(1576,0xfe06b03500fc053),(1577,11544125607),(1578,0xc481540a6022),(1579,0x7803a80fe06f),(1580,0x7803a81cc06f),(1581,0x23005501c0074032008),(1582,0x7502d00c6034),(1583,0x11a02d0070036017),(1584,0x7d02e00e006a029),(1585,0xfe06702b814809e046),(1586,0x156037815c0a404f),(1587,0x19c0aa04901e00e006a029),(1588,24092885074),(1589,0x15402e015406a013),(1590,0xd081880b6057),(1591,0x4a80de06301700b0056022),(1592,66524480446505),(1593,0x1b80d506202d0136098),(1594,0x3781b80db06a8310168098),(1595,0x15602f015c036013),(1596,0xdc06c03541960c8),(1597,0x15602f015c02a013),(1598,0x10007c8354170099),(1599,0x33a06e03381780ae046),(1600,0x1fc0fa05b02b815407c035),(1601,0x6883381960c8),(1602,0x28007d01c00c003a019),(1603,25502392365),(1604,0x3701aa0bc0500274134093),(1605,0x73831816e0af),(1606,15839617067),(1607,0x4041e20e905e02b41540a4),(1608,0x1b00b804f026412c088),(1609,0x1b80db06502d0130095),(1610,0xeb06d832c144092),(1611,0x5f41b00d703f80f8070037),(1612,0xa204e026012005801c),(1613,0xd081ac0ce052),(1614,3121463),(1615,0x17e03f81c40d603e),(1616,0x16403881ac0aa049),(1617,0x17903881b80d8050),(1618,23958667346),(1620,0x7f03881ac0bc044),(1621,0x2fc0ea07301fc0e205e),(1622,0x6b032c1900c7),(1623,0x7682f416809c),(1624,0x28007101f00f007002f),(1625,22884925522),(1626,0x2fa05e02e016c0a404a),(1627,68727060471849),(1628,0x17d03881b80d8050),(1629,0xb404e026012e095),(1630,0x76837417a0ac),(1631,0x3981be0d806b832018a096),(1632,0x26803c01c00d4032013),(1633,0x1f20e705b82a4148088),(1634,0x13601c00dc05e016),(1635,0x18802f811c07e02e),(1636,0x5b026c130097),(1637,0x7f835c19e0be),(1638,0x71035814806a029),(1639,0x16503881b80d8029),(1640,0x7f03881ac088029),(1641,0xd281f406a029),(1642,0xf207103701b00a0038),(1643,0x7d038819c06e029),(1644,0x1fc09803f015c06e017),(1645,20871659602),(1647,0xe606b033818e0c5),(1648,0x6202900e006e016),(1649,0x7e833017a0b5),(1650,0x19c0ae047017008803c012),(1651,14966595740),(1652,0x5f82d815c09b),(1653,0x6e036c19e09a),(1654,0xaa0450160088038012),(1655,0x5500b805702a811406a025),(1656,0xf906c03241700a9),(1657,0x3e41d20e706b033818e0c2),(1658,0x1b00b804e0264128088),(1659,0x7c03c01c00d4060024),(1660,0x7101f00f006a029),(1661,0x6841bc0dc06d81fc078037),(1662,0x13403e80e006a014),(1663,0x2c81540360154092014),(1664,0x10007c8360152099),(1665,0x10007c835c152099),(1666,26106159122),(1667,0x3601ae0b804e0264128088),(1668,0x9a00e006a02d),(1669,25502392428),(1670,0x5c026c07103600e006e02f),(1671,0xde06b8324132096),(1672,0x55028005702a80f807001d),(1673,0x15402b81540a204d),(1674,0x15402e016c0aa014),(1675,17113538623),(1676,0xbc81880ae055),(1678,0x1b101c00dc04c016),(1679,0x7d03c81ac078038),(1680,0x6702f015c0a4049),(1681,0xfd06d8354188094),(1682,0x26c07f01c00dc03e019),(1683,0x17c03e81b009a045),(1684,0x1ce0c605b02b81500a2),(1685,0x17c08e04201f80b8044012),(1686,0x5f80fe05a02b00f805c01e),(1687,0xf907383601700a9),(1688,0x6c03581700b605a8264128088),(1689,0x13602b80dc06a01f),(1690,0x28007d01f00e006a030),(1691,20871700562),(1692,0x2cc06e03381880be04f),(1693,0x78839c1520a6),(1694,0x3601ae09c04c8258128088),(1695,0xe8073831815e0a9),(1696,0x15403e816c0aa014),(1697,0xfd07c83c41ce0d8),(1698,0x17c03e816c0aa03c),(1699,0x2ac05e02b815406e019),(1700,0x14001e00e005e027),(1701,0x26803c01c00d404e023),(1702,0xfa06c01f00f0070030),(1703,0xbf01fc04201f),(1704,0x7f836c19e0be),(1705,0x17e03f816c0ae03e),(1706,0x1fc09c04c01f80b805801c),(1707,0x1f40da05d02d015005801c),(1708,0x15603f816c0ae016),(1709,0xb20124086024),(1710,0x17e03f81ac0ce03e),(1711,0x17e03f819c0ae04f),(1712,0x17e03f816c07c01f),(1713,59380540547113),(1714,0xdb06c035c13e096),(1715,0xea06b03501900b405402600d4038),(1716,0x13401c00d4046014),(1717,0x15602b814809e016),(1718,0xaa04501a8094038012),(1719,0x7802f41620ae),(1720,0x3541920a004c8258128088),(1721,8120975442),(1722,0x3641aa0c905a027012a092),(1723,8121049170),(1724,0x17e03f81b80b6057),(1725,0x76832018a0c2),(1726,0xe204e02600c403c01c),(1727,0x7c83a41b20b00548298148088),(1728,0x9b03981ac0b6054015807c038),(1729,0x3c01cc0b605a02a0078034),(1730,0x1e00ea07302d00de034),(1731,0xbd05a026012a092),(1732,0x13601f00dc06a026),(1733,0x7903881ac088038),(1734,0x26806d03180f0070035),(1735,0x26c0fc05b01f0070026),(1736,0x31017e03f80f8062021),(1737,0x39c1ae0d506482d8130092),(1738,0x16403e818809a049),(1739,0x74039c15e0a9),(1740,0x78839c15e0a9),(1741,0x10007e83ac1b80b5),(1742,0xd086240a4012),(1743,0xf906e035c1aa0c4),(1744,0x7c82e416a089),(1745,0xf9073836016a0a9),(1746,0x1b101f00f0070030),(1747,0x16a03881b80d604a),(1748,0x10007c83a016e0a9),(1749,0x10007c83c416e0a9),(1750,0xdc06c035416a099),(1751,0x6c03581700b60500278132088),(1752,15571148871),(1753,0x1880ae05201f00e006e019),(1754,0x33a06702f015c0a4049),(1755,0x7d03881880b8044),(1756,0x3e01b20d606a832012a093),(1757,0xb201f40d6024),(1758,0x75032c18a09f),(1759,0xe206e035819c08c044),(1760,0xbf01fc0e006a03300f805c01e),(1761,66528037658660),(1762,0xeb06f03701b60c3),(1763,0x3c01ac0a803e819c0ac035),(1764,0xbf01fc0e206b),(1765,0x28007d01f00e006002d),(1766,68726724927529),(1767,0x7902e015c0aa049),(1768,0x7902e015c0aa044),(1769,0xf9074036016e099),(1770,0xbe01f40aa01d),(1771,0x5f82ac07f02f015c0a401f),(1772,0x28005d01f00f007001d),(1773,0x10007e83c41d60dc),(1774,0xe6067032c1900c7),(1776,0x18403881b409801c),(1777,25233924137),(1778,0x1f409c04c01e80b803c01c),(1779,0x1f20f10738354170099),(1780,0x7c839c1920c6),(1781,0x2c80ea05a02a00d8044),(1782,0xd081b00ce044),(1783,0xbc81b00ce044),(1784,0x17e0b301fc0ce02f),(1785,0xbc05c02d4148015),(1786,0xdc06a8324132094),(1787,0xeb063830c15c0a2),(1788,0xfa07102e015c0aa049),(1789,0x7d03600e006a014),(1790,0x13603f80dc06a026),(1791,0x14003e81c406e029),(1793,0x13401e00dc06a024),(1794,0x73032c1900c7),(1795,0x6602b0136095),(1796,0x8003fc16e0af),(1797,0x3381880bc05702a80f8070037),(1798,0xce05e02b815406e035),(1799,0xfc06f036c1a80c5),(1800,16107839691),(1801,0x1f80f006f036c1a80d1),(1802,2974055),(1803,0x6d03500fa05d),(1805,0xb201b00ce044),(1806,10470252695),(1807,0xfa06c02a80e006a019),(1808,0xfc06e83501980ad),(1809,0xde06d832813c092),(1810,0x5f82d815c097),(1811,0x3c01cc0b605a02a00fa034),(1812,0x5b02a0072035),(1813,0x7d03601880b8052),(1814,0x9b00dc06a016),(1815,0xea06e83381960c2),(1816,0xdc06c033815c092044),(1817,0x3ac1b60d6067032c1900c7),(1818,0x17e0b301fc0ce04e02600b003c01c),(1819,27985420396),(1820,69827377741916),(1821,69827377856606),(1823,0x74039c16e0af),(1824,69827377873004),(1825,0x1fe0df05a01540a6034),(1826,97318457401512),(1827,14027415752),(1829,0x1d80bc05802b414802b),(1830,0x1480388134092046),(1831,27985420401),(1832,0x7f833817e0b7),(1833,0xde06e036c17e09f),(1834,0x3601ae0d505c0280132093),(1836,0xde06b835419e0c9),(1837,0x6e036c17e09f),(1838,0x164036019c0aa049),(1839,0x2000fd07583741b60b5),(1840,0x5f82b01560a2),(1841,0x4d80f206702b8138084037),(1842,1917027),(1843,0xfe071033817807c026),(1844,0x3781b00d705b0278130095),(1845,14832328855),(1846,0x1fe0de06d835c1940c6),(1847,0x7e83ac15409c),(1848,0x3e41ce0d006483181880a8),(1849,0xed05c02d415a094),(1850,0x3881ac0ce04601f00e006e016),(1851,0x7302d8150027),(1852,0xfe07802d80e003f),(1853,0xff06f836c19c0ae),(1854,0x5e82d014a0a2),(1855,0xd806a828413a094),(1856,0x1b00d505a828413a099),(1857,0xd706a8310132094),(1858,0x6e836c1aa0ac),(1859,0xfd07883ac1940aa),(1860,0xe8073833c1920a6),(1861,0x2c813403380e006a02d),(1862,0xdc06a8324132093),(1863,0x13603f80dc052023),(1864,8120606756),(1865,0x10007e83c41b80b5),(1866,0x7f837816e0af),(1867,0x10007e83b01aa0b5),(1868,0xff07c83c41aa0c9),(1869,0x10007e83c41aa0b5),(1870,0x5b02600f2039),(1871,0xf906a832416e0a9),(1872,0xf906f035c1aa0c6),(1873,0x7c82e416e089),(1874,0x4001f20f007302d4150099),(1875,0xce06202f015c0aa049),(1876,13020602514),(1877,1589429),(1878,0xe805802a4146088),(1879,0x1e20ec074034015e0a9),(1880,0xff06b831815c096),(1881,0xf806b03501900b8054026412c094),(1882,0xe706b83241520a6),(1883,0x3c01d00b805702a414c088),(1884,0xdd06a026012a092),(1885,0x5f02740de06d81f407c03c),(1886,0x1d80eb067030813c092),(1887,0x7603ac1b60c3),(1888,0x2000f1074034015c0a8),(1889,0xde06b831816e093),(1890,0x2b40cb02f01700b6052),(1891,0x2000f1076034017e0af),(1892,0x73835c1860a6),(1893,0x73835c16e0af),(1894,0xe706b831c144092),(1895,0x1f40d805501e00e006a019),(1896,0xe706783241520a6),(1897,0xe7064830c16e0a9),(1898,0x17c0b805b82bc152096),(1899,0x7f837c1ae0be05c02dc152096),(1900,0x1b00d506202d0130092),(1901,0xff06702fc16e0ae),(1902,13020618898),(1903,0xbe80f807801a),(1904,0x7d03600f806a01a),(1905,0x16503881b80d6029),(1906,0xff07e83c41aa0b5),(1907,0xd706a831016a099),(1908,0x1780b805a82b4152094),(1909,0x3f41ae0d505c02d4152099),(1910,0xdc06b835416a099),(1911,0x3701aa0c403c80f0070035),(1912,0xea06e036c18a09a),(1913,0x10007e83c416a0ad),(1915,0x6b02d8136097),(1916,0xf1075836c19a09c),(1917,0xf1075836c15809c),(1918,0x3e01e00ea06b03500b8044),(1920,3080440),(1922,0x1fc0fd07c03c01d80dc),(1924,0x1e00e606401c00ae047),(1926,0x3b01d60db066030813e09b),(1928,0x7e03e01d4044),(1930,0x7e03a80f8063),(1931,0xb203a80d8044),(1933,0xf2055029011006a019),(1934,0xe906f035c1920c5),(1935,0xf006b03500e0053),(1936,0x16603701ac0ce026),(1937,0x5001cc0b405401c40cc03e),(1938,15503769763),(1939,0xe7067031817e09e),(1940,86871821688978),(1942,0x1f80f007501e40c4044),(1943,0x1d20dc06a832418a094),(1945,0xfe07e03e01d80e907303401900b0),(1946,0x1d60de06e836c1860bf),(1947,0x7c02d8072035),(1948,0x7603ac17e0af),(1949,0x7301fc0e206f),(1950,0x17e07803980fe03e),(1951,0x7803a81cc0d405b02a00fe054),(1952,0x2fe07f035819c06e029),(1953,0xbc02d8130079),(1954,0x7e03c01d406d),(1956,0x61028812e095),(1957,0x1fc0fc07c83c01b00b8),(1958,0x1be0d9067032018e0c2),(1960,0x13407e02d015007c),(1961,0x13a05b00f005401a),(1962,23958888556),(1963,0x17c07803a80fa03c),(1964,0xdc06d83601aa0ca),(1965,0x2cc071035819c06e029),(1966,17047150760),(1967,68727597793336),(1968,0x1f80f807803a81cc044),(1970,68726725296196),(1971,0x3501780b805a8290138098),(1972,10604470421),(1975,0x3e41d20e706302d815c0a2),(1976,0x7602f01680b005682a81500a2),(1978,0x1f80ea07301fc0f806f),(1979,0xd6067032018e0c5),(1980,0x6782fc16c09e),(1981,0x2cc0f0075039816c0a8),(1982,0x1f20de06b831816c09b),(1983,0xd706102dc144097),(1985,0xd506102d4144095),(1986,0x16703f81ac0ce03e),(1987,0xd50648314144092),(1988,0x3a41bc0dc06d835418a09e),(1989,0x1fe0eb06e036c15c09e),(1990,0x6e82fc136092),(1992,0x3f01e00e605b02d0150034),(1994,0xff06d83601ae0c6),(1995,0xea06d831417e09f),(1998,0xfc05a02a00f8025),(2000,0x73831816e0a9),(2002,0x3f01e00e605b02a00f8035),(2003,13020602530),(2004,0xc205c82d8150098),(2005,0x7e01e40d805c),(2006,0x1d80bf05e02bc15a0a4),(2008,0xf007503980fe06f),(2009,0xbf03980fe06b),(2010,0xde06d832018a0c2),(2011,0xfd07582f415a09c),(2012,0x6e036c19409c),(2013,14966546581),(2014,0x1f80f807502d0150078),(2015,0x1d40e906f03701b60c5),(2018,0x7f038819c06e029),(2019,0xf805b02d00f2039),(2021,14966554779),(2022,0x7e83a81be0dc06d83601aa0c5),(2023,0xd405b01fc0a803f),(2024,0xab03f01cc0d606401f00bc052),(2025,0xfd07582f416809c),(2026,0x13a03e80d405401a),(2027,0xe605b01fc0cc03f),(2028,13020446869),(2029,0xec075830815a092),(2030,0xab03981ac0d406401780a8052),(2031,0x7603ac1be0dd06d833815a09e),(2032,0x7f83b01d60df06e836c19c0ad),(2033,0x7f83b01d60dd06d833817c0ad),(2035,0x73831815e0a9),(2036,0x6e036c194095),(2037,0x1d80eb0660308138092),(2038,0x4d81cc0d605b02a00ac038),(2039,0xeb06702b415609e),(2041,0x1f00c205c82d816a0a8),(2042,13892804757),(2043,0x3a81d20dc06d83601aa0c5),(2044,0xb281f40d8035),(2045,0xea06e036c18a095),(2048,0x2f80f007302d00fa066),(2049,0xdb061028813e09b),(2050,0x7603ac15e0ad),(2051,0x6a830816a095),(2052,0x6a832413c09c04c8258128088),(2053,15839617187),(2054,0xec075833015e09c),(2055,0x3e01e00e605b02a00f003c),(2056,0x3e01cc0b605401e00e203c),(2057,0x1fe0ea06e036c18a09a),(2058,10805821595),(2059,0xe606f832018e0c2),(2060,0x7301fc0de06b),(2061,0x3e01d40b605a02a00d403c),(2062,0x5001e00b605400f806c035),(2063,0x3501680a803e81c40ce054),(2064,0x7302d80cc03f),(2065,0xea05b01fc0d403f),(2066,0x3f01f00ea07301e008803c),(2067,0x7f83e41e20be),(2068,0x13407302d0150066),(2070,0x2fc0f007503980fe05e),(2072,15704498285),(2074,0x4001e20ec068033815209e),(2076,0x2ac06702f015c0aa049),(2077,0xab03a81cc0d606a03200d405e),(2078,0x17c0b705802bc1540a9),(2079,0x3e01e00e9073832018c0af),(2080,0xd405a02a00a8025),(2081,0x73831815e0ab)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441063 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35401385ad0d75 0x1c00284f306b2 0xc2c2788511123a 0xde478e858f12b2) (w 0xd4c0da842106f6 0x24645ce84b302d6 0x5ac0518b9d0966 0x23841ac8f1086a7)) (q (w 0x15fc3ea412b8256 0x142c210837b0b0e 0x1a4c1a981b50256 0xb5a095c0a302d6) (w 0x354013800714e2 0x5ac2788375000a 0x10844b6850d16ae 0xd4c0958583036a))) (q (q (w 0x28e0b580a30d26 0x3882095c0e91189 0xfcc016416b8042 0xb5e3018ae2836b) (w 0x1224248807109a1 0x12ce70284b486f7 0x1aee2488d750911 0x12423eac39306ad)) (q (w 0x14dc34549199d0a 0x256674284ea92af 0x1a0473c85f91fad 0x4dc48b4ae18d0a) (w 0x2b8e17882da922f 0x2e763a18c8d05b5 0x24625d1c0d109d5 0x3a146394c0180e6)))) (q (q (q (w 0x16dc5ce4c0792b2 0x26ac4e182f111ea 0x3dc2784b9d8fba 0x12d41e184ae98e7) (w 0x11ae000846a994f 0x236266ec06d04e5 0xbac2f44d1b898a 0x35d647c88648bd3)) (q (w 0xa9e1498cdd054d 0x38b4088803711d9 0x1ac2484cdd956a 0x2641c980089bbf) (w 0x13cc4a584e89c03 0x296c425494b9496 0x1ed44d5894a94b7 0x10d408d852c9297))) (q (q (w 0x388662a87509c33 0x122424884c51835 0x1a0c7108cc69c7b 0x1f6c4be87dd139e) (w 0x1f8c49881750ad6 0x1c4c62382b10c82 0xac432087e31262 0xbe419f417582be)) (q (w 0x1eec36886cd1a9e 0x7d60fa85d70f72 0x1b443dc8e8b0bad 0xc7c0fa42f98562) (w 0x1ca40ba860d05f2 0x1f9c35f87db12fa 0x1f8c4988713188e 0x27342b08701081e))))) (q (q (q (q (w 0x57c15886410fba 0x125c1a7838c82eb 0x1d6c3a881f5886a 0x10d40bc82f98daa) (w 0x25f45418d5d0236 0x1f743f187db1262 0x180c3208323139e 0x103e59783ab056e)) (q (w 0x2a0c6f887a91ab9 0x36ec5458a4b14d6 0x27344d5893112fa 0x175e3ee87e30fb6) (w 0x10d418e811b05f1 0x24c44be8a831aba 0x19043ee87e30fb6 0x165c207883085f3))) (q (q (w 0x464296440f9156 0x5ec2b7827f093a 0xda42e9855c893b 0x140407586648f53) (w 0x3ae29588e90d8e 0x22b224ec2b70939 0x37546aa440f881e 0xd6456283528a03)) (q (w 0x1ee611d8dca86a7 0x14b23ddc3f1084d 0x46c2b5843501d6 0x37c44d589890cfe) (w 0x1f6c4be87e31262 0x15143ee89cd0f52 0x174c6938e1a81d7 0x1992545c9ab139a)))) (q (q (q (w 0x1f744d582ff1bb2 0x2d62562c7e70d7e 0xcfa623c1790c1e 0x26fc474810f05d6) (w 0x13546ea86c701d6 0x1afc3ed897d1356 0x1f8c4988c470fce 0x1f744e687711516)) (q (w 0x18fc15b88b3110a 0x217a087c8ab1062 0x135424e877184a2 0x311c2a287db120e) (w 0x25f44df87e31262 0x5d442483150fb6 0x18542a2865d0b36 0x20c415b8641110a))) (q (q (w 0x26ec207810f1156 0x338c33d410f9062 0xfc4229842682eb 0x26ee4dd8830893b) (w 0x377c2488f0d1e51 0x29a2693c4eb1b8a 0x55c28e8d2709e6 0x18fc051840f021e)) (q (w 0x15141a984909aab 0x3a144ac8e071432 0x43c28e8d550bba 0x14242134a19881e) (w 0x176c1f8845306e2 0x109c50c88aa884f 0x26ec2cb840f021e 0x30040398f2e88a7)))))) (q (q (q (q (q (w 0x5d40ab49bb9d0a 0x109c229850b0bb2 0x43e2cb840f021e 0x22c2207c3f90fa9) (w 0xc74280410f821e 0x140622a8f3288a7 0x22f443e8e5d111d 0x28661fc878a8fab)) (q (w 0x2c4a006c00d0769 0x7641064d559426 0xfdc2804dcb82ca 0x924010858d09d2) (w 0x140628e816b021e 0x24ee31f893b0fb9 0x372a693c0211a4d 0x371412480090612))) (q (q (w 0x376402084909bb3 0x43c6aa84eb1a4e 0x22cc28e85010146 0x349e0aa8df28a03) (w 0x112438286f30d99 0x1a9c4aa85d502c6 0x151454583670282 0x22ac43988850012)) (q (w 0x2e041e54141939a 0x13a406881ee8e0b 0x3ac5ce41ef89d6 0x22ac44281410602) (w 0x7bc3ee89ab09aa 0x1f744d589b309e6 0x1474087858d033e 0x3ae31f85011d7e)))) (q (q (q (w 0x13a41f88e070921 0x22ca0a0ce8512b2 0x28c28e814101d6 0x397444240eb8a02) (w 0x1f744e688731156 0x2d5c24841418c7e 0x256427480f303df 0x43c2c681411d0a)) (q (w 0x2de42ee85b70a3a 0x87c70c40eb81d6 0x22ac2eb88ac8283 0x60a280c0eb0c7e) (w 0x1c2c2028147064a 0xe0408d86d50ece 0x357410f8435198e 0x24c44be8a7d1506))) (q (q (w 0x1f743f187db0f6a 0x21f47ba863f0237 0x135428088bd118a 0x2cbc087858d033e) (w 0xc02075c8b101d6 0xb210fc5c511ca 0x3ac5d34405831a 0x72c16f40eb9206)) (q (w 0x3ae07588b085bf 0x10d648186fd0d01 0x392a280c0c31569 0x55416e82e105c6) (w 0x22142968a95022a 0x183c31f87dd0e82 0x176426a867f0872 0x2bbc48e82490a8a))))) (q (q (q (q (w 0x18fc43987db12fa 0x1c2e55a88488baf 0x18fc3ee87410cfe 0x17640ba84eb0186) (w 0x239628e84e907e2 0x1a0c2b5814116b1 0x125426a85d711ca 0x1f8c49887db12fa)) (q (w 0x50645585450c7e 0xfc425d81751835 0x13ac27484890922 0x14742ec81410a16) (w 0x21cc6e788848283 0x175e2c684f30bae 0x21cc53ec9e31129 0x18fc3f1893111ca))) (q (q (w 0x504455858d0bae 0x5062c685d90146 0x12441f88f0d1ed1 0x142c27584e91b8a) (w 0x14740a085d90146 0xb94156833c8283 0x3ac0a0810e8baf 0x3ae4588bc71162)) (q (w 0x46a006c6c30019 0x21cc31f88ad0c06 0x2cbc2c6819f09aa 0x3ac21a810f01d6) (w 0x1d42075c8b11156 0x43e4e68729184e 0x216208dcb79177d 0x43c4cb414188b2)))) (q (q (q (w 0x124221ac15f0562 0x272c59280f51de2 0x142c51d8ddb0cea 0x239611386348d87) (w 0x22d25cecb790e09 0x189433d40eb81d6 0x307c3604bbf8cf2 0x13146d64bc78d8a)) (q (w 0x18d464185b0983f 0x17e01a805e984f 0x331e44d81ed113d 0x3aaa6e7c9b31041) (w 0x7b44574b6196c2 0x376607588ab1166 0x6e00d87950a09 0x22d2282ce731d09))) (q (q (w 0xbe45b147959bb2 0x37ce72f8d9a9bb3 0x230415c82f9139d 0xae67d888b9103a) (w 0xbe63ed897d15dd 0x37cc7d889cf8c7e 0x381e3ca80eb0d42 0x22c270cc1691ecd)) (q (w 0xbe43204e079c0e 0x14441038bd285f3 0x3ac3ca86a1123a 0x39263a38e6e9c43) (w 0x2f4a17cc29305f1 0x3ac3ca86a10a22 0x31543cc85d69caf 0x1d444be86bf02b2))))))) (q (q (q (q (q (q (w 0x1f743ed87e7021e 0x1514156863f062a 0x43e45c884f1116 0x212a3cccaef1e76) (w 0x270c4ef8641055a 0x5c43cc88011576 0x3976087800f037e 0x19043ed897d0f31)) (q (w 0xb8c1018e5d0526 0x142c48e8e211cae 0x1e5407585910b26 0x23fc33d47999c0e) (w 0x213c172810e9c43 0x395e2a28a8e821f 0x55472b8e911095 0x3ac35086789caf))) (q (q (w 0x43a72ec7990f2a 0x19d447f80ff0922 0x1f744e683530d42 0x213c2a282ad0c82) (w 0x381c3ca80eb1172 0x2dd272fce5d0f32 0x25f45778685137e 0x1f6c02d87290e82)) (q (w 0xab4320895f0fba 0x39e64258887062a 0x1e5217cc5f905f1 0x3ac35087990cea) (w 0x277c17c8b5c9d23 0x1f8c3e489310c3a 0x395c31f85f9001e 0x3ac2c885931c0e)))) (q (q (q (w 0x23fc07f8df51cf2 0xb8c72f8e910b6e 0x164426a87991cba 0xbe6703879501d6) (w 0x19e23ccc6770f29 0x1a843cc88ff0a22 0x380a3ccc0eb0f2a 0x1c3438f818303ce)) (q (w 0xec0a382190d62 0x27941a782dd05b6 0x2aec36e874113be 0x2bbc40087ff0e56) (w 0x17e42a28851062a 0x22ec464879905c6 0x164c0cf859b05f2 0x22b217cce0701d6))) (q (q (w 0x3764456434f8b72 0x286c15687db12fa 0x2d7626284888f33 0x2cbc1d587991091) (w 0x3ac2c88e0705f2 0x29da17cc8b11156 0x25f46d38a9907c6 0x1e663ee87db0f6a)) (q (w 0x29de116814f0339 0x8d43d08b1b037d 0x1ae44da880102e2 0x2bba35cc5b9205a) (w 0x25f4285810f0bf2 0x1e54075863f0fb6 0x1144cc410f9c0e 0x3c124dac4eb194e))))) (q (q (q (q (w 0x22ac0758795021e 0x32ac3ac81f4821f 0x1643f28d6918aa 0x86469541f58566) (w 0x357463587c106c6 0x16e4531894d16c6 0x27944ef81f51036 0x1ca43da893112fa)) (q (w 0x1f8c3ed89cd1312 0x2124442863f0fba 0x30d20facfb1115e 0x362c3ee8d6d0e52) (w 0xacc5298dc3188a 0x212c40c88b7110e 0x18fa0fac1f51172 0x866427884d0f32))) (q (q (w 0x7d2159c3ab0571 0x13cc285891d0bc2 0x101c2158c9883eb 0x386c30d89e502c2) (w 0x27343e4893112a6 0xae62fc87dd0fc6 0x3ac45747598c7e 0x23fc06d88490eb2)) (q (w 0x1e54703810f0b6e 0x1d6607585910756 0x2b92159c5450565 0x60c1c682a10632) (w 0x1dac38387570da2 0x84c215844f0692 0x186c4f289df02b2 0x5c4a98e1b0c3a)))) (q (q (q (w 0x27343e48931120e 0x1f743f187db0572 0x16dc0cf82b30c7e 0x7d43ac8fb10432) (w 0xbe42c983ab021e 0x3ac2c887951c0e 0x3ae60d848c802f 0x5e45880171155)) (q (w 0x1064087cfe90921 0x19e433a8ce30846 0x14c6b641f58a16 0x5e00b88b48433) (w 0x17f45ac82130c39 0x37d2109c9310f92 0x18c00442b380de 0xae60b58efa80c7))) (q (q (w 0x40c4e282bd1fe5 0x5ac75f82b90202 0x394434942f98b1a 0x52c272827305aa) (w 0x40c5c085af0b5a 0x163417c82b90202 0x2216ac16b002e 0x30405b84cb011e)) (q (w 0x3f413981670376 0x3afc15c81010206 0x26cc43e4101858e 0x3e5444a8dd106ce) (w 0x134c75f8b81074a 0x18fc3ee89ab0202 0x13cc00b82d50b2e 0x40449d888e8203)))))) (q (q (q (q (q (w 0x1a5c6f9410189e6 0x40600b810102cf 0x116415ccbcd1155 0x16b41fc8fa685ab) (w 0xd2677d8c3b05f3 0x1c1429c8f0d09d5 0x3afc00f81011f4e 0x1a32080c349002e)) (q (w 0xfe42da83499cc2 0x342c485438d9f4e 0x26ac3468e510c37 0x16d41fb863f0fba) (w 0xaf430d414b8296 0x255c72842bd84e6 0x52c15e47078d1a 0x18fc3ee89ab00da))) (q (q (w 0xf645d4868a80db 0xb8c0368011099e 0xde4383890b0cc6 0x16dc2cb838d000e) (w 0x176c2ee8b790c4e 0x2d3431f87dd1356 0x5c0b381010c4a 0x52e0dd827280db)) (q (w 0x13942da81db1cc1 0x1a3434589570a72 0x3fa20ddc5dd0c4a 0x19e03381db992a) (w 0xaf65a58c39110d 0x52e163814b0179 0x4f408284e70b69 0x14e415e807b0296)))) (q (q (q (w 0x1a343458e610a3a 0x94c0338b4d112a 0x21cc3ea866305c6 0x1b42c684cb0376) (w 0x27342ee8b790b6e 0x1f6c3bf87dd1356 0x4043128b4d0c7e 0x3e9a033c01702ce)) (q (w 0x1b600b86891e6a 0x30ec0368d511fc5 0x377c0ed406d802e 0x255c7f041018922) (w 0x30ec080806d0d16 0x1b600b80670146 0x1b4080c9bb0045 0x1b60338597084e))) (q (q (w 0x75c12a8c951759 0x52e0b48c3b041a 0x52c0b3c1fd1235 0x43a0a5c0230492) (w 0x52c0ddc3f10a12 0x74600414b8146 0x28c036814b03b7 0x1c1a4406d80ce)) (q (w 0x26ec5ab83750b6a 0x2de42ee85db03b6 0x5c033806d0c4a 0x1a4c7298b8680cf) (w 0x323c0eb892500db 0x5ac1848c3b02da 0x3eb4016414b802e 0x255c345868d0a72))))) (q (q (q (q (w 0x30ec0b683090296 0x1394542414b802e 0x52c34b868b0b5a 0x13945c7414b802e) (w 0xaf600f8efa83fb 0x16ba1a4c9b31215 0x7f434943799cc2 0x5c033814b06f2)) (q (w 0x7f41bc868c83fb 0x19c0a580172016 0x2a3424d882a83fb 0x96442f90290a8a) (w 0x3442758533112a 0x24c43ee87291796 0x30543ed89070fc6 0x242c17582da871b))) (q (q (w 0x1a4c0e5830d0662 0x2438285390b5e 0x8c75f8741071a 0x1f740a580a3093a) (w 0x19c2cb81fd182a 0x247454241fd802e 0x19c00b814b03fa 0x5ac80583788297)) (q (w 0x7f479c806c83fb 0x1b600b86890d2e 0x14cc44a82d51109 0x18fc3ee806d0d26) (w 0x75c15e406d802e 0x91c31a8c2708aa 0x1a2c29b8539005a 0x5c036814b0b1a)))) (q (q (q (w 0x92422a863480db 0x3be20a5c91d0a1e 0x10424741fd803e 0x111c1fb83c309e2) (w 0xcc41a440418146 0x3cd40048041005a 0x30543ee89ab0c56 0x5b464781d709e6)) (q (w 0x19c184858d1876 0x1b474280170d2e 0x1242020c0170d26 0xb5678682bd9ed2) (w 0x28c0208dc509d6 0x3a12020c06d084e 0xd2629c85371fbe 0x4f21bcc1d7191d))) (q (q (w 0x1a42458105098a 0xde4011838d81a2 0x3afc01684270012 0x14e4382816d0692) (w 0x28c2c680410a6e 0x1a5c033830900da 0x35544594041802e 0x126e00b8697088f)) (q (w 0x371427587bb05a9 0x18ac03680a30936 0xde40eb81ae85ab 0x1a424841af8c5a) (w 0xb400481af0046 0x1c141a48ebf0f76 0xb5429b85390d12 0x18ac18480410b2e)))))))) (q (q (q (q (q (q (q (w 0x28c03380170d2e 0x5c345804180da 0x6be123802c80d3 0xb562cb84552069) (w 0xde61848fad0d19 0x241bc838d1df5 0x1c140b683091d7e 0x28c16a858d005a)) (q (w 0xd2429c853703fa 0x19c036804100d2 0x1b402086c3002e 0x1a6704802c8083) (w 0x243a036ce370fb9 0x118c232815906ca 0x2a3c70d82ad1d16 0x214c7e8889f0a8a))) (q (q (w 0x1dfc03688bd10fa 0x1f743ed89cd0e52 0x1a448541fd8c7e 0x14e40fe858d1a16) (w 0x26ac4ab868b0a3a 0x16dc033863f0fba 0x5c3128b4d0bb2 0x1060208b7901b6)) (q (w 0x342a033cca70965 0x26ac45981fda062 0xd2631f82d58fba 0x5c34b83798082) (w 0x126e818806c871b 0x4b4094806709e1 0x2bd41fe40678a66 0x22044f1886c893b)))) (q (q (q (w 0xe3434544b3910e 0x17940a544cf802e 0x1194487414b923a 0x210c7ee85c502b2) (w 0x157435380db06ca 0x2a142db89cb151e 0x1f744e688950e32 0x176e31f87db0efe)) (q (w 0x21046e88cef14a9 0x26242ed886d10de 0x176e31f87dd0e52 0x189e54289f5177d) (w 0x210c28385c50f25 0x157435380db081a 0x197454285b71396 0x36e31f87dd139a))) (q (q (w 0x21bc283c4590d81 0x36c2ed45c590da 0x189c31f87db0b8a 0x147429b903b0296) (w 0x13542cb8b4d099e 0x1f6c3bf8041165e 0xe341bc86c30c7e 0x1e5c41540db802e)) (q (w 0x220421a882c8297 0x10d4546814a886b 0x2644197883e8297 0x10d6412802d12a2) (w 0x40a421a8bcb0295 0x2cbc48e8ef30297 0x241c3ee87290d86 0x52a21ac63f0fb6))))) (q (q (q (q (w 0x1b0c59784350c4e 0x1f6c48387dd0e52 0x14dc29c85330c7e 0x10406d858d099e) (w 0x10600b838d06f2 0x15ba06dc00507f9 0x11bc3a8414b91da 0x10340f880ef0a06)) (q (w 0xac615887d081df 0x18fa1bcc30d0d21 0xe3644488991a32 0x342c16d85b71919) (w 0x10d617589ab0e82 0x22c2237c93714bd 0x2de45c040418082 0x176e1788b34899f))) (q (q (w 0x8bc74384e51bb5 0x133c63988fc8c4f 0xaf427544cf87ee 0x12440948f68857b) (w 0x464297462b89d6 0x25444998a6e8a5f 0x13a23acc3870eaf 0x141c44f4793884a)) (q (w 0x1043514795911e 0x1eee7c482bc8f33 0x3e5470e83931511 0x143425b87d1994e) (w 0x3c7c3a847d58a12 0x48c09680be8fcb 0x5c3cc868a9237 0x24de1fb87d28f33)))) (q (q (q (w 0x24ee1c583891cc5 0x32ea4a6c54d1741 0x1fc4755802d0126 0x103c25b8ca7091e) (w 0x13c41bb90029377 0x2a261ab800894a7 0x33c1f888ff1e19 0x13ac3dd8dc509d2)) (q (w 0xb944274a8f8a16 0xc3413d885e95cb 0x2c6e6538b5f00f6 0x103e78e840f1d55) (w 0x1a4c59acfad0665 0x1e347d34b8782d2 0x30ec5c380290752 0x247433686710146))) (q (q (w 0x3aa21d4cdf3002e 0xfc40ba88ff01a2 0xea42758dc509d2 0x8d472543a9881e) (w 0xb942eb815505b6 0x19c4207c84914aa 0x1d04394891d0cda 0x23f47284b87861a)) (q (w 0x1f743458693170e 0x1e6431f87e70d7e 0x15145464b87802e 0x19c4186840e9743) (w 0x216a5dfc68b0d26 0x1f7c18788611742 0x24742f08bbe979b 0x210c5d08844977f)))))) (q (q (q (q (q (w 0x13ac0618ab51096 0x3f1c58d8bcd177e 0x1d043948a8f170e 0x1afc3ed89070fba) (w 0x1042c8863f0fce 0xea2547c0170f32 0x1042c88a8f04a2 0x151442543a98f32)) (q (w 0x2c6e1f885ac951f 0x103a5c3c56b1155 0x39443474ba1979a 0x844084871c977f) (w 0xb72108c33d067e 0x1afc207471d979a 0x1f743f387290e82 0x2f361bb8008881f))) (q (q (w 0x164a378c6f118bd 0x369a1d4c0410752 0x3542784c018be2 0xfce014800507e6) (w 0x2e8210cc2191111 0x1f9c35f87410e52 0x19c45d0c6410fba 0x3f1c199869116be)) (q (w 0x5c01483f3189e 0x1e64288891d0a16 0x31ce198869298d7 0xe32033c06716bd) (w 0x2f74066438d965e 0xb6c16e803503a2 0x257c072838d0d82 0x1f743a087db165e)))) (q (q (q (w 0x1f9c35f830d067e 0x369c42740cd8c82 0xd1c066884d1b0a 0x4a427883e307fa) (w 0x2e8417186710d22 0xb4083891d09aa 0x19043ee87b50a1e 0x31cc7e380670a16)) (q (w 0xea400b8c6b005a 0x272066c7990082 0x329c3e884bf160a 0x22046728acc820f) (w 0xd40e88109110e 0x1f9416d82dd08e6 0x257c07282190d82 0x1ca43ed8b2f14aa))) (q (q (w 0x1f8c49887dd0e82 0x19043f386bf067e 0x210c5468844806b 0x19c41bc803481cb) (w 0x2cbc0728ba105ca 0x3a547e381071dfa 0x3340158027041e 0x1041d48591002e)) (q (w 0x143c48e850b09e6 0x3de201ac7990a22 0x19b434540cd8052 0xd63cc8017006a) (w 0x354083cb530cf5 0x86663980491332 0x19c70e89b5020d 0x1c721bcc4eb194e))))) (q (q (q (q (w 0x3f1c32087dd0e82 0x11cc17280e488e7 0x38f410c8fc706f2 0xd47df84eb0186) (w 0x2cbc2c88799002e 0x2cd201ac0410752 0x1a2c5af80670cda 0x30044434067923a)) (q (w 0x1164600889681cb 0x11ce3f2875101ca 0x3e3427883e3071a 0x1f743da82550d26) (w 0x2cbc00b80670c7e 0x5a4128850b0752 0x164c3cc891d0606 0x226a033c0350082))) (q (q (w 0x398a348c8970be2 0x251445c88650c0a 0x168c1fe83470d22 0x1c761f185b70832) (w 0x1a4644d86911b4d 0x22bc48a87bf10c1 0x9bc6b781bf02e2 0x22b438e867b04e2)) (q (w 0xa401383d51d3a 0x1eec2448491183e 0x9be2748fbf165e 0x1f943488a8d01c9) (w 0x1f743da8b2f071a 0xa8443140e58c7e 0x241c13780e508e6 0x1f8c3ed87b51262)))) (q (q (q (w 0x8641f1863f0fba 0x19c27584e906f2 0x16443cc8017006a 0x1042c983a9165e) (w 0xd61878908802f 0x206a033c50b0579 0x20da072c8991256 0x20b210cc86512a2)) (q (w 0x20d42a6882b0a0e 0xc3c76f426f9066 0x219c138c2eb1a16 0x5e00b88b086f3) (w 0xe366e2900309d5 0xea62748e6b09e1 0x6a1eacc6914dd 0x27e4468447381da))) (q (q (w 0x20ec3ac88688a0f 0x2aec283459390fa 0x251c00b45078e6e 0x1c7670283a88d23) (w 0x11cc23d4759895a 0x1e66002809c88e7 0x11ce4c484731539 0x22523e8c2e51571)) (q (w 0x22b42e086031c62 0x6a2431c367116a 0x6a600583250546 0x22b42e086031c81) (w 0x253c38e8ea09213 0x27e44a587aa8e3b 0x1a4448488b4936b 0x2712348c8ab1166))))))) (q (q (q (q (q (q (w 0xfc40b5851b0206 0x1e341d484eb1e92 0x94c70784b51efa 0x1d663ac84ae8a37) (w 0x13c427480f71761 0x55c128851b1c0a 0x162c2c487590ca2 0x146e00b8691128e)) (q (w 0x217c1c3845907a9 0xf564188895110a 0x15142c5887304a2 0x55c00b85890a36) (w 0x146e00b89470b16 0x1dcc4aa8d2708f5 0x1a461b386c10f3a 0x2ae20d4c3670351))) (q (q (w 0x242641688450552 0x34c24e2cac90f55 0x27e603882cb098e 0xe1c2a2875710bd) (w 0x94444a88731062 0x1c742c5858902ae 0x5c4a385890a36 0x335c42c451b9156)) (q (w 0x25423abc88b1056 0x20dc43287e50e6a 0x2b262a28c369573 0x3fb4416829d10b5) (w 0x342c3f987371592 0x9443ab8ab90b96 0x2bfa3abc51b0a8a 0x22bc2e588731eaa)))) (q (q (q (w 0x5c3ab858f110a 0x2caa3abc8b30a36 0x17342394b0586ce 0x278c71887ab0b9e) (w 0x21fa239c45906ce 0x22d2595c89106ce 0x146c0f6c8af03da 0x165425e8b609743)) (q (w 0x1a2a5eec0170a36 0x163c634c7590c96 0x2e845eec01717ba 0x35d23abc8b30eae) (w 0x230441b88651e82 0x20c466b885e9743 0x31a6634801698d7 0x130c24782691e95))) (q (q (w 0x323e28d80170b2a 0x1654647836d1d55 0x17c44634c8f8a36 0x323c3ab4c999f62) (w 0x2479a8692991f 0x130c244848f00d6 0xdb47d34cab84a6 0x32ae1298cab1977)) (q (w 0x13c4672cf8d0d25 0xfcc22b83d906aa 0x44284806b1d52 0x76c68d8489091e) (w 0x323c65585e70146 0x5c28d85950986 0xfcc1d343d98eae 0x76c7558c8f8f1a))))) (q (q (q (q (w 0x32ae00b858f0e3a 0xdbc2f784871ce5 0x2d5c7da80a309d2 0x163c28d8cab06df) (w 0x26d2655c0170592 0x233443f88a11932 0x21cc4da8cc699df 0x22b44598cef1f62)) (q (w 0x146c655871d165e 0x5c1ec858f0eae 0x9546478008936b 0x94c5ee858f03b6) (w 0x5141af4cab802e 0xc3c13882db0076 0x1cfc42f895305d6 0x38ac3f987ed0f42))) (q (q (w 0x39d20a2cb2f0cc2 0x38544a6435f853e 0x51446588c512e2 0xfcc1d3835707c6) (w 0x78c1298009068e 0x67c12e84f31d0a 0x3d1412a81db17ba 0x163c164836f1956)) (q (w 0x9441ec89b5002e 0x1a3a0a2c51b0eae 0x514244862b0c96 0x163c16489b506de) (w 0x1d5c00b851b07b2 0x2aec28389ea828b 0xf6621285ee86df 0x141e28d81ed1165)))) (q (q (q (w 0x13ac2748e051ef9 0x1e8457f85c48eaf 0x151468587f30fda 0x221445785c58b96) (w 0x407c44549719166 0x2f766e38844936b 0x163c68587f31592 0x26d44578ac98b96)) (q (w 0x25c64b888b30b1e 0x26425683931db9 0x5c6348ca7097a 0x20dc5e8884e936b) (w 0x25c2655c5451e3e 0x5c0a2851b136a 0xd9448649718a0e 0x37ec01980df06ba))) (q (q (w 0x9c43f98f6516fa 0x216443688f7052a 0x171417585cb1086 0x51428d88af0a8a) (w 0x21622e2c8b312e2 0x2b24421882b0bb6 0x5c2c78cab0b96 0x5ec6118d8e8bb7)) (q (w 0x20ec4348853052e 0x5c2e2858f0bb6 0x17160a289710a36 0x1cdc5638e2d104d) (w 0x172c68587f30f42 0x3e942edcf91115e 0x163c653807b1f22 0x141c4b885c518d2)))))) (q (q (q (q (q (w 0x17160a2851b002e 0x2b8a486c51b115d 0x10dc0e986d50626 0x60c2b7856d122a) (w 0x1ab4354871b0e12 0x58436e846308ca 0x1cfc4de884902b2 0x1fb43d08abb0426)) (q (w 0x67c68587f30fea 0x9d421bc5cb0a8a 0x25c67b489ae922b 0x16540a289151129) (w 0x2fca48ac90d0a36 0x2124571815902c2 0x1cfc2f88693061a 0x1fcc3d089bd0fda))) (q (q (w 0x2b261878cdc935f 0x15b442b88410716 0x11944d789e30ad6 0x1b74109873f08c6) (w 0x1fd43f687371576 0x172c2a28d0b0fe6 0x118e0ac846a8427 0x26f42ae834d0076)) (q (w 0x1fcc3d086dd04e2 0x211442d82f10cc6 0x15142e589150426 0x141c236814509aa) (w 0x122201dc90d0b8a 0x84e27985b70146 0x27a201dc03b1165 0x57c1548d630426)))) (q (q (q (w 0x3942109c837109e 0x3614349833112e2 0x20c2235c8251546 0xd4c247846b158e) (w 0x1fcc3fa87a10f92 0x15142c784c31a16 0x55c10980170b96 0x171401d84c30b1e)) (q (w 0x11ae00b851b028a 0x123c0258e290fad 0xbac3f987a106a6 0x172c2358e271a16) (w 0x171426185450426 0x51400b803b0b1e 0x37ea01dc8b30a36 0x26ec80285b71c52))) (q (q (w 0x3e44742804b1f4a 0x3964244848f0faa 0x26d4634858f1e3a 0x171401d84b90a0e) (w 0xee0a2851b002e 0x5164f589331b01 0x1da01dc03b1155 0x27d433c40778086)) (q (w 0x3bcc48e8e928427 0xa7455f446b8d36 0x20c47e2885e8a0f 0x1716128851b916a) (w 0x5c01d846b115e 0xec23588ae8fab 0x16e43fd490d802e 0x24567d88ba08ff7))))) (q (q (q (q (w 0x21ca03bc0771ce5 0x338c70c49719942 0x143c288891d0982 0x163c01d87570eb2) (w 0x1b724d7c0170592 0x15740f981430892 0x21cc3d0836712aa 0x200455d84b30ada)) (q (w 0x22d42fc854515de 0x1f563ea88aa8967 0x12ce0cf825d0965 0x1f542c789af1156) (w 0x1f5600b8251121a 0x24364148d631081 0x2f424d7c7d502ad 0x32cc23b49b58a8a))) (q (q (w 0x26bc2c588ae9377 0x11cc44a49e3802e 0x17e444289e990e6 0x197426a88b513d7) (w 0x163c4f188ab0076 0x2bf24fac017135e 0x205c02c8aef123e 0x17e444288731092)) (q (w 0x13cc48fc8b51156 0x303c3ac864b169e 0x278c3ea803b13ea 0x278e00b89af0b1e) (w 0x13cc260891f115d 0x163c2c587570eb2 0x1f5400b89f5135e 0x20047d947d593c6)))) (q (q (q (w 0x3ec4456854d06de 0x247e2dc884c86df 0x22e44278c230431 0x27448144219906e) (w 0xd9c4dd48379e46 0x5c58c87d4935f 0x23fc7fd47d58076 0x13ac24480f30146)) (q (w 0x24fc285864b091a 0x5e00b803b0faa 0xee439854507a9 0x1962079c545135d) (w 0x1f5626083d5859a 0x1b7408a84590a59 0x183c39f89e385ba 0x281421c87f30fda))) (q (q (w 0x26cc2a282eb062a 0x22cc44288b504ce 0x99e27984d51156 0x196425e82510ead) (w 0x2f545d349f5802e 0x37147554abf88b2 0x1324439886315fb 0x22cc44288ab04ce)) (q (w 0x1d4439a8b9a90c7 0x225422c88170ee2 0x218c32c4ba1910a 0x22ac2a280171742) (w 0x14ac51f4863916a 0x23d46ea8c870c1e 0x1fcc5778d5f174e 0x21243a886dd0ffe))))))))) (q (q (q (q (q (q (q (q (w 0x221444a845910c6 0x22ac45a85451166 0x56e0ad80e890c7 0x38b251fc2ab00b2) (w 0xa5403d80e90e6e 0x303c260885f095e 0x27d44248a3f102e 0x22d4175831510c6)) (q (w 0x218e13388b3110a 0x27d625e8cc9095d 0x20c44a88cfb0e69 0x22d415f82c910be) (w 0x28fc16688169743 0xbac5d0884902ae 0x22cc44288b5062a 0x99e13388631156))) (q (q (w 0x1d64431c4c90cb1 0x22aa5d0c0170982 0x20020f6c8b303da 0x251c1334bd1986e) (w 0x116452788f684cf 0x22bc44a88490a8a 0x99c44288ab17e7 0x15741a684629847)) (q (w 0x1b741558cc1137a 0x1fcc40887a10e56 0x172c2a288f71742 0x1354421888b05d6) (w 0x118e611849504ce 0xbac2e582ab1d9d 0x118c4578849102e 0x99c56187590982)))) (q (q (q (w 0x118e4558c23002e 0x176a445cbf31109 0x130416684af00f6 0x99c23188ab181e) (w 0x205c2e58e1e8bb7 0x221414988af1092 0x118c455888b0bb6 0x30dc516446384ce)) (q (w 0x342c3f987a115fe 0x22ac45785450b96 0x5c32c8267110a 0x222e63588ae8bb7) (w 0x176c16482bf04ce 0x99e45988ab08c6 0x2632231c315147d 0xa7c53a45db855e))) (q (q (w 0x28fe1758a3e931b 0x205a53ac2bf0ca9 0x3343494ba1931a 0x212423188b497e7) (w 0xb3432a446385d6 0xa5414f880a9847 0x32ae18a8a3e98d3 0x248a659c2cd0cb5)) (q (w 0x6a14cc0590532 0x119453c4923881a 0x118e231881694f3 0x1cdc35f827b2039) (w 0x331e68587f30ff2 0x99a231c4631109 0x9243184cdd9632 0x33be288891d1396))))) (q (q (q (q (w 0x55a67dc69b169d 0x11ac34d8cfb19de 0x33be1338cdd002e 0x215267dc2030c61) (w 0x3cf423c882300b2 0x1d4436087ff0ee6 0x2214522889508b2 0xf8c6d388ac9a33)) (q (w 0x27941be8f7d09e2 0x1ffc55d87b51156 0x3ec44578aef1002 0x33bc68c88b519de) (w 0x34662798b2f19ba 0x2bba693cf3f1121 0x11645698d2b97aa 0x291455c8c99028a))) (q (q (w 0x22ac3fe8d27165e 0x233448a88b8828b 0x2dcc1b388d0922b 0x2bbc40087ff0e6e) (w 0x12f448a8ad31f62 0x16dc69381450ca6 0x34645498ce30cee 0x13cc6778cdd002e)) (q (w 0x55a0a2c2670a1e 0x5c0a287a31846 0x2d3c133414599ba 0xb0c0ab4145828a) (w 0x5c0a28a750caa 0x116444a414599ba 0x1b7455cc885122b 0x2d3e577880115a7)))) (q (q (q (w 0x349e45a8fb1165e 0x349c698c4c10cb1 0x5c68c8157059a 0x225268cccef19ba) (w 0x357e5778bd197a2 0x291c40d847f101d 0x2bbc40087ff0e56 0x2cbc442884905ca)) (q (w 0x349c25e88b51f62 0x33bc00b82c30cb2 0x346448e81e309e6 0x33740ab8cdd04ce) (w 0x27ae4f5889688ff 0x21cc4f58459135d 0x132445a88af110a 0x11fc60782c50cb2))) (q (q (w 0x197400b84d5165e 0x13cc1338cdd19de 0x3804256447f9a32 0x217a4d7c4bd095e) (w 0x2e8639b89eb9742 0x23aa607caef1002 0x6045b984310696 0x5fc13d808100fa)) (q (w 0x27942dc8da7053e 0x226442d881316b2 0x2aec3da8c0f112e 0x2bbc40087ff0e6e) (w 0x3ec44578885148a 0xd2e27988b504a2 0x4c46881690389 0xdf4256864f097a)))))) (q (q (q (q (q (w 0x32844ef89e502e2 0x2aec39b87a1115a 0x22144558aef1002 0x94445a8fb1115e) (w 0x33bc66e80170696 0x11fc0a28267123a 0x218c259836e828b 0xd2e16588b5115e)) (q (w 0x22141a58c37112d 0x3ec45978aef1002 0xb2c1288d31116a 0x337400b847f028a) (w 0x10642f5414599de 0xdbe5a788b48697 0xd2c33d80f5060d 0x22d47d8836e8697))) (q (q (w 0xdbe66e8b2f19de 0x12d401484bd1bb9 0x7470e80d5095e 0x13ac27480490696) (w 0x5141338cef06de 0x21ac66d898c8863 0x11fe450882318a2 0x2204408898d10b1)) (q (w 0x204c61b88949027 0x3ec457788010e6e 0x33bc66e8b2f08fe 0x1d5a409c43104a2) (w 0x204c275825113ea 0x1ffa0a2c1450862 0x2cbc3a844318fca 0x2bbc6168ab48fcb)))) (q (q (q (w 0xb2c0ab4813862a 0x5141b78d31059a 0x22d20a2ccdd002e 0x1514455436f99ba) (w 0x17e42a28b4e90c7 0xdbc67788ab115e 0x22542fc8c0e91d7 0x11c00449df9156)) (q (w 0x19c43368dcb13eb 0x33240de84eb123a 0x30f475180b3059e 0xea41c98e110616) (w 0x12bc25686590ca6 0x26a452340b3897a 0x212440b82e515de 0xdbc45785f9110a))) (q (q (w 0x23ac05987590982 0x33bc1338145002e 0xc2c1f040b39156 0x19641d48da11c22) (w 0xbe20dec4bd095e 0x6f412887570cda 0x23ac0598df304a6 0x5c1338cef028a)) (q (w 0x51652789b28167 0x6f630381811e41 0x15b2133c5fb11d1 0x15b217cc5fd1a92) (w 0x23a435285fd02fa 0x32f20bec6c70d8a 0x47c80a430b8416 0xdce243837286df))))) (q (q (q (q (w 0x12222fdc4451e99 0x66462546078a16 0x23ae25d8e548eaf 0x32624d4cf351b89) (w 0x7408d4b4f8ace 0xace28682b28237 0x3fea5acc5331cd9 0xa9c5e14c0f890e)) (q (w 0x133e29b84ce854f 0x27a5e1cfcd0c0d 0xe2c631409f824e 0x30de60f8848985b) (w 0x1222529c91314a5 0x315401e4c3d9fee 0x2dd621c8b74807b 0x16d479c84190189))) (q (q (w 0x275c2bd802d045e 0x1a344ed868b0a7a 0x18545a74c4b969a 0x31561638eea969f) (w 0x40225e1c50b1785 0xb9467c4c63801e 0x10ce22d84329933 0x254a65ec0b31161)) (q (w 0x11e20b0c5cf02c2 0x10b430f495380b6 0x291c40b461f8872 0x33be360872719bb) (w 0x16dc418858b0c61 0xb447a87970456 0x245436087ed0e4e 0x14e444286990d1a)))) (q (q (q (w 0x2e9c45a4cf98a6e 0x116436e88011a33 0x33e44428d27912a 0x1fb447b4cf98a3a) (w 0x221448a86c1115e 0x132458f491599f2 0x162c6114cf98b12 0xb946774c238d36)) (q (w 0x291c3cb880899df 0x358c1374d6985ca 0x9be33a8ddb0b6e 0x33be44a845919dd) (w 0x35b644f8ea710f9 0x1e7448683671bd5 0x19d46ed826f0b6e 0x80c31a426f84ba))) (q (q (w 0x11544e58a87121b 0x9bc2878511123a 0x221429b8d6d0d32 0x2422137c51d122a) (w 0x9ba484c86f05ca 0x33bc67c8d6d1846 0x32f448a88850a3a 0x11fc5e88ba684df)) (q (w 0x22cc0ab869b1b56 0x2afc469447f84ba 0x55c23f8c23113e 0x245428e825d04de) (w 0x36a2137ccbd110a 0x27443cb447f8b1e 0x11fc266865693a3 0x5643574abf8586))))))) (q (q (q (q (q (q (w 0x1abe14a8e0304c2 0x205c1728a9b10bd 0x2036155880c9537 0x2afc22c89b11ad1) (w 0x22cc44a86951536 0x32f448a88850a3a 0x1afc30c855c9363 0x1e043c484f3139a)) (q (w 0xa541b39039155e 0x217c43989e9061e 0x2b2c64c461996da 0x22bc30c8e0d104e) (w 0x30e230cc8b30d2a 0xa4403d87510f02 0x1164016832f031a 0x1a545f18bdb0b2a))) (q (q (w 0x135430c82c51166 0x11c623882608c33 0x14e44d886191129 0x221448a851d0a6e) (w 0x357a30cccbd04de 0x245645a88af0bf2 0x150c097812516cd 0x1324007858f1776)) (q (w 0x221430c89149363 0x267c4a8426f84de 0x239c52846198f2e 0x9be13788aa91cf) (w 0x107e31b841f0c61 0x21fa137c86304dd 0x1be43ff9039174e 0x218e22c86df0ea2)))) (q (q (q (w 0x264248ac58b1965 0x9bc45846278c4e 0xb061608ed484df 0xfa66d385c307d1) (w 0x293c39b84591fd9 0x21a24f4cd0b0fe6 0x16dc4f4889f1c16 0xc34199822b0c62)) (q (w 0x162432a82930d1a 0x164c44f49e98d32 0xee4f4803a8b27 0xb44f4c32f204d) (w 0x147442487330076 0x1a6405985390a6e 0xa7461188248077 0x20fc5588e0b1016))) (q (q (w 0xb481389e9061a 0xec23588451c86 0x2cc28e85370a72 0xec28e8d268077) (w 0x2ac440b403b8166 0x2704264885f08b2 0x20b2528c8951092 0x29444454a9b99ae)) (q (w 0x2c841c3887294a3 0x22cc528889508b2 0x176370805c94a3 0x294455fc2511091) (w 0x2946059851d0076 0x2a94559cab31319 0xb242c786549597 0x2514239899d10e6))))) (q (q (q (q (w 0x135442488af1be6 0x1a5455f88950cba 0x2b82239c03b14a2 0x218a218c8cd0862) (w 0x10c445a89df1362 0x221401d84730a3a 0x141a218c26f0166 0x22d442f88311cee)) (q (w 0x2cc28e84310a0f 0x10c6137888508e6 0x20b44ef89b10965 0x2b84400873712a2) (w 0x2114450889b10b6 0x11cc059851d0862 0x2afc13788850076 0x22ac2a288ab04de))) (q (q (w 0x84c542403b9162 0x1a5c779891d0427 0x714114819c84df 0x252c3ff44318392) (w 0x13242c4865888e7 0x1abe39586ae8967 0x16d2431c16b07b1 0x163c1ea494b87f2)) (q (w 0x333c56343d58992 0x26c604384a2933b 0x250e2f783d91285 0x28024efc63d0075) (w 0x3ec43434a0188b2 0x22ac28d88ae94a3 0x22b43fd88308a37 0x2b8634c8732950b)))) (q (q (q (w 0x3f5c5288b632045 0xa5413d4a5194a2 0x247e48f884e96cf 0x217c18d8b671091) (w 0x20045e8c73716db 0x2092528ca511967 0x2a0a412c295053a 0x25c44574a839f0a)) (q (w 0x13aa4b8c8ad110a 0x212265ec4f11c5e 0x22bc45988ad16e2 0xdf43c68c4e999f) (w 0x1e8455d83530ad6 0x17e42a286811002 0x196445a88af1156 0x335e16180b30a3a))) (q (q (w 0xce4117894b0011 0x1014148825704b2 0x14c41618cd70956 0x3d744ef80b30a6a) (w 0x10161618cf08673 0x22ac45786b91159 0x254255c013116a 0x2aec2b5837d0962)) (q (w 0x3ec4455902d1002 0x2cc28e8b2f116a 0x1ae6161833913be 0x147435c84c10955) (w 0xb0c19c89df0166 0xce425e84048673 0x96403c433993be 0xce619c8f5c880b)))))) (q (q (q (q (q (w 0xe0439b87411591 0x2bc440087ff070a 0x2e9c18a85451cce 0x22bc42f88731092) (w 0x11221c2c8b51156 0x1e842b0855d0b9e 0xd9c4008bd702fe 0x2e9c18a85451cce)) (q (w 0x2214457885f10e6 0xe1412e88b51156 0x2cc19c851d033e 0x12ae2c787d4870b) (w 0x205c42482e5148d 0x20043958561910a 0x12ac45a89410d73 0x277c1c284bd1382))) (q (q (w 0xe1619c80b30a3a 0x115a255c2cb1a61 0xf7e1ef83dd0836 0xce619c83850a35) (w 0x205c424831b147d 0xe1644288b310be 0x199228dc69b1b55 0x26ac394875108e2)) (q (w 0xbec18d82951336 0x1e844aa887288e3 0x21324a5ca031002 0x118c4594a3f8b82) (w 0xce428d815688c7 0x162c3ea84628a37 0xce44ef851b02ae 0x139408d802c88c7)))) (q (q (q (w 0xce434d8ddb123a 0x277c05985350a62 0xe161c288b48a37 0x55c29ac58b0fa9) (w 0x12742774385870a 0x19d459189cb01ea 0x243433b4ac98cf2 0x144448e84551396)) (q (w 0x146c4e38ac90a1e 0xce423183850d36 0xe164ef80b30a62 0x15144a5446384a2) (w 0x10c40aa88ab10be 0x22d4442801304a6 0x261c29a82c9097a 0x277c059851d0b16))) (q (q (w 0xce62318339070a 0xe1642f89511061 0xce4283450f8e6e 0xce6059851d08c6) (w 0x118e123818d038d 0x2ca283c4bd19e1 0x2ce4ef83390a66 0xcfa19cc2951315)) (q (w 0x50442d45119a9e 0x146e2ca86528283 0x8ca298cb650d09 0x267441d490d8396) (w 0x252e45e88cb10a6 0x15ca406cc691019 0xd542b9499d8882 0xd3e1a788ae93bf))))) (q (q (q (q (w 0x22d2564c7fd1acd 0xe542b94b6598ae 0x335e2dc88ae98af 0x39c2477c39d11dd) (w 0x277c2784cef8732 0x34c64eb85749a4f 0x21226afc441032d 0x1f4a6b3c85f1b12)) (q (w 0x20a26b4c00907f2 0x328443f4ccd999a 0x150c76685729adb 0x25b6211896c9adf) (w 0x217a6bac4450ae5 0x2b543404d819406 0x36a6519802c95ab 0x21ca6e1cd310d25))) (q (q (w 0x315c0044b119622 0x372e165879a9b8f 0x1c01683a31765 0x13a407b83f29767) (w 0xfe471140f789e2 0x2cc4b680a287e7 0x37461d1857292db 0xa8c04287b114dd)) (q (w 0x28a3d8c38702f6 0x222c4554dd58bce 0x404c248488b95f2 0x2c3405388169bb3) (w 0x217c52b8339061e 0x21244d987f90d7e 0x194a19ccaf905d6 0x3762586c4c30b1e)))) (q (q (q (w 0x9c46fd80c30096 0xce4279885f052a 0x14742998af91092 0x5a413689188673) (w 0xb2454981bf0146 0x4c7a285e70672 0x37542474339927e 0x222a48cc65306b6)) (q (w 0xce628e893f0672 0x24642c78269059d 0xce426186530cae 0x262a19cc22b065e) (w 0x3e9424484f305f6 0xa4c7c8804b181e 0x340432b8a071232 0x275c49f8339098e))) (q (q (w 0x1a2c3468b4d065e 0x164c45e4339804e 0xe161c288aa8b27 0x13cc4d987f30e6e) (w 0x222e3618b2f0b26 0x115424884131fd1 0x246620f86350146 0x22ac685850f0fe5)) (q (w 0x222c48c85b70a1f 0x107c2c58b2f0b26 0x27a45a690270456 0xce619c86c31d32) (w 0x251c34685390665 0xce473d868a9117 0x24662638d008673 0x16d219cc9570671)))))))) (q (q (q (q (q (q (w 0x15142c9498b96ae 0x309c2db88ab0a1e 0x1b0c445822f0456 0x3a643468b4d12ae) (w 0x14e44ab8b3f0672 0x107a287c68d128e 0x14e4287858b035e 0x6be4ab8e99128e)) (q (w 0x143e3c68ddf0011 0xccc11787cf1316 0x3aaa2c9c2530a72 0xe9c19c85931352) (w 0x1fa47c14593819a 0x5c3e78489091a 0x6bc2c984c30ca6 0x1a3419c8253127e))) (q (q (w 0x165432a4593969a 0x131c28d488b859e 0x44437a451b9116 0x37ec66380df0066) (w 0xb3c05285cb1dc2 0x130c32b82190526 0x11b426a830d0a36 0x6bc49f8f911f4a)) (q (w 0x446383868d0b26 0x3ab40a68d7f0911 0x212228dc7cf1316 0x1fcc39586f599fa) (w 0x2be6459888b9a16 0x16dc4c5848f0096 0x195c3e582930b62 0x12c4454b3f927e)))) (q (q (q (w 0x8448983750922 0x19440e1816f0412 0x164c08883390526 0x82480246518026) (w 0xce432881bf02de 0x194600985930222 0x1944445c5cb115d 0x164c0d78b3f0f9e)) (q (w 0x8bc11580130a36 0xccc08880cd13ae 0x2c3445983390a72 0x44448c893f0222) (w 0x34d442441af8d1a 0x1cac4ad88488673 0x6bc345451b8fe6 0x19544928016835f))) (q (q (w 0x4440d78e090586 0x6be26189c08223 0x333c2c9cc9d1319 0x194644a885f102e) (w 0x1fbe17587ef0e69 0x225442f8817131a 0x22cc4adc88b1227 0x14cc34c8695167f)) (q (w 0x28c32c4b4d8222 0x141426382cb11b2 0x131c6d680710596 0x1fcc06f86ae8a0b) (w 0xbac47a87d704e2 0x19424746af852a 0x1e841a9848e999f 0x23dc6fd87f30096))))) (q (q (q (q (w 0xb3432c85450b96 0x217c4248c6b052a 0x141426388ab115e 0x2184594882686a7) (w 0x1abc1a6855c9653 0x1fcc01b87a10dba 0x172c47b8271198e 0x2ca418788370a8a)) (q (w 0x8ca1a6ce290432 0x22ca0ebc1d70486 0x1a6434a8b4d06a6 0x3a1407542438222) (w 0x1a644ad40eb92b2 0x44434a88b30222 0xc3c58489b286a7 0xa4c4a7807b10be))) (q (q (w 0x13cc45984b90cb2 0xd4c4a78cc909d6 0x90c00b81110d2a 0x294236834c86a7) (w 0x1a542828f911f4a 0x196416681110d32 0xd4c1218017098e 0xd362a287b08487)) (q (w 0x1b74362815914f1 0xd943f9805516fa 0x87c5408a6b0fae 0x207444d88791182) (w 0x1ebc335421f965e 0x29bc0af89c486a7 0x3e473f466b8a8a 0xd447da46af8276)))) (q (q (q (w 0x20de12882428f5f 0x23d43f98cd31061 0x9645c4495b9e8a 0x1a24016818d0522) (w 0x87a4e2c5370a72 0x87e17d881d0556 0x29e6278804919c9 0x25344564b0989d2)) (q (w 0x1fd43db821f1653 0x2c241f188ab11ea 0x256c16189c51e8a 0x1a5434c88371092) (w 0x2a2210fc1110486 0x14dc27283a704ae 0x12242478065002e 0x131c16286590146))) (q (q (w 0x90c34a85e7043e 0x3a1210fc1110d32 0xb47ac818d03ae 0x14dc29c86890f96) (w 0xb1432c8595002e 0x4441218699098e 0x16544e2801683af 0x746478c4e92b7)) (q (w 0x271612181d7180e 0x2a267da84811b89 0x196454482511389 0x90c10f81d712b6) (w 0x31324adc1110d32 0x1fa462649c58f1a 0x256c29b83a7138a 0x95c08886950d32)))))) (q (q (q (q (q (w 0x3b624adc21f0486 0x2a2612189c584b2 0x72c52985b71c35 0x1cac39f90291faa) (w 0x19943f987ed0f42 0x2a3c6db4a5385f6 0x30c5558a53151f 0x371427883f309e6)) (q (w 0xd647da8b57000a 0x193c0eb80eb1512 0x90c15f82c30d32 0x3d620ebc1110d2a) (w 0x193c0eb87cb0f9e 0x22cc10f811112b6 0x297a0ebc1110d2a 0x15bc6c287c1158e))) (q (q (w 0x5141be84650ad6 0x245ee834706ae 0x9d428280652052 0x95c107848f165e) (w 0x1fcc55d872b0f42 0x28c24484f31366 0x130c32c8e9f0bce 0x20dc76c421f9e8a)) (q (w 0x20de12c81d70986 0x17c44a5495b8486 0x87c45e88cb118a 0x1394016895b0a0a) (w 0x122400b85370a72 0x3a7c26186590146 0x179c7a2824303ae 0x87e08886990d2a)))) (q (q (q (w 0x214a4a5cb2f1b6d 0x252c45e883b1ac6 0x303c24684f31556 0xb1415f895b06b2) (w 0x1a6434a8f45043e 0x75c74f84c30222 0x1f3c244421f8486 0x2403280c09297)) (q (w 0x252e4a5836d07a6 0x252c4e2836d1899 0x196400b85390d5e 0x87c12882570986) (w 0x20da4a5c24303ae 0x20de121894b058a 0x27ca4adccdf07bd 0xbec33287ed0e7e))) (q (q (w 0xbb442949f3951e 0x30c4f942ed9076 0x2aac176853709e2 0x35441fb84f3061a) (w 0x20dc1ac895b11fa 0xa4c162864d1d46 0x3a7c10f82511296 0x1a6434a81d70986)) (q (w 0x1c72088c2430222 0x26ba0ebc1110a66 0x44429981d704ae 0x357c00441118486) (w 0xaa46fd41b5836a 0x28f20ebc8311092 0x2314429821f8a8e 0x123c02581d71076))))) (q (q (q (w 0x1a547a285e70146 0x14142e88d2f0cb2 0x75e08884c717e2 0x90e12c82511db1) (w 0x1c763258957177d 0x20c241bc1911d6d 0x6d4711494b95da 0x7860f08f70836b)) (q (w 0x93c1288309180e 0x1a5434c85e7106e 0x95c74a871d0caa 0x192c034471d8222) (w 0xb241bc5390a6e 0x14dc29c88371c7e 0x75c00982430e3a 0xd6c6ea41d78222))) (q (w 0x15ca121c5d10cb2 0x23ec41b871d9eee 0x303c121848109d2 0x75e08881d716ae) (w 0xb144e2864f0e0d 0x243857e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,0xcc8108044012),(6,0x6202900500248110050018),(11,0x7483981bc0db),(13,0xf805d02d013005801c),(18,0xca813805c01e),(26,0xbc80e006e016),(29,0xe606d83581a8078),(30,0xd886240aa04c02100b0044016),(32,0xf807883a41cc0db),(40,0x7c839c1520a6),(46,0x30803400e006002a012),(47,0x2280540298070030015),(49,0xc205a8288132095),(51,0x1fa0de06d835418809e),(52,0x10007f833816e09e),(54,25301065836),(59,0x3b41a80b805a82b4138098),(60,0x6c03501700b404c8258124088),(69,0x13806c02e00f006002e012),(70,0x26c06f02b013807c03801b8078030012),(79,0x3601ac0b8050026c12e088),(81,0x7603a41b60c5),(85,0xe006e02600c8058028008),(89,0x7c83981b60d4),(98,0x6d03301960c7),(102,13893099702),(109,0xea0670330196093),(114,0x9b03a81ac09803500f8070037),(115,0x14001f00e006001d),(116,0x34807f03e80f8070035),(117,0x3781b60d806a82d0158098),(119,0x6840c405d02d011407a025),(121,0x6702e01540a4049),(123,0xde06d833c1940c3),(128,0x3a41b60d5066032416a0ac),(131,0x1fa0f0075037017809d),(135,0xdc06d83541940c4),(136,0xff07c83981b60d5),(141,0xf1075832815e0ad),(142,0x36205e02d808003e016),(149,0xd203f01d407f03500f8070035),(156,0x9c02e0108078038018),(160,0xd606a02d80a6036),(162,68726054158418),(164,94569275646117),(165,0x166033818809c04602100dc03c012),(171,17047126184),(173,0x1fc0fa03e01e00e006a014),(176,0x164038819c06a02d),(179,0x7582f415a09c),(181,0x7e03741a80ad),(186,0xfd07603701980b5),(190,0x5980e206703101380980420160078038012),(195,0x31006601b00b804e022),(203,0x73831816e0a3),(208,0x2fe07f03e80dc06a029),(211,0x12801a80a404c008),(212,0x10007881fc0ce05502480dc052019),(213,0x25004901800a4048019),(215,0xf906a832416a0a9),(218,0x7383781b60cf05b82b813c092),(221,0xeb06d835419a0c4),(222,0x166035819c06e02f),(235,0xff07c83a81b60d606a83201700b7),(237,0xdb06a831016a09d),(238,0x1ce0ce063030813c092),(240,0xec07502f01680b005702b41500a2),(243,0x12a03500b8056025),(245,0x17c09d01f407c02d),(246,0x7f03f01e00e6),(247,0xdc06a832c190094),(250,0x10007e836c1aa0b5),(251,0x6a40d803c01800b4054024),(254,25503285373),(264,0xa001a80b403e01e00e005802b0110070036012),(265,0x2000ff07e83c41b80b5),(266,27985068067),(268,0x1e00e605b02d0150070),(269,0x4e825406a01e00b004401a),(271,59380808982569),(274,0x6900dc03e01800bc054026),(289,0x3fc1f20db06a83101720b7),(306,0x4d00aa03c01c00d4048019),(307,0x310071037819c05c01e),(311,0xff07e83c41b60b5),(312,68726724943898),(332,0x15c0aa03e01e00dc06a019),(333,0x7901e00dc06a024),(339,0x2f016c0a805202740f2039),(344,0x13403e81e406a029),(345,0xdb06a832413a099),(348,27986280530),(349,0x1e20ec06c832418a0b0),(350,0x1bc0dc06d835418809e),(352,0x17c0b705782a4132096),(362,25302106346),(363,0x3f81ac0ce06202f015c0a4046),(367,0x9d02ac07801a),(374,0x3f01680a803e01c407c038),(375,0x13402e80e006a01d),(377,68727597834295),(379,0x13401c00d405a014),(380,0xb305000e206703100f007002f),(384,0xbe01f406a02d),(388,16912982196),(389,15906611389),(400,0xc4013807e037),(401,0x79037019c070026),(403,0xbf01fc0e202f),(404,0xbf01fc0bc01f),(405,0x2fc13603f80e006e02f),(406,0x2fc13603f80e006e01f),(410,17047216310),(411,0xf906b835417e09f),(412,0x2800b403e80f8070030),(413,0x3f816c0b405401f80ce044),(418,0x2800f005400f0070020),(420,16913350777),(421,0x7e83c01d40dc06582d015809b),(422,0xce05702480dc052019),(423,16108044397),(425,0x1f40d805c01e00e006a014),(429,0xfd06d83601aa094),(431,0x3881ac0ce04601f00dc032016),(437,0x14402a012c090045),(439,1319067),(441,0xdd0640314130095),(443,0xec075832815a0a3),(444,0x1f00b603e81e00d801a),(445,0x3e01b80d606a83201880b5),(447,0x15602b8124086016),(449,0x2ac07f02b814809e049),(450,0x9b039816c0a8),(454,0x1d60de06e036c14409f),(468,0x6f036c194097),(484,0x27407d036817406e01a),(485,0xec075833814609e),(490,0x7c8324152099),(492,0xfc07803b41ba0ac),(495,0x3c01d00d8067032418c088),(500,0x2d41640a501c40dc06b02d015409c042),(505,0x1d60de06d830c13c092),(514,0x6c03501700b705a026412c088),(519,0x5e41d80bc05a02b40f203e),(527,0x2000f107403381900b0),(531,0x1e20eb06d835419a0c9),(536,0x7403981700b60548290144088),(537,0x1a10bf01fc0de05e02e016c0aa015),(538,0xd083ac0fa03e),(539,0x2d015207d038819c0ae036),(547,16913244281),(548,0x1540a603401600a004a022),(552,0x5402900700260124088008),(553,0xbe01fc0fa055027013007e02c),(558,0x19c0aa05302700dc04e01e),(561,0x3c41d00b805b82bc152088),(565,0xfd07c83c41b60b5),(567,0xce057027010805c028013808802e012),(568,0x6c035c0fe07d031015406e035),(569,0x2fe0de06d81f40dc06b),(570,0x6e036c19409f),(575,0x10007c832416e0a9),(589,25301958781),(590,0x1d40ce066032c16c0b4),(597,0xf9074035c16a099),(601,0xf90788324170099),(615,0xff07883ac1b60cf),(620,0xb501b80d806b031017c0ba05b),(640,0x9d026c07c035),(641,0xba05a02a013005801c),(642,0xf906d835416a099),(643,0xf906b83241700a9),(647,0x7583701b60d5063031016a0a2),(648,0x5f828007f01f00f007001f),(653,0x17d05a01f4070024),(662,0xbe05a02b013805c01e),(663,0xfc05f02d013805c017),(664,0xfe07d036017807c03c),(666,0xf9078835c152099),(680,0x170038814009a030),(681,0x1ac0c604e017008803c012),(683,0x1a103e81700aa052),(688,0x9a0350168098),(713,0xbe815c06e019),(725,0x19c0c4057029012406e019),(734,0x2e007103701ac09a049),(737,0xb201ac0aa04d),(738,0xfe05a82a00e2067),(744,0xf9078839c1b00b8),(747,0x14003c80f806a030),(749,0xaa05202480d4052019),(755,0x7e03c01da0ea),(756,0x7d03881b80d8029),(758,0x7e03b41d409d),(765,0xdf06c832018e0c2),(771,0xfd06d83601aa0c4),(776,0x1c00de06a033013805c01e),(777,0x1f80de06a033013805c01e),(780,56628540252201),(781,0x5f01f80f807302d815006c),(783,0x2e0071036017c09e030),(787,0x8003fc1fa0f1075837c1b60af),(789,0x1bc0dc06d83541880bf),(797,28991832146),(802,0xf205c02a8148070014),(803,25233924151),(808,0x3f01e00ea06b02d8168098),(821,0x6c03540ce04601c00dc06a029),(825,0xff07e83e41e20d7),(840,0x2f01700b503101540a4049),(850,0xc28108044012),(851,0x16403601880aa049),(852,0xc48108044012),(853,26374594578),(854,0xc68108044012),(855,0x6c035414209e),(856,0xca8108044012),(857,0xc8813005801c),(858,0xcc813805c01e),(859,0xab81f40d805c),(860,0xbf8350168098),(861,0x3701aa0c906202d0138092),(862,3514709),(863,3547457),(864,27716763730),(865,0x10007e83c41b60d5),(866,0xc2013005801c),(867,0xc4813005801c),(868,0xc6013005801c),(869,0xc8813805c01e),(870,0xca813005801c),(871,0x35a05200d0058028013),(872,0xc2813805c01e),(873,0xdc06b8354132094),(874,0xc6013805c01e),(875,0x6800bc03e010007c034016),(876,28454961234),(877,0x13503881ac06a029),(878,28253634642),(879,28723396690),(881,0x31a03400e006002a012),(883,3088699),(884,0xff07e03e01e00de),(885,0x1700ae05501e00e006a019),(887,3449113),(888,0xb404c0160070036017),(889,0x7902a814808801d),(890,0x13405a01f4070014),(892,3514711),(893,3514715),(894,0x7501fc0de067),(895,0xdc06b835419a0c9),(896,0x79036018806a029),(897,3219749),(898,0xec075836c14609e),(901,0x9d02d007c01a),(905,3481897),(906,0xb604f026012e095),(907,3186987),(908,0x15602f015c092043),(910,0x1d00e706b03381900c5),(912,0x2900e6064015c0a0044),(913,3383643),(916,3416373),(917,3449141),(920,3547445),(921,0x10007c83c416a0a9),(923,3449143),(926,3547447),(927,3383611),(928,3416379),(930,3416411),(931,16107577515),(935,0xd806202a8148092014),(936,27985199186),(937,0x16403601500a204e026012005201c),(939,0x1ce0d706382dc14e09e),(940,0x1cc0de06d83601ae0c8),(941,3252551),(943,0x2aa0490230110052019),(944,3449161),(945,3481929),(946,2761035),(947,3219787),(952,1482806),(954,0x7902e01540a4049),(955,3449173),(957,0x6202e016c0aa044),(959,3383639),(961,3449175),(963,0x6701e00dc060029),(965,15772237997),(966,0xeb06d83181880c3),(967,0xd201ac0bc05c02d814807c03c),(968,0x14003880f006e029),(969,0xed06f036c19a0ca),(970,0x33a0fc06b03500f8062),(971,20669964329),(972,0xc305b0278130097),(973,0xf90738324170099),(975,0x13603f80e006e026),(976,3449189),(977,0x10007c83a016a099),(980,0x16403e81880aa04d),(982,0xb381fc0dc03e),(983,0xde06d832018e0c5),(984,0x19c0c405702480dc052019),(985,3383659),(986,3416427),(987,3481963),(988,0x28007d01f00e005a029),(989,0x1d20de06e036c1aa09e),(990,0xf907383541920b8),(991,0x9b00e006e026),(992,0xb201b004e023),(996,3481969),(997,0x3ac1be0db06c03541960c8),(998,0x1880a40380148098048008),(999,0xeb06f83741b60d5),(1000,0xc405502480e006a029),(1001,0xfc07803ac1980ca),(1002,0xf9074035c152099),(1003,0xfa06c01e00e006a014),(1004,0x7d03880e006a029),(1007,0x6a02d80a803f),(1008,0x1f00f007383641500a6),(1010,0xd083a81cc052),(1012,0x1f80f0075835418a0c3),(1013,0x7603ac1620ad),(1015,20871880812),(1016,0x6c035418809d),(1021,0x7f03881ac07c029),(1022,0x5b02a0130039),(1026,0xab81fc0dc05e),(1030,0xb605a0260072035),(1033,69826370773018),(1042,98967321255991),(1073,0xfc07803b41ba0d4),(1093,16107151469),(1128,0x26c0e606402d8150048),(1130,0x5b02d00f2039),(1131,0x5b02a00f2039),(1132,0xd806a831016a099),(1133,0xe8073831816e0a9),(1134,0xd806b831816e099),(1135,0x74039c1ac0ce06403081520a3),(1136,0x7603ac18a0c3),(1137,66527634800696),(1138,0x2000f1076034015e0ab),(1139,0x1f40d805c02b815406a019),(1140,0xc4013805c01e),(1141,0x1ae0d505c0280132093),(1142,0x19c09c04201b809c03c012),(1143,0xe706d833c1880c3),(1144,14228717637),(1145,0xf907383781ae0c9),(1146,0xbe01f40d8035),(1147,0xbe01f40e2035),(1148,0xbf01fc0dc037),(1149,0xff06e036c19e0ca),(1150,0xff07583701b60cf),(1151,0x7e83b41d609c),(1152,0xa8813805c01e),(1153,3137657),(1154,0xb203b414a062),(1155,3383607),(1156,0x6b03201680a803101580aa035),(1157,0x1f80f807302d815007c),(1158,0xbe05802bc14c02b),(1159,0x980420160088038012),(1160,0x2a8130084035016008802a012),(1161,0xd605b02600fa06c),(1162,0x2000f90788360152099),(1163,0x13809802e016008403c019),(1164,0x10007c8354152099),(1165,0x1b00bf05c027c132088),(1166,0x7e83741b60ac),(1167,0xf007502d00da034),(1168,0x1a102e01540a4014),(1169,0xf805d02d011405801c),(1170,0x7f837c1b60ae),(1171,0x2f01700ae05502900dc06a019),(1172,0x26c06701f00e006e029),(1173,0x26c05701f00e006e019),(1174,3481957),(1175,0x6c031016c0aa049),(1176,3481959),(1177,2941239),(1178,98966247743509),(1179,0x1f80f0075836c19e0cc),(1180,0x7902a80f006a019),(1181,0x26c079033815c08e037),(1182,0x7f83f41e20de),(1183,0x10007e83e41b60d5),(1184,0x2fc0f007302d80fe05e),(1185,0x1f80f0076836c15809a),(1186,0x7503980e206f),(1187,0x7f83e41e20de),(1188,3121515),(1189,0x16405401c40d6035),(1190,0x2d407103601ac0ce04a),(1191,0xf906f035c1aa096),(1192,0x9b019c06e029),(1193,0x2a805c02a814806a01d),(1194,0x1640310154092024),(1195,0x8003fc1b60cf),(1196,0xde06d835415809a),(1197,0xf007403981b00d6067032418a088),(1198,0xf9073835c192096),(1199,0x7901e00e006a014),(1200,0xd706a832418c096),(1201,0xfe07103701b00a0037),(1202,0x17f02f015c0a4046),(1203,0x5982ac067031015c0a404f),(1204,0xe706b8354192096),(1205,0xf1073832418c0a6),(1206,0xf9074836c1a80c5),(1207,62129588289604),(1208,0x16407803a81a80c8),(1209,0xb2019c088024),(1210,0x2cc06e033818809e049),(1211,0xff06d835c18c096),(1212,3088753),(1213,0x1a80b6054019c0a8027),(1214,3383679),(1215,0x7f03c8178070037),(1216,69827109437495),(1217,2924853),(1218,56629412667433),(1219,0xf9074036016a0a9),(1220,3416405),(1221,0x75832018a0aa),(1222,0x9b015c06e019),(1223,0xd806702e01540a4049),(1224,0x7f83f41e20be),(1225,0x9d00f806a02a),(1226,25703686200),(1227,27918278712),(1228,0x5e8278136092),(1229,0x6801b00d703f80f8070037),(1230,0x74039c19e0cb),(1231,2548021),(1232,0x10007c83a01ae0c9),(1233,3137833),(1234,0x10007c835c1aa0b8),(1235,0xf9074035c1aa0b8),(1236,0xeb06f036c1860bf),(1237,3416445),(1238,0x7d03c8170078038),(1240,0x2ac057029011806e013),(1241,25502392412),(1242,56630352191529),(1243,69825297031209),(1244,0x19d03f815c0a404f),(1245,0x6202e01540a4044),(1246,0x16403e81c40ce024),(1247,0xbf01fc09e03e),(1248,0xf906c032416a0a9),(1249,3449209),(1251,0x10007c83c41ae0c9),(1252,2548009),(1253,0x7e83c41da09c),(1254,3416421),(1255,8523817070),(1256,21542379561),(1257,0x10007c836016e0b5),(1258,0x10007c83c41ce0d8),(1259,0x6702fc14e09e),(1260,0x74039c1ae0c9),(1261,0x8003fc1ae0cf),(1262,0x74039c16e0a9),(1263,0x74039c1960c3),(1264,0xf9074036016e0b5),(1265,0x34a13a031017c0b405502700f807802e),(1266,0x16603f81c40ce046),(1267,3121493),(1268,0xff07c83c416e0af),(1269,0x9b02d8130057),(1270,0x17e03f819c0bc04f),(1271,0xbe01f40e205c),(1272,0xe6067032018e0c5),(1274,13020446871),(1275,25502392433),(1276,0x3e41ac0d505b02d4132088),(1277,0x7f03f00bc05c),(1278,0xf806402d81680a8050026412c094),(1279,0x25007102480a4048019),(1280,0xbc05c02b815408c014),(1281,0xbf01fc0bc037),(1282,69827377872988),(1283,0x10007c836016a099),(1284,0x7902e01540a4044),(1285,0x13605380f8070037),(1286,0xff07e03e01e00be),(1287,69827109306430),(1288,3407993),(1289,3121273),(1290,0x7902a8148088014),(1291,0x3a01700af0548290146088),(1292,0x75836c1860ad),(1293,25233924149),(1294,0x78839c1920a6),(1295,0xd706a831816e099),(1296,0xe8073832415c09e),(1297,0xde06b8344192096),(1298,0x3f41bc0db06b832818c09e),(1299,0x1fc0f906c81f80ac054),(1300,0xb283f00d805c),(1301,0x7c8364192056),(1302,0x7c83640ac048),(1303,0x74039c1ae0c3),(1304,0x74039c1ae0cf),(1305,0x74039c15e0a3),(1306,0x3a01ce0b805b82c0152088),(1307,0x5b0278130097),(1308,0xfd07883b41ba0d5),(1309,0x10007e83c41aa0bc),(1310,59380205002793),(1311,0xea05a01f40da034),(1312,0x7f83f41f20be),(1313,0xb281f40d805c),(1314,17047142463),(1315,0x13402a80f006a019),(1316,0xbe01f40b8035),(1317,0xbe01f40d605c),(1318,0x2ac06702f015c0a4049),(1319,25569280082),(1320,0x7803a81cc0b605a01fc0bc016),(1322,0x9a01e406a024),(1323,0xa000dc06a020),(1324,0x7c83781b80db06b8354168098),(1325,0x2f80e605a01f40d6066),(1326,0x156063815c0a4016),(1328,25503432796),(1329,0xb201c40d6044),(1330,0xfe06e01f00e006e026),(1331,0x7f03700e006e026),(1332,25302106204),(1333,0xbe01f40d603c),(1334,0xfd07c83c41ce0b8),(1335,0x2cc067031011806e029),(1336,0x74833018e0c5),(1337,0x9b00e006e016),(1338,0x10007c83a016e0b5),(1339,0x7302d81560a7),(1340,0xff06f03741b60ca),(1341,0x164036018809a049),(1342,0x16606b01b80ce049),(1343,0x2f807d036014409c048),(1344,0xe603e81ac08803c),(1345,0x7f035819c08c03e),(1346,0xea05401fc0e203e),(1347,0xff07e83c41d80bc),(1349,0xd081f40ce04d),(1350,0x79031015c0aa038),(1352,0x15402e015c0aa014),(1353,0x10007c83a016a0a9),(1354,0x790310154092024),(1355,17181958239),(1356,0x17e03f81c40d605e),(1357,0x35815007d038819c0ac037),(1358,0x15402e015c0aa044),(1359,0x8003f40da05d),(1360,0x10007c835c16a099),(1361,0x17003881b80d8029),(1362,0x2ac05e02b814806e019),(1363,0x17903881ac0aa049),(1364,0x7902b815408c016),(1366,0x25007101c00a404c008),(1367,0xce05e02e015c0aa049),(1368,0xc405e02b814806e019),(1369,0xab815c06e019),(1370,0x9d00f806a01a),(1371,0x166037019c06e023),(1372,14363033683),(1373,3449191),(1374,0xf805a01f40f003d),(1375,1499188),(1376,0x26805501c00d4048019),(1377,0xf9074035c1920b8),(1378,0x17903e80f807001d),(1379,0x164036019c06a029),(1380,0xea06b03501900b605a02a013006a),(1381,0x5e02b814806e019),(1382,0x16603881ac0ce046),(1383,0xdf06b02d812e092),(1384,0x1f20d705b8280132088),(1385,0xd283581a8062),(1386,0xfe07d03701780b803c),(1387,0x3601aa0b805a8280132088),(1388,16912425052),(1389,0x17e03f815c07c01f),(1390,0x1be0dc06d8334194092),(1391,0x17c03e81c40d605c),(1392,0xff07c83c416a0a9),(1393,0x13a03e80f806a02a),(1394,0x7802d00e003d),(1395,0xfe05e02b815406e019),(1396,0xfe07102b814809e049),(1397,0x1fc0e206702f015c0a4049),(1399,25636626542),(1400,0xfe071033817808c03e),(1401,0x6182d8168092),(1402,13087719604),(1403,0x74039c1be0d906b833817e09e),(1404,0xfc05a01b0070014),(1405,0x14802a8140092046),(1406,0xeb06f03701b60b5),(1407,0x2c807d038819c0aa049),(1408,0x39c1bc0d706182d813c098),(1409,10604478619),(1410,0x6c03101540a4049),(1411,0x1a501f00e006e016),(1413,0xe706f035c1aa0c9),(1414,0x10007c83541920a9),(1415,0x1f40e206b02e01540a4044),(1416,0x19007d03881700aa052),(1417,25503178877),(1418,0x17003881b00a0029),(1419,0x1a5053819c0c4046),(1420,0x7f83f41f20de),(1421,0x7603ac1b60cd),(1422,17114579007),(1423,0xff07c83c41d00d8),(1424,0x6202f015c0a4046),(1425,13758865588),(1426,0xfd07883b417a095),(1427,0x7503381960c5),(1428,0x2d40ea03881b00ce04a),(1429,0xfe06a03200fc045),(1430,0xdc06d832817a09d),(1431,15705358435),(1432,0xde06b831817e09f),(1433,0x2000ff06b833816e0ae),(1434,0x3b017e0bc05b02b414809e),(1435,0x7e83741aa0ac),(1436,0xf906e035c1aa094),(1437,0x7883b01d00d6064031c1840b0),(1438,68727597342761),(1439,0xfc078035816c098),(1440,0x5e82d016209c),(1441,0x17e03f815c06e01f),(1442,0x2000f1074034015e0a9),(1443,0x1fe0d706302dc15c093),(1444,0x7f837c1ae0ae),(1445,0xf206702f015c092016),(1447,0xfe07501c40de067),(1448,0x75037c1960c5),(1449,0x7803b41d409d),(1450,0x13a03f80f006e01a),(1451,13624737989),(1452,0xff06d835c1940c6),(1453,0xda06a015c0a8053),(1454,0xdc06a8324188099),(1455,0x7f836c1ae0be),(1456,0xde06c035c1920b5),(1457,0x17e03f81ac0ce05e),(1458,0x7f03c01d406f),(1459,0x13601f00dc06a016),(1460,0x3241700a9050026412c094),(1461,12080996517),(1462,0x13605b02d00fe016),(1463,3121495),(1464,0x17c03e81c40d6035),(1465,0x1a103601700aa044),(1466,0x4e826806f02f81680aa03e01e00e006a01c),(1467,0x13603780e006e02f),(1468,0x7883b41d609c),(1469,0x7d03c81b0078038),(1470,0x1a501e00e006a024),(1471,0x6801f00d605b026007c035),(1472,0x7603ac1b60cf),(1473,0x30a13602700e006e016),(1474,0x2000f1074037c19e0b0),(1475,0x16607301b80c4046),(1477,0xb303c01d40e606b0320168034),(1478,0x6c035816c0aa049),(1479,0x10107883ac1d20ca),(1480,0x6e83501900c5),(1481,0xfc06b03500f8053),(1482,0xb201b00d6044),(1483,0x3a81cc0d405b02a00fe054),(1484,0xb201f40d6044),(1485,0x13603f815c06e019),(1486,0x1e20eb06d828c13c09c),(1487,0x6f8270136092),(1488,0xd282d8130057),(1489,0xde06e036c13a093),(1490,0xfe07501f80fa06d),(1491,25636626526),(1492,0xe606f835818e0c2),(1493,0x78839c1920c6),(1494,0x75832815c0a2),(1495,0x75837c19e0a2),(1496,0x7883ac19409c),(1497,0x1ce0d6067032014609e),(1498,0x2c80ea05b01f4088036),(1499,0x14003e80f8070030),(1500,0x14003e80e006e030),(1501,0x1d00df06c033c192088),(1502,0x1b00d706a830c12c094),(1504,0x7f03681ac05f),(1505,0x1fa0ea06f836c1b00d5),(1506,0x17805b02d0150079),(1507,0x6740c405502600b004401c),(1508,69827109306424),(1509,98967321780281),(1510,0x1d80eb065030815a092),(1511,0x15402d81540a404d),(1512,0x1a505b02d00fe016),(1513,0x10007e83ac17809c),(1514,25703497810),(1515,0x7f03101780a4037),(1516,27918327902),(1517,0x10007c83a016e099),(1519,0x7103380f006e029),(1520,66527030820917),(1521,0x10007c832416e099),(1522,0x7c83c41d2066),(1523,0x10007c839c1ae0c9),(1524,0x10007c839c1aa0c9),(1525,0x7f02d80fc03f),(1526,0xb604c02100b004401b),(1527,0x10007c835c16e099),(1528,0x10007c835416e099),(1529,0x7f837819e0b6),(1530,0x10007c83c41ce0b8),(1531,8120606761),(1532,0x14003880f806a029),(1533,0xfe04e02600fc05801c),(1534,0x13603f80e006e016),(1535,0x14003f81c406a029),(1536,0x16a03881ac0ce04a),(1537,21542985838),(1538,0xdd06d03501980bd),(1540,0x9a00e006a014),(1541,0xd081880b6043),(1542,0xd081ac0b6043),(1543,0xea06d835418a095),(1544,0xde06b835416e099),(1545,0x10007c83a01ae0d5),(1546,0xbc02d0150079),(1547,0x2020fd07583781b60ca),(1548,0xc6816c0a6022),(1549,98966449619093),(1550,0xf906b83540be017),(1551,0xdc06a832416a099),(1552,28253265961),(1553,0xfd07c83c4152099),(1554,0x78839c1ae0c9),(1555,0x8003c41d80eb06703201600aa),(1556,0x7c839c1ae0c9),(1557,0x7803980fe06f),(1558,0x7f033815c0a404f),(1559,0x164036011006a029),(1560,0x15602f015c0aa046),(1561,0x4a009203801800a404c019),(1562,0x13402a80e006a01d),(1563,0xdc06a8324132034),(1564,0x15602f015c0aa016),(1565,0x7603ac15a0a3),(1566,0x1d40e906e036c1b00d5),(1567,0x10007c839c192099),(1568,0x7503580c6056),(1569,0x1640360154092024),(1570,0xf205c02a80e006a013),(1571,0x16603f819c05e029),(1572,0x6f03701b601b),(1573,0x10007f83ac1ce0d7),(1574,13020618914),(1575,1589431),(1576,0xfe06b03500fc053),(1577,11544125607),(1578,0x1fa0d706a82d4152099),(1579,0x74039c1920c3),(1580,0x7803a81cc06f),(1581,0x23005501c0074032008),(1582,0x7502d00c6034),(1583,0x11a02d0070036017),(1584,0x7d02e00e006a029),(1585,0x6a832415209e04e026412c094),(1586,0x156037815c0a404f),(1587,0x19c0aa04901e00e006a029),(1588,98966247514167),(1590,0xd081880b6057),(1591,0x4a80de06301700b0056022),(1592,66524480446505),(1593,0x7f837816e09f),(1594,0x3781b80db06a8310168098),(1595,0x15602f015c036013),(1596,0xdc06c03541960c8),(1597,0x15602f015c02a013),(1598,0x10007c8354170099),(1599,0x33a06e03381780ae046),(1600,0x1fc0fa05b02b815407c035),(1601,0x6883381960c8),(1602,0x28007d01c00c003a019),(1603,25502392365),(1604,0x3701aa0bc0500274134093),(1605,0x73831816e0af),(1606,15839617067),(1608,0x1b00b804f026412c088),(1609,0x1b80db06502d0130095),(1610,0xeb06d832c144092),(1611,0x5f41b00d703f80f8070037),(1612,62126568153129),(1613,0xd081ac0ce052),(1614,3121463),(1615,0x17e03f81c40d603e),(1616,0x16403881ac0aa049),(1617,0x17903881b80d8050),(1618,23958667346),(1619,0xe906f035c192096),(1620,0x7f03881ac0bc044),(1621,0x7f03e815406a019),(1622,0x6b032c1900c7),(1623,0x7682f416809c),(1624,0x28007101f00f007002f),(1625,0x17f05b02d00fe016),(1626,0x2fa05e02e016c0a404a),(1627,68727060471849),(1628,0x17d03881b80d8050),(1629,0xd5064831416a0a2),(1630,0x1d40de06d833818409a),(1631,0x3981be0d806b832018a096),(1632,0x26803c01c00d4032013),(1633,0x1f20e705b82a4148088),(1634,0x13601c00dc05e016),(1636,0x5b026c130097),(1637,0x7f835c19e0be),(1638,0x3201500710358148090035),(1639,0xd806a8310132093),(1640,0x7f03881ac088029),(1641,0xd281f406a029),(1642,0xf207103701b00a0038),(1643,16107020395),(1644,0x1fc09803f015c06e017),(1645,20871659602),(1646,0x13404c0154078035),(1648,0x6202900e006e016),(1649,0x7e833017a0b5),(1651,14966595740),(1652,0x5f82d815c09b),(1653,0x6e036c19e09a),(1654,0xaa0450160088038012),(1655,0x3e41ce0d006783241880a8),(1656,0xf906c03241700a9),(1657,0x3e41d20e706b033818e0c2),(1658,0x1b00b804e0264128088),(1659,0x7c03c01c00d4060024),(1660,0xff07c83c4192099),(1661,0x2000f107603a017a0ad),(1662,0x13403e80e006a014),(1663,0x2c81540360154092014),(1665,0x10007c835c152099),(1666,26106159122),(1667,0x3601ae0b804e0264128088),(1668,0x9a00e006a02d),(1669,25502392428),(1670,0x5c026c07103600e006e02f),(1671,0xde06b8324132096),(1672,0x55028005702a80f807001d),(1673,0x15402b81540a204d),(1674,0x15402e016c0aa014),(1675,17113538623),(1676,25637666910),(1677,0xd5064831016a099),(1678,0x1b101c00dc04c016),(1679,0x7d03c81ac078038),(1680,0x6702f015c0a4049),(1681,0xfd06d8354188094),(1682,0x26c07f01c00dc03e019),(1683,0x1d00e706f036c18609a),(1684,0x1ce0c605b02b81500a2),(1685,69826371141714),(1686,0x5f80fe05a02b00f805c01e),(1687,0xf907383601700a9),(1688,0xe8073833817e09e),(1689,0x13602b80dc06a01f),(1691,20871700562),(1692,0x2cc06e03381880be04f),(1693,0x78839c1520a6),(1694,0x3601ae09c04c8258128088),(1695,0xe8073831815e0a9),(1696,0x15403e816c0aa014),(1697,0xfd07c83c41ce0d8),(1698,0x17c03e816c0aa03c),(1699,0x2ac05e02b815406e019),(1700,0x14001e00e005e027),(1701,0x26803c01c00d404e023),(1702,0xfa06c01f00f0070030),(1703,0xbf01fc04201f),(1705,0x17e03f816c0ae03e),(1706,14832083065),(1707,0x1f40da05d02d015005801c),(1708,0x15603f816c0ae016),(1709,0xb20124086024),(1710,0x17e03f81ac0ce03e),(1711,0xe7067832c16e0a3),(1712,0x17e03f816c07c01f),(1713,59380540547113),(1714,0xdb06c035c13e096),(1715,0x13605b02d007c026),(1716,0x3f01e00eb06d8330144092),(1717,0x15602b814809e016),(1718,0x5901fc0c803f01c40d6055),(1719,0x7f03a01ce0df067028813c092),(1720,0x3541920a004c8258128088),(1721,8120975442),(1722,0x74039c1be0cf),(1723,8121049170),(1724,0x17e03f81b80b6057),(1725,0x76832018a0c2),(1726,0xe204e02600c403c01c),(1728,0xbf02d80fe05e),(1729,0x3c01cc0b605a02a0078034),(1731,0xbd05a026012a092),(1732,0x13601f00dc06a026),(1733,0x7903881ac088038),(1734,0x26806d03180f0070035),(1735,0x26c0fc05b01f0070026),(1736,0x31017e03f80f8062021),(1737,0x39c1ae0d506482d8130092),(1738,0x16403e818809a049),(1739,0x74039c15e0a9),(1740,0x78839c15e0a9),(1741,0x10007e83ac1b80b5),(1742,0xd086240a4012),(1743,0xf906e035c1aa0c4),(1744,0x7c82e416a089),(1745,0xf9073836016a0a9),(1746,0x1b101f00f0070030),(1747,0x16a03881b80d604a),(1748,0xe8073833814609e),(1749,0x10007c83c416e0a9),(1751,0x6c03581700b60500278132088),(1752,15571148871),(1753,0x1880ae05201f00e006e019),(1754,0x33a06702f015c0a4049),(1755,0x7d03881880b8044),(1756,0x3e01b20d606a832012a093),(1757,0xb201f40d6024),(1758,0x75032c18a09f),(1759,0xe206e035819c08c044),(1760,0xbf01fc0e006a03300f805c01e),(1761,0x1fe0e8073837819c09e),(1762,0xeb06f03701b60c3),(1763,0xe80738324144092),(1764,0xbf01fc0e206b),(1765,0xf9073832416a099),(1766,68726724927529),(1767,0x17c07e02600b8018),(1768,0x1d00e706b03381900c2),(1769,0xf9074036016e099),(1770,0x1f80f007503a41b60c5),(1771,0x5f82ac07f02f015c0a401f),(1773,0x10007e83c41d60dc),(1775,0xdc06a831016a093),(1776,0x18403881b409801c),(1777,25233924137),(1778,0x1f409c04c01e80b803c01c),(1779,0x1f20f10738354170099),(1780,0x7c839c1920c6),(1782,0xd081b00ce044),(1783,0xbc81b00ce044),(1784,0x17e0b301fc0ce02f),(1785,0x10007e83ac1b60b5),(1786,0xdc06a8324132094),(1787,0xeb063830c15c0a2),(1788,0xfa07102e015c0aa049),(1789,0x7d03600e006a014),(1790,0x13603f80dc06a026),(1791,0x14003e81c406e029),(1794,0x73032c1900c7),(1796,0x8003fc16e0af),(1799,0xfc06f036c1a80c5),(1801,0x1f80f006f036c1a80d1),(1803,0x6d03500fa05d),(1805,0xb201b00ce044),(1806,10470252695),(1808,0xfd075837017809c),(1809,0xde06d832813c092),(1810,0x5f82d815c097),(1813,0x7d03601880b8052),(1814,0x9b00dc06a016),(1817,0x3ac1b60d6067032c1900c7),(1818,0x17e0b301fc0ce04e02600b003c01c),(1819,27985420396),(1820,69827377741916),(1821,69827377856606),(1823,0x74039c16e0af),(1824,69827377873004),(1826,97318457401512),(1827,14027415752),(1828,0xfd07803ac16209c),(1830,0x1480388134092046),(1831,27985420401),(1832,0x7f833817e0b7),(1837,0x6e036c17e09f),(1841,0x4d80f206702b8138084037),(1842,1917027),(1844,0x3781b00d705b0278130095),(1847,0x7e83ac15409c),(1851,0x7302d8150027),(1854,0x5e82d014a0a2),(1856,0x1b00d505a828413a099),(1857,0xd706a8310132094),(1858,0x6e836c1aa0ac),(1859,0xfd07883ac1940aa),(1860,0xe8073833c1920a6),(1862,0xdc06a8324132093),(1863,0x13603f80dc052023),(1865,0x10007e83c41b80b5),(1866,0x7f837816e0af),(1867,0x10007e83b01aa0b5),(1868,0xff07c83c41aa0c9),(1869,0x10007e83c41aa0b5),(1870,0x5b02600f2039),(1871,0xf906a832416e0a9),(1872,0xf906f035c1aa0c6),(1874,0x4001f20f007302d4150099),(1876,13020602514),(1877,1589429),(1878,0xe805802a4146088),(1879,0x1e20ec074034015e0a9),(1880,0xff06b831815c096),(1881,0xf806b03501900b8054026412c094),(1882,0xe706b83241520a6),(1883,0x3c01d00b805702a414c088),(1884,0xdd06a026012a092),(1885,0x5f02740de06d81f407c03c),(1886,0x1d80eb067030813c092),(1887,0x7603ac1b60c3),(1888,0x2000f1074034015c0a8),(1889,0xde06b831816e093),(1890,0x2b40cb02f01700b6052),(1891,0x2000f1076034017e0af),(1892,0x73835c1860a6),(1893,0x73835c16e0af),(1894,0xe706b831c144092),(1896,0xe706783241520a6),(1897,0xe7064830c16e0a9),(1899,0x7f837c1ae0be05c02dc152096),(1900,0x1b00d506202d0130092),(1901,0xff06702fc16e0ae),(1902,13020618898),(1905,0x16503881b80d6029),(1906,0xff07e83c41aa0b5),(1907,0xd706a831016a099),(1908,0x1780b805a82b4152094),(1910,0xdc06b835416a099),(1911,0x3701aa0c403c80f0070035),(1912,0xea06e036c18a09a),(1915,0x6b02d8136097),(1920,3080440),(1924,0x1e00e606401c00ae047),(1926,0x3b01d60db066030813e09b),(1930,0x7e03a80f8063),(1931,0xb203a80d8044),(1933,0xf2055029011006a019),(1935,0xf006b03500e0053),(1938,15503769763),(1939,0xe7067031817e09e),(1942,0x1f80f007501e40c4044),(1947,0x7c02d8072035),(1948,0x7603ac17e0af),(1950,0x17e07803980fe03e),(1952,0x2fe07f035819c06e029),(1953,0xbc02d8130079),(1954,0x7e03c01d406d),(1956,0x61028812e095),(1960,0x13407e02d015007c),(1961,0x13a05b00f005401a),(1963,0x17c07803a80fa03c),(1964,0xdc06d83601aa0ca),(1965,0x2cc071035819c06e029),(1966,17047150760),(1967,68727597793336),(1968,0x1f80f807803a81cc044),(1972,10604470421),(1975,0x3e41d20e706302d815c0a2),(1979,0xd6067032018e0c5),(1981,0x2cc0f0075039816c0a8),(1983,0xd706102dc144097),(1985,0xd506102d4144095),(1987,0xd50648314144092),(1989,0x1fe0eb06e036c15c09e),(1995,0xea06d831417e09f),(1998,0xfc05a02a00f8025),(2000,0x73831816e0a9),(2003,13020602530),(2004,0xc205c82d8150098),(2005,0x7e01e40d805c),(2008,0xf007503980fe06f),(2010,0xde06d832018a0c2),(2011,0xfd07582f415a09c),(2012,0x6e036c19409c),(2013,14966546581),(2014,0x1f80f807502d0150078),(2021,14966554779),(2023,0xd405b01fc0a803f),(2025,0xfd07582f416809c),(2027,0xe605b01fc0cc03f),(2028,13020446869),(2029,0xec075830815a092),(2035,0x73831815e0a9),(2036,0x6e036c194095),(2037,0x1d80eb0660308138092),(2038,0x4d81cc0d605b02a00ac038),(2039,0xeb06702b415609e),(2042,13892804757),(2044,0xb281f40d8035),(2048,0x2f80f007302d00fa066),(2049,0xdb061028813e09b),(2051,0x6a830816a095),(2054,0xec075833015e09c),(2055,0x3e01e00e605b02a00f003c),(2056,0x3e01cc0b605401e00e203c),(2059,0xe606f832018e0c2),(2060,0x7301fc0de06b),(2061,0x3e01d40b605a02a00d403c),(2064,0x7302d80cc03f),(2066,0x3f01f00ea07301e008803c),(2067,0x7f83e41e20be),(2068,0x13407302d0150066),(2072,15704498285),(2076,0x2ac06702f015c0aa049),(2078,0x17c0b705802bc1540a9),(2079,0x3e01e00e9073832018c0af),(2080,0xd405a02a00a8025),(2081,0x73831815e0ab)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441063 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c140864d0aed 0x1ebc7da80f71ca2 0x322c49240f796ae 0x90c07b85371eee) (w 0x43a07bc1d70222 0x27a474286950fd2 0xfe45d6878b1c12 0x95c07b82590012)) (q (w 0x75e3578dae81ef 0x540eb891b0d25 0x3dc08884c71a5e 0x212417d835283af) (w 0x546738dae8487 0x75c69787f10a72 0x75e07b8111098e 0xb41a9c18f00a1))) (q (q (w 0x3d143fe8af88e0f 0x20de74284910096 0x15e41168229041a 0x1a5432583090bce) (w 0x20da48dc11101ee 0x1a3418485e7166a 0xb41d1891b127e 0x3dc0b6825b000a)) (q (w 0x44429b85391766 0x20de48988b282db 0x246e07b89139e8a 0x5b448d869503e9) (w 0x75c29b85390e0e 0x181c489416d8222 0x5b60eb80f702da 0x244a0fac69917e9)))) (q (q (q (w 0x7d407b81d70a16 0x1a5448947078222 0x1c1c315868f135f 0x7d40b681d701ee) (w 0xd547b7416d8222 0x4a465e84f1000e 0x32f20ebc0270d26 0x1a3e34981291a4e)) (q (w 0x195c32c86951ba9 0x26be0fa89ae8e0f 0x19544e2c93f1ba9 0x3dc38384c7135e) (w 0x5b60b6811103ea 0x1a2c34685391a61 0x24fc489470792ae 0x5b407b84c70c9e))) (q (q (w 0x244c303891a9227 0xac0138bb29237 0x54c0a6820d049e 0xb34032830904b6) (w 0x179c742891b0a0a 0x244c3038489091e 0x5360b680f70222 0x1c1e34c857d0e0d)) (q (w 0x27120a6c111029a 0x14dc38e49138c9a 0x5b40a689130222 0x1c743d785728e3b) (w 0x5340b681111226 0x37420a6c1110e0e 0x10c64a416d8a6e 0x1f3c5d984911fd2))))) (q (q (q (q (w 0x53408885370a72 0x3c941188f6e8e0f 0x26a41d1857b0ae6 0x262a38ec69317e6) (w 0x1c1c0168f772086 0x53438e85370a72 0x387207bc11101ee 0xea41fe8cbd003e)) (q (w 0x217c4128242829b 0x21a441282ec8487 0x13cc02582431196 0x1eec2db80150182) (w 0x1abc04e80510c9a 0xa2c4eb8d310796 0x11c004830d066e 0x1a640a686931d56))) (q (q (w 0xe841cf868b0d2a 0x14cc25c894f1d42 0xf5a07bc11101ee 0x14240048457072a) (w 0x2be2121cf870912 0x12c22b83e11b42 0x130c244848f0a12 0x35c416742ed8526)) (q (w 0x95402383bd031e 0xea601685730aea 0x1ef21ebc7971059 0x1e5a1d4c5830752) (w 0x9641d443e18db6 0x3d141768c0f0d5e 0xea626185830f7a 0xea400481510ae9)))) (q (q (q (w 0x14dc29c82ed06da 0x1a5474c8f450f7a 0x44426185830ca6 0x2e432843a981ee) (w 0x47c1298577077a 0x90c711825702a2 0xdb465e814d164e 0x1ef47a282ed181e)) (q (w 0x32f402484c30b06 0x3d143de82ed06da 0x160c32986951d32 0xea407b81110986) (w 0x3a241428692823f 0x160c1d4811f17e6 0x47e08880f70f7a 0x275c09180b9167d))) (q (q (w 0x12341de87cf0d26 0x240218047091e 0xe541cc828102a2 0x3a6408f85730aea) (w 0x160c32986950f7a 0x47e07b84c30222 0x3dc08f85331615 0x2af43eb40f78222)) (q (w 0x219c4678851104a 0x212417d895e8223 0x214c7ce8262823f 0x2f143ee8729023e) (w 0x446088811f91aa 0x90e46185c1119d 0x12c6cc8111023e 0x18ca088c37b0922)))))) (q (q (q (q (q (w 0x3dc374411f88aa 0xbb628586a28503 0xb21d4cdb90911 0x3fa4691445791de) (w 0x17ee2fd835106aa 0x194607b8bc3207e 0x28c1d18355021d 0x14dc2cc85e71fce)) (q (w 0x1242328c65101ee 0x328c31f46db9b72 0x194401647078b72 0x22c2328c5370a72) (w 0x13cc2858f451f56 0x194607b86510e3b 0x1a347f48d230d45 0x15cc69889df06a2))) (q (q (w 0x3dc29c853702da 0x1efc42f46518ca2 0x3dc38e86508f5f 0x1eee34b86c28ca3) (w 0x8cc06a801d03bd 0x141aa857109de 0x197c535901a8ae3 0x5c46c789b31a16)) (q (w 0x2f2c2b88c8b0af6 0x1eec29c862d0d12 0x27f22b8c58101ee 0x122c06a84d101e2) (w 0x15ec1aa8fe909de 0x38243468acf0462 0x14e45d9837b0ae2 0x26ac00285810a6e)))) (q (q (q (w 0x18fc3ed89070fba 0x3522b8c0f70ca2 0x18b60518ef10bda 0x18b41bd85711f79) (w 0x1eec2c08539000a 0x30f22b8c0f70ca2 0x15c400480f70db6 0x1b6e29b85391766)) (q (w 0x15c436d8d7b0145 0x26cc7a84571924a 0x3c0236dc7291356 0x232e27987d794d2) (w 0x19443dd80f70ae2 0x134407880b68ae3 0x35477b837b05a2 0x13bc1a881990916))) (q (q (w 0x277c2b985751fd2 0x18ca05bc015000a 0x4441ba8d7b0836 0xe8c2bc82290332) (w 0x3dc3dd8d97016e 0x14e429b8571005a 0x1eec07b88cb0ca2 0x18ac34941118ca2)) (q (w 0x4442748b570917 0x194607b871d0ae3 0x13c400383551a51 0xa40948331197a) (w 0x28c465862a9227 0x1eec349868b0c4a 0x194608880f70ca2 0x2248dc0290d1d))))) (q (q (q (q (w 0x365c19948df91be 0x26be0888a7892af 0x64401684410af1 0x255e3498957065e) (w 0x444328891b135e 0x8c41d18578935f 0x2716349833317e6 0x1b6c4cbcbcb132d)) (q (w 0x27124f9cfbd13d3 0x34c24e2c00504a2 0xb24fec69317e6 0x27144fe832f036a) (w 0x1a4c48d89af13e6 0x13cc07b86510222 0x181a088c5710a16 0x15c61d183510bf6))) (q (q (w 0x35a22fdd03f0ae5 0x15c400283f915ba 0x249407b85fb0746 0x14e45d981110f9e) (w 0x8bc34645718a6e 0x16ba2fdc5b5171e 0x275c116868d0c4a 0x17ec1fc83a30af6)) (q (w 0x17ec05b816c8bf7 0x24943e785711b32 0x44407b85370a72 0x1a2c07b82ec816f) (w 0xbb6349862b02db 0x16bc4ac81d90335 0x160431281290662 0x15ec2b989d70462)))) (q (q (q (w 0x3ed417684cf0746 0x2dc349868b1352 0x14cc24540b78222 0x2dc29984e916ae) (w 0x76607b871d0223 0x20ea2b8c0d31979 0x32f2328c8530e02 0x14cc2bd839f1606)) (q (w 0x1c065af89d70a1a 0xe845f98ec30369 0x1c040dac5330056 0x244a088c0b70222) (w 0x444013891b0b02 0x2dc29981d916be 0x26a47da82ec8223 0x44405b85330d26))) (q (q (w 0x20e4630885083b3 0x23ac3fe8ad9119e 0xcc4091858105a2 0x24016863304aa) (w 0x16bc61d8f3903f2 0x3a142848b7908aa 0x3ed424584f30a1a 0x24f434989a901ee)) (q (w 0x4440ec84cf0a66 0xab477740b7816e 0x24c45c5811185ca 0xdec458863f0fc6) (w 0x76629980b701ee 0x1244cc8107173d 0x1c065a98cae899f 0xd6477884cf1ec1))))))) (q (q (q (q (q (q (w 0x14e405b80f703b2 0x22f20ecc0f70e3a 0x296c45b471d85e6 0x50c232846e916f) (w 0x2934252856f0c0a 0x2aec6698c7f1b76 0x1fb41ae87a10f06 0x2af447a90250fe6)) (q (w 0x230c2a688cf10a2 0x11be45d8243070e 0x129646a8261147d 0xd22475cdef0c7d) (w 0x40921a4c1d90f76 0x21ec237837b06b2 0x233c10782eb113a 0x2dc07b8349005a))) (q (q (w 0x14e429b85330a3a 0x1fca237c1d90f76 0x7fc3338233162e 0x18cc17586890b6e) (w 0x9141c3854d083e 0x227446188cf1176 0x1041a4802d10f6 0x3dc05b85330a72)) (q (w 0x3a1427981d90f76 0x14dc237850908aa 0x342c32f84a483b3 0x1ca44d5890b0db6) (w 0x11be08888528693 0x286a252c1d90d25 0x1292373cab50dce 0x1b9a252c1d90c56)))) (q (q (q (w 0x1b9e4348853061e 0x129243dcab510a5 0x7660ec84e916ae 0x12960ec850b1165) (w 0x92612481690391 0x7660ec8d550949 0x764252c0f71161 0x18e4217814a83b3)) (q (w 0xec463f80390112 0xe1c5a58719149a 0x1dfc3f189310ec6 0x217c44a863f0fb6) (w 0x16d40e582e08297 0x15bc110808b022e 0x31fc31c8465085e 0xe1c5a58a4d0762))) (q (q (w 0x348c1ac84ef0186 0x1d04052850b1fd2 0x1f8c49887630fba 0x9d431f87db0efe) (w 0xd64455814b112a 0x21cc2858fe91a46 0x45e2858f5909a2 0x19403788ff1fd5)) (q (w 0xfc41fc8b571a46 0x2dc28e8533022e 0x1f2a110c1d901ee 0x3dc08b822109a2) (w 0x764299851d016e 0x1c747048860822f 0x3f6a110c8b9005a 0x1bc03680230b6e))))) (q (q (q (q (w 0x1e34248846f00ca 0x43c1f8863f074e 0x2dc2998537022e 0x382442b406583b2) (w 0x21e443e802d05e6 0x1942688488821f 0x52a032c0f70a66 0x43c28e835900d2)) (q (w 0x14dc29c86a30442 0x3dc08b8533016e 0x1942798a6080d3 0x18fc3ee89ab00d2) (w 0x1a41bd4065822e 0x111c29980f700ca 0x19607b88b1022e 0x1c1400483a90921))) (q (q (w 0x1e34459806d0b6e 0x18ca034c63f074e 0x2de422a85b103f2 0x1434742850909ca) (w 0x14cc29c8068821f 0x3dc020810f0f76 0x76429b8065016e 0xbbc0f9850280d3)) (q (w 0x1c8452a82ad0812 0x26ac44a88491366 0x1f8c3b187dd0e52 0x135431f806d0c7e) (w 0x1eec299846d1166 0x1a41ac8065016e 0x22f41388860822f 0x30c12888eb0297)))) (q (q (q (w 0xfe475f84ef0b6e 0x43c0348359022e 0x1943dd85370082 0x19605b81d901ee) (w 0x3e9a087c0b71155 0x19470d85b70e0a 0x1a41ac8117021e 0x1f744e681d90a72)) (q (w 0x19607b88b10c7e 0x142c0338dc51f69 0x76401386e900cf 0x360a034c0f700ca) (w 0x1d405a8eef0386 0x1244244815111aa 0x80c1038b5704ae 0x8c47f867b05c6))) (q (q (w 0xfc4067838d01a6 0x142c27584e900ce 0x2dc032801703b2 0x22e438e8860816b) (w 0x1a8c032868a81a7 0x25da05ac0b501ee 0x371427583a5024e 0x37147da837a821f)) (q (w 0x19405a86e90a16 0x19a08bc0f703b2 0x276a033c50b071a 0x19c45941f38d46) (w 0x8860ec806504a6 0x19c07b81f30059 0x19e0ec806504a6 0x19c0148d55021d)))))) (q (q (q (q (q (w 0x1a405a81170442 0x19e03281d9016e 0x194033893d1165 0x14245bc811e80d3) (w 0x8ac7da862b0a1a 0x76403286931352 0x2dc07b8041005a 0x2c4c47e40b580ce)) (q (w 0x18fc3ee89ab016a 0x13aa034c06903b2 0x24f409480b5888e 0x19e033806900ca) (w 0xfc40678b791e19 0x1a66e284e909d6 0x22c403280670d25 0x161c0e0406581ee))) (q (q (w 0x7c1b886ba80cf 0x43e1978a0c816f 0xff433d800704b6 0x1aec7f480ff16a6) (w 0x19405b80f70922 0x2cbc79640b78a6e 0xee45a98f250cf6 0x242468b9f1332)) (q (w 0xd641b68c0f1de2 0x2de29c8065016e 0x124208bcb230cf5 0x124778411f8086) (w 0x2de05b811f03b3 0x22f20f9c39506ad 0x161c6cb4221a002 0x1f840b887ae85df)))) (q (q (q (w 0x253445742f385de 0x192445587dd0f6a 0xd545d4438d9d3a 0xbcc66b838c874f) (w 0x19243ed8907115a 0x94460f8e9d07c6 0x2dc5e184911fd2 0x3bc2179c0f700ca)) (q (w 0xbce29c82f3099e 0x371c10683ef0201 0x9b4114822d0012 0xbbc3f0825304d6) (w 0x34a080c06501ee 0x1f743da88af1652 0x3fa41f181010c7e 0x179c05b84890922))) (q (q (w 0x3aa2069c2f31e8a 0x19405b80d306da 0x2dc12a80b704a2 0x2de29c8537005a) (w 0x142c2798f451f55 0x2de07b88b1016e 0x34e0ba8b531605 0x4062d189491ead)) (q (w 0x2dc106cb5d18e9 0xd5465e422980ca 0x2dc37442f38882 0x3dc114850b071b) (w 0xa400e8b028453 0x13ac2748b270696 0xe3411480b70a16 0x142c245422981ee))))) (q (q (q (q (w 0x2dc140434b816e 0x36f406942818696 0x1ba428584eb09d2 0x8a407b806506e2) (w 0x212205bc281016e 0x5d2069c8b10222 0xfc406981db11fe 0x3dc2858d231fd2)) (q (w 0x250c1e54111816e 0x33f445941db803a 0xa0646a82299092 0x306c35d81db0011) (w 0x10c24484c50922 0x19408885390a6e 0x2dc2488fe907f2 0x17bc1fc8ebc8223))) (q (q (w 0x76e00f801d0fa6 0x12447f483f91d51 0x44605b81111bbe 0x44608887cf016d) (w 0x388a106c20d00c9 0xbb21a5c02907ee 0x131466741118222 0x241dd8a3285db)) (q (w 0x14e429b81dd124a 0xacc47f8ebc871b 0x2dc1b685390a6e 0x23ac45843a980ca) (w 0x28c2db88ab0777 0x1941b6838d06b2 0x40a2217c0f70222 0x15940aa8a1711d6)))) (q (q (q (w 0x273400483cb0b6e 0xb431f87dd0e52 0x11966f68b7e888f 0x219c1e5830f0b6e) (w 0x111c42888bb0012 0xdb41ac83d105a6 0x19ec2db83ba888f 0x12321ddcd871156)) (q (w 0x142c1ac83bb088e 0x14dc1d4842f1dba 0x4441b6838d0a72 0x3dc2998065016e) (w 0x26ac47582208753 0x386a110c63f0fba 0x214446788bb1ff2 0xf2c2db82210777))) (q (q (w 0xea429c85370012 0xd64032836d071a 0x88607b80b70222 0x396c6988a7103b9) (w 0x2dc0b6869311fa 0x5b6032837106da 0x212c43080851c59 0x241c70d88971032)) (q (w 0x18fc3ee87db139a 0x22ec58e84648753 0x12dc76e83a910a2 0x3d4075867b0b6e) (w 0x3dc06a801d0566 0x5b4032836d06b2 0x88428584eb0222 0x257c007900e81d7)))))))) (q (q (q (q (q (q (q (w 0x12bc0258f3712b6 0x142c2628df5186e 0x2634404442f802e 0x97c7f6815f104e) (w 0x1f743ed8729120e 0x360c808825f8c7e 0x70425b87fd0432 0x10bc60d82d3091a)) (q (w 0xb8c101820702a2 0x8c47f82570cf6 0x33c0048127002e 0x2dc28584eb01d6) (w 0x8840b6837106da 0x33e07b80650222 0x33c07b82210dd1 0x233c2e583ba819f))) (q (q (w 0xd2c06740eb9192 0x15ca067c0b70442 0xd6c093c3b9079e 0x360a0a8c0650086) (w 0xb8c73e843104be 0x23541d485b70cf6 0x33a0b6c2d31162 0x12c1ad420384b2)) (q (w 0x5b442483d104c2 0x1ca433d80a305c6 0x3d0c1d487dd0b6e 0x22c4285835911aa) (w 0x142c74681510406 0xc088806501ee 0x3a32001c0cf0a66 0x19405b80cf0f9e)))) (q (q (q (w 0x10c093848c82a3 0x22ca093c0650f9e 0x3ac45783a90b96 0x3dc2998151024e) (w 0xd6405b80cf0006 0x3dc001810f0222 0xe29b8539005a 0x33c285804909d5)) (q (w 0xc37440b78006 0x3aa4001c0f7016e 0x954032811106da 0x91c81e40038006) (w 0x33e07b80d2816f 0x7cc50e81950011 0x3ae1a4899681a7 0x43e0e08b6b0465))) (q (q (w 0x2ea2088c98d103d 0x3ac00783dd15e6 0x3ae262848f0096 0x3ac093ca691e85) (w 0xf041ab40eb89e6 0x7fc0e180090c66 0x63405b8b6b03aa 0x13cc4f480eb065e)) (q (w 0x1eec45880d3048a 0x3dc02085331d0a 0xc06784e501a6 0xb42069c92500ca) (w 0x2b3c05d8d71001e 0x13147ac40eb898a 0x546069806516a2 0x26cc47583c91769))))) (q (q (q (q (w 0x27344d58741116e 0x5b63738f430fba 0x5b4467824306f1 0x5443168a3304ae) (w 0xd6407b87bb0a72 0x1941b680090006 0x5460698ef10186 0x5b619781930465)) (q (w 0x16340c481650381 0x4444334165848a 0x1cd43ee8f43113a 0x3ac16981650db6) (w 0x9140ea816d19ce 0x13cc2868e85090e 0x1eec299800902a2 0x34c1b680f70006))) (q (q (w 0x14e429b802d00ca 0x22c416a8f4281a7 0x3dc00187bb04a2 0x34c075c0651a36) (w 0x207c2c989b28223 0x49c467889d10ce 0xdb475480d2824f 0x47c069c0650222)) (q (w 0xbb412c81268223 0x14cc3dd806501ee 0xc069811109e6 0x3d0c03686508223) (w 0x34c0ec811080db 0x22ec6b18838823f 0x3d7c328415190a2 0x18cc59785b702a2)))) (q (q (q (w 0xf3414982d11916 0x2ec63183d3077a 0xdc401182451ae2 0x1062bf80408177) (w 0x3e0c7800f0385 0x19407b80470175 0xb408884870902 0x1eec06985370a72)) (q (w 0x47c2868ce70006 0x13cc29987bb024e 0xc069811f04b2 0x2ee069825501ee) (w 0x241c6b340d3841a 0xbcc27841118fb6 0x49e0c88e88823f 0x3dc00187bb0fad))) (q (q (w 0x34e069816589e6 0x34c2748bf3164d 0x1941b68c4f0176 0xc3dd88cb01a6) (w 0x2ec24540d381ee 0x1a4c128833282db 0x5b459380290056 0x5b606980bb09d2)) (q (w 0x2c0a075c0eb01a5 0x6361b68cbd0a1a 0x3ac0c68f970d25 0x2fcc05d816d00ca) (w 0x2ee06982510176 0x186a069c0d11911 0x16b411685b7021e 0x12c08284e70b6a)))))) (q (q (q (q (q (w 0x1f744d587290502 0x3ae16983090c7e 0x3a14272811b1249 0x33e00180bb019e) (w 0x24159813d01a5 0x18a412287050046 0x2e74004410f884e 0x40320b6ce8d0566)) (q (w 0x2ec213818d96f2 0x3aa0c9c0650006 0x34c1c6800904ae 0x1a2407b80410326) (w 0x4f43dd8309021e 0x2ec067836d02da 0x22c429c80650006 0x91431840eb81ee))) (q (q (w 0x542087cb790046 0xf340e3406d80da 0x1b45a282470312 0x1c142db88ab0a8a) (w 0xb4c069838d0012 0x33c1b68539027a 0x43c70487bb0612 0x109c07b804101d6)) (q (w 0xacc00180bb00ca 0x2ec21380eb021e 0xc03280f70082 0x3a14272811a80db) (w 0xc492806d019f 0x371c1d3406d8176 0x12446ef850f1fd2 0x34e129853300ca)))) (q (q (q (w 0x2de401182450575 0x94c65d80d281d7 0x3dc05d80030082 0xc067806d00ca) (w 0x14e429b802d0176 0x33e01382bd00db 0x34e013802b1b85 0x1c142db8e1b0295)) (q (w 0x1f7406889cd0012 0x5b42468f4301d6 0x9c7b480c3084e 0x3a5402080d306b2) (w 0x1b427580bb1b8a 0x33c07b80030f76 0x632067c4a500ca 0x2ec21380cf0a1a))) (q (q (w 0x1a47c580650006 0x59405d806d0006 0x196650886e8007 0x18fc3ee89cd12e1) (w 0x21cc81c889480d3 0x77a036c8ab110a 0x1c0433a40bb83fe 0x252c42440cf8cf2)) (q (w 0x161c69f40eb915a 0x43e2a386c081ef 0xfa43838765089d 0x170c455894512ce) (w 0x1ed422c8a6306c6 0x1f6c3bf87e31262 0x225431f87dd139a 0x22bc4568b2f110a))))) (q (q (q (q (w 0x52e11a890c8237 0x1d420a8c0031109 0x11643ee81658a8e 0x14cc44a81510c7e) (w 0x1f920b6c8b1115a 0x18fc44287dd08b2 0x11642dc8b048313 0x21020c9c547031b)) (q (w 0x64e22c8193199a 0x64c4228c411211 0x282c2bc419386a6 0x2c8431d837d0e7a) (w 0x209a0cac30f104a 0x6520e0c83f07c2 0x20b20eac4590a8e 0xc3c0ea88451932))) (q (q (w 0x160c1a98e3f0382 0x21ca0c9c51d0326 0x63644a8547031a 0x217c22c8acb102d) (w 0x14740c68dcb112a 0x14cc0a8819304a2 0x22b40b680030166 0x2fdc415416d915e)) (q (w 0x2b3a0c6c88d1086 0x3f475984ef01b6 0x4ec07880f9003e 0x132c29c85371b5e) (w 0x3c600a85330006 0x11645468ab1103d 0x64e484884481f3 0x64c54680f910cd)))) (q (q (q (w 0x3c456487fd0a8e 0x634299851d05a2 0x3c5436040f18006 0x1f6c22c89ab03fa) (w 0x3ef460a88950fba 0x634078832f1322 0xc299816d1b32 0x824344863081e3)) (q (w 0x3e65b5816f0466 0xcbc05b80bb0c65 0x70c03382d30782 0x63c07b80f9001e) (w 0x2a32007ca33048e 0x265c43340678a8e 0x2de22c81950ea2 0x22744228bf71059))) (q (q (w 0x2de2a380b68177 0x230c4268bf71069 0x9640c680bb016e 0x1045198dc7001e) (w 0x14cc28e800301e2 0x347c447400f82da 0x1e52020c88d1112 0x1f6c4d581fd1e2a)) (q (w 0x2de458863f0fba 0x3c13780030a66 0x30c444a400f82da 0x3c63ed877f0177) (w 0x14cc00181890075 0x3e2998895001e 0x15e420f83bf0c6d 0x15f4118822b13aa))))))) (q (q (q (q (q (q (w 0x3c05990270d32 0x3e29b800302da 0x1f7c07cc2a104f1 0x15ec645817110b2) (w 0x20fc3cb882682db 0x241c3ee87290f7e 0x77415382550fb6 0x7433783f90292)) (q (w 0x8b473785af0b6a 0x15ec6458fe702e2 0x14dc28e8c3106fa 0x3c3ed877f0a72) (w 0x526299868d112a 0x8c42bd837d0175 0x1dfc299851d0292 0x22c431f81510fb6))) (q (q (w 0x26ac685888e8177 0x198a0a4c7dd01e2 0x116424f82eb16de 0x18fc44e888d119e) (w 0x15ec2db837d0292 0x1a8c34682311e72 0xc299851d0176 0x1a5c31340bb801e)) (q (w 0x8b450e83a28293 0x241c2d7816d1d7e 0x190c5bd87db0b6e 0x223c41582eb056e) (w 0x366429b85330006 0x2eac2fd416d8292 0x14e429b85330ae6 0x3c6078863e8313)))) (q (q (q (w 0xdf4299851d02da 0x2ec458800f0312 0x14cc078803a8177 0x217a0b6c0030a3a) (w 0x241c0c4c8ab1276 0x14cc01d863f0fb6 0x5b429988950006 0xd14085808a82db)) (q (w 0x257c49c82c118f6 0xe2c15682e50ac2 0x1ca410788ab1092 0x9d43f386bf0fba) (w 0x1f6c3bf8c3900f6 0x225419780030c7e 0x1474299803b01e2 0x2ec0b682510006))) (q (q (w 0x526007814902a2 0x8420b6ce6310bd 0xb7413c814718ee 0x1dfc35f81eb05b6) (w 0x1f9c4d58741120e 0x191c56287dd0fb6 0x216417587df0542 0x5b20c6c881111e)) (q (w 0xe2431f87db120e 0x225445580f10716 0x3132078c59b031a 0x22cc68585b71d7e) (w 0x3c43ee89ab04ae 0x2ec01d814909aa 0xc28e8533001e 0x14cc05d803b0c7e))))) (q (q (q (q (w 0x160c71940bb8006 0x8bc698857b0b6a 0x14e429b85330462 0x1d2a078c0030166) (w 0x1a544594149886a 0x3c05d80f10d1a 0xc3c0a48dfe82db 0x2cc1a9885f1062)) (q (w 0x3c481388af0006 0x5260b6800f0176 0x76c2d683d91f71 0xe8c12c83f91432) (w 0x66464585750b06 0x409c29c85370a66 0x2cc078868d0d2a 0x3c05d81490006))) (q (q (w 0x3e29b8539005a 0x187205dc3551c45 0x8fc2db861f0c26 0xbbc45688310b5e) (w 0x19f405d83a302ca 0x159c10780270056 0x1a4c118857b045e 0x19b45d140f1801e)) (q (w 0x22b42d781499cde 0xdf424f80f102ca 0x1dfc13d80890af6 0x1f8c3ed87c9120e) (w 0x22bc15086430fba 0x1a2c49e88b110be 0xcbc1178231061a 0x116424a800f0d26)))) (q (q (q (w 0x151c59040f182a2 0x1405d857a82cb 0x63617386c682db 0x35f436382e70679) (w 0xcf40f282d88327 0xeac08d419585ce 0x1a4a08dc49500d2 0x259c2974199801e)) (q (w 0x6242a2849f1552 0x241c3f189311156 0x116431f87db0efe 0x19f426a8e950313) (w 0xc01d820f001e 0x3c60a880f1092a 0x1040e0c4350fb9 0x216417582a10c8e))) (q (q (w 0x28742fd4041911e 0x8c4013802b01a6 0x3c37480b70d26 0x2de00180f1092a) (w 0x3c631f82b90fb9 0x22c40a88459016e 0x1a20eac895016f 0x5b40a689770736)) (q (w 0x3c00186930462 0x1a60ea80270056 0x369a0ecc30f10bd 0x2b341be8a2507c6) (w 0x3c01388ab0be2 0x1f8c49887dd0f6a 0x2ee00280ba83b7 0x18fc0ea806903b5)))))) (q (q (q (q (q (w 0x22034c8af115a 0x3ce20edc02707e6 0x1a4c345822f0292 0x1f743a0870a8293) (w 0x94c06188d50c82 0xac1e5866d09d6 0xc343458e95004e 0x76a0eec00f16be)) (q (w 0x1a40ea81dd0292 0x1ba4034c00f127a 0x17041384149801e 0x756459885f115a) (w 0x363c0a181a30891 0x65454a87510766 0x2ad478a83670542 0x1afc0fe887310d2))) (q (q (w 0x26ac3a08763120e 0x1f743f187db0fce 0xdf41cd80410c7e 0x53465e89770186) (w 0x3a54015802702da 0x22545af8231061a 0xc00780b700d2 0xb74378827a8083)) (q (w 0x1d0448385c70b92 0x1f743ed8ac516f6 0x216417586470542 0x11720a1c88f1112) (w 0x15ac41086050102 0xdf405d83a5097e 0x9ec03d8977095e 0x21a415087511b1e)))) (q (q (q (w 0x24c448381fd118a 0x1f743f187db1356 0x13540a188ab004e 0xc007802b165e) (w 0xbac75d40bb8c7e 0xc3402080ba8287 0x3c44a8e9516be 0x3ce2020c069016e)) (q (w 0x3aba05dc0d30c4a 0xf141df81c3120a 0x1ec4bb84af074a 0x242c2a282a104f6) (w 0xc3474a802b10d2 0x5c4d4822b0462 0x27345af868b0176 0x5363ed89070fba))) (q (q (w 0x288c0228b1309d5 0x16b431981db1906 0x53468585b70e0a 0x5c11580270056) (w 0x2d7c34580bb1156 0x1040a480b7112a 0x1f744d5800f00d2 0x752020c8b10c7e)) (q (w 0x2c641978cbd0186 0x1a4c118802702da 0xc02080b3001e 0x33cc2bd40458056) (w 0x8c40b6802b01a6 0xc02080b30d26 0x3872034c00f004e 0x17bc25784eb003a))))) (q (q (q (q (w 0x16d432588630832 0x1a402280d31e72 0x8bc4a38b190d16 0xc02080b30d26) (w 0xd9c50a4041801e 0x225422c810e808b 0x35da034c6430fb6 0xc03482a10282)) (q (w 0x22c40018885115a 0x1a940438d6a80d3 0x64476840b78da2 0x225403388ac8177) (w 0x210a033c003110a 0x2a9c42040d384a2 0x2f2c01680bb0c7e 0x2ee00180d304a2))) (q (q (w 0xcc405d82511099 0x3c03382ad0d26 0x22bc45880690082 0x46a033c00f127a) (w 0x19c00184d50c2a 0x8f42df861c80cf 0x19e033889480d3 0x10405dcedb0d25)) (q (w 0x24f445740d3801e 0x19e4588067001e 0x36ec2a380ef1729 0x22cc2e08a4b14d6) (w 0x1f7426a89ab139a 0x19e03388ad0c7e 0x1a4c198895711f5 0x19e03388b081df)))) (q (q (q (w 0x1ab405b80871989 0x9e2043c6c90d8a 0x7640c482a10302 0x11ec1738922816f) (w 0x20c402587911522 0xf0c1e385870172 0x5c440b857b0746 0x116445787af131a)) (q (w 0x1f9c35f87db120e 0xa8432187dd1312 0x3c49e865d09aa 0x1afc3ee89891a22) (w 0x2e615086430fce 0x2e4087ca0b0ae9 0xa8432187db120e 0x38944d4830d10be))) (q (q (w 0x66402083330246 0x2e60338151001e 0x1f6c48380b71155 0x135433e80b78c7e) (w 0x2e60a880b910be 0x2e205bc0b710bd 0x1a2a05cc89501a6 0x3c069c3f7182e)) (q (w 0x66a05cc0670172 0x16bc2bd811b829e 0x15fc2c086250746 0x235408886428283) (w 0x217c0e086468223 0x3e442f41499166 0x2da207cc7db120e 0xa4c46b818b00c6))))))))) (q (q (q (q (q (q (q (q (w 0x44407c86431e86 0x15cc2ba83a302e2 0x389409186a30282 0xb4345830d1352) (w 0x19c020800f0d26 0x2dc44240638172 0x19f426a8063112a 0x3c02080bb0006)) (q (w 0x13c40688bb080c7 0x1a8c05bc3f70696 0x3c05c80630d16 0x2d7c031c8b100ce) (w 0x217c0ec827a80cf 0x95c12c8ecc8173 0x4a408f897681f3 0x1040168b5f025a))) (q (q (w 0x190a088c00f00c6 0x19b475588d5081e 0x26a472d891d0ce2 0x1a4c62580bb061a) (w 0x1040318111005a 0x24c687411f801e 0x1f7439485608253 0xcc40018eab1e86)) (q (w 0x47c4bb83a50252 0x19c09681111352 0x18c0078041005a 0x1a4c186814880cf) (w 0x19e007811100ce 0x44600184d30eb1 0x3c0168c7300cd 0x3c5f980678082)))) (q (q (q (w 0x4a6147857a823f 0x332c1d08977023e 0x388a0a0c06700c6 0x3004455414984b2) (w 0x1f7445787b5115a 0x47c0a483e30c7e 0x3c49e80290282 0x19c00780d300ce)) (q (w 0x50601481b481a7 0x52601484410291 0x26ac3a081fd10f5 0x6e4139863f0fba) (w 0x266406a85ed0c66 0x2d400880c31ed2 0xa1c21d811107b6 0x25dc5ac8b47012a))) (q (q (w 0xa40208e0f0292 0x50400b830d0006 0x47c06986e9016e 0x3c031806716be) (w 0x1d0455a40639162 0x26342a38cda80cf 0x225442f88ad102e 0x11642a389ba816b)) (q (w 0x221444a88ad11e2 0x18c0078b18816f 0x35612781e081a7 0xc059858501dd) (w 0x94418480d481df 0xfb4068802301de 0x13ac274802d0012 0x116458840d18bce))))) (q (q (q (q (w 0x1a6445788951166 0xc442806301a6 0x3446af8e5081ab 0x115c06a84f309d2) (w 0x34c059800f1c1e 0x1040cc83330d32 0x33ba068c00300c6 0xb40938e0f1c26)) (q (w 0x1a6419980d10b06 0xc0598041001e 0x3460cc80d300c6 0xb206ac00f0d15) (w 0x10406a80d10282 0x34600180630166 0xc05981d70d1d 0x3c34983310052))) (q (q (w 0xe8a068c06301a2 0x161454940d586aa 0x16bc2db883681df 0x3dbc00a80bf029e) (w 0x15cc2c2864b0c9a 0xccc1d181230af6 0x26a40208bf31c4a 0x2cc068868b0d26)) (q (w 0x34c0018063001e 0x2e043c989368223 0x16ba05dc0bb07ee 0x47e0b5886318a6) (w 0x4442c1857509d6 0x34c4a380bb19d2 0x3c05980d10d26 0x44600180630082)))) (q (q (q (w 0x12bc08f864b0ae9 0x33a4712811109d6 0x251c06980410176 0x2cc068868b0d26) (w 0xe031800f0006 0x2c52007c547149d 0x37409c404194fe 0x344c22740638212)) (q (w 0xd601a86408177 0x3462ee87eb0c61 0x22d2069c2e31ddd 0x42c13d41098006) (w 0x1cdc074410b821a 0xbec27b86ea821b 0x116c45441118556 0x131c74080c0823f))) (q (q (w 0x224a060c0730596 0x145a091c45b08b2 0xc2a14127884a 0x52609781418a7e) (w 0xcf419f8237122d 0x5464ce83fc829b 0x3a5a0b6c5850ca9 0xbec0ad41898616)) (q (w 0x6663448ed682b7 0x289a0d1ce171165 0x6d623684c719b2 0x333a0dcc5cd1bc1) (w 0x6cc75a41c1898e 0x25c1ad85411776 0x364c4b48b0b007e 0x253c80b84b0812f)))))) (q (q (q (q (q (w 0x123c76c803f000a 0x162c34d8c128367 0x76e289837483af 0x1c5404e848d000a) (w 0x4bc4f88ea083bb 0x12e40ee81df8052 0x79665f894e83c3 0xb0c0f5c1b303c2)) (q (w 0x195c48c85850592 0x7fe25c8b0d1826 0x324a0f2c4b903c9 0x6fa101c35b0a16) (w 0x934003816f051a 0x1d400f801d06ea 0x3022103c0990026 0x1cac424820d8556))) (q (q (w 0x5f2107cba71002 0x22bc45680c90b7a 0x204c02680551146 0x2aec3e488731092) (w 0x83c5d388011006 0x1567d88b2f1156 0x15440e8ca91035 0x78c4708347116a)) (q (w 0x144c59b866d06ea 0xac2148207091a 0x1a540eb851d0a82 0x26c1ac81ff0c9a) (w 0x80c2c281e503c2 0x15625c858f16ae 0x7c28980751671 0x26402a8ea114e2)))) (q (q (q (w 0x163c2c281e503c2 0x163c0f281e104a2 0xd7c43540558b0a 0x233445f88c717d6) (w 0x200455d8b868133 0x2bba0f0cba702fb 0x26604c8fb102fa 0x206440d8a451505)) (q (w 0x392459780991046 0x67475081bf06fa 0x1ec51b8027025e 0x94c3f8869503ae) (w 0x19340b482510026 0x12e42c781b303fe 0x1546cf8b370b0a 0x20745228af08133))) (q (q (w 0x7820bec8231032 0x2cbc45a819d9f62 0x14741be8e050b5a 0x19b404c894f0962) (w 0x75c25c80551b3e 0x16140ff858f0d2a 0x26657a8bcc80ab 0x3f5c4258b6710c1)) (q (w 0x200439b8abb0ad6 0x1ec59781bf95de 0x1c1d28445129e 0x22d404c8fb104b6) (w 0x19b4702837d0d2a 0x7860108a711b3e 0x78e341831b10bd 0x8453881c103c1))))) (q (q (q (q (w 0x150422180988383 0x181a04cc01d11fe 0x7447f80990146 0x26452888b48133) (w 0x1ec04780930a3a 0x12e40e084b1095a 0x108c08b408f8d2a 0x367c59c806f0046)) (q (w 0xa42047c08f166e 0x15045688337036e 0x11143f8860719ce 0x2546088a1f03ca) (w 0x161402a8c55011e 0x75c25c858f0c9a 0x7aa02ac1ff0d2a 0x32cc4a0408f8972))) (q (q (w 0x1ec34a851d116a 0x22d47d881be8133 0x12343368377165e 0x1a5425c800900ea) (w 0xdb4011804700f6 0x26475080c506fa 0x3ab2051c08f06e2 0x3d2438a8027049a)) (q (w 0x28c00e85151672 0x75c04c8ea1077a 0xb0c047836d03fe 0x1f5425c89870cb2) (w 0x4bc38a401d80aa 0x741ad850b14b2 0x196416189870faa 0x83200ec4b900aa)))) (q (q (q (w 0x5f44a088010e56 0x264578884e8133 0x26645a8a451156 0x1a5425c835b0096) (w 0x19b42d640a38a3a 0xdf404c417d891a 0x253c28e808f12c2 0x31425c817d0096)) (q (w 0x253c1be80a306e2 0x26604789610d2a 0x22fc4638b4f1b7d 0x2cbc0ce8359119a) (w 0x253c1be851d0132 0x1a540eb801d12c2 0x1964161808f03fe 0x1543ea84b9130e))) (q (q (w 0x123c0218ed8803b 0x261c3ea801d0133 0x1c5200ec4b900aa 0x4bc0ee40a383be) (w 0x1d20bec4b1095a 0xd441ba801f0086 0x261c6cf8b3902fa 0x1964161801d012e)) (q (w 0x1f540ff86950972 0x30745fe419d80aa 0x1d3439b81b7974e 0x3b620dfc74912fa) (w 0x253c1cf804706ea 0x2620e0c4b91d42 0x4bc258839f06ea 0x12e40e08d750a82))))))) (q (q (q (q (q (q (w 0x25c0ce85130a16 0x1f544c382c3003a 0x7fc34a80550cb2 0x1cac114401d8972) (w 0x8a202acba71002 0x12e432c82930096 0x360445a4097803a 0x25e04b872712fa)) (q (w 0x1d41a8801f06e9 0x3a844a7803f1db2 0xfe25c80970a3a 0x2ef404e812f0959) (w 0x10841ba800506a2 0x12e401f848d091e 0x12342798e38807f 0x15625c80550096))) (q (q (w 0x1bd204bcbd10fe5 0x2ce40258b6d133e 0x1ec04b89b309e6 0x15602a851d129e) (w 0x53204bc58b130d 0x2d0c4d982eb09fe 0x1fcc40087b9137e 0xc6c4428b070e9a)) (q (w 0x205c44a8085116a 0x27639b892a8133 0x123c005804b0155 0xd441ca817110e6) (w 0x3aac2b980990aea 0x22cc4c388310526 0x22540428b1f1a86 0x217c32c82cb102e)))) (q (q (q (w 0xbac33340ab93c2 0x7065228278833b 0x208a0ebc12316b5 0x2e9446941dd9596) (w 0x75c091888083bf 0x75e17588688247 0x48a072c54701c9 0x2aa0f0cc510006)) (q (w 0x1b520f5c57d099a 0xc40bb86ad0112 0x3a3c5fe83830a92 0x1e0c36e847b0f5e) (w 0x217c14e87770e6e 0x26fc10e80628113 0xb6c16e833f15de 0x2243a1874d1002))) (q (q (w 0x221447882eb053a 0x20c4439885f1166 0x29b445a8895148a 0x18e0f580a50596) (w 0x217c45987fd0131 0x2ae40318dcb1062 0x2254565885e8113 0x11ac5e08099902e)) (q (w 0x2ae40318dcb0112 0x2214478847680c7 0x1fcc3bb8c250113 0x68c451845b1366) (w 0x14b20f5c8b3110a 0x10e439b8d2516ee 0x26cc71c8a050fe6 0x24020ffc85f053e))))) (q (q (q (q (w 0xecc1da84510856 0x257443988f10016 0x2e4692817700f6 0xa7c39b87610f5e) (w 0x532101c85f102e 0x1ee45d389bf022a 0x1d0c3a6880105ba 0xbac0ff84ff0406)) (q (w 0xa7c18d81eb09aa 0x205c42f88851166 0x125430a88b51062 0x7ae2be80630956) (w 0x1de43b18db10765 0x23c422d800b0112 0x205c44288a3145a 0x15f425584951062))) (q (q (w 0x7ac6a184bd08d6 0x84c0d1406380c6 0x80e27980030d32 0x7ac103c69b1d25) (w 0x15ca106c4f30406 0x72c2da420f86a2 0xd543a082db115a 0x2439a865f0b82)) (q (w 0x94c5cd88370ae6 0x22d440b88950636 0x12e412a88b310be 0x13cc1068207098e) (w 0x92c31942078afa 0xdd4010841b0423 0x246c98a331af6 0x28bc59c8d9f00d6)))) (q (q (q (w 0x1744165857d0156 0x1ae279820d040e 0x2a94055c51d128d 0x228c230877f040f) (w 0x2acc10342138006 0x205c451889508c2 0x1a641658c1310be 0x834035800303ea)) (q (w 0x2e6c45a406b8afa 0xb6c64688ac840f 0x20dc2db865f0b82 0x22cc10387350e82) (w 0x205c44a88b50636 0x2b841648a6d10be 0x3afc456420d80d6 0x1b7210cc5b70b82))) (q (q (w 0x14743f98dc51cca 0x13cc10c8e3b0cc6 0x2ae475582eb0346 0xb245368ae1116a) (w 0x1ac4c3820d098e 0xb2453688b30afa 0xe7c755406b80d6 0x1ac10cc573041b)) (q (w 0x2252035c2510afa 0x200439b822193d6 0x26ca114cbc1174e 0x205c42f8207193a) (w 0x12e412888b3112a 0x29b40fa806b1bce 0x1ac4fd42078ba2 0x222118ca6d03ea)))))) (q (q (q (q (q (w 0x2f0445184bd08b6 0x8744f14233910a 0x18e457789bf05b6 0xc5444284bd0112) (w 0x9444f542438eee 0x225454e88f11b96 0x1cfc11984d50486 0xbac3bb873712fa)) (q (w 0x22144d987f30fda 0x632119c8b51166 0x73c16d418d85d2 0x81c11982308487) (w 0x1ac2e881f514da 0xb2c25c8228840f 0xb2415f867d03d6 0x2740eb41eb840e))) (q (q (w 0x26ac3328dcf112a 0x2f045d388010ffe 0x27633e8a450cba 0x2744d98c9710bd) (w 0xb2c149806b03d6 0x81c15f8a450cba 0x2e840ff409d8cfa 0x13544d988170fe6)) (q (w 0xafc165806b013a 0x84125409d840e 0x23c45cc41d788aa 0x28ac6258c13115a) (w 0x1fb43d08213112a 0x26cc34c8b1f0fe6 0x27445a885f102e 0xb2c15f806b0afa)))) (q (q (q (w 0x1654609409d840e 0x7fe22d855683d7 0x77643581dd1141 0xb2c06080711a0d) (w 0xafc03142138972 0x1a02031c20700d6 0x75c760406b8866 0x108459c41d7883e)) (q (w 0x162c34f4229891e 0xb2410342318cb2 0x8c611886568467 0x56e18d829502b5) (w 0x916230852115d5 0x91e6ac85211009 0x13466086cf0e5d 0x13623080cb00fe))) (q (q (w 0x148c04180670dad 0x19e06481350626 0x1d4203fc5df1635 0xf7a126c1591832) (w 0x160c585824f9776 0x22d212dc4b90736 0x1cc47f425f8d2a 0x9be066868c84c3)) (q (w 0xb5a140c797105d 0x26d441f42878a42 0x1a041118684851b 0x13a423a8d6e851f) (w 0xace62985b4854f 0xae629089651aa5 0x2ff2160c0051db1 0x25f44838a030932))))) (q (q (q (q (w 0xe6c07b802c85a3 0x2e9a07bc53b0a7a 0x19f45e0825d0d72 0x20fc16886c085a7) (w 0xb56260865a85a3 0x70216bc1911a75 0x118415c41c18fde 0xb662f988c88573)) (q (w 0x2cc2176c9df1759 0x3142b942ef8262 0xacc2bd42f38832 0x48609081048567) (w 0x3502184c54f1815 0x254441e430b93ce 0xc4e5d388bf10d6 0x22aa198c58f1341))) (q (q (w 0x36242fc817100a2 0xc6c4be89070d06 0xd1622d88a2866f 0x212444a8927102d) (w 0x21cc22d80f2868f 0xd2e07988aa8693 0xbec132435f910a 0x16d420c83fa84cb)) (q (w 0x336c13c43718b5e 0x1aa41b086c686ef 0x15142a5818486c3 0xe2e65a866086f3) (w 0x2b4057803100c1 0x195c2c4869e80c3 0x16143ea40ad8cb2 0x19d46028676815f)))) (q (q (q (w 0xe144998f7a871b 0xea612784ac874f 0xece4ed8e091665 0x49e33c81270ced) (w 0x211441f85211595 0xed642a880b108e 0xee634d841d0c5d 0x1cdc1ddc27910bd)) (q (w 0xee467d8022877b 0x1a6c33a86770206 0x225c29088a48047 0x200439e83128773) (w 0x2f0409186dd0c76 0x1b7c35e80888627 0x47c4484089965e 0x47c1a28b96823f))) (q (q (w 0x2cbc18984bd0112 0xe12044c4f300c6 0xc4e597863b0e7a 0x24189820f03e5) (w 0x13341ff825304aa 0x19f4339826f03c2 0xafc39987a30112 0x2cdc48e85d90bc6)) (q (w 0x194c32a80230bca 0x2e3444240898d36 0x7ce45688a310e6 0x22b4424821f1061) (w 0xc4e2ec85b7043f 0xc4a1a2c1310d19 0x2b1a1e0c0230112 0x48c4558831194a)))))))) (q (q (q (q (q (w 0x16dc0f984bd1092 0x194c2f28b37123a 0x176459780890d36 0x2e1449e43c38046) (w 0xf1e0a08946878b 0xf2634681310d15 0xf2e31d87310ac1 0xf141e6c3c9078d)) (q (w 0x7721e2c69b0ce6 0x48c5e083b505a6 0x23c42a3877a83bb 0xb4e45188ad110a) (w 0xb0c1e281dd097a 0x194c04483c11846 0x1764279869b0caa 0x8c2f28b37123a))) (q (q (w 0x176427982d2876b 0x8c2f28b37123a 0x55a1e0c69b138e 0x8c2f28b3700c6) (w 0x308c0ee43c38786 0xf041e18dab0112 0x179459b891d0d36 0x36ac13740898046)) (q (w 0xf2411581410496 0x224339868d0d16 0x8c2f2869b076a 0x1a6c13783cc8113) (w 0x2bd46bd43b58ce6 0x36ac1da43c18922 0x2c941e043b58d36 0x22433c8dab1d26)))) (q (q (q (w 0x22221e1c0230d36 0x31742a3881b148e 0x4cc2548576878b 0x9ec13c807b02e2) (w 0xb41e28727120e 0xf2c5978a311b32 0xb8c1e184cd10be 0x308c74980fb01ea)) (q (w 0x176432986550526 0x36ac1da8a45066a 0x272c34d80890cf2 0x39436040fb8046) (w 0x1c9c2b040e5920e 0x12f4261885f01ca 0x308c3298e9301f6 0x29142ec86550526))) (q (q (w 0x1a6c0448dab076a 0x110c24e40e58046 0x47a07dc4ef09d6 0x3d407d86b90d0a) (w 0x291407285d90bc6 0x19e46d58c23076a 0x22474980231396 0x135c45143c38d36)) (q (w 0x7744e383c305a6 0x3a4c07a85e301f6 0x36ac1da85d91846 0x272c34d80890cf2) (w 0xf02072c0e50046 0x2c9474980e5161a 0x36ac01180890cf2 0x3a4c18940e58d36))))) (q (q (q (q (w 0x1a6c07280230112 0x211c22d88428047 0x21740d488a48113 0x21c441788151106) (w 0x39dc1bb40e59152 0x217c22d8b2f148a 0x2ca07dc06301ca 0x8c2be869b0d86)) (q (w 0x221c4da88428353 0x26d443a41dd9056 0x225a169c8411052 0xc4e422882d136a) (w 0x215441e89b5117d 0x24c42a286d8876b 0x118414088468783 0xa063d587290782))) (q (q (w 0x29bc41784611a41 0x6a414083870a8a 0x26d2140c0230b16 0x209c42e83c188c2) (w 0x6a42c58281107e 0x13cc76242818046 0x72c6ed85d90b66 0x1c8c36082db165e)) (q (w 0x118417287270e7e 0x212c45290292042 0x6a42c5869b0502 0x225a140c0230afa) (w 0x211442d882d0c32 0x8c2be858b0502 0x23442308d368503 0xa04437887110ea)))) (q (q (q (w 0x8c2c4857d0b16 0xebc4b942818352 0x5ec537815f034e 0x1c4c39a89cd0a8a) (w 0x55a1d7c7391262 0xa0433980230b16 0xf0e5f280228503 0x22921e2cfcf1121)) (q (w 0x20bc40a885d0f62 0xf2e31c846110e2 0x25441d78e9b1089 0x21bc42d882d112e) (w 0x4bc38a848e879b 0x5f625684b102fa 0xf2c1e68e9b011d 0x16242be858b0352))) (q (q (w 0x29c21e5c69b0046 0x2c4246848f0a26 0xa0428e894f095a 0x8c34d8aa10cae) (w 0xa5c33543cf898e 0x211c42e88a5092e 0x27e42308281105e 0xf2c26383cf079a)) (w 0x162c00a857d0d36 0xf2e0d480230b12 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,0xcc8108044012),(1,2089179),(6,0x6202900500248110050018),(7,25569353810),(11,0x7483981bc0db),(13,0xf805d02d013005801c),(14,0xfd07c835c1aa0a9),(17,0x7e83e41e20e8),(18,0xca813805c01e),(26,66524212027414),(29,0xe606d83581a8078),(30,0xd886240aa04c02100b0044016),(31,0x1fc0f9074035c1aa0c805b02d0152098),(32,0xbe05c00fa0710360138090029),(34,0x7902a8148092014),(38,0x16c0ae03c01c00d4032013),(40,0x7c839c1520a6),(42,0xfc07c835c1aa0b605a01fc0fa038),(46,0x30803400e006002a012),(47,0x2280540298070030015),(48,0x11808a01500700340100070032008),(49,0x3f81f20f1073835016a0a8),(50,0x5901ac0c803881ac0ac055),(51,0x5b02b80d403e019),(52,0x17003881b80d602d),(53,0xd085f80fe05e02e016c0aa015),(54,0x2ac0e606b035019005e),(59,0x3b41a80b805a82b4138098),(60,0x6c03501700b404c8258124088),(63,0x7e83ac1b60cd),(67,0xab04d80ae0520260108070037016008803c01c),(68,0xda06a02d00a6034),(69,0x13806c02e00f006002e012),(70,0x26c06f02b013807c03801b8078030012),(71,0xfd07c83981ae0d506402d8168098),(75,0xf9078836016a0a9),(76,0xd605b02600bc052),(78,0xf9078839c16a07d),(79,0x3601ac0b8050026c12e088),(81,0x1f20e606b83541900c505b026012e095),(85,0x7f83e41e205f),(86,0x1fc0fc07c83601920b8),(87,0xf9073835c152099),(89,0x7c83981b60d4),(90,0xea06b02d8130052),(91,0xea06b035019005c),(92,0x9b02d8070016),(93,0x5502a005702a814409c048),(96,0x1f20d505a8274132088),(98,0x6d03301960c7),(102,13893099702),(103,0x2000fd07803a81b80b4),(104,0x10007883ac1d00ad),(105,0x3701aa0c405e81e4070035),(106,0xd6067032c1900c7),(109,0xea0670330196093),(114,0x4001fc0f107303681a80c805b02a013005a),(115,0x14001f00e006001d),(116,0x34807f03e80f8070035),(117,0x16407502d0150071),(119,0x10007c839c16a0a9),(120,15436030034),(121,0x6702e01540a4049),(123,0x1fe0e706f835c1920a9),(124,0x73835c18e0b7),(125,0x2000fe07c83c41d40da06a032016c0b505402600aa038),(128,0xf007501f40dc06c035818809403c),(131,0x1fa0f0075037017809d),(132,1794174),(133,0x13601c00dc04201f),(134,0x26e07f03e80f8070035),(135,0x26c0e807380f8070037),(136,0xfa05b02b815406a019),(139,0xfd076037019a0b4),(141,0xb605702ac1500a7),(142,0x36205e02d808003e016),(143,0xfe06d03500fc053),(144,0x37017809f04e826812e094),(145,0x6d03581a8053),(147,0x2000fd06d035017809c),(148,0xe706302fc16e097),(149,0xd203f01d407f03500f8070035),(156,0x9c02e0108078038018),(160,0x6f835819c09e),(161,0x2f813a06f036c0fa03e),(162,68726054158418),(164,0x6f835819c097),(165,0xbe057829806202b),(166,0x28004e02600f807803801600a403c019),(168,0x1d40e807383301960c2),(171,17047126184),(173,0x7f03e80dc06a014),(176,0x164038819c06a02d),(178,0x6b02f015c0a4046),(179,0x7582f415a09c),(181,0x7e03741a80ad),(182,0x10007c839c1700a9),(186,0xfd07603701980b5),(190,0x7e83601ae0d5064031816c098),(195,0x31006601b00b804e022),(196,0x2000fd06e835417a0b5),(198,26374406205),(201,0x1890a001c409c04c01f00e003c01c),(202,0x28013a01f00e005a01a),(203,0x73831816e0a3),(204,0x8083fc1be0d705c02dc152096),(206,0xbe01f40d805c),(208,0x2fe07f03e80dc06a029),(209,0x7e03681a805d),(211,0x12801a80a404c008),(212,0x7e83e41e20db),(213,0x25004901800a4048019),(215,0xf906a832416a0a9),(217,0xf907303601ae0d50640310168098),(218,0x3f81f20d906a81f806e017),(219,0xbf04d81f20d706a81fc070037),(220,0xc201c40da01c),(221,0xeb06d835419a0c4),(222,0x166035819c06e02f),(223,0x5041f20d706a81fc070037),(224,0x3f816c07d03600e006e026),(234,0x7e03a816c01a),(235,0x4001e20e8067032015c0a8),(236,1491007),(237,0x1fa0dd06a832018a0c2),(238,0x1cc0d405a02a00a8052),(239,0xfe07e03a80fc06d),(240,0x6b03500fc053),(241,0xbf02d80fe06e),(242,0x3e41cc0d706a832018a096),(243,0x12a03500b8056025),(245,0x8003e41e00e606b83541900a8),(246,0x7f03f01e00e6),(247,0xdc06a832c190094),(249,0xea06d035019006c),(250,0xff07c83c41ce0b8),(251,0x6a40d803c01800b4054024),(254,25503285373),(255,0x1a103e81700b6055),(257,0x1fe0f9078835016a05d),(259,0xf9078839c1700b5),(262,0x73835c18e0b5),(263,0x74039c18a0c3),(264,0x3c41d80e806802b81580a8),(265,0x1f20d706a82d4132088),(266,27985068067),(268,0x74039c1ae0b5),(269,0x4e825406a01e00b004401a),(271,0x7502d015006c),(272,0x9b035816c098),(274,0x6900dc03e01800bc054026),(276,0x1f20d806b835419a094),(280,0x1fc0fc07c83601700a9),(281,0xf9078839c16a0a9),(289,0x13a03580f807802f),(290,0xfe071033816c0ae049),(291,0x7f037016c0ae016),(292,0x3c41d00b805a82b4152088),(294,0x34218d031016c06a025),(295,0x3c01d00df06c032418c088),(301,0x3e41e00e706b8354192088),(303,0x8083f41f207e),(304,0x1fa0ed075835416a095),(306,0x4d00fa05501c00d4048019),(307,0x310071037819c05c01e),(311,0x8003fc19e0b6),(312,68726724943898),(320,0x1fa0f907882d816805e),(323,0x3f81ac0ce06202d815c0a4046),(326,0x16c0b4033814806c029),(327,0xbf01fc0bc02f),(332,0x15c0aa03e01e00dc06a019),(333,0x7901e00dc06a024),(339,0xfe074039c1b80db0670328144092),(344,0x13403e81e406a029),(345,0xeb073832818c0ac),(348,0x7f02d815c08c03e),(349,0x1e20ec06c832418a0b0),(350,0x1bc0dc06d835418809e),(352,0x1b00d5062030c168098),(360,0xce82d816807f031015c070034),(361,0x1cc0c805a02a00a4048),(362,0x2000f9074035c170099),(363,0x78839c16e0a9),(364,0x1f00f003f81e00de06b),(367,0x9d02ac07801a),(374,0x1d60e8073830c15c0a2),(375,0x6b831817e09f),(377,0xed074039c1b40cb),(379,0x13401c00d405a014),(380,0xb305000e206703100f007002f),(384,0xbe01f406a02d),(388,0xd0819c0b6043),(389,0x17d03e816c0aa014),(393,0x1cc0d605a02a00ac052),(400,0xc4013807e037),(401,0x79037019c070026),(403,0xbf01fc0e202f),(404,0xbf01fc0bc01f),(405,0x2fc13603f80e006e02f),(406,0x2fc13603f80e006e01f),(408,0x10007c835c1920a9),(410,17047216310),(411,0x6741f20a903f81c406e035),(412,0x2800b403e80f8070030),(413,0x3f816c0b405401f80ce044),(418,0x8003fc1be09f),(419,0x6b02d013005e02e01540a4037),(420,0xc803381700b6055),(421,0xe602e01540a4049),(422,0xce05702480dc052019),(423,16108044397),(425,0x7c839c15e0a9),(429,0xfd06d83601aa094),(431,0xe606a01700a4049),(432,0x3120450160088038012),(437,0x14402a012c090045),(439,1319067),(440,0xeb06d03381840aa),(441,0xdd0640314130095),(443,0xc405201f00e006e026),(444,0x12603180b8050027),(445,0x3e01b80d606a83201880b5),(447,0x15602b8124086016),(449,0x2ac07f02b814809e049),(450,0x9b039816c0a8),(453,0x1f40d805e02e016c0a404a),(454,0x2000fd07603681a80cc),(467,0xf0075039816c0a8),(468,0x3c01d00d806b832418c088),(471,0x26e06702480dc06a029),(473,0x8003fc1ae0b7),(474,0x1fc0e605a02a00fc052),(476,0x1cc0da06b01fc0cc05f),(477,0x13605b00f8070026),(478,0x1a505b00f8070026),(480,0x6702d815c06a029),(481,0x7e83e41e2066),(482,0xfe06a02d80a803f),(483,0x1fe0f9078835819c09e),(484,17181958303),(485,0x1fa0f9078835416c053),(486,0x2000fd07883981ac0d506402d8150056),(487,0x3f41f20f106b835416c099),(490,0x7c8324152099),(491,0x13406b02a00ac035),(492,0xfc07803b41ba0ac),(496,62129588052009),(514,0x6c03501700b705a026412c088),(536,0x7403981700b60548290144088),(539,0x2d015207d038819c0ae036),(548,0x1540a603401600a004a022),(553,0xbe01fc0fa055027013007e02c),(561,0x3c41d00b805b82bc152088),(568,0x6c035c0fe07d031015406e035),(569,0x2fe0de06d81f40dc06b),(570,0x6e036c19409f),(575,0x10007c832416e0a9),(589,25301958781),(597,0xf9074035c16a099),(601,0xf90788324170099),(615,0x3f41e00ea06f837013c09b),(620,0xb501b80d806b031017c0ba05b),(640,0x9d026c07c035),(641,0xba05a02a013005801c),(642,0xf906d835416a099),(643,0xf906b83241700a9),(648,0x5f828007f01f00f007001f),(653,0x17d05a01f4070024),(662,0xbe05a02b013805c01e),(664,0xfe07d036017807c03c),(666,0xf9078835c152099),(680,0x170038814009a030),(681,0x1ac0c604e017008803c012),(688,0x9a0350168098),(696,0x3a81bc0db067030813e093),(725,0x19c0c4057029012406e019),(738,0xfe05a82a00e2067),(747,0x14003c80f806a030),(749,0xaa05202480d4052019),(756,0x7d03881b80d8029),(771,0xfd06d83601aa0c4),(776,0x1c00de06a033013805c01e),(783,0x2e0071036017c09e030),(797,28991832146),(802,0xf205c02a8148070014),(803,25233924151),(825,0xff07e83e41e20d7),(840,0x2f01700b503101540a4049),(850,0xc28108044012),(851,0x16403601880aa049),(852,0xc48108044012),(853,26374594578),(854,0xc68108044012),(855,0x6c035414209e),(856,0xca8108044012),(857,0xc8813005801c),(858,0xcc813805c01e),(859,0xab81f40d805c),(860,0xbf8350168098),(862,3514709),(863,3547457),(864,27716763730),(866,0xc2013005801c),(867,0xc4813005801c),(868,0xc6013005801c),(869,0xc8813805c01e),(870,0xca813005801c),(872,0xc2813805c01e),(873,0xdc06b8354132094),(874,0xc6013805c01e),(878,28253634642),(881,0x31a03400e006002a012),(887,3449113),(889,0x7902a814808801d),(892,3514711),(893,3514715),(894,0x7501fc0de067),(895,0xdc06b835419a0c9),(897,3219749),(905,3481897),(906,0xb604f026012e095),(907,3186987),(913,3383643),(916,3416373),(917,3449141),(920,3547445),(921,0x10007c83c416a0a9),(923,3449143),(926,3547447),(927,3383611),(928,3416379),(930,3416411),(931,16107577515),(935,0xd806202a8148092014),(936,27985199186),(937,0x16403601500a204e026012005201c),(939,0x1ce0d706382dc14e09e),(941,3252551),(943,0x2aa0490230110052019),(945,3481929),(947,3219787),(952,1482806),(954,0x7902e01540a4049),(955,3449173),(959,3383639),(961,3449175),(963,0x6701e00dc060029),(965,15772237997),(967,0xd201ac0bc05c02d814807c03c),(968,0x14003880f006e029),(971,20669964329),(972,0xc305b0278130097),(973,0xf90738324170099),(975,0x13603f80e006e026),(976,3449189),(980,0x16403e81880aa04d),(982,0xb381fc0dc03e),(983,0x9b02d8070026),(984,0x19c0c405702480dc052019),(985,3383659),(986,3416427),(987,3481963),(990,0xf907383541920b8),(991,0x9b00e006e026),(992,0xb201b004e023),(996,3481969),(998,0x1880a40380148098048008),(1000,0xc405502480e006a029),(1001,0xfc07803ac1980ca),(1004,0x7d03880e006a029),(1012,0x1f80f0075835418a0c3),(1013,0x7603ac1620ad),(1016,0x6c035418809d),(1021,0x7f03881ac07c029),(1022,0x5b02a0130039),(1030,0xb605a0260072035),(1042,98967321255991),(1073,0xfc07803b41ba0d4),(1093,16107151469),(1131,0x5b02a00f2039),(1132,0xd806a831016a099),(1133,0xe8073831816e0a9),(1134,0xd806b831816e099),(1135,0x74039c1ac0ce0640308152092),(1136,0x7603ac18a0c3),(1137,66527634800696),(1138,0x2000f1076034015e0ab),(1139,0x1f40d805c02b815406a019),(1140,0xc4013805c01e),(1141,66527702081604),(1142,0x19c09c04201b809c03c012),(1143,0xe706d833c1880c3),(1144,14228717637),(1145,0xf907383781ae0c9),(1146,0xbe01f40d8035),(1147,0xbe01f40e2035),(1148,0xbf01fc0dc037),(1151,0x7e83b41d609c),(1153,3137657),(1155,3383607),(1157,0x1f80f807302d815007c),(1159,0x980420160088038012),(1160,0x2a8130084035016008802a012),(1162,0x2000f90788360152099),(1164,0x10007c8354152099),(1166,0x7e83741b60ac),(1167,0xf007502d00da034),(1168,0x1a102e01540a4014),(1172,0x26c06701f00e006e029),(1173,0x26c05701f00e006e019),(1174,3481957),(1175,0x6c031016c0aa049),(1176,3481959),(1177,2941239),(1178,98966247743509),(1179,0x1f80f0075836c19e0cc),(1182,0x7f83f41e20de),(1183,0x10007e83e41b60d5),(1186,0x7503980e206f),(1187,0x7f83e41e20de),(1190,0x2d407103601ac0ce04a),(1191,0xf906f035c1aa096),(1192,0x9b019c06e029),(1193,0x2a805c02a814806a01d),(1194,0x1640310154092024),(1196,0xde06d835415809a),(1199,0x7901e00e006a014),(1200,0xd706a832418c096),(1201,0xfe07103701b00a0037),(1204,0xe706b8354192096),(1205,0xf1073832418c0a6),(1206,0xf9074836c1a80c5),(1207,62129588289604),(1208,0x16407803a81a80c8),(1209,0xb2019c088024),(1210,0x2cc06e033818809e049),(1212,3088753),(1213,0x1a80b6054019c0a8027),(1214,3383679),(1215,0x7f03c8178070037),(1216,69827109437495),(1217,2924853),(1218,56629412667433),(1220,3416405),(1221,0x75832018a0aa),(1222,0x9b015c06e019),(1223,0xd806702e01540a4049),(1225,0x9d00f806a02a),(1226,25703686200),(1229,0x6801b00d703f80f8070037),(1230,0x74039c19e0cb),(1231,2548021),(1233,3137833),(1234,0x10007c835c1aa0b8),(1235,0xf9074035c1aa0b8),(1237,3416445),(1238,0x7d03c8170078038),(1240,0x2ac057029011806e013),(1241,25502392412),(1242,56630352191529),(1243,69825297031209),(1244,0x19d03f815c0a404f),(1246,0x16403e81c40ce024),(1247,0xbf01fc09e03e),(1248,0xf906c032416a0a9),(1249,3449209),(1252,2548009),(1253,0x7e83c41da09c),(1254,3416421),(1255,8523817070),(1256,21542379561),(1257,0x10007c836016e0b5),(1258,0x10007c83c41ce0d8),(1259,0x6702fc14e09e),(1260,0x74039c1ae0c9),(1261,0x8003fc1ae0cf),(1262,0x74039c16e0a9),(1263,0x74039c1960c3),(1264,0xf9074036016e0b5),(1266,0x16603f81c40ce046),(1269,0x9b02d8130057),(1270,0x17e03f819c0bc04f),(1271,0xbe01f40e205c),(1274,13020446871),(1275,25502392433),(1276,0x3e41ac0d505b02d4132088),(1279,0x25007102480a4048019),(1280,0xbc05c02b815408c014),(1281,0xbf01fc0bc037),(1283,0x10007c836016a099),(1284,0x7902e01540a4044),(1287,69827109306430),(1288,3407993),(1289,3121273),(1290,0x7902a8148088014),(1296,0xe8073832415c09e),(1300,0xb283f00d805c),(1301,0x7c8364192056),(1303,0x74039c1ae0c3),(1306,0x3a01ce0b805b82c0152088),(1307,0x5b0278130097),(1308,0xfd07883b41ba0d5),(1309,0x10007e83c41aa0bc),(1310,59380205002793),(1312,0x7f83f41f20be),(1313,0xb281f40d805c),(1314,17047142463),(1316,0xbe01f40b8035),(1317,0xbe01f40d605c),(1318,0x2ac06702f015c0a4049),(1319,25569280082),(1322,0x9a01e406a024),(1323,0xa000dc06a020),(1326,0x156063815c0a4016),(1328,25503432796),(1330,0xfe06e01f00e006e026),(1331,0x7f03700e006e026),(1333,0xbe01f40d603c),(1337,0x9b00e006e016),(1338,0x10007c83a016e0b5),(1339,0x7302d81560a7),(1341,0x164036018809a049),(1342,0x16606b01b80ce049),(1344,0xe603e81ac08803c),(1346,0xea05401fc0e203e),(1347,0xff07e83c41d80bc),(1349,0xd081f40ce04d),(1352,0x15402e015c0aa014),(1353,0x10007c83a016a0a9),(1355,17181958239),(1356,0x17e03f81c40d605e),(1357,0x35815007d038819c0ac037),(1358,0x15402e015c0aa044),(1359,0x8003f40da05d),(1360,0x10007c835c16a099),(1361,0x17003881b80d8029),(1366,0x25007101c00a404c008),(1367,0xce05e02e015c0aa049),(1370,0x9d00f806a01a),(1371,0x166037019c06e023),(1372,14363033683),(1373,3449191),(1375,1499188),(1376,0x26805501c00d4048019),(1377,0xf9074035c1920b8),(1378,0x17903e80f807001d),(1382,0x16603881ac0ce046),(1384,0x1f20d705b8280132088),(1385,0xd283581a8062),(1386,0xfe07d03701780b803c),(1387,0x3601aa0b805a8280132088),(1389,0x17e03f815c07c01f),(1391,0x17c03e81c40d605c),(1392,0xff07c83c416a0a9),(1393,0x13a03e80f806a02a),(1394,0x7802d00e003d),(1395,0xfe05e02b815406e019),(1396,0xfe07102b814809e049),(1399,25636626542),(1402,13087719604),(1403,0x74039c1be0d906b833817e09e),(1405,0x14802a8140092046),(1406,0xeb06f03701b60b5),(1407,0x2c807d038819c0aa049),(1408,0x39c1bc0d706182d813c098),(1411,0x1a501f00e006e016),(1413,0xe706f035c1aa0c9),(1414,0x10007c83541920a9),(1415,0x1f40e206b02e01540a4044),(1416,0x19007d03881700aa052),(1418,0x17003881b00a0029),(1420,0x7f83f41f20de),(1423,0xff07c83c41d00d8),(1425,13758865588),(1427,0x7503381960c5),(1429,0xfe06a03200fc045),(1430,0xdc06d832817a09d),(1431,15705358435),(1435,0x7e83741aa0ac),(1436,0xf906e035c1aa094),(1437,0x7883b01d00d6064031c1840b0),(1438,68727597342761),(1440,0x5e82d016209c),(1441,0x17e03f815c06e01f),(1444,0x7f837c1ae0ae),(1448,0x75037c1960c5),(1449,0x7803b41d409d),(1450,0x13a03f80f006e01a),(1451,13624737989),(1456,0xde06c035c1920b5),(1457,0x17e03f81ac0ce05e),(1458,0x7f03c01d406f),(1462,0x13605b02d00fe016),(1464,0x17c03e81c40d6035),(1465,0x1a103601700aa044),(1466,0x4e826806f02f81680aa03e01e00e006a01c),(1468,0x7883b41d609c),(1470,0x1a501e00e006a024),(1473,0x30a13602700e006e016),(1480,0x6e83501900c5),(1481,0xfc06b03500f8053),(1488,0xd282d8130057),(1491,25636626526),(1493,0x78839c1920c6),(1494,0x75832815c0a2),(1495,0x75837c19e0a2),(1496,0x7883ac19409c),(1499,0x14003e80f8070030),(1500,0x14003e80e006e030),(1504,0x7f03681ac05f),(1507,0x6740c405502600b004401c),(1508,69827109306424),(1511,0x15402d81540a404d),(1513,0x10007e83ac17809c),(1514,25703497810),(1515,0x7f03101780a4037),(1516,27918327902),(1517,0x10007c83a016e099),(1519,0x7103380f006e029),(1520,66527030820917),(1521,0x10007c832416e099),(1523,0x10007c839c1ae0c9),(1524,0x10007c839c1aa0c9),(1526,0xb604c02100b004401b),(1527,0x10007c835c16e099),(1528,0x10007c835416e099),(1532,0x14003880f806a029),(1533,0xfe04e02600fc05801c),(1534,0x13603f80e006e016),(1535,0x14003f81c406a029),(1537,21542985838),(1542,0xd081ac0b6043),(1543,0xea06d835418a095),(1544,0xde06b835416e099),(1547,0x2020fd07583781b60ca),(1548,0xc6816c0a6022),(1549,98966449619093),(1552,28253265961),(1555,0x8003c41d80eb06703201600aa),(1556,0x7c839c1ae0c9),(1557,0x7803980fe06f),(1558,0x7f033815c0a404f),(1559,0x164036011006a029),(1560,0x15602f015c0aa046),(1561,0x4a009203801800a404c019),(1562,0x13402a80e006a01d),(1565,0x7603ac15a0a3),(1567,0x10007c839c192099),(1569,0x1640360154092024),(1570,0xf205c02a80e006a013),(1571,0x16603f819c05e029),(1572,0x6f03701b601b),(1573,0x10007f83ac1ce0d7),(1575,1589431),(1577,11544125607),(1578,0x1fa0d706a82d4152099),(1579,0x74039c1920c3),(1580,0x7803a81cc06f),(1581,0x23005501c0074032008),(1582,0x7502d00c6034),(1583,0x11a02d0070036017),(1584,0x7d02e00e006a029),(1586,0x156037815c0a404f),(1587,0x19c0aa04901e00e006a029),(1588,98966247514167),(1590,0xd081880b6057),(1591,0x4a80de06301700b0056022),(1592,66524480446505),(1596,0xdc06c03541960c8),(1597,0x15602f015c02a013),(1598,0x10007c8354170099),(1600,0x1fc0fa05b02b815407c035),(1602,0x28007d01c00c003a019),(1603,25502392365),(1608,0x1b00b804f026412c088),(1611,0x5f41b00d703f80f8070037),(1612,62126568153129),(1613,0xd081ac0ce052),(1615,0x17e03f81c40d603e),(1616,0x16403881ac0aa049),(1619,0xe906f035c192096),(1621,0x7f03e815406a019),(1622,0x6b032c1900c7),(1624,0x28007101f00f007002f),(1627,68727060471849),(1628,0x17d03881b80d8050),(1633,0x1f20e705b82a4148088),(1636,0x5b026c130097),(1637,0x7f835c19e0be),(1640,0x7f03881ac088029),(1642,0xf207103701b00a0038),(1645,20871659602),(1646,0x13404c0154078035),(1648,0x6202900e006e016),(1649,0x7e833017a0b5),(1653,0x6e036c19e09a),(1654,0xaa0450160088038012),(1656,0xf906c03241700a9),(1658,0x1b00b804e0264128088),(1659,0x7c03c01c00d4060024),(1660,0xff07c83c4192099),(1663,0x2c81540360154092014),(1665,0x10007c835c152099),(1666,26106159122),(1668,0x9a00e006a02d),(1669,25502392428),(1670,0x5c026c07103600e006e02f),(1672,0x55028005702a80f807001d),(1673,0x15402b81540a204d),(1674,0x15402e016c0aa014),(1675,17113538623),(1676,25637666910),(1678,0x1b101c00dc04c016),(1680,0x6702f015c0a4049),(1681,0xfd06d8354188094),(1685,69826371141714),(1686,0x5f80fe05a02b00f805c01e),(1687,0xf907383601700a9),(1688,0xe8073833817e09e),(1689,0x13602b80dc06a01f),(1691,20871700562),(1692,0x2cc06e03381880be04f),(1693,0x78839c1520a6),(1694,0x3601ae09c04c8258128088),(1698,0x17c03e816c0aa03c),(1699,0x2ac05e02b815406e019),(1700,0x14001e00e005e027),(1701,0x26803c01c00d404e023),(1702,0xfa06c01f00f0070030),(1703,0xbf01fc04201f),(1705,0x17e03f816c0ae03e),(1707,0x1f40da05d02d015005801c),(1708,0x15603f816c0ae016),(1709,0xb20124086024),(1710,0x17e03f81ac0ce03e),(1712,0x17e03f816c07c01f),(1714,0xdb06c035c13e096),(1715,0x13605b02d007c026),(1718,0x5901fc0c803f01c40d6055),(1721,8120975442),(1722,0x74039c1be0cf),(1723,8121049170),(1724,0x17e03f81b80b6057),(1725,0x76832018a0c2),(1726,0xe204e02600c403c01c),(1728,0xbf02d80fe05e),(1731,0xbd05a026012a092),(1732,0x13601f00dc06a026),(1733,0x7903881ac088038),(1734,0x26806d03180f0070035),(1736,0x31017e03f80f8062021),(1738,0x16403e818809a049),(1739,0x74039c15e0a9),(1741,0x10007e83ac1b80b5),(1742,0xd086240a4012),(1743,0xf906e035c1aa0c4),(1745,0xf9073836016a0a9),(1746,0x1b101f00f0070030),(1748,0xe8073833814609e),(1749,0x10007c83c416e0a9),(1752,15571148871),(1753,0x1880ae05201f00e006e019),(1754,0x33a06702f015c0a4049),(1755,0x7d03881880b8044),(1757,0xb201f40d6024),(1760,0xbf01fc0e006a03300f805c01e),(1762,0xeb06f03701b60c3),(1764,0xbf01fc0e206b),(1765,0xf9073832416a099),(1766,68726724927529),(1769,0xf9074036016e099),(1771,0x5f82ac07f02f015c0a401f),(1773,0x10007e83c41d60dc),(1775,0xdc06a831016a093),(1777,25233924137),(1778,0x1f409c04c01e80b803c01c),(1779,0x1f20f10738354170099),(1780,0x7c839c1920c6),(1784,0x17e0b301fc0ce02f),(1785,0x10007e83ac1b60b5),(1787,0xeb063830c15c0a2),(1788,0xfa07102e015c0aa049),(1789,0x7d03600e006a014),(1790,0x13603f80dc06a026),(1791,0x14003e81c406e029),(1796,0x8003fc16e0af),(1803,0x6d03500fa05d),(1805,0xb201b00ce044),(1808,0xfd075837017809c),(1813,0x7d03601880b8052),(1814,0x9b00dc06a016),(1818,0x17e0b301fc0ce04e02600b003c01c),(1819,27985420396),(1820,69827377741916),(1821,69827377856606),(1823,0x74039c16e0af),(1824,69827377873004),(1826,97318457401512),(1827,14027415752),(1830,0x1480388134092046),(1831,27985420401),(1832,0x7f833817e0b7),(1844,0x3781b00d705b0278130095),(1847,0x7e83ac15409c),(1851,0x7302d8150027),(1857,0xd706a8310132094),(1858,0x6e836c1aa0ac),(1859,0xfd07883ac1940aa),(1866,0x7f837816e0af),(1868,0xff07c83c41aa0c9),(1869,0x10007e83c41aa0b5),(1871,0xf906a832416e0a9),(1872,0xf906f035c1aa0c6),(1874,0x4001f20f007302d4150099),(1876,13020602514),(1877,1589429),(1880,0xff06b831815c096),(1882,0xe706b83241520a6),(1883,0x3c01d00b805702a414c088),(1884,0xdd06a026012a092),(1888,0x2000f1074034015c0a8),(1891,0x2000f1076034017e0af),(1892,0x73835c1860a6),(1893,0x73835c16e0af),(1894,0xe706b831c144092),(1897,0xe7064830c16e0a9),(1905,0x16503881b80d6029),(1906,0xff07e83c41aa0b5),(1907,0xd706a831016a099),(1908,0x1780b805a82b4152094),(1910,0xdc06b835416a099),(1911,0x3701aa0c403c80f0070035),(1912,0xea06e036c18a09a),(1924,0x1e00e606401c00ae047),(1930,0x7e03a80f8063),(1931,0xb203a80d8044),(1933,0xf2055029011006a019),(1935,0xf006b03500e0053),(1938,15503769763),(1939,0xe7067031817e09e),(1948,0x7603ac17e0af),(1950,0x17e07803980fe03e),(1952,0x2fe07f035819c06e029),(1953,0xbc02d8130079),(1954,0x7e03c01d406d),(1956,0x61028812e095),(1960,0x13407e02d015007c),(1961,0x13a05b00f005401a),(1964,0xdc06d83601aa0ca),(1965,0x2cc071035819c06e029),(1966,17047150760),(1979,0xd6067032018e0c5),(1981,0x2cc0f0075039816c0a8),(1983,0xd706102dc144097),(1985,0xd506102d4144095),(2000,0x73831816e0a9),(2004,0xc205c82d8150098),(2010,0xde06d832018a0c2),(2011,0xfd07582f415a09c),(2012,0x6e036c19409c),(2013,14966546581),(2021,14966554779),(2025,0xfd07582f416809c),(2028,13020446869),(2036,0x6e036c194095),(2039,0xeb06702b415609e),(2042,13892804757),(2049,0xdb061028813e09b),(2051,0x6a830816a095),(2060,0x7301fc0de06b),(2067,0x7f83e41e20be),(2068,0x13407302d0150066),(2072,15704498285),(2080,0xd405a02a00a8025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441063 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4644a84611145 0xa0c0f243db8352 0x274c141c1b30cae 0x8c2be858917e2) (w 0xf2c1ed84b90d36 0x204422d88148797 0x20bc22d882a87b7 0x21c422d886c87bb)) (q (w 0x229422d888687bf 0xfa61e5888487c7 0xfa44aa89831581 0xf7431c82af02be) (w 0x8c2c483df0b16 0x1a6c0918bef07b6 0x2221edc1a90796 0x6a41e583db04a2))) (q (q (w 0x162c34d80e487b7 0xf2c09186730afa 0xf6c01185890352 0x1e7a072c3e908b6) (w 0x2241f6c29d075e 0x21740bd80e51542 0xf8c1ed83e908b6 0x19cc08f83dd07be)) (q (w 0x162c34d83cb0246 0x6a401185890afa 0x211c0bd83ec8113 0x20bc42e88a51152) (w 0xebc3cf833a81cb 0xd9c418882502f6 0x217c42480230b16 0x26dc419411f8786)))) (q (q (q (w 0xc4c2908d211096 0x8c2be80890b16 0x1e745e08db48247 0x211c1b3815f12e6) (w 0xcee449882f114a 0x162c19d81231169 0x2240d480230afa 0x2244da88488247)) (q (w 0xcee011858b1062 0x212c41985db1031 0x8c2be858b0676 0x47c0918bef0112) (w 0x366c456411f8d36 0xe1c557828709e6 0x22d445588950a8a 0x2a8404481a91782))) (q (q (w 0x8c2be869b023e 0x366c279835e8247 0x16242c587fd01f6 0x1a6c011857d0112) (w 0x47c0d4846d0246 0x6a4451811f04a2 0x3ee011858910e6 0x47e011858910e5)) (q (w 0xd2a091c30f06ed 0x224011857d0406 0x80e08f80fb08da 0x1f42055c0ab0501) (w 0xa1e42588330552 0x1a2c19dc51d1a41 0xe32143c2870697 0x376c2ec85ad082e))))) (q (q (q (q (w 0x8c2be869b165e 0xa1c189435f8352 0x19dc591838c850f 0x80c1af8286871b) (w 0x8c2be858b0d36 0x3ec339846d0112 0x2c3e640fb823e 0xa1e04489b48407)) (q (w 0xa1c40587b11089 0x16242be808f0a8a 0x336c13e42878046 0x21044078085052e) (w 0x2240bd828710de 0x15f42c4808f0a8a 0x16ac40442878046 0x162c1438829105a))) (q (q (w 0x162404785450112 0x209a143c0230afa 0x8c2c58287051a 0xabc10142878112) (w 0x2044421904112f6 0x1514143886d1056 0x22401185890b16 0x2ac45f420381f6)) (q (w 0x221c04782810772 0x8c2c4857d0406 0xf12047c0fb0352 0x1ec41bb88810ce6) (w 0x20444bd85450546 0x162c436882b10b2 0x3ec04480230b12 0x80e34d8e9a8157)))) (q (q (q (w 0x23c34d8e9b0155 0x2ac74d88868157 0x8c2be869b011e 0x2ae1e7808f81f6) (w 0x392143c0fb1109 0xf3458c83b50a42 0x15f404481a90d36 0x2ac4fc82810a3a)) (q (w 0x162c2c48015011e 0x27e416982870046 0x15f404782870156 0x8c2c4858b002a) (w 0x80c0ab408f8112 0x24f2055c0230b16 0x80c18980ab0676 0x162c2be8089023e))) (q (q (w 0x8dc0c340ab8046 0x69c0d5854b0d56 0xb94389863b009a 0x57c157872d0e62) (w 0x2064814884b0016 0x162c18980ab1066 0x9d404480230afa 0x80c34d808f17e2)) (q (w 0x26d4423404d823e 0x80c026882f114a 0x6a4011857d0b16 0x13607d88850112) (w 0x162c0ee84b90505 0x22401185890afa 0x23c0268bef01f6 0x12e444240238d36)))))) (q (q (q (q (q (w 0x1a6c026802313a6 0x65a011c08f01f6 0x5041378baf088a 0x136346868b0262) (w 0x1eba044c25f0661 0x217c6348561133e 0x2ae1a7821e811f 0x396634880d107d)) (q (w 0x316c27c89210dd9 0x385c1858a4881f7 0x61e34a8c4a823f 0x5b20cbc5f914cd) (w 0xd547f441a7859a 0x6a60048d230ae6 0x1d603a8d87020d 0x2d5c23a84cf09d1))) (q (q (w 0x130c2858ef10046 0x36a083cc0f06b6 0x1d459180db99d6 0x9ac2858fe91836) (w 0x181c2638d230046 0x6a41d341ab820e 0x7246ef825304a2 0x17ac104864f040a)) (q (w 0x19ec6918fe90832 0x24fc325850b0356 0x181c26184c70026 0x1d20d4c023020e) (w 0x8c0d48c1b01b6 0x19ec20c8607098e 0x41c6918fe90356 0x277c0a840758a16)))) (q (q (q (w 0x41e001815681b7 0x82c33c864d00ee 0x36c2c285eb16a6 0x8c03a80b30832) (w 0x5d41f78ea880ef 0x1d40598585020e 0x3aac591415180ee 0x36c1f780770cf6)) (q (w 0x1de03a80b302a2 0x2cb433d41519f72 0x8c03b815116a6 0x45e20c811680ef) (w 0x16142bc8171011d 0x1d4059800302ae 0x55c2c285790322 0x2cc08b83fd0882))) (q (q (w 0xc03a8077000a 0x23c02484ee811f 0x1fec414404980ee 0x2914542408f90ee) (w 0x22b20a8c8af116a 0x95402441a9993e 0xf540ab404980ee 0x1d405980031b96)) (q (w 0x784595896e80ef 0x6a20d5c8c7119a 0x2914457854717aa 0x6ac0eec8ad0393) (w 0x1d402480770006 0x116403241e18046 0x221422c889900cb 0x3c7c0d488010f42))))) (q (q (q (q (w 0xc52281ab03c2 0x12403b802300ea 0x35b4650808e83c3 0x327c45a408f948a) (w 0x80e522879d12fa 0x22bc101808f1109 0x2cc0578077115a 0x1d402481e10046)) (q (w 0x54202408f8006 0x2bc04a81e184a2 0x80e16280b30982 0x524275836f013d) (w 0x192c067407980f2 0xb144b688ef00f2 0x2402480770406 0x1d4059825704b2))) (q (q (w 0x36a03cc08f0046 0x35d4153409f822e 0x96403c809f09d2 0x1d405982570006) (w 0x1e60478251011e 0x5404fc58513b9 0x2cc03b808f00f2 0x722024c04900ea)) (q (w 0x20043d0888500ca 0x22b44578a45193e 0x55c05781ab0006 0x8c03a80b30006) (w 0x80c05b406580ee 0x1dc279807500ca 0x11640ee40658092 0x6ac03cc885112a)))) (q (q (q (w 0xc011807704a2 0xd5a047c07500ca 0x130476684ad09ca 0x9547558b91011e) (w 0x1d4059825300ee 0x6a2032c04900ca 0x1d445783150d72 0x1de08480650046)) (q (w 0xc0a8408f84a2 0x3ae2047c023011e 0x5a4164827304aa 0x19403b8303011e) (w 0x12603a8049123a 0x1614032c69f1525 0xc059823300eb 0xa42b840778092))) (q (q (w 0x151c569408f800a 0x22cc0fe87f3115a 0x8040b740b78092 0x95c0098cc3146a) (w 0x36e2c282c30a0e 0x42605981ad00a1 0x7f43f987371acd 0x71408bc1711166)) (q (w 0x29142c280490212 0x2cc03b80b701b6 0x12408b41098006 0x1dc05b80db148a) (w 0x7f208bc0030166 0xa4c0aa88b30a36 0x161402481c70386 0x4c08b80770166))))))) (q (q (q (q (q (q (w 0x1fe435f83388293 0x42414988b303fa 0x1240098149046a 0x1dc05b80db148a) (w 0x45c75a80030166 0x22d203bc0b3016e 0x12434f82d500f2 0x24c6b240798006)) (q (w 0x2bd446f40b78982 0x512047c029011e 0x22b42a388b31572 0x2e4c5eb410989e6) (w 0x26ac0fe885f1e2a 0x23c28e8ba70ffe 0x12403c8233116a 0x1dc05b82cd0b0a))) (q (q (w 0x13aa03cc0030166 0x2bc0ea80c30212 0x35d405980770092 0x1e40598585005a) (w 0x2cc2c2835313ba 0x2cc03b82cd0f36 0x131c1668d2e80ef 0x3174168884480f3)) (q (w 0x26cc6fd87ed10aa 0x13a424784f30096 0xe7459d85b71af6 0xc0168d75133a) (w 0xe8c7bb82c08097 0x15cc0d8804b0052 0x22cc34f82930aea 0x1246d180790006)))) (q (q (q (w 0x16143298d2f0586 0xc01f404b80ee 0xb0c6d180790b0a 0xd4c025403f9a5e) (w 0x123a01fc077007e 0x1fca021c0090086 0x16dc6858a45077a 0x1a7c02183b70c66)) (q (w 0xc32980491166 0x5c40c581b1072a 0x161401f85750ae6 0x1dc69782c30526) (w 0x21540ef88f4807f 0x9f43cf81b48087 0xc6c2e0812a8097 0x26ac17d80430cc6))) (q (q (w 0xc02587350e6e 0x22cc072885f0092 0x5c40c888490092 0x14401f807700f2) (w 0xfc1198064807f 0xfe02480030b0a 0x4062021c4b90461 0x1bf445a404b807e)) (q (w 0x130c05640519156 0x23e0988d3080cb 0x2de26080f911b9 0x3a607482fb16f9) (w 0x2f4a07cc6950ca5 0x3622084c6790a2a 0xa74630410d821a 0x1fa46bd85ac822f))))) (q (q (q (q (w 0x131c32c412b96ae 0x5410989f8828b 0x25416281e08293 0x5562308d7682a3) (w 0x26e20b7c78b0565 0x365c51041ab88b2 0x227c54d8896835b 0x11c05041b190b6)) (q (w 0x9c0a08e94808f 0x101c50440a18056 0x3620dac45b09ea 0x1406b40d9800a) (w 0x260178008800b 0x18a017ced3189d 0xaac13240638466 0x7162b38a8081af))) (q (q (w 0x3ea0e3c00705d9 0x166c08040fb80ae 0x43614a810c8203 0x5320e4cc3516e9) (w 0xc84121414d856a 0x75635686a90daa 0x16a42fb85f50aa5 0x5641b041dd8b4e)) (q (w 0x77e355855f0aba 0x2b6a0c2c70d0309 0x2a2c71a41e1863e 0x160c1cd83a88403) (w 0x80e25e89c10022 0x8162e7815d1885 0x82621c82170da1 0x14d404b80e500a9)))) (q (q (q (w 0x8c202ac4b90046 0x6246cd40978586 0x13040a840e58212 0x35d423a814082a3) (w 0x6266278dc507f2 0x30456b80910275 0x131c0388015017a 0x24615f87bd00f2)) (q (w 0x2f618c81350685 0x36a026cc4b0099 0x16408f40db84a2 0x4ee17d8d4480b3) (w 0x32105c5270651 0x104420481df185e 0x183469c400d8032 0x10841ba401993da))) (q (q (w 0x87e15288e28427 0x1c426380c119e9 0x8ce2958dd68183 0xe8404d8da91efd) (w 0x18c03b81568137 0x7fa03bc0030166 0xafc10341ff89ee 0x90e34c8156846f)) (q (w 0x2d2212acb1f02ad 0xafc0d942599d96 0x144212fc4b9058a 0x20c2504265863e) (w 0x55a041c4610a46 0x1a642c580150182 0xb145f886590966 0x48a139c85f098e)))))) (q (q (q (q (q (w 0x334793412382f6 0x9f62308db282f7 0x23d2133c5fd04cd 0x123a140c31b192e) (w 0xa0e38a879906ea 0xd5a143c9331251 0x8641fc839f12da 0x12f44b8428d9d56)) (q (w 0xa960018b64852f 0xa9e45785831289 0x3020d9c2510365 0x4d403040c18596) (w 0x1acc36386e511d2 0x36ec642806182ba 0x1fe43d086ef0d7e 0x292c1b283670fe6))) (q (q (w 0xad411f85471b6e 0x1846dd42ab8016 0xad43f987a10dde 0x13f427d89f70016) (w 0x228c12e82ab09ee 0x36da030c5851062 0x205c06081a311e2 0x22cc439854700c2)) (q (w 0x161400a85f50bee 0x2122030cc59054e 0xaae41882a7996e 0x161445780611166) (w 0x18615288ad18b2 0x213a152c3e11091 0xa962a382a5147a 0x1e5c230872b0f1d)))) (q (q (q (w 0x247c453889b15ca 0x22b441882a50b72 0x12412880cf09e6 0x29045a4830d0a3a) (w 0x18458c86951c12 0x3c242308164854b 0x251446088a71136 0x38245a4851d0092)) (q (w 0x11fc2c28b190d2a 0x2d940308695054a 0x2c640a0826f02cb 0x2d9403086950792) (w 0x2ae2c280aa854b 0x5ea157c45b1109 0x5941e480ab041a 0x2d9452082a50d2a))) (q (q (w 0x2ab2030cc5900c2 0x2dc445640ab9392 0x5ee15588ae82cb 0x83645982cb059a) (w 0x130410680f916c9 0x276c57b420d80c2 0x2c6452082a58792 0x1845b280f90d2a)) (q (w 0x84c24742b398b2 0x1845178c291672 0x22ca109c4b918b2 0x9dc39b874d1772) (w 0x20c442f823f061e 0xa241098f490316 0xacc457829300f6 0x184517857502e2))))) (q (q (q (q (w 0x63c7d4421398b2 0x253c29e8b490eae 0x28bc2b985750426 0x1845b2820d18b2) (w 0x31641018970831f 0x3d14514818f041a 0xacc001818f0346 0x68c514420d96ca)) (q (w 0x84c07588ae8427 0xc0c7820d1e8a 0x23ca075c2b316ca 0x84c075897101ee) (w 0xc0c78c591e8a 0x1962075cb650566 0x18407589a7052e 0x1a540d18f451452))) (q (q (w 0x269c32a8b650006 0x2c62075c06101d6 0xb140a240f7888a 0xa142228578831f) (w 0xcbc0988655005a 0x83658c8a410d2a 0x20c4109ccb7157d 0x83404f88af1166)) (q (w 0x8360308c5916ca 0x9de44288f1161d 0x29040988d750281 0xc1e842859632) (w 0x2c1a144c0eb16ca 0x21414bc4a11a2e 0x1e0c42f8817053e 0x13ec36242b38fe6)))) (q (q (q (w 0x29ac52582ff05fa 0x1b12041c0830da2 0xbf4042829f1706 0x36c47268a6b05fe) (w 0x1e143c487630e7a 0x205c2fb85f50106 0x21cc15988ad10be 0x2d94144806118b2)) (q (w 0xc451820d115e 0x316414288b316ca 0x20e5b280eb00c2 0x15cc0ee837d1361) (w 0x15542cf85a11a66 0x1b7439b87830f6e 0x16ec0b287f30fea 0x5140d1827683bb))) (q (q (w 0x217c0ee88490596 0xa141448083115a 0xc106806101d6 0x22cc4578c5916ca) (w 0x31640758b65050a 0x20e075889500c2 0x23e58c808f1481 0x3ac459828516c9)) (q (w 0x1fca0eec06118b2 0x77470b89b31742 0x9de1068b650006 0x129a142c783052d) (w 0x1a4c28e824f06fa 0x1cdc3c1892b061a 0x2b7c23080850fe6 0x22b442f88a3102e)))))))) (q (q (q (q (q (q (q (w 0x77404180610006 0x37943314061915e 0x1b743a687f3017a 0x151c03084fb09fa) (w 0x205c2fb85f508c2 0x8fc456885f1146 0x1ff45b28003115e 0x3d142618011041a)) (q (w 0x77432e808304ee 0x1846e582a680c3 0x774457808318b2 0x3c0b240619062) (w 0x3e4518461115a 0x385c56f82850fe5 0x2140078849035e 0x1184456885f053e))) (q (q (w 0xc1ea88171146 0x31644578b65005e 0x225403081dd0106 0x4bc141400f81d6) (w 0x18625c8ea10962 0x3aaa041c0b103c9 0xd1c44240b198ae 0x21944c6889a817b)) (q (w 0xcc35540eb903a 0xfaa019cdb708fa 0x1d9c019840306c6 0xa3c2ff811311d2) (w 0x1fcc3bb86810d0a 0x172c33087ed12fa 0x290c3d4403389c6 0xc743d641138ba6)))) (q (q (q (w 0x2c20b2cc470c1e 0x268c4ff41dd8b06 0x73c112420d95de 0x8e46a483110bee) (w 0x73e3f386bf1386 0x188a112c54b0d81 0x26b2127c63f12f2 0x4c124427785d6)) (q (w 0x33c2124c58b0a0a 0x13f44d642838986 0x72c2d79030850b 0x16dc3a0831515c6) (w 0x2922144c9ab11ea 0xa2445a41a38346 0x68a14bc0030513 0x68e14b89ab0cba))) (q (q (w 0x262c2218d9f078d 0x4c457181cb0b62 0x3a644a3868d061a 0x1994279888b0d32) (w 0x1d040d185b705e2 0xa244d588f52062 0x29546c6824c8263 0x1b2439482f1055a)) (q (w 0xc0420888b109fa 0x26ac17888f50cca 0x93600188a30262 0x18c03a42898512) (w 0x7161ac81c4852f 0x198417f85d30d99 0x13ec36642a78cca 0x123a153c2a709fa))))) (q (q (q (q (w 0x89c12542b386da 0x89e2d7863101a2 0x304456881250d5d 0x5406042c1898e) (w 0xb4e6fb8c4e85a3 0x314a16ac5f119a9 0xbcc06285af0042 0x15d42b98003175a)) (q (w 0x15cc07b808e85db 0x62c1a982ec811f 0x1f4a07bc5850aea 0xbb62b9893701aa) (w 0x2ab2178c0c50fa5 0xbce45788311cee 0x15fc31b822b0d19 0xc2e7048b488603))) (q (q (w 0x3aac26280710565 0x1c8c54c80328567 0xe2c33087ed12fa 0xce27b845b0b96) (w 0xb6c17080e118bd 0xb840f48c6e81c3 0xdc38f875116aa 0x10e404680250072)) (q (w 0xc945fe832b065a 0xe63a088f91406 0x114a046c5870359 0x13842ea86fb0fee) (w 0xe2408983eb0716 0x44e2a2852109ee 0x2804618806b0f01 0x82c35a87690226)))) (q (q (q (w 0x13dc3428b63051e 0xd6a035cc2d0a42 0x44e285817504c2 0x6b604282a304fd) (w 0x16bc00782d91185 0x4be0978a3683d3 0x1a2a130c18b0ae9 0x2145b6427f8282)) (q (w 0xa3e40b889510be 0x2aa16ccbed05b9 0x1ebc40b88310016 0x2ae3fe88af10e6) (w 0x842163c2c71dd1 0xf2413f43138056 0xa1c7ad427f8d2a 0x75c21f8ec0850f))) (q (q (w 0x39a20ebc699128e 0x28c0f24321888a 0x14742768bc08147 0x82610486c483cb) (w 0x502151c2a31251 0x1462015c02b004e 0x50625c8d9f0fe2 0x2ce2194c2cd0289)) (q (w 0x367a051cd9f0146 0x17fc474432d8256 0x172c11f8d4c865f 0x19dc5a981268663) (w 0x2f8c2ca8bda824f 0x15fc1808ec08673 0xcee6c588ae8603 0x22aa1adcc3b166d)))))) (q (q (q (q (q (w 0x27aa1afc87314fa 0x1dc21b0c385059a 0x20c40ab8331053a 0xc542be8585115e) (w 0x2a5c5e088b5002e 0x67200bc51d05d6 0x1a2c5e043659972 0x4ac0dd436d8a3a)) (q (w 0x7a20ddcbe905da 0x5ae431816b18a6 0x2f0428e8c4905b9 0xbac31e816b0cfa) (w 0x342c3f6873f062a 0x30ac00b85750376 0x2f04445865d1c82 0x1a2c45a416b8cfa))) (q (q (w 0x5ae456851d02d6 0x151c13884df0201 0x1ac40c2410185d6 0x3c4458e40830b) (w 0x2a5c45a816b0b36 0x200439b828e82d7 0x6ec02586828377 0x5ac399859b1232)) (q (w 0xdb400188b5062a 0xdb40b5859b00ee 0x373203bc16b1b56 0x5c53a88492062) (w 0x6ee03b88310b36 0x41e03b825d020d 0x2744558f411ab9 0x22d418d81071092)))) (q (q (q (w 0x1dc418816b0006 0x2f0203bc1bb10be 0x14740b58077128e 0x41e2db8e3680ef) (w 0x314c3cf85af0e6a 0x3462ba80d102e2 0x8d439a81070c61 0x344455878712a2)) (q (w 0xbac45a8017053a 0x1dc456894710be 0xa3a083c16b0a3a 0x34439a80b31232) (w 0x1ccc42482950262 0x5c42f81071062 0x22b44a388b51782 0x1de0b5851d00ee))) (q (q (w 0x251c53a8dab02ad 0x5ac00b80770a3a 0x180c2398d5c802f 0x1de00188b50a3a) (w 0x22b403b803f1155 0x313c1fc8bac807f 0x4c231803f04ae 0x22d418a83291d3e)) (q (w 0x1974001869f0b16 0x2ca01fc2c3002e 0x197434f803f05ae 0x3d7201fc003002e) (w 0x50a01fc03f0006 0x26ac3a083150a3a 0x27445589510e6a 0x197434f883102ae))))) (q (q (q (q (w 0x217c00188b5002e 0x12c7204077807e 0xc45a88ad2062 0x3ed480182bc8097) (w 0x12c1298dc512b2 0xb240d782491d0a 0xc34f80b30a3a 0x12e03b80170cba)) (q (w 0x21240988735051d 0x22d405983290096 0x1a7c03b858b007e 0x12e00b865d0006) (w 0x37f4068c1710ae9 0x27442481310e6a 0x217c03b858b0096 0xc34f88b5007e))) (q (q (w 0x244201fc0170cba 0x3d14080404b80a6 0x1a6400788a30cba 0x27c42f80f7115a) (w 0x1de00b803f1782 0x172c2a28a4f0cc5 0x1184457810185d6 0x5c5e08699112a)) (q (w 0x1dc455803f1146 0x1ed426c866080ef 0x2a8c2a387c51356 0x228c00788ad0b76) (w 0x1a6445780771062 0x41e00b803f1782 0x131c2ca83d30925 0x24403881450182)))) (q (q (q (w 0xa7415a885f102e 0xc3417583310526 0x14742798e170d26 0x1a644578cb71092) (w 0x20c401f80171782 0x30440b409180ee 0xcc41d582b5002a 0x1e8423682eb0ea6)) (q (w 0x8fc30f8cb71092 0x1f24349830d162a 0x172c04886610fea 0x20c400b8699115e) (w 0xfc5e0851d00ee 0xbf40ae81f68287 0x1db436886c7043a 0x22146fc844f0ed6))) (q (q (w 0x8fc30f8aa30286 0x19843fa87c9162a 0x172c03b88310122 0x5c5e08699115e) (w 0x50e01f88a30a46 0x386c45582f11bd1 0x1004226840710e6 0x2c5408387a10cba)) (q (w 0x24433087f50f92 0x2f0434c88af0b96 0x1dc4188017007e 0xd0406e82dc820f) (w 0x1cfc083814305fe 0x8fc3fc86bf0fda 0x2443308693061a 0x5c34c88af0b96))))))) (q (q (q (q (q (q (w 0x2f0428e80771062 0x21ca048c895007e 0x27bc45740dd9866 0xfc00b8bc10d32) (w 0x372083c0910fe6 0x205c18681ad1392 0x1ff434986d102ee 0x944362885f0292)) (q (w 0x212433183ab05fa 0x147c65b85cb0082 0x225427d84fd0a46 0x1f1c3f981071c2e) (w 0x20c4457823f0122 0x2f04451869900ee 0x5e28e8017007e 0x8420b83d90b59))) (q (q (w 0x4ac00181411b3e 0x1060958140807f 0x10403bc4170b59 0x3d142db8003065a) (w 0x409c15289468083 0x24634c857d13aa 0xae4a3802b03ad 0xdc406ec22d0235)) (q (w 0x15d42b98399072a 0x13246e941078006 0x4ae3af847a8237 0x4aa0a0c52115cd) (w 0x15243558391009e 0x1b540dc875b125e 0x4ae22d88e90da2 0x50e300817714c9)))) (q (q (q (w 0x2f5c106855912c5 0x51629285ff0896 0x4d4040811d100d 0x51409585270416) (w 0xa7c07d81410286 0x138a07dc45b0016 0x1ddc27c847901be 0x37e3ff87451002)) (q (w 0x4761b484f51539 0x243a095c69f17cd 0xf9c1f281d1039a 0x2f605e885e8283) (w 0x51627b845b1621 0x2bfc41880f71155 0x21cc2368971196e 0x69c66e415d8c2a))) (q (q (w 0x1cac0ae869f03da 0x23dc41887f30f42 0x197442482fb196e 0x5c71d415d8c2a) (w 0x228c456828d02d7 0x20c40a285cb19a2 0x22d40318297115e 0x5de23688f10cba)) (q (w 0x2444ea82cb0999 0x514457869903ea 0x11b40bb80031146 0x225400b8aae828b) (w 0x228c70b834882ef 0x11b40a280b31156 0x31940458d58828b 0xc7c18d831d0f02))))) (q (q (q (q (w 0x32040ff8ad500a6 0x11b44518e17023e 0x68c5ec408b85f6 0x21242368017023f) (w 0x156414041ad828a 0xc6c14a847101d2 0x542074c1451092 0x1304074885f012e)) (q (w 0x11b432e88b5035a 0xe140d1873481d3 0x244260891502a2 0x15f401541518d32) (w 0x21cc63388ab0057 0x69c42488310552 0xbec43981771156 0x5440018e170d32))) (q (q (w 0x21240ae88af01d2 0x228a074c46d028a 0x546236800300b2 0x22d20aec8f108f5) (w 0x3a440b81511956 0x2122074c1451092 0xc45a8063023e 0x22a08fc46d002e)) (q (w 0x19f4031884900b2 0x11b455c8017112a 0x2f2045c11f1146 0xefc180802f15c2) (w 0x1a644ea8c3f1756 0x5c074808b116a 0x11b408f8e171572 0x20c40d088488117)))) (q (q (q (w 0xf5442f86810596 0x5c2c4811b0966 0x21240428770817b 0x228c44a8059048e) (w 0x3a405e881708da 0x166045846d0166 0x1e0c3a885691861 0x5c03588010ffe)) (q (w 0x11b405988a31572 0x22c4558059112a 0x1e2473b8d1c80b3 0xd1c0428d4715c2) (w 0x22542368ab910be 0x444424406b902e 0x205c149806b057e 0x3a42c48cf90caa))) (q (q (w 0x385c4518017112a 0x1a64236808b0166 0x39da02cc059116a 0x43449a83d51852) (w 0x217c18d825d02b6 0x16425e8b1f116a 0xa8a035c0e90b12 0x22d442f831b1a6e)) (q (w 0x20c445584ab102e 0x228c22d8ac30592 0x1ac42480630166 0x162402c84bd163e) (w 0x35a031c46d01d2 0x4ec3f9872b02be 0x212416288171146 0x25c4188ac3057e)))))) (q (q (q (q (q (w 0x162458f865d00c6 0x18e0748059097a 0x1640318c290165 0x5aa02cc0e908da) (w 0xc45a88af0b96 0x1974001812b00b2 0x3a2031c05901d2 0x3dc083406b93b2)) (q (w 0x22b42a38e2a8117 0x22bc2e580e90116 0x385c451845b00b2 0xaaa045c46d00c6) (w 0x3a404589e1005e 0x22d2045c059115e 0x1ac00b808b0066 0x18c4518059115e))) (q (q (w 0x5c35b8d468067 0x28ac2648771102e 0x385c0748033097a 0x22bc2e5846d00c6) (w 0x239c424406b80b2 0x28ac264881700d6 0x11b40318e170066 0x16445785cb01d2)) (q (w 0x15142e58e2a8067 0x385c22d8059115e 0x16605988ab1146 0x162019c46d0066) (w 0x11b407480330b06 0x16605b80da8067 0x39441d081290969 0xe6c34c83a880c7)))) (q (q (q (w 0x1ae2c18be7097a 0x1a641378345078d 0x16bc72286348117 0xc6018827a812f) (w 0x2f6205bc99d01a9 0xe205ec8b50262 0x25f43ee879f02e6 0x212a01cc7db120e)) (q (w 0x9cc1658833022e 0xcc4438c7d1232 0xc64085833e81ab 0x1f9c35f87db120e) (w 0x60418b827881af 0x3a61cd896a81b7 0x9e2083c58b0651 0x64100410b8f82))) (q (q (w 0xd646c5410d8a8a 0xb6c0b8814a8223 0xc3c17587bf1772 0x1f6c48387dd0e82) (w 0x1b1208bc7e70d7e 0xbdc23d840d186a 0xe742bd411b9522 0x20401a411f9ca2)) (q (w 0x34c33d40358542 0x18e42ad8a148103 0x4a61568d0881a7 0x4ae4008abb06bd) (w 0x8a2098c0331109 0xd44030413b8972 0x12e409d848f06ea 0x26ac818866880c3))))) (q (q (q (q (w 0x13cc4a882eb0e6a 0x4ee13a80a50146 0x51642482890e69 0x205c0a4814b870a) (w 0x67c13a88950276 0x22b40ec82868277 0x1a540f5415184ea 0x9fa0adc19f0046)) (q (w 0x22cc0ad8a41019a 0x2de209dc2750276 0x8ac4c58c270fe2 0x1a3425c8b49045e) (w 0x251c34c808b13b6 0x165407c803e8117 0x4220adc4b90116 0x2f7c0d882e30d2a))) (q (q (w 0x4ec045815b1136 0x20c209dc19f04ea 0x5ae25c8b1f0b16 0x1a416e838117d9) (w 0x1f2439f8ab7159a 0x1fcc3fa87ed1576 0xc3c1b2819d089a 0x367a034c5bb05d6)) (q (w 0x22bc03484f3038a 0x228c45982eb115a 0x1a60b5800f0006 0x12346cf80830145) (w 0x165407c40838972 0x5ac25c8069003a 0x1a609d889510e6 0x22c0ad801d007d)))) (q (q (q (w 0xfe13a8069112a 0x28c279802314c1 0xc944cd89ab04ea 0x5240ab40698972) (w 0x22d413a80690117 0x1a404587fc80d3 0x2614418406984ea 0x22e12f83591156)) (q (w 0x22d401f869901a9 0xb3c04181b709e6 0x1254149808b10be 0x22cc14487ff0e6a) (w 0x90c4d240838046 0x1a2041c8490106 0x125415f885f007e 0x1a442f408b8106))) (q (q (w 0x94404589a50d32 0xcc44288ab0106 0x2122034c0231166 0x225445588310782) (w 0x22ca041c0031146 0xc45184610202 0x159c19c408b912a 0x2122051c6950046)) (q (w 0x20c475280d58f2e 0x3e634a80230ace 0x23c470d8a9f1539 0x3e448c83d5110a) (w 0x22544e689890e52 0x2a5c03640f98d2a 0xe12036c91907aa 0x1cd43c0806d0146))))))))) (q (q (q (q (q (q (q (q (w 0x205c2b3869501f2 0x2fc4503814a80db 0x28e0198885098e 0x162407cc9f7115d) (w 0xb2c0608659002a 0x131c4d582891092 0x30640b8033110a 0x22ba080c58902f5)) (q (w 0x5c05e86990116 0x212408080150582 0x1cd41c2818f04a2 0x22142b380a30182) (w 0x22e40b88b30066 0x225460880950331 0x2ad413881d9086e 0x21240b0815917da))) (q (q (w 0xc4518919059a 0x36544de87ed0e7e 0x1e8470d835d0a8a 0x1e445589f70fe6) (w 0x22141ea88730b96 0x386c1ac88d90066 0x27dc2e587f30f42 0x1e411888af1156)) (q (w 0x221426382cd020e 0x25640b88b30066 0x952051cdcb05a1 0x131c6ff88af0afa) (w 0x2f64188033110a 0xb146f387d9115d 0x212415480bd10be 0x22c3a588ab0146)))) (q (q (q (w 0x221404a88310182 0x22e40b88b30066 0x2565f8869502ad 0x8c4578c991091) (w 0x28e0ec88310116 0x25640b808b012a 0x2f65ff85f91805 0x205c04a82b305a1)) (q (w 0x3a9434a85c4812b 0x8c45788ab102e 0x13e45e340c18116 0x169454e81cd03a2) (w 0x338c3d986bd0802 0x1e743d285b90a8e 0x22b444a88f1024e 0x134550800f12e2))) (q (q (w 0x22bc00188a30d2a 0x3046e58095110a 0x4060458023102e 0x11ec3648c7b0dc5) (w 0x1ddc3c18205023a 0x148440080df0f42 0x11342a840df9aa6 0x1f24102801b020f)) (q (w 0x6e40088030f42 0x6c5d3851d15f9 0x2a7423d84f301da 0x6e451823f0cba) (w 0x152407081070079 0x1fc0e98ce30d22 0x1b2c474871f0dee 0x7841938205004a))))) (q (q (q (q (w 0x1cfc112892d0f92 0x1dcc3bc877d12fa 0x22b406f88a30036 0x221411f88f10ff6) (w 0x21cc574831504ba 0x20c445788951572 0x3046e582cb012a 0x22d40458023102e)) (q (w 0x82c09c401b8202 0x20040738343137e 0x49425740258e9a 0x2e403d80bf1922) (w 0xa3445180250e6e 0xa740a187fb115a 0x6c260825110be 0x5408088b5062a))) (q (q (w 0x205c16580c11b96 0x8c4578831047e 0x55c00dc0950116 0x22ac02681f2804b) (w 0x205c5f78be300da 0x1a54001838d0b6e 0x6c04a808b004a 0x34aa00dc01b0146)) (q (w 0x22d42a2845b1856 0x2cc44286951146 0x2bc00e8d031156 0x6c0458023102e) (w 0x30ac0958f3c804b 0x22ac03688b5062a 0x205c00d83d50046 0x17201ec0250116)))) (q (q (q (w 0x5c45eb8dfd1a0a 0xdf446d857710be 0x228c5e082b918f6 0x17645a83150b0a) (w 0x3aac2ba81711acd 0x3b402e8189038e 0x2a7423d835309e6 0x1ddc39b878312e2)) (q (w 0x22142c280230f42 0x1a5445a83151572 0x23c40128895034e 0x6c1ea803d00f2) (w 0x305a02ec08b102e 0x228c2b9851d016e 0x20046a98ba70352 0x1a5445a831500ba))) (q (q (w 0x225401e8585034e 0x22bc00d83d5004a 0x6e40b808b0046 0x9842b980b71759) (w 0x4fa012c3530b0a 0x400c09984eb01fa 0x14742ba83950316 0x354c5d388a30ae6)) (q (w 0x27ac02387371002 0x94017808d066a 0xc542c2801b014a 0x236a012c895116a) (w 0x1cdc4f582b906fa 0x1240d488a31002 0x29401188af004a 0x22d418a85850036)))))) (q (q (q (q (q (w 0x8dc03a4025912a 0x1cdc14489eb1092 0x5c5d388010ffe 0x29445a80251166) (w 0x262012c8950036 0x118400d80a5013e 0x9444a80031146 0x75201ec8b3002e)) (q (w 0x744065887306fe 0x221416d82dd161a 0xa6428f87410df2 0x1cd439d82e500ce) (w 0x27ac4248099010a 0x27c077885f03b2 0x1184456803d0d2a 0x9400188a301ee))) (q (q (w 0x9644a801b014a 0x22ac44a854504f9 0x6c42f829f03b2 0x9401ec0031146) (w 0x11c79e88b4808f 0x7644f587371002 0x9444a801b014a 0x3a7c1288560808f)) (q (w 0x6c052824510e6 0x11c45788ab112a 0xc5479e88010e56 0xd7a02ec025116a) (w 0x174451803b1d3e 0x2aec61580470c7a 0x22d418a8f3d1002 0x393c3c0403b804a)))) (q (q (q (w 0x221474f8873149a 0x17644a8033002e 0x1a5423f834b10e5 0x228c230805d1166) (w 0x22bc023803b0006 0xee44a80251156 0x140c3a080e305b9 0xae42e985d50ffe)) (q (w 0xc542988ba71c72 0x1a6443988b5070e 0x9445586550506 0x5c175858b112a) (w 0x8c4598033110a 0x5141b040478076 0x9444a82c30592 0x11c01d80231166))) (q (q (w 0x37ec0538e2c804b 0x6c45785cb14ae 0x1cd4161885f0526 0xb2442482890e96) (w 0x2c7c02a88b48077 0x221425c803b0b16 0xee16180250066 0xb0c42f83371169)) (q (w 0x1c9c01188af1092 0xec459801d0ac2 0x6c05282c9004a 0x22422d815c808f) (w 0x11c33e80031146 0x158449a872f0d7a 0xec459801d110a 0x9400d80a50592))))) (q (q (q (q (w 0x19d427980f28077 0x7444286950b6e 0x11e33e808910e6 0x3c2d281411299) (w 0x1e746cd87b3115a 0x24d4027805709e6 0x11c3a7898f1c36 0x21cc47888ab0a8a)) (q (w 0x224457888502da 0x294011801d0d2a 0x11e00188a30cfa 0x1e842ae83590365) (w 0x1514331885f0fe6 0x162c4558041007e 0x12e44d382831a5e 0x22cc01982eb110a))) (q (q (w 0x9424a801b014a 0xabc023403f8076 0x9400d803f003a 0xfe00188a30076) (w 0x2f5200ec01d0085 0x15144518aef08b6 0x8c45580b31856 0x10644280331166)) (q (w 0x1ca45178eab0ac1 0x3adc0b8879f0e6a 0x1614009802306a6 0x10402c885f053e) (w 0x221401988b30a0e 0xfc45a803b003a 0x7600d8025014a 0x2fe442480b10155)))) (q (q (q (w 0xc3c3df87370e9a 0x20c415a80a504ea 0x96457801b003a 0x225201dc08f1eb9) (w 0x228c44284610972 0x22cc34f80330006 0x7432a86590076 0xfe65b88b28077)) (q (w 0xec42f80d10049 0x225434a89a4804b 0x7cc5778461116a 0x1f0c024897d1146) (w 0x16e42f48aa31166 0xee45788ad001e 0x217c020c0fb1145 0x9446f9888511e2))) (q (q (w 0x22d40ab831501ca 0x20c42b3801b009a 0x3d62021c873003a 0x1184451850b07f2) (w 0x5c476488951572 0x55c1288eab0156 0x294021864b0d2a 0x160c00e88af0036)) (q (w 0x212412881d88087 0x22cc1758cb70662 0x160c01d8043008f 0x22bc00d82b5004a) (w 0x55a012c01d1062 0x74012820703ea 0x22541a68770804b 0x55c032887300d2))))))) (q (q (q (q (q (q (w 0x22ac00e88310036 0x22cc0198885004a 0x269444a403b8046 0xc451869908c2) (w 0x22cc01988850076 0x84c42f403b8046 0x1a5445982eb17be 0x116c44a8885134a)) (q (w 0x22bc00188a308c2 0x22ac00e88310076 0x4d44744043804a 0x5e4215840b031a) (w 0x2a8c310833d0686 0x1f2435f856b0ada 0x200440188071576 0x22d418a8c2b15de))) (q (q (w 0xec457823f0086 0x6c00e8831056a 0x9601288ab0c72 0xc343d382e31b49) (w 0x312c3468971024e 0x195c25e80230006 0x221401988b30d2a 0x6c15a84bd0b2a)) (q (w 0x8fc34a86570caa 0xcc4598023115e 0xee00e8831110a 0x22ac01e89b5157d) (w 0x195c01d84cd0b06 0xcc45986950caa 0x20c400d80a5110a 0x1dc201dc025003a)))) (q (q (q (w 0x15144da88490246 0x6c00e8831056a 0x352021c8ab004a 0x13e4f5804984a2) (w 0x1e043c487290e7a 0x7441880a50946 0x15644a801b004a 0x217c148811f189d)) (q (w 0x15ea02bc07b010a 0x225402b805506fa 0x20c202ac0430036 0x1ca448389eb0092) (w 0x5c455687110e1e 0x22bc439800b00aa 0x225402181f50f7a 0x7441882b5014a))) (q (q (w 0x22ba005c03b0036 0x269434c8695008e 0x20c415a803b0016 0x102005c01b003a) (w 0x159c44288f1051a 0xc543fd88ad10e6 0x3b24803403b9062 0x2ac0b8803b00c2)) (q (w 0x80c457825110be 0x7400d80a5040e 0x4c2020c00b116a 0x8c2be88b3134e) (w 0x57c67b823f115e 0xad4020884905ca 0xc5400d801d1062 0x2b2020c00b116a))))) (q (q (q (q (w 0x10e0118069097a 0x6e421581350da1 0x2a8c310834301ce 0x2aec3e486bf13ca) (w 0x2bbc4008803100e 0x10c4578c2b047e 0xad402088ab02ca 0xc5400d801d1062)) (q (w 0x13a020c00b116a 0x2004021c72b0e6e 0x10444a801b014a 0x10a023c01d1062) (w 0x74418801b014a 0x1260208043912a 0x2c5422681dd10e5 0x39c0c988490372))) (q (q (w 0x1243a687c717fe 0x78479e88e90da2 0x8fc0238327137e 0x7441882b50c2a) (w 0x10444a83150036 0x2932023c00b116a 0x19440088730f06 0x27444288ab174e)) (q (w 0x22cc0ab8033002e 0x225402388af0046 0x9400588b50082 0xac041400b803a) (w 0x200468c8e99003a 0xcc44280170086 0x262012c0231166 0x228c0128461057e)))) (q (q (q (w 0x10c4008d190006 0x6c0528895002e 0x5e01188b30016 0x9674c809100d1) (w 0xae011809d1165 0x16742db85af1159 0x1fcc16d88f50396 0x8c45982eb0e86)) (q (w 0x253a020cc21062a 0x14745178ea10136 0xa243ff80410d0e 0x15f40158849059e) (w 0x2c00d8831014a 0x5c01288b5062a 0x8c4598033110a 0x174c0a6402b803a))) (q (q (w 0xcfc0e0860d026a 0x1e1c0df8a650476 0x55c15f885f1cee 0x22d418a802b1156) (w 0xbac4428017004a 0xad401188b30066 0x2c00d801d1062 0x5c47648eaa802f)) (q (w 0x74008825b0156 0xafc00b801b014a 0x39dc0cb40238016 0x30a401d40259156) (w 0xad40128023115e 0x20c400b88af0036 0x2c15f885f003a 0x22b477189708047)))))) (q (q (q (q (q (w 0xcc4598695009a 0x5c4578831110a 0x4401188b500d6 0x9600d80a5003a) (w 0xae15f826900c1 0xcc00781871165 0x22d400b8885004a 0x44035802b0046)) (q (w 0x2c00d80a5003a 0x3452007c023116a 0x39433c888509e6 0xbcc1a186950152) (w 0x2624389874d1166 0x1ce439b82e305d6 0xe140a88bdf0e6a 0xc451800f1156))) (q (q (w 0x6c15a8023116a 0x20c400b88af047e 0xafc42f81d9003a 0x18c349400f8016) (w 0x3c167801184b2 0x2c00e801b014a 0x22d44e88bfe8047 0x20c400b88af0046)) (q (w 0x8e00e800f1092 0x2f445a86950765 0x22bc41888491156 0x29400782cf002e) (w 0x8c005801d0036 0x20c400b88af007e 0x3e0078849003a 0x33dc459830d1481)))) (q (q (q (w 0xb9411f815f196e 0x22bc41882b51092 0x55c00e801b002e 0x2ae452e4023803a) (w 0x193c32681130ae6 0x3cf45e08df300fe 0x76445a8a030352 0x200439d86f9010a)) (q (w 0x1cdc3a68dff1166 0x294007889513d6 0x22bc00e88310036 0x8c15f885f002e) (w 0x118405a40258016 0x1a5402680031146 0x1d346ff88b3007a 0x29444a89eb0e6e))) (q (q (w 0x22bc00e88310036 0xafc007885f002e 0x2e012800b0046 0x2d841c9812f12c1) (w 0xc451400f9d56 0x6e00588b0802f 0x1c5c35281e71ab5 0x15242a58086803b)) (q (w 0x366c03b8ce28047 0x962ec86970cee 0x376c01281031fa5 0x962ec8a870d2e) (w 0x284c685402b9166 0x942db88b11166 0x3aac42940338016 0x18fc3ee87290f2e))))) (q (q (q (q (w 0xac4424403b9076 0x1f743948eab1062 0xd54458803b0c7e 0x16b4012857b1a76) (w 0x212201dc00b0066 0x1ca47a8803d849a 0x6c31f87dd04a2 0x3142b985810336)) (q (w 0x314c116814f0042 0x16bc01280030076 0xcca01dc0330b5a 0xa2c25a403f85de) (w 0x2d24349803f0d26 0x18cc0fc8312807f 0x110421e85970b62 0x2c01d8033072e))) (q (q (w 0x10e01985ac8083 0x31401084130421 0xfc01980030086 0x8465385968043) (w 0xfc020802d025a 0x2c01d8b490d26 0x840198f388043 0x190408b885e805b)) (q (w 0x2c48588b111ae 0x20c459e88488067 0x94400588b11166 0xec010802d0066) (w 0xf45084021804a 0x902016c2511166 0xa84392833d01b6 0x76442f82a705d6)))) (q (q (q (w 0x22ac0158d0b0baa 0x1f9c4d589070d7e 0x228c31f87dd0fb6 0x6c016819f0006) (w 0x1854012803b0042 0x225423080f08043 0x8400188a30036 0x2c2cc40038076)) (q (w 0x9600585908043 0x1a72015c00b09a1 0x2c350402d8016 0x2e005837a8067) (w 0x228a01dc2ad1091 0x144c37f403d89d2 0x3e159800e807f 0x228a006c40d0019))) (q (q (w 0xfe4451404187e2 0x11e28588a28087 0x228a024c4eb1145 0x13541fd404d89de) (w 0x15626a83fe809f 0x1202bc4d501b1 0x12dc007400589aa 0x8e31c8022801f)) (q (w 0x10b468981b50a59 0x16631f87dd1312 0x1762a6860512e9 0x18634b830b1279) (w 0x5d415d80f51681 0x2d4420a8b570092 0x2c9c7fa804880c7 0x3eec026406596a2)))))))) (q (q (q (q (q (w 0xe7c1ab4067807a 0x6ac5a188e880d3 0x1804197406b92fa 0x10e02185ac80db) (w 0x1d60268fcb0079 0x10c203bc0290641 0x1dc1d2800704d2 0x5a462a801302fa)) (q (w 0x1de19d88ac800f 0x6c03cc2a110bd 0x20e18182c680ff 0x21603989cb0065) (w 0x35ea03fc25100fd 0x21e0388491041e 0x2266648121146d 0x22e0128a770385))) (q (q (w 0x38846bd80730921 0x214248408d8cf6 0x23e47588aa810b 0x18941ac8375145e) (w 0xcc2db80850bc6 0x21600d86790cf6 0x1b52028c05115dd 0x1740bf8c9b1832)) (q (w 0x22fc3df8035037a 0x21ac411887f118e 0x24c44be890700a2 0x190c3ee87e30fb6) (w 0x1b540e88c18806b 0x1374305874105c2 0x35cc3ee85270a4a 0x151c7a1897f1302)))) (q (q (q (w 0x14652288ad10be 0x123202ec35102f9 0xd6404740918056 0x16dc00d800b010e) (w 0x272c03980910c4a 0x21433d86790066 0x21e6a98894810b 0x226a04ac521174d)) (q (w 0x265404a88991b92 0x2665b28aee812b 0x22ac56683ad05a9 0x26e4568873115e) (w 0x27603b83590015 0x27204fc35900ed 0x214772801b00fe 0x1540668cca813b))) (q (q (w 0x94c7c180690832 0x26c03b40a3802e 0x24c424880a30137 0x28e2db86490fc6) (w 0x273405183591e2d 0x1fc04e86490fba 0x19ec2db8ee50036 0x41204ec251010a)) (q (w 0x3ac4013813d00ae 0x24424883510112 0x5c7108073011a 0xd445ab816e804f) (w 0xd64047867b1af6 0x27433d85b70036 0x9a005ceed0016 0x274042800b04a2))))) (q (q (q (q (w 0x9e04388b48017 0x190c3ed897d148a 0x6c005804700af 0x14445a407380fe) (w 0x25f45b281e280a3 0x21645a86490fb6 0x15401484431601 0x3aac01a802980d2)) (q (w 0x144c023801b00fe 0xdd201ac0730016 0x1cc01a848100ba 0xd6128800b0a26) (w 0x228441e8461043d 0x291404388c710d6 0x15632487db12fa 0x217c41880391bc5))) (q (q (w 0x20c02a8495116a 0xd4052807104a2 0x2cdc023801b00fe 0x241c11040358016) (w 0x1fc01cc6490fb6 0x17612880558036 0x3dea034c0291d55 0x11c0348025000e)) (q (w 0x1f8c4988513166e 0x6c03f8ee50c92 0x174005848306e6 0x22b2003c251006a) (w 0xac075848f0222 0x17632487db120e 0xd3c04d83590051 0x19243f1893100ee)))) (q (q (w 0x6c03f8eab00ba 0xd47728513008e 0x1e12880070016 0x22b444a846111c5) (w 0x2c023801b00fe 0xa404f8ee68053 0x1fc01a8ee5000e 0xfd47f740078036)) (w 0x14cbb11cde 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,0xcc8108044012),(1,17114734827),(2,0x61827013605b),(3,0x1fa0ea06a83201780b5),(4,13020446739),(5,0x1fa0dc06a83201780b5),(6,0x1640a4017409a04901a8070030012),(7,0xd706a832416c0b5),(8,0x7f839c1ae0b7),(11,2089050),(12,0x2fc16603f819c0c404f),(13,120),(14,0xc285900d404901700ac044012),(16,0x7803a41900a8),(17,0x2ac136031815c09803801b80b003c01c),(18,0x7803a41cc0c8),(19,0x17e07f03580b603e),(20,0x3f41e20eb06182b413c09c),(21,0x6c8358190098),(22,17249059068),(23,0x73832416e0a9),(24,0x26c03e01c00dc02a013),(25,17249059056),(28,0xd605b02600f2038),(29,12080586809),(30,0x6f037019405a),(31,0xfd06b835419a0c9),(32,0x75833419605a),(33,0x7603ac18605a),(34,0x7902a8148092014),(35,0x7e83741aa05a),(36,0x6f037013405a),(37,0x15409804201a80b0044015),(38,0x6e032813405a),(39,0xce066032c18405b),(40,0x3f81d40b604c01e40b6038),(42,0x6b02d816a098),(43,0x1fc0d605b01e40b6038),(44,0x1e40be055028813405c01e),(47,0x2280540298070030015),(48,0xff07e83c41ae0b7),(49,0x1fa0f107603a81b80d9065831417a05a),(50,0x1d40dc065831412a05a),(51,0x6e032812a05a),(53,0x67431007f02b815406e02e),(54,0x18803f81c40de01e),(58,0x6e032813805a),(59,0xf007501e4088038),(60,12214804537),(63,1482809),(64,0x7e83b01b80d506201e4070035),(65,0x1fa0b505682a4132094),(66,0x1fc0f007502d80f2038),(67,0x17e06b01fc0b603e),(69,0xf0073032016c0b005582a4148088),(74,0x3c01d40d603f81e40b6038),(75,0x4001e20ec075834015c0a8),(76,0x17e07f03c01d407f),(77,0xb303c01d40e606401e40d8038),(80,0x7f835816e0af),(92,0x9b02d8070016),(93,0x5502a005702a814409c048),(103,0x2000fd07803a81b80b4),(104,15571148839),(105,0x79031815404a014),(107,0x17901e00e006e01f),(109,0x13603380e006e02f),(110,0x5b02ac1500a7),(114,0x10007e83ac1aa0b5),(116,0xf1073835c1920a6),(124,25503334525),(132,0x10007e83ac1aa0bc),(133,0x59026c06c01f00e006e023),(134,0x1a10bf05980fe07d03380b003c01c),(135,0x26c0e807380f8070037),(141,0x1840aa04d00ae05502900e006a014),(148,0x9a01e406a02d),(170,66527634874455),(179,0x7582f415a09c),(190,0x7e83601ae0d5064031816c098),(194,0x19808402e014009c044012),(202,0x28013a01f00e005a01a),(220,0xc201c40da01c),(228,0x274134037817c0b405501f00f0070035),(231,0x2f207103580f007002f),(236,1491007),(237,0x1fa0dd06a832018a0c2),(239,0x6242c806c01a80b0038012),(240,0xbf01fc0ae01f),(242,0x1fc0dc06b032813405f),(243,0x12a03500b8056025),(247,0xdc06a832c190094),(254,25503285373),(256,0x34217e0b301fc0fa06702700b003c01c),(260,0x1bc0be04c01880b003c01c),(261,0xbf01fc0b601f),(266,27985068067),(268,0x74039c1ae0b5),(269,0x4e825406a01e00b004401a),(272,0x9b035816c098),(275,0x2000f107603ac1d00a8),(281,0x2fc15603f815c0a401f),(295,0x7903881b00a0030),(306,0x2fc14003f80f007001f),(307,0x18803881bc0ce01e),(315,68727597662264),(322,0xfa07902d80f007001d),(324,27985420341),(333,0x7901e00dc06a024),(343,14227824723),(345,0x6a832416a099),(361,0xeb06382dc15c0a2),(363,0x78839c16e0a9),(364,0x9d016c09804201f00f0058022),(367,0x9d02ac07801a),(380,0xb305000e206703100f007002f),(388,0xd0819c0b6043),(401,0x79037019c070026),(405,0x2fc13603f80e006e02f),(410,17047216310),(423,16108044397),(429,0x1fa0ec07583741aa0a3),(437,0x14402a012c090045),(444,0x12603180b8050027),(449,0x2ac07f02b814809e049),(450,0x9b039816c0a8),(477,0x13605b00f8070026),(484,17181958303),(491,0x13406b02a00ac035),(536,0x7403981700b60548290144088),(548,0x1540a603401600a004a022),(589,25301958781),(640,0x9d026c07c035),(662,0xbe05a02b013805c01e),(747,0x14003c80f806a030),(776,0x1c00de06a033013805c01e),(802,0xf205c02a8148070014),(803,25233924151),(850,0xc28108044012),(851,0x16403601880aa049),(852,0xc48108044012),(853,26374594578),(858,0xcc813805c01e),(863,3547457),(866,0xc2013005801c),(872,0xc2813805c01e),(873,0xdc06b8354132094),(889,0x7902a814808801d),(897,3219749),(905,3481897),(907,3186987),(916,3416373),(923,3449143),(926,3547447),(928,3416379),(931,16107577515),(936,27985199186),(945,3481929),(954,0x7902e01540a4049),(959,3383639),(968,0x14003880f006e029),(971,20669964329),(983,0x9b02d8070026),(986,3416427),(991,0x9b00e006e026),(996,3481969),(1013,0x7603ac1620ad),(1136,0x7603ac18a0c3),(1138,0x2000f1076034015e0ab),(1140,0xc4013805c01e),(1142,0x19c09c04201b809c03c012),(1144,14228717637),(1151,0x7e83b41d609c),(1153,3137657),(1155,3383607),(1176,3481959),(1190,0x2d407103601ac0ce04a),(1193,0x2a805c02a814806a01d),(1199,0x7901e00e006a014),(1204,0xe706b8354192096),(1214,3383679),(1215,0x7f03c8178070037),(1216,69827109437495),(1220,3416405),(1225,0x9d00f806a02a),(1226,25703686200),(1237,3416445),(1238,0x7d03c8170078038),(1247,0xbf01fc09e03e),(1253,0x7e83c41da09c),(1254,3416421),(1255,8523817070),(1259,0x6702fc14e09e),(1261,0x8003fc1ae0cf),(1262,0x74039c16e0a9),(1274,13020446871),(1284,0x7902e01540a4044),(1287,69827109306430),(1308,0xfd07883b41ba0d5),(1309,0x10007e83c41aa0bc),(1314,17047142463),(1322,0x9a01e406a024),(1323,0xa000dc06a020),(1337,0x9b00e006e016),(1341,0x164036018809a049),(1349,0xd081f40ce04d),(1370,0x9d00f806a01a),(1372,14363033683),(1375,1499188),(1378,0x17903e80f807001d),(1399,25636626542),(1402,13087719604),(1405,0x14802a8140092046),(1413,0xe706f035c1aa0c9),(1418,0x17003881b00a0029),(1425,13758865588),(1431,15705358435),(1435,0x7e83741aa0ac),(1450,0x13a03f80f006e01a),(1451,13624737989),(1465,0x1a103601700aa044),(1491,25636626526),(1499,0x14003e80f8070030),(1508,69827109306424),(1511,0x15402d81540a404d),(1520,66527030820917),(1526,0xb604c02100b004401b),(1533,0xfe04e02600fc05801c),(1534,0x13603f80e006e016),(1542,0xd081ac0b6043),(1548,0xc6816c0a6022),(1549,98966449619093),(1557,0x7803980fe06f),(1560,0x15602f015c0aa046),(1570,0xf205c02a80e006a013),(1575,1589431),(1590,0xd081880b6057),(1592,66524480446505),(1596,0xdc06c03541960c8),(1603,25502392365),(1622,0x6b032c1900c7),(1624,0x28007101f00f007002f),(1648,0x6202900e006e016),(1649,0x7e833017a0b5),(1654,0xaa0450160088038012),(1663,0x2c81540360154092014),(1666,26106159122),(1669,25502392428),(1670,0x5c026c07103600e006e02f),(1672,0x55028005702a80f807001d),(1686,0x5f80fe05a02b00f805c01e),(1694,0x3601ae09c04c8258128088),(1700,0x14001e00e005e027),(1701,0x26803c01c00d404e023),(1703,0xbf01fc04201f),(1705,0x17e03f816c0ae03e),(1707,0x1f40da05d02d015005801c),(1712,0x17e03f816c07c01f),(1721,8120975442),(1723,8121049170),(1724,0x17e03f81b80b6057),(1726,0xe204e02600c403c01c),(1728,0xbf02d80fe05e),(1736,0x31017e03f80f8062021),(1741,0x10007e83ac1b80b5),(1742,0xd086240a4012),(1760,0xbf01fc0e006a03300f805c01e),(1777,25233924137),(1784,0x17e0b301fc0ce02f),(1823,0x74039c16e0af),(1827,14027415752),(1830,0x1480388134092046),(1847,0x7e83ac15409c),(1857,0xd706a8310132094),(1859,0xfd07883ac1940aa),(1877,1589429),(1891,0x2000f1076034017e0af),(1892,0x73835c1860a6),(1906,0xff07e83c41aa0b5),(1907,0xd706a831016a099),(1910,0xdc06b835416a099),(1911,0x3701aa0c403c80f0070035),(1933,0xf2055029011006a019),(1938,15503769763),(1953,0xbc02d8130079),(1961,0x13a05b00f005401a),(1985,0xd506102d4144095),(2000,0x73831816e0a9),(2011,0xfd07582f415a09c),(2028,13020446869),(2072,15704498285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2441063 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4cc483807b0171 0x25fc324851d0fb6 0x1419a88b510be 0x6c03f8eab0052) (w 0x3940198b37008e 0x2c0038515027e 0x25f4013400584a2 0x34f2013c6490fb6)) (q (w 0x12ec1ba80290126 0x20c00a80571dce 0xcc002807104a2 0x1454023801b00fe) (w 0x2cdc00380e50a26 0x10c41c240058016 0x5f4134839f004a 0x3e0c128805504da))) (q (q (w 0x2cdc2f0835b0906 0x1f6c4838013000e 0x2c0028ee50c92 0x123a00ac01b00fe) (w 0xe12012c02b11c2 0x3b243a381fb0116 0x943d781711cde 0x1c59b85e11d56)) (q (w 0x1f6c48385150026 0x6c0028ee50c92 0x94400a807f0016 0x1ebc0688384800f) (w 0x8432487db120e 0x1c03882510106 0x2c59b80051dca 0x1222002c01b00fe)))) (q (q (q (w 0x21a003c06700ca 0x3c01c400b932a 0x944002801b00fe 0x1232002c0050566) (w 0x18c03a4007800e 0xc14003826b0922 0x338c28980850bc6 0x3e03f801b000a)) (q (w 0x4e00d807f00a2 0x3d4a00ac03f0071 0x72c32187dd0e82 0x10402680c31d0e) (w 0x144c171801b00fe 0x394019800519c6 0xc2447640258026 0x2ff45aa8dc1006e))) (q (q (w 0x1ebc42f85271a92 0x241c35f8ba7137e 0x1f6c3f3874112fa 0x22d45228f430fba) (w 0xb8c00d807f004a 0xcc30a859b000a 0xb62009c01301ca 0x1dc1a7835d0216)) (q (w 0x22bc11e887310be 0x1f743a089cd067a 0x1f9c35f87db120e 0x100417181d90c92) (w 0x31b439a4025802e 0x22b411088950a8e 0x6c03f8025007e 0x3b9400b800519c6))))) (q (q (q (q (w 0x51c00e40258026 0x29cc362807d05b6 0x21cc40b87af026e 0xcf419f8239047a) (w 0x1f743a089cd0b36 0x1f9c35f87db120e 0x217c457801d8c92 0x338c01281d90802)) (q (w 0x3b9403f801b05c6 0x1fc00a80050026 0x4e0028ce30036 0x26fc6a782170a59) (w 0xcfc45a86850d06 0x1f9c4be86bf067a 0xc5445a40158fb6 0x4e1288012804b))) (q (q (w 0x2c4508155118d 0x6c776807f001e 0x291467185130026 0x1042d6400b800a) (w 0x291400580270bbe 0x4c00d8eed00fe 0x9440028ce30a26 0x3e6bb88ac8017)) (q (w 0x35cc16e80c70045 0x22bc42f823d01ae 0x1dfc48387dd0e82 0x1f9c35f833d0fb6) (w 0x5c20084610c92 0x6c671800b1dca 0x225403f800505c6 0x338c28980131dda)))) (q (q (q (w 0x1612881d9000a 0x132005cc790079 0x3fc07a849116ae 0x8e01d80948027) (w 0x2f22013c005019d 0x6c45a80298076 0x3d42488b5703ca 0x42433a88ff01fe)) (q (w 0x9e0198005004e 0x422011c0230035 0x2cdc28a80231f6e 0x22d40198027008e) (w 0x2044244023800a 0x121403789cb008e 0x1401d8047000e 0xf428e8ba6804f))) (q (q (w 0x25f4013849116ae 0x1401d86430fb6 0x11c003802b0046 0x59c18340078036) (w 0x142ec867b0026 0x22d2009c0470046 0x21a003c013000e 0x1f6c4be8013804a)) (q (w 0x1c002803b0c86 0x7ba003c8b50036 0x12401e84bb1836 0x3b24627400b8016) (w 0x2c28e8bc88047 0x1401d8007008e 0x36746c840078036 0x175c19f80cb09ba)))))) (q (q (q (q (q (w 0x1d044be86bf05ba 0x19043ee87db0fce 0xec424802505ca 0x9e12b82d28017) (w 0x1c01d800b1791 0x6440114007800a 0x22d4003801a8017 0x12418a8500800f)) (q (w 0x1a12011c51d1092 0x11c0028023004a 0x1f743ed897d0e82 0x8e002803b0c86) (w 0x190c3ed897d0026 0x2ad2009c0050076 0x1f743a0875109ba 0x9445585450c82))) (q (q (w 0xec28e8b0b1092 0x1c00980230052 0x1e45a801b000a 0x26a009c5cd14f5) (w 0x11840074023869e 0xa644a8007002e 0xb940e78d4b0309 0x22b43d788af0f2e)) (q (w 0x1f7439487db120e 0x190c007846908ce 0x159c42480170076 0x3bbc51c8ec6801f) (w 0x3a4764837508aa 0xccc1718b2313ae 0x1a3451d89db0792 0x4401d88490d2e)))) (q (q (q (w 0x440078005000e 0x3e00280070052 0x16d400f8441009d 0x5c0a98f251cde) (w 0x35242a48184803f 0x8543a882e50f2e 0x1b4a014c7290f5e 0xa2015ce8303b6)) (q (w 0x1f6c3f389070d7e 0x7c00486410fba 0x2bd42b3803b1092 0x260078005000e) (w 0x1f7400e89cd0025 0x25a4320802b10e6 0x217c0ec88af05ca 0xc01d8849112a))) (q (q (w 0x3f6400b84610c72 0x2bd4004801f13ea 0x260078005000e 0x39342da8bed05bd) (w 0x21cc005837d195a 0x4a42a4857b0b0e 0x1d443b1819113ba 0x20c43948741042a)) (q (w 0x190463887dd0fc6 0x212400b88af05ca 0x3e841eb400b8006 0x5c0058461004e) (w 0x1f7439480a11092 0xec00480110c86 0x26003800f000a 0x31c37080a700bd))))) (q (q (q (q (w 0x11a435280b914ae 0x303448386bf156a 0x1f6c3f387410ea2 0xa6c32081590fba) (w 0x217c0ec82e512be 0x5c2368b2f115a 0x2401d80071092 0x306438d400b800a)) (q (w 0xb6c5f0817f03ce 0xb9452a80db0a8a 0x217c45581d90f5e 0x1f6c3948741120e) (w 0x2c2cd86410fba 0xec0038849002e 0x2532005c0050012 0xd3c3aa83ab06d6))) (q (q (w 0x401188af00ee 0x11a444a815900c2 0x1d44636893114aa 0x1f8c39487b50612) (w 0x22b445586410fba 0x11b45978849002e 0x32413383228003 0x1c6c384821b0306)) (q (w 0x5642348c190d52 0x151418482f917c2 0x4a4172879714aa 0x1d0439488ab115e) (w 0x1afc3f189310fba 0x166c00186410fce 0x1c42480170002 0x9d400480050076)))) (q (q (q (w 0xc4465840018016 0x6000801a800b 0x43c1bc819f0041 0x1a9a003c2790ea2) (w 0x1140dc80310d56 0x82004c4591a22 0x35f4311400b8322 0x116c5e7400f889e)) (q (w 0x4e15087be8023 0x46c02d805303bd 0x17fc0f0806d0da2 0x25f44c484590c02) (w 0x273439481290fb6 0x58a00ec63f0fba 0x152c1278b15047a 0xda402c85650aba))) (q (q (w 0x1b443b581b9001e 0x273468881b9003a 0x1f8c3e487dd1312 0x19fc31f87e70d7e) (w 0x1c0c29486010da2 0xe6c2bd400f80da 0x7e17281c8803b 0x241c105832b1b81)) (q (w 0x116c6bb402192fa 0x116c27c89528047 0x240c04c88b4804f 0x1b4400440298036) (w 0x2254119800f00d6 0x18042ff88851572 0x26244e682a10636 0x1f6c3bf89070fba))))))) (q (q (q (q (q (q (w 0x2632387e70d7e 0x18e43558709000d 0xeac67f86a70062 0x2bec30b8989139a) (w 0x15ec00e837d10e6 0x241c00483bb02e2 0x1f743f187db0ec6 0x360418d86470542)) (q (w 0x1804000888510be 0x2122003c8af116a 0x1aac27980531b36 0x263538775008a) (w 0xbc41880bb1629 0x26244e6800910e6 0x18fc3f187c90fba 0x20c415b800e8013))) (q (q (w 0x23c41c7802f1862 0x6e4379836706c6 0x1dfc3ae876f0012 0x1f6c35a88e90da2) (w 0x2ae444a863f03c2 0x18042ff88850ace 0x12c029800c8013 0x3b442481291e36)) (q (w 0x366c31c854b0a92 0x1d8c27986a719fe 0x2dcc4e689890e52 0x18fc1b387dd0fc6) (w 0x6940af8abe801b 0x8fc6f187e30e26 0xbc0b88831056e 0x2c2b9400f803a)))) (q (q (q (w 0x185c1d8837d0af6 0x21cc3f1800d0ec6 0x2400788f10c7e 0xa401988b5000e) (w 0x1e4578001110a 0x25f400380250d05 0x1e45a863f0fb6 0x1c45a8c2b139d)) (q (w 0x2ae46bb40078036 0x158a004c8ad0002 0x16740e88ced0892 0xb840ca8de305d2) (w 0x1d043a687e716aa 0x1cd439b873d139a 0x4646708bfd08be 0x182c33f852d022a))) (q (q (w 0x260415085470c12 0x22b412e825110be 0x2bba005c495110a 0x1d044be8025003e) (w 0x19043ee87db0e52 0x2214005803b1092 0x2212004c0090002 0x2e00088ad0046)) (q (w 0x9450740098012 0x2600d88b50012 0x242ec80431d55 0x264c424400d800e) (w 0x17642d781cb148a 0x1f743a080070012 0x36006803b0c86 0x242ec8043189d))))) (q (q (q (q (w 0x3600d800d000e 0x1f6c3a885450041 0x116c323831b0fba 0x166c30a888510be) (w 0x400d88b500f2 0x94400680070012 0x2ad426d8ba6800f 0x25f43ee8741062a)) (q (w 0x212401d86430fb6 0x11dc0948cec8013 0x8540138009188a 0x2624442884908b6) (w 0xec32187dd0e52 0x22d40008007001a 0x32c0c240078036 0x16002879105ba))) (q (q (w 0x26003800b002d 0xb8438b8d0d03a5 0x19ec5f686c50b6e 0x4c00282e305ce) (w 0x1d043e489070d7e 0x1f9c2a2854b0a92 0x35cc3ee87e30fb6 0x217c0ec82a10c7e)) (q (w 0x116c27c84f5115e 0x5c00084f3110a 0x1c00480030b36 0xba417386c48017) (w 0x4c01880051a0a 0x152c3a089070d7e 0x1f9c1b483630a8a 0x19146b987dd0fb6)))) (q (q (q (w 0x764150863f1412 0x5c22d88af10be 0x2c44280070006 0x6c12880090002) (w 0x12c0698262800b 0x4409482150a92 0x190c3ee87291312 0xec32187dd0ea2)) (q (w 0xabc4248017110a 0x140038001002e 0x1645980018036 0x8cc1c182230c21) (w 0x25f42308d531af2 0xa243ee40078efe 0x2632080051092 0x15fc72388e5012d))) (q (q (w 0x40c42d785ad044e 0x2fec6b0400b8b6e 0x151400c8a8b0402 0xa12006c9ab190e) (w 0x24c43ee800d05ea 0x19043ed897d0fc6 0x198c0f8855e801f 0x401640118baa)) (q (w 0xec004801a8003 0x3445a40098036 0x13f4498897d1156 0x26b43ee87e30fb6) (w 0x9400a400d8c82 0x3432082eb092a 0xcf2006c00505d6 0x2e9c57782650412)))))) (q (q (q (q (w 0x26ac4be86bf190e 0x1f6c3f38ac509fe 0xbac32082770fba 0xc541328d2c8027) (w 0xc54562401585d6 0x540f0810d0033 0x443f386bf001e 0x37c43ee89cd1356)) (q (w 0x25f42a287e31262 0x355a007c6410fb6 0x25f46438d0b1aa6 0x1f743ed80191356) (w 0x225c32082770026 0x22d4006800f062a 0x126c320400d800a 0x34008c003001f))) (q (q (w 0x944004400d800a 0x1f744d580f88027 0x1400680158c82 0x18c43f5824a801b) (w 0x7f42bf82d71c7e 0x1f744d58d0b0b6e 0x66000800d0c86 0x4006800b1a15)) (q (w 0x2e32187dd1356 0x43188235176d 0x16dc3f386bf148a 0x190c3ee89ab1a16) (w 0x342bf80190003 0x2008c0150022 0x3400b82d70b02 0x400b800a8003)))) (q (q (w 0x3747644001802a 0x2412885af1d56 0x21cc00388b48017 0x160410c4007912a) (w 0x16dc00540098012 0x26ac00680091a16 0x1f6a004c6410fba 0x166c0068567000e)) (q (w 0x400486410c2a 0x3c00a80030022 0x6c0098079000a 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2227492 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 0xe606b03381900c7) (lf 69826438324271) (lf 0x7c03980f0066)) (node (lf 6241361941) (lf 0x78834419a0c9) (lf 0x8083f81f80f0) (lf 6241361941)) (node (lf 0x1d00b805802a414c0a4) (lf 1810525) (lf 3227987) (lf 0x1d00b805802a414c0a4)) (node (lf 12819341467) (lf 0x7c83c41d20e7) (lf 3506557) (lf 12819341467))) (node (node (lf 1695903) (lf 0x1d00d80680324188088) (lf 0xf107603a01a00b0) (lf 1695903)) (node (lf 6375596055) (lf 0x15402a8148088014) (lf 3211529) (lf 6375596055)) (node (lf 11879686315) (lf 0xfc06e83681a80cc) (lf 3162463) (lf 11879686315)) (node (lf 16980091037) (lf 61030076801099) (lf 0x6a02a00a8028) (lf 16980091037))) (node (node (lf 1237015) (lf 5436448837) (lf 0x8003e41d00b8) (lf 1237015)) (node (lf 2886000675) (lf 0x6f03601ae096) (lf 3309863) (lf 2886000675)) (node (lf 11879702699) (lf 0x7f837c1b60cf) (lf 3441003) (lf 11879702699)) (node (lf 0xa000f8060020) (lf 62129722712109) (lf 0x7c03200f0048) (lf 0xa000f8060020))) (node (node (lf 0x6c82e4132095) (lf 5302214727) (lf 2089087) (lf 0x6c82e4132095)) (node (lf 6912532515) (lf 1794139) (lf 3424567) (lf 6912532515)) (node (lf 97318457409704) (lf 6644342821) (lf 3506547) (lf 97318457409704)) (node (lf 1630279) (lf 0xfc07803b41d40cc) (lf 0x7803580e0056) (lf 1630279)))) (node (node (node (lf 0x6482a4132089) (lf 0x148028012408c044) (lf 0x5b80fc07003781a809c02e) (lf 0x7c03a80f006a)) (node (lf 14832345243) (lf 5839167571) (lf 3187075) (lf 14832345243)) (node (lf 1400875) (lf 68725718605853) (lf 3473749) (lf 1400875)) (node (lf 1564827) (lf 0x7c83a41ce0a9) (lf 3441023) (lf 1564827))) (node (node (lf 1812111379) (lf 14698520779) (lf 24831082578) (lf 1812111379)) (node (lf 14966595743) (lf 0x6e03601aa0c4) (lf 3244301) (lf 14966595743)) (node (lf 15906250925) (lf 0xfc06e835019809c) (lf 3375461) (lf 15906250925)) (node (lf 516127) (lf 0x2d406e03601ac09402a) (lf 0x7302a00cc028) (lf 516127))) (node (node (lf 5838659603) (lf 7315628109) (lf 2072701) (lf 5838659603)) (node (lf 3020234789) (lf 0x7c83641ae0d5) (lf 3195179) (lf 3020234789)) (node (lf 12819226795) (lf 0xfe06f83681ac0ce) (lf 3342701) (lf 12819226795)) (node (lf 1663175) (lf 7584194637) (lf 0x6d03500b4054) (lf 1663175))) (node (node (lf 0x1b00b804c8258128088) (lf 14027448523) (lf 0xbf01fc0bc03e) (lf 0x1b00b804c8258128088)) (node (lf 11678318759) (lf 0x2b405e02e016c0a401a) (lf 3440961) (lf 11678318759)) (node (lf 20670021652) (lf 0xb201b0088024) (lf 3408249) (lf 20670021652)) (node (lf 56630687948871) (lf 62129856929895) (lf 1785946) (lf 56630687948871)))) (node (node (node (lf 630813) (lf 0x6c83441920c7) (lf 0x17003881b80d8030) (lf 0x7e03c00f8070)) (node (lf 14832345237) (lf 5839151123) (lf 3293443) (lf 14832345237)) (node (lf 15772016811) (lf 0x2b807c02e816809801c) (lf 3408215) (lf 15772016811)) (node (lf 1548349) (lf 0x7883a41920a9) (lf 0x640260090018) (lf 1548349))) (node (node (lf 5704425491) (lf 15772278987) (lf 3080313) (lf 5704425491)) (node (lf 12819095703) (lf 1761367) (lf 3162383) (lf 12819095703)) (node (lf 1433647) (lf 69825364451359) (lf 3506533) (lf 1433647)) (node (lf 8523341871) (lf 15839617226) (lf 0x7e02a00f8028) (lf 8523341871))) (node (node (lf 14362542231) (lf 14027432133) (lf 0x17c03e81b00b803c) (lf 14362542231)) (node (lf 1376421) (lf 0x7c83641ae099) (lf 3375413) (lf 1376421)) (node (lf 7583703087) (lf 0xfe06f835819c09e) (lf 3408241) (lf 7583703087)) (node (lf 5704851525) (lf 0x5b00f807003681a809802c) (lf 0x7803500e0054) (lf 5704851525))) (node (node (lf 0x11a00f0070036012) (lf 14966972615) (lf 17181958334) (lf 0x11a00f0070036012)) (node (lf 0x12801800a404c024) (lf 0x6f83741b609b) (lf 3227975) (lf 0x12801800a404c024)) (node (lf 20804255766) (lf 0x166037019c0c4026) (lf 3539321) (lf 20804255766)) (node (lf 15503794375) (lf 69826572574823) (lf 1884262) (lf 15503794375)))) (node (node (node (lf 1679533) (lf 0x7483641920c5) (lf 0x8083c41d20d1) (lf 0x7f03f00fc07c)) (node (lf 6375612447) (lf 51132995624981) (lf 3482023) (lf 6375612447)) (node (lf 4094042157) (lf 0x7e83741b60cd) (lf 3391835) (lf 4094042157)) (node (lf 8389107741) (lf 0xf007483981900a8) (lf 0x7c02600f0018) (lf 8389107741))) (node (node (lf 0x6a8274132095) (lf 1679437) (lf 0x8083e41d20b9) (lf 0x6a8274132095)) (node (lf 88521357631641) (lf 0x15602b814808c016) (lf 3326223) (lf 88521357631641)) (node (lf 3154468903) (lf 0x2bc07e02f816809c01e) (lf 3424615) (lf 3154468903)) (node (lf 0x7f02fc15c09e) (lf 15772237994) (lf 1638472) (lf 0x7f02fc15c09e))) (node (node (lf 0x118010006402c008) (lf 15906480325) (lf 0x8003f41d80dc) (lf 0x118010006402c008)) (node (lf 56627600613411) (lf 0x7c8364192099) (lf 3506485) (lf 56627600613411)) (node (lf 97318524526761) (lf 7181492323) (lf 3359091) (lf 97318524526761)) (node (lf 14295834821) (lf 0x7e83b41d60cd) (lf 0x6d03580b4056) (lf 14295834821))) (node (node (lf 1946378261) (lf 0x1500288138098048) (lf 0x8083fc1fa0f1) (lf 1946378261)) (node (lf 0x7482e41520a5) (lf 0x6f03701b609a) (lf 3342667) (lf 0x7482e41520a5)) (node (lf 16644513960) (lf 15571148966) (lf 3391869) (lf 16644513960)) (node (lf 14430101703) (lf 69826572574767) (lf 2064508) (lf 14430101703))))) (node (node (node (node (lf 0x8400a0030009) (lf 1646665) (lf 69826438291535) (lf 0x7e03980f8066)) (node (lf 6241624093) (lf 0x6883381980c8) (lf 0x8083f81f00f0) (lf 6241624093)) (node (lf 0x1d00b00548298148088) (lf 51133398294605) (lf 3375445) (lf 0x1d00b00548298148088)) (node (lf 1548459) (lf 0x7883a41ce0c9) (lf 3359103) (lf 1548459))) (node (node (lf 1695919) (lf 1663051) (lf 0x10007883b01a00b0) (lf 1695919)) (node (lf 6375858207) (lf 0x6e83641aa0c5) (lf 3227913) (lf 6375858207)) (node (lf 11611234469) (lf 0xdd06d035019809c) (lf 3318163) (lf 11611234469)) (node (lf 0x7e02f415809c) (lf 61030076801067) (lf 0x6b02a00ac028) (lf 0x7e02f415809c))) (node (node (lf 1677910035) (lf 6241787981) (lf 0x8003e41b00b8) (lf 1677910035)) (node (lf 6644097059) (lf 0x6c035c18c096) (lf 3408169) (lf 6644097059)) (node (lf 11879702695) (lf 0x7f837c1b609f) (lf 3457387) (lf 11879702695)) (node (lf 0xa000f0060020) (lf 8389501035) (lf 0x7e03200f8048) (lf 0xa000f0060020))) (node (node (lf 0x1700a004c8258128088) (lf 6375989319) (lf 69826438225983) (lf 0x1700a004c8258128088)) (node (lf 6912598055) (lf 52233044189259) (lf 3473719) (lf 6912598055)) (node (lf 0x7802c415c0ac) (lf 0xb201b00c4044) (lf 3539315) (lf 0x7802c415c0ac)) (node (lf 47834058006599) (lf 0xfc07803b41d40ac) (lf 0x7c03580f0056) (lf 47834058006599)))) (node (node (node (lf 11275534473) (lf 0x1480248118088008) (lf 1974385) (lf 0x7e03a80f806a)) (node (lf 10805813397) (lf 6107603027) (lf 3195139) (lf 10805813397)) (node (lf 0x12a01700b0056022) (lf 68725718556749) (lf 3490133) (lf 0x12a01700b0056022)) (node (lf 12819194011) (lf 0x74839c1920a9) (lf 3473791) (lf 12819194011))) (node (node (lf 5570207763) (lf 15772262603) (lf 3080313) (lf 5570207763)) (node (lf 10671579287) (lf 0x6e03601aa094) (lf 3260685) (lf 10671579287)) (node (lf 15906218149) (lf 1826911) (lf 3391845) (lf 15906218149)) (node (lf 1040447) (lf 0x2d406c035818809402a) (lf 0x7502a00d4028) (lf 1040447))) (node (node (lf 5838725143) (lf 14027432139) (lf 0xbe01f40d805c) (lf 5838725143)) (node (lf 3020234789) (lf 0x6c835c1aa099) (lf 3309867) (lf 3020234789)) (node (lf 12819226791) (lf 0xdf06d035819c09e) (lf 3285391) (lf 12819226791)) (node (lf 13557612740) (lf 7584194605) (lf 1736788) (lf 13557612740))) (node (node (lf 0x1b00b8050026412c088) (lf 14966989007) (lf 0x17e03f81b80bc03e) (lf 0x1b00b8050026412c088)) (node (lf 15436464295) (lf 0x2b405c02d814809401a) (lf 3522881) (lf 15436464295)) (node (lf 20669825044) (lf 1892455) (lf 3424633) (lf 20669825044)) (node (lf 0x14602b0138090047) (lf 69826572574827) (lf 0x7303680cc05a) (lf 0x14602b0138090047)))) (node (node (node (lf 0x86013005801c) (lf 0x7483441920c7) (lf 0x8083c41da0e9) (lf 0x7f03c00fc070)) (node (lf 14832607389) (lf 6107586579) (lf 3350935) (lf 14832607389)) (node (lf 0x7502b81580ab) (lf 0x6e836c1aa0cd) (lf 3424599) (lf 0x7502b81580ab)) (node (lf 499757) (lf 0x7c83a41920a9) (lf 1245208) (lf 499757))) (node (node (lf 1946361877) (lf 0x75836c19e0cb) (lf 3080313) (lf 1946361877)) (node (lf 14966579351) (lf 52232641470535) (lf 3211535) (lf 14966579351)) (node (lf 3288719399) (lf 69825364418639) (lf 3539301) (lf 3288719399)) (node (lf 8523341855) (lf 15839617194) (lf 0x7f02a00fc028) (lf 8523341855))) (node (node (lf 14362591383) (lf 14832771277) (lf 0x17c03e81b00b803c) (lf 14362591383)) (node (lf 1409189) (lf 0x7c83641aa0c9) (lf 3391797) (lf 1409189)) (node (lf 7583703085) (lf 843875) (lf 3441009) (lf 7583703085)) (node (lf 5704884293) (lf 0x7e83c41da0eb) (lf 0x7c03500f0054) (lf 5704884293))) (node (node (lf 14698127515) (lf 0xde068033c1940c6) (lf 0x8003fc1bc0be) (lf 14698127515)) (node (lf 0x1280148098048008) (lf 0x6e836c19609b) (lf 3457353) (lf 0x1280148098048008)) (node (lf 20804059158) (lf 0x166033818808c026) (lf 3187075) (lf 20804059158)) (node (lf 0x6b833c1920c7) (lf 62129856897103) (lf 1917034) (lf 0x6b833c1920c7)))) (node (node (node (lf 13691617436) (lf 0x7483641a20c9) (lf 0x8083c41d20b1) (lf 13691617436)) (node (lf 2080595991) (lf 46734814781461) (lf 3514795) (lf 2080595991)) (node (lf 7315267629) (lf 0x7e83741b609d) (lf 3490139) (lf 7315267629)) (node (lf 8389107757) (lf 0xf807483981900a8) (lf 0x7e02600f8018) (lf 8389107757))) (node (node (lf 10470228117) (lf 5436448843) (lf 0x8083e41b20b9) (lf 10470228117)) (node (lf 10805821596) (lf 0x15602f015c08c016) (lf 3375385) (lf 10805821596)) (node (lf 4228243495) (lf 0x6f836c1ae0cf) (lf 3457383) (lf 4228243495)) (node (lf 4228358193) (lf 1941613) (lf 0x7303200cc048) (lf 4228358193))) (node (node (lf 0x5c826412e095) (lf 15906611405) (lf 0x8003f41d80bc) (lf 0x5c826412e095)) (node (lf 56628003282983) (lf 0xd906b0350190098) (lf 3522869) (lf 56628003282983)) (node (lf 0x7882c415e0ad) (lf 6913024035) (lf 3391859) (lf 0x7882c415e0ad)) (node (lf 14295867589) (lf 0x7e83b41d60ad) (lf 1753174) (lf 14295867589))) (node (node (lf 2214830101) (lf 0x150038014409c04c) (lf 0x8083fc1f20f1) (lf 2214830101)) (node (lf 0x7482a414a089) (lf 0xde06e036c19409a) (lf 3178833) (lf 0x7482a414a089)) (node (lf 16644513944) (lf 0x74039c18c0a6) (lf 3416479) (lf 16644513944)) (node (lf 15503843527) (lf 69826438324327) (lf 2080894) (lf 15503843527))))) (node (node (node (node (lf 0x840120030009) (lf 44535120453701) (lf 69826438291503) (lf 0x7f03980fc066)) (node (lf 10537361557) (lf 0x78034419c0c8) (lf 0x8083f01f00f0) (lf 10537361557)) (node (lf 0x1d00b80548298148088) (lf 68725718605909) (lf 3391829) (lf 0x1d00b80548298148088)) (node (lf 1548443) (lf 0x7883a41ce0a9) (lf 3383707) (lf 1548443))) (node (node (lf 13825851550) (lf 0x14a02d013809804b) (lf 0x10007883a01a00b0) (lf 13825851550)) (node (lf 10805829787) (lf 0x6c835418a095) (lf 3178765) (lf 10805829787)) (node (lf 15906218155) (lf 0xfc06e83681a809c) (lf 3342687) (lf 15906218155)) (node (lf 1564735) (lf 0x2d406e03601ac0c404a) (lf 0x6d02a00b4028) (lf 1564735))) (node (node (lf 2080579607) (lf 6241755205) (lf 0x7c83a01b00b8) (lf 2080579607)) (node (lf 1351717) (lf 0x6f035c18c096) (lf 3457321) (lf 1351717)) (node (lf 12819243183) (lf 0x7f837c1ae0cf) (lf 3178861) (lf 12819243183)) (node (lf 1630405) (lf 7315742765) (lf 0x7f03200fc048) (lf 1630405))) (node (node (lf 0x1b00a004c8258128088) (lf 7449731143) (lf 0xbf01fc0dc05e) (lf 0x1b00a004c8258128088)) (node (lf 0x24c06601700a004e022) (lf 52232909905995) (lf 3522871) (lf 0x24c06601700a004e022)) (node (lf 0x7802c415c0a8) (lf 0xb201b00c4024) (lf 3252619) (lf 0x7802c415c0a8)) (node (lf 56630151028807) (lf 0xf007683a81980ac) (lf 0x7e03580f8056) (lf 56630151028807)))) (node (node (node (lf 13423018121) (lf 0x148028012408c008) (lf 62129856946257) (lf 0x7f03a80fc06a)) (node (lf 14832378013) (lf 5704933395) (lf 3219847) (lf 14832378013)) (node (lf 11745468587) (lf 68725718556701) (lf 3539285) (lf 11745468587)) (node (lf 1400987) (lf 0x7c83c41d20c9) (lf 3539327) (lf 1400987))) (node (node (lf 1812127763) (lf 0x75836c19a0cb) (lf 3080313) (lf 1812127763)) (node (lf 12819095707) (lf 0x6c0354188094) (lf 3293453) (lf 12819095707)) (node (lf 15906349229) (lf 69825364451415) (lf 3424613) (lf 15906349229)) (node (lf 8523341871) (lf 0x2d406e035818809402a) (lf 0x7802a00e0028) (lf 8523341871))) (node (node (lf 0x6b827c132097) (lf 14832738507) (lf 0xbe01f40d803c) (lf 0x6b827c132097)) (node (lf 335909) (lf 0x7c83641ae0c9) (lf 3326251) (lf 335909)) (node (lf 0xbe05802bc1540a6) (lf 0xfe06f83681ac09e) (lf 3309935) (lf 0xbe05802bc1540a6)) (node (lf 1613893) (lf 8389501005) (lf 0x7303500cc054) (lf 1613893))) (node (node (lf 0x1b00b80500264128088) (lf 13893198023) (lf 0x8083fc1be0bf) (lf 0x1b00b80500264128088)) (node (lf 1384489) (lf 0x2b405e02d814809401a) (lf 3547567) (lf 1384489)) (node (lf 0x9a00f0048014) (lf 61029808365639) (lf 3449251) (lf 0x9a00f0048014)) (node (lf 13893181639) (lf 62129856929871) (lf 0x7803680e005a) (lf 13893181639)))) (node (node (node (lf 1417373) (lf 0x6c832418e089) (lf 0x7883b41d20d1) (lf 0x7e03e00f8078)) (node (lf 0x1b80bc0500274134094) (lf 0x2a405a02b01500a6012) (lf 3416479) (lf 0x1b80bc0500274134094)) (node (lf 1417261) (lf 0x7e83741b60d5) (lf 3473751) (lf 1417261)) (node (lf 499741) (lf 0xf807803a41cc0c8) (lf 0x7302600cc018) (lf 499741))) (node (node (lf 5704458261) (lf 15772377291) (lf 3080313) (lf 5704458261)) (node (lf 14966841503) (lf 0x15602f015c0a4046) (lf 3244303) (lf 14966841503)) (node (lf 4228259887) (lf 69825364418591) (lf 3359079) (lf 4228259887)) (node (lf 17114325167) (lf 0x7603ac1940aa) (lf 0x6a03200a8048) (lf 17114325167))) (node (node (lf 1253401) (lf 15906513101) (lf 0x8083f41da0dd) (lf 1253401)) (node (lf 1368103) (lf 0x6c8354192099) (lf 3424565) (lf 1368103)) (node (lf 7583703081) (lf 876643) (lf 3457393) (lf 7583703081)) (node (lf 0x14402a0130090045) (lf 0x7883b41d60cd) (lf 0x7e03500f8054) (lf 0x14402a0130090045))) (node (node (lf 14698143899) (lf 62127843434569) (lf 17114579134) (lf 14698143899)) (node (lf 0x7482a414e0a5) (lf 0x6f836c19609b) (lf 3162443) (lf 0x7482a414e0a5)) (node (lf 0x7c82e4152099) (lf 0x74839c18e0a7) (lf 3219847) (lf 0x7c82e4152099)) (node (lf 0x73833c1920c7) (lf 62129856897071) (lf 1966192) (lf 0x73833c1920c7)))) (node (node (node (lf 0x87013805c01e) (lf 0x1d00d8068032418c0c4) (lf 0x10007883b01d00d0) (lf 0x87013805c01e)) (node (lf 6375596059) (lf 0x15402e01540a4044) (lf 3547567) (lf 6375596059)) (node (lf 4094009381) (lf 0x7e83741aa0cd) (lf 3277149) (lf 4094009381)) (node (lf 8389107741) (lf 0xf807803a41900a8) (lf 0x7f02600fc018) (lf 8389107741))) (node (node (lf 14228324501) (lf 5167996997) (lf 0x7c83a41b20b9) (lf 14228324501)) (node (lf 10805821592) (lf 0x2ac05e02b814808c016) (lf 3244315) (lf 10805821592)) (node (lf 7449468967) (lf 0x7f837c1b60d7) (lf 3359083) (lf 7449468967)) (node (lf 0xa000f8078030) (lf 7584194667) (lf 0x7503200d4048) (lf 0xa000f8078030))) (node (node (lf 0x6c82e4132097) (lf 0x1d80dc06803341940c4) (lf 0x8003f41b80bc) (lf 0x6c82e4132097)) (node (lf 6912548903) (lf 0xf806c8358190098) (lf 3359031) (lf 6912548903)) (node (lf 0x7882c415e0a9) (lf 7181459491) (lf 3424627) (lf 0x7882c415e0a9)) (node (lf 0x6a83341920c5) (lf 0x7e83c41da0cd) (lf 0x7303580cc056) (lf 0x6a83341920c5))) (node (node (lf 6241394717) (lf 0x78834419e0cd) (lf 0x8083f41f20f1) (lf 6241394717)) (node (lf 0x7482c4152089) (lf 0x6e036c19409a) (lf 3293521) (lf 0x7482c4152089)) (node (lf 1564861) (lf 0x74039c18c0a6) (lf 3441021) (lf 1564861)) (node (lf 15503909063) (lf 61030076833871) (lf 0x7503980d4066) (lf 15503909063))))) (node (node (node (node (lf 0x840120050009) (lf 40136939708425) (lf 0x5b80e006f035019809c02e) (lf 0x7803a80e006a)) (node (lf 12684861595) (lf 0x7803441980c8) (lf 3162371) (lf 12684861595)) (node (lf 0x1d00b805802a4148088) (lf 68725718605901) (lf 3424597) (lf 0x1d00b805802a4148088)) (node (lf 1564843) (lf 0x7c83a41ce0c9) (lf 3408255) (lf 1564843))) (node (node (lf 1543675923) (lf 0x14a035013809804b) (lf 811091) (lf 1543675923)) (node (lf 12819112095) (lf 0x6e835418a095) (lf 3195149) (lf 12819112095)) (node (lf 12685025453) (lf 0xfc06e836819809c) (lf 3514795) (lf 12685025453)) (node (lf 516143) (lf 0x2d406e03601ac0c402a) (lf 1376296) (lf 516143))) (node (node (lf 5838675991) (lf 7315497029) (lf 0x10007c83a01b00b8) (lf 5838675991)) (node (lf 303139) (lf 0x6c835c1aa0c9) (lf 3522857) (lf 303139)) (node (lf 11745452199) (lf 0x7f837c1ae09f) (lf 3309933) (lf 11745452199)) (node (lf 1663173) (lf 8389533805) (lf 0x6b03500ac054) (lf 1663173))) (node (node (lf 0x1b00b8050026412c094) (lf 7449862223) (lf 0xbf01fc0dc03e) (lf 0x1b00b8050026412c094)) (node (lf 0x7382bc1520a7) (lf 0x2b405e02e016c0a404a) (lf 3350935) (lf 0x7382bc1520a7)) (node (lf 20670021668) (lf 0xb20188088024) (lf 3375481) (lf 20670021668)) (node (lf 56630687899719) (lf 0xfc07803b41980ac) (lf 0x7f03580fc056) (lf 56630687899719)))) (node (node (node (lf 13423149193) (lf 0x74832418e0c5) (lf 0x17003881b80d8050) (lf 0x7c03c00f0070)) (node (lf 12684861589) (lf 6107619411) (lf 3227907) (lf 12684861589)) (node (lf 15772000427) (lf 0x2b805d02d015009801c) (lf 3359063) (lf 15772000427)) (node (lf 0x5f02f015409a) (lf 0x7c83c41d20a9) (lf 92369177608216) (lf 0x5f02f015409a))) (node (node (lf 1220629) (lf 14698537163) (lf 3080313) (lf 1220629)) (node (lf 14966579355) (lf 0x6e0354188094) (lf 3326221) (lf 14966579355)) (node (lf 0x1d80bc05802b41540a4) (lf 69825364451407) (lf 3457381) (lf 0x1d80bc05802b41540a4)) (node (lf 8523341855) (lf 0x7683ac1960ab) (lf 0x7c02a00f0028) (lf 8523341855))) (node (node (lf 10604445847) (lf 15906480331) (lf 0xbe01f40b803c) (lf 10604445847)) (node (lf 368677) (lf 0x6c835c192099) (lf 3309873) (lf 368677)) (node (lf 1450033) (lf 0xfe06f836819c09e) (lf 3375473) (lf 1450033)) (node (lf 5167980613) (lf 8389500973) (lf 0x7503500d4054) (lf 5167980613))) (node (node (lf 1269787) (lf 14966972619) (lf 17181958366) (lf 1269787)) (node (lf 26940786663461) (lf 0x6f83741b60cb) (lf 3227973) (lf 26940786663461)) (node (lf 20804255782) (lf 0x166037019c0c4046) (lf 3473785) (lf 20804255782)) (node (lf 14430052551) (lf 62129856929839) (lf 0x7e03680f805a) (lf 14430052551)))) (node (node (node (lf 1679517) (lf 0x7483441920c5) (lf 0x8083c41da0d1) (lf 0x7f03e00fc078)) (node (lf 4228128799) (lf 1744981) (lf 3449251) (lf 4228128799)) (node (lf 3020251173) (lf 0x6e836c1aa09d) (lf 3359067) (lf 3020251173)) (node (lf 1024061) (lf 0xf807803a41cc0a8) (lf 0x7502600d4018) (lf 1024061))) (node (node (lf 5704491029) (lf 0xea06d03381980cb) (lf 0x8083e41d20d9) (lf 5704491029)) (node (lf 0x1bc0be050027c134096) (lf 0x15602f015c0a4016) (lf 3293455) (lf 0x1bc0be050027c134096)) (node (lf 7449485359) (lf 0x2bc05f02d015809c01e) (lf 3408231) (lf 7449485359)) (node (lf 17114325151) (lf 0x7603ac1940aa) (lf 0x6b03200ac048) (lf 17114325151))) (node (node (lf 0xc805c02a009) (lf 14832738501) (lf 0x8083f41ba0bd) (lf 0xc805c02a009)) (node (lf 2751782947) (lf 0x7c83641aa099) (lf 3473717) (lf 2751782947)) (node (lf 0x26007001880b8058028) (lf 811043) (lf 3482023) (lf 0x26007001880b8058028)) (node (lf 13758963909) (lf 0x7883b41d60ad) (lf 0x7f03500fc054) (lf 13758963909))) (node (node (lf 0x6d027813809b) (lf 62127843418185) (lf 0x8083fc1fa0f9) (lf 0x6d027813809b)) (node (lf 0x7482a414e089) (lf 0x6f03701b60ca) (lf 3195211) (lf 0x7482a414e089)) (node (lf 12416516248) (lf 15571148998) (lf 3375485) (lf 12416516248)) (node (lf 0x73835c1920c7) (lf 69826572574799) (lf 2031736) (lf 0x73835c1920c7)))) (node (node (node (lf 1433759) (lf 0x1d00d00648318188088) (lf 0x10007883b01d00b0) (lf 1433759)) (node (lf 4228112407) (lf 0x15402e01540a4014) (lf 3383707) (lf 4228112407)) (node (lf 7315365933) (lf 0x7e83741aa09d) (lf 3342685) (lf 7315365933)) (node (lf 16980091053) (lf 1925227) (lf 0x6402a0090028) (lf 16980091053))) (node (node (lf 14228357269) (lf 7315497035) (lf 0x8003e41d00d8) (lf 14228357269)) (node (lf 10805805208) (lf 0x6f03601ae0c6) (lf 3211559) (lf 10805805208)) (node (lf 7449600047) (lf 0x6f836c1ae09f) (lf 3391851) (lf 7449600047)) (node (lf 0xa000f8078020) (lf 68727060930667) (lf 0x7803200e0048) (lf 0xa000f8078020))) (node (node (lf 0x6c826412a089) (lf 1695823) (lf 0x7e83b01b80bc) (lf 0x6c826412a089)) (node (lf 56628003266595) (lf 0xf806c8350190098) (lf 3408183) (lf 56628003266595)) (node (lf 0x7882c415a0a9) (lf 7315677221) (lf 3473779) (lf 0x7882c415a0a9)) (node (lf 0x6a03301900c5) (lf 0x7e83c41da0ad) (lf 0x7503580d4056) (lf 0x6a03301900c5))) (node (node (lf 4093878293) (lf 0x78834419e0c9) (lf 0x8083f81f80f8) (lf 4093878293)) (node (lf 0x1700b00548298148088) (lf 0x6f036c19409a) (lf 3342673) (lf 0x1700b00548298148088)) (node (lf 12819341483) (lf 15503769766) (lf 3473789) (lf 12819341483)) (node (lf 0x73835c19e0c7) (lf 69826438324303) (lf 0x7803980e0066) (lf 0x73835c19e0c7))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159a30dc1c70761 0x10a421685590b0a 0x187e24b857c8c3b 0x12cc00e46218896) (w 0x122c2ba84b28c47 0x38c312c001003a 0x8bc0e5462781c2 0x18ae0e885b88c53)) (q (w 0x1132316c1f7057d 0x18c61e3862f832e 0x8cc319c34105ed 0xf6c1ec801a8c6b) (w 0x18e62b3842a8c6f 0x18f6287863b893e 0x159c31fc58509b9 0x1292320c43102de))) (q (q (w 0x190e00984870ae6 0x191e01b86458002 0x2324c235076d 0x12240188487890e) (w 0x19361f483708c97 0x129e009848d094d 0x11dc23944b38966 0x19460d086368c9f)) (q (w 0x190a329c3190035 0x140a321c001019e 0xd040124655893e 0x172a32cc3430caf) (w 0x1954287462b8c56 0x196e06e816e8cab 0x14ba32ec04702e1 0x19861b1865f8932)))) (q (q (q (w 0x198e0db834708e9 0x138c332c5570a75 0x19a601a85928ccf 0x19ae02580490c4d) (w 0x14ac336c57b0ad1 0x19c623c846e8cdf 0x6dc339c1b50049 0x19de086818e8ceb)) (q (w 0x116233cc18505f1 0xfa42f8424f849e 0x19f623d846e8cf7 0x19fe1aa83c30749) (w 0x1a061aa83bd074d 0x2341c2c90581 0x93a245c48d0916 0xa2c214424f849a))) (q (q (w 0x1a161a98364891b 0x14d2343c1d106cd 0xdcc26886898b0a 0xb0a345c0dd02d6) (w 0x134a346c1f7059a 0x13c2336c4310cda 0x15b42c444f18aca 0xd9a348c5130d1f)) (q (w 0x7941b7469386a6 0x1a5e19e82c48d2b 0x1a662b5856d0aa5 0x160a34dc6890acd) (w 0x1a7e2b3869d8b0a 0xfc4350c43508ce 0x135e32f84d68d47 0x1362352c57b0a09))))) (q (q (q (q (w 0x142226cc50b0a4e 0x1a9e150852f0aae 0x10ba24dc49b0a15 0x15a4217450b8d3e) (w 0x136e24e84da8d3f 0xb02354c66d02cd 0x125429b46ab8656 0x1abe166843e8d5b)) (q (w 0x15a4358c57b0af1 0x10d435ac44f0d67 0x1ae611982fe8d6f 0x10a426885850ab1) (w 0x131624c84c48d77 0x160c24f854f0821 0x1afe11a82fc8d7b 0x119a360c3c70d09))) (q (q (w 0x15aa133c46904ce 0x7741544497892e 0x1b1634784668d87 0x14aa363c3df0035) (w 0x142c23246c98af6 0x134e2bd84d28d97 0x92366c381087d 0x7dc1bb46cf8296)) (q (w 0x1b4e1a2846e8da3 0x1b561a983f106e1 0xdba36bc35306e5 0x187c28346d986a6) (w 0x1b7630f84d48db7 0x14a21eec3dd0d8d 0x100c23246c78d3a 0x131e24e84c68dbf)))) (q (q (q (w 0x18e424f85350dad 0x7424984b88c73 0x148225cc5250927 0x79c1b745218ae6) (w 0x14a2370c3590a4b 0x161428746e38d12 0x144e2b685128dcb 0x11a2348c6910569)) (q (w 0x161429446e78356 0x1bae2be86308dd3 0x112c376c69d0aed 0x126429783668ddf) (w 0x6ac23344998a12 0x1bc635285688a5f 0x13ca379c0d502dd 0x142c23444f38aae))) (q (q (w 0x1bde24a869e8deb 0x10aa282c2a10a0a 0x7d41bb46f98cde 0xe9417284288df7) (w 0x15dc24f853d0ab2 0xc6c32942e588a2 0x179c16485d688a3 0x194e0fe83768a7b)) (q (w 0x117422d831f07b9 0x13d62b984f48dfb 0x101c25b85230a99 0x1bdc2bc4407803a) (w 0x14b237fc44b0def 0x1c0e1b187018c42 0x113a382c03502d1 0xf0c2254707832e)))))) (q (q (q (q (q (w 0x1c2e0f382b48e13 0x18ba243c489090d 0x15a4244c4950af2 0x7441b1470d8862) (w 0x1c4601a829e8e1f 0x18842b547138512 0x129625280128ad7 0x14ba1c5c38b06ed)) (q (w 0xf0c317471587f6 0xe9c11f82248e2f 0x12cc00e43ad875a 0x1c661de83628967) (w 0x1b14270471b86aa 0x116238ec1ab02de 0xf0c226471f88fa 0x1c8e06e83728e43))) (q (q (w 0xdc2392c1cf06c5 0x187c296472787f6 0xdba394c7210c3f 0x1274275472b87f6) (w 0x13ae1aa8364893b 0x15a424a852b06c9 0xa2414f4495885e 0x1cb6195846e8a57)) (q (w 0x1192397c31505ed 0x1b94268473187d6 0x1cd6144829c8e67 0x104239bc19102cd) (w 0x1ccc0b4473982aa 0x127c28782b68e67 0xada287c503008e 0x1b942b3473b808e)))) (q (q (q (w 0x1cfe066816a8e7b 0x74415a86550539 0x10a23a0c28903ce 0xdc22acc49f0ab2) (w 0x1b9a3a1c35301c2 0x1a1a24fc49f0b06 0x1d16066816709ae 0x16243a3c56d0a71)) (q (w 0x13862b684e08e93 0x6ac373816f0b12 0x1ab6356855a8e97 0x1d36215849f0acd) (w 0x13723a7c3bb06c5 0x33434244dd8dd2 0xfa41ac836e8dd3 0x1d4e37684648ea3))) (q (q (w 0x160c3aac5850a9d 0x10b41e3856a8b07 0x1d5e0c183b68ad7 0x8d4324818d05fd) (w 0x1d6e1df844a8eb3 0x14ee2ab853b06dd 0x1d760f382b50a2a 0x116a25ac4b50039)) (q (w 0xef4275475f8322 0x1d8e0f386d88ec3 0x1bc621586f10539 0x15722aac5570aa9) (w 0x1a3e21484650d1e 0x145231dc63b0a69 0x74410447658cca 0xd4c1e3870e8413))))) (q (q (q (q (w 0x7f402782c48ecf 0x1a860d586a08ed3 0x5c2272c4ed09c9 0x18b2276c57d09c2) (w 0x13b4383462d858e 0x1dae0bb844489db 0x162a3b6c0cd0d15 0x15b4296453b8a76)) (q (w 0xa7431085068a5b 0x15b4283462183a2 0x18861e386208a0f 0xa723b7c47708dd) (w 0x69423a44998932 0x1dce242846e8ee3 0xd8a3bac08f07b9 0x59a371c36f0dc6))) (q (q (w 0x19842af44d789ae 0x12c23bbc4290cc3 0x1ab41b744b18ae6 0x17f22b9c1e70852) (w 0xb12356c35306aa 0x135c37447798162 0xd1c23944d7819a 0x12323bdc0250cea)) (q (w 0xaaa246c1d10cc2 0x74424c46618592 0xd14012477d819a 0xd143384347868e) (w 0x1e060da84708eff 0x1dfe3bf847b0ef6 0x10a23c1c33d08dd 0x954141455b8ab6)))) (q (q (q (w 0x1e1623d843e84ab 0x1e1e18f831d0035 0x11a229cc6c50a71 0xaea0d9c1b3066a) (w 0x1b160f3842b0e7a 0x1a0e05880b50d05 0x4b4043824f0035 0xf923c4c2f905ee)) (q (w 0xf8a3c5c017002a 0x15421f0c3e10032 0xf8e208844d0d62 0x17223c6c35306e1) (w 0x8c40e545c9851e 0x14d63aa85348f1f 0x11d21f1c3c707c5 0xfec2324755867a))) (q (q (w 0x15ec2bc844c8f23 0x1e4e042803e8af3 0x111e1c982d9088d 0x1442277c56509dd) (w 0xefc22647958d62 0x1e6614782b48f2f 0x148c256479b865a 0x4f40b744ad8026)) (q (w 0x12c400e479d827e 0xf541eb801a8963 0x15e62bc85688f3f 0x135229fc57b0a7d) (w 0x1e860b384d58ada 0x150a2bcc579085d 0x8cc1d845438aae 0x1e8e102840e8aaf))))))) (q (q (q (q (q (q (w 0x68a2c1c58308cd 0x1e9604983290032 0x34a3d3c12102c5 0x5d422341238246) (w 0x1ea61f486e0888f 0x1232371c3530dc5 0x123c000448d86aa 0x62488000891f)) (q (w 0x4a248c4ab0025 0x12bc00944a98952 0x7625b801c8027 0x10a214ac5010529) (w 0x157421444ab8abe 0x12de2b08428895f 0x146a214c5630851 0x161428b45018a4e))) (q (q (w 0x14662bd85188a2f 0x12ba28dc57b0ab5 0x15d426444af8ada 0x13de2ba84f68993) (w 0x123a251c5650945 0x159414a448f8aca 0x12462a58490852b 0x227ec52309f9)) (q (w 0x148c00e40018a46 0x133627384cc803b 0x1e9a009c4e70025 0x32c34244e78282) (w 0xec409283b88197 0x149e1d883e70a47 0x149a2a5c6dd0899 0xeca293c1c703b6)))) (q (q (q (w 0x244154455b8242 0xc9c1544091855a 0x19ec2f9455d8122 0x158605980528abf) (w 0xd222b1c4130761 0xd421a4c34d0042 0xf0c303434d803e 0xd541b14565878e)) (q (w 0x1ab41e183628adb 0x15ee2b6860c8aeb 0x15ec2c2c3c30c19 0x19ee1ac87268af7) (w 0x72a142c26b0509 0xec2393c27104de 0x11c15d47a78f3e 0x1eb60e282c28f57))) (q (q (w 0x17ec2f4832d0bb5 0x1ec614782b68f5f 0x146a3d9c3530bb9 0x74c14e47b586a6) (w 0x1ee628d85868f6f 0x17c23ddc48f0979 0xe1c21f47bd8702 0x1f061c084408f7f)) (q (w 0x1a3e1ac83fb0d1d 0x12923e1c0930645 0x37433d44f589ea 0x32606481668f8b) (w 0x10fa3e3c3e90e71 0x4c2a447c98592 0xa4c247454987a2 0x1f3614684868f97))))) (q (q (q (q (w 0x5ac213829b06cd 0x17c41f885f48f9f 0xc0e18187b68fa3 0x116a3e9c35b0c49) (w 0x1e2422c47d58c6e 0x3341b4478988ba 0x1f6601b81688faf 0xada3edc289095d)) (q (w 0xb643df47dd8512 0xda60e883688f7f 0x4f609b813d01e1 0x3ca3efc2890bcd) (w 0x1625180d9000a 0x5c423480410d55 0x122a355c4df0b0e 0xfac2f947e1851a))) (q (q (w 0xfec2f947e38bea 0x1f9e2af85f48fcb 0x1b423f4c3570915 0x1a4436f47eb8706) (w 0xd4c3a247ed8666 0x1fc633284aa8fdf 0xa361468031053d 0xc3e18784910a39)) (q (w 0xa0a248c6ed08d1 0x374320424b8496 0x19061e7844c8a3b 0x1cfa065c3cf0195) (w 0x129a376c56909a6 0x1bb4216473f8492 0x1fce042803a8ddb 0xbf23fac0af05f9)))) (q (q (q (w 0xfac2fa47f78fe6 0x1fd63fa82f68ff3 0x1fee1d8845505ed 0xad2368c3870da1) (w 0xa3c28d47fd8512 0x200635886aa8fff 0x100c0f2853b0dbd 0x14ee36e816883cb)) (q (w 0xaaa36ec4d502d1 0xb1c15448038596 0x201e3f982ae900b 0x71c154480985f2) (w 0xd6c06c83709017 0xd6e1c0844481b3 0x20361b784270569 0x203e0e983c90fad))) (q (q (w 0x146a325c64b0949 0x74438d481186b2 0x205632f84aa9027 0x1c6c40bc6c70e61) (w 0x136626c82a09033 0xcda3b0c0cd0ec1 0x126c25b43378972 0x15dc28b82e6896f)) (q (w 0x145e14582e88973 0x201240dc32f08c9 0xd64326481d83ba 0x98c05186228c9b) (w 0x2086055804e903f 0x5bc02180450c4d 0x1042411c63f02e2 0x4ec09a86d50a6a)))))) (q (q (q (q (q (w 0x129a29ac3f1078e 0x14d440f80830232 0x15fc233844b089a 0xd8c294865f0d3a) (w 0x103c2088277040a 0x9de1f88353078e 0x14d436ac4a7103d 0x119c08e81cf0106)) (q (w 0x1a141b1844b089a 0x153c29686b10d3a 0xd4c1e385530aa2 0xd8a0e7c27707e2) (w 0x162c29685550f46 0xf1c0e784650b12 0x161a0e7c3f106a6 0x9e213bc3c70912))) (q (q (w 0x9e2244c2630482 0x197c2bf844b0486 0x12c427d848906c6 0x28c1a983c7081e) (w 0x98c0e784670a6a 0x73e1f8827708ca 0x914041811d0da9 0xd8c225844d0487)) (q (w 0x154429686b10d0a 0xd4c1e381cf0aa6 0x9dc233853508ca 0x6ec20841cf87e2) (w 0x1d1c3588553089a 0x119c0e7836f0a6e 0xf1c1a983f104ee 0x9de1ab851a839f)))) (q (q (q (w 0x190a0cdc19b0c81 0x20543b04489818e 0x1b242a844fb86aa 0x3343d045358e72) (w 0x304085454f832e 0x1a6421640c18272 0x65c26b4139881e 0x1676023859c89af)) (q (w 0x19062be852d06c5 0x6a321c07305f9 0x11640cf81a104b2 0x116234cc31508ba) (w 0x6843c3801b04b2 0x7a431246d5833e 0x13ae06784ea8f47 0xbf2412c0a90175))) (q (q (w 0x209417c482784de 0x1c42052c0bb014a 0x15da32ac73b0caa 0x74c32247118ab2) (w 0x1e8427481bc9053 0xd4399873a9057 0x152c0b447338512 0x20b60cb81688a97)) (q (w 0xa82322c3570c89 0x5d4221482f884e 0x1362419c2d11063 0x744343816b084e) (w 0x2bc0c744d9819a 0x33424a40af816a 0x20d60d5816e8d0f 0x119a41bc1110765))))) (q (q (q (q (w 0x59a3cec1b10f3a 0x14aa41cc0cf0326 0x14aa41dc08300fe 0x20ec0df807d00f6) (w 0x20f618a82ae80f7 0x112a41fc02900e1 0xffc2584841848a 0x2116074837e9087)) (q (w 0x143a423c3eb0d01 0x143e1458713065a 0x1c1a389c38f02ed 0x21260b484d50afa) (w 0x1c2a425c3890889 0x6543ec473d8e7a 0x6a402581708fb3 0x213e0cb81bc909b))) (q (q (w 0x1c1a428c32d0e95 0x214e182832d0922 0x59c0b780ef109d 0x163426a84e1093a) (w 0x3be0cb81ab0b12 0xdba42ac1110771 0x39c1be485784c6 0x3260c980c886fb)) (q (w 0x21661458305053d 0x20be0e8882f0e1d 0x11a242dc3010895 0x11d204bc0970132) (w 0xcb4234485d8682 0x21860d784b290bf 0x5b2431c3fb08cd 0x1362432c193019e)))) (q (q (q (w 0x18ba26cc1d10d4e 0xd426c46a78afa 0x31c0b548678512 0x36c09e837090d3) (w 0x12260e98488827b 0x1262435c19708a5 0xb54032486d86aa 0x21c616a803a90df)) (q (w 0x1192439c3550c39 0x2240c74875865a 0x10f407f48778126 0x23c01d48798206) (w 0x209e41382f890f7 0x21f6216866f0e35 0x188a43fc35f02cd 0x119c1338097026e))) (q (q (w 0x2206059804e826f 0x220e1c280e706f1 0x117422c81a107b9 0x96c049801a910b) (w 0x222616482a8910f 0x203634486e51019 0x1aa445c3bd0749 0x1ee442f488d80a6)) (q (w 0x137c32e488f851e 0x15fc31848918a36 0xa243ae48938cbe 0x22561e387028ebb) (w 0xd9239ec73d0855 0x19bc1b348978786 0x46c0de48998856 0x227611a82f69137)))))))) (q (q (q (q (q (q (q (w 0x15f244fc1ab0cb9 0x228e31788a18a9e 0x1b9a378c2890de1 0xc3422748a581de) (w 0x27c15b48a78332 0x1f40df409f88d2 0x22ae16582c09153 0x160e1f585830e71)) (q (w 0xd4c06e853906e1 0xf2c25245398356 0x22b60d784688e73 0x1e3208cc11902ad) (w 0x22be20284670276 0x55a458c51b0a21 0x4d60df81c3026a 0x920abc43d00c9))) (q (q (w 0xd6439541c38df6 0x1bee1aa888a887b 0xc8619080170649 0x13aa192c0850035) (w 0xe7c2ba44eb878a 0x68e04781a28aeb 0xca2395c7f10ea1 0xbfc17b808904ae)) (q (w 0x53c080488b838e 0x172c18285e89167 0x1b6636c85f0916b 0xca245bc35306c5) (w 0x1c4422548b9802a 0x22ee0f386e28e23 0x22f62be85130569 0x1b8a45fc3fb0a71)))) (q (q (q (w 0x230e0f388c187f6 0x1c22462c2230cfd 0x74437147538ea6 0x231e0f0843c8dc7) (w 0x58224fc49f0aed 0x127c22548c98242 0x225421386209197 0x9a4125462183a2)) (q (w 0x9a60ad84228497 0xbac173809d107d 0x20fe0f982be813b 0xde2466c3530e1d) (w 0x1d9415d48cf8712 0x1e323b2c1e70f52 0x59a235c46b0e92 0x136c0b780f10376))) (q (q (w 0x14a4299863f098e 0x3741a980cd06ce 0xb14167804e81e3 0x18dc1d941bb857e) (w 0x1d443338170898f 0x199e06e85f08a67 0x923d4c1ab0c25 0xd5444b48d18686)) (q (w 0x234e04682aa912f 0x6a46ac2cb0559 0x59a46bc3170626 0x23660678685023e) (w 0xd9c03f82470951 0x226a03fc16702d6 0x99c203411f823e 0x11e4442440788ce))))) (q (q (q (q (w 0x1bf40cf87869137 0x6a46dc4791136 0x237e0d088dd833e 0x2386169838d0f09) (w 0x1cfa471c2c9057d 0x1c1c08d813700fa 0x162442781bf0c5e 0x46e0cb84e90afa)) (q (w 0xbdc039822d0035 0x104c097413785f2 0x100442144e98836 0x210e11a83b08e7f) (w 0x109420e812902c1 0x23960fe837e909f 0x239e15680910075 0x14d241fc2c7107d))) (q (q (w 0x3a229ac761077a 0x1bdc31848e98296 0xa7414585d88def 0x19b40b448eb8e6a) (w 0xabc476c02f0cdb 0x23c60e382fc91df 0x1e32395c3590e55 0x334079463b8c76)) (q (w 0x23ce055805281e7 0x23d600d822d0f4d 0x208c2ac81b10fa5 0x178438d85de8363) (w 0x186440c860a8fa7 0xd5444c48238c22 0x23e621585f691ef 0x23ee1b1865f0ade)))) (q (q (q (w 0xd8a47ec1cf0be1 0x240623488ff8d8e 0x240e2ff81e70b7d 0x241630180f10b61) (w 0x181c2f089031181 0x23062b286130bfe 0x185c2d980cd1131 0x241e21586009207)) (q (w 0x11a42c4849711f1 0x10ac337857a91f3 0x17c2484c6170c32 0x242e34e85f310c6) (w 0x185443186c70ae9 0x16aa363c6090c02 0xd9c2ba890d819a 0x14b4488c6ad121f))) (q (q (w 0x244c2c484689227 0x86410782be922b 0x199e33385a6841f 0x245e2e882890bc1) (w 0x1a4035808b007d 0x246e38d860a9233 0xd8a48ec6c91221 0x246c308491f8aca)) (q (w 0x247e364891b923e 0x2262490c7d108cd 0xfac29c49238d5a 0x173c2e885cd0b42) (w 0x14a4344864c924b 0x1834309857b01ba 0x1a262d986190c0a 0x185c306887d0c25)))))) (q (q (q (q (q (w 0x182c1de8610924f 0x14b448d49298aca 0x1ab434484690b12 0x6dc012491b8656) (w 0x166c02387649257 0x182c30185e50c22 0x161426b47658b86 0x241448a85b30c0a)) (q (w 0x184c449857a89af 0x23fa302c5651202 0x182c3088469077a 0x135c1c786050c32) (w 0x94421144d78d5a 0x85c12881de8c0b 0x15ee2bd86189127 0x18422b2c5650899))) (q (q (w 0x15a238cc60b0e32 0x23fe2fb842b123e 0x2422480c28909f5 0x245619588f991f2) (w 0x247e0e3818905f9 0x2112337c66f0ae9 0xd54481492d8712 0x944141492f8c1a)) (q (w 0xfec3014217842e 0xf0c46149318c16 0x230e2e085e30c02 0x23e2499c6090c2a) (w 0x108c1ca4935839a 0xcac49a493788fe 0x24e61438272926b 0xb1415f82d11041)))) (q (q (q (w 0x180c3e285b09277 0x71c17b493d8c16 0x25063a48862927f 0x250e1da818b05f9) (w 0x1b24358844b0e31 0x179437886148e33 0x1ab438149458baa 0x174c39a85e28e07)) (q (w 0x197c24d856f0856 0x2254307449b8a62 0x71c17f45318c2a 0x1c624a3c0ad112b) (w 0xdfc35647199252 0x252e38185f89293 0xdfa4a6c2ef0761 0x253e05a833b0d9e))) (q (q (w 0x25460c3817d025d 0x15a24a9c33d057d 0x11c276491d923a 0x255e08783b292ab) (w 0x5960da816512a1 0x19762f2865d0b35 0x251a48ec91d0859 0xd041394947816a)) (q (w 0x25660da81b7004a 0x186c48ac1a51229 0x7144498959039a 0x9cc012495b838e) (w 0x256e4ad888a92bb 0x18242d788bf0c01 0x4bc06289230c2e 0x25640dc8149028a))))) (q (q (q (q (w 0x71c0e68947033e 0xe441c18893038a 0x247c228825703be 0x43c1db492392b6) (w 0x256c228892312bf 0x11ba491c1c7123e 0x2564012841904d6 0x62417f4959836a)) (q (w 0x251c4ac893512b7 0xc540e281c7034a 0x235c4af8923123e 0x248e0e3891f1246) (w 0x245432bc1b50cad 0x18241aa8530922b 0x73448a895a8a63 0x183a48ac947038e))) (q (q (w 0x1f4c37886090e36 0x1c6c2e747d38936 0x1c6e24d87d30ba2 0x120c22d47d392a6) (w 0x24543e98451033e 0x248c0e28301039a 0x247c12b81df0432 0x1ac422585f88fa7)) (q (w 0x14c448ac42b0ad2 0x1f4c18a85319252 0x247c18081cd1246 0x51409747d38c36) (w 0x195c13941498292 0x24d632b895a9247 0x6c039891b05fd 0x52248dc1a508a2)))) (q (q (q (w 0x25660cf81b901a2 0x1c0c38c85371279 0x256434489290d5a 0xe1c49a891b0602) (w 0x7340ef838d0726 0x71c3e9891f04ae 0x19f2344c61b128e 0x3444a847038cae)) (q (w 0x1c0c0dc838f028a 0x247c34488d7128e 0xcac17f47038fa6 0x6940a484d70302) (w 0x52407c84428293 0x52c1bf84810732 0x3e4496894a81f3 0x7643818929126a))) (q (q (w 0x1a24151831511ae 0x1f4c48f8301039a 0x186c4a381c5038e 0x17fc1fd860681f3) (w 0xfc41f585fc8293 0x79c31c41498292 0x170c30186150bca 0x15ec30f87088303)) (q (w 0x17ca2bdc60d0c32 0x1c2c2e145ff8aea 0x11d2303c5e50c06 0x1214238468981f2) (w 0x1f4e35688fa8e07 0x15a4364856d0be5 0x24a40e685f70856 0x246e073837e91f7))))))) (q (q (q (q (q (q (w 0xdfc1d981470049 0x247e23a85570686 0x16d2437c0bb10dd 0x24d62e685c70e16) (w 0x1c8a49ec0470b25 0x1cec2ca494783ce 0x5ec07f45958bba 0xe4155473b801a)) (q (w 0x1f7e3ef85d69297 0x17cc4acc3fb0be1 0x25862b3869d08ca 0x178c1fd83590eb9) (w 0x10ac30485c10ba6 0x14923aec961120e 0x179234dc3fb0d36 0xafa378c5d50de2))) (q (q (w 0x11ec23848c7918e 0x14e61f88538920f 0x17ec2fc88fd1181 0xd36011834c9183) (w 0x173a363c1ab0d8d 0x23f62e685a1117e 0x17742d188bf0bbd 0x12ce45784b292c3)) (q (w 0x15d244cc8990bed 0x1f1c30547298e52 0x15942d886030c22 0x197c364857f0aa2) (w 0x1546356892906c6 0x170c21583590d35 0x186430185e50c16 0x65c3cb45658c2a)))) (q (q (q (w 0x1e5e06685b08d37 0x16ca07ac0f50299 0x9c41bf47c781e2 0x1cc41f586bc92c7) (w 0x16ac06686a88d7b 0xf0c3cb49658c12 0x1b2447bc8f70ada 0x117a4b3c42b0ad2)) (q (w 0x1d742fd4969833e 0x18523aec32b0676 0x11924b5c6090e52 0x1e5c1b3496d8292) (w 0x15a436486ad121e 0x1ca430c490f885a 0xf0c2f947298c1a 0x15a436485fe92df))) (q (q (w 0x230c30449718856 0x230e484856512e2 0x3342d483fb0b55 0x1b2435686cb06ce) (w 0x1e024b8c42d0ad2 0x61417e497388f6 0x434302801a92eb 0x1ca40d588f88c0b)) (q (w 0x23e613584228e53 0x3d608680f5025d 0x6a0aec15d0845 0x1d7447c81db02be) (w 0x9410b815c8ebb 0xec4039839b0eba 0x5760e382fd0fea 0xe44497890f0d8d))))) (q (q (q (q (w 0x71c1d881cd02ba 0x94074896282bb 0x56c302812e8d8f 0x50c1bf46058d8e) (w 0x1b1c487c4230ebb 0x714302801b04a2 0x1cc1c2818501a2 0x5740e387f505fa)) (q (w 0x946144870a82bb 0x18f42e785fd0bbe 0x23dc2f946058b7a 0x18f621585690d92) (w 0x572497c1cd0bee 0x205c2b6415d88fe 0x23ea40bc6090c1e 0x5760e383b102ba))) (q (q (w 0x6c0ac818501e9 0x25de0ec81db0736 0x4340ad8185025d 0x19bc30249798036) (w 0x181a302c5f70856 0x10ac14485670dca 0x181430a85e50baa 0x2264062897903ae)) (q (w 0xcac0e686ad12ee 0x13a606884e883af 0x1cc0ed801b030a 0xe1423881c705fa) (w 0xd540cb87448c0b 0x18242e085d30b5e 0x51c302863d0c2a 0x75c1c1838506fe)))) (q (q (q (w 0x940e280f9039a 0x57419e87f50682 0x71c17e80730762 0x5760e383b111f6) (w 0x75e22f81db11b9 0x182430783bd102d 0x5740c2845e8c0b 0xdfa0aec1c705fa)) (q (w 0x18f60898607828e 0xcfc10b890f0049 0xbda337c1c50676 0x1b9a0aec1c702ba) (w 0x1d1648289130b12 0xd0440bc9730049 0x17ec0d584d69133 0xec41c0832b039a))) (q (q (w 0x5740e387f51132 0x165a26bc15d0e3e 0x16ac2ef85cf10ce 0x1f5c2d545978b7a) (w 0x1d74097471f8ada 0x4341cc818501a2 0x2266296871e8ebb 0x15f247dc9290b12)) (q (w 0x23ec37348999132 0x17e444c862e91f7 0x18ba44cc1cd1252 0x17e435689290c82) (w 0x5740e688990712 0x5760e384d70762 0x135e19d833f0049 0xbda44cc97508bd)))))) (q (q (q (q (q (w 0x5760e3889902ba 0x48449b8385125d 0x235c0ec861b031e 0x57418a80f905e2) (w 0x11fc47c412184d6 0x235c1a88121024e 0xe6a090c15d062a 0x7c4618385108a)) (q (w 0x186c0e281cd0242 0x4860ae831503b2 0x18542d788a10e41 0x602450c96512ce) (w 0xe144b5842b0d6a 0x63c06a81911142 0x19640ad810d029a 0x186c18081cd0242))) (q (q (w 0xbc446b831503b2 0x19ba090c0f902ba 0x63c0c8872908fe 0x4844a984d7021a) (w 0x186c0e2832b039a 0xbc446b83150546 0x1812090c0f902ba 0x24a448488230dfe)) (q (w 0x181648d86588303 0xe541ce832b0302 0x71418081cd0242 0x57418a81d90c36) (w 0x251424d89108243 0x7340ef83830722 0x95c090861b0602 0xfec3a9449b82ba)))) (q (q (q (w 0x241448e86090c02 0x15ec1c183910602 0x73424d833d03be 0x48430d832b0602) (w 0x17ca24dc15d04ae 0x10ac2b486b10eb6 0x19be2fb86f10bea 0x126c337833d0301)) (q (w 0x5741958301039a 0x16ba0c0c1210c36 0x240c4b8860101e2 0x77c1c183910d5a) (w 0x9224dc32b039a 0xd0c23c821704d2 0x5740c084510682 0x186c12b849a842f))) (q (q (w 0x85e10b815d0242 0x135c134c19f0ced 0xc040e6871a8937 0x57409082170c36) (w 0x60424d84508243 0x48407c815d05e2 0xc043a2857a8243 0xe040e6861b0656)) (q (w 0xe340ef8315071e 0x241c0ae812104ae 0x161a0c0c12101f2 0x1d4a10bc96d0e32) (w 0x17e42fd85f30292 0x60419583010c36 0x43c324449b82ba 0x24b424d45af91ae))))) (q (q (q (q (w 0x126e1a681c50242 0xa24347890d0931 0x17c43e3892512c2 0xe1c4a686ad0656) (w 0x126c18a81df0726 0x57412b8301039a 0x114a24dc1810242 0x24a435687650c82)) (q (w 0x19040ba80668c83 0x4340c78191104a 0xcac0e68399004a 0xc044af81d90ac2) (w 0xd0407c82f105de 0xc5c15181210686 0x126c0ae88d7054e 0x114c2fc43998302))) (q (q (w 0x64438f865f0afe 0xdfc0a38929031e 0xe641c4891f004a 0x5741788301039a) (w 0xd0c07c81210302 0xe6624d8341038a 0x15462a881971209 0x77c1c983870762)) (q (w 0xbbc12b81cd0732 0xe66090818102ba 0x15862d085350b9d 0x190639a8289096d) (w 0xe64337c47708e1 0xe6609080f90936 0x17ec356832b042d 0xe2447d857a842f)))) (q (q (q (w 0xc040e683b1042e 0xcf40c082ef0656 0x57418a81210732 0x57412b81de842f) (w 0x9a42284217842e 0xe1c01283b10aa2 0xcec19f82170726 0x3e40e681810732)) (q (w 0x4840ae82f105de 0x6061c681de8243 0x112a10bc38703bd 0x15a4358833b92de) (w 0x159449983998856 0x7340ec861b0af6 0x126e0ae83150602 0xafa2a8c10d12b9))) (q (q (w 0xa8c090849b038a 0x484344449b82ba 0x15f419d449b8936 0x73430d89051226) (w 0x5741c783150602 0x76446045658936 0x159418a81cd0b5e 0x4840ae81c511c6)) (q (w 0x48407c84750936 0x159606e85a08937 0x126c2bdc1211115 0x116c2a884e88cef) (w 0x77c44981c50722 0xbfc03a8451033e 0x57412b81210cee 0x3d2274c49b038e))))))))) (q (q (q (q (q (q (q (q (w 0xe5c139802502b2 0x3e40cf807509d2 0xbfc2288893038a 0x71c0ae81210cee) (w 0x19044b043978936 0x1ab42f887c7124a 0x114418081cd12be 0x60433b8393038e)) (q (w 0x95c0ef8397041e 0x193c090849b02ba 0x48407c8677072e 0x23dc383860a81f3) (w 0x10ac2b486c90d62 0x73430d83850bee 0x60607c815d0602 0x7340c0895f0a61))) (q (q (w 0x15ec0ae88d70602 0x60417988948303 0x1c6a0c0c15d0242 0x257c10c8383057e) (w 0x7340e281c703be 0x3e409082570602 0x5740c0831508a2 0x9403a82fe8303)) (q (w 0xe043ae892c841f 0xbfc46b81c50712 0x85c1c381c70242 0x3e40c0815d04ae) (w 0x180421e86088243 0x16c428e861482bb 0x46c30541818c06 0xe5e00c88b88433)))) (q (q (q (w 0xaa224dc22f0049 0x235c274c2af10e2 0x1cc114801a8a3b 0x72a298c2f905ee) (w 0x1bbc233455183de 0x19061a0846e8af7 0xbe2327c22f0c65 0x6ac30b467791ae)) (q (w 0x834120827a8d13 0x26402c420b8416 0x13fc10540598142 0x235c403420b8926) (w 0x22417f42418cee 0x13fe2a1858a84f7 0x1c2418088c505ed 0xc3a347c53f0d62))) (q (q (w 0x1f8428d46b58106 0xabc16a87f28ddf 0x1bbc40f46f18552 0x1a742b486cb08ce) (w 0x199406c836f0ace 0x131409e842d0ade 0x334216856f0cca 0x25c0ca81be81b3)) (q (w 0x15142a384b1095a 0xf422a3c11f07a2 0xf46258854511b2 0x100c1e881af0a8d) (w 0x159c34e84d301b2 0x131409e8571093a 0x1a1c123856f0cca 0x10b42b486c906ce))))) (q (q (q (q (w 0xacc0f540d9819a 0x12d4278851b04c6 0x28c13180db027b 0x199434e843d10c6) (w 0x1b2c2b4856f0ace 0x80c1fd842d0c76 0x90c43141eb8d5a 0x1c24390843d115e)) (q (w 0x199434e88970aea 0x15bc2b386c90d62 0x28c09e42438ad2 0x10f44318263035a) (w 0x15bc2b386650d3a 0x89209ec42d0ad2 0x474041826109ea 0x15d4390867f048a))) (q (q (w 0x16242968753112e 0x11942c3853f0d62 0xe6c0f585a68567 0xf341b141eb8be2) (w 0x20ec22743d183a6 0xcd431184a7061a 0x7ae0f585f2861b 0x3e2278c8a710c1)) (q (w 0x97207cc1cd0e9e 0x114409b44f5845a 0x98c18683368a8b 0x1a9423180a306de) (w 0x15bc33288af0d62 0x1b241e885670d3a 0x22da051c3530ad2 0x1ac436483cd1082)))) (q (q (q (w 0x664454844e8a8f 0x15c424e85690d62 0x18ee12483628aeb 0x36e06d84050f19) (w 0x19fe2258301026d 0x53c21183bb07ae 0x99c31180990382 0xb8445384a70146)) (q (w 0x159c34e86b10656 0x199406d8571093a 0x1b2406585470ade 0xafc2ed40998ad2) (w 0x99c109821b061a 0xb842e580a30132 0x1a7435886a50656 0x15bc33280db0ace))) (q (q (w 0x15a436480cb0a8e 0x7ac1cd847f0bf2 0x2662f885a70856 0xd4c224839f01b1) (w 0x17c42d385cb0816 0x13c204cc1eb0132 0x364051c6b10a8e 0x1a741cf86df08d2)) (q (w 0x36c1a985690ace 0x36206dc56f0cca 0x1b241cf80db0196 0x10b420583530ad2) (w 0x169c04c81eb0b96 0x16bc44e40998be2 0x3660f580990656 0x1be41a980f9055d)))))) (q (q (q (q (q (w 0xf5c46b8677064a 0x7ac04c832b01b2 0x774189825c81b3 0x36e1ea822d0502) (w 0x26406d80d90be1 0x5b206cc39b03d6 0x66422780cd0102 0x1b242a380cb094e)) (q (w 0x188c2fc84d30d62 0x101434e8469035e 0x1b2c2b485670806 0x364065c5a7085a) (w 0x5b401782ae81f3 0x15a426985af032e 0x16a430180cd085a 0x7ac04c812101f2))) (q (q (w 0x16a4451860281f3 0x36407c83bb0196 0xabc04788dc8197 0xc541e9812108be) (w 0x7ac04c80db0196 0x8d42a840998736 0x36646b81368197 0x13c204cc0990bed)) (q (w 0x44401240db835a 0x11943a4815c81f3 0x180430483fb0566 0x53e1958758826f) (w 0x180c2e188cd0ba9 0x5741dd867e82bb 0x10ac2b486c90d62 0x53c1dd83d701b2)))) (q (q (q (w 0x53e19580990722 0x1e9a0aec2350a45 0x71c15741eb846a 0x17c412185f28427) (w 0xd9210dc14f0856 0xeb406083c5022e 0x98c40f84c909ee 0x19ec21e88630276)) (q (w 0x1b2429f86650d3a 0x45e2b4856f0ace 0x180c30589310856 0x53c35682e10436) (w 0x22ac39d413b8bee 0x2641c885b8829f 0x11a41e780a28133 0x199434e870f115e))) (q (q (w 0x15a42b785670d92 0x172c1a981e50856 0x17e42f8813b0132 0x79c3d540998bee) (w 0x1cc18b82fc8147 0x26604c823503d6 0x79628587e508c9 0x7ae04c813b0be2)) (q (w 0x185203ec07d0269 0x4ec04c81eb026e 0xf4c3ac409985c2 0xbbc4af41358132) (w 0x117a09bc3d308a2 0xf4c09dc3b30306 0x26604c8135026e 0x10ac2f983fb022d))))) (q (q (q (q (w 0x79404c86ad05c2 0x2662fb85f10132 0x1b2426987cf0a35 0x21c47882ae822f) (w 0x1bf422c83dd0eea 0x45c29b4087862a 0x4d61a980cd0f8a 0x17ea09bc1410845)) (q (w 0xff433540998132 0x17840e785e483cb 0x17e40e785f483d7 0xc4210dc0990be2) (w 0x162121c0130a3e 0x14842508339000e 0x17ea003c4a5094e 0x148c06c40598436))) (q (q (w 0x4f609e87908437 0x164241831b0fa9 0x164228819f0132 0x99e31b845e84c7) (w 0x16404c848308b9 0x194422c428184c6 0x98c02c80990906 0xef42f940598502)) (q (w 0x1a7409e85f284c7 0xaa209ec42f0ace 0x80c09e428185aa 0x2641ca80590d5a) (w 0x3aa02cc5f70be2 0x237c22d4099828e 0x12241b1413d8632 0x194422e42b38d0a)))) (q (q (q (w 0xc4631b831b061b 0x1222159c3530565 0x1642fd43258062 0x1e34099841080b3) (w 0x4ce332855507ea 0x24aa19cc6410049 0x1e041c8c4710c82 0x250c20c8470872b)) (q (w 0x48400d822d09ea 0x11d435c8674845b 0xbbc2b1439b80b2 0xeb600d80730736) (w 0xe541d6801711e9 0x3e41d943ad80b2 0xe6c1a1834101f3 0xeb4116807300b2))) (q (q (w 0x11c2116c95700b2 0x104c1ca439b8ce6 0x17e2116c059045a 0xa4431343ad8e12) (w 0xeb42f943c58a36 0xf560cb8964875b 0x10ac2b486b10e2d 0x10662f985f9080b)) (q (w 0x8b602c8479045a 0xe6a244c05908de 0x1224250c3430682 0x1662fb8059045a) (w 0x86a116c79f0aad 0x9ec31a421b8466 0x22da116c233045a 0x1aa13dc57d0a5a))))))) (q (q (q (q (q (q (w 0x254a035c0a70162 0x91431d448983e6 0x13d61b785f089e3 0xf8a27bc78b08bd) (w 0xc920a8c15107ea 0x1fc43914325806e 0xa84040824287c7 0x1f6a121c6a50e6a)) (q (w 0xf24121451f86a6 0x1d8c45d85370796 0x1712121c28903a2 0x17ea290c5d703a2) (w 0x1a2a291c5f5039e 0xf9a2b1c0cd006a 0x72449d45af84b6 0x1baa313c2f905ee))) (q (q (w 0x14e42d3454f8a9e 0xef42c146358bf6 0x18ee40985b88b07 0x17142d987df0ef9) (w 0x12de25b829c8b67 0x19ce2dc82430bb5 0x19de221806305b5 0x17ca25bc1d1096d)) (q (w 0x172c2fd85a7026a 0x169c45f85f2826b 0xd4c25b467b8bf6 0x164c1a98562896f) (w 0x11122b1c5cb0b4e 0x1ae6168867f82ea 0xd436ec6dd0235 0x1bbe257811a8dd7)))) (q (q (q (w 0x148e2fc85230be1 0x1a2e2d887970d15 0x121a37cc1750881 0x4d42f846ff8522) (w 0x49e093841e826b 0xc6c22883dd08b6 0x172c14485da8e33 0x1c7e16884448e37)) (q (w 0xb12390c7db0bb5 0x1ab428d47298392 0xfd406f83708e6b 0x129c2528623090e) (w 0xdc6096888681bf 0xaa211ec23d0449 0x2d432b4487862a 0x8b61a0822c894f))) (q (q (w 0x1fb232bc3150de1 0x6dc49146f183d2 0x1d160fe894e8e77 0x21ba3a4c3db12bd) (w 0x8bc39d474f8012 0x1bae0cb86ea8e77 0x33e1e580cf0d09 0x1e12146c28d0565)) (q (w 0x1be2159c38d05b2 0x5a21e5c47d071e 0x95420f42998532 0x50c0754255884a) (w 0x11ca082c107020a 0x234423d89731256 0x10964b9847b0c82 0x18ba342c68f0b0d))))) (q (q (q (q (w 0xc940b344918922 0xd4c0d586ee8d1f 0x10942fd85f10512 0x1bbe2fc85db0b96) (w 0xc6c46f83dd08b5 0x1be623e88850632 0xfcc25a46ef8dde 0xa443d1848f06de)) (q (w 0x1d1c270884d095e 0xdbe1cb85ae8523 0x14b436080c70521 0x18c40a8c1510afa) (w 0xa460cb83530b8e 0xe5c2d7818b0769 0x2174119863305fe 0x8d41dc418b8682))) (q (q (w 0x17423adc1110ea7 0x83a148c5cd0522 0xe4c33f475d846a 0xd4c390467f85b2) (w 0x7c1a1875c8e43 0xf1c39086a68ecb 0x1bbc14885f10bea 0x4f422c42918bf2)) (q (w 0x1f6400387dc827b 0x14440e981e9019e 0x1cac29484d10976 0x11c2ac851b0eee) (w 0xa2407684470b26 0x13ec2d340078bb6 0xa241218673000e 0x176c2fa855f0be6)))) (q (q (q (w 0x11dc23084490be2 0x1bbc17085cb0d5a 0x11dc09e83110776 0x6ac49040078522) (w 0x1c2fd851f0b12 0x176c2f885cb0dde 0xd0c0db8472800f 0x90e370860a819f)) (q (w 0xae2148c7191109 0xbcc0c742b98092 0x17c431a85f48977 0x14a60a486d88a3f) (w 0xca22afc67b0be1 0x12ec4af463580e6 0x18dc22a86428977 0x4f2321c2351086))) (q (q (w 0x148c32183118622 0x19ce0e482f68c87 0x208417f46a7857e 0x1b6615f82c10392) (w 0x226422f822911bd 0x5640c480f48dc3 0x114446f845505fe 0x7e402680250632)) (q (w 0xafc16086a70392 0x14fc1d285f281eb 0x1bbe0a4896d0b0e 0x5644a880fb00d9) (w 0xbc401f80bb04d2 0x5d4370831b08a2 0x3dc0c4814c81f7 0x1b417e810901fa)))))) (q (q (q (q (q (w 0xfc0528223074e 0x1e2c22a86ef0be6 0x161c29f80fb0776 0xcac19f84d712da) (w 0x1c7c41886ad01ea 0x3d60a4800702ea 0x3ee22f825d11bd 0x138412ec1ab02e1)) (q (w 0x1c664b686ef8b12 0x147c32180f50bf5 0x10f64a0843c81eb 0x14a22b0c5610ba1) (w 0x17ec4b685890e8e 0xcfc02782c303c2 0x1c07a86d90656 0xc6414340f58c86))) (q (q (w 0x21e2294c2f704e6 0x63c09184e701d6 0xb14027801f0162 0xb44166800d1276) (w 0x17cc0d5843c81d7 0x78407544e78be2 0x189c18c84e711be 0x18ec2fa40eb800e)) (q (w 0x14b4273c5f30b96 0x3ac195896d0b12 0x17ec28f8007059a 0x3ae291864301ea) (w 0x17e407ac69b0be5 0x22fc2d8451f8bea 0x1baa2e8c60b0c06 0x172c2fc85930356)))) (q (q (q (w 0x40e06281028c77 0x412148c47d0521 0x1ae431d410581a6 0xa461c78291000e) (w 0x134c28d8299089d 0x65c0d586ab0d62 0x17ec14880ea8533 0xc4623e83108523)) (q (w 0x17542e181d11209 0xbfc03988f48c87 0x189c15f83970392 0x169a34dc00705a2) (w 0x190c34d832b114a 0x190e07583110522 0x3ac32183110c75 0x17cc1ac82988623))) (q (q (w 0x1c2e882d10be2 0xa4407586f90622 0x18ec188829111fa 0xc462fd80eb0df2) (w 0x135a065c88b0195 0x1be4065823510aa 0x4d4003831101d6 0xe3c35c40cb8522)) (q (w 0x4d60fc895281d7 0x1d52148c33d0edd 0x32c3318025036a 0x6243aa4311800e) (w 0x13c39485d185fe 0x16f231dc33d0d72 0x1b8a299c5bf0a66 0x1752299c5330fce))))) (q (q (q (q (w 0x13b430145bf89da 0x1d540d285bf0a66 0x254c16081e10082 0x10dc3c142c1867a) (w 0x1c0658311026a 0x7842b185f0826b 0xb04168804f0d2e 0x4d431d89290602)) (q (w 0x198c18886270316 0x1c065833d0522 0x1c065833d0cfa 0xb340f78952826b) (w 0x1e00380cb026a 0x32e00f80210eb9 0x34a09ac1eb0bb9 0x219c2cd40d38256))) (q (q (w 0x17942ea85c30b62 0x7ae084814c8317 0x18442d885830c15 0xd641d341ef8c32) (w 0xb06136821c8523 0xbdc188c1c906ed 0x1d62299c38909db 0x98c2fa45638c6e)) (q (w 0xa240e8886c84c7 0x172c2ed85b90be6 0x56408080c50b07 0x1c1c4820f01ce) (w 0x3408185828203 0x404073815902ea 0x11442b18311041e 0xe2429983010636)))) (q (q (q (w 0xf6c22f4101800e 0x12ea081c5450cf2 0x114418d8637021e 0x83a25dc31911be) (w 0x7c4188837b01ce 0x40608080070712 0x17d42ed89010b4d 0x17ea299c5610b2e)) (q (w 0x14ce29985970ff2 0x23cc21c803f00d2 0xbe4276843700e6 0x40400780070f12) (w 0xe1c27640698206 0x17ea034c00700d2 0xd542d941038e3a 0x158e3f185fa8ac3))) (q (q (w 0x1c1bc80d50206 0x160e03484bb0207 0x72c17982691259 0x19429942f388a2) (w 0x534094845b086e 0x7c08688f30176 0xdd40e4820f05fe 0x3c0ef858305e6)) (q (w 0xc6408088df007e 0x12ec00384510636 0x7c41bb403f80d2 0xfc080c38700d3) (w 0xe241be403f800e 0x14cc0ab86768253 0x94094800f06ee 0x29403a88f30f26)))))))) (q (q (q (q (q (q (q (w 0x1c29882f9002a 0x19cc01f889d0902 0x172a052c0070202 0x17e42fa85b90c42) (w 0xfe01f80a50602 0xfa052c0cb01f1 0x16f201fc0070202 0x126c29440f986d2)) (q (w 0x1c011802103f6 0x126c44581ca8253 0x7ec09480230042 0x70a094c03f000e) (w 0x840038129070e 0x24ea01fc03f0046 0x55e17c812983fa 0x7f444a82f306ed))) (q (q (w 0x1c01f81570252 0xca431e88768253 0xe5c0fe81cb049a 0x55c1b780a503bf) (w 0x1c01f81291116 0x2942ab81de814b 0x55c094836f1116 0x18a201fc007007e)) (q (w 0x1e940c740a583f6 0x55e1c083768253 0x94c21041df800e 0xde4194814304b6) (w 0x72410782ff00e6 0x1c1c084ed03be 0x2fc05b41df8df2 0x7ec1bb420f80a2)))) (q (q (q (w 0x1c1c081df05e7 0xc4417f403f807e 0x52c1bf41df8312 0x62417f81c9125a) (w 0x13fc233414b83be 0x52c00341df874a 0x1b3c1bc403f807e 0xd541f581de8297)) (q (w 0x18640d581ee83bf 0x3e644b80f883df 0xc6e08783d70765 0xca62eb85610c19) (w 0x9c41bb838901d1 0xfc003802312c6 0xdf60a3837886d3 0x184c30688130b89))) (q (q (w 0x14b434e86e70bae 0xde21d2c57d0aee 0x216c3fa41438286 0x1ac449481c90bf2) (w 0x942fd86e70b0e 0x13fe1b4803f0656 0xddc27f81fd0699 0xec227fc03f000e)) (q (w 0xdbe11a87f506de 0x194c1a844ff89fe 0xfc00384ff0a53 0x24a431744ff86d2) (w 0xe2419581ef074a 0xfc00384ff070e 0x1d6c1b7802483df 0xbf20f7c36903de))))) (q (q (q (q (w 0x96410b436f8452 0xbc417a86e10396 0xdbc46f4217800e 0x85c134818f08a2) (w 0xd440fe87450c0e 0x1c01f8529004a 0x178448b82b4842f 0xdbc42385f286df)) (q (w 0x16242c385130a7e 0x12ec35f436f8dce 0x4241b78328874b 0xc0418c88df015e) (w 0xe1c0f081c90fea 0xe94081892d0712 0x7c19f8075016a 0xda401f832b042e))) (q (q (w 0xdda081c00703de 0xe0429481ef84e2 0x1c0ab8102842f 0x1e9408980ae8633) (w 0xc640e487f5072e 0x1be401f8217003e 0x9210bc0070206 0x1e5443543198eb6)) (q (w 0x179c3ef8619056a 0xec418083bb0e96 0xc6419f82350fea 0xddc1bc81e101aa) (w 0x7bc37c832b042e 0x1c01f81030702 0x40e3998592807f 0x11d210bc3710841)))) (q (q (q (w 0x1daa194c2f30296 0x2ec032433f85b6 0x18a1b4c0730f26 0x6d423a40638876) (w 0x2943b7888a86df 0xdbc012803f000e 0x187c28f4397807e 0x12ee0348006874b)) (q (w 0x1e4c1b4882500c5 0x4a417e406380e6 0x4a4031833e8253 0xde41be80e7001e) (w 0x6d41bb84710392 0x14c1a08007004a 0xfc1cb833d0976 0x18c23b839a80c7))) (q (q (w 0x18e01f83970682 0x204c07c80cd0b3d 0x165c2e58929074a 0x10e448c85f50316) (w 0x1d6c2388477086e 0x3c1a08025036a 0x1c03183870712 0xfc1cb833d00a6)) (q (w 0x11ec4b9833880c7 0x11d2031c03f00c6 0x18c1a180f9836e 0xf84090403f807e) (w 0xb4c1c9843e80c7 0x62e43d818e8253 0xee219cc2d71061 0x199436b433f838e)))))) (q (q (q (q (q (w 0xe5e42e802486d3 0x5421d2c3c70be9 0x176c3188353032e 0xe5423d85f50be2) (w 0x12ee29d886a82a3 0x234a27fc0210ec9 0x86a294c0bb0116 0x1d6c012821b8682)) (q (w 0x12ea27fc4ff0a63 0x65c42444bb832e 0xbc49484ba8a67 0xc0447181c511aa) (w 0x14c416486d90d4e 0xe5423b847b0cc6 0x11dc2fc8151067a 0x1d842d34151872a))) (q (q (w 0x14c60e28376872b 0x11d22abc5291119 0x212c007855700d6 0x83a035c15105ae) (w 0x83e19481b700ea 0xe24107831709d9 0xdbc1c8420f82a2 0x3440b284748653)) (q (w 0x22320b2c47707c2 0x2441a1800f104a 0x54416b806b1096 0x9040b2832880d7) (w 0x59633e806b041e 0x94107c0e7119d 0x17cc1ca85f48483 0x17e4229857d0a5a)))) (q (q (q (w 0xc0446b812f0322 0xaba097c3e11252 0xdf40a1812f0fee 0x11c423b84370622) (w 0x5440688659036a 0x5441a083430482 0x205c035816511ce 0x1ae0b283410686)) (q (w 0xdda068c47b0f81 0x19640da8471086e 0x11dc031412f82a2 0x4ba031c443088a) (w 0x18c151893f038a 0x18e035815101a2 0xd0c1a0843b0735 0x64429d851e80d7))) (q (q (w 0x11b4012837d031e 0xd0403181510872 0xbc25082f10686 0x1ac24382a9055a) (w 0x10ec1c8406b80c6 0x17e2068c36f00c6 0xc0424389290976 0x34415482ad005e)) (q (w 0x52a035c42500d6 0x190423784710686 0xf82068c47b0702 0x4be21c81210d32) (w 0x1ac097853102a1 0x13fc0a880d100c6 0xcf40fe88e280c7 0x544080815100c6))))) (q (q (q (q (w 0xd0c242839a80c7 0x1a1c2d3406b8682 0xeec2f983550bee 0xc441bc80fb01ce) (w 0xd0c0318285004a 0x18c03583150682 0xa0c10b818e80d7 0xc4c178810d02b6)) (q (w 0x65c2a540d191ae 0x65c33641018c2a 0x4bc3cb816a825f 0x4be216856909a6) (w 0xf0c30a41438202 0x50c09781518c12 0x344157802f1106 0xe6c012847908da))) (q (q (w 0x18c1a0834300d6 0x4be031877280d7 0x920b2c70907a9 0xdbc23a81b705e6) (w 0x1212035c53100d6 0x8f41d54217862a 0x1bfc15a423d84ea 0x42c106823d0bc2)) (q (w 0x132c27c800303aa 0x4c25284a309de 0x15b427584a9095a 0x21a40ca85f306aa) (w 0x14fc364829711de 0x159c372856f09e6 0x17dc215856909a6 0x5340ac83e50472)))) (q (q (q (w 0xbc0c683bb00aa 0x121c41e80fb05ba 0x7840e482fd090a 0xa1419582e11236) (w 0xe74073813101da 0x6d4238821700d6 0xd0c1a0802500c6 0xc0e286048007)) (q (w 0xe0358063073a 0x33c03a821705f1 0xdbc03180a5004a 0x1cbc1f040138006) (w 0x1ac0098121038e 0x6340a640038006 0x4e0e582fd06ea 0x544052c19111dd))) (q (q (w 0xdfc0a38143031e 0xbc00982f50392 0x106c2098121055e 0x18c253865908e2) (w 0xc44d806b070a 0x4841ba81ca8027 0x4340ad8413029a 0xbbc253865908e2)) (q (w 0x1ac001801311ae 0x4c4ad84748027 0x33c1368844819f 0x6dc1b78385004a) (w 0xc009806b08ea 0x24542fb400389fe 0x4e18083151252 0x2112035c479010d))))))) (q (q (q (q (q (q (w 0x18c10b40878392 0x1d424d40cf88de 0x4c634385b081f7 0xafc0acc2cb0ed1) (w 0xdbc331802503fe 0x6a001c003067a 0x72c17a822904d2 0x121c16e80390cb2)) (q (w 0xd041008063107a 0x18c2428003067a 0x75c1dd87d283ab 0x1cc0e680630006) (w 0x23fc23881d511e2 0x1ab423881d5039a 0x11720eac0630006 0x129c0ea41ff8daa))) (q (q (w 0x18e2009c0630026 0x1b142b3880d03ca 0x170c305842b03ce 0x16aa0eac6030bca) (w 0x17f42ef85bd128e 0x8041e181428403 0x1ab400c81050287 0x416217856f0cca)) (q (w 0x57c083812b0841 0x199435681430257 0x414141842f0ade 0x17c0ea81050036) (w 0xbc16e803900c2 0xd0419582af0552 0x4c001805900d6 0x1b5a02fc33d00c6)))) (q (q (q (w 0x79c362852503ca 0x180c2f285c30c16 0x1c5c2fe40618d5a 0x10841dd88b7020b) (w 0xa0c00d865902b6 0x1ac4332806103b6 0x10bc2b4856f0d92 0x1ac19e83410656)) (q (w 0x4c001806300b2 0x17c4788073039a 0xaec0f2837280bf 0x15dc2898747101a) (w 0xd6430a862f0afa 0x18040a881e70c12 0x18c02f85e30b82 0x1ac19e832b0006))) (q (q (w 0x6d4068405f8026 0x16402f86590682 0x4e009800300c6 0x3ec17b405f86de) (w 0x17e009805f05f2 0x180c2f282430b85 0x177c3b185bc80c3 0x1ac403081050e12)) (q (w 0x1862b786650ad2 0x21340f383c50c71 0x17942e1860b07fa 0x159c31f85690c06) (w 0x1ac438340d18d5a 0x34407dc42f0ad2 0xc04001842f00c2 0x53a030c05f062a))))) (q (q (q (q (w 0x5c40af80d50082 0x1d540d2818102de 0xa52068c00300c6 0x125403f851b0056) (w 0xb8406880c502d6 0xd641588115052e 0x18fc2b484d30d92 0xc30184310ace)) (q (w 0xc54030812f0c16 0x3ec009805f11ae 0x17da001c05f0602 0x1962001c00300c6) (w 0x25a2009c0030eb6 0x11d2015c31507b6 0xc009821b0cea 0x147432b82688007))) (q (q (w 0x1e2c0da800303b2 0x77428e401387c2 0x117c46f819f0342 0x1c0a009c0130006) (w 0x940318013036a 0x72a009c3430682 0x24a448a405f83e2 0x4c030c3150602)) (q (w 0x1fe3f9818a8027 0x34615482af05aa 0x4e03180130bed 0xbe4039893f09d1) (w 0x18400980fb8006 0x2022009c0630bee 0xc6400940618502 0xa082c3430682)))) (q (q (q (w 0x2274009411580c2 0x4e08280cf020a 0x17e42f983c30755 0x33e21685690a7e) (w 0x252406781510201 0x6d40688109028e 0xc009806300d6 0xbf411182af005e)) (q (w 0xabc04282fd0392 0x180a042c00309d2 0x17f430183c30af2 0x5442a540cf8c72) (w 0xab401780cf0c2a 0x1640f084210422 0x72c0c8837101aa 0x4340c7814d00be))) (q (q (w 0x1ac0018063036a 0x235c0ad82ef05e2 0x19a02fc013010a 0x1962042c74f02f2) (w 0x17e00181d900be 0x45202cc38300b1 0x54425d40cf80be 0x17c1b740d18c2a)) (q (w 0x2ec16a80848203 0xc16386d8810b 0x9413f82c0820b 0x42617b82f900ea) (w 0x1ac40b2868b0c05 0x1ab4068842f0ad2 0xbc029806681a3 0x7d4068883f02f2)))))) (q (q (q (q (q (w 0x88410e800903c2 0xb5405d802504fe 0x42418b830100d6 0x18c02c810105aa) (w 0x3e402f80130006 0x25542cc406780be 0x9ca05dc6150bc6 0x9fc09582150936)) (q (w 0x2c0f6821e81a3 0x2c06888e68017 0x235c02c802504fe 0x19c08080f902f6) (w 0xc009805f019e 0x72417f400b80c6 0x18fc2ff865c80cf 0x10b42b485670d92))) (q (q (w 0x17c49f800a819f 0x4063aa805281a3 0x6d4012883f00a5 0xa029c0030202) (w 0x33c05d41018386 0x11d40d281b50202 0x3e40298085020a 0x3441808317054e)) (q (w 0x4c035805f00b2 0xc00581cd00c6 0xd0c1a083190007 0x574001400b81f6) (w 0x176a001c00b11ae 0x17c42e585b904a2 0x4e1ca85f28017 0x172a029c3550ab1)))) (q (q (q (w 0xd5428d40598006 0x16421582890ad2 0x17dc2f9833d0bb6 0x164001803e80b3) (w 0xd041a180250eb6 0x14a02fc36f00b3 0x10bc2b385db0512 0x17dc00185cb0be6)) (q (w 0x18e071878c80a7 0x1ae0a983c10821 0x18cc2a2845512bd 0x2ee02f8024810b) (w 0x11bc05d82330109 0x21602c80f900a6 0x14c065805f072d 0x6dc05d40cf80b2))) (q (q (w 0x8b43b940bb819e 0x21402980590176 0x216379837880a7 0x2ee11987fb08dd) (w 0xa72031c3f500c5 0x33e35284d30d1e 0x2c405680670d2d 0x14c02f80250eaa)) (q (w 0x19c4273405f80b2 0x15a4364800300b2 0xb3c24440ad8856 0x2b602f8053015a) (w 0x2c600182df0db1 0x2b405881f30375 0x17c010805300b2 0x8602f80590176))))) (q (q (q (q (w 0x14c02c826d0ba1 0x9f431a40ad80be 0x193c117873b05fe 0x843aa87730006) (w 0x14c02c80ad00be 0xe001803f0bee 0x107a010c3250cd9 0x25d2029c3d70ab6)) (q (w 0xc5422e88df049e 0x1cc202cc0030906 0x186430a860b0a16 0xcac001805900bf) (w 0x7fc052845c80b3 0x1643078611062a 0x182202cc0030906 0x29649383eb0e9a))) (q (q (w 0x29440c86cb0c11 0x1d3430740a5924e 0x1d141a640ad8c26 0x494057818f0372) (w 0xc178845106e2 0x175c19281688163 0x159c269869d0e62 0xd5421684950ad2)) (q (w 0x135414d81688177 0x1cc42c485870a36 0xd5405d85d30c2e 0x182401086a88177) (w 0x64405280bb0b9e 0xeec058848308ba 0xc241832b027a 0x29600185fa8043)))) (q (q (w 0xc02f80590041 0xcac00180ad0656 0x294285896c8043 0x30202cc0210656) (w 0x8ec11284f9099a 0x14fc2aa8681081e 0x161c2c5815304c2 0x10f423586bd03be)) (q (w 0x18041f483bd12da 0x182430b860f0d12 0xcac00182e100b2 0x138408d40218042) (w 0x17e0d5889f00b3 0x136401880370c89 0x1bc0cd0932 0x0)))))))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(0,27179368466),(1,2089179),(2,0xc684a00ce0480148090046018),(3,0x7c83981b60d4),(5,0x2ac0e606b035019005e),(9,0xb203a8150071),(14,0xca813805c01e),(16,0x1f00f0075037c1b607c),(21,0xfd075836c1aa0ad),(27,0x2e01540a404c0248110058029),(31,16711901396),(41,0x10007883ac1d00ad),(44,0x9b81fc0fa03e),(47,69827377684505),(48,0x1bc0dc06d83541920c4),(49,0xb301c40ce02f),(51,0x6f036c18e09a),(52,15571149001),(53,0x17003881b80d602d),(61,0x2a814002b815407c01d),(62,0xa004c00e005d01e00b005001d),(63,0x5f02a8130095),(66,0x9b03a01ce03e),(67,0x73832c15c0a8),(72,0x6c035418809d),(75,0xbf01fc04201f),(76,15436439719),(78,0xad04680b805b0290128038015),(79,0x5f82ac07f02f015c0a401f),(81,0x2ac06702f015c092019),(82,1794174),(87,0x6f82f015409f),(96,0x9500b0056027),(100,20669898793),(101,0x7583781b609f),(103,0x34205c02a8148078015),(105,1941669),(108,0xeb06f036c1aa0ac),(109,0xbe01fc0fa055027013007e02c),(111,0x2cc071033818809c04c0160078038012),(117,0xf9078835c152099),(119,0xbf81fc0fa029),(120,6912770089),(121,0x9400a404c008),(122,0xbe03a80fa071),(129,0x9802f015c0aa03c),(139,0xd081880aa024),(140,0x26007001e80c405c028),(141,0xd201fc0fa03e),(143,0xa001b407c02d),(144,0x7603a41b60c5),(145,1400997),(147,0x2000f107603a017a0ad),(148,0x10007c83541920a9),(152,0x1f80a803e01e40d8062),(153,0x1a903881b00ce02f),(154,0x1f80f007303580fe056),(155,0x2000f1076034015e0ab),(156,0x7903881b80d8050),(157,0x7e83b01d60dc),(164,0xf007503980fe06f),(165,0xe8073833817e09e),(171,0x7c83c41ce0c6),(172,0x1ce0de06c835c1aa09e),(174,15772377261),(205,25502392365),(209,0x7e02f4158095),(216,0xce81fc0ce0520270078032012),(217,0xbf01fc0ae01f),(225,0xe8073832415c09e),(231,69827377897575),(235,0x1fa0ec06e035418a09c),(245,0xbe05802bc14c02b),(247,0x74039c1be0cf),(260,0x14802a8140092046),(261,0xa401c009c04902300b803c008),(263,0x7c839c15e0a9),(265,0x6e0354196094),(268,0x3480fc07501fc0d403e),(293,14027415752),(295,0x8003f419a0cb),(298,0x2000f107403381900b0),(302,20804788246),(305,16108044397),(307,0xfd075837017809c),(315,27985068067),(317,0xbe81b00ce044),(326,0x5902a806c03381700aa01c),(328,0x2d406e03601ac0ce02a),(332,0x1b00d703f81f40c4055),(345,0xff07c83c4192099),(348,0x15602b814808c013),(370,0x7d03701b00d606202f81700b603c),(377,15571149007),(385,0x15402d81540a404d),(390,0x10007e83b41d60dc),(391,0xba05a02a013005801c),(392,15571149003),(397,16175161517),(400,0x7e03741b40d4),(411,0xbe05a02b013805c01e),(412,0x10007c8354152099),(413,0xbe03a80fa05c),(415,15772197034),(419,0x7f837c1ae0ae),(420,0x7f037c1b40d6),(429,0xf9078839c1b00b8),(436,0xd4819c08c026),(439,17114579119),(453,0x73832418c0a9),(460,0x7501f40f205c),(466,16107151469),(470,0xbe03f01d405c),(485,0xfd07c83c4152099),(488,0x16403e81880aa04d),(494,0x7e83c41da09c),(497,0x67031014808c029),(514,8389599339),(515,0xbf01fc0e006a03300f805c01e),(524,16913350777),(532,28991832146),(547,0x10007c8324152099),(552,0x7e83741b60ac),(579,0xfd06d83601aa0c4),(581,26374062098),(582,0x6c035816c0aa049),(583,26642497554),(584,0x7f03e81b00bc03e),(585,0xcc813805c01e),(587,3449209),(590,3547457),(591,25569517662),(594,0xc2013005801c),(596,0xc6013005801c),(597,28454961234),(598,0xca813005801c),(599,28253634642),(600,0xc2813805c01e),(601,0x17e0b301fc0ce04e02600b003c01c),(602,0xc6013805c01e),(603,0x6702e01540a4049),(604,0x2fa05e02e016c0a404a),(605,68726725246996),(610,3481897),(611,0x7e83ac15409c),(612,3219755),(617,3416373),(618,3449141),(619,0x6f836c1ae0ae),(621,3547445),(622,2924855),(624,3449143),(626,3547447),(627,0x16407803a81a80c8),(632,0xb201880ba04d),(633,3481929),(634,0x16607301b80c4046),(635,0x1fa0f0075037017809d),(637,62129588289577),(638,3318097),(640,3514715),(642,0x7902a8148088014),(643,3449173),(647,0xfe05c02d815c0aa019),(649,3449175),(651,0x2b405e02e016c0aa01a),(652,3416411),(653,27985199186),(656,0xfe06a03200fc045),(657,0x7f03f01e00e6),(659,0xfc07803ac1aa0c5),(660,0x6c035414209e),(661,0x15402e015c0aa014),(662,3449189),(663,25636626542),(665,8389361684),(666,62129789820969),(668,69826572509225),(670,0x1fc0f906c81f80ac054),(673,3481963),(675,0xd081f40ce04d),(676,0x1f00e006d035013005801c),(677,68726724984852),(679,8389533737),(680,0x6b83281920c4),(684,27716763730),(686,0x1f80da06c03541980c4),(687,0x7f03a81cc0a8),(689,0x7f03c01d406f),(690,0xd4054019c0a8027),(693,68727597834332),(697,0xdc067031015c0a4049),(698,0xbc81f407c01d),(701,0xfe07d03701b00b803e),(706,0xfe07501f80fa06d),(714,0x5581cc0d604c01980bc052),(718,0xfe04c01f80ae017),(727,0xfc07803b41ba0ac),(740,0xda06a015c0a8053),(781,15839617221),(782,8120975442),(785,0xc4013805c01e),(786,0x4e017008803c012),(789,14228717637),(790,0xe706f035c1aa0c9),(791,25502392428),(792,25502392433),(795,0x7e83b41d609c),(796,66527366266918),(799,3383607),(803,0xaa04c016008802a012),(804,0x7603ac1b60aa),(805,0xaa04c0160088038015),(806,0x16603881ac0ce026),(808,0x7e83b41d60bd),(809,15571149015),(810,0xbc05c02b81540a4019),(813,0x9b019c07c029),(815,3481957),(816,0xf906e035c1aa094),(817,17114521759),(818,3481959),(819,15436415015),(820,10201243669),(821,0x6702b813804e017),(823,0x7f83f41f20be),(824,0x7f83f41e20de),(826,17114448063),(829,0x7f03a8150067),(830,0x7f83e41e20de),(831,0x7c8324152099),(832,0x16a03881b80d602a),(833,0xf906b835417e09f),(834,0x2fe0de06d81f40dc06b),(838,0xf9073835c192096),(840,0x17f02f015c0a4046),(841,0xb2019c088024),(842,0x2cc06e033818809e049),(846,3383679),(847,3407993),(848,8523817070),(849,0x7f03c81c40ce03e),(850,3416405),(853,0x1a006c035c0fe03e),(854,15705358435),(855,0x10007c83a01ae0c9),(856,3416445),(857,3121529),(858,0xba05a02a013007a02c),(859,68727597662268),(860,0xf9074035c152099),(861,20737441874),(863,0x7583701b609a),(864,0x16403e81c40ce024),(865,0xdc06c035419a0c9),(867,0xe706f82b815009e),(868,3416421),(870,0x10007c83c41ce0d8),(871,0x6702fc14e09e),(872,0x7c839c1ae0c9),(873,0x8003fc1ae0cf),(875,0xb3019c08c026),(877,3121493),(878,0x7f03e80f8078014),(879,0x17e03f819c0bc04f),(882,3383639),(883,25636626526),(884,0xb201b00ce029),(886,8120508436),(887,25703735318),(888,0x7f033815c0a404f),(889,20805115966),(890,69827109306430),(891,8389599345),(892,0x7e83e41e20db),(893,0x16a03881b80d604a),(894,0x10007e83c41aa0bc),(896,0xb281f40d805c),(898,0x9a0154078019),(899,25502392412),(901,0x2ac06702f015c0a4049),(902,8389599340),(903,0x16403601880aa049),(904,0x7d03601880b8052),(905,0xf907883a4172098),(906,0xbf01fc0d6067),(908,0x1e00ea07301fc0bc016),(909,14363033683),(913,0x166033818808c029),(914,0x164036018809a049),(915,14966972612),(917,0x71035819c0a4046),(918,17181958239),(922,0xd083a81cc052),(923,20671078436),(924,0x18403881b409801c),(926,0xf206702f015c0a4049),(927,0x18503f81bc0d601e),(928,0xce05e02e015c0aa049),(929,0xb301b80ce023),(931,3449191),(932,0x7e83ac1940ad),(933,8523595814),(934,8523817054),(936,0x16603881ac0ce046),(937,15772377258),(939,0x7603ac1940bd),(940,0x7603ac1bc0db),(943,0x8003f41d803d),(947,0x2c807d038819c0aa049),(950,0x670310118052014),(951,0x7f83f41f20de),(952,17114579007),(956,0xde06b831817e09f),(957,0x10007f835c19c0ae),(959,0xff07e83e41e20d7),(962,0xff07c83c41d00d8),(963,0x7e83741aa0ac),(965,0x7803b41d409d),(967,0x75833c18c0c4),(968,0x17e03f81ac0ce05e),(970,3121495),(971,0x7e02a00f8025),(972,0x15602f016c0ae046),(973,0x15603f816c0ae046),(974,0xbf04d80fe02f),(976,28253323300),(979,0x7883ac19409c),(980,0x7f03c00e003f),(982,0x6c035c18a096),(983,0x7f03681ac05f),(984,0x15602f016c0ae016),(985,0x7303580c6056),(986,27985240146),(987,0x15402e01540a404d),(988,25703497810),(989,18992087058),(990,0x7c83c41d2066),(991,0x10007c839c192099),(993,0xdd06d03501980bd),(995,0xfe05401f80ce044),(996,0x10007c83a01ae0d5),(997,0xc6816c0a6022),(998,0xc281540a6022),(1000,0x7803980fe06f),(1002,0x10007e83ac17809c),(1003,0xb201b0088029),(1004,20670226461),(1010,0x7501fc0de067),(1011,0x7803a81cc06f),(1012,26374594578),(1013,0x78839c1ae0c9),(1015,0x6702a8124078029),(1017,10403119253),(1018,0x6e036c19409f),(1022,0x15602f015c0aa046),(1023,0xd081880b6057),(1024,0x17d06c035c0fe03e),(1025,0xdc06b8354132094),(1026,0xdc06b83541920c4),(1029,0x6e03601aa0cb),(1031,0x164038815409a029),(1032,0xd081ac0ce052),(1034,23958667346),(1036,0x7f03881ac0bc044),(1037,0x17e03f81b80b604f),(1038,0xdc06b835419a0c9),(1042,14966595740),(1043,0x6e036c19e09a),(1044,0xaa0450160088038012),(1045,34088887386148),(1046,20670554132),(1047,0x2c81540360154092014),(1049,0x10007c835c152099),(1050,20804788262),(1051,15839617199),(1052,2523181),(1054,0xfd06d8354188094),(1055,0xde06b835419e0c9),(1061,0xf907383601700a9),(1062,20804460575),(1063,0x2000f1074034015c0a8),(1064,69825095983142),(1065,0xfe07d02d815c0aa03e),(1067,0x2cc06e03381880be04f),(1068,0x15403e816c0aa014),(1071,0x17e03f816c0ae03e),(1073,0x17e03f81ac0ce03e),(1074,20669898772),(1076,20669816852),(1081,8121049170),(1082,0x17e03f81b80b6057),(1083,0x6e82f815409d),(1085,12684820629),(1086,66528037658692),(1087,0x9a01b40c603c),(1088,14966522007),(1090,0x8003f41e20dc),(1092,0xf906e035c1aa0c4),(1095,0x7f031016c0ae03e),(1096,0x6202b814807c019),(1102,0x7583781b80db),(1103,0x9b01fc0ae019),(1105,8389492777),(1107,0xbe01f40aa01d),(1109,0xde06b8354132096),(1110,0xbf01fc0bc01f),(1111,0x17e0b301fc0ce02f),(1112,23019143250),(1113,0x1d00b80548298148031),(1114,0x6d03500fa05d),(1115,0xb201b00ce044),(1118,0x17d02f015c0a4046),(1123,0x5981bc0d806b81fc0d6067),(1124,97318457401512),(1125,0x7f03e81b00bc05c),(1127,0x7c839c1520a6),(1131,0x6e836c1aa0ac),(1133,0x7f83f41e20d5),(1135,16980213949),(1136,0xff07c83c41aa0c9),(1137,0xf906f035c1aa0c6),(1138,15503909030),(1139,0x6c0354188098),(1140,12819169447),(1141,0x2a80da06b01700aa044),(1142,10000212028),(1144,0x6e036c18a09a),(1150,0x1d40e606a02a00fe054),(1155,0x7f83e41e20be),(1157,0x19d07503980fe03e),(1164,0x1b00d405c026412c088),(1168,0x17e07803980fe03e),(1172,0x7e03c01d406d),(1174,0xf9074839c18c0ae),(1178,0xab03981ac0d406401780a8052),(1180,0x3c01bc0cf06603281900c6),(1181,0xf906f035c18c09b),(1182,10201260055),(1189,0xdc06c035413a099),(1196,0x7301fc0de06b),(1199,0x7603ac1940ad),(1207,15704498285),(1209,0x7f83e41e20af)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2227492,get4 yy_s2227492 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2227492 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1762056c1350bcd 0xc8a058c28b0512 0xc1a840bb84b6 0xe2422040d18696) (w 0x3ee0cb86dc81f3 0xa5c16b859d0a79 0x4161e487388203 0x4261c7847d0f91)) (q (w 0x13c05981c511c5 0x45647387ad021b 0x1eb2092c2c90672 0x13d2086c10d0592) (w 0x452095c5890e8e 0x4ac29741158592 0x257c2fd86ad0292 0x7240e2888908aa))) (q (q (w 0x2222095c47703c2 0x9bc3a4412f8602 0x4842434135869e 0x48600a8637026a) (w 0xcac09087190bf5 0xb0c15f8041009a 0x13623b82c90256 0x198401c81db0035)) (q (w 0x45402687871112 0x13609281090712 0x13602686b90229 0x239a084c6e70bf5) (w 0x1bbc3734115838a 0x49605885c88243 0x171a095c5850c31 0xa72058c1250162)))) (q (q (q (w 0xcac33e41258c56 0xa0c00c8160826b 0x203c325816a8033 0x14b426a8193032a) (w 0x1d2c2c4882b01ae 0x55406681ab0dce 0x95400c884e81af 0xab412b86608033)) (q (w 0x11141c78480827b 0x43c26341438886 0xa3c27d4149802a 0x3ee0d580fa829b) (w 0x15ca0a7c2590551 0x4fc2344151851e 0x1a4442f413f88ca 0x1de20a9c28f065a))) (q (q (w 0x1b6c42c415b816a 0x5961c986ae82bf 0x3540bcc8cf0be1 0x18fc233816f07e2) (w 0x5e20bdc1ab0d3a 0xf2c2c980430362 0x5c40b785f501aa 0x494281863f02f6)) (q (w 0xa2c198832f0356 0x1ebc0b283010bd2 0x5e62fd803f0642 0x5e20c0c28b0bd1) (w 0x5e62e5832b08de 0x62e369867508e1 0x11a42c485070249 0x62c2fd81ab0302))))) (q (q (q (q (w 0x172c0bc830102ca 0x143c2c94125807e 0xfc2fd85e90bb6 0x176c32a85928303) (w 0x11c405a81c28327 0x6041c4846f041e 0x10fc0ba812505b6 0x172c180838901f2)) (q (w 0x1b24352828c824b 0xeec3af80ce8303 0xc040588192819f 0x6c62e58179007e) (w 0x17c42dc828b096d 0xc040d881650bd2 0x59609285cb007e 0x17c42ed87410b71))) (q (q (w 0x604067852a8363 0x20cc0d840cf8d4a 0xc040928165088e 0x1c2092c5cb02f2) (w 0x1f6428c85170f76 0x12406184d10b0e 0x6ac44786e70096 0x17ec090885102f6)) (q (w 0x1ebc2f485f50bb6 0x49423b847d0602 0x12e2e5803f0642 0xd4c25785890a5d) (w 0x212c2f883f102cb 0x17ec2fa817505a2 0xa7c0bd850282f3 0x164c01a85fb0bea)))) (q (q (q (w 0x12c2f4828b02f2 0xc84092847d08ee 0x12e2e58301007e 0x2616c80091231) (w 0x237c23e831d1109 0x5e63dc86e6824b 0x5ee37484dd0cb5 0x6061a9835701c9)) (q (w 0x20a20d8c4b90895 0x116a002c4a9000a 0x116a0dcc4590f86 0x107205dc45d0176) (w 0x6a0ddc47d04a6 0x116c04981bb024e 0x17aa049c47d08b2 0x952093c5dd065a))) (q (q (w 0x6ee3df837703f6 0x17a42dc848d0b95 0x6ec0bb41c38be6 0x1ba20ddc47d0882) (w 0x2c42f885a7102a 0x11441dd81c3059a 0x11f421f83df0f0e 0x6ec04983d30d5a)) (q (w 0x11c405a846e8377 0x1e1c02581ba8387 0x21da0ddc09307be 0xf740b081450282) (w 0x12c04983df0376 0x221404983df0f0e 0x49437e409388fa 0xe3416d812588fa)))))) (q (q (q (q (q (w 0x5dc23e84430126 0x6e20a2c093071e 0x3241dd80370472 0xe3c23e85a90fae) (w 0x24c0e886f90702 0x1c2c07885a2806f 0x1b9432f84db006e 0x23ac28185090a1a)) (q (w 0x1be4058838f03a2 0x11f444283010126 0xc42618004806f 0x3243ec816b019e) (w 0xd4c35d81d3019a 0x16dc2cf85bb01e2 0x1541c0838f006e 0xe3437c80b1028a))) (q (q (w 0x11f444283010126 0x79c1b48514800b 0x16842e6893501ba 0x2c400285c70b6a) (w 0xe0437c838d071e 0x116a002c1250126 0x137c1dd84d30e6e 0x3740d5883502f6)) (q (w 0x167c2dd85c5019a 0x3cc1038692806f 0xd4c06e8723019a 0x199426284df0d92) (w 0xe3c2d3805589c6 0x143bf80370126 0x24c1c78381071a 0x4942d0403788fa)))) (q (q (q (w 0xe3c2d281790516 0x6ac32d86f90126 0x49429087c68193 0x143bf838d0192) (w 0xdc1a98093071e 0xde3de8092800b 0xa3c2f44005800a 0xa2c2e640c98bb6)) (q (w 0x20d43e340cf8bd6 0x7442d380dd00aa 0x16e401b8093071e 0x1201bc093071a) (w 0x4942e58037026a 0xde23b818a800b 0x15621f87130885 0x24e45a815f0e0d))) (q (q (w 0x2062078c17501f1 0x7340e382f70656 0x29418a82a901e7 0x29418a80f281f3) (w 0xec43d84f6814b 0x3e416b80a5107a 0x482052c315000a 0x2942fa40f3808e)) (q (w 0x29601f85f3000a 0x3e616b81751095 0xe2407c811506ed 0x4ac3174125807e) (w 0x5cc41a81008257 0x6ac1e182188203 0x1ac40cb812b089a 0xc08084df09c2))))) (q (q (q (q (w 0x35405285f9014a 0x4064678125007e 0x148a092c1ab0921 0x4ae0808003014a) (w 0x17ea09ac10112b1 0x52a0a2c5f10fca 0x65c3d0414b816a 0x5ee066815f8236)) (q (w 0x6ee22e831f0fa9 0x67c328878708b1 0x1640b741bb8376 0x74616b844480b3) (w 0xadc38580470b21 0xb5c03241d38b2a 0xd1c15f40658072 0x77e0d5861883ab))) (q (q (w 0x18920e9c2b103a5 0x7961d483ef07da 0x1fa41b280c70915 0x39626080e483e7) (w 0x119a08bc427022d 0x151c25941ad835a 0x31c08b827683eb 0xd601a8092822f)) (q (w 0x46a0ffc3311159 0x1acc45342018356 0x100c42b42078856 0x2ac03b420d8dbe) (w 0x27e19a809e80ef 0x1c12055c2d70d99 0x1b4c3bd42118d76 0x4ba10ac47b12e6)))) (q (q (q (w 0x1ac41b1844b039a 0x2004317412f8d92 0x1cfc40d42178356 0xee210cc1ff0962) (w 0x6ac0bd421b84de 0x8762a785a682f7 0x1f9c1c485f50bf2 0x8861478890843f)) (q (w 0x17a42d3814d0be5 0xe242ed80a5029b 0x172a112c5f5043e 0xdc112422d8516) (w 0x87e3f3821f0ac6 0x89610f86530fcd 0x176c2f482210b25 0x2d40f780d08443))) (q (q (w 0x32205ac76f0cde 0x32611285630006 0xddc0f281e10571 0xd741d083a3109a) (w 0x12bc27085130a86 0xefc07a857d0afe 0x1f9c10f80c90be6 0x158c05a85f90bea)) (q (w 0x176c10f87e7044a 0x52c33740b5844a 0x3441b740c98ede 0xb0a0a5c023003e) (w 0x79616488e31102 0xaa401c863703ad 0x64c2e541d78556 0xcb40e785ee83df))))))) (q (q (q (q (q (q (w 0xf420e7c0ad024e 0x116210fc3cd0e02 0xf342564225861a 0x8be227844b0332) (w 0x8bc18483070959 0x14c0a08160845f 0xaa2029c3b3083e 0xfa409c414183b2)) (q (w 0x58618587b68273 0x164c015805f0bf1 0x1ebc01f80f901b2 0xae15884610656) (w 0xfc07c80f30b25 0x784379837a80bf 0x138428983890f36 0x17a40d586e70b12))) (q (q (w 0x176a015c02b00be 0xae1c4802b0ca6 0xeec19588bd0c5d 0x6dc1d8828f08ea) (w 0x7840e485db0bf2 0xddc32980c9004a 0x17ec00182f30bd2 0xae10783890056)) (q (w 0x17e09180d30765 0x180a03bc0770585 0x36a064c5a902f6 0xb9c1e785010b02) (w 0xc1410f82270362 0x124c27c8353065a 0x11a43c8813f03fe 0x17b2069c6f1065a)))) (q (q (q (w 0x2b6056832d039e 0x167a06dc0fb0bc9 0x14440b980a301ba 0xd4c214851b09ca) (w 0xd4c1f140a3808e 0x28c2c8858f03ce 0x173406b85a88147 0x5d400440d7824e)) (q (w 0x241a980d68013 0x12bc00585f50bf6 0x2c42ed82b70082 0x1ebc37385890a26) (w 0x237c0d140098bf6 0x1fd415780af0452 0x2e00f88d70226 0x16e02e805b0559))) (q (q (w 0x186202ec70d0bed 0x17206bc1df0dea 0x1762fb80d712de 0x17e417c83010731) (w 0x17dc03a805d0656 0x4b4057405d8006 0x1fd446b810f12be 0x174065c0cb046a)) (q (w 0x135c03388e280bb 0x12041ad855e81af 0xb5c02d81430886 0xbc25d405b80a2) (w 0x2d206ec96f055a 0x6942bd890b02ae 0x37416b80bf016e 0x17e44b7833b0aee))))) (q (q (q (q (w 0xc0418b81c700b6 0x17ec17c82ff00ce 0x32c02e80d70006 0xea02dc01f00ea) (w 0x71c157800b002a 0xcea00ac0cb05de 0x543fa8301093e 0xcac2fd82d70bf2)) (q (w 0x32c02d800300ba 0x1760018108802b 0xaa2033c3010759 0x161c358806711e2) (w 0x16c195801500ba 0x117a00ac0cb00ea 0x8400588df07be 0x1fd417c88f10452))) (q (q (w 0x542248315014a 0x252005c0cb00ea 0x34423740158072 0x164c44f85da8043) (w 0x11544a5863680b7 0x19e1a2883e80bb 0x8623b81c30041 0x213a03ac0af069d)) (q (w 0x11ec33e801904d6 0xcac17d87ae8033 0x8c00f80d0815f 0x3460ba81d08197) (w 0x2ea06bc3f70c45 0x133a05dc45b0f16 0x21f42fa40dd895a 0x44e0fc878e81e7)))) (q (q (q (w 0x148a091c3890439 0x11242fa81230e5a 0x3641eb87588247 0x1ebc01f867b01b3) (w 0xe3c23785f10656 0x48e19581230702 0x49e195846f0f5d 0xcac0d5868508cd)) (q (w 0xc2fd85f507d6 0x138402d412d824e 0x112c0a1c57d027f 0x4b42f9889d0602) (w 0xfc2fd843f05ae 0x48c19581270006 0x4072412d874a 0x39609f85888003))) (q (q (w 0x6ac072813508cd 0x17ec1cf803f0672 0x5da093c1270006 0x218c2f884410156) (w 0x4b409180ef007e 0x17ec0d581270b4e 0x19f43d740ab8006 0x2ae195812d0156)) (q (w 0x19f43d780d9007d 0xcac09680ab0be6 0x36619580d88157 0xcac1fd868510c5) (w 0x120401f80d90be6 0x17ec0d580ab0892 0x5ec2d341238006 0x48c2f881010bf6)))))) (q (q (q (q (q (w 0xc240803f01b2 0x191a06cc0ab0892 0xd5417241238062 0x11ec05a85e905c6) (w 0x17cc05580d90f5e 0x3d42bf85430df6 0x2d42fa83bf032e 0x1ebc01585f308f6)) (q (w 0x12ba07ac0ab01b2 0x18c42be85db051e 0x1ebc23d83530bea 0x17c406c85e90156) (w 0x153c2fa40f581ea 0x36405587af08f6 0x188a055c0f50b4e 0x9341d840d98992))) (q (q (w 0x19f4065801881eb 0x32e0a380e88033 0x17c205fc08b017d 0x153c3b385a70056) (w 0x102c2dc829709ce 0xae318857d0a5a 0x49e2ed80ab0e81 0xfc2f481ab10a5)) (q (w 0x85a096c2970bb6 0x6ac14c815f06be 0x4d62fd812d05a2 0x1fbc2f883810031) (w 0x17c407885a70b72 0x11ec0cb85b9024e 0x4d410a8003116a 0x6614b802b0bea)))) (q (q (q (w 0x17a2015c0350bd1 0x19a401f82970126 0xfa00cc2970032 0x1efc0f74035852e) (w 0x6409685fb08f6 0xd445a871b0156 0x3bc2d34035852e 0x24e055867f08ca)) (q (w 0x24c2c982970055 0xd414b80070032 0x146c1b687fc8057 0x34c2c485870a26) (w 0x1c2f4871b0156 0x17c401585db052e 0x1c6c0c9402b806a 0x2ac00c82b3052e))) (q (q (w 0xa5c01a8007116a 0x199a015c02b0bf6 0x164334867f0da2 0x1e142fd81ab01f6) (w 0x641c6802b059a 0xd603480188057 0x17d41a983c70e21 0x17a445a828b0056)) (q (w 0xd4003c0070be2 0xe1c003402b852e 0x1e14b80190056 0x66014807900e1) (w 0x108a015c54f0b45 0x5c201ac3b31192 0x3942344027804e 0xaac017816880b3))))) (q (q (q (q (w 0x135435887070602 0x172c08485890b0e 0xafa034c007032e 0x1a419580ab022a) (w 0xaaa034c0070b96 0x2f4045808d05ae 0x5ba03cc0a9104a 0x116a049c0e3034e)) (q (w 0x19c413783b502fe 0x6dc0da802507a6 0x3461c780d08153 0xcac3d788d700c1) (w 0x34e0d4862280c3 0x38e1a9820d03e9 0xa8412287d90949 0x11c2077c52b10ca))) (q (q (w 0x1e1a054c4790152 0x117c07dc3b3021e 0x6ec22a80fa8213 0x109c1b0850481f7) (w 0x5bc06a837e822b 0x4b60ca8168824f 0x1cd209ac7870281 0x4fe05285e9051e)) (q (w 0x17d42f985350b4d 0x140a3c0b50283 0x57e14785da82af 0x57635f815d11ad) (w 0x6ea09ec2c90279 0x2ac02c416988ee 0x1662fd85f905ae 0xab4180802f0a65)))) (q (q (q (w 0x8c433a80590552 0xee42fc81a5038e 0xb5c05e4059830e 0x16a0bbc0a70a52) (w 0x16242708267002a 0x5ee0b485fb08d2 0xedc111815f05cd 0x5dc0bd830108aa)) (q (w 0x17ec23485870a32 0x1640dd81690f5e 0x5f40ae85e9034a 0x19d41a74059830e) (w 0xee40e4823111c6 0x5740c380590d06 0x57619f82ae80b3 0xaba02cc18900b1))) (q (q (w 0x131c18d8527064e 0x1640ae88770036 0x96c12683b482bf 0x5760ae815f02d3) (w 0x5a41d98637064d 0x1fa0afc05910ee 0xee40e382a905ae 0x1d4c0af815d00b2)) (q (w 0x940c6882680ff 0x444087800b11ae 0xa3c45882b68017 0x157412d80f482bb) (w 0x1ecc3b640f58552 0x18ba0afc5dd0b46 0x11d42fd879b0f2a 0x9ca0b4c1e104e2)))))))) (q (q (q (q (q (q (q (w 0x15423d84170692 0x179a0bbc1cb054a 0x9c40b4847501b6 0x17a43d3803902ee) (w 0x36e2fc802f0776 0x7ec2fd80ad0249 0x149c39381cb08ea 0x16400585f901b6)) (q (w 0x2b603f83af0776 0x3fc289879b02bd 0x264373843b0b12 0x7140fd800d0552) (w 0xa1a04cc1e103da 0x2640e5827303b2 0xd242fd805f0072 0x18dc1ec8163015e))) (q (q (w 0x1433781bb01f6 0x444087802f015a 0x63402c800b0bd2 0x24e204cc07f075e) (w 0x17e4002866f0692 0x138416b805a815b 0x105c20a857d087e 0xeec1a482730c5e)) (q (w 0x112429389070bf6 0x72c0ec81db015a 0x1fc1d780590016 0x17e405588ca815b) (w 0x11d418087870bf6 0x2b40e28271055e 0xeec03f810f00b2 0xb5c0eb40998132)))) (q (q (q (w 0x22dc2138594815b 0x1624296851306c6 0xaac21b83770dce 0x2b402880b70116) (w 0x3ec05785fb0692 0x164005866f0376 0x26401283bb031a 0x76c00d81cd0222)) (q (w 0x1fc1d7810f0396 0x17ec0a1862e815f 0xa9404a807908ea 0x22c1a480b680f3) (w 0x1e402a82ab08f6 0x2e400a407980a2 0x232c2fd401580f2 0x3c03280b308ea))) (q (q (w 0x11ec1a4400f81a2 0x3c0288055016e 0xc04151808d0156 0x2bc2fc8527002a) (w 0x72c0ec81db0036 0x60c02c800b021e 0x941d783bb031a 0x3e03f81110132)) (q (w 0x2dc1a489070b5d 0x6c16b808d00a2 0x2c087825b01ea 0x264012818d00b2) (w 0x3c0e2807f0222 0xd2448383e6802b 0xec05f80b7002e 0xabc15482d700a2))))) (q (q (q (q (w 0x164005810f002a 0x44404c8025031a 0x5600781c500fe 0x2b40458051016d) (w 0x3ec31b8349055e 0x3c0e280150cde 0x2c0888099004a 0x3e03f818d00b2)) (q (w 0xac14780a30be1 0x58c2fa810706ee 0x11c423d843b086e 0x362f485f9001a) (w 0x2dc046808b055d 0x17e4055800d0692 0xb4c16b80510212 0x17c00d80250122))) (q (q (w 0x186c11581c90462 0x444087800f0762 0x6340c180590016 0x24400d400b80fe) (w 0x361d8861b0456 0x322007c25b029d 0x3ac31786c704f6 0x1e1c0e685f90a4e)) (q (w 0x2cc2fd80391006 0xb0c15f81d503ca 0x3c00d8091038a 0x2c164800d0776) (w 0x2e03f810f0222 0x257c32481c900ed 0x13a006c10f031e 0x3e15f82c505a2)))) (q (q (q (w 0x2405e803d0129 0x3e367837f001e 0x2400ac92d06ed 0x29c0ad8095007a) (w 0xfc0c4800f003e 0x14642c386e6801f 0x24ec05887af05da 0x724007818f00de)) (q (w 0x1403a83b90446 0x17ec22a86370ca2 0x2c01f85e908ee 0xadc378866a801f) (w 0x144c2f885db106a 0x17ec373858909c2 0x54a00bc7af0162 0x540f085db0356))) (q (q (w 0x7e2fd85e9002e 0x172c2f8828b02c9 0x962f485fb0fa2 0x7c01281fd0029) (w 0x5623b8005007e 0x3e005800f0222 0x2c00780230029 0x2c01f8024801f)) (q (w 0x23a40c74015800a 0x239400a40238196 0x18dc04480230316 0x2c00782250096) (w 0x19bc00f40158ca2 0x7241dc8111030e 0x224011803f06fe 0x3c112804b0c6e)))))) (q (q (q (q (q (w 0x7e00a86510016 0x1dbc0c3821b0ce9 0x5400f801708e2 0x3e007800b007e) (w 0xfc195876f0f5d 0x4b403840158016 0x26c24784bd0032 0x135428c82e9005a)) (q (w 0x1d2c2c485870186 0x5e373812102f2 0xfc05885e90bf6 0x6e200cc0150016) (w 0x6423b83b1049e 0x66007800b007e 0x3140de83891165 0x59c004817501aa))) (q (q (w 0x13540d5805b02de 0x163424e858909c2 0x169a00fc5fb0dce 0x127400f81bd02aa) (w 0x6ac37385f50b1a 0x8940c884770bf6 0x5400c830108be 0x3c002800b007e)) (q (w 0x6840c184c6802b 0x3c180813a8033 0x20dc07488e4803f 0x169c29c85f10047) (w 0x17d400c845f0096 0x5400780050016 0x643b785fa8033 0x8ac3ab40198656)))) (q (q (q (w 0xae007802591be 0x20d41458565019d 0x13842fd85e9002e 0x1b9c2c48023007e) (w 0x64015845f0096 0xdc2fd801f001e 0x172a007c00b002a 0x3c2fc80070016)) (q (w 0x104346805a8017 0x1384273825d0cfe 0x6ac23385890a5a 0x17e40058005016a) (w 0x3e2fd85cb000e 0x14b4007800b0025 0x1c2fc80050bea 0x6ac23385890b96))) (q (q (w 0x142fd800b016a 0x3e2e580070bf2 0xfc2fa814d0bb5 0x17e401b800b000a) (w 0x4e00785cb000e 0x11740c881030bb5 0xcac009804b01e2 0x3c01b847708de)) (q (w 0x3e2e580070bf2 0x69419584730f5d 0xd54023822102ba 0x2c2f985db0b26) (w 0x3c02680f90bd2 0x14ba009c00b014a 0x2c00280b501ca 0x4c00ac4770bf6))))) (q (q (q (q (w 0x4e00780f9009a 0x5cc00bc93d0bb5 0x25bc317857d09c2 0xaf200cc00b0bf2) (w 0xa3c1bd81e1002e 0x144c05583890bb6 0x18bc00c80d50afa 0x17e400585e912de)) (q (w 0x40400780f90026 0x43415640178016 0xbc41640198592 0x18bc2be84d50032) (w 0x17e407c800b12de 0x3e00780170026 0x2c009c0b50282 0x3c45185a6802f))) (q (q (w 0x3e00b80050bf2 0x25bc2fc80050025 0x85a007c00b001e 0x1c52009c5fb0592) (w 0x1ab42fd851b0b0e 0xfc2f4828b001e 0x8442c940178016 0x11740c885e90516)) (q (w 0x1ab400b84771066 0x12c01f800f0016 0x3c2f880070bf2 0x7e2e5800b0be6) (w 0x3f41d3846d03d5 0x17cc15f81d501ee 0xce40ba81c500da 0xc9c04680190d72)))) (q (q (q (w 0xbc09e82ad0556 0x15fc009854b0a86 0xb24356862f032e 0x1342fc800f12de) (w 0x2c09580b5003e 0x34410a80688027 0x1342fc82c90026 0x2d40a08013803e)) (q (w 0x4c47e40198016 0x1c00782150bf6 0x2c00c80050bf2 0x1ab409786aa8027) (w 0x17e400982c912de 0x17ec00781ab000a 0x4e0058019042a 0x14490813f0b0d))) (q (q (w 0x66005800f0356 0x51a00fc00f0be1 0x11dc09440238016 0x54400c85bd0bf6) (w 0x1ab400983bd0bbe 0x17a405a801f001e 0x2c49480230256 0x36408540198bea)) (q (w 0xa44035884d0e86 0x137c29b813303d2 0x12ac39585410aa6 0x1ab42f984af0a36) (w 0x17d400c80b5001e 0x4ac2f4828f003e 0x4c2ed800b0046 0x7c005867a8033))))))) (q (q (q (q (q (q (w 0x14dc33386d68047 0x17a414785f31022 0x3c0f380230006 0x16e2011c00b003e) (w 0x7c011867b11c2 0x492011c0190016 0x17e4055800b12de 0xae00c8013000a)) (q (w 0xa3c317879503a5 0x17ec00185e911c2 0x2c4b7800f0056 0x4c00285f90156) (w 0x176c00c802301a2 0x55c2fc40198026 0x642e5800b000e 0xae00c85ca8047))) (q (q (w 0x30426584fd04f1 0x1a04207806b0c9a 0x146c2a085530a6e 0x237c11c848d095e) (w 0x8423b825f0176 0x2c400786ad002e 0xfc2fa85e90026 0x17e400280b50032)) (q (w 0x5e005802b000e 0x2e00b800b0be5 0x116423b80090029 0x12c00f800b0776) (w 0xac00385f9000a 0x4c00c803f0046 0xc2f44005801e 0x2600285f6800f)))) (q (q (q (w 0x17e2005c96f0c5d 0x241dd80a90e1a 0xc441c28086801f 0x3e00788370762) (w 0x1d0c31c82650811 0x146c04987cb01c2 0x159c31f856f0cca 0x8bc254854d085a)) (q (w 0xc2418383cf10fe 0x11841cf8197089e 0x17a4358862f09a6 0x17e434f85f10006) (w 0x2400780a90816 0x3e002839c8007 0x1852009c00505b9 0x1423f4015800a))) (q (q (w 0x160028482802f 0x17ea00cc2f70bd1 0xc7440e401f8006 0x5609880148043) (w 0x17a2011c2350bd1 0x1cc2f4402b862a 0xbe17c85e8805b 0x8da01bc2fd0bd1)) (q (w 0xf6c084403b85c2 0x8416388df026a 0xfe3e584a8807b 0x35a023c2d50d85) (w 0x8c1d8404b87f2 0xaac047845e8047 0x17ca00dc01b0f0e 0x69c069404d81e6))))) (q (q (q (q (w 0xd4c1f98694809f 0x156002845c80a3 0x4e202cc85f0bb5 0x17d42f88751040a) (w 0x13602685f30b72 0x159c34e85630a5d 0x1a8202dc5fb086a 0x117a02fc5fb028a)) (q (w 0xda02ac05507ba 0x21d42ed4037838e 0x1a63f9803680cb 0xeda035c80b0031) (w 0xe4009406d838e 0xb401b82af0552 0x1540c888ec8027 0x61401b406f8026))) (q (q (w 0x4c02a806f055e 0x19423186e68027 0x159c34e803780b2 0x17ec0098059885e) (w 0x16401540138012 0x4e2fd80090026 0x6416587f30425 0x1d3200cc06b005e)) (q (w 0xac00c80658656 0x662fd80090026 0x20d402186ed0001 0x17c12e836b0f3a) (w 0x21a42b3863f0d3a 0x6216856909a6 0x15c16281e10415 0x420580410f3a)))) (q (q (q (w 0xcbc195805b04ba 0x1a742b784f30662 0x16e421685670c7e 0x10445540018b26) (w 0x159c31f825d0002 0x64009832b085a 0x422000c0090e9a 0x6ec00283d3004a)) (q (w 0x182000c5fb0002 0x1540cf88df03ba 0xac195802f005a 0x661e980228027) (w 0xaac46f803900a9 0x1d32011c2d5008e 0xaaa009c0010026 0x4c163880500d2))) (q (q (w 0x164000802b0046 0x17c446385f28027 0xf4c0a4801a8047 0x199401181bb000a) (w 0xb1c316842d0ade 0x19400080130042 0x19d2000c5fb0012 0x35423a837f03f6)) (q (w 0x10b42b3863f02de 0xcac3b880010656 0xd4c2ac40058002 0x176c14780050be2) (w 0x42168567000e 0x122c0278126800b 0x7840f185f10092 0x1ec43cc873d04ee)))))) (q (q (q (q (q (w 0x1c2ed85b9051e 0x159c31f86e5000a 0x4e000842d0ad2 0x2200dc3c90e49) (w 0xd4c3ff40138026 0xe2c07440238be2 0xad40f0814b06fe 0x1b9400385db051e)) (q (w 0x176c011842f0ace 0x142178569000e 0x1600480130002 0x39c1a3815903a9) (w 0x7f432988e5001e 0x1400088db0cc6 0x1f2c01988688027 0xa4c1a984b501be))) (q (q (w 0x6a402281708047 0x14400d851b0046 0x164c2f8806306a6 0x17d426986c91072) (w 0x18fc2b78665000e 0x16e421685690ace 0x6e00088db0026 0x19d2011c2630099)) (q (w 0x43c006806d0226 0x75c3c3831f08ae 0x3616581bb00ba 0x10b42b786650045) (w 0x446d801b001a 0x1542006c013000a 0x19c003803b03b2 0x14006803d0042)))) (q (q (q (w 0x3a000c0090002 0x146c042818101da 0xa2c181400582de 0x3bc01881f2801b) (w 0xfdc0d9804b0962 0x1a74352828907f2 0x15a436484d30ace 0x1a9403d81050856)) (q (w 0x10ac2b8849d0ad2 0xccc1fc84b108c6 0x70408c81be801f 0x6e0fb837e8027) (w 0x18fc0ff879d080d 0xa2c43940218d3a 0x176c04f800e8047 0x159c37285cb0e36))) (q (q (w 0x12fc002400f8866 0x1c3c01384270fd2 0x1a943648203105e 0x7842dc8209081a) (w 0x5bc06a837f0036 0x159c279863f001e 0x6ac21985690ade 0xfe400085cb0dce)) (q (w 0x14ba002c5f50bf6 0x159c34e80050d3a 0x1a8a002c5fb0856 0x142fa85f10356) (w 0x21ca002c0090bf6 0x3e2f980010e36 0x2842b3863f04b9 0xac41ff8401066e))))) (q (q (q (q (w 0x10b42b3869d0a5e 0x172a007c00f0be6 0x3c00085f30046 0x3e00485fb0e9a) (w 0x6600780190009 0x159c28d83530041 0x10cc00dc1ab0ad2 0xe7c20585cb0516)) (q (w 0x3c00080090bf6 0x5aa002c019000a 0x9dc007c123022a 0x134c352800d1072) (w 0x15a428d842f0ad2 0x8b400385cb085e 0x240028001000e 0x160f8838a8003))) (q (q (w 0x1872003c96f0e19 0x81c1e884a50f9a 0x15a4358819b0d92 0x10d42b481170856) (w 0xd5c0b0800e801b 0x360cd800d084e 0x34007c0010bf1 0x15a426986b10d4a)) (q (w 0x3600485cb085e 0x66040808302d9 0x129439f81ad0431 0x59a010c1ff0a92) (w 0x15a42698021032a 0x8621685670d3a 0xbac25e8029091d 0x5ac2138357013a)))) (q (q (q (w 0x91c124823f06ce 0x77c08f40118022 0x127400880210002 0x15c436484d30a32) (w 0x43cb842d0ad2 0x10b424b82008023 0xd5400d40118022 0x4400a842d084e)) (q (w 0x17ec008870d0002 0x563d4811a8023 0x1fac00dc24b0761 0x2c1dd841d006e) (w 0x541c280170c5e 0x159c24b86b10d3a 0x400780110ad2 0x101430c4011885a))) (q (q (w 0x184c000801f0c1a 0x6418740118022 0x92c09b8034802b 0xecc1d880530706) (w 0x3c38683bb12de 0x5200fc001002e 0x1adc1e783cd09a6 0x3340cb88a30ad2)) (q (w 0x7c30885ad085a 0x4008800d052e 0x5600d841c8023 0x1c00a83bb0e19) (w 0xe140078017000a 0x1bdc2fa80010022 0xc0054005801e 0x10b42b486b10bea))))))))) (q (q (q (w 0x3a002c00f000a 0xd92002c0050dee 0x1e1e7844d023a 0x664267807d0d6d) (w 0x83445780e3003a 0x374009400b86a6 0x2c04b81af0aea 0x1ac40038571093a)) (q (w 0x15a42a383530d92 0x1a742b78665115e 0x1ad2005c42d0ace 0x13c40638083007e) (w 0x15ac3da86c1089a 0x1ac40cd86c9078e 0x3e1a9842d0ad2 0x125c07181af0235))) (q (q (w 0x159c34e856f0cca 0x1ac41a986c9000e 0x62003c42d0ad2 0x67435b800b019a) (w 0x1c216856909a6 0x17ec00085f90816 0x1429180050be2 0xc20c40078002)) (q (w 0x17d2001c001000e 0xc0068297001e 0x142f880010bf2 0x12) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h93 : occ 93
  · have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
    have u29 := (R u93 Z1428 93)
    have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
    have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
    have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
    have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
    have u26 := (R (R (R Z4055 u48 48) u90 90) u112 112)
    have u27 := (R (R (R Z4069 u48 48) u91 91) u112 112)
    have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
    have u28 := (R u32 (R u27 (R u26 Z1376 26) 27) 32)
    have u33 := (R u97 Z1640 97)
    have good : Claims4 f yy_s2227492 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R Z1797 u67 67),Z2821,Z4155⟩,⟨(R u6 Z651 6),Z2049,(R (R Z3314 u96 96) u112 112),(R u6 Z651 6)⟩,⟨Z999,Z2329,Z3701,Z999⟩,⟨(R u93 Z1457 93),Z2678,Z3878,(R u93 Z1457 93)⟩⟩,⟨⟨(R u71 Z312 71),Z1851,(R Z2908 u119 119),(R u71 Z312 71)⟩,⟨(R u7 Z704 7),(R (R Z2141 u44 44) u58 58),Z3352,(R u7 Z704 7)⟩,⟨(R u70 Z1086 70),(R Z2376 u112 112),Z3750,(R u70 Z1086 70)⟩,⟨(R u93 Z1517 93),Z2712,Z4037,(R u93 Z1517 93)⟩⟩,⟨⟨Z474,(R u6 Z1918 6),(R (R Z3100 u122 122) u123 123),Z474⟩,⟨(R u1 Z804 1),(R (R Z2219 u105 105) u123 123),Z3505,(R u1 Z804 1)⟩,⟨(R u71 Z1139 71),Z2422,Z3805,(R u71 Z1139 71)⟩,⟨(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2757,Z4110,(R (R u32 (R Z1612 u28 28) 32) u64 64)⟩⟩,⟨⟨Z569,(R u7 Z1971 7),Z3211,Z569⟩,⟨(R u27 Z913 27),Z2276,Z3575,(R u27 Z913 27)⟩,⟨(R (R Z1210 u72 72) u96 96),(R u50 Z2551 50),Z3840,(R (R Z1210 u72 72) u96 96)⟩,⟨Z1746,(R Z2800 u114 114),Z4128,Z1746⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1820 u44 44) u52 52),Z2830,Z4159⟩,⟨(R u70 Z668 70),(R u57 Z2067 57),Z3318,(R u70 Z668 70)⟩,⟨Z1004,Z2339,Z3712,Z1004⟩,⟨(R u93 (R u89 Z1466 89) 93),Z2682,Z3883,(R u93 (R u89 Z1466 89) 93)⟩⟩,⟨⟨(R u1 Z373 1),(R u97 Z1883 97),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),(R u1 Z373 1)⟩,⟨(R u71 Z721 71),(R (R Z2164 u105 105) u122 122),Z3375,(R u71 Z721 71)⟩,⟨(R u70 Z1099 70),(R Z2381 u112 112),Z3775,(R u70 Z1099 70)⟩,⟨(R u32 (R u27 Z1540 27) 32),(R Z2724 u61 61),Z4042,(R u32 (R u27 Z1540 27) 32)⟩⟩,⟨⟨(R u27 Z490 27),(R u6 Z1925 6),Z3158,(R u27 Z490 27)⟩,⟨(R u26 Z856 26),Z2252,Z3519,(R u26 Z856 26)⟩,⟨(R u71 Z1150 71),(R Z2429 u112 112),Z3817,(R u71 Z1150 71)⟩,⟨(R u97 (R u65 Z1679 65) 97),(R u50 Z2765 50),Z4114,(R u97 (R u65 Z1679 65) 97)⟩⟩,⟨⟨Z577,(R u71 Z1988 71),(R (R (R Z3234 u59 59) u61 61) u64 64),Z577⟩,⟨(R (R (R Z945 u67 67) u81 81) u91 91),(R Z2299 u61 61),Z3616,(R (R (R Z945 u67 67) u81 81) u91 91)⟩,⟨(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3859,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58)⟩,⟨Z1763,Z2807,(R (R Z4132 u48 48) u112 112),Z1763⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1830,(R (R Z2881 u52 52) u64 64),Z4163⟩,⟨(R u70 Z677 70),(R u57 Z2080 57),Z3325,(R u70 Z677 70)⟩,⟨(R u93 Z1045 93),(R Z2353 u48 48),Z3718,(R u93 Z1045 93)⟩,⟨Z1481,Z2692,Z4020,Z1481⟩⟩,⟨⟨(R u26 Z431 26),(R u97 Z1890 97),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u26 Z431 26)⟩,⟨(R u71 Z729 71),Z2170,Z3382,(R u71 Z729 71)⟩,⟨Z1110,Z2398,Z3782,Z1110⟩,⟨(R u27 Z1552 27),(R (R (R Z2747 u113 113) u119 119) u125 125),Z4046,(R u27 Z1552 27)⟩⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),(R u70 Z1944 70),(R (R Z3183 u58 58) u61 61),(R (R (R Z524 u67 67) u73 73) u91 91)⟩,⟨(R (R (R (R Z895 u66 66) u81 81) u90 90) u114 114),Z2259,Z3563,(R (R (R (R Z895 u66 66) u81 81) u90 90) u114 114)⟩,⟨(R u32 Z1172 32),(R Z2433 u112 112),Z3827,(R u32 Z1172 32)⟩,⟨(R u50 Z1707 50),Z2777,Z4119,(R u50 Z1707 50)⟩⟩,⟨⟨(R (R Z601 u5 5) u29 29),(R u71 Z2002 71),(R (R (R Z3259 u119 119) u123 123) u125 125),(R (R Z601 u5 5) u29 29)⟩,⟨(R (R Z973 u28 28) u52 52),Z2306,Z3645,(R (R Z973 u28 28) u52 52)⟩,⟨(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),(R (R Z2616 u52 52) u59 59),Z3864,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59)⟩,⟨(R u97 Z1775 97),Z2811,(R (R Z4141 u48 48) u112 112),(R u97 Z1775 97)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1839,Z2902,Z4167⟩,⟨(R u7 Z695 7),Z2124,Z3335,(R u7 Z695 7)⟩,⟨(R u6 Z1071 6),Z2363,Z3735,(R u6 Z1071 6)⟩,⟨(R u32 Z1497 32),(R Z2696 u114 114),Z4029,(R u32 Z1497 32)⟩⟩,⟨⟨Z460,Z1905,Z3096,Z460⟩,⟨Z766,(R (R Z2194 u44 44) u59 59),Z3390,Z766⟩,⟨(R u7 Z1122 7),(R Z2406 u48 48),Z3787,(R u7 Z1122 7)⟩,⟨(R (R Z1585 u91 91) u96 96),(R (R (R Z2752 u113 113) u119 119) u125 125),(R (R Z4105 u48 48) u112 112),(R (R Z1585 u91 91) u96 96)⟩⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R u70 Z1950 70),(R (R Z3205 u122 122) u125 125),(R (R Z552 u28 28) u44 44)⟩,⟨Z902,Z2269,Z3569,Z902⟩,⟨Z1190,(R u57 Z2499 57),Z3833,Z1190⟩,⟨(R u97 Z1721 97),Z2787,Z4123,(R u97 Z1721 97)⟩⟩,⟨⟨(R u6 Z638 6),(R (R Z2033 u8 8) u48 48),Z3292,(R u6 Z638 6)⟩,⟨Z992,(R (R Z2325 u105 105) u125 125),Z3670,Z992⟩,⟨(R (R (R Z1423 u90 90) u91 91) u96 96),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3874,(R (R (R Z1423 u90 90) u91 91) u96 96)⟩,⟨(R u97 Z1783 97),Z2815,(R (R Z4145 u48 48) u112 112),(R u97 Z1783 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1799,Z2823,Z4156⟩,⟨(R u6 Z653 6),(R (R Z2059 u72 72) u112 112),(R (R Z3315 u96 96) u112 112),(R u6 Z653 6)⟩,⟨Z1000,Z2334,Z3707,Z1000⟩,⟨(R u93 (R u89 Z1459 89) 93),Z2679,Z3880,(R u93 (R u89 Z1459 89) 93)⟩⟩,⟨⟨(R u71 Z313 71),Z1852,(R Z2909 u119 119),(R u71 Z313 71)⟩,⟨(R u7 Z706 7),Z2154,Z3353,(R u7 Z706 7)⟩,⟨(R u70 Z1089 70),(R Z2377 u112 112),Z3756,(R u70 Z1089 70)⟩,⟨(R (R Z1533 u90 90) u96 96),Z2713,Z4038,(R (R Z1533 u90 90) u96 96)⟩⟩,⟨⟨(R u27 Z477 27),(R u6 Z1920 6),(R (R Z3101 u122 122) u123 123),(R u27 Z477 27)⟩,⟨(R u1 Z808 1),(R (R Z2220 u105 105) u123 123),Z3509,(R u1 Z808 1)⟩,⟨(R u71 Z1142 71),Z2424,Z3806,(R u71 Z1142 71)⟩,⟨(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u50 Z2758 50),Z4111,(R (R u32 (R Z1613 u28 28) 32) u64 64)⟩⟩,⟨⟨Z574,(R u7 Z1976 7),Z3231,Z574⟩,⟨(R u27 Z916 27),Z2278,Z3577,(R u27 Z916 27)⟩,⟨(R (R Z1213 u72 72) u96 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3841,(R (R Z1213 u72 72) u96 96)⟩,⟨Z1751,(R Z2801 u114 114),Z4129,Z1751⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1823 u44 44) u52 52),Z2859,Z4160⟩,⟨(R u70 Z670 70),(R u57 Z2070 57),Z3319,(R u70 Z670 70)⟩,⟨(R (R Z1025 u5 5) u29 29),Z2346,Z3713,(R (R Z1025 u5 5) u29 29)⟩,⟨(R u93 Z1468 93),Z2683,Z3884,(R u93 Z1468 93)⟩⟩,⟨⟨(R u1 Z377 1),(R u97 Z1884 97),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z377 1)⟩,⟨(R u71 Z723 71),(R (R Z2166 u105 105) u122 122),Z3376,(R u71 Z723 71)⟩,⟨(R u70 Z1102 70),Z2382,Z3776,(R u70 Z1102 70)⟩,⟨(R u32 (R u27 Z1541 27) 32),(R Z2725 u61 61),Z4043,(R u32 (R u27 Z1541 27) 32)⟩⟩,⟨⟨(R u27 Z493 27),(R u70 Z1935 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u27 Z493 27)⟩,⟨(R u50 Z858 50),Z2253,Z3524,(R u50 Z858 50)⟩,⟨(R u71 Z1153 71),(R Z2430 u112 112),Z3823,(R u71 Z1153 71)⟩,⟨(R (R (R u97 Z1687 97) u105 105) u113 113),(R u50 Z2766 50),(R (R Z4115 u48 48) u112 112),(R (R (R u97 Z1687 97) u105 105) u113 113)⟩⟩,⟨⟨Z578,(R u71 Z1993 71),(R (R Z3236 u59 59) u64 64),Z578⟩,⟨(R (R (R Z950 u67 67) u81 81) u91 91),(R Z2301 u61 61),Z3619,(R (R (R Z950 u67 67) u81 81) u91 91)⟩,⟨(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),Z2594,Z3860,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58)⟩,⟨(R (R Z1768 u3 3) u33 33),Z2808,Z4134,(R (R Z1768 u3 3) u33 33)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1831,Z2896,Z4164⟩,⟨(R u70 Z679 70),(R u57 Z2083 57),Z3328,(R u70 Z679 70)⟩,⟨(R (R Z1053 u69 69) u81 81),Z2360,Z3719,(R (R Z1053 u69 69) u81 81)⟩,⟨(R u32 (R u26 Z1492 26) 32),Z2693,(R (R Z4024 u48 48) u112 112),(R u32 (R u26 Z1492 26) 32)⟩⟩,⟨⟨(R u26 Z433 26),Z1892,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R u26 Z433 26)⟩,⟨(R u71 Z730 71),Z2181,Z3384,(R u71 Z730 71)⟩,⟨(R u7 Z1116 7),Z2399,Z3783,(R u7 Z1116 7)⟩,⟨(R u27 Z1553 27),(R (R (R Z2748 u113 113) u119 119) u125 125),Z4047,(R u27 Z1553 27)⟩⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),(R u70 Z1946 70),(R (R Z3184 u58 58) u64 64),(R (R (R Z526 u67 67) u73 73) u91 91)⟩,⟨(R (R (R (R Z896 u66 66) u81 81) u90 90) u114 114),Z2263,Z3564,(R (R (R (R Z896 u66 66) u81 81) u90 90) u114 114)⟩,⟨(R u32 Z1178 32),(R u57 (R u50 Z2490 50) 57),Z3828,(R u32 Z1178 32)⟩,⟨(R u50 Z1710 50),Z2781,Z4120,(R u50 Z1710 50)⟩⟩,⟨⟨(R u93 Z616 93),(R Z2005 u119 119),(R (R Z3260 u123 123) u125 125),(R u93 Z616 93)⟩,⟨(R (R Z975 u28 28) u52 52),Z2311,Z3656,(R (R Z975 u28 28) u52 52)⟩,⟨(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),(R (R Z2618 u52 52) u59 59),Z3866,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59)⟩,⟨Z1777,Z2812,(R (R Z4142 u48 48) u112 112),Z1777⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1842,Z2903,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z697 7),Z2126,Z3337,(R u7 Z697 7)⟩,⟨(R u6 Z1073 6),Z2365,Z3739,(R u6 Z1073 6)⟩,⟨(R u26 Z1499 26),(R Z2697 u114 114),Z4030,(R u26 Z1499 26)⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),(R u6 Z1909 6),Z3097,(R (R (R Z468 u66 66) u73 73) u90 90)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R Z2195 u44 44) u59 59),Z3432,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u7 Z1127 7),Z2419,Z3789,(R u7 Z1127 7)⟩,⟨(R u32 Z1589 32),Z2753,Z4107,(R u32 Z1589 32)⟩⟩,⟨⟨Z556,(R u70 Z1951 70),(R (R Z3206 u122 122) u125 125),Z556⟩,⟨Z905,(R Z2271 u112 112),Z3570,Z905⟩,⟨Z1193,(R u57 Z2503 57),Z3835,Z1193⟩,⟨(R u97 Z1724 97),Z2788,(R (R Z4124 u48 48) u112 112),(R u97 Z1724 97)⟩⟩,⟨⟨(R u6 Z644 6),(R (R Z2035 u8 8) u48 48),Z3295,(R u6 Z644 6)⟩,⟨Z993,(R Z2326 u125 125),Z3689,Z993⟩,⟨(R (R (R Z1424 u90 90) u91 91) u96 96),(R (R Z2644 u113 113) u123 123),Z3875,(R (R (R Z1424 u90 90) u91 91) u96 96)⟩,⟨(R u97 Z1784 97),Z2817,(R (R Z4146 u48 48) u112 112),(R u97 Z1784 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1800,Z2824,Z4157⟩,⟨(R u70 Z664 70),(R (R Z2062 u72 72) u112 112),(R (R Z3316 u96 96) u112 112),(R u70 Z664 70)⟩,⟨Z1001,Z2335,Z3708,Z1001⟩,⟨(R u93 (R u89 Z1460 89) 93),Z2680,Z3881,(R u93 (R u89 Z1460 89) 93)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1874 u5 5) u33 33),(R Z2910 u119 119),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z714 71),Z2158,Z3372,(R u71 Z714 71)⟩,⟨(R u70 Z1093 70),(R Z2378 u112 112),Z3757,(R u70 Z1093 70)⟩,⟨Z1534,(R Z2721 u61 61),Z4039,Z1534⟩⟩,⟨⟨(R u27 Z480 27),(R u6 Z1923 6),(R (R Z3102 u122 122) u123 123),(R u27 Z480 27)⟩,⟨Z845,(R (R Z2222 u105 105) u123 123),Z3512,Z845⟩,⟨(R u71 Z1144 71),Z2425,Z3810,(R u71 Z1144 71)⟩,⟨(R u97 (R u65 Z1670 65) 97),(R u50 Z2760 50),Z4112,(R u97 (R u65 Z1670 65) 97)⟩⟩,⟨⟨Z575,(R u7 Z1977 7),(R (R (R Z3232 u59 59) u61 61) u64 64),Z575⟩,⟨(R Z921 u3 3),Z2287,Z3579,(R Z921 u3 3)⟩,⟨(R (R Z1214 u72 72) u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3854,(R (R Z1214 u72 72) u96 96)⟩,⟨Z1752,(R Z2802 u114 114),Z4130,Z1752⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1824 u44 44) u52 52),Z2862,Z4161⟩,⟨(R u70 Z674 70),(R u57 Z2074 57),Z3320,(R u70 Z674 70)⟩,⟨(R u93 Z1032 93),Z2348,Z3715,(R u93 Z1032 93)⟩,⟨(R u93 (R u89 Z1471 89) 93),Z2690,Z3886,(R u93 (R u89 Z1471 89) 93)⟩⟩,⟨⟨(R u1 Z379 1),Z1886,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u1 Z379 1)⟩,⟨(R u71 Z726 71),(R (R Z2167 u105 105) u122 122),Z3378,(R u71 Z726 71)⟩,⟨(R u70 Z1103 70),Z2394,Z3778,(R u70 Z1103 70)⟩,⟨(R u32 Z1543 32),(R Z2726 u61 61),Z4044,(R u32 Z1543 32)⟩⟩,⟨⟨Z507,(R u70 Z1940 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z507⟩,⟨(R u50 (R u26 Z860 26) 50),Z2257,Z3525,(R u50 (R u26 Z860 26) 50)⟩,⟨(R Z1158 u119 119),(R Z2431 u112 112),Z3824,(R Z1158 u119 119)⟩,⟨Z1693,(R u50 Z2770 50),Z4117,Z1693⟩⟩,⟨⟨Z579,(R u71 Z1997 71),Z3247,Z579⟩,⟨Z951,(R Z2302 u61 61),Z3620,Z951⟩,⟨(R (R (R u26 Z1295 26) u28 28) u58 58),Z2606,Z3861,(R (R (R u26 Z1295 26) u28 28) u58 58)⟩,⟨(R u97 Z1773 97),Z2809,Z4136,(R u97 Z1773 97)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1834,Z2897,Z4165⟩,⟨Z682,(R Z2086 u33 33),Z3331,Z682⟩,⟨Z1057,Z2361,Z3721,Z1057⟩,⟨(R u32 (R u26 Z1493 26) 32),(R Z2694 u114 114),Z4026,(R u32 (R u26 Z1493 26) 32)⟩⟩,⟨⟨(R u26 Z437 26),(R u97 Z1895 97),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u26 Z437 26)⟩,⟨(R u71 Z732 71),(R (R Z2191 u44 44) u59 59),Z3385,(R u71 Z732 71)⟩,⟨(R u7 Z1118 7),Z2401,Z3784,(R u7 Z1118 7)⟩,⟨(R u93 Z1575 93),(R (R Z2750 u119 119) u125 125),Z4102,(R u93 Z1575 93)⟩⟩,⟨⟨Z527,(R u70 Z1947 70),Z3198,Z527⟩,⟨Z898,Z2264,Z3566,Z898⟩,⟨(R u32 Z1181 32),(R u57 (R u50 Z2493 50) 57),Z3829,(R u32 Z1181 32)⟩,⟨(R (R Z1715 u2 2) u33 33),Z2782,Z4121,(R (R Z1715 u2 2) u33 33)⟩⟩,⟨⟨(R u93 Z622 93),Z2017,(R (R (R Z3263 u119 119) u123 123) u125 125),(R u93 Z622 93)⟩,⟨Z981,Z2317,Z3661,Z981⟩,⟨Z1421,Z2630,Z3868,Z1421⟩,⟨Z1778,Z2813,(R (R Z4143 u48 48) u112 112),Z1778⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1846,(R Z2906 u119 119),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z701 7),(R (R Z2138 u44 44) u58 58),Z3339,(R u7 Z701 7)⟩,⟨(R u6 Z1074 6),Z2372,Z3746,(R u6 Z1074 6)⟩,⟨(R u26 Z1500 26),(R Z2699 u114 114),Z4031,(R u26 Z1500 26)⟩⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),(R u6 Z1912 6),Z3098,(R (R (R Z471 u66 66) u73 73) u90 90)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z2196 u59 59),Z3445,(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨(R u7 Z1129 7),Z2420,Z3801,(R u7 Z1129 7)⟩,⟨(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u50 Z2754 50),Z4108,(R (R u32 (R Z1609 u28 28) 32) u64 64)⟩⟩,⟨⟨Z563,Z1952,(R (R Z3207 u122 122) u125 125),Z563⟩,⟨(R u27 Z907 27),(R Z2274 u112 112),Z3572,(R u27 Z907 27)⟩,⟨Z1196,(R u57 Z2506 57),Z3837,Z1196⟩,⟨Z1730,Z2793,Z4126,Z1730⟩⟩,⟨⟨(R u6 Z648 6),Z2040,Z3301,(R u6 Z648 6)⟩,⟨Z996,(R (R Z2327 u105 105) u125 125),Z3694,Z996⟩,⟨(R u93 (R u89 Z1455 89) 93),(R (R Z2645 u119 119) u123 123),Z3876,(R u93 (R u89 Z1455 89) 93)⟩,⟨(R u97 Z1786 97),Z2818,Z4153,(R u97 Z1786 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1803,Z2829,Z4158⟩,⟨(R u70 Z667 70),(R (R Z2063 u72 72) u112 112),Z3317,(R u70 Z667 70)⟩,⟨Z1003,Z2337,Z3710,Z1003⟩,⟨(R u93 (R u89 Z1465 89) 93),Z2681,Z3882,(R u93 (R u89 Z1465 89) 93)⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1875 u5 5) u33 33),(R u57 Z2926 57),(R u1 Z370 1)⟩,⟨(R u71 Z720 71),Z2161,Z3373,(R u71 Z720 71)⟩,⟨(R u70 Z1097 70),(R Z2379 u112 112),Z3763,(R u70 Z1097 70)⟩,⟨(R u32 (R u27 Z1539 27) 32),(R Z2722 u61 61),(R (R Z4040 u48 48) u112 112),(R u32 (R u27 Z1539 27) 32)⟩⟩,⟨⟨(R u27 Z484 27),(R u6 Z1924 6),(R Z3103 u123 123),(R u27 Z484 27)⟩,⟨(R u50 (R u26 Z854 26) 50),Z2251,Z3515,(R u50 (R u26 Z854 26) 50)⟩,⟨(R u71 Z1148 71),Z2427,Z3816,(R u71 Z1148 71)⟩,⟨(R u97 (R u65 Z1673 65) 97),(R u50 Z2764 50),Z4113,(R u97 (R u65 Z1673 65) 97)⟩⟩,⟨⟨Z576,(R u7 Z1978 7),(R (R (R Z3233 u59 59) u61 61) u64 64),Z576⟩,⟨Z931,(R Z2297 u61 61),Z3613,Z931⟩,⟨(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3858,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58)⟩,⟨Z1754,(R Z2805 u114 114),Z4131,Z1754⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1828,(R (R Z2880 u52 52) u64 64),Z4162⟩,⟨(R u70 Z676 70),(R u57 Z2076 57),Z3321,(R u70 Z676 70)⟩,⟨(R u93 Z1039 93),(R Z2351 u48 48),Z3716,(R u93 Z1039 93)⟩,⟨(R (R u93 Z1478 93) u125 125),Z2691,Z4015,(R (R u93 Z1478 93) u125 125)⟩⟩,⟨⟨Z421,(R u97 Z1889 97),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z421⟩,⟨(R u71 Z727 71),(R (R Z2168 u105 105) u122 122),Z3380,(R u71 Z727 71)⟩,⟨Z1105,Z2396,Z3780,Z1105⟩,⟨(R u32 Z1544 32),Z2736,Z4045,(R u32 Z1544 32)⟩⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),(R u70 Z1941 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,⟨(R u50 (R u26 Z863 26) 50),Z2258,Z3550,(R u50 (R u26 Z863 26) 50)⟩,⟨Z1163,(R Z2432 u112 112),Z3826,Z1163⟩,⟨(R u50 Z1705 50),(R u50 Z2771 50),Z4118,(R u50 Z1705 50)⟩⟩,⟨⟨Z580,(R u71 Z1999 71),(R (R (R Z3258 u119 119) u123 123) u125 125),Z580⟩,⟨Z952,Z2304,Z3635,Z952⟩,⟨(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R (R Z2615 u52 52) u59 59),Z3862,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59)⟩,⟨(R u97 Z1774 97),Z2810,Z4138,(R u97 Z1774 97)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1837,Z2899,Z4166⟩,⟨(R u7 Z694 7),Z2117,Z3333,(R u7 Z694 7)⟩,⟨(R u6 Z1063 6),Z2362,Z3733,(R u6 Z1063 6)⟩,⟨(R u32 (R u26 Z1494 26) 32),(R Z2695 u114 114),Z4027,(R u32 (R u26 Z1494 26) 32)⟩⟩,⟨⟨(R u26 Z440 26),(R Z1902 u69 69),Z3095,(R u26 Z440 26)⟩,⟨Z735,(R (R Z2193 u44 44) u59 59),Z3388,Z735⟩,⟨(R u7 Z1120 7),(R Z2404 u48 48),Z3786,(R u7 Z1120 7)⟩,⟨(R u93 Z1576 93),(R (R Z2751 u113 113) u125 125),Z4103,(R u93 Z1576 93)⟩⟩,⟨⟨Z529,(R u70 Z1949 70),Z3200,Z529⟩,⟨(R u27 Z900 27),Z2265,Z3568,(R u27 Z900 27)⟩,⟨(R Z1186 u8 8),(R u57 (R u50 Z2497 50) 57),Z3830,(R Z1186 u8 8)⟩,⟨(R u97 Z1720 97),Z2783,Z4122,(R u97 Z1720 97)⟩⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z2023,Z3291,(R (R Z628 u69 69) u73 73)⟩,⟨Z987,(R (R Z2323 u105 105) u125 125),Z3663,Z987⟩,⟨(R (R (R Z1422 u90 90) u91 91) u96 96),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3873,(R (R (R Z1422 u90 90) u91 91) u96 96)⟩,⟨Z1780,Z2814,(R (R Z4144 u48 48) u112 112),Z1780⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1848,(R Z2907 u119 119),(R u71 Z311 71)⟩,⟨(R u7 Z703 7),(R (R Z2140 u44 44) u58 58),Z3341,(R u7 Z703 7)⟩,⟨(R u6 Z1077 6),Z2374,Z3749,(R u6 Z1077 6)⟩,⟨(R u93 Z1516 93),Z2700,Z4036,(R u93 Z1516 93)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),(R u6 Z1915 6),(R (R Z3099 u122 122) u123 123),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R (R Z2217 u105 105) u123 123),Z3500,(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨(R u7 Z1130 7),Z2421,Z3803,(R u7 Z1130 7)⟩,⟨(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2755,Z4109,(R (R u32 (R Z1610 u28 28) 32) u64 64)⟩⟩,⟨⟨Z568,Z1958,(R (R Z3209 u122 122) u125 125),Z568⟩,⟨Z911,(R Z2275 u112 112),Z3574,Z911⟩,⟨Z1202,(R u50 Z2548 50),Z3839,Z1202⟩,⟨(R (R Z1745 u66 66) u114 114),Z2794,Z4127,(R (R Z1745 u66 66) u114 114)⟩⟩,⟨⟨(R u6 Z650 6),Z2043,(R (R Z3313 u96 96) u112 112),(R u6 Z650 6)⟩,⟨Z998,(R (R Z2328 u105 105) u125 125),Z3696,Z998⟩,⟨(R u93 Z1456 93),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3877,(R u93 Z1456 93)⟩,⟨Z1789,Z2820,Z4154,Z1789⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    exact refute (finish_target 6 217 checked0 yy_prog1 yy_ready1)
  · have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
    have u29 := (R (R (R Z4082 u48 48) u93 93) u112 112)
    have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3883,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1095 70),Z1905,Z2815⟩,⟨⟨Z480,Z4113,Z480,Z480⟩,(R u89 Z1350 89),Z2154,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u70 Z677 70),Z1499,Z2348,Z3488⟩,⟨Z916,Z1749,Z2680,Z3718⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4030,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),(R u70 Z1949 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z524 u67 67),Z4131,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u32 Z1382 32),(R (R Z2193 u44 44) u59 59),(R (R Z3315 u96 96) u112 112)⟩,⟨(R u71 Z717 71),(R u29 Z1545 29),Z2394,Z3531⟩,⟨Z952,Z1789,Z2713,Z3778⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4051,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1186 u8 8),(R u71 Z1997 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z579,Z4158,Z579,Z579⟩,Z1409,Z2259,Z3341⟩,⟨Z792,(R (R u32 Z1611 32) u64 64),(R Z2432 u112 112),Z3591⟩,⟨Z999,Z1832,(R u50 Z2758 50),Z3825⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4071,(R Z446 u2 2),(R Z446 u2 2)⟩,(R (R Z1292 u25 25) u58 58),(R u57 Z2076 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u6 Z641 6),(R (R u29 (R Z1454 u25 25) 29) u61 61),(R Z2297 u61 61),Z3412⟩,⟨(R u50 Z863 50),(R u50 Z1699 50),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3654⟩,⟨(R (R Z1056 u69 69) u93 93),Z1851,Z2788,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4015,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1102 70),(R u6 Z1920 6),Z2820⟩,⟨⟨Z493,Z4118,Z493,Z493⟩,Z1356,(R (R Z2164 u105 105) u122 122),Z3247⟩,⟨(R u7 Z688 7),(R (R Z1529 u93 93) u96 96),Z2360,Z3500⟩,⟨Z925,Z1760,Z2690,Z3724⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4036,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1142 71),Z1958,Z2900⟩,⟨⟨Z538,Z4139,Z538,Z538⟩,(R u32 Z1386 32),Z2201,Z3319⟩,⟨(R u71 Z726 71),(R u29 Z1550 29),Z2399,Z3564⟩,⟨(R Z976 u52 52),(R Z1798 u67 67),(R Z2725 u61 61),Z3784⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),(R (R Z4055 u48 48) u112 112),(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,Z1202,Z2011,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u29 Z596 29),Z4162,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1416,Z2269,Z3375⟩,⟨(R u65 Z821 65),(R u1 Z1644 1),(R u57 (R u50 Z2496 50) 57),Z3614⟩,⟨Z1003,Z1836,Z2762,Z3829⟩⟩,⟨⟨⟨Z454,Z4075,Z454,Z454⟩,(R u89 Z1298 89),(R u57 Z2083 57),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u6 Z648 6),(R u32 (R u29 Z1484 29) 32),(R (R Z2323 u105 105) u125 125),Z3427⟩,⟨Z882,(R u50 Z1710 50),Z2606,Z3670⟩,⟨(R u6 Z1065 6),(R Z1874 u5 5),(R Z2801 u114 114),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4021,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1113 7),(R u6 Z1925 6),Z2829⟩,⟨⟨Z506,Z4122,Z506,Z506⟩,(R Z1373 u123 123),(R (R Z2168 u105 105) u122 122),(R (R Z3261 u119 119) u125 125)⟩,⟨(R u7 Z697 7),(R u32 (R u29 Z1536 29) 32),Z2365,Z3509⟩,⟨Z933,(R Z1772 u3 3),(R Z2694 u114 114),Z3739⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4040 u48 48) u112 112),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1153 71),(R u7 Z1971 7),(R Z2907 u119 119)⟩,⟨⟨Z556,(R (R Z4144 u48 48) u112 112),Z556,Z556⟩,Z1390,(R (R Z2220 u105 105) u123 123),Z3325⟩,⟨(R u71 Z732 71),Z1579,Z2419,Z3570⟩,⟨Z982,(R (R Z1820 u44 44) u52 52),(R (R Z2750 u119 119) u125 125),Z3792⟩⟩,⟨⟨⟨Z428,Z4060,Z428,Z428⟩,(R u121 (R u89 Z1246 89) 121),(R (R Z2035 u8 8) u48 48),Z3098⟩,⟨⟨Z613,Z4166,Z613,Z613⟩,(R Z1423 u96 96),(R Z2274 u112 112),Z3382⟩,⟨(R u89 (R u65 Z832 65) 89),(R u65 Z1670 65),(R u57 Z2503 57),Z3620⟩,⟨(R u29 Z1022 29),Z1840,Z2768,Z3837⟩⟩,⟨⟨⟨Z463,Z4104,Z463,Z463⟩,Z1312,Z2124,Z3200⟩,⟨(R u70 Z661 70),(R u29 Z1488 29),(R (R Z2328 u105 105) u125 125),Z3441⟩,⟨Z898,Z1730,Z2630,Z3706⟩,⟨(R u6 Z1074 6),Z1886,Z2807,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4026,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1122 7),(R u70 Z1941 70),Z2863⟩,⟨⟨Z516,Z4127,Z516,Z516⟩,Z1378,Z2183,Z3295⟩,⟨(R u7 Z704 7),(R u32 Z1540 32),(R Z2379 u112 112),Z3519⟩,⟨Z942,Z1778,(R Z2699 u114 114),Z3757⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4045,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1172 32),(R u7 Z1978 7),(R u57 Z2926 57)⟩,⟨⟨Z575,Z4154,Z575,Z575⟩,(R u32 Z1394 32),Z2252,Z3333⟩,⟨(R (R Z761 u8 8) u48 48),(R (R Z1584 u93 93) u96 96),Z2424,Z3577⟩,⟨Z989,Z1827,(R u50 Z2754 50),Z3810⟩⟩,⟨⟨⟨Z437,Z4066,Z437,Z437⟩,(R u121 (R u89 Z1258 89) 121),(R u57 Z2067 57),(R (R Z3102 u122 122) u123 123)⟩,⟨(R (R Z632 u69 69) u93 93),(R u29 (R Z1449 u25 25) 29),Z2278,Z3388⟩,⟨(R u50 Z854 50),Z1693,(R u50 Z2548 50),Z3644⟩,⟨Z1037,Z1847,Z2781,Z3854⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4109,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2140 u44 44) u58 58),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u70 Z670 70),(R u32 Z1493 32),Z2336,Z3462⟩,⟨Z905,(R (R Z1744 u66 66) u114 114),(R (R Z2645 u119 119) u123 123),Z3712⟩,⟨(R u70 Z1086 70),Z1895,Z2811,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),(R u6 Z1912 6),Z2817⟩,⟨⟨Z481,Z4114,Z481,Z481⟩,(R u89 Z1351 89),Z2156,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u70 Z679 70),Z1525,(R Z2351 u48 48),Z3489⟩,⟨(R Z919 u3 3),Z1751,Z2681,Z3719⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4031,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1130 7),(R u70 Z1950 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z526 u67 67),(R (R Z4132 u48 48) u112 112),(R Z526 u67 67),(R Z526 u67 67)⟩,Z1383,(R (R Z2194 u44 44) u59 59),(R (R Z3316 u96 96) u112 112)⟩,⟨(R u71 Z720 71),(R u29 Z1546 29),Z2395,Z3539⟩,⟨Z954,(R Z1794 u67 67),(R Z2721 u61 61),Z3780⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z4052,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,Z1190,(R u71 Z1999 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z580,Z4159,Z580,Z580⟩,Z1410,Z2263,Z3352⟩,⟨(R u1 Z795 1),(R (R u32 Z1612 32) u64 64),(R Z2433 u112 112),Z3593⟩,⟨Z1000,Z1833,(R u50 Z2759 50),Z3826⟩⟩,⟨⟨⟨Z450,Z4072,Z450,Z450⟩,(R (R Z1293 u25 25) u58 58),(R u57 Z2078 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u6 Z642 6),Z1481,(R Z2299 u61 61),Z3415⟩,⟨(R Z866 u2 2),(R u50 Z1701 50),(R (R u50 Z2566 50) u58 58),Z3656⟩,⟨Z1057,Z1852,Z2793,Z3862⟩⟩⟩,⟨⟨⟨⟨Z161,Z4016,Z161,Z161⟩,(R u70 Z1103 70),(R u6 Z1921 6),Z2821⟩,⟨⟨(R Z495 u3 3),Z4119,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u89 Z1360 89),(R Z2165 u105 105),(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨(R u7 Z691 7),(R (R Z1530 u93 93) u96 96),Z2361,Z3501⟩,⟨Z928,Z1763,Z2691,Z3733⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4037,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),(R u7 Z1965 7),Z2902⟩,⟨⟨(R Z551 u44 44),(R (R Z4141 u48 48) u112 112),(R Z551 u44 44),(R Z551 u44 44)⟩,(R u32 Z1387 32),Z2203,Z3320⟩,⟨(R u71 Z727 71),Z1552,Z2401,Z3566⟩,⟨(R Z977 u52 52),Z1799,(R Z2726 u61 61),Z3786⟩⟩,⟨⟨⟨Z421,Z4057,Z421,Z421⟩,(R (R Z1210 u72 72) u96 96),Z2017,Z3095⟩,⟨⟨(R u29 Z599 29),Z4163,(R u29 Z599 29),(R u29 Z599 29)⟩,Z1417,(R Z2270 u112 112),Z3376⟩,⟨(R u65 Z824 65),(R u1 Z1647 1),(R u57 (R u50 Z2497 50) 57),Z3615⟩,⟨Z1004,Z1837,(R u50 Z2764 50),Z3830⟩⟩,⟨⟨⟨Z457,Z4076,Z457,Z457⟩,(R u89 Z1301 89),Z2086,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u6 Z650 6),(R u32 (R u29 Z1485 29) 32),(R (R Z2325 u105 105) u125 125),Z3432⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1715 u2 2),(R (R Z2615 u52 52) u59 59),Z3689⟩,⟨(R u6 Z1067 6),(R Z1875 u5 5),(R Z2802 u114 114),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4022,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1116 7),(R u70 Z1935 70),Z2832⟩,⟨⟨Z507,Z4123,Z507,Z507⟩,Z1375,(R Z2169 u122 122),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨(R u7 Z700 7),(R u32 (R u29 Z1537 29) 32),Z2372,Z3512⟩,⟨Z935,Z1774,(R Z2695 u114 114),Z3746⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4042,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1158 u119 119),(R u7 Z1974 7),(R Z2908 u119 119)⟩,⟨⟨Z561,(R (R Z4145 u48 48) u112 112),Z561,Z561⟩,Z1391,(R Z2221 u123 123),Z3327⟩,⟨Z735,(R (R Z1581 u93 93) u96 96),Z2420,Z3572⟩,⟨Z985,(R (R Z1823 u44 44) u52 52),(R (R Z2751 u113 113) u125 125),Z3801⟩⟩,⟨⟨⟨Z431,Z4061,Z431,Z431⟩,(R u121 (R u89 Z1251 89) 121),Z2049,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z619,Z4167,Z619,Z619⟩,(R Z1424 u96 96),(R Z2275 u112 112),Z3384⟩,⟨(R u89 (R u65 Z835 65) 89),(R u65 Z1673 65),(R u57 Z2505 57),Z3633⟩,⟨(R Z1027 u5 5),Z1841,(R u50 Z2770 50),Z3839⟩⟩,⟨⟨⟨Z466,(R (R Z4105 u48 48) u112 112),Z466,Z466⟩,(R Z1321 u122 122),Z2126,Z3204⟩,⟨(R u70 Z664 70),(R u29 Z1490 29),Z2329,Z3443⟩,⟨Z900,(R Z1741 u66 66),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3707⟩,⟨(R u6 Z1076 6),Z1889,Z2808,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4027,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1124 7),(R u70 Z1944 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z519,Z4128,Z519,Z519⟩,Z1379,Z2185,Z3301⟩,⟨(R u7 Z706 7),(R u32 Z1541 32),(R Z2381 u112 112),Z3521⟩,⟨(R Z945 u67 67),Z1780,Z2700,Z3763⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4046,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u32 Z1174 32),(R u71 Z1988 71),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z576,Z4155,Z576,Z576⟩,Z1395,Z2253,Z3335⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u32 Z1589 32),Z2425,Z3578⟩,⟨Z993,Z1828,Z2755,Z3816⟩⟩,⟨⟨⟨Z440,Z4067,Z440,Z440⟩,(R (R u89 Z1263 89) u93 93),(R u57 Z2070 57),(R Z3103 u123 123)⟩,⟨Z633,(R (R u29 (R Z1450 u25 25) 29) u61 61),Z2280,Z3390⟩,⟨Z856,Z1694,(R u50 Z2551 50),Z3645⟩,⟨Z1043,Z1848,Z2782,Z3858⟩⟩,⟨⟨⟨Z474,Z4110,Z474,Z474⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2141 u44 44) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u70 Z673 70),(R u32 Z1494 32),Z2337,Z3467⟩,⟨Z907,(R (R Z1745 u66 66) u114 114),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3713⟩,⟨(R u70 Z1089 70),(R Z1900 u69 69),Z2812,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1099 70),(R u6 Z1915 6),Z2818⟩,⟨⟨Z484,(R (R Z4115 u48 48) u112 112),Z484,Z484⟩,Z1353,Z2158,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z682,Z1526,(R Z2353 u48 48),Z3495⟩,⟨(R Z921 u3 3),Z1752,Z2682,Z3721⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4032,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1132,(R u70 Z1951 70),Z2896⟩,⟨⟨Z527,Z4134,Z527,Z527⟩,Z1384,(R (R Z2195 u44 44) u59 59),Z3317⟩,⟨(R u71 Z721 71),(R u29 Z1547 29),Z2396,Z3550⟩,⟨(R Z973 u52 52),(R Z1795 u67 67),(R Z2722 u61 61),Z3782⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4053,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1193,(R u71 Z2002 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u29 Z586 29),Z4160,(R u29 Z586 29),(R u29 Z586 29)⟩,Z1411,Z2264,Z3372⟩,⟨(R u1 Z798 1),(R (R u32 Z1613 32) u64 64),(R u57 (R u50 Z2490 50) 57),Z3596⟩,⟨Z1001,Z1834,(R u50 Z2760 50),Z3827⟩⟩,⟨⟨⟨Z451,Z4073,Z451,Z451⟩,(R Z1295 u58 58),(R u57 Z2080 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u6 Z644 6),(R u32 (R u29 Z1482 29) 32),Z2304,Z3417⟩,⟨Z872,(R u50 Z1705 50),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3661⟩,⟨(R u6 Z1060 6),Z1860,Z2794,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4017,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1105,(R u6 Z1923 6),Z2823⟩,⟨⟨(R Z496 u3 3),Z4120,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u89 Z1362 89),(R (R Z2166 u105 105) u122 122),(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨(R u7 Z694 7),Z1534,Z2362,Z3505⟩,⟨Z929,(R Z1768 u3 3),Z2692,Z3735⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4038,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1148 71),(R u7 Z1967 7),Z2903⟩,⟨⟨(R Z552 u44 44),(R (R Z4142 u48 48) u112 112),(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 Z1388 32),(R (R Z2217 u105 105) u123 123),Z3321⟩,⟨(R u71 Z729 71),Z1553,(R Z2404 u48 48),Z3568⟩,⟨Z978,Z1800,(R (R (R Z2747 u113 113) u119 119) u125 125),Z3787⟩⟩,⟨⟨⟨Z424,Z4058,Z424,Z424⟩,(R (R Z1213 u72 72) u96 96),Z2023,Z3096⟩,⟨⟨(R Z602 u5 5),Z4164,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,(R Z2271 u112 112),Z3378⟩,⟨(R u89 (R u65 Z826 65) 89),(R u1 Z1649 1),(R u57 Z2499 57),Z3616⟩,⟨(R u29 Z1013 29),Z1838,(R u50 Z2765 50),Z3833⟩⟩,⟨⟨⟨Z459,Z4102,Z459,Z459⟩,(R u89 Z1303 89),Z2117,Z3198⟩,⟨(R u6 Z651 6),(R u29 Z1486 29),(R Z2326 u125 125),Z3433⟩,⟨(R (R Z895 u66 66) u114 114),Z1721,(R (R Z2616 u52 52) u59 59),Z3690⟩,⟨(R u6 Z1071 6),Z1880,(R Z2804 u114 114),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4023,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1118 7),(R u70 Z1938 70),Z2859⟩,⟨⟨Z510,(R (R Z4124 u48 48) u112 112),Z510,Z510⟩,(R u32 Z1376 32),Z2170,Z3291⟩,⟨(R u7 Z701 7),(R u32 (R u29 Z1538 29) 32),Z2374,Z3515⟩,⟨Z937,Z1775,(R Z2696 u114 114),Z3749⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4043,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1163,(R u7 Z1976 7),(R Z2909 u119 119)⟩,⟨⟨Z568,(R (R Z4146 u48 48) u112 112),Z568,Z568⟩,(R u32 Z1392 32),(R (R Z2222 u105 105) u123 123),Z3328⟩,⟨(R u32 Z745 32),(R (R Z1582 u93 93) u96 96),Z2421,Z3574⟩,⟨Z986,(R (R Z1825 u44 44) u52 52),(R (R (R Z2752 u113 113) u119 119) u125 125),Z3803⟩⟩,⟨⟨⟨Z433,Z4062,Z433,Z433⟩,(R u121 (R u89 Z1252 89) 121),(R (R Z2059 u72 72) u112 112),(R (R Z3100 u122 122) u123 123)⟩,⟨(R (R Z627 u69 69) u93 93),(R Z1426 u96 96),Z2276,Z3385⟩,⟨Z845,(R u65 Z1679 65),(R u57 Z2506 57),Z3641⟩,⟨Z1031,Z1845,(R u50 Z2771 50),Z3840⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4107,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1322,Z2135,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u70 Z667 70),(R u29 Z1491 29),Z2334,Z3445⟩,⟨Z902,(R (R Z1742 u66 66) u114 114),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3708⟩,⟨(R u6 Z1077 6),Z1890,Z2809,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4028,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1126 7),(R u70 Z1946 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z521 u67 67),Z4129,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u32 Z1380 32),Z2188,(R (R Z3313 u96 96) u112 112)⟩,⟨Z709,(R u32 Z1543 32),Z2382,Z3522⟩,⟨(R Z950 u67 67),Z1784,Z2704,Z3775⟩⟩,⟨⟨⟨(R Z391 u25 25),Z4047,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u32 Z1178 32),(R u71 Z1991 71),Z3052⟩,⟨⟨Z577,Z4156,Z577,Z577⟩,Z1404,Z2257,Z3337⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R u32 Z1609 32) u64 64),Z2427,Z3579⟩,⟨Z994,Z1829,Z2756,Z3823⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4068,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1269,(R u57 Z2072 57),Z3158⟩,⟨(R u6 Z635 6),(R (R u29 (R Z1451 u25 25) 29) u61 61),Z2289,Z3408⟩,⟨(R u50 Z858 50),(R u50 Z1696 50),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3651⟩,⟨(R (R Z1051 u69 69) u93 93),Z1849,Z2783,Z3859⟩⟩,⟨⟨⟨Z477,Z4111,Z477,Z477⟩,(R (R Z1346 u25 25) u59 59),(R Z2142 u58 58),Z3211⟩,⟨(R u70 Z674 70),(R u32 Z1496 32),Z2339,Z3469⟩,⟨Z911,Z1746,Z2678,Z3715⟩,⟨(R u70 Z1091 70),(R Z1901 u69 69),Z2813,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),(R u6 Z1918 6),Z2819⟩,⟨⟨Z490,Z4117,Z490,Z490⟩,Z1354,Z2161,(R (R Z3236 u59 59) u64 64)⟩,⟨Z686,(R (R Z1528 u93 93) u96 96),Z2354,Z3498⟩,⟨(R Z924 u3 3),Z1754,Z2683,Z3722⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4033,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1139 71),Z1952,Z2897⟩,⟨⟨Z528,Z4136,Z528,Z528⟩,Z1385,(R Z2196 u59 59),Z3318⟩,⟨(R u71 Z723 71),(R u29 Z1549 29),Z2398,Z3563⟩,⟨(R Z975 u52 52),(R Z1797 u67 67),(R Z2724 u61 61),Z3783⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z4054,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,Z1196,(R Z2005 u119 119),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u29 Z590 29),Z4161,(R u29 Z590 29),(R u29 Z590 29)⟩,Z1415,Z2265,Z3373⟩,⟨(R u1 Z804 1),Z1640,(R u57 (R u50 Z2493 50) 57),Z3613⟩,⟨Z1002,Z1835,Z2761,Z3828⟩⟩,⟨⟨⟨Z453,Z4074,Z453,Z453⟩,(R u89 Z1296 89),(R u57 Z2081 57),(R (R Z3182 u61 61) u64 64)⟩,⟨(R u6 Z647 6),(R u32 (R u29 Z1483 29) 32),Z2317,Z3425⟩,⟨Z873,(R u50 Z1707 50),Z2594,Z3663⟩,⟨(R u6 Z1063 6),Z1869,(R Z2800 u114 114),Z3864⟩⟩⟩,⟨⟨⟨⟨Z187,Z4020,Z187,Z187⟩,Z1110,(R u6 Z1924 6),Z2824⟩,⟨⟨Z504,Z4121,Z504,Z504⟩,Z1365,(R (R Z2167 u105 105) u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z695 7),(R u32 (R u29 Z1535 29) 32),Z2363,Z3508⟩,⟨Z931,(R Z1769 u3 3),Z2693,Z3737⟩⟩,⟨⟨⟨Z368,Z4039,Z368,Z368⟩,(R u71 Z1150 71),(R u7 Z1968 7),(R Z2906 u119 119)⟩,⟨⟨(R Z553 u44 44),(R (R Z4143 u48 48) u112 112),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1389,(R (R Z2219 u105 105) u123 123),Z3323⟩,⟨(R u71 Z730 71),Z1578,(R Z2406 u48 48),Z3569⟩,⟨Z981,Z1803,(R (R (R Z2748 u113 113) u119 119) u125 125),Z3789⟩⟩,⟨⟨⟨Z425,Z4059,Z425,Z425⟩,(R (R Z1214 u72 72) u96 96),(R (R Z2033 u8 8) u48 48),Z3097⟩,⟨⟨Z610,Z4165,Z610,Z610⟩,(R Z1422 u96 96),(R Z2272 u112 112),Z3380⟩,⟨(R u65 Z830 65),(R u1 Z1655 1),(R u57 Z2502 57),Z3619⟩,⟨(R u29 Z1019 29),Z1839,(R u50 Z2766 50),Z3835⟩⟩,⟨⟨⟨Z460,Z4103,Z460,Z460⟩,Z1307,Z2122,Z3199⟩,⟨(R u6 Z653 6),(R u29 Z1487 29),(R (R Z2327 u105 105) u125 125),Z3434⟩,⟨(R (R Z896 u66 66) u114 114),Z1724,(R (R Z2618 u52 52) u59 59),Z3696⟩,⟨(R u6 Z1073 6),Z1883,(R Z2805 u114 114),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R Z4024 u48 48) u112 112),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1120 7),(R u70 Z1940 70),Z2862⟩,⟨⟨Z513,Z4126,Z513,Z513⟩,Z1377,Z2181,Z3292⟩,⟨(R u7 Z703 7),(R u32 Z1539 32),(R Z2377 u112 112),Z3517⟩,⟨Z939,Z1777,(R Z2697 u114 114),Z3756⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4044,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1168 32),(R u7 Z1977 7),(R Z2910 u119 119)⟩,⟨⟨Z574,Z4153,Z574,Z574⟩,(R u32 Z1393 32),Z2251,Z3331⟩,⟨(R u32 Z751 32),(R (R Z1583 u93 93) u96 96),Z2422,Z3575⟩,⟨Z987,Z1826,Z2753,Z3806⟩⟩,⟨⟨⟨Z434,Z4065,Z434,Z434⟩,(R u121 (R u89 Z1257 89) 121),(R (R Z2061 u72 72) u112 112),(R (R Z3101 u122 122) u123 123)⟩,⟨(R (R Z631 u69 69) u93 93),(R u29 Z1430 29),Z2277,Z3386⟩,⟨Z847,(R (R Z1687 u105 105) u113 113),(R u50 Z2547 50),Z3642⟩,⟨Z1034,Z1846,Z2777,Z3841⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4108,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1343 u25 25),(R (R Z2138 u44 44) u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u70 Z668 70),(R u32 Z1492 32),Z2335,Z3446⟩,⟨Z903,(R (R Z1743 u66 66) u114 114),(R (R Z2644 u113 113) u123 123),Z3710⟩,⟨Z1079,Z1892,Z2810,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4029,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),(R u70 Z1947 70),(R Z2883 u64 64)⟩,⟨⟨(R Z522 u67 67),Z4130,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u32 Z1381 32),(R (R Z2191 u44 44) u59 59),(R (R Z3314 u96 96) u112 112)⟩,⟨(R u71 Z714 71),(R u32 Z1544 32),Z2393,Z3524⟩,⟨Z951,Z1786,Z2712,Z3776⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4048,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1181 32),(R u71 Z1993 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z578,Z4157,Z578,Z578⟩,Z1405,Z2258,Z3339⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R (R u32 Z1610 32) u64 64),(R Z2430 u112 112),Z3589⟩,⟨Z998,Z1830,Z2757,Z3824⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4069 u48 48) u112 112),(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1291 u25 25) u58 58),(R u57 Z2074 57),Z3178⟩,⟨(R u6 Z638 6),(R (R u29 (R Z1453 u25 25) 29) u61 61),Z2291,Z3410⟩,⟨(R u50 Z860 50),Z1698,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3653⟩,⟨(R (R Z1055 u69 69) u93 93),Z1850,Z2787,Z3860⟩⟩,⟨⟨⟨Z478,Z4112,Z478,Z478⟩,(R Z1347 u59 59),(R (R Z2143 u44 44) u58 58),Z3231⟩,⟨(R u70 Z676 70),(R u32 Z1497 32),Z2346,Z3472⟩,⟨Z913,Z1748,Z2679,Z3716⟩,⟨(R u70 Z1093 70),(R Z1902 u69 69),Z2814,Z3882⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
    have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
    have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
    exact refute (finish_target 6 217 checked3 prog4 ready4)
