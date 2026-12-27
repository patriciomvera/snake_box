import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (lf 11879702695) (lf 14832738507) (lf 1117020816129196200)) (node (node (lf 100615985488019) (lf 123158187999296) (lf 100615985488019) (lf 100615985488019)) (lf 16711491737) (lf 981901281160872082) (lf 13577312605488510992432)) (node (lf 14966595743) (lf 106115691405495) (lf 53332555816989) (lf 3244301)) (node (lf 127005875298467) (lf 5302198343) (lf 1585320401457348640) (lf 3490121))) (node (node (node (lf 1417373) (lf 126454038577176) (lf 1417373) (lf 1417373)) (lf 132503030849709) (lf 7449731147) (lf 129758144512202)) (node (node (lf 50031738707987) (lf 138551887888456) (lf 50031738707987) (lf 50031738707987)) (lf 104466222637226) (lf 6376022039) (lf 1851602)) (node (lf 10625756950164884652056) (lf 9371810785588751548590) (lf 139103322218715) (lf 3277079)) (node (lf 8560081976655523119240) (lf 12101532530700077023300) (lf 7181459523) (lf 3359067))) (node (node (node (lf 5570224147) (lf 131952670539816) (lf 5570224147) (lf 5570224147)) (lf 1548453) (lf 62128917192781) (lf 132507057873069)) (node (node (lf 1946378261) (lf 138553095848026) (lf 1946378261) (lf 1946378261)) (lf 106115557187741) (lf 136904298930329) (lf 16980345020)) (node (lf 11208532131) (lf 12953460897) (lf 9298167940976811344028) (lf 3457321)) (node (lf 129205167022243) (lf 8560226109437932765320) (lf 128108608643271) (lf 3391851))) (node (node (node (lf 117108525670547) (lf 139650191573046) (lf 117108525670547) (lf 117108525670547)) (lf 1581239) (lf 1080978823360118984) (lf 62129856897071)) (node (node (lf 14832345237) (lf 131956831289446) (lf 14832345237) (lf 14832345237)) (lf 35738356244535) (lf 122610379350171) (lf 3187075)) (node (lf 56627600613411) (lf 15235375299) (lf 69825364451407) (lf 3350935)) (node (lf 12685025453) (lf 129206509461699) (lf 66528037642281) (lf 3539315)))) (node (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (lf 12819226791) (lf 15906513101) (lf 61030211084331)) (node (node (lf 1253401) (lf 131954281152576) (lf 1253401) (lf 1253401)) (lf 34638710399019) (lf 1531274456545771540) (lf 132507057856721)) (node (lf 12819095703) (lf 106115691372719) (lf 68725718605901) (lf 3162383)) (node (lf 1035927981531660455) (lf 12027736546106405347394) (lf 123710025113761) (lf 3178833))) (node (node (node (lf 647199) (lf 138548666662936) (lf 647199) (lf 647199)) (lf 132503030833321) (lf 14027448523) (lf 129207784521898)) (node (node (lf 120407194837147) (lf 1736788) (lf 120407194837147) (lf 120407194837147)) (lf 104466155389082) (lf 188022797254678) (lf 3080313)) (node (lf 123705863938201) (lf 9371806279240076607646) (lf 121510733455517) (lf 3522841)) (node (lf 58827831861283) (lf 114912455614661) (lf 15504007331) (lf 3375457))) (node (node (node (lf 14161240211) (lf 102266795671606) (lf 14161240211) (lf 14161240211)) (lf 34638307680279) (lf 12396716473473078771788) (lf 139104396091565)) (node (node (lf 4093911069) (lf 128657893703776) (lf 4093911069) (lf 4093911069)) (lf 16980091067) (lf 1117012018828214424) (lf 69826438225983)) (node (lf 15235080355) (lf 5033730115) (lf 6510338139) (lf 3359031)) (node (lf 4094009387) (lf 1663051) (lf 1044962122311188646) (lf 3342701))) (node (node (node (lf 14295441557) (lf 119859250413626) (lf 14295441557) (lf 14295441557)) (lf 12953510057) (lf 6107603027) (lf 61030076833871)) (node (node (lf 2214846487) (lf 131957099724906) (lf 2214846487) (lf 2214846487)) (lf 35738356211759) (lf 122610245066907) (lf 3326211)) (node (lf 56628003266595) (lf 46734412161093) (lf 123710025195727) (lf 3506497)) (node (lf 15906349229) (lf 1053955576194228418) (lf 132506789404873) (lf 3424633)))) (node (node (node (node (lf 145140366901257) (lf 100065759117336) (lf 145140366901257) (lf 145140366901257)) (lf 62125695688745) (lf 8707854109071898132676) (lf 61030076801099)) (node (node (lf 1261021641035644936) (lf 116561655005256) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11584834534455804051498) (lf 121510599237781) (lf 132506990543024)) (node (lf 35736342749209) (lf 105015911309487) (lf 53332555767837) (lf 3293455)) (node (lf 10920940892388331913224) (lf 113263121064130) (lf 1013431976714764448) (lf 3391829))) (node (node (node (lf 1695919) (lf 105564391079976) (lf 1695919) (lf 1695919)) (lf 1080961229026328744) (lf 14966972619) (lf 62129722712109)) (node (node (lf 102815008776339) (lf 136353669906516) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311931) (lf 123709622493385) (lf 16712007896)) (node (lf 1008894837821505688) (lf 1441187619047702576) (lf 139103322218709) (lf 3178785)) (node (lf 102816082665643) (lf 128107668906183) (lf 1892455) (lf 3490145))) (node (node (node (lf 46731190542357) (lf 119858981978166) (lf 46731190542357) (lf 46731190542357)) (lf 1396149973036711958) (lf 123709085573321) (lf 1135037413930401964)) (node (node (lf 6241624093) (lf 139653010145376) (lf 6241624093) (lf 6241624093)) (lf 12953559197) (lf 51133398278219) (lf 1720444884026638398)) (node (lf 160531650748450) (lf 13356277955) (lf 6510338127) (lf 3506487)) (node (lf 4094009381) (lf 12175256455500821782594) (lf 1908841) (lf 3375473))) (node (node (node (lf 1677910035) (lf 128655343566906) (lf 1677910035) (lf 1677910035)) (lf 1581209) (lf 680003) (lf 69826438291535)) (node (node (lf 4228112411) (lf 136355548954736) (lf 4228112411) (lf 4228112411)) (lf 69823350956063) (lf 999920078253867162) (lf 3482023)) (node (lf 10847144912193109418018) (lf 117111747289283) (lf 140202833862815) (lf 3195205)) (node (lf 4228259887) (lf 5436448837) (lf 128108608430249) (lf 3539321)))) (node (node (node (node (lf 368669) (lf 116558433779736) (lf 368669) (lf 368669)) (lf 62126769446957) (lf 6376005711) (lf 13355929156955920744490)) (node (node (lf 7969714099905612644488) (lf 126457259802696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105016045559979) (lf 990910679573217428) (lf 811059)) (node (lf 53328528777241) (lf 140200551866527) (lf 68725718556701) (lf 3227925)) (node (lf 11879653541) (lf 1646665) (lf 1859683) (lf 3424599))) (node (node (node (lf 1812111379) (lf 123156577386536) (lf 1812111379) (lf 1812111379)) (lf 3691405347) (lf 53331750412361) (lf 68727060930605)) (node (node (lf 837756402579759250) (lf 1785946) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311901) (lf 119311307448473) (lf 208915598770236)) (node (lf 2617548835) (lf 12953575613) (lf 139103053717709) (lf 3227941)) (node (lf 129205167038635) (lf 128107668906181) (lf 13208364209916567371814) (lf 3408231))) (node (node (node (lf 86321931657363) (lf 128655075131446) (lf 86321931657363) (lf 86321931657363)) (lf 12819292327) (lf 132505178579145) (lf 62129856929871)) (node (node (lf 14832345243) (lf 2031736) (lf 14832345243) (lf 14832345243)) (lf 16980091053) (lf 12765570287955624935450) (lf 17114579134)) (node (lf 11611218085) (lf 13624729795) (lf 69825498701855) (lf 3522875)) (node (lf 11611234469) (lf 120410282221763) (lf 66527500755017) (lf 3482023))) (node (node (node (lf 3691241495) (lf 139650460008506) (lf 3691241495) (lf 3691241495)) (lf 2039961) (lf 14295916739) (lf 1974385)) (node (node (lf 6375858207) (lf 139654620758136) (lf 6375858207) (lf 6375858207)) (lf 69823216672815) (lf 1810525) (lf 3178761)) (node (lf 127005338443943) (lf 116561924366530) (lf 1144037465621381278) (lf 3342663)) (node (lf 4228243495) (lf 7315497029) (lf 136904835670185) (lf 3391869))))) (node (node (node (node (node (lf 141841429446674) (lf 3359103) (lf 141841429446674) (lf 141841429446674)) (lf 12819243183) (lf 15906480331) (lf 1117024664621220008)) (node (node (lf 86871620378770) (lf 1572928) (lf 86871620378770) (lf 86871620378770)) (lf 1116998272919339160) (lf 1744981) (lf 13577312605488510795824)) (node (lf 10671579287) (lf 106115691405487) (lf 51133398294605) (lf 3260685)) (node (lf 127005875364007) (lf 6912811079) (lf 1585320401457250336) (lf 3162443))) (node (node (node (lf 1679517) (lf 128653061865496) (lf 1679517) (lf 1679517)) (lf 106114751783081) (lf 6375989319) (lf 129758144512170)) (node (node (lf 10404224882845128286226) (lf 139651399532616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104466222637210) (lf 5570617367) (lf 2039929)) (node (lf 10625756967207516225564) (lf 9371810785588751548574) (lf 123709890977949) (lf 3375385)) (node (lf 1400875) (lf 12101532526851584983048) (lf 7181459491) (lf 3391835))) (node (node (node (lf 82814444134824463330082835) (lf 136350717116456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1548437) (lf 62128917192777) (lf 139104127639757)) (node (node (lf 4093878299) (lf 139652607492186) (lf 4093878299) (lf 4093878299)) (lf 139101174472891) (lf 136903761928345) (lf 139104060407996)) (node (lf 11476967587) (lf 869299194305052832) (lf 9298167940976811278492) (lf 3506473)) (node (lf 837765199746654370) (lf 8560262138234951729288) (lf 128108608643239) (lf 3441003))) (node (node (node (lf 14295408787) (lf 105565599039546) (lf 14295408787) (lf 14295408787)) (lf 1499305) (lf 1080987069898670284) (lf 69826572574799)) (node (node (lf 14832607389) (lf 136354877866086) (lf 14832607389) (lf 14832607389)) (lf 35738356244527) (lf 121510733439179) (lf 3195139)) (node (lf 30239724216359) (lf 8338874188302428700867) (lf 69825364451359) (lf 3375425)) (node (lf 15906250925) (lf 129207314800843) (lf 62129453998121) (lf 3252619)))) (node (node (node (node (lf 13020446866) (lf 3473791) (lf 13020446866) (lf 13020446866)) (lf 855780697969082534) (lf 14832738501) (lf 59930565173323)) (node (node (lf 18143619768341) (lf 136352327729216) (lf 18143619768341) (lf 18143619768341)) (lf 33539064487963) (lf 1531270608053633044) (lf 132506990739664)) (node (lf 14966579351) (lf 140200686117047) (lf 68725718605853) (lf 3211535)) (node (lf 26940786663433) (lf 127007083520195) (lf 123709890961617) (lf 3211601))) (node (node (node (lf 148439304618014) (lf 139648178307096) (lf 148439304618014) (lf 148439304618014)) (lf 132504104607917) (lf 14027448519) (lf 1941613)) (node (node (lf 102814874558611) (lf 126458065109076) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 188021991850006) (lf 25233924200)) (node (lf 123708011454621) (lf 1581121) (lf 139103053766861) (lf 3162395)) (node (lf 10994520702001000833058) (lf 119310502125765) (lf 15772442819) (lf 3408225))) (node (node (node (lf 945840594210685075) (lf 105565330604086) (lf 945840594210685075) (lf 945840594210685075)) (lf 30239992635415) (lf 114912858317001) (lf 1135039063399416012)) (node (node (lf 6241394717) (lf 131956428636256) (lf 6241394717) (lf 6241394717)) (lf 139100906021037) (lf 1117015867454455960) (lf 210015244632158)) (node (lf 15235113123) (lf 5033746499) (lf 53332690034767) (lf 3408183)) (node (lf 7315234859) (lf 58829979623499) (lf 1044962122311188646) (lf 3285391))) (node (node (node (lf 14295474325) (lf 123157785346106) (lf 14295474325) (lf 14295474325)) (lf 16711688375) (lf 5704933443) (lf 61030076833839)) (node (node (lf 4228128799) (lf 136355146301546) (lf 4228128799) (lf 4228128799)) (lf 35738356211743) (lf 122610245001371) (lf 3350935)) (node (lf 56628540137507) (lf 1459208065542299714) (lf 140202833862875) (lf 3522881)) (node (lf 8707709976289488486564) (lf 1679437) (lf 132506789404841) (lf 3449251)))) (node (node (node (node (lf 11275534473) (lf 102264782405656) (lf 11275534473) (lf 11275534473)) (lf 62126769446959) (lf 1695823) (lf 13355938164705535475786)) (node (node (lf 1261025489527685128) (lf 119860189937736) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11584834534455804051482) (lf 119311307415701) (lf 132506722107568)) (node (lf 53328528793625) (lf 105015911309471) (lf 68725987057741) (lf 3326223)) (node (lf 11879653543) (lf 126457260597442) (lf 1013431976714698912) (lf 3424597))) (node (node (node (lf 13825851550) (lf 109962437656616) (lf 13825851550) (lf 13825851550)) (lf 1080969475564880040) (lf 14966972615) (lf 68726792478797)) (node (node (lf 120407194820755) (lf 138552693194836) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860077) (lf 136904298930389) (lf 2072701)) (node (lf 1008911880453079196) (lf 1441187619047702560) (lf 123709890928797) (lf 3211553)) (node (lf 129204361732267) (lf 119311039013061) (lf 61029808365639) (lf 3514795))) (node (node (node (lf 1243008891927830546) (lf 123157516910646) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 1396146124410372118) (lf 132505178595529) (lf 1135039063399170220)) (node (node (lf 10805813403) (lf 1884262) (lf 10805813403) (lf 10805813403)) (lf 16980123837) (lf 51133398278171) (lf 1720444884026638398)) (node (lf 95119098552483) (lf 13624713411) (lf 8523620447) (lf 3522871)) (node (lf 7315234853) (lf 12175328513094859710530) (lf 66528037642343) (lf 3408241))) (node (node (node (lf 2080579607) (lf 131953878499386) (lf 2080579607) (lf 2080579607)) (lf 2040001) (lf 679955) (lf 69826438291503)) (node (node (lf 6375596059) (lf 138554572243056) (lf 6375596059) (lf 6375596059)) (lf 69823216705591) (lf 999920078253801626) (lf 3514795)) (node (lf 96218610196643) (lf 117111747322053) (lf 140202699612367) (lf 3227973)) (node (lf 7449485359) (lf 6241787981) (lf 136905372803273) (lf 3187075)))) (node (node (node (node (lf 630813) (lf 119856968712216) (lf 630813) (lf 630813)) (lf 62126769446953) (lf 7449747535) (lf 13355938164155175485482)) (node (node (lf 1269787) (lf 128656283091016) (lf 1269787) (lf 1269787)) (lf 105016045559963) (lf 972894631594852500) (lf 679987)) (node (lf 53330676293661) (lf 140200551833775) (lf 105180088500219139439820828) (lf 3277077)) (node (lf 15637749925) (lf 57729796874311) (lf 7181492323) (lf 3473751))) (node (node (node (lf 3422724115) (lf 1376296) (lf 3422724115) (lf 3422724115)) (lf 3691405331) (lf 62128917192783) (lf 13429734148749316948012)) (node (node (lf 981871590655615122) (lf 126458467762266) (lf 981871590655615122) (lf 981871590655615122)) (lf 11658630518499585654812) (lf 136903762026649) (lf 208915598639164)) (node (lf 2886000675) (lf 12953575601) (lf 139103053717661) (lf 3211559)) (node (lf 102816082649251) (lf 128107668971721) (lf 13208337187768711561254) (lf 3424615))) (node (node (node (lf 10268876947) (lf 131953610063926) (lf 10268876947) (lf 10268876947)) (lf 12819292311) (lf 132506252353741) (lf 62129856929839)) (node (node (lf 12684894365) (lf 2064508) (lf 12684894365) (lf 12684894365)) (lf 16980091037) (lf 12765561280206010400794) (lf 17114579134)) (node (lf 94569275629730) (lf 14161600707) (lf 6376087631) (lf 3277117)) (node (lf 12684992683) (lf 129206375243971) (lf 66527500754985) (lf 3359091))) (node (node (node (lf 10256632915856673923090) (lf 109964048269376) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12953395353) (lf 14295916691) (lf 62129856946225)) (node (node (lf 10805829787) (lf 139654889193596) (lf 10805829787) (lf 10805829787)) (lf 69823216672799) (lf 53332555817045) (lf 3211529)) (node (lf 127005875314855) (lf 116561924391109) (lf 1144036915530023070) (lf 3375433)) (node (lf 7449468967) (lf 7315628109) (lf 1117024664621465800) (lf 3416479))))) (node (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 11745452199) (lf 14027432133) (lf 1925227)) (node (node (lf 100066162573463) (lf 126456722931776) (lf 100066162573463) (lf 100066162573463)) (lf 1531963) (lf 51132995510293) (lf 13577312605488242360368)) (node (lf 12819095707) (lf 106115691405471) (lf 68725718605909) (lf 3293453)) (node (lf 819750800968704162) (lf 6912794691) (lf 1585320401323032608) (lf 3195211))) (node (node (node (lf 1679533) (lf 131951596797976) (lf 1679533) (lf 1679533)) (lf 132503030849705) (lf 7449731143) (lf 129758144315562)) (node (node (lf 10404368998033204142098) (lf 119860995244116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844155546) (lf 6375923735) (lf 25233924200)) (node (lf 123705863954589) (lf 9371810785588751483038) (lf 121510733455565) (lf 3424537)) (node (lf 58827831877675) (lf 12101532530700077023240) (lf 15772475619) (lf 3277149))) (node (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (lf 1351829) (lf 12396644407632502292552) (lf 139104127639725)) (node (node (lf 6241361947) (lf 1835104) (lf 6241361947) (lf 6241361947)) (lf 12685107373) (lf 1008925627771322520) (lf 139104060407996)) (node (lf 15235063971) (lf 1597507) (lf 9298167940976408625308) (lf 3162411)) (node (lf 1053937981860438178) (lf 8560262142083443769480) (lf 127558852821190) (lf 3457387))) (node (node (node (lf 10537345173) (lf 109963645616186) (lf 10537345173) (lf 10537345173)) (lf 1499289) (lf 1728595) (lf 69826572574767)) (node (node (lf 8117414157133615939732) (lf 138553901154406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244511) (lf 121510733439131) (lf 3219847)) (node (lf 56628003282983) (lf 1613893) (lf 8523604047) (lf 3408193)) (node (lf 12684992677) (lf 129207314768067) (lf 66527500509225) (lf 3375481)))) (node (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 15906480325) (lf 59930565173291)) (node (node (lf 18143619768329) (lf 138551351017536) (lf 18143619768329) (lf 18143619768329)) (lf 33539064422427) (lf 121510330785941) (lf 132506990739632)) (node (lf 14966841503) (lf 140200686117039) (lf 53332555767885) (lf 3244303)) (node (lf 10920940892388331929636) (lf 127007486189767) (lf 1013431976714764496) (lf 3342673))) (node (node (node (lf 1433759) (lf 100066832859176) (lf 1433759) (lf 1433759)) (lf 132504104607913) (lf 14966989007) (lf 68727060930667)) (node (node (lf 120407060603027) (lf 128657088397396) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026797) (lf 188022797156374) (lf 25233924200)) (node (lf 123708011454617) (lf 35738356260897) (lf 139103053766813) (lf 3195163)) (node (lf 10994736874783114616866) (lf 128106595147973) (lf 15772442787) (lf 3440993))) (node (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 123709085573325) (lf 1135039063399415980)) (node (node (lf 4093878293) (lf 136354475212896) (lf 4093878293) (lf 4093878293)) (lf 139100906021021) (lf 1794139) (lf 210015244632126)) (node (lf 1017906985415508131) (lf 6644359235) (lf 69825498701915) (lf 3424567)) (node (lf 4094042157) (lf 58829979639883) (lf 127558852591782) (lf 3309935))) (node (node (node (lf 954848893111279762) (lf 1523770) (lf 954848893111279762) (lf 954848893111279762)) (lf 12282306713) (lf 5704933395) (lf 69826438324303)) (node (node (lf 6375612447) (lf 138554169589866) (lf 6375612447) (lf 6375612447)) (lf 69823350956087) (lf 120410684874907) (lf 3416479)) (node (lf 56628540203047) (lf 112713432342723) (lf 123710025195679) (lf 3547567)) (node (lf 1433647) (lf 6241755211) (lf 136904835915977) (lf 3473785)))) (node (node (node (node (lf 13423018121) (lf 105563317338136) (lf 13423018121) (lf 13423018121)) (lf 35737416605737) (lf 5436465227) (lf 13355938164705535475754)) (node (node (lf 1261025489527668744) (lf 123158724870216) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11584825526706189451290) (lf 121510330671253) (lf 1085497268139327664)) (node (lf 53330676293663) (lf 140200551866551) (lf 68725987057693) (lf 3424531)) (node (lf 11342766217) (lf 126457663258823) (lf 1013431976446263456) (lf 3359063))) (node (node (node (lf 1204243) (lf 116559507521576) (lf 1204243) (lf 1204243)) (lf 1080969475564863656) (lf 999913480378728646) (lf 68726792478765)) (node (node (lf 120409073901723) (lf 139652204838996) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860061) (lf 123709622493337) (lf 68726792364093)) (node (lf 1008911880453079192) (lf 1441187619047604256) (lf 139103322218701) (lf 3277089)) (node (lf 102815948431523) (lf 128107132035269) (lf 56631493189671) (lf 3539297))) (node (node (node (lf 1243039678521843730) (lf 1490998) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 1396149973036613654) (lf 132506252353743) (lf 62129856929895)) (node (node (lf 10537361557) (lf 1917034) (lf 10537361557) (lf 10537361557)) (lf 139101174472877) (lf 12765570287955625001034) (lf 2089182)) (node (lf 11342749859) (lf 14161584323) (lf 6510338079) (lf 3391803)) (node (lf 7315365933) (lf 120410416455883) (lf 62129454243913) (lf 3441009))) (node (node (node (lf 3691192343) (lf 136351925076026) (lf 3691192343) (lf 3691192343)) (lf 1384601) (lf 6107586627) (lf 110620845065368920025317422)) (node (node (lf 4228112407) (lf 139654083887216) (lf 4228112407) (lf 4228112407)) (lf 69823216705583) (lf 990912328639266970) (lf 3547567)) (node (lf 127004935774371) (lf 112163609419970) (lf 140202699612319) (lf 3342661)) (node (lf 3154468903) (lf 7315529805) (lf 136905372803241) (lf 3219847)))) (node (node (node (node (lf 630829) (lf 123155503644696) (lf 630829) (lf 630829)) (lf 11216124835161333678124) (lf 5302214727) (lf 130307900137643)) (node (node (lf 50031738724379) (lf 131954818023496) (lf 50031738724379) (lf 50031738724379)) (lf 103916399583387) (lf 990909030104334484) (lf 203416228479026)) (node (lf 53330676293657) (lf 140200551833759) (lf 123709890978005) (lf 3326229)) (node (lf 11879653513) (lf 44535120453641) (lf 6913024067) (lf 3490135))) (node (node (node (lf 1812127763) (lf 126455112319016) (lf 1812127763) (lf 1812127763)) (lf 3959840803) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 1286173) (lf 128657491050586) (lf 1286173) (lf 1286173)) (lf 12953559227) (lf 136904298930377) (lf 16980476124)) (node (lf 6644097059) (lf 12953559217) (lf 9298167940976811344076) (lf 3227943)) (node (lf 129204361715875) (lf 8560262142083443769540) (lf 13208364209916567142438) (lf 3457383))) (node (node (node (lf 117108257235091) (lf 136351656640566) (lf 117108257235091) (lf 117108257235091)) (lf 105015642742935) (lf 132506252353737) (lf 69826572574823)) (node (node (lf 14832378013) (lf 2080894) (lf 14832378013) (lf 14832378013)) (lf 9298023808194401632412) (lf 12765570287405265141786) (lf 17114579134)) (node (lf 1368103) (lf 15235342531) (lf 8523604059) (lf 3277119)) (node (lf 15906218155) (lf 129207314784459) (lf 57731273269289) (lf 3391859))) (node (node (node (lf 87421443301523) (lf 116561118134336) (lf 87421443301523) (lf 87421443301523)) (lf 16711688361) (lf 14698569923) (lf 62129856913457)) (node (lf 10805829783) (lf 96111964126363120197550110) (lf 53332555817037) (lf 3178765)) (node (lf 100617059360931) (lf 1630279) (lf 1843297) (lf 3408201)) (node (lf 7449600047) (lf 14027432139) (lf 1117024664621465768) (lf 3441021))))) (node (node (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (lf 12819226795) (lf 14832771277) (lf 61030211084363)) (node (node (lf 100066162565266) (lf 128655746220096) (lf 100066162565266) (lf 100066162565266)) (lf 34638710399027) (lf 1531274456545771588) (lf 13577312604388730732592)) (node (lf 14966579355) (lf 140200686117051) (lf 51133398294557) (lf 3326221)) (node (lf 1035927981128999074) (lf 6912860231) (lf 123710025179345) (lf 3342667))) (node (node (node (lf 13691617436) (lf 136349643374616) (lf 13691617436) (lf 13691617436)) (lf 132504104607919) (lf 7449862223) (lf 1062978719843958954)) (node (node (lf 102815008792731) (lf 123159530176596) (lf 102815008792731) (lf 102815008792731)) (lf 103366643761306) (lf 188022797254726) (lf 25233924200)) (node (lf 123708011454623) (lf 9371810785588483047582) (lf 139103053766869) (lf 3490073)) (node (lf 58827831894059) (lf 12101532530700077006856) (lf 15504007363) (lf 3318163))) (node (node (node (lf 10403111059) (lf 139649252048936) (lf 10403111059) (lf 10403111059)) (lf 12617810068) (lf 12396716465226540220488) (lf 139104396091597)) (node (node (lf 2214830101) (lf 126458870415456) (lf 2214830101) (lf 2214830101)) (lf 12685107357) (lf 1117015867454554264) (lf 2089087)) (node (lf 11476983971) (lf 4765294659) (lf 1826911) (lf 3211569)) (node (lf 1417261) (lf 8560262142083443753096) (lf 127558852821158) (lf 3309933))) (node (node (node (lf 117108525703317) (lf 116560715481146) (lf 117108525703317) (lf 117108525703317)) (lf 2039991) (lf 696403) (lf 69826438324327)) (node (node (lf 1302559) (lf 139653412798566) (lf 1302559) (lf 1302559)) (lf 69823350956091) (lf 121510733373595) (lf 3227907)) (node (lf 56628540153895) (lf 46734412128323) (lf 8523603999) (lf 3440961)) (node (lf 15906218149) (lf 981897982156300482) (lf 136905372803303) (lf 3408249)))) (node (node (node (node (lf 40134926082057) (lf 92369177608216) (lf 40134926082057) (lf 40134926082057)) (lf 35737416622121) (lf 15906611405) (lf 59930564976683)) (node (node (lf 1261025489527685140) (lf 139650862661696) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 32439015923739) (lf 121510599237829) (lf 1085497268139327664)) (node (lf 1318945) (lf 140200686117023) (lf 68725987057749) (lf 3260687)) (node (lf 10920940892388331929608) (lf 127007486173379) (lf 8302034753247350751392) (lf 3375445))) (node (node (node (lf 1695903) (lf 102265856147496) (lf 1695903) (lf 1695903)) (lf 864788446912544936) (lf 13893198023) (lf 62129722712141)) (node (node (lf 120409073885339) (lf 131955623329876) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026781) (lf 1540282755110715414) (lf 16712016089)) (node (lf 864779649745649816) (lf 35738356162593) (lf 123709890928845) (lf 3277083)) (node (lf 96218878664867) (lf 119311039013063) (lf 1053968771877191842) (lf 3473761))) (node (node (node (lf 46730922074131) (lf 116560447045686) (lf 46730922074131) (lf 46730922074131)) (lf 1396149973036711974) (lf 132505178595533) (lf 1080994218401956012)) (node (node (lf 6241361941) (lf 138553498501216) (lf 6241361941) (lf 6241361941)) (lf 12953559213) (lf 52233044189259) (lf 210015244501054)) (node (lf 1351717) (lf 5570650179) (lf 53332690034719) (lf 3473719)) (node (lf 7315267629) (lf 58829979607107) (lf 127008761233574) (lf 3342703))) (node (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (lf 1581225) (lf 745555) (lf 69826438324271)) (node (node (lf 2080595991) (lf 139653681234026) (lf 2080595991) (lf 2080595991)) (lf 69823350956079) (lf 999920078253867210) (lf 3449251)) (node (lf 10847144907794660253730) (lf 117111478853827) (lf 140202833862863) (lf 3178821)) (node (lf 3288719399) (lf 7315497035) (lf 136904835915945) (lf 3506553)))) (node (node (node (node (lf 13423149193) (lf 109961363914776) (lf 13423149193) (lf 13423149193)) (lf 62125695672361) (lf 5436465223) (lf 13355938164705535279146)) (node (node (lf 10805780617) (lf 1638472) (lf 10805780617) (lf 10805780617)) (lf 11584834533905444192282) (lf 990910679573217476) (lf 811091)) (node (lf 35736342732825) (lf 140200551866543) (lf 68725718556749) (lf 3178773)) (node (lf 15637749927) (lf 126457663250626) (lf 1013430876934635680) (lf 3408215))) (node (node (node (lf 1543675923) (lf 119858042454056) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 1712209) (lf 68727060930637)) (node (node (lf 120409073868947) (lf 123159932829786) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311917) (lf 136903762026697) (lf 208915598770268)) (node (lf 1335331) (lf 1441187618913386528) (lf 139103322218653) (lf 3195173)) (node (lf 129204227498147) (lf 114912455598217) (lf 13208364209916567371846) (lf 3359079))) (node (node (node (lf 1243039678521868309) (lf 126456051843126) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 11437260579116744491030) (lf 123709085556937) (lf 69826572574827)) (node (node (lf 12684861595) (lf 1966192) (lf 12684861595) (lf 12684861595)) (lf 139101174472861) (lf 12765570287955625000986) (lf 2089150)) (node (lf 11611185315) (lf 15235326147) (lf 69825498701903) (lf 3440955)) (node (lf 11879686315) (lf 129206509478091) (lf 62129454243881) (lf 3457393))) (node (node (node (lf 3691175955) (lf 138550948364346) (lf 3691175955) (lf 3691175955)) (lf 2039977) (lf 14698586323) (lf 110621361574202983892762670)) (node (node (lf 6375596055) (lf 138555109113976) (lf 6375596055) (lf 6375596055)) (lf 69823216705567) (lf 999919527894007962) (lf 3383707)) (node (lf 100617059377319) (lf 116561655931074) (lf 1008928926708908190) (lf 3227975)) (node (lf 4228243499) (lf 6241755205) (lf 132506789159081) (lf 3375485)))) (node (node (node (node (lf 147339658756124) (lf 1245208) (lf 147339658756124) (lf 147339658756124)) (lf 97318524526761) (lf 6375989323) (lf 129207851638955)) (node (node (lf 50031738740763) (lf 136352864600136) (lf 50031738740763) (lf 50031738740763)) (lf 105015911211163) (lf 990910679573102740) (lf 1859795)) (node (lf 10625612834976808796184) (lf 7084410014100092207262) (lf 123709890977997) (lf 3162391)) (node (lf 15637815465) (lf 57729259986953) (lf 6913024035) (lf 3539287))) (node (node (node (lf 3422740499) (lf 128654135607336) (lf 3422740499) (lf 3422740499)) (lf 3959840787) (lf 62127843418185) (lf 132507057873101)) (node (node (lf 2214830107) (lf 136354072559706) (lf 2214830107) (lf 2214830107)) (lf 106115557187757) (lf 123709622395033) (lf 16980476092)) (node (lf 6644129827) (lf 12953559201) (lf 8265136760400524181660) (lf 3309863)) (node (lf 129205167055019) (lf 7969930299079227113608) (lf 13208364209366475784230) (lf 3539303))) (node (node (node (lf 10537312403) (lf 138550679928886) (lf 10537312403) (lf 10537312403)) (lf 104465886920854) (lf 1008921229322191048) (lf 62129856897103)) (node (node (lf 12684861589) (lf 128658296356966) (lf 12684861589) (lf 12684861589)) (lf 1564735) (lf 122610379350219) (lf 3162371)) (node (lf 30239321546787) (lf 14161633475) (lf 6376087583) (lf 3309887)) (node (lf 11879686309) (lf 120410416439491) (lf 66528037642313) (lf 3424627))) (node (node (node (lf 100615582834835) (lf 119859653066816) (lf 100615582834835) (lf 100615582834835)) (lf 16711688345) (lf 14698569875) (lf 13577312605488510992464)) (node (lf 12819112095) (lf 96114251527134608856825886) (lf 68725987057755) (lf 3195149)) (node (lf 127005338427555) (lf 4899528771) (lf 1585320401457348688) (lf 3457353)) (node (lf 11879702699) (lf 13758980293) (lf 1080992019110232232) (lf 3506557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x235a47ec0d5004d 0x23fe46c88d30ba6 0x126a480c5d30d49 0xd4c310490380d2) (w 0x20143f2490586ae 0x1bbc3fe49078fb6 0xaa485c6b71213 0x1fd4385490d8e16)) (q (w 0x243e001802b0dc6 0xd8a488c16b02da 0xbcc366491387be 0x245e15e82a2922b) (w 0x24661f1857309dd 0x246e3228643004d 0x1a9248ec7f30f11 0x248637b891f8fca))) (q (q (w 0x1d2248ec91d0e11 0x24963f28923900a 0x1fcc37e4927849e 0x24a6001801f0dbe) (w 0x24ae2d585ad0015 0x24b62d583e50c4d 0x16e236fc6df0005 0x1b9437f492f8caa)) (q (w 0x1c2e38586e5803e 0x48437f87f50e65 0xf7401346ff803e 0x24ce057891a9263) (w 0x18a40f48403004d 0xb2c01349358c46 0xb3448d4937859a 0x24ee29580269273)))) (q (q (q (w 0x11fc49ec47d0015 0x250637b878e927f 0xca4a1c5a50d41 0x251e2ba89458ae6) (w 0x1c24370876f06d5 0x25043ca476f8056 0x25260b3824e9283 0x13c24a5c07504a1)) (q (w 0x1f643de494d816e 0x24424a7c74f0f7b 0xca4a8c07900ee 0x1af24a9c319062e) (w 0x195446349558806 0x100c0ee802692af 0x256e0e0800a92b3 0x6c4019495d87ca))) (q (q (w 0x25860e0862892bf 0x9a4aac40112a9 0x18c24c4963859e 0x259e40287b692cb) (w 0x129a4b4c2d30d7d 0x25ae237855b070e 0x1dde38687e30eed 0x25b63cc87eb1011)) (q (w 0xe1c25384270b6d 0x1bce379878092df 0x1f8c39e47438e86 0x1dfc3ec87ec8e7b) (w 0x25c627f86ba8f03 0x25ce3f487eb0fa9 0x1f944bac8051005 0x1e424bcc6cd12ef))))) (q (q (q (q (w 0x25dc354497b8ff6 0x25fe16a802692fb 0x1bb44c0c7e70d51 0x147427847918f22) (w 0x1534367498388ee 0x261e37687b8930b 0x1f9c4c4c7fb0ff1 0x1af24c6c6bb1317)) (q (w 0xdc424b498f8a72 0x1bc637887409323 0x16e23a0c2b10d75 0x1a424c9c7ed0f7a) (w 0xb24151499588aa 0x1bdc40186ce932f 0x266e33186ca9333 0x267625384250d95))) (q (q (w 0x1b32396c7f50e59 0xc9a4cfc6cf084e 0x1fac3b349a1821a 0x1fcc39549a38fd2) (w 0x269637787e88e57 0x1d244d3c8050ec5 0x16fe33385be9353 0x25e24d5c5f30d61)) (q (w 0x1c9a4d6c9010cba 0x26be3f787278f66 0x1b2a4d8c649004d 0x155c2c189b38836) (w 0x26de2f386b0936b 0xca377c6ef0f59 0x25d43d449b98412 0x26f62a986ce9377)))) (q (q (q (w 0x171a4dfc3150545 0x24243c949c182f6 0x26c632389b09213 0x1b024e1c6710d95) (w 0x2dc15449c585a6 0x11bc2a484d6938f 0x272e22185829393 0x1bae01586eb0e25)) (q (w 0x91a389c647004d 0x10644d949cd892a 0x273e1c185b69367 0x1c4e16d82d90e25) (w 0x1d72226c44d0821 0xbf43aec70f0f96 0x20143ca49d18056 0x25064a084a693a7))) (q (q (w 0x129a3ccc7eb0f31 0xbb436749d592da 0x1fda4ecc55313af 0x1e5425349db92ea) (w 0x16942e249dd8dee 0x16640ae85c693bf 0x278e17686cc93c3 0x26f24f2c97b0fcd)) (q (w 0xdf42e749e785e6 0x27ae2a4858093d3 0x1dfa4f6c9790d49 0x2694352477f8fb2) (w 0x1a924f8c80913df 0x17a42e349f38fce 0x27de1c685c493eb 0x1b624fcc4bf0b29)))))) (q (q (q (q (q (w 0x14b449d49fb8616 0x3f408483429277 0x27fe007809493fb 0x1af435f82d51275) (w 0x9c16b86c09403 0x280432486471276 0x225c2f1883a9403 0x102c1bc4a0391ae)) (q (w 0x9c29b8650940b 0x5fc2e34a07881e 0x25fe16b897e9413 0x1b0435f853b1361) (w 0x25fc323898e9417 0x11dc278498f9416 0xd4c1ff8378941b 0x1e0e3f98782941f))) (q (q (w 0x28461e783cb1251 0x19d438887a70f99 0xe0c25346758056 0x1b7e37086de8f9b) (w 0x7a370c90b0fd1 0xbac19a490b8dfa 0x199c4f14a13822a 0x285e03a8252942b)) (q (w 0x12aa50cc0750955 0x1c2c0154a1b86fa 0x1b8e3fa86e28e17 0x1c8a39dc0030e76) (w 0x127250ec749100a 0x94250fc4f906ca 0x1b7a510c07505c2 0x199c2dc4a2388e2)))) (q (q (q (w 0x289e2218686944b 0x942514c4430cfd 0x154c3654a2b846e 0x28be33385b6945b) (w 0x13da37ac6f50ed5 0x1484360476b87d2 0x28ce0c085ca9463 0x1aaa51ac1810b9d)) (q (w 0x1bf2483c69d120e 0x1bf600f83d10f06 0x12223c1c1130b05 0x11fc05c4a3788ce) (w 0x28ee32b86ca9473 0x121a51ec1450d41 0x86c3404a3f88ce 0x290e03a84a89483))) (q (q (w 0x1f92522c5e50d55 0x4742c04a4793a6 0x1bdc3d485809493 0x1d408e84a90f2a) (w 0x292e10d818e8def 0x250451b4a4d82ce 0x1bbe37787e89283 0x1fa608e86a90b02)) (q (w 0x293e3cb87fb0fb9 0x294600280070b5d 0x294e3ce87b30ea1 0x122252ac5a50c41) (w 0x1fac3dd47918f22 0x1d3252bc8090f77 0x2966404874d8fd6 0x296e17689d7049e))))) (q (q (q (q (w 0x1a742dc89870fb9 0x110c2bf498782ce 0x297e0b385b894bb 0xaa377c6ef0d49) (w 0x294435047778eee 0x298e034828294c3 0x91a196c32d0b01 0xb7c36b4a6580c6)) (q (w 0x177c3778a5c94cf 0x29ae2cd85b694d3 0x26243d54a6d8caa 0x29c637086a694df) (w 0x1adc539c9db0d95 0x29de4ed86ba94eb 0x200c3e8c8050fa1 0x29e64b387f69007))) (q (q (w 0x1bb637687f90d6d 0x290a3d4c9d30f51 0x2dc3b54a7b88de 0x18b435b476b800e) (w 0x1ec63d987b094fb 0x1bbe08e86ef0b01 0x16023a4c9210e91 0x262c35249219376)) (q (w 0x29fe1c184aa9377 0x93a386c70d0055 0x16f2540c25112a2 0x24240424d849a) (w 0x27543654481800a 0x1b324eac65d0706 0x27942434a8385ce 0x1f5a543c6a5150b)))) (q (q (q (w 0xdf425347d78fb2 0x2a2e23787cc9513 0x1b3a546c1750b8d 0x25dc3654a8f93e2) (w 0x1e6a549c6a51523 0x129c2db8a958f7a 0x2a6630f82a8952f 0x1d4a54dc2df0685)) (q (w 0x187c27b47538eda 0x1c963f58724953b 0x121a3c9c7eb0f25 0x1a1a484c6b71212) (w 0x1f2c3904a9f8436 0x1c86015807b0e1e 0x293e34e8a4f094d 0x224a550c0df1361))) (q (q (w 0xfa2551c8bf096e 0x1fcc3844aa586a6 0x2a9e06b84f48e13 0x13c4279835f07d1) (w 0x2aa6186803286bf 0x1a4a555c31b0065 0xc5c36b4aad844a 0x1f763ee869c955f)) (q (w 0x2ac611b82e1049d 0x221a559c40908bd 0x129a55ac8710562 0x15442c18ab7882e) (w 0x13ec2a687e89573 0x14d429b80269577 0x14ec29c8026957b 0xe44215868e957f))))))) (q (q (q (q (q (q (w 0x28ce2d48a329583 0xbec561c5670d9d 0x1aec0648580958b 0x2b1e3fe87ad0a2a) (w 0xe0c3528a470959 0x269c3ca4ac98bb2 0x1e5608e8a430666 0xc86191802d0641)) (q (w 0x7a406b8955004d 0x1b04506832389de 0x193a4d3c4770a4e 0x97a565c0230042) (w 0xb9c4254acd8302 0x2b4648a86cd159f 0x2b4e11b82f30525 0x1932024c04914c1))) (q (q (w 0x1be2325c64b004a 0x24d2326c02b0e12 0x2b5615482a101ae 0x1ae456bc9890fa5) (w 0x11743494ad98d02 0x2b7634b84aa95b7 0x1eda56fc46f1149 0x16da3dbc67f0fa2)) (q (w 0x1c8c04947d195ba 0x2b860e082a095bb 0x2476223891d0055 0xbfa571c6670d95) (w 0x197c330802b0eba 0x1d76080813085ff 0x1ae2572c1d90541 0x1ada3fcc7fb0ff2)))) (q (q (q (w 0x200c3404ae789fe 0x2bae0a382a095d3 0x1dc2576c2c30d7d 0x1a6c52147718fea) (w 0x1dce3f1877295df 0x29f2371c6e30005 0x10243494af193b6 0x13fc4524af38d1a)) (q (w 0x2bde31686b895eb 0x129a058c0b10015 0x2bee2ae8af988de 0x1c1600f87a70e09) (w 0x1b3a57ec3590721 0x2c0617d8aff8ab2 0x2c0e0fe81fb049d 0x1f42535c38314d5))) (q (q (w 0x7740e247d18706 0x2c1e1eb8620960b 0xa82384c7090055 0x19040134b098372) (w 0x6e40134b0b8c7e 0x2c3e08382a2961b 0x1f023fcc7f90fcd 0x187427a47c18ff6)) (q (w 0x2c4e4be8a2c9623 0x1ff458ac9a50d51 0x2c663fc86a8962f 0x10d23e2c7d90f89) (w 0xf8c52a47d987c6 0x2c7621686929637 0x1b3258fc63d0d7d 0xf8c3134b219006))))) (q (q (q (q (w 0x5540ac81c49647 0x286e50d85cc964b 0x954128815d0d36 0x2a961ff8aa4964f) (w 0x2822594c5a50c51 0x166c2df4a098b52 0x1dae23f876a8b7f 0x258217fc65d05fd)) (q (w 0x1b9c00149618b5a 0xe37480028dcf 0x7a374c703003d 0x1c1c00f47018e02) (w 0x1c0e387802a803f 0x10a015c7110055 0x1f6c34e40438e2a 0x1c3e3ef869c8e0f))) (q (q (w 0x1e7234ec7e10d39 0x1db439447118f66 0x1ca63b687588e2b 0x1c1a3acc8050f41) (w 0x1fec3aa4707900a 0x1db63fd87a28eab 0x10a3cec7fb0fb9 0x1fac38740438fd6)) (q (w 0x1c7e3f9871e8e1f 0x1cda3a2c7f30e89 0x1fd43c247378fea 0x1c663f187188f0b) (w 0x1b9a39cc7e30e71 0x1f2c37446e78fc6 0x1c0e3e587028dd3 0x1c72015c7a70055)))) (q (q (q (w 0x1d84001471d8ec2 0x7e3b0801e8007 0x59c0c78a430021 0x93c4d483308ec3) (w 0x1e8611b82e102ce 0x18a23d1c11d066d 0xd8a3d3c62103ba 0xb8419847b387ca)) (q (w 0x1f6e07487088f97 0x137c29487a7004d 0x1f7e2f086a68fbb 0x1f8631087a70ca5) (w 0x16ec251c4a304a5 0x8c05c47e38f3a 0x173c1d886028fd7 0xdc43f043b18b8e))) (q (q (w 0x75c31147f386a6 0x8c611881e30feb 0x1a823eec5250fb9 0x1d442847fb88f6) (w 0x13fc45c48059036 0x2352596c8c51657 0x178446c4b2f8c5a 0x255e4ab88c89663)) (q (w 0x21a599c5a70b89 0xdcc1df4b358216 0x2ce60858082966f 0x2cee23c85ab0d41) (w 0x15e259ec5ad0d41 0xbcc3674b3f805a 0x2cbe59788d69683 0x2d0e43189d71091)))))) (q (q (q (q (q (w 0x16a45a2c5a70015 0x2d2608380b8968f 0x21625a5c6550c25 0x2d365a0885b1476) (w 0x2b3e3678b41159d 0x2d3e17382f31095 0x22f25a1cacf1685 0x28925a8c8c909fe)) (q (w 0x10cc1cb4a258b36 0x2d56085808496a7 0x70a5abc5e90b89 0xc421886290f4e) (w 0x2d6e585862096b3 0x2d760e08b0b0c45 0x6425afc17f0b9d 0x1d42564b61801e))) (q (q (w 0xecc1dc868e96c7 0x2d9e0e08ad496cb 0x2da617082b10661 0x2dae21684330789) (w 0x2db646684ff117d 0x93a5b7c1b30c49 0x15244614b71846e 0x157445b4b7391a2)) (q (w 0x220a5b9cb730aa6 0x11bc2544b7585ce 0x24343c283d296ef 0x2dee396890c96f3) (w 0x22e45bec5491189 0xe24001877896ff 0x1ba439a4b81883a 0x201a5c2c11f1707)))) (q (q (q (w 0x2e265a08b878f3a 0x1af436082d71235 0xf405f80a29717 0x2dec05140bf81d2) (w 0xdac001877496f7 0x1e8610d87a08007 0x14e448d897f0d7d 0x1ac25c6cb8b0a76)) (q (w 0x2844944b8f8bda 0xbdc17a870a9723 0x84610886849727 0x9425caca4310b5) (w 0x10e43854b9785e6 0x2e6e37a880c9733 0xdac029871d0ee9 0x1fbc3d8857e8e3b))) (q (q (w 0x27764ee87e4973b 0x1e8a5cfc1671449 0x4e40b84ba18436 0xcc20b8c191031e) (w 0x10f42bf4ba38436 0x1e725d3c4fd174b 0x2ea62d0847588ea 0x246a5d5c5e5112d)) (q (w 0x14ee35f86c10a76 0x1b925d6c2e7151d 0x243a5d7c5110a1a 0xd4c5534bb18b3e) (w 0x12dc2068375004e 0x11dc2938499093a 0x1145a44aa783d2 0x9c4aa84f51767))))) (q (q (q (q (w 0x11dc4d38aa701be 0x149c36086bd03d2 0x2a9e2188aa4934f 0x13c25dac91b0d7d) (w 0xc8e36086bd0646 0x103427a8bb30939 0xb5e16b897f12aa 0x186a1d3c00f074d)) (q (w 0x63a4bfc61507de 0x4041a14bb3801e 0x2ee603a880e976f 0x188a5ddc4670951) (w 0x2e3a5dec5ad036e 0x195c46a4bbf8986 0x26cc2bf4bc191ae 0x11ac1b384869787))) (q (q (w 0x7cc0fd818c86cf 0x223c1708860978b 0x2f261848032978f 0x1b8a5e5c1470385) (w 0x2322235c46b08da 0x154c5dd446d8cce 0x242c1b386e2979b 0x1e421b3c051009e)) (q (w 0x24345d7836708d6 0xb5c19143678e12 0x149c35e86c108ee 0x2ebe2ab8bc285af) (w 0x26725e1c425094d 0x1cac485499d8aca 0x11cc01e84a8979f 0x1c143e3863a97a3)))) (q (q (q (w 0x1f1e13588828e0b 0x160a306c60d0359 0x8ac34a44398872 0xdc23984a897a7) (w 0x2e962898ba497ab 0x2f5e3ff87b10b01 0x146e28d86e90f49 0x1e9607a80eb0125)) (q (w 0x2925ecc00f0125 0x1cc25edc0ef007a 0x2bd25eec11f0e12 0x4741994af58a1e) (w 0xff422f4bdf8562 0x59c49386a697c3 0xfd438549278bb6 0x1adc2bf8baf0566))) (q (q (w 0x1b3c17a82f70d76 0x2f96059800a97c7 0x2e5a5f3c2e717bd 0x10941d24b97846e) (w 0x19941084be99366 0x1ae40e582908423 0x10cc0194beb8566 0x2fbe0d1862297db)) (q (w 0x59c353892516e1 0x2b40054bf18bb6 0x234c4ef88d497e7 0x2fde1f2800a97eb) (w 0x2fa62f2800f17d1 0x2fe62c183f30b01 0x12a5fdc10709e9 0x5744f44bfd820e)))))))) (q (q (q (q (q (q (q (w 0x2ffe1b7800a93d3 0x19fa600c09d09ad 0x252a601c43f0c5e 0x32c2c14c0585e6) (w 0x2e0a603c44314ba 0x15fc074811f0882 0x1404600411f8b02 0x6b63a281ac8883)) (q (w 0x13ba5c1c47f0d41 0xeb41ba4bfb97f6 0x2d2427a4c0186a2 0x302e23d800a9813) (w 0x1b3a606c42b08c5 0xd341c44c0f85ce 0x304623384a6869b 0x129a609c65d11a5))) (q (q (w 0x11dc5b94c1588e2 0x30664c4874a982f 0x1832544c4671511 0x149c24c413f827e) (w 0x7c40c7460d88ee 0xdfe1bf8c149837 0x1ed260ec469090d 0xe0c1d047b58dea)) (q (w 0x30861ff8374983f 0x309624b8c2386a6 0x5862cf81610b71 0xcd2613c16716e1) (w 0x7ec0c74c29823a 0x29bc35b41f383e6 0xacc31c86b89857 0x2b1c5d2890a985b)))) (q (q (q (w 0xad435d4c2f8f5a 0x18dc35b4c318a2a 0x30c44858c338a26 0x1a5c2534c35985a) (w 0x30e61c18c378b6e 0x111461dc01f0f19 0x30fe2cd879c987b 0x1b3237cc6f90021)) (q (w 0x14c43604c418cae 0x2ed416a8abc9887 0xda41d042d59716 0x311e33286cc988b) (w 0x14dc16a4c4985ea 0x1e2422242d59716 0x28ec32e88de888b 0xe0c4484b8b8d96))) (q (q (w 0xd6421783909897 0x313e2d0890e989b 0x314623b851d0931 0x101435883b508c1) (w 0x127c2cb8591085a 0x4b42c84c538a62 0x315e109833098ab 0x2772394c7291001)) (q (w 0x1d6426a49dd88ce 0x142c5c94c598fee 0x18243664b938a12 0x1c543cf4c5b8522) (w 0x316a62fc09318bb 0x1a423abc7571012 0x11a426b4c5b8456 0x318e4d886be98c3))))) (q (q (q (q (w 0x5c2632c55d1171 0x15843654171843a 0x319e35388d8843b 0x2cde0138bed166d) (w 0x94a497c59b125d 0x24325f6c25103f2 0x1b94634c42301f2 0x31b618a82a098d7)) (q (w 0x314e06d80df18a5 0xcfc637c101025d 0x9c204858d0b2e 0x1af436081e918a6) (w 0xbac384433f8a62 0xcda629c25117da 0x2c12638c2b9022e 0x31ce15182a7040e))) (q (q (w 0x6ae0fa813b0355 0x1a9a0fac0fb0b1d 0x31de33f8c7592e6 0xaa263cc2b10f41) (w 0xa9a63dc2a303b6 0x1d44154c7d81b2 0x320622e859698ff 0x9a641c351072d)) (q (w 0x1af416582cd081a 0x32164d385270d82 0x9a643c40d0d79 0x243a644c2d905b6) (w 0xf1a645c385070e 0xcbc12a4c8d8be6 0x1c543a9818f0126 0x28643cd879f0de2)))) (q (q (q (w 0x1d41c185dd001e 0x84328432f82ce 0x1dc37347158046 0x1e6e0b3859d04a6) (w 0x4ca647c5531685 0x10c427a41018202 0x324638387f68267 0xe42615cc2b14b9)) (q (w 0x324e2e385cf0bda 0x30361e18c0d078d 0x2862536c38314d9 0x86c3e54c958e22) (w 0x325e32e8ad88f97 0x63264cc1670319 0x151c5dd4c9b8436 0x327e2b786d4993b))) (q (q (w 0x434650c1070549 0x3296176824e9947 0x1b32653c1bf0c45 0x2972654c2f91606) (w 0x15ac36c4cab8a92 0x198c2ab86ca995b 0x3440668a36995f 0x32c0638a369963)) (q (w 0x28fa659ccb10666 0xcc21f9c3f107e6 0x1b4265ac3350192 0x122265bc6630aca) (w 0x151c36e4cb988d2 0x261a65ec2df1977 0xa824c3c6550b36 0x264c3ef4cbf857a)))))) (q (q (q (q (q (w 0x1c1c3f247df82ce 0x33062b886d89327 0xaee374875b0575 0x1d423adc0790951) (w 0x1d4c1294c95992a 0xce619c82469987 0xa8a662c5170d6d 0x331e26b82df0136)) (q (w 0x12aa664c4770939 0x33363548ccb948e 0x1b3a667c0390145 0x334617d825101ee) (w 0x1aea669c66d0e11 0x10e266ac2ab09f2 0x294c52144398aa2 0x15941c084a68aa3))) (q (q (w 0x1aa44d1833299af 0x336e0e282a699b3 0x33760df83170551 0xaa266fc4230b6d) (w 0x1cec0b74ce1837e 0x86c22186848e77 0x11a4282848899c7 0x339e28286ba99cb)) (q (w 0x2c9a674c2c9048d 0xcc2593c74d0f32 0x1b5a675c1f903de 0x57412f4ced8616) (w 0x33c64c4876499df 0x3b607580ed0d9d 0x28fa679c5730db9 0x15242544cf58a1e)))) (q (q (q (w 0x15743674cf788de 0x33ee178870a99f3 0x1a2a67ec3150dad 0x15742544cff88aa) (w 0x340e106868e9a03 0x199c3664d05886e 0x34062378d009a0f 0x1aea684c5651385)) (q (w 0x129a685c2b90a16 0xe0c686c46f0a92 0x34462f589c09a1f 0x20a689c55d1475) (w 0x16946534d158206 0x122e4f2848a994f 0x1ac24f2c4bd171d 0x34662f98d17897a))) (q (q (w 0x16e268dc075011d 0x12a25e2c165178a 0x172268ec4ab0846 0x154c2bf45c98b4a) (w 0x159c17886d09a3f 0x348e2d285ce9a43 0x3496123827702b5 0x4c2693c0d90175)) (q (w 0x7640e14d2981ba 0x34b606b80b89a57 0xf9a697c11d19b1 0x12e404c4d3187fe) (w 0x34d62ae86ca9a67 0xa9269bc40d06e9 0x305269cc0e301b2 0x8643854347868e))))) (q (q (q (q (w 0x59c03a8820982b 0x160269dc24f04a2 0x2832288c11b0a22 0x2ea099c4770266) (w 0x1c1269ec06300d6 0x8b434a4d3f87f2 0x350e18686d69a83 0x171a6a2c30f0db1)) (q (w 0x12c42c64d4782f2 0xb6c3604d4988ba 0xb344d84d4b9236 0x2dea6a6c6c10d7a) (w 0x137426a80f1018a 0x26c416586be96f7 0x353e6a68537157a 0x354620780e3004d))) (q (q (w 0x4a6a9c0130781 0x30da6aac27704f2 0x242a61bc96713a6 0x1adc35d8637056a) (w 0x35660f88c469aaf 0x1b2c25384250711 0x1bac3e743898aa6 0xb1416380268f9f)) (q (w 0x35760e086269ab7 0x212443c8b9f10e1 0x30864828c209abf 0xa82251c69b0945) (w 0x8b43464d618592 0x359615888489ac7 0x6126b3c0690931 0x2e1c67c4d6995d6)))) (q (q (q (w 0x1d2c4a54b8788de 0xd5c69b4d6b8f3a 0x35be1ab83749adb 0x13d26b8c98914f9) (w 0xd5c1bc4d73816e 0x35de2878a7c9aeb 0x35e63de880b1459 0x111a484c62d1211)) (q (w 0x1742654c3b9876 0x35f628786e09af7 0xcca6bfc0b7054d 0x65c12f4d818222) (w 0x1b1415583309b07 0xcc233dc62b0cf6 0xd741cb4d85839e 0x17140cb860286bb))) (q (q (w 0x86c19b4d878b9e 0x362e2ef86a49b13 0x252a6c6c3e509dd 0x109c33f4d8f85da) (w 0xadc19844198832 0x364e03682469b23 0x25326cac2b10d71 0x25d44ce494d88fe)) (q (w 0x109c5e1499d93a6 0xadc31c8b189787 0x199417c86cc9b2f 0x366e23e86a09b33) (w 0x367619381470551 0x1adc1e4862b0c41 0x8643404d9f89aa 0x84c60a4da18c72))))))) (q (q (q (q (q (q (w 0x73c37a8336982b 0xadc3548b190fe2 0xae428c86ba9b47 0x369e2338a869b4b) (w 0x1b3c6d4c0f50951 0x142c28486e49b57 0x36be05b8a0c9b5b 0x36c6237855d0f99)) (q (w 0x2d8a6d9c0cb0665 0x36d62a9894b14a6 0x36de3cc880913b1 0x1af26dcc50f0e81) (w 0x15344eb4dbb8c7a 0x36fe0a0815a9b7b 0x37061fd83f50b09 0x370e0e781d5066d))) (q (q (w 0x320e6468c830789 0xdd2646c50f0d6d 0x371624f849908f2 0x1b5a33bc7cf0ced) (w 0x32ec2c047cf860e 0xb845154cbb85be 0x372603482469b8f 0x12626e5c1c10c45)) (q (w 0xb243624dcd8972 0x37460a1815a9b9f 0x6323dfccc30f7d 0x270a661c1d1039a) (w 0xac43e54dd38aae 0x375e24086a09bab 0x143c6eccb170d6d 0x37762a98a3a9bb7)))) (q (q (q (w 0x377e2a684ff0afd 0x34526f0c2c30d81 0x27dc0194d15808e 0x34ae0a18d2a93ef) (w 0x4fa5e5c2051795 0x16b46ae413f8396 0x2d7e2d48b5e8397 0x28ba536c5d514d9)) (q (w 0x17945b04a2f8b36 0x2e061a58b8096c3 0x1f7a3f9c3570fe5 0x8c2a047df8bb6) (w 0xcac647453d8a7a 0x261e2eb89868a83 0xde2555c31d1555 0x323e1e183c5080a))) (q (q (w 0x15126aec31b0dad 0x13dc27780d90816 0xff42314de3941e 0x141445b4de58852) (w 0x2f7a57acaf5114e 0x11c05c4de785c2 0x37ae01085449bd3 0xfa2648cc910d6d)) (q (w 0xf941c84ded8802 0x37c64ed8c0e9bdf 0x15a40194df39b2a 0x37de0c185c69beb) (w 0x37e654189db1b29 0x1a346fdc1d7045d 0xbcc11b82569bfb 0x37fe2148be084af))))) (q (q (q (q (w 0x676641819d0025 0x12a641c17f0065 0xc3c5544e018212 0x1a562fb86949c07) (w 0x136c26a80f3199d 0x33ac09d81ac81e7 0xfec062862d1216 0x30b45b882930522)) (q (w 0xac411b87411b2a 0x248c3f387551312 0x3163f886f50fca 0xcc209dc12d0b29) (w 0x32d20d6c2b70432 0x2bc1534cb5841a 0x33ae06686e4999f 0x37a2702c5050d6d))) (q (q (w 0x17bc2e34de98206 0x241f081c49c0f 0x10bc1ac83e687c3 0x1a7c0858bfc9c13) (w 0x29b454a84ac97fb 0x17742dd4a958706 0x19745164e0b82ce 0x1af2706c7bd1016)) (q (w 0x32245da4d4b9a96 0x70a707c52b0a5a 0x384e2d68e11840e 0x38565ad86250dae) (w 0x384e3108e130c49 0x1bba70bc7e9103d 0xbb436846ef8a92 0x386629284f48da3)))) (q (q (q (w 0x386e2978533004d 0x126424e84b106e9 0xbb4139888c9c3b 0x2c3e0868b0e9c3f) (w 0x13ca710c3170db9 0xa6c013893b07ba 0x188a711c2cd0596 0xb840624e259236)) (q (w 0xb7c36e4e278d52 0xef426180129c53 0x3652715c5ed0782 0x25f467c4cf199e2) (w 0x31606286a69c5b 0x248c705869904a5 0xbb44444e2f92ce 0x103c24e4e3191ea))) (q (q (w 0xca719c69f081a 0x79c1234e358aea 0x38e664486bf1c6f 0x9a71dc9931201) (w 0x173271ec5290a4a 0x39062f48e3f871a 0xa8c0dc80af004d 0x264c3544e438542)) (q (w 0x414693499388ce 0xaea693c2a70542 0x176c4694e4583aa 0x1746e64e479076) (w 0x24ae49586209b9b 0x329611c815f1949 0x19d26c2c1d51b09 0x173a724c6cd133e)))))) (q (q (q (q (q (w 0x298c1234e4b8866 0x393e1658abe9c9b 0x24e40f484030ca5 0x394634f89610c46) (w 0x9a729c3cb0e15 0x38ea72ac2c1057e 0xb641234e3b8b36 0x15bc5544e5782ae)) (q (w 0x396636a86d7021a 0x3120dec1bd0065 0xc3c66040c585c2 0x24346d68d569cb7) (w 0x1b3c4cf85630e12 0x31243f38989185a 0x355a6d6c7e512ea 0xbdc6168b930e12))) (q (q (w 0x2e4c331821c9727 0x26244ba8c491b5a 0x1af25c9c7e70fca 0x30a26d6c6c10e26) (w 0x26244b84e5d8436 0x398629c8c889cbf 0x26aa731c6bf0d7a 0x1c4c7314e65896e)) (q (w 0x31bc2c647139416 0xb2c5844c6f8b2e 0x39a623f800a9ccf 0x18a4735c7a71795) (w 0x2bc4984e6d8d3e 0x11dc506893189de 0x24c649884f09cdf 0x136a168c2d112c5)))) (q (q (q (w 0xcb44de49638a0a 0x1f943f789750f62 0x143c58b86bb0d52 0x332c352432d8aa6) (w 0xc3c36b4ccb88ce 0x31161f98c449ce3 0xa82669c66f19a5 0xc5436e4e7383ba)) (q (w 0x39de4d186ac9ceb 0x27da73cc42b0721 0x24273dc5c70306 0x24600786ad135e) (w 0x1d924d7c98915cd 0x397e1588bdf1cbe 0x39de2f08e771cb9 0x2b621a2c34507a5))) (q (q (w 0xf943104e7d8436 0x3a0621b86929cff 0x1a4c34581e3045d 0x3a1610186909d07) (w 0x2342180c3010545 0xc4c0194e87823a 0xc740194e898622 0x3a360bb825e9d17)) (q (w 0x28a747ce470d59 0x1ca41494e918e56 0x3a4e55586d88e53 0x3a5641c85e11195) (w 0x33025d5cbab1075 0x2745c84cc1863a 0x3a5e30185cc9723 0x289a74cc4f90cf5))))) (q (q (q (q (w 0x11744fc4c7598ea 0xf041fe836293f3 0x2a9427a436d86da 0x1afa74dc4770266) (w 0x16e274ec2d90c92 0x363274fc1650cd6 0x11c0434d8d88fa 0x356c66740878206)) (q (w 0x188c31f8b0b199f 0x9c1ee8b5a9d43 0x3a8e207862096b7 0x3522752c3f51c89) (w 0xb340134ea78a3a 0x10141d684349d53 0x13bc23b837906ee 0x3ab628788809d57))) (q (q (w 0x1b12757c4770d41 0x1b12758c4f30536 0x3ac675883d5126e 0x2312759c50f1211) (w 0x242446a4eb58a1e 0x236c46b88a91d6a 0x3ae65078eaa9d6f 0x23aa75dc5730da9)) (q (w 0x237275eca871212 0x1e3c4ba8ebf8d9e 0x119c75a84869d83 0x3b164548ec39d82) (w 0x151c45482df1d85 0x15a414d86c311b6 0x2312361c4ef09ea 0x3b1e46e8ec38aa6)))) (q (q (q (w 0x163446d82df1d8a 0xde41dc84051d62 0xd9475d800906ee 0x235c75a8ebc9d63) (w 0x1af446d88a90ba2 0x1b0c2328eb10ad2 0x3aec1b28a0f0396 0x3ac62d486a08d87)) (q (w 0x237475eca8f11b1 0x151c16f85d11d8b 0x11dc75d84ef1d93 0x3b1c7624ecb8d86) (w 0x2332766c2df0ba2 0x3aec7664ecf8aa6 0x10a41ba83b90b1a 0x4cc76583d509d6))) (q (q (w 0x2a1a361c0090d86 0x23c44658ecb8a1e 0x3acc4664ed1915e 0x22d2759c8eb1162) (w 0x255a769c8d119ea 0x25d476986cd137a 0x1a943f387e512f6 0x37724abced11d66)) (q (w 0x23b446786a512ee 0x255c47988fb11ee 0x3ace75988f092af 0x234c41d8b9f10a9) (w 0x1b3c40487bb11aa 0xb7c76082671da6 0x23542cd88d29d83 0x3b062a38ec09da3))))))))) (q (q (q (q (q (q (q (q (w 0x15a47608dcf11b5 0xeb42f685f9086a 0x283c1bb84050396 0x241b285d106f2) (w 0x2272760c6c31d76 0x3972769c8e10706 0x237c4108ddd1736 0x239c44288c7107a)) (q (w 0x7ac13982329dab 0x154c46542338062 0x154c4634ed791ea 0x23ec2a988ce9db3) (w 0x8ce51e82329db7 0xf541ba80270bf2 0x2bc14f800909de 0x3b0423b81330536))) (q (q (w 0x29b444b4a3d8d86 0x20243dd88d511a6 0x2e2e46b88dd1716 0x17e41b98233004d) (w 0x151c21881cb1716 0x2bc14f8ebb147a 0x11dc75881330536 0x1a42119c6c31d82)) (q (w 0x269463346c3845e 0xb7c7624a3d9012 0x3aae2b98eaa9717 0x3ae2760ca3d0d99) (w 0x151c5c54eb98012 0x17445078eab1d72 0x3b2c4684b8b8012 0x3ae647c88fb116a)))) (q (q (q (w 0x245c585f306ed 0x298c24c4b8b8466 0xee42fb8315060e 0x2475583d506ea) (w 0x199c4694a6388ee 0x23747608ecb91aa 0xdd42f482df1d83 0x174427783d507c6)) (q (w 0x2e2c53184770012 0xcec3484edd8466 0x3b7e2a38ec48677 0xb7c2e88a631dba) (w 0x28ba531cb8b0466 0x235446988970706 0x1b3c40487bb1dbb 0x17cc16f85d111ba))) (q (q (w 0x13bc2a381cb0bce 0xdd41ff8eab08ee 0x8cc0048a630be6 0x3af475c42339716) (w 0x151c2b484651402 0x3aac19284f309ea 0xbc16f83650ba2 0x13ca531ca0f0062)) (q (w 0x1af44ab4b8b8ae6 0x1a7c2328e13146a 0x298c27984f50ad2 0x9416f83650ba2) (w 0x2e2c1948377075a 0x241bc80230172 0xc40178a0f000a 0x3ad445449578466))))) (q (q (q (q (w 0x2624755c6b714c7 0xc9413589569d6b 0x8c05c8b8b0652 0x240028379141e) (w 0x255e1198031005e 0x1f7a5c5c46710cd 0x22aa3efc6550b36 0x22ba75cc8ad0b36)) (q (w 0x166c2dc4ebd88ce 0x122e24586a49dc3 0x4ca771c3b90931 0x141ba80230172) (w 0xbc11989570012 0x3b9e06a80b89dcb 0x11dc00281330932 0x255c77283b9005e))) (q (q (w 0x41427942338466 0x241bb4957821a 0x119435e8eb69dcb 0x80c2b584f50d22) (w 0x1405c84f30066 0x3ba62e88ec09d6f 0x3ba2775cd95111d 0xac457b4eed85be)) (q (w 0x235446d888311ae 0xc8257bc98910da 0x3bb4777c27304ce 0xcc3108eb716be) (w 0xde450789570046 0xed41d6800906ca 0x188a75bc2331dca 0x197476c4ee5840e)))) (q (q (q (w 0x3bb636786cd1dae 0x283c0118c0909dd 0x1475b869f06f2 0x295c5cf4c098012) (w 0x234c46a88551a0e 0x17e446e8eb79076 0xc445af8ee91de3 0x13cc05a8033062e)) (q (w 0x3ba60e582df0ba2 0x3b2601983171d91 0xc445af8ef1021a 0x3ba40868033062e) (w 0x283c1bb81cb075a 0x8cc00482df0ba2 0xc640194c099812 0x3bce0dd814c9dd3))) (q (q (w 0x8c77acee306e9 0x1474d80b91dce 0xb460484770012 0x3be62d68ee49def) (w 0x2cbc46d4ef79dee 0x3bf65cd8be69df7 0x220a77fc12b004d 0x4145064f018436)) (q (w 0x1d454a4f03821a 0x3c0c77b8032952b 0x237277bc2331812 0x3c0c7644f05951e) (w 0x11dc1198aa509de 0xdd2764cef71812 0x3c1e2f98691080a 0xdcc013815703d5)))))) (q (q (q (q (q (w 0x2478382770bfe 0x80c1038ec91d62 0x3a6c14d8477015e 0x8cc6048f030066) (w 0x3c0c0198ef91dee 0xdda119c2331812 0xb72604c3ad06a2 0xdea764c023004a)) (q (w 0x1faa77bc3b5080a 0x1fae1bb837b000e 0x1ae277cc9f11dd9 0x2cbc7554f07965e) (w 0x1a42755c98911b6 0x3aca784c2031dee 0x22c645888f708ce 0x22c43528eab0fcd))) (q (q (w 0x2a458c3650ba2 0x124755c6a106ae 0x24fc2b588b10bda 0x4ba458c02d0fd6) (w 0x15e42cb80d304ca 0x1fac1dc84ef1dee 0xc41908a0f09ea 0x13d427788b1005a)) (q (w 0xce2759ca0f127e 0x2c012804502b6 0x3b9a19cc5a71aea 0xce42e74f0b808a) (w 0x1fac2f882091812 0xb7c2e88ec1005a 0xce42f68ef08673 0x3c244588eb30612)))) (q (q (q (w 0x1fac27782df0ba2 0x283c119893f09ea 0x13ba184c6bd005a 0xcc19cc573127e) (w 0x9ac76f47eb941e 0xca4192893f09de 0x255c16f85d10fd6 0xc261198309141e)) (q (w 0x24fc27a80b71d55 0xc243f5ca0f0466 0x22c60b3892e8613 0x13d4759c0b70015) (w 0xd4c77a4ec1927e 0x3c2c23b84ef07fe 0x3bc61848e9b020a 0x3bd61da840508bd))) (q (q (w 0xee426582751d2d 0x1fec24c80490b82 0x170435784988b83 0x2a5440f45c18016) (w 0x225c42a88d511a6 0x371425d8a9591ae 0xdc41ab85cf0bf6 0x1a442e0835106de)) (q (w 0x41478582030636 0x15ac4dc8ef50066 0x41477885470ae6 0xc2423b82331d36) (w 0x170677a869086e3 0x20a74bcedd11b9 0xd441c84047808e 0x3c2655284ee9de3))))) (q (q (q (q (w 0x3c3618484770062 0x231440f8efd181d 0x3bf6436888311ba 0x3142787c5870d21) (w 0x15e47878e9b1e16 0xc941018f0d0062 0x3c461848f0306e2 0x3c4e24c8f0b1d35)) (q (w 0x3bc278ac0310af1 0xee430143ad875a 0x3a6c7858c5104c6 0x3c66031800a9e2f) (w 0x99c78b4f1b8932 0xc847868f111e2a 0xdc41848f03064a 0x236477c88dc9e23))) (q (q (w 0x98478a83289df3 0x174476f4f159e06 0x3c5c2598f129e2f 0x9841948f0d1e2a) (w 0x11dc16f83711e22 0x3aaa1b8c3091e06 0x1a442fd4eab88ee 0x3a6c05b8eaa9e1b)) (q (w 0xc2618483710466 0x22221b8c031063d 0x3aae43d888514da 0x3c465c58a431025) (w 0x3c4e477862d11e9 0x119c2cd8655152d 0x228c47a88e70706 0xb441234a9791de)))) (q (q (q (w 0x214c45888389e2b 0x3c5e46588c71192 0x357e4378d5f105d 0x217c4728b9f1089) (w 0xb445324f1d91da 0x35ce23f8d729e3f 0x384a790c0330862 0x947094f2396de)) (q (w 0x13bc5ac8d751e4b 0x255c7918033127e 0xee44b24f27941e 0x3c8c4828c210016) (w 0x8cc1848f2708ee 0x308c7858ee292cb 0x3ca623b84ef09e2 0x30866108f2506e9))) (q (q (w 0x2e40118d6f0c41 0x11dc5ff8c2309ea 0x8cc1848f271e06 0x3c2c7718c209e4b) (w 0x3c9400380330266 0xc247938f0308ee 0xca099c9650466 0x11fc278496596b2)) (q (w 0x2e8a610c1050016 0x241400549a39346 0x1a7c14f84f49e4b 0x4ca793c6210c4a) (w 0x253400547eb8fd6 0x4cc18482331b1a 0x18463785789e57 0xee41da8dcd0932))))))) (q (q (q (q (q (q (w 0xc5c7928f271846 0xc2411980310606 0x1fac78184770266 0x308c7934f259e56) (w 0x3c84184823317fe 0x3c0c0998f2b1e4a 0x356c12341338fd6 0x36408280b88467)) (q (w 0x262435b88da8613 0x1c18484f68fd7 0x281423e8a0f0613 0x35d46cd8a0497ff) (w 0x2362781c1330816 0x1faa792c8a91b4e 0x23644f987eb9df6 0x16642e78ed09e57))) (q (q (w 0x80c3488f2a9e5b 0x3cbe2b9810d0066 0x220c46b8dd51075 0x1fac3b2886d10aa) (w 0x23cc3d088449e63 0x21dc42f888d11ca 0x5140f582ab1e62 0x17e42f686a10b5e)) (q (w 0x9dc2ff45af86ea 0xdbc1ab85cf1e67 0xc6c18686910b5e 0x3cbc01982070406) (w 0x15cc1d689b91dea 0x13e42e886d5021a 0x38f428e84770816 0x16be0998f030a4e)))) (q (q (q (w 0x3bd60ef81e1048d 0x14747664f2f8d22 0x3b362d781331e06 0x2a781c04b0015) (w 0xc241ba4f3582ae 0x3b32184c4771846 0xc922d7c5af1dde 0xc241bd4ecd9d0a)) (q (w 0x1d0444143098816 0x2fc44224eef90da 0x21dc42f88e511ee 0x3ce63fe8eee9e6f) (w 0x12a79dcb3d0015 0x2c0428f3d89ce 0x1fec0054f3f9e46 0x4240828f029e83))) (q (q (w 0x3d0c5e48ecc9e87 0x3d0a5e4c7d9177a 0x3cfc1944ecd967a 0x2f2419d83209e7f) (w 0x2c8a19dce3d08ee 0x2c8e0db80330b5a 0x3c8c005825b1e79 0x3b343ec8bbd0066)) (q (w 0x3b942d28ef884b7 0x147416f85d10652 0x3be659e8f029793 0x2f2623b8ecd1791) (w 0x11dc5de827f1e7d 0x3c0a766c3211c7a 0x3b340848105177a 0x1b5419d825b1792))))) (q (q (q (q (w 0x11dc24a8e3d06de 0x300418483b517fe 0x96e2d781330816 0x28146ba800912c9) (w 0x4344a243098816 0x18946958f1e8677 0x102c19d83250016 0x4341848e3d1646)) (q (w 0x4cc12d84df1e46 0x96e2d789050b5e 0x91a184c0751025 0x9a192c0e101c6) (w 0x137c310433b8a46 0x24160dc86228b5f 0xa9a4b2ca050265 0x15cc3ec4b239d66))) (q (q (w 0x7640ab8b228fb3 0x96c71e8d5b0466 0x4cc2058965092a 0x96e6838ed88267) (w 0x189a4b2c5f706e9 0x5640f54b238372 0x251618b89449793 0x7aa5ffc31119b5)) (q (w 0xdd2600c2070406 0x15a421a4cdb8be6 0xd5e1ab8d9a886b 0x199c47441338266) (w 0x195c46f4d7591c2 0x220a46fcd750cba 0x21b442a8d7585c2 0x22a45318da69d9b)))) (q (q (q (w 0x1b5a6d3c8db11b2 0xbc5524f1f8266 0x3cda791c4ef1e52 0x21dc42f888d05c2) (w 0x3cfe28e8a049e7b 0x28127a1c2270d21 0xb9c4434f458a4e 0x3cbc71e4f4790e2)) (q (w 0x1ef476e4f49892a 0x13ba7a5c6a50fda 0x3d3661183750816 0x378c1da8f491e45) (w 0x2dd44364f499e9a 0x13bc7918a0e96eb 0x3d267a48f3f1e9f 0x24527a8cad310d9))) (q (q (w 0x2394476885f0cce 0x12843ce4f5390ee 0x215411b8b41172e 0x1ef44ba89231abe) (w 0x1a943f387ed0fca 0xee41da858c8943 0x236476884a09abf 0x2154179886c8943)) (q (w 0x1b2a762c8dd1d8a 0x1a943f289751d96 0x119c2454f5591b2 0x97c2e187fa9eaf) (w 0x1fee2e88ec50c02 0x37a43fd85eb1ea9 0x23740118e191692 0x1744611837506ee)))))) (q (q (q (q (q (w 0x3d5446e47fb8a8e 0x1fec2f48e198a8e 0x3d2478f81330ba2 0x3d260c1825e8ff7) (w 0x97a7acc2270065 0x18022e1c6a10b86 0x21727adc5c304c6 0x1d54356887515a6)) (q (w 0x2d0c4048807134a 0x37a41558f5b11ba 0x8c362898f0136 0x308c1ba837709ea) (w 0x151c78f81330ba2 0x3d763fd8f451e9e 0x18347afc1071e15 0x17a45304f619d36))) (q (q (w 0x283c27a80231692 0x3d741dc8f6106f2 0x1fee3fd8f451e9e 0x237436182610941) (w 0x386427980b9005a 0x26f2250c0250046 0x1282530c8c91e8e 0x3bdc50785e90bee)) (q (w 0x11fc502837906ee 0x174478f87fb08ee 0x1fee0d980328943 0x126470cc0610015) (w 0x91a7a7c02306f2 0x13d40ad8f5d9e16 0xde450780251d92 0x3d8e5de800a9ec3)))) (q (q (q (w 0x23f627888fd008a 0x37a43128bcb04bd 0x283c011802509ea 0x29543004f6586f2) (w 0x3d7c27a4f679846 0x3d8c0134f6989de 0x3db603580631ed7 0x6f43fd8e19004d)) (q (w 0xdcc7b647fb8c46 0x4cc7b28e198932 0x3d962508f670772 0x3dbe4478a2d1101) (w 0x283c31085ad1ec1 0x9c110820a9ec3 0x187c7a78033030e 0x3da41f187fb0b5a))) (q (q (w 0x4cc7b083730932 0x3d9c2f48f650772 0x9436141878942 0x12623fdc02d06f2) (w 0x38643fd4f4f9eda 0x12847b383b50772 0x2cc7b54187830e 0x3c3c2e047fb8152)) (q (w 0x70c24c8031044a 0x3da45a480050c4a 0xffc1bb8f4d09ea 0x25942fb8023004a) (w 0x189a0c3c4a1030e 0x3cba2e0c5ad036e 0x125471e8375076a 0x61e0c3840b140a))))) (q (q (q (q (w 0x18942d68f430385 0xde450780250c42 0x16b40de862292cb 0x320462d8efe9c33) (w 0x12647b483e30af2 0x3c7c4b283731e52 0x3d9c1da83b9030e 0x9a476249658942)) (q (w 0x25942fb8f4d0a8e 0x25960c38f1f0ba2 0xee41ee8f4f141d 0x12844b28bfb1846) (w 0x3bfe0938c8092cb 0x4cc1a182711a51 0x281471e822b1e7e 0x3be2694c40b05a2))) (q (q (w 0x34a41a189fd01f6 0x125471e822b05a2 0x61c4b2840b140a 0x18820c3c4a10266) (w 0x259634f8477141e 0x21220c3c4a1030e 0x36ea4fec86305da 0x61e25081871e8a)) (q (w 0x37d2250c4f91e55 0x28f43654d298ada 0x37a42e18ec4947b 0x8c27784f50a8e) (w 0x17445028379141e 0x76c12345c38bfa 0x3a6c7af84989bd3 0x17447954df59e46)))) (q (q (q (w 0x3c7c2e18df509f2 0x61c09986030772 0x3b1653188da8b87 0x237c51e4ef99e56) (w 0x1245a44a3d91ba 0x17c427784f51e47 0xde41bb8a0f0046 0x3b240cd82469e57)) (q (w 0xee4249837504de 0x170c2508f2b1bea 0x173a250c1870ba2 0x9b402345c382f2) (w 0x369a023c17704be 0x13cc05c80fb0b1e 0xcc5af893e84db 0x9b46d3856d0ad2))) (q (q (w 0x11fc23b85d10bfa 0x163c07d80b884db 0x15ac51e4f2b89e6 0x17c477c8f2b0a8e) (w 0x302401183b904da 0xde41bb8ef7141e 0x128423b847f140a 0x9b60c383650ba2)) (q (w 0x9b40c389430bf9 0x169461186208943 0x3144414a3d8be2 0x316436885511ae) (w 0x34ba77cc1b30c45 0x233c42f882905c2 0x262435d8877111a 0xaac13a86a70fce)))))))) (q (q (q (q (q (q (q (w 0x3cbe0ac82471e2a 0x53247ec8fd0931 0x98c797415382a6 0x23f427c84951c7a) (w 0x378c1b983b90ba2 0x128451e88d90bf6 0x2a47ec18704da 0x2dbc0194de39c32)) (q (w 0xc40e14f2f89be 0x142bc8f618c4a 0x9427a8bfb1692 0x28141bc8a0f0046) (w 0x25d436588dc9ecb 0x2d0442b4f678fca 0x2d044394f6d90de 0x23747b6865d10b6))) (q (q (w 0x3d9e3f28f6712ea 0x76c12384951ed1 0x18942d68d2b0386 0x15e401883e30c42) (w 0x9b447e8f1f1eca 0x3dc6607886c9edb 0x42c3528d831ecd 0x151c78f88d91eda)) (q (w 0x17442508a3d11fa 0x128613681870266 0x283c2c780fb1e51 0x13bc27883b9076a) (w 0x23f679f856b1e9a 0x2374436891510a9 0x3ca4507491592ea 0x28f62508f3f09de)))) (q (q (q (w 0x169431182050b9d 0x28f42b483ad0066 0x1a921d6c26d0942 0x13d40238d839ece) (w 0x360a023c547141e 0x9c10f820b02ee 0x12647b480610c3e 0x16b4005804706e6)) (q (w 0x236401983b90d42 0x15a41d685fb0bfa 0x4cc2e88a3d0a8e 0x9b425088fd1e7e) (w 0xed40fa4047830e 0x15b47a684f10772 0x11e2508f3f008e 0x3caa030c50f118d))) (q (q (w 0x259402341778ada 0x3d1435e404784da 0x21b2023c047030f 0x8dc42a41f5969a) (w 0x9b6170887c843f 0x290a1d6cf111091 0x2d7c00544a188ce 0x8dc3ce48fd8066)) (q (w 0x28f6780883a92cb 0x216a136c26d109d 0x21725a6c88905c2 0x238c478888b18f2) (w 0x97a6c1c8751086 0x307c42b4f0182fa 0x1f3442b4c1f909a 0xe0c7054f11909a))))) (q (q (q (q (w 0x214c2218c1e9e53 0x73c33f4c1f909a 0x290c41041cf8d0a 0xf8c2b484ee9e8b) (w 0x3db62a9886a9ecf 0x6f40a64f7385ce 0x3dd61f18620837b 0x21aa7bbc0fb0b25)) (q (w 0x3dbe7b78a83145a 0x3dde2b68f7709e5 0x13ca7bcc4671169 0x3b3c47c41038206) (w 0x3b3e176886291f3 0x2212081c10b0205 0x219a7bdc86f05ce 0x3df643b886b0a1e))) (q (q (w 0x1a025e3cbc710f1 0x1e041d34f7f8c5a 0x3d1c3338f7a8f03 0x12d46b34f7b8d9e) (w 0x3c7452b8f529f03 0x21cc3a0888894af 0x1adc55a862d1e3b 0x59c5584f538d76)) (q (w 0x37c66f887409f07 0x3e16123827900d9 0x1a02030c06111c9 0xb8442b4f878fa6) (w 0x2cf478c4f89910a 0x220c63c88549f17 0x30643a04f8d9076 0x222442d8f831f1f)))) (q (q (q (w 0x3da27c8cf8d1082 0x3e4e7c2824708fe 0x211c4478c7910c1 0x31e643c88e711ea) (w 0x2a947cac02f1e15 0x3e5e23b8f691d36 0x22d253cca7914f9 0x82c0194a97952e)) (q (w 0x140bb8f2b0ad2 0x3e4c0ad81430282 0x940118ec9046a 0x9cc5028a0f06f2) (w 0x17cc1dc8ef70266 0x3cae02383770bf2 0x3adc7988b4f1ef9 0x50c31388dd14ae))) (q (q (w 0x3b241338f9302b6 0x283c13980250046 0x13d47b28f2294af 0x3cac52b869f09de) (w 0x283c5028f1f0ba2 0x17e42f983790046 0x295e02383770bda 0x11dc79f8f3b1f2d)) (q (w 0x295c2598c5100c6 0x31e447d4ec9808e 0xee423b8f4e98f3 0x12647cb8a5706e6) (w 0x3c8e1dc8a5708ee 0x3b6676c8f9110d9 0x3b6477ec2791df9 0x17e413388db18f2)))))) (q (q (q (q (q (w 0x3b240238f2309f2 0x9cc0234c799e3e 0x3da424c4c7998f2 0x3d840244ed988ee) (w 0x2fec5a48579000a 0x11dc791c4ef09ea 0xdd401180250816 0x295c78f8c791846)) (q (w 0x8dc6da4c799d92 0x2cfe0188b3e9b6b 0x8c012840b1e45 0x31e42f98cdb1846) (w 0x11c52b84771e3e 0x40c0414c799d92 0x102c3578ed88207 0x31e42f68c2306ea))) (q (q (w 0x11e0c3804714ae 0x364a0c3c56b0b19 0xca52bc2bd04e2 0x195473e4c799de6) (w 0x211c44788ef1e26 0x336e47d88e711ea 0x364e46c8f571151 0x3b2663c81730065)) (q (w 0x3bce05a856d09e5 0x215446d8ad91c61 0x83446e8edf11be 0x295c13184ef0556) (w 0x5cc34f82a10416 0x10d40198ec90376 0x2c0e581551df6 0x35cc2e885fd030e)))) (q (q (q (w 0x8c6e78c091dee 0x4cc5078ef306f2 0x322c5174a57808e 0x1ef42b3803b1d3e) (w 0x1a943f68a931326 0x23546c98ecb026e 0x22a441d88dd0016 0x174476888d911a6)) (q (w 0x3bdc49581871ae6 0x35cc52b83770bee 0x369c1b28047141e 0x11c2e883651b9e) (w 0x24ae6538032830f 0x6ec15484e90d41 0x15a400585a90066 0x283c6b98ef31abe))) (q (q (w 0xddc0c380470266 0xd942e88da6830f 0x61e0238dcf030e 0x3c1a52bc1470b9d) (w 0x236c3dc8ad99312 0x234c105815d0b72 0xaf466d823511be 0xcc0dd82a10556)) (q (w 0x2c0e58ed1086a 0x35cc6e78cad1de6 0x86c3f58f86846b 0x220c46a8a630caa) (w 0x234c46d88d71076 0x50c7c24cad9df6 0x32b2764c2a119b7 0x2c0e58ec9057a))))) (q (q (q (q (w 0x17cc2fc85ed046a 0x30240118025030e 0x17441bc83771dee 0x4cc5078d731b9e) (w 0xee41bb4187808e 0x2a0c3ca05030e 0x356c01382a1036a 0x18c0358373046b)) (q (w 0x5540ba8c78940b 0x3c32507c00b0b52 0xdcc3008405033e 0x12640358063046a) (w 0x11c0c384770266 0x30261768882846b 0x18c656ceb10015 0x61c23b8499046a))) (q (q (w 0x52c112820a846b 0x1a8400580330292 0x15a45fd85fb0c02 0xee46118d731e9a) (w 0x61c23b8047046a 0x283c3014ec98266 0x3b7e6048854941f 0xcc7a188d91e0a)) (q (w 0x23742b585690a8e 0x3d6c764856b141e 0x17447c081030ad2 0x308c5fd8d730266) (w 0x11c7a68375080a 0x61c23b82350772 0x180413a84ca8207 0x3b2623b8eb0941f)))) (q (q (q (w 0x35cc0818a0f0016 0x61c11a83b91846 0xbb475b4103808e 0x9cc11ac8551106) (w 0x17d42e8826711ba 0x308c36b81cb1e66 0x11dc0998499140a 0x2c0818047030e)) (q (w 0x61c23b849900c6 0x11dc24c8063195a 0x40e08186af030e 0x28166ad8ae50465) (w 0x40c20584951c7a 0x11e0238133030e 0x20fa081c1c10551 0x4ce47488871b12))) (q (q (w 0x215a0c3c7c10c29 0x216a41fc88505da 0x17b41bb48e99c62 0x223c197882a941f) (w 0x239c42388a310c2 0x238441f8ed495cb 0x8d446e4d8991ce 0x3ade0da814c9c63)) (q (w 0x320e2d48c8318f1 0x2ba651d865715d1 0xcc76ac0b50551 0x3c1646f86ca9def) (w 0x2a62786c1730415 0x297c41d4a9989d6 0x38344624f1390aa 0x383646b88dd1dba))))))) (q (q (q (q (q (q (w 0x3c7e44389d710b1 0x1aea791c42d0d21 0x6147254f2b94c6 0x119c3e64f318066) (w 0x3cfe25088149e67 0x3d3e44189d710a9 0x1b3c78f8a3b11d1 0x3d6e6ad82a09eaf)) (q (w 0x180a023c357008d 0x3dec36543578b86 0x35d66ba886c8b87 0x3c7a7aecd2d1eb9) (w 0xd0a78fc6cb0cce 0x3d5c46e4f61844e 0x3dee32b88d69ecb 0x3e1e429850f109d))) (q (q (w 0x1642755ceab110d 0x31ec71e4f918966 0x26343524f9389c2 0x21347c1887a9f33) (w 0x3e6e43288331132 0x21e21bdc5f306f5 0x5cc0a94f9d8562 0x3e7e4c48eee82a7)) (q (w 0x2b927d0cd5b1f09 0x139463d4ae59ef2 0x2d3e5a78bc69f47 0x11f401980b509ed) (w 0x37ae0128dea9f4b 0x125c24e80690995 0x24a631a89289f4f 0xcea7d4c51d092d)))) (q (q (q (w 0x25d4366433b8a3e 0x3eb62338a7e9f57 0x3ebe2c983bb0b21 0x3ec615f8aeb1d6d) (w 0x15127d7c33b1f5d 0x38f419d80e30802 0x253463d82a309ee 0xf640134fb3816e)) (q (w 0x11f427884ef015e 0x3ede71e849c9f6b 0x2252790cf211299 0x3ee645088910a1e) (w 0x184a7ddce3d1419 0x237c3664fbd8f82 0x23a432e883e9f7f 0xa9a7e0c6cf0d96))) (q (q (w 0xa9a7e1c4f30c3a 0x14747c0495b92b6 0xfc42244fc588ee 0x306a1d1c3a3074a) (w 0x1e341d1444982ca 0x2b427843a38dd6 0x3ede0358fb69837 0x3eda7e3c93f0d41)) (q (w 0x9343e84fb788ee 0x1eec517424d8706 0x1f4620c84230faa 0x16da481c4771205) (w 0x12e44814fc98b3a 0x39f61588e7c9207 0x3f2e28c85171215 0xd7a3e2c7c51015))))) (q (q (q (q (w 0x33227e6c02f0ada 0x6ac30d4fcf80c6 0x11dc29383228357 0x3ec069812e9fa3) (w 0x3f5628b836a9fa7 0x401d8a371b26 0x1e7464588a911b6 0x31a407c877108d6)) (q (w 0x28bc74f81611a0e 0x1f944bd87bd12ea 0x1a9c54987e70fda 0x364e45486671da2) (w 0x364a4fcc12d13f1 0x3a9c7614d938732 0x17446c98a930a8e 0x364e41d86670c02))) (q (q (w 0x186c4bf834b07a1 0x2dd43c28d610346 0x341c21182df18d2 0x1ef44ba8a2f1d3e) (w 0x1f9c3f687e50f82 0x364c5008f550d4e 0x3b442e884cd1076 0x1aea0d1c8d30cce)) (q (w 0x1b941e8c5191962 0x33ea211c567121a 0x8f417e461b9b4a 0x9240158c8b0ebe) (w 0x119c07a803f094e 0x3742124cbbb1326 0x12c47d442fd83b2 0x3b42c1475f88ee)))) (q (q (q (w 0x1b943c6890d088e 0x68c46a497f803e 0x28dc7ea848a8347 0x322c1c2879d0076) (w 0x594634877108d6 0x3e40b085b90b6e 0x1ef43f3897b0d92 0xfe435b446b8fda)) (q (w 0x108c28b8f250ee3 0x108e4c4897b1152 0x104210ac2151b21 0x4ac585802707ba) (w 0x8544418faf1abe 0x151c21181c70676 0x11743f886f50fce 0x11ac3668673133e))) (q (q (w 0x3b0c2e883991152 0x4ec6d1888288d7 0x13c40f8121097e 0x6400e836b0916) (w 0x108c3b986e70e6a 0x151c1cc870d0e06 0x6622e857d1152 0x220c00ec26110a9)) (q (w 0x19cc36682ef05f2 0x159c6848018809f 0x13c2cf859d0d2e 0x7541fc8cea8033) (w 0x1aec2438489121a 0x298c2ab8559191a 0x1a5c0278019118a 0x1f9c4bd898908d6)))))) (q (q (q (q (q (w 0x25d446d88a90ba2 0x662e886a50fca 0x13e76185211b75 0x1804469883b0032) (w 0x36cc35d40198346 0x1bd43f389890572 0x147c208446b8fe2 0x1cd631f83dd0917)) (q (w 0x2ef43b9c92d0015 0xae435d4a2f8372 0x24343728c698a2a 0x1eca2abc5570ab2) (w 0x11c39a47b38b56 0x33542c94ceb8c7e 0x33ee0ff862499ab 0xb7c6afcd5b1c85))) (q (q (w 0x21b43f289750d9e 0x129a5d6cbad0d4e 0x19cc23382490b66 0x274c36589c30d9e) (w 0x33ac5d6891f12ea 0x25fa124c5d108ba 0x15fc0ea867307ea 0x323435d86cb1386)) (q (w 0x2b1c4c489750f62 0x1f9c3f287ef134a 0x9244628a630d4a 0x19e42e888a911b6) (w 0x640d186010732 0x16ce64486c48493 0x25fe7218e671d51 0x2eb61ee84590821)))) (q (q (q (w 0xf7422c852b0821 0x139c1534d918c7a 0x368e20b85b69b27 0x280416f897f16e9) (w 0x1a943f289750d9e 0x92431e80471b22 0x640d186010ba2 0x174005401991a6)) (q (w 0x6e46c986248493 0x28bc737497f9c7a 0x1aec76d4a019b5e 0x3a9c27c897f0556) (w 0x151c50086010a8e 0x3b9a4bfc1a30032 0x36347e78cc90ff6 0x14942084a01941a))) (q (q (w 0x18fc1ee845906e6 0x11c3af86008823 0x3edc0358ee2945f 0x1b3a6c8ce3d08ee) (w 0x21b46af82df12fe 0x236c208888317ce 0x1f9c4c4881f118a 0x1fc437a87e512ea)) (q (w 0x11c30089030d4a 0x17440d18019145e 0x21b45a0801c92ff 0x3b0c36782df1abe) (w 0x1a943f2897512fe 0x28bc30084110ba2 0x39ba4bfc1a30032 0x149c2d94a2f9c7a))))) (q (q (q (q (w 0x68c00c841112fe 0x3644585497f8c02 0x68c00c897f0c82 0xc1401940198c02) (w 0x1e0a4bfc3030347 0x1b943c6890d088e 0xbbc30d4783803e 0x2d9e2d68b668c37)) (q (w 0x23625f3cc890d81 0x6e45e440198032 0x36344a6895a9793 0x2f24013833b015e) (w 0x8a45e4495b9ab6 0x67c4ad4bc9858a 0x1cd622d8734833f 0x9a0cfc047033e))) (q (q (w 0xf74313495b999e 0x38040194ccf92b6 0x67c7614d939f66 0xf740e5419f8a8e) (w 0x67e0cf80188397 0x1ae427c82ab1f85 0x262446d862b0d6e 0x2c2c05786a50fce)) (q (w 0x67e2a385d1033e 0x21ea6d7c045048d 0x22126d9c8650e82 0x1e9a700c86f0e82) (w 0x82a721c5ab07ca 0x6cc13181970642 0x13c47b380b30066 0x3bba059c22908fe)))) (q (q (q (w 0x3d8a0cbc4f904de 0x65c6c6826f0166 0x174435287e71312 0x151c00c88db1d86) (w 0x9d426440b3833e 0x67e23f8c1a832f 0xc92190c5ab1cfd 0x3dd470c419b8336)) (q (w 0x65c2c84c1b8b5a 0x4962fb8c1b024a 0x9c092819f0015 0x49602387350676) (w 0x2a40568c1b0015 0x65e27783dd004e 0x151c00c81251d85 0x3eea092c0b30642))) (q (q (w 0x49423b8e3d032e 0x2ce2a380b30642 0x16342c981290991 0x35f446241258676) (w 0x236c45481250d4a 0x3546118cc8824b 0x11dc71e8fbb09de 0x1a243208b0b024a)) (q (w 0x17dc2e880b30c56 0x17447a585470032 0x2f22059c0190bee 0x2cc46c41258c82) (w 0x65e22d8cea8167 0x1a943f289d31e65 0x67e46988971152 0x125a39ac275104d)))))))))) (q (q (q (q (q (q (w 0x8a47874bc988ee 0x1ac58580271402 0x147423b84971992 0x35f6131885499d7) (w 0xdfc34b85bb12a2 0x25d44e989c30f9a 0x1a943f687e50f7a 0x225c46983831592)) (q (w 0x39be0238fa69c33 0x642fb85d11c31 0x2252059c8d90166 0x149c35e4e198aa6) (w 0x13c0594e7f8c7a 0x174473f819e809f 0x13c05980190bee 0x17447a5404f91b2))) (q (q (w 0x236402780190bee 0x13e002806c8033 0x2ce72a83030685 0x33220cfcb0b16dd) (w 0x26c455080d71d36 0x149c5058dbb0d7a 0x2a863a982549417 0x28e62778a3909e5)) (q (w 0xa8a73fc2070545 0x4345db4ea992fe 0x3b8e0ff8690976f 0xa4414a82e50149) (w 0x5140a18cce814b 0x12e46b34ee782b6 0x111c20d8da29acf 0x14542c186e50f16)))) (q (q (q (w 0x1e2e3f4811d0a26 0x2f863488be10c49 0x163200cc01911b9 0x108a6d1c51f08ae) (w 0x368436586cd05de 0x1f943eb8975133a 0x119c35287e70fda 0x236c441865d1152)) (q (w 0x6446c85d111ae 0x20543a088288847 0x108c4694da19026 0x1ac1da8c6e8847) (w 0x11dc7e28c51092e 0x17ec21184b10a3a 0x16b40a643b58032 0x17ee28986b68847))) (q (q (w 0x234c32e8ec31525 0x17441da8f0f91ae 0x5321dac01911b2 0x9bc1da4f258382) (w 0xed646e80190bfa 0x352a707ce0f1a95 0x2c444ad4f558a42 0x2fdc7b44b11815e)) (q (w 0x24dc35f4f6380be 0x6e46bf4f678a56 0x3ebe49c86c09f53 0x35f27eac91b0a5a) (w 0x1a9c3f28975142a 0xb4c5184fd79106 0x17447aa88d51fae 0x17447874f5591a6))))) (q (q (q (q (w 0x17f41da88d91eaa 0x3da466440198032 0x32242068403076b 0x11dc36086bd0592) (w 0x3a40904f0f8a4e 0x6e47d487728243 0x6600c88dc8ee7 0x647aac56b0da9)) (q (w 0x116455786c29faf 0x3f661928deb0a8a 0x12c27b806f1939 0xf74005805b016e) (w 0x151434f85ad0b56 0x3b9c1928deb16b6 0x1a943f289d31bd6 0x32762e88fd70bee))) (q (q (w 0x91c7edc05b0015 0x2d6c16e85ad02b6 0xc9216ecdeb0642 0x91a5adc5ad02b6) (w 0x38c5ad86231ba2 0xb766f582dd01c2 0x3746440874110d5 0x212c4318bf11061)) (q (w 0x3f5c64e82dc97e3 0x3b9c7ec42dd8bee 0x32762fb8deb0032 0x151470ac3dd1c29) (w 0x3f766f580191fb3 0x137c749ce930505 0x3f745ad8f750c42 0x642fb82dd193a)))) (q (q (q (w 0x1b6216ecfd71bd6 0xca64eccf31c6a 0x32747eec3191d76 0xf7431281bf193b) (w 0x22827efc19b0a8a 0x3bbc46d4db39b66 0x1f9c4c48fdf1fc3 0x174416e86010d4a)) (q (w 0x22a47eb84f90032 0x1b6c270891685bb 0x37ac7ec4fdf860e 0x38441878c1a9fb3) (w 0x188c31084df0db6 0x3f7c7ec826f16b6 0x6470782dd1bd6 0x2ef43b942dd9fae))) (q (q (w 0x2eb401387739ab6 0x2d6e16e80470c02 0x9c1ee8f270dad 0x2eb40928b5a975b) (w 0x2fda5adc2dd0032 0xc6479381c11e42 0x2bc6af895b19ba 0x645ad80230042)) (q (w 0x298c7774b5b85ba 0x3c9e4c48f3717ef 0x26241328bf71e79 0x3f5c70786a50fce) (w 0x15d42784f378ba2 0x2c23f8daf0066 0x3be40ed81d907ca 0x36be7ba86230c42)))))) (q (q (q (w 0x9d477ccb5b1e6d 0x3f662ba8c209e6f 0x3c9a7efc6d70031 0x3f6416f80330636) (w 0x1a7c2d589191fbe 0x1a943f38b5b05ba 0x2ef42e88e0f1fae 0x2ef46d74f278032)) (q (w 0x233c0b583669b5f 0x3dc213885f1052 0x273c7998a630b76 0x1847dc83831f5a) (w 0x1f9c4c4897b1fc2 0x1f944e987ed0f7a 0x34bc40c416b8d4a 0xaac0b588a710fa))) (q (q (w 0xcc0f6831b1802 0x5ae0e382df1fb2 0x7ac1558f2b11b5 0x1b642ba80330366) (w 0x17dc0ac822902d6 0x1a7c2d58f271232 0xb745de8daf0b32 0x1a943f3898916b6)) (w 0x647078fd71e6e 0x16b8ba2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2804229396314603143186),(12,1144050660432199899),(14,1581110),(15,224855228514332),(21,222656339492894),(33,127242468005662085500534803),(35,129758010237125),(36,128658296758419),(39,954852741670437013),(48,9298194964216057405525),(67,12215083159),(72,36573843294895178585915412),(82,52177918696915032112346196160568066066),(88,873801142920011931),(89,7527140879617729355936),(95,1270046982970499095),(98,72542633564371649588830312),(118,210015244001311),(121,7018411948854286449054533474811925),(128,1008928924963709084),(129,1058450378587398298),(143,58488323967010291819139297937610440727),(144,10625756950164750401559),(146,1085496715363328169),(153,792354169325761263676537929760),(157,8302034751047790502041),(159,1342132618984276011),(169,8338716546370672861347),(176,13208364209916566904867),(181,337600155766174545055012667771694236409977),(184,3390116213350489841147795270465873049312108552),(187,37389000053846589168923956400073441426),(195,15385080012813586153514),(203,8892389117548641870029),(205,128107937079453),(206,41377110003993686029677756597732253848),(207,8892389100502855819420),(209,927847638929727662),(213,7342970122034726864140270297251879),(214,11806479219254303899693),(222,71032730758513574441935006),(229,8707921669113622519971),(231,13577312605488242360365),(249,10920972448372451778568),(250,115461271264297046370148446),(264,111225861386504544165683241),(266,11806479192865823367209),(270,1720444884026613839),(271,12214296627),(280,8855495625549710475432),(281,112162736734356),(282,70730646814520908402647144),(292,959373384130699413),(294,886468435344661454829306503223),(299,11437553315291882373142),(301,115460902284347135278964798),(310,7822284278442500808763),(349,2804193363119000879132),(360,13691789501),(362,139103993340097),(363,1139531116543746234),(366,41210956514425603644410727146330947705),(382,11476992165),(383,34156250045203587925491742),(384,869298094726373530),(388,837753097467387927),(400,129758144454851),(401,1139532766281162962),(402,14832402589),(406,4686036011202611159105),(407,31132865449903300232421401),(412,9408830389920309264546),(413,123709890977964),(415,76473745650161622781173912),(418,12175729348854992699467),(419,188022797148227),(422,12027736557651680100423),(427,614090803631948688221258956975),(430,126459072594119),(431,70730351792736862132076698),(438,574472490285780533497394913416),(440,7637816842660053696670),(445,9187564044324886380741),(447,188022797180995),(452,7748727318113949533063374766145602),(465,54500619714577705045194296600331272200),(467,99135754491495030840434713),(470,103370979834307643737620538),(472,74962256293718162717081766),(474,66499000712091072300875962),(488,1711554783766814749),(496,7637866384454172639403),(505,186922681638989),(520,8892389109851255054537),(524,13577312604388730855503),(529,1058439382061842595),(538,8302021235850794844358),(540,1585320400450560032),(544,104575662488404121520398365),(546,14315105791298295660616),(548,89464348038155289904881672),(550,71334925383002021839847620),(565,1697925783357997085),(566,8634085102639039438944),(570,1878054926790713394),(576,119860996235427),(581,71334925378498971968291012),(592,1540282755311919129),(593,1396161518982586406),(648,12986944728738130567197),(653,29017651170518961221894172),(669,139103993241788),(670,1135030266232520916),(672,14094150241908870094913),(680,1400671166662107161),(683,7707630123940124206880991633326124),(727,8707921672963121455323),(729,139104060408012),(735,13208440772759499882534),(736,1062978718233108643),(737,115461049885357062149365854),(740,1058473471284658342),(765,1711436585126076493),(774,1139531116745236628),(781,7707630123939681408462028938928172),(805,138554573168874),(806,145690525548574),(826,33854018603831621241389086),(827,38085258972482823352860702),(829,792358097817810361451045986366),(842,8892393607402762928297),(846,237501088940082),(865,72846488431838485972091048),(872,14093884489946221781047),(879,213859441066002),(880,207266331328604),(881,216058464321554),(882,216059135492124),(883,218257487577106),(884,220457182003228),(885,224855362748446),(886,229256563884124),(887,36573843403009611618852889),(888,3481897),(889,3514697),(890,3547457),(891,29319919527916864939679769),(892,213310087823369),(894,27203708975719462916685852),(895,29017023774026831604449304),(896,217708402933788),(897,220457316237342),(898,4132561623149539852316),(899,227055728476210),(900,213860246470686),(901,2878034374362090684444),(902,217708537167902),(903,231453774987314),(904,3514711),(905,16980517077),(906,138554371817629),(908,3252501),(910,188188649182078800251909742610),(911,3186967),(912,23576045938027306682605586),(914,3449113),(915,3514649),(916,14056698240332883968026),(917,3186971),(918,3219739),(922,136350784225304),(923,3219749),(924,3252517),(925,30830043577578349324943378),(926,3252519),(928,1711436584052072507),(929,2695465),(930,3186987),(932,20871848040),(934,3449143),(937,3547447),(938,3416379),(939,1039908020416364322709259640882),(940,3383643),(941,1540282755110592543),(942,1008928922883293336),(943,1013430326977437892),(944,465555464738501517930714467144456842117161),(949,70730351788226115544768659),(950,3416411),(951,23576857711881583510011934),(952,1711436584052170821),(953,8707921669113555411117),(955,179775386009630),(959,3481929),(960,113945095781774238230585369),(961,479136183784248833237107495046275626401817),(962,3219787),(965,267919558546187751344318343359054584785818465316732953),(968,544986138151632916),(969,3449173),(970,240188780403683513269068685337),(972,3449175),(973,983018086744087237818147217442),(974,229254751731762),(976,34155954726159423440871465),(977,11806353092076122800153),(978,1261042532360593416),(979,129207784521901),(980,2892119),(984,3514721),(985,8670956118423893475523),(986,2892097),(987,13245271212161739063376),(989,3449191),(990,3481959),(991,1616822506151526422),(992,3416427),(994,3137899),(995,16711606336),(997,96718234826097957422948393),(998,1540287703718445129),(999,17114341563),(1000,314470926117869365361472430159),(1003,3481969),(1004,9408897943914786971846),(1005,1751943139087884311),(1006,8670987650769654341845),(1007,4464621031426389106729),(1008,9298240006267967471818),(1009,8458651263486463305888565565997094),(1012,4464548966684787482649),(1013,1878139599186640988),(1017,9298240006267094999235),(1018,1062978719843754157),(1020,207266331328572),(1021,71335294313378246397517979),(1025,3137905),(1026,981884784526180375),(1055,8486367065098930667583),(1112,108203030301612311140818985),(1135,1080992568865448047),(1140,9372026958920352137279),(1148,1144050659827318879),(1150,8523323612441722732690),(1151,136355549855849),(1152,206716307120231),(1153,986405429872984217),(1154,1062978719843836077),(1155,544992736093814834),(1156,37783101309053563436679236),(1157,213310356422684),(1158,215509513912350),(1159,2877989338365145890834),(1160,31132717844420014532444178),(1161,68312389428000567644946627),(1162,1860126296564482158),(1163,106115624296602),(1164,9408897944465281007823),(1165,139104127639708),(1166,33852911673072115048103966),(1167,27649843304),(1168,1724931989905834016),(1169,3383607),(1170,3088695),(1171,4464575970687882510377),(1172,309517956997875109001481650194),(1173,8707921675710759395486),(1174,1062978719374139562),(1175,13208377722364784074790),(1176,71032583247640519694049452),(1177,9335119983616034562203),(1178,1058470169930973340),(1179,139101912670395),(1180,1139541013624758459),(1181,139103053766828),(1182,120410684539026),(1183,14698569890),(1184,3468402263757861470228),(1185,15772475602),(1186,9408843900718117511326),(1187,140202699612334),(1188,11437445230550093021225),(1189,1396149973036711961),(1190,999920078253678739),(1191,2941239),(1192,3800380596242677555223),(1193,140201558532283),(1194,16980222155),(1195,990912328102305951),(1196,130305752391836),(1197,986400481130938538),(1198,8670956114574864375954),(1199,927844339186753694),(1200,129206173786275),(1201,104576695492558151838416922),(1202,1878054926186668087),(1203,3383655),(1204,16980476097),(1205,188023401308239),(1206,3137879),(1207,108211478896886721142210639),(1208,1711436584387829820),(1209,3088753),(1210,3383679),(1211,3137913),(1212,207266465562686),(1213,3416405),(1214,3137657),(1215,113262651236539),(1216,3407993),(1217,1013431976647631002),(1218,1720444883154198590),(1219,34156102471260893316792361),(1220,3416445),(1221,3121529),(1222,207266331197500),(1223,139104395894977),(1224,8117540287063797637315),(1225,66527030845490),(1226,1085497267669557424),(1227,139100973129882),(1228,227057674731582),(1229,1720444884227965007),(1230,227057674633295),(1231,210015244378174),(1232,9371950397727291392174),(1233,13909353974073183928361),(1234,3449209),(1235,1139547609620979898),(1236,2629943),(1237,136905372664009),(1238,572023680713678910),(1239,1878069771338784859),(1240,139104396091548),(1241,210015244394575),(1242,14094897809208430420000),(1243,136905372786904),(1244,113262516822174),(1245,25569468520),(1246,210015244525630),(1247,1148521271623344282),(1248,1044962122311065769),(1249,1720444883556876367),(1250,16980345025),(1251,986392784549527699),(1252,1558298803558899738),(1253,12987016787982039982112),(1254,995412628859224228),(1255,13208364209916567371849),(1256,23576414949485369715179550),(1257,3383639),(1258,4685981958111276712009),(1259,1720444882952658999),(1260,1720444883153985591),(1261,3137917),(1262,207264250765382),(1263,129208187412678),(1264,127558851780647),(1265,1720444884026400823),(1266,136904701649097),(1267,1720444883153936439),(1268,127008760193063),(1269,1585320401323122720),(1270,572023680512360510),(1271,28253823080),(1272,25703686248),(1273,27918278760),(1274,1085494518957547686),(1275,8560329705973458780318),(1276,8892344075503443386521),(1277,140202632290487),(1278,7084387493899240202298),(1279,10330505466592283009044),(1280,4787230565383758891190535365099706),(1281,131954818482281),(1282,918838790138994836),(1283,1067481769648562348),(1284,127558852403363),(1285,139104395944149),(1286,999920078253891738),(1287,9187528014428355731650),(1288,32342123319906909152313362),(1289,11806353092075787255839),(1290,14093884488297558319159),(1291,1396146124410372121),(1292,1540276157235519513),(1293,12618617908535617011734),(1294,2547993),(1295,959382179283705925),(1296,11437274092114985500697),(1297,213860581916690),(1298,13208440772759567261734),(1299,111225344855152483302449200),(1300,111225344864161882050404425),(1301,1396149973305188374),(1302,210015244632161),(1303,8670969634171584471212),(1304,139103322202300),(1305,1044962120432017571),(1306,1040455772025577635),(1307,186923151433748),(1308,67103500542403732950991004),(1309,1720444884228071518),(1310,105564391481393),(1311,186923151433796),(1312,111225344864161882050142249),(1313,1540282755110592537),(1314,206716306792489),(1315,3088727),(1316,12986944728738600329241),(1317,89464680084053315413131272),(1318,732894659248735909845492113416),(1319,441404446032314418),(1320,128658297348243),(1321,2810167),(1322,129758144553162),(1323,1040455772025479331),(1324,3137847),(1325,4685896368825018236966),(1326,12987016787982040137801),(1327,108202919607636519910039593),(1328,115461049858335464385142890),(1329,123159530414173),(1330,117110606168211),(1331,2089023),(1332,4464621025928227291209),(1333,13208364211565901963337),(1334,1612350796187099209),(1335,3121505),(1336,563016481123401820),(1337,209465488818270),(1338,4686036005156035477596),(1339,210564866080828),(1340,1616860993286922332),(1341,1540282755714572313),(1342,1711436585461702748),(1343,1540287702913064982),(1344,93695551400730004187177010),(1345,1720444884026400827),(1346,1697907642758479940),(1347,4464580490782197825604),(1348,188029843783765),(1349,1540287703718518857),(1350,1044962122310951075),(1351,572023680109625406),(1352,207266465562718),(1353,572023680512360542),(1354,72544183289042124225577054),(1355,5152326321277028174817347142221918),(1356,71032767728592055201939643),(1357,869298093987987519),(1358,71032767724088456044175514),(1359,111225344855152482161532969),(1360,1950092727203184662),(1361,8043757814362546061384),(1362,128656686538949),(1363,128657827389637),(1364,1148531167630712990),(1365,140201558532279),(1366,1085495067505189033),(1367,17114292399),(1368,1396151622572630054),(1369,1067476271016558792),(1370,8633941019887496151101),(1371,1540282755110805583),(1372,12988048112295902568480),(1373,38387859321729511347200025),(1374,139103322218668),(1375,139103053717676),(1376,72846488539929276753395888),(1377,210015244238879),(1378,210015244181535),(1379,1891580569482674205),(1380,544992186069491734),(1381,131957302050973),(1382,1040435979809480854),(1383,14094177263506634293307),(1384,14094177263506634424379),(1385,11585127268431583174682),(1386,1058470169998221482),(1387,3121521),(1388,1878133001713328188),(1389,1085495068646252720),(1390,1855500640340590600),(1391,119860995194963),(1392,1058450378654703779),(1393,1720444883825385566),(1394,5152301555826043564605080792662142),(1395,1711436585126076507),(1396,38387564223372725263777840),(1397,855787295844130979),(1398,139104060186811),(1399,1540282753298620441),(1400,1724947384343814236),(1401,132506722082992),(1402,1008926177526521949),(1403,15385719596536963793082),(1404,188022797328454),(1405,188025011920966),(1406,113263322398919),(1407,1720444883153960991),(1408,1720444883153903647),(1409,1396176911071592495),(1410,1067481766225600674),(1411,1062978719843999949),(1412,1058450378654703789),(1413,132507057873052),(1414,1058458075168858268),(1415,122608164495519),(1416,4807512974382910717781675020222621),(1417,69827109437537),(1418,3448953),(1419,3121273),(1420,68727597793340),(1421,1062978720179642575),(1422,1085495068512084144),(1423,139104396075196),(1424,202868419051582),(1425,8707921672961711890605),(1426,1053937981793312933),(1427,15533203472174746624022),(1428,129208120066218),(1429,119855156830301),(1430,123159933067357),(1431,131957099831405),(1432,136347026006057),(1433,127558852591811),(1434,122607761547410),(1435,37056611910404247012571990770710708360),(1436,122605748281490),(1437,15772328131),(1438,15772303523),(1439,139653010940079),(1440,1720444882952609847),(1441,14094177265709348806750),(1442,127008828047506),(1443,15504007314),(1444,1004404981955256466),(1445,109411956125732189210689610),(1446,8855301946572114747451),(1447,9371810782839703068731),(1448,8634085152667758051421),(1449,126458804101314),(1450,122607761555607),(1451,1085494518957547718),(1452,8670987650768714547362),(1453,41210956514425603644410726046349353081),(1454,8892389113697800577180),(1455,127006881996963),(1456,89464975092337560468619289),(1457,1540282754305286169),(1458,8892393612350565425328),(1459,129205368479907),(1460,11806479192865622122544),(1461,8560293671679284551816),(1462,9150593986731625611357),(1463,1062978718233125037),(1464,1396149973305188390),(1465,139653010899039),(1466,105565599555647),(1467,188022797328406),(1468,32039412254177979615526942),(1469,57491017589530227767376192838092308498),(1470,15033163867),(1471,15034171487),(1472,3763473600595984924690),(1473,15168397459),(1474,22971951954095916701679640),(1475,572011034853228594),(1476,38387010757986372278476850),(1477,116560715472954),(1478,139103993241793),(1479,136904701575369),(1480,27505866598602031528951835),(1481,13909417057456738754619),(1482,103372012833922886163644441),(1483,1396185707433091094),(1484,240184851173444856839588266012),(1485,3137857),(1486,1697910392141611088),(1487,108203546810446375008264233),(1488,96718234970215894344867865),(1489,11806425149670295044137),(1490,12987070831177568460873),(1491,12986944728738533318729),(1492,1878059874593038386),(1493,109962438058089),(1494,631420755329861830290445795484),(1495,14094897809208430526543),(1496,31133492661720353645772818),(1497,89464347903039054343880729),(1498,139103993036956),(1499,1004408832393609375),(1500,756688303973269527),(1501,188022797279254),(1502,129758144077987),(1503,136904701452441),(1504,131957099847791),(1505,188023938105423),(1506,886454532476370451359131312164),(1507,9371810782839703584831),(1508,990912329042010308),(1509,102266125508775),(1510,1540300898059329558),(1511,155585995964444),(1512,188022796804115),(1513,8892393620597372362925),(1514,188022796754963),(1515,1715924790651093024),(1516,10330505466592283009046),(1517,1270064574820999191),(1518,23576414872910430543773720),(1519,96718677692073663508471833),(1520,596758434229889189845826666666),(1521,63478344985927296229721284363619360796),(1522,986394981894971547),(1523,16980345036),(1524,7748692595648568696181492071866393),(1525,114859537981652103437107245),(1526,1396146124410445846),(1527,129758144512043),(1528,475425196851569619912928788542),(1529,986394981894955163),(1530,127556637245542),(1531,14020534418896909189245),(1532,1585320401457225760),(1533,990912328639266975),(1534,1022439721631121555),(1535,579413671530262612657850040474),(1536,8707723493685574607012),(1537,111225344864161332294426697),(1538,11437553315291882471449),(1539,12987016787982039982109),(1540,105561639608375),(1541,117112149917858),(1542,594281344819634415148780257416),(1543,1720444882952659003),(1544,188022797279302),(1545,126452360945775),(1546,34155032438498081972142108),(1547,1144037464950333535),(1548,3121463),(1549,1062978719373877406),(1550,1531274456948449348),(1551,6653199870123044589747131191427126),(1552,67103500542399335240056991),(1553,13624737989),(1554,8117540287063797620936),(1555,11437445230550361497641),(1556,11806353092076257017881),(1557,37783101313559912447180873),(1558,1711436585461309485),(1559,126951526295940548000292908),(1560,1711436584387567645),(1561,1711436585461620813),(1562,14316384837784073674811),(1563,15237506058024618016838),(1564,108211478923908868997890121),(1565,33852911673072115048087580),(1566,29017208394613598349262876),(1567,1878059875398467634),(1568,1720444884228071486),(1569,139103322153148),(1570,102770796199776928974577734),(1571,1720444884227702831),(1572,1720444884227678255),(1573,954873079078223943),(1574,13624737991),(1575,32342418481323986898894866),(1576,1013430327178862740),(1577,117579473290164895916376086),(1578,8302034753247350628505),(1579,11806425149670295044143),(1580,14056842373115293614154),(1581,1085497266528592045),(1582,2810137),(1583,1544752266052026376),(1584,12765570287955625025562),(1585,139104395690140),(1586,14630772831),(1587,25234964584),(1588,1711436584387616797),(1589,28714792440736857998065692),(1590,1148521271623344298),(1591,68010194893607204887429272),(1592,11806479192864883712025),(1593,8744810636617775857818),(1594,36574175493949131764342832),(1595,4464621033075992494160),(1596,68311909709049317496742046),(1597,104466155413658),(1598,995398884292640925),(1599,1143997876691984407),(1600,8892344074404938457248),(1601,8523323606392395554974),(1602,1139547609620979909),(1603,139102986543301),(1604,16980213949),(1605,3800349060048760324114),(1606,1711436585126076501),(1607,70125667485961969869537416),(1608,4612172461069388365874),(1609,9187519004479919243430),(1610,1400664568787034137),(1611,314474553079800153585719148592),(1612,89464348038150891925479460),(1613,89464680084053315413131300),(1614,140202430914734),(1615,17114603727),(1616,8228103644170304176287),(1617,1004406083547381919),(1618,11437553318590417281059),(1619,1062978720179380399),(1620,14094708658021262049327),(1621,12987016787981905911881),(1622,127007687458962),(1623,1720444884227989583),(1624,186922681475101),(1625,12545227168736860422173),(1626,1441249191900200989),(1627,1720444884227842110),(1628,1531274456948449300),(1629,12987656299128992292896),(1630,17113538623),(1631,106115624296618),(1632,140202833535135),(1633,10920940899535425970214),(1634,1711436585125978189),(1635,856711333598510710317392740415),(1636,990912328840544404),(1637,544992735221301270),(1638,66525956980758),(1639,71335294344911689656664234),(1640,14094708658021262049311),(1641,1751970081485447198),(1642,114856254898136420065738877),(1643,1540300897052647497),(1644,544971293200973856),(1645,75263454537268668105195666),(1646,1148547110146531482),(1647,108202919607636519910367311),(1648,1058450378587496602),(1649,911158025127196119508502192169),(1650,1531292598890307604),(1651,1711436583985127484),(1652,139100771614868),(1653,4888642614308674687506549979955369),(1654,17114341559),(1655,104465886789671),(1656,1445724207110955067),(1657,140202431078590),(1658,1531292599292960836),(1659,188022998654998),(1660,210015244476478),(1661,1062978718233141423),(1662,17114292407),(1663,1085497268139466959),(1664,188025011920918),(1665,1085497268139327537),(1666,1085497268138287153),(1667,1720444883825385534),(1668,210015244574799),(1669,1711436583984963613),(1670,188022998655046),(1671,1540287703919845449),(1672,1085494518957400233),(1673,1720444884228071515),(1674,10403119255),(1675,136904768757961),(1676,136905372737737),(1677,1261038134381191188),(1678,188021991923734),(1679,1585336894333091920),(1680,1720444884026400799),(1681,129208120033446),(1682,1121499672852316308),(1683,8154442768665032343698),(1684,123710025195694),(1685,102266259726501),(1686,851282594758877330),(1687,4464548950739855573017),(1688,981897982089142466),(1689,64382716206256697879199880),(1690,210015244632155),(1691,130305551278274),(1692,995399983804268701),(1693,93700237206988899345645609),(1694,981901827359596693),(1695,4132561623149070090268),(1696,8892393620597372362921),(1697,17114341551),(1698,140202632290463),(1699,1044962122311000233),(1700,8892344075504718618825),(1701,16980467932),(1702,139104395952315),(1703,139104395993275),(1704,130306960498860),(1705,70125372288515545213763736),(1706,2039945),(1707,117279824591127131208507436),(1708,1720444884227596335),(1709,13691756731),(1710,17114259631),(1711,1058466322647072955),(1712,139100973129898),(1713,1085497268139204777),(1714,6863008519275973943350),(1715,990909030104375449),(1716,57430913249739798144680103),(1717,3615931167705068355609),(1718,130307363242181),(1719,124808261599429),(1720,1878069771674411100),(1721,990912328102273171),(1722,105565599031351),(1723,14020088508102268952661),(1724,197370860912737),(1725,74961665934850261261656211),(1726,1384502),(1727,986391685037899923),(1728,11806208975238779363353),(1729,5030631862444790263005949436338296),(1730,1441211808504856621),(1731,9150666051479267770566),(1732,42207857223901415250789567551713247334),(1733,206716307120201),(1734,1058467972988494019),(1735,11437553318590417354777),(1736,8597169143778523840669),(1737,41875185104438074080731194292605976723),(1738,1711436585125814331),(1739,563016481458626605),(1740,1720444884227645487),(1741,15168397507),(1742,5152207464826607339253062608076954),(1743,7708172374927550637932603056545874),(1744,114857250887196314448920600),(1745,8302034752697594912969),(1746,1711436583582310429),(1747,9298276029016732139588),(1748,1540282755110658079),(1749,14094852773211955413023),(1750,16980517084),(1752,1540300898462031945),(1753,114857250923228412284469320),(1754,38386973756400838686203929),(1755,1544804497686536247),(1756,14020088499304699273275),(1757,139104396075228),(1758,14093884482799194873911),(1759,94569275646117),(1760,1585326998728319008),(1761,1441211808504717344),(1762,8117540287063394943124),(1763,1396151622572630038),(1764,117110606168217),(1765,1062978719843836067),(1766,8117526774615043678355),(1767,139104060407995),(1768,114856217869528184902123612),(1769,1720444883556900943),(1770,96718677764131257345040425),(1771,124259445407907),(1772,68727597793372),(1773,563016481123344469),(1774,1720444884228071521),(1775,12987079853770187432016),(1776,139102986444987),(1777,8707921661966058504338),(1778,131956429430987),(1779,96718677692073663307112473),(1780,95119232762004),(1781,1135030266232471725),(1782,1053963822665654466),(1783,8670956116225205797063),(1784,4686035996358868475963),(1785,4686036004055584088123),(1786,4746660793811798592015280780124346),(1787,1044962122311065775),(1788,4686036005156035239995),(1789,864788446912536744),(1790,72846488539924877028974760),(1791,123159329726664),(1792,114856439230457069416792156),(1793,140201558548671),(1794,1711436585126027349),(1795,1121523315976249510),(1796,119860459299015),(1797,108202661326181395658629161),(1798,628946084140262234968327782503),(1799,16980467931),(1800,860289794953273506),(1801,8707921659766834151596),(1802,5172611207365405824777846072377500),(1803,5608355187295238455361),(1804,1008916276217372744),(1805,123709890928812),(1806,68010194880097506322563220),(1807,9298280479284139647031),(1808,140202632241327),(1809,76473229060259465408258235),(1810,1139539913508995228),(1811,4612231016109069262903),(1812,17114579007),(1813,75264155603631956639121576),(1814,69827109281854),(1815,1022569604983119100742757302294),(1816,76775423657688928290668648),(1817,1067477920552427668),(1818,1148540515224502446),(1819,130304745775252),(1820,139101912539284),(1821,4464621031426389327922),(1822,121510733455532),(1823,1044962121036144806),(1824,1085494517682479270),(1825,129207314702509),(1826,4021732516828828614684),(1827,126455112474729),(1828,945824577541351404649922805790),(1829,1040455773703495846),(1830,74961259993876903864107172),(1831,1139532216055341243),(1832,72544220096955831746379939),(1833,264946674347497482404600463388),(1834,112163139592379),(1835,139099832082580),(1836,17114603713),(1837,140202833617055),(1838,96718234970215894479085593),(1839,37782510941170765742432281),(1840,139103053717693),(1841,16980476117),(1842,136905372639433),(1843,1139539911093215405),(1844,120410684801186),(1845,8670987639222433046695),(1846,1058461924466311335),(1847,5030621959832351089438170851983560),(1848,17114341535),(1849,1067457577909444781),(1850,140202632241335),(1851,36574175444388093037453337),(1852,114912388505794),(1853,8560329705973458854046),(1854,309519166034519324153791078441),(1855,846779546028302490),(1856,132506721845329),(1857,8892375593003649450152),(1858,1085497266528575663),(1859,9371954865034578108441),(1860,113262516986039),(1861,1148531167496429742),(1862,855784546259771542),(1863,206723622436985),(1864,14351828114618972332050),(1865,77078171585405549685309592),(1866,8855446054064213532768),(1867,13209012799739688190056),(1868,792358093870198121377361829950),(1869,8634067138824910708890),(1870,16980517037),(1871,108202808927172077652664361),(1872,8892389113699948257450),(1873,1058470172078743754),(1874,4021755034826965467164),(1875,8892344075504651509961),(1876,927847638728401050),(1877,108207716346633461786214464),(1878,8265006104876052815936),(1879,15168397525),(1880,15503868067),(1881,986394983572717723),(1882,1878124204143911020),(1883,8338770589565932830883),(1884,1053968770869780564),(1885,17114554575),(1886,131955623329875),(1887,210023767326782),(1888,8117553791814291906722),(1889,15033426015),(1890,138553499222109),(1891,17047486559),(1892,127008291594403),(1893,128658296529007),(1894,105565600006207),(1895,7084387463658375430199),(1896,15705358435),(1897,1080990367828803655),(1898,986392784549527711),(1899,1144046261780742239),(1900,8117553799512148492474),(1901,1144052858850607199),(1902,13208922725546103660648),(1903,105565331120191),(1904,13208364211565901963302),(1905,1085497266528444587),(1906,1062978719843868847),(1907,71335294313368899072360613),(1908,1148531167496462510),(1909,114857324674139622126485563),(1910,115461787800176900076199998),(1911,1711473424000327772),(1912,113263121064133),(1913,8302025745497400500383),(1914,11879686292),(1915,8080601750274177351850),(1916,2765620476036501873090663774385719184335249529),(1917,138554573144173),(1918,76775977032989542081077342),(1919,72846082657525255842046111),(1920,855784546259722390),(1921,7748506298356499398804),(1922,14094393464882962882654),(1923,1711499815500619836),(1924,70730351792736862400528581),(1925,102265185853589),(1926,7010555477762724143267),(1927,16980336853),(1928,103371643980144688172253238),(1929,108205576227017358930927714),(1930,112163139387540),(1931,7261696920056801952941164018335840),(1932,117111008805013),(1933,8117540287063797547170),(1934,114856808165338543607906396),(1935,115461049714214774791528542),(1936,8117553783566612283539),(1937,1085497267535339696),(1938,8670987630974753603747),(1940,13208332681418627276841),(1941,1711491017931202620),(1942,128656149364835),(1943,584378731162845122018858606750),(1944,571996610686721521227194974366),(1945,1540287703718469705),(1946,106664239079570),(1948,1891617409095147612),(1949,129206710714514),(1950,623996741687014832859635843196),(1951,103370241811373925016797239),(1952,124259109716130),(1953,1085497266528592047),(1954,103371643763927925593358391),(1955,8633941019887630368831),(1956,1040435979809579158),(1957,8634112164370051965032),(1958,8191340772507579359426),(1959,1720480622986649694),(1960,11585393017643304673306),(1961,114856808354493030586097756),(1962,17114603739),(1963,945862965659067162234245341278),(1964,1085480772847411358),(1965,112162938249386),(1966,837759701248860306),(1967,122608030015637),(1968,8892199942722308923552),(1969,581898317464827296279182942357),(1970,115461787800179096952422494),(1971,1139540462929666235),(1972,8117553796212875280533),(1973,8707921660866546860178),(1974,1008908579635978298),(1975,115461787728098412767207534),(1976,1720477320760508481),(1977,8264979084377934274623),(1978,1062978719844098255),(1979,8302025745497803276447),(1980,139652204838995),(1981,131949919068267),(1982,9298167936026860560442),(1983,111225787599531549674766384),(1984,1013430876733325465),(1985,11437445232199628939305),(1986,9187433415193459392658),(1987,8265096208206829166646),(1988,8486367065097252626491),(1989,1058463024514875541),(1990,58035154713018495121809467),(1991,1400688209763508283),(1992,9187491980684071444640),(1993,8228243272802927886523),(1994,113811936993429),(1995,70730278001253668527489173),(1996,563016480854868028),(1997,767592344971126034494074978376),(1998,9371783728252764823613),(1999,1878106610213036124),(2000,75263454609335058303254674),(2001,8154447284909244899501),(2002,67103463590368790980288686),(2003,74961665948361060815274180),(2004,8670956106328527184019),(2005,227057674862654),(2007,1139541013625012411),(2008,68311430107225745406591139),(2009,76170517976494144914677907),(2010,8191345281054673428652),(2011,986405429537243293),(2013,999919528095088794),(2014,15385080012813586153546),(2015,14094393464882962882622),(2016,945862965659049147835735859294),(2017,586854611204517890820402536602),(2018,123709756711065),(2019,15168397474),(2020,13208364209916567142467),(2021,1747465381138309164),(2022,70730462473201304254800026),(2023,990912328840544403),(2024,139103120875733),(2025,105563922063512),(2026,1139541013625004219),(2027,1117020816129401051),(2028,77077138554220025931382943),(2029,106663500783765),(2030,1148538314322043054),(2031,1117020816129351870),(2032,1711506409752313948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x640b58e15004d 0x2eec454416b96b6 0x1f942a3806f13a6 0x35c35284f10096) (w 0x174403282470016 0xa0a0f5c02102b6 0x3f7c7ec80330636 0x2f820f5c01903d6)) (q (w 0x15d430f8033044a 0x2c05684f109ea 0x16b448c81eb0bee 0xb747eb80190d3e) (w 0x1f9a0f5c16b0642 0x3cf435382259f3e 0x847088fde86cf 0x306c2ba8e929b5f))) (q (q (w 0x2d6c0b58ef91b5e 0x640f586231eea 0x12b462588aa83d7 0x12c2a3806f1776) (w 0x2fcc005893f09e2 0x28da5f9c00b00be 0x12146d34c4b9d8a 0x26244bd8c4b1fc2)) (q (w 0x2062242c6a50fce 0x229c43e886717be 0x1b6416f84851166 0x9d45f98c1b0aea) (w 0x1f943f889d30dea 0xc840f585f70d4a 0x383c2e88b5b02d6 0x5ae16e8fd70032)))) (q (q (q (w 0x39c40f5caa90dad 0x121623e87b285bb 0x5ac16ecebb05b9 0x33747ee416b8032) (w 0x2c2c3d9c0af1abe 0x3aec7454aa98c7e 0xd9c5adcd5d0dae 0x21f25f9ce0f09f2)) (q (w 0x12a45dd8b8b1b2a 0x1bc03f85471e7a 0x11fc056804b09e2 0x1f944c489d30016) (w 0x1b5a03fc0650fce 0xf943148b8b9c22 0x1fe03f8c4b8b56 0xefc23f8919072d))) (q (q (w 0x131c62583790016 0x1fe352807f0026 0xb7c6ca8bf11109 0xd9c79e86d71efa) (w 0x1a943f3898904ca 0xefc5a986d486cf 0xde41b38013098e 0x2aa45f9807f0012)) (q (w 0x2c2c344862b0c02 0x3f5c0b5863f0c82 0x1fe2e880191c1e 0x3d8a0cdc19b1615) (w 0x2a1b3c05f127a 0x2b41cbc6290b56 0x9d409a80e509d6 0x1b5c36a8e110aea))))) (q (q (q (q (w 0x26e40de436786ce 0x1f6436b86d50aea 0x240aa85ad0726 0x236c35c82ab06ce) (w 0x1fc2fb87b30336 0x190458586890c56 0x1a943f389890c7e 0x647078fd702d6)) (q (w 0x1fe00c82dd0ba2 0x378a0b5c5751e5d 0x3da42ba819b87ca 0x127448c8fcf1402) (w 0x5aa0dec41108ee 0x1dcc0de86d51d76 0x1fc30080470822 0x3644013416b8032))) (q (q (w 0x1fc300841102d6 0x18c59d800a82d7 0x5645de8247037b 0x217c515887685bb) (w 0x98c03782df131a 0x139c031804b0db6 0x24b4312800b09be 0x13e416e82ab03b6)) (q (w 0x1f9449184771c1e 0x33ac7d38125177a 0xb7623b8027024a 0xf742928bad0769) (w 0x11dc00c82dd004a 0x3eda16ec5f7008e 0x1a9416e83678042 0x1fc2e8804702d6)))) (q (q (q (w 0x18a40048b8a82d7 0x2c446b68c2306ea 0x18fc29483671b22 0x11dc0b58b0b0c82) (w 0x1b5a03fc01900fe 0xb762b9816b92a6 0x1a7c05b8a9d1afd 0xc86190800a8727)) (q (w 0xca3b9cf0b1991 0x2d9c00547b39aba 0x164a49ec3170fb3 0x2fdc46d498d8256) (w 0x28ae08e8d1a9403 0x221c464882310b2 0x220c7c18854953b 0x26245004aa99076))) (q (q (w 0x18d43c54a018fce 0x231446a881f1b2a 0x1e2e469888310da 0x3e9a500ca010d49) (w 0x3bbc27c84ef1846 0x174435287e71312 0x38a45ef4b1188ee 0x220c43688c5103e)) (q (w 0x1bd477784f91ace 0x11dc3f387f11312 0x642e88b110d4a 0x2e2e6ca886c9623) (w 0x11c5d6c62b1106 0x262477784f91f4e 0x11dc2e886a50fce 0x13e46b3878a97e3)))))) (q (q (q (q (q (w 0x26243de87b11dde 0x17443f387ed0fde 0x11dc03f8ed10cf2 0x2fc41cc8b110a8e) (w 0x280446d85d10d4a 0x1e2e00c8f550ba2 0x28066d68e9d1275 0x28ac40f478b8f16)) (q (w 0x28ae44188c510aa 0x92e2dd824b0e0d 0x1e2a588c9110b75 0x1b5400c478b85ba) (w 0x1e2e00c878b17e3 0x322a5f9c07f11a9 0x12a411c823b00f2 0x312e2dd84a3187e))) (q (q (w 0x33ae564837f12a1 0x254448885551591 0x8dc3ce847108e6 0x3646676885488e3) (w 0xe0c33485bb08e2 0x8dc3f1447194d6 0x1fb43de87e702ce 0x36443f1c7e51246)) (q (w 0x11c444b85f71076 0x1a943f687bd0fce 0x33ac42a44718ba2 0x16ec36d8ced0a8e) (w 0x1ef453583830cd2 0x1a943f289d30fda 0x3a7c0b38c4a8cd3 0x29ac67e885494d7)))) (q (q (q (w 0x17dc41d86db0a8e 0x21b41838669112e 0x1ef449189d308e2 0x1a943f387ed0fca) (w 0x234c7aa85d1118a 0x1e2c03f8ed117e6 0x18ac5f7407f8032 0x26243aa8d950522)) (q (w 0x3e0c42e44718562 0x1fe03f88d88cd3 0x13da3b9c7731419 0x3ec785478b8802) (w 0x22ac0308e0094d7 0x2fbe23f8fb280c3 0x382a5f9c3190016 0x253e1c18f83129e))) (q (q (w 0x238a625c30d0db5 0x103c51c46698cd2 0x8dc3834ceb8046 0x21dc459885f08ce) (w 0x33b66ca88888e0f 0x216a6c8c3dd1d45 0x220a6d3cebd12ca 0x378e4368daf8562)) (q (w 0x1e9a700c3e30fc1 0x166c5a54e1587c6 0x38a60f482469697 0xdc2749c31b0db9) (w 0x2b2c3624371805e 0x3b1623388a89d47 0x3be6464811d1045 0x1ca2793c94b1045))))) (q (q (q (q (w 0x8dc1588d9505c2 0x138c6c887e08e53 0x19142e04f2f8d3e 0x217a271c93b09c6) (w 0x2284422888d129e 0x199c45a45c190ee 0x3b2c46e4f37915a 0x3e4453584989ec7)) (q (w 0x11dc28e89830966 0x220c7618df094d7 0x1e7a7beca631eeb 0x2a8650c80751542) (w 0x2a847c8c279103d 0x99c42a82f302ce 0x225c1c185f51076 0x21b445484670be6))) (q (q (w 0xbcc6da4aa197e2 0x99c13f8855103e 0x225c43688c50706 0x2fc42f98aa114d6) (w 0x36d47618efc9b6b 0x2fc436a8aa114d6 0x234c36a88dd11b6 0x298c5788ddc94d7)) (q (w 0x2a8646b88d5118a 0x369c444874b1f05 0x2152578c84110b6 0xac43d08db584ce) (w 0x2fc441d82731106 0x9dc53588d710da 0x11823d0c8db17e2 0x125a230c42907fa)))) (q (q (q (w 0x29ae23b851d0966 0x3cea6eec26717e1 0x3e344364efd94ca 0x3e7e532800a9f1b) (w 0x194a7d6c65d11b9 0x3eb446b4fb3881e 0x3ede7c688d69f5b 0x296a3d0c7a111a5)) (q (w 0x3b0c42a823702ce 0x296e441883b11ba 0x368c6444fb990da 0x9cc7dc84bd1462) (w 0x1e8450085ff1bba 0x3ddc6754da397e2 0x1af464484030812 0x234a675c5211462))) (q (q (w 0x383c7064da39b46 0x368c2fc88d31402 0x1e845f885d119d6 0x32240f386be8bf3) (w 0x17e23d0c52b1276 0x177441d45f98daa 0x236c7ba88dc97e3 0x3540364da390da)) (q (w 0x9cc6d1406d808a 0x363a06ac8db14c6 0x368e11b879d0e96 0x8dc4258bdf1021) (w 0x35636a80d497bf 0x99c13b8fb711a5 0xbc0ce86929bbb 0x16542c680dd025e))))))) (q (q (q (q (q (q (w 0x32544a540dd88ba 0x130444b881f0706 0x37444b419d897a 0x1d4438884ab0706) (w 0x67440f80751296 0xb8411b827908ce 0x22a42fc888310aa 0x99c43688d301aa)) (q (w 0x8dc51040d584e6 0x35606a8ddc81bb 0x2f6c09f816d04ad 0x8dc569870f0522) (w 0x9cc06a413f8e9a 0x26a406e40d591b6 0x39407f8134833b 0x95e2398a22826b))) (q (q (w 0x26a644e85d71065 0x26a42ee85d51081 0x26a650080d48bbb 0x3622510c4c30d61) (w 0x1b5413b82731f72 0x33ac13382791352 0x100c32749a981aa 0x3b5c3ca885a9447)) (q (w 0x232c75e8889104a 0x206406e884e95a7 0x3d1442b4bdb90fa 0x215406e881e992b) (w 0x209476b8b949b13 0x2f344404b959d7a 0x201a6eec0dd00ea 0x1d346c44da79b4e)))) (q (q (q (w 0x20546ee884a9b13 0x20243cc874d1b12 0x1d345ed865d15a2 0x362632e8ad11012) (w 0x35606a8e0f1351 0x3b824d4c55315c5 0x16e20b6c66b02da 0x16020b4c66102d2)) (q (w 0x38362aa866b822a 0x242c48681690dbd 0x7a46a84ed78dca 0xd4e1a98d309aa3) (w 0xe421f0c03107c1 0x149c5e44d318866 0x2d3e1428b4e9793 0x28d25aec5ad16b9))) (q (q (w 0x11ec6e64a358b52 0x2516086894488f7 0x15020cfc021033d 0x166c74f4541850a) (w 0x30860868c209b9b 0x281274fc4951f2d 0x167c0b44a05804a 0x38be0b38e2e82d3)) (q (w 0x394271cc0251c71 0x177c63a4e518382 0x2462f2809098eb 0x3dba19fc4b3067d) (w 0x3bcc0bb4ee18d8e 0x364e05b8d9282ef 0x1f8a7a2c6c71ead 0x37d424b47e38bb6))))) (q (q (q (q (w 0x1d863e687609beb 0x18a477284031c11 0x26e42e78033040e 0x16942b786d7021a) (w 0x36b27abc6d50ad6 0x258a7b7ce9d157a 0x175c458496388d2 0x3bb63638eec9163)) (q (w 0x355a126c5d90499 0x11dc6fa4d57985a 0x1e6e2cf879a9beb 0x3c0209fc2f3027d) (w 0x28827bac0331556 0x15d40f54a218be6 0x290c43041eb8ae6 0x18f42d74f779056))) (q (q (w 0x16be2cc8ed11b76 0x2ace3498ab30d19 0x3df646d8f7d11b9 0x214a7cbc45d0d15) (w 0x1c3c37a823717be 0x1ada5efc7fd1002 0x2f7a756cd951d5a 0x1a325efcead08ce)) (q (w 0x80c5ef8fb78c56 0x1ecc36b82df063e 0x3e0a5efc5730aea 0x217c41484670aa2) (w 0x17cc5ef888d108a 0x1ecc13b85471442 0x154606a85730aea 0x20ec42a894f112d)))) (q (q (q (w 0x1ecc2a882771106 0x280406a85750ae6 0x15445008f7c8aa3 0x253e08e8bd68aa3) (w 0x288613b8f8d15e1 0x25bc3b08a130c99 0x1bc43de87110ece 0x3e0c3a787510e9a)) (q (w 0x236a326c5d70436 0x1c5c02947619442 0x14442c086df023a 0x28dc1a3823f047a) (w 0x1e6438787b119ea 0x1d043fe87ff0f26 0x1d8238bc50f08ce 0x3723b0c55104ce))) (q (q (w 0x1932510ca4314a6 0x2884407803303da 0x19362338af110aa 0x2bc640f8a2110a9) (w 0x212c4438237130d 0x9e432688891062 0x23142338e0f04ee 0x151c2b9857504ce)) (q (w 0x19362a880d50ec2 0x1d8647a8da71f81 0x20c61408d8911b9 0x154432685470ec2) (w 0x296a2a8c0d51152 0x99c2a888a90c9a 0x15cc2ba87b28aa3 0x234c2a8886c8c9b)))))) (q (q (q (q (q (w 0x3e0c238874a8aa3 0x215441d88831aea 0x1a642cc8ed111b6 0x15d42d787b304ee) (w 0x37c22d7c0d50ae6 0x237444188c50a1e 0x16bc50088a911b6 0x322a2d7c0d50a8e)) (q (w 0x2eec2538e0d006e 0x1e4c3cc87b1146e 0x143c35d87fd0ffe 0x1d862cf86970562) (w 0x23143b081ed0065 0x1d8645488db1106 0x15fc01b83f30005 0x33d451b8f331776))) (q (q (w 0x1ffc3c987990f62 0xac428786bb0ffa 0x1d824c3c59f0b3a 0x3542ba85730a8e) (w 0x1d847078ed08ec3 0x99c4188a5a8ec3 0x15442d7876111ae 0x236413988d310da)) (q (w 0x37450e8d1a8aa3 0x8dc5c445af823a 0x151c13388dd10aa 0x22a423380d50ad6) (w 0x1d1409f8db48ec3 0x1d545f5890b0e56 0x146440488071312 0x37cc1738c0f0a2e)))) (q (q (q (w 0x236c46e82b11be2 0x119c3b086991106 0x15ac4548547099a 0x87c387413f81aa) (w 0x119c5a786d31012 0x3b4446e88df04ce 0x4fc50085211a96 0x3542b585471152)) (q (w 0x1b6206ac86d11a6 0x4fe71a8aaf1dd2 0x366a10fcaaf1939 0xb7c5b346d38b56) (w 0x24dc63147618d9e 0x20c66a6852b0a5a 0x189250ecdeb1f65 0x13dc6f58fb3053e))) (q (q (w 0xf8c4b0893f0672 0x18a219cc57319e6 0x6fc49e85ab07ca 0x296e1f28fa4927b) (w 0x40c016857517e6 0x2dc66e4b89816a 0x2f5e019893d927a 0xce619c89531712)) (q (w 0x1a025efcf670d79 0x29445c14beb8426 0x29b42ea87b694a3 0x16023dbc6550886) (w 0x144c60a41198232 0xc6436c4bf38a2a 0xe147e44c638aea 0x23ec76d86d0993b))))) (q (q (q (q (w 0x110c60a86848da3 0x362663d81c499bb 0x24f46798b890065 0xa9627382a49713) (w 0x1bda574c21b15d1 0x2a679c4670a1e 0x1b4c7344da78da6 0xf746ad4db58d42)) (q (w 0x256c20189609be3 0x7040aa81571dce 0x37ce35185511b6a 0x99c0c4820915a9) (w 0x7046f9814d04ee 0x62635185511b6a 0xf740258b5509ed 0x37ce05b8d5b0486))) (q (q (w 0xa8c59f8b0f064d 0x99c13c8df30726 0x16ac2d6800b016e 0x1a8c2a881890d3e) (w 0x62470783388313 0x217a0c4c6a30aa2 0x3a8219cc88d0da2 0x1f402546d1837e)) (q (w 0x1aec19c405b80b6 0x1e3c3c989750ffa 0x29dc4ec407d946e 0x21f445a884f1166) (w 0x119c4a04339914e 0x111c68f88c48f27 0x325433987090f12 0x25ec4e987ab1eee)))) (q (q (q (w 0x1e4c51b84250f1e 0x13da03ec46700fa 0x2dc34f83931be2 0x1e3c4e98c948727) (w 0x119c3c98a370706 0x35cc27c833900fa 0x356c54c804d07d6 0x2c3c0868bfd0556)) (q (w 0x2dc34f80e700b6 0x1b0a02dc3930a8e 0x31ec151842d1aa2 0x2dc19380331e42) (w 0x369c33c805b0726 0x28046da827704ce 0x2cfc0c486a30aa2 0x15446da8da70726))) (q (q (w 0x704750405b8d46 0x87c02d407d8b5a 0x1a8c2a8818900fa 0x20ec2eb823480b7) (w 0x62646988d711ba 0x1e840ee8d7f1f09 0x1afc3608acb1276 0x8ec37343398592)) (q (w 0x1e267da800a8d87 0x4ce4438ef90265 0x2354458850f14f1 0x231442a883b11b6) (w 0x1a8c2a8833911a6 0x235c133827700b6 0x33cc40f405b9152 0x237442a88db1d86)))))))) (q (q (q (q (q (q (q (w 0x231413c83399106 0x87c02d8a0104ce 0x16e45486a30aa2 0x1e4e46e8fad1459) (w 0xbf202dc27300b5 0xa9459147a1964a 0x25067ea8bde854b 0x20b253bca771f81)) (q (w 0x2164425885b15d2 0x28ec4018ce294f3 0x235c46a88971076 0x220c401ca03118a) (w 0x13dc6f684f095d3 0x20f42f18898964b 0x3b3a2eec5dd11c2 0x118a44cc251172e))) (q (q (w 0xf0e1e283c3080a 0x2ff678f883f0d9d 0xa9a679cdf10c49 0x1844724d1f9cfe) (w 0x296652c8b4280c3 0x194a6d3cf371155 0x4ba6dac0230042 0x164c2c68ef30982)) (q (w 0xb3449b840912aa 0x14845188bdf1bc2 0x163c1fe8fcc9463 0xb40178a5a97bf) (w 0x37b6081800a94b7 0x37ce52d80b517de 0x257471ace51054d 0x25344ab84f11842)))) (q (q (q (w 0x35fa610ca5b016a 0x6e4734c00b1ab6 0x3cbc28f833b167a 0x28c452d8df31842) (w 0x2f7c7794c2180b6 0x237c4f14bdf816a 0x1fdc3dd89751d56 0x336c15349e38ffa)) (q (w 0x3f341ec80230016 0xaac27c894d1de6 0x23744f18f070d6e 0x215446d8c21165e) (w 0x16c5188267016a 0x30867448dec93c7 0x1f822eec5dd1db9 0x16ac1f28d8d0a3e))) (q (q (w 0xe4c3504cdb8016 0x347a66dcb3d19b6 0xc9c3148e5109da 0x11fc00581c116ce) (w 0x336e66d869f08fa 0x99c66d82770311 0x9cc4f1805b1462 0x1b4c2748c2093c7)) (q (w 0x278c2b486a11706 0x175454b4c2180b6 0x2a5e47388a311ea 0x308454c85ad1d81) (w 0x278c2b486d31d12 0x1eec2ee4a9980b6 0x2a5c782880904c6 0x17764f185471532))))) (q (q (q (q (w 0x20243cc8a431f21 0x237423388551f82 0x278c2a385dd1152 0x2a5e7448c7a8bbb) (w 0x2a5c53b82ab1a3d 0xcec01988db11ba 0x177427c84e10a42 0x278c2b685690a8e)) (q (w 0x3522eec27300b6 0x16c2ee80d584e6 0x6ec0d887888bbb 0x36c1514789929a) (w 0x4be2c98fd3025e 0x1ac24f1c2030d25 0x162c7e64a778bea 0xcec7da458b88b6))) (q (q (w 0x161e2c386b0952f 0x8bc0eb81e10541 0x1c540f38f849533 0x1a346ad8d5f0ca2) (w 0x353c5f78a9915e6 0x308602d85dd04ee 0x77419d8fc30ca1 0x116c6ad82a71bfa)) (q (w 0x308419380b51d06 0x177402d8d4f04ce 0x13042c6465184ee 0x1a7c311412f825e) (w 0x3bcc7e684f112ba 0x2a610c0b5129a 0x25647794cdb9b26 0xaa434882c70676)))) (q (q (q (w 0x2d454c82a318f6 0x3fc357859492b3 0x79c7d0459592b2 0x147c291833b12b3) (w 0x2fbc54c812f0d22 0x4be6a78595064e 0xbf40dc876b1f09 0x308415385230676)) (q (w 0x1a240198d5b016a 0x1944097845b08aa 0x177413b82671a52 0x1214005412f80b6) (w 0x2bc154459596ce 0x2dc2ca46519616 0x6fc0cb837b0552 0x1b3c4ed86b886f7))) (q (q (w 0x8d45f888d28b2b 0x1a2c0ff8651112e 0x3e12328cae50d26 0xa8405780b705fa) (w 0x9e432846898546 0x16c3448d5b08b6 0x17441bd8e308ca3 0xc41ca805b0ca2)) (q (w 0x35fc010895886f7 0x2bcc3468d5b12b6 0x65c2d58e688ca3 0x13ca0cbc6d100fa) (w 0x356c14d8d510806 0x65c2e88e308da3 0xdec10382030ca2 0x16c097827704ce)))))) (q (q (q (q (q (w 0xd042c9412f8bba 0x20ea0cbc22b0676 0x225c46988551e52 0x9cc09743418f76) (w 0x212a097c05b01aa 0x115c637437b9e7e 0x15b407f8bde8bbb 0x165660485948ca3)) (q (w 0xc9c19d856d1261 0x2902498cee5120a 0x166c30a495b8bae 0x35cc0e5832093b7) (w 0x3ed43ec432187ba 0x237442a85950a8e 0xf746b983210c56 0xb140c4851f11b6))) (q (q (w 0x1a2415582c91ab6 0xc86133827700b6 0xcec23f895d1de5 0x24144988ccf064e) (w 0x33cc68f45959dca 0x15a42b68033040e 0x16ac00580b70726 0xe5a1c9c5950b5a)) (q (w 0x35cc1938961040e 0xe5e28f83dd1de6 0x194c0108fa912b1 0x25041c983971ab6) (w 0x99c190818900b6 0x278c193418984ee 0x12f44d581888643 0x354139805b025e)))) (q (q (q (w 0x3d5402d40d580b6 0x10bc2e2405b81aa 0x23747618c1081ab 0x3e8c350412f9152) (w 0x14ac4a641899276 0xe4e2d28b470ed6 0x1a8423e8a8d0015 0xe5e02d85ef129a)) (q (w 0x14b448d81b90549 0xa9629589371276 0x16c1c98189072d 0x23547bd88dc8727) (w 0x23f40a38ed4872f 0x241600585958b9e 0x2534191847d0722 0x51c77b493180b6))) (q (q (w 0x2c4acc5c702fe 0x25762f686a108fa 0x24c602d894d1262 0xe4c29589370d11) (w 0x25345a343939262 0x1dac5a3493180b6 0x26ae2d289310a56 0x23f21c9c05b0726)) (q (w 0x36343ec49e38722 0x366c482805a8fb3 0x13ba482c39317de 0x24141c8835908fa) (w 0xe4c5f7805b12ba 0x16c6f9892a920b 0x237455088da92bb 0x241450e895d15cb))))) (q (q (q (q (w 0xe4c5f78b470726 0x25343ec439380b6 0x220c76188028fb3 0x9dc344480391ba) (w 0x1f6457249058592 0xa9450e47d9920a 0x62457242a59636 0xe4c02d87d9054a)) (q (w 0x22a419c88c48313 0x253463d893a854b 0x16a400580b717de 0x62602d81890b4e) (w 0x244a19ccb4700b5 0xe347154393871e 0x2fbc6cd800a8fb3 0x16c2f389591062))) (q (q (w 0x244e1138ab2920b 0x223442f8db7094d 0x4ba4accedb119e 0x256479587fd0f32) (w 0xdf4350846511ba 0xcf4349412f8556 0x2c0c08aeb025e 0x171c2e2838f0856)) (q (w 0x16c2f38b47120a 0x4be0c4883117de 0x7043628933054d 0x1b320c4ce2309c6) (w 0xa9a19ec6130f8a 0x2d47e381470592 0x4bc02d85c71372 0x14ac4aa84f28857)))) (q (q (q (w 0x2d40a382a7126e 0x17b41c888fd0b9e 0x2e0c7e380090856 0x10ae02d89ab00b6) (w 0x336a271c9b90b8d 0x28742a28ee501c2 0x13dc278840107ca 0x24b23e2c42b025e)) (q (w 0xa7c0058d8d143a 0x10ac09787c5016e 0x1f162158ae5127e 0x37c44ab8d510c4d) (w 0x138c05a81c1054e 0x2e8c423490580b6 0x1bd40998c41111e 0x2b4c3fb880112ea))) (q (q (w 0x3bec46d82ab0d72 0x5d40a384c3054e 0x24142e285c70722 0x138c18280b50d62) (w 0x2421582df00b6 0x4ce09787c51d12 0x278c261c0b51c69 0x2400281c10d42)) (q (w 0x16c09985ed0f8a 0x1daa099c42b15ca 0x24c405b842b8f16 0x4cc34f85a50672) (w 0x6d4153413380b6 0x14ac49d89370673 0x1e2e2178a348ed7 0x17bc2f683971005))))))) (q (q (q (q (q (q (w 0xc9c0c085c70f8b 0x6240998031005e 0x4bc7e3805b0d42 0x3784272876a8313) (w 0x6267e386a10312 0x25823b5ceb100b5 0x624572880387c6 0x1e3a0c4c1331f8e)) (q (w 0x22a42448bc11f56 0x13446e88a908ce 0xb7c2e6825d0096 0x2bb419387c504bb) (w 0x4bc49b8d7f160a 0x13e42d28031005e 0x13dc217894d0802 0x16a42d3800b016e))) (q (q (w 0x4cc0c4869f00b6 0x7140718d7e8f1f 0x1e3c6f587c58a8a 0x2dc4a684f70802) (w 0x169c2d485a50016 0x4cc01881890d3e 0x3f1c03e813380b6 0x6262f385c480fb)) (q (w 0x3e14011832506bd 0xd7e00282a70286 0x1b4422c822f0d1d 0x9dc1af8d5b058a) (w 0xc1405a81890722 0x2824004812f09c6 0x16c09985e71f8e 0x9cc193407d80fa)))) (q (q (q (w 0x1f401785c70302 0x179c0978fc71412 0x253203ec05b0266 0x1f12097c0b70856) (w 0x13dc6f5803107aa 0x2d1c05b894d025e 0x1f434f85a90b4a 0x1f602d81331062)) (q (w 0xa9c36881cb1ab5 0x2d9c0e084e3016a 0x130a099c05b1f8e 0x16c7e38eb10382) (w 0x4cc2f6839111fa 0x16c7e380050012 0x5dc55283c68267 0x355428f84571906))) (q (q (w 0x146ad82c70482 0x4cc2e28391097a 0x16c03e8fc70012 0x6260a085c682ef) (w 0x2d415381470b8d 0x16c0bb81891906 0x5042e741779f8e 0x5dc2f683910313)) (q (w 0x72e7e3800900b6 0x356c357851f0ca1 0x140e58c830b2a 0x17b41c8813300fa) (w 0x3f1c004805b02ee 0x2d452b82a68267 0xe4409981891906 0x2402d81770bda))))) (q (q (q (q (w 0x12f41c841339f8e 0x190431141778d62 0x2a5c0bb41898372 0x5de2f389df0312) (w 0x3fc2c9851f1ab5 0x172c0a382a70552 0x1ac425e858b0722 0x245048033016a)) (q (w 0x4cc2f381771f8e 0x13ba099c07d00b6 0xf8c70a893f0676 0x1dac7e341779006) (w 0x163c04b80128397 0x12f41c68451191e 0xddc2268d5a812f 0x2bac272864b012e))) (q (q (w 0x6040a383270552 0x28c42e380d502ea 0x4cc0bb8031005e 0x3f1c004805b00fa) (w 0x60475b40978396 0x3e8c153832703ca 0x79619d84e5036a 0xc9a1afc3d50899)) (q (w 0x356c344837784ce 0x283c32581e506be 0xbc51880970bde 0x1f409981770062) (w 0x72c7e3800900b6 0x65c7e9409784e6 0x164c2c684f30982 0x1a4c34581e30676)))) (q (q (q (w 0x25c2f3845501aa 0x25e03e805b0266 0xc4005837717dd 0x25c2d485a7005e) (w 0x1f603e8a3100b6 0x1a7c03e812f168d 0x9cc02d80970b4a 0x13a40c08d9c80fb)) (q (w 0x1a84018802f127e 0x25e03e805b1c96 0x4be3fb89751ec9 0xaa2099c2010b8d) (w 0x4bc35c41779b12 0xe445af412f91b6 0xaa427185ed032f 0x324a0e5c0330376))) (q (q (w 0x72c08682a9028e 0x1a8423e84e91f8e 0x25e04b807d00b6 0xa9a0e5c4330b89) (w 0x2d448b41e585fa 0x2bcc2c480b286bf 0xca1bbc2270d26 0xb40bb442b9412)) (q (w 0x25e1398096889b 0x17340058205138d 0x26e42e644578066 0x345c1c8845788ae) (w 0x16a42d3807d0ad2 0xc9a261c05b012e 0x3c840bb84f904ba 0x115c018800b016e)))))) (q (q (q (q (q (w 0x16942d485a70d3e 0x2ba212ec05b012e 0x15e222bc8dd072e 0x1f4261825d0866) (w 0x24dc4aa8d7284bb 0x3bec09744c38a42 0x16942a382ab0986 0x347c03e805b012e)) (q (w 0x25c5a380b70066 0x99c03e856900b6 0x130e1938176825f 0x169403e854708ad) (w 0x16c2f680970bde 0x4be139825d025e 0x97602d8b47012d 0xcc4e381ff0d25))) (q (q (w 0x161c2b4832104ba 0x16c03e812f0bce 0x9741bb8d2884bb 0x16c09785e700fa) (w 0x2dc59f84c284bb 0x16942d4807d168e 0xc8612e805b012e 0x2cfc26281851c81)) (q (w 0x9f4358827f0af2 0x16a403e825d0642 0x16c09785e7012e 0x9fe0c185cc84bb) (w 0x15a468b8d290722 0x179c04b85a700fa 0xc8612e805b025e 0x8bc5ff8d510d1d)))) (q (q (q (w 0x17340bb8deb02f6 0x10cc21680b71e42 0x1f42bc8b3f0016 0x25c2d285a90b4e) (w 0x4bc418805b0bce 0x974135832104ba 0x2d4086844c825f 0x25c2d485a5025e)) (q (w 0x171203ec05b00fa 0x1b5403e4097871e 0x2c1c58b32825f 0x15cc557803284bb) (w 0xca097c07d025e 0x4ba0cbc009032e 0x216a097c07d18c6 0x21f2135c87316e2))) (q (q (w 0xd642e2432186f6 0xdee1c885c486ef 0x59c03a87bf1c15 0x192c02344578706) (w 0x13962a38a948987 0x11dc30684c30935 0x300471e44c38d62 0x130c6fa8243048a)) (q (w 0x192c27284b70d62 0x9e418b831b134e 0x3c22122c6d50dae 0x11dc28e8a6b0ad6) (w 0x13966b680468987 0x1ff22c3c5c111c9 0x1abc24b43418682 0xd04777458b88ee))))) (q (q (q (q (w 0x13942c584f91da2 0x282c2fa8ed10b0e 0x21542d7886c8683 0x1a822c3c8c5103e) (w 0x80c55984770682 0x39945578d5d0dae 0x91613984c3048a 0x1b5436b8575063d)) (q (w 0x130e13982450683 0x115e22b869b065d 0x4fe122813f0985 0x4fc745864d0db1) (w 0x18a209fcebb048a 0xd9c122cc231ada 0x81c1018be11616 0x1b5c75d82730682))) (q (q (w 0x4fc36a856b1cca 0xd0610f86d50c9a 0x124431281e71c51 0x2a261ce3d09be) (w 0x18922c5c4851f9e 0x162c122cc23048a 0x15d418f82070986 0x1b5423b8b3d04e6)) (q (w 0xd0409f85ff0d62 0x130e1398371072a 0xefc6a881e71399 0x1f74231862506ba) (w 0xefe71e852509be 0x125c24c87f31e31 0x15d418f8207077e 0x130c25b86b10bf2)))) (q (q (q (w 0x269c1a0827306e2 0x355423b813f167a 0x17e435843418dae 0xd061a084b30ad6) (w 0x25045c489450da9 0x9dc5ad813f0682 0x21cc0ce8de6827f 0xd06412885b1196)) (q (w 0x2fca1dfcc1901b9 0x160c2c28a270aaa 0x110c3d587d30872 0x130e18d8f488873) (w 0x162e2e685a71a61 0x22222cac5a70d41 0xe421a0c8f30682 0x161c44145af8b4e))) (q (q (w 0x170608e881e8b0f 0x8cc16281d9054d 0x172e0318b4683b3 0x162c27145ff8d42) (w 0x1b5c2ba831f0412 0x1abc2c5cebb0daa 0x87c5ad813f04e6 0x19360bc85cc8c1b)) (q (w 0x19463508eb11689 0x4fc344c4770bfd 0x183623b860d0936 0x1712368c5e70b15) (w 0x3aec6b98ef1168e 0x183461186af091e 0x11c2e2448f827e 0x14942938d6f0c96))))))))) (q (q (q (q (q (q (q (q (w 0x1e3e5a285c48ed7 0x1efe0238c850c95 0x3bc43b58d730f1d 0x4fc7588c230ae6) (w 0x1dae30687bf08ee 0x3d342d380971f49 0x11dc3df876b1c42 0x26dc3068c23027e)) (q (w 0x162a247c13f091e 0x123c5ad813f04e6 0x123c368860d0f7e 0x123e5ad813f04e6) (w 0x250a1bdc57306f5 0x123c09f858b88ee 0x12dc5c7813e891f 0x149c24e413f891e))) (q (q (w 0x11dc7d3448f88ee 0x25e2d380968c1b 0xe4e2d383930065 0xd441ac8f69091d) (w 0x4fc1ab84771a62 0x192c7374357843e 0xd5c09f856b08ee 0x192e6bd8cc886af)) (q (w 0x169c2728df50016 0x15ac10f813f06ae 0xcc2b98575032e 0x22821abc5730aea) (w 0x139647988cf14d2 0x1a943f389890d6e 0x23c461588f68da3 0x3bec368889f119a)))) (q (q (q (w 0x1dae27c85270da3 0x15ac2a385d106ae 0xd441da4357827e 0x11dc1bd85c506ee) (w 0x1b5a1bdc357043e 0xe442e683b59372 0x15cc2ba837b0b4e 0x16bc2e6437b86ae)) (q (w 0x251c2d7c1790b8e 0x13e429386d11406 0x15cc2a3835706f6 0x18321abc13f0ad6) (w 0x2e21bdc13f0ad6 0xdec0238e9b0e2a 0x282c2ba821f000e 0x192c6fa46d186ae))) (q (q (w 0x2c09f856b043e 0x15cc2ba81970da2 0x65c69b8046832f 0x10f45cc41978da2) (w 0x16042bf8e0d0236 0x36cc77788cf111a 0x1f9c3f789890f62 0x251c0f68d4318ce)) (q (w 0x65c27c8e3d038e 0x15ac2a3821f0ba2 0x65e1ab8a0b027e 0x11dc59983511f4d) (w 0x34dc202868e843f 0x1734100860d06ea 0x4fc2b5821f0722 0x15d42b981970066))))) (q (q (q (q (w 0x884559421f86ae 0xcc10f8e3d087b 0x15ac2ba8573032e 0x217a0cbc6d506ae) (w 0x177c44b421f81ba 0x18a410386d686af 0xed4691464b8b4a 0x251c32583e50722)) (q (w 0x1b540cb85730aea 0x23c43db88e2832f 0xed644f88eb119a 0x235c44b8a6d11a9) (w 0x1a943f687bd11a6 0x1f9a1dacefb076a 0x3a8c5a4464b95b2 0xed2024c0491a5a))) (q (q (w 0xdec74d804911fe 0x15ac2ba8197027e 0x4fc47f876b05ba 0x1262b58547032e) (w 0xdee4428e2711c9 0xcc0dd89530541 0xed661b891e8377 0x1f34304869b0529)) (q (w 0x1d544e98c371b2a 0x1a943f387e51312 0x21b41c185d90562 0x234c44b88d51106) (w 0x3e9c74d809b11b6 0x15ac2a3819708ee 0xb740248a0b027e 0x18264898032852b)))) (q (q (q (w 0x15ac2ba8573052a 0x1240cb813f00fe 0x251a14ac13f11b2 0x15cc14a8e3d087a) (w 0x65c09f807f0ad6 0x45460a40498092 0x10f632a88d2852b 0x210a368c5d9112d)) (q (w 0x217433480dd0e6a 0x12602486d48cd3 0x1cd62e985d91139 0x6823b5c4b518a9) (w 0x24f44a341a182b2 0x1ede60f885a8f1f 0x1e434b841b1621 0x1f341d08c370082))) (q (q (w 0x1dfc1c18ac906fe 0x1f944e987ed0f7a 0x1edc020c5d90d4a 0x176435287ed0efe) (w 0x19c48d8f6a8837 0x308c247405d80ba 0x246c06b80df09ea 0x11dc29386bd0d82)) (q (w 0x357442b40d78092 0x2384437803306f6 0x389c6ae884c8f7f 0x228443d88650066) (w 0x1ecc20d47c5913a 0x1efc3e2854706ca 0x1242b985750f1e 0x106e06b856b032e)))))) (q (q (q (q (q (w 0x15d42b98bd70091 0x11dc20d8fa68f67 0x3c7220dc56b027e 0x1f9c4c48dd114d2) (w 0x106c27c84e50d4a 0x1ecc3df87c50bb2 0x15cc2a3819701ae 0x17206bc56b0aea)) (q (w 0x12147b484cb07ba 0x149c23b848f1792 0x16ec4a8872080bb 0x1a5c23980e9023a) (w 0xdfc256865f0b06 0x274c61b87af0f9a 0xe0c3bd877f12ce 0x3e7a20dc4430baa))) (q (q (w 0x2dbc0ac85ad1aa2 0x3e9c71e84df0fba 0x17447b8d5d1b06 0x106c1d08365090a) (w 0x24f41c185d50886 0x238c44588f103da 0x35c44f8947119a 0xe542a3804908ee)) (q (w 0x4fc2b581970ae6 0x18940eb868e80bb 0x137c585845f01af 0xe562948e3d0a4a) (w 0x65c09f807f0c1a 0x1242b9856b00ba 0x117e59d80488837 0x33ea242c19711a5)))) (q (q (q (w 0x10dc025868f09d6 0xe0c56483a100de 0x306c00580630a8e 0x1fc3c78b8b0c56) (w 0xd9424288db08be 0x65c02e8a0b0836 0x262423b80490aea 0x4fc3f6877f0fce)) (q (w 0xc6c67785ba891f 0x1f34037884b0d2e 0x123c1c18ac90082 0x1ef4242841b06ca) (w 0x151c3f289d30fda 0x9d41328f9a8837 0x2c03184990996 0x21946ca862b1836))) (q (q (w 0x1fc1ca878f10f6 0x17450588db08be 0x15d409f81970ad6 0x262423b80490ae6) (w 0x1763f289230fce 0x121402e85d90835 0x121436886a50066 0x4fc46c85730aea)) (q (w 0x3a40468bdc80bb 0x110c32f83a50b06 0x30e41c18ac9180e 0x1dfc46788a111e6) (w 0x1f944e987ed0f7a 0x23635287ef0f62 0x1dfc02082610f6d 0xd9439a86a50fda))))) (q (q (q (q (w 0x6cc31586248083 0x38f426f86b7072b 0x11dc0208fa709f2 0x1a943f38989032e) (w 0x12449e82d7011a 0xcac24281ed0e6a 0x151c2b5813f00ba 0x15d42b98033112e)) (q (w 0x10403f86088083 0x15ac0cb85750ae6 0x160a020c05d027e 0x30d4256865f0fb6) (w 0x26244e98c370f5e 0x2363be877b0efe 0x38f426f83951855 0xe841b28fa709f2))) (q (q (w 0x23dc2a38477011a 0xe0c0f6805d171a 0x1244a3893d10ea 0x110c0cb88e30baa) (w 0x10444f856b119a 0x1fc4894049827e 0x1044a3804911e2 0x15ac2b98197027e)) (q (w 0x215a020c6d500ba 0x126470886f06f6 0xf740548b0b0ff5 0x1766c684ef09e2) (w 0x28aa046cd2b1bd1 0x1ab40cbc7ef0e4e 0x65e0cb86a885af 0x354a1bdc61911a9)))) (q (q (q (w 0x166435043958bfa 0xd8e1c583628743 0x15fa20dc57f119d 0x2d4a1f8c3f707e2) (w 0xd84005445f86b2 0x123e23b8650890b 0x11dc1b0c3610d41 0x1245a58a9c89cb)) (q (w 0x52c35040498682 0x88c0058f0d0297 0xe54186847709ca 0x1f04393804908be) (w 0x23fc35287e70fde 0x3da41e48de5091e 0x359c16e8cc9009a 0x3bec09f84770082))) (q (q (w 0x1f8c41d40499e1e 0x1aa443688d310aa 0x91c1d08eb102aa 0x3a7c74d800b1a5a) (w 0x1042ba804906de 0x1266ae82dd08ee 0x88e2d98c891c6d 0x215440f8237142d)) (q (w 0x1aa443687e51246 0x3c4a1a0c5cd02ba 0x314469826f0caa 0x1ef446d88d511ae) (w 0xd0447f86a50fda 0xee401382231aba 0x3a6c24c80ad0756 0x3f3c03183a106e6))))))) (q (q (q (q (q (q (w 0x4fc23b8d670092 0x15cc01982dd0082 0x1fac4c040498aea 0x126024852709f2) (w 0x97a0ddcd5b0375 0x88c32742dd8636 0x4fc02488d88683 0xe863f4888c8093)) (q (w 0x102024c0490da9 0x16321d5c0490ebe 0x13bc1d58aa508a2 0x12428e856b0962) (w 0x2f5c024c04108ee 0x1221d5c5750ae6 0xc6c74643b98b16 0x1f84329819a88a3))) (q (q (w 0x54a0cdc0230042 0x251c00581b30b5a 0x124020813f072a 0x379422f802702a7) (w 0x33247b483e507ba 0xee46b383671f9e 0xeac024804108ee 0xd7453281528367)) (q (w 0x35440f385a50b56 0x38f42b98b6f0fba 0x104481804909be 0x6cc29284630066) (w 0x2e20a9c5730aea 0x1b5205cc02d127a 0x354471b415382a6 0x28f43d188828367)))) (q (q (q (w 0xe5646b88c5103e 0x54c1b784771e75 0x2dba1d5c0490082 0xee671e84df0366) (w 0x117e0f481e714c9 0x13ac056802716de 0xee423d8b550096 0xeac03180331aba)) (q (w 0x12423b85730aea 0x1b54020815306e6 0x2c2d6819a82a7 0x164205cc02d0172) (w 0x104258898301f6 0xcc0a9856b0a3a 0x147448c8d8d0172 0x15ac4c18fd108ee))) (q (q (w 0x3142024c04902a6 0x260c2588049008a 0x1260a9856b0082 0xd8c4fa817f0015) (w 0xc6c78040b9968e 0xc6c0be820a81f7 0x5f60cb88d882a7 0x97c12182050541)) (q (w 0x5f6026831702fa 0x161c35080fb0909 0x4fc23b817d1ed2 0x13402089031672) (w 0x90c1a1417d9992 0x33240be8227061a 0x10448181310092 0x3e4a0bec3670aea))))) (q (q (q (q (w 0xe844674197862e 0x1f9c4c48da11dde 0xefc777419b8d52 0x23dc445885d104e) (w 0x106a0cdc19b10ea 0x1fbc4c487b11dde 0x29bc777420b8fce 0x1aa446688f70afe)) (q (w 0x4c1e084370416 0x66c350845106ba 0xc3416783428417 0x2e403f81970416) (w 0x13e471e84df0442 0x124505847702fa 0x2ce409f85730a8e 0x15d402089030262))) (q (q (w 0x17a42e640b986ce 0x15cc05c80328263 0x3d0c14140b98aea 0x3d7438a83b302aa) (w 0x2ce407d8b491db2 0x4fc23b8e9b1ace 0x6ec55380491416 0x1041b9836f0016)) (q (w 0x66a07dc5730aea 0x40459a83b71a66 0x3c540a980470d1e 0x8840ab81af0366) (w 0x3ec27c85291c7a 0x4fc00581bb1d3e 0x15cc2a380491416 0x2e41b9836f0aea)))) (q (q (q (w 0x1a3a05cc9470082 0x17a40c18131075e 0x6cc1108b5514a2 0x38f4270849b0096) (w 0x11dc7e780631206 0x15d405c80330082 0x1fa07dc0490ae6 0x117c5b2407f8bd2)) (q (w 0x3b6405680270442 0x4061b98e9b1ae6 0x38f411081b30d19 0x3ec55380630202) (w 0x15cc2ba80b90066 0x4fc020804900fe 0x96471f40b98daa 0x9c110868c81f7))) (q (q (w 0x137c0cf41019616 0x8845b241319c7a 0xa0a0a9cb0b004e 0xd9c24c83b3155a) (w 0x359c6ae810100d6 0x12403f841108ee 0x4c405c813f0082 0x7ac4a380b90092)) (q (w 0x1b742d284e28203 0x3cea098c02d0062 0x1dcc24c8153015a 0x11dc6c684f11e16) (w 0x24f401680410822 0x2b608080490172 0x19a20a9c2250d51 0x54c43a888b1f1e)))))) (q (q (q (q (q (w 0x12c04282751e7a 0x306c273800b00c6 0x38f45858e43033e 0x4c405684f90a52) (w 0xb449e8c4b1d26 0x1fc05c8a0b08ee 0x40409f80410092 0x12402e8032815b)) (q (w 0x2e448c80ad0202 0xf8c06b405d88ee 0x14a4585803308a6 0x1fc056805d1c7a) (w 0x2e409f80410092 0x12c08486dc815b 0x2b400587fb00c6 0x404020841108ee))) (q (q (w 0x14a45858bbd1c86 0x17471e80490172 0x12c2b58ea68097 0x1932020c0410092) (w 0x10445440498be2 0x93c0ae8f2c8097 0x215411b8d751326 0x30441be892310da)) (q (w 0x274c5dd806f0986 0x160a02ec6a50fca 0x110c1c08a27052a 0x12c2a3805c815b) (w 0x8dc6be405d955e 0x171c1be8599149e 0x20ec43681790092 0x151c2ef85e1112e)))) (q (q (q (w 0x12c23388d70ba2 0x12646c8aaf00ba 0x25440ae82dd10a9 0x234c4b78385125e) (w 0x119c3f687bd1da2 0x22a45dd806f1822 0x1a943f289d30a8e 0x235c02488ff0082)) (q (w 0x16ba024c8d911aa 0x16644f4405d8bde 0x1e64387824f1822 0x236a05cc4670e9a) (w 0x29745138ce31d32 0x1d9c3d687d51baa 0x215417082370172 0x231444b883b147a))) (q (q (w 0x99c02e886d1106 0x220c2338af08173 0x2e45df80d790da 0x4bc02582670a8e) (w 0x124020805b0ae6 0x17450140b991ae 0x2efc06b88a880bb 0x174097854704ce)) (q (w 0x124020805b0172 0x17ac2d740498ae6 0x1a944c58bf680bb 0x20ec44b88db0bca) (w 0x15cc02e8aaf11b2 0x1760248a010082 0x1a3c6a884031ae5 0xa8c0ff8d5b08b2))))) (q (q (q (q (w 0x2de18b80b7138e 0x236c05ccb1717ed 0x282412e80b711b2 0x124500805d00fe) (w 0x1b44469405d8082 0x2de1c286de80ff 0x12206bc2b70e15 0x6a405241019402)) (q (w 0x1cac34d847304ae 0x8fc11e80b6814b 0x242c052879d094e 0x2b1c6ca86350c66) (w 0x26944c4875513a6 0x1aa415887e70fca 0x21f445588671166 0x29645388ad1d72))) (q (q (w 0x8f46d285171251 0x21ac4678dd11d5a 0x99441440b79102 0x1c1c11e8c8b00e6) (w 0x4c601f81ed10ee 0x143c2888e0d01ad 0x3a40458bdc827f 0x4fc5638a370117)) (q (w 0x33d42c086bb07e2 0xfc05b81310a1e 0x119c0f6859b0f3a 0xe141c3897b1312) (w 0x23b44c38716816f 0x2dc464888710e2 0x274c3d880611776 0x1fbc4d289dd1312)))) (q (q (q (w 0x29435487e70fca 0x15442a384cd0202 0x17602e8041155e 0x173455983af0d25) (w 0x179c1048203136e 0x12402e805b0dae 0x1266a185730082 0x1b5c1048a891a45)) (q (w 0x1f944e980490a8e 0x5fc7e3405d8096 0x17435285d10b8e 0x17646c80490b4a) (w 0x1aa2030ce0f0091 0x36e446d40a593ba 0x21b43f38989118a 0x12449e80610096))) (q (q (w 0x12449e85510d52 0x350c441804100ba 0x160420b808a8097 0x28dc6088bbb0afe) (w 0x25ec4e987b1158e 0x1f9c3f287ef134a 0x17b46f7405d8a1e 0x81c2718d230c52)) (q (w 0x16942ba85730412 0x12c36b804100b6 0xcc2020c9470092 0x12660a86e5055a) (w 0x300c66e404b9966 0x10602086d480c3 0x2202045c5550eb5 0x2de435885305c2)))))))) (q (q (q (q (q (q (w 0x40646b835711b1 0x235c098cb311075 0x54e2d48a8c827f 0x5f62ef85e11065) (w 0x207a0bfc65b0e15 0x66e73b819784ca 0x6120d7ce030db1 0x3f2c6ab41bb828e)) (q (w 0x2d459241eb985a 0x8861928f848417 0x2c6210fc21f1051 0x3d5402042259bc6) (w 0x1e744f0824e8083 0xb7664f803284bb 0x1c021abc6371989 0x1a321aec6330c6a))) (q (q (w 0x20ea1b3c6410fea 0x9421d0c8831cfa 0x1732075c0eb01d2 0xbb44f643ab82ba) (w 0x230c344807c876f 0x23c62e8cf68773 0x3222047c04d0772 0x1afc35e83b98a6a)) (q (w 0x104623c8c0a877f 0xf0220dcaf511b5 0x2362225c38d0896 0x62228c8a91996) (w 0x291c5dd40198082 0x118e207853e88bf 0x11ce2bb80410af1 0x11ca1adc35b0d41)))) (q (q (q (w 0x1ca4447447b8216 0x168c3ce448590f2 0x1af41658abc8987 0x140408c42cb8d7e) (w 0x137e25d8c7e8233 0x138636086451579 0x1b32272c07519ed 0x21f2273cad113fa)) (q (w 0x2b7a288c88d0a0a 0xbb443f453f88ce 0x1414454455190a2 0x1b2c2ae85508aab) (w 0xc2412a456b8d9a 0x2d3c4fe430996e2 0x16a42e24573978e 0x1d547a845758bce))) (q (q (w 0x1d4c1d583088aef 0x3b142b982370d3a 0x215413c85c50b32 0x1ac4259826704e6) (w 0xc7a2c3c86d0bce 0x1b5c2e685710412 0x99c13985870daa 0x2bcc7ad45878bce)) (q (w 0x6141008209040a 0x99c2ba85870b9a 0x3a0a100c5e704ee 0x8041c88e790062) (w 0x9dc13986b1097a 0x359442f42018bce 0xd6c2e245759096 0x80610085e70b4e))))) (q (q (q (q (w 0xd6e7bc80410a7d 0x9e410084c5136d 0x161e23388a6898b 0xa922c5c2011189) (w 0x9cc10084c5177e 0x150427d89208b5f 0x474510886110a2 0x220c5b98a21109e)) (q (w 0x21a427d86f68a83 0x1504433884910c6 0x21aa2a0c81f16e6 0x150444088531442) (w 0x16bc5008b73103e 0x9cc76284c5177e 0x3640f244c58402 0xb2435f89b1064a))) (q (q (w 0x22415241e59a9a 0x13140f2820104e6 0x36b420d42a59f22 0x80415284f90082) (w 0x266408e8adc854b 0x21fc41b8805001e 0x131655188c31036 0x1a346b78133045d)) (q (w 0x1e52099c68b080a 0x223442f88fb1c3e 0x154426244059052 0x1a8c20284ff1186) (w 0x119460b88c50976 0x13e46d6849d1992 0x101615282730402 0x4ce0998ef50d19)))) (q (q (q (w 0x35b4262c3510b89 0x90c20281331a6e 0xa9425b85e704e6 0x15dc40341338556) (w 0x79c56085c48487 0x77e2e38dbf03be 0x941ba8f190939 0x77c34f85a902b6)) (q (w 0x3e7444741df89f2 0x169c23c86a0880b 0xa9425b85e703be 0x1d44cc8adc83bf) (w 0x228470f811d001e 0x223442f88fb1db6 0x11e64148845119e 0x10a2a0caef1b1d))) (q (q (w 0x15c11d807717a2 0x242c38c86e704ae 0x329410a837f0e02 0x1bd42a0880f102e) (w 0x2024406874d0f32 0x10e17689d90aa6 0x145425b84bb0906 0x123c42840578a26)) (q (w 0x15e27f8a6500ae 0x299402b848f10fd 0x23c123405789fe 0x1c8c49180dd10f2) (w 0x137c08e800f0126 0x2184423882b1146 0x12dc25d8057111e 0x4cc0ef8479118a)))))) (q (q (q (q (q (w 0xa946d684bb096e 0x15e139820109f2 0x230c428804310fd 0x2c2d384c48087) (w 0x126424b8ec900c6 0x9cc241804308ee 0x10e2c582790bce 0x125c031836f1959)) (q (w 0x13fc02184770932 0x15c2c585150a26 0x1502021c4f9054a 0x15e404874d0f32) (w 0x206c43f85510d9e 0x10c5b988c310a2 0x9e4139820109fe 0x62c12a40438b16))) (q (q (w 0x202419a80930e9a 0x1d44de87630e46 0x4741768edb1332 0x2114446885f11f6) (w 0x9e42c580431052 0x13e46d6820104e6 0x3c03a8c5e8087 0x2304450811d09ca)) (q (w 0x2114467888d10be 0x10459540639052 0x4ce2a386d4811f 0x10b4239418b9486) (w 0x1b5c36a8e830632 0x37443581df955e 0x11bc0c5879f0ea6 0x2204429881d116e)))) (q (q (q (w 0x399413c8063011e 0xa946d680430082 0x13e410085e704e6 0x15c4ec404384ee) (w 0x207c031c55300af 0x62e7c3885e811f 0x21aa021c2670085 0x2204429881d01ba)) (q (w 0xa962e0858084af 0x207a23ccef9110d 0x2cec7a0448f89ca 0x137e0108542898b) (w 0x220c40f805710a9 0x99c139858b0aa6 0x10445c405784f2 0x13942bbc8dd0aa3))) (q (q (w 0x21222c5c7ad0f32 0x1d042c5886103be 0x4742c087ab1312 0x10c10085e704e6) (w 0x77e02b827704ce 0x2624345862b15cd 0x33dc2bf8797086e 0x10403a858b10fe)) (q (w 0x9cc0ef888f1096 0x15c13380430bce 0x15c46e40439f22 0x231402185470daa) (w 0x35e44e740438402 0x154c34b89d480af 0x15e32e85d500ae 0x77e08d80c3066d))))) (q (q (w 0x1524430804110a1 0x107c1e9458b8aa6 0xe44b18c610b5f 0x182c4b145d98002) (w 0x14c01d80390f3a 0x121c1fc876d0c76 0x1c6c3e4897b08d2 0x3341fc86e9003e)) (w 0x339c35b848703aa 0x18264c4897b08d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2804229396314603143186),(12,136355080093915),(14,1581110),(15,224855228514332),(21,222656339492894),(32,2089179),(33,136905372786813),(35,129758010237125),(36,65304815943805186527111479621243355164),(37,534980379480186996798988027483727778504734),(39,954852741670437013),(43,572019281996030025),(45,136904634491092),(46,113945870621598073710182446),(48,500914421684391887160533336078880988184604),(49,572010483352526873),(54,116558635663509),(62,1144051209248342203),(63,126457259958377),(67,12215083159),(69,1540284404378034207),(70,837765199813763220),(71,684616968858771511),(72,4464440851152175808532),(75,127558852665539),(82,66526762410054),(86,4103816252879795537619107769601574978860883996),(88,873801142920011931),(89,7527140879617729355936),(91,8265006138417130242111),(92,8265096213708481208441),(95,1270046982970499095),(98,72542633564371649588830312),(106,1044962122311262411),(107,309508586679025420711510655004),(110,1396151622572630041),(117,1396146124410331167),(118,210015244001311),(121,7018411948854286449054533474811925),(125,8560329695528098455735),(128,136355549610089),(129,1058450378587398298),(140,12986944728738532925465),(143,58488323967010291819139297937610440727),(144,10625756950164750401559),(146,1085496715363328169),(151,136903896236219),(152,136350717059177),(153,2089055),(154,4543804502870746586786549281783956),(157,8302034751047790502041),(159,136355549347945),(165,14094262435),(169,127558852354211),(176,13208364209916566904867),(180,13208377720715449065507),(181,17114448059),(182,13208350699117684908079),(184,3390116213350489841147795270465873049312108552),(187,8633932013241286017178),(190,900812292571930729),(191,279808000517944802415974006812),(195,15385080012813586153514),(196,1085496717980688557),(197,9298167936026592124982),(203,1499160),(205,55312820868395211023695913),(206,1445691218473705497),(207,1085496716369977517),(208,8560081978854747717768),(209,927847638929727662),(213,7342970122034726864140270297251879),(214,11806479219254303899693),(215,140202632396993),(217,130306960367764),(221,819750801170038951),(222,129206911778965),(229,1044962122311393487),(231,13577312605488242360365),(236,918837139931873428),(239,11806353092075317338139),(242,139104395681960),(245,14316384837784073576507),(249,10920972448372451778568),(250,115461271264297046370148446),(256,136905372786913),(261,579423041849166354041236054175),(264,111225861386504544165683241),(266,11806479192865823367209),(270,1720444884026613839),(271,93701048998885614040916027),(272,9187473960785855938706),(273,1139531665695416468),(274,864793391426117740),(280,8855495625549710475432),(281,112162736734356),(282,70730646814520908402647144),(289,14131043699815222796314),(290,129206039650474),(292,959373384130699413),(293,8377521562812139998024433421180951),(294,886468435750516846048680861751),(299,93700016026272178170429536),(301,115460902284347135278964798),(302,1032535693075356909826201804850),(309,93700606295058735390244902),(310,7822284278442500808763),(319,1044962120432017583),(330,279803768207655981692475416604),(338,12987192428367507587137),(349,2804193363119000879132),(357,139104060448955),(360,13691789501),(362,139103993340097),(363,67706930267882241437532180),(366,140202833461406),(382,11476992165),(383,34156250045203587925491742),(384,869298094726373530),(388,11437819078797657825318),(400,103370979861329241501843520),(401,1139532766281162962),(402,14832402589),(406,4686036011202611159105),(407,31132865449903300232421401),(412,846779545894019226),(413,123709890977964),(414,38387453542908282603651134),(415,9335174029560744943768),(416,76473413595262445197820052),(418,12175729348854992699467),(419,188022797148227),(422,12027736557651680100423),(425,119860593516741),(427,1711436585461522509),(429,14228111443),(430,1783494179231195164),(431,986394434018435231),(432,14094524611),(433,69823804956933137469309123),(435,1085496718383661229),(438,574472490285780533497394913416),(440,932350688801276086),(443,1044962122311229635),(445,13356496611058725240874),(447,188022797180995),(452,7748727318113949533063374766145602),(457,69823546702512806597869726),(458,96722921015237595484061756),(459,139654084771951),(464,475419754582204825652270268475),(465,54500619714577705045194296600331272200),(467,99135754491495030840434713),(469,127558852591655),(470,103370979834307643737620538),(472,74962256293718162717081766),(474,4464607518978239873094),(475,4686017990757257322551),(476,139103322218685),(479,16980476129),(481,594281344819634416248291901576),(488,1711554783766814749),(496,932356736383549611),(504,1585320401457225797),(505,186922681638989),(514,9371810782835945480253),(520,14295916706),(524,13577312604388730855503),(525,1135030266031145053),(529,1058439382061842595),(533,1044962120968724638),(538,8302021235850794844358),(540,8437791914285055610691669224595488),(542,126451421405291),(544,104575662488404121520398365),(546,14315105791298295660616),(548,89464348038155289904881672),(549,70126220865768382243831944),(550,8633932013240480686234),(552,1117009262800322582),(555,31133455745713658938073113),(559,207264250765334),(560,131955422748872),(561,8744765618765524795548),(565,1697925783357997085),(566,8634085102639039438944),(568,1032513025494400815738311368754),(569,123160269275294),(570,1878054926790713394),(572,8634085138375918829601),(573,123160269275287),(576,119860996235427),(578,628931575259070999548867829786),(581,71334925378498971968291012),(583,1540314641954725943),(592,1540282755311919129),(593,1396161518982586406),(609,1878059873988919331),(610,129207784612002),(623,9298167940976811278509),(624,1139541013625053372),(625,8560329705973794463902),(626,1540284404982013977),(627,14094177265709348806766),(648,9298113881829974696000),(653,29017651170518961221894172),(669,139103993241788),(670,1135030266232520916),(671,14631469139),(672,103374595130385328444465177),(680,2089050),(682,116556621914203),(683,7707630123940124206880991633326124),(693,14094294362598195322990),(697,1144019870952112191),(698,9298023806544864845878),(699,1032282),(707,123159530176595),(709,100062068465718),(714,15503868099),(727,12175328522440708546626),(729,139104060408012),(735,13208440772759499882534),(736,83569393803297),(737,115461049885357062149365854),(740,1058473471284658342),(741,127008828465301),(748,57495804322383866304505198210952896531),(750,557139516568416716589156761752),(764,1049465171914481850),(765,1711436585126076493),(767,127007888916629),(772,1032479775828355160137720332309),(781,7707630123939681408462028938928172),(805,1697989016618508348),(821,12986944728738600329247),(826,33854018603831621241389086),(827,38085258972482823352860702),(829,792358097817810361451045986366),(842,8892393607402762928297),(865,1787965339641208866),(872,109959283810407),(873,15772377283),(879,213859441066002),(880,207266331328604),(881,216058464321554),(882,216059135492124),(883,218257487577106),(884,220457182003228),(885,224855362748446),(886,229256563884124),(887,36573843403009611618852889),(888,3481897),(889,3514697),(890,3547457),(891,29319919527916864939679769),(892,213310087823369),(894,27203708975719462916685852),(895,29017023774026831604449304),(896,217708402933788),(897,220457316237342),(898,4132561623149539852316),(900,213860246470686),(901,2878034374362090684444),(902,217708537167902),(904,3514711),(905,16980517077),(906,138554371817629),(908,3252501),(910,188188649182078800251909742610),(911,3186967),(912,23576045938027306682605586),(914,3449113),(915,3514649),(917,3186971),(918,3219739),(923,3219749),(924,3252517),(925,30830043577578349324943378),(926,3252519),(928,1711436584052072507),(929,2695465),(930,3186987),(932,20871848040),(934,3449143),(937,3547447),(938,3416379),(939,1039908020416364322709259640882),(940,3383643),(942,1008928922883293336),(944,14094370921041806483550),(949,8302034753247149301913),(950,3416411),(951,23576857711881583510011934),(952,1711436584052170821),(955,179775386009630),(959,3481929),(960,113945095781774238230585369),(961,479136183784248833237107495046275626401817),(962,3219787),(964,8191345281054136459435),(965,1040445327000658083),(968,544986138151632916),(969,1720514711739228257),(972,3449175),(973,119997325042002836647723049),(974,229254751731762),(976,128654538793125),(978,1261042532360593416),(979,129207784521901),(980,2892119),(984,3514721),(986,2892097),(989,3449191),(990,3481959),(992,3416427),(995,16711606336),(997,96718234826097957422948393),(998,1540287703718445129),(999,17114341563),(1000,314470926117869365361472430159),(1003,3481969),(1004,75264155603635255375331496),(1007,4464621031426389106729),(1008,9298240006267967471818),(1012,4464548966684787482649),(1017,9298240006267094999235),(1020,207266331328572),(1026,981884784526180375),(1055,8486367065098930667583),(1100,93698835407597418878222358),(1112,13208377722364716572713),(1135,1080992568865448047),(1140,9372026958920352137279),(1148,1144050659827318879),(1151,136355549855849),(1152,206716307120231),(1155,544992736093814834),(1156,37783101309053563436679236),(1157,213310356422684),(1158,215509513912350),(1159,2877989338365145890834),(1160,31132717844420014532444178),(1162,1860126296564482158),(1163,106115624296602),(1165,139104127639708),(1166,33852911673072115048103966),(1167,27649843304),(1169,3383607),(1170,3088695),(1171,4464575970687882510377),(1173,8707921675710759395486),(1178,1058470169930973340),(1179,139101912670395),(1180,1139541013624758459),(1181,139103053766828),(1183,14698569890),(1185,15772475602),(1188,11437445230550093021225),(1189,1396149973036711961),(1191,14056855885013754322969),(1192,3800380596242677555223),(1193,140201558532283),(1194,16980222155),(1197,111225344864161881983033385),(1199,927844339186753694),(1200,129206173786275),(1202,1878054926186668087),(1204,16980476097),(1205,188023401308239),(1206,3137879),(1207,108211478896886721142210639),(1208,1711436584387829820),(1209,3088753),(1210,3383679),(1211,3137913),(1212,207266465562686),(1213,3416405),(1214,3137657),(1215,113262651236539),(1216,3407993),(1217,1013431976647631002),(1218,1720444883154198590),(1220,3416445),(1221,3121529),(1222,8302034753246813757597),(1223,139104395894977),(1224,8117540287063797637315),(1225,66527030845490),(1226,1085497267669557424),(1227,139100973129882),(1229,1720444884227965007),(1230,227057674633295),(1231,210015244378174),(1232,9371950397727291392174),(1233,13909353974073183928361),(1234,3449209),(1235,1139547609620979898),(1236,1720444883825385569),(1238,572023680713678910),(1239,1878069771338784859),(1240,139104396091548),(1241,210015244394575),(1242,14094897809208430420000),(1243,136905372786904),(1244,113262516822174),(1245,25569468520),(1246,210015244525630),(1247,1148521271623344282),(1248,1044962122311065769),(1249,1720444883556876367),(1250,16980345025),(1252,1558298803558899738),(1253,12987016787982039982112),(1255,13208364209916567371849),(1256,23576414949485369715179550),(1257,3383639),(1259,1720444882952658999),(1260,1720444883153985591),(1261,13355938164705535516714),(1263,129208187412678),(1266,136904701649097),(1267,1720444883153936439),(1269,1585320401323122720),(1271,28253823080),(1272,25703686248),(1273,27918278760),(1274,1085494518957547686),(1275,8560329705973458780318),(1276,8892344075503443386521),(1277,140202632290487),(1279,10330505466592283009044),(1281,131954818482281),(1282,104466155413652),(1283,1067481769648562348),(1284,127558852403363),(1285,139104395944149),(1286,999920078253891738),(1288,32342123319906909152313362),(1289,11806353092075787255839),(1290,14093884488297558319159),(1292,1540276157235519513),(1293,12618617908535617011734),(1295,959382179283705925),(1296,3468357216764927860761),(1297,1080994218401947820),(1298,13208440772759567261734),(1299,111225344855152483302449200),(1300,111225344864161882050404425),(1302,210015244632161),(1303,8670969634171584471212),(1305,1044962120432017571),(1306,127006882062499),(1307,186923151433748),(1308,67103500542403732950991004),(1309,1720444884228071518),(1310,105564391481393),(1311,186923151433796),(1312,111225344864161882050142249),(1313,1540282755110592537),(1314,206716306792489),(1316,12986944728738600329241),(1317,89464680084053315413131272),(1318,732894659248735909845492113416),(1321,2810167),(1322,129758144553162),(1324,11474739607242592477278),(1325,8670969634170376511647),(1326,12987016787982040137801),(1327,108202919607636519910039593),(1328,115461049858335464385142890),(1329,123159530414173),(1331,2089023),(1332,4464621025928227291209),(1335,3121505),(1336,563016481123401820),(1337,209465488818270),(1338,4686036005156035477596),(1339,136905372663977),(1340,39881586432818718087049931953617485878),(1341,1540282755714572313),(1342,1711436585461702748),(1343,1540287702913064982),(1344,93695551400730004187177010),(1345,1720444884026400827),(1346,1697907642758479940),(1347,4464580490782197825604),(1349,1540287703718518857),(1351,572023680109625406),(1352,207266465562718),(1353,572023680512360542),(1356,7084405511049885106344),(1357,869298093987987519),(1359,111225344855152482161532969),(1360,8855491120852919902333),(1362,128656686538949),(1363,128657827389637),(1364,11437846116895210397755),(1365,140201558532279),(1368,1396151622572630054),(1369,8892375601800682209456),(1370,8633941019887496151101),(1371,1540282755110805583),(1372,12988048112295902568480),(1373,38387859321729511347200025),(1374,139103322218668),(1375,139103053717676),(1376,72846488539929276753395888),(1377,210015244238879),(1378,210015244181535),(1379,1891580569482674205),(1380,544992186069491734),(1381,131957302050973),(1382,1040435979809480854),(1383,14094177263506634293307),(1386,1058470169998221482),(1387,3121521),(1389,1085495068646252720),(1392,1058450378654703779),(1393,1720444883825385566),(1395,1711436585126076507),(1400,6715299441656187068475),(1402,1008926177526521949),(1403,15385719596536963793082),(1404,188022797328454),(1405,188025011920966),(1406,113263322398919),(1407,1720444883153960991),(1408,1720444883153903647),(1409,1396176911071592495),(1410,1067481766225600674),(1411,1062978719843999949),(1412,1058450378654703789),(1413,132507057873052),(1414,1058458075168858268),(1415,122608164495519),(1417,69827109437537),(1418,3448953),(1419,3121273),(1420,68727597793340),(1422,1085495068512084144),(1423,139104396075196),(1424,202868419051582),(1425,8707921672961711890605),(1427,15533203472174746624022),(1428,129208120066218),(1430,123159933067357),(1431,131957099831405),(1433,127558852591811),(1435,37056611910404247012571990770710708360),(1437,15772328131),(1438,15772303523),(1440,1720444882952609847),(1441,14094177265709348806750),(1445,13355951675504417628234),(1446,8855301946572114747451),(1448,8634085152667758051421),(1451,1085494518957547718),(1452,8670987650768714547362),(1454,1085496715363246236),(1456,89464975092337560468619289),(1457,1540282754305286169),(1459,129205368479907),(1460,11806479192865622122544),(1461,8560293671679284551816),(1462,9150593986731625611357),(1464,1396149973305188390),(1465,139653010899039),(1466,105565599555647),(1467,188022797328406),(1468,32039412254177979615526942),(1469,57491017589530227767376192838092308498),(1470,15033163867),(1471,15034171487),(1472,3763473600595984924690),(1474,22971951954095916701679640),(1475,572011034853228594),(1478,139103993241793),(1479,136904701575369),(1480,27505866598602031528951835),(1481,13909417057456738754619),(1482,846827762516191715241158180976),(1483,1396185707433091094),(1485,3137857),(1486,1697910392141611088),(1487,108203546810446375008264233),(1488,96718234970215894344867865),(1490,12987070831177568460873),(1491,12986944728738533318729),(1492,1878059874593038386),(1493,109962438058089),(1494,1711498163415105661),(1495,14094897809208430526543),(1496,31133492661720353645772818),(1497,89464347903039054343880729),(1498,139103993036956),(1499,1004408832393609375),(1500,756688303973269527),(1503,136904701452441),(1504,131957099847791),(1505,188023938105423),(1506,886454532476370451359131312164),(1509,102266125508775),(1510,1540300898059329558),(1511,155585995964444),(1512,188022796804115),(1513,8892393620597372362925),(1514,188022796754963),(1516,10330505466592283009046),(1517,93699573304412208104112187),(1518,23576414872910430543773720),(1521,63478344985927296229721284363619360796),(1522,986394981894971547),(1523,16980345036),(1524,7748692595648568696181492071866393),(1525,111225344864161882050142255),(1526,1396146124410445846),(1530,127556637245542),(1532,1585320401457225760),(1533,990912328639266975),(1534,115461049885357061880930398),(1536,8707723493685574607012),(1538,11437553315291882471449),(1540,105561639608375),(1542,594281344819634415148780257416),(1543,1720444882952659003),(1545,126452360945775),(1546,34155032438498081972142108),(1550,1531274456948449348),(1553,13624737989),(1554,8117540287063797620936),(1555,11437445230550361497641),(1556,11806353092076257017881),(1558,1711436585461309485),(1559,126951526295940548000292908),(1560,1711436584387567645),(1561,1711436585461620813),(1563,15237506058024618016838),(1565,33852911673072115048087580),(1566,29017208394613598349262876),(1567,1878059875398467634),(1568,1720444884228071486),(1569,139103322153148),(1570,102770796199776928974577734),(1571,1720444884227702831),(1572,1720444884227678255),(1573,140202632290479),(1574,13624737991),(1575,32342418481323986898894866),(1576,1013430327178862740),(1577,117579473290164895916376086),(1579,11806425149670295044143),(1580,14056842373115293614154),(1581,1085497266528592045),(1584,12765570287955625025562),(1586,14630772831),(1588,1711436584387616797),(1589,28714792440736857998065692),(1590,1148521271623344298),(1592,11806479192864883712025),(1593,8744810636617775857818),(1594,4464621031975742414896),(1595,4464621033075992494160),(1596,68311909709049317496742046),(1597,104466155413658),(1598,995398884292640925),(1600,8892344074404938457248),(1601,8523323606392395554974),(1603,139102986543301),(1604,16980213949),(1605,3800349060048760324114),(1606,1711436585126076501),(1608,4612172461069388365874),(1610,103371643899063402742136914),(1611,314474553079800153585719148592),(1612,89464348038150891925479460),(1613,89464680084053315413131300),(1614,1612349146718330947),(1615,17114603727),(1616,8228103644170304176287),(1617,1004406083547381919),(1619,1062978720179380399),(1620,14094708658021262049327),(1621,12987016787981905911881),(1623,1720444884227989583),(1624,186922681475101),(1625,12545227168736860422173),(1626,1441249191900200989),(1627,1720444884227842110),(1628,1531274456948449300),(1629,12987656299128992292896),(1630,17113538623),(1631,106115624296618),(1632,140202833535135),(1633,10920940899535425970214),(1635,856711333598510710317392740415),(1637,544992735221301270),(1638,66525956980758),(1640,14094708658021262049311),(1641,1751970081485447198),(1642,114856254898136420065738877),(1643,1540300897052647497),(1644,544971293200973856),(1646,500914421684384457403976454189630320001052),(1647,108202919607636519910367311),(1648,1058450378587496602),(1650,1531292598890307604),(1651,1711436583985127484),(1652,139100771614868),(1653,1139534415682822330),(1654,114856808165305007630811195),(1656,1445724207110955067),(1659,188022998654998),(1660,210015244476478),(1662,17114292407),(1663,1085497268139466959),(1664,188025011920918),(1665,1085497268139327537),(1666,1085497268138287153),(1667,1720444883825385534),(1668,210015244574799),(1669,1711436583984963613),(1670,188022998655046),(1671,1540287703919845449),(1672,1085494518957400233),(1673,1720444884228071515),(1674,10403119255),(1676,136905372737737),(1677,1261038134381191188),(1678,188021991923734),(1679,103366643802266),(1680,1720444884026400799),(1681,129208120033446),(1682,1121499672852316308),(1683,8154442768665032343698),(1687,4464548950739855573017),(1690,210015244632155),(1691,130305551278274),(1692,995399983804268701),(1693,93700237206988899345645609),(1694,981901827359596693),(1695,4132561623149070090268),(1696,8892393620597372362921),(1697,17114341551),(1698,140202632290463),(1699,1044962122311000233),(1700,8892344075504718618825),(1701,16980467932),(1704,15906611389),(1708,1720444884227596335),(1709,13691756731),(1710,17114259631),(1712,139100973129898),(1713,1085497268139204777),(1715,990909030104375449),(1716,57430913249739798144680103),(1717,3615931167705068355609),(1720,1878069771674411100),(1723,14020088508102268952661),(1728,11806208975238779363353),(1730,1441211808504856621),(1731,9150666051479267770566),(1733,206716307120201),(1735,11437553318590417354777),(1736,1058470172078858445),(1738,1711436585125814331),(1739,563016481458626605),(1740,1720444884227645487),(1743,7708172374927550637932603056545874),(1745,38387010703933830901194777),(1746,1711436583582310429),(1747,9371999958215322099796),(1748,1540282755110658079),(1749,14094852773211955413023),(1750,16980517084),(1751,105561505374267),(1752,1540300898462031945),(1754,138554573168797),(1755,1544804497686536247),(1757,139104396075228),(1758,14093884482799194873911),(1760,1585326998728319008),(1761,1441211808504717344),(1762,8117540287063394943124),(1763,1396151622572630038),(1764,117110606168217),(1765,1062978719843836067),(1766,13208350699117684842537),(1767,139104060407995),(1768,114856217869528184902123612),(1769,1720444883556900943),(1770,96718677764131257345040425),(1771,124259445407907),(1772,68727597793372),(1773,563016481123344469),(1774,6937351674980158240907821528309785),(1775,12987079853770187432016),(1776,139102986444987),(1787,1044962122311065775),(1788,4686036005156035239995),(1789,864788446912536744),(1791,123159329726664),(1792,76171182131347190535807180),(1794,1711436585126027349),(1795,1121523315976249510),(1796,119860459299015),(1797,108202661326181395658629161),(1799,16980467931),(1800,860289794953273506),(1801,8707921659766834151596),(1803,5608355187295238455361),(1804,1008916276217372744),(1805,123709890928812),(1806,68010194880097506322563220),(1808,140202632241327),(1810,1139539913508995228),(1814,69827109281854),(1815,124825391233290905852387350),(1817,1067477920552427668),(1819,130304745775252),(1820,16979959956),(1821,4464621031426389327922),(1822,121510733455532),(1823,1044962121036144806),(1824,1085494517682479270),(1826,4021732516828828614684),(1827,126455112474729),(1828,945824577541351404649922805790),(1829,1040455773703495846),(1830,74961259993876903864107172),(1831,1139532216055341243),(1833,264946674347497482404600463388),(1834,112163139592379),(1835,139099832082580),(1836,17114603713),(1837,140202833617055),(1838,96718234970215894479085593),(1839,37782510941170765742432281),(1840,139103053717693),(1841,16980476117),(1842,136905372639433),(1843,1139539911093215405),(1845,8670987639222433046695),(1846,1058461924466311335),(1848,17114341535),(1849,1067457577909444781),(1850,140202632241335),(1853,8560329705973458854046),(1856,132506721845329),(1857,8892375593003649450152),(1858,1085497266528575663),(1859,9371954865034578108441),(1860,113262516986039),(1863,206723622436985),(1864,14351828114618972332050),(1866,8855446054064213532768),(1867,13209012799739688190056),(1870,16980517037),(1874,4021755034826965467164),(1876,927847638728401050),(1877,108207716346633461786214464),(1879,15168397525),(1880,15503868067),(1881,986394983572717723),(1882,1878124204143911020),(1884,1053968770869780564),(1886,131955623329875),(1887,210023767326782),(1888,8117553791814291906722),(1889,15033426015),(1891,17047486559),(1893,128658296529007),(1894,105565600006207),(1896,15705358435),(1897,1080990367828803655),(1899,3991987215448883082573286043549154338991734802),(1903,105565331120191),(1904,14094321384196227981422),(1905,1085497266528444587),(1909,114857324674139622126485563),(1910,14094393462683536973886),(1911,1711473424000327772),(1914,11879686292),(1917,138554573144173),(1918,8670929096825860751524),(1919,72846082657525255842046111),(1921,7748506298356499398804),(1923,1711499815500619836),(1927,16980336853),(1928,103371643980144688172253238),(1930,112163139387540),(1931,7261696920056801952941164018335840),(1932,117111008805013),(1933,8117540287063797547170),(1937,1085497267535339696),(1938,8670987630974753603747),(1939,93700384780965678747672626),(1941,1711491017931202620),(1944,571996610686721521227194974366),(1946,106664239079570),(1948,1891617409095147612),(1953,1085497266528592047),(1954,115461271264300344905031774),(1955,8633941019887630368831),(1957,8634112164370051965032),(1959,1720480622986649694),(1961,114856808354493030586097756),(1963,140203505017057),(1964,1085480772847411358),(1967,122608030015637),(1968,8892199942722308923552),(1969,139653682085999),(1974,1008908579635978298),(1975,16980517089),(1976,1720477320760508481),(1977,8264979084377934274623),(1978,9408767319731363627158),(1983,111225787599531549674766384),(1984,1013430876733325465),(1985,11437445232199628939305),(1988,8486367065097252626491),(1989,1058463024514875541),(1992,2039832),(1993,8228243272802927886523),(1994,113811936993429),(1995,1085497268139466953),(1996,563016480854868028),(2003,74961665948361060815274180),(2006,139654083764327),(2007,1139541013625012411),(2008,68311430107225745406591139),(2011,132506721845357),(2013,999919528095088794),(2014,15385080012813586153546),(2015,14094393464882962882622),(2016,945862965659049147835735859294),(2018,123709756711065),(2025,105563922063512),(2029,106663500783765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ac4478a2110f1 0x2a44480460b90c2 0x33c45b4460d8cba 0x25a456584628c77) (w 0x143c47d4463938a 0x19845d84645916a 0x1e72326c5bd0b76 0x19322cfc6e70b3e)) (q (w 0x1aa2326c07712a2 0x6e4712445f88be 0x25dc4d446518042 0x19a629884988ca7) (w 0x19e03381290131 0x26622b8697065d 0xcbe03a8db71799 0x2d0222bc5490ded))) (q (q (w 0x24e427046898a8e 0x17262f585c889c3 0x2dec253834b07a5 0xb2a34ec46f0aba) (w 0x1be422444e189c2 0x1d403b8c8b0dbe 0x5844e986f1049a 0x93c07a859d0b7a)) (q (w 0x176c2dc869904a6 0x248c0b387ed0f7a 0x3c1d140778fca 0x9361f8848682c3) (w 0x1ada127c3570dc9 0x1afa1d1c5170c66 0x153460743f185b2 0x16e608e85848893)))) (q (q (q (w 0x34921e1cb6b0785 0x9c11080e10286 0x103c69381dd157e 0x50e16486bf0d82) (w 0x8601080e11a49 0x9c63980451c71 0x103c0028021176a 0x1be616486bf0d82)) (q (w 0x50c020852700f9 0x50e16486c10df2 0x22f442c846f0ded 0x11bc26b46f99046) (w 0x1c3e01883268e0f 0x123655f848d1cad 0x21b238bc3710dad 0xf9a38dc88315e2))) (q (q (w 0x188c31285350b56 0x76c2908c9f0d7a 0x36ec55e863d0d7e 0x1b0429b8bb483b7) (w 0x1b2c0fe86ce8a6b 0x1ca63ac87f68e47 0x1cd6447804110fd 0x1d6e67c896d1a01)) (q (w 0x19a603484b50cd1 0x2d020a0c1410309 0xc7436b475f92fa 0x20823b1cd5d0066) (w 0x21bc442885701ba 0x1dee2d285c68ee7 0x2ca23bec38d16ad 0x1f3c2188e4b1cd6))))) (q (q (q (q (w 0x13223c7c5a50daa 0x1e562c9859108ba 0x1e8e0bd85eb0ef5 0x1ece31f845b0d15) (w 0x1882054c0a909e9 0x169431f868f07fa 0x1efe265849e8f6f 0x48a3e2ccf91171)) (q (w 0x40435241238e62 0x384410381a28f93 0x1f6e18282a08347 0x12620a6c1750299) (w 0x163a3eec06b0a66 0xdbc1de47e381fa 0x167423a43bd8716 0x13fc62c8ae688eb))) (q (q (w 0x1fae0e082a68b3b 0x14f609781430a79 0x1afa2dcc4430b71 0x120475847f59596) (w 0x200e5e780be8ff7 0xc9a418c65d1a69 0x210e15382a1020a 0xee66a583b90a69)) (q (w 0x126a29ac31119c1 0x100c1f3440b8816 0x1c3a201c6230c52 0x3694127470f805e) (w 0x93e3b387fd035a 0x97a42bcc590d6d 0x32aa07ec0ff01fa 0x16a42e3486994de)))) (q (q (q (w 0x15bc2b8803290ef 0x17e02f800a8ae3 0x1ab209cc13902a1 0x434239488b9346) (w 0x15be2b78032913f 0x21523fac2db0fe9 0xcbe40f88c5065e 0x30a220ac4151879)) (q (w 0x112617384491736 0x15ba461c55d181d 0x15be6ae89fb1cb6 0x1afc64484070d15) (w 0x5146eb48e38d7a 0x35444d883250042 0x238c3248abf1276 0x206040800a8043))) (q (q (w 0x1b520a2c30f0685 0x1b62324c6d7021a 0x169c1bb46d98ae2 0x860108dac86ef) (w 0x1c6c471c46f1171 0x179c505805a91d7 0x294c3e648ed8042 0x21b444b88d31552)) (q (w 0x238e47688e291e3 0x23c247dc55d11b9 0x17d40f248f196fe 0x3dbc47841e58042) (w 0x179c2fa81e504ce 0x238c47680210be6 0x79619f802184e6 0x1c5c5ac84331469)))))) (q (q (q (q (q (w 0x1b5c36a810d08e6 0xf34729433f8b4a 0x18e415b8c96879b 0x25d462088d48be7) (w 0x160c3d48a428beb 0x269c787812e91c7 0x23742a9871a91db 0x3ac42328267118a)) (q (w 0x23b402d804100fa 0x23f6133871a91e3 0x11944788ceb0a8e 0x16c020807d1d62) (w 0x11f42ca48f191da 0x23b402d88f10016 0x8c56585b28b2b 0x16564e285948b67))) (q (q (w 0x15e63ec89e50af1 0x209442d8ebd1b45 0x29e23ecc8f510e6 0x90e50181f50486) (w 0xaac121835b0c15 0x99c19185470c56 0x7a451184f50136 0x9dc23f86bd0d82)) (q (w 0x1042ca89c500fa 0x10242bc802111da 0x193c13b8bfb081a 0x23b402d80411446) (w 0x165423f83230042 0x90e35e86c103d2 0x2982191c7d91111 0x9e412144099882)))) (q (q (q (w 0x11fc79a82208487 0x1e646ee422188fa 0x218c40a884b0e9a 0x2374204832f1012) (w 0x9e42b983231152 0x148413986a10b32 0xb64110804100fa 0x90c47680211276)) (q (w 0x162c429407d84ce 0x90e08d85828443 0xb66463846d11a1 0x1882191c10d09c5) (w 0xcbe61187f31a6e 0x2e9c2c082b31709 0x1ec456386bb0116 0x1fbc4d2898913a6))) (q (q (w 0x152423787e70fca 0x3442c0408b89fe 0x2c0c38644098192 0x1a643cd8bc308db) (w 0x38bc70580790d2e 0x1dc3de892313a6 0x1c8a23fc7ed0fca 0x1763f2805d12ea)) (q (w 0x138e4e2840f0d7d 0x15e62338a850d51 0x27da2c5c4671339 0x191446845959a8e) (w 0x231c10d84488c17 0x22ec41e8821110a 0x229a224c8e110de 0x219c40c887d1cbe))))) (q (q (q (q (w 0xb72322c8b3114a 0xb7636b8319062e 0x12a43e68075102d 0x115a3eccc951e22) (w 0x205c426887b09fe 0x21ea3f9c8951126 0x20a240bca291482 0x22ee467888d023a)) (q (w 0x21f2476cad7144d 0x1faa478c87f08d2 0x115a069c0db01a6 0x13fc45d40db88de) (w 0x15242218cab0b06 0x23042a488ce88af 0x140c1b48a869203 0x13ec335436988d2))) (q (q (w 0x20e00280828cd7 0x2ea002c0050175 0xd40054007800e 0x116022800a806b) (w 0x2a02cc0590015 0x11f41c9400b8156 0x2ee058844c8157 0x1f221c9c2371809)) (q (w 0x1a643cd444d8d46 0x1e6e3638fc088fb 0x1a82326c0790c99 0x196462747c98822) (w 0x240e30b86190cb6 0x18264bd860919c9 0x1994482c2ef0d99 0x24661788ac29227)))) (q (q (q (w 0x1b32339c6731209 0xe8c485861b19a6 0x1dc42bc43a39b4a 0x1aa43f389890a2e) (w 0x14602887908af3 0xa41e947718a32 0x135c26a85d90146 0x16d4129402988d2)) (q (w 0x39846a545b58d32 0x15944cd49218a76 0x24b615586b89253 0x2a7a497c4b7171d) (w 0x44419a49318bc6 0x1ea4272493385d6 0x24ee25989b68f53 0xcfe36b830b067d))) (q (q (w 0x24f62b182f10d9d 0x19c64e1867119bd 0x4ec4a0cf430ae1 0x51609381448277) (w 0x1a2a4a2c54d0ebd 0x1b524a3c5e908a6 0x36aa4a6c68b085a 0x12fc64049518ace)) (q (w 0x9c19d898c92af 0x25662458c5b0677 0x15a462d83d50675 0x231219dc455086a) (w 0x18d4385443589fe 0x20ea4b1c8d512bb 0x9a439e874702e2 0x220c31a835d0dca))))))) (q (q (q (q (q (q (w 0x2b241ce839b11aa 0x3d42c18855095a 0x258c076891905f6 0x1fb43788b2f0cf2) (w 0x1b3c3f787b113a6 0x1aa43f289750e46 0x9a633688d482e3 0x25d4365851502e2)) (q (w 0x3b0c35483fb0fca 0xe745d78170873b 0x25d43d88ac7174a 0x1aa43f287ef134a) (w 0x26020b8cec3118a 0x130a1cec5050c12 0x89c34644c38472 0x804597473d8066))) (q (q (w 0x259e67f873c8e8f 0x3c5b08139031d 0x20ec2f288d50c6a 0x4e4138881e8273) (w 0x179435587ed0de2 0x2cbc22e88971076 0x235405e835d0e72 0x1a34106822b004e)) (q (w 0x1d1c46c845b1ac6 0x28b209cc62b165e 0x22e402088dd19a6 0x15fc2c184ff0226) (w 0x34342bb411391aa 0x44c22384171366 0x2b1c00f890b0f1a 0x18cc31a8b2f0cf2)))) (q (q (q (w 0xac4045411391aa 0x1c7c5e880bf00f6 0x30bc35d84d70e56 0x1f9c4d289890eda) (w 0x15fc074839b0d4a 0x33dc686846f0b02 0x2c543d6407b89fe 0x235431a807b0117)) (q (w 0xe6e282860880f7 0x105e2e88d411c8d 0x1a2c18e842d0065 0x179c6ae86d50dae) (w 0x179e4bc86a8888f 0x11742f4862b0d15 0x44a38fcb2f0c13 0x22e402088dd1d86))) (q (q (w 0x25d44e987b11a1a 0x1aa43f287ef134a 0x1c7c462826711b2 0x9941be8897103e) (w 0x1c7e12c85cc8227 0x1d1e198820f12c5 0x303c173856508d6 0x1f944ba888310da)) (q (w 0xfec35a87f10dea 0x1e363f389891dde 0x22e44b88cc11189 0x1ad43c688dd0082) (w 0x39c131883b1dde 0x1c7c05d87e71312 0x99c46c82610d52 0x1c7e59785e91466))))) (q (q (q (q (w 0x25de35489771a69 0x44c38f827f0065 0x44e59788970bd2 0x2cbc1c585e91665) (w 0x1f12089c8970226 0x2a6415382df1d66 0x75e11781e103ae 0x18ac44b89470225)) (q (w 0x75c3c64113965e 0x169c131883b03af 0x1f944ba80310b52 0x22e20f0c8d90d52) (w 0xe3c0eb427f95f6 0x171c2e2883b0302 0x25d448c81e11a22 0xc446e86a90fca))) (q (q (w 0x75e44188d9165e 0x258a0f0c72312c5 0x5ec2e6426984d2 0xfec3a3438f8bd6) (w 0x220c777846b0d6a 0x1fc437a87e71312 0x3a435a83328e3f 0x274c37a84a91dde)) (q (w 0x1f943f8855f1312 0x20ec522871f0fce 0x1b5238fc88308de 0x1c7c1c787478866) (w 0xcc209844711b2 0xc2c18e831b062a 0x10445c86d705be 0x111e0898b2f0c56)))) (q (q (q (w 0x2b041c8826703ad 0x17ac688838f0b4e 0x44c1cc8b2f0c56 0x26744b141d7888e) (w 0x1c7e1fd846f0a16 0x22a40078fc5103d 0xe042c589b3074a 0x207a3c6c9750bca)) (q (w 0x22a47e287c593fe 0x258c6d280cb019e 0xfec38f88b90f1a 0x1dfc3f3898902e2) (w 0x24643f787270fda 0x1c7e52287e512ea 0x9fa319c63311a9 0x9fe4e983810f1a))) (q (q (w 0x1c7c4b182b91f31 0x25d448c85e50c66 0x1f943f6877f04fe 0x1bfa13fc171148a) (w 0x8540fd818f001e 0xbbc19a846b0d9a 0x1bd448c827f041e 0x1fc42be86f112ea)) (q (w 0x29140b887ed0fca 0x20ec13388d90bca 0x44c319888303ae 0x44e130844711ba) (w 0x43c40f807517b1 0x9c167834304e2 0x1a9c3f78727017a 0x21c409680b283af)))))) (q (q (q (q (q (w 0x2a4c5f4866d103e 0x1fb43bf82271682 0x2cbc35387e512ea 0x116c0eb89630aca) (w 0x18ac0b88ac51e86 0x20ec08988550c66 0x89c0f685e9112e 0x174435387e512ea)) (q (w 0x1a9a059cb2f0bd6 0x75e46284ff173a 0x162422d82d10685 0x22e42a3843703ae) (w 0x18ac02086db1e86 0x75e59782270ba2 0x2ce0eb80b311b9 0x15644b18c3110d9))) (q (q (w 0x75e4cf86cf0c66 0x258c15a87571c91 0x267c436823719a2 0x1f944d289751246) (w 0xc0c18688dd0d4e 0x19e40f680b305be 0x44c42a85b10c66 0x2572059cb2f0ba2)) (q (w 0x1d5c4cf8ca9056a 0x269407389751246 0x1b1c35383290fca 0xa4a107c23705be) (w 0x57c4ae8b91056a 0x2ea44918b7102c6 0x8dc3f387e50eaa 0x183c26c41638c6a)))) (q (q (q (w 0xa4c14b80f70d6a 0x1db4491809f04a2 0x1f9c3f281630eaa 0x22e401984130d4e) (w 0x83c46e8041061e 0x21b411b82df0c66 0x2cc08988d510aa 0x174459785eb1076)) (q (w 0xcec217895881ef 0x11c0b1cec308aa 0xb7c36785470c56 0xc1401987e512ea) (w 0x1a9c07b87cf11ba 0x31942e88b2f0166 0x3dc3e788dd0d9e 0x1a9c3f2897505be))) (q (q (w 0x30c38340f78ba2 0xbec4b1850b1f32 0x237463287230d9e 0x44c42a86330db2) (w 0x1f944ba87e70eda 0x3dc2e880b30d4e 0x782107c4131172 0x1ea0f0c6331602)) (q (w 0x44c42a807b94f6 0x1a9c45c87e513a6 0x174459785e9112e 0x237210ac20f118a) (w 0x8542a3854d0db6 0x22e407b820f118a 0x85633788d4841f 0x1f1213fc2f90d9a))))) (q (q (q (q (w 0x3e6406480cd04e2 0x158413f89630a16 0x18cc2a386db11ba 0x1f944ba811310aa) (w 0x225c35387ef0e4e 0x2cbc2f5883b0bd2 0x39c45c80f70ba2 0xa5e059820f0066)) (q (w 0xd3c210860716f1 0x3e6406184d909ae 0x2a4c13482cf8a16 0x1f9c3b686330e46) (w 0x174435387e512ea 0x83c01980e71172 0x2312107c2970166 0x83c46e86d900f6))) (q (q (w 0x44c42a88b9052e 0x2cc35387e513a6 0x174459785e9112e 0x2b1c462407b81ee) (w 0x9c22783d50916 0x2ac75985a91f62 0xa8405a82fd0066 0x1c2c05e82bd122e)) (q (w 0x21b446a86350cda 0x2a4c3678b4105f6 0x11c07b89a50c66 0x10446e827f0c56) (w 0x1a9c3f2897500f6 0x174459785eb0166 0xca055c11310aa 0x2374315804702c6)))) (q (q (q (w 0x2cbc059807b0082 0x1d5a023c0ab0a8e 0x21b41798237056a 0x2ce02088dd06be) (w 0x39c059856512c5 0x3dc4d28633008e 0x1ec02088dd04fe 0x174435387e512ea)) (q (w 0x2354055811310aa 0x1a3c2038026808f 0x11cc11381b10f12 0x5c446e407b8066) (w 0x114c6a08d688157 0xc405588971c82 0x245c15080af00f6 0x11c4b38113057a))) (q (q (w 0x1ee020862b165e 0x2ac059c947112d 0x259c03d83030066 0x1043158b2f008e) (w 0x2154761875e80f7 0x32a40eb40ab91ba 0x1f9c3f289891246 0x8dc17988c50d52)) (q (w 0x3de089885510da 0x10403d80ab10d9 0x2cbc02389670226 0x253439e407b8c56) (w 0x10dc0458dde8157 0x1ec45c82270d1e 0x259c46280ab11ba 0x1ee597862b008e)))))))) (q (q (q (q (q (q (q (w 0x1ec01981710165 0x18ac4b380ab11ba 0x78203dc047165e 0x25d43d88ac7175e) (w 0x13fc3f287ef134a 0x44c42a86a90a9a 0x3dc182835e8117 0x1ec35487e512ea)) (q (w 0x22e04588b90afa 0x13fc21b8b9d0d51 0x351445c868b0a8e 0x18ac04588dd0082) (w 0x1ee03d8047165e 0x1ec46281390d15 0x11e0238b2f0c56 0x3bbc07b84ff0aed))) (q (q (w 0x25d43f389890afa 0x1ee02386a90fca 0x33dc2c0880309ad 0x75415c854908de) (w 0x10445c84ff0d76 0x1f9c3b689890c66 0x1fbc3d887e513a6 0xa1402388830d52)) (q (w 0x276446e407b80f6 0x1aa43f2897500f6 0x11c441811310aa 0x18cc48c896280f7) (w 0x11c4418edf133e 0x3b7c36682150226 0x22e2045c0470226 0x25f404540ab9f8a)))) (q (q (q (w 0x22c23586a88117 0x11c44181131dbe 0x1a3437a8cb48117 0x1a9c35d85d11002) (w 0x2ce23582b90a16 0x11545b4816b10d9 0x18ac346868b041a 0x1d409040f7965e)) (q (w 0x3bbc35a8dc70666 0x1f9c3f289891246 0x1ccc07b85d10d4e 0x21b43198d850dca) (w 0x10445c80b305ba 0x18ac5978883118a 0x1744269825c8167 0x1d543538eef0526))) (q (q (w 0x1d943a689a51312 0x10445c80b30ece 0xac40898855046e 0x22c46e82dd10da) (w 0x11c441807b118a 0x237416e886d05c2 0x220c03d88c50116 0x11e0898855008e)) (q (w 0x2cbc023804311b1 0x1ee7598f02808f 0x1daa045c6010d19 0x1c641ae40b39c36) (w 0x33401d805311aa 0x339c2348ce5120e 0x26244bd8ed11172 0x11c03f86a50fce))))) (q (q (q (q (w 0x44e03f8f4a81ef 0x3dc02088dd008e 0x4e659789f90112 0x642b685690e79) (w 0x2cbc35180470c56 0x1084167896282c7 0x1c8c63084d501e2 0x25d43ac86cb0d9e)) (q (w 0x3c623485050c66 0x12fc09d88dd123e 0x58c45c80f708ba 0x151c0448b2f0c56) (w 0x9ec72340f78272 0x19a07bc04701ee 0x89c01380330216 0x180400b868d0456))) (q (q (w 0x12d422d845d08aa 0x165c62d8e1a802f 0x12d4351827b002e 0x11c09680f71152) (w 0x22a00bc62b165e 0x11c3518b2f0c56 0x27e4059822b04f6 0x2cbc07b88a9002e)) (q (w 0x8b43158690802f 0x11c469408b965e 0x235433389ce8167 0x1fc35687ed0f7a) (w 0x3b44045845d112e 0x2cbc46e80b3008e 0x3de22e86948117 0x1c2a09ccfb7165d)))) (q (q (q (w 0x9c01980bd01ce 0x1a2c0e9845b08aa 0x89c5b0818f02ca 0x180409c820d0456) (w 0x18cc3158399001e 0x5c40f8b2f0d46 0x25d433886f11076 0x3b4446e80b30fca)) (q (w 0x391c35387ed0f7a 0x386c6a440bd808e 0x22a423387708273 0x235209dcb2f0272) (w 0x2cc31989631b9a 0x22e400c868a82c7 0x1a8c315856302d7 0x5c4078816a82e3))) (q (q (w 0x4e4454813b02c6 0x5c40f86a30c56 0x1f944ba86711076 0x1ef476888dd0166) (w 0x11c72386a70fda 0x22c05e889708ba 0x225c22e8c5b165e 0x2cbc315808b017a)) (q (w 0x3de11680f68117 0xcc0938cd50289 0x39120a2cc4b132a 0x1e742b78855046e) (w 0x22a467384690276 0x26240a2822b0272 0x117420b86a70fce 0x11c76886330c56)))))) (q (q (q (q (q (w 0x5c40f8b2f0656 0x4ee04580411172 0x63c0b3856f10a9 0x834116883b001e) (w 0x1fb43788b2f0116 0x5c40f88970d4a 0x4ee059813b0da2 0x22c09d8995035d)) (q (w 0x22e2045cb2f0c56 0x151c05980411516 0x4ec13780bc8277 0x1b4435287e513a6) (w 0x2f604588970166 0x165c77f812b166d 0x3c44548e1b0962 0x316c11380191172))) (q (q (w 0x1a8c46e86910d16 0x5c009808b0a8e 0x105c07b86a70fca 0x2cbc02380bd08ba) (w 0x2f422e89410c56 0x5e597862b0116 0xfc485828b1d21 0x16043ce84d701d2)) (q (w 0x1db423784a90812 0x274c3d886bb03aa 0x1f9c3f287ef1312 0x1aa4045c54909fe) (w 0x3b4431980411172 0x2f600b88c5008e 0x23140238f631625 0x5e00b80bd11ba)))) (q (q (q (w 0x5e00b827311b1 0x2f62a985490aed 0x3e42074cedf19f1 0x220c13b883b0132) (w 0x99c42a80b3002e 0x3de0318f9081e3 0x1ef40208f63139d 0x1a9423787ed1172)) (q (w 0x236403f80b31da2 0x5161cc804701e2 0x5ae2dd81fb0b6d 0xb7c15c811719b1) (w 0x157c36d89630e42 0x1f3409d824b007e 0x274c4b7816b14fe 0x1fb43f289070f7a))) (q (q (w 0x10445c86a50706 0x220c0598ed10c66 0x3c446c807f002e 0xfe0a28399008e) (w 0x11c078811311b1 0xfe01f88dd0732 0x22e44c182751fa5 0x13e428584b10b1e)) (q (w 0xae46d286bb1152 0x155c462845d0a8e 0x19cc3f3898915c6 0x18d435487e512ea) (w 0x220c31980b311aa 0xfc44b8b2f002e 0x107c0d585be81e3 0x242c4b18c6b0e8a))))) (q (q (q (q (w 0x2b8c54182f101e2 0x235476586351a0e 0x1f040238ed10c66 0x19cc3f687bd0fce) (w 0x220c35487e512ea 0x2bfa078c0b3002e 0x31a44b1411385e2 0x26243198dd30226)) (q (w 0x1f944ba86730fce 0x2cc00b88830d52 0x32c68183368277 0x220c31582b90d76) (w 0x1bd43f38989002e 0x231422e86a90fe2 0xfc44b8b2f0276 0x3b46818334828b))) (q (q (w 0x514338816305e2 0x18ac078883b1c8e 0x220c05980471da2 0x25d43f687bd002e) (w 0x1aa43f886f50fca 0x2cbc09d88c508ba 0x58a076c03f112e 0x22e441d893d1a16)) (q (w 0x174400c85f70ce2 0x26243de897501da 0x1aa43f387ed0fca 0x2cc0238ed1165e) (w 0x220c351803f112e 0x2c5c35d4019802e 0x220c15c850b01db 0x237402088b9002e)))) (q (q (q (w 0x18ac7cb40f18032 0x2cbc01f88970bee 0x16146e18c3a8277 0x1fbc3f887b10dea) (w 0x4743f486a90a96 0xfc3198b2f0cf2 0x13fc07880171106 0x6446e80411172)) (q (w 0x51413a881e828b 0x22a09dc13b118a 0x10445c8ed10c66 0x4ec747801911ba) (w 0x834348408b808e 0x53c42a8167031a 0x3e64155824704ca 0x391c41d80b30c56))) (q (q (w 0x4ec74787ed0de2 0xfc44b845d008e 0x1a4597808b118a 0x15c474286d682c7) (w 0x18ac0b184f90b1a 0x231401f889708ba 0x6446e8b2f0116 0x207c1cd88a90972)) (q (w 0xfc44b8b2f0cf2 0x6446e80411172 0x11c09d8e8f0fce 0x157c03984a88117) (w 0x39d4726416388de 0x7b45e28571029e 0xaac4b5816312c6 0x3b443198f991dde))))))) (q (q (q (q (q (q (w 0x10445c86a30166 0x2624723883b01e2 0x1fb43de86f10fce 0x4ec74787e513a6) (w 0x6446e8047002e 0x5ae0458145118a 0x7b44b5816312c5 0x5ac27c858d0ae2)) (q (w 0x514462845d0962 0x225c0598633165e 0x237402088b9007e 0x1f944e980f10032) (w 0x22c023813b1d1e 0x3cc1a4836a8117 0x242c00f872b0eea 0x1d04543879103aa))) (q (q (w 0x22a4282846919ce 0x1f9c4c4876d0116 0x3c409d8e471d1e 0x6446e80411172) (w 0x5c44180470c66 0x2f437b4019807e 0x99c68c8855118a 0xfc44b80171106)) (q (w 0x16c45c84690a0a 0x236459780470906 0x399444b40178032 0x6446c8b2f007e) (w 0x23647c880171152 0x184464840178032 0x6627f846f0b3a 0x220a01fc273110d)))) (q (q (q (w 0x9cc425408b84e6 0x3c64b2884c8167 0x37409dce591105 0xe0c50c879f0ea6) (w 0x225c4698855103e 0x12cc1ad84bd0982 0x99c16e886d0d8e 0xdf435785c4828b)) (q (w 0x1d442cc87111432 0x8dc03a82511ad6 0x5141338855103e 0x1b5c16f82dd10da) (w 0x1b1c25984c106b6 0x1b542a3871a828b 0x14fc0a1826704e6 0x5ae13c81e50082))) (q (q (w 0x34644698099112d 0x207c1398883136e 0x20ec133885504f2 0x375204cc14504ee) (w 0x9e440f886d033a 0x9dc41d826710aa 0x9cc441809911ae 0x26616e816b11b6)) (q (w 0x1d8a0a2c54711d5 0x26446e416b993e 0x63e22188e282e3 0x6762ea83830769) (w 0x6ae33185611525 0x27020d7ceaf025d 0x154c39a41b18be2 0x334c10e41d38a92))))) (q (q (q (q (w 0x31e20ebc93d0e12 0x3c0a0b9c03102e6 0x1041cb405f80be 0x23542f6843c83c3) (w 0x195446a41ed91ae 0x29f20fdc8d711a6 0x21a453e420f91da 0x22e404c88c509fe)) (q (w 0x7b444b839711ae 0x7b60f088d511b6 0x11cc0a182730e2d 0x192436a82670132) (w 0x24320f6c1ed072e 0x86c3b3824f1266 0x8762e581ae842b 0xf3439780a309b5))) (q (q (w 0x35c43d5424f8e06 0xe943a18a4a84bb 0x17142e3837d02ba 0x13450f42698bc6) (w 0x1ec404a83a70b72 0x47422187270de6 0x30a213fc00f0bc6 0x1a7c13f876914ce)) (q (w 0x7b410d800f04d2 0x9a646b844303f6 0xcc12c84330b99 0x1b5436b831b021a) (w 0x7b40fd827f872e 0x1ec4335876e852f 0x215c3ff83cf0796 0x24242a4862d1aee)))) (q (q (q (w 0x224c450865b0cb2 0x83a15ac89b1122 0x181c498420f8c5a 0x1ebc3b687d709aa) (w 0x23044808cab0f56 0x110c10d85e3041e 0x21144348d76841f 0x106c1078835106e)) (q (w 0x83e20d82b511aa 0x22340e9825d14b9 0x106c107888710f6 0x11cc0a18716841f) (w 0x97636a86d7021a 0x206c1348277106d 0x21fc449827904d3 0x2f041ad846f116e))) (q (q (w 0xad613983970082 0x474049839f0871 0x206c402862d1432 0x262445b88bd10a2) (w 0xb3e3fe87990e4a 0x1d42548cbd164d 0xb3c22b8853103a 0x1ff43ff87990f62)) (q (w 0x15468d42cf8082 0x1c2462981110476 0x1d4380890b0e32 0x13fc53e86f880ab) (w 0x1fcc16788c50a92 0xa5c12e82b50082 0x235c0fd8273072e 0x9a445b42f983da)))))) (q (q (q (q (q (w 0xa5c02087f305f2 0x9a615a8273072e 0x240441488bb031d 0x63e46788a110be) (w 0x29f413b820f1191 0x1fcc13482cf0836 0x7b40fd825d031e 0x9cc1cb8041052e)) (q (w 0x115a107c8d7056a 0x220442588150f52 0x63c3f9820f10fe 0xe5c14b825d0082) (w 0x63e15a827311ae 0x52434f8fdb1e05 0x26c2e685c51666 0x129c26b806f06fa))) (q (q (w 0x1eac3cc876d0952 0x152427f8cab0f5a 0x7b415a818f1172 0x235c0fd83970082) (w 0x1e645c084a68293 0x16743fe823b0472 0x63e2a48ae70032 0x226c42688930c5a)) (q (w 0xa5c02085b10292 0xad446b81fb072e 0xa5c12e88db118a 0x1b5a0a4c273072e) (w 0xde2107c6d50646 0x1c5c1e0853d190e 0x16a40c2827d032a 0x72c71f8097085a)))) (q (q (q (w 0x43423980310866 0x1b5435886d7096e 0x7ec0a488db072e 0x7ec0f6827f03da) (w 0xc7407d8032812f 0x7ec0f686d70636 0x3ee5e088dd0292 0x95c5d08b691021)) (q (w 0x1ff4400874d0dea 0xcac4368f530562 0x253c53e41958436 0x88642c82211022) (w 0xc401684731c41 0x18b40c7881a84bb 0x852134c6f90dee 0x229416f865b164e))) (q (q (w 0x1b7445e881b100a 0x9a42a384270a92 0x2bd41ad85b10442 0x61450d42158082) (w 0x1d43fe87fb0f32 0x2324429881d14fa 0x2bd40ca825d042a 0x7ec5e081ed06b6)) (q (w 0x25c46b81490732 0x85607d83970082 0x6b44a5823b049d 0xdf425741ad88de) (w 0xb7c36e85470786 0x1bd44998c71035a 0x20043a687990eb2 0x11bc03a87fd0fee))))) (q (q (q (q (w 0x207432d865914fa 0x1044648853116e 0x2c9c3d88cba835b 0x22f453e87fd0ffe) (w 0x10403a811d01b6 0x8e4509890e849f 0x641e786f50476 0x11bc2a4859d1002)) (q (w 0x196c32c862d14fa 0x10412788231036 0x65414281ad0442 0x25c0a481fb03da) (w 0x2e8200cc8d70436 0x1d3437a8055056e 0x1563fe88010e4a 0xbac5098b270ecd))) (q (q (w 0x1ae415b890b0e12 0x214440d880500aa 0x86c27f85150a26 0x645a8865b0cb2) (w 0x120c25b8efb118a 0x235c0f68013042a 0x25c359814903f6 0x6607d83970082)) (q (w 0x640fd8bbf0291 0x11bc0c740199076 0x21fa02ac3990b62 0x15401f40fb84e6) (w 0x5240fd80fb0166 0x1f1c0f080970032 0x9cc440403f8032 0x25c00c8b2f007e)))) (q (q (q (w 0x665e0817104ee 0xfe0398071121d 0x156018802d0af5 0x171a039ce890541) (w 0x25e15088430412 0x13140e089350fd5 0x3ee08280048167 0x216a0a4c2490931)) (q (w 0x5c6412888901ba 0x63e46e805b18c9 0x17cc342841509a9 0x28f429f85050bae) (w 0xd5c45c88d31076 0x1db43eb88db1b4a 0x1b2c403880b1312 0x22a40c788d71826))) (q (q (w 0xe6446e805b1106 0x21520c7c57d04e6 0x1e64632881f0942 0x63e4f2818e832b) (w 0x220c46280f710a9 0x99c0c7827311ba 0x324066809481ef 0x2d42b68a0c812b)) (q (w 0xf9478140c98a3a 0x24fc07180df0152 0x37e7d786bc8153 0x37e06f8e4f0a75) (w 0x1a1a0c7c54f0cd5 0x3b5a0d6c6a512e6 0x15fa08cc11900e2 0x3e620f0c43b0a96))))))))) (q (q (q (q (q (q (q (q (w 0x72c19141ed8562 0x8563c08a448413 0x9a110c36f092d 0x1d1c107424f8016) (w 0x139a107c5a50b8a 0x1f8212ec56b025e 0x16942e28e0115fa 0xbc039884284d3)) (q (w 0xf6c013427d805a 0x7040dc80b1014e 0x207c50c8854814f 0x1a4c10186d68163) (w 0x8e4361427f8bd2 0xad62ef8a28852f 0x1e42096c12d12ad 0x1aaa167c46909f6))) (q (q (w 0x1652175c6a3027e 0x118a17cc5f10b4a 0x10c420142fb8082 0x11fc355430d8c52) (w 0x11c6ec431d8706 0x74e0e98880808f 0x23e462808f1105 0x952031c0631189)) (q (w 0x1d440f432380ea 0x235c01088da8653 0x6de0db80268677 0x12aa031c0631105) (w 0x274c3f687bd0496 0x11f4236424b8fca 0x1a643f2892300ee 0x61e0c387d28687)))) (q (q (q (w 0x23e42a48041117d 0x704211434f919a 0xd7e3308bea86bb 0xf7408180a9004d) (w 0x2a605a82a318f6 0x2d4154814b0175 0x11dc017820b021a 0x3e4c0548bfa8177)) (q (w 0x2ec23b810d0216 0x237404788548153 0x11dc59e8f030492 0x10405d83130212) (w 0x3247dd8c7b060a 0x1ada054c0b50152 0x391c53840bb802e 0x52e58b80ba8193))) (q (q (w 0x7a4651420b89f2 0x2fec71e81b91646 0x11dc52d83e50b56 0xd8427b42498152) (w 0x241248177021a 0x11dc01680b50152 0x5de03a80908153 0x6862e881a11755)) (q (w 0x2892124cd5b1a3d 0x1f5c3de868103de 0x61c7bf41ef8cba 0x202c6208d5903ee) (w 0x61e2cd865d03de 0x1b920f7c5d313e1 0x1adc06881c907da 0x2d2c4ed89bb0d72))))) (q (q (q (q (w 0x26b407c890d0cba 0x1f0a0c3c5d3030e 0x7bc51d818713de 0x10745a541878ba6) (w 0x201c3dd87c10b6e 0x19743e886cb1012 0x61e2e981870b36 0x1a8c41d81311115)) (q (w 0x7de25c849e83df 0x289a152c2a51189 0x1eb42ef89cb052a 0x1c2422243618faa) (w 0x20e42f188ca86d7 0x36c2bb4379912a 0x18e462888300c6 0x2dfa1b1c5a706c5))) (q (q (w 0x123c42a439f8082 0x137a1d3c8b9074b 0x123420843b5804a 0x46c08a80608787) (w 0x4660b1811880c3 0x1e646c78d0110fd 0xe4a1eac0750e9a 0x31c09143db8e9a)) (q (w 0x11ca049c0930e12 0x2aca063c031005a 0x198c48641238406 0x17a413f8e828407) (w 0xadc6e18b18880f 0xe3422983c48813 0x104e34f8498878b 0x20ca0cec65d0339)))) (q (q (q (w 0x225a20ac8171452 0x248c54044179b62 0x10763f387e508ea 0x2fea1cfc39f1d8d) (w 0x36441ee8a391cda 0x8140dd44218046 0x24f4391890c8377 0x108e0a188da840b)) (q (w 0x215411b83d5103d 0xcac13c825d1012 0x8400c88dd10da 0x99c04c83b900fa) (w 0x9e4045842303ca 0x1ed472e41e591b6 0xf567a788dc84bb 0x109e4268dbd10f5))) (q (q (w 0x10b600c8a730175 0x30601c80c10145 0x207a1d0c3a111ad 0x2314287885500c6) (w 0x10be139827904ce 0x3da21cc5c11105 0x120c217809904ee 0x3de2178d190d66)) (q (w 0x81426b872d0145 0x15744ba8759133a 0x188c6fd86908147 0x2640ca88dc8877) (w 0x31947a74195885e 0x9e446e81951012 0x264100848300b6 0x6561398267085e)))))) (q (q (q (q (q (w 0x8063fb89751a69 0x15743ec896d1f81 0x65446b443d88d2 0x381c2108268888b) (w 0x252c40742698bde 0x3754367854704d2 0x11c43a58765100e 0x65407b86b311ba)) (q (w 0x2642b9805b088a 0x4bc4368237085e 0x9a642a88830906 0x5c5e08df91105) (w 0x2374097886d04d2 0x10bc04c81950906 0x3024194875a84d3 0x237413488b910aa))) (q (q (w 0x942134c42f0132 0x9e41344037806e 0x280c1d0425184ce 0x9cc1284269802e) (w 0xca616f8cf884a3 0x10f21d0c2190be5 0x10bc04c88dd04e6 0x16c45c819501ee)) (q (w 0x3812210c2670906 0x16945e080170402 0x23740ca82510842 0x9a2100c42f0132) (w 0x4bc13b886d04e6 0x16945e082011172 0x26446e84830842 0x9440ca80f7085e)))) (q (q (q (w 0x35457e40f784f2 0x207c1c9885481ab 0x80607b88a8832b 0x1352128c76117f9) (w 0x34fa134c3cb0a06 0x10cc555442183aa 0xe3e36a86d7071e 0x10c431282990d7d)) (q (w 0xc5c019863d0daa 0x3c8c36a43178632 0x26243b68d9e885f 0x3a9221ec6970b32) (w 0x15fc35b86bb17c6 0x1eb43fe8809158e 0x2f0c32d890c888b 0x113e2088f1a888f))) (q (q (w 0x1c2a22bc10b0fc5 0x1aa43f2899d0af2 0x106455b8c7688b7 0x274c3f687d71786) (w 0x33415d44198fca 0x312438481ea88c7 0x10444c8844e83d7 0x92e12586aa88db)) (q (w 0x16841f6841f0df9 0x93a1f6c6150c2e 0x29c01983d707c2 0x2742053c1bf0372) (w 0x2e7c6838ae301f2 0x176c6e6859b0ce2 0x265c0368ce8849f 0x197c32643e184ca))))) (q (q (q (q (w 0xdfc1c18c37095a 0x884227441f93a6 0x117420342218822 0x113e0378acc880f) (w 0x56a238c2d3163d 0x11f615e824704de 0x378435f8e73157d 0x1b5a161c2c3060e)) (q (w 0x16d42554317862e 0x6462f0819088ff 0x17ea01bc03b006d 0x2fe4485403b9b82) (w 0x16b46e5448b958e 0x123e0ae8d22891b 0x2faa253c2fd18d9 0x80446d44a98cb6))) (q (q (w 0x12be5838026895b 0x340225ec1430959 0x20ea260c7fd0f32 0xcee19d88d30bae) (w 0x52620884bb0291 0x1272269c1b9054d 0xa9c6ad840107fe 0x38cc6ad43ff8c3e)) (q (w 0x349226cc2a70c4a 0xffc26c81b90532 0x2cec59e86a11f16 0xffe259858e8533) (w 0x10443f582c70165 0x52214cc2990d3e 0x104404284bb0816 0xc3436a870e858f)))) (q (q (q (w 0x2cec2d682670806 0xa6414f8b3d08ee 0x1db440387608817 0x10a41ff8b7309ba) (w 0x26c4b0830d0792 0x11942d68b3b053e 0x25fc06c80d31172 0x11dc46e829901f6)) (q (w 0x3ee59e840b060e 0xf9c1a984010939 0x38cc71b8026861b 0x1f2414d830d0c4a) (w 0x104475980450016 0xa6414f8b3b01f6 0x127425b82448537 0x1892205c41306a7))) (q (q (w 0x2642a183d71c66 0x2c759829b0e1e 0x1f2413382730816 0x3ec2088b3b008a) (w 0x37e06f8299053e 0x3ee06f8a05004d 0x2d9c20883530931 0x34e407d429981be)) (q (w 0x189207dc0df0532 0xa6407d840f0802 0x2cec02282a881f7 0x3ee06f8b6701f6) (w 0xcc21886d31d81 0x6e40548a2f1c7a 0xa746924299837e 0x2d9c59d81b9008a))))))) (q (q (q (q (q (q (w 0x3c0a14dc0fb01be 0xbc7c58411058e 0x9c2088b3b04ce 0x6e414d82a301c6) (w 0xbe06f8b6701f6 0x38e06f8b670379 0x1b7446e84c10d75 0x38c781806f08f6)) (q (w 0x2afc70d88db005e 0xa6445c81b909f2 0x2d9c2088b3b01f6 0x37c14d82a30556) (w 0x2154604875a805f 0x1b7448b88dd04ce 0xa6c03780850216 0x99c59d802f0292))) (q (q (w 0x2d9c07d82991172 0x3e2c781402f81be 0x2cec14d8411005e 0x225a017c0df16ce) (w 0xbc25640df9956 0x1394407402f8286 0x3ee272881481c7 0x5c4d78797074d)) (q (w 0x22e446d826704f2 0x23140a1802f0082 0x201c00b89ae8217 0x2374017854d1e8a) (w 0x42c46d82670086 0x2c8452041498286 0x20e41bc862d05da 0x6f646488cb1102)))) (q (q (q (w 0x172c2d3808500f5 0x11dc05481af1d62 0x24bc0de81491172 0x42c46e80430032) (w 0x12f413c802f10aa 0x50c46d826704ee 0x26447d407b84e6 0x43c1ff408580f6)) (q (w 0x28f43418335086e 0x202c3eb80190153 0x10b427c880d0dea 0x2147a2827705da) (w 0x26446e826710aa 0x12f403d82731276 0x235c0a188db005e 0x42e25e807b1276))) (q (q (w 0x171c01981bb1941 0x42c02a82090396 0xaac11085a91106 0x17b421686b909f2) (w 0x133413b84b311b6 0x2147a288071312 0x24ec04c88dd04ce 0x50c25e807b04e6)) (q (w 0x8c6e2410b805e 0x41c7988d3d000a 0x268425982770546 0x26425e827300aa) (w 0x104a02ac26700f6 0x1ec25980550b96 0x262446d892d097a 0x23741338f45100e))))) (q (q (q (q (w 0x1ec139893b0132 0x1560178143097a 0x15440686f50151 0xbb408584cd09f2) (w 0x202c3eb8a751106 0x9cc00c80851e8a 0x50c46d84bd1276 0x26446e802f04ee)) (q (w 0x235c133885500f6 0x15625e807b1276 0x15445c821d18a1 0x236c03d84b3002e) (w 0x15625e802f0286 0x23a03dc5d10d61 0xcac13c807b0966 0x1c0203dc26710aa))) (q (q (w 0x14241e78b87052e 0x22944568eb9067a 0xadc03d812f1b4e 0xbc35b86b901a2) (w 0x215417686c700aa 0x201c4c480f704ce 0xbc7b186cc80f7 0x8d2042c6c700aa)) (q (w 0x21403d805504ee 0xcac133885505da 0xbc00b407b805e 0x20ea03dc42300f6) (w 0x1ee440f88b10502 0x2cb446b89af00c6 0x215446a8017118a 0x50c46d802f04ce)))) (q (q (q (w 0x26402088b90656 0x343a031c07b11ba 0x231444b89af0f2e 0x8473288db002e) (w 0x10445c802f00c6 0x12f403d88dd0132 0xbe045805511a6 0x1d9a02ac4b314ed)) (q (w 0x20ec6ea881f07b6 0x21b40f288dd1106 0xbc133885504f2 0x18e13b88d70132) (w 0x8dc69d8bb9172d 0x1ee017886d10aa 0x2b3c2a385f918c9 0x15cc03d874d1012))) (q (q (w 0x154358826704f2 0x237425980631276 0x156017886d0132 0x15602a820103c9) (w 0x10c46d4063918a 0xbc47540438042 0x9e41338063017a 0x1f5c20a8cec810b)) (q (w 0x201c4058a031312 0x6446d8ee1125e 0x21b413b807d1df6 0x10446e8063005e) (w 0x21423b894300aa 0x128440f40438086 0x12b4707807c810b 0xbc47e407d8086)))))) (q (q (q (q (q (w 0x10c13c853f017a 0x1912021c07d00c6 0x154017886d04da 0xa5203ec8db01ee) (w 0x296403d408b8236 0xe7c46e802f0ae6 0x3e0c40a407b80aa 0x1e643b980e309ca)) (q (w 0x18c017886d0e9a 0x22e427f8f3910aa 0xbc46d807b0082 0x9dc490807b80c6) (w 0x266133804304f2 0x2024054c74d1551 0x15cc2a686cf0892 0x22e4031805511ba))) (q (q (w 0x160202ac02f10da 0x21b405487ad0872 0x2a603184fb005e 0x20847c4825d1491) (w 0x2a4442883d11c2 0x18c27d802f10da 0x22e401080550266 0x99c13b805b00fa)) (q (w 0x22a4021809904f2 0xcec52f40558132 0x3b4435980210032 0x25243a787bd00f6) (w 0x215411b80550086 0xbc766802f10da 0x234c13382771076 0x6613982790086)))) (q (q (q (w 0x8600c82751c99 0xbe31180a70c41 0x1a3a021c01911b1 0x236a02ac7cf1532) (w 0x135202dc8c515ce 0x11bc1a788f716da 0x18e00c80411172 0x11a447887411165)) (q (w 0x26243b6886d09aa 0x22e420d86a50fce 0x15246e8407b8082 0x2154613883a80fb) (w 0xe0c125409990da 0x219407889f2814f 0x274c4b540a7814e 0x1a6435287e5083a))) (q (q (w 0x11bc05340a98da2 0x236442a86d10152 0x29e00c80411172 0x2a644181ed11b5) (w 0x4a42b88b0b1d09 0x117425f85970b1a 0x11740a2858c817b 0x141410f40e38082)) (q (w 0x1aac3f2892317b6 0x4ec05e80e30962 0x10445c80a909f2 0x327c4a981db014e) (w 0x21b40b58e5905be 0x18ea054cc9f12a6 0x2154441862b041a 0x1a2c34988db10da))))) (q (q (q (q (w 0x29c22e80a90ba2 0xb7c64f895303b6 0x6446c816b1cb2 0x18a41ac8402814f) (w 0x15c44dc82071a46 0x1042d286d5021a 0x39640b5837111a6 0x29e36b82dd014e)) (q (w 0x1b543c78e7108e5 0xa2c3ce40a9814e 0x135c4c4843d12e2 0x1f9c46d80bd8eda) (w 0x38e02088b90d4a 0x391c2bf822d1d01 0x2f407187ab0ba2 0x2a402088b909fe))) (q (q (w 0x29c02088db16fe 0x21b402088b908de 0x1f3c05388c51106 0x100470940bd9106) (w 0x1afc6a58c890dae 0x38e31e83171d3a 0x6407180bd11b1 0x1be0378b76817b)) (q (w 0x1f9c4c48b2d0d6d 0x38c02088db0d52 0x3c602180a70c56 0x348a07bc2751c8d) (w 0x29542d289f5189a 0x1ca43a0410781e2 0x23dc43a8b6d00c6 0x2402085c0190082)))) (q (q (q (w 0x131420d807b00fa 0x42c35287e71312 0x9470489df0ba2 0x22e40838bcb028e) (w 0x29c05e832b0082 0xf242d2862301c6 0x171203dc0f114aa 0x2cb47cc40d581aa)) (q (w 0x348c0c289bf0556 0x3542e885eb189a 0xbc6538a550082 0x3c403d848d0b4a) (w 0x64c02a4107814e 0x254c70487b707fa 0x1df44fa85e916ae 0x329c52a85a50082))) (q (q (w 0x236a02ac0f100f6 0x41e02a80e3020e 0x2db403187290d75 0x26fc155810711ee) (w 0x31342f58d23030a 0x29c020805501aa 0x329c52a83c901c6 0x1ec24685a5005e)) (q (w 0x204a02ac01901e2 0x391c3f4882903da 0x12746b3837480c7 0xc340ad83d7076a) (w 0x188c312869f0b5a 0x1a4132802105fa 0x374403e80628043 0x391c35287e71312)))))))) (q (q (q (q (q (q (w 0x129c12340638656 0x18c2468f190506 0x22e47cc82ab0042 0x64723832b0082) (w 0x2cb446d402191b6 0x2364020802100c7 0x98c42e40218032 0x2db413a882701b6)) (q (w 0x1ee00c88cd11ee 0x1f646285491c2d 0x322c48882e904a9 0x18c03e40db870a) (w 0x3c402a802100f6 0x22e405380e3017a 0x3c401082750082 0x29c07180bd00aa))) (q (q (w 0x1fa41ce40219676 0x236c45488c516fe 0x10420d88b90cf2 0x38c05e802111b2) (w 0x23fa010c019014e 0x6430040418032 0x18e00c85fc80ab 0x132203dc0190c05)) (q (w 0x64265407d8032 0x2f600c88f6814f 0x2332071c019098d 0x6414140f18032) (w 0x42e00c83b0820f 0x3e9a086c0191b0d 0x64098410f8032 0x4c600c8450825f)))) (q (q (q (w 0x1e52080c0190201 0x643df41338032 0x6600c813e8277 0x4742c18d05066d) (w 0x2f430688e4827f 0x13dc45c40bd91e6 0x51627988b88287 0x2372078ce9501e1)) (q (w 0x12d403341478042 0x52616984e280cf 0xf120b9c02d02e5 0x940ec41938bd2) (w 0x6f63ed827c835f 0x2eca0e5c5e50429 0x11a413441d98bca 0x316062804283b7))) (q (q (w 0x3c5a0f2c6a90085 0x10409840f181e2 0x7b628285d88263 0xa2047c08f11b9) (w 0x19e402040298a0a 0x81e23b88b88403 0x22e2106c93f1171 0xf9445c421587ba)) (q (w 0x87e1f188b8843b 0x22e2116c51d1171 0x148445c424b8a3e 0x97629188b884ab) (w 0x22e2133c5691171 0x14ac45c42698ada 0x9ce1ec88b884db 0x22e213bc5271171))))) (q (q (q (q (w 0x2d445c427989da 0x2be05788b8816b 0x22e213ec4e91171 0x14b445c428189d6) (w 0xa5629488b88507 0x22e214cc5251171 0x3acc45c429b87be 0xa7e5f288b8853b)) (q (w 0x22e2154c4f11171 0x13d445c42c789de 0xc3626683e685d3 0x1a18bc4cd0901) (w 0x13340024007899a 0x61e3168186800b 0x88a017c48d005d 0x154c02e4025804a))) (q (q (w 0x4a412e858e80bb 0x1a041fa86848447 0x1f9c4bd83f28677 0x1e41a1433d8d4a) (w 0x318401c80028687 0x1db451b8a3f03b6 0xe62d185a112f6 0x16120edcbd50e39)) (q (w 0x140460a408b8116 0x1a9428286e0869f 0x186414784da86a7 0x1f043b6869b0d32) (w 0x110c0458c74851f 0x19dc0fe867a8117 0x34341c080ad19ba 0x274c3f687d70d8e)))) (q (q (q (w 0x2e9c3f886f50fca 0x13e422182430aa2 0x1ec44e5811514d2 0x2b62ef86ad0fde) (w 0x18bc08d817f00c1 0x13f41a740618c62 0xd8432c82b482ff 0xc32121c4430486)) (q (w 0x18a400486430862 0x6160dd81850c46 0xad644181ef0085 0xcfe7ab8cfd067d) (w 0xcfe19f801711b5 0xe3c21783f1045d 0x20ec0cd88c4869f 0x2aac64f82df1106))) (q (q (w 0x98c36b80430616 0x2aac18d834f11ae 0x18ac19f86d70616 0x21042f2889c8337) (w 0x1ab4021417d82fa 0x18bc1c381188617 0x234c40f8c9d0c62 0x10476881fb11aa)) (q (w 0x1ec46868cf70a92 0x1f943f787bd13a6 0x235c132830b0fda 0x10477d83bf118a) (w 0x4660cd862b0aa2 0x2a9c5528f950551 0xb1c7af82e88617 0x91c13182fc8637)))))) (q (q (q (q (q (w 0xb246b0899700da 0xa9c68f87a0867f 0x9b61368026869f 0x11121acc3c9058d) (w 0x18bc48543618a9a 0xa0c13643718c62 0xa0e30d8d0684db 0x16421bac20d058d)) (q (w 0x9546e743798256 0x11541338592870f 0x9a40938132871f 0x1160038044824f) (w 0xe76125825d004d 0xa0e3fe88090505 0x9521cfc29d0551 0xdd21d3c4f91972))) (q (q (w 0x3b0c51d437584aa 0x1dda1d8c7e512ea 0x1c8c4a883891786 0xb1a1c4c46f1a6a) (w 0xf1610f83b584ce 0xb1a1ebc39d041a 0x54c3d3820d073a 0x87c31043d981aa)) (q (w 0x16410e82e887b7 0x2bc3f580e5041a 0x162c562890c80b3 0x85401343dd92ea) (w 0xf8e310818907bf 0xf6a1efc3df0c41 0x80c36543db8b4a 0x80a1f2cd991602)))) (q (q (q (w 0x87c4bf42038cca 0xfc610a862087cf 0xffe2d5829d054d 0x100610e85ab0c41) (w 0x2bc2008b5d0539 0xcc05a82a28807 0xaf41ed8ca712fe 0xbe01789168817)) (q (w 0xc3220ac2150c4d 0x245ae89610046 0x10c463e85928047 0x25840e080d30582) (w 0xb1a160c45516ba 0x45c60a441b843e 0x3e607c8da8822f 0x43c731840d17cd))) (q (q (w 0x81c13b86691ace 0x2554164831a883b 0xdcc0fb44238d82 0x1ec43b815a83ef) (w 0x10be59d8efc885b 0xc6a218c0d514a9 0x5540834437842a 0xd5469b443d848e)) (q (w 0x4ee09d849906ab 0x4ea0fbc06903ed 0x33e446e413b814e 0xbb4620444592ea) (w 0x11462ae8f448893 0x127a0b8c17110e5 0x1a425a866906aa 0xed614d83b486ab))))) (q (q (w 0x1c0168b050379 0x21ca016c00918e6 0x33e46078f471a26 0x344c44444558aba) (w 0x237422ac455110e 0x40435687e512ea 0x91c0ac810688cb 0xb641db885288ef)) (q (w 0x235a16cc8d11102 0x220c44b88c50b72 0x1ab43f787b1103e 0x40429884f90086) (w 0x2afa23dc6c10e26 0x1b0423d80691c72 0x8f7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2804229396314603143186),(2,734173611150237787),(3,878288799226093659),(5,873801142919995547),(11,15704498285),(12,16107503721),(14,1581110),(15,224855228514332),(16,17114734827),(17,8892389102702684299355),(18,139102986281108),(20,31608652914097814383393942218866687913352927346709),(21,222656339492894),(22,628945177445739878217407496283),(23,8707921672961107935419),(26,13020446739),(27,1396149973036474387),(28,1032474335182560556139399520328),(29,14021110831814080569376),(31,2877989338365145849879),(32,16108011625),(33,120),(34,5977456734395329323099),(35,1053969314787303516),(36,65304815943805186527111479621243355164),(37,534980379480186996798988027483727778504734),(39,954852741670437013),(40,4464526443738176921625),(42,128108541313192),(43,572019281996030025),(44,581898316321025566623774482522),(45,1711506411899158619),(46,13909417057455664963648),(47,7748506298356700758166),(48,500914421664109477556881665654933736923166),(49,131957033582760),(51,8301994186211859808392),(54,116558635663509),(55,188026622558299),(57,927844889882189994),(59,13909390027611965939753),(61,131957033337000),(62,119311240331416),(63,126457259958377),(64,873798943896756375),(65,89620802109591),(66,1540314641753350199),(67,12215083159),(69,58488486265905433714597069736085364801),(70,837765199813763220),(71,1144037463540564023),(72,4464440851152175808532),(73,46524927156931996750862679512465973256),(74,1261041432714747912),(75,5152306513329557579990801675894954),(76,11437819095297446174782),(81,68623971376224419017267878135045783570),(82,66526762410054),(83,123159866572952),(84,1148550411903099073),(85,123709353566298),(86,42374274114889562894061412621824368705),(87,102814874558554),(88,1540331138320056390),(89,8670987645269813985434),(90,102815008776282),(91,8265006138417130242111),(92,8265096213708481208441),(93,208922913775708),(94,9298240003512543969374),(95,1270046982970499095),(96,1270046982769172501),(98,8855301948775836131432),(99,15034212527),(100,8486258947371389780060),(105,1058448727709327517),(106,1044962122311229640),(107,309508586679025420711510655004),(109,51509674117994773157218118960318431250),(110,1396151622572630041),(111,12987408609945915719771),(113,123159866671256),(116,1720480622986649691),(117,1396146124410331167),(118,68727597662268),(120,886437612311621332146138185824),(121,7018411948854286449054533474811925),(123,126454105841769),(124,188021991792671),(125,103370241811375574686892087),(126,100616455331999),(128,16107765865),(129,1058450378587398298),(131,105565331456152),(133,8855477611153885298854),(134,1080990919330169030),(135,8265132254051983491268),(137,1720444883153985567),(139,279798025736176287515989491737),(140,1148549862079783021),(143,58488323967010291819139297937610440727),(144,10625756950164750401559),(145,72846340929951188659986607),(146,1085496715363328169),(147,596755109130428877059203989594),(150,8892344074403931758745),(151,11275214953),(152,1080990368633765910),(153,72846082666534654857969816),(154,4543804502870746586786549281783956),(156,8892344075504248758444),(157,71637119944420829913350292),(159,58492522782367901060939880441928187929),(160,819750800968704165),(161,999914579554418778),(162,999920077112557658),(163,16175161470),(164,16980222145),(165,128651250049116),(166,8523413669039429681315),(169,127558852354211),(176,446469076701820559730231677749914520240153),(177,188022595510297),(180,13208377720715449065507),(181,17114603703),(182,13208350699117684908079),(184,93700606322082536876081264),(185,8338770590665645785251),(187,4464440858849830969364),(190,1080973873006977129),(191,279803768761125865046071975966),(194,5132031529854873621822080963371099),(195,4686036011203685081191),(196,1085496717980688557),(197,9298167936026592124982),(199,12986944727088863125535),(200,89464975272481545563439112),(201,8892371093803075444872),(202,1396215950244569147),(203,1499160),(205,140203236188269),(206,4686017992406457892937),(207,1085496716369977517),(208,60452785013859408625475689),(209,7600927858111322349730),(213,4686017992406524977231),(214,4464621031976212234288),(215,102815948292244),(216,1040455772226904233),(217,130306960367764),(219,1058458074095050908),(221,100067035119783),(222,1144017671995867295),(229,4464472393944639283225),(231,13577312605488242360365),(233,123158187991104),(235,117582129842010983993188398),(236,89464975092337560468635673),(237,6936816840148504151090869521547285),(239,11806353092075317338139),(240,12987016787981905911887),(242,376),(245,7748821341412801958693169382514718),(246,7018530801072249300242270936801299),(247,6198651006448090726460),(249,10920972448372451778568),(250,115461271264297046370148446),(251,990909029768831129),(253,131957100691567),(256,15435964521),(257,1765480880501809182),(258,118488824206714809048744001),(259,14295916634),(260,1044962122311393471),(261,128657692532857),(262,14161297498),(263,140203505025255),(264,111225861386504544165683241),(266,129206375243866),(270,129206240960602),(271,129206509461594),(272,990910679573143714),(273,68010268680583497376800858),(274,864793391426117740),(278,123709890928730),(280,8855495625549710475432),(281,112162736734356),(282,70730646814520908402647144),(289,4683657445824024747046153008232773483569422401),(290,129206039650474),(292,112162736824474),(293,123709890863194),(294,871612549930666696256699121741),(295,7748766872050925800996781045530665),(296,945855710333050368701760528478),(298,139103322218586),(299,93700016026272178170429536),(301,115460902284347135278964798),(302,123709890469978),(307,123710025097306),(308,123710024704090),(309,93700606295058735390244902),(310,139103053381722),(313,112713566543962),(315,139103053717594),(316,116012101099610),(318,122609707737178),(319,9408924972109620912303),(320,122609170866266),(321,69787045954245099477025600059384274988),(327,1032474637709154357225894404147),(330,121510330343514),(331,218257487749171),(332,121510330736730),(333,113813078171738),(334,873801142919979098),(335,873787398823305306),(338,12987516717777248026689),(340,999920077649428570),(346,864783495015678012),(349,2804193363119000879132),(352,72846451614919779830685859),(353,1148557007496159419),(355,999920077649821786),(357,139104060448955),(359,544988887333380116),(360,13691789501),(362,139103993340097),(363,67706930267882241437532180),(364,5152311464787409479628646175801440),(366,17114603707),(372,990907380299677786),(373,206724293525625),(380,1058472919515340958),(381,77078356133926475384127681),(382,11476992165),(383,34156250045203587925491742),(384,869298094726373530),(388,11437819078797657825318),(389,579422437054183623254145671258),(390,927853687049044059),(395,116562393849947),(397,8117513259417108389978),(398,4464580496828706250793),(400,103370979861329241501843520),(401,1396149973036613657),(402,14832402589),(404,210019539738715),(406,4686036011202611159105),(407,76171182131347190133096645),(412,846779545894019226),(413,13577312605488242335792),(414,544992735221391437),(415,9335007368884191158424),(416,76473413595262445197820052),(417,933443363427695248238396645399),(418,12175729348854992699467),(419,188022797148227),(422,12027736557651680100423),(423,1053945679448416410),(425,4612231013362907701333),(426,76473302860747110360875161),(427,1711436585461522509),(428,999920077648904267),(429,14228111443),(430,1058448727910678691),(431,111225344855152483705036847),(432,126941897095534071480279104),(433,8523341629039725543619),(435,1085496718383661229),(436,4464580490232441970761),(437,29017208394613598349279262),(438,574472490285780533497394913416),(440,1747458785142464540),(442,9335065933272539480154),(443,127558852632771),(444,8302034753247350628509),(445,13356496611058725240874),(447,188022797180995),(451,1139540463197839450),(452,7748727257968967647512241046618178),(455,8892344074404334141530),(457,1396185707433091097),(458,96722921015237595484061756),(459,139654084771951),(461,15385147569005946118168),(462,123709890592858),(463,67103500501866938325287002),(464,38388006967746843095081005),(465,63478344428853673424253514697448718366),(466,1540331138320179291),(467,12544925504538109714452),(469,127558852591655),(470,103370979834307643737620538),(472,1697980213344739435),(474,8302025740549933785178),(475,4686017990757257322551),(476,16980467937),(478,70126220906305177406480579),(479,16980476129),(481,139103053717715),(482,8670983145520021233754),(486,32342123319908009335046172),(488,1711554783766814749),(490,1720514708518649950),(491,8670983138370645147738),(492,4766940730860175990573284174667866),(493,1062978720179544154),(494,15238776085762711937070),(495,8707921672959698370650),(496,9335007368884191158436),(497,72846488553454368481050714),(498,118488824206725254811992119),(499,8670884051483536875610),(502,60149798141751235689260992635097923612),(504,1062978719843983450),(505,186922681638989),(511,71032767570948473843105882),(512,129758144258138),(513,8892393622245230207066),(514,9371810782835945480253),(515,77077913371531360362561704),(516,11806479223652350271520),(517,8707921675709886980186),(520,14295916706),(521,1022438076189417620),(522,8707921672961913077850),(523,1540341032247156827),(524,113945723119710775928307791),(525,8670969634721139122266),(526,139102516355162),(527,1022646675480012208028575670327),(528,4132561623149070229532),(529,9335043408677534081114),(531,945846643389380710743814135880),(533,1044962120968724638),(534,72544072473454299044954277),(535,1058463024514826404),(536,8707921676262193250504),(538,123153691680859),(539,71032509415620530389819482),(540,105563317608481),(541,596758434229898198144056148136),(542,7084396501100911591572),(544,104575662488404121520398365),(546,227066197532734),(547,118487348404147864424038430),(548,14093884491596361637943),(549,70126220865768382243831944),(550,206724293787769),(551,1040435979809480727),(552,115461271264300344905031771),(554,115461271264300345173467227),(555,8302025743848535482519),(557,2576175541246725848065550017871900),(559,66526762410006),(560,131955422748872),(561,2804193363119000879125),(562,628946084140127109386381238363),(565,1697925783357997085),(566,990910679573176482),(568,139104396075201),(569,123160269275294),(570,1878057675569782834),(571,7084396501101582680212),(572,8634085138375918829601),(573,1139527817136439484),(574,869297543963754644),(575,103374595022301687307493398),(578,628931575259070999548867829786),(581,1039986911791292881122779037728),(582,129758144192675),(583,129208120033319),(593,1396161518982586406),(596,111225344855154133039587375),(599,8707921672962047312028),(609,1878059873988960291),(610,129207784612002),(617,1058449279075852442),(624,139103993340091),(626,1540284404982013977),(648,9298113881829974696000),(653,29017651170518961221894172),(666,1058448729051619482),(672,103374595130385328444465177),(680,2089050),(682,116556621914203),(683,7707630123940124206880991633326124),(696,140202833862830),(697,1144019870952112191),(698,9298023806544864845878),(699,1032282),(700,68727597604941),(707,123159530176595),(709,227057674657871),(719,126045163873535462872596498),(727,12175328522440708546626),(729,1139542662825345181),(730,11437445250892131917846),(737,115461049885357062149365854),(740,8892389116447317893286),(741,127008828465301),(750,557139516568416716589156761752),(755,69827109437502),(762,1860115297488216126),(767,127007888916629),(772,1085494518890438765),(773,9372081019710080008285),(774,572023680713678942),(781,7707630123939681408462028938928172),(804,2089119),(805,1697989016618508348),(808,1139539913509134509),(809,1697926885688533089),(824,115465624213968196417110095),(825,1720444883556638767),(826,33854018603831621241389086),(836,1720497661725335607),(846,3858494480456976601921934945988250538143498258),(876,140202833592494),(879,213859441066002),(881,216058464321554),(882,216059135492124),(883,218257487577106),(884,220457182003228),(885,224855362748446),(886,229256563884124),(887,36573843403009611618852889),(888,3481897),(890,3547457),(896,217708402933788),(898,4132561623149539852316),(900,213860246470686),(901,2878034374362090684444),(902,217708537167902),(903,1144028117692047542),(905,16980517077),(906,138554371817629),(907,1148531717319377078),(908,3252501),(913,210015244501039),(915,3514649),(918,3219739),(923,3219749),(924,3252517),(925,30830043577578349324943378),(932,20871848040),(938,3416379),(942,1008928922883293336),(950,3416411),(957,129208187412646),(958,1085494518957596873),(959,3481929),(961,479136183784248833237107495046275626401817),(962,3219787),(965,1040445327000658083),(968,544986138151632916),(969,1720514711739228257),(973,115461271246285946395549790),(974,229254751731762),(976,128654538793125),(977,1085496718316200105),(978,1261042532360593416),(984,3514721),(985,1085496718383653069),(990,3481959),(992,3416427),(997,96718234826097957422948393),(1003,3481969),(1004,103371643980144692064665682),(1006,1013428677710069917),(1007,4464621031426389106729),(1008,9298240006267967471818),(1012,4464548966684787482649),(1013,1058449279075770522),(1018,139104328958109),(1020,207266331328572),(1048,1720444884228038747),(1055,8486367065098930667583),(1057,76773873942032803559751850),(1100,93698835407597418878222358),(1103,123160269275327),(1121,1720444882751332411),(1135,1080992568865448047),(1140,9372026958920352137279),(1153,7342512083615728255527258180272146),(1154,1720444884026400815),(1155,544992736093814834),(1157,213310356422684),(1158,215509513912350),(1161,1720444884227727407),(1162,1860126296564482158),(1163,106115624296602),(1164,210015244263455),(1165,139104127639708),(1166,33852911673072115048103966),(1168,16980467925),(1169,3383607),(1170,3088695),(1171,4464575970687882510377),(1172,210015244656719),(1173,8707921675710759395486),(1179,139101912670395),(1180,1139541013624758459),(1182,1720444882751332383),(1185,15772475602),(1186,4686017983609559277623),(1192,1720563082667376671),(1197,111225344864161881983033385),(1199,927844339186753694),(1200,129206173786275),(1203,8892393620598513213598),(1204,16980476097),(1205,188023401308239),(1208,1711436584387829820),(1210,3383679),(1211,69827109437531),(1212,207266465562686),(1213,3416405),(1214,3137657),(1215,113262651236539),(1218,1720444883154198590),(1220,3416445),(1221,3121529),(1222,8302034753246813757597),(1223,139104395894977),(1225,66527030845490),(1230,227057674633295),(1232,9371950397727291392174),(1234,3449209),(1238,572023680713678910),(1240,139104396091548),(1241,210015244394575),(1242,14094897809208430420000),(1245,25569468520),(1246,210015244525630),(1250,16980345025),(1252,1558298803558899738),(1253,12987016787982039982112),(1257,3383639),(1259,1720444882952658999),(1261,13355938164705535516714),(1263,129208187412678),(1267,1720444883153936439),(1269,1585320401323122720),(1272,25703686248),(1279,10330505466592283009044),(1282,104466155413652),(1283,1067481769648562348),(1284,127558852403363),(1288,32342123319906909152313362),(1290,14093884488297558319159),(1297,1080994218401947820),(1306,127006882062499),(1310,105564391481393),(1311,186923151433796),(1312,111225344864161882050142249),(1313,1540282755110592537),(1318,732894659248735909845492113416),(1329,123159530414173),(1331,2089023),(1336,563016481123401820),(1341,1540282755714572313),(1345,1720444884026400827),(1347,4464580490782197825604),(1351,572023680109625406),(1353,572023680512360542),(1357,869298093987987519),(1359,111225344855152482161532969),(1360,8855491120852919902333),(1363,128657827389637),(1368,1396151622572630054),(1370,8633941019887496151101),(1372,12988048112295902568480),(1373,38387859321729511347200025),(1374,139103322218668),(1375,139103053717676),(1381,131957302050973),(1382,1040435979809480854),(1386,1058470169998221482),(1389,1085495068646252720),(1392,1058450378654703779),(1393,1720444883825385566),(1395,1711436585126076507),(1403,15385719596536963793082),(1404,188022797328454),(1405,188025011920966),(1408,1720444883153903647),(1409,1396176911071592495),(1412,1058450378654703789),(1413,132507057873052),(1414,1058458075168858268),(1415,122608164495519),(1420,68727597793340),(1422,1085495068512084144),(1428,129208120066218),(1437,15772328131),(1438,15772303523),(1440,1720444882952609847),(1441,14094177265709348806750),(1446,8855301946572114747451),(1456,89464975092337560468619289),(1457,1540282754305286169),(1459,129205368479907),(1464,1396149973305188390),(1466,105565599555647),(1469,57491017589530227767376192838092308498),(1470,15033163867),(1474,22971951954095916701679640),(1478,139103993241793),(1480,27505866598602031528951835),(1481,13909417057456738754619),(1482,846827762516191715241158180976),(1492,1878059874593038386),(1493,109962438058089),(1494,1711498163415105661),(1499,1004408832393609375),(1509,102266125508775),(1513,8892393620597372362925),(1518,23576414872910430543773720),(1524,7748692595648568696181492071866393),(1526,1396146124410445846),(1530,127556637245542),(1536,8707723493685574607012),(1542,594281344819634415148780257416),(1543,1720444882952659003),(1550,1531274456948449348),(1553,13624737989),(1554,8117540287063797620936),(1558,1711436585461309485),(1560,1711436584387567645),(1561,1711436585461620813),(1566,29017208394613598349262876),(1567,1878059875398467634),(1568,1720444884228071486),(1569,139103322153148),(1570,102770796199776928974577734),(1571,1720444884227702831),(1574,13624737991),(1577,117579473290164895916376086),(1579,11806425149670295044143),(1584,12765570287955625025562),(1592,11806479192864883712025),(1593,8744810636617775857818),(1597,104466155413658),(1601,8523323606392395554974),(1604,16980213949),(1605,3800349060048760324114),(1606,1711436585126076501),(1610,103371643899063402742136914),(1612,89464348038150891925479460),(1613,89464680084053315413131300),(1619,1062978720179380399),(1620,14094708658021262049327),(1623,1720444884227989583),(1624,186922681475101),(1625,12545227168736860422173),(1627,1720444884227842110),(1631,106115624296618),(1632,140202833535135),(1633,10920940899535425970214),(1635,856711333598510710317392740415),(1637,544992735221301270),(1638,66525956980758),(1640,14094708658021262049311),(1641,1751970081485447198),(1643,1540300897052647497),(1650,1531292598890307604),(1651,1711436583985127484),(1652,139100771614868),(1659,188022998654998),(1660,210015244476478),(1662,17114292407),(1664,188025011920918),(1667,1720444883825385534),(1668,210015244574799),(1670,188022998655046),(1671,1540287703919845449),(1673,1720444884228071515),(1674,10403119255),(1678,188021991923734),(1679,103366643802266),(1680,1720444884026400799),(1681,129208120033446),(1687,4464548950739855573017),(1690,210015244632155),(1691,130305551278274),(1695,4132561623149070090268),(1697,17114341551),(1708,1720444884227596335),(1709,13691756731),(1712,139100973129898),(1715,990909030104375449),(1717,3615931167705068355609),(1728,11806208975238779363353),(1730,1441211808504856621),(1733,206716307120201),(1735,11437553318590417354777),(1738,1711436585125814331),(1739,563016481458626605),(1746,1711436583582310429),(1750,16980517084),(1751,105561505374267),(1752,1540300898462031945),(1754,138554573168797),(1763,1396151622572630038),(1764,117110606168217),(1772,68727597793372),(1773,563016481123344469),(1775,12987079853770187432016),(1787,1044962122311065775),(1791,123159329726664),(1794,1711436585126027349),(1804,1008916276217372744),(1805,123709890928812),(1806,68010194880097506322563220),(1808,140202632241327),(1814,69827109281854),(1821,4464621031426389327922),(1824,1085494517682479270),(1826,4021732516828828614684),(1827,126455112474729),(1828,945824577541351404649922805790),(1829,1040455773703495846),(1834,112163139592379),(1836,17114603713),(1841,16980476117),(1843,1139539911093215405),(1846,1058461924466311335),(1853,8560329705973458854046),(1857,8892375593003649450152),(1859,9371954865034578108441),(1860,113262516986039),(1863,206723622436985),(1867,13209012799739688190056),(1870,16980517037),(1876,927847638728401050),(1877,108207716346633461786214464),(1880,15503868067),(1882,1878124204143911020),(1887,210023767326782),(1889,15033426015),(1893,128658296529007),(1894,105565600006207),(1896,15705358435),(1897,1080990367828803655),(1899,3991987215448883082573286043549154338991734802),(1904,14094321384196227981422),(1905,1085497266528444587),(1909,114857324674139622126485563),(1910,14094393462683536973886),(1911,1711473424000327772),(1914,11879686292),(1917,138554573144173),(1919,72846082657525255842046111),(1921,7748506298356499398804),(1923,1711499815500619836),(1930,112163139387540),(1932,117111008805013),(1938,8670987630974753603747),(1939,93700384780965678747672626),(1941,1711491017931202620),(1944,571996610686721521227194974366),(1959,1720480622986649694),(1964,1085480772847411358),(1968,8892199942722308923552),(1974,1008908579635978298),(1975,16980517089),(1976,1720477320760508481),(1977,8264979084377934274623),(1978,9408767319731363627158),(1983,111225787599531549674766384),(1984,1013430876733325465),(1996,563016480854868028),(2006,139654083764327),(2014,15385080012813586153546),(2015,14094393464882962882622),(2025,105563922063512),(2029,106663500783765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81c18d830b092d 0x33e47b981d28617 0x157466344818b86 0x25d424bc46f19f2) (w 0x127e3f387e50eda 0x6d419c81bd0009 0xce60318c0c836b 0x12861748aa70551)) (q (w 0x25d467c849f16e9 0x10c46e86a90fca 0x9de360827709f2 0xb5a24fce2d11b9) (w 0x256c46942d78082 0x220c46b883b03f6 0x10c2ff82d683f7 0x1b041e1804d0e26))) (q (q (w 0x172c19c42d79886 0x1c4c13186a10026 0x125424882d71886 0x11ec36085390786) (w 0xdcc23b864e85af 0x10f621e84108673 0x10f436283390939 0xce423b8abe8673)) (q (w 0xb5e16b871308f6 0x207c44186ef1189 0x98c00c86c109f2 0x1c4c2a8804305ae) (w 0x1b1216bc2771886 0xce603481f70682 0x77c26a815f1421 0x11bc4e48549031a)))) (q (q (q (w 0x28f43b686f10dea 0x235442a88d71076 0x1f9c3f687f11106 0xd446280190d5a) (w 0x71c0ab849b06de 0xce427c8abf0786 0x12e413a8dc9029e 0x310c16b806904ca)) (q (w 0x10c13b85510e26 0x1e2c594403588f6 0xd6490803482bf 0x14e424e840d1cc5) (w 0x81c21181df840e 0x14e4164804308ca 0x237213bc0351912 0x12c42ee42d79f7e))) (q (q (w 0xb6e644853905b6 0x9da06ec0dd10f1 0x9de01a82db1ede 0xc2e103830b0931) (w 0x26f44478d2f1055 0x1f944ba892304ae 0xaac02182770d52 0x9de01a82c90ae6)) (q (w 0x81c10a831b03bd 0xce664485390592 0x223c41580dd10c1 0x9de490827681bb) (w 0x168438486590c25 0x2745c883cd1216 0x6a40d281a7013e 0x8dc14882931e4e))))) (q (q (q (q (w 0x1f04491817114ce 0x1ab43f387e50eaa 0xb6c43688550202 0x10c1df89210c56) (w 0x32241f582c90556 0x9dc3898551006a 0x27e21c8332813b 0x231207dc0fb1095)) (q (w 0x5c63f886f5013e 0x27a0d2cb4d10e5 0x3ea04fc7f10dea 0x1aa43f2809f13a6) (w 0x10c7668551118a 0x9dc01a82c90556 0x3ac416b409d813a 0xce418d82731e32))) (q (q (w 0x14e4164820703be 0x33e447a409f9912 0xe042ad8af881f7 0x1f944e981ab1146) (w 0x44408b41a98d5a 0x45e67c882a8223 0x44619881110665 0x6a40888cf9111d)) (q (w 0x1bd404f80fb022e 0x1ab43f287f112ea 0x4041f582ab0086 0x21b204fc0351912) (w 0x3ac475588dd05ce 0xce418d82731e32 0x14e4164820703be 0x21ca07dc0351912)))) (q (q (q (w 0x1a7208bc8f505ce 0x24343c28d0100e2 0x77e17882ef05ce 0x20aa13bc9d311ba) (w 0x9da148c8131186 0x1f9c3b687e50352 0x25d408b82910d5a 0x220c08086ad0fca)) (q (w 0x1ef407d84650c0a 0x40404f86ad0fda 0x32241f582c90086 0xd416d8f6f006a) (w 0xc2c21b8498813f 0xcca07dc539040e 0x1bd41488cf91d0e 0x45e3f287f112ea))) (q (q (w 0x1204364806f1599 0xfa037c2df1a6a 0x343467b837f0702 0x228c46882e30a92) (w 0xa4403781a990f2 0x274c4ba8137022e 0xb7c227406f8fca 0x220467c848119ee)) (q (w 0x274c4ba806f111e 0x109457d406f8fca 0xa440d48d3503be 0x25d43f3876d022e) (w 0xfa0d4c7e513a6 0x11bc67b899d06fe 0x218c0e98cf905ea 0x21ec44788151102)))))) (q (q (q (q (q (w 0x274c03786050352 0x3ec35487e512ea 0x10c053846d026e 0x14e41f582c90556) (w 0x27c04e80351912 0x1be743882a807f 0x170a07dcb7511b9 0xccc23c806f04b6)) (q (w 0x1f943f889750dea 0xb9c7b685c280df 0x1f94037897511ba 0x194c354406f8d52) (w 0x223c4438881110a 0x9cc78c8eb100de 0x81c24e831b042a 0x14e416482ab0086))) (q (q (w 0xd4644803f06e6 0x191c09f406f813e 0x115436485e910d6 0x237469a848105ce) (w 0x1bd4148892112ea 0x1fc408b89750f62 0x10c35487e50fde 0x322401f82c90556)) (q (w 0x220c037809f006a 0x1bd41318394807f 0x10c08086ad0fe2 0xfc0b587130556) (w 0x5c2037c035013a 0xaac01f809d02d6 0x98c00c409f806a 0x160c0bf891c822f)))) (q (q (q (w 0x3e42a489eb1572 0xaac19b81f108de 0x1f944e9839907d6 0x1fbc3f886f50f62) (w 0x45c356809f118a 0x1c4c04e816b00de 0xd4644803f0aa2 0x5ac46284390086)) (q (w 0xfe441809d007e 0xfa037c3550d79 0x15cc021849f083a 0xfc13280350592) (w 0xe040308242813b 0x45444b88d711aa 0xfac46285491a1a 0x1fb43eb89a50aa2))) (q (q (w 0x1fbc3d887e513a6 0x1ab43f886f50666 0x27e76681f70202 0x2124432841f0159) (w 0x3e62a8854910e6 0xdf4135848f1da5 0x1c2c1c08896826f 0x343409b82130432)) (q (w 0xfac462811b022a 0x1f944e989230aa2 0xccc19882c9013e 0x1bc35687f10dea) (w 0x7dc04e87130202 0x10c6448539007e 0x2b208ac0350556 0x3e4170884d1a1e))))) (q (q (q (q (w 0x6944e985510a92 0x27c3028115016e 0x1ef43f282c90556 0x40403786ad0fda) (w 0xfc0fb809d0e26 0x10c01a8c890a72 0x2e1458181ce813f 0x8dc075838117ba)) (q (w 0x343422184411396 0x22040e9884b08de 0x27c431887b1112 0x154404483eb0592) (w 0x1fb43eb87e70eda 0x1ec43f289d31246 0x40403786ad0fde 0xfc0fb809d0e26))) (q (q (w 0x10c01a8c890a72 0x127201ac03f04ca 0x3094163403f8942 0x308c174406f840e) (w 0x27c469a409d893a 0x5d42e6409f91be 0x225205bc5eb015b 0x1b247a740eb884e)) (q (w 0x25d407440f99a6a 0x100c17441158fca 0x275c4294137842a 0xd2c5bd413f9102) (w 0x14044f540018002 0x31344b041718236 0x1b5438b889e82ff 0xb8c62b41a58dae)))) (q (q (q (w 0x20bc3ef88488353 0x21520e7c86f10e2 0x235446e88d70892 0x8341cf41df9106) (w 0x1f944ba81de83e3 0x90e08086a50433 0x13e027806d18e5 0x9413182590859)) (q (w 0x1b1419f804f19d2 0x90c13285b30592 0x344c4574025806a 0xca4502406d915a) (w 0x237403683a7009a 0x25d40128abd04aa 0x1a943f387e512f6 0x1ef474b8101006a))) (q (q (w 0x40402186a50fda 0x99c3c58144804b 0x22a2036c2a31d12 0x3bc4814145806a) (w 0x2dd462040ef807a 0x113446e87e512ea 0x9601288d70086 0x122028c50700a1)) (q (w 0x12665984a5188a 0xdd2012c02511a9 0x2bc3f5424392c2 0x87449b802703e2) (w 0x90e12a8243042a 0x2b5202cc12900b1 0x99c01981bf0622 0x966328824304d2))))))) (q (q (q (q (q (q (w 0x117a12dc91b07bd 0x207a03cc56700f2 0x151c166854100b2 0x194412a824304b6) (w 0x234c42a85a519f2 0x274c49189750cba 0x226202cc6a50fca 0x215411b8c0f0092)) (q (w 0x2464101886d112e 0x1f9c4bd866300b2 0x248c4ba87ed0efe 0x1a943f886f50fca) (w 0x96e2b38f7080b3 0x2fd4691817b00f5 0x332a0bdc8d30c0a 0x303c0bd837d0092))) (q (q (w 0x96412d886d0406 0x225c46985a519f2 0x1dfc4ba86f500b2 0x1fb43f287f112f6) (w 0x197408086a50fce 0x9446b88a90cc6 0x30f43424049806a 0x225c4bc8d8a80b3)) (q (w 0x432024c8d70092 0x169412c8afb06fa 0x436433884f1156 0x26c005834509b9) (w 0x181448d89390546 0x1884626817a8017 0x2d9c08083690016 0xb7c12c889708d2)))) (q (q (q (w 0x5ee2d288d28017 0x21540bd800b10d9 0x1b241018785021a 0x1f9c3b6865d0cc6) (w 0x2e22687e513a6 0x672086c2690065 0x964121817b0a8e 0x25d442a8e671a6a)) (q (w 0x67629a803282f7 0x90c1eb829d04d2 0x34d412c8e670b56 0x25d45b3817b109a) (w 0x1134005886d0fca 0xb9c17882df006a 0x9446b804905da 0x2e02188dd1106))) (q (q (w 0xa74206820d06c5 0x5540138a2308a2 0x33a423b8975069e 0x9d4354804f0fca) (w 0x2b2c164803504c6 0x1a942fa87e4804b 0x2c46b80250032 0xb47ed804e8093)) (q (w 0x2af412a81b3036a 0xf8442a402d8592 0xb7c1768d6105fa 0xd400580250092) (w 0xcfa012c8dd1106 0x94021404984ca 0x84c1b540258596 0x1a046908cb707e6))))) (q (q (q (q (w 0x25ec3eb89750cfe 0x1a943f387ed0fca 0x237c020857d1152 0x19fc20c836a809f) (w 0x1a9423387ed0fae 0x77401383eb1152 0xb7c17882ef1ac2 0x18ac020857d009e)) (q (w 0xe6446b88df1596 0x9400580351106 0x10404f404f91ba 0x94027838711ba) (w 0x25f454140258086 0x94441839710da 0x1384012c8dd0086 0xfe41fd8a3e809f))) (q (q (w 0x16619d8058813f 0x2ac43ce813d02dd 0x28f40d88855046e 0x27c19e81ad153e) (w 0x25ec46984671106 0x248c3f687d70fce 0x1bd402586a50fca 0x1a943f387f112f6)) (q (w 0xae015873f1106 0x32cc6c781210669 0x248c4e986f50956 0x1f943f8834d12f6) (w 0x8dc35489930fce 0x6433e81b110aa 0x1bac39887790056 0x15f412d82030e12)))) (q (q (q (w 0x21b45ba88830732 0x119c46b86650cc6 0x234c2d2897d11a6 0x2c01a88a91f5a) (w 0x179a005c04f004a 0x10c027800b16ea 0xfcc61e400b91ba 0x2e7b7800a804b)) (q (w 0xae05a82690551 0x1aa2025c5eb0875 0xb2435f404f8432 0x2e00588c48243) (w 0x4f66d68e9d04d9 0x2152005c5530015 0x25f47a7416f942a 0x21b416f804882f7))) (q (q (w 0x1f944ba8c0f0d9e 0x1aa4005817b006a 0x304630400b9106 0x2372060c76d0912) (w 0x302005c0430016 0x932060c46912f6 0xabc199417b8a1a 0x1402241ad8236)) (q (w 0x6cc6b082a70632 0xb243608abd03ba 0x1cea022c3bf0aa2 0x6a43e582930142) (w 0xa3407740a1846e 0xe9c01b8a1109b6 0xabc15686c109f2 0x2ac46e380a10556)))))) (q (q (q (q (q (w 0x130c5d489230dea 0x25ec3aa876d0f82 0x38ec3f387e50fe2 0x215476682370d52) (w 0x11a444188d711aa 0xefc3158551028a 0x3dbc3fa804510da 0x45c35240458016)) (q (w 0x2c0b5804481df 0x63c38640458772 0x1842c241458952 0xc2ef84430116) (w 0x1e846b082df006e 0xf2c1e785471c42 0xd3c04d84db18c2 0x13446a82c919d2))) (q (q (w 0x7840c784690f22 0x185a030c55109f6 0xdc4508865b034e 0x1b8c36f82ad121a) (w 0x8dc61f8ba90142 0x21b40d68b71006e 0x63c0f080611d9a 0x248c3d886f5090e)) (q (w 0x1db43e084c30fae 0x1fc43c8897b0eaa 0x1f9c3f687e50fde 0x2154354846909f6) (w 0x231446b88a911aa 0x2c2a880351106 0x3641a74037808a 0xb2409089b1064a)))) (q (q (q (w 0xdc0d280619b5a 0x12201bc0450016 0x1260058035062a 0xc37385df0289) (w 0xa3c11e83cb079e 0xe27d81e1047e 0x37c1cc85490071 0x1ec424380030f3a)) (q (w 0x1fb43f7897b0fae 0x13ec23480ef0fce 0x235c45488d510da 0x154408c8883118a) (w 0x23143f481968007 0x151c6d684f91106 0xdc02480030daa 0xe022800b006a))) (q (q (w 0x5c41a3817b03b5 0x37c1cc854909ca 0x11a42438883059e 0x274c3d8803789f6) (w 0x1f9c3f287ef12f6 0x235c45488550d52 0x842a88035118a 0xe6022800b0006)) (q (w 0x220c2a482650549 0x1ec42a888c509f6 0x11445480ef0fde 0x2c00180210072) (w 0x167a001c043006a 0x195c48a400b88ea 0xd635688dd0fca 0xe600185311389))))) (q (q (q (q (w 0x482022c9c50005 0x14dc00182d5005a 0x25d42ae81f4805b 0xb446e86a90fca) (w 0xb5401c804504aa 0xb600182610006 0x7f421280f50ce9 0x25dc71680a508be)) (q (w 0x76201cc55d115e 0x9c4001404583f2 0x22e13780028093 0x274c4ba8b410759) (w 0x2967b683ac8143 0x106c15480b50065 0x214c53d881c81b3 0x215404288a881bf))) (q (q (w 0x6435287e513a6 0x3b0a042c9210116 0x1ab2042c085005a 0x6401688d50762) (w 0xb646b80850116 0x2c041f2872d0181 0x25d43f3854d09f6 0x12401640858fca)) (q (w 0xa016c00304c2 0xb446e40c184c2 0x6147258032805b 0x350c2a885a50c92) (w 0xf1a077c0030daa 0xc5c75840f58962 0x91a08cc5511e62 0x3ac45db8f310b96)))) (q (q (q (w 0xf0c1698d430daa 0x271455f81e703c6 0x486001826112d2 0x110442a8075023d) (w 0x73c237854919ee 0x1ef44e987b101e2 0x1fb43f287ef0eda 0x642a886ab0fce)) (q (w 0x98409082c311ae 0xcac5c68abf038e 0xc01689c509f2 0x2df43ec40f18116) (w 0x22a42438365181a 0x1f944e9897b01c6 0x3bc17580630fce 0xd6c009826109f2))) (q (q (w 0x154407880490d8e 0xc01689c50292 0xc07882fb0116 0xc0168e59005a) (w 0x21544a2886c805b 0x241a024c8dd118a 0x182031ce471da2 0x4f2030c00308e2)) (q (w 0x30401680610092 0x16646b5881e81c7 0x1b5c16f830f0232 0x8dc0318d430daa) (w 0xd6c138885510da 0x11c403080e30d8e 0x22c060802d0006 0x263c01640618086)))))))) (q (q (q (q (q (q (q (w 0xe02180610006 0x10c0018f6f0059 0xe72016c8db0007 0x18605a812718f6) (w 0x4ac4c6838f0219 0xd9c1138027073a 0x17a422e8adb0f66 0x8740f840638b4a)) (q (w 0xe6c3f3408b858e 0x28d410689428183 0x38e1ed84010722 0x274c4ba895108b5) (w 0x1632077c6a90fca 0x1a2c2b881e3140e 0x12fc22e827f0d26 0x1a92078c0210bd2))) (q (q (w 0x2c2c20140c18182 0x8440774119815e 0x1f94233858b004a 0x1fb43eb87e712f6) (w 0x57c74440258d52 0x250c1068ae10382 0x11742f4868a823f 0x335c0fe86748243)) (q (w 0x11bc67c8d3512a2 0x2b6a09ec9d312ea 0x3bfc00981931eb2 0x4b62f484b1025a) (w 0x3d20a2ccd31a69 0x386a07ac5e908ba 0x17a4096845d17a6 0x75c66989048293)))) (q (q (q (w 0x41c4416b927a 0x2544391867482e3 0x11bc2ae8d35133a 0x4fa0bdc9d312ea) (w 0x34d467c86c91bbe 0x1a340ff822e830b 0x10ea0c7c62306ce 0x63c2f48dff1dc6)) (q (w 0x5c2d286230c42 0x37fc310418f8c56 0xf6c49541978d16 0x6b62ae8a7a834b) (w 0x6c631b850914e1 0x153423781711a19 0xc6436b4171930a 0x13fc0a541b585f2))) (q (q (w 0x78c34941c7918a 0x117409681491c36 0x87c0a1412d8bd2 0xa6431f81368293) (w 0x46472a82a2826f 0xf9c17441cf826e 0x73e1038119039e 0x29c43f384cf1f79)) (q (w 0x16a0ebc6a71526 0x16b40b9405b8006 0x27ac05f89c882e7 0xc2a240bf99ee) (w 0x76e00187e083b3 0x3bea0f0c0030e29 0xc57b41f18006 0x62e001818a83eb))))) (q (q (q (q (w 0x14420fcc0030ae9 0xc19741ff8006 0x8f6001860a8423 0x2f211fc0031b69) (w 0x37fc02540038006 0x16946538621032e 0x4641e2819c8097 0x62425740bd8056)) (q (w 0xa5414c8026832f 0x1ef44ba824e833b 0x3aa2121c7ed0fca 0x87e08c8143043e) (w 0x93627f89a506c1 0x22b42ed82430d4d 0x13e41ac4243906a 0x26243e086b70c26))) (q (q (w 0x5940f985bc849f 0x1b3a0b0c161001e 0xca0f9c56705ee 0xe72015c02b078a) (w 0xd0c12942558372 0x1dc3ce89230cbe 0x94e0b387e70fca 0x6ae0d581b10e15)) (q (w 0x32bc4868c330dc9 0x96e02e884e84b3 0x2b9c35b8505114d 0x9b63d28a8e84d7) (w 0x72a014c5af0051 0x18dc21f8a7107ee 0x1ae40e88b608397 0x3ba10bc639042e)))) (q (q (q (w 0x6b442d427387a2 0x159c1364277904a 0x9b635487ef0e4e 0x24343668d590089) (w 0x25d43f686f10406 0x72c13686e50fca 0x1f944ba8929001e 0x32c06789fe808b)) (q (w 0x3c02280950d76 0x1f9c4c485e1042e 0x1fbc39387ed0de2 0x151c12740458d52) (w 0x32e68f802a812b 0x162067c2bf1611 0xd8202cc04518e2 0x237446281cb89fe))) (q (q (w 0x155c384848a8407 0x339c2318ce4842f 0x229c2c38272849f 0x9ce258822084db) (w 0xa3635489250725 0x20ec146827b103d 0x215411b82f3124e 0x98446988dd10da)) (q (w 0xa3e3a4839284f7 0x1c12148c2e708d5 0x36546838d8507f6 0x26244ba86f51dde) (w 0x1f9c3f287f10522 0x1aa45ba886d1106 0x9ec4698b75135a 0x360213dc02d11ba)))))) (q (q (q (q (q (w 0x3f4c2c9429185ca 0x16c4c581e48527 0x1e74268837a83cb 0x2643e082870512) (w 0x262449186b910da 0x3a3c06487e70fca 0x5c2a8826104de 0x234c13d80211da2)) (q (w 0x1f9c4c4826a8133 0x89600b8224850f 0x29c4144cd9503fd 0xab41a98866855b) (w 0x8404c8224855b 0x58c0b0409984f6 0xb20b0c38312d6 0x10d477740998132))) (q (q (w 0x26242a88271055f 0x9ec13a8e8f0fce 0x30606088ae857f 0x1c0215fc2bf0059) (w 0x15fc14583f50016 0x15244e4803d192a 0x25c40ea846f19ee 0x1db427f8c3115ce)) (q (w 0x2624130855110da 0x1f944e982bf118a 0x1a9c3f387ef0f62 0x2e13d80990082) (w 0xaba01ec09911ad 0x9ec2a880411376 0x2e016800b0132 0x2a145c64b0d4d)))) (q (q (q (w 0x1c22005c27b1cb2 0xac4148896b0352 0x1f944e985511106 0x234c40f87f10dea) (w 0xf44368c2d1216 0x3bbc285850904ca 0x10435387e71312 0x9ec2a880990016)) (q (w 0x2640058041018a 0x26242aa8eee8017 0x274c23f403d8fce 0x2c01640999246) (w 0x1f9404c879c8017 0x128a04cc6ab0fce 0x290c5b1837d0756 0x21e44098f6d1092))) (q (q (w 0x20744f388108353 0xa3446e427b9056 0x274c0d4827b003a 0x1aa43f289751246) (w 0x2c2f4826104e2 0x20746468818803b 0x218412d88528353 0xebc1d4849a84b7)) (q (w 0xe2c74184111e32 0x1dec4ef8df70302 0x9ee2f485a50f46 0x144c391866d0f05) (w 0x223c44081d31dc2 0x3444368d950566 0x3bbc00b86b9156a 0x1ec4132881f04f6))))) (q (q (q (q (w 0x1f943f7898912ea 0x19e41cc86a90fce 0x7405c801d0016 0x21e47b68b428523) (w 0x74c0c78d948563 0x1f9c4c4800b1686 0x237435487e512ea 0x1aa43f289750562)) (q (w 0x51c4de8256857f 0x248c2b982bf04ea 0xa4435487e512ea 0x74c3674257803a) (w 0x95c00b8d95111e 0x1f944c489750562 0xa442b986a90fce 0x262402d401d803a))) (q (q (w 0x154435481d38fce 0x7412bc021002e 0xa1e14386a8803b 0x213a096c26f0259) (w 0x4cc45a88670d12 0x1adc09584f90a0a 0x18c090862b1616 0x10342254063825a)) (q (w 0x89c11580270066 0x17a44b38adb03c2 0x242c0a288b4844f 0x49c2828509115a) (w 0x21b4159822701ce 0x13e4068826f0026 0x18c00b80bb1632 0x1f9c4c487e512ea)))) (q (q (q (w 0x984138812d0d52 0x7472c800b003a 0x163c1048acc80c7 0x60421580fd08ae) (w 0x11742f482730b52 0x6cc34740e78962 0x386c24a8ef501fb 0x4c07a819301ce)) (q (w 0x11742f484b104ca 0x38458540f584c6 0xa7c09082a91e06 0xe2c040820d04d2) (w 0x6042d28e7b13be 0x1ada040c5e90ef6 0x2042aa80e18c12 0x162c1d1408181ea))) (q (q (w 0x19bc0d383ec828b 0x7cc233845b0e46 0x21b46ca82b310fa 0x1f944ba87c11312) (w 0x2c6406886a90fce 0x69c7758878834f 0x3bbc58c8555156a 0x1f9c4c48081002e)) (q (w 0x2c00e80f50d52 0x230c433408180c6 0x3d60ff8505116a 0x17a40ffc15304e5) (w 0x172c0a68f188413 0x8a434781dd0366 0xef41048e1b02b2 0x7422e85e90962))))))) (q (q (q (q (q (q (w 0x2c2c090414d8016 0x6ce25882070fba 0x1dec3be830d1cd9 0xef431f8b0b0fba) (w 0x169422e85e90962 0x9ca0d9c1b30242 0x3bd470d822f1412 0x1a3c0eec0690bd2)) (q (w 0x534083845d0bd2 0x2c00e80630102 0x386c0fb80268413 0x79c0f48dc88457) (w 0x8240f081070456 0x74005814d0366 0x3720a6c08100c6 0x1f944918081034e))) (q (q (w 0x6ce031814d0d52 0x262435b81a70809 0x1aa458c87e7156a 0x78622287f6834f) (w 0x720d3c017034d 0x3bba0f3c00b0242 0x262400b886d0512 0x2d0c04d848483d3)) (q (w 0xaac0fc897501ca 0x151c3548b190fca 0x4a4315822304ba 0x1ada032cb0b00ca) (w 0x15cc032855503c2 0x79c25f81a70c56 0x11740318081029a 0x3d435b4065803a)))) (q (q (q (w 0x1f9c3f2898912ea 0x53403180650d52 0x1dea032c1e70c56 0x15cc2f4830902ba) (w 0x248c0408b1903f2 0x2c03286a90fca 0x20603181e70c56 0x20455a81e90365)) (q (w 0x2c643f389890d6e 0x79c31580650d52 0x4ca032c063029a 0x4e418f80ff140e) (w 0x3c42b886d903c6 0x9fc090869304c6 0x18c0328021080e 0x2c2f4801d08ba))) (q (q (w 0x21b45c988dc803b 0xe601c88f480c7 0x1a82032c5a507e1 0x3962d28081840e) (w 0xa3442d40f18016 0xa3c40c40f5904a 0x3d449481eb109e 0x21b446e897503e6)) (q (w 0x2624130826f0032 0x7435487e50fce 0x212207ac27101e2 0x9dc5c98813035a) (w 0x1a9c3f289d311ba 0x9c400e826f0032 0x216207ac0f504c2 0x235c01a8823051a))))) (q (q (q (q (w 0x9bc00c88dd10da 0x3d4138801d04c2 0x3d653180ba806b 0x3fe42a828d103d) (w 0x17c42d281530989 0x274c1d288c48243 0x4ce35381298fca 0x2ea094c1290d51)) (q (w 0x396409441398aaa 0xd413082710aa2 0x18c0bd88f4806b 0x7446b40638b62) (w 0x4a407d82b48253 0x98c01a886d1b5e 0x4a62aa8a7081f7 0x3720a6c0190189))) (q (q (w 0x1f94491827501fe 0x53443680fb006a 0x7401a86a901f6 0x20c1c68f7481bb) (w 0x16942628265146a 0x26241578cc1055a 0x66c08b86a70fce 0x7401a80dd0aa2)) (q (w 0x4840a640838016 0x20c005801d006a 0x20c01e86a88107 0xf606e8551006a) (w 0xd435481f50fcd 0x392200ec03d003a 0x8dc1798ca919a2 0x1ac0db8f18806b)))) (q (q (q (w 0x188c20082fd1e2a 0x3d8201ec5a500ca 0x91400481c30346 0xf1424e8e1d0256) (w 0x1ac14a82710276 0x18fc585864105a2 0x26103826f007a 0x204417b8be90ce9)) (q (w 0x2a4c391884d105a 0x2c2d880a10d9e 0xeb44ba87ed0efe 0x7435587e513a6) (w 0x1960dd85ce807b 0x18843118261189a 0x74005826f0b4a 0x96c01a80a48107))) (q (q (w 0x248c4ba800b0b62 0x151c1bc87e513a6 0x1aac1958679007a 0x13e446e801d00fa) (w 0x1aac3f389890d6e 0x984138801d1756 0x9bc041862b1616 0x181400e800b0012)) (q (w 0x2345e540098aa2 0x2dc2e48f1902f2 0x18843118401189a 0x2f2c2e4403d8b4a) (w 0x127469b824506a2 0x2c2c320806b052a 0xf6201ec207007a 0x1f944ba8b430a8e)))))) (q (q (q (q (q (w 0x51c01e80b90d52 0x169400e87a30bd6 0x38a01ec0090016 0x3134032800b003a) (w 0x742d286210c46 0x26245d6800b007a 0xf45d586a70fce 0x216a004c009003a)) (q (w 0x7ac4544035806a 0x25d40f980351252 0x98443688dd1246 0x181400585b101e2) (w 0x1a9c3f287e71312 0x1544004801d0202 0x19613180c4807b 0x2400e8101007a))) (q (q (w 0x2dd40f7888280fb 0x21b446e8daf11ae 0x242a8803d00fa 0x225409e88d08013) (w 0x1260248008807b 0x1f600585b102f5 0x156c0488bed0125 0x290c03a8163001e)) (q (w 0x2184415846f046e 0x1f443c88a3108e 0x1c9c024857d04e2 0x1f943f7892313a6) (w 0xcac00486050d4e 0x9bc5d580a90cf2 0x3e130801d0016 0x23744368b930069)))) (q (q (q (w 0x24302800b0b62 0x1a9c3f2892312ea 0x98c00e800f0202 0x396413a8132806b) (w 0x4040048263006a 0x18a01ac00f003a 0x1a9c3f280090c0a 0x3c00e81010016)) (q (w 0x76c207810e8093 0x171c06a82111cda 0x16940248e590862 0x7401a807b0016) (w 0x18ac1354063801e 0x18c0248e590862 0x1f9c4c4803500f6 0x7400781010d4e))) (q (q (w 0x3e004800b0b4a 0x1e8c0a385731c59 0x1f201ac0210016 0x1a9c3f286790c0a) (w 0x7400480351756 0x2601088dd001e 0x24080800f00c9 0x39b44a1400f803a)) (q (w 0x3c03d85c701aa 0x2c00485a5003a 0x9c40ca88dc8013 0x1f94491886d04c2) (w 0x9bc00e8bab0d56 0x3e00482248017 0x396402d400b8016 0x5c35387e71312))))) (q (q (q (q (w 0x9bc5d585510012 0x29c2004c01d0016 0x3a005ce59086a 0x9dc47a40098012) (w 0x7623380ee801f 0x1b3201ac93d0355 0x2401640498cde 0x18e133810c8013)) (q (w 0x196440805d10f9 0x22a203dc1cb114d 0x1f635287e70736 0x1a92041c98901e9) (w 0x174001408d8ff2 0x237446288a90aa6 0x2a3c2a3821e8007 0x1fac46e82df041a))) (q (q (w 0x2415e8119122e 0x20e04187e68123 0x24e4bd8989049d 0x1f9c4c482ab1e55) (w 0x151c0a440a18d4a 0xb7c1898a8f0066 0x29600481190546 0x356c22c863f0d15)) (q (w 0x18fc20a40a98012 0x7043f585ad1ab6 0x187402f83e2816f 0x50c084861f043a) (w 0x347c15189a1064e 0x83405480b9854e 0x46405b80090232 0x298c0a540a98012)))) (q (q (q (w 0x14d405080a4818b 0x1a9206ac0090232 0x28405c40838106 0x2860048119041a) (w 0x1bb205bc119016d 0x1aa402587e70c56 0x2dc0508a6300fe 0x2e6062807f8012)) (q (w 0xba401582150491 0x2dc1ce80c5841a 0x38e09280dd8232 0x6ba077c08900f9) (w 0x9c1198157053a 0x126c14a829906de 0x1a410384b91ace 0x17602e888081e3))) (q (q (w 0x2406a80b70419 0x1f9c4c480f501f7 0x2dc05040f58d4a 0x376c16c40ff8012) (w 0x391c45480ff002e 0x1aa475a87e681ff 0x3c413280ff031e 0x43613882750012)) (q (w 0x45e0448e4700f9 0x1f944ba80f91c59 0x4fa07cc2711d1e 0x1b240fe89b302e2) (w 0x274c3d88d35030a 0x1f943f7876d12ea 0x16c471686a90fce 0xe64004828501f2))))))))) (q (q (q (q (q (q (q (q (w 0x9d4086827104ca 0x4640d740f991ba 0xa5414c80bb004e 0x151c1ea410d89f2) (w 0x4340878c23058e 0x1f944c4897504ca 0x1a410386a50fce 0x9d407c8bab04e2)) (q (w 0x2eac07a410d8012 0x9d407c810d11ba 0x1fc531804681eb 0x9c408680f501fe) (w 0x231a023c27501f2 0x48a03fc4ff1b62 0xbf415088430e1e 0x1fc07682ab1b92))) (q (q (w 0x274c4ba800901d6 0x9945d586a50fca 0x3e402a8271008e 0x38b202ac8dd04ea) (w 0x13fc440885305da 0x18ac025407f84e2 0x2342025c6b70176 0x15402584ff00fe)) (q (w 0x1a943f3898904ca 0x3e45d582710012 0x11c03e804704ea 0x19e404480f91756) (w 0x83405e404784ea 0x9541534055816e 0x46405b80c480fb 0x2f627c823500ff)))) (q (q (q (w 0x235415b86710505 0x316768888311a6 0x5c04688a90a2e 0x269400484f900aa) (w 0x1f944ba87ed0f7a 0x29202ace470d4a 0x46405b8535041a 0x1547cc80bb0556)) (q (w 0x1a943f389890012 0x2f400440559c8e 0x1f403f40a59c8e 0x2ec155807d8232) (w 0x391c05280bd9f32 0x1aa43f389890012 0x162c48c83a2814b 0x3d64ba885901d7))) (q (q (w 0x235415b80790289 0x9c4454888310aa 0x1fc00b8b1912ea 0x1f944c4800909f2) (w 0x29407086a90fce 0x1f9c4c4800901e2 0x99446e82710d52 0x94203cc04704ea)) (q (w 0x38600482730aba 0x1c3c0cf80070619 0xa8442181bd054e 0x14bc05d82c50372) (w 0x38427c8e1b0a66 0x1f9c3f2898912ea 0x25a003c0091d1e 0x104c6ad823305fa))))) (q (q (q (q (w 0x25e03484bf03ee 0x77404b80fd1c35 0x11c22e80090bd2 0x1a413a827104ca) (w 0x25c00388dc812f 0x9c41328079008e 0x18246ec400784ea 0x1c33c81170aaa)) (q (w 0x1e023827500f2 0x2374055827101d1 0x1a9c3f28975008e 0x9d40038bab04ca) (w 0x1b9433783dc80f3 0x215446a82b7076e 0x34445485171106 0x13e403f80170d72))) (q (q (w 0x1f943f389890012 0x2f45d582710d4e 0x1a9c3f389890012 0x11c33c80ef1756) (w 0x9d40038bab04ca 0x1e01688dd00f2 0x2416e802d04ae 0x16b41ff4007800e)) (q (w 0x386402b88c4808f 0x3bb43cd88e9107e 0x25d42a880f111ba 0x13541f786e880af) (w 0x11bc061872f03aa 0x272405f86bb0a92 0x2414284ff15ce 0x1db44c488c500f3)))) (q (q (q (w 0x1fbc3d889d30fce 0x99435487e500ae 0x15e0048271000e 0x22a4462832d1105) (w 0x154413888dd00ae 0x274c3d8807880af 0x1fbc46289890eda 0x10435287e70fca)) (q (w 0x14a02bc057000e 0x1c043c3871903da 0x2243c880cd003e 0x18ac0d281f080a7) (w 0x674103809c80f3 0x31c1634097835e 0x127417e8c231086 0x1adc15584f91b92))) (q (q (w 0x25c05a8079011a 0x1544103806900ae 0x5f435387e71312 0x99413a800901e2) (w 0x188a034c271000e 0x3e641558dc905fa 0x7c446285a509fe 0x9d400c80690c56)) (q (w 0x262402d800700ae 0x1c00c86a70fce 0x172034c06904ea 0x22a43548271065a) (w 0x154446e88c500d2 0x1ec401b885480bb 0x1f943f7897b13a6 0x22435280c10fce)))))) (q (q (q (q (q (w 0x174454826504e2 0x237201bc00700d2 0x83c3548039010a 0x181401b85d110aa) (w 0x2414281f1118a 0x22a413280570b62 0xa1c003806900ba 0x14a01bc05d00d2)) (q (w 0x1a9c7cc87e70eda 0x22406086370c72 0x141423481f10c0a 0xd201cc0071152) (w 0xd635387e512ea 0x235c31c891308b5 0x26244ba8da51232 0x119c44187e70fca))) (q (q (w 0x2ac45488dd0d4a 0xdc13880070aa2 0x1bec39b815080a7 0x94c008818d0472) (w 0x11bc18e8a4d02ce 0x220c42a88d31076 0x1bc446b8639147a 0x1c0448e8f0fda)) (q (w 0x994029827504e2 0x14e00388d68023 0x254402bc91301ad 0x25d423388830b16) (w 0x25ec65887e513a6 0x26241ab8011011a 0x9c407b86a50fce 0x44094405d8aee)))) (q (q (q (w 0x326441d406981ee 0x235c4698a3d10aa 0x1ae41558dc9029e 0x1f9c3f689890de2) (w 0x9c400382651d1e 0x4613a80f70022 0x44454805d00a5 0x174008806880bb)) (q (w 0xdc05588a88023 0x15c138888280bb 0x162c658835712a2 0x25ec4c4897513a6) (w 0x119c04687e70fca 0x14c02e85770d4a 0x3694489801c80af 0x22a446e86391106))) (q (q (w 0x1f944ba89890aa2 0x2ac13886a90fce 0x640298057006e 0x1312029c00704ea) (w 0x1a9a02bc5a5091a 0x15c01c405d822a 0x1c008862b03e2 0x19a008c0530012)) (q (w 0x4140c88005001a 0x235c51e883b010e 0x53c17e82a70542 0x1ae420882ab1b92) (w 0x13e44c486f11f02 0x1a9c53887e70fda 0x9c4003800904ea 0x9940088053006e))))) (q (q (q (q (w 0x3602980110252 0x3400382750031 0x1aa408a88dc800f 0x1e003802c801b) (w 0xa8c03582950269 0x4646ad826f004e 0x1c0718125026e 0x235c008c2070012)) (q (w 0x5ec4734037802e 0x8e411d80da8073 0x156c2af8099199a 0x20ac53d807508de) (w 0x98c44180e910c2 0x248c4e9826f0072 0x1c35387e512ea 0xde01b80170c0a))) (q (q (w 0x5c01b802111ad 0x22c0aa8172806f 0x81c2a3822d0056 0x1e4c418860d118a) (w 0x19e400b800911ba 0x84c638405391a6 0x8e411d8ed71916 0x1d42da83850132)) (q (w 0x220c13188550162 0x11bc0b1896b04de 0x274c37a80530aa2 0x1fc43de89751246) (w 0x234c35287ed0fca 0xdc31b8639103e 0x5bc46a4037800e 0x3b2c0eb40539106)))) (q (q (q (w 0x19e76888dd11aa 0x234c46e818711a9 0x6b442a406991ae 0x21e40f808591ba) (w 0x2cf4047829d0195 0x81c13188551676 0x212044c009000e 0xaac4e9808904c6)) (q (w 0x1a9c04684f90fca 0xdc003881f14e2 0x14c46e408584de 0x14e3f2897511a6) (w 0x9bc04282630d4e 0xd7c4b5870a810b 0x234c44181631b2e 0x1424285881f11ae))) (q (q (w 0x1f9453887d713a6 0x1c01086a90fda 0x2142a8826f006e 0x1c2c0b688548113) (w 0x23540b1896b056e 0x1ae440f88d31106 0x142c4c487bd13a6 0x1f9c3f687e50a12)) (q (w 0x22467e86a714e2 0x9bc01b80070012 0x24a01bc0850aa2 0x2a1c3f381d507f2) (w 0x2414286a51f32 0x32fa042c4690a0a 0x276a044c303037e 0x234c46e88d51d96))))))) (q (q (q (q (q (q (w 0x1ada047c2bb0392 0x1f9c4c48505010a 0x145c04740858d4a 0x26243e080bb0a32) (w 0xa14352808d0fce 0x1ada047c0170012 0x369415b84871a7e 0x220c237850519ce)) (q (w 0x1a943f3898912f6 0x2dc13180a08127 0x19e4454809301c6 0xdc30280938012) (w 0x311c46b409784de 0x7544ce861b003a 0x3e6446e809f1c8a 0x25d400482850d6e))) (q (q (w 0x25ec1e884670fca 0x22a435287e71312 0xbb408888d68133 0x1c40f88dd0d6a) (w 0xa5c1c288d2813b 0xadc380890b18a6 0x3474441809d011a 0x98c42a80750262)) (q (w 0x119c1e880990a2e 0x1bd404b881f1152 0x25ec4c4892313a6 0x1a943f387e50fe2) (w 0x1d61378037000e 0x22a428b80c511b9 0x26243de89750176 0x1f9c3f687e5134a)))) (q (q (q (w 0x9bc01b86a5011a 0x22a203ac075002e 0xd240144097806e 0x1ba43c3872f01e6) (w 0x339435b83f9003e 0xadc4bd89890eda 0x3e6454387e70572 0x2414286a5010a)) (q (w 0x25c00fc4690a0a 0xa603a85510c0a 0x1aac3f389890271 0x1d40148551012f) (w 0x15744684029806e 0x10ba01bc00701be 0x4646ad82a705fa 0x237203ac207026e))) (q (q (w 0x10d47cc82ab092e 0x1f944ba876d0012 0x2760148e8f0fce 0x27e258848d0441) (w 0x211c41581611145 0x165a055c417000e 0x88404f8b0b01a6 0x13e405584b108ba)) (q (w 0x1fb43de877f0de2 0xe404e857d13a6 0x181433c8e8f0fca 0x2c6004802900ea) (w 0x18941e4846f09b5 0x386c0dc82a70136 0x18ac15580ab013e 0x1db405880c91f32))))) (q (q (q (q (w 0x1fb43de877f0de2 0x2742be87e713a6 0x19e474787e50072 0x2401480750c0a) (w 0x269403d88b48073 0x22a203dc6a5003e 0x35407f409b803e 0x27646e80390052)) (q (w 0xc8a04fc2c509a5 0x239c415892302ce 0x2a3c3f2825b108e 0x151c03182df1d1e) (w 0x22410f8301122e 0xe4014832b057a 0x2dc1068119000e 0x83404e40ab8012))) (q (q (w 0x2760558009016e 0x27403f809f0739 0xe404d80090232 0xec10b40398c0a) (w 0x19cc48988e08077 0x44c20489b50076 0x207c46288dd023a 0x11a03fc883000e)) (q (w 0xaf4040842f05fa 0xe8402c4047840e 0x20ec46b8fad0436 0x1fc437a87ed0fae) (w 0x1a943f289751a12 0x1bd403f857d00b3 0x26243f787b10fe2 0x11c44187e7134a)))) (q (q (q (w 0x1a943f289750012 0xe40148007103e 0x2582023c8dd11a6 0xac10687eb04f2) (w 0x22415e809909f2 0x1a9419580030012 0x92001c039008e 0x238441e8d97008a)) (q (w 0x25ec4c483d100b2 0x207c01486a50fce 0x1fc2be88dd000e 0x11c45480031106) (w 0x26244ba87b10dea 0x1f943f787f1134a 0xe01c86a50fce 0x1dc0b382ff0645))) (q (q (w 0x6b40b1884711ce 0x1f9449189d3001e 0xcac13088551d1e 0x207c0048029050a) (w 0x3e00180070072 0xf4c00d85090145 0x8140008b7b0f0a 0x2bec4ce82ef00e2)) (q (w 0xa1467c8d010aba 0x58c23789750012 0x1f943b688dd13a6 0x3c4418e8f0fce) (w 0x1c40f86050052 0x25457140018006 0x234c46e88d51d96 0x1f944ba8ed1002e)))))) (q (q (q (q (q (w 0x410386ab0fce 0x22d412188aa8007 0xcac0478009050a 0x3e01480010006) (w 0x400b8a630191 0x154052401b8052 0x3c01480030036 0x5c033400391ba)) (q (w 0x403480030002 0x21540b38cc28003 0xa1415d883b11a6 0x1544064850b0a12) (w 0x262435c87ed0de2 0x467e8e8f0fce 0xe00b80290012 0x33f4001832b020d))) (q (q (w 0x8401480070012 0x56c217400f8002 0xc1c57080cf0822 0xa40048001057a) (w 0x1ce40a88c9a8037 0x1c2c380816902ca 0x6c40b1896b18e2 0x220c46b8a3d1b2e)) (q (w 0x154440f883b11a6 0x1ef4378800f0002 0x1bd43f289d30fda 0x1c00d86a50fe2) (w 0x1544302809b0052 0xcac00140018002 0x1fb43eb81fb0002 0x3c00080171d1e)))) (q (q (q (w 0x1ac0cb40018052 0xbc246897f08fa 0xb0401e40038312 0x5040118ae71c82) (w 0x13e4123847d039e 0x18ac5858a7100d6 0x1f9c3f289890006 0x62413782610d4e)) (q (w 0x16c430285a50112 0x2415e86790002 0x320c1c5829c8007 0x2d42f48e410b9a) (w 0x20ec0bb8896801f 0x3c00dc855103e 0xbf40dd8247009a 0x1c15e8917197e))) (q (q (w 0x24000826f04c2 0xf042498246801f 0x64c229838d0282 0x3afa012c5e91c82) (w 0x94053806f0a8e 0x3c16f897f0606 0x4c00482bd04c2 0x2ec27c87e512ea)) (q (w 0x1c35287e71312 0x80c001800104de 0x3e19586a5134a 0x18a00dc0070035) (w 0x308c65f82c70606 0x134123849d05fa 0x2415e82070036 0x274c043401b89f2))))) (q (q (q (q (w 0xa600386a50fca 0x262413080bb0036 0x3c09686a50fce 0xe000800304de) (w 0xc195807b0121 0x5ec45a400f8c0a 0x62400780dd003e 0x16c400486050b4a)) (q (w 0xc35287e50cf2 0xc041800f8002 0x20ec5b088968037 0x7340e88227103e) (w 0x49c45485170576 0xcac00482850036 0x34427c87ed0de2 0x1a943f389890176))) (q (q (w 0x4c0008017011a 0x1c001800f04de 0x3c04288a8801f 0x1d2001c32b0006) (w 0x51a007c0090022 0x3c00087a300ba 0x9ec08340118006 0x13fc025401b800e)) (q (w 0x19e42d8801b007a 0x7e00780090c0a 0x12c413981930045 0x8e2d281891c36) (w 0x1694262817f1469 0x262400f8023020e 0x4c35387e70fca 0xc003800f0022)))) (q (q (q (w 0x24a008c0090002 0x7e00886050006 0x1adc11e80fb0141 0xc05b80dd031e) (w 0x262400485a50312 0x400886a50fce 0x1814008809b003e 0x5e41da80328023)) (q (w 0x274c01b401f853a 0xce0b5817a805f 0xadc48588dd12ea 0x169c14e803e806f) (w 0x81c3508eb10b96 0xf653884f90073 0x240008011002e 0x242c0b588d4807f))) (q (q (w 0x25d446e8883056e 0x262435c80d10fca 0xfc28486a70fce 0x4400b800314e2) (w 0x25d407588d4807f 0x1a943f389890fca 0x237400b808d056e 0xfc45480031106)) (q (w 0x8c454d40038022 0x8fc2a3875d151e 0x1c044840b01b2 0x2008c5a50012) (w 0x244c01a403f81ca 0xd741208072806b 0x13140e0818102be 0xa4022c0090b4a)))))))) (q (q (q (q (q (w 0x13a01fc001007e 0xc023c26304de 0xf4000404b807e 0xf601f8009002e) (w 0xca026c2fd197d 0x111a019c975006a 0x23d4520846f02c6 0xcc423882b11de)) (q (w 0x220c15b86e51216 0x142c28487d713a6 0x29c414587ed0fca 0x42d880070d4e) (w 0xf401f80170006 0x98401440338096 0x2072014c03d0066 0x161c2a3818b1486))) (q (q (w 0x13e428780d90056 0x224205862b0d6e 0x235a019c009000e 0x73446a83971efe) (w 0x3c9201ac5170576 0xf62d2815502ea 0xfe27c802b14c5 0x85410e805f03b1)) (q (w 0x22c0a18109073a 0x210c58782a30372 0x2d401f8f990556 0x98c3158079194e) (w 0x83413780030052 0x12e0048001007a 0x23740c585410351 0x347c1408628809f)))) (q (q (q (w 0xc84027802b037e 0xaac27c808b0a8e 0x834025808d0d6e 0x98c3f289d31246) (w 0x1a943f3898904de 0xf42d28029000e 0x181404d80090002 0x98c10c404b8052)) (q (w 0x1a94001804b04de 0x1fac13c8b288097 0x13e15e820d0382 0xcc01580111169) (w 0x1adc27c8261009e 0xaf4044840b0c56 0x274c3f389890006 0x401486a50fca))) (q (q (w 0x3e62008c0090096 0x40c155820d007e 0x329c05a83130546 0x24000862b00f2) (w 0x234155811e8057 0x41c00480010056 0x1c01480030022 0xa4302809b0096)) (q (w 0x347c03182a88023 0xeec1bb83e88057 0x164423083fd0852 0xfe7e982c70526) (w 0x18c0c1831104bd 0x298c0158d15007e 0x2413084f9000e 0xfe55088dc8057))))) (q (q (w 0x9f47e9810b0b21 0x8340c0803f00da 0x1c130802b0d3e 0xd2015c00909f2) (w 0x3c1c0688009050a 0x1f5c00889890176 0xc35287e70fda 0x77c014832b1152)) (q (w 0x12c3f289750056 0x2ec0018f070556 0x1a943f389890022 0x2ec2aa80010052) (w 0x1a943f389890022 0x38052 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126452226793576),(1,139646366326888),(2,734173611150237787),(3,1253497),(4,1523833),(5,77076142006661542897844315),(6,1144019870683177051),(7,1085496717107732570),(11,15704498285),(12,16107503721),(13,596758131850810791253639495801),(14,38388007003765190928203804),(15,314458296034978695142468728495413690327130),(16,17114734827),(17,4888642616122284777855728384802907),(18,40047679137064060270270068101232263304),(22,124),(23,124830962830106286950711387),(25,4237607133049524378460204054477360456398487637),(27,68626547323954472970786660819115941916),(28,8634116678970567516250),(29,4683673779377758676257256487026362405643091998),(30,1058472918575816867),(32,16108011625),(33,120),(34,1058472920320761977),(35,1144046262452297849),(36,1720444883825049647),(38,869299194237878437),(39,8671010162168842117210),(40,4464521940138549551129),(41,13909989074540651086006),(43,1062978720179593403),(45,208922242547803),(48,4888617851577920731869534521327706),(50,113949523594892504237842496),(55,8191345279406614052954),(62,8892389113148112068698),(64,15168348250),(69,71032583247635570348015706),(75,8634031058344670462043),(77,7821982503733839069275),(83,123159866572952),(84,5152328797459411937913858883002458),(86,1044962120431902883),(87,102814874558554),(89,8670987645269813985434),(90,102815008776282),(92,42207877481546777065120404628751458394),(93,208922913775708),(99,15034212527),(110,8892389113148044836954),(114,129208120156250),(115,596756922703661779535351324855),(116,1720480622986649691),(118,68727597662268),(122,68629103177456618769806565131954864172),(128,16107765865),(131,105565331456152),(137,1720444883153985567),(138,1697962624849797211),(150,8892371098751280423105),(151,11275214953),(163,16175161470),(165,128651250049116),(177,188022595510297),(201,8892371093803075444872),(208,60452785013859408625475689),(215,102815948292244),(218,9408897950511386812585),(227,1053965466496606299),(233,207272975106139),(242,15033270363),(255,70126220946841422679056553),(256,15435964521),(259,14295916634),(261,128657692532857),(262,14161297498),(272,990910679573143714),(275,596757829619409930791941292168),(287,16108069021),(293,123709890863194),(294,13909417057455665012800),(300,63478344428853673645668469183896338460),(310,63145226373709960885200927132364423212),(325,8855491066420987232316),(333,113813078171738),(334,873801142919979098),(338,12987516717777248026689),(340,999920077649428570),(366,17114603707),(400,103370979861329241501843520),(433,8523341629039725543619),(438,574472490285780533497394913416),(461,15385147569005946118168),(462,123709890592858),(465,63478344428853673424253514697448718366),(488,1711554783766814749),(524,113945723119710775928307791),(528,4132561623149070229532),(569,123160269275294),(574,869297543963754644),(596,111225344855154133039587375),(610,129207784612002),(653,29017651170518961221894172),(680,2089050),(700,68727597604941),(709,227057674657871),(741,127008828465301),(898,4132561623149539852316),(901,2878034374362090684444),(977,1085496718316200105),(984,3514721),(1003,3481969),(1057,76773873942032803559751850),(1157,213310356422684),(1161,1720444884227727407),(1163,106115624296602),(1164,210015244263455),(1192,1720563082667376671),(1199,927844339186753694),(1210,3383679),(1213,3416405),(1215,113262651236539),(1220,3416445),(1232,9371950397727291392174),(1234,3449209),(1257,3383639),(1259,1720444882952658999),(1329,123159530414173),(1336,563016481123401820),(1373,38387859321729511347200025),(1414,1058458075168858268),(1420,68727597793340),(1422,1085495068512084144),(1459,129205368479907),(1482,846827762516191715241158180976),(1493,109962438058089),(1536,8707723493685574607012),(1550,1531274456948449348),(1601,8523323606392395554974),(1623,1720444884227989583),(1631,106115624296618),(1641,1751970081485447198),(1650,1531292598890307604),(1651,1711436583985127484),(1679,103366643802266),(1709,13691756731),(1739,563016481458626605),(1773,563016481123344469),(1794,1711436585126027349),(1826,4021732516828828614684),(1827,126455112474729),(1889,15033426015),(1932,117111008805013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x46113830500c1 0xb7400b81d30d4d 0xc2a880090042 0x2cc18c80048053) (w 0x15c262823f16ce 0x1542002c5510b4a 0xa400280170016 0x2e00480030002)) (q (w 0x106415b84a90e15 0x235c441816308de 0x1fb43eb881f11aa 0x34435387e513a6) (w 0x2c53885090516 0xa40028017000e 0xc2a880090002 0x1544302809a8003))) (q (q (w 0x404b80010006 0x601680030aa2 0xe06e82c500f9 0x142005c2ef0091) (w 0xfe4722402988d2 0xa840578b0c8057 0x96201acd5b0546 0x32bc089803b0236)) (q (w 0x1944898d9704da 0x26244bd89a5172a 0x1f944e989750fce 0xee00387ef0f62) (w 0xfe000826f1c8d 0x12600082631c8d 0x3c024803f0019 0x1aa2025c0010082)))) (q (q (q (w 0xfc025804900a6 0x5c16e81e48093 0x2402485510042 0x1c12024c0010082) (w 0x18140ea857907a2 0x298c05d80ed0d6e 0x402488a90402 0x1aa43f3898912f6)) (q (w 0xa4210404b805a 0xe6c60e8ce71c0a 0x2430280030a0a 0x1aa43f3898912f6) (w 0x220c15b83a28053 0x119c2c5895111aa 0x12c01480171632 0x1f944c4897513a6))) (q (q (w 0x10446e86a90fce 0xb402488a90402 0x52a01fc03f0002 0x1544010804b8a0a) (w 0xb402488a9007e 0xaa201fc0010082 0x10668f82a31342 0x12601f85cb0101)) (q (w 0x12741d981990d25 0xaac0248499048e 0x81c00085d11632 0x2b411481c48093) (w 0x11cc2198b1d1086 0x1c053806f018e 0x10405a80010ba2 0x9bc103800f04c6))))) (q (q (q (q (w 0x7a028c03f0012 0x9c11481a102ea 0x1442be851b07d6 0xadc02080b5015e) (w 0x220c58c82ab01a2 0x427c8049002a 0x98c00b82070906 0x1c004803f001e)) (q (w 0x56007814b04de 0x1140a381150d51 0x1f9200fc26f007e 0x5c3548b19006e) (w 0x142c2848883003e 0x9bc33c803f0b62 0x1c40f4037802a 0xdc00f814a8083))) (q (q (w 0xcc01f4015802a 0x1f944e987e71312 0x93401787e4803f 0x2a405c402f8d52) (w 0x174400480030f46 0x9bc00a803f0002 0x235448c8cd28007 0x262407a82ed0d9a)) (q (w 0x1aa43f289750fce 0xadc485826311ba 0x52c58c85170a32 0xc00b88831152) (w 0x2312001c26f002a 0x22a40208abb0052 0x5433c81471106 0x22a201bc00304de)))) (q (q (q (w 0x5400180370096 0xb7401081c68007 0x2400180158aa2 0x86072803e8007) (w 0x98c010826f0019 0xfc1068032801b 0x3074066802a8043 0x33942828ce70d6e)) (q (w 0x24142832b0042 0xae4eb83208043 0x5643158c011085 0x1adc6ad80350372) (w 0x22c27c824b073a 0x83401d802b0a8e 0x98c004803d0006 0x1f9c4c48007007e))) (q (q (w 0x3a43f289d312ea 0x25d44e9802111ba 0x1f9c3f2897b1312 0x215400688a90d52) (w 0xfc004803d04c6 0x340018046801b 0x13e40ff805a801b 0x1aa43f389890d6e)) (q (w 0x15442e88005002e 0x404006803f0012 0x22002c0030002 0x14140a5803f036a) (w 0x408080051152 0xe00685510006 0x8c017832b0035 0x4c0048045001e)))))) (q (q (q (q (w 0x2eac01f88dd000e 0x1600180010032 0x1aa4017804f003d 0x4bc19582610052) (w 0xfc00c800911ba 0xc00080051152 0x298c76182a4801b 0x1aa43f780650f62)) (q (w 0x14454800d0052 0x23740978019000e 0x257a002c0030002 0x25fc48b8cbf016a) (w 0xe2c1b6829b004e 0x1ac2498f1906c6 0xfc00085d10b96 0xa72006c2070012))) (q (q (w 0x11f424e81af06de 0x81c0048221001a 0x347c012897e801b 0x9840038013122e) (w 0x2415e8bab007e 0x320a007c0010032 0xfc004897f009a 0x6c01880248037)) (q (w 0x13e4006800f016a 0x4b4130814b005e 0xfc004832b057a 0x2eac00c80070026) (w 0x14001800111ba 0xe4002820a801b 0x3e002803f0012 0x3e0078005038d)))) (q (q (q (w 0x12c40c9820b01cd 0x64009803f001e 0x1c00280011756 0x1c00681070006) (w 0x44462400d8006 0x246ed814b0a0a 0x5c5d580190026 0x22a4003803f000a)) (q (w 0x1e0018001001a 0xadc46a800b0039 0x1f9406889751106 0x1c58c86a90296) (w 0x1400b800d1152 0x2400c801511ba 0x10c01680030002 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h44 h50 h58 h59 h61 h64 h89 h90 h92 h107 h114 h119 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1269 90)
  have u28 := (R u92 Z1375 92)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1142 71),(R u70 Z1940 70),(R Z2697 u114 114)⟩,⟨⟨Z512,Z4094,Z512,Z512⟩,(R u92 Z1421 92),(R Z2112 u107 107),(R Z2881 u64 64)⟩,⟨(R u71 Z721 71),Z1561,Z2333,Z3375⟩,⟨Z939,(R u43 Z1751 43),(R (R Z2458 u44 44) u64 64),Z3658⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4026,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1193,(R u7 Z1974 7),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z599,Z4111,Z599,Z599⟩,(R (R Z1476 u89 89) u125 125),(R u43 Z2183 43),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨(R Z761 u8 8),Z1582,Z2358,Z3427⟩,⟨Z1000,(R Z1820 u44 44),(R u57 Z2505 57),Z3733⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4044,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u92 (R u90 Z1306 90) 92),Z2025,Z2783⟩,⟨⟨(R u6 Z638 6),Z4138,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1510,Z2268,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z821 65),(R u92 Z1630 92),Z2378,Z3512⟩,⟨Z1048,Z1848,Z2623,Z3803⟩⟩,⟨⟨⟨Z454,Z4076,Z454,Z454⟩,(R u92 (R u90 Z1402 90) 92),(R Z2060 u72 72),Z2813⟩,⟨⟨(R u70 Z677 70),Z4154,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1535,Z2306,Z3318⟩,⟨Z902,(R u65 Z1685 65),Z2396,Z3613⟩,⟨(R u70 Z1097 70),Z1890,Z2665,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1153 71),(R u70 Z1947 70),Z2704⟩,⟨⟨Z527,Z4098,Z527,Z527⟩,Z1430,(R (R Z2140 u44 44) u58 58),Z2897⟩,⟨(R u71 Z729 71),Z1565,Z2337,Z3382⟩,⟨(R Z949 u67 67),(R Z1769 u3 3),Z2470,Z3689⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4030,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1202,(R u71 Z1988 71),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z610,(R (R Z4116 u50 50) u114 114),Z610,Z610⟩,(R (R Z1480 u89 89) u125 125),(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z778,Z1586,Z2362,Z3439⟩,⟨Z1022,Z1826,(R u121 Z2529 121),Z3758⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4063,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1334,(R Z2035 u8 8),Z2794⟩,⟨⟨(R u6 Z647 6),Z4142,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1514 90),(R Z2273 u107 107),Z3231⟩,⟨(R u65 Z834 65),(R u1 Z1647 1),(R u43 Z2383 43),Z3572⟩,⟨(R u6 Z1065 6),Z1852,(R Z2643 u119 119),Z3817⟩⟩,⟨⟨⟨(R u90 Z463 90),Z4081,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u92 Z1406 92),(R u57 Z2070 57),Z2818⟩,⟨⟨(R u7 Z691 7),Z4158,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1539,Z2315,Z3327⟩,⟨Z911,Z1704,Z2410,Z3618⟩,⟨(R u70 Z1103 70),(R Z1901 u69 69),Z2679,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4017,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1170,Z1952,Z2712⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4102,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1450 u61 61),Z2156,(R (R Z2909 u119 119) u128 128)⟩,⟨Z745,Z1571,Z2342,Z3388⟩,⟨(R Z977 u28 28),(R (R Z1794 u67 67) u107 107),(R Z2484 u128 128),Z3708⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4035,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1212 u72 72),(R u71 Z1999 71),Z2757⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,Z1485,Z2260,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨(R Z787 u72 72),(R (R Z1609 u28 28) u64 64),Z2367,Z3469⟩,⟨Z1032,Z1833,Z2594,Z3762⟩⟩,⟨⟨⟨Z434,Z4068,Z434,Z434⟩,(R (R Z1345 u28 28) u59 59),Z2042,(R Z2804 u114 114)⟩,⟨⟨(R u6 Z653 6),Z4146,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u90 Z1519 90),Z2281,(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R (R Z870 u2 2) u26 26) u50 50),(R u65 Z1670 65),(R u43 Z2387 43),Z3578⟩,⟨(R u6 Z1074 6),(R Z1874 u5 5),Z2647,Z3826⟩⟩,⟨⟨⟨(R u43 Z478 43),Z4085,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u92 (R u90 Z1413 90) 92),(R u57 (R u43 Z2078 43) 57),Z2823⟩,⟨⟨(R u7 Z700 7),Z4162,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1544,(R Z2325 u125 125),Z3335⟩,⟨(R Z924 u3 3),Z1724,Z2418,Z3633⟩,⟨(R u7 Z1118 7),(R u6 Z1918 6),Z2683,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4021,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1178,(R u7 Z1967 7),(R Z2725 u61 61)⟩,⟨⟨Z575,Z4107,Z575,Z575⟩,Z1456,(R Z2166 u122 122),(R u57 Z2927 57)⟩,⟨Z752,Z1576,Z2348,Z3415⟩,⟨(R u92 Z988 92),Z1799,Z2488,Z3719⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4040,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1231 57),Z2016,Z2768⟩,⟨⟨(R Z627 u69 69),(R (R Z4133 u50 50) u114 114),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1497,Z2264,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z795 1),(R u92 Z1614 92),Z2372,Z3491⟩,⟨Z1039,Z1839,(R Z2616 u59 59),Z3786⟩⟩,⟨⟨⟨Z448,Z4072,Z448,Z448⟩,(R u92 Z1353 92),Z2049,Z2809⟩,⟨⟨(R u70 Z668 70),(R (R Z4150 u50 50) u114 114),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u90 Z1525 90),(R Z2300 u61 61),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u90 Z882 90),(R u65 Z1679 65),Z2392,Z3596⟩,⟨(R u70 Z1089 70),Z1883,Z2655,Z3830⟩⟩,⟨⟨⟨(R u43 Z493 43),Z4089,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u92 (R u90 Z1417 90) 92),(R u121 Z2098 121),Z2859⟩,⟨⟨(R u7 Z706 7),Z4166,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1552,Z2329,Z3351⟩,⟨Z931,(R (R Z1744 u66 66) u114 114),(R Z2433 u107 107),Z3651⟩,⟨(R u7 Z1127 7),(R u6 Z1924 6),Z2693,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3880,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1144 71),(R u70 Z1941 70),(R Z2699 u114 114)⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R (R Z4095 u50 50) u114 114),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u92 Z1426 92),Z2117,(R Z2883 u64 64)⟩,⟨(R u71 Z723 71),Z1562,Z2334,Z3376⟩,⟨Z942,(R u43 Z1754 43),(R (R Z2460 u44 44) u64 64),Z3661⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4027,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1194,(R u7 Z1976 7),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R Z601 u5 5),Z4112,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1477 u89 89) u125 125),(R u43 Z2185 43),Z3052⟩,⟨(R Z763 u8 8),Z1583,Z2359,Z3432⟩,⟨Z1004,(R Z1823 u44 44),(R u57 Z2506 57),Z3735⟩⟩,⟨⟨⟨Z391,Z4045,Z391,Z391⟩,(R u92 (R u90 Z1307 90) 92),Z2028,Z2787⟩,⟨⟨(R u6 Z641 6),Z4139,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1511,Z2269,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u65 Z824 65),(R Z1637 u128 128),Z2379,Z3514⟩,⟨(R Z1051 u69 69),Z1849,Z2624,Z3805⟩⟩,⟨⟨⟨(R u90 Z457 90),Z4077,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u92 (R u90 Z1403 90) 92),(R Z2061 u72 72),Z2814⟩,⟨⟨(R u70 Z679 70),Z4155,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1536,Z2307,Z3319⟩,⟨Z903,Z1687,Z2398,Z3614⟩,⟨(R u70 Z1099 70),Z1892,Z2666,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3884,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1158 u119 119),(R u70 Z1949 70),Z2706⟩,⟨⟨Z528,Z4099,Z528,Z528⟩,Z1434,(R (R Z2141 u44 44) u58 58),(R (R Z2906 u119 119) u128 128)⟩,⟨(R u71 Z730 71),Z1567,Z2339,Z3384⟩,⟨Z957,Z1775,Z2472,Z3690⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4031,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1204,(R u71 Z1991 71),Z2753⟩,⟨⟨Z612,Z4117,Z612,Z612⟩,Z1481,(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨Z781,Z1587,Z2363,Z3441⟩,⟨(R Z1025 u5 5),Z1827,(R u121 Z2531 121),Z3759⟩⟩,⟨⟨⟨(R Z417 u89 89),Z4064,(R Z417 u89 89),(R Z417 u89 89)⟩,Z1336,Z2038,(R Z2800 u114 114)⟩,⟨⟨(R u6 Z648 6),Z4143,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1516,(R Z2274 u107 107),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z837 65),(R u1 Z1653 1),Z2384,Z3574⟩,⟨(R u6 Z1067 6),Z1860,(R Z2644 u123 123),Z3823⟩⟩,⟨⟨⟨(R u90 Z466 90),Z4082,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u92 Z1408 92),(R u57 Z2072 57),Z2819⟩,⟨⟨(R u7 Z694 7),Z4159,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1540,Z2317,Z3328⟩,⟨Z913,(R (R Z1716 u2 2) u50 50),Z2411,Z3619⟩,⟨Z1105,Z1905,Z2680,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4018,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1172,Z1958,(R Z2721 u61 61)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4104,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1451 u61 61),Z2158,(R (R Z2910 u119 119) u128 128)⟩,⟨Z746,Z1572,Z2343,Z3390⟩,⟨(R u92 Z982 92),(R (R Z1796 u67 67) u107 107),(R Z2485 u128 128),Z3710⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4036,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1214 u72 72),(R u71 Z2002 71),Z2761⟩,⟨⟨Z619,Z4121,Z619,Z619⟩,Z1490,Z2261,Z3158⟩,⟨(R Z789 u72 72),(R (R Z1610 u28 28) u64 64),Z2368,Z3470⟩,⟨Z1034,Z1836,Z2606,Z3763⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z4069,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R (R Z1346 u28 28) u59 59),Z2043,(R Z2805 u114 114)⟩,⟨⟨(R u70 Z661 70),(R (R Z4147 u50 50) u114 114),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u90 Z1520 90),Z2283,(R (R Z3237 u59 59) u61 61)⟩,⟨Z872,(R u65 Z1673 65),(R u43 Z2388 43),Z3579⟩,⟨(R u6 Z1076 6),(R Z1875 u5 5),Z2652,Z3827⟩⟩,⟨⟨⟨(R u43 Z481 43),Z4086,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u92 (R u90 Z1414 90) 92),(R u57 (R u43 Z2080 43) 57),Z2824⟩,⟨⟨(R u7 Z701 7),Z4163,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1547,(R Z2326 u125 125),Z3337⟩,⟨Z925,Z1730,Z2422,Z3635⟩,⟨(R u7 Z1120 7),(R u6 Z1920 6),Z2690,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4023,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1181,(R u7 Z1968 7),(R Z2726 u61 61)⟩,⟨⟨Z580,Z4108,Z580,Z580⟩,Z1457,(R Z2167 u122 122),(R u57 Z2928 57)⟩,⟨Z755,Z1578,Z2351,Z3417⟩,⟨(R u92 Z992 92),Z1805,(R u57 Z2499 57),Z3721⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4041 u50 50) u114 114),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1232 57),Z2019,(R Z2776 u50 50)⟩,⟨⟨(R Z628 u69 69),Z4134,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1502 u26 26),Z2265,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z804 1),(R u92 Z1618 92),Z2374,Z3500⟩,⟨Z1041,Z1842,(R Z2618 u59 59),Z3787⟩⟩,⟨⟨⟨(R u90 Z450 90),Z4073,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u92 Z1354 92),Z2051,Z2810⟩,⟨⟨(R u70 Z673 70),(R (R Z4151 u50 50) u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u90 Z1526 90),(R Z2301 u61 61),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨(R (R Z894 u66 66) u114 114),(R u65 Z1681 65),(R u43 Z2393 43),Z3602⟩,⟨(R u70 Z1091 70),Z1884,Z2656,Z3833⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4090,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u92 Z1418 92),(R u121 Z2100 121),Z2863⟩,⟨⟨(R u71 Z714 71),Z4167,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1553,Z2330,Z3352⟩,⟨Z933,(R (R Z1745 u66 66) u114 114),(R Z2434 u107 107),Z3652⟩,⟨(R u7 Z1129 7),(R u6 Z1925 6),(R Z2694 u114 114),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1148 71),(R u70 Z1944 70),Z2700⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4096,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1428,Z2135,(R Z2884 u64 64)⟩,⟨(R u71 Z726 71),Z1563,Z2335,Z3378⟩,⟨(R Z945 u67 67),(R u43 Z1760 43),(R (R Z2461 u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4028,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1196,(R u7 Z1977 7),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z602 u5 5),Z4114,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1478 u125 125),(R u43 Z2188 43),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z769,Z1584,Z2360,Z3434⟩,⟨Z1013,(R Z1824 u44 44),(R u121 Z2525 121),Z3746⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4046,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u92 (R u90 Z1309 90) 92),(R Z2033 u8 8),Z2788⟩,⟨⟨(R u6 Z642 6),(R (R Z4140 u50 50) u114 114),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u90 Z1512 90),(R Z2271 u107 107),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z828 65),Z1640,Z2381,Z3517⟩,⟨(R Z1053 u69 69),Z1850,(R (R Z2641 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨(R u90 Z459 90),Z4078,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u92 (R u90 Z1404 90) 92),Z2064,Z2815⟩,⟨⟨Z682,Z4156,Z682,Z682⟩,Z1537,Z2309,Z3320⟩,⟨Z905,Z1693,(R u43 Z2399 43),Z3615⟩,⟨(R u70 Z1100 70),Z1895,Z2667,Z3858⟩⟩⟩,⟨⟨⟨⟨Z141,Z3886,Z141,Z141⟩,Z1163,(R u70 Z1950 70),Z2707⟩,⟨⟨Z532,Z4100,Z532,Z532⟩,Z1436,Z2150,(R (R Z2907 u119 119) u128 128)⟩,⟨(R u71 Z732 71),Z1569,Z2340,Z3385⟩,⟨(R Z973 u28 28),Z1778,(R Z2482 u128 128),Z3696⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4033,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1207,(R u71 Z1993 71),Z2755⟩,⟨⟨Z613,Z4118,Z613,Z613⟩,Z1483,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨Z784,Z1590,Z2365,Z3443⟩,⟨(R Z1027 u5 5),Z1828,(R u121 Z2532 121),Z3760⟩⟩,⟨⟨⟨Z421,Z4065,Z421,Z421⟩,Z1339,Z2039,(R Z2801 u114 114)⟩,⟨⟨(R u6 Z650 6),Z4144,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1517,Z2276,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z840 u89 89),(R u1 Z1656 1),Z2385,Z3575⟩,⟨(R u6 Z1071 6),Z1866,(R (R Z2645 u119 119) u123 123),Z3824⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4083 u50 50) u114 114),(R Z469 u66 66),(R Z469 u66 66)⟩,(R u92 Z1409 92),(R u57 Z2074 57),Z2820⟩,⟨⟨(R u7 Z695 7),Z4160,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1541,Z2320,Z3331⟩,⟨Z916,Z1720,Z2412,Z3620⟩,⟨Z1110,(R u6 Z1914 6),Z2681,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4019,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1174,(R u7 Z1962 7),(R Z2722 u61 61)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4105,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1453 u61 61),Z2161,(R Z2911 u128 128)⟩,⟨Z749,Z1573,Z2345,Z3405⟩,⟨(R u92 Z985 92),(R (R Z1797 u67 67) u107 107),(R Z2486 u128 128),Z3716⟩⟩,⟨⟨⟨Z368,Z4037,Z368,Z368⟩,(R Z1215 u72 72),(R Z2005 u119 119),Z2762⟩,⟨⟨Z622,Z4122,Z622,Z622⟩,Z1491,Z2262,Z3178⟩,⟨(R Z790 u72 72),(R (R Z1612 u28 28) u64 64),Z2369,Z3472⟩,⟨Z1035,Z1837,Z2610,Z3764⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),(R (R Z4070 u50 50) u114 114),(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,(R (R Z1347 u28 28) u59 59),Z2045,Z2807⟩,⟨⟨(R u70 Z664 70),(R (R Z4148 u50 50) u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1522,(R Z2297 u61 61),(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128)⟩,⟨(R u90 Z873 90),(R u65 Z1675 65),(R u43 Z2389 43),Z3591⟩,⟨(R u6 Z1077 6),Z1880,Z2653,Z3828⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4087,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u92 (R u90 Z1415 90) 92),(R u57 Z2081 57),Z2829⟩,⟨⟨(R u7 Z703 7),Z4164,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1549,(R Z2327 u125 125),Z3339⟩,⟨Z928,(R (R Z1742 u66 66) u114 114),Z2424,Z3641⟩,⟨(R u7 Z1122 7),(R u6 Z1921 6),Z2691,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4024,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1187 u8 8),(R u7 Z1971 7),Z2736⟩,⟨⟨Z590,Z4109,Z590,Z590⟩,Z1462,(R Z2168 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z758,Z1579,Z2356,Z3420⟩,⟨(R u92 Z994 92),Z1806,(R u57 Z2502 57),Z3722⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4042,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1234 57),Z2022,Z2781⟩,⟨⟨Z633,Z4135,Z633,Z633⟩,(R u90 Z1508 90),Z2266,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u1 Z808 1),(R u92 Z1624 92),Z2376,Z3501⟩,⟨Z1043,Z1846,(R Z2619 u59 59),Z3789⟩⟩,⟨⟨⟨Z451,Z4074,Z451,Z451⟩,Z1365,Z2054,Z2811⟩,⟨⟨(R u70 Z674 70),(R (R Z4152 u50 50) u114 114),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1531,(R Z2302 u61 61),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨Z898,(R u65 Z1682 65),(R u43 Z2394 43),Z3610⟩,⟨(R u70 Z1093 70),Z1886,Z2657,Z3835⟩⟩,⟨⟨⟨Z501,Z4091,Z501,Z501⟩,(R u92 Z1419 92),(R u121 Z2107 121),Z2866⟩,⟨(R u71 Z717 71),Z1555,Z2331,Z3372⟩,⟨Z935,Z1746,Z2435,Z3653⟩,⟨(R u7 Z1130 7),(R u70 Z1935 70),(R Z2695 u114 114),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1150 71),(R u70 Z1946 70),Z2703⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4097,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1429,(R (R Z2138 u44 44) u58 58),(R Z2885 u64 64)⟩,⟨(R u71 Z727 71),Z1564,Z2336,Z3380⟩,⟨(R Z948 u67 67),(R u43 Z1763 43),Z2466,Z3670⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4029,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1198,(R u7 Z1978 7),(R Z2751 u125 125)⟩,⟨⟨Z609,Z4115,Z609,Z609⟩,(R (R Z1479 u89 89) u125 125),(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨Z775,Z1585,Z2361,Z3437⟩,⟨Z1019,(R Z1825 u44 44),(R u121 Z2528 121),Z3756⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4047,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R Z2034 u8 8),Z2793⟩,⟨⟨(R u6 Z644 6),Z4141,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u90 Z1513 90),(R Z2272 u107 107),Z3211⟩,⟨(R u65 Z830 65),(R u1 Z1644 1),Z2382,Z3546⟩,⟨Z1057,Z1851,(R (R Z2642 u119 119) u123 123),Z3816⟩⟩,⟨⟨⟨Z460,Z4079,Z460,Z460⟩,(R u92 (R u90 Z1405 90) 92),(R u57 (R u43 Z2067 43) 57),Z2817⟩,⟨⟨Z686,Z4157,Z686,Z686⟩,Z1538,Z2311,Z3321⟩,⟨Z907,Z1698,(R u43 Z2401 43),Z3616⟩,⟨(R u70 Z1102 70),(R Z1900 u69 69),Z2678,Z3859⟩⟩⟩,⟨⟨⟨⟨Z161,Z4015,Z161,Z161⟩,Z1168,(R u70 Z1951 70),Z2710⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4101,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1445,Z2154,(R Z2908 u119 119)⟩,⟨Z739,Z1570,Z2341,Z3386⟩,⟨(R Z976 u28 28),Z1784,Z2483,Z3707⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4034,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1210 u72 72),(R u71 Z1997 71),Z2756⟩,⟨⟨Z616,Z4119,Z616,Z616⟩,Z1484,(R (R u43 Z2196 43) u59 59),(R u92 Z3098 92)⟩,⟨(R Z786 u72 72),Z1595,Z2366,Z3446⟩,⟨Z1031,Z1830,(R Z2537 u114 114),Z3761⟩⟩,⟨⟨⟨Z425,Z4066,Z425,Z425⟩,(R (R Z1344 u28 28) u59 59),Z2040,(R Z2802 u114 114)⟩,⟨⟨(R u6 Z651 6),Z4145,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u90 Z1518 90),Z2278,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z845,(R u1 Z1658 1),Z2386,Z3577⟩,⟨(R u6 Z1073 6),Z1869,(R (R Z2646 u119 119) u123 123),Z3825⟩⟩,⟨⟨⟨Z474,Z4084,Z474,Z474⟩,(R u92 (R u90 Z1412 90) 92),(R u57 (R u43 Z2076 43) 57),Z2821⟩,⟨⟨(R u7 Z697 7),Z4161,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1543,(R Z2323 u125 125),Z3333⟩,⟨(R Z921 u3 3),Z1721,Z2416,Z3632⟩,⟨(R u7 Z1116 7),(R u6 Z1915 6),Z2682,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4020,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1176,(R u7 Z1965 7),(R Z2724 u61 61)⟩,⟨⟨(R u92 Z570 92),(R (R Z4106 u50 50) u114 114),(R u92 Z570 92),(R u92 Z570 92)⟩,(R Z1454 u61 61),(R Z2164 u122 122),(R u57 Z2926 57)⟩,⟨Z751,Z1575,Z2346,Z3412⟩,⟨(R u92 Z986 92),(R (R Z1798 u67 67) u107 107),(R Z2487 u128 128),Z3718⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4039,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1229 57),Z2011,Z2767⟩,⟨⟨Z625,Z4132,Z625,Z625⟩,Z1496,Z2263,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z792,(R (R Z1613 u28 28) u64 64),Z2371,Z3489⟩,⟨Z1037,Z1838,(R Z2615 u59 59),Z3784⟩⟩,⟨⟨⟨(R (R Z447 u2 2) u26 26),Z4071,(R (R Z447 u2 2) u26 26),(R (R Z447 u2 2) u26 26)⟩,(R Z1348 u59 59),Z2048,Z2808⟩,⟨⟨(R u70 Z667 70),(R (R Z4149 u50 50) u114 114),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1523,(R Z2299 u61 61),(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128)⟩,⟨(R u90 Z876 90),(R u65 Z1676 65),Z2390,Z3593⟩,⟨(R u70 Z1086 70),Z1881,Z2654,Z3829⟩⟩,⟨⟨⟨(R u43 Z490 43),Z4088,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u92 (R u90 Z1416 90) 92),(R u121 Z2096 121),Z2832⟩,⟨⟨(R u7 Z704 7),Z4165,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1550,(R Z2328 u125 125),Z3341⟩,⟨Z929,(R (R Z1743 u66 66) u114 114),(R Z2430 u107 107),Z3645⟩,⟨(R u7 Z1124 7),(R u6 Z1923 6),Z2692,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4025 u50 50) u114 114),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1190,(R u7 Z1973 7),Z2745⟩,⟨⟨Z596,Z4110,Z596,Z596⟩,Z1468,(R Z2169 u122 122),(R u121 Z2942 121)⟩,⟨(R Z760 u8 8),Z1581,Z2357,Z3422⟩,⟨(R u92 Z995 92),Z1809,(R u57 Z2503 57),Z3724⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4043,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1235 57),Z2023,Z2782⟩,⟨⟨(R u6 Z635 6),Z4137,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1509,Z2267,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u1 Z811 1),(R u92 Z1625 92),Z2377,Z3505⟩,⟨Z1045,Z1847,(R Z2620 u59 59),Z3792⟩⟩,⟨⟨⟨(R u90 Z453 90),Z4075,(R u90 Z453 90),(R u90 Z453 90)⟩,(R (R Z1374 u89 89) u123 123),(R Z2059 u72 72),Z2812⟩,⟨⟨(R u70 Z676 70),Z4153,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1534,Z2304,Z3317⟩,⟨Z900,(R u65 Z1684 65),(R u43 Z2395 43),Z3611⟩,⟨(R u70 Z1095 70),Z1889,Z2664,Z3837⟩⟩,⟨⟨⟨Z503,Z4093,Z503,Z503⟩,(R u92 Z1420 92),(R u121 Z2109 121),(R Z2880 u64 64)⟩,⟨(R u71 Z720 71),Z1558,Z2332,Z3373⟩,⟨Z937,(R u43 Z1748 43),(R (R Z2456 u44 44) u64 64),Z3656⟩,⟨(R u71 Z1139 71),(R u70 Z1938 70),(R Z2696 u114 114),Z3878⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
