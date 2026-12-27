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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1884262) (lf 548883) (lf 548883)) (lf 1396149973036711958) (lf 981901281160872082) (lf 679987)) (node (lf 1261021641035644936) (lf 12953559213) (lf 68725987057749) (lf 3162395)) (node (lf 53330676293663) (lf 13624729795) (lf 1013431976714764448) (lf 3342701)) (node (lf 102816082665643) (lf 6241755205) (lf 1630361895557480490) (lf 102266795671606))) (node (node (node (lf 1679533) (lf 138554572243056) (lf 1679533) (lf 1679533)) (lf 1581209) (lf 6376022087) (lf 208915598639164)) (node (lf 120409073885339) (lf 69823350956079) (lf 139103322218709) (lf 3391803)) (node (lf 6644129827) (lf 1630279) (lf 1892455) (lf 3424633)) (node (lf 7315267629) (lf 6376005711) (lf 139104396091627) (lf 123157785346106))) (node (node (lf 10403111059) (lf 32439015923739) (lf 1008925627771322520) (lf 3195139)) (node (lf 10805813403) (lf 140200686117023) (lf 6510338079) (lf 3244363)) (node (lf 56627600613411) (lf 12101532530700077023240) (lf 62129454243913) (lf 3408255)) (node (lf 3288719399) (lf 53331750395977) (lf 17114734823) (lf 136352327729216))) (node (node (lf 1677910035) (lf 68723839311931) (lf 120410684874907) (lf 3293453)) (node (lf 4228112407) (lf 35738356162593) (lf 140202699612367) (lf 3342687)) (node (lf 819750800968704162) (lf 12175328513094859710530) (lf 136905372803241) (lf 136349643374616)) (node (lf 132503030833321) (lf 1080987069898670284) (lf 1144046262184165550) (lf 128657088397396)))) (node (node (node (node (lf 1597603) (lf 2064508) (lf 1597603) (lf 1597603)) (lf 12819292327) (lf 1531270608053633044) (lf 2039929)) (node (lf 14563942553) (lf 139101174472861) (lf 68725718556749) (lf 3227941)) (node (lf 53330676293657) (lf 15235375299) (lf 1859683) (lf 3441009)) (node (lf 102816082649251) (lf 13758980293) (lf 15772442795) (lf 119858981978166))) (node (node (node (lf 1433759) (lf 139654889193596) (lf 1433759) (lf 1433759)) (lf 2039961) (lf 188021991850006) (lf 139104060407996)) (node (lf 120409073868947) (lf 69823216705591) (lf 139103053717709) (lf 3375425)) (node (lf 11476983971) (lf 6912794691) (lf 13208337187768711561254) (lf 3539321)) (node (lf 11611234469) (lf 14027448523) (lf 139104127639725) (lf 131953878499386))) (node (node (lf 1220629) (lf 11584834533905444192282) (lf 1794139) (lf 3326211)) (node (lf 12684894365) (lf 140200551866543) (lf 8523604059) (lf 3342673)) (node (lf 30239724199971) (lf 128107668971721) (lf 57731273269289) (lf 3539327)) (node (lf 4228243495) (lf 12396644407632502292552) (lf 17114734767) (lf 123158724870216))) (node (node (lf 3691241495) (lf 68723839311901) (lf 990912328639266970) (lf 3244303)) (node (lf 10805829783) (lf 1441187618913386528) (lf 1144036915530023070) (lf 3514795)) (node (lf 10920940892388331929608) (lf 120410416439491) (lf 1117024664621465768) (lf 102265856147496)) (node (lf 3959873587) (lf 5704933443) (lf 1657386792527921200) (lf 139652204838996)))) (node (node (node (node (lf 145140366901257) (lf 136354877866086) (lf 145140366901257) (lf 145140366901257)) (lf 1499305) (lf 121510599237781) (lf 25233924200)) (node (lf 50031738724379) (lf 1564735) (lf 139103322218715) (lf 3162411)) (node (lf 123705863938201) (lf 1459208065542299714) (lf 7181459523) (lf 3391859)) (node (lf 837765199746654370) (lf 14832771277) (lf 68727060930667) (lf 128655075131446))) (node (node (lf 1204243) (lf 1116998272919339160) (lf 123709622493337) (lf 25636626494)) (node (lf 4093878299) (lf 96111964126363120197550110) (lf 9298167940976408625308) (lf 3547567)) (node (lf 1351717) (lf 127007083520195) (lf 128108608643239) (lf 3391869)) (node (lf 12685025453) (lf 13893198023) (lf 1135039063399415980) (lf 109964048269376))) (node (node (lf 10268876947) (lf 104466222637226) (lf 12765570287955624935450) (lf 3482023)) (node (lf 14832607389) (lf 7084410014100092207262) (lf 8523604047) (lf 3359063)) (node (lf 10846928735012546469922) (lf 8560262138234951729288) (lf 66527500509225) (lf 105563317338136)) (node (lf 1433767) (lf 123709085573321) (lf 17114685647) (lf 131954818023496))) (node (node (lf 100615985488019) (lf 106115557187757) (lf 53332555817037) (lf 3522835)) (node (lf 12819095707) (lf 4765294659) (lf 1585320401457348640) (lf 3424615)) (node (lf 11879653513) (lf 1053955576194228418) (lf 1925227) (lf 123156577386536)) (node (lf 3959840787) (lf 679955) (lf 16175177961) (lf 139652607492186)))) (node (node (node (node (lf 630829) (lf 136355146301546) (lf 630829) (lf 630829)) (lf 16711688375) (lf 990910679573217428) (lf 2072701)) (node (lf 10404368998033204142098) (lf 69823350956091) (lf 121510733455517) (lf 3424567)) (node (lf 1008911880453079192) (lf 112163609419970) (lf 15504007331) (lf 3539315)) (node (lf 3288703019) (lf 15906611405) (lf 68726792478765) (lf 139650191573046))) (node (node (lf 1812127763) (lf 33539064487979) (lf 136904298930377) (lf 17114587327)) (node (lf 6241394717) (lf 140200686117051) (lf 69825498701915) (lf 3342663)) (node (lf 11611218085) (lf 126457663250626) (lf 15503777959) (lf 3506557)) (node (lf 15906349229) (lf 1695943) (lf 16175161575) (lf 1572928))) (node (node (lf 14295441557) (lf 104466155389082) (lf 121510733439179) (lf 3178765)) (node (lf 2214846487) (lf 9371810785588483047582) (lf 140202833862875) (lf 3490135)) (node (lf 100617059377319) (lf 58829979623499) (lf 136904835915977) (lf 1245208)) (node (lf 35737416605737) (lf 132505178579145) (lf 1144046262452797646) (lf 119860995244116))) (node (node (lf 100066162565266) (lf 12685107357) (lf 68725718605909) (lf 3326231)) (node (lf 14966841503) (lf 13356277955) (lf 123710025179297) (lf 3391851)) (node (lf 58827831894059) (lf 7315497035) (lf 1630362445917470794) (lf 131952670539816)) (node (lf 1499191) (lf 14295916739) (lf 132507057856721) (lf 131956428636256))))) (node (node (node (node (node (lf 141841429446674) (lf 1917034) (lf 141841429446674) (lf 141841429446674)) (lf 1396146124410372118) (lf 1744981) (lf 203416228479026)) (node (lf 1261025489527685128) (lf 12953559197) (lf 53332555767837) (lf 3244315)) (node (lf 35736342732825) (lf 14161600707) (lf 1013431976714698912) (lf 3285391)) (node (lf 102815948431523) (lf 7315497029) (lf 15906726091) (lf 105565330604086))) (node (node (node (lf 13691617436) (lf 139654083887216) (lf 13691617436) (lf 13691617436)) (lf 2040001) (lf 6376022039) (lf 16980476124)) (node (lf 102815008776339) (lf 69823350956063) (lf 123709890928797) (lf 3277117)) (node (lf 11208532131) (lf 5302198343) (lf 56631493189671) (lf 3449251)) (node (lf 4094009381) (lf 5302214727) (lf 132507057873101) (lf 1523770))) (node (node (lf 14161207443) (lf 94902964506261946789871642) (lf 1117015867454554264) (lf 3219847)) (node (lf 10537361557) (lf 105015911309487) (lf 69825498701903) (lf 3342667)) (node (lf 30239724216359) (lf 12101532530700077006856) (lf 62129454243881) (lf 3441023)) (node (lf 4228259887) (lf 62127843418185) (lf 16175128783) (lf 138551351017536))) (node (node (lf 2080579607) (lf 68723570860077) (lf 999920078253867210) (lf 3326221)) (node (lf 6375596055) (lf 1441187619047702576) (lf 140202699612319) (lf 3375457)) (node (lf 1035923583082487970) (lf 120410416455883) (lf 132506789159081) (lf 138548666662936)) (node (lf 132504104607917) (lf 1728595) (lf 1144042963649282222) (lf 131955623329876)))) (node (node (node (node (lf 13020446866) (lf 2080894) (lf 13020446866) (lf 13020446866)) (lf 12282290327) (lf 121510330785989) (lf 25233924200)) (node (lf 7969714099905612644488) (lf 16980091053) (lf 68725718556701) (lf 3211559)) (node (lf 10625612834976808796184) (lf 8338874188302428700867) (lf 7181492323) (lf 3457393)) (node (lf 129204361715875) (lf 14832738507) (lf 129207851638955) (lf 123157516910646))) (node (node (lf 1695903) (lf 12953395353) (lf 188022797156374) (lf 139104060407996)) (node (lf 837756402579759250) (lf 69823216705583) (lf 139103053717661) (lf 3408193)) (node (lf 15235080355) (lf 6912860231) (lf 1612345848116068390) (lf 3187075)) (node (lf 12684992683) (lf 14027448519) (lf 139104396091597) (lf 136351925076026))) (node (node (lf 46730922074131) (lf 105016045559963) (lf 51133398278219) (lf 3350935)) (node (lf 14832378013) (lf 140200551866527) (lf 6376087583) (lf 3375445)) (node (lf 56628003266595) (lf 8560262142083443769540) (lf 66528037642313) (lf 92369177608216)) (node (lf 1450159) (lf 12396716465226540220488) (lf 17114685671) (lf 1638472))) (node (node (lf 10256632915856673923090) (lf 11658630518499585654812) (lf 999919527894007962) (lf 3260687)) (node (lf 12819112095) (lf 12953559217) (lf 1843297) (lf 3539297)) (node (lf 10920940892388331913224) (lf 129207314800843) (lf 1080992019110232232) (lf 105564391079976)) (node (lf 3691405347) (lf 5704933395) (lf 1657386792527724592) (lf 123159932829786)))) (node (node (node (node (lf 11275534473) (lf 138553901154406) (lf 11275534473) (lf 11275534473)) (lf 1499289) (lf 119311307415701) (lf 25233924200)) (node (lf 50031738740763) (lf 35738356244535) (lf 123709890977949) (lf 3260715)) (node (lf 123708011454617) (lf 112713432342723) (lf 7181459491) (lf 3424627)) (node (lf 1053937981860438178) (lf 15906513101) (lf 62129722712141) (lf 131953610063926))) (node (node (lf 1543675923) (lf 1531963) (lf 136903762026697) (lf 210015244501054)) (node (lf 6241361947) (lf 106115691405495) (lf 1826911) (lf 3195205)) (node (lf 160531650748450) (lf 127007486189767) (lf 15638257831) (lf 3416479)) (node (lf 15906250925) (lf 14966972619) (lf 1080994218401956012) (lf 116561118134336))) (node (node (lf 117108257235091) (lf 104466222637210) (lf 12765561280206010400794) (lf 3547567)) (node (lf 8117414157133615939732) (lf 9371810785588751548590) (lf 8523603999) (lf 3408215)) (node (lf 10847144907794660253730) (lf 8560262142083443769480) (lf 136905372803303) (lf 109961363914776)) (node (lf 1564847) (lf 132505178595529) (lf 17114685615) (lf 136352864600136))) (node (node (lf 86871620378770) (lf 106115557187741) (lf 68725987057755) (lf 3227925)) (node (lf 14966579355) (lf 5033730115) (lf 1585320401457250336) (lf 3457383)) (node (lf 15637815465) (lf 1053962173398212802) (lf 59930565173323) (lf 1376296)) (node (lf 1548453) (lf 6107586627) (lf 16175177937) (lf 1835104)))) (node (node (node (node (lf 147339658756124) (lf 138554169589866) (lf 147339658756124) (lf 147339658756124)) (lf 12282306713) (lf 972894631594852500) (lf 68726792364093)) (node (lf 120407194837147) (lf 35738356211759) (lf 139103053766861) (lf 3473719)) (node (lf 1008911880453062808) (lf 116561655931074) (lf 15772442819) (lf 3252619)) (node (lf 4094009387) (lf 8707854109071898132676) (lf 68727060930637) (lf 105565599039546))) (node (node (lf 82814444134824463330082835) (lf 33539064487963) (lf 123709622395033) (lf 17114579134)) (node (lf 4093878293) (lf 106115691372703) (lf 53332690034719) (lf 3457353)) (node (lf 94569275629730) (lf 1646665) (lf 1044962122311188646) (lf 3539325)) (node (lf 8707709976289488486564) (lf 1827023) (lf 17114734827) (lf 126456722931776))) (node (node (lf 14295474325) (lf 1548349) (lf 121510733439131) (lf 3195149)) (node (lf 4228128799) (lf 9371806279240076607646) (lf 123710025195679) (lf 3539287)) (node (lf 127005338427555) (lf 58829979639883) (lf 136904835915945) (lf 126454038577176)) (node (lf 62125695672361) (lf 132506252353741) (lf 1144046262452797614) (lf 123159530176596))) (node (node (lf 1253401) (lf 16980091067) (lf 68725718605901) (lf 3375385)) (node (lf 8191210140627843104918) (lf 13624713411) (lf 123709890961617) (lf 3441003)) (node (lf 58827831861283) (lf 5436448837) (lf 1630362445917470762) (lf 136350717116456)) (node (lf 30239992635415) (lf 14295916691) (lf 1085497268139327664) (lf 136354475212896))))) (node (node (node (node (node (lf 1335443) (lf 1966192) (lf 1335443) (lf 1335443)) (lf 1396149973036613654) (lf 1531274456545771588) (lf 1859795)) (node (lf 1261025489527668744) (lf 16980123837) (lf 68725987057741) (lf 3277083)) (node (lf 53328528777241) (lf 15235342531) (lf 1013431976446263456) (lf 3375473)) (node (lf 129204227498147) (lf 7315628109) (lf 130307900137643) (lf 109963377180726))) (node (node (node (lf 647199) (lf 138555109113976) (lf 647199) (lf 647199)) (lf 1384601) (lf 188022797254726) (lf 16980476092)) (node (lf 120407194820755) (lf 34638576148527) (lf 139103322218701) (lf 3277119)) (node (lf 11476967587) (lf 6912811079) (lf 1612345848116297798) (lf 3473785)) (node (lf 7315365933) (lf 6375989323) (lf 132507057873069) (lf 126456320278586))) (node (node (lf 14161240211) (lf 11584834534455804051498) (lf 1117012018828214424) (lf 3227907)) (node (lf 12684861595) (lf 105015911309471) (lf 69825498701855) (lf 3178833)) (node (lf 56628003282983) (lf 128107132035269) (lf 66527500755017) (lf 3473791)) (node (lf 3154468903) (lf 62128917192781) (lf 16175128751) (lf 139650862661696))) (node (node (lf 3691192343) (lf 68723570860061) (lf 999920078253867162) (lf 3162383)) (node (lf 6375858207) (lf 1441187619047702560) (lf 1008928926708908190) (lf 3440993)) (node (lf 1035927981531660455) (lf 120410282221763) (lf 136904835670185) (lf 139648178307096)) (node (lf 864788446912544936) (lf 696403) (lf 1974385) (lf 136353669906516)))) (node (node (node (node (lf 1122313) (lf 128658296356966) (lf 1122313) (lf 1122313)) (lf 104465886920854) (lf 121510330785941) (lf 25233924200)) (node (lf 1269787) (lf 16980091037) (lf 123709890978005) (lf 3309863)) (node (lf 10625756950164884652056) (lf 1613893) (lf 6913024067) (lf 3482023)) (node (lf 129205167055019) (lf 15906480331) (lf 1062978719843958954) (lf 1490998))) (node (node (lf 1695919) (lf 16711688345) (lf 123709622493385) (lf 2089087)) (node (lf 981871590655615122) (lf 69823216705567) (lf 8265136760400524181660) (lf 3440961)) (node (lf 15235113123) (lf 12027736546106405347394) (lf 1612345298024710182) (lf 3219847)) (node (lf 15906218155) (lf 14966989007) (lf 139104396091565) (lf 138550948364346))) (node (node (lf 46731190509587) (lf 103916399583387) (lf 12765570287955625001034) (lf 3416479)) (node (lf 12684861589) (lf 140200551833775) (lf 69825364451407) (lf 3391829)) (node (lf 56628540137507) (lf 7969930299079227113608) (lf 66528037642281) (lf 100065759117336)) (node (lf 12819226795) (lf 12396716473473078771788) (lf 15772475599) (lf 126457259802696))) (node (node (lf 87421443301523) (lf 11658900734477227884572) (lf 1810525) (lf 3293455)) (node (lf 14966595743) (lf 12953559201) (lf 53332690051153) (lf 3359079)) (node (lf 11342766217) (lf 129207314768067) (lf 1117020816129196200) (lf 109962437656616)) (node (lf 3691405331) (lf 745555) (lf 1657386792259289136) (lf 1785946)))) (node (node (node (node (lf 368669) (lf 139653412798566) (lf 368669) (lf 368669)) (lf 2039991) (lf 121510330671253) (lf 16712016089)) (node (lf 50031738707987) (lf 35738356244527) (lf 121510733455565) (lf 3359031)) (node (lf 864779649745649816) (lf 117111478853827) (lf 15772475619) (lf 3473779)) (node (lf 1053944579064430763) (lf 14832738501) (lf 62129722712109) (lf 136351656640566))) (node (node (lf 1812111379) (lf 34638710399027) (lf 119311307448473) (lf 210015244501054)) (node (lf 2214830101) (lf 106115691405487) (lf 6510338139) (lf 3227973)) (node (lf 11342749859) (lf 113263121064130) (lf 15504007367) (lf 3441021)) (node (lf 12684992677) (lf 1695947) (lf 1135037413930401964) (lf 119859653066816))) (node (node (lf 14295408787) (lf 855787295844155546) (lf 12765570287405265141786) (lf 3383707)) (node (lf 1302559) (lf 9371810785588751548574) (lf 105785658228184424664121374) (lf 3424599)) (node (lf 96218610196643) (lf 8560262142083443753096) (lf 132506789404873) (lf 116558433779736)) (node (lf 35737416622121) (lf 132506252353743) (lf 17114652879) (lf 138551887888456))) (node (node (lf 100065759912082) (lf 139101174472891) (lf 53332555816989) (lf 3277077)) (node (lf 12819095703) (lf 5570601027) (lf 1585320401323032608) (lf 3539303)) (node (lf 1400875) (lf 1679437) (lf 59930565173291) (lf 126455112319016)) (node (lf 1548437) (lf 6107586579) (lf 16175145169) (lf 126458870415456)))) (node (node (node (node (lf 1417373) (lf 139653681234026) (lf 1417373) (lf 1417373)) (lf 16711606425) (lf 990909030104334484) (lf 208915598770268)) (node (lf 102814874558611) (lf 35738356211743) (lf 139103053766813) (lf 3506487)) (node (lf 1335331) (lf 116561924366530) (lf 15772442787) (lf 3375481)) (node (lf 7315234859) (lf 1695823) (lf 68727060930605) (lf 109963645616186))) (node (node (lf 10134659219) (lf 33539064422427) (lf 136904298930329) (lf 3162371)) (node (lf 6241361941) (lf 140200686117047) (lf 6510338127) (lf 3162443)) (node (lf 1368103) (lf 44535120453701) (lf 1908841) (lf 3359103)) (node (lf 1433647) (lf 1712209) (lf 16175161551) (lf 128655746220096))) (node (node (lf 954848893111279762) (lf 35738222026797) (lf 122610245066907) (lf 3244301)) (node (lf 2080595991) (lf 1581121) (lf 140202833862863) (lf 3391835)) (node (lf 127005875298467) (lf 58829979607107) (lf 128108608430249) (lf 128653061865496)) (node (lf 62126769446957) (lf 132506252353737) (lf 1080992568866095278) (lf 1736788))) (node (node (lf 18143619768341) (lf 139100906021037) (lf 68725718605853) (lf 3490073)) (node (lf 1318945) (lf 14161584323) (lf 1013431976714764496) (lf 3457387)) (node (lf 10994520702001000833058) (lf 6241787981) (lf 1630362445917274154) (lf 138549740404776)) (node (lf 34638307581975) (lf 14698569923) (lf 811091) (lf 138553498501216))))) (node (node (node (node (node (lf 1597587) (lf 2031736) (lf 1597587) (lf 1597587)) (lf 11437260579116744491030) (lf 1531274456545771540) (lf 1851602)) (node (lf 10805780617) (lf 139101174472877) (lf 68725987057693) (lf 3277089)) (node (lf 53330676293661) (lf 14161633475) (lf 1013430876934635680) (lf 3408241)) (node (lf 129205167038635) (lf 14027432139) (lf 15772442827) (lf 116560447045686))) (node (node (node (lf 148439304618014) (lf 139654620758136) (lf 148439304618014) (lf 148439304618014)) (lf 2039977) (lf 188022797254678) (lf 16980345020)) (node (lf 120409073901723) (lf 34638576148511) (lf 139103322218653) (lf 3350935)) (node (lf 15235063971) (lf 5302181955) (lf 1612345848116297766) (lf 3506553)) (node (lf 11879686315) (lf 6375989319) (lf 139104127639757) (lf 128655343566906))) (node (node (lf 945840594210685075) (lf 11584834534455804051482) (lf 1117015867454455960) (lf 3260675)) (node (lf 14832345243) (lf 140200551866551) (lf 6376087631) (lf 3211601)) (node (lf 56628540153895) (lf 128107668906181) (lf 66527500754985) (lf 3506559)) (node (lf 4228243499) (lf 62128917192777) (lf 17114734799) (lf 116561655005256))) (node (node (lf 3691175955) (lf 68723839311917) (lf 999920078253801626) (lf 3211535)) (node (lf 10805829787) (lf 1441187619047604256) (lf 1144037465621381278) (lf 3490145)) (node (lf 10920940892388331929636) (lf 129207314784459) (lf 1117024664621465800) (lf 100066832859176)) (node (lf 1080969475564880040) (lf 6107603027) (lf 1657386792527921232) (lf 138552693194836)))) (node (node (node (node (lf 40134926082057) (lf 131956831289446) (lf 40134926082057) (lf 40134926082057)) (lf 1581239) (lf 121510599237829) (lf 3080313)) (node (lf 32437539397651) (lf 9298023808194401632412) (lf 123709890977997) (lf 3457321)) (node (lf 123708011454623) (lf 46734412128323) (lf 6913024035) (lf 3359091)) (node (lf 129205167022243) (lf 14027432133) (lf 1941613) (lf 126456051843126))) (node (node (lf 13825851550) (lf 16711491737) (lf 136904298930389) (lf 25636626526)) (node (lf 2214830107) (lf 69823216672815) (lf 9298167940976811278492) (lf 3522881)) (node (lf 1017906985415508131) (lf 113812943986883) (lf 15638257891) (lf 3375485)) (node (lf 11879686309) (lf 1712335) (lf 1135039063399416012) (lf 139650460008506))) (node (node (lf 1243008891927830546) (lf 105015911211163) (lf 12765570287955625000986) (lf 3449251)) (node (lf 14832345237) (lf 140200551833759) (lf 69825364451359) (lf 3424597)) (node (lf 56628540203047) (lf 8560226109437932765320) (lf 62129453998121) (lf 102264782405656)) (node (lf 1433771) (lf 123709085573325) (lf 15772475567) (lf 128656283091016))) (node (node (lf 100615985504407) (lf 12953559227) (lf 53332555817045) (lf 3326223)) (node (lf 10671579287) (lf 869299194305052832) (lf 1585320401457348688) (lf 3408231)) (node (lf 15637749925) (lf 981897982156300482) (lf 1117024664621220008) (lf 116559507521576)) (node (lf 3959840803) (lf 680003) (lf 13577312604388730732592) (lf 126458467762266)))) (node (node (node (node (lf 630813) (lf 131957099724906) (lf 630813) (lf 630813)) (lf 12953510057) (lf 990910679573217476) (lf 16712007896)) (node (lf 10404224882845128286226) (lf 35738356244511) (lf 139103053766869) (lf 3408183)) (node (lf 1008894837821505688) (lf 117111747322053) (lf 15504007363) (lf 3506547)) (node (lf 1417261) (lf 15906480325) (lf 68726792478797) (lf 138550679928886))) (node (node (lf 3422724115) (lf 34638710399019) (lf 136903762026649) (lf 210015244501054)) (node (lf 4093911069) (lf 106115691405471) (lf 53332690034767) (lf 3342661)) (node (lf 11611185315) (lf 126457663258823) (lf 15504007335) (lf 3473789)) (node (lf 15906218149) (lf 14966972615) (lf 1135039063399170220) (lf 123158187999296))) (node (node (lf 117108525703317) (lf 103366643761306) (lf 122610379350171) (lf 3178761)) (node (lf 2214846491) (lf 9371810785588751483038) (lf 123710025195727) (lf 3473751)) (node (lf 127004935774371) (lf 1663051) (lf 132506789404841) (lf 123155503644696)) (node (lf 62126769446959) (lf 123709085556937) (lf 17114652847) (lf 139651399532616))) (node (node (lf 100066162573463) (lf 12685107373) (lf 51133398294605) (lf 3326229)) (node (lf 14966579351) (lf 5033746499) (lf 123710025212121) (lf 3359083)) (node (lf 58827831877675) (lf 6241755211) (lf 59930564976683) (lf 128654135607336)) (node (lf 12617810068) (lf 14698586323) (lf 16174948529) (lf 128657893703776)))) (node (node (node (node (lf 1679517) (lf 136355548954736) (lf 1679517) (lf 1679517)) (lf 1581225) (lf 990910679573102740) (lf 208915598770236)) (node (lf 120407060603027) (lf 69823350956087) (lf 123709890928845) (lf 3522871)) (node (lf 2886000675) (lf 116561924391109) (lf 1053968771877191842) (lf 3408249)) (node (lf 4094042157) (lf 5436465223) (lf 13429734148749316948012) (lf 116560715481146))) (node (node (lf 10403094675) (lf 34638576115755) (lf 136903761928345) (lf 3187075)) (node (lf 6241624093) (lf 140200686117039) (lf 8523620447) (lf 3195211)) (node (lf 30239321546787) (lf 12101532526851584983048) (lf 66528037642343) (lf 3383707)) (node (lf 3288719403) (lf 62128917192783) (lf 16175161519) (lf 131954281152576))) (node (node (lf 1237015) (lf 35738222026781) (lf 122610245001371) (lf 3260685)) (node (lf 6375596059) (lf 35738356260897) (lf 140202833862815) (lf 3318163)) (node (lf 127005875364007) (lf 12175256455500821782594) (lf 136905372803273) (lf 131951596797976)) (node (lf 62126769446953) (lf 1080978823360118984) (lf 1144046262452601006) (lf 126458065109076))) (node (node (lf 1261025489527685140) (lf 139100906021021) (lf 53332555767885) (lf 3522841)) (node (lf 35736342749209) (lf 15235326147) (lf 8302034753247350751392) (lf 3309933)) (node (lf 10994736874783114616866) (lf 7315529805) (lf 13355929156955920744490) (lf 139649252048936)) (node (lf 1396149973036711974) (lf 14698569875) (lf 811059) (lf 139653010145376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2012415c0c30045 0x20b640388010a7e 0x20be3ef853f0fc5 0x106a418c53f0c15) (w 0x55c29d483380b2 0x1c3c39f871c906b 0x20e63278734906f 0x199c013483b8c3a)) (q (w 0x19043968666907b 0x53c41fc003004e 0xda41854841829a 0xaa4318432f865e) (w 0x211613782529087 0x211e1b584e108c5 0x21262d485a70045 0x1b12425c6ed0a49))) (q (q (w 0x1c74305484d8e56 0x2134332484f8caa 0x214639f8694909b 0x21560ff88538e3a) (w 0x6c31e872b0cb1 0x147400548578006 0xdb42c648598a36 0x18f4001485b8a36)) (q (w 0x6c321865a8c7b 0xba32dc6670c87 0x21762e986678ba2 0x212242fc3670045) (w 0x9f401148618142 0x9fc424486384fe 0x219e24d802290cb 0x21a61ff83fd0015)))) (q (q (q (w 0x1454303486b88d2 0x138c270802e90db 0x21c60a381fe90df 0x1192439c0650401) (w 0x46c07d48758152 0x1bce38686f290ef 0x19c42048798d36 0xb24017487b80d2)) (q (w 0x29c017487d8596 0x22061c6862290ff 0xdb4441c18f0015 0x221e0c0802e910b) (w 0x1bda444c1d3005d 0x170c01746f78e7e 0x22361dc88889117 0x8a440c38b1101))) (q (q (w 0x1cfc37642818502 0x1a143818692911f 0x224614286248d27 0xfb4263832b0849) (w 0x1b5439187429127 0x225e1958524912b 0x226635d870d0e49 0x1c2244dc4730c41)) (q (w 0x1cf244ec7210e46 0x228638e889f8e7e 0x1ccc36648a38c62 0x229e450860e914b) (w 0x183a454c2870045 0x1b36366864d0e3e 0x22ae1fb848d08c9 0x1cc2326c64d0ddd))))) (q (q (q (q (w 0x22be38f88ad8e66 0x12a431148b18c42 0x1946328868e9167 0x149a347c2610c41) (w 0x94a45ac7250de6 0x3e416c48b784f6 0x1c8439186ac9173 0x1a0639586809177)) (q (w 0x1aa245ec64f0e41 0x185a45fc6950e7e 0x228c41848c18abe 0x19f6374867c9187) (w 0x16b401148c58e4e 0x2326261862e918f 0x1b92465c5530c2d 0x12fc319464f8c9e))) (q (q (w 0x233e1638252919b 0x231a41cc8390d9d 0xa1431348c78b56 0x234e054825891a3) (w 0x23561f684b5089d 0x19ba46bc3c709e5 0x8a325c0270c96 0xe84317466f8b56)) (q (w 0x236e192852491b3 0x19ba46ec50b0a7e 0xe6a337c28d0516 0x1c0c35243cf879e) (w 0xac601382b10cd6 0x1b52352c73f0da1 0x225421246d58e46 0x238614f863291bf)))) (q (q (q (w 0x227c39748e3897e 0x239e14f863091cb 0x2332474c8a50e3d 0x12d427848eb8552) (w 0x23be451860a91db 0x182a35dc70d0d75 0x23ce3a188f1917a 0x17ea47ac71f0c15)) (q (w 0x171444548f78396 0x23e62ea802e9117 0x219a15ec2bd0c75 0x3c0424867893a) (w 0x1894143886691f7 0xa2431342878c46 0x16b42d588670046 0x153c3b94287850e))) (q (q (w 0xc7247ec8050f96 0x17140b048ff872a 0xa2445449018a76 0x189425588c69153) (w 0x16ac45949038c4e 0x11922d5c9031152 0xe2418e48b387ee 0x1cac35e490585f6)) (q (w 0xd741ac88568d7b 0x24261928424920f 0x1c8231ec63f0c79 0x196400d463f9076) (w 0x213e42786ec9077 0x242e080829d05cd 0x16042bd837906bd 0x1c1439f884a921b)))))) (q (q (q (q (q (w 0x212e19283c70bce 0x9a487c0650851 0x1cb4320465b8cb6 0x2446001868b0c83) (w 0x19ee34a873f0cf5 0x19434ac2930401 0x245619285289227 0x18ba48bc3c70bcd)) (q (w 0x194c3574919897e 0x1abe1b8846a8ca7 0x14ea48dc4910c4d 0x20dc308491d82ba) (w 0x1af432c48378c06 0x101a32cc01b06be 0xffc05546bd87ca 0x24860938606923f))) (q (q (w 0x1012491c4b509dd 0x77c2f4492587ca 0x24a60328426924f 0x1c72495c5510c21) (w 0x424278492d8d4a 0x195437184f0925f 0x19408484270da2 0x193e32787208cab)) (q (w 0x1b46084860f09e2 0x1b8e00280070a3d 0x1c8636c86e90d39 0x1bc2366c6cd080d) (w 0x24c63a186f18e46 0x1d0c34cc7230d31 0xa7c47081ff1267 0x149c3268710926b)))) (q (q (q (w 0x13ba326c1470c06 0x51c2934937878e 0x193e327860a9273 0x181a49dc58904b1) (w 0xb7c278493d8dc6 0x24fe02a81f685bf 0x18324a0c50b0a49 0x2394317463f8c7e)) (q (w 0x239431049438c3a 0x1c1639f8704928b 0x223c397473d8e7a 0x25261f68928928f) (w 0x1abe00380a90d5d 0x1b9a4a5c5910c39 0x193c27846e78dd2 0x22bc305464f8212))) (q (q (w 0x19a63348026929b 0x253e100887b03fd 0x10020fec1fd0a55 0x18ba4a8c0050012) (w 0x18c246fc32511be 0x23a420249538532 0x1c2a4abc60b12ab 0x23cc319470b8e1a)) (q (w 0x256e450862e92b3 0x1bcc36b495d8c16 0x2586212852512bf 0x14924b1c58b04b1) (w 0x1ac434f49658de6 0x162e2c5846a8d3f 0x1b3a4b2c9650e89 0x20e420246cf8e46))))) (q (q (q (q (w 0x33446348398c3a 0x25a617d837092cf 0x11a2332c72b0cc9 0xc1c1b8496b818a) (w 0xba183c46508ce 0xb34017496d857e 0x25c6167863a92df 0x18ec4b9c2c1005d)) (q (w 0x1c46388860292eb 0x7fa4bbc73307ce 0x25ee0f489798526 0x25f63d382610f79) (w 0x13cc4bfc39f0849 0x129c0114981897a 0x12a40114983894a 0xee419a49858956))) (q (q (w 0x17fc4b28630930f 0x247628c891c92cb 0x121c31080b709e1 0xb4a4c4c7350dca) (w 0x8a169c2d50052 0x118c0dc80c51102 0x125c31388b305ab 0x742d9498b87ee)) (q (w 0x574106498d803e 0x264614c8782931f 0x91a4c9c8430c62 0x24f24cac1e90552) (w 0x842d84997808a 0x199432b45af8b5e 0x22b438345b1804e 0x10a24ccc5e90c3e)))) (q (q (q (w 0xfb43ec499b8bfa 0x1bb638286ec933b 0x266c29247058bce 0x267e1dd802e9337) (w 0x9a4d0c18f04a1 0x45a426c3cb109a 0x6a4128411781da 0x1ccc398861e9347)) (q (w 0x269603287548e63 0x17a24d3c4730c39 0x4a412849a98e7a 0x1ace39686b29357) (w 0x1ad24d6c6011251 0x190400146b58e36 0x26be472894a8c83 0x2a4d8c5910c3d))) (q (q (w 0x94c0c780a38146 0x6c36f86609367 0x26d626286328cc3 0x266a4dbc3251281) (w 0x6b40c9499b864a 0x199633280269373 0x8a4ddc18704a1 0xba4dec5a30b4a)) (q (w 0x27062df89bf8b7a 0x1c7a4e1c0f304a5 0x1ccc37c47318e62 0x271605382528df3) (w 0x183a4e3c8a71231 0x183a4e4c735117a 0x1c3437e49cb8e62 0x1c361d785fa8dfb))))))) (q (q (q (q (q (q (w 0x18c24e6c5a10c49 0x4e40c949cf8e7a 0xe244b449d1826a 0x274e285852c92d3) (w 0xa357c3ff0d5d 0x191c00146458c8a 0xe32480028c8f 0x6a324c65f0035)) (q (w 0x198c00d465d8cba 0x197e33580268037 0xea013c66d004d 0x1c54301403b8ce2) (w 0x19ae38786028cc7 0x180a336c7130c05 0x1c6430146718e2e 0x1b6637486d88c07))) (q (q (w 0xea33fc6b10cfd 0x1cfc335403b8d62 0x1a8639986a08cd7 0x1c42358c7330db9) (w 0x1c8c33646dd8e66 0x1a4639586908cdb 0x19ca35fc72d0d7d 0x1c6c34446738e36)) (q (w 0x191638d86448d13 0x1922323c7030c8d 0x1c0c32f46498e06 0x9e36f80268cbf) (w 0x19e233bc6a70ced 0x1a9c00146798d4e 0x6e353801a8007 0x51c0b489290021)))) (q (q (q (w 0x7fc45f82e28d4f 0x1b7e0f48293028e 0xc2a374c10905d1 0xa4c171470386da) (w 0x1c462a6860c8e1f 0x1fb2389c3fb0c0d 0x200a38ac7f308e6 0x153440347178b22)) (q (w 0x1c6e18a834c8e33 0x181a391c0f700e5 0x181a395c3f90a36 0xa4273472d8a3a) (w 0x1cfe1dd85e10e67 0x20124eac2a90c65 0x23843c047178e2e 0x145c00549d78f36))) (q (q (w 0x2aa4edc51913b3 0x27544c849dd81e6 0xaa43c149918c66 0x26444eb49df8532) (w 0x2786285852693af 0x1da1dbc3b70671 0x74409749e381ee 0x3c0b549e5839e)) (q (w 0x27a6032842a93cf 0x27ae1e283bf0cb5 0x1fc24f6c1e903fd 0x1faa3f8c7ff096a) (w 0x1fae3f884bf0992 0x109a3f8c2990f71 0x12d43f949ef87da 0x1a1a4f9c7ed13e3))))) (q (q (q (q (w 0x27de08589f58c92 0x27544fcc6dd0e81 0x189c144884893f7 0x2bc04b42898c46) (w 0x1ada057c0d90072 0x1b7a4fec3110006 0x22a431246df83be 0xa2425584a91092)) (q (w 0x27fe2ac86168513 0x215a339c6730cb9 0xaa41004a01812a 0x281632987489407) (w 0xc4402786770d6d 0x281e0a389e08cef 0xb8a504c1df0dd1 0xf042774a0b83be))) (q (q (w 0xfcc36e43c188e2 0x1f2a507c511141b 0x12ac4244a118aa2 0x1912255c6250c4e) (w 0x11fc32143f587ea 0xbec4b54a138906 0x10cc1cb83190046 0xfdc24b8419083a)) (q (w 0xfc4ee496b8372 0x334011888108d2 0x6e41fb898b12d6 0x25ae24b86270c46) (w 0x18924c5c3b312d1 0xb542324a159092 0xd0a16ac6270c46 0xde42c04343801e)))) (q (q (q (w 0x3c0b44a178af6 0x286e07682ee9433 0xb9250ec0650e95 0xf942134a1f8202) (w 0x288e21f89fe9443 0x1a4e04c869302fd 0x1012512c8d909dd 0x1e62187c3e9061e)) (q (w 0x262513c7c50526 0x1a0e32280dd0d06 0xfa61f483eb0c81 0x1902514c4bf1441) (w 0x199441e883b061e 0x28962618a249457 0x198a516c4d10c5d 0x1a0441d4a2f8de6))) (q (q (w 0xfc401c84269463 0x198437f859e9467 0x15d62ba817e8cc3 0x109a37fc1e30bf5) (w 0x20a51ac03307e2 0x26251bc0e101b6 0x27ba06ec0dd0072 0xb9203ec4f100fa)) (q (w 0x183251cc2610212 0x21562a3814710aa 0x2894131837f0cb5 0xab4310861d09de) (w 0x2a512c6330556 0xa6451c4a3b814a 0x280e0f48a02947b 0x98c30f819d0489)))))) (q (q (q (q (q (w 0x183442989ec947f 0x13c2520c547028e 0x11a2521c4f306fa 0x3cc0234a4581e6) (w 0x2926048844e948f 0x1734525c5cf005d 0xf0c2c985e6949b 0x29461548872949f)) (q (w 0x36408583c513e9 0x2922085c4f109de 0x1a440bf49f588ea 0x29261ff860682ff) (w 0x2a522ca4508c5 0xeac1f04a5387f6 0x295e14c863294ab 0x109252cc3e50849))) (q (q (w 0x22b434b43ef87de 0x486090857494b7 0x15d61fb84970831 0x179a52ec1c302d1) (w 0x1baa1e2c3c50706 0xe2418c46eb8ca6 0x5042934a5f85f6 0x51c4f641418a1e)) (q (w 0x298e08482e694c3 0x2996131859d0c3d 0x299e24382650c41 0x29a629285fd0849) (w 0xf24535c01b0d91 0x29be28586dc94db 0x189a008c6570021 0xaac31846578942)))) (q (q (q (w 0xf2636283c88557 0x1b161fb848d0831 0xe3c30b834507bd 0x107c2838501075a) (w 0x75c17143ad8942 0x29ce3a1863094e3 0x189253ac3e7089d 0x13243f64a77918e)) (q (w 0x29ee266862e94f3 0x80a53ec60d100d 0x20f253fc2010392 0x190c540c3a701ca) (w 0x32406683ac9507 0x2a160768114875b 0xe4c27e850705da 0x189c0dc83ad0046))) (q (q (w 0x29b21d6c4a10c46 0x1874134826706fa 0xa743324a878c3e 0xba2544c20114fe) (w 0x17b2545c2690206 0x26e2546c1df0a9a 0x26e61298257039a 0x5f60e2811f02f9)) (q (w 0x18320e2c0e709fd 0x1b7a44ec5e7113a 0x6ac12c4a8f84c2 0xf742834a9184a6) (w 0xbe617c83389527 0x180a54ac3dd06a5 0xa340114a978d3e 0xcac41f4a998516))))) (q (q (q (q (w 0x157c1aa483f8652 0x20c17082049537 0x194433f869f02d2 0x3c48786d70db6) (w 0x51c03283250a92 0x7c00e85b48107 0x13e4075863a82d3 0xb4208dc11b022a)) (q (w 0xecc23442e181e2 0x16d615c863a89f3 0x19fe1a88a5506a9 0x1c3a36bc6d9121d) (w 0x77c0b3470f83be 0x3e4079825494ab 0x2a76157863084ab 0x18ea49bc4b5126d))) (q (q (w 0x2ec35e4a9f89b2 0x2d435e4aa1817e 0x2d655082e50172 0xdf61bd837d1249) (w 0x101a551c4d10c69 0x142c3264aa587ce 0x2a9e13782508c9b 0x1c460a388b50e21)) (q (w 0x18ea45ac66b0e39 0xc944874aa989be 0x1924351826a9557 0x2ab6034842684d7) (w 0x80a36bc6d70d39 0x122430e4aaf8d3e 0x1a8e32486a29563 0x113c148808d04a5)))) (q (q (q (w 0x2ad61fb841c9567 0x183c496c92d0851 0x2ae601a8096956f 0x2aee30788bb05c9) (w 0xb6255ec0690401 0xe9c2924abf83a6 0x2b0e0c682589583 0x942488c91102a5)) (q (w 0xf1c2f64ac58592 0x11e42034ac783be 0x11e43104ac987ce 0x2b3613d81f69597) (w 0xfae0f683eb0db9 0x2b3e0e481c105c5 0x10a2568c8ad0d55 0xa40394ad392be))) (q (q (w 0x2b5e1dd846295ab 0x249256cc3e50db9 0x12d42134adb8902 0x13243194add87da) (w 0x2b86151865a95bf 0x2b8e1f684c9084d 0x2b96134847d0c41 0x2b9e1f684b50849)) (q (w 0x17cc2814ae9864a 0x2bae264862e8be7 0x1022576c0ef00e5 0x10e44ff440991d2) (w 0x157c21c861691d3 0x1fe032807e95df 0x109a578c1450a4d 0xd3a579c429074e)))))))) (q (q (q (q (q (q (q (w 0xe6a57ac3dd0aaa 0xa8c31a4af787ae 0x4ea57cc4d30c6b 0x2b257dc1f7044e) (w 0x3140554afd818e 0x2aee0848aba95ff 0xfba580c3970631 0x77432d42f185e2)) (q (w 0x51c032875a87df 0x832581c1ff0402 0x13c2582c63b0e46 0x1c8a241c1070906) (w 0x13e445940438086 0xe0c33044f987ee 0xfac0f586448cc3 0x1eb44bc8796960f))) (q (q (w 0xb0431d4b098f86 0xf7421684fc9617 0x21241468626961b 0x188c13f88c6961f) (w 0x9f43124b118c4e 0x2c442538983118e 0xfce1f983f49627 0xfd61cc80d10045)) (q (w 0x4a58ac013069d 0x29a258bc2270452 0x20ea534c88f0d4a 0x1874310859b04ca) (w 0x2c6e0e186309633 0x2c7613b82790045 0x17258fc18f0b19 0x281c3d34b21800e)))) (q (q (q (w 0x9ec1284b238f02 0x9c3468150964b 0xd4c17c8354804f 0x2c9e02c84188d1b) (w 0x27e61f689f915bd 0x2ca636e869710e5 0x18c2517c1e9145d 0x2a42344b2b9262)) (q (w 0x2cbe17f831c965b 0x2462598c4811295 0x20e2599c6f30e8a 0x29ac1e548398b22) (w 0x2cd6054825694d7 0x237259bc0ff05c9 0xc1419c484f909e 0x2ce644f862e91bb))) (q (q (w 0x182a59dc1df05d1 0xdb42314b3d8a96 0x2d0614f8872967f 0x187a1d0c3a10bcd) (w 0xffc43a4b4384c2 0x2d1644f8a2c90eb 0x2d1e133859d1395 0x135632586e109a9)) (q (w 0x17a2370c3fd0c0d 0xfba5a4c59d03ba 0x194c17443ef83ae 0x183c4e587290342) (w 0x122c3104b4b84ce 0xf944ab4b4d84d2 0x2d460708426969f 0x13244844b538c66))))) (q (q (q (q (w 0x2e41724b5587da 0x21cc39089e896af 0x1d0c47149e9897e 0x16843114b598daa) (w 0x2d7625c88e096b7 0x2d7e1c2837f09e9 0x2d860d081a505d1 0x2d8e54d82f906a5)) (q (w 0x7da5b2c4810c39 0x10d420c4b6780b2 0x9b6351826c96d3 0x4ea351c27b0c55) (w 0x2abc37a4b6b824a 0x68c0cf81668deb 0x20d619a8834955f 0x181a5b6c2610e1d))) (q (q (w 0x272430e4b6f92a2 0x14ea5b9c48116e3 0x9d431341238246 0x1f9c514882896eb) (w 0x2bb60208aec96ef 0xeae1a883ab06a9 0x2c7a090c19d0241 0x15044db419d8a3a)) (q (w 0x279e2a889e6963f 0x1c42427c545109d 0x17fc58347118a8e 0x176401685da960f) (w 0x176e2a1864c8bb3 0x25ba326c1d1005d 0xe3c18e496f859e 0x17725bcc35106a6)))) (q (q (q (w 0xe542584b7b83a6 0x24142358463018e 0xea41c383e096fb 0x2e062e9802e96ff) (w 0x2aa5c1c2931471 0x742584b858082 0x118c06380aa970f 0x3d41684b8988d6)) (q (w 0x2e361c583709717 0x2d0c472c8e514ad 0x2e4626b802e971f 0x81a5c9c3df09f9) (w 0x4a5cac2a903d2 0x2d8e5b1817182e2 0x11a0adc15b005d 0xb044b64b9781ea))) (q (q (w 0x2e662b185fa92db 0x114c22680df1571 0x2b3c08f817e81bf 0xe1405985911076) (w 0x29944f68247048a 0x9840f4868f1686 0x214438f86a1115a 0x2ce39486530e3a)) (q (w 0xb8a089c1130a09 0x25da0bfc26703ba 0x3e4017497783d2 0x28412b4ab983a6) (w 0x2e6e05d8642959f 0x1ca5c2c0ef1709 0x23c01d4b9d800e 0xee3218641009a)))))) (q (q (q (q (q (w 0x13630280f7148d 0xc9458f895f0855 0x51c2a48528811f 0x291e587862292bf) (w 0x126c24e8a991429 0x2e7e149894e961f 0x64207dc07501f5 0x193a0c8c58d039e)) (q (w 0x1254234464f896a 0x127c25180229743 0x128e0e88160893f 0x9424e1c0f91385) (w 0x2e125d1c2c9039e 0x20b43054ba5818e 0x219c1b38466974f 0x9fc13e824b0046))) (q (q (w 0x183c14980b29753 0xd2c21f80129757 0x2b7a21fc559069e 0x2cc3064bad914e) (w 0x14141c883de8167 0xa7c3df4baf8a02 0x19341064bb19046 0x2ed6259863a9767)) (q (w 0x7da5dbc4e3005d 0x2a643128bb9836e 0x2ef645a88309777 0x2efe24c84950045) (w 0x94c0c380a10045 0x22d43074bc184a2 0x3c457e48b587ca 0x9aa57ec25704a2)))) (q (q (q (w 0x151c4004bc3834a 0x14c5b44bc58ee6 0x16340e789be96d3 0x9f44c2485990b2) (w 0x2f1e1ac865a937f 0x9ce13982710045 0x2ef25e4c05b03ed 0xa2c0fb4bbd8a16)) (q (w 0x62c0174bcb826e 0x2ce14980b28317 0xbc554c2c11551 0x2f3e2e485c7179b) (w 0x14ea5e8c5c7005d 0x19bc3114987930e 0x77c5314bd38c4e 0x2f5e456889a97ab))) (q (q (w 0x2a620cac1ab0329 0x189431181ab8952 0x2f6e21988c097b3 0x19be481866f17b1) (w 0x2a162838a8509f9 0x2a5eec27d1375 0x28442f4bdf87fe 0xa0242fc46508c6)) (q (w 0x11e422942818506 0x1b9c16f88cc8507 0x183c38e8727113e 0x12fc24089c90c42) (w 0x2f862e48bd085bf 0x24b61f2892d0c15 0x184a5f1c1ad04a1 0x23140404be59176))))) (q (q (q (q (w 0x269a040c00f0c26 0x2f5c35548c5915a 0x2f525ebc2611472 0x27aa5f2c54d17ca) (w 0x77c4cc4be784be 0x2ae61dd8ab897d3 0x94a08bc11705dd 0x4243ff42b38566)) (q (w 0xb0c162802e97d7 0x2fbe167802e97db 0x184a0acc1590419 0x25bc31d4bf1978a) (w 0x1dc42a687f897e7 0x2846508877297eb 0xc2a500c0911401 0xc4e189834f070e))) (q (q (w 0xfdc27c896908d1 0xa2c2d6862497ef 0xe3c1ca850697f3 0xa94153883c97f7) (w 0x2cfe1fe8b3e854b 0x1e6077804100f1 0x2ff607a80ef04b1 0x2f0a567cb1d159d)) (q (w 0x12345864bff86fe 0x300e55c84fc9803 0x118a602c27f0045 0x181a603c3f7076a) (w 0x92c3154c0987ee 0x218c3154c0b88ce 0x302e6058363181b 0x200a607c4810fe5)))) (q (q (q (w 0x20143ee8c0f1072 0xd1c1f18c031012 0xc6c1c7819d08c6 0x302c186831d120a) (w 0x1384603800909c2 0x255c41c88189807 0x227c319880a9073 0x303c2024c078d96)) (q (w 0x1f74603cc0707ca 0x7dc112805c9823 0x1f741488c069827 0x92c31488090966) (w 0x18a6231846909ae 0x202c603c4bf0fe5 0x20241488c11182b 0xd1c1c78c0b09fa))) (q (q (w 0x300c004831b063a 0x303c41c4c0b861a 0x20243ee853d100a 0xf8c60584d70c46) (w 0xc34482819d0c52 0x146430346299806 0x202c4ac88069073 0x12cc148853d1817)) (q (w 0x18a41fb8c0308c6 0x14f460a8c0a9823 0x12fc3fd4c178522 0x13f46018c169833) (w 0x117c1d48319068e 0x18a427c8c1106c6 0x6742ec46298012 0x306e24089569823))))))) (q (q (q (q (q (q (w 0x3076401850b1001 0x241418d85591821 0x307e3148c030012 0x308640783250fa1) (w 0x1d6c48c8a0517a9 0x20543dd87f50eea 0x6ec11181e69847 0x12fc3fa4c25805a)) (q (w 0x20a425f87fc984f 0x24864908c249853 0xd8c18c80230aca 0x284127800908c6) (w 0x307c1fb84f90496 0x2c7c3e54c258c52 0x1d0c37888031002 0x30ae402880b0c5e))) (q (q (w 0x159418b89210045 0x12cc1d9819d1856 0x2841278c03184a 0xfdc41c84f90496) (w 0x29f21d9c629183e 0x18a63188743117a 0x171c29e82911016 0x306c3ff49218766)) (q (w 0x29f641388290fd2 0x1f943fd84810809 0x1d0c36788bd0c16 0x157c18d4c038c66) (w 0x306e1d980091242 0x1f2a60fc4b31815 0x200c4008c25936e 0x18cc3a186f11857)))) (q (q (q (w 0x157c148853d1016 0x118c259819d0aa6 0xc641c485c707ee 0xecc00489210abe) (w 0x138423343b39836 0x306e1dd84669243 0x2418e801f0156 0xecc0158905000a)) (q (w 0x303e60787dc985b 0x30c64568c2f8c3a 0x1c42619c3e50f3d 0x142c3ef47118a16) (w 0xf943f14c358fc2 0x1026204860a986f 0x1f5a61cc3470831 0x13e248ac815122a))) (q (q (w 0x1418c801f0156 0xac1d98c2d0012 0x30f606180aa9877 0xfdc00284f90832) (w 0x30b461d83470056 0x3c423343b38766 0x2d0c3e244f981f2 0x201413089b0985b)) (q (w 0x1e8c40188090f72 0x8541694c3b915a 0x13e444442d38446 0x281a61fc3b3120a) (w 0x200c3c686311262 0xba620c7731002 0x6240974c438596 0x311e61c8318988b))))) (q (q (q (q (w 0x28f2624c7171011 0x77c3dc4c4b940a 0x3e407888b2989b 0x23e032808e989f) (w 0xecc61f8c4f1111 0x7c010828e8767 0xd141c7831e851f 0x30fe38b861e9113)) (q (w 0x314630382ff0015 0x118a61ec03f1879 0x241401784e110d2 0x118c10c8c1e98a7) (w 0x314c16d82d710d2 0x241427c82910a7a 0x3142629c3b303a6 0xecc43484690152))) (q (q (w 0x2a629cc53120a 0x21a42348c558152 0xe2417d8c4698af 0x3c461e83f708c6) (w 0x1d6217dcc5317ee 0x1e344018801011e 0xbea047c8050f96 0x25a423142fb8c72)) (q (w 0x314c1fb802d188f 0x1d646258a5698b3 0x1e8c3dc880b0fe6 0x316e0e982d69897) (w 0x31766298c4f05f6 0x317e20c8c3d17ed 0x2a630c02d09cd 0x319620c8c6380aa)))) (q (q (q (w 0xb6a01ec03d0015 0x3186627820f18c2 0x317a60fc53d183d 0x31646308c1f085e) (w 0xbec62e820f05b6 0x314c62783f70522 0x2a41fb8c5085f7 0x314c17d83b317ee)) (q (w 0x307e01682d085f7 0x1ec43dd8b1f0f7d 0xc94498894098a3 0x20643e988110c62) (w 0x142c4b047d3904e 0x1f5c40a832507ca 0xa040fb4827903a 0x1e2c50387708503))) (q (q (w 0x1da2498c7f50fee 0x2cb24b0c7a51646 0x21a456b4b2387fe 0x241427c81d3005e) (w 0x297c61e8c38965b 0x314e1fb846308ca 0xecc5968c4f133e 0xffc2324b2d83a6)) (q (w 0x282a627c0f10016 0x21d400548bb9176 0x2cb417d83b3167e 0x2c740fb42fb9572) (w 0x31c07880aa8767 0x22b430e8808965b 0x3176596846a98b3 0xff44828c5f800e)))))) (q (q (q (q (q (w 0x1b8447f4c6191fe 0x2cbe17d8395165e 0x319e3ee8b4f100d 0xac078896908d5) (w 0x3172635c02f18d3 0x181c2ea83b50dc6 0x31666248c5898db 0x31c64038c6f91ea)) (q (w 0xbec0e98c6d18d5 0x1dca635cb2f07ee 0x1e343dc880516da 0x1aae62c86ab0f46) (w 0x31aa636c2270ad5 0x6c40fb4c6b8c72 0x123460b41af835e 0x2cbe63582fb165e))) (q (q (w 0xc6260bc0470015 0x317e1fb8a5f18be 0xb4e63582d3165d 0x2cbe1ca8c5f063d) (w 0x1dec4088a610f29 0x1a6445e860d0f56 0x1e8c34787b898bf 0x2094520877c98d7)) (q (w 0x29063d687971026 0x199a639c73518d5 0x2a63ac2cf059a 0x161c3898c778e5a) (w 0xb4463cc0f108d6 0x2a63dc3f703a6 0x31d463d4c7d8e26 0xb0415f866698f7)))) (q (q (q (w 0x2cbc630831518f6 0x305a63dc2fb05a6 0x31fe39680f501e2 0xaec0174c5b98b6) (w 0xaee2df85bd18b6 0xaec2df8c7905b5 0x85c2b442bb87ee 0x74c16b802f0b9a)) (q (w 0x74c10c82d6842f 0xb6a10bcc7f042e 0x85c1fb8c7f03a6 0x105418a8c7b0576) (w 0xbec5978c6107ee 0x208210bcab905a6 0x206c3ea8813163e 0xb4e032874e8577))) (q (q (w 0xb5e06780d103ed 0xb6e0fb821300b9 0x3172597c4930045 0x316e1fe800706da) (w 0x1e4a62ec8bf17a9 0x1782630c7910b22 0x74c0c3858d06d6 0x31ee47f82fa98f3)) (q (w 0x6a409b8c5504ad 0x2efc63fcb1d0766 0x320e28e8c169903 0x31ec20a8c81042d) (w 0x31a210bc2fb072a 0x61c2c642fb81f2 0x31ee09c81ba98d3 0x1b82640c55f0631))))) (q (q (q (q (w 0x85e10b82ff85fe 0x1e8c3c682930f71 0x1f746078b4e990b 0x21ba643c809100e) (w 0x322e31d8c898b92 0xac4b44c8d842e 0x2902647c46318a6 0x1eb43cb87c30526)) (q (w 0x324624688fe9483 0x1f0a649c49711fd 0x22b463587ad0532 0x18a630586290e3e) (w 0x182c39286f31855 0xc641ca8462992b 0x11b43144c9794be 0x14f44058807191e))) (q (q (w 0x1e8a314cb7d191a 0x323c48247f18fe2 0x18a46488c9988c6 0x326e4ca87a28c53) (w 0x275450184230db9 0x21444b0878d03d2 0x1c9438e86f3113e 0x13f2211c60b0e3e)) (q (w 0x108a4b0c347068a 0x83c4058807183a 0x325c2aa85630a7a 0x1e8a211cc8d0c52) (w 0x302c314c78d0552 0x25744034c0b9016 0x327e1f28408993b 0x14f4650cc9d1015)))) (q (q (q (w 0x12cc6504ca38966 0x108c6468ca2994b 0x181c298820c8847 0x14c4108856c8a63) (w 0x1eac4ca87949947 0x1d0445e86a10c26 0x328c40589d70e86 0x16ac0468b8504b6)) (q (w 0xc6c234801f0c56 0x85c29e8a5f0632 0x324c64c84b3191a 0x3cc61e4ca78846) (w 0x15d65fb85751953 0x7c4ee85551279 0x15d418e890508d2 0x324c64c8ca7068e))) (q (q (w 0xa42f144238846 0x329423380ab0056 0x84c0214575803e 0x15542ba4043841a) (w 0x23fc18e831b120a 0x323421183f707fe 0x30f40fb44238a7a 0x24f610b863a8aeb)) (q (w 0x32362318ca908d1 0x32663e289190f6d 0x181a653c9c10845 0x329c5228cab8b0e) (w 0x4a40054ca78846 0x32b607780a5041a 0x32be28e81850b19 0x29423580f7008d))))))))) (q (q (q (q (q (q (q (q (w 0x27046558caf0016 0x329c47f8415177e 0x43c5494ca78846 0x277c62f87429527) (w 0x10243cf4c5f9326 0xb6c0248c5f0f56 0x317e00f828f03ee 0x227c42184bf0f15)) (q (w 0x201c305895d0e3a 0x29f462f820f0f46 0x317c26d896098bf 0x16ec2de81250316) (w 0x15542b1858d0322 0xc7418d89050042 0xf8c1fb83ff11fe 0xc3429e8ca70c0a))) (q (q (w 0xa7c3c04c5f8846 0x324c5ad4ca78f36 0x21ba211c42318be 0x24142318c5f8bae) (w 0x30f2655c56911fe 0x323c5fb841909c6 0x32ce2368c709963 0xd1c29e8cab1962)) (q (w 0x2e42655c4230ade 0x14c46054b9189b6 0x118c23484b3170a 0x23fc18e8905003e) (w 0x25a2298c5690a7a 0x32a420c4b85876a 0x31c2605cc8f17ee 0x14c4605846d0a7a)))) (q (q (q (w 0x85c2b783471956 0x303c40445318846 0x11a44cb89dc98e3 0x241400f855d08c6) (w 0x7da647c31d0636 0xc6410f828f02de 0x323c60583470826 0x108c29e85311966)) (q (w 0x39c27f8c8682df 0x3282298c4670156 0x14c42598c8709b2 0x14c61ff83f70a7a) (w 0x119c27f80e70155 0x7c1a38530991f 0xc7418d8889120a 0xc340b783f711fe))) (q (q (w 0x29140c5819082df 0xc7448280210b1a 0x14c628a85cd11fe 0x5bc211886d0ad1) (w 0x173c079802e9943 0x297c18c8c971742 0x14c62ae85cd0a62 0x1e3440280b30f71)) (q (w 0xa4c55d455d8f46 0x1f0c3fe87970ec6 0x1c7c45686210f5a 0xa0412d82250c1a) (w 0x1782140c13903ee 0xdac6298cab8052 0x8441404cb188c6 0x32c42368415177e))))) (q (q (q (q (w 0x159c5be83170a7a 0x3284298893d100e 0x2e02140c42302de 0x1744140893d89c6) (w 0x14c4140873f02de 0xa06211816f1942 0x241427f80e718a5 0x118c2328347068a)) (q (w 0x14c664884d9192e 0x2df63d188430f19 0x32ce44f8ca19016 0x32442318c531209) (w 0x73c2c64cb58502 0x14f46528cb4996f 0x712298c2810a62 0x325c2328347068a))) (q (q (w 0xa04648853109b6 0x2ac60d818a838b 0x1c7444f8b7c8157 0xaa4601418b8c16) (w 0x1eac4128c190f2a 0x119a0c5ca7d0316 0x172c0c58043195a 0x62e1fb83e30a7a)) (q (w 0x62c2f084e30c75 0x136c647418b8056 0x4a4055818b0503 0xd1c2c68cb70322) (w 0x2224482801f0042 0xffc47f831d0636 0x5bc0e2860507ee 0x2ae2118217061a)))) (q (q (q (w 0x2ac0b7cc930c45 0x62e0f4878c8157 0x1b720c8c2930f65 0x108e3c681c583d2) (w 0x17a4298cc4d0ee5 0x102405e89568bc3 0x6460c8878694fb 0x2df63df82930f25)) (q (w 0x1fd24f2c9e510d1 0x1e3a601c7f713c2 0x257a60cc7851212 0x26c0114c1b864a) (w 0x1eec59d8774989b 0x17b40d085e6991f 0x324e494875a8343 0x32963fa88db0f91))) (q (q (w 0x140a56bc36b15ad 0x17d42814cad81ce 0x32e648c87a0996b 0x119a64ccc9912a6) (w 0x1fa2656c4db195a 0x3bc2334cbb87ca 0x1bcc48a4cbd81ee 0x289e51387ae922b)) (q (w 0x17a2020c0410015 0x22641a14cbf8b22 0x22662188b268687 0x51c28589150cc5) (w 0x1dfc3cc8cbb03d2 0x20763d7881d102a 0x1eca48ac14712f5 0x23943474cc1969e)))))) (q (q (q (q (q (w 0x7dc114805c91cb 0x330c111828e9987 0x1c1c2f44cc5803e 0x31c654f8c70998f) (w 0x32340fb812715f5 0x1aac4044cc98c0a 0x4ec092858d042a 0x8430383ff198a)) (q (w 0x31c414780211992 0x24142af85650446 0x2ac47f831d0636 0xa4c3c746ab842e) (w 0x1cb46314c718f76 0xfdc6058419198b 0x2a3c3c64c0b868e 0x1a3a664c7730f72))) (q (q (w 0x1efc3c9891514b6 0x200452dccc90ef2 0x1e8c605846d042a 0x322c63688090aca) (w 0x88c05582170d56 0x23fc31146ab8156 0x181a605c0ab12d6 0x156418d83f70a5e)) (q (w 0x14be0558c0b0d56 0x330c0fb83ff1919 0x1f1454787988d57 0x1ebc40a88230efe) (w 0x25a40158c3c951f 0x302e1fb8c8d17ee 0x1fa24a3c9471295 0x16342ec4827904e)))) (q (q (q (w 0xa3c355813b024a 0x241418e8021003e 0x49c09d45d991fe 0x88c14785d90d56) (w 0x7c48288ff0a5e 0x15942af831d0042 0xa3e055831b0ab2 0x302a2ecc73f08c5)) (q (w 0x1541fb8c9118ee 0x2ac147842f0d8a 0x2a3e54788288d57 0x1aac297873f1961) (w 0x1064605828f07ee 0x302e1a3828f07ee 0x296e6138a5b0f45 0x296c613c2291895))) (q (q (w 0x159410a8809151e 0x1aac0558c0b08da 0x88c0554a5b8a5e 0x323420c4a5b94b6) (w 0xfdc2ec4a8f87ee 0x296c52f8319072a 0x1766355828f0a5e 0x1cca4f4c1e913d1)) (q (w 0x16f44cb4733805a 0x11a452289dd09ce 0x297c00f839508c6 0x14bc2ec855f1902) (w 0x1aac055828f07ee 0x176665e80728a5f 0xc641ca8615151d 0xa3c297855914be))))) (q (q (q (q (w 0x2a055c16f0156 0x136427e416f833a 0x1f0414f87d2851f 0x3114017452f8f2a) (w 0x1f4e65b802e8d57 0x27764038c9f0fb9 0x296e05384db08cd 0xa3c547cc110015)) (q (w 0x2ac48288891646 0x2bc441f89409817 0x22d437984d3006e 0x474305872512ba) (w 0x202c005880313ba 0x201c40087dd0ee6 0xa3c591853d183a 0xc6c2b1888910b2))) (q (q (w 0x24145918a5b1816 0x1a8c643830d0156 0x2166055853d061a 0x62412c845d0c0d) (w 0x135c0058519005e 0x24145918a5b12c2 0xc6c42c80ab042e 0xc3429e8c8690b3)) (q (w 0x216605586a310b2 0x2a3a444c8ad187d 0x331a4b0cb23153e 0x1ee460781df18b2) (w 0x312440488050ee6 0x9440928cc2951f 0x302c1378a8e9817 0x15644b0800b033a)))) (q (q (q (w 0x7c42c855f0aca 0x1a8c29e831d0636 0x2ac10b89051646 0x21641a3831a90b3) (w 0x60c005485991fe 0x241658e802304a2 0xbc0c481f504a1 0x4d40ab86aa92c3)) (q (w 0x302e0058a8f8a32 0x118c52283bb12c1 0x16c02a89050712 0x21641fb82170832) (w 0x106402a800b0156 0x1ee21c4c85907ee 0x25742974905853e 0x2c0ce821f1016))) (q (q (w 0x12cc29e856d153e 0x2c8c2ec8ca3192e 0xe241a3889914be 0x85c42c83f70156) (w 0x1766605856e8a5f 0xba4b0c9050f19 0x304626b8c0b8b8a 0x2c8c26b852f0bb2)) (q (w 0x2ac64b8a5f148a 0x21641fb8389068e 0x15b411284468a5f 0x2c1fb88388bb3) (w 0x297c591852f0bb2 0x2ac42c8389068e 0x1ee414f8c40868f 0x18541c4452f8f1a))))))) (q (q (q (q (q (q (w 0x268c1d94347868e 0x10545df8389963a 0x85c42c8347072a 0x63c12c40ab8156) (w 0x1ef459d8776842f 0x1be42bd4347902e 0x1eec14f878e872b 0x21665d887928bb3)) (q (w 0x1d924d1c5590635 0x1f5c3cc87c50106 0x308a59dc8150efe 0x2ec640a880f0bb2) (w 0x1aaa611c183025d 0x18ba0adc51902b6 0x9342c649a99352 0x117e22f8962849b))) (q (q (w 0x258e3c689390ee5 0x202c6158b330fe5 0x291456b87d29883 0x303c31047d387fa) (w 0x31161f2890895af 0x312e3dc88e10f19 0x2aa636c18104a1 0x2bfc2ba40ab85fe)) (q (w 0x15d662887bc85ff 0x1402628c3bb0bbd 0x2a445df4c81885e 0x22c43054c8788ae) (w 0x1e1448a87b09163 0x32463ce876d0f9a 0x1e1a64fc8ad18d5 0x330a651c76f028e)))) (q (q (q (w 0x32ec59d4cb1963a 0x32de22d8a909677 0x11aa4efc9df144d 0x32f61fe802f014e) (w 0xba5c3c021170d 0x1642234cc786d2 0x105a223c417083a 0x123c5974ccb891a)) (q (w 0x140c1a48500965f 0xcbe197800a999b 0x2cbc068838b0961 0x2a44129846b177e) (w 0x8a667c0a910ea 0x119423180a106ca 0x2efc20e436587fa 0x334e185800a99a3))) (q (q (w 0x95a66acbbf1165 0x95a2c2c4670b0a 0x123444c48839106 0xdec1e64cd787ee) (w 0x297219fc33f0682 0x143c0134341828a 0x192c364833e804f 0xf3602d8cd0867f)) (q (w 0xf3252ec8690c0d 0x7f44cd43cd87ee 0x1bc44a041fd864a 0x266e1d083a70e12) (w 0x1492419c3f71065 0x10d44194cd18a1a 0x2fa61308be89067 0x336624584891075))))) (q (q (q (q (w 0x336e39a88bd1061 0xc1a37ec6fd0e89 0x2ad266ec02b09b6 0x5f42c04cdf80aa) (w 0xfdc24b82d482fb 0x338e060811499c3 0x12241884ce581ce 0xdc35e89dd19cf)) (q (w 0x20fc3ee88090002 0x39435983e90dba 0x2bc40a086311502 0x2294379889f1282) (w 0x257438f87250e3a 0xcec3ee8c1d0c1a 0x12cc6008c0693bb 0x15b429e89dd12ba))) (q (q (w 0xbdc1af49dd8ee6 0x2c940ba8581142e 0xa4454087f10d7e 0x25045788631074e) (w 0x1c7437c86f3113e 0x3274306871f0e4a 0x11243b989dd050e 0xa1e4008c1d0a7a)) (q (w 0xbde2458aa10c41 0xd7e269883d0c86 0x2daa1d3cb4d15c1 0x287c41e45818352) (w 0x332a35fc64304da 0x200a4eec3f7085a 0x339c2044287850e 0xca436e80370d7a)))) (q (q (q (w 0x2a0435983e9107e 0x5042938525028a 0x1bcc38f88a501ca 0xe0c30e46b38e4a) (w 0xd7c2448c67142f 0xd7e45688a50fba 0xcec3ee86b30c61 0x2d2c3dc46b38a7a)) (q (w 0x1d64086843b0226 0x6418884090096 0x1ad43228687002a 0xcec334865f06be) (w 0xf7427587dd0966 0x66107878c802b 0x18c415082af0f72 0x134c51680148097))) (q (q (w 0x12c287850d0bfa 0x6941c18b9a802b 0x18842028407107a 0x303c26184c516ca) (w 0x17f402580150fe6 0x1c7c45288ad0d66 0x227c40487dd0a7a 0x5629e860b0e3a)) (q (w 0x12e603849116b5 0x15b44008773002a 0x2d5c3104015850e 0x194c38f88ad04d2) (w 0x123c1cd410d8e52 0x1882089c5a306ce 0x190c204c48704d2 0x130e26184c5107a)))))) (q (q (q (q (q (w 0x13d2262c51b0e05 0x2ac089465f8796 0x2c745e046878b46 0x1ad629e895c8d67) (w 0x2a643154015802a 0x2f045ee8c048e07 0x2a061cf8524943f 0x20fa029c0530015)) (q (w 0x12541cd4ae183e2 0x168c1b383d9062e 0x2ac4ee856c87b3 0xf3402d8c389697) (w 0x18c25abcbbf07ee 0x1e8c3598b658522 0x20241ec87b9147a 0x1c7444f87590fe6))) (q (q (w 0x20cc30587290ca6 0x545a580ab0ada 0x6251ec53d050e 0xa4435987a313aa) (w 0x227c51e8c070c66 0xf6429e860b0e3a 0xa1c00a8b4b0ada 0x1acc24b87028d67)) (q (w 0x15b4143801507b2 0x16945ab89bc87b3 0x15b4143801507b2 0xad415b802e802b) (w 0xe9e15083a6850f 0x201a1ecca990c4d 0x61c63d4015802a 0x2cfc43a88828d67)))) (q (q (q (w 0x1acc0118b2f0142 0x7843594883963a 0x5cc44146b384ee 0x44e1ed81129107) (w 0x8a441c0ab1106 0xd9c2c64a3d959e 0x2e5c0174acf947a 0x220c6034b4b999e)) (q (w 0xd9c0ce48838966 0x220e441801496af 0x187c236825b0b09 0x22b4404858f0c3a) (w 0x26f4050860b0e3e 0x1616259853d1106 0x1e8c10f89530f71 0x14f4305871d113e))) (q (q (w 0x11122c2c585002a 0x161464a4883844a 0x161600a85630a7a 0x201a359c5a50d65) (w 0xf6c34345858b0a 0x1c743528c448d0f 0x20043e587dd0c16 0x2dae1128760937b)) (q (w 0x1ad25cbc2110f19 0x1f222c2c8070b0a 0x125c3114b9b897e 0x12c2c245a18b42) (w 0x14f42d089bc8097 0x12c2c280150ac6 0x14f464a404b900e 0x201c02580150ac6))))) (q (q (q (q (w 0x12e002805c802b 0x259c0628bf71569 0x240c5ad8623118e 0x1a7c1024585892e) (w 0x118c48f84668b43 0x247e0e682529207 0x286a4b3c28704a5 0x40432f49bd81f2)) (q (w 0x20ec32186650d8e 0x49c0928ace8cbf 0x168c5ab4a1b8276 0x2c9e21a8b2696b7) (w 0x190c3638a810795 0x424242848709e6 0x5440544878da2 0x123c1eb84fc802b))) (q (q (w 0x2a060508c128d8f 0x18bc31882a106bd 0x1c2c44f8b451692 0x182c38f87250e3a) (w 0x14f440288090f72 0x1d8a1afc015100e 0x1d3e3a787510d1e 0x105c02d83451509)) (q (w 0x12341fb8cd70d8a 0x542b3835f085a 0xd7e28e812e868b 0x2572242c4850c39) (w 0x14f41a28b49980e 0x542b4821f100e 0x2c3c52343459016 0x126c4318624961f)))) (q (q (q (w 0x2fde0c38b349783 0x189a602c29d129d 0x212424e8c1390ca 0x227c4738b969873) (w 0x2e5e3dc860d0e3a 0x14f45cb82851235 0x2e5c29e8b48972f 0x542b48345100e)) (q (w 0xe346468ab4802b 0x188c13d8a99072e 0xd1624b83f70c4e 0x18ea00ac0151015) (w 0x31aa5cbc5d1176e 0x327c38f4c45981e 0xff42624c7b8c1a 0xf3600e83cc898b))) (q (q (w 0x2cd264ac5bb0029 0x162e30280a90b16 0x1f4e28d836d0fa5 0x2a64ecc9f1011) (w 0x30f455a47d38fa6 0x332e148863a993f 0x1fa673cc451011 0x24543c64ce98212)) (q (w 0x339a675c7730f72 0x121a673c71f115a 0x200c3ac8b430b32 0x20043dc87a30fe6) (w 0x339e673860a890f 0x11b42318a5f088d 0x182c38f88ad18d6 0x28e2676c3f70a7a)))))))) (q (q (q (q (q (q (q (w 0x1e8c3f987591996 0x31ac2368b270f72 0x1c7c39488ad0ca6 0x14f4676860b07ee) (w 0x2d0c3d14ccb802a 0x111c055858f0f72 0x1c7c4568c6b08da 0x33b61fb853d0c16)) (q (w 0x31ac2368b27090d 0x1c9c45686f30dce 0x179429e871f0e4a 0x12cc1fb8c95183a) (w 0x182c676833b1996 0x17245f744878a7a 0x121c4044ccb8c76 0x32d2243c53d19ce))) (q (q (w 0x297c20e8c3d01ce 0x12344558c0108c6 0x5424384d907ee 0x17d4441828e996b) (w 0x22b42b68c6b08da 0x54243860b0e3e 0x15b6404853d196a 0x46c00f80c1060d)) (q (w 0x3334147843b0b8e 0x332a147c3dd09b2 0x31ec52088838b8e 0x15b42b1828f08da) (w 0x5429e848709b2 0x2fe4433428f992a 0xa3e147848797a6 0x1fcc3c68ce90eb1)))) (q (q (q (w 0x31ee024856d8f72 0x18ec65ac2cb17c1 0x322400a828f1997 0x3254401428f802a) (w 0x1bcc15e896299cf 0x1f2c2b18c890e4a 0x182c39286f3136e 0xb045f049638a7a)) (q (w 0x339c4b18800936f 0x541478c95183a 0x258e48a8794851f 0x45a147c28f100d) (w 0x22ca08bc26f0442 0x3c461e4be1993e 0x1e1a64ac8b3156a 0x327e3cf8ca313da))) (q (q (w 0x30f2651c38b08d5 0xffc6674c3d81ce 0x339e165800b199f 0xc9448a887912bd) (w 0x258e4b1881090f3 0x33a600f83991205 0x1e5c1f281e90cd5 0x1efa676c7ad0fce)) (q (w 0x314c5f04cef9686 0x30dc0e2879298a7 0x2b660f48ad8986f 0x31244788735185d) (w 0x33c613087b8985f 0x7a45cf4cf38f46 0x118c4cb8b2c973f 0xfdc2e883b508d6))))) (q (q (q (q (w 0xb04167855c965b 0x14f45968cf5805e 0x54147863b03a6 0x30be29e8c2e965b) (w 0x2cb461785d119e9 0x5429e863b03a6 0x240a596c809051e 0x333449080c18182)) (q (w 0x1c7c456861d08da 0x17441da8c490c16 0x18ea481c53d0056 0x2fcc2ae8c2f92da) (w 0x159c59689030a7a 0x159e4048015051e 0x1772481c50b0af1 0x334a596c02b0052))) (q (q (w 0x1ca666c3b9076a 0x35c3494cd38426 0x35e17182e5037e 0x7dc3c380490d99) (w 0x159a0dfc60103d2 0x28c406e4693961e 0x33d62c186229463 0x307a67bc32b1281)) (q (w 0x253c3c34c1f8056 0xf943ef8cf70fbe 0x1c7c64286dd05ea 0x1c7442887250de6) (w 0x1e8c40181bf0c16 0xf943ee41bf983a 0x1f740c588b485eb 0x15a267cc7a3183a)))) (q (q (q (w 0x6fa67dc28f0422 0x219c633828b0272 0x159c29e846d092e 0x33ec14786930ad2) (w 0x6fc6298cf8837f 0xa3c3498b2d19f6 0xed45bd863a837f 0x87c0df456788c6)) (q (w 0x1e8a0dfc28f0ad2 0xed4233428f8846 0x159e24885668d27 0x18ec57f869316f5) (w 0x2cb42b383ff1236 0x4243ae45678922 0x21cc3ae46938fee 0x314e1da837095ff))) (q (q (w 0x11920dfc1bf100d 0x32ba51dcb3f1476 0x116643384590b52 0x2e962318ba508d5) (w 0x1f1c3c388790edd 0x236c6484caf8f66 0x180c379869f1923 0x32bc61946038cc6)) (q (w 0x1e8a301c60307ca 0x200460e86030316 0x157c29e896d1106 0x6fc31d85c70ac2) (w 0x1f0c43c87968c07 0x198e3d687d50efa 0x21e634c86f11921 0x200460e866318e6)))))) (q (q (q (q (q (w 0x11b401782cf0582 0x17c40558603192a 0x14f431d85c70b92 0x180e0df85610abe) (w 0x281a595cb2b11b5 0x1e743c283e5145e 0x2cac3b687cf0f8e 0x20723e3cc1d103a)) (q (w 0x18a610c87c70c52 0x10bc6408c3d0831 0x1f1e1fb848d1156 0x14f43e386291001) (w 0x180c0df85610abe 0x1bbc4b286dc8c53 0x30ac3f883e5064a 0x1f2c3ee8c1d1016))) (q (q (w 0x18a4301855f0a7a 0x2aa314c801037e 0x10bc27e84170bf2 0x6fc31483f7091a) (w 0x157c29e8c408bf3 0x17e62fc8603037e 0x180e3dc8c0711c9 0x168436d4629981e)) (q (w 0x1d622d0c90f00ca 0x51c2d087cf8452 0x1dcc10a878d0552 0x157c3e583250ac2) (w 0x6fc3d187dd07ca 0x1d6415489e88b43 0xc9410a822d0f1a 0x1f1c3e587a30fe6)))) (q (q (q (w 0x20760df855f0b42 0x1f1c40e8c07184d 0x17e40df85bb0b42 0x17e42dd880b1012) (w 0x26bc48c45a19002 0x201440187f3181e 0x1efc34b89148bf3 0x1f1e3bc8793186e)) (q (w 0x1e3240ec0d909e1 0x98436f8965842a 0x6fc3b982230f72 0x89c2d088050f46) (w 0xf7a36fc809037e 0x105a1efc3a9070e 0x26be1fb848d085e 0x31da4f4c215037d))) (q (q (w 0x33243d14a2f927e 0x18ec60f8b7a9657 0x309e64a863a96f7 0x2012619c3990b6d) (w 0x1b7c4004c3d9656 0x7a40a389348dbf 0x1dcc4058c070f1a 0x32463d189358f72)) (q (w 0x10e448d86c71531 0x15ac4f482231922 0x1b1e0df86df090e 0xe341c98cad19d1) (w 0x124448d86231532 0x1b1e363880093d3 0x1b1c2b28b0f1881 0x1b7c0df853d13d2))))) (q (q (q (q (w 0x2a640db86248acb 0x2dea363c49b10ce 0x2c3c1118b7b842a 0x6fc2b284871883) (w 0x314c23541bf8dbe 0x15964cb800707fe 0x1dca36fc9191015 0xe442fd4cad8a92)) (q (w 0x180c4054caf8732 0x172301c7a31012 0x180a061c03f0186 0x180e4048c0f0446) (w 0x1d32664c1b50045 0x1e8c0f487831472 0x194c64f83e50cd6 0x1cd4397873b0d32))) (q (q (w 0x327e4008c1d188a 0xf940f48a971229 0x1fd43db878b0ee2 0x8a464f87db0f42) (w 0x16ec60e8215044e 0x2024301863b0522 0x180c31d85c712da 0x1cec3298b828c07)) (q (w 0x89c61e880092db 0x20243018a97842a 0x16942f146038446 0xac0148b630bf6) (w 0x13f40658b2f022a 0x21ca2d2c3dd0a0a 0x1f2c3ac83250dae 0x1f2a36bc439087a)))) (q (q (q (w 0x10a42dd83250b4a 0x1a7436e86d9183a 0x1d6403288730d2e 0x7a411483e50dae) (w 0x6fc3dc878d0526 0x1e8c40086030fba 0x244a2d2c223042a 0x169454b460383d2)) (q (w 0x4840a78b948b4b 0x2654336824501ba 0x169206ec69903d2 0x180a090c8090446) (w 0x3ac08c45a5917e 0x338c23346d781a6 0x150c3b648bf8a06 0x15043bc49138fa2))) (q (q (w 0x4822a4c9130a92 0x4846208913890e 0x88c6488bb0932b 0x8a44898995044e) (w 0x48609089e9042a 0x1e1a489c38d0b65 0x26563d987550c06 0x1d6254bcc930f1d)) (q (w 0x1eda5b1c78d0c06 0x2e5630180651452 0x2d8a5d8cc1d0db9 0x2e543c14b638d32) (w 0x1b5434c8b630ea2 0x1a644ca89930e86 0x27824cac9930e86 0x52c2934b63829e))))))) (q (q (q (q (q (q (w 0x30f608084f08297 0xf141884c418982 0x20f40a5863c8623 0xfd21e2c6431076) (w 0x18144f243f58372 0x277e11989de93cb 0x2da25d0c3f71741 0x316c59f43fb87f6)) (q (w 0x248e237892296d3 0x320a62dc50b15e1 0x3e46274c838c0a 0xe260108388989f) (w 0x52a197c869065d 0x845dd414b8a1e 0x2062a880809777 0x32621d6c42f0759))) (q (q (w 0x296c1404c918c5a 0x2d2e0548b4a8503 0xea353c9090d4d 0x260c5e9403b87d2) (w 0xf9c14143e997f2 0x320e28d8c828507 0x7f2649c543140d 0x299458c41fd8a8a)) (q (w 0x37615480dc9633 0x18a640486291015 0x23de2af83dd11ed 0x48204fc09f01a5) (w 0x121c31440d39912 0x2cac3e340d381a6 0x242c2d84629844e 0x1b6435688970d4e)))) (q (q (q (w 0x1a7434c86510de6 0x150c0ef89150d36 0x85431488088b63 0x1c84301462981a6) (w 0x21ec4f046a79252 0xbc0de85b09217 0x1f1c3c686a70e96 0x1a9c3c645b187ca)) (q (w 0x7a42ed47c78eb2 0x1efc3b587830f7a 0x2c3c11382290b62 0x138c10a87f307ca) (w 0x48431484b309c2 0x265440540d381a6 0x1f7406985b1845e 0x1f7406989348c53))) (q (q (w 0x20043d182150c52 0x3104019883e81a7 0x1b9c35e8a21084a 0x1cd439c86cf0daa) (w 0x17f413084810c42 0x6f401746298a1e 0x20243dc87f30c52 0x138c27084b30fba)) (q (w 0x2c3c60e46298242 0x16c449a46298c52 0x1e8c0698629042a 0x34e40382231002) (w 0x424301867b00fd 0x32244db863a80ff 0x1e340f489fa8b63 0x136425982151016))))) (q (q (q (q (w 0x18a63ee83e50242 0x1a0434880dd12c9 0x22b43508a3f1076 0x122424587430e82) (w 0x23945c7829914ae 0x1ee4404880b04c2 0x11241f286290bfe 0x48426c87dd0966)) (q (w 0x1d0c0c5866c81bb 0x8541f289df0c6e 0x12445238c1d1016 0x136425987dd01ba) (w 0x3763d188010242 0x2edc2e48c430c75 0x18a62e4818b8b8e 0x29da31bc51b0dc1))) (q (q (w 0x2c4424d849d10c6 0x1a065c38c328cf7 0x339c370c36d1979 0x85c3b5c02909c6) (w 0x21f45c088e5814e 0x23924b2c5d1126b 0x188a4cac02f0596 0x75c2f449b79782)) (q (w 0x29de3718a4893f7 0xf1c58f85410e09 0x41608284f08e0b 0x138c595c2cb0c75) (w 0x2f061948cd0971f 0x20a64148c2911c1 0x23861e383ef0bd9 0xba620ca910325)))) (q (q (q (w 0x23962e985d111ca 0x150c64986ed124d 0x26a60ef89a88ddb 0x310e1f284810ca9) (w 0x339a644c7050f61 0x18dc0054c9989c6 0x181c31b8bde993f 0x33461b38b1c97bf)) (q (w 0x21246618c791435 0x2c9411382570142 0x338e0c7800504f6 0x187c397889f0dbd) (w 0x2afc4d0825b1012 0xe3439f8467014e 0x286c51e858f1866 0x63c09a8137042a))) (q (q (w 0x34c5ef8ce30fe6 0x7440b2473f8c12 0x1cfc0978227042a 0x18240698bdf031e) (w 0x11c4f1846a82cb 0x2a458e81f506ce 0x1ccc4e182d883eb 0x8a40fa858b04a6)) (q (w 0x147400580a9042a 0x34c0b286050a36 0x2c3c4b241658c12 0x1824069816503eb) (w 0x1f0c414879682cb 0x14403680468e67 0x1cd4310873280a3 0x1af436586cf113e)))))) (q (q (q (q (q (w 0x1f9c4a288e280db 0x1f6c3d987e90f0e 0x162c668846a8d9f 0x1b3a2c5c0a90c0a) (w 0x124591846d00da 0x3e4026825b08be 0x327c4e0858b1386 0x34c2438bdf042a)) (q (w 0x2c72026c1650c12 0xbc053825716b6 0x1b60c785bf0b7a 0x59403686290099) (w 0x14ba026c60901a6 0x201440587730a86 0x4dc66141659002 0x1b3e002849d10ce))) (q (q (w 0x1b1c0d68b351985 0x1894313898d10ce 0x7b4322473384f6 0xd961b2800a8e7f) (w 0xd1e3de8693068d 0x200c6498481128d 0x1fcc3c687731012 0x182406987331002)) (q (w 0x201410a8227009a 0x310c3ac404d8fba 0x202c3c68809180e 0x8543f982290f72) (w 0xba399c04d090e 0x18a43994829971e 0x1f74026860901a6 0x1cce1b5886a809b)))) (q (q (q (w 0x1602026c2230099 0x1604128486b93a2 0x259661c89b6928f 0x1d9a4a2c9450c5d) (w 0x1d9e3c187931352 0x1dcc317873d158d 0x23f43f988050f96 0x26a6095820c8e7b)) (q (w 0x278e2358b8d08c9 0x203c3ba854f0f99 0xe3c1f045498a92 0x7921a8c35306a2) (w 0x95a1c7c5fb0396 0x24cc4eb47cd923e 0x296c21e8114923f 0xe4c440850309fa))) (q (q (w 0x26dc5ba827f10c6 0x1b8213fc4911236 0x2a370c0290056 0x29c6678933842e) (w 0xac65549b78dc2 0x24ce5f6893293af 0xcda51ec5491855 0x123c18f84c5199a)) (q (w 0xc7e005851b167e 0x1cb418f858b0c0d 0x227c4828630863f 0x202c5adc61f0e5e) (w 0x118412d816f0b1e 0xffc1fe82171342 0xff41ff800b157e 0x5be3c68809063e))))) (q (q (q (q (w 0x8540b7822702c9 0x88c4eb804d04fe 0x18dc22e893282df 0x5bc26b86071492) (w 0x1504413431f809a 0x209e40a87d71046 0xc7c22f851d18ad 0x5bc26b863717da)) (q (w 0x1bc451e431f809a 0x209c31787430422 0xc7e0b784b3063e 0x1d0c36a89290f9d) (w 0x202c1f2878d0c5e 0x5bc259831f0fba 0x8bc2b58616863f 0x96c3e6445f887a))) (q (q (w 0xbc404880b128a 0xc7c23684570922 0x5bc26d84d70966 0x88c06e416f809a) (w 0x5be026816f01bb 0x21d40c4818106c9 0x45406482528303 0x185a064c50319ca)) (q (w 0x13ec66e431f8ac2 0x60412c436587b6 0xac4db85e288af 0x69c0d8825089f7) (w 0x1741c441a783ca 0x16f40648169165e 0x13ec01783d50e1a 0x89c5898ccf034e)))) (q (q (q (w 0x176026816f0452 0x44c5978b1d17ed 0x1b418d8c4f0016 0xb6401585e30dc2) (w 0x5bc026821500ba 0x32421e84fc80bb 0x44e5a5800a8193 0x2cba0b4c1b71961)) (q (w 0x140c58e800b17ee 0x3ac0368687098a 0xac27d83370bc6 0x69e2f880ab0bea) (w 0x124c58e89471961 0xb6466780c9091e 0x17410a85f5034e 0x5bc0268b131722))) (q (q (w 0x2bb412c405d844e 0x69e65688008193 0x330a0d8c7cb0a5e 0x94405080a90b02) (w 0xe3423341b784a6 0xcde58e824b07ea 0x16fc11481b11675 0x5bc113805d042a)) (q (w 0x1e3460d877280bb 0x5be37887cb1002 0x1720d3c1a70f95 0x17602680dd0446) (w 0x217a0d8c3d71509 0x31e416c8b2f09b6 0x150c493438d83a6 0x13ee285857a87ab)))))))))) (q (q (q (q (q (w 0xd9c5918b570fa5 0x202c5ad878c8b7f 0x123c40485bf0b1e 0x96c13d8b1d02ca) (w 0x854113804d036e 0xffc4428a5a8b7f 0xe3456782d9165e 0x2afa1c6c1d318f2)) (q (w 0x146c005858b09b6 0x2afa1c6c38d0a3a 0x162e247836714b6 0x16dc00e8bf702d1) (w 0x25941c6858b163a 0x8542df8165009a 0x17421c88c1044e 0x13406e8223009a))) (q (q (w 0x249c4a5877680bb 0x69c0b787090e6a 0x20142b28cb10272 0x11b42478493165e) (w 0x312445f87b91012 0x17441da83af183a 0xb1c2da845f10fa 0x48413f8a9f0596)) (q (w 0x18a4026805d09b2 0x13402e84d90242 0x454043834c81bb 0x14142d784930156) (w 0x21f41e885d109fa 0x37421c86170abe 0xb2c44685b504fe 0x13426c8121153e)))) (q (q (q (w 0xee429d404d80ba 0x376326853a80bb 0x4864338cb70c0d 0x276c357849b10e9) (w 0x93423341658a2a 0x287c2d383670c56 0x177c0148a8e82d3 0x5a430383fd0016)) (q (w 0x594090804d10ea 0x87456a4121809a 0x2c920b2c98f0bbe 0x5a60b485df0302) (w 0x48424d8863036d 0x21d44ed412182d2 0x1abc4ed4169809a 0x5be28a81690936))) (q (q (w 0x292a090c04d0242 0x936026821d936e 0x1184128839b1991 0x115c0c089e50142) (w 0xe3618d86070bbe 0x74629d81d10bbd 0xe6e40585f91011 0x1cf2090c121049a)) (q (w 0x93640587b9180e 0x115e13d8227036d 0x48422fc5cd0735 0x132090c457009a) (w 0xccc21f445793b6 0x8a403a8876887f 0x3441834075842a 0x29c1298075003e))))) (q (q (q (q (w 0x1342e2802f0b72 0x3ea03ac67b199e 0x94c10c822d05da 0x1d42e2802f014e) (w 0x1d633d8ccf009a 0x1f0c3cb8b590849 0x1d207dcc290ffa 0x1d6090804d0b86)) (q (w 0x63c315886104ad 0x18c2090cba908b2 0x177a10cc5790dfa 0x20e4090822d83a6) (w 0x5bc03a804d14ba 0x223406e4121809a 0x74c067811282df 0x11941c5836d0962))) (q (q (w 0x44e090807508d6 0x2c59f868110b5 0x1d408980a9049e 0x4841cd88690242) (w 0x13e41fa858c8227 0x29c0c7825719a2 0x44c116804d02de 0xcdc56742ed80ea)) (q (w 0x95c299812f036a 0x1d40c78a4b014e 0xe6c02682ed0226 0x328c35741138242) (w 0x115c0b480a90243 0x13408986050a2a 0x218c0c182568227 0x9320b4c49b10ce)))) (w 0x57402e855b0ab2 0x44c016802b05b2 0x93603a8a5d009a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224854557343762),(8,213310087823369),(10,1144050660432199899),(12,1581110),(13,224855228514332),(19,255045571884759093871313739806),(29,71952436469305585431718450693019025430),(30,106663500767381),(32,106663500800151),(33,1004418728132534438),(37,954852741670437013),(38,136904634491092),(40,945843343258230931),(41,959373384130699413),(46,1044962122311262374),(54,1085496717510926499),(58,628948803854385454864787816635),(60,12215083159),(62,871613154393576503571688661013),(63,3578961116714716307476),(64,4464440851152175808532),(65,31132865449903300232421401),(71,72544183289042124225577054),(79,66499000599473590805627027),(81,873801142920011931),(85,129758010237125),(87,1270046982970499095),(89,37783396483986936281129015),(90,12545227168736860422173),(96,549711876443371380334719647899),(97,116558635663509),(100,855786744947343511),(105,8486511200633676578936),(107,3568263526443607643281464705391200399272402962),(110,8560329705973794521246),(111,7018411948854286449054533474811925),(125,5152356028814254387209648728588358),(130,12986944728738600034329),(133,58488323967010291819139297937610440727),(134,1697925783357997085),(137,5152348606010902725201801980264635),(139,67708074015575302481510556),(141,9408816864274932793496),(144,4746633559433165741527442694291603),(145,8560329705973257380003),(160,1612345848115830819),(165,1612345848115879971),(172,855784546259771542),(173,8523323606392395554974),(178,42208039780444337771385032830709162130),(180,9335047917223755931802),(183,8560329705973794463902),(184,11879514249),(190,896358657364221234123630805031),(191,11806479219254303899693),(192,8191345281054136459435),(197,1148550410828996782),(200,7822284278442500808763),(202,1053946229137195179),(206,1062978718233223331),(208,1657386792259289133),(211,126457260343401),(213,139103053717693),(215,11879686292),(216,557139516568416716589156761752),(219,75263712899782538134249640),(223,1049465171914481850),(226,1878054926186668087),(232,628946084140271246017618886854),(250,140203504918715),(254,108211478973447913129631799),(267,1058450378587398298),(268,4685959442312431484990),(270,623992812715129699594610917563),(278,1144046262452601023),(294,42208039780441919661563460079328952507),(298,1004406083547381919),(309,2804193363119000879132),(310,4575134837390646280220),(313,112163139592379),(319,9335174021314206458043),(320,4564086920635569966909660834529426),(321,12765709898993914953754),(323,113262651236539),(324,139103993241793),(327,1878103311409496146),(338,1765453939111059511),(341,210015244214319),(344,23576414949485369715179550),(345,869298094726373530),(349,108208159095515029616263292),(350,140202632290487),(361,837753097467387927),(362,1139532766281162962),(363,14832402589),(365,7822266264599116611730),(367,4686036011202611159105),(368,7084410014100092207259),(376,188022797148227),(378,1736787),(379,1711554783766814749),(380,126457663250629),(381,8634062630276407222431),(383,837759701248860306),(387,70730351792736862132076698),(391,1531274456545730627),(392,911221796074861255639658176578),(393,574472490285780533497394913416),(399,136905372663977),(407,68312389414486470093455506),(411,8744756610464946299067),(415,54500619714577705045194296600331272200),(416,89464348038155289904881672),(417,113945095781774238230585369),(418,16980336853),(419,6490965355117816971779398223872060),(424,594281344819634416248291901576),(431,1058439382061842595),(434,596757829398021989106829222042),(446,186922681638989),(452,104466155413652),(454,1557195080400696946913865810872666276698597221889822146747),(455,72846488539933674329964712),(458,1878060425422848042),(464,13577312604388730855503),(467,7707630123939681408462028938928172),(469,8560262141533687939208),(470,9335174029560744943768),(473,112162736734356),(475,126458804101314),(480,12986944728738533318729),(482,487301631484059932586579860380762268467218),(484,14315105791298295660616),(486,120410819035293),(487,71334925383002021839847620),(490,13577312604388663500841),(492,16980345036),(495,131955422748872),(500,16980517089),(501,1878054926387961875),(503,34155032438498081972142108),(505,218259165700130),(506,15906611389),(509,990909029500002451),(516,1711436584387616797),(529,1878101106748964923),(543,75264155603635255375331496),(547,74961665948361060815274180),(559,76776087785533021403906255),(577,12986944728738130567197),(578,1711436585126076493),(579,16980517083),(591,123709890928812),(593,100066833784994),(597,139103993241788),(609,7707630123940124206880991633326124),(610,1058466322244468931),(618,38084705520614419095470110),(636,990912328102305951),(637,1630362445917511722),(663,70730646814520908402647144),(664,105564391481393),(676,1080990367829262441),(686,72542633564371649588830312),(690,8634112176470854566035),(691,5172640919135237649581518840619194),(694,10331185593159211221012),(698,108207716346633461786214464),(704,11476992165),(706,139104395944149),(720,76171219015830337924849850),(722,1445691218473705497),(725,139104395894977),(727,138554573168874),(728,140203907571905),(730,140202632290491),(748,8486367065098930667583),(749,34156102471260893316792361),(752,13577668421745246044264),(761,8892398120349648781472),(764,8855491120852919902333),(769,1396151622572630041),(788,140203907571899),(794,1720444882952658975),(798,213859441066002),(799,563016481123401820),(800,216058464321554),(801,216059135492124),(802,218257487577106),(803,220456510832658),(804,220457182003228),(805,224855362748446),(806,13825794206),(807,36573843403009611618852889),(808,3481897),(809,3547457),(810,29319919527916864939679769),(811,139103322153148),(812,27203708975719462916685852),(813,2878034374362090684444),(814,217708402933788),(815,479136183784243881476950353535621524717596),(816,4132561623149070090268),(817,5111662454171237448989786793369698),(818,213860246470686),(819,140203504550046),(820,217708537167902),(821,227055728476210),(822,231453774987314),(823,16980517077),(824,235302065684530),(825,152287461081116),(827,188188649182078800251909742610),(828,3350807),(829,139104395944123),(830,3514649),(831,594281344819634415148780257416),(833,27203266064684668397215762),(836,3252517),(838,70126184012814281074090120),(839,1711436584052072507),(840,3186987),(841,8634085116382598930465),(842,11437274092114985500694),(844,3449143),(847,3547447),(848,3416379),(849,139104060407995),(850,3383639),(851,3468357216764927860761),(853,68311909709049317496742046),(856,3416411),(857,1085496715363328169),(858,128101628452958),(861,3481929),(862,186923151433748),(863,435582034660322772601478985630467676799004),(866,1013430327178862740),(867,139103053766821),(870,544986138151632916),(871,76473745564589931057610915),(872,4464548966684787482649),(874,3449175),(875,4543804502870746586786549281783956),(876,3514711),(878,229254751731762),(879,25637666913),(880,8670969634170376511647),(881,128658297348243),(883,3514721),(884,11806353092076122800153),(885,2892097),(886,34156139382774984788598825),(888,3449191),(889,3481959),(890,1616822506151526422),(891,3383659),(892,3416427),(895,8892393620597372362925),(897,139104060408012),(898,4169450608248899772489),(901,3481969),(903,96718234826097957422948393),(904,4464621031426389106729),(905,15168348307),(906,123159933067357),(907,131957099831405),(908,136347026006057),(909,65289853509024612403929224),(912,2810167),(913,122605748281490),(917,15772328131),(918,15772303523),(920,207266331328572),(921,8670960626971926872218),(927,1787965339641208866),(935,114857250887196314448920600),(947,4868253728863809958263828714864694),(949,631425591033135778060691587231),(995,6715299441656187068475),(998,103366643802266),(999,2039832),(1013,139653010899039),(1016,105565599555647),(1038,12986944728738600050711),(1044,1148538315328676014),(1045,112161730027669),(1046,136355549855849),(1047,8855473099851233566804),(1048,206716307120231),(1049,986405429872984217),(1050,574474002033355365192171856035),(1051,544992736093814834),(1052,15503868067),(1053,213310356422684),(1054,215509513912350),(1055,3800349060048760324114),(1056,31132717844420014532444178),(1057,210015244214327),(1058,106115624296602),(1059,9408897944465281007823),(1060,139104127639708),(1061,34156139369264188121423945),(1062,33852911673072115048103966),(1063,544997684500291657),(1064,3383607),(1065,3088695),(1066,4464575970687882510377),(1067,2804202360970796040210),(1068,9372026958920352137279),(1070,17114685598),(1073,139101912670395),(1074,1139541013624758459),(1075,139103053766828),(1076,14698569890),(1077,128654538793125),(1078,15772475602),(1079,140202699612334),(1080,11437445230550093021225),(1081,1396149973036711961),(1082,999920078253678739),(1084,69955288727624088712262509493176033378),(1085,3800380596242677555223),(1086,140201558532283),(1087,986401580642582683),(1088,16980222155),(1089,140203907596471),(1091,927844339186753694),(1092,1878133001713328188),(1093,16175128734),(1094,13356228766),(1095,3383655),(1096,16980476097),(1097,188023401308239),(1098,3137879),(1099,1612345848116297807),(1100,1013430876733325465),(1101,1711436584387829820),(1102,544997684567408720),(1103,3383679),(1104,3137913),(1105,25301082174),(1106,3416405),(1107,3137657),(1108,139101912703165),(1109,1013431976647631002),(1110,3416445),(1111,3121529),(1112,563016480854868028),(1113,999920078253891738),(1114,66527030845490),(1115,139100973129882),(1116,9371950397727291392174),(1117,13909353974073183928361),(1118,3449209),(1119,4564091872698069243798862196621464),(1121,572023680713678910),(1122,1878069771338784859),(1123,139104396091548),(1124,210015244525647),(1125,136905372786904),(1126,210015244525630),(1127,1148521271623344282),(1128,16980345025),(1129,986392784549527699),(1130,1558298803558899738),(1131,12987016787982039982112),(1132,210015244394575),(1133,1612345848116297801),(1134,126459072594119),(1135,572013783833788489),(1136,61146779975912190292852171955702579228),(1137,1720444883153985591),(1138,9408974513905283350715),(1139,210015244263479),(1140,136904701649097),(1141,1720444883153936439),(1142,1585320401323122720),(1143,69827109388350),(1144,28253823080),(1145,25703686248),(1146,27918278760),(1147,9187564045975026213039),(1148,140203236114590),(1149,10330505466592283009044),(1150,131954818482281),(1151,121510263562434),(1152,596757225156504625426975752354),(1153,1630362445917511754),(1154,105561639608375),(1155,32342123319906909152313362),(1156,1540287703718445129),(1157,886397410731393649136785350679),(1158,896368328770778159954463834154),(1159,1540276157235519513),(1160,30830043577578349324943378),(1161,1080994218401947820),(1162,11437445232199628939305),(1163,13577312604388730871881),(1164,25636626529),(1165,139103322202300),(1166,1044962120432017571),(1167,11474739607242592477278),(1168,9408830389920309264538),(1169,1585320401255964752),(1170,186923151433796),(1171,13577312604388730609705),(1173,206716306792489),(1174,544992735221301270),(1175,12986944728738600329241),(1176,886435798775290912924251258976),(1178,9408974513905283481787),(1179,12987016787981905911881),(1180,13208337187768711438377),(1181,1058470719754035354),(1182,1148547112562811086),(1183,117110606168211),(1184,1612347497450889286),(1185,572025879401316444),(1186,572025878461775932),(1188,1540282755714572313),(1189,1711436585461702748),(1190,25569468520),(1191,93695551400730004187177010),(1192,119860996235427),(1193,210015244263483),(1194,1697907642758479940),(1195,4464580490782197825604),(1196,572023680109625406),(1197,25301082206),(1198,69827109388382),(1199,108202661326181395658629161),(1200,105565331120191),(1201,767597786244073872459924201513),(1202,139103993290939),(1203,927847638728401050),(1204,128656686538949),(1205,1139547609620979898),(1206,115154796441196758221381657),(1207,140201558532279),(1208,140202632208543),(1209,1148531167630713006),(1210,1148539964596166830),(1211,15385025960270732156983),(1212,11437274092114985500710),(1213,1396151622572630054),(1214,8633941019887496151101),(1215,1540282755110805583),(1216,12988048112295902568480),(1217,139103322218668),(1218,139103053717676),(1219,8560329705973391835302),(1220,1891580569482674205),(1221,128657827389637),(1222,131957302050973),(1223,1040435979809480854),(1224,14094177263506634293307),(1225,1720480622986649659),(1226,77078319217912082282799278),(1227,128658296758419),(1228,4612194984565888483376),(1229,34156139382775537094877263),(1230,119860995194963),(1231,14966702238),(1232,1058450378654703779),(1233,9187528014428355731650),(1234,954846689523851287),(1235,1711436585126076507),(1236,1022421581299998870),(1237,855787295844130979),(1238,1540282753298620441),(1239,1121520016971964612),(1240,1711436585461702716),(1241,71031550094847359164178591),(1242,1720444883153960991),(1244,8744810636617775857818),(1245,1058450378654703789),(1246,1004408832393609375),(1247,1139532216055341243),(1248,16175161502),(1249,122608164495519),(1250,986392784616775839),(1251,8523817057),(1252,3121273),(1253,68727597793340),(1254,139104396075196),(1255,24764211262),(1256,1053937981793312933),(1257,1612347497383510054),(1258,1720444882952609847),(1260,127008828047506),(1261,15504007314),(1262,1013430326977437892),(1263,1144019870682701883),(1264,1612347497450889254),(1265,70730351788228314702299290),(1267,89464975092337560468619289),(1268,1139534415682822330),(1269,34155733437280435375947804),(1270,1396149973305188390),(1271,188022797328406),(1272,15033163867),(1273,15034171487),(1274,104575662488404121520398365),(1275,22971951954095916701679640),(1276,572011034853228594),(1277,13577312604388730609711),(1278,2804229396314603143186),(1279,136904701575369),(1280,27505866598602031528951835),(1281,1396185707433091094),(1282,3137857),(1283,13208350699117684908073),(1284,96718234970215894344867865),(1285,11806425149670295044137),(1286,1878054926790713394),(1287,1878059874593038386),(1288,109962438058089),(1289,1769967986112372780),(1290,139103993036956),(1291,1711436584052170821),(1292,89464347903039054343880729),(1293,71335294313368899072360613),(1294,756688303973269527),(1296,188022797279254),(1297,136904701452441),(1298,63478344985927296229721284363619360796),(1299,9371810782839703584831),(1300,1540300898059329558),(1301,56494056013015842981386567069385064466),(1302,25636626511),(1303,8670929096825860751524),(1304,3320756231030534529047),(1305,188022796804115),(1306,188022796754963),(1307,1261042532360593416),(1308,96718677692073663508471833),(1309,71032583247640519693844639),(1311,114859537981652103437107245),(1312,623996741687014832859635843196),(1313,1585320401457225760),(1314,990912328639266975),(1315,16980467932),(1317,129208120098974),(1318,15772475550),(1319,13577312603838974894153),(1320,11437553315291882471449),(1321,117112149917858),(1322,89464680084053315413131300),(1323,1720444882952659003),(1324,188022797279302),(1325,8302025745497400500383),(1326,15168397474),(1327,13624737989),(1328,11437445230550361497641),(1329,11806353092076257017881),(1330,1711436585461309485),(1331,1711436584387567645),(1332,1860043827621642310),(1333,33852911673072115048087580),(1334,29017208394613598349262876),(1335,1878059875398467634),(1336,11806425149670295044143),(1337,28186763326),(1338,12765570287955625025562),(1339,128658297282707),(1340,14630772831),(1341,210015244476495),(1342,4464580486933705687069),(1343,1396146124410445846),(1344,542281817212254173516925198482),(1345,28714792440736857998065692),(1346,68010194893607204887429272),(1347,940872212773681076105990701121),(1348,117579473290164895916376086),(1349,11806479192864883712025),(1350,13577348635932918030377),(1352,104466155413658),(1353,72846082657525255842046111),(1354,72846340934460285912662152),(1355,103371643899063402742136914),(1356,16980213949),(1357,75264524574546076341141640),(1358,210015244181551),(1359,140202833830078),(1360,186922681475101),(1361,210015244378174),(1362,1531274456948449300),(1363,106115624296618),(1364,140202833617055),(1365,12618036862263828602905),(1366,1540282755110592543),(1367,10920940899535425970214),(1368,1711436585125978189),(1369,856711333598510710317392740415),(1370,990912328840544404),(1371,66525956980758),(1372,1827007),(1373,4464548950739855573017),(1374,1396149973036711967),(1375,1144019871287656606),(1376,13208337187768711766095),(1377,1058450378587496602),(1378,1148521271623278762),(1379,111225344837134234891591721),(1380,1531292598890307604),(1381,1711436583985127484),(1382,139100771614868),(1384,3121473),(1385,197367840686102),(1387,1711491017931202620),(1388,1878054926387994679),(1389,1531292599292960836),(1390,188022998654998),(1391,210015244476478),(1392,31132459558475586653667358),(1393,188025011920918),(1394,1711436583984963613),(1395,188022998655046),(1396,1540287703919845449),(1397,25636626523),(1398,10403119255),(1399,136905372737737),(1400,13208337187768711372841),(1401,188021991923734),(1402,72846304040963891955007624),(1403,71334925383000922126885060),(1404,210015244263455),(1405,1121499672852316308),(1406,8154442768665032343698),(1407,93700384780965678747672626),(1408,130305551278274),(1409,93700237206988899345645609),(1410,9408695262137526976658),(1411,15386372533259505950771),(1412,767598993767958985974502277158),(1413,140202632290463),(1414,8892344075504718618825),(1415,16980467931),(1416,139104395952315),(1418,70125372288515545213763736),(1419,2039945),(1420,14316384837784073633851),(1421,210015244132399),(1422,13691756731),(1423,1612350796187099209),(1424,954870333856481429),(1426,139100973129898),(1427,990909030104375449),(1428,3615931167705068355609),(1429,140202632241311),(1430,131957100691615),(1431,123709890977964),(1432,14020088508102268952661),(1433,24093122657),(1434,986391685037899923),(1435,11806208975238779363353),(1436,27717001310),(1438,206716307120201),(1439,1058467972988494019),(1440,11437553318590417354777),(1441,1711436585125814331),(1442,27717001295),(1443,563016481458626605),(1444,123153826127976),(1445,5111716931694100839933007115747475),(1446,1711436583582310429),(1447,544992735691186244),(1448,1540282755110658079),(1449,14094852773211955413023),(1450,1540300898462031945),(1451,8707921669113622519971),(1452,1544804497686536247),(1454,14093884482799194873911),(1455,1585326998728319008),(1456,1441211808504717344),(1457,13208350699117684908079),(1458,25637150847),(1459,117110606168217),(1460,8670969634170376544442),(1461,136350784225304),(1462,96718677764131257345040425),(1463,124259445407907),(1464,68727597793372),(1465,563016481123344469),(1466,139102986444987),(1467,103372529658063901541802006),(1468,70125667485961969869537416),(1469,631424684523306075016805220538),(1470,8855301946572114747451),(1471,131956429430987),(1472,140203504812190),(1473,96718677692073663307112473),(1474,15705137349),(1475,1135030266232471725),(1476,67103463608383188885553298),(1477,7084410014100092207255),(1479,140202430914719),(1481,594279229125681134248801173704),(1482,6937351674980158240907821528309785),(1483,1148547112294138030),(1484,8892393607402762928297),(1485,1008916276217372744),(1486,107212988154007),(1487,93695551400730004388536375),(1488,986405430141468826),(1489,140200350539951),(1490,8191340772507713486999),(1491,1693489815441162361),(1493,4612231016109069262903),(1494,69827109281854),(1495,72543851211628798138712224),(1496,1878129702909657138),(1497,927845989125177494),(1498,17114316895),(1499,1148540515224502446),(1500,130304745775252),(1501,16979959956),(1502,4464621031426389327922),(1503,121510733455532),(1504,196819561537603),(1505,4021732516828828614684),(1506,126455112474729),(1507,264946674347497482404600463388),(1508,117110606168221),(1509,139099832082580),(1510,1148541613863608494),(1511,140203907621057),(1512,140203907203230),(1513,16980517084),(1514,96718234970215894479085593),(1515,37782510941170765742432281),(1516,16980476117),(1517,136905372639433),(1518,1139539911093215405),(1520,67103500542409780936261790),(1521,1067457577909444781),(1522,36574175444388093037453337),(1523,2292152470063406320357208804917278),(1524,37783101313563758791450665),(1525,9371954865034578108441),(1526,113262516986039),(1527,1148531167496429742),(1528,206723622436985),(1529,140202632396983),(1530,8855446054064213532768),(1532,16980517037),(1533,1013428677173092512),(1534,102815747006615),(1535,4021755034826965467164),(1536,8892344075504651509961),(1537,108207494967686873783992358),(1538,767553957074780195950621507615),(1539,15033426015),(1540,15168397525),(1541,132506654982302),(1542,1139540462862434491),(1543,123159530414173),(1544,8892371098751951659166),(1545,1139541013625012411),(1546,17047486559),(1547,7748506298356499398804),(1548,103371643980144688172253238),(1550,15705358435),(1551,932350688801276086),(1552,1080990367828803655),(1553,8338770589565932830883),(1554,1612398624942915687),(1555,77077212345713665768980666),(1556,1144052858850607199),(1557,1612417324895764584),(1558,114857324674139622126485563),(1559,140202632396993),(1560,1878124204143911020),(1562,1053968770869780564),(1563,126039372086843656125562939),(1565,15385719596536963793082),(1566,12986944728738600329247),(1567,1711499815500619836),(1568,70729171052472615656767642),(1570,14020534418896909189245),(1571,70730351792736862400528581),(1572,138554573144173),(1573,1720480622986649694),(1574,986400480124199067),(1576,1144046262452740270),(1577,128656552321218),(1578,986394983572717723),(1580,1878139599186640988),(1581,13208350699117684842537),(1582,93998151876082978835996697),(1583,140203236516059),(1584,8855491097757337100342),(1585,117111008805013),(1586,8117540287063797547170),(1587,1117009262800502852),(1588,8707921672961711890605),(1589,1711473424000327772),(1590,855787295844196525),(1591,9298240005711164407900),(1592,8486367065097252626491),(1593,1891617409095147612),(1594,140203504689335),(1595,129206710714514),(1597,10331185593159211221141),(1598,124259109716130),(1599,8080592745273945858196),(1600,9187491980684071444640),(1601,1058470717337813140),(1602,105565600006207),(1603,8228243272802927886523),(1604,495234048322944220408935358528),(1605,140203907571902),(1606,8117553796212875280533),(1607,792351145461577608284103737376),(1608,1720498215844266111),(1609,13208377722364716572713),(1610,67103500542409780936302778),(1611,8191340772507579359426),(1612,77078319145840743074250911),(1613,11585393017643304673306),(1614,1878139595965022300),(1616,210023768080566),(1618,108207347366699492203839584),(1619,7084387493899240202298),(1620,122608030015637),(1623,1085495068377850032),(1625,227066198311094),(1626,140203907342523),(1627,8154447284909244899501),(1628,1720498215441129530),(1629,139652204838995),(1630,67103463590368790980288686),(1631,13577366650333239771184),(1632,64080152534292386418294848),(1633,9187433415193459392658),(1634,1058463024514875541),(1635,986399931912011934),(1637,140203907596475),(1639,9298158932676165722259),(1641,100615918379154),(1642,999919528095088794),(1643,123709756711065),(1644,1747465381138309164),(1645,209465086189671),(1646,70730462473201304254800026),(1647,990912328840544403),(1648,139103120875733),(1650,105563922063512),(1653,11437846116895210397755),(1654,124830888989088999701184610),(1655,114856808165305007630811195),(1656,105561505374267),(1657,105565599539261),(1658,139103993299147),(1659,1612347497450889295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9345ba845b02d1 0x1320b4ca5d0c0e 0x117c026424d9072 0x11aa0b4c11302d2) (w 0x145c00580a9076a 0x5a4302804d0a32 0x34459a41138226 0x44a0b4c4b10326)) (q (w 0x18f2036ca5d00da 0x76435f883b064e 0x1094171806703aa 0x1df43e18b770906) (w 0x30a43fe87e70f2e 0x22b4373865315ae 0x1d043a387490daa 0x76640586310e86))) (q (q (w 0x330c00f82d7060d 0xbb60028257024a 0xdd412d811d03b1 0xf8c11382ed163a) (w 0x2fb415b80a70c0e 0x1d4148823302de 0x44c2a98a5d0cf6 0xb62036c06d009a)) (q (w 0xac02e815d0446 0x1d452e85c500da 0x1b602681130aa6 0x1d6054812110e9) (w 0x2e1c016836302d1 0x2a443a807508d6 0x181428c851513b6 0x134089867b00da)))) (q (q (q (w 0xcdc5ab8b1c80db 0x63c0b780a704ae 0x1b413f8a5d043a 0x9dc50d4113809a) (w 0x95c299812f066e 0x9fc10e818f014e 0x1b452e81130ab6 0x44e0268a4b009a)) (q (w 0x56c140896906a9 0x7cc58b848f07ae 0x10e40028b1d04f2 0x2408981d1066a) (w 0x486026806d14ba 0x5a6092822d04a1 0x7460ad80290bbd 0x134090816982d2))) (q (q (w 0x18c2090ca5d0226 0x227c2f3882310b2 0x187c39b872f0e16 0xe340b283bd1012) (w 0x140da8b2f045a 0x44c2d78c490a7a 0x4842ac806d04fe 0x96c52e8009009a)) (q (w 0x2974026811303a2 0x2974089804d02d2 0x123c58e41138446 0x95c12c80eb0a06) (w 0xd9419a853b0252 0xbc05386170872 0x16e452e80090b8a 0x1b402681130aa6))))) (q (q (q (q (w 0x486318880a8227 0x93452e4165913e 0x13fc043801282d3 0x10e419983d116f2) (w 0xc6c1e78b1c810f 0x26ac22d85af010e 0x57409482d904b2 0x9fc02e83b502ae)) (q (w 0x44c2e6802d0056 0x2974004804d00da 0x574611408782d2 0x32dc12b82d9036a) (w 0x6d6597845b0306 0xb620e8c363079d 0x2c740db81d9842a 0x268c2d781b503a2))) (q (q (w 0xac13f80870ab6 0x1b408985cd005a 0x5a452e8009009a 0x13408985c30446) (w 0x2c0ec8cce810f 0x146428b802b005a 0x1b413f804d010e 0x1b403a89da80db)) (q (w 0x13404385150c0a 0x1d61dd806d8446 0x962043cc4104b1 0x44e017818903a6) (w 0xa407c82170bbd 0x181c22e8a5d0226 0x3ea03ac07500da 0x18bc3a088ad15ae)))) (q (q (q (w 0xc8430383e31016 0x263c12d81290a76 0x3e407b89c304b2 0x171401784db014e) (w 0x154c33d83bb14ba 0x1b4259804d00ea 0x3ee2c0825680eb 0x21a089c0a71089)) (q (w 0x88c03a41698052 0x73c469800a80eb 0x1b41dd822d18a2 0x1d428a85190a2e) (w 0xb6404341b5809a 0x1b460881b4836f 0x170c27341d1809a 0x1340da806d03a2))) (q (q (w 0x29c07c8168836b 0x1d428c8515036a 0x21f203ac04d00da 0xe441f041b58baa) (w 0x1d42eb88f883a3 0x76603a8b8f009a 0x8763d489ed0f25 0x8b61da830101b9)) (q (w 0x257a126c4e31615 0xc940a380650dea 0x9fe126802e84f3 0xa063dd8c890f6d) (w 0x23a176c6e30e25 0x74420b408f8966 0x10cc1a880ab069a 0xfdc00985af011e)))))) (q (q (q (q (q (w 0x18ec582822711ba 0x74c32682ed068a 0x8a41fb86070052 0x26bc26c8c46811f) (w 0x204a055c3f7091a 0x2e0c3c741d18cc6 0x32943ad87bb0f4a 0x1cec37888790ca6)) (q (w 0x1fc3d142ed8e6a 0x1fe3f987590f1a 0x23e05585c9011d 0x325423682ed18d5) (w 0xbc271863b05f6 0xfdc60e81a703a2 0x23c2c28bdb0156 0x20a055c2270446))) (q (q (w 0x2aa0d3c2790c02 0x322a055c08f1052 0x2ae04780ab17de 0x16140478bb70b41) (w 0x18a405584370c2e 0x2dea047c08f0bba 0x23c27082230b8e 0x1e4c0d387788157)) (q (w 0x212c3af88170e0a 0x1ef20e8c7cb0fe6 0x74213cc7bf0502 0x312413c8549183a) (w 0x10cc38d41d19002 0x147c114801303a2 0x16bc0f381bb024e 0x93c303822719c2)))) (q (q (q (w 0x123405582c70496 0xed4231846b177e 0x171c31d888d075e 0x23c015802d09c2) (w 0x16ec047c22307ee 0x74666f800a8157 0x181c07884111905 0x325c1688b8b192a)) (q (w 0x185c31c8b690ba6 0x23c11183f70ad6 0x18e40df40ab8156 0x2ae05584330c2e) (w 0x2ac31d85d11279 0x174443e40ab811e 0x23c0fa80aa849f 0x174c63a8b968157))) (q (q (w 0x23e113808f0156 0x1fe43d485a51705 0x1daa055c75f0f26 0xfdc396885d0056) (w 0x9e617c835083eb 0x317c04785d517e5 0x17544144281811e 0x23c176c5d705a3)) (q (w 0xbee62f808e85f3 0x1efa18dc5170c0d 0x2f52055c8210156 0x1eb43b182930b4a) (w 0xc9e3fe87970efa 0x1e7203fc07f0f71 0xcde3c287531706 0x13d41a6c1090eb1))))) (q (q (q (q (w 0x1ee43f98337078e 0x1ce439d86e70ca6 0x6a412b433798d6 0x276a1a8c3b304ee) (w 0xe36303836580aa 0x309a19bc3371011 0xcdc236802f09c6 0x17544b580ab0bae)) (q (w 0xa040478223086e 0x2762140c2f9135e 0xe3217cc6071072 0xa0420d808f07ee) (w 0xa0604785c107ee 0xfdc17d831b192d 0x21b2140c281011e 0x27fc04742fb87ee))) (q (q (w 0xd42047c2810866 0x245c3ea428180aa 0x1c2c30e88210ffa 0x182c38f8725115a) (w 0x180c3cb4337900e 0x20d4005439b8f86 0x297c61343cf93b6 0x317c1fb83d788c6)) (q (w 0x152c3e5442585da 0x201c19b880508af 0x11b42e0808f1892 0xf5a19bc425092e) (w 0xbb41fb8337091a 0x1c7a176c5cb18be 0x6e448943379112 0x1eec5d5881287af)))) (q (q (q (w 0x62443e8250884b 0x29a438e4189805e 0x1f2c19285450c16 0x201c25982ed1002) (w 0xb2431d4459811e 0x117e2a287ca88b7 0x200422f8c251005 0xbb430787250de6)) (q (w 0x1cd445e8ba685db 0x1c9437988da88c3 0x11b463544b18c16 0x3124230861c8a67) (w 0xbb4047880688c3 0x180c5b5877a85db 0x21022a4c79512c6 0x171c4ba429d853a))) (q (q (w 0x2994568817e8ab3 0x15ae2e982ec82ff 0x26522c5c5c9103d 0x10943c745a18ba2) (w 0xbb2212c80f0f4a 0x29423545a78ba2 0x1cac303800b0b0e 0x116417683f70e5a)) (q (w 0xbb62b585a7005e 0x184c393867d0ad9 0x15ae2bf880288b3 0x1c9c33e8bb30ad9) (w 0x2c522b6c82d0c16 0xcc418545878ad2 0xe041bd84ee8617 0xede18083b68b4f))))))) (q (q (q (q (q (q (w 0x181a2dbc3090c0d 0x2a645dc45bf825a 0x45c2b645df8e06 0x30ec10f8586822f) (w 0x45c6468b7f076e 0x2ad466f80490e46 0x72c31c84e107ee 0x1c7c27183cd1066)) (q (w 0xd142eb882d0c16 0x316208bc08f05da 0x182c38f811708da 0x23c2eb882d068a) (w 0xbfc58e8188822f 0x265c0058607024e 0x11a42368c6e8313 0xc5418b898b0312))) (q (q (w 0xfdc2eb882d022e 0xbb41a284e309c2 0x138c270802f011e 0x626166820c822f) (w 0x201a0e5c5df0b65 0x2a4208bc08f022e 0x74217fc2cb014e 0x326447c41d1892e)) (q (w 0x181c28c851703a2 0x33820e8c3f70bae 0x21f431d43b7822e 0x118c55a882b06c6) (w 0x2b121b1c3f708ca 0x331c62941818302 0xd8c01082770302 0xfdc2318465014e)))) (q (q (q (w 0xb246364181822e 0xecc1088c7a86c7 0x19f42c38139043e 0xc143058727075e) (w 0x20cc017832f0016 0x23c0e8882d05da 0x9dc1b182ff092a 0xeaa0e8c181177e)) (q (w 0x79c0b8841102e6 0x9440dd83b30572 0xd8c0c18137005e 0x2a4140417184ee) (w 0x125417f817103a2 0xedc2d78181177e 0x118a0b8c2ed1066 0xc5c18a83f718a6))) (q (q (w 0x105463f417385da 0xc5418b8173177e 0x201c08b82ed02e2 0xc044f14171811e) (w 0x30ec38f41818762 0xedc0b881838c1e 0x175c2ea802f1616 0x2cb45f041bb822e)) (q (w 0x31ba0e8c171022e 0x11b4047882d076e 0xbe20ddc1bb03a2 0xfdc23588f9014a) (w 0x2e220e8c5d7170a 0xfdc5c28b2d0aca 0x6ec0e882ed062e 0x23c4038171022e))))) (q (q (q (q (w 0x45c4ee82ec822f 0x25a41e884fc82e3 0x1364216846302e2 0xbb41fb8117091a) (w 0x138c2708b81022f 0x6ee17d811682e3 0x5620e8ccdf18ed 0x174c08b4159859a)) (q (w 0xfdc59f81d083cf 0x45a0e8c171022e 0xdac5c442818b42 0x174c14042f98056) (w 0x4ba140c497022e 0x4e428e818502da 0x13141a785870016 0x5b446e860682db))) (q (q (w 0xa040df82f907c2 0x12545df808f07ee 0x45c0b881d10b96 0x2d2a0b6c2ed1066) (w 0x6161fb85d30ba2 0x1eb2140c3f51771 0x2144310874f0736 0xbe638f871d115a)) (q (w 0x1e543e0896d0c41 0x1fec3d588250ec2 0x84412d82f90c16 0xbe609c821f127e) (w 0x17441f083390b0d 0x1540c2882d05f2 0x172c419816d000e 0x11b45df8495092e)))) (q (q (q (w 0xbb4047817103a2 0x313466a416d822e 0x14c437487b8830b 0x74640287f30eb2) (w 0x5b418a83f718ed 0x212217dc11705da 0x2a641fd8119013e 0xbb424b82890e06)) (q (w 0xfdc24b8a3b00aa 0xbe40094055800a 0x144236840f04f2 0xac052818508ca) (w 0x7d40df81e70cce 0x6ec41682fb00aa 0xfdc0b6831702e2 0x14608b82ed011e))) (q (q (w 0x10b445580e70a01 0x14426c848d05da 0x123442385d3005e 0x14608b805107ee) (w 0x1f043ca86030ec1 0x1a5c38f860f0f56 0x17240284055993a 0x604235409f90de)) (q (w 0x45e2d88050814b 0x834184812b0a3d 0x21fc64a807f0c0e 0x2bb42e085c90b8e) (w 0x118c0288ab50092 0xbb4593809f08ca 0x1fe04f817307ee 0x2c7417f836317a1)))))) (q (q (q (q (q (w 0x1fc24a8bbf00a2 0x1fc23680548233 0x161408c82ed1066 0x144441808f00a2) (w 0x15243e04119813e 0x1a6445e8bf10f56 0x89452085330e6a 0x23c02885850b82)) (q (w 0x46418a841518fe 0x1fc5df849505da 0x1442c2846d00aa 0xc5420a8c7f011e) (w 0x2efc24a82ed0232 0x25bc4d4405580fe 0x2e142e3851f174a 0x31fc02a86070b82))) (q (q (w 0x125408c8315082a 0x1441fb807f177e 0x15608b809f05da 0x15602a85bb00a1) (w 0x14402a84d91801 0x1563ee805185da 0x1e943c088971215 0x4f40c4878c80ff)) (q (w 0x225c19489e110f6 0x1c943798c1d1002 0x1f74510805f14b2 0x182c38e86a50966) (w 0x200c2eb882d00a2 0x180414e894e811f 0x68c32d409f87e2 0x59c23f8981191e)))) (q (q (q (w 0x1b44084806303be 0x1eec3ad87750906 0x84c09e89e11806 0x6f4166820d02b2) (w 0x1b9c39286f30ca2 0x17c39486530e4e 0x182c38e86a5084e 0x23c403411787ca)) (q (w 0x4662eb804c811f 0x3112047c08f00a2 0x33b438e4159915e 0x5c64e48c4482db) (w 0x117c40041739012 0x616133865a8303 0x1fa047c5c9011d 0x207203fc7a50652))) (q (q (w 0x23443c7883f08da 0x1b740f881e903de 0x1fe10f893100fe 0x23a0c4cc370f51) (w 0x99c339408f8ba6 0x28d4277804f06f6 0x1b9c4c48adb0c42 0x22f445288ad0d4a)) (q (w 0x1b3438f871d0e4e 0x6ee1f286d10c1e 0x22d2047c08f10dd 0x66412141e783d2) (w 0x109a0ccc25d05c6 0xca4195809f10f6 0x1b740bd8ae0813f 0x25045e08421121a))))) (q (q (q (q (w 0x1c7c39286f90de6 0x2f045cf41f58c16 0x1c9438e86f310a2 0x73c59242438c26) (w 0x293c47042798592 0x2a342ca89ea853b 0x68450942ed924e 0x1adc1888b4f09da)) (q (w 0xbe6260864b107a 0x192c36181f50f45 0x27c3c641f58982 0x1a9442882dd022e) (w 0x1bcc4a089e10e3a 0x1fcc0fa860b0e4a 0x11244008897037a 0x182c39286f3183a))) (q (q (w 0x175c13c80d3105a 0x83208bc05500a2 0x193416681f599a6 0x45c40142cd94ee) (w 0xb361668c36822f 0xb460e81170f52 0x20b4305871f0052 0x1442eb827901a6)) (q (w 0xefc54641178ba6 0x1904345883d02a6 0x19c03485110a26 0x7a44bc82010dba) (w 0x1c94385871f0526 0x1c7a0a9c71d10a2 0xa40168051059a 0x9e640b880f0a16)))) (q (q (q (w 0x1e2a166c08f08b5 0x1edc3d082bd038a 0xbee0f48bb0838b 0x1eec3d282bd0f1e) (w 0x109c15e807e85ff 0x25045e082f90f72 0x71417f8897109e 0x1bcc38581bd011e)) (q (w 0x1c7c39386e70e4a 0x34c305871d0d4a 0x1fe60e83e500a2 0x1ef40dec2bf0c75) (w 0x45c2e9808f00fe 0x15416685c9105a 0x174c13c407f8bae 0x20b4305807f0f52))) (q (q (w 0x14416680d30b92 0x1304556407f8bae 0x2adc0fd8528822f 0x22b45988808838b) (w 0x200c402860b0e3e 0x203213cc82d0fe6 0x1fd440788131662 0x174c2eb8278857f)) (q (w 0x197a03fc05500fe 0x18845a6830f04ce 0x7b40f5883d0c82 0x6ec45a84bd0982) (w 0x1b9c38f88ad114a 0x1fa0ddc60f0e4e 0x5b4418407f8b92 0x5b640d88210a16)))))))) (q (q (q (q (q (q (q (w 0x1eda03fc07f100d 0x9e63d0878b0526 0x16641238a310401 0x272c35088510b2e) (w 0x7a438f871d021a 0x1ecc3c382610c1e 0xbfe3f3879f0fc2 0x1fa0b8c1710f59)) (q (w 0x201a03fc0510232 0x22da08cc80508ae 0x175403f802f014e 0xc1638c87728603) (w 0x55c02e4309900a 0x1fc47c405d8a32 0xc0618082cb061f 0xcbe2a5854d0ed9))) (q (q (w 0xce63d08ad90f15 0x52428886830491 0x54c45a806702f2 0x2d40f4820103fe) (w 0x1e343f98c8507ca 0x1a8442886530f46 0x1c7c38e8729114a 0x1ee429084490c1e)) (q (w 0x14418087dd1006 0x54e25e8a588293 0x17044028149100d 0xba408382ec8293) (w 0x77c2a68295046a 0x18f40338af285db 0x76c2f4434f8cca 0x84c3ac43638b2a)))) (q (q (q (w 0xe6e3b98be506f7 0x22d4241851105f1 0x2b1c17683bf13d6 0x1b9c3b98a8d06c6) (w 0xa5439486530e4e 0xc1430787250e16 0x35440187f30422 0x1fcc108839a85db)) (q (w 0xbc3d187dd05da 0x524180807f0baa 0x201440387b900a2 0x17544b941498b82) (w 0x23c0a482ed8c76 0x1fc2ee414980fe 0xbe404f43018bca 0x27845e08941029e))) (q (q (w 0x1fcc400884f0f1a 0x214439286f30e16 0xe74305871d0d4a 0x1ee402887dd0602) (w 0x17940a4882d0292 0x1fd42858338813f 0x21ec17c8a208603 0x2f044f0884f029e)) (q (w 0x1c7435286f3112e 0x182c392870b0a16 0x54e195815285f3 0x1f8a04fc09f1005) (w 0x203a19cc051090e 0x274454043638316 0xa4413d8b25116e 0x210458382010062))))) (q (q (q (q (w 0x121c3bc866910f6 0x1444f08bc11272 0x214439286f30a16 0x54c1f281170e3e) (w 0x2d8c307871d0d4a 0xe6e30787250de6 0x14b40ff8329160d 0xe6c665882c8757)) (q (w 0x27c1b183390fe6 0xce6047807f0292 0x1fc19c818b0f25 0x121c407418b813e) (w 0x1c7c24381888673 0xce428580510c1e 0x200c04f81490316 0x6a40c9409f900e))) (q (q (w 0x2a40fa82db0252 0x9ec59288b70142 0x1fc16385e5165a 0x2860288149013e) (w 0x542054c5e50bb9 0x5e411c823f1416 0xc34586c3121a 0x27845e081518c82)) (q (w 0x1bcc32981f103de 0x1c9439486dd0df2 0xf94305850b0e3e 0x1f6c3d087f70f6e) (w 0x7bc0a8418b8a7e 0x2f043d1866b03e2 0x14fc1f2850b13c2 0x1c9437986f90e3a)))) (q (q (q (w 0x20c438f87290ca6 0x200c22481f9073a 0x200403f80a900aa 0x54604f81490142) (w 0x330453e847f1075 0x1adc486831102ee 0x1914001863d0d82 0x2f0433581f103de)) (q (w 0x1ef43cd850b109e 0x1be438586f302a2 0x20c438f87250e3a 0xe740c5805507ca) (w 0x1124400853f0152 0x27c0fc805100fe 0x1772001c1490142 0x286047807f1106))) (q (q (w 0x284054c5c71009 0x201c0a4809f0006 0x27e18087da8007 0x27c3ee82f90f19) (w 0x2004401860b0e3e 0x179441685b501a6 0x5240478003057a 0x62447a409f80a2)) (q (w 0x27c2ac8c1d105a 0xc15e85b501a6 0x14403f808f0292 0x175403f88288007) (w 0x1e345d587b8813f 0x14404f81711012 0xbe43cb40a18006 0x182c38f88ad1662)))))) (q (q (q (q (q (w 0x1fcc3ee82bf1006 0x182c38f88ad0bca 0x34e02880030142 0x14fc41789c9057d) (w 0xc05080d30bca 0x27c0b940a180a2 0xeaa04fc0510006 0x165c32e814f0536)) (q (w 0x7ac1338a2a81a7 0x2d8c31083eb169a 0x120445688a514de 0x225c3f981171006) (w 0x1a9439286f307ca 0x45e307871f0e3a 0x52643e89c5005d 0x2d3430e826701a5))) (q (q (w 0x1fcc60786210376 0x202408b85451006 0x1c7445686f310a2 0x144307871f0e4a) (w 0x1ee43c68801183a 0x27c00180a100aa 0x28628581e6813f 0x1f9c3d6881b0f2e)) (q (w 0x1e7c0c882fe81a7 0x546163863a822f 0x202204fc09f011e 0x1440ac40038006) (w 0x201c3078003013e 0xd3c0338a7e813f 0x56632e883b0c8a 0x1fc2ea826f0291)))) (q (q (q (w 0xa9c55e4149813e 0x1a944a5848902b2 0x99413188ad10a2 0x1c7c38e85110a26) (w 0xf9430788b51396 0x1e34401859103d2 0x15400181490f46 0xaf2001c5c1100a)) (q (w 0xe04f8003011e 0xae40a4c08f0c75 0x5b44094171813e 0x183c147871e82db) (w 0x5c402a83e5183a 0x27c04782bd0006 0x27e4b28003900e 0x21f404f88e50005))) (q (q (w 0x66204fc0030ba2 0x191c0ac86850132 0x2660f4820100ce 0x1c7435281530485) (w 0x20043f987a30c16 0x27c02a878d0f72 0xc2dd85cb105a 0x52202ac08f185e)) (q (w 0x15403f809f97de 0x2c62001c0030ba2 0x201a02aca6519b2 0x29c4f140038006) (w 0x1dcc62e887280ff 0x189c1eb84f88293 0xc3c02641538c46 0x1e320b8c0510006))))) (q (q (q (q (w 0x156c40287590292 0x1fcc11484410c2e 0xa2c66141498f72 0x219c24e86c7000e) (w 0x172c2ea82d513c6 0x5c40788051009a 0x5ce04780030c76 0x54c433828b0d9d)) (q (w 0x5cc1fe83ff0016 0x23c2e5863b0b82 0x5c40288003009a 0x5ce16b8cc282a7) (w 0x1e8c0f482910291 0x1342e082cf0f1a 0x5c4047863b049a 0x526028800303b2))) (q (q (w 0x194c3d18a390eb1 0x89c1938c450e76 0x1ee451187f30156 0xa4416781490b82) (w 0x764026808f0c76 0x5c4126815300a2 0x138c4b840038006 0x2ae67989ca811f)) (q (w 0x22b43798cf7150d 0x213c38f8725113a 0x20bc3f185910c1a 0x1f9c3f087df0f66) (w 0x5640128c048293 0xf9445a850d0a1e 0x179c44b8a8682a7 0x7a42c8853f0f36)))) (q (q (q (w 0x142c5378189163e 0x1bcc385871f115a 0x1ef20acc60f0e4a 0x56440b87a71756) (w 0x336c5a1415987ca 0x1e0c3c0879318c2 0x5240b6842502b2 0x1e1c41780b282b3)) (q (w 0x175c2b340b38f3e 0x5b600184d90b92 0x34c0b8c02d17e5 0xb340b688251026) (w 0xc26c85d700a2 0x17940de815881a7 0x34c30c8051059a 0xc26c84eb0bae))) (q (q (w 0x5642e4880482b3 0x1dec10f87c082b3 0x7a42c885db1686 0x7a4335872f0b16) (w 0x1e543d583e50a16 0x5643f288191022 0x175c02880d3059a 0x34e00184d902e2)) (q (w 0xc26c81d30c75 0x13e44408cdc82b3 0x136431d849101e2 0x34c47c416d8006) (w 0x92c48d417182da 0x18ec24883b51242 0x34c017800309b2 0x2f442b3418982da))))))) (q (q (q (q (q (q (w 0xc26c81710312 0x5b6404816d01a6 0x2c1c2ff83290389 0x2d341f2865d02a6) (w 0x166c5584171915a 0x140c04484fc8313 0x13641da83af117e 0x22b44a5846d0006)) (q (w 0x183c16e8b8f0e3e 0x9aa044cb8f005e 0x62427d80bf0336 0x22b437c894b1362) (w 0x5243dd88310e3e 0x16d42c885e50c32 0x8cc27580510112 0x226168800309b2))) (q (q (w 0xeac19481fb156d 0x19720a4c3e5160e 0x19720c5c5970b32 0x272c30e82670912) (w 0x20a20c5cb4d0316 0x5b404480a901a6 0x6240b8408981a6 0x1c94379871f115a)) (q (w 0x183c38e86a510a2 0x22440140a98a7e 0x5c630c81828113 0x5b404485c105ba) (w 0x66617d87a48307 0x664285814914dd 0x22b437988510316 0x183c38f87250e3a)))) (q (q (q (w 0x45c148878d07ca 0x14430c82dd0892 0x27c00184d90c76 0x5b404480d30306) (w 0xbc55487b2822f 0x2245e681708293 0xc069816d0b82 0x1eec050878282e3)) (q (w 0x27c0a48bcd0f36 0x34c08b80510006 0x2032050c08902e2 0x28fc24481530b82) (w 0x1a8442886a50d1e 0x43438f871d115a 0x2eac149860f102e 0x7a402887e10f7a))) (q (q (w 0x1e9c0478aa90f22 0x34c00180a1005e 0x140a047c16d0112 0xc26c89210182) (w 0x2861d783b50056 0x171c050846d08c1 0x23c2ea816d0c32 0xa9410340898112)) (q (w 0x224403408f8a46 0x2865a380a88113 0x2641c18385169d 0x296426a83a11782) (w 0x5340348067107e 0x2d45848201029e 0x1bcc42886a50ca6 0x1ca445286a10e16))))) (q (q (q (q (w 0x7a438f87250e3a 0x14fc1f288310526 0x204c3e187e70f5a 0x14fc2ae40698f2e) (w 0xe406b40998f4a 0x4341228247023e 0xa4c0bf89790d2a 0x1c7c350809904c2)) (q (w 0x1ca4329871d10a2 0x2843d240998c1e 0x266059809903d2 0x24b401d8af3011d) (w 0x1434287863d00ce 0x1a9453280550312 0x1ca445686dd10a2 0x14fc418871f0e3a))) (q (q (w 0x1ecc3dd83e503d2 0x1a43c680990f36 0xee2b884eb0c5a 0xc2488cf509f1) (w 0x13640ac863b005e 0x23e49a80698006 0x2f3204cc5d3013d 0x1a404c803b0ba6)) (q (w 0xc2f285cb011e 0xee044844900a2 0xec034c5bb1009 0x201c04485d10112) (w 0x7644f488088077 0xc01d84d900a2 0x1440ec87a28113 0x1c1c2f0408f8076)))) (q (q (q (w 0x14f42ad8c491876 0x76426c89e90b82 0xc01d804d0b96 0x2fa43b9409980a2) (w 0x170404c8804813f 0x26601d8051009a 0x145c29d822702c1 0x17544f180a50012)) (q (w 0x26454f85d705c2 0x76426c804d0b96 0x28600180510076 0x27c39a86990439) (w 0x14ec09e87b91686 0x10e41e7833511fa 0x18141fe83ff0c2e 0x27a42e08c490142))) (q (q (w 0x23c14885d50b96 0x76426c804d0112 0xc01d8a9f00a2 0x175c13f40898132) (w 0xec028804d0baa 0x17545f98088811f 0xc26c8051009a 0x802001c08f0076)) (q (w 0x23ba01dc0db01b2 0x129454c4051853e 0x23e31286230113 0x201a04cc3f914a5) (w 0x5204fc7dd125a 0xe6425640158006 0x139400184e68143 0x2a61818606814b)))))) (q (q (q (q (q (w 0x260a059c5130db9 0x2d6312862304fa 0x412060c46f0fe5 0x16a44c140d388ea) (w 0x19456e40d78c4e 0x264c653863081b3 0x4161f2899c81b7 0x45e3c4829f0f69)) (q (w 0x45a08fc4790fb9 0x45e318862f0992 0xecc13b83db071d 0x2b24404414983ee) (w 0x142008838829b 0x53e2a98617085e 0x54e4f682d30409 0x1a640acc74301b5))) (q (q (w 0x54e405878d02a6 0x58651389df194d 0x53c26d806d02a6 0x17042e1864d027a) (w 0x8a411185190a76 0x154c30b842f042a 0x53e3508c9a80db 0xbd40f4866d02b1)) (q (w 0x1e3440589010a12 0x185c21782150446 0x54e3d18553044e 0x13a20acc5c100da) (w 0x5241fa85f301e6 0x5260618ce503ee 0x5b657188950c61 0x1e1c3f489a50fb2)))) (q (q (q (w 0x5340b286ca82e3 0x11c02481710fda 0x6dc14880f50016 0x170c2e28149010e) (w 0xfa40ac81d90b82 0x16e403689010c0a 0x89c10a82290446 0x11e2a98617085e)) (q (w 0x2afa036c5c30669 0x52612b825101e2 0x17040f9858102a6 0x185c21c806d008e) (w 0x154c10a82270446 0x53428c8122829b 0x185c21c806d008e 0x2d043ac40478aa6))) (q (q (w 0x2402036c7430d32 0x89c00485170152 0x11e0238553042a 0x412054c58f0c3d) (w 0x1fca091ccbb0006 0x31c07d4047808e 0x9ec31288c705ae 0x53c3a040fb9622)) (q (w 0x1b544d68b40829b 0x53e47187430d32 0x5663ac8153897e 0x1e2c3ab86030f41) (w 0xd3427841658f6e 0x5fe34987bc82e3 0x31f20c1c0d90eb1 0x53c3c6418b8e56))))) (q (q (q (q (w 0x11c25f87b90eb2 0x11e11482150446 0x202c0a7c0030fd9 0x1704023880a8333) (w 0x6a659988da808f 0x6a425f85fd11bd 0x2c417441a98a82 0xe941b041b7820e)) (q (w 0xd41418a750377 0x15cc14140018002 0x13c01b80350dba 0x10141c186b10b3e) (w 0x19d438088a507ce 0x2ec1c186490036 0x2b2c30e8405034a 0x13e45688a507ce))) (q (q (w 0x1d943e286a70f5d 0x256c41841bd8f32 0x79e251853a838b 0x2344448898d0141) (w 0x191428786dc8143 0x7ee450891883eb 0x22a103c4a10831 0x20a02bc0570222)) (q (w 0x28a2041c1a70bfa 0x1952045c06516b2 0x219406b4111896a 0x441a040d7816a) (w 0x194033883f0c7a 0x504352865103fa 0x7fc070850d0a56 0x151c29385ff0406)))) (q (q (q (w 0x21440a387250de6 0x10b454a40118e3a 0x386007833e80cf 0x18720a0c5a70809) (w 0x295a0d3c4890b2e 0x42427a41fd8972 0x33c0928afa83ff 0x6b44c2802302e6)) (q (w 0x1894313839915fa 0x33c57d417384f6 0xfc5dd40cf803a 0x33c50a80231372) (w 0x18943138399000a 0x125c03a421d84f6 0x189c10e81730006 0x10345e5417384f6))) (q (q (w 0xeec31d421d930a 0x1f1c3d1423f983e 0x129c50a42438f72 0x2aa442e424b8c4e) (w 0x1f1400187b4849b 0x164218820684fb 0x9fe45389d4840f 0x1eec3c786030eb5)) (q (w 0xf7422242838f4a 0xbba145c5030a02 0x11a2147c273056e 0x464305409b8136) (w 0xa9e15b8250854b 0x291c31183930b65 0x13fa15ec98309fa 0xc541a542bf81d2))))))))) (q (q (q (q (q (q (q (q (w 0x143450642cd8662 0xb4e0c7825685a3 0x18920ffc3c703fd 0x254441c42db931a) (w 0x94407882d885c3 0x19456942ef84ae 0x200c3c68325163e 0x20143e588010eb2)) (q (w 0x291c044824a85eb 0x92e1618ac28113 0xbe607580e90419 0x17d428380ed09f9) (w 0x2428c898685f7 0x137426f802e85ff 0xc0e45d86128603 0x1e3216dc28d05b5))) (q (q (w 0x22e3ac87f30116 0xa640fe8a0514c5 0xa5c12e8be683fb 0x32c5c9430f852a) (w 0xe3a065cbaf003e 0x32bc1c882eb044e 0x188c3128a990042 0x33c0938b6e85d7)) (q (w 0x219c1fa88c705ae 0x33e17585ad130a 0x18ea038c0710015 0x145c11641278602) (w 0x33e0678bd2845b 0x90c175c3ed0fd9 0x154c2c2804c8623 0x1c844844327819e)))) (q (q (q (w 0x1e8c3e5880119d6 0xbae19382ea866b 0xcd219cc4c91015 0x158407d433593e6) (w 0xfa419a40fb819e 0x154c2b080fb042a 0xbac19380cf0abe 0x3ee1d680cf8446)) (q (w 0x452175c35b178d 0x2662065cbaf0196 0x2eba08ac59d04ce 0x18ea065c0cb01d6) (w 0xd140ec41b5836a 0x12fc121432792d6 0xf8c10a87f31016 0x13400180751072))) (q (q (w 0x8541214335864e 0xcd44f484b3067f 0xc03a883907c6 0xc6a19ac327009a) (w 0x13419a800b07fa 0x2634381431b864e 0x234418d401f803e 0x10fc47484e68637)) (q (w 0x18bc0a68766866b 0x48c0de414d91fa 0x12cc2c7825b029a 0x11a4046821505aa) (w 0x188c31381b91226 0x234403a822707fe 0x33c19380030636 0x29141cb8393066a))))) (q (q (q (q (w 0xc48985b3044e 0xb540678327009a 0x189c0dc831b07fe 0x2e520a6c2290c46) (w 0x1d443c186990daa 0x18c404587430f36 0x8a40b087dd1016 0xc03a84910446)) (q (w 0x1d610a814d064e 0x5ba045c10709e5 0xe64312414d81f2 0x2554307416f91a2) (w 0x77c0fe41bd87ca 0x1dd43ad87bb0fea 0x7f640787a50fde 0x1d543d98bd70fb5))) (q (q (w 0xb563f387d90f3e 0xc6e31d85d30601 0x1943a9424f849e 0x2a5c60c84271212) (w 0x245c49387b0864f 0x4461f68110866b 0x1ca1a0c46f1879 0x140564073800a)) (q (w 0x1e00380ac800b 0x2a018c0310015 0x114005403f807e 0x2e04e800a808b) (w 0x294204ec0a302d1 0x182415240ad83d2 0xa9604c860682d3 0x13e452804f1591)))) (q (q (q (w 0x18c21a2c2a10c61 0x69e0d3834f874e 0x22b42448a170379 0xd821adc60f0e3e) (w 0x11340008097004a 0x2f32000c3e7089e 0x148c10140258baa 0x6ac52340978bfe)) (q (w 0x17fc49c41ab8956 0x96c30f420390e2 0xd8e21989fe86c3 0x921c7c42f1195) (w 0x133c31a40258bae 0xe66560862e8723 0x1a0f0c1e11731 0x12020c04101de))) (q (q (w 0x9fa020c04101de 0x134c5a9427f8972 0xe9e23987f28737 0x200c1d5c5990cb5) (w 0x2ce0f580b2875b 0x11cc3f680030dbd 0x2b9c0cc43b189de 0xec41e5839f11b2)) (q (w 0x17944c4801b0d92 0x200c2cb85990e2e 0x13e23c804e8763 0x13fa1dbc20f0fe1) (w 0x1bc0748387088a 0x2cbc4c78a5b060e 0x29c54880871156 0x12cc53c8c07076e)))))) (q (q (q (q (q (w 0x227c318862f0522 0xcec30786090e3a 0xc1e445871680df 0x1c428b820b0a75) (w 0x1c5c2aa891d060e 0x13fc0748c0a80e3 0x1f743f6842d091a 0x1c5c1ee83e507da)) (q (w 0xc259880b180e 0xfb435287ed0856 0x17c3078ab70e3a 0x2a6c47f84fc81d3) (w 0x3a410a88068417 0x1c603883210666 0xf7421c838f0415 0xa44451860e81d3))) (q (q (w 0x170429c880b041a 0x201c038c0710e2e 0x1c5c108801301d2 0x3b45fd831c81d3) (w 0x10e41c7802f1536 0x3a4038880711ee 0x4c38b858f07ba 0x301c1d840718422)) (q (w 0x2b9c3f680031016 0x22f444f86a50dce 0x201c307871d0e4e 0x1f2c03887f3042a) (w 0x482038c2130642 0xeb2074c291059e 0x134408682e303aa 0x1ee43d18a570532)))) (q (q (q (w 0x1ca4329871d113e 0x22b463583850c36 0x170440540ed8e3e 0x1dcc38b80ed021b) (w 0x274076c0d50422 0x183c38e889f01d2 0x247410a8807041e 0x2baa074c7170aaa)) (q (w 0x75630781219142 0x1f2c03880e91115 0x83c07640718e2e 0x12cc57a8969197a) (w 0x227c48c862f0fe6 0x183c00987ed0e3a 0x374108807b03aa 0x202c40385c50a2e))) (q (q (w 0x1c5c19885550b82 0x3b42368a9281d3 0xc343ee860f037a 0xf7421d834b059a) (w 0x3b638b83310aaa 0x11b423c8a5b0fd9 0xc344b487dd037a 0x10ec076834b059a)) (q (w 0x1d644e387f307ba 0x145c06e880701d2 0xcc42aa85c11016 0x1f2c03882150e2e) (w 0x201a038c7170b86 0x17142e1807100de 0x1c5c2e0880b1116 0x23ec3ac406f842a))))) (q (q (q (q (w 0x3762cb880280e3 0x23ba074c5c50e2d 0x99412340ed8522 0x50c09f83ab1402) (w 0x1a84507885113da 0x16640f4871f0e3a 0x186c2bb84508287 0x804123824901c6)) (q (w 0x1a8435888510126 0x183438f871d0286 0xb043f6802f073a 0x374076880b0006) (w 0x1e343d181e90522 0x1dcc074806f1006 0x38e29e87170aae 0x38c076c2b71115))) (q (q (w 0x170c38b40e38e2e 0x2ec11080708287 0xeb423e88b1016e 0x170440584cd153a) (w 0x227c037878d01ba 0x1834393867d0e3a 0x155c3b985550f96 0x3543f6853d0e2e)) (q (w 0x1ad40748143005e 0x29ca038c717021a 0x202c08987a30552 0x38c45e83070006) (w 0x1e3429e860d00e2 0x12e44ad407180de 0x17dc1ed828e81c7 0x2ec1d640e9821e)))) (q (q (q (w 0x1f743f68ac9099a 0x78c310849f165e 0x3a428185fb08da 0x18c43d184b3055e) (w 0x22b444f88430c5e 0x163c38f871d114a 0x43c38b80d501ba 0x1c5c2e0880b0c1e)) (q (w 0x1bc3c68071060e 0x1e8c148811280e3 0x227c3f688430c62 0x1e34307871d01c6) (w 0x1704405830700de 0x1c603887f30e2e 0x1c403789610c61 0x1c666b87ec80df))) (q (q (w 0x1c5c08688a700dd 0x1bc023880680df 0x315460b406f8e2e 0x3a6037880081ab) (w 0x307407489390031 0x183439286f300de 0x4360378bc50ee6 0x200a089c49f1619)) (q (w 0x3a406e83ad18b6 0x43610f810c8287 0x4360868223100d 0x6f625f84b50331) (w 0x1f3a0f1c96115bd 0x1ee411387730106 0x8543c680e9021a 0x3a460e84b08417))))))) (q (q (q (q (q (q (w 0x1bc10588070302 0x894672420b8676 0x10b427f87ed1156 0x18843ee846d08fa) (w 0xf742598269169a 0x22b431784c30fe6 0x1c7444f83450e3e 0x37440185990c1e)) (q (w 0x1f2c38b810d0f72 0x5f44e942498416 0xeb45418691074a 0x254c15182491076) (w 0x200c2cc86310c5e 0x1be40378c1d01ba 0xd1439286f30e3e 0x1ee4307871d113e))) (q (q (w 0x26d20bec0e9021a 0x10241d642498546 0x22b406e88c90492 0x1c7444f83450e3e) (w 0xa3e08687b90c1e 0xc842318b850695 0xfdc4ae85250966 0x11b423e842d0fda)) (q (w 0x9a45a686210fba 0x4343dc80e9183a 0x1c94379871f115a 0xa3c3f983dd0c1e) (w 0x2f1410587cb0e2e 0x50a147c06f02fa 0x2f14147839915f2 0x1bc60e817d0ee6)))) (q (q (q (w 0x1bcc08687b901d2 0x183c38e889f0e4a 0xe44572814282fb 0x158c1cc87ed0ee6) (w 0x227c0be853d002a 0x1c9438e88ad0de6 0x307438b860f0e3e 0x82c3e580e900de)) (q (w 0x5608687b90c12 0x11f40a1c9c90c41 0x1fb408687b904d2 0x5f600a880b0006) (w 0x1c7c4568b2b18d5 0xbc3ee84790c1e 0x78418085c70226 0x4342c783dd0b92))) (q (q (w 0x5440580030fda 0x44e38b820b0f96 0x194c27a8b6114d5 0x12dc39387290dce) (w 0x179408486d10c1e 0x1ee410580dd0e2e 0x1fb4239817d021a 0x78600a880b0006)) (q (w 0x1fcc0f082250eb1 0x24e43c641138226 0x1dcc0748c1d0426 0x2fc439286f3178a) (w 0x7863ac806f0226 0xfb42658063084d 0x18c57883ac80c7 0x3a460e80dd1126))))) (q (q (q (q (w 0x1dcc0be80030fda 0x1a9439286f3178a 0x1bc0898bf10e3a 0x560f080151016) (w 0x1e343f981bd0ca9 0x4343dc821515de 0xf9c23c820b0f96 0x1bc201804d0fda)) (q (w 0x37600a88070e2e 0x1c5c1058bdb0f95 0x3743ee8015100e 0x37600a88070f9e) (w 0x3a60da85d70601 0x49a086c5d7024d 0x2ed419341138b92 0x1e340f486710db2))) (q (q (w 0x14843d1862d0246 0x10f421c82150a16 0x17044004127885e 0x201418d8803024e) (w 0x5f60868800824f 0x13dc10a88d10621 0x10f4001863b0966 0x7a410a8796836b)) (q (w 0xaec40d86ef14de 0x10e4086817d036a 0xc6c316842f0246 0x5f609385e50f46) (w 0x88c3c686030f71 0x1d6434b82150f46 0x88c3dc41b5887a 0x22b42c88b4303c3)))) (q (q (q (w 0x49c0da87a302fa 0x2eca093c31b1006 0x48c17a40c98192 0x13740e780c90c5a) (w 0x44c31d8b2d0602 0x10f418d812701d2 0xbd2064c42f0872 0x10f43168123058e)) (q (w 0xbc2e3824f085e 0x3a406482cb0592 0x9343dc41278872 0x1b6c5d8869f0c06) (w 0xc940f4890f0da6 0x1f2c400878d0eb2 0x10bc0918439087a 0x85409387a30c5a))) (q (q (w 0xc8430a81e682fb 0x1a7428486d9121e 0x7a403282011652 0xb8410a878d0eb2) (w 0x49c3d1817d044e 0x10f409180c90522 0x326001862d085e 0xaf447485a90bb9)) (q (w 0x33c11483010196 0x88c10a823f011e 0x90a065c1730192 0x74c06541278966) (w 0x32c093863a8197 0xc07d8173020a 0x32e10a82290446 0x2bbc40080830f95)))))) (q (q (q (q (q (w 0x1d6411187b91196 0x1dcc10a878d0452 0x2db2041c0c9044e 0x8a43ac87a30b4a) (w 0x89c3b982150f1a 0x88c3dc8083100a 0x1bb2064c0cb1012 0x93c400880301ba)) (q (w 0x20c40280c901d2 0x89c3b980cb1012 0x88c10a87b90f1a 0x32665a81128107) (w 0x76203ec4b500f9 0x12fc13e40cb9812 0x29ec33240e9896a 0x55435541138722))) (q (q (w 0xd940654127805a 0xb401484e882ab 0x6d65f6825082fb 0x74e2c683b506dd) (w 0x74a0f3c0530831 0x2120e9c0090a3a 0x22ca042c0b70176 0x2de24680a709b6)) (q (w 0x33404d836d182d 0x188a04dc86901a2 0x26fc25540cd9826 0x12ec1a040cd819a) (w 0x34c03083c481a3 0xefc25b84ee80c3 0x86e10d8aec8417 0x24aa0a6c3bb0299)))) (q (q (q (w 0xc5420b423f8686 0x86e10d820c8487 0x36e08b81d901b5 0x1e3208bc9451011) (w 0x1cfa127c759121e 0x544d3427d83d6 0xa3e4de8504802b 0xabe1f3846f0d99)) (q (w 0xaee30483090c21 0x74a050c0030141 0x2dc20e9c19d0716 0x9bc153406f80de) (w 0x3a607487b6854f 0x5663f981590f71 0x8120a9c1530fe5 0x1943ac42bd80ca))) (q (q (w 0x201406788088583 0x223c42882028593 0xb3630c82c88407 0x1c1a0a9c1530f71) (w 0x63c1af42cf872a 0x85c04d802285c3 0x29c1298a9106ce 0x9642df809c8137)) (q (w 0xac03f80f9014e 0x26c522402b87ee 0xfdc07c80f7190e 0x5643c6407f8056) (w 0x1cb460b80531016 0xac16280f507ee 0x335454882b70006 0xae053807f016e))))) (q (q (q (q (w 0x18fa029c0dd0c39 0x2724029407f978a 0x95204ec46d0137 0x2efc0c38c690372) (w 0x1b841b6851b148a 0x11aa05bc02b07ee 0x2dc04380f90b6e 0xa4053802b0012)) (q (w 0x194040402b87ee 0x2de58e87cc8103 0x1bcc2f481c113c1 0xb3c65f40f98e16) (w 0x1d143188b1b038e 0x23ca07cc50b01f2 0xddc32141c18a7e 0x187c30e80bf0336))) (q (q (w 0x20f448184fb129a 0x14fc07c88c301ca 0x3e447886fa81f3 0x3e629f81c10c5e) (w 0x1be429283a31205 0x18bc3a187410de2 0x14fc07c850b1336 0x1dcc182830281f3)) (q (w 0x10d420f41c18c12 0x5c60b887f2838f 0x188c31284a91151 0xb3e33283c884ab) (w 0x1f243b8854f0ff1 0x54c088819885eb 0xc2a088c7f30f72 0xc4f941538a2e)))) (q (q (q (w 0x1fb40c1878c8603 0x87610e80988307 0xa72181c31715ed 0x18214ec1070202) (w 0x63c152406180c6 0x2d0457187b4854b 0xc1603286990daa 0x292183c6990159)) (q (w 0x1aa2052c02d0052 0x80e5ea85430406 0xc2e1338b611395 0xc6e19983d306a5) (w 0x1db218ec6050831 0x1f2a190c335122e 0xc0460a433396aa 0xcd606280408603))) (q (q (w 0xd0601482cb010d 0xd741ac817710ad 0x19ac2bc857b03de 0x5cc40443438dee) (w 0x7a418287588697 0x8a406d87430f1a 0x1d440587a305ba 0x3ec10a80830112)) (q (w 0x202411481e10696 0xc163758bd481f7 0x1ec21afcc4b1015 0x1d621b7c78516ba) (w 0x1fcc240878d0222 0xe2e1118229042a 0x6721a6c34d0f71 0x132459c439186ae)))))))) (q (q (q (q (q (q (w 0x202c03680da872b 0x7a41c580830806 0x1ee420181d90f46 0xb040b6406d8f1a) (w 0x1b43f6878d120a 0x1b61c580831016 0x1b2019c0330401 0x1b611182150452)) (q (w 0x1e3206dc1dd0229 0x1f7208ac759015a 0x11dc226416d80da 0x28945ff420186b2) (w 0x2624277861d0c42 0xb0637287350e86 0xd0e36e81f10685 0xafa1c5c09918c9))) (q (q (w 0xd6c32d40f781ee 0xafe307871d168a 0x1c2c1d0897f1139 0xd6e38e86a50e4a) (w 0x9aa1cec33504a1 0x199402a40bb8176 0xe9432c40558556 0x15ec2be851106ee)) (q (w 0x18bc07282b08557 0x142c1cc8a070c62 0x962158c54718b6 0xdde0da8335866a) (w 0x84c45b80c31599 0x264121838a8743 0x236c013852a8487 0x1c943798a2d064a)))) (q (q (q (w 0xd02013c71d113e 0x314002434181e6 0x268410b80f30717 0xe9614289cc8747) (w 0x9bc0fb821f0275 0x18945f189848757 0x9d613a82b916ea 0x10a2176c5d705d9)) (q (w 0x11b431543ad812e 0xc3c2f784f50b1e 0x4245f28a0904b6 0x15340b5430f83be) (w 0xce01b803282d7 0x20ea01bcb5f0909 0x20221d8c9891486 0xeee0b983b782da))) (q (q (w 0xb2440085430ee5 0x26421b81e68593 0x4a419a89aa83cf 0xefe2bd8802866b) (w 0x9cc1e4c18704ad 0xa1c3998495177e 0x2c741b38ba084e7 0x9cc16c81cd04ae)) (q (w 0xc1fb802b0e5a 0x217455f41cd842a 0x331460b80f504e7 0x3d639582150e5a) (w 0x13fa054c0a91011 0x1c5422642d9885e 0xd5c1c382d90602 0x1ac405481d3033a))))) (q (q (q (q (w 0x202c3188741115a 0x2ae413980eb0596 0xa94169825b163a 0x3d430283e30132) (w 0x5cc4048291042a 0x3ae11181cd0fda 0x3d60c783f503a5 0x854078822304e5)) (q (w 0x24ec30340eb81d6 0x73649b87ca833b 0x5620cec0eb0339 0x10cc18c80210756) (w 0x79c20e831d085e 0x181c01f82150f1a 0x1cac051885d1016 0x12ba0e9c72d033a))) (q (q (w 0x12a408b41e790c6 0x96c40587eb03ce 0xe2424f411788da 0x217412881d3022e) (w 0xfc62a80a30b12 0x67439586070016 0x3202005c0eb0e5a 0x1407380f50746)) (q (w 0x85c1fb89a1018a 0x28e075800b0132 0x1ac4054839108a9 0x202c3178741115a) (w 0x96c1d183e30c76 0x26410b89a1011a 0x2c1fb87ed01d6 0xedc06680a30602)))) (q (q (q (w 0x3643a5400b82e6 0x2a606c87508147 0x37446286d30305 0x1fb440482150452) (w 0x1fcc0b9800b0006 0x1d0406e88c4819b 0x202c00584b90c5e 0x39e0b980cd1012)) (q (w 0x164414f89cf124d 0x1fe43db877105ea 0x1dc06a40eb8fee 0x32c41c83650a2e) (w 0x39c3f683f70056 0x202c023836301d6 0x8a4005878d019a 0x202410a82270776))) (q (q (w 0xce2015c22302e6 0xb6203bc02b0106 0x17ac17383bd01fa 0x3cc4cf40cb8a62) (w 0x88c0be88b904a6 0xd8410a802b0106 0x18bc3a088ad1012 0x5cc01580831016)) (q (w 0x1d2432980ca819b 0xa7c224846d019a 0x1d1438589430f72 0xeec11180770c5e) (w 0x202c11381731012 0x8543c6802b0106 0xeec015838f100a 0x1fb40aa86c480ef)))))) (q (q (q (q (w 0xac21780dd00ee 0xeec00581731012 0x1de29e86168057 0x8a403b842f02b1) (w 0x1de10a878d05ba 0xd744fc827d0cb9 0x1f8461a821908f6 0x99c03b81d90fb2)) (q (w 0x2c30e861f017e 0x8543c6829f0056 0x1de3a088ad00da 0x1dc01582270a5d) (w 0x8543c6829f0c62 0x37203bc00b05ba 0x1de1a580770016 0x1d64649822f0ee5))) (q (q (w 0x201446281110dde 0x200c06e87f30e2a 0x202400582150f1a 0xc3f682dd02e6) (w 0x32e03b880b0106 0x1f2c46286d315d1 0x2f6c40480dd0fe6 0x1fb400580cb019e)) (q (w 0x1dc40580830006 0x78401588010776 0xae217831e8017 0x2db43ac83070d59) (w 0x3ec40587b90ee6 0x8543c682290f46 0x89c40280830016 0x2c0c50e8a0280ef)))) (q (q (q (w 0x2c3d1878d03d2 0x12cc0df8a788197 0x32c34c87431322 0x185c10a822902c2) (w 0x10bc03b838f0056 0x2c3d180831016 0xac0b680fa8057 0xc4203bc7f30057)) (q (w 0x85403b81bd0016 0xc8467740838452 0x1d1447e88ad0e16 0x202464883630e82) (w 0x1e8c11380751892 0xc40580770016 0x20c1fb886d0056 0x2c3c03a4047808e))) (q (w 0xcfa03ac047076e 0x8a408281bd0016 0x11e03a8077008e 0x2c3d1819105a9) (w 0x1b6404806d0056 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,258938084672289295428763177134649706772803397490016277),(1,2089179),(2,981874339568910491),(3,981891931754954907),(5,2039995),(8,1697923586884821033),(10,14020579407059661627483),(12,1581110),(13,224855228514332),(15,1139542662825345181),(18,140203236532417),(19,7646782888782529904469943521706014),(21,16711950528),(24,13020446739),(25,1396149973036474387),(27,14021110831814080569376),(29,1396146124410331167),(30,106663500767381),(31,106663500800149),(32,119857237680279),(33,1004418728132534438),(34,116011497177243),(35,16711999680),(37,954852741670437013),(38,136904634491092),(39,15385147569005946118168),(40,572023680109387831),(41,208922913775708),(42,7748821341412801958693169382514718),(43,68010047306115776165101704),(46,1044962121035882659),(48,2194797043431796446727676934783161320885219284809691635735),(49,188022595510297),(51,72846340934458636645220488),(52,17114685552),(54,76171514096171625248899224),(55,1053969314787303516),(56,123709353566298),(57,89620802109591),(59,16711680096),(60,12215083159),(62,106398090135933532204376085),(63,8486258947371389780060),(64,4464440858849830969364),(66,1261041432714747912),(67,8633932013241286017178),(68,16980467937),(69,12986944728737795022877),(71,16980476129),(75,11437445250892131917846),(76,14295916706),(77,128651250049116),(78,128657692532857),(79,1117009262800322582),(80,77078356133926475384127681),(81,103369356367660036628340776),(82,15034212527),(84,103370241811375574686892087),(85,864793391426117740),(86,1396185707433091097),(87,1270046982970499095),(89,1878059873988960291),(90,139104060448955),(91,112162736824474),(93,2804193363119000879125),(96,123151544180821),(97,116558635663509),(100,140203907621051),(101,767598088475528802511335972926),(103,16980582641),(104,12986944727088863125535),(105,12986944728738532925465),(107,139103993340091),(108,1540284404982013977),(109,563012082808135725),(110,15704498285),(111,7018411948854286449054533474811925),(112,446469076701820559730231677749914520240153),(113,207266465456219),(116,123158187991104),(118,1085494516742873275),(123,8302025743848535482519),(124,38388007003780588252258407),(133,58488323967010291819139297937610440727),(134,140203236532414),(137,14353287334228782489646),(138,1396215950244569147),(140,136355549610089),(141,9408816864274932793496),(143,116556621914203),(144,25301082203),(145,14228111443),(147,68311208678732970272776350),(160,871612549930666696256699121741),(161,68727597662268),(164,9371810783939551215786),(165,1612345848115879971),(166,1044962122311393471),(167,2089050),(168,140202632241335),(169,8523341629039725543619),(173,8523323606392395554974),(176,1144019870952112191),(178,93700016026272178170429536),(180,206724293787769),(181,89464975272481545563439112),(183,139101979812028),(184,12987516717777248026689),(191,8634085138375918829601),(192,126457259958377),(194,309508586679025420711510655004),(196,1711436585461522509),(197,129207784612002),(202,1053946229137195179),(204,1032282),(208,1657386792259289133),(211,7748821341412801931671571618340908),(212,572019281996030025),(213,16980467925),(215,11879686292),(216,557139516568416716589156761752),(218,927844889882189994),(219,11806353092075317338139),(221,12175328522440708546626),(224,6198651006448090726460),(226,572023680713678942),(227,8117526769666905809044),(229,76473413595262445197820052),(230,12987408609945915719771),(232,96722921015237595484061756),(234,8523817051),(241,1720480622986649691),(250,126045163873535462872596498),(253,25301082209),(254,39881505382419347212718566325372313702),(255,106389641527147772022104089),(256,104576031423285595912945741),(257,279805582297312137192434638873),(259,1139534415078768793),(261,12987016787981905911887),(267,1058450378587398298),(269,855784545857093787),(270,139103053717715),(278,1044962120767660190),(287,36573843326437971049390105),(289,990910679573143714),(292,1720444883153985567),(293,1058448729051619482),(294,140203504967873),(295,1540331138320056390),(298,139104060350657),(309,2804193363119000879132),(310,4575134837390646280220),(314,1148557007496159419),(316,8265006138417130242111),(318,218257487749171),(319,4686017983609559277623),(320,130306960367764),(321,93700237387201062685048934),(323,113262651236539),(324,139103993241793),(325,614091105568215151004823584920),(327,557138307347395146437201494175),(334,7464206540935296246305427393355809),(339,106115422830751),(341,7342499703912661310557864736407580),(343,544988887333380116),(344,7748766872050925800996781045530665),(345,869298094726373530),(349,206724293525625),(350,1396149973036613657),(351,314474553374844444083845578780),(352,126941897095534071614505024),(356,1121522762327752809),(358,16980582512),(359,29017208394613598349279262),(360,1878057675569782834),(361,1058449279075770522),(363,14832402589),(365,139104328958109),(367,4686036011202611159105),(368,1058448727910678691),(373,32342123319908009335046172),(374,140203236507841),(375,76773873942032803559751850),(376,188022797148227),(379,1711554783766814749),(380,100616455331999),(381,8892380105951005048991),(383,1044962120566096035),(384,1835103),(385,71334925383005320374730953),(386,106691872982036585170411545),(388,136355549347945),(389,11806479223652350271520),(391,4103816287276510920041132881209895545834119193),(393,574472490285780533497394913416),(397,72846340961481884079562888),(403,103371643980144692064665682),(407,900812292571930729),(409,1540341032247156827),(410,8043636202882110611607),(411,1697989016618508348),(416,9408893442512773202079),(417,8458787375840141465122628788772892),(418,210015244263471),(419,6490965355117816971779398223872060),(422,105563317608481),(423,7748821341412801832588531391275052),(424,918837139931873428),(429,113945723119710775928307791),(431,1720514708518649950),(434,127008828465301),(439,945846643389380710743814135880),(443,65894058083342404176658583),(445,1499160),(446,186922681638989),(452,104466155413652),(453,981888633555632283),(454,127007888916629),(458,27717001307),(460,115465624213968196417110095),(461,1720563082667376671),(462,8043636202882311872663),(464,9335007368884191158436),(466,139104396075201),(467,123153691680859),(469,869297543963754644),(470,103374595022301687307493398),(472,1039986911791292881122779037728),(473,112162736734356),(479,1630431715217129514),(480,12986944728738533318729),(482,487301631484059932586579860380762268467218),(484,1058449279075852442),(490,13577312604388663500841),(492,16980345036),(495,131955422748872),(500,16980517089),(503,34155032438498081972142108),(505,218259165700130),(529,1878101106748964923),(547,74961665948361060815274180),(556,67706930267882241437532180),(591,123709890928812),(609,7707630123940124206880991633326124),(637,1630362445917511722),(663,70730646814520908402647144),(664,105564391481393),(686,72542633564371649588830312),(693,13356496611058725240874),(698,108207716346633461786214464),(704,11476992165),(725,139104395894977),(727,138554573168874),(748,8486367065098930667583),(751,1139531665695416468),(764,8855491120852919902333),(769,1396151622572630041),(798,213859441066002),(799,563016481123401820),(800,216058464321554),(801,216059135492124),(802,218257487577106),(804,220457182003228),(806,13825794206),(807,36573843403009611618852889),(808,3481897),(809,3547457),(811,139103322153148),(813,2878034374362090684444),(814,217708402933788),(816,4132561623149070090268),(818,213860246470686),(820,217708537167902),(823,16980517077),(827,188188649182078800251909742610),(828,3350807),(830,3514649),(831,594281344819634415148780257416),(836,3252517),(838,70126184012814281074090120),(844,3449143),(848,3416379),(849,139104060407995),(850,3383639),(853,68311909709049317496742046),(856,3416411),(857,1085496715363328169),(861,3481929),(862,186923151433748),(870,544986138151632916),(872,4464548966684787482649),(874,3449175),(875,4543804502870746586786549281783956),(878,229254751731762),(879,25637666913),(883,3514721),(889,3481959),(892,3416427),(895,8892393620597372362925),(901,3481969),(903,96718234826097957422948393),(904,4464621031426389106729),(917,15772328131),(920,207266331328572),(998,103366643802266),(1016,105565599555647),(1046,136355549855849),(1051,544992736093814834),(1052,15503868067),(1053,213310356422684),(1054,215509513912350),(1055,3800349060048760324114),(1056,31132717844420014532444178),(1057,210015244214327),(1058,106115624296602),(1062,33852911673072115048103966),(1064,3383607),(1065,3088695),(1066,4464575970687882510377),(1068,9372026958920352137279),(1076,14698569890),(1077,128654538793125),(1078,15772475602),(1080,11437445230550093021225),(1088,16980222155),(1089,140203907596471),(1091,927844339186753694),(1093,16175128734),(1096,16980476097),(1097,188023401308239),(1100,1013430876733325465),(1101,1711436584387829820),(1103,3383679),(1105,25301082174),(1106,3416405),(1107,3137657),(1110,3416445),(1111,3121529),(1112,563016480854868028),(1115,139100973129882),(1116,9371950397727291392174),(1118,3449209),(1123,139104396091548),(1124,210015244525647),(1126,210015244525630),(1127,1148521271623344282),(1128,16980345025),(1130,1558298803558899738),(1131,12987016787982039982112),(1136,61146779975912190292852171955702579228),(1139,210015244263479),(1141,1720444883153936439),(1142,1585320401323122720),(1143,69827109388350),(1145,25703686248),(1149,10330505466592283009044),(1155,32342123319906909152313362),(1160,30830043577578349324943378),(1161,1080994218401947820),(1162,11437445232199628939305),(1167,11474739607242592477278),(1169,1585320401255964752),(1170,186923151433796),(1171,13577312604388730609705),(1175,12986944728738600329241),(1176,886435798775290912924251258976),(1179,12987016787981905911881),(1180,13208337187768711438377),(1184,1612347497450889286),(1188,1540282755714572313),(1190,25569468520),(1193,210015244263483),(1195,4464580490782197825604),(1196,572023680109625406),(1203,927847638728401050),(1207,140201558532279),(1211,15385025960270732156983),(1213,1396151622572630054),(1214,8633941019887496151101),(1216,12988048112295902568480),(1217,139103322218668),(1218,139103053717676),(1221,128657827389637),(1222,131957302050973),(1223,1040435979809480854),(1231,14966702238),(1232,1058450378654703779),(1235,1711436585126076507),(1241,71031550094847359164178591),(1244,8744810636617775857818),(1245,1058450378654703789),(1246,1004408832393609375),(1248,16175161502),(1251,8523817057),(1253,68727597793340),(1267,89464975092337560468619289),(1270,1396149973305188390),(1271,188022797328406),(1272,15033163867),(1274,104575662488404121520398365),(1275,22971951954095916701679640),(1277,13577312604388730609711),(1278,2804229396314603143186),(1280,27505866598602031528951835),(1287,1878059874593038386),(1288,109962438058089),(1292,89464347903039054343880729),(1302,25636626511),(1303,8670929096825860751524),(1305,188022796804115),(1306,188022796754963),(1307,1261042532360593416),(1313,1585320401457225760),(1318,15772475550),(1322,89464680084053315413131300),(1323,1720444882952659003),(1327,13624737989),(1328,11437445230550361497641),(1330,1711436585461309485),(1331,1711436584387567645),(1334,29017208394613598349262876),(1335,1878059875398467634),(1336,11806425149670295044143),(1338,12765570287955625025562),(1342,4464580486933705687069),(1346,68010194893607204887429272),(1348,117579473290164895916376086),(1349,11806479192864883712025),(1352,104466155413658),(1353,72846082657525255842046111),(1355,103371643899063402742136914),(1356,16980213949),(1360,186922681475101),(1361,210015244378174),(1362,1531274456948449300),(1363,106115624296618),(1365,12618036862263828602905),(1367,10920940899535425970214),(1369,856711333598510710317392740415),(1371,66525956980758),(1373,4464548950739855573017),(1380,1531292598890307604),(1381,1711436583985127484),(1382,139100771614868),(1387,1711491017931202620),(1390,188022998654998),(1391,210015244476478),(1395,188022998655046),(1397,25636626523),(1398,10403119255),(1401,188021991923734),(1404,210015244263455),(1407,93700384780965678747672626),(1408,130305551278274),(1421,210015244132399),(1422,13691756731),(1424,954870333856481429),(1426,139100973129898),(1427,990909030104375449),(1430,131957100691615),(1435,11806208975238779363353),(1438,206716307120201),(1441,1711436585125814331),(1442,27717001295),(1443,563016481458626605),(1444,123153826127976),(1446,1711436583582310429),(1448,1540282755110658079),(1450,1540300898462031945),(1456,1441211808504717344),(1457,13208350699117684908079),(1458,25637150847),(1459,117110606168217),(1464,68727597793372),(1465,563016481123344469),(1470,8855301946572114747451),(1485,1008916276217372744),(1486,107212988154007),(1489,140200350539951),(1494,69827109281854),(1497,927845989125177494),(1498,17114316895),(1501,16979959956),(1502,4464621031426389327922),(1504,196819561537603),(1505,4021732516828828614684),(1506,126455112474729),(1508,117110606168221),(1511,140203907621057),(1513,16980517084),(1516,16980476117),(1518,1139539911093215405),(1525,9371954865034578108441),(1526,113262516986039),(1528,206723622436985),(1530,8855446054064213532768),(1532,16980517037),(1534,102815747006615),(1539,15033426015),(1541,132506654982302),(1542,1139540462862434491),(1543,123159530414173),(1547,7748506298356499398804),(1550,15705358435),(1552,1080990367828803655),(1553,8338770589565932830883),(1557,1612417324895764584),(1558,114857324674139622126485563),(1560,1878124204143911020),(1565,15385719596536963793082),(1567,1711499815500619836),(1572,138554573144173),(1573,1720480622986649694),(1578,986394983572717723),(1585,117111008805013),(1587,1117009262800502852),(1589,1711473424000327772),(1592,8486367065097252626491),(1593,1891617409095147612),(1602,105565600006207),(1608,1720498215844266111),(1616,210023768080566),(1620,122608030015637),(1625,227066198311094),(1628,1720498215441129530),(1631,13577366650333239771184),(1650,105563922063512),(1653,11437846116895210397755),(1656,105561505374267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c0b0891f0195 0x1d601583011016 0x28c06c89150ea1 0x1e8c34c86d50506) (w 0x31cc3c680770016 0x1d400187ed08e6 0x1d603b800b1012 0x11c11482270356)) (q (w 0x1a646754083842a 0x18cc0fe87430147 0xac40581610972 0x2c3d187ed00ee) (w 0x1b941a684f08057 0x11bc00587a30146 0xc1449740a380ee 0x1dd4407875b18e2))) (q (q (w 0x2c3d180a30f76 0x1dca051c07708de 0x1ee43ac82cd0406 0x28c5da82911002) (w 0x33c3c680770056 0x89c026806d0fda 0x11c0418229042a 0x24e2015c0830fba)) (q (w 0x1d460e86190592 0x11c438869b0de6 0x1e8c3c681e90056 0x1dcc0058c850016) (w 0x11c4008215044e 0x962005c2230452 0x2ff4015c2510716 0x64c00e8040808f)))) (q (q (q (w 0x2c841c44041810e 0x76163801d0426 0x542026c00b100d 0x94406280070682) (w 0x264022801d0326 0xb1c001898f010e 0x204c00a87f4803b 0x1c9445686f30a4e)) (q (w 0x30745f88bc50e3e 0xac59680c9100e 0x1fb400e81630252 0xb1c106813d0006) (w 0x14dc0b140158016 0x83400a86070256 0xe7200ac211058e 0x86a00ec0870082))) (q (q (w 0xae1638003066a 0x10640480dd1395 0x233a022c25b009a 0xefa015c0450056) (w 0x30745f8871f0df2 0x17542e38c49009a 0x5d409280ef0d56 0xcd4023812d0056)) (q (w 0xc1638015003a 0x94c12d8040802b 0x2c40382c7002a 0x2ecc0e78376802b) (w 0xa401682c70006 0x269c4044003802a 0x29843b940158fe6 0x81200ec7a30f1a))))) (q (q (q (q (w 0xca441f88410536 0xb6005882c8057 0x15ba020c00b0ad1 0x2c22140458016) (w 0x1b600587fa808f 0x319a03ac00b0461 0x2c22340778016 0x21e005809e8107)) (q (w 0xa2a04fc00b0231 0x2c18440a38016 0x31623587ec8017 0x1fb2065c5d512dd) (w 0x2fd403640cd88ce 0x15e218805680db 0x49a067c28502dd 0x155418d40298052))) (q (q (w 0x39e010835081ab 0x2862075c551047d 0xf9c10040ef8aa2 0x3d64b78bb281e7) (w 0x13207dc55d0099 0x1b449840fd8c1e 0x21e016808680db 0x1fb2000c4790001)) (q (w 0x21a43f6410587ee 0x45e1b387ec8223 0x1fb208cc36d0fd9 0x12343f6412586d6) (w 0x4a624787ec824f 0x1fb2095c4910fd9 0x135c3f6412d8926 0x54626d87ec827b)))) (q (q (q (w 0x1fb20aac49b0fd9 0x29c3f64159892e 0x58e22e87ec814f 0x1fb20b6c49d0fd9) (w 0x12543f6416f8932 0x5d61b487ec82e7 0x1fb20becc550fd9 0x118c3f6418388ca)) (q (w 0x64e23487ec8323 0x1a0cec44906e5 0x112400240078892 0x3e62c880f8800b) (w 0x17b2010c0210bbd 0x27f20dec5e906fe 0x24940798a75006a 0x144445286b10d7a))) (q (q (w 0x28d433b40358a26 0x6fe23a83ee81e7 0x73e38f83430e39 0x17fc2bf824108a5) (w 0x74e37c86b10c02 0x1c2c573832311c1 0xf0438e86a50e4a 0x4041e3808b029e)) (q (w 0x184c39386e711ae 0x11c40df408b8a96 0x1ac519844e837f 0xfb419686b90cf2) (w 0x704026406b873e 0x37440441d98f72 0x1f43af41e18b96 0x40403541e78ff2)))))) (q (q (q (q (q (w 0x23b449182f10ea2 0x1f44f78ae7126e 0x84c0f387f3096a 0x22940fc8077080e) (w 0x1c74352871f0d62 0x2c30587270dce 0x2843ee80c10fba 0x844290814f0b82)) (q (w 0x9b2035c62d0246 0x1dcc0e88475061e 0x164c22787b90eb2 0x1de00586190b2a) (w 0x2d8418780d304d9 0x1ef43ae83471486 0x23403b817f0eee 0x12d456e805f182e))) (q (q (w 0x1c7c35880990c32 0x1c7435287250e16 0x1c9c39486530dce 0x1fcc1f6800b0c26) (w 0x145c1098365100a 0x17040a780990c0e 0x172c03582550422 0x4ba02fc1e10b1e)) (q (w 0x18ac35181f3032a 0x57441c821d0bae 0x163c035805f0a32 0x43402681e10b96) (w 0x15443e8405f8196 0x132035c32f0ef2 0xcac03040778c26 0x1d645e085950b26)))) (q (q (q (w 0xb460e88031002 0x1b9c5738add096a 0x1c7439386f30d4a 0x201410980770e4a) (w 0xb4624808f0fe6 0x17e02f858f029e 0x1860c88ca90325 0x30c0fb82110b01)) (q (w 0x1de13d8b25116e 0x1f612b87cd10d5 0x642060c1550045 0x12e416040d386ae) (w 0x16542c9883a825f 0x3060b680c082ab 0x1a8a0b6c3ed1555 0x43c051417f8256))) (q (q (w 0x1c01f40a382a2 0xd4c1dc868c800f 0x4a40968022807f 0x1cd43a1834e8253) (w 0x6560be8182825b 0x7862368aa50255 0x1c7444f8c070c5d 0x49409e819083cf)) (q (w 0x146c0be825683f3 0xbc053825283fb 0x9bc2e685cf050e 0x80e08b858c8403) (w 0x2d42081c10307dd 0xe5c1ec40e581ca 0x81c593808317b2 0x182102c10502b2))))) (q (q (q (q (w 0x186313888104f6 0x4ea0e3c317038d 0x28ba022c04505fe 0x4d403a42158e56) (w 0xbf4580421983ee 0x71e02c81c68437 0x10c4103821b083d 0x2bac405420780b2)) (q (w 0x88e38e889f0437 0x1d2113c09f0c26 0x1e2a09cc1f70272 0x8a63ff87b700a2) (w 0x1f2c3f981ff1009 0x1c9c37387590f72 0x1284236804d0c26 0x7fe313866f013e))) (q (q (w 0x7fc02c8bbb1309 0x132455941ff8c4e 0x227c117c3ed15be 0x8c638f871d0d62) (w 0x60a11fc0410cfd 0x1fc2120c1931316 0x1c7444f8adf0462 0x11b4026880b0c1e)) (q (w 0x202a0acc62702b2 0xb422c4231975a 0x1dcc1ea880084ab 0x95212cc7b9100a) (w 0x124337804d071a 0x95632b8627043a 0x181c0098365047d 0x95432b866f0422)))) (q (q (q (w 0x12a410e84150822 0x16ca11fc1ff0c4e 0x26212ac3170272 0x95420e42198432) (w 0x261210cc2190c56 0x19bc0ff82190272 0x193c3f94219847e 0x189c23687590f72)) (q (w 0x13410c82110016 0x56432b866f029e 0x71c0e5862a8433 0x4fc48341cb80b2) (w 0x12d40b381b7089a 0x194432983ed11aa 0x20143b985310d62 0x1ca43dc88030f1a))) (q (q (w 0x2c309871f0e4a 0x106c18a80310fe6 0x261410e8197026e 0x2d9c09881cb08da) (w 0x1641098435044a 0x53c33786570432 0x6ac0ff804d02b2 0x10741cb8bd88063)) (q (w 0x41403081050952 0x2a64254804d044e 0x10b40d840618062 0x4fe54c84a9051a) (w 0x1820acc6030f5d 0x186018813f07d2 0x23343e28abb0ec9 0x1c7444f885102ca))))))) (q (q (q (q (q (q (w 0x96c02680610c1e 0x596018827b02c2 0x1f143b281590f31 0xbac288857882b3) (w 0x5e404980911402 0x91c57f817b02ee 0x15d2048c1e9048a 0x2441488293021a)) (q (w 0x1a8437c86f310a2 0x184c38f87250e3a 0x4fc3d1878d013e 0x13404781ab0b1e) (w 0x2a641ba827b04b6 0x594337814f0062 0x24e1a682e48123 0x1fca054c0a90f05))) (q (q (w 0x4fe39486530126 0x24a0b3cb7d0f51 0x2a2049c7290ca6 0x183c38e80930d4a) (w 0x134642814f0fe6 0x594018827b04b6 0x3fc08140918122 0x1d92049c2e305ca)) (q (w 0x1fc440540a997d6 0xb9431880a881ff 0x1c74394889f0ca6 0x202c14c8cb88153) (w 0x183c38e80a9113e 0x1f144e387b68153 0x9ec12d804d0152 0x183a030c0610062)))) (q (q (q (w 0xf420e40a98446 0x19340218b9d00e6 0x137426f896f01ea 0xe4c542811b0a06) (w 0x12a4146808f072e 0x8440e8403d9532 0x27c30987290ca6 0xf4337825b009a)) (q (w 0x10e018809100c2 0x184048803d027d 0x2a039c03104b6 0x6fc42640f58422) (w 0x12d4476898109e6 0xba40e183ed01ca 0x1a9419d837504b6 0x1ca432986e70e3a))) (q (q (w 0x184c03987f30e4e 0x24401e804301ea 0x2a64030814f0cde 0x1fcc1a6804d0062) (w 0xc40488061007a 0x81c311403d8f72 0x8c4102803c8087 0xc413d8161009a)) (q (w 0xa72030c03d0426 0x1f2c40288030646 0x1c2c0a787f315ce 0xb9438e86a50e4a) (w 0x27c30987290ca6 0x1e72039cc85038e 0x53c25a87a90116 0x3962e58c208123))))) (q (q (q (q (w 0x77432d83230f95 0x40457380e503ae 0x53c1ba87f3020e 0x9ec039871d0d4a) (w 0x1ca432982e505c6 0x19bc04f80430c26 0x12a401e81c700c2 0xc412d804d1532)) (q (w 0xa4c045878480e7 0x59c0a784b50122 0x10c13d807304f2 0xf40e380610cde) (w 0x1340188a990952 0xec0d089f680e7 0xf1c4fa88d703d2 0x1edc074878307da))) (q (q (w 0x1cc3cd87b10f7e 0x53c03d837504f6 0x1c94385871f0d62 0x1c9c373871d10a2) (w 0x19bc04f80430c26 0x12a401e81c700c2 0x84c02680311532 0x90420e4031807a)) (q (w 0x107452f81928077 0x10e4798aea807b 0x78a030c36f0f91 0x2702039c71d113e) (w 0x45c0c9808b814e 0x41c23a88ec8123 0x3a614a8a7081cb 0x1e9c3b487110f01)))) (q (q (q (w 0x239c3c641018f4a 0x652081c7b91016 0x227c081411b8222 0x586305813f8e3a) (w 0x30c4dc4165813e 0x824022404b8096 0x12c56680210422 0x7c13d862b00ee)) (q (w 0x7e01881650426 0x227c00f821b0255 0x30ac04f860b0e3a 0x13430587250de6) (w 0xed4066401f813e 0x861298bed027a 0x18c2022c0310fb9 0x202c38e889f0fe2))) (q (q (w 0x7e00f804d02d2 0x33408b85831819 0x173c2e6802f014e 0x33653685ec8187) (w 0x20143e588a31679 0x59e0a8802e82cb 0x30a0bbc24b005d 0x30e2e785cd02ce)) (q (w 0x9c493858f0d45 0x260c57580c31002 0x1c94385889f17ba 0x5a43d187cb0e3a) (w 0xa8414c82a30522 0x20140b2809f053e 0x13440587b9003e 0xe5c0888152803f)))))) (q (q (q (q (q (w 0x8c4898aeb02fa 0x4e444f807d026a 0x183c025871d159a 0x9ec0188211044a) (w 0x2c4774027931a 0x1e32025c01f004e 0xa7c59285810742 0x7c013804b0522)) (q (w 0x9e40587b90062 0x132025c21300ed 0xb3a013c0b5004e 0x2be4551837d03ae) (w 0x1c2c44f85e70bd2 0x1c7c392871d114a 0xb427587dd0c16 0x179c1ad82ce80ef))) (q (q (w 0x182c1f287250e16 0x6b401183750fba 0xa4415182a1164a 0x163c01684eb00ee) (w 0x1ee419d8805131a 0x202c013801f0062 0x202c0168042803f 0x134013801f02fe)) (q (w 0x1e8c4538952803f 0x13400f80278f72 0x249200fc0d71016 0x332021c383070a) (w 0x7c0134077837a 0x7e1f4880b009a 0x2d605381510305 0x1892061c13f0c1d)))) (q (q (q (w 0x7c3f940cd84f6 0x2f4c5fc80c0803f 0x7e25f801e8183 0x12a06bc8a71895) (w 0x295c31987a30522 0x35c018871d113e 0x202c3dc860f003e 0x11fc0a0401f809a)) (q (w 0x41c12f82e481af 0xb2c0028006820f 0x6b41408b2504ae 0x53c13d86271306) (w 0x2544884007811e 0x7a4074870f048e 0x114c11e857c812b 0x11b40f08033120e))) (q (q (w 0x96c12f825d0c4e 0x2144329897b012a 0x1ac437c80b3141e 0x1c7439488a50d42) (w 0x7a43078bbd0e3e 0x2014401878d190a 0x53c02283e70f72 0x1c3d1808f0b1e)) (q (w 0x11600f83e905b6 0x43207ac0f50c15 0xcf44fe40cb8196 0x29f40f881ef06ba) (w 0x15e42f38941002e 0xb440081cf0dba 0x1c2c37980cb183a 0x3d438f87250df2))))) (q (q (q (q (w 0x20143ee880307ce 0xb6c00387a3008a 0x163c1f4814f0062 0x5e044801f011e) (w 0x1164fd80d10cd1 0x152c1e3829d09e9 0x2c94148803313fa 0xd641ae8ba310d6)) (q (w 0x2b3403e808d08a6 0x1b34024880304f6 0x53c237820b07ce 0x241c0bc857c811b) (w 0x18f412e883d02aa 0x29bc50780950c82 0x41c4f6803303d2 0x82c0468c850f46))) (q (q (w 0x1b9c329840501a2 0x1be4059870b10a2 0x1b3445286a10d62 0x1c9438e87270e52) (w 0x183c1f3846f0e3e 0x20143ee88030f1a 0x53c01887b90fe6 0x1f2019c017003e)) (q (w 0x33446382d7018e 0x307203ecbd304f6 0x183c38f86dd0b82 0x1f743c683e703d2) (w 0xc4019807d0f46 0x12a019c01f029e 0x12e00f8031058e 0x27f4322854b0089)))) (q (q (q (w 0x74c0f7835906ba 0x116237820b03e2 0x73419d84b50069 0x1b9c20280450dba) (w 0x1c9439388a50e16 0x11bc1f380f50e3e 0x20143ee88030f46 0x53c02f87b90fe6)) (q (w 0x1fcc368837a806b 0x12cc5e9846d0f72 0xcc02580351106 0xce00b801f0062) (w 0x39417880d701e5 0x73419d84b501b2 0xf9c20287b9055e 0x229435286e708de))) (q (q (w 0x183c38f871d0e4e 0x1fcc40287dd0f1a 0xcc2dd814f0062 0x5c201ac017003e) (w 0x11bc3dc84b50426 0x1c9c373814f0fe6 0xd400b87dd01ea 0xc400f80330b76)) (q (w 0xb6c0034017809a 0xb440fa400787d2 0x184c659871c803f 0xce46880168063) (w 0xce01980a90255 0x5a01ac1c901dd 0x87c00b40458442 0x1e2c4a487568097)))))))) (q (q (q (q (q (q (q (w 0x2c0198b4880bf 0x83c00b40338096 0xce019880a811b 0x267a047c42d06a9) (w 0xa142eb82ed137a 0x224446889850366 0x1940854095802e 0x12d456e89f50f1a)) (q (w 0x1b9c036810107da 0x1c9c35886f30d4a 0x184438f87250e3a 0x9d4402800b029e) (w 0x26140cb820f012a 0x234423682dd0512 0x1b602580170066 0xc3433f89f1064d))) (q (q (w 0x229402387dd080a 0x10438f871d0d4a 0x83c23685cb0576 0x11431681230026) (w 0x2344067814f00da 0x28402580170066 0x106019801700da 0x48c15d84230e3d)) (q (w 0x128460e820f0f46 0x1040128089000e 0xcc31688d10096 0x9fc3d14007802e) (w 0xce40587f30f1a 0x1065e28c1d106d 0x11600b83a500f9 0x1c02280330181)))) (q (q (q (w 0x17040204033811a 0x48c3c687a303d2 0xe9402280330c5a 0x12c0468007002e) (w 0x16ac0034033809a 0x5e0268033002e 0x13400b83e9000d 0x4a200bc809000f)) (q (w 0xce05380a31522 0x1060c881190235 0x1a9444f839b057d 0x2fb2022c60f0e3a) (w 0x21b408889a10b9a 0x10b4549888a808f 0x15541ee808e8097 0xf7437f849e80db))) (q (q (w 0x44a03ec5550096 0x16e406e4089868a 0x23e2648948811b 0x2562cd847b0c7d) (w 0x2863f984730135 0x6cc445810f051d 0x12c03e849f0372 0x312025c42d07ba)) (q (w 0x5cc048407d824a 0x5600380148123 0x2352014c51d0051 0x2be56e88ed015e) (w 0x3122059c0070b5d 0x1c61d40c1800e 0xe0038002818f 0x2d404581f902ed))))) (q (q (q (q (w 0x5bc0b98022800f 0x1bcc44f82b08197 0x259a066c7250e3a 0x31604580c5024a) (w 0x33e23988bd025d 0x1f842a380cd0c19 0x11b406940cd8ede 0x22b437c861d0af2)) (q (w 0x3840a2852a81a3 0x134c156863281a7 0x2d40fc802e81af 0x3860c3812881b3) (w 0x269c30e84790fb5 0x3be51b895881cb 0x3aa000c1bb0001 0x166c1e1863f0702))) (q (q (w 0x187c0d189e681d7 0x3ba079c59d03b6 0x183c393867d09a6 0x18c458d803481df) (w 0x227c3928651107a 0x3ac07786430e3a 0x1c7444f8a2d001e 0x2e405e88fa806b)) (q (w 0x3c01a80850c42 0x1c7c456854d01e6 0x1c9c33e87250ca2 0x12cc068400f8c1e) (w 0x21613889ba806b 0x3e0078a8b00ed 0x202c3f98473025d 0x130c33283b080ef)))) (q (q (q (w 0x2b2c05d8ac88173 0x2f621682428177 0x2b630788530159 0x1dcc056822b0eb1) (w 0x1e340f482a910aa 0x83c400880b0f46 0x2cda013c80b004e 0x339428140d1852e)) (q (w 0x5445780fc81d7 0x1b74225856a81df 0x7437c8235046e 0x22b4428861f0f46) (w 0x2fc403f871f0e3a 0x3740a7820f043e 0x200401385bb183a 0x1c7c45680e4803b))) (q (q (w 0x1e344bb87dc81cb 0x37405540f38f46 0x9c2dd801d0157 0x224c03180d2803b) (w 0x7400b40d3864a 0x3d61d38c6a803b 0x1c7c456814f0442 0x5c013822517e2)) (q (w 0xdfc00f865c81fb 0xe454b84ef0476 0xfb456e84b511aa 0x299c4d3889b034a) (w 0x53c3d186b108e6 0x3f43f988ad041e 0x1c9c373871d0d4a 0x74016860d0e3e)))))) (q (q (q (q (q (w 0x74402401f804e 0xb44a680f48073 0x7c00e8027029e 0xcdc306401f802e) (w 0x8e42bd879081eb 0x4741f9883703d2 0x994236865d017a 0x30460e80f500a6)) (q (w 0x53c04a86f9049a 0x1c7c45687a314ca 0x83c016860d0072 0x7e013801d003e) (w 0x1d643c6816d0f95 0x18340a7871d0d4a 0x88400e820f005a 0x7e4008027003e))) (q (q (w 0x34444980e90cc9 0x1a940a787b904c2 0x1d6439486530e3a 0x1e8c532883b1002) (w 0x11f423d82130072 0x183438f88ad18d6 0x53c00e801f005a 0x7c01680fb004e)) (q (w 0x19404b401f803a 0x1d643c680f3049e 0x214435281231002 0x83c306871f0e3a) (w 0x9c0a7862d0442 0xe600e802d003e 0x1c7c456811f18d5 0x53c01680390c1a)))) (q (q (q (w 0x7600f801d004e 0x7e42886a50759 0x1b7200ec01d002d 0x184438f871d003e) (w 0x9e65c87ae803f 0x1d943ab88eb0e99 0x64056880a8073 0x1c7444f80270072)) (q (w 0x6610782210c1e 0x9e3cc81fb0f15 0x1e8c5a18c910f89 0x22b444f85b901ba) (w 0x74307871f0e3a 0x22b400a40198032 0x53c30780398e3e 0x3a62dd80d181ba))) (q (q (w 0x39430740198032 0x11e457587e881cb 0x14c236888b0146 0x22b438e889f0b72) (w 0x884025860f0e3e 0x74012801d0032 0x5344c740f38032 0x302c17c80f709fe)) (q (w 0x155405e851902ba 0x181a07bc42d07ba 0x35407b840b0a6a 0x84c009806d00ce) (w 0x19e1088555085a 0xaaa036cb45034d 0x35c15f862f02f2 0x1e8c5a182630f66))))) (q (q (q (q (w 0x1c7444f86f9115a 0x272c05f860f0e3e 0x3f461687ae81fb 0x31ac4e5811f12fa) (w 0x1c7c45685b901ba 0x7400c80670c1e 0x229c650401981e6 0x17140f240198032)) (q (w 0x72033c059035e 0x170400c40f38b72 0x4143034019803a 0x74080c51501fb) (w 0x87c0058030820f 0x14a018c019041e 0x2b43ac410b981e 0x172c06840ad8f1a))) (q (q (w 0x740188025003a 0x34608f80528063 0x762086c0191009 0x1e8c678810d01fe) (w 0x18fa07fc2110062 0x2c07d410d823e 0x8940568158821f 0x3fc018871d10a2)) (q (w 0x183c07f810f0f46 0x742e580190062 0x3fe2e5801c815b 0xc430780c70e3d) (w 0x1e4a00cc0ad0032 0x1543ee40319086 0x227c06b8031145a 0x41c10787a31016)))) (q (q (q (w 0x183438e871f115a 0x53c0798019013e 0xc410880fa8063 0x1560798019013e) (w 0x20143f881c10f71 0x1543d1880b19e2 0x484079814f0062 0x3cc00c809f0c1a)) (q (w 0x202a018c0ff1016 0x1e8c1078221022a 0x2844308871d10a2 0x2aa02ac21f0032) (w 0x15602a80ab8062 0x1c7c4568bcf0029 0x53c01880dd0c1a 0x6402a821f1422))) (q (q (w 0x941d3863e815b 0xc406e801d004b 0x2b404f8055029e 0x11200cc0ab0032) (w 0x6400b401d87ca 0xc609e81668033 0x1f72022c1fb0f6d 0x13e305871f009e)) (q (w 0x202a02ac7310c15 0x22b405d40ab83ce 0x96c56b40ad914a 0x2ee305871f115a) (w 0x256401784b300f9 0x22c1298291058a 0x168c101402f8032 0x63c169851d163a))))))) (q (q (q (q (q (q (w 0x92c05d802e80fb 0x94a063c0190116 0x6404580bb16ca 0x2ee305871d113e) (w 0x60203ec08b00f9 0x2da06bc0bb0b72 0x4440c980d9022e 0x22c03e8129016f)) (q (w 0x5f407340f38d66 0xc5401183b3026e 0x2c9c20d816f02e6 0x3ee02c8105086a) (w 0x64063807d0221 0x182c38f88ad0216 0x3745b9822881ff 0x41e5e287dd0176))) (q (q (w 0x2343078c310e3d 0x6407d8213020e 0x13a085c221044a 0x2fc2087c07b178a) (w 0x75408541138242 0x22c073410b9016 0x5bc0b980530046 0x12cc1af411588da)) (q (w 0x4540418a5f0322 0x1c74456889f0426 0x164082860b0e3e 0x8940858a110442) (w 0x284407f40838032 0x89408580831016 0x35c607806e81ff 0x20c40580ff020e)))) (q (q (q (w 0x1be112810b0442 0x20e2398b550fe9 0x2d9c06bc5810291 0x184041814304b6) (w 0x1c74352889f0032 0x1bc1098a110c16 0x202c112810b0442 0x1e2c14f8bac80c3)) (q (w 0x20e11084730f6e 0x1ffa07fc5b900a5 0x18407f84730106 0x182c38f88ad0426) (w 0x1bc112810b1422 0x42c508806f009e 0x13e11285e500f6 0x1e03e8111000d))) (q (q (w 0x2da030c0e104ad 0x14bc037c08b00fa 0xe64096407b88da 0x30743dc880104ce) (w 0x1543ee84890107 0x64236800701ba 0x227c39286f3117a 0x1e5e2860b0e3a)) (q (w 0x1f41258111005d 0x22c4029825b0116 0x1c7c4568019000e 0x62003cbc50c16) (w 0x1ba017cbc500f6 0x14c12d808b00c2 0x645e2802f1162 0xbe307871f115a))))) (q (q (q (q (w 0x18644f806d0f21 0x1ee4401826700d9 0x272c44f82210fba 0x64236806f01ba) (w 0x183c38f871d115a 0x6407d802f01fe 0x884307871f115a 0x13c11282131016)) (q (w 0x2c7406b83b280f7 0x17ea05bc059038e 0x19c05b849f0502 0x13c1ee80190aaa) (w 0x16411282210426 0x19e089880a809f 0x13e112807b009e 0x43c08f808d16e1))) (q (q (w 0x89403d804f0bca 0x1ee4028878c809f 0x13c1098a110442 0x13e00b880b044a) (w 0x64064801701d2 0x14740fe404f809e 0x2e6c0d487f280a3 0x18c431788590bb2)) (q (w 0x227c0a780fb1016 0x11341bc864880f7 0xfb40588685034a 0x23540578621096a) (w 0x641198473134e 0x1ac445687f3011b 0x1c9c37386a50e3e 0x84c307871d00f6)))) (q (q (q (w 0x1ee00c8221009e 0x1f743f982df0f71 0x53c110880b00f6 0x1a94373808c80f7) (w 0x1c9c3f988ad0d62 0xb4305871f0e3a 0x30203dc07b009e 0x41401e408d949a)) (q (w 0x64201ec0e70196 0x160452f82ef014a 0x96c2368b67083a 0x29c04680550c3a) (w 0x41402c807b007a 0x183438f88ad029e 0x89400c80fb00d6 0xf6110804f0426))) (q (q (w 0x2d9c2c085cb05dd 0x173c23988b104b6 0x2c01e80c10fe6 0x13c03d8213044a) (w 0x22b400a80190442 0x13c005860d0e3e 0x11201ec03d044a 0x1f74307822105be)) (q (w 0x53c40587f3007a 0x183c071880a808b 0x1ec06087f30b96 0xf4072804f008a) (w 0x443b9403d808a 0x8945f8878d1002 0x13c40240118426 0x1661a28184808b)))))) (q (q (q (q (q (w 0x1ae01e80710fb9 0xe6c02c82210f71 0x1a945a28aa10312 0x1c7445288ad113e) (w 0x182c1f280550e3e 0x166022806b0332 0x2d3400ec3450039 0x1f74405859d0f72)) (q (w 0x1c7444f88ad029e 0x1c4110860f0e3e 0x2c0228059007a 0x1832022c04f044a) (w 0x84c022822100e6 0x3042e5880a80b3 0x46027801100b2 0x5ac002800d00ad))) (q (q (w 0x14c43b9807901e2 0x160412b8251100a 0x26412d8b670262 0x22b432888990c3e) (w 0x18fc38f872508da 0x13c00c82250c1a 0x44022803d0442 0x114008810d0426)) (q (w 0x13c112800a800b 0x1b5a002c017000a 0x8c129805b02de 0x2440458b1d043e) (w 0x6400280f30d66 0x374402800d820a 0xf61ca88148023 0x2adc0f581ed0055)))) (q (q (q (w 0xfb426384cb003e 0x1e643b2894900ca 0xf410887b903c6 0x227c42886a5043e) (w 0x44002860d0e3a 0xa2008c0dd00d2 0x49c06c8041026a 0x7143f981050966)) (q (w 0x6440586df15d6 0x2a2a014c80101ba 0x7b41e2883f03ae 0x25c194801f03d6) (w 0x8443c6824f00ca 0x18c449821f0f72 0x194c014814f07da 0x1bcc44f88510d4a))) (q (q (w 0x182c392871d0e52 0x166c2ce87591002 0x200a008c0050022 0x2014400880b01f2) (w 0x202c047878c803f 0x8440b040298eb2 0x224c32d402b843e 0x1ee40318b4713f6)) (q (w 0x11f43ac88051002 0x18fc38586a508f6 0x16ec30787250e3a 0x53c10f8011000a) (w 0x2d8c3c640418056 0x18c44982670cb6 0x1d6440087b91006 0x22b437986a50c3e))))) (q (q (q (q (w 0x1c9438e847b08fa 0xc306863f0e3e 0x4400280190082 0x46015814f043e) (w 0x1c7c0d283830159 0x8cc30588b112ae 0x1061f384790032 0x11615a818d154d)) (q (w 0x66c40084fb1005 0x10430e404f84d6 0x182c38f88ad08f2 0x122c244804e8083) (w 0x1c7c45686f900a6 0x64119860b00aa 0x2ec405404f81ba 0x1014330861c80af))) (q (q (w 0x11e45658b4d04ce 0x22b445287b907da 0x15a02cc60b0e3e 0x17943ee805901e6) (w 0x87c00885710032 0x6945a2834e80af 0x22c440580431786 0x227c00c82330c3a)) (q (w 0x22b445282f70e3a 0x10e3ee860b0e3e 0x186c14f80931009 0x16600287591016) (w 0x2a2413e83291001 0x154133865d1076 0x21c57987b900b2 0x1224108878d00ca)))) (q (q (q (w 0x1f741f282f70086 0x1a9432980570eb2 0x1ca445288ad10a2 0x14305871f0e3a) (w 0x202a02bc21f0022 0x14c3ee84890106 0x22f445686f3113e 0x15438f87250e3a)) (q (w 0x37410f80110c16 0x443ee405780ae 0x37c179800080b3 0x6c32486c30d0a) (w 0x1ac4564861d0706 0x9a413388a5115a 0x10445889570e3e 0x11e400c82330c16))) (q (q (w 0x15c402c800187ce 0x34200dc057029e 0x53c308871f115a 0x4600880570036) (w 0x1402f84c90ffd 0xa9c15b89b28037 0x6439589c104de 0x95c2c0821480af)) (q (w 0x414048808b163a 0x96c117880a80b3 0x1ac400c83a71162 0x2fc438f871d113e) (w 0xbec01f405f8022 0xfe21683dd1382 0x1dfc3b280d30fad 0xfc032c333000a))))))))) (q (q (q (q (q (q (w 0x1bcc35d801308da 0x17c27586a50e4a 0x145f8871d007a 0x6400880590bca) (w 0x61c2de81b480d3 0x96c032803f093e 0x1aec00980691162 0x13ac35287250de6)) (q (w 0x2fc438e803d00be 0x4402c85e5000a 0x4402b80750032 0x43ee403d800a) (w 0x4406381068003 0xf2201fc80b007a 0x51c15e405784ee 0x1dfc40a876510a2))) (q (q (w 0x2fc44ac871d004e 0x211425980310522 0x9bc02280c50566 0x44404580050022) (w 0xfa013c01900fa 0x9c00c807d0222 0x1bc02b8128804f 0x400c808b004e)) (q (w 0x2e2013c571007a 0xc2c4648345006e 0x1fcc40581090492 0xde3dc80050eb2) (w 0x3f410a858100a1 0x3a01ec10504de 0x1dcc40281df01b6 0x1ca432987250e16)))) (q (q (q (w 0x182c38e889f145a 0x194c01b84eb001f 0x22b439386e70e52 0xf43dc871f117a) (w 0x182c38e889f0032 0x9c00880050eb2 0x2d944d0403d9016 0x10c23680d90222)) (q (w 0x114137871d113e 0xf430580ab0032 0x44007403d9016 0x13ac40580050eb2) (w 0x194c01e87b9006e 0x22f4456889f0dce 0x1c7c38e87270e52 0x19a007c0270c16))) (q (q (w 0x3e00780278022 0x202c40180350c5d 0x1c7444f8c1d01ba 0x3c08286110e3e) (w 0x1fa406687de806b 0xb7402780190466 0xde008800f006a 0x3c06e8c0f00fd)) (q (w 0x1c017403d8022 0xdc0088035007a 0x3c00f80271016 0x1e340a38aae800f) (w 0x8cc13587731002 0x53c03f847d08f6 0x22b430f87250ca2 0x1c0018bf10e3e))))) (q (q (q (q (w 0x3e06e80110032 0xc00782dd00e9 0x16ec00880050032 0x4ec10a4003800e) (w 0xae44d080850132 0x4400c800704de 0x1a240998a54803f 0x196c32e814b028a)) (q (w 0x25403188931516 0x1ee44028531168e 0x53c3ac87731002 0x1bcc3288003000e) (w 0x194c38e86a50e4a 0x1400f860b0e52 0x53c2b880010022 0xb740074007800e))) (q (q (w 0x1c943858259000e 0xc00380dd17e2 0x1e2dc80038022 0x1f2a007c0a71115) (w 0x1e343ac87730102 0xc00788448023 0xc00c80ed0032 0xb7430588bd00ee)) (q (w 0x460028010803f 0x2a9c0c882b50061 0x7dc20e858114be 0x9bc08280110092) (w 0xa2008c46d0032 0x14305871d0d4a 0x83c0298011004f 0x12c305871f115a)))) (q (q (q (w 0xc003821f003e 0x7c051888a8023 0x1c7c456805308da 0x4400380030c16) (w 0x1043ee401f800a 0x4616e8011003e 0x3600c800d00b1 0xea00dc6a50035)) (q (w 0x20e41b2851702fa 0x11b400fc1050c0e 0x1c06e80298c7e 0x20ea017c0190006) (w 0x202c3dc82670112 0x187c05f871d113e 0x11ec306871f115a 0x374008863f005e))) (q (q (w 0x1b4401402f800e 0x1c7c456871d113e 0x37402a82670c16 0x1f7400887b91016) (w 0xa003c007005e 0x7cc0da40118202 0x63c0ae85cd05c2 0x9c00c85150316)) (q (w 0x30a008c0030022 0xa017c211043e 0x4400c80dd0052 0xd62c08aa68053) (w 0xe543bf89271045 0x1c9438e870b0f72 0x4406e80070c1a 0x9a008c02f0052)))))) (q (q (q (q (q (w 0x460148011041e 0x67c4018cbf1009 0x303a013c48904d6 0xa014c46d01b2) (w 0x22c201bc0190402 0x85c12d81110052 0x173c05382c504a6 0xa600c8003011a)) (q (w 0xa402a825b008d 0xdc03a80190006 0xac0028011000e 0x600885710002) (w 0xa63e680310305 0xea41a4822d06e1 0x3ac28083df070e 0x832015cce50322))) (q (q (w 0xac018815f0586 0x303c05a802915da 0x64107846d000a 0xae2fc880a8053) (w 0x263c07583af17d9 0xac0108aed02c6 0x1410780290222 0x9a010c01908da)) (q (w 0x30fc05f80190466 0x1c2c00088ad00a6 0x1c305871f0e4a 0x40c00882dd0fba) (w 0x96c38e889f0042 0x40298007187e 0x44305871f115a 0x4029811f0006)))) (q (q (q (w 0x44305871f115a 0x222c15b80328003 0x37401c860c800f 0x53c00c85bb0192) (w 0x940a740118002 0x400185cb01ba 0x99c4fd865a8043 0x1ee403183ed06b6)) (q (w 0x1c943858759100a 0x2fc306871d0d4a 0x8431f847b01ea 0x442e580dd000a) (w 0x5c000814f0006 0x410f8bc48003 0x41088bc48007 0x3ba001c0030186))) (q (q (w 0x53c2dd80dd0192 0x401680190006 0x22e40c14003802e 0x84400787cd04a6) (w 0xc00c821f020a 0x37423689cb04b6 0x2a4006809b001a 0x33c00d871c801b)) (q (w 0x16e4001400f8c1e 0x22b447380608023 0x183c38e889f0e3e 0x272c13382111016) (w 0x4406e87b90fba 0x282006c21f001a 0x6e0a780c90b76 0x8a006c019001a))))) (q (q (q (q (w 0x308c5e4819d0606 0x146409a815700ba 0x11b400a80bd0012 0x22b461f861d04b6) (w 0x374059860f0e3e 0x640a7853d0b96 0x404f802f0006 0x172c0014009801a)) (q (w 0x243ee84790136 0x2a004c02f029e 0x3600480010022 0x211455380a7110d) (w 0xc4c0ba8023050e 0x104c63181530662 0x429e836500b6 0x4608280190006))) (q (q (w 0x1074073831502f9 0x6412180110756 0x3b44224011820a 0x400580190006) (w 0xa1c01a815a802b 0x29c2e180030032 0x3c2368011002a 0xb74025820f0136)) (q (w 0x1400980030032 0x44058a110016 0x272007c00d0012 0xc00c801f001a) (w 0x340504011801a 0x27407b40118022 0xc008842d01aa 0x4508800b0026)))) (q (q (w 0x1d40048005001a 0x3e0048005001e 0x26c23c80070fe5 0x374005801916e6) (w 0x1f740028003001a 0xe0048001001e 0x227c3dc82670039 0x183c04d871d017e)) (w 0x3c3ee80031396 0x6c405800d01ba 0x2400080190016 0x4d002e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u55 := (R u119 Z2806 119)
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
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4147 u50 50) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1345 u28 28) u59 59),(R Z2112 u107 107),(R u57 Z2928 57)⟩,⟨(R (R Z551 u28 28) u44 44),(R u90 Z1518 90),Z2341,Z3441⟩,⟨Z749,(R u65 Z1679 65),(R Z2484 u128 128),Z3817⟩,⟨Z1032,(R u6 Z1923 6),(R (R Z2726 u55 55) u61 61),Z4063⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4163,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u92 (R u90 Z1413 90) 92),(R u43 Z2181 43),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z616,Z1543,Z2367,Z3591⟩,⟨(R u1 Z811 1),Z1746,Z2594,Z3860⟩,⟨(R u6 Z1073 6),(R u7 Z1967 7),Z2781,Z4082⟩⟩,⟨⟨(R u65 Z405 65),Z1445,(R Z2271 u107 107),Z3319⟩,⟨(R u70 Z661 70),Z1570,(R u43 Z2389 43),Z3665⟩,⟨Z902,(R Z1824 u44 44),Z2653,Z3882⟩,⟨(R u7 Z1116 7),Z2022,(R u119 Z2837 119),Z4099⟩⟩,⟨⟨(R u43 Z478 43),Z1485,Z2320,Z3378⟩,⟨(R u7 Z703 7),Z1595,Z2422,Z3757⟩,⟨(R Z945 u67 67),(R Z1875 u5 5),Z2691,Z4029⟩,⟨Z1202,(R Z2061 u72 72),(R u119 Z2857 119),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4151 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 Z1353 92),(R (R Z2141 u44 44) u58 58),Z3052⟩,⟨(R u92 Z572 92),Z1523,Z2346,Z3491⟩,⟨Z758,(R u65 Z1685 65),Z2488,Z3828⟩,⟨Z1041,(R u70 Z1938 70),(R u119 Z2739 119),Z4068⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4167,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u92 (R u90 Z1417 90) 92),(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R Z3208 u125 125) u128 128)⟩,⟨Z625,Z1547,Z2372,Z3614⟩,⟨(R u65 Z830 65),(R u43 Z1760 43),(R Z2618 u59 59),Z3864⟩,⟨(R u70 Z1089 70),(R u71 Z1988 71),Z2788,Z4086⟩⟩,⟨⟨Z421,(R Z1454 u61 61),Z2276,Z3327⟩,⟨(R u70 Z673 70),Z1575,(R u43 Z2394 43),Z3696⟩,⟨Z909,Z1842,Z2657,Z3886⟩,⟨(R u7 Z1127 7),(R Z2033 u8 8),(R u119 Z2841 119),Z4105⟩⟩,⟨⟨(R u43 Z493 43),Z1497,(R Z2327 u125 125),Z3385⟩,⟨(R u71 Z717 71),(R (R Z1613 u28 28) u64 64),(R Z2434 u107 107),Z3763⟩,⟨(R Z976 u28 28),Z1889,(R Z2695 u114 114),Z4034⟩,⟨(R u57 Z1229 57),(R u57 Z2072 57),(R (R Z2881 u55 55) u64 64),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4155,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u92 (R u90 Z1403 90) 92),Z2156,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨Z590,Z1534,Z2358,Z3517⟩,⟨Z778,(R (R Z1716 u2 2) u50 50),(R u57 Z2505 57),Z3835⟩,⟨(R Z1051 u69 69),(R u70 Z1946 70),Z2755,Z4072⟩⟩,⟨⟨Z368,(R u92 Z1426 92),Z2262,(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64)⟩,⟨(R u6 Z641 6),Z1555,Z2381,Z3620⟩,⟨Z845,Z1775,Z2624,Z3874⟩,⟨(R u70 Z1097 70),(R u71 Z1997 71),(R Z2801 u114 114),Z4090⟩⟩,⟨⟨(R u90 Z450 90),(R (R Z1476 u89 89) u125 125),(R Z2300 u61 61),Z3335⟩,⟨(R u70 Z679 70),Z1581,(R u43 Z2399 43),Z3716⟩,⟨(R Z919 u3 3),Z1849,Z2667,Z4019⟩,⟨(R u119 (R u71 Z1155 71) 119),Z2042,(R u119 Z2846 119),Z4109⟩⟩,⟨⟨Z512,Z1509,Z2331,Z3410⟩,⟨(R u71 Z726 71),(R u1 Z1644 1),(R (R Z2458 u44 44) u64 64),Z3787⟩,⟨(R u92 Z994 92),(R Z1901 u69 69),Z2700,Z4040⟩,⟨(R u57 Z1235 57),(R u57 (R u43 Z2080 43) 57),(R u119 Z2886 119),Z4139⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4159,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u92 Z1408 92),(R Z2166 u122 122),Z3158⟩,⟨(R Z602 u5 5),Z1538,Z2362,Z3575⟩,⟨(R Z790 u72 72),(R (R Z1742 u66 66) u114 114),(R u121 Z2529 121),Z3841⟩,⟨(R u6 Z1060 6),(R u70 Z1951 70),Z2762,Z4076⟩⟩,⟨⟨(R u1 Z379 1),Z1433,Z2266,(R u119 Z3257 119)⟩,⟨(R u6 Z648 6),Z1564,Z2385,Z3651⟩,⟨(R u90 Z882 90),(R (R Z1798 u67 67) u107 107),(R u119 Z2639 119),Z3878⟩,⟨(R u70 Z1103 70),(R u119 (R u71 Z2003 71) 119),(R u119 Z2833 119),(R (R Z4095 u50 50) u114 114)⟩⟩,⟨⟨(R u90 Z463 90),(R (R Z1480 u89 89) u125 125),Z2307,Z3372⟩,⟨(R u7 Z691 7),Z1585,Z2411,Z3722⟩,⟨Z929,Z1860,Z2681,(R (R Z4025 u50 50) u114 114)⟩,⟨Z1174,Z2049,(R u119 Z2853 119),Z4114⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R u90 Z1513 90),Z2335,Z3430⟩,⟨(R u71 Z732 71),(R u65 Z1670 65),Z2468,Z3803⟩,⟨Z1019,(R u6 Z1915 6),(R (R Z2721 u55 55) u61 61),Z4044⟩,⟨Z1322,(R u121 Z2098 121),Z2897,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4148 u50 50) u114 114),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R (R Z1346 u28 28) u59 59),Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R (R Z552 u28 28) u44 44),(R u90 Z1519 90),Z2342,Z3445⟩,⟨Z751,(R u65 Z1681 65),(R Z2485 u128 128),Z3823⟩,⟨Z1035,(R u6 Z1924 6),(R u119 Z2729 119),Z4064⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4164,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u92 (R u90 Z1414 90) 92),(R u43 Z2183 43),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z618,Z1544,Z2368,Z3602⟩,⟨(R u65 Z821 65),(R u43 Z1751 43),Z2610,Z3861⟩,⟨(R u6 Z1074 6),(R u7 Z1971 7),Z2782,(R (R Z4083 u50 50) u114 114)⟩⟩,⟨⟨(R u65 Z409 65),Z1449,(R Z2272 u107 107),Z3320⟩,⟨(R u70 Z664 70),Z1571,Z2390,Z3670⟩,⟨Z903,(R Z1825 u44 44),Z2654,Z3883⟩,⟨(R u7 Z1118 7),Z2023,(R u119 Z2838 119),Z4100⟩⟩,⟨⟨(R u43 Z481 43),Z1490,(R Z2323 u125 125),Z3380⟩,⟨(R u7 Z704 7),(R (R Z1609 u28 28) u64 64),Z2424,Z3758⟩,⟨(R Z947 u67 67),Z1880,Z2692,Z4030⟩,⟨Z1204,Z2064,(R u119 Z2858 119),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4152 u50 50) u114 114),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u92 Z1356 92),Z2148,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z575,(R u90 Z1525 90),Z2348,Z3500⟩,⟨(R Z760 u8 8),Z1687,(R u57 Z2499 57),Z3829⟩,⟨Z1043,(R u70 Z1940 70),Z2745,Z4069⟩⟩,⟨⟨(R u71 Z312 71),(R u92 Z1418 92),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z627 u69 69),Z1549,Z2374,Z3615⟩,⟨(R u65 Z834 65),(R u43 Z1763 43),(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨(R u70 Z1091 70),(R u71 Z1991 71),Z2793,Z4087⟩⟩,⟨⟨Z425,Z1457,Z2281,Z3328⟩,⟨(R u70 Z674 70),Z1576,(R u43 Z2395 43),Z3707⟩,⟨Z911,Z1846,Z2664,Z4015⟩,⟨(R u119 (R u71 Z1146 71) 119),(R Z2034 u8 8),(R u119 Z2843 119),(R (R Z4106 u50 50) u114 114)⟩⟩,⟨⟨(R Z495 u3 3),(R Z1502 u26 26),(R Z2328 u125 125),Z3386⟩,⟨(R u71 Z720 71),(R u92 Z1624 92),Z2435,Z3764⟩,⟨(R Z977 u28 28),Z1892,(R Z2696 u114 114),Z4035⟩,⟨(R u57 Z1231 57),(R u57 Z2074 57),(R (R Z2883 u55 55) u64 64),Z4132⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4156,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u92 (R u90 Z1404 90) 92),Z2158,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨Z596,Z1535,Z2359,Z3522⟩,⟨Z784,Z1720,(R u57 Z2506 57),Z3837⟩,⟨(R Z1053 u69 69),(R u70 Z1947 70),Z2756,Z4073⟩⟩,⟨⟨(R u1 Z370 1),Z1428,Z2263,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z642 6),Z1561,Z2382,Z3633⟩,⟨(R (R (R Z870 u2 2) u26 26) u50 50),Z1778,(R u119 Z2627 119),Z3875⟩,⟨(R u70 Z1099 70),(R u71 Z1999 71),(R Z2802 u114 114),Z4091⟩⟩,⟨⟨Z451,(R (R Z1477 u89 89) u125 125),(R Z2301 u61 61),Z3339⟩,⟨Z682,Z1582,(R u43 Z2401 43),Z3718⟩,⟨(R Z921 u3 3),Z1850,Z2678,Z4020⟩,⟨(R u119 (R u71 Z1156 71) 119),Z2043,(R u119 Z2847 119),Z4110⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1510,Z2332,Z3415⟩,⟨(R u71 Z727 71),(R u1 Z1647 1),(R (R Z2460 u44 44) u64 64),Z3789⟩,⟨(R u92 Z995 92),(R Z1904 u69 69),Z2706,(R (R Z4041 u50 50) u114 114)⟩,⟨(R u92 (R u90 Z1306 90) 92),(R u57 Z2081 57),(R u119 Z2888 119),(R (R Z4140 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4160,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u92 Z1409 92),(R Z2167 u122 122),Z3178⟩,⟨Z610,Z1539,Z2363,Z3577⟩,⟨(R Z791 u72 72),(R (R Z1743 u66 66) u114 114),(R u121 Z2531 121),Z3854⟩,⟨(R u6 Z1065 6),Z1952,Z2767,Z4077⟩⟩,⟨⟨Z391,Z1434,Z2267,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u6 Z650 6),Z1566,Z2386,Z3656⟩,⟨(R (R Z894 u66 66) u114 114),Z1799,(R Z2644 u123 123),Z3879⟩,⟨Z1105,(R u119 (R u71 Z2004 71) 119),(R u119 Z2834 119),Z4096⟩⟩,⟨⟨(R u90 Z466 90),Z1481,Z2309,Z3373⟩,⟨(R u7 Z694 7),Z1586,Z2412,Z3724⟩,⟨Z937,Z1866,Z2682,Z4026⟩,⟨Z1176,Z2051,(R u119 Z2854 119),Z4115⟩⟩,⟨⟨Z527,(R u90 Z1514 90),Z2337,Z3432⟩,⟨Z735,(R u65 Z1673 65),Z2472,Z3805⟩,⟨Z1022,(R u6 Z1918 6),(R (R Z2722 u55 55) u61 61),Z4045⟩,⟨Z1336,(R u121 Z2100 121),(R Z2911 u128 128),Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4149 u50 50) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1347 u28 28) u59 59),(R (R Z2138 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨(R (R Z553 u28 28) u44 44),(R u90 Z1520 90),Z2343,Z3446⟩,⟨Z752,(R u65 Z1682 65),(R Z2486 u128 128),Z3826⟩,⟨Z1037,(R u6 Z1925 6),Z2736,Z4065⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4165,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u92 (R u90 Z1415 90) 92),(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z619,Z1545,Z2369,Z3610⟩,⟨(R u65 Z824 65),(R u43 Z1754 43),(R (R Z2615 u55 55) u59 59),Z3862⟩,⟨(R u6 Z1077 6),(R u7 Z1973 7),Z2783,Z4084⟩⟩,⟨⟨(R u65 Z412 65),(R Z1450 u61 61),(R Z2273 u107 107),Z3321⟩,⟨(R u70 Z667 70),Z1572,Z2392,Z3689⟩,⟨Z905,Z1837,Z2655,Z3884⟩,⟨(R u7 Z1122 7),Z2025,(R u119 Z2839 119),Z4101⟩⟩,⟨⟨(R u43 Z484 43),Z1491,(R Z2325 u125 125),Z3382⟩,⟨(R u7 Z706 7),(R (R Z1610 u28 28) u64 64),(R Z2430 u107 107),Z3760⟩,⟨(R Z949 u67 67),Z1883,Z2693,Z4031⟩,⟨(R Z1210 u72 72),(R u57 (R u43 Z2067 43) 57),Z2859,Z4120⟩⟩⟩,⟨⟨⟨⟨Z141,Z4153,Z141,Z141⟩,(R (R Z1374 u89 89) u123 123),Z2150,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨Z580,(R u90 Z1526 90),Z2356,Z3505⟩,⟨(R Z761 u8 8),Z1693,(R u57 Z2502 57),Z3830⟩,⟨Z1045,(R u70 Z1941 70),(R Z2751 u125 125),(R (R Z4070 u50 50) u114 114)⟩⟩,⟨⟨(R u71 Z313 71),(R u92 Z1420 92),Z2260,Z3211⟩,⟨(R Z628 u69 69),Z1550,Z2377,Z3616⟩,⟨(R u65 Z837 65),(R Z1769 u3 3),(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨(R u70 Z1093 70),(R u71 Z1993 71),Z2794,Z4088⟩⟩,⟨⟨Z428,Z1462,(R Z2297 u61 61),Z3331⟩,⟨(R u70 Z676 70),Z1578,Z2396,Z3708⟩,⟨Z913,Z1847,Z2665,Z4017⟩,⟨(R u71 Z1150 71),(R Z2035 u8 8),(R u119 Z2844 119),Z4107⟩⟩,⟨⟨Z501,(R Z1506 u26 26),Z2329,Z3388⟩,⟨(R u71 Z721 71),(R u92 Z1625 92),Z2437,Z3784⟩,⟨(R u92 Z985 92),Z1895,(R Z2697 u114 114),Z4036⟩,⟨(R u57 Z1232 57),(R u57 (R u43 Z2076 43) 57),(R (R Z2884 u55 55) u64 64),(R (R Z4133 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4157,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u92 (R u90 Z1405 90) 92),Z2161,(R u92 Z3098 92)⟩,⟨Z599,Z1536,Z2360,Z3572⟩,⟨(R Z786 u72 72),Z1721,(R u121 Z2525 121),Z3839⟩,⟨(R Z1054 u69 69),(R u70 Z1949 70),Z2757,Z4074⟩⟩,⟨⟨(R u1 Z373 1),Z1429,Z2264,(R (R (R Z3236 u55 55) u59 59) u64 64)⟩,⟨(R u6 Z644 6),Z1562,(R u43 Z2383 43),Z3635⟩,⟨(R u90 Z873 90),(R (R Z1794 u67 67) u107 107),(R u119 Z2632 119),Z3876⟩,⟨(R u70 Z1100 70),(R u119 (R u71 Z2000 71) 119),(R Z2804 u114 114),Z4093⟩⟩,⟨⟨(R u90 Z457 90),(R Z1478 u125 125),(R Z2302 u61 61),Z3341⟩,⟨Z686,Z1583,Z2406,Z3719⟩,⟨Z925,Z1851,Z2679,Z4021⟩,⟨Z1168,Z2045,(R u119 Z2849 119),Z4111⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z1511,Z2333,Z3417⟩,⟨(R u71 Z729 71),(R u1 Z1649 1),(R (R Z2461 u44 44) u64 64),Z3792⟩,⟨Z1004,Z1905,Z2707,Z4042⟩,⟨(R u92 (R u90 Z1307 90) 92),(R u57 Z2083 57),(R u119 Z2891 119),Z4141⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4161,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u92 Z1411 92),(R Z2168 u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z612,Z1540,Z2365,Z3578⟩,⟨Z792,(R (R Z1744 u66 66) u114 114),(R u121 Z2532 121),Z3858⟩,⟨(R u6 Z1067 6),Z1958,Z2768,Z4078⟩⟩,⟨⟨(R u65 Z396 65),Z1436,Z2268,Z3317⟩,⟨(R u6 Z651 6),Z1567,(R u43 Z2387 43),Z3661⟩,⟨Z898,Z1800,Z2647,Z3880⟩,⟨Z1110,Z2011,(R u119 Z2835 119),Z4097⟩⟩,⟨⟨(R Z469 u66 66),Z1483,Z2315,Z3375⟩,⟨(R u7 Z697 7),Z1587,Z2416,Z3735⟩,⟨Z939,Z1869,Z2683,Z4027⟩,⟨Z1178,Z2054,(R u119 Z2855 119),(R (R Z4116 u50 50) u114 114)⟩⟩,⟨⟨Z528,Z1516,Z2339,Z3437⟩,⟨Z739,(R u65 Z1675 65),(R Z2482 u128 128),Z3806⟩,⟨(R Z1025 u5 5),(R u6 Z1920 6),(R (R Z2724 u55 55) u61 61),Z4046⟩,⟨Z1339,(R u121 Z2107 121),(R u57 Z2926 57),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4150 u50 50) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1348 u59 59),(R (R Z2140 u44 44) u58 58),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨(R u92 Z570 92),Z1522,Z2345,Z3472⟩,⟨Z755,(R u65 Z1684 65),(R Z2487 u128 128),Z3827⟩,⟨Z1039,(R u70 Z1935 70),(R u119 Z2738 119),Z4066⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4166,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u92 (R u90 Z1416 90) 92),(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z622,Z1546,Z2371,Z3613⟩,⟨(R u65 Z828 65),(R u43 Z1757 43),(R (R Z2616 u55 55) u59 59),Z3863⟩,⟨(R u70 Z1086 70),(R u7 Z1976 7),Z2787,Z4085⟩⟩,⟨⟨(R Z417 u89 89),(R Z1451 u61 61),(R Z2274 u107 107),Z3323⟩,⟨(R u70 Z668 70),Z1573,(R u43 Z2393 43),Z3690⟩,⟨Z907,Z1839,Z2656,Z3885⟩,⟨(R u7 Z1124 7),Z2028,(R u119 Z2840 119),Z4102⟩⟩,⟨⟨(R u43 Z490 43),Z1496,(R Z2326 u125 125),Z3384⟩,⟨(R u71 Z714 71),(R (R Z1612 u28 28) u64 64),(R Z2433 u107 107),Z3762⟩,⟨(R Z973 u28 28),Z1886,(R Z2694 u114 114),Z4033⟩,⟨(R Z1214 u72 72),(R u57 Z2070 57),(R (R Z2880 u55 55) u64 64),Z4121⟩⟩⟩,⟨⟨⟨⟨Z161,Z4154,Z161,Z161⟩,(R u92 (R u90 Z1402 90) 92),Z2154,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z586,Z1531,Z2357,Z3512⟩,⟨Z775,Z1698,(R u57 Z2503 57),Z3833⟩,⟨Z1048,(R u70 Z1944 70),Z2753,Z4071⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u92 Z1421 92),Z2261,(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64)⟩,⟨(R u6 Z635 6),Z1552,Z2379,Z3619⟩,⟨(R Z840 u89 89),Z1773,(R u119 Z2621 119),Z3873⟩,⟨(R u70 Z1095 70),(R u119 (R u71 Z1994 71) 119),(R Z2800 u114 114),Z4089⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),Z1468,(R Z2299 u61 61),Z3333⟩,⟨(R u70 Z677 70),Z1579,Z2398,Z3710⟩,⟨Z916,Z1848,Z2666,Z4018⟩,⟨(R u119 (R u71 Z1152 71) 119),Z2039,(R u119 Z2845 119),Z4108⟩⟩,⟨⟨Z506,(R u90 Z1508 90),Z2330,Z3390⟩,⟨(R u71 Z723 71),(R Z1637 u128 128),(R (R Z2456 u44 44) u64 64),Z3786⟩,⟨(R u92 Z992 92),(R Z1900 u69 69),(R Z2699 u114 114),Z4037⟩,⟨(R u57 Z1234 57),(R u57 (R u43 Z2078 43) 57),(R Z2885 u64 64),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4158,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u92 Z1406 92),(R Z2164 u122 122),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨(R Z601 u5 5),Z1537,Z2361,Z3574⟩,⟨(R Z787 u72 72),Z1730,(R u121 Z2528 121),Z3840⟩,⟨Z1057,(R u70 Z1950 70),Z2761,Z4075⟩⟩,⟨⟨(R u1 Z376 1),Z1430,Z2265,(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨(R u6 Z647 6),Z1563,Z2384,Z3641⟩,⟨(R u90 Z876 90),(R (R Z1797 u67 67) u107 107),(R u119 Z2633 119),Z3877⟩,⟨(R u70 Z1102 70),(R u71 Z2002 71),(R Z2805 u114 114),Z4094⟩⟩,⟨⟨Z460,(R (R Z1479 u89 89) u125 125),Z2306,Z3351⟩,⟨(R u7 Z688 7),Z1584,Z2410,Z3721⟩,⟨Z928,Z1852,Z2680,Z4024⟩,⟨Z1172,Z2048,(R u119 Z2850 119),Z4112⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R u90 Z1512 90),Z2334,Z3420⟩,⟨(R u71 Z730 71),(R u1 Z1653 1),Z2462,Z3801⟩,⟨Z1013,(R u6 Z1914 6),Z2710,Z4043⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u121 Z2096 121),(R u119 Z2895 119),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4162,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u92 (R u90 Z1412 90) 92),(R Z2169 u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z613,Z1541,Z2366,Z3579⟩,⟨(R u1 Z804 1),(R (R Z1745 u66 66) u114 114),(R Z2537 u114 114),Z3859⟩,⟨(R u6 Z1071 6),(R u7 Z1965 7),(R Z2776 u50 50),Z4079⟩⟩,⟨⟨(R u65 Z399 65),Z1439,Z2269,Z3318⟩,⟨(R u6 Z653 6),Z1569,(R u43 Z2388 43),Z3663⟩,⟨Z900,(R Z1823 u44 44),Z2652,Z3881⟩,⟨(R u7 Z1113 7),Z2019,(R u119 Z2836 119),Z4098⟩⟩,⟨⟨Z474,Z1484,Z2317,Z3376⟩,⟨(R u7 Z701 7),Z1590,Z2418,Z3756⟩,⟨Z942,(R Z1874 u5 5),Z2690,Z4028⟩,⟨Z1181,(R Z2060 u72 72),(R u119 Z2856 119),Z4117⟩⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z1517,Z2340,Z3439⟩,⟨Z745,(R u65 Z1676 65),Z2483,Z3816⟩,⟨(R Z1027 u5 5),(R u6 Z1921 6),(R Z2725 u61 61),Z4047⟩,⟨(R (R Z1344 u28 28) u59 59),(R u121 Z2109 121),(R u57 Z2927 57),Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
