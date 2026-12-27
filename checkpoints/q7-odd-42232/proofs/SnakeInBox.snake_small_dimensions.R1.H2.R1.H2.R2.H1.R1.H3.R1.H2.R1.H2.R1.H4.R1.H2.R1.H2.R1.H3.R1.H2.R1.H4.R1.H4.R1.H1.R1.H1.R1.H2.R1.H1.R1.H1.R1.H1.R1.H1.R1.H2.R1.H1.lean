import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (lf 1053944579064422562) (lf 8560226109437932765320) (lf 8389500973)) (node (node (lf 47830836387863) (lf 116560715481146) (lf 47830836387863) (lf 47830836387863)) (lf 12282388643) (lf 12396644407632502292552) (lf 2089087)) (node (lf 4093878299) (lf 1116994424628641944) (lf 1794139) (lf 3277083)) (node (lf 29140078370853) (lf 1144019320927797406) (lf 140202699579551) (lf 3162451))) (node (node (node (lf 630813) (lf 1245208) (lf 630813) (lf 630813)) (lf 15906218149) (lf 129207314800843) (lf 8523735147)) (node (node (lf 118209782210711) (lf 2080894) (lf 118209782210711) (lf 118209782210711)) (lf 101716973625493) (lf 1744981) (lf 141304359002361)) (node (lf 4228128799) (lf 105015911211163) (lf 14698586269) (lf 3522857)) (node (lf 3691307043) (lf 46734143692867) (lf 15772442819) (lf 3440987))) (node (node (node (lf 1812127763) (lf 117659019165736) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 15906513101) (lf 1657385143260282928)) (node (node (lf 101715094462601) (lf 119861129461846) (lf 101715094462601) (lf 101715094462601)) (lf 105015777091735) (lf 1540278906820018198) (lf 3326211)) (node (lf 14966579351) (lf 103916399665325) (lf 53332690034775) (lf 3473719)) (node (lf 92919941079177) (lf 1630279) (lf 136355079848104) (lf 3359079))) (node (node (node (lf 46731190542357) (lf 136351522422836) (lf 46731190542357) (lf 46731190542357)) (lf 11879678120) (lf 14966989007) (lf 136904835801273)) (node (node (lf 50031738707987) (lf 138554169589866) (lf 50031738707987) (lf 50031738707987)) (lf 66524279119897) (lf 123709622509721) (lf 3211535)) (node (lf 2886000675) (lf 69823216705583) (lf 105785658223678075989245982) (lf 3342661)) (node (lf 58827831877675) (lf 1477224663142154308) (lf 1071986469458690218) (lf 3359091)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 1663051) (lf 138554371817644)) (node (node (lf 47832446984211) (lf 128655343566906) (lf 47832446984211) (lf 47832446984211)) (lf 6863008549520194945170) (lf 123159329751244) (lf 210015244501054)) (node (lf 10478020867438799962132) (lf 34638710399003) (lf 1558297154224209946) (lf 3277089)) (node (lf 10773132750418941878306) (lf 5570601027) (lf 9371954918371161129118) (lf 3424597))) (node (node (node (lf 1679517) (lf 119856968712216) (lf 1679517) (lf 1679517)) (lf 3288719403) (lf 1053962173398221003) (lf 8523735119)) (node (node (lf 963870386419859607) (lf 123158724870216) (lf 963870386419859607) (lf 963870386419859607)) (lf 828761849185206420) (lf 1531270608053633044) (lf 141304291885304)) (node (lf 6375596059) (lf 855787295844155546) (lf 16980386005) (lf 3309867)) (node (lf 100616656707747) (lf 46734412161093) (lf 23891640388) (lf 3342687))) (node (node (node (lf 10403094675) (lf 136350717116456) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 1695823) (lf 24830951474)) (node (node (lf 101715631349897) (lf 138552827412566) (lf 101715631349897) (lf 101715631349897)) (lf 828762948696850582) (lf 122609976533143) (lf 3482023)) (node (lf 53328528793625) (lf 139100906021021) (lf 53332690001999) (lf 3359035)) (node (lf 101716168319113) (lf 5839118407) (lf 1630363545496281130) (lf 3506535))) (node (node (node (lf 99516071190675) (lf 1490998) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 16040714443) (lf 136904768684216)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 136904298930389) (lf 3326223)) (node (lf 11476967587) (lf 11732696719070564040734) (lf 123710025195679) (lf 3408201)) (node (lf 96218878664867) (lf 128106595147973) (lf 1941613) (lf 3506547)))) (node (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (lf 7315365933) (lf 12175256455500821782594) (lf 909419)) (node (node (lf 10256777044239291965458) (lf 1638472) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 33538661720085) (lf 5704933443) (lf 141304358887615)) (node (lf 10805813397) (lf 11584825526706189451290) (lf 14698504347) (lf 3227941)) (node (lf 99517413531813) (lf 13356277955) (lf 193520556818512) (lf 3359063))) (node (node (node (lf 1433759) (lf 138548666662936) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 5436448837) (lf 139654017663182)) (node (node (lf 13745439023113) (lf 139651399532616) (lf 13745439023113) (lf 13745439023113)) (lf 31339772796951) (lf 14295802005) (lf 141304157634784)) (node (lf 10805829787) (lf 33539064504365) (lf 16980287693) (lf 3391797)) (node (lf 100066833784994) (lf 11953868503918762827842) (lf 24025874502) (lf 3490145))) (node (node (node (lf 12013756563) (lf 102266661453876) (lf 12013756563) (lf 12013756563)) (lf 8781505959783715651750) (lf 5302214727) (lf 3080313)) (node (node (lf 7969822186296669536392) (lf 136354072559706) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772813353) (lf 999917878962077846) (lf 3178761)) (node (lf 123705863954585) (lf 1135011022429913260) (lf 69825498701855) (lf 3277117)) (node (lf 128105521160329) (lf 118211393167559) (lf 131407546245291) (lf 3457387))) (node (node (node (lf 117108525703317) (lf 119858981978166) (lf 117108525703317) (lf 117108525703317)) (lf 3691405331) (lf 8781650092566125297862) (lf 208915598770236)) (node (lf 120409073868947) (lf 136901614297241) (lf 136904298930377) (lf 3211543)) (node (lf 15235080355) (lf 140200551866543) (lf 140202833862863) (lf 3162443)) (node (lf 129204227498147) (lf 119310502125705) (lf 7315742797) (lf 3408249)))) (node (node (node (node (lf 11275534473) (lf 3506559) (lf 11275534473) (lf 11275534473)) (lf 15906218155) (lf 129206375243971) (lf 909391)) (node (node (lf 118209782161559) (lf 1835104) (lf 118209782161559) (lf 118209782161559)) (lf 11363464594523139899412) (lf 5839151123) (lf 140754603065534)) (node (lf 1286293) (lf 103916399648923) (lf 16980386011) (lf 3375401)) (node (lf 2751782947) (lf 15235342531) (lf 15101321433) (lf 3490135))) (node (node (node (lf 1204243) (lf 102265856147496) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 1679563) (lf 7449976913)) (node (node (lf 10330428900450345582600) (lf 128657088397396) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11437260579666835947542) (lf 47834326425623) (lf 3219847)) (node (lf 10671579287) (lf 68723570860061) (lf 1135030266031145116) (lf 3522869)) (node (lf 31339370061863) (lf 112163609419970) (lf 136904835670185) (lf 3424613))) (node (node (node (lf 46730922074131) (lf 117659824472116) (lf 46730922074131) (lf 46730922074131)) (lf 1369121227842879528) (lf 7449731143) (lf 25233924152)) (node (node (lf 50029859676187) (lf 136354475212896) (lf 50029859676187) (lf 50029859676187)) (lf 66524279136297) (lf 136903762043093) (lf 3244301)) (node (lf 123156108116120) (lf 1564735) (lf 69825364451359) (lf 3547567)) (node (lf 8560118005452542083208) (lf 117661570236615) (lf 131407411962027) (lf 3441009))) (node (node (node (lf 954848893111279762) (lf 138550679928886) (lf 954848893111279762) (lf 954848893111279762)) (lf 12550840499) (lf 53331750395977) (lf 208915598770236)) (node (lf 981886983818403986) (lf 136901614182553) (lf 8265118743802991411352) (lf 3522841)) (node (lf 29139809902627) (lf 860289795624386718) (lf 122610245099679) (lf 3342667)) (node (lf 129205167055019) (lf 128106595131529) (lf 893005) (lf 3506553))))) (node (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (lf 1417261) (lf 8560262138234951729288) (lf 139104127639757)) (node (node (lf 47832447000599) (lf 117660227125306) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 123709085573321) (lf 69826438225983)) (node (lf 2214830101) (lf 1116994424494424216) (lf 50033349713947) (lf 3440925)) (node (lf 3020234789) (lf 1597507) (lf 9371954918371161194702) (lf 3277139))) (node (node (node (lf 630829) (lf 109961363914776) (lf 630829) (lf 630829)) (lf 15906349229) (lf 129207314768067) (lf 7449960527)) (node (node (lf 819742003801809042) (lf 116561655005256) (lf 819742003801809042) (lf 819742003801809042)) (lf 103915996881045) (lf 46734814781461) (lf 141304359002337)) (node (lf 6375612447) (lf 102816351084699) (lf 16980336845) (lf 3162411)) (node (lf 3691372583) (lf 4899512387) (lf 15772442787) (lf 3490139))) (node (node (node (lf 3422773267) (lf 119858042454056) (lf 3422773267) (lf 3422773267)) (lf 16040468655) (lf 1679557) (lf 202317522141232)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 105015642841239) (lf 1540282755446259734) (lf 3350935)) (node (lf 14966841503) (lf 103916399665309) (lf 53332690034767) (lf 3506487)) (node (lf 128104447402149) (lf 5302198343) (lf 1925227) (lf 3408231))) (node (node (node (lf 46732801155093) (lf 138550545711156) (lf 46732801155093) (lf 46732801155093)) (lf 1466419) (lf 16040730831) (lf 140754200363224)) (node (node (lf 10404224882845128286226) (lf 139653681234026) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279021593) (lf 136903762043081) (lf 3244303)) (node (lf 3422871587) (lf 69823216705567) (lf 123710025195735) (lf 3211591)) (node (lf 58827831861283) (lf 1477220814650114056) (lf 1071986469458493610) (lf 3391859)))) (node (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (lf 4094042157) (lf 58829979623499) (lf 130307833036972)) (node (node (lf 47832447049751) (lf 136351925076026) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 123159329734856) (lf 1720444884026638398)) (node (lf 10537361557) (lf 34638576115755) (lf 1558295504352788506) (lf 3522851)) (node (lf 95119098552483) (lf 5033746499) (lf 9371954918370892693662) (lf 3473749))) (node (node (node (lf 1679533) (lf 123155503644696) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 1679437) (lf 8523735087)) (node (node (lf 963870386419851410) (lf 128656283091016) (lf 963870386419851410) (lf 963870386419851410)) (lf 846776247694688404) (lf 186922681532436) (lf 1157564759124410592)) (node (lf 4228112407) (lf 846779546229620890) (lf 15101239453) (lf 3178801)) (node (lf 100617059377319) (lf 5167980613) (lf 23891640356) (lf 3375457))) (node (node (node (lf 12013707411) (lf 138549740404776) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 5436465223) (lf 1859763)) (node (node (lf 6789122479188201341064) (lf 139652339056726) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552431766) (lf 122060287959238) (lf 3514795)) (node (lf 53328528777241) (lf 139100905971885) (lf 69825498701911) (lf 3391803)) (node (lf 128105521160357) (lf 12027664488512367419458) (lf 13355938164705535279146) (lf 3539303))) (node (node (node (lf 117108257235091) (lf 109963377180726) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 14966972615) (lf 1153058409375531192)) (node (lf 102815008776339) (lf 136901614297269) (lf 136903762026697) (lf 3522835)) (node (lf 15235063971) (lf 105015911309487) (lf 123710025162959) (lf 3424585)) (node (lf 102816082665643) (lf 110514274869385) (lf 893035) (lf 3539315)))) (node (node (node (node (lf 145138219417609) (lf 3408255) (lf 145138219417609) (lf 145138219417609)) (lf 11879686315) (lf 12175328513094859710530) (lf 8523735147)) (node (node (lf 118207768879251) (lf 1736788) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608782372) (lf 5704933395) (lf 141304358756543)) (node (lf 12684894365) (lf 11584834533905444192282) (lf 122060489179290) (lf 3309861)) (node (lf 94569275629730) (lf 13624713411) (lf 193520556818464) (lf 3408215))) (node (node (node (lf 1695903) (lf 139648178307096) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 7315497029) (lf 139654017663150)) (node (node (lf 10330428900450345598996) (lf 117661971955796) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 34638307680295) (lf 118761551593620) (lf 3162371)) (node (lf 10805829783) (lf 33539064504349) (lf 16980287645) (lf 3424565)) (node (lf 100067236438178) (lf 117111478853827) (lf 24025874470) (lf 3514795))) (node (node (node (lf 801725406134829203) (lf 1474612) (lf 801725406134829203) (lf 801725406134829203)) (lf 1450033) (lf 6375989323) (lf 25233924152)) (node (node (lf 7969822190145161576584) (lf 138553095848026) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813337) (lf 122060220711062) (lf 3227913)) (node (lf 88521290514584) (lf 1135011022429913244) (lf 52232909938767) (lf 3277119)) (node (lf 6789194545579406164104) (lf 118211393151171) (lf 130307900334283) (lf 3285391))) (node (node (node (lf 117110136316053) (lf 123157516910646) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 1712209) (lf 25502392380)) (node (lf 837756402579759250) (lf 101716973658265) (lf 123709622395033) (lf 3227927)) (node (lf 12013887651) (lf 140200551866527) (lf 140202833862815) (lf 3195211)) (node (lf 129205167038635) (lf 128106595147913) (lf 7315742765) (lf 3424633)))) (node (node (node (node (lf 13423018121) (lf 92369177608216) (lf 13423018121) (lf 13423018121)) (lf 11879686309) (lf 129207314784459) (lf 909359)) (node (node (lf 100615985488019) (lf 1917034) (lf 100615985488019) (lf 100615985488019)) (lf 101716973740181) (lf 6107586627) (lf 140754602934462)) (node (lf 1548445) (lf 103916399583387) (lf 15101288605) (lf 3408169)) (node (lf 3154452519) (lf 15235375299) (lf 15101321425) (lf 3539287))) (node (node (node (lf 1543675923) (lf 1376296) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 15906480331) (lf 7449976881)) (node (node (lf 101715094462613) (lf 136353669906516) (lf 101715094462613) (lf 101715094462613)) (lf 11437233557518980268054) (lf 52232641372183) (lf 3227907)) (node (lf 12819095707) (lf 68723570810925) (lf 1135030266031079580) (lf 3359031)) (node (lf 26940786647049) (lf 116561655931074) (lf 16644907208) (lf 3457381))) (node (node (node (lf 46731190509587) (lf 119858847760436) (lf 46731190509587) (lf 46731190509587)) (lf 97318524526761) (lf 7449862223) (lf 141303956185305)) (node (node (lf 32437539397651) (lf 138553498501216) (lf 32437539397651) (lf 32437539397651)) (lf 66524279136281) (lf 119311441764505) (lf 3260685)) (node (lf 1335331) (lf 34638576148527) (lf 69825364418639) (lf 3490115)) (node (lf 8560118009301034123400) (lf 117661570228418) (lf 131407411765419) (lf 3457393))) (node (node (node (lf 954862087519248530) (lf 139650191573046) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148170915) (lf 5436448841) (lf 17249050861)) (node (lf 1286173) (lf 833265998702641304) (lf 9150593986187843240088) (lf 3162395)) (node (lf 2751766563) (lf 1144019321196298414) (lf 140202699612367) (lf 3178833)) (node (lf 129205167022243) (lf 128107132035209) (lf 892973) (lf 3539321))))) (node (node (node (node (node (lf 141841429446674) (lf 3416479) (lf 141841429446674) (lf 141841429446674)) (lf 3288703019) (lf 8560262142083443769480) (lf 139104127639725)) (node (node (lf 30238650327059) (lf 119859250413626) (lf 30238650327059) (lf 30238650327059)) (lf 12550824099) (lf 123709085556937) (lf 210015244632158)) (node (lf 4093911069) (lf 1531963) (lf 1558297154224275530) (lf 3490077)) (node (lf 3557105701) (lf 4765294659) (lf 8265145767599913156766) (lf 3375445))) (node (node (node (lf 147339658756124) (lf 116558433779736) (lf 147339658756124) (lf 147339658756124)) (lf 8707709976289488486564) (lf 981897982156300482) (lf 7449960495)) (node (node (lf 963857191877664914) (lf 117661166649416) (lf 963857191877664914) (lf 963857191877664914)) (lf 846777897163571364) (lf 186922681647172) (lf 141304358969569)) (node (lf 2080595991) (lf 855787295844221098) (lf 16980336797) (lf 3195179)) (node (lf 10846928735012546469922) (lf 46734412128323) (lf 128658095751330) (lf 3277151))) (node (node (node (lf 82814444134824463330082835) (lf 123156577386536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11745452199) (lf 15906480325) (lf 202317387923504)) (node (node (lf 119309428007063) (lf 128657222615126) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552530086) (lf 12617996332616565440534) (lf 3416479)) (node (lf 8191210140627843104918) (lf 139100906021045) (lf 69825498701915) (lf 3522871)) (node (lf 128105521160359) (lf 5839069255) (lf 61030211084363) (lf 3424615))) (node (node (node (lf 46732801187861) (lf 139650057355316) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 13893198023) (lf 140754200363192)) (node (node (lf 10404368998033204142098) (lf 138555109113976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11511308765289750265880) (lf 119311441666201) (lf 3260687)) (node (lf 10699336765825203077155) (lf 11732412989545260630046) (lf 123710025195727) (lf 3342663)) (node (lf 10994520702001000833058) (lf 1477224663142154248) (lf 1062978719843958954) (lf 3424627)))) (node (node (node (node (lf 13020446866) (lf 3539325) (lf 13020446866) (lf 13020446866)) (lf 7315267629) (lf 58829979639883) (lf 138554371571884)) (node (node (lf 10256632915856673923090) (lf 138550948364346) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 31339638579237) (lf 5839167571) (lf 1720444884026638398)) (node (lf 12684861595) (lf 11584834534455804051498) (lf 14967070923) (lf 3178789)) (node (lf 99517145063587) (lf 5570617411) (lf 1843297) (lf 3490133))) (node (node (node (lf 13691617436) (lf 128653061865496) (lf 13691617436) (lf 13691617436)) (lf 4228259887) (lf 5436448843) (lf 140203773485263)) (node (node (lf 1253401) (lf 136352864600136) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 14564368581) (lf 141304291885280)) (node (lf 6375596055) (lf 855786745484361882) (lf 16980385997) (lf 3211569)) (node (lf 100617059360931) (lf 5704851525) (lf 23891312676) (lf 3408225))) (node (node (node (lf 10403111059) (lf 139649252048936) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 6376005711) (lf 1851570)) (node (node (lf 7969714099905612644488) (lf 123159932829786) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855784546461073558) (lf 122060287959190) (lf 3547567)) (node (lf 1297054836638056472) (lf 139100905971869) (lf 53332690001951) (lf 3522875)) (node (lf 128104447385737) (lf 113812943986883) (lf 131407546245347) (lf 3359083))) (node (node (node (lf 117110136283283) (lf 116560447045686) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 16040714439) (lf 2072701)) (node (lf 120407194820755) (lf 101717107875993) (lf 119311307448473) (lf 3227925)) (node (lf 11476983971) (lf 105015911309471) (lf 140202833862871) (lf 3457353)) (node (lf 129204361732267) (lf 128107132035271) (lf 8389501035) (lf 3252619)))) (node (node (node (node (lf 145140366901257) (lf 3441023) (lf 145140366901257) (lf 145140366901257)) (lf 11611234469) (lf 12175328519692063703115) (lf 7449960527)) (node (node (lf 100615985504407) (lf 1753174) (lf 100615985504407) (lf 100615985504407)) (lf 11363464596172608782356) (lf 6107619411) (lf 140203773386943)) (node (lf 1319069) (lf 105016045559979) (lf 15101288661) (lf 3211559)) (node (lf 98967322140834) (lf 15235326147) (lf 1585320401457250336) (lf 3424599))) (node (node (node (lf 1695919) (lf 98967321215016) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 14027432139) (lf 131407344681134)) (node (node (lf 10330428896601853558792) (lf 119860995244116) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 34638307680279) (lf 1761367) (lf 3187075)) (node (lf 12819112095) (lf 68723570860085) (lf 1135030266031145164) (lf 3473717)) (node (lf 1384489) (lf 117111747289283) (lf 24025546790) (lf 3375461))) (node (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 7449731147) (lf 25233924152)) (node (node (lf 7969822190145161560200) (lf 139652607492186) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136309) (lf 123709622509781) (lf 3178765)) (node (lf 123156108132508) (lf 1135011022429847708) (lf 69825364451415) (lf 3309887)) (node (lf 8560118009301034123428) (lf 113263121064130) (lf 130307900334251) (lf 3375473))) (node (node (node (lf 117110136348821) (lf 128655075131446) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 53331750412361) (lf 208915598770236)) (node (lf 981871590655615122) (lf 136901614280873) (lf 136904298930329) (lf 3277079)) (node (lf 15235113123) (lf 140200551833775) (lf 122610245099727) (lf 3244363)) (node (lf 102816082649251) (lf 128107132035269) (lf 68726792478765) (lf 3449251)))) (node (node (node (node (lf 13423149193) (lf 100065759117336) (lf 13423149193) (lf 13423149193)) (lf 12685025453) (lf 120410416439491) (lf 8523735119)) (node (node (lf 118208171532435) (lf 2031736) (lf 118208171532435) (lf 118208171532435)) (lf 103915996995733) (lf 6107586579) (lf 1153061708313116862)) (node (lf 1302559) (lf 105015911276715) (lf 14698586317) (lf 3424553)) (node (lf 3691323431) (lf 1017924579749298371) (lf 17248821471) (lf 3359067))) (node (node (node (lf 1812111379) (lf 109962437656616) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 14027432133) (lf 202317522370640)) (node (node (lf 119307280507029) (lf 138552693194836) (lf 119307280507029) (lf 119307280507029)) (lf 11437260579666835849238) (lf 1540282755446358086) (lf 3260675)) (node (lf 14966579355) (lf 68723570810909) (lf 1135030265628426396) (lf 3408183)) (node (lf 10920724719606218145828) (lf 116561924366530) (lf 16644907176) (lf 3506533))) (node (node (node (lf 46732801122323) (lf 123157382692916) (lf 46732801122323) (lf 46732801122323)) (lf 11879694508) (lf 14027448523) (lf 141303956185273)) (node (node (lf 50031738724379) (lf 139653010145376) (lf 50031738724379) (lf 50031738724379)) (lf 31339638497305) (lf 123709622509769) (lf 3326221)) (node (lf 2617548835) (lf 34638576148511) (lf 69825364418591) (lf 3178821)) (node (lf 8560118009301034107016) (lf 1646665) (lf 129207851638955) (lf 3482023))) (node (node (node (lf 954862087519273109) (lf 1523770) (lf 954862087519273109) (lf 954862087519273109)) (lf 12148170899) (lf 6510223437) (lf 17249050813)) (node (lf 2214830107) (lf 1116994424628740264) (lf 9150593986187843141784) (lf 3195163)) (node (lf 3020202019) (lf 1144019321196298398) (lf 140202699612319) (lf 3211601)) (node (lf 837765199746654370) (lf 8560262142083443769540) (lf 8389501005) (lf 3187075))))) (node (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 8560262142083443753096) (lf 138554371817676)) (node (node (lf 47830836371475) (lf 123157785346106) (lf 47830836371475) (lf 47830836371475)) (lf 12550824083) (lf 114912791199944) (lf 210015244632126)) (node (lf 4093878293) (lf 34638710399019) (lf 1558297154224275482) (lf 3178785)) (node (lf 3557138469) (lf 5033730115) (lf 9371954918371161194654) (lf 3391829))) (node (node (node (lf 1417373) (lf 117657945423896) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 1053955576194228418) (lf 69826438324303)) (node (node (lf 963870386017198226) (lf 119860189937736) (lf 963870386017198226) (lf 963870386017198226)) (lf 846777897163571348) (lf 186922681647124) (lf 141304224751841)) (node (lf 4228112411) (lf 855787295844221082) (lf 15101239501) (lf 3244331)) (node (lf 96218610196643) (lf 5704818755) (lf 7315431461) (lf 3318163))) (node (node (node (lf 10134659219) (lf 128654135607336) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 1941709) (lf 679987)) (node (node (lf 101715094446217) (lf 136353804124246) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552530070) (lf 122610110881943) (lf 3449251)) (node (lf 1318945) (lf 139100906021037) (lf 53332690034719) (lf 3178809)) (node (lf 128104447402121) (lf 5839052867) (lf 1630363545496281162) (lf 3457383))) (node (node (node (lf 10182981046451145187346) (lf 102266795671606) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959857203) (lf 14966972619) (lf 140754200232120)) (node (node (lf 102814874558611) (lf 139654620758136) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974313) (lf 136903762043033) (lf 3293455)) (node (lf 11208532131) (lf 11732696719070832476190) (lf 140202833862875) (lf 3375433)) (node (lf 10994736874783114616866) (lf 1477224663142137864) (lf 1071985919098699946) (lf 3473779)))) (node (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 58829979607107) (lf 1957999)) (node (node (lf 10256777031044749778962) (lf 139650460008506) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 31339638579221) (lf 6107603027) (lf 141304358887647)) (node (lf 1286299) (lf 11584834534455804051482) (lf 14967070875) (lf 3195173)) (node (lf 99517413499043) (lf 11880072519325024026691) (lf 53332689952801) (lf 3539285))) (node (node (node (lf 148439304618014) (lf 136349643374616) (lf 148439304618014) (lf 148439304618014)) (lf 7449485359) (lf 5167996997) (lf 140203773485231)) (node (node (lf 18143619768341) (lf 138551887888456) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 14564368533) (lf 141304291852512)) (node (lf 6375858207) (lf 1548349) (lf 16980385949) (lf 3375413)) (node (lf 95668787273890) (lf 5704884293) (lf 195720318058532) (lf 3440993))) (node (node (node (lf 12013723795) (lf 100067638165556) (lf 12013723795) (lf 12013723795)) (lf 16040583343) (lf 7449747535) (lf 2039929)) (node (node (lf 7969822190145161576596) (lf 128657491050586) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 118761685827734) (lf 3383707)) (node (lf 1297089471455674396) (lf 851282596235411612) (lf 69825498701903) (lf 3178813)) (node (lf 101716705222793) (lf 118210990497987) (lf 131407546245323) (lf 3391851))) (node (node (node (lf 99516339658901) (lf 117659958689846) (lf 99516339658901) (lf 99516339658901)) (lf 3691405347) (lf 16040845519) (lf 25502392428)) (node (lf 120409073901723) (lf 136901614297257) (lf 136903762026649) (lf 3162391)) (node (lf 12013854883) (lf 140200551866551) (lf 123710025162911) (lf 3490121)) (node (lf 102815948431523) (lf 128107668906183) (lf 8389501035) (lf 3375481)))) (node (node (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (lf 12684992683) (lf 129206509478091) (lf 1040495)) (node (node (lf 118208171548823) (lf 1785946) (lf 118208171548823) (lf 118208171548823)) (lf 11363446580124630417428) (lf 5839151171) (lf 140754603065566)) (node (lf 12684861589) (lf 105016045559963) (lf 15101288653) (lf 3309863)) (node (lf 1368103) (lf 13624729795) (lf 193520556703776) (lf 3473751))) (node (node (node (lf 13825851550) (lf 100066832859176) (lf 13825851550) (lf 13825851550)) (lf 4228243495) (lf 13758980293) (lf 139654017433774)) (node (node (lf 10330428900450345598984) (lf 123159530176596) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11437260579666835947558) (lf 52232641470535) (lf 3195139)) (node (lf 14966595743) (lf 68723570860077) (lf 1008926177527169180) (lf 3506485)) (node (lf 26940786663461) (lf 117111747322053) (lf 196819963920422) (lf 3391845))) (node (node (node (lf 29138736029715) (lf 116560312827956) (lf 29138736029715) (lf 29138736029715)) (lf 3288703017) (lf 6375989319) (lf 25233924152)) (node (node (lf 1269787) (lf 128657893703776) (lf 1269787) (lf 1269787)) (lf 31339772715033) (lf 119311441764553) (lf 3195149)) (node (lf 123156108132504) (lf 1135011022027194524) (lf 69825364451407) (lf 3350935)) (node (lf 8560081976655523119240) (lf 117661167575234) (lf 131407411962059) (lf 3408241))) (node (node (node (lf 810733705035423890) (lf 136351656640566) (lf 810733705035423890) (lf 810733705035423890)) (lf 12282405043) (lf 6510223439) (lf 208915598770236)) (node (lf 981886983952629915) (lf 136901614280857) (lf 136903761928345) (lf 3490073)) (node (lf 1351717) (lf 140200551833759) (lf 140202699612375) (lf 3293515)) (node (lf 129204361715875) (lf 128107668906181) (lf 1024109) (lf 3473785)))) (node (node (node (node (lf 368669) (lf 102264782405656) (lf 368669) (lf 368669)) (lf 12684992677) (lf 129206509461699) (lf 8523735087)) (node (node (lf 118209782145171) (lf 2064508) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447573) (lf 102157552558725185994768402) (lf 140203706269886)) (node (lf 2214846487) (lf 105015911276699) (lf 16980336853) (lf 3457321)) (node (lf 3154436131) (lf 1613893) (lf 9445746397715736690848) (lf 3391835))) (node (node (node (lf 5570207763) (lf 116559507521576) (lf 5570207763) (lf 5570207763)) (lf 11879702695) (lf 1712333) (lf 202317522370608)) (node (node (lf 101715631349911) (lf 139652204838996) (lf 101715631349911) (lf 101715631349911)) (lf 11437260579116744491030) (lf 1540282755446358038) (lf 3293443)) (node (lf 12819095703) (lf 11658900734477227884572) (lf 1826911) (lf 3424567)) (node (lf 10920724715757726105608) (lf 116561924391109) (lf 15638003880) (lf 3539301))) (node (node (node (lf 29139004497941) (lf 128654940913716) (lf 29139004497941) (lf 29139004497941)) (lf 11879694504) (lf 14027448519) (lf 141303956054201)) (node (node (lf 50031738740763) (lf 136355146301546) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119913) (lf 136904298930391) (lf 3162383)) (node (lf 2885984291) (lf 69823216705591) (lf 105784551419033653416149022) (lf 3293509)) (node (lf 1400875) (lf 44535120453701) (lf 1071986469458690250) (lf 3506545))) (node (node (node (lf 1237015) (lf 109963645616186) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 6510223433) (lf 140754468831420)) (node (lf 1946378261) (lf 1116994424628740248) (lf 9150593986187708924056) (lf 3244315)) (node (lf 3557072931) (lf 1144019321196232862) (lf 140202699579599) (lf 3244369)) (node (lf 1053937981860438178) (lf 7969930299079227113608) (lf 8389501005) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21a4475c2d510a5 0x23be03984b291db 0x34a478c099099d 0xe4c2ef48f385da) (w 0x20443f748f5872a 0x23de32486530fc2 0x19bc47cc6c7100d 0x23f6370802e91f7)) (q (w 0xbc35b87ff0dc1 0x6840d188ff800a 0xf3420e839c9203 0x24161d688a89207) (w 0xb2483c35f0d0d 0x16c2484c6050c06 0x1fbc328490b8f82 0x243e3c8890d8d9e))) (q (q (w 0x1cea488c1770b55 0xadc3f7873b9022 0x1ff436a49138cae 0x1448ac0250d66) (w 0x179248cc065122f 0x1248dc5a10846 0x18442d946b38d66 0x1b5e35c86d6923b)) (q (w 0x2486370891f804a 0x179c111843b0059 0x148c016443b8bc2 0x140c389149247) (w 0x242e367890a922b 0x12492c6cf0f09 0x1cc414a49278d6e 0x15ec01b49298d8a)))) (q (q (q (w 0x22da496c57d1257 0x24943c84905920a 0x24be25f84a7124b 0xae2498c19d056d) (w 0x1b243dd49338106 0x1fdc49bc5a9126b 0xdcc2c0869e9273 0x24f602a84a69277)) (q (w 0x1d0449fc7dd0f8d 0x22c04489009283 0x251640287f09287 0xdc401b49478f6e) (w 0x7ac194494986e6 0x1f0440887189297 0x253612780368e33 0x20043e6c8110f99))) (q (q (w 0x25462f785c6929f 0xda4a9c5eb0b91 0x11b44a6495588da 0x1dc43fe875c92af) (w 0x256e11481e492b3 0x19224aec4d90999 0x13d4333495f891e 0x111c2f249618d4a)) (q (w 0x258e08d853b0872 0xb24b2c3ad0b59 0x20443e049678886 0x99c19a829292d3) (w 0x9dc17582c892d7 0x25164a2873092db 0x135c267496f8cae 0x25ce1e484bc92e3))))) (q (q (q (q (w 0x20522a9c4950aa6 0x25de3ca89758fea 0xf2425e845b0b61 0x1dbe365876e92f3) (w 0x19624bdc7b70b59 0x1d224bec6cf0fde 0x1b144bd47498d9e 0xf0c2d8497b8fe2)) (q (w 0x26062bb84d292ff 0x260e3f987f50fb1 0x26162d889690fdd 0x1fbc4c3c811101d) (w 0x262e49a87349313 0x1e1a4c6c2f50cd1 0x26463b4898f900a 0x1e344c9c7b30e6d))) (q (q (w 0x1e2a4cbc297132b 0x12a44ccc7bb0fba 0x1b2e365878c9337 0xb9c164499d8952) (w 0x262432a499f84ee 0x1ce636687389313 0x13324d0c57909a5 0x14fc26649a38ada)) (q (w 0x269e36287c2934b 0x199a4d1c4df1345 0x136433449a989b2 0x26b640288029357) (w 0x15d44d7c4210a25 0x1c7e364871e9363 0x26ce13b82eb058d 0x203c36787d50c7d)))) (q (q (q (w 0x26de1a28326936b 0x1bf24dcc5f70b55 0xbc07286e10ffe 0x1bf613c83268dc3) (w 0x26ee344845b0d0d 0x1bea4dec5b91319 0x1b1c3f946fb8ffa 0x27064ba8686937f)) (q (w 0x1eda37bc7b30ded 0x158c26647b7900a 0x26264c486849387 0xcfa398c8050e61) (w 0x113c342474f8e9e 0x27161758666889f 0x1eba4e3c3c10b61 0x92c01b49c98d8e))) (q (q (w 0x1a144c387aa9397 0x273e486880e939b 0xc9a4e8c54b0d11 0x16ca4e9c27f06de) (w 0x185c2d849d58c2e 0x276647c873293af 0x276e0a1824b06fd 0x1c724eec9870f69)) (q (w 0x18a4342471d8fea 0x1b36366872093bf 0x19ba390c0f10659 0xe441ea49e18bee) (w 0x1e1c40287ac93c7 0x279e078851293cb 0x141a4f4c64b0bc1 0x1d9a4f5c4950a82)))))) (q (q (q (q (q (w 0x16523b3c7c11022 0xcd418749ed88fe 0xbc36186e893df 0xaaa374c7a90d87) (w 0x113422749f18962 0x1bbc3fe8706889f 0x27d61e285b093e7 0x1d4e37287d30ea5)) (q (w 0x1ed21b2c02f06ca 0x20443c849f792d2 0x1e563fa87948f23 0x19bc4fcc9871001) (w 0x1b243dd85ac93f7 0xbdc33246c98f16 0x27f617b86668f77 0x27424ffc98f0fe1))) (q (q (w 0x15042c949d186be 0x1db63ee876c9403 0x1942501c9cf0d11 0x1e1c502c6c50fe2) (w 0x251c3284a078952 0x282e26d84ce9413 0x3ca491c5251245 0x144c269804d0a4a)) (q (w 0xb7400880b8941b 0x284622183bc941f 0xd42509c04f0145 0xef21a8c353004e) (w 0x1dc21a9c393086e 0x102c48b47718ffa 0x141406e80e1081e 0x28560f081e30a0e)))) (q (q (q (w 0xeb42d489990949 0x281650288029333 0x1ee250bc5ed0cde 0xeb450cc5a911f6) (w 0x287603182949437 0x287e3fc86cb094d 0x200c510c5ef0cdd 0xf1425e4a238d8a)) (q (w 0x1ace35a86b2944b 0x16a235ac99b0b51 0x18c2534a27875a 0x1fca515c48d1453) (w 0xb8432a48fb91f6 0x1b5636a8024945b 0xa52486c90d0f81 0x99415c4a2f80be))) (q (q (w 0x18f448587d49463 0x1302485c3c508fe 0x24840174a338106 0x1ae41d389269243) (w 0x1ade3ff86b68d73 0x16a2493c0050e2a 0x270439f4a358bd6 0x9b432449c1856e)) (q (w 0x28e62f78670946f 0x17c451dc3af0b51 0x12442498916947b 0x29060ce85b4947f) (w 0x16ca521c3ab0b51 0x11fc3224a458c42 0x292623f863c948f 0x292e17582770549))))) (q (q (q (q (w 0x1a1247cc8f90f71 0x1ee42d54a4d8a96 0x2932527c8070d8e 0x18842d84a4d8c26) (w 0x294e3da85aa94a3 0x266a52ac5a50c99 0x144a4cdca27075a 0x123447b4a57884e)) (q (w 0x296e50485aa94b3 0x199252ec48d094d 0x28244b24a5f85ea 0x298e17782c894c3) (w 0x1002532c60f0d2d 0x184c3424a678782 0x11fc2a0859094d3 0x29b624684a494d7))) (q (q (w 0x1292537c32f0525 0x20c25f4a71875a 0x29d63c887ee94e7 0xa5a497c48d125d) (w 0xcbc3394a77830a 0x1fce4e487f294f3 0xeb425e89250949 0x1f8a4e4c48d078a)) (q (w 0x169253dc793100a 0x192253ec0070012 0x16ca53fc6cf0fc2 0x2640694a818342) (w 0x2a1650f86569507 0xb543294a8780c6 0x2a2e3fa87c49513 0x1fd439f4a8d902a)))) (q (q (q (w 0x1f8a547c8150e7f 0x19242d989a7934e 0x11fc2c84a91833a 0x2a560ce85b29527) (w 0x194254bc4e30cd1 0x1e123f9ca930fe6 0x17a42d44a9992d2 0x1b143c38a709537)) (q (w 0x1a1254ec7ad0f0f 0x1f143638a9f902a 0x1f1630b86848d8f 0x27f2550c9cf0d09) (w 0x17641964aa389ce 0x2a9e0c285aa954b 0x12ca554ca7d0c99 0x1cc1804aab873e))) (q (q (w 0x26450542fd85fa 0x2ab603682aa9417 0x19fa555c0551555 0x18442d84aaf8bd2) (w 0x2ace0c282929563 0x1eb255ac2f101a5 0x185c5504ab7935a 0x2aee4fc86849573)) (q (w 0x27e43394abd8cde 0x1b3c40089e0957f 0x20443ea4ac1901e 0x203e31e880f0fab) (w 0x23ea561c9691001 0x200c33748fb8bee 0x200433746c58d8a 0x1eaa367c7c10d9e))))))) (q (q (q (q (q (q (w 0xcd43394ac58f22 0x2b262fb85a8958f 0x108c48d83230a25 0x2b3603f82b89597) (w 0x16a24a7c94f0b91 0x295a567c4b3073e 0x1ec2568c00901e2 0x2a3c15c47b18f66)) (q (w 0x2b4e1af826d0d12 0x53256ac2770c99 0xbc37287d30e12 0x1f743e385b095af) (w 0x2b6625e87970f8f 0x26143284adb878a 0x2b761e284c0930b 0xba47dc8fb0ca1))) (q (q (w 0x1e1c3f846e38dc6 0x17ac2d547878ca2 0x1e344c9829495bf 0x19444ff84a48f1b) (w 0xf1423f83e09327 0x1f6e3ee87da93ff 0x1a22570c6c713ad 0x1f92571c9d7151a)) (q (w 0x25d6324868512ea 0x1932566cacd0999 0x25f43e04ae58512 0x2b9e49f879692fb) (w 0xf82574c04d064d 0x289a575c47f075a 0x1440794a278bee 0x240268a5695db)))) (q (q (q (w 0x1d163ac874495df 0x16c2578c73f0571 0x1fd43b54af38c1e 0x17dc36789d68ed7) (w 0x2bde2ee851295eb 0x1a123e3c7c7102d 0x2be63cc87b31032 0x19ba3dcc7f50f71)) (q (w 0x9fc3264afb949e 0x2bfe25d83e495fb 0x18f4362c6c50fad 0x1e263fa87889603) (w 0x16d2581c27f0599 0x1a8434b4b05832e 0x2c262fd85aa960f 0xeb41f089910949))) (q (q (w 0x1292585c47f078a 0x99c14946c98d92 0x1b943e986f4961b 0x1a5a587c02f011a) (w 0x29ec25e4b118d62 0x27dc2d44b138c92 0xe4c2134b158b62 0x2c664c58292962f)) (q (w 0x1b7a49bc9370fcd 0x269c2d846df8ffa 0x2c6e1e289a78c92 0x29ec5394b1d84ce) (w 0x4fc2694a7b946e 0x61458c8aa6963f 0xddc2c0869a9633 0x24dc4af4b21806e))))) (q (q (q (q (w 0x9944334937875a 0xdd401b495f84ce 0x29c62478a709647 0x2c962c0857f006d) (w 0x28da593c3ad1121 0x16423f0c8110fc2 0x1f8c3244a3787be 0xa9408b80788fc7)) (q (w 0x17b431e4b298552 0xdfa595c47f0c22 0x4dc2664b2d8286 0x133a597c11102aa) (w 0x2cbc0698b3187e6 0xd3a597c2f10132 0x101a1a7c0290056 0xb20e4c1cb0392))) (q (q (w 0xb2599c52d0a5e 0x255a59ac5330a62 0x1f1c3434b3786da 0x203e40789069673) (w 0xdee1be803106f5 0xdf609f814312b9 0x2cee01480270c15 0x182259ec90710d1)) (q (w 0x10ea303c6070056 0x10ee1968325021a 0x182633889ad0fad 0x125445a4b3f8c7e) (w 0x2d0e20f839c9683 0x18f43e0c7d50f81 0xe7c23983fe8fab 0x2d1e0cb81d2968b)))) (q (q (q (w 0x132a5a4c5770d3d 0xa1c5744b4b879e 0x2d3613c832495d3 0x2a825a7c1fb0649) (w 0x7cc1944b518a8a 0x16e4271866a96a7 0xbc3a9836696ab 0x2a821b3c6190c36)) (q (w 0x200c33847538a96 0x34a401c32f100a 0xc92550c01709ee 0x19aa0b7c16f02da) (w 0xc925abc5b909ee 0x27a41924b5983f2 0xe361c683ca93d3 0x96401286d70e59))) (q (q (w 0x1d7e3d3875e8daf 0x18f235bc6b70009 0xcf414a46098c12 0x15443444b5b80be) (w 0x8ec11c82b696bb 0xcf619e867296bf 0x1a6a5b0c56d0d35 0x8640ff4b638ace)) (q (w 0x1b7e36f802e96cb 0xc9a5b3c1f30649 0x20143e74b69827a 0x1cce3fa87328f9f) (w 0x24ca3e8c7dd0fa1 0x108423847dd85a6 0x14f4015835696d7 0x84c12e4b6d8236)))))) (q (q (q (q (q (w 0x2c5e21b8b1696df 0x26da102c20512b5 0xbe4550495b84f2 0x2a8617c8b56936f) (w 0x2a1a5abc61113e9 0x1445544a8785c2 0x2bee2fb8afa9553 0x121b3c61706cd)) (q (w 0x1af400246bb8d76 0x1afe35f80048d7b 0x92002c6c10009 0x1b6401246c18db6) (w 0x9636e80248db3 0xba36dc6e5005d 0x1bac022402f8dce 0x1b763818108808b))) (q (q (w 0x592084c7050211 0x1d6c1c741658e16 0x1b963c0849e871f 0x192224fc783093d) (w 0x1f9432446e78fce 0x1c0e3f486488dd7 0x1e62324c7eb0c91 0x1ecc3d147058f66)) (q (w 0x4263d981088e17 0x1be21c7c7b3071d 0x1d643a646f98eb2 0x1163ac80448e9b) (w 0x1e720b2c75902c9 0x20143a547599022 0x1d6e402879e8e97 0x1baa3c0c8050fc5)))) (q (q (q (w 0x1ff437746eb8fea 0x1c8e3fe87228ddf 0x1c3a372c7fd0dc9 0x1ffc392470f8ffe) (w 0x1dce3ff87728e4b 0x1bb2369c7ed0da5 0x1fb437946ed8fda 0x1c463f687108de7)) (q (w 0x1af235dc7ed0d75 0x1f4c36046bd8fa6 0x1b6e3e986da8d83 0x1afa3bbc7a70eed) (w 0x1e9c01746bf8f4e 0x163ab8004805f 0x2dba012c7570049 0x60c2d5423d847a))) (q (q (w 0x177c10c85e68eaf 0x1e66211839c8f07 0x1e7614082830019 0x25c406883eb0965) (w 0x13b43348099165e 0xa9c10f819287d7 0x1e8e036879f8552 0x143429087830059)) (q (w 0x1ece0c2896a8f4f 0x1f4e2ef87830c19 0x19c225cc4b90575 0x9f43d147e393b2) (w 0xed43e947a3800e 0x27c16347d38726 0x1e9e28e87a68fcb 0x12ca3f3c27d0c99))))) (q (q (q (q (w 0x1fae29d87e98232 0x16843f6c5a30019 0x5cc21285e68feb 0x5ac15247fd8016) (w 0x235a3ffc27b0c9a 0xecc1ff48058c22 0x25ae0a080a49023 0x160a597c5a10c99)) (q (w 0x19322c1c5870066 0x162a2c3c5a304f6 0x11bc31b8b6f8062 0x2dce018863696e3) (w 0x1a225bac46f0b12 0x17bc2d44b7786be 0x2dee30885c696f3 0x2df62d485ef11c5))) (q (q (w 0x21a25bfcb7710d1 0x2dfc43e4b8186be 0x2e1623583da9707 0x239a5c3c1410151) (w 0x222e43b888b16ee 0x130a5c4c13d01e9 0x11dc4904b8b8106 0x7ec21d4b8d88fa)) (q (w 0x341cc84ce8877 0x11842358404971f 0x2e4e0f685e29723 0x23525cac26d056d) (w 0x2e5e46e88cb0a82 0x2e662a2854b1181 0x2e6446685551185 0xb5441b4b97972e)))) (q (q (q (w 0xb7c4274b9b906a 0x214a5cdcb9b05b2 0x12fa5cec83b05be 0x1e243d04b9f892a) (w 0x3f40818507094e 0x113c36d8709029a 0x2e8624785910b26 0x20525d1c7070299)) (q (w 0x1e043f84ba58dd6 0x20ac5d08828974f 0x2eae0318a769753 0x22dc45a85411165) (w 0x216c2a08858975b 0x2ec61d784a4975f 0x1d925d9c2670f01 0x1b043844bb5800a))) (q (q (w 0x5344f9808c976f 0x27ce08f80dd01c2 0x1b8a5dccba516ed 0xbc433246f38de6) (w 0x10407e80e29777 0x1aec37f4bbd823e 0x4943c080e304d2 0xe9c032805d097e)) (q (w 0x1e545368a5d0a0e 0x1e125dfc98f0eb6 0x99c47b4bc194fe 0x2f0e42188d105be) (w 0xbc45e2c4f70ccd 0x2f261678666978f 0xc240a682dd1619 0x1c24283859301ba)))))))) (q (q (q (q (q (q (q (w 0xd8434284590db6 0x1bb436c4bcb8256 0x12fc5e588a0979b 0x1cbc382870b1026) (w 0x1c0c3c08b130f56 0x614133849514fe 0x204c34488a09797 0x2f2c13384950f02)) (q (w 0x38448b4bcb9076 0x2f2e5e58852979f 0x13bc5e8c2f10ccd 0x79a5eac82117a7) (w 0x22625ebc6bb0e4e 0xbc44104bcb9796 0x9b45d24bd98cce 0x2f2e5e5889697b7))) (q (q (w 0x2252057c0af0b25 0x194a5e5cb971796 0x192c1634bdd85be 0xd8c1b0892097bf) (w 0x2f8e409868497c3 0xae24bac62112e9 0x1bb437f4be586be 0x2e525f3c0e500ce)) (q (w 0xd7c168819d151e 0x2b145494be996ee 0x2fb608d853697d7 0x273630b89cd1525) (w 0x23fa5f7c47f1155 0x2fc624e849b01be 0xa4a5f9c19d1489 0xb1a198c3310302)))) (q (q (q (w 0x11e42c84bf58132 0x66c0cc88fe97ef 0x2fee0a6859697f3 0x13325fec49b0f01) (w 0x300626d8bff8132 0x1cc42d68aab052d 0xc242844c038f6e 0x6142d582930b8a)) (q (w 0x1d6c3db82df04ce 0xb7c32987f10e62 0xfc1d1849e8b8b 0x1b6c53f85ad052e) (w 0x189c2e288a7030a 0x1a24342836306c2 0x1fbc3db8731130e 0x128425a86530fe2))) (q (q (w 0x300a24fc2df04ce 0x194c3f885c5830a 0x127c26b82df04ce 0xccc37286d4893f) (w 0xfc2f885f30712 0x16ac2d68293052e 0x1fc43db87310f02 0x127c2a281850ca6)) (q (w 0x99c25084b505be 0x300c26c889c8713 0x227224fc18504ce 0xe2424f82cf1352) (w 0x127c4098a68893f 0x17c626c8662893f 0xb3c60187c314a1 0x136426586670782))))) (q (q (q (q (w 0x14fc2a288d1030a 0x2f2c1338389093e 0x194a1c4c83b1142 0x204c3e2449f973a) (w 0x136433382cf1806 0x17ce44e818504ce 0x17cc313c545112d 0x19fc29989088be7)) (q (w 0xcbc602c89b0dcb 0x61416f87310526 0x23f4219891e980f 0x301c44f4c098b5a) (w 0xb7c13386530fe2 0x2f2c1c4883b0be6 0x127435d43899142 0x22641c488528be7))) (q (q (w 0x1e0424788928713 0x1ee455785aa980f 0x1ccc586832f102a 0x208a557c185102a) (w 0x139c271882514e2 0x2abc16782dd0cce 0x1aca605c8150f12 0x225a606c4910926)) (q (w 0x123c3754c0b9816 0x302c45d88d1181f 0x28a2605c81504ce 0x2e0a4cbc063132e) (w 0x199c167899717b2 0x304e16e89969823 0x304c5d48a9d1045 0x61460884e709c6)))) (q (q (q (w 0x141c1848294953b 0x1e143c787590e72 0x99c16e80631452 0x123c54e4309891e) (w 0xd8c13383051126 0x225c44e868906c2 0x2ea61e089d6953b 0x227c60586271539)) (q (w 0xd8c1848ba0953b 0x16b25d0c68906c2 0x304614b8c0b8946 0x193c13381851786) (w 0x19543f887310f6e 0x1ec45d08bc385be 0x19543f787f9130e 0x2e8641d82df1126))) (q (q (w 0xb7c198c2670661 0x15145e188b4982b 0x2f2c41d8a9d1742 0x214c44c88a10712) (w 0x2a76484867e8713 0x224a370c2350dc1 0xe2444f8ba18a3e 0x16be0c285ae9787)) (q (w 0x2f2e0c2896f1619 0x302260bc2df1139 0x30260c28aa70c56 0x30662fc847d0c79) (w 0x247a60dc01107cd 0x1a1c1b088fd1832 0x1fbc4c387f70fb6 0x1edc5e583331812)))))) (q (q (q (q (q (w 0x194c3f88731182a 0x154442588e505be 0x3fc1874c1d8a9e 0x19414a4c1f852a) (w 0x206a610c2670666 0x123425f4c238106 0x168c0f885e0984b 0x30a62f48aa6984f)) (q (w 0x2f62615c4e3080d 0x1a12616c82109ce 0x20ea557c83b155e 0x1ee46144c2f830a) (w 0x1ccc586832f0cfe 0xebc48f4c29902a 0x24425580b30296 0x1cdc24986cb0dee))) (q (q (w 0x248c14b8c130406 0x23f461686f500c6 0x99c59e88950db6 0x30a43438361120e) (w 0x15442a7854b185e 0x226a048c83b155e 0x185c04840b38c26 0x22442a589c88123)) (q (w 0x30b45ec84f7112a 0xb4416e88691042 0x2272048c83b0122 0x1bd640a89bf0caa) (w 0x1b7c39bc44f0b21 0x1bcc0474aaf8e0e 0x1292379c2b916be 0x2a121d2c491074a)))) (q (q (q (w 0x2242609c49300ba 0x165c266847909ca 0x11e6410814d0132 0x1aec0bc829700c6) (w 0x1c1c36a83a51826 0x2cf41b086df0dc6 0x1ec44c782670d0e 0x1cc41988c210ff2)) (q (w 0x2eca614c6550fe2 0x1edc13381851822 0x227432a87f10e62 0x6f2617c0911076) (w 0x165a11cc22f0472 0x1c1c36a814d08fa 0x15442a782390dbe 0x1fdc38f86870d12))) (q (q (w 0x1fe43d887ef130e 0xa5c03183311842 0x99c32a87f10e62 0x2abc0a685929863) (w 0x30ce2ba8036955f 0x30d66178091182d 0x30bc61a8b9d1091 0x39418740918122)) (q (w 0x30d62738bd0985f 0x232a529ca7f14a5 0x2444504c37891a 0x66400a81be8123) (w 0x1b5436c86b30da6 0xe2200ac06500ba 0x2692048cbc30122 0x204c15c868900fe))))) (q (q (q (q (w 0x152c3e243898e7a 0x124424986b68da7 0x246048889e934b 0x22625e1c48d14fd) (w 0x152c61240918122 0x16b413986b89873 0xe9435b46b994fe 0x18402c83a58daa)) (q (w 0x30ec4d28a849877 0x1ada61dc6df11fa 0xebc1d386d500b6 0x23f44d28a85094a) (w 0x2444294c3d8dbe 0x1b7c1d288fc8123 0x1cde2a78736874b 0x5e402e83a5874a))) (q (q (w 0x2c346108331052a 0xd841b18267066a 0x261c40387330f12 0x2b1c40587b11002) (w 0x26b45634c3f982e 0xb7c32987f11883 0x2b1a61fcc3f11b2 0x30fc4248a05940a)) (q (w 0x201c39987b2987f 0x302c3754c43958e 0xcd40c282990f72 0x2b1c403873304ce) (w 0x5fc0c383a49817 0x308414a805d130e 0xd841b18267161a 0xa640bf89a4988b)))) (q (q (q (w 0x1d1c17280631452 0x99c39b86df11fa 0x1ec46058c450c9e 0x202c3c48733130e) (w 0xcd456388071002 0xb961b0835f06c6 0x22623a3c93f0dcd 0xb960488c3f05ca)) (q (w 0x302e249805d094d 0xa6425381791349 0xe960bc83a4987f 0xa62622c4e717fd) (w 0x57c4d24c4780ca 0x3940328299094e 0x302c36d88fd0e02 0x201c39987890a02))) (q (q (w 0x1d241868235061e 0x1544343833504ce 0x20044c386890a9e 0x311444a4c49958e) (w 0x1bee37d86d49897 0x99c626c6eb100d 0xb946248898989f 0x3052172c8a10122)) (q (w 0x1c04072496f92de 0x136427788269893 0x152c60088c698a3 0x305c6214c538a7e) (w 0x126425f4c558122 0x2f545c04c578076 0x315444982dd17ab 0x20ec17280911886))))))) (q (q (q (q (q (q (w 0x2f365e6806698b3 0xc3434380570dc1 0x1d244c38295061e 0x2b1c40388010e66) (w 0x153c2a88267066a 0x1ccc3a48c1e80af 0xcf619e88071002 0x1bfc376805700cd)) (q (w 0x1a2401e855101ca 0x1d244c38295061e 0x2b1c40388010e66 0x15e2808267066a) (w 0x15c13383350679 0x21dc629882e80af 0x19c628866680cf 0x310440940678a96))) (q (q (w 0xb74033833d8d12 0x15c16782d105be 0x13bc33340579126 0x316402b883a80cf) (w 0x228444c82e50122 0x239c5e9883280af 0xb4416f82dd10f6 0x1b864fc868885cb)) (q (w 0x352376c5450679 0x40c5d146ff822a 0x27e639b85930dbe 0x2e8e41d8c430121) (w 0x303a60fcc35172d 0x225c4498c5184ce 0x3152629cac7100e 0x15c0488c5317aa)))) (q (q (q (w 0x2b1a5eacba305ba 0x307c19e4c53989a 0x21c44688829067b 0xcf44154c1f8dda) (w 0x2f5460f887311b2 0x24416882df05ba 0xcf641d8ba300ae 0x2b1c4038c5111a9)) (q (w 0xb94621884c91ab 0xcf442688d5117e 0x244a02bc09100ae 0x18043384091833a) (w 0x15e02b885285cb 0x23f219ec26d17c9 0x11e246ac36306c2 0x235436f891f0e0e))) (q (q (w 0xd842a785510a7e 0x14fc614889c88f3 0xb3c341854f0aa2 0x244e5c68bfa91b3) (w 0x11e62a584791129 0x22744b7c2df12dd 0x3223cc7af08f2 0x1b7406b8513072e)) (q (w 0xa0c03d80cb028e 0x134c07d82c70502 0x139400e88d90132 0xd6429f8099099a) (w 0x308236ec0650666 0x236616f8655128a 0x236441786dd118d 0x2f7444e46dd8a96))))) (q (q (q (q (w 0x1b7423c4945937e 0x6146184479928a 0x11e444e86dd85be 0x1ec455744799126) (w 0xd8c46c8bdd0ff2 0x227446cc68906c2 0x20ec23c89459126 0xa5c0bc8c3a88f3)) (q (w 0x25bc3f8898f0e62 0x18c16e8267145a 0xcc41d282969747 0x99c4c787311816) (w 0x1fc43988a76874b 0x18c16e8267145a 0x28ba5f2c89d17ab 0x224a517c2670666))) (q (q (w 0x2fee41d8be597ca 0x2e8c3fc87b10e6d 0xd841b1889d145a 0x11e25d1c8930d12) (w 0x2e0436e447997f6 0xec53b46dd913a 0x1cc439d86f30572 0x241c32987f10fde)) (q (w 0x22ec43682df06be 0x153c2a882670dba 0x269201dcbe50a96 0x28a447e829702ba) (w 0x1bcc5ca8b5f00c6 0x1fbc4c787310e76 0xd7c4838c130fe2 0x20fc41b8b9b0caa)))) (q (q (q (w 0x153c2a5803b1092 0x236201dc2670aa2 0x222c41b886d1746 0xc1423c803b16ee) (w 0x5345c685948077 0xc245ea88d088f3 0x20ec4a288930d12 0x1e0201dc03b0c4e)) (q (w 0x1e942af8309891a 0x16561b083630db6 0x225201dc03b1131 0x1b7643488211802) (w 0xec379c51f112d 0x83412c403b8a8a 0x212623f863d0c86 0xa5201dc03b1839))) (q (q (w 0xd8c133833313f2 0x1da445c68906c2 0x1e02468c10b0092 0x6b416248d9892a) (w 0x1a144ef8c08928b 0x28bc3db896f06c6 0x28b416f87f10e62 0x222c557496f8d12)) (q (w 0x1fc43fc87310f62 0x1a241b0836317ba 0x20ec01d896f05be 0x374283403b913a) (w 0x25be2d1864c9117 0xec44c4a2d8502 0xec4e7889c8077 0x20643d88a928077)))))) (q (q (q (q (q (w 0x53423e8bb694ef 0x5362c98591023e 0x193223ec47f1835 0x19452e4aaf8506) (w 0xec33686aa96bf 0x147c44f403b80ae 0xe441f483b880af 0x225c2a287c48d57)) (q (w 0x117e22f848896ef 0x204c16e82670b89 0x29dc4484b9b89d6 0x225c2a28b9b14ef) (w 0x22425cdc03b16ee 0x12543754ba39526 0xfae17883eb112a 0x2e8a5dbc5eb1135))) (q (q (w 0x21a21f5c54507d6 0x20842a283eb17d2 0x20643d88267112e 0xec5cd8b77102a) (w 0x28bc198891e87d7 0x15c1f54b7785ba 0x56c4d289a687d7 0x27c1e083cf001a)) (q (w 0x225427184cd0996 0x153c2a5868311aa 0x2e0444987c50a7e 0x2e6e30b8686934f) (w 0x2a4a4d3c267134e 0xea460d4bd58f5e 0x1ccc3b58b7717bb 0x187446a8bd517cb)))) (q (q (q (w 0x2f725eac47f0d0a 0x52c1d2891f0ed2 0x1f6432182570b2e 0x11fc03182dd0f5e) (w 0x153c34188d517ca 0x224c448847f17aa 0x269c5cd836306c2 0x1ccc5d5889284af)) (q (w 0x99c16e8257102a 0x30843d8891284af 0x1c1c39887430662 0x1fc36f83890572) (w 0x21a4266861f05a2 0x31142738b81167a 0x99c4498821112a 0x14fc2a8854f0a96))) (q (q (w 0x1c2423c43898f8a 0xe1400a43a58db6 0x30644eb82970b5a 0x2e8c00ac3dd030a) (w 0xcc461083a50c3a 0xe961b0836304ce 0x6e632181b913a9 0x27540cc89a50f01)) (q (w 0x185c0dc847711fa 0x99c1b18361074a 0x2642738ab4874b 0x1ee4133801488f3) (w 0x205c3ed8a8b0e3a 0x2e8c40a87330662 0x5640c87b10c2e 0x12444d287630795))))) (q (q (q (q (w 0x2b8c0cc8781091a 0xf740dc847713aa 0xe9400a86171746 0x1c743dc881304ce) (w 0x1f6c40a8a8b0e66 0x5640c87b1102e 0x21a403f82d10571 0x311427384cd1702)) (q (w 0x5429f854b112a 0x1cfc13388931042 0x5612b8389102a 0x12f20dcc09b058d) (w 0xfac00a4257891a 0x4440aa40158076 0x20ea1c4c0d101a6 0x2adc2c84015802a))) (q (q (w 0xb7462143a5958e 0xf0c3e389de87d7 0x15425947078c52 0x16b455582988e3b) (w 0x2b1c40387b90e66 0x99c41084ef030a 0x1b7214cc3eb066a 0xa6401d43eb85a2)) (q (w 0x276414a4299802a 0x244e16e8a1c8dbb 0x27e429f854b1895 0x208439b88d5187e) (w 0x1ccc4c387b11226 0x201c400880b0f12 0xd844498b81158e 0x1cde19a826706c6)))) (q (q (q (w 0x26940728179188d 0x23f43808c4f0926 0xc3c40387330db6 0x20043a4830d046a) (w 0x26ec343812904ce 0x1d244c3830f0d12 0x1bb44498ac71002 0xec13382990e6e)) (q (w 0x20f200ac015066a 0x5441d403b88fe 0x2ddc47e40159132 0x5600a88a081cb) (w 0x4a62c881230b2d 0x214a0bcc3c507c1 0x10dc1dc4015802a 0x6642d942358726))) (q (q (w 0xa662728bfe8333 0x251221bc33705c9 0xce433946ed8502 0x1b542fe866e8e6f) (w 0x227221bc4370e6e 0x20544df85fd893e 0x99c2ca47378f8a 0x2f0a2cac5550ab6)) (q (w 0x28ac5d0483d84ce 0x132a489c555112e 0x244c44a84dd1752 0x1fc43fb898f127e) (w 0xb7429f889d0ca6 0x16545d088969227 0x1fc42cac58d0aaa 0x2ffc44a49458ca6))))))))) (q (q (q (q (q (q (q (q (w 0x208416f84f3128a 0xb7e29f8b81113a 0xb7c30b86f50d0d 0x1aa460b82df9226) (w 0x306a37ac0150e6e 0x2f8423d863d0866 0x2bfc05b44338d06 0x1c245bb814f08f6)) (q (w 0x1a1c30f86db11fa 0xcc42ae855b0866 0xf9239bca2f0022 0x392227c44f08ae) (w 0xf9405b847b0246 0x132c26683c100fe 0x2de008853f09aa 0x48c36d8709029d))) (q (q (w 0x1f12072c063141e 0x53e3f78123930e 0x11ee60b889d0ca6 0x2244008844f0865) (w 0x2dc07288928867 0x187c4488737112a 0x28bc21989bb0d0e 0x1db44c386f70662)) (q (w 0x1fbc3fc87310fb6 0x163432987f10fee 0x2ffa05bcc17113a 0x165444a80e589c2) (w 0x10ce29f8b811042 0x225c28f8bc31125 0x21a2227c2670aaa 0x12922cacc01159a)))) (q (q (q (w 0x123c48f87098752 0x1b6c47e87a50abe 0xae45ff88688e6f 0x224c6108737025a) (w 0x113c44a84e10b2a 0x1a1c44888210c3e 0x261c19884331376 0x1fbc4c787310e76)) (q (w 0x99c2c686530fe2 0x11ec05b889d0a7e 0x1bd435480b7982e 0x17e42d74433802a) (w 0x2f84449844f875e 0x2f2c1978333180a 0x1a243428a690c3a 0x1edc3988987182a))) (q (q (w 0x305c32987f10fde 0x227c60b82df113a 0x28d216fc433002a 0x187c3434433875a) (w 0x18f21b0c36108f7 0x24d437345958fb6 0x308448f844f0b5f 0x227a198c2670662)) (q (w 0x2de00a82df016e 0x28d416fc9dd14d1 0x15bc2b580368d53 0x2de05b883a8ad7) (w 0x2b7a37ac9950951 0x2a2c4fa4737830a 0x18c60288928f4b 0x1cdc5868297065e))))) (q (q (q (q (w 0x1f1440a87b90e66 0x614353826705ba 0x25162978a9c9227 0x1cdc586889b065e) (w 0x205416887b90e66 0x244c5ec8b8310d2 0x244e3538305030a 0x265624682670dd5)) (q (w 0x23541d686f50661 0x205434486850c3a 0xb74031848d132a 0x208444988951122) (w 0x13d427484df09e2 0x2dc00a889f1226 0x157e374855e8deb 0x1aaa374c3910771))) (q (q (w 0x225a489c4b30a4e 0x2bc443449958aaa 0xd845ec8815134f 0x2354031805d011e) (w 0xcc414b86f111fa 0x224c2478267030a 0x225c2ab85590a52 0x142a047c9950d4e)) (q (w 0x1ae400180e10826 0x14a4449848f089e 0x23f40c287370ee6 0xd8444b85570ab2) (w 0x1cbc49a8759130e 0x14645e4808f0e6a 0x265444a40038d4e 0xc26f8519011f)))) (q (q (q (w 0x2dc00a86f5113e 0x1d3440640039076 0x20043ac8504816f 0x17dc52786708663) (w 0xe0018335030a 0x11c03b450b9076 0x1bc624785068d73 0x1bd6267846b13c5)) (q (w 0x18fa39ac1390145 0x8dc11689d50f82 0x28623a6c6170bee 0x185c2fb863d07be) (w 0x20342fb86c4901b 0xf2c2a58480901b 0x286422b83850862 0x1b7c361877b0eca))) (q (q (w 0x1d3409785f70c7a 0x1a1422b880d0d0e 0xb121c2c6171582 0x1b141c2474d85d6) (w 0x1e021c2caf50bee 0xcec17246c584d2 0xcee1bb80a485cb 0x16a23bdc17f1229)) (q (w 0x10bc1d8480d8b5e 0x24561b7832491ab 0x1f5a2d7c5af0e6d 0x91c5b249958f6e) (w 0x194a4ddc6fd0656 0xd9a4ecc63d1306 0x16cc15d82b70256 0x6743da89690e76)))))) (q (q (q (q (q (w 0xcb21b3c265154e 0x1cf24fcc327042e 0x43c19549299252 0x28763c0873c941f) (w 0x201c527c7b90b51 0x2ad61c883da9557 0x259a55bc48f1451 0x259e33f834b069a)) (q (w 0x2b061a5834d0059 0x2b361e383c911fd 0xbdc578c073054d 0x2bfe0c385aa95eb) (w 0xde2586c13702a9 0x24945144b658276 0x245a492c48d14e6 0x1945bbc3af074e))) (q (q (w 0x2e86605818702fe 0x101a5d4c5b90cd1 0x289222fc40308be 0x5525d5c48d17d6) (w 0x4ce06a80d10266 0x2f0e38187051465 0x199a3f1c7e30529 0x2f2e2738bc985f2)) (q (w 0x2f56606870d0311 0x2a2c37585ad1502 0x203c40a85fb0f72 0x203e1d6847f120e) (w 0x12aa5ecc14b0b2d 0x164a2d3c2970b4e 0x13942664bdd828e 0x2fa6351869697cb)))) (q (q (q (w 0x2a425aec36316b9 0xf145194bfb8c22 0x304e2be869a9813 0x305626984d707a9) (w 0xaea60ec08b097d 0xe1c2084c1f8e8a 0xcfc36087509853 0xd6406b8326867f)) (q (w 0x1b062a286890a0e 0x1d46031878d1455 0x28923c6c54114e5 0x7fc1954a2b94ea) (w 0x7e41b8832c94eb 0x30ee12783809863 0xcb261fc4570b61 0x11fc3214c4383f2))) (q (q (w 0x312e24784a6988f 0x245a627c3450555 0x9340d743a18742 0xc9440187c298a3) (w 0x92c0d748038b66 0x31661b7869e98ab 0x316e316857b0d3d 0x133a62ec46f0bbd)) (q (w 0x12fa270c09909c2 0x1a2262fc4950a82 0x155425f4c618aaa 0x3196239840098c7) (w 0x318a633c6210d0d 0x2841664c63892a 0x12542a084bc98d3 0x292636c3c518d7))))) (q (q (q (q (w 0x9a414b4c6f8272 0x5ec48b4c7182fe 0x16ca0c1c18302f7 0x247a11cc19b0472) (w 0x2fe447e81bd041a 0x16ac3ab817a841b 0x5ec11c820c82f7 0xe9c3bd417b8306)) (q (w 0x152c2c84183875e 0xaac17a8192841b 0x43c07a4757854e 0x31ce10a81fc8ef7) (w 0x1a1263acba70ca1 0x16543fb4c778aaa 0x31e622283b88b2b 0xd9a5d0cba114b9))) (q (q (w 0x43c194436785a2 0x25ac1664c7b8236 0x184442f4c7d8d36 0x32061328b1298ff) (w 0x320e036807501e9 0x251e32989471469 0x164c23a81051241 0x23da082cbf70b22)) (q (w 0x9cc3c04475891e 0x1b8c38086bb01c6 0xf407f823b0db6 0x1bc43448455024e) (w 0x2bc2071c75b0a0a 0x126c2f9445584f2 0x111c08d802c8be7 0x3216385881897ef)))) (q (q (q (w 0x62643c0190801 0x11ea644c2f505ee 0x18bc34f422d845a 0xa1c006447b86e2) (w 0xb2646c2851917 0xd0c0164c8f8446 0x9e41528c918682 0xa9408b8c8e9927)) (q (w 0x31541634c8f8552 0x191c25c4c958592 0x325e2f585c68973 0x19925a6c3451699) (w 0xe5c2ef4c9985de 0x193264dc3db0732 0x13c3264c9d84f2 0x32861688b18993f))) (q (q (w 0x16a2651c3950771 0x11fc1d6863d132a 0x329e1ca83bc994b 0x2862654ca8b0b61) (w 0x28ac3284cab8bee 0x32b6078832a9457 0x2c524bdc97b0ca1 0x7141634caf8bd6)) (q (w 0xe641ed41c5859a 0x32ce1cc83d49963 0x2ca265ac1490b25 0x296a65bc2a9008e) (w 0x18c4cd4cb98bd6 0x113422d863c9977 0x2042ae84be889b 0x116e24689928103))))))) (q (q (q (q (q (q (w 0x2a1265ec2f10cd1 0x4ac25f4cbf80aa 0xe5c1ea4cc18d12 0x3316191864c9987) (w 0x1b52663c7951849 0x9dc3a64cc98bf6 0x3336546868a9997 0x1f72667c00900ed)) (q (w 0x1edc2d447dd84ca 0x334e0bb8a5a99a3 0x69266ac7810f25 0x5742d54927924e) (w 0x33661d68caa99af 0x336e00381671651 0xb121b3c5f706cd 0x1cc1554cdd8352))) (q (q (w 0x33865c6864499bf 0x64a671c9c707fd 0x307c3e54ce582d2 0x12e625c8a72983f) (w 0xaa2673c3350ce1 0x1f8a674c07305e6 0x1c64a4ceb866a 0x32de13b8b29196e)) (q (w 0xb22676c00700ed 0x33be13b809905d2 0x33c613f836f0589 0x1e02679c5450b21) (w 0x1be43c74cf584da 0x1e3e0268c6e8df3 0x31ca39ac04d0e69 0x11946614c6f82d2)))) (q (q (q (w 0x245613f891498e7 0xfaa46ac38711a9 0x192c3fe43eb85ba 0x1f4e1ca87d28ffb) (w 0x142a56dc61115b5 0x1a04001450b8516 0x14d401485388007 0x18c401a86328a6b)) (q (w 0x18c614187e48a73 0xa285c6810a15 0x93401b4003836a 0x1f961bb8b228c67) (w 0x255a661c6a50d2d 0x9040ed4cf7827e 0x101421e83bc99f3 0x2a645364cfb8806))) (q (q (w 0x24a649489329533 0x24cc39e898f094d 0x994246806305a6 0x33f612786349267) (w 0x1a5a67fc62f0d31 0x340e2bf8d018c5a 0x6ba67fc37519fd 0x3416177832d02da)) (q (w 0x342683c11706ad 0x5540ab8111002e 0x34260d582c482af 0x14f23a3c7471561) (w 0xd4c289810f0886 0x117421a84889a17 0x43c21f853c886b 0x246222ec4350a26))))) (q (q (q (q (w 0x75248cc49102fe 0x7560bb819704a6 0x33de34d8cf70d2d 0x14f2686c04d01e5) (w 0x43c0794d0f804e 0x4fc1bc4d118a26 0x20e41b388669a27 0x3136626866e9073)) (q (w 0x345644a85f7091a 0x10e42134d179126 0x2144136884e9a33 0x347624689989a37) (w 0xeb468fc3c51629 0xce42c781089a43 0x1044070805b1116 0x1dcc4d286b7040a))) (q (q (w 0x8a45c688fd0e4a 0xe9c0af820708ee 0x28f42d5863d0c7e 0x1ee440585ef1956) (w 0x20043ac87db100e 0x20243e8895312a2 0xe7c65540e19442 0x8a655d8a208213)) (q (w 0xce63c088130d19 0x132a2c7c3ad1629 0x138c639468d89be 0xd7c13682be8e4b) (w 0x73e0e78018857f 0x324a8c13f00a5 0x2e9a55dc037013a 0x13ea691c48d04da)))) (q (q (q (w 0xf442654d25802e 0x343609c8d0c9a4f 0x2925a8c61716a1 0xa140064d298012) (w 0x16c06d80449a57 0x1092022c91f0d6e 0x130a02dc465072e 0x36e1e28b5715ce)) (q (w 0x2b9e49f88170da5 0x1494696cac11539 0x91c0fe4d2f8a46 0x177c2f185a31a63) (w 0x177c12481fc9a67 0x33344ea41fd8bca 0xb269ac617199b 0x1d3a69bc5270a56))) (q (q (w 0x4ac10581070dbe 0x6f4149829708b2 0x16d415b82bb0472 0x1cec36687390b66) (w 0x16b43da87bf12d2 0x4ae168819d030a 0x1a7a105c14316d1 0x8e61b883250492)) (q (w 0x133415bc0470145 0x1b360878d0c88b3 0x11a43a7c5131302 0x134c27280a28f7f) (w 0x24242f04b698996 0x88c11082ac9a73 0x34f608d83549a77 0x2bc469fc2a9043e)))))) (q (q (q (q (q (w 0x13441f6859e9a83 0x93c1bc8d13026a 0xfb62b68b610d2e 0x121e2cf843f090d) (w 0x350e34c86330599 0xda6a2c5ef1435 0x8841554d478afa 0x12ca6a4cac10cfe)) (q (w 0x14740164d4b89b6 0xbb45414d4d8a42 0x16ac10882929507 0x124c4804d4f830e) (w 0x4ec3bd4d518922 0xda3bdc32b064a 0x7bc1924d5388de 0x3d4016813b068e))) (q (q (w 0x28e42f7894e9aab 0xa9417e82aa929f 0x355e1a38b349473 0x35661a483470059) (w 0xffa0fbc1f7006d 0x6341524d5b8032 0x18843638a44831b 0x1cdc4c587b28d8f)) (q (w 0x262e2988ac08f67 0xb6c4344d5d8cfe 0xbbc33442db9042 0x2d826afc5b909d6) (w 0xd1c5b34d618d46 0x358e26c84ca96cf 0x359617882ef0031 0x1eec4fe84f70b7d)))) (q (q (q (w 0x35a659284d29acf 0x64a6b5c3750589 0x2ca46b6c079004e 0x9dc1738d089653) (w 0x76410d825c9adf 0x18cc34f41d983b6 0x1a6a6b8c03706ea 0x108c0fe4d738d62)) (q (w 0x1c4638886d89aeb 0xda6bbc09f09a5 0x31a26bcc36b06da 0xf4c6b44c6986ee) (w 0x15c45f44d7b806e 0x35fe0d582ca9afb 0x1fa403b4d81964a 0xddc01b4d838966))) (q (q (w 0x361e0d582cc9b0b 0xda6c4c4d71a4d 0x2dc1874d8b81de 0x1a62673c33519ce) (w 0x85c0ff4d8d9646 0x4f413f832d0416 0x364604980529b1f 0x2f3a6c9c3530801)) (q (w 0x1cc6a540dd81ba 0xbc3aa8368979f 0xab21b4c12f089a 0x2cd456087558322) (w 0x352e5e780730886 0xaa26cac09d09a5 0x9d453f4d978c96 0x129424788c09b33))))) (q (q (q (q (w 0x1cf425c4d9b94da 0x9e462744b98f26 0x12ac48c84a4989f 0x16ca48cc9651816) (w 0x1dbc381497d92fa 0x1dbe1e2848d07c2 0x2ae09c804d0155 0x367609f81390659)) (q (w 0x45e07481170655 0x213c42f88eb128d 0x1f744634d9f90c2 0x1fc43288877105e) (w 0x28d4462482f8e7a 0x23a435488e09b43 0x36960b8864c9b47 0x1a246d3c9dd0b51))) (q (q (w 0x16a44ee8a4c9b53 0x232447088db0bd6 0x2b9c5ab49dd91d2 0x23a446488e111b6) (w 0x21941b3887a9b57 0x36be1c28dad909a 0x23a4464854b11b5 0x33326d7cdaf1b63)) (q (w 0x9940954ccd833a 0x212c43c88630257 0x2df44ca8b2a9b67 0x265646e88b111c6) (w 0x22ba6dac2f50549 0xbd40c64dab9b56 0x36de0ce86c6831b 0x22fa6dcc97b11cd)))) (q (q (q (w 0x226a6ddc8e71326 0x36fe4c38dbd98ce 0x370642f8185108d 0x2de63dc85ad16f2) (w 0x370e1fb83e90995 0x3716441848d1101 0x344069811100f5 0x217c5ab885480f7)) (q (w 0x1f045954dc790b2 0x2b2451a88e08f83 0x3ca6e4c7b71593 0xe144474dcb8216) (w 0xd41bf4dcd802a 0x9b44344dcf8066 0x17826e9c80d1ba3 0x24726eac24f048e))) (q (q (w 0x2df40ce87b512d2 0x213447488e310f6 0x376616d86529baf 0x376e2fb85eb11c1) (w 0x2b2640a87b91591 0x377629f8dd70d12 0xb046efc6ad0ccd 0x36e04180da9bc3)) (q (w 0x2384464883110f2 0x19743ff4831915e 0x17dc6d488a09bc7 0x1a242f58da69b53) (w 0x369e6d488e911c2 0xeee1f483910775 0x36a6014802b06a9 0x2e6a5becb7d11d1)))))))) (q (q (q (q (q (q (q (w 0x37243f849cf939e 0x98c68b4de58ca2 0x12345fd4de78c9a 0x372e0248dca9bd3) (w 0x28246f5ca3511c5 0x33644744a0991ce 0x22726f6c8bf1162 0x67448e4def91da)) (q (w 0x37ce18f864c9be3 0x23826fac0f10019 0x1340524df78c42 0x37ee04f800c9bf3) (w 0x326fec06d0019 0x380604f8dff87a6 0x27be133874913dd 0x23a2701c2770551))) (q (q (w 0xe4c0064995932a 0x381e01a83789c0b 0x382644a8b571121 0x21b445180db1049) (w 0x2112705c8b91166 0x383646b88731be2 0xe425800310c5 0x38062668e010995)) (q (w 0x1cd2001c0031119 0x383e26984cb09ce 0x212a673c26719cd 0x3846470887917e6) (w 0x319a556c27d1559 0x2e4c6994e13951a 0xe144724e15849e 0x386664882aa9c2f)))) (q (q (q (w 0x386e087813b01e5 0x22f4464848d1ba5 0x1f946ed8de7111a 0x386c28985770af6) (w 0x376c50c4dd38012 0x387670d85129bcf 0xd4c5088e1f8012 0x19bc3708a089c43)) (q (w 0x368c29f83591bb6 0xd646d346e18a7e 0xe7c6e98e210a7e 0x110c6538a1106a6) (w 0x22ec53688c69413 0x1b2c3fb8da38ca2 0x2b926e9c7bd126a 0x15ec3f2867f1582))) (q (q (w 0x2b9600580090d26 0xdec32682c3099d 0x50c28c80350b16 0x144c572814306fe) (w 0x241fb8e1b1412 0xeec5088ca7077e 0x23921ddc44306a6 0x2c5c2894a099956)) (q (w 0x227a572c0330276 0x1fc4711c9ad0ce6 0x29f470e4e258ca2 0x37966f28a089c4f) (w 0x147c1cf8de7113d 0x343428943bb8776 0x36aa714c4d11bcf 0x38b66ed8e2b9432))))) (q (q (q (q (w 0x387e11a8e1f0771 0x38a2717c6ad1389 0xefc11a8521095a 0xfdc2654e318886) (w 0x38c622186ab1c62 0x14342ba8e15006d 0x38c61dd8e310286 0xda70fc4431c3d)) (q (w 0x2dac01b4e338c5a 0xddc1ba8e331c6b 0x38e6029800c9c6f 0x218271dc33510a5) (w 0x19cc71289ad105e 0x20be44f887d1c76 0x1f9c430c5870019 0x144c2eb882f1c4b))) (q (q (w 0x344c09a813b019a 0x1ac434b824f06f2 0x20be28f851506b2 0x38f6325851100a5) (w 0x375470a800d0152 0x38fe0aa837901aa 0xcd456380b70619 0x77c44f88531072)) (q (w 0x1e8c32582630bc2 0x4fc09d800d00a6 0x309c34b865d1c7e 0x147c290851506b2) (w 0x1f9c00640b79a9a 0xbec28985870bae 0x199c09a813b019a 0x93c34883791a26)))) (q (q (q (w 0x38dc41785b9016e 0xfdc71884430d56 0xecc25883f507f2 0x2de1dd8e1f1c42) (w 0x4ec006828300a5 0x28223d1ca2d027e 0x74c0bb8db9139e 0x14442de80530582)) (q (w 0x375470a800d0c96 0x309c71a89cb0482 0xdfa417c35916d6 0x20be4178a09849e) (w 0x38540068de11c79 0x2824613837f1baa 0x2dc1bd87a3105e 0x12c428f8d4d0766))) (q (q (w 0xfe41fa8e210a2a 0x1aac1cf8e1f07ee 0xde205bc3bb0886 0xdfc0a1857b0fca) (w 0x2dc2868e150286 0xba470140b78776 0x1e8e1368bfa8777 0x2322417c24f0d2d)) (q (w 0x282647088af16ae 0xaaa6dcc2e71c05 0x1e26f0c1190236 0x388615582a505d2) (w 0x38c613d827d0019 0x387271ac51b0059 0x24271bc0090846 0x9f403c409185b2)))))) (q (q (q (q (q (w 0x18da71ec2a5055a 0x38fe28685df08de 0x18da720c13f006d 0x7cc2f085e50842) (w 0x9e470c4e439baa 0x39162bb84ca9c33 0x2daa723c9390ca5 0xdc5b5c57b0c5a)) (q (w 0xdcc1b88de51c93 0xe7c35583b907ea 0x284405b851f0886 0x192c2d18e389c97) (w 0x393e14281949c9b 0x2b92728cc8d0c99 0x273c70b4ae58286 0x392c28f83591142))) (q (q (w 0x7cc2f249cf9422 0x37ce6f985129c2f 0x1b84725c3711255 0xe541c9839f1be6) (w 0x1b8605b89cf15ca 0x368422d8a3511bd 0x28d445c445b9ba6 0x391422dcdd308b6)) (q (w 0x1464357867e9b43 0x1b846d08923068e 0x273c1c880b7073e 0x1b8622183bf07ee) (w 0xc8428981431aa5 0xe4c2f28dd511ea 0xecc2dd4d53872a 0x2dc4e78d530dc2)))) (q (q (q (w 0xdac13f8a748dc3 0x91c1208224939f 0x368613c8e4e94eb 0x23a26e9ca191b65) (w 0x37244098b9b1432 0x2952727cddb06b2 0x394e13c8e19031e 0x394c727836f1ba5)) (q (w 0x147c6a685b91bb6 0xe7c1de83b90962 0x110c37080b7060a 0x30ce6198d629ba7) (w 0x393e1b883731c91 0x18dc23789e70019 0x2e6a4f3c5e3049e 0x35e46d98dad157e))) (q (q (w 0x1444195832f1922 0x192c2d189e70842 0x16e40f98e4f1c86 0xee428f8d4d07ea) (w 0xd641cf86ab077a 0x110c37080b7060a 0x392c6f949e79ba6 0x144c4e78ddc9ba7)) (q (w 0x248c01680e90236 0x368432649cf86b2 0x2bf41a3838114ea 0x37243e18e109b43) (w 0x36846eb8ddb1432 0x2c6e989cf15fa 0x110c1cf83bf0b72 0x2b941ca83930dc2))))) (q (q (q (q (w 0x273e05b89e71aa6 0x369c18b853f0a25 0x199a50cc35914ea 0x1ab42df8a190396) (w 0x28646198e2a9433 0x35341d98ddb1ba6 0x273c28a84ad0a3e 0xe441c986e1073e)) (q (w 0x279c6a98ae5072a 0x288444d40b7816e 0x273e28a8a108dc3 0x227a4f3c51f1421) (w 0x19443f889ad0dc2 0x2b9622183b89433 0x23a45be88f91441 0x2cc34248f991c6))) (q (q (w 0xdc376800c96fb 0x354e2ba85790c62 0x346a1afc35f10d9 0x12c006495f92be) (w 0x193404f87ec9a37 0x7c42f247ed899e 0x7dc2f04da18b46 0x11c00641f78b46)) (q (w 0x21f26e9c4cf1b4f 0x11a458b4ddd802a 0x37ce1c2889e962f 0x3792708c1910549) (w 0xbb46fc4de5873e 0xdc0d582c5059a 0x18bc0f685e09c57 0x393e3178b929c87)))) (q (q (q (w 0x1792729c62f006d 0x1e7a72ac5df0492 0x1fbc6ec4e578602 0x1c4638881889cb3) (w 0x228a72dc91d11ad 0x21aa72ec8b3144a 0x2894435417982f2 0xd740f188fe9cbf)) (q (w 0xd6e187831106b6 0x21cc437847f02f1 0x26441f0417990d6 0xd7623f83c514da) (w 0xc44187823303cd 0x9dc17382a483cf 0x221c2a588828467 0xc462108c5c861f))) (q (q (w 0x36ec4c8cc37117d 0x3176026800c986f 0x13346ddc46b07a9 0x398e4f08a089cc3) (w 0x22ba732ce3b10f9 0x27fe46488db13fe 0x39145a4846d07a9 0x39a673286729ccf)) (q (w 0x1e25b1c6a516c5 0x39ae15582a505ee 0x221c440835d1105 0x1234364435d90fe) (w 0x219c06d88889cdb 0x36e43f8883103e 0x1e7a737c5871bf9 0xbac701864d02d6))))))) (q (q (q (q (q (q (w 0x42444f4e7184ee 0x39d641c88509ce7 0x214a73bc9e71ce5 0xd45b7450b8a16) (w 0x22642a5889496df 0x177c72a86369cf3 0x17be2f7889a9cf7 0x21ea73ec1fb0659)) (q (w 0x4ae42688650256 0x26d273fcd2b0c99 0x19324daca690c26 0x69c1284e81850e) (w 0x39f61428e7c9d07 0x17925a7c285169d 0x32341934cc5998a 0x3a1e19185e49d0b))) (q (q (w 0x2cc744cae713e9 0x238c45588c511ae 0x21a416c883a9d17 0x3a362468a2485b3) (w 0xb7e46f82df0b51 0x892747cc910649 0x17ac16f423f847e 0x184c65242df91be)) (q (w 0x2b265648b7c9d23 0x375e1cf8dd7073e 0x22bc45e8e9111b5 0x376c1c28e9191c2) (w 0x382444d4ded9bda 0x15942b480369c13 0x15a62bc8c328acb 0x3a4e2ba8579006d)))) (q (q (q (w 0x3a561978aab0ce1 0x375c0d78ccb1b99 0x27761cf89dd0016 0xcb26ebcddb1d21) (w 0x27e2748c28503de 0x239a645ce911916 0x26fc4c386510d0a 0x227c73488071002)) (q (w 0x22b43d288c69d2f 0x22845c18989102a 0x3a5c15682cf1b72 0x23d4307853f0b82) (w 0x7cc74983b30962 0x246c6a68215042e 0xc4401b857d0a3e 0x39dc28683951caa))) (q (q (w 0x1e244df8da28b83 0x14fc61b8685102a 0x3a4c01b85c10afa 0x23d41888e550c1e) (w 0x39dc1ca850d073e 0xc4428f8de48623 0x22b631082288b83 0x8fa4a5c3471295)) (q (w 0xe7c22d423f848a 0x37aa2e0c5c10622 0x1fbc3db898716fa 0xb7c47349bf8fe2) (w 0xb7e29f89bf0ca2 0xc442e08577073e 0x17064fa88908623 0x159472a8ac911f1))))) (q (q (q (q (w 0x14fc1cf89cf072a 0x23d473b45658a1a 0x3a2c059822891cf 0x2dc44738dab132a) (w 0x39dc1d9853f073e 0x31ec4ee42298aca 0x16e40138e3f03fe 0x329c1df853d0016)) (q (w 0x15945b78229077a 0xc4429f8443016e 0x25d46e086c88453 0x4ac4498895091a) (w 0x27e44ad827f04c6 0x4ae336853f060a 0x5dc4498e6d1129 0x97c6ee8ac1044a))) (q (q (w 0x16e471f812b0402 0x2dbc0058395077e 0x248c28c851f1cee 0x110c05b839f0452) (w 0x398a095c3110a1e 0x376c6e487c31556 0xecc01b8e4f0403 0x15ec286839f1cee)) (q (w 0x8a60958d4d0afa 0x9e413f86e11b65 0x24d44048305064e 0x23221decddb0b52) (w 0x20244f088bd14da 0x16a43de89350d96 0x329c01b8e551bb6 0x1434221839f0452)))) (q (q (q (w 0x8a6095857d0af6 0x1596536848d1781 0x17ac58c46c99126 0x1b24462884110b2) (w 0xfdc2dc8667059e 0xe543268263077e 0xcbc10b8e771236 0x147c35089670cfe)) (q (w 0xe7c09582291246 0x2b22095c3110886 0x15a472a89950a7e 0x110c1cf86ab1946) (w 0x4ac2bb85630a1a 0x39da114c51f0622 0x8a611483f78766 0x15a61148443077d))) (q (q (w 0xef629e811b0779 0xef4364c94b1245 0x211c0ce8874877b 0x2a2c2d485b30bd6) (w 0x2cc5be88150f72 0x19346ee82771142 0x329c01b8e7b077a 0x15e411485690b72)) (q (w 0x4ac2b185770aea 0x14fc22180b7073e 0x4ae188850f0a1a 0x322a114c2170bc9) (w 0xc466a685e50a22 0x192c2d18df513f1 0xc466a681f30622 0x3a444fc82871c09)))))) (q (q (q (q (q (w 0xfdc2dd43bd8a26 0x9e410a8e8e87ef 0x7cc48d45699c32 0x942188cd4d0622) (w 0x36bc19281ad043a 0x2df414281ef006e 0x3bc409800d08e2 0xecc2dc80f10a22)) (q (w 0xef447c8dc907ea 0x15a418885391c5a 0x12c405b839f060a 0x358c28a851f1a9a) (w 0xfdc09584430d56 0xcc73d8e2c8623 0xe541d9851301e6 0xc4473b80090726))) (q (q (w 0x145428f8521073e 0x4ac22186ab1ac6 0x644154431187ee 0xef63e18e088553) (w 0x328c2898cc50401 0x3922100c39f046a 0x201a238c0ef08f6 0xb1c6d9867916f2)) (q (w 0x16940f78325065e 0x37e46ed8d2b0c9a 0x3bc0aa80d508e2 0xecc2dc8c8b01e2) (w 0x15a410083f907ea 0x1484256839f060a 0x145428f8d4d0962 0xc4405b869b0cba)))) (q (q (q (w 0x4ac22186ab1ac6 0x26b4734420187ee 0x27fa1fac5b30f86 0x232445789f50ece) (w 0xab40e9819707ea 0x6c10b8213042a 0x4c431a80cf1236 0x343407980330062)) (q (w 0xe4c1d985130b7e 0x358c1008e770012 0x1a7c32e860f0d56 0x14541fb83110d36) (w 0x14842588d4d0a3e 0x110c05b839f095a 0x67443640b78256 0x9e473540cf907e))) (q (q (w 0x37a443941319922 0x80645b884511ae 0xc4645b847f1145 0xfd64208a9510dd) (w 0x38821fbcb811141 0x8fc0d744719582 0x224c2b28894847f 0x329c1cf864d04c6)) (q (w 0x2dc22183bf1b86 0x3bc28940b78256 0x1aec393412b806e 0xcac12381fe877f) (w 0xac687447b8dfa 0x1d9e4fc8d4c8acb 0x38d23decc7309a5 0x37545ac45178a2e))))) (q (q (q (q (w 0x23e6481800c91cf 0x145c08d84390a79 0x27e419385131a9a 0xf3c1ce451781e2) (w 0x259e4fd86869207 0xe742ef846d1cf5 0xa1c65649958846 0xcb41288d8a937f)) (q (w 0x3c471049cf850a 0x277601389f90682 0xc324fdc1fb0019 0x13324ffc33504ce) (w 0x29421f7c4d307de 0x113422b87d91516 0x2aae27688ee889b 0x21f2564ce7916f9))) (q (q (w 0x2fbc31e4b71967a 0xf3c0064b7991ae 0x12dc1c64bef813e 0x114c614438d88ae) (w 0x322e10a8ce4986f 0x2a6e1cf8a9b016d 0x16ca656c91b0019 0x1e620cdc19b0c56)) (q (w 0xa6444a47998b42 0x226443488210a96 0x112c2d842998a7e 0x3316035800c8897) (w 0x240e2d084231205 0x10ea672c2870a2d 0xda21dc5a3050a 0xcb4687c57903f2)))) (q (q (q (w 0x3c414385171362 0x362e0c882249a57 0xa1c28b8951006d 0x62c0f882248a2f) (w 0x2c2d08d7492a3 0x1b6c0808c489aeb 0x1a0c3158313061a 0x2f540ae815f0b66)) (q (w 0xa92080c6470926 0x57e1a0819104f2 0x12ac2528065147d 0x1edc4c78918861b) (w 0x1ac6c8462b875a 0x1b6e0d580368d07 0x22aa48cc28119b9 0x152c45448ad915a))) (q (q (w 0x1c046174c49914a 0x57435e829100ca 0xfc32384910202 0x16b425584a50b66) (w 0x1ee43c48a8b0e96 0xfe34388151026 0xcaa080c43b0019 0xd1c0f98e170c96)) (q (w 0x248c286850f0523 0x1c0653e8e808d7b 0x1edc3988c110f01 0x7ae0f583249823) (w 0x1d4215ec7450579 0xe9c5fc475184ce 0x25e40408a4504ea 0x1e5454586eb0b52)))))))))) (q (q (q (q (q (w 0x29fa040c48d0f72 0x91c1934a4584ce 0x2fcc60887c297f3 0x2fce132818505a2) (w 0xeea608c1f9137d 0x36643594c2f80aa 0xe144644cdd981a 0x36661c288bc9b23)) (q (w 0x38c26d1c66f113d 0x44c1534b4b9696 0xb5451841138222 0x18c448c800c85ab) (w 0x36be0af8d4c9463 0x35326e0cdf31141 0xa1c3414dc99a76 0x1e0c6a6468381e2))) (q (q (w 0x15d42bc89ca9bcb 0x9dc5ff8cef17ea 0xf3c24483fe9bd3 0x9f413d8e3111f2) (w 0x2b040c882a50c96 0x5c17985231246 0xb7c7144deb89ca 0xe7c1f483531926)) (q (w 0x248c2928deb0322 0x16f417984e50a46 0x37043578d2f0b76 0x2dc41ac8b4c85bf) (w 0x37643f789871b7a 0x64433f82330432 0x2cc29189231582 0x1abc2de82df1a5e)))) (q (q (q (w 0x370428c851f1b82 0xfa628c8dc085bf 0x19443f789871591 0xb7c1f486af1a5e) (w 0x64471e42df9b82 0xb7e16f889c9b7b 0x248c292821f1539 0x37ae6e085190d5e)) (q (w 0x34e42f284690c6d 0x18de302823d04b6 0x146435785251539 0x24344ea4df99b82) (w 0x381600b81d3032e 0x1fbc4c3861716e1 0x381416782ed0ca6 0x37ac6fc8347043a))) (q (q (w 0x37042dd85bd1246 0x185c54d8ce29bd7 0x1f6c49f863d08e6 0x185c3f887f70f6e) (w 0x338e2de80170ca2 0x16ea6fcc5bb09e6 0x8740e94ce399c6 0x37ac44e4e05843e)) (q (w 0x37ac5db8df89bd7 0x13943a988949bf3 0x226444d85eb19c6 0x37e42dd8deb0166) (w 0x2ecc5f14753913a 0x1ee448881d29767 0x26d440a819704a6 0x24462f58b7d0d8e))))) (q (q (q (q (w 0x2f8e2918d590cfd 0x26fa671c96f0019 0x239c01b4deb83e6 0x1f143b1838c91cf) (w 0x18c5438c71134a 0x275c410889305c2 0x1fdc3f7893f130e 0x214c32887f10e62)) (q (w 0x37042dd83dd0a3e 0xb7e44e875305be 0x16a21c6c48d1765 0x24223a9c5ab0306) (w 0x30345144bb38a4a 0x1ee43c4872b19ae 0x26d440a822b04b2 0x30362f586c714d2))) (q (q (w 0x22825dacbb50795 0x17e418642df85be 0x18e409488fc9bf3 0x53461241298c36) (w 0x16cc115863e829b 0x8ae49f87db0c36 0xffa710c0690019 0x26b46d14e2989f6)) (q (w 0x38b62bb86969b47 0x2cba71ac5a10019 0x9c6a64e3d8536 0x3c457b89be9c93) (w 0x19c671d867095ef 0xdc40804e63913e 0x144c1f787bc8203 0x39b62bb813f0276)))) (q (q (q (w 0x27d273bc3750d31 0x27d44514e7994ca 0x20f442a4e7b9166 0x1d9a41ec8a3114a) (w 0x9fc6a147678a1e 0x222469188749d03 0x348e45c88c50ca2 0x328613683351941)) (q (w 0x201a6f2c4211bc9 0x10e42894ca99952 0xdcc672800c9d1f 0x1f8624687e09d23) (w 0x3a5e3e78b7b1135 0x1a7a517ca2f1719 0xf3c52b4e998276 0x295e1f78e451a1a))) (q (q (w 0x343628e852109ae 0x169a74dc6350d3d 0x82431f45a780c6 0x278274ec5fb14b6) (w 0x4fc0694e9f935a 0x9dc0e24ea1826a 0x1a7a751c037012a 0x23ec44f4ea59646)) (q (w 0x255c3df80369d4f 0x250a754c24f1cda 0x3ab61e48eab878e 0x1a6a757c24f1b09) (w 0x9f447c4ea99d52 0x47cc7ff0c9a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9297996781647626756220),(2,224854557343762),(10,1144037462735388731),(18,224855228514332),(23,222656339492894),(29,900812290961055784),(31,1416247060134547859695029877244886668787646494),(34,589434359556566214159681816629811368706070),(43,14698586236),(45,119860459299015),(51,1153058408100200601),(61,534854176828936405283429826696),(64,8539208912552276859758279515250713),(71,119861129764959),(72,544969643463688233),(85,117659959255191),(87,12986944728734103691285),(89,15704514671),(91,129758010237125),(103,954863187835650087),(109,579420623296442750393907920954),(110,27505866598602031528951835),(112,4612181473216781000734),(113,69293757475227655951591546809313935381),(114,1013431976378949785),(128,77077802709064273244840082),(130,871539107576350050454855843870),(132,1613949),(137,828761849185181853),(139,8080516175283046555797),(145,27717001310),(148,14463832681887333883982),(149,8191340770308690239662),(152,616558220159672806966648078482),(153,67707815720607179921850504),(166,7140254960792178694737978114408472),(167,25301082206),(171,554662427010529426012456075414),(175,842274297536159913),(178,15975105570906134839331),(183,855787295844130979),(188,99140182313624897839464502),(189,487343506080382692734945417187550313021458),(193,3136257270044453732370),(198,9187325324955051434147),(204,196819963682851),(205,196821104582697),(220,7010591510958326407315),(226,8597038522895112151190),(228,65289669010055928265121957),(231,101716705083529),(234,8560118005444689322021),(236,8560118008201522495624),(243,6369414459848786694579663816376346),(245,7010609527555859275949),(251,8781713157804248031390),(254,71335294344902343740719266),(256,579423646053695622637024895026),(258,1342104578082299938),(261,1004406083547447455),(262,1585336894333050960),(276,8707921672961711906989),(277,28522151983),(278,210015244132399),(281,846777347407683748),(282,13624737989),(284,9408839380075791401135),(286,1450155),(287,71333560112249941819424930),(299,1540282755446382662),(328,76473266012285061865775258),(332,8265046638372344741912),(340,6789217068525815144596),(347,819742003801809045),(350,15975159621799385546774),(351,11437553315291882373142),(362,11437526295343385714710),(364,100066833408057),(365,100065759666233),(367,139654621634779),(370,208915598319661),(382,9150544428997608276117),(388,229254013558834),(390,102761830956046969106432034),(391,8265105217605241397306),(392,1008922878185996369),(408,1715923141182242890),(412,4685968442363786805298),(413,77076917067184301919101074),(414,11437553315291949621270),(415,4575134837390646280220),(423,112712626946228),(424,138551150198964),(425,14228742341),(429,52174369245524134358627785200623632402),(430,67707742059755866119766074),(431,7822239212209657339963),(432,210015244214319),(434,2877975834164675854366),(435,562981842949939241),(436,111225824470493449666609198),(445,139650796044470),(446,1121514519010992287),(450,1040509),(452,67707815720608279433494664),(454,38387453479846891831648309),(455,15827675751098868072515),(464,210472778962622732014591377426),(466,4612122919273658540085),(477,824258248618221716),(478,228714123804872),(479,164381417816082),(500,17047494875),(501,8191313682730496466985),(502,5192928278383094172751744109854902),(503,1049460773398061206),(506,13208832627163129561174),(507,139650191056955),(537,195720251088969),(538,15034097867),(539,213330758180923),(541,1071985916682657955),(549,196819964010575),(550,572016533485379663),(551,1603328201755893801),(554,7859159754946901352601),(556,67103352950425747769720981),(557,1117021364811366468),(558,9298167941526634266833),(559,70125962651883197200629896),(568,5131974577962498742421677506003090),(570,544985588395606066),(572,9187446923243293974664),(573,579412764798977389192006615194),(574,12101501001654058950681),(579,77379554490087314837536928),(591,206720266993785),(604,1029994525652250587690699112473),(624,1013428126947401881),(645,98967321829435),(651,5111716931693953180404876351537299),(666,138553499271380),(668,17047609578),(681,188022595969103),(687,29017724957496355705962526),(690,138553499222189),(692,7527127368819182772372),(693,123710025162926),(705,1144037465621479638),(707,15772065955),(711,495455338343505990),(714,207265324695632),(723,841892318023941958204748349465),(727,481930243662561321),(736,196826004045911),(738,126038486647562444502089769),(759,15704498285),(760,1153058409375523029),(761,218259165700130),(766,206724830494888),(771,16913375466),(772,563010433809252412),(787,119855291048031),(789,15384967405228433776684),(792,968378385838825619),(793,131405465313438),(795,628950013186051430421720539292),(804,28991701042),(824,1711466822836781115),(833,8080642295315207233683),(838,1121520017173307590),(852,69826169782340),(853,128106796474565),(857,213859441066002),(858,486435494503677972),(859,216058464321554),(860,810733705035440277),(861,218257487577106),(862,9335115480016675889339),(863,222655534088210),(864,7748737179928536990979777939333202),(865,224855362748446),(866,229253677752355),(867,69826169782310),(868,9335038894081582686362),(869,3514709),(870,12483518615),(871,24093106284),(873,210015244525655),(874,213310356422684),(875,2804125800877313556508),(876,217708402933788),(877,927842139895029918),(878,14056689230934203318292),(879,213860246470686),(880,25503285373),(881,217708537167902),(882,1153060608600088764),(883,28454830130),(884,112163609436357),(885,28253503538),(886,855785096552505507),(887,3186967),(888,1558297154224300058),(889,16980287578),(890,8228220752604895420566),(891,3514649),(892,2793753),(893,155585995964444),(894,855787295844245658),(895,7969822188495894118536),(896,15705006227),(897,28723265586),(898,3514711),(899,69825297244233),(900,1531270608053706825),(901,3514715),(903,3219749),(904,22971509232241996432949276),(908,2941225),(910,118761551593493),(911,3481897),(912,8080529691030267969683),(913,3186987),(914,1121515618656936135),(920,3416373),(921,3449141),(922,100065961246871),(923,195720250826793),(924,3547445),(925,3383607),(927,3449143),(930,3547447),(931,58829375586354),(932,3383611),(933,3416379),(934,9187334333254019203238),(935,77077212341207866380173498),(936,26297272793359132167413785),(937,13134568215973757943826),(938,6936804533563641110676),(939,75262569062031781549850772),(940,3383643),(941,3416411),(943,3318085),(947,8228234262303594733746),(949,3449161),(950,3481929),(951,3210116318779153088562),(952,3187019),(953,3219787),(955,3318091),(957,8043627195683594125458),(960,27985068082),(961,1071985919098699949),(963,66526158405705),(964,3449173),(966,103366736655276494440292377),(967,117658147291287),(968,3383639),(970,3449175),(972,1058466322244468931),(974,13020618931),(975,6789217068525479542932),(977,481930244065255465),(978,231454580334665),(979,8781708649257959645397),(984,3514721),(985,4612167936026868097065),(987,3416421),(988,3449189),(989,1153058409375244441),(990,999917328400973974),(991,631421661544606689548570247354),(992,1616860992884187209),(994,25636626526),(995,25703596102),(998,3383659),(999,3416427),(1000,3481963),(1001,9298230999067840258243),(1002,197369720045648),(1005,3481969),(1006,11437373172956055117849),(1008,1860034480564559927),(1009,37782916629923850497703956),(1010,140201558532279),(1011,15168086163),(1012,118761551593629),(1013,76170591758970140204040388),(1014,71032361864182091096711346),(1017,66526963810377),(1018,15772442770),(1022,71939757218683061540380835),(1023,103366442524835),(1025,470473738778318059279697674278),(1026,128657893744736),(1030,59379131383858),(1031,21103725738328001154615532859653767208),(1032,65289853509024612403929224),(1047,1153061707239121071),(1048,623992509856386397894800801886),(1052,6863008542919500447797),(1054,124829487036547094222012475),(1060,111232391520391989704376360),(1072,129205636866194),(1093,12765570287405265018909),(1110,8633977016248921997384),(1128,98966449619093),(1130,1459212463790161989),(1132,229254282010674),(1139,584378731273458015423000101022),(1141,98964167139383),(1142,100067638714425),(1143,972894630655205529),(1144,972895730301067417),(1145,65288746528717261354745992),(1146,1071986469458452675),(1147,66525956866098),(1148,559615094083473163007332647093),(1149,1024121),(1150,215509513912350),(1151,2877989338365145890834),(1152,2877989343313283760146),(1153,8670956121172873871555),(1154,1008922878186094661),(1155,1720444884026351671),(1156,139104127639708),(1157,495455339148927049),(1158,2941049),(1159,2809977),(1160,70728949610458044175310942),(1161,8597196167026361032852),(1162,1148521271623344298),(1163,2804202360970796040210),(1164,855785096552456355),(1165,1062978719374139562),(1166,24025849894),(1167,216059135492124),(1168,2878034374362090684444),(1169,16980336812),(1170,3468379745757912539161),(1171,19949268479188917723349010),(1172,1764723158218520291320311362822164),(1173,1148540515224240286),(1174,140202699612334),(1175,423386199433068564),(1176,11437260579666835947561),(1177,3210116308882340356121),(1178,3481957),(1179,486438793239928882),(1180,25300926532),(1181,1148548761293119647),(1182,186926976639058),(1183,3481959),(1184,2941239),(1185,3210084785883971903511),(1186,1153060608600187068),(1187,66527634686008),(1188,140201558532283),(1189,9334908288042316177562),(1190,131405465510046),(1191,563010433741979690),(1192,71335294173751263377039523),(1193,199018987479082),(1194,131404995608734),(1195,131404995747998),(1196,2711877),(1197,1139515171880214682),(1198,1121518367436087446),(1199,102266796671027),(1200,1148554809278136473),(1201,76170997623372957215072426),(1202,195718774595620),(1203,572025879535648830),(1204,3383655),(1205,1004420374849577106),(1206,1121496924677259414),(1207,15772041379),(1208,968391031363518614),(1209,1540282755446358095),(1210,572015982857044018),(1211,3137879),(1212,1612476688926130255),(1213,8120729636),(1214,66527835914278),(1215,196819963994185),(1216,1148538315932745878),(1217,3088753),(1218,8121073734),(1219,3383679),(1220,572023680512278584),(1221,139102516650165),(1222,1121523865061073065),(1223,3416405),(1224,1144031967324389459),(1225,66526158405700),(1226,76775497467201915446657219),(1227,25692699185069677875593241),(1228,59379332825161),(1229,486435494503718932),(1230,1932090974889607188),(1231,824258248953872534),(1232,986406529182982294),(1233,1148554809278390422),(1234,216059739791394),(1235,15532978199284242858006),(1236,1153058408234655928),(1237,1121523864994226360),(1238,3416445),(1239,1058467972921286810),(1240,1058466323385409690),(1241,1121500773102297238),(1242,572016533485371440),(1243,9187383865151929393302),(1244,23891779620),(1245,586854307718535750471763902618),(1246,1121515067961417897),(1247,986391685037899923),(1248,38387453335714659312222246),(1249,1013430327178879126),(1250,1153058408301519029),(1251,24026603630),(1252,51682885673033),(1253,113262516822174),(1254,69825498693705),(1255,4827755765672994872631162500858019),(1256,14093884482798926389303),(1257,1148521271623344282),(1258,24026013734),(1259,24026013766),(1260,544996035299770424),(1261,1144036913717919911),(1262,4442372647207249162317707989065892),(1263,210015244501071),(1264,3113085),(1265,113263121064133),(1266,2892117),(1267,139102919368898),(1268,71939794188723605458084010),(1269,1558298803491758106),(1270,1585320401457192992),(1271,15237573588926331265050),(1272,7859200287893102149796),(1273,27505239355246035083657239),(1274,196819964059721),(1275,2941285),(1276,855786745484386458),(1277,1058452577610719378),(1278,1153058408301502617),(1279,11585118262331840045098),(1280,1585320401255981088),(1281,69827109306430),(1282,68727597391925),(1283,544982289659494420),(1284,13209003792539359707260),(1285,968391031162069145),(1286,626464763342033320286784798878),(1287,846779546229620893),(1288,14228693186),(1289,819753549076562071),(1290,104576031423285595711430699),(1291,8389599339),(1292,16913350777),(1293,68726725189705),(1294,20871528498),(1295,207263646760980),(1296,25502392427),(1297,27985420395),(1298,1540282755446358089),(1299,195721459048521),(1300,1531270608053510169),(1301,544987237797478473),(1302,15772082339),(1303,51177245432014935405172667345593942041),(1304,7932973754488771240105),(1305,12617964804669589348377),(1306,23891632196),(1307,12986944728737325310021),(1308,614082641722238621718240624804),(1309,195720318197837),(1310,195720251088973),(1311,3136320333084090449948),(1312,196817279442985),(1313,195720318132297),(1314,227054654545973),(1315,1657384043010400304),(1316,1657385143260422217),(1317,1121499673590669476),(1318,1720444883825336407),(1319,28253716548),(1320,196821105074246),(1321,59379131236388),(1322,128655881027746),(1323,2843663555826361063398318401836274910781456540),(1324,544983389372350514),(1325,8121057316),(1326,186922815889428),(1327,1153058409375244457),(1328,66526158331940),(1329,9187302805307043135638),(1330,140754602934383),(1331,8560226109437798056007),(1332,210015244607582),(1333,1585320401255981129),(1334,186922815889476),(1335,11364045560524539576356),(1336,186923084324937),(1337,12617996332616565317657),(1338,8707723493685574607012),(1339,210569899286622),(1340,25502916733),(1341,3468379744108913549337),(1342,15705333907),(1343,27716632626),(1344,196819963797539),(1345,65289927183393321821347976),(1346,544982289659396116),(1347,544982289659371545),(1348,206716306645045),(1349,3449191),(1350,3137895),(1351,3137847),(1352,495441042678890537),(1353,193520556818505),(1354,196819963797545),(1355,1121523864994128056),(1356,197368176353348),(1357,195728707903685),(1358,1153060608599883932),(1359,230905965559902),(1360,1153058407294771353),(1361,1153058408234393753),(1362,72241988714110318246510746),(1363,195720317935657),(1364,15704744083),(1365,959377234703327385),(1366,959370086870974611),(1367,15168102547),(1368,24025849926),(1369,11363464596172608782377),(1370,117661570228421),(1371,1531273906789720089),(1372,8523817054),(1373,7933027799882651680919),(1374,572025879535648862),(1375,25703718972),(1376,139101912670389),(1377,3121511),(1378,2892119),(1379,208915598368821),(1380,1720503715550118015),(1381,71335294326897291684176051),(1382,3210053249690054672402),(1383,1603400228895096940),(1384,70730351788226115544768659),(1385,4685896365526550503446),(1386,15168102581),(1387,2877899259225504448536),(1388,495447641896403014),(1389,481936843014291529),(1390,1540278906820042774),(1391,23891632164),(1392,69826371108934),(1393,69825297170494),(1394,13423386818),(1395,197370860806231),(1396,855787295843999891),(1397,1477234009796321350),(1398,837767947586076827),(1399,70730351788226115544473747),(1400,7859159753297432559769),(1401,24026931270),(1402,9187437918794227794073),(1403,71032767724088454567911571),(1404,188574767890526),(1405,1024036),(1406,15168135351),(1407,195720317935661),(1408,68726859595856),(1409,855786745819873430),(1410,24026341446),(1411,1148557009912447198),(1412,23891124260),(1413,436896998315671625),(1414,123160268906652),(1415,23576045938027306682605586),(1416,9408974521053384278238),(1417,423386199232135218),(1418,60480387858500),(1419,131407344656581),(1420,3984766966688788135977),(1421,495443793270087730),(1422,4058675554468558757941),(1423,999917328065355935),(1424,9445881501855595815086),(1425,1148531167496429726),(1426,140202699579566),(1427,13422469189),(1428,4300326452619072284963998948040850),(1429,1657393389530521673),(1430,1144036913717919918),(1431,15772180658),(1432,8597155634079153176713),(1433,16980385964),(1434,16980287660),(1435,1076469725167837367),(1436,69826370912318),(1437,15906717853),(1438,1720475121737383995),(1439,563010433809088560),(1440,981901272838471763),(1441,8670987641972017627331),(1442,7969898772228406386757),(1443,6789194545579271716903),(1444,1148548761561784510),(1445,8191327264457543295155),(1446,1139515171880214698),(1447,1058450378654703779),(1448,69827109331035),(1449,8670825501939333439642),(1450,9445854480257496055977),(1451,196819762733129),(1452,8670825501939333480623),(1453,93091900048575593386844185),(1454,1720444883153936415),(1455,1531271707766464541),(1456,1153061707440644286),(1457,1148554809278423230),(1458,860289795624386715),(1459,9335110951675620638893),(1460,67103315993896003271114898),(1461,9408897943914786971846),(1462,1135030265628303540),(1463,1144037465621446831),(1464,1720477324451766382),(1465,139654017433759),(1466,1144045712025837786),(1467,3136257265096450080786),(1468,111229809489688655219753066),(1469,199018853261386),(1470,210022425419870),(1471,1720475121737252923),(1472,100064081469499),(1473,1720477324451766366),(1474,122609909424322),(1475,1004420376862851223),(1476,1004422574141300882),(1477,12617996332615760011289),(1478,3579033167161190498332),(1479,8375794705192021311634),(1480,8560293671679284551816),(1481,8781713157803979694253),(1482,11437260581316170539046),(1483,1144037465285902431),(1484,981902375034560607),(1485,25636626494),(1486,98967321780281),(1487,1540282755714834454),(1488,12544177830023951458341),(1489,193527469056094),(1490,25703366706),(1491,25300713522),(1492,1121515067961442473),(1493,436900846740611145),(1494,8265123247402617921620),(1495,8043744285420178628660),(1496,186922681647181),(1497,139104127639771),(1498,25994783138088236209160210),(1499,1917037),(1500,4685896378171135549490),(1501,1153058409375260825),(1502,1270046982970499095),(1503,8539926913543231715856161733820469),(1504,22884794418),(1505,3210102802481504731161),(1506,1153058407294894233),(1507,1153058407294886041),(1508,1153058408301404313),(1509,1153058408234295449),(1510,25390246315180194898550802),(1511,968391031027835033),(1512,1153058408301519001),(1513,1153058408100192409),(1514,25692736060538478311809058),(1515,32038969397195177791340562),(1516,1585320400517308441),(1517,210561980129335),(1518,193524851810398),(1519,1022421581367271574),(1520,38386272807148185243189276),(1521,1153060608667246779),(1522,999917328266371222),(1523,222854595620511116751668420626),(1524,1148557009174143198),(1525,188572754493513),(1526,1008926177527169213),(1527,7933005284633897877655),(1528,27506124907062259125338139),(1529,4685954926615290355753),(1530,7932955736791659724953),(1531,15906349228),(1532,6936818042713390014618),(1533,481930243796779049),(1534,229254281846834),(1535,999917878961954969),(1536,999917329071923353),(1537,126038486647562444502089764),(1538,1153060607123488874),(1539,229262402215986),(1540,12617964804669790674969),(1541,186922681409555),(1542,314469112212532002120534392857),(1543,231453305249842),(1544,8670956106328527200403),(1545,1153061707037786271),(1546,67103389843930940840624278),(1547,136343267483689),(1548,202317522280525),(1549,12101424440460393652249),(1550,12617996332616565317663),(1551,13245014476742516326422),(1552,11363577187812761837597),(1553,6198790603742216781847),(1554,1540282755446382614),(1555,1071986469458256035),(1556,12175256455500821782597),(1557,75264192528649149941842056),(1558,1153058408234410008),(1559,824258248618221589),(1560,9408897926320587399322),(1561,75263712913305982071062686),(1562,1153058408234410137),(1563,12175278980096028401733),(1564,12618144956902162472982),(1565,1144045709810909342),(1566,6896318872423626617281830531121182),(1567,196819964125263),(1568,229256563482677),(1569,8670825501388973662362),(1570,1121518367435841689),(1571,1657385142522028080),(1572,8265105225301822791752),(1573,186923084324884),(1574,68726725165106),(1575,1139513522209980564),(1576,131402915176610),(1577,562995037357908018),(1578,105014636109986),(1579,1540282755445858323),(1580,1148548761762881719),(1581,1148547112294277310),(1582,106663500800151),(1583,1540284404982276118),(1584,1720444882751512638),(1585,1540300897656692758),(1586,8560194582591139020881),(1587,210015244607550),(1588,9408807852129016660127),(1589,1540284404982276166),(1590,1540284404982276169),(1591,102266259726501),(1592,1387139475112747028),(1593,13624737991),(1594,8120844338),(1595,1720444884026613847),(1596,130305551278274),(1597,104466155389085),(1598,5192928272639405108857964843958418),(1599,128654940954676),(1600,3468379744109651746869),(1601,8043739782374401204373),(1602,3137883),(1603,70125372288515545213763736),(1604,136901614280841),(1605,11476992165),(1606,13020651699),(1607,8744675526429528965284),(1608,112162871140533),(1609,918837140670292132),(1610,6789226075724734283926),(1611,199018987479114),(1612,1153058409375260841),(1613,8781713157804785254599),(1614,15168135349),(1615,15167840403),(1616,4612172439626428358697),(1617,124808261599429),(1618,495455339148910665),(1619,124808798503109),(1620,25569378374),(1621,1024068),(1622,8707921669111273504914),(1623,60480320749636),(1624,124808932737223),(1625,124808395817159),(1626,1585320401456848921),(1627,64079857665652720261169304),(1628,8121049124),(1629,3984879570974465761305),(1630,1121523865061089433),(1631,671102870636609592),(1632,115465033918152339079446559),(1633,1148554810150887646),(1634,959373384130699413),(1635,1896067126008651798),(1636,213312571277340),(1637,1121500773102297254),(1638,4685968442362444570665),(1639,878300893853974677),(1640,27985281092),(1641,11073953900),(1642,23019012146),(1643,195720317820963),(1644,8389304393),(1645,64079857656643871671869592),(1646,15238762551872810606626),(1647,7859159751647963676825),(1648,911156513490054025686959767580),(1649,129205636841618),(1650,9298158932676165722259),(1651,4612172441275964235802),(1652,7859128224800700661913),(1653,37782916625420250870333460),(1654,810737553594581141),(1655,968374537346662553),(1656,1148520721666203814),(1657,1585336894333083728),(1658,229253677801527),(1659,1153061707239186583),(1660,70124745022643199228035208),(1661,70125667485961969869537416),(1662,131407344681151),(1663,1153061708111470767),(1664,1153061708111790287),(1665,1153061708111732943),(1666,5050790465048302566615113711018138),(1667,1135011022027194517),(1668,7010591510958326538409),(1669,9298167941526634266821),(1670,42373889026438609710306169041907687610),(1671,71032620136622868194091179),(1672,8191340768108593004690),(1673,860289795624386711),(1674,117656133476402),(1675,117661972275250),(1676,128656686538946),(1677,106664641708181),(1678,59379467067465),(1679,495455338477723716),(1680,495455338477822025),(1681,70730056608784742207135850),(1682,614085967338297850455674658953),(1683,999917878962151625),(1684,963877533245440151),(1685,76170997591842810142089363),(1686,9445872505651323117724),(1687,1153060608600137909),(1688,860289794953273506),(1689,71939794188730202729169068),(1690,69825297104934),(1691,15101239468),(1692,9335124487216131555484),(1693,1067454278904684692),(1694,138551150198956),(1695,76169300342752198125830292),(1696,623986161962743694821850030228),(1697,633902376736029476273035395222),(1698,68726658080841),(1699,1148540515224502446),(1700,77380587426671405947003028),(1701,76472491149944878255120537),(1702,14698586284),(1703,13135468919956313620525),(1704,3136320334184340316190),(1705,67405695085800446538219703),(1706,5131989433243117727418520215707794),(1707,139102516650171),(1708,139101912670395),(1709,65289669010057028514939032),(1710,1153060608667197621),(1711,1121513418693992617),(1712,1148557008301646014),(1713,1121518367436087494),(1714,136901614297225),(1715,1153058405952585881),(1716,1148536115768443030),(1717,9408668240540568248486),(1718,64079267288767121828520082),(1719,855784546662473897),(1720,9408839389971127525534),(1721,9408974521052444737726),(1722,8707921669112951423148),(1723,999917328065290387),(1724,113262516986039),(1725,9408807858725817925782),(1726,1148557009174143183),(1727,7010591510958125162646),(1728,631416825582943192566702874774),(1729,7969952814327376576658),(1730,1148531167496429742),(1731,7010587004609718722710),(1732,999917329072120009),(1733,71333560148283137287602345),(1734,9445881514499979534494),(1735,579423343010606505986220114079),(1736,138552827437142),(1737,70125519893996081396629640),(1738,999917328065093779),(1739,1022418282630906004),(1740,138552693219412),(1741,1531343734435389508),(1742,842270998262964375),(1743,9150639002940380577844),(1744,1062978718233108643),(1745,27986460780),(1746,11946746019),(1747,106663500767381),(1748,138552223965370),(1749,76776087758507574677799036),(1750,76773504971112083230793786),(1751,8080633273822100234409),(1752,9372081019710214209631),(1753,76169042061304768508756026),(1754,9187325324955051434148),(1755,572015982856822825),(1756,824258248953856148),(1757,122608969900226),(1758,524943402959740189905207394456),(1759,227064855650366),(1760,2081020),(1761,1049460773398061253),(1762,963886880972759098),(1763,13208922716750011072564),(1764,8744743096367059476628),(1765,102265185853589),(1766,9371954898027645567101),(1767,139651869827258),(1768,12214296627),(1769,7969961822627082551445),(1770,1062978719843868847),(1771,76170960720871012262994044),(1772,206720401080441),(1773,16913350765),(1774,1144037463138140328),(1775,9372081033454781399224),(1776,99517749035165),(1777,9482747978299647369379),(1778,8781708649257691160783),(1779,8191340768108592988311),(1780,66196658585715877078278297),(1781,8670956106328527184019),(1782,9372081025208444158152),(1783,136351657132089),(1784,196819762470953),(1785,2064511),(1786,986394983572717723),(1787,1135035757481656431),(1788,102762716440294903811244066),(1789,968380584794800279),(1790,959373385405841557),(1791,968387732694122642),(1792,8191327264457945964706),(1793,828762948898160788),(1794,6973698017312745242760),(1795,932350138709885086),(1796,196828286599368),(1797,579420623739227658557720346708),(1798,13208922722246361153632),(1799,9187478466035421986971),(1800,6936804533563976687785),(1801,197370860888126),(1802,8707921659766834151599),(1803,8707921672961711890605),(1804,918837140468826260),(1805,105015843971218),(1806,8191340768108928778386),(1807,8191340767009819844794),(1808,873797844385079445),(1809,27986460732),(1810,129207784456373),(1811,70730536269184798213791930),(1812,41210611658986027591526183109144019080),(1813,529900603504439915668638515355),(1814,1153061708313092311),(1815,76776087826061569222434997),(1816,13020602547),(1817,1148549312391004318),(1818,129207851303058),(1819,8670969634170376544442),(1820,7158138430403755819156),(1821,98964435607611),(1822,1058453127232397461),(1823,76775497467201915715281070),(1824,113262516879511),(1825,9408902456311715061933),(1826,1148538315999994054),(1827,66527701794872),(1828,14698586269),(1829,9408843900718117511326),(1830,8670992138421866250388),(1831,9408902456310104449197),(1832,15168192699),(1833,1148549312391266462),(1834,1062978719843958959),(1835,614073272288864169763793993876),(1836,226511610380409),(1837,1612417324492259366),(1838,103371053738387420599713874),(1839,103370537094387093325103158),(1840,7969961823726929985686),(1841,1711506408946368571),(1842,102266662002749),(1843,77077101647232625106501822),(1844,208919693000829),(1845,616558219569349973360910762130),(1846,9408888936716001861791),(1847,1058463023441027221),(1848,1121496924677275796),(1849,2064581),(1850,6863008549519456444474),(1851,1153061708312797359),(1852,13209021818483277226057),(1853,13208832643657951461460),(1854,1058450378587398298),(1855,124257834590354),(1856,633902376736029478472394195094),(1857,71938096822548198619160739),(1858,873802793932513434),(1859,71335294344902343807885467),(1860,572017632325853257),(1861,9371999954916922163306),(1862,1540282755446382665),(1863,122060489203866),(1864,631425590553520425547173478559),(1865,122610245099694),(1866,103912238317636),(1867,229263878750282),(1868,1148548761762652315),(1869,9408893441964292685998),(1870,202318260584493),(1871,3416189),(1872,7969853728537095381128),(1873,576942324997284367764408311961),(1874,9408911456362802110622),(1875,2064505),(1876,633902377953708261365071405242),(1877,3210084788632750972951),(1878,391852203935326231),(1879,1148549310444986551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da758c3d11c89 0x38c401b8097009e 0xfbc32684b30fd2 0x1efa03bc90309ae) (w 0x88c15547bf88da 0xcc01886349d67 0x27be4f788009d6b 0x338a75bcda9084d)) (q (w 0x240c1f7809f0586 0x6441194ce39b86 0x3aee491867d1d73 0x1fc1ac82b910d1) (w 0x29d275ec3ef1692 0x174c491867d0322 0x9f4026864d0a26 0x2d242c38d13001a))) (q (q (w 0x34bc6e1890307de 0x3b0653a83789d7f 0x38a2761c1910d3e 0xaac152806903a2) (w 0x326c3cc800d04fa 0x309c76180330912 0x19ec33e8191016e 0x34bc16f89230a46)) (q (w 0x99c52c40699d7e 0x309e4498853112a 0x214c44a82670611 0x1a7c671887d1126) (w 0x16ec32887f10a3e 0x3af2184c2df1d4e 0x29644414c9b92be 0x296444a4ce39102)))) (q (q (q (w 0x6242d54e299126 0x326c6138ce29d7b 0x147c184895f1bde 0x16ec32887ef0e76) (w 0x34ba184c2df1d4e 0xc240348c9b9d76 0xb7c753851f0b76 0x175c6f381c480d3)) (q (w 0xf043cc41c58c96 0x714326879d0b62 0x181405b85250c1e 0x24fc16f86911246) (w 0x71675386510fee 0x18fa184c9030019 0x224c42988210b4e 0x274184895104a6))) (q (q (w 0x2dc1f78037012e 0x1f6c3f88731131e 0x21f461386530fee 0x19f40e2895f1bde) (w 0x18bc316860f0b76 0x181428f82df00d2 0x1a6a0e2cea71246 0x37bc71445a79b0a)) (q (w 0x71475485a712be 0xb7c034862f0c5a 0xda0e2cea70a3e 0xc261f78309013a) (w 0x9b41558cbf10d9 0x169e71482630c8e 0x9f40e9823d1959 0xb3c16d82a5002e))))) (q (q (q (q (w 0x6cc43e83090b4e 0x3aec1a581910b0e 0x181405b81c51a5e 0x16ec753851f1246) (w 0xb7c034862f0c5a 0x7166d0800c80d3 0x16f4753851900d1 0x8f63088c9680d3)) (q (w 0x19443f887cf1136 0x3cc28989038812 0x14943ce864d14fa 0x32b60348ea70066) (w 0x2420e80f30a25 0x2e8465c441d8066 0x22244288883197f 0x1fc44c78c271102))) (q (q (w 0x32fc44a48518ca6 0x224c44d8853184f 0x2d24428845a997f 0x10746568def06f2) (w 0x147c03482df0066 0x1a7a428cea70a4a 0x39b45a44cad86ee 0x338c65f845a99c7)) (q (w 0x37bc32987f1131e 0xb7c4288037195a 0x2146753851f00d2 0x28a656c3750d3d) (w 0xfbc52b84e515de 0x215c52c885894af 0x224c613889a94b3 0x116c52cca5915df)))) (q (q (q (w 0x194c3f8898f14ae 0xc4656895f1bde 0x16ec16f8851006a 0x1494291851f00d2) (w 0xcc70348519d4e 0x116c6f78a58984f 0x257c32887f1131e 0x338c33d8ec094b3)) (q (w 0x32fe49186971692 0x30f44a1854d097d 0x2a04115891d12f2 0x37142f583a70c22) (w 0x220444488671106 0x24fc3f8898f110e 0x19443f787910fee 0x8f469145a78b4e))) (q (q (w 0x1a7c70d85130812 0x169c16782a504fa 0x116c32887f10f9e 0x147c03482df197e) (w 0xd2c0c882330406 0x21442de8ea71246 0x5dc65c889a847b 0x18d41248243044a)) (q (w 0x3aa43df867b0cfa 0x263c57748519246 0x1c32577c6510fe2 0x17ac0ae8ebd19ba) (w 0x215c2d983a71972 0x1fbc43e889b15de 0x1fdc49f87f10f6e 0xd2c75c470d8ca2)))))) (q (q (q (q (q (w 0x80c428845b0e1a 0x3a9c16f851f1246 0x183c2de81b500d2 0x1efc52b470d847a) (w 0x18cc12181d290a3 0x5c32588f90c6a 0x169c16782db054a 0xe7c52c834b0322)) (q (w 0x1494101885108b6 0xb7c28f89230a46 0x3ad42de85bb1d4e 0x1a63868069047a) (w 0x144a11ec469084d 0x1464034434b9b96 0x144a034c89d1d4e 0x1efc67e445b8d9a))) (q (q (w 0xd2e1a584b28b4f 0x169e34b85a70d35 0x68c4a1804511f9 0x16c42d98a810792) (w 0x203449f83af074e 0x9b424686e70c92 0x1c3654585c08d9b 0x214645c8621117d)) (q (w 0x132c47ccc7308b5 0x296626f89c314af 0x28a1afc35f1101 0x351444d4aef8012) (w 0x311465b4c3d9122 0x22b662488ac997f 0x1e9640a87a51129 0x23e64ae88f91ac5)))) (q (q (q (w 0x33764fa8a230f85 0x193464a85a11b4d 0xbac2c382771ce2 0x295e52b84cc99c7) (w 0x27f215fc19d057d 0x9b45e14d2389ea 0x2f4627a8bd09787 0x351637588071cd1)) (q (w 0x20c16b82bd0f35 0x15470142bd9466 0x26e452e879b82ee 0x278440387b90f12) (w 0x379e67180689467 0x379c703cdd11a2d 0x28cc4494de790fa 0x229466c88b29c53))) (q (q (w 0x3af47148e069d7b 0xeb41ae4e2985ea 0x16e4714888110fe 0x2252714c0691bce) (w 0x381c17588931466 0x47c2c94a3380d2 0x1e543d884bf1d7b 0x19bc2a688071016)) (q (w 0x3714443861101c2 0x28cc44488831102 0x38644f8e291bb6 0x23242468b0b115d) (w 0xe144504a3391b6 0xeb468f88949b8b 0x21fa714c8910bee 0x224a75fc8831a42))))) (q (q (q (q (w 0x1a9434b860f1c52 0x1a46f385b91b8a 0x389c3264de781c2 0x33f42348c2704ee) (w 0x1a45b186a50d2e 0x3b0627889c49c4f 0x3846f38e271b89 0xeb454c89f481c3)) (q (w 0x386070889e9533 0x98410d821d0555 0x175c2ee837b04a2 0x116c18481b11b4e) (w 0x370c67185870c9a 0xf3c1e88b4b07de 0x16fc03484e30996 0x70c6e58db88363))) (q (q (w 0xf544b685130066 0x346bb809f18e6 0x16e413b864d0b42 0x22c210dc0690b0e) (w 0x1e7a184c8bf075a 0x3adc6f14db99b4e 0x193432e8db90b46 0x116c1e883cf19ee)) (q (w 0x138c1f784cb1696 0x25326f3c0690b7e 0x169c34b8e6d1a06 0x295c32d894d8d36) (w 0x1a46f385b91c4f 0x39b60708dc51bcf 0x21e265fc2eb197d 0x16ac0bb8cbf057e)))) (q (q (q (w 0x1f0c3e587b70e8a 0x132c03f83c10b62 0x6c427183ef1bb6 0x223403485bf1096) (w 0x3846f388e90c2e 0x9b440742bf9cda 0x86c52c887911b6 0x23a430b888d0516)) (q (w 0x16e445781b51bce 0x1a346eb421b80d2 0x86c6ed858f0782 0x185c15f85b9115e) (w 0x379c73688e9117a 0x2472070c06901c2 0x26cc0cb83591c26 0x67415e421b92da))) (q (q (w 0x169a15ec3c5091a 0xafe0348a570cb6 0x1b46a681911c05 0x161c6718b2f001a) (w 0x33722c7c27705d6 0xe1445888cb0c22 0x136471747cb9d16 0x36aa3e5c7cb101f)) (q (w 0x163c28a87cb101e 0x163c2758e2e8b1f 0x18b46c2458f8a2a 0x1f2e34d869719fe) (w 0x1f2c32d8dfd0965 0x338c59785b915ca 0x26ca407c2770b0e 0x10741cd87e508b6))))))) (q (q (q (q (q (q (w 0x292446c2770c9a 0x1d34701837700e6 0x16940b8816b12da 0x203c53e8e49111a) (w 0x3842c78de70c9a 0x163e13b806905d6 0x1d36059861111c5 0x203e2d88ac313c1)) (q (w 0x1a7c1e0860f113e 0x1b40068e370f32 0x29662c384eb0966 0x88c1108aad0019) (w 0x2dc1db83b30c1a 0x104252cc58714b2 0xe1c22888d512b2 0x2ac45bd86111832))) (q (q (w 0x1f44706889b1956 0x201c4048a8b0fb6 0xe1e6ed889f0cea 0x386c5768eb50d3d) (w 0x32c41cb864d0a26 0x1f4620e848907fe 0x1a6c34b8c2719f9 0x1f440068de3155b)) (q (w 0x14740368387065e 0x145455584b30032 0x296430380b71c92 0xf742758dc11bce) (w 0x128403485010b7e 0xf621c3c58f01c2 0x35323e8c799083a 0x1b613e806d0552)))) (q (q (q (w 0xbd472487d110c2 0x9f603485b911f2 0xed430684b11a75 0x9f4154cae5016e) (w 0x9f603482f50b72 0x22c4465874d19b9 0x22b466e8d9090c3 0x3a2c6d588610166)) (q (w 0x9f428a88f910c3 0x1a41c385b901c2 0x1b43e8800c84fb 0xbd46f385b91c92) (w 0x3812456c0690b0e 0x9ec3ff864d02e2 0x6cc01880f294b3 0x38441cd8e050a26))) (q (q (w 0xef2555ca590c9a 0x192c1ce84091d2e 0x3420e83d91556 0x196c477801b14b2) (w 0x39246f38d4d155a 0xaa44568ddb00da 0x9f403485b905ea 0x1b6070858f070e)) (q (w 0x386545870d07e9 0x9f611f8e150599 0x1832154c5f71941 0x2a644644387888e) (w 0x2dca1fac8bd115e 0x1e0c02880f30066 0xe1400140518a26 0x109c22d40039142))))) (q (q (q (q (w 0x20f2079c3d1079e 0x201c40087b9144e 0x214a2c7c5f70ce2 0x1234375860d84ce) (w 0x17dc3388807112a 0x1e0e449887d0e1b 0x340c6c2483d913e 0x295c32d869b19fe)) (q (w 0x1bb215fc069057e 0xdc006865d06ea 0x132c1e883cf19ee 0xfbc271809f0142) (w 0x3afa15fc069057e 0x183c44985f70b1e 0x20d21fac60f07ea 0x26e42d98267036e))) (q (q (w 0x201c3dc8a8b0dd6 0x38ec2fb8671167e 0x20f2456c895091a 0x20f66e0806d057e) (w 0x224a513c60f1985 0x289c68f458f8b1e 0x220443f83ad06ba 0x1b42fb858f1106)) (q (w 0x2a621aecdc100d2 0x232451986a514ca 0x1a41ae88bd115e 0x3284436435d9b82) (w 0x1c344408857107e 0x1a42dc8e750bee 0x1b441e835d113e 0x163e713806886bb)))) (q (q (q (w 0x1ee4386caa71075 0x17dc513c671100e 0x2aae44f88531cea 0x20f41ae858f0b72) (w 0xd7603680691b82 0x275c573851511b5 0x22bc47488c9078a 0x2d1a41ec35d1b8a)) (q (w 0xf9412985b5001e 0x215423f8a47078a 0x2a2c3b585f710ba 0x26e40bb88090fb6) (w 0x2242561c8070f72 0x6942da8ae7878a 0x125c24c86b70e2a 0x2b0c133817f0dd6))) (q (q (w 0x1ee4545822b1372 0x6d433888071012 0x10841a547158bee 0xdd41bb80371c3e) (w 0x1a5c34f88890cb6 0x27d21a5c60f0c22 0x221c23f834b0faa 0x17dc28a871510fe)) (q (w 0x26ba1a5c2ef055e 0xddc25980371b96 0x1a5c34f865b06ea 0x2cac31e88c50c1e) (w 0x20243dc87db1536 0x230c338847f100e 0x1b41a58883114a 0xd7441e85150b7e)))))) (q (q (q (q (q (w 0x2f5a1a5c5f700d2 0x2b0c4ff817f030e 0x1a5c34f865d06b2 0x20043a4860f0c22) (w 0x170440387b91372 0x1bac11584970932 0x19c440388091516 0x21f44af85f70a2a)) (q (w 0x16fc036834b112a 0x227c034835d107a 0x10c425b83a48697 0x1d840d283b10b6a) (w 0x126435f80050e2e 0x5fc3758845092e 0x16a44298267154e 0x1ee4545822b1372))) (q (q (w 0x19c444a88071012 0x17dc2dc83dd0942 0x145443e8069055e 0x696036835d0696) (w 0x69473a8a2710a5 0x1a41a585b90bee 0x20ea0d2c89f00da 0x390c2f48ceb07d6)) (q (w 0x168c44f80771cea 0x369c4298d4d00aa 0x36241e784b31a1a 0x163c4af85b91b86) (w 0x25746b18dc1057e 0xd740d284b509b2 0x217a036c06d00d2 0x217442a8dc70f82)))) (q (q (q (w 0x696025807880ef 0x185c5c0854b1999 0x228444a88691076 0xd2e43e8899057f) (w 0x6c469786a719c6 0x20520d8c06900da 0x208456485eb0102 0x2254449883b1136)) (q (w 0x331a040c87d1142 0x2b2410d881500fe 0x2254449889b0532 0x20405682af1142) (w 0x1a9c76042998b7e 0x5ac1cd8db886bb 0x193465f83ef08b6 0x9dc03482eb0b7e))) (q (q (w 0x1b42df835d0532 0xa9214cc1b100d2 0x6961108d3b034a 0xe5c2328523084d) (w 0xfbc271845b0996 0x6c414c85190696 0x6c6034806d0b7e 0x1494491819108e1)) (q (w 0x196c6978a7d0a46 0x16e40368a570c9a 0x226214cc27700d2 0x185c44888951d12) (w 0x6c464d806c8737 0x22fc65288dc87d7 0x3a2c2f5839b1162 0xa641f585190e9a))))) (q (q (q (q (w 0x1a40d885b900da 0x139c5608dbc8533 0x295c29185251246 0x1a417a85b900da) (w 0x9b45ea86ea87d7 0x5e42d4820f02ba 0x1dac3dc83ad12ca 0x21ac7568c2482f3)) (q (w 0x16cc0bc8c49114a 0x1e545458e7b0b62 0x5e630b8b3d102a 0x220c43f8e89110d) (w 0xa2c450861702f2 0x16e41f58179836a 0x1a428c82990362 0x2f0425241b180da))) (q (q (w 0x1b428c8ddc841f 0x2a6446142998362 0x11fc3b743eb9152 0x22fc46e8267075a) (w 0x223c43288cb1162 0x16e40d883ef8736 0x208214cc0690532 0x263c255885300c6)) (q (w 0x38140cb89d50f86 0xeb465285e90cfe 0x226400d88910c2e 0x3772238c8a11126) (w 0x139c23844ab8362 0x295c49186610cb6 0x1a414c84ab0b72 0x1b428c81b100da)))) (q (q (q (w 0x2df459e830e8363 0x38605980e1102a 0x19fa14cc09f1929 0x148c4918ac10442) (w 0x2ab41758cb6861f 0x1a84697830f1ace 0x11c603680690362 0x2b0423882331559)) (q (w 0x1a846978523061e 0x11c60d8806d00d2 0x8f6004823d0a25 0x38ca20ec41d1421) (w 0x12ae34d8377049e 0x217a11ecaa90479 0x16bc41d45c18bd6 0x8f470e466184ce))) (q (q (w 0x12ac67e84690a46 0x1a458386a10d36 0x2a52255c1b100da 0x6740c281bf0e32) (w 0x3c42988691076 0x12241ed89e707fe 0x2ab430785231c6e 0x16fc754869b184e)) (q (w 0xb3c23884ab160e 0x1b40d886a10cce 0xb444cb41bf80d2 0x20ec4108185091a) (w 0x13dc44a88691126 0x12ac4af81bf10a6 0x2c1c35085bf1d52 0x11c403680690362)))))))) (q (q (q (q (q (q (q (w 0x216468e8854837f 0xeb4107447190ae 0x1c562468b0a8957 0xfac38bc891112a) (w 0x6fc2dc858f1126 0x1a40d88b070c1e 0x147c036851900da 0xbbc6ee406980da)) (q (w 0x6c6246889480db 0x25b4125803306fd 0x35dc04f863107aa 0xa9c08c80790012) (w 0x24f415341bf84ee 0x19a21f5c2630c8e 0x1c66273858f85f2 0xbac33484e3037d))) (q (q (w 0x1240858078837f 0x1d264f78ac68217 0x23723b7c4f70cd1 0x144a3e0c8db070a) (w 0xdc09d813f0f7a 0x336444847bd89c6 0x1a454b8893107b 0x38ec3a847838f06)) (q (w 0x21f442988951042 0x257c68a4751859e 0x1d46449875105e2 0x1bac3f184a31955) (w 0x38ec56388070bee 0x3594429887d12be 0xb3c41e84e3080e 0x342c22e87511126)))) (q (q (q (w 0x34fa251c78300d2 0x191c1f584a700aa 0x1e242518d1704c6 0x1d4644989e1100e) (w 0x1a43a88a971079 0x381c43e47519126 0x1174615883c8f07 0x322403487831a16)) (q (w 0x128c3a882eb1126 0x139c27b8a3288bb 0x117622e889e8947 0x2f0a3a8c2d31041) (w 0x232c419887b078a 0x198a3c1c9911162 0x1a946e2483d80d2 0x1174278883d10af))) (q (q (w 0x1a5c30788ac90bf 0x19ac17c82f70006 0x1a5c3078e288007 0xa335c3850f06) (w 0x1174034866b09ea 0x117442b885f1126 0x19ae17586648007 0x1a433583f50d2d)) (q (w 0x117400188571b8a 0x22fa001c87d10be 0x137c41e43f59b32 0x117442b800308ba) (w 0x1a343528cf68007 0x227a22ec4df099a 0x309c34f40038006 0x101c55a846d0f07))))) (q (q (q (q (w 0xbe43324857880a 0x224415e883a90bf 0x224c44a88691042 0x18c1698928857b) (w 0x19c44d38806915b 0x18bc3de492990fa 0x1a5c2d3869b1a06 0xc3508aac8b4f)) (q (w 0x214c45688208f7b 0x257c44a889310d2 0x224c38b8898915b 0x2a7419788ad09ee) (w 0xd643de85250a32 0x1a8433185a70d36 0x107238bc00300d2 0x13e423184010a4a))) (q (q (w 0x198c2d3851919fa 0x1a43328d651776 0x2c1c38b837712ae 0x1f2c00186a10d36) (w 0x107600186a10e2e 0x107469782eb1559 0xc03486a10cca 0x20cc0318864883b)) (q (w 0x204c3c28b9b094e 0x2254246878114fe 0x257c43e889307ee 0x102464b889a8b4f) (w 0x275c1e08e0f0a26 0x20544098a8b0f9e 0x329238bc0b3167a 0x222443f87bd8bd6)))) (q (q (q (w 0x2cc38b8881110e 0x198c38bc4e31142 0x21fe20e80690b4e 0x22264098b2719a1) (w 0x2cf44488ca5110d 0x138c45080b31112 0x17a4449834b0cc6 0x21fc52f8ac10cfe)) (q (w 0xc291841d00d2 0x264458588b08697 0x377243fc8cb11ba 0x1a41a587bb10be) (w 0x1b4332434b883a 0x1a428c834b0cd6 0x169a036c41d0006 0xc03686a70e2e))) (q (q (w 0x3cc52b434b883a 0x169c1a584cd0996 0x3ce0018523083a 0x22cc45c854b1221) (w 0xfba1a5c1b1116e 0x2054375834b002e 0x377417c895f167a 0xd2e450887d0166)) (q (w 0xd2c1f7c4e70cd1 0x1a40798ddd05f2 0xc03686a7083a 0x22542a58c0c81e7) (w 0x214c44c88211136 0x22421a5c8931142 0x169e44c889b0f7a 0x228405987179126)))))) (q (q (q (q (q (w 0xd2c42fc4e30f77 0x1a40da82ef0cd2 0x1a9c07989230406 0x377420e800300da) (w 0xc03686a7083a 0x21fe43f88be8697 0xbc433484f70736 0x1074034834b188a)) (q (w 0x3cc001806d0d4e 0x13345f784ca81e7 0x153453d434b89c6 0x3aec04046cd8d9a) (w 0x1d342f586cd10f6 0x20cc47188dd1322 0x80c46588bf111e 0x16ca040c6a71246))) (q (q (w 0x21a2366c81d1d56 0x12f423b86cd14e6 0x12342a58c39041a 0x205454587951132) (w 0x83659e88190f62 0x29f403c46cd912a 0xbac13b864d054e 0x2cc366889280f3)) (q (w 0x1a9c040807910fa 0x224203cc67d0a4a 0x275c1e084cb09c6 0x1ee444d84330103) (w 0x224c59e88151516 0x6fc43e88a10166 0x19f420e806900f2 0x1e6079806d0006)))) (q (q (q (w 0x6fe17b876f10fd 0x6fc3b7817901c1 0x2f464a40e185ee 0x19a415282a7031e) (w 0x19f44918ebb04ee 0xfbc07041bf85ee 0x3cc03c82f7037e 0x1b4353841d00d2)) (q (w 0xf04632406d8006 0x133439284d280f3 0x3ce20e88a081c3 0xe320dfc2f70edd) (w 0xe3644c88950a96 0x21f430b889310a6 0x185c10646cd81e6 0x338a106c893112a))) (q (q (w 0x1b4392cd2f1d76 0x83443e476f8006 0x6fc36680f30ede 0x3cc1cd80690d9a) (w 0x342ee8c9e837f 0x19f433d8951044a 0xbec0e781c91246 0xd4c6158d650182)) (q (w 0x198c22d83cf086a 0x138c26684cb0cd2 0xc345ea40c18a32 0x25942d4815d0bf2) (w 0x27544498891075a 0x1ee43c48a8b0dd6 0x257c30b8b3d102a 0x5449181b50406))))) (q (q (q (q (w 0x10740df80c101e6 0xc03680690a32 0x1a1c31588128393 0x185c65285f90bf6) (w 0x19342928050839f 0x1462d084231aea 0x28c2186c1cf10a5 0x17a4028830d06b2)) (q (w 0x224444c8617194a 0x3cc00a889305de 0x146420e81bf0182 0x724001806d00d2) (w 0x6ec01f405190fa 0xf0c1f386430aa2 0xeb423f89651526 0x80c280808113ae))) (q (q (w 0x2054545876b0f72 0x20643d888170fb6 0xfdc4498617167a 0x1c94491889901e6) (w 0x1b428c8051037e 0xe43e8003083a 0x189401fc1a30b65 0x12f42a4841480a3)) (q (w 0x16ca036c705071e 0x762040c61b033e 0x30648c81a906ea 0x314a079c0031139) (w 0x204359419f84ce 0x6ee48f86d511fa 0x30a20dfc22317ed 0x10bc61b41c9885e)))) (q (q (q (w 0xe3e2b1845c861b 0x392a0c6c27b0319 0x18bc080427b8286 0xe6e1748de88203) (w 0x1d3a1e1c26719d5 0xac2b443e78aee 0x107613c89ba882b 0x363a22ec02b1a91)) (q (w 0x9e423d45638062 0xa66141829888f7 0x145a2b4cd5501f1 0x13741f6451781e2) (w 0xd6e136835a87db 0x200a022c9a50089 0xbcc6a546258c96 0x1b362d08e4c8c57))) (q (q (w 0x158a148c6050521 0x1c14c45638286 0x15a600385688533 0x3a8a36acd530995) (w 0x2846b847259ade 0x38e24780e28e9f 0x129a3b7c5fb15fd 0x1dbc48f806580ca)) (q (w 0xf1c58948039762 0x6c40cf4497892e 0x19320cfc87d1126 0x110424441b18502) (w 0x222660587528883 0x3262447ca7b10d1 0x13e433348ad8b72 0x226a488c2ef115a))))))) (q (q (q (q (q (q (w 0x21a44888cff0cc2 0x12344108037124a 0x14fc44f88950d42 0x67c2be857b1126) (w 0x2eac43549a781e6 0x6f431d85b29377 0x1edc38f893f154e 0xd645ca873d0e82)) (q (w 0x67444d862f0d32 0x20ec33082cf030a 0x2f1c550866710d2 0x12345d5889109ee) (w 0x227c44c80370d42 0x18ee30887bc837b 0x15f44d381bd1129 0x224c0cf853f0af6))) (q (q (w 0x185c1c640f381e6 0x4dc4db419f9142 0x16e45c8858b0282 0x67a0dec4f7002e) (w 0x3ce43e889301e6 0x67e4198a7310f5 0x29fc40085f70ce1 0xe36133828b113e)) (q (w 0x14644498895091a 0x3ce44e887d01e6 0x227a330c2ed1afd 0x29e41f547419c0e) (w 0x1e4c4c789ad0f02 0xdd44d9807f097e 0x214c175848d006e 0xc2be857b0a7e)))) (q (q (q (w 0x23821f5c741112a 0x1e5c49f891d19c6 0x26cc0cb807f097e 0x12341ba8d6f1996) (w 0xfac4648863006e 0x15f42bd853f0e82 0x250c48e43eb8006 0x1e4c3e18c250e83)) (q (w 0x1d1c3c084970792 0x2eac4dd88ab04da 0xbd433285b9091a 0x21a43d1889a8f7b) (w 0x214c69787bd1076 0x16e433247bd891a 0x80445489a785ea 0x34bc13688051532))) (q (q (w 0x22543de885d10e6 0x244459187248403 0x32da392c6a10cd6 0x1c941758d67061e) (w 0x15f4350820110a6 0xc1f5853f0af6 0x6f410688a08403 0x224c100885302f2)) (q (w 0xafa0bcc0f30006 0x5e407988930402 0x20ec6f8886882f3 0x5e60bc8898837b) (w 0x2054106c7c51141 0x123429f84bf0f2a 0x2cb442989b300fe 0x2254100800316de))))) (q (q (q (q (w 0x21f4079889302f2 0x5e63c484a681e7 0x2ee2079c0f31139 0x108c4fd420184da) (w 0x109c00581fe857f 0xcac08c8517057e 0x10e45b685650a7a 0xafe01880ef0a26)) (q (w 0x9fc1638d050599 0x109e2b2838687d7 0x1ee43c480650ea5 0x9ac2fb866f100e) (w 0x2254449848d1a2e 0xc842f14517913e 0x144c2b283870e4b 0x15ec62d84210c5a))) (q (q (w 0x244621185e68f7b 0x18bc0fc81010b42 0x4ae211812a8203 0x13dc2c7c5b90b1d) (w 0x15f40958e909377 0x3bc73e89e78062 0xa1c0788c3093df 0xdcc4f741018202)) (q (w 0x214a4ffc03713f7 0x3c05a45178a2e 0x118c3a184010dee 0x255c1ac8cfd0572) (w 0xe7c583869b1d6a 0x18c49286b50a7e 0x208416782650106 0x22b4550866510d2)))) (q (q (q (w 0x224424686a10b72 0x3e44d86111a42 0x31f405aca7d155d 0x65c13f836f178e) (w 0x1ed44b485b3037a 0x2244007883b0e6e 0x225444d86111a42 0x2f8c5d985e91126)) (q (w 0x145c32780f30d42 0x1f545ab400f90a6 0x298a28bc61108fe 0xf1457546b584fe) (w 0x65c35a88688def 0x30e44ea807f1286 0x3cc54f87951516 0x2b641e383c90c9e))) (q (q (w 0x228430b854b091a 0x22544498899001e 0x23f404386ba8e87 0x30e40cd81990db2) (w 0x1dbc227880300ca 0x1ee43c487951516 0x123456c83c70792 0x1d0c41d8a9f0a96)) (q (w 0x228444c86170a96 0x214c449800f112a 0x66e6098036801f 0x113e2be83730d35) (w 0xbbc67881970b65 0x200e1e385b08e87 0x7fa513c27f0589 0x27bc01b4a3193f2)))))) (q (q (q (q (q (w 0xca2519c10118b6 0x3a423d45118a22 0x2242531cc91005a 0x145c4704a738a2e) (w 0x15f47484a79915e 0x395471f8d0a9533 0x32424cac423132a 0x32740074a9f8836)) (q (w 0x3255ac64f01e6 0x2b0e1a289231bd6 0x13e4251838510fd 0xfd417a89a70cce) (w 0x64c10f89be8947 0x1f140cf421f9916 0x1e1429f89870f22 0x15420d8a5d0a26))) (q (q (w 0x67e2468d971926 0x106c0298b870a25 0x3c413c8c91053e 0x2dbc105838090ff) (w 0x67c43f8af70dfa 0x128c6718d67043e 0x1ab400683f501e2 0x2ad42d085a31586)) (q (w 0x193c079800f04f2 0x87e3508d2e833f 0x1ef4251c10113fd 0x3cc007819f043e) (w 0x2a7c289419f8c9e 0x4c210fc0f115ee 0xcac01580271916 0x1a2a098c27908f6)))) (q (q (q (w 0x644491487f8166 0xd1413c8db513ff 0x2a7e32780f3001e 0x24d46df8adf11c5) (w 0x15452e87850f16 0xd6444981771ce2 0x3a47358c8b169a 0x2ad453e83450262)) (q (w 0x193c079800f04f2 0xaf2563c19f153e 0x322432f865d080a 0x152c43f42bd85ee) (w 0x21ec6f8884c90ff 0x261c4b4887f11c6 0x1e7c02a8a5d0f0a 0x226401a8489057a))) (q (q (w 0x19fc4498ac70702 0x2d34015822106b2 0x3a47358c8b0326 0xe6454f813101de) (w 0xd1455a8a7d0b4a 0x193c079800f04f2 0xa8c19540e9833e 0x261c36988a08263)) (q (w 0x1f0444f866f1002 0x67c07481939bb6 0x248c0c78e6a81d3 0x9e41a280070a4a) (w 0x3a432780f3001e 0x1a146d1881281d3 0x67c07481928547 0x8644df8e6a81d3))))) (q (q (q (q (w 0x19fc59d8923061e 0x64e13c83450d42 0x26ec6908625115d 0x15ec62c8afd0c1e) (w 0xcb46ce8e2b0f1e 0x26cc0c98ddb04f2 0xbd4678819706de 0x277215ec64f01e6)) (q (w 0x35bc15e81ff042a 0x193c079827906de 0xc3e61e8a78857b 0x26e42d981d50c7d) (w 0x20243dc8a8b0fb6 0x75644f8679100e 0x754312c6111135 0xcbc17a830f0b72))) (q (q (w 0x67c07481931bb6 0x75632780f3001e 0x9bc1d383bf0409 0x32ac4a78b3f04e2) (w 0x235c43988db189a 0xc1419781d5100a 0x3c07481931bb6 0x12340cf864f01e6)) (q (w 0x24d44dc8a0883ab 0x129c3c2878b12d2 0x5544db82a700aa 0xa407780ab0216) (w 0x5dc0c88a6308f6 0xaf40ea8db5054e 0x3cc074819304f2 0x3c17a819f0c9e)))) (q (q (q (w 0xdbc48c40ab891a 0x2ac0c681d504e3 0x193c07982f51126 0x24ba055c0e9001e) (w 0x1541268c590a7e 0x2ac13c879f035e 0x26cc03f82eb19e2 0x193c07980e906de)) (q (w 0xbac6788da5001e 0x3cc00780e904f2 0x6f444d418d8c9e 0x201c54581bc83ab) (w 0x227c44d82bd9442 0x3cc00780e90326 0x634055819f0c9e 0xc344b9400f9126))) (q (q (w 0x3c44a40ab8822 0x3a65e08a28801f 0x385a0c6c6dd0ce5 0x32cc26741938a22) (w 0x311404c8afd0aea 0x1af4565419f89ce 0xa14143800d0cf6 0x26c44e582c8861f)) (q (w 0x18c4078809f06da 0xbbc59785a3001a 0x2f8a1dfc27f15fa 0xc3c32644119766) (w 0x343c57b430f8822 0x3c433e89b10656 0xc3c208864b0fea 0x2fd42ba8d78861f))))))))) (q (q (q (q (q (q (q (q (w 0x11ee13f8c4505e2 0xc3e007830f113d 0x48e33781231001 0x37544df8223070d) (w 0x88e2bc803703f2 0x48e29f81231141 0x144633684271329 0x3942327c24303b5)) (q (w 0x1f1235ec30f0a22 0xcbc45086d3957e 0x15e401b81f9137e 0x3c44d884cb0a7e) (w 0x1fd65b68af68dbb 0x14c0fc811700f9 0x1fd42bc84c7006e 0x26c465986dd09ce))) (q (q (w 0x16842d1800d01e2 0x19b400786bd0c96 0x109c4734053861e 0x3c44d882bf16da) (w 0x34ac07889b10446 0x88e2dc8662822f 0x3c029842789c6 0x14e187866d0d5a)) (q (w 0x45a288c511061d 0x144473f4117850e 0xc3c336800f022e 0xdc1978c10822f) (w 0x26c429f85790da6 0x35e46d687f501e2 0x3469580f11362 0x14c08b85a10b46)))) (q (q (q (w 0xc14007830f0cda 0x106c1c385e280a7 0x7e44df8c910682 0x15e46bc80371876) (w 0x34ac078821f1362 0x19345978ac3001a 0x3c02982790b0e 0x45e39a851280a7)) (q (w 0x87e26584cd072e 0xc3e41d8db71135 0x2374458863b11c5 0x1af62f588748a23) (w 0x1b4e439863b10d5 0x144436ec0b30b4d 0xbe41f785b90a23 0x21d23fac053001e))) (q (q (w 0x2fcc44d46d38da6 0x228443488531076 0x1ffa43fc2f7100b 0x3443f8805068a) (w 0x21a243fc4cb079e 0x228429f847b061e 0x1fd423d851110fe 0xc3e4498053001e)) (q (w 0x34223face1314a1 0x22e243fc27f06d6 0xd6428888bf0fea 0xf041cc800d1232) (w 0x16e443f8e930996 0x2bf402982ef0cd2 0xb041924511801e 0x16fc33186690cfa))))) (q (q (q (q (w 0x982160c4cd04fe 0x273c192821d843a 0x5d416083d11af2 0x132c1cc800d02e2) (w 0x226a130cafd04fe 0x289c0cb82c18d8e 0xe5467d46c786d6 0x5c416648e78806)) (q (w 0x1114653492f971e 0x19745f1844107fe 0x2bf436e86c711ce 0x3a4c2ba853f0032) (w 0x13244508893001e 0x984749836b125e 0x3c13f8afd0a22 0x98618780530a72))) (q (q (w 0x28c28980331a31 0x1106266821f0e6a 0x111640a8a8b13ad 0x133c1e088a116fa) (w 0x110429f85790146 0x14c007830f04c2 0xc3e369886c84c3 0x3c380885f04c1)) (q (w 0xbbc5aa426180a6 0xc9410e82508883 0x35e401b81f5035a 0x13341a583d10142) (w 0xa8a10ec27f0996 0x14fc4508ddb0166 0x3c6f68441043a 0x14c13086ad0a72)))) (q (q (q (w 0x37b43568222843b 0x2012151c05304c2 0x346428944419ace 0x1104288c7350993) (w 0x132c26683d1079e 0x37b4151889f0246 0x3c10e8ddb07ea 0x48e13086ad00a6)) (q (w 0x37b210ec11900f9 0x14c130812309c6 0xb0c36a4053801e 0xf043cc84cf0fda) (w 0x1ee45458a9b0b62 0x228430b8685102a 0x14c001853f0cd2 0x32091c2ef001e))) (q (q (w 0xdfc123824f1222 0xb2c32582810506 0x48c26386db0592 0xc2bc857505de) (w 0x3772091c00f00a6 0x48e029812319c6 0x1eea130c2ef1751 0x138c13041238246)) (q (w 0x1ea151c00f0246 0xe6c04c82f10532 0x26417883ef1662 0x5ac6b642c389c6) (w 0x32dc32682991ce2 0xb0c6ee827705d6 0x14c00782a30246 0x214c5c081ce8247)))))) (q (q (q (q (q (w 0x73e43e88931122 0x24c0068a9b0f31 0x235a151c3c1099e 0x2282161c8a90866) (w 0x2f544b241cf839e 0x34d42fd87b90342 0x2e041008ca5102a 0x21f4434889116fe)) (q (w 0x2284449828b0c2e 0x6d4091853f039e 0x73e44c80530006 0xe6e434833d10f9) (w 0x275c1e084cf00fe 0xfd4167866887eb 0x2e0c40a873f1516 0x73c27185b91142))) (q (q (w 0x14c001853f001e 0xbdc1f741cf8246 0xa8e15189d687eb 0x33e1af80cf1a69) (w 0x1ee40ea85870545 0x19a45c188151516 0xc29f8ddd05ee 0x139c0e7812300a6)) (q (w 0x1222151c8a1001e 0xd7e2028403087a 0x1e7c53e865d1a5d 0xadc50980070c9a) (w 0x138c267835f0146 0x227c1e08a931122 0x21f45c0838515c6 0x2e0c6ee88190f62)))) (q (q (q (w 0xc2bc85750a7e 0xa8c00c800f00a6 0x22840e781231132 0x1334639811680a7) (w 0xf4428841178996 0x48e26584cd043e 0x73e177887f1d25 0xdb44e580f11bfd)) (q (w 0x38416381a90a26 0xbbc13f86b509a6 0xa144b740e1839e 0x73e70785128353) (w 0x39c4645810b0261 0x9e423d82eb196e 0x87e5fc832a8263 0x20ea151ca8f1705))) (q (q (w 0x138c5d4443d833a 0x11ee65288ae8883 0x131e432838510c5 0x33f44ab8469039d) (w 0x104434d844f06de 0x113e2bb86a1160e 0x5dc2d589f70e85 0x159432d825d03ba)) (q (w 0x28401b8ddb1c02 0x3841df891910fe 0x113c1b7869b05de 0x67c00d8c590c1e) (w 0x3c02985770006 0x67e01982be81c3 0x32cc678865f1c89 0xdbc34d8c590c66))))) (q (q (q (q (w 0x1ef438b41dd8aee 0x384098819f03ba 0x9fc62c8afd0c1e 0x14c2bb8003089e) (w 0x27bc75a40e1801e 0x4c6019893b06e6 0x2de4511847b1179 0x1f0c54587d91132)) (q (w 0x10e40e783c10b62 0x183c1248c7b0a7a 0xdc40808b491bb6 0x113c09880e1006e) (w 0x3c02985770006 0x22bc31d88e081c3 0x286c448419f91b6 0x1ef46ed8893033e))) (q (q (w 0x15dc001844f01c2 0x227a070c00f00a6 0x16c43e189ad0cf2 0xa1411c8ddb065e) (w 0x2d24672860f001a 0x4c401b83710202 0xf441e78cf70d42 0x138c72284cd0782)) (q (w 0x14c2bb800301c2 0xcc095400f801e 0x39f400640538062 0x38602980ef19ca) (w 0x201c095ca8b1c11 0x2df40958814833f 0x73e2df86628257 0x22420eec4f51792)))) (q (q (q (w 0x97644988951a42 0x2c6a15fc78f0659 0xa1c39043bf84ca 0xfa61f4800e850f) (w 0x113e39f87dd10a5 0x21fa23dc19d1381 0xbdc4b0451185de 0x18b46ed825c8a73)) (q (w 0x159c34b860f1292 0x14643528b63071e 0x3c1f485670006 0x54c06483fe871f) (w 0x167c303851b016e 0x199c4a484830c5a 0x14641c784f10cc6 0xdcc352869712ae))) (q (q (w 0x3c2b3800316c6 0x7cc0c9400387d2 0x356449185251212 0x99443441938a46) (w 0x3c47478ad0871f 0x146e0f7832a87d3 0x20ca2bace231025 0x232c432887b0fba)) (q (w 0x18ee518832c8af3 0x1a1232dc50f0d91 0x11fc58045758aea 0x1b1e21f84888d6b) (w 0x3442089c11302a9 0x2ca43cf46c98846 0x1b5635386628da7 0xb5c0418c1f1481))))))) (q (q (q (q (q (q (w 0x26ba36dc3c5033a 0x181c05b46dd8af6 0xf145f58b8a8e43 0x226453988948e87) (w 0x1eee44d85ed0f1f 0x13ac2df48059062 0x217e17d86670cca 0x218e418819f1cd1)) (q (w 0x218c111c4eb0445 0x29f43f38aaf10be 0x15dc29f82870a3e 0x14fc40242878d36) (w 0x2dc36383fe8fcf 0x181c3f384eb06be 0x19c21afccb10032 0x15dc06d8831033e))) (q (q (w 0x6446a640db8a7e 0x376c06d82f503a6 0x31f41af87670036 0x147c34d85770c96) (w 0x18cc1218249050e 0xd7c1118031049e 0x1a6c2bb864b18fa 0x18cc12482870a3e)) (q (w 0x1f9a06dc031049e 0x67e28f869b0aee 0x181c0ca82251a99 0x26cc165835105de) (w 0x25ac0cf827f0362 0xa1c28f869b0aee 0x93c31982430492 0x67e06d864d0062)))) (q (q (q (w 0x2dc6c1829b0965 0x13ac33186670c0e 0x147c06d864d033e 0x36e124824f050e) (w 0x198c28f87210965 0xffc0158488833f 0x181c2df80b71a9a 0x32a433c41b19962)) (q (w 0xa241948287865e 0xffc1e08b850016 0x2dc28e850f0912 0x16fc6ed8607113e) (w 0x198c5e481b10c9a 0x199c0638bd313fa 0x147c277819f00d6 0x92434d857701b6))) (q (q (w 0x226a063c60f049e 0x29d46a640db8f1e 0x16e417d829f0542 0x13ac3318667033e) (w 0xdd428f86070fce 0x227c732818c8363 0xb3c4af885300aa 0x13bc33389fd033e)) (q (w 0xdc41ba851f0362 0x31c34b86991c5a 0x20ec36d8868818f 0x63641088951122) (w 0x66a063c515018d 0x351c34b419b9b0a 0x1da063c0c70c6a 0x13ac43e889f0e92))))) (q (q (q (q (w 0x2ab4034866b0cc6 0x1a6c4ab8c3306b2 0x144c06b8033006a 0x147c34b84690a2a) (w 0x36a03bc0c70af6 0x13ac40841b19bb6 0x16946b380190362 0x97c112816b032a)) (q (w 0x57a0b5c51f0c0e 0x13ac06d415f85ea 0x2f220cfc8d1033e 0x57c0cf81b189de) (w 0xc846ed864d02d6 0x145403b831f062e 0x11a461985131a9a 0x1a5c28f895708c6))) (q (q (w 0xcc01a857b0d36 0x8847594077818e 0x12bc2f1864b018f 0x91c6a6850d0f4e) (w 0x5ae2be869506f2 0x389409d84af0d99 0x38dc31783791a26 0x16fc331816b0d2e)) (q (w 0x8844f8419f80ee 0x192c65883ff037e 0x14343d384890bc6 0xde41238d4d0a3a) (w 0x198c034857d0d2a 0x1dc613819f09d6 0x316c2be8e528537 0x2532150c69b0d32)))) (q (q (q (w 0x621afc5f10aee 0xa6c0cf8c89178a 0x67e1af80770542 0xa6e17d85bf0cc9) (w 0x73e14d84ef039d 0x3fc01e812517cd 0x17dc67383c31252 0x20e416782fb015a)) (q (w 0xd640e784eb0cce 0x227c4af84a10a02 0xa840cf851f10a6 0x159c41e403d80ee) (w 0x252201ec03d09d2 0x9ec34b40ff8c5a 0x1044519812581fe 0x24aa01ec077007a))) (q (q (w 0x38cc34b419f86ee 0x67e67f8377033e 0x67c34d8c5b1a8d 0xf603b803d19fe) (w 0x1a620cfcc5b006d 0x15ec2be816b1ca6 0xbd452f866700d2 0x214a0b5c03d00ee)) (q (w 0x21a20e7c87d0786 0x226444a88910e86 0x159c29f835f1042 0xf40d8803d0446) (w 0x11fc2fb860884f7 0x21f444c88911c76 0x198c274889f0537 0x9ec34b80690c1e)))))) (q (q (q (q (q (w 0xf4111851f02d6 0x28cc092807682d7 0x1a2092c0770822 0x33fc1778665125a) (w 0x1dc01e812502d6 0x6f40ce8c1e807b 0x21a4136808305ae 0x208444d88951076)) (q (w 0x13ac4de407790fa 0x1ee402a8ace824b 0x1e5425c8b8a82d7 0xb5c3378807135a) (w 0x5ac403427b833a 0x19c43a887e302d7 0x20ec0928e3b10a6 0x1d0c44884eb04f6))) (q (q (w 0x227c434826d0bee 0x21f44108899112a 0x15dc29f86a10d4a 0x2dc334427b807a) (w 0x372427782f711de 0x12ca150c07305ee 0x96c128435f80d6 0x11fc1d2425183da)) (q (w 0x20ea25cc87d1122 0x214c25c858f0552 0x227c43e889910d2 0x14fc13d84ef0542) (w 0x9ee01e86a10d4a 0x309c1bc89cb19f1 0x353452c81b28553 0xbd4154803103b2)))) (q (q (q (w 0x18cc32744b980d2 0x2aa46884609806e 0x182462d84690a26 0x2cba304c69f00d2) (w 0xa26004800b0512 0xd6425c844f100d 0x186c36f869f086e 0x242c2a685490c1e)) (q (w 0x9ec2fb818d0e86 0x1a9444c88210036 0x21f4434826d112a 0x316a21bc03d1122) (w 0x215c28e8489184e 0xf4352801900ee 0x1de275827b00d2 0x8f46888b171b05))) (q (q (w 0x8f66a6802b1d6a 0x214c338816b0785 0x1dc092887d0bee 0x10dc2758669059e) (w 0x1a8444f827b00d2 0x32240e74077807a 0xe7c259840700aa 0x19a416785f71956)) (q (w 0x116c44f843509b2 0x1a9403b895d11f2 0x9ec034803d0d42 0x1a841508aaa80ef) (w 0x13bc33482f9007a 0x1de03b827b00d2 0x3401b80f10db9 0x279a078c1011532))))) (q (q (q (q (w 0x4540aa416b8066 0x16843168de484f7 0x5ac08080f1006e 0x144c2d08df481e3) (w 0x18b40b5c4211bca 0x5ac4a443c38af6 0x6a451986930d22 0xf435086a50f76)) (q (w 0x49415e416b80ee 0x163c0848d82857b 0xaf442983671076 0x13ac182889b0e02) (w 0x6a4078410990d2 0xf4350816b0212 0x184458040f180ee 0x2264448889b08fe))) (q (q (w 0xf0c01b41099bb6 0x4220b5c1010352 0x1a84098816b0d4a 0x42603b80f1007a) (w 0x2d24192860f050d 0x341b881f5050a 0xf3c34180371bb6 0x5ac08481231b12)) (q (w 0x13646b181310782 0xf435080f10aee 0xf4350889f00ee 0x25b419d82c480ef) (w 0x1a7a078c2eb04ee 0x93462a8c9512d6 0x36bc4464109835e 0x4240d58e49125a)))) (q (q (q (w 0x29f40788171001a 0x1dc13b82eb0c9a 0xb14141896a81e3 0x1a4c01b81ab0596) (w 0x1eea084c57b0afa 0x28ca091c03d0d4a 0x9446a6413186de 0x1a4c34780370356)) (q (w 0x16fc034857b0afa 0x4c427782f10cd2 0x5ae01e86a100ee 0x7d62df810900d1) (w 0x18243ce81b90019 0x1f441eb8b6b0fca 0x353401580270916 0x7d400d80c10d4a))) (q (q (w 0xf4350813102d6 0x7d433484ad00ee 0x1dc350813102d6 0x175c75240c1807a) (w 0x2abc64a845b0136 0xf5c5b5800d0506 0xac013848b0fa2 0x1a9425680c11a9a)) (q (w 0x5ac0fa8669145a 0x1dc35081230262 0x2b9c261409b807a 0x19bc4038795112a) (w 0x1fc6a6823f0bd2 0x341418c95058a 0x12b41a881950f32 0x1a4c08483d919c6)))))))) (q (q (q (q (q (q (w 0x19a404d853f0af6 0xf4350813103ea 0x48c0b58077145a 0x8941ba825e8137) (w 0x175c2e985dd0d3e 0x360c4688aaf0a26 0x1dc09883510966 0x3066a6803d0d42)) (q (w 0x2b943e9860f0535 0x5ac09886a50182 0x28b417781950cbe 0xf4350807705d6) (w 0x9f42f481ce8213 0x12cc01b8055008e 0x192c2d08ca3001a 0x14346a6851d0f4e))) (q (q (w 0x4242bd857d0d1e 0x197c175819506a2 0x4c404d82cf05de 0x48c516803d0d42) (w 0x1a8444f409b80ee 0x314204dc09b007a 0x316457e8cf102e2 0x9fc3b3410980d2)) (q (w 0x335c55389268247 0x12642d885b518fe 0x98c1ce8d450782 0x22541c182c50c96) (w 0x6541a8800d047e 0x12cc15782a100d6 0x1ee437682271a9a 0x2dc37088071516)))) (q (q (q (w 0x13ac3348d5f0c0e 0x3c46c141319bb6 0x1dc05a809b09d6 0x3c4098889e81e3) (w 0x1a4c28680370246 0x2dc084857b0afa 0x26c6af84eb0cd2 0xf4350860700ee)) (q (w 0x4c6655889e8247 0x48c1788e7301e1 0x3c603b803d0d42 0x12cc3d3806b1c69) (w 0x3403580d48247 0x1ae09183b307f2 0x360c1418047058d 0x9ec0358e730966))) (q (q (w 0x4242be86930d1e 0x338c51684eb0cd2 0x1dc04d8d5f01e2 0x1ae01e86a10d4a) (w 0x30420180091709 0x28b40ca84eb1b06 0x26c6af80f119c6 0x359401e865d05e2)) (q (w 0x1a84739807700d6 0xe64733406b807a 0x1dc47c836f15fa 0x1ac2bb8d6309b2) (w 0x227c1cf8e948137 0x376c11e8d83122a 0x28b45a48ccb0492 0xd2c3f2874f006e))))) (q (q (q (q (w 0x27c050809b1b12 0x15dc62284d912ba 0xf4350807700d6 0x1ae5498854807b) (w 0x214c39b803b1089 0x224201dcb790c7a 0x21f203bc8991492 0x194204dc89f19ce)) (q (w 0xea04fc5eb0b2a 0x1fc43fb87b70fb6 0x24fc704403b8bfa 0x1942060c6510fee) (w 0x184431e40f19272 0x3ad474c410988fe 0x5ae0c881d68247 0x22620dcc2e9058d))) (q (q (w 0xb320e7c8910fe6 0x3b428941f5960a 0x15a076c00d0bae 0xf601e889d11f6) (w 0x164202bc5bd190d 0x334c155423d8862 0x94622881c8847f 0x72646a89590391)) (q (w 0x132213ec37103d5 0x2382141c465072e 0xdd46c3428796f6 0xcc2108d108537) (w 0xcee2fb889e857b 0xb321a8c5f71095 0x6b61ba81ad0502 0x24521b3c3730d3d)))) (q (q (q (w 0xa0c28941ff83fe 0xf0e09f869e8507 0x230a161c2c3116d 0xf5e45b88a91d1a) (w 0x9462e582510b51 0x32e451a8ba11129 0x19443f8898f0f6e 0xf66429889b1126)) (q (w 0xfe63588e8110f1 0xf662bb803d07b1 0x65c4a18b0310ed 0x1f0c612891d00fe) (w 0x2b641e383c90f26 0x2272218c611091a 0xf444943d987b2 0x113e1b8865a886f))) (q (q (w 0xfe4245c9790e81 0xdc4511844f00fe 0x219a1fcc57d0af6 0x2ac5bd448b8916) (w 0x9d413980050ef2 0x2ae3e7848b0f02 0x16f427d80190805 0xdd4163829b05d2)) (q (w 0xe9c1fc80ab04ee 0x28f42f58a35073e 0x1fdc49f87b70a02 0xf043f8848d0182) (w 0x224c612807f04ae 0x1fbc3c8853f07b2 0x2ae01e85770ca2 0x2b342fd817d14b5)))))) (q (w 0xf1c04580890376 0x2254055889a8183 0x113c47240ab8aee 0xdc421889ad1442) (w 0x231c45d88df01e6 0x2ac29f803d0aee 0x5f601e80028157 0xab8156)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16711901396),(2,224854557343762),(7,136904231837908),(10,1144037462735388731),(18,224855228514332),(23,222656339492894),(29,614088989911038236071360839788),(30,17114554581),(31,196819963797551),(34,71952436469305585431718450693019025430),(40,196819762470959),(41,8670969634170376511647),(43,74961075566974061912588440),(45,119860459299015),(50,1531270608053510173),(51,1153058408100200601),(52,128108004597946),(53,12987408646779555266612),(54,583979374441332136641647581240827358773315),(59,1657447821597327468),(60,8560194581487600410695),(61,534854176828936405283429826696),(64,24025358371),(71,119861129764959),(72,544969643463688233),(77,9297996742058094010394),(79,66527836332112),(85,9408893443064945402031),(87,12986944728734103691285),(89,15704514671),(90,15704973459),(91,129758010237125),(96,59485407198362170857930201683357564951),(99,1067452629435916436),(103,64079931448118265894387796),(109,1053965472469942380),(110,27505866598602031528951835),(112,76170997605355808047456415),(113,8458710629300250970653264991240213),(114,1013431976378949785),(116,382851051860410393),(118,591806371546135859856751739039),(120,8121057348),(121,8265127751002246037624),(127,1148549312391143611),(128,1148547112294113455),(130,871539107576350050454855843870),(132,1657384043681685577),(133,116558635663509),(137,8264970106871064305822),(139,67103463635411934415077528),(145,1148546562739396763),(146,1121513418693976233),(148,14463832681887333883982),(149,1053959973971681374),(152,2064452),(153,67707815720607179921850504),(166,7140254960792178694737978114408472),(167,25301082206),(171,554662427010529426012456075414),(175,1121499123700572329),(178,15975105570906134839331),(181,70124376051731828506411144),(183,855787295844130979),(188,231452902572052),(189,487343506080382692734945417187550313021458),(190,17114800347),(193,3136257270044453732370),(198,7896107283539995852850),(201,9335110971468977520827),(204,196819963682851),(205,9445881504054619070638),(207,9408897943913578741918),(210,586847658626514359212085313688),(212,15772115107),(214,1148518522038804630),(216,1153058408100077721),(220,7010587006259187359894),(221,886388644986017123067207319570),(222,196824796561515),(223,1941693),(226,8707921659767035371666),(228,3320792278522405650501),(231,123158725075038),(234,196828286337192),(236,8560118008201522495624),(238,1153058408905638041),(243,6369414459848786694579663816376346),(245,7010609527555859275949),(250,13208724541322499899462),(251,8781713157804248031390),(254,71335294344902343740719266),(255,631420149132809441467375648930),(256,572008835225968695),(258,1342104578082299938),(261,1004406083547447455),(262,25637666910),(263,46734747664434),(269,9187302806955035189355),(270,116560313385109),(271,846779546229661850),(273,1153058408100339881),(276,8707921672961711906989),(277,28522151983),(278,210015244132399),(281,846777347407683748),(282,13624737989),(284,9408839380075791401135),(286,1585320401457225797),(287,6936791021113813442668),(296,7343113789570314772575345825079338),(299,1540282755446382662),(302,963886881912504428),(304,1121515067961434281),(312,9408681751889541669027),(317,15033704606),(318,9408686257138100986029),(321,1053964373293850778),(323,13356577745122995568714),(324,1058453127299514548),(328,9335110958272690364570),(332,968375087236710547),(333,9408663734191960432790),(336,1121516718034165913),(337,1400721750908461150),(340,574461911299320603914576052360),(347,819742003801809045),(350,8670969634171181809810),(351,64684541954401668739301527),(352,128651384045606),(353,13135135745953536475232),(362,11437526295343385714710),(364,100066833408057),(365,100065759666233),(367,139654621634779),(370,208915598319661),(382,9150544428997608276117),(388,1144030867007455301),(390,1486240109874995269),(391,8634085149374256955446),(392,1008922878185996369),(408,1715923141182242890),(412,4685968442363786805298),(413,2064493),(414,11437553315291949621270),(415,4575134837390646280220),(421,9187478466035623321762),(423,112712626946228),(424,138549740281896),(425,14228742341),(429,6368941558291520307449680810426386),(430,9335174021312796876981),(431,972894630654976147),(432,210015244214319),(434,2877975834164675854366),(435,1148548761762881695),(436,111225824470493449666609198),(445,139650796044470),(446,1121514519010992287),(450,1040509),(451,16913375404),(452,67707815720608279433494664),(454,138543968510005),(455,12214247475),(461,11437819095294694326294),(464,210472778962622732014591377426),(466,4612122919273658540085),(477,824258248618221716),(478,228714123804872),(479,4058675554468558725173),(481,1148548761762652311),(491,103371422682282698228891742),(499,9408825884121323061434),(500,8634076146023695605907),(501,75262642876032423065501846),(502,633902377732311299834038927542),(503,1121523864993988761),(506,1121523864993964185),(507,139650191056955),(520,1153060608600137915),(522,855786745685713044),(526,71637488735172821102379162),(531,1153058408234557609),(537,195720251088969),(538,15034097867),(539,17114554452),(541,1071985916682657955),(542,11274739751),(544,1121514518205628585),(546,25703735366),(549,196819964010575),(550,572016533485379663),(554,7859159754946901352601),(556,67103352950425747769720981),(557,999919527357005975),(558,9445872475962764271764),(559,70125962651883197200629896),(568,7896161336631933894708),(570,544985588395606066),(572,9187446923243293974664),(573,38387453335714659312222249),(574,12101501001654058950681),(579,77379554490087314837536928),(587,51682885525554),(591,206720266993785),(593,9408974513905283481787),(597,46734747705394),(611,139654889635892),(624,1013428126947401881),(645,98967321829435),(648,1121499123834806441),(651,486447590138372169),(653,6936818042713255731354),(666,138553499271380),(668,1148554809278111897),(681,188022595969103),(687,29017724957496355705962526),(689,8634080632029593223327),(690,138553499222189),(692,76472601789873624123146395),(693,123710025162926),(698,1134976932468473916),(700,767599599042507517036168462398),(705,1144037465621479638),(707,15772065955),(723,1053965471529680981),(727,481930243662561321),(736,128654940938292),(738,126038486647562444502089769),(759,15704498285),(760,1153058409375523029),(761,218259165700130),(771,16913375466),(774,12080078899),(786,1917039),(787,119855291048031),(789,9335020892327054221465),(792,968378385838825619),(793,131405465313438),(795,628950013186051430421720539292),(797,70729171052474814881349786),(804,28991701042),(816,7010587002960048496790),(821,1153058409375260853),(838,1121520017173307590),(852,69826169782340),(853,128106796474565),(857,213859441066002),(858,563010433809391689),(859,216058464321554),(860,810733705035440277),(861,218257487577106),(862,128655075156022),(863,222655534088210),(864,7748737179928536990979777939333202),(865,224855362748446),(866,229253677752355),(868,71032583243123724316295314),(869,3514709),(870,1058470717337813140),(871,24093106284),(873,524942193923226597285644402834),(874,1139547610493493464),(875,2804125800877313556508),(876,217708402933788),(879,213860246470686),(881,217708537167902),(882,1153060608600088764),(883,28454830130),(884,112163609436357),(885,28253503538),(887,3186967),(888,1558297154224300058),(889,16980287578),(890,8228220752604895420566),(891,1477234009930637385),(892,2793753),(893,155585995964444),(894,855787295844245658),(895,7969822188495894118536),(896,15705006227),(897,28723265586),(898,3514711),(899,69825297244233),(900,1531270608053706825),(901,3514715),(902,195724344918069),(903,3219749),(904,22971509232241996432949276),(906,53332153114697),(907,1053965472335724654),(908,1121523864993865881),(910,118761551593493),(911,3481897),(913,3186987),(914,71939794188730202729177243),(920,3416373),(921,3449141),(922,100065961246871),(923,195720250826793),(924,3547445),(925,3383607),(927,3449143),(930,3547447),(931,58829375586354),(933,3416379),(934,17047568495),(937,13134568215973757943826),(938,6936804533563641110676),(939,75262569062031781549850772),(940,3383643),(941,3416411),(943,3318085),(949,3449161),(950,3481929),(951,23891189805),(952,3187019),(953,3219787),(955,3318091),(957,8043627195683594125458),(960,27985068082),(961,9408911456362869244086),(963,66526158405705),(964,3449173),(966,103366736655276494440292377),(968,3383639),(970,3449175),(972,1058466322244468931),(973,828762948897120277),(974,13020618931),(975,6789217068525479542932),(977,481930244065255465),(978,210570838917193),(984,3514721),(985,4612167936026868097065),(987,3416421),(988,3449189),(990,631425591033158303207332110523),(991,77077839544019371282784442),(992,139654889996384),(994,25636626526),(995,25703596102),(997,1153061708111790263),(998,3383659),(999,3416427),(1001,9298230999067840258243),(1002,197369720045648),(1005,3481969),(1006,11437373172956055117849),(1008,1860034480564559927),(1010,140201558532279),(1012,118761551593629),(1013,76170591758970140204040388),(1014,71032361864182091096711346),(1018,69826169585726),(1022,71939757218683061540380835),(1023,103366442524835),(1025,196819964059715),(1030,59379131383858),(1031,8389509190),(1032,65289853509024612403929224),(1047,1153061707239121071),(1048,623992509856386397894800801886),(1060,111232391520391989704376360),(1064,1144042962440544340),(1072,9372081025208444174536),(1092,13135613063733839306780),(1093,12765570287405265018909),(1095,6715038229029508833305),(1110,1153058407294886057),(1128,98966449619093),(1130,1459212463790161989),(1132,229254282010674),(1139,70126073332352037504467080),(1141,98964167139383),(1142,100067638714425),(1144,972895730301067417),(1145,65288746528717261354745992),(1146,1071986469458452675),(1147,66525956866098),(1149,1024121),(1150,215509513912350),(1151,2877989338365145890834),(1152,2877989343313283760146),(1153,15705137273),(1154,1008922878186094661),(1155,1720444884026351671),(1156,139104127639708),(1158,2941049),(1159,2809977),(1160,8781708649257691013290),(1161,8597196167026361032852),(1162,1148521271623344298),(1163,2804202360970796040210),(1164,855785096552456355),(1165,1062978719374139562),(1166,24025849894),(1167,216059135492124),(1168,2878034374362090684444),(1169,16980336812),(1170,3468379745757912539161),(1174,140202699612334),(1176,11437260579666835947561),(1177,3210116308882340356121),(1178,3481957),(1179,486438793239928882),(1182,186926976639058),(1183,3481959),(1184,2941239),(1185,3210084785883971903511),(1186,1153060608600187068),(1187,66527634686008),(1188,140201558532283),(1189,9334908288042316177562),(1192,71335294173751263377039523),(1193,199018987479082),(1194,131404995608734),(1195,131404995747998),(1197,1139515171880214682),(1198,1121518367436087446),(1199,102266796671027),(1201,76170997623372957215072426),(1203,572025879535648830),(1204,3383655),(1205,1004420374849577106),(1206,1121496924677259414),(1208,968391031363518614),(1210,572015982857044018),(1211,3137879),(1212,1612476688926130255),(1213,8120729636),(1214,66527835914278),(1215,196819963994185),(1216,1148538315932745878),(1217,3088753),(1218,8121073734),(1219,3383679),(1220,572023680512278584),(1221,139102516650165),(1222,1121523865061073065),(1223,3416405),(1224,1144031967324389459),(1225,66526158405700),(1227,25692699185069677875593241),(1228,59379332825161),(1229,486435494503718932),(1230,1932090974889607188),(1231,824258248953872534),(1232,986406529182982294),(1233,1148554809278390422),(1234,216059739791394),(1235,1153058407294869673),(1236,1153058408234655928),(1237,1121523864994226360),(1238,3416445),(1241,1121500773102297238),(1242,572016533485371440),(1244,23891779620),(1245,136902687924377),(1246,1121515067961417897),(1248,38387453335714659312222246),(1249,1013430327178879126),(1250,1153058408301519029),(1251,24026603630),(1252,51682885673033),(1254,69825498693705),(1256,14093884482798926389303),(1257,1148521271623344282),(1258,24026013734),(1259,24026013766),(1260,544996035299770424),(1261,1144036913717919911),(1263,210015244501071),(1264,3113085),(1265,113263121064133),(1266,2892117),(1268,71939794188723605458084010),(1269,1558298803491758106),(1270,1585320401457192992),(1273,27505239355246035083657239),(1274,196819964059721),(1276,855786745484386458),(1277,77078319217912082282799263),(1279,1139531114396065957),(1280,1585320401255981088),(1281,69827109306430),(1282,68727597391925),(1283,544982289659494420),(1285,968391031162069145),(1286,626464763342033320286784798878),(1287,846779546229620893),(1288,14228693186),(1289,819753549076562071),(1290,104576031423285595711430699),(1291,8389599339),(1292,16913350777),(1294,20871528498),(1295,207263646760980),(1296,25502392427),(1298,1540282755446358089),(1299,855786745887121574),(1300,1531270608053510169),(1301,544987237797478473),(1302,15772082339),(1303,51177245432014935405172667345593942041),(1306,23891632196),(1307,12986944728737325310021),(1308,614082641722238621718240624804),(1309,195720318197837),(1310,195720251088973),(1311,3136320333084090449948),(1313,195720318132297),(1314,227054654545973),(1315,1657384043010400304),(1316,1657385143260422217),(1317,1121499673590669476),(1318,1720444883825336407),(1319,28253716548),(1320,196821105074246),(1321,59379131236388),(1322,128655881027746),(1323,8191340775807120900282),(1324,6789217065776767590536),(1326,186922815889428),(1328,66526158331940),(1330,140754602934383),(1331,8560226109437798056007),(1332,210015244607582),(1333,1585320401255981129),(1334,186922815889476),(1335,11364045560524539576356),(1336,186923084324937),(1338,8707723493685574607012),(1339,210569899286622),(1341,3468379744108913549337),(1343,27716632626),(1344,196819963797539),(1345,65289927183393321821347976),(1346,544982289659396116),(1347,544982289659371545),(1348,206716306645045),(1349,3449191),(1350,3137895),(1352,495441042678890537),(1353,193520556818505),(1354,196819963797545),(1355,1121523864994128056),(1358,1153060608599883932),(1360,1153058407294771353),(1361,1153058408234393753),(1362,72241988714110318246510746),(1368,24025849926),(1369,11363464596172608782377),(1371,1531273906789720089),(1372,8523817054),(1373,7933027799882651680919),(1374,572025879535648862),(1376,139101912670389),(1378,2892119),(1382,3210053249690054672402),(1385,4685896365526550503446),(1386,15168102581),(1387,2877899259225504448536),(1388,495447641896403014),(1389,481936843014291529),(1390,1540278906820042774),(1392,69826371108934),(1394,13423386818),(1396,855787295843999891),(1397,1477234009796321350),(1399,878301993499820183),(1400,7859159753297432559769),(1401,24026931270),(1402,9187437918794227794073),(1403,71032767724088454567911571),(1404,188574767890526),(1405,1024036),(1406,15168135351),(1411,1148557009912447198),(1412,23891124260),(1414,123160268906652),(1415,23576045938027306682605586),(1416,9408974521053384278238),(1418,60480387858500),(1420,3984766966688788135977),(1421,495443793270087730),(1422,4058675554468558757941),(1423,999917328065355935),(1424,9445881501855595815086),(1426,140202699579566),(1429,1657393389530521673),(1430,1144036913717919918),(1431,15772180658),(1433,16980385964),(1434,16980287660),(1435,1076469725167837367),(1436,69826370912318),(1437,15906717853),(1438,1720475121737383995),(1440,981901272838471763),(1441,8670987641972017627331),(1442,7969898772228406386757),(1444,1148548761561784510),(1445,8191327264457543295155),(1446,1139515171880214698),(1447,1058450378654703779),(1448,69827109331035),(1449,8670825501939333439642),(1451,196819762733129),(1452,8670825501939333480623),(1453,93091900048575593386844185),(1454,1720444883153936415),(1455,1531271707766464541),(1456,1153061707440644286),(1458,860289795624386715),(1459,9335110951675620638893),(1460,67103315993896003271114898),(1463,1144037465621446831),(1464,1720477324451766382),(1466,1144045712025837786),(1467,3136257265096450080786),(1468,111229809489688655219753066),(1469,199018853261386),(1470,210022425419870),(1473,1720477324451766366),(1474,122609909424322),(1476,1004422574141300882),(1478,3579033167161190498332),(1481,8781713157803979694253),(1482,11437260581316170539046),(1483,1144037465285902431),(1484,981902375034560607),(1485,25636626494),(1486,98967321780281),(1487,1540282755714834454),(1489,193527469056094),(1490,25703366706),(1491,25300713522),(1492,1121515067961442473),(1494,8265123247402617921620),(1495,8043744285420178628660),(1496,186922681647181),(1498,25994783138088236209160210),(1499,1917037),(1501,1153058409375260825),(1502,1270046982970499095),(1503,8539926913543231715856161733820469),(1507,1153058407294886041),(1509,1153058408234295449),(1510,25390246315180194898550802),(1511,968391031027835033),(1512,1153058408905498777),(1513,1153058408100192409),(1516,1585320400517308441),(1517,210561980129335),(1518,193524851810398),(1519,1022421581367271574),(1520,38386272807148185243189276),(1522,999917328266371222),(1524,1148557009174143198),(1525,188572754493513),(1526,1008926177527169213),(1528,27506124907062259125338139),(1530,7932955736791659724953),(1533,481930243796779049),(1534,229254281846834),(1535,999917878961954969),(1536,999917329071923353),(1537,126038486647562444502089764),(1538,1153060607123488874),(1539,229262402215986),(1540,12617964804669790674969),(1541,186922681409555),(1543,231453305249842),(1546,67103389843930940840624278),(1547,136343267483689),(1548,202317522280525),(1549,12101424440460393652249),(1550,12617996332616565317663),(1552,11363577187812761837597),(1553,6198790603742216781847),(1554,1540282755446382614),(1555,113812272791734),(1558,1153058408234410008),(1559,824258248618221589),(1562,1153058408234410137),(1564,12618144956902162472982),(1565,1144045709810909342),(1567,196819964125263),(1568,229256563482677),(1569,8670825501388973662362),(1571,1657385142522028080),(1573,186923084324884),(1574,68726725165106),(1575,1139513522209980564),(1576,131402915176610),(1578,105014636109986),(1579,1540282755445858323),(1580,1148548761762881719),(1582,106663500800151),(1583,1540284404982276118),(1584,1720444882751512638),(1585,1540300897656692758),(1587,210015244607550),(1588,9408807852129016660127),(1589,1540284404982276166),(1590,1540284404982276169),(1591,102266259726501),(1592,1387139475112747028),(1593,13624737991),(1594,8120844338),(1595,1720444884026613847),(1596,130305551278274),(1597,104466155389085),(1600,3468379744109651746869),(1601,8043739782374401204373),(1602,3137883),(1604,136901614280841),(1605,11476992165),(1606,13020651699),(1607,8744675526429528965284),(1608,112162871140533),(1610,6789226075724734283926),(1611,199018987479114),(1614,15168135349),(1615,15167840403),(1617,124808261599429),(1619,124808798503109),(1621,1024068),(1622,1148548761762848943),(1623,60480320749636),(1624,124808932737223),(1625,124808395817159),(1626,1585320401456848921),(1628,8121049124),(1629,3984879570974465761305),(1630,1121523865061089433),(1632,115465033918152339079446559),(1634,959373384130699413),(1636,213312571277340),(1637,1121500773102297254),(1639,878300893853974677),(1640,27985281092),(1642,23019012146),(1643,195720317820963),(1645,64079857656643871671869592),(1647,7859159751647963676825),(1648,911156513490054025686959767580),(1649,1121525512113922216),(1652,7859128224800700661913),(1654,810737553594581141),(1655,968374537346662553),(1656,1148520721666203814),(1657,1585336894333083728),(1658,229253677801527),(1659,1153061707239186583),(1662,131407344681151),(1663,1153061708111470767),(1664,1153061708111790287),(1665,1153061708111732943),(1667,1135011022027194517),(1672,8191340768108593004690),(1677,106664641708181),(1678,59379467067465),(1679,495455338477723716),(1680,495455338477822025),(1681,1153058408905482393),(1682,614085967338297850455674658953),(1683,999917878962151625),(1684,963877533245440151),(1686,9445872505651323117724),(1688,860289794953273506),(1689,71939794188730202729169068),(1691,15101239468),(1692,9335124487216131555484),(1694,138551150198956),(1696,623986161962743694821850030228),(1697,633902376736029476273035395222),(1702,14698586284),(1703,13135468919956313620525),(1704,3136320334184340316190),(1707,139102516650171),(1708,139101912670395),(1709,65289669010057028514939032),(1710,1153060608667197621),(1711,1121513418693992617),(1712,1148557008301646014),(1713,1121518367436087494),(1715,1153058405952585881),(1716,1148536115768443030),(1717,9408668240540568248486),(1721,9408974521052444737726),(1724,113262516986039),(1725,9408807858725817925782),(1726,1148557009174143183),(1728,631416825582943192566702874774),(1729,7969952814327376576658),(1730,1148531167496429742),(1731,7010587004609718722710),(1732,999917329072120009),(1733,71333560148283137287602345),(1734,9445881514499979534494),(1736,138552827437142),(1737,70125519893996081396629640),(1738,999917328065093779),(1741,1531343734435389508),(1743,9150639002940380577844),(1744,1062978718233108643),(1747,106663500767381),(1748,138552223965370),(1752,9372081019710214209631),(1753,76169042061304768508756026),(1757,122608969900226),(1760,2081020),(1762,2080893),(1763,13208922716750011072564),(1765,102265185853589),(1766,9371954898027645567101),(1767,139651869827258),(1768,12214296627),(1769,7969961822627082551445),(1770,1062978719843868847),(1772,206720401080441),(1773,16913350765),(1775,9372081033454781399224),(1776,99517749035165),(1783,136351657132089),(1784,196819762470953),(1785,2064511),(1786,986394983572717723),(1787,1135035757481656431),(1788,102762716440294903811244066),(1789,968380584794800279),(1790,959373385405841557),(1796,196828286599368),(1797,579420623739227658557720346708),(1800,6936804533563976687785),(1802,8707921659766834151599),(1803,8707921672961711890605),(1804,918837140468826260),(1808,873797844385079445),(1810,129207784456373),(1815,76776087826061569222434997),(1816,13020602547),(1819,8670969634170376544442),(1820,7158138430403755819156),(1822,1058453127232397461),(1824,113262516879511),(1827,66527701794872),(1831,9408902456310104449197),(1832,15168192699),(1833,1148549312391266462),(1834,1062978719843958959),(1835,614073272288864169763793993876),(1836,226511610380409),(1837,1612417324492259366),(1838,103371053738387420599713874),(1839,103370537094387093325103158),(1840,7969961823726929985686),(1841,1711506408946368571),(1842,102266662002749),(1845,616558219569349973360910762130),(1847,1058463023441027221),(1851,1153061708312797359),(1852,13209021818483277226057),(1854,1058450378587398298),(1857,71938096822548198619160739),(1858,873802793932513434),(1859,71335294344902343807885467),(1860,572017632325853257),(1862,1540282755446382665),(1869,9408893441964292685998),(1870,202318260584493),(1871,3416189),(1872,7969853728537095381128),(1875,2064505),(1879,1148549310444986551),(1880,9408825884671951364297),(1882,16040935583),(1884,846777347407716521),(1886,1585320401456848919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6643e8a4510a5 0x21f444a87e110d1 0x3cc1fcc6510fde 0xf405581010aee) (w 0x281c1cf87988807 0x1e4401c8c57001a 0x10c624686510fde 0x30943fc87b11d79)) (q (w 0x113e32887ef0f22 0x10c42278a87161d 0xf241e0807f035a 0x214c2468257184a) (w 0xabc56a8899112a 0x19443f787910806 0xf407982270a7e 0x10dc05581010aee))) (q (q (w 0x13ec00c88e6835b 0x113c0bd443185d2 0x113e2468bb116be 0x16f4227843110a5) (w 0xb1c14d82cf1076 0xf241e3807f1122 0x225412b8c251d1a 0x1e4420183751132)) (q (w 0x1edc4c7871f127e 0x1fc43fb87ef0072 0x168c6588651001a 0x10dc0d6864b0b42) (w 0xf4079857b0a7e 0x2ae05581010aee 0x2aa0d6c3f91125 0x16ca055c92d02fa)))) (q (q (q (w 0x12345d880c10c36 0x1fdc49f87f1131e 0xf1c04589010ca2 0x164c08180890792) (w 0x1ec452e8c2504ae 0x1fbc3fc898f0f22 0x248a045c6510fe2 0x10d46c940c184fa)) (q (w 0x100e055869e87f3 0x10c613c83450181 0xaa2036c3a700d9 0x1c3c0c442a9802e) (w 0x96436b872d16be 0x57431f81b70412 0x1edc65c85eb147a 0x1fdc3ed87f1131e))) (q (q (w 0x576308891d0ca2 0x113e32887f7127e 0x89c080889d1136 0x89c0ae448b886e) (w 0x3cc32887f7127e 0x57644d84b5007a 0x2242da806d1201 0x1b62a6848d0976)) (q (w 0xae416782a905b5 0x1534361877900da 0xd64048883b0116 0x9b44bc88910d3e) (w 0x226443486f71762 0x170c3178cad10fa 0x89c018850102ba 0x24fc3b687f900d2))))) (q (q (q (q (w 0x1fc44c7873b0fee 0x2ac32887ef0f22 0x10dc246848b01e6 0x3072036c03d096a) (w 0x1b444a408b8a9a 0xf045b485a680db 0x4041f480310b62 0x2d2430780350156)) (q (w 0x1fdc49f806d06e2 0x10dc21888ed0caa 0x1a6c33e80c081e7 0xdc405580f304fe) (w 0xdc40558d728183 0x10cc44840c18182 0x28342048c9681e7 0xc43088ab10782))) (q (q (w 0x24fc3f887cf0156 0x1944060806d0fee 0x2bac44841019136 0x1db4449815d9132) (w 0x32154c6510fee 0x37521f4c0310d92 0x18bc34f86970cf6 0xfe469283fc8863)) (q (w 0xbfa1fcc353086a 0xfc40ed81d713fe 0x30443e41d789ca 0x1b5c0428ce083b7) (w 0x16a43b78753075e 0x21a442982b90122 0x1fdc3ed87b7044e 0x194c3f887ef0e76)))) (q (q (q (w 0x161c131889911da 0x34e42f480fb0c9a 0xc401a85a303ee 0x2d241238359195a) (w 0x2602042c0ab0c5e 0x32cc52b84ff0126 0x362c49142ff807a 0x75c26643f19582)) (q (w 0x23b415c807f1302 0x9b4048883b07e2 0x19443f7873b10d2 0x106c17f80ab00d2) (w 0xfa4218867b1c2a 0x10dc1238697010a 0x2d241ac824b0482 0x4043178cad00da))) (q (q (w 0x76c05580350182 0x2c42042ca1900db 0x2ac042862f00da 0x2161e08aea80db) (w 0xf4001806d1139 0x22e4188809e80db 0xea449040c19176 0x75e079889a8203)) (q (w 0x367a04fc615013d 0x95a0edc855075a 0x2540dc42418a92 0xf2412041b984ee) (w 0x113c2f5822a8483 0x224c44d86510fee 0x92e44e8895007a 0x1084289867b0e49)))))) (q (q (q (q (q (w 0xd9c34f8697006e 0x64a17fc0ab00da 0x1044006867d15ee 0xdc02980ef1cfa) (w 0xbfc31680539292 0x178a077c06d0156 0x64e491867b03e6 0x64a17fc06d006d)) (q (w 0x3bc12541938842 0x18b40c9869681df 0x384036819e8327 0x252407780ab0496) (w 0x67e3168b1081c3 0x3bc12580ab01c2 0x2441fc883a81c3 0x21f437b826d1122))) (q (q (w 0x2d9428983591132 0x1db4070806900da 0xf405586510fee 0x38dc21b83db10d2) (w 0x38412580ab0806 0x23f474e80448123 0x16cc0d189431762 0x9b41208a811006)) (q (w 0x1fec44c808b10fa 0x1e443fb893f0fb6 0x1fc44c7848d0fde 0xe7c4c940458ca2) (w 0x11443440ef8f32 0x24407084370c1e 0x1b46c2869e808b 0x271c07740918156)))) (q (q (q (w 0x19443fb893f091a 0xd4c1fe889081df 0x25427d845b086a 0x27d42d98197059a) (w 0xbfc3ce860f007a 0x183c03480ef07b6 0x1fdc49f80e10122 0x2ac0228651086e)) (q (w 0x1140368d850496 0x31bc1554045912a 0x144c2f1867d1b96 0x38dc3ce80330cf6) (w 0x108434f8c270d2e 0x15340dd40918c5a 0x29b4543814d074e 0x1dbc5af82bd0072))) (q (q (w 0x123444c88531762 0x2ac03680910892 0x24fc3f8898f0f6e 0x1ec43f787910fee) (w 0x224c44a86510ff2 0x92c0708045007a 0x21f41368c748123 0x186c01f40e190d2)) (q (w 0x2440cf8044807f 0x11644e824b0156 0x1b402286351691 0x4ec14189808123) (w 0x1b401b8091027e 0x2f92048c0450156 0x161c07640ef812e 0xf044c240ed9c4a))))) (q (q (q (q (w 0x1145a4860f033f 0x208451788528483 0x190c43482bb0346 0x254444c887d04a6) (w 0x1cc43ed873b0406 0x1fdc3f789230cfa 0x37644af80570fe2 0x3407684ff05b6)) (q (w 0x10d41a9807f012e 0xf9c4d084cb0846 0xdc08e82411b2a 0x19ec307806d00a6) (w 0xf40228b490d36 0x2602076c0910156 0xdc07680a1033e 0x1b40228b490c1e))) (q (q (w 0x2e34610885281db 0x1b0c3d485610b22 0x226430c861b10fa 0x1ec43f88731130a) (w 0x67e16d8dd90ff2 0x16d430c8d5110d1 0x15454287f7127e 0x80c0cf8e250d9a)) (q (w 0x140434084b50782 0xb6c49184370276 0x3bc1bb8dd9023a 0x14c71b898107aa) (w 0xdc076813f0122 0x16c402280ab00da 0x37643fb893f0782 0x26041ea80ef06ee)))) (q (q (q (w 0x4fc04880531c6e 0x2ac036803701da 0x17a47314053808a 0x38dc69885e11c4a) (w 0x3b609d813f0d9a 0x1e0430085ff147d 0x26b444f866f1ba2 0x10dc2b280ed02b6)) (q (w 0x106c29e811901f6 0x4ec3f889ad0a26 0xf54077803d1bb2 0x4fc4fd8e371302) (w 0xdc04880531ae6 0x21f402280ab00da 0x1b401b809113f6 0x1fdc49f8af300a6))) (q (q (w 0xf041ea80ef1bb2 0x35cc71b813f1302 0x11401b805313f6 0x24604880ab00da) (w 0x14c04883771ae5 0x14e03680ab006e 0x24645c86110181 0x76401d85eb108d)) (q (w 0x30c06280bd082a 0x132c54a81971246 0x183c23685b31302 0x24fc2dd806d1692) (w 0x11405586510fee 0xf040ae403b80a6 0xd1413c82a68183 0x31405e82d503b6))))))) (q (q (q (q (q (q (w 0x3044c084cb00fe 0x1cec048803b06b2 0x19443fb87ef0eda 0x2ac022803d061e) (w 0xec2728eb08077 0x45a01dc053008a 0x2da2048c03d09fe 0xec04883d10e02)) (q (w 0x14c01980450156 0x1efc1bc8b488077 0x2ac019806d0076 0x94201dc053008a) (w 0xf2c3b187730bd6 0x1f3c1c1889b130a 0x7bc3f885a50f6e 0x2bf432883dd03be))) (q (q (w 0x19f404c84ff122a 0x11b44c084cb1246 0xdbc62c869b0c1e 0xf422484b50a02) (w 0x2ac01d8053008a 0x240c05a8d1080db 0x2ac019803b00da 0xf44154403b80a6)) (q (w 0x10840c983e70782 0x114055803d0076 0x1ef450c803b80a6 0x1b601d8053007a) (w 0x14c3df803b1621 0x227403680ab008a 0x1166f08e6a8077 0x3a9a01dc17d0075)))) (q (q (q (w 0x2d82029c03b0d46 0x146401d406d905e 0x2082055c89f0123 0x1a6a05ac83b05c6) (w 0x285c05540bd86de 0x32b2055c89d1136 0x24425140c18c5e 0x144c26e8c728123)) (q (w 0x4fc09d89c31302 0x159c5b0806d006e 0x33fc0cd406d8076 0xf4048806d035a) (w 0x14c68080ab00a6 0x2274055803b0ace 0xf6450803b82fa 0x14e090811f0571))) (q (q (w 0x221a036c613192d 0x147c29488850a8a 0x2ae31683d48123 0x3401b862f0ff9) (w 0x133c2bf8581009e 0x1a440a240c38996 0x12543c640ed8d1e 0x268c67b868c81f7)) (q (w 0x47e2968ac0822f 0x57635381218cfe 0x1d417b84ef0dfd 0x118c237859e82fb) (w 0x16441cf80788327 0x1e443d88a6d18d6 0x1fc43f787f9131e 0x66e6c888ca80f3))))) (q (q (q (q (w 0x230203cc54100f1 0xb7a0cfc48f091a 0x111c29b41a38076 0x161401d858a835b) (w 0x76e1e783cd03b3 0x7620f7c64b0739 0x1e6c25442418282 0x94675081128497)) (q (w 0x352141c67d15e9 0x70c0e682c504a2 0x1cc2778ce90cd2 0x357206ac27705e2) (w 0xd1c59941c3837e 0xaa635382518cfe 0x360215dc3f30039 0x1f1446e42bd8d26))) (q (q (w 0x8240db871085bf 0x6de2d5863f19ae 0x3322171c6051665 0x13bc1af42ff8bf2) (w 0x25746dd84ce861f 0x12cc6c180470012 0x2429883b886a7 0x278c6b1435f8146)) (q (w 0xd7c1b3c0330282 0xea637a895c873b 0xbbc1cec353073a 0x88c33381b105ea) (w 0x13641d443d589b2 0xf9e354889a8753 0x2a4c2f58a4f0f5d 0xf9c46e88b111c6)))) (q (q (q (w 0x14c433d83b911ea 0x1a9c350853f16ea 0x16e428f839f07aa 0x358c29886aa87cf) (w 0x384401643e787ce 0xfc63e38b8287d3 0xfc404887c71679 0x1fd21fcc8a10166)) (q (w 0x18dc1fc440387ee 0x6cc6b181d30782 0x1a8450980310282 0x6c52c815f0fd2) (w 0x384432581910466 0xd4c1ea865d0cfa 0xf9c59a84d90b72 0x228405983f087f3))) (q (q (w 0x2dd41e08c730bbe 0xfe44ae84cf0a7e 0x64470882330c96 0x2cd433e867b02be) (w 0x13641f383530a3e 0x19742dc86a70d42 0xa240e2415f87aa 0x21f4201889a838b)) (q (w 0xf0435088a1038a 0x146a1f3c67b18e6 0x189c44c43f1850a 0x2cc3e3868507f3) (w 0x385c1cc800c8807 0x17ac3ea44119b42 0x238c23f874d0b62 0x104420188dd1162)))))) (q (q (q (q (q (w 0xc3c28f867b07ce 0x1a9c1e08c730d56 0x16c2187c02b0d42 0x2a2c3d885a9146e) (w 0x18f43ec87df0f72 0x11fc471874d0bd6 0x119c14881c487cf 0x9c4848b890b12)) (q (w 0xf9c45841c58a3e 0x2edc52443e791ba 0x205c3ed88911132 0x7141f380b316fa) (w 0x132c04980970a7e 0x1a9c26c830f099e 0xb2a049cb350d42 0x162423c837d038e))) (q (q (w 0x11ac3f4851f161a 0x2646008a0b0752 0x19740af862b0126 0x1a9c35084d90b72) (w 0x13641ce409387aa 0x205439f839a82bf 0xe0457488a11706 0x28c2c480350cfa)) (q (w 0x1a84353853f0282 0x2cf404840a380fe 0x1cfc40a87c50123 0x16945c9860f0736) (w 0x19ec4fc864d1142 0x1c04e804f006e 0x7166c4807f0d42 0x1cfc40a809116f9)))) (q (q (q (w 0xfc445080b30736 0x3433e867b1b42 0x24639a807f0d42 0x71433e821f06f5) (w 0x24404e804f006e 0x1cd41d986a1005a 0x28c6b1805b1b12 0xf54299815f076e)) (q (w 0x263433482ef059e 0x147c049871909b2 0x22842228b82809f 0x57c4b883c10123) (w 0x3a1204ec95d0a7e 0xedc1d9809d1ab2 0x147c2c4813d06fa 0xf44350895d0d4e))) (q (q (w 0xf54027815f12e2 0x13644c6866905de 0x242027c0930e32 0x16c29f85a50522) (w 0x374c4ae864d0782 0x1c00480470096 0x360c2988b3511a2 0x1a8402784b30a3e)) (q (w 0xbbc4c6871907aa 0x12e26c80930cd2 0x133c265814106bd 0x27e46838326809f) (w 0x278c01982b680b7 0x1be405c40918752 0x2760cf8b408127 0x21f2051c3ad115d))))) (q (q (q (q (w 0x67c45940b987ee 0x263c6cd409d813a 0xec04e415f875a 0x2414252419f9322) (w 0x306a187c8b7038b 0x11c369435f8ed6 0x123c18740478f3e 0xdee31388a0861f)) (q (w 0x14ea1cdc0270a75 0x16fc2f8439d8886 0x21ec01d8870876f 0x225a1eac54b0a82) (w 0x8a401643e78076 0x46c2d084430726 0x188c2e34229837e 0x4540a943f7881a))) (q (q (w 0x234a208c59f0807 0x105645a83ad1956 0x11e45fa81350225 0x1a12089c2f704ee) (w 0x38e25383a701c6 0x6b220dc061094d 0x110c25944219676 0x10c61328cd48847)) (q (w 0x10de631855515f1 0x942222c48f132d 0x1a8c09042e385c6 0x41c108833e8243) (w 0x134219fc2970526 0x33bc04c81c70576 0x71e1fa84e70226 0xfd654989e514e1)))) (q (q (q (w 0x1eac3ad89870d81 0x123c227c2790f5a 0x197432f840688b7 0xe7c02a82a71912) (w 0x1b02235c4a5094e 0x11ac3c289870eb2 0x224422d859108e6 0x225c2a2848f07ea)) (q (w 0x116e13c80031126 0xdac1e58449006d 0x358c66587630416 0xf040cb86b710d2) (w 0x275c4ea8199152a 0x225413c83dd0c2e 0x206454587b11746 0x12c41d87c5102a))) (q (q (w 0x125424e849b112a 0x22642a2834508b6 0x82e35088a10d4e 0x26cc195816d18a9) (w 0x21a403f80d712da 0x1d6c07d8c630a0e 0x9e440a88130f2a 0x1a8410644498a8a)) (q (w 0x98407d886888d7 0x20543ca84eb0892 0xa9417583808893 0x1bf40258c8b06fa) (w 0x35c44a832b043e 0x204c3ad85070892 0x113c549889108d6 0x116c13c85450416)))))))) (q (q (q (q (q (q (q (w 0x226435088a11042 0x116a105c3450d4e 0x226435088a10a3e 0x225a10fc3450d4e) (w 0x2052105c21f0416 0x123c30b868502f2 0x224c02a88970a8a 0xbdc22a82a70006)) (q (w 0xd1444c88a10416 0x5e635086a704f2 0x11408c81690ead 0x1dec10c8b35005a) (w 0xd1433f844704f2 0x9c08c8756808b 0x1074024845c82d3 0x1c0b48a9d005a))) (q (q (w 0xd1433f844704f2 0x82e28f800282d3 0x1160bc8169008a 0x1a6a0b4c0350701) (w 0x5e6613869908de 0x178c29685a10849 0x1a94331421f8bc2 0xdc2b88d00883b)) (q (w 0x1a1411d86888893 0x2a0c09b81568477 0x55e00b8bff0132 0x2282198c3310cdd) (w 0x41c5e6444f87ce 0x5fc0008c710526 0x41e25588908003 0xa4e630897718c5)))) (q (q (q (w 0x2fd2082c23b0209 0x9b4437445b85d2 0x34cc34f445d9106 0x2cec0d2860a88d7) (w 0x122e0a18b1e834b 0xffa24cc3110b21 0xff2251ca110b36 0x1641d043fd8766)) (q (w 0x312c252870900c2 0x6bc66543a1891e 0xbac64a8031027e 0xc4467944a984ee) (w 0x12e645f88b7116a 0xfe225dc5451131 0x130e45083f98006 0x13264298a291041))) (q (q (w 0x3a227dc2650e05 0x2072286c86904ca 0x214c28684fb89f6 0x225a264c4c90d96) (w 0x2f2c264850d891e 0x132605684c88a27 0x25a427d8aa11c11 0x13ee04e87850d96)) (q (w 0xeb445385411149 0x146e04e8aa1094a 0x146c4148541104d 0x2745d784c909f6) (w 0x20ac55088a88993 0x1d1449f87dd16ae 0x230c13286490dce 0x132442e887311ae))))) (q (q (q (q (w 0xdc3168513013a 0x1a6c127835906e6 0x1142618697017a 0x224c29f80030a6a) (w 0x342d08afc8987 0x2892264c9190c62 0x22cc04e8a6b158a 0x13ee45188b5116e)) (q (w 0x19fa289c92510a5 0x144c44a451b9676 0x1edc4c788888a27 0x11428988208a3b) (w 0x224c26180030a6a 0x20a41fa88228a27 0x1eb45d1453d9056 0x14342a4ca29131e))) (q (q (w 0x216c1fa88548a9b 0x12aa29ec53d0a9a 0x2174454848f04ca 0x144c213853d119a) (w 0x130c0018535008a 0x272445444ab9126 0x2a4a29ec8c30a27 0xeb46cd898f0f5a)) (q (w 0x2f2c29e854d9122 0x130c00184ab1542 0x130c2a644ab9126 0x21a229ec0031126) (w 0x14f6255853d115a 0x21cc46188ad0a25 0x12ac44984c30a7a 0x13241b782de8a27)))) (q (q (q (w 0x1e2c4c389350586 0x123c17781c50f0a 0x12ac26188cd10e6 0xc2898893084e) (w 0xb0e1fa8896838b 0x2154411848f0a91 0x130c02282c3114e 0x144c5e58893084e)) (q (w 0x7160e280030a6a 0x214c43489251041 0x185c63b42c3912a 0xc9409d838085bf) (w 0x2efc40943818656 0x225418282df102a 0x214c4498b97112e 0x1a84022809d1142))) (q (q (w 0x12ae0018535038a 0x11441c5826b1769 0x2a4c4eb86c50dd6 0x20643d888151516) (w 0x123c409875b0a0a 0x228444b84b50f8a 0x714350837b0006 0x224c25580030a6a)) (q (w 0x14d402288531132 0xe1445741c58006 0x6fc29681a486f7 0x2fa434d8eaf0c5a) (w 0x22da0d2c15d09ea 0x17ec0db44998932 0x285410241b78ede 0x104c2f589b512a6)))))) (q (q (q (q (q (w 0x114435d87270eea 0x1f3c37885050086 0x1a140b188130eb6 0x275430b89d70dd6) (w 0xe9c1d78a8b091e 0x12ae5f58c6c82c7 0x108a261c36b1885 0x2e5214fcc91053e)) (q (w 0xcaa264c26d143a 0xcc0b4451384f2 0x1864225863c82d3 0x14f63538bd08897) (w 0x2fd467789db038d 0x1eba0e3c27705e2 0x15cc01b435f86be 0x19ac1ae85be8a9b))) (q (q (w 0x3ad423781d88ac3 0x1596350869b0d32 0xa9a2a6c5710a99 0x19fa2b3c06f05d2) (w 0x1bc37f457797da 0x340c67f8b2080df 0x25140df815c8af7 0x86e03f821a8afb)) (q (w 0x19fa1a6c34d0a35 0x45424341ad835a 0xbc2ac830c8a37 0x114c0f287290eee) (w 0x22cc53d886c805f 0x2acc41b41e59102 0xa5441a430d909e 0xc364af830d1262)))) (q (q (q (w 0x1a5a229c50d1125 0x225a286c6990286 0x12544384581892a 0xadc259458590de) (w 0x132c267804f0282 0x16062c08894809f 0x162e453848f1145 0xd3e33f834f0aed)) (q (w 0xb144b58007035d 0x99c381458f858e 0x109c35088a08b2b 0x166e210834e884f) (w 0x166a2d3c62d1ca5 0x146c0a9459b8af6 0xb7441d4153890e 0x121a16ec82110a6))) (q (q (w 0x64a0a9c153026a 0x40460d44038806 0x15b434b410184aa 0x20ec5fd889a84ab) (w 0x146e4298265090f 0xcb41a4804d01e9 0x18d46a18249122a 0x2f434c846f1d6a)) (q (w 0x772026c27f06de 0x145c45845b59376 0x21cc1ea886e8a2f 0x172e26c8dde87ab) (w 0x174e29f83c11ac5 0xa1c31e847f0391 0x2a2c3e787d90393 0xf044eb8b150f86))))) (q (q (q (q (w 0x140429f844d1ac6 0x23a46fb88e10942 0x722143c20b0076 0x2a2c3e787db0896) (w 0x1aa440a8813102e 0x7266fb88e10f8a 0x14040e482871b61 0x82c01d88e90942)) (q (w 0xa1e35685f08393 0x2182225c51711c5 0x722226c03b0416 0xec10587c11bb6) (w 0x113427586628393 0xec00182870d5a 0x113600185150416 0x112c0598e8906f5))) (q (q (w 0x174c528437b9bb6 0x376c0598b7914d2 0x238c08488b08897 0x2a2c3ed89870896) (w 0x19bc40388091002 0x376c0e4837b0336 0xec10585150f82 0x426001844d0b72)) (q (w 0x4ca0cdc4eb1bbd 0x1274445413380e6 0x1acc01282050a8e 0x1d743b087230dbe) (w 0x7260258286804b 0x294a143c6a10cc5 0x5521bdc265030a 0x34c0688ea100e2)))) (q (q (q (w 0xaec1f74071858e 0xbc413f88f100e2 0x15c431940718132 0x1a9434d86990ae6) (w 0x1712068ccf106de 0x177a0aac26505a2 0xaee11a87d318f2 0x1ea1f7c4ef0cd1)) (q (w 0xbc400e82990226 0x5c464a407b8132 0x20a2089c64b0592 0x153214cc82b0a8a) (w 0x1a9434d86990c5e 0xdcc1b884488897 0x21a2226c6a50896 0xb5e410883b05ae))) (q (q (w 0xdde67f83770891 0x12fc51280831045 0x327c05344499cbe 0x171659284ca8a2f) (w 0x208c41582991525 0x5c47942999066 0xc40ec80c08ba7 0x100c5f445d7806a)) (q (w 0x1c05245fb8d46 0x17f600380f4814b 0x29a003c00701f1 0x2407a40a78012) (w 0x2600480f881eb 0x3201cc0390019 0x3ac00640498092 0x36073800c81d7))))))) (q (q (q (q (q (q (w 0x130a073c27708b5 0x9dc2b340f984fe 0x48e09e812288b7 0x30a261c79d0fd9) (w 0xec02640c38076 0x8e01181b6809b 0x1a62049c093094d 0x153434d41b78d42)) (q (w 0x159e351837719fe 0x176135805d052d 0x55e17684e502ad 0x2a1214bc5511969) (w 0x35f410f45ff80c2 0x251401d8b33042e 0x18061508002843f 0x1292304c6a503b9))) (q (q (w 0xb7c40a878902c6 0x163a0b1c545091e 0x1b922c7cb6f165a 0xddc22541c38386) (w 0x182e2a289cc86ef 0x29203dc4e700f5 0x18a461f4615827e 0x4e407a462393be)) (q (w 0x4e42fe462798ba 0x157466041398c4e 0x18a61cf897a8c4f 0x1e02318c48f0f0d) (w 0x55439e46338566 0x190e1748af08c6f 0x328a327ccf70995 0xf3c1fe465b8886)))) (q (q (q (w 0x198e179813287fb 0x2c946c480ef006d 0x13c42dc841c81df 0x1a942cc869a8cd3) (w 0xcdc2fa86768b33 0x26b43c082730742 0x302443a4337931e 0x350a1d0c8ab105a)) (q (w 0x382215fc27f057e 0x17d627884df089a 0xe864d68a210741 0x1c141d08a211189) (w 0x17d43e187c9135a 0x13a40cf84f109ea 0x11341b7868109be 0x99449b43a18b32))) (q (q (w 0x11415488590bd2 0x2304459886f1192 0x137c27884e9114a 0x376c0518d1e8beb) (w 0x21aa051c8bd115e 0x19c669088231266 0x19c445183bf10d9 0x11415485e908e2)) (q (w 0x13d401d85f50146 0x137c274819f09e2 0x183c1b783590d02 0xdc4352854d0d2e) (w 0x28e22683a10b32 0x137c274819f19e9 0x1e4c051887d0d02 0xf8431c85a88743))))) (q (q (q (q (w 0x21ac1d683c513ea 0x1db449f83a110da 0x13c43c987970f6e 0x18e44cd43a189d2) (w 0xf841f189f50162 0x13040af87690f86 0x21ac40e83ad078a 0x39e444840b190da)) (q (w 0xe84224853f0f86 0x13d42788681033e 0x1e0435284df09d2 0x21f41d080b104da) (w 0x13a4340819f0146 0xec26f84f509e2 0x57e67a886a8163 0x226a1d0c5bf0cd5))) (q (q (w 0x22444108897066e 0xec449889f077a 0x13d443e8681033e 0x28c26f84e909e2) (w 0xcde05886a506ee 0x1584448860d1635 0x137c274819f09e2 0x183c051887d0d02)) (q (w 0x153435283370d2e 0xef62cc80b106ea 0x224458e85c108e1 0x183c1de82ef034a) (w 0xdd42a683370d2e 0x13c435280b106ee 0x1a0426f84e9033e 0x2254051887d0b32)))) (q (q (q (w 0x26742ca40a389be 0x181431a40b1875a 0x5742a686971666 0x1a9405189c502f2) (w 0x92415f415d808a 0xbc42b9854d0ae2 0x34405e869916c2 0x233a068c6a506de)) (q (w 0x226a0d2c8d30f66 0x14346c642bf8b5e 0x39dc2a643379afa 0x15321dec6a50d2e) (w 0xefe34c869706e2 0x1a941df83bd12bd 0x29fc3da870c87c3 0x12540d2884287c7))) (q (q (w 0x6966ed885307c6 0xcec44f83351631 0xcd635283bf10fa 0x21041a8849507c5) (w 0x15b442983351086 0xb3c1f0803b0d2e 0x19a405186a50cce 0x25140df821e866b)) (q (w 0x75210fc6a5066a 0x14a40cf87810f86 0xcd434b856d043e 0xef41f086810cd2) (w 0x16fc20e41d58d4a 0x54a10fc1d50146 0x225219ac69d184e 0x208438187051812)))))) (q (q (q (q (q (w 0x15b42c0889110d2 0xec10f85b5066a 0x28c1de83e1077e 0x13220eac1d50d4a) (w 0x21a444a819d092a 0x1e8a10fc83b112e 0x21a444a889b092a 0xd64225883b112e)) (q (w 0x87e01d887d043e 0xcd635283bf07d9 0xbd419a82cf043d 0x28c4e2841d0cce) (w 0xcd60ea86a5077e 0x63643e826d0319 0x14a4464849511a5 0x6321a8c03b013a))) (q (q (w 0xbd44e28539077e 0x75435280a30cce 0x28c4e28869066a 0x1a9412a81d50d4a) (w 0x1a942b68116831b 0x104405f8666822f 0x1a9401984830326 0x390205fc18d0146)) (q (w 0x18340d241d5849e 0x75434d41a5912a 0x2fe0c686a5017e 0x309a0eac6a50d35) (w 0x21f467e81a5138a 0xcd41bb821e866b 0x6340ea81170076 0x28c33382cf0cd2)))) (q (q (q (w 0x32ac6d943358d4a 0x32469183ff073e 0x120c0c9846d0822 0xc141b7894906e6) (w 0x199c0ea818d066a 0xcd605186690d4a 0xe7c32682631019 0x32429683ff194e)) (q (w 0x17a40cf84830326 0x14a467e82fb12ae 0x11341b783730552 0x1a9433381170d02) (w 0xcd40ae80a30cd2 0x3260ea818d049e 0x3ad46138bd10bf5 0x64e05186a519fa))) (q (q (w 0x29fc39e872f0619 0x33402a895f0f02 0x167c29483fb033e 0xde417d832f026a) (w 0x3240c98377128a 0x19a4167833502ba 0x1a94340841d0cce 0xd6405f81170146)) (q (w 0x2fe0c681d5049e 0x20ea064ca950b09 0xdec43440cd8cd2 0x17a41288dda826b) (w 0x153431780d1026a 0x334352818d017e 0x57613382be826b 0x1534317813510fa))))) (q (q (q (q (w 0x4d6066818d017e 0x18bc43e85290349 0x19a40c680bf0a9a 0x1a940518667059e) (w 0x45c09a809d0516 0x34406441938076 0x27460187c30326 0x3340c281350c8e)) (q (w 0x63408b860f0076 0x1a940518667059e 0xc941a08d368193 0x92434a885304f2) (w 0x3240c680bf0a9a 0x3460648852819b 0xd0c07a83db0945 0x322413c8325065a))) (q (q (w 0x45c01d80cd01a2 0x92434a85710ae6 0x199c0c680bf0a9a 0x87a05fc6a50146) (w 0xb3c3348117138a 0x2fc35280a30cce 0x75a05fc0c910a6 0xc144af86e7126a)) (q (w 0x3d464640c99c16 0x21f41a3894b064a 0x14bc59983510192 0x45c01d866d0a52) (w 0x6343178249017e 0x21ac4fa886e8193 0x1c7414a40cd84ca 0x16a46e3839f019a)))) (q (q (q (w 0x201c3dc87331516 0x34dc112832f0cee 0x376c303883104ba 0x14fc167860f0192) (w 0x18bc12482430d2a 0x10742df82ef0396 0x15cc35280a30cce 0x6342a68609022e)) (q (w 0xcc20140c9817e 0x2fc0c6860902a6 0x32434d86a50146 0x2fc2df40c98d4a) (w 0x28c33382f5083a 0x2282051c0c90d4a 0x28c6e040bf8a16 0x32435381dc8193))) (q (q (w 0x34635380c8819b 0xadc57783b90965 0x1a34267856f022f 0xbd42df413589be) (w 0x3442f8866702a7 0x3341a940d189be 0x33404884df01a2 0x63626f89128123)) (q (w 0x2440c9c2ef0b7d 0x137c33385f1031a 0x333c6768dd28123 0x17c40c98666831b) (w 0x149c09a419389be 0x24606680910326 0x358c35c86e90965 0x1674293852b12ba))))))))) (q (q (q (q (q (q (q (q (w 0x33426f80d10122 0x3464a089308123 0x1a5c34c83711649 0x15040578c5e826b) (w 0x64e136847a815f 0x69630e85571311 0x72e16f8a8d13a9 0x113a0eac49518e9)) (q (w 0x1b5a0ebc5410a96 0x18f43228209045e 0x1e2418788b683bb 0x233210fc66f100e) (w 0x1364271821f001e 0x41210fc5f709be 0x2132082c2970a8a 0x19bc108810508fa))) (q (q (w 0x1eb440382990ce6 0x263c3c489870eda 0x123c25287850f16 0x20fc1af84b8820b) (w 0x41608288250622 0x11fc6798e9f0f59 0x87c44881050612 0x136427184e709be)) (q (w 0x19b426c8414820b 0x41608284e3114e 0x1a34267856f15dd 0x1a9c171421189be) (w 0x13bc0be8132843f 0x1cdc44d413385ee 0x92c2d6417d9076 0x12ca117c7b7131e)))) (q (q (q (w 0x196c259424395ca 0xbc41f7424b89b2 0x97624a889484a3 0xc920aac1550f85) (w 0x28c05f42959af2 0x11a421240bf90fa 0x178a14bc5e10bca 0x50408b42b7842e)) (q (w 0x45e26c8d63099e 0xffa15fc5bf1355 0x12425942df887e 0x2cbc57e832b0b46) (w 0x2cd41a3827f03e6 0x21a430b819285e3 0xe9c20941939076 0x23f43b98cab085e))) (q (q (w 0x1a2411d861d024e 0x19bc40089870d0a 0xa5a093c5070bee 0x12ca11dc00b0b46) (w 0x355c3724297998a 0x263c6fc8cd08613 0x12cc11483b8861b 0x27e23b809e861f)) (q (w 0xb7a188c27314fd 0x646fe802d079e 0x135c5e784b30fd2 0x79e19981e685bf) (w 0xcce23b85430b21 0xcd61d98ccf0965 0x2fd21a0c4eb1751 0xd0e13b8cef18aa))))) (q (q (q (q (w 0x225a169c2d315a5 0x46c1ce43518a2a 0x1cc57882a10966 0x151c284435f85f2) (w 0x1dc436f841301b2 0x8240ee82590e56 0x7761d984b281b3 0x826328848f143d)) (q (w 0x300423c813704f5 0x96600e8132826f 0x104a13dc61113b1 0xf5434243718ef2) (w 0xa541c04377920e 0x3aa1c0c0310066 0xdcc1938b4f165e 0x1a2415a8a7e873b))) (q (q (w 0xad63c88c25130e 0x38c4276807303b9 0x1d64534812683bb 0xcc43378801130e) (w 0x132a093c48f0bee 0x4e4267433189ca 0x199c27185be877b 0x185416243bf8cca)) (q (w 0x75c44a43d58592 0x2b342d843db9132 0xec6e043e19502 0x46c1ab43e38a3e) (w 0x31405d84b286af 0xfb65be88a0818b 0x1f6c4c3822d0c7d 0x8b630b87f70fde)))) (q (q (q (w 0x2f7c16682e7035d 0x21c35943fb95aa 0x50450940878dbe 0x100e3b988fc8283) (w 0x76401b882f0d35 0x7ae53a81ea8823 0x190a20ac2f30ea9 0xac1cd441d84ee)) (q (w 0x10be2bf8d888737 0x1cc59a867d0829 0xff40e88810887f 0x14321ccc4d70732) (w 0x1594350841119fa 0x774141444b8146 0x37c2141c1251ace 0xadc69940d181a2))) (q (q (w 0x185c0db88a0856f 0x100c209444d8c1e 0xd9e1b383a88807 0xea66fe84a91a51) (w 0x104e3ce8dfb1929 0x2a72140c28107a9 0xc40ec411f823e 0x7bc64641d9806a)) (q (w 0x11c626c87ea87ab 0x6b2082c1051c5d 0x113223bc67f1676 0x16fc5dd447986b2) (w 0x9446a447b978e 0x2dec2e48c190c7e 0x1bc33140258c22 0x8ea037c01705e6)))))) (q (q (q (q (q (w 0x14c459a851f03e2 0x35642b483f083e3 0xbce2988b350a3e 0x1d721e9c3d31685) (w 0x8ac11e83b1010e 0x1fe43d887f701e2 0x43409c40878ca2 0xc41b9863a87e3)) (q (w 0xdc04b895c88fb 0x177c72a862d164a 0x11c40158439070e 0x169a251c0a30076) (w 0x128e25182bb06ce 0x92c2d085a31989 0x328c15d424b8946 0x183c01d82bb88e2))) (q (q (w 0x37f2251c0a30c4a 0x12cc2ef85870b42 0x12a6221843906a6 0x13641cd83870946) (w 0x28c312860f0076 0xaec26c84a88947 0x376c2f480a30076 0x161c64e81fc8577)) (q (w 0xd4c6398cb30736 0xdc59283671ac6 0x376c15d862d0c5e 0x1364051803b0bd2) (w 0x59e0b381ae8577 0x271a1b3c4f71979 0x10942f144a9927e 0x99431b89308973)))) (q (q (q (w 0x14fc1e08ae08983 0x2a52264cbff11e2 0x3ac193415582aa 0x20540718a6c89bf) (w 0x38e3c98795131e 0x21a441d826d01a1 0x13d605c84e59136 0xbec022857d10fa)) (q (w 0x199c16786d50b72 0x13de05186a709e2 0x16c40cc83f71769 0x126c24e89690f9a) (w 0x1cdc2d787b5092a 0x225c1ee81998bd6 0x28c45086130416 0x120410286408a17))) (q (q (w 0x1adc35d877d0e4e 0x254c206840f0816 0x1edc3e687d700da 0x17a430987370f6a) (w 0x9ac133887d0552 0x1634429850b04d2 0x82c44b83dd1142 0x2fa102c35d0146)) (q (w 0xd7436a85b9043e 0x226a05fc4f109ee 0x227c05f84f7040a 0x13c436a85b91076) (w 0x29bc4a240bf913e 0x6643e1889b0e62 0x185c0ce826513aa 0xb3c44b818510d2))))) (q (q (q (q (w 0x214c41d86a70cce 0x14f405188a10416 0x1b542dc80bf1a46 0x227c35383dd09e2) (w 0x224c03180b0817f 0x208443e852908a6 0x123c65d40b190a6 0x3340588890840b)) (q (w 0x12542aa888e8163 0x2442748895138a 0x33441080a31142 0x78448b421f8d4e) (w 0x103c20581e303c3 0x1843e6806d12a6 0x3cc4cd87b500b2 0x17ac10f84531126))) (q (q (w 0x33441088911142 0x226c31280a3112e 0x782036c6a70afa 0x1724139840f0816) (w 0x3ce3e68a7f0b8e 0x146443e806d0161 0x224a036c89f017e 0x22444108853040a)) (q (w 0x82c29485e9112e 0x33403680450552 0x562036c89f017e 0x151409340b18222) (w 0x22842508003112e 0x2adc03540bf9132 0x228444b82990a8a 0x292c0bb8afa80d7)))) (q (q (q (w 0x1940bd40cd865e 0x1e141d7808b00ba 0x1e4c3e189350e72 0x29fc10783c90e36) (w 0x6143c086e70c92 0xb4413284971902 0x11cc533825680bb 0x14d2088c591112a)) (q (w 0x19b405f803b0942 0x49e40389e0817f 0x2fc0bdc0a31b89 0x54404a80d2817f) (w 0x34e05f8892812b 0x22441ed84ab1129 0x226427584d902a3 0x1b620f0c0bf1126))) (q (q (w 0x22542f984710856 0x9945ad80fb189a 0x26ec43482cf1042 0x2fc44982610682) (w 0x81644b866d1132 0x2cac30d861901b1 0x1ad452383ab0746 0x1d64102889108fe)) (q (w 0x20ec39987950fb6 0x201c4048801073e 0x32ac0c3817f030a 0x78457d89e10bee) (w 0xe14450803b112e 0x2c9206cc17b1132 0x103c01241e18c5e 0x112a012cb7b07ee))))))) (q (q (q (q (q (q (w 0x9d4079420582f2 0x1a242bc40f38f02 0x201c400873f130e 0x1a8c2b3804c843f) (w 0xc941f882cc84af 0x9fc124824d01f2 0xcb41a4813881f3 0x13b40374249864a)) (q (w 0x9361f8832c80df 0xba44ad810b189d 0xa6609e847c84e7 0x4a2154c53305e5) (w 0x8dc1b241298c32 0x61c0bf830c85e7 0xeb43288a610fe2 0xb5403f84d2861b))) (q (q (w 0x53216ac7ef0e76 0x9ac35d414d96be 0x27a40f98b3486bb 0xec21c2c3090cf6) (w 0x4e4163423d847a 0xba41b7845b13a6 0x116c1f443a384f2 0x32521d5c2771582)) (q (w 0xebe13b82c919b6 0x1321d8c47f04f5 0xe0407a404d8d42 0x19fc2d282190656) (w 0x14cc15483470c9a 0x134105827f166a 0x77c4a988c487d3 0x3d42838381092a)))) (q (q (q (w 0x226a1c0c89701ae 0xe0419581df12a6 0x14cc154864d0b4a 0x1d6c312827f0cfa) (w 0xfa45be88130f9e 0x1b40268b971142 0x4420efc20b0cda 0x1e543d88a6d073e)) (q (w 0x31dc40a88190f12 0x2252088c899112a 0x16e454b838182c6 0x921f4c8a105de) (w 0x27472e43f199ae 0x34e069889e8817 0x16846fd8e610985 0x712207cafd0352))) (q (q (w 0x10ae069866d00da 0x104e0d485a10825 0x11dc0d685d5141d 0xc13f867b037e) (w 0x6b657e866d00da 0xc6c1668c510bc5 0x10e403e8e39062e 0x37ec33f85770692)) (q (w 0x6a42d084130cbe 0x1ec001827f081e 0x2bf4215866d00da 0x1ac24c407d808a) (w 0x1ec445088970a8a 0x2df440a88190f12 0x13445088990a8a 0x1ec0228003112e))))) (q (q (q (q (w 0x1ae215866d00da 0x1ae03581ad00f9 0xdc2c486a119fd 0xfaa03ec66d00da) (w 0x1f4018836d01d6 0xd2c6fd84c307a2 0xc57e81a90b42 0x356a03ec06b09c6)) (q (w 0x16241ca88f108c2 0x2bf42b185a503b6 0x1b421580030696 0x1f402684e30cda) (w 0xe2c5da41ad80d6 0x141402185b108a2 0x2a2c375875b0de2 0x123c34288151026))) (q (q (w 0x15140d6815b1126 0x189402688a11132 0x225c03583dd00fa 0x12d4336806d0006) (w 0x21542a488228087 0x1ae2478545139a 0x92451381f9035d 0x1f6215800304fe)) (q (w 0xb342f180f9035d 0x14dc18b831b0872 0x38e40878909153a 0x38c25f41ad84fe) (w 0x22845cb8893112a 0x9fc12485d90d32 0x1fc021809d112e 0x11423d821d035a)))) (q (q (q (w 0x10ac57e85a30b42 0x38e336806d0006 0x22840edc2931129 0xc44b835906de) (w 0x6b4071807f0086 0x114001847b043a 0x168c215866d00da 0x76a071cafd0b42)) (q (w 0x44c03e807f06b2 0x38c350865d1142 0x10ac44b8afd0b46 0x177a03ec0030086) (w 0xfd445240e38872 0x1932089c8c31166 0x9fc0d6c2490bb2 0x76e13f82cd0006))) (q (q (w 0xe7c3c48d9b1125 0x118c3458401102a 0x2cdc01b88a1172e 0x76c1ac836d06de) (w 0x183c0018a2d035e 0x64021866d00da 0x76e215807d06ce 0x76c07cc36b01f1)) (q (w 0x58c72e41db8006 0x20543ca83d702c7 0x22845cb868b0226 0x27444b835906de) (w 0x876336806d0006 0x76c10e81ad0599 0x9fc30780f9035e 0xc0218a2d0856)))))) (q (q (q (q (q (w 0xb340cb81ca81f3 0x225c089843700fe 0x6dc4508b970c2e 0x19b4036800304fe) (w 0x76e30b88a0835b 0x6b60d6836f043a 0x44630b81111125 0x225c1b788a1172e)) (q (w 0x64336806d0006 0x64088421d8856 0x8740db88a1172e 0x1f407c81ad06ce) (w 0x19b4036842b112e 0x2f203ec0030086 0xe0445040bd8d42 0x1f40018897009a))) (q (q (w 0x1b444c88930086 0x227a021c0d30cda 0x318c44a407d820a 0x225207cc8070f2a) (w 0x41640a879518be 0x4aa088c0d910a5 0x228444b88990a8a 0x4ac03e81108257)) (q (w 0x6a46fd407d8cda 0x2282095c27f165e 0xaa444f41ad8582 0x876021827f1b8a) (w 0x7cc11281eb04bd 0x77a0f5c3470c0a 0x7ac2d2833500e2 0x13ac0ca8b35004e)))) (q (q (q (w 0x9fc32680451abe 0xd4c0ef40718086 0x193402285a5072a 0x2cd2112c04304fe) (w 0x16fc128822503d6 0x10c022827f032a 0x227c036821d00e2 0x328c17841959b8a)) (q (w 0x1c413f864d0a62 0x371444f806d043a 0x65402581df0086 0x1c66e2889f0086) (w 0x141a0cac1df0085 0x2e6c409875b04ba 0x2d9c195835901ae 0xc2433e8b3503e6))) (q (q (w 0x1c426c8b97032a 0x225c450804304fe 0x1c66e2889f00da 0x3f45de842d0df5) (w 0x1ec421b85930b22 0x206438585050a0e 0x3f62a2849518ee 0x5be0b6824d02dd)) (q (w 0x2d3c2d181fb12c5 0x332c0b789b2832b 0x5be038836f04fe 0x274c091810f0bf9) (w 0xe6c0ca816f06ae 0x28c021827f0552 0x6ba0b7c07106de 0x4e41668195848a))))) (q (q (q (q (w 0x9fc48a89d3021e 0x654196410f86de 0xd5c66589b30272 0x9fc1cd810f0236) (w 0x5bc038836f0146 0xd1c13e8036821f 0x2cd4184846f0532 0x43c35081b7017a)) (q (w 0xdbc021827f02de 0xc2402640bd80e2 0x13603880430d42 0x201c3ca8b9f1129) (w 0x274c19788970ce6 0x2cbc0958c5d07b6 0xb1c03f82710146 0xdbc13f80bd05de))) (q (q (w 0x136026889f00e2 0x4e4013810d03fd 0x9c4163804d0c76 0xdbc05e82ef0a22) (w 0x10a026c27f00e2 0x3242021c04d07c6 0x1362ee85130872 0x3242038c5a71875)) (q (w 0x2f628985e3088e 0x2f40f983150ead 0x38e409f804d00e2 0x10c0d48c9d1cde) (w 0x108a026c279165e 0x13bc21140bd89b2 0x227a054c0bd0152 0x43e026810d8222)))) (q (q (q (w 0x44608782911669 0xc2209cc6a10611 0x1774195810f0cfa 0x43e6468e510222) (w 0x183c44a82e501f9 0x17a444c85e110a6 0x13bc1ed821f0cde 0x228444f830509d2)) (q (w 0x5ec3f540fd8086 0xe4c20f894901fa 0xf8c44b83590832 0x2cbc18e85a1009a) (w 0x228207ec89f021e 0x1c42f4837312ce 0x3f42f385e50c1e 0x16841ac8043113e))) (q (q (w 0x3f60878b2f063a 0x1794204825d0a09 0x1a24409875b0cf6 0xc2409c8b971142) (w 0x225c1ac80fd0a52 0x2cbc18e85a107c6 0x2ec33340fd821e 0x6344a485890b3a)) (q (w 0x1fa42598d63099e 0x179c1c98397083e 0x3f426c837d00e2 0x43c59785a1063a) (w 0x13602683e30086 0x3f644f89491b89 0x14ec20b84470bc5 0x37d407e81690146)))))))) (q (q (q (q (q (q (w 0x10c09d8071001a 0xc840d4831f165e 0x5a425c40fd809a 0x3f409c89090a62) (w 0x6a46fa800d00e2 0xc7c190813b165e 0x14ea026c043009a 0x192c5b380fd8192)) (q (w 0x14ea087c04d005a 0x34e43e984b309d2 0x13463d810f1ca2 0x111c21c85e2821f) (w 0x16a087c10f0223 0x356432585a10092 0x10ec4f485e11922 0x5a448480fc82d3))) (q (q (w 0x43c0268c7b0222 0x2cbc6fa832c821f 0x192c4888c8c8223 0x13421d810f0222) (w 0x5a60f98d4c821f 0x214c24a84310891 0x12cc27584ef112a 0x2f469b844307b6)) (q (w 0x12418d802d0eae 0x225c0f98869001a 0x13421d8b2f02d2 0x38e20b7c10f0086) (w 0x39bc02d40a98152 0x10c01980a900b7 0xc9c08d802d165e 0x43c0f98b3502de)))) (q (q (q (w 0x16a054c04d0876 0x7cc59a816f165e 0x12fa02dc10f009a 0x19ca0cac49519aa) (w 0x90434f88a101f2 0x16c71c80bd00fe 0x34dc016889f0152 0x225c0f9811b166a)) (q (w 0x10ec597810f02d2 0x1340b78327065e 0x1fac22380e280b7 0x7cc59a810c8153) (w 0x16e02d8279021e 0x244265850f0735 0x24626c83b30722 0x234412580d9098d))) (q (q (w 0x2441ea84b3079e 0x31ec0168909113e 0x193464e8e510652 0x111c2e885cf037e) (w 0x136402d804d0b9a 0x246c1cb83bc8123 0xca43258c8d1c2e 0x3f2071c1f3064a)) (q (w 0xac0d483190222 0x244071834703e6 0x199a07cc04d09b2 0x132c10880c50b3a) (w 0x8a41cb853b099e 0x192c6468e171236 0xac02180f913f2 0x244071834703e6))))) (q (q (q (q (w 0x3a1a062c04d09b2 0x12459785a10832 0x78457088a081f3 0xdc04b895d0a7e) (w 0xf4c72a8ccf0782 0xed420c827907aa 0x16c3078b2f0b42 0x244062802d017a)) (q (w 0x32345528e5081fb 0x2f407c80fd021f 0x16c02680c5005a 0x1622062c0910352) (w 0x34dc2e2809708de 0x395426784cb0a42 0xecc1c98391022e 0x1fa401380290b42))) (q (q (w 0x34087409789b2 0x6a404880c5012e 0x24602d804d0086 0x1fa41cf8b350261) (w 0x5144aa4097804e 0x160c256811507aa 0x17940b48b2f1caa 0x25c277851709d2)) (q (w 0x13402d810f0b42 0x43204bc0910086 0x2cbc13c80970272 0x25e026805b021e) (w 0x16c04b85db18f5 0x5ec0364097809a 0x19f45a98b34818b 0x5a448d40f98612)))) (q (q (q (w 0x16844b1832881fb 0xf541e0880e8223 0x7cc2ed802d076a 0x31407c889f0222) (w 0x3f404b8b2f0c1e 0x25e026805b021e 0x3e625983b50a75 0x25c2e881bf0651)) (q (w 0x1da04bc05b009a 0x2af401e40778fb6 0xf644f83db0a76 0x1454450808f1579) (w 0x242444f803d0146 0x1342f48c7b088e 0xc8c048805b0c1e 0x1a1201ec097165e))) (q (q (w 0x22845cb8509190a 0x16c307853b0272 0x35c06288970122 0x179420c840901fa) (w 0x2cbc19185a1007a 0x2cbc1918c7b012e 0x14ea01ec097009a 0x14c42ba408f9ab2)) (q (w 0xcbc4508b97011e 0x23c29480c8811f 0x3ac2ec85a7064a 0x3234728800d1bea) (w 0x1340d48097007a 0x36048805b0c1e 0xf64498c0f112d 0x225444c805d1075)))))) (q (q (q (q (w 0x136449809d10d2 0x2c1c35080ff0d35 0xc29f8b9700b7 0x134429405d801a) (w 0x3400180450086 0x13600681c500ba 0x228202ec00d07f1 0x16e29f805d00b6)) (q (w 0x4d407f81e10d35 0x99401e405d8d42 0x16c3e2881510a6 0x22840218869008a) (w 0x34001804d00ba 0x2fc0068892807b 0xf601e889f001b 0x3601e800d00d9))) (q (q (w 0x12cc1dc8391022d 0x202201ec4d9017a 0x17bc026c66f00ee 0x206c07d884080b7) (w 0x1b607d882080bb 0x20c0ca4077912a 0x224c247851a811f 0x10c43480d3008a)) (q (w 0x2460018897001a 0x227a04bc04b0191 0x10ac02580bd81b2 0xcb40918c828193) (w 0x13644de804c81f7 0x3444f86250bde 0x214c215804b012e 0x246048804d8192)))) (q (q (q (w 0x193416f817501f5 0x2524429803b04f2 0xe6c06c805b085e 0x1ee42d4839f0966) (w 0x1364312866f100e 0x371401d866d018a 0x34048804d0bde 0x214c0aa883a812f)) (q (w 0x21a404b889f008a 0x34312804d0086 0x6f2026c09109b2 0x224c06d81250d9e) (w 0x11444f80bf0bda 0x34021889b10a6 0x364022c0c5009a 0x1a844ba88a08123))) (q (w 0x21a402282650cce 0x226c06283db0086 0x225c0268895092a 0x208204bc00d0416) (w 0xf6c04b82f9011e 0x227c1058897112a 0x114132804d0122 0x23e062804310d2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6247190154822971281194417232568344),(1,16711901396),(2,224854557343762),(3,981886984288174235),(4,981891933634003099),(6,16712032443),(7,136904231837908),(10,1144037462735388731),(17,13578406980193733632028),(18,33618574564460443728453314379588389556392676392994),(23,2576101250941131395784070798860322),(28,13020446739),(29,2089179),(30,75263565330339045240406164),(31,24025423919),(33,16711639223),(34,16711639092),(35,524942193923226597285644402839),(36,106663500800149),(37,1139547609352544425),(38,16711868603),(39,626462949805720937454579925144),(40,196819762470959),(41,11437233557518980227103),(43,74961075566974061912588440),(45,1053965471529803886),(46,846815670601340099934038712360),(50,1531270608053510173),(51,1153058408100200601),(52,128108004597946),(53,60452932493214963032875093),(54,12618257546893115187255),(55,8265100722255575720089),(56,1076489516377096350),(59,12618536800306984607799),(60,933476914734918036279056326741),(61,616561847343072620913102225561),(62,5152348604197513977755012401791101),(64,24025358371),(66,1477290085694742601),(67,164714612135303803259391174949779546587159),(69,12618009843415447429151),(71,136903694704809),(73,25692699185058131325648904),(74,68010047175525681025196168),(77,9297996742058094010394),(78,119861130461267),(79,66527634923599),(81,17114800353),(82,963859941059395735),(83,963877534856052887),(84,5111756550611651627452517834203332),(85,9408915967108852539586),(87,106398090135932982180126741),(88,123156108083349),(89,15704514671),(90,92369178271801),(91,129758010237125),(92,139650460467263),(94,16913473589),(95,16711131221),(96,1148547112495407279),(97,631420452397408125588453474483),(98,2040033),(99,1067452629435916436),(102,1121496924676923453),(103,64079931448118265894387796),(104,3947882485740757991465),(105,16913473748),(106,75263897371723026096529561),(108,16711131189),(110,27505866598602031528951835),(112,102266796187730),(113,4787230563570185563709720277393564),(114,1013431976378949785),(115,968378385771700377),(116,382851051860410393),(117,873801142920011931),(118,77682892826165798889537686),(119,9408807868623234646169),(120,8121057348),(121,8458787376444641308950487441563676),(122,981891931754954907),(124,623989487689483388550894551188),(128,446464590070512387798063428206291318964249),(130,1724996311537377302),(131,109956867702834),(132,136904902926505),(133,116558635663509),(134,16913473716),(137,67707742059755859945939030),(143,9445872505652732403868),(144,1148557009039925429),(146,1121513418693976233),(147,3440765),(148,1765604575425699937),(149,1058464122482909335),(153,9187487472134024011912),(154,1153061708313059515),(155,75263897380746718159773832),(160,1004402784475480215),(166,58492969240449293912616488058944323608),(167,25301082206),(168,1008923977697730651),(169,1121524413743177909),(170,7969952767039987163177),(171,8265109729454964678809),(174,1053887396741292073),(175,15385485377460301791291),(177,56828837780407362658000340123959091282),(178,15975105570906134839331),(179,95668787273893),(181,70124376051731828506411144),(188,1153061706232447158),(190,195728774594613),(193,3136257270044453732370),(198,65289927250953363277414549),(201,6715371517390824628280),(202,423388398590771222),(204,33249408052501228214960169),(205,76776087826061569021255864),(207,117661972283475),(209,16644907227),(210,572023679237087288),(212,15772115107),(214,139653680971814),(216,1153058408100077721),(219,1148557009912447166),(220,855784546662342809),(221,886388644986017123067207319570),(222,196824796561515),(225,1153060608600088757),(227,628948803854353911523508134041),(228,76775977069035933232963753),(229,69825095983142),(231,123158725075038),(234,66526561099826),(235,6510338135),(236,123160269340847),(237,2080879),(238,959377233696678041),(242,529902416745590835237903548441),(243,52178243255080958149180773441946755098),(247,909835989534924979),(248,1139540463869141155),(250,13208724541322499899462),(251,8781713157804248031390),(254,71335294344902343740719266),(256,572008835225968695),(258,633902378470289159619710763190),(260,66526561083412),(261,16980582619),(262,25637666910),(263,46734747664434),(269,9187302806953491521559),(273,1153058408100339881),(277,28522151983),(278,207266465546287),(279,126037305920902459894153284),(281,846777347407683748),(282,13624737989),(284,9408839380075791401135),(285,8707921668563799457955),(286,871607714227388233341081264194),(287,6936791021113813442668),(289,972894630923747476),(293,631425591549716674668144427161),(296,1121523864859762841),(298,1153061708313141463),(299,1148557008301416631),(300,75263897371732371945357465),(304,1121515067961434281),(313,626461739957447017302272155812),(317,544994935721033784),(318,9408686257138100986029),(320,7896035226495579611288),(321,9335174014715727093913),(323,1148557009912398040),(324,1058453127299514548),(330,7600905337914900496554),(331,7969952814328316182681),(333,9408663734191960432790),(335,7969952810479555911861),(336,1121516718034165913),(337,1400721750908461150),(340,1139527816263909539),(346,124826276771591383948083255),(347,71939794188730202729193658),(349,631425591549626601575212580973),(350,636378257441902125869734109334),(351,9187446939738652999848),(353,7896026217646117339221),(361,38386863026392951834222614),(362,933473892937157070139077091381),(363,100066833662009),(364,100066833408057),(365,100065759666233),(366,98967322034233),(369,1153060608600187067),(377,2877975834164675797022),(382,9150544428997608276117),(383,26039132188),(388,1153060608600088763),(390,66526158331957),(391,71032361855178190779555988),(392,227054654545955),(408,999917328266739865),(409,193520556793935),(410,65289853477496115269173400),(411,9445881522748464570551),(412,4685968442363786805298),(413,2064493),(414,11437553315291949621270),(415,6247289200000490015721345511735332),(416,1121513418694000809),(417,64986552030363692142182553),(422,1153060608532717725),(423,633901773380077455012087152820),(424,15101239386),(425,616559429491437895255252697240),(429,6368941558291520307449680810426386),(430,1787965339506991138),(431,5111783781967600917436921776775321),(432,210015244214319),(434,2877975834164675854366),(436,111225824470493449666609198),(440,15053020588593549762626),(443,115460680878412492402704443),(445,486433843424174121),(450,76473339799267404219383995),(451,16913375404),(452,67707815720608279433494664),(454,138543968510005),(455,12214247475),(460,562089765457616765759111241897),(461,138553499271341),(462,9408897926870947217567),(464,9445854472009950863528),(465,77077064627628293817278617),(466,4612122919273658540085),(468,41376562331878459771899134345670221973),(469,76472085190970317695426713),(471,64079857665652720261070998),(472,4464598513427849748536),(475,9445854480258301493416),(477,824258248618221716),(479,1153058408234418344),(481,1148548761762652311),(489,8670987646370668118211),(490,909835989534859443),(492,227061634859090),(493,15034138719),(496,108202919531048934475808786),(499,2089050),(500,628948803005659559593171968085),(502,210023768473694),(503,1121523864859771033),(504,275403362943887629995807738949031346396971123201114151),(507,1630362445917413455),(509,57430728755275264261636246),(510,70125667499479366492561603),(513,32039412254177979615526942),(517,103371201321353813714255956),(520,9445881506803935199390),(522,6936791018366443921556),(525,1531270608053313561),(526,959370087005331609),(528,1067481769581428948),(531,9335174015815238623358),(535,1148536116775346377),(537,195720251088969),(538,15034097867),(539,572017631923200022),(542,11274739751),(543,9482765981702570713241),(544,1121514518205628585),(546,27506198594956063894962201),(550,139104932577391),(551,1032282),(553,14631469139),(554,7859159754946901352601),(556,67103352950425747769720981),(558,963872587053187123),(559,70125962651883197200629896),(565,631421359829732681397136998572),(570,544985588395606066),(572,139104931930175),(579,1053934677284806706),(581,118210789105823),(591,206720266993785),(593,631425591549626601575212580975),(596,28522897518),(597,436900847009062985),(605,123153825914971),(608,65289852851419342617092137),(609,8670942610373790417079),(612,7969961814377993592942),(623,58639912860837070832418975),(624,1013428126947401881),(626,8633895973991389552696),(634,76775423459525046187810872),(637,67707889642722253060423764),(646,140754603065503),(649,846779546430947482),(651,1017931175744962711),(654,1878060423946084380),(676,60449870072466858108690457),(678,140202833862830),(681,188022595969103),(687,29017724957496355705962526),(690,77078356174458872030478526),(691,1148557008972816567),(693,123710025162926),(701,1153061708111732919),(707,15772065955),(709,981901280421765192),(711,42207532678108238854517381982695260312),(714,235300991754293),(717,42540468506031606876929577428754817204),(723,140203773485214),(727,481930243662561321),(738,1148536666665304238),(741,76776087826061569155571896),(745,65289410674559257953902742),(747,9408897946663968497839),(760,1153058409375523029),(761,218259165700130),(766,981874339568910491),(767,4464494916889773056025),(768,136903895982233),(773,69825498669129),(785,210030746918991),(786,1917039),(787,14094852773211485650975),(788,13221437476),(789,9335020892327054221465),(792,66526561083465),(793,1878046128818544679),(804,28991701042),(807,9445881505704557863063),(816,7010587002960048496790),(821,1153058409375260853),(857,213859441066002),(858,563010433809391689),(859,216058464321554),(860,810733705035440277),(861,218257487577106),(862,128655075156022),(863,222655534088210),(865,224855362748446),(866,229253677752355),(876,217708402933788),(879,213860246470686),(881,217708537167902),(883,28454830130),(885,28253503538),(887,3186967),(888,1558297154224300058),(889,16980287578),(897,28723265586),(898,3514711),(899,69825297244233),(906,53332153114697),(907,1053965472335724654),(920,3416373),(924,3547445),(925,3383607),(931,58829375586354),(933,3416379),(937,13134568215973757943826),(939,75262569062031781549850772),(941,3416411),(943,3318085),(950,3481929),(951,23891189805),(960,27985068082),(961,9408911456362869244086),(963,66526158405705),(968,3383639),(970,3449175),(974,13020618931),(975,6789217068525479542932),(978,210570838917193),(984,3514721),(987,3416421),(988,3449189),(994,25636626526),(997,1153061708111790263),(999,3416427),(1001,9298230999067840258243),(1005,3481969),(1010,140201558532279),(1012,118761551593629),(1013,76170591758970140204040388),(1018,69826169585726),(1023,103366442524835),(1032,65289853509024612403929224),(1060,111232391520391989704376360),(1064,1144042962440544340),(1110,1153058407294886057),(1130,1459212463790161989),(1132,229254282010674),(1141,98964167139383),(1146,1071986469458452675),(1147,66525956866098),(1149,1024121),(1150,215509513912350),(1151,2877989338365145890834),(1158,2941049),(1159,2809977),(1166,24025849894),(1167,216059135492124),(1170,3468379745757912539161),(1176,11437260579666835947561),(1182,186926976639058),(1183,3481959),(1185,3210084785883971903511),(1187,66527634686008),(1188,140201558532283),(1193,199018987479082),(1197,1139515171880214682),(1199,102266796671027),(1206,1121496924677259414),(1208,968391031363518614),(1213,8120729636),(1214,66527835914278),(1215,196819963994185),(1217,3088753),(1218,8121073734),(1219,3383679),(1220,572023680512278584),(1221,139102516650165),(1223,3416405),(1225,66526158405700),(1228,59379332825161),(1231,824258248953872534),(1234,216059739791394),(1235,1153058407294869673),(1236,1153058408234655928),(1237,1121523864994226360),(1244,23891779620),(1245,136902687924377),(1248,38387453335714659312222246),(1250,1153058408301519029),(1251,24026603630),(1256,14093884482798926389303),(1258,24026013734),(1259,24026013766),(1264,3113085),(1269,1558298803491758106),(1270,1585320401457192992),(1273,27505239355246035083657239),(1274,196819964059721),(1280,1585320401255981088),(1281,69827109306430),(1282,68727597391925),(1283,544982289659494420),(1285,968391031162069145),(1289,819753549076562071),(1301,544987237797478473),(1302,15772082339),(1306,23891632196),(1308,614082641722238621718240624804),(1309,195720318197837),(1313,195720318132297),(1314,227054654545973),(1316,1657385143260422217),(1317,1121499673590669476),(1318,1720444883825336407),(1322,128655881027746),(1326,186922815889428),(1330,140754602934383),(1332,210015244607582),(1333,1585320401255981129),(1335,11364045560524539576356),(1339,210569899286622),(1343,27716632626),(1344,196819963797539),(1348,206716306645045),(1349,3449191),(1352,495441042678890537),(1353,193520556818505),(1354,196819963797545),(1360,1153058407294771353),(1361,1153058408234393753),(1368,24025849926),(1371,1531273906789720089),(1372,8523817054),(1373,7933027799882651680919),(1376,139101912670389),(1382,3210053249690054672402),(1386,15168102581),(1387,2877899259225504448536),(1388,495447641896403014),(1389,481936843014291529),(1390,1540278906820042774),(1401,24026931270),(1405,1024036),(1406,15168135351),(1412,23891124260),(1415,23576045938027306682605586),(1426,140202699579566),(1431,15772180658),(1433,16980385964),(1434,16980287660),(1436,69826370912318),(1442,7969898772228406386757),(1445,8191327264457543295155),(1446,1139515171880214698),(1448,69827109331035),(1452,8670825501939333480623),(1454,1720444883153936415),(1464,1720477324451766382),(1467,3136257265096450080786),(1470,210022425419870),(1473,1720477324451766366),(1474,122609909424322),(1483,1144037465285902431),(1484,981902375034560607),(1486,98967321780281),(1487,1540282755714834454),(1489,193527469056094),(1490,25703366706),(1491,25300713522),(1494,8265123247402617921620),(1496,186922681647181),(1499,1917037),(1507,1153058407294886041),(1511,968391031027835033),(1513,1153058408100192409),(1516,1585320400517308441),(1517,210561980129335),(1518,193524851810398),(1519,1022421581367271574),(1520,38386272807148185243189276),(1528,27506124907062259125338139),(1534,229254281846834),(1535,999917878961954969),(1536,999917329071923353),(1538,1153060607123488874),(1539,229262402215986),(1541,186922681409555),(1546,67103389843930940840624278),(1547,136343267483689),(1548,202317522280525),(1553,6198790603742216781847),(1558,1153058408234410008),(1559,824258248618221589),(1562,1153058408234410137),(1564,12618144956902162472982),(1568,229256563482677),(1571,1657385142522028080),(1575,1139513522209980564),(1580,1148548761762881719),(1583,1540284404982276118),(1584,1720444882751512638),(1587,210015244607550),(1588,9408807852129016660127),(1589,1540284404982276166),(1590,1540284404982276169),(1592,1387139475112747028),(1594,8120844338),(1595,1720444884026613847),(1605,11476992165),(1606,13020651699),(1607,8744675526429528965284),(1610,6789226075724734283926),(1611,199018987479114),(1617,124808261599429),(1621,1024068),(1623,60480320749636),(1624,124808932737223),(1628,8121049124),(1637,1121500773102297254),(1645,64079857656643871671869592),(1647,7859159751647963676825),(1649,1121525512113922216),(1656,1148520721666203814),(1677,106664641708181),(1678,59379467067465),(1683,999917878962151625),(1686,9445872505651323117724),(1689,71939794188730202729169068),(1692,9335124487216131555484),(1694,138551150198956),(1696,623986161962743694821850030228),(1703,13135468919956313620525),(1708,139101912670395),(1710,1153060608667197621),(1711,1121513418693992617),(1712,1148557008301646014),(1713,1121518367436087494),(1715,1153058405952585881),(1716,1148536115768443030),(1717,9408668240540568248486),(1724,113262516986039),(1725,9408807858725817925782),(1731,7010587004609718722710),(1747,106663500767381),(1748,138552223965370),(1766,9371954898027645567101),(1767,139651869827258),(1768,12214296627),(1773,16913350765),(1775,9372081033454781399224),(1783,136351657132089),(1785,2064511),(1786,986394983572717723),(1789,968380584794800279),(1790,959373385405841557),(1796,196828286599368),(1804,918837140468826260),(1808,873797844385079445),(1816,13020602547),(1820,7158138430403755819156),(1822,1058453127232397461),(1827,66527701794872),(1831,9408902456310104449197),(1835,614073272288864169763793993876),(1836,226511610380409),(1837,1612417324492259366),(1842,102266662002749),(1847,1058463023441027221),(1857,71938096822548198619160739),(1869,9408893441964292685998),(1882,16040935583),(1884,846777347407716521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226c448849515b5 0x225c048c89507b6 0x134006820b012f 0x2f404784eb018a) (w 0x26ec704408f808a 0x224c3c082c30f86 0x23c001809d07b6 0x994145804d001a)) (q (w 0x3140218869008a 0x159452688a0811f 0x34449f8359102e 0x20ec44f82d1037a) (w 0x225444d80d91132 0x114132804d001a 0x23c062804310d2 0x1844051805a801b))) (q (q (w 0x38f473740439136 0x26ac125803d05f6 0x11626c85bf050e 0x13600686a10409) (w 0xa1a021c043113d 0x1364021804b0b7e 0x12c125405b912a 0x39bc2d081fc811f)) (q (w 0x14ec1a984390b0e 0xf41c381190962 0x114025808f0736 0x28c01d800d09b2) (w 0xabc02d8895008b 0xcf4611889480b7 0x21f4434826d1262 0x1a841df408f801a)))) (q (q (q (w 0xafc06940a385d6 0x182c44b40bd8146 0x224445082bf0006 0x311a05ec2eb017a) (w 0x52c3ed876d0202 0x1e2c0c085430a8e 0x18c22285490126 0x224c2298011156e)) (q (w 0xedc61682dd0c4a 0x227c3508c350af6 0x214c23f826701b2 0x3443e883b1122) (w 0xd3a008c03b112e 0x52031c0c5001a 0xa0c12c40938d42 0x34606288988193))) (q (q (w 0x36e062804b0b95 0x9dc3cf83a91929 0x1b63ca806c81f7 0x31435685f11125) (w 0x1c5a07ec89f017e 0x1ec45d140ff818a 0x151453b86848203 0x802087c0d1112e)) (q (w 0x225c2a280cf091e 0x1ab443480c90006 0x3140688aa3038e 0x33e006887d1142) (w 0xc04e8b970401 0x21f445080c50192 0x3260068869019e 0x32406286ad1acd))))) (q (q (q (q (w 0x1e540b140c999c6 0x15143e28113102a 0x27406280d11142 0x31400681c701aa) (w 0x33e30088971376 0x2fc27384ef0815 0xbdc062889f1bbe 0x180444b85451376)) (q (w 0x6c206ac0d11142 0xdc42844111887e 0x1c1c60c8bf1000a 0x162c30b803f1502) (w 0x444100849b093a 0x2a2c3ad87db01aa 0x205440988170f2a 0x151406788691706))) (q (q (w 0x32430089bb112e 0x21f445085c301a2 0x2eb427d4005801a 0xac3018d328193) (w 0xae1bc84670756 0x299428681d90822 0xbdc006860f089a 0x143508d671546)) (q (w 0xac01b40cf818a 0xae0ec81430d2a 0x65401f808907c1 0x169c13687c3023a) (w 0x1f2c34b886902be 0x3443e803b112e 0x250c2d940898d42 0x57c13687c3032a)))) (q (q (q (w 0x6dc2d381b910d2 0xf241e380890056 0x44c25580cf15b2 0x3443e889701a2) (w 0x2a8c01d809d1ace 0x34c35082f7018a 0x1174107402b800a 0x75c3e588a5075a)) (q (w 0x274064802b0a7e 0x31406986a11546 0x34002803b01a2 0x22635080d28057) (w 0x1401589bb1ace 0x340ee8d408057 0xc3a064c07305ee 0x734067c2ad1b52))) (q (q (w 0x19c35080c9003a 0x4cc1f784ef00e6 0x3417b80050056 0x8ec6fe4005818a) (w 0xd545978c8f042e 0xec0068da9053a 0x3b42d3402b80ea 0x19c3e980a880cf)) (q (w 0x192c71885170012 0xac52582a5008a 0x3406780b100ea 0xae01d8005018a) (w 0xf6c4f081011015 0x31401584d90153 0x227a015c89f01a2 0xae015817715f6)))))) (q (q (q (q (q (w 0xac175804502a1 0x344062803b112e 0xb5c151808e8057 0x116450800d0172) (w 0xae062802b0d59 0xac4d481530be1 0x34406280a88057 0x64a015c02b113e)) (q (w 0x3141ed408f8172 0x185c3d287c48153 0x33e28f8b988163 0x33c058c0b11121) (w 0xac0e186a11142 0x38f46fe40cf81a2 0x16fc671803d1356 0xac067804b0b0e))) (q (q (w 0x23c450402b800a 0x49416b81c30d42 0x3443e80050056 0x3469e8756807b) (w 0xec05b80fc811f 0xf4047839b018e 0x3145978e6f0966 0x23e01584eb0b0e)) (q (w 0x2d2c1e7814112e1 0x13ac04780b79c62 0x338a047c0050056 0x23c067c02b024a) (w 0x3141ed8044811f 0x21a403680d0808b 0xec44b8895024e 0x23c01e889f008a)))) (q (q (q (w 0x33c0158005024a 0xbac2208ce28057 0x65c0e58894807b 0x1f14082807f133e) (w 0x22b435088a1172e 0x314069803d19c6 0xac001889701a2 0x151453b87c4807b)) (q (w 0x34400188971142 0x199c2bd84f880db 0x3140368089011f 0xf4175802b000a) (w 0xf60158892800b 0x225c01e848f020d 0x21a4136802b0006 0xf6006887d000a))) (q (q (w 0x1a8445085450401 0x344006887d10d2 0x2e9434440cf891e 0x34445080b90a8a) (w 0x21f4434826d112e 0xfc20140d5801a 0x1b9c107893f074e 0x1644199842d01be)) (q (w 0x1e843d785050a0e 0x21f4434826d0dd6 0x3b624780d1001a 0x299407eca911075) (w 0x9b406a80ed0a7e 0x123c006887d10d2 0xc0698897019e 0x34c2e180cf134e))))) (q (q (q (q (w 0xc44b803d000a 0x1601588930056 0x1392015c6251529 0xb5c006887d000a) (w 0x140c183835a807b 0x1f3c64b895307ee 0x1f0c24d849d0e96 0x18942d980fd0bd6)) (q (w 0x9b4002803d1136 0x21a40ce800d10fa 0x2eb40f2403d9076 0x4942208825013a) (w 0x314006803d05ea 0x86c21b403d8a02 0x1a8445988a110a2 0x22b422088b901a6))) (q (q (w 0xf41758005024a 0x358c05280fa819f 0x332c6e7813f0b12 0x16c40cb83c112da) (w 0x1f1440a8a8b0b66 0x31400688a10a8a 0x1894175850101a2 0x36a43f540a5800a)) (q (w 0x16a40bb839f1496 0x19d440387b90b56 0x1a8444f8ddb019a 0x224c27589c5014a) (w 0x34280803d019e 0x270201ec005018a 0x9b444d8621087a 0xb3c17588690172)))) (q (q (q (w 0x82c45081250336 0x3443e803b001e 0x2d12007c005018a 0x18f42d483c109c6) (w 0x226c3a3805d0bd6 0x189406880190056 0x29fc3da86eb0fb2 0x1c0c38286e7127e)) (q (w 0x21a4006887d04da 0x225c01e848f000a 0xddc450402b801e 0xbd44d384410d42) (w 0x9b437588150056 0x314006887d10d2 0x2fc44f8625091e 0x140078897007a))) (q (q (w 0x22b435083e88057 0x2fc44f889701a2 0xe2c22888fe80bb 0x1d6c378850501be) (w 0xce440982751672 0x228411385450f8a 0xd6409f80a306fe 0x56c66d8ccb0502)) (q (w 0x9dc02e83af008e 0x227c312802b05d6 0xf425080bf091e 0x3443e800f112e) (w 0x2282007c00501a2 0xf6350802b821e 0x271427c80a30055 0x82c00780c5007a))))))) (q (q (q (q (q (q (w 0xe82015c0050c4a 0x294015403d801e 0x82c44b803d0d42 0xb5c00284f48057) (w 0xf6006887d0056 0x12d402d8453090d 0x21a4136803d009a 0x3443e820b0056)) (q (w 0x2242015c00f000a 0x21a402d81d70956 0xf6068803b112e 0x1406280bd0121) (w 0x224c01e80d1001e 0xec44b80bf001e 0x1a201ec02b113e 0x9dc03e866b0b1e))) (q (q (w 0x14007804505d6 0xf4356800d113e 0x13d2022c0c50056 0x13644d489c5059e) (w 0x224c01e86ad008a 0x14062800d10fa 0xae015889f017e 0x14062803b012d)) (q (w 0x3c704403d801e 0x2a45be88151516 0xf6002803d1142 0x2662022c0db00d9) (w 0x224c229889b0bd6 0x14084800f1122 0x12c02140478056 0xbd401e8045008e)))) (q (q (q (w 0x3e002800f0056 0xab4718811b01f1 0x740e6811106be 0xfbc27780730542) (w 0x3c17b80c50266 0x7431280fe803b 0x30e444a401d800a 0x20544b6879500fe)) (q (w 0x71c0d68b7d032e 0x22842a2820110d2 0x2fc247889f0d42 0x21f400188971126) (w 0x1406880c5001a 0x3c00e89bb1ace 0x1414180c8800b 0x434002c00f003a))) (q (q (w 0x3140028014801f 0x29ba00ec00d10fa 0x6143248c050e72 0x225c35084950b5e) (w 0x36444f801d0076 0x2254429883b04ce 0x14006887d05ba 0x364049889e8057)) (q (w 0x314006887d10a6 0xac5e9803d800a 0x10e1d2889e8057 0x228406885450161) (w 0xac6af800f0de6 0x31b43828594808f 0x225c44a8891092a 0x357c06880470076))))) (q (q (q (q (w 0x214c006887d0056 0x14429402b800a 0x20840748892808f 0xc04e804704ce) (w 0x11e006887d0056 0x22445e389bb0079 0x22540688715008e 0x226a015c02b1126)) (q (w 0xf642986470332 0x20ec01e815d10a5 0x1894002800d10fa 0xec44b86a10af6) (w 0x12c00e802b0096 0xfcc505403d8056 0xac0628251026e 0x1e741e081f4808f))) (q (q (w 0x12cc19a818d0d72 0x11c655839f0fd2 0x2a2c448842f0fca 0x3146e68673100e) (w 0x227c732802b09b2 0xf6002803d001a 0x224c01e8d5f1121 0x1400880d0807b)) (q (w 0x5401e83dd0056 0x14062800d10fa 0xac06d8892808f 0x199a026c04705de) (w 0x2642738bff057a 0x23c210405d85de 0x128c35a406980c6 0x344025889f0576)))) (q (q (q (w 0x224c01583dd00ba 0xf60268047007a 0x31402286a100d1 0xbbc2508003000a) (w 0xf405f889f0056 0x228430b84c8808b 0xac02284e700ba 0x1ac00888a0808b)) (q (w 0x14062804500f6 0x128400188970056 0x166a008c03d01a2 0x14062800d0d42) (w 0xc05f889f0056 0x98400a803d0942 0x21f4015801109c6 0x4600280c5001a))) (q (q (w 0x224c30b848f0671 0x34400188970a8a 0x4445080b912be 0x722015c00d000a) (w 0x5401580c50b72 0x14062800d10fa 0x1a04213800e8057 0x17a41bd400f8056)) (q (w 0x2fc44f86a100c6 0x214c44984531076 0xec0088869000a 0x552015c00f0056) (w 0x36444f84c108f2 0x214c168802b09c6 0x21a4007883b000a 0x12c00a400f8022)))))) (q (q (q (q (q (w 0x21f402d80d9113e 0x4443480c5001a 0x3c0028853096a 0x224c2298106802b) (w 0x3c002801112be 0xe00680150006 0x225441d84951521 0x5e4208850d0c1e)) (q (w 0xc062895f0d42 0x3401d8897000a 0x14086801110d2 0x10c43e400f803a) (w 0xf6c0028853001a 0x344001847f018a 0x224c2f48d1c802b 0x5435081b100c6))) (q (q (w 0xc44a800f000a 0xd0404440158076 0xbe400a88911542 0xf6c5494015801e) (w 0x26ec015c891003b 0x274440c87b1001e 0x21f406280151142 0x3440018895001a)) (q (w 0x2e8a00ac01110d2 0x225c62f87950f5e 0x21f416988a10076 0x3141ed8853001a) (w 0x444348083000a 0xc44a80151042 0x1e4a01ec0d107ba 0x1a8462f889f1882)))) (q (q (q (w 0xb4c450803b112e 0x224449288930446 0x544108083007a 0x3c429889507b6) (w 0x1400888690006 0x3443e80c501a2 0x5c46bc82cc8007 0xa7c181400584fe)) (q (w 0x36001858909aa 0xa540068c150999 0xb1c1668d87048a 0x37d4075803706d6) (w 0x2bf413f80051c72 0x129c0308b76800b 0x323426f400d894a 0x46001889c801f))) (q (q (w 0x563f78791173d 0xf600182db1139 0x2d62021c1d51129 0xcc2022cb250d26) (w 0x37f4121404787a2 0x13600185bc8097 0x13fa02dc0030b75 0xc27e405d8006)) (q (w 0x18e00186ae80c3 0xc02034c0030605 0xc17e406b8006 0x1ee0018c1680db) (w 0x68a03ec0031471 0xc02b40838006 0x2260018e5680af 0x1982001c0031bdd))))) (q (q (q (q (w 0xbb4164408f8132 0xe5c2f340918132 0x91c127864b0f3a 0x15ac0d586610122) (w 0x24604c80e509c2 0x24e00187e50419 0xb1c24a826318e9 0x2ae4450803b112e)) (q (w 0x19443f789870126 0x55c1ed8895059e 0xc42982e11042 0x1e444b4093973a) (w 0x194455c88a10076 0xcc1c484ed1126 0x5c44c82cf0126 0x20840ab83db112a))) (q (q (w 0x214c5ce800305c2 0x2ae462f844e8067 0x226432887ef0f22 0xcc03f83db112a) (w 0x214c170882102ae 0x224a019cb9d0006 0x174a03cc899029a 0x1fc03c84ed17ba)) (q (w 0x1e443d8876f097e 0x1fbc3fc87b7131e 0x225c24a86510fe2 0x22541ed80330106) (w 0x22645ce800302ae 0xce42982e11042 0x19443fc87b10039 0xcc0e7401d9132)))) (q (q (q (w 0x134c042889280f3 0x26403c853f1802 0xb844108003003a 0x224432887f70eda) (w 0x7642988990066 0xd92019c519112d 0x319c2ae84b7148a 0x1e64c383c914d2)) (q (w 0x225c678849507b1 0x1fbc03c88a10076 0x89c15782cf0ca2 0x138444a889b0356) (w 0x7442982e11042 0x2ac203cc003173a 0x226c03c8083921a 0xf04041889a80f3))) (q (q (w 0x185c4c2407980f2 0xb141ac8b388107 0xb3c6b588a10c2e 0x2160018b9d0356) (w 0x1fc62087930989 0x1254165889f0a7e 0x225c1ba85670182 0x21f404188a10076)) (q (w 0x6ac167808504fe 0x7403c8091112a 0x2e7442982e11042 0x281444f40858006) (w 0xb3c678856710fa 0x2e74429801d0356 0x1a8c19b40938006 0x27614282a8812f)))))))) (q (q (q (q (q (q (q (w 0xa52051c4d707f9 0x16841e940a584fe 0x11e2bf80468153 0xe8a058c2e90685) (w 0x77405b403b8076 0x2f62918896816f 0x3da05fc525112d 0x140421240c18a02)) (q (w 0x3262808428818b 0x17f2066c50101e9 0x140400340cf8a02 0x262808008800f) (w 0x205bc4d7016d 0x7c011400184d2 0x224c2468c748047 0x14a46f940d1912a))) (q (q (w 0x7e405240d39142 0x227c44d8d59006e 0x26e465c84850906 0x21f4503839f07fe) (w 0x254133828d051e 0x123427982cf002e 0x1fc43db88951126 0x20841e084e10ca2)) (q (w 0x2e7400e885305c2 0x138406840a58006 0xb8441080a50782 0x296001801d10a6) (w 0x214c4bd828d18e9 0x2ae422740d5873e 0x34a06cc495096e 0x120c01b80790126)))) (q (q (q (w 0x29406c80d507fe 0x2541e084e1112a 0x13cc1678b9d002e 0x7442982e11042) (w 0xe3443e40798006 0x20c4508c59012e 0x12541a880d08127 0x2e1404980a58c8e)) (q (w 0x120c1ff846d079a 0x12d405240d3896a 0x18b4657889a814b 0x24e2a680930c1e) (w 0x29404980831141 0x25401b80d3073e 0x392041c4f3002e 0x20c44a80938ad6))) (q (q (w 0x741678079010a 0xb844108b9d0006 0xf9c0ed407990a6 0x2282041c4950b62) (w 0xc4c343887d06de 0x65c11882370596 0x186c13580410b6e 0x1fc37786df011a)) (q (w 0x25c020809a810b 0x22841b48b0f18b2 0x183c30b861b0c72 0xf944fa812d0a7e) (w 0x1d2c04286d10026 0x154c2274013825a 0x28ac56e80130ab6 0x24fc4c387910106))))) (q (q (q (q (w 0x1fdc3f787db0eda 0x2254009c6510fe2 0x2242020c8210126 0x1ec17080790026) (w 0x214c00e800311d6 0x1fd44504013859e 0x2441ac87e51136 0xd40098895011e)) (q (w 0xc00e82cf0082 0x208403d8b9d11d6 0x1e4448885305c2 0xf1427088948027) (w 0x1e444880130782 0xb844108003003a 0x349c01b400390a6 0x1fba009c4dd0ad6))) (q (q (w 0x165a020c7f101e6 0x16842f0407988fe 0x2c9472781ed018a 0x1f9459a869f0c0a) (w 0x1ee1f3842f0a62 0x14c44a48d590709 0x2043614083885e 0xf2c3b187650d6e)) (q (w 0x2c47108414810b 0x119402e82b708d6 0x37ec26984cd07a2 0x9dc516864d0b42) (w 0x2c9434f87e518b2 0x1c033405d8ace 0x1794062802902b2 0x9cc00585a302da)))) (q (q (q (w 0xb1c1738167035e 0x1a4463481b90142 0xf9c02e862d0b4e 0x1e2b3857b04ee) (w 0x1194060802708d5 0x4ec3f2836f0d22 0x37ec71c83fb09a6 0x1c5978a2d1cde)) (q (w 0x2c9413b83e70af6 0xcec2f48bb7000f 0x10e4062400b90a6 0x37ec16682450bc6) (w 0x18bc0fb864d0b42 0xc401a827707ce 0x17a45db802986ea 0x16602c8b76806b))) (q (q (w 0x2e42980350015 0xb2406581c102cd 0x12fc02a807f0776 0x1fbc4c7879114ba) (w 0xd617482770fe2 0x59202ec13d0181 0x2360f1817f0342 0xa9c15582e71915)) (q (w 0xd145a6895b0216 0x37ec14d8d68811f 0x33402440918f3a 0x24e06b832a8093) (w 0x25624086bb0efd 0x1f3c3ed822b0049 0x1fdc0bf81870eb6 0x194465c80f10fe2)))))) (q (q (q (q (q (w 0x28611583f08137 0x115c2a8893f0109 0x1fdc248848d0926 0x19444c28c751572) (w 0x260c52440a58c2e 0x393c59a40b18ca2 0x346c52a40c1964a 0x1a4c3478e830197)) (q (w 0x7a406540cd964a 0x32e592825b019a 0x127c3f887b702f9 0xcd400b8810819b) (w 0x96c0e940d3879e 0x3bc05d818b034e 0x133435c8da7002e 0x5e01380d30196))) (q (q (w 0x391a013c0cd10a5 0xb3c203800b073e 0x63c3ff801900fa 0xa2c5a580731582) (w 0x1a8c2178489004e 0x132c1e78da70a62 0x4402684d7099a 0x116475a83c28017)) (q (w 0x62c0378ac10466 0xf3c6d3800b002e 0x122426b84cd0996 0x2e29886a3085e) (w 0xf3c40881d10549 0x2b040c880b70146 0x14c426b80170196 0x37f456087fe802f)))) (q (q (q (w 0x214c0668010804f 0x13403680a3004e 0x10bc2988489002e 0x16a2005c00b0ada) (w 0x251c46b4017976e 0x1b630c897e804f 0x42037c2d90021 0xd1422a40a38ca2)) (q (w 0x2e41ed8a028177 0x2ec00880b98d02 0x1bc3158529059e 0xac402140cb807a) (w 0x18ac450886907ce 0x32e065803d00de 0x2254051801507cd 0x2ec06580b91142))) (q (q (w 0x14a431583db059e 0x56008803d00de 0x1d401681910169 0x2b0420e82a7054a) (w 0x4400a8277059e 0x22544878b9e802b 0x14c400a402d87b6 0x25245928e9a802b)) (q (w 0x133201ec42f04fa 0x39bc155406f8c9e 0x393c2e24075965e 0x136c11a83b90722) (w 0x17426640b5979e 0x37ec1e880051c72 0x135c5978e6f0986 0xa4003400584ee))))) (q (q (q (q (w 0x2ac41ef827a800f 0x31d2014c8d71152 0xa4013405d9ba2 0x226c1d88890804f) (w 0x6440444027804e 0x22613c8e190053 0x2282014c0290555 0x261c44c83ed0a8a)) (q (w 0x14a437986550fde 0x22205cc0150022 0x2262988b35013a 0xa6155818f0051) (w 0x1fe43d8802b1131 0x54294802b8cb2 0x1844058409d8022 0x24fc5db80268163))) (q (q (w 0x5429486590fee 0x2edc05840278022 0x8fa058c8911136 0x18a05dc277176e) (w 0x9c065c1c30a52 0xe5c57985de819b 0x2b5404e804f0782 0x7c42578dfd0b42)) (q (w 0x24fc0138b350c0a 0x4400a86590fee 0x12cc03388f4809f 0x34e2033c061014e) (w 0x284c2d38d7b03da 0x1f6c623409d8c96 0x178430788910fee 0x2122053c2530426)))) (q (q (q (w 0xfc36f8a950e56 0x183c44888690666 0x1ac15682150bc2 0x4740d980a702d6) (w 0x226402d809d0062 0x192c718800900ce 0x70c37980890052 0x9c59a860503e2)) (q (w 0x1f6c29981590036 0x1fe43d887f7127e 0x14a400880cd0cb2 0x12a004c04f002a) (w 0x9dc0038b2f00c2 0x18140f885290012 0x260668027166a 0x224444a8a6b1131))) (q (q (w 0x19643fc87b10de6 0x18142988009016a 0x3342948027166a 0x117a004c011002a) (w 0x1514461401b809a 0x2262013cc770d0a 0x1e441f3803180ee 0x14a400888691cb2)) (q (w 0x11a43c1404b8172 0x6a027c0c908ce 0x6e2948eb90032 0x141424e849b0d7d) (w 0x624389875f11aa 0x1d6c0ad85ab0b52 0xe643f88dfd0f6e 0x1f41528653036a))))))) (q (q (q (q (q (q (w 0x357429f85e90442 0x122405b864d00de 0x6c025842f0016 0x14c425884af0406) (w 0x5414584a1166a 0xf9c00483dd0022 0x2312005c0b90a52 0xf9a00dcc6b1562)) (q (w 0x6c44c404b809e 0x1fdc3f7893f0f22 0x7bc1e080b70cb2 0xa471883b30096) (w 0x5459a85310112 0x14a41f380090022 0x2c05d800b0172 0x18a4259400b8022))) (q (q (w 0x13b40ee8cdf02ee 0x24008800b00e6 0x226403b88688017 0x193200dce590f22) (w 0x37f42d0801b016e 0x14a437980090022 0x2c0e1867b03e2 0x1fbc3c880308037)) (q (w 0x2dc018c8690cb2 0x4400a801b0052 0x14a459a86f30012 0x178c10a80748037) (w 0x9c282860f0812 0x225445084950aaa 0x14cc3798009000a 0x1d6c0e1867b03e2)))) (q (q (q (w 0x194c3f789870fe2 0x2c00d8277166a 0x1600a80110a52 0x10d4013c62d0bc5) (w 0x119401340298912 0x12b420240279962 0x854014802700ae 0x1c326804d00ea)) (q (w 0x9dc75c8019000a 0x2cd4298867b0036 0x2c0e180090a52 0x66065800a800b) (w 0x1fc71c80d713d5 0x1e4444c889518be 0x19643f887ef0eb6 0x314727401b87ce))) (q (q (w 0xecc00d804701de 0x14c433d818f0966 0x641f38529166a 0x1cc27681dd0556) (w 0x2400581c3000a 0x164c58011002a 0x2611a8ca30bc9 0x14a425d814f0145)) (q (w 0x24a005c8a10de6 0x2cd433e850703e6 0x7401540158612 0x290a00cc0050a52) (w 0x64008401b8bf2 0x9e29483da8033 0xb340cb80151cb5 0x98c132887306de))))) (q (q (q (q (w 0x12545cf807f11b2 0x1fc43ad83e71186 0x1fbc3c887f7127e 0x1af404d40158caa) (w 0x8f400b402990ea 0x16941c186b30eba 0xdbc32682cd02e2 0x98c132826b0052)) (q (w 0x1fe43d884a10f02 0x1fbc3c88c5f00fe 0x19543f886c50f6e 0x144298529003a) (w 0xa600583e7092a 0x12543c0838f10a5 0x1adc094402b87ce 0x154c1e3808712fa))) (q (q (w 0x28b459781970072 0xac13f836f059a 0xf7425086c50052 0x125425e87f90f62) (w 0x1fbc3c88c5f00fe 0x64013801507ce 0x7432a87f110a6 0x22540058529000a)) (q (w 0x17c63840158022 0x127437181bb0be6 0x2c940558c588033 0xb3403481ab0122) (w 0x6a40958b2f17be 0x9e1b78afd04fe 0x244a480a9052d 0x14c433e81f301c6)))) (q (q (q (w 0x6a433d8b350a66 0x27b2004c4db0612 0x247c47e85470292 0x9c434803f17b2) (w 0x1dbc004801b1042 0x2264058847f00da 0x5442983e71122 0x1fe43d887f7127e)) (q (w 0x7432987f10f6e 0x2600580050a52 0x32341d983cf07a9 0xf9c59a80c9007a) (w 0x9e2988d59085e 0x169c26583cf001d 0xc2404181a90d1e 0x10bc6ac8949004e))) (q (q (w 0x54004853109ae 0x2bca004c0110016 0x5cc06185e70782 0x31426b85a30c9a) (w 0x3e21783e70a62 0x3047278abb0999 0x3c0628b350c0a 0xf9c29884d7085e)) (q (w 0x5c1ee8024801f 0x14444d80b1176e 0x2264250889b011a 0x1f3c3ad87fb10d2) (w 0x24fc3ed887d07ce 0x1edc3988d4f0fee 0x244af86530fe2 0x14a400e800b10a6)))))) (q (q (q (q (q (w 0x42f94015800a 0x1b402980190dc6 0xfc44880790036 0x353c00a8289001e) (w 0x1e0449f873b0f62 0x1fe43db873117fa 0x10c3f887f70fde 0x257c44c88690ca6)) (q (w 0x2c42983e70942 0x14294801d0012 0xf3c31785c4802b 0x3e26b800f00f6) (w 0x5c48e83dd0141 0x1f6c44d80b1176e 0x79c36c4025927e 0x99c2f980dd0e4e))) (q (q (w 0x40a48018804f 0x6c03680270102 0x170c007889100f2 0x24fc3d88d4f004a) (w 0x1d6c3e78bfd0f02 0x1fe43db87310e96 0x194c02187f10fee 0x5443e889904ce)) (q (w 0x2c42983e70942 0x14294801d0012 0x9a41ae40018022 0x260008892800b) (w 0x2f82005c0e7011d 0x3e24785570bfe 0xca00ac48f1761 0x6600088930c62)))) (q (q (q (w 0xca00dc48d0569 0x64448402598ee 0x9e400540198022 0x189c00d83648017) (w 0x187c019855518c2 0x261c24683050c3a 0x224c32887ef0f22 0x1fbc4c380250002)) (q (w 0x28ea00dc8950ca2 0x23f436f891f05fe 0x6e00d8010804b 0x16c4566827501a1) (w 0x1e4418883610c4e 0x1fdc3f7893f130e 0x225443e848d0ca2 0x6c00086171126))) (q (q (w 0x644599401b8022 0x6e00d88a0804f 0x2c1b6836b0025 0x1a1c31989d48017) (w 0x21a40ed8033091e 0x261c3fb893f0fe2 0x444986530fde 0x4bc17940139142)) (q (w 0xcc0d286870d0a 0x194c3f78987060a 0x8400788208053 0x13442af80250132) (w 0x1a1c311853f06c6 0xa443e83610f8a 0x275c4ea80230782 0x228400982af0c2e))))) (q (q (q (q (w 0x1f6c49f89871126 0x1fc43fb87ef0f6e 0x12d42c680010ca6 0x3e00c801b09ba) (w 0x9e41a280270549 0x21f45ed8b708027 0x185c0198013091e 0x224c167886905b2)) (q (w 0x212009c0030002 0x9d4117893f074e 0x1fc43fb84570ab2 0x194455c898518ea) (w 0x185c005887d091e 0x228400180130066 0x400782cf1126 0x6400d84b507ba))) (q (q (w 0x123c032400b8022 0x1600286d8801f 0x78c47e89a518e9 0x2d741b086870616) (w 0x1fbc3e7898712a6 0x21f404f86510fe2 0x4e44c80b31136 0xc140b08207005d)) (q (w 0x325c65c822d0b66 0x5c0098b7d12a6 0x261c449889b176e 0x1fbc3db87cf127e) (w 0x2cc00087f10fee 0x44328800b1142 0x2fc05e8d2c8027 0x8dc1338364802f)))) (q (q (q (w 0x153c34380a50566 0x27543f789870aa2 0xc3432887f7127e 0x5c00e88531312) (w 0x224c44c861716a2 0x2c03188a10002 0x122005c0110026 0x2d342898373019e)) (q (w 0x9e45998219018e 0x4e09083e7068a 0x123c351834d01c2 0x5e00583e70012) (w 0x9d41d3840d0129 0x31d42198a35192e 0xc4400a863d1136 0x1edc4c787cf0fb6))) (q (q (w 0x19443f887f70fde 0x183c1f38893091e 0x4c43e8017012e 0x1a8c2c68001069a) (w 0x4e00581210bd2 0x208200ac52f023d 0x342538177185e 0xc4400f85ab04ea)) (q (w 0x1043db898f0f02 0x3624787f10fde 0x2c35180150025 0x263c49e8c4e8027) (w 0x19443f88cb902ee 0x2c1f38009091e 0x17200ac89b10fa 0xf9c0048015091e))))))))) (q (q (q (q (q (w 0x106c02c40158016 0x2424780e0802f 0x23a00cc00b07ce 0x41a2836f0076) (w 0x3200dc2770016 0x19445db887d0c22 0x2c44d83e71126 0x3600a801b0002)) (q (w 0x22c081803f15ad 0xf6c44a80ad0b26 0x24fc24788690062 0xccc3f787910fee) (w 0xb3c32887f90f62 0xf9c1048055054e 0x2400988990016 0x5a00ac279068a))) (q (q (w 0x1fc41082b904de 0xf4458484d3008e 0x8e434f803706b2 0xb3c00a8135008a) (w 0x1cec62782a702ee 0x1fbc02a87b7131e 0x19444c982090fe2 0x123c3c388691122)) (q (w 0xe742d383e70012 0x34005834504f2 0x4c44c40158032 0x51c01a881e802f) (w 0x220c2a08a01015e 0x1fe43d887ef0f22 0x123c3f8898f094e 0x1bc405789f28033)))) (q (q (q (w 0xf6c44a802d0b26 0x6c15785d70032 0x1ec43f787910eb6 0x1fc44c784a70ff2) (w 0x3400a80130ca2 0x2400583e7091e 0x19ec0034013802e 0x2c00680130af6)) (q (w 0x23da003c011002a 0x1d4a006c86d04ca 0x4e132826b0d7a 0x263c006800f14fe) (w 0x195c3f887ef0f6e 0x1a04000819f0006 0x1c005885307ce 0x5616a886c801b))) (q (q (w 0x123c00780130f01 0x1fc43db898f002a 0x44a4846d0cae 0x1c429800307ce) (w 0xd6435182550ada 0x4e005800d1ac2 0x2a243fb84a90029 0x4c4af847510da)) (q (w 0x358412a83590c1e 0xf9c000800d0ada 0x2c42980030d46 0x1a8c171400d800e) (w 0x195c0cf8ba68027 0x183c4e3848a802b 0x546b0825500e2 0x1fdc49f801312be))))) (q (q (w 0x1a04000800d0cae 0x1c00580030d46 0x460387f0801b 0x95c43e826707ce) (w 0x2c0038853001a 0x4400380030cae 0x2c24002833e8003 0x14740c183a7148a)) (q (w 0x3c5d88c0b094a 0x263c3988009091e 0x19543f887ef0f6e 0x2c42983e70cda) (w 0x440038001003a 0x888fb113e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h105 h110 h114 h115 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u51 := (R (R (R Z4096 u32 32) u96 96) u115 115)
  have u56 := (R (R (R Z4098 u32 32) u96 96) u120 120)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1056 u69 69),Z1848,(R u50 Z2771 50)⟩,⟨⟨Z481,Z4079,Z481,Z481⟩,(R u121 Z1257 121),(R Z2033 u8 8),Z3211⟩,⟨(R u6 Z641 6),(R Z1426 u96 96),Z2276,Z3446⟩,⟨Z856,(R Z1585 u96 96),Z2427,Z3697⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z4019 u32 32) u96 96),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1102 70),Z1892,(R u51 Z2817 51)⟩,⟨⟨Z519,(R (R Z4101 u32 32) u96 96),Z519,Z519⟩,Z1309,Z2117,Z3291⟩,⟨(R u7 Z694 7),Z1468,(R u110 Z2362 110),Z3515⟩,⟨(R u51 Z913 51),Z1695,(R u121 Z2531 121),Z3737⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4038,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),(R u70 Z1947 70),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z561,Z4123,Z561,Z561⟩,Z1354,(R (R Z2194 u44 44) u59 59),Z3327⟩,⟨(R u71 Z730 71),Z1512,Z2383,Z3577⟩,⟨Z980,Z1746,(R (R Z2697 u114 114) u115 115),Z3784⟩⟩,⟨⟨⟨Z434,Z4060,Z434,Z434⟩,(R (R (R Z1215 u72 72) u96 96) u120 120),(R u71 Z1993 71),Z3098⟩,⟨⟨Z599,Z4160,Z599,Z599⟩,Z1391,Z2256,Z3384⟩,⟨(R u1 Z804 1),Z1549,Z2408,Z3641⟩,⟨Z1013,(R (R Z1820 u44 44) u52 52),(R Z2748 u125 125),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1069 6),Z1852,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z490,Z4085,Z490,Z490⟩,Z1263,(R (R Z2061 u72 72) u120 120),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z656 u46 46),Z1431,(R (R Z2300 u46 46) u61 61),Z3472⟩,⟨(R Z866 u2 2),(R u1 Z1649 1),Z2432,Z3710⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4023,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1113 7),(R Z1902 u69 69),(R u51 Z2823 51)⟩,⟨⟨(R Z525 u67 67),Z4105,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1319 u122 122),(R (R Z2141 u44 44) u58 58),(R (R Z3312 u96 96) u120 120)⟩,⟨(R u7 Z701 7),(R Z1478 u125 125),(R u110 Z2367 110),Z3524⟩,⟨Z926,Z1704,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3757⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4045,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1152 71),Z1958,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z570,Z4130,Z570,Z570⟩,(R Z1372 u123 123),Z2214,Z3335⟩,⟨Z746,Z1517,Z2387,Z3589⟩,⟨Z991,(R u51 Z1763 51),(R (R Z2722 u49 49) u61 61),Z3791⟩⟩,⟨⟨⟨Z450,(R (R Z4064 u32 32) u96 96),Z450,Z450⟩,(R u57 Z1225 57),(R u71 Z2000 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z616,Z4167,Z616,Z616⟩,Z1404,Z2261,Z3390⟩,⟨(R u65 Z824 65),(R Z1559 u32 32),Z2412,Z3653⟩,⟨Z1031,Z1828,Z2753,Z3840⟩⟩⟩,⟨⟨⟨⟨Z161,Z3881,Z161,Z161⟩,(R u6 Z1077 6),(R Z1874 u5 5),(R u56 (R u51 Z2807 51) 56)⟩,⟨⟨(R Z500 u3 3),(R (R Z4090 u32 32) u96 96),(R Z500 u3 3),(R Z500 u3 3)⟩,Z1286,(R u57 Z2072 57),Z3246⟩,⟨(R u70 Z670 70),(R Z1453 u61 61),(R u110 Z2311 110),Z3491⟩,⟨Z882,(R u65 Z1670 65),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3716⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4030,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1122 7),(R u6 Z1918 6),(R (R Z2853 u115 115) u120 120)⟩,⟨⟨Z529,Z4112,Z529,Z529⟩,Z1325,(R u110 Z2161 110),(R (R Z3316 u96 96) u120 120)⟩,⟨(R u71 Z714 71),Z1486,(R u110 Z2372 110),Z3564⟩,⟨(R (R Z948 u67 67) u115 115),(R Z1715 u2 2),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3762⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4049,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1158,(R u7 Z1971 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z577,Z4137,Z577,Z577⟩,Z1377,(R Z2221 u123 123),Z3351⟩,⟨Z772,(R Z1529 u96 96),Z2392,Z3602⟩,⟨Z997,Z1777,Z2730,Z3806⟩⟩,⟨⟨⟨Z460,Z4068,Z460,Z460⟩,(R u57 Z1232 57),Z2005,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z625,Z1411,Z2266,Z3424⟩,⟨(R u65 Z834 65),Z1575,Z2416,Z3661⟩,⟨Z1037,Z1834,(R u50 Z2759 50),Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3885,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1093 70),Z1884,(R u56 (R u51 Z2812 51) 56)⟩,⟨⟨Z510,(R (R Z4094 u32 32) u96 96),Z510,Z510⟩,(R Z1294 u58 58),(R u57 Z2080 57),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u110 (R u70 Z677 70) 110),Z1460,(R u110 Z2358 110),Z3508⟩,⟨(R u51 Z902 51),(R u65 Z1682 65),(R u110 Z2462 110),Z3722⟩⟩,⟨⟨⟨Z368,Z4034,Z368,Z368⟩,(R u7 Z1129 7),(R u110 (R u70 Z1940 70) 110),(R u56 Z2862 56)⟩,⟨⟨(R Z553 u44 44),Z4118,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1345 u59 59),Z2185,Z3320⟩,⟨(R u71 Z723 71),Z1491,(R u110 Z2378 110),Z3570⟩,⟨Z956,(R (R Z1742 u66 66) u114 114),Z2693,Z3778⟩⟩,⟨⟨⟨Z425,Z4053,Z425,Z425⟩,(R (R Z1184 u8 8) u32 32),(R u7 Z1977 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z584,Z4144,Z584,Z584⟩,Z1384,Z2252,Z3375⟩,⟨(R (R Z791 u72 72) u96 96),Z1534,Z2398,Z3620⟩,⟨Z1001,(R (R Z1797 u67 67) u115 115),Z2739,Z3828⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4075,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1249 121),Z2022,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R Z631 u69 69),Z1421,Z2271,Z3439⟩,⟨Z847,(R Z1581 u96 96),Z2421,Z3670⟩,⟨Z1045,Z1841,(R u56 (R u50 Z2765 50) 56),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1057,Z1849,Z2787⟩,⟨⟨Z484,Z4080,Z484,Z484⟩,(R u121 Z1258 121),Z2042,Z3231⟩,⟨(R u6 Z644 6),(R Z1427 u96 96),Z2294,Z3454⟩,⟨(R u50 Z858 50),Z1640,Z2429,Z3703⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4020,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1103 70),Z1895,(R u51 Z2818 51)⟩,⟨⟨(R Z521 u67 67),Z4102,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1312,Z2126,Z3293⟩,⟨(R u7 Z695 7),Z1471,(R u110 Z2363 110),Z3517⟩,⟨(R u51 Z916 51),(R u50 Z1696 50),(R u121 Z2532 121),Z3739⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4039,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1146 71),(R u110 (R u70 Z1949 70) 110),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z562,Z4124,Z562,Z562⟩,Z1360,(R (R Z2195 u44 44) u59 59),Z3328⟩,⟨(R u71 Z732 71),Z1513,Z2384,Z3578⟩,⟨Z981,(R u51 Z1752 51),Z2700,Z3786⟩⟩,⟨⟨⟨Z437,Z4061,Z437,Z437⟩,Z1216,(R u71 Z1994 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z601 u5 5),Z4161,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1395,Z2257,Z3385⟩,⟨(R u1 Z806 1),Z1550,Z2409,Z3644⟩,⟨Z1022,(R (R Z1823 u44 44) u52 52),(R Z2750 u125 125),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1071 6),Z1860,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z493,Z4087,Z493,Z493⟩,Z1269,(R (R Z2063 u72 72) u120 120),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u70 Z664 70),Z1439,(R (R Z2301 u46 46) u61 61),Z3486⟩,⟨Z872,(R u1 Z1653 1),Z2433,Z3712⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4024,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),Z1905,(R u51 Z2824 51)⟩,⟨⟨(R Z526 u67 67),Z4108,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1320 u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z3313 u96 96)⟩,⟨(R u7 Z703 7),(R Z1479 u125 125),(R u110 Z2368 110),Z3545⟩,⟨Z929,(R u50 Z1705 50),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3758⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4046,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1153 71),(R u7 Z1965 7),(R u121 Z2943 121)⟩,⟨⟨Z574,Z4131,Z574,Z574⟩,(R Z1373 u123 123),(R (R Z2217 u105 105) u123 123),Z3337⟩,⟨Z752,Z1525,Z2388,Z3591⟩,⟨Z992,(R Z1768 u3 3),(R Z2724 u61 61),Z3792⟩⟩,⟨⟨⟨Z451,Z4065,Z451,Z451⟩,(R u57 Z1226 57),(R u71 Z2002 71),(R Z3103 u123 123)⟩,⟨Z618,Z1405,Z2263,Z3410⟩,⟨(R u65 Z828 65),Z1571,Z2413,Z3654⟩,⟨Z1032,Z1829,(R u56 (R u50 Z2754 50) 56),Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3882,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1086 70),(R Z1875 u5 5),(R u56 Z2808 56)⟩,⟨⟨Z504,(R (R Z4091 u32 32) u96 96),Z504,Z504⟩,(R Z1291 u58 58),(R u57 Z2074 57),Z3247⟩,⟨(R u70 Z673 70),(R Z1454 u61 61),(R (R Z2328 u105 105) u125 125),Z3495⟩,⟨(R (R Z894 u66 66) u114 114),(R u65 Z1673 65),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3718⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4031,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1124 7),(R u6 Z1924 6),(R (R Z2854 u115 115) u120 120)⟩,⟨⟨(R Z550 u44 44),Z4113,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1333,(R (R Z2167 u105 105) u122 122),Z3317⟩,⟨(R u71 Z717 71),Z1487,(R u110 Z2374 110),Z3566⟩,⟨(R (R Z950 u67 67) u115 115),Z1721,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3763⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z4050 u32 32) u96 96),(R Z417 u105 105),(R Z417 u105 105)⟩,Z1163,(R u7 Z1973 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z578,Z4138,Z578,Z578⟩,Z1378,(R (R Z2222 u105 105) u123 123),Z3353⟩,⟨(R (R Z786 u72 72) u96 96),(R Z1530 u96 96),Z2393,Z3610⟩,⟨Z998,Z1783,Z2732,Z3823⟩⟩,⟨⟨⟨Z463,Z4069,Z463,Z463⟩,(R u57 Z1234 57),Z2011,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R Z627 u69 69),Z1415,Z2267,Z3425⟩,⟨(R u65 Z835 65),Z1576,Z2418,Z3663⟩,⟨Z1039,Z1835,(R u50 Z2760 50),Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4015,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1095 70),Z1886,(R u56 (R u51 Z2813 51) 56)⟩,⟨⟨Z512,(R (R Z4097 u32 32) u96 96),Z512,Z512⟩,Z1298,(R u57 Z2081 57),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u110 (R u70 Z679 70) 110),Z1462,(R u110 Z2359 110),Z3509⟩,⟨(R u51 Z905 51),(R u65 Z1685 65),(R u110 Z2463 110),Z3724⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4035 u32 32) u96 96),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),(R u70 Z1941 70),(R u56 Z2863 56)⟩,⟨⟨Z556,Z4120,Z556,Z556⟩,(R Z1346 u59 59),Z2188,Z3321⟩,⟨(R u71 Z726 71),Z1499,(R u110 Z2379 110),Z3572⟩,⟨Z963,(R (R Z1743 u66 66) u114 114),(R (R (R Z2694 u114 114) u115 115) u120 120),Z3780⟩⟩,⟨⟨⟨Z428,Z4054,Z428,Z428⟩,Z1190,(R u7 Z1978 7),Z3095⟩,⟨⟨Z586,Z4145,Z586,Z586⟩,Z1385,Z2253,Z3376⟩,⟨Z792,Z1545,Z2399,Z3629⟩,⟨Z1002,(R (R Z1798 u67 67) u115 115),Z2742,Z3829⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4076,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1251 121),(R u56 Z2023 56),(R u110 Z3198 110)⟩,⟨Z633,(R Z1422 u96 96),Z2272,Z3441⟩,⟨(R u50 Z849 50),(R Z1582 u96 96),Z2422,Z3689⟩,⟨Z1048,Z1844,(R u56 (R u50 Z2766 50) 56),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3875,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1060 6),Z1850,Z2788⟩,⟨⟨Z486,Z4081,Z486,Z486⟩,(R u121 Z1260 121),Z2048,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z647 6),Z1428,(R (R Z2297 u46 46) u61 61),Z3456⟩,⟨(R u50 Z860 50),(R u1 Z1644 1),Z2430,Z3707⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4021,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1105,(R Z1900 u69 69),(R u51 Z2819 51)⟩,⟨⟨(R Z522 u67 67),Z4103,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1317 u122 122),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3296⟩,⟨(R u7 Z697 7),(R Z1476 u125 125),(R u110 Z2365 110),Z3519⟩,⟨(R Z919 u3 3),Z1698,(R (R Z2537 u114 114) u115 115),Z3754⟩⟩,⟨⟨⟨Z391,Z4040,Z391,Z391⟩,(R u71 Z1148 71),(R u70 Z1950 70),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z563,Z4127,Z563,Z563⟩,(R Z1370 u123 123),(R Z2196 u59 59),Z3331⟩,⟨Z735,Z1514,Z2385,Z3579⟩,⟨Z986,(R u51 Z1754 51),Z2703,Z3787⟩⟩,⟨⟨⟨Z440,Z4062,Z440,Z440⟩,(R u57 Z1220 57),(R u71 Z1997 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z602 u5 5),Z4165,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1400 u32 32),Z2258,Z3386⟩,⟨(R Z814 u49 49),(R Z1555 u32 32),Z2410,Z3651⟩,⟨(R Z1025 u5 5),(R (R Z1824 u44 44) u52 52),(R Z2751 u125 125),Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3879,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1073 6),Z1866,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R Z495 u3 3),Z4088,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1271,(R u57 Z2067 57),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u70 Z667 70),(R Z1450 u61 61),(R u110 Z2304 110),Z3488⟩,⟨Z873,(R u1 Z1655 1),Z2435,Z3713⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4027,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1118 7),(R u6 Z1909 6),Z2846⟩,⟨⟨Z527,Z4110,Z527,Z527⟩,(R Z1321 u122 122),(R u110 Z2154 110),(R (R Z3314 u96 96) u120 120)⟩,⟨(R u7 Z704 7),(R Z1480 u125 125),(R u110 Z2369 110),Z3546⟩,⟨Z935,(R u50 Z1707 50),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3759⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4047,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1155 71),(R u7 Z1967 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z575,Z4132,Z575,Z575⟩,(R Z1374 u123 123),(R (R Z2219 u105 105) u123 123),Z3339⟩,⟨(R (R Z760 u8 8) u32 32),Z1526,Z2389,Z3596⟩,⟨Z993,Z1773,Z2727,Z3801⟩⟩,⟨⟨⟨Z457,Z4066,Z457,Z457⟩,(R u57 Z1229 57),(R u71 Z2003 71),Z3158⟩,⟨Z619,Z1409,Z2264,Z3415⟩,⟨(R u65 Z830 65),Z1572,Z2414,Z3656⟩,⟨Z1034,Z1831,(R u56 Z2755 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3883,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1089 70),(R Z1876 u5 5),(R u56 Z2809 56)⟩,⟨⟨Z506,(R (R Z4092 u32 32) u96 96),Z506,Z506⟩,(R Z1292 u58 58),(R u57 Z2076 57),Z3257⟩,⟨(R u110 (R u70 Z674 70) 110),Z1456,(R u110 Z2356 110),Z3500⟩,⟨(R (R Z895 u66 66) u114 114),(R u65 Z1676 65),(R (R Z2460 u44 44) u64 64),Z3719⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4032,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1126 7),(R u70 Z1935 70),(R (R Z2855 u115 115) u120 120)⟩,⟨⟨(R Z551 u44 44),Z4114,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1334,Z2170,Z3318⟩,⟨(R u71 Z720 71),Z1488,(R u110 Z2376 110),Z3568⟩,⟨Z951,Z1724,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3775⟩⟩,⟨⟨⟨Z421,Z4051,Z421,Z421⟩,(R u56 Z1170 56),(R u7 Z1974 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z579,Z4139,Z579,Z579⟩,Z1379,Z2250,Z3372⟩,⟨(R (R Z789 u72 72) u96 96),(R Z1531 u96 96),Z2394,Z3611⟩,⟨Z999,(R (R Z1795 u67 67) u115 115),Z2733,Z3826⟩⟩,⟨⟨⟨Z466,Z4072,Z466,Z466⟩,(R u57 Z1235 57),Z2016,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨(R Z628 u69 69),Z1416,Z2268,Z3427⟩,⟨(R u65 Z837 65),Z1578,Z2419,Z3665⟩,⟨Z1041,Z1837,Z2762,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4017,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1097 70),Z1889,(R u56 Z2814 56)⟩,⟨⟨Z513,(R (R Z4099 u32 32) u96 96),Z513,Z513⟩,Z1301,(R u57 Z2083 57),(R Z3261 u125 125)⟩,⟨Z686,Z1465,(R u110 Z2360 110),Z3510⟩,⟨(R u51 Z907 51),(R Z1687 u105 105),(R u110 Z2464 110),Z3733⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4036,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1139 71),(R u70 Z1944 70),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z557,Z4121,Z557,Z557⟩,(R Z1347 u59 59),(R (R Z2191 u44 44) u59 59),Z3323⟩,⟨(R u71 Z727 71),Z1500,(R u110 Z2381 110),Z3574⟩,⟨(R Z973 u52 52),(R (R Z1744 u66 66) u114 114),(R (R (R Z2695 u114 114) u115 115) u120 120),Z3782⟩⟩,⟨⟨⟨Z431,Z4055,Z431,Z431⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),(R u71 Z1988 71),Z3096⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,Z1389,Z2254,Z3380⟩,⟨(R u1 Z795 1),Z1546,Z2401,Z3632⟩,⟨Z1003,Z1799,Z2745,Z3830⟩⟩,⟨⟨⟨(R Z473 u66 66),(R (R Z4077 u32 32) u96 96),(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1252 121),(R u56 Z2025 56),(R u110 Z3200 110)⟩,⟨(R u6 Z635 6),(R Z1423 u96 96),Z2274,Z3443⟩,⟨(R u50 Z852 50),(R Z1583 u96 96),Z2424,Z3690⟩,⟨(R Z1051 u69 69),Z1846,(R u56 Z2767 56),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),Z1851,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z487,Z4082,Z487,Z487⟩,(R u121 Z1261 121),(R (R Z2060 u72 72) u120 120),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z650 6),Z1430,(R (R Z2299 u46 46) u61 61),Z3469⟩,⟨(R u50 Z863 50),(R u1 Z1647 1),Z2431,Z3708⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4022,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,(R Z1901 u69 69),Z2820⟩,⟨⟨(R Z524 u67 67),Z4104,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1318 u122 122),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3302⟩,⟨(R u7 Z700 7),(R Z1477 u125 125),(R u110 Z2366 110),Z3521⟩,⟨Z925,(R u50 Z1701 50),(R u50 Z2560 50),Z3756⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4043,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1150 71),(R u110 (R u70 Z1951 70) 110),(R u57 Z2928 57)⟩,⟨⟨Z567,Z4129,Z567,Z567⟩,(R Z1371 u123 123),Z2203,Z3333⟩,⟨Z739,Z1516,Z2386,Z3581⟩,⟨Z987,(R u51 Z1760 51),(R (R Z2721 u49 49) u61 61),Z3789⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4063,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1223 57),(R u71 Z1999 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z612,Z4166,Z612,Z612⟩,Z1403,Z2259,Z3388⟩,⟨(R u65 Z821 65),(R Z1558 u32 32),Z2411,Z3652⟩,⟨(R Z1027 u5 5),(R (R Z1825 u44 44) u52 52),(R Z2752 u125 125),Z3839⟩⟩⟩,⟨⟨⟨⟨Z141,Z3880,Z141,Z141⟩,(R u6 Z1076 6),Z1869,Z2806⟩,⟨⟨(R Z496 u3 3),Z4089,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1272,(R u57 Z2070 57),Z3245⟩,⟨(R u110 (R u70 Z668 70) 110),(R Z1451 u61 61),(R u110 Z2306 110),Z3489⟩,⟨Z876,(R Z1661 u49 49),Z2444,Z3715⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4029,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1120 7),(R u6 Z1912 6),Z2847⟩,⟨⟨Z528,Z4111,Z528,Z528⟩,Z1322,(R u110 Z2156 110),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u7 Z706 7),Z1481,(R u110 Z2371 110),Z3563⟩,⟨(R (R Z947 u67 67) u115 115),(R u50 Z1710 50),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3760⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4048,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1156 71),(R u7 Z1968 7),Z3052⟩,⟨⟨Z576,Z4135,Z576,Z576⟩,Z1375,(R (R Z2220 u105 105) u123 123),Z3341⟩,⟨(R (R Z763 u8 8) u32 32),(R Z1528 u96 96),Z2390,Z3598⟩,⟨Z994,Z1774,Z2729,Z3803⟩⟩,⟨⟨⟨Z459,Z4067,Z459,Z459⟩,(R u57 Z1231 57),(R u71 Z2004 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z622,Z1410,Z2265,Z3422⟩,⟨(R u65 Z832 65),Z1573,Z2415,Z3658⟩,⟨Z1035,Z1833,(R u50 Z2758 50),Z3858⟩⟩⟩,⟨⟨⟨⟨Z187,Z3884,Z187,Z187⟩,(R u70 Z1091 70),Z1881,(R u56 (R u51 Z2811 51) 56)⟩,⟨⟨Z507,(R (R Z4093 u32 32) u96 96),Z507,Z507⟩,(R Z1293 u58 58),(R u57 Z2078 57),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u70 Z676 70),Z1457,(R u110 Z2357 110),Z3505⟩,⟨Z898,(R u65 Z1679 65),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3721⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4033,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1127 7),(R u70 Z1938 70),(R (R Z2857 u115 115) u120 120)⟩,⟨⟨(R Z552 u44 44),Z4115,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1344 u59 59),Z2181,Z3319⟩,⟨(R u71 Z721 71),Z1490,(R u110 Z2377 110),Z3569⟩,⟨Z952,Z1730,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3776⟩⟩,⟨⟨⟨Z424,Z4052,Z424,Z424⟩,(R u56 Z1176 56),(R u7 Z1976 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z580,Z4142,Z580,Z580⟩,Z1383,Z2251,Z3373⟩,⟨(R (R Z790 u72 72) u96 96),(R Z1533 u96 96),Z2396,Z3613⟩,⟨Z1000,(R (R Z1796 u67 67) u115 115),Z2738,Z3827⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4074,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1246 121),(R u56 Z2019 56),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨(R Z630 u69 69),Z1417,Z2269,Z3437⟩,⟨Z845,Z1579,Z2420,Z3668⟩,⟨Z1043,Z1839,(R u56 (R u50 Z2764 50) 56),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4018,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1100 70),Z1890,(R u56 Z2815 56)⟩,⟨⟨Z516,(R (R Z4100 u32 32) u96 96),Z516,Z516⟩,Z1307,Z2086,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z691 7),Z1466,(R u110 Z2361 110),Z3512⟩,⟨(R u51 Z911 51),Z1693,Z2486,Z3735⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4037,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1142 71),(R u110 (R u70 Z1946 70) 110),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z559,Z4122,Z559,Z559⟩,(R Z1348 u59 59),(R (R Z2193 u44 44) u59 59),Z3325⟩,⟨(R u71 Z729 71),(R Z1505 u32 32),Z2382,Z3575⟩,⟨(R Z975 u52 52),(R (R Z1745 u66 66) u114 114),(R (R (R Z2696 u114 114) u115 115) u120 120),Z3783⟩⟩,⟨⟨⟨Z433,Z4058,Z433,Z433⟩,(R (R (R Z1214 u72 72) u96 96) u120 120),(R u71 Z1991 71),Z3097⟩,⟨⟨Z596,Z4159,Z596,Z596⟩,Z1390,Z2255,Z3382⟩,⟨(R u1 Z798 1),Z1547,Z2404,Z3639⟩,⟨Z1004,Z1800,(R Z2747 u125 125),Z3831⟩⟩,⟨⟨⟨Z474,Z4078,Z474,Z474⟩,(R u121 Z1255 121),(R u56 Z2028 56),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u6 Z638 6),(R Z1424 u96 96),Z2275,Z3445⟩,⟨(R u50 Z854 50),(R Z1584 u96 96),Z2425,Z3691⟩,⟨(R Z1053 u69 69),Z1847,(R u50 Z2770 50),Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
