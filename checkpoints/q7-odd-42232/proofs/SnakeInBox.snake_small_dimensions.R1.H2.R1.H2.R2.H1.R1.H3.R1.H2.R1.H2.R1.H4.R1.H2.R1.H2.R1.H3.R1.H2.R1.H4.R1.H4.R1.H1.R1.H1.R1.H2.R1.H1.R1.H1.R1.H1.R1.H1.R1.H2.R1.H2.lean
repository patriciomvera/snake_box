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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 44535120453701) (lf 131407546245291)) (node (node (lf 954848893111279762) (lf 109963377180726) (lf 954848893111279762) (lf 954848893111279762)) (lf 12282405043) (lf 7449862223) (lf 1153051262549885104)) (node (lf 981886983818403986) (lf 101716973658265) (lf 123709622509769) (lf 3178765)) (node (lf 12013887651) (lf 69823216705567) (lf 52232909938719) (lf 3227975))) (node (node (node (lf 630829) (lf 3539325) (lf 630829) (lf 630829)) (lf 7315234853) (lf 128106595131529) (lf 68726792478765)) (node (node (lf 118207768879251) (lf 136351925076026) (lf 118207768879251) (lf 118207768879251)) (lf 11363446580124630417428) (lf 1513262256791076940) (lf 140754200232120)) (node (lf 12684861589) (lf 34638576115739) (lf 8265118743802991411352) (lf 3277079)) (node (lf 94569275629730) (lf 1597507) (lf 140202699612375) (lf 3473749))) (node (node (node (lf 5570207763) (lf 123155503644696) (lf 5570207763) (lf 5570207763)) (lf 3154468903) (lf 129207314784459) (lf 69826438324303)) (node (node (lf 84626873552489231146975240) (lf 128656283091016) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 34638307680279) (lf 6107586627) (lf 210015244501054)) (node (lf 10805829783) (lf 855787295844221098) (lf 15101288653) (lf 3408169)) (node (lf 100067236438178) (lf 5704818755) (lf 193520556703776) (lf 3408225))) (node (node (node (lf 29139004497941) (lf 138549740404776) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 1679563) (lf 17248936169)) (node (node (lf 50031738724379) (lf 139652339056726) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813337) (lf 1540282755446358086) (lf 17249018081)) (node (lf 123156108132508) (lf 103916399665309) (lf 1008926177527169180) (lf 3424567)) (node (lf 128104447385737) (lf 4899528771) (lf 24025874502) (lf 3359083)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 1477224663142154248) (lf 131407411962027)) (node (node (lf 30238247673875) (lf 123157516910646) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 16040730831) (lf 1851570)) (node (lf 4093878299) (lf 833265998702641304) (lf 119311441666201) (lf 3326221)) (node (lf 29139809902627) (lf 105015911309487) (lf 69825364418591) (lf 3457353))) (node (node (node (lf 1679533) (lf 3441023) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 8560262138234951729288) (lf 16980484331)) (node (node (lf 100615985488019) (lf 1736788) (lf 100615985488019) (lf 100615985488019)) (lf 101716973740181) (lf 15101206735) (lf 25502392428)) (node (lf 2214846491) (lf 11584825526706189451290) (lf 1794139) (lf 3244315)) (node (lf 2751782947) (lf 5033746499) (lf 140202699579599) (lf 3408215))) (node (node (node (lf 3422773267) (lf 139648178307096) (lf 3422773267) (lf 3422773267)) (lf 7449600047) (lf 129207314768067) (lf 13503584176538449985582)) (node (node (lf 119307280507029) (lf 117661971955796) (lf 119307280507029) (lf 119307280507029)) (lf 11437260579666835849238) (lf 46734814781461) (lf 140754603065566)) (node (lf 12819095707) (lf 855786745484361882) (lf 16980336853) (lf 3260715)) (node (lf 10920724719606218145828) (lf 5704884293) (lf 123710025179345) (lf 3375461))) (node (node (node (lf 10182836931263069331474) (lf 1474612) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11879686313) (lf 15906513101) (lf 17248936113)) (node (node (lf 10404368998033204142098) (lf 128657893703776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136281) (lf 12617996332616565440534) (lf 3195139)) (node (lf 2617548835) (lf 139100905971885) (lf 1135030265628426396) (lf 3178809)) (node (lf 8560081976655523119240) (lf 5839052867) (lf 196819963920422) (lf 3195245)))) (node (node (node (node (lf 145138219417609) (lf 3187075) (lf 145138219417609) (lf 145138219417609)) (lf 1053944579064422562) (lf 110514274869385) (lf 1071986469458493610)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 14966972615) (lf 25233924152)) (node (lf 10478020867438799962132) (lf 1116994424494424216) (lf 136903762026697) (lf 3260687)) (node (lf 3020234789) (lf 140200551866527) (lf 140202833862875) (lf 3342667))) (node (node (node (lf 1433759) (lf 98966247473176) (lf 1433759) (lf 1433759)) (lf 15906250925) (lf 58829979623499) (lf 139104127639725)) (node (node (lf 819742003801809042) (lf 1917034) (lf 819742003801809042) (lf 819742003801809042)) (lf 846777897163571348) (lf 1008921229322191048) (lf 17249050861)) (node (lf 2080595991) (lf 105016045559963) (lf 1558297154224209946) (lf 3178785)) (node (lf 3691372583) (lf 15235326147) (lf 9371954918371161194654) (lf 3539287))) (node (node (node (lf 12013723795) (lf 1376296) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 5436448843) (lf 17114718415)) (node (node (lf 101715631349897) (lf 136353669906516) (lf 101715631349897) (lf 101715631349897)) (lf 105015642841239) (lf 186922681532436) (lf 140203706269886)) (node (lf 14966841503) (lf 68723570860085) (lf 15101239501) (lf 3375413)) (node (lf 97318121824421) (lf 117111747322053) (lf 15772442819) (lf 3506533))) (node (node (node (lf 99516339626131) (lf 119858847760436) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 1695823) (lf 17248886993)) (node (node (lf 120409073885339) (lf 136355146301546) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 122060287959190) (lf 3416479)) (node (lf 10699336765825203077155) (lf 1135011022429913244) (lf 69825498701915) (lf 3277117)) (node (lf 1400875) (lf 118210990497987) (lf 136904835670185) (lf 3285391)))) (node (node (node (node (lf 13423018121) (lf 3416479) (lf 13423018121) (lf 13423018121)) (lf 3288703013) (lf 128106595147913) (lf 8389501035)) (node (node (lf 10256777031044749778962) (lf 117660227125306) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 33538661834773) (lf 1712209) (lf 141303956054201)) (node (lf 1286299) (lf 34638710399003) (lf 123709622395033) (lf 3227925)) (node (lf 95119098552483) (lf 1144019321196298414) (lf 123710025162911) (lf 3277139))) (node (node (node (lf 1204243) (lf 109961363914776) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 12175256455500821782594) (lf 1957999)) (node (node (lf 963870386419851410) (lf 116561655005256) (lf 963870386419851410) (lf 963870386419851410)) (lf 1499191) (lf 5704933395) (lf 2089087)) (node (lf 6375596055) (lf 105015911276715) (lf 14698504347) (lf 3227941)) (node (lf 100617059377319) (lf 1017924579749298371) (lf 193520556818512) (lf 3490139))) (node (node (node (lf 29138736029715) (lf 119858042454056) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 7315529805) (lf 1144045712696787118)) (node (node (lf 7969822186296669536392) (lf 123159664394326) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855785096552431766) (lf 118761551593620) (lf 141304358969569)) (node (lf 53328528777241) (lf 68723570810909) (lf 16980385949) (lf 3506485)) (node (lf 128105521160359) (lf 116561924366530) (lf 23891640356) (lf 3424615))) (node (node (node (lf 117108525703317) (lf 138550545711156) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 6375989323) (lf 1153052362330144944)) (node (node (lf 120409073868947) (lf 139654620758136) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297269) (lf 123709622509781) (lf 3547567)) (node (lf 15235063971) (lf 34638576148527) (lf 53332690001951) (lf 3547567)) (node (lf 10994736874783114616866) (lf 117661167575234) (lf 59930564976683) (lf 3424627))))) (node (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (lf 129205167038635) (lf 40136939708425) (lf 130307900334251)) (node (node (lf 954862087519248530) (lf 116560447045686) (lf 954862087519248530) (lf 954862087519248530)) (lf 12550840499) (lf 14027448523) (lf 679987)) (node (lf 1286173) (lf 136901614280873) (lf 136904298930391) (lf 3195149)) (node (lf 15235113123) (lf 69823216672815) (lf 69825364451407) (lf 3342663))) (node (node (node (lf 147339658756124) (lf 3359103) (lf 147339658756124) (lf 147339658756124)) (lf 7315365933) (lf 119311039013001) (lf 8389501005)) (node (node (lf 100615985504407) (lf 138550948364346) (lf 100615985504407) (lf 100615985504407)) (lf 11363464594523139899412) (lf 114912858317001) (lf 136904768684216)) (node (lf 1286293) (lf 11584834534455804051498) (lf 9150593986187843240088) (lf 3490073)) (node (lf 98967322140834) (lf 4765294659) (lf 122610245099679) (lf 3490133))) (node (node (node (lf 1812127763) (lf 128653061865496) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 120410416439491) (lf 69826438324271)) (node (node (lf 10330428900450345598996) (lf 136352864600136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437260579666835947558) (lf 6107586579) (lf 1720444884026638398)) (node (lf 12819112095) (lf 855787295844221082) (lf 16980386011) (lf 3457321)) (node (lf 1384489) (lf 46734412161093) (lf 15101321433) (lf 3440993))) (node (node (node (lf 46731190542357) (lf 139649252048936) (lf 46731190542357) (lf 46731190542357)) (lf 167129056133164) (lf 15906480331) (lf 16040927441)) (node (node (lf 50031738740763) (lf 123159932829786) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136309) (lf 1540282755446358038) (lf 1157564759124410592)) (node (lf 123156108132504) (lf 139100906021045) (lf 1135030266031145116) (lf 3473719)) (node (lf 101716705222793) (lf 47834058006599) (lf 24025874470) (lf 3391851)))) (node (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 1477224663142137864) (lf 129207851638955)) (node (node (lf 47830433718291) (lf 128655075131446) (lf 47830433718291) (lf 47830433718291)) (lf 12282388643) (lf 13893198023) (lf 2039929)) (node (lf 2214830101) (lf 1116994424628740264) (lf 136903762043033) (lf 3162383)) (node (lf 2751766563) (lf 105015911309471) (lf 105784551419033653416149022) (lf 3490121))) (node (node (node (lf 13691617436) (lf 3473791) (lf 13691617436) (lf 13691617436)) (lf 15906218155) (lf 8560262142083443769480) (lf 15906726093)) (node (node (lf 118208171532435) (lf 1753174) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447573) (lf 14027432137) (lf 208915598770236)) (node (lf 2214846487) (lf 11584834533905444192282) (lf 50033349713947) (lf 3277083)) (node (lf 3154452519) (lf 5570617411) (lf 140202699579551) (lf 3424599))) (node (node (node (lf 10134659219) (lf 98967321215016) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 981897982156300482) (lf 17114718443)) (node (node (lf 101715631349911) (lf 119860995244116) (lf 101715631349911) (lf 101715631349911)) (lf 11437260579116744491030) (lf 186922681647172) (lf 140754603065534)) (node (lf 14966579355) (lf 1548349) (lf 14698586269) (lf 3309867)) (node (lf 10920724715757726105608) (lf 11953868503918762827842) (lf 15101272273) (lf 3391845))) (node (node (node (lf 10182981046451145187346) (lf 109963242962996) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 97318457409704) (lf 1679557) (lf 17248919785)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 122610110881943) (lf 3219847)) (node (lf 2885984291) (lf 139100905971869) (lf 1826911) (lf 3359035)) (node (lf 8560118005452542083208) (lf 5839118407) (lf 16712016073) (lf 3244397)))) (node (node (node (node (lf 145140366901257) (lf 3219847) (lf 145140366901257) (lf 145140366901257)) (lf 1417261) (lf 119311039013063) (lf 1062978719843958954)) (node (node (lf 47832446984211) (lf 1523770) (lf 47832446984211) (lf 47832446984211)) (lf 6863008549520194945170) (lf 16040714439) (lf 25233924152)) (node (lf 10805813403) (lf 1531963) (lf 119311307448473) (lf 3293455)) (node (lf 3557105701) (lf 140200551833775) (lf 123710025195679) (lf 3178833))) (node (node (node (lf 1695903) (lf 100065759117336) (lf 1695903) (lf 1695903)) (lf 12684992677) (lf 50033081278531) (lf 16980484301)) (node (node (lf 963857191877664914) (lf 2031736) (lf 963857191877664914) (lf 963857191877664914)) (lf 828761849185206420) (lf 5839167571) (lf 17249050813)) (node (lf 4228112411) (lf 103916399648939) (lf 1558295504352788506) (lf 3277089)) (node (lf 10846928735012546469922) (lf 13624729795) (lf 9371954918371161129118) (lf 3359067))) (node (node (node (lf 12013756563) (lf 109962437656616) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 5167996997) (lf 17114718383)) (node (node (lf 6789122479188201341064) (lf 138552693194836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552530086) (lf 14564368581) (lf 141304359002361)) (node (lf 8191210140627843104918) (lf 68723570860077) (lf 16980386005) (lf 3391797)) (node (lf 92919941079177) (lf 954875284611965122) (lf 15772442787) (lf 3539301))) (node (node (node (lf 117108525670547) (lf 123157382692916) (lf 117108525670547) (lf 117108525670547)) (lf 3557187619) (lf 5436465223) (lf 17248886961)) (node (node (lf 102815008776339) (lf 138554169589866) (lf 102815008776339) (lf 102815008776339)) (lf 11511308765289750265880) (lf 118761685827734) (lf 3449251)) (node (lf 11208532131) (lf 1135011022429847708) (lf 53332690034719) (lf 3277119)) (node (lf 58827831877675) (lf 118211393167559) (lf 136355079848104) (lf 3482023)))) (node (node (node (node (lf 13423149193) (lf 3441021) (lf 13423149193) (lf 13423149193)) (lf 4094042157) (lf 128107132035269) (lf 7315742797)) (node (node (lf 10256777044239291965458) (lf 119859250413626) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 29140480991253) (lf 53331750412361) (lf 136904835801273)) (node (lf 10805813397) (lf 33539064487979) (lf 136904298930329) (lf 3277077)) (node (lf 99517145063587) (lf 1144019321196298398) (lf 140202833862863) (lf 3375445))) (node (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 12175328513094859710530) (lf 8523735147)) (node (node (lf 1253401) (lf 117661166649416) (lf 1253401) (lf 1253401)) (lf 31339772796951) (lf 6107619411) (lf 69826438225983)) (node (lf 6375858207) (lf 105015911276699) (lf 122610245001371) (lf 3227943)) (node (lf 100617059360931) (lf 1613893) (lf 193520556818464) (lf 3318163))) (node (node (node (lf 46730922074131) (lf 123156577386536) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 7315497029) (lf 16040960233)) (node (node (lf 7969822190145161576584) (lf 128657222615126) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855784546461073558) (lf 1761367) (lf 17249067233)) (node (lf 1297054836638056472) (lf 11658617006051033448476) (lf 16980287693) (lf 3522869)) (node (lf 97318121808009) (lf 116561924391109) (lf 23891312676) (lf 3457383))) (node (node (node (lf 117110136316053) (lf 139650057355316) (lf 117110136316053) (lf 117110136316053)) (lf 3691405331) (lf 7449731147) (lf 1071986469257216176)) (node (node (lf 837756402579759250) (lf 139654889193596) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 119311441764553) (lf 3383707)) (node (lf 11476983971) (lf 34638576148511) (lf 69825498701903) (lf 3342661)) (node (lf 102816082665643) (lf 117661570236615) (lf 1630363545496281162) (lf 3473779))))) (node (node (node (node (node (lf 141841429446674) (lf 3408249) (lf 141841429446674) (lf 141841429446674)) (lf 129204361715875) (lf 1477224663142154308) (lf 130307900137643)) (node (node (lf 954862087519273109) (lf 117659958689846) (lf 954862087519273109) (lf 954862087519273109)) (lf 12148170915) (lf 14027448519) (lf 24830951474)) (node (lf 2214830107) (lf 136901614280857) (lf 123709622509721) (lf 3244301)) (node (lf 8338730055520019054755) (lf 69823216672799) (lf 69825364451359) (lf 3375433))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 7969930299079227113608) (lf 8389500973)) (node (node (lf 118208171548823) (lf 139650460008506) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608667668) (lf 14027448525) (lf 1153058409375531192)) (node (lf 1548445) (lf 11584834534455804051482) (lf 9150593986187843141784) (lf 3162395)) (node (lf 98967590576290) (lf 5033730115) (lf 140202699612367) (lf 3539285))) (node (node (node (lf 3422740499) (lf 136349643374616) (lf 3422740499) (lf 3422740499)) (lf 4228243495) (lf 129206509461699) (lf 8523735119)) (node (node (lf 10330428900450345598984) (lf 138551887888456) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11437260579666835947542) (lf 102157552558725185994768402) (lf 141304358756543)) (node (lf 14966595743) (lf 855787295844155546) (lf 15101288605) (lf 3522857)) (node (lf 22542605918217) (lf 5167980613) (lf 15101321425) (lf 3490145))) (node (node (node (lf 46732801155093) (lf 100067638165556) (lf 46732801155093) (lf 46732801155093)) (lf 11879702701) (lf 14027432133) (lf 16040927409)) (node (node (lf 50031738707987) (lf 136354072559706) (lf 50031738707987) (lf 50031738707987)) (lf 31339772715033) (lf 1540278906820018198) (lf 3162371)) (node (lf 123156108116120) (lf 139100906021037) (lf 1135030266031079580) (lf 3506487)) (node (lf 6789194545579406164104) (lf 5302198343) (lf 24025546790) (lf 3457387)))) (node (node (node (node (lf 13020446866) (lf 3506553) (lf 13020446866) (lf 13020446866)) (lf 1053937981860438178) (lf 114912455614661) (lf 1071986469458690250)) (node (node (lf 30238650343447) (lf 136351656640566) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 14966972619) (lf 3080313)) (node (lf 4093911069) (lf 1116994424628740248) (lf 136904298930389) (lf 3211535)) (node (lf 3557072931) (lf 140200551866551) (lf 123710025195735) (lf 3195211))) (node (node (node (lf 385055) (lf 3506559) (lf 385055) (lf 385055)) (lf 11879686309) (lf 8560262142083443753096) (lf 15906726061)) (node (node (lf 118209782145171) (lf 1785946) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 15101206733) (lf 25502392380)) (node (lf 4228128799) (lf 105016045559987) (lf 1558297154224275530) (lf 3440925)) (node (lf 3691323431) (lf 13356277955) (lf 9371954918371161194702) (lf 3473751))) (node (node (node (lf 10403094675) (lf 100066832859176) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 1053955576194228418) (lf 16040943823)) (node (node (lf 101715094462601) (lf 123159530176596) (lf 101715094462601) (lf 101715094462601)) (lf 101717107957911) (lf 186922681647124) (lf 140754602934462)) (node (lf 12819095703) (lf 33539064504365) (lf 16980336845) (lf 3178801)) (node (lf 10920724719606218145800) (lf 117111478853827) (lf 17248821409) (lf 3424613))) (node (node (node (lf 99516071190675) (lf 116560312827956) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 15906480325) (lf 15906709713)) (node (node (lf 102814874558611) (lf 138553498501216) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119913) (lf 122609976533143) (lf 3227907)) (node (lf 2886000675) (lf 851282596235411612) (lf 53332690034775) (lf 3391803)) (node (lf 8560118009301034123400) (lf 12027664488512367419458) (lf 16712016041) (lf 3342701)))) (node (node (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (lf 3288703019) (lf 114912455614601) (lf 1071985919098699946)) (node (node (lf 47832447049751) (lf 109963645616186) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 16040845519) (lf 25233924152)) (node (lf 10537361557) (lf 34638710399027) (lf 136903762026649) (lf 3326223)) (node (lf 3557138469) (lf 140200551833759) (lf 123710025162959) (lf 3342673))) (node (node (node (lf 1695919) (lf 102264782405656) (lf 1695919) (lf 1695919)) (lf 15906218149) (lf 58829979639883) (lf 16980484269)) (node (node (lf 963870386017198226) (lf 2064508) (lf 963870386017198226) (lf 963870386017198226)) (lf 846776247694688404) (lf 6107603027) (lf 16980484285)) (node (lf 6375596059) (lf 103916399648923) (lf 14967070923) (lf 3522851)) (node (lf 96218610196643) (lf 15235342531) (lf 9371954918370892693662) (lf 3391835))) (node (node (node (lf 801725406134829203) (lf 116559507521576) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226795) (lf 7315497035) (lf 140203773485263)) (node (node (lf 7969714099905612644488) (lf 139652204838996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530070) (lf 14564368533) (lf 17249067261)) (node (lf 1318945) (lf 68723570860061) (lf 15101239453) (lf 3424565)) (node (lf 128104447402149) (lf 112163609419970) (lf 128658095751330) (lf 3359079))) (node (node (node (lf 117110136283283) (lf 128654940913716) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 6376005711) (lf 15638077617)) (node (node (lf 120407194820755) (lf 139653681234026) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974313) (lf 999917878962077846) (lf 3482023)) (node (lf 11476967587) (lf 1135011022027194524) (lf 53332690001999) (lf 3309887)) (node (lf 58827831861283) (lf 118211393151171) (lf 1925227) (lf 3359091)))) (node (node (node (node (lf 368669) (lf 3473789) (lf 368669) (lf 368669)) (lf 7315267629) (lf 114912455598217) (lf 7315742765)) (node (node (lf 87421443301523) (lf 123157785346106) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608782372) (lf 53331750395977) (lf 140754200363224)) (node (lf 12684894365) (lf 33539064487963) (lf 136903761928345) (lf 3162391)) (node (lf 99517413499043) (lf 1144019321196232862) (lf 140202833862815) (lf 3391829))) (node (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 129206509478091) (lf 7449960527)) (node (node (lf 18143619768341) (lf 119860189937736) (lf 18143619768341) (lf 18143619768341)) (lf 31339772698647) (lf 5839151171) (lf 210015244632158)) (node (lf 86441664369572614550798358) (lf 105015911211163) (lf 122060489179290) (lf 3309863)) (node (lf 95668787273890) (lf 4899512387) (lf 1585320401457250336) (lf 3342687))) (node (node (node (lf 46731190509587) (lf 128654135607336) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 14027432139) (lf 16040960209)) (node (node (lf 7969822190145161560200) (lf 136353804124246) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 52232641470535) (lf 17249050873)) (node (lf 123705863954585) (lf 11658900734477227884572) (lf 16980287645) (lf 3359031)) (node (lf 128104984289445) (lf 1630279) (lf 195720318058532) (lf 3506535))) (node (node (node (lf 117110136348821) (lf 102266795671606) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 6375989319) (lf 1153052362329948336)) (node (lf 981871590655615122) (lf 136901614297257) (lf 136903762043093) (lf 3178761)) (node (lf 12013854883) (lf 69823216705591) (lf 69825498701855) (lf 3162439)) (node (lf 129204361732267) (lf 117661570228418) (lf 1630363545496281130) (lf 3506547))))) (node (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 1477220814650114056) (lf 131407411962059)) (node (node (lf 1237015) (lf 119858981978166) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 14966989007) (lf 1859763)) (node (lf 1946378261) (lf 136901614182553) (lf 136903762043081) (lf 3260685)) (node (lf 1351717) (lf 11732412989545260630046) (lf 69825364418639) (lf 3408201))) (node (node (node (lf 1679517) (lf 3408255) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 8560226109437932765320) (lf 13429788191944845393964)) (node (node (lf 118209782161559) (lf 1638472) (lf 118209782161559) (lf 118209782161559)) (lf 103916265447603) (lf 14027448521) (lf 2072701)) (node (lf 1302559) (lf 11584834534455803985946) (lf 9150593986187708924056) (lf 3195163)) (node (lf 1368103) (lf 5570601027) (lf 140202699612319) (lf 3359063))) (node (node (node (lf 5570224147) (lf 138548666662936) (lf 5570224147) (lf 5570224147)) (lf 7449468967) (lf 129207314800843) (lf 8523735087)) (node (node (lf 101715094462613) (lf 139651399532616) (lf 101715094462613) (lf 101715094462613)) (lf 11437233557518980268054) (lf 1744981) (lf 140203773386943)) (node (lf 10671579287) (lf 846779546229620890) (lf 14698586317) (lf 3195179)) (node (lf 89462576903014139050622984) (lf 5704851525) (lf 17248821471) (lf 3514795))) (node (node (node (lf 46732801187861) (lf 102266661453876) (lf 46732801187861) (lf 46732801187861)) (lf 11879702697) (lf 1712333) (lf 17248936145)) (node (node (lf 10404224882845128286226) (lf 139652607492186) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279136297) (lf 1540282755446259734) (lf 3187075)) (node (lf 1335331) (lf 139100906021021) (lf 1135026967093543068) (lf 3522871)) (node (lf 8560118009301034123428) (lf 5839069255) (lf 196819963920422) (lf 3178861)))) (node (node (node (node (lf 40134926082057) (lf 3539321) (lf 40134926082057) (lf 40134926082057)) (lf 1053944578930204834) (lf 128106595147973) (lf 1071986469458690218)) (node (node (lf 47830836387863) (lf 138550679928886) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 16040714443) (lf 25233924152)) (node (lf 4093878293) (lf 1116994424628641944) (lf 123709622493337) (lf 3244303)) (node (lf 29140078370853) (lf 140200551866543) (lf 123710025195727) (lf 3293515))) (node (node (node (lf 148439304618014) (lf 92369177608216) (lf 148439304618014) (lf 148439304618014)) (lf 12685025453) (lf 1663051) (lf 139104127639757)) (node (node (lf 118209782210711) (lf 1835104) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571364) (lf 15101206729) (lf 208915598770236)) (node (lf 6375612447) (lf 105016045559979) (lf 1558297154224275482) (lf 3440927)) (node (lf 3691307043) (lf 13624713411) (lf 8265145767599913156766) (lf 3490135))) (node (node (node (lf 10403111059) (lf 102265856147496) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 1053962173398221003) (lf 16040943791)) (node (node (lf 119309428007063) (lf 128657088397396) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091735) (lf 1531270608053633044) (lf 1153061708313116862)) (node (lf 14966579351) (lf 33539064504349) (lf 16980336797) (lf 3211569)) (node (lf 10920724719606218129416) (lf 117111747289283) (lf 9445746397715736690848) (lf 3457381))) (node (node (node (lf 117108257235091) (lf 117659824472116) (lf 117108257235091) (lf 117108257235091)) (lf 3691421747) (lf 1941709) (lf 17248919761)) (node (node (lf 120407060603027) (lf 139653010145376) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119897) (lf 122060287959238) (lf 3350935)) (node (lf 3422871587) (lf 1135011022429913260) (lf 53332690034767) (lf 3178813)) (node (lf 8560118009301034107016) (lf 113812943986883) (lf 15638012073) (lf 3162479)))) (node (node (node (node (lf 11275534473) (lf 3391869) (lf 11275534473) (lf 11275534473)) (lf 3020251173) (lf 128107668906183) (lf 1941613)) (node (node (lf 10256632915856673923090) (lf 116560715481146) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 33538661834789) (lf 8781650092566125297862) (lf 141303956185273)) (node (lf 12684861595) (lf 34638710399019) (lf 136904298930377) (lf 3195157)) (node (lf 10773132750418941878306) (lf 860289795624386718) (lf 140202833862871) (lf 3162451))) (node (node (node (lf 13825851550) (lf 1245208) (lf 13825851550) (lf 13825851550)) (lf 15906349229) (lf 58829979607107) (lf 1135037413930401964)) (node (node (lf 963870386419859607) (lf 2080894) (lf 963870386419859607) (lf 963870386419859607)) (lf 846777897163456660) (lf 5704933443) (lf 140754468831420)) (node (lf 4228112407) (lf 103916399583387) (lf 14967070875) (lf 3178789)) (node (lf 100616656707747) (lf 15235375299) (lf 1843297) (lf 3440987))) (node (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 5436448837) (lf 140203773485231)) (node (node (lf 7969822190145161576596) (lf 119861129461846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828762948696850582) (lf 14295802005) (lf 17249067257)) (node (lf 53328528793625) (lf 68723570810925) (lf 16980385997) (lf 3473717)) (node (lf 101716705222823) (lf 116561655931074) (lf 23891640388) (lf 3408231))) (node (node (node (lf 99516339658901) (lf 136351522422836) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 7449747535) (lf 1153052362330144976)) (node (node (lf 120409073901723) (lf 138555109113976) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974297) (lf 122060220711062) (lf 3514795)) (node (lf 12013838499) (lf 1564735) (lf 69825498701911) (lf 3350935)) (node (lf 10994520702001000833058) (lf 113263121064130) (lf 61030211084363) (lf 3391859)))) (node (node (node (node (lf 630813) (lf 3506557) (lf 630813) (lf 630813)) (lf 4094009381) (lf 128107668906181) (lf 68726792478797)) (node (node (lf 100615582834835) (lf 128655343566906) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608782356) (lf 1513254010252525640) (lf 140754200363192)) (node (lf 1319069) (lf 34638576115755) (lf 9150593986187843240136) (lf 3227927)) (node (lf 99517413531813) (lf 1144019320927797406) (lf 122610245099727) (lf 3424597))) (node (node (node (lf 3422724115) (lf 119856968712216) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 129206375243971) (lf 7449960495)) (node (node (lf 18143619751945) (lf 123158724870216) (lf 18143619751945) (lf 18143619751945)) (lf 34638307680295) (lf 5839151123) (lf 210015244632126)) (node (lf 10805829787) (lf 102816351084699) (lf 15101288661) (lf 3375401)) (node (lf 100066833784994) (lf 46734412128323) (lf 1585320401457250336) (lf 3375457))) (node (node (node (lf 46732801122323) (lf 136350717116456) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 13758980293) (lf 16040960177)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 31339772813353) (lf 47834326425623) (lf 17249050849)) (node (lf 88521290514584) (lf 103916399665325) (lf 1135030266031145164) (lf 3408183)) (node (lf 128105521160357) (lf 47833655337027) (lf 7449665575) (lf 3539303))) (node (node (node (lf 810733705035423890) (lf 1490998) (lf 810733705035423890) (lf 810733705035423890)) (lf 3959840787) (lf 7449731143) (lf 1153052362061512880)) (node (lf 981886983952629915) (lf 136901614297241) (lf 119311441764505) (lf 3227913)) (node (lf 15235080355) (lf 69823216705583) (lf 69825364451415) (lf 3211591)) (node (lf 102815948431523) (lf 1646665) (lf 1630363545428901930) (lf 3539315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21fc47ec2e310d1 0x240603d84d891ff 0x1832481c0a709e5 0x200a482c3b1075e) (w 0x1a1434787f5104a 0x2426379881a920f 0x1c34017490b8d52 0x1ba4409870c921b)) (q (w 0x6c4487c005005e 0xf1c45f4911835e 0x24561be86be9227 0x18be318862f0055) (w 0x1e4a48bc7d50bc1 0x200c34649199022 0x24763d3891b8df6 0x176248cc9190e15))) (q (q (w 0x20943ae491f830e 0xb0c491c8031243 0x204438049258d26 0x14493c0230dca) (w 0x184a495c0671253 0x12496c5d10892 0x1bac38146e58dca 0x24be38686eb8046)) (q (w 0x185411b84630055 0x153401549318c1e 0x140ca89269267 0x245e37d8916924f) (w 0xda49ac6fb0f35 0x24e62d389378b4a 0x1e9a489c9131199 0x6b41614935926a)))) (q (q (q (w 0x24f604882c49277 0x175c49fc6f50f9d 0x250e09283429283 0x1f6a4a2c0570999) (w 0x25263b189478fe6 0x24e04a80931221 0x1f2c4a5c8191009 0x253e36a86c8929b)) (q (w 0xe3c01b49518ca2 0x209439f49538722 0x118c115802a8e7f 0x255e36b86c892ab) (w 0x1f824acc25d006d 0x18642fd47e1904a 0x2576104861492b7 0x13c24acc49312b1))) (q (q (w 0x12d4342495f89fa 0x1b6428d86a092c3 0x25961e385da92c7 0x1d444b3c8250fa9) (w 0xb7c0d682a10bca 0xd4414e496984de 0x1fc43a4496b84e2 0x1b8434e47498e56)) (q (w 0xa0417c82d692db 0x252e4a5875292df 0x13ec27949718d26 0x1e06400878092e7) (w 0x1eac4bac8091051 0x138424085e092ef 0x1bdc3c5497987d6 0x25f63e585da92f7))))) (q (q (q (q (w 0x1bec4bfc8030d29 0x1dae37d876a9303 0x25f239dc8010e75 0x260e402897d8de2) (w 0xf942f049858d26 0x26262d084f6930f 0x200a4c5c687055d 0x263e2f0898d92ce)) (q (w 0x200c4c8c8251045 0x265649f87569327 0x1e724cbc3030d45 0x1f1c3ac49999032) (w 0x267615087a31337 0x267e3e787f30f41 0x1bdc3d149a1899e 0xa0417a82d69347))) (q (q (w 0x269e4c98690934b 0x16ac4d4c653006d 0x26b640286909357 0x13da3adc6f90eb5) (w 0x165c27849af8b46 0x13c24d9c4f91363 0x15c436049b58ad6 0x26e637887d6936f)) (q (w 0x1a824d8c5031361 0x13f435149bb89fa 0x1bc440b86ac937b 0x270640c8816937f) (w 0x271635689c3900a 0x111c29e49c78d2a 0x1d0a4e5c59f1393 0xbe416a47438dea)))) (q (q (q (w 0x251c2f249cd8502 0x1c9e4098726939f 0x274601780e90e1a 0x1afa4e9c2830685) (w 0xe7a4eac6c10902 0x17c44cb49d782a2 0x1c96408872493b3 0x17a24edc6f3100d)) (q (w 0x17ac34e45e98c76 0x277e4ba86be93bb 0xaa391c7c70e45 0x20643e549e18c6a) (w 0x13c24f2c78713c7 0x269c35e49e78b1a 0x1d4e40c875293d3 0x1af23b7c76f06b9))) (q (q (w 0xbe4350447788ee 0x1ab437b881e93d7 0x96401b46f78f46 0x1b2c4d586cc93db) (w 0x208e48d88229357 0xd0a48dc5770d81 0x1e7a4f7c289071a 0x18cc4f049f19212)) (q (w 0x27ce4d0896493c3 0x1af24fac9910f91 0x1be43a249f78c8a 0x1bec3ea85e48df3) (w 0xbe4351474592fe 0x27e61d683f692ff 0x183a4fdc0f90a79 0x15b429749fd8d0e)))))) (q (q (q (q (q (w 0x20943c249ff8976 0xd4419247858faa 0xbc37787149403 0xaa38ac7bd0ddf) (w 0x11d423b47bd8c66 0x11de1f385e088eb 0x1ef61b583690f79 0xe1c38887f10ee5)) (q (w 0x259c3e44773805e 0x281641287a69407 0x13823d5c8090f55 0x15dc48d8a0792ee) (w 0x20943e44a0987ce 0x283632589569417 0x1aa4507c9911029 0x284e4cc84d09423))) (q (q (w 0x1e8437a87cf0bb5 0x2856182869e8deb 0x201250bc3050d41 0x1fcc3c44a199332) (w 0x286e4ed868c8f13 0x1a3250ec8230d81 0x28863788a1f900a 0x7aa511c4cf0f3a)) (q (w 0x94433b41b5836a 0x25343464a258d02 0x28a627f84f2944f 0x24ca515c5190b9d) (w 0x104c27b49338a9e 0x11ac1ec441389e2 0xf4e23583d2945b 0x11bc01585590c6d)))) (q (q (q (w 0x28c6230844a945f 0x2782519c0510161 0xdba51ac6b70aba 0xf621b7c371004a) (w 0x24a21b8c3af08be 0x39421bc4370862 0x7d4297852d01c2 0x267c26541f383e6)) (q (w 0x205a51bc3c70bae 0x28e63548a219442 0x175c51dc90b0f99 0xa7a51fc3c7147b) (w 0x268c2664a4180ca 0x18643544a43901a 0x291e3788817148b 0x1b92524c3e709c1))) (q (q (w 0xeec21346e58dce 0x292e1e385d68dcf 0x12cc526c0650999 0x201e4858806949f) (w 0x8a485c2ef0d21 0x18414f47018e02 0x17f422a843894a3 0x2441634a538bfe)) (q (w 0x295e04884e494ab 0x1ba2497c92f005d 0x277c3b046e99026 0x9dc34249df8586) (w 0x296e1db868894b3 0x24a252ec6190d55 0x179252fc4b70972 0xf142eb4a61835a))))) (q (q (q (q (w 0x298e31d85e2878b 0x299617c8281055d 0xb12484c9090f99 0x242452e4a6784ee) (w 0x29ae2bb86bc94d3 0x206c37987cd0bb1 0x29be31d85e094db 0x1ada538c5d50d11)) (q (w 0x113429e4a738daa 0x1bc43e585d894eb 0x241a3e5c691100a 0x289c2ec4a778966) (w 0x29ee0ab85be94f3 0x1a7a53ec4b30999 0x289c4b24a7f8606 0x2a0e0bc86889503))) (q (q (w 0x132a542c4b30995 0x1e9c2714a87878e 0x2a263cd80910df6 0x1762545c09109c5) (w 0x28144014a8d8c2e 0x2a4618280dc951f 0x16ea549c1930541 0x1e9e3d386fb0f7e)) (q (w 0x1ab254ac1930bb5 0x24d42654a978696 0x12cc1f383c709c2 0x1ea440c87f69533) (w 0x1c00485d49537 0x1bec3fa8684953b 0x1ebc3e38764953f 0x2a8e0d785e29543)))) (q (q (q (w 0x1a4a552c0a701b5 0x20243ec46939486 0x1d82554c829154f 0x2aae41487619012) (w 0x178c4dcc9b90fed 0x6b42f14aad8d0a 0x2ac603282a0955f 0x2a1a559c9670f35)) (q (w 0x1f043cec6f10f3a 0x1bcc41486bc956b 0x208c35e46f38fb2 0x2ade2858a168fb3) (w 0x1d7255cc6090691 0x64c2ec4a0b9416 0x2af654e86889577 0xc3a55fc3bb09b1))) (q (q (w 0x28a2560c30b00f6 0x1d415a4a29814e 0xddc31c86ca9587 0x1d743ea82c30bc6) (w 0x2afe02b8abe8ebb 0x2572562c6170d6d 0xbfc06d495d8ba6 0x2b264e087c0958f)) (q (w 0x1af2403c8070d1d 0x2b363548acb941e 0x372567ca0f0d59 0x1cfc3fa4ad180f6) (w 0x1aa239fc6850396 0x1aa2378c6f1102e 0x1bee3ea86fb102a 0x139a40bc3510d59))))))) (q (q (q (q (q (q (w 0x192c3684ad3810e 0x2407c8a7495ab 0x2b5e0c385da94eb 0x1f623e2c7c70f89) (w 0xa043444ad98c76 0x2b7631c867c95b7 0x1c443f8873302b5 0x1f6c2f04adf805e)) (q (w 0x13843d68ae18fe6 0x1a32572c3e715c7 0x1c3c0174ae7931e 0xb1404982c28e1f) (w 0x1a343ce88048127 0x1e8c4cd829e8f3b 0x1a3450c84ca8f47 0x1af44ba87f89337))) (q (q (w 0xa4c34449758d0a 0x2400583b50527 0x26043ea4a1987ee 0x26064a387ac8fab) (w 0xd22574c3c709a1 0x1de43b34aeb8c16 0x2bb608685ba8ecf 0x14f2577c6390bc1)) (q (w 0x64c4b44af18c16 0x2b86570882a92d3 0x1ebc3e3882d0d79 0x1f3640487cc95e7) (w 0x1e7a57ac2890d11 0x69c2f2479f9012 0x2be636986c895ef 0x132a4a4c9490585)))) (q (q (q (w 0x9c414e46f58dea 0x1c443f8872095f7 0x1fba57ec02f012e 0x2a6c27047ef9022) (w 0x280c2eb4aff8d0a 0xebc2264a038bc2 0x26564ca829c9603 0x1c2a4a0c9410ff5)) (q (w 0x26e42f0470b9022 0x2a2a581c3e70d0a 0x13da54dca591536 0x53427b4a199432) (w 0x64c4ca8aba960b 0x2c1e2d586cc932b 0x2c1a584c037072a 0x12c2583c03712a6))) (q (q (w 0x25044b04b0b88ce 0x216442a8941878e 0x9bc43e4b0d90a6 0x1ad433e4b0f84e2) (w 0xda588c397049e 0x2c2c5888b138726 0x16a42d585970bd6 0x2c4636b86cb0d92)) (q (w 0x2c5614a8b130611 0x19e433f86330961 0xbf41cb824f162f 0x1a742858507162a) (w 0x16a42d58b110d3e 0x1b5c36486cb0b2e 0x64c1e386f49623 0x49414a836c962b))))) (q (q (q (q (w 0x26c44af85609633 0xdc2d586cd029a 0x19443298b190052 0x2c6609286d71622) (w 0x13dc58dc3b30899 0xdc0a4814d0a7a 0x2c642d0854d0d9a 0x194c328864b0dae)) (q (w 0x141c4ee4b119622 0x2a1e25a8a869633 0x22b44548b1d914e 0x17643e787f30f42) (w 0xe4c5878b0d0326 0x16a42d58a35006e 0x196c36486cb0b42 0x29cc30b869d0bda))) (q (q (w 0x2c7e36b8b191622 0x2c862d585a9006d 0x134425a8065107d 0x1f3c3f987a10996) (w 0xf1c45347cf8bae 0x1f3e45487cf1647 0x1f3a592c5a912a1 0x1b5c58c8b1f0a16)) (q (w 0x194c1c786ca8f9f 0x1f3c594cb07164f 0x2c423e7cb250dae 0x1f3c30b8a731652) (w 0x2c7a3e7cb250dae 0x1b5c3e784fd1652 0x53450c47cf964a 0x254c3298037072a)))) (q (q (q (w 0x1f3c2d086cd0d92 0x2c9436b8b19052a 0x13dc2a68b1a8f9f 0xdc0a4814d0a7a) (w 0x1b343648a0d0ca6 0x2c4659286d70b42 0x25260d689490bc1 0x3c2eb89e5080d)) (q (w 0x220c4408833078e 0xb741818b0d1292 0x18e430b865b0d3e 0x1f1c3ee85e093cb) (w 0xf1c00784070f16 0x1e2e41b88a71152 0x21542f089b912c1 0x1a7c2f6878b10b2))) (q (q (w 0x9b44f28a73054e 0xf741fb83b50d12 0x286427884f70a16 0x254c1bb8b111632) (w 0x5344af8395164a 0x1b5c2d586c90c72 0x20943fa8a58854f 0x1f2444a88810b57)) (q (w 0x61c37a85d9078e 0x18cc2b08123056a 0xda3c5c6170d6a 0x22f2153cb25054e) (w 0x1f764b085d7078e 0x13ca200c4010b71 0xad434d83051466 0x10042ee8187056e)))))) (q (q (q (q (q (w 0x48c43688b9119a 0x4941ee8b19146a 0x17943ee861713c2 0x1f243df87f70fb6) (w 0x1d8c41288190fe6 0x1f3c161875d0ebe 0xe4c01883771622 0x2c2c33e86170ad6)) (q (w 0x165c5928b19162e 0x93c32986d70d92 0x20da200c1ad054e 0xb7417286a10a16) (w 0x28d2200c6d70802 0x185c58689e1024a 0x1d763fb86848bbb 0x19f413b84010bb9))) (q (q (w 0x93c36485971616 0x2c9458882a70ca6 0x225a2eec6d71632 0x9b43418a350f16) (w 0x213c4f0840106d6 0x2c2c33e85dd10ce 0x93c1c986c90b2e 0x2c444a982a70ca6)) (q (w 0x1b5c58c8b250f9e 0x2504136878a8803 0xdac51a8883096a 0x2194440888713c2) (w 0x2c2c33e86170802 0x93c1c986c90b2e 0x2c444a982a70ca6 0x1b5c58c8b250f9e)))) (q (q (q (w 0x1b242cb8b170bda 0x2c641538653049e 0x1b5c4d58b250dae 0x17b453f42a7964a) (w 0x177623484b08803 0xacc15781210101 0x1f3e36b869c8f17 0x13c23eec1510739)) (q (w 0xdb23fac161028a 0xaa4a0c0270052 0xaa4b0c5570ab2 0x1ab24d5c55d0ab6) (w 0x26e640d87c315da 0xf9c3468a8f09cd 0xe6c018839893cb 0x5340a8895e8733))) (q (q (w 0x286648a887e8737 0x24c23bec8110ef9 0x29661a48341022e 0xee253fc4bb1195) (w 0x16843684a8f888a 0x2c361f884ee9617 0x13ca588c2830681 0x15c43ec4b1787e2)) (q (w 0x127c48c802e8fb3 0x2c6e31d86bc9233 0x89c1a04b1f8ae2 0x2ca650786aa964b) (w 0x2cae0be817b0681 0x2cb62f8851d0d49 0xd02597c2070681 0xeac1f649fd93fa))))) (q (q (q (q (w 0x1fdc2f086850757 0x1fcc3ed88051032 0x1ba400247db9016 0xb1c55084e68dd3) (w 0x1fde137809105c2 0x11a633c84690cfd 0x2cc60308359053d 0xe14599c57d0d81)) (q (w 0x92412382c2966b 0x2ce61ac86ac966f 0x1b3259dc5970d99 0x8ac1064b3d8b22) (w 0x1c2e385802e967f 0xaa5a0c2030681 0xd0a5a1c62b0c5a 0x187c0114b458296))) (q (q (w 0x204c38186a90c42 0x2ce4320802f0e1a 0x1c3640c87e28e07 0x3723aac8090ea9) (w 0x1fcc3f247e3802a 0x1fce170893c8fcb 0x10aa5a3c447092d 0x12243404b49802a)) (q (w 0x121c33f4b4b8cf2 0xa41ba4b4d892a 0x2d460928569169f 0x2cb2580c45f1601) (w 0x14c55e4b2d860e 0x16376800480a7 0x8a376c7070045 0x1c2401147058e0a)))) (q (q (q (w 0x1c1e388802e8047 0x442017c713005d 0x1cbc09e41118e5a 0x5c639a8170827b) (w 0x1312384c7970989 0x1fec34244c58f32 0x1c4e3fc86848e23 0x1a12396c7fd0d09)) (q (w 0x1f1c3d746858ffe 0x1cd63e387b88e5f 0x1eca0b8c77902e1 0x20643b64779904a) (w 0x1e5e40c87b48edb 0x1c4a3aec8190eb9 0x204438e47139012 0x1c2640887088e3b))) (q (q (w 0x1d1a38bc8130e2d 0x204c3c647479026 0x1e6640987e88f1b 0x1c6237fc8010dfd) (w 0x200438f47199002 0x1ce640087388e3f 0x1bb2002c8010009 0x1fc438346ed8fe2)) (q (w 0x1e3e3dd878e8e0f 0x8a017c7bb005d 0x6442ec40238eee 0x183411586148eef) (w 0x1ece22483b88f5f 0x1ed6145828d0019 0xacc15882330341 0x25aa3ddc0750f73)))))))) (q (q (q (q (q (q (q (w 0x137c16347c78326 0x1c14387ba89bf 0x1fa605682d48f77 0x13623f8c2870d11) (w 0x1fee2b287f98246 0x221a3fec5d30019 0x21923ffc83f0122 0xa140d048018f8e)) (q (w 0x2e2404c2b1056e 0x53c0594811829e 0x20662e886889027 0x2096330866b0c19) (w 0x16b62d880330b59 0x16c62e982850d11 0x224255ec0310b69 0x1b025a9c86314c2))) (q (q (w 0x18642eb4b5586fa 0x2d6630c88f496af 0x2d5443f4b5b8bae 0x2d7e1be887e96bb) (w 0xff25b0cb5d1125 0x53c05b4b638922 0x18543d7820a96cb 0x2da65a1860c96cf)) (q (w 0x2dae1048b430c1d 0x22344508b5511f1 0xbc400781ce96db 0x2dc630c888a96df) (w 0x29625b9c09109cd 0x12442154a598412 0xeb42794b75890e 0x7f43084b7789b2)))) (q (q (q (w 0x2dee13b82c296f3 0x23bc470856d11cd 0x15c42bb88d691df 0x238c2bf88d896fb) (w 0x2132477c8ef16fa 0x21925bec84b05c6 0x2df65be82e705da 0xbb44344b7f8d1e)) (q (w 0x12ec2714b8190a2 0x13343cf87b69707 0x56c082810b0a5e 0x16ec23a87070e66) (w 0x56a5c2c4b50b72 0x1c4c4144b878e62 0x2e2e3ae88049713 0x2e364208b85107d))) (q (q (w 0x2334465856d1191 0x2e461e484ca971f 0x1cca5c9c2710eb9 0x1c3a5cac15b0dda) (w 0xbfc34f4b978e3e 0x10c08280e69733 0x143944b9b8256 0x4c43ae80e704e6)) (q (w 0x7cc2fe4b9d89c6 0x2e220f9c7790fc2 0x2a7c3cd4b9f8966 0xbb413889069743) (w 0x1a825d1c85911ca 0x2e742974ba585ba 0xbac57d4b9d8f2e 0x16ec070831902b6))))) (q (q (q (q (w 0x11fc38387330a5e 0x22dc09b837f0d7a 0x1cbc39a882709c6 0x1d7457f87bf0ea2) (w 0x9c425d8a9f0e5a 0x1b0445b47338326 0x9c425d875d104e 0x24a2399c8510e66)) (q (w 0x1ccc43440e581ca 0x2e9e17f86a08e67 0x2eae41b8ba98a2a 0x20da399c733115d) (w 0x22b25d6c6a105fe 0x2f42dd47338e66 0x23bc39988aa975f 0x2ec6176868e8e67))) (q (q (w 0x24ba5d9c68705a9 0x12c25dac38106fe 0xdf41624bb7890a 0x2eee09285609773) (w 0x130c26080e3121d 0x2efe0d68a62977b 0x63e1a6818f0539 0x16e21a6c0a705a9)) (q (w 0x6a44874bc1893a 0x13043ae4bc38356 0x2f1e05384f0978b 0x2afc1504bc989fe) (w 0x2f2e4f187530bb6 0xa742fb83190a61 0xbb413881930bb2 0x20143a9879713c6)))) (q (q (q (w 0x13122fbc2ed0d1e 0x176c1508041077a 0x22f40c98707153e 0xe041bf86410bee) (w 0x1d4c4c886c10d7a 0x1a3c402880313c6 0xbb413884c709b6 0x17de0c98bca898b)) (q (w 0xbb4138868f100a 0x1c02262c4c509f6 0x18741d3834f0e12 0xa7415080410c36) (w 0x1d4c3ae85d90bb6 0x64c347880513c6 0x136c17684c50ae2 0x22ca020c271098e))) (q (q (w 0x64c1388bcb09fa 0xb744dd88b2898b 0x2c6a262c041098a 0x1a72262c4c5104e) (w 0x1f5c537464189fa 0x1a841ee82dd1796 0x23940c984fd09de 0x104262856b0ae2)) (q (w 0x10645b873304e2 0x2142262c3810d81 0x2e0434740418082 0x26ac10982628e13) (w 0x3c38581cf0e9a 0x2d7c2f58bad114e 0x1b044fb838106fe 0xb745e58741104e)))))) (q (q (q (q (q (w 0x9c427e86410d42 0x2f3645a88b30326 0x2f345e7c5711159 0x1adc2ae862e979b) (w 0xa741a588b117a3 0x2f4e0c982ed0ea6 0x176c486845b0dd5 0x20145e988b497ab)) (q (w 0x2f3417682710d1e 0x22dc399804110a2 0x2f3626180048083 0x106457804110d1) (w 0x20a43e68ac50bb1 0x20a43aa8afb0696 0x2a1c41c4ac58326 0x1a8428585071076))) (q (q (w 0x1e7c56282dd05d6 0x12e43724bd39052 0x2f4c4564bd7896e 0x2f6625a871297a7) (w 0x9c45e988d111ca 0x26745264bd39052 0x2eb45b0499d80ca 0x2f6e35082dd133a)) (q (w 0x20e24cec2eb1339 0x141c4ce8b8d156a 0x2ad60c98bdb0a16 0x1d6c2978319053d) (w 0x29343cd87a50ef2 0x12d413882eb00ca 0x22a425a8ab48633 0xdfc1c082710626)))) (q (q (q (w 0x2f3c45688b30d82 0x2e123d2c8b517a6 0x1b041bf83810632 0x132626485da956b) (w 0x64c5d18b858542 0x1d4c4f1868b04e2 0x2e361768691100a 0x20344c887c5156a)) (q (w 0xbb445486911006 0x9c40c74ab590a2 0x232a5d1c2ed031f 0x1e9455a8571171a) (w 0x22dc020873310a2 0x1ada020c869115e 0x90c4e847338c5e 0x22d42a488a88f4b))) (q (q (w 0x25c457d49d18082 0xbb44594ab58326 0x2aec3238bd4971b 0x2dbc3ed4bd38326) (w 0x1e0c5e48263108e 0x223c38586ef0e9a 0x1d0c35f891506fe 0x237c40189911016)) (q (w 0x64c55a834f17a6 0x1d4c5d189e304e2 0x23dc176868f100a 0x15ec2be856b10c2) (w 0x41c19247838aee 0x1e0c4694107853e 0xd3c033829e8f07 0x24441747db84e2))))) (q (q (q (q (w 0x2dbe25984e2956b 0x2f562e982010c1d 0x10b25edc6171575 0x142c5d64bdd8a0e) (w 0x2b1435e4bdf906e 0x64c4284ac590a2 0x1adc3e68bda97c3 0x20a43aa8afb0696)) (q (w 0x5641e486ea97b7 0x1c8c04d84d10186 0x84c3ac84b91346 0x19449982a1133a) (w 0x1c1c4868bdf0e42 0x24541388a191156 0x2ba204dc6bf06fe 0x2f6c04d40c380ca))) (q (q (w 0x15f42bd857717c2 0x19f204dc851158a 0x8bc3e285b90932 0x153c57d836d0eb2) (w 0x18e418986b70696 0x2b162a789e0933b 0x26764288193133a 0x17ac25884830a79)) (q (w 0xc9406f86790cfa 0xdb43a8822f0ed6 0xd2c4a0854f15f6 0xc4c31c82710d6e) (w 0x26742b586bb158a 0x26e428809b0326 0x229c241c5771531 0x2f7c5d6851d1156)))) (q (q (q (w 0xb7c175887f106e 0x22ca04dc8510136 0x11d42dc499d8d22 0x2ba6398870b158b) (w 0xb1459b8b970131 0x12dc1df84ca97b7 0x12e402f8692877f 0x127428488a697bf)) (q (w 0x56c05385c109e2 0xa840328be1906e 0xefc5ef80050312 0x1c2c38787310e02) (w 0x9c435f8a1906fe 0x1f6c40687c51332 0x1a444028753031e 0x64c5c28b9297c7))) (q (q (w 0x20143a989e304e2 0x26c42888b30d22 0xefc5ef800497cb 0x2664385870f0e02) (w 0x7225f3c691100a 0x71a11fc23f048e 0x12740b6801304c6 0x56c07485c10656)) (q (w 0x1cc43a687010e4e 0x2f9c385890d0dfa 0x1b042be857b047e 0x202c3a1876d0d7e) (w 0x20343e288031322 0x19402f818f0fb6 0x1a4440287530542 0x56c2dd41c784e2))))))) (q (q (q (q (q (q (w 0x167c01b415b95d2 0x2f9404d8b8c95d3 0x2f9c5c0885e97cf 0x2e9a04dc09b17ca) (w 0x12cc4704be58a16 0x10404d88b697cf 0x21c4da404193a2 0x1d7c41382c50d82)) (q (w 0x1d5c49f89648137 0x12dc25c86e88eaf 0x22bc02088b4936b 0x27462bb8b6e8083) (w 0xefe38083bf0dd1 0x1a4a5f4c06300b6 0x1c2c4868be9136a 0x2fae1e3840697d3))) (q (q (w 0xf04380805d0dd1 0x26d434984cb0792 0x21a202ec70b121a 0xefc48640418082) (w 0x15ec56243bf8e16 0x17c1dfc3bf158b 0x1f6c0c7829f0312 0xe04138835115f6)) (q (w 0x206c3aa879f06fe 0x207c3e288151322 0x205a0c7cb8d102e 0x2fbe4028bed9382) (w 0x63c47582ed0d1e 0x217c5108816831f 0x1d543e3418f831e 0x1c4a5f8c8171036)))) (q (q (q (w 0x64c15187cd0992 0x206c3aa827106a2 0x6541df4bf3902e 0xa7c02f8991031a) (w 0xe041388afb0fb6 0x6344da43bf86fe 0xbcc0328a4d0546 0x2b14385890d0ed2)) (q (w 0x2fcc1df868b04e2 0x1e7c3aa89910f8a 0x205c40d8815103e 0xdfc1be838106a2) (w 0x161c50389f685e7 0x1da64a38710877f 0x1040c782f3115d 0x12e402f84cc831f))) (q (q (w 0x13340c489b485e7 0x142c5e34a078546 0x2fce03382a295f7 0xa8c266816b1369) (w 0x243439580e900ce 0x1e7c29482f30e0e 0x90c192881b0eaa 0xd44138876b0646)) (q (w 0x1b042bd857d0d7e 0x2fd640b88151322 0x1c025fbcafb1155 0x1c4c40d4bf98e4a) (w 0x22ba5fec27117f7 0x63e020818f17ea 0x22da5fac12d0b75 0x25c45d1418f831e))))) (q (q (q (q (w 0x2e8e39580e892e3 0x2ffe25f804309c5 0x300627e85151079 0x15ac2bb8bc911b9) (w 0x1045c68bf09807 0x1bac562890c980b 0x2eae5d58b5e980f 0x2fc460288a905d6)) (q (w 0x25a604c18f0082 0x302e27384e1008e 0x1e92604cc0910a1 0xc9419186bf00b2) (w 0x1d543b58991053e 0xd4440b881b102a 0x1e962bd857d04e2 0x20543aa876b020d))) (q (q (w 0x1aa083cb391036 0x3a439487190f4a 0xc94360803d0afa 0x1d543b58991053e) (w 0xd4440b881b102a 0x41a01ec52904e2 0xf601e827106a2 0x1ae4468c031089)) (q (w 0x15dc0358c010d41 0x1b045f6882680d7 0xbb4175806b020f 0x22a401e82dd05be) (w 0x1ae28a86a0807b 0x104604803d10a1 0xf645b88af031e 0x10e098804301d1)))) (q (q (q (w 0x224447c8ba91091 0x63e16f82ed05d6 0x41a38cca0f0d81 0x47c06e47298ae2) (w 0x1c2c0858b868f4b 0x205a085cac50b76 0x102410c75b1042 0x23ba507c85117e2)) (q (w 0x9c45ec4b8797ca 0x206c45688a917b3 0x2eac6024c01902e 0xbac01e80411802) (w 0x2fec40b4bab941e 0x41e5c381069803 0x1ca444388e5107e 0x23ac0838840970f))) (q (q (w 0xbac5d58b871112 0xf402082df05da 0x239a083c851141e 0x239e40b881b17b2) (w 0x23540c78bf110c5 0xf4083886311ce 0x1174258403d8082 0x41e0d689248083)) (q (w 0xd4c0c7c6250d55 0xd4c22c892e88bb 0x1ab435485b9158a 0x239e360837f0702) (w 0x2ee201ec03d10d1 0x18943bb492584ee 0xe041bf890c941f 0x1bac3988be0970f)))))) (q (q (q (q (q (w 0x15f42b58b870e16 0x22ca398c37f0af6 0x15ec2be856b17c6 0x22aa5d5c2dd0d76) (w 0x25c2398c5770e62 0x1cc4459897185da 0xecc00647318f86 0x55408880df0a7a)) (q (w 0xa2c146808301a6 0x29c27b810305aa 0x13c4284801b1756 0xd3c1bb856b014e) (w 0x252c3ed411180ce 0x23724a5c2ed0d22 0x15dc4a588450222 0x276c5d888b28223))) (q (q (w 0x2eac08887309757 0xbb40c981c68223 0x44429488b3038f 0x1f140ad41119152) (w 0xe044a58bb1101a 0x22cc398c6c106fe 0x2144088894b9152 0xa840c48be88223)) (q (w 0x25c440289990ea6 0x19417582711216 0x20143a98a929757 0x19417582711216) (w 0x29425ecc8b31773 0x22a2528c271069e 0x2f864288bd997b2 0x2eac40687c51589)))) (q (q (q (w 0xdfc1c088b31216 0x4425d5c8a90d82 0x2d7c0e3411197c2 0x2a4a0e3c5291166) (w 0x24845ed82c50076 0x1a3c40288030ea6 0x220c176837d122a 0x15f413881c711a2)) (q (w 0x71e5ec85770af6 0x243415081691369 0x2dec59b8065149a 0x26643a9892117b6) (w 0x24545ef88051006 0x21345be869106fa 0x15dc0e3885f10aa 0x71e138857d0af6))) (q (q (w 0x21344418bab0e61 0x4440e38b5516da 0x2ee447241118626 0x252c45486c10632) (w 0x22bc0888bcf10a2 0x1a3c4918b7a8223 0x152445641c7835a 0x1cc6077800c8633)) (q (w 0x1e0c2b883190221 0xa7a088c111098e 0xe04138834f0216 0x1fa1a7c6c106fe) (w 0x1d723c1c115009a 0x32472c2710976 0x27dc5e949238892 0x278c4b883810d7a))))) (q (q (q (q (w 0xbb4402875314a2 0x56a485c6c11216 0x20343a987c5069e 0xdfc1c08bb1100a) (w 0x44448582ed0d82 0x52c02a411190a2 0x44608888b2869f 0x1a22485c0e10a5d)) (q (w 0x25c6145894b8ba6 0x22ca088c111115d 0x1a22088c1111046 0x1a9c3714a51851a) (w 0xf52088c03d0222 0x442549c3ad081e 0xf645a803d0dba 0x2b1a5b6c9b50eb9))) (q (q (w 0x1382563c0a70a16 0x46c0b04bab8966 0x13825d8c0d901b6 0xbac5f84bb9897a) (w 0xf9457089f697a7 0x2afc15143e58c8a 0x206c3e687550bb6 0x20dc28a8193102e)) (q (w 0x4445e9835104e2 0xbac52042a3807a 0x15ac2bb8bf69483 0x2b145c38a070216) (w 0x26443e28a41106e 0x205440f879f0eaa 0x22a45af88171036 0xd44138838106fe)))) (q (q (q (w 0x3a40c48bf28217 0x1cac5fe84b9136a 0x206c3aa8707121a 0x1dac1918243064a) (w 0x1afc09a8271102a 0x264419286c113aa 0x22a440b88150ed6 0x9c4151810b0e52)) (q (w 0x214401e83510222 0xf7c5dc403d915e 0x21a401e88b68217 0xebc22f83d48223) (w 0x90e0d485e28313 0x2f1a151c1ad16f5 0x864131445f8a12 0x1aa2394c1cd0396))) (q (q (w 0x1c02503c5b91592 0x29063e189b91782 0x22ca55fc3550d59 0x14145e34ac98e12) (w 0xf0e1e184ca9773 0x98a5e9c0230f29 0x8f60e781cb047a 0xda5ecc93f0e21)) (q (w 0xf525efc5990b2a 0x2a9c23b4be18aa2 0x162e38a858a97c7 0x22b238ac00f17d5) (w 0x2fae4558be98afe 0x1aaa5f8c4b310a9 0x85c0fc4a6d94da 0x12d429741f982d6))))))))) (q (q (q (q (q (q (q (q (w 0x13cc24889f897e7 0x160e2c189f697ef 0x13925b3c68716cd 0x24321efc4bd07be) (w 0x2c25fec47d0276 0xbe41694c03828e 0x3026139875c980b 0x249a0c7c357031d)) (q (w 0x2f642eb4927831a 0x30361c6834097b3 0x274c1a38255167d 0x9040b681f6981f) (w 0xd0c11483488483 0x304e08c83469823 0x2dca60ac75d0ebd 0xeb41fe4c178aea))) (q (q (w 0x1943d184ce9833 0x12d45264c1b8966 0xda41b5802a983b 0xfa41f5890e86d7) (w 0x30862f5842c983f 0x3c2f287850811 0x26042f2478587ce 0x18da611c4e51303)) (q (w 0xac2612c027004a 0x5140b04c2780f6 0x2a2c49a8a4c9853 0xf0449449358966) (w 0x17c43514c2b8792 0x30be314860c985b 0x37406c814102c1 0x306e1e38c1a9863)))) (q (q (q (w 0x30ce396872f14ad 0x142c61ac3070d41 0x30e60c98964986f 0x1d5e0c987570541) (w 0x2b7261dc0a502c1 0x178c30b82610932 0x251c2eb81cd0816 0x1d8c4f187430f12)) (q (w 0x2b760d68b7b0ebe 0x1cde5eb8737032d 0xd1261ec59b12a1 0x1f2a61fc1510296) (w 0x241a3e5c2ed0326 0x81c30749078976 0xe0c59b86be9883 0x311651086aa9887))) (q (q (w 0x29f2623c50909e1 0xe045994c49821e 0x312e1f38a569667 0xfda626c5a70d99) (w 0xd6a627c4f709f6 0x138a1adc6ed0ee2 0x15e45fa4095812a 0x31463b382c697eb)) (q (w 0xd2c629ca210d59 0x10e61d2843898ab 0x1dc262bc3e715fd 0xd0a1aec35d0dda) (w 0x234162477181be 0x188c3544c59870a 0xb1409c86c098b7 0x26d44864c5d870a))))) (q (q (q (q (w 0x1d5e032875698bf 0x12d4527857f1511 0x1943d18a4e9513 0x31862f683088f47) (w 0x12631c56d1515 0x50405c4c658782 0x161c1f184e098cf 0x31a636d86c887c7)) (q (w 0x31ae103838f0691 0x1852636c25d073d 0x11f42f04c6f840e 0x31ce103834898e3) (w 0x13323fac7f501a9 0x166c3644c75896a 0x31e60488b6e98ef 0x31ee13d84b90eb9))) (q (q (w 0x6f263ec2750eb9 0xe343684c7f84b2 0x29c28289e69903 0x1b4433086cc9907) (w 0x4b409786c08cc3 0x19542d286d0990b 0x322624a860c990f 0x322e053850509e5)) (q (w 0x3236223864d0c19 0x323e25d856d09c5 0x1b02648c6d50d99 0xe343654c938afe) (w 0x325e37e8010992b 0x176a64cc57f09c5 0x18ec35f4c9b877a 0x326625d8c98993b)))) (q (q (q (w 0x27da64fc7ab13a1 0x18415245878b0e 0x1614360406186b2 0x1c561f38714854b) (w 0x1382634c59118d1 0xf9c650c4bb0ada 0xf1c4d08c389947 0x30e60a380b29343)) (q (w 0x25aa652c6d50d95 0x2bc16a48219042 0x32a603289a0994f 0x9cc1504cab8966) (w 0x62c4944cad831a 0x178a658c191195f 0x1baa11fc1ab047e 0x2f0c48681c9043a))) (q (q (w 0x17643bb8cae9967 0x32bc11f8cb2995f 0xf044934cb39962 0x15dc2dc49278792) (w 0xad418181a0996b 0x46407e4cb78562 0x32ee113820a9973 0x1a3265ec51301a9)) (q (w 0x15fc35e4b8b9716 0x330623683d4997f 0x330e09281190689 0x22621e9c41f07a5) (w 0x9bc57f4cc58546 0x126c086892e998f 0x33265e085b90b76 0x176a1e2c6230789)))))) (q (q (q (q (q (w 0xd9435b4ccb8f9a 0x15662ac896113c2 0x16e409982491231 0xf1c5f986c1158a) (w 0x1e5c4c887c50792 0x200c40687d91336 0x33362b8868d100a 0x2f32667c283184d)) (q (w 0x4940154bcd8982 0x1cd44164cd188de 0xc0c182801699a7 0xe3c32b86d099ab) (w 0x3366148800c99af 0xd840154cdb851e 0x824309436186be 0xb5c63f82d499bb))) (q (q (w 0x137e34184de99bf 0x1a7a588c3631621 0x21fa670c5ed05fa 0x1cf40d94ce38502) (w 0x3064216473d805e 0xa0c3444ce58856 0x33a630b867a99cf 0x37406d804b0171)) (q (w 0x146028868899d7 0x2e2625d8b891925 0xf52676c3b11981 0x28145244cef8762) (w 0x33ce1d883d899e3 0x2b9267ac5770de5 0x28ec5ab4ae58966 0x2f4c24f4cf78c32)))) (q (q (q (w 0x33e64e08b3897a7 0x176267dc351053d 0x3e41a34cfd8c32 0x260e4c1868c99ff) (w 0x76616d81d905a9 0x16ea680c3b507ed 0x12c3c54d0382ae 0x16242714d058566)) (q (w 0x5ec1a44d07811e 0x342e259879c9a13 0x138a686c4b31335 0x2dca687c6c1026e) (w 0x2a862bb893d1542 0x692688c3b307ed 0x344e0f781ed02e6 0xd2c68ac187055d))) (q (q (w 0x186452e85d91a2f 0x30161408c0494bb 0x10aa68cc4590b81 0x1afa60ccc211832) (w 0x2403f4d1b959e 0x1fce13787f29a3b 0x69268fc9e30bad 0x178a0bbc2d702ee)) (q (w 0x191c690c6bf048a 0x34963ae87a89a47 0xb1a693c1690bb1 0xfac60b4d2984de) (w 0x34ae0db82d2982f 0x183a696c07b0569 0x15c15b4d2f8412 0x34ce0ba81a09a63))))) (q (q (q (q (w 0x1f7a69ac17d0381 0xc041594c5198a2 0x27da69cc07b1a6f 0x1c66f4d3b8af6) (w 0x34f6140878b1a0a 0xb5a69fc00700fd 0x350614080a705ee 0x350e27389771235)) (q (w 0x3516144838d05a5 0x16e26a3c9991509 0x32146644d498ae2 0x35361be8b7a9a97) (w 0x13826a7c2770eb9 0x1bc02a45758aea 0x30e60278c389aa3 0x354e21484850859))) (q (q (w 0x32ea601c04f1805 0x122c6884cbb82ea 0x30361448c0c9a23 0xf266ec5d319b9) (w 0x12ec5ce403d8d72 0x157c0138562973b 0x158e14687e88abf 0x1d5a01ec2950079)) (q (w 0x2bc278475785d6 0x355612d80368fd3 0x25626abc3951625 0x11941ec4959829a) (w 0x2a126acc4290856 0x195c3654ab39566 0x357632a86c89ab7 0xe4c6ad4d5f8b52)))) (q (q (q (w 0xfa43b380929ab7 0x12cc57f868507d6 0xd240bd81bc8127 0x4841ba4d6185fa) (w 0x46c00a80d89ac7 0xb4a0b1c16102c6 0x11ac2b44d658372 0x359e1b8853d0232)) (q (w 0x24ae25b818d1255 0x256636689590d91 0x15a26b4c04f01f5 0x46407d4d6b804a) (w 0x5341cb4d6d8a7a 0x2006400884c9adf 0x1aa26b8c193109d 0x11325fdc4b317f6))) (q (q (w 0x9dc4324d7388c2 0x12cc51b4d7590ce 0xf1c1f38a029aef 0xf9c31d8a029af3) (w 0x1b0409b84e89af7 0x2b2c52244e98b12 0x35f628184ee9597 0x9aa6bfc3dd14dd)) (q (w 0x360e33c8d81844a 0xb2a6c2c11110cd 0x5a6c3c37d04ee 0x281a0f1cc1903c6) (w 0x19fc33c84990c2e 0xfac3128bd2940f 0x1ab465a83c9021e 0x2a1453e84e10d52))))))) (q (q (q (q (q (q (w 0x1e7c3d589c10f8a 0x12cc4148827105a 0x19da60cc5771532 0x15265ac6170932) (w 0x2ac0064d89829a 0x3636132867c9b17 0x1b226c7c1f10471 0x18ec43a4d918ca2)) (q (w 0x36561f984ee9b27 0x35a26cbc0f1068d 0x12d46664d69828e 0x366600480b2999b) (w 0x112a6cdc28f0019 0xd3a6cec48b0766 0x1cca1a7c687029e 0x15342a78d9f86d6))) (q (q (w 0x368e12a820a9b43 0x18443658da58ba6 0x18426d3c64b16d2 0x82a6d2c60d1b4a) (w 0x36a6309860d04ae 0xaa6d5caa90bc5 0x1dba6d6c5510aaa 0x4dc10d810f0e16)) (q (w 0x72414e82a108fe 0x179416182c7047e 0x248437c875b0bc6 0x176c3e487d312ce) (w 0x86e16f81ad0326 0x2c211fc1511689 0x2d16278876f8096 0x26246d7c1191ad1)))) (q (q (q (w 0x183a6d8c48f0a7a 0x8d415b4db38c5e 0x4941b94db5846e 0xacc6dcc2331b6f) (w 0x1b8458c4dbb984e 0x36fe4b38a609b7b 0x28fa276c4ed16c9 0x169c01b4dc18c32)) (q (w 0x1adc11a82b49b87 0xbec1a64dc586d6 0x372611981a49b8f 0xbdc6e5c07b1b75) (w 0x373e27f84d89b9b 0x37462a585470055 0x2a926e9c6290c21 0x88c14e4aa585f6))) (q (q (w 0xaa6eac1950bb2 0xd041a1820301e2 0x12dc25c89109baf 0xd040a48cb89bb3) (w 0x88c1ad4cb9868e 0x377632680369bb7 0x377e326864f006d 0xda6f0c33d1b45)) (q (w 0x1b7c2ac4de3892a 0xabc56082b48ab3 0xb6c17d88129583 0x37961c68d450da2) (w 0xaa6f3c3651355 0x3f21b3c36706ca 0xda6f4c3470292 0x1bcc5314205840a))))) (q (q (q (q (w 0xd4c49446f38c76 0xc9c13e827f06aa 0x156c1b543278656 0x1f3a6f5c6b71253) (w 0x37aa6f6c5110bd6 0x37ae51a87bd8f7a 0x20dc174c2e910fd 0x144417e86a29bdf)) (q (w 0xd945a04df18be2 0x37ce27e84ee9683 0x37d617f82fd002d 0x8e2349c4b50d25) (w 0x27826fbc6730cd6 0x1de35a82b100ee 0x2c9c3658651006d 0x37e62598afe8d6b))) (q (q (w 0x37ee32782670cf5 0x37f604080250341 0xbd46b24dff8f16 0xd2c15b4e018502) (w 0x38162248da89c07 0x9aa39cc7390e09 0x381e33f86770462 0x19f2704c0ad09ed)) (q (w 0x2f2c4024e0b849e 0x383e1c580369c1b 0x28c16c4e118712 0x2a416d4e13872a) (w 0x6e416c4e15872a 0x13643fc807e9c2f 0x386e1ca80369c33 0x365270ec1b905b5)))) (q (q (q (w 0x194c6524e1f89f6 0x1c9639280e6994b 0x832710c0f7006d 0xa241a4823f0452) (w 0x1b546f54e238296 0x38607080e49c4b 0xada072c07b1b9d 0x26ac1b58dcf833e)) (q (w 0x389e072807b08d6 0x372714c6870565 0x12bc5154e2b80ae 0x132c25a88d69457) (w 0x18d435b4e2d950a 0x24ac2654e2f86d2 0x24ae4b282f309a2 0x38c61bc837b1219))) (q (q (w 0x178a719c2910691 0x25ec39647d58faa 0x10161f384b3080a 0x25ee0a3804f0171) (w 0xd2271ac259073d 0x365a71bc14d028e 0x18ac5a18d9786c2 0x2da271cc2830c1e)) (q (w 0x237271dc02b0882 0x1a3444688450fe6 0x202422c75f100a 0x38f615782b50602) (w 0x38fe46e857711d5 0x23ec46f857711d9 0x86e137821a9c83 0x390e430888f10f2)))))) (q (q (q (q (q (w 0x1bca722c303055d 0x1b8c33e4e47835a 0x218c0c989829c93 0x2352725c87b11f2) (w 0x2112726c8f91336 0x25345ad484592fa 0x253647c88fb0d1a 0x26444becc9d1161)) (q (w 0x32744fa8b569c9f 0x22c24fac8f111ee 0x64c42e4e5196ae 0x394e2ed8b5710ea) (w 0x36fc3e44e558f9a 0x238444883e716ae 0x231c43188f511f6 0x107c20784ee9b7f))) (q (q (w 0x226425988969caf 0x5f60be86889cb3 0x394a500c2711401 0x20145644e5b93c6) (w 0xd41ce4ac99cb6 0x397e13b887e9cbb 0x260c4fac9f511f1 0x9543074e61830e)) (q (w 0x41c4194e6384ba 0x1a344594e65905e 0x39a66f7868e9ccf 0xe4401b4e6b9166) (w 0x93c12e8e489cdb 0x103c1d683d69c93 0x9c014837287af 0x106c23283da881f)))) (q (q (q (w 0x278c72988b49cdf 0x39c65c0868f100a 0x2d6c47d49f593ea 0x23ec5ac8a3e96b7) (w 0x23da5acc8d5118e 0x270434688f1148a 0x1b04414882713b6 0x39ce2b5894d929a)) (q (w 0x22ca6fcc3e71bf1 0x9ac33e4e7591fe 0x39e619d86889cef 0x8e273dc0f90019) (w 0x19cc2f781a306de 0x106c23284b09cfb 0x3a0618082b09cff 0x399a741c63b11e5))) (q (q (w 0x2b40064e679016 0x3a1e03a800c9d0b 0xdc05683f50019 0x35ea744c4f109de) (w 0x23dc46188dd0c32 0x13e47444d7b91e2 0x35c66b888669d13 0x32745c2810565)) (q (w 0xeec4a64e8d875e 0x2532747c377129b 0xd41cb494d8ad6 0x221466288569d23) (w 0x13bc2858c02998b 0x2efc4304e9389ee 0x2b0a74ac8f3111e 0x2de46d24ac3850e))))) (q (q (q (q (w 0x211443b4e9784ba 0xd8415a48459306 0x4640a480fa9d33 0x3a7670580369d37) (w 0x54436286c70b4a 0x3a7e0048e9b0a7a 0x234c46f8d0d11ed 0x3a8e74d853c9d43)) (q (w 0xdc45168ea58012 0x3a9c2f58e729d4f 0xdc41bb83bb1d3e 0x11ac1ed8a2d1cde) (w 0x234454288dc9d3f 0xdac1494ea98d1a 0x16946ab86b71d57 0x3ab600580090d8a))) (q (q (w 0xe6434482d109e5 0x5442a180350b6a 0x3ab67568151073a 0x16d2168c2d10731) (w 0x3ab429e4e5d9cba 0x2420f8e9b1d3e 0xf5c5168cf307b6 0x3ea1b8c46b06e2)) (q (w 0xc4580853d00a6 0xf5e1b8854b006a 0x14f274dc7b50d11 0x2c0601981491602) (w 0x1ab445a4e9f806e 0x2014757c9c11d5b 0x24fc5ab4eb18d1a 0x23c447b8e679cce)))) (q (q (q (w 0x8e41a58eb11d67 0x1b240c181790ce6 0xe5c74d86510baa 0xf541eb8e9f0bd6) (w 0x37442a4846b0776 0x3a8a74dc3711602 0x3a6e74d8009075e 0x3a7274fc0d50611)) (q (w 0x1b1436385a51cfe 0xdc429f8e9b02a2 0x13d46b4853c9d37 0x62475283d49d3b) (w 0x3a6c580839c9d4b 0x33dc45143d787ae 0x382a67bc111113e 0x39241ce4e0b84ba))) (q (q (w 0xdc42a48e8e9c93 0x3a3e1eb856b1d36 0x17ac67782d10d11 0x134c74784f31d36) (w 0x39742358a9306e2 0x14fc74d83d702a2 0x134c74e42d186e2 0x11ac1ed81890a96)) (q (w 0xdc420f84ee86e3 0xda1b8c46b1526 0x14d42cf83d79d2e 0xdc6168837102a2) (w 0x223272ec46b1d49 0x1a3c450885f0546 0x2672151c76113b6 0x61c2ed893f1016)))))))) (q (q (q (q (q (q (q (w 0x2676356834b056a 0x223c47b81c710c1 0x206c4ce81c79146 0x39f43dd82dd0546) (w 0x19f434385d3001a 0xddc12a824f1cc6 0x3312151c5ef0c96 0x1d4c4908801127a)) (q (w 0x399440288031ae2 0x2006459868f1306 0x71a4cecb811165 0x1eec136899d1002) (w 0x354187800d00aa 0xe5c6b781430292 0x17bc1bb8d570546 0x2d1c5ea864b12ae))) (q (q (w 0xf6426b85491ba2 0x2a4c1dd864b120a 0x108420f837108d6 0x71e1688e5d0836) (w 0x21a2151c0550019 0x16c4006437186a2 0x1fc4006441f8fe2 0x3414680548fe3)) (q (w 0x39244b8814d0292 0x152429f85eb0732 0x3a9c26b83cd038e 0x71e1688e5d0836) (w 0x5442d28d57072d 0x14d474b8151073a 0x3a2a0e3c2d1038e 0xa0415a42d185ee)))) (q (q (q (w 0x267612e86c89003 0x3a2a662c2850019 0x49415a4e4985ea 0x9c45d04e5d8246) (w 0x237443b84b3150a 0x202732c8d11142 0x39f615a82af05ee 0x3a3e14282870019)) (q (w 0x3a8a74dc5450055 0xf4a74ec0090892 0xcb411c43d389a6 0xa0c74c432d8672) (w 0x3a8e2d084ee9d33 0xda72dce5b1009 0x3a9e3088ea5888e 0x390c56482030c96))) (q (q (w 0x2d1a564c3130bde 0xdc5a3c5a50caa 0xe3c74c8ac89d63 0x32f275ac38d0722) (w 0xac41a3830f12f6 0x89c2f78ac90506 0x10847518eb50466 0x11ac1dd8a9307aa)) (q (w 0x37442a484d707a6 0xe440b0838d071e 0x28b429f81c70a96 0x108673d834687a7) (w 0xd8474c8227033a 0x18424bdcdd10506 0x2b2601b8ddf088e 0xddc1c589f50406))))) (q (q (q (q (w 0x183c332832c93eb 0xa8a75ac2030d12 0x68a75bc6870ba6 0x1a2475a8eb9851e) (w 0x3dc0a88b011d6e 0x25ec4fa839f029a 0x71c1dd86e31c16 0x37442a484d70a7e)) (q (w 0xf5420d83d3145a 0x396c5bf43d388d6 0x27d666d868892f7 0xf52580c1511601) (w 0x28f445a4e5b8bde 0x11ac72d83d2947b 0x1694328849687a7 0x3ad61c78391006e))) (q (q (w 0x2412739c3771ce5 0x5447398e631bba 0x39bc75a83b10776 0x71c1e983af075a) (w 0x39ce24b80369bbb 0x37dc11c8e0b0cca 0xcc4015892d1cc2 0x14f42a280f7067a)) (q (w 0xddc1dd8ddd1ace 0xebc1d68e6f1d6a 0x377623581c707a6 0x8e40c389831165) (w 0xe7a730c255049e 0xd9475a8e6115ea 0xeb41d783bb1602 0x24cc73783d30762)))) (q (q (q (w 0x184a730cddd038e 0x24cc7308ebb8406 0xec41d781c71bba 0x3544224ddd87a6) (w 0x8e40c381e1033e 0x14f42f9833d0662 0x58405c8675090e 0xe347518eb5006e)) (q (w 0x21160048377071e 0x21144a68e790a79 0x71c1bb83bb1602 0x14fc1d883ad075e) (w 0x152426984d70a96 0xf4c6ee83cd1ba2 0x71c6ee8dd11d76 0xf4e1e983b1075e))) (q (q (w 0x378a422c38f126d 0x241419e853d02a2 0xec41d786131cc6 0x9541278238926f) (w 0x37762f583d4929b 0xf4a6f1c2831d71 0x37ca730c46b1bba 0x27ec0064ae995d2)) (q (w 0x39e62c7849693f7 0x11ac75cc5eb07b5 0x122401b4ebd87a6 0xe3c75a884512ae) (w 0x1a246f1832c8913 0x12241cf85ed049e 0x24dc58083ad075e 0xec475e8af51ba2)))))) (q (q (q (q (q (w 0x71e0e383d31cc2 0x22c2196ca451161 0x14fc51643d39cce 0x21162a48a2c8913) (w 0x24de4e0832d1169 0x39863468b01900a 0x22ca733c46b07a9 0x35c42ed4eb59cc2)) (q (w 0x223c31d89149d7b 0x291275fc8a311e6 0x23d447d8b5b1212 0x1eec63380d89213) (w 0xdf44474b5b81ba 0x18ec4584c679146 0x2644761c6bd1d83 0x1a3c763c8031d8b))) (q (q (w 0x3b2e4228eb49d93 0x35d2766c37d1105 0x29244624b0f961e 0x7f401b4d7591be) (w 0x1ce039800c9d9f 0x21a2768cbd50019 0x1d4c75e88510f8e 0x2df45bf880513c6)) (q (w 0x2dfe0e3866096fb 0x169c29a8b79006d 0x192c5168dd116fe 0x2a4c1ea841b168e) (w 0x1ff25a3cecb08d6 0x1ff62798689015a 0x2612768ced10055 0x4444508d711702)))) (q (q (q (w 0x22ac53588ae930b 0x264476ac8b71da7 0x3b663468ed79006 0x229476dcb8113d1) (w 0x3b4276ec1111142 0x3a9a075c0eb01ea 0x377c33e822504ca 0x2df44504ea78dc6)) (q (w 0xad40548111116a 0x8bc30786871d6e 0x19f40068225045a 0x3a9c37180eb17aa) (w 0x174c100861296fb 0x3b7414380549da3 0x3d429e856b029e 0x261207aced1001a))) (q (q (w 0x18e407a8607083e 0x396c20d8ea716fa 0x135c6e8848907aa 0x3b2c1dd846b145a) (w 0x81430740f5968e 0x12c006441b8ba6 0x224a5bec4f3168f 0x211407a4ea78222)) (q (w 0x211611482b481eb 0x3b2e15881df0569 0x13ba764cec91165 0x67c1574edd8b1a) (w 0x195c0fe860e9dbf 0x3b8e20d800c9dc3 0xdc772c65716f1 0x3ba66e88ee78a6a))))) (q (q (q (q (w 0x82a775c657006d 0x184a105c611006a 0x1ee2776c60d04ae 0x200c7344eef861e) (w 0x65e39c81969de3 0x1ce64648a491171 0x243a779ca491101 0xca41bc837b03ea)) (q (w 0x3314185490f864a 0x3b86770802a998b 0xc3600c830d03c9 0x3bd614082f5055d) (w 0x2352644c4471911 0x38fc47c4be797ce 0x39365f38e4c9c7f 0x2d8277bc04f0019))) (q (q (w 0x3be62b5868d1326 0xfda77dc2dd056d 0x263423b4efd8922 0x31c16d498d8c76) (w 0xd3469e4eff85a6 0x12cc3b44f018502 0x223446e8277177e 0x2284478885f11a2)) (q (w 0x3a545548ebe9e07 0x3a5625988a89553 0x331275fc3711125 0x3afc3564cc5850e) (w 0x22a468688aa9e0b 0x2cf636c8b3c9e0f 0xad415783050101 0x3c2e25986f49e13)))) (q (q (q (w 0x1ee2786c5b11d0d 0xbe4745868902f2 0x16944d44f0f8502 0x23ea788c6cb0b4e) (w 0x2d1c66f4f139552 0x20a43e68e509e2b 0x3b0476a4aa99552 0xd455e4aa99552)) (q (w 0x3d42358ddc957b 0x38ee3258e3a81eb 0x2d5a760cd23125d 0x26343464a6994d2) (w 0x23ec46f88f3118a 0x1864458498d91ee 0xd845928e989e2f 0x28b423584d71ba2))) (q (q (w 0x2c9607a81c70506 0x221278cc2090691 0xa443444f1b9de6 0x23c453488f69e3b) (w 0x2172738c34b1ce2 0x364c2ed81930c76 0x1c2440289e31db6 0x3c86763868c9e3f)) (q (w 0x2baa78cc28f1e31 0x184a29dc6870a76 0x60c3444aeb867e 0x3c9636b8b269e47) (w 0x3c9e24384950cf9 0x21fc794c2e710a1 0x21e453488749e57 0x3cbe2598a489e5b))))))) (q (q (q (q (q (q (w 0x97a798c8cf11b6 0x31e441b4f338372 0x3cd61b0834098f3 0x2152798cf311181) (w 0x22d279bc86d0326 0x1a3440289e31ca2 0x39461dd8eb30776 0x29564418a551075)) (q (w 0x231c4708be71491 0x3ace4c88a051d86 0x3ce672a88291d85 0x378c11c4f3b9c86) (w 0x3ce445a4de3866a 0x2aa44e68f39916e 0x1f3475e4f3d916e 0x3af676181111052))) (q (q (w 0x21d44678cab1085 0x3cfe460885d11b6 0x3d062c78593006d 0x3d0e2cf85a3006d) (w 0xd227a2c0810f71 0x30427a3c28f03fe 0x37447a4cf4719b2 0x3d423583d90a6e)) (q (w 0x1af447c43d9838e 0x20544ed89910d1a 0x3d2e45a8f051036 0x20a44618be311b9) (w 0x230e45b8b6113d2 0x3d2c15b82dd1c92 0x241431c856b0be6 0x80c7a183cd09ae)))) (q (q (q (w 0x24b46e882270452 0x322401b85a70a92 0xf6429a83b11dda 0x1e7c4ed8ea89e9b) (w 0x15ac72686bd1052 0x3d0c01b8f4d0b4e 0x24146448eed0c72 0xf641d885350776)) (q (w 0x32242a48e509913 0x39464e0832c9c9b 0x3a8448486bd104e 0x18e42c8858d0ad6) (w 0x32241dd82650cfa 0x17142e38f411c9a 0x3aa623585450056 0x32241dd83d31d41))) (q (q (w 0x18ec56543d39c9a 0x25ec750c8f11597 0x274c1a182891c86 0x3bec764497b8626) (w 0x17bc0d0897b130a 0xf4c2d083db1212 0x14dc2b581c70776 0x9464483d90016)) (q (w 0x3aa42b481250246 0x22321e9c46b1c9a 0x3c7c42f88770436 0x30444e982891c96) (w 0x217e353831306ca 0x3b0c4708d0d11a9 0x25ee34688031322 0xdac0c382811cf9))))) (q (q (q (q (w 0x23e47328f0b1e06 0x217c4bd88d111ba 0x15ac1dd83db0bde 0x194c6c6485f8012) (w 0x169c36a8e7f006e 0xf4c2a189330b4a 0x11ac0e3885e91bb 0x393464483d90a6e)) (q (w 0x23741e9854f1266 0x3ca4780887e87a7 0x176c347818705ba 0x3b0c41487cd13b6) (w 0x15ac45b83bb1e3e 0x11ac1ed85ef1166 0x23740e383d31c9a 0x11dc45343d39912))) (q (q (w 0x20a455388ab07b3 0x377448286391daa 0x17ac1ed885f8a7e 0x242246ec3d308d6) (w 0x2bd460882831e76 0x3cf247cc56b0626 0x23e479c8f0f1022 0x15ac0e383bb11ba)) (q (w 0x242f68cef0a6e 0x15246e884d71bba 0x11ac2f583db0a7e 0x1b5c788481187a6) (w 0x21740c98cca91bb 0x1ab45348f2d1036 0xa0c72183450696 0x23e61898af503f6)))) (q (q (q (w 0x2a424bdcebd1211 0x25ec78780b11852 0x2ddc3448eed11f2 0x237440885a315d2) (w 0x135c6e885490a7e 0x6c00484d30a96 0x37745498cef07b6 0x71c1dd85eb0bda)) (q (w 0x14dc29a856b08d6 0x12cc5d043d387a6 0x8a43094811950a 0x184c29c8f4891bb) (w 0x39ec60848f99ba2 0x80c47c86870ba6 0xa4474648f99ba2 0x25ee29e8f471822))) (q (q (w 0xa3c0ff8e710681 0x23e44bd80f9001a 0xeec07a8b251cb6 0x37441e9846b038e) (w 0x3b6471f40f58a92 0x3b5c73448f99e96 0xb7418088c31c7e 0x89c47c8e49056e)) (q (w 0x24b475d86390452 0x230e1d883af120a 0x23e63468e511009 0x230c484898d1af6) (w 0xeec07a83cd0be6 0x152429f8dd109ae 0x3d454984ee81eb 0x3d626983d308d6)))))) (q (q (q (q (q (w 0x3d607a83d316fd 0x11ac5498df310bd 0x217e07a85eb07a6 0x206c2bb8a4511d1) (w 0x22ac7218e551e76 0xa0c1138f349187 0x230c6df49099d32 0x230e1898af51212)) (q (w 0x22dc55489cd19ed 0x14f442f88c31ad2 0x135c2a581c70776 0x62429f85491ba2) (w 0x37cc2f585ed19de 0x3d41e9846b1526 0x217e4e08f0481eb 0xf4c0e3866101e9))) (q (q (w 0x71e2548e7881eb 0x230e42a81ad1105 0x25ee1b082831e11 0x261642b8aaf1109) (w 0x22aa4c6cb5f116d 0x1a2413688a91022 0xf6c72b8cf30776 0x3d61e980f508d6)) (q (w 0xf4e01b80f70a79 0x7fc0fd800d07ea 0xdd2408c53d01f2 0x9541064a918466) (w 0x35aa554c9d3068e 0x1d341314b258052 0x30446e84b7f8e16 0x332e323870a9913)))) (q (q (q (w 0x1ab42dd82131a95 0x1b0435e82491ba2 0x33de68884f699e7 0x1c2a6a5c5411d35) (w 0x398c5974d698706 0x31063278c40965f 0x352c09284610ad1 0x30441a1853d1ba2)) (q (w 0x320c41b4d6b81f2 0x36365a384d89af7 0x1afa6dfc3f10771 0xa4467f4a119422) (w 0xd2412f8e2099ff 0x14dc3304e21851e 0x16946c84e3f8686 0x39361dc800c9c97))) (q (q (w 0x101c20484570941 0x4e409780c48813 0x1bbc3ca8408818b 0x102608c853c825f) (w 0x128627b841709e1 0x240204fc09f0019 0x1f944154e578a26 0x396e50c88929057)) (q (w 0x398e05683f10019 0x57a732c19319f9 0x17fa089c13f0226 0x9fc18f8bc30752) (w 0x11f426e83aa9ce3 0xeac738875c8757 0x1c3c3ba8781070e 0x1c340d681ab005e))))) (q (q (q (q (w 0x327431d813b08fa 0x270452e43ab94de 0xeac5314a5d93c6 0x202c40189471322) (w 0x2b6450f83ff0d1a 0x287e52388048757 0xeae2f983ab10a1 0x17221cc4790871)) (q (w 0x175a56cc2c90272 0x1792738c3c90c46 0x39e600181a907da 0x2b62624cc490d59) (w 0x41e08381ad04f2 0x1baa02ec57d00b9 0x162456cc90d1892 0xeae1d588b09cfb))) (q (q (w 0x239c73fcddb0d59 0xe1a746c6a91372 0xbc60f877504fa 0x4dc02284e10582) (w 0xb065b78a770966 0x16fa1c3c2271a65 0x1e54486849f190a 0x39e23bac0230dd6)) (q (w 0x39f42c54e9b8f02 0x4ec2f0847d1d53 0x348c4e089990d76 0x200c4c8880b128e) (w 0x3af640289e31ce2 0x39e45eb8c7d0009 0x1c0438283c10efe 0x64c59c85db0dd6)))) (q (q (q (w 0x283c40589471382 0x1dfe40289e31ce2 0x3263ec9c118b5 0x39e61018bd5125a) (w 0x31420d81c51519 0xfc405685e5001a 0x279c41b83dd07e6 0x140443f8c8309de)) (q (w 0x251c40289e30ad6 0x49c40687231016 0x320e101802a818b 0x266408380c51155) (w 0x278c50788031242 0x35ec43f40c5900a 0xb9c17888ab020f 0x18e473e8ea9018a))) (q (q (w 0x14a475e86bf13aa 0x283c4e089990b6e 0x202c4a38d2313c6 0x201463e88031322) (w 0x191c2f140c59152 0x31445a4d7b8356 0x31634685f30756 0x15f402e8e9b0e1d)) (q (w 0x20144cc85770af6 0x17640589471af6 0xfcc1f880ad1dc5 0x3b2627784f11d37) (w 0x22ba3d9c5d10f65 0x283c02ec3ff00ba 0x170276bc80513c6 0x1e4c24f86ad021a)))))))))) (q (q (q (q (q (w 0x243438586eb1db3 0x2334771c57b0afa 0x1f144e083ff1dae 0x202c4a38d7b101a) (w 0x20144f18a0f18fa 0x117c4554ed7916a 0x22bc43f88370aee 0x117c4204efb8ad6)) (q (w 0x3b646034f019112 0x301e2bd857d0e16 0x3c044ea8e7d11b1 0xffc2948c071d7a) (w 0x26444e089990ad6 0x31f440687c51006 0x117c4644c07900a 0x2334441883b0aee))) (q (q (w 0x283c6034e7d8ad6 0x251c6bd880513c6 0x117c4234c079016 0x39f46038e41111e) (w 0x17cc76b82e705e2 0x31634680c50ad6 0x3b24603c62d1a95 0x14044f380af1bbe)) (q (w 0x3160628850815f 0x133202ec54300b9 0x12e437e801300b6 0x15ec2be8cb30e16) (w 0x176c0e783c1115e 0x843bb8191043a 0x150c1ff805d003a 0x20144f187431332)))) (q (q (q (w 0x22a440589471af6 0xb9c1788efa8027 0x74009868e803b 0x17cc06288510a86) (w 0xd841418dd68027 0x1dfc5b08869003b 0x15041ff84db015e 0x2644360837713ee)) (q (w 0xb0445540219006 0x1b0445a802100bb 0x200c502899113ee 0x1a3c40589471af6) (w 0xeac2f980131152 0x27dc02e86c08043 0x35ec4018a051322 0x22a4347880b128e))) (q (q (w 0x8600980210b1a 0x1c3c022871f012d 0x2dbc25981370eba 0x27dc36081071156) (w 0x26445028d7b1152 0x20144058803128e 0x8417382f10d1a 0x1dfc74640218026)) (q (w 0x276c45a88af18fa 0xb0440687c51382 0x191c32289910d82 0x200c502880513d2) (w 0x2afc5da405d8d1e 0x172057c89d012f 0x8400985f307fe 0x31f474688ae80bb))))) (q (q (q (w 0x20343e289c113b6 0x22d44018991100a 0x4c02e82ed0042 0x27dc3ba405d8d1a) (w 0x1f144dc8a0f1af6 0x278c63e89471322 0x202c401880d13b6 0x234c466868d100a)) (q (w 0x4c2f983ff00ba 0x175a010c8510042 0x1e4c24f83c908b2 0x16ec2dc8c850e16) (w 0x1f144fb88af00bb 0x1a34402880d13c6 0x200c4c886bd0c8e 0x150c45483ff0d1a))) (w 0x4e00985f30042 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,218257487577106),(9,628948501954958429884139954297),(14,8670956115124821647541),(17,224855228514332),(23,222656339492894),(30,1008898684031033397),(32,1008921229322182856),(33,1270064574820999191),(40,15167840403),(41,15704744083),(46,63477858208096807556599925754229751854),(48,93091900048575592447320089),(53,1153058408100200601),(57,959373384130732181),(59,9335119955575937843353),(73,28412966877252668013076530),(74,12617996332616565317663),(75,940872817863699114383624331308),(77,1030031402612367521627907743794),(79,873798943896707223),(87,63142873520086804558158433164045312044),(97,1531270607449530393),(112,27505866598602031528951835),(114,968391031027835033),(117,589330793994154389098380648603),(122,129758010237125),(133,1540282755446284355),(136,1144037462735388731),(137,10805797016),(151,812117682868901088191500763144),(158,126940679326662691903455254),(173,7748752016769568874139810678407192),(177,554662427010529426012456075414),(184,15975105570906134839331),(187,55617340021346421800476822),(190,15167971491),(196,13624737989),(199,208915598319661),(203,22971509232241996432949276),(218,70124486727690471777525896),(227,8781663609412321362118),(236,8597038522895112151190),(241,41376927422688335909076398630539501720),(249,1022571721894742166133526904891),(252,1342130966160039973),(258,1058459173606678686),(261,589330793994100344802803810466),(269,4575098806944158621737),(286,91889283015429224472543240),(287,1004406083547447455),(288,1342104577746755623),(289,196819963682851),(329,8338766090915047293074),(337,7158138430403755819156),(338,1720444882751307807),(339,140204713124055),(360,824258248618221716),(372,100063678767129),(377,186922681409555),(390,5030532812734094830307495147503768),(396,16980287578),(403,777464126407284140666438107162),(406,25503285373),(422,7932955736791659724953),(423,1022439721631121555),(429,2804179850670448672796),(430,4575134837390646280220),(432,112162871140533),(435,139101912670395),(437,139101912670389),(439,138551150198964),(440,98964435607611),(451,11476992165),(460,139650796044470),(461,1121514519010992287),(469,9150639030977122263161),(479,572004986935435334),(481,1531270608053706825),(482,195721458982985),(489,8191340770308690239662),(491,71335294254830351528968350),(492,196826004045911),(495,1540278906216013846),(497,12618144951404268740681),(498,69825297244233),(512,140754199945385),(514,3210116318779153088562),(516,122060489179293),(519,138552223965370),(521,999917328803635350),(525,8781713157804248031390),(527,129207784456373),(528,66195846807381092850811042),(539,32342123319906909152313362),(540,12175278980096028401733),(558,208915598368813),(559,999917328266616985),(564,1153052362061488304),(570,210015244394575),(571,196819964059721),(577,572010484829167689),(580,123709756580034),(592,1049460773398061206),(610,1720444882952609823),(612,1603328202158407701),(623,93694961127440391994794022),(628,115465033918148490453106719),(630,1004412130525642903),(669,71032767728592055201939643),(684,16980385979),(687,138553499271380),(689,968378385838825619),(698,12618009843415447625798),(705,210015244476495),(707,210015244443727),(709,29017724957496355705962526),(725,227054654545975),(726,1144037465621479638),(728,15772065955),(750,1067476271016558792),(756,1612358492768223270),(763,126038486647562444502089769),(791,139104127639708),(800,1153058409375523029),(816,140203370725566),(834,28991701042),(841,544985588395606036),(858,1153061705091604638),(882,213859441066002),(883,8560226109437932273733),(884,216058464321554),(885,216059135492124),(886,220457182003228),(887,224855362748446),(888,27985420396),(889,69826169782310),(890,46734747664420),(891,22885146684),(892,3547433),(893,24093106284),(895,3252489),(896,213310356422684),(897,940872817863847750213086593054),(898,217708402933788),(899,220457316237342),(900,206720266993785),(901,213860246470686),(902,3416427),(903,217708537167902),(904,28454830130),(905,28253503538),(906,12101455972255190556697),(907,3219733),(908,209465488687166),(910,3186967),(911,3252503),(913,3514649),(914,14351828114618972332050),(915,3219739),(916,91889283015430323984187400),(918,28723265586),(919,3514711),(920,986394981894955163),(921,1153060608599883932),(922,3514715),(923,25692736060538478311809058),(924,103371053738387420599713874),(925,3252519),(926,23576045938032805247467550),(927,24785045562638677458583560),(929,3481897),(930,66525151559718),(931,3219755),(932,2449691),(937,3416373),(938,3449141),(939,3136275284443835736089),(941,3547445),(942,27985068082),(944,3449143),(947,3547447),(948,24092753970),(949,3383611),(950,3416379),(951,819742003801809045),(952,855787295844220955),(953,2877975834164675854366),(954,520009945263114716914462470613466987462684),(955,195720317870121),(956,3383643),(958,3187015),(960,3252551),(961,98966449619093),(962,3210093796930577809433),(964,3481929),(965,64079857656643871470452882),(966,3219787),(967,3318091),(971,3416411),(972,3219821),(974,66526158405705),(975,3449173),(977,26297272793357482698620953),(978,7969822188495894118536),(979,188572754493472),(981,3449175),(983,1071985919098699949),(985,1058466322244468931),(986,13020618931),(988,6789217068525479542932),(989,959367887847751827),(990,1153060607123497141),(994,3514721),(995,11363757331797856657449),(997,66527701671977),(998,3449189),(999,140204444549336),(1002,66527835914278),(1004,572023680512303195),(1005,11363577187812761837597),(1006,1144036913717919918),(1008,3383659),(1009,65289410679062857581273236),(1010,3481963),(1012,999917878961954975),(1015,3187055),(1016,124257834541218),(1017,11437373172956055117849),(1018,554662427526912150489925845128),(1019,28412966809694825110355993),(1020,118761551593629),(1021,76170591758970140204040388),(1022,71032361864182091096711346),(1023,8043600154838470156311),(1024,846777347407642772),(1027,68727597793336),(1028,6936804533563573993620),(1032,549711574064342531236320092331),(1033,1004420374849577106),(1035,208915598368821),(1036,15772180658),(1040,562982392772861988),(1041,3137657),(1042,1157554312488698058),(1045,3137899),(1058,6678523090535762395284),(1071,229260658114685),(1121,954863187835650087),(1134,8707921672961711906989),(1138,1878051078231515189),(1139,7748821409414953153042148969898012),(1143,1144037465285902431),(1148,15704498297),(1150,98964167139383),(1151,100067638714425),(1152,972894630655205529),(1153,972895730301067417),(1154,1071986469458452675),(1155,544985588529823794),(1156,7527127368819182772372),(1157,12765570287405265018909),(1158,215509513912350),(1159,52174369245524134358627785200623632402),(1160,2877989343313283760146),(1161,1008922878186094661),(1162,1720444884026351671),(1163,27716862022),(1164,2988723862498156331038),(1165,1720444883154165822),(1166,2809977),(1167,23892107372),(1168,3383607),(1169,1058466322579734674),(1170,11437553315291949621270),(1171,3136257270044453732370),(1172,139102516650165),(1173,881516069802146805447068655660),(1174,1062978719374139562),(1175,2878034374362090684444),(1176,8781708649255677542556),(1177,16980336812),(1178,3468379745757912539161),(1179,27986460906),(1180,140202699612334),(1181,11437260579666835947561),(1182,93694961032856553415655449),(1183,3481957),(1184,112712626946228),(1185,855786745484255386),(1186,186926976639058),(1187,3481959),(1188,33248042862826588555591721),(1189,15772041379),(1190,8707723493685574607012),(1191,140204713033950),(1192,140204712902863),(1193,140201558532283),(1194,130305752391836),(1195,140204444598494),(1196,1153061707239186583),(1197,1630371791967707210),(1198,1071985917487964323),(1199,1121518367436087446),(1200,16980385964),(1201,1148554809278136473),(1202,195718774595620),(1203,3383655),(1204,315282214042804244),(1205,11363757331797856657444),(1206,136904768757976),(1207,1121496924677259414),(1208,15772082339),(1209,968391031363518614),(1210,572017632124485682),(1211,3137879),(1212,1612476688926130255),(1213,616558220159672806966648078482),(1214,210022425419838),(1215,1121523865061089461),(1216,23018913830),(1217,8120729636),(1218,13208832627163129561174),(1219,196819963994185),(1220,1148538315932745878),(1221,1022420481855627428),(1222,139650191056955),(1223,25300942918),(1224,3383679),(1225,3137913),(1226,3984766966688788135977),(1227,1121523865061073065),(1228,3416405),(1229,66526158405700),(1230,1153061707239121071),(1231,2924885),(1232,3136315827835799674900),(1233,3514709),(1234,824258248953872534),(1235,25703686200),(1236,140203773247646),(1237,16980287660),(1238,27918278712),(1239,986406529182982294),(1240,1148554809278390422),(1241,1148541614467752086),(1242,216059739791394),(1243,1720444883154198590),(1244,1891580569482674205),(1245,1153058408234655928),(1246,1121523864994226360),(1247,27985420348),(1248,3416445),(1249,3121529),(1250,25301065788),(1251,68727597400120),(1252,1058467972921286810),(1253,1058466323385409690),(1254,1121500773102297238),(1255,28521840678),(1256,12618144956902162472982),(1257,855787295844245658),(1258,210015244378174),(1259,1144036913717887150),(1260,1121515067961417897),(1261,3449209),(1262,140754200232137),(1263,38387453335714659312222246),(1264,16980484252),(1265,3416421),(1266,544987237797404694),(1267,1013430327178879126),(1268,572023680512278584),(1269,1153058408301519029),(1270,113262516822174),(1271,1148521271623344282),(1272,3121493),(1273,3136315827836806266900),(1274,15168192699),(1275,210015244501071),(1276,113263121064133),(1277,8191340768109130113186),(1278,71939794188723605458084010),(1279,1558298803491758106),(1280,11585118262331840045082),(1281,60480387858500),(1282,3383639),(1283,77380034150447231890366558),(1284,4685909891720340381758),(1285,2924855),(1286,140204444573918),(1287,195721458720809),(1288,572025879535648830),(1289,229253879201812),(1290,1153058409375244441),(1291,1153058408301502617),(1292,1720475121737383995),(1293,3448953),(1294,69827109306430),(1295,25301065835),(1296,3121273),(1297,544982289659494420),(1298,1153051262549885103),(1299,2924665),(1300,968391031162069145),(1301,9445746397714729664665),(1302,14228693186),(1303,130307833209004),(1304,119860593516738),(1305,819753549076562071),(1306,140754468643004),(1307,59379332825161),(1308,8389599340),(1309,23958888556),(1310,16912318532),(1311,68726725189705),(1312,126951526295940548000292908),(1313,207263646760980),(1314,25502392427),(1315,27985420395),(1316,1540282755446358089),(1317,195720318197833),(1318,1531270608053510169),(1319,1531271707766464537),(1320,15168102547),(1321,896368328881499156793367478314),(1322,6288071918720407827183591108263974),(1323,12617964804669589348377),(1324,71939757254703061325463715),(1325,13624697010),(1326,15385413319322950934635),(1327,3136320333084090449948),(1328,196817279442985),(1329,196821105074214),(1330,1121499673590669476),(1331,11437260581316170539030),(1332,68726657941564),(1333,1720444884026662999),(1334,68726724984868),(1335,196821105074246),(1336,128655881027746),(1337,140204713017532),(1338,70730351788226115544768659),(1339,544983389372350514),(1340,8121057316),(1341,12986944728737794744345),(1342,186922815889428),(1343,981901272838471763),(1344,66526158331940),(1345,11946729635),(1346,186922815889476),(1347,186923084324937),(1348,38386752472045791952150553),(1349,12617996332616565317657),(1350,23892697124),(1351,8670987641972017627331),(1352,1135011022027137180),(1353,128106796474565),(1354,195717633581097),(1355,25502916733),(1356,51682885673033),(1357,3468379744108913549337),(1358,15705333907),(1359,27716632626),(1360,2576106206328102907657102144454681),(1361,196819963797539),(1362,65289927183393321821347976),(1363,3449191),(1364,579412764798977389192006615194),(1365,3137847),(1366,60478642864166),(1367,196819963797545),(1368,93090424309049696622772249),(1369,197368176353348),(1370,6198790603742216781847),(1371,1153058408234393753),(1372,72241988714110318246510746),(1373,195720317935657),(1374,1144037465621446831),(1375,208915598368797),(1376,614082641722238621718240624804),(1377,959370086870974611),(1378,1720568580225638479),(1379,9187446923243293974664),(1380,8707921669111542005918),(1381,69827377848414),(1382,572025879535648862),(1383,25703718972),(1384,65289853400927223680278664),(1385,1540314091997552710),(1386,140203504943294),(1387,23892107332),(1388,63145226128560052625094479424172425246),(1389,15168102581),(1390,5192477618334589889507635587522568),(1391,2877899259225504448536),(1392,25703596102),(1393,495447641896403014),(1394,495447641896427593),(1395,8121073734),(1396,75263712913305982071062686),(1397,71335294344902343807885467),(1398,1585320401457094685),(1399,24026931270),(1400,8670992153819391287450),(1401,188574767890526),(1402,15168135351),(1403,24026341446),(1404,1148557009912447198),(1405,1121518367435841689),(1406,23576045938027306682605586),(1407,423386199232135218),(1408,25302106346),(1409,495443793270087730),(1410,999917328065355935),(1411,9445881501855595847854),(1412,9445881501855595815086),(1413,1148548761561784510),(1414,999917878962102467),(1415,102266796671027),(1416,1139515171880214698),(1417,1148531167496429726),(1418,382851053202612265),(1419,972895730502492310),(1420,140754200223945),(1421,210015244607582),(1422,186930399240277),(1423,1720444883825336411),(1424,140202699579566),(1425,13422469189),(1426,138553499222189),(1427,140754602647727),(1428,210564866211900),(1429,855787295844130979),(1430,1153058407294771353),(1431,71335294344894647226482863),(1432,93091900048575593386844185),(1433,1720444883153936415),(1434,1720444883153903647),(1435,11437481256048577101871),(1436,208915598319645),(1437,1153061707440644286),(1438,1148554809278423230),(1439,1067481766225600674),(1440,9335110951675620638893),(1441,15906726044),(1442,67103352950425747769720981),(1443,106663500767381),(1444,70125667467947571359850649),(1445,1153051262549876912),(1446,1153049062922641584),(1447,1135019818724262044),(1448,1135030265628303540),(1449,13209012771148224512070),(1450,1720444882952609847),(1451,195721459228740),(1452,9372081025207638753406),(1453,35893496849265984064577872120484364424),(1454,1720475121737252923),(1455,100064081469499),(1456,1720477324451766366),(1457,122609909424322),(1458,1004420376862851223),(1459,71939757146614470708412578),(1460,1071985919098699932),(1461,8781708649255543267484),(1462,1878217104353017890),(1463,1540282755446382614),(1464,1053942376752324662),(1465,12617996332615760011289),(1466,8560293671679284551816),(1467,7969961830873486770324),(1468,8781713157803979694253),(1469,11437260581316170539046),(1470,7969961822627082551445),(1471,351307712057147422),(1472,98967321780281),(1473,1540282755714834454),(1474,881506398395621404264207106084),(1475,1765480878152605755),(1476,572007186294095922),(1477,8120844338),(1478,136343267483689),(1479,8265123247402617921620),(1480,186922681647181),(1481,229253677801525),(1482,2804103275731411501080),(1483,153387106943006),(1484,1153058409375260825),(1485,1270046982970499095),(1486,69292946097133422404474395762075336722),(1487,210562315886642),(1488,22884794418),(1489,14757800599428658323474),(1490,140754200231993),(1491,1153058408301519001),(1492,1153058408100192409),(1493,1540282755446382662),(1494,1153058408301518872),(1495,12986944728734103691285),(1496,67707815720608279433494664),(1497,1022421581367271574),(1498,38386272807148185243189276),(1499,1008921229187940551),(1500,1013431976378949785),(1501,1008926177527169213),(1502,27506124907062259125338139),(1503,1612358492768100393),(1504,1585320401457225801),(1505,2877989335616702365714),(1506,229254281846834),(1507,999917878961954969),(1508,999917329071923353),(1509,126038486647562444502089764),(1510,218259165700130),(1511,119855291048031),(1512,1153060608600088764),(1513,2988723862498156314652),(1514,1071986469458256035),(1515,213860716535842),(1516,59379131383858),(1517,421968579764885573702909716409178833223698),(1518,75264192528649149941842056),(1519,123710025162926),(1520,1013427027570106562),(1521,231454580334665),(1522,1153058408234410137),(1523,1144031967324389459),(1524,119855291031639),(1525,119861129764959),(1526,229256563482677),(1527,207266330927157),(1528,954855485818429480),(1529,1558297154224300058),(1530,1585320400987349023),(1531,8228220752604895420566),(1532,155585995964444),(1533,563009332888379442),(1534,1765463285496799278),(1535,1540282755445907475),(1536,562995037357908018),(1537,100065961246871),(1538,1121500773102297254),(1539,130307900317915),(1540,229253677752355),(1541,846835010684043062270151082008),(1542,1148521271623344298),(1543,586854307718535750471763902618),(1544,855786745484386458),(1545,846779546229620893),(1546,20871528498),(1547,12618009843415246102553),(1548,14130777986340179599445),(1549,215427259202817860231529644057),(1550,1531273906789720089),(1551,3210053249690054672402),(1552,9187451440589568508040),(1553,391858252255903766),(1554,138554371817629),(1555,7859159753297432559769),(1556,123160268906652),(1557,3136257265096450080786),(1558,1121515067961442473),(1559,1139541563380875466),(1560,67707815720607179921850504),(1561,3210102802481504731161),(1562,1153058408301404313),(1563,1153058408234295449),(1564,117658147291287),(1565,8265109707462920052887),(1566,140204712927439),(1567,1004406083547381919),(1568,1062978719843836079),(1569,115463853326510728799469615),(1570,68727597793340),(1571,999917328266371222),(1572,14021056788617881100317),(1573,12617964804669790674969),(1574,1153061707037786271),(1575,67103389843930940840624278),(1576,13245014476742516326422),(1577,8389599292),(1578,12684599417),(1579,423386199232159794),(1580,93696436745360302324047897),(1581,25502392397),(1582,115463853326510728799469599),(1583,3136320334183736295454),(1584,9187527989137574887576),(1585,103366736655276494440292377),(1586,1787975785941057554),(1587,9297996782744386895935),(1588,140203706294491),(1589,9408897926320587399322),(1590,1144045709810909342),(1591,8781708649256550097071),(1592,196819964125263),(1593,8670825501388973662362),(1594,186923084324884),(1595,1153061708313141455),(1596,12618257545243579293751),(1597,229253879095315),(1598,27985420365),(1599,105014636109986),(1600,1148548761762881719),(1601,1058458075168858268),(1602,210015244001311),(1603,1148547112294277310),(1604,8080633275471568978074),(1605,1013428126947401881),(1606,1062978719844098255),(1607,1540284404982276118),(1608,140204712902846),(1609,1720444882751512638),(1610,1153061708312830135),(1611,213307940339721),(1612,1540300897656692758),(1613,195717969240100),(1614,210015244607550),(1615,15532730520548271628310),(1616,1540284404982276166),(1617,1540284404982276169),(1618,140204712640687),(1619,7932955736791659724959),(1620,3136315827835799674905),(1621,3210116314929519992857),(1622,1387139475112747028),(1623,107598382784731776127565842),(1624,2804202359321729925138),(1626,1153052362060701777),(1627,75262569062031781549850772),(1628,8043627195683594125458),(1629,102266259726501),(1630,64382716206256697879199880),(1631,1720444884026613847),(1632,130305551278274),(1633,104466155389085),(1634,74960558986073606907650216),(1635,3468379744109651746869),(1636,871539107576350050454855843870),(1637,1751970081485209630),(1638,572023679639838805),(1639,7859159754946901352601),(1640,15906349228),(1641,3137883),(1642,136901614280841),(1643,1148547112495440047),(1644,106665178718370),(1645,13020651699),(1646,1062978718233223331),(1647,6789226075724734283926),(1648,140754199961769),(1649,12148170806),(1650,70125667494973017951903880),(1651,15168135349),(1652,1071984268623085677),(1653,534854781291855223646099546248),(1654,130307363242181),(1655,124808261599429),(1656,1860038328989663305),(1657,63478344985955104770334502839105863753),(1658,1616862092597141591),(1659,999917328400973974),(1660,229256563433501),(1661,93091900062088041737895956),(1662,195721459228708),(1663,986391685037899923),(1664,124808395817159),(1665,1585320401456848921),(1666,64079857656643871470452887),(1667,12618144951404268347417),(1668,7010605019007691284634),(1669,66526292648009),(1670,66526292648004),(1671,115465033918152339079446559),(1672,13624737991),(1673,70124486750212318741995656),(1674,846777897163571237),(1675,828761849184362533),(1676,1585326998728319008),(1677,572025879535271996),(1678,878300893853974677),(1679,27985281092),(1680,1720571878760628271),(1681,210030746918959),(1682,23019012146),(1683,195720317820963),(1684,11437233557519181594646),(1685,7010591510958326489251),(1686,7859159751647963676825),(1687,8781713157805590405283),(1688,846777897163456533),(1689,94569476980901),(1690,100067572039847),(1691,6678523088336269287572),(1692,7859128224800700661913),(1693,210015244525647),(1694,64079857665652720261169304),(1695,810737553594581141),(1696,968374537346662553),(1697,38386973864500974376697878),(1698,1148520721666203814),(1699,229254013558852),(1700,1585336894333083728),(1701,15101288620),(1702,11437553315291949621286),(1703,229253677801527),(1704,7859114700806605160595),(1705,8560262141533687939208),(1706,131405465313438),(1707,140201558532279),(1708,70125667485961969869537416),(1709,1153061708111470767),(1710,1153061708111790287),(1711,1153061708111732943),(1712,5050790465048302566615113711018138),(1713,1135011022027194517),(1714,7010591510958326538409),(1715,9298167941526634266821),(1716,14352138889383889002526),(1717,76170517976483149596999827),(1718,8191340768108593004690),(1719,860289795624386711),(1720,837768498012176421),(1721,128656686538946),(1722,103372455699944223793725522),(1723,59379467067465),(1724,495455338477822025),(1725,196821104582697),(1726,1121520017173307590),(1727,196825937076331),(1728,97318457401512),(1729,77380034168492420014366888),(1730,9371954898027645567028),(1731,11437553315291882373142),(1732,7047457964312231051411),(1733,968380583385489559),(1734,7969952814328316182679),(1735,8707709976289488437291),(1736,140754602934479),(1737,1053941277374930996),(1738,999917878962151625),(1739,66196215737755668879589533),(1740,963877533245440151),(1741,106665178718354),(1742,119860459299015),(1743,9445872505651323117724),(1744,1153060608600137909),(1745,860289794953273506),(1746,71939794188730202729169068),(1747,633902377843036793124737613980),(1748,71335294344902343740719266),(1749,25703596070),(1750,15101239468),(1751,12483518615),(1752,631421661544606689548570247354),(1753,9335124487216131555484),(1754,1067454278904684692),(1755,138551150198956),(1756,138551150198949),(1757,623986161962743694821850030228),(1758,136904298913993),(1759,8338896706300766879939),(1760,68726658080841),(1761,1148540515224502446),(1762,77380587426671405947003028),(1763,7932955736241568293017),(1764,103915929772194),(1765,76170185786467736184307865),(1766,76170185786467186428493977),(1767,6936804533563641110676),(1768,14698586284),(1769,1139541563380678826),(1770,13135468919956313620525),(1771,71032472495102539003814066),(1772,3136320334184340316190),(1773,4021732515179359797276),(1774,1121524414011711682),(1775,16040943774),(1776,860282098304696475),(1777,584364222429493580707906519195),(1778,5172603773074307055040228966580370),(1779,139102516650171),(1780,539799590273130441112164728978),(1781,140754468642997),(1782,140204444393673),(1783,100065759666233),(1784,1121513418693992617),(1785,1121518367436087494),(1786,136901614297225),(1787,9482675895965591093412),(1788,423386199433486386),(1789,8707921676260649328809),(1790,64079267288767121828520082),(1791,4300326452619072284963998948040850),(1792,855784546662473897),(1793,828761848245551165),(1794,584378731273516566066379456674),(1795,9445804950007913496744),(1796,999917328065290387),(1797,1153051260939133103),(1798,113949228451416152755028004),(1799,927846539149631662),(1800,113262516986039),(1801,9408668240539762811033),(1802,9408663734191356371091),(1803,7010591510958125162646),(1804,7969952814327376576658),(1805,1148531167496429742),(1806,7010587004609718722710),(1807,999917329072120009),(1808,4827755765672994872631162500858019),(1809,579423343010606505986220114079),(1810,140204712829109),(1811,76472491149944878255120537),(1812,1022418282630906004),(1813,7969822190145161461781),(1814,1531343734435389508),(1815,140754468380845),(1816,1765453939111059511),(1817,855786744947359891),(1818,1144019320927740062),(1819,842270998262964375),(1820,71939757254719004244091050),(1821,9408897947763815579804),(1822,524943402849046212464709173394),(1823,77077618169563743155347634),(1824,9372081019710214209631),(1825,76169042061304768508756026),(1826,9187325324955051434148),(1827,572015982856822825),(1828,824258248953856148),(1829,140754602909903),(1830,8338838157306251985042),(1831,227064855650366),(1832,27986313341),(1833,13135135721761327259716),(1834,15533212451343568969796),(1835,959377234703327385),(1836,963886880972759098),(1837,1720477324451766382),(1838,99517749035165),(1839,12214296627),(1840,16913350777),(1841,7933005284633897877655),(1842,1603350194001715241),(1843,13423386818),(1844,206720401080441),(1845,206724830511256),(1846,1148531167496462510),(1847,128107333427397),(1848,195721459048525),(1849,71939277558298949392384158),(1850,136351657132089),(1851,77380034168479225874841768),(1852,71939794188739548309463186),(1853,986394983572717723),(1855,114852565040342343702970396),(1856,6936791021115222990996),(1857,1135035757481656431),(1858,968380584794800279),(1859,959373385405841557),(1860,557140120994469054656531415198),(1861,828762948898160788),(1862,69792218600117498280602912813688127540),(1863,13020602547),(1864,932350138709885086),(1865,9187478466035421986971),(1866,14227791955),(1867,8707921659766834151599),(1868,918837140468826260),(1869,4827797864399965168033296104538263),(1870,8670969634170376544442),(1871,4381458567216062779299190237462664),(1872,9150638972700120252510),(1873,1148538315999994054),(1874,1058466322579832990),(1875,1144037463138140328),(1876,34714455186176908043889012361018316594349022216222),(1877,626465971714333510317194363026),(1878,25503432764),(1879,27986460732),(1880,77077691956549934269186206),(1881,124830962875159881518219358),(1882,16913465578),(1883,8670992138421866250388),(1884,1121524414548639941),(1885,8707921672961711890605),(1886,7646782895129132302128700384075820),(1887,102266662002749),(1888,945894393560710356611623010332),(1889,210022425419870),(1890,227064855650398),(1891,207273646350430),(1893,8597029514596345782420),(1894,7822239212209657339963),(1895,1058459173740961950),(1896,1062978718233108643),(1897,1720498217320177774),(1898,1720514710666395758),(1901,6641584541099946262622),(1902,1013430327178879174),(1903,6936804533563976687785),(1904,77077728922105571733528732),(1905,63145469522438541840365845832383447084),(1906,9408902456310104449197),(1907,631420755329875341090602983582),(1908,631420755329875341091073015966),(1909,1148549312391266462),(1910,1062978719843958959),(1911,614073272288864169763793993876),(1912,226511610380409),(1913,103370537094387093325103158),(1914,846777347407683748),(1915,106663500800151),(1916,1004404983699857529),(1918,122608969900226),(1919,7010587004609114611861),(1922,208919693000829),(1923,117661972242500),(1924,616558219569349973360910762130),(1926,1058463023441027221),(1927,1121496924677275796),(1929,76776087758486681809125500),(1930,58639691477385239707533461),(1931,15704498285),(1932,1058450378587398298),(1933,103371053684334329466601526),(1934,15168135315),(1936,128651384266846),(1937,11946778787),(1938,140204444180655),(1939,1153051261945897136),(1941,100066833408057),(1943,1540282755446382665),(1944,103371791617164172420005982),(1945,71938096854073946102120617),(1947,954862088324022309),(1951,579420623739227657459282935914),(1952,123710025195694),(1953,122610245099694),(1954,4300326452619072284963999216500882)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x375a010c06f0019 0x3161b0828306ee 0x22bc5078c7d1dc5 0x4c29f83ff116a) (w 0x20343e289c10be6 0x251c6bd880513c6 0x41e428868d1016 0x31f450780971125)) (q (w 0x1b041bb88b5003a 0x278c4e0899113ee 0x64634688051006 0x2ce462d818f0ee9) (w 0x1f144578869116a 0x191432389c11322 0x3b6c4028803101a 0x21441ff81910e12))) (q (q (w 0x4c2a381070a7e 0x3742083c5f30756 0x152408341918c5a 0x11246df40138026) (w 0x28ec73841078ba2 0x189451d421d8c46 0x69c16942c1941e 0x4c45942e78bc6)) (q (w 0x243424f8a7a8027 0x19141f585e08757 0x1bac3ca83aa893f 0xa446b543ab8046) (w 0x174c1478a588eeb 0x168c10380368eff 0xa446b589cb0692 0x67c11c479381f2)))) (q (q (q (w 0x1e561af82690406 0x8e467f81990019 0x11642054a3b98aa 0x28ec45a44598022) (w 0x1f5251dc203125a 0x18e40d381b71cea 0x6641478bd5030a 0x9a451d4a598ba6)) (q (w 0xaa51dc0131a96 0x27ea53dc2831b2e 0x27ea659c44119ba 0x48c15b49fb8882) (w 0xf4a6cbc02b06c2 0x17442248c8d1882 0x29ec22086129b7f 0x366e67f8d9a9cfb))) (q (q (w 0x3b260788125068e 0x36fc7648cb30ad1 0x362401b4cb38ad6 0x346c4c2911ad6) (w 0x48c078853d088e 0x3b244fd85689d93 0x36fc6598209040e 0xddc1a449fb8ad6)) (q (w 0x27ee51d89fa9967 0xc3251dcb391d81 0x36241c5806f0382 0x12c433e8e0b1bbe) (w 0x14f411984470dc6 0x3e41488d6b19fe 0x80c0148dbf001a 0x15ac6e8879504d2))))) (q (q (q (q (w 0x37443ca820314b2 0x4c2f789fb0a7e 0x2966091802a93f7 0x234a66ec44119b9) (w 0x1aa26b5c8c51496 0x278c4e08d6b0c2e 0x18b46e8868d100a 0x4c2f789fb0c2e)) (q (w 0xa1c02682b493f7 0x3aa475e89d49d93 0x20144cc86a90c46 0x251c40189911a46) (w 0x49c34688a91016 0x14f42238ea9806e 0x8040fe800d1d92 0x15ac2948a970472))) (q (q (w 0x67c2db82690426 0xcac09a858a9d7b 0x178c35d84810c8e 0x251c39b816902d6) (w 0x201440586830eda 0x2a043468d0d1336 0x231446988a3078e 0x7f46468ea89d93)) (q (w 0x2a5c75e82390ba2 0xa54764819f04d2 0x17bc4fd82130b6e 0x3aa629480130386) (w 0x3af62e884490f5d 0x1162754ca211d51 0x1bf4268862700ca 0x266468f87890fd6)))) (q (q (q (w 0x12e425b800517ae 0x266c0c688051016 0x21e41e38a810d1a 0x3c1222cc8c511a6) (w 0x3aa422c87eb9442 0x17d400985ef0386 0x8e2510c21313f6 0x66600681990402)) (q (w 0x28845924d1f952e 0x3944c78e689443 0x2da41ee83fb0c72 0x174422483b9191a) (w 0x17bc54b8d1f1dea 0x67c134802501ea 0x20144e08a971586 0x219a4c7c19f0d1a))) (q (q (w 0x205c4394a3b9476 0xd547604d1f913a 0x347c2bd857d1476 0x28ee35686a90c46) (w 0x200c4e089471322 0x263c34688051016 0x288429f82130026 0x106a4c7c8b513f6)) (q (w 0x22a2510c0370c9e 0x3c1c4538d1f878e 0xa140cd8e3c9d53 0x340cd82851cba) (w 0x270435680130696 0x17447024e3d900a 0x61c6984e058016 0x77e0ef82b09a63)))))) (q (q (q (q (q (w 0xa1c29e804d1d95 0x48c0ef8e5c9d97 0x3b2c220802b03bf 0x38f435682870696) (w 0x20144e08e050ad6 0x38f600989fb131e 0x28862e98c8d1441 0x1ab435482231475)) (q (w 0x3b2e0c787009477 0x264471e8d4b1475 0x202c40189c1128e 0x1a344fd898f100a) (w 0x14a42db8ec89477 0x234c4628a810442 0x1c1c0848ba29c7b 0x1aec323832b0646))) (q (q (w 0x1cdc0b4816b0bc6 0x266c5d1c6830972 0x38f4476857b0afa 0x1db41e388a30a52) (w 0x35ac110880b128e 0x2a04346880513c6 0x116271ec8d3118a 0x35ac1108e3d052a)) (q (w 0x2a04346880513c6 0x374451d88c511a6 0x17d400985ef0386 0x35aa4c7c98f13f6) (w 0x20144f189c10d52 0x4c2f78dd10d1a 0x263e4c7862d0c2e 0x23e24fdca271ad5)))) (q (q (q (w 0x85c2ec4a27931e 0x6cc1be82410c3a 0x1e3439d8a5302da 0xf8409d870f0e8e) (w 0x3274122847d17fa 0x251c4c88a6314de 0x202c40189e30e1a 0x3a0c346816d900a)) (q (w 0x14a451388f3118a 0x263c00985ef0386 0x80c67f81988367 0x1c0466586be8333) (w 0x15ec2be8abf012e 0x9063168794842f 0x24aa39dc26f0135 0x1d1e1e389e31332))) (q (q (w 0x1d1c3eb88271a41 0x2ce4380870b0c8e 0x1e7c4954795831e 0x1e54312881b0f9a) (w 0x15ec2be821d147e 0x6cc4594795878e 0xc9c09a8ba28367 0x5ac2f186bb0902)) (q (w 0x132c39b84b702d2 0x2a9c3b6873792ca 0x20a441387cd0f3e 0x1dac39b492b878e) (w 0x20543e6879f154e 0x189449582171036 0x1cde1e3821d147e 0x747468541115d))))) (q (q (q (q (w 0x26443e286c106ee 0x20344ed89c118fa 0xa5434688051006 0x1b042a080c49257) (w 0x31634688031322 0x16ea495c1b31255 0x1f9c385898f990a 0x191c4768bc10c4e)) (q (w 0x6cc1f286bd018a 0x27ec54082210bea 0x20343e288031322 0x24ac46288d30d1a) (w 0x229a062c0130bde 0x25a3f3c0130bde 0x1a3440289c118fa 0x84c1f286c11126))) (q (q (w 0x2ed4449492b9046 0x278c63e8a4b0c4a 0x1b04454868d100a 0xac081882307ca) (w 0x3140d985411256 0x3a34057492b8fce 0x27044f18a4b0c4a 0x25a057c6c118fa)) (q (w 0x2bc44b809788ba 0x31f44c887c50d82 0x200c40689db1382 0xf94495868d100a) (w 0x31414a81b30fce 0xa6c26740af916a 0x1c045eb8a9f018b 0x8844348b39031a)))) (q (q (q (w 0x26641e38a811496 0x22a44f18c7d1382 0x1a344028803114e 0x65422c492b8bde) (w 0x231446988791502 0x17d42f781c31256 0xda057c013015e 0x2bc45941958372)) (q (w 0x11661f38b72815f 0x32495c53f015d 0x2fbc44949fb9032 0x33cc4574a2790d2) (w 0x1f1440289c1116a 0x1f9c057868d101a 0x22cc411892b0366 0x27041e28096815f))) (q (q (w 0xa2c695409793c6 0x302c0ac8bb49047 0x1f043908bc10b76 0x191c04b87070f52) (w 0x1af43608b551666 0x3322390c3e707ca 0x1ab42dd86470256 0x27043e2847709ce)) (q (w 0x209c41687ab154e 0x374410987211052 0x2b2c460472187ce 0x6cc0578f209257) (w 0x28ec75088f69477 0x32057c1b3015e 0x9a40cc41b399fe 0x18a46df893306ca))))))) (q (q (q (q (q (q (w 0xcac1a58d8e8333 0x266c0c38683064a 0x162c1e38a81026a 0x20143b6889d119a) (w 0x2fc0344a3b8d1a 0x127468c818d0816 0x189c25c89b5003e 0x2a04525899b09a2)) (q (w 0x1f143c48999078e 0x202c40289e3101a 0x1fb445480bf8d1a 0x1c1c377890d0e36) (w 0x15f449982130d4e 0x1aec24086471476 0x9a431485f50a52 0x5a462f440b9266))) (q (q (w 0x22a41e38a811336 0x178c09d824508fa 0x264420586bf0bc2 0x66440589471006) (w 0x4ee34688a70ad6 0x229c2bb8d0b1199 0x4ee2a185ef0276 0x5a645d8577117d)) (q (w 0x102e44c827110dd 0x2bc00985490275 0x3402784f68277 0x4ee09d88b2809f) (w 0x22a438b8799017d 0x229c4498b87115e 0x17d435386c113ee 0x2fe2a189330426)))) (q (q (q (w 0x1a3440189910332 0x12763bf800c8333 0x66214dc29b1445 0x2bc00985ef0a92) (w 0x1a1c1a341998276 0x1bbe1b282031d76 0x1a344018991017e 0x24cc2a485350a6e)) (q (w 0x1bba05fc5ef0c52 0x1c5e49985350a6e 0x2bc00980bf0331 0x2be45888b30276) (w 0x200c4c8816d1635 0x2bc294868d0c76 0x22cc00981c30fce 0x2be54e8f1c8027))) (q (q (w 0x1d7205fca131009 0x4ee4f18753170a 0x5b65a1864f16f1 0x26b20ccc4b31105) (w 0x1f9e0c982ed0276 0x2aea164c7670591 0xf045e147ed933e 0x28ee1388a9e9427)) (q (w 0x1f5a531c2550685 0x64c16f8bbf0276 0xa3c1a34b8584de 0x2efe0d387d49747) (w 0x37da009c013116d 0x39f20ffc1ff033a 0x2fbe0d0817902ea 0x179262fc62b19b9))))) (q (q (q (q (w 0x1043084ccb87ba 0x1aa445a4cf38cfa 0x2c365868e8e9a17 0x46e08d811d0561) (w 0x3208ec5d30309 0x37420c2c5631046 0x15c7014d199b6a 0x1ebe3d78dd09a43)) (q (w 0xd342cf85a313d9 0x34ae1408bc71a82 0x35ae2a683670d6d 0x175a6c7c20319fd) (w 0x18ba6dac5d9124e 0x17c4934df78a9e 0x249e3258c6880bf 0x378429e4c698026))) (q (q (w 0x370c3304de18d8a 0x81c6f08e03990e 0x15a42e984410c22 0x4c3258e5d1c76) (w 0x31a45928bef0506 0x2c9c73b4e3d8bde 0x2c9432585690956 0x38f473bc2831cba)) (q (w 0x31a42f78b2517de 0x1b40064e3d8026 0x174c0d082b51cfb 0x381471d83730d0e) (w 0x68472e4e8d964a 0xad2750c6870ba6 0x3a843078d33198a 0x48c092880905ee)))) (q (q (q (w 0x2c94702864b1d1a 0x17bc63480131c7a 0x2d8c2918424998b 0x18446f086611616) (w 0x15a42e985d10882 0x3d4009864b1c76 0x19c42f78017164a 0x365c4f7830e884b)) (q (w 0x10940138119024a 0x2c940098bef1cee 0x11046d345238bde 0x4c2b4842517df) (w 0x355c3304425964a 0x34cc29a82b7061e 0x3a84646860f0c1a 0x148c2128123024a))) (q (q (w 0x4c32585ef198a 0x33aa212cc69164a 0x2c2c2d38c290a3e 0x19f46a28de10cc2) (w 0x7760ee81d503c2 0x18440ee8e7d1a6d 0x174c2e8844108ce 0x2c943258e3b0ad2)) (q (w 0x3a020eec2830602 0xa0c0ee8123024a 0x174c73e8e8083bb 0x381471d83730d0e) (w 0x2840064523964a 0x374069851f198b 0x47c15b819b03c2 0x38142918123024a)))))) (q (q (q (q (q (w 0x776592830103ba 0x378428fce4b006d 0x18441038e030722 0x38ec2b485d30882) (w 0x77a291cb250c96 0x148e1418523024a 0x11046d28b0b1d51 0x33ae592864b0ad2)) (q (w 0x77e092868703bd 0x3a8c4558b231a19 0x33ac0ef8c8d07ee 0x77429385231c0a) (w 0x2c9400984250be6 0x36820eec8a918d2 0x4c0ee84258daa 0x148e5f7802a83bb))) (q (q (w 0x7463583910a3d 0x342a28fc28301e2 0x1a3c5f7c8051382 0x48c09282b705ba) (w 0x16843644c69884a 0x185429a86c899d7 0x192c7508c691a66 0x342e2dd88ae98d3)) (q (w 0x18b45a1861718d1 0x31a600981dd0cd6 0x14d430a82051b45 0x1b2c3648e4b0b4e) (w 0x2d0c335864b03be 0x2d0c634851f0c5a 0x4c0ee866b0c56 0xd846c78e7883bb)))) (q (q (q (w 0xe4c20b8eb083bf 0xc3c26c82871c2a 0x3a7400687bb00ea 0x395c00986c518fe) (w 0x169c77342058be6 0x8146438661082f 0x4c3258bd501ea 0x392c20b42058ce2)) (q (w 0x192c0ef82050d92 0x374400981dd0a8e 0xaa440c41df83ba 0x1d400c800d03ca) (w 0x248c5b341e580f6 0x7040f282b5050e 0x2f5477a823903fa 0x299c45141e5833e))) (q (q (w 0xddc6f789c5111e 0x2b5469b8e49010e 0x14d429c807500aa 0x24c4308800d0d0e) (w 0x7941a58229125a 0x2f544018921084a 0x9a40cf82410c96 0x17bc00985470056)) (q (w 0x7940128dd083cb 0x6440ee81df0d1a 0x14ec33041dd83ba 0x183c308844712a6) (w 0x77e009864b0406 0x79600989271649 0x1b2c2d3853507ad 0x79436a8e4b0d92))))) (q (q (q (q (w 0x77e009864b03be 0x4c33089c912a5 0x375c343882483cb 0x3c40f286c50a6a) (w 0x38fa0f2c0130056 0x38ec30886871bc2 0x794013844119ba 0x1b2a0f2c0130c96)) (q (w 0x794102ce4b12a6 0x4c3258d4b16a2 0x183c343834883cb 0x7740ef81e48553) (w 0x22d20f2c1df1266 0x27040f283d79e0a 0x105e0ee8709100a 0x20141ebc9c107ad))) (q (q (w 0x183c0c08688884b 0x24cc20b451f8ba6 0x2bc467f41df83be 0x1644364441781f2) (w 0xc340508ea88ce3 0x53456489ed0726 0xac343812300aa 0x110422385390c1e)) (q (w 0x340d28da51b46 0x192c592851f1d3a 0x147e4b58868861b 0xc323ddc96511a5) (w 0x79436a86730d8a 0x77c2f780130db6 0x3cbc469430d83ba 0x15ac2d088ab1e0a)))) (q (q (q (w 0x2814453830d0cc2 0x1a3440288031382 0x17bc0ee80130daa 0x19c4186c1e503be) (w 0x1b22338c0130c96 0x9c29146738c96 0x19f467984b103fa 0x16942d3803704ce)) (q (w 0x77c2f786710ce6 0x4c325830d03ca 0x9a4258867c83bf 0x39b20f2c9330a9a) (w 0x80c3088ad5088e 0xc363258dd119ae 0x374429b82030551 0x77c325830d0d8a))) (q (q (w 0x1694774430d8026 0x1b541eb45238b4e 0x774009868d100a 0x148c0098673061a) (w 0x1aaa0efc01303be 0x2704449830d86e2 0x1a3445a83d7900a 0x19c618688b48a47)) (q (w 0x18a430b81dd0a45 0xe3c24e41dd83be 0x192c49c86c8893b 0x77c33581dd164e) (w 0x128467b41dd8026 0x4c36a8e6083bf 0x77c29e452383ba 0xdc2d0814d0292)))))))) (q (q (q (q (q (q (q (w 0x33ac72586610ca6 0x77447c41df8b42 0xe4c365466b916a 0x22a2491c653104b) (w 0x21a40c382a10992 0xedc1088eab0472 0x11343ae80090016 0xe5429e8e75161e)) (q (w 0x1d4c4f180370292 0x1984329854d1266 0x20142a48e4b0d92 0x8464998e2f0c6a) (w 0xd432883970d9d 0x11dc45c44c98066 0x9a410846cf9192 0x19ac34681dd1266))) (q (q (w 0x249e00985230be6 0x26a4499863503c9 0x17cc49385a50b4e 0x79600985230cd6) (w 0x1a3436486650421 0x4c291866b03ba 0x23243f3885683bb 0x29dc454421184e2)) (q (w 0x21a45c082710422 0x15244998e2f1126 0x7942f781dd0b42 0x150c00985230cd6) (w 0x2c0434741dd8cd6 0x84629b8c8883cb 0xe4472589a90d91 0x4c29181dd0cc2)))) (q (q (q (w 0x7744d482048a6f 0x148c29b85a70b4a 0xe3435a40138026 0x81652288de83bb) (w 0x22ca291c6530d95 0x2d0c64640138026 0x12fc2bc89108a6f 0x19ce36a86728cd7)) (q (w 0x1f9e12a85351ba5 0x1eba0ffc35f03fd 0x102429b47af888e 0xe3c6524409888e) (w 0x249e1408dcc8a6f 0x220a4b5c8c314a9 0x26a644b88c316f6 0x27161c887750019))) (q (q (w 0x223c2d5c4b30b55 0x272645188d311be 0x29560a1814d01b5 0x1b34533c25d1c35) (w 0x2c062498db095e3 0x20ca634c2c510fd 0x31fe4418865149a 0x14f2074c74901d1)) (q (w 0xcc004844301f6 0x110e1c986d081f7 0x11323a4c0331d21 0x2ac441b4cd7891e) (w 0x17a558c8a910d2 0x36bc29e405f80ce 0x22045b88d7899bb 0x2dc64548277111e))))) (q (q (q (q (w 0x1f5c386895b1161 0xf6655383d89a6f 0xf646cbc81b0659 0x34dc4c24da1916a) (w 0x14f42178da111be 0x194c01b83950292 0x77c72586c90c72 0x17b42f586d70d9a)) (q (w 0x18ec46a4d378026 0x18ec4634da1919e 0x364c43d4da79182 0x36c66888cdc9b5f) (w 0x140c4f38dcd89de 0x378676688969baf 0x1ea4169826d0eb9 0x308e61184e5034e))) (q (q (w 0x394a701c0090161 0x259c5a94e15878e 0x2d5c50187c90c76 0x229c45883c70c32) (w 0xf9c53788b696a7 0xf1c5ab87c912ce 0x229c45488b11156 0xf1c55985e096af)) (q (w 0x23ec46283e71d06 0x375c4548b5711be 0x14fc0098d370bd6 0xdf41728adc9567) (w 0x37044584add801e 0x17ac4548b57914e 0x29ba71dc8b50026 0xf7445886190df6)))) (q (q (q (w 0x5a449546fb9be6 0x20a45f188aa82d3 0x1bec0b4863b1daa 0x17ac5598d371c76) (w 0x15dc3904be38026 0x2f8c44f88db11d2 0x2acc71d86fb02d2 0x37ca0b4c0130bd6)) (q (w 0x1f5a37dc95f1b62 0x5a445b4721948e 0x2d1a0b4c8b51a6e 0x3c3c3448cdf0ba2) (w 0x239a559c5b10502 0x4944044217842e 0x2d1c2208b250ad2 0x359c27b87b319ba))) (q (q (w 0x4b456f4be38b62 0x35ec36089b90eae 0x209c3e686830b76 0x1bd41f287c10fae) (w 0xf1c3ca874712ca 0x2aca3a3c2c1043a 0x37342784ab385f2 0x6844c58da89a6f)) (q (w 0x4645928b4306e6 0x16c45f18d110a7a 0x34dc34d8ea71317 0x5a450685ed0bd6) (w 0x2fc442b4be38026 0x2254241889c97e3 0x22aa44ec899112e 0x22bc6d4c8a90906)))))) (q (q (q (q (q (w 0x4c2f58be3114e 0x15c0c389f297c7 0x27ce1e382b1055e 0x1e6c4b28d31099d) (w 0x27cc1368a9f0f92 0xf1c56e49f3878e 0x36c63e489649a63 0x20bc1388193153e)) (q (w 0x351c3c348319062 0x285a38ac3c70e2a 0x2b7443f4a178a36 0x30ca6e6c3c7106e) (w 0x21344178c3384ee 0x22a474a8a171b9a 0x229c45586e107ce 0x2f8c2f58dd71566))) (q (q (w 0x224c00985ed02d2 0x2e9e28d8ba6905f 0x2e9c418871510a1 0x1c5637085ed0966) (w 0x2c3c389881b1e09 0x22a445584b30e2a 0x20bc44985eb114e 0x4c2f58be31bae)) (q (w 0xb9416487b08e2b 0x1ea2164ca570122 0x15dc5048ef3012e 0x1a0c13b83bf1112) (w 0x2f2c3eb409787ce 0xc1428a8b5a905f 0x2a84457483180f6 0x20dc04b887f05ca)))) (q (q (q (w 0x229c42883e716be 0x44455988311156 0x17b42f588930036 0x17ac38a853f0df6) (w 0x22d40b48013141a 0x4c0b48a0d116e 0x2fec13b8880812f 0x21c6114169947e)) (q (w 0x8bc15a46fb939a 0x2d1c3dc4715845a 0xb260d682c896b7 0x325e5c3e70966) (w 0x3ec1fd4be39586 0xf644c24c238f66 0x1e8c42443d9954e 0x82a71dc8d511c2))) (q (q (w 0x337427b8d010926 0x9640e0420b8ba6 0x38f61f388a699bb 0x1b7471fce2f1265) (w 0x394e00980971c93 0x231c4318be71629 0x1a0c37a4b1590f6 0x35c441a83c70eae)) (q (w 0x361444b884f112a 0x2e842654d718222 0x17b47298ea69cef 0x39e604b85430026) (w 0x14f273ec0ad19bd 0x148266bc00919ae 0x3a7a741c6a101a6 0x335c0418e830d36))))) (q (q (q (q (w 0xe5c6b781430292 0x6c2a6854f1aae 0x17ac153867312a2 0x2be436986cd04ba) (w 0x394c04b80131cf2 0x14e0298cd68107 0x21b44378d7710d5 0x394e1e38e7699af)) (q (w 0x150c00985ed0105 0x20e04b8549012e 0x229204bce411ae9 0x306448d489d913a) (w 0x22d445b8b5f1156 0x36a445348a59152 0x2f9c72988c69b53 0x3a0e45288ae9cf3))) (q (q (w 0x3a3617c82fd1d4d 0x3a0e7468e831125 0x35c617c82fd1ae1 0x21fc4288d31106d) (w 0x34c645488b7114e 0x191c0fc87db01d1 0xc8c19288690a3e 0x12e464e8b330d7e)) (q (w 0x1d5438989910ed6 0x3c141b8881b102a 0x22dc45a8b5f161e 0x34c418188a901d3) (w 0x224c4578d7105ba 0x2c6434e850b0a52 0xc96041869f1d06 0x39e228fca991189)))) (q (q (q (w 0x22aa3edc8a91b52 0x206c3898d318966 0x20da6b8c8b51e0a 0x1e7c061c8a70186) (w 0x22a445a8f051036 0x44417e80e89b53 0x14a444988a905ba 0x25c611832c81d3)) (q (w 0x11ac502881b001a 0x15a43cd879f02e6 0x48c03684cd12de 0xac415780570192) (w 0x25e28e8b251b6e 0x21bc43d848310d5 0x9b43418271012e 0x147445488a50fb6))) (q (q (w 0xff204bc51d113a 0x964213839d0066 0x6844b789cd03a6 0x24025846b08ce) (w 0x48c0408569000e 0x36dc14082b1055e 0x9c46b840c9964a 0x22a445280c910d2)) (q (w 0x1a6404b88930a42 0x229444940978106 0x32474686a28193 0x25e19280970106) (w 0x25bc12c80330739 0x3824056856307ee 0xac409180810012 0x12c27b40c98502))))))) (q (q (q (q (q (q (w 0x2d4c091808107ba 0x142c064898b1012 0x2c946db86990a0e 0x34544b243fd864a) (w 0x20a400687cd050e 0x185c5ae85b11c0a 0x370451f87371162 0x120e14a8529114e)) (q (w 0x1a0c39bc9450561 0x70c24147db84da 0x142c06488a907fa 0x36dc04b86990a0e) (w 0x22dc45a8325164a 0x3246d488688193 0x32604b850b0a0e 0x1a245a38cf70415))) (q (q (w 0x16c400682870562 0x36a4433420b9c0a 0x28fc44f86170416 0x225c45188951b82) (w 0x1a64283850b0192 0x25c59283251b6e 0x82e67e88b08193 0x3c4c196881b0f9a)) (q (w 0x61c69981790c1e 0x15a40918e5d196e 0x3084337866708ce 0x34dc58683f1145a) (w 0x36dc1818cd505f2 0x1a8c2778b25064a 0x3a404b80830192 0x25e04180c90d46)))) (q (q (q (w 0x142c064c3070d45 0x25e04b88ae81d3 0xc9602681150101 0x10142eb86391969) (w 0x1c4449f83c708ee 0x2afc10b43fd8966 0x1d844e087c51052 0x8745bd875f0eca)) (q (w 0x21fc42882c1035a 0x256c467421796be 0x12cc4ad88da843b 0x207438987e5043a) (w 0x10bc29e421d9036 0x2c3c1cb821d0292 0x33dc29e421d9c36 0x141c01b8149029a))) (q (q (w 0x283410e832c8907 0x20c3e784830c72 0x1b3472589570ca6 0x213a10ec0970dae) (w 0x2a7c72f887d155e 0x2a9c45589a90966 0xcb440d88150ec2 0x283410e82f90606)) (q (w 0x1a7c16e83770c72 0x194c04187cf0906 0x1b5c3668e4b12ae 0x20da04bc8b5012e) (w 0x392c6ab421d85c2 0x229a333c6e1167a 0xdc445588371836 0x1da41fe437184e2))))) (q (q (q (q (w 0x19be41c883d0966 0x1da604186e10d3d 0x212444883e71865 0x20265f388c711c2) (w 0x19ba3b4c769012d 0xb22337c83304ee 0xff444042c987ce 0x1d743af87d7127a)) (q (w 0x18e45b8889d8966 0x2cf4506895706ee 0x213244fc2dd0dc2 0x9dc18188811b9a) (w 0x20245af889d161e 0x19bc16e889f1013 0x22ac37085170a36 0x25c3b488a90106))) (q (q (w 0x19fc3168658909b 0xcc01881e30d02 0x173c08f8d4b02be 0x19ba0f1c6e1095e) (w 0x20c3e781e31012 0x1222337c2dd0dc2 0x344610842b075a 0x34637084af1456)) (q (w 0x1f5c06883fd114d 0x19bc1828b0f0eba 0x22a437080830966 0x25c3b4884d1156) (w 0xdc443443fd9126 0xbe417f88a905ba 0x1da41fe80970a2e 0x25c37080830d3a)))) (q (q (q (w 0x145c33381e286e3 0x213c41a8ca9112a 0xbfc1b88e5910ce 0x20c1fe82f905fa) (w 0x78e04b87691152 0x173c08f814102bd 0x13c46eb84af01a2 0x1b8404181e30a06)) (q (w 0x1a7a04bc769012e 0x25c45a40d185f2 0x78e183869e812f 0xdc67768cbb0c25) (w 0x1a921fec3070d49 0x2142244c51b060a 0x21fc41b88a71796 0xff2333c8a91156))) (q (q (w 0x7d452943fd8a36 0x12dc486878d136a 0x264435f8a3b06fe 0x15f431d88691126) (w 0x1f145628ec31162 0x205440f87e51322 0x22bc45b8f05103a 0x392c32984828cdf)) (q (w 0x22a2241c6c90d9a 0x3aac539466f8cde 0x11344f0800b076e 0x14f42a6854f00a6) (w 0xe5c0a48e4b0ce6 0x1b4c57c86cd04ba 0x9747258e1b012e 0x25c57c86d30d9a)))))) (q (q (q (q (q (w 0x12cc032883c8ed3 0x20a43aa8713053e 0xb744348e3b0d7e 0x18e432c825b03ce) (w 0x19e45a5834b0466 0x24cc4f082690d6e 0x1b7408888a90a9e 0x20c449898d1c92)) (q (w 0x25c7248b0f0ed2 0x1a045a584b080cb 0x24cc13489e103cf 0x1a7c184854d0a9e) (w 0x1b7404180651632 0x442032c0971c92 0x8bc0f347e5965a 0x153c49989e10d6e))) (q (q (w 0x1f9444948098a9a 0x1da404180651012 0x19604b8e490dba 0x226443387a31069) (w 0xb6c1368111112e 0xc412e825b0166 0x19e45a5865900a6 0x278435b834b045e)) (q (w 0x39242a6854f1266 0x1a7c16e8b9919c2 0x25c36e808300ca 0x2c6440440658ed2) (w 0x25c36e808300ca 0x5f2032c0970a86 0x108c0f481c10ba6 0x8cc34f869d0612)))) (q (q (q (w 0x8bc33c864f0d02 0x24cc72485431012 0x5f636e86290d6e 0x20240be851d0d39) (w 0x3a9a0bec6dd0a86 0x1942a1817d19c2 0x25c04186dd1c92 0x142c35140658ed2)) (q (w 0x5f65cf88aa812f 0x141c2788e6309dd 0x1da62bb8b1a8847 0x1e8e31f81b10bc5) (w 0x30023f2c0651165 0x8dc668481d84e2 0x227614a8e74909b 0x2daa21cc4530871))) (q (q (w 0x13e476e44538ba6 0x127632b849c913f 0x34aa0b6c02502d9 0xa448448a585ee) (w 0x10262d284089213 0x37124a2c283181d 0xc4711498b8052 0x28ae1418aa89353)) (q (w 0x2022554c28d1cf9 0xfac1df48098a86 0x2abe07c8d88877f 0x2582487c277121d) (w 0x389a4b0c6df1c5e 0x174475b4ac58602 0x1bbe31886ee95f3 0x2aa24d4c1511351))))) (q (q (q (q (w 0x190c3814aa9800e 0x19e03384cc8c87 0x1c0e28c84af1691 0x2cb625e83e915fd) (w 0x207259ec5ed0cf1 0x207644988a91a62 0x1f3a179c2f31b69 0x78a5a4c5eb0a3a)) (q (w 0x21fa0f1c6dd0bda 0x12cc65283931536 0x22d44558037106e 0x2d4e2d385a50ad6) (w 0x22a42598c57114d 0x2d24455856b04e2 0x1f9440e88a916a6 0x22dc0be8b6096a7))) (q (q (w 0x22d408886dd19c2 0x15ac5a98271052a 0x224c3f288a9103a 0x148e36b852282fb) (w 0x19e240eca4f1091 0x2cf22eec67f0bba 0x12bc5124a4f84ce 0x185c45386e10bd6)) (q (w 0x2054797830d006e 0x22d43968a9f0e5e 0x22ac2598271052a 0x163c2c9856b1152) (w 0x5f42a187e502fa 0x3cbc462417d9126 0x163e3f38ca4861b 0x385a2c9c17d1165)))) (q (q (q (w 0x380455947e585f6 0x289672f87128fcf 0x2cf640d88ab0966 0x1aa25a9c8b5065a) (w 0x9dc0494b3d967a 0x185c59e88df111e 0xddc1cb824f0cf2 0xb745a9864b0d96)) (q (w 0x24e36b85eb0d3e 0x185c51f81691175 0xe5c127825519e6 0x22d45ab864b0d96) (w 0x148a049c6d70126 0x24c01b81698726 0x1942d385a50ad6 0x2cf672488688127))) (q (q (w 0x289441440938126 0x12cc45b8b5d144b 0x2d7e2b588ab16a7 0x6f435481d119d1) (w 0x34143d481731382 0x17ac351851d09c6 0x1bea5b5c4b3010e 0x12cc5b588a707ce)) (q (w 0x301414082f91156 0x121c24a88b5139a 0x2d7c4e6814f006e 0x2af43ee856b10d2) (w 0x24e0328093167a 0x27043ae8a970fb5 0x24c45446fb9332 0x2982049c8930b26))))))))) (q (q (q (q (q (q (q (q (w 0x24c45945938fae 0x1f6e36a8e3e8127 0x7bc0f5824d0381 0x3acc6d8892a8383) (w 0x34f40c388b7116a 0x2e9c67085eb1566 0x1b845a982f901a2 0x22a403285910ad6)) (q (w 0x224c43485431156 0x24ae73686cc8fbb 0x392c6e186d71e4a 0x24c59ecf250dae) (w 0x17ac3514b538d16 0x1725b5c51d16bf 0x2a7c1c187c30f92 0x12cc1df826f0e26))) (q (q (w 0x17648d85771532 0x1af41bb86390efd 0xbf40de4b718d82 0x1dca5cfc2d505b6) (w 0x246c535824900ba 0x17625983bf1832 0xa2416a8d6105b5 0x4dc64f87c294d7)) (q (w 0x17460c891b17ea 0x20644ae800c80bb 0x22ba48dc4470c9a 0x1a2c049831300ba) (w 0x22ac5a988b71152 0x1ada02ec869116a 0x15342a7836713c2 0x24c02e8b538dba)))) (q (q (q (w 0xcf4308405d8d16 0x2fd622486149797 0x195c103849d0ba2 0xf4e22483d2893b) (w 0x32628e85f10191 0xc42d383d31389 0x31aa4e2c0f71e32 0x127624e829101f2)) (q (w 0xdc4e2c3911389 0x294654e8a509803 0xda0acc1590b75 0x303e4a98a9d989a) (w 0x306e2d383910d99 0x832610c28905a5 0x14e41a24c239822 0xac0788a2a9867))) (q (q (w 0x29641584a2b86c2 0x1dd429e832f0882 0xd8252cc0f90506 0x339c02e4c4d8882) (w 0x32635c68b0126 0x12746004c9f9b1e 0x193c1038e38996b 0x1b404e805499a3)) (q (w 0x1545b28aae80db 0x8fc52c409d81f2 0x1b404e82ad19fe 0x296607c82830066) (w 0xdc1a1884d1919 0x3ab25b2c0f9073e 0x33a653e879f1036 0x33de1c580a91399))))) (q (q (q (q (w 0x19ec19781d11809 0x377c2f6884d1592 0x3e4223853d090e 0x25ba564ccf7006e) (w 0x180c5a3867b03a2 0xa0c5648cff0562 0x377c2f683030ba2 0x3e4223853d090e)) (q (w 0x27320e8ccf7006e 0x21345a38611065e 0x111c0e88e451c52 0xc0c2e88283006e) (w 0x1f9a0e8ccf71bbe 0x24c00681d10712 0x22a20e8c5d10d16 0x1f9e02b834b19d2))) (q (q (w 0x1b452c809d1c8a 0x3e418182410066 0x392463581d113f6 0x1a2c049805d0506) (w 0x1ea437d851e80db 0x109c04384b316de 0x27615681db00aa 0x274714805719d1)) (q (w 0x2d8c1a5867b1152 0x28b442684a50ad6 0xdc00e87750686 0x17440368ddf073e) (w 0x27ec07c83030bda 0xa0c7248c6b03a2 0x1b6345809300ba 0x81c29e844114f5)))) (q (q (q (w 0x27ec07c806d157a 0x1a2c04982830482 0x313429e406d80ba 0xd3a04ec0f9082e) (w 0x274141823f0fce 0x15c37b8a7c83a3 0x17ac34b851f0f72 0xd2c33e867b1152)) (q (w 0xd0c243884d04d6 0x3e41cf80371822 0x7446ef809d0ad6 0x31ac0368ab313f6) (w 0x24c02e82831c92 0x27ec04e8abd0d16 0x1a2c049828318d6 0x317c1b0406d80ba))) (q (q (w 0x193401b80f7068e 0x174c1048cd11c72 0x2cf403641d18506 0x1a2c049805d03a2) (w 0x76e156834680db 0xaca11fcf171169 0x1e7c53e8057123e 0x22d4354881b0f9a)) (q (w 0x24c141823f847e 0x392403683030d16 0x1b5c20042ad80ba 0xab615688a88567) (w 0x32ba1a7c7691161 0xd3c431884900c6 0x2e4453e83c1007e 0x1f343cf8991150a)))))) (q (q (q (q (q (w 0x2fec354881b102a 0x22bc11f83051e2e 0x24c14188b50966 0x174724806d0d16) (w 0x1a2c0498b3d055a 0x9e4632405d9152 0x1e7c38984cb04f6 0x17602e88aa80db)) (q (w 0x8fe29e80f10ad1 0x2932156c3870681 0x30cc75d434f9742 0x167c68084f28a3f) (w 0x142c57d80a715ea 0x272c4f682d68d2f 0x158c07c80ad0716 0xbf440c85d3001a))) (q (q (w 0x35aa2b1c28915ea 0x167c70846f79bee 0xa2457d82ff069a 0x1f9e11b83748df7) (w 0xecc48fcc030a79 0x22c24fdc4ef09e2 0x212516c8511c8e 0xe2402a83430242)) (q (w 0x2b607c86fb015a 0x21a44288b851161 0x359255ec87f14b3 0x22c2564c2890712) (w 0xec46ac4b638de6 0x35cc29e44298852 0x32619cc03170b 0xe7412a825d17ea)))) (q (q (q (w 0xb64343828b051a 0x656275819505ae 0x27321cec2fd1859 0x317e4d289ed93da) (w 0x37f24f6c9ed12dd 0x1a245548f0f02f2 0x2aa614082f91a7a 0x319643f89251125)) (q (w 0x247a635c305012d 0x247e27784f11a22 0x13c44fd83f31865 0x1b746704c3389de) (w 0x22a45ab88b499d3 0x1742b18ce916af 0x33f636e880899ef 0x29024a5c28f1295))) (q (q (w 0x1e7c36089f71ad2 0x28fc06187950c4a 0x21fc4538869166a 0x1e7c06188688f2b) (w 0x22bc45a87951052 0x1742f680e919fa 0x32061ccf71152 0x20642d88689013a)) (q (w 0x81c0ed47958506 0x3401b80f900aa 0x167c2d184eb0506 0x16c440c81c10f2a) (w 0x14f2520c0190506 0x3b1440a4d059d26 0x34142b58d158d5a 0x204158834b116a))))) (q (q (q (q (w 0x175401383b7076a 0x1e2c0cf819b1456 0x3a43448a41015e 0x30c14189970606) (w 0x17b467e805d19ee 0x95467f40c3916e 0x1e4c148841716ca 0x13c44fd800d0156)) (q (w 0x2c458b40ab96a2 0xd2c567478b801a 0xddc12a83470d82 0x1e4c14880f9006e) (w 0x167c2d1878b13f7 0x1b7445a80ab0ad6 0x3a42b1894b1632 0x17b40618507132e))) (q (q (w 0x2b2c45840ab80ba 0x30cc2b588b50ac7 0x3a458c839d0dba 0x1742f680c30a0e) (w 0x1bda055c8b70156 0xf1c72140c38dba 0x1d1a1cec8d3118a 0x229c42888690326)) (q (w 0x1bec1ce88af1152 0x30c02e80ab0626 0x2d4420b800c8df7 0xa2440c8af51296) (w 0xdc056800c8e8f 0x1d1c2d1859f0512 0x17414488191296 0x21a413787568e8f)))) (q (q (q (w 0x21fc453883710a2 0x1bec45480c30e8e 0x2d4c5ab40c38156 0x76a061c8b70186) (w 0x34f47878387064a 0x313430841db85f2 0x377c103861719fe 0x229c0068037147e)) (q (w 0x167c2d188b51152 0x2d4c4a588190f2a 0x30e02e80c30506 0x1a0433b825104d5) (w 0x2d4c0618b5684a3 0x340568f428187 0x1744a588190846 0x2d441a040ad8512))) (q (q (w 0xfc40068e110306 0x2b421480af07e6 0xa2457a82f91bea 0x141c2f586a316a6) (w 0x3312056c05d0186 0x41e6b384f1020e 0x11247a1864f18dd 0x27ec45a46fb8ba2)) (q (w 0x21ec4b488908e8f 0xf7402b874710c6 0x3e405084f300aa 0x168c37d800d0522) (w 0x252c083856b0b3e 0x2b4055830916a6 0x30c28385eb0d46 0x298c1a3410780ba))))))) (q (q (q (q (q (q (w 0x12ac226823e8523 0x3341f983f117ba 0x2d4c6b384f109de 0x33628385eb0d46) (w 0x22dc066856b0ac5 0x2ac1848107116a 0x141c2f586a316a6 0x2ae05680c300ba)) (q (w 0xdc02a82ab0521 0x3e404e85a309da 0xa0c344894b001a 0x3c240788290813b) (w 0x29a447a40cd8506 0x12ac5ee83bb1a2a 0x5e4066834b06c2 0x17542b585a3006e))) (q (q (w 0x27461980af116a 0x1a2421483f307e2 0x2ac1418cd5060a 0x141c5a986a3015a) (w 0x2ae06185eb00ba 0x1a8a056c66f1169 0x167c2f682fd032a 0x2ac0328ea70b46)) (q (w 0x33a475340c380ba 0x14a406180ad0156 0x217c41340ad8156 0x22dc45a80c396c2) (w 0x3a62f680e8819b 0x2400583b70525 0x20242f68ea6820f 0x2b406686dd1632)))) (q (q (q (w 0x17405580650ad6 0x265c2758c5e815b 0x168c55980cd8bda 0x17405580650b3e) (w 0x65628588a482f3 0x270419687bb114d 0x8fe41488270f9a 0x17ac11f8ec316b1)) (q (w 0x61c4f684eb0d46 0x3340bc81951a7a 0x168c2cf856b05f2 0x392402e80ab00ca) (w 0x61c4b240cd815a 0x20a43e685b10382 0x22a400c8b61114e 0x5e449b882682f3))) (q (q (w 0xc0c28388b716c2 0x15ac2f6899701d2 0x392402e80ab00ca 0x85a0bcc0cd015a) (w 0x21fc41b885105ca 0x22a445a8893115e 0x70663588b7032b 0xf1c0aa8e2b09a1)) (q (w 0x20a43cf88a91a16 0xc145b0882d0f8a 0x22dc45381950a16 0x6560e085eb0036) (w 0x21420e0caab16c1 0x5e40ca4217835a 0x1740568e49019a 0x2ae05580650ad6))))) (q (q (q (q (w 0x2b613381b903d9 0x2644066cb61116d 0x6562838c2c82f3 0x1b5c0ef84830d39) (w 0x17602e80ab0b42 0xe2c055cc111a95 0xf4a11fc0f70512 0x32149c0310066)) (q (w 0xa4c07b87751e32 0x6660cc888487a7 0x1f72186c30d11a5 0x172c340417d82fa) (w 0x352a214c05d0dc2 0x17b434e842904d2 0x174603805d0dc2 0x11362f6896c8853))) (q (q (w 0x19dc33f82311a95 0x10a432c844d0b96 0x17b402e86e10066 0x7a469a83408853) (w 0x2d2c11582350fce 0xdc2a28d4b04d2 0x33842ac8429073e 0x1b842f683fd0032)) (q (w 0x174370840100ba 0x7a40788a908853 0x95c6aa83490682 0x2ac2226c031006a) (w 0x120e2598a9f0ea2 0x9b40c388ab1152 0x293c6aa844d03d2 0x1b842f683fd0032)))) (q (q (q (w 0x99c018803500ba 0x12ae2e5867e889b 0x7a4275c2351a95 0x11342558d5509db) (w 0x156434e869f05ba 0x1b842f683fd0032 0x99c018803500ba 0x13b4527444d8852)) (q (w 0x33842268c6d1c6a 0x1b842f683fd0032 0x10a4133803100ba 0x7bc0cf8d4a889b) (w 0x10a4133844d0606 0x1b842f683fd0032 0xf4c32c43fd80ba 0x8bc1a044298066))) (q (q (w 0x1a72226c26b044a 0x12ae02e86e10a36 0x22a44558d79114d 0x2184655884689db) (w 0x237c46988c510f2 0x3cfc30c84ec8ac7 0x12a470386390c9a 0x158c370823f006e)) (q (w 0x1742ac83fd0956 0x1d1e184869e8cdf 0x17437084ab0cde 0x8d478444ab87fa) (w 0xd8400e8637184a 0x19be14184690cf2 0x30946a580811211 0x10a401b8b4b0c9a)))))) (q (q (q (q (q (w 0x15643ba844d0cde 0x12ac244828307fa 0x352a040c05d0dc2 0xd841a38d830456) (w 0x12261418e07095a 0x15046a583611b1d 0x196414981d1001a 0xe7c01980f70912)) (q (w 0x1b8425580d10102 0x2caa040c3fd00ba 0xb6c33e81bd109a 0x113401b80b30952) (w 0x1b841448ba7047e 0x34602e85590eea 0x18ec45584b31605 0x352c608826d1162))) (q (q (w 0x1742ac83d301ee 0x3d0445b88a71152 0xfe40e3448980ba 0x2cfc4aa800b006e) (w 0x2fc453081988957 0xf1c3e48bd912ce 0xdc0e383dd1c2a 0xd1413681998a72)) (q (w 0x30943f384ab0682 0x185c60388a71152 0xe7402e86e10cfa 0x9bc202466f8626) (w 0x19bc2548036880b 0x3c5c0cc466f80ba 0x27f41a288a71152 0x8bc226822504da)))) (q (q (q (w 0x1224337826b0462 0x3d0418980d1073a 0x34602e855907fa 0xb6c0ccc17f0379) (w 0xa245d38af50166 0x268c54289848463 0x38543e487d112ce 0x193445388a9078e)) (q (w 0x10a4118839d006e 0x1b843ba80d10c72 0x15641fe8f410626 0xed41fc40d180ba) (w 0xd1c29c81c715ea 0x309425587e7038f 0x156411f8289180e 0x8bc11281c68463))) (q (q (w 0x12a4118867d04d6 0x1b84144823f006e 0x12cc4d041c780ba 0x229c455885110d2) (w 0x183c57c80571152 0x20a44be42318406 0x229c45483c71caa 0xddc3368d4b0462)) (q (w 0x3441cf814d01ee 0x2040e3839d116e 0xff402e85591e82 0x146c33342318626) (w 0xe7c0a182310b9e 0xff47a086e1038e 0x71e068837700ba 0x346c118cb1511a9))))) (q (q (q (q (w 0x5cc0bd82390696 0x173c34d82d719be 0x352c029815f0166 0xdc32685410a8a) (w 0xa245d3823f0ac6 0x18e406883770dc2 0x71c32d86650cc6 0x15641fe8f410102)) (q (w 0x2abc006405380ba 0x151428d80851296 0x50c32c85cf0526 0x198c029839f0066) (w 0x20437080d1038e 0x14e02e85591e82 0xa0c02e8ba703b5 0x36fc64f826a810b))) (q (q (w 0x150460383610cfa 0xa0c05540d183a2 0x6747a240ab81ee 0x146c34d8a7512f6) (w 0x173c2a085451a96 0x1b8401980ab0286 0x8d44bd40ab8506 0x15042a28d4b02f7)) (q (w 0xe7c3ba844d0cfa 0x156437080d10156 0x29d478440ab8506 0x15146a583870406) (w 0xd8414180f7068e 0x2ac25684a9006e 0x14c0428f410102 0x2ae02e86e107fa)))) (q (q (q (w 0xd840068d8f1a95 0x19640e885410f66 0x196c07a803307f6 0xd84156897a81a3) (w 0xe7c3ba85410a8a 0xa0c04280ab01a2 0x1b847a0808100a6 0x14e1fe805d0ab2)) (q (w 0x352a040c0f10fcd 0x216370867f04ca 0x2ae3bf87b30019 0x21437085cb0d39) (w 0x2964454408580ba 0x14a068c87f180e 0xa240df4085810a 0x97c4268b2b0682))) (q (q (w 0x352c0fd82650cfa 0x1c842f141c78dc2 0x38520edcda71182 0x368436741fb8f9a) (w 0x1ab440d8aa703f6 0x94c1a0834b03b6 0x158c05982db034e 0xff43708289174e)) (q (w 0x15643ba80530062 0x7ec6cb41db80ba 0x76c1ce88a71152 0x1dd40e38e6f0156) (w 0xff402e85590626 0x214029803507f6 0x76e55e88a8810b 0xe2445b80d11c15)))))))) (q (q (q (q (q (q (w 0x22ac202886881a3 0x126445488a7078e 0x2141c480d110fe 0x14c1fe805d0dc2) (w 0xb6c61c8348810b 0x2aa068c289174e 0x2d0c1ed80f11c66 0xa3c726423f8c56)) (q (w 0x11b41a08cff0d0e 0x309431b87e708c6 0x19dc1258265047e 0x3e405542ad8cfe) (w 0x150411f8eb90552 0x20433e40ab840e 0x94c12683410692 0x2e9c057881305b6))) (q (q (w 0x2062ac86e10512 0x22a476181fb1051 0x7ee1ce88b7114e 0x1b8415680ab0102) (w 0xff402e85590626 0x15ac029803507f6 0x1bcc79f4081810a 0x218c3c28848847f)) (q (w 0x69c11f88e1118e 0x2e9c057881305b6 0xff402e86e10512 0x1a7405581fb0ad6) (w 0x1b8404084990b92 0xff402e85590626 0x15ac029803507f6 0x2ca43604081810a)))) (q (q (q (w 0x22aa057c34b0157 0x20a43d588a71e5e 0xddc45b88a90d82 0x206042856b0102) (w 0x22a44558f171af1 0x96c068839d114e 0x18e4327825704ba 0x156418986e10102)) (q (w 0x20602983fd00ba 0x3c407c83871e11 0x21614189d30682 0x2141b084ad038d) (w 0x940bd408580ba 0x19e41b08a7b19fe 0xd840d940d188d2 0x33440e885410ba2))) (q (q (w 0x33fc2758f0882f7 0x309412a8283109a 0x21412a817b1c16 0x14c04083fd0dc2) (w 0x1f220d9c05d0ab2 0x229c45489651c9e 0x29ec4a68187116e 0x6cc256866d06c2)) (q (w 0x93c12a80d102f6 0x204029808506ee 0x21602e86e107fa 0x9741a0854106c1) (w 0x204141808504ae 0x1a2c0be805d00a6 0x31e443f405380ba 0x252c00640819156))))) (q (q (q (q (w 0x20a43d58080810b 0x5ee6cd829081a3 0x173a0bec7e70681 0x1b844ee41b38286) (w 0x17402981c78a2e 0x44c25485ce80a7 0x140c57a86971a02 0x36f4688853d0dc2)) (q (w 0x1a22089c58d1afa 0x19b433a8d011bc6 0x247c06585cf0952 0x352c29e88110226) (w 0x1a743508d110bda 0x13c46be86e11b7a 0x1634032858d0a06 0x2b22029c05d00a6))) (q (q (w 0x44e01b80cb85fa 0x258a0e8c3e7198d 0x2cf403241fb860a 0x14e02e80530b22) (w 0x153c31782030a3d 0x1962a683671266 0x21ec4318ca91091 0x2d3a11fc8d5118e)) (q (w 0x3abc4134257804e 0x80c316860e8553 0xe7607b8b84855b 0xf6e46a881d11c1) (w 0x21ec44887f31091 0x308c1a443fd91c2 0x1af2214ccdb080b 0xe1c1a342a98552)))) (q (q (q (w 0x118e56786bc889b 0x582214c0310851 0x46407d411b8236 0x20445440fb8a7a) (w 0x11a62248d6c8103 0x2982236cdff0f71 0x6b4172809118a2 0x29a4458448987ce)) (q (w 0x13ae67680f48957 0x1c3a1ecc3d91035 0x139c2dd80050256 0x292431e8d27097e) (w 0xf9c45788b10bca 0xf6445385d7077a 0x1eac55387c51156 0xcb440d881f0f9a))) (q (q (w 0x151c2588e0b0c2e 0x15242f688b50476 0x2144244887e877b 0x147e41b88ab114e) (w 0x17744ab856b0779 0x194c6758523049e 0xef629f8ded02d2 0x255c36585a7072d)) (q (w 0x22d41ec832c8a47 0x148c31c85491bda 0x41c5c243d9877a 0xe5c36381490a7a) (w 0x148c1ec82b3153a 0x2a72083cb3d077a 0xef408383979c36 0x41c0ef8640820f)))))) (q (q (q (q (w 0x77e28a8c34820f 0x1852083ce4b020d 0x33ca1dec18919da 0x148c12a824f0322) (w 0x37b432586cb1c96 0x2c4c0838a0d0b22 0x1b2c50685a71c96 0x41e59e81070c96)) (q (w 0x6460c483bd0c21 0x27621decc87006d 0x3d435143d98a22 0x346428a83051202) (w 0x20ba07ac07b060a 0x148e1378a610326 0x39ea2b1c11f02c1 0x111c3d7853d0ba2))) (q (q (w 0x204a2e4c5a50caa 0x6e416c82d3051a 0x16942d386c5006e 0xb661448210851b) (w 0xd1a083c6d7020d 0xa0c74c835f044e 0x23c430c88f68c6f 0x1966258867a8c9b)) (q (w 0x196e2a481071d69 0x19ea212c4250d19 0x199613481ef046a 0x792333ca1f0d19) (w 0xbdc16a466d91fe 0x1844112867a8cdf 0x14d45a184b10ceb 0x4c2a58dd10a8e)))) (q (q (w 0x16942c8864b020e 0x25742e4467f8cb6 0x30022e4c655088e 0x1a2e24e85c90a92) (w 0x192c2e489530da1 0x22d22e4c65b0cfe 0x1a5e32d867f0ce6 0x10431682690cf5)) (w 0x362c53d1ba2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,218257487577106),(9,16644907227),(14,8670956115124821647541),(16,959373384130699413),(17,224855228514332),(23,222656339492894),(30,1008898684031033397),(32,1008921229322182856),(33,1270064574820999191),(39,8191322751511597170843),(40,15167840403),(41,16711901396),(46,136904231837908),(47,382843905034723349),(48,93091900048575592447320089),(50,9335110971468977520827),(51,1531270608053510173),(53,1153058408100200601),(54,1896233701886017591),(57,959373384130732181),(59,9335119955575937843353),(64,12618536833298038194270),(65,128108004597946),(66,129205636915346),(73,8265127751002246037624),(74,12617996332616565317663),(75,1121523864993988761),(77,1030031402612367521627907743794),(78,319901816883294923960105295329302865682584),(79,873798943896707223),(85,4686036004055584063548),(86,8560118013149727498376),(87,6973441285741611827262),(95,207263646646292),(97,6863008549516704981086),(98,102761830983068566870712357),(100,136902687924377),(101,1121499123834806441),(102,1720514708115996766),(104,14131169830847533269077),(112,27505866598602031528951835),(114,968391031027835033),(116,136903627448473),(117,589330793994154389098380648603),(122,1121516718034165913),(125,8191340770858446119098),(131,140204444442837),(133,1540282755446284355),(136,1144037462735388731),(137,9187406393047214530718),(141,8264970106871064305822),(142,8670771448846790983843),(151,812117682868901088191500763144),(157,15384967394231975297060),(158,126940679326662691903455254),(172,1585320401456832537),(173,7748752016769568874139810678407192),(177,554662427010529426012456075414),(180,140204444147887),(182,129206173687981),(184,15975105570906134839331),(187,55617340021346421800476822),(188,1860126296564482142),(189,66195846807381092649484442),(190,623993415665248845435701117084),(194,7932973754488771240105),(196,13624737989),(199,208915598319661),(200,1071985917353828522),(202,1121514518205628585),(203,22971509232241996432949276),(204,124806248071335),(217,77379554490087314971680927),(218,70124486727690471777525896),(224,1400721750908461150),(227,16711950537),(232,3468379744109853073461),(236,8597038522895112151190),(237,8634031089684711800959),(238,1153061704890245278),(239,1153058408100077721),(241,139104932405401),(242,138554169565240),(243,77379960363497330633670832),(249,1022571721894742166133526904891),(252,1342130966160039973),(253,1148554809278111897),(255,9482675895416372175011),(258,1711506411228061782),(261,195728774242340),(264,8228234262303594733746),(267,11274739751),(269,4575098806944158621737),(270,83566709366837),(280,76774685706865584528228478),(286,91889283015429224472543240),(287,628937620404921124780940181586),(288,1058448728917385385),(289,196819963682851),(296,9445795942808658739368),(299,138552223965364),(326,5213210684964209924185991016685720),(328,846779546229661850),(329,8670969634170376511647),(333,36573142359167619555549221),(337,7158138430403755819156),(338,1720444882751307807),(339,140204713124055),(340,1134976932468473916),(342,1071985919098577069),(345,140204444131497),(352,8388976681),(356,26297162171443134266155033),(360,824258248618221716),(364,8228234262303594733751),(371,13208724541872591487086),(372,100063678767129),(377,13135613063733839306780),(390,103372455690937024538984535),(396,16980287578),(402,116558635663509),(403,777464126407284140666438107162),(406,25503285373),(422,7932955736791659724953),(423,382851051860410393),(429,2804179850670448672796),(430,4575134837390646280220),(432,112162871140533),(435,139101912670395),(437,139101912670389),(439,138551150198964),(440,8707921672961711882405),(451,11476992165),(459,9445881504054619070638),(460,139650796044470),(461,1121514519010992287),(462,70730351788226114873680031),(469,58487999441024156863161994154395009049),(478,9408897943913578741918),(479,69824827506767),(481,1531270608053706825),(482,195721458982985),(489,76170997605355808047456415),(491,1697959326180679788),(492,1121513418693976233),(493,102768066577119802993655861),(495,1540278906216013846),(497,12618144951404268740681),(498,69825297244233),(510,767599599042507517036168462398),(512,140754199945385),(514,70729171052474814881349786),(516,1148547112764137679),(517,963872586918969395),(519,138552223965370),(521,999917328803635350),(523,71032767724088454567911571),(525,8781713157804248031390),(527,129207784456373),(528,66195846807381092850811042),(529,9187478466035623321762),(530,138550948823161),(532,70729318639943150436868250),(539,32342123319906909152313362),(540,1486240109874995269),(545,1148548761762848943),(550,6936818042712920203418),(553,1071985916481134748),(556,12617996332615961337881),(558,208915598368813),(559,999917328266616985),(561,572025879535534140),(564,71032583243123724316295314),(566,524942193923226597285644402834),(570,210015244394575),(571,196819964059721),(577,524940983927085953178378059812),(580,3210062261838185570329),(590,1148547112294113455),(591,196821104910415),(592,1049460773398061206),(597,128651249614908),(610,1720444882952609823),(612,9445881505703953645750),(623,93694961127440391994794022),(628,115465033918148490453106719),(629,1049463522445557957),(630,963886881912504428),(655,7896107283539995852850),(657,65289852887448139636056105),(667,140204712616111),(669,71032767728592055201939643),(684,16980385979),(687,138553499271380),(689,15033704606),(698,12618009843415447625798),(705,210015244476495),(707,210015244443727),(709,29017724957496355705962526),(711,77078356124919825818149039),(713,228703116648489),(725,1860034480564559927),(726,1144037465621479638),(728,15772065955),(740,1148538315798544571),(750,77380034150473625606095024),(756,1612358492768223270),(763,126038486647562444502089769),(791,139104127639708),(795,7527113854721228750996),(800,1153058409375523029),(801,114852638899395477320933406),(806,1135043461243666541),(812,589330793883496443754443243696),(813,140203437809877),(816,140203370725566),(818,71939646493170526301003912),(819,8389599339),(821,240189082819686931253246222375),(822,1135035761173102713),(823,7010587006259187359894),(824,1711506408946368571),(825,140204713009374),(826,71939794188746696544567469),(831,1148540515224559816),(834,28991701042),(837,1148547112294326459),(841,544985588395606036),(843,1148538315798544508),(858,1153061705091604638),(866,323987864087183291409150186222543908970650),(882,213859441066002),(883,8560226109437932273733),(884,216058464321554),(885,216059135492124),(886,220457182003228),(887,9335110958272690364570),(888,27985420396),(890,46734747664420),(891,1153060608600137915),(892,3547433),(893,8670974137771346124987),(895,3252489),(896,213310356422684),(897,8560302670631597842585),(898,217708402933788),(899,220457316237342),(900,206720266993785),(901,213860246470686),(902,3416427),(903,217708537167902),(904,28454830130),(905,28253503538),(906,815249400968618132),(907,9335115480016675889339),(908,209465488687166),(910,3186967),(911,3252503),(913,3514649),(914,14351828114618972332050),(915,3219739),(916,91889283015430323984187400),(918,28723265586),(919,3514711),(920,986394981894955163),(921,1153060608599883932),(922,3514715),(923,102765631471777043825991762),(924,103371053738387420599713874),(925,1030031402612367521627907743797),(926,23576045938032805247467550),(927,24785045562638677458583560),(929,3481897),(930,66525151559718),(931,77380439978820155726954648),(932,113812272791734),(937,3416373),(938,3449141),(941,3547445),(942,27985068082),(944,3449143),(947,3547447),(948,1720444883825336407),(949,3383611),(950,3416379),(951,819742003801809045),(952,855787295844220955),(953,2877975834164675854366),(955,195720317870121),(956,3383643),(958,3187015),(959,1071985916682657955),(960,3252551),(961,98966449619093),(964,3481929),(965,534855084150499426909029597330),(966,3219787),(967,3318091),(969,76170997591842810142089363),(971,3416411),(972,3219821),(974,66526158405705),(975,3449173),(977,196819762470959),(978,7969822188495894118536),(979,188572754493472),(981,3449175),(986,13020618931),(988,6789217068525479542932),(990,1153060607123497141),(994,3514721),(995,11363757331797856657449),(997,66527701671977),(998,3449189),(999,140204444549336),(1002,66527835914278),(1004,572023680512303195),(1005,140204712878261),(1008,3383659),(1009,65289410679062857581273236),(1010,7010587002960048496790),(1012,999917878961954975),(1013,102266662002809),(1014,187473980727337),(1015,3187055),(1016,124257834541218),(1018,554662427526912150489925845128),(1019,28412966809694825110355993),(1020,118761551593629),(1021,76170591758970140204040388),(1022,71032361864182091096711346),(1023,8043600154838470156311),(1024,846777347407642772),(1027,68727597793336),(1035,208915598368821),(1036,15772180658),(1040,562982392772861988),(1041,855785096552456355),(1042,1153061708312797359),(1045,3137899),(1048,616558824954601489610138919048),(1058,6678523090535762395284),(1062,1941693),(1102,136351656124469),(1103,1013430327111753926),(1121,954863187835650087),(1134,8707921672961711906989),(1138,1878051078231515189),(1139,7748821409414953153042148969898012),(1143,1144037465285902431),(1148,15704498297),(1150,98964167139383),(1151,100067638714425),(1153,972895730301067417),(1154,1071986469458452675),(1155,544985588529823794),(1156,855786745685713044),(1157,12765570287405265018909),(1158,215509513912350),(1159,6368941558291520307449680810426386),(1160,2877989343313283760146),(1161,1008922878186094661),(1162,1720444884026351671),(1163,27716862022),(1164,2988723862498156331038),(1165,8670956116773887688850),(1166,2809977),(1168,3383607),(1169,140754602614959),(1170,11437553315291949621270),(1171,9298118382137107718297),(1172,139102516650165),(1173,9445881505703886545070),(1174,1062978719374139562),(1175,2878034374362090684444),(1176,8781708649255677542556),(1177,16980336812),(1178,3468379745757912539161),(1179,27986460906),(1180,140202699612334),(1181,11437260579666835947561),(1182,93694961032856553415655449),(1183,3481957),(1184,112712626946228),(1185,855786745484255386),(1186,71637488735172821102379162),(1187,3481959),(1188,33248042862826588555591721),(1189,15772115107),(1191,140204713033950),(1192,140204712902863),(1193,140201558532283),(1195,140204444598494),(1196,1153061707239186583),(1197,1630371791967707210),(1198,1071985917487964323),(1199,1121518367436087446),(1200,16980385973),(1202,195718774595620),(1203,3383655),(1205,6288071918720998415729576739536946),(1206,136904768757976),(1207,1121496924677259414),(1208,15772082339),(1209,968391031363518614),(1210,572017632124485682),(1211,3137879),(1212,1612476688926130255),(1214,210022425419838),(1215,1121523865061089461),(1216,23018913830),(1217,8120729636),(1219,196819963994185),(1220,1148538315932745878),(1221,9445872475962764271764),(1222,139650191056955),(1223,14094897809208430542879),(1224,3383679),(1225,3137913),(1226,3984766966688788135977),(1227,1121523865061073065),(1228,3416405),(1229,66526158405700),(1230,1153061707239121071),(1231,2924885),(1233,3514709),(1234,824258248953872534),(1235,25703686200),(1236,8634080632029593223327),(1237,16980287660),(1238,27918278712),(1239,986406529182982294),(1240,1148554809278390422),(1241,1148541614467752086),(1242,216059739791394),(1243,1720444883154198590),(1244,1891580569482674205),(1245,1153058408234655928),(1246,1121523864994226360),(1247,27985420348),(1248,3416445),(1249,3121529),(1250,77078319217912082282799263),(1251,68727597400120),(1252,124830888998110492875997308),(1253,1058466323385409690),(1254,1121500773102297238),(1255,28521840678),(1256,12618144956902162472982),(1257,855787295844245658),(1258,210015244378174),(1259,1144036913717887150),(1261,3449209),(1263,38387453335714659312222246),(1264,16980484252),(1265,3416421),(1266,544987237797404694),(1267,1013430327178879126),(1268,572023680512278584),(1269,1153058408301519029),(1270,9187406390848056967318),(1271,1148521271623344282),(1272,3121493),(1273,6936804533557734817865),(1274,15168192699),(1275,210015244501071),(1276,113263121064133),(1278,71939794188723605458084010),(1279,1558298803491758106),(1280,11585118262331840045082),(1281,60480387858500),(1282,3383639),(1283,77380034150447231890366558),(1284,4685909891720340381758),(1285,2924855),(1286,140204444573918),(1287,195721458720809),(1288,572025879535648830),(1289,25692551669657285546983442),(1290,1153058409375244441),(1291,1153058408905482393),(1292,1720475121737383995),(1293,3448953),(1294,69827109306430),(1296,1062978719373877406),(1297,544982289659494420),(1298,210568691204155),(1299,207270425559165),(1300,968391031162069145),(1302,1053934680305025079),(1303,130307833209004),(1304,119860593516738),(1305,819753549076562071),(1306,140754468643004),(1307,59379332825161),(1308,8389599340),(1309,227054654545973),(1310,16912318532),(1313,207263646760980),(1314,25502392427),(1315,27985420395),(1316,1540282755446358089),(1317,195720318197833),(1318,1531270608053510169),(1320,15704973459),(1321,896368328881499156793367478314),(1322,7969853728537095381128),(1323,12617964804669589348377),(1325,13624697010),(1326,15385413319322950934635),(1327,3136320333084090449948),(1328,196817279442985),(1330,1121499673590669476),(1331,1148549310444986551),(1332,68726657941564),(1333,75262642876032423065501846),(1334,68726724984868),(1335,196821105074246),(1336,128655881027746),(1337,140204713017532),(1339,544983389372350514),(1340,8121057316),(1342,186922815889428),(1343,981901272838471763),(1344,66526158331940),(1345,11946729635),(1346,186922815889476),(1347,186923084324937),(1348,38386752472045791952150553),(1349,12617996332616565317657),(1350,23892697124),(1351,8670987641972017627331),(1353,128106796474565),(1354,195717633581097),(1355,25502916733),(1356,51682885673033),(1357,3468379744108913549337),(1359,27716632626),(1360,2576106206328102907657102144454681),(1361,196819963797539),(1362,65289927183393321821347976),(1363,3449191),(1364,75263565325826099697221784),(1365,3137847),(1366,60478642864166),(1368,93095110340545198871167012),(1369,1121525512113922216),(1370,6198790603742216781847),(1371,1153058408234393753),(1372,72241988714110318246510746),(1373,195720317935657),(1375,208915598368797),(1376,614082641722238621718240624804),(1377,959370086870974611),(1378,9335020892327054221465),(1379,9187446923243293974664),(1380,842274297670394025),(1381,69827377848414),(1382,572025879535648862),(1384,65289853400927223680278664),(1385,1540314091997552710),(1386,140203504943294),(1387,23892107332),(1388,63145226128560052625094479424172425246),(1389,15168102581),(1390,633863686202418377200188596249),(1391,2877899259225504448536),(1392,25703596102),(1393,495447641896403014),(1394,495447641896427593),(1395,8121073734),(1396,75263712913305982071062686),(1397,71335294344902343807885467),(1398,1585320401457094685),(1399,24026931270),(1400,9445881515050809278647),(1401,188574767890526),(1402,15168135351),(1403,24026341446),(1404,1058470717337813140),(1405,1121518367435841689),(1406,23576045938027306682605586),(1407,423386199232135218),(1408,77077839544019371282784442),(1409,495443793270087730),(1410,999917328065355935),(1411,9445881501855595847854),(1412,9445881501855595815086),(1413,1148548761561784510),(1414,8191327264457543295155),(1415,102266796671027),(1416,1139515171880214698),(1421,210015244607582),(1422,186930399240277),(1423,1720444883825336411),(1424,140202699579566),(1425,13422469189),(1426,138553499222189),(1427,140754602647727),(1430,51682885525554),(1431,71335294344894647226482863),(1432,93091900048575593386844185),(1433,1720444883153936415),(1434,1720444883153903647),(1435,11437481256048577101871),(1436,208915598319645),(1437,1153061707440644286),(1439,1067481766225600674),(1440,9335110951675620638893),(1441,15906726044),(1442,67103352950425747769720981),(1443,106663500767381),(1444,140204444295321),(1446,1153049062922641584),(1450,1720444882952609847),(1453,58639691468378040452792471),(1454,1720475121737252923),(1455,136903694819512),(1456,1720477324451766366),(1457,128651384045606),(1459,71939757146614470708412578),(1460,1071985919098699932),(1461,136902688047257),(1462,1878217104353017890),(1463,1540282755446382614),(1464,14094370921041806483550),(1465,12617996332615760011289),(1466,8560293671679284551816),(1467,7969961830873486770324),(1468,8781713157803979694253),(1469,11437260581316170539046),(1470,7969961822627082551445),(1471,351307712057147422),(1472,98967321780281),(1473,1540282755714834454),(1474,8634076146023695663258),(1475,1765480878152605755),(1476,572007186294095922),(1477,8120844338),(1478,136343267483689),(1479,8265123247402617921620),(1480,186922681647181),(1481,229253677801525),(1482,2804103275731411501080),(1483,153387106943006),(1484,1153058409375260825),(1485,1270046982970499095),(1486,69292946097133422404474395762075336722),(1487,75262642858015275777015958),(1488,22884794418),(1489,846779545692692634),(1490,140754200231993),(1491,1153058408905498777),(1492,1153058408100192409),(1493,1540282755446382662),(1494,1153058408301518872),(1495,12986944728734103691285),(1496,67707815720608279433494664),(1497,1022421581367271574),(1498,38386272807148185243189276),(1499,1008921229187940551),(1500,1013431976378949785),(1501,1008926177527169213),(1502,27506124907062259125338139),(1503,91817341993016),(1504,1585320401457225801),(1505,2877989335616702365714),(1506,229254281846834),(1507,999917878961954969),(1508,999917329071923353),(1509,71939794188730202729177243),(1510,218259165700130),(1511,119855291048031),(1512,1153060608600088764),(1513,2988723862498156314652),(1514,1071986469458256035),(1515,213860716535842),(1517,421968579764885573702909716409178833223698),(1519,123710025162926),(1520,1013427027570106562),(1521,7859186777094219923618),(1522,1153058408234410137),(1523,1144031967324389459),(1524,119855291031639),(1525,119861129764959),(1526,229256563482677),(1527,25302106220),(1529,1558297154224300058),(1530,8781708649257691013290),(1531,8228220752604895420566),(1532,155585995964444),(1533,563009332888379442),(1534,1765463285496799278),(1535,1540282755445907475),(1537,100065961246871),(1538,1121500773102297254),(1540,229253677752355),(1541,846835010684043062270151082008),(1542,1148521271623344298),(1543,9445881504054619103406),(1544,855786745484386458),(1545,846779546229620893),(1546,20871528498),(1547,12618009843415246102553),(1548,14130777986340179599445),(1549,1153061707037761695),(1550,1531273906789720089),(1551,3210053249690054672402),(1552,855786745887121574),(1554,138554371817629),(1555,7859159753297432559769),(1556,123160268906652),(1557,3136257265096450080786),(1559,1139541563380875466),(1560,67707815720607179921850504),(1562,1153058408301404313),(1563,1153058408234295449),(1564,117658147291287),(1565,8265109707462920052887),(1566,140204712927439),(1567,1004406083547381919),(1568,1062978719843836079),(1569,115463853326510728799469615),(1570,68727597793340),(1571,999917328266371222),(1572,14021056788617881100317),(1573,12617964804669790674969),(1575,67103389843930940840624278),(1576,13245014476742516326422),(1577,8389599292),(1578,12684599417),(1579,423386199232159794),(1580,93696436745360302324047897),(1581,25502392397),(1582,115463853326510728799469599),(1584,9187527989137574887576),(1585,103366736655276494440292377),(1586,11437819095294694326294),(1587,9297996782744386895935),(1588,11437801014920722399254),(1589,1121523864993964185),(1590,1144045709810909342),(1592,196819964125263),(1593,8670825501388973662362),(1594,186923084324884),(1595,1153061708313141455),(1597,229253879095315),(1598,27985420365),(1599,102766516906484831129059382),(1600,1148548761762881719),(1601,1058458075168858268),(1602,210015244001311),(1603,1148547112294277310),(1604,8080633275471568978074),(1605,1013428126947401881),(1606,1062978719844098255),(1607,1540284404982276118),(1608,140204712902846),(1609,1720444882751512638),(1610,1153061708312830135),(1611,213307940339721),(1612,1540300897656692758),(1613,195717969240100),(1614,210015244607550),(1616,1540284404982276166),(1617,1540284404982276169),(1618,140204712640687),(1619,7932955736791659724959),(1620,3136315827835799674905),(1622,1387139475112747028),(1623,107598382784731776127565842),(1624,2804202359321729925138),(1625,842270998262923327),(1626,9408974513905283481787),(1627,75262569062031781549850772),(1628,8043627195683594125458),(1629,102266259726501),(1630,64382716206256697879199880),(1631,1720444884026613847),(1632,130305551278274),(1633,104466155389085),(1634,968380583385440407),(1635,3468379744109651746869),(1636,871539107576350050454855843870),(1637,24026603558),(1638,572023679639838805),(1639,7859159754946901352601),(1641,3137883),(1643,7896161336631933894708),(1644,106665178718370),(1645,13020651699),(1646,105015575634082),(1647,6789226075724734283926),(1648,140754199961769),(1649,12148170806),(1650,70125667494973017951903880),(1651,15168135349),(1652,139104932520105),(1655,124808261599429),(1656,1860038328989663305),(1657,5192886189328821805438692761141418),(1658,1616862092597141591),(1660,229256563433501),(1661,93091900062088041737895956),(1664,124808395817159),(1665,1585320401456848921),(1667,12618144951404268347417),(1668,7010605019007691284634),(1670,66526292648004),(1671,115465033918152339079446559),(1672,13624737991),(1673,70124486750212318741995656),(1675,828761849184362533),(1678,878300893853974677),(1679,14227677253),(1680,828761848244838421),(1681,210030746918959),(1682,23019012146),(1684,11437233557519181594646),(1686,7859159751647963676825),(1687,8781713157805590405283),(1692,7859128224800700661913),(1693,210015244525647),(1694,64079857665652720261169304),(1695,810737553594581141),(1696,968374537346662553),(1697,38386973864500974376697878),(1698,1148520721666203814),(1699,229254013558852),(1700,1585336894333083728),(1702,11437553315291949621286),(1703,229253677801527),(1704,7859114700806605160595),(1705,8560262141533687939208),(1707,140201558532279),(1708,70125667485961969869537416),(1709,1153061708111470767),(1710,1153061708111790287),(1711,1153061708111732943),(1713,1135011022027194517),(1718,8191340768108593004690),(1719,860289795624386711),(1722,103372455699944223793725522),(1723,59379467067465),(1725,196821104582697),(1726,1121520017173307590),(1727,196825937076331),(1728,97318457401512),(1730,9371954898027645567028),(1731,11437553315291882373142),(1733,968380583385489559),(1734,7969952814328316182679),(1736,140754602934479),(1737,1053941277374930996),(1738,999917878962151625),(1740,963877533245440151),(1742,119860459299015),(1743,9445872505651323117724),(1744,1144042962440544340),(1745,860289794953273506),(1746,71939794188730202729169068),(1749,25703596070),(1750,15101239468),(1751,1144042960293060660),(1753,9335124487216131555484),(1756,138551150198949),(1757,623986161962743694821850030228),(1758,136904298913993),(1763,7932955736241568293017),(1764,103915929772194),(1765,76170185786467736184307865),(1767,6936804533563641110676),(1768,14698586284),(1769,1139541563380678826),(1770,13135468919956313620525),(1772,3136320334184340316190),(1773,4021732515179359797276),(1774,1121524414011711682),(1775,16040943774),(1776,7822257256847622438975),(1778,5172603773074307055040228966580370),(1779,139102516650171),(1780,539799590273130441112164728978),(1781,140754468642997),(1782,140204444393673),(1783,100065759666233),(1784,1121513418693992617),(1785,1121518367436087494),(1786,136901614297225),(1788,423386199433486386),(1789,8707921676260649328809),(1793,878301993499820183),(1798,113949228451416152755028004),(1799,927846539149631662),(1800,113262516986039),(1801,9408668240539762811033),(1803,7010591510958125162646),(1804,7969952814327376576658),(1805,1148531167496429742),(1806,7010587004609718722710),(1807,999917329072120009),(1808,4827755765672994872631162500858019),(1810,140204712829109),(1814,1531343734435389508),(1815,140754468380845),(1816,1765453939111059511),(1819,842270998262964375),(1822,13422485575),(1824,9372081019710214209631),(1829,140754602909903),(1831,227064855650366),(1832,27986313341),(1833,46734747705394),(1835,959377234703327385),(1837,1720477324451766382),(1838,99517749035165),(1839,12214296627),(1840,16913350777),(1842,1603350194001715241),(1843,13423386818),(1844,206720401080441),(1845,206724830511256),(1848,195721459048525),(1849,71939277558298949392384158),(1850,136351657132089),(1851,46734747664434),(1853,986394983572717723),(1855,114852565040342343702970396),(1856,6936791021115222990996),(1858,968380584794800279),(1859,959373385405841557),(1860,557140120994469054656531415198),(1861,828762948898160788),(1863,13020602547),(1867,8707921659766834151599),(1868,918837140468826260),(1869,4827797864399965168033296104538263),(1870,8670969634170376544442),(1874,1058466322579832990),(1885,8707921672961711890605),(1886,1071985918628880557),(1887,102266662002749),(1888,945894393560710356611623010332),(1889,210022425419870),(1891,207273646350430),(1893,14316384837781590286364),(1895,1058459173740961950),(1896,1062978718233108643),(1897,1720498217320177774),(1903,6936804533563976687785),(1904,77077728922105571733528732),(1906,9408902456310104449197),(1909,1148549312391266462),(1910,1062978719843958959),(1911,614073272288864169763793993876),(1912,226511610380409),(1913,103370537094387093325103158),(1915,106663500800151),(1916,1004404983699857529),(1918,122608969900226),(1919,7010587004609114611861),(1922,208919693000829),(1924,616558219569349973360910762130),(1926,1058463023441027221),(1930,58639691477385239707533461),(1931,15704498285),(1932,1058450378587398298),(1933,103371053684334329466601526),(1936,128651384266846),(1937,11946778787),(1938,140204444180655),(1939,1153051261945897136),(1941,100066833408057),(1943,1540282755446382665),(1944,103371791617164172420005982),(1945,71938096854073946102120617),(1947,954862088324022309),(1953,122610245099694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152c2a38b430cb1 0x192c33f86d1049e 0x41c00980370cb6 0x1a5c2e487ea8cb3) (w 0x1d465d88448d2f 0x3ec006861116ce 0x19645ea8035088e 0x19fc2a58dd11686)) (q (w 0x1a5c2e4865b0c96 0x8b44968be281f7 0x12c433d8225045e 0x37442a38b4317aa) (w 0x1a5c07d80330a96 0x196c083864b0026 0x3ee08388b30a7e 0x8964518a3b10f1))) (q (q (w 0x2e122e4c4570b71 0x22d232cc48b0766 0x23fc434889319f6 0x35b233fc753161e) (w 0x339234bc033088e 0x99c79946c7802a 0xbec00a80ac8d9f 0x32f400a830a8de7)) (q (w 0xa2c16d40d781ae 0x39aa0ddc3930376 0x1a3a185c937100a 0x103433d43d787ae) (w 0x1d5e1c886d08e43 0x3b8232cc6590a79 0x14d40b647759686 0x169401b865b1ba2)))) (q (q (q (w 0x15c33f45a78b4e 0x2dc7348055100a 0x205c43e467f9166 0x2484162888f10ca) (w 0x2c3c40288031382 0x228441088f68f0b 0xb743c2868f10ee 0x1bc6a887e3010e)) (q (w 0x363233fc67f0a26 0x13ec27784f1081a 0x61c33f81a2881b 0x2b0a0d1c36f0472) (w 0x27042ed8187152e 0x22cc347880513c6 0x372c1dd88b505ba 0x1d402a80b71cae))) (q (q (w 0x1b441bb840d0346 0x1a1c29c867b001a 0x5b40fe82651442 0x2d0c0b087751d7a) (w 0x1274221854b1ba2 0x151c32585490062 0x41c07d80130cb6 0x111c33a41a38b4e)) (q (w 0x152c5a18037094e 0x4c0d1864b1ba2 0x7f632d810701f6 0x1be289806f01ad) (w 0x1bc45a8a271cd1 0x1b440a183951ade 0x1a2c0fe800d1166 0x169c08380fb0a92))))) (q (q (q (q (w 0x2d0c5ea8ebd0346 0x374432d864b0a96 0x1540a686d080df 0x34075828700ea) (w 0x169c2a3806f03fa 0x152c5a18bd51d7a 0x14fc6e8865b0c96 0x1be5d588aa80ab)) (q (w 0x14a06bc0551151 0x281403740eb80aa 0x6e46f2406f9006 0xc3410240fb8512) (w 0x27045028f31148e 0x3ec38488051006 0x1684329866d14a2 0x22cc02a85370ad6))) (q (q (w 0x17741278ca481f7 0x4c32985a50daa 0x15407d8093084a 0x199c46940fb8b42) (w 0x1543ed88d1119e 0x29146ba410781f6 0x200c4e08a051e62 0x15ac259868d100a)) (q (w 0x3ec02a87db0b42 0x22cc2d088ab020e 0x22cc29b8e6081f7 0x224c51d8868820f) (w 0x22a425988030287 0x1a4402a81070fb6 0x1b543ed882511fe 0x15408380930ca6)))) (q (q (q (w 0x3c1411241a38b42 0x7f640288031382 0x23fc379828d1049 0x7f4384869105ba) (w 0x4c32988a90966 0x1684083809301f6 0x211a07dc0550346 0x307c16a808f05ee)) (q (w 0x228c4e4827d0726 0x11413680870476 0x4ac05e8ade83fb 0x16ec4dc8a7d040b) (w 0x8ec3ae88af03fa 0x2dbc1f589990966 0x276c0378a050f8a 0x1a344028803101a))) (q (q (w 0x15ac0d180fb1152 0x168402a81070126 0x15402985a11156 0x2dbc10285ba81f7) (w 0x68e32b858e820f 0x224c45585ab10fd 0x2e020fec68d1006 0x3ea112c2dd1c2e)) (q (w 0x353c43f41a38346 0x7f60fe88a8851b 0x26e41f5810714f9 0x1bc4cc8a050f8a) (w 0x2014401880d13b6 0x1a3445a88af1156 0x15ac04981a301ae 0x168407d849d0476)))))) (q (q (q (q (q (w 0x11cc102406f80aa 0x2eac5b785b90b76 0x28143e289b914fa 0x200c40689db1332) (w 0x1bc49c40fb900a 0x1bc329894e80df 0x2562bc8094820f 0xe3c03786530da1)) (q (w 0x194c22181fc8347 0x1bc0d184db00aa 0x1c3c60f8574840b 0x9e43d5806d012a) (w 0x29145fd881b04f6 0x23dc47884b30c9a 0x12743298443111a 0x814475809311a2))) (q (q (w 0x1bc02a84db020e 0x11a400640938476 0x41c73040958062 0x37bc72f8c68840b) (w 0x10420980870142 0x288474b867b012a 0x224c45a86a90c2e 0x20c1278031006a)) (q (w 0x24c4558b0b06ee 0x41c10286570886 0x20144e0806f0346 0x22cc34688031242) (w 0x288a020c05500a6 0x28c3374093878e 0x254401b40958502 0x68e36a8c1b020f)))) (q (q (q (w 0x68a102c7db11fd 0x29da0d1c04100de 0x35c10287db161e 0x68e45988ab0346) (w 0x386a102c2270419 0x1bc648827b92a2 0x39840d1c1a30082 0x1ac45e5430d9166)) (q (w 0x1b2401b84470a7a 0x1bc02087570da2 0x1acc20b806486df 0x3dc78c86f7001a) (w 0x19544a980370526 0x196020806f06de 0xc321b7c2030c21 0x1041de406580ca))) (q (q (w 0x194037830d07a6 0x3e448d406592a6 0x111c204853d0d0e 0x196186806f00ca) (w 0x2e2a1dec06f0ce5 0xf4e43f889304ee 0x1940fe44098966 0x386c56a440d80aa)) (q (w 0x1bc020830d081a 0x3bc5a18da4881b 0x15434b853d164a 0x321c077c4470caa) (w 0xc3403781a3081a 0x3242032c8b300ca 0x19644c441a380de 0x3982186c14d0292))))) (q (q (q (q (w 0x10401b830d0346 0x311a0d1c06500de 0xef40d1440d814a 0x107c30b8670877b) (w 0x2be474e8da30c1e 0x297a20bc149029a 0x397c3ae86250c46 0x59c4e088b50d52)) (q (w 0x40c06b8b25082e 0x14f422085690246 0x39a40a488051382 0x26241fb840d00aa) (w 0x2b540a689c51d3a 0x10401b81a3077a 0x2714449806500de 0xef402080370346))) (q (q (w 0x39a4405894715de 0x26241ee83f7081a 0x271456a8e9d029a 0x1040328037077a) (w 0x2b5206bc1a300de 0xdc0d180d7072a 0x2542020c04100de 0x398406bc04100de)) (q (w 0x345a1892c8207 0x257407880f9067a 0x195422389cb190e 0x3e602080650206) (w 0x2c2c06b80ef1cc1 0x1bc03280411602 0x1392020c8b301f2 0x305449e40658e5e)))) (q (q (q (w 0x3974784406f9156 0x106075804081af 0xe3c36640ef8db6 0x3e607780410b22) (w 0x40e01a8af10885 0x3e602a80f903f9 0x22ca0d1c99d1675 0x3bc08181a301f2)) (q (w 0x10207cc0410b22 0xbc441b41038a86 0xe3436642f190a2 0x3bc07c8c0e877b) (w 0x22a420480ef1c96 0x3bc1cb88ab00aa 0xc3401b440981f2 0x1042c884091676))) (q (q (w 0x3bc72580ef01f2 0x40c65a40f99166 0x14f42808d108207 0x5340a489e71312) (w 0x164459d81a3006e 0x356c1cb41a38082 0x15408181a303fa 0x3bc6ae80f901de)) (q (w 0x22cc07c80410b22 0x15645b804181d6 0x1e92075c4bb18c5 0x3be03e83050a2a) (w 0x2e40cd81b703d5 0xfcc6ac40b9801a 0x66c0da80370172 0x12cc46b40b98016))))))) (q (q (q (q (q (q (w 0x11bc2b040f9896a 0x16bc02085b48207 0x6d634383b88347 0x46a186c14f0345) (w 0x78416980dd14aa 0x145469c86a303aa 0x46e14082ff00f6 0x13ca0eac4190035)) (q (w 0x241cbc95f1dfa 0xee626c8e190096 0x10262f686dd0c81 0x2c4004855b07a9) (w 0x53c4fc8df2882f 0x257a20bc4170066 0xee420b841997ee 0x106627e8418882f))) (q (q (w 0xaa20fc55b1525 0x2f3c45744259dbe 0x105e27e84168887 0x224a234c76118c9) (w 0x2c3c434829f06a2 0x2d844148755116a 0x168c4564351916e 0x99c260803708e7)) (q (w 0x1b940f484910e26 0x2240d3895f09e6 0x1d8416282c3010e 0x1a8c16e86c11052) (w 0xe0c66442c589fa 0x16ec3808157058a 0x32162c8a71782 0x272c36287930df6)))) (q (q (q (w 0x2f34456449d9296 0x18e43828713093a 0x1af478b862306ee 0x27044c886a90d82) (w 0xb143e187c10f7e 0xa7c5988187043e 0x22bc1378cad0542 0x21a445a883710fe)) (q (w 0xd443c18019116e 0x13f435182dd00ae 0x3324356429f8812 0x22bc1378c5d058b) (w 0xe0c0c7887f114e 0x21a443f873b10fe 0x22dc27e86a305ba 0x1d4449089910ea6))) (q (q (w 0x1d5440d87590f8a 0xa7e20488b5053e 0x1fc1d6802707a9 0x37cc4af804b1c32) (w 0x1fe27e829f0ad6 0x2ddc058814f09dd 0x11ac1ea8009075a 0x1fe27e807f09b2)) (q (w 0x221a14fc4691035 0x3c121a8c8890ae2 0x15ac4af8087053e 0x4246ed40c38186) (w 0xa7e35486ad08aa 0x10266088d630685 0x265a22ace870561 0xd413544698bda))))) (q (q (q (q (w 0x14de4c68b7a893b 0x38b229cc0f914fd 0x12b41284561878e 0x15d64c688928ad3) (w 0x3e629c80f91191 0x14e61bb83410ae9 0xd1c1a0814918d9 0x1be03788368af3)) (q (w 0x163e5f3804101f1 0x164641487ab0101 0x278472e81190899 0xa0c36e83630d6e) (w 0x233448984ca889b 0x1ee4025846c8b43 0x11b66e888ac8097 0x239c2d2c6231bb5))) (q (q (w 0x1ea22d3c6a90d5a 0x26e42d345ab9a8e 0x16be40c87f08b4f 0x15922dac0250ac9) (w 0x33d423b464188d6 0xfe01f875c8c9b 0xfc03482990eb9 0x43c22d86ed0e36)) (q (w 0x1ab435484cb0446 0xfe4e08999096a 0xaa034c0411159 0x174423583af11ba) (w 0x17ea14cc84d024a 0x57a21ac4350c7a 0x3720afc5cf023e 0x3bc03d80d91876)))) (q (q (q (w 0x3206ec4fd060a 0xc0405280a10172 0x1362050c509002a 0x28cc14840b988d6) (w 0x168c2cf8c03006e 0x1a8a2fdc4ef09e6 0x9bc692465b8bda 0x32642bf8af28ccf)) (q (w 0x19be2b58ae28cdb 0x19c625785ef0855 0x27dc322847d0bcd 0x17262e484ca88fb) (w 0xa74087822306b9 0x37a458842a18542 0x32da1aec28306c6 0xac06b812302ea))) (q (q (w 0xa0c65c822b1356 0x35e1b186b708de 0x8ae0128123196d 0xac4a2804d1315) (w 0xa0c003822b0e66 0x179e1b186b708de 0x35c339c54900a5 0x20e206bc6dd0bce)) (q (w 0x141c68045e7878e 0xd41cf467589e2 0x1b2c24a86cc8cff 0x12a4225468b8e92) (w 0x1844498867d076e 0x22a40c984828d2f 0x120e4558851052a 0x3572362c6d90d39)))))) (q (q (q (q (q (w 0x1b02376c0370b36 0x58a124c6bd0492 0x2f1c0538aa5028a 0xe8c2674163802a) (w 0x22da1d1c6e9136a 0xfc405044cf80d2 0x1bde72988a68143 0x1c2664989771931)) (q (w 0x19c628c80150ce1 0xd3238dc2491991 0x9dc442473385ee 0x32a4464473b9132) (w 0x1d2641e88571176 0x1ae4477859116c1 0x1d5e0a88b048b23 0x1afa11ac2350341))) (q (q (w 0x2e8a3acc64706fe 0x6f460247758412 0xbe466f8031029a 0x27c463a47858502) (w 0x152c02947938d52 0x1e962b88acc8f2b 0x1ebe4358f2f10dd 0x110a3d9c571115d)) (q (w 0x20da221c8b700a6 0x1f6e43487bb949a 0xd3a3eec26f0e59 0x20ca1a7c87f04de) (w 0x268c434834f0fba 0x12d4456434f8fb6 0x41a1a7c34f0fb7 0x1b24366825d0722)))) (q (q (q (w 0x15ac029855f0886 0x278c4cc82f2820f 0x12d45d08c1c85e7 0x110e43f883704de) (w 0x22a461b8ce9069d 0x14c0f1855e8fbb 0x21fc49a88368fc7 0x1f8c3f3c8ab10d2)) (q (w 0x35c08387dd19d2 0x41e45480530abe 0xd1c1a08149073d 0x157c36e81068fc7) (w 0x3144b2410780a6 0x3163e6879f0e26 0x2e23f5c38918e5 0x1ffa155c3610556))) (q (q (w 0x1fc627084e50ada 0x233447184b51951 0x2acc5a247f380a6 0xc9407e84fd0b3e) (w 0x13c208ac04d022a 0x1ffe2d48d5f0d32 0x1f8c0a48c03006e 0xe7a404c341068e)) (q (w 0x1d5a3ffc0330ffe 0x1ffc01b81510cea 0x345a3804d0686 0x82415a86890ba2) (w 0xa0c17c8809070e 0x52408a80368ceb 0xac41c38341068e 0x4561418675055e))))) (q (q (q (q (w 0xa4402688190109 0x112c5bc40858506 0x8d42e8809d0052 0x252c34484f30342) (w 0x112a04ec0350506 0x13f40148b7900a6 0x2740d082350ba2 0xad4158894b0d12)) (q (w 0xe2412e8c03010a 0xd410382910682 0x224a042c1150506 0x30545bd409d8716) (w 0xa0c1a3411584ee 0x2aec505893a846b 0x19fa33ac2df04de 0x14344b6467f8066))) (q (q (w 0x196032872c8eaf 0x5ec148818119b1 0x6062ce803682f7 0x16762bb80871a85) (w 0x6023ffc4950345 0x1c400641818b36 0x166e5dd86b680e3 0x2162404ccd30a59)) (q (w 0x356c58448119276 0x40c35b48139abe 0x179e2f3883a8207 0x10e240bc24915f9) (w 0x1d2c3c7802f0b0a 0x19e20fbc47903ee 0x220a21cc25b049a 0x11e644b88c91536)))) (q (q (q (w 0x944083840106d9 0xa42ab855b08ce 0x166a2abc6dd024a 0x172c0f3851100ba) (w 0x155c015822f0d02 0x1b7435b81250d3a 0x172e18182b08aaf 0x18ec361882b0bf9)) (q (w 0x3974541822a8d03 0x1c4c41480cc8457 0x3e4115826d019b 0x20441a8478f91de) (w 0x168445b80cd0ae2 0x1cb434289a30ece 0x1f6c45440cd8aea 0x22a459186f486a3))) (q (q (w 0x3341368e5d030e 0x3363c7850706a2 0x1fc41dd83dd0369 0x22bc455896b1c5a) (w 0x1cb43b389a30e5e 0xa1c006826d0d0a 0x163c115844f050a 0x33435c82a70d16)) (q (w 0xbe406b8401142a 0x28bc42689e10c66 0x18d44d589330c52 0x1a7434f82dd0aae) (w 0x1d6c55840cd8dba 0x21a40c985d90fa6 0x2a4006422b90a2 0xa160a886ca8153)))))))) (q (q (q (q (q (q (q (w 0x44444a8a37112d 0x214465488a6850f 0x28dc453444f906e 0x168434088ce8b43) (w 0x22f451b88ca8c67 0x1a042b886328d03 0x22fc3f988408c67 0x7c4319887310b6)) (q (w 0xa241a1834706ee 0x8aa0f8c23f050e 0xf6a0f8c1f10d06 0x8ae43d88630fda) (w 0x341c098852f107d 0x22ac27084e3183e 0x2a7c6bd827304ea 0x1f244b38a050ef2))) (q (q (w 0x3e442888ef1576 0x7c428388690456 0x28bc42686171732 0x26ac4f081191266) (w 0x1a7434f82dd0c6a 0x155c31480cd0dba 0x1a7c28e830883e3 0x8c2115c6dd0d3a)) (q (w 0x8ac3a3850b03b6 0x1a7431a89ab03e2 0x155c31480cd0dba 0x1b2c31c84ec83b7) (w 0x2542115c9ab06ee 0x163c37b4231969a 0x19d442a423f8d72 0x1b74137822b047e)))) (q (q (q (w 0x8ae15389ab19ae 0x220c4428d771101 0x185c29082ff0456 0x18d44d58629145e) (w 0x33434e869f0aae 0x8ae36e81db054e 0x175a11fc2710905 0x2b8c3e483dd0dce)) (q (w 0x8fc43a887103e6 0x7ce00b858f1156 0x20d455d899f1839 0x7cc433884f1136) (w 0x18e432e81f3112e 0xe5464886cb0ad6 0x213430b830913de 0xb744f081191266))) (q (q (w 0x18d44d586b90c52 0x68c329895683e7 0x2d240f9823f806e 0x76c15382310456) (w 0x155c3148635145e 0x7ce06686dd0d3e 0x8ae36581510d91 0x15ac366837700dd)) (q (w 0x1ea44d18c7f0102 0xa9c2c7875d0e5a 0x2c3c0f182dd0d72 0x33436e869f05fa) (w 0x26ac51781f3020e 0x1be2ab86290c6a 0x1f74118c591116d 0x78c08382fd00de))))) (q (q (q (q (w 0x1b7434f80cd03e6 0x26ac4998629145e 0xc22037c5570c6a 0x142c066869f03e2) (w 0x24cc3ee86dd0d3a 0x3342ab86351356 0x78c11840cd8dba 0x3340ed810719c2)) (q (w 0x24cc3148a2f0dba 0x3362ab86351356 0x9ac0838ce10d15 0x1b24115824f0346) (w 0x197c06682a70d96 0x1b7451789ab00de 0x1be2ab86350c52 0x33665281811921))) (q (q (w 0x20dc4348ca91151 0x213c138884a820f 0x78e3a4886e83b7 0x1b740f8cde71469) (w 0x2c3c62b88aa83e7 0x1bc2f588a701f2 0x86c42b42318ce6 0x281478d8a490f5e)) (q (w 0x1a9c1e38e2d0f36 0xc4c33980f90bda 0x229c118806f0bd6 0x2602118c06f0bd6) (w 0x220c39c81ad07ce 0x8c446488b910aa 0x19cc2f585ed01f2 0x2c3c388423180de)))) (q (q (q (w 0x12ec4564287928e 0x742143c28707b7 0x298442c884b0976 0x8c40f9828707ce) (w 0x21fc03785ed0ce6 0x1bc2f588a71156 0x72c20185da83a3 0x6b4530819305be)) (q (w 0x1d7c4f1885110fe 0x8c63b189470e86 0x1bc2f685eb114e 0x7cc68f428790d2) (w 0xb7c29b88930436 0x21a4428887f035a 0xa9c45386a7050e 0x1bc2f685eb03a2))) (q (q (w 0x214c524885683a3 0x100e6f088d4850f 0x216441f8489110d 0x120e34184bb117a) (w 0x120c4558deb082d 0x1bc2f585ed0ce6 0x107c26c44e18dba 0x15ac4af84ef018e)) (q (w 0x1b7455b86a103a2 0x148a20fc51500de 0x21c444384dd05be 0x20c425d81d110b2) (w 0x138428a841f1156 0x1bc2f585ed0036 0xf6c45544dd8ce6 0x250467743db8ce6)))))) (q (q (q (q (q (w 0x10641668a350d12 0xee40f986a1059b 0x1bc2f58ba913d6 0x13741ed84fd0dba) (w 0xf6e33987db1152 0xb7c11885370435 0x21fc43483c7035a 0x1bc2f686a710a2)) (q (w 0x25940e281da8437 0xf1c62b85e5080e 0x1e243d489e307ce 0x71652487ad128e) (w 0xf6c2f688ab0afe 0x4c440b41db80de 0x26441f18c9917fe 0x1e6c3bc8bf3140a))) (q (q (w 0x21ba098c3c70996 0x24fc1438a99152a 0x132c3cd87a1140a 0x76c2ac88ef078e) (w 0xf6c33985eb0bda 0x23bc67841db80de 0x20fc2ed8ba70f92 0x21c41e38ca90326)) (q (w 0x22da118c8d710b2 0x17b436e823103b6 0x86c1ed867300de 0x76c5f2810683b7) (w 0xf6c26386dd0436 0x41e03785ed10a2 0x23bc45b81311155 0xf6c33982b9174e)))) (q (q (q (w 0x1b740838ab70176 0x9dc2bf8df88263 0x21fc45b88ab1126 0x1b7455b813103b7) (w 0x1482098c10701ae 0x17ac36e89eb12c2 0x35c0ed84c700de 0x20da0edc131020e)) (q (w 0x214443f889315ba 0xf1c06b806f0bda 0x22dc09886dd020e 0x17b409881db1552) (w 0x22b4263810700de 0x1bc2f588a70ce6 0xb540a786b4820f 0xef417f8289071a))) (q (q (w 0x8fc53380948263 0x166c233867d0ca2 0xa04491807704d6 0xa9c339806f0bda) (w 0x1b74717830503f6 0x1bc2f588a6812b 0x1e6c4b3847683b7 0xf1c2658e770e76)) (q (w 0x86e11f822b0c72 0x1b740fd80950d16 0x41c15384c707b6 0x2c0c455409583b6) (w 0x2c3c2b589570c72 0x8c615383db03a2 0x15ac13dc27b0cc1 0x15ac0e2428795ca))))) (q (q (q (q (w 0x248c14386390d92 0x1b7404a82311156 0xa9c1ed806f0bda 0x8fa04ac1db020e) (w 0x15ac33089510722 0x1564226813103a2 0x1bc2f686dd012a 0x2b9204ac107054e)) (q (w 0xe342b586cb0c72 0x78c3508309077a 0x1b742ac844d0a42 0xf6c03785eb0bda) (w 0x76c08382a7098e 0x7140f14131812a 0x15ac0c0852113d6 0xf6c03785eb0bda))) (q (q (w 0x2540ed82a7098e 0x41c36e89230262 0x1bc36e892304f6 0x258410d4095820e) (w 0x4c404a868b0462 0x1b7408382a703b6 0x3c39f409587b6 0x2c3c2f6851e820f)) (q (w 0x4c603785eb082e 0x3cdc46182eb020d 0x22e442a883b10da 0x1bc2f585ed0262) (w 0x41e587809507b6 0xbac007826f0e7d 0x20ec4368f371186 0x7cc45c88551106)))) (q (q (q (w 0x1bc2f585ed020e 0x100a083c09507b6 0x122408a88c9054e 0x225c46182e504ee) (w 0x22e442a88831076 0xf6c03785eb0bda 0x35e08380d7012a 0x35a08ac6dd1bd5)) (q (w 0x35e08386dd1bd6 0x2544544107883e 0x15b42a988ae8263 0x35c083883103a2) (w 0x1bc2f685eb0036 0x22ac33988ad0262 0x44206bc131020e 0x1bc2f681150aa6))) (q (q (w 0x30f470d80cc820f 0x18e43378c90819b 0x4c61f3822b072a 0x1cbc43482710e59) (w 0x8fc4a8856b1492 0x41c49180cd0262 0x45445586dd01ae 0x25445483db03b6)) (q (w 0x18446d040cd9126 0x19f4135824b02d2 0x166c014846108ce 0x1ea431c89e3151a) (w 0x328c0c983e715c6 0x232c42a88c90ada 0x7cc466886d1172 0x1b740668559089a))))))) (q (q (q (q (q (q (w 0x19cc03785eb0bda 0x33606b809507b6 0x41e04a81f31151 0x13f435082cd0771) (w 0x25403785eb1152 0x1b7406b80cd17ca 0x13f4454406f820e 0x1b74066806f13d6)) (q (w 0x21a2037c0d7012a 0x53c3c54095843a 0xfc417e84ef09e6 0x2c00481950a0e) (w 0x35e32a8eea819b 0x1c4a083c7bb1151 0x16a46c8411584de 0x1a7463086a08263))) (q (q (w 0x7462cb86c8838b 0x196a04ac09510fd 0xf746f941db89fa 0x2c6c537856b03c7) (w 0x86e27e846883e7 0x30c210ec51116bd 0x1734568423180f6 0x376182850b01ba)) (q (w 0x36452a807902c1 0x25a0b0c2d501b6 0xa24481816103aa 0x24ea04bc0a705fe) (w 0x11f45bf41619556 0x209c0e48c5d1af6 0x6b43a0875f0fae 0x9bc16f85f683ab)))) (q (q (q (w 0xa1e28a86a284f7 0x2ada153c07b05a1 0x37600d883101ba 0x922166c75d0b25) (w 0x3ee40180fb1322 0x1a1c16b817f19bd 0x1d4113835c85d7 0x1d609189ab0a92)) (q (w 0x214443f82c9114d 0x21fa091c8ab106e 0xb2641b885105ca 0xd766ad83950dd9) (w 0x138c52480911071 0x145406a43db9de6 0x14405a407980f2 0xf8e59084ee80a3))) (q (q (w 0x2c2059c0070165 0x1c07e40b1800e 0x2d600480b4800f 0x40207ec00901f9) (w 0xe400640098012 0x136026800c8073 0x32079c0f30019 0xa04399400d81da)) (q (w 0x40614487ea81db 0x23fa201c0f30851 0x3a3c5ad4225844a 0x105e15c8536880f) (w 0x1b3220fc7b50ff9 0xd761ae8d5b0302 0x58a09dc6830275 0x31d20b1c2fb0a12))))) (q (q (q (q (w 0x340a01fc999007e 0x15f44c744298afa 0x11f663e8ec0889b 0x4ee0c6813b1811) (w 0x30a244c0f500a5 0x13f40748469012a 0x11a617e865a8187 0x328a26ec7bd17a1)) (q (w 0x1062270c56d0f4e 0x53405944199d0a 0x25bc0a68d9889db 0x147617c828105a6) (w 0x1b02290c2490ee5 0xa5c3554523826e 0xd6c0878c748a6f 0x164632289868aaf))) (q (q (w 0xb8e171826f18b9 0x164e34689c31671 0x166e4fb864518e1 0x173677b814701f9) (w 0x17362e68147000d 0x30c22fbc993136d 0x14545d480ef0dc2 0x1624687463380f6)) (q (w 0x195650d89b88c6b 0x1b2232ec34b0ee1 0x1b6c32fcb270302 0x19be73d82a28cc3) (w 0x1c9233ac9cf0ec5 0x4ac0228701063a 0x2bb42dd875d0a5e 0x88c3cb84bb09c6)))) (q (q (q (w 0x270450287c50d5a 0x15b44028803101a 0x4ae15f875c808b 0x75206cc02101b1) (w 0xafe137819304f6 0x1fa13dc27b0ebd 0x1fe2f6821b01d2 0x3c94098c131160d)) (q (w 0xbdc61346818dae 0x1a164ac84ee8d07 0x91e2f282470bc1 0x1fa234fc46b19dd) (w 0x103401b46b58b32 0x138a206cb211c3e 0x23e25d8581011e 0x21ec326809710dd))) (q (q (w 0x14546d788731b0a 0x224c04b88aa8b03 0x22dc31d803d0c9a 0x229c2c088b1115e) (w 0x1b842f6801b0c66 0x2ea43518b6b0dae 0x193204bc51505fe 0x25c43f45818c76)) (q (w 0x1b8428686a48c67 0x1b764f18e648d4b 0x170e36c85c30d99 0x1864716899f0bad) (w 0x312c4454619878e 0x3642373c8c11086 0x1bb601b86d90302 0x1bd62e18391071e)))))) (q (q (q (q (q (w 0x4237bc58f1a9d 0xf9c13b82cd14ae 0x220c30c888e859b 0x1c3c09786ff059a) (w 0x139412389790272 0x1b9c45383db07ce 0x1f5c1ed856b141a 0x163c02087870f52)) (q (w 0x220209cc06f0d72 0x1ae437b42cd9a9e 0x145c37a88930272 0x16dc281850d0a36) (w 0x18642b088828c33 0x16dc09c8999059a 0x163c28b851b0082 0x1bd444986b90a1a))) (q (q (w 0xe5437641398a06 0x22ac2e181390726 0x20940c041398a06 0x2c3c166c6d90d92) (w 0x1b121c9c6d90cbe 0x214228bc1390bd6 0x224c54f87510f8e 0x22a22b0c06f116a)) (q (w 0x132406389f909b2 0x22ac2cb89b109de 0x4e435084b50976 0x10436c865f115a) (w 0xe4c32f83090ac2 0x4e435082dd059a 0x1b142f685170db2 0x147a166c8690272)))) (q (q (q (w 0x7ec32f889304ee 0x4e4350830313d6 0x21fc28b82cd0db2 0xb3436c813913d6) (w 0xb3670183f683f7 0x7ee36c81d103f5 0xe4e0fd86530301 0x194433181b3006d)) (q (w 0x1b141c986cd04ba 0x4e60fd81390db2 0x13620d9c3610109 0x7ee3b78e0307aa) (w 0x140c6be84f30b32 0x347469f8b7c8727 0x145e0c0892a8993 0x147e2b68baf191d))) (q (q (w 0x722b0c53f1151 0x2d8436083770a8e 0x122441b401d9d86 0xad22e1c8a708b2) (w 0x2704356834b15ae 0xf34747801d104e 0x22bc45a85770b86 0xeec26b853f0a92)) (q (w 0xae402088b700a6 0x137a30cc7ab0f9a 0xae442882c9035a 0x20dc5b98a8b07b2) (w 0x22bc2bb85c31cae 0x1d843d586190a7e 0x137e02088b700a6 0x10445b801d00a5))))) (q (q (q (q (w 0x17a404288b0803b 0x1a8c15585fb07ba 0x6b420b88930bd6 0x3d41ec82c910a2) (w 0x1d8455384df1156 0x22dc15c801d1052 0x7602985110082 0x21fc20bc5eb12fd)) (q (w 0x760298511003a 0x133a26fc4bb1715 0x1022267c56d0aee 0x1c415145c38f06) (w 0x13cc2cc8e028bd3 0x8c22fdc5031afa 0x3be182851501de 0x1362118c0911931))) (q (q (w 0x1a7c26c46199cce 0xbfc143465f89fa 0x1a8e25d88aa8d3f 0xd022d5c5ab1755) (w 0x2fac35e46c59c22 0x184c247844a8d93 0x53c0fd448f8c1e 0x7ee27e8df309e6)) (q (w 0x129c20481011c1d 0xa2426c842d0f06 0x35620880d48d9b 0x2064558be90101) (w 0x48611981210055 0x104600585d3091d 0x2f42247c02109b1 0xa641ea46d99bce)))) (q (q (q (w 0x9f454f46e789b2 0x15c05f86908ddb 0xdac15782b505ba 0xf3468e84d8817f) (w 0x3044601895e8deb 0x159a37bcdd10422 0x1d7237fc029004a 0x14fc45643a7874e)) (q (w 0x1c962f687568e23 0x165c27c86851365 0x1cb674282a28d0b 0xf7c22c8c170cd5) (w 0x24845028d2914ae 0xb861f3809105c2 0x3d426c81250c81 0xf7e183807b184e))) (q (q (w 0x6a42f2847f07d9 0xf3426c43ed8486 0x19ae78b88068c83 0x1cbe34684b51485) (w 0x2f2456381450ac5 0x34e40cf8dac8ac7 0x2c9c32885168e67 0x1b2228bc6db0cc2)) (q (w 0x1b143f1466180a6 0xa8a364c0310066 0x31442f247318e62 0x1cfe4918b208e77) (w 0x3a3c289807b0c81 0xcac08480428c83 0x26e40ad40438646 0x142427741098492))))))))) (q (q (q (q (q (q (q (q (w 0x2f6c023875c82b7 0xdf44928c5d0902 0x11e13b891516aa 0x40a191c5cd09e5) (w 0x2ca195c3631826 0xe564b78c05072a 0x25bc6028ba709d9 0xb5c27682d28903)) (q (w 0x22bc26788aa85a7 0x1a9200ec01d09db 0x65a284c5ed0606 0xf1c4b285d70442) (w 0x14b45aa829e832f 0x1edc40d88290a5e 0x86610c8b7e8443 0xa7e43784bb10e1))) (q (q (w 0x1f0441380eb0211 0x1d7438983850f52 0x1a9613784bb1712 0x882084c7c30211) (w 0x12ec0488c8f0f56 0x1a9635288688e8f 0x1886310861f0e01 0x1b1421084471da1)) (q (w 0x89c49687b50466 0x476104811c8e93 0x3dc1a48f230805 0x336c019839d02a2) (w 0x336c0a88210873b 0x1d5e27686c08807 0x22d435688151322 0x14fc1bb88b70736)))) (q (q (q (w 0xe7410186c90696 0x37440208cdb1822 0x19e23b8c0f70a92 0x14f434486070026) (w 0x80c364822f109a 0x1043b886e3073a 0x152429f8cdb1ba2 0xdd21cec0f70806)) (q (w 0xdd66088343024a 0x31c26c440381ee 0x270432140cf819e 0x22c44348691100a) (w 0x269c45b8e750d7a 0x181e45a88b31cea 0x49c303866b1c81 0x10429f88b31cea))) (q (q (w 0xa241c584048c0f 0x2c07b80310c0e 0x8dc61f4607873a 0x17446e882031d76) (w 0xa4e1ce82930892 0x2bd44d780a50615 0x3d0c29e8659076e 0xe7407b80310c0e)) (q (w 0x19646f9430b8526 0x3b0c45b43b79e86 0x264427680410c0f 0x14fc45a832d102a) (w 0x3dc149830b076e 0x14f2185c5490062 0xa0c202815114b6 0xe7400582930616))))) (q (q (q (q (w 0x28ca149c03101ee 0xf74277430b829e 0x79c24e84b0873b 0x1e3448641e784a2) (w 0x12c61808dce893b 0x16d2321c2810d05 0x16a470f45b58052 0x26ac35984b08cb3)) (q (w 0x30fc2d9477180f6 0x127624e843a8f0f 0x1e1674387851b31 0x1e2e3da8e8519bd) (w 0x27aa145c28b05a5 0x24ea169c50d0dc2 0x6d466d478f85ca 0x1e9e0a58a6a8f43))) (q (q (w 0xe340b481dd029e 0x77612785dc82d3 0x1fea2eecdab0d7d 0xc1c14347af89fa) (w 0xc41c587a6860f 0xfcc2118e850b66 0xa2440c841f12e2 0x18940ea44238a22)) (q (w 0xb7c14e89950ea6 0x34f214ec19304de 0xbe437082d3142e 0x68c0a280da8f4f) (w 0x10b20a2cb75061a 0x7b2251c3d10946 0x3620f6c1eb045a 0xf340f681b7013e)))) (q (q (q (w 0xbec251802b1aa6 0x51c06d409f802a 0x383434740d9827e 0x15241008410828f) (w 0x2a3a100c55b1356 0xaf42f243f587ea 0x1732032c0650fae 0x5cc0de42bd822e)) (q (w 0x9bc13d893a8823 0x11d623a891884f7 0x25bc60283770b39 0xa2c0f681eb034a) (w 0x10620d2c2fd09b6 0x19ba145c3b91032 0x20644b884d71d0a 0x11a400b84230d9a))) (q (q (w 0xa2427e85eb12fe 0x101e28e8406802f 0x39ec30881011d49 0x472251cb430406) (w 0x1bc45a411d836e 0xa5427687e689af 0x21fc3a388aa8a3b 0x17c44cb8507106e)) (q (w 0x22dc45685710192 0x131c0298869115e 0x167602988ac8a0f 0x22b428380e90885) (w 0x21fa074c4c700a6 0x32428e4115822a 0x1e92074c0e90a0e 0x1d740ea44439e2e)))))) (q (q (q (q (q (w 0x214413782df0326 0x206a0eac35710fe 0x21a40ea86ad022a 0x14c4568c6b096a) (w 0x4562f588b7098e 0xd3e2638053069d 0x133403680630e09 0x884160879f1722)) (q (w 0xa5443f883710a2 0x22b42b884b5069e 0x45445b84c700a6 0x32da08ac8af01d2) (w 0x14e41a18203064a 0x1b045b8828306ee 0x15c428e80d110d2 0x1ab41a5832d022a))) (q (q (w 0x14c45688af116e 0xc145b540d1898e 0x34445b81d510d2 0x14c45684b50d5a) (w 0x16f2068c0e9098e 0x39c00f810508ea 0x243438987270092 0x14b4297847b0266)) (q (w 0x1f1435e86c10492 0x205440f89910ef2 0xffc44980d11036 0x14c4568571096a) (w 0x7e45788b7098e 0x7c5ae8c191155 0x14c4568571022a 0x7e45788b7098e)))) (q (q (q (w 0x1ab4414831d0e25 0x2c72024c8271382 0x14a068c8290f3e 0x34445640e7898e) (w 0x88c38d40d181ce 0x16ec35486ad0252 0x1de43e0881b0a5e 0x2a1c3cd89990f3e)) (q (w 0x22dc25a8571114e 0x39c45640d181a2 0x7e457801f01a2 0x1dca068c4290e15) (w 0x14b4297813308f6 0x4cc3b940e98492 0x1b041248d3b0a5e 0x4562b889910ef2))) (q (q (w 0x1de436080e90d79 0x32145ca40e99322 0xf0c01f85bb104e 0x2ce417f8b6b114e) (w 0x12d400f8c1d020e 0x88c3df879b0ae2 0x205435484c70d5a 0x1cda083c8af116e)) (q (w 0x41c434812985f2 0x1e6c40a86ad0696 0xae444980e90512 0x22dc2b884b5003e) (w 0xa040944107915e 0x20543568f050696 0x2a7a00fc01f0f36 0x1de4360852f0642))))) (q (q (q (q (w 0x41c189801f1322 0x22bc45b84b50ae2 0xef200fc4c70b3a 0x4c2083c6d702d2) (w 0x1d743a04129964e 0xa1411f413184ee 0x157a0b4c6d70d16 0x1a9c00f8041098e)) (q (w 0x21fa110c1c7003f 0x21a441b88ab1512 0xa1637081c4847f 0x31211fc23f0b39) (w 0x1ab4453881b078e 0x14c45684b503aa 0x4e445b851b186a 0x1b844348221098e))) (q (q (w 0x140c11f40c5803e 0x22dc37080c5038a 0x316263801f0272 0x31400f86e1174d) (w 0x12d4110844e83ab 0x1b8467081d5115a 0x21a407380c5003e 0x57405180da818b)) (q (w 0x183c6c0867c81b7 0x57678b85a081cf 0x16c0318caf10a5 0x179c1e083c9078e) (w 0x206c3e6879f0996 0x12d426386a90f26 0x220413c8c2a83ab 0x189402d80630e26)))) (q (q (q (w 0x133426585e7078e 0x12d411084c70f3e 0x27cc4534063915a 0x206c356834b096a) (w 0x22b450b869b00c6 0x88437084c700a6 0x20211fc01f018a 0xf1c716879b140a)) (q (w 0x14c50b88b7114e 0x31411086e1098e 0x12a040c01f0272 0xa0417c89ed0166) (w 0x285c20084c70102 0xd400f80c50dc2 0x12444940b38062 0x209c3cb852f19ce))) (q (q (w 0x14c45684b5018a 0x339c5b04049898e 0x4e406288b70092 0xb342784049803e) (w 0x27ac024856b1afa 0x285c11080b30a06 0xd4062801f0dc2 0x16540af40498062)) (q (w 0x50427840b3806e 0x2ce05985990b9e 0x19840ea80631051 0x22dc31c86630166) (w 0x22b450b84010442 0x27ac34e84c700a6 0x31400f81390dc2 0x75430b80e680c7))))))) (q (q (q (q (q (q (w 0x285c200822102ba 0x131c02988ad096a 0x18c062801f0dc2 0x191c49740638092) (w 0x396c1aa89d50c46 0x88c04288930aea 0x1aa4356832d0696 0x100445b881b1052)) (q (w 0x7c09c86e1142e 0x1b443f4085818a 0x131c02988ad096a 0x22dc32380850e1e) (w 0x275472d801f0272 0x7c09c8575116e 0x3c5c0d98893144a 0x12d43708a170802))) (q (q (w 0x7c2638053115a 0x292c453406d818a 0x20404287cd00da 0x12b42548037024e) (w 0x7c37089eb00c6 0x18e0248221018a 0x18e43cd89910cc1 0x9ac02b867918ea)) (q (w 0x1f8c1c382031d32 0x100426388b706c2 0xa42b4406d8506 0x1b42ba8122810b) (w 0x75430b823f010a 0x285c200822102ba 0x14c45684b50dc2 0x4e40628503098e)))) (q (q (q (w 0x1204025406d803e 0xa0417c841112de 0x18c281806d0f4e 0x1b8450b8401098e) (w 0x126024801f018a 0x22b425a85d302b9 0x18e11084c700a6 0x20417c804b05d5)) (q (w 0x285c20084c700c6 0x1a1c00f80c50dc2 0x17ec6c5404b8092 0x682031cd01006e) (w 0x1b8420080530dfe 0x2cc254806280db 0x32ca031c5030dc2 0x26440bc86c1040e))) (q (q (w 0x15ac1a586ad102a 0x380c27782b50baa 0xd40188d010ede 0x22dc601806d00c6) (w 0x131c50b82210d4e 0x140c4f580490d0e 0x7c09c86e10096 0x16546804063818a)) (q (w 0x35f2036c4f309e2 0x2c401985991a02 0x140c4f5806d00c6 0x285c11080490096) (w 0x7e00f80c50dc2 0x1264138a5d1161 0x1a5a025c01f1151 0xd1c1c5822f1bbe))))) (q (q (q (q (w 0x80c26c87830692 0x15546d68cef1686 0x2e9c2868af50aa2 0x18e144853f0dc2) (w 0xafa036c7250095 0x20616f829d06ae 0x143443f806d10a2 0x1b609c88b70096)) (q (w 0x1b9421882150e01 0x22c402c895b0bfa 0x4b403188ad0182 0x1dcc449889f026e) (w 0x18445583dd07c2 0x17846bd81cf0f8e 0x1d6c23b85910486 0x259c3f087230df2))) (q (q (w 0x2aec3e487d10fa6 0xae409c88b7052a 0x3c35082dd0326 0x229c428850d175a) (w 0x1663708ce1038e 0x1f5c0e7859116fd 0x2fb41bf83810e82 0x3c5c31280631126)) (q (w 0x64c09c88b7052a 0x2eb400786a105ba 0x71c45388510a1a 0x3afa042c6e119c2) (w 0x18ec53688b100c6 0x22dc14a808500b2 0x21440c981c70272 0x280202cc6e119c2)))) (q (q (q (w 0x1dac54f81a9177a 0x1d440e585911af6 0x9c43e387410fae 0x18c456889317da) (w 0x4e445b82950a7e 0x1a8416e8193038e 0x22aa031c50d0dc2 0x11dc537856b073a)) (q (w 0x1f244c889670d86 0x18c458820b0c76 0x229c0c9800f00b2 0x33840e38bad10a2) (w 0x22dc025850d0dc2 0xb1202cc06d0272 0x20543df8385031e 0xf9c17086471542))) (q (q (w 0x1fc27688ab0c9a 0x20dc45b8295012a 0x7c45485ed060e 0x21fc13788af114e) (w 0x17b43e7805908d2 0x7c04088a880c7 0x3742036c8b710a2 0x377c40c87950946)) (q (w 0x1fe14482931296 0x2063eb882703e5 0x18ec32688ab0dba 0x1b443f807f1162) (w 0x214400f88a9115e 0x22dc01e8893114e 0x20da042c06300b2 0x1aa42b1862101a2)))))) (q (q (q (q (q (w 0x27043e288ab06b2 0x20b41f2864d08c6 0x18ec43f81ab104e 0x22c45168b63163e) (w 0x15c4428801f1152 0xa2a058c059115e 0x252c43f82890ac6 0x7c454829500da)) (q (w 0x6c04288ad0162 0x22dc01e8893114e 0x332201ec06300b2 0x1f0c0c786ad1af6) (w 0x1eac09689c1128e 0x138450487a90f5a 0xf445584bb1946 0x22dc04288ad0ae2))) (q (q (w 0x21444538059115e 0x41c449403d80c6 0x331c57f887f04e2 0x22b445584bb07ce) (w 0x9ec43f40858082 0x1b2c1bb80851026 0xb74506864b0ad6 0x224a058c6d70d42)) (q (w 0x328c3e388ab0d02 0x1f243e98a050eb6 0xb740c980b10416 0x10436b88ad0d42) (w 0x22bc0318851007a 0x229c00f88a900b2 0x13b404288a6807b 0x22a401e84fd00b2)))) (q (q (q (w 0x20a42904063803e 0x1ea43d5815717da 0x13843528a09077e 0x22bc14a84bb1946) (w 0x13b428a8837114e 0x22a401e84fd1156 0x18c45b8059003e 0x244425f8afe810b)) (q (w 0x9bc62e87f7165a 0x22c403f887f012a 0x1d9c41489f71636 0x20dc14a87b10f56) (w 0x1fc2c088b0812b 0x20dc04a845910fe 0x22ac1f384ed0a2a 0x7c454803d09fa))) (q (q (w 0x21445688b7114e 0x2560318059115e 0xb543da844916cd 0xddc31c80ad1046) (w 0x3b4c761808705fa 0x209c2738b610d82 0x4445f685ed0f52 0x21445680951126)) (q (w 0x22ac1f38063116e 0x145427e801909da 0x16414a88a7007a 0x2d8201ec01f1152) (w 0x4445f68469104e 0x18e45b82950626 0x1ea469485df16e5 0x3b2a042c0910ebe))))) (q (q (q (q (w 0x2144e08b3918b6 0x92435e8b350e16 0x20dc43f84cf13ee 0x12fc48840858192) (w 0x31646948a8b182e 0x21441487610f56 0x32441b8091165a 0x1b443f826f099e)) (q (w 0x22bc10e82dd10fe 0xf42888ded116e 0x21602c801f1152 0x12ec21481150f7d) (w 0x1dcc458807f115a 0x27dc12486c11636 0x24615c8893099e 0x35ec24f8c5b0755))) (q (q (w 0x27043e28a0f00c2 0x20b43e68755154e 0x64c0488829104e 0x11a417f8851106e) (w 0x22bc2678063010a 0xb7445b851107fe 0x16401e8ded043a 0x202031c01f1152)) (q (w 0x5c458832d1382 0x11a417f81111126 0x1a9c10e8511052a 0x7c4548ded116e) (w 0xddc37b88ac802f 0x27044c8809b163e 0x22c419688b7102a 0x21fc137801f1152)))) (q (q (q (w 0x159408c8942810b 0x136437b809188d6 0x3bdc27840958b86 0x2b621082910f0e) (w 0x270410386ad0696 0x19fc1cd809b006e 0x2144a5809506ee 0xc2406680c319b6)) (q (w 0x87416e88b7115e 0x21fc13786a71bda 0x7c4548511002e 0x37b40364085852a) (w 0x22ac02c801710fe 0x22a401e851100c6 0x3240424017803e 0xf403188ab002e))) (q (q (w 0x2df426c401780b2 0x7a433d8415083a 0x2b42f88dc9109a 0xdc6ef8267040e) (w 0x25466e867f0736 0x33466d84691296 0x170c04884d880c7 0x14e3198052810b)) (q (w 0x1f1440189910899 0x1bcc01b4091901a 0x195c5904095813e 0x39741808386813f) (w 0x29cc08180770656 0x1de02083630506 0x2b64d48d0905b5 0x1234308832f0d6d)))))))) (q (q (q (q (q (q (w 0xdc328862912a2 0x2542058c391071e 0x20a42d340b39e4e 0xc1a060c7c31036) (w 0x91c39e40c38bda 0x24408440c58bca 0x4841a340cd93b6 0x1b041fe40d18f06)) (q (w 0x206c40a87611322 0xc340a580ac81cf 0xe3414486510ffe 0x32444a88d56815b) (w 0x42615e83408207 0x25628985ef0129 0x2442090c59b08f9 0x2264928c590112))) (q (q (w 0xa2436282bd0691 0x8474383108247 0x1c2c64b812e8043 0x1e08b80068283) (w 0x34ec4e0845d08f9 0x251c4c88abf1666 0x201440588031382 0x32041038b2082bb)) (q (w 0xec374415f981a 0x122c02782348077 0x174c2e8860b091a 0x1613a8004809f) (w 0x192c36a80b10d95 0x27f410189aa8163 0x68636c86b102f3 0x3a020d9c6d503e1)))) (q (q (q (w 0x19242f041cf80f6 0x174c69741d5848e 0x80c134823883d3 0x2e1c44941f186ca) (w 0x15c44db86bd0c8a 0x130c37488b703e7 0x2a7c40189910982 0x26dc45b42159006)) (q (w 0x1a440c682148443 0x8e607c8738842b 0x183211fc04b1169 0x4b43b9424388c2) (w 0x9e6037823e825b 0x27ac13dc05910d1 0xa2e37082790a1a 0x3a214ec6f10101))) (q (q (w 0x22aa074c8ab0976 0xaf640d87ab1932 0x20a43d58c8f1155 0xb0601e8868857f) (w 0x2734162c3310545 0x129424b42cd8512 0x2a40898ddf087a 0x16b41fc8361059a)) (q (w 0x3c34559865f0b96 0xa2440c828b0ba6 0xbe410e8af504f2 0x180c1a4411384f2) (w 0x1b04344800d06ee 0x206445b84ed16e2 0x33043d742cd8512 0x20544c882cd0846))))) (q (q (q (q (w 0x185c3158b430d52 0xa2440c86a70516 0x10643d742cd84f2 0x206414586a70846) (w 0x9aa16fc2790512 0x10ac33d8d9d06de 0xe246ef8037094e 0x1a7c6fa80850716)) (q (w 0x377410e8df10a22 0xa2440c828b07aa 0x9e408986a7059a 0xbfc6fa86cc84d7) (w 0x9e410e85110bd6 0x1a642da81e685c3 0x9e43fd82fd0d36 0x17b406881ee83cf))) (q (q (w 0xac66f820304d2 0xa2440c8073168e 0xafc46c407384f2 0x21c1bb87090d82) (w 0x46409282a30686 0x145400c80730aca 0x9ac17087fb03ce 0x22dc45682df09da)) (q (w 0x174c14488190516 0x44c35382cd15ea 0x377c739407384f2 0x30e4054810101a3) (w 0xcf433486108153 0xb5467085ed1a26 0x9420f3c28919be 0x79c17e869b0d32)))) (q (q (q (w 0x118426a80a90546 0xa4144881908ce 0x6413c851509fa 0x13f428a85ad07f2) (w 0x2bd42e982891032 0xb840398279059a 0x2a6353828b0226 0xe242d683f901a1)) (q (w 0xee423384610716 0xb84054848f010a 0x174c14488190516 0x9e408986a715ea) (w 0xe24068408580e6 0x3bdc5cf40a98716 0x2a41a08343040e 0x119420c85ad07f2))) (q (q (w 0x95c04283d10312 0x44c57a85d300e6 0x1a9c13c82891032 0x3a440a40738516) (w 0x3c5c45b82b90d52 0x23a2042c8ad09da 0x22da054cf17053a 0x2a42b888b11596)) (q (w 0x9e41898073010a 0x1ce14588b7115a 0xa2440c894b1d09 0x1ce03984d6810b) (w 0x4145cd845117f1 0x1f1433685bb0b72 0x20b439a852d0a5e 0x2a62b884bb197e)))))) (q (q (q (q (w 0x30e2039c10700e5 0x39ec1da8ae900a6 0xae441182d5080a 0xa2413c86890526) (w 0x14e06582fd00e6 0x32e72788150659 0x10445b805306ee 0x14e0398673116a)) (q (w 0x22d402080cb116d 0x3662065c0730ce6 0x30840bf85d5012e 0xa4c17580cb06ee) (w 0x1cc14482790d12 0x1c64196409780a6 0x37cc1c482d88197 0x9e4039829315d2))) (q (q (w 0x2bec0ff8d3e81a3 0xed468084910f16 0x13643fc8dd101a2 0x13f44de89bb09d6) (w 0x1cc13c8689012e 0x9e410e80530512 0x1bd41448a70812f 0x14440398dd1004a)) (q (w 0x25c17c82ff04f2 0x2dd4278875681a3 0x22dc1bb8e11059e 0xcb440a89911bea) (w 0x25c13c85110a7e 0x1cc33988b50082 0x388431c8a0281d3 0x13bc1178e1f07ba)))) (q (q (w 0x84416d83411872 0x60c0bf8f170692 0xa2434484d90776 0x374401280d11a7e) (w 0x9e417c82ff0a22 0x1cc33988b5012e 0x3442f580e881a3 0x32e27680ca81a3)) (q (w 0x10445b83b70a7e 0x32a074c673116a 0x3a43c1853f0cbe 0x10445b83770712) (w 0xbfc14482790d12 0x1cc33988b501a2 0x65c09705f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1787965339506991138),(3,981888633555632283),(4,981891933634003099),(6,873801142919995547),(9,16644907227),(11,16711131189),(14,9187487475434773881013),(15,16711131221),(16,74961260002882452911833237),(17,224855228514332),(23,222656339492894),(28,13020446739),(29,1769950939722211349),(30,136902620454965),(31,1878069770197835800),(32,2089179),(33,777511577262194832877031866391),(34,113945870675642918908911692),(35,8458710684609197477786517288443928),(36,14131259903941539151997),(37,16711843965),(38,106663500800149),(39,581900432937424167839274066101),(40,1017931175744962711),(41,1121524962626560169),(42,1794174),(44,136904298176565),(46,136904231837908),(47,382843905034723349),(48,93091900048575592447320089),(49,23204148725483386754424828035728486796025195208856),(50,125731495342723915808432178),(51,1531270608053510173),(52,2089050),(53,1153058408100200601),(54,76775976996947546828365877),(55,2072825),(56,873797844385112213),(57,136903828922551),(58,9335011870834148286613),(59,633902378470176557532586614937),(60,75263491304648328705392776),(63,9187537015030607732919),(64,15348812583845357412459),(65,128108004597946),(66,1058464122482909335),(68,51510160895823749418677361669208072217),(71,1540281106178498585),(72,207266465456159),(73,544982289659535380),(74,64382716309848285938679961),(75,1121524962626568375),(77,1030031402612367521627907743794),(78,105015642677306),(79,1148549312391405783),(80,4706051406344565178882789412642967),(84,38387453493359889871224876),(85,4686036004055584063548),(86,631421661987351069714252521655),(87,6973441285741611827262),(88,140204713009339),(89,9445881522748330205360),(90,963877534856052887),(92,118761551667348),(95,626459321773725850771470852164),(96,15495837047794686476340),(97,136903493230745),(98,108201738862866473240772638),(100,136902687924377),(101,1121524962895028407),(102,115466325190254541849477144),(103,959374485185831063),(104,1121524963566117047),(106,534850852836411352306643288212),(107,140203773485214),(108,7969822189595540005000),(109,68010047175525681025196168),(110,75263491484806059574755481),(112,27505866598602031528951835),(114,968391031027835033),(115,943387084621031516071843840062),(117,12618009845614806229017),(118,968378385771700377),(119,9187487472134024011912),(121,873801142920011931),(122,1121516718034165913),(124,119861130461267),(125,113945944534676807986372693),(126,981891931754954907),(128,1058448729051619482),(129,140204712902839),(132,65893467774016297914032279),(133,1540282755446284355),(136,1144037462735388731),(138,124826276785104381651927094),(141,75263897371723026096529561),(142,71031291808899631072706723),(144,1032557458388221129003198824476),(145,65894058083342404176658583),(148,140754602877115),(149,1878046128818544679),(150,2877975834164675854369),(151,812117682868901088191500763144),(152,163282980134967),(156,17114800353),(157,1878047777616207907),(158,126940679326662691903455254),(160,6652868058062037714464774922944536),(161,227061634859090),(162,4706073692590371789555169647337608),(163,65289853117131720497709092),(172,1585320401456832537),(173,999917328266739865),(174,1697926886896443451),(175,77077802709075818184138935),(176,14130485214428430483497),(177,8265109729454964678809),(180,631424684449474058876865691830),(182,129206173687981),(184,15975105570906134839331),(187,55617340021346421800476822),(188,626469599672591155348932886715),(189,8080547705979137286298),(190,623993415665248845435701117084),(192,140202833862830),(194,7932973754488771240105),(196,13624737989),(199,208915598319661),(200,1071985917353828522),(202,1121514518205628585),(203,881439000449091457164775800860),(204,124806248071335),(208,76473339799267404219383995),(209,1008928926440472734),(210,338959788777231903547399402286945432952902),(217,140204712829115),(218,909835989534924979),(221,1148518522038804630),(224,1400721750908461150),(226,9445854480805976768664),(227,16711950537),(231,7859159751647963717785),(232,1153061708313141463),(234,13504629019898337148998),(236,8597038522895112151190),(237,1121514519010934953),(238,633897239760679940965130559663),(239,1153058408100077721),(241,1121518367436087367),(242,138554169565240),(244,1071986469458370723),(246,8560118007651766681736),(248,76473266012276814589010084),(249,14463967831109049000027),(251,2576101250941131395784070798860322),(252,1342130966160039973),(253,616559127186155482906608713880),(254,963886880973570169),(256,1139540463869141155),(258,1053937981793280162),(261,195728774242340),(266,5152192589595723570696052462207013),(267,11274739751),(268,351307712057090078),(269,1121514519010910377),(270,136903493492920),(272,1720514702142562366),(274,7010573492159891054649),(277,140754603065503),(280,12618144953603627343897),(282,846779546430947482),(284,103371201321353813714255956),(286,91889283015429224472543240),(287,16913473748),(288,1058448728917385385),(289,1071986469458690253),(291,24025546799),(292,210015244501039),(316,2040020),(317,136904298627197),(322,9187491977382986154136),(323,1121523864859771033),(326,229260388876347),(328,846779546229661850),(329,120410818961567),(332,129205838307517),(333,36573142359167619555549221),(334,75263565330298909240426603),(335,981902378591215668),(336,6247289200000490015721345511735332),(337,7158138430403755819156),(338,1720444882751307807),(339,959367338091905177),(340,1134976932468473916),(341,7969952810479555911861),(342,1071985919098577069),(345,140204444131497),(350,1715989114295902230),(352,136902620905597),(354,480378468424325676063888949396),(356,100066833662009),(360,824258248618221716),(361,1121520016569065653),(369,115463853326546462927396895),(371,13208724541872591487086),(372,100063678767129),(376,92369178271801),(377,1878060423946084380),(389,1004402784475480215),(390,1008928926440472727),(396,16980287578),(401,8043753311867665350811),(403,777464126407284140666438107162),(406,25503285373),(422,7932955736791659724953),(424,14631469139),(429,2804179850670448672796),(430,1153061708111814839),(432,112162871140533),(435,139101912670395),(437,139101912670389),(440,8707921672961711882405),(442,9298014799895232659610),(451,11476992165),(457,5050877129314566392792577020969112),(458,631424683563845672661119426712),(459,75263602232841539948134550),(460,139650796044470),(461,1121514519010992287),(465,118789505945952442181124114),(467,229252805451826),(469,58487999441024156863161994154395009049),(482,195721458982985),(489,102266796187730),(491,6862999512080477683768),(492,1121513418693976233),(493,103370537094418979632111698),(495,5111783781967600917436921776775321),(497,1148536666665304238),(502,108210888519994524565839907),(506,8670987646370668118211),(512,140754199945385),(513,76170407165412668408742047),(514,70729171052474814881349786),(515,41376562260077937493347080601215369367),(516,76169337240741745947525269),(517,963872586918969395),(518,9408807868623234646169),(519,138552223965370),(520,95668787273893),(521,999917328803635350),(523,1121515067961434293),(525,8781713157804248031390),(527,8670942610373790417079),(530,61662153604879651886669980),(532,1585336894332592153),(538,1630362445917413455),(539,32342123319906909152313362),(540,1153051262549614759),(545,8633648252375605715035),(553,1071985916481134748),(554,64382458077957500022702242),(556,12617996332615961337881),(558,208915598368813),(559,999917328266616985),(566,14295597146),(569,122609976205402),(570,115457101611025164501631006),(571,196819964059721),(572,529902416745590835237903548441),(574,8458710699116307488812897407320092),(577,65893836686374275201556563),(580,136903895982233),(583,7969952814328316182681),(590,32039412254177979615526942),(592,1049460773398061206),(597,128651249614908),(600,6936791018366443921556),(610,1720444882952609823),(612,65289927250953363277414549),(619,2039932),(622,1153060608600088757),(623,66526561099826),(624,436899197473071136),(628,115465033918148490453106719),(630,15034138719),(644,1121520016569049257),(651,17114603707),(655,106398090135932982180126741),(657,1720444882952380439),(667,14020088505349865627685),(669,71032767728592055201939643),(683,841826732912743619386430357548),(684,16980385979),(688,15101288532),(698,139650460467263),(700,76775607935975732257636522),(705,210015244476495),(707,210015244443727),(709,29017724957496355705962526),(711,117661972283475),(712,196821104844873),(713,68727597342749),(717,210030746918991),(722,4612176944325768675356),(725,423386199433461828),(726,1144037465621479638),(727,1058470169394167970),(728,15772065955),(730,138553499271341),(737,76169337240741745947508885),(740,106398016348958336475611213),(742,119857237680279),(750,69826370846758),(756,58639580774394002482086038),(763,1697926885017346110),(765,75263934274226620047212696),(771,210023768473694),(780,972894630923747476),(791,139104127639708),(794,14094852773211485650975),(795,7527113854721228750996),(800,959377233696678041),(801,959370087005331609),(810,563016480385122333),(812,1148536116775346377),(813,136903694680233),(814,855786745483468827),(815,9187500984034565619860),(818,71939646493170526301003912),(819,188571747541045),(821,128651250049080),(824,1013420430365892761),(825,16980582619),(826,20871430182),(831,139651869827254),(832,140204444410043),(833,7859159752747676745881),(834,1153061707440644309),(841,544985588395606036),(849,14362042451),(858,1013428677844066463),(866,7600905337914900496554),(867,574469468118818963061996855449),(868,9371792768990681841823),(871,8781505963632006348969),(876,1153060608600088763),(882,213859441066002),(883,71032361855178190779555988),(885,216059135492124),(886,227054654545955),(887,9335110958272690364570),(888,27985420396),(889,8560194574343392796825),(892,3547433),(893,8670974137771346124987),(896,213310356422684),(897,8560302670631597842585),(898,217708402933788),(899,220457316237342),(901,213860246470686),(902,3416427),(903,217708537167902),(904,15101239386),(906,815249400968618132),(907,9335115480016675889339),(910,3186967),(911,3252503),(912,71939794175218854628204720),(914,136904298897577),(916,91889283015430323984187400),(918,64986920965243516663054484),(919,66526561083412),(920,66195846762331351272308884),(921,8301994199407677218969),(925,2582796402138395492374),(926,23576045938032805247467550),(927,1153061707306426551),(929,3481897),(930,66525151559718),(932,71335294313368899810599077),(937,3416373),(940,210015244214319),(942,27985068082),(944,3449143),(947,3547447),(948,1720444883825336407),(950,3416379),(952,9482765981702570713241),(953,2877975834164675854366),(954,1058449279075770522),(955,195720317870121),(956,3383643),(958,3187015),(959,1071985916682657955),(960,3252551),(962,41376562331878459771899134345670221973),(964,3481929),(966,3219787),(967,11437260579116744515609),(971,3416411),(972,3219821),(974,66526158405705),(976,909835989534859443),(977,196819762470959),(981,3449175),(985,123153825914971),(986,13020618931),(988,6789217068525479542932),(994,3514721),(997,66527701671977),(999,140204444549336),(1002,66527835914278),(1004,572023680512303195),(1009,76773726363573865208463530),(1010,7010587002960048496790),(1015,3187055),(1018,554662427526912150489925845128),(1020,118761551593629),(1021,76170591758970140204040388),(1024,846777347407642772),(1027,68727597793336),(1028,1724930340436983882),(1036,15772180658),(1062,1941693),(1102,136351656124469),(1138,1878051078231515189),(1143,1144037465285902431),(1148,15704498297),(1150,98964167139383),(1154,1071986469458452675),(1155,544985588529823794),(1156,855786745685713044),(1157,12765570287405265018909),(1158,215509513912350),(1159,6368941558291520307449680810426386),(1160,2877989343313283760146),(1163,27716862022),(1166,2809977),(1168,3383607),(1169,140754602614959),(1170,11437553315291949621270),(1171,9298118382137107718297),(1172,139102516650165),(1174,1062978719374139562),(1177,16980336812),(1181,11437260579666835947561),(1187,3481959),(1188,33248042862826588555591721),(1189,15772115107),(1193,140201558532283),(1195,140204444598494),(1197,1630371791967707210),(1199,1121518367436087446),(1200,16980385973),(1202,195718774595620),(1207,1121496924677259414),(1208,15772082339),(1209,968391031363518614),(1210,572017632124485682),(1214,210022425419838),(1216,23018913830),(1217,8120729636),(1224,3383679),(1228,3416405),(1229,66526158405700),(1234,824258248953872534),(1235,25703686200),(1236,8634080632029593223327),(1237,16980287660),(1238,27918278712),(1242,216059739791394),(1243,1720444883154198590),(1244,1891580569482674205),(1245,1153058408234655928),(1247,27985420348),(1248,3416445),(1251,68727597400120),(1254,1121500773102297238),(1256,12618144956902162472982),(1257,855787295844245658),(1258,210015244378174),(1259,1144036913717887150),(1261,3449209),(1263,38387453335714659312222246),(1264,16980484252),(1265,3416421),(1266,544987237797404694),(1268,572023680512278584),(1274,15168192699),(1278,71939794188723605458084010),(1279,1558298803491758106),(1282,3383639),(1283,77380034150447231890366558),(1286,140204444573918),(1288,572025879535648830),(1289,25692551669657285546983442),(1292,1720475121737383995),(1294,69827109306430),(1300,968391031162069145),(1303,130307833209004),(1304,119860593516738),(1306,140754468643004),(1308,8389599340),(1309,227054654545973),(1310,16912318532),(1315,27985420395),(1316,1540282755446358089),(1321,896368328881499156793367478314),(1322,7969853728537095381128),(1330,1121499673590669476),(1332,68726657941564),(1335,196821105074246),(1336,128655881027746),(1337,140204713017532),(1340,8121057316),(1342,186922815889428),(1344,66526158331940),(1346,186922815889476),(1361,196819963797539),(1363,3449191),(1366,60478642864166),(1369,1121525512113922216),(1370,6198790603742216781847),(1372,72241988714110318246510746),(1373,195720317935657),(1375,208915598368797),(1376,614082641722238621718240624804),(1378,9335020892327054221465),(1380,842274297670394025),(1382,572025879535648862),(1385,1540314091997552710),(1388,63145226128560052625094479424172425246),(1389,15168102581),(1392,25703596102),(1395,8121073734),(1397,71335294344902343807885467),(1399,24026931270),(1402,15168135351),(1403,24026341446),(1406,23576045938027306682605586),(1414,8191327264457543295155),(1415,102266796671027),(1416,1139515171880214698),(1421,210015244607582),(1424,140202699579566),(1431,71335294344894647226482863),(1433,1720444883153936415),(1435,11437481256048577101871),(1436,208915598319645),(1439,1067481766225600674),(1440,9335110951675620638893),(1441,15906726044),(1450,1720444882952609847),(1454,1720475121737252923),(1456,1720477324451766366),(1457,128651384045606),(1460,1071985919098699932),(1461,136902688047257),(1462,1878217104353017890),(1463,1540282755446382614),(1464,14094370921041806483550),(1468,8781713157803979694253),(1472,98967321780281),(1473,1540282755714834454),(1477,8120844338),(1478,136343267483689),(1479,8265123247402617921620),(1480,186922681647181),(1481,229253677801525),(1483,153387106943006),(1486,69292946097133422404474395762075336722),(1490,140754200231993),(1493,1540282755446382662),(1496,67707815720608279433494664),(1497,1022421581367271574),(1498,38386272807148185243189276),(1499,1008921229187940551),(1500,1013431976378949785),(1502,27506124907062259125338139),(1503,91817341993016),(1504,1585320401457225801),(1505,2877989335616702365714),(1506,229254281846834),(1510,218259165700130),(1513,2988723862498156314652),(1515,213860716535842),(1519,123710025162926),(1520,1013427027570106562),(1525,119861129764959),(1526,229256563482677),(1527,25302106220),(1529,1558297154224300058),(1530,8781708649257691013290),(1534,1765463285496799278),(1538,1121500773102297254),(1540,229253677752355),(1541,846835010684043062270151082008),(1544,855786745484386458),(1551,3210053249690054672402),(1554,138554371817629),(1555,7859159753297432559769),(1556,123160268906652),(1557,3136257265096450080786),(1559,1139541563380875466),(1564,117658147291287),(1568,1062978719843836079),(1569,115463853326510728799469615),(1570,68727597793340),(1572,14021056788617881100317),(1575,67103389843930940840624278),(1577,8389599292),(1578,12684599417),(1582,115463853326510728799469599),(1587,9297996782744386895935),(1590,1144045709810909342),(1594,186923084324884),(1595,1153061708313141455),(1597,229253879095315),(1598,27985420365),(1600,1148548761762881719),(1601,1058458075168858268),(1602,210015244001311),(1604,8080633275471568978074),(1605,1013428126947401881),(1606,1062978719844098255),(1607,1540284404982276118),(1609,1720444882751512638),(1610,1153061708312830135),(1613,195717969240100),(1614,210015244607550),(1616,1540284404982276166),(1617,1540284404982276169),(1619,7932955736791659724959),(1624,2804202359321729925138),(1627,75262569062031781549850772),(1631,1720444884026613847),(1633,104466155389085),(1634,968380583385440407),(1637,24026603558),(1638,572023679639838805),(1639,7859159754946901352601),(1641,3137883),(1645,13020651699),(1647,6789226075724734283926),(1649,12148170806),(1650,70125667494973017951903880),(1651,15168135349),(1655,124808261599429),(1657,5192886189328821805438692761141418),(1660,229256563433501),(1664,124808395817159),(1670,66526292648004),(1672,13624737991),(1675,828761849184362533),(1678,878300893853974677),(1680,828761848244838421),(1681,210030746918959),(1686,7859159751647963676825),(1692,7859128224800700661913),(1693,210015244525647),(1696,968374537346662553),(1698,1148520721666203814),(1700,1585336894333083728),(1702,11437553315291949621286),(1707,140201558532279),(1711,1153061708111732943),(1727,196825937076331),(1731,11437553315291882373142),(1737,1053941277374930996),(1738,999917878962151625),(1743,9445872505651323117724),(1746,71939794188730202729169068),(1750,15101239468),(1753,9335124487216131555484),(1756,138551150198949),(1757,623986161962743694821850030228),(1758,136904298913993),(1763,7932955736241568293017),(1768,14698586284),(1769,1139541563380678826),(1770,13135468919956313620525),(1772,3136320334184340316190),(1775,16040943774),(1782,140204444393673),(1783,100065759666233),(1785,1121518367436087494),(1789,8707921676260649328809),(1800,113262516986039),(1801,9408668240539762811033),(1806,7010587004609718722710),(1810,140204712829109),(1815,140754468380845),(1816,1765453939111059511),(1819,842270998262964375),(1822,13422485575),(1832,27986313341),(1838,99517749035165),(1845,206724830511256),(1848,195721459048525),(1850,136351657132089),(1853,986394983572717723),(1855,114852565040342343702970396),(1858,968380584794800279),(1859,959373385405841557),(1860,557140120994469054656531415198),(1861,828762948898160788),(1863,13020602547),(1868,918837140468826260),(1869,4827797864399965168033296104538263),(1885,8707921672961711890605),(1886,1071985918628880557),(1887,102266662002749),(1889,210022425419870),(1891,207273646350430),(1895,1058459173740961950),(1906,9408902456310104449197),(1910,1062978719843958959),(1911,614073272288864169763793993876),(1912,226511610380409),(1916,1004404983699857529),(1919,7010587004609114611861),(1922,208919693000829),(1926,1058463023441027221),(1930,58639691477385239707533461),(1931,15704498285),(1936,128651384266846),(1937,11946778787),(1941,100066833408057),(1953,122610245099694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96c34c869b140d 0x6f426c88af049a 0xb6c0bf8e7b0762 0x14fc27680531872) (w 0xbe406585c30cbe 0x1a24068809705fe 0x19cc45a828904f2 0xa240658c8900e6)) (q (w 0x1cc03f807304f2 0xc2410e405384f2 0x13bc6628d1100c6 0x1b0427684fd12be) (w 0x2de440a85351322 0x5ec1a5884d0d5a 0x14c29f8dd11d7a 0x22dc4a58549116a))) (q (q (w 0x14c1cf8c6d0082 0x18e149804106ee 0x95411a854706c1 0x104149839f00c6) (w 0x11841b0406380a6 0x31b2039c60b046a 0x11bc1b0407f81ae 0x32da04bc2350c22)) (q (w 0x1fc04b8203065e 0x3c34151814d00e6 0x2064029894b19ce 0x13f405c40738506) (w 0x2dc28a80b8812f 0x2f8424740b7812e 0x2e62868285038e 0x22d4065c01710d1)))) (q (q (q (w 0x26aa074c07301a3 0x1b62083c0e90dde 0x1acc36c41138da6 0x41c305834701d2) (w 0x2a2074ccdb13ea 0x21a431c88ab031e 0x1aa430b88af0c1e 0x143428a84ed01ce)) (q (w 0x14c45b88b50626 0x15fc4048c928153 0x22b402c886f053e 0x22dc05487fb085e) (w 0x10fc1d7844512a6 0x1cc03188ad06ee 0x3a440c83390ba2 0x284445b4059916a))) (q (q (w 0x18e403f86170722 0x22d402c86150c26 0xce42e8837700a6 0x14b202cc0e91032) (w 0x1ac4309842f0d46 0x22dc36088270f2e 0x154c36c811311de 0x18c456837700b2)) (q (w 0x3a440c83390ba2 0x171c06386a080b3 0x13cc26489530b66 0x11143fc84d91be6) (w 0x1fc30a83af0766 0xce402c84fd0736 0x14c07488190ba2 0x255a02cc07300c6))))) (q (q (q (q (w 0x1844518867f091a 0x340a4807f1686 0xcec40c894b1cf6 0x1660298059067a) (w 0x2d04031c0b90ac9 0x1dfc02986870ba2 0xab402c802b1212 0x1ce02c8cc30056)) (q (w 0x1fe23784610c21 0x134204407380e6 0xd841b386870ba2 0x2a63bf89fd0c1e) (w 0x1594063c28304f5 0x8dc3178341116a 0x330c03f802b0152 0xd22039c07300b2))) (q (q (w 0x336a03fc8191cf6 0x1cc03f868717ea 0x3742039c0590efe 0x199c1ed40a98406) (w 0x145445588690976 0x11ac27684d90a22 0xac65b80971b5a 0x21fc006804d066e)) (q (w 0x206405488ad0406 0x1cc02980590efe 0x2de05b82a281cf 0x2dc074cf0d0811) (w 0xac40c80530066 0x26ac0738343024a 0x1643bf80730406 0x39c40c80e8816f)))) (q (q (q (w 0x1cc02c82031356 0x22dc15e86ac81d3 0x25c043830d0da2 0x22d405b80e90546) (w 0x4944d58dad0056 0x1cc05488ad0406 0xd0c1a5877f1032 0x90a05bc05901ce)) (q (w 0x22ba073c7fb08de 0x126440f87c51a92 0x185c2d684970d52 0x1b2a074c8b7115a) (w 0x135c6d680e90dae 0x181402c80a90406 0xb0445a40e980e6 0x80c07483ef1356))) (q (q (w 0x2dc66d828300e6 0xccc02c81a081d3 0x21a2083c0b700e6 0x1e40a786d100da) (w 0x1b643f80c30036 0x7140a986d70b59 0x134c08f806d00a2 0xac08388b51b5a)) (q (w 0x14c0da83cd079e 0x1a1c02c80a90406 0x2dc19f8cdb0506 0x81c07480370c0a) (w 0x14441fd405180e6 0x2a41018dad01ce 0xeb403980e90d0e 0x68405b8cdb00a2)))))) (q (q (q (q (q (w 0x1cc05b833300b2 0x1440bc80d080a3 0x2dc199828300b2 0x1fe4015405180e6) (w 0x1b63068905087e 0x1fe44d583bb1479 0x1b430b846f0056 0x1a1c66d805109fa)) (q (w 0x1460398203016e 0x1643008cc31685 0xecc191406d80a2 0x1a1c66d8ebb125a) (w 0x1ce1018341068a 0xcd440c807f00c5 0x80c014894b00a6 0x1b4039836506be))) (q (q (w 0x1a82031c05909fa 0x13bc2fd80cf0b8e 0xa641d9856509e6 0x1a1c66d8ebb125a) (w 0xa402980631822 0x1b403983650406 0x2baa031c05909fa 0x13440c85d1087e)) (q (w 0x22dc57086bc80e7 0x2944af856b013e 0x3bb468e83dd006e 0x10fc14187a107ea) (w 0x18e440c85d1079e 0x18c015809700a2 0x2ae44fa407980da 0x1cc03c807f99b6)))) (q (q (q (w 0x164031802b012e 0x18e036894b00a2 0xf8c05284950b65 0x13cc277854b1b5a) (w 0xebc1d681fb1dda 0x9401385d1079a 0x1fa013c4fd0ff2 0x1b40318027001a)) (q (w 0x14402c80531296 0x206406384d6804f 0x1b601388aa80c7 0x25d2039c0a91259) (w 0x192c31c88b70976 0x9c03184ed00da 0x1cc456881904da 0x1b602c805100fe))) (q (q (w 0x1e626c83cf0ac9 0x1b4300884d0689 0x152036c05100b2 0x22d42768565159a) (w 0x22dc5f58acc80ff 0x22d403f81390a7e 0x185c661846f0c5e 0x9c028863900b2)) (q (w 0x1fe0368819067e 0x23bc2988cd30d79 0x18e42b28113116e 0x18c456802700a2) (w 0x10fc217807301be 0xcfc2e8807f0c26 0xcfc661806d1032 0x18e03680591032))))) (q (q (q (q (w 0xaa2039c3670ac9 0x22dc47780730ab6 0x242405c40738696 0x35c1a080731b5a) (w 0x13473d80f30c12 0x18c66d89f5001a 0x164029894b00da 0x22a401380510c72)) (q (w 0x9e03788b5003e 0x13645580eb106d 0x22d2028c4fd072d 0xa744584059802e) (w 0x22d478b8681116e 0x18e13c802700de 0x110a036c1750409 0x22c46f688b70c76))) (q (q (w 0x7c45488af004e 0x39fa039c06f116a 0x1bc4297861f020a 0x13843d489c10f2e) (w 0x12ec03988a71946 0x22d42768313115a 0x22c403188ab00de 0x1162039c8af004e)) (q (w 0x3b0c41b88290f56 0x7445b80f5114e 0x21a445480730082 0x9c029887f1156) (w 0x1bc45a84ed003e 0x7c2b0401d80c6 0x2d8a039c01d09ae 0x6b403988ad0afe)))) (q (q (q (w 0x14c013887f10a2 0x18c4558139116e 0x14244344027803a 0x7426b801f1152) (w 0x1bc02c401d804e 0x1d8409e401d803a 0x2341bd80e3058e 0x2522013c27702ae)) (q (w 0x18fc1bc8b2103c6 0x7444982770476 0x83c329825e80a7 0x144590800b037e) (w 0x984043837712be 0x1d9c0e682c71276 0x9dc2f187df0df2 0x6b40e1801d1126))) (q (q (w 0x1a9c02082b90b6a 0x62c105400b8272 0x1d0409889e3179a 0x1c2c387874d0e52) (w 0x74449800b0c7a 0x14c0d68041115a 0x9c453800f1162 0x22b400e889305ca)) (q (w 0x21a2005c1ad0082 0xae400b883701ba 0x22bc455800b0386 0x2d0a005c4d70272) (w 0x93c0c88cf30ff2 0x1b2c27e8b2104aa 0x1b5c32581691abe 0x5e09c801d141a))))))) (q (q (q (q (q (q (w 0x1cea005c2b90016 0x224c13b86d7174a 0x21c1ee81ad003a 0x22ac27e895f1be6) (w 0x2142005c00b0ad6 0x22ac27e87cf0bda 0x10a410c400b8016 0x1d0c3e281cb039a)) (q (w 0x1d8c3b286470c8a 0x6b43c7800f13be 0x9dc45788a710a2 0x20dc00e889306fa) (w 0x14606e8110804f 0x224c45b82b9004e 0x1441644027803a 0xae400e8893004e))) (q (q (w 0x6b433a878e804f 0x224c13b883710a2 0x3741c983dd003a 0x26c4e085511e0a) (w 0x140c15c827706fa 0x224c26b8139116e 0x1463928dbd003a 0x22aa029c27b09ad)) (q (w 0x9dc49d8925156a 0x16600e889310fe 0x2d742b5808317d5 0x14402c87611052) (w 0xb4c182887f0aea 0x1a7435082dd00a6 0x22dc28686e10e4a 0x22a400e88930272)))) (q (q (q (w 0x22d2028c4d7003e 0xf6434806f007a 0xbe443f800b004d 0x14e01e84db00a2) (w 0x1b5c028802710fd 0x3942013c0531376 0x22c2031c8b51566 0x9c03180811566)) (q (w 0x14c4dd86d7116e 0x7c454806f007a 0x22ba013c06f116a 0xe54203403d80a2) (w 0x1e1466f405392de 0x9a031c2810f72 0x37445440739bda 0x1bc45a801f16d6))) (q (q (w 0x9e203fcab3060a 0x8e2040c0510236 0x196c00f850b0a2a 0x15c40648305116a) (w 0xf445b8489115a 0x2363b881de8107 0x20a43d5806f0105 0x22b42b8808116c2)) (q (w 0x22dc01e807f0912 0x19046dd407f803a 0x20603d8305003a 0x78415b840f0dcd) (w 0x1ac36980810036 0x3bc143851500f6 0x74182807f04f2 0x70402c406b80a2))))) (q (q (q (q (w 0x9c2ba84ed00b3 0x14416e830305f2 0x16203fc8b7003a 0x22dc00e85750592) (w 0x13b40358ab300b3 0x2604273408180a2 0x27346028087034e 0x22ac453837707ce)) (q (w 0x20e00e8b610d82 0xf9c43f8af70349 0xf441b88a708b2 0x1eac2f680198032) (w 0x2040418829154e 0x22dc02884ed00d6 0x9a041c8ab0dae 0x1b5c03f808303b6))) (q (q (w 0xc0c013408380d6 0x20204bc0831376 0x20604b80830802 0x2041598ab3002d) (w 0x20602884ec802f 0x2c341f8830b12e5 0xf6455940839d1e 0x5844284097802e)) (q (w 0xf4456857116c2 0x224c43f82770592 0x26e00e8575116e 0x9dc04fc93b10a1) (w 0x18e43908df28153 0x224c5b08a190ad6 0x2a205bc5eb003a 0x1c5405b88290ec2)))) (q (q (q (w 0x3c346e884d90c5a 0x22dc2ba809b1032 0x21fc164808300e6 0x1ac00e8893012e) (w 0x2a600b851107b2 0x16602884ed00b1 0xf6405480b79bda 0x9e404b801700d6)) (q (w 0x2dc039809a802f 0x1ae294806f047e 0x20ec07c8b8f08f1 0x1ac18183d9032a) (w 0x1ae2948051003a 0x1ac4548511082d 0x18ec10b89de80d7 0x21fc2ba82771162))) (q (q (w 0xf6410e82dd05f2 0x224c020805d116e 0x17600b8051003a 0x22b4035801f09ad) (w 0x124761401f80ba 0x1fc02c828109da 0x22d401388b700a2 0x12600b801f00de)) (q (w 0x14b429783a501c1 0x12ec4588a6908ae 0x13b444988ab0b72 0x1f41b9821302ce) (w 0x26fc3e0801d1d16 0xd2c35788150ef2 0x18c029817314ca 0x144013804b05f2)))))) (q (q (q (q (q (w 0x7c01e8041115a 0x1bc45a80491e2e 0xa343d4403d802e 0x13b4005848307b6) (w 0x21fc02480410096 0x9c01e801d1126 0x14400f806f116a 0x22aa00ec2b30017)) (q (w 0x1eac55385ed0032 0x22dc0408ec31052 0x2c00f8017003a 0x1bc10d823e802f) (w 0x1e2005c0170016 0xf7c15b8e8f024a 0x3d400d81e1011a 0x3bc143851500f6))) (q (q (w 0x12c005830500a2 0xc140378b6b116a 0x1bc45a80cb0016 0x5e07085308017) (w 0xa240bf8e1105b5 0x13e415583108033 0x13c200ec00b0b66 0x94c362801d189e)) (q (w 0xe2416a82db1c3a 0xa8c73d80f3006e 0x6657a82890032 0x36e200ec00b1cd5) (w 0x73c69c8ac506c2 0x159a00fc0e508d6 0x10b408f846b012a 0x14640c080db0b9e)))) (q (q (q (w 0x17bc17d8041095e 0xe243674027802a 0xb745df403d840e 0x18e447b82d505b6) (w 0x1c1a440498016 0x1732003ce370682 0x96202820d004a 0x19ea025c00b1165)) (q (w 0x6643444051890e 0x14e144838d05b6 0x206c4ed868f0095 0x32040248f170d52) (w 0xa241c682d505ba 0x309459f817c8093 0x2b402881a280b3 0x145c02489a91642))) (q (q (w 0x6dc02c81d703b2 0xe3416a82f505b6 0x422024c0530512 0x21d2012c405004a) (w 0x1c342fe885d0f96 0x2e0a028c68f100a 0x1a029c803140a 0xe3402480251e46)) (q (w 0x12a003c2890082 0x94c6a282dd03ca 0xd41c680410246 0x45c07e4025800e) (w 0x94c1a0834914e2 0xc401282db0376 0xe341448041000e 0xa2477f85c2800f))))) (q (q (q (q (w 0xd636d835c804b 0x12632586db18ed 0x1660058def1165 0x241c1f3875d00c9) (w 0x22ac13b88a70976 0x22b4025887f1126 0x1b1a02ec1d10082 0x3cac04f40638bde)) (q (w 0x201400e851900c6 0x21fc13b875d0ebe 0x10445684bb095e 0x1244a9805d03a2) (w 0x192c01a86db06ee 0x192c36d81d11156 0x22cc02489531126 0x1b6c365401d8016))) (q (q (w 0x22aa00ec64b003a 0xba404c403589be 0x38c40168b370596 0x2a8c2f2847f0c92) (w 0x1c743f786e5035e 0x1aa431187010dd6 0x200c4e089471242 0xd541a988051016)) (q (w 0x9dc15c8c530d1a 0x22d42fa84c10986 0x224c13b803509b6 0x22b435c82771716) (w 0xc9a016c8930082 0xc6c18e83150eda 0x2e2c40283c90782 0x126346899b18a6)))) (q (q (q (w 0x338c40c8f0d0561 0xb74629834b1d7e 0xea421981d480bb 0xc743f786e50a66) (w 0x251c376870104fe 0xd4c31187970eba 0x2014405880306aa 0x17434789c7100e)) (q (w 0x1ae42fa80491152 0x1264498041115a 0x21441f6800f0479 0xac415a82f5030e) (w 0x3c343be86e50e9e 0x206438086eb106e 0x188c3a189470d06 0x3afc1aa835319c6))) (q (q (w 0x271c403880b0696 0x13041a8805d0d1e 0x21fc02484bb0986 0x224c45a88ad005a) (w 0x74457400f8082 0x1163118044805b 0x1bc44dc85a50d59 0x1a3440289db1382)) (q (w 0x24442f2404989da 0x125c0c383dd1936 0x3c3402788a7056a 0x20642d786590072) (w 0x1b44454849912a6 0x15bc2b98c750b82 0x26644a387c50ad6 0x43c086865513c6)))))))) (q (q (q (q (q (q (q (w 0xd6c402880b101a 0x7a4629868d0696 0xa0c30b86230c4a 0xc4c45a804910d2) (w 0x21fc51c8041115a 0x31540af405d916a 0x22d4189804900ba 0xb400e800f0c96)) (q (w 0x11fc59b8648803b 0x2f340d78aa30bca 0x1d744a389210fde 0x202c40187010e0a) (w 0xd641ab8623100a 0x9bc4e388070d1e 0x22b435c887f113a 0x271a024c00b0082))) (q (q (w 0x2c841a5803d1702 0x1763258c8102be 0x314c14b804514f1 0x17445580350d1a) (w 0x22d400e82950092 0x22b42fa800f005a 0x11846d2400f8082 0x38bc35b836b0d96)) (q (w 0x18a436a80b10c96 0x17445188dd2803b 0x8bc11480b31b66 0x192c020812506da) (w 0x1b5400e86290162 0x22ca00ec62914e6 0x3e005801d001e 0x186200ec3f302b5)))) (q (q (q (w 0x1c4398402d9d0e 0x2fbc34640459d1e 0x17631487168093 0x196499853516f1) (w 0x149a035c00b0be5 0x2c292406f8016 0x1e600586e280e7 0x2e3203fc00b061d)) (q (w 0x2c56040818016 0x4e0058012811b 0x39d204ac00b1ddd 0x2c01040978016) (w 0x1042c680788017 0x183c009824b0cf2 0xb6a010cf430c9e 0x1e421c8679049e))) (q (q (w 0x1e433c409b9d0a 0x1c46628094813f 0x444220802b008a 0x92c13382650c22) (w 0x4c04d80790cf2 0x163401086870ba2 0x168c2cf841b0082 0x122010cf430c9e)) (q (w 0x86010804b0c2e 0x193c010862900c9 0x17444940219e86 0x81c44940458042) (w 0x3d0c32780210c22 0x17601088928093 0x310429d824f013d 0x104009804900ba))))) (q (q (q (q (w 0x1147a1864f0b1a 0x15405588b48093 0xd1c1a4834b06ee 0x1bec66d820701e2) (w 0x2d0c30b8f430ad6 0x8444980450092 0x29c17d82d68043 0x121420983f6808b)) (q (w 0x1b6c013404989ee 0x1852013c5ef0de6 0x97434387b50766 0x6e43f2804504aa) (w 0x29c5dc8c8b17be 0xdc1c582d480bb 0x1961448629191a 0x19dc3328629145d))) (q (q (w 0x1c0c36f80370926 0x1bcc00a80db095e 0x2b4c5d840718bde 0x18c215803307ba) (w 0x54a031c0150bde 0x5540518a5501b2 0x126425385bf006e 0x203450287c500c6)) (q (w 0x514276868d1006 0x1c445781631156 0x1c62f786f3002a 0x302c3228647172d) (w 0xf9c4018a05122e 0x2ecc032409b8d1a 0x224c3b4838b1162 0x200c4568b931322)))) (q (q (q (w 0x12cc3468ccd100a 0x229c03885131152 0xae416e88b70136 0x22bc09380311702) (w 0x20dc05184db09da 0x2ab2018c09705de 0xb540d3863904da 0x355c70984bb0456)) (q (w 0xc402088ad0daa 0x20dc051803305ba 0x22b2018c09705de 0x17dc45640658a7a) (w 0x2c847a1868d116e 0x25c0dc80a709ee 0x124401b409f9702 0x144c45440a982a2))) (q (q (w 0x13b44558b6f00c6 0x28c01b84a7123a 0x1bcc0b18063810e 0x7ac0f681768147) (w 0x25c5c080a3002a 0x21a4177883705ba 0x1ab432e852e8147 0xa2420188ad0976)) (q (w 0x27043cb8bed1126 0x2fb404e88b5012e 0xc445a868d100a 0x20dc0b184ed1156) (w 0x2e0404b886905de 0x2e0404b81b9006e 0xeec54240318146 0x28145d583dd084e)))))) (q (q (q (q (q (w 0x22a440288031332 0xb740198bb10a26 0x22ac00a84ed0d1a 0x129c177883702c6) (w 0xc44348b81012e 0xb7405181b900c6 0x21a4177883702c6 0x2e042f78b81012e)) (q (w 0x2edc577867a8063 0x4c499854d04d2 0x15c445888ad0c52 0x251c08188b714de) (w 0xf74457868d1016 0x20dc0538b8109ee 0x21a4276809705de 0xb5a009c0310ad6))) (q (q (w 0x22d4782828915ee 0x29c27b83dd0026 0x25c16e856b09da 0x20144e082ef106e) (w 0x21a4346880b128e 0x18e00780068027 0x224c03180cd116d 0xbbc04b86a717da)) (q (w 0x1a344018991100a 0x18e0098869115e 0x1f644db86470259 0x24cc3a481f0813b) (w 0x16ec24d809d115a 0x1f1415c83130b72 0x2c6c4588629101a 0x22bc34688031322)))) (q (q (q (w 0x1834343834c813b 0xddc04d86391156 0x224c3608b330d7a 0x2c6c4588629013a) (w 0x18c45a8103116e 0x2e0404b82b905ba 0x200c4c882ef106e 0x22bc01888a70d1a)) (q (w 0x30ba031c01310d2 0x26e76186bd0c72 0x26c45b86d50e7d 0x26e4498bed116a) (w 0xa2456480a91b8d 0x12441fd8d010136 0x25c16e8d1100c6 0x201417788371702))) (q (q (w 0xc434688031322 0x2bf2031c01310d2 0x10412388b70a46 0x328c52488ad097e) (w 0x25c15c83e713ca 0x2644405894705de 0x229c3468803140a 0x4c43488af0062)) (q (w 0x1141bb809e813b 0x22bc5c080971b8e 0x11643482ef106e 0x274456864500a9) (w 0x202c4a38ca308ee 0x229c3468803140a 0x14b2018c8af0062 0x181a02ac8ad06a2))))) (q (q (q (q (w 0x10bc02a80410042 0x13dc34382890136 0x22ac0538a29008a 0x264400980630062) (w 0x1a3440288030f2e 0x21a41778837012e 0x862a188ac8027 0x472018c2890d89)) (q (w 0x16a400e4041851e 0x1165ef8e88803b 0x20a014c0290c6d 0xc1f640558c82) (w 0x20e22088ac80c7 0x22b204dc4491159 0x111c456409d8b3e 0x28e2a088ac813f))) (q (q (w 0x22b2054c5451159 0x153445640ab8b1a 0x2ce07b88ac8163 0x22b205bc0f11159) (w 0x152c45640b98a9e 0x31e2a388ac8187 0x16b2064ce7b1159 0x14a407f40cb8a52)) (q (w 0x346294844a819f 0x2206bc52901f9 0x14a42d940098a52 0x15627d805481b3) (w 0x2ee206dc57701f5 0x38f445540dd97be 0x38e1ee8c8b0ce2 0x1a425d85170285)))) (q (q (q (w 0x1cf40008afc81cf 0x2792000c5e5048e 0x91c0a085890a46 0x264407388b70b36) (w 0x202c4018789128e 0x38c04085b70d1a 0x2e0443482ef106e 0x1392073c013012e)) (q (w 0x200c4a38a050002 0x20dc071868d1016 0x1c4445484b30b12 0x22a2000c4710afe) (w 0x22dc0008dad0b56 0x1c433283bb004e 0x12bc2168ce50926 0x17bc00a86710a32))) (q (q (w 0xb7426d80e7114e 0x20dc071808111fa 0x25c5c0886905de 0x2b8436140018026) (w 0x89445b83770c76 0x374458856b0b2e 0x22ac02e8bb9014e 0xbbc41b80e30002)) (q (w 0x21a400980971702 0x350412c80ec8003 0x2f7c6ca8036802b 0x1cfc08140278a02) (w 0x147c41b405d8daa 0x16e02d8c2a80e3 0x18fc372816f0bc5 0xfac1f4875d0756))))))) (q (q (q (q (q (q (w 0x56438084bb1946 0x22c430d861d0ada 0x1a46478ca10116 0x28144058947100a) (w 0x1a3440687c51006 0x1042040c837115e 0xb4416b80d303a6 0x29f42718057010e)) (q (w 0x20144018999140a 0x382045c2f70502 0x1e5c3ae8bf304fa 0xfa41e085aa812f) (w 0x12ec045868c81a7 0x1b542b5892300d2 0x29cc08181251852 0x242c21b408b8c2e))) (q (q (w 0x9f413f87970a5a 0x18743468b8b100a 0x1dc04588cf112e 0x389408186d50ad6) (w 0x25a03bc0690976 0x3434045c8050782 0x187430d84bb0d1a 0x15b400388a311e6)) (q (w 0x234c0348f1711da 0x20403b8007124e 0x22c44c40779e2e 0x15ac1b1868d1336) (w 0x40c539858f1192 0x237c30d861d1c4a 0x1a435c807711b6 0x5a03bcf170c2e)))) (q (q (q (w 0x17fc29681f50982 0x2060a580ce802f 0x1db419485f90a61 0x14ac00b408b8f2e) (w 0x5e3cb870d0116 0x7d40c681af02e1 0x11cc04e80368117 0x294c1d48a6e812f)) (q (w 0x386486878d0bfe 0x1b611a829100d9 0x3252060c5710181 0x2b636a8103015a) (w 0x2e3da800b1e29 0x28e05180a90055 0x1e44780071145 0x200c4c885710199))) (q (q (w 0xab4041802a819b 0x3241a340e38c1a 0x1772073c6870ba2 0x3a61c186470362) (w 0x3ae04d85d10c19 0x1c3c6c3871f0131 0x114c06440999222 0x184a076c0b701d6)) (q (w 0x174422a40838106 0x12a077c6870ba6 0x1a3402540f19e56 0x3de1b18cce81eb) (w 0x3e62ba84ed1439 0x3dc02580fb8d72 0x3c4562855305ba 0xaec01a40fd80b2))))) (q (q (q (q (w 0x2b1445b887f00d2 0x3f607e805901e2 0x1a207fc3690961 0x22dc45580f500a6) (w 0xb7407b80fd01f6 0x3c42a98ac509da 0xbc2029c04b00b2 0xabc03e802b033e)) (q (w 0xb741b586430562 0x14e02580530502 0x14a03ecddf1ba5 0x1d404a40538ab6) (w 0x26ac1418241011a 0x18a410084dd0d66 0x206478682b480eb 0xa8c04084f081e3))) (q (q (w 0x107c74283f30032 0xa0427d88191e1a 0x26dc64988d88033 0xad40cf809481ef) (w 0x181c2b888b6812b 0x1a444018991115e 0x14c02585530632 0xad40ce809481f7)) (q (w 0x200c4c88220812b 0x3f6457868f0aea 0x3b3a07dce2501f5 0x377c5b48db3088a) (w 0x240a941058ba2 0x59403a80b50732 0x32c4d5855d020a 0x3f2004c5530632)))) (q (q (q (w 0xc64025805300ea 0x2b6c03ac0fb0aa6 0x18c41008e870ba2 0x200205ac0fb1356) (w 0x6240048ebb06e2 0x1cc26c802d19de 0x18c4100855b0aa6 0x13c03e40099356)) (q (w 0xc614086c90062 0x33c27b80331a01 0x3a1415180310102 0xad42d78819044e) (w 0x2d400480750502 0x18c4100855d0632 0x1f2004c0fb1356 0x1b2433f80d701a2))) (q (q (w 0xa0c5a082030052 0x264407b88b68063 0x15d4019c6951006 0x41405287f4809f) (w 0x13c07284ff07aa 0x190c07f801b0062 0x12c029800900f6 0x156c2ae83190aa6)) (q (w 0x2671289ab01f6 0x32fc35e857111b1 0xddc58885748037 0x1ce02688ae809f) (w 0x21fa03ac6a30eb9 0x3bc450288af009a 0x13402a8688809b 0x240258e870ba2)))))) (q (q (q (q (q (w 0x1ac410085530632 0x1ca026c0fb09ba 0x21fc34a8803140a 0x14c026809500aa) (w 0x26ac18c80090096 0x89c078404d8aa6 0x14b431c842f0c22 0x22dc25d857f0036)) (q (w 0xc6400480191156 0x137435882010aba 0x200c4c888050f2e 0x13414089ab0d1e) (w 0x14c025855301f6 0x4fc06a401b9c4a 0xa8c04080cf09ea 0xc41e68033198a))) (q (q (w 0x15742ad819d09b2 0x13c2a983191356 0x144c321804b00a6 0x3ec03d82b5070e) (w 0x6c0048641039e 0xa8c06f89fe8063 0x22bc4558c8f010e 0x20144018797140a)) (q (w 0x3b92019c0690d2a 0xcc00e840d01a2 0x1ac40ce84d9079a 0x1a42a989ab0ab6) (w 0x144c32082b50062 0x3ec26e801b00f6 0x24a402580530012 0x3b40598dde8013)))) (q (q (q (w 0x154c3d983188037 0x4c4d38ec3003b 0xc602580090aa6 0xddc31c86b302f1) (w 0x264400e86c10d7a 0x1b6431486911006 0x242a980130062 0x29e200ec8b70096)) (q (w 0x8543cc8dd50c4e 0x2f0476385f503e6 0x278c3a989910f8a 0x9c44028803101a) (w 0x21a444988a701ea 0x1a9c00987b3115e 0xc6400e80090aa6 0x22aa018c8b70096))) (q (q (w 0xc64434889311ca 0x4c00e8691100a 0x51a019c0090aa6 0x9c445784fb042a) (w 0xcc18c88691126 0xc400485530026 0x6cc00ec04b003a 0xce0c689828063)) (q (w 0x1362618bbd121d 0x18f421a861b002d 0x28d41a5804d0ade 0x22c404587a30daa) (w 0x1db4407887f115e 0x1d740348bc50e1a 0x375440589471126 0x1a3c40289e30ea6))))) (q (q (q (q (w 0x744348031161e 0x3c00485530026 0x17401a4017803a 0x1a400b889304e2) (w 0x24018801d10d2 0x9cc00240098096 0x5e00488a8800b 0xea00ec4b51721)) (q (w 0x42c5b780930dda 0x13ba018ca050966 0x12d403340358156 0x2e4c25a80208077) (w 0x21a40008695100a 0x5c4b085591126 0xd8c35b40218096 0x24344da8b8a809b))) (q (q (w 0x14e01088ae809f 0x15605c80b11b3d 0x29c0d38ccb09ed 0x376409540679a82) (w 0xc7c0fa8b6c80e7 0x2ff4039877301c2 0x26442f1897d048a 0x202c401870d128e)) (q (w 0x18ec3468ae7100a 0x15ec2be88a91162 0x843d9800900a6 0x11d405e85be80a7) (w 0x9f40188afd0746 0x2e44486877304fe 0x18d44e88bab0eba 0x92450289990966)))) (q (q (q (w 0x14c79040319322 0x2f5c4b2806280a7 0x278c3808cb10efa 0x12dc4058947100a) (w 0x5404b40738972 0x14c45b406780ce 0x84c02d40538096 0x2c426584cd0056)) (q (w 0x2c4641405b8172 0x6c1b182350172 0x62c540407d8c52 0xba46a6406380c6) (w 0x12e44908dd90132 0x15ec2bb857d096e 0x3a450e8b8b1006 0x21fc449868d04ee))) (q (q (w 0x1f44548575115e 0x1f602980210012 0x38c1b3820301cd 0x7a405c80b10056) (w 0x20631486bf0c72 0x201469d813b009d 0x13e34888031322 0x9bc0408383070a)) (q (w 0x22a4457887f10d2 0x1a44401899100a6 0x24010807d0026 0x2ccc69d8dd88103) (w 0x21a444982c31476 0x2c3c45488af10fe 0x264449080810aea 0x1f400986911006))))))))) (q (q (q (q (q (q (q (w 0x1f645b80210012 0xd1c10180b90055 0x6c058828906ce 0x174474240818c52) (w 0x69c2d8868905b6 0x284c05f40878faa 0x19ec4d2822d10a2 0x1bc3a284a1034e)) (q (w 0x13dc278804907ba 0x16c40158e850072 0x3ac03380b90162 0x287431c856b09da) (w 0x2ccc45486290d7e 0x200c4c8859b115e 0x1a344058947116e 0x8402980811126))) (q (q (w 0x21a01cc2810012 0xddc14084ed0d76 0x18c4da805a80df 0x56416a82f510a2) (w 0x19c2d888371d0a 0xc431c88ab01d6 0xe41bb806f0d7a 0x266445482b90c52)) (q (w 0x243440687c5100a 0x251c2cd870f0f02 0x264459987591016 0x22bc004868d1006) (w 0x20444988b70042 0xbc201cc28100a6 0x2e405886b3084a 0x22dc50e84ed00ce)))) (q (q (q (w 0x84346880b128e 0xb74140805300aa 0x1aec17340558072 0x614178405b86ee) (w 0x18e445580eb00ce 0xddc02d86bd0062 0xa0401c82dd00aa 0x22bc45482b90c52)) (q (w 0x166c40687c5100a 0x251c45b88031322 0x84029868d1016 0x9c402740318012) (w 0x1d64018801310d2 0x1a3440189911666 0x22a445b88af1126 0x84004807d0102))) (q (q (w 0x1272018c04b00a6 0x14b41248583074a 0x26443e285c90996 0x203404889990f2e) (w 0x15c425a88051006 0x2445488af0d1a 0xc402985f50042 0x1b2018c04b116e)) (q (w 0x1344f08e5d0232 0xf4a01cc3630506 0xc40348017096a 0xe601886d50072) (w 0x28143e282d100e1 0x200c406818700ae 0x1dc3468a790e5e 0x17403488af1156))))) (q (q (q (q (w 0x258401c8031002e 0xe400780308073 0x28ec15040398096 0x132c13782f300be) (w 0x200c00e887f0d26 0x22a401d84b50ea6 0x1a434888051332 0x24353801310d2)) (q (w 0x2601c80210062 0x9d420580d31739 0x2b42b5875d04e2 0x12d4007805d0206) (w 0x21a44cc80690076 0x281400b80310072 0x4c34888051006 0x12c00480390042))) (q (q (w 0x4e04787728013 0x2e2c63d84b70131 0x22d200bc2770eb2 0x2ac278401d8012) (w 0x1a3401f88048043 0x30ac14d89828063 0x1c045eb8b8b04ea 0x63c4f185931ce2)) (q (w 0x4ec34688051382 0x6a01cc695100a 0x18200dc0b71686 0x31457e819305da) (w 0x9d460f847d09ca 0x2e2c604863504de 0x27040c78a050ea6 0x2644691859b100a)))) (q (q (q (w 0x1a3440589471006 0x1b941e580328077 0xce01187010ef6 0xca01fc359138d) (w 0x13a2019c4bd097e 0x11f429686e50752 0x1e5c2bf8b390e02 0x30244e0818f18fa)) (q (w 0x287409b89e4809b 0xbbc008404f8b12 0x4bc5e1803f0dfa 0x1794027847d0e16) (w 0xf9c01d84bd097e 0x20144e0818f0f12 0x200c4c88d230b36 0x46346880b128e))) (q (q (w 0x21a400e80010071 0x1a01cc04b1152 0x200c3ae8a3b04de 0x7da003c009100a) (w 0x1aac4ad86bf062e 0x1c344c885d70eee 0x6ac0d489e31382 0x27a402888051006)) (q (w 0x212c6c9868f0faa 0x14678b887b10ea 0x1f2c4028a4710b9 0x740288f170d1e) (w 0x4e0098c9280a3 0x12ec3ae82750099 0x44019803a809b 0x131c67c88ab0023)))))) (q (q (q (q (q (w 0x31f44e0818f0b6e 0xe2401284d88067 0x7a40e48045034e 0x1d3c6ef887f04c6) (w 0x484375812705c6 0x185c1dd8893007e 0x278c0c98abb0bb6 0x348c4e0818f17da)) (q (w 0x214400484f918fa 0x251c3a180390066 0x200c49089911016 0x21a4028868f100a) (w 0xa92012c8b7003a 0x166c63e847d176a 0x271a019c9c108ba 0x2014019803b86aa))) (q (q (w 0x200c4c8880b128e 0x87c2ec40518d1e 0x112029c6250d56 0x377c5b8887f007a) (w 0x11f4093858505c6 0x13459c88b11156 0x1444348893148e 0x27040298a051242)) (q (w 0x251c2cd880513c6 0x1a3c40189911016 0x9401c88b70e22 0x63c0084025803a) (w 0x1a3c4028c7d1382 0x1c34a4011807e 0x3c03488df0976 0xe443486850012)))) (q (q (q (w 0x1d2003c0250db6 0x278c4e085d90a6e 0xf64348069135a 0x3c5c01e812907ad) (w 0x9400786db000e 0x9604f8064800f 0x4446c403d812e 0x130421d85308023)) (q (w 0xe84204872c808b 0x1d7408a80050036 0x2fb4449887f0512 0x6c1ba40058012) (w 0x2dc41448005008a 0x224c43f83770266 0x15f43608b1b1162 0xb8c5f6859b0f2e))) (q (q (w 0x264440589470242 0x1e4438288031242 0x278c0298c7d0046 0x2434788051382) (w 0x2f4a002c03f115e 0x15f42df88ab009e 0x48464280050022 0x131c0298c7d007e)) (q (w 0x1f1440289c113c6 0x202c4a3859b101a 0x22d434788031322 0xe445b88690012) (w 0x3c0f24005800e 0x19aa002c009000a 0x244514007801e 0x8e00488fa8023))))) (q (q (q (q (w 0x234a01cc00911d9 0x24447403f8012 0x1360048078808b 0xaa004c00918cd) (w 0x36c455404f8186 0x15e1c58ca680ab 0x270455f8b330241 0xce55f803280b7)) (q (w 0x28a02ec5890989 0x4002405f8406 0x1614a80018096 0x22dc457815d0d19) (w 0x260a030c01d1126 0x1cac1d3804303f2 0x1c1c02380890e96 0x2ccc6a68925005e))) (q (q (w 0x24844db89d5193a 0x2014401876d1322 0x2413b80e90d1e 0x440118039008a) (w 0xbe38880608013 0x224c0178051116d 0x16c457402f803a 0x264440589471126)) (q (w 0x270435486251006 0x7434788b7100a 0x3c5c6ef867c8073 0x37ec01340438c2e) (w 0x14042f784af0d6a 0x61c69089c6804f 0x229c1e38a8109a2 0x20144cc82f5004e)))) (q (q (q (w 0x3a6a013c0010d1e 0x1ad401a80211bbe 0x1cc3ce40478a02 0x271c42888a706aa) (w 0x14c26d8027008e 0x201c30b89e31382 0x22a4347880518fa 0x224c4038f1700a2)) (q (w 0x9e45b8039005e 0xe602380a91685 0x162a013c0270039 0x155c356404798ba) (w 0x27540234063800a 0x26444908b551886 0x12d4023c37d04ee 0x1a3c40288030eba))) (q (q (w 0xfc02285b704ee 0x136c00880230012 0x21fa004c027005e 0x1174028805b008e) (w 0x200c4e089471322 0x136c34788051016 0x22dc01380091126 0x17401d81208013)) (q (w 0x14c00488931156 0x251c40289e31382 0x1a3c40189911016 0x302004c01d116e) (w 0x1c0044011800a 0x27422f4007803a 0x7e00f80008013 0x251c4c880331125))))))) (q (q (q (q (q (q (w 0x201440588031382 0x22dc38880238d1a 0x35fc01a402780c2 0xbe01c85011162) (w 0x5ac50e8135064d 0x4840cb8bb50006 0xf1422e8abf0b22 0x278c44988a912ca)) (q (w 0x251c402876d1382 0x1a3440189911016 0xbc001c8a7000a 0x70c346880b128e) (w 0x18445b80270046 0x1746248120800b 0x224c45588a908ba 0x251c4c889991382))) (q (q (w 0x1a34402880b1006 0x740138005116e 0x400a80dc800b 0xa9c1198dac802b) (w 0x2b62011c0010c86 0x11743ac805d18fa 0x27044cc88931152 0x201440189910b0e)) (q (w 0x22ac011801d0d1a 0x1417888b7002a 0x13ba002c00700c2 0x39474783ad1df2) (w 0x164795801f09fe 0x5a00ac001000e 0x2442bd89911242 0x1a3450e88051006)))) (q (q (q (w 0xba444988af10fe 0x136c00a88a9000e 0x171402180ae802b 0x12c42b585990b8e) (w 0x36b41d684ef04d2 0x1ccc03d80e51d1e 0x8200bc0010a0a 0xc33885ef0142)) (q (w 0x70c17488a90062 0x16400e80170a0a 0x400380151e56 0x5607c88b68007) (w 0xeec1a582990955 0x3a3c6d684d90962 0x3cac399807b0a1e 0x7f4000801d00b2))) (q (q (w 0x15d445b8003002a 0x2001c007000a 0x345c53c40058bd2 0x72003c001188a) (w 0xe001800f11f2 0x564cc89c100c5 0x287401b856b0049 0x6c4e983770716)) (q (w 0x20a00bc0010006 0x1dd42e983610c56 0x14071401f8412 0x16305809b0c0a) (w 0x6c0808c55002d 0x66c02040178006 0x5c47c40218002 0x18e40024025916e))))) (q (q (q (q (w 0xe7c35f8065029a 0xa444e9837713ae 0x6c1418c55046a 0x1a3440189910006) (w 0x6c00f40058002 0xc002801f8002 0x9445b88f9004f 0xc4454402f803a)) (q (w 0xa0c62a8c268063 0xce00083010006 0xcc01ac0bb0061 0xa2017c01d005e) (w 0xac74c819d0192 0x136406180c7079a 0xa6000807b0a26 0xa0c1a680091c21))) (q (q (w 0x22ba004c00105ee 0x1a34454800900aa 0x19aa004c0030052 0x24013cf2b004e) (w 0x31543214009805e 0xae01a80298002 0x2ec34780cd115d 0xbc004802b1e56)) (q (w 0x940134009916e 0x772012c02f116e 0xd043f185790cfe 0x271c1a58d2d070e) (w 0x3cac02680030506 0xbc004806b0052 0x2ec01280310002 0x6c02f82348013)))) (q (q (q (w 0xc629832d0696 0x3cac34888051382 0x8c01a40298002 0x342011c0250012) (w 0xd1c33f816d01ae 0x80c1a087e30d92 0x15542a8832d06be 0x1a3c40289c11b5a)) (q (w 0x479580030506 0xbc01180250012 0x2401a8028804b 0x74012802f0046) (w 0x8e00788f88013 0x2004c01d0012 0xa0c000402585ea 0xae1b080008053))) (q (q (w 0x2017c08d0001 0x8d400040318482 0xd678680008067 0x2016c02d0001) (w 0x3c4000403981de 0x600c80008077 0x3c5c001803108d9 0xb5401a82c48033)) (q (w 0x2bd404285d10072 0x8601480250042 0x22dc0088dad115d 0x3c5c018868f13b6) (w 0x4a008c0190006 0x20dc45585831a46 0x240018313116e 0x22dc41b88ab0462)))))) (q (q (q (q (w 0x8402c40138012 0x4a010c0090006 0x200c4a38991140a 0x84009c68d1016) (w 0x3c00c8f170022 0x164403400f9e2e 0xa401280068023 0x240088003001e)) (q (w 0x116c00a4007801e 0x314c4cd88050446 0x12d400183130d1a 0x1a3440289c10d52) (w 0x40401e8036801f 0x46014802500ae 0x44002c005116d 0x46001801b003e))) (q (q (w 0x1c007c00f1151 0x22da008c011000f 0x4c00f8005002e 0x1647c80110006) (w 0x16002800700d1 0xac0198203009d 0x362003c0c70036 0x1ac33b8049090e)) (q (w 0x3cc5a180011bbe 0x206400582a3001a 0x240148971010a 0x2e0268003000e) (w 0x2cbc3f18387005d 0x271c30b834b0072 0xbc40018029100e 0x36002800900fe)))) (q (q (w 0xb2005c0050016 0xa44b880011032 0x155400680030012 0xc003800b09f2) (w 0xcc1c3803a8003 0xa4063801b0056 0xc00280010026 0x1400b80268003)) (w 0x23e4000800f116e 0x25801d0046 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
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
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1037,Z1800,Z2730⟩,⟨⟨(R Z469 u66 66),Z4065,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1246 121),(R u7 Z1978 7),(R u120 Z2911 120)⟩,⟨(R Z631 u69 69),Z1415,Z2254,Z3372⟩,⟨(R u65 Z835 65),Z1550,Z2395,Z3645⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3879,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1076 6),Z1841,Z2762⟩,⟨⟨Z504,Z4087,Z504,Z504⟩,(R Z1293 u58 58),(R (R Z2035 u8 8) u56 56),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u70 Z676 70),Z1440,Z2271,Z3427⟩,⟨(R (R Z894 u66 66) u114 114),Z1640,Z2420,Z3712⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4024,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1122 7),Z1886,Z2820⟩,⟨⟨Z548,Z4108,Z548,Z548⟩,Z1334,(R u57 Z2081 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z717 71),(R Z1476 u125 125),(R u110 Z2357 110),Z3509⟩,⟨(R (R Z950 u67 67) u115 115),(R u50 Z1701 50),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3759⟩⟩,⟨⟨⟨Z433,Z4046,Z433,Z433⟩,Z1163,(R u110 (R u70 Z1940 70) 110),(R u120 Z2890 120)⟩,⟨⟨Z590,Z4131,Z590,Z590⟩,Z1378,(R (R Z2191 u44 44) u59 59),(R u120 Z3307 120)⟩,⟨(R (R Z789 u72 72) u96 96),Z1513,(R u110 Z2377 110),Z3575⟩,⟨Z993,(R u51 Z1749 51),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,(R (R Z1824 u44 44) u52 52),Z2739⟩,⟨⟨Z477,Z4069,Z477,Z477⟩,(R u121 Z1255 121),(R u71 Z1994 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u6 Z641 6),(R Z1422 u96 96),Z2258,Z3380⟩,⟨Z847,Z1571,Z2401,Z3656⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3883,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),Z1849,(R u120 Z2781 120)⟩,⟨⟨Z512,(R (R Z4091 u32 32) u96 96),Z512,Z512⟩,Z1298,(R u120 Z2045 120),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R u7 Z688 7),(R Z1453 u61 61),Z2276,Z3445⟩,⟨(R u51 Z902 51),(R u1 Z1653 1),Z2425,Z3718⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4031,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1130 7),Z1895,(R Z2830 u56 56)⟩,⟨⟨Z557,Z4113,Z557,Z557⟩,(R Z1347 u59 59),Z2126,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z726 71),(R Z1480 u125 125),(R u110 Z2361 110),Z3522⟩,⟨(R Z973 u52 52),(R u50 Z1710 50),Z2466,Z3775⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4050 u32 32) u96 96),(R Z442 u2 2),(R Z442 u2 2)⟩,(R u120 Z1202 120),(R u70 Z1947 70),(R u120 Z2894 120)⟩,⟨⟨(R Z602 u5 5),Z4142,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1385,(R Z2196 u59 59),Z3319⟩,⟨(R u1 Z795 1),Z1525,(R u110 Z2381 110),Z3581⟩,⟨Z1000,(R u51 Z1760 51),(R (R u51 (R Z2620 u49 49) 51) u59 59),Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3866,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1056 u69 69),Z1829,(R Z2750 u125 125)⟩,⟨⟨Z484,Z4076,Z484,Z484⟩,(R u121 Z1261 121),(R u71 Z2002 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z656 u46 46),(R Z1427 u96 96),Z2263,Z3386⟩,⟨(R u50 Z858 50),Z1576,Z2411,Z3670⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4016,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1099 70),Z1860,Z2788⟩,⟨⟨(R Z521 u67 67),(R (R Z4097 u32 32) u96 96),(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1318 u122 122),(R Z2059 u72 72),(R u110 Z3198 110)⟩,⟨(R u7 Z697 7),Z1457,(R (R Z2300 u46 46) u61 61),Z3469⟩,⟨(R u51 Z916 51),(R u65 Z1676 65),Z2431,Z3724⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z4035 u32 32) u96 96),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1146 71),(R u6 Z1909 6),(R u120 Z2840 120)⟩,⟨⟨Z570,Z4120,Z570,Z570⟩,Z1360,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z732 71),Z1488,(R u110 Z2366 110),Z3563⟩,⟨Z978,Z1730,(R u121 Z2531 121),Z3782⟩⟩,⟨⟨⟨Z453,Z4054,Z453,Z453⟩,(R u57 Z1223 57),Z1958,(R u120 Z2902 120)⟩,⟨⟨Z616,Z4159,Z616,Z616⟩,Z1395,(R (R Z2219 u105 105) u123 123),Z3331⟩,⟨(R Z814 u49 49),(R Z1530 u96 96),Z2385,Z3602⟩,⟨Z1004,Z1774,Z2693,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3875,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1069 6),Z1835,(R u50 Z2758 50)⟩,⟨⟨(R Z496 u3 3),Z4080,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1275,Z2011,Z3097⟩,⟨(R u110 (R u70 Z668 70) 110),Z1431,Z2267,Z3415⟩,⟨Z872,(R Z1582 u96 96),Z2415,Z3703⟩⟩,⟨⟨⟨Z368,Z4020,Z368,Z368⟩,Z1105,(R Z1874 u5 5),Z2806⟩,⟨⟨(R Z526 u67 67),Z4102,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1322,(R u57 Z2074 57),Z3211⟩,⟨(R u7 Z704 7),Z1465,(R u110 Z2311 110),Z3491⟩,⟨Z929,(R Z1687 u105 105),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3739⟩⟩,⟨⟨⟨Z424,Z4039,Z424,Z424⟩,(R u71 Z1153 71),(R u6 Z1921 6),(R Z2858 u115 115)⟩,⟨⟨Z577,Z4124,Z577,Z577⟩,(R Z1373 u123 123),(R (R Z2167 u105 105) u122 122),Z3296⟩,⟨Z752,Z1500,(R u110 Z2371 110),Z3569⟩,⟨Z986,(R (R Z1744 u66 66) u114 114),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3787⟩⟩,⟨⟨⟨Z460,Z4061,Z460,Z460⟩,(R u57 Z1231 57),(R u7 Z1973 7),(R u120 Z2907 120)⟩,⟨⟨Z625,Z4166,Z625,Z625⟩,Z1405,Z2250,Z3339⟩,⟨(R u65 Z828 65),Z1545,Z2389,Z3620⟩,⟨(R Z1027 u5 5),(R (R Z1796 u67 67) u115 115),Z2710,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1039,Z1803,Z2733⟩,⟨⟨(R Z472 u66 66),Z4066,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1249 121),(R u71 Z1988 71),(R u57 Z2928 57)⟩,⟨Z633,Z1416,Z2255,Z3373⟩,⟨(R u65 Z837 65),Z1552,Z2396,Z3651⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3880,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1077 6),Z1843,(R u50 Z2770 50)⟩,⟨⟨Z506,Z4088,Z506,Z506⟩,(R Z1294 u58 58),Z2038,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u110 (R u70 Z677 70) 110),(R Z1450 u61 61),Z2272,Z3437⟩,⟨(R (R Z895 u66 66) u114 114),(R u1 Z1644 1),Z2421,Z3713⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4027,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),Z1889,Z2821⟩,⟨⟨(R Z550 u44 44),Z4110,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1344 u59 59),(R u57 Z2083 57),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u71 Z720 71),(R Z1477 u125 125),(R u110 Z2358 110),Z3512⟩,⟨Z951,Z1704,(R u110 Z2462 110),Z3760⟩⟩,⟨⟨⟨Z434,Z4047,Z434,Z434⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u70 Z1941 70),(R u120 Z2891 120)⟩,⟨⟨Z596,Z4132,Z596,Z596⟩,Z1379,(R (R Z2193 u44 44) u59 59),(R Z3313 u96 96)⟩,⟨(R (R Z790 u72 72) u96 96),Z1514,(R u110 Z2378 110),Z3577⟩,⟨Z994,Z1751,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),(R (R Z1825 u44 44) u52 52),Z2745⟩,⟨⟨Z478,Z4072,Z478,Z478⟩,(R u121 Z1257 121),(R u71 Z1997 71),Z3052⟩,⟨(R u6 Z644 6),(R Z1423 u96 96),Z2259,Z3382⟩,⟨(R u50 Z849 50),Z1572,Z2404,Z3658⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3884,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1093 70),Z1850,(R u120 Z2782 120)⟩,⟨⟨Z513,(R (R Z4092 u32 32) u96 96),Z513,Z513⟩,Z1307,(R u120 Z2049 120),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u7 Z691 7),(R Z1454 u61 61),Z2294,Z3446⟩,⟨(R u51 Z905 51),(R u1 Z1655 1),Z2427,Z3719⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4032,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),(R Z1900 u69 69),(R u120 Z2834 120)⟩,⟨⟨Z559,Z4114,Z559,Z559⟩,(R Z1348 u59 59),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z727 71),Z1481,(R u110 Z2362 110),Z3524⟩,⟨(R Z975 u52 52),(R Z1715 u2 2),(R u110 Z2472 110),Z3776⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4051,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1210 u72 72) u96 96),(R u110 (R u70 Z1949 70) 110),(R u120 Z2896 120)⟩,⟨⟨Z610,Z4144,Z610,Z610⟩,Z1389,Z2203,Z3320⟩,⟨(R u1 Z798 1),Z1526,Z2382,Z3589⟩,⟨Z1001,(R u51 Z1763 51),(R u120 Z2690 120),Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3868,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1057,Z1830,(R Z2751 u125 125)⟩,⟨⟨Z490,(R (R Z4077 u32 32) u96 96),Z490,Z490⟩,Z1263,(R u71 Z2003 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u70 Z661 70),Z1428,Z2264,Z3388⟩,⟨(R u50 Z860 50),Z1578,Z2412,Z3689⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4017,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1100 70),Z1863,(R u120 Z2793 120)⟩,⟨⟨(R Z522 u67 67),(R (R Z4099 u32 32) u96 96),(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1319 u122 122),(R u57 Z2067 57),(R u110 Z3200 110)⟩,⟨(R u7 Z700 7),Z1459,(R (R Z2301 u46 46) u61 61),Z3472⟩,⟨(R Z919 u3 3),(R u65 Z1679 65),Z2432,Z3733⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4036,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1148 71),(R u6 Z1912 6),(R u120 Z2841 120)⟩,⟨⟨Z574,Z4121,Z574,Z574⟩,(R Z1370 u123 123),(R u110 Z2154 110),Z3291⟩,⟨Z735,Z1490,(R u110 Z2367 110),Z3564⟩,⟨Z980,(R Z1741 u66 66),(R u121 Z2532 121),Z3783⟩⟩,⟨⟨⟨Z454,Z4055,Z454,Z454⟩,(R u57 Z1225 57),(R u7 Z1965 7),(R u120 Z2903 120)⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,(R Z1400 u32 32),(R (R Z2220 u105 105) u123 123),Z3333⟩,⟨(R u65 Z821 65),(R Z1531 u96 96),Z2386,Z3610⟩,⟨Z1013,Z1777,(R (R Z2697 u114 114) u115 115),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3876,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),Z1837,(R u50 Z2759 50)⟩,⟨⟨(R Z500 u3 3),Z4081,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1277,Z2016,Z3098⟩,⟨(R u70 Z670 70),Z1433,Z2268,Z3417⟩,⟨Z873,(R Z1583 u96 96),Z2416,Z3707⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4021,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1110,(R Z1875 u5 5),(R u51 Z2817 51)⟩,⟨⟨Z527,Z4103,Z527,Z527⟩,Z1325,(R u57 Z2076 57),Z3231⟩,⟨(R u7 Z706 7),Z1466,Z2317,Z3501⟩,⟨Z935,Z1693,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3756⟩⟩,⟨⟨⟨Z425,Z4040,Z425,Z425⟩,(R u71 Z1155 71),(R u6 Z1924 6),(R u120 Z2886 120)⟩,⟨⟨Z578,Z4127,Z578,Z578⟩,(R Z1374 u123 123),Z2170,(R u120 Z3298 120)⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1502 u32 32),(R u110 Z2372 110),Z3570⟩,⟨Z989,(R (R Z1745 u66 66) u114 114),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3789⟩⟩,⟨⟨⟨Z463,Z4062,Z463,Z463⟩,(R u57 Z1232 57),(R u7 Z1974 7),(R u120 Z2908 120)⟩,⟨⟨(R Z627 u69 69),Z4167,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,Z2251,Z3341⟩,⟨(R u65 Z830 65),Z1546,Z2390,Z3641⟩,⟨Z1032,(R (R Z1797 u67 67) u115 115),(R (R Z2721 u49 49) u61 61),Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3859,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1043,(R (R Z1820 u44 44) u52 52),Z2736⟩,⟨⟨(R Z473 u66 66),Z4067,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1251 121),(R u71 Z1991 71),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨(R u6 Z635 6),Z1417,Z2256,Z3375⟩,⟨Z840,Z1553,Z2398,Z3652⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3881,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),Z1847,(R u50 Z2771 50)⟩,⟨⟨Z507,Z4089,Z507,Z507⟩,(R Z1295 u58 58),(R u120 Z2040 120),(R Z3103 u123 123)⟩,⟨(R u110 (R u70 Z679 70) 110),(R Z1451 u61 61),Z2274,Z3441⟩,⟨(R (R Z896 u66 66) u114 114),(R u1 Z1647 1),Z2422,Z3715⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4029,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1127 7),Z1890,(R u51 Z2823 51)⟩,⟨⟨(R Z552 u44 44),Z4111,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1345 u59 59),Z2086,Z3247⟩,⟨(R u71 Z721 71),(R Z1478 u125 125),(R u110 Z2359 110),Z3515⟩,⟨Z954,(R u50 Z1705 50),(R u110 Z2463 110),Z3762⟩⟩,⟨⟨⟨Z437,Z4048,Z437,Z437⟩,(R u120 Z1193 120),(R u70 Z1944 70),(R u120 Z2892 120)⟩,⟨⟨Z599,Z4137,Z599,Z599⟩,Z1383,(R (R Z2194 u44 44) u59 59),Z3317⟩,⟨(R (R Z791 u72 72) u96 96),Z1516,(R u110 Z2379 110),Z3578⟩,⟨Z998,(R u51 Z1752 51),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3863,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1053 u69 69),Z1826,(R Z2747 u125 125)⟩,⟨⟨Z480,Z4074,Z480,Z480⟩,(R u121 Z1258 121),(R u71 Z1999 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u6 Z647 6),(R Z1424 u96 96),Z2261,Z3384⟩,⟨(R u50 Z854 50),Z1573,Z2409,Z3663⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3885,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),Z1851,(R u120 Z2783 120)⟩,⟨⟨Z516,(R (R Z4093 u32 32) u96 96),Z516,Z516⟩,Z1312,(R u120 Z2051 120),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R u7 Z694 7),Z1455,(R (R Z2297 u46 46) u61 61),Z3454⟩,⟨(R u51 Z907 51),(R u65 Z1670 65),Z2429,Z3721⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4033,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),(R Z1901 u69 69),(R u120 Z2835 120)⟩,⟨⟨Z561,Z4115,Z561,Z561⟩,Z1351,(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z729 71),Z1486,(R u110 Z2363 110),Z3545⟩,⟨(R Z976 u52 52),Z1721,(R u110 Z2477 110),Z3778⟩⟩,⟨⟨⟨Z450,Z4052,Z450,Z450⟩,Z1216,(R u70 Z1950 70),(R u120 Z2897 120)⟩,⟨⟨Z612,Z4145,Z612,Z612⟩,Z1390,Z2214,Z3321⟩,⟨(R u1 Z804 1),(R Z1528 u96 96),Z2383,Z3591⟩,⟨Z1002,(R Z1768 u3 3),(R u120 Z2691 120),Z3817⟩⟩⟩,⟨⟨⟨⟨Z187,Z3873,Z187,Z187⟩,(R u6 Z1060 6),Z1832,(R Z2752 u125 125)⟩,⟨⟨Z493,Z4078,Z493,Z493⟩,Z1269,(R u71 Z2004 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u70 Z664 70),Z1429,Z2265,Z3390⟩,⟨(R u50 Z863 50),Z1579,Z2413,Z3696⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4018,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1102 70),Z1866,(R u120 Z2794 120)⟩,⟨⟨(R Z524 u67 67),(R (R Z4100 u32 32) u96 96),(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1320 u122 122),(R u57 Z2070 57),(R u110 Z3204 110)⟩,⟨(R u7 Z701 7),Z1460,(R u110 Z2304 110),Z3486⟩,⟨Z925,(R u65 Z1682 65),Z2433,Z3735⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4037,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1150 71),(R u6 Z1915 6),Z2846⟩,⟨⟨Z575,Z4122,Z575,Z575⟩,(R Z1371 u123 123),(R u110 Z2156 110),(R u120 Z3292 120)⟩,⟨Z739,Z1491,(R u110 Z2368 110),Z3566⟩,⟨Z981,(R (R Z1742 u66 66) u114 114),(R (R Z2537 u114 114) u115 115),Z3784⟩⟩,⟨⟨⟨Z457,Z4058,Z457,Z457⟩,(R u57 Z1226 57),(R u7 Z1967 7),(R u120 Z2904 120)⟩,⟨⟨Z619,Z4161,Z619,Z619⟩,Z1403,(R Z2221 u123 123),Z3335⟩,⟨(R u65 Z824 65),(R Z1533 u96 96),Z2387,Z3611⟩,⟨Z1022,Z1783,Z2700,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3877,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1073 6),Z1838,(R u50 Z2760 50)⟩,⟨⟨Z501,Z4082,Z501,Z501⟩,(R Z1291 u58 58),Z2022,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u70 Z673 70),Z1434,Z2269,Z3422⟩,⟨Z876,(R Z1584 u96 96),Z2418,Z3708⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4022,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1116 7),Z1881,(R u51 Z2818 51)⟩,⟨⟨Z528,Z4104,Z528,Z528⟩,Z1330,(R u57 Z2078 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z709,Z1468,(R (R Z2328 u105 105) u125 125),Z3505⟩,⟨(R (R Z947 u67 67) u115 115),(R u50 Z1696 50),(R (R Z2459 u46 46) u64 64),Z3757⟩⟩,⟨⟨⟨Z428,Z4043,Z428,Z428⟩,(R u71 Z1156 71),(R u70 Z1935 70),(R u120 Z2888 120)⟩,⟨⟨Z579,Z4129,Z579,Z579⟩,Z1375,Z2181,(R u120 Z3301 120)⟩,⟨Z772,(R Z1505 u32 32),(R u110 Z2374 110),Z3572⟩,⟨Z990,Z1746,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3791⟩⟩,⟨⟨⟨Z466,Z4063,Z466,Z466⟩,(R u57 Z1234 57),(R u7 Z1976 7),(R u120 Z2909 120)⟩,⟨(R Z628 u69 69),Z1410,Z2252,Z3351⟩,⟨(R u65 Z832 65),Z1547,Z2392,Z3642⟩,⟨Z1034,(R (R Z1798 u67 67) u115 115),(R (R Z2722 u49 49) u61 61),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,(R (R Z1823 u44 44) u52 52),Z2738⟩,⟨⟨Z474,Z4068,Z474,Z474⟩,(R u121 Z1252 121),(R u71 Z1993 71),(R u121 Z2943 121)⟩,⟨(R u6 Z638 6),Z1421,Z2257,Z3376⟩,⟨Z845,(R Z1555 u32 32),Z2399,Z3653⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3882,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),Z1848,(R Z2777 u56 56)⟩,⟨⟨Z510,(R (R Z4090 u32 32) u96 96),Z510,Z510⟩,Z1296,(R u120 Z2043 120),Z3158⟩,⟨Z686,(R Z1452 u61 61),Z2275,Z3443⟩,⟨Z898,(R u1 Z1649 1),Z2424,Z3716⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4030,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1129 7),Z1892,(R u51 Z2824 51)⟩,⟨⟨Z556,Z4112,Z556,Z556⟩,(R Z1346 u59 59),Z2117,Z3257⟩,⟨(R u71 Z723 71),(R Z1479 u125 125),(R u110 Z2360 110),Z3519⟩,⟨Z972,(R u50 Z1707 50),(R u110 Z2464 110),Z3763⟩⟩,⟨⟨⟨Z440,Z4049,Z440,Z440⟩,(R u120 Z1196 120),(R u110 (R u70 Z1946 70) 110),(R u120 Z2893 120)⟩,⟨⟨(R Z601 u5 5),Z4139,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1384,(R (R Z2195 u44 44) u59 59),Z3318⟩,⟨Z792,Z1517,(R u110 Z2380 110),Z3579⟩,⟨Z999,(R u51 Z1754 51),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3810⟩⟩⟩,⟨⟨⟨⟨Z161,Z3864,Z161,Z161⟩,(R Z1055 u69 69),Z1828,(R Z2748 u125 125)⟩,⟨⟨Z481,Z4075,Z481,Z481⟩,(R u121 Z1260 121),(R u71 Z2000 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u6 Z650 6),(R Z1426 u96 96),Z2262,Z3385⟩,⟨Z856,Z1575,Z2410,Z3668⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4015,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1097 70),Z1852,Z2787⟩,⟨⟨Z519,(R (R Z4094 u32 32) u96 96),Z519,Z519⟩,(R Z1317 u122 122),(R u120 Z2054 120),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨(R u7 Z695 7),Z1456,(R (R Z2299 u46 46) u61 61),Z3463⟩,⟨(R u51 Z913 51),(R u65 Z1673 65),Z2430,Z3722⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4034,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),(R Z1902 u69 69),(R u120 Z2836 120)⟩,⟨⟨Z563,Z4118,Z563,Z563⟩,Z1354,(R (R Z2141 u44 44) u58 58),(R Z3261 u125 125)⟩,⟨(R u71 Z730 71),Z1487,(R u110 Z2365 110),Z3546⟩,⟨(R Z977 u52 52),Z1724,Z2486,Z3780⟩⟩,⟨⟨⟨Z451,Z4053,Z451,Z451⟩,(R u57 Z1220 57),(R u110 (R u70 Z1951 70) 110),(R u120 Z2899 120)⟩,⟨⟨Z613,Z4146,Z613,Z613⟩,Z1391,(R (R Z2217 u105 105) u123 123),Z3328⟩,⟨(R u1 Z806 1),(R Z1529 u96 96),Z2384,Z3598⟩,⟨Z1003,Z1773,(R u120 Z2692 120),Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3874,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1063 6),Z1833,Z2753⟩,⟨⟨(R Z495 u3 3),Z4079,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1274,Z2005,Z3096⟩,⟨(R u70 Z667 70),Z1430,Z2266,Z3413⟩,⟨(R Z866 u2 2),(R Z1581 u96 96),Z2414,Z3697⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4019 u32 32) u96 96),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1103 70),Z1869,(R Z2804 u114 114)⟩,⟨⟨(R Z525 u67 67),(R (R Z4101 u32 32) u96 96),(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1321 u122 122),(R u57 Z2072 57),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z703 7),Z1462,(R u110 Z2306 110),Z3488⟩,⟨Z926,(R u65 Z1685 65),Z2435,Z3737⟩⟩,⟨⟨⟨Z421,Z4038,Z421,Z421⟩,(R u71 Z1152 71),(R u6 Z1918 6),Z2847⟩,⟨⟨Z576,Z4123,Z576,Z576⟩,(R Z1372 u123 123),(R u110 Z2161 110),(R u120 Z3295 120)⟩,⟨Z746,Z1499,(R u110 Z2369 110),Z3568⟩,⟨Z982,(R (R Z1743 u66 66) u114 114),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3786⟩⟩,⟨⟨⟨Z459,Z4060,Z459,Z459⟩,(R u57 Z1229 57),(R u7 Z1968 7),(R u120 Z2906 120)⟩,⟨⟨Z622,Z4165,Z622,Z622⟩,Z1404,(R (R Z2222 u105 105) u123 123),Z3337⟩,⟨(R u65 Z826 65),Z1534,Z2388,Z3613⟩,⟨(R Z1025 u5 5),(R (R Z1795 u67 67) u115 115),Z2703,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3878,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1074 6),Z1839,Z2761⟩,⟨⟨Z503,Z4085,Z503,Z503⟩,(R Z1292 u58 58),(R (R Z2034 u8 8) u56 56),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u110 (R u70 Z674 70) 110),Z1439,Z2270,Z3425⟩,⟨Z882,(R Z1585 u96 96),Z2419,Z3710⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4023,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1120 7),Z1884,(R u51 Z2819 51)⟩,⟨⟨Z538,Z4105,Z538,Z538⟩,Z1333,(R u57 Z2080 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z714 71),Z1471,(R u110 Z2356 110),Z3508⟩,⟨(R (R Z948 u67 67) u115 115),Z1698,(R (R Z2460 u44 44) u64 64),Z3758⟩⟩,⟨⟨⟨Z431,Z4045,Z431,Z431⟩,Z1158,(R u70 Z1938 70),(R u120 Z2889 120)⟩,⟨⟨Z580,Z4130,Z580,Z580⟩,Z1377,Z2185,(R u120 Z3304 120)⟩,⟨(R (R Z786 u72 72) u96 96),Z1512,(R u110 Z2376 110),Z3574⟩,⟨Z992,Z1748,(R u51 Z2613 51),Z3792⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z4064 u32 32) u96 96),(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1235 57),(R u7 Z1977 7),(R u120 Z2910 120)⟩,⟨(R Z630 u69 69),Z1411,Z2253,Z3353⟩,⟨(R u65 Z834 65),Z1549,Z2394,Z3644⟩,⟨Z1035,Z1799,(R (R Z2726 u49 49) u61 61),Z3841⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
