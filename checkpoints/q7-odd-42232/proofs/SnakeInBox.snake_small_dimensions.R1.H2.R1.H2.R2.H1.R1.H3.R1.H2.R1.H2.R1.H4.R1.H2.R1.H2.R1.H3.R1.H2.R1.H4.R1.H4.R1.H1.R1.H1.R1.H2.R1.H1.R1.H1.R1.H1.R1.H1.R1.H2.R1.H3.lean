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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473761) (lf 286739) (lf 286739)) (lf 129205167038635) (lf 128106595147973) (lf 15570878630)) (node (node (lf 954848893111279762) (lf 139648178307096) (lf 954848893111279762) (lf 954848893111279762)) (lf 12148170899) (lf 53331750412361) (lf 13503521126143666798638)) (node (node (lf 981886983818403986) (lf 123158724870216) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973658265) (lf 123709622509721) (lf 141304358969569)) (node (lf 12013887651) (lf 140200551866543) (lf 69825364418639) (lf 3195179))) (node (node (node (lf 368669) (lf 3375473) (lf 368669) (lf 368669)) (lf 12684992683) (lf 58829979623499) (lf 61030076801067)) (node (node (lf 118208171548823) (lf 102266661453876) (lf 118208171548823) (lf 118208171548823)) (lf 101716973740197) (lf 1080987069898670284) (lf 1153054011328954544)) (node (node (lf 12684861589) (lf 128657222615126) (lf 12684861589) (lf 12684861589)) (lf 11584825526706189451290) (lf 9150593986187843240088) (lf 3260675)) (node (lf 98967322140834) (lf 13356277955) (lf 140202699612319) (lf 3522871))) (node (node (node (lf 5570207763) (lf 3473785) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 7315497035) (lf 62129722712141)) (node (node (lf 10330428900450345598984) (lf 117659958689846) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11437260579116744491030) (lf 1531270608053633044) (lf 141303956054201)) (node (node (lf 12819112095) (lf 131957099724906) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 16980386011) (lf 3162383)) (node (lf 819750800968704162) (lf 11953868503918762827842) (lf 123710025179345) (lf 3424585))) (node (node (node (lf 29139004497941) (lf 3473791) (lf 29139004497941) (lf 29139004497941)) (lf 97318457409704) (lf 5436465223) (lf 139104127639757)) (node (node (lf 50031738740763) (lf 136351925076026) (lf 50031738740763) (lf 50031738740763)) (lf 31339772813337) (lf 1540282755446259734) (lf 2089087)) (node (lf 123705863938201) (lf 1135011022429913260) (lf 1135030266031145116) (lf 3424537)) (node (lf 6789194545579406164104) (lf 118211393167559) (lf 15772442819) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 128107668906183) (lf 16175145129)) (node (node (lf 47830433718291) (lf 1376296) (lf 47830433718291) (lf 47830433718291)) (lf 12550824099) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 4093878299) (lf 138551887888456) (lf 4093878299) (lf 4093878299)) (lf 833265998702641304) (lf 123709622493385) (lf 141304224686305)) (node (lf 29139809902627) (lf 860289795624386718) (lf 123710025195727) (lf 3309873))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 120410416455883) (lf 13355938164155175485482)) (node (node (lf 118209782210711) (lf 117659824472116) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571364) (lf 5704933443) (lf 679987)) (node (node (lf 2214846491) (lf 139652339056726) (lf 2214846491) (lf 2214846491)) (lf 103916399648939) (lf 1558297154224275530) (lf 3449251)) (node (lf 30239321546787) (lf 15235342531) (lf 8265145767599913156766) (lf 3522875))) (node (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 14027432139) (lf 68726792478797)) (node (node (lf 101715094462601) (lf 131953610063926) (lf 101715094462601) (lf 101715094462601)) (lf 105015777091735) (lf 14564368533) (lf 140754200232120)) (node (node (lf 14966579355) (lf 136355548954736) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 14698586269) (lf 3293455)) (node (lf 89462576903014139050622984) (lf 112163609419970) (lf 17248821465) (lf 3260747))) (node (node (node (lf 10182836931263069331474) (lf 100065759117336) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3691421747) (lf 7449731147) (lf 1135039063399416012)) (node (node (lf 87421711769747) (lf 1736788) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136281) (lf 122609976533143) (lf 210015244501054)) (node (lf 2617548835) (lf 1564735) (lf 53332690034775) (lf 3195163)) (node (lf 8560118009301034123400) (lf 13893165251) (lf 6644342821) (lf 3490135)))) (node (node (node (node (lf 40134926082057) (lf 3539301) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064422562) (lf 128107668906181) (lf 136905372803273)) (node (node (lf 47832447049751) (lf 119858042454056) (lf 47832447049751) (lf 47832447049751)) (lf 31339638579237) (lf 123709085573321) (lf 1657386792527724592)) (node (node (lf 10478020867438799962132) (lf 123159530176596) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1116994424494424216) (lf 119311307448473) (lf 1157564759124345056)) (node (lf 3020234789) (lf 1144019320927797406) (lf 140202833862871) (lf 3424565))) (node (node (node (lf 1433759) (lf 3473779) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 129206509461699) (lf 129758144512202)) (node (node (lf 963870386419859607) (lf 131953475846196) (lf 963870386419859607) (lf 963870386419859607)) (lf 846777897163456660) (lf 5839151123) (lf 2039929)) (node (node (lf 2080595991) (lf 136354072559706) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 12765570287405265141786) (lf 3383707)) (node (lf 11342766243) (lf 46734143692867) (lf 1843297) (lf 3547567))) (node (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 14027432133) (lf 7584194605)) (node (node (lf 6789122479188201341064) (lf 1523770) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642742935) (lf 52232641470535) (lf 25502392428)) (node (node (lf 8191210140627843104918) (lf 139654620758136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665325) (lf 16980386005) (lf 3195157)) (node (lf 10920724719606218129416) (lf 1630279) (lf 1859683) (lf 3162451))) (node (node (node (lf 99516339626131) (lf 116558433779736) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 14027448523) (lf 1135039063399170220)) (node (node (lf 120409073885339) (lf 1917034) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 999917878962077846) (lf 17181958334)) (node (lf 6644129827) (lf 69823216705583) (lf 53332690001999) (lf 3178785)) (node (lf 58827831894059) (lf 1646665) (lf 195720318058532) (lf 3440987)))) (node (node (node (node (lf 110512261243017) (lf 3457387) (lf 110512261243017) (lf 110512261243017)) (lf 4094009381) (lf 8560262138234951729288) (lf 1117024664621220008)) (node (node (lf 87421443301523) (lf 136350717116456) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608782372) (lf 132505178579145) (lf 1153054011597586640)) (node (node (lf 1286299) (lf 138552693194836) (lf 1286299) (lf 1286299)) (lf 34638576115739) (lf 136904298930329) (lf 3187075)) (node (lf 99517145063587) (lf 6644342851) (lf 122610245099727) (lf 3359031))) (node (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 1053955576194228418) (lf 129207784521898)) (node (node (lf 31338296188951) (lf 102266795671606) (lf 31338296188951) (lf 31338296188951)) (lf 11437260579666835947558) (lf 1744981) (lf 25233924152)) (node (node (lf 6375596055) (lf 131956428636256) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 122610245001371) (lf 3195149)) (node (lf 100617059360931) (lf 46734412161093) (lf 193520556703776) (lf 3211591))) (node (node (node (lf 29138736029715) (lf 3359103) (lf 29138736029715) (lf 29138736029715)) (lf 1369155862660497452) (lf 15906480325) (lf 8389500973)) (node (node (lf 7969822190145161576584) (lf 119859250413626) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552431766) (lf 1540282755446358086) (lf 208915598770236)) (node (lf 1297054836638056472) (lf 139100906021021) (lf 16980287693) (lf 3211543)) (node (lf 101716168335497) (lf 1468220762757849154) (lf 7181459491) (lf 3424597))) (node (node (node (lf 117108525703317) (lf 128653061865496) (lf 117108525703317) (lf 117108525703317)) (lf 3959840787) (lf 14966972619) (lf 69826572574799)) (node (node (lf 120409073868947) (lf 2080894) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297269) (lf 136903762043093) (lf 141304359002361)) (node (lf 15235063971) (lf 11732412989545260630046) (lf 69825498701855) (lf 3227943)) (node (lf 102816082665643) (lf 1477220814650114056) (lf 15235342503) (lf 3318163))))) (node (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (lf 102816082649251) (lf 110514274869385) (lf 15168225446)) (node (node (lf 954862087519248530) (lf 98967321215016) (lf 954862087519248530) (lf 954862087519248530)) (lf 12550856883) (lf 62128917192783) (lf 13503584176538449985582)) (node (node (lf 1286173) (lf 128656283091016) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 136903762043081) (lf 141304358904033)) (node (lf 15235113123) (lf 140200551866527) (lf 69825364418591) (lf 3309867))) (node (node (node (lf 630829) (lf 3408241) (lf 630829) (lf 630829)) (lf 15906218155) (lf 58829979607107) (lf 13355938164705535475786)) (node (node (lf 118209782161559) (lf 1474612) (lf 118209782161559) (lf 118209782161559)) (lf 101716973740181) (lf 1080987069898653896) (lf 9445818463007429755056)) (node (node (lf 1286293) (lf 131955757547606) (lf 1286293) (lf 1286293)) (lf 11584834533905444192282) (lf 9150593986187843141784) (lf 3326211)) (node (lf 98967590576290) (lf 13624713411) (lf 140202699579599) (lf 3178809))) (node (node (node (lf 1812127763) (lf 3506553) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 5436448837) (lf 8389501035)) (node (node (lf 10330428900450345582600) (lf 119858981978166) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101717107957927) (lf 1531270608053633044) (lf 136904835801273)) (node (node (lf 14966595743) (lf 136355146301546) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 15101288605) (lf 3211535)) (node (lf 1384489) (lf 117111478853827) (lf 141302345490641) (lf 3457353))) (node (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (lf 131953275027628) (lf 6376005711) (lf 139104127639725)) (node (node (lf 50031738707987) (lf 138550948364346) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136309) (lf 12617996332616565440534) (lf 69826438225983)) (node (lf 88521290514584) (lf 1135011022429913244) (lf 1135030266031079580) (lf 3490073)) (node (lf 8560118009301034123428) (lf 13893181639) (lf 15772442787) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 119310502125705) (lf 16712016073)) (node (node (lf 47830836387863) (lf 109962437656616) (lf 47830836387863) (lf 47830836387863)) (lf 12550824083) (lf 62128917192777) (lf 1657386792662171728)) (node (node (lf 2214830101) (lf 139651399532616) (lf 2214830101) (lf 2214830101)) (lf 1116994424628740264) (lf 136904298930389) (lf 141303956250849)) (node (lf 2751766563) (lf 1144019321196298414) (lf 140202833862875) (lf 3326257))) (node (node (node (lf 1679533) (lf 3359091) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 129206375243971) (lf 130307900334251)) (node (node (lf 819742003801809042) (lf 119858847760436) (lf 819742003801809042) (lf 819742003801809042)) (lf 846777897163571348) (lf 5704933395) (lf 203416228479026)) (node (node (lf 2214846487) (lf 123159932829786) (lf 2214846487) (lf 2214846487)) (lf 103916399648923) (lf 1558297154224275482) (lf 3482023)) (node (lf 30239724216359) (lf 15235375299) (lf 9371954918371161194654) (lf 3277117))) (node (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 13758980293) (lf 68726792478765)) (node (node (lf 119307280507017) (lf 136351656640566) (lf 119307280507017) (lf 119307280507017)) (lf 101717107859607) (lf 14295802005) (lf 136904768684216)) (node (node (lf 12819095703) (lf 138554572243056) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 16980336845) (lf 3326223)) (node (lf 10920724719606218145828) (lf 116561655931074) (lf 17248821409) (lf 3342667))) (node (node (node (lf 10182981046451145187346) (lf 102264782405656) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959857203) (lf 6375989319) (lf 1135039063399415980)) (node (node (lf 120407194837147) (lf 1753174) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 122060287959238) (lf 1720444884026638398)) (node (lf 2885984291) (lf 34638576148527) (lf 53332690034767) (lf 3244315)) (node (lf 8560118009301034107016) (lf 14430036163) (lf 195720318304324) (lf 3539287)))) (node (node (node (node (lf 145138219417609) (lf 3359083) (lf 145138219417609) (lf 145138219417609)) (lf 1417261) (lf 8560262142083443769540) (lf 136905372803241)) (node (node (lf 10256632915856673923090) (lf 123156577386536) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 33538661834773) (lf 132505178595529) (lf 141303419347177)) (node (node (lf 10805813403) (lf 128657088397396) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 136903762026649) (lf 1157564758855909600)) (node (lf 3557105701) (lf 4765294659) (lf 123710025162911) (lf 3473717))) (node (node (node (lf 1695903) (lf 3506547) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 129207314800843) (lf 129758144512170)) (node (node (lf 963870386419851410) (lf 136351522422836) (lf 963870386419851410) (lf 963870386419851410)) (lf 1499191) (lf 6107586627) (lf 3080313)) (node (node (lf 4228112411) (lf 138553095848026) (lf 4228112411) (lf 4228112411)) (lf 102816351084699) (lf 14967070923) (lf 3178761)) (node (lf 100617059377319) (lf 4899512387) (lf 193520556818512) (lf 3178821))) (node (node (node (lf 12013756563) (lf 3473789) (lf 12013756563) (lf 12013756563)) (lf 62125695688745) (lf 1712333) (lf 68727060930637)) (node (node (lf 7969714099905612644488) (lf 109963645616186) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530086) (lf 52232641470487) (lf 208915598770236)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 15101239453) (lf 3227925)) (node (lf 97318121824421) (lf 47833655337027) (lf 876643) (lf 3277139))) (node (node (node (lf 117108525670547) (lf 117657945423896) (lf 117108525670547) (lf 117108525670547)) (lf 3691405347) (lf 14027448519) (lf 69826572574827)) (node (node (lf 102815008776339) (lf 1966192) (lf 102815008776339) (lf 102815008776339)) (lf 11511308765289750265880) (lf 122060220711062) (lf 140754602934462)) (node (lf 11208532131) (lf 69823216705567) (lf 69825498701911) (lf 3211553)) (node (lf 58827831861283) (lf 44535120453701) (lf 15638225095) (lf 3490139)))) (node (node (node (node (lf 11275534473) (lf 3211631) (lf 11275534473) (lf 11275534473)) (lf 7315365933) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 100615582834835) (lf 138549740404776) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608782356) (lf 132506252353737) (lf 1153054011597586608)) (node (node (lf 10805813397) (lf 139652204838996) (lf 10805813397) (lf 10805813397)) (lf 32439015923739) (lf 136903761928345) (lf 3195139)) (node (lf 99517413499043) (lf 5033746499) (lf 140202699612375) (lf 3408183))) (node (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 1053962173398221003) (lf 1941613)) (node (node (lf 18143619751945) (lf 1490998) (lf 18143619751945) (lf 18143619751945)) (lf 11437260579666835947542) (lf 46734814781461) (lf 25233924152)) (node (node (lf 6375858207) (lf 136354475212896) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 122060489179290) (lf 3244301)) (node (lf 11745419427) (lf 5167980613) (lf 15101321433) (lf 3227975))) (node (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849709) (lf 1941709) (lf 139104396091627)) (node (node (lf 7969822190145161560200) (lf 123157785346106) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855784546461073558) (lf 12617996332616565440534) (lf 17249050861)) (node (lf 1297089471455674396) (lf 139100905971885) (lf 16980287645) (lf 3227927)) (node (lf 128105521160359) (lf 113812943986883) (lf 1925347) (lf 3473749))) (node (node (node (lf 117110136316053) (lf 131951596797976) (lf 117110136316053) (lf 117110136316053)) (lf 12282405043) (lf 14966972615) (lf 69826572574767)) (node (node (lf 837756402579759250) (lf 116561655005256) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 119311441764505) (lf 141304359002353)) (node (lf 11476983971) (lf 105015911309487) (lf 69825364451415) (lf 3309863)) (node (lf 129204361732267) (lf 1477224663142154248) (lf 15571108038) (lf 3375457))))) (node (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (lf 129204361715875) (lf 119311039013063) (lf 16712081641)) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (lf 12282388643) (lf 53331750395977) (lf 1974385)) (node (node (lf 2214830107) (lf 131954818023496) (lf 2214830107) (lf 2214830107)) (lf 136901614280857) (lf 119311441666201) (lf 141304224751857)) (node (lf 8338730055520019054755) (lf 140200551833775) (lf 105784551419033653416149022) (lf 3178801))) (node (node (node (lf 147339658756124) (lf 3441009) (lf 147339658756124) (lf 147339658756124)) (lf 11879686309) (lf 12175256455500821782594) (lf 13355938164705535475754)) (node (node (lf 118208171532435) (lf 109963242962996) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447573) (lf 5839167571) (lf 811091)) (node (node (lf 1548445) (lf 136353804124246) (lf 1548445) (lf 1548445)) (lf 105016045559987) (lf 9150593986187708924056) (lf 3350935)) (node (lf 98967590600869) (lf 15235326147) (lf 140202699579551) (lf 3359035))) (node (node (node (lf 5570224147) (lf 3539321) (lf 5570224147) (lf 5570224147)) (lf 11879702695) (lf 7315529805) (lf 7315742797)) (node (node (lf 84122774184073) (lf 123157516910646) (lf 84122774184073) (lf 84122774184073)) (lf 101717107957911) (lf 186922681532436) (lf 140754200363224)) (node (node (lf 10671579287) (lf 138554169589866) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 14698586317) (lf 3244303)) (node (lf 31338833174565) (lf 117111747289283) (lf 141302345490593) (lf 3195211))) (node (node (node (lf 46732801155093) (lf 92369177608216) (lf 46732801155093) (lf 46732801155093)) (lf 131953275027624) (lf 7449747535) (lf 139104396091597)) (node (node (lf 10404224882845128286226) (lf 139650460008506) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772715033) (lf 122610110881991) (lf 210015244632158)) (node (lf 123156108132508) (lf 1135011022429847708) (lf 1135030265628426396) (lf 3522841)) (node (lf 8560081976655523119240) (lf 14430052551) (lf 7315677253) (lf 3424599)))) (node (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 128106595147913) (lf 16712016041)) (node (node (lf 47832447000599) (lf 116559507521576) (lf 47832447000599) (lf 47832447000599)) (lf 6863008549520194945170) (lf 12396644407632502292552) (lf 1657386792662171696)) (node (node (lf 4093911069) (lf 117661971955796) (lf 4093911069) (lf 4093911069)) (lf 1116994424628740248) (lf 123709622493337) (lf 1157564759124410608)) (node (lf 3557072931) (lf 1144019321196298398) (lf 123710025195679) (lf 3375413))) (node (node (node (lf 13691617436) (lf 3391859) (lf 13691617436) (lf 13691617436)) (lf 15906218149) (lf 129207314784459) (lf 130307900137643)) (node (node (lf 963857191877664914) (lf 123157382692916) (lf 963857191877664914) (lf 963857191877664914)) (lf 828761849185206420) (lf 6107619411) (lf 1859763)) (node (node (lf 4228128799) (lf 128657491050586) (lf 4228128799) (lf 4228128799)) (lf 105015911276715) (lf 1558297154224209946) (lf 3514795)) (node (lf 1324083581899038754) (lf 1017924579749298371) (lf 9371954918371161129118) (lf 3277119))) (node (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 1679563) (lf 8389533805)) (node (node (lf 119309428007063) (lf 138550679928886) (lf 119309428007063) (lf 119309428007063)) (lf 105015642841239) (lf 118761551593620) (lf 1153058409375531192)) (node (node (lf 14966579351) (lf 139654083887216) (lf 14966579351) (lf 14966579351)) (lf 68723570810909) (lf 16980336797) (lf 3490067)) (node (lf 10920688686960707141640) (lf 116561924366530) (lf 141302345441441) (lf 3178833))) (node (node (node (lf 99516071190675) (lf 1245208) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 7449731143) (lf 1080994218401956012)) (node (node (lf 102814874558611) (lf 1785946) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119913) (lf 122060287959190) (lf 141304358756543)) (node (lf 2886000675) (lf 34638576148511) (lf 69825498701915) (lf 3277083)) (node (lf 1400875) (lf 14430101703) (lf 195720318304292) (lf 3359067)))) (node (node (node (node (lf 145140366901257) (lf 3391851) (lf 145140366901257) (lf 145140366901257)) (lf 4094009387) (lf 7969930299079227113608) (lf 132506789159081)) (node (node (lf 10256777031044749778962) (lf 128654135607336) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 29140480991253) (lf 132506252353743) (lf 141303419314385)) (node (node (lf 10537361557) (lf 131955623329876) (lf 10537361557) (lf 10537361557)) (lf 34638710399003) (lf 136904298930377) (lf 1157563659344281824)) (node (lf 3557138469) (lf 5033730115) (lf 140202833862863) (lf 3506485))) (node (node (node (lf 1695919) (lf 3539315) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 129207314768067) (lf 129758144315562)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (lf 31339772796951) (lf 6107586579) (lf 25233924152)) (node (node (lf 6375596059) (lf 139652607492186) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 14967070875) (lf 3227913)) (node (lf 11745435815) (lf 46734412128323) (lf 193520556818464) (lf 3195205))) (node (node (node (lf 801725406134829203) (lf 3506557) (lf 801725406134829203) (lf 801725406134829203)) (lf 62125695672361) (lf 15906513101) (lf 68727060930605)) (node (node (lf 7969822190145161576596) (lf 116560715481146) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552530070) (lf 47834326425623) (lf 25502392380)) (node (lf 53328528793625) (lf 139100906021045) (lf 16980385997) (lf 3277077)) (node (lf 128104447402149) (lf 47834058006599) (lf 811075) (lf 3375445))) (node (node (node (lf 117110136283283) (lf 119856968712216) (lf 117110136283283) (lf 117110136283283)) (lf 3691405331) (lf 14966989007) (lf 62129856929871)) (node (node (lf 120407194820755) (lf 2031736) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974313) (lf 123709622509781) (lf 140754602934462)) (node (lf 11476967587) (lf 69823216672815) (lf 53332690001951) (lf 3244321)) (node (lf 10994520702001000833058) (lf 44535120437257) (lf 15638225063) (lf 3539291)))) (node (node (node (node (lf 13423018121) (lf 3285391) (lf 13423018121) (lf 13423018121)) (lf 11879686315) (lf 8560262142083443753096) (lf 61030211084363)) (node (node (lf 118207768879251) (lf 139649252048936) (lf 118207768879251) (lf 118207768879251)) (lf 11363446580124630417428) (lf 1008921229322191048) (lf 1085497268139327664)) (node (node (lf 12684894365) (lf 119861129461846) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 9150593986187843240136) (lf 3219847)) (node (lf 99517413531813) (lf 6644359235) (lf 122610245099679) (lf 3424567))) (node (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 5436448843) (lf 7584194667)) (node (node (lf 10330428900450345598996) (lf 109963377180726) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437233557518980268054) (lf 186922681647172) (lf 141303956185305)) (node (node (lf 10805829787) (lf 138553498501216) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 15101288661) (lf 3260685)) (node (lf 12282290339) (lf 5704851525) (lf 15101321425) (lf 3342663))) (node (node (node (lf 29139004465171) (lf 3408255) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849705) (lf 1695823) (lf 132507057873101)) (node (node (lf 1269787) (lf 128655343566906) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 1540282755446358038) (lf 17249050813)) (node (lf 88521357631641) (lf 139100905971869) (lf 1135030266031145164) (lf 3277079)) (node (lf 128104447402121) (lf 118210990497987) (lf 1859779) (lf 3490133))) (node (node (node (lf 117110136348821) (lf 136349643374616) (lf 117110136348821) (lf 117110136348821)) (lf 12550840499) (lf 999913480378728646) (lf 69826438324303)) (node (node (lf 981871590655615122) (lf 117661166649416) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 123709622509769) (lf 141304359002337)) (node (lf 12013854883) (lf 105015911309471) (lf 69825364451407) (lf 3424553)) (node (lf 102815948431523) (lf 1477224663142137864) (lf 15571108006) (lf 3408225))))) (node (node (node (node (node (lf 141841429446674) (lf 3375461) (lf 141841429446674) (lf 141841429446674)) (lf 129205167055019) (lf 114912455614601) (lf 16175145161)) (node (node (lf 30238247673875) (lf 102265856147496) (lf 30238247673875) (lf 30238247673875)) (lf 12282388627) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 1946378261) (lf 136352864600136) (lf 1946378261) (lf 1946378261)) (lf 136901614182553) (lf 136903762043033) (lf 141304224751841)) (node (lf 1351717) (lf 140200551833759) (lf 123710025195735) (lf 3244337))) (node (node (node (lf 1417373) (lf 3457393) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 12175328513094859710530) (lf 13355929156955920744490)) (node (node (lf 118209782145171) (lf 116560312827956) (lf 118209782145171) (lf 118209782145171)) (lf 101716973625493) (lf 6107603027) (lf 811059)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 1794139) (lf 3416479)) (node (lf 1368103) (lf 13624729795) (lf 9371954918371161194702) (lf 3391803))) (node (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 7315497029) (lf 7315742765)) (node (node (lf 101715094462613) (lf 128655075131446) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091751) (lf 14564368581) (lf 140754200363192)) (node (node (lf 12819095707) (lf 139653681234026) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 16980336853) (lf 3260687)) (node (lf 31339370061861) (lf 954875284611965122) (lf 15101272273) (lf 3244363))) (node (node (node (lf 46732801187861) (lf 98966247473176) (lf 46732801187861) (lf 46732801187861)) (lf 1466419) (lf 5302214727) (lf 139104396091565)) (node (node (lf 10404368998033204142098) (lf 1638472) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136297) (lf 122610110881943) (lf 210015244632126)) (node (lf 123156108116120) (lf 1135011022027194524) (lf 1826911) (lf 3162395)) (node (lf 8560118005452542083208) (lf 118211393151171) (lf 7315677221) (lf 3473751)))) (node (node (node (node (lf 13020446866) (lf 3506533) (lf 13020446866) (lf 13020446866)) (lf 1053944578930204834) (lf 128107132035269) (lf 15638012073)) (node (node (lf 47832446984211) (lf 117659019165736) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 12396716465226540220488) (lf 1657386792661942320)) (node (node (lf 4093878293) (lf 119860995244116) (lf 4093878293) (lf 4093878293)) (lf 1116994424628641944) (lf 136903762026697) (lf 1157564759124410592)) (node (lf 29140078370853) (lf 1144019321196232862) (lf 123710025162959) (lf 3391797))) (node (node (node (lf 148439304618014) (lf 3424627) (lf 148439304618014) (lf 148439304618014)) (lf 15906349229) (lf 120410416439491) (lf 129207851638955)) (node (node (lf 963870386017198226) (lf 128654940913716) (lf 963870386017198226) (lf 963870386017198226)) (lf 846776247694688404) (lf 5839151171) (lf 1851570)) (node (node (lf 6375612447) (lf 131956025983066) (lf 6375612447) (lf 6375612447)) (lf 105015911276699) (lf 1558295504352788506) (lf 3547567)) (node (lf 1324087980348203042) (lf 1613893) (lf 9371954918370892693662) (lf 3350935))) (node (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (lf 855780697969082534) (lf 15906480331) (lf 7584194637)) (node (node (lf 119309428007061) (lf 139650191573046) (lf 119309428007061) (lf 119309428007061)) (lf 100617327796375) (lf 1761367) (lf 2072701)) (node (node (lf 14966841503) (lf 138555109113976) (lf 14966841503) (lf 14966841503)) (lf 11658617006051033448476) (lf 15101239501) (lf 3178773)) (node (lf 10920724715757726105608) (lf 116561924391109) (lf 9445746397715736690848) (lf 3342673))) (node (node (node (lf 117108257235091) (lf 109961363914776) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 7449862223) (lf 1135037413930401964)) (node (node (lf 120407060603027) (lf 1835104) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119897) (lf 118761685827734) (lf 17181958366)) (node (lf 6644097059) (lf 69823216705591) (lf 53332690034719) (lf 3440925)) (node (lf 58827831877675) (lf 963883583378350274) (lf 195719646969892) (lf 3391835)))) (node (node (node (node (lf 145140367032329) (lf 3441003) (lf 145140367032329) (lf 145140367032329)) (lf 4094042157) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 10256777044239291965458) (lf 131952670539816) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 33538661720085) (lf 123709085556937) (lf 141303419314353)) (node (node (lf 12684861595) (lf 136353669906516) (lf 12684861595) (lf 12684861595)) (lf 34638576115755) (lf 123709622395033) (lf 3162371)) (node (lf 95119098552483) (lf 5570601027) (lf 140202833862815) (lf 3522869))) (node (node (node (lf 13825851550) (lf 3252619) (lf 13825851550) (lf 13825851550)) (lf 7449485359) (lf 981897982156300482) (lf 1062978719843958954)) (node (node (lf 18143619768341) (lf 139650057355316) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680279) (lf 102157552558725185994768402) (lf 25233924152)) (node (node (lf 4228112407) (lf 128657893703776) (lf 4228112407) (lf 4228112407)) (lf 855787295844221082) (lf 14698504347) (lf 3178765)) (node (lf 12282306727) (lf 5704818755) (lf 1585320401457250336) (lf 3227973))) (node (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (lf 1369121227842879528) (lf 1679557) (lf 8389501005)) (node (node (lf 7969822186296669536392) (lf 117660227125306) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828762948696850582) (lf 52232641372183) (lf 208915598770236)) (node (lf 53328528777241) (lf 139100906021037) (lf 16980385949) (lf 3162391)) (node (lf 101716705222823) (lf 1468216364308684866) (lf 811043) (lf 3391829))) (node (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (lf 3959840803) (lf 13893198023) (lf 62129856929839)) (node (node (lf 120409073901723) (lf 2064508) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974297) (lf 119311441764553) (lf 17114579134)) (node (lf 12013838499) (lf 69823216672799) (lf 69825498701903) (lf 3277089)) (node (lf 10994736874783114616866) (lf 1477224663142154308) (lf 15637995687) (lf 3277151)))) (node (node (node (node (lf 13423149193) (lf 3309935) (lf 13423149193) (lf 13423149193)) (lf 11611234469) (lf 1663051) (lf 61030076801099)) (node (node (lf 100615985504407) (lf 100067638165556) (lf 100615985504407) (lf 100615985504407)) (lf 11363464594523139899412) (lf 1080978823360118984) (lf 1153054011597390000)) (node (node (lf 1319069) (lf 123159664394326) (lf 1319069) (lf 1319069)) (lf 11584834534455804051482) (lf 8265118743802991411352) (lf 3227907)) (node (lf 94569275629730) (lf 6644392003) (lf 140202699612367) (lf 3506487))) (node (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (lf 7449468967) (lf 5167996997) (lf 68727060930667)) (node (node (lf 10330428896601853558792) (lf 116560447045686) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11437260579666835849238) (lf 186922681647124) (lf 141303956185273)) (node (node (lf 10805829783) (lf 139653010145376) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 15101288653) (lf 3293453)) (node (lf 12282355879) (lf 5704884293) (lf 17248821471) (lf 3408201))) (node (node (node (lf 46732801122323) (lf 3441023) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833321) (lf 5436465227) (lf 132507057873069)) (node (node (lf 50031738724379) (lf 131953878499386) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813353) (lf 1540278906820018198) (lf 140754468831420)) (node (lf 123705863954585) (lf 851282596235411612) (lf 1008926177527169180) (lf 3326231)) (node (lf 101716705222821) (lf 13490512067) (lf 1859747) (lf 3539285))) (node (node (node (lf 810733705035423890) (lf 138548666662936) (lf 810733705035423890) (lf 810733705035423890)) (lf 12148170915) (lf 1712209) (lf 69826438324271)) (node (node (lf 981886983952629915) (lf 119860189937736) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297241) (lf 136904298930391) (lf 141304358969585)) (node (lf 15235080355) (lf 140200551866551) (lf 69825364451359) (lf 3457321)) (node (lf 129204227498147) (lf 114912455614661) (lf 127558517047462) (lf 3440993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x255645d82e31145 0xb6a4abc07b0999 0x6dc2ff49598bf2 0x257605184ee92b7) (w 0x257e1d283a30c61 0x1ad4415885b1071 0x1ca442849618d56 0xba4b2c6d112c7)) (q (w 0x21243a149678e86 0x25a6003802f0e36 0xf6c4b5c42f0759 0x25b61de890087b7) (w 0x1b9a4b7c3e509d5 0x1ab44ad497186de 0x198c330802c92b7 0x25d642387cc92e7))) (q (q (w 0x25de39888390d65 0x1e624bac9750e81 0xae441c879990b6 0x211c39b49798d72) (w 0x1c4bdc0250e2e 0x25fe02f806712fb 0x26062f084350c6d 0x1ce238bc717000d)) (q (w 0x1d0c4c1c0250e3a 0x8bc227802c930b 0x25ca4c3c6330c72 0x152c016498986b2) (w 0x1c0ca897a9317 0x263639887d492f7 0x1aba4c7c71b000d 0x167c01b49918bb6)))) (q (q (q (w 0x24424cac5a11327 0x26343f0496d92da 0x265e04682ba931b 0x17ac4ccc72b1019) (w 0x267609283369337 0x267e1c185a50ded 0x22b24d0c057097d 0x20ea4d1c87700ca)) (q (w 0x269e40489a5909e 0xda4d4c6fb0ddd 0xce24d5c3830702 0x1bfc37749ad83f2) (w 0x204e42d8812935f 0x26c62e986430c45 0x26ce2e9863d0c49 0x13b24dac2090c71))) (q (q (w 0x175400349b789f2 0x1aaa4dcc71d0e36 0x146436449bb894e 0xef42f749bd8e02) (w 0x270622b802c937f 0x270e13583450531 0x27161f2850309dd 0x271e302870b0d89)) (q (w 0x272613d82f905ad 0x1ae44d2c9a50f1d 0x273627b84ee9397 0x1d143ddc8370f75) (w 0x1f9441f885e939f 0x274e1f289cc93a3 0x1aea4eac6070c01 0x1cc43d249d79072))))) (q (q (q (q (w 0x1de641b87788f4b 0x20924ecc59b09e5 0x1ae24edc83d107e 0x216c42c49dd934e) (w 0x1e4a4f0c83913bf 0xc0c36549e39332 0x279e42787d693cb 0x20143ca49e98f7e)) (q (w 0xa744f6c7dd13d7 0x203441487da93df 0x1f724f9c4c113e3 0xbd416b49f58e5a) (w 0x278435b49f784f6 0x27e641d86b693c3 0xa74397c72f0f2d 0x1cc442c86e68f2f))) (q (q (w 0x27f62ce84f293f7 0x1ba24ffc56709d9 0x13e43644a018ada 0x281627c86ca9407) (w 0x20ec503c84f1099 0x282e1f584f29413 0x28362cc84330a75 0xb523bfc72b0efd)) (q (w 0x1a32507c27b05f2 0x284642c87311042 0x1b92509c355066d 0x1da250ac4d908da) (w 0x39c3a187699092 0x9f419b4a17805e 0x1ba423786e69433 0x287630b89e49437)))) (q (q (q (w 0x20f23b3c8470ecd 0x18443624a1f8e52 0x1d8e40287629443 0x2022511c6670059) (w 0x289e3df8a25909e 0x1b92514c58709d9 0x213c3c74a2b93c2 0x1cb442186b68f1f)) (q (w 0x119623286e48e5b 0x1b22516c5770b6e 0x18143624a2f85f2 0x28ce39487fe9463) (w 0x27da51ac24d006d 0x25dc42c49f7836e 0x17ea51bc6e712ef 0x168c3774a3987ca))) (q (q (w 0x28f62b986e89477 0x28fe141837f066d 0x1f62520c1b70bf9 0x258c3c84a4392c6) (w 0x288e3328a22948b 0xe3a523c1a7039d 0x201a524c14f049a 0x20fc3be4a4b93be)) (q (w 0x293607c833c8efb 0x1b42527c2f90d95 0x213c3fe4a518c9a 0x289c1fe4a538fae) (w 0x295607c853a944f 0x14aa52bc6ad0c65 0x16da52cc4ad0ad2 0xd1418f4a5b8916)))))) (q (q (q (q (q (w 0xbc392874a94bb 0x1d2e332802c8e4b 0x1dc2232c46308c9 0x1b4a3abc757108e) (w 0xd6c3a54a5f8c9a 0x20743d6474b86ba 0xde601783790e8e 0x13623d6c85b0fc1)) (q (w 0x20fc3f24a61931a 0x298e4e884d88fcb 0x212a532c8510da1 0x176c2fd4a6793be) (w 0x1cac40685ee94d3 0xc14363480d8fb6 0x29b618286c894d7 0x1744537c1a70bf9))) (q (q (w 0x29ce4f3883a94e3 0x36253ac36f1479 0x69c3014a778b8a 0x29ee41487c294f3) (w 0x1aca53ec9770dd1 0x1f5c53fc7271076 0x269c3594a818982 0x2a1627d84ee9507)) (q (w 0x17ea543c6a5137d 0x15344c54a8987c6 0xbac00880c29317 0x2a2e22b83cc8187) (w 0xf1a546c3eb0bf5 0x155c33743c788ae 0x17ea547c45b005a 0x113421b4a9187da)))) (q (q (q (w 0x2a560dd85fc9527 0x2aa54bc1b703d1 0x156c5114a9980a2 0xab254ec6df1537) (w 0xd8254fc1730596 0xf321b0c363004e 0x25f21b1c3a30896 0x2a8607184230842)) (q (w 0x7cc295852901be 0x1fe440f4aa383de 0x2a9601786810e92 0x2a9e2f589f10979) (w 0x1b4453fca7f1099 0x2aae4b2880a9553 0x19414d4aad8bd6 0x210c4fa84be955f))) (q (q (w 0x2ace32186d09563 0x1c5a55ac727109a 0x27cc2f547178e32 0x2ade1de85ea8e33) (w 0x129455cc065097d 0x2af64b2883c9577 0x9255fc2ef0d6d 0x183c2fd47378e6e)) (q (w 0x2b0e030829a9583 0x18a431284410849 0x18a613482ba884b 0x137a562c08d09bd) (w 0x26140174ac787a2 0x1c741db898e930b 0x1c6e424871a8e3b 0x263e2e9863d0bd5))))) (q (q (q (q (w 0x1aba564c2710d55 0x190c3694acb8756 0x2b3e02b82ac959b 0x2b4630287050d8d) (w 0x174c32283bf0bd5 0x2b56257871695a7 0x2b5e1d983d307f1 0x1a2a56cc3bb0bd5)) (q (w 0x9ec1544adb8916 0x258c4054add85f2 0x2b7e2f58acd12c7 0x17b2570c5730dc9) (w 0x1ca642887291016 0x17b2571c67315c1 0x21643988ae5900e 0x2adc1de89f295cf))) (q (q (w 0x2bae37d86de95d3 0x17b2576c4390a75 0x20242f64aef8ba6 0x202635b883b0e4e) (w 0x2b9e3398ae70dc9 0x2582578c1bd0c05 0x2a0c2f64af3894a 0x2bd625284be9507)) (q (w 0xb5a57bc3030d8d 0xda43744af985fa 0x174c31e8ae695f7 0x2bf61e8841695cf) (w 0x1aba57fc6730dc9 0x15a42d94b0182f2 0x12f2582c48b1607 0x2c261de8b07894a)))) (q (q (q (w 0x1372585c3bd0979 0x1f5404687310fc2 0x137439687e88fc3 0x2c3604684dc8e5b) (w 0xa72587c7ad1071 0x298457a4b118326 0x2c4e19f86d494c3 0x20b241eca331079)) (q (w 0x1aaa519c7e3109e 0x15258ac7311056 0x1e7a066c0cf019a 0x130a067c7e9100a) (w 0x176c3184b1780ae 0x2c6e55886b89633 0x217c3cec83f0f39 0x2c7e24585b2963b))) (q (q (w 0x106a590c0650539 0x2c8e1f2860b0a06 0x20f658f883d0d65 0x2c2a4e7c9cf005d) (w 0x1ff43ebc7270fae 0x2c9e4bb86e4964b 0x1332594c50714d9 0x1ec1874b2b875e)) (q (w 0x1d41574b2d8616 0x1cac40085b2965f 0x15c595472b904e 0x2cc631d86de9657) (w 0x3624dac5e31369 0x281c3fe4b3385fe 0x2cde55e86b4966b 0x1b4459cca670dc9))))))) (q (q (q (q (q (q (w 0x2cf603d80da9677 0x2164398884b14a1 0x216442d88208e63 0x193455e48598d16) (w 0x1b4259fc6b5157b 0x1fea393c727109a 0xd1436a4b418f5a 0x2d1604282ba9687)) (q (w 0x2d1e26683af0bd5 0x2d2600580f915d9 0x200a5a5c63f0da1 0x2c7415d4803900a) (w 0x2d361b782710dd2 0x5625a7c27b0d5d 0xbc3a3881d0eee 0x2af655e86b296a3))) (q (q (w 0x20ea3a2c745005d 0xaea3ebc6b30fae 0x298c3724b53819e 0x2d5e31e8aee96ab) (w 0x1f763ee89eb0535 0x27ae3598a730979 0x1362539c829104d 0x216457f4b5987a2)) (q (w 0x1f0c1fc4b5b8ce6 0x6c42fe47c39052 0x2d165a284ec96bb 0xcda5afc28d0d5d) (w 0xef41fb4b61809e 0xef426243f78916 0xfac05584f296c7 0x14c07d4b658016)))) (q (q (q (w 0x2c0278aec96cf 0x1e863d887a095db 0x16d25b4c79d0575 0x13dc4b74b6b821a) (w 0x2dbe41f87c096db 0x1b2a5b8c62f0a75 0x20fc3b04b738612 0x201443186e48ec3)) (q (w 0x20fc4054b758fd2 0x1ca639486d09017 0xfea5bbc2830d5d 0x1c9c41144d789ae) (w 0x25943ec4b798d16 0x2dee1de8965897a 0x2dea3ecc83f0fb1 0x1be43774b7b8c9a))) (q (q (w 0x2dfe05b8af496fb 0x12f25c0c6510bd9 0x9ac14c480d901a 0x1d1c40e875c9707) (w 0x1bba5c2c02f0126 0x28cc26c4b878e2a 0xe8c21c4b898d56 0x266e4cd88309717)) (q (w 0x2c323a0c8470e81 0x2d7a519cac91466 0x13ca5c6c00b001a 0x266c4dd4b8f8296) (w 0x9a445c499b877a 0xe1401b49bb84d6 0x64c1de880c9723 0x28862818a209727))))) (q (q (q (q (w 0x2364585c4a71615 0x239a5cac8d511a6 0x23b44748b979616 0x2e6e2d180369733) (w 0xef44734b9d8b4a 0x2e862d189a8973f 0x18025d1c3810de1 0x2e9e2728ba5946a)) (q (w 0x28c430286f10b4a 0x2e865d086ff1352 0x4425e89e907f1 0x20ac56443f9877a) (w 0xfcc2d9482b90b6 0x20b641686aa93d3 0x2a9e1de84a7154d 0x1272564c61315ed))) (q (q (w 0x4840404ba988aa 0x1b125d5c2ad0552 0x53c1c74bad8dfe 0x5940a184ec975f) (w 0xa4015835e9763 0x2ed623084d89767 0xb25dbc5710b6e 0xb25dcc5550aae)) (q (w 0x1a725ddc55b0ab2 0x25c25dec3ef08e6 0x160c3744bbf90b2 0x2dac36a4bc186ee) (w 0xe2a5b5c8510ffe 0x26da1c5c38d0062 0x19b21c6c14b029e 0xb6a336c029004e)))) (q (q (q (w 0x25c445d4bc3837a 0x9c41b7831e978b 0x2f260db82d2978f 0x19a6334802b0cd5) (w 0xcf419a8117130d 0x261e50388228cd7 0x243a5e5c68d0da6 0x7b44d94bcd895a)) (q (w 0x2f460a985b6979f 0x13aa5e9c59b0ded 0xa2c5b04bd587ba 0x2f5e13e833496c3) (w 0x2c9a5ecc3dd09dd 0x25d40174b278ada 0x2134369448f891e 0x299c3694975909e))) (q (q (w 0x6428d80d897b7 0x2f7e0ba81a297bb 0x2f8602581150105 0x2f8e30b851b0d99) (w 0x1ed25f2c63d1225 0x20dc3db47b59092 0x295e52b83348f6f 0xfea38dc71b000d)) (q (w 0x13823e0c83f0f82 0x23417082bd019e 0x20a440040cf84d2 0x21645704801904e) (w 0x115435048278916 0x213452f44558d36 0x1a942f5484d909e 0x15ec25684d890b3)))))) (q (q (q (q (q (w 0x943fc873e97cf 0x1841a6829a8e7f 0x2fa62ed860280c3 0x15e43744beb87a2) (w 0xae25f7c37717db 0x1b525f8c241047e 0x162c3794bf3869a 0x2fde111820c97eb)) (q (w 0xcd23a0c741005d 0x197c0164bf98402 0x52419b465d8cba 0x25d64ba883a97f7) (w 0x1b4432586490049 0xbc3a188490e72 0x205239ccbf30cfa 0x20fc3c84743909e))) (q (q (w 0x205600c80da8f23 0x104a4bac9750d6d 0x20625fec3e509fa 0xb844cb48199052) (w 0x2ffe219847c9053 0x25e2600c4331631 0x11d43504979834e 0x30161f686029807)) (q (w 0xd9a603c85f1479 0x4942b28c098056 0x30361418bc89817 0x303e0cc819d0419) (w 0x69c3548ac70c01 0x2e2a563c2bf0576 0x87c5ef4b8b8896 0x30462ed863897bf)))) (q (q (q (w 0x284a54ac5df1529 0xc1c5ee4a1384fa 0x2f0e1428bc297bb 0x2a7a5f1c30717c5) (w 0x19343944a9f850a 0x266e2e9899a8e53 0x1a38fc71f000d 0x1c8c00347218e42)) (q (w 0x1c8e39e8024800f 0xba012c73b0049 0x1d24017473b8e8e 0x11e3a68046805f) (w 0x12da088c76f0221 0x1f4c25b473d8fa2 0x1d1e41886aa896f 0x1aaa3a4c82f0d55))) (q (q (w 0x20d4355474d9066 0x1dbe40287e88d57 0x11a3e8c8050fe5 0x1ec43b24047900a) (w 0x1ea63d887a88ecb 0x1e9a3d8c85b0fd9 0x213c3f747a7909e 0x1fa6427882c8fa7)) (q (w 0x1cf23a4c83f0e91 0x21243a8473d908e 0x1e0642487808ea3 0x1cd23e2c8490f89) (w 0x20dc3a94735906e 0x1d6e41b875a8ea7 0x1f2238fc8370e3d 0x207439047c9903a))))) (q (q (q (q (w 0x1c8e40e87228e43 0xba39dc81d0e75 0x1ebc3af402f8ff2 0x1e2e3d7878a8ebf) (w 0x2a32003c7af000d 0x88c31c47af8bba 0x10d41d647ed8c62 0xa14143800e8fdf)) (q (w 0x1fe630586ca8fe7 0x8ac0cf48058a1e 0x1d440ec2ad0556 0x15243f6802c905b) (w 0x64c4e1482f8a66 0x18c43f686709063 0x20d626a82bc9067 0x20c441bca450da5))) (q (q (w 0x186241fc3450c9a 0x211e2fe86030812 0x20b600482811059 0x21261d183c51065) (w 0xb52427c21d0c65 0x1514417485b814e 0x304e14086ae905f 0x158c60ac1230999)) (q (w 0x60421b8638982f 0x20c444f4c19801a 0x307612480369837 0xaac158827f033d) (w 0x1abc0bc82a8983f 0x17742fd4c2184fe 0x30960a680b29847 0x2b2613c3c30829)))) (q (q (q (w 0x17843574c29829a 0x30b634986309857 0x169e2d580330b4d 0x16ae2f1827f0d5d) (w 0x1ba2617c0310b5d 0x190c4a04c3186de 0x174c2f54c338c9a 0x30de32185ea986b)) (q (w 0x231a61ccc35128d 0x30ee61888c915fe 0x30e461ec643128d 0x30fe61888ba9873) (w 0x2342620c36f1175 0x30c44344c43987e 0x5340584c4590d6 0x312630385fa988f))) (q (q (w 0x312e31c87ed0415 0x18c2626c03508f2 0x19743194c4f8cba 0x30c44a84c518412) (w 0x180a629c8cb11c2 0x440e84c558376 0x190c4634c5785e2 0x316e04684e098b3)) (q (w 0x317624484831309 0x106a335c2090cd5 0xda62fc47508f6 0xe842774c618b4a) (w 0x7ec31a4c63899a 0x319e13882b898cb 0x24fc49485691269 0x15b42b9891c98d3)))))))) (q (q (q (q (q (q (q (w 0x24ac2bd891e98d7 0x2212634cc6918d6 0x227a635c88305c6 0x31ae63582e705da) (w 0xbb44514c6d8d6a 0x12b426e4c6f9112 0x259c3a8806898e3 0x11b4085803d016e)) (q (w 0x12fc2da852b09ba 0x22ac45484a709b2 0x25a2639c8a7115a 0xdc46394c758bae) (w 0x200c29586e901c2 0x279c3e987ad13be 0x2c9c41d88391086 0x22b445584a70d66))) (q (q (w 0x259a639c2ed114e 0x1f643f84c778ed2 0x414085852b097e 0x119439d877702b2) (w 0x31e625385b30b6a 0x38463dc77102b1 0xf408380650e2e 0x17542eb852b0b6a)) (q (w 0x1f4c4018c7d897e 0x217443187d90e92 0xd044be4c7f90be 0x175c01e81071903) (w 0xedc25f82990a56 0x1e3c3e987e9077e 0x9ac41d89eb13ce 0x64c25686b305da)))) (q (q (q (w 0x24a448d8935116e 0x31a44a8889d11ca 0x21dc63c88749907 0x321e0328b10990b) (w 0x56263ac5d518e9 0x1c7c3e347738ee6 0x32261df84bc8f8f 0x17c1a087170e6e)) (q (w 0x2e0c2ea85d700ce 0x279c3c787e9053a 0x182c3634c8b84d6 0x12f416e83bd11fa) (w 0x1ef2646c9e71916 0x119c003c3d7000e 0x109c3e48776991f 0x16d422f87c982b2))) (q (q (w 0x13643d687fb0b66 0x19402f80e1191e 0x174c1de83bf00ce 0x14ac29485d50bae) (w 0x1f4c3f484bd15ea 0x3246253826b13ce 0x324e0ac87230eed 0x37c21e80650682)) (q (w 0x14ac2948af51706 0x1aac3f889f50e5e 0x129c13587490e9a 0x17c0034c958326) (w 0x175425e8af5077a 0x10f46404c978bae 0x14a45c180df01c6 0x1f7c3d8872f0a56))))) (q (q (q (q (w 0x17542eb8c970faa 0x11840c984a7192a 0x5643ab80929903 0x1d5e09580df01c6) (w 0x1fc43ec8c970e91 0xb7c17587570a56 0x16d4230812b1902 0x1ff426c84dd0b66)) (q (w 0x129c1358c910fc6 0x113422b83ac8eaf 0x23ac3ab88ee9903 0x1fa442e4c9198d2) (w 0x222264ccc31192b 0x1d12648c8ed1922 0xdc45c24c9b8eb6 0xeec22085f0993b))) (q (q (w 0x327e2338c8f084e 0x323a648cc9111d1 0x9dc6474ca18bae 0x228a651cca10fd2) (w 0xbfc3634c919922 0xfc41db83d6994b 0x23642538b95097a 0x4140724ca791aa)) (q (w 0x329a654c12b0086 0x32a429587f10fb2 0x1c9439d87bd0eda 0x1b94230812b0482) (w 0x13742d985b50dd2 0x1f8c3fe885d09b2 0x235446d88d9094e 0x9b438f876a994f)))) (q (q (q (w 0x328409887e901ca 0x392098c4d909ba 0x4b4234824118ee 0x1fec37486e50b6a) (w 0x4c43b787ad10c6 0xfc41db806700be 0x12f457a852b0a52 0x329c4f387d3172a)) (q (w 0x228446c88d7094e 0x324446d88d511ca 0x2a8c3124c7798d2 0x31da312c7b11026) (w 0x119c64b4aa38de6 0x1f4c233c4d90a52 0x21743ec87e50e92 0x31de13584a510be))) (q (q (w 0x1ba449f87571139 0xec651475798ee 0x14a463bc3bd076e 0x12f457a84d909ba) (w 0x21743ec87e50fa6 0x1d5c45b86e910be 0x21723abc8ed094a 0x1ba40c984a7191a)) (q (w 0x24a4447891d1152 0x1d5e4748c690eae 0xedc033805f0261 0x2bd4295852907e2) (w 0x1f4c3f28b95160e 0x329c253885f13ce 0x228446c88d70dd2 0x236663488d511ca)))))) (q (q (q (q (q (w 0x24c45cacc730d69 0x9ac3f44c739122 0x24945ca888e991b 0x14a463b84bc9923) (w 0x245a63bc7d3097e 0x137463b888d172a 0x31cc64884ad09b2 0x21743ec87e5143e)) (q (w 0x1d5c64186e910be 0x1b123abcc6911b2 0x2e5628d88d98c16 0xbb435b8c8b1075) (w 0x224644889310326 0x31ce17f851b0d91 0x14a263bc2dd0d91 0x320e3e9852b0262))) (q (q (w 0x2a8c1b486ef0ead 0x11b44e783d68eaf 0x2362551c3710dca 0x207c3404c918a1e) (w 0x1b94551802f163e 0x16cc23088f906e2 0x217426c84dd026e 0x175425687e30ffa)) (q (w 0xbac5c14ca38ba6 0x1d3a653c31502b2 0x2e0c175806b0e2e 0x37c0718315053e) (w 0x328c3c787d30a56 0x64c13584ad0972 0x329a3a7c5d70baa 0x1ddc29585b501be)))) (q (q (q (w 0xdc4372846d0e76 0x1d4c0124ca3826e 0x137465188f8994f 0x1e343b787d110ba) (w 0x1d343f48b890ff6 0x9ac256874f162a 0x1f1c64f474f8326 0x1364295852901c6)) (q (w 0x217440587e50fa6 0x175c2ea84ad10be 0x1ba447c47c78ba6 0x32ae0c987c7193f) (w 0x32ac3f4885d193d 0x22243a7826b095a 0x327e071897c8e9f 0x1b223a7c74f1145))) (q (q (w 0x32b62898cab85fe 0x1d3c4774caf90da 0x1b2417f886c8e9f 0x32ce30286c69963) (w 0x16d23a7c74f11d9 0x1d3c4754cb5816e 0x174c3f4474f98d2 0x32e665184dc996f)) (q (w 0x2e2265dc2ed0d69 0x2c543c687fb1972 0x1ba43a687d10ede 0x9ac25687e910ba) (w 0xdcc1b889849973 0x259c3228982997b 0x1d3c3ab4cbf8bda 0x1b923a7c5a70626))))) (q (q (q (q (w 0xdbc15d475790ba 0x1ac3a9876a9983 0x2d0458f4cc381ce 0x4942af4b4189b2) (w 0x331e52984bc998b 0x33264a0848b1205 0x12d425980e112d1 0xd040c782989997)) (q (w 0x333e05182d4999b 0x16e2668c4850b65 0x28c2764cd382b2 0xa7266bc4fb19ab) (w 0x28943c785ef1656 0x187418a852c9657 0x174c0c985ed0532 0x1f4c51282ed04d6))) (q (q (w 0xbb435a883b0f1e 0x1041d984b699b3 0x1cec58a85ef053a 0x336447f85d30326) (w 0x1b941b983710cfa 0x28943c789df0dd2 0x133c35a883b1072 0x12de176826b0972)) (q (w 0x20ec2e981931655 0x13dc176826b0d6a 0x1cf439b44b7896e 0x191432383970686) (w 0x17bc14c829d0082 0x28943c787e90bda 0x174c0c986b51076 0x133c17684b70ada)))) (q (q (q (w 0x23ca1cbc26b0972 0x2b9c47a84f91462 0x1b1225bc3970326 0x19cc345464589f2) (w 0x23fc497863d0916 0x2cac4118b6d1462 0x64c27c86c905ba 0x159c2b689310ba6)) (q (w 0x1d3c1358397096e 0x122c5ad439791f2 0xe5c44444b78c7a 0x1cf663786b4872f) (w 0x180c01a82cb0381 0x318c275814d0b5a 0x15641e4800d0742 0xa742e88057099a))) (q (q (w 0xb7427c878f1656 0x33661c983d896b7 0x1d141fd83fd0f76 0x310433c8cb10022) (w 0x1ba4372837306e2 0x122c5ad87bf10ba 0x28c436488e711e6 0x9ac26784f911b2)) (q (w 0x2d6e47b88f50326 0x2d6c66dc56d11d9 0x1b7c2ad897296b7 0xcfc66fc8f119bb) (w 0x64c176878f0532 0x9ac35a883b11ee 0xe5c4448b5b05da 0x1c7a1cbc8f90e9e))))))) (q (q (q (q (q (q (w 0xe5c4514b5b896a 0x159c04289b6872f 0xe5e1cb88ee99c3 0x23a2671c06510c9) (w 0x2cc42f64ce5894e 0x322a598c85f1016 0x21744748ce78d4a 0x1e445c1833f1662)) (q (w 0x21ba598c19310be 0x141c28188711616 0x2cc416e82eb0d92 0x21ea598c85f0fb2) (w 0x12ac38b4ce9963e 0x2cc44764ceb8952 0x15b463e87489663 0x2cc448b8931094e))) (q (q (w 0x1f4c42f87d904d6 0x2cc6431880310ba 0x27be03289ef1571 0xb744f78cb11885) (w 0xbac4f74c7d8d92 0x3214592886e99db 0x31f4283850319da 0xc5414d4b258326)) (q (w 0x1f7c3d8872f0a56 0xbac0328ab90faa 0x2c9263ec4a704d6 0x9ac18988e9094e) (w 0x2c96374837106e6 0x23d2642c3eb09dd 0x2cc466d88ed164a 0x31f463c4b2591ee)))) (q (q (q (w 0x2cc6374837106e6 0x12ee35284bb0bdd 0x64c4488cef853a 0x1e3c51286b104d6) (w 0x224617686b71076 0x210c4ef88031662 0xbb447486b71072 0x9ac6664b319112)) (q (w 0x243a678c2ed199b 0x2c94598856d1122 0xe5e1cb874f1112 0x23e23a7c1931915) (w 0xe5e45188ef072e 0x330a448c9730dbd 0x8ec50b4b25807a 0x2cc62a388e8942f))) (q (q (w 0x17c2661c39711ee 0x272c5c14cf38326 0xbb447a4cf58326 0x174c33f8cbe99ef) (w 0x193c244868a997f 0x33ee00883fc99f3 0x7dc190803d01cd 0x242267ec7690f02)) (q (w 0x96443f8c5716da 0x260c3c28cd719f2 0xdc446689670e82 0x1dfc53986e712e2) (w 0x249c41c89df1082 0x33fe53c81ce99f3 0x21fc007801107d6 0x242466b8285050e))))) (q (q (q (q (w 0x1a143404d0196da 0x13b4423881f1a07 0x2fc404281a7005e 0x340446682bb0572) (w 0x32fc4a285db0d5e 0x33d41a18cf90dc6 0x1dfc512826b0326 0x33c441c87991082)) (q (w 0xbb435a883b0f1e 0x15e42b3889b129e 0x211e2b989270aee 0x33e614d8107063d) (w 0xa6a423c8471231 0x3406135834300ce 0x18ca682c4a509b9 0x17b2683c5e303fe))) (q (q (w 0x25cc47885d30326 0x32c2684c63b0a9a 0x17b2685c86d0a0e 0xcfc36f863b19ce) (w 0x202c3c881931706 0x2224372885f10ba 0x34360c9888899cf 0xcfc36f880b1a11)) (q (w 0x342642f87911706 0x2f40ab83bf1305 0x27d43b18097098a 0x33b410987950956) (w 0x1d74032898b053a 0x23ac39d89671a16 0xdc44b8826b178a 0x1945b140bd8dce)))) (q (q (q (w 0x343e2e9892099db 0x15cc6868d090179 0x222467385790aee 0x23c433988f2817b) (w 0x317434f88f299cf 0x16d42d9815708fe 0x23ac58488e69a13 0x21b46858cb10a36)) (q (w 0x1ba41b983711a12 0x277c4fa88031886 0x1e343ca8213044e 0xcfc2a68b8306be) (w 0x339a584c3130dbe 0x2362684ca2312e6 0x344e4738d118a06 0x342268ac3bd0be1))) (q (q (w 0x64c5848d098a9a 0x11c429d4b099112 0x1a6c34f8611093a 0x34662ed86329a2f) (w 0x345c479867311e2 0x8843d2831f01ba 0x2e0c1af878d044e 0x1b7c19f8bb30a9a)) (q (w 0x1b8c684831304d6 0x2f40c98b090ace 0xf5464b40bd9112 0x1f643f2874909b2) (w 0x18144794b09894a 0x15cc58487ff163e 0x146c36388eb11ce 0x22ec4368d0b1962)))))) (q (q (q (q (q (w 0x325e3fe8b1e9613 0xb7416f82eb1611 0x2f61358889017a 0x287c584c6b711e9) (w 0x11942d94d0990be 0x345e3b887411a17 0xaec5f88c9b0129 0x12a41da84bc9937)) (q (w 0x12ac02f8b1a876b 0x121428288e69a37 0x56405185b909da 0xa740328d1d90da) (w 0xed468d871f0312 0x1d043a287710e6e 0x9ac3738bc506e2 0x3404421880313ce))) (q (q (w 0x1adc41d878f199a 0x64c6778c8a9a3f 0x20ec3c78a2504d6 0x2f444488f50d6e) (w 0xed468d871e9917 0x34863a087450e6e 0x1d14073823b0645 0x1c86390871f0eda)) (q (w 0x1adc41d89e71a41 0x8dc11f81ca9a43 0xef454384bc846f 0x348e39a8014950f) (w 0x5b400a82590391 0x16e419184850912 0x1cdc3b4815901ce 0x259c39987710f0a)))) (q (q (q (w 0x15dc11b8d210e82 0x1e9c37386e90af2 0x20e44ef88410efe 0x333468088431006) (w 0x1e3c14e806500be 0x72613586b71076 0x121668b81590b69 0x17c1eb83bd0981)) (q (w 0x1d143de875b0126 0xfb401b47858e4a 0x14141f284ee9a2f 0x349e2cc80369a4b) (w 0x33da694cd1709e6 0x3492695cc8b017a 0x31bc44c4d2d8146 0x2f605e8c8b1a56))) (q (q (w 0x2b92645c5071955 0x12944944ae5962a 0xe5c05e88f89a57 0x1d3c42e40bd9986) (w 0x2144ff4397947a 0x1e6c42e82bb0dd2 0x27fe1b98c9c8e9f 0x2a1a64ec17b0415)) (q (w 0x1e544fa87931332 0x12a4255871a9987 0x2f605e88f69a5f 0x34c649c8673126d) (w 0x2c542eb85d50e41 0x1c8623784a50b06 0x341205ec0bd11dd 0x175c0d74d338ae6))))) (q (q (q (q (w 0x26e62eb89b89a6b 0x2c542f782770e39 0xed438d471d9372 0x18c02d83b58e6e) (w 0x34dc6978b1a9a6f 0x28e269bc74112ce 0x19cc4584d398c0e 0x174c4574d3b915e)) (q (w 0x2f605e88a29a7b 0xed63a083b512cd 0xed4685c5771a15 0xa6c0c4805f1a7f) (w 0xd145c18d01199a 0x1f641b8837304d6 0x212c4ef88510f22 0x33dc5a188551006))) (q (q (w 0x350e5038b429a83 0xbb435a8d459076 0x2d0a6a0cd411276 0x35066a0889914fe) (w 0x2d0c42887911061 0x26e425d87489a8f 0x17c4058d0b12ce 0x9ac1a28193053e)) (q (w 0x21443c8837106e6 0x2154401884b13be 0x65469f44bb9686 0xa6c02f89df031a) (w 0xdcc1358b831a02 0x6346974d4986e2 0xbcc0328ab9053e 0x342c3a089670f46)))) (q (q (q (w 0x12ec6a486b104d6 0x1f643c889df1006 0x2d0c428884b10aa 0xdc41b78373068a) (w 0x12ee23684d885e7 0x23ba358c5811429 0xbce05e8d4105e6 0x1e8e255805f097d)) (q (w 0xa7c25f81891a5d 0x34fe0c48d3e942b 0xa7a6a0c50719a9 0x5ac6974d4980ce) (w 0x39c033829f097e 0x1e8c39d89670eda 0x21443c887d90a4e 0x1e9418e823b063e))) (q (q (w 0x15e4373834504d6 0x212c4ef86e90aee 0x18840fb416b9686 0x35366a088ea9a97) (w 0xa7a6a7c7670e6d 0x63c0738d5180be 0x5c431081f70042 0x1d243d2831f063a)) (q (w 0x9ac428884b0f22 0xbcc0b588ee8043 0x4b42da416b817a 0x5ae0b588f885e7) (w 0x13724e5c9cb19e1 0x25f26a9c4b10086 0x18841904d558312 0x1ac020803d0e92))))))))) (q (q (q (q (q (q (q (q (w 0x1cec4b3875519fa 0x188635685fc8083 0x33f627c851310e5 0x159c2b98cd71249) (w 0x307660e86329aaf 0x356605e8cf71a8d 0x1043aa800100d5 0x12c426e40418e76)) (q (w 0x32bc6204d5b8076 0x356447482eb195f 0x35760b580bd1a8e 0x138426c80450125) (w 0x35766ae88889abf 0x285a653cca700d5 0xc7c18e86e700b2 0x1e443d289df0536))) (q (q (w 0xd145a188511096 0x35862bb857904d6 0x358e5f98a4500c1 0x212c3c887a519f1) (w 0x1aa67ccbf310a2 0x39c3b587531ac2 0xc7c374803d0af2 0x1e443d289df0536)) (q (w 0xd145a188511096 0x33e23a9c52704d6 0x1d4c3b5c26b068a 0x232c6ab887c8ea7) (w 0x232c67e86c89197 0x350c42e48cb8ae6 0x232c67ec6e919f3 0xb7416f82ed05d6)))) (q (q (q (w 0x357444488e90ea6 0x23e4477816b017a 0x2544656888082d7 0xb7c17682eb119e) (w 0x232e53386e88ea7 0x36a6abc56d19f9 0x42c63d4d5d823e 0x342c2da8c7b8e82)) (q (w 0x1cbc42b8b429acb 0x22246a380bc90af 0x322e6458c689acf 0x16d42d984430f91) (w 0xe7c06f87c9897a 0x14a429584690c3e 0xdcc13584a70e92 0x1b94474856d0fb2))) (q (q (w 0x277c40188ed0ada 0x214442588550f62 0x32140074d699686 0x28c16a8285050e) (w 0x35a46578d58990b 0x359c175816b017a 0x11a40718c74995f 0x277c294852b0dca)) (q (w 0x214442587490f62 0x322c48884a71686 0x231449d8877195a 0xdcc1b88caf1256) (w 0xb7c0b5826b017a 0x32be6b382eb05da 0x21d46accc8b19f9 0x230e6ab88c31262))))) (q (q (q (q (w 0x231449d8d5910ed 0xbb41758caf1186 0x359c0b580bd05be 0x176438b48c39112) (w 0x56422f87710f92 0x3841cf85b50b66 0x14a429580df01c6 0x233c4a888811916)) (q (w 0xb7c17682eb0e92 0x24fc1358d47094e 0x1ec442887d9126a 0x2d0c42a88031096) (w 0x1d4c6a3889c81c3 0x230c44e80e11236 0x127205ec0bd02d6 0x31d43a440e18892))) (q (q (w 0x14a4071831908d2 0x214442587b10a56 0x176632c86d282d7 0x11144c24753868e) (w 0x1b442d98d0b068e 0x1ba41b883730daa 0x2f605e88a2888b 0xfea3e4c2711981)) (q (w 0x259a461c46508da 0x3472645c37306e2 0x322c3a089830ee2 0xdc42bb85790ace) (w 0x159c68f88f4995f 0xb7437185770af2 0x334e62e8cd29983 0x32be2b98caf11d5)))) (q (q (q (w 0x23d44e5c2ed1395 0x3a657c7ff195e 0x44406e853b074e 0xa1c04180d102a6) (w 0x13cc08182d5050a 0x141400f8cc10146 0xda42b380a309da 0x3402088c0670686)) (q (w 0x269617686b7134a 0x269443e81111249 0x32ec47a41118ae6 0x444657487d943e) (w 0x64c0e4411190fa 0x149c47a81c985da 0x1212088c8e90222 0x269465d88431006))) (q (q (w 0x2696374837106e6 0x3c69483eb13f9 0xb645e18287037e 0x23d2657c0a305aa) (w 0x444660c8e9134a 0x62469b41119112 0x20ec4f3878f053a 0xbac1358abf1396)) (q (w 0x34fc14e4d1d80ca 0x279c3c787a3199a 0x1e3c5884d1f84d6 0xbac1358abf1076) (w 0x34de47a8d2980ca 0x2b0e13583431585 0x222469bcd3711d1 0x210c4018d0a9a7f)))))) (q (q (q (q (q (w 0xdcc47a8abf1a3a 0x347647486e906e2 0x722088cd3f0221 0x72629388f51882) (w 0x326c15d803b1621 0x20ec41c878f0f32 0xbb41b789710d6a 0x9ac0e48917117e)) (q (w 0x7262b985770af2 0x7220fbc1f70645 0x5a469741c99a6e 0x19455c8967053a) (w 0x1e6464d8c6717e2 0x20ec41c89e70f1e 0x1adc1b789711a36 0x2264446888518d6))) (q (q (w 0x15e42bb85730392 0x34744d2416984d6 0x30c46298885117e 0x446189811102d2) (w 0x16dc1ce848b1545 0x1eb458a880309b2 0x1ba41b9878d0f2a 0x7264dc87e882d3)) (q (w 0x26960ac8c5d0b6d 0x14a41cc843f084d 0x1f643a487d3097a 0x129c63c87ff0ffa) (w 0x34a44984c538f8a 0x330447486e918fa 0x4460888cdb1112 0x137c25e83b907ad)))) (q (q (q (w 0x1eec3fb8585094a 0x1d1439d8983000a 0x279c64589ff076a 0xed61b8836f06e6) (w 0xc7402f8135142d 0x285e135829b063e 0x23ba3c2c39d0f09 0x335c47541118222)) (q (w 0xdbc63cc8bb10da 0x34762a388ec9983 0x441fd8cd907f9 0x15b468e811087fb) (w 0x211e08884b9108e 0x9ac1a18d650535 0x3366374837106e6 0x34a608a804b00fd))) (q (q (w 0x207c0c98cbf0d01 0x2dc5884681805e 0x28b62368a2d09c2 0xdc41b98c5d0b65) (w 0x210c40189cb0dd2 0x2afc41d878f1586 0x17545514d3785da 0x9ac25687e909b2)) (q (w 0x1eb441d86e906e6 0xb4a551cabf1072 0xc4401b81b98372 0x2a4053800f050a) (w 0x13ac27683e107ba 0xfc455188eb09ee 0x1ba445d80b506d2 0x334465e4aa39862))))) (q (q (q (q (w 0x2a8c47380111186 0x29ec4018ac311da 0x20ec42088430f1e 0x1ba43728abf1396) (w 0x64c6514aa385da 0x1eb440184d909ba 0x20e4421878f0fa6 0x23b435b84ad1076)) (q (w 0x4442a38aa31982 0x2a8e17688470dd2 0x12bc3f4839d09b1 0x2fa651c0890e36) (w 0xdcc3404cc1810a 0x2b0c51289cb06e2 0xbb455f883b0f1e 0x1b9413588eb145a))) (q (q (w 0x20ec3c782ed0dd2 0x210c40188390f5a 0x6fc3014a2d957e 0x3c1f580371a7f) (w 0x176c3578287050a 0x10d40074d599282 0x18c414382851acf 0x23c42ed865b0d5e)) (q (w 0x1664340867d1ab2 0xdcc3728a2d0b3a 0x2b0c51289cb06e2 0x2afc176883b0f1e) (w 0x1a0661886e91176 0x239a461c0111185 0x16b40a688c313a6 0x230e2d386e508ba)))) (q (q (q (w 0xc5466581891705 0x16cc21e85290a5a 0x23b44618c8b1306 0x200c5618d370d02) (w 0x210c3c787d314f6 0x2afc4e5883b1082 0xc5617686e906e2 0x1e3c4018cd90909)) (q (w 0xdcc65d883b1086 0xc5417686e906e2 0x44608888471546 0x222218ac4fb1909) (w 0x52402a41118222 0x2f4088870e890b 0x137407189fe8223 0x1ff43f287d30a56))) (q (q (w 0x1cec3bb89a50ffe 0x1a06256837306e2 0x1fd40f687a90641 0x37c4b9852b0c66) (w 0x40e13581030686 0x109c3f187d30a61 0x1ac00180e31ab6 0x8c1a0818f053e)) (q (w 0x30c4135868102d2 0x322c3e2875115fe 0x1cec3bb8159095a 0xdcc1b886e50cf2) (w 0x1ae25681030dd2 0x14aa081c11111e9 0x16404b411181be 0x25e00880c30182))))))) (q (q (q (q (q (q (w 0xa140b4c5e30d5d 0x121c320868a8d03 0x40e08188ee8c83 0x23d23a8c36f132d) (w 0x16b2081c10312ee 0x200c58f47a988f6 0x33ea423c8630feb 0xa1c35748c38916)) (q (w 0x26960338af492ef 0x2f408186cf0e1d 0x272e2a388f68207 0x27fe1d084010791) (w 0x1afc2fe82c30d5d 0xeec67d4a2d8bb6 0x317466887ff16de 0xbac5618ccd1306))) (q (q (w 0x64c67f43bb8ada 0x1dfc53d83fb07a2 0x441dd848b0f26 0x176c516880511ce) (w 0x1b9447886791916 0x23b4479856d15fe 0xbac382837306e2 0x28b666d86e88777)) (q (w 0xeee51683bb1881 0x28e447587c71971 0x64c57388f10bb6 0x182c47988ed0ada) (w 0x1f1c42388e68f8f 0xeec476856d11e6 0xeee05e81030e0a 0xc542ed806b11d5)))) (q (q (q (w 0x2bfc1b482ff11e2 0x21b42b686e91886 0xeec25c831311da 0x2f4081870511e6) (w 0xc5658f88e680d7 0x23c23e3c2ff1009 0x1f1c18a4a2d8c7a 0x2d642ff47c78ada)) (q (w 0x23ac25687490ba2 0x217c3f2860b13a6 0x176c4784aa38ada 0x2b9e33985fd157f) (w 0xa7402b8bd101a5 0x122c0c9808504d6 0x69c551801f11ce 0xb7c15d82b9010a))) (q (q (w 0x144c3e38c411176 0x9ac476886d0ada 0x23cc43188030f3a 0x1ac382885f0f22) (w 0x1ae08180bd0776 0xbac5618ccd1305 0x1f1e3d887fa8777 0x1ae4e5806b11ed)) (q (w 0x6f41ef8977001d 0x176c30585fd0bf6 0x25ba4e5caff11e2 0x2d664758aa38a06) (w 0x31044e585670ae6 0x28f42b38b589397 0x2c7a5acc9cb0dd2 0xee467d4bd18ffe))))) (q (q (q (q (w 0x1e445b783bb190b 0x19e46458bd11973 0x32125e8c48b0dca 0x55c68f89830f7e) (w 0x209434782550b72 0x122c03282eb0ffe 0x15dc3718c8b1972 0x23a4473848b17a2)) (q (w 0x18c2347c37306e2 0x9ac5884bd18db6 0xf62588c06505d6 0x29ec67d83fb0762) (w 0x122c3de8b110f26 0x23a447387250022 0x1b9c50d85790cf6 0x2d6434786e9147a))) (q (q (w 0xf6664388e88763 0x23cc1d8885f0f22 0x357a1d8c26b05d6 0x1f943a48d050f0a) (w 0x129458f87ff0fb2 0xbfc657875b11d6 0x23a443688e70e8a 0xdcc1b889cb0cf2)) (q (w 0x1ba43728c4306d2 0x1a3e13583131862 0x3334680880319a5 0xaec3b8878f0f3e) (w 0xb7c04287410e9e 0x2f1445d84ed0cf6 0x23ac6a085071882 0x15cc13588e910da)))) (q (q (q (w 0x1a3c2b385790aee 0x146c3fc468f91e6 0x21b43b8c2ff0eb7 0x1e7e62083150f0b) (w 0x22ea1cec39d07ad 0x141c59947f998ce 0x12941cb49cb8146 0xaec04289c511d6)) (q (w 0x1e7413587851176 0x218c401831510be 0xc5416e875a872f 0x218c401879f072e) (w 0xb7c15d439790da 0x13b462088bb010a 0x15cc4758d410a0e 0x23a443683970ace))) (q (q (w 0x23cc42f879d04d6 0x259a1cbc3b10d1e 0xdc463e867918a6 0x1ba43728aff06e6) (w 0x129c63f856d04d6 0x9ac47488ed0ada 0xe5e382839711e6 0x13621d8c60b1471)) (q (w 0xe5c47b468f894a 0x222408180bd00d6 0xe5e1a28a5e80d7 0x1e165a18b350b65) (w 0x351a3cfc4af09b1 0x18143654a5f85d6 0x21b428982ff1623 0x2cce52f8cfd1882)))))) (q (q (q (q (q (w 0x23ac66b8a5f10d9 0x15b46b04b599882 0x314e13582eb1ac6 0xc7a63cc2df18f1) (w 0x1e443d2829b164a 0x1dac5a188511096 0x15cc5ac8c5318f2 0x2ccc2b3856d0af2)) (q (w 0x9ac05e84b90e22 0x1ac1a286cf0206 0x1dae522829a817b 0x3532522c2eb155d) (w 0x28546b285670ae6 0x29144368d0b1916 0x1f643c889df1006 0x2d0c428884b10aa))) (q (q (w 0xdcc1b888e91882 0x352250ac34504d6 0x12ac69780e70312 0x259c3c1876d0042) (w 0x21443c8802f0e76 0x1e9418e823b063e 0x1b9c09a826b1096 0x277c18f86e91436)) (q (w 0x23a45a1884b0f4a 0x9ac05e8a151aae 0x8603583450206 0x2222035c84d10b9) (w 0x35444dc40218042 0x8447740bd8326 0x1ae03586e88043 0x252081c3bb12cd)))) (q (q (q (w 0xf4c3cf423b8076 0x285601088f8909b 0x228a522c4a70979 0x112c1e44a15942a) (w 0x2cd4368444b8746 0x2bd465a8d04955f 0x2c963ec87e51006 0x1f943ec8b7f1a09)) (q (w 0xd1c32a86d29667 0x2dac66887368cab 0xa140dc4b358ffe 0xd261a486d48373) (w 0xd2439b86530da1 0x17b402c89b88ca7 0x2d660c9864f053a 0x542f68d35039d))) (q (q (w 0xd0c65e8b590c9e 0x1dfc678819319ea 0x1cd43bc8a250f1e 0x322c3a2883b1082) (w 0x31bc47986790d6a 0xfc413586e511ea 0x1cd61b8836f06e6 0x217c50f873d11e9)) (q (w 0x21f442f47358e6a 0x25ba39ac7350dd2 0x1e8c1da487d89fa 0x16043c789e71a02) (w 0x5bc0fb43b58af6 0xa5c02f81cf01ce 0x285c58a8af504d6 0xbb413584a51a02))))) (q (q (q (q (w 0x259c3c0876919e2 0x23b455d8b3081cf 0x2db41ec41f78af6 0x279c3c781f711d6) (w 0x9ac47a86b51076 0x23aa0fbc2eb0ace 0x2cc4476429796da 0xed62d8857b076a)) (q (w 0x1ad441c87ad1076 0xf6466a88ea87b3 0x145c41d878f19e2 0x23d443682ed0d6a) (w 0x39a1ecc5671882 0x23d447487451a46 0x20e44f387a70efe 0x151c584883b1082))) (q (q (w 0xfc4339867b11da 0x160c47981f707b2 0x1b9a073c57b0b02 0xf6407387699a12) (w 0x28c3fc40e783ee 0xf9430184f1034e 0x23c447585170bb6 0x2c2441c879910da)) (q (w 0x159c07387690ce6 0x39e47981f707b2 0x39c39788451611 0x1cd43868cf701cf) (w 0x5bc0e741f7942a 0x328c26a81890fd2 0x121c060809707f6 0x4456183bb02b6)))) (q (q (q (w 0x25e3c782ed04d6 0x33ea0b7c6190bf5 0x32f4243868b088e 0x135c06041cf8dc6) (w 0x1ddc1dd815b090e 0x1b9c33d873b12ce 0x33342c18581039e 0xfea1ddcac30022)) (q (w 0x40a1ecc46508d6 0xfec0608487025e 0x13ac27683d1010a 0x306008856709ea) (w 0x4bc39d877702b5 0x25a061c0650186 0x322c39d875d0eee 0x1b941b983710cf2))) (q (q (w 0x277c3b186e91862 0x239c3bf8a7b0f5a 0x20ec42088391086 0x176c0b740978d6a) (w 0x13b42c98d168207 0xfac3f982db037e 0x357c47585010146 0x1cec3ae810307a2)) (q (w 0xdcc1b8867911e2 0x1b9457f8c4306d2 0x1eb44ef86e91862 0x1ad404b883910da) (w 0x16c418988f311ea 0xf640e7409799ee 0x23a2081c8e70022 0xeec47580c10186)))))))) (q (q (q (q (q (q (q (w 0x286c373867b11ce 0x1d8c6668ac30206 0x1e3c5398a7b13be 0x20ec42088391086) (w 0x33dc47a85b10d6a 0x140466a40c191e6 0x310443683b511d6 0x17c39040c38ace)) (q (w 0x34044c183b90982 0x23b42a388e9094a 0x9ac2c1857b12ce 0x335c5a288ba8207) (w 0x5be1dc84bc82b7 0x1fdc2c284a71306 0x22ea0e7c73b12ce 0x73c09c82bb19aa))) (q (q (w 0x14040ad88e91a02 0x21b433d810311d6 0x30c50d86e711ce 0x1e643d689df199a) (w 0x20e44f3878f0f4e 0x9ac2d886b51076 0x23cc06088f50ace 0x1c3404bccf7012e)) (q (w 0x2bfa060ca1503ee 0x193c67940c390ba 0x19cc3734103877e 0x32f408188e882b7) (w 0x33d419f834319be 0x1ba43728aff0cf2 0x28943c789df19e2 0x23cc35a883b1072)))) (q (q (q (w 0x33dc07388f519ee 0x3060608a1511ee 0x1b9a073c3bd131d 0x1a2a0e7c3710cf6) (w 0x26643a341f794e6 0x17c08189b90687 0x3334680829d1306 0x23da1dac19304d6)) (q (w 0x25e50a80c1012e 0x2bfa060c5d30e91 0xf664c783bb9496 0x121e2c9858f006d) (w 0x222226ac7cd0919 0x27b42604097812e 0x16160c98b5689af 0x1dfc679868903a1))) (q (q (w 0xef414e87931332 0x442a888e900ca 0x1c1c37288d911ce 0x23a2344c2eb0326) (w 0xa7419f806519be 0x202c3c885851706 0x9ac175868910be 0x1a2647981930e0e)) (q (w 0xcfc386c5571121 0x1e442c28b8311e2 0x22ec42f82df1016 0x64c3448cb11886) (w 0x1a2647987070626 0x1c861d3847707dd 0xee41cc80891aa9 0x2fc14e8ac3199a))))) (q (q (q (q (w 0x1d843c887490982 0x194175826b0fb2 0xed21dcc011094a 0x19e464583bd09ae) (w 0xee442f86e90dca 0x239c1758065094a 0x145443688e911d6 0x1a2428c850b09fe)) (q (w 0x25c50a88f711e6 0x259c4dc8b148773 0x1cd61d083c88d13 0x1d86266854f13fd) (w 0x22ea3b4c57b11d9 0x73c658885f16d2 0x322c032805f012a 0xed414e875912ce))) (q (q (w 0x23a4253826b0326 0x23b42be857f0aa2 0x14ba1dac7690e0e 0x1c7400180e3084e) (w 0x154447484a70206 0x259c0c985850f8a 0x73c476857d0afe 0x1e344cc87b113be)) (q (w 0x150463b83b50f26 0x23aa081c8f30e0e 0x13fc2a083b58ed2 0x28541dc88f70206) (w 0x12944464097812e 0xee64fa874c8207 0x14a204bc0971111 0x7322bfc84b0f62)))) (q (q (q (w 0x9541e0869107ea 0x1740d780410046 0x1d143da89b90ef2 0x9ac14f877d12ce) (w 0x17542eb8cf30f22 0x5ac40581930bda 0x212c3d2885314e6 0x202c0c985ed0d4a)) (q (w 0xdcc1a2864d10a2 0x20fc175837106de 0x212c4ef86e50cf2 0x193405e85ec8047) (w 0xdc41b989670326 0xd1442887911016 0x277c372867904d6 0x23cc1cb80231096))) (q (q (w 0x8e1a288f300d6 0x26e2020c7650fd5 0x110c645898300ba 0x33cc14f868b08ca) (w 0x1e4453989df0bda 0x214c42582551016 0x19343698bcb10a2 0x1b8c1a2826b0326)) (q (w 0x25a202ec8f30046 0x5c42ea8135007a 0x17b414f831d063e 0x212c40587910f4a) (w 0x64c32686d310a2 0x350c42e81cf1436 0x23cc02e834504d6 0x1cb2011c0970046)))))) (q (q (q (q (q (w 0xf545aa405d894a 0x8c444406b8cf2 0x2f6024807e812f 0x312a09ac4a70a55) (w 0xbf40f3416b8d5a 0x8f415e4171836e 0x4ec4b341cd8576 0x3a1b8c46b053f)) (q (w 0xfd62ee83978bbe 0x1bda235c1450155 0x27b425f471d8b46 0x1d661a2872d8536) (w 0xb4a1b8c98306e1 0x9b43f4476585f2 0xd2c2ec47778bae 0x1de60c6897a8bb3))) (q (q (w 0x1ed62eb826d0e91 0xcd23fbc3430bd5 0x1a9c14c47f986fe 0x211640587910bda) (w 0xd0e2e983430b09 0x2fda4b7ca251045 0x25ee50c833b0496 0x27b634589db0d69)) (q (w 0x2c2619b82210679 0x316a598c7e90f35 0x129c55c4b458ae2 0xd6c1ae89c096ab) (w 0xd7401649c18dbe 0x9c3374b5786b6 0x1ec1554b598052 0x2bba5e5c30516d3)))) (q (q (q (w 0x50c0b24c4b832a 0x2c344c68ab88287 0x2c54425498d894a 0xefc1db897c98a7) (w 0x6540c6806718ef 0x185c3654c798f46 0x2abe5578b1e98fb 0x17fa63fc60b07dd)) (q (w 0x321635682c30d86 0x592643c65b0c61 0x328e06d80d7027e 0xa6a657c8510da5) (w 0x10405f4837906e 0x2fe18386c88083 0x1a9426b4cb18a0e 0x64c1de89bf053a))) (q (q (w 0x64c661829c89af 0x17542eb87169973 0x330e05081649977 0xce2665c9e11885) (w 0x2022666c14f0292 0x174c4044cd38326 0x12f266bc2ed0326 0x1b444f387e90bca)) (q (w 0x81c31945e5940e 0xdd45f886e699b3 0x1ae2c0806a99bf 0x25a2678c18d0e3d) (w 0x14142764cf5876e 0x33f637e86ee99ef 0x20e25f6c37317d9 0x17443574cff962a))))) (q (q (q (q (w 0x347e2d086f29a13 0xd3e39187ab069d 0xbca3d5c09109b9 0x174c4b042f38aea) (w 0x29fe53f86d492c3 0xcda691c64312e9 0x1ba4295836901ba 0x2c3c26f4d358ada)) (q (w 0xaec09c86e889bf 0x19f43a0413986ee 0x34de0e08602961f 0x1ca26a0c6731365) (w 0x19465c47298326 0x2aec2bd87e09973 0x1f7455d47e1894e 0x184c18447dd80ca))) (q (q (w 0x35262b48b0c9577 0x1b2a6a6c3b70e3d 0x4fc0594d518c1a 0x16041ea84d8827f) (w 0x35560c78d5487ab 0xcf26abc20d0675 0x18e26acc2070702 0x1be41b34d5f840e)) (q (w 0x358e30485fc9ac3 0x18025d8cbb101a5 0x129c25f4d65836a 0x35ae3828a309ad3) (w 0x28c26b6c355055d 0x1f945634d6f8dfe 0x2346824ac78f3a 0x9d425587e89ae3)))) (q (q (q (w 0x35ce1bf86f68957 0x1ba26bac24704c5 0x1bda097c12d025e 0x18340b84d778b3e) (w 0x35e6219863082e3 0x35ee256856909b9 0x1b226bec57b0dd1 0x13726bfc50b0e02)) (q (w 0x1a9c4df4d818af6 0x360226bc19309ae 0x15a426c4d81895a 0x27cc26b4d83895a) (w 0x15ec57f44d7877a 0x36160a280ac93e7 0x33626c3c6fb0de1 0x215c4e14cd98bb6))) (q (q (w 0x135e03284d690af 0x145446c4d89894a 0x184428a86c491b3 0x634136829c9b17) (w 0x6440c5897c9b1b 0xefc1db87788323 0x363e2b985b28ef3 0xaac1578303033d)) (q (w 0xa7e231829e9b23 0x20326c9c11901f9 0x15b453e4d958ba6 0x366611382629b2f) (w 0x1aca6cdc51101a5 0x36762e98cff99fe 0x21026cfc57b0dc9 0x11641e44da183ee))))))) (q (q (q (q (q (q (w 0x31e663c8af49b47 0x369609281190671 0xf1a3cfc3930f3d 0x12246c74da78822) (w 0xdbc53c82b89b53 0x1ad44d3898e94f3 0x70430486709b57 0x113c1d385fb0c06)) (q (w 0x3c13d827d02d6 0x36b614085db04fe 0x2db44e9814d0155 0x120408689849b5f) (w 0x120666885b30b6a 0x17f26d8c65715b1 0x36d63048db3836a 0x2ee451183570dbd))) (q (q (w 0x9dc3f44db78aae 0x1db438f89b901ca 0x90439d874512ce 0x11a4099803d020e) (w 0x1f4c29481350dd2 0x308c04e83968edb 0x36e61f289d31a72 0x2d6a6ddc27d16d1)) (q (w 0x4940164b5b8966 0xc1400d4dbd88b6 0x18344f24dbf8606 0x370e145800e9b83) (w 0x11b41eb4dc58512 0x11b62b986e509b2 0xd4e1a883530059 0x48c1e3800b0101)))) (q (q (q (w 0x20d63548834878f 0x2f5a311c63d0c45 0xbf43634bd786aa 0x22ea6e4c6131b8f) (w 0xe9c3184dcb84f6 0x373e13e86ae9b9b 0x36c06c80490165 0x374e0d385fe9ba3)) (q (w 0x265a6eac0510d5d 0x368a6ebc7e90f36 0xe941e44dd9874a 0x1a2c4b785ea9bb7) (w 0xf324b7c48b077a 0x18fc4b24ddd874a 0x377e3268aac92cb 0x1876294861d0dc9))) (q (q (w 0x17b26f0c3450535 0x3e419d4de38c86 0x1acc4d385ee9bcb 0x37a60aa85b49bcf) (w 0x37ae15680491755 0x2ba26f6c63d1505 0x11bc3454def80ca 0x277c3584df188c6)) (q (w 0x11bc25d46b18f5a 0x19ec1ba86e68977 0x37d60428a0e9be7 0x28626fbc4a513d5) (w 0xbfc3654df981ba 0x37f639387e29bf7 0x1ba409bc13709b9 0x380602686ae9bff))))) (q (q (q (q (w 0x1d92328c6510e6d 0x37f426c476584f6 0x2c426fec573094a 0x216425e4e038a26) (w 0x3816005807e90b3 0x2a0a414c2691051 0x174c6f64e07830e 0x38263f487e29bdb)) (q (w 0xaf2705c3bd1bbd 0x1e2c12b4e0d84d2 0x144403d88148f17 0x289442c4e0f8602) (w 0x1ec157485993ce 0x384e0ba819e9c23 0x2c3270ac4a516f5 0x5f40e04835906a))) (q (q (w 0x38661a286d29c2f 0x386e03d83010559 0x387603282e10535 0xa7a70fc345106d) (w 0x2c9442a429f9306 0x2403f4b2590a2 0x28c17b82d69c43 0x274451e4e2384f6)) (q (w 0xdfc1694e2589c2 0x5cc2ff4e278506 0x38ae4f38b069c53 0x152716c56d0b65) (w 0x13c6c24e2f80de 0x2a2654480369b0b 0x38c620c84730839 0x3272235c04f08d5)))) (q (q (q (w 0xa0c3fc4c9d8492 0x31562ef8c548ff3 0x323a1cfc39f1941 0x174c3114c8f8736) (w 0x30663568c188c47 0x334a424c3a51091 0x1b840104ca185da 0x25e14780968043)) (q (w 0x8a3acc26b0eb1 0x12b464140238dc2 0x4c66a981309907 0x15762ae80290ac1) (w 0x312a2b0c28710b5 0xa3c01046478c8e 0x25e37080968043 0x32e23acc4a70eb1))) (q (q (w 0x70c011485b85d6 0x29e61388a788047 0x7a2625c3871721 0x11441e64cb9848e) (w 0x1bc2669c4190836 0x4841b34e33870a 0x38d60d982d28243 0x14ec08c84570ac9)) (q (w 0x11242504e3786c6 0x114c2b2444988e2 0x38e6224853b0232 0x38ee368864d11e5) (w 0x237a71ec04f01f5 0x9c2b24e3f8c9a 0x14ec08c80fa9c83 0x39160a583889c87)))))) (q (q (q (q (q (w 0x221a60dcc1b1109 0x314c3684e478326 0x10e2724c4a518a7 0x9c444f4e4b889a) (w 0x21643df4e4d9142 0x216621a83ee8f7f 0x174c61b4e4f8866 0x9042348aa4986f)) (q (w 0x1ec437486e50a52 0x2ce45594e5193be 0x1fa442e86ea9673 0x39560df85fc9ca7) (w 0x79a72bc4ff09d5 0x174c5564e598362 0x22a42cd88aa9cb7 0x98272ec4a5094e))) (q (q (w 0x2640074e5f843a 0x377c3528b7a8133 0xb02731c3bd1cc3 0x2d4a160c36f04e2) (w 0x1525a9c36f04e2 0x2a540074e658296 0x1f645834e67806e 0x2940074e6990a2)) (q (w 0x148600c85209cd7 0x32da736c2711b39 0xf842754cb784e2 0x38f60a28e3c9cdf) (w 0x39c61f7800b0159 0x3a739c031006a 0x29c16d4e758512 0x39e630685fc9cef)))) (q (q (q (w 0x39ee23b83a7086d 0x82a73ecb571121 0x18c431a85e30496 0xbe4024881c9cff) (w 0x3a0614380091392 0x3a0e2a785530059 0x2aa5fdc14f17f5 0x46471e4e858092)) (q (w 0x3a2629d89d91d0f 0x6a745c9730c65 0x182c20b84130a36 0x8bc11682b09d1b) (w 0x3a4609283649d1f 0x2da41568e938456 0x3a5e3858a209d2b 0x127e2e78453093d))) (q (q (w 0x2d5c36f822d055d 0x3a662ee800e8b9f 0x3a526f1c5d31bc5 0x13ec2664e9580f6) (w 0x15242a2802c9d37 0x3a7e32d86349d3b 0x3a864998d7d12a5 0x181c751c3e30c01)) (q (w 0xcd40a38d929d4b 0x86c1a74d938676 0xd5c0fe8334869f 0x3a9e07e802d028e) (w 0x3aa63738a1b1549 0xaba6dbc7091b6d 0x2eea596c2a9165a 0xd5c0164eab86ae))))) (q (q (q (q (w 0x51c07e435986b2 0x81401b4ead8676 0x19543a08652840b 0x19561c286f68ca7) (w 0x278e2c289e31061 0x331e1de8cc71605 0x1b7c757c55916ad 0x143c3088bac9d63)) (q (w 0x2a743a58eb09d67 0xba617488ba8e97 0xbf43654eb590da 0x2fe275bc6170a1e) (w 0x13e42754bf986ae 0xbfc17e801a9d73 0x2c6e2538b1a9d77 0x3af634b86930461))) (q (q (w 0x1aca75fc1b705ad 0x2c3a26fc4a509be 0x12945c44b0f8cfe 0x3b0e12e869c9d83) (w 0x44c0b285cd0ddd 0x13ca2e6c0d701a2 0x147406b4ec5973a 0xe141694ec7803e)) (q (w 0x11cc1f74ec9837e 0x3b2e307860088e7 0x3b362fe81bf1511 0x2eac0408027033d) (w 0x242456689029d9f 0x9ec17a8e349da3 0x79c11282629da7 0x48c040426383d2)))) (q (q (q (w 0x3b5e68b84f29dab 0x301401b4ed9837e 0x2f2276dc1bd0bbe 0x18c276ec27b05ea) (w 0x8a41304edf886a 0x180a770c6a10d32 0x29c2794ee387ea 0x3b9e123869e9dcb)) (q (w 0x2db427b8475184d 0x3ba605383f4984f 0xfac3014eeb93a6 0xdec1be80369ddb) (w 0x3bc6776800e9ddf 0x3b92779ce7707ea 0xfac0074b9b9736 0x23443ac88f69deb))) (q (q (w 0x27c16c475980ca 0xdc1f38ec49def 0x3b942d28b9a87cf 0x3be62ca8cfc9737) (w 0x256a77dc60f1d45 0x1fa77ec60f07be 0xda77fc4cd182a 0x13dc7374f01870e)) (q (w 0xf9c16886029e07 0x3b6c68b800f0bba 0xf9e37b8385070e 0x1bdc1c283871a2d) (w 0x1bc21f3c3e71dca 0x168c2d28b919722 0x39da782c3e71db7 0x3c1e1438037037e)))))))))) (q (q (q (q (w 0xb6c77984e918a9 0xa147784ef3837e 0x3c1c0df8ef30d5a 0x1bb463085a50b46) (w 0xf9e1f385a31e0a 0xcf45fd82210419 0xc42630c1490506 0x1bec3a543118136)) (q (w 0x36e63038db88e97 0x105a778cb9d16d9 0x9340e04ef386c6 0x3b2e1f28eca9e0b) (w 0x13ca06fc0df193d 0x1ec74d4c9f813a 0x3c2e0ce82b09e13 0x1ec22b8bbb16ae))) (q (q (w 0x176c51c4f0d9e12 0x3c4613c8b149e1f 0x24720ccc1991cb1 0x396658384bd094e) (w 0x20d63f1879b1069 0x1b7a6b6c27d1ad9 0x1fda789c35b0cce 0x3c5e31e8f158ba6)) (q (w 0x313a78cc24d0721 0xae278dc02d085a 0x177c3574f1d84d2 0x248c4c789209e3f) (w 0x24dc6d5893a9e43 0x254c1ec89449e47 0x174c6f343d99296 0x250c0ad89509e4b)))) (w 0x26644ef88410d66 0xf27900e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2878016373708952977426),(16,1008898684031033397),(17,8855247873136459685929),(18,217708402933788),(23,222656339492894),(32,12654718649889257062408),(35,129660319644891343849947155),(46,4464535452037144838166),(48,93091900048575593386844185),(53,4685981949314378358857),(75,1080956278068961333),(76,873787398823288983),(94,810733705035440277),(95,1153058408301404313),(96,231454378967090),(97,1873567271558668382),(102,8006720191787879833747),(103,28412966809694825110355993),(111,27505866598602031528951835),(112,1008921229322182856),(115,1603343596932210761),(129,954855485818429480),(136,12765570287405265018909),(144,1135011022027194517),(151,210015244001311),(152,4650170895791776491981330816805321861524324379),(154,1558297154224300058),(155,12617996332616565383199),(156,115463853326510728799469599),(159,963870386621178002),(161,123160268906652),(173,1720444884228071486),(180,15772041379),(181,8670879544034813395106),(183,1531270608053706825),(184,1121496923871936648),(200,2804202359321729925138),(204,8560118012049813168264),(220,855785096552505507),(228,1878217104151691282),(230,11437233557518980341782),(231,1720444884227678255),(251,1914091971422290000),(258,1058459173606678686),(283,10920972421984172711972),(285,10256777031044749778965),(305,72544109294885952004866184),(331,122060086517846),(335,28714976930695593230434332),(352,11437553315291882373142),(372,100063678767129),(377,1585320400987349023),(392,74960226935671980496707731),(394,1585377027581288542),(417,4169446090902021226537),(420,208915598368797),(423,4021732515179359797276),(425,112162871140533),(428,139101912670395),(432,138551150198964),(433,14228742341),(440,28714792440736857998065692),(444,2877975834164675854366),(453,139650796044470),(454,1121514519010992287),(459,15235301522),(462,1468227909583437895),(463,445897599628140562),(472,136904366022857),(474,119861129764959),(476,187473309876274),(477,1607854893543809118),(483,954873085387014293),(490,12618144951404268740681),(492,76776087785534663959494724),(493,8338914723448055431363),(499,17114521783),(506,1859730),(507,12101573072443377524806),(508,3136315827836940525593),(510,812187196398708364145649328153),(530,7343049350197241128486661276581930),(546,7748821409414953153042148969898012),(548,131956429430987),(549,13624737989),(554,1153054011328929968),(562,210015244394575),(563,57496048243611211470866455578490322997),(565,100065961246871),(566,7748727318113949510539879071154242),(569,963885232645791938),(576,871539107576350050454855843870),(578,8228049585029373919379),(579,123710025162926),(583,33852911673072115048103966),(591,633897843965326329546490314912),(597,1878054926387961875),(603,4685981960310501392457),(605,1540292101295194191),(618,14315105791298295660616),(619,25692699261632521009700889),(623,544983389372465174),(656,614085967338297850455674658953),(686,138553499271380),(688,968378385838825619),(703,1715923141182242890),(706,1603343596931948585),(723,1144037465621479638),(725,15772065955),(742,5172564149925036238490903493378184),(743,77380587426671405947003028),(748,208915598319661),(754,1878069769795158066),(782,945890766783391141358333550674),(784,15570722982),(785,1630365194897940554),(786,8376907545761727842981900785958971),(788,11437260579666835972118),(800,13577312605488443662409),(802,1153058409375523029),(803,195720250826797),(808,1747458785142210588),(809,114852565058357841791139870),(810,140202632208559),(814,132507057873052),(820,138554573168874),(821,8670987632625430446243),(822,131957302050973),(832,15772082339),(836,124824616492546812467724306),(839,1540282755446382662),(853,237501088940082),(856,1860056470931521615),(902,1153060608600187068),(907,213859441066002),(908,3984938119419493122068),(909,216058464321554),(910,140202162643134),(911,218257487577106),(912,117661368910023),(913,220457182003228),(914,224855362748446),(915,27985420396),(916,563012082405384233),(917,202866405654608),(918,25692699203085725853958164),(919,3547445),(920,25703719025),(922,112163609436357),(923,213310356422684),(924,940872817863847750213086593054),(925,220457316237342),(926,206720266993785),(927,222656205258780),(928,213860246470686),(929,3416427),(930,217708537167902),(931,233103042428978),(932,231453774987314),(933,1148557009375371445),(934,235302065684530),(935,1030031402612367521627907743794),(936,767561210961707746907247755289),(937,208915598368813),(939,228706942304350),(940,76169189234391357053116441),(941,136902688047257),(943,3350807),(944,8597196167026361032852),(945,3514649),(946,1121500773102297254),(947,3186971),(948,119855291031639),(949,14056689230934203318292),(950,69293757475227655951591546809313935381),(951,3514711),(952,136902688039065),(953,1765429197884588056),(955,229253677752355),(956,3136257270044453732370),(958,3449129),(959,3481897),(960,3219755),(962,4612122919273658540085),(965,1841999188716781608),(967,3416373),(968,3449141),(971,15975132598552018321428),(972,3383607),(974,3449143),(975,1540282755446251587),(976,3547447),(977,186922681409555),(978,3383611),(979,3416379),(980,9371954918371161071774),(981,12617996332616565317663),(982,3383639),(983,15571017923),(984,3383643),(986,231452701007907),(987,3252549),(989,3252551),(991,180876911222852),(992,1896059428487610376),(993,1914069978505052168),(994,3219787),(995,2892123),(996,11437553315291949621270),(1000,3514715),(1001,3416411),(1003,66526158405705),(1004,3449173),(1006,26297272793357482698620953),(1008,38386752472045791952150553),(1010,3449175),(1012,229254751731762),(1014,129207784521901),(1015,8670987648569087393987),(1017,13020618931),(1018,1932106369059242057),(1019,486442641329258546),(1020,1148521271623344298),(1024,3023201),(1025,3514721),(1026,136903493492920),(1028,544994935116857380),(1029,3449189),(1030,441399498229973028),(1033,3383659),(1034,65289410679062857581273236),(1036,3481963),(1038,6789217068525479542932),(1043,38387564232380473804513353),(1044,11437373172956055117849),(1045,1860040527677186103),(1046,959367887847751827),(1047,1058470172213076181),(1048,11363757331797856657449),(1049,9298240006267967471818),(1050,1029994525652250587690699112473),(1051,37782916629923850497703956),(1054,544997683829129289),(1055,4612194957624632320041),(1058,15532644931812305838116),(1059,1724940786200199241),(1060,9298240006267094999235),(1062,1540282755446284355),(1063,1062978719843754157),(1067,562982392772861988),(1068,71032472540147332377280711),(1069,3136275284443835736089),(1086,123709958054089),(1096,1153060608599883932),(1121,99136086609449551277662233),(1125,209465488687166),(1132,140754200305865),(1194,100067638714425),(1195,972894630655205529),(1196,8375718130255870181526),(1197,1044943977483493545),(1198,972895730301067417),(1199,129758144274627),(1200,544994384287301682),(1201,3121509),(1202,4612194984014857781316),(1203,215509513912350),(1204,2877989338365145890834),(1205,8338914723447854104771),(1206,1008922878186094661),(1207,34156213174252132622835785),(1208,1720444884026351671),(1209,139104127639708),(1210,563016481123041336),(1211,15168102547),(1212,6161757490262521077810),(1213,586854307718535750471763902618),(1214,2804202360970796040210),(1215,25692477869176789232009237),(1216,1062978719374139562),(1217,216059135492124),(1218,2878034374362090684444),(1219,3121521),(1220,1139541013624758459),(1221,16980336812),(1222,3468379745757912539161),(1223,195720653922372),(1224,1925298),(1225,1148540515224240286),(1226,140202699612334),(1227,93694961032856553415655449),(1228,3481957),(1229,3984978655114875707442),(1230,855786745484255386),(1231,140202162479263),(1232,186926976639058),(1233,8264952076524132671509),(1234,1531271707766464541),(1235,3088741),(1236,140204713058526),(1237,140201558532283),(1238,7010609527555657932954),(1239,140204444623070),(1240,1630371791967707210),(1241,1630365194897940522),(1242,129206173786275),(1243,1121518367436087446),(1244,26374594578),(1245,102266795630643),(1246,1148554809278136473),(1247,1603335349118509092),(1248,1153060608667066549),(1249,11363757331797856657444),(1250,136903627710614),(1251,136905372737752),(1252,1121496924677259414),(1253,9187446923243293974664),(1254,968391031363518614),(1255,179775386009630),(1256,3137879),(1257,118211795820694),(1258,132504641650854),(1259,27649843256),(1260,1148538315932745878),(1261,3088753),(1262,23958855736),(1263,3383679),(1264,25703686200),(1265,37783101309035419548426281),(1266,1121523865061073065),(1267,3416405),(1268,12986944728737325310021),(1269,66526158405700),(1270,4464621033075992297528),(1271,25692699185069677875593241),(1272,2924885),(1273,14093884491596361850967),(1274,3514709),(1275,100617462030486),(1276,27918278712),(1277,227057674862654),(1278,986406529182982294),(1279,128106796474565),(1280,1720444883154198590),(1281,1153058408234655928),(1282,1121523864994226360),(1283,3416445),(1284,3121529),(1285,122060220686486),(1286,1058466323385409690),(1287,1121500773102297238),(1288,1724940787072729136),(1289,1139515171880214682),(1290,1144037462735388731),(1291,28685404098480700806685072708070102317776863928348),(1292,855787295844245658),(1293,210015244378174),(1294,1121515067961417897),(1295,3449209),(1296,1153058409979502793),(1297,139104396091548),(1298,3416421),(1299,1607829052335882248),(1300,1013430327178879126),(1301,572023680512278584),(1302,15704399981),(1303,1153058408301519029),(1304,140754200436952),(1305,29622150960302523693850649),(1306,113262516822174),(1307,69827109437502),(1308,127558517186761),(1309,140754602877135),(1310,1720444883154165822),(1311,1148521271623344282),(1312,127558516924585),(1313,3121493),(1314,186923084324932),(1315,10921224623562902765576),(1316,1144036913717919911),(1317,3137893),(1318,8080529691030267969683),(1319,1121523865061089461),(1320,25502392433),(1321,2892117),(1322,999919527357014163),(1323,8707921653169563066538),(1324,1558298803491758106),(1325,12987016787982039982112),(1326,94905288805022433649508378),(1327,562982392571437081),(1328,3468379745759724617748),(1329,1724930340168548422),(1330,28186746988),(1331,3137917),(1332,15772483782),(1333,1153058409375244441),(1334,1153058408301502617),(1335,15571107879),(1336,15570067495),(1337,3481969),(1338,14093884482798926389303),(1339,636369190498259519748537761928),(1340,93700089840237626924662839),(1341,3481929),(1342,69827109306430),(1343,8389599292),(1344,544982289659494420),(1345,66527702040612),(1346,968391031161823382),(1347,1603468390025469988),(1348,1044959371854200990),(1349,14228693186),(1350,127558517186755),(1351,130307833209004),(1352,127558517186767),(1353,119860593516738),(1354,15570690211),(1355,8560118013149794607240),(1356,819753549076562071),(1357,139104396091605),(1358,1153060609002741948),(1359,6752323574330410852500),(1360,264946674236744959268122492955),(1361,136904097587401),(1362,4132570630348928827422),(1363,486442641933377609),(1364,8389599340),(1365,23958888556),(1366,68726725296196),(1367,4612194984565418999881),(1368,207263646760980),(1369,25502392427),(1370,27985420395),(1371,1603340847549161545),(1372,1531270608053510169),(1373,75264524651094624347521176),(1374,8389599345),(1375,1859690),(1376,124258304442537),(1377,11363460092572981239833),(1378,12617964804669589348377),(1379,127248002195537178070016022),(1380,1153058409979224233),(1381,13624697010),(1382,208915598762044),(1383,828761849185206293),(1384,139104932995256),(1385,195720251088973),(1386,1751948089373245458),(1387,1477228511432826888),(1388,1603340847549096009),(1389,13577312605488510935113),(1390,1121499673590669476),(1391,4612172466017593229372),(1392,1720444884026662999),(1393,14093884491596361900119),(1394,486442641329111076),(1395,1044926381538812015),(1396,3984938119419493163028),(1397,1148557009375559868),(1398,70730351788226115544473747),(1399,195720318378020),(1400,124258102993059),(1401,4464553466435654320178),(1402,186922815889428),(1403,1153058409375244457),(1404,9187302805307043135638),(1405,210019539738718),(1406,8560226109437798056007),(1407,1720444884228071518),(1408,11946729635),(1409,1585320401255981136),(1410,12987016787981838770249),(1411,186922815889476),(1412,855786745484386458),(1413,186923084324937),(1414,12617996332616565317657),(1415,1751970081485447198),(1416,136905372663992),(1417,25502916733),(1418,227055728476210),(1419,1531305792627163204),(1420,15839617226),(1421,544985588395606036),(1422,3137847),(1423,1585329197751713865),(1424,93090424309049696622772249),(1425,1121514518675529864),(1426,14056855885013418942489),(1427,572023680512303195),(1428,1153058408234393753),(1429,1032507282617020698194937790500),(1430,614082641722238621718240624804),(1431,7859159751647963676819),(1432,170980635459634),(1433,15532581896262875619353),(1434,126951526295940548000292908),(1435,68727597793336),(1436,572025879535640670),(1437,572025879535648862),(1438,65289853400927223680278664),(1439,68727597834296),(1440,34155733495849773070622790),(1441,208915598368821),(1442,103366736637257697078992921),(1443,13135054675108634132578),(1444,70730351788226115544768659),(1445,208915598811243),(1446,4685896365526550503446),(1447,15168102581),(1448,2877899259225504448536),(1449,12655038424156780027926),(1450,1531273906789720089),(1451,139101912670389),(1452,138554371817629),(1453,218259165700130),(1454,127558516809891),(1455,8338766090915047293074),(1456,855787295843999891),(1457,186922681573396),(1458,8191322749861524390040),(1459,837767947586076827),(1460,7859159753297432559769),(1461,1891580569482674205),(1462,122060220833993),(1463,3449161),(1464,8670992153819391287450),(1465,75264192533138454508535960),(1466,188574767890526),(1467,15168135351),(1468,563012083211141200),(1469,563012081533206601),(1470,140204713124062),(1471,12544177830021535309847),(1472,1603343596327903268),(1473,11363464597822077575204),(1474,23576045938027306682605586),(1475,9408974521053518495966),(1476,3615985224646304251954),(1477,128656686538949),(1478,1017920730653180084),(1479,999917328065355935),(1480,1153061706165313694),(1481,3615944689500274729001),(1482,140754200109209),(1483,186930399240277),(1484,186931608191176),(1485,9408807860375689478291),(1486,140202699579566),(1487,13422469189),(1488,1148557009912471767),(1489,140754602647727),(1490,1044948376536735902),(1491,70125925762904697058353310),(1492,1067476271016558792),(1493,64079857656643871470452882),(1494,1148554810352271576),(1495,1144036913717919918),(1496,554662427526912150489925845128),(1497,112712626946228),(1498,12617996332616565530703),(1499,106398090135930782821769248),(1500,16980385964),(1501,16980287660),(1502,596758434119163686108693807280),(1503,38387564232380472663433271),(1504,1720444882482815007),(1505,104465886896278),(1506,1720475121737383995),(1507,11585127268431583174682),(1508,855785096552530089),(1509,9187437918794227794073),(1510,981901272838471763),(1511,1630397080936497259),(1512,1157564208227565770),(1513,140202431144126),(1514,999917878962102467),(1515,1139515171880214698),(1516,972895730502492310),(1517,210564866211900),(1518,9187383865151929393302),(1519,12080996517),(1520,116560313409685),(1521,1153058407294771353),(1522,1053958868621434964),(1523,1540300897656692806),(1524,15772205222),(1525,15771942983),(1526,1720444883153936415),(1527,1720444883153903647),(1528,11437481256048577101871),(1529,208915598319645),(1530,1153061707440677054),(1531,1067481766225600674),(1532,9335110951675620638893),(1533,1004406083547447455),(1534,8560302678328850587844),(1535,8670969634171249090758),(1536,129758144454863),(1537,9445818460807802511536),(1538,124259244040358),(1539,1891581668994244670),(1540,1135019818724262044),(1541,1135030265628303540),(1542,855786745887121577),(1543,8633891473697612832933),(1544,15772237994),(1545,15168086163),(1546,118761551593629),(1547,76170591758970140204040388),(1548,8670951612625645363363),(1549,762626076966171254961583095862),(1550,8707921672961980162206),(1551,6936804533563573993620),(1552,103366442524835),(1553,15570878659),(1554,1004420376862843026),(1555,64987622049617355482882184),(1556,1004420374849577106),(1557,15772180658),(1558,9482711950605160300746),(1559,9371954918370892693679),(1560,1720444882952609847),(1561,131957099831405),(1562,195720318378052),(1563,195721459228740),(1564,13135225823437870047300),(1565,115461271264294843655635003),(1566,1144042956669296749),(1567,1720475121737252923),(1568,100064081469499),(1569,1720477324451766366),(1570,115459278781731209726378008),(1571,1004420376862851223),(1572,132506319397062),(1573,140201558532279),(1574,8670987650768714547362),(1575,1085496717980811420),(1576,8892389113697800577180),(1577,563009333626552370),(1578,13288988835),(1579,89464975092337560468619289),(1580,1053942376752324662),(1581,12617996332615760011289),(1582,34155733437280435375947804),(1583,8560293671679284551816),(1584,579423343010606505986220114079),(1585,7969961830873486770324),(1586,1062978718233125037),(1587,11437260581316170539046),(1588,1144037465285902431),(1589,819754099503210553),(1590,1693453527530406009),(1591,98967321780281),(1592,1540282755714834454),(1593,1153058407294886041),(1594,445899247150415890),(1595,3136257265096450080786),(1596,12544177830023951458341),(1597,2877899259225504415765),(1598,1121515067961442473),(1599,9187528005082104258754),(1600,124258572878019),(1601,567647814427716996337675647043353148882962),(1602,9187455938690563891379),(1603,1139543212648317130),(1604,186922681647181),(1605,1765480878152605755),(1606,1878054926186668085),(1607,337809559236395026),(1608,140754200207561),(1609,2804103275731411501080),(1610,210563054059570),(1611,1873559573903425609),(1612,38387010757986372278476850),(1613,421968579764885573702909716409178833223698),(1614,102266125508775),(1615,999917328065044627),(1616,544994935116832809),(1617,67707815720607179921850504),(1618,1153058409375260825),(1619,25390246315180194898550802),(1620,1270046982970499095),(1621,1153058408301519001),(1622,1153058408100192409),(1623,230905831325756),(1624,1153058408234295449),(1625,140754200436920),(1626,12986944728734103691285),(1627,1878059873988993079),(1628,70124745022643199228035208),(1629,26106159122),(1630,38386272807148185243189276),(1631,7220852289221612606357741884391452),(1632,10330856755609085313032),(1633,8265109707462920052887),(1634,1008926177527169213),(1635,29319808824936074954014793),(1636,8855491107651666583633),(1637,6863008520379243937848),(1638,1004406083547381919),(1639,7932955736791659724953),(1640,1585320401457225801),(1641,70125667485961969869537416),(1642,999917878961954969),(1643,544994935720812585),(1644,129758144192687),(1645,119855291048031),(1646,1153060608600088764),(1647,115463853326510728799469615),(1648,1121514519010205719),(1649,6198790602642570936341),(1650,14227824723),(1651,131957099847791),(1652,106394327247843223942012952),(1653,213860716535842),(1654,1531270607449530393),(1655,881506398395621404264207106084),(1656,1787965339506876434),(1657,1603340845535633449),(1658,25692551669660033990508562),(1659,999917328266371222),(1660,210564865810485),(1661,12101424440460393652249),(1662,140204712927454),(1663,66527030820914),(1664,11363577187812761837597),(1665,13504102090495597592622),(1666,1540282755446382614),(1667,129758144077987),(1668,1458275),(1669,1720568580225638479),(1670,11274723365),(1671,128657222557782),(1672,140754200223945),(1673,140754200223816),(1674,1603340846676647972),(1675,118210856075422),(1676,15839617194),(1677,544982287914541075),(1678,16980287578),(1679,1153061707037786271),(1680,20106297634198736015212106583418060828),(1681,563016481055932472),(1682,118210990121110),(1683,1004423127856693406),(1684,98966449619093),(1685,1144031961552691283),(1686,118210990366873),(1687,216059739791394),(1688,8855491120847215517792),(1689,12618144956902162472982),(1690,7748737179928536990979777939333202),(1691,8338820134110173135010),(1692,132506319511753),(1693,8855491096657959706676),(1694,128654940856372),(1695,124258102993071),(1696,1630372891680661546),(1697,229256563482677),(1698,207266330927157),(1699,562982392772861993),(1700,103366736655276494440292377),(1701,90069069184355891866329122),(1702,1787975785941057554),(1703,155585995964444),(1704,136903694680233),(1705,1540282755445907475),(1706,22972025781609006702493714),(1707,579412764798963876194101248154),(1708,9408897926320587399322),(1709,1540282755445858323),(1710,7969822188495894118536),(1711,1058470170803527855),(1712,77682892871217739491279004),(1713,132506319134886),(1714,127556637810857),(1715,1058466322579734674),(1716,186923084324884),(1717,139104932995288),(1718,1139513522209980564),(1719,140204444623064),(1720,12617996332616766644249),(1721,140202632241335),(1722,131954214576300),(1723,140202431078590),(1724,1062978719844098255),(1725,1540284404982276118),(1726,1720444882751512638),(1727,1148554809278374072),(1728,1540300897656692758),(1729,1540284404982276166),(1730,117658147291287),(1731,140204713058494),(1732,26297272851904277854363673),(1733,1153058409979584713),(1734,1387139475112747028),(1735,1585336894333050960),(1736,75262569062031781549850772),(1737,8043627195683594125458),(1738,481931894876307492),(1739,572023679639838782),(1740,131954080358574),(1741,64382716206256697879199880),(1742,66527634800690),(1743,1720444884026613847),(1744,1697919189308506192),(1745,130305551278274),(1746,104466155389085),(1747,1049458024417632450),(1748,12987079847173117632589),(1749,544997684500004920),(1750,76171071450858006582247596),(1751,7933059328928870760594),(1752,1603350193397932105),(1753,127558516859049),(1754,132506319184041),(1755,139104395993275),(1756,1085485721992110233),(1757,7859159754946901352601),(1758,15906349228),(1759,136901614280841),(1760,136903694655657),(1761,106665178718370),(1762,13020651699),(1763,1153058409375260841),(1764,1153058409979240617),(1765,12148170806),(1766,1062978719843934403),(1767,15168135349),(1768,534854781291855223646099546248),(1769,127558517047335),(1770,15167840403),(1771,242662544862056434120058617881),(1772,130307363242181),(1773,124808261599429),(1774,124808798503109),(1775,68727060840516),(1776,93091900062088041737895956),(1777,195721459228708),(1778,8080520683831013228691),(1779,66527030706212),(1780,1585320401456848921),(1781,64079857656643871470452887),(1782,66528037658660),(1783,32644613074284487991795737),(1784,1657386792527847503),(1785,1720444884227645487),(1786,1121500773102297111),(1787,66526292648004),(1788,855787295844245531),(1789,1121523865061089433),(1790,38388006945224995593953350),(1791,115465033918152339079446559),(1792,15167824019),(1793,1121528812662096025),(1794,878300893853974677),(1795,90717830348898),(1796,188572821504050),(1797,563012082405646409),(1798,11437233557519181594646),(1799,7859218298442515480729),(1800,7859159751647963676825),(1801,94569476980901),(1802,563012081667448905),(1803,819753550150434983),(1804,1711436585125765173),(1805,7859128224800700661913),(1806,93090424327065194845323289),(1807,37782916625420250870333460),(1808,810737553594581141),(1809,968374537346662553),(1810,38386973864500974376697878),(1811,1148520721666203814),(1812,1044959371652800675),(1813,229254013558852),(1814,1585336894333083728),(1815,7859114700806605160595),(1816,8560262141533687939208),(1817,140754602614959),(1818,7010591510958326538409),(1819,9298167941526634266821),(1820,76171182081805395611517137),(1821,25503334525),(1822,102265051635863),(1823,1080966173539803194),(1824,1135030265628426413),(1825,8191340768108593004690),(1826,860289795624386711),(1827,837761893560393765),(1828,4612172461069052846130),(1829,128656686538946),(1830,837769598329061427),(1831,8670956120623252308167),(1832,1022576859977044977297568448542),(1833,38387453497865138430525490),(1834,127558516924591),(1835,1121520017173307590),(1836,1531343734435389508),(1837,68726725369924),(1838,9408843879270526378036),(1839,97318457401512),(1840,563012081533132868),(1841,68727060734025),(1842,7047457964312231051411),(1843,1044948376268030098),(1844,209462804258884),(1845,968380583385489559),(1846,544994384287326263),(1847,999917878962151625),(1848,64685132308770366667554967),(1849,7896107292886314451095),(1850,106665178718354),(1851,7932955736241568268435),(1852,136904365645990),(1853,119860459299015),(1854,9445872505651323117724),(1855,8707921659766834151596),(1856,9187302806956243468435),(1857,15101239468),(1858,819742003801809045),(1859,12483518615),(1860,77077212341207866380173498),(1861,1139539913508995228),(1862,9187415407944057520296),(1863,1067454278904684692),(1864,138551150198956),(1865,138551150198949),(1866,76170185786467736184307865),(1867,1121528813467656393),(1868,15235039378),(1869,968391031027605652),(1870,14698586284),(1871,1139543212648120490),(1872,115461787854213491823665214),(1873,127557242003622),(1874,132505044328614),(1875,5131989433243117727418520215707794),(1876,115457101750653244953444382),(1877,139102516650171),(1878,539799590273130441112164728978),(1879,139102516650165),(1880,1153060608667197621),(1881,1148554810352115913),(1882,100065759666233),(1883,1121513418693992617),(1884,1121518367436087494),(1885,136901614297225),(1886,77682376290325531360313508),(1887,828762948696875158),(1888,3615985224646505578546),(1889,8892393620597372215465),(1890,1148536115768443030),(1891,41210611658986027296301700240565780628),(1892,1148519072331612335),(1893,118210990252198),(1894,1044959371854274718),(1895,4300326452619072284963998948040850),(1896,14020660531781639405628),(1897,855784546662473897),(1898,116558434312338),(1899,999917326454472854),(1900,8191322743263447990422),(1901,1153061707306426551),(1902,104465887043753),(1903,1062978719844098243),(1904,9445818460806795608232),(1905,13288915090),(1906,999917328065290387),(1907,9445818463005819003055),(1908,124808999657623),(1909,1022435327208923319),(1910,124259243942054),(1911,113262516986039),(1912,1148536116775297198),(1913,70125519893996081396629640),(1914,118210855977106),(1915,7010591510957521100953),(1916,140204712927439),(1917,113812943741094),(1918,905330739767566505),(1919,7969952814327376576658),(1920,1148531167496429742),(1921,999917329072120009),(1922,860287595661549730),(1923,7933027797684232372371),(1924,968391031027835033),(1925,6936804533563641110676),(1926,76472491149944878255120537),(1927,129208187281609),(1928,1860040527677186067),(1929,1153060609002479789),(1930,486447589131583538),(1931,508965587268436018),(1932,1144019320927740062),(1933,8892389113699948134556),(1934,11437260579666835972134),(1935,1458339),(1936,13135162773048992120900),(1937,74962034901201950282907704),(1938,66527634685988),(1939,13172119319289118203966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17aa794c673104d 0x25042e986e91496 0x15cc49d4a4b929a 0x15cc5254f2b924a) (w 0x292e4a689231272 0x25244a18965122d 0x3cbe14486ae9e5b 0x253449185731271)) (q (w 0x249c2b9893c9e63 0xc0c1544f3392a6 0x1acc4d38c389e6b 0x22524d3c95112a6) (w 0x235279bc8af0326 0x248a79cc8d7094a 0x20a79dc915094a 0x20e06b80d90236))) (q (q (w 0x3cf6301817d0d5d 0x297279fc98f1289 0x30cc2f54a5d84d6 0x3d0479f894a9e83) (w 0x45407d4f3f944a 0x3d0e01a838e9e83 0x9c445d4f458066 0x3d2601188b29e8f)) (q (w 0x23d27a5c24b0c65 0x3ad435a4f4d8d66 0x252a7a8c8f51e9f 0x3d4e61989450c7a) (w 0x6127aac383006d 0x4451342038406 0xb2438886c8944f 0x3d6627283ee9eaf)))) (q (q (q (w 0xf2a7adc2891e3d 0xd927aec4010742 0x254a1b2c0290056 0x139c2d74c399872) (w 0x139e01880351eae 0x3cb27abcc330da5 0x245c4a78925094a 0x1acc79f883a9e5b)) (q (w 0x3d060258f409e7f 0x25327afc4a50685 0x253a7b0c947131e 0x281c35989431566) (w 0x1ba442f885d143e 0x3d962b38f63934e 0x254c4a685d31c15 0x3d9e48d89471216))) (q (q (w 0x1aba7b4c95511e9 0x3e40074f6b865e 0x3dbe3068d369edb 0x12727b8c1a10461) (w 0xaaa7b9c40f08a2 0x21047a64f758602 0x3de61d083ee9eef 0x3de27bdc0a7001d)) (q (w 0x1d40074f7d8802 0x3e0672388a09eff 0x3a7c1c27b0559 0xebc7b14f858746) (w 0x3d8a7c3c3691ec7 0xd41c44f638ace 0x235c586886a9f13 0x18fc46f4f8b9e72))))) (q (q (q (q (w 0x18fc4904f8d91ba 0x235c04b88a89f1f 0xd84118802c9f23 0x22d27c9c07500e6) (w 0x238c4a9889b0046 0x34ee69d88b68047 0x23844a88f491131 0x3e56251847c9e93)) (q (w 0x13cc275850708d5 0x3cec2528f8e9f2f 0x2cbe1408b2e9f1f 0x3a7cccc651cfd) (w 0xd4c1574f9b8786 0x4640a380fa9f3b 0x3e8651a86029f3f 0x3e7c29d814f0b3e))) (q (q (w 0x3d4c5564fa38016 0x249c6fb894e955b 0x3e7c29d4fa59232 0x2a2c7d4c00b1f4f) (w 0x9343014fab86c6 0x3ebe13887f69f5b 0x3e8c7d5860b1ec9 0x3d741b18369075e)) (q (w 0x115c1e78ddd1516 0x245c58389249f47 0x26644fa88410d66 0x2d5c5af4fb1901e) (w 0x1bb42cf8c4b0dbe 0x13ba5afc00d0016 0x16bc1c586af059a 0xe3c0a78541006a)))) (q (q (q (w 0xe2a5afcb5f029e 0x3d0c2d74fb3859a 0x3e8c5af853a9e87 0xf3c00584111f3e) (w 0xd8c7ae8a8b1bba 0x377c4a44b5f88ae 0x181c38a4f5d929e 0x1aba7cfc6ef0c16)) (q (w 0x2e2c29d4fa38fe6 0x23da7dac033028e 0x1acc41d8a070daa 0x3cfe79f8f5c9f6f) (w 0x14f422b8f9f0791 0x3e9a7cfcb5f0a8e 0x3e7e7cf800b0746 0x23da7dcc5d10c05))) (q (q (w 0x91c34f83af155a 0x28d47b980371f72 0x1bb42cd859f1efa 0x151c29e8f9f029e) (w 0x3ee479f4aad96be 0x91c126870f0d3e 0x151c1d783c90c16 0x3dcc22b89ff155a)) (q (w 0x3ea45af853d006a 0xf227b9c0351716 0xe3a7cfc44b1f52 0x3dce7b98aad1f6a) (w 0x30e27d4c711145d 0x212c40589df0dd2 0x3d4c1ec86d110a2 0x2d7c2a38f869f77)))))) (q (q (q (q (q (w 0x3e1e7b98567155a 0x18446ed8fb30d5d 0x131c7c384ef155a 0x3ece22b89ff16be) (w 0xdc7d984e70715 0x115c4ff859909de 0x2d7c2a384c70a7a 0x3e1c7b9814f155a)) (q (w 0x2ab47b9814f1e86 0x3e7a273cb5f0a7a 0x31bc47a4aad88ae 0x3d0e3038aac96bf) (w 0x228a7b9c055001d 0x16ac0074f87868a 0x14f45c34f9f9826 0x304c0074fb38a8e))) (q (q (w 0x3d0c3058fb29f7b 0x1527a1caad1f56 0x52c0a3800f050e 0x2fa27dfc6811f67) (w 0x2ffe7df8bff146a 0xe2a59dc5731675 0x132c1e18f4317fe 0x27fc556840f1f56)) (q (w 0xe22207c4e708ae 0xe3c0a7859f1896 0x103c2998f99029e 0xbdc7c1440f89ce) (w 0x235479c89ea89cf 0x14ea5ffcf49142a 0x2344354f4396ce 0x9fc0074f9991ae)))) (q (q (q (w 0x3efe17a8f829f57 0x3f060918125055d 0x2d0c4588b4b115d 0x9fc140800e9f87) (w 0x3f0c7c686d09f8b 0x53c2cc8fa09f1b 0x3f0e2a1802c9f43 0x3e9a7e3ca1511c9)) (q (w 0x369a7d3c00b086a 0x53c01b4da7898e 0xcb419282309f93 0x3e7613e8f9c864b) (w 0x1aba7e5c59b09d5 0xc961c08265064a 0xe043038995170d 0x103c2a384570792))) (q (q (w 0xcea7e6ca8b0a7a 0x3e7410f819b1eda 0x13aa7e7c27d06a6 0x13c27e8c37d1a4e) (w 0x3f441c8814b029e 0x3f4e14481a09fa3 0x3f5622b86070791 0x1abc2e885db1e7d)) (q (w 0x3eea7ebc283075e 0x2db47e8856719b2 0x15cc6874fd186d2 0x3cfc5258f691e46) (w 0x3c8e4d38f531f76 0x176c7eccdc50d5d 0xf247e88f231fb7 0x3f3c1b483af13fe))))) (q (q (q (q (w 0x14f42a38fd51fae 0x132c74e8fcd1b4e 0x369e22b840f1516 0xf22791c14f1f69) (w 0x167c23e4fb58c1e 0xe041c18fcd806e 0x3d961b48f649f9f 0xf3a7e8c47d006d)) (q (w 0x3f7622b8fd78c0e 0x1bba7efc2010c6d 0x3f3c01b869508ea 0x3dac29d4fcf8702) (w 0x3c8c7e78f631ed7 0xe841d1840f06d2 0x369c7ee8547074a 0x103c7ee8e9d1fbe))) (q (q (w 0x3d8e6d383a50746 0x3d944c9c3811325 0x250c2e98f5c9ecb 0xebc7b28f6a9ebb) (w 0x369c79183a50746 0xe047e64f65881e 0x3f3e7d084ea9f9b 0x37dc4a1898f1291)) (q (w 0x244a7eecfb11e42 0x3ec47ee8915131e 0x1b7a7e5cfcb1fbb 0x262c1ab85410e26) (w 0x103c1d78f651f96 0x10447b18da70742 0x24f27b2c457079e 0x15cc5038fcb8da2)))) (q (q (q (w 0x3c9c3598f211076 0x3eec4d38a4b1eba 0x3d4c2518fcd1f9e 0x14f426385470786) (w 0xda41d78f631eca 0xe941d083a308ae 0x103c6d3895f1e46 0xdec1418d569497)) (q (w 0x92c12382309aaf 0x3c8613e8fd29b4f 0x115c525860b0791 0x349e6938eb89e47) (w 0xda52aca55001d 0x182c1e74f2786f6 0x3d965bb8f6e9ec7 0xe840068a4b1f5a))) (q (q (w 0x103e2078f23074a 0x23c2525c31511e5 0x3e1c5664f239566 0x3f3629e8a8a9f77) (w 0x22d27e7c5471515 0x3c8c47b4fd38326 0x20ec7f1ca071fc3 0x115c1e44fe58d66)) (q (w 0x3fa67f288f49fcf 0x2aca7f5c5d30bdd 0x254c61c8fed92c6 0x4fc06b4c39928e) (w 0xb6a09fc0db105a 0x26ec7264fef837e 0x39360fd80369377 0x3a7f8c04d001d))))))) (q (q (q (q (q (q (w 0x112c58c4ff39a0e 0x3fce7f9802c9feb 0x3fde4758ae111dd 0xb6c1698311001d) (w 0x3ac07a8ff28623 0x178c102863281d7 0x3fce024800e840b 0x28544684ff989de)) (q (w 0x3f3438a86f09ff7 0x3c7a7fecfd5081e 0x17446094fff84fe 0x40067ff8f3f001e) (w 0x237446f85d31bbd 0x3f348008a150046 0x3ff67ea83af1ffa 0x22b27dac4571f69))) (q (q (w 0x3ed47fe50019c32 0x17c417689dc9ffb 0x221c7c088a11c7e 0xbb60118a151e92) (w 0x30042d08c1d17d1 0x176c7cf45f18bb6 0x1bda176c2ed110f 0x100417685f18be2)) (q (w 0x3f5420783af0c32 0x7ec31942ed9ffa 0x237c5a188b08803 0x30760cb818493bb) (w 0x3a176cfb505d9 0x3f341764e3f9c02 0x3d26187881c85db 0x3d3a7c0cf8b1171)))) (q (q (q (w 0x3f3c1764f8b9072 0x174c31e8fae85db 0x3f3604688769f6b 0xdac1b681f312d1) (w 0x342190c31f0642 0x1004016436b8616 0x2484586887886db 0x7418681e08803)) (q (w 0xc8425788ea9f9f 0x45e08b8b668643 0x12be13d82f50551 0x246a7eacaff11bd) (w 0x3cac4a84d2b9a56 0x3ff6027800e9e57 0x400e46e8097115d 0x401646f80971161))) (q (q (w 0x2372803c057055d 0x244a61dcc3b1faa 0x23a27eac921160e 0x249a804c8eb094a) (w 0xda805c9191bee 0x3e1c468500d813e 0x2fd2808c6d5201f 0xc140404bf58e02)) (q (w 0x3dfa809c2af0552 0x5e440e45ab8b56 0x9ec17c8f830d5e 0xbb43058fe682f3) (w 0x405604b88a285db 0x406647c901791a2 0xb4a80dc85f1885 0x202c61a501d837e))))) (q (q (q (q (w 0x30be01a8c2ea03f 0xda101c203006d 0x9f478f502199b2 0x409632188f0a047) (w 0xcf2813cf1f001d 0x335c4a250298412 0xd0a66bc89b116a 0x3f4c44d502b84d2)) (q (w 0x40b673a86ae9fa7 0x177c10181bb006d 0x11ec30142038512 0x40c67ad800ea05f) (w 0x3c9461a86431fa5 0x3c96359883b144a 0x3c819c28b0d5d 0x3fd63038ff4a06b))) (q (q (w 0x40de01b80f70679 0xcda814c2892051 0x60c35750399b8a 0x40f637f8ba2a077) (w 0x2454464898d10f5 0x1a7a81fc8b11246 0x704817504188ea 0x9143015043806e)) (q (w 0x411e1738888a08b 0x6cc12750499176 0x41366b8886ca097 0x413e48a8df71245) (w 0x41464788aff11e5 0xeec61a505393be 0xcd21ddc9431292 0x18f41dd505586a6)))) (q (q (q (w 0x22321ddc9431292 0x180a82bc8a70326 0x416e10690598492 0x41762e9867312dd) (w 0x30d4478505f8c7a 0x3c9679288f0a0c3 0x289447b902520c1 0x418e1d786b31076)) (q (w 0x190c7bb89991869 0xebc831894f1286 0x2b7e2e98ade9eef 0xda831c5d31289) (w 0x362443c5065a07a 0x225449088af1226 0x33cc44a4d899206 0x41141184cf3986a))) (q (q (w 0x7e4357832b1e42 0x33cc61a88aea08b 0x217c833c80b19e7 0x419c42850699ea6) (w 0x246482e893ca0cf 0x3d9282ec9451212 0x3d961d283a1001a 0x21fa835d06920a1)) (q (w 0x242448c889b10b6 0x41be2c68036a0db 0x40144698f2911b5 0x3f1c50a8f912006) (w 0x167401b4f299ea6 0x1d0c4d94f918b32 0x3d4c82e894a9f8f 0x401683688b4a007)))))) (q (q (q (q (q (w 0x41767948a0f1edd 0x41b614481fd0679 0x370e8368dc31611 0x115c1e685351d3a) (w 0x27021e6c40f05da 0x27061d78bff0e26 0xeea5ffc95f0799 0x3d4c4d383d91552)) (q (w 0x2ffc2a38f7687b3 0x2aa65038f22934f 0x41ce372907190ba 0x3f5e22b89a71fad) (w 0x279c5038b4b1fa9 0x402c82786b31076 0x166c1ec4f2d9e5a 0x159c1d78fd71e5a))) (q (q (w 0x26b2796c9a717fe 0xebc7ee49ad86ae 0x269e4d38fd717fe 0x30ea1ddc3bb12a1) (w 0x28944ef8f611a7e 0x159c359883b1072 0xe842b383af0776 0x3e444d68fd7074a)) (q (w 0x14d4796898b079a 0x2ffc4d3859b081e 0xbb21e6c6050777 0x14f47b149519b86) (w 0x25424d3c3bb08ae 0x252a5ffc535081e 0x30ee49e8909163e 0x370e74e895f17fd)))) (q (q (q (w 0x3dbc7b281791e51 0xe941e1860d1b86 0x132c74e8bff001a 0x115c4ff83cd0776) (w 0x115c7b189a7185e 0x3cdc40649a78776 0x269c2a38f62901b 0x30ea4d3c3bb08ae)) (q (w 0x266440188530da2 0x17c47a99061101e 0xf342b383af0c16 0x3df420783bb17ea) (w 0x1bc22f8c9a70b3e 0x269c2f88bf58df2 0x30e22f8c3bb081e 0xb14055830520d6))) (q (q (w 0x297c43d42c58d92 0x225c4a588df1162 0x183438882c4934f 0x13bc00586af0c62) (w 0xebc4ff83c91bb6 0xf34299856708ae 0x17c42ce859b0b0e 0xb162a384c70776)) (q (w 0x3a7416283c312a1 0xf3a162c535081e 0xb1616283cd88ae 0xb122f8c9ad1315) (w 0x3e12162c3bb0c16 0x14ec8368b090516 0x1acc554883a8777 0x9f410f905492a3))))) (q (q (q (q (w 0x281c8084a5f9f3a 0x250c6fb891297ff 0x122c47d4c399242 0x7c1b54c3b9222) (w 0x310662088f886d7 0x2d926e1c5731219 0x21426fbc4eb0a02 0x3d4c72d4f29a03e)) (q (w 0x150c0168fdf1872 0x181c2758e371f4a 0xd8c6ee83cf0822 0x115c4ff82c5075e) (w 0x3c9679288f49e5b 0x3c9279bc80b0ffd 0x297c1d78ff50c12 0x115c2078e9d0996))) (q (q (w 0x2af44a24f259e5a 0x3d741ec8f311e2e 0x3f7c79f86a70d4a 0xf641d2839687b3) (w 0xebc29d80f91e4a 0x131c275853d1d3a 0x3cb4162845713fe 0xf6429b83ba87b3)) (q (w 0xb142078f2d1d3a 0xbb44af8f7687b3 0x13ac7ee43d987b2 0xf3c7ef84110c0e) (w 0xebc4ff83631bba 0x151c4c582c508ae 0x27f44e0441187b2 0x14ec71e800b01f6)))) (q (q (q (w 0xe842a682c50746 0x181c2a0841105da 0x151c22b83cf0c1e 0x3dc29d42ed87b2) (w 0x1bdc17643d9806e 0x3dba176c40f058a 0x27fc3068b77208a 0x14ec1e4800d1d3a)) (q (w 0x182c6ed844b058a 0x104617684571ec6 0x1814306860b20b9 0x14f42a3840f12be) (w 0x376c00689ff1d72 0xf2400580fb0062 0xb1429d84111c7a 0x115c7b185490896))) (q (q (w 0x23c2176c2ed0c16 0x1bdc17644118ba6 0x3902162c2c5081e 0x10bc01b42ed8056) (w 0x27065848e9c881f 0x3f0a720c5451f39 0xf6c0074f258a7e 0x494226856487b7)) (q (w 0xcdc29d8e9d1e4a 0x1332796c0f91612 0xa2c6f24f3f9fe6 0xcbc217853a9bcb) (w 0x3d862cf86ee9ebb 0x7da104c209001d 0x46429d41f78916 0x3dde04d800e9ecb)))))))) (q (q (q (q (q (q (q (w 0x23427bec51112ad 0x33243454f85978a 0x378a7d2c941126e 0x195c2f54fc38326) (w 0x87c7094fd5877e 0x1fbe2f087ee9c27 0x1b9c11a823d0395 0x1bc0074235846e)) (q (w 0x8f61458f2c846f 0x19ae2f182890cd5 0xcf42ce8207006d 0x3e41458f2d141a) (w 0x8040ce82309faf 0x39d27fac35104be 0x399401b4e759bca 0x1b42732c28b1e5a))) (q (q (w 0x2742764f2d8c76 0x10d43f6500b801e 0x178476f501f8bc2 0x178c6bc82049dbf) (w 0x3fd632f8ff4840b 0x1762822c2690e9d 0x16d24b1c64712c6 0xa54260504f825e)) (q (w 0x36c4352816ea0bb 0x228c6a288d0a0c3 0x23f42b989009a8b 0x236c13588aca0d7) (w 0x41d6335800ea0db 0x20214ac2951501 0x33bc3f450778012 0x3192677ca250f1e)))) (q (q (q (w 0x129445f50798cba 0x41f60fc8334a0f7 0xcda83fc26b1629 0x66c75e50818496) (w 0x3c4438b4ebd83fa 0x1b4447b4f1199d6 0x2f565ea8fc4a107 0x421608d811d0555)) (q (w 0x3a72314c2e30c51 0x1fb474e50879d1e 0x1dc0b08814a113 0x1d5a0b0c5170602) (w 0xd6436f4757991a 0x8046f24c8d8a96 0x1e2e3c587cea117 0x25ca3abc4a50ead))) (q (q (w 0x17c3bc47cf8a9a 0x4236036800e8ef3 0xda847c09d001d 0x166c37750919ec2) (w 0x42560138e9ca127 0x281c84bd01111ed 0x2dc46f250999076 0x3e1c3694b7181f2)) (q (w 0x41d284ec8f72137 0x9c418f50758702 0xab40cd8e9c863f 0x14d44e0509f903a) (w 0x428e5598926a143 0x3af26bcc65d1af1 0x10cc8444ebd86a2 0x10cc7b28d78a14b))))) (q (q (q (q (w 0x3d9614590a09af3 0x3a853c44d0a75 0x2772854c383047a 0x129441549dd94a2) (w 0x238c48c8927119a 0x42ae5038e3a9057 0x42be35990ad9076 0x20e2858c4331065)) (q (w 0x10cc3f650b39056 0x13c8538aeca16b 0x42de11782ae95db 0x22fc44f8ab910d1) (w 0x42ee78086f2a173 0x2c21780fb0a75 0xcc7c440fb8066 0x2bce57988ea885f))) (q (q (w 0x21b27c4cded11e5 0x42f647488a31642 0x14ea3bcc0670ef1 0x26c44784e879d0e) (w 0x42fe00580aa9363 0x223a860c1871bc5 0x146453641038206 0x32ae28c8caaa187)) (q (w 0x1ec1828513027d 0x3ebe1de8fae827f 0x43161128227055d 0x431e48d83bd1215) (w 0x283a864cff31039 0x3ec1d58c4b1d0e 0x19c2865c27b0d5e 0xb7c41f467188b6)))) (q (q (q (w 0x433e1de87f6a19b 0x37d2868c26b1145 0x1340404df586d2 0x4356789898aa1a7) (w 0x434c15450d78e0a 0x2e4a869c22d1d1e 0x22dc485889d1a56 0x43661dc84bc9727)) (q (w 0x234c47e906b0ead 0x436e032886c8eaf 0x222286ec63d115d 0x129447550df8686) (w 0x239c676886ca1c3 0x438e42887d919db 0x1b2a872c9a10555 0x43a628390e7860e))) (q (q (w 0x20602581150101 0x3eee4688fbb11e1 0x1b1a875c2e110d9 0xbac26b50ed8e16) (w 0x104a877c4a509af 0x1b1a878c3d108fe 0x10bc37b50f385f2 0x43de18386c6a1eb)) (q (w 0x37ea87cc06d0555 0xc143664dfb8a32 0x1e6c41450fb8a32 0x12c62588ad4a1fb) (w 0x1f1469781f30849 0x25be31e896e95ab 0x21ec482885b112d 0x141c36550ff9162)))))) (q (q (q (q (q (w 0x23c44b788e6a203 0x34cc477510391de 0xc147fd5105811a 0x2bcc47a5107860e) (w 0x36f61178dbc95e7 0xf1a08bc32b022d 0x11ec7ac43c78996 0x44261478f689eb3)) (q (w 0x345a628c5e318a1 0x177c578510b837e 0x264e0a7899295e3 0x387a83cc02720f1) (w 0x166c7444e1f84d6 0x309e1f08c269d13 0x3e827c7c4b91f1d 0xac52f4fa18bba))) (q (q (w 0x35e62cf8d7894bf 0x173a4bdc27d12f5 0xc463045cf8056 0x3cf62ef8f3c98c3) (w 0x4026fbc3eb1bed 0x129466341019d4e 0x399607c8e64998f 0xc822e6cf410b99)) (q (w 0x19f465f43218d52 0x285e2378a16997f 0x18e47a5844f1cf5 0x28d430180370496) (w 0x1654378814f1d4f 0x1c04377858b0bb6 0x1c247898bb8a21b 0x1bbc2d28ea6a21f)))) (q (q (q (w 0x424c2ed86f11476 0x39de1438e769d4f 0x3e82786c3011e19 0x53c6304fa187d6) (w 0x862d8802098c3 0x1ce2080c0090201 0x129c3b647398cfe 0x19e03384be8edb)) (q (w 0x424e005800d0519 0x43de382861321ed 0x371a888ca331175 0x1bfc3784dc78c2e) (w 0x1a845d4869aa227 0x21447a387489753 0x2b288ac6d121c2 0x6cc16c82d3050e))) (q (q (w 0x1b2c37680370a36 0x445e30b8dc705fa 0x319286ac6fb21a9 0x4466299898b0db6) (w 0x82264cc2711931 0x341064209886a 0x48c73282090872 0x302c17685650676)) (q (w 0xc407b853b089a 0x30f41348c528413 0x446e6958953119e 0x1b2a533ca671599) (w 0xa62308c51b0c22 0x48402a47798ef2 0x2fee1458bfb1612 0x10cc61589b5001d))))) (q (q (q (q (w 0xd6451186dea23b 0x447e382854b0a9a 0x18d2890c2ed0ce1 0xbb433891238662) (w 0x167c6bb84330a76 0x449e21a8638a24b 0x41d610390750bc2 0x439a894c43507b1)) (q (w 0x44ae28d90e78c2e 0xc42d091292151 0x3562896c0f72052 0x356683a828b01f2) (w 0x2be283ac3832259 0x55c2da512d8506 0x347e68f803682af 0xe0c379512f9356))) (q (q (w 0x63c0e851318b42 0x563998737002a 0xce20c7cb090419 0x8ac6f241d18a6e) (w 0x2982899ce13033e 0x9cc6a64a61894a 0x1f643a484bd04ea 0x303e6078e129a9b)) (q (w 0x1b521dcc3b91571 0x7447ef476b8ed6 0x44d651a82d683a3 0xf3a3e7c7cf1919) (w 0x8bc33843cf88b2 0x44e61178366a26f 0x140c89dc6170d89 0x437686e88b0a27b)))) (q (q (q (w 0xcea881d10311e5 0x262c29a86dd03f2 0xa0c1bd8e34a27f 0x10641d28cd29c6b) (w 0x11f42a584a299a7 0x392e725853a8947 0x45064e48a35141d 0x24e448080e7126d)) (q (w 0x45164ef8c42a287 0x23428a3c61721d1 0x452e45d91498f92 0x12828a6c3052201) (w 0x114620d841908a2 0x5a28a7c7051b91 0x9740f441698512 0x3c0558bd8a2a3))) (q (q (w 0x454e04e84ee97b3 0x226c48486a909ad 0x246443f9005116a 0x228c134885aa00b) (w 0x22ec473886d1112 0x10d46af8f9090b7 0x420419d4d5f8bc2 0x310c5ff885ca103)) (q (w 0x455630990e897ff 0x7a28abcfe310b9 0x333a0d9c25d0366 0x44d605182ff226a) (w 0x31f28accc4311f1 0xb84590515b8a06 0x457601982089643 0x457e01880332251))))))) (q (q (q (q (q (q (w 0x3dc11e9029001d 0x9a470e5161a2be 0x41ee83d88c09c3b 0x1a828b1c7070f9d) (w 0x171c3515165848e 0x1a841148f248d47 0x23443651678d32 0x45ae11681a2a2d3)) (q (w 0x45b635085c10d89 0x22d444d90ef10fd 0x226e49389191212 0x1b12732ce65001d) (w 0x2f6c37445c78b8e 0x384c8094bdb867e 0x286419a80f101f2 0xa2c52650ef84fa))) (q (q (w 0x23ac82688ba949b 0x42028b7c7e5209b 0x88c6f24e759cea 0x45968b28390a2e3) (w 0x26f28b9c2fd1c69 0x11dc2fd49bd860a 0x45de1fb8902a2eb 0x365625283bd1b29)) (q (w 0x440e47885d32205 0x36cc1ec517991d2 0xe9c2fd517b8c1a 0xa2c007917b22fb) (w 0x45ee30686af0512 0x176c1fa854b1691 0x30328bdd17b22ff 0x102c0f4518185fa)))) (q (q (q (w 0x8040e851838d96 0xd644c5854d12e6 0x5ec81b41d18a96 0x23c20ddc5fd0376) (w 0x222445188f31ebe 0xfda7afc8e911d6 0x1efe48183bd0f7e 0x19cc81bc5d31725)) (q (w 0x64c6ca47bf8f7e 0x248c44b8941120a 0x24fa3dfcd3b0f7e 0x19cc4894d319a62) (w 0x1efc48a891b1b2b 0xd648778f5e8f7f 0x1abc8bd82670a96 0x26b47b74f5f83a2))) (q (q (w 0x26b64c583ad0a6e 0xfd2877c3df1845 0x45fc7af517b9692 0x17ec1ef8fd89ebf) (w 0x40868b09020a30b 0x3cc48358e6311d1 0x1b4442589df20a2 0x40847a98f672006)) (q (w 0x4612835cf5f2242 0x8f41fa906b0c16 0x135c4404f5f9ebe 0x246c48588b7113a) (w 0x461613488baa0d7 0x128a8c3cd151205 0x1abc6e283e9081e 0xeb2251c0350066))))) (q (q (q (q (w 0xcc7ec840f1c6e 0x40c28c4c4a3006a 0x128c11e918907d2 0x18f447950319ebe) (w 0x182c544518991e2 0x3d7c01a80332062 0x8f4584898a9ebf 0x17742ef800f01f2)) (q (w 0x3e5a7afcf5f0d5a 0x1abc5bb82891dea 0xeec4d685fa9f2f 0xa246e28f971dea) (w 0x7445bb86af1692 0x45ea1ddc98b0a96 0xeee2a583bb0bb6 0x140c5b083f50945))) (q (q (w 0xeec1f684eb09e6 0xeee7af854b06b2 0x11342b2905b1b49 0xbb40078ef5075a) (w 0x448481084a39e5e 0xeec11e83f51c6e 0x300425149ad9ebe 0x448471b83f5135a)) (q (w 0xeee7af83bb047a 0x24044828ae31205 0x2cec4a244a391fa 0x25aa480c9371242) (w 0xf8c746496b87d2 0x24dc8bb8940935b 0x2d8660583389677 0x1a727afc6050bf5)))) (q (q (q (w 0x1594122845b08a6 0xf6429d80f10bfa 0x18140078f5f074e 0x2eaa7cbd11f047a) (w 0x59c0a850218c22 0x40841829031815e 0xfbc09283670eca 0xcf40ba817b0bfe)) (q (w 0xdc07b8b09066e 0x3e5c0068289152a 0x408688f823d0c0a 0x40842fd83e92059) (w 0x447c11e860507ea 0x3d6c7cb50218776 0x8f481083f51522 0xeee1dd8605223e))) (q (q (w 0x1abc197917d0a75 0x3eb47b74f97801e 0x14ec0078fad874e 0x3e5c3578b77065e) (w 0x3e5e1dd8f5b2066 0x28d42fe5021a2fe 0x14ec1d38dc4a05b 0x17ec07b8dcf22ba)) (q (w 0x416e81083bb205a 0x15947a581231cc9 0x14ec22684352242 0x2602732d0210776) (w 0x3e4198800f2242 0x399681083bb1cca 0x302c21c8d571f59 0x408429d844d05da)))))) (q (q (q (q (q (w 0x373c1dd905b1cca 0x23bc3df91789f5b 0x28d430183d11dea 0x373c7d680f701f2) (w 0x39947a983bb0c1a 0x1efe810905b0c16 0x23e2104cdcf0411 0x8248164e6582b6)) (q (w 0xeec3df82892042 0x80c17681a49f5b 0x1efc1448dcf0412 0x6968108fad0c1a) (w 0x82607c90a71691 0x6960d285db07ea 0x40cc3578f5d001d 0xcea3dfc3bb034a))) (q (q (w 0x11dc57841fd83fa 0x1efe79787be9693 0x1ba41de8dc31a61 0x419c4ef84a30dce) (w 0x3d9c80186d11096 0x27ec3ea4dc39ea6 0x203431e889693f7 0x26fc1de819319e6)) (q (w 0x266425189fb1a76 0x12fc3ea87db13be 0x128e47490e111d2 0x3a3447480571726) (w 0xb1c0db80550552 0x20361b4860105a2 0x23a488190db1a75 0xb5c04d88f90946)))) (q (q (q (w 0x17d435f8e810947 0x3b94406860d0c16 0x2fdc10f8c8d0722 0xda44c583591bca) (w 0x174401a80330776 0x2a2c22685db0d5a 0x3e429d84770892 0x1efc2ef85dd001e)) (q (w 0x4946f243bb834a 0xbb44dfc565041a 0x14ec22683bb13f7 0x177c2ed800f01f2) (w 0x69401a87bf0bba 0x251c2e9911a834b 0xfa47b643bb916e 0x1efe8ba85fb0a76))) (q (q (w 0x26fa5c9c0291811 0x14ec17680350852 0x176c1fa80f90412 0x69488f8f970bbe) (w 0x3c21a8832834b 0x30268af9034937f 0x422c01b8dbd19b1 0x14fc7928c09137e)) (q (w 0x26fe7ad81a50a82 0x240a604c3431115 0x242c4828f2f8ce6 0x3d7667988e9077a) (w 0x68411881170d5d 0x373c12281b50cd2 0x14ec2fe81f90062 0x3c1d38f2507b2))))) (q (q (q (q (w 0x6942a085fb0412 0x3d744d84117937e 0x2144429880b1032 0x14ec20f88f70daa) (w 0x183419f86af0656 0x373c4df8f530c16 0xce2195c1a50a82 0x3c947b781f91b4e)) (q (w 0x1504334853b074e 0x3c3068dcf0342 0x3cbc48548198412 0x1a3467988e9077a) (w 0x214c53988511016 0x8c412888f30da2 0x23dc40c83331e4a 0x182c19586af0506))) (q (q (w 0x373c0d086691ea6 0x15044df81170c1a 0x378c8c34117834a 0x45e7ad811684a3) (w 0x17f2195cce711f1 0x197c319481982e6 0x26fe79289b18402 0x1a82679cf5f022d)) (q (w 0x1c2c302825b0b8e 0xf641d38cf28b8f 0x8240078f250b8e 0x171e0d28117137e) (w 0xdc679c0f71c95 0x26fc2e3800d152a 0x45e0d281170c0a 0x17ea2e3d0b51e49)))) (q (q (q (w 0x1efc08b49bf87d2 0xb144b58fd88f7f 0x171c2a087bf0cd2 0x171e7ad8117034a) (w 0x24123dfcd951229 0x3cec43d889709ae 0x40dc4a3487b922a 0x38544734d959236)) (q (w 0x3cbe5cf90689b4f 0x23a467388f90dce 0x21ec4584f5d91f2 0x233c414888090f7) (w 0x459a7cbc929116e 0x171c302870b092a 0x1b2a08bc1a5022e 0x180416386c70b92))) (q (q (w 0x17d47408f5c8b8f 0x11dc2e3860d0c16 0x8f429d83690722 0xcc01a800f01f2) (w 0x45c2ed85df0bba 0x3a2e3c1a50a82 0x17742e38f5d8412 0x171e08b85db0bbe)) (q (w 0xe4416382c92259 0x3c24a823d1dc2 0x18142a08033006a 0x177c2ee8f5d0e16) (w 0x1c2c30286c70bb6 0x45e0d281170b8e 0x18343578b771c2d 0xd4817847b0bf6))))))))) (q (q (q (q (q (q (q (q (w 0x16fc36241a5822e 0x17f224ac1170b76 0x39c48545c78492 0x414448d894d128e) (w 0x2144425880b13be 0x17042e186c49f5b 0x408612285fc8b83 0x45c2b38fad2105)) (q (w 0x293400783df1ea6 0x40b42fd80370b8e 0x40be0d281170b1a 0x81c31c8a4d1acd) (w 0x40b4837902f1acf 0x40be0d281170b1a 0x3d4c1ef86d12005 0x63e0c7833ca06b))) (q (q (w 0x281c81a90379b8a 0x53c1dd905110ba 0xdc2ce80f718c2 0x373c0d281170ace) (w 0x40b45268ef4a06b 0x40d40188c2f0b8e 0x40bc0d281170bf6 0x5340a78bfaa06b)) (q (w 0x10d4890863097f7 0x416e07b8bfb001e 0x40d48178dcf022e 0x40b47eb8ef4a0d3) (w 0x40d483485af0bf6 0x40be81781a5022e 0x16bc81acef50bf5 0x23dc7d686d2a0d3)))) (q (q (q (w 0x23e479790508da7 0x373c2b38f2f91d2 0x45c817860b0c1a 0x10d489b8e749f5b) (w 0x336410386390a72 0x45c7d6906f1ceb 0x416c01b502f834a 0x45c8178fad1cea)) (q (w 0x80a7d6cdcf034a 0x53c0dd42039032 0x3cba101c2890406 0x18342b380371cea) (w 0x373c7d682030c16 0x3cba40cc117034a 0x206407b814f2052 0x3eb4101860d0c16))) (q (q (w 0x69408b85671b9e 0x39d622c8f629033 0x3e842f8c5350be1 0x3c01b85410b5e) (w 0x1362797c1172066 0x244a7b1c9231e76 0x3d8c6a08b3b9676 0x21745b787e50e86)) (q (w 0x242a6a0d05110be 0x34ac49f894d1682 0x33340f68d411252 0xf441ef854b06b2) (w 0x40cc00785670bf6 0x694797859d0b1a 0x36525a0c819022e 0xd6466681ed1a82))))) (q (q (q (q (w 0x183430583d10a96 0x53c0e88b411ede 0x3cbc018858d0b3a 0x45c2b38dcf16ee) (w 0x6967ad8819034a 0x45b240cc47b0bf5 0xdc83490210e16 0x2d0630288190016)) (q (w 0x3c01b85c71499 0x181440c902d1682 0x302c1068ccc9683 0x2d04018858d05da) (w 0x6946e7911f022e 0x40b46b380369683 0x23bc6fe88ea9a83 0x18ec47c88e911ee))) (q (q (w 0x2fec00784350c62 0x3c46a0858d0b3a 0x29a44d883d11e36 0x206488f8dcf1682) (w 0x80c08b81a50c0a 0x45c0d286051032 0x80e2458b78834b 0xda2c6ce130675)) (q (w 0xc481b4b41952a 0x2fee1248a4c96f3 0x2e9401b8601001e 0x1c4436e880c9a83) (w 0x6dc16391330d8e 0x3e40c78a8b0722 0x166423a800f0c02 0x174408b8d41006a)))) (q (q (q (w 0x176c2ef85dd0d5a 0x1c42406c495034a 0x16bc27286c5227e 0x1254406847b006e) (w 0x20360d286ad022e 0x1504369cf530da5 0x6942ed8567067e 0x3e401b9081022e)) (q (w 0x182c0d286ad07ea 0x350608b8589101a 0x302a6b3c391031d 0x1b4c1aa83571316) (w 0x6942ed81170ace 0x359c840833f0c16 0x3e42ed85df0d5a 0x20340d28d4107ea))) (q (q (w 0x323435f84a28da7 0x262c1ab8de517ee 0x17d474085d11b86 0x30bc0c783690c1a) (w 0xfd407c85df022e 0x69435685db0c16 0x128e4068d410da6 0x128c2cc8f271ced)) (q (w 0x20342fa83f50da6 0x692251c1a5022e 0x90c35046d387ea 0x45943698037149a) (w 0x18142e0870b0b12 0x6a369c1170946 0x334c27786cb0192 0x1b2a064c3e50a06)))))) (q (q (q (q (q (w 0x13a42728055054a 0x180451a8bfa854b 0x30bc8408c0b054a 0xfd407c8d67006a) (w 0x176c2ef86ad022e 0x128c88f8605034a 0x181424a42a58da6 0x36f434e44958946)) (q (w 0x6dc1308d5709cb 0x3e4300818f05da 0x30bc007847b08ea 0xdec78346d38b5e) (w 0x1b4c2cc83f5006e 0x177c2ee86ad022e 0x447c30281a50bb6 0xa9624a82a50946))) (q (q (w 0xa9407b814f16f1 0x6942ee85df0bb6 0x162c3774117822e 0x45c152c701034b) (w 0x26fc81686f6892b 0x45c1fa84a3801e 0x203628f8b728da7 0x3c45f0816501a5)) (q (w 0x2fee36080d096e7 0x1bda646cb7b11cd 0x2df44fd4cd38702 0xdc29d84330852) (w 0x45c669800901f2 0x25ac5be8e3693f7 0x25ba6a0c117001e 0x350401b496f8ba6)))) (q (q (q (w 0x12544fd811719a6 0x350624a89fb07ea 0x35026cad08502c9 0x43bc0074dc39eb6) (w 0x2dcc0a18bfa9e37 0x2d8440680f117c2 0x171c6e781b5003e 0x3c37885dd0bfa)) (q (w 0x2cc2cf80370702 0x45c6e1859b1e36 0x2e8c01b4143892a 0x167c0a186f9101b) (w 0x6ea0a1c1171b86 0x6ee2ef82891356 0x21425b0c3032305 0x24825b9cacd22de))) (q (q (w 0x2dcc47b4a6194c2 0x2c402a805714c2 0x1d6a530c0f90516 0x29844744be1860a) (w 0x18041e883ef17c2 0x293437c82491816 0xe046ac86f1067e 0xa2c07c80372102)) (q (w 0x12540dd81430016 0x370c2cf859b0ace 0x64c4524143822e 0x3fb407382511116) (w 0x23c447481bb9ea6 0x373c041903f1136 0x177437c86bd0d7e 0xe046ac800f0de2))))) (q (q (q (q (w 0x7c2cf8567006e 0x2cc0a1860b0c1a 0x298608b8dc30b36 0x3401b83ef18a9) (w 0x23dc5b988f097f7 0x302c156806d11d2 0x1bc419f86f90d7e 0x44cc84083811ab2)) (q (w 0x298414580f9006e 0x50c306860b17f6 0x370c2b3859b0b3e 0x17f20a1c117092a) (w 0xdc00781bf0bba 0x50c08b86d30b3e 0x298635f86f08da7 0x35042cf80371d92))) (q (q (w 0x50c1bf82830da6 0x29842fe46d3822e 0xdfc2ef81bd1c4e 0x3b2417c8c0a94c3) (w 0x167c37880370df2 0x1b4c07c89fb066e 0x50c141837f14c2 0x42420a1c117092a)) (q (w 0x45c0a186ff207a 0x12561c186f68287 0x50e08b81430b42 0x3ee29d811901f5) (w 0x2072369d04d11d1 0x39d416249fb9d9e 0x2dce0db8e7894c3 0x19cc4908e151205)))) (q (q (q (w 0x350638386c498ab 0x44ea6e1c6690589 0x37641624e758a1e 0x3c9e4288fba9d9f) (w 0x18e268fcf011a3d 0x42da6ecc44b1bb2 0x35dc01b4f2f845a 0x234470f88a29f43)) (q (w 0x28727f6c8f71f5b 0x20d462d502f8a1e 0x20d64288a070fca 0xc144ab82c50d95) (w 0x1ec18290870a26 0x239c245878492af 0x28d465c503391a2 0x30aa65cc42f0712))) (q (q (w 0x40de005800d051a 0x3db281fc11f02c9 0x10cc852853b0bc2 0xe847f3504d8b3e) (w 0x41a637c88f6a0b7 0x2222837c2832141 0x428437b5085907e 0x3a843c37f0506)) (q (w 0xdc207c40f1692 0x195437b83871c86 0x422e58f88a49693 0x23cc47790331145) (w 0x421c5a4856711ee 0x19a416284cd00de 0x255c58886cb0df2 0x2d266bf8513195a))))))) (q (q (q (q (q (q (w 0xb547648d85031d 0xdfc5bb82830bbe 0x1242fa82d6a067 0x409a843c28712ee) (w 0x421c77f827b2196 0x42463658c15099a 0x429e35e8f612175 0x390a85ac1b704c5)) (q (w 0x8447b8440f881e 0x42de1428f1e9ee3 0x168461491411dfd 0x133484890870b3e) (w 0x3dc474e50878d96 0x432c0074f7186c2 0x9947b89095105a 0x1be437f8669216a))) (q (q (w 0x42dc32a90a70d8e 0x167c35e8b909ee3 0x188480e50918b42 0x1b1c3768037037e) (w 0x3dc42cf85a12122 0x2d24819801d210e 0x2d262a38dc28c43 0x18842638b110d96)) (q (w 0x3bfc850823c8c43 0x44c45c84f718a8e 0xa0c7b886c11ec2 0x3dc617c82ff06fe) (w 0x84413286691f25 0x2c7258035135e 0x3e4e1c28fee8423 0x8442cf85a1006e)))) (q (q (q (w 0x151469482870092 0x6842a384cd1dfe 0x38cc68f4211a16e 0x3dc410886c11ec2) (w 0x84617c82fd05fe 0x347e5bb85451bb5 0x1bcc16186bf0bfd 0x177407d8c4b0d5e)) (q (w 0x3ee225905b1fce 0x15146ed8d3f1329 0x347c07d859f1ef2 0x422207dc6210422) (w 0x176c4bb800f086a 0x1ca207dd0b701f6 0x228c44482118ba6 0x188647b88f311e2))) (q (q (w 0x255c5888d510a8e 0x1ca44444d1f8a26 0x23cc47b85d11146 0x151c77f828b0d5e) (w 0x3dc641683f48e53 0x2c446a887291b9e 0x3dc81847299a3e 0x3c2ee84a30706)) (q (w 0x2c426480548947 0x2c14580f92152 0x3fbc2a484a29fdf 0x1be437f82630362) (w 0x334c6bf860d0d8e 0x40c67b0912e8947 0x3a64192503399a6 0x1be433481a10dee))))) (q (q (q (q (w 0x3a7481986f91fde 0x3a62192cf5b01f6 0xc947f7cdcf105a 0x7439484a31eb6) (w 0xc964d780fb1a3e 0x128e30085dd1eb1 0x354401b81b51cf2 0x9f477f47298c1a)) (q (w 0x1b2437690a10516 0x23cc18a88eea067 0x1b6442a90879006 0x3a74118833f11ee) (w 0x171c81086691ea6 0x3c37c86bd0bba 0x159c4ca83810de2 0x3582844cf5b0342))) (q (q (w 0xe0403986f11612 0x3e401b80552102 0x16842cf90890516 0x35fc7f780fb188e) (w 0x167c2d087291eb6 0x419468f83252066 0x1ce192859f0b42 0x3c192c5dd0d5d)) (q (w 0x239a146c28d0e53 0x23cc47788f7155e 0x35fc2a38d619ea6 0x1fd44734fef8ace) (w 0x23dc791885511de 0x40ce37f8cb28feb 0x40b4832c5dd07dd 0x1bbc12686bd0c02)))) (q (q (q (w 0x3ec87a80370dee 0x42461f785faa113 0x314c42884d10f81 0x9c42e9848b0022) (w 0x23c443688891e46 0x23ac47b88bb11ce 0x23cc3fa88d111de 0x347c6bf85471ea6)) (q (w 0x1346039903301f6 0x342ee83a71edd 0x1bdc0a38e4b0a76 0xe9c61147c18062) (w 0x51c725853b0feb 0x2b6c4734d1f8dee 0x4222853c8ef1aff 0x13443068d511a3e))) (q (q (w 0x40cc07d8fef21ea 0x1be46e1407380e6 0x40cc26386c90d96 0x87c19d407380e6) (w 0x134613e8f9d06a2 0x16842cf86c11019 0xd4484089949b87 0x3d927f7c3090546)) (q (w 0xc0c3628eff0dda 0x3a742668fef0c1a 0x422c4584fef8a6a 0x1e44401829b115a) (w 0x1ff2844c85110aa 0x3f4c58f85d31656 0x252c4848945116a 0xcfc84488ef0db2)))))) (q (q (q (q (q (w 0x1ab413385c70672 0x1afc37690a1006e 0x167c2b3807305ba 0x1b6629a8f530b42) (w 0xc1c36c89930de1 0x133402b8fef12ae 0x1cc07d8dc30a8e 0x1b0481846d98a7a)) (q (w 0x3a624a5ccd300e6 0xc246e78b2b80ea 0x2ad487e4dc39eb6 0x22ec478886d1146) (w 0x8f41b488f711d6 0x3ec6e183031dfe 0x252c266854700e6 0xc1c31046d98db2))) (q (q (w 0x1cc2a386d912ae 0x3d84898880c8db3 0x1b6636c86ff1297 0xe2412684a32059) (w 0x3d8437786f10b42 0x3ec36086c30947 0x35826e1c6d900e6 0x35862a3853d0ace)) (q (w 0x3f4e3578f1f1d31 0xa8e1518fef80ea 0x3bfc694800b1c95 0x3ec6b090f50546) (w 0x370c26686d900e6 0xd40188bfa9ac3 0x6040bb823104ca 0x1bc1b0828d1e3e)))) (q (q (q (w 0x3a746b08957060e 0x370c2a384cd0cd2 0x5de36c807301f6 0x1bfc30284a31759) (w 0x3ec36c817704cb 0x1cc360894a82ef 0x19a416285fa80e7 0x3de42a285471bb6)) (q (w 0xf62146c1770b3e 0x334c7f385dd137e 0x5dc2258b49051a 0x3f9a039c0731ade) (w 0x5dc5a4905b1846 0x1ce07d807304ca 0x413400789952251 0x26440b48d590516))) (q (q (w 0x9962ed882e82ef 0x9347b7428d80e6 0xfbc5f485fb1e7a 0x176c37b90f51f4e) (w 0x3ec0398177051a 0x3d6c0bb8f5c80e7 0x166c75c83eb07da 0x392c0148e3c81f7)) (q (w 0x228a146ce870872 0x234445d8889219a 0x28d473c88f711e6 0x1bdc7e2838d059a) (w 0x3ec14685db1322 0xfac37786f90dfe 0x166c4db8eb907da 0x3d9478d407380e6))))) (q (q (q (q (w 0x143c30586c50dda 0x104a07dcf5b00e6 0x151400784a107be 0xf6610482cd9f36) (w 0x2c420c84cb00a9 0x3c87381d901f2 0x35cc61181c10d5a 0xcc1f18ea31512)) (q (w 0x5dc07d8cd307b2 0x1c0475988051eb6 0x1cc287860b0d8a 0x10746df8fec81f7) (w 0x13342a280570942 0xc221ecc2dd0a1e 0x14420181b51b36 0x1abc2fd85fd1826))) (q (q (w 0x419c7c64419806e 0x311c5f090e711ee 0x201420c86ad00aa 0x143c1d78f530c16) (w 0x128e6ef88f68833 0x293c17f85d1134e 0x40fc20c89771d6e 0xf642658535075e)) (q (w 0x143c30588051ea6 0x3c7c0be85fc8833 0xf0c20c800f0bbe 0x20142cf85a107b2) (w 0x3acc7a980fb0e02 0x143c30586c50df2 0x2d14190441980e6 0x212c62987e50f4a)))) (q (q (q (w 0x3eb479385d300b2 0x21b44518fbb1f0e 0x23ac47b88bb11e2 0x100c06988d111de) (w 0x99c13f85ff07a2 0x3c7c85b817d027a 0xb741668e430bbe 0x392c06e828d1716)) (q (w 0x3d4c1ec84cb0786 0x166287860b100a 0x1abc2e884a311e5 0xf0c725805900a6) (w 0x1c0440283d9075e 0x1be47598f5301f6 0x1cc287860b0d8a 0xb1c37b40598832))) (q (q (w 0x106402c90f51d46 0x3ec03988050c16 0x234563885080b3 0x23ac45d886d2136) (w 0x23cc47b864d11a2 0xda451a814101a6 0x1334201882f0dee 0x3c0268c1300a2)) (q (w 0xf7c1f182c302fa 0x176c4c885fb0bfa 0xb7475980fb00b2 0x182c36286f9100a) (w 0x2db202cc0730a1e 0x16603980590b36 0x16842c587151019 0x64c45940738b3e)))))))) (q (q (q (q (q (q (q (w 0x202c50f85ed18da 0x1642a3807281f7 0x1274272833880e7 0x151429a81f904b6) (w 0x190c4a7417d9d3a 0x1bb40be42c39286 0x162c039880d006e 0x2e1a0bec59f0b42)) (q (w 0x14f42a3817d00b2 0xc862ee89be859b 0x97c34e822f22e1 0x11c423b86010382) (w 0xf6600780f90a76 0x174c55980fb10a1 0x250c4a788990586 0x3a747ad83d881f7))) (q (q (w 0xe0c01b8321006e 0x334c6b982cd0dee 0x151c38a417d82fa 0x1cc2a38b86859b) (w 0xeb2039c53d00b2 0x1a4c12782c50bee 0x265437881f904b6 0x3a20cc5dd1326)) (q (w 0x10644ca83811eca 0x16845fd8e9d0a66 0x10660be80730b3e 0x11c62ee896b006d) (w 0x128e20c8f6b0ded 0xcec07d833f1f6d 0x70470b817b1d7a 0x128c29b84770c06)))) (q (q (q (w 0x3a746b98609006e 0xe0c02c8cd31352 0x1064377817d0dee 0x1a547e844a380e6) (w 0x1d426845358be6 0x19a67f280fa8b17 0x14d429b800f0b16 0x151423884a30bbe)) (q (w 0xe0c34982c51d3a 0x35cc37b89a90dde 0x1cc304841919a6 0x1ce0bb805902fa) (w 0x5f631e8da10d65 0x180220cd00111b5 0x6d42fe84a3a0ca 0x151c02c8fe88a6b))) (q (q (w 0x1a5656688dc8b17 0x342ee83a71a6d 0x51c1c38e4b0a76 0xcc68f46d98066) (w 0x9341f78600901b 0x20be37b838921ea 0x23d47f18c6f13f1 0x20bc2ee902c9297)) (q (w 0x1bc2417c6f721ea 0x176c31c8c2d0496 0x1bc4349863292d7 0xfbc5f48a350492) (w 0x25ae2ed896b086a 0xb32132c2650b15 0x702166c6ef00b2 0xe1c3198e9d03fe))))) (q (q (q (q (w 0x28d412686090d26 0x35e41f78be90bf6 0x1bdc3778fa7059a 0x162c2ed807304ca) (w 0x166c5c340738a7a 0x151c02c853d00e6 0x269e07a8e4a9327 0xf6426886090cd1)) (q (w 0x2ac74e80090a8a 0x13ec5b2846b1d0a 0xdc1f684f309d6 0x166c6698d73133e) (w 0x264c03980590a8e 0x392c5b386ae87b3 0x15242cd860307d6 0x3a22334cbd3146a))) (q (q (w 0x19a42ee85f30872 0x3b9420744398a8a 0x166c01a83ed21ea 0x2cbc7e7894a881f) (w 0x12c116822f1d36 0x17741fa869d1c96 0x19a421c8385048e 0x103c01b8a35093a)) (q (w 0x3a742a3853d00b2 0x264c5e98aad0a8a 0xf66039859b07b2 0xc440686090db1) (w 0x166c4c98bd307b2 0x267c01b43d980e6 0x176c2cd8cd3214a 0x19a684c86b28873)))) (q (q (q (w 0x22644708d471165 0x18245af8669129e 0x874007869d1826 0x197424e86331a0e) (w 0x1642a48e9d0a8a 0x26a437b84391f4e 0x176c6bc87030b36 0x1cc1ec8ea71326)) (q (w 0x7ac116869c80e7 0x11fc34e43d984be 0x97c0ce81ea8873 0x18d410e869c83d7) (w 0x197c12f869c8cd3 0x38629d8e9d01c2 0xeb20f1c60f03c5 0x342470346d987be))) (q (q (w 0x1b4466b480d855e 0x31ac35b883b140e 0x26fe7d586ae9327 0x392a4fcc38120f9) (w 0x26fa544c477074e 0x378447b49bf87ea 0x26ec4aa88a311a2 0x387c4684aad8f1e)) (q (w 0xcc2198e42958f 0xb3613282cc968b 0x23da340c681001d 0x27fc3014b498c9a) (w 0xb325b3ca35205a 0x97482542cd8a7a 0x366c00c830a9717 0x20ec7a84bad81aa)))))) (q (q (q (q (q (w 0x640f24c2d9fc6 0x2a2429d4c47836a 0x3a8a635c1471513 0x19741b64c6d836e) (w 0x1bdc2ed902c86db 0x2ab266bc031006a 0x3d3c02a883b00ae 0x22e2556c8f50162)) (q (w 0xaec466889f1686 0x20ec41c8a070f32 0x215c4a74d479376 0x351c35a88b311c2) (w 0x38bc40a808505ba 0x2056556851100de 0x13ac27683ff1e7d 0x20540d0485789ee))) (q (q (w 0x6861b08231030e 0x17bc0c38b13165d 0x1ad441d8a25140e 0xebc47b82dd11ea) (w 0x1540588f7d1d2a 0xda442b81a100ea 0x14dc34e800f0dee 0x96c10285d10d5a)) (q (w 0xdb480f907903f6 0x152474e865d02ca 0x151c0188d590caa 0xb34303858b0a8a) (w 0x686132805900e6 0xdc24984330cd1 0x68474e85490cba 0x162c03982cd0c0e)))) (q (q (q (w 0x14440378bac840b 0x23dc6a28f4e80df 0x5041c38e4500de 0x81400788f50dee) (w 0x164039854702ee 0x341c80f81a104ca 0xb342c585490cba 0x52c37b40599d3a)) (q (w 0x3ac140807500aa 0x151402c8205001e 0x1974683901f04ca 0x3a74166858b0a92) (w 0x450c48840598a7a 0x1ce07388fc80df 0x1c52075c3a50795 0x83a0bbc6f10be2))) (q (q (w 0x3cdc07341a18446 0x24ec48b8205963e 0x83e48389431292 0x23f212dcc3b1229) (w 0x279c41e8a8318f2 0x2412132c6b31076 0x99445242cd956e 0x20ec51282cd107a)) (q (w 0x27a47b142658d66 0x174c13242cd920a 0x332412d82cd0c7a 0x1eb4401806f0b66) (w 0x20ec41c8843144a 0x159c10786b31fba 0x224a107c0590b36 0x99649b88ad0b0a))))) (q (q (q (q (w 0x35920bbc38102ed 0x40c83f42cd8c1e 0x174c6f685851c8e 0x40e41d8a251072) (w 0xf441b0c68f11d5 0x183c0da860106db 0x1acc41c87ad0206 0x3e4c4dd410391e2)) (q (w 0x34143f4808504ce 0x22bc4548e5d0ba6 0x1eb441d88e90206 0x40e2b386b31072) (w 0x237c1d2c5d320fd 0x40c79d89411162 0x1642cd86b31072 0xb32081c177041e))) (q (q (w 0xd0c5c4889907a2 0x9ac49284a50ba6 0x252445988e1122e 0x159c0bb81031286) (w 0x40e10780590b36 0x1c5450980f91fa5 0x5de1c0827d0de2 0x23a2107c0511849)) (q (w 0x9ec7c943cb80b2 0x22ec65b88d08b17 0x129468280850b16 0x1acc41c87ad1076) (w 0x40c0bb83cb0ace 0x23d4478859b11d6 0x5de30685348207 0x17c617c827b1d91)))) (q (q (q (w 0x26ec252863d219d 0x26ec86f88a28cd3 0x19a62e98668902b 0x26ec3348c091149) (w 0x214c84e4669894a 0x3d4c46880e71332 0x19a4475483d91ce 0x5dc41e86f91c66)) (q (w 0x26ec76088ea8cd3 0x39e41e885d1222e 0x20f62b381b5059a 0x205647584a51029) (w 0x249a26dc4a509b5 0x215e454888f107e 0x289445185851111 0x21442b84db0fc6))) (q (q (w 0xf4476482db05ba 0x17f430086f90d5a 0x20540df83851c66 0x19a430588d1107a) (w 0xef47da44db8ace 0x23ac25288e71176 0x28ca334c5f111a2 0x22ec43688158ba6)) (q (w 0x281c851483d894a 0x234441e88ea9133 0x17c42b3866917c2 0x16840a183cb09b6) (w 0x40c02c859b0b3e 0x14d2081c8f311e2 0x83c19b44db8c12 0x44c08d811d1d8e))))))) (q (q (q (q (q (w 0x7c28e8dd102ca 0x190c4c980fa8227 0xc2c08988f11136 0x2ddc2ee831081f7) (w 0x361c07d8283037e 0x174c57940fb8702 0x44e4dd88f116be 0x47602c88e90b36)) (q (w 0x4741c28d871295 0x167c5fd84db01f6 0x1642cd81030b42 0x361c605908081f7) (w 0x1641c080f90516 0x8b4376869a823b 0x83e5ef81a3049e 0xe145c581a10d39))) (q (q (w 0x7940f1830d080e 0x6d4166820f188e 0x23a20d0ca9504ba 0xa1c18841138226) (w 0x68408981bf070a 0x2a5478d800b023a 0x166c02c80fb0c0e 0x9d402340fb8206)) (q (w 0x3742588d5b011e 0x213450c8b350322 0xcfc10c818b1b62 0x2a0c51287ad16d6) (w 0x20e44218a1f12ea 0x1adc2e986431076 0x223448c88bf208e 0x2444486891311f6)))) (q (q (q (w 0x14e419e4047922e 0x3c30183ad0492 0xef4768411387ea 0x286402b833f1502) (w 0xf4408980f900aa 0x1eb4682868f010a 0x1acc41d8839140e 0x44e252827d0ace)) (q (w 0xb0c1de8fb11869 0x1a4c1628113120e 0x11c5d185a117f6 0x40c26d83811b0e) (w 0x159c2cd80fb0b3e 0x3ac2fd411d80b2 0x39a4559418b9ef2 0x44c483894f077a))) (q (q (w 0x16845fd811d0316 0x136c1c08d87008e 0x166c07d859f0206 0x166c47580590ace) (w 0x240c1de8c38823b 0xe046c38047023a 0x3ec2cf810309b6 0x11e02c85670b36)) (q (w 0x245c4898d231231 0xef472d8942823b 0x62e483894f0586 0x44c41d88991241) (w 0x16845fd818b0d6e 0x39cc69f80eb0b3e 0x361450c833f023a 0xb7407d858b05ee))))) (q (q (q (q (w 0x361c02381bf1c4e 0x1642cd81030702 0x2142c5882a808f 0x23ac7918d0520c6) (w 0x20ec41c8a070f5a 0x11c474818b0d66 0x435402c859b0ace 0x1392023c10301f6)) (q (w 0x286412183530932 0x3ae1c080f9149a 0x23ac3478fe30fc5 0x254485986b28227) (w 0x44c1e88c490ba2 0x20e43d683608227 0xb741e886b7023b 0x44c0df8ec913aa))) (q (q (w 0xa0407588e911ea 0x11c3038a951e36 0x40c2b380fb21aa 0x228a023c0590b36) (w 0x2d42075c8d120fe 0x1a8207dc12b016e 0x18045d48113880a 0x181412682471462)) (q (w 0x40c02391130dfe 0x1bc488c80478b3e 0x9341b68be88207 0x11c2cd85670206) (w 0x1acc1e588390f5a 0x474474410391ea 0x9345f483d11e9a 0x159c08187150de2)))) (w 0x40e02380590b36 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,2878016373708952977426),(10,64473561576999749432685049346540142616),(16,756674562896650293),(17,76776087785508279439130748),(18,217708402933788),(23,222656339492894),(32,12654718649889257062408),(35,9408893443064945402031),(44,17114554581),(46,4464535452037144838166),(48,93091900048575593386844185),(51,1531270608053510173),(53,4685981949314378358857),(55,107603253436822849469349984),(57,107602294052947599299362901),(64,116558635663509),(65,534854176828936405283429826696),(75,1080956278068961333),(76,873787398823288983),(94,810733705035440277),(95,1153058408301404313),(96,231454378967090),(97,1873567271558668382),(100,75264192582696194499223720),(102,8006720191787879833747),(103,28412966809694825110355993),(111,27505866598602031528951835),(112,328071252490234552970710681511725127508122),(115,1603343596932210761),(117,1860088912765796434),(125,2877899259225370189845),(128,76472601789873624123146395),(129,77078171666480240663421103),(136,12765570287405265018909),(137,77380144830934219237154992),(139,1144051209248342203),(142,1697974713571778630),(144,1135011022027194517),(151,210015244001311),(152,4650170895791776491981330816805321861524324379),(154,1558297154224300058),(155,12617996332616565383199),(156,115463853326510728799469599),(159,616558824954601489610138919048),(161,136903896236219),(171,1585320401456832537),(173,1720444884228071486),(176,8301940156211544694937),(180,15772115107),(181,8670879544034813395106),(183,1531270608053706825),(184,1121496923871936648),(187,9187442432290734858409),(188,1121496924677275796),(190,544997684701651024),(199,70729171052474814881349786),(200,2804202359321729925138),(204,8560118012049813168264),(210,140754602959067),(217,72846340749794557503545480),(220,855785096552505507),(221,41875550224946117715494909850562682965),(228,1878217104151691282),(230,11437233557518980341782),(231,1720444884227678255),(232,9335110971468977520827),(241,7416419876731041923236),(245,72846340749793457857699976),(251,15680241429891399819337),(254,6936818042713255731354),(257,4612194985665668849737),(258,4169446099151110185033),(260,8634076146023695605907),(264,563012083009364009),(282,115463336817676664395079716),(283,959373384130699413),(285,10256777031044749778965),(286,9298158932676165722259),(296,107603031922717144818294820),(301,8855446078258770772049),(305,72544109294885952004866184),(306,107603032030833776471711840),(326,70730351788226114873671831),(330,36573142359167619555549221),(331,122060086517846),(335,28714976930695593230434332),(337,117110404980885),(338,140204444491995),(352,11437553315291882373142),(358,110514207580329),(372,100063678767129),(374,138553499222189),(377,1585320400987349023),(394,1585377027581288542),(399,11584834534455804092442),(400,15570952387),(402,1597618),(405,139654084771951),(417,4169446090902021226537),(420,208915598368797),(423,4021732515179359797276),(425,112162871140533),(428,139101912670395),(433,14228742341),(434,138552223965370),(437,5030532812734094794273749453684884),(440,28714792440736857998065692),(444,2877975834164675854366),(453,139650796044470),(454,1121514519010992287),(459,15235301522),(462,1468227909583437895),(463,445897599628140562),(466,1860045475479511093),(472,136904366022857),(474,119861129764959),(476,3615944689498932527129),(477,628949710917649014663536869502),(483,109964384469141),(485,17114554452),(486,14228717765),(487,130306356609221),(490,12618144951404268740681),(492,72846340857881498182033544),(493,68312389414486470093455506),(499,17114521783),(506,1859730),(507,12101573072443377524806),(508,3136315827836940525593),(510,812187196398708364145649328153),(512,846821716927538632809194864695),(519,9408825884121658507422),(520,1917027),(524,114856217842503288603115616),(530,7343049350197241128486661276581930),(535,113812272791734),(540,1085497268139065425),(546,7748821409414953153042148969898012),(548,131956429430987),(549,13624737989),(552,594281344819634416248291901576),(554,1153054011328929968),(562,210015244394575),(563,57496048243611211470866455578490322997),(565,100065961246871),(566,7748727318113949510539879071154242),(568,986396083621314718),(569,963885232645791938),(576,871539107576350050454855843870),(578,8228049585029373919379),(579,123710025162926),(583,33852911673072115048103966),(586,140202632241311),(591,633897843965326329546490314912),(593,8560311684978215288998),(597,1878054926387961875),(599,846777347407683748),(603,4685981960310501392457),(605,1540292101295194191),(616,7527113854721228750996),(618,14315105791298295660616),(619,3136315827835799674905),(623,544983389372465174),(627,824258248618221716),(656,614085967338297850455674658953),(686,138553499271380),(688,968378385838825619),(703,1715923141182242890),(706,1603343596931948585),(710,6936818042712920203418),(723,1144037465621479638),(725,1058463023441027221),(736,1121523865665396945),(739,127558516859051),(742,5172564150530458392501949572497544),(743,9445872475962764271764),(748,208915598319661),(754,1878069769795158066),(760,1148554806459539631),(776,1121528811856789657),(782,945890766783391141358333550674),(784,1135039063197647016),(785,1630365194897940554),(786,8376907545761727842981900785958971),(788,11437526295343385714710),(800,13577312605488443662409),(802,1153058409375523029),(803,195720250826797),(808,1747458785142210588),(809,114852565058357841791139870),(810,140202632208559),(814,132507057873052),(821,129205368479907),(822,131957302050973),(824,138554573168812),(832,129205636882578),(836,124824616492546812467724306),(839,1540282755446382662),(842,14020579440595034406970),(849,77380144848956865694605488),(853,237501088940082),(856,1860056470931521615),(873,12618536833298038194270),(876,1017924579950624963),(902,1153060608600187068),(907,213859441066002),(908,3984938119419493122068),(909,216058464321554),(910,140202162643134),(911,218257487577106),(912,117661368910023),(913,220457182003228),(914,224855362748446),(915,27985420396),(916,11946705042),(917,202866405654608),(918,25692699203085725853958164),(919,3547445),(920,25703719025),(922,112163609436357),(923,213310356422684),(924,114852638899395477320933406),(925,220457316237342),(926,206720266993785),(927,222656205258780),(928,213860246470686),(929,3416427),(930,217708537167902),(931,233103042428978),(932,231453774987314),(933,1148557009375371445),(934,235302065684530),(935,1030031402612367521627907743794),(936,767561210961707746907247755289),(937,208915598368813),(939,37222724812865061349509957178909851701),(940,76169189234391357053116441),(941,136902688047257),(943,3350807),(944,8597196167026361032852),(945,3514649),(946,1121500773102297254),(947,3186971),(948,119855291031639),(949,4611956265194912890900),(950,8458710629300250970653264991240213),(951,3514711),(952,136902688039065),(953,1765429197884588056),(955,229253677752355),(956,762596756419381989147266138133),(958,3449129),(959,3481897),(960,3219755),(962,4612122919273658540085),(965,1517740015546105896),(967,3416373),(968,3449141),(971,15975132598552018321428),(972,3383607),(974,3449143),(975,1540282755446251587),(976,3547447),(977,186922681409555),(978,3383611),(979,3416379),(980,9371954918371161071774),(981,12617996332616565317663),(982,3383639),(983,15571017923),(984,3383643),(986,231452701007907),(987,3252549),(989,3252551),(991,8855491114250145751124),(992,5172631013801497707597131838570655),(993,1914069978505052168),(994,3219787),(995,2892123),(996,11437553315291949621270),(999,1153060608600137915),(1000,3514715),(1001,3416411),(1003,66526158405705),(1004,3449173),(1006,26297272793357482698620953),(1008,38386752472045791952150553),(1010,3449175),(1012,229254751731762),(1014,129207784521901),(1015,1058466322244468931),(1017,13020618931),(1018,15570919619),(1019,486442641329258546),(1020,1148521271623344298),(1024,3023201),(1025,3514721),(1026,136903493492920),(1028,544994935116857380),(1029,3449189),(1030,6936791021113813442668),(1033,3383659),(1034,32342234054435439336939545),(1036,127558517252303),(1038,6789217068525479542932),(1043,38387564232380473804513353),(1044,11437373172956055117849),(1046,959367887847751827),(1047,631419545924399837701631033502),(1048,11363757331797856657449),(1049,9298240006267967471818),(1050,115153652698023243884576793),(1051,37782916629923850497703956),(1055,4612194957624632320041),(1058,15532644931812305838116),(1059,1724940786200199241),(1060,9298240006267094999235),(1062,1540282755446284355),(1063,1062978719843754157),(1067,623986463972765574611021029432),(1068,71032472540147332377280711),(1069,7379517383583324110933),(1085,594275904210652220758072426608),(1086,123709958054089),(1091,15772172469),(1096,1153060608599883932),(1121,99136086609449551277662233),(1125,209465488687166),(1132,140754200305865),(1152,623992510225384299524386553962),(1192,15704498297),(1194,100067638714425),(1195,1121516718034165913),(1196,8375718130255870181526),(1197,1044943977483493545),(1198,972895730301067417),(1199,129758144274627),(1200,544994384287301682),(1201,68726657818669),(1202,4612194984014857781316),(1203,215509513912350),(1204,2877989338365145890834),(1205,42374031008260919975140090554172694686),(1206,1008922878186094661),(1207,4169459615447751761993),(1208,1720444884026351671),(1209,139104127639708),(1211,15168102547),(1212,6161757490262521077810),(1213,71637488735172821102379162),(1214,2804202360970796040210),(1215,25692477869176789232009237),(1216,1062978719374139562),(1217,216059135492124),(1218,2878034374362090684444),(1219,3121521),(1220,1139541013624758459),(1221,16980336812),(1222,3468379745757912539161),(1223,195720653922372),(1224,1925298),(1226,140202699612334),(1227,93694961032856553415655449),(1228,3481957),(1229,3984978655114875707442),(1230,855786745484255386),(1231,140202162479263),(1232,186926976639058),(1233,8264952076524132671509),(1234,1531271707766464541),(1235,70730351788226114873450643),(1236,140204713058526),(1237,140201558532283),(1238,9187415411242793730216),(1239,140204444623070),(1240,1085496717980688557),(1241,1630365194897940522),(1242,129206173786275),(1243,1121518367436087446),(1244,26374594578),(1245,102266796671027),(1246,1148554809278111897),(1247,13020602514),(1248,8080633275471568978074),(1249,11363757331797856657444),(1250,136903627710614),(1251,136905372737752),(1252,1121496924677259414),(1253,9187446923243293974664),(1254,968391031363518614),(1255,179775386009630),(1256,3137879),(1257,118211795820694),(1258,132504641650854),(1259,27649843256),(1260,1148538315932745878),(1261,3088753),(1262,1711499812279844989),(1263,3383679),(1264,25703686200),(1265,37783101309035419548426281),(1266,1121523865061073065),(1267,3416405),(1268,12986944728737325310021),(1269,66526158405700),(1270,4464621033075992297528),(1271,25692699185069677875593241),(1272,2924885),(1273,14093884491596361850967),(1274,3514709),(1275,100617462030486),(1276,9408686257138100986029),(1277,524942193923226597285644402834),(1278,986406529182982294),(1279,128106796474565),(1280,1720444883154198590),(1281,1153058408234655928),(1282,1121523864994226360),(1283,3416445),(1284,3121529),(1285,122060220686486),(1286,1058466323385409690),(1287,1121500773102297238),(1288,1724940787072729136),(1289,1139515171880214682),(1290,1144037462735388731),(1291,3501636242490319922691048324254520553920438300),(1292,855787295844245658),(1293,210015244378174),(1294,1121515067961417897),(1295,3449209),(1296,1153058409979502793),(1297,139104396091548),(1298,3416421),(1299,13171335596735547645977),(1300,1013430327178879126),(1301,572023680512278584),(1302,15704399981),(1303,1153058408301519029),(1304,140754200436952),(1306,113262516822174),(1307,69827109437502),(1308,127558517186761),(1309,140754602877135),(1310,1720444883154165822),(1311,1148521271623344282),(1312,127558516924585),(1313,3121493),(1314,186923084324932),(1315,10921224623562902765576),(1316,1144036913717919911),(1317,1585399023652315230),(1319,1121523865061089461),(1320,25502392433),(1321,2892117),(1322,8191340768109130113186),(1323,8707921653169563066538),(1324,1558298803491758106),(1325,12987016787982039982112),(1326,11585118262331840045082),(1327,855786745685713044),(1328,1121524415018467525),(1329,1724930340168548422),(1330,28186746988),(1331,210564866203708),(1332,15772483782),(1333,1153058409375244441),(1334,1153058408301502617),(1335,15571107879),(1336,15570067495),(1337,3481969),(1338,14093884482798926389303),(1339,636369190498259519748537761928),(1340,93700089840237626924662839),(1341,3481929),(1342,69827109306430),(1343,8389599292),(1344,544982289659494420),(1346,968391031161823382),(1347,1603468390025469988),(1348,1053964373293850778),(1349,14228693186),(1350,127558517186755),(1351,130307833209004),(1352,127558517186767),(1353,119860593516738),(1355,8560118013149794607240),(1356,819753549076562071),(1357,139104396091605),(1358,1153060609002741948),(1359,6752323574330410852500),(1360,264946674236744959268122492955),(1361,136904097587401),(1362,4132570630348928827422),(1363,486442641933377609),(1364,27986313341),(1365,23958888556),(1367,4612194984565418999881),(1368,207263646760980),(1369,25502392427),(1370,27985420395),(1371,1603340847549161545),(1372,1531270608053510169),(1373,75264524651094624347521176),(1374,8389599345),(1375,1859690),(1376,124258304442537),(1377,11363460092572981239833),(1378,12617964804669589348377),(1379,6862751804750760943636),(1380,1153058409979224233),(1381,13624697010),(1382,208915598762044),(1383,828761849185206293),(1384,139104932995256),(1385,195720251088973),(1386,534984030597854537199767975508529161715771),(1387,1477228511432826888),(1388,1603340847549096009),(1389,13577312605488510935113),(1390,1121499673590669476),(1391,563009334230417468),(1392,1720444884026662999),(1393,14093884491596361900119),(1394,486442641329111076),(1395,1044926381538812015),(1396,3984938119419493163028),(1397,1148557009375559868),(1398,8634076146023695310995),(1399,195720318378020),(1400,13289054371),(1402,186922815889428),(1403,1153058409375244457),(1404,9187302805307043135638),(1405,210019539738718),(1406,8560226109437798056007),(1407,1720444884228071518),(1408,11946729635),(1409,1585320401255981136),(1410,12987016787981838770249),(1411,186922815889476),(1412,855786745484386458),(1413,186923084324937),(1414,12617996332616565317657),(1415,1751970081485447198),(1416,136905372663992),(1418,227055728476210),(1419,1531305792627163204),(1420,15839617226),(1421,544985588395606036),(1422,3137847),(1423,1585329197751713865),(1424,93090424304546096995401753),(1425,1121514518675529864),(1426,14056855885013418942489),(1427,572023680512303195),(1428,1153058408234393753),(1429,1022434225549492373),(1430,614082641722238621718240624804),(1432,170980635459634),(1433,15532581896262875619353),(1434,126951526295940548000292908),(1435,68727597793336),(1436,572025879535640670),(1437,812161209954471487458564194374),(1438,65289853400927223680278664),(1439,68727597834296),(1440,127557174583454),(1441,208915598368821),(1442,8670969634171181809810),(1443,13135054675108634132578),(1444,16912359533),(1445,208915598811243),(1446,4685896365526550503446),(1447,15168102581),(1448,2877899259225504448536),(1449,12655038424156780027926),(1450,1531273906789720089),(1451,139101912670389),(1452,138554371817629),(1453,218259165700130),(1454,127558516809891),(1456,616564264678144458866598158502),(1457,186922681573396),(1458,8191322749861524390040),(1459,8338856175003363696798),(1460,7859159753297432559769),(1461,1891580569482674205),(1462,122060220833993),(1463,3449161),(1464,71032767724088454567911571),(1465,136904365760681),(1466,188574767890526),(1467,15168135351),(1468,70729318639943150436868250),(1469,563012081533206601),(1470,140204713124062),(1471,12544177830021535309847),(1472,1603343596327903268),(1473,11363464597822077575204),(1474,23576045938027306682605586),(1475,9408974521053518495966),(1478,1017920730653180084),(1479,999917328065355935),(1480,1153061706165313694),(1481,138552223965364),(1482,140754200109209),(1483,186930399240277),(1484,186931608191176),(1485,9408807860375689478291),(1486,140202699579566),(1487,13422469189),(1488,1148557009912471767),(1489,140754602647727),(1490,1044948376536735902),(1491,70125925762904697058353310),(1492,77380144830938067863404720),(1493,64079857656643871470452882),(1495,1144036913717919918),(1496,554662427526912150489925845128),(1497,112712626946228),(1498,12617996332616565530703),(1499,106398090135930782821769248),(1500,16980385964),(1501,16980287660),(1502,596758434119163686108693807280),(1503,38387564232380472663433271),(1504,1720444882482815007),(1505,104465886896278),(1506,1720475121737383995),(1507,11585127268431583174682),(1508,855785096552530089),(1509,9187437918794227794073),(1510,981901272838471763),(1511,1630397080936497259),(1512,1157564208227565770),(1513,140202431144126),(1514,8191327264457543295155),(1515,1139515171880214698),(1516,534855084150499426909029597330),(1517,6973441285741611827262),(1518,9187383865151929393302),(1519,12080996517),(1520,136902688022681),(1521,1153058407294771353),(1522,1053958868621434964),(1523,1540300897656692806),(1524,15772205222),(1525,15771942983),(1526,1720444883153936415),(1527,1720444883153903647),(1528,11437481256048577101871),(1529,208915598319645),(1530,140204713124030),(1531,1067481766225600674),(1532,9335110951675620638893),(1533,963883583378055326),(1534,8560302678328850587844),(1535,6863008549516704981086),(1536,129758144454863),(1537,9445818460807802511536),(1538,124259244040358),(1539,1891581668994244670),(1542,855786745887121577),(1543,1053941830285353125),(1544,15772237994),(1545,15168086163),(1546,118761551593629),(1547,76170591758970140204040388),(1548,8670951612625645363363),(1549,762626076966171254961583095862),(1550,68310876628332994337489059),(1551,6936804533563573993620),(1552,103366442524835),(1553,15570878659),(1555,7933059332228681064584),(1556,1004420374849577106),(1557,15772180658),(1558,1135043461244174488),(1559,1144037465621446831),(1560,1720444882952609847),(1561,131957099831405),(1562,195720318378052),(1563,195721459228740),(1566,1144042956669296749),(1567,1720475121737252923),(1568,139650191056955),(1569,1720477324451766366),(1570,115459278781731209726378008),(1572,132506319397062),(1573,140201558532279),(1574,8670987650768714547362),(1575,1085496717980811420),(1576,1085496715363246236),(1577,563009333626552370),(1578,579420623296177006677194563669),(1579,89464975092337560468619289),(1580,1053942376752324662),(1581,12617996332615760011289),(1582,34155733437280435375947804),(1583,8560293671679284551816),(1584,8634080632029593223327),(1585,7969961830873486770324),(1586,1062978718233125037),(1587,11437260581316170539046),(1588,1144037465285902431),(1589,8634076146023225876639),(1590,1044948926493810857),(1591,98967321780281),(1592,1540282755714834454),(1593,1153058407294886041),(1594,445899247150415890),(1595,3136257265096450080786),(1597,2877899259225504415765),(1598,1121515067961442473),(1599,9187528005082104258754),(1600,124258572878019),(1601,567647814427716996337675647043353148882962),(1602,9187455938690563891379),(1603,1139543212648317130),(1604,186922681647181),(1605,1765480878152605755),(1606,900788652534833234),(1607,337809559236395026),(1608,140754200207561),(1609,2804103275731411501080),(1610,210563054059570),(1611,1873559573903425609),(1612,4685914399168258334775),(1613,421968579764885573702909716409178833223698),(1614,102266125508775),(1615,999917328065044627),(1616,544994935116832809),(1617,67707815720607179921850504),(1618,1153058409375260825),(1619,25390246315180194898550802),(1620,1270046982970499095),(1621,1153058408905498777),(1622,1153058408100192409),(1623,230905831325756),(1624,1153058408234295449),(1625,140754200436920),(1626,12986944728734103691285),(1628,574461911299320603914576052360),(1629,26106159122),(1630,38386272807148185243189276),(1631,881451695461622613919794446364),(1632,10330856755609085313032),(1633,8265109707462920052887),(1634,1008926177527169213),(1635,3579078225700204445769),(1637,6863008520379243937848),(1638,1004406083547381919),(1639,7932955736791659724953),(1640,1585320401457225801),(1641,140202632241327),(1642,999917878961954969),(1643,1148547113166815407),(1644,129758144192687),(1645,119855291048031),(1646,1153060608600088764),(1647,115463853326510728799469615),(1648,1121514519010205719),(1649,6198790602642570936341),(1650,14227824723),(1651,131957099847791),(1652,106394327247843223942012952),(1653,213860716535842),(1654,1531333834669989941),(1655,126034132639500296744484900),(1656,1787965339506876434),(1657,70730351788226114873680031),(1658,25692551669660033990508562),(1659,999917328266371222),(1660,210564865810485),(1661,12101424440460393652249),(1662,140204712927454),(1663,66527030820914),(1664,11363577187812761837597),(1665,13504102090495597592622),(1666,1540282755446382614),(1667,129758144077987),(1668,1458275),(1669,1720568580225638479),(1670,11274723365),(1671,128657222557782),(1672,140754200223945),(1673,140754200223816),(1674,1603340846676647972),(1675,118210856075422),(1676,15839617194),(1677,544982287914541075),(1678,16980287578),(1679,77077655121616279996842143),(1680,20106297634198736015212106583418060828),(1682,118210990121110),(1683,75263712913305982071062686),(1684,98966449619093),(1685,1144031967324389459),(1686,118210990366873),(1687,216059739791394),(1688,9372026982012914884704),(1689,12618144956902162472982),(1690,7748737179928536990979777939333202),(1691,8338820134110173135010),(1692,132506319511753),(1693,9372026982009962094644),(1694,128654940856372),(1695,124258102993071),(1696,1139547610493493464),(1697,229256563482677),(1700,103366736655276494440292377),(1701,90069069184355891866329122),(1702,15533946492997283233847),(1703,155585995964444),(1704,136903694680233),(1705,1540282755445907475),(1706,22972025781609006702493714),(1707,579413671530262612657850040474),(1708,1148547112294113455),(1709,1540282755445858323),(1710,7969822188495894118536),(1711,8670974137771346124987),(1713,132506319134886),(1715,5152311451789907329214400867582106),(1716,186923084324884),(1717,139104932995288),(1718,1139513522209980564),(1720,12617996332616766644249),(1721,140202632241335),(1722,131954214576300),(1723,140202431078590),(1724,9408924974309852274895),(1725,1540284404982276118),(1726,1720444882751512638),(1727,13577704420305493917793),(1728,1540300897656692758),(1729,1540284404982276166),(1730,117658147291287),(1731,140204713058494),(1732,4746613749671752969906445811007544),(1733,1153058409979584713),(1734,1387139475112747028),(1735,1585336894333050960),(1736,75262569062031781549850772),(1737,8043627195683594125458),(1738,8264970106871064305822),(1739,572023679639838782),(1740,131954080358574),(1742,66527634800690),(1743,1720444884026613847),(1745,130305551278274),(1746,104466155389085),(1747,900788652534849621),(1748,12987079847173117632589),(1749,544997684500004920),(1750,76171071450858006582247596),(1751,7933059328928870760594),(1753,127558516859049),(1754,132506319184041),(1755,139104395993275),(1756,1085485721992110233),(1757,7859159754946901352601),(1758,1941693),(1759,136901614280841),(1760,136903694655657),(1762,13020651699),(1763,1153058407294886057),(1764,1153058409979240617),(1765,12148170806),(1766,1062978719843934403),(1767,15168135349),(1769,127558517047335),(1770,15167840403),(1771,242662544862056434120058617881),(1772,1067482317726458026),(1773,124808261599429),(1774,124808798503109),(1775,68727060840516),(1777,195721459228708),(1778,986391685037899923),(1779,66527030706212),(1780,1585320401456848921),(1781,64079857656643871470452887),(1782,66528037658660),(1783,32644613074284487991795737),(1784,1657386792527847503),(1785,1720444884227645487),(1786,1121496924676415511),(1787,8302034750497162182814),(1788,855787295844245531),(1789,1121523865665069209),(1790,38388006945224995593953350),(1791,115465033918152339079446559),(1792,15167824019),(1793,1121528812662096025),(1794,878300893853974677),(1796,188572821504050),(1797,563012082405646409),(1798,11437233557519181594646),(1799,7859218298442515480729),(1800,7859159751647963676825),(1801,11476992165),(1802,563012081667448905),(1803,819753550150434983),(1804,1711436585125765173),(1805,7859128224800700661913),(1806,11363577188362450542617),(1808,810737553594581141),(1809,968374537346662553),(1810,38386973864500974376697878),(1811,1148520721666203814),(1812,1044959371652800675),(1813,229254013558852),(1814,1585336894333083728),(1816,8560262141533687939208),(1817,140754602614959),(1818,842274297670394025),(1819,9298167941526634266821),(1820,76171182081805395611517137),(1821,25503334525),(1823,124257834385557),(1824,8080633273821898768532),(1825,8191340768108593004690),(1826,860289795624386711),(1828,4612172461069052846130),(1829,8634076146023695663258),(1830,1058459173740961950),(1831,8670956120623252308167),(1832,1022576859977044977297568448542),(1833,38387453497865138430525490),(1834,127558516924591),(1835,1121520017173307590),(1836,1531343734435389508),(1839,97318457401512),(1840,563012081533132868),(1841,68727060734025),(1842,1720514703216435262),(1843,1044948376268030098),(1844,209462804258884),(1845,968380583385489559),(1846,544994384287326263),(1847,999917878962151625),(1848,64685132308770366667554967),(1850,1153058408100339881),(1851,968378385771577491),(1852,136904365645990),(1853,119860459299015),(1854,9445872505651323117724),(1855,8707921659766834151596),(1856,9187302806956243468435),(1857,15101239468),(1858,819742003801809045),(1859,999919527357005975),(1860,9408825884121323061434),(1861,1139539913508995228),(1862,9187415407944057520296),(1863,1067454278904684692),(1864,138551150198956),(1865,138551150198949),(1867,1121528813467656393),(1868,15235039378),(1869,968391031027605652),(1870,14698586284),(1871,1139543212648120490),(1872,115461787854213491823665214),(1873,127557242003622),(1874,132505044328614),(1875,140754603040983),(1876,115457101750653244953444382),(1877,139102516650171),(1878,539799590273130441112164728978),(1879,139102516650165),(1880,1153060608667197621),(1881,1148554810352115913),(1882,100065759666233),(1883,1121513418693992617),(1884,1121518367436087494),(1885,136901614297225),(1887,828762948696875158),(1889,8892393620597372215465),(1890,1148536115768443030),(1893,118210990252198),(1894,1044959371854274718),(1895,1049463522445557957),(1897,855784546662473897),(1898,116558434312338),(1899,999917326454472854),(1900,8191322743263447990422),(1901,1153061707306426551),(1902,104465887043753),(1903,129758144454851),(1904,9445818460806795608232),(1905,13288915090),(1907,9445818463005819003055),(1908,124808999657623),(1909,1022435327208923319),(1910,124259243942054),(1911,113262516986039),(1912,1148536116775297198),(1913,70125519893996081396629640),(1914,118210855977106),(1915,7010591510957521100953),(1916,140204712927439),(1917,113812943741094),(1918,905330739767566505),(1919,7969952814327376576658),(1920,1148531167496429742),(1921,999917329072120009),(1922,860287595661549730),(1923,7933027797684232372371),(1924,968391031027835033),(1925,6936804533563641110676),(1926,9335020892327054221465),(1927,129208187281609),(1928,124835942883499305475727394),(1929,1153060609002479789),(1930,486447589131583538),(1931,508965587268436018),(1932,1144019320927740062),(1934,11437260579666835972134),(1935,1458339),(1936,102816351060133),(1937,25503285373),(1938,15101288620),(1940,209464213725252),(1941,9372063005311704694879),(1942,25503309949),(1943,1067452629435916436),(1944,9372026976514685665375),(1945,9372081019710214209631),(1946,9187325324955051434148),(1948,963886880972759098),(1949,1080981572541087827),(1950,1622179),(1952,102265185853589),(1953,67103463572345595303805084),(1954,139651869827258),(1955,12214296627),(1956,614073272288864169763793993876),(1957,1062978719843868847),(1959,206720401080441),(1961,138554573144173),(1962,1148531167496462510),(1963,1711499815500619836),(1964,1004422027338637506),(1965,1532067),(1967,136905372745926),(1968,140754602909903),(1971,76776087785534669865943166),(1972,136351657132089),(1974,986394983572717723),(1975,75264229471671394428633250),(1976,1022434225750974632),(1977,7158138430403755819156),(1978,6936791021115222990996),(1979,873798943896707223),(1980,963883583378350277),(1981,968380584794800279),(1983,959373385405841557),(1984,846815672224806747541147992122),(1985,828762948898160788),(1986,1720477324451766382),(1987,98964435607611),(1988,131949516382244),(1989,226511610380409),(1991,72544183216943293602111571),(1992,122610245099694),(1994,594278926894167677199013445830),(1995,767599599042507517036168462398),(1996,7896044216645155479575),(1998,918837140468826260),(1999,129207784456373),(2000,1148538314254827678),(2001,15168192695),(2002,911196413097301902847384584298),(2003,8670969634170376544442),(2004,628949711471168437064486543541),(2006,6862999512079604842516),(2007,32644613074284487991844919),(2009,7158196988744320671892),(2012,13288915043),(2014,124257834541218),(2015,824258248953856148),(2016,99517749035165),(2017,1603350194001715241),(2018,13020602547),(2019,1878063174403317802),(2020,122609372487854),(2021,1711506411899158624),(2022,8264825944947636494359),(2026,1603350193397997645),(2027,76170997591842810142089363),(2028,15168192699),(2029,15772172475),(2030,9150666053127730004036),(2031,8707921672961711890605),(2032,25503432938),(2033,27986460906),(2034,16913350777),(2035,13423386818),(2037,195720250949668),(2039,117110136520853),(2040,106664641708181),(2041,106663500767381),(2042,8892389092256921264297),(2043,1720498217320177774),(2044,7969961822627082551445),(2045,1144037463138140328),(2046,106663500800151),(2047,1482915),(2049,623994323983093685673897484412),(2050,76170148956027783652507772),(2051,846776247694688277),(2052,14363033683),(2053,8191327264457073377433),(2054,927842140230459543),(2055,102266662002749),(2056,208919693000829),(2057,616558219569349973360910762130),(2058,1080962877890748475),(2059,1080966177231274111),(2060,1144046259231162536),(2061,1891614110291845214),(2062,855785096552530095),(2063,129207314702509),(2064,127558516875439),(2065,12550840483),(2066,15704498285),(2067,13020577938),(2068,1058450378587398298),(2069,4169446090902155468841),(2070,1044959372189884574),(2071,1121513418693976233),(2073,140204444623032),(2074,1044959372793626770),(2075,1058453127299514548),(2076,873802793932513434),(2077,11946778787),(2078,1148554810351902895),(2080,9445818463006825767088),(2081,68312536875834223799582878),(2082,1030031402612367521627907743797),(2083,92367097372727),(2084,100066833408057),(2087,14094897809208430542879),(2088,1720507014755377246),(2089,1860118603203862622),(2090,7527127368819182813354),(2091,954862088324022309),(2092,124258102927531),(2094,102761830983068566870712357),(2095,4685981960310501318729),(2096,13135613073079688339529),(2097,138554169589859),(2100,141304358969468),(2101,628937620404921124780940181586),(2102,1008908583192756275),(2103,8228234262303594733751),(2104,25704611965),(2105,1053912140182569054),(2106,77078319217912082282799263),(2107,954852741670437013),(2109,963886880704323638),(2111,1860040527677186101),(2112,846779546229661850),(2113,25503432812),(2114,6198669020846197506101),(2115,1932176196571299934),(2117,106392851634426913038778420),(2118,873797844385079445),(2119,968380583385440407),(2120,8560307181378587918530),(2121,878304194133917875),(2122,14698586269),(2123,208924122235060),(2125,1711466822836781115),(2127,66196547765638196769390740),(2129,1711506411228061782),(2131,13577812554525507960940),(2133,27986362493),(2134,25302007933),(2135,16107151481),(2136,76171182131347190535807180),(2139,1499299),(2140,102766516906484831129059382),(2142,93095110340545198871167012),(2143,878301993499820183),(2144,195724143730795),(2145,1153058408905482393),(2146,815249400968618132),(2147,1144030867007455301),(2148,58639691468378040452792471),(2152,12080078899),(2153,586847658626514359212085313688),(2155,1139547611097424053),(2156,441399498229973042),(2158,1080992565509857332),(2161,1715981419392180277),(2162,102765631471777043825991762),(2163,1121515067961319577),(2164,1121523864993865881),(2165,83566709366837),(2166,1121528813937500344),(2167,15570903235),(2168,8560262138234816569415),(2169,1153058409375260853),(2170,1148539964663218358),(2171,1139547611097014425),(2172,6936804533563976523923),(2173,9445854489604955480217),(2175,594271671789547818253552361522),(2176,1121523864993988761),(2177,8855491120852114456661),(2178,103371422290400803453067289),(2179,9372067508909453549721),(2180,136351656124469),(2181,968383333573910686),(2182,140204444573921),(2183,139104395993269),(2184,55009740777690273753292825),(2185,140204444623038),(2186,64684246527234824750145595),(2190,8670956116773887688850),(2192,1135039063399334100),(2193,8707921659766834159771),(2194,5172638443255195945284219491180731),(2195,1058470171944444074),(2197,136902687924377),(2201,8080516169785152913555),(2202,75263565298804501731590297),(2204,1135037410910306460),(2205,1153058408301666473),(2206,1153058408234557609),(2210,1860088912900251742),(2211,1121514518205505689),(2212,11437819065053359824918),(2213,11437819095294694326294),(2214,1121523864993964185),(2215,1139547611097129129),(2216,72846340749790159054356616),(2217,972895730300821651),(2218,1121528812796190873),(2219,25704759530),(2220,1720514708115996766),(2221,1121514518205628585),(2223,8670969634170376511647),(2224,76170997605355808047456415),(2225,9335174026811965923515),(2228,83568722632727),(2229,130304208838818),(2233,1121499123834806441),(2234,127558517121227),(2236,8855491120852920500334),(2240,1121500773370749097),(2242,12214247475),(2244,16108044397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166c5348c4912d5 0x62e2ed85a10b3e 0x159c1e5811d0d65 0x11c0c583d10b36) (w 0x3ea081c10311ea 0x34142d985b508c2 0x200c5b58af50d1e 0x210c50f89e70f5a)) (q (w 0x216207dc83b1072 0x40b45f486390c16 0x167c2cd824d0496 0x36ca08ec5db0b42) (w 0x1bc20c5c5db0c1a 0x11c081811d20d2 0x17ec3058da68343 0x1a3c2f287e2841f))) (q (q (w 0x22ec138820f07a2 0xf2c46884a511e6 0x40c2ed811d2226 0x6842b380471ab2) (w 0x18c20d0c59b11d6 0xfbc21a901f0ce2 0x6fc69f85fd0c16 0x444c2ed859f0b36)) (q (w 0x68408e86f10df2 0x11e4ca80470206 0x390a081cfb90fd1 0x2c2ee8603074e) (w 0x23c0e48966823b 0x136426f85750ae2 0x20e43d6810307a2 0x22ec13886b31076)))) (q (q (q (w 0x129447788d111ea 0x334c1c2824d0796 0x40e11980470dee 0x1bda0d0c4491de5) (w 0x15d43d541c9808e 0x8ce0238cd2841f 0x234a161c10311d5 0x39c47342c581ce)) (q (w 0x1acc41d8a250617 0x1acc4208a7b1676 0xf441f288f311d2 0x93408e828d13b2) (w 0xd402380590dee 0x8ce16182330062 0x235446d83f711a5 0xc361fb88e68587))) (q (q (w 0x210453d88e911de 0xf94188c8f30d66 0x93430183d111d6 0x40c02c86f70bb6) (w 0x11c4d482338466 0x684290841286c3 0x3f921b1c3630892 0x11c119436186c2)) (q (w 0x335c3498f4a8467 0x23ac5e986ef0bb6 0x11c1b082330206 0x6ec478410391ea) (w 0x207447988e9200a 0x7c35f80530b9a 0x2fec0bb882f001e 0x1bbc5be89af070a))))) (q (q (q (q (w 0xc47a080350dee 0x1f94562886a80a7 0x3c8c4dd885117c2 0x235c47188b918a6) (w 0x445447b41779e72 0x17441e8817711d2 0x14c305902d0c02 0x3d4c1c2828d1c96)) (q (w 0x50c08e8b7d135e 0x11c37b824d0062 0x14e01a80590206 0x14c66b8c7f17d1) (w 0x1bdc126811d006a 0xc402c81030286 0x29744514053808e 0x212c5b787a50586))) (q (q (w 0x40144798f2310a2 0x1ab42ef8cb9103a 0x141c360902d003a 0x3747a083d10d7a) (w 0xa3472589d909da 0x26bc1c28369006a 0x93408e86ef16fa 0x2a8c01881430dee)) (q (w 0x40c023805300b2 0x176c8908f4a80a7 0x1bdc4d78b7d00a6 0x14e02380590206) (w 0x40e02c83cd08e1 0x2e7c7ee411da04e 0x16402389a911d2 0x6ee18588f082ef)))) (q (q (q (w 0x2d72119c3bd1501 0x40c007428d8bbe 0xd8c52a41038512 0xdc19083e3051a) (w 0x14c02380590c1e 0xd8674c83da8587 0x69c45d8f1d1145 0x1e641b085df0c06)) (q (w 0x189a1b1c3e31072 0x14ec19d841f03da 0x174c14580f90dba 0x18f46d583af06c6) (w 0x1acc41d87430dde 0xda47aa88f112aa 0x11c0e4817700a6 0x1b479e836086c7))) (q (q (w 0xebc6b682a9061e 0x28946f6898f030e 0xd5413e86b31076 0xb0c4d588f107c6) (w 0x26a40e4838302ee 0x23cc47a8363008e 0x11c6b980471352 0x5f633a817c82ef)) (q (w 0x22ec46884a51cd9 0x5dc47488f111d6 0x782161c8f500b2 0xbd46f580c51b32) (w 0x27dc0db8fbf095e 0x139c43640c584f6 0x64457a805700c6 0x9e406283b71112)))))) (q (q (q (q (q (w 0x1fa4075898f15a6 0x20ec41c8a2513ce 0x174c6f686b3030e 0x23c446888e9094a) (w 0x26a402c805311d6 0x23d41618177008e 0x31602389a911e6 0x3f920bbc21f0419)) (q (w 0x177c40e40c5818a 0x31606288f483c3 0xb0e463827111b9 0x10cc29d86db2245) (w 0x125437b86ef006e 0x742187c04700a6 0x1f3c00786dd16e2 0xdc8af80f72052))) (q (q (w 0x80431a41d19356 0xd86219898b0db6 0x1bba187c30f0189 0x14c7d0436186c2) (w 0xc3c02380c522c2 0x3e488e43639356 0x2e1c6bc853b0d5a 0x31402383630866)) (q (w 0x33d4260430f861e 0x222402b81a90356 0x1a3c30780d30ae2 0xf441f78409081a) (w 0x69c047886d0c06 0x129463382bb132e 0x3e7c4aa41ab84e2 0x319c0d58a6e86c7)))) (q (q (q (w 0x279c3cc87ad06c6 0x2344359883b1072 0x22ec2ed812711de 0x5047228fa706d2) (w 0x724029830f0712 0x6ae06283cb008e 0x6ac1b1cf010ded 0x6ae475804700a6)) (q (w 0x10cc37785db17a1 0xdb606281ab008e 0x22ea0bdc17b0381 0x1adc41c87990572) (w 0x39fa1e5c9bb12aa 0x14ec17680ef0cba 0x3be2198059168a 0x6ac6bb86ef0e2a))) (q (q (w 0xc3c062804706da 0x1e3c3bc84bc818b 0x31447a41ab93ce 0x2762187cbd3018b) (w 0xc3c0a581471512 0x3140238053006e 0x23bc18688f2861f 0xdb653d88e9061b)) (q (w 0x3e7c4aa86b71082 0x52c4ec83d107ca 0x1bdc2ed83631f4e 0x7444d4803700b2) (w 0x11c02980c5061e 0xc3653d830c83a3 0x358a1edc0a119ed 0x3e7c1e5836b034e))))) (q (q (q (q (w 0x149421685650246 0x2e1c69c84ed0a76 0x3e9c0a58141028e 0x1bdc2ed836306d2) (w 0xdc0e8907500b2 0xc3c0238053018a 0x1414081811c83a3 0x13ac4ec8033013a)) (q (w 0x4374313410387da 0x23c40f688bb0c52 0x1e64268833b1a12 0x152c36e841f0e86) (w 0x14ec41d88391316 0x11ac54c8e851e9e 0xcc02990f50206 0x3d8438e83691352))) (q (q (w 0x7441f689d9010a 0x3b8a081c0c5008e 0x27640818b9b05a2 0x314029871d07da) (w 0xf84188410383a2 0x10cc1b08e8907a2 0x11c4d480590206 0x3f94081c1d1018a)) (q (w 0x3c32e8980823b 0x26d407880f90662 0x10cc5068d77224a 0x7440628059023a) (w 0xcc20740f98206 0x2e1c0778fe4823b 0x3140e88bd30206 0x31647a80f9008e)))) (q (q (q (w 0x3be4cb85d31661 0x2df207cc8eb11e2 0x234a081c0c5008e 0x3ce446f88e316f6) (w 0x3234252885683a3 0xbfc17e887b200a 0x17e44bb430f85ba 0x3a446c8830f05ae)) (q (w 0x390c743800905da 0x2a2423b87f31e82 0x11c40e4838907de 0x74402980471c6e) (w 0x3140a181030dfe 0x369c80241d180b2 0x1804479860d11d6 0x364402a82d10136))) (q (q (w 0x10a429b85650246 0xdc3f9847d001e 0x74457882ed1d22 0x38e40a181c90712) (w 0x11c71b84710dfe 0x16406280530206 0x26b20e8c05911d2 0xdc6368e371c72)) (q (w 0x1bfc1c481d10c16 0x1640a18053008e 0x7260e48103018a 0xda0e8c0470ddd) (w 0x14c0e881c9023a 0x47602c80c50286 0xe1c01987c11a3d 0x31408e80470dee))))))) (q (q (q (q (q (q (w 0x7261d383ee823b 0x2bda0e8cfc12025 0x50c87a430f8c1a 0x2eac42d431180b2) (w 0x364004817311d2 0x1afc7b78e17003e 0x2fa42fd860d0d7a 0x39141c483ef0282)) (q (w 0x3e9c2ed80530622 0x47437781430dee 0xc4602c80c5008e 0xd8c600845b2161) (w 0x327431943318bb6 0x17f4176c2ed2242 0xcc42ed83110c16 0x11c08e8103135e))) (q (q (w 0x164062814300a6 0xbb435e85fc8623 0xcc4722831109da 0x26bc081814300a6) (w 0x47437785db0dee 0x11e062804700b2 0x23c2029cd9d11e1 0x9c446840598182)) (q (w 0x11a060c8bb00a6 0x29c415c40c5834a 0x1bf447b41038fd2 0xbc4436411d808e) (w 0x281c52841a59112 0x23cc55e811c85db 0x31606280470e06 0x47632f884f0d35)))) (q (q (q (w 0xae2062c0c511e9 0xa9406242f1a1d6 0x9c407c4047808e 0x23e2062c8bb10da) (w 0x4ac15d42a5808e 0x19cc311412d825a 0xcc62568d488623 0xd8645c8e19113d)) (q (w 0x3064319844f0c71 0x2d5a1b1c1810d5a 0xf2e36f836b8aaa 0x144c6ae43f78e0e) (w 0x2ca202c07d060a 0x129448e40b38016 0x103e25f8409894e 0x16ba214c45b0abd))) (q (q (w 0xeb2224c5a9008e 0xc1eb44718d5a 0x129468284d9170a 0x1122001c7250f7a) (w 0x32c1314495829a 0x35440db8ebf0c1a 0x12be2ed8b728933 0x3ac2258c60d0d8d)) (q (w 0xd5c5dc44db9b7a 0x139638384df8dbe 0x3502206c40d003d 0x198c5dc451d8a16) (w 0x14d632786508a43 0x76476545399976 0x2942a385ad18be 0x15566d789d316da))))) (q (q (q (q (w 0x157e30987050c89 0x2c2b2c5590791 0x183432245718156 0x7f614481fc8aeb) (w 0x452a2c5ccdb11dd 0xd6481c459b8f3a 0x13ac0a685708b3f 0x15b458f457189de)) (q (w 0x1441e48efe8b43 0x13e475c89b707d6 0x13340268efe8b53 0x53427783eb0792) (w 0x1abc2d488190b5a 0x421c431404d89f2 0x26dc2b388f920a2 0x177c6ed84cd1fe6))) (q (q (w 0x151c02685db0bba 0x279417e85550ab2 0x1c1c30686cb21d2 0x13e42af85750df2) (w 0xa6c1a288d0809b 0x1e4447b89bb1146 0x155647c8c4310be 0xdc2afc59d11d9)) (q (w 0x11ec3a4825d0966 0x13bc65d871703ca 0x21404381a7136e 0x217c3ce82bb0572) (w 0x13e436582dd0dd2 0x15d41ba84808aeb 0x33442da873702aa 0x357c007457591ce)))) (q (q (q (w 0x5a450680e11fae 0x3845ad88ec81c3 0x179c1b480250e92 0x1b4437490250cae) (w 0x1ff43fd8a0713be 0x61c10c85750ffe 0x363414e829b00c2 0x21b445d88ef04d2)) (q (w 0x7447c88a311ee 0x15c2aa8d290e22 0x13e436582dd0c8a 0x120436a4061809a) (w 0x239c47782690272 0x22ec1ba85d91176 0xb7445188bb208a 0x1e3c47c84f90d96))) (q (q (w 0x200c3c6879913be 0x1843c888510f2a 0xf22030c04d11ee 0x3bfc03f83a10052) (w 0x159c75c89b70092 0x13aa030c4f900c2 0xe8463180ab029a 0x133422b83c90016)) (q (w 0x2142030c4f900c2 0x26dc04290110b36 0xd3a03fcbff0ace 0x1b4436a84410212) (w 0x12b4295852901c3 0x42642887f11862 0x4865848121066d 0x13b210cc61313c9)))))) (q (q (q (q (q (w 0x23ba052c0a5090a 0x342220c6c50e16 0x57604f815d00ee 0x121638584ff0d89) (w 0x319a2aad0210d41 0x10245e645759882 0x16a61de89088b37 0x16be49986431259)) (q (w 0xafa2e6cc3d12a5 0x233215fcc671f32 0x1a5447145e798b2 0x281c3d3831f0c47) (w 0x234218fc2bf0f36 0xef456f46519882 0x231c45e88cd0bce 0x69c3004669917e))) (q (q (w 0x19a4328831f0d27 0x17341388f14863f 0x431c695894711ca 0x1e8434982be8d2b) (w 0x1a4e32882710d56 0x10262cd84091219 0x91435085c11c96 0x1a4c30081c1006a)) (q (w 0xc7c06e85fb0ba2 0x19a487d86c705ba 0x14542858a6921e6 0x12143858af70d8a) (w 0xef4794431f8c0a 0x238c46e86230c86 0x145418f88d311aa 0x1c2c362850b14d2)))) (q (q (q (w 0x190c574431f8c0a 0x235447188dd1e72 0x1294062459b91a6 0x23a4328862391d6) (w 0xcfc15780570b36 0x145424290fb063e 0x1b1c16e86c50a16 0x17ec35685d114d2)) (q (w 0x181438590f31ffe 0x165c1268388863f 0xc7c4d786f10c02 0x181438590f3221e) (w 0x92422a9054863f 0x18040e08245049a 0x3ffc2fd86ad063e 0x18143858af721e6))) (q (q (w 0x11cc01a8ee0848b 0x8b4351431f87de 0xa9c150819f218a 0x145418f82450d8e) (w 0x1c2c57b84850d8a 0x177c71442a78c0a 0x121418f8245054e 0x1c2c362851515ee)) (q (w 0xa8435742458c0a 0x181438585dd0d8e 0x279c72c42a1848a 0x15ec43a42a7877a) (w 0x1f8c4758ac50d1e 0x102447488e7054e 0xcfc6e59006854f 0x179c33483bd0e32))))) (q (q (q (q (w 0xa8415388bf117a 0x17742fd83d10812 0x1b1428a850b048a 0x181487d848521e6) (w 0x2342150c4110e16 0x194436382dd0c46 0x43ec24288e90dc2 0x142c87982a10286)) (q (w 0xa86302870b0d8a 0xa9e69580470811 0x9342aa85c10de9 0x1c2c30285fd0382) (w 0x233c6e78694863f 0x1b1428585150542 0x91400685dd063e 0x121438590f315ee))) (q (q (w 0x171c31c42a18c0a 0xe9c15085fd0382 0x91400685dd0bf6 0x181438590f315ee) (w 0xa862bd868e848b 0x1a3a122d10f0489 0x23e42b98a3d13a2 0x1a4a18fc8e90ca2)) (q (w 0x1f947c084010ba6 0x1a542b98a3d10be 0xc7c1e88a691176 0x2c4416e88eb0ca2) (w 0x181428f8d6b0882 0x3264471431f848a 0x29a445d8f2320c6 0x1f9450384d907a2)))) (q (q (q (w 0x15cc51e885f10ba 0x23e447588ef0ca2 0x181418f830515a2 0x1294488431f848a) (w 0x1f943694401923e 0x15cc51e844190be 0x115632888eb11f2 0x1154242c24511dd)) (q (w 0xc7e804831f17c2 0x288c7e081190b19 0x9f438283550dbe 0x1f9442f810888ab) (w 0x23ac47686d30aab 0x2d447b88bb11f2 0x11541228c69051e 0x4222c6c31f0286))) (q (q (w 0x2c1c3ea87d913be 0x23b45f088e7077a 0x22ec47c88e911d6 0x42614788f710da) (w 0x4222cdcab31225 0x50c22a824518d2 0x12f2084c58d063e 0x64218fc91112da)) (q (w 0x418425e80630952 0x239c1de8b63150e 0xaec0428087138a 0x22ec444827105ca) (w 0x1f64405865110da 0x23dc46888e90f3a 0x21c4288fe0810f 0x45343d78143110e)))))))) (q (q (q (q (q (q (q (w 0x239a043c6050212 0xfe61e883e507f2 0x35344ef8bef0e89 0x19fc428884b0cfa) (w 0x23c42e98ab31672 0x15b425383f914d2 0x22ec44488e911da 0x23e4302914d10da)) (q (w 0x424242808711ee 0x43645348410810f 0x129c13883bd07f2 0x23a447688d111ce) (w 0x453443688bb1112 0x140c22a90d70c0a 0x42608480871ad6 0x17ea1fccb6f19f5))) (q (q (w 0x221a22ac5dd0742 0x30a2242ca6907d6 0x283c0de90c90016 0xbe46178baf0eca) (w 0x1244fd458d84f6 0x27442704049903a 0x42422f3c9271d42 0x18143fa839722ea)) (q (w 0x20b458884f9100a 0x9ec264909e8c47 0x3d0a334c0310382 0x19a422486af04fa) (w 0x308c2fe83e9212a 0x26fc27c800d0bba 0x18141228623105a 0x155458646239622)))) (q (q (q (w 0x12b447b886d1176 0x23b44758c690aab 0x3604476466991f2 0x1ba41b48a0f010a) (w 0x1ffc3fd87e513be 0x14ac22280e08d27 0x1fc4428885f0a52 0xb5c0c88a468d2b)) (q (w 0x360404280890172 0x1df45b787e515ae 0x12b42da81570d2a 0x23b4008869319a2) (w 0x21b444488f911ce 0x19a413d8c6911ee 0x380c40284f90c46 0x914588903315a2))) (q (q (w 0x2c4427c88eb051e 0x35f205cc24511de 0x247c495893714ce 0x38944754191927e) (w 0x31a42f3819111f2 0xcfc1e88f591512 0x303c1c7833b0c02 0x17740428d850296)) (q (w 0x6cc0b883690bb6 0x3b7452081b71d7e 0x2b44819824504f6 0x7458884f90c0a) (w 0x64605c8e03100a 0xa3c2aa8e9d11d9 0x201400e80b903d6 0x380c27c819111d6))))) (q (q (q (q (w 0x23e43028ad11622 0x15cc47c40b9a066 0x40cc05c819191d6 0x9144778b1109f2) (w 0x1f940a1901a8173 0x23e4369855511da 0x179e15984cf051e 0x1d9450781730091)) (q (w 0xcfc1b482a91792 0x281c13d86d5147a 0x1263fd89df0ffa 0xd3a0b9cea5006d) (w 0x1b4436a84450cae 0x2ccc428885f069f 0x23a402485b502ae 0xa3c43688bb11f2))) (q (q (w 0x2b4405c85e711ee 0x12612288ef2066 0xef4222ce2b0fc5 0xf4447388e90d1e) (w 0x1245f08f2314d2 0x2bd22f3c6050172 0x23a417985b518f6 0x342c5708a3d0482)) (q (w 0x21543ec89df1006 0x2d42f388511096 0x91405c804911de 0x2b4447b903311f2) (w 0xbce0a188ec8093 0x1d942b08a9f13f5 0x310c13d8a0f1792 0x15c374836905e6)))) (q (q (q (w 0x453425e84c5094e 0x3c8c77a8a6885e7 0xcfc155827f0502 0x15c42e8a070daa) (w 0x140c5cf84c505e6 0x2c4456880b911ee 0x12602488eb0c0a 0x1ff44288b6b069d)) (q (w 0x1f544f387d913be 0x2b4447b828f0092 0x914477903311f2 0xc7a024c0b911d2) (w 0x64447742f3894e 0x12681982450092 0x30da0c8c6050909 0x202c47388f1077a))) (q (q (w 0x140c4748f2310a2 0x1240c880b91622 0x212a024cad111ee 0x13e43a740b9a28a) (w 0x1b8432888eb1176 0x281c4ef8a3d1e8e 0x64637086511096 0x29a42ed8dcd110d)) (q (w 0x18143688f230c76 0xc7c0c888d0863f 0x21c16e824511de 0xc0c17c86cf0dc2) (w 0x44cc72041918092 0x3c7c2ee839700ea 0x373a18fcdcf04fa 0x2d1a1a7c1911d32)))))) (q (q (q (q (q (w 0x1554475880b09f2 0x40942088ab310a2 0x23b4367856d11e2 0x15562ed8dce898b) (w 0x13161478075098a 0xc142629023069d 0x1b840438191063e 0x12417c83030d9e)) (q (w 0x3ef2043c24511de 0x9c2b141919856 0x173402385ae863f 0xcc41e886d114d2) (w 0x1ffc3f286cf18b6 0x1a621a7c7fd140e 0x1f8c23f8a071e5a 0xd3c4768d7b0b66))) (q (q (w 0x22ec02386ff011a 0x12417c860511f2 0xc14436434f810e 0x2e621a7c34f0092) (w 0x1f644758a210c8a 0x131637f804710a2 0x14a420f8b191e45 0x191485189208b5f)) (q (w 0x3f222cdc6cf0b36 0x176c37888192042 0x16bc253859b135e 0x11fc2d987fd0fa6) (w 0x1b4431d869b0d32 0x18141a784c50dfe 0x3a9c559892c8b37 0x1bfc262859b123a)))) (q (q (q (w 0x23e41a78605008e 0xac130434f810e 0x26bc47c44c5893a 0x23bc043834f0ace) (w 0x21146574087848a 0xfe01f85e4869f 0x1a41498cbb0fd1 0x1cdc3918755007e)) (q (w 0x12f410d810f088e 0x279c25386d50da2 0x11c476403f940e 0xafc3ce8c0680d3) (w 0x3984499429391ae 0x2902223c90f077a 0x166e30689f71dd2 0x272c66781411b29))) (q (q (w 0x36a2d7c30504f6 0x101403d80d71986 0x39a2e6c4f9060a 0x179e1de848b144e) (w 0x42602482f90211 0x1ff467d85a11139 0x12f43ed89e714f6 0x188e25383bd0916)) (q (w 0x12fc1db876d0dc9 0x279c2b68c968cd3 0xef431184bd1102 0xc3c2538b291a26) (w 0x10a633684288c47 0xfd2349c4e90bf5 0x399a34ac5fb193e 0x3b82351c0a1013a))))) (q (q (q (q (w 0x24ca262cba9098a 0x1332355c5a9148a 0xc0c024471588ae 0x9c1008e8a8e33) (w 0x1c8e25683428e3b 0x1f645aa475584d2 0x15ec5ba476d8ffe 0x185420d47799b02)) (q (w 0x129c4f7477d8936 0x87610e81e48f57 0x275a290c52109bd 0x1bf41e547c1a0fe) (w 0x1f3e31e89028797 0x13c23fac35b0dbd 0x388c05181dd081a 0x7768a685070b5e))) (q (q (w 0x21aa206c0e7118d 0x20ae43888691f5e 0x20b658f8a531615 0x1fec3e989df1a69) (w 0x129c417c27d0ffa 0x1afc360841c907b 0xebc02b82ab1b7e 0x34d2422c4bd097e)) (q (w 0x21143ea89df0f62 0x239c41e85b308fe 0x23b42b684a7105a 0x20f613e814311d2) (w 0x21164798aff157d 0x2db4228cc5f08a1 0x215e27c83e50c16 0x218c401831511d6)))) (q (q (q (w 0x134357801b108a 0x20f413e84ad11d6 0x15b41aa870511e6 0x1be447c870711de) (w 0x22ec17c880490b3 0x216e42f87e50662 0x9f4443c8450d5d 0x226637c88f90e0a)) (q (w 0xe4244dc3311175 0x384c1c682a905f2 0xcec8408a19009a 0x14ac42d80dd11d6) (w 0x239c44c885d0fa6 0x15b442c882f163e 0x23cc436883d04fa 0x23bc37c88f90e0a))) (q (q (w 0x20f242cc3550e0e 0x23e438288f30a8e 0xd5438388ef0df2 0x216e7568bd6907b) (w 0x20f641e885911d9 0x20bc58f8be111cd 0x23a4476856d094e 0x20f41828dbb0286)) (q (w 0xd5447788f911e6 0x20be38286f90e0e 0x20f613e835510b5 0x364242ccd511c25) (w 0xb40e8812302ea 0x9f46c982231776 0x7461aa86df08b6 0x216e01381231b21))))))) (q (q (q (q (q (q (w 0xb44bd804b0b9d 0x9f4004885b1122 0x22661aa86df08b6 0x22ce0238547022d) (w 0x746417889903a2 0xaaa417c4ad0a55 0xef4437489985f2 0x233601a83909173)) (q (w 0x1b22470c42f0de1 0x44ec05a828f0612 0x22ea471c7070a2a 0x13fc6a049099c3a) (w 0x1945b188e6922f 0xcfc484879513ea 0x1e5647187070e1a 0x1bba471c7010d89))) (q (q (w 0x25a484c0370b2a 0x1ba248ec6050c1a 0x1b424a5c6e50482 0x23a4253857f8afe) (w 0x2dfc6c0494f91ee 0x23a42da89f50ede 0x255643688eb0ae6 0x7444b5cc9d0c71)) (q (w 0x2ae429488a3083e 0x1a3c3f189e70fa6 0x17f42fd88f707a2 0x317430586d10426) (w 0x252c4228ce70d0e 0x255442a88630dca 0x2c0c0ab85b502aa 0x23ac252886d0ae6)))) (q (q (q (w 0x228a0aac8e911e6 0x360436986e91bea 0x1f643f289df1572 0x15cc0aa87ff0ff6) (w 0x23ac47484a510da 0x2b3436e88f682ab 0x23446b39081067e 0x21743ce8a070f92)) (q (w 0x13c45d86e510be 0xb740528085014e 0x159c3658ff909de 0x182c6888aa30a06) (w 0x177400786ad0dc2 0xf942ed88f10bbe 0xe1c6368036809f 0xe4c26040a5870a))) (q (q (w 0x23e21c9c71b1a5e 0x43c65344c180d2 0x6340008d8d0532 0x25d6092856292ab) (w 0x26062bd8a631af9 0x263e6be89d11b01 0x3e647584ad01f1 0x1df24c9c00b1dfd)) (q (w 0x1f223bec5170032 0x277c3cc8c3109a6 0x12064a5848089a7 0x277c41d87d30c39) (w 0xbdc667461d9072 0x235c13888c0932b 0xf941668036935b 0x24324dfc5a30b4a))))) (q (q (q (q (w 0x21cc44788fd09ae 0x31a42208c4290e7 0x443443c44418dc2 0x176c2fe488f8ba6) (w 0x26ec2698b14938b 0x271a269c89f1142 0x141c36648a18a32 0x6dc30489c48d9b)) (q (w 0x275e5ef81e49397 0x2e3a4c0c4ad1301 0xf9429249d9829e 0x28d2292c4f309da) (w 0x276677a860313b2 0x2fa20c2c1b10309 0x27b24b5c5db12d6 0x1a4c2754a0d8c7a))) (q (q (w 0x1a4e2ee83eb09de 0x28661ef83c30825 0x65e0cb821d1839 0x8763688a431ad1) (w 0x2444487825b1c59 0x9a45904a219236 0x28ce2b688ee944f 0x162e47c81430b15)) (q (w 0x23b2522cab910d9 0x1bbc2c54a47894e 0x26ac378458b8ace 0x2c7a529ca3b149b) (w 0x228c477886d0eda 0x44f447688f311ce 0xc1c474858b03a2 0x1db60a1855d0962)))) (q (q (q (w 0x22b448f87e110ed 0x50c47c88ed02aa 0x29564c688a282ab 0xc840ec8a8b082d) (w 0x3bec377847b08ea 0xc861c18381006e 0x1bc220bc66d0dbd 0x1db428f81550642)) (q (w 0x183425886c5060e 0x23a40a1855d03a2 0x21b452a88ea82ab 0x279c3fe83148643) (w 0x371c45d476d9572 0x1b14183851e94ab 0x55452a860d0962 0x231417e84b094ab))) (q (q (w 0x20b4479415582aa 0x129c3b64a5d91da 0x241447f88a510de 0x44f42c581d114ba) (w 0x157452a8cb111d2 0x10420aac1550286 0x387419f86df0cb6 0x1f543ef8b150e5e)) (q (w 0x21b413484a716aa 0x453c45188ed1176 0x5523efc8e91962 0x29560a1855d21ee) (w 0x228c45d898d10d9 0x453c52a8a5d91d6 0x7442c581550fbe 0x162e47481430aba)))))) (q (q (q (q (q (w 0x14a42e8841f0c61 0x31a436d88f10fd2 0x162c2ae86f90812 0x29563e982690286) (w 0x2140a98bdd1495 0x1ff447584dd0b6a 0x23bc6348a550fc6 0x157438286f90812)) (q (w 0x50c47681430b16 0xc1c24c41539176 0x1c140a9828322e6 0x54e0a1855d0b16) (w 0xcec19a81470721 0x23cc10288e68933 0x1be4634870511de 0x8160a1855d0b16))) (q (q (w 0x246c47d884715c5 0x8144888915121a 0x31a438281530eb6 0x50c2ae858b0df2) (w 0x15740e888a3060e 0x460445d41538286 0x8166be83690642 0x14a43cf89e90261)) (q (w 0x19c58384d9026a 0x1f643f287d31006 0x81442f885d10c6 0x23b447788eb0626) (w 0x23e445188e918d2 0x1be40e8840902a6 0x4c60a1855d0b16 0x35420a9cb0b1209)))) (q (q (q (w 0x4c4102c3070a0e 0x239c42283b08643 0x279c4ef87fd163e 0x336c2538a450faa) (w 0x23a419086f911f2 0x15742c587050262 0x1c1447688f30286 0x23bc0a1855d0b16)) (q (w 0x50c2ae81d11146 0xc86223892e8263 0x24bc4998e0b11fd 0x1fd2223c6a5094e) (w 0x256c75f458ba1a6 0x35d45b086008feb 0x3b740db8deb033a 0x2f8430b827b13ee))) (q (q (w 0x11dc31c48458092 0x18e42278436908f 0x9f419d444f8c66 0x233601988cc92b7) (w 0x1c420d6c5d70359 0x1c1c6554a4b8a2a 0x388c52481dc94ab 0x77613d82ff199e)) (q (w 0x3bda524c5df0bf9 0x45ac34e4a6385f6 0x9740d981e3080e 0x18243008ea5006e) (w 0x68c0f341e3836e 0x78c239801d07b2 0x177c30080a70136 0x3afc0a585fd07ea))))) (q (q (q (q (w 0x26e0db86091792 0x1ffa053c4730d41 0x165c01b41e387f2 0x1c400743d98b2a) (w 0xfe617b82aa80e3 0x1dc1fc406d80da 0x11ce66286de87f3 0x13aa2cac14f0891)) (q (w 0x1dc6ae445188a2 0xb945a98b0c8b2f 0x36f41fb4a67811a 0xf6467e43f78e1a) (w 0x105e1ae841694df 0x1ff245cc8b910e1 0x47c24f4a71956a 0x229407388a69507))) (q (q (w 0x1c1422986989517 0xb4113869a952b 0x1c1436f8125152a 0x1e7415f88ba952b) (w 0x3f04580885a953f 0x291e52388e890b7 0xa0400784550db1 0x216c21d86ad04fe)) (q (w 0x4245d088e10a3e 0xbe40e88ac914d6 0x2a3c6de8a230cca 0x199c5dd898b0cb6) (w 0x1c1436286c7152a 0x424c05385fa90b7 0x33400740a78d5a 0x33619286af0bbe)))) (q (q (q (w 0x17ec00783e91751 0x1ab40538f5b0516 0x1b1c2838b95019a 0x266c43740a78d8a) (w 0x64c4f7887510f2 0x21942e983b8819b 0x2292066c0cd112a 0x33445788ab1336)) (q (w 0x2a3c0538308819b 0x288c08c86670cb6 0x216c38286c7152a 0x204439790bc814f) (w 0x244a145c1930bda 0x33635285d3019a 0x2224066828b1145 0x60c2fe40cd8a06))) (q (q (w 0xcdc19d8d57058e 0x18ec066428b8506 0x199c5dd898b0cb6 0xe5c1658054819b) (w 0x321462486011846 0x33402ac51f0226 0x1b140918bbb151e 0x29c652885b05ba)) (q (w 0x288c08c87050d8e 0x33654a865b0cce 0x44e472826b116d 0x48c5dd8a8f00a9) (w 0x1b1c0538ca50d8a 0x199c51181190e0a 0x21aa02aca950cb6 0x228c13588d509ae))))))))) (q (q (q (q (q (q (q (q (w 0x15428188e71112 0x329414580cd0d52 0x2eec32d8dbd014e 0x2a5451181190cce) (w 0x216c38286c50d8e 0x222426b88e680ab 0x300c4d440a790da 0xa2e22489ae819b)) (q (w 0xc96378814f0ddd 0x1c145d080cd0516 0x2a5432d8667151e 0xa2e22088f8819b) (w 0x4c417e80cd0fbe 0x1b1c42d805521ee 0x262c32d8a8f0e0a 0x15654a86671776))) (q (q (w 0x91c78383f52041 0x98418480350062 0x1b1c02a8a950cce 0x1c14362850710b6) (w 0x199c5dd898b0fbe 0x336382885b152a 0x91c1218da51ff5 0x154511810904c2)) (q (w 0x196c3338a8f1776 0x43dc1454397952a 0x3341cb81311b92 0x262c32d8a8f0e0a) (w 0x33654a86671776 0x9840988dc911c1 0x1bbc19282470892 0x1540668ba10de2)))) (q (q (q (w 0x196c3828a8f1776 0x234202aca950cce 0x135c47440c5818a 0x22a2066c86d1146) (w 0x12b440a428b90e6 0x11067558a9c872f 0x22fc43484d71179 0x152333c89f110a)) (q (w 0x12b449a40558c0a 0x3a1426647059252 0x13ac2778571029a 0x1cbe2bd88ea8ae3) (w 0x11ca3efc44d08e5 0x15c2239c6df1766 0x1544477481589f2 0x313423d8af090b7))) (q (q (w 0x1bbc0a7844911c2 0x18e2432c5db0de2 0x176c1258d3f0392 0x21ce2ed81ba90d7) (w 0x294a442c2812069 0x2d5445748958df2 0x228a44fc879125a 0x39dc00748aba1d6)) (q (w 0x7a413182470372 0x15417e915b003a 0x5345ec41b9a1d2 0xf7417e84eb09de) (w 0x34005915b0a06 0x227e44f891284c7 0x2d540a980e710dd 0x22be54588b081cf))))) (q (q (q (q (w 0x24e2214c42908e5 0x23b2239c9370c7a 0x23a443688a30eb2 0x24d652288e88eb3) (w 0x12fc25e80651171 0x266e42890969173 0x27be3628abb0d91 0x58e24f8a8302c5)) (q (w 0x21b445182eb1111 0x58c0a0849e948b 0x58e2c886ee8283 0x12c224fc05511e5) (w 0x45c7fd4591860e 0x2a0e2a3804714d7 0x96c45f87bf177d 0x22723dfc9151236))) (q (q (w 0x24fc440890b0bce 0x2a2e17e8d509217 0x246c4a3890b1299 0x232420688bc9217) (w 0x23c43399102881b 0x2a56479890b11d2 0x28e2556c15b11e1 0x2ace30580c98192)) (q (w 0x44ac7fd4ab98a8e 0x151c023811717c2 0x2af68638f169577 0x239415388cf04e2) (w 0x326255fc947129a 0x23247988f3b0ba6 0x2af44a64ac99282 0x231482f88bc957b)))) (q (q (q (w 0x234a566c8bf1192 0x235446d88df20be 0xb0e1618acd04e2 0x2b242e98c951559) (w 0x12940394acd8ca2 0x2b465f287be80e7 0x194440389df1cc9 0x2f943df88d495af)) (q (w 0x23cc56b830b0f7f 0x17cc4bb4ad791e2 0x774880801f0106 0x141c10280a312ba) (w 0x20e17f8047022e 0x11c2a38117220d 0x1cc56641dd8a82 0x56c42f880b15a2))) (q (q (w 0xb1446a40738ca2 0x56c42f880b00e6 0x237a039c9bb0ca2 0x11c47880731592) (w 0x45c7fd8205157e 0x2aec02a8547008e 0x44c55e40738a82 0x248a089c947054e)) (q (w 0x41b486c42c5a0be 0x174c4b783bd0802 0x10043ab88a48803 0x44c47986730ba6) (w 0x1cc04188e911e2 0x1542a38047022e 0x1ca2039c5411576 0x9ec56e806d0336)))))) (q (q (q (q (q (w 0x247c162892080db 0x2b34478408391fa 0x11c4688083094a 0xb1655f88e90227) (w 0x15040238abb022e 0xd6c357826700da 0x1542a3898b00e6 0x13ac299847080db)) (q (w 0xf3403685071dea 0x2aec3578c131f8a 0x151c0ee8c210a82 0x1b64c5807306b6) (w 0x1b435690f907e9 0x7744c5807306b6 0x1ce2a08a8280db 0x77647584a50771))) (q (q (w 0x45e40ee804f1471 0x21b44518ce70ba6 0x150403688f111d2 0x1542a380730c1a) (w 0x3d1424a8aec809f 0xfd45e48ebf0372 0x290417e81b70bba 0xa9402782671376)) (q (w 0x11c08b80730c1a 0x27ea027c5410a8e 0x6fc740827b216e 0x166401b8ad705f2) (w 0x15402381170b3a 0x151c027806d0a82 0x1b454a40739572 0x151c55c8541008e)))) (q (q (q (w 0x9fc44241b980aa 0x17ec1ef82c483bb 0x1ab41338fc504f6 0xb0c089427f808e) (w 0x44e02388e91216 0x23ac45d87e52209 0x23e4556885f10da 0x1b432888f311d2)) (q (w 0x11c08b85410372 0x14ea162c54700aa 0x20428f85f90342 0x5e4527858d1d02) (w 0x9fc35783f5058a 0x15402381170372 0x6c2a3804f0a82 0x17d474041a180da))) (q (q (w 0x9ec85b89fb0d5e 0x1af42c541b985f2 0x2a2213fc35b0d86 0x9fc27684eb08d6) (w 0x182c0dc811300e6 0x15402381170342 0x13c03685410a9a 0x3b52039c5471316)) (q (w 0xc0c79a82b10502 0x13c1ad8073033a 0x13e2a3898b00da 0x1834036c71115ed) (w 0x172402780470e32 0x1ce6e0860d15ee 0x44e0058033134d 0x239c2458ce70d15))))) (q (q (q (q (w 0x214c4058a7300de 0x23dc6888f2310a2 0x11c38888f311f2 0x3aa0d0c04f1ea6) (w 0x174c47488eb094a 0x23dc791884b11e2 0x13c0398047022e 0x2a5c11281a28373)) (q (w 0x42dc00e827f82e2 0xa0630682fd22b6 0x1e7445d82f11145 0x69c47b8f2310a2) (w 0xa0432889bb009e 0x11c08b80730372 0x228c67688e8858b 0x23dc79188510fb2))) (q (q (w 0xb147658073009e 0x392404140738372 0x20c3df89148107 0x315448040838586) (w 0x20c2e989411226 0x1b347b390031ea6 0x11c08b804f0e22 0x6e628c8d508107)) (q (w 0x298c3fa8baf18d5 0x183402381b7013e 0x28f447542c3860e 0x19444778fe310ba) (w 0xc1c0dc42c58776 0x13c10282c48373 0xc1c0dc80830e32 0x11c08b860d00e6)))) (q (q (q (w 0x177410283ee8107 0xd40da8e790c02 0x1ab45e441b98c1a 0x20c1618a41071e) (w 0x183402381170372 0xc1c3ad8073060e 0xc1c6a8407380e6 0x22a208bc5130107)) (q (w 0x212c45b8d3d09a6 0x133402b9011158e 0x2ef411e863b1b46 0x3c6440c83e9001e) (w 0x264a0dcc047006e 0x6e401983ef1ef2 0x17f42fd81b103ae 0x2ffc47c41b985ba))) (q (q (w 0x44c2b3814f031e 0xbf447b8dc101ea 0x1ab402780471aa2 0x2b1a07ac3f50bbe) (w 0x48447888a30c86 0x44e26680571a52 0xe4408985450791 0x6e435685dd01ea)) (q (w 0x11c29e88f70e22 0xb740278dc1022e 0x18343628d5105fa 0x14f403041b980e6) (w 0x370408b860d008e 0x39e211ecd5105fa 0x6e401a81b50946 0x6e63068073047a))))))) (q (q (q (q (q (q (w 0x44c127840313ad 0x30bc12e82090716 0xfd429e88f70e22 0xb347658e790d5a) (w 0x13c0238035036a 0xbf416e8dc1022e 0x1cc30686c51aa2 0x3d401b41138372)) (q (w 0x1244249871081eb 0xf8c30081d90836 0x3c70084cc83b3 0x194454f88508413) (w 0xd8414988e4847b 0x194411e84192136 0x2d6489c8bf71bca 0x8241ff869d0c76))) (q (q (w 0x1b1402788f70e22 0xf7c29e800f008e 0x17ec0d381b103ae 0x76407a8a390bfa) (w 0x45c02381b90226 0x13c6e0860d0d8a 0x1cc6a882fd05ba 0x2b8458e8e0c81eb)) (q (w 0x21b447788eb011a 0x11c28588a311f2 0x68a089c8bb09f2 0x7a40f38a4904be) (w 0x6e645588ba8347 0x1ce43ce885f1781 0x15cc04688351c1a 0x23c443688ef11d6)))) (q (q (q (w 0x6e408988bb11f2 0x13c27c850b11ee 0x69c0db88a3008e 0x44e07a8073022e) (w 0x76630682fd04fd 0x183425881a30e21 0x23ac67388268347 0x23cc47c88e711de)) (q (w 0x1a6a104c0471ea6 0x3a720efc1df22d6 0x82400e81e504be 0x68c360820903be) (w 0x13c02381131492 0x7428584f90c1a 0x1cc08b80f50a1e 0x44c38c806c8227))) (q (q (w 0x11c30680f50a16 0x1912036c073009e 0x13e410c40f58e22 0x68e03d8ca28227) (w 0x40b207ac04d01e9 0x13a45e141df829e 0x6f44fd41e59dea 0x9ec2cd87650ac2)) (q (w 0xa1c4ec420985f2 0x33540a79135050a 0x8f6283895d07da 0x44d20f2c56103c9) (w 0x7940a7823d0d5a 0x141c66a895d07da 0x17cc8a941e585fe 0x172c59e423d87ea))))) (q (q (q (q (w 0x93e18285070b9a 0x28e404ec09d07e9 0x9fe305825d9a4a 0x225a142c6f90d89) (w 0x11e44da42879f86 0xc941c090430892 0x1bc488686ef10ca 0x64c57242938bb6)) (q (w 0x12b42e982c384d2 0xbc61ae8c1e858b 0x112c4248da30c61 0xe4628986ca86c3) (w 0x2ca21ddc07b09cd 0x4fe00f813f049e 0x20e407d89df1295 0x176c3f6896a81f7))) (q (q (w 0x1d410f883c849f 0x1d60918bbb0a8e 0x28421e6c4a50d61 0x1a02129c1cf04a6) (w 0x15b443a43ef92ee 0xb9445d43f590ee 0x24221ffc86d1112 0x2ba1c3ce33070e)) (q (w 0x2e7427540af9baa 0x23ac73486d08803 0x290c49a441991ee 0x21dc1fa8ce88923) (w 0x249a1fac88110de 0x1256499893d0ad2 0xd401884490ca9 0x2b600480ac8947)))) (q (q (q (w 0x3f2055c0090155 0x2c07e40098012 0xe601c800e8017 0x3a025c04b001d) (w 0x3cc007405180a2 0x3a6074800e81e7 0x1fca007c0ed001d 0x9ec4ca40ed9dfa)) (q (w 0x134e8b1804e81fb 0xfe2084c7190211 0x3cc5bc43f984f6 0x139e138875081e7) (w 0x15d22a2cfc52191 0x3adc42245618566 0x162e6808a168aeb 0x3dca1f9c3f30979))) (q (q (w 0x177c7f940e981d2 0xf64379458d8bba 0x1bf42cec3871c66 0x1a943548cee8b93) (w 0x9bc02f829c8b97 0x279c01f8d688b9b 0x17d62bc8de8807f 0x180a32ac579209d)) (q (w 0x170c72b44e989d2 0x2c8c30583e508a2 0x140c50e801b1a22 0x6dc07682da88a3) (w 0x1b064ef8bc08d03 0x172e0c685cb0eed 0x1fa366cb2514a1 0x13e48aa82190372)))))) (q (q (q (q (q (w 0x8660c38ace80ff 0x372226dc4db19b9 0x3f1435747298dfe 0x27240a580ac8ea3) (w 0x2cac35740ad85a6 0x2b23abc27b216e 0x2b617c827b037a 0xd923dfc63f155d)) (q (w 0x27c01681650e0e 0x35c1158405167a 0x1ec1dd8bcb003e 0x9ec08b8513195a) (w 0xfba0b2c2f9100a 0x142c4e343ef8bb6 0x20d628c8d40904f 0xa0241ecea710c9))) (q (q (w 0x1c1c46c42818b36 0xb8c1348138908b 0x1acc5048bf290cb 0x3ff40a2800a910b) (w 0x22ac0a280089157 0x9c41738960828b 0x22de2c18dfe9157 0x1a8a46cc3af1bcd)) (q (w 0x17ea351c3eb07da 0x29d204ec4ef013a 0xbe402448df963a 0x240625387d68093) (w 0x6cc16684070d39 0x3afc0a58037048e 0x3a9407686071792 0x6dc3004407836e)))) (q (q (q (w 0x177430149098c12 0x242e5788f7b05a2 0x25ae5d183d90ddd 0x11d4526496f8e06) (w 0x28c24bbc6ff0dde 0x3db47b949938a26 0x44c8aa8060932b 0xbdc5b440618c26)) (q (w 0x269e22b8dda8227 0xda4e4c3010345 0xf6e5ce8f0307b6 0x12b42bf861f18a5) (w 0x27662ee8f7a93af 0x25aa4fdc5db16ed 0x18944034a098e02 0x1c042dd86f28c4b))) (q (q (w 0x21d4032890e8b77 0x39644f88c3490eb 0x3124f8c3bd0c86 0x28461b486e1054e) (w 0x223c43c863d1055 0xa9c28a851910de 0x282437084ff0a16 0xb74508482ba21a)) (q (w 0x16ec27f850b0a32 0x3622447ca09221a 0x220a077c28b01de 0x199c07782e505c2) (w 0x223c258887b1056 0xa9c28a85190e02 0xda437084ff0a16 0x28244dd910d0b76))))) (q (q (q (q (w 0x1464023875881df 0xb7402a8a090a16 0x1c041c380ef2066 0xffc06240ef8b76) (w 0x23c44f888f6818b 0x142c02388e711d2 0xa2e28a910d09fe 0xc3c37082a70189)) (q (w 0xda4504910d01de 0x13fc28585190b76 0xe1453740c58e02 0x316062828b0b76) (w 0x24cc49789e31259 0x12b420882c281df 0x11c4e380ef1ea6 0x2824468910d018a))) (q (q (w 0xa9c1a188f081df 0x3bc02a88f30aa2 0x228c267910d0dc2 0x3bc16f88a281df) (w 0x23ac380816281df 0x183444440ef81de 0x3bc145c0c511c6 0x278c47b40ef9176)) (q (w 0x282446888a311e6 0x1b2416e89c70516 0x2e42145c701018a 0x23c2172cef9064a) (w 0x1c0407782e50516 0x282446890d1221a 0x1bd4217814081df 0x31430588e28283)))) (q (q (q (w 0x23ac1cb88f08517 0x5042b388ed10da 0x2344023910d048a 0x31451789bd12d6) (w 0x22ec14580ef0e02 0x3bc38080c5145e 0x13b2062c70102c6 0x1d3c47c40ef94ee)) (q (w 0x214450387911836 0x504326909a8283 0x23444dd86510046 0x3f6a011c2dd11e6) (w 0xdd414f41418d26 0x1d3c828868b0c82 0x201c51289df1046 0x378c4b18163869a))) (q (q (w 0x64c67388f1069e 0x2d2413488890282 0x23e445d88e71146 0x23cc874802305ba) (w 0x13fc48b86cb1bf6 0x8e48b88f7018a 0x107c74d894f11d9 0x336431c863b1bb2)) (q (w 0x164c82180c720b2 0x13ac27785670b0e 0x13fc7ec816907d6 0x58c1a7414183ca) (w 0x64c13489630b0a 0x22244518ce711e2 0x5047a988e702c7 0x8c11e88f711e6)))))))) (q (q (q (q (q (q (w 0x23e20a0c2dd09fe 0x50445d428b818a 0x5120a0c1e50516 0x3c6406d8339022a) (w 0x180c2c385c520b2 0x5a41f58df71ede 0x58c1a78fd9067e 0x228c326819305be)) (q (w 0x28445d88e71112 0xa2c0a086c901de 0x8f400f88f311ee 0x31401181e509fe) (w 0x8c30680c52032 0xeb42c7843a81b7 0x3f641f584eb1902 0x137c26983cf0a42))) (q (q (w 0x2342077c70709fe 0xa2c07788a3123a 0x8c06d823d0aa2 0x2c5c06b402389fe) (w 0x1a9416080db810a 0x1e7468a85eb038a 0x23a41de880b0fb2 0x45653288f681df)) (q (w 0x17ac3e486a501b5 0x202c3ec879d01de 0x23a432683bd022a 0x239c44488bb11ee) (w 0x1c1c468830511e6 0x7c0f284ff14da 0x23e4011914d0c1a 0x86426140db818a)))) (q (q (q (w 0x239c52383bd1a2a 0x1b44428880b0fb2 0x23a4326814304fa 0x8c06d830511e6) (w 0x13fc536870711ee 0x27fc75c40db8046 0x36c78485bf0a9e 0x13fc0118a6d229a)) (q (w 0x17cc1f587508047 0x133478f8f7e81b7 0x1a4c7e2854f0792 0x395a077c0db09fe) (w 0x1332077c0ef0b7e 0x50674290bf0792 0x13fc72b84ef0b26 0x28bc2a780db02c7))) (q (q (w 0x8c27f80ef0c8a 0x7167108e3e81df 0x8c60a85f307d6 0x86627f864501de) (w 0x27fc01485f30389 0x3bc01182190742 0x13fc3b041c58c8a 0x3fe20e2c645038a)) (q (w 0x34fa10cce051c42 0x154c10c84cd1bb6 0x13fc07780230a9e 0x395c2c9858f006e) (w 0x153c0b1429f838a 0x58e01181c5053e 0x71647b8f531f59 0x3ae405e87350999))))) (q (q (q (q (w 0x16fc2a78553136e 0x8c27f80ef02c6 0x3be0d88196817b 0x35ea0b1c6fd12d5) (w 0x22620cbc569196a 0x397c34e429f84f6 0x14f40a142e58b8e 0x21b41ff84e6869f)) (q (w 0x234428589571b82 0x22ec2b988ef069e 0xc14273886c870f 0x374c16043cf85ba) (w 0x21b4562808d07a2 0x17441e786cb0a32 0xe1c47484a50e92 0xd3c46888bb04e2))) (q (q (w 0x1f943ce857311de 0x23a443986ae8583 0x9ec527850b0a2a 0x23bc479880b0582) (w 0x73c32942c18ae6 0x2344160885110be 0x23bc2a088f7069e 0x23cc2b985810b06)) (q (w 0x28aa160c8eb11f2 0x33fa1c3c6790afa 0x15cc26043cf895a 0x34a409044118ad2) (w 0x134e3078a968983 0x10d41f58a6108e1 0x176c3578fc503ba 0xfbc1f587ee8a9f)))) (q (q (q (w 0x140c037458194c2 0x13e436888511016 0xbcc48845bb89fe 0xbce36888510fb2) (w 0x268c1a282eb0535 0x23442a7906d115a 0x16ec179892b0286 0x141c43b89110a06)) (q (w 0x1b4442887911126 0x24e432684ff09f2 0x15b424042eb89fe 0x230c4a642f38bea) (w 0x1b4410d82f3113a 0x1ff442883f50daa 0x279c3ec89df14f6 0x129c25e87d50fb6))) (q (q (w 0x22340f18a2085e7 0x78e179887104b6 0x38b412dc2ed0ff9 0x239c0f190c70916) (w 0x140c28384ff05d6 0xef448a42f389f2 0xbac47381e305e6 0x13e4281850709fe)) (q (w 0x1b3c27c832083c7 0x78e0f1850311fe 0x1482175c3bd1869 0x1d5c0bc42f38e0e) (w 0x144c20281a282f3 0x15bc4e741a3860a 0x21b45828b1f07fa 0x21540d18b6f1006)))))) (q (q (q (q (w 0x294424588e910a2 0x23b447385d3154e 0x3d4c47b8321803e 0x19dc47783fd9112) (w 0x1016305860d0cea 0x222447b82111145 0x183447984050423 0x314195440591e2)) (q (w 0x339c1524405880a 0x28bc2144405880a 0x1be4062804f0a3e 0x228c13587228a43) (w 0x222447988ed11d6 0x13c290817911e2 0x2fd41bf88d1173a 0x182c5be86f91c66))) (q (q (w 0x23a2290c60d080a 0x15be473848b198e 0x2a9a2ddc0c511de 0x2484687890d0c7a) (w 0x32b447685bb11fa 0x2e742908c7311e6 0x1be45be804f1c66 0x2382290c8f9080a)) (q (w 0x171637c85bb83a2 0x12b417082691bad 0x23143aa88ac8b8f 0x17d64958893126e) (w 0x18f425682c31145 0x23c67842c38ba6 0x83c26e85ed0e8a 0x1fdc3b788070766)))) (q (q (w 0x220c134874d162a 0x19dc31e85d30586 0x23c42568b7d0ace 0x1174475804f0bea) (w 0x148430680c50892 0x23e437c832516fa 0x1a429088bb080a 0x112429085bb11f2)) (q (w 0x101437c832516fa 0x2292107c8f9018a 0x23f43e788bd058a 0x241447f89031116) (w 0x587 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,56826403581735156210996945932777668632),(3,2878016373708952977426),(4,981874339568910491),(5,981891931754954907),(7,873801142919995547),(10,64473561576999749432685049346540142616),(16,756674562896650293),(17,9187559536327413792921),(18,217708402933788),(23,222656339492894),(28,13020446739),(31,1878069770197835800),(32,12654718649889257062408),(35,2089179),(36,136905372393653),(37,106663500800149),(38,1139547609352544425),(39,139104932937947),(40,106664641708183),(41,128650981294130),(42,16980582641),(44,231462901792818),(46,4464535452037144838166),(48,5152348606313134148576962541961385),(51,1531270608053510173),(52,2089050),(53,4685981949314378358857),(54,136904902926505),(55,107603253436822849469349984),(56,873797844385112213),(57,1121524964774281385),(58,9335011870834148286613),(63,5050916743395823443886682949017725),(64,116558635663509),(65,136903694557337),(67,136905372377213),(75,1080956278068961333),(76,873787398823288983),(77,72844938797244955913240745),(78,1044953875235782809),(82,9408884423219159163049),(83,7379454317789807525941),(85,819744752983539863),(86,9187442419645075972248),(87,1017931175744962711),(89,963877534856102039),(92,1715973724824395870),(94,9187559536327413899464),(95,1153058408301404313),(96,1053944579600883794),(97,1873567271558668382),(98,17114800353),(100,9187523502032635371688),(102,7822230218754163810345),(103,28412966809694825110355993),(109,128107534672053),(111,27505866598602031528951835),(112,14020088487208259321883),(115,7221379690669637288625360505315381),(116,58639470021870316919373972),(117,1860088912765796434),(118,110513200980137),(119,70126036267705661620773000),(121,8633950029289935356063),(122,628948804444726303968747757737),(124,579420619274494026695689256985),(125,113945944534676807986372693),(126,968378385771700377),(128,76472601789873624123146395),(129,1032535693074685862486204670002),(132,1144051210724737205),(136,12765570287405265018909),(137,7859159752747676745881),(138,28187787372),(139,136903493230745),(142,9445818462457674088621),(144,76169337240741745947525269),(150,11437233557518980227103),(151,210015244001311),(152,1121519466746175657),(154,1558297154224300058),(155,12617996332616565383199),(156,115463853326510728799469599),(159,75263491484806059574755481),(160,534854479798351159825108500631),(161,136903896236219),(162,119857237680279),(169,12544866943991743733845),(170,77380440014872044637741225),(171,1585320401456832537),(173,1720444884228071486),(174,55617340025842873998188680),(176,8301940156211544694937),(177,140204712927419),(178,9187437917694850408601),(180,15772115107),(181,8670879544034813395106),(183,1531270608053706825),(184,1121496923871936648),(185,1085478022793183390),(187,1053937981793280162),(188,1121513417486016680),(189,819750801170038951),(190,544997684500103247),(194,8338730055520220381347),(197,136904969674921),(199,70729171052474814881349786),(200,1058470169394167970),(203,106398090135932982180126741),(204,8560118012049813168264),(208,75264487762131519515844820),(209,9187487472134024011912),(210,92369178271801),(213,1032467685463210234991723560981),(214,1324112719359836199),(217,72846340749794557503545480),(220,100067638968377),(221,1603410123627044949),(226,76171182126821598057398292),(228,963883583579685063),(230,11437233557518980341782),(231,1720444884227678255),(232,139104932552885),(236,9187302806406554730632),(238,1044959372793782451),(239,1044959373330858175),(240,8375650571313321672852),(241,628948804444663249725673504893),(242,136903627563161),(245,72846340749793457857699976),(251,15680241429891399819337),(254,846779545894019226),(257,4612194985665668849737),(258,136903627448473),(260,75263565325829948122243224),(263,5050914273258880512128569595256905),(264,1135006073419079787),(268,65289927250953363277414549),(270,563009333156814868),(281,544982289659535380),(282,115463336817676664395079716),(283,959373384130699413),(285,10256777031044749778965),(286,1049463522244354201),(290,136905372737717),(295,129206173876410),(296,107603031922717144818294820),(297,38387564232380471254048809),(301,23690453105),(302,127557778874521),(305,9187446933141247565976),(306,107603032030833776471711840),(319,136903627710617),(320,1121514516997546136),(322,1148557009912398040),(323,107603253139530841525674037),(325,16711950462),(326,15570641059),(329,77380661416339373246824616),(330,36573142359167619555549221),(331,122060086517846),(335,1121499673590669460),(336,12618144953603627589702),(337,117110404980885),(338,1794174),(339,117661972283475),(351,767587508751158529750236323878),(352,628948804444726301219901317215),(353,4868357726709139735996823921557576),(354,32644945142702160099057705),(358,110514207580329),(370,72846488539943571008348328),(372,100063678767129),(373,1603340848153141321),(374,27985420401),(376,76471347307690522244784276),(377,1139547610694820027),(389,1603391426090852437),(390,15680813449722412572742),(391,140754199945385),(392,1630372891680661578),(394,1585377027581288542),(399,1135030266031079597),(400,186344384194018266487372055705456574784485818781515817),(402,17181958303),(405,139654084771951),(408,12618009845614806229017),(417,4169446090902021226537),(420,208915598368797),(423,136904298946747),(425,112162871140533),(428,139101912670395),(432,76171182131347190133096645),(433,1058465773025386659),(434,138552223965370),(437,139103321956533),(438,15680813449723218821190),(440,28714792440736857998065692),(444,2877975834164675854366),(451,4686017992405652463672),(453,139650796044470),(454,1121514519010992287),(456,1121523864859771033),(457,118789505945952442181124114),(459,32342234072452586625490969),(462,1468227909583437895),(463,445897599628140562),(466,1860045475479511093),(472,136904366022857),(474,119861129764959),(476,3615944689498932527129),(477,959367338091905177),(483,109964384469141),(485,1148557009039925429),(486,1860056470931546191),(487,544989437089210418),(490,12618144951404268740681),(492,140202833862830),(493,9408807868623234646169),(499,17114521783),(503,15772172471),(505,12544168821176234745927),(506,871586563301899324038883508248),(507,9445872513349985247413),(508,846777347407585433),(510,188591534550621345636895494589649070396604424758345774),(511,100066833662009),(512,1148536666665304238),(514,9298280541413929984111),(515,8892393603553331437737),(516,119861130461267),(518,107603253436809653315608630),(519,1531343734435389460),(520,6510338135),(523,9445872508402115453085),(524,1135024761089990724),(530,7343049350197241128486661276581930),(532,5192923328738889292980019365626036),(535,113812272791734),(540,1085497268139065425),(544,1153060609002741947),(546,188572083331140),(547,9298239996920372830291),(548,1008928926440472734),(549,13624737989),(551,8670987648019868434602),(552,9187559530828915974296),(554,15570870467),(562,210015244394575),(563,57496048243611211470866455578490322997),(565,100065961246871),(566,7748727318113949510539879071154242),(568,909835989534924979),(569,1080992568462647392),(576,7748752016769568874154656165888030),(578,129208187281589),(579,123710025162926),(583,33852911673072115048103966),(584,1715988016461922357),(586,9298167939327274745951),(588,76773726363573865208463530),(591,16980582512),(593,1148541064644583599),(597,1878054926387961875),(599,136904969740457),(600,140754199969961),(603,4685981960310501392457),(605,1540292101295194191),(608,76169337240741745947508885),(610,633898146455044651937011450024),(616,7527113854721228750996),(617,7416419880579802407048),(618,14315105791298295660616),(619,3136315827835799674905),(621,1153060608600088757),(623,1153060608667295931),(626,1139547610761928891),(627,93696436884974090198638617),(628,1017936125761994903),(654,1139547610493493461),(656,75264487762136464901521519),(658,74961665957369359715467414),(666,213312839983132),(668,508966687920586770),(674,7158165462447820128407),(679,9187537015030742155445),(682,15772115125),(686,138553499271380),(687,122609976205402),(688,11438125272444625674278),(690,1139527817136480450),(695,7822320269307241259095),(696,626462949805720937454579925144),(698,9187383873399810334889),(703,4612172458870298001482),(704,75264303290184433745428663),(706,1603343596931948585),(709,427445830382119131187872109894350653554741),(710,15234949269),(712,140754199847065),(714,1008928926440472767),(715,7969822201690302128264),(717,1121514516997644457),(718,140754602959031),(719,9334971342286396809370),(720,12987079847173117665353),(723,1144037465621479638),(724,1135017065582338117),(725,1058463023441027221),(727,75263897380730225351139464),(736,1121523865665396945),(738,9408979025200686743733),(739,29622040279827086051811353),(740,140204712927415),(741,1878047777616207907),(742,11363577186163292930067),(743,9445872475962764271764),(748,208915598319661),(754,1878069769795158066),(755,34156102444240946027896857),(760,1148554806459539631),(776,1121528811856789657),(782,113945944462624711506616402),(784,1135039063197647016),(785,5192925807338349787886167788314709),(786,7241092607957234299240854713942075),(788,11437526295343385714710),(802,1153058409375523029),(803,195720250826797),(808,139650460467263),(810,1720568580225638431),(814,132507057873052),(820,8458710693676141160942627250126917),(821,129205368479907),(822,131957302050973),(824,138554573168812),(832,905327990988415126),(836,124824616492546812467724306),(839,1540282755446382662),(841,127557846098115),(842,1044957173770666137),(849,1044953324405858455),(853,12544920997088782680149),(856,1860056470931521615),(864,1860056470931300383),(870,37783101264018666808844313),(873,12618536833298038194270),(876,1017924579950624963),(898,1144034166481862739),(902,1153060608600187068),(906,118761551667348),(907,213859441066002),(908,136905372377257),(909,216058464321554),(910,1139539913509134509),(911,218257487577106),(912,117661368910023),(914,224855362748446),(915,27985420396),(916,1148554810351870121),(917,202866405654608),(918,25692699203085725853958164),(919,117656267776091),(920,25703719025),(923,213310356422684),(924,114852638899395477320933406),(925,220457316237342),(926,206720266993785),(927,222656205258780),(928,213860246470686),(929,3416427),(930,217708537167902),(931,233103042428978),(932,231453774987314),(933,1148557009375371445),(935,1030031402612367521627907743794),(936,15168192693),(937,208915598368813),(939,117110270763157),(941,136902688047257),(943,3350807),(945,3514649),(946,1121500773102297254),(947,3186971),(948,119855291031639),(949,4611956265194912890900),(950,495210171447647958633208520729),(952,136902688039065),(953,1765429197884588056),(955,229253677752355),(956,572017631923200022),(958,8892344063958369771673),(959,3481897),(960,3219755),(962,4612122919273658540085),(965,1517740015546105896),(967,3416373),(968,3449141),(970,626472924181656554385992753177),(971,15975132598552018321428),(972,3383607),(974,3449143),(975,1540282755446251587),(976,3547447),(977,186922681409555),(978,3383611),(979,3416379),(980,9371954918371161071774),(981,27506198594956063894962201),(982,3383639),(983,15571017923),(984,3383643),(986,231452701007907),(987,3252549),(989,3252551),(991,4612194984015663185993),(992,4464553463685130420277),(993,1914069978505052168),(994,3219787),(995,2892123),(996,11437553315291949621270),(999,1053952271551668296),(1000,3514715),(1001,3416411),(1003,66526158405705),(1004,3449173),(1006,26297272793357482698620953),(1007,77380587570810236207530187),(1008,38386752472045791952150553),(1010,3449175),(1012,229254751731762),(1014,129207784521901),(1017,13020618931),(1018,8560181064094803370134),(1020,1148521271623344298),(1024,3023201),(1025,3514721),(1026,136903493492920),(1028,544994935116857380),(1029,3449189),(1030,6936791021113813442668),(1033,3383659),(1034,626472923443732758145271251096),(1036,127558517252303),(1038,6789217068525479542932),(1043,136905372737749),(1044,11437373172956055117849),(1046,4169401061505367711817),(1047,1558297154224316442),(1048,11363757331797856657449),(1049,9298240006267967471818),(1050,1139547610493493401),(1051,37782916629923850497703956),(1054,1153061708111806650),(1055,4612194957624632320041),(1058,139104932864201),(1059,1058470171139170474),(1060,9298240006267094999235),(1062,1540282755446284355),(1063,1062978719843754157),(1067,75264487717090575037046920),(1068,1121515066820485285),(1069,16980287584),(1074,115463853326546462927396895),(1077,71032288036674498922471599),(1082,8043735262827290992661),(1086,123709958054089),(1090,68727597342749),(1091,1720507010997280862),(1096,1153060608599883932),(1098,1148557009912258747),(1101,12618392654881936302105),(1103,102767328725371255000334442),(1104,136905372737689),(1109,4464593996081776746537),(1111,107603253337730461379420212),(1113,139104932815035),(1115,14094852773211485650975),(1116,102766516987534226762645557),(1125,209465488687166),(1126,139651869827254),(1132,108310016311332),(1135,11474446824332170059831),(1136,1153061706232447158),(1152,66526561083465),(1156,132504440201385),(1157,968382784355098775),(1166,1121524408843198517),(1178,1531340431739732021),(1189,210015244501039),(1192,15704498297),(1194,6247190154822971281194417232568344),(1196,8375718130255870181526),(1197,846779546430947482),(1198,972895730301067417),(1199,129758144274627),(1200,544994384287301682),(1202,4612194984014857781316),(1203,215509513912350),(1204,2877989338365145890834),(1206,1008922878186094661),(1207,140203907621051),(1208,1720444884026351671),(1209,139104127639708),(1210,1135030266031079613),(1211,1148554810352083131),(1212,6161757490262521077810),(1213,71637488735172821102379162),(1214,2804202360970796040210),(1215,25692477869176789232009237),(1216,572007186294161470),(1217,216059135492124),(1218,2878034374362090684444),(1219,3121521),(1220,1139541013624758459),(1221,16980336812),(1222,3468379745757912539161),(1223,572007186294095894),(1224,1925298),(1225,1153058409979486361),(1226,66195846802872544347209876),(1227,93694961032856553415655449),(1228,3481957),(1229,230914354790580),(1230,855786745484255386),(1231,140202162479263),(1232,186926976639058),(1234,1531271707766464541),(1235,15235350725),(1236,140204713058526),(1237,140201558532283),(1238,963872587053187123),(1239,140204444623070),(1240,1085496717980688557),(1241,1630365194897940522),(1242,129206173786275),(1243,1121518367436087446),(1244,26374594578),(1245,102266796671027),(1247,1148540514956026025),(1248,8080633275471568978074),(1249,11363757331797856657444),(1250,15772483750),(1251,136905372737752),(1252,554662427453237772982267617416),(1253,132506923229353),(1254,968391031363518614),(1255,179775386009630),(1256,3137879),(1257,118211795820694),(1258,132504641650854),(1259,309518561497818031448925069362),(1260,1022435325195337879),(1261,3088753),(1262,1711499812279844989),(1263,3383679),(1264,25703686200),(1266,1121523865061073065),(1267,3416405),(1268,12986944728737325310021),(1269,66526158405700),(1270,4464621033075992297528),(1271,77380440019371244205277336),(1273,14093884491596361850967),(1274,3514709),(1275,100617462030486),(1276,9408686257138100986029),(1277,15772115127),(1278,986406529182982294),(1280,1720444883154198590),(1281,1153058408234655928),(1282,1121523864994226360),(1283,3416445),(1285,122060220686486),(1286,4464621033075925188664),(1287,1121500773102297238),(1289,1139515171880214682),(1290,1144037462735388731),(1292,8560262144832692625603),(1293,210015244378174),(1295,3449209),(1297,139104396091548),(1298,3416421),(1299,11363577185613537116185),(1300,1013430327178879126),(1301,572023680512278584),(1302,15704399981),(1303,1153058408301519029),(1305,123153825914971),(1306,113262516822174),(1307,69827109437502),(1309,140754602877135),(1311,1148521271623344282),(1312,127558516924585),(1314,98967322034233),(1315,14631469139),(1317,77682855991273380330021065),(1318,140754602803387),(1319,1121523865061089461),(1320,25502392433),(1321,140754602877115),(1322,1139547610023387289),(1323,8707921653169563066538),(1324,1558298803491758106),(1325,12987016787982039982112),(1326,7896026217646117339221),(1327,855786745685713044),(1329,7010586999661312336025),(1330,28186746988),(1331,314465182945350330044173852697),(1332,15772483782),(1333,76775977033004387233333416),(1336,23690453099),(1337,3481969),(1338,14093884482798926389303),(1340,93700089840237626924662839),(1341,3481929),(1342,69827109306430),(1343,8389599292),(1344,544982289659494420),(1346,968391031161823382),(1347,1603468390025469988),(1348,1053964373293850778),(1349,136903694672041),(1350,127558517186755),(1351,130307833209004),(1352,127558517186767),(1353,119860593516738),(1355,8560118013149794607240),(1356,819753549076562071),(1357,139104396091605),(1358,1153060609002741948),(1360,264946674236744959268122492955),(1361,136904097587401),(1362,4132570630348928827422),(1364,27986313341),(1365,23958888556),(1368,207263646760980),(1369,1121514518943965352),(1370,27985420395),(1371,1603340847549161545),(1374,628946083328470333853975330866),(1375,5152326321276437879006992463741054),(1376,124258304442537),(1377,11363460092572981239833),(1379,6862751804750760943636),(1381,13624697010),(1385,195720251088973),(1386,534984030597854537199767975508529161715771),(1388,1603340847549096009),(1389,13577312605488510935113),(1393,14093884491596361900119),(1395,1044926381538812015),(1396,3984938119419493163028),(1397,1148557009375559868),(1399,195720318378020),(1400,13289054371),(1402,186922815889428),(1404,9187302805307043135638),(1405,210019539738718),(1406,8560226109437798056007),(1407,1720444884228071518),(1409,1585320401255981136),(1410,12987016787981838770249),(1411,186922815889476),(1412,855786745484386458),(1413,186923084324937),(1415,1751970081485447198),(1418,227055728476210),(1420,15839617226),(1421,544985588395606036),(1423,1585329197751713865),(1425,1121514518675529864),(1427,572023680512303195),(1428,1153058408234393753),(1430,614082641722238621718240624804),(1433,15532581896262875619353),(1434,126951526295940548000292908),(1435,68727597793336),(1439,68727597834296),(1440,127557174583454),(1441,208915598368821),(1445,208915598811243),(1446,4685896365526550503446),(1447,15168102581),(1448,2877899259225504448536),(1450,1531273906789720089),(1451,139101912670389),(1453,218259165700130),(1458,8191322749861524390040),(1459,8338856175003363696798),(1462,122060220833993),(1465,136904365760681),(1467,15168135351),(1469,563012081533206601),(1470,140204713124062),(1472,1603343596327903268),(1473,11363464597822077575204),(1474,23576045938027306682605586),(1478,1017920730653180084),(1481,138552223965364),(1483,186930399240277),(1486,140202699579566),(1490,1044948376536735902),(1491,70125925762904697058353310),(1492,77380144830938067863404720),(1495,1144036913717919918),(1496,554662427526912150489925845128),(1497,112712626946228),(1498,12617996332616565530703),(1499,106398090135930782821769248),(1500,16980385964),(1501,16980287660),(1504,1720444882482815007),(1505,104465886896278),(1506,1720475121737383995),(1507,11585127268431583174682),(1508,855785096552530089),(1511,1630397080936497259),(1514,8191327264457543295155),(1515,1139515171880214698),(1517,6973441285741611827262),(1520,136902688022681),(1521,1153058407294771353),(1522,1053958868621434964),(1523,1540300897656692806),(1524,15772205222),(1525,15771942983),(1526,1720444883153936415),(1527,1720444883153903647),(1528,11437481256048577101871),(1529,208915598319645),(1530,140204713124030),(1532,9335110951675620638893),(1534,8560302678328850587844),(1535,6863008549516704981086),(1538,124259244040358),(1542,855786745887121577),(1544,15772237994),(1546,118761551593629),(1547,76170591758970140204040388),(1553,15570878659),(1555,7933059332228681064584),(1557,15772180658),(1558,1135043461244174488),(1560,1720444882952609847),(1561,131957099831405),(1567,1720475121737252923),(1569,1720477324451766366),(1570,115459278781731209726378008),(1573,140201558532279),(1575,1085496717980811420),(1576,1085496715363246236),(1579,89464975092337560468619289),(1584,8634080632029593223327),(1586,1062978718233125037),(1588,1144037465285902431),(1591,98967321780281),(1592,1540282755714834454),(1594,445899247150415890),(1595,3136257265096450080786),(1598,1121515067961442473),(1601,567647814427716996337675647043353148882962),(1603,1139543212648317130),(1604,186922681647181),(1605,1765480878152605755),(1607,337809559236395026),(1608,140754200207561),(1609,2804103275731411501080),(1612,4685914399168258334775),(1613,421968579764885573702909716409178833223698),(1614,102266125508775),(1616,544994935116832809),(1618,1153058409375260825),(1620,1270046982970499095),(1625,140754200436920),(1629,26106159122),(1630,38386272807148185243189276),(1631,881451695461622613919794446364),(1632,10330856755609085313032),(1637,6863008520379243937848),(1638,1004406083547381919),(1639,7932955736791659724953),(1640,1585320401457225801),(1641,140202632241327),(1644,129758144192687),(1646,1153060608600088764),(1647,115463853326510728799469615),(1648,1121514519010205719),(1649,6198790602642570936341),(1650,14227824723),(1651,131957099847791),(1653,213860716535842),(1654,1531333834669989941),(1657,70730351788226114873680031),(1660,210564865810485),(1663,66527030820914),(1664,11363577187812761837597),(1665,13504102090495597592622),(1666,1540282755446382614),(1667,129758144077987),(1668,1458275),(1669,1720568580225638479),(1670,11274723365),(1671,128657222557782),(1672,140754200223945),(1675,118210856075422),(1676,15839617194),(1677,544982287914541075),(1678,16980287578),(1680,20106297634198736015212106583418060828),(1682,118210990121110),(1683,75263712913305982071062686),(1684,98966449619093),(1686,118210990366873),(1687,216059739791394),(1688,9372026982012914884704),(1689,12618144956902162472982),(1691,8338820134110173135010),(1692,132506319511753),(1693,9372026982009962094644),(1695,124258102993071),(1697,229256563482677),(1701,90069069184355891866329122),(1703,155585995964444),(1704,136903694680233),(1705,1540282755445907475),(1706,22972025781609006702493714),(1709,1540282755445858323),(1715,5152311451789907329214400867582106),(1716,186923084324884),(1718,1139513522209980564),(1720,12617996332616766644249),(1721,140202632241335),(1722,131954214576300),(1725,1540284404982276118),(1726,1720444882751512638),(1727,13577704420305493917793),(1728,1540300897656692758),(1729,1540284404982276166),(1730,117658147291287),(1731,140204713058494),(1732,4746613749671752969906445811007544),(1733,1153058409979584713),(1734,1387139475112747028),(1735,1585336894333050960),(1736,75262569062031781549850772),(1739,572023679639838782),(1742,66527634800690),(1743,1720444884026613847),(1746,104466155389085),(1748,12987079847173117632589),(1749,544997684500004920),(1750,76171071450858006582247596),(1753,127558516859049),(1754,132506319184041),(1755,139104395993275),(1756,1085485721992110233),(1757,7859159754946901352601),(1759,136901614280841),(1760,136903694655657),(1762,13020651699),(1763,1153058407294886057),(1764,1153058409979240617),(1767,15168135349),(1774,124808798503109),(1775,68727060840516),(1779,66527030706212),(1781,64079857656643871470452887),(1782,66528037658660),(1783,32644613074284487991795737),(1784,1657386792527847503),(1785,1720444884227645487),(1788,855787295844245531),(1790,38388006945224995593953350),(1794,878300893853974677),(1796,188572821504050),(1797,563012082405646409),(1798,11437233557519181594646),(1799,7859218298442515480729),(1800,7859159751647963676825),(1801,11476992165),(1802,563012081667448905),(1803,819753550150434983),(1805,7859128224800700661913),(1809,968374537346662553),(1811,1148520721666203814),(1814,1585336894333083728),(1816,8560262141533687939208),(1818,842274297670394025),(1821,25503334525),(1830,1058459173740961950),(1831,8670956120623252308167),(1832,1022576859977044977297568448542),(1833,38387453497865138430525490),(1834,127558516924591),(1841,68727060734025),(1845,968380583385489559),(1847,999917878962151625),(1848,64685132308770366667554967),(1850,1153058408100339881),(1853,119860459299015),(1854,9445872505651323117724),(1855,8707921659766834151596),(1857,15101239468),(1859,999919527357005975),(1861,1139539913508995228),(1862,9187415407944057520296),(1863,1067454278904684692),(1865,138551150198949),(1867,1121528813467656393),(1869,968391031027605652),(1870,14698586284),(1871,1139543212648120490),(1873,127557242003622),(1874,132505044328614),(1875,140754603040983),(1876,115457101750653244953444382),(1877,139102516650171),(1879,139102516650165),(1881,1148554810352115913),(1882,100065759666233),(1883,1121513418693992617),(1884,1121518367436087494),(1885,136901614297225),(1887,828762948696875158),(1889,8892393620597372215465),(1890,1148536115768443030),(1894,1044959371854274718),(1895,1049463522445557957),(1897,855784546662473897),(1899,999917326454472854),(1900,8191322743263447990422),(1901,1153061707306426551),(1902,104465887043753),(1903,129758144454851),(1904,9445818460806795608232),(1907,9445818463005819003055),(1909,1022435327208923319),(1910,124259243942054),(1911,113262516986039),(1912,1148536116775297198),(1916,140204712927439),(1921,999917329072120009),(1922,860287595661549730),(1924,968391031027835033),(1925,6936804533563641110676),(1926,9335020892327054221465),(1927,129208187281609),(1928,124835942883499305475727394),(1929,1153060609002479789),(1936,102816351060133),(1937,25503285373),(1938,15101288620),(1941,9372063005311704694879),(1943,1067452629435916436),(1945,9372081019710214209631),(1950,1622179),(1954,139651869827258),(1955,12214296627),(1956,614073272288864169763793993876),(1959,206720401080441),(1961,138554573144173),(1963,1711499815500619836),(1965,1532067),(1967,136905372745926),(1972,136351657132089),(1974,986394983572717723),(1975,75264229471671394428633250),(1976,1022434225750974632),(1977,7158138430403755819156),(1978,6936791021115222990996),(1979,873798943896707223),(1981,968380584794800279),(1983,959373385405841557),(1985,828762948898160788),(1986,1720477324451766382),(1987,98964435607611),(1988,131949516382244),(1989,226511610380409),(1991,72544183216943293602111571),(1992,122610245099694),(1994,594278926894167677199013445830),(1995,767599599042507517036168462398),(1998,918837140468826260),(1999,129207784456373),(2001,15168192695),(2002,911196413097301902847384584298),(2003,8670969634170376544442),(2004,628949711471168437064486543541),(2009,7158196988744320671892),(2016,99517749035165),(2017,1603350194001715241),(2018,13020602547),(2019,1878063174403317802),(2021,1711506411899158624),(2022,8264825944947636494359),(2026,1603350193397997645),(2028,15168192699),(2029,15772172475),(2031,8707921672961711890605),(2032,25503432938),(2035,13423386818),(2037,195720250949668),(2039,117110136520853),(2040,106664641708181),(2041,106663500767381),(2042,8892389092256921264297),(2043,1720498217320177774),(2044,7969961822627082551445),(2046,106663500800151),(2047,1482915),(2053,8191327264457073377433),(2054,927842140230459543),(2055,102266662002749),(2056,208919693000829),(2058,1080962877890748475),(2059,1080966177231274111),(2060,1144046259231162536),(2062,855785096552530095),(2063,129207314702509),(2066,15704498285),(2069,4169446090902155468841),(2070,1044959372189884574),(2071,1121513418693976233),(2073,140204444623032),(2075,1058453127299514548),(2077,11946778787),(2078,1148554810351902895),(2080,9445818463006825767088),(2081,68312536875834223799582878),(2083,92367097372727),(2084,100066833408057),(2088,1720507014755377246),(2089,1860118603203862622),(2091,954862088324022309),(2092,124258102927531),(2094,102761830983068566870712357),(2101,628937620404921124780940181586),(2103,8228234262303594733751),(2104,25704611965),(2105,1053912140182569054),(2107,954852741670437013),(2109,963886880704323638),(2111,1860040527677186101),(2112,846779546229661850),(2113,25503432812),(2114,6198669020846197506101),(2117,106392851634426913038778420),(2118,873797844385079445),(2119,968380583385440407),(2125,1711466822836781115),(2131,13577812554525507960940),(2133,27986362493),(2134,25302007933),(2135,16107151481),(2139,1499299),(2140,102766516906484831129059382),(2142,93095110340545198871167012),(2143,878301993499820183),(2144,195724143730795),(2145,1153058408905482393),(2146,815249400968618132),(2158,1080992565509857332),(2161,1715981419392180277),(2162,102765631471777043825991762),(2163,1121515067961319577),(2164,1121523864993865881),(2165,83566709366837),(2166,1121528813937500344),(2167,15570903235),(2168,8560262138234816569415),(2169,1153058409375260853),(2170,1148539964663218358),(2175,594271671789547818253552361522),(2176,1121523864993988761),(2177,8855491120852114456661),(2180,136351656124469),(2181,968383333573910686),(2183,139104395993269),(2184,55009740777690273753292825),(2185,140204444623038),(2195,1058470171944444074),(2197,136902687924377),(2211,1121514518205505689),(2212,11437819065053359824918),(2216,72846340749790159054356616),(2218,1121528812796190873),(2219,25704759530),(2220,1720514708115996766),(2223,8670969634170376511647),(2228,83568722632727),(2234,127558517121227),(2236,8855491120852920500334),(2242,12214247475),(2244,16108044397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1714161820f11e5 0x2df4062804f0892 0x101447c86f9064a 0x83e305860d0a42) (w 0x1be4062804f0851 0x1176686829c8767 0x22242ddc58511e1 0x11743c989990b8b)) (q (w 0x2d9c26680571146 0x1b2416e8309047a 0x23cc1d984f90ab2 0x183429083251376) (w 0x83c37c8a530b46 0x101447c8bf516fa 0x21b42f388e8847b 0x23cc44488f111de))) (q (q (w 0x8f459480db102a 0x182c3068521018a 0x101447c820f0df2 0x83e673860b11ce) (w 0x16d43438b3314c9 0x3dfa11ec5731b1e 0x36021d9c5dd0bbe 0x1882202c7d50f5a)) (q (w 0x23e222ec307060a 0x339c283845d050a 0x28ec5d3445d841e 0x1be45be8bf5064a) (w 0x83c47c8521850a 0x16fc5b645e799ce 0xec47f384cc8beb 0x190627c820f0f5e)))) (q (q (q (w 0x23bc444863f0641 0x3fcc0d8830911ee 0x19d433b82cb0c82 0x11c22e88f311e2) (w 0x17f41d885e7018a 0x6c6195820f0f5e 0x442c0da8fc50611 0x26dc2d28b9d0d5e)) (q (w 0x1ebc2fd85fd0362 0x6c6107832b08ba 0x115c00d88570791 0x3fe45ce84cd036a) (w 0x13e406285f909d6 0x269c26642cb8bbe 0x4840e2432189f2 0x3fcc7bf89b70dda))) (q (q (w 0xf9419080570096 0x1ab42ef82cb0c02 0x83c3d786450362 0x179c195845d05ba) (w 0x11441fe806e8363 0x23cc47886750cee 0x31402385e708ba 0x1be18181b10656)) (q (w 0x26641fe88531f95 0xc0c7a9845100de 0x23cc47886750cee 0x3142f3804708ba) (w 0x2d5448c406f8656 0x1b4449988b510fe 0x203c4cc89f510a6 0x179c0378620838b))))) (q (q (q (q (w 0xc0e4df8aa28597 0x22e208ac7d90229 0x169608a88e9088e 0x7141658303115e) (w 0x6c422e88f11ea6 0x1bc19585e7008e 0x83c3d7875080df 0x23a407388748363)) (q (w 0x23dc451889f158e 0x37140e281150372 0x1be43578f530fe6 0x1b1c0d881a10656) (w 0xec40378a050f5e 0x39e107850709fe 0x13b437b814b2059 0x1b2a0d0c5fb07da))) (q (q (w 0x39e037820f01ce 0x227a0d8cf530b49 0x7167a981c5115e 0x12fc02b90c10559) (w 0x45435684470d56 0x382c4a242cb91d2 0x174416589131206 0x45447981b1038a)) (q (w 0xcac02386f91ea6 0x440436386cb0a06 0x83c0378a0501ce 0x2664429908281cf) (w 0xcac37c8f5301ce 0x1be107806f0d8e 0x35d2073c47b16f9 0x2a5c35682d3044a)))) (q (q (q (w 0x5c45b981b705fa 0x5c617f8390822b 0xdc163847b0c01 0x1be41c2814f0d8e) (w 0x8420d8cb7d17ea 0x19dc195804707fa 0x45447988f10cea 0xcac0d88171003a)) (q (w 0x2be20e2c8ef041e 0x45428f86ad0196 0x32e5458b73036e 0x239c47b84110f7d) (w 0x2592108c8f111d6 0x24f449b891112da 0x339c15388f30422 0x83c0d8806f038a))) (q (q (w 0x171c43b41c58656 0x247c462892b115a 0x1e8441488ba8423 0xb2c3f5889a8597) (w 0x23ac43688ed1146 0x12b447542cb8422 0x7042c882ca8607 0x18042e885df03a2)) (q (w 0xd423d881911c2 0x1be41b4814f0892 0xb2e0238b7d17ea 0x239c47b8a711609) (w 0xe1647888ed11de 0x136212dc25b1609 0x9d413987e5191e 0x1b444eb857f10a2)))))) (q (q (q (q (q (w 0xb2c1c242738ad2 0x11c0e2820f00de 0x24320e2c8f30656 0x714475427596f6) (w 0x9d449341c580de 0x77c5fa427591fa 0x111434742cb96fa 0x7040aa88e0870b)) (q (w 0xd440c8ea30bbe 0x1be4287814f0892 0xcac5be828517ea 0x83c03781c511ee) (w 0x11c027895282ab 0xcac0d888f687fb 0x334a0aac20f02aa 0xcae01a80310892))) (q (q (w 0x9ca222c3d109c5 0x23c41f88273895a 0x5540e288ed1176 0x1612152cce7054a) (w 0x201417c88a31556 0x2dc2228e8c888f 0x2bd458185b508fe 0x1f643f28803075e)) (q (w 0x214442a886d0832 0x1b443b8841111d2 0xa9c367804711da 0xa94478844711f2) (w 0x1bc0e281551112 0x30cc4778ce711e6 0x3b45e442a582aa 0x22ea20cc0a505fa)))) (q (q (q (w 0x30cc47688f104e6 0x11c0aa88ef07e2 0x83c0e282a50832 0x23aa0aacce711f2) (w 0x2af20aac15500de 0x1c144a38d3b04d2 0x254c422851d07fa 0x554062806f041e)) (q (w 0x74455f41c599ce 0x83c28e806f038a 0x3146738953108a 0x41aa0e2c2b302aa) (w 0x71446790f3022a 0x1c1c28e8845003a 0xff44a98705106a 0x339c0aa80c5041e))) (q (q (w 0xa2c0aa406f80de 0x2f8409f411599ce 0x22c044896882ab 0x83e3858d8a838b) (w 0x1b92139ceef0669 0x5340a0428b876a 0x50627c8eb909de 0x3f12152c2e50c65)) (q (w 0x39ac07442e5a1de 0x16cc878868e81d3 0x34a1dacb07075e 0x292c52743fd8806) (w 0xb043694403a1e6 0x10662f2885c8583 0x377c261803d1371 0x10fc1db8426807b))))) (q (q (q (q (w 0x4cc4b387c5007a 0x1b94374894b0cf2 0x212c4ef88510fb2 0xf6295864d0da2) (w 0x3e1442f87e50581 0x1b4a160c8f90286 0x217c3f288eb0ed2 0x100c47c82c10516)) (q (w 0xb065f084510c16 0x23e4160899119cd 0x38ea160c60b05ca 0x146c1da40b98172) (w 0x407480682d485cb 0x100e7558cdc876b 0x2c520bec48302f9 0x1a42213c5d704ee))) (q (q (w 0x2aa222c6b313b6 0x111e5b689d3029a 0x1176241856b0b65 0x120e1e18e050999) (w 0x1a3a261c50f18f9 0x415a1cfc529073e 0x270c147883119c6 0xd161a2826b0536)) (q (w 0x23b2170c2e11699 0x20640ef451b8a7a 0x35428b801e83bf 0xa4435b40d181a2) (w 0x14762ed8d388523 0x13322b5c5db1dd9 0x8845dc45a58786 0x47412182608b8f)))) (q (q (q (w 0x176c32d86330d36 0x17968128b368487 0x179e35984a71561 0x3a0a2fcc4a712c1) (w 0x21d2310ce1b033a 0x23a43ec88b9094e 0x3e1c451899b0ed6 0x3e7c0dc88f704ce)) (q (w 0xe3428388d10d5e 0x345c37b81a1133e 0x14843d783b1173a 0x6862ed85fb008e) (w 0x39e2fd80e70595 0x38ea067c569019d 0x1f8c4518a070e32 0x23bc4758331019e))) (q (q (w 0x69c2fd83d1018a 0x62c5b985fd0342 0x33e436860d0bb6 0x107c368863b1631) (w 0xb2e50387d30a52 0x176c5b980cf1175 0x39c47b804711da 0xe12067c60d0bb6)) (q (w 0x249c24a89190b52 0x136417687e2870b 0xef42b488fe85db 0xc343ed449592da) (w 0x11c1768495160e 0xa9c2ed85fb07a2 0x96c47d42ed8dc2 0x11c1768911121e))))))) (q (q (q (q (q (q (w 0x17ec1e8838504ea 0x1b8415380470bb6 0x45c07380c50eb6 0x62c2ed8b730342) (w 0x1834183903311e6 0x50c7c240cf819e 0x20ca0c5c7310516 0x23c20241a19cf6)) (q (w 0x9cc24c425b8f46 0xaaa139c0310066 0xbd44fb85fd0b1a 0xe3a176c27b036e) (w 0x1a22186cf4510d6 0xf34374894b056e 0x1eb4682808f13be 0x1a8412386f0856f))) (q (q (w 0x2cc06b42478c0e 0xc040af8fc504f6 0x1ec70786210032 0x35e307825c8167) (w 0x3f14288807b0b49 0x1ec457f803c84bb 0x15fc368884b13be 0x4e201ec4a70c9a)) (q (w 0x14142754385935a 0xc8c10a8d4a871f 0x10c3c187e9178e 0x11bc64d802f008a) (w 0xdbc3e48cdf0272 0x1e9c13889711862 0xc4420f8e868087 0x17742ef8e6a808b)))) (q (q (q (w 0xc8e30a8412842b 0x385c0ed81d50561 0x3f1413d86030f5e 0x23bc20888ea83ab) (w 0x1060208d8083b7 0x14ac2948c3101c1 0x1f943f8885110be 0x386256808d1af6)) (q (w 0x3cac2b480471261 0x1cda158c93b124a 0x3ca202c64b0c92 0x53c07b833d2076) (w 0x26446e2803319e6 0x4941b344139b8a 0x20ec503873886cf 0x1b9447888a30d6e))) (q (q (w 0x3da44f088f91ed2 0x3cca237c8f711ea 0x3da4093846f0bca 0x49e023853d11ea) (w 0x49c141837d031d 0x104c00680f70062 0x3f7c1178ccc824f 0x10d42f08e9d0402)) (q (w 0x30b2237c41322be 0xeac5bb89fd0142 0x49c7c8853b1512 0x11bc20980f70062) (w 0x3e445448eb8824f 0x23e47af9050892b 0x212c4ef81db008e 0x2a241d588f71e46))))) (q (q (q (q (w 0x125429e84130a76 0xc407b846f024e 0x70430285fc8757 0x11c47c905100da) (w 0x31840c786ad22ae 0x49c1d58567029e 0x104c00680f70062 0x14ea093c54708de)) (q (w 0x9f40c7814f1596 0x104c006846f024e 0x2a6207bc03101ee 0x1d0426a4127829a) (w 0x104e2ee86d88757 0x72237c1a715cd 0x2b6a0ecc1d91d6e 0x2eea24cc48b0e56))) (q (q (w 0xc0478542318462 0x44e13d811289ab 0x3c0a18fc02b063d 0x1fcc16d45058b46) (w 0x131423a8ee08a0f 0x1f22262c6ff135e 0x55a290cc3119c2 0x34a2d2c1110f8e)) (q (w 0x224204cc15f0132 0xc422440d386d6 0x11c46e24035806a 0x1bbc0ef86f086d7) (w 0xe46183839083bf 0x3ea20ecd0b703b1 0x19e44b341e383c6 0x4fe0b2813e8893)))) (q (q (q (w 0x3b82129c67b04a5 0x7a2123c607048e 0x106a0f3c1e7044a 0x27220f4c3e30926) (w 0x89600c83010b2e 0x2eea1f1cdab1271 0x4040fe441b9a0e 0x15645dd854706b2)) (q (w 0x7f63d983c08203 0xecc7b886c30999 0x18340a186af1d9e 0x31a22cbc27d0c16) (w 0x1e044b345a98dde 0x2ac85f85448c2b 0x26bc01a84c48157 0xb3400d4035818a))) (q (q (w 0x1bfc0628ef110ae 0x9240bd44c587ca 0x95e3c3825682f7 0x1f221e0c3c10bdd) (w 0x534055464191be 0x2ae06d84eb09de 0x2db4591860b0b81 0x119424740db90ae)) (q (w 0x17062578072891f 0x2c1a324ca6900dd 0x1f944f3885f0cd2 0xb0480b464b8fc6) (w 0x3442329c1430b82 0x211447b46678e22 0x2440478c748cd3 0x1bac8a4867b0cf2)))))) (q (q (q (q (q (w 0x1e344ef8799162a 0xcfc46886511706 0xd0c478870d05e6 0x9a40c984ad0af6) (w 0x22ec44488a311d6 0x1b2416e854111da 0x8c52a88f3017e 0x1c1c02a85192186)) (q (w 0x222205fc0c511f2 0x23a426b8795095e 0x228c4368551148e 0x19d62538dee89af) (w 0x174c33a855111d1 0x228c26b88f10c7a 0x21b402a88f311ce 0x444226bc8ed017e))) (q (q (w 0x23ac51784ad0af6 0x31447c80bd0a16 0x174c02a80bf10da 0x19de38383f711e2) (w 0x10840f981ef12f9 0x204c18889b30846 0x2ba4403805b00c6 0x19dc52388e90616)) (q (w 0x239c47c863d0ba6 0x23b405f886d11e6 0x23c402a8115018a 0x234426b870707ee) (w 0xc2e47b86690a82 0x23c447485d30ce9 0x23b4473886d1146 0x139445985510c76)))) (q (q (q (w 0x2fc18581d105e6 0x59a05fc8f70cd2 0x181401a411b8236 0x59e78887cc806b) (w 0xbce14781db14b9 0x21b445d80e111d5 0x44ac30b89e50a06 0x23bc47c88ed0ada)) (q (w 0x27446b840e19146 0x1b34464430b9862 0x1cc4618430b8616 0x10621fbc9231182) (w 0xc2c4348c4504e2 0x228a185c3f7094a 0xec40ed830b0212 0x50c03685db11a2))) (q (q (w 0x23e4477912b01c2 0xb9446040e18972 0x76c618907b2172 0x1ff43f1828f0c2e) (w 0x1f6425c8d4310ba 0x38447c8b4310a2 0x176c1d8428f91de 0x45642b688ed00da)) (q (w 0x23446a1885d051e 0xa3e07088ef11f2 0x199c28e84911e45 0x129c07086cf01ae) (w 0x12e4147814311da 0x38489582f2851f 0x1ed464740e1851e 0x874428805f80be))))) (q (q (q (q (w 0x4094791857f1146 0x192c15083d114d2 0x2ffc252814311da 0x23e425c810911d6) (w 0x37f402f821c851f 0x1934428857f1146 0x23cc476840914a2 0x2e4160814311d6)) (q (w 0x1b3c25c81db051e 0x182c1f888ef11f2 0x182c07084b90192 0x217c3ec8b9680bf) (w 0x403c0848e3a81c3 0x87625c86d50286 0x281c10e80e111d9 0x86c24040e190ba))) (q (q (w 0x16d436886d50252 0x1ec43fe88510a56 0x2c2c3ea89e70fb2 0x23e4253856d11ce) (w 0x43a4875428f81c2 0x403c50a88a30b16 0x22ec47986050212 0x1e94428879111a2)) (q (w 0x76c7c2821d1096 0x50c32880e10dd2 0x12e402f828f11da 0x239c73188ef11f2) (w 0x454839405f80be 0x281c528815281c3 0x54e42f885d0fb2 0xfd42b68b552115)))) (q (q (q (w 0xa0210ec8ed11e6 0xa3e02f828183ca 0x3c8c2ed8b7713b9 0x87447c42e580be) (w 0x200c0f2866714d6 0xb9442888550fb2 0x23bc25c86cf051e 0x454881421d80be)) (q (w 0x15b4476854f051f 0x199c10e88ef11f2 0x382172c4b90d9e 0x78c25c88f90a9e) (w 0x874367859b05ca 0x221c47c421d80be 0x87402f827b03b6 0x3e3c76f83ee85cb))) (q (q (w 0xa7c02b84bf081e 0x1b4436a863b067e 0x217c42e87d9140e 0xb9610e805f05ca) (w 0x1b3c17e87110961 0x2ccc4a58b5085e7 0x117447581070252 0x200c207852b0b6a)) (q (w 0x21543ec89df0f62 0x23cc52888511096 0x147c32988ed0812 0x1b3c38886c5194a) (w 0x23e402f821d03b6 0xa083c4b911de 0x200c45b8b1f047a 0x212c42a86b10fca)))))))) (q (q (q (q (q (q (q (w 0x9d4372894b10a2 0x102415988f314a2 0x405c0a188ed02a6 0x17c36782e505e6) (w 0x182c10e81db0972 0x41e08388ef11f2 0x14ac099846906f1 0x1ba4372894b0a52)) (q (w 0x324a094c9df0f62 0xfc2da885d025e 0xbfc30888e702de 0x17c5aa893517e6) (w 0x1f542b684a7020e 0x12e436a821b0ff6 0x23bc47c884b0da2 0x4ce17c90e4825f))) (q (q (w 0x1b5419f812f1146 0x4a414187d51096 0x129c02f82b311a2 0x4be47788f90ada) (w 0x404419f827b0265 0x17c3ea884b0daa 0x2c5430f8e508267 0x2fb4294852b0632)) (q (w 0x277c3d886e90dca 0x15b409783130266 0x1a1447788f9094e 0x170450a412f820e) (w 0x23b40a1810911a2 0x41c02f84b9025e 0xfb448584f280bf 0x17c45ce82091896)))) (q (q (q (w 0x261c8128d7e820f 0x239a097c1151e46 0x4ce47990250932 0x23ac23f8afd0d1d) (w 0x12e42ae41538b66 0x17e367805f008e 0x5be0628e970581 0x4202104c4b91565)) (q (w 0x2ff401b8ddd1726 0x163c2c98dc50d5e 0x2a2c349846b0b86 0xf9406b84ef10fa) (w 0x185c0b785151a22 0x1b3c25c805f0412 0x23ac2bd803c82df 0x50c47688f3007b))) (q (q (w 0x23e425c816f041e 0x23e20b7c05f018a 0x20da104c8d1012e 0x194545864d0372) (w 0x439c43688f304d6 0x5bc80788d10412 0x17c06285150582 0xb0445186cf0972)) (q (w 0x1b3c25c805f018a 0x22ea0b7c05f041e 0x228c43688eb0fc2 0x86e38589ee841f) (w 0x2144405816f0375 0x13fc10d88f314a2 0x247487641bb80be 0x23444518309012e))))) (q (q (q (q (w 0x83c476814300e6 0x17c06288f90376 0x17c45080738972 0x23cc673818a812f) (w 0x31447c80970046 0x1cc0b784b900be 0x5bc8718a5080e7 0x20c104409791e6)) (q (w 0x228c04b8519018a 0xf4476408380be 0x25c01180830286 0x17c06288f911e6) (w 0xf6451816f0972 0x3c92041c05f1142 0x23b42ed8605023a 0x20c4f784ff041e))) (q (q (w 0x23e4039803d0e16 0x3042039c05f018a 0x29a408e8c9d1c9e 0xd1204bc5db138a) (w 0xbac452411d8972 0x21444058791023a 0x25c8128d892136 0x32cc46884ff05ba)) (q (w 0x12e40a189c70c0a 0x1c2c6e4808302de 0x25e01e807300be 0x23b4253816f014d) (w 0x17c3858dc90106 0x228c04b803d00e6 0x57c04f80d8807b 0x17c122803c80e7)))) (q (q (q (w 0x23aa04bc8f30107 0x25c0b788e71c2a 0x239c5bd88f2812f 0x29e253808302de) (w 0xb7417c87c90819 0x1e7412881871bd6 0x31447c84b91016 0x20c01e816f00be)) (q (w 0x41da06cd025010a 0x22ec7bd829f0246 0x217c7ab8971067e 0x339c7e280d910a2) (w 0x2344275854f07d6 0x23b40a18a290b0e 0x25c27f8023014e 0x12e402f80c511f2))) (q (q (w 0x8e041803d02de 0x177c2ee908d03c1 0x17e8ba81c8807b 0x2672041c02311d1) (w 0x133422b85630232 0x277c32a40978982 0x29e42188031072 0x275206cc4210a51)) (q (w 0xc9c36f411d87ca 0x196c4d484790c6a 0x48e1c18381006e 0x26420b7d0411351) (w 0x184c1c8418b84f6 0x7262ed81de8377 0xde20efcfc50321 0x210c40180a71a16)))))) (q (q (q (q (q (w 0x82616885fc83c3 0x1e744ef86e91f2d 0x172107c8511096 0x86e04882bb0276) (w 0x12ec6f88bb513d9 0x20e43d6884114e6 0x8962888224843b 0x337a11ec3af1b55)) (q (w 0x211c1b1424584d2 0x178c4c88f3d0302 0x4062ad810084a3 0x1fe46b982071739) (w 0xa7e1f6860084eb 0x1c6a160cfc71075 0x25e4602403b8076 0x9bc38f42d18bb6))) (q (q (w 0x1bec09186f085cb 0x295c1008bba8247 0xc2e20186db05e7 0x3dd21a2c6fb0881) (w 0x51416a436380f6 0xbdc1bf83f9147e 0x17a4540438184fa 0x464d43918d4a)) (q (w 0x650d82710086 0x3cc7bd8ed905b5 0x2ddc4c885df0bba 0x2fb446b40438506) (w 0x2d6c16d87451ef6 0x1ab42ef85dd095a 0x174c33e85fd0fd2 0x252c372836911e2)))) (q (q (q (w 0x182447c856d1402 0x277c41d89cb036e 0x280447c40f39072 0x2224079865107eb) (w 0x20e44ef818d0326 0x429c47940f38d6e 0x202c6bf826487ef 0x9964308a7310be)) (q (w 0x15403780bf2205 0x3221fcc02311ee 0x54a064c60b0502 0x1f944018b07075e) (w 0x367c42f88630fb2 0x6c477815391d6 0x23dc02a806f017e 0x1de4475440d8046))) (q (q (w 0x103417e8ebf010a 0x1dc430580c918d2 0x2fc47684b907f2 0x23dc02a806f0506) (w 0x20c47b42fd8046 0x1b3c05f813087f3 0x3c19d440d87f2 0x18c2007c5e10c56)) (q (w 0x20b447e440f889a 0x1066491891f121a 0x39a210c3d10c91 0xbf447c44418bb6) (w 0x1be41bf86f085fb 0x23a44fd814305fa 0x78c47b42fd87f2 0x23c455a80c283c7))))) (q (q (q (q (w 0x23ac2bd82831322 0x324447980bd0187 0xbf447688f9104e 0x30e06188f888af) (w 0x2f40f2801b01b5 0x1c2c4798a8b0186 0xbf428588ed08ae 0x115e4fd90248187)) (q (w 0x124388830f02f1 0x12606186cf05fa 0x27ec477856d01c1 0x11a606188f911da) (w 0xdec163829f006d 0x181417e8a0506fa 0x5c414184f9012e 0x4a204bc2fd0c0a))) (q (q (w 0x25c0ed88eb095a 0x212c23482b30626 0x115c02486cf0da2 0x12647688f90186) (w 0x228a04bcd8111d5 0x30e44488f30b76 0xa0c024810111ed 0xc0c295412985fa)) (q (w 0x32a421e8d4e82e3 0x1de42da85b3020a 0x1f44294852b1006 0x15b42568d9f10c6) (w 0x13bc63087a8820b 0x2fc27c8f7b136e 0x4a435785dd13f6 0x4a602482fd0506)))) (q (q (q (w 0x23e447683130209 0x2fc4778bbb0426 0x27ec037812911d6 0x12447b805505fa) (w 0x1be08b81d88093 0xb6c12489910419 0x1fe451f8119028a 0x63a082c37f0506)) (q (w 0x51419e82491322 0x4941b38765141e 0x314141831f020a 0x2fd47ad804906fe) (w 0x63a024c04906fe 0x3c8a082c283203a 0x4141b481299196 0x23e42ef85dd1eda))) (q (q (w 0x76c14186af008e 0x14f4024804f11ee 0x41ba082c2fd0092 0x3dc6938eb906f6) (w 0x28142f982fd0092 0xa0c17e86af020a 0x3dcc2658e30820b 0x2c241bd82c9006e)) (q (w 0xa0c07b8f6d0c16 0x3a7401384831d76 0xbfc17e850f0092 0x7667ad810505f2) (w 0x14f4094c1db0251 0x23dc02388f9092a 0xc84094420d809e 0xdec1068d290a7a))))))) (q (q (q (q (q (q (w 0x1abc02388f906d2 0x76417f828305fa 0xbe4024804f11ee 0x17747b64129820a) (w 0xc846c282db02fe 0xbfc17c81290982 0xbf435781d9020a 0x2704024804f0506)) (q (w 0x12417e82830252 0x12461583ee8093 0x407c7ed40498506 0x11341a941059d3a) (w 0xd4a094c62f12b6 0x5fe4ad863508b6 0x5fc10083271b21 0x5a46e785ab0252))) (q (q (w 0x1c52094c27d1856 0x144c38a417f89f2 0x100a0ecc17f0162 0x18ec319420d8df2) (w 0x144c0ed820f0da2 0x83e02488f70a16 0x1934256857b0afd 0x107c41388f311d6)) (q (w 0x83c60b88ed0493 0xe8c21889ab11f2 0x4a408283690856 0x3f6c615832d0bc2) (w 0xcb42f0863911ee 0x14a2107cfdb1856 0x1b6c31b841f0606 0x23e4374885d0fa6)))) (q (q (q (w 0x1544201820d18d2 0x4144768369041e 0x3f6c615832d0bc2 0x16fc06386c8841b) (w 0x13bc10c89ab0b5a 0x10c460a84cd1d72 0xe3431c83a3074e 0x1784196820d09f2)) (q (w 0x4a40828fdb1856 0x4141978990820b 0x13342858562820b 0x3f6474589b11092) (w 0x4146d2802d0bb6 0x116c22686348253 0x482094c129041b 0xd6435685e10096))) (q (q (w 0x19ac52b863306a6 0x2a1412488f88243 0x34a406286390342 0x158c356827d028a) (w 0x197419a833911ee 0xb4090822f12e6 0x23b40828da5041a 0x3db419e41218252)) (q (w 0x449c6e241299856 0x19ac09081290d5a 0x80474e4121820a 0x12b470484dc8253) (w 0x305c22d840e828b 0x2fd42d38f948343 0x83647b80bf00aa 0x200c107ce2d11dd))))) (q (q (q (q (w 0x11f4368847f10aa 0x23e4476863b0b4e 0x1b3c1b08e832226 0x11c41e183c5041a) (w 0x1ab408281290402 0x48431689911b8a 0x8364c88dc507d2 0x48419481050615)) (q (w 0x6ec69b42199322 0x54437f85a68377 0x47c0dd80af13de 0x8641b08e83098e) (w 0x11c41e183c5005a 0x19ac09482010092 0x371413e86ad020a 0xdc31689910666))) (q (q (w 0x6ee0908207041a 0x5442d391130ce1 0xb4289811f015e 0x124741845b0342) (w 0x1ab408281290402 0x81c10680370666 0x37140dd83a10242 0xca4082830b1322)) (q (w 0x308a0ddc1211322 0x542106c6f10d7a 0x2bc10685a7023e 0xdc60a850b0a26) (w 0x10ac1d38431005a 0x1240dd863112be 0x41409482070402 0x26441998dc50d5a)))) (q (q (q (w 0x305401640af8242 0x47e318895f0856 0x2eec1b091552085 0x13bc2758141029a) (w 0xb460a83c30742 0x2bc27c811f08b6 0x81c4c886ad1b8a 0x12433581210402)) (q (w 0x29cc1fb40af820a 0x47e7b785fa820b 0x10645f3836d0fcd 0x31a408f83d107be) (w 0x3a090c8f911da 0x3c1419c400f8d5a 0x3c776412982f6 0x4c44b981190252))) (q (q (w 0x1240b48989015e 0x2fd4090414d9b8a 0xe9c31c8207065a 0x3c02a81430c06) (w 0x4c44b981190252 0x1240b48989015e 0x3c357814d1b8a 0x3e0b4898912e6)) (q (w 0x50c2b38b7d18d1 0x7444514121815e 0x2a1c3258c828253 0x14a41cc843f1aaa) (w 0x1f4c3f48b0700ce 0x47a0a6ca2513ce 0x5343f182a107a2 0x222412d85db19b2)))))) (q (q (q (q (q (w 0x5a418988e911d6 0x9a40908409001e 0x23e402488bb0252 0x47e057814311da) (w 0x47c37c87df1631 0x4c400780af0286 0x704776411f815e 0x4c42ed8cd91fb2)) (q (w 0x47c0248169001e 0x2bc474400f815e 0x3c47b80af8046 0x3c05780be801f) (w 0x11ec0eb8600801f 0x25dc77090330d42 0x26bc37f903d149a 0x40ac44440af8c0a))) (q (q (w 0x3c45188f111e6 0x1540a188ed094e 0x23a401188f703a2 0x47e20680491176) (w 0xda42b386f318d1 0x174c0468211028a 0x22b448f887704d2 0x3c02488bb126e)) (q (w 0x159c2d4412191da 0x23ac58288f28253 0xa2c47388631006 0x23b402a811511f2) (w 0x1d1a098c00f009e 0x21bc2e9863d03ee 0x50e08a88f310f2 0x2340a285d101cd)))) (q (q (q (w 0x23b402a84ad0286 0x9a4306800f009e 0x47c08b80491176 0x4a409888eb1146) (w 0x154408b8c910242 0x3c027811f009a 0x1d242e9887881cf 0x23ac090c4ad0662)) (q (w 0x4c613487e511da 0xa2c42f88ef1146 0x3c02a8115009e 0x12445d86f911f2) (w 0x45c2a8804d01ce 0x1f9409040e7823e 0x3f3448f412191d6 0x1e7470681318262))) (q (q (w 0x1b4442881b91146 0x12445d88f7204a 0x4c42714143801e 0x1d242e885ff07a2) (w 0x183413488eb095a 0x69c42887e503b6 0x23b481286d10286 0x45c07388f7001e)) (q (w 0x4c602488bb023e 0x22b4454833110cd 0x1b4442887e50262 0x23dc00788ed204a) (w 0x45c02488bb01ce 0x4c6007806d023e 0x3f820a1c00f00d9 0xa2c42e8a0701ce))))) (q (q (q (q (w 0x47c41381150286 0x4c406288f9001e 0xf241d081408263 0x50627c817f099a) (w 0x50e4738adb11e5 0x416368810510a5 0x13140a2c115204a 0x45c00780c5015e)) (q (w 0x4c432280e711ee 0x1c420a6c11f0c1a 0x1834322804900c2 0x209c05e4061823e) (w 0x18608f806102d3 0x359c84085bf12e9 0x1b42c68ffd03b2 0x274c13186ad042a))) (q (q (w 0x1841d8844716da 0x39c0988645029a 0x47c08b800f0092 0x142c0a240618c1a) (w 0x3704817871911ee 0x47c007806103a2 0x1abc1d9814080c3 0x39e198886c80db)) (q (w 0x1c9c3f1813191d6 0x55445d8451204a 0x23dc0248061023e 0x2bc007804711da) (w 0x4ca0a2c8ef03a2 0x1b4007811503b6 0x9f405788ef028a 0x47c0aa81d111ee)))) (q (q (q (w 0x4142036c0610092 0x23e4007856d20e2 0x74403688f7010e 0x17740588994815f) (w 0x1abc7ad86450766 0x2bc47680f70b2e 0x1b4043871111de 0x18408f815504fa)) (q (w 0x1b60e888f70092 0xa5c475811f02d2 0x23e408f85670af6 0x23da057c06d018a) (w 0x31447c80af01c2 0x74408f806d104e 0x47c036851b001e 0x2fc838828a80db))) (q (q (w 0x3c08f8827022a 0x2be1a780c511f2 0x2c6402827f0611 0x1b40578827017a) (w 0x2be024811f00c2 0x250449182c5112d 0x99447940f79162 0x184477856d0dca)) (q (w 0x3c08a80af00da 0x18402480b111f2 0x22c2058c11f00da 0x23bc6bf8fa5050e) (w 0x51613f84c48267 0x214c4058a730266 0x294c47b86d110a2 0x1b403080b1112a))))))))) (q (q (q (q (q (q (q (q (w 0x47c0078115015e 0x4cc85588228163 0x1b447b811500c2 0x2bc007804f0cce) (w 0x4ce05888ed008e 0x4cc51288230285 0x11c027866711de 0x45405780b111da)) (q (w 0x9a402c40b1801e 0x1b4425688511146 0x3c02488bb11d6 0x23b405888f700da) (w 0x11c07088f880b3 0x3c47b81db00b2 0x30a02cc0b1015e 0x31a4372885f1016))) (q (q (w 0x2bc036806111f2 0x16402780b1022a 0x1dd40ac40c3801e 0x126407b40e18e3e) (w 0x324409488ef0586 0x13c47680c30df2 0x22ec08a80b100b2 0x18408f800f0092)) (q (w 0x228a024c0af00da 0x18447888891f86 0x23dc36888511016 0x3c036804900aa) (w 0x1662e288f28093 0x409447b8eab023d 0x162057c00f0092 0x15b4372885f1016)))) (q (q (q (w 0x23b437c88ef11f2 0x13c36f811521ba 0x409447b80bf00aa 0x18ec0368061001e) (w 0x7d2007c0af0092 0x5d40bb40498c2a 0x18631f810480b3 0x1b6062800f2031)) (q (w 0x2be0368dbf01b5 0x21b427390ab0f35 0xc1445d80af11d6 0x2fc06288f905f2) (w 0x2014036800f11a2 0x1b416e880480db 0x4fc0bc83fe80db 0x9dc2eb8748815f))) (q (q (w 0x12b46be81c510be 0x19e429e88ed131e 0x3c46880c511f2 0x23e405790148163) (w 0x1b400788d1018a 0x26e413b8e52815f 0x22c0e289670162 0x26044c783d30112)) (q (w 0x23e4256806b0af6 0x1ae00788d1018a 0x283c02b80850081 0x9ec0568369103a) (w 0x299c45d82f900d6 0x4428d857b095a 0x4054129813f10da 0x23ac47388890c9a))))) (q (q (q (q (w 0x234405e80af11e6 0x31447c80bf001e 0x265c433401180da 0x217c42e879d1a86) (w 0xb7429e88ed1afa 0x45c45d86511376 0x3c468806f1aa2 0x142c06288f9017e)) (q (w 0x142c0088dc10022 0x23ac2fa80bc8083 0x104285860d0d8a 0x8c47488270022) (w 0x1064778011817e 0x154035c08711ed 0x176c2b5875080db 0x23c41cb886c810f))) (q (q (w 0x3c46880899176 0x5e447680410822 0x23cc5a588f68117 0x23c46cf88f90df2) (w 0x22c1878719022a 0x1f8c3f28a0710be 0x22e47680411af6 0x2be04591691175)) (q (w 0x21405789f702f1 0x45c0aa408b8116 0x3c04580af82ca 0x9ec05681908117) (w 0x176c00780af099e 0x1f9407340ad8116 0x23dc71d88510163 0x3c47680af0082)))) (q (q (q (w 0x217a05ec0ad1176 0x1be447c8a750162 0x10446880bd09b6 0x22c476800f015e) (w 0x22e03680ad1176 0x32444308a730285 0x3d4c08a87111fee 0x11c47c8041009e)) (q (w 0x324447340ad8022 0x23cc2a38b1f0e22 0x62c61f88631006 0x104426788d1015a) (w 0x23e4008800f0082 0x22e036808b008e 0xbe445d91690c81 0x3c46882dd060a))) (q (q (w 0x13a056c8f90082 0x1fb44c540b18316 0x3f1402784350bb6 0x2f602785db0d5e) (w 0x281c05e8a5111ed 0x1042088c3f10ba 0x23cc47c800f11a2 0x2f604580470212)) (q (w 0x22c05e80b107f1 0xf6356803c8163 0x23b4045856f0081 0x23cc5f080bd8162) (w 0xa1405640bf80aa 0x108426c40ad8d96 0x1044267864b02a6 0x10430580550d9e)))))) (q (q (q (q (q (w 0x110487980888187 0x104406188f90df2 0x2fc00788d10812 0x10430584cf0116) (w 0xe7a044c0b111da 0x23c42e8c990fa6 0x192c6c086e51176 0x192437c88f90aea)) (q (w 0x36fc00d840b0d8e 0x102402084110112 0x3c46880b111da 0x133c05f80550d9e) (w 0x2f430580ad07e2 0x23cc04588e90116 0x22604583f900aa 0x1b4228408b91d6))) (q (q (w 0x102036cbe10116 0x23dc24288f3025e 0x2aa056c06b00da 0x2b430683f909f2) (w 0x23cc753812e8157 0x1ac03680ab0d7e 0x2ae47b8041015a 0x4405581a311d1)) (q (w 0x183400f88f70046 0x2e2055c06d015a 0x3c02088ed0ada 0x153c08a40b191f2) (w 0x1e744ef8bc50a42 0x3c46888511096 0xffc0588e3b1176 0x2ac47c87111652)))) (q (q (q (w 0x183403588f70022 0x153c09740ab815a 0x78c3888a03122a 0xbe447b80230082) (w 0x2b430680110156 0x41a035c06d00d6 0x2ac2d7806b02f2 0x44056860d003e)) (q (w 0x1ae04488eb00da 0x280c51782a30281 0x3c057845109f2 0x1b6045806b00aa) (w 0x2082044ca2d1afd 0x23b42b6808920a6 0x2bc2288041009e 0x1be447c808b00aa))) (q (q (w 0x1b6007806b00da 0x1abc2b885f703b9 0x1b404385db0316 0x3c27c80af08a2) (w 0x1b6045806b00aa 0x104753862311d1 0x21e045854f11da 0x15b4474882d11cd)) (q (w 0x23b404386f911f2 0x114403680410a9e 0x2ae045806b00aa 0x1144036801122f1) (w 0x1ac055808b00aa 0x22440083148157 0x1f3c2d088ec815b 0x38c29c40b1809e))))) (q (q (q (q (w 0x129c09a8c990222 0x153c47688e90ada 0x29cc4018d7f0162 0x217443088630fa6) (w 0x1be445d88f912e2 0x2ac5948be103ca 0x10400788d100da 0x13a036c08b00d6)) (q (w 0x127c03540ab8a9e 0x15403688f28163 0xfac7bf406d80d6 0x3ffc0bc81410ae2) (w 0x13e4026805508a2 0x15424281148173 0x3e0c42c8638817b 0x30c402b841f1176))) (q (q (w 0x1f4c4ef84bf0a52 0x1ffc3fe87fb0fb2 0x15b447484a7062a 0x10400788d111f2) (w 0x1af435f80ab11da 0xec405c80b1010e 0x2f402a81150bb6 0x1be4035808b00da)) (q (w 0x45405c80b1010e 0x1ac045806d00aa 0xcfc7e282a8810f 0x5ec709831d1dda) (w 0x234445d827103da 0x1dc17840b1801e 0x1e9c0588e8b004e 0x23b42b68c4310ba)))) (q (q (q (w 0x1be4055865111f2 0xc1459480af03ca 0x176c05e860d010e 0x154045806d022a) (w 0x9e020800f00d6 0x2732035c6f907f1 0x3f145ea83dd024e 0x8c10188fa80db)) (q (w 0x1de08a88f71ea6 0x76c4518cf9187d 0x9c008800f11a2 0x3c02a88f700fe) (w 0x23a4013806f11f2 0x285402a88f70046 0x3c46880270022 0x1b5c090885080ff))) (q (q (w 0x403c45d89bb204a 0x11c4768027001e 0x19144c981c90082 0x23dc302807f0dfe) (w 0x1ca401a408780aa 0x18147598645010e 0x8c474807f0dfe 0x2b201ac05511ee)) (q (w 0x10400888f303b6 0x5aa02ac035022a 0x264412885fb00be 0x11c00785db0946) (w 0x171202ac01100aa 0x23c42e9863d0c4a 0x104425688a311e6 0x3c468811511d6))))))) (q (q (q (q (q (q (w 0x11c4768035004e 0x112c0d0407f8082 0x20f40b586f90d7a 0x176c251899104a2) (w 0x11c008800f00fe 0x4214451405580aa 0x291437c88f711e6 0x234402a87711922)) (q (w 0x15601a8027001e 0x234400880271429 0x15602a807f801e 0x1ba043c78511ed) (w 0x15602a806f804e 0x23c2045c0271145 0x110429585291542 0x23e41a081890f62))) (q (q (w 0x16943ee87ab0faa 0x21b44448935202a 0x23dc29384090822 0x291402080350106) (w 0x3c468826b004e 0x182c0458dc711d6 0x2902055c77100aa 0x21b480a83b90ba2)) (q (w 0x22c1358035004e 0x102400788d10c16 0x1be447c80550a4e 0x15404188f70156) (w 0x20e02a88e90ee2 0x23dc02784af00fd 0x23b402388e90046 0xa3a041c0550106)))) (q (q (q (w 0x4400786f9107a 0x22e01a802311ee 0x22c03f860d0195 0x1540088083006a) (w 0x23ca02ac05511d2 0xb3c2774083806a 0x26447d183eb0ad6 0x1712045c4f90bb6)) (q (w 0x228c04488251016 0x9c020808b022a 0x794037801b01b6 0x23a40418055006a) (w 0x22c413590fe80df 0x15b40d888f88107 0x23dc02084a70eda 0x12e406480830046))) (q (q (w 0x1bc02a81e50502 0x3c4688027006a 0x176c54683ee8107 0x23dc04188ed009e) (w 0x20e02a806f0046 0x2222044c581009d 0x23b425388e7019a 0x8c47b80830112)) (q (w 0x12e406481e50502 0x21b402a802700de 0x9c451805503ca 0x291c027866680ab) (w 0x17442ed874f0fd2 0x194428189bb0762 0x23e450a91470372 0x4400788d11176))))) (q (q (q (q (w 0x13e02a8027006a 0xd4008861701e9 0x3c4688a15009e 0x3442027c0270022) (w 0x23a401188f70df2 0x5146484023809e 0xf22011c04f0046 0xc840bf84cd171a)) (q (w 0x8c02a8027001e 0x15c3cb404f89f2 0x17140c9804f1022 0x3c4dd86f91d4e) (w 0x222416f803511e6 0x15445d80271146 0x20fc47b404f80fe 0x234444482df009e))) (q (q (w 0x228c02a88bb001e 0x13e01a88f3004e 0x33c08a806111e1 0x13430688f701ea) (w 0xd400888f3009e 0x1be4214404d8046 0x9c008800f009f 0xfe4023804d006a)) (q (w 0x1582030c04d019e 0x277c3cc8bc508de 0x22ec47c800f11a2 0x1f54676406f80aa) (w 0x6e447488a300de 0x1834030820511e6 0x8c0138055006a 0x13c03b4061809a)))) (q (q (q (w 0x9c0208011001e 0x11c0268023006a 0x8c0358ea68047 0x184479807f009a) (w 0x1be41494023806a 0x20fc1a188f711e2 0x23ac44484ad05be 0x23cc4dd88bb1146)) (q (w 0xd4013802300aa 0x3c468804711da 0x21c468404d80fe 0x76c01388a3001e) (w 0xd4479848b0022 0x1642027c0410046 0x13e026804f0df2 0x239c5f184c300d5))) (q (q (w 0x13e0268307009e 0x18647381db163d 0xd4479804d2256 0x23e453a88631006) (w 0x3c4688011009e 0x22ec020802311d6 0x1ffc18a404f80aa 0x11c4768d7b0fca)) (q (w 0x3c46882e111f2 0x9c00881db1146 0x21b402a88bb011a 0xfc401188eb009e) (w 0xd601a88f30082 0x35ec47b8d430fc5 0x23e402388ed0df2 0x26344748e7505c2)))))) (q (q (q (q (q (w 0x21b4046803511ce 0x228c47581db009e 0x15445d8023009a 0x23440088041004e) (w 0x55c65e400f801e 0xd440fc895a8023 0x12fc0318c768047 0x3c47a4027897a)) (q (w 0x20e43d68c70806b 0x136381859c8083 0x13e0078eb511e9 0x2fa431c83a7089d) (w 0x53c1ec8a350496 0x15602385db0dde 0x25bc381804d085e 0x13438186f0809b))) (q (q (w 0x18e1e788ea809b 0x37a035c18b1175 0x109c29787e90baa 0x41640e0406f8fa6) (w 0x1ebc1f58eed0c12 0x26447ff80631f8a 0xacc138806f0d4a 0x2c64319841f00d6)) (q (w 0x281c368863b0cae 0x11c476883b1072 0x1b5447b83470bb6 0x1acc41d8a072022) (w 0x23ba035c8d111ee 0x15544514077809a 0xb2c41d407f80d6 0x11c47b88ed0d66)))) (q (q (q (w 0x39420f852c8107 0x44243b38b19025a 0x2cd431d85b51176 0x1c9c3cc880304ea) (w 0xcfc1a6834b0fa6 0x20ec41c8843143e 0x34e447386b314fe 0x1aa425684b511d6)) (q (w 0x1ac18988ed0106 0x1fc023807711ee 0xb4203bc00f0bb6 0x44241b489ab04d2) (w 0x76c6b986f71176 0x13403580770ace 0x39fa026c00f00fe 0x1b7c5ab86f1089a))) (q (q (w 0x196c37d81231e26 0x17845498e9e80d7 0x89c110816f1d16 0x48c023812506be) (w 0x2bac37d806b0cb6 0x13447a406b8cb6 0x17ea026c00f00d6 0xf841c7405f80be)) (q (w 0x1de007861880d7 0x241a03fc00f0a45 0x3c3874083801e 0x2260078948810f) (w 0x1c4a045c00f1285 0x3c49d408d801e 0x2b60078b2c8157 0x3d22057c00f0a49))))) (q (q (q (q (w 0x3c15840b1801e 0x3e0078f688173 0x6fc2ee8f7b05b5 0x26a05ec6ad0bbe) (w 0x242452083a90d5a 0x35d45e4409b8c12 0x6dc07684d303ce 0x260454488ec817f)) (q (w 0x31629d88ec8187 0x3263568eed0fe5 0x5ca065c1b71d7e 0x33630780bf0366) (w 0x3c63782dd0135 0x6430780be819f 0x32e05180ca817f 0x36e0db8afb05b1))) (q (q (w 0x36c0428beb09c1 0x23ac0db8ae311e2 0x2fa402940db8196 0x360c46883d104d6) (w 0x11c4768e27095a 0x23ac0ed80db11f2 0x20e44ef87ad0196 0x6dc06788f30d66)) (q (w 0x228c17788ef10da 0x33e637800f05ba 0x3360db80190199 0x20ec6a185c911ed) (w 0x6dc71388d10d66 0x37e2a088ec81b7 0xc3416c80851b02 0x6dc1898d4311ee)))) (q (q (q (w 0x26d47bb40e591d6 0x2fa401b872107d2 0x23441418e351d7e 0x20ec41c87ad01ca) (w 0xfc406d81b70d66 0xb74177886d0196 0xb7404d8ce681cb 0x11416c40e7801e)) (q (w 0x23b41b48567181a 0x277c4f986e70dca 0x1acc41d88390e86 0x23c4073809b11e6) (w 0x32c47581b701ca 0xbbc43680db11f2 0x3c63780cf1146 0x3e9c476404585ba))) (q (q (w 0x277c0ad8d7d11e2 0x26e1b486b31072 0x18243fa83d10185 0x1fcc04d88f31396) (w 0x51c75f836906fa 0x11404f8a63029e 0x23e406588eb036e 0x228c177886d01b6)) (q (w 0xb740078c6f019e 0x145c03980cc808b 0x11447340738032 0x31bc00782dd00e6) (w 0x228c177886d019e 0x1ce02688f8808b 0x32a04dc2890201 0x176c6d940c385f6)))))))) (q (q (q (q (q (w 0x29630780a48197 0x7a2066c5dd1dd9 0x168c03540db8c0e 0xae01584d080d7) (w 0x362059c5170165 0x11c1c040d9894e 0x1b612e806c808f 0x1cb2072c2e30489)) (q (w 0x1ab40ea40e78356 0x3d621688ec81db 0x23b207bc43511d9 0x10cc47641018b32) (w 0x41e29f88ec820b 0x23b2084c54311d9 0x152c47641158b12 0x3c607888ec822f))) (q (q (w 0x23b208fc53711d9 0x152447641218a9a 0x49629988ec8247 0x3fa093cf6d11d9) (w 0x149c21b40ff8a4e 0x4b6293843a8253 0x22005c5270015 0x149c2d640098a4e)) (q (w 0x4ce17b815c825f 0x1b2059c0b30449 0x15cc07d406d89ee 0x4fe136895481f7) (w 0x23ac47484a519fd 0x388c12680fc8283 0x121c73780368287 0xd74176414589fa)))) (q (q (q (w 0x101c747802d0cde 0x17f20a3c2f51396 0xd920a6c5df037a 0xdec20381470cca) (w 0x163401b85450556 0x3a94104814b0bba 0x9ec0a682d705a6 0x356c1cf41478c0e)) (q (w 0x1bec76d89a8829f 0x55624585b882a7 0x15644d583590615 0xc6c29741598a0a) (w 0x1f4c35486a70c4e 0x354c295415d8e86 0xf5c3de875f0126 0x4a2049c461095a))) (q (q (w 0x18e4006866108f2 0x5960bd81c10c66 0x1bf477c80550de1 0x3ddc75f803c80ab) (w 0x177c2ee827b05ee 0x28c4ac8b76807b 0x8da0b4c28312ba 0x3fa0b5c5df0bba)) (q (w 0x3dec057416f8292 0xda0b9c5dd007a 0x3dea080c55f0202 0x3d140548b41019a) (w 0x3b744fb8609036e 0x163408080ae82eb 0x49c0158023211a 0x48408b85dd005a))))) (q (q (q (q (w 0x8e13e8fff0d5e 0xaac15782f51c25 0xd545eb8a130102 0xc402c827282ef) (w 0x256c84080588063 0x12611c804880b3 0xb2025c00b0095 0xeb2083c1070212)) (q (w 0x1282084c5dd07d6 0x6c20a845308ea 0x13dc78483e516da 0x11b425d89ce82f3) (w 0x12b46cf894b116e 0x626280869282ff 0x17e02f87ed020d 0x2b6a083c1050c61))) (q (q (w 0x13b20d0c6b313b6 0x16ca04ec09d0d46 0x3d401641a38872 0x6c631889b10357) (w 0x41a0d5c1ab0c61 0x11d434a41078bb6 0x1b9433c8b508367 0x11220dccdf317de)) (q (w 0x62480541bb8cf6 0x6ca0c4c501090e 0x178431841b387da 0x314409340f781ee) (w 0x104a078c0f101ee 0x28942e241278786 0xd439e883b11e6 0xf8c49b41c19146)))) (q (q (q (w 0x74675586de8393 0x17b209bc13b026d 0x202c50f87490522 0x766824803483ab) (w 0x36ea0eec6b30069 0x76c53e41e386aa 0xd40f2c6e10ca2 0x3c342a882dd03c6)) (q (w 0x296a0f3c04f03b2 0x200c4dc81110ee6 0x18c25688f30fa6 0x23c15a883b1086) (w 0x2344034874b0122 0x23bc45d88e703ba 0x2cc05a88f911d6 0x15440ed82dd03c6))) (q (q (w 0x79c02781d91e1a 0x2ce1ad84d480c7 0x23ac0ee804100d1 0x78c03181e511f2) (w 0x154478681db05ba 0x10601a804f03b2 0x692031c0310015 0xaa403e802d033a)) (w 0xb745ab81130556 0x10601a804104f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4650225376860451096516206047551847865478529048),(1,56826403581735156210996945932777668632),(3,2878016373708952977426),(4,734173611150237787),(5,878288799226093659),(7,12215287865),(8,58488607920744742426070452778230448153),(10,64473561576999749432685049346540142616),(16,756674562896650293),(17,76472823200360797847330906),(18,217708402933788),(19,102761830983055371455897618),(21,842272647731691668),(23,222656339492894),(24,76775423468534994893578399),(26,120),(28,13020446739),(29,1769950939722211349),(30,124806852157593),(31,1878069770197835800),(32,1139527817404784697),(33,999917327528452279),(34,12080586809),(35,9408686257138436579481),(36,23576378033471526839533598),(37,5977456734395329323099),(38,17114734827),(39,12215058489),(40,106664641708183),(41,128650981294130),(42,140204713009377),(44,70729097265500169579045018),(46,4464535452037144838166),(47,71032952209546890452729946),(48,12987516751869222199393),(49,42207735432871775190279287623795302491),(51,1531270608053510173),(52,2089050),(53,1148536116372643993),(54,7933059328928870998195),(55,8458787370701284295468230124126252),(56,873797844385112213),(57,16175161470),(58,9335011870834148286613),(59,131957033337000),(63,1008925627905540248),(64,116558635663509),(65,13422755912),(67,141304291885280),(68,16107110512),(69,15704457322),(70,141304291786976),(73,31608786462671016038207006362941422846533255233559),(75,1540348728828452886),(76,557138306830746684840423358600),(77,139102516633763),(78,1044957173837914265),(82,1148528418717360297),(83,207266465456159),(85,15033368672),(86,64382236690005368275009700),(87,8265141262350883684502),(88,55012803315553413828378772),(89,9334867747948685631636),(92,123159664590943),(94,1022435325665271983),(95,8855342480073038307481),(96,1053944579600883794),(97,118209782292633),(98,122059347935322),(100,118209782374566),(101,129208186953897),(102,14430003366),(103,123157382897721),(104,68008866511834724789567636),(105,9445872505652732403868),(107,118210990252185),(108,12765628835850292469837),(109,1085486271345270920),(111,16980385882),(112,19948530550873675889049618),(114,115463853326546462927396911),(115,126033653010645780638638130),(116,64986920942716722231877780),(117,1860088912765796434),(118,64987068561715754884776084),(119,70126036267705661620773000),(120,8892393622245230207066),(121,42207877387435827216551058902096429093),(122,129206375243866),(123,129758144258138),(124,579420619274494026695689256985),(125,13909417057455664980053),(126,968378385771700377),(127,837756402579759195),(128,122609976328282),(129,1032535693074685862486204670002),(130,129206509461594),(131,129758144356442),(132,118211057582275),(136,12765570287405265018909),(137,959370087005331609),(138,123710025097306),(139,16980222042),(141,123156108083349),(142,132505581199526),(143,13624369242),(144,16979828826),(145,14295474266),(146,14966939738),(147,117111545995459),(148,927853687049044059),(150,1053955576194228315),(151,9371954918370355429467),(152,12618536800306984607799),(153,6752323569931961704584),(154,1558297154224300058),(155,1540278906819960863),(156,115463853326510728799469599),(159,762596454446163486473525157912),(160,963886876610805810),(161,968374537346736281),(162,1013428127148654750),(163,8892235968220457509030),(166,15570755747),(167,57496047646922601267340164850164236309),(169,1148557009375387831),(170,1585329197751541792),(171,1585320401456832537),(172,77078356111398031148523707),(173,1720444884228071486),(174,126034501673480205600514099),(176,8301940156211544694937),(177,140204712927419),(178,5132031529854873621822080963371099),(179,124834024422115639682359330),(180,7969961818228566450329),(181,124808865194133),(183,1004404981955256411),(184,1558363125123342362),(185,562092485872783823245426466978),(186,76775681844548667346165929),(187,626461739957447016202626285720),(188,594278926635940280115173695656),(189,100067035119783),(190,544997684500242511),(191,7748727257968783166559055533113410),(194,8338730055520220381347),(196,8560302678326568566937),(197,15772082357),(199,70729171052474814881349786),(200,1058470169394167970),(203,106398090135932982180126741),(204,8560118012049813168264),(208,4464621033075992436809),(209,106394364519707962598236254),(210,92369178271801),(213,8707921672959698370650),(214,1324112719359836199),(216,72846488553454368481050714),(217,1044953325077389465),(220,7748194939520650084369851964686360),(221,1765480880501809182),(224,131957100282024),(226,26297014565956549695709207),(228,72544183261977089980006456),(230,11437233557518980341782),(231,1720444884227678255),(232,1153060608667197627),(234,15532703504998559531061),(236,12215189561),(237,15034138719),(238,376),(239,1058470170266607778),(240,945900135958439087347237044270),(242,8265105217608932647033),(245,72846340749793457857699976),(254,14315051745353585434690),(263,1585390222660296784),(269,767559397573095418553797328927),(270,933443363796670667058848587832),(280,76473265913198172744007844),(281,544982289659535380),(282,115463336817676664395079716),(285,10256777031044749778965),(286,887275654629646392),(289,9445872508951938793640),(291,9445881516149381341352),(295,129206173876410),(299,1783452393560965160),(302,959377233696678041),(313,9371792768990681841823),(326,15570641059),(330,36573142359167619555549221),(338,72846488553457669633605800),(339,117661972283475),(347,1022576859312876617302698024990),(351,767587508751158529750236323878),(352,1697919189308497962),(358,110514207580329),(370,1787965339506991138),(372,100063678767129),(373,1603340848153141321),(377,76473266012291109381177531),(389,9335110964320205766843),(390,628944572244982827601775485086),(392,1630372891680661578),(401,72845750562080487003160745),(402,17181958303),(405,1148541064644616367),(408,12618009845614806229017),(418,1148557009375371451),(420,208915598368797),(428,139101912670395),(433,7859159751647963717785),(434,138552223965370),(437,909835989534859443),(440,28714792440736857998065692),(444,2877975834164675854366),(450,63476924875601423528929895955445506079),(451,4686017992405652463672),(453,139650796044470),(456,544989986441961492),(457,118789505945952442181124114),(462,1468227909583437895),(466,1860045475479511093),(469,29017208394613598349279262),(473,124808865423509),(474,7600914343464887795865),(477,959367338091905177),(480,881511234578519723293373120548),(483,109964384469141),(485,1148557009039925429),(486,1860056470931546191),(490,12618144951404268740681),(493,9408807868623234646169),(499,17114521783),(505,12544168821176234745927),(506,1720514702142562366),(507,13577884625319523893356),(510,534850852836411352306643288212),(512,1148536666665304238),(513,1153060608600088763),(514,1747465382212231196),(521,111064164892867),(523,9445872508402115453085),(525,1139540463869141155),(530,7343049350197241128486661276581930),(531,227054654545955),(546,544997684567212080),(549,13624737989),(554,15570870467),(558,1585329197751689295),(562,210015244394575),(563,57496048243611211470866455578490322997),(565,100065961246871),(569,1080992568462647392),(579,123710025162926),(583,945824577541238800366258470942),(597,1878054926387961875),(603,4685981960310501392457),(605,1540292101295194191),(618,6936791018366443921556),(621,1153060608600088757),(623,1153060608667295931),(628,1017936125761994903),(642,1148536116775346377),(643,873802793596797078),(654,132506923491529),(666,213312839983132),(682,15772115125),(690,1139527817136480450),(696,626462949805720937454579925144),(706,1603343596931948585),(714,1008928926440472767),(719,9334971342286396809370),(739,139103321956523),(740,140204712927415),(741,1878047777616207907),(742,11363577186163292930067),(743,9445872475962764271764),(748,208915598319661),(754,128651250049080),(755,66526561083412),(764,4464594001031323910194),(782,113945944462624711506616402),(784,8301994199407677218969),(788,11437526295343385714710),(803,195720250826797),(808,139650460467263),(814,132507057873052),(822,131957302050973),(832,905327990988415126),(839,1540282755446382662),(841,127557846098115),(842,1044957173770666137),(856,1860056470931521615),(864,1860056470931300383),(902,1153060608600187068),(907,213859441066002),(909,216058464321554),(910,1139539913509134509),(914,224855362748446),(919,117656267776091),(923,213310356422684),(925,220457316237342),(927,222656205258780),(928,213860246470686),(929,3416427),(930,217708537167902),(933,1148557009375371445),(936,15168192693),(937,208915598368813),(939,117110270763157),(945,3514649),(955,229253677752355),(958,8892344063958369771673),(959,3481897),(965,1517740015546105896),(967,3416373),(972,3383607),(975,1540282755446251587),(982,3383639),(983,15571017923),(987,3252549),(989,3252551),(992,4464553463685130420277),(993,1914069978505052168),(996,11437553315291949621270),(1001,3416411),(1003,66526158405705),(1012,229254751731762),(1025,3514721),(1028,544994935116857380),(1029,3449189),(1030,6936791021113813442668),(1047,1558297154224316442),(1062,1540282755446284355),(1063,1062978719843754157),(1069,16980287584),(1074,115463853326546462927396895),(1086,123709958054089),(1090,68727597342749),(1109,4464593996081776746537),(1115,14094852773211485650975),(1126,139651869827254),(1132,108310016311332),(1136,1153061706232447158),(1152,66526561083465),(1178,1531340431739732021),(1189,210015244501039),(1192,15704498297),(1197,846779546430947482),(1199,129758144274627),(1203,215509513912350),(1208,1720444884026351671),(1209,139104127639708),(1213,71637488735172821102379162),(1215,25692477869176789232009237),(1217,216059135492124),(1218,2878034374362090684444),(1224,1925298),(1232,186926976639058),(1234,1531271707766464541),(1236,140204713058526),(1237,140201558532283),(1241,1630365194897940522),(1244,26374594578),(1245,102266796671027),(1250,15772483750),(1253,132506923229353),(1254,968391031363518614),(1257,118211795820694),(1260,1022435325195337879),(1263,3383679),(1264,25703686200),(1267,3416405),(1268,12986944728737325310021),(1269,66526158405700),(1270,4464621033075992297528),(1273,14093884491596361850967),(1275,100617462030486),(1276,9408686257138100986029),(1277,15772115127),(1280,1720444883154198590),(1283,3416445),(1285,122060220686486),(1286,4464621033075925188664),(1290,1144037462735388731),(1292,8560262144832692625603),(1293,210015244378174),(1295,3449209),(1297,139104396091548),(1298,3416421),(1299,11363577185613537116185),(1301,572023680512278584),(1305,123153825914971),(1306,113262516822174),(1307,69827109437502),(1309,140754602877135),(1324,1558298803491758106),(1325,12987016787982039982112),(1327,855786745685713044),(1332,15772483782),(1337,3481969),(1340,93700089840237626924662839),(1341,3481929),(1347,1603468390025469988),(1351,130307833209004),(1352,127558517186767),(1357,139104396091605),(1358,1153060609002741948),(1362,4132570630348928827422),(1364,27986313341),(1370,27985420395),(1371,1603340847549161545),(1376,124258304442537),(1377,11363460092572981239833),(1385,195720251088973),(1386,534984030597854537199767975508529161715771),(1388,1603340847549096009),(1399,195720318378020),(1400,13289054371),(1407,1720444884228071518),(1409,1585320401255981136),(1410,12987016787981838770249),(1413,186923084324937),(1415,1751970081485447198),(1418,227055728476210),(1421,544985588395606036),(1427,572023680512303195),(1435,68727597793336),(1439,68727597834296),(1447,15168102581),(1450,1531273906789720089),(1451,139101912670389),(1453,218259165700130),(1458,8191322749861524390040),(1462,122060220833993),(1467,15168135351),(1472,1603343596327903268),(1474,23576045938027306682605586),(1490,1044948376536735902),(1492,77380144830938067863404720),(1495,1144036913717919918),(1496,554662427526912150489925845128),(1497,112712626946228),(1499,106398090135930782821769248),(1500,16980385964),(1501,16980287660),(1504,1720444882482815007),(1505,104465886896278),(1506,1720475121737383995),(1511,1630397080936497259),(1515,1139515171880214698),(1517,6973441285741611827262),(1522,1053958868621434964),(1523,1540300897656692806),(1524,15772205222),(1526,1720444883153936415),(1527,1720444883153903647),(1528,11437481256048577101871),(1529,208915598319645),(1532,9335110951675620638893),(1534,8560302678328850587844),(1555,7933059332228681064584),(1560,1720444882952609847),(1569,1720477324451766366),(1573,140201558532279),(1575,1085496717980811420),(1579,89464975092337560468619289),(1586,1062978718233125037),(1591,98967321780281),(1595,3136257265096450080786),(1603,1139543212648317130),(1604,186922681647181),(1605,1765480878152605755),(1607,337809559236395026),(1609,2804103275731411501080),(1614,102266125508775),(1616,544994935116832809),(1629,26106159122),(1631,881451695461622613919794446364),(1632,10330856755609085313032),(1637,6863008520379243937848),(1639,7932955736791659724953),(1640,1585320401457225801),(1646,1153060608600088764),(1647,115463853326510728799469615),(1650,14227824723),(1651,131957099847791),(1653,213860716535842),(1663,66527030820914),(1664,11363577187812761837597),(1665,13504102090495597592622),(1666,1540282755446382614),(1668,1458275),(1669,1720568580225638479),(1671,128657222557782),(1675,118210856075422),(1676,15839617194),(1677,544982287914541075),(1678,16980287578),(1680,20106297634198736015212106583418060828),(1682,118210990121110),(1686,118210990366873),(1687,216059739791394),(1688,9372026982012914884704),(1689,12618144956902162472982),(1692,132506319511753),(1695,124258102993071),(1697,229256563482677),(1716,186923084324884),(1718,1139513522209980564),(1725,1540284404982276118),(1726,1720444882751512638),(1729,1540284404982276166),(1731,140204713058494),(1734,1387139475112747028),(1739,572023679639838782),(1742,66527634800690),(1743,1720444884026613847),(1748,12987079847173117632589),(1749,544997684500004920),(1750,76171071450858006582247596),(1754,132506319184041),(1755,139104395993275),(1756,1085485721992110233),(1762,13020651699),(1767,15168135349),(1779,66527030706212),(1782,66528037658660),(1784,1657386792527847503),(1785,1720444884227645487),(1788,855787295844245531),(1798,11437233557519181594646),(1800,7859159751647963676825),(1801,11476992165),(1809,968374537346662553),(1830,1058459173740961950),(1832,1022576859977044977297568448542),(1834,127558516924591),(1845,968380583385489559),(1848,64685132308770366667554967),(1854,9445872505651323117724),(1857,15101239468),(1861,1139539913508995228),(1865,138551150198949),(1869,968391031027605652),(1871,1139543212648120490),(1876,115457101750653244953444382),(1879,139102516650165),(1889,8892393620597372215465),(1890,1148536115768443030),(1894,1044959371854274718),(1897,855784546662473897),(1899,999917326454472854),(1902,104465887043753),(1907,9445818463005819003055),(1909,1022435327208923319),(1912,1148536116775297198),(1924,968391031027835033),(1927,129208187281609),(1936,102816351060133),(1937,25503285373),(1943,1067452629435916436),(1950,1622179),(1954,139651869827258),(1955,12214296627),(1959,206720401080441),(1977,7158138430403755819156),(1978,6936791021115222990996),(1981,968380584794800279),(1983,959373385405841557),(1986,1720477324451766382),(1988,131949516382244),(1989,226511610380409),(1998,918837140468826260),(2009,7158196988744320671892),(2016,99517749035165),(2018,13020602547),(2026,1603350193397997645),(2028,15168192699),(2037,195720250949668),(2039,117110136520853),(2040,106664641708181),(2041,106663500767381),(2042,8892389092256921264297),(2043,1720498217320177774),(2047,1482915),(2058,1080962877890748475),(2066,15704498285),(2075,1058453127299514548),(2083,92367097372727),(2084,100066833408057),(2088,1720507014755377246),(2094,102761830983068566870712357),(2107,954852741670437013),(2111,1860040527677186101),(2118,873797844385079445),(2119,968380583385440407),(2134,25302007933),(2135,16107151481),(2142,93095110340545198871167012),(2146,815249400968618132),(2170,1148539964663218358),(2183,139104395993269),(2216,72846340749790159054356616),(2242,12214247475),(2244,16108044397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2451806 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f643b8d971101 0x3bc2020c5590081 0x1d405841e393f2 0x2eec13e8ff5015a) (w 0x196c20d84db0dba 0xe84632840083cf 0x3c2427d844b0792 0x1d0c5e78bd683d3)) (q (w 0x7d61d0857083db 0x7de5008d7d123d 0x277c0fb8feb128d 0x1aec41d8839144a) (w 0x23ac4f988f283f3 0x81647c820391e2 0x3672101c9e10405 0xcc449442079e8e))) (q (q (w 0x7dc03e893f119e 0x9f47f742098ca2 0x277c3d68208841b 0x24a2104c6b71072) (w 0x822108c5690ada 0x347403f84cd041a 0x82602080350aa2 0x3e74058c19d0161)) (q (w 0x2c4157420d84fa 0x1f407c88ba8163 0x83432880b104ce 0x82426583c9001a) (w 0x2eec68e80350082 0xfda006c5510ab2 0x41442b68d3108e6 0x210441c8a7313be)))) (q (q (q (w 0x3ba03ec8f90d76 0x3dfc0cd80ad0c12 0xecc2b883eb1f8a 0x345dd84c9003a) (w 0xd42a88d1d00fa 0x26c106401d8082 0x2d9203ec5591776 0x424096803308f2)) (q (w 0xabc0cd80b08067 0x2c40198fc48163 0x15645dd8d1d003a 0x7d41e4401d801a) (w 0x1564006801d098e 0x23446688010801b 0x15b468588e710da 0x200c41c89df1402))) (q (q (w 0x2ddc47c88ef1086 0x2eec35d82131a3a 0x340208551006a 0x55c43640118766) (w 0x29c47886e5197e 0x277c41d8a250ada 0x7642188031072 0xabc0c388ef11f2)) (q (w 0x9ec1098d1d0022 0xd45dd800d0d76 0x20ba006c0410aa2 0x7dc49f89290422) (w 0xac52f80dd06d2 0x227425688aa8023 0x251c467892911ca 0x277c008865103ee))))) (q (q (q (q (w 0x1aec41d88390fa6 0x3e74031802a8023 0x277c1fa406384fa 0x23bc35a86511072) (w 0x3c241e4806301df 0x1ec08980b30022 0x154401a8041001a 0x15642ad8bbb1a3a)) (q (w 0x23cc03088ee801b 0x4635d88431006 0xd4020874b0aa2 0x1d42031c00d00c3) (w 0x156468e83b30066 0x18c1f38063078e 0x8f447840f9801a 0x42603f88f3099a))) (q (q (w 0xcc1f584c70ae1 0x3f1408485591a3a 0x2eec01a80410162 0x3e42a8800d0e96) (w 0x9ec8c4880c8067 0xd407c80330213 0x23aa019c00d0e96 0x1ebc1e440f99b06)) (q (w 0x2cc03b80631e12 0x343a5803300f6 0x3932006c5591776 0x17846278e8b0862) (w 0x1040f380ee8067 0x136c0468d1d006a 0x642031c00d0aa2 0x106c031827b0bb6)))) (q (q (q (w 0x18e0068bbb0cc6 0x233400581291d3d 0x2fe4100802b04e6 0x7dc47c400b84fa) (w 0x1aec41c89df0057 0x2ec20c8c65101df 0x13ec1e480330142 0x7c00581911e12)) (q (w 0x18c03d81130166 0x154401a8041011a 0x136c2ac855b1a3a 0x15c2019cbbb001a) (w 0x17845a7806107d6 0x198c20d84c91efe 0x186019800d1776 0x18e03f895f0999))) (q (q (w 0xfac74581fb01d9 0x3f140318fc50d5a 0x345dd86630162 0x62c03085510ab6) (w 0x2c144774061801a 0x347447388f311d6 0x7a435d88431006 0x2eec331855900c2)) (q (w 0xcc3a58551001a 0x16ca006c0350082 0x210c40188ef0422 0x1abc1d4832308fe) (w 0x26c03a8f7f015a 0x1324265800d04fa 0x20e44ef8d1d040a 0x194401540338aa2)))))) (q (q (q (q (q (w 0x20e44ef8d1d0066 0xae01a8f4f0aa2 0x15ec1b48df90a55 0x277c47584ad03ee) (w 0xce41d88390fa6 0x2b02015c7570055 0x341f281790766 0x1841d98d3880c3)) (q (w 0x342a8802b0996 0x1b942b6891e8057 0x1f40c840619b3e 0x18e68e80350082) (w 0x14ac58a831911b5 0x23ac37184ad0346 0x277c40181f700c2 0x20ec41c88430fa6))) (q (q (w 0xcc47886070ba6 0x23e435b85cf011a 0x18c13d8f2f218a 0xac2a880350082) (w 0xce5dd8d1d001a 0x3dcc1f08149025d 0x66c7bd89cd09da 0xf0c7e282af0162)) (q (w 0x2eec01984f7099a 0x3401585511a3a 0xda45eb86508057 0x7e484789d28067) (w 0x13341d783c30066 0x61c68e8bbb0336 0x15441b18e111c26 0x1ec089851104ba)))) (q (q (q (w 0x3401a80410056 0x18e09888ee8057 0x1d6096847921e9 0x1abc7bf827d024e) (w 0x1d5c03483b31ffe 0x1fe015800d0ab2 0xf0c209807500d1 0x156403e80b11f8a)) (q (w 0x1fc015800d1776 0x1d2c01a807f0212 0x2364266402b8056 0x97470881871a12) (w 0xd4015807b0a22 0x4c445d402b801a 0x1d67c587ad11de 0x178403a806d0d5d))) (q (q (w 0x347400680351efe 0x136c36d841b0aa2 0x1eb403140758056 0x18e45d86bb1072) (w 0x10403a80b100da 0x2eec68e800d006a 0x1b6015818b0aa2 0x3fc278813d07f9)) (q (w 0x3bc8478f7302de 0x66c266800b0786 0x2eec2ad8559011a 0x10401985511a3a) (w 0x144408984db006a 0xac03d82af1c26 0x1b4006825d06c6 0x3dcc06e8a588017))))) (q (q (q (q (w 0x23bc4758d7b010a 0x20ec41c87d30f5a 0x3192019c0690d76 0xcc03583db0252) (w 0x1b6c0cd84cd0786 0x1a42a88bbb0ab2 0x144412e82af0016 0xac26d806d00f6)) (q (w 0x2e01a8041001a 0x277c47c81db1885 0x14c2006c6b71072 0x3abc005402b8632) (w 0xce02489b28017 0x2642020c2fb017d 0x2e425b40498192 0x20c044808b0156))) (q (q (w 0x1ac067820280d7 0x8842ed8e8a80d7 0x2eec2ad806b19ba 0x2c47c808d1a3a) (w 0x461414d406b8aa2 0x1adc41d878f1146 0x1d6067806280db 0x33442da810d1925)) (q (w 0x239c03688ef014e 0x1b8c35b88431006 0x33c4f081f700c2 0xcdc141807480db) (w 0x23ac256852b01ba 0x1b8c35b883b0fa6 0x27840fb836900c2 0x42c4c14075819e)))) (q (q (q (w 0x29c66885b512ce 0x239c477806d0cfa 0x1adc421880311e2 0x7dc03086e30482) (w 0x5c2036c0cf13c2 0x1b4141833701ba 0x1b8c1b48075016a 0x20ec03081f70fa6)) (q (w 0x2c06786b713c2 0x2eec1ab82130aa2 0x1b647c80351a3a 0x27840fb83690615) (w 0xd5c2a8800b019e 0x23e401a8d1d1776 0x1ddc0e2406d80da 0x23ac04b84ad109a))) (q (q (w 0x3aa03ac94b10da 0x29c09f874516b6 0x1d405a88ef19a2 0x19f447385d30c8e) (w 0x1cbc03088f11296 0x1e3c4ef87ad1006 0x20ec41c8843144a 0xd406788a30d6e)) (q (w 0x1b42a8800b0972 0x99c4c840759a3a 0x29c109898480fb 0xa740878bbb1a16) (w 0x334403e80f30532 0x239c12086e311de 0x277c401806103ee 0x20ec41c88430f1e))))))) (q (q (q (q (q (q (w 0x2c06788a30d6e 0x1d468e806d0aa2 0x1ae47c803500d6 0x1b62a88a331a39) (w 0xdec1be8f7b1dad 0x10e5bb80430bba 0x22ec0ab83771309 0x19f4668864710da)) (q (w 0x289447888a311ce 0x1ba44a588031076 0x210c41c89df0dca 0x78203ac0cf0d6e) (w 0x1d4159894b0626 0x20e44ef86e911de 0x154403680cf0d6e 0xcfc11840758016))) (q (q (w 0x182414d8f2102f6 0x1ebc13381d10d2e 0x3f643578a23019a 0x15e02b816b00f2) (w 0x17ac3a28b5b0c39 0x15c74d83af014e 0x200c3238cd1027e 0x20ec4218a250f1e)) (q (w 0x414433e85d30d66 0x12e447888a311ce 0x33c03a88ef016a 0x252c2a8800b00d6) (w 0x5a468e806d0dca 0x13ec03686e906d2 0x33c4f0806b00ea 0x15e01a800b0aa2)))) (q (q (q (w 0x1ba41b486dd05e5 0x1adc41c89df00da 0x15c201808d0cb6 0xd40058551019e) (w 0x2ddc2ef804280af 0x15e02b88f88087 0x1b60678a331995 0x3cc06186470039)) (q (w 0x84135905111e2 0x20e44ef883b144a 0x740db8048803b 0x228c46881dd0042) (w 0x33c51988ef00da 0x15c035800b0aa2 0x7647c80351a3a 0x12b40bf84230a51))) (q (q (w 0x340c046404991e2 0x207c024861b0806 0x12b409b86b1005e 0x1f4c00e83f111d6) (w 0x90437187ad1076 0x20e44ef81f700c2 0x154400580cf0d6e 0x12668e855111de)) (q (w 0x36e42ee846b0b3d 0x15648288d3913a6 0x60c4ec89d280af 0x15c1418b77066a) (w 0xda4185855906b2 0x1242ac83591402 0x347442d856d003a 0x2c2a880cf13c2))))) (q (q (q (q (w 0xe72024c8f9006a 0x12ec3f487450f76 0x9ac1b98d83095a 0x23bc12088d111d6) (w 0x347445181f700c2 0x20ec41c89df0f5a 0x12400e83f10d6e 0x15e0058551019e)) (q (w 0x4bc7bd801b184d 0x3bac0548af11582 0x274c5b683e51a5a 0x347451989e11886) (w 0x2c2a880cf00ae 0x23e401a8049003a 0x2d404780e08037 0x4ac47580631176))) (q (q (w 0x6c1a28010803b 0x460058551019e 0xd2024c64f15b1 0x10c44d540118022) (w 0x264437b8dc5024e 0x1862a881da80af 0x1e7c10e826f000d 0x24dc0e484731b3a)) (q (w 0x20e43d684d91272 0x1e35b883b0eee 0x176c5f48ac102c9 0x1c02bc05713f6) (w 0xf441f883450656 0x1a448f84ad09b2 0x1e35b88390f5a 0x15e195805700d1)))) (q (q (q (w 0xe406e8c8f0a61 0xdfc5e185dd031e 0x18e034828316ee 0x1ddc031918500a5) (w 0x136441d87d307e2 0x1eb46bd8085095a 0x15c03486b71072 0x228c00880070656)) (q (w 0x12b403084d907a2 0x20e43d6801b00d2 0x154400580cf0d6e 0x95a003c03511d6) (w 0x11140c68b5b17e2 0x36742c28647141a 0x289447891891bda 0x1ad441c87991076))) (q (q (w 0x3b12008c26911e6 0x69c0da8e0d010a 0xfac3d780cd00ee 0x122c00889911b8a) (w 0x239c47788f31176 0x20e43cc88a300d2 0x154406783450d6a 0x6c00383e70016)) (q (w 0xf0c1ee836a80af 0x2eec09681e31b8a 0x15641ac850500d2 0x6c003805702b2) (w 0x23842ca4007806a 0x15e37d86f11352 0x12b446883a511e1 0x1c00d88a300d2)))))) (q (q (q (q (q (w 0x154406786b71072 0x7f2030c8eb0016 0x4438b84890916 0x3e2445d8dab031a) (w 0x12cc47788f311e2 0x33c4dd8053096a 0x4645180690972 0x47424e8a9b1dcd)) (q (w 0xc941c48bb3146a 0x1bec3788a9d1476 0x2c00d83e70aa2 0x1841f38011000e) (w 0x2c2a880070036 0xa423b81288023 0x60479e8e8b0c72 0xa64c885db00d2))) (q (q (w 0x1ee45db8a5b07ad 0x4442ea89b9003a 0x41fc2138d831af6 0x234447581db11e6) (w 0x200c47780290072 0x20e442187d30f5a 0x228c03486b71076 0x40dc0268551019e)) (q (w 0x4400580070036 0x14e2b28e9a803b 0x6845f8845d0d05 0x32ec4dc85351036) (w 0x21b4473907f1586 0x14c46888f31176 0x1e3c3cc880311de 0x1ad441d88391086)))) (q (q (q (w 0xe47f8805113a6 0x1b8400e86af0052 0x154406788a300d2 0x26ec2ed804d0c36) (w 0x2c003801b206e 0xdc44f4401d8022 0x2ec0e682bb07f6 0x6346c685ef016e)) (q (w 0x2e0201cc7370e2e 0x1240aa8039032a 0x29ec3cc88031586 0x21b42458a250f1e) (w 0x20ec42088391086 0x274c35a805311ce 0x234447588f31176 0xa47f8805110b6))) (q (q (w 0x12d425684b31322 0x26ec81b801d0d4a 0x33c00388a300d2 0x44026800b0aa2) (w 0x107c294401d8036 0x12b46c183d1049e 0x1eb447588ef03b6 0x1adc41d88390fa6)) (q (w 0x1c034801d07ce 0x440058551019e 0xb92003c0350036 0x124c123400b84da) (w 0x361c02b80a51896 0x41dc040897a8023 0x37c409d80328037 0x7657f815b0ce6))))) (q (q (q (q (w 0x72014c00711d1 0x6343a18a7313be 0x20ec4208839032a 0xce02286b51012) (w 0xe65f288a70ba6 0x12610d8bf11549 0x40c0d681c300ed 0x6aa028c2b90fd2)) (q (w 0x24402e405392e6 0x322202ec3850b06 0x240406f4061894e 0xada031c00711d2) (w 0x367c06f406b894a 0x8cc213803a80db 0x1eb4252884d1a0a 0xd403188e68077))) (q (q (w 0x1d66738a3680c7 0x1acc1b481ed1075 0x339c47888f300ea 0x244a03cc03511f2) (w 0x19466040398072 0x209442f801c80cb 0x9b40ca81d5102e 0x12946ce8f890ba6)) (q (w 0x23cc47488f11146 0x343c01988a880fb 0x23e403e89211246 0x1c8c48313006a) (w 0x16fc43e403380f2 0x183c0cf407989be 0x116406f8bfd0012 0x8b4018802d092e)))) (q (q (q (w 0x19b41aa827d00b2 0x31c692403180f2 0xc46b682a90036 0xd5413e80790cda) (w 0xc600380630066 0xf9443e82cd090d 0x762e5801c80f3 0xeaa03ec0790381)) (q (w 0x27b46d58465077e 0xcc018807c80ff 0xc5c160403180c6 0x1d40a088d10d66) (w 0x23cc47886730ba6 0x23e401a8031000e 0x3b4c05481448067 0x1fc16e81a505aa))) (q (q (w 0x9ec1b4837301fa 0x16c47c2815b039e 0x71c3c5407587e2 0x117c0f881ef091a) (w 0xc444d9868b0d1a 0x29cc5698aef0d6a 0x21844058a1f0e86 0x234403a885f10ba)) (q (w 0x339c47888f32312 0x1d61f885b111d2 0x123203ec48710f9 0x20e422183b702ce) (w 0x28ac6d5818d08c6 0x174c40489ed0d6a 0x462402288a311a2 0x23a467388f111e6)))))))) (q (q (q (q (q (q (q (w 0x23e403a83f10b62 0x1c0188033006a 0x41742f7403180c6 0x1fa400583b70067) (w 0x2e25389e7144a 0x35f445b806b06f1 0x19e433d80df0af6 0x1eb44ef84a50626)) (q (w 0x23a447986b31072 0x20e44ef806d000e 0x1b601a88eb0d66 0xf5c0a0839b0055) (w 0x15ec6be8be7073a 0x1f4c47588e9094a 0x20e43d689df1076 0x1c943de80df0d66))) (q (q (w 0x20e44ef87ad116e 0x129433c867b0d66 0x23a447988eb11a2 0x1b403183f1000e) (w 0x21b403288a28057 0x10476e8681002e 0x11480a83f10386 0x1acc42187630316)) (q (w 0x1d04399800711d2 0x3e140e788b706d2 0x277c3d683cd0dce 0x234425286b31072) (w 0xac47488f311d6 0x1b40188063000e 0x1f200bc8f9006a 0xae2ed83e51a7e)))) (q (q (q (w 0x26e2020c3e517d1 0x32840dd80658b9a 0x18ec45188650326 0x5ec46886330aaa) (w 0x176c020888914f2 0x1e3c479807907ca 0x20e43cc89df1076 0x18c01880170d6a)) (q (w 0x22ec47c800711d2 0x64c032800a80db 0x1e42aa88891146 0x37c00388e90f1e) (w 0x1b9409d89670e8a 0x37c1c38df30dce 0x22ec036897111a2 0x20e44ef883b11e6))) (q (q (w 0x18c01880170d6a 0xc400b802b11f2 0x35c824400b80c6 0x5c005802b009e) (w 0x2e01a80630062 0x12445d4017a21e 0x3e1450d88e911d6 0x3c41c89df0f32)) (q (w 0x36dc005402b9376 0x228c25383a48063 0x337c75488e911a2 0x20e44ef87990272) (w 0x1ad44dd800f0d0a 0x17e44634049801e 0x3c4dd8049117e 0x23e406f8007221e))))) (q (q (q (q (w 0x3e01886510016 0x1c32018ccdf1d51 0x176c31987090b8e 0xd4005800f0cb6) (w 0x1262e987c0801f 0x228c4688045094e 0x1c00b88e911e2 0x5e00580df1b6e)) (q (w 0xca031c4a700cd 0x2a1a019c26f18ee 0x228c44488e70326 0x1ae441d8a2513ce) (w 0x272c1218c6f0c0e 0x5c014910f0e12 0x2e01a800b001e 0x2452007c3550dbd))) (q (q (w 0x1d0c00e40178072 0x277c4208a731076 0x23cc7c481951072 0x33c47c88a311e2) (w 0x5c06783130d6e 0x423200bc31311f2 0x3ffc357801b0bba 0x9f422d802d1e5e)) (q (w 0x18ec336801706aa 0x5a00dc00b000e 0x23400d800f2312 0x367200bc0070016) (w 0xc5c0f989671a5e 0x26cc5f681cf0dce 0x20ec41c874313be 0x23cc468817d0d66)))) (q (q (q (w 0x23a44778ce711e2 0x1c005801711f2 0x2c4774017806a 0x48408b8e7c8037) (w 0x129436082b6803b 0x1acc41c81db11d6 0x2c47c800711d2 0x742b68c428073)) (q (w 0x2c04688f91b9e 0x34940574065802e 0x1dec697808500a2 0x6ec01785cb0c52) (w 0x19e42b385790dc6 0x14a017c2690cf6 0x16d2028c71d0242 0x1440318b550372))) (q (q (w 0x1c4748c3111a2 0x19c067802e80cf 0x23e401c80651146 0x20ec4f380170bb6) (w 0x200c41c879913be 0x23a447986b31086 0x22ec00d800b000e 0x20e44ef8ff6805f)) (q (w 0x14446840398d66 0xbc5938bc500cb 0x277c00b85db11f2 0xbe00d86b31072) (w 0x22dc2f381970005 0x20e43d689df003a 0x129435988431006 0x22dc12a89848007)))))) (q (q (q (q (q (w 0x228c4d281930396 0x22241f88003019e 0x17ec0d381b700ee 0x1a3c6d483d117d2) (w 0x2340ed88eb094a 0x20ec4f380170bb6 0x1eb44ef88410efe 0x1acc42188031072)) (q (w 0xacc00d800711d2 0x23e433d8679005e 0x1c6a001c8f30016 0x322c21380e3072a) (w 0x280409a852913d6 0x74468856d094e 0x1f4c00b808d0aaa 0x1acc41c89df1076))) (q (q (w 0x19e400d800711d2 0x19e479800b11f2 0x30c69081952179 0x841358d010b96) (w 0x277c41d878f17da 0x228c47486b31072 0x1440f08a0080db 0x19c067806d11a2)) (q (w 0x23e433c867b0006 0x20e44ef80170bb6 0x2c00388f30d66 0xe01782b30036) (w 0x20e44ef81cf00d9 0x176c2bb80650d66 0x23400e80cf0072 0xc5938017005e)))) (q (q (q (w 0x23e4003801b11e6 0x277c00186e50016 0xd447c86b31072 0x9ec0b986ae8007) (w 0x2c0ed40179ffe 0xbe05a80ae803b 0x1e643e48001010a 0x641d883913be)) (q (w 0xef43e140398d6a 0x2342028c3d11082 0x14447340658086 0x182406b869503ba) (w 0xb9c823804f0026 0x2c3c399803905d2 0x772009c8bb11d2 0x4c5e2885f143e))) (q (q (w 0x8c00b88d10ca2 0x23c4001800b000e 0x21401780948027 0x42f2017c6290956) (w 0x9ac69780c3031a 0x10c03280eb0042 0x259c3ae802f1176 0x159c371867f0e76)) (q (w 0x174c2bc85770ae6 0x20ec3c788a311e2 0x33c35b88390f32 0x8ec15e402191d2) (w 0x6346c6816d144e 0x1f2c2548d2f084a 0x1c944b387e90eba 0x174c1ba82690e76))))) (q (q (q (q (w 0x2b52017c7430f1e 0x1940758c8b0952 0x1b9c01788bb0086 0x1d0c4ef87990042) (w 0x228c35b883b1072 0x23c42e98013019e 0x159c005800711d2 0x6c2bc85770ae6)) (q (w 0x4e0058a33003a 0x5c35780bd0201 0x13a4283401784f6 0x4040df80bd019a) (w 0x4c374836900ca 0x1fa42e58d2e8037 0x8c06788a304d2 0x19f4035896711d6))) (q (q (w 0x1b944a58c4317de 0x23a441d883913be 0x174c00588ef000e 0x4c35988bb11e2) (w 0x123c05b85b6803b 0x9dc01d8b850726 0x32244b3837904f2 0x22dc699868f0fd2)) (q (w 0x252c3d689e7094a 0x33c036402193be 0x84475801b002e 0x1b944a583690cfa) (w 0x210c4ef88030dd2 0xc342883b1072 0x23bc00388e90026 0xacc47885d30016)))) (q (q (q (w 0x123a00bc6b3003a 0x36458585b3014e 0x252c47488ef11e2 0x279c3e989df1006) (w 0x1c41d88391086 0x4c00186850016 0xd447c86b3002e 0x3fcc08d81508027)) (q (w 0xe2c1578037211a 0x6c40ff821f03f6 0x484092811f00a6 0x18cc07a8fc516ae) (w 0x176c0838c8701ee 0xc009865b0016 0x176c09081b0802f 0x6e00980030cb6))) (q (q (w 0x22ec46885790001 0xac2b384cf11de 0x6c3288f851886 0xc009861b0d0a) (w 0x33c35b883913be 0x23e4003800b002e 0x804090802c8003 0x45c14183590676)) (q (w 0x285200bc65b01e2 0x5c46889cb0316 0x4c001800b0002 0x29c7284001806a) (w 0x1acc2b684a71072 0x2c00388e911de 0xc009861b0d0a 0x601a88f90002))))))) (q (q (q (q (q (q (w 0x256c1c180090095 0x2ee41118f2f17ae 0xf2c034835504fa 0x443c37e84170182) (w 0x40348029094e 0x34a001c0010b92 0x437e80030aae 0x279c4d08d6c8007)) (q (w 0x1acc41d8ded030e 0x1a44798029094e 0x2647888d10002 0x2447884a7040d) (w 0x2600080690052 0x288c7e0811900b1 0x2e1aa827d001e 0x22ec468827119fd))) (q (q (w 0x1a42e98029094e 0x34e402b400f8002 0x20ec48187e90ba2 0x1acc25387d704e2) (w 0x3c48988c711ba 0x2c0018069000e 0x2600080090df6 0xd541bf804702ed)) (q (w 0x2e13d8001000e 0x9e464783e701f1 0x23bc468815d084e 0x46242e987e9156e) (w 0x20e43d68a25094e 0x1a447486b31076 0x44473400f91e2 0x1b840a982a70fae)))) (q (q (q (w 0x400786fb0052 0xc004800b000e 0x23aa005c5550013 0x3e25381db029e) (w 0x107c0e5825500dd 0x93c0d381d91112 0x3c3c1f280410c1e 0x1f4c3bf87ad001e)) (q (w 0x210441c83bf0bd2 0x27ac2f38cff1076 0x234447382710d66 0x129c3eb88f31176) (w 0x134034800711d2 0x2c00180010012 0x24a001c0090316 0x2c0c0cb879f07e6))) (q (q (w 0x12fc2b48d831af6 0xd2004c12b097a 0x12447840038006 0x1a425388a3008a) (w 0x1540b188d10006 0x2e01a80010052 0x1adc41d91850fd1 0x25fc1c8829c801f)) (q (w 0x76c23388ea8023 0x20ec3e989e7001e 0x3e35b88390f5a 0x35c10b80151111) (w 0xedc073897f0e2e 0x9a4030877711ce 0x2c2c49a8d1b097a 0x3c45d8b551636))))) (q (q (q (q (w 0x279c03188410efe 0x23a406786b71076 0x1a467288a300d2 0xc0058001000e) (w 0x1b841f382a6801f 0x16d40048d7a8027 0x239c69681db11d6 0x200c47789351616)) (q (w 0x210c4f387d30f5a 0x1a435b883b1072 0x4c15980cf1146 0x400780030016) (w 0x601a8029000e 0xa340c4400391ee 0x2a3a003c6090196 0xa546f340098452))) (q (q (w 0x33ac67f826f18ee 0x28944428fd50e6e 0x1acc41d8a070bb2 0x2e35d883b0b96) (w 0x1fa42ec8bf30065 0x28944f38a070b96 0x17546448010801f 0x3a008c6a50bae)) (q (w 0x1adc41d86a70d52 0x3c008800a801f 0x279c3c78a070bb2 0xc02286b71076) (w 0x2e01a88e91146 0x3e24d86070d31 0x22dc1ea82411549 0x277c2568d7d1b3e)))) (q (q (q (w 0x181c15240118f5a 0x562ed80138936 0x277c0088b0f1b3d 0xdbc09c8030802f) (w 0x175c62b83c08037 0x72c0d78005027e 0x160c9823504b2 0x259c5ad857d1ca1)) (q (w 0x140e588650352 0x1dfc3c78a250326 0x20e43cc89df1082 0x1edc3bd89830c86) (w 0x1cfc3c48259004a 0x20ec5038bf30cae 0x1407286590d6a 0x1dfc3c78a251112))) (q (q (w 0x20e43cc89df1082 0x1edc39f87890ef6 0x20ec5038bf3004a 0xc32c86570d6a) (w 0x16451800b0972 0x23e40028b370005 0x5c09b8d7c800b 0x5e3d689df095a)) (q (w 0x1ac445b894b1549 0x277c256857b1b3e 0x2ad400ec8eb0f5a 0x121c73584ec8043) (w 0x29a4065828d1a2e 0x2aa4011c6090d26 0x86005802109ea 0x18ec34c847f041d)))))) (q (q (q (q (q (w 0x182401080870da2 0x210c503880311e6 0xc002883b1072 0x254a002c6b50002) (w 0x1cc8128001166e 0x40028953129a 0x8627a8022800b 0x6c2011c5db00bd)) (q (w 0x1972012c5db0246 0x23442f280250246 0xc35b883b1a86 0x23cc00288a30016) (w 0x2e59f8002800b 0x1347914005800a 0x1ad441d8a0711e6 0x160058003000a))) (q (q (w 0x1792005cb3f11e5 0x43374025809a 0xae00080868053 0xd92016c0011b59) (w 0x4749402f8002 0xc620286d08003 0x12019c1b522a1 0x1a7a002c035008a)) (q (w 0x16c01340398c76 0xfc2538d69084e 0xee28e85e4804f 0x395434d884f04c1) (w 0x3c8c30385db1396 0x20ec50386d10c76 0x32020c02b0d6e 0x3601280410076)))) (q (q (q (w 0x140db82f5028d 0x1b4431d8012804b 0x281c79180250bb6 0x4e00686b71076) (w 0x3dfa01dcec3006d 0x88c79783b3030a 0x3a0c0ce825f0d3a 0x181c2848a191f8a)) (q (w 0x106002800d0936 0x17942a9865d0029 0x2712020c00d0082 0x97c2ed8633193a) (w 0x3424d86070d3a 0xec84680988087 0x1df40cc80db07be 0x181c28b83010032))) (q (q (w 0x179201dc0050936 0x17448640438086 0xafc11f8ea91782 0x3e1441c88bb0f32) (w 0x19740b089e10d6e 0x1a1430d851d00e6 0x1040098651001a 0xa2009c0050086)) (q (w 0x640f5841d08b2 0x1424d85170602 0x4e00985e48083 0x4c00680150bc9) (w 0x4c31d8b368027 0x3c00486a08027 0x126c009804d0e06 0x12004c607001a))))) (q (q (q (q (w 0x24005400d8316 0x3e138801a8013 0x3eca009c6090045 0x388c0de8a35211a) (w 0x23e200ac00501fa 0x186c46888bb001e 0x20e43cc89df00d2 0x2c342800d0d6a)) (q (w 0x77c0bd80cc801b 0x176c7ff818b0c66 0x1c4074400f800a 0xa343d7802d006e) (w 0x176c3048db51522 0x6e002865f0cba 0x23ec48d80111219 0x75c0e982ac8023))) (q (q (w 0xac5d48fc51efe 0x2a444e2828d0f5e 0x1342ed86090042 0x18ec0074021800a) (w 0x281c00480210da2 0x2352007c6b51076 0x23a2010c8d31202 0x20e44f38753004e)) (q (w 0x20ec503800f0042 0x2600680090d6a 0x20e4342861b0039 0x23e400680090d6a) (w 0x262f2800b009a 0x23c447382eb11d1 0xa005d025144a 0x46462740098012)))) (q (q (q (w 0x3ec474400d818a 0x3a0a007c6b311de 0x1408983bb0456 0x16f401c8bda803b) (w 0x97c26a85670b7e 0x3f1474183a109d6 0x1404310807b1e12 0x5c0184023800a)) (q (w 0xfc48688fb0022 0x20ec41c8a070692 0x4634280210d66 0x5200bc1750009) (w 0x3d145d780a31416 0x5c0d28ccf0286 0x1413d800905ba 0x2e9401e8e70802b))) (q (q (w 0x27dc7a285fd0296 0x182401281b71dba 0x41dd4017800a 0x23e40d2800f0226) (w 0x2400b800311d6 0x17ea000c005002a 0x27c06a908d07be 0x145c766814d02be)) (q (w 0x1401e82dd0c0e 0x454082800c801f 0x6f407b908c801b 0x4cc16b80d10cba) (w 0xed4186815f013e 0x1acc41d800b001a 0x9ec007801f0022 0xc01e80b511f2))))))))) (q (q (q (q (w 0x5c00081a5003a 0x1400482dd002a 0x3c8c31d8d188003 0x82c42e8a070da2) (w 0xcc0cc81eb1886 0xb7406b801903b6 0x41243048003009e 0x1272006c0050012)) (q (w 0x6c014400f8366 0x3c350869904be 0xbc7ba400f8c12 0xa347e2908d001e) (w 0x13c00286090f5e 0x79400680092092 0x3600088f90056 0x58401d865d0081))) (q (q (w 0x272007c0050c12 0x2c42e8c430ace 0xc28080070046 0x4124027800f0c12) (w 0x115426640078012 0x1884286807b1f8a 0x4c0054015800a 0xba400886b31076)) (q (w 0xc3048015001e 0x340039049009e 0x24000865111f2 0x63598003215a) (w 0x402689510005 0x12000c003215e 0x2544000899104fa 0x350006)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h105 h110 h114 h115 h119 h122 h123 h125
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
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u46 := (R u110 Z2329 110)
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1039,Z1828,(R (R (R u115 Z2645 115) u119 119) u123 123)⟩,⟨⟨(R Z469 u66 66),Z4031,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1252 121),Z2016,(R Z2829 u51 51)⟩,⟨⟨(R Z631 u69 69),Z4105,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1415,Z2256,Z3296⟩,⟨(R u65 Z835 65),Z1575,Z2399,Z3519⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3826,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1091 70),Z1860,Z2713⟩,⟨⟨Z507,Z4049,Z507,Z507⟩,Z1297,(R Z2061 u72 72),(R Z2910 u119 119)⟩,⟨⟨(R u70 Z676 70),Z4127,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1453 u61 61),Z2272,Z3323⟩,⟨(R (R Z895 u66 66) u114 114),(R u65 Z1670 65),Z2424,Z3579⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3862,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1130 7),(R u6 Z1915 6),Z2756⟩,⟨⟨(R Z552 u44 44),Z4067,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1348 u59 59),(R (R Z2141 u44 44) u58 58),Z3097⟩,⟨⟨(R u71 Z720 71),Z4158,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,(R u110 Z2358 110),Z3382⟩,⟨(R Z945 u67 67),(R Z1715 u2 2),Z2466,Z3654⟩⟩,⟨⟨⟨Z433,Z3884,Z433,Z433⟩,(R (R Z1210 u72 72) u96 96),(R u7 Z1965 7),Z2787⟩,⟨⟨Z596,Z4087,Z596,Z596⟩,Z1378,(R (R Z2195 u44 44) u59 59),Z3211⟩,⟨Z778,(R Z1529 u96 96),(R u110 Z2378 110),Z3434⟩,⟨Z998,Z1777,(R u121 Z2531 121),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,Z1833,(R u115 Z2680 115)⟩,⟨⟨Z478,(R (R Z4035 u32 32) u96 96),Z478,Z478⟩,(R u121 Z1260 121),Z2025,Z2863⟩,⟨⟨(R u6 Z641 6),Z4111,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1422 u96 96),Z2260,Z3304⟩,⟨Z847,(R Z1581 u96 96),Z2410,Z3550⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3830,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),Z1880,(R Z2726 u61 61)⟩,⟨⟨Z519,Z4053,Z519,Z519⟩,(R Z1317 u122 122),(R u57 Z2072 57),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z688 7),Z4131,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1459,(R (R Z2297 u46 46) u61 61),Z3333⟩,⟨Z900,(R u65 Z1682 65),Z2430,Z3596⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3868,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1148 71),(R u70 Z1935 70),Z2761⟩,⟨⟨Z561,Z4073,Z561,Z561⟩,Z1354,(R u110 Z2156 110),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z727 71),Z4162,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R u110 Z2362 110),Z3388⟩,⟨Z972,(R (R Z1742 u66 66) u114 114),(R u110 Z2473 110),Z3666⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4017,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1220 57),(R u7 Z1974 7),(R Z2800 u114 114)⟩,⟨⟨Z607,(R (R Z4091 u32 32) u96 96),Z607,Z607⟩,Z1385,Z2214,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z795 1),Z1534,Z2383,Z3443⟩,⟨Z1002,(R u115 Z1784 115),(R u50 Z2551 50),Z3722⟩⟩⟩,⟨⟨⟨⟨Z161,Z3783,Z161,Z161⟩,(R Z1056 u69 69),Z1839,Z2690⟩,⟨⟨Z493,Z4039,Z493,Z493⟩,Z1271,Z2042,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z656 u46 46),Z4115,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1427 u96 96),Z2264,(R Z3314 u96 96)⟩,⟨(R u50 Z858 50),(R Z1585 u96 96),Z2414,Z3566⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3839,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,Z1890,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R Z525 u67 67),Z4059,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1321 u122 122),(R u57 Z2080 57),Z3052⟩,⟨⟨(R u7 Z697 7),Z4137,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,(R Z2302 u61 61),Z3341⟩,⟨(R u115 Z928 115),Z1695,Z2435,Z3620⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3876,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1163,(R u70 Z1944 70),(R u50 Z2766 50)⟩,⟨⟨Z574,(R (R Z4077 u32 32) u96 96),Z574,Z574⟩,Z1365,Z2181,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z735,Z4166,Z735,Z735⟩,Z1512,(R u110 Z2367 110),Z3413⟩,⟨(R Z977 u52 52),Z1746,Z2488,Z3697⟩⟩,⟨⟨⟨Z453,Z4021,Z453,Z453⟩,(R u57 Z1229 57),(R u71 Z1988 71),(R Z2805 u114 114)⟩,⟨⟨Z616,(R (R Z4097 u32 32) u96 96),Z616,Z616⟩,Z1395,(R Z2221 u123 123),(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨(R u1 Z811 1),Z1549,Z2387,Z3469⟩,⟨Z1019,Z1799,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3737⟩⟩⟩,⟨⟨⟨⟨Z187,Z3806,Z187,Z187⟩,(R u6 Z1074 6),Z1849,(R Z2699 u114 114)⟩,⟨⟨Z501,Z4045,Z501,Z501⟩,(R Z1291 u58 58),Z2049,(R Z2906 u119 119)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4121,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1440,Z2268,Z3318⟩,⟨Z873,(R u1 Z1650 1),Z2419,Z3572⟩⟩,⟨⟨⟨Z368,Z3858,Z368,Z368⟩,(R u7 Z1124 7),(R Z1901 u69 69),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z533,Z4063,Z533,Z533⟩,(R Z1344 u59 59),Z2117,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z704 7),Z4143,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),Z2317,Z3373⟩,⟨Z935,Z1704,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3644⟩⟩,⟨⟨⟨Z424,Z3880,Z424,Z424⟩,(R (R Z1187 u8 8) u32 32),(R u70 Z1950 70),(R u50 Z2771 50)⟩,⟨⟨Z578,Z4081,Z578,Z578⟩,(R Z1373 u123 123),(R (R Z2191 u44 44) u59 59),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R (R Z760 u8 8) u32 32),Z1517,(R u110 Z2372 110),Z3424⟩,⟨Z985,(R (R Z1772 u3 3) u51 51),(R u57 Z2506 57),Z3710⟩⟩,⟨⟨⟨Z460,Z4027,Z460,Z460⟩,(R u57 Z1235 57),(R u71 Z1999 71),Z2814⟩,⟨⟨Z625,(R (R Z4101 u32 32) u96 96),Z625,Z625⟩,Z1405,Z2252,Z3291⟩,⟨(R u65 Z828 65),(R Z1555 u32 32),Z2392,Z3501⟩,⟨Z1032,(R (R Z1823 u44 44) u52 52),(R u115 Z2636 115),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1041,Z1829,(R (R (R u115 Z2646 115) u119 119) u123 123)⟩,⟨⟨(R Z472 u66 66),Z4032,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1255 121),Z2019,(R Z2832 u51 51)⟩,⟨⟨Z633,Z4108,Z633,Z633⟩,Z1416,Z2257,Z3298⟩,⟨(R u65 Z837 65),Z1576,Z2401,Z3524⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3827,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1093 70),Z1869,(R Z2721 u61 61)⟩,⟨⟨Z510,(R (R Z4050 u32 32) u96 96),Z510,Z510⟩,Z1298,(R Z2063 u72 72),Z2911⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4128,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R Z1454 u61 61),Z2274,Z3327⟩,⟨(R (R Z896 u66 66) u114 114),(R u65 Z1673 65),Z2425,Z3581⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3863,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1139 71),(R u6 Z1918 6),(R u50 Z2758 50)⟩,⟨⟨(R Z553 u44 44),Z4068,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1350,(R (R Z2142 u46 46) u58 58),Z3098⟩,⟨⟨(R u71 Z721 71),Z4159,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,(R u110 Z2359 110),Z3384⟩,⟨Z951,Z1721,Z2469,Z3656⟩⟩,⟨⟨⟨Z434,Z3885,Z434,Z434⟩,(R (R Z1213 u72 72) u96 96),(R u7 Z1967 7),Z2788⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,Z1379,(R Z2196 u59 59),Z3231⟩,⟨(R (R Z786 u72 72) u96 96),(R Z1530 u96 96),(R u110 Z2379 110),Z3437⟩,⟨Z999,(R u115 Z1778 115),(R u121 Z2532 121),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1051 u69 69),Z1834,(R u115 Z2681 115)⟩,⟨⟨Z481,Z4036,Z481,Z481⟩,(R u121 Z1261 121),Z2028,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4112,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1423 u96 96),Z2261,Z3307⟩,⟨(R u50 Z849 50),(R Z1582 u96 96),Z2411,Z3551⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3833,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),Z1884,Z2733⟩,⟨⟨(R Z521 u67 67),Z4054,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1318 u122 122),(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z691 7),Z4132,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1460,(R (R Z2299 u46 46) u61 61),Z3335⟩,⟨Z903,(R u65 Z1685 65),Z2431,Z3602⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3873,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1150 71),(R u70 Z1938 70),Z2762⟩,⟨⟨Z562,Z4074,Z562,Z562⟩,Z1356,(R u110 Z2161 110),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z729 71),Z4163,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1499,(R u110 Z2363 110),Z3390⟩,⟨(R Z973 u52 52),(R (R Z1743 u66 66) u114 114),(R u110 Z2477 110),Z3670⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4018,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1223 57),(R u7 Z1976 7),(R Z2801 u114 114)⟩,⟨⟨Z610,(R (R Z4092 u32 32) u96 96),Z610,Z610⟩,Z1389,(R (R Z2217 u105 105) u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u1 Z798 1),Z1545,Z2384,Z3445⟩,⟨Z1003,(R u115 Z1786 115),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3801,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1057,Z1846,Z2691⟩,⟨⟨(R Z495 u3 3),Z4040,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1275,Z2043,Z2896⟩,⟨⟨(R u70 Z661 70),Z4118,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,Z2265,(R Z3315 u96 96)⟩,⟨(R u50 Z860 50),(R u1 Z1644 1),Z2415,Z3568⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3840,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,Z1892,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R Z526 u67 67),Z4060,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1322,(R u57 Z2081 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4138,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1471,(R u110 Z2304 110),Z3351⟩,⟨Z929,(R u50 Z1696 50),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3632⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3877,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1170,(R u110 (R u70 Z1946 70) 110),Z2767⟩,⟨⟨Z575,Z4078,Z575,Z575⟩,(R Z1370 u123 123),Z2183,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z739,Z4167,Z739,Z739⟩,Z1513,(R u110 Z2368 110),Z3415⟩,⟨Z978,Z1748,(R u57 (R u50 Z2493 50) 57),Z3703⟩⟩,⟨⟨⟨Z454,Z4022,Z454,Z454⟩,(R u57 Z1231 57),(R u71 Z1991 71),Z2808⟩,⟨⟨Z618,(R (R Z4098 u32 32) u96 96),Z618,Z618⟩,(R Z1400 u32 32),(R (R Z2222 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z821 65),Z1550,Z2388,Z3470⟩,⟨Z1022,Z1800,(R u115 Z2623 115),Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3820,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),Z1850,Z2700⟩,⟨⟨Z503,Z4046,Z503,Z503⟩,(R Z1292 u58 58),Z2054,(R Z2907 u119 119)⟩,⟨⟨(R u70 Z670 70),Z4122,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1445,Z2269,Z3319⟩,⟨Z876,(R u1 Z1653 1),Z2420,Z3574⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3859,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),(R Z1902 u69 69),Z2753⟩,⟨⟨Z538,(R (R Z4064 u32 32) u96 96),Z538,Z538⟩,(R Z1345 u59 59),Z2126,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4144,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1479 u125 125),(R (R Z2328 u105 105) u125 125),Z3375⟩,⟨(R u115 Z937 115),(R u50 Z1705 50),(R u110 Z2462 110),Z3645⟩⟩,⟨⟨⟨Z425,Z3881,Z425,Z425⟩,Z1193,(R u110 (R u70 Z1951 70) 110),Z2781⟩,⟨⟨Z579,Z4082,Z579,Z579⟩,(R Z1374 u123 123),(R Z2192 u44 44),(R u110 Z3198 110)⟩,⟨(R (R Z763 u8 8) u32 32),Z1525,(R u110 Z2374 110),Z3425⟩,⟨Z986,Z1773,(R u121 (R u115 Z2525 115) 121),Z3712⟩⟩,⟨⟨⟨Z463,Z4028,Z463,Z463⟩,(R u121 Z1246 121),(R u71 Z2002 71),Z2815⟩,⟨⟨(R Z627 u69 69),Z4102,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,Z2253,Z3292⟩,⟨(R u65 Z830 65),Z1571,Z2394,Z3505⟩,⟨Z1034,(R (R Z1824 u44 44) u52 52),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1043,Z1830,(R u115 Z2678 115)⟩,⟨⟨Z474,Z4033,Z474,Z474⟩,(R u121 Z1257 121),Z2022,Z2859⟩,⟨⟨(R u6 Z635 6),Z4109,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1417,Z2258,Z3301⟩,⟨Z840,Z1578,Z2404,Z3545⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3828,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1095 70),(R Z1874 u5 5),(R Z2722 u61 61)⟩,⟨⟨Z513,Z4051,Z513,Z513⟩,Z1307,(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4129,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1455,Z2275,Z3328⟩,⟨(R (R Z897 u66 66) u114 114),(R u65 Z1676 65),Z2427,Z3589⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3864,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1142 71),(R u6 Z1921 6),(R u50 Z2759 50)⟩,⟨⟨Z555,Z4069,Z555,Z555⟩,Z1351,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),Z4160,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,(R u110 Z2360 110),Z3385⟩,⟨Z953,Z1724,Z2471,Z3663⟩⟩,⟨⟨⟨Z437,Z4015,Z437,Z437⟩,(R (R Z1214 u72 72) u96 96),(R u7 Z1968 7),Z2793⟩,⟨⟨(R Z601 u5 5),Z4089,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1383,Z2201,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R (R Z789 u72 72) u96 96),(R Z1531 u96 96),(R u110 Z2381 110),Z3439⟩,⟨Z1000,(R u115 Z1780 115),(R u50 Z2547 50),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1053 u69 69),Z1835,(R u115 Z2682 115)⟩,⟨⟨Z484,Z4037,Z484,Z484⟩,Z1263,(R Z2033 u8 8),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4113,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1424 u96 96),Z2262,(R Z3312 u96 96)⟩,⟨(R u50 Z854 50),(R Z1583 u96 96),Z2412,Z3563⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3835,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1102 70),Z1886,Z2736⟩,⟨⟨(R Z522 u67 67),Z4055,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1319 u122 122),(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z694 7),Z4135,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1465,(R (R Z2300 u46 46) u61 61),Z3337⟩,⟨(R (R Z921 u3 3) u51 51),(R Z1687 u105 105),Z2432,Z3610⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3874,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1153 71),(R u110 (R u70 Z1940 70) 110),(R u50 Z2764 50)⟩,⟨⟨Z563,Z4075,Z563,Z563⟩,Z1360,(R (R Z2167 u105 105) u122 122),(R Z3103 u123 123)⟩,⟨⟨(R u71 Z730 71),Z4164,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1500,(R u110 Z2365 110),Z3408⟩,⟨(R Z974 u52 52),(R (R Z1744 u66 66) u114 114),Z2480,Z3689⟩⟩,⟨⟨⟨Z450,(R (R Z4019 u32 32) u96 96),Z450,Z450⟩,(R u57 Z1225 57),(R u7 Z1977 7),(R Z2802 u114 114)⟩,⟨⟨Z612,(R (R Z4093 u32 32) u96 96),Z612,Z612⟩,Z1390,(R (R Z2219 u105 105) u123 123),Z3247⟩,⟨(R u1 Z804 1),Z1546,Z2385,Z3446⟩,⟨Z1004,(R u115 Z1789 115),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3803,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1065 6),Z1847,Z2692⟩,⟨⟨(R Z496 u3 3),Z4043,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1277,Z2045,Z2902⟩,⟨⟨(R u70 Z664 70),Z4119,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1431,Z2266,(R Z3316 u96 96)⟩,⟨(R u50 Z863 50),(R u1 Z1647 1),Z2416,Z3569⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3841,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1118 7),Z1895,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z527,Z4061,Z527,Z527⟩,Z1325,(R u57 Z2083 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4139,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),(R u110 Z2306 110),Z3353⟩,⟨(R u115 Z931 115),Z1698,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3633⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3878,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1176,(R u70 Z1947 70),Z2768⟩,⟨⟨Z576,Z4079,Z576,Z576⟩,(R Z1371 u123 123),Z2185,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z746,Z1514,(R u110 Z2369 110),Z3417⟩,⟨Z981,Z1751,(R u57 (R u50 Z2496 50) 57),Z3707⟩⟩,⟨⟨⟨Z457,Z4023,Z457,Z457⟩,(R u57 Z1232 57),(R u71 Z1993 71),Z2809⟩,⟨⟨Z619,(R (R Z4099 u32 32) u96 96),Z619,Z619⟩,Z1403,Z2250,(R (R Z3261 u119 119) u125 125)⟩,⟨(R u65 Z824 65),Z1552,Z2389,Z3471⟩,⟨(R Z1025 u5 5),Z1812,(R u115 Z2624 115),Z3741⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3823,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1086 70),Z1851,Z2703⟩,⟨⟨Z504,Z4047,Z504,Z504⟩,(R Z1293 u58 58),(R Z2059 u72 72),(R Z2908 u119 119)⟩,⟨⟨(R u70 Z673 70),Z4123,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),Z2270,Z3320⟩,⟨Z882,(R u1 Z1656 1),Z2421,Z3575⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3860,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),(R u6 Z1909 6),(R u50 Z2754 50)⟩,⟨⟨(R Z550 u44 44),Z4065,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1346 u59 59),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3095⟩,⟨⟨(R u71 Z714 71),Z4145,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1480 u125 125),(R u110 Z2356 110),Z3376⟩,⟨(R u115 Z939 115),(R u50 Z1707 50),(R u110 Z2463 110),Z3651⟩⟩,⟨⟨⟨Z427,Z3882,Z427,Z427⟩,Z1196,Z1958,Z2782⟩,⟨⟨Z580,Z4085,Z580,Z580⟩,Z1375,(R (R Z2193 u44 44) u59 59),(R u110 Z3200 110)⟩,⟨Z766,Z1526,(R u110 Z2376 110),Z3427⟩,⟨Z987,Z1774,(R u121 (R u115 Z2528 115) 121),Z3713⟩⟩,⟨⟨⟨Z466,Z4029,Z466,Z466⟩,(R u121 Z1249 121),(R Z2005 u119 119),Z2820⟩,⟨⟨(R Z628 u69 69),Z4103,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1410,Z2254,Z3293⟩,⟨(R u65 Z832 65),Z1572,Z2396,Z3510⟩,⟨Z1035,(R (R Z1825 u44 44) u52 52),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3775,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1045,Z1832,(R u115 Z2679 115)⟩,⟨⟨Z477,Z4034,Z477,Z477⟩,(R u121 Z1258 121),Z2023,Z2862⟩,⟨⟨(R u6 Z638 6),Z4110,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1421,Z2259,Z3302⟩,⟨Z845,Z1579,Z2409,Z3547⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3829,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),(R Z1875 u5 5),(R Z2725 u61 61)⟩,⟨⟨Z516,Z4052,Z516,Z516⟩,Z1309,(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨Z686,Z4130,Z686,Z686⟩,Z1456,Z2276,Z3331⟩,⟨Z898,(R u65 Z1679 65),Z2429,Z3591⟩⟩,⟨⟨⟨Z391,Z3866,Z391,Z391⟩,(R u71 Z1144 71),(R u6 Z1924 6),(R u50 Z2760 50)⟩,⟨⟨Z556,Z4072,Z556,Z556⟩,Z1353,(R u110 Z2154 110),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4161,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R u110 Z2361 110),Z3386⟩,⟨Z962,(R Z1741 u66 66),(R u110 Z2472 110),Z3665⟩⟩,⟨⟨⟨Z440,Z4016,Z440,Z440⟩,Z1216,(R u7 Z1971 7),Z2794⟩,⟨⟨(R Z602 u5 5),(R (R Z4090 u32 32) u96 96),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1384,Z2203,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R (R Z791 u72 72) u96 96),(R Z1533 u96 96),Z2382,Z3441⟩,⟨Z1001,Z1783,(R u50 Z2548 50),Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3782,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1055 u69 69),Z1837,(R u115 Z2683 115)⟩,⟨⟨Z490,Z4038,Z490,Z490⟩,Z1269,(R Z2034 u8 8),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4114,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1426 u96 96),Z2263,(R Z3313 u96 96)⟩,⟨Z856,(R Z1584 u96 96),Z2413,Z3564⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3837,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1103 70),Z1889,Z2745⟩,⟨⟨(R Z524 u67 67),Z4058,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1320 u122 122),(R u57 Z2078 57),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4136,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,(R (R Z2301 u46 46) u61 61),Z3339⟩,⟨(R (R Z924 u3 3) u51 51),Z1693,Z2433,Z3613⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3875,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1158 u119 119),(R u70 Z1941 70),(R u50 Z2765 50)⟩,⟨⟨Z569,Z4076,Z569,Z569⟩,Z1362,Z2170,Z3158⟩,⟨⟨(R u71 Z732 71),Z4165,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1502 u32 32),(R u110 Z2366 110),Z3412⟩,⟨(R Z975 u52 52),(R (R Z1745 u66 66) u114 114),Z2486,Z3696⟩⟩,⟨⟨⟨Z451,Z4020,Z451,Z451⟩,(R u57 Z1226 57),(R u7 Z1978 7),(R Z2804 u114 114)⟩,⟨⟨Z613,(R (R Z4094 u32 32) u96 96),Z613,Z613⟩,Z1391,(R (R Z2220 u105 105) u123 123),(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨(R u1 Z808 1),Z1547,Z2386,Z3454⟩,⟨Z1013,(R Z1794 u67 67),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3805,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1071 6),Z1848,Z2693⟩,⟨⟨(R Z500 u3 3),Z4044,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1286,Z2048,Z2903⟩,⟨⟨(R u70 Z667 70),Z4120,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1439,Z2267,Z3317⟩,⟨Z872,(R u1 Z1649 1),Z2418,Z3570⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3854,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1120 7),(R Z1900 u69 69),(R Z2751 u125 125)⟩,⟨⟨Z528,Z4062,Z528,Z528⟩,Z1334,Z2086,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4142,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1477 u125 125),(R u110 Z2311 110),Z3372⟩,⟨(R u115 Z933 115),(R u50 Z1701 50),(R (R Z2460 u44 44) u64 64),Z3635⟩⟩,⟨⟨⟨Z421,Z3879,Z421,Z421⟩,(R (R Z1184 u8 8) u32 32),(R u110 (R u70 Z1949 70) 110),(R u50 Z2770 50)⟩,⟨⟨Z577,Z4080,Z577,Z577⟩,(R Z1372 u123 123),Z2188,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨Z752,Z1516,(R u110 Z2371 110),Z3422⟩,⟨Z982,(R (R Z1769 u3 3) u51 51),(R u57 (R u50 Z2497 50) 57),Z3708⟩⟩,⟨⟨⟨Z459,Z4024,Z459,Z459⟩,(R u57 Z1234 57),(R u71 Z1997 71),Z2810⟩,⟨⟨Z622,(R (R Z4100 u32 32) u96 96),Z622,Z622⟩,Z1404,Z2251,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨(R u65 Z826 65),Z1553,Z2390,Z3472⟩,⟨(R Z1027 u5 5),(R (R Z1820 u44 44) u52 52),(R u115 Z2630 115),Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3824,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1089 70),Z1852,Z2712⟩,⟨⟨Z506,Z4048,Z506,Z506⟩,(R Z1294 u58 58),(R Z2060 u72 72),(R Z2909 u119 119)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4124,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1451 u61 61),Z2271,Z3321⟩,⟨(R (R Z894 u66 66) u114 114),(R u1 Z1659 1),Z2422,Z3578⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3861,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1129 7),(R u6 Z1912 6),Z2755⟩,⟨⟨(R Z551 u44 44),Z4066,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1347 u59 59),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3096⟩,⟨⟨(R u71 Z717 71),Z4146,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,(R u110 Z2357 110),Z3378⟩,⟨(R u115 Z942 115),(R u50 Z1710 50),(R u110 Z2464 110),Z3653⟩⟩,⟨⟨⟨Z431,Z3883,Z431,Z431⟩,Z1202,(R u7 Z1962 7),Z2783⟩,⟨⟨Z590,Z4086,Z590,Z590⟩,Z1377,(R (R Z2194 u44 44) u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨Z772,(R Z1528 u96 96),(R u110 Z2377 110),Z3430⟩,⟨Z988,(R u115 Z1775 115),(R u121 (R u115 Z2529 115) 121),Z3715⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4030,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1251 121),Z2011,Z2821⟩,⟨⟨(R Z630 u69 69),Z4104,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1411,Z2255,Z3295⟩,⟨(R u65 Z834 65),Z1573,Z2398,Z3512⟩,⟨Z1037,Z1826,(R (R u115 Z2644 115) u123 123),Z3760⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
