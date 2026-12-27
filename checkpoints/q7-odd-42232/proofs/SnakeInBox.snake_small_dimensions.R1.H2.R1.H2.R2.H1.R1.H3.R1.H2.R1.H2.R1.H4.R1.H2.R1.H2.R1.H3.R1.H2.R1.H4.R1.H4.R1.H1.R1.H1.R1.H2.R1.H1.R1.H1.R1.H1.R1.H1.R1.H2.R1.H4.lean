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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 131955757547606) (lf 548883) (lf 548883)) (lf 3959873587) (lf 6107586579) (lf 210015244501054)) (node (lf 10256632915856673923090) (lf 136901614297241) (lf 16980336845) (lf 3326257)) (node (lf 1548445) (lf 1144019320927797406) (lf 17248821409) (lf 3457387)) (node (lf 31338833174565) (lf 12175256455500821782594) (lf 139104127639757) (lf 102266661453876))) (node (node (node (lf 1679517) (lf 136355146301546) (lf 1679517) (lf 1679517)) (lf 29140480991253) (lf 1540278906820018198) (lf 141303956250849)) (node (lf 963870386419851410) (lf 105015911276715) (lf 53332690034767) (lf 3244351)) (node (lf 14966579351) (lf 46734412161093) (lf 1908963) (lf 3424633)) (node (lf 102816082665643) (lf 7315529805) (lf 17114734799) (lf 117659958689846))) (node (node (lf 12013707411) (lf 11437260579666835947542) (lf 136903762043081) (lf 3514795)) (node (lf 7969822190145161560200) (lf 68723570810909) (lf 123710025195679) (lf 3162451)) (node (lf 11476983971) (lf 113812943986883) (lf 136904835670185) (lf 3473791)) (node (lf 11879686309) (lf 14027448519) (lf 9445818463007429755056) (lf 138550948364346))) (node (node (lf 99516071190675) (lf 31339772813353) (lf 1558297154224275530) (lf 3277079)) (node (lf 1286173) (lf 69823216705583) (lf 9371954918371161129118) (lf 3277151)) (node (lf 98967322140834) (lf 110514274869385) (lf 7584194667) (lf 139648178307096)) (node (lf 1564847) (lf 12396644407632502292552) (lf 136904835801273) (lf 128656283091016)))) (node (node (node (node (lf 1597587) (lf 123159932829786) (lf 1597587) (lf 1597587)) (lf 12550840499) (lf 186922681647172) (lf 141304358756543)) (node (lf 118207768879251) (lf 136901614182553) (lf 15101239453) (lf 3473717)) (node (lf 6375612447) (lf 6644342851) (lf 811075) (lf 3441009)) (node (lf 128104447402121) (lf 120410416439491) (lf 1135039063399416012) (lf 117659824472116))) (node (node (node (lf 1433759) (lf 138554572243056) (lf 1433759) (lf 1433759)) (lf 11363464594523139899412) (lf 122609976533143) (lf 1157564758855909600)) (node (lf 10330428896601853558792) (lf 855787295844221098) (lf 69825498701911) (lf 3227975)) (node (lf 53328528793625) (lf 11953868503918762827842) (lf 1859783) (lf 3187075)) (node (lf 102816082649251) (lf 1679563) (lf 17114685647) (lf 136351656640566))) (node (node (lf 801725406134829203) (lf 101717107957927) (lf 136903762026697) (lf 3178765)) (node (lf 50031738707987) (lf 139100906021045) (lf 140202833862863) (lf 3473749)) (node (lf 8338730055520019054755) (lf 13893181639) (lf 13355929156955920744490) (lf 100065759117336)) (node (lf 15906349229) (lf 14966972619) (lf 203416228479026) (lf 1753174))) (node (node (lf 117110136348821) (lf 66524279136297) (lf 12765570287405265141786) (lf 3522841)) (node (lf 2214830101) (lf 11732696719070832476190) (lf 193520556818464) (lf 3473761)) (node (lf 30239321546787) (lf 128107668906181) (lf 7315742797) (lf 1376296)) (node (lf 1369121227842879528) (lf 132506252353737) (lf 136904768684216) (lf 139651399532616)))) (node (node (node (node (lf 145140366901257) (lf 138553095848026) (lf 145140366901257) (lf 145140366901257)) (lf 12282388643) (lf 186922681532436) (lf 141304359002353)) (node (lf 100615985488019) (lf 1531963) (lf 16980287645) (lf 3408183)) (node (lf 10805829787) (lf 13624713411) (lf 1859747) (lf 3391859)) (node (lf 8560118005452542083208) (lf 981897982156300482) (lf 1135039063399170220) (lf 131953475846196))) (node (node (node (lf 1204243) (lf 139654889193596) (lf 1204243) (lf 1204243)) (lf 846777897163571364) (lf 999917878962077846) (lf 3195139)) (node (lf 119307280507017) (lf 855786745484361882) (lf 69825364451407) (lf 3457353)) (node (lf 123156108132508) (lf 112163609419970) (lf 16712081641) (lf 3416479)) (node (lf 1053944579064430763) (lf 15906480325) (lf 1144046262452601006) (lf 109963645616186))) (node (node (lf 29139004465171) (lf 101717107859607) (lf 123709622395033) (lf 3211535)) (node (lf 102815008776339) (lf 139100905971869) (lf 122610245099679) (lf 3408215)) (node (lf 3557072931) (lf 14430101703) (lf 15906726091) (lf 116558433779736)) (node (lf 11879702695) (lf 1827023) (lf 3080313) (lf 1966192))) (node (node (lf 954862087519273109) (lf 66524279119897) (lf 122060489179290) (lf 3178785)) (node (lf 10537361557) (lf 140200551866543) (lf 17248821471) (lf 3391845)) (node (lf 11745435815) (lf 8560226109437932765320) (lf 7584194605) (lf 119858042454056)) (node (lf 97318457409704) (lf 5839167571) (lf 208915598770236) (lf 128657088397396)))) (node (node (node (node (lf 13423149193) (lf 136354475212896) (lf 13423149193) (lf 13423149193)) (lf 6863008549520194945170) (lf 1761367) (lf 141304358904033)) (node (lf 819742003801809042) (lf 11584834534455804051482) (lf 1135030266031079580) (lf 3178809)) (node (lf 10671579287) (lf 1017924579749298371) (lf 195720318304324) (lf 3539315)) (node (lf 58827831877675) (lf 5436448843) (lf 16175161519) (lf 102266795671606))) (node (node (lf 5570207763) (lf 846777897163456660) (lf 119311441764505) (lf 3350935)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 105784551419033653416149022) (lf 3342667)) (node (lf 11208532131) (lf 1630279) (lf 16712016041) (lf 3359103)) (node (lf 7315365933) (lf 6376005711) (lf 16175177937) (lf 123157785346106))) (node (node (lf 46732801155093) (lf 828762948696850582) (lf 9150593986187843240088) (lf 3178773)) (node (lf 837756402579759250) (lf 1564735) (lf 140202699579551) (lf 3359067)) (node (lf 3557138469) (lf 1477224663142154248) (lf 15772442795) (lf 128653061865496)) (node (lf 12819226795) (lf 53331750395977) (lf 25233924152) (lf 116561655005256))) (node (node (lf 47830836387863) (lf 101717107974297) (lf 15101288605) (lf 3227943)) (node (lf 12684894365) (lf 860289795624386718) (lf 141302345490593) (lf 3539301)) (node (lf 12282290339) (lf 1663051) (lf 8389500973) (lf 136350717116456)) (node (lf 3691421747) (lf 6107619411) (lf 140754468831420) (lf 139652204838996))))) (node (node (node (node (node (lf 548899) (lf 136353804124246) (lf 548899) (lf 548899)) (lf 3959840803) (lf 102157552558725185994768402) (lf 210015244501054)) (node (lf 10256777031044749778962) (lf 101716973658265) (lf 16980336797) (lf 3375413)) (node (lf 1302559) (lf 1597507) (lf 9445746397715736690848) (lf 3285391)) (node (lf 31339370061861) (lf 12175328513094859710530) (lf 139104127639725) (lf 1474612))) (node (node (node (lf 1679533) (lf 138554169589866) (lf 1679533) (lf 1679533)) (lf 11363464596172608782372) (lf 1540282755446259734) (lf 1157564759124410608)) (node (lf 1253401) (lf 105015911276699) (lf 69825498701915) (lf 3350935)) (node (lf 14966841503) (lf 5167980613) (lf 15638225095) (lf 3449251)) (node (lf 102815948431523) (lf 7315497029) (lf 2089195) (lf 123157516910646))) (node (node (lf 10403111059) (lf 11437233557518980268054) (lf 119311441666201) (lf 3547567)) (node (lf 1269787) (lf 11658617006051033448476) (lf 123710025162959) (lf 3375445)) (node (lf 12013854883) (lf 118210990497987) (lf 1117024664621220008) (lf 3506559)) (node (lf 12685025453) (lf 14966989007) (lf 811091) (lf 139650460008506))) (node (node (lf 117110136283283) (lf 31339772813337) (lf 1558297154224275482) (lf 3326231)) (node (lf 2214830107) (lf 69823216705567) (lf 9371954918370892693662) (lf 3375457)) (node (lf 98967590576290) (lf 119311039013063) (lf 68727060930667) (lf 98967321215016)) (node (lf 1450033) (lf 123709085573321) (lf 140754200363224) (lf 131954818023496)))) (node (node (node (node (lf 1597603) (lf 128657491050586) (lf 1597603) (lf 1597603)) (lf 12148170915) (lf 186922681647124) (lf 17114587327)) (node (lf 100615985504407) (lf 833265998702641304) (lf 16980385997) (lf 3506485)) (node (lf 2080595991) (lf 5033746499) (lf 811043) (lf 3457393)) (node (lf 101716705222821) (lf 129206509461699) (lf 1135039063399415980) (lf 119858847760436))) (node (node (node (lf 1695903) (lf 139654083887216) (lf 1695903) (lf 1695903)) (lf 101716973740197) (lf 122060287959238) (lf 1157563659344281824)) (node (lf 84122774184073) (lf 855787295844221082) (lf 69825498701903) (lf 3342663)) (node (lf 53328528777241) (lf 117111478853827) (lf 15235342503) (lf 3219847)) (node (lf 129205167055019) (lf 14027432133) (lf 17114685615) (lf 138550679928886))) (node (node (lf 1220629) (lf 101717107957911) (lf 119311307448473) (lf 3195149)) (node (lf 10404224882845128286226) (lf 139100906021037) (lf 140202833862815) (lf 3490133)) (node (lf 1351717) (lf 14430052551) (lf 13355929156955920744490) (lf 102264782405656)) (node (lf 8707709976289488486564) (lf 1695947) (lf 1859763) (lf 1785946))) (node (node (lf 810733705035423890) (lf 66524279136281) (lf 14967070923) (lf 3162395)) (node (lf 4093911069) (lf 105015911309487) (lf 1585320401457250336) (lf 3490145)) (node (lf 1324083581899038754) (lf 128106595131529) (lf 7315742765) (lf 109962437656616)) (node (lf 1369155862660497452) (lf 1008921229322191048) (lf 1153058409375531192) (lf 117661971955796)))) (node (node (node (node (lf 110512261243017) (lf 139652607492186) (lf 110512261243017) (lf 110512261243017)) (lf 12282388627) (lf 14564368581) (lf 141304359002337)) (node (lf 118208171532435) (lf 34638710399003) (lf 1135030266031145164) (lf 3424567)) (node (lf 10805829783) (lf 15235326147) (lf 15772442819) (lf 3424627)) (node (lf 8560118009301034123400) (lf 1053955576194228418) (lf 1974507) (lf 136351522422836))) (node (node (lf 1543675923) (lf 846777897163571348) (lf 122060220711062) (lf 3219847)) (node (lf 119309428007063) (lf 1548349) (lf 69825364451359) (lf 3195211)) (node (lf 2886000675) (lf 116561655931074) (lf 16175145161) (lf 3441021)) (node (lf 1417261) (lf 1941709) (lf 202317723697232) (lf 116560715481146))) (node (node (lf 46732801122323) (lf 105015642841239) (lf 136904298930329) (lf 3244303)) (node (lf 120407194820755) (lf 851282596235411612) (lf 140202699612367) (lf 3424599)) (node (lf 29140078370853) (lf 963883583378350274) (lf 15906726059) (lf 117657945423896)) (node (lf 12819243183) (lf 1712209) (lf 25233924152) (lf 2031736))) (node (node (lf 1237015) (lf 66524279021593) (lf 15101288661) (lf 3211553)) (node (lf 12684861595) (lf 140200551866527) (lf 123710025179345) (lf 3424613)) (node (lf 12282306727) (lf 8560262138234951729288) (lf 68727060930637) (lf 123156577386536)) (node (lf 131953275027628) (lf 6107603027) (lf 25502392380) (lf 131955623329876)))) (node (node (node (node (lf 368669) (lf 138553498501216) (lf 368669) (lf 368669)) (lf 1482805) (lf 47834326425623) (lf 141304224751857)) (node (lf 963857191877664914) (lf 11584825526706189451290) (lf 1135030265628426396) (lf 3359035)) (node (lf 12819095707) (lf 1613893) (lf 195720318304292) (lf 3252619)) (node (lf 58827831894059) (lf 5167996997) (lf 2089201) (lf 1490998))) (node (node (lf 1812127763) (lf 1499191) (lf 123709622509769) (lf 3416479)) (node (lf 7969822190145161576596) (lf 68723570860077) (lf 123710025195735) (lf 3178833)) (node (lf 11476967587) (lf 47833655337027) (lf 15638012073) (lf 3383707)) (node (lf 11611234469) (lf 5302214727) (lf 17248952553) (lf 128655343566906))) (node (node (lf 46732801187861) (lf 855785096552431766) (lf 9150593986187843141784) (lf 3277077)) (node (lf 981871590655615122) (lf 34638576148527) (lf 9371954918371161194702) (lf 3391835)) (node (lf 99517413499043) (lf 1477224663142137864) (lf 15772246187) (lf 131951596797976)) (node (lf 1433771) (lf 62127843418185) (lf 141303956185305) (lf 117661166649416))) (node (node (lf 47832447000599) (lf 136901614297269) (lf 14698586317) (lf 3457321)) (node (lf 1319069) (lf 1144019321196298414) (lf 15101272273) (lf 3359083)) (node (lf 12282355879) (lf 58829979623499) (lf 139104396091627) (lf 138549740404776)) (node (lf 3959857203) (lf 5839151171) (lf 2089087) (lf 119861129461846))))) (node (node (node (node (node (lf 141841429446674) (lf 138552827412566) (lf 141841429446674) (lf 141841429446674)) (lf 3959840787) (lf 1744981) (lf 17249067231)) (node (lf 10256777044239291965458) (lf 136901614280873) (lf 15101239501) (lf 3391797)) (node (lf 2214846487) (lf 4765294659) (lf 1859683) (lf 3375473)) (node (lf 10920724719606218129416) (lf 120410416455883) (lf 139104396091597) (lf 109963242962996))) (node (node (node (lf 13691617436) (lf 139653681234026) (lf 13691617436) (lf 13691617436)) (lf 11363464596172608782356) (lf 12617996332616565440534) (lf 1157564759124410592)) (node (lf 18143619768341) (lf 105015911211163) (lf 53332690034719) (lf 3547567)) (node (lf 8191210140627843104918) (lf 5704851525) (lf 15638225063) (lf 3473785)) (node (lf 129204227498147) (lf 14027432139) (lf 1925327) (lf 128655075131446))) (node (node (lf 12013723795) (lf 11437260579666835849238) (lf 136903762043033) (lf 3383707)) (node (lf 50031738724379) (lf 103916399665325) (lf 140202833862871) (lf 3391829)) (node (lf 15235080355) (lf 13490512067) (lf 1630362445917470794) (lf 92369177608216)) (node (lf 12684992677) (lf 1712335) (lf 811059) (lf 1638472))) (node (node (lf 99516339658901) (lf 66524279136309) (lf 1558297154224209946) (lf 3424537)) (node (lf 1946378261) (lf 69823216672815) (lf 1843297) (lf 3408225)) (node (lf 98967590600869) (lf 128106595147913) (lf 62129722712141) (lf 100066832859176)) (node (lf 62125695688745) (lf 123709085556937) (lf 140754200363192) (lf 136352864600136)))) (node (node (node (node (lf 13020446866) (lf 131956025983066) (lf 13020446866) (lf 13020446866)) (lf 12148170899) (lf 1531270608053633044) (lf 140754602934462)) (node (lf 118208171548823) (lf 1116994424628740264) (lf 16980385949) (lf 3522869)) (node (lf 6375596055) (lf 6644392003) (lf 1925347) (lf 3482023)) (node (lf 6789194545579406164104) (lf 129207314800843) (lf 1080994218401956012) (lf 123157382692916))) (node (node (node (lf 1695919) (lf 138555109113976) (lf 1695919) (lf 1695919)) (lf 101716973740181) (lf 122060287959190) (lf 3162371)) (node (lf 101715094462613) (lf 855787295844155546) (lf 69825498701855) (lf 3408201)) (node (lf 1297054836638056472) (lf 117111747289283) (lf 1630375) (lf 3375485)) (node (lf 129205167022243) (lf 1712333) (lf 2089167) (lf 139650191573046))) (node (node (lf 29138736029715) (lf 105015777091751) (lf 136903762026649) (lf 3260685)) (node (lf 102814874558611) (lf 139100906021021) (lf 122610245099727) (lf 3539285)) (node (lf 29139809902627) (lf 13893165251) (lf 1630361895557480490) (lf 1245208)) (node (lf 4228243499) (lf 14966972615) (lf 1851570) (lf 1835104))) (node (node (lf 954848893111279762) (lf 31339638497305) (lf 14967070875) (lf 3244315)) (node (lf 4093878293) (lf 105015911309471) (lf 193520556703776) (lf 3514795)) (node (lf 11342766243) (lf 8560262142083443769540) (lf 8389533805) (lf 116559507521576)) (node (lf 132503030849705) (lf 1080978823360118984) (lf 2072701) (lf 119860995244116)))) (node (node (node (node (lf 11275534473) (lf 128657893703776) (lf 11275534473) (lf 11275534473)) (lf 12550824099) (lf 14295802005) (lf 141304358969585)) (node (lf 118209782145171) (lf 34638576115755) (lf 1008926177527169180) (lf 3506487)) (node (lf 12819112095) (lf 13624729795) (lf 15772442787) (lf 3473779)) (node (lf 8560118009301034107016) (lf 1053962173398221003) (lf 17114734827) (lf 138550545711156))) (node (node (lf 1812111379) (lf 828761849185206420) (lf 119311441764553) (lf 3227907)) (node (lf 119309428007061) (lf 33539064504365) (lf 69825364418639) (lf 3244363)) (node (lf 6644097059) (lf 116561924366530) (lf 16175145129) (lf 3473789)) (node (lf 4094042157) (lf 5436465227) (lf 202317723697200) (lf 117660227125306))) (node (node (lf 29139004497941) (lf 855785096552530086) (lf 136903761928345) (lf 3260687)) (node (lf 120409073901723) (lf 1135011022429847708) (lf 140202699612319) (lf 3490135)) (node (lf 3020234789) (lf 1646665) (lf 130307900334251) (lf 119856968712216)) (node (lf 1450159) (lf 53331750412361) (lf 25233924152) (lf 2064508))) (node (node (lf 30238247673875) (lf 11511308765289750265880) (lf 15101288653) (lf 3277089)) (node (lf 1286299) (lf 140200551833775) (lf 141302345490649) (lf 3457381)) (node (lf 100617059360931) (lf 8560262142083443769480) (lf 68727060930605) (lf 128654135607336)) (node (lf 131953275027624) (lf 5704933443) (lf 17249050861) (lf 136353669906516)))) (node (node (node (node (lf 147339658756124) (lf 139653010145376) (lf 147339658756124) (lf 147339658756124)) (lf 31339638579237) (lf 1540282755446358086) (lf 141304224751841)) (node (lf 963870386017198226) (lf 105016045559987) (lf 1826911) (lf 3391803)) (node (lf 14966579355) (lf 46734412128323) (lf 195719646969892) (lf 3375481)) (node (lf 58827831861283) (lf 7315497035) (lf 1974479) (lf 109963377180726))) (node (node (lf 10134659219) (lf 31339772796951) (lf 136904298930391) (lf 3449251)) (node (lf 7969822186296669536392) (lf 68723570860061) (lf 123710025195727) (lf 3244369)) (node (lf 12013838499) (lf 47834058006599) (lf 136905372803273) (lf 3408255)) (node (lf 12684992683) (lf 6375989319) (lf 17248952529) (lf 131953878499386))) (node (node (lf 10182836931263069331474) (lf 855784546461073558) (lf 9150593986187708924056) (lf 3162391)) (node (lf 981886983952629915) (lf 34638576148511) (lf 8265145767599913156766) (lf 3440987)) (node (lf 99517413531813) (lf 119310502125765) (lf 1062978719843958954) (lf 136349643374616)) (node (lf 12819226791) (lf 62128917192781) (lf 141303956185273) (lf 119860189937736))) (node (node (lf 47832446984211) (lf 101717107875993) (lf 16980336853) (lf 3195179)) (node (lf 12684861589) (lf 1144019321196298398) (lf 17248821465) (lf 3391851)) (node (lf 819750800968704162) (lf 58829979639883) (lf 132507057873101) (lf 139649252048936)) (node (lf 3557187619) (lf 5839151123) (lf 25636626526) (lf 123159664394326))))) (node (node (node (node (node (lf 1335443) (lf 139652339056726) (lf 1335443) (lf 1335443)) (lf 12282405043) (lf 46734814781461) (lf 17249067199)) (node (lf 100615582834835) (lf 136901614280857) (lf 16980386005) (lf 3424565)) (node (lf 4228128799) (lf 5570601027) (lf 876643) (lf 3408241)) (node (lf 101716168335497) (lf 129206375243971) (lf 139104396091565) (lf 116560312827956))) (node (node (node (lf 148439304618014) (lf 136355548954736) (lf 148439304618014) (lf 148439304618014)) (lf 11363446580124630417428) (lf 122610110881943) (lf 1157564759124345056)) (node (lf 10330428900450345598996) (lf 102816351084699) (lf 53332690001999) (lf 3178821)) (node (lf 1318945) (lf 5704884293) (lf 1908935) (lf 3506553)) (node (lf 129205167038635) (lf 13758980293) (lf 1925295) (lf 131953610063926))) (node (node (lf 12013756563) (lf 11437260579116744491030) (lf 136904298930389) (lf 3178761)) (node (lf 50031738740763) (lf 103916399665309) (lf 123710025162911) (lf 3424597)) (node (lf 15235113123) (lf 118211393167559) (lf 1630362445917470762) (lf 98966247473176)) (node (lf 15906218149) (lf 13893198023) (lf 679987) (lf 1736788))) (node (node (lf 117110136316053) (lf 31339772715033) (lf 1558295504352788506) (lf 3490073)) (node (lf 4093878299) (lf 69823216672799) (lf 193520556818512) (lf 3440993)) (node (lf 1368103) (lf 128107132035269) (lf 8389501035) (lf 102265856147496)) (node (lf 62125695672361) (lf 132506252353741) (lf 140754200232120) (lf 138551887888456)))) (node (node (node (node (lf 40134926082057) (lf 136354072559706) (lf 40134926082057) (lf 40134926082057)) (lf 12550856883) (lf 1531270608053633044) (lf 141304359002361)) (node (lf 118209782161559) (lf 1116994424628641944) (lf 16980287693) (lf 3359031)) (node (lf 6375858207) (lf 13356277955) (lf 1859779) (lf 3359091)) (node (lf 8560081976655523119240) (lf 129207314768067) (lf 1135037413930401964) (lf 128654940913716))) (node (node (node (lf 13825851550) (lf 139654620758136) (lf 13825851550) (lf 13825851550)) (lf 101716973625493) (lf 118761685827734) (lf 3187075)) (node (lf 101715094462601) (lf 846779546229620890) (lf 69825364451415) (lf 3424585)) (node (lf 123705863954585) (lf 954875284611965122) (lf 127558517047462) (lf 3391869)) (node (lf 1053937981860438178) (lf 1679557) (lf 2089135) (lf 1523770))) (node (node (lf 46730922074131) (lf 105015777091735) (lf 136904298930377) (lf 3162383)) (node (lf 120409073885339) (lf 139100905971885) (lf 140202699612375) (lf 3359063)) (node (lf 2751766563) (lf 14430036163) (lf 15906726115) (lf 109961363914776)) (node (lf 4228243495) (lf 1695943) (lf 2039929) (lf 1917034))) (node (node (lf 954862087519248530) (lf 66524279119913) (lf 14698504347) (lf 3440925)) (node (lf 10478020867438799962132) (lf 140200551866551) (lf 15101321433) (lf 3375461)) (node (lf 100617059377319) (lf 7969930299079227113608) (lf 7584194637) (lf 117659019165736)) (node (lf 132503030833321) (lf 1080987069898670284) (lf 25502392428) (lf 123159530176596)))) (node (node (node (node (lf 13423018121) (lf 131956428636256) (lf 13423018121) (lf 13423018121)) (lf 12550824083) (lf 118761551593620) (lf 141304358969569)) (node (lf 118209782210711) (lf 32439015923739) (lf 1135030266031145116) (lf 3522871)) (node (lf 14966595743) (lf 15235375299) (lf 7315677253) (lf 3506547)) (node (lf 1400875) (lf 1679437) (lf 16175161551) (lf 139650057355316))) (node (node (lf 3422724115) (lf 846776247694688404) (lf 136903762043093) (lf 3326211)) (node (lf 6789122479188201341064) (lf 33539064504349) (lf 69825364418591) (lf 3260747)) (node (lf 87650737709102135901454371) (lf 116561924391109) (lf 16712016073) (lf 3506557)) (node (lf 4094009381) (lf 5436465223) (lf 202317723467824) (lf 119859250413626))) (node (node (lf 46731190542357) (lf 855785096552530070) (lf 8265118743802991411352) (lf 3326223)) (node (lf 120409073868947) (lf 1135011022027194524) (lf 140202699579599) (lf 3539287)) (node (lf 3557105701) (lf 44535120453701) (lf 15772442827) (lf 123155503644696)) (node (lf 11745452199) (lf 62128917192783) (lf 25233924152) (lf 2080894))) (node (node (lf 47830433718291) (lf 101717107974313) (lf 16980386011) (lf 3391779)) (node (lf 10805813397) (lf 140200551833759) (lf 141302345490641) (lf 3506533)) (node (lf 11745419427) (lf 8560262142083443753096) (lf 8389501005) (lf 131952670539816)) (node (lf 1466419) (lf 5704933395) (lf 17249050813) (lf 138552693194836)))) (node (node (node (node (lf 1417373) (lf 131957099724906) (lf 1417373) (lf 1417373)) (lf 33538661834773) (lf 1540282755446358038) (lf 141304224686305)) (node (lf 963870386419859607) (lf 103916399648923) (lf 53332690034775) (lf 3277117)) (node (lf 12819095703) (lf 5704818755) (lf 195720318058532) (lf 3408249)) (node (lf 10994520702001000833058) (lf 5436448837) (lf 1974447) (lf 116560447045686))) (node (node (lf 10403094675) (lf 11437260579666835947558) (lf 123709622509721) (lf 3482023)) (node (lf 7969822190145161576584) (lf 68723570810925) (lf 140202833862875) (lf 3342673)) (node (lf 15235063971) (lf 1468216364308684866) (lf 136905372803241) (lf 3441023)) (node (lf 15906218155) (lf 14027448523) (lf 17248952497) (lf 136351925076026))) (node (node (lf 10182981046451145187346) (lf 1515577) (lf 1794139) (lf 3211543)) (node (lf 981886983818403986) (lf 69823216705591) (lf 9371954918371161194654) (lf 3490139)) (node (lf 94569275629730) (lf 128106595147973) (lf 1941613) (lf 138548666662936)) (node (lf 1433767) (lf 62128917192777) (lf 141303956054201) (lf 123158724870216))) (node (node (lf 47832447049751) (lf 136901614297257) (lf 14698586269) (lf 3178801)) (node (lf 1286293) (lf 1144019321196232862) (lf 15101272225) (lf 3441003)) (node (lf 1384489) (lf 58829979607107) (lf 132507057873069) (lf 100067638165556)) (node (lf 3557187603) (lf 6107586627) (lf 25636626494) (lf 128657222615126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ce3cd82650f05 0x14ba41ac067082d 0x23c217483782e6 0x20ee0b6852e9073) (w 0x17bc41ec63d0e65 0x21063288026907f 0x9c318872b0ca1 0xe2418c4843800a)) (q (w 0x1f7a1a0c341108b 0xd2c2154847864a 0x212e16f85fe9093 0x9241bc5cb106d) (w 0x1742426c5830b02 0x1a3a427c6450e3a 0x1ca4324468f8e76 0x14428c01d0c5a))) (q (q (w 0x2156029805b10a7 0x215e289838f0ab9 0x192a316c62d0009 0x1944325c01d0c66) (w 0x2166166884c8ca3 0x214242dc4810049 0x1b0a428c00502b2 0x18c4002485d8c8a)) (q (w 0x218628685cc90bf 0x1354431c4d3005d 0x211e42387ee90cb 0x90242ec85d0d9d) (w 0x18fc37a486780f6 0x102a435c51910d3 0x1643c6486d8096 0x1cc438f486f8eae)))) (q (q (q (w 0x1522439c6f110e3 0xbc401745498ac2 0x684156487585e6 0x21e60f0802e90ef) (w 0x1cb437dc73b0df5 0x141c2b3854490f7 0x5b429c852e90fb 0x141c2b0854690ff)) (q (w 0x16bc1e7802e9103 0x22161e788789107 0x12443c4370859 0x222631986310a12) (w 0x1572445c3f30b91 0x40424c83a90766 0x223e192851c911b 0x88a448c3af0049))) (q (q (w 0x10ba449c1fb0572 0x178a44ac34b0882 0x96244bc5310c42 0x1a1244cc20704f6) (w 0x226e2eb887190e2 0x1aa244ec435085d 0xd2c29746a98e36 0x2286391873e913f)) (q (w 0x107430188a38da6 0x229e1a5889c914b 0x1a6a454c71d0bb1 0x1c6c33c469b8c8a) (w 0x22ae26784328cf3 0x22b639087230e11 0x1ce2457c8730bad 0x22ce38e88b18e76))))) (q (q (q (q (w 0x1b1245ac2850bd1 0x1bb434548b78e62 0x89c45dc6cb1173 0x1bd438686c8917b) (w 0x1b2a460c40d117f 0x9dc12c46418c82 0x22cc2ea48c3840e 0x190e321868c9167)) (q (w 0x1ce42ff468d844e 0x134421948c58c8a 0x232624e842c918f 0x179a465c4a30c01) (w 0x10dc2f448cd886e 0x2346398872e919f 0x234e32287390bf9 0xe3423848d58d06))) (q (q (w 0x18fc33d438d899a 0x81c13d82568cf7 0x191438285b491af 0xb2415548d98e72) (w 0x237610482aa91b7 0x19aa46fc5411169 0x18f4390466b8e52 0x23861a584308c7b)) (q (w 0x17fa471c53d0bc5 0x1bb433348a19142 0x23962c380248ccf 0x1ab4473c7310de1) (w 0x23ae25d842c91d3 0x1a12476c8b30bf9 0x9ec2f346858e62 0x23c629885e291df)))) (q (q (q (w 0x1ce2461c1731185 0x23ce2ff884f909e 0xaaa47ac4a90c01 0x1b1a47bc20f05de) (w 0x20f434348f9907a 0x23962c288e491f7 0x77609181dd05fd 0xac247ec8b10ddd)) (q (w 0x9ec2f448ff81ae 0x240e2b685ee9203 0x241636287310dc9 0x118a474c8e906b5) (w 0x13aa483c3f9093e 0x18e432b44eb87be 0x16140124639804e 0x24261dc85fc8caf))) (q (q (w 0x197632e87290ce1 0x195e16882cf0cad 0x1b4a485c73b0d9d 0x228c20e46d38e46) (w 0x243e39985ee921b 0x17bc488c8b10e59 0x18fc37a851c9227 0xa1c2f346f58d92)) (q (w 0x245e45b871e922b 0x2fa48cc2df11e9 0x1c3435844f989f2 0x246e42786008d63) (w 0x18ec48ec71f0ba1 0x248643985d0923f 0x216a491c5c3111d 0xebc19a485b8906)))))) (q (q (q (q (q (w 0x14bc2cf817c924b 0x24a6005834f124f 0x163a197c3af065d 0x163e1d98025091a) (w 0x262495c1730325 0x1ce4425492d808a 0x24be2f9872d0c8a 0x24c62fc849111c9)) (q (w 0x24ce09c82510469 0x24d618883a70669 0x3241bf837b10a5 0x247e48f872e926f) (w 0x24ee2b189398bde 0x24f628c883f0de5 0x102a49fc0590449 0x17ba4a0c7270c82))) (q (q (w 0x18bc31649438ace 0x18be46085188c5b 0x102a4a2c3250a31 0x25261f8894780b2) (w 0x1752390c83f0e41 0x192400e494b84e2 0x253602a82248c93 0x15342a3839d0701)) (q (w 0x153603d84208703 0x217a328c651004d 0x18c2319c633063e 0x158428c46318e56) (w 0x2284349485f8a0e 0x8042e448a1847e 0x254618b85cc929f 0x8d24a9c5670be1)))) (q (q (q (w 0x186c2f249558096 0xc9c28c49578a62 0x14624acc5070ad2 0xf7c2d9495b8646) (w 0x9ec103823092bb 0x20f641e86f292bf 0x17f24b0c51912a6 0x1bbc28d49638952)) (q (w 0x259e39c864512cb 0x25a64a283251181 0x146a4b5c39308e1 0x1bc428d496d8a0e) (w 0x1bc62ea871f0c76 0x146a4b3c9670bf9 0xfc420549219242 0x25c614285e492df))) (q (q (w 0x259e283856112cd 0x139a4b9c33906e1 0x25de1ef8975893e 0x10224bcc3f10811) (w 0x1b3c20f497b864a 0x1b3e361807b0c8a 0x89a4bec07b083d 0x1cc4388497f82ae)) (q (w 0x1c3c2e449818da2 0x2cc024470f8c8a 0x1bb434a4983816a 0x12c20746958daa) (w 0x175e4a085d6930b 0x1cfc349c7230d25 0x261e1ef84e69283 0xdd24c4c059044d))))) (q (q (q (q (w 0x262e1a585370882 0x1b1631d86c512f5 0x213c2fe498d8dca 0x26462228914931f) (w 0x105a2acc5590561 0x19c14749938636 0x1ba4273428d851a 0x264a31fc70b0c7e)) (q (w 0x157c2fc49938096 0x265e0ab8222932b 0x1b924ccc281017d 0x1c842e9499b91a2) (w 0x267e48885fc933b 0x24442f949a18bde 0x269603380c09347 0x1ce4322872d1205))) (q (q (w 0x1ce439d87048c8b 0x15b439047398b66 0x17ba4d3c5d30e43 0x17ca31dc63b0e5e) (w 0xa9c23849a98572 0x151a4d5c38f10ae 0xc6c28c487b90f6 0x35c4b549ad882e)) (q (w 0x158c2f749af8012 0x1bae37686ea9363 0x80430089410481 0x1c842e849b385be) (w 0x194e32980268e43 0x1b162e886c50e3d 0x17f234ac6950481 0x15844b649b5921a)))) (q (q (q (w 0x1b2c45c8224936f 0x174448b84088d97 0x245e386870a9173 0xaaa4dcc2190b99) (w 0xc9420849bb8086 0xd3c04c8432937b 0x11c06c49bf8012 0x24021896a9383)) (q (w 0x1a5e352869692d7 0x13a24e1c6930481 0x10d442449c581d6 0x1abe39186ae938f) (w 0x17f2332c7230cc9 0x1b5437689c98e86 0x1bce39186f29397 0x1c1a4e6c20f0b99))) (q (q (w 0x1b1a4e7c5b30c76 0xc9441fc409107e 0x1b1e39186c693a3 0x25ba4e8c56d13a1) (w 0x1bd420449d3814a 0x27560fd82228deb 0x20432a87030cc1 0x260420e49d7804e)) (q (w 0xc441c949d98b92 0x21ae435871493b7 0x25f2327c7290c9d 0x26e24a7c94f1302) (w 0x222a4c0c0090016 0x1e62435c32510d6 0xba445c1fb03f2 0xc9437a49dd85ea))))))) (q (q (q (q (q (q (w 0x110447146f582ae 0x25ee1f9897a91c7 0x277e3d987b10f6e 0xba4f0c97b0f89) (w 0x1f124f1c4d909ae 0xd5c27349e5864a 0x1c4638885c893cf 0x1b24f4c53f12e1)) (q (w 0x27ae11a823101fa 0xbfa4f6c6150bc5 0x45c21649ef8246 0x8c16949f18262) (w 0xedc20e49f38042 0x122c246802493eb 0x1244247802493ef 0x27ee39c884a93f3))) (q (q (w 0x1ccc37389c50be5 0xbf401482fa938b 0x47c091888685f7 0x8400f858c85fb) (w 0x27fe0bc825c93fb 0xa62500c84b0f35 0x952501c20105be 0x8c2c54a0582e6)) (q (w 0x234438345898b12 0x281e2da85f10b17 0x2202504c3f90fd9 0xd0c2154a0b832e) (w 0x26ee10b89ba941b 0x10ba507c2090551 0x128c4c74a118686 0x28560d382ac9427)))) (q (q (q (w 0x1cbe398872f0be1 0x2fa50bc07b0ea1 0xaa250cc01308aa 0x17aa0a0c1430282) (w 0x1fc250dc54108aa 0x6ac1544a1d8ac2 0x18c63188004943f 0x1ba6385870d0dd1)) (q (w 0x1c2e1ef873912c5 0x1ce625783f90839 0x15602a82c10449 0x17ca510c4ad0c01) (w 0x13143064a238582 0x289625f860c898b 0x9a513c1bf035d 0x15fc012464f8c9e))) (q (q (w 0x474155457d8afa 0x1cbe397871e9453 0x1a1a37ec7310df9 0x4c06046878e46) (w 0x1cbe39785d49457 0x28b61a5843b06d9 0x219a380c70d0e01 0xf142e0470d84c6)) (q (w 0x28c601182d6945f 0x2812519c1010936 0xe9c4ed4a35841e 0x21fe288887e93b7) (w 0x286246dc20911b5 0x8444ff4a198512 0x286e1448a1a93ff 0x21aa499c2111265))))) (q (q (q (q (w 0x18d4002486b8a0e 0x1631b80048c6b 0x9a00ec64d0039 0x19bc07740278caa) (w 0x4de33b813681df 0x1722201c6c10805 0x1c4c2e446378e2a 0x195638b85c88c9b)) (q (w 0x1b522e4c7190b91 0x1bb436f466f8dda 0x19a635286688cef 0x1a72352c73b0db1) (w 0x1cc436d469d8e62 0x4de39881368d83 0x193236ac7310e21 0x1ca4201464d8e46))) (q (q (w 0x19f6395867c8807 0x18d2359c72b0d65 0x1c0c35b46358e36 0x76381801c8d6f) (w 0x198a013c703004d 0x1a8c34046638d46 0x1635180048d03 0xc62351c50f1251)) (q (w 0x84c00646d9871e 0x14dc2f446db8422 0x57a376c4490dbf 0x1c0e11a8233038a) (w 0x55c449471180c6 0x106e20d82428e27 0x1c4c38ac8fb0be1 0x1c4238bc2b90ada)))) (q (q (q (w 0x95a388c007041a 0x8342e64719812a 0x1c8e07f84168e37 0x1c4c3bf47298932) (w 0x173409f82308e57 0x48404d47318416 0x23ee28985cc8e77 0x136e26f802b09b5)) (q (w 0x137e28a820b0b99 0x10ba494c02909c5 0xf4427081210a4e 0xb7c3004a3789b6) (w 0x15b42b3881e9473 0x28f628385189477 0x209251fc5670a31 0x159c4124a41947a))) (q (q (w 0x1e6a520ca411487 0xb7c3cd4a459472 0x292652287ae948f 0x292e3a58a390e91) (w 0x2936139800f0309 0x108a527c5670f49 0xf341ba442380f6 0xc3c2174a518786)) (q (w 0x80411f4a53882e 0x201c24f881294ab 0x12a43fd4a57903a 0x12bc3fe4a598946) (w 0x295e52b8a591012 0x29663b182650ec9 0x2964134826f0efd 0x1da4137878294b3)))))) (q (q (q (q (q (w 0x29761fc841e94b7 0x9bc3c68a130f15 0x102c36386dc94bf 0x4b407180e908c6) (w 0x13a448480270cea 0x4b2530c3f309ce 0x18b40638a638ce2 0x13a401a80e500b2)) (q (w 0x102c284850b08c6 0x299e15a885294cb 0x118c285803501ca 0xc9c18f840b0446) (w 0x22dc34286c10daa 0x9bc0fd871f1172 0x1e5c0ab83f90ba2 0x1f0c40387f91026))) (q (q (w 0xd652b882f0efa 0x3963ab8a610ea9 0x4b2409c05912fd 0x168c3ff46738ce6) (w 0x29ae2d1881494d3 0x29b62838a69093e 0x1fbc3f6849f0fd5 0x1e2c24f878894df)) (q (w 0x18d435a4a718f1a 0x29ce19384088d6b 0x14c15a862d0c92 0x2754284850b00b6) (w 0x22dc34286d5044e 0x14dc2f24a7583f6 0x102412f83250fb6 0x1aaa53bc8b714ea)))) (q (q (q (w 0xeec002c33f000a 0xe0c35b867494f3 0x139c27483b5025a 0x29e420e890b0dc6) (w 0x16c02c8053018e 0x142c2838325064e 0x25bc23184610a12 0x22dc36086d50812)) (q (w 0x19d2063c3f303f6 0xad433ac12d003a 0x2754062839900b2 0x190c231846112de) (w 0x19542e486dd0c82 0x55c1f981fb0c9a 0xc9402980048b93 0x142c284840912de))) (q (q (w 0x3241cc8a668d6f 0x118c23089d5018a 0x1b0c36686a50c86 0x1724284850b0d6e) (w 0x17261db815707e6 0x324096865d0101 0x193232ec105018a 0x118c36e86c70d6e)) (q (w 0x1724130826d0cba 0x139c27483b7020a 0x1b44372841d083e 0x31e1f981fb018e) (w 0x17261d483af0631 0x295c3e480c70f99 0x29ee36a873c94cf 0x299c3b44a7d9472))))) (q (q (q (q (w 0xb844eb4a678f96 0xc8c1ce851e93af 0xc8e1dd8a790706 0x29e2533ca670f8d) (w 0x80c53c4a7f8a16 0x1e0a540ca7f0daa 0xa042f24a6794ce 0xec07180ca9507)) (q (w 0x1cf42fe4a85820a 0x7f431a866c950f 0x29fc08586d50196 0x272c085c41d083e) (w 0xd5418f805b00a6 0x10244b7846308c2 0x2a1c45b86c113be 0x1e043db87b507e6))) (q (q (w 0x295c53387b30f86 0xeec35b4a678c1a 0x1b041ddc41d08c2 0x1cf436386d30c9a) (w 0x2a260fd83f10e7e 0x180440e80c70ef9 0xcc5404a899512 0x1184540c325063e)) (q (w 0x10244b7841d083e 0x1b1c3698a8b8d82 0x1e5c300873f0e7a 0x2a263e583f11512) (w 0x55c1f98a770e79 0x1dbc3fd87890c02 0x1f1c52b8a89100e 0x16c029810a94ef)))) (q (q (q (w 0x118c2308355063e 0x1b4c4ef897912de 0xfcc39f88b70d82 0x1edc3da8601150e) (w 0x295c3d987c30f02 0x277e52f85d28f6f 0x1b5252fc771101e 0x277c3b74a8983f6)) (q (w 0x2a042044a8d9006 0x2a06360840b08c2 0x2a043b689df0fe9 0x2a341fc841d083e) (w 0x1b1c369863d14be 0xd4300873f0e7a 0xd652b87b714ee 0x178a3dbc50714d5))) (q (q (w 0x297e22a89df8a6e 0x16419287450ed6 0x29ae1f8840b0812 0x29de28385a30ee9) (w 0x29dc32a864114d5 0x1e0c1f881fb018e 0x1f6a535c7cb0f9a 0x164192875314be)) (q (w 0x29a2540c40b0812 0x2a04361870f0a0e 0x1fec3c483f303f6 0x168c3f84a6994d6) (w 0x29a43e34a6b8a0e 0x1c7c3db86d494d3 0x1e3413781fb0baa 0x29da3dbc7731032)))))))) (q (q (q (q (q (q (q (w 0x99432e4a77818e 0x174c4a5841f08c6 0x1c74337867709d2 0x29dc38786550dc6) (w 0x7ec1f880c70ef2 0x175453a871e818f 0x19760ab826f04cb 0x31c3b8c771101e)) (q (w 0x242c54540c787e2 0x174438f871d116e 0x1edc06387930f16 0xfcc13240c787e2) (w 0x1fec3c4826f02ae 0x31e06388030ede 0x175438f8a6b0da9 0x1fd41fc81fb04de))) (q (q (w 0x1db43f687eb0f0e 0x1f2a063ca69018e 0x2a02132c7cd093e 0xfcc536870f0d86) (w 0x29c40fd82650ff6 0x200c32e876e84cb 0x19761f987b7093e 0x19743fd83f10ee1)) (q (w 0x31c537826514e2 0x99612f85e6818f 0x1b04231810b08c1 0xd406387ae8cbb) (w 0x277a01aca6705b2 0x17f43eb40c78892 0x1962533c73d0f6f 0x2754136805f0c5a)))) (q (q (q (w 0x31406482930452 0x299c34286c108c6 0x55c0fd83f9080a 0x299a02fc50b0a12) (w 0x7ec1fc805f0daa 0x32435a832280bf 0x1b0420e846308c2 0x1cfc39e86f30da6)) (q (w 0x141c285850907f2 0x196630087d68647 0x196235ac1570646 0xfe435a86d50e7a) (w 0x1e0c3b4805f03f6 0x196614085e680bf 0x299e3a686b5889a 0x29a62f382810e99))) (q (q (w 0x1f2a535c5310bc9 0x294274405f80be 0x295c02f87c8814b 0x29b613785d280bf) (w 0x7ec1fc86d5150d 0xb8c170865094df 0xa4402f803494e3 0xf3c1a9403589b6)) (q (w 0x29de16f824080bf 0x1022540c1010929 0xf7c3f04a8b920a 0x54c1114a8d903e) (w 0x23c12b4a8f856a 0xf4409084e09523 0x139a549c9c7114e 0x23c2164a9587b2))))) (q (q (q (q (w 0x89a54cc439152f 0x239c342851d1326 0x2a6e13788ec9327 0xc1c15b84030c91) (w 0x89c01c85690ad6 0x1b5428d851d0446 0x174c38f88e70d0a 0x2a6c251850702ae)) (q (w 0x7ec202841904de 0x10dc47887d08073 0xe40ab89670fa6 0x100e21b85e2860f) (w 0x1f74406856112b9 0x264c38389c711e2 0x55c21b85e704be 0x1274251880f0a0e))) (q (q (w 0xd40fd8039060e 0x174a01cc7690fae 0x28dc215430794b6 0x105c2478331061e) (w 0x10dc34282270096 0x277c2f38a8704be 0x55c0fd84370806 0x1f2a2b4c7d50fa6)) (q (w 0x15a62b489678946 0x264e2fc84911099 0x88c1598a378f9e 0x1f540ab826f0d0a) (w 0x9bc0fd85d30e3e 0xd401c87690ad2 0xe63e687830fae 0x1f1a2b4c0590e89)))) (q (q (q (w 0x265428d4a9b87e6 0x29d24cac73f0de6 0x1cf43e38a9d8b86 0x1a1c4ea82b3132a) (w 0x1d3a4cac1570e7e 0x1114220875112f6 0x265412f826d0bce 0x1d6a4cac73f0d8e)) (q (w 0xfdc3164a9f930e 0x26543e54aa187ea 0x128c532864c932b 0x26543fa880f07e6) (w 0x1b0439f86c703f6 0x26563a186eb0e7a 0x22f602c88bd128d 0x97c45e8a691491))) (q (q (w 0x9b445e4a658bce 0x3944c6874e9547 0x299422284411546 0xa4c11240e582ae) (w 0x1b34352864308c6 0x9b402c89470d86 0x392149c3f303f6 0x7ec14887c707e6)) (q (w 0x1f4c30082e105c6 0x1f544ca89670f96 0xb8c1498a6081cb 0x14724c6c60105c2) (w 0x89c203c5c3080e 0x7ec0ab8771132b 0x1c7c34288e70b9e 0x26343b8c26f0baa)))))) (q (q (q (q (q (w 0x1c7439388b10dd6 0x1da413787c70baa 0x29860fd8a8e931b 0x1dc43f64a6584de) (w 0x1da4072898d0946 0x29d201ac039006a 0xd43eb403982ae 0x17e201ac7830f9a)) (q (w 0x11f43e340e5909a 0x263601a87d50ee3 0x2752547c1570a3d 0x1f4a552c1571136) (w 0xf742d94aa784de 0x3c1ad4aa98ade 0x29344e387e686b7 0x2a6455481eb0ebe))) (q (q (w 0x2104327864b0cfe 0x17fc42582e10f56 0x22c4392867b122e 0x2a9415b88050e3a) (w 0x1c7c3428a6502ae 0x1dec416826f0ba6 0x12a425584ad093a 0x16c11241eb8fee)) (q (w 0x107a33fc1fb056e 0x55c28d4a4d87e2 0x120c42687cf0a0e 0x11145344aa58abe) (w 0x2a7428d4aa98e9a 0x275415985f90abe 0x1cf4379868702ae 0x2a763b485fd0e7e)))) (q (q (q (w 0x2a92555c1570ed1 0x275415985f90de6 0x192a552c73f0d0e 0x1044053812b064e) (w 0xfdc3208667010a 0x89c55181b30d16 0x2aa4330805910b6 0x28043e480271082)) (q (w 0x17fc170884b03f6 0x29e02c89bc810b 0x212333c5070ffd 0x12ac2548aab154a) (w 0x2163b48a9d095a 0x1f1454ec44113bd 0x2a96192851e9547 0x193420e833d0d6d))) (q (q (w 0x1ade1f886c70da6 0x1b9c4c385310fa1 0x1f243e284a90d6e 0x2aa453484550bca) (w 0x261a35bc79b0e9a 0x9b435b4aa98dca 0x1da4042825f04c2 0x17543e9408583f6)) (q (w 0x139a35bc73f0c7a 0x19c43278aab9212 0xfd418e8408955b 0xfdc02985d6863b) (w 0xf6422187c4955f 0x4b404784ed085a 0x89c02c83d98e9a 0xc745578635029a))))) (q (q (q (q (w 0x193c32986710c92 0x7ec2ff8a0105c2 0x19fc39386eb116e 0x175438f868514c2) (w 0x55c4ca8a749563 0x1c7c34288e703f6 0x2143b487d30baa 0xc74557863494eb)) (q (w 0x22dc32786530c92 0x1022559c5d50e3e 0x1c72491c3251246 0x13a255ac5d5118a) (w 0xba096caad025a 0xd2c2174aad86a2 0x13340174ab78886 0x29d40428aa69573))) (q (q (w 0x2af60478ab69577 0x29d455d8a5b0ef1 0x1c3c4b24085810a 0x29d61f8880692cb) (w 0x263401a80850fad 0x23d401c873c806b 0x180403988c88073 0x216348873d0482)) (q (w 0x248a464c2e313ad 0x1a2c320868910d2 0xfd41fb8630931b 0x1f3401a87d493af) (w 0x2aee2548a4c806b 0x18ca444c50b1111 0x2224387851d0406 0x192418e86308c67)))) (q (q (q (w 0xd601a8782863b 0xc76327831d1081 0xc74318c4ab1555 0x8940a680531557) (w 0xae44ea867f14c2 0x1b1c17082e303f6 0x1cb445887330d0e 0x2a9c4d487370dd6)) (q (w 0x2b0646889a8957f 0x206413785d30e3e 0x247c4d44abf957e 0x1c4a48fcabf0ef2) (w 0x2afe4d487330d0e 0x210444484070c99 0x8a402986f30c62 0xb8c0fd82b902ae))) (q (q (w 0x22c4399868705c2 0x26a439b86eb0e5a 0x5440ac8aaa880f 0x19fc11280531162) (w 0xb8417181fb13aa 0x8a40a889d69587 0x1a6413a8059128e 0x7ec318864f1082)) (q (w 0x1bac2038ac30b9e 0x1cdc36386871162 0xae44d487330e5a 0x1f3417082df05c6) (w 0x102a13ac035123e 0x275a1fbc3f700a6 0x101e114840b029a 0x2a5a2e7c14d1555))))))) (q (q (q (q (q (q (w 0x23143964699888a 0x1a643e448c59352 0x19ae3358648923f 0x1f5c01a82751189) (w 0x226e44d8a6484eb 0xee1fe803b083d 0x2afa1fec14d10a5 0x291a555c035154e)) (q (w 0x2aac3e3826d14ce 0x1da413a8035157e 0x299e560873c84eb 0x9d44624aab8c02) (w 0x180201ac7d7006a 0x3ec06042759222 0x193c0748a629587 0x17f2074c63109d2))) (q (q (w 0x2b163e58a638946 0x19422bcc5790be1 0x139c31882bb0742 0xb8417185f30bde) (w 0xd43c143a18c02 0x29de1008a76806b 0x2b1e17182e11081 0x193c325867107b1)) (q (w 0x12ac256849d158e 0x2ac43e943d985c2 0x97c25584ad093a 0x12a41ec87c88ce3) (w 0x1f4c137889a87b3 0x321ecc6e707b2 0x3bc0618471062a 0x84c03780b7024e)))) (q (q (q (w 0x10cc07082570422 0x110c00c8671011e 0xb6424e808f085a 0x19fa05bc05b056e) (w 0x3be13785d510e2 0x3bc3ae80b71005 0x29b43e940b78952 0x2dc1ec46718c7a)) (q (w 0x9bc55a40b78ce2 0x1f1c05b87d307b3 0x1c9c375812c816f 0xb8417180ef14da) (w 0x3be3e387d30c02 0x89a05bc769016e 0x1a141fb8a610b9e 0x25fa096c1fb116e))) (q (q (w 0x7ec4a5871f0d0a 0x1f4c2e7c05904da 0x7ec15b894c8ce3 0x1da433887c690e3) (w 0x291c1ec40b7816e 0x212c3b243d98fa6 0x203a05bc0b707b2 0x1f1c30082930b9e)) (q (w 0x2dc4b3876901de 0x1024190833e816f 0x1b8425c83f10842 0x9c32580030d52) (w 0x2b1c464831d0ca6 0xb8416f82e3116e 0x2de05b87cc8007 0x2dc077c47d0f95))))) (q (q (q (q (w 0x2dc20281eb0946 0x3c401f806a816f 0x5d60ba825483d7 0x12205bc0b70bf9) (w 0x3142314293823a 0xc762d3802e818b 0x14542e643d98b4a 0x16ca25cc2110843)) (q (w 0x1f322b2c3db0aca 0xb7c43340b7816e 0x2dc42787d28b9f 0x19c61e684e0816f) (w 0x1d0c354c6eb130d 0x203e1ef835a8dc3 0x1892427c2130b99 0x2de01a80b70bda))) (q (q (w 0xcc2312c47d0fa9 0x29ba44dc30f06be 0x55c54987c90646 0x1f12191c7cb0946) (w 0x128c3e883230dc2 0x2dc30d8ac50f96 0x261c3e24323806a 0x23262b087ce8dc3)) (q (w 0x9b44388a610c95 0x253635286e29297 0xc8e31283230fa9 0x1f24312c4411091) (w 0x29b62fe849d0952 0x252c537c32106b5 0x29ba4a5c6870d5e 0x4ac096864b0d5a)))) (q (q (q (w 0x1c242db81e709da 0xf7c02c826d0dce 0x17f42558ac71296 0xb843e387c507be) (w 0x4b653685ff05c6 0x1a1c276c8130f8d 0x9b43e8812d0e7e 0x1a64500412d83f6)) (q (w 0x1274254874d0f92 0x115436f46ad8bfa 0x1d34409c2810dbf 0x29b652386e11297) (w 0x266604784451331 0x22543e483f10071 0x252c3cd824100e6 0x1b8439f869303f6))) (q (q (w 0x1b7a01cc7430dd6 0x29b401c86e104be 0xe63a687430dd6 0x1e6c03982610481) (w 0x1a64222842d148e 0xe424e84a90f92 0x1a4c0fd87c70e9a 0x4b435687d10e7e)) (q (w 0xfc420e40398c36 0xc8c01c87d4825b 0xe63b480b7006a 0xc8e4d4899b09cd) (w 0x2afa34cc3fb0839 0x14c42f446ad84da 0x1d3422682811297 0x266e3568aab148e)))))) (q (q (q (q (q (w 0x1f2454c86ad0e99 0x127425488c5148e 0x2dc01a86271336 0x24fa01ac0390bda) (w 0x12a448f46ad84da 0x2b1c20380e9093a 0x1bac356874d0c62 0x1cdc36386871162)) (q (w 0x291c4d487330e5a 0x7ec17182e10f8e 0x2dc01a88c50572 0xd63e687690072) (w 0x1f5a019c0330105 0xe8c2d94039806a 0xe43c140b787ba 0xc441d383308073))) (q (q (w 0x25bc0528a4c81d3 0xe9e36386d30dd6 0xaee15d85750be1 0x17ca0bac21102e9) (w 0x15cc2f742bd857a 0x212215ec2bd0c92 0xfdc00144078876 0x12d434288b70cfe)) (q (w 0x25243b84003895e 0x13b22b9c4af0f96 0x1a142b987c9138e 0x1f4c2e9871f116e) (w 0x13b6136849d03f6 0x1f2a2b9c9c70f91 0x139425780030ee2 0x1c74485871f0007)))) (q (q (q (w 0x2a5c3e445758ba6 0x1c7c3428a650aea 0x1d3413785d308a2 0x15d624e8a470fa6) (w 0x13b42ba86b70bfd 0x16cc1d1835a89db 0xd621edca7107b6 0x1f4a1acc909077a)) (q (w 0xf6a1decaa711da 0x17fc3e2800f06b2 0x1ac44588a6110e2 0x1c9438e8685122e) (w 0x2a9c3e985d30e3e 0x10fc54b43598fa2 0x291c3a680030f92 0xc842044003893a))) (q (q (w 0x298400185fe87b7 0x1c74342890b1162 0xd643e985d30e3e 0x2a3a001caa7077a) (w 0xef21acc3270ade 0xe43ea8aa709da 0x10fe192885e877b 0x16ca170c2e10bfd)) (q (w 0x21a431b44ed922e 0x14c1ac88890aeb 0x298433f82270c96 0x1f52318c15703f6) (w 0xe01c83bd0006 0x17f21dec5070c99 0x1ade42f86ad91fa 0x1dc626384c3005d))))) (q (q (q (q (w 0x1da2424c6bb07c1 0x22ec20640038006 0x24fe0ab89b6923f 0xacc02c8a370f8d) (w 0x1a1c49f89d5044e 0x9b42fe873f0de6 0x1f440ab861d03f6 0x26de24680e49337)) (q (w 0x24fc4ea87cf0566 0x1cfc13086f30d0e 0x266c5348a490f36 0x1f4430e829102ae) (w 0xc2403b83fc9337 0x89c4388a610642 0x1a1c326840d0152 0x9b40fd86c70cca))) (q (q (w 0x199600783f100b2 0x1f14332873f0bf9 0x113c3a687c70f92 0x266c2298447087a) (w 0x199600180390faa 0x226a438c30f0661 0x1f2a4cdc417090a 0x270c3cd4a37895e)) (q (w 0x20c1708a690e7e 0x2104563805900a6 0x55c31882270cbe 0x121c3e383f303f6) (w 0x18743e584b10966 0xe0c2334083946e 0xd6431980010192 0x1acc24387c707e6)))) (q (q (q (w 0x12cc4208157127e 0x22c417087cb0962 0x1a2434188690d4a 0x187423b82650106) (w 0x28dc3e440018fa2 0x421e84770107 0xc01c86650faa 0xe32086548003)) (q (w 0x1182000c0010ed1 0x1b5a132c72d0d4a 0x14444443598cd2 0x24241cf8ac70c96) (w 0x146c54782290b66 0x1bcc34389171162 0x1ccc39a872d03ce 0x55c2b685f1140e))) (q (q (w 0x23143e882b903f6 0xcf44da40018002 0x79e000876880a3 0x118a114c03d00d5) (w 0x9fc0c8433d87e6 0x73c121438382e6 0x43c42041cf8482 0x18c6288800c8967)) (q (w 0x46404c46338a1e 0x89445d840a8cab 0x952332c2b90cbf 0x7f436a466984f6) (w 0xafc2bc46898a16 0x15e60a88850857f 0x214628581fd0c99 0xaa245dc5750a31))))))))) (q (q (q (q (q (q (q (q (w 0x171411148c585de 0x26d637986870a36 0x15d62838575127d 0x289a4e1c8e70e0d) (w 0x281e46e82af03b2 0x22b62d988ad0ba5 0x289e15581bd0561 0x108a530c6d50d21)) (q (w 0xfcc4a344a7894e 0xb3c168889094cb 0xb4401248918bf2 0x19c1194a69859e) (w 0x25b2537c28714db 0x46c17c4a7182b2 0x25f442e89469527 0x1cb254cc3f110bb))) (q (q (w 0xc7c4294aa78e1e 0x15042f44aab864e 0x2f408981309563 0x1ccc2f84ab58182) (w 0x1c5638a8224957f 0x179a054c3590151 0x2b1622283598512 0x223c11385c3123d)) (q (w 0x89a48fc157064a 0x18b24c6c157131a 0x4c2284c5090a16 0x4741564ac9811a) (w 0x145c2044acb8246 0x23442f788b70daa 0x2b3617285fe8a2f 0x142397c2b90e5d)))) (q (q (q (w 0x110c2164051896a 0x28861718a20959f 0x1732568c70f0e39 0x13543064ad38a0a) (w 0x7434f82c295ab 0xb6406182aa8587 0x1a7e251860108c6 0xb9c120810d0c01)) (q (w 0xb9e02c898c821b 0xfcc4a484af0d9d 0x16436589488d9f 0x252629f828a8d97) (w 0x17a24c6c49f12f9 0x44c0504ad78a72 0xff60a983fc8227 0x2e256cc1e10601))) (q (q (w 0xfcc20549f193e2 0x23c630d88f095b7 0x293256ec2c9046d 0x16ec3064a4d80f6) (w 0x41c08486008b77 0x42629c8382820f 0xe0e1fc849f083d 0x180256fc6110c19)) (q (w 0x12bc20f4ae1895e 0x247c2e2888e95c7 0xfe4571488f82ae 0x2b8e04b825c923f) (w 0x1072572c4d10859 0x223a573c3f9093e 0x17f2447c3251182 0x46404d48c1895e))))) (q (q (q (q (w 0x223e02c888e95d3 0x113c4ef4aeb87e2 0x14f422785e293bf 0x5440fe822695db) (w 0x5540a7885295df 0xc9c18f8578829f 0x8dc142815e82ab 0xee425945798466)) (q (w 0x2bc607a80da8967 0x2e2579c1c303e5 0x2b442e84af58896 0x1c9257bc50715a3) (w 0xec41984af989da 0x40407a82ac95f7 0xc16182869895fb 0x217a34cc369065d))) (q (q (w 0x26257fc5d310e6 0x2c064e388a70242 0x13a41ea80eb0ca1 0x256a075ca9509ce) (w 0xb2c2fc43d58aee 0x256e24689f711ca 0x92581c20914d9 0x1d0a582c3b30202)) (q (w 0xa1c00a4b078cee 0x14e445a4b09850a 0x2c3610b800c9617 0xb1c0124b0f842a) (w 0x2403642c7858a 0x106a197c0ff065e 0x15842a2441b8b8e 0x283e1648a0e9623)))) (q (q (q (w 0x14fc589c27f0bc9 0x2c5e103879a962b 0x14ba58cc2090b99 0x1142e64b1b82ce) (w 0x5060a0817c963b 0x2c7e36a869110cd 0xcc257dc31315f5 0x270c28c4b218626)) (q (w 0x270e1ef83250b66 0x1c2591c3130669 0x20fa038c4550892 0x15b449e483f8ac6) (w 0x2c9e2b3851a964b 0x1472594c0d7055d 0x27aa595c5d110e6 0x2482596c235007a))) (q (q (w 0x1644b44b2f8ac2 0x2cce1dc85b29663 0x22e259ac07311ad 0xa042f44b3787e2) (w 0x2cee31d86d09673 0x192259ec0410b99 0x81c33445718ae2 0xfc459d841c8cd3)) (q (w 0x11344a54b3b8952 0x2d06004806a967f 0x2482386c1f90e19 0x141c5974b438296) (w 0x2d1636a86d0965f 0x90a5a3c3251649 0x1a040f44b4983f2 0x112c0338a2a83d3)))))) (q (q (q (q (q (w 0x19c11b46818506 0x2d2e09d815e9457 0x25f25a6c3f113a1 0x50c0be441b8836) (w 0x20ee1a9883a969f 0x2d4603382830469 0x2d4e02c82630449 0x12ca5aac2b90e29)) (q (w 0xe9c39b44b38c96 0x1c03543a78e66 0x23c13c82588c97 0xbbc12a4b57840e) (w 0x4e42974b59841e 0x2d6e25184e68273 0xba574c04315d1 0xf041bb4b5d8b5a))) (q (q (w 0x10c32a43c186e6 0x231610788c48cab 0x29e2186c30d14fd 0x141c588430b8616) (w 0xd62fd803494f3 0x19920f3c21b03cd 0x17ec000466583f6 0x19761fc865c8003)) (q (w 0x125a085c03b0215 0x1c62249c4930042 0x15ac53844978426 0xd610d80348ad7) (w 0x19920f3c5fb03cd 0x9b4173466587e6 0x60bf800085cf 0x277238cc1df005d)))) (q (q (q (w 0x47c44249dd85ee 0xdd41d5833494e3 0x3f416b4a7f86e6 0x5be0b7825481fb) (w 0x11c407a83af0935 0xe941f74b11926a 0xeb424d43a5877e 0xefe1d2847101ea)) (q (w 0x2d7e2f7856d0fa1 0x3625b0ca710c19 0x15b43de4b638086 0x2d9e00f849a96cb) (w 0x2da623880f501b1 0x1d925b5c11f05f1 0x55c3b3472b8e56 0x2a9e55385ee96db))) (q (q (w 0xea41c94b6f87e2 0x1e04100877e96e3 0x14f4227836c96e7 0x28fe2838a3e96eb) (w 0x250a5bbc5af005d 0x1cf4301499f933e 0x10f42154b798daa 0x2df6283893c96f7)) (q (w 0x2dfe06989ff0019 0x2e0659285c313a1 0x8041234b83864a 0x80434a424785be) (w 0x47c02442df85be 0x2e162cf802e8d2b 0x11625c3c0930019 0x80457b44598026))))) (q (q (q (q (w 0x2e2e1a3842a9713 0x9725b1c11916c5 0x14ec44f4b8d812a 0x172c0908292913f) (w 0x2e4653480e4971f 0x1c0a5c9c4810906 0x1c44c827b007a 0x12240124b958426)) (q (w 0x77c0be4b97890a 0x2e6e2e58b998a5e 0x262514c1231451 0x3d45b14b9d807a) (w 0x2e8623888ab173f 0x29c612c8a710a5d 0xdc41b684550029 0x71c11c4ba38a6e))) (q (q (w 0x18844714ba58392 0x140c1d683ec91c7 0x17e40e3823687db 0x143c0064ba794d2) (w 0x2c9e2838b269753 0x925d5c439082d 0x2bc25d6c47f08f6 0x2bc615782a90236)) (q (w 0xba161c1b90585 0xba2ccc5970b32 0x68c1544baf87a2 0x36c012811b0596) (w 0x254c2b3887a9763 0x187c4ad487b8a0e 0x8c4146823692b7 0x2ece16589f8851b)))) (q (q (q (w 0x925dac1790601 0x36a166c2cd0596 0xaf25dbc2af0236 0x14ba15dc2bb0c9e) (w 0x2a2c4ba405f80be 0x123c53442bd864a 0x27b25dcc5f91517 0x2ee24f6c4490a7a)) (q (w 0x1e6a32bc9310cae 0x17a2135c74d04d6 0x2eee2a0844904fe 0x525dec4370855) (w 0x175a5dfc28104fe 0x5cc12c4bc187e6 0x50c09e818e84b3 0x2f0e4f18432827b))) (q (q (w 0x57a5e2c5ad16ed 0x27ae4f5806d003e 0x2f1e103827702dd 0x64c0c881c103e5) (w 0x2f2607f806c83e7 0x5ec5e5caad0865 0x81c13b8a04979b 0x25c2968432979f)) (q (w 0x16745c24bd189b2 0x2f5604a843297a7 0x2f5e1e8812310f1 0xba5ecc0950c65) (w 0xd445edc2eb05da 0x2b8e17b8ae297bb 0x325efc0971789 0x19943ea4be1869e))))))) (q (q (q (q (q (q (w 0x96a332c0590f5e 0xd1441b4be38116 0x1c8c0354be58a76 0xbdc0174be7882e) (w 0x2fae21a8b8a97d3 0x2fb62d689dd0c19 0x2f7c4ff8be11785 0x2e325e1c6070b5e)) (q (w 0x2fbe5ea82130a5a 0x2fbc17a82f71559 0x2f0c5f64bd597aa 0x13645bb4bc397aa) (w 0x2f0e5e184d709b3 0x84c017817b1719 0x28a40de81ae97ab 0x2fb608e820f0562))) (q (q (w 0x271a32bc6110cad 0x24d41b84bef93c6 0x2eae0338baa86e3 0x29a45f8c15d0471) (w 0x2eac03383af13f2 0x2fd6102870e97e7 0x25e420483f30ff5 0x1b44348841a97ef)) (q (w 0x2b761048adc8837 0x2fe616785870bf1 0x15845fdc5071175 0x46402180a097fb) (w 0x1d74386880297ff 0x1a4438f85d10f52 0x1ea628885cc8ebb 0x3006400885f0ffd)))) (q (q (q (w 0x300e40a8aff1031 0x20a441886b71045 0x30162838b2a8d6f 0x1c942e885ff105d) (w 0x301e37788691162 0x141c30088fd0a31 0x206247ec82b103e 0x23f2604c8030952)) (q (w 0x20ac40088170952 0x208441f87f491fb 0x302e4bc87f8907f 0x201a41fc83f104d) (w 0x8542e64c0b9816 0x20042548816981b 0x12a440d4c0f9056 0x8c2608c831100a))) (q (q (w 0x22e43fc4c13850a 0x21cc5204c15905e 0x21ce41788310ba2 0x305e1b4835f0855) (w 0x30663da83f10f65 0x306e3f983f11001 0x2f405f80f700dd 0x307642f8822817f)) (q (w 0x20a260fca3b0a31 0x30764738c1f183a 0xac60fc02d05fd 0x308e100879a9843) (w 0x1f4a612c0010f25 0x9ac2e94c278ba2 0x20a2615c7d31853 0x30b651d88230ac2))))) (q (q (q (q (w 0x522617c2f3005d 0x3c4744c318352 0x93c31385e691d3 0x30d610a87a89867) (w 0xcce1af830f0665 0xb56010802305a9 0xd7e1b383ab066d 0x138a1b3ca411061)) (q (w 0xa40168c33084e 0x290651d85f0884f 0x20b440183f1107d 0x307438f483f8fea) (w 0xfc42ba4c1d8ba2 0x209442f882a9867 0x20844a1882c986f 0x1cf431e88d10ba2))) (q (q (w 0x30e643986010e7e 0x141c5a34c3b893a 0x20943f488311056 0x20cc3e94b478ff2) (w 0x30fe15185cc987b 0x8ca620c0d70019 0x2bfc3de4c438506 0x309a622c7bb0f7e)) (q (w 0xc3c1a94c278e4a 0x1e4457f878e988f 0x32397ca3b0e5e 0x18c0064c49812a) (w 0x2db65b687809897 0x3211ac2070469 0xc6c61c4c4d8622 0x30e2627c2d91873)))) (q (q (q (w 0x25f43a54c39893a 0x1e52628cc190f6a 0x1f04418877b0002 0x20bc61287788003) (w 0x111432a47798f7e 0x323dfc4330856 0xb1c11b4c258656 0x3d408d80d898a7)) (q (w 0x3154305847098ab 0x30b449e4c578012 0x201459b882c927b 0x31542384c598fee) (w 0x249462ec00918b7 0x80445d4c5f926a 0x317c29b8c3a9177 0x24d416c831b18ae))) (q (q (w 0x315e1d78337124a 0x17443fa89791005 0x21a432087251007 0x29a44dc46f78dee) (w 0x182426989dd0bf2 0x10ba304c00b0012 0x138c17d85cd04a6 0xbfc0918477005a)) (q (w 0xbea304c6090246 0x307c271425384a6 0x315c3048470983f 0xcdc004836918aa) (w 0x24d419989251646 0x2c944134333875e 0x1b6c2e64609905a 0x46c4ed847098ab)))))) (q (q (q (q (q (w 0x31860178c578056 0x318e46885f30fa9 0x1822632c5d10e3e 0x16b46304c1d983a) (w 0x11c2630c60b03c2 0xcc2633c43116c6 0xbfa62ec0e918ba 0x31a60f08c6118ae)) (q (w 0xd9a635c62711dd 0x1cb437988b10c02 0x30b435b85ef0e66 0xccc23e8c4e98db) (w 0x313e634849d18c2 0x14f459082530b99 0x104c627842f18c2 0x94e1d7889b0666))) (q (q (w 0xbc129842705f5 0xebc44d84cd085e 0xccc23e841308e6 0x313c634812318c2) (w 0x31846348123183e 0x319a129c33308e6 0xcdc074847f0826 0xda421540e9875e)) (q (w 0x3a61d7889b01d2 0xcce09184cd10f1 0xebc62e40e981d2 0x21e62d4802e884f) (w 0x3260fc2f705ea 0xae43c14c4f8092 0x23443ae879298bb 0x1ebc62e85f318ca)))) (q (q (q (w 0x137c006475d8faa 0x155c3ae87938e36 0x45408d80b908e2 0xb640f082f916d6) (w 0x1c6c006455788fa 0x307c29b85568ebb 0x10541b5836901d2 0x94c2138c5f0656)) (q (w 0x34109804881d3 0x155e25c811f0236 0x155c5b5c1e105fd 0x318625489a08aaf) (w 0xcac074855705f5 0x94c2138c5f082a 0x134c4ee82f881d3 0x78409182ff0246))) (q (q (w 0x9e411a40e981d2 0x1ecc60c88b884a7 0x1d2a17dc7790072 0x3217fc7b500f6) (w 0x9dc11a44278416 0x3fc08082368aaf 0x82c106800c9173 0x1fdc1f8880498bf)) (q (w 0x319e23c802498cb 0x316e004838f18b5 0x72a34cc4130d31 0x314a14ec2a1053a) (w 0x133c2154c538412 0x7d414e85cc98d3 0x1484299853b05e2 0xa3c5ff8af483eb))))) (q (q (q (q (w 0x8240ae8233055e 0x58214ec1bb038a 0xa7429d8521181a 0xcc41b58c6903ea) (w 0x105434c83af1136 0xbcc09882ef175a 0x249423980e908fe 0x1eac386875e83eb)) (q (w 0xaba14ec8050f2a 0x314c0dd815b1882 0x10aa1b5c209058e 0x10c2290c2ed1572) (w 0x1484180811f0246 0xebc29983308a43 0x14142868c1c95eb 0x31be107831b0b9a))) (q (q (w 0x148424e85a718d9 0x199a290c2d9138e 0x23f461e8c030952 0x21cc6168c6d183a) (w 0x300e58785cc91fb 0x148447e8c718a1a 0xb6418d889b0662 0x11f457a8c6f06d6)) (q (w 0x2eb40fa869908e6 0xebc0748925082a 0xdae0918c5683eb 0xba290c53b0661) (w 0x1a6617882f30b42 0xcda47ec2d91875 0x315e1d78c3b8a66 0x11c2637c1a70ab9)))) (q (q (q (w 0x1a6461c8c3f987e 0xc4c18880e905b2 0x31bc0fa8c5708fa 0xc440748c57175a) (w 0x218a34cc1f50626 0x1822431c8fd05e2 0x30fa304c8210a0e 0xc4c188831b10c6)) (q (w 0x218e07481f506d6 0x10aa47ec2f116b9 0x217c4134c398666 0x1bdc6008b371042) (w 0x1fcc42f87f0987f 0x31a437bc6f7187e 0x11dc31485f8987f 0x218c61f885b0596))) (q (q (w 0x7d418780e90636 0xebc19b83690d32 0x11c40918bae90c7 0xc442ae81e1054a) (w 0x17bc40d4baf8626 0x300438f84a911a2 0x21cc3048c070ba2 0x30b447e8c3918da)) (q (w 0x218c239841308fa 0xc3c16c831b0d32 0x3a40fa8baf06d6 0x7640e981ca83eb) (w 0x7d429b83308d33 0xa8c23841f5875e 0x23f655c8bbc90c7 0x218a55cc537066d)))))))) (q (q (q (q (q (q (q (w 0x78401785cd07a2 0x2ebc1b583130622 0x1f42074c0e903ea 0x250c3e741f58dc2) (w 0x2ebe62e895290c7 0x2492600c4731249 0x55c3ca4c0788fa 0x30fe43187d49873)) (q (w 0x174438f8c5791a2 0x31b61d7833098d3 0x1472639cc690fa5 0x20f44a14c758a0e) (w 0xd9e412883106ce 0x30438881130179 0x222e4458b728227 0x2dce3e489630f99))) (q (q (w 0xf40064c778fae 0x1eba63dc42f18f3 0x2bfc4114c7d8072 0x2964622872f1052) (w 0x11c4023800d0416 0x16bc2d6886513b6 0x307428285cd0db6 0x1cbe57a831b0c12)) (q (w 0x1ea252cc3cb13b5 0x141438d4c458416 0x31fe6228c1d001a 0x1eec3de85071649) (w 0x300463f80390002 0x1cbe57a831b0e5e 0x1cbc290c3af0a41 0x147c13788ae8e5f)))) (q (q (q (w 0x1d9c5b6878116ca 0x9be00080390ef2 0x9bc28fc50d0f25 0x1cbc57a831b0b46) (w 0x1ef44d4879084df 0x9be290826e8e5f 0x32290c1db0ab9 0x30041374767967a)) (q (w 0xa3e147870284df 0x30a23bccc510f31 0x301c13747938e3a 0x1ecc15c878684df) (w 0x22be03d87568f33 0xb6c16e819d1085 0x1d6214dc2990536 0x1f2216dc7ff12fa))) (q (q (w 0x270214dc29b07f6 0x9dc11840f381e6 0x29d43fc42dd840e 0x2706604882e87f7) (w 0x3253ac3fb1829 0x12c11b4af58086 0x1ffc4bc87f0967b 0x1f241f887c696cb)) (q (w 0x28ee51d85ee96db 0x30063fb8b371009 0x1eba603c08b005d 0x30562f98c0998ba) (w 0x1b2512c6171449 0x314611b8231050e 0x1c0a26fc4df1895 0x9ec11a85cd027e))))) (q (q (q (q (w 0x14dc636413f840e 0x79c3c1423584de 0x31b63eb87af04df 0x28f263fc17b04a9) (w 0xb44944c818de6 0x30c6618802e9253 0x1f3a641c2090f51 0x6b41584c858ace)) (q (w 0x32260fc8574990f 0xba3bdcc390ef5 0x8542888c3102ee 0x30c661a800c82ef) (w 0x301451e85670ef5 0x1dee2e8871f11ce 0x34602c2170b99 0x321e10a8c869873))) (q (q (w 0x1732645c2a70ab9 0x2a643ad4147828e 0x1e4440087f30f4e 0x1e6c1348768991b) (w 0x323e526874c84d3 0x32463f98b371001 0x1ab641086ad1479 0x1ab2163c2c70551)) (q (w 0x1ab641088270ac2 0x324e3c381570ed9 0x270a64ac1db035d 0x32662b08c978a0e) (w 0x1f3a64dca3d0f9d 0x321464d477b8ef6 0x174438f88e70faa 0x21a451e4c9b8636)))) (q (q (q (w 0x20b44108567184e 0x2582416c31b1936 0x141c41148698a0e 0x1fc4575875892c3) (w 0x1f843ba87ff0f1e 0x28f4547877495d7 0x2a3c51e878e951f 0x30b439f8a8f8de6)) (q (w 0x2a3e5478732984f 0x1f9c3fb8c971035 0x309c2fe481b9046 0x326e260802e992f) (w 0xf442d844bd897a 0x327e26888fc993b 0x328626684d1005d 0x20a2651c6fd1101))) (q (q (w 0xac240dcc2d1036 0x289a652c2150346 0x2eb4586cca5161a 0x8d41d7833508da) (w 0x17f4417433581d2 0x1cb431e88b10ba2 0x329e3ea8c150e66 0x20643f286a9104d)) (q (w 0x97c52488ed0e86 0x329c10382390fae 0x6f40dd859311f6 0x10545d6847d034e) (w 0x12f442b849d0656 0x14841e8802f09aa 0x12f619a846b0626 0x1cfc363863d1005)))))) (q (q (q (q (q (w 0x135424e8a750bfa 0xbec31488908d53 0x12f435442fb8636 0xf442908ca1005e) (w 0xcd4189846b0636 0x1adc49c86ac866b 0x20b225ecc2d10e6 0x218a354c33508fa)) (q (w 0x200e39e86b791a2 0x1aa461d48738bfa 0x26c45b24891875e 0x174438f88b711a2) (w 0x20fe41f8c011922 0x1bda43bc2cb10ed 0x1aa444883350636 0x134c26a8b768d53))) (q (q (w 0x1ab6356882e89a7 0x239c45885fd186d 0x12742e8871f0e3a 0x224424e831b0d5a) (w 0xcd619a86a9099e 0x2c3411a46a98a62 0xebc2398ab88d5b 0x3a4356482f866a)) (q (w 0x261c414489188da 0x1bac3e68b5f0fce 0x31dc39e874311a2 0xcac354849d0fcf) (w 0x2ae44178bad1122 0x2ae2414c335075e 0xcd41d7882908fa 0x25e41f880029053)))) (q (q (q (w 0x20a62698828905f 0x2641438c9706cd 0x14e431385e70496 0x10bc00485cd0a42) (w 0x226c1988b21193e 0x11ac24e83af0636 0x134426784bb0d52 0x11f420983351052)) (q (w 0x92c19586ac8497 0x92e23680e9175a 0x92c354c3af066d 0x1ab643b885a8497) (w 0x92e19a85370495 0x31320dec1bd0ab9 0x11c46528a27042e 0x174435b871e866b))) (q (q (w 0x8240dd82c68d6f 0x234460a42c798a6 0x208459b87f09053 0xf7c3ec48218ffe) (w 0x291c3eb48918fde 0x1f1c41787c8948f 0x29d66408732905f 0x31bc4108c2d16f9)) (q (w 0x2c4462c8479004a 0xcdc1b485330856 0x92c18d89351646 0x1f4a410c3af1136) (w 0xc6c2c985350ef6 0x3a45d68415058e 0x208a163c821075e 0x12f46078bfd0e42))))) (q (q (q (q (w 0x30742e285c30c12 0xc4c31844bd98de 0x11c406b82c7097a 0x10ac2398bad0636) (w 0x92c1d7889b0826 0x11bc19a42c79042 0x3a44108bad058e 0x188c28142c78496)) (q (w 0xd7c19b8b1106d2 0x20644e0898686bf 0x1bac2e887e5104e 0x31dc39f87430c7a) (w 0x164c1af84730656 0x36408888c7105a 0xc4423880f516c6 0x226c16382350012))) (q (q (w 0x1bda163c24b075e 0x31bc1b485330856 0x226c49a8b23066e 0x216c12583af0636) (w 0xbea1afc2c708fa 0x2d8c00480d9118e 0x120c125831108e2 0x11dc1af8235061e)) (q (w 0xebc19b853b0a66 0x11c206cc2c708fa 0x20fa11ac02f01aa 0x11cc31542c78636) (w 0x16bc11a8ba1058e 0x16b4293860d0b76 0x92c06c85a314b2 0x305c37b42c781d2)))) (q (q (q (w 0x16ec163847d066e 0x3a418d80d90b46 0x31da06cc24b075e 0x1f9c6078c110c8a) (w 0x2ef4239847d0a62 0xebc55c824b1136 0x1f3a074c0d90a6e 0x1f5449e824b8a0e)) (q (w 0x14c418d80e90b46 0xebc06c8ab908fa 0x3a60e282d681b3 0xba163c02316cd) (w 0x289c5d642fb8712 0xda623d8c5286bf 0x287a25ec47518cd 0xd04006450383c2))) (q (q (w 0x4041d4849a8683 0xaac2388bad097a 0x17fa29ac0d7144e 0x85c59445bb9226) (w 0xa8c1c484708c13 0x188e18c800c8713 0x13b20d6c1ad0019 0x21c00644ed87be)) (q (w 0x18ae50087ae810f 0x207c40a8a8d0b65 0x1dee0ab8b268e43 0x1b623f2c1bb1695) (w 0x85c29a46d98a26 0x13440d5802e8fcf 0x85c29a838d0562 0x5740e541ab81ae))))))) (q (q (q (q (q (q (w 0xe3616281ef034e 0x85c29a8695005d 0xe362bf838c8a6b 0xafa2bfc1f90109) (w 0x10322b5c56b107a 0x170c1ed42218442 0x12a43ef43d587aa 0x7ec3c6440d8fb6)) (q (w 0x1c03646958f72 0x1a144ca86d49033 0xfc43cf482191ce 0x20f60d082a8905b) (w 0x1c3a41fc04b12dd 0x764155491383f6 0x2a845fa862c83b3 0x26562f787d4927b))) (q (q (w 0x8ca4e0ca0d18bd 0x2eb207bc0f701f2 0x2a2454340f9974a 0x120416685f8941b) (w 0x7a60f486be943f 0x213235fc3f11419 0x14c0aa4a0d8906 0x2966030800c82ab)) (q (w 0x17c2543c0890019 0x2a363d78a8998ba 0xd7a14cc2010531 0xea42384aa188da) (w 0x1cbe481872e961b 0x2d7a49ccc2d1271 0x2cde38f8b2991a2 0x2c344b54b4b8ba2)))) (q (q (q (w 0x72411b496b8086 0xf3c1e5862296cb 0x1dfc4a387488c47 0x2cbc3e84b678f3e) (w 0x1f3c53c87d096fb 0x1d325fac71f0dfa 0x30063e387831312 0x55260bc6fb0e09)) (q (w 0x2e7c238415580b6 0x21f643e87ce973f 0x245260ec0090131 0x114c32c4c3788a6) (w 0xa1c22681128cb3 0xc9445d411380ce 0x7040e182369877 0x319e19287e898b3))) (q (q (w 0x31e43814c778ff2 0x16461d985909903 0x114c05d85010bcd 0x1fcc19287e28177) (w 0x2cd616c8b349923 0x216a64bc04100d9 0x8c264fc61b17f2 0x2e960e38ba5192e)) (q (w 0x1fa43be83fb0de9 0xc20446f58f2e 0x1f6c20686be992f 0x15843c74ca58f62) (w 0x32a61f887c8994f 0x29e3e280a70e99 0x32b63998cab8d8e 0x17a2657c86d0465))))) (q (q (q (q (w 0x32ce2228cb18512 0x1b601f80f100d9 0x20c44028c110d7d 0x1ebc5d787ce81e3) (w 0x2ebe131874c8d7f 0x223a65ac6210bc9 0xf4c1b6488f84da 0x9ec2f24cb78672)) (q (w 0x2dec30b8b609973 0x17925b0c43d085a 0x1841194cbb8512 0x32fe14485ea997b) (w 0x17aa59cc4531671 0x32fa660c453050e 0x212c3d14cbf88a6 0x275c0ce83809987))) (q (q (w 0x285c3f546b38d66 0x170451783ea942f 0x270e2b089c287d7 0x1d6c3f182e70eed) (w 0x11142f442e78f22 0x1f3c4e187c4998b 0x2aec3e649c38f9a 0xa1c63e4abb80f6)) (q (w 0x7245824cc78512 0x3ce14f80f2960b 0x2d82197c415065d 0x5ec5564b618976) (w 0xfa61f48b74955b 0x2e825aac1fb16a9 0x2c5cd4b75899e 0x281e1048a069737)))) (q (q (q (w 0x2fb25d0c023174d 0x2ec406f4ba78052 0xaf61f882bc81bf 0xa6a29ac0d70a69) (w 0x2fe44fb429b8b8e 0x84c5c6461f8c3e 0x2e361418bf28427 0xd25d3c123174d)) (q (w 0x1c06f403589ca 0x2ec602d840a81bf 0x2fb6004800b0431 0x2fce30d853f1975) (w 0x2c4a5fcc94f0f35 0x115c2f34b138a82 0x48408b8a189977 0x4c2a08a5109c6))) (q (q (w 0x308c326411788aa 0x32a62f78ca90e66 0x332614285410bc9 0x6b253ec20114f9) (w 0x2c0d741ad871e 0x3fc29a81ad0726 0x28cc163849b055e 0xa406a84710752)) (q (w 0x290c0fc8aa6835b 0x332e1fd88310f5a 0x14f622a853d0bd1 0x122111c1550445) (w 0x85c5148a2701fa 0xb3447285f8999b 0x333e30d84810906 0x8d22c8c2c70b21)))))) (q (q (q (q (q (w 0x15046584cd1871e 0x13a2669c4551963 0x2b54017412b8256 0x1354179860c95ab) (w 0x335606782b089ab 0x192400881530309 0x289c0d740118c8e 0x191e23782ac830b)) (q (w 0x1f940af81c50c11 0x336664287d499af 0x31ba001c003128d 0x283450f46478c8e) (w 0x287e1d88336941b 0x110466dc5410bc5 0x329e653879099bb 0x5ba4e1c9c30fa1))) (q (q (w 0x29fa0b7c20f05d6 0x11c2189c3730626 0x6bc1564a7f96e2 0x1f7c21f881496e3) (w 0x22c452447df902e 0x33862a08cb299bf 0x338e3cd8a770f5d 0xfba672c2871989)) (q (w 0xdce1ba83730756 0x10821d5c61b1629 0x2645084421842a 0x25c0174a11801a) (w 0x33a6044842e99cf 0x7c62e081d503e1 0x1cf20ecc1d9055d 0x32ca414ca491052)))) (q (q (q (w 0xc5c4dc4ceb8a7e 0x1cf24dcc0090016 0x29243eb4ced98ae 0x33c62208ab099df) (w 0x33424c4c2631311 0x32679c0290056 0x33cc06a87e7190e 0x2d4e0fc8b5299eb)) (q (w 0x2832416c82d0f41 0x13ec2e04a0d8c3a 0x33e603d874c99ef 0x3267dc1c702c5) (w 0x1f946284cfd8a6a 0x237415480cf01ae 0x335407440cf8412 0x23fe10b88fe81d3))) (q (q (w 0x323e3e48c8f0f35 0x32fa0b7c27f02dd 0x14ba65fc6210a7e 0x27340a04cd5879e) (w 0x14ba0a0c481059a 0x21344d54cff8e32 0x1f3c28389c29357 0x16c2680c7c71387)) (q (w 0x216c237c46f10ee 0x344d58d0090ef 0x120c2e68215042e 0x18cc24089ae9a07) (w 0x340e6818d058a1a 0x191a683c27f1469 0x216c241884d034e 0x8d2323c481059a))))) (q (q (q (q (w 0xd1443b852f02e2 0x14e42e68647161e 0x1f3a43bcd051a06 0x1da43c187d11866) (w 0x1bd2619c7c70f92 0x33c61946f58a0e 0x21dc0fb8481059a 0xc62067c6470b9a)) (q (w 0x11be42d864708de 0x33a43bc9af0c65 0x5c429740cf9a0a 0x77c2d84c338a72) (w 0xd146014d038a5e 0x33d418e4d099a06 0x10345c187c699eb 0x1cb445885fd181e))) (q (q (w 0x30b45a3881b0bde 0x3422206c0cf19ea 0x33c206853719ea 0x33e06787e70c66) (w 0x1f82206c1f90f35 0x85c3114b83954a 0x120419b85cd042a 0xbec58883188c47)) (q (w 0x188c016802b1806 0xbec1a68c3085f7 0xbee06786230fce 0x30c63e785610fa1) (w 0xc6c3e78507105d 0x17340fb82170682 0x33541a4814110fe 0xb417d85370b4a)))) (q (q (q (w 0x2c441a04141819e 0x21fc4928ba28683 0x5043f383410016 0x33c17d8349078a) (w 0x1f9c513885a819f 0x143c288800d01ae 0x1efa067c0cf0b96 0x17344e6821517c2)) (q (w 0x2f8419a846e8283 0x26bc10a8b0f0282 0x216c24086470b9a 0x50428688768283) (w 0x18cc31141418902 0x10ac21984411376 0x1204166814106a2 0x325457e4141819e))) (q (q (w 0x2f8418c83a90936 0xbee60682c7001a 0x1f9c3198b1119ea 0xbea19ac0cf0282) (w 0x2c4431983350b4a 0x33e06781410fce 0x20543ff8b3b1045 0x318441141418fe2)) (q (w 0x211217dc8150ffe 0x28cc1564335869a 0x1c640d780d51632 0xb1c298852f0b3e) (w 0x167c11a4341999e 0x33d40068341062a 0x167461a8ccf0fce 0x33c66787e70c66)))))))))) (q (q (q (q (q (q (w 0xd064d5800c819f 0xd04237c1e10b61 0x30d460285cd0906 0x14d21a0cd05019e) (w 0x3407f821703b2 0x28cc1d4838f0936 0x33fa29acb1908e2 0x35429a4623910a)) (q (w 0x78407f8cfc8a6b 0x11c41d4838f0936 0x215a0f0c341019e 0x35c152800d0b22) (w 0x7861a080cf03c2 0x7860f0846f019d 0x1f5a0d6cb190359 0x6b431142a58bfe))) (q (q (w 0x78410a83410753 0xb1c0b24719819e 0x85458c81ad02ee 0xd0438c853903c2) (w 0x35c58689ae83c3 0x78428686330683 0x17341c4800c83c3 0xe2606781e1180a)) (q (w 0x18ba0d1c1a3055d 0xe2238cc3250a0e 0xf2c2384389981a 0x1444287800d01ae) (w 0x7860f083890f7f 0x126c0d781010c11 0x165c29a86228713 0x258224dcccf0a62)))) (q (q (q (w 0x1cf41f8864d0a2e 0x14d62ff87c90e7e 0x1e5c41285071995 0x231c3e385350b2f) (w 0x7dc10b800d062a 0xb6458c81ad08e2 0x47c17680d50936 0x333c06785310c46)) (q (w 0x6b60f0859d03c2 0x1cf224dc0211461 0xea4067453598c6 0x14c40d68215199e) (w 0x2ed466a43a983c2 0x6b42cf83a90056 0x33e0f08531019e 0xb1c01683850711))) (q (q (w 0x18cc06b834108e2 0x333c06785110a1a 0x33cc61c402d83c2 0x1732067cc35063a) (w 0x5840e580f381e6 0x2c640e881710b12 0x3ca0d6c1a10052 0xa2405d40f38052)) (q (w 0x7463438c008177 0x97c3ea85ef0e66 0x2ffc05d80170326 0x7dc107814b02c2) (w 0x2c6407982a90396 0x30b40ea84bd0342 0x6b401684770b12 0x11c403780290c46))))) (q (q (q (q (w 0xd1423c84bd046a 0xd045f0800d062a 0xb423b8d031632 0x1c0443e406f819e) (w 0xde43ea85f30e6a 0xacc2e6829f08e2 0x2ee0168477019e 0x16c40d086990559)) (q (w 0x58423b8589097a 0x16d2079c5391632 0x1f442f78735122e 0xa9c25e81cb03c6) (w 0x2ec2e687d501e6 0x2c640b08589185a 0x11dc067806f0a72 0x2f845bd406f805a))) (q (q (w 0x33e5938b828177 0xaa2037cc3500dd 0x3ce10a813b08de 0x17fc3e38cab0e7d) (w 0x584450877e82c3 0x27409282d90fae 0x178c65f825f09fe 0x7dc1078b4f0bca)) (q (w 0x167c06a81670b9a 0x2c643108cff0a5e 0xb42c983410176 0xc541f4806f0a62) (w 0x342cf823513b6 0xb403785930682 0x58606a8a7e8177 0x2ec005859f005e)))) (q (q (q (w 0x17a2037c06f0b26 0x2ee2278375030e 0x2a3c2f741ad866e 0xf140d687d5185a) (w 0x341a683190636 0xf2c238847501ae 0x1bc58c85a519aa 0x300a0d6c02d08ee)) (q (w 0x6b42c480d9066a 0x1bc01685a508ee 0x6b61a88b7a805b 0x1f8a016cc350059) (w 0x306c3ad8777111e 0x1bd441241cb8fe6 0x279461341e18ff2 0x72e0e5879083c7))) (q (q (w 0x1e5c3d6870d0ec1 0x16740164235900e 0x1be3df802d80de 0x143c03783410019) (w 0xb6016850d0a22 0x13c42f1406f87a2 0x74439f431d89de 0xc7618e802c83a3)) (q (w 0x20ac412843f0fd1 0x1bcc45885fd0ff2 0x178a1a6c7330e5a 0x26521a8c4f309ee) (w 0x30b4016849d069a 0x76c47f800d068a 0x13043118cff005e 0x326c2d3806f005a)))))) (q (w 0x206a1a6c06f005a 0xe1661683450bde 0x2c3c0c2c1850561 0x1cf446883850713) (w 0x2e9c09185970bfa 0x127401784d101aa 0xe1658c806f005a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76776087785508279439130748),(1,3615944689498932527129),(2,2878016373708952977426),(8,64473561576999749432685049346540142616),(14,220457182003228),(19,220457316237342),(22,9372067507812156735675),(25,10256777031044749778965),(26,756674562896650293),(28,1144037462735388731),(29,1540282755445907475),(40,572004986935435337),(42,93091900048575593386844185),(47,8560307181378185216166),(54,116558635663509),(55,9372067506162419491003),(56,9187455940339495567509),(65,119861129764959),(66,1030031402612367521627907743794),(67,873798943896707223),(82,12986944728734103691285),(83,1531333834669989941),(84,12654718649889257062408),(91,1657386791789502533),(93,616564265563628717797895643303),(95,534854176828936405283429826696),(98,12765570287405265018909),(99,140754200207561),(103,107603031922717144818294820),(108,129758010237125),(111,76472601789873624123146395),(114,1153060608599883932),(116,5111709495288378086621959461093541),(117,871539107576350050454855843870),(119,16980287578),(120,5152356028815065782724168025333813),(121,628946084140154128785189675171),(123,828761849185181853),(124,8744743096367059476628),(126,1135011022027194517),(131,210015244001311),(132,1121496923871936648),(133,4650170895791776491981330816805321861524324379),(134,115463853326510728799469599),(137,616558824954601489610138919048),(139,628948803854389955714897748121),(149,1585320401456832537),(150,1540282755446382662),(155,126034132481866612198375459),(156,1044959371652800675),(158,8560095491302897246344),(159,1121496924677275796),(160,5111746643766348564519088825385030),(163,11946778787),(167,2804202359321729925138),(170,382843905034723349),(176,70730351788226114873680031),(183,1121499123834806441),(186,855785096552505507),(187,927844338582708382),(194,70729171052474814881349786),(209,6936818042713255731354),(213,76170997591842810142089363),(214,1121520017173307599),(222,8707921672961711906989),(229,594275904210652220758072426608),(231,11437233557518980341782),(232,115762469458319495896907812),(236,846779546229661850),(238,1144036913717919911),(240,628944270013581972087409803390),(241,948338241274728119867368865877),(243,1080956278068961333),(244,1517740015546105896),(245,98966449619093),(248,77380144848956864553386152),(249,72544109294885952004866184),(250,1585399023652315230),(265,968378385771577491),(272,102761830983068566870712357),(273,762596756419381989147266138133),(276,810733705035440277),(282,767599599042507517036168462398),(291,11437553315291882373142),(293,1917027),(297,824258248618221716),(300,828762948696875158),(306,1715923141182242890),(308,100066833408057),(309,100065759666233),(311,1080962877890748475),(314,209465488687166),(326,614082641722238621718240624804),(327,614073272288864169763793993876),(329,8228049585029373919379),(332,11584834534455804092442),(333,52176539535157385964735858127182970898),(334,767598994579597709721581092926),(338,25637666878),(349,114852565058357841791139870),(350,3579078225700204445769),(351,208915598319661),(353,4021732515179359797276),(355,138553499222189),(358,139101912670395),(362,138552223965370),(365,846821716927538632809194864695),(366,846777347407683748),(367,12655038424156780027926),(368,210015244214319),(371,594271671789547818253552361522),(381,76170960720872106875519082),(382,1121514519010992287),(383,7896044216645155479575),(386,1540282755446251587),(387,206720266993785),(389,337809559236395026),(390,445897599628140562),(393,70126073332352037504467080),(398,76775977069036483257204923),(401,4612122919273658540085),(407,109964384469141),(409,122610245099711),(410,1017933926202114243),(414,1558297154224300058),(416,8634076146023695605907),(422,345768760524454976382944468568028244041890),(424,1121523865665396945),(428,1153058408301404313),(429,12101424440460393652249),(431,8080633275471568978074),(435,1144052859521712196),(436,8080633273821898768532),(437,1053962722549948575),(440,70125519893996081396629640),(441,594281344819634416248291901576),(448,896368328770778159954463834154),(449,1540284404982276118),(450,23204148725484217724771051165755968128401964122274),(452,70729318639943151242199194),(454,8892389092256921264297),(464,7748821409414953153042148969898012),(466,131956429430987),(467,14056855885013418942489),(469,1139547611097129129),(477,57496048243611211470866455578490322997),(478,231454378967090),(479,76171182081805395611517137),(480,8560262141533687939208),(490,13135613073079688339529),(492,1925278),(493,1531270608053706825),(501,633898146602654643219580125360),(502,633897843965326329546490314912),(507,186922681409555),(509,1144031967324389459),(510,22972025781609006702493714),(513,1153058409375523029),(515,123709958054089),(518,12214247475),(525,1029994525652250587690699112473),(528,15772115107),(529,12617996332615760011289),(531,106664776065170),(543,1603343596932210761),(556,614085967338297850455674658953),(567,1144046262452601023),(585,138553499271380),(587,968378385838825619),(589,138552223965364),(595,103366736637257697078992921),(601,28714976930695593230434332),(604,15772082339),(606,15101288620),(610,1153061707440644286),(617,17114587355),(618,1153061707037761695),(620,140202699579598),(621,1144037465621479638),(623,1058463023441027221),(629,12987016787982039982112),(630,1914091971287982153),(636,636369190498259519748537761928),(641,1058449279075893423),(644,26106159122),(651,1878069769795158066),(655,15772172469),(656,1062978719843958959),(666,25704759356),(670,1121528811856789657),(676,13355951674954057596970),(678,12617964804669589348377),(683,824258248953856148),(684,8670992136225057816730),(690,1657386792460591177),(692,6198790602642570936341),(693,68726657818669),(696,1747458785142210588),(697,122060086517846),(698,4169446090902021226537),(700,75262569062031781549850772),(702,132507057873052),(703,1030031402612367521627907743797),(709,3121521),(711,130307833209004),(712,1135039063399334100),(715,628949710917649014663536869502),(716,16175161502),(733,69827377856574),(740,124258572878019),(743,767561210961707746907247755289),(747,544982289659396116),(783,139104395993269),(785,1044959372189884574),(786,136904097587401),(789,210019204644991),(790,213859441066002),(791,3984938119419493122068),(792,15235301522),(793,1859730),(794,218257487577106),(795,233103042428978),(796,224855362748446),(797,27985420396),(798,3449209),(799,202866405654608),(800,3514709),(801,3547445),(802,25703719025),(803,9335110971468977520827),(804,213310356422684),(805,810737553594581141),(806,231453774987314),(807,213860246470686),(808,2878034374362090684444),(809,217708537167902),(810,100065961246871),(811,1148557009375371445),(812,1153058408905498777),(814,567647814427716996337675647043353148882962),(815,25692699203085725853958164),(817,3350807),(818,76169189234391357053116441),(819,128657222557782),(820,1121500773102297254),(821,155585995964444),(823,3514711),(824,9371954918371161071774),(825,1765429197884588056),(826,2804103275731411501080),(827,3514715),(828,3252519),(829,3481897),(830,3219755),(831,11363577187812761837597),(832,7859218298442515480729),(834,3416373),(835,3449141),(836,229253677752355),(838,15975132598552018321428),(839,3383607),(841,3449143),(842,1008908583192756275),(843,3547447),(845,3383611),(846,3416379),(847,7748737179928536990979777939333202),(849,8892375596852141539496),(850,3383643),(852,14228717765),(854,9335038894081582686362),(855,3449161),(856,3481929),(857,65305667790159304571541712855443718203),(858,1153058408100192409),(859,15704498297),(863,1711496513744961661),(864,3416411),(866,66526158405705),(867,3449173),(869,26297272793357482698620953),(871,38386752472045791952150553),(873,3449175),(874,229254751731762),(876,1058466322244468931),(877,13020618931),(879,136902688047257),(880,1585377027581288542),(884,3023201),(885,3514721),(886,136903493492920),(888,544994935116857380),(889,3449189),(891,9150666053127730004036),(893,3383659),(894,3416427),(897,6789217068525479542932),(901,4685981960860257149001),(903,227055728476210),(904,959367887847751827),(905,11363757331797856657449),(906,37782916629923850497703956),(907,4612194957624632320041),(908,3984978651816139497492),(909,15168086163),(912,111230030895666736187408490),(913,118761551593629),(916,76170591758970140204040388),(917,762626076966171254961583095862),(919,1711499812279844989),(920,103366442524835),(924,1540300897656692806),(925,1004420374849577106),(942,124257834541218),(947,124257834385557),(952,123710025162926),(956,846815672224806747541147992122),(957,1603350194001715241),(969,226511610380409),(972,7822257255747976593469),(980,1458339),(987,25637666910),(1007,107603253436822848663191637),(1010,11476992165),(1025,25704611965),(1031,99136086609449551277662233),(1033,136902688039065),(1036,954852741670437013),(1037,76171182126842490926989436),(1040,126034132639500296744484900),(1044,6863008549516704981086),(1046,963886880704323638),(1049,100067638714425),(1050,972894630655205529),(1051,1044943977483493545),(1052,972895730301067417),(1053,574472490433358989136674234531),(1054,7010609527555859275949),(1055,186926976655445),(1056,215509513912350),(1057,2877989338365145890834),(1059,1008922878186094661),(1060,14315105791298295660616),(1061,210015244214327),(1062,139104127639708),(1063,15168102547),(1064,231452701007907),(1065,2804202360970796040210),(1066,25692477869176789232009237),(1067,1062978719374139562),(1068,1139541013624758459),(1069,16980336812),(1070,28412966877263663062229017),(1071,195720653922372),(1072,1925298),(1073,25503285373),(1074,140202699612334),(1075,93694961032856553415655449),(1076,563009334230417468),(1077,3984978655114875707442),(1078,186926976639058),(1079,8264952076524132671509),(1080,112163609436357),(1081,128651384299614),(1082,140201558532283),(1084,140203504550046),(1085,68726657876010),(1087,136902486597795),(1088,199019188805674),(1089,17114390686),(1090,13356228766),(1091,1121518367436087446),(1092,26374594578),(1093,102266796671027),(1094,76170997623372957215072426),(1095,3136315827835799674905),(1096,8265096218101628436561),(1097,11363757331797856657444),(1098,136903627710614),(1099,136905372737752),(1100,1121496924677259414),(1101,128106796474565),(1102,968391031363518614),(1103,1017931726775984294),(1104,4685752248689140056102),(1105,3137879),(1106,4685896380921458245694),(1107,118211795820694),(1108,27649843256),(1109,1148538315932745878),(1110,544997684567212088),(1111,8264825944947636494359),(1112,3383679),(1113,25703686200),(1114,1121523865061073065),(1115,3416405),(1116,99517749035165),(1117,3984938117769286082615),(1118,25692699185069677875593241),(1119,2924885),(1120,210015244476503),(1121,100617462030486),(1122,1148521271623344298),(1123,986406529182982294),(1124,15704399981),(1125,1720444883154198590),(1126,1153058408234655928),(1127,1121523864994226360),(1128,3416445),(1129,27717001310),(1130,20737679454),(1131,1121500773102297238),(1132,210564060905520),(1133,1139515171880214682),(1134,855787295844245658),(1135,1121515067961417897),(1136,999917878962102422),(1137,1121528813467656393),(1138,139104396091548),(1139,3416421),(1140,13171335596735547645977),(1141,1013430327178879126),(1142,69827109306424),(1143,1153058408301519029),(1144,139104932995288),(1145,8523817022),(1146,1720444883154165822),(1147,1148521271623344282),(1148,3121493),(1149,15772180658),(1150,75263712913305982071062686),(1151,986392784549527699),(1152,1121523865061089461),(1153,25502392433),(1154,2892117),(1155,1558298803491758106),(1156,210015244394575),(1157,3383639),(1158,1724930340168548422),(1159,28186746988),(1160,3137917),(1161,1860040527677186101),(1162,1153058408301502617),(1163,3481969),(1164,14093884482798926389303),(1165,69827109306430),(1166,3407993),(1167,1540300897656692758),(1168,66527702040612),(1169,1603468390025469988),(1171,72846340938953988660068514),(1172,1144037465621446831),(1173,8560118013149794607240),(1174,819753549076562071),(1175,572025876179804215),(1176,1153060609002741948),(1177,6752323574330410852500),(1178,14228742341),(1179,264946674236744959268122492955),(1180,1135039063197196409),(1181,68727597834347),(1182,124835942883499305475727394),(1183,1603343596931948585),(1184,3137847),(1185,25502392427),(1186,1603340847549161545),(1187,1531270608053510169),(1188,75264524651094624347521176),(1189,136905372663992),(1190,2892123),(1191,29622150960302523693850649),(1192,13624697010),(1193,208915598762044),(1194,828761849185206293),(1195,139104932995256),(1196,195720251088973),(1197,139104395993275),(1198,1657386792527863881),(1199,1121499673590669476),(1200,138554169589859),(1201,210015244525655),(1202,486442641329111076),(1203,119855291048031),(1204,3984938119419493163028),(1205,8634076146023695310995),(1206,195720318378020),(1207,186922815889428),(1208,1153058409375244457),(1209,8560226109437798056007),(1210,1585320401255981136),(1211,12987016787981838770249),(1212,186922815889476),(1213,186923084324937),(1214,12617996332616565317657),(1215,11363446580124630458388),(1216,1017920730653180084),(1217,8006720191787879833747),(1218,1531305792627163204),(1219,1585329197751713865),(1220,93090424304546096995401753),(1221,1121514518675529864),(1222,103366736655276494440292377),(1223,8523817054),(1224,1153058408234393753),(1225,1153060608600088764),(1227,11363464596172608782377),(1228,9187446923243293974664),(1229,8597196167026361032852),(1230,68727597793336),(1231,69827377848414),(1232,69827377856606),(1233,25703718972),(1234,65289853400927223680278664),(1235,68727597834296),(1236,208915598368821),(1238,13135054675108634132578),(1240,208915598811243),(1241,4685896365526550503446),(1242,15532644931812305838116),(1243,1153060608600187068),(1244,914337939223658676),(1246,186922681573396),(1247,8191322749861524390040),(1248,8191327264457543295155),(1249,1080992568463392853),(1250,1891580569482674205),(1251,122060220833993),(1252,28723634270),(1253,23019380830),(1254,15168135351),(1255,68727060922448),(1256,563012081533206601),(1257,12544177830021535309847),(1258,11363464597822077575204),(1259,216059739791394),(1260,3615985224646304251954),(1261,128656686538949),(1262,140201558532279),(1263,140754200305865),(1264,186930399240277),(1265,140202699579566),(1266,13422469189),(1267,12986944728737325310021),(1268,1153058409979224233),(1269,4300326452619072284963998948040850),(1270,1148554810352115913),(1271,1144036913717919918),(1272,554662427526912150489925845128),(1273,112712626946228),(1274,12617996332616565530703),(1275,16980385964),(1276,16980287660),(1277,4685981960859116068919),(1278,131957302050973),(1279,104465886896278),(1280,210018935758907),(1281,11585127268431583174682),(1282,855785096552530089),(1283,71637488735172821102379162),(1284,981901272838471763),(1285,199023081169003),(1286,9335174026811965923515),(1287,1139515171880214698),(1288,534855084150499426909029597330),(1289,69827109331035),(1290,8670825501939333439642),(1291,7896161310237211942935),(1292,9187383865151929393302),(1293,1153058407294771353),(1294,1053958868621434964),(1295,130306356609221),(1296,1720444883153936415),(1297,208915598319645),(1298,1148554809278423230),(1299,855786745484386458),(1300,1004406083547447455),(1301,7859159751647963676825),(1302,8560302678328850587844),(1303,9445818463007429746864),(1305,1135030265628303540),(1306,855786745887121577),(1307,119855291031639),(1308,1720444882952609847),(1309,208923317321853),(1310,195720318378052),(1311,195721459228740),(1312,1711499815500619836),(1313,1144042956669296749),(1314,1720475121737252923),(1315,139650191056955),(1316,1720477324451766366),(1317,115459278781731209726378008),(1318,12617996332616766644249),(1319,1053942376752324662),(1320,8560293671679284551816),(1321,7969961830873486770324),(1322,11437260581316170539046),(1323,1144037465285902431),(1324,873797844385079445),(1325,98967321780281),(1326,1540282755714834454),(1327,140754200109209),(1328,170980635459634),(1329,210015244525659),(1330,1531273906789720089),(1331,210564865810485),(1332,139101912670389),(1333,140754200436920),(1334,7859159753297432559769),(1335,9187437918794227794073),(1336,70126036326258505030189222),(1337,186922681647181),(1338,209464213725252),(1339,11437553315291949621270),(1340,199019188805706),(1341,210563054059570),(1342,4685914399168258334775),(1343,8634076146023695663258),(1344,1008926177527169213),(1345,1153058409375260825),(1346,1270046982970499095),(1347,968380583385440407),(1348,1711466822836781115),(1349,139102516650165),(1350,1711470125062791276),(1352,7932955736791659724953),(1353,860289795624386715),(1354,1585320401457225801),(1355,999917878961954969),(1356,3468379745757912539161),(1357,14227824723),(1358,140754200223945),(1359,106394327247843223942012952),(1360,8228234262303594733746),(1361,140754200223816),(1362,1603340846676647972),(1363,563009333626552370),(1364,1873559573903425609),(1365,3136257265096450080786),(1366,968383333573910686),(1367,544982287914541075),(1368,1121515067961442473),(1369,20106297634198736015212106583418060828),(1370,67707815720607179921850504),(1371,118210990121110),(1372,1121524414548639941),(1373,103371422290400803453067289),(1374,118210990366873),(1375,230905831325756),(1376,229256563482677),(1377,7969822188495894118536),(1378,1153058408234295449),(1379,1765480878152605755),(1380,8265109707462920052887),(1381,1004406083547381919),(1382,210015244181551),(1383,999917328266371222),(1384,66527030820914),(1385,1458275),(1386,9445881504054619127982),(1387,136903694680233),(1388,139650796011678),(1389,186923084324884),(1390,1139513522209980564),(1391,1148557009375445182),(1392,1720444882751512638),(1393,9408807852129016660127),(1394,986407080079646870),(1395,1540284404982276166),(1396,117658147291287),(1397,4746613749671752969906445811007544),(1398,1153058409979584713),(1399,1387139475112747028),(1400,8043627195683594125458),(1401,131954080358574),(1402,106663500800151),(1403,66527634800690),(1404,207265526022224),(1405,130307363242181),(1406,104466155389085),(1407,544997684500004920),(1408,7933059328928870760594),(1409,7859159754946901352601),(1410,1941693),(1411,3137883),(1412,136901614280841),(1413,136903694655657),(1415,13020651699),(1416,9298167941526634266821),(1417,1153058407294886057),(1418,1153058409979240617),(1419,12148170806),(1420,15168135349),(1421,127558517047335),(1422,15167840403),(1423,242662544862056434120058617881),(1424,124808261599429),(1425,124808798503109),(1426,68727060840516),(1427,195721459228708),(1428,27986362493),(1429,66527030706212),(1430,64079857656643871470452887),(1431,66528037658660),(1432,32644613074284487991795737),(1433,1657386792527847503),(1434,1121496924676415511),(1435,25302007933),(1436,1121523865665069209),(1437,38388006945224995593953350),(1438,846776247694688277),(1439,1121528812662096025),(1440,878300893853974677),(1441,90717830348898),(1442,188572821504050),(1443,76776087785534669865943166),(1444,11437233557519181594646),(1445,16107151481),(1446,563012081667448905),(1447,819753550150434983),(1448,7859128224800700661913),(1449,11363577188362450542617),(1450,4612172439626495467540),(1451,968374537346662553),(1452,1148520721666203814),(1453,1585336894333083728),(1454,17114185886),(1455,25503334525),(1456,1148554809278423255),(1457,102265051635863),(1458,8744571940339027574932),(1459,102766516906484831129059382),(1460,8191340768108593004690),(1461,139650796044446),(1462,14363033683),(1463,4612172461069052846130),(1464,579413369298807704052754038938),(1465,210021755043967),(1466,9408825884121323061434),(1467,17114448030),(1468,4685914399168258359346),(1469,1121520017173307590),(1470,131949516382244),(1471,66195846816386091807105174),(1472,563012081533132868),(1474,16174923934),(1475,968380583385489559),(1476,544994384287326263),(1477,999917878962151625),(1478,9335020892327054221465),(1479,1022439721631121555),(1480,9445872505651323117724),(1481,1153060608600137909),(1482,9187302806956243468435),(1483,15101239468),(1484,8560307172580884021410),(1485,8560181070142050295976),(1486,819742003801809045),(1487,999919527357005975),(1488,9445872475962764271764),(1489,9187415407944057520296),(1490,586847658626514359212085313688),(1491,8634080632029593223327),(1492,15235039378),(1493,968391031027835033),(1494,14698586284),(1495,83566709366837),(1496,1531270608053510173),(1497,139102516650171),(1499,539799590273130441112164728978),(1500,1153060608667197621),(1501,1121513418693992617),(1502,1121518367436087494),(1503,136901614297225),(1504,544985588395606036),(1505,17114521783),(1506,2089118),(1507,855784546662473897),(1508,116558434312338),(1509,999917326454472854),(1510,8191322743263447990422),(1511,104465887043753),(1512,1148536114761752735),(1513,1974430),(1514,7933027797684232372371),(1515,1827007),(1516,124808999657623),(1517,113262516986039),(1518,968383334110945463),(1519,140202162446487),(1520,118210855977106),(1521,7010591510957521100953),(1522,905330739767566505),(1523,7969952814327376576658),(1524,1148531167496429742),(1525,999917329072120009),(1526,878304194133917875),(1527,1148536116775297198),(1528,6936804533563641110676),(1529,1139547611097014425),(1530,207274049880138),(1531,1531343734435389508),(1532,55009740777690273753292825),(1533,486447589131583538),(1534,508965587268436018),(1536,93095110340545198871167012),(1537,15168192699),(1539,927842140230459543),(1540,102266662002749),(1541,12544930002089819488324),(1543,9372026976514685665375),(1544,9372081019710214209631),(1545,9187325324955051434148),(1546,208919693000829),(1547,3023211),(1548,963886880972759098),(1549,1080981572541087827),(1550,878301993499820183),(1551,140203504689335),(1552,139651869827258),(1553,12214296627),(1554,959377234770280594),(1555,115763945468106458602471492),(1556,206720401080441),(1557,206724830511256),(1558,138554573144173),(1559,1148531167496462510),(1560,16108044397),(1561,1121520565318181033),(1562,1532067),(1563,1153058408905482393),(1565,32644613074284487991844919),(1566,136351657132089),(1567,25503432938),(1568,986394983572717723),(1569,6936791021115222990996),(1570,1482915),(1571,963883583378350277),(1572,968380584794800279),(1573,959373385405841557),(1574,111613651992722),(1575,7158138430403755819156),(1576,616558219569349973360910762130),(1577,918837140468826260),(1578,15168192695),(1579,27986460906),(1580,815249400968618132),(1581,8670969634170376544442),(1582,98964435607611),(1583,13020602547),(1586,1135024768069632083),(1587,1144024264971296837),(1588,16913350777),(1589,628949711471168437064486543541),(1590,1144046259231162536),(1591,8707921672961711890605),(1592,15772172475),(1593,16913465578),(1594,195720250949668),(1595,1144030867007455301),(1596,106663500767381),(1597,7969961822627082551445),(1598,1144037463138140328),(1599,855785096552530095),(1600,58639691468378040452792471),(1601,12550840483),(1602,15704498285),(1603,1058450378587398298),(1604,4169446090902155468841),(1605,71335294344902343807885467),(1606,594275904210571155963705688158),(1607,12618536816803350036565),(1608,1080980472224153669),(1609,954862088324022309),(1611,441399498229973042),(1612,508965588275208265),(1613,1013432526403387566),(1614,1144046262452740270),(1615,1139547611097424053),(1616,122610245099694),(1617,229255758569514),(1618,4543789650007942059259754252402741),(1619,1080992565509857332),(1620,64684246527234824750145595),(1622,1715981419392180277),(1623,102765631471777043825991762),(1624,1121515067961319577),(1625,1121523864993865881),(1626,1121528813937500344),(1627,8560262138234816569415),(1628,1153058409375260853),(1629,633900564011490943318269296792),(1630,6936804533563976523923),(1631,1121528813467279513),(1632,9445854489604955480217),(1633,14094321378694710165563),(1634,1121523864993988761),(1635,9372067508909453549721),(1636,1153058407294869673),(1638,5111719398808618551151119941419155),(1639,1139547611097424059),(1640,71032583243129772234465454),(1641,136902687924377),(1642,127558517121190),(1643,8080516169785152913555),(1644,16913350765),(1645,1153058408301666473),(1646,1153058408234557609),(1647,1860088912900251742),(1648,1121514518205505689),(1649,11437819095294694326294),(1650,1121523864993964185),(1651,968387181864665239),(1652,972895730300821651),(1653,1121528812796190873),(1654,25704759530),(1655,1720514708115996766),(1656,1121514518205628585),(1657,8670969634170376511647),(1659,77380144848956865694605488),(1660,83568722632727),(1661,130304208838818),(1663,1044959372189941918),(1664,1080992568463491272),(1665,76775645036654204500426950),(1667,1121500773370749097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76c31188ff17c1 0x340c1c280291252 0xe161a6806f005a 0x1b1c45885fd1815) (w 0x1f5448187330e5a 0xebc19b8117191a 0x134424e86d90636 0x4840918ccc822f)) (q (w 0x45e08b8b9a866f 0x1cfc20485fd18cd 0x107436886d3116e 0xce41a287c907e2) (w 0x134424e87c7022e 0x3451982ab041e 0xb406a8123066e 0x45e1c2834d1632))) (q (q (w 0x33fc31181ab17c1 0xb41c2811709c6 0x17f208bc34d00de 0x6ae3e387d703c6) (w 0x14dc29c8b19093a 0x326a0f1c02d022e 0x1bc01681e30b4e 0xe1629386d8869b)) (q (w 0xcdc006859101b2 0x78c2d3802f01aa 0x1bc0168117069a 0x3a407941179632) (w 0xbc0bb81a90b4e 0x16c2074c2150c46 0xa406a8123190e 0x169c0d540e981d2)))) (q (q (q (w 0x14dc29c849d005e 0x1bc58c811701d2 0x321c0d540f3805a 0x14dc07980d50246) (w 0x2c6408b80e90a72 0x3a6037802d093a 0x1ab2079c3b11571 0x11dc271833308da)) (q (w 0x16c208bc02d005e 0x45c01481230c8e 0x1be074806f005a 0x2b2a074c3d11709) (w 0x13041638a33035e 0x333c01680e90052 0x1bc2c9806f1632 0x45e29a85fc81d3))) (q (q (w 0x45c412887b1061 0xac464382b3032e 0xbc06a81231452 0xf4407482150b3e) (w 0xb424e806f199e 0x3a61ef89ce80df 0x17f208bc7e5055d 0xa41c441779346)) (q (w 0x76c47f800c8353 0xb41e8846f193a 0x1bc28685110a1e 0x78e18081848357) (w 0x10bc2f480af0029 0x2be1a584410626 0x18cc06b859f03c5 0x1bc28685110b96))))) (q (q (q (q (w 0x14c418e40d78356 0xf4427141ab8356 0xbc1758bd48627 0xb418984cd0c66) (w 0x35e0d580d700de 0x35c06a81230351 0x1bc28785110a1a 0x16b443a402d805a)) (q (w 0x35e5e2802c80df 0x1b7a07bc0f70261 0xb1c5b841ab850e 0xa40c282091466) (w 0x30d4163c0d505e6 0x13542d18a250c1e 0x35e01680d705e6 0xc4e2f284f50bd1))) (q (q (w 0x1c0a18ecc8f0f8d 0x3cc06c433393d6 0x96c1898b9e81e7 0x342978885062a) (w 0xc4e29c817304fe 0x33541a483e30175 0xcde30e85e28177 0x5cc13f8a711409)) (q (w 0xd362248cda8693 0x1afa1c4cafb01b1 0x26e453f43a98e66 0xbe4305811b08e2) (w 0xf165f48ad485f3 0x21d21f1c1c716c9 0x2d543c143e98b52 0x11e63ea84758f5e)))) (q (q (q (w 0x108a279c44911bd 0x1ccc46886d30836 0x20d406c85e88837 0xa1c07c844d050e) (w 0x83c55040d980ce 0x108e38b876881f3 0x1ea227ac9870f09 0x13545bb44ff8422)) (q (w 0x149e388863289ab 0x1bac3e886e10f99 0x162628785cc8a6b 0x18545354591801a) (w 0x182e4ae87c48c13 0x1cd448b86478f9a 0x30b43e887d510c6 0xb140dd82ae8d33))) (q (q (w 0x2ea2356c20918a6 0x11f434c46f580c6 0x1ea45d4469988e6 0x8b611680630b9a) (w 0x334234cc59b0d31 0x85c2d4800d10ca 0x85e43084210b56 0x2d8a34cc5a30d31)) (q (w 0x2e7c1c98a7f0042 0xfbc1a2836c8727 0x1c06612847b001a 0x85c26985ad0682) (w 0x178c30b89ed186a 0x85e34c84490a6e 0xfbc1bb8b0908f1 0x112420b847b0096)))))) (q (q (q (q (q (w 0x2c943ea447984be 0x14dc30285e288f7 0xa6a386c6990892 0x2a9c369869b094e) (w 0xea4283804d0e5a 0x1e0c35f8c5d08ea 0x1f543cd87cf0e9a 0x2e43d787cd0f92)) (q (w 0x82c297833906c2 0x13fc0a1811103ee 0x1c045b485110f52 0x30c1c989db04be) (w 0x11e420a832b14fe 0x112429b86ed185a 0x141423d87d0809b 0x29fc02680470b9a))) (q (q (w 0x1bb423c831b0656 0x27b461682170c2e 0x112429b85e30c1e 0x168c2d6870d0d32) (w 0x11c26789c6808f 0x2be42e840478d32 0x11c639404d8ac2 0x254c3dd404788fa)) (q (w 0x18cc41d800c842f 0x11e2d180468537 0x16ca1d4c0d314fd 0x5740ca4475982e) (w 0xd1418c419583de 0x8dc5698b4288f3 0x109e21385cc88f7 0x129e17980d5144d)))) (q (q (q (w 0x29fa178c2f11079 0x109a1e3c3c7062a 0x12e400644278c66 0x133e2b687d48973) (w 0x1a6662b871f1855 0x46c34dc3c708e1 0x241d4802e8d7f 0x1c363ef87ee8e03)) (q (w 0x1fca38bc43f0fb5 0x24fc3b947bf9122 0x244a3efc8150f1a 0x1a2431647e78a0e) (w 0x20be02387c69047 0x1e0a41ac507129d 0x276241dc7af1226 0xe941b8483d8a0e))) (q (q (w 0x211621f87b086e3 0xdb2432c43f0f89 0x24d41d2837108b2 0x21de65487d488b3) (w 0x1fd43f888910099 0x11c37b8c911386 0x208c32447f58b36 0x2dc3c183f700b6)) (q (w 0x239c45b89170fbe 0x17442eb871f0e4a 0x1f1c3e983f11066 0x2de29d86f70f92) (w 0x4da22cc4591735 0x1c7c324862d02d2 0xc9c0aa8aaf00b6 0x20cc2e885d70a0e))))) (q (q (q (q (w 0x1e9c60d87770f22 0x1bdc3e38827103e 0x65c22c853b016e 0xc0c15681b303ee) (w 0xf1c2fb885b0b9a 0x18cc23888db14fe 0x11c2d78b5d01aa 0x16b41a0860d0b36)) (q (w 0x152202dc7f509a6 0xc8432840b78a0e 0x55643287ce826f 0x5a6288816d19a9) (w 0x216a02dc06f00b5 0x83c2d6802f094e 0x2e2202dc5af00b6 0x1f243cd87af07e2))) (q (q (w 0x11c02d87c70f9e 0x2bcc0c643218fa6 0xb7413b8b2d0156 0x81c46181730aae) (w 0x15c129874c8157 0x1da40a7896f0096 0x256410280ab063e 0x22dc36a883b10be)) (q (w 0x52c38f871d11ce 0xfc42838b2f0ba2 0x1f243e787af0f8e 0x16c2cd80470b5e) (w 0x166c3e887d30642 0x2ae0dd81ae80b7 0x1c0a02dc05b18d1 0x16c3e9418d8a22)))) (q (q (q (w 0x1e9410087ba80b7 0xc862d7887885bb 0x102202dc5a300b5 0x88e45b86850446) (w 0x1bf43e780b70fa1 0x2341bc8c290e3e 0xab40cb83c7118e 0x35430684710bee)) (q (w 0x16bc02d8adf005e 0xf1c463809709a6 0x134c01780d508e2 0x29fa05bc05b0b5e) (w 0xbc06a82c70016 0x134c0238c2f016e 0x2fd461440b78b5e 0x2dd44638379011a))) (q (q (w 0x2b7c05b802f069e 0x65e2d7805b09a6 0xe4c455834b1385 0x2b7c05b882f032e) (w 0x2f8205bc05b09a6 0x2f4445589ff0426 0x16c01780b717be 0x1a6c45540b78b5e)) (q (w 0x31a20cbc11f0236 0x16bc0178197016e 0x16e2d1805b09a6 0x16a05bc08d159d) (w 0x2b8a02dc7d30b5a 0x141c53042c797a2 0x1f243e7834190ce 0x168c35f8882878f))))))) (q (q (q (q (q (q (w 0x16c269860f0c1a 0x1efc23a8a7888b3 0x11d64e187f10fe6 0x157c23a8cc91745) (w 0xde41d282cf0bf2 0xdac17c847110b6 0x16b42cd80d70b5e 0xbdc22c80470b46)) (q (w 0x183c3068bc50236 0x273a1b5c4d300b6 0x270c3fb87f30f7e 0x116645c8c50874b) (w 0x16c30a80471a01 0x8042838aa688eb 0x1ebc2838876894f 0x2e8a2a4c7c70f9e))) (q (q (w 0x155e36d8be5068a 0xd1428783491745 0x2dfc53f45d78a6e 0xac2ab85d70726) (w 0x134c58883bf0a92 0x30b45e2804701ae 0x11d41b5805b0c2a 0x14e44b843938c0e)) (q (w 0x166c6168548877f 0x134c1c9860d05ee 0x2f141b5804701ae 0x18941d2439380b6) (w 0xe4c2cd836b185a 0x168c023805b09a6 0xdae57b87ce80b7 0x1eba1c9c3bd0f9d)))) (q (q (q (w 0xe963cd836b0402 0x234451d43bd87e2 0x184c30c87d5123a 0x11dc02d447580b6) (w 0x9cc3a644d38faa 0xbbc30642738ed2 0x135623a84d48baf 0x24ec26a85a10fa1)) (q (w 0x1f1c1de87cf09a6 0x11d41e287c9008e 0x65c01743bd8b5e 0x16c25f83bd098a) (w 0x24e20cbc4750b5e 0x65c26985ed0b42 0x234448141978fa6 0x65e2d18196877b))) (q (q (w 0x11c0cb80d70f5d 0x1ccc379815488eb 0x166c3e385371476 0x131602381970b46) (w 0x134a26ac5071875 0x13543f144c5898a 0x131440f8c1b0f4e 0x2d8429b8c2d0f8e)) (q (w 0x11d42d184770b36 0x11d602d8197008e 0x14bc0be897105f1 0x29fc34d800b0a1e) (w 0x185c2d78a930b5a 0x12fc2d18475144a 0x16c023819701ae 0x1d3410083c6808f))))) (q (q (q (q (w 0xf14023417d8f36 0x16c30b85ad0b5e 0x16e3eb8047832e 0x11c266834b1a05) (w 0xbe61fc898c832f 0x17e41e2c48b14d1 0x2b0a23ac61d078f 0x12fe0348287089a)) (q (w 0xfec3fc8c770c5d 0x28600480a0898b 0x134e1f983f10ff5 0x138a26ac3b30929) (w 0xc6226ec4dd008e 0x20f441244e38b96 0x181e09084dc8b43 0x96429c80b103e5))) (q (q (w 0xd2230acad702e6 0x179230cc50d0a72 0x2c145dc46518a72 0x17e416589f68def) (w 0x62411c61d0feb 0x160c4fb436586ca 0x14242b78570904f 0x15c61e884e08adf)) (q (w 0x229c4e3809308fa 0x186c201482f9602 0x123c19848338a7e 0x100a41ec0990012) (w 0x8540d148778a72 0x8564b387cc8347 0x20f243cc69319c5 0x20f6217842b0242)))) (q (q (q (w 0x2f9a43dc4a3130d 0x221c1a780450662 0x2f9a022c437177a 0xd3c19884170082) (w 0xf442708121085e 0x10621b85cd008a 0x1f5c2fe85350e85 0x105c63c8887093a)) (q (w 0x10428785111642 0x9fc417848f08fa 0x14e42f48cb3116a 0x20cc43b860f0c3a) (w 0x13443e54041886e 0x7b41ff802f008b 0x18b40c783cd0c9a 0x59c443842f0a12))) (q (q (w 0x90411f807300ea 0x97c300873f0d26 0x3aa0f6c4370bd2 0x192409481ed05ca) (w 0x4a63e28a9509d2 0x6dc09488d30dc5 0x89c11280550296 0x1e6c3e681f915de)) (q (w 0x1f5c3c187d50e9a 0x100c0258627002e 0x10421b85e904be 0x43407585f280ab) (w 0x1e6c3e287cd03f2 0x15fc3cd82e5057e 0x17a412f87830f36 0x22c434287d7086e)))))) (q (q (q (q (q (w 0x1a2c37586830d1e 0x1f5402a86870e66 0x8419840558082 0xf45f3806b061e) (w 0x15424e8bbd110e 0x484215403d886e 0x241878a530132 0xf420b83af0662)) (q (w 0x21e4399403d886e 0x12744438073182a 0x39c16140559052 0x1ae2f785f3073a) (w 0x28e41fc846308c2 0xaaa075c7330dba 0x22d207eca2701fa 0xa4c216410d8a7e))) (q (q (w 0x18843e640938126 0x10f42f141298bc6 0x134c50441b78c42 0xb141f381f083db) (w 0x1f7211fc23718a6 0x7b43f6880b0e32 0x159c40542938ff6 0x290c418439d9022)) (q (w 0x295417f8244879b 0xbfe52787aa848b 0xa6410bc2170f81 0x91434888d10d3a) (w 0xf9e52387ae8533 0x1eac17f832510d1 0x14d63cf87a50f3a 0x234434e8a03042d)))) (q (q (q (w 0x15fc39e862a8aff 0x1f0c1e688ba8aff 0x14142bf8c7707f6 0xf9c14c81670a5e) (w 0x8045fd42998a6a 0xfec41287c3079a 0x1cfc315457f98ee 0x29fa34ec2010c9a)) (q (w 0x1f1c269802f0982 0x1faa260c59d0b3e 0x1a720f6c1ed09a6 0x30c49385050982) (w 0x33042f2825f0532 0x164c65c85350afe 0x25c42f1844f088e 0xa6629881b70c42))) (q (q (w 0x85c2b3832514e9 0x1ec43d987c10f76 0x111c2c9844f0532 0x85e29886210bc6) (w 0x1eec60c856712d1 0xa663d887b30f82 0x13063e483f102f9 0x12c14c87c707ce)) (q (w 0x330410b82b3046e 0x178c223844f036e 0x14142c985e504be 0x25c462289270b96) (w 0x166c29886211972 0x2c1411f42178c3e 0x17fa11fc06d046e 0x1fb414cc91f1146))))) (q (q (q (q (w 0x1e7c3f587f9142e 0xa4e1ce829289a7 0x22c42ff83cd0989 0x134c1498adb0d86) (w 0x47c00680490096 0x8fc0c281e305b2 0x85c06b859b0b3e 0x249c28285cb0c3e)) (q (w 0x6dc6608593188a 0x111c22789711972 0x12629886210bc6 0x33da10bc59d06a5) (w 0x8ac0af8c59038e 0x85c02485e5045e 0x25c40db85e3089e 0x4e2117c5310c42))) (q (q (w 0x85c024822f0a22 0x18842f1844f036e 0x8ac2e640498a62 0x14c4310850f0bca) (w 0x22dc5fb41398092 0x12bc3aa4217864a 0x1b443e4854d025a 0x7b43e387c5042e)) (q (w 0xacc58b8b3c842f 0xbfc29a83250c5e 0x4e410b879f0f3a 0x143c493833903da) (w 0x113c22380490016 0x6dc65c89710bc6 0x92c31085311982 0x97c26087ae8273)))) (q (q (q (w 0x1f1c2fd83e70bca 0x4e406b8cc1036e 0x18842f184471972 0x11c0f641398a62) (w 0x2c642bf421787f6 0x111c22781390f5a 0x124287859b0bc6 0x14c40db86211972)) (q (w 0x12bc09640498b26 0x12630f80488273 0x1de416d85070d39 0x12a447a873f0da6) (w 0xf9c2c9879b0afe 0x115c47881290f92 0x1f02094c0490a62 0x1e6c431896114fa))) (q (q (w 0x23d439e88d10b26 0x1f243e683e70952 0x4a414389570fae 0xfc43f741298092) (w 0x1b4c18e41b78ffa 0x12a447a822b8e7e 0x8be1f387c90fae 0x8bc11fc0490f99)) (q (w 0x4a65b681290356 0x239445c80f5022d 0x82430d82c90bf2 0x1b4c39f80ea822f) (w 0x1f243e5831d045f 0x28c3ea879b0fae 0x45c0248a570436 0x3aa149c12901ae)))))))) (q (q (q (q (q (q (q (w 0x25e436186c71162 0x1f2c0d587c5064a 0x1e6c3eb87c70f92 0x295c10d87d50e9a) (w 0x4a406b81170092 0x211c20440eb8526 0xfd40a741298fde 0x248c1ea840900ae)) (q (w 0x22543e28325137a 0x99c120807300ea 0x1d343cd87690402 0x1a4c36386f307ce) (w 0x1d63ea87af0f8e 0x147c03a8733187d 0x3ac67286a301ae 0x164c43940758a62))) (q (q (w 0x1f543eb87cb0946 0x92a03ac23f00ea 0x8041928c970b26 0x1f2c3d787c507e6) (w 0x45c64f879b0f8e 0x3ac03a88f10882 0x45e357835a81d7 0x5e464080090e75)) (q (w 0x24a44f7866911ae 0x109a0a7c20704f6 0x33b42ff423f8e22 0x82410383e70fae) (w 0x164c11f850f0b9a 0x25f211fc9570c12 0x1f543a6879b045e 0x16fc0c9422f87f2)))) (q (q (q (w 0x5c29885e502e6 0xa4e11f8b3f0dda 0x86c1178bad0f95 0x1bb400b823f032a) (w 0x2cfc21b82930f92 0x1f5c29889571296 0x12a43eb41958c12 0x18240ca823f8f92)) (q (w 0x1243e6894b086e 0xe842bb82c2832b 0x218a149c5ef0be6 0x22c44b142c38b26) (w 0x1243e682c30e5a 0x255c3ea86090fae 0xbfe06b87ca85b7 0x19a424b89330665))) (q (q (w 0x292410388d7140a 0x12c30082d905fe 0x3394204841107e6 0x1cf446882c285ff) (w 0x1f5422089e505fe 0x14c44a58957032a 0xa4a16dc2db0f92 0x22c43728733138a)) (q (w 0xb6c36188b70d8e 0x1f5c4ab87d50436 0x1f1c02487cd0c12 0xfcc0944293832a) (w 0xa4c11f87cc8253 0x28fa11fc6090092 0x1bcc3e287cf064a 0x11043e388630e66))))) (q (q (q (q (w 0x8fc2c981951296 0x1cb20cac9570faa 0x10dc042423f99be 0x17ec1f387c90f36) (w 0x234445888f51846 0x1ebc2fd83e70e5a 0x97c02487cd0586 0x9ec2f685fb00ea)) (q (w 0xda2149c195050a 0x143c318806319ae 0xb6e58c82090f52 0xbfe1498ba91631) (w 0x1f2437984371359 0x92c4a18733045e 0x17b425187cf190a 0x143458c422f8f96))) (q (q (w 0x86c031822f06d3 0x8bc64182fe845f 0x1d414982db050e 0x9ec14285ed0bf6) (w 0x1d602487cd032a 0x1262117c8fb0eb9 0x166c3eb4293803e 0x26d455f407580ea)) (q (w 0xde01b851685b7 0x17410f85090da9 0x192400e865b006e 0x10240dc80ed0746) (w 0x22dc1f985f30bde 0x11c3e5401d91a2 0xc440de8024806f 0x2c140808513075e)))) (q (q (q (w 0xc945c0881080bb 0x2f641a440ed8fda 0x6f629c82071186 0x2664548811501ed) (w 0x30207bc287040e 0x12fc03380bd1592 0x10fa060c437050e 0x87e19283df11d2)) (q (w 0x3ae0ca827b01d5 0x1b941ad887b0ef9 0x102436488b70d62 0xbfe1f9832507be) (w 0x1d8445b84a31551 0x2a8c19282ff0812 0xbfe1df83f31322 0x10ba1cec9fd09a9))) (q (q (w 0xe861e88cff0242 0xe8e214812119fd 0x105a1eac43b11c1 0xa140ca43fb875e) (w 0x1b9c3638a64832b 0x247c25789ca8823 0x13061f988bc884f 0x22a2262c8270fe9)) (q (w 0x184c1e344d39226 0x13562b087e0878f 0x10c2284c2cf0bf1 0x2d5c047818906ca) (w 0x626672844501ee 0x1d2a1b2c43f0f49 0x147e3a887491876 0x14d64c3890512f5)))))) (q (q (q (q (q (w 0x1b8c36088b10d3d 0xfcc2bbc2090dca 0x17742ef83768aff 0xc6c02582331612) (w 0x1a7a1bbc4090816 0xddc36188b10d4a 0x1f142bf84e707a6 0x1f2c25183f30a6a)) (q (w 0xdde10480d70f8e 0x271c1b9ca5106e5 0x15fe21b834b0a6e 0x1d0c37586e10f92) (w 0x1f2402080150bfa 0x186c3e8837707f2 0x18743e684a30592 0x1bb22eec60f0fae))) (q (q (w 0x1b4c17c879b04f6 0x183c3db46318e7e 0x8c413d83008c93 0x237402087e505fa) (w 0x30c3e482af03b2 0x1cf436084630c62 0x15dc4c387c50c92 0xddc10484a30bba)) (q (w 0x1f5c30d87d10e9a 0xb2430e87cd0c1e 0x1f4423e83768bbb 0x1f3430787d70c36) (w 0x283a1bbc2c90c3a 0x17743e54631976e 0x6ac3e2437786ee 0x128c1f98577130e)))) (q (q (q (w 0x2c0c06b87c70f96 0x1f5c3e88377050e 0x183c30e82c90f9a 0xf7c15e43778c36) (w 0x82416486308aef 0x3fc09d85788bbb 0x6fc4fc802508b2 0x17e41d9820915e2)) (q (w 0x3fc2bc44598592 0xfc5d04579803e 0x15e40728025140e 0x17e41d98209000e) (w 0x11f401645798592 0x15e422c8631808e 0x9ec119437786ee 0x86c14585e688b3))) (q (q (w 0x18742278cdb0146 0x19265a9879a8af3 0x1f1219bc43d066d 0x1a2c3208059137a) (w 0x18744db82b30c92 0x185c2f145798af2 0x14c429c81e68c93 0x99613285ee8cb7)) (q (w 0x190433789d3123d 0x1f2425487c709d2 0x1f2425489c90e9a 0x180459a87828c83) (w 0x22c44a3891f063a 0x1b9c37186c70da6 0xfc43a684a90c82 0x1f52320c7c90f8e))))) (q (q (q (q (w 0x76415989530bee 0x234453b87af03c6 0x17f439f873d0d26 0x1cc04a80430f36) (w 0x31ec217825f0126 0x1894220849d0bd2 0x172c2fd8537153a 0x1f3c288850f001a)) (q (w 0x2d72021c34b0a1a 0x1f5a049c2f505ee 0x40424c4095806e 0x12bc4868ae085ef) (w 0x1a2e0048be68cdf 0x1a7629781671141 0x1faa34fc2791521 0x1d4c3b787db111e))) (q (q (w 0x295c1158a488d47 0x168c3ac422b8bf6 0x114c44b46af8a0e 0x17ae22285ea8e23) (w 0x1632337c3f90cdd 0x11722c6c9fd174a 0x1176219842d0696 0x33fa38cc7bf09cd)) (q (w 0x1584456473b87a2 0x10bc1d1842a8ea7 0x143c1a7842b0986 0xd14195836c8ebb) (w 0x17bc47c8ada86db 0x1fb43df8b5a8edf 0x26223d2c7f90fde 0x128c3e647bb83f2)))) (q (q (q (w 0x85606b82148fdb 0x251c3a647fb8fae 0x20461f987ca9017 0x1fec413c06f0c19) (w 0x136430647fb893a 0x13662d688750b5a 0x1f343a68411130d 0x1f2c3e887c50f06)) (q (w 0x1f1c3fd837719ba 0x35c24986510512 0x1ff436787568823 0x1f5c3e586410f1a) (w 0x21743ab464181ae 0x1e0a417c78d0ffa 0x1a2431a48339532 0xcf418480cb0cda))) (q (q (w 0x17e2065c6c10daa 0x1254166866d93fa 0x6a428783450b92 0x137408e8c350926) (w 0x168c037860d0b5a 0xa2420884570c82 0xddc29c86510bc6 0x1be3e380d70926)) (q (w 0x10463a688330f91 0x251c45b86e50dc1 0x1906589879a892b 0x19442f1828908ad) (w 0x190603786410a72 0x1bc3d1827f0ca1 0x1f2c29a87d080df 0x1d3c1f984949067))))))) (q (q (q (q (q (q (w 0x20cc3f187dd0f0a 0x1f1c66e87fb06ee 0x35c2498641158a 0x15ec125406f80de) (w 0x190c5a982b30bf2 0x299436186cd0e1e 0x1e6c3a681f907e6 0x2b141d587830f96)) (q (w 0x2fcc03746418f8e 0x1d32366c0d70926 0x1f243c1879b1532 0x19041d586cd1067) (w 0x124c1bb87fb00de 0x32a037c7c701ae 0x2ec43eb842700fe 0x7b452b897907ee))) (q (q (w 0x35c03784930c1e 0x1f2445b81f90522 0x49c50c81f48197 0x1f2420f84e900e6) (w 0x295c06586d10dca 0x186c30781ed0f9a 0x1f2c06b806f0926 0x32e3e3879b01ae)) (q (w 0x83c0b782890c29 0x124c037861b0196 0x46c18040cb81ae 0x1e0a08dc2af0552) (w 0x35c24983770196 0x1044683879a8197 0x42a0b7cae105b2 0xcf4230830513ce)))) (q (q (q (w 0x1bac5d88979083a 0x1d0c36386d30d82 0xa440b7873f0e7a 0x295c3e587cd0f92) (w 0x32c3eb87830f8e 0x1bc307837703da 0x2b5a065c0d70926 0x32c085c289088a)) (q (w 0x202c46986c28197 0x183c3eb896707e6 0x124c03787c70196 0x1f3406b87cb01ae) (w 0x35c24983770f06 0x32e076880c80df 0x16a4582848b0b19 0x11d4229860d13ba))) (q (q (w 0x5be5d2850881db 0x9620fac7190fdd 0x47c5b54301906e 0x8d21d5c8c3179e) (w 0x1cb434988b10c06 0x244454442358e66 0x82415744118bfe 0x163622786268a13)) (q (w 0x14ec13f85e50bd2 0x185630e86588b53 0x2a445ab81dd0311 0x17a0c4c2070502) (w 0x2f8a0eec00b0a22 0x45c373465984fa 0x132e265802e822f 0x132a26ec3d109b9))))) (q (q (q (q (w 0x9e411944c98992 0x132a030c0610997 0x2a042fc44cb80ca 0xdce1b9842a8d9b) (w 0x25f2032c0651585 0xb7e03d826705be 0x11d64db8b0508e9 0x19b2076c4c901d9)) (q (w 0xe8431242d185a2 0x19b622085370696 0x7c403789e905a5 0x8c245848f075a) (w 0x1c020f8c61b0202 0x2f4c2cf8633171e 0x112403886cd0b26 0x170451784fb07d6))) (q (q (w 0x7c40128a690386 0x186c2fc81010bc6 0x1a4c122879a80e3 0x12743eb86030e7e) (w 0x11c427870107ce 0x50c10c424582ce 0x14bc12285cd0492 0xd8c36685930b3e)) (q (w 0xfac22084550892 0x70c2e08a2f09f6 0x97c0128a69059a 0x4042f285e303e2) (w 0x1c6038861b0bf2 0x3aa0a1c8110f8d 0x161c4fc89e90b36 0x2d3a0e1c61b00e2)))) (q (q (q (w 0x172c5f6805f03be 0x14444c1800c83bf 0x199a0f8c5890b9a 0x78410ccb79114a) (w 0x295c26d812505b2 0x2e6419c859b17a6 0x172c0fb81df186a 0x297c05981ed03e2)) (q (w 0x77e2f185e5088a 0x1d543ac886b0e9d 0xa0f0c157117a 0x7843ba87450a0e) (w 0x1e2c435878483c3 0xa2a0f0c1e10f1e 0x216c2bd858f03be 0x3ec07a858713f2))) (q (q (w 0x186c2f2807111ca 0x190c60041df8386 0x7c60ab851b0df2 0x170c28381e10fe1) (w 0x7840f8878283c3 0x2f4a0f0c4410ed2 0x7c610782ab05da 0x216c2bd855f03c1)) (q (w 0x201a0f0c58713f2 0x14ba10cc2190b42 0x91619c8ba31646 0xb6412685b90432) (w 0x2c8c128852e8433 0x16e45e98ba3024a 0x524048800c8493 0x6c409285570123)))))) (q (q (q (q (q (w 0x167c5e985290a5a 0x9241a2836306ba 0x59452b84db0432 0x7842cd845703da) (w 0x27e442d858f0b0a 0x70c12f85e301f6 0x17940ef81f11506 0x2c1447280f50c36)) (q (w 0x526038857b0b0e 0x7863e181fb0f2d 0x1b4c3e482450839 0x9342dc86030e7e) (w 0x49210cc45705b2 0x14b429481b10122 0x9241a2859f17a6 0x295c26d81e10432))) (q (q (w 0x163c2c284570b36 0x5942f180fb13f2 0x77c0f88a830386 0x239407a861b0bca) (w 0x15ec2c3885b160a 0x5242e381f700e2 0x1ecc447874a8123 0x1f143b4878303f6)) (q (w 0x5242e380910882 0x2c140ef8a8303e2 0x239407a858713f2 0x70c30d85e300e2) (w 0x1da444787c48123 0x8ac3eb41498e9a 0x1bc13f859b0c82 0x17940e1809117e6)))) (q (q (q (w 0x216c2bd858f0c36 0x1c6038858713f2 0x1f1a048c17d0f5d 0x5963a68783111e) (w 0x20d20bec6a30f11 0x2ecc49841b187f2 0x1d24447879c8387 0x77e3bf87650f3e)) (q (w 0x105a038c53100e1 0x10bc41e8121173a 0x27cc36641f18856 0x14340aa42198bf2) (w 0x8345f08b988457 0x278c64e4245840e 0x16c401589be8493 0x183c26c42498492))) (q (q (w 0xb4e0b6889e849b 0x321aecbaf0f05 0x7cc0e981750426 0x9fc67880170326) (w 0x28420baccb300e2 0x9fc215842f0242 0x2467884410686 0xe7410c41d38016)) (q (w 0x20542b088168427 0x1e0c33287ca8433 0x1f1a1b1c7c70e9a 0x25242f3439d9016) (w 0x9b43b4448b8bc6 0xfb227dc74d0f06 0x4dc1ad4115822a 0xa24328413783ca))))) (q (q (q (q (w 0xfb60168c7c86b7 0x1e7a298c47d008e 0x1fcc3fc87bf13f6 0x1fa410f877c8aaf) (w 0x2b5a10fc81d0ec2 0x87c415458584fe 0x1e7210fc7f9104a 0x65a1b2c7a706ca)) (q (w 0x11f429b8625015e 0x334c63e458780e2 0x11f4023802d0356 0x163e63b8bfc8b13) (w 0x1f0c10b87ad0402 0x29f22d0c8251056 0x1e9c6078c1b0a0e 0x163c41545b9903e))) (q (q (w 0x1e8c64c879c8b1f 0x1ec22e0c79f0f4e 0x1ecc3dc87bd1932 0xb7616e85c10402) (w 0xf9c2838a7b0bfd 0x186e1f887168b83 0xa92320ca1d0aad 0xa961f386ef1162)) (q (w 0x155e50e85570f65 0x1f3c3e882a510ca 0x2fc291884e854b 0x20e40c48cc50032) (w 0xb4222810b011e 0x331a05fc281008e 0x11dc023847d005a 0x190430d85c08313)))) (q (q (q (w 0xf9c2ff873f0de6 0x186c42287b28c37 0xf9c2ff873f0de6 0x16e43de461b9116) (w 0x168402387cf0c36 0x11c0168c7d0216 0x11dc2c4807108fa 0x85c0f0858e8b73)) (q (w 0x326440041e1904a 0x6dc34a8c968b1f 0x6de2838c99064a 0x141c0db8ca50f09) (w 0x1f1c3e781e10fa2 0x11c01685b9017e 0x11dc2c4807108fa 0x1840ad8590817f))) (q (q (w 0x1ffa030c20712be 0x6de3ed87fd0b1e 0x6dc1f885c10f9d 0x16843e381e1808e) (w 0x11c2c4802d0b1f 0x17340fb806108ee 0x11f442d80bf059e 0x11ac271406180e2)) (q (w 0x1842228be10856 0x173438d8c5f0d52 0x62439884770b12 0x216c05f82cf08fa) (w 0x172c65e863280c3 0x216c05f82cf00c2 0x11dc29840618312 0x1f241f88002817f))))))))) (q (q (q (q (q (q (q (q (w 0x10c0cb86248313 0x1e0c2838d010312 0x1843e787c70e9a 0x11f405f853908ee) (w 0x181c4b5404380e2 0x281412c81751842 0x9fc0b9850f0c66 0x10c0fb888b0692)) (q (w 0xb405f853900b6 0x10e23b847d008e 0x2e5410384ff0665 0xbc152827b02f6) (w 0x11c01684d1099a 0x10c030847700e2 0x340205fc58708fa 0x1c423e858708ee))) (q (q (w 0x5ee105824482eb 0x81c5cc83450b1d 0x172c0fb820b18be 0xb740f04189808e) (w 0x65e02387c7043e 0x1f243cd86d31575 0x1f5c2ff873f0e9a 0x5d403083e70f8e)) (q (w 0x11f4023802d08ee 0x14ac1b8847083c3 0x53c5ca806d08ae 0x18cc0f0813f1202) (w 0xb40ba81890b9a 0x10c23b8071008e 0x53e030801508fa 0xccc2e685251729)))) (q (q (q (w 0x5d613d820709fe 0xb3c2f085db02dd 0x10ac32a869a82df 0x65c05f816f085a) (w 0xb40a7853702ea 0x11dc2418071008e 0x11f442d804300c2 0x8e41068bc8817f)) (q (w 0x2fc0ae82851826 0x216c0308043059e 0x24bc3da404388fa 0x330c3dc40618f42) (w 0x1cb445880610952 0x2012030cc110be2 0x1d7c3d58c65129e 0x23443bc8a4112c2))) (q (q (w 0x17f439f873d0da6 0x20c2030cc2d00c2 0x1f0c10b87ad094e 0x1866168061104a) (w 0x14e405fc62712e1 0x13f40218047032a 0x53e585853912e2 0x1a4c4688a8d0539)) (q (w 0xf9c2ff873f0e7a 0xb404d89ff0fae 0x64a0b7c00d008e 0x23ac00b809904fe) (w 0x14e40b7843d113e 0x5be006816d0c66 0xd2c04d89ff0a91 0x11bc014816f1a02))))) (q (q (q (q (w 0x5a443f85b103aa 0x14e4023802d001a 0x5a60218c2d029e 0x1d2c3c08c190005) (w 0xae45b7878882df 0x30b4283879902de 0x1f04078879482df 0x5bc078c9610fee)) (q (w 0x222c2cb806105f6 0x5d6616852f02e6 0x1614445816f00c1 0x2d1c22b881b0282) (w 0xb40ba8339068a 0x18cc616814f0a72 0x186021804702d2 0x30cc29781730491))) (q (q (w 0x2c319853917c2 0xac01485b08283 0x18cc023802d0626 0xcd405d86a882df) (w 0x14e431980470b62 0x52c0e8862a8177 0x16840c9818f04be 0x5c40ea8345002e)) (q (w 0x18cc29c80bb1866 0x5bc016814f1116 0x5a40a0800b00c2 0x10443d74061808e) (w 0xac1d440bb87ce 0x182c38641418012 0x1ccc39a86f3122e 0x1f443ea8a9d10c6)))) (q (q (q (w 0x10c61680470c4e 0x23ac0d6896a82d3 0x1840b4843d0976 0xfc4125862e80c3) (w 0x1f1419287c900b2 0x53c3c187c70e9a 0x1860308043185a 0x1f5c61680bb0fa9)) (q (w 0xb402180610b52 0x20ea030c14f008e 0x141c3e387c907e2 0x1f54431872d0f9e) (w 0x10c0a78047005a 0x24ac0e081628177 0x13fc00b81098212 0x5a629c827f19e2))) (q (q (w 0x1b1c3c180a70f8d 0x10c3ea88630e66 0x13445e9414f829e 0x18405d814f0c4a) (w 0x2ee5b781b680c3 0xb7405d85570fe5 0x2ec28382fa8177 0x17ac5a3881b185a)) (q (w 0x11c01680430c4e 0x2ec2298ad68177 0x2ee03082890a72 0x2ec3288b390c4d) (w 0xa2429c8043008e 0x27bc35f40bb80c2 0x5cc04586590602 0x53e1448539008e)))))) (q (q (q (q (q (w 0x1cf4468886301e1 0x2b92078c5970c56 0x53c0788445011a 0x32fc0ca859f17a6) (w 0x11c01680430176 0x260414d402d80c2 0x2ee01581410c66 0x18414486df0059)) (q (w 0x1861448ad6805b 0x311c34540f1889a 0x61441487d6829f 0x34c0a0849d0246) (w 0x2b5c13f87d51616 0x14442e58043008e 0x11cc01e40d38c66 0x2c2c0788539008e))) (q (q (w 0xba0b7cad704fe 0x11cc01640d381a6 0xf9c11a8c1482e3 0x5d461a81a882eb) (w 0x2c2c24e8123023a 0x2f4c13f80f10faa 0x2b5c31385bd06da 0xb42f18043008e)) (q (w 0xd8409e41758a72 0x17340a0800d17ce 0x3c4585852f02ea 0xdb433685bf17a6) (w 0x11c0b886270b7a 0x14e401685e30086 0x61c2968374827b 0x5c431385bd027a)))) (q (q (q (w 0x178c021804715ae 0x35405d413d8a72 0x11c46268be68177 0x2ee0b680bb0282) (w 0x17bc3e7899f0799 0x201c20d87ac8283 0x1cb445885fd0ec2 0x59c05d849d0282)) (q (w 0x53c02f40bb808e 0x4f40b780bb0a5e 0x1f54313859d17a6 0x3c4021804702e2) (w 0x2b5c13f825f1616 0x17e01685390bc6 0x2ee2cf859d01a5 0x17c05d84730c4d))) (q (q (w 0x14e402180470bc6 0x25045a4405f805a 0x1f343e4807b12c6 0x111c3c187d70e9a) (w 0x2ee3cd8437008e 0x6440ee81ef02c5 0xd743cd40d38326 0x59c0b980bb027b)) (q (w 0x2ee02f802d01e2 0x42629c827f0211 0x14e432880d30c4d 0x1f3438587c881a7) (w 0x30b43e887d70f8a 0x8c1f54141808e 0x53e0c58cfb02c6 0x5c0c781ef1759))))) (q (q (q (q (w 0x177c0a0814f0282 0x11c05d81dd01a6 0x111c21b85390086 0x3c402f8449002e) (w 0x65405f40bb805a 0x14e402f84470176 0x17e0168043008e 0x43205dc6270805)) (q (w 0x19c55a40bf886e 0x2ee02080ba81a7 0x188a057c0af0cd9 0x10a44ff41418246) (w 0x5e4199414f97c2 0x81c0de8669092e 0x48c442416384f6 0x5b62228839152e))) (q (q (w 0x20e40b68497029d 0x53e1408445152e 0x5b629b834b0d39 0x5be319852319d1) (w 0x111406085011349 0x22431940c1850e 0x5c655b866d0113 0x25920bac77b0eed)) (q (w 0xfe428381f902ae 0x6260338252830f 0x6408980c11321 0x18c0dd85dc8183) (w 0x18e07f89f908fa 0x44e17081e511b1 0x1d520c5c84f0971 0x1e6a0c7c7570946)))) (q (q (q (w 0x6463a6876904ce 0x10aa04ecb1d0139 0x23e41ce419393c6 0x1d5c0c78a9e832f) (w 0x26a0c7c7610e9e 0x1c04c409b800e 0x1e00380da8133 0x32004c00901b5)) (q (w 0xfc00640318062 0x346068800c807f 0x1b6a006c0cd0019 0x81c34f40cd97ca) (w 0x6b6506804281b7 0x132a075c19501d5 0x3440d441b7840e 0x6ee10085ce8353))) (q (q (w 0xf620e0c3570811 0x144463c41d18242 0x132430641d58a1e 0x184c60f85ab03bb) (w 0x170c2e3882083c3 0x7fc029822683cb 0x22dc00e8ada83df 0x82e24e85fc803b)) (q (w 0xd2c1b984f716f5 0x5454e898b0a6e 0x1a22106c44111be 0x240a0f2c15103ca) (w 0x4f402a421f874e 0x15621b8ceb021a 0x264a086c14b12a9 0x317c2e642278dee))))))) (q (q (q (q (q (q (w 0x91606686188473 0x95444c811f0135 0x13fc37a85cc8137 0x5e404d4249840e) (w 0xb5204dc27b040e 0x22c01281310c3a 0x2f40e284bf134a 0x19c0c48a6f0032)) (q (w 0x81c078844d0d6a 0x62a045c27b0dda 0x111c44b41318a1a 0x81c00b810882f3) (w 0xd241228b390422 0x6f40b441898a72 0x62e30e89de82d3 0x71657a81190011))) (q (q (w 0x4660e28119000d 0x1cea0e2c31b1655 0x10bc215808d0112 0x92e4a089188113) (w 0x2f4a12ac3f30d89 0x3104627429b823e 0x2fc675803c853b 0x9e4536403d8a7e)) (q (w 0xa961d78b20817f 0xba069c28301a5 0x2de4f18beb016e 0x132216ac50d1399) (w 0x185c16ec8270b5e 0x185c2d781dc85f7 0x185c277860c83bb 0x2fdc45f8a3c8627)))) (q (q (q (w 0x242199c3250ace 0xcd616c85fb042e 0x1abc3ac85610a3d 0x85c22784530e9e) (w 0xbec2fd843d088e 0x97c19a43458b46 0xc4c21e844708a6 0x2baa19ac2fb0b46)) (q (w 0x1d8a0bec17d0682 0x77c0be826704c6 0xcd432881cb068a 0x85c22784530c2e) (w 0xb642fd843d088e 0xbec44585a30626 0x114c023836282fb 0x97c03882fb088e))) (q (q (w 0xc4c049817d0c12 0x2460c8809082fb 0x1f1c3e783330fa9 0x10f422380470f8a) (w 0x2420e5c44f0b46 0x5f41df85fb042e 0xc4c16c82fb0b46 0x185c21e844708a6)) (q (w 0xbd413d80ec8123 0x12418984470c2e 0x24604881cb02fa 0x3b604885370c91) (w 0x1324017802b0229 0x166c2d785ad03ba 0x24607680910c2e 0x1f5a076c4f90859))))) (q (q (q (q (w 0x2344343872b010a 0x15b454441158e66 0x222c1f38001022a 0x612f87d10f5e) (w 0x12ca08ac75d18e1 0x17f42d9856505ca 0x239c4588707010a 0x15ac0bec2c10dde)) (q (w 0x55c3e782db164e 0x133c0fc8769022a 0x1f5c3cd87c50f06 0x1f44659800104be) (w 0x10f419b85e91672 0x619b87d50122 0x10ac08ac4c707b1 0x72e21e8c03069e))) (q (q (w 0x15ac49f817d05b5 0x1e0c3e7815703f2 0x30b43e2817d8ed2 0x5bc3ea87d10396) (w 0x72e12f843d0002 0x1e6a0eec0910fad 0x72e0a781dd0396 0x15b413083d902f9)) (q (w 0x1e6c3e287690f06 0x72c2f380ed011a 0x643e887d503ba 0x244636814f087a) (w 0xe52076c0010a72 0x10ac2e483190986 0x287c2628c03069e 0x187421e87f5035a)))) (q (q (q (w 0x1e0c32d87ae82fb 0x5bc24381dd02fa 0x621e800101da 0x3b603989850179) (w 0x14640c085c3048e 0x1bcc3638693154a 0x1f520b7c7c7064a 0x170c076417d921e)) (q (w 0x1a4c0b7851914ee 0xc940be86f30d8e 0x1e6c3ea87c70ada 0xa1c3e887c50ed2) (w 0x10f448a861d0f5e 0x339429c8019029e 0x3b604887d70002 0xc94552810d081d))) (q (q (w 0x1bcc36387c50286 0x35c10485ef0e66 0xa1c3e887c70ada 0x18743ea800101da) (w 0x3b6000843d122a 0x13c4242889b1779 0x245467280ed1756 0x8e2000c43d0002)) (q (w 0x312a076c523069e 0x121419884170f52 0x3b421e875d18be 0x4342788b7a821b) (w 0x30741988416821b 0x10bc263816f973a 0x3b40bec43d16f6 0x43420188ef090a)))))) (q (q (q (q (q (w 0x1d9a076c001087a 0x148c1a7810d8c96 0x100c07680010e46 0x148c0864181887a) (w 0x604187889b0042 0x43620180ed0002 0x100c086843d1335 0x2d043258c7a821b)) (q (w 0x309c10583668303 0x60420b831b0b4e 0x24413f8489090e 0x10f42f380ed0002) (w 0x2dec26384c3005e 0x12140be4181821a 0x436000810d0302 0x2ef41148871082d))) (q (q (w 0x13c42428489110e 0x421e80ed021a 0x43630982dc81db 0x29624f80a50705) (w 0x35a0bec20708b1 0x6440dd418188e6 0x111c06c8b0b0e9a 0x12a43e681810f5e)) (q (w 0x6ec3a640d98f36 0x91a0d6c25f050e 0x153403d83391636 0x6b42f484530e9a) (w 0x1f1c1f8864d0a0a 0x1ebc3cd820101b2 0x1a4c25487cd0302 0x8ac2e640d98da6)))) (q (q (q (w 0x2404223844f0f8e 0x1f4437980d9040e 0xaea06cc4a90f9a 0x364399873f05c2) (w 0x11dc3ea81810f5e 0x12a425a84b70f9a 0x3663e487d70fa2 0x2b420d6c4b111d9)) (q (w 0x12a404a41cb87f2 0x7ac07e4095893e 0xd3c07984e281fb 0x173462f817b071e) (w 0xd3c36c41dd8a1a 0x1c320efc0f30262 0x17bc39986f30882 0x1fba105c43d086e))) (q (q (w 0x17bc39986c70252 0xae413682248253 0x77434a878d10de 0x4a440480d70f5e) (w 0x1d5c3f784410416 0x1ccc3438773088a 0x15b421e84370bde 0x20aa094c43d102e)) (q (w 0x63c531877d101e 0x22dc45886b10dca 0xfcc20486c30d92 0x1db408b87a48417) (w 0x45e10587510f7e 0xf7c5ad83bd0dc9 0x4a43e2811718ee 0x10dc2208445087a))))) (q (q (q (q (w 0x82c19287f28417 0x10f409487c5022e 0x45e21b8441088a 0x1f742f684370195) (w 0x28f2065c1170882 0x131c60e4117864a 0x4a621e8b7b085e 0x4fa105c61d0989)) (q (w 0xaf43e3413f8492 0x2c7a114c7c507be 0x8ae1fc826303f2 0x13543ce81870f09) (w 0x1f743f0876b0fb6 0x24fc3e742678fc6 0x312a15dc76904db 0x247a15ec50f0a22))) (q (q (w 0x271a160c6c31216 0xa9420b42db89e2 0x8ac3ab42a5886e 0x1ff43d188090f1a) (w 0xb761fc87c88457 0x210a17ac1ab0181 0x2bb217dc07900ee 0x2f6c15443138c42)) (q (w 0xcce04185fc864b 0xcd62ae83cb0721 0x2ef4217812102dd 0x20bc3f7416f886e) (w 0x139c65b812c866f 0x2e21a0c9790636 0x163448040b986c2 0x36418e43459972)))) (q (q (q (w 0xd5e28b873c81b3 0x3621aec56d1341 0x35c315873f0da6 0x28dc18e40d98fae) (w 0xccc39f86d30f92 0x14dc1a287d701b2 0x2d7a06cc1ab041a 0x11541a0423f847e)) (q (w 0x2c28a83348683 0x31fc6038256866b 0xd865d98992868b 0x1c3a026c3d70099) (w 0x2621b1c50b0406 0x2664e388a70242 0xd9e1958b41082d 0x4b21b6c4491561))) (q (q (w 0x622186c461061a 0x15a464941898a1a 0x894449821b0e26 0x26ca112c2b903f6) (w 0x11cc3e5426384c6 0x5061e881408573 0x12f210ec21d0ba9 0xdc6289838f18de)) (q (w 0xd3c21581d1085d 0xdce195841683a3 0x26721bac09707b1 0x5745cb4391990a) (w 0x35c31543a796a2 0xebe32283a98666 0xb061fb807d0581 0xa401583250235)))))))) (q (q (q (q (q (q (w 0x81c05080bc877b 0x4c141812f18be 0x2860338681074e 0x14ec1a584430111) (w 0x112c03383728113 0x46421740bd98be 0x29e41bc8b9e825f 0x143c2888b8686e7)) (q (w 0x1f3404a87c8874f 0x2a6054891e879b 0x118c2308a3900d5 0x1b4c36e87330e7e) (w 0x1ae1fc807b0706 0x35415881470351 0x2c3c01581610246 0xb5a0a3cb0f10c2))) (q (q (w 0x2b420b41618202 0x22cc3db40b38166 0x304216bc7d3187a 0x1f4c61e82d70722) (w 0x61216bc04708e6 0xa416b820f05da 0xb5e0a3800b01aa 0x69c63781c91595)) (q (w 0x33cc1c78513175a 0x23434c41c9828e 0x1a6c18b89cd118e 0xa416b8ca108e2) (w 0xb5e0e4814701aa 0xc5e650869b1779 0x22c41e680470f6d 0x11cc3ea88630e5a)))) (q (q (q (w 0x3540e482d7062e 0x11c216bc47d0052 0x8240c2812312a2 0x51c00581c905ae) (w 0x24b2091c02901aa 0x193c42441218242 0x1b6c1288c4e828f 0x94628784788393)) (q (w 0xb5e0848bbb002d 0xe461ef863f12b9 0x2fa1ebc28317e1 0x8c14940bf840e) (w 0xfae26b8bea8527 0xe8a1fbcacb09c1 0x271c45385330b3a 0x3144a6812a8747))) (q (q (w 0x3961e280e48257 0xb5a1e2c4e3161d 0x13fc08442d789fe 0x32e0658c6a881f) (w 0x34a060c08b0181 0x4e009828300ca 0xcd2032caff102d 0x123c4fc847d034a)) (q (w 0xb3406f81a281a7 0x37e24789f908fa 0x105a0d1c6a70651 0xe2415e85270bc2) (w 0x14dc29c80d70b9a 0x209c52b41a58412 0xca633e88408507 0xcd601482f30309))))) (q (q (q (q (w 0xe261a586051779 0xd42125c24b14ed 0x15fc4e3898b0a6e 0x164c0c4862686a3) (w 0x62613f802d0ca2 0x42630c82110211 0x2a72108c0d10555 0x62c3ea42ab8c4e)) (q (w 0x1a0c45886028317 0xacc3d783e713aa 0x15d43e789b70416 0x7e40ab83f9095e) (w 0x1e6c3b487830f92 0x179c12f84770f96 0x430a87d106b2 0x18740388453186e))) (q (q (w 0x1da21acc0910fae 0x1f1c44785790212 0x1e0c3a684870286 0x10461f98b308213) (w 0x141c20884870f8d 0x1e0c08487cf0ac2 0x1c43e887c5002e 0x4263e583590e9a)) (q (w 0x23bc1fc84af17f1 0x1f5c07684470f92 0x1c41ac874d0122 0x187423a87cf0a0e) (w 0x10a60cc88528837 0x22041bf837b033a 0x13c02b86fb14f2 0x1f1c43289690dde)))) (q (q (q (w 0x1584283841b0286 0xd643a687d10f8a 0x11d43e780710f96 0xdec214404f8c3a) (w 0x15142a3820306fe 0x4221bdc6fb0e1e 0x62c23b87af009e 0x141c208404f8faa)) (q (w 0x1d343c187cf0f8e 0x121c2af87cb0f8a 0xddc10588230c62 0x1f540c58359009e) (w 0x42649e86ba809f 0x62e10d83cd1065 0x1d343cd806b0f91 0x334c2a088b50882))) (q (q (w 0x1f343eb87cb0946 0x228c526406b8f06 0x87c3d3420b9472 0x191451c420b8416) (w 0xd5a10fc8010f42 0x82c3a48a4b0402 0x1e0a100c21f07e2 0x19b41e6820101d6)) (q (w 0x35c02f850d0f5e 0x1f5c3e68cd300d6 0xd043d0406b880a 0xf3451c882d16ce) (w 0x1b94368821b0a82 0x1b1c2028ac10e7a 0x1ac3eb89a90e66 0x143433642018f9a)))))) (q (q (q (q (q (w 0x33bc25187cb00be 0x1ebc560873d0402 0x80603587cd0fae 0xaac2c9819710c5) (w 0xfcc03585ed0112 0x101410080d70f96 0x1ac669818a832f 0x2144185406b832e)) (q (w 0x1dbc399805380a6 0x321443182650f06 0x1f2c4e581390b26 0x1f2441483f101ae) (w 0x4e63eb840501d6 0x1e0c59d80530edd 0x240c2b6873304ca 0x1f243e887cb03da))) (q (q (w 0x4e411f80d901ae 0x1f5c2f68405079a 0x101405783550f9a 0x2782029c53700d6) (w 0x2d7a035c73f0d8e 0x17cc06b8c0901d6 0x1ac3e54139880a 0x1ae39e88d10272)) (q (w 0x4e60358a630fad 0x1f2c06b806b0c55 0x1f5c20280530272 0x299427a40538f9a) (w 0x1f2c3e8818f0946 0x4e60a7816880d7 0x2734397418b80a6 0x63e02988630a1a)))) (q (q (q (w 0xaac1f6806b0fad 0x1cdc36386eb029e 0x17b40c5818f0e66 0x1ae02987cd080a) (w 0x128c3e581dd1385 0x1ac0de87cd0fae 0x14c20285ed0556 0x1f5c0ee88728317)) (q (w 0x32c0298405037a 0x1ac2f681bd0316 0xd743e8406b80a6 0x1ae3eb806b079a) (w 0x13a439e81070ce9 0x14f43e283db003a 0x29941ce8a230502 0x128c1f9806b00a6))) (q (q (w 0x17cc0dc86e30d86 0x1f5c39685ef080a 0x9ec657401d8f9a 0xacc00e8783020f) (w 0x83c361872d0be6 0xfcc02987af11a6 0x763e687d70946 0x30541598207020d)) (q (w 0x14c361872d0be6 0x128c00e829111a6 0x763e687d707e6 0x3ac3d781890071) (w 0x17b400e87cb01ae 0x760358053080a 0x182a029c09302c5 0x1ae431858b190a))))) (q (q (q (w 0x1f4464283910f89 0xf4c4b9812c8127 0x124a083c4e70f92 0x17b400e8047080a) (w 0x24447180d8803b 0x101429b80ae82c7 0x2c8c24d81d88313 0x2c3c2e68a2d005e)) (q (w 0x195427b84c3098e 0x10bc20385850eba 0x113c54e834b0112 0x740c4854102c6) (w 0xd720b1c5ed080a 0x1f440c4c7c9095e 0x58c18980d70f96 0x7404887d7080a))) (q (q (w 0x1ebc0f387d682c7 0x15b409e87148317 0x1f440fd80590b0a 0x1ebc0c58cb10e9a) (w 0x113c06c81631812 0x17b4202801d0122 0x7404880d90f06 0x7418985ed080a)) (w 0x2c7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9187559536327413792921),(1,3615944689498932527129),(2,2878016373708952977426),(3,981874339568910491),(4,981891931754954907),(6,873801142919995547),(8,64473561576999749432685049346540142616),(9,67707815851236310006440089),(14,136904231067733),(19,220457316237342),(22,1121524964774281385),(24,13020446739),(25,10256777031044749778965),(26,756674562896650293),(27,2089050),(28,1144037462735388731),(29,1540282755445907475),(30,5152348606313134148576962541961385),(31,106663500800149),(32,1139547609352544425),(33,139104932937947),(34,122609976205402),(35,2089179),(36,136905372737717),(38,544997684500242511),(39,16711950460),(40,572004986935435337),(41,77078208447371797643829400),(42,5050916743395823443886682949017725),(45,1794174),(46,129205838307517),(47,136904902926505),(48,136903694557337),(49,9335011870834148286613),(50,72543813863217157588418616),(53,1053952272357007457),(54,116558635663509),(55,1121519466746175657),(56,16980582641),(58,136905372377213),(65,119861129764959),(66,1030031402612367521627907743794),(67,873798943896707223),(68,118210990252185),(69,9187437917694850408601),(72,17114800353),(73,8855491107652941652062),(74,6510338135),(76,7933059328928870850712),(77,9187442419645075972248),(78,1017931175744962711),(80,557138307568846154461424722073),(82,106398090135932982180126741),(83,1531333834669989941),(84,314464276250868506788068753416),(85,1053937981793280162),(87,9187523502032635371688),(89,959374485185831063),(91,9408807868623234646169),(92,534850852836411352306643288212),(93,628948804444726303968747757737),(94,959377233696678041),(95,959370087005331609),(96,75263491484808258598011033),(98,12765570287405265018909),(99,140754200207561),(101,345768760524454973964797636377800978268285),(102,110513200980137),(103,107603031922717144818294820),(104,873801142920011931),(105,1139540463869141155),(107,136903896236219),(108,76776087826070365047169205),(109,968378385771700377),(111,9335011870833946943644),(114,9445872505652732403868),(116,563012083076833353),(117,1144051210724737205),(118,9187559536327413899464),(119,16980287578),(120,136903493230745),(121,1121524415018467525),(123,75263897380730225351139464),(124,8228234262303594733751),(126,76169337240741745947508885),(131,58492968973089610455292228757820784725),(132,124834024422115639682359330),(133,136903627448473),(134,140204712927419),(137,4685981960857706684457),(138,129207717585111),(139,1603340848153141321),(140,119857237680279),(141,76773726363573865208463530),(144,1004402784475480215),(145,120410818961567),(148,75263934274226620047212696),(149,29319919523413264909443097),(150,1540282755446382662),(151,8043753311867665350811),(152,15772172471),(155,3657476034313540700521077357980146257637900313),(156,136903627563177),(158,100067638968377),(159,1121513417486016680),(160,127558517252287),(161,14631469139),(163,29017208394613598349279262),(164,7379454317789807525941),(167,136903627563161),(170,1603410123627044949),(176,138551150149804),(177,136902687563861),(178,7822230218754163810345),(180,1121514516997546136),(182,5050879605194201894842310649634866),(183,616559127186155482906608713880),(184,136903627710617),(186,107603253139530841525674037),(187,69827377741884),(188,136905372737749),(189,8560307181926665838760),(190,1121499673590669460),(192,136904298946747),(194,70729171052474814881349786),(195,32644945142702160099057705),(196,963840147635183707),(197,1144046259231064117),(198,8375650571313321672852),(200,100066833662009),(201,1148536666665304238),(202,136905372377257),(209,14315051745353585434690),(210,1121524415018262709),(212,8633950029289935356063),(213,136902688022681),(214,572023679237087288),(216,32342234072452586625490969),(219,846777347407585433),(221,93696436884974090198638617),(224,12544168821176234745927),(225,1153060609002741947),(226,108310016311332),(228,58639728370867339409965204),(229,544989437089210418),(231,11437233557518980341782),(232,129207113539779),(233,9187446933141247565976),(234,15234949269),(236,846779546229661850),(238,75264303227131839737405608),(239,75264303290184433745428663),(240,1148557008972816567),(241,5152311451789907329214400867582106),(242,1878047777616207907),(243,1080956278068961333),(244,1517740015546105896),(245,98966449619093),(246,119861130461267),(247,11363577186163292930067),(248,626462949805720937454579925144),(249,72544109294885952004866184),(250,106394327572165626144997460),(262,9187559530828915974296),(264,58639912860837070832418975),(265,5192923328738889292980019365626036),(266,9187487471584670638175),(267,117661972283475),(268,1080992568462647392),(270,1693419983901974565),(272,102761830983068566870712357),(273,1032467685463210234991723560981),(274,762635143467024449317326225461),(275,1153060608600088757),(276,7822320269307241259095),(277,4543799557759349375721033817653310),(278,117110404980885),(279,1058470169394167970),(282,943387084621031516071843840062),(284,15168192693),(290,1121525513321898153),(291,11437553315291882373142),(292,117110270763157),(293,38386973832960382882734102),(294,1148557009912258747),(296,111064164892867),(297,824258248618221716),(298,66526561083465),(300,828762948696875158),(305,38386863026392951834222614),(306,4612172458870298001482),(307,4868357726709139735996823921557576),(308,100066833408057),(309,100065759666233),(310,1603410117788082217),(311,1080962877890748475),(313,92369178271801),(314,209465488687166),(321,77379517596600267466825823),(326,614082641722238621718240624804),(327,614073272288864169763793993876),(329,138553499271341),(332,572007186294095894),(333,16174801047),(334,66195846802872544347209876),(338,9187500984034565619860),(341,76776087826070365852590281),(348,15101239386),(349,1603410121479561269),(350,124808865423509),(351,208915598319661),(352,38386752472045791952150547),(353,25503342717),(355,1148536114761842847),(358,139101912670395),(360,9445872508402115453085),(361,1017931726775984291),(362,15772115127),(363,9187437916045381542040),(365,1157548813722493129),(366,14362042451),(367,314465182945350330044173852697),(368,210015244214319),(371,594271671789547818253552361522),(376,9408686257138100986029),(378,9187437915495692828825),(379,1135030266031079613),(380,12618009845614806229017),(381,26297014565956549695709207),(382,1121514519010992287),(383,5192925807338349787886167788314709),(384,8560181064094803370134),(386,1540282755446251587),(387,206720266993785),(389,337809559236395026),(390,57496047646922601267340164850164236306),(395,75264266333643692385353882),(398,12618536833298038194270),(400,17114685598),(401,4612122919273658540085),(402,7600905337914900496554),(404,164382223220766),(407,109964384469141),(409,210021352390783),(410,77077654918930103683768474),(411,4543789653634498269763649038598199),(414,1558297154224300058),(418,7600914343464887795865),(420,9187523508078002978985),(422,1153058408100339881),(424,9187559530829721444488),(429,140754199847065),(431,8080633275471568978074),(432,1153060608600088763),(433,227054654545955),(434,107603253436809653315608630),(435,65289853477496115269173400),(436,15772115125),(437,128650981294130),(438,1121513418694000809),(440,8707921672413096992955),(441,109415978015883250461712491),(442,129207046168727),(443,139104932552885),(445,8376902593699007173632020514570258),(448,896368328770778159954463834154),(449,1540284404982276118),(450,1058474020235149507),(452,9482775008695316816073),(454,8892389092256921264297),(456,508966138031095881),(457,231462901792818),(462,1531340431739732021),(464,8560307186327061455046),(465,1085491769440379081),(466,1053944579600883794),(467,124808999461015),(468,14094433986283285430399),(469,1144016572215894185),(471,75263528432337398898073713),(477,57496048243611211470866455578490322997),(478,9371792768990681841823),(479,140754199945385),(480,8560262141533687939208),(482,909835989534859443),(483,1148557009039925429),(486,15034138719),(490,1013431976379097238),(491,6936791018366443921556),(492,1925278),(497,1067452629435916436),(499,139650460467263),(500,140203504689339),(501,1148536116775346377),(507,628941248031101353738081099946),(509,118761551667348),(510,22972025781609006702493714),(513,1153058409375523029),(515,123709958054089),(518,12214247475),(519,1121496924610175112),(528,15772115107),(529,6198669020846197506101),(531,69825095983126),(543,1603343596932210761),(558,74961665957369359715467414),(567,1144046262452601023),(573,6936791021113813442668),(581,77380440019371244205277336),(586,495210171447647958633208520729),(608,27506198594956063894962201),(617,4464553463685130420277),(618,1053952271551668296),(620,140754602877115),(621,1144037465621479638),(622,123160269340830),(623,1058463023441027221),(625,909835989534924979),(629,12987016787982039982112),(630,1914091971287982153),(633,1121513418693976233),(637,98967322034233),(641,1058449279075893423),(644,846779546430947482),(656,1062978719843958959),(666,4169401061505367711817),(684,8670992136225057816730),(695,508966687920586770),(696,1144037465621479582),(697,122060086517846),(698,4169446090902021226537),(699,4169401059855831834697),(702,132507057873052),(706,136903694672041),(716,16175161502),(733,69827377856574),(747,1153061707239088311),(773,1657434621619306593),(783,139104395993269),(786,136904097587401),(789,210019204644991),(790,213859441066002),(794,218257487577106),(795,233103042428978),(796,224855362748446),(797,27985420396),(798,3449209),(803,1657447821597352044),(806,231453774987314),(809,217708537167902),(811,1148557009375371445),(812,7010586999661312336025),(813,1121524408843198517),(814,567647814427716996337675647043353148882962),(815,25692699203085725853958164),(817,3350807),(819,128657222557782),(820,1121500773102297254),(821,155585995964444),(822,136904366022857),(823,572007186294161470),(824,9371954918371161071774),(825,1765429197884588056),(827,3514715),(828,3252519),(829,3481897),(831,11363577187812761837597),(834,3416373),(835,3449141),(836,229253677752355),(838,15975132598552018321428),(839,3383607),(841,3449143),(843,3547447),(850,3383643),(854,7527113854721228750996),(856,3481929),(857,65305667790159304571541712855443718203),(859,15704498297),(864,3416411),(867,3449173),(869,26297272793357482698620953),(871,38386752472045791952150553),(873,3449175),(874,229254751731762),(877,13020618931),(880,1585377027581288542),(884,3023201),(885,3514721),(886,136903493492920),(888,544994935116857380),(889,3449189),(894,3416427),(897,6789217068525479542932),(904,136905372737689),(912,111230030895666736187408490),(913,118761551593629),(916,76170591758970140204040388),(924,1540300897656692806),(937,544997684500103224),(942,1044958823105355971),(952,123710025162926),(957,1603350194001715241),(969,226511610380409),(989,11363577185613537116185),(1007,107603032030833776471711840),(1010,11476992165),(1011,1860045475479511093),(1014,123153825914971),(1018,1153060608667295931),(1025,25704611965),(1033,136902688039065),(1036,954852741670437013),(1043,140754602934459),(1053,1860088912765796434),(1055,186926976655445),(1056,215509513912350),(1061,210015244214327),(1062,139104127639708),(1065,2804202360970796040210),(1066,25692477869176789232009237),(1067,1062978719374139562),(1068,1139541013624758459),(1069,16980336812),(1071,195720653922372),(1072,1925298),(1073,25503285373),(1075,93694961032856553415655449),(1078,186926976639058),(1081,128651384299614),(1082,140201558532283),(1085,12987079847173117665353),(1088,199019188805674),(1091,1121518367436087446),(1092,26374594578),(1093,102266796671027),(1094,76170997623372957215072426),(1099,136905372737752),(1102,968391031363518614),(1107,118211795820694),(1110,544997684567212088),(1111,8264825944947636494359),(1112,3383679),(1115,3416405),(1120,210015244476503),(1121,100617462030486),(1122,1148521271623344298),(1123,986406529182982294),(1124,15704399981),(1125,1720444883154198590),(1126,1153058408234655928),(1127,1121523864994226360),(1128,3416445),(1129,27717001310),(1130,20737679454),(1131,1121500773102297238),(1133,1139515171880214682),(1139,3416421),(1141,1013430327178879126),(1142,69827109306424),(1143,1153058408301519029),(1145,8523817022),(1147,1148521271623344282),(1149,15772180658),(1150,75263712913305982071062686),(1153,25502392433),(1155,1558298803491758106),(1156,210015244394575),(1157,3383639),(1163,3481969),(1164,14093884482798926389303),(1165,69827109306430),(1167,1540300897656692758),(1168,66527702040612),(1169,1603468390025469988),(1174,819753549076562071),(1179,264946674236744959268122492955),(1186,1603340847549161545),(1196,195720251088973),(1197,139104395993275),(1198,1657386792527863881),(1201,210015244525655),(1206,195720318378020),(1210,1585320401255981136),(1211,12987016787981838770249),(1212,186922815889476),(1213,186923084324937),(1215,11363446580124630458388),(1216,1017920730653180084),(1219,1585329197751713865),(1223,8523817054),(1224,1153058408234393753),(1227,11363464596172608782377),(1232,69827377856606),(1235,68727597834296),(1240,208915598811243),(1247,8191322749861524390040),(1248,8191327264457543295155),(1249,1080992568463392853),(1251,122060220833993),(1253,23019380830),(1254,15168135351),(1256,563012081533206601),(1259,216059739791394),(1265,140202699579566),(1272,554662427526912150489925845128),(1274,12617996332616565530703),(1275,16980385964),(1276,16980287660),(1278,131957302050973),(1279,104465886896278),(1280,210018935758907),(1283,71637488735172821102379162),(1285,199023081169003),(1287,1139515171880214698),(1289,69827109331035),(1290,8670825501939333439642),(1293,1153058407294771353),(1294,1053958868621434964),(1295,130306356609221),(1296,1720444883153936415),(1299,855786745484386458),(1301,7859159751647963676825),(1302,8560302678328850587844),(1306,855786745887121577),(1312,1711499815500619836),(1314,1720475121737252923),(1323,1144037465285902431),(1324,873797844385079445),(1325,98967321780281),(1326,1540282755714834454),(1327,140754200109209),(1329,210015244525659),(1330,1531273906789720089),(1331,210564865810485),(1332,139101912670389),(1333,140754200436920),(1337,186922681647181),(1339,11437553315291949621270),(1340,199019188805706),(1342,4685914399168258334775),(1346,1270046982970499095),(1347,968380583385440407),(1348,1711466822836781115),(1349,139102516650165),(1352,7932955736791659724953),(1355,999917878961954969),(1356,3468379745757912539161),(1357,14227824723),(1358,140754200223945),(1365,3136257265096450080786),(1366,968383333573910686),(1367,544982287914541075),(1369,20106297634198736015212106583418060828),(1371,118210990121110),(1372,1121524414548639941),(1374,118210990366873),(1376,229256563482677),(1379,1765480878152605755),(1382,210015244181551),(1384,66527030820914),(1385,1458275),(1387,136903694680233),(1388,139650796011678),(1390,1139513522209980564),(1392,1720444882751512638),(1395,1540284404982276166),(1396,117658147291287),(1397,4746613749671752969906445811007544),(1399,1387139475112747028),(1402,106663500800151),(1403,66527634800690),(1406,104466155389085),(1407,544997684500004920),(1409,7859159754946901352601),(1410,1941693),(1411,3137883),(1412,136901614280841),(1413,136903694655657),(1415,13020651699),(1417,1153058407294886057),(1418,1153058409979240617),(1428,27986362493),(1430,64079857656643871470452887),(1431,66528037658660),(1433,1657386792527847503),(1435,25302007933),(1440,878300893853974677),(1442,188572821504050),(1444,11437233557519181594646),(1445,16107151481),(1446,563012081667448905),(1452,1148520721666203814),(1455,25503334525),(1465,210021755043967),(1468,4685914399168258359346),(1470,131949516382244),(1477,999917878962151625),(1478,9335020892327054221465),(1480,9445872505651323117724),(1481,1153060608600137909),(1483,15101239468),(1484,8560307172580884021410),(1491,8634080632029593223327),(1493,968391031027835033),(1494,14698586284),(1496,1531270608053510173),(1497,139102516650171),(1502,1121518367436087494),(1503,136901614297225),(1504,544985588395606036),(1505,17114521783),(1507,855784546662473897),(1509,999917326454472854),(1510,8191322743263447990422),(1511,104465887043753),(1513,1974430),(1515,1827007),(1518,968383334110945463),(1527,1148536116775297198),(1536,93095110340545198871167012),(1537,15168192699),(1553,12214296627),(1556,206720401080441),(1558,138554573144173),(1560,16108044397),(1562,1532067),(1566,136351657132089),(1567,25503432938),(1568,986394983572717723),(1569,6936791021115222990996),(1570,1482915),(1572,968380584794800279),(1573,959373385405841557),(1575,7158138430403755819156),(1578,15168192695),(1581,8670969634170376544442),(1583,13020602547),(1590,1144046259231162536),(1591,8707921672961711890605),(1592,15772172475),(1594,195720250949668),(1599,855785096552530095),(1602,15704498285),(1604,4169446090902155468841),(1605,71335294344902343807885467),(1617,229255758569514),(1619,1080992565509857332),(1622,1715981419392180277),(1626,1121528813937500344),(1628,1153058409375260853),(1629,633900564011490943318269296792),(1641,136902687924377),(1644,16913350765),(1648,1121514518205505689),(1651,968387181864665239),(1660,83568722632727),(1663,1044959372189941918),(1664,1080992568463491272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d343e486cf0f35 0x1884245418f8f06 0x1bcc0b18154832f 0x65c3e889030e66) (w 0x32d20aac01d087a 0x1e0c14581e70cb6 0x1f2c06b802d0f5e 0x2443eb8155031e)) (q (w 0x1c44016c405003a 0xebc3e84155803a 0x2443eb81550002 0xb40b18405003a) (w 0x58c6568902805b 0x1840c541558fa2 0x1e0c0aa84530122 0x6243e54061803a))) (q (q (w 0x554000806101ae 0x7404887d70fa2 0x1863c18163080a 0x1820aac01d0e22) (w 0x892016c02d0b26 0x45c3c24189880a 0x1ccc37986870312 0x164c6428aeb1512)) (q (w 0x29ac3d7843d04be 0x58c20280d7112e 0x743108b1502aa 0x52208bc061005a) (w 0x5543e583f302c6 0xb400e8621162a 0xb63c1811700c2 0x1f44024c01d0092)))) (q (q (q (w 0x1f145a687c880c3 0x1f42030c06102c6 0x1240b187c513a2 0x29dc1b2411787e6) (w 0x52c596825f04f6 0x10143798693019e 0x58c00e80910fae 0x32140398049005a)) (q (w 0x5f407f8818819f 0x212c159879b1892 0x33c399873f1482 0x10ac0ee834f18be) (w 0x23ac25d8b0b0f5e 0x408b87cb01ae 0x2443eb8061087a 0xb40b18405003a))) (q (q (w 0x29640c640018092 0x1f1a00ec5110a1e 0x7e40e7402d8002 0x1862d589e28093) (w 0xdea067c20710c1 0x22b207fc6d5040a 0x1c9448b8b3313ea 0x4a08bc71d1216)) (q (w 0xc6c57f40138896 0x55608e83348293 0x1c7a06fc49101bd 0x7fc31a41639946) (w 0x62630881c282fb 0x95a0c5c0671885 0xbbc0db88f70232 0x2ab20c6c20904f2))))) (q (q (q (q (w 0x27fc05a81c901a2 0xd3c5ee8a9104ba 0x23c1078a970866 0x31245e6825c816b) (w 0x2184288850f0352 0xc92068c20f139a 0x140c2ae811b0796 0x63e46587d68237)) (q (w 0x1f7a0cbc6470fa1 0x245c39f86f30c16 0x13c4e141a98e82 0x6de00087d500e2) (w 0x2be29b8139015d 0x1bac4bc831b020d 0x1cfc3a186c70da6 0x1f34083c7c91182))) (q (q (w 0x6f6000804f002a 0x1cc0e1c4270f91 0x295c0de827f04b2 0x6dc4098537015e) (w 0x83c02787cb080a 0xb43ea41b78002 0x17b4027806e837b 0x6dc3e341c9837a)) (q (w 0xb5406b824d0fae 0x155400682ae839f 0x14d43ed41e78a26 0x80640087fd0fd6) (w 0x1f5a105c60f0bad 0x55426e41b7836e 0x83c61a81b70416 0x73c2f6804f01ae)))) (q (q (q (w 0x6de0de87c705aa 0x21ca065c0cb0fa9 0x1f24257820f10c2 0x5e406380ed039f) (w 0x86e0db87cb0fae 0xd420e7c1cf0fad 0x73c076814f002a 0x1f2c10d86210b0a)) (q (w 0x21ca0e7c1b7088e 0xb543e6821b8946 0x73e0e787d70f96 0x1e0a10fc3cd11a5) (w 0x8963b487d104da 0x83c0e780df0fa9 0xe6433540df836e 0x13a427380e3150a))) (q (q (w 0x118423186eb084e 0xfe446087430cee 0x2e9c33840e38946 0x10dc6248887085e) (w 0x173428782d5009e 0x73c0db820f01be 0x1f2c14880e281bf 0x1f344fc81b30fae)) (q (w 0x6dc06f87c9009e 0xb5a06fc1cf0faa 0x21840d741b381e2 0x3d408c825d03ae) (w 0xbbc10788c511ee 0x75c4308184835f 0x19a446b81190562 0xa4c0d7810102c2)))))) (q (q (q (q (q (w 0x37c1778091041e 0xbc40174101986a 0xd841e881550596 0x404307820b13f2) (w 0x37c0db820f186a 0x83c63f818481bf 0x46613a88628203 0x143c620810105b2)) (q (w 0x173402387d70a22 0x10c3ea83cd041e 0x6dc06f847301be 0x2ef417580f88203) (w 0x6dc06f812311fa 0x173408088cf0a46 0xf0207cc20f036e 0x93c0178c4f082a))) (q (q (w 0x310429b8a2705d6 0xd9c5df820f0246 0x112406f8bad003e 0x3e413d8281036e) (w 0xf3408c4101986a 0x1f5c18b84730233 0x55602187d5008e 0x7ac23982a50231)) (q (w 0x1f5c16c82eb02aa 0x83c0db85cd008e 0x10c3ea81010502 0x46607c827b01be) (w 0x9740a2850f1881 0x46407e82a515d2 0x40407c828104f6 0x10c10781b70b9a)))) (q (q (q (w 0x83c08c835f01be 0x4c206fc0df036e 0x37e10780df11f6 0x3e6091804715b2) (w 0x47c07ec32115b1 0x37c21084df189e 0xfea080c20911f6 0x11341fd4119886e)) (q (w 0xd8208fc119013e 0xafc07141458c1e 0x8d43e687830f92 0xa44223844d079a) (w 0x38e06f87d70faa 0x15b41fc84af04c9 0xde40bc87d10f92 0x1f5c07187290f96))) (q (q (w 0xe1c188838b10ea 0x40407c87cb05b2 0x1f5a071c7d518e2 0x3f42af82f30b76) (w 0x37c3ea80e30aba 0x23ec150851305b2 0xb7423040e398e2 0x1b042fa855d06f2)) (q (w 0x295c3eb86010e7a 0x38c2438361028a 0x144c07c87cb05b2 0x38e63888fb0542) (w 0x37c07182fd01f9 0x38c151886081c7 0x3e60d38bac81c7 0x3f61fc8b45083d))))) (q (q (q (q (w 0x3b4215846d0525 0x40621b832b061e 0x4040aac34f0789 0x2bf4012884d0afa) (w 0x2c142e68c03055a 0x153c1d985530aa2 0xc54097410181c6 0x172c5878c6f10ae)) (q (w 0x4be0d382a9055a 0x4bc14f88fb18e1 0x58607184370202 0x4a405984f10bcd) (w 0xc5424c842f0856 0x2c3c637885700ba 0x37c0b08a270b96 0x4bc16581a70046))) (q (q (w 0x17607184370202 0x172c587831118dd 0x144c1c38c8a8167 0x552094c03f11f6) (w 0x9447d832d070e 0x1564601412f80ba 0x4a40978155961e 0x38c02e80250232)) (q (w 0x15c202ec1010842 0x11fc5cb8193011a 0x5bc290842f0856 0x144c1958311061e) (w 0x10dc391801f0042 0x8400681548043 0x37c210810100ba 0x70c3eb400d81c6)))) (q (q (q (w 0x1f2c00680730b46 0x4942d2802e8043 0x842d1805d89b6 0x7c0068b9701f6) (w 0x144c2ae80f90a42 0x2bf200fc0e302aa 0x7e071801f0ab6 0x3c43b4826112fd)) (q (w 0x7dc06f879b0f06 0x1f5c25788d50412 0xdc43e487cb0122 0x1f22010c8fb001a) (w 0x28544fc40fb801a 0x215a080c3610bee 0x223415640f981f2 0x39c42941258a26))) (q (q (w 0x1094231850b00fa 0x1b4c32686c10372 0x1cfc39e89a102ee 0x1e6c1fc87d50bfa) (w 0xf142d183390fae 0x156c0128397065a 0xf3407d8125034e 0x12c5a080210202)) (q (w 0x7dc181800d01be 0x1f2c00f88fb0412 0x39e071815501f2 0x1bac39c84e90ff9) (w 0x17f439f87430da6 0x168c3eb805d024e 0xe1c29083c50672 0x23ec07184130932))))))) (q (q (q (q (q (q (w 0xf3406f8513013a 0x17607c87cb001a 0x27619680b30049 0x404223844d00b9) (w 0x7c073809d082e 0x7e071815511f6 0x7c2a98b050559 0x245c0cb401f81c6)) (q (w 0x12644d0805a80bb 0x268202dc7d5079a 0x24423987d70106 0xecc42687d500b6) (w 0x34071855f15fa 0x16e00f88fb054e 0x105c02580211681 0x15741888209088e))) (q (q (w 0x23ec153851300b6 0x2c1c2fe4021803e 0x5143eb8a5708ca 0x843e5800d0932) (w 0xe1c1bc80f90186 0xa9c289805b0aba 0xa9c57e801f11f6 0x31c400f80e311f6)) (q (w 0x10cc222892c801b 0x172c0f3401f8856 0x2ae46698b988043 0x138a02dc4e3143e) (w 0x20e1a78625143e 0xcdc4c3803b0cb9 0x27636084630f92 0x16c10083390cdd)))) (q (q (q (w 0x1bac3c1809d14be 0x1cfc39e87430da6 0x7b43e88a570c06 0x1c406f879b0522) (w 0x84070858106ee 0x154458783030842 0xab41f487d705b2 0x17d407a88590aa6)) (q (w 0x3406b87cb109a 0x35c1fb808280b7 0x154c2a88b0f001a 0xf441e7801e8107) (w 0xfa402d80830056 0x216406f8553055a 0x842e6884d01ea 0x7e2108859109a))) (q (q (w 0x8630783e90c19 0x3406b849d14ae 0x20e1bb878280b7 0xff449189cb0cb9) (w 0x2ec423083090736 0x22dc36086d512f2 0x1cf41d4409d91ce 0x1f243b482c1013a)) (q (w 0x16c0f682910f8e 0x37c3cd808303f2 0x3406b87cb0fae 0x16e006806f0b46) (w 0xd3c0e885db1731 0x27600682148107 0x127404e80210fad 0xfa4030860c8043))))) (q (q (q (q (w 0x9844cb40618c1e 0x1a1c3c1876903f2 0x17f406f879b0e7e 0xddc2fc806f0566) (w 0x16c03087d7003e 0x193200fc021001a 0x14143c181f90286 0x2740418c02813b)) (q (w 0x7c03785fd0e7e 0x1e6c21083770042 0x16c03087d701be 0x1f1a00fc00d01ae) (w 0x1f54006c001001a 0x34027401f803e 0x32243b4400d803e 0x343c187cf0fa2))) (q (q (w 0x1c406b87cb07e6 0x1f1c00087d506ee 0x7e0e480df0f36 0xb6424e860d14ad) (w 0x141c03d822b01fa 0x1e343fe875703f2 0x3406f879b102a 0x127414140218f96)) (q (w 0x1f244bb87d080b7 0xccc3e287430dd6 0x10c3e580710fae 0x13b431b4061801a) (w 0x1d643a785070ac2 0x1a84174406f8fa2 0x4d4081816b0cf2 0x9040248b4909ba)))) (q (q (q (w 0xbe407e86d70d2e 0xa441fc806f00f6 0x1f2c243807102fe 0x17ec020800d0086) (w 0x3c406f879b03f2 0x209c3e48783003e 0x31c010805b00c2 0x121c07880df027a)) (q (w 0x34021801f0082 0x193428387588043 0x1f2c3e483f905f2 0x1e0c024c1f90da6) (w 0x10c199873f0f9a 0x1e6c30787d7001a 0x121c020802101be 0x1ff2010c01f01e2))) (q (q (w 0x2d24024c049115e 0x1ccc09e87830d26 0x1e6c3ea8c850bde 0x1092030c00d01be) (w 0x141429783390092 0x7e43e483f90c9a 0x1ccc36983cd0a72 0x32142f7806102ce)) (q (w 0x843ea800d0f96 0x37c3cd801f01e2 0x1e2417c87468093 0x1ccc36980490f1a) (w 0x343e58c850bde 0x37c3cd80210faa 0x3402f801f01e2 0x186006805e8093)))))) (q (q (q (q (q (w 0x1cf44688021187d 0x1f5c00680610666 0x5ba024c0490122 0x46420b8331061e) (w 0x25743e84061886e 0x17439a406f8f8a 0x20e642805d8bde 0x34048859b0712)) (q (w 0x12420180210faa 0x189a04ec01f0a72 0x14e420180df007a 0x5e4076403d803e) (w 0xf600f803d0167 0x78c0ec84f105ed 0x17c0ea8af5023e 0x229c0e985cb074e))) (q (q (w 0xf43368099138e 0x840248403013a 0x7c078800d01be 0x111c04140218a72) (w 0x2c2c27981950faa 0x7c006802106ee 0x173415e80608043 0x12617c874c807b)) (q (w 0x18ec368805f8f92 0xbd43cd820d190a 0x1f5406f8021003e 0x166c00680470f96) (w 0x24a041c7cd06ee 0x20c01e800d079a 0x1f54104859b0f9a 0x37c00f82f506ee)))) (q (q (q (w 0x3410d403d8042 0xddc01e87d50fae 0x143c04f829c8107 0x173461a8403057a) (w 0x20c3e58123034a 0xf403a86270f9a 0x8400f82f50412 0xf61bb87d501be)) (q (w 0x15cc3e4801f0166 0x1f5c00f849d095e 0x1f52041c03d0122 0x2443eb808310e6) (w 0xae40068377007a 0xcca01ec01f007a 0x1f5c006804f1006 0xa2a041c1810122))) (q (q (w 0x3b4049c6ed02e2 0x8401e808302f2 0x1dda041c0df003e 0x1e4440f8801030e) (w 0x17f40d487d08133 0xf401087cd0946 0x24c3eb800d0106 0x7c01e802101be)) (q (w 0x1c840ba87908127 0xe2404ec7cd0c16 0x1ccc39a86f3122e 0x93426c87d50bde) (w 0x20c01e80210126 0x1c1a049c01f001a 0x1f54010809d1652 0x3402182ab007a))))) (q (q (q (q (w 0x24c3e580470106 0x239c383806e813b 0x10c15587cd013a 0x20c04987cb008e) (w 0x7e41c94093801a 0x17bc1fc87330f06 0x3406f879b0f92 0x1f2c04987d5007a)) (q (w 0x11c43987d6813b 0x343ea83cd013a 0x89204ec0930106 0x295c2fe873f0de6) (w 0x20c01e80210fae 0x3404e80430126 0x99c1c88098813f 0x183c063805b0f9a))) (q (q (w 0x27402187cb013e 0x3406f879b0126 0x20c01e8021003e 0x1da43bd878280b7) (w 0x1ccc37980210f9e 0x16c03887d50bde 0x1f4202dc00d007a 0x2ecc00f40838576)) (q (w 0x3402d8c850faa 0x1cfc3798082803f 0x1f343eb84a30bfa 0x17e465387cb0c1e) (w 0x1f5402780710086 0xf4010800d190a 0x3600f805b0abe 0x2aa00fc329033d)))) (q (q (q (w 0x158c02e40218276 0x2440068c6c807b 0x16c584835080b7 0x6ec594869080bb) (w 0x1e6c02e87c90e9a 0x2443eb827b050e 0x16c00687af009e 0x97c376405b8dda)) (q (w 0x4fc0c8405b80b6 0x2443eb826f0182 0x17602d800d0f5e 0x2104444820316f1) (w 0xcec03b807905f6 0x144257866f0532 0x1ebc04887d707f2 0x1cc0544051801a))) (q (q (w 0xb6438188d70096 0x9ec02882070136 0x12bc1fc82df0f36 0x3043a6800f0572) (w 0x1da42b6826f0226 0x1743e887c90f8a 0x13c00687af01da 0x3e02d80910fae)) (q (w 0x1a4c56088670e8d 0x1f2c570873f0e7a 0xf9c445825f08e6 0x6cc56b80f10f36) (w 0x1f5c027800d0f5e 0x2c2c00784470122 0x3b2028c447001e 0x14e42f187c905b6)))))))) (q (q (q (q (q (q (q (w 0x5e40078051088e 0x3e02780010f8e 0x1d43ea404f8f9a 0x8e202dc07100a3) (w 0x17621b850d03a2 0x1e6c3e781b10e99 0x25400687af00eb 0x1de09f87cb009e)) (q (w 0x183c3e889b10fa9 0x6543e788c10fae 0x234439f8077077e 0x13c1c186d10da6) (w 0x33e43cd40778f96 0x230c09f407980ee 0x1de03b807300f2 0x1e604580f105e9))) (q (q (w 0x8ba03bc00d00ee 0x1e420c82070136 0x20e03b850d001a 0x1ccc024c6d30091) (w 0x1e402787d516be 0x20c3cd800d0f96 0x2464024873e8117 0x22c113860f0fae)) (q (w 0x3403c804f0f5e 0x20c3cd80770f96 0x245c037404980b6 0x189c5b980c70e82) (w 0x1f5c0278043185a 0x1f12037c00f008e 0x11f44c38627018e 0x29143a186eb0fa2)))) (q (q (q (w 0x10643d7806f019e 0x3c006804f012a 0x16c02480470fae 0x1e6c67c824a8093) (w 0x1ebc12f828704f6 0x1be3eb804f001a 0x12402780950639 0x1de39f86d30832)) (q (w 0x32ea041c0cf0085 0x106400780d90c4e 0x1be02480eb00de 0x1bc04180771489) (w 0x13c04a800d0f5e 0xe12037c0470fae 0x7d203bc04301e6 0x22e5cc8339025a))) (q (q (w 0x17dc0fa883f07ad 0x317c03b808b10b6 0x11c0758c450b9a 0x10c2868b930356) (w 0x1b4c363804900de 0x29143a186eb0e7e 0x1f5c00687af001e 0x1be0278095008e)) (q (w 0x234403789030fa9 0x13c04a8a450e7a 0x1f443eb800d0f5e 0x1be024804701d6) (w 0x12403780830379 0x762e5801c80df 0x1f2c0248229009d 0x1f440d5807780de))))) (q (q (q (q (w 0x1064083408380e2 0x22e0278537012a 0x183c2d18cb900e9 0x1ebc04a808b0fae) (w 0x13c29b8083001a 0xc3203ac06f0f96 0x1f439e8a7d0d82 0x272c48f85fd0f36)) (q (w 0x179430787d70756 0x25403a8b09002a 0x1bc3e581ed009e 0x1064041800d0f5e) (w 0x12403b853706aa 0x1c43e880490f8e 0x1f24024c049037a 0x1bc02d820c80df))) (q (q (w 0x1ac027405b8356 0x5ec43040758fa2 0x16c3ea80750a1a 0x233c3e3407580a2) (w 0x1f540008075050a 0x1f442d1806a80eb 0x1f54027805100b6 0x20e4588a0080ef)) (q (w 0x2d7c00687af0e5a 0x1443ea80770fae 0x1fcc0ee806a80ef 0x13c0658627119a) (w 0x1dc13d87d50002 0x14403a8539001e 0x4fc029405180b6 0x6403b80f700a2)))) (q (q (q (w 0x16c00780750a72 0x182024c0490f92 0x10dc46688ef045a 0x1c40068079041a) (w 0x182a028c06f0092 0x234c38240539192 0x10c3e584a300a6 0x1c403c820d009e)) (q (w 0x14430787d700de 0x1bc02e800d0092 0x168c17f87c680a3 0x1bc0ee87cb009e) (w 0x1f1c29a87c480b7 0x16c30787d70946 0x14402781dd0f96 0x1bc0248071041a))) (q (q (w 0x10cc24e86e080b7 0x1a4c375824700e6 0x59c1a7873f0e86 0x1f5c0f98c5f1096) (w 0x168c2d385cd0f36 0x16c142853902d2 0x13c00687af0a1a 0x124038820d002e)) (q (w 0x3c680401780de 0x1bc038820d00a2 0x1b8200bc049002e 0x1f2a02dc0530dd2) (w 0x17602184d510f6 0x29f406280c90add 0x1f1c25183f3067a 0x182c02e81dd0f96)))))) (q (q (q (q (q (w 0x1d0c36089170dd6 0x1f5c425873d0e82 0x42c0a7860f0f36 0x14400b89910356) (w 0x124027800d0f5e 0x12403887d100de 0x12630781bc802f 0x27041a181211139)) (q (w 0x3a43ec405198be 0x1763ea8c2d0002 0xf343c18a671489 0x5c007800d0f5e) (w 0x3403887d500aa 0x1f1c00b81b30fae 0xe403887d50002 0x343d78017001e))) (q (q (w 0xf3402d40558b36 0x154027800f0fa2 0x108c3c1405b8b46 0x13ec30787d50fa2) (w 0x1ebc02d8813018e 0x16e02a8017001a 0x1ebc00780170071 0x16e02d8061801a)) (q (w 0x6ca035c3230fa9 0x16e02d806f802e 0x1c613f85390601 0x1f3a03ac0170f05) (w 0x168c2318461126e 0x1f5c15a814d0d4a 0x4ac36584c10d86 0x1d343b4839d04de)))) (q (q (q (w 0x15422f81ed012a 0x7ec00b84fb009e 0x2c4c3e4800d0f5e 0x1de409805b00ea) (w 0x33400185050691 0x15400b874d04de 0x1ebc29b807503f6 0x16c22f81ed001a)) (q (w 0x1f5403b860f0fae 0x1f1c409805b005a 0x914030400380b6 0x1f1c00087d50086) (w 0x16c00187cb008e 0x1f242bb87c48007 0x18402387cb0fa2 0x115c2c28055009e))) (q (q (w 0xb6001805b001e 0x15400785a31385 0x295c337820080eb 0x5042378c5b0f96) (w 0x14a41e7835305b2 0x2c4038825b0672 0x14e40b98585081e 0xa0403a87d700c2)) (q (w 0x15400b800d005a 0x1f1c02d800f0006 0x1543e8400380b6 0x14340e88c54805b) (w 0x1bcc15d405b886e 0x16c3c180530e12 0x541a88017009e 0xc02a814f00de))))) (q (q (q (q (w 0x4da016c7c7005a 0x245c35885b7056e 0x197c0a984a1094a 0x130424a86c907be) (w 0xe743e2876900b2 0x343d781fb0e9a 0xfcc00b84fb080a 0x7ec1734053809e)) (q (w 0x101405780530f22 0xb4001814f0272 0x343d7801700aa 0x33fc04b88c680a7) (w 0x143409885a5069e 0x1f5402987cb0086 0x14e001802d0002 0x1da202cc1df0085))) (q (q (w 0x1f2c1f987c502ca 0x43ea805300b2 0x1014057814f0272 0x1e0c0018017005a) (w 0x10c1554003802e 0x143404286d50286 0x1104445816d0a0a 0xe4670813d07ce)) (q (w 0x343d7879b0fae 0xc00b8055001e 0x3c2a080ba805b 0x1ebc01c802d00aa) (w 0xb600b800f001a 0x43ea860f1539 0x31a000c02d0f8e 0x601680010712)))) (q (q (q (w 0x46420b89810661 0xc00b800d054a 0x1a32016c4370002 0x55c01686f90096) (w 0x3444585a30576 0x1da413080550fa2 0xc3cd80170f06 0xf43e7402d80c2)) (q (w 0x14e43ea80bb0b46 0x3c3e8802d0082 0x84a016c00100aa 0x3c00680398c1e) (w 0x11c0168055002e 0xf601685a3037a 0x1f5c00680830f5d 0x1b0c05340418006))) (q (q (w 0x42c3e387830082 0xb40008017007a 0x3401c805c807b 0x15400b804f001e) (w 0x168c023802d0002 0x15401e87d100c2 0x15d42d187ce8003 0x1e0c3e4876907f2)) (q (w 0x400187d11116 0x11c3e58055002e 0x1eba016c061001a 0x5c3c1800d00d6) (w 0x1f441ef800f079a 0xe6027800100aa 0xb401c860f06b5 0x286c1b680488073))))))) (q (q (q (q (q (q (w 0xb414480390f8a 0x1f141e689868073 0x1f440168cd3007b 0x24643a186eb00aa) (w 0x1ebc00780390fae 0x13c00087c9001a 0x1b8201cc0030f36 0x1f2c1c186d30dce)) (q (w 0x1ebc13187d7008e 0x3c1e68783001a 0xc3cd807b002e 0x43e480390e9a) (w 0x1543e8804f06aa 0x1f5456086d08083 0x11c3e5860f0706 0x1f1c1a682630fae))) (q (q (w 0x1ec02087c51532 0x1f241e680390e9a 0x1e6c000802d0f06 0x3c02780170006) (w 0x1422000c00d0f5e 0x2aaa001c2c50342 0x36204840b00ae 0x1f4a007cb0f0421)) (q (w 0x242c52e40178002 0x9ac3e9402d8e3a 0x72c3e440398002 0x10e00085428083) (w 0x18a2024c00108b5 0x4146404f8002 0x156000845c80a7 0x30f202bc001051d)))) (q (q (q (w 0x11c43e540018002 0xd3c5eb843280b3 0x5cc12c825b0db6 0x258c3e4405b811e) (w 0x168c1b5405d80b6 0x2d641fc87af03f6 0x1743eb80470f96 0x1c74458805b0f92)) (q (w 0x1f343a681730ba2 0x412f878304e2 0x7843ea405d94b6 0x1c7c2838ac10f9e) (w 0x1ebc0fd85d115a2 0x11c3e58b5907f2 0x18602d87c902e6 0x96a035c4770f95))) (q (q (w 0xb6424e8a3506e6 0x23042ff85fd0f96 0x1c7c38e86fd1162 0x1f3c5e987d10ba2) (w 0x16c3e4817307b2 0x9c43a680610fae 0x452d805d0f06 0xb64479406f84be)) (q (w 0x1f5c0b9806f0cb2 0x1e0c138874d00c2 0x97c0008a5b00ba 0x18628882d28003) (w 0x1ab202dc27d00b5 0x114405040238046 0x11e023818c80df 0x197a028c0bd00a1))))) (q (q (q (q (w 0xd3c5cc40718446 0x1f2a005c50f0016 0x13343e54075871e 0x1e624087ca80ef) (w 0x1f2a03dc0d50f95 0x31043e540838906 0x22e22f80dc810b 0x22047c45f0729)) (q (w 0x117c003400988be 0x24622f84e0800f 0x142009c06f0025 0xfc45684051886a) (w 0xba037c7c90f8e 0x24e21d87711716 0x17142a5829708cd 0x25637e86c10b8e))) (q (q (w 0x198c040803b08c5 0xedc1fc833f0d56 0x16bc163802e8077 0x96400e40818b5a) (w 0x143c1038279010e 0x474045401d8a22 0x746248054810f 0x1dc017401d8a1e)) (q (w 0x75402a8045808a 0x214011800314b2 0x20c03c850f004a 0xe1048c450b9a) (w 0x8cc11b82770fc9 0xb2450788db00da 0xa401083bc8047 0x14240ec80208053)))) (q (q (q (w 0x7e0e6801e8043 0xc62004c009007d 0x1af201fc50f069e 0xfba03bc3e10c6a) (w 0x541b783ad0786 0x10d45d5834b138e 0x2161d0842a802b 0xaea04cc32b04a1)) (q (w 0xc1c38f87d111ce 0x205204dc783002e 0x87428d406580ca 0x276379863d0c9a) (w 0x5a04fc269002d 0xb2458140a18ba2 0xf9c1e6891a814f 0x29c00b80a98bf6))) (q (q (w 0x27c5c6848704be 0x19cc27540ab8072 0x1b043758889018a 0x1c9c02083f90fa2) (w 0x1fc03e823d0e3e 0x2843d780370cae 0x1f243e6879b0f8a 0x29c00980a30fae)) (q (w 0x2e3424383cd04be 0x4e0558039013e 0xda020c2cf07ad 0x1f5c3e480a1005a) (w 0x97c05380130152 0x27c2438b8d079a 0x9ca009c0170072 0x8c4034802502ba)))))) (q (q (q (q (q (w 0x97c53480bf0466 0x123c00b8013040e 0xb61788bee8027 0xe34029806300ad) (w 0x89c2fb89f90412 0x283a029c57b01a6 0x1ff2031c6fd1416 0x2092034c8cb15c2)) (q (w 0x239c458806918ea 0x1f62ec871f0e3a 0x1fe3eb88c10f91 0x15a04fcc2315ed) (w 0x26fa02bc23702ba 0xfc047802b0792 0x8dc0ad80568057 0x1c744588a62807f))) (q (q (w 0x176407787cd0fae 0x15e0098487002e 0xf9c38e88b1031d 0x1f32051c7cd0ba6) (w 0x1c9c37587d1007a 0x195c243803d8bb2 0x29e02b80170026 0x3bc15e802b0471)) (q (w 0x2a6053832f091e 0x29c05482070101 0x5243e740a980ae 0x12602487d1082e) (w 0xac1a7841303e1 0x317c024848f01de 0x27e400b8013007e 0x2a424380570cae)))) (q (q (q (w 0x81c618847a8057 0x5c054802b0093 0x1f22015c0570cae 0x2c19840a995ce) (w 0x10402180a71756 0x195c0158067017e 0x2e24789f900ae 0x5c00980530145)) (q (w 0x121c113804f01de 0x1434117402b8016 0x160c069802b040e 0x1662015c00b13f2) (w 0x10e10481a7077a 0x1c7445880690fad 0x15e1f380538bb2 0x10e42cc808d13e1))) (q (q (w 0x10400c804300ae 0x13c0158067017e 0x3bc24380170026 0x27e400582270922) (w 0x642d1800a8033 0x22c403f80ee8017 0x92400b8c290e3a 0xaf429d80848033)) (q (w 0x2c21a834b002a 0x5415e83a2802b 0x2c2438019082a 0x17f425187fc802b) (w 0x175438e88b11182 0x121c00b80130fae 0x474048401981de 0x22742168c4f068e))))) (q (q (q (q (w 0x8dc01f815b1892 0x10d420b832b18be 0x121c07789f90032 0xf9a00ac00b002a) (w 0x229a00cc2d9141e 0xcac00c807d150e 0x27e40ad84170636 0x28ac3f2814b01de)) (q (w 0x112c05e84870316 0x4c00a8067017e 0x1f3200ac00b002e 0xf2c047402b80be) (w 0x311462580990083 0x54005848f006e 0x944020803680af 0x123c01f8c5f0656))) (q (q (w 0x15c00a800b13f2 0x195c00b80570092 0x71420b4015802a 0x2f4515814b15a6) (w 0x5c00a80670896 0x17c3cd40158016 0x1063c9890b0f9a 0x144c02080510b99)) (q (w 0x3bc00580171896 0x89c2fa80d3090e 0x242c0154041802a 0x1443cd85d90e3a) (w 0x5c0098041007e 0x121c4fc80ef0016 0x2e2015c015019e 0x21c04584310222)))) (q (q (q (w 0xcac0298a87189e 0x13c0ad84170086 0x121c07789f90922 0x89c00b80130032) (w 0x8dc3f2844b017e 0x2f40c5801500ce 0x241a00cc02b0016 0xe0c0398c4f0186)) (q (w 0x1b0448587cd0f92 0xdc2ec871f0e3a 0xfc2d580b6807f 0x27e40ad84170656) (w 0x2f411b8019090e 0x5401580670896 0x2a2c00b80130016 0x4e00f88808017))) (q (q (w 0x5624387ed01dd 0xbac1768c491795 0x664e680d10a1e 0x121c00a805d11d9) (w 0x6200ac0170016 0x1f5a00cc9cd0a22 0x62401e4015802a 0x2c243805d002a)) (q (w 0x121c1e6401f802e 0x45c0ff80048057 0x19410c8af7060a 0x242c20e8817102a) (w 0x175438f86890e3a 0xfe41aa81890b46 0x11a2002c0370ffa 0x61401880c30616))))))))) (q (q (q (q (q (q (q (w 0x273417789ff0a1e 0xdaa018c037041e 0xd543448031081a 0xfe420e871f0d82) (w 0x1c74485838300e6 0x16bc2d180370baa 0xac3c1801f000a 0x121c005805d002a)) (q (w 0x1f3a002c0170f92 0x168c00fc7d10ea6 0x1f143e687d107be 0x2c243805d0312) (w 0xd0c1e2402b802a 0x23c0168b0f0656 0xb341f5803713f2 0xd0c007402d891e))) (q (q (w 0x108430283210856 0xb3443a802d06c2 0xac247843507d6 0x1600b8015000a) (w 0xfe43d787e70f9d 0x1400a8783006e 0x121c02e85d50e3a 0x68a007c7c90016)) (q (w 0x7c31683dd07be 0x1f3c5be8aff02a2 0x10041ff87cd0fa2 0x101402e888b06d6) (w 0x5200fc783006e 0x3c5e1801f0b36 0x2c2438005002a 0x142d18014800b)))) (q (q (q (w 0x7f40be4005802e 0x20640368a068017 0x2ccc0878012801f 0x1f1a009c5fd0bfe) (w 0x22c40094015800a 0x5640a886fd122e 0x1bc438f87250e3a 0x141c00fc0010ba6)) (q (w 0x29ca015ca1d0f0e 0x954035402d87e6 0x1aa018c0050f8e 0xc43e2403d9182) (w 0x18c38f4031802e 0x1f4447985d105b2 0xfe00b87d70f9e 0x4a015c02b0fe1))) (q (q (w 0x27437f87090e7e 0x2df428381fd02b2 0x1f3c3c183f115ee 0x1e22020c7d10f8e) (w 0x1ffc4008667003e 0xa4400b87d70082 0x7e01f80051862 0xfe3fa84f1080d)) (q (w 0x28b4003853b02bd 0x941f283b100d6 0x82401081c70052 0x8601f89fd0592) (w 0x8c400780ad156d 0xfc4fe802115ba 0xc400f82c90412 0x2b641584021800a))))) (q (q (q (q (w 0x2c3c57a8c4903b6 0x131c3b8875d085e 0x10ec20380610a76 0x79400940298696) (w 0xfe014809a8027 0x2bfc4848327028d 0x8401f4041915a 0x58a00fc031003e)) (q (w 0x1bc3d785d1052a 0x1f443e7850711e6 0x1f5c00b801f000a 0x2f1c04b80928043) (w 0x10412f827304ae 0x81c16c82e301b6 0x139431585ff05c2 0x60c0f4403f86aa))) (q (q (w 0xed40cd819907c2 0x29e444085b30b6a 0x245c4ac896d0ba6 0x1d04379863d0dfa) (w 0x1ebc01f873f0e7a 0x1f1c3e787d11862 0xf8201fc35509ca 0x1c741cf831f0212)) (q (w 0x23b457f81510772 0x141c37888ad0ba6 0x30c400087830f5e 0x13943e387cf0fa2) (w 0x5c3eb803f06aa 0xc4002801f0042 0xc7c110851c803f 0x22dc47386d50016)))) (q (q (q (w 0x22c401e400b87e6 0x5c3e485d10e3a 0xdd41ea40218fae 0x7bc444403d822a) (w 0x1da43c181570016 0x1f1c342802906d2 0x2104329806b000a 0x2b342ff85fd021e)) (q (w 0x212c3d7806b035a 0x1c74458871f0f36 0xc400f80210ba6 0x7c010803d0fae) (w 0x224134400b8062 0x84005803d0072 0x2e00b8031003e 0x141c269401f8c3e))) (q (q (w 0x1ebc00083f30043 0x7c3e387cf0f06 0x2c035895b000a 0xa61f98bb0803f) (w 0x5c0058593003d 0x7e16485f88017 0x4a015c02b0fe5 0x1c9448b871f0dfa)) (q (w 0x2df40ac871d1162 0x1f5c3c187cf0fa2 0x17414885d500ba 0x4e14887d70056) (w 0x1734007850f14b1 0xecc01283e3188a 0x27f400982c90412 0x3e00580050abe)))))) (q (q (q (q (q (w 0x3c00f8c310025 0x3e002800b009e 0x67442089d715ed 0x288417085ff052a) (w 0x1c7437e88b11102 0x1ebc02685d10e3e 0x1f1c3e687cf0fa2 0x14005800f0fae)) (q (w 0x2c3e6400f802e 0x20c03c8b908027 0x174410f871c803f 0xb34587811a804b) (w 0x1e42a8855b00ea 0xbc022807b00b2 0x1ebc01285a70b4a 0x14343eb8a131402))) (q (q (w 0x174438e88b1001e 0x3002015c0130016 0x79402d8ab302b2 0x288401a81fb0cfe) (w 0x1c74458871f0d0a 0xb843c187c70ba2 0xbe2e8871d1162 0x169c2d28ce700a9)) (q (w 0x12ac01787af016a 0x7c02e8025093a 0x284c007802b009e 0x2c3eb80050026) (w 0x174438e88b10bfa 0x1732007c0170fae 0x766228207003a 0x1eba00fc00b0799)))) (q (q (q (w 0x18f405040258032 0x743d78a010e7e 0xe00580050006 0x4cc3dd80330485) (w 0x275c1c0815115de 0x1b5433086b907ea 0x7e401386391082 0x1bf4342850705ca)) (q (w 0x2b1c1fa86b2803b 0x1e6c00c80251076 0x22c434785ff003a 0x175438f871d0dfa) (w 0x141c001805d0f06 0x2c00287c70f9e 0x12b425584a9093a 0x2c3f6801f0026))) (q (q (w 0x164c00b87d7131e 0x1c0044003801e 0xf8c507850905e6 0xb2410489f7037e) (w 0xe94003c3c7006e 0xfcc30f861305a2 0x260018037002a 0x12c3ad814b04a5)) (q (w 0x814205800d1242 0x141c07f86d50036 0x22dc1f98363103e 0xdf403b400b806e) (w 0x217c53c8205063e 0x16cc3e78af7087e 0x245c1b1802d0016 0x1c7447388b70dfa))))) (q (q (q (q (w 0xfcc2e8871f0e4a 0x1ebc00480370f8e 0x139400282d1000e 0xf1c2af861f0c26) (w 0x123407240078006 0x1e0018613000e 0x52c45b886d15b9 0xfcc2e8871f165e)) (q (w 0xc01b87d1002a 0x27a004c7cf0f5e 0x5400487cf07e6 0xc2cd8003006e) (w 0xbbc02380228013 0x81c00180050592 0xc2c04080a88017 0x1ebc04a8363040a))) (q (q (w 0x141c36a89450f9a 0x242c47383f31862 0x1f1c2e8871f0e3a 0x166c3e78037040e) (w 0x2400580050006 0x1e00185a3000e 0x29418281c10075 0x127c573838312ea)) (q (w 0x2608284090816 0x1f3a003c007002d 0xfcc3c180010042 0x4343d78007006e) (w 0x5c00180150b46 0x1c7c20686d48017 0xeec3e4400d8baa 0x1b0445b800d079a)))) (q (q (q (w 0x175438e890b0e3e 0x6d40088768801b 0x1c442a862d0112 0xb434487c5063e) (w 0xe74557840903f2 0x1e6c5328bc112f6 0xa4392867b001a 0x1742ea871f116e)) (q (w 0x2a6c3c180370f8e 0x2c0018005006e 0x2f0c10b400d800e 0x241c1400f8bf6) (w 0x2af41e687c909d2 0x1f341ce897b0f8a 0x22dc360890b0dd6 0x175438f871d0e4e))) (q (q (w 0x8ec02e8783006e 0x34003800b001e 0x5c00a80050006 0x1f42002c7d50007) (w 0x1438f88d10586 0x269c00240078ba6 0xc66c4007800e 0x5c00080068007)) (q (w 0x2f3c14d88c28003 0xc2dd40098002 0x16741a282d90b26 0x1f5c000820704be) (w 0x1c0048273000a 0x1f5c1f388f28007 0x17440028b370006 0x165435b80048007))))))) (q (w 0xe0028b4b0006 0xc43082090001 0xb80050d6e 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have u46 := (R u110 Z2329 110)
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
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
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4128,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 Z1229 57),(R u57 Z2083 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z495 u3 3),Z1411,(R u110 Z2363 110),Z3551⟩,⟨(R u110 (R u70 Z679 70) 110),(R Z1585 u96 96),(R u110 Z2477 110),Z3806⟩,⟨Z953,(R Z1874 u5 5),Z2787,Z4049⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4159,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1277,(R (R Z2194 u44 44) u59 59),Z3307⟩,⟨(R Z526 u67 67),Z1465,Z2384,Z3609⟩,⟨(R u71 Z730 71),Z1704,(R u119 (R u115 Z2621 115) 119),Z3860⟩,⟨Z1032,(R u6 Z1921 6),(R u119 Z2840 119),Z4067⟩⟩,⟨⟨(R u65 Z402 65),(R Z1345 u59 59),Z2257,Z3337⟩,⟨Z579,Z1500,Z2412,Z3697⟩,⟨(R u65 Z830 65),Z1773,Z2693,Z3884⟩,⟨(R u70 Z1095 70),(R u71 Z1991 71),Z2911,Z4088⟩⟩,⟨⟨Z450,Z1377,(R (R Z2297 u46 46) u61 61),Z3427⟩,⟨Z633,Z1549,Z2432,Z3754⟩,⟨(R (R Z895 u66 66) u114 114),Z1829,(R u50 Z2754 50),Z4031⟩,⟨(R u119 (R u71 Z1156 71) 119),(R Z2033 u8 8),Z3098,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4132,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1249 121),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3247⟩,⟨Z504,Z1421,(R u110 Z2368 110),Z3568⟩,⟨(R u7 Z695 7),(R u1 Z1650 1),(R u57 (R u50 Z2496 50) 57),Z3828⟩,⟨Z987,Z1889,(R Z2800 u114 114),Z4053⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4163,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1294 u58 58),Z2214,(R Z3315 u96 96)⟩,⟨(R Z551 u44 44),(R Z1476 u125 125),Z2388,Z3645⟩,⟨Z746,(R Z1715 u2 2),(R u119 (R u115 Z2632 115) 119),Z3866⟩,⟨Z1041,(R u110 (R u70 Z1940 70) 110),(R u119 Z2846 119),Z4074⟩⟩,⟨⟨(R Z417 u105 105),Z1350,Z2263,Z3372⟩,⟨Z599,Z1514,Z2416,Z3712⟩,⟨Z840,(R u115 Z1778 115),(R Z2723 u55 55),Z4017⟩,⟨(R u70 Z1103 70),(R u71 Z1999 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z4092 u32 32) u96 96)⟩⟩,⟨⟨Z466,Z1384,(R Z2302 u61 61),Z3439⟩,⟨(R u6 Z644 6),(R Z1558 u32 32),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3761⟩,⟨Z900,Z1839,(R u50 Z2759 50),(R (R Z4035 u32 32) u96 96)⟩,⟨(R (R Z1184 u8 8) u32 32),Z2054,(R (R Z3102 u122 122) u123 123),Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4138,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u121 Z1257 121),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3292⟩,⟨Z512,Z1428,(R u110 Z2374 110),Z3574⟩,⟨(R u71 Z714 71),(R u65 Z1673 65),(R u121 (R u115 Z2529 115) 121),Z3835⟩,⟨Z1001,(R Z1900 u69 69),(R Z2805 u114 114),Z4059⟩⟩,⟨⟨⟨Z368,Z4167,Z368,Z368⟩,(R Z1317 u122 122),(R Z2221 u123 123),Z3319⟩,⟨Z562,(R Z1480 u125 125),Z2396,Z3656⟩,⟨(R (R Z789 u72 72) u96 96),(R (R Z1742 u66 66) u114 114),(R u115 Z2678 115),Z3875⟩,⟨(R Z1054 u69 69),(R u70 Z1950 70),(R u119 Z2856 119),Z4078⟩⟩,⟨⟨Z427,Z1356,Z2267,Z3384⟩,⟨Z618,Z1526,Z2421,Z3718⟩,⟨(R u50 Z854 50),(R u115 Z1789 115),(R u119 Z2729 119),Z4021⟩,⟨(R u71 Z1142 71),(R u119 (R u71 Z2004 71) 119),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z4098 u32 32) u96 96)⟩⟩,⟨⟨(R Z473 u66 66),Z1391,(R (R Z2328 u105 105) u125 125),Z3469⟩,⟨(R u70 Z664 70),Z1575,(R u110 Z2464 110),Z3776⟩,⟨(R u115 Z931 115),Z1848,(R u50 Z2766 50),Z4039⟩,⟨(R (R Z1210 u72 72) u96 96),(R u57 Z2067 57),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4144,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1263,Z2170,Z3298⟩,⟨(R Z521 u67 67),(R Z1451 u61 61),(R u110 Z2379 110),Z3581⟩,⟨(R u71 Z723 71),(R Z1687 u105 105),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3841⟩,⟨Z1013,(R u6 Z1909 6),(R u119 Z2836 119),Z4063⟩⟩,⟨⟨(R u1 Z377 1),(R Z1321 u122 122),Z2253,Z3328⟩,⟨Z575,Z1488,Z2404,Z3670⟩,⟨(R u65 Z821 65),Z1746,(R u115 Z2682 115),Z3880⟩,⟨(R u6 Z1077 6),(R u7 Z1967 7),(R u119 Z2888 119),Z4082⟩⟩,⟨⟨Z437,(R Z1372 u123 123),Z2272,Z3412⟩,⟨(R Z627 u69 69),Z1534,Z2427,Z3733⟩,⟨(R u50 Z863 50),(R (R Z1824 u44 44) u52 52),(R u119 Z2739 119),Z4027⟩,⟨(R u71 Z1150 71),Z2022,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4102⟩⟩,⟨⟨Z481,Z1404,(R u110 Z2359 110),Z3501⟩,⟨(R u70 Z673 70),(R Z1581 u96 96),Z2471,Z3783⟩,⟨(R u115 Z939 115),Z1852,(R u50 Z2771 50),Z4045⟩,⟨(R u57 Z1220 57),(R u57 Z2076 57),(R (R Z3206 u122 122) u125 125),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4129,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u57 Z1234 57),Z2086,(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨(R Z496 u3 3),Z1415,(R u110 Z2365 110),Z3563⟩,⟨Z686,Z1640,Z2486,Z3823⟩,⟨Z962,(R Z1875 u5 5),Z2788,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4160,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1291 u58 58),(R (R Z2195 u44 44) u59 59),(R Z3312 u96 96)⟩,⟨Z527,Z1466,Z2385,Z3613⟩,⟨(R u71 Z732 71),(R u50 Z1705 50),(R u115 Z2623 115),Z3861⟩,⟨Z1035,(R u6 Z1924 6),(R u119 (R u115 Z2843 115) 119),Z4069⟩⟩,⟨⟨(R u65 Z405 65),(R Z1346 u59 59),Z2258,Z3339⟩,⟨Z580,(R Z1502 u32 32),Z2413,Z3707⟩,⟨(R u65 Z832 65),Z1774,(R Z2699 u114 114),Z3885⟩,⟨(R u70 Z1097 70),(R u71 Z1993 71),(R u57 Z2926 57),Z4089⟩⟩,⟨⟨Z457,Z1378,(R (R Z2299 u46 46) u61 61),Z3430⟩,⟨(R u6 Z635 6),Z1550,Z2433,Z3758⟩,⟨(R (R Z896 u66 66) u114 114),Z1830,Z2755,Z4032⟩,⟨Z1163,Z2042,(R (R Z3099 u122 122) u123 123),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4135,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1251 121),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u119 Z3257 119)⟩,⟨Z506,(R Z1422 u96 96),(R u110 Z2369 110),Z3569⟩,⟨(R u7 Z697 7),(R u1 Z1653 1),(R u57 (R u50 Z2497 50) 57),Z3829⟩,⟨Z988,Z1890,(R Z2801 u114 114),Z4054⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4164,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1297,(R (R Z2217 u105 105) u123 123),(R Z3316 u96 96)⟩,⟨Z555,(R Z1477 u125 125),Z2390,Z3651⟩,⟨Z752,Z1721,(R u115 Z2636 115),Z3868⟩,⟨Z1045,(R u70 Z1944 70),(R u119 Z2847 119),Z4075⟩⟩,⟨⟨Z421,Z1351,Z2264,Z3373⟩,⟨(R Z601 u5 5),Z1516,Z2418,Z3713⟩,⟨Z845,(R u115 Z1780 115),(R Z2725 u61 61),Z4018⟩,⟨Z1105,(R u119 (R u71 Z2000 71) 119),(R u121 Z2943 121),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z468 u66 66),Z1385,(R u110 Z2304 110),Z3441⟩,⟨(R u6 Z647 6),Z1571,(R (R Z2460 u44 44) u64 64),Z3762⟩,⟨(R (R Z921 u3 3) u51 51),Z1841,(R u50 Z2760 50),Z4036⟩,⟨(R (R Z1187 u8 8) u32 32),(R Z2059 u72 72),(R Z3103 u123 123),Z4113⟩⟩⟩,⟨⟨⟨⟨Z187,Z4139,Z187,Z187⟩,(R u121 Z1258 121),(R u110 Z2154 110),Z3293⟩,⟨Z513,Z1431,(R u110 Z2376 110),Z3575⟩,⟨(R u71 Z717 71),(R u65 Z1676 65),(R u121 Z2531 121),Z3837⟩,⟨Z1002,(R Z1901 u69 69),(R u119 (R u115 Z2833 115) 119),Z4060⟩⟩,⟨⟨(R u1 Z370 1),(R Z1318 u122 122),(R (R Z2222 u105 105) u123 123),Z3320⟩,⟨Z563,Z1481,Z2398,Z3663⟩,⟨(R u1 Z804 1),(R (R Z1743 u66 66) u114 114),(R u115 Z2679 115),Z3876⟩,⟨Z1057,(R u110 (R u70 Z1951 70) 110),(R (R (R Z2880 u52 52) u55 55) u64 64),Z4079⟩⟩,⟨⟨Z431,Z1360,Z2268,Z3385⟩,⟨Z619,(R Z1528 u96 96),Z2422,Z3719⟩,⟨Z856,(R Z1794 u67 67),(R u119 Z2730 119),Z4022⟩,⟨(R u71 Z1144 71),Z2011,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R Z4099 u32 32) u96 96)⟩⟩,⟨⟨Z474,Z1395,(R u110 Z2356 110),Z3470⟩,⟨(R u70 Z667 70),Z1576,Z2466,Z3778⟩,⟨(R u115 Z933 115),Z1849,Z2767,Z4040⟩,⟨(R (R Z1213 u72 72) u96 96),(R u57 Z2070 57),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4145,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1269,Z2185,Z3301⟩,⟨(R Z522 u67 67),(R Z1453 u61 61),(R u110 Z2381 110),Z3589⟩,⟨(R u71 Z726 71),Z1693,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3854⟩,⟨Z1019,(R u6 Z1912 6),(R u119 (R u115 Z2837 115) 119),(R (R Z4064 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z379 1),Z1322,Z2254,Z3331⟩,⟨Z576,Z1490,Z2409,Z3689⟩,⟨(R u65 Z824 65),Z1748,(R u115 Z2683 115),Z3881⟩,⟨(R u70 Z1089 70),(R u7 Z1971 7),(R u119 Z2890 119),Z4085⟩⟩,⟨⟨Z440,(R Z1373 u123 123),Z2274,Z3417⟩,⟨(R Z628 u69 69),Z1545,Z2429,Z3735⟩,⟨Z876,(R (R Z1825 u44 44) u52 52),(R u119 Z2742 119),Z4028⟩,⟨(R u119 (R u71 Z1152 71) 119),Z2023,Z3095,Z4103⟩⟩,⟨⟨Z484,Z1405,(R u110 Z2360 110),Z3512⟩,⟨(R u110 (R u70 Z674 70) 110),(R Z1582 u96 96),(R u110 Z2472 110),Z3801⟩,⟨(R u115 Z942 115),Z1860,Z2781,Z4046⟩,⟨(R u57 Z1223 57),(R u57 Z2078 57),Z3211,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4130,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u57 Z1235 57),Z2117,(R u119 Z3245 119)⟩,⟨(R Z500 u3 3),Z1416,(R u110 Z2366 110),Z3564⟩,⟨(R u7 Z691 7),(R u1 Z1644 1),Z2488,Z3826⟩,⟨(R Z977 u52 52),Z1880,Z2793,Z4051⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4161,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1292 u58 58),(R Z2196 u59 59),(R Z3313 u96 96)⟩,⟨Z528,Z1468,Z2386,Z3620⟩,⟨Z735,(R u50 Z1707 50),(R u115 Z2624 115),Z3862⟩,⟨Z1037,(R u70 Z1935 70),(R u119 (R u115 Z2844 115) 119),Z4072⟩⟩,⟨⟨(R u65 Z408 65),(R Z1347 u59 59),Z2259,Z3341⟩,⟨Z590,Z1512,Z2414,Z3708⟩,⟨(R u65 Z834 65),(R u115 Z1775 115),(R (R Z2721 u55 55) u61 61),Z4015⟩,⟨(R u70 Z1100 70),(R u119 (R u71 Z1994 71) 119),(R u57 Z2927 57),(R (R Z4090 u32 32) u96 96)⟩⟩,⟨⟨Z459,Z1379,(R (R Z2300 u46 46) u61 61),Z3434⟩,⟨(R u6 Z638 6),Z1552,Z2435,Z3759⟩,⟨(R (R Z897 u66 66) u114 114),Z1835,Z2756,Z4033⟩,⟨Z1170,Z2048,(R (R Z3100 u122 122) u123 123),Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4136,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u121 Z1252 121),(R (R Z2141 u44 44) u58 58),(R (R Z3260 u123 123) u125 125)⟩,⟨Z507,(R Z1423 u96 96),(R u110 Z2371 110),Z3570⟩,⟨(R u7 Z704 7),(R u1 Z1659 1),(R u121 (R u115 Z2525 115) 121),Z3830⟩,⟨Z998,Z1892,(R Z2802 u114 114),Z4055⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4165,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1298,(R (R Z2219 u105 105) u123 123),Z3317⟩,⟨Z556,(R Z1478 u125 125),Z2392,Z3653⟩,⟨(R (R Z760 u8 8) u32 32),Z1724,(R u119 (R u115 Z2639 115) 119),Z3873⟩,⟨Z1048,(R u110 (R u70 Z1946 70) 110),(R u119 (R u115 Z2849 115) 119),Z4076⟩⟩,⟨⟨Z424,Z1353,Z2265,Z3376⟩,⟨Z612,Z1517,Z2419,Z3715⟩,⟨Z847,(R u115 Z1784 115),(R (R Z2726 u55 55) u61 61),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u7 Z1124 7),(R u71 Z2002 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R Z4094 u32 32) u96 96)⟩⟩,⟨⟨(R Z469 u66 66),Z1389,(R u110 Z2306 110),Z3445⟩,⟨(R u6 Z650 6),Z1572,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3763⟩,⟨(R u115 Z928 115),Z1846,(R u50 Z2764 50),Z4037⟩,⟨Z1196,(R Z2060 u72 72),Z3158,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4142,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u121 Z1260 121),(R u110 Z2161 110),Z3295⟩,⟨Z516,Z1439,(R u110 Z2377 110),Z3578⟩,⟨(R u71 Z720 71),(R u65 Z1679 65),(R u121 Z2532 121),Z3839⟩,⟨Z1003,(R Z1902 u69 69),(R u119 Z2834 119),Z4061⟩⟩,⟨⟨(R u1 Z373 1),(R Z1319 u122 122),Z2251,Z3321⟩,⟨Z569,Z1486,Z2399,Z3665⟩,⟨(R u1 Z808 1),(R (R Z1744 u66 66) u114 114),(R u115 Z2680 115),Z3877⟩,⟨(R u6 Z1071 6),(R u7 Z1962 7),(R (R (R Z2881 u52 52) u55 55) u64 64),Z4080⟩⟩,⟨⟨Z433,(R Z1370 u123 123),Z2269,Z3386⟩,⟨Z622,(R Z1531 u96 96),Z2424,Z3722⟩,⟨(R u50 Z858 50),Z1799,Z2733,Z4023⟩,⟨(R u119 (R u71 Z1146 71) 119),Z2016,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R Z4100 u32 32) u96 96)⟩⟩,⟨⟨Z477,(R Z1400 u32 32),(R u110 Z2357 110),Z3472⟩,⟨(R u110 (R u70 Z668 70) 110),Z1578,Z2467,Z3780⟩,⟨Z935,Z1850,Z2768,Z4043⟩,⟨(R (R Z1214 u72 72) u96 96),(R u57 Z2072 57),(R u110 Z3198 110),Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4146,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1271,(R (R Z2191 u44 44) u59 59),Z3302⟩,⟨(R Z524 u67 67),Z1455,Z2382,Z3591⟩,⟨(R u71 Z727 71),Z1698,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3858⟩,⟨Z1022,(R u6 Z1915 6),(R u119 (R u115 Z2838 115) 119),Z4065⟩⟩,⟨⟨(R u65 Z396 65),Z1325,Z2255,Z3333⟩,⟨Z577,Z1491,Z2410,Z3691⟩,⟨(R u65 Z826 65),Z1751,Z2690,Z3882⟩,⟨(R u70 Z1091 70),(R u7 Z1976 7),(R u119 Z2893 119),Z4086⟩⟩,⟨⟨(R Z442 u2 2),(R Z1374 u123 123),Z2275,Z3422⟩,⟨(R Z630 u69 69),Z1546,Z2430,Z3737⟩,⟨Z882,Z1827,(R Z2751 u125 125),Z4029⟩,⟨(R u71 Z1153 71),Z2025,Z3096,Z4104⟩⟩,⟨⟨Z490,Z1409,(R u110 Z2361 110),Z3519⟩,⟨(R u70 Z676 70),(R Z1583 u96 96),(R u110 Z2473 110),Z3803⟩,⟨(R Z945 u67 67),Z1866,Z2782,Z4047⟩,⟨(R u57 Z1225 57),(R u57 Z2080 57),(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1246 121),Z2126,(R u119 Z3246 119)⟩,⟨Z503,Z1417,(R u110 Z2367 110),Z3566⟩,⟨(R u7 Z694 7),(R u1 Z1649 1),(R u57 (R u50 Z2493 50) 57),Z3827⟩,⟨Z985,Z1884,Z2794,Z4052⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4162,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1293 u58 58),Z2203,(R Z3314 u96 96)⟩,⟨(R Z550 u44 44),Z1471,Z2387,Z3632⟩,⟨Z739,(R u50 Z1710 50),(R u119 (R u115 Z2626 115) 119),Z3863⟩,⟨Z1039,(R u70 Z1938 70),(R u119 (R u115 Z2845 115) 119),Z4073⟩⟩,⟨⟨(R u65 Z411 65),(R Z1348 u59 59),Z2261,Z3351⟩,⟨Z596,Z1513,Z2415,Z3710⟩,⟨(R u65 Z837 65),Z1777,(R (R Z2722 u55 55) u61 61),Z4016⟩,⟨(R u70 Z1102 70),(R u71 Z1997 71),(R u57 Z2928 57),(R (R Z4091 u32 32) u96 96)⟩⟩,⟨⟨Z463,Z1383,(R (R Z2301 u46 46) u61 61),Z3437⟩,⟨(R u6 Z641 6),Z1553,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3760⟩,⟨Z898,Z1837,(R u50 Z2758 50),Z4034⟩,⟨Z1176,Z2051,(R (R Z3101 u122 122) u123 123),Z4111⟩⟩⟩,⟨⟨⟨⟨Z161,Z4137,Z161,Z161⟩,(R u121 Z1255 121),(R (R Z2142 u46 46) u58 58),Z3291⟩,⟨Z510,(R Z1426 u96 96),(R u110 Z2372 110),Z3572⟩,⟨(R u7 Z706 7),(R u65 Z1670 65),(R u121 (R u115 Z2528 115) 121),Z3833⟩,⟨Z1000,Z1895,(R Z2804 u114 114),Z4058⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4166,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1309,(R (R Z2220 u105 105) u123 123),Z3318⟩,⟨Z561,(R Z1479 u125 125),Z2394,Z3654⟩,⟨Z772,(R Z1741 u66 66),(R (R u115 Z2644 115) u123 123),Z3874⟩,⟨(R Z1053 u69 69),(R u110 (R u70 Z1949 70) 110),(R u119 (R u115 Z2850 115) 119),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z425,Z1354,Z2266,Z3382⟩,⟨Z616,Z1525,Z2420,Z3716⟩,⟨(R u50 Z849 50),(R u115 Z1786 115),(R u119 Z2727 119),Z4020⟩,⟨(R u7 Z1127 7),(R u119 (R u71 Z2003 71) 119),Z3052,(R (R Z4097 u32 32) u96 96)⟩⟩,⟨⟨(R Z472 u66 66),Z1390,(R u110 Z2311 110),Z3454⟩,⟨(R Z656 u46 46),Z1573,(R u110 Z2462 110),Z3775⟩,⟨Z929,Z1847,(R u50 Z2765 50),Z4038⟩,⟨Z1202,(R Z2061 u72 72),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4143,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u121 Z1261 121),(R (R Z2167 u105 105) u122 122),Z3296⟩,⟨Z519,Z1445,(R u110 Z2378 110),Z3579⟩,⟨(R u71 Z721 71),(R u65 Z1685 65),(R u50 Z2547 50),Z3840⟩,⟨Z1004,Z1905,(R u119 Z2835 119),Z4062⟩⟩,⟨⟨(R u1 Z376 1),(R Z1320 u122 122),Z2252,Z3327⟩,⟨Z574,Z1487,Z2401,Z3666⟩,⟨Z814,(R (R Z1745 u66 66) u114 114),(R u115 Z2681 115),Z3878⟩,⟨(R u6 Z1074 6),(R u7 Z1965 7),(R (R (R Z2884 u52 52) u55 55) u64 64),Z4081⟩⟩,⟨⟨Z434,(R Z1371 u123 123),Z2271,Z3390⟩,⟨Z625,(R Z1533 u96 96),Z2425,Z3724⟩,⟨(R u50 Z860 50),Z1800,(R u119 Z2738 119),Z4024⟩,⟨(R u71 Z1148 71),Z2019,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R Z4101 u32 32) u96 96)⟩⟩,⟨⟨Z478,Z1403,(R u110 Z2358 110),Z3479⟩,⟨(R u70 Z670 70),Z1579,Z2469,Z3782⟩,⟨(R u115 Z937 115),Z1851,(R u50 Z2770 50),Z4044⟩,⟨Z1216,(R u57 Z2074 57),(R u110 Z3200 110),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4158,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1275,(R (R Z2193 u44 44) u59 59),Z3304⟩,⟨(R Z525 u67 67),Z1460,Z2383,Z3602⟩,⟨(R u71 Z729 71),(R u50 Z1701 50),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3859⟩,⟨(R Z1025 u5 5),(R u6 Z1918 6),(R u119 (R u115 Z2839 115) 119),Z4066⟩⟩,⟨⟨(R u65 Z399 65),(R Z1344 u59 59),Z2256,Z3335⟩,⟨Z578,Z1499,Z2411,Z3696⟩,⟨(R u65 Z828 65),(R (R Z1769 u3 3) u51 51),Z2691,Z3883⟩,⟨(R u70 Z1093 70),(R u71 Z1988 71),(R u119 Z2894 119),Z4087⟩⟩,⟨⟨(R Z443 u2 2),Z1375,Z2276,Z3424⟩,⟨(R Z631 u69 69),Z1547,Z2431,Z3739⟩,⟨(R (R Z894 u66 66) u114 114),Z1828,Z2753,Z4030⟩,⟨(R u119 (R u71 Z1155 71) 119),Z2028,Z3097,Z4105⟩⟩,⟨⟨Z493,Z1410,(R u110 Z2362 110),Z3545⟩,⟨(R u110 (R u70 Z677 70) 110),(R Z1584 u96 96),(R u110 Z2474 110),Z3805⟩,⟨Z951,Z1869,Z2783,Z4048⟩,⟨(R u57 Z1226 57),(R u57 Z2081 57),(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64),Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
