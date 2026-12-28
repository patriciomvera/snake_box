import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2472812 : Store4 := (node (node (node (node (node (lf 155655) (lf 106114751783081) (lf 123709890977949) (lf 3391829)) (node (lf 1695919) (lf 68723570860077) (lf 61030076801067) (lf 11274616837)) (node (lf 6241361947) (lf 918844288368394372) (lf 9445818464107210014896) (lf 13422960712)) (node (lf 127005875298467) (lf 62127843418185) (lf 3326221) (lf 14631256122))) (node (node (lf 172037) (lf 3959840787) (lf 123709622460577) (lf 3424613)) (node (lf 1220629) (lf 1564735) (lf 68727060930637) (lf 15435874309)) (node (lf 12819112095) (lf 1646665) (lf 2072811) (lf 16912621692)) (node (lf 1044928033423917192) (lf 696403) (lf 3195163) (lf 116561655005256))) (node (node (lf 40134926082057) (lf 12148048020) (lf 195720318304292) (lf 3408241)) (node (lf 117110136316053) (lf 141300197744817) (lf 62129856929895) (lf 12483354682)) (node (lf 2886000675) (lf 1663051) (lf 141304224751857) (lf 116559507521576)) (node (lf 7315267629) (lf 121510330671253) (lf 3391797) (lf 15436824678))) (node (node (lf 1286277) (lf 31339772813337) (lf 132506789404873) (lf 3391869)) (node (lf 10330428900450345598984) (lf 13356277955) (lf 1076488969238724782) (lf 16107233392)) (node (lf 99517413531813) (lf 13758980293) (lf 3219847) (lf 16644472884)) (node (lf 4228243495) (lf 136904298930377) (lf 3522875) (lf 138554169589866)))) (node (node (node (lf 1204357) (lf 132504104607917) (lf 123709890928845) (lf 3539285)) (node (lf 401425) (lf 106115557187765) (lf 16040960235) (lf 12214902838)) (node (lf 6241624093) (lf 1630279) (lf 9445818463007429755056) (lf 1786001)) (node (lf 8486322021408760414342) (lf 123709085573325) (lf 3260687) (lf 131953878499386))) (node (node (lf 1220741) (lf 31339638579221) (lf 1153045214430625952) (lf 3359079)) (node (lf 46732801122323) (lf 106115691405495) (lf 132507057873101) (lf 16107044869)) (node (lf 855771900802187414) (lf 1477224663142154248) (lf 1925307) (lf 12886147096)) (node (lf 58827831894059) (lf 679955) (lf 3277089) (lf 128656283091016))) (node (node (lf 6198790635083801870468) (lf 31339772698647) (lf 1892455) (lf 3506545)) (node (lf 1237015) (lf 141300197728417) (lf 7449960551) (lf 13422878792)) (node (lf 1351717) (lf 120410282221763) (lf 141304224555201) (lf 131952670539816)) (node (lf 11879686309) (lf 118761551593620) (lf 3522869) (lf 16913219708))) (node (node (lf 1679517) (lf 1531963) (lf 128108608430249) (lf 3506557)) (node (lf 119307817394327) (lf 1613893) (lf 13577312605488510795824) (lf 16912539772)) (node (lf 1368103) (lf 15906513101) (lf 3449251) (lf 109963377180726)) (node (lf 12819243183) (lf 1117012018828214424) (lf 3408201) (lf 12819243183)))) (node (node (node (lf 1335431) (lf 8855301943827363070096) (lf 139103322218653) (lf 3473751)) (node (lf 1450129) (lf 106115557138589) (lf 68727060930667) (lf 13422362629)) (node (lf 10805813397) (lf 6912794691) (lf 203416228479026) (lf 15436226662)) (node (lf 31339370061861) (lf 132505178579145) (lf 3227925) (lf 14228652116))) (node (node (lf 188423) (lf 31339638464533) (lf 876643) (lf 3506535)) (node (lf 46732801187861) (lf 106115691372703) (lf 139104396091597) (lf 16912449541)) (node (lf 123705863954585) (lf 128107132035269) (lf 208915598770236) (lf 128653061865496)) (node (lf 1053944579064430763) (lf 1531274456545771588) (lf 3457321) (lf 14631469140))) (node (node (lf 368657) (lf 11437233557518980268054) (lf 13208364209366475784230) (lf 3473779)) (node (lf 87421443301523) (lf 1153027620231151776) (lf 132507192090831) (lf 1785991)) (node (lf 29140078370853) (lf 5167996997) (lf 141303419248833) (lf 12886376500)) (node (lf 15906218149) (lf 679959) (lf 3473719) (lf 2031840))) (node (node (lf 148437156888582) (lf 11584834534455804051498) (lf 136904835670185) (lf 3408255)) (node (lf 972865490711117960) (lf 46734412161093) (lf 141303419363561) (lf 11275477032)) (node (lf 56628540153895) (lf 8707854109071898132676) (lf 3383707) (lf 126456051843126)) (node (lf 16040583343) (lf 1810525) (lf 3162443) (lf 16040583343)))) (node (node (node (lf 1597603) (lf 3557187603) (lf 9298167940976408625308) (lf 3318163)) (node (lf 5570207763) (lf 9298023808194401697964) (lf 7315742765) (lf 1785861)) (node (lf 14832345237) (lf 127007486173379) (lf 17181909208) (lf 16107315312)) (node (lf 97318121824421) (lf 8855378520966094717072) (lf 3424537) (lf 15705047146))) (node (node (lf 1237127) (lf 11363464594523139899412) (lf 6913024067) (lf 3441003)) (node (lf 117108257235091) (lf 860289795624386718) (lf 1080994218401956012) (lf 11274616839)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 16980484285) (lf 98967321215016)) (node (lf 4094009387) (lf 1531274456545656852) (lf 3178801) (lf 131955623329876))) (node (node (lf 9887797121271134814212) (lf 12282282134) (lf 130857454854310) (lf 3449251)) (node (lf 711652314142883974) (lf 1597507) (lf 131407411994831) (lf 15436144742)) (node (lf 88253503491431971867082756) (lf 6241787981) (lf 1157563658807279808) (lf 15033860148)) (node (lf 3288719399) (lf 123709622493337) (lf 3211577) (lf 16644882534))) (node (node (lf 1433735) (lf 1548349) (lf 1117020816129196200) (lf 1089543)) (node (lf 120407194837147) (lf 112713432342723) (lf 132507057856689) (lf 12482723857)) (node (lf 127004935774371) (lf 16040714443) (lf 3195149) (lf 138550679928886)) (node (lf 62125695672361) (lf 1567320846287601692) (lf 3178833) (lf 62125695672361))))) (node (node (node (node (lf 286739) (lf 132504104607919) (lf 121510733455565) (lf 3424597)) (node (lf 927837191354318982) (lf 68723570860061) (lf 13355938164705535475786) (lf 11275378728)) (node (lf 6241394717) (lf 954873085387358340) (lf 8892402629997261095088) (lf 14227767313)) (node (lf 127005875364007) (lf 1513254010118275088) (lf 3162383) (lf 15033909306))) (node (node (lf 303109) (lf 1482805) (lf 1153045214430691536) (lf 3457381)) (node (lf 29138736029715) (lf 4228341815) (lf 68727060930605) (lf 15436128358)) (node (lf 10671579287) (lf 1477224663142154308) (lf 2072795) (lf 92369177608216)) (node (lf 1044931881915957384) (lf 5704933443) (lf 3277083) (lf 14631370824))) (node (node (lf 79790579942186610048679940) (lf 103366241058964) (lf 195719646969892) (lf 3441009)) (node (lf 117110136348821) (lf 141300197744801) (lf 7584211051) (lf 1572871)) (node (lf 6644129827) (lf 181424519471170) (lf 141304224751841) (lf 14631108648)) (node (lf 4094009381) (lf 120960776315076) (lf 3424565) (lf 15705260138))) (node (node (lf 1417349) (lf 31339772715033) (lf 132506789404841) (lf 3416479)) (node (lf 10330428900450345582600) (lf 13624713411) (lf 1974385) (lf 2031623)) (node (lf 774711505958748292) (lf 15906480331) (lf 3227907) (lf 138550545711156)) (node (lf 7449468967) (lf 123709622395033) (lf 3350935) (lf 16644964464)))) (node (node (node (lf 1335429) (lf 132504104607913) (lf 139103322218709) (lf 3359063)) (node (lf 663569) (lf 106115557187757) (lf 15906726059) (lf 12483338298)) (node (lf 10805813403) (lf 4899528771) (lf 811091) (lf 1835025)) (node (lf 8486322024707295297670) (lf 132505178595529) (lf 3293455) (lf 16644522042))) (node (node (lf 1351813) (lf 33538661834773) (lf 1153045214162190496) (lf 3408231)) (node (lf 29139004497941) (lf 106115691405487) (lf 132507057873069) (lf 16107217008)) (node (lf 1318945) (lf 1477224663142137864) (lf 1794235) (lf 116558433779736)) (node (lf 58827831861283) (lf 1744981) (lf 3195173) (lf 131954818023496))) (node (node (lf 7379382255801213173892) (lf 34638307680295) (lf 1612349146651181126) (lf 3359091)) (node (lf 1677910035) (lf 141300197630113) (lf 61030076833839) (lf 14227767303)) (node (lf 29139809902627) (lf 120410416439491) (lf 141303956250849) (lf 16644374568)) (node (lf 12685025453) (lf 120960574849172) (lf 3359031) (lf 15436873830))) (node (node (lf 1679533) (lf 34638710399019) (lf 136905372803273) (lf 3539325)) (node (lf 720660063086346376) (lf 42336097181763) (lf 13577312605488510795824) (lf 10200743953)) (node (lf 56627600613411) (lf 14832738501) (lf 3482023) (lf 116560447045686)) (node (lf 12819226795) (lf 1117015867454455960) (lf 3424585) (lf 12819226795)))) (node (node (node (lf 1597575) (lf 3691421747) (lf 9298167940976811344076) (lf 3490135)) (node (lf 1712273) (lf 139101174472885) (lf 62129722712141) (lf 13422862408)) (node (lf 12684894365) (lf 113812943986883) (lf 141303956185305) (lf 15704342545)) (node (lf 10920688686960707141640) (lf 132506252353741) (lf 3277079) (lf 1786048))) (node (node (lf 319495) (lf 11363464596172608782372) (lf 811075) (lf 3539303)) (node (lf 83418980732527781374738436) (lf 864796144299327662) (lf 139104396091565) (lf 16912523388)) (node (lf 123708011454623) (lf 128107668906181) (lf 208915598639164) (lf 131951596797976)) (node (lf 1053944578930204834) (lf 1531274456545771540) (lf 3162411) (lf 15034122324))) (node (node (lf 630801) (lf 105015642742935) (lf 131407277777063) (lf 3506547)) (node (lf 100615582834835) (lf 9445602264933595480224) (lf 132507192090799) (lf 1835015)) (node (lf 3020234789) (lf 6241755211) (lf 1157563659344281824) (lf 109963242962996)) (node (lf 15906349229) (lf 188021991850006) (lf 3506487) (lf 16913268860))) (node (node (lf 1433745) (lf 11584834534455804051482) (lf 1117024664621465800) (lf 3441023)) (node (lf 1269787) (lf 5167980613) (lf 132507192074449) (lf 12080021521)) (node (lf 88858040197222780681601030) (lf 14027448523) (lf 3178761) (lf 128655075131446)) (node (lf 8781505959783715651750) (lf 68725718556749) (lf 3195211) (lf 8781505959783715651750)))) (node (node (node (lf 873787397950718084) (lf 3959873587) (lf 141302345474265) (lf 3514795)) (node (lf 10134659219) (lf 9298023808194401697948) (lf 8389533805) (lf 1785989)) (node (lf 14832607389) (lf 927851487757353094) (lf 16712007896) (lf 2031633)) (node (lf 128104984289445) (lf 8855446076609906966672) (lf 3473689) (lf 16107700336))) (node (node (lf 1368199) (lf 103915996881045) (lf 7181459523) (lf 3457387)) (node (lf 117110136283283) (lf 106115691421857) (lf 1135037413930401964) (lf 11275395112)) (node (lf 7084274890716363292816) (lf 8560262138234951729288) (lf 1153060608667254972) (lf 102265856147496)) (node (lf 7315234859) (lf 121510599237829) (lf 3211569) (lf 16644735060))) (node (node (lf 1286289) (lf 104465886920854) (lf 127558852591782) (lf 3187075)) (node (lf 819742003734659206) (lf 5033730115) (lf 1080995317913796814) (lf 15704342535)) (node (lf 95119098552483) (lf 6241755205) (lf 3162371) (lf 126455917625396)) (node (lf 4228259887) (lf 136903762026697) (lf 3359035) (lf 138553901154406))) (node (node (lf 1695879) (lf 33539064504365) (lf 1117024664621220008) (lf 1089553)) (node (lf 837756402579759250) (lf 117111478853827) (lf 141303419314385) (lf 1572881)) (node (lf 100617059377319) (lf 16040714439) (lf 3244301) (lf 12886425658)) (node (lf 11215841098488869093392) (lf 123709890978005) (lf 3211601) (lf 11215841098488869093392))))) (node (node (node (node (lf 548899) (lf 106114751766697) (lf 139103053766869) (lf 3473749)) (node (lf 139273) (lf 68723570810925) (lf 13355938164705535475754) (lf 12080021509)) (node (lf 4093878293) (lf 954875284410613892) (lf 9445818464107209818288) (lf 14228267092)) (node (lf 6715398561535624495238) (lf 1513271052884082704) (lf 3211535) (lf 126456320278586))) (node (node (lf 565253) (lf 33538930286643) (lf 1013430876934635680) (lf 3506533)) (node (lf 46730922074131) (lf 4228341807) (lf 8389501005) (lf 15704342533)) (node (lf 12819095707) (lf 12101424440460528091144) (lf 2072763) (lf 98966247473176)) (node (lf 1044931881915941000) (lf 5704933395) (lf 3178785) (lf 15034024008))) (node (node (lf 79791760533807327459983364) (lf 103366241058964) (lf 1603340847549022244) (lf 3457393)) (node (lf 6641530511650192507012) (lf 106115557105825) (lf 7584211047) (lf 1572999)) (node (lf 11208532131) (lf 113813212455107) (lf 141304224751809) (lf 15033761832)) (node (lf 11879686315) (lf 990910679573102740) (lf 3473717) (lf 16107913328))) (node (node (lf 1679493) (lf 31339638497305) (lf 136904835915977) (lf 3441021)) (node (lf 88520954929301) (lf 13624729795) (lf 1657386792662171728) (lf 2031751)) (node (lf 810740302977712260) (lf 14027432133) (lf 3350935) (lf 102266795671606)) (node (lf 7449600047) (lf 136904298930329) (lf 3547567) (lf 138554572243056)))) (node (node (node (lf 1597573) (lf 8855234388183685070992) (lf 123709890928797) (lf 3408215)) (node (lf 1187977) (lf 106115557187741) (lf 1941613) (lf 1572869)) (node (lf 10537361557) (lf 56629748359235) (lf 811059) (lf 1835153)) (node (lf 1384489) (lf 132506252353743) (lf 3326223) (lf 138550948364346))) (node (node (lf 1613957) (lf 29140480991253) (lf 9445746396616225063072) (lf 3424615)) (node (lf 46731190542357) (lf 106115691405471) (lf 139104127639757) (lf 2031621)) (node (lf 158331889221648) (lf 128106595147973) (lf 2072701) (lf 14630977560)) (node (lf 10994520702001000833058) (lf 51132995624981) (lf 3227943) (lf 16644636744))) (node (node (lf 7379454313395251101828) (lf 11437260579666835947558) (lf 1612349146651181094) (lf 3391859)) (node (lf 3691192343) (lf 869299194305052832) (lf 7449927727) (lf 14228185172)) (node (lf 2751766563) (lf 1053955576194228418) (lf 141303956250817) (lf 138549740404776)) (node (lf 15906250925) (lf 990910679573102740) (lf 3408183) (lf 15705309290))) (node (node (lf 918828892453732484) (lf 33539064487979) (lf 136905372803241) (lf 3359103)) (node (lf 972861642219094152) (lf 4899512387) (lf 1657386792661942320) (lf 10201735192)) (node (lf 30239724216359) (lf 15906480325) (lf 3514795) (lf 14631223350)) (node (lf 12819226791) (lf 14832853195) (lf 3457353) (lf 12819226791)))) (node (node (node (lf 1335443) (lf 3959857203) (lf 9298167940976811344028) (lf 3277149)) (node (lf 1812111379) (lf 139101174472877) (lf 8389501035) (lf 14227767301)) (node (lf 14832378013) (lf 127007083520195) (lf 140754200363224) (lf 15704662122)) (node (lf 10920724715757726105608) (lf 132506252353737) (lf 3375385) (lf 1835200))) (node (node (lf 581639) (lf 11363464596172608782356) (lf 811043) (lf 3359083)) (node (lf 83418980840616371454885892) (lf 864796144299327646) (lf 1135039063399416012) (lf 10200743943)) (node (lf 106113677893785) (lf 128106595131529) (lf 1711436585126035516) (lf 16644243480)) (node (lf 1053944579064422562) (lf 1531270608053633044) (lf 3195179) (lf 126458065109076))) (node (node (lf 368669) (lf 12752183462) (lf 128108608413863) (lf 3539315)) (node (lf 100615985504407) (lf 1153027620231053472) (lf 132507192058063) (lf 1835143)) (node (lf 3557105701) (lf 7315497035) (lf 1157563659344281792) (lf 116560312827956)) (node (lf 8707709976289488486564) (lf 123709622493385) (lf 3522871) (lf 128658296356966))) (node (node (lf 1695889) (lf 11584825526706189451290) (lf 1117024664621465768) (lf 3473791)) (node (lf 155033018785810) (lf 5704851525) (lf 132507191877809) (lf 12080783412)) (node (lf 96218610196643) (lf 16040730831) (lf 3211529) (lf 131953610063926)) (node (lf 1450033) (lf 68725718556701) (lf 3244363) (lf 1450033)))) (node (node (node (lf 1089541) (lf 3691405331) (lf 123709890961569) (lf 3375461)) (node (lf 10403094675) (lf 9298023808194401632412) (lf 7584194637) (lf 1835013)) (node (lf 10805829787) (lf 1035937878814244998) (lf 140754200363224) (lf 2031761)) (node (lf 792726454291169416) (lf 8855446076609906933904) (lf 3490073) (lf 2031808))) (node (node (lf 1630343) (lf 12617949348) (lf 7181459491) (lf 3285391)) (node (lf 99516339658901) (lf 141300197744829) (lf 1135039063399170220) (lf 12080021511)) (node (lf 8264866511433774596240) (lf 8560262142083443769480) (lf 909375) (lf 12886278184)) (node (lf 3288703013) (lf 121510599237781) (lf 3309873) (lf 138552693194836))) (node (node (lf 1417361) (lf 104465886920854) (lf 130857387475110) (lf 3219847)) (node (lf 1253401) (lf 6644342851) (lf 1080995317913796782) (lf 15704580202)) (node (lf 99517145063587) (lf 7315628109) (lf 3187075) (lf 128654940913716)) (node (lf 4228243499) (lf 119311307448473) (lf 3391803) (lf 131957099724906))) (node (node (lf 1433759) (lf 33539064504349) (lf 1925227) (lf 10200743941)) (node (lf 981871590655615122) (lf 117111747289283) (lf 132506789224625) (lf 1573009)) (node (lf 127005338443943) (lf 1071971074416656582) (lf 3260685) (lf 109963645616186)) (node (lf 11216124826914795126800) (lf 123709890977997) (lf 3342673) (lf 11216124826914795126800))))) (node (node (node (node (lf 9518817198302440767492) (lf 132503030833321) (lf 121510733455517) (lf 3490133)) (node (lf 270353) (lf 68723570810909) (lf 13355938164155175485482) (lf 12080685108)) (node (lf 6241361941) (lf 954875284611965060) (lf 9445818464106941382832) (lf 1785873)) (node (lf 8486285992611741450374) (lf 114912858317001) (lf 3244303) (lf 128655343566906))) (node (node (lf 1122437) (lf 31339638579237) (lf 1153045214430691488) (lf 3539301)) (node (lf 29139004465171) (lf 4228309039) (lf 8389500973) (lf 15704563818)) (node (lf 12819095703) (lf 1477220814650114056) (lf 1925339) (lf 102264782405656)) (node (lf 58827831877675) (lf 680003) (lf 3211553) (lf 126457259802696))) (node (node (lf 110512261243017) (lf 1499191) (lf 195720318058532) (lf 3482023)) (node (lf 7822122132367603810436) (lf 141300197728433) (lf 7584210991) (lf 13422362631)) (node (lf 93469629776035) (lf 120410416455883) (lf 141304224686273) (lf 128654135607336)) (node (lf 11611234469) (lf 120960776315028) (lf 3506485) (lf 2031834))) (node (node (lf 1417373) (lf 1405154423445192728) (lf 136904835915945) (lf 3473789)) (node (lf 119307280507029) (lf 111063963566275) (lf 1657386792662171696) (lf 16912449543)) (node (lf 810742502000967812) (lf 14832771277) (lf 3416479) (lf 12886392886)) (node (lf 11879702695) (lf 136903761928345) (lf 3375433) (lf 16913465468)))) (node (node (node (lf 1204359) (lf 8855301943827497320592) (lf 139103322218701) (lf 3424599)) (node (lf 1319057) (lf 106115557138605) (lf 7584194667) (lf 1572997)) (node (lf 12684861595) (lf 6912811079) (lf 679987) (lf 15435874321)) (node (lf 26940786663461) (lf 123709085556937) (lf 3178773) (lf 13423345736))) (node (node (lf 73735) (lf 33538930286629) (lf 843875) (lf 3457383)) (node (lf 46732801155093) (lf 106115691372719) (lf 139104127639725) (lf 2031749)) (node (lf 106113677910169) (lf 128107132035271) (lf 208915598770268) (lf 15033630744)) (node (lf 10994736874783114616866) (lf 46734814781461) (lf 3408169) (lf 138551887888456))) (node (node (lf 237585) (lf 11437260579666835947542) (lf 1612345298024710182) (lf 3424627)) (node (lf 10256632912558071889926) (lf 1153027620231151792) (lf 132507192090855) (lf 1785863)) (node (lf 3557072931) (lf 1679437) (lf 141303956119745) (lf 102266661453876)) (node (lf 12684992677) (lf 680007) (lf 3424567) (lf 16107962480))) (node (node (lf 385041) (lf 34638576115755) (lf 132506789159081) (lf 3383707)) (node (lf 972865490711134344) (lf 5704818755) (lf 1657386792527724592) (lf 11274616849)) (node (lf 56628003282983) (lf 15906611405) (lf 3547567) (lf 15033876534)) (node (lf 16040452263) (lf 120960977551514) (lf 3490121) (lf 16040452263)))) (node (node (node (lf 1597587) (lf 3557187619) (lf 9298167940976811278492) (lf 3342685)) (node (lf 3422724115) (lf 139101174472861) (lf 7315742797) (lf 14228168788)) (node (lf 12684861589) (lf 127007486189767) (lf 17181909224) (lf 16107044881)) (node (lf 10920724719606218129416) (lf 8265082710607389065360) (lf 3408153) (lf 15436611686))) (node (node (lf 1122439) (lf 11363446580124630417428) (lf 7181492323) (lf 3391851)) (node (lf 99516071190675) (lf 864796144299262110) (lf 1135039063399415980) (lf 10201653272)) (node (lf 123708011454621) (lf 7969930299079227113608) (lf 17249050845) (lf 138548666662936)) (node (lf 1417261) (lf 12544200348022960848916) (lf 3309867) (lf 128657088397396))) (node (node (lf 630813) (lf 12752183446) (lf 130857454854342) (lf 3252619)) (node (lf 100615985488019) (lf 1153027620096835744) (lf 132507192058031) (lf 15435874311)) (node (lf 3557138469) (lf 5436448837) (lf 1157563659344150720) (lf 14631206964)) (node (lf 3288719403) (lf 136904298930389) (lf 3178809) (lf 131956831289446))) (node (node (lf 1302663) (lf 855787295844155546) (lf 1080992019110232232) (lf 3539327)) (node (lf 87421711769747) (lf 5704884293) (lf 132507057856721) (lf 12214255633)) (node (lf 100616656707747) (lf 13893198023) (lf 3178765) (lf 16644489270)) (node (lf 62125695688745) (lf 1567303803253391388) (lf 3342667) (lf 62125695688745)))) (node (node (node (lf 73733) (lf 3959840803) (lf 123709890896033) (lf 3391845)) (node (lf 10403111059) (lf 9298010295745849426076) (lf 7584194605) (lf 1835141)) (node (lf 10805829783) (lf 1035941177349128326) (lf 140754200363224) (lf 16912449553)) (node (lf 1044931881915957412) (lf 8855446076609772716176) (lf 3522841) (lf 16913006716))) (node (node (lf 1122313) (lf 12617949332) (lf 195720318304324) (lf 3375473)) (node (lf 117108525703317) (lf 106115691323553) (lf 1957999) (lf 12080701492)) (node (lf 8265006124671624773776) (lf 8560262142083443753096) (lf 25636487230) (lf 109962437656616)) (node (lf 4094042157) (lf 119311307415701) (lf 3375413) (lf 1835226))) (node (node (lf 1679505) (lf 31339772813353) (lf 136905372803303) (lf 3375485)) (node (lf 10330428896601853558792) (lf 5570650179) (lf 1080995317913600174) (lf 16107044871)) (node (lf 99517413499043) (lf 14027432139) (lf 3195139) (lf 131953475846196)) (node (lf 7449468971) (lf 136903762026649) (lf 3440955) (lf 16644915306))) (node (node (lf 1695903) (lf 68723570860085) (lf 59930565173291) (lf 10201636888)) (node (lf 1286173) (lf 117111747322053) (lf 9445818464107210014928) (lf 13422362641)) (node (lf 127005875314855) (lf 1712209) (lf 3293453) (lf 116560715481146)) (node (lf 11216124826914660876304) (lf 139103322218715) (lf 3375445) (lf 11216124826914660876304))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9023f4c0c10791 0x15a433247eb82ba 0x1c23f7c52f0fdb 0x19742c247f18b0a) (w 0x1fce00380710abe 0x14fa3fac34b05cd 0x12b403647f78546 0x19bc2e544ad895e)) (q (w 0x156c32d8576895f 0x1fee00387f980b2 0x11322adc55b000d 0x15842bc47fd8982) (w 0x16143ffc0590af3 0x1c0ab87f88b0b 0x2a42af80068ff3 0x170411a48018ac2))) (q (q (w 0x33412748038ace 0x201e2b58622900b 0x18ba404c2ef087d 0x7c4041462f8c8e) (w 0x18d633786349017 0x1254241480d8cbe 0x123c242480f8862 0xdec40548118862)) (q (w 0x157c21980069017 0x10bc22045618ac2 0x205617a84429027 0x8ca40bc66f0c51) (w 0x145240cc21504fe 0x207622f881b8a96 0x207e2b8866d0a7d 0x19ca410c54d0a2d)))) (q (q (q (w 0x15b42f748238cb2 0x176e2b885da8bdf 0x151428b482584e2 0x16b632b85ac904f) (w 0x19b2414c42f0885 0x201c2e2482b8cde 0x20be3318600905b 0x20c6303861b0b8d)) (q (w 0x1812419c3b5046e 0xed441ac6230c8e 0x146241cc443106f 0x15b4303483b8a8a) (w 0x181e14a806c8adb 0xb5a2b7c56f0b91 0x5fc12c45c98416 0x20fe2b3862a907b))) (q (q (w 0x1982420c54f0a29 0x119c28b48438cc6 0x16c62b585b0908b 0x139a423c3a10769) (w 0x212633685710c7e 0x204a425c20b05a9 0x19742d0484d8936 0x213e238851a8b43)) (q (w 0x14fa428c46b0a29 0x186c2ce48239046 0x12ce259806c8b3b 0x1702429c6630c3d) (w 0x7b404148558cc6 0x216642a859690af 0x95a42dc17f08b1 0x1314226485d8552))))) (q (q (q (q (w 0x10bc227485f885e 0x218e217844a90c3 0x1fb42e14865898a 0x12c625884b290cf) (w 0x12ce01280231051 0x110a434c8371029 0x14fc33685710c3a 0x21ae415861c8cdb)) (q (w 0x20ca436c1990479 0x19bc2f348338742 0x15942c6486f8c52 0xa2411e456580e2) (w 0x21c624d85308b1b 0x10dc439c30f0895 0x21de40b861c90eb 0x183a305c66f0c15))) (q (q (w 0x198c2d7460f8cb2 0x15c4314844e90f3 0x14bc415865e90f7 0x15ac311844290fb) (w 0x191c2f6487f8c0a 0x170643c85c08bdb 0x8fa43cc31708ad 0xf8c21548818526)) (q (w 0x221609c80ee9107 0x221e132804101c5 0x12ea444c36b0609 0x222e1b7806d0822) (w 0x68a303c2970c0d 0x133c3ef488d82fe 0x223e21784310fb2 0xa62448c1450481)))) (q (q (q (w 0xc1214cc29b00ce 0x17c214dc2e306c2 0x20d41d845f18cb6 0x188241ac2f5087e) (w 0x225621f88938fde 0x2bc11a489785ea 0x19a42b683b29133 0x226e28487188cd3)) (q (w 0x156a44ec4950a5d 0x20dc21f455b8aba 0x227e17a843e8abb 0x22861d080af0765) (w 0x6922bbc57700b1 0x228e048808d08da 0x1c72452c4c90899 0x211a451c1491146))) (q (q (w 0x2ac11a48a7815e 0x22ae27085049153 0x121c24283550685 0x23423881a486ab) (w 0xf5c38644878122 0x1c0417a88ad8e0a 0x52421f871d090e 0x228c38c848f0c3e)) (q (w 0x942243c7150862 0x3341e9461f819a 0x16162c280709147 0x10fa2afc65d0abd) (w 0x22c621888af891e 0x22ce29882790479 0x1424282845f09c1 0x24403a80730a82)))))) (q (q (q (q (q (w 0x125429848b58126 0x1234247889a916f 0x90244dc0930122 0x22d438c48b98142) (w 0x172c3378594916b 0x172e2a085168b2b 0x52411e82930df9 0x121c37881550dea)) (q (w 0x1c8424a88b29177 0x19840a487151176 0x121c37881550dea 0x22ce0b8844e890f) (w 0xc9a45dc279116d 0x10fa185c2ed0616 0x1fb431048bd85e6 0x1c643fe87108fdb))) (q (q (w 0x6940b4846d08ce 0x22fe048808d033a 0x11340c7c18f09cd 0x125437884310982) (w 0x22ac38c44c18e22 0x24403a80730982 0x190431587150126 0x1c7428984870ace)) (q (w 0x22ae150853e8983 0x130422f87190986 0xb5414987210976 0x17c02e851305ae) (w 0x1bd43388091011e 0x1c7445f86f102aa 0x10c424385670c56 0x1c3202ec7150292)))) (q (q (q (w 0x1c7402e85170a9e 0x121e3f688b680bb 0x111202ec05d0df9 0x1c141d082f5106e) (w 0x13061f083d70e02 0x22fe2b486210881 0x1c8424a88b70cca 0x230602e87150862)) (q (w 0x1102461c4c90895 0x130438648c58c3a 0x130602e87150862 0x123c45a48c78142) (w 0x1c5446088c7091a 0xbd441b48b584f2 0x22d438e48c1913e 0x118422f83e8916b))) (q (q (w 0x141429d84e1077a 0x24403a80731136 0x123c38c80dd0126 0x123438a84950e42) (w 0x151c37e4073916a 0x123c390871900e6 0x1102039c715092a 0x60422e40758862)) (q (w 0x13861d083b2877b 0x28403984c10e39 0x13061ec870c80e7 0x226e1d082f510d1) (w 0x10c438683e30e02 0x1bb426087050142 0x1ce38a805d00e6 0x17445684311135))))) (q (q (q (q (w 0x1c32260c7010e2a 0xec2260c4c107c2 0x22ec390489b8742 0xfc42148543047e) (w 0x15ac33286050762 0x1bd431086230ad2 0x2bc1d082f5102a 0xf5c37687010e0a)) (q (w 0x23c38683e507c2 0x17438a84310126 0x20a202ec4c100e6 0x192c288407382aa) (w 0x20b440a44c18ae2 0x18b22b4c1550466 0x192e339856b8cb2 0x19322e7c6590b9d))) (q (q (w 0x5c4288844d107e 0x22b60b8844c907f 0x10fa45ac0af046d 0x55440948bb891a) (w 0x28417483c8918f 0x232e337863e9193 0x159e2b386610a5d 0x18a42b8865f0a5d)) (q (w 0x233613f85328ae3 0x145a467c4910a5d 0x161c03848d188be 0x234e25785fe8b0f) (w 0x218a46ac48f00e9 0x191c32248d7861e 0x236615082548c8b 0x1bf246dc4bf0a7d)))) (q (q (q (w 0x237638e86fd8a9e 0x24404782a105a9 0x1846317861091bf 0x227a470c16904a9) (w 0x139244fc42f0936 0x17942ea48e38936 0x239605d823e8bab 0x17ae33286590bd5)) (q (w 0x15c624d857110c9 0x1662473c54d0a31 0x196431045998cb2 0x1c241ff870c91d3) (w 0xeac37e841887ff 0xffe1ff805f00b6 0x1c1437ec3fb0e19 0x145438483ff11d7))) (q (q (w 0xbd4475405d80ba 0x199432c8621087e 0x1c8438483f10a5e 0x20d21ffc48f0862) (w 0xffc20287050742 0x1c643808431091e 0x1c5402e845f08ca 0x190202ec70907e2)) (q (w 0x1c221ffc4e50ace 0x180a02ec05d0a4e 0x159e17a83b10fde 0x159a301c6590c05) (w 0xc3c2b845678936 0x174388871907e2 0xba4310843e8e2b 0xc2433283370cb2))))))) (q (q (q (q (q (q (w 0x10bc24d85710a5e 0x152c38c87150e02 0x24c04683f10836 0x141a310c05d0e22) (w 0x10438c86f108da 0x112c193889f097e 0x191c31485e90c46 0x1804302866f0cc6)) (q (w 0x10bc17a83b10bfe 0x1c0418780930122 0x10ac1f283e10dda 0x1c1420c83a10c42) (w 0x23c02d805f07e2 0x1c8402e87110126 0x16c37e870880b7 0xec202dc7090a46))) (q (q (w 0x854119405d90fe 0x162431e859280bf 0xf2a067c071019e 0x10fa2c9c029005a) (w 0xd32300c44b10ee 0x196c2c1462185c6 0x10bc21887d48b07 0x19be17a805c8c47)) (q (w 0x1bc6014802d0791 0x144237ec03b10ad 0x11b428b464d8c9a 0xac406a82568e03) (w 0x8f408b80c68e0b 0x104403647118482 0x208c3164411881e 0xad403e82b28c5b)))) (q (q (q (w 0x86c15182728567 0x1c560bf8254856b 0x12d625a806b096d 0x12de29888430c81) (w 0x10bc226471989ce 0x15441ca8506889b 0x1fbe238851c8e43 0x14c2314c8cb0c51)) (q (w 0xf8c077482384f2 0x4f241ac0470272 0x109242bc11d0216 0x5a40cf4877871e) (w 0x33439548cb8292 0x23b6184845691d7 0x7ec02c85790b75 0x157e2af80068af3))) (q (q (w 0x1422477c4b709c9 0x124429848f18842 0x198c330887091e7 0x16430c857e8cc3) (w 0x2ac14382348aff 0x7940f1824c8157 0x160e2c1807083cb 0x12a625484ab00d9)) (q (w 0xb4247ac3930851 0x198c31b48f78216 0x170e32c85c28c6f 0x18ea47cc04701e1) (w 0x4d416b463b8c8e 0x23ee09b82d68c8f 0x10a4211813907d1 0x23fe1c3833691fb))))) (q (q (q (q (w 0xa6a480c04701dd 0xd84310429b805a 0x215e04788568c43 0x58a0b2c02b02c9) (w 0xac0b341638056 0xc1e016830682cf 0xc12180c02d0601 0xec0c34305805a)) (q (w 0x62e01d818a830f 0x4fa0c4c03b0311 0x244107413f811e 0x36e01c80da841f) (w 0x3620c2c03b0309 0xf440540d98072 0x4f6047813c9017 0x122025c0370095))) (q (q (w 0x23c09d4049806e 0x84604882108277 0x31a048c0910419 0xa406240c78052) (w 0x8360498398818b 0xe5a1ccc0930735 0x24c1cf43978126 0xde01b804c8737)) (q (w 0xc72026c02d0605 0xf418d4303807a 0xc7601e831e8637 0x222218fc0930739) (w 0x22c1c2439d805a 0x10e00f8042870b 0xe0a00fc01f0089 0xcc0b940458116)))) (q (q (q (w 0x566011815882e7 0x2d20fdc08903f5 0x8405940b58042 0x4b6043812c8167) (w 0x7f20ffc08903fd 0x10bc30041fd8112 0x1e2b180068707 0x1621cfc57d00b1)) (q (w 0x160402c45638af6 0x15ee2c4807080b3 0x1442038c58b00e1 0x193c288457d8ca2) (w 0x162632985108b03 0x184a288c6550a21 0x17942cf458b8c36 0x17862f285e08b3f))) (q (q (w 0x19322eec6630bb9 0x19642c045e58cc6 0x16ce32d85b28b03 0x16d22d5c65d0b55) (w 0x19742f945b58cba 0x164632b85908be7 0xe7a003c657000d 0x18f42bd439f8c7a)) (q (w 0x1c630c80708af7 0x6a02cc5e300b1 0x1ec00d40398072 0xee01d801a80f7) (w 0x6a01ec03d0035 0x1e400d407780ee 0x178e368801a80f3 0x6a300c6c10035)))))) (q (q (q (q (q (w 0x1b6400d46138d76 0x186e35b801a8c33 0x6a31ec6bf0035 0x1b7400d464d8d92) (w 0x1946372801a8c9f 0x6a329c6d50035 0x1b1400d46558dd2 0x1966366801a8caf)) (q (w 0x20a00dc6e10035 0x44041400f801e 0x4e00980828023 0x7a021c02f0085) (w 0x214021401f805e 0x7e042801e8087 0x122025c0270095 0x9c01b4049804e))) (q (q (w 0x20e34d85e2806f 0x184a2f1c68b0c01 0x1a8c30c46018d06 0x186633f861a8c27) (w 0x193230dc6870c79 0x1a9c327463d8d26 0x193e35786508c9b 0x1952328c69f0ca5)) (q (w 0x1a3c32b46538d66 0x195e34b86588cab 0x204a00dc6ab0035 0x119428d465982a6) (w 0x58a32ec3db0cb7 0x198e120823f039e 0x55440c469b8176 0xf401d845c8d4f)))) (q (q (q (w 0x1ade03480fa8d67 0x1a9c35dc8670a61 0x1a6a35fc27f0936 0x1afc3b0469b802a) (w 0x1b2360c74b0f16 0xda362c6af0e3a 0xa4120408d811a 0x12543ee46c98056)) (q (w 0x10c421f46cd8936 0x1b5624a843e8da3 0xa8c3b346d98c46 0x1b8621b88a48dbb) (w 0x1f7a372c46108ad 0x12543b946e9916e 0x30c148823e90cf 0x93610d824c9113))) (q (q (w 0x1f0a452c2f70761 0x4404149038a42 0x1c263848013001e 0x1452482c0c904ad) (w 0xf7c28c490788ca 0x242e15285849213 0x93a486c37b0635 0x5c4370490f8546)) (q (w 0x9ec0a882329223 0x5bc0b587f29227 0x1c3c36b8584922b 0x246648187c8922f) (w 0x156a48dc0af0e45 0x166a48ec3a3074a 0xebc221459b8bda 0x244a48fc2370a16))))) (q (q (q (q (w 0x178433b4913842a 0x248626187f68cef 0x111a33bc67704e5 0x149c3f0492382aa) (w 0x249e020832a924b 0x6bc13a809501e9 0xea494c5a10b6a 0x8d2495c013001e)) (q (w 0x24b610a827d0162 0x1602497c3a10b01 0x1e6a21dc3a30876 0x111a498c7990986) (w 0x10ec0d7493385ea 0x247417b8576926b 0x10c43ef43b98772 0x24e617a83b4926f))) (q (q (w 0x157a462c4c11189 0x1f321d1c3a3074a 0x1f4a49dc7cf0986 0x158249ec7bf0a46) (w 0x10bc40a4561886a 0x250617a8326927f 0x250e33285c30d4d 0x10bc2b44945919a)) (q (w 0x251e29387cc8ad3 0x2a43f94949916e 0x160411c84350866 0x5544a486650b86) (w 0x1a74369821504fe 0x15f24a5c3a10e16 0x252c3a2462f8c5e 0xe8a4a5c93d054a)))) (q (q (q (w 0x2c411c83b30296 0x8d405480f4929b 0x8e24a7c215125a 0x253c13949518162) (w 0x199432f85c30bb6 0x20942df494f842a 0x15dc412c9130376 0x233429883f307ea)) (q (w 0x15ec2c185a3129e 0x8e24a7c21504fe 0x54407a89538152 0x50c24081af00aa) (w 0x16042ed827304e2 0x854332865f0b86 0xfd425385768903 0x1204466853107e6))) (q (q (w 0x1c42c185a30b6e 0x1c2c13f853f0af6 0x6ba4aac6d30d3a 0x50c0dd857f0b6e) (w 0x9c41f983f508fe 0x210c2ee88cd0a62 0x255433986710b02 0x1a7410a827f0742)) (q (w 0x1f2a4aac7450e16 0x131c26687cf11a2 0x9c423f894692af 0x160442185dd0a62) (w 0x255c29f86730ce2 0x85413f89550742 0x11fe49e894b0fa2 0xe7c04a85a301e9)))))))) (q (q (q (q (q (q (q (w 0x251e10a8913046a 0x1f7a4a5c14b0ff5 0x242435a49558a4e 0x149c3db46b58d96) (w 0x25660a8823892af 0x14224adc4c90fb1 0x1fb4298495d8412 0x209610a882492bf)) (q (w 0x18024b0c0110c9d 0x17040cb49638022 0x5460a889130382 0xe7e1fb839f0c29) (w 0x41c055885901c5 0xd740a8839f0206 0x85413f88cd0a62 0x1e9402089430157))) (q (q (w 0x146448483db0e5e 0x1ecc385869d0fa2 0xfde484872e82a3 0x1ecc0a882650fa2) (w 0x8d42e185de82a3 0xe7c080810704e6 0x2334298835d104a 0x1d122e0c21504fe)) (q (w 0x1efc23f893d02a2 0x4c008861a82a3 0x14c223fc6f5001e 0x185614085df894e) (w 0x1fc237ac21b121d 0x6ec138490f854a 0x1d620ddc2810a62 0x130c4aa415182a2)))) (q (q (q (w 0x85413e88a8927b 0x250e29187be9153 0x3124aac5230e85 0xc9a4b2c10d013a) (w 0x124c27249678082 0xa8c40244938702 0xb84196830092d3 0x85413d895892d7)) (q (w 0x22a448987fe84f7 0xf9c32d495984ca 0x25b613f88708cb7 0x8e24b7c2650d7d) (w 0x139a4b8c0210046 0x13b24b9c1f90946 0x9ec0d749758322 0x8e2001c003012a))) (q (q (w 0xfc44a2427b9192 0x99444c48c984ca 0x3d40a589509133 0x168c24083a50746) (w 0x1c42bd87f10b6e 0x9cc33285c312e2 0x197c2ed827103be 0x198433843a3842a)) (q (w 0x15143ca448184fe 0x19864b787448b47 0x23a42e1827b1245 0x55424d85310cca) (w 0x854330872f07be 0x1f3c3e9827f0e8a 0x9ee3e881510b46 0x243c48584931251))))) (q (q (q (q (w 0x254c2b04661854a 0xe842c0872f82aa 0xfd4251890a928b 0x1b4c466853107e6) (w 0x254e13f870b0d3a 0xfcc1fa89731215 0x2c4178890a92df 0x9fc10a894492ef)) (q (w 0x1a7438587b3121e 0x254c33285c30da6 0x1f4c3a2827b0f66 0x5443e885a30f9e) (w 0xc2b0844084f7 0x1fc42da81550936 0x9c429f84c70986 0x170c2ed882b04e6))) (q (q (w 0x25b4332865f11d2 0x1c2c34e86d3042a 0x1d143e7827b04fe 0x5443e885a30fa6) (w 0x9ee2a687948007 0xe0a887d10006 0xd8418041518eb2 0xa0429845a385c6)) (q (w 0x204a0e0c1fd0382 0x63e42f849b031e 0x16d614084a30a61 0x1e4a0a0c141035d) (w 0x148c3e241af8a46 0xbdc24e8922928b 0x85413e895092a7 0x254621b85e484fb)))) (q (q (q (w 0xf4a4bcc4c30a7d 0xf1a4bdc0350062 0x24c215497d8816 0x148c3e3497f811e) (w 0x1e7a4c1c7e71303 0x102c1e64985835e 0xf36014802d0d2e 0xb42481c5231205)) (q (w 0xbd445849878272 0x262e263853e9313 0x224276498d854a 0x201c2be44ed8116) (w 0x25564aa874c931f 0x153c4c8c3e10a31 0x26561eb85189327 0x20ca4cbc8310769))) (q (q (w 0x20ce13280af05ea 0x146246ac15511a9 0x32c4a549998a9e 0x22a448982f105ba) (w 0x16041da80df046e 0x85430185990b86 0x1041d080af04ca 0xe84057893885bb)) (q (w 0x22a63db87a90b33 0x187413586351021 0x14fc0aa88d500be 0x23a446a426b8986) (w 0x9ae13586731297 0x9ac2e2880711a9 0x148c396426b9206 0x26641f2826b04ca)))))) (q (q (q (q (q (w 0x166c493426b928a 0x4b41c082f1110e 0x2bc132892d12b2 0x221c081812c8b37) (w 0x171c2b6859d1142 0x1fc42bd85a90b36 0xb740578673131a 0xf8439b87bd0f5e)) (q (w 0x1c7c37383e507ae 0xfec1e341038d62 0x153c08185188af7 0x166e02089408207) (w 0x261413581030fc9 0x109a081c98302a2 0x15b42c4426b8272 0x2552373c3b50b53))) (q (q (w 0x178433541038206 0xfd41f9890a8bc3 0x250646685b51207 0x21c62b7866b10e1) (w 0xbac29885eb124d 0x256400384a10702 0xf643d687350146 0x1b8c356827f07aa)) (q (w 0x243c051c5870e36 0xbae152871b0dc6 0x17ae3f182690d81 0x1b06212837f11c5) (w 0xfec36048e387e2 0x50c13a46c18f76 0xedc054892901ea 0x168410a805706ae)))) (q (q (q (w 0x8544a6890a80af 0x10f440040f5921e 0xd5c02b83b70876 0xff436281b701ea) (w 0x8541bf84250802 0x1f1c30182a50d5a 0xe84371871b121e 0x242c4ba827c80af)) (q (w 0x15c27284a10946 0x238c36083a10982 0x1ab413f82150f8e 0x4e429e871b0dc6) (w 0x199c32286650f3a 0x1cd44b6865f0bb6 0x19942e187e304ca 0x15e3f185eb12da))) (q (q (w 0x3d6415898d129d 0x253c4a386771319 0x14fa1dbc27f042a 0x25b432f882b127a) (w 0x15e02b87e30f8e 0x1eb439a80410155 0x1ab43dd83d507b2 0x1b8c35689410e36)) (q (w 0x19843d640ab8e36 0x2264496873507c6 0x244c0a582eb0f76 0x19142ed8819046a) (w 0x1994333865f0b86 0x1ab413f82150156 0x2ae29e871b0dc6 0x25bc44d897709c1))))) (q (q (q (q (w 0x199c301864512e6 0x1eb43dd89410cca 0x99439a83e307b2 0x1b8c356853d0156) (w 0x16fc1db40ab8e36 0x17041fa83f301ea 0x1c6c37186ad119a 0x28c3f842eb8156)) (q (w 0x8d44c687bb0296 0x170c41580f51032 0x85417586650cbe 0x1c6c37186ad04fe) (w 0xe8c40f40a38156 0xf643dd896d0cbe 0x2ac05182650e6a 0x1f8c371871b00ae))) (q (q (w 0x15e081827f02a2 0x1ad2051c9990f35 0x4b2055c6c30a9e 0x1694466888707ea) (w 0x171c2c186650b3a 0x1eac44c80af05ba 0xf5c1f087330f72 0x85415280a307ca)) (q (w 0x1c5c35486df04fe 0xb762a7890881eb 0x9c429f81df0fe1 0x1a9c2df85db1056) (w 0xfcc1fa88250ffe 0x9fc10a88cd0a62 0x1c2db893485d7 0x2a40ef858700e2)))) (q (q (q (w 0x244c138853f0296 0x176c4158819046a 0xbac332865f0b86 0x1ee4132827f042a) (w 0x28c1f283d70e66 0x1b7c354871701ea 0x3d64cc87908147 0x108a0a5c6bf0145)) (q (w 0x29c2b041df8a9e 0x13941ab890f0ffe 0x110449189710472 0x7e447485c30c8a) (w 0x14c438c86650cce 0x9fc10a81550936 0x29e13280ab0a7a 0x1bec37582dd0e05))) (q (q (w 0x52c13280a703f3 0x17ec02240a78146 0x139449187ff05ea 0x9f4276895312e6) (w 0x19144b881550936 0x199433388e90b86 0x9fc10a80a712da 0xe7a053c53d0146)) (q (w 0x16d413984a10202 0x210c2ee88cd0a62 0x1fca0a5c27f042a 0x9cc0a18433012a) (w 0x176c220823904e2 0x199432f88e90b86 0x26340aa849b0a62 0x9fc10a814b0ce2))))))) (q (q (q (q (q (q (w 0xb7433e40958156 0x2520a1c6950d1a 0x1fc204ac14303f2 0xebc4bd81438e5e) (w 0x111c2208239131a 0x23a42e1860f1056 0x126c29886650cbe 0x25413f821502aa)) (q (w 0x25c204ac6bf04ca 0x12dc277414b90e2 0x25404580890936 0x29c13f82150296) (w 0x40c0a880570146 0x128c0de871880af 0x170c45082391206 0x14f44a086650c06))) (q (q (w 0xf5c3918741015e 0x1cf43a5899907ca 0x1a04377827f042a 0x1d0a04ac7490d72) (w 0x14fc26187470a4e 0x15c3a480950902 0x141204ac1510206 0x15444c340a38412)) (q (w 0x1ec2053c79f0e6e 0x4e407841038a46 0x7e61c9842c8297 0x10b40788395006d) (w 0x72c14f811b022e 0x104201bc13905aa 0x9c620e82d30412 0x22c042832b0dfd)))) (q (q (q (w 0x13fc23087ac84fb 0x10bc44782f50fb2 0x15b41d084c1076a 0x226405785bf0b8e) (w 0x44427b842c85d7 0x102c29d84b10a2a 0x25fc1e680f512fa 0xf5c08140f58a96)) (q (w 0x146207ac0f50657 0x4dc16843a38a96 0x14ea1d7c54b0962 0x9c62a583af04e2) (w 0x1a4c1d7c1551065 0xa8446f82710cfe 0x9c61f083e50a96 0x9c439483af0f1d))) (q (q (w 0x3d41d183e507c2 0xcac1d140f5842a 0xcae44c872c84e3 0xe8426084311151) (w 0x171c2b6872d0756 0x148c290832b0b7e 0xcae1f083e504f2 0xe842e3856d1271)) (q (w 0xe8a1d7c0af1132 0x85407a82710656 0x221c42c823681eb 0x147423587af02aa) (w 0x24e2138c0af04ca 0xe844438597105e 0x2bc13883e10f5e 0x85405382d10256))))) (q (q (q (q (w 0x1e7c4ca87bd0542 0x1302053c0f50a96 0x20a430e812b8742 0x1ebc0aa82f5085e) (w 0x147422f846b0fb6 0x9c62a589950f7a 0xf8439b83af0f5d 0x29c13c827107ca)) (q (w 0x152c07a89950f7a 0x25410a81511306 0xb4409c8734814f 0xe542a8842281eb) (w 0x50413a42719192 0x16ec2d987ff0202 0x6540cb81c10b72 0x1040aa88b7094e))) (q (q (w 0xd74356871b0f5a 0x176c33588cd0a62 0x17142df856f0b62 0x406132827f042a) (w 0x99413881418d4e 0x25405382a509c6 0xa8407a819582a2 0x1e7404a81510aa2)) (q (w 0x7062678458832f 0x9943dd83d50281 0xf643dd4141854a 0x5440cb81410e6a) (w 0x65e053809509c6 0x3d63ce855101e9 0x1ba4138c5270f8d 0x85444c856f0cd6)))) (q (q (q (w 0x2540a880f504fe 0x3d60cb80a70542 0xe54298848d05d5 0xdc39a41978cd6) (w 0x3d40ca8298806f 0xdc05382690a5a 0xa642a882a112fe 0x9a4053852d01ea)) (q (w 0x115a01bc09502a2 0x23f43ec84fd09ea 0x182c1e98309061e 0x1eec1d087ad0aa2) (w 0x440098038832b 0x15bc0cb810084eb 0x85413281410d4e 0x406271827f054a))) (q (q (w 0x18742df81430885 0x45c07580c9032a 0xbd40e5829f0236 0x2343d687bb05aa) (w 0x1cd41f183d90272 0x1b8c38d81550202 0xa642a880370d5a 0x8540a8826901ea)) (q (w 0x14b415282a1012a 0x1ff201bc0a704fe 0x5fc0d040a7886e 0x8d441883b28193) (w 0x217c31484e681eb 0x131424d81e103b6 0x76408485788203 0x13b427381c306b6)))))) (q (q (q (q (q (w 0x217c0c7852f0a62 0x1914409843f0966 0x19d4474856b1086 0x10bc24d86730ce2) (w 0xd5c0224117898a 0x14bc1ac80448283 0x50421f88070cce 0x13b427285830bf2)) (q (w 0x14fc080842f0936 0x131408b830f006a 0x50e01a85848283 0x160412582550ded) (w 0x4240e18143079e 0x14bc298816906b6 0x204c21f84b310be 0x1904474856b1086))) (q (q (w 0x10bc24d81410c86 0x45c29f81010542 0x2ac3714141898a 0x64417a80b501be) (w 0xc401786d3118e 0x160c0fd80450002 0x15dc2de85910bfa 0x70c2bf856300b2)) (q (w 0x13b427284e70212 0x167432188130a62 0x941ad88531086 0x15c431586310ad6) (w 0x4040a0844b0706 0x10bc26281170a7e 0x85c2f240018936 0xa142ef4045886a)))) (q (q (q (w 0x14fc0b488d88157 0x53c3fc40b590be 0x4400786508203 0x263c21f41178e1a) (w 0x50e28682328283 0x63e47485c30882 0x64612788030b99 0xc720cac5e50b99)) (q (w 0x234c1da419785c2 0xc443f941c384a2 0xf4c308844e83b3 0x1a403384ba8467) (w 0xa66060823e8497 0x20a03ac15700e9 0xbbc3fd42a58a46 0x15a434942eb85ee))) (q (q (w 0x11b423586130c02 0x34005800908be 0xd6600086128657 0xf5c37843af88ce) (w 0xebe1d78094876f 0x8d21e6c6650a61 0x144c21243cf8d76 0xd6400d440b8852)) (q (w 0x184c039860086b3 0x2c004845f08da 0x142c4cb4073801a 0x55417a8815046e) (w 0x6940f3820e8877 0x18c013802b0342 0x10cc21a855a841f 0x10d610581a48867))))) (q (q (q (q (w 0xb5221ec0270056 0xabc12d44818272 0x1b2434344a382f6 0xac14982428967) (w 0x175412844b78052 0x12ee16d834284a3 0x1abc270c3e50295 0xa401382610cfe)) (q (w 0xa4013814a89eb 0x241d7801a8297 0xebe111800d0016 0xebc19583c90cad) (w 0x3400580090a3a 0x86c13f802d0052 0x642014c54f09ea 0x1a5c30c80cd015e))) (q (q (w 0x2401483d707ca 0xa8c10d800d0016 0x2432784f504fe 0x1a7c259800d0016) (w 0xa92014c68b0d12 0x194c0058009001a 0x24005800d0052 0xb629286528053)) (q (w 0x11720c8c5290c99 0x130c40842a5830a 0x8dc09585be8657 0x2bc130821302aa) (w 0x11b421e412b885e 0x1aac0958683075f 0x12bc30f412b8002 0xbd40e144b38b7e)))) (q (q (q (w 0x14741f08693019a 0x1a7c2bb854f123a 0x19ec33c801d07e6 0x180c1dc83b28387) (w 0x53c0e1852f0cca 0xa1c14284b3046e 0x5a400d849b079e 0xac23381a1087a)) (q (w 0x34005801d0012 0x84c33d8679004e 0x16120e1c0af04c2 0x14bc0b6828707e6) (w 0x7425980ab079e 0x170c332867b0cf2 0x9840578155046e 0x12540c8401d8426))) (q (q (w 0x1a8c0e18601003a 0x1abc2c6861b0256 0x24006802b0052 0x214200ec6890016) (w 0xf940a5412b8a9a 0x5b633f869f0297 0xd6200ec6af003a 0x2c004846b08ca)) (q (w 0x14ac20b4191801a 0x14b41db806100ca 0x1abc00e86570b26 0x2c004800d0052) (w 0x2c0048029005a 0x119c28d401d801a 0xb6290864c8053 0x179200ec01d0d1d))))))))) (q (q (q (q (q (q (q (q (w 0x362030c21d074a 0x7b40c3406581d2 0x8761d083d28387 0xac064c4670191) (w 0xb2013c01d004e 0xae329843f091e 0x6c349889f05ea 0x10bc429846d08e2)) (q (w 0x2400580270c26 0x10f4347402d801a 0x44138652876f 0x184c1db801b041e) (w 0x2c0048715005a 0x83e00e86af001a 0x1804132816d0ca9 0x1abc364861b041e))) (q (q (w 0x5b60058009001a 0x99433f814b0005 0x151428b802d0c02 0x2400686c90c36) (w 0x149c04140038016 0x194c13f88b70c9a 0x74154868b0006 0x3435786c90c36)) (q (w 0x1a3c0b6800b0012 0x1a7c0a5868e8007 0x2d2041c6af005b 0xebc309801b098a) (w 0x9943418655004e 0x19c404180b58c32 0x1b2430d80030c56 0x3400580090d5e)))) (q (q (q (w 0x15ac05a4003803a 0x186c00e865f1056 0xc33286af0d92 0xb40058009001a) (w 0xf7c37840038d5e 0x15140008652805b 0x20e006800b0012 0x6c04189950d3d)) (q (w 0x195401383af0c26 0xb430c82650d06 0x2c00486c90c36 0xc32b864f001a) (w 0xe004800d0016 0x13fa016c5730085 0x132429f4043871a 0x5a412a82a1016b))) (q (q (w 0x20e041851682db 0x9c1d786130036 0x83e006800b0012 0x147416a811f00c9) (w 0x153c34f40658012 0x9540c1809100ca 0x18c04186a300cb 0x1afc2f1885d0552)) (q (w 0x83c30080030036 0x194c00e86c90c36 0x2c006868f104e 0x1a3c35788210012) (w 0x10ec28688148107 0x227c015420f82aa 0x1a0c0138613085e 0xbd4039801b041e))))) (q (q (q (q (w 0x153c4ca8697015e 0x52c30c86c90c36 0xae00680090016 0xac312856d108d) (w 0x265434b82f5015e 0x1a4c0a5854f0c32 0x2400686c90c36 0xac406c402b8016)) (q (w 0x74004825504b2 0xb5422f809080e7 0x94c03e811f030e 0x18c005800901b2) (w 0xac34f414b803a 0x193c041868f0006 0xae006800b0012 0x1cc2f1814b10b9))) (q (q (w 0x180428c83e700ae 0x1abc23584710a8a 0x12dc30d802b003a 0x1a3c0058009001a) (w 0x1cc413864e80e7 0x3400580090ca6 0xf8434f40738d1e 0xac34786af0256)) (q (w 0xaa4032885c8107 0x64430d86bf0bc6 0x435186af0d92 0x2430080830036) (w 0x74031800d0016 0x1cc015868f0006 0x6e000801a8007 0x2401383af06b1)))) (q (q (q (w 0xc327800d0016 0x1a3c006800b0012 0xc3c2cd400380e6 0x2e1f085148013) (w 0x3617a8837041d 0x36200ec46310b5 0xe1449340278246 0x18e2a789948057)) (q (w 0x4aa032c46d0a39 0x2bc006407387c2 0x52e1f089068107 0x8da0c8c46b0015) (w 0x1c5211bc14f042e 0x5343fd43598552 0xce20a6c8130cb2 0x4021d7c39508c2))) (q (q (w 0x8fa080c2f705de 0x58c12143b78222 0xede14983b68773 0x12b220bc10f01f5) (w 0xc036443b8006 0x10f6001860680db 0x222a256c0030961 0xc38844b18006)) (q (w 0x12a600184a88967 0x1aca208c0030821 0xc01e44b78006 0xee001803a807b) (w 0xe203dc00300f5 0xc03b40398006 0x1e6001807880ef 0x9d227ac0031255)))))) (q (q (q (q (q (w 0x3c30c40038006 0x9d637680110026 0x14361ca85510859 0x14562a68209059d) (w 0x108a2b1c4a51179 0x110a2b8c39507aa 0x50e47485c30286 0x14ac08e810b01f5)) (q (w 0x46c036410b87de 0xa0c2bb411b86de 0x128629785330942 0x95a0edc1db1315) (w 0x1e1a2b9c2590386 0x120a2bfc7651222 0xa5c21d458d891e 0x164e10585008b23))) (q (q (w 0x65e19e8197067d 0x36a19fc0c1078d 0x166e07880ef0136 0x16862f285cd1009) (w 0x1b622d2c21b0c5d 0x22522d8c4951126 0x125422045c18936 0x90404d84b28b8f)) (q (w 0x131c153853e8bab 0x23c02d84288bbb 0x16e38e88dd0126 0xec2047c2a111b5) (w 0x14ca049c3f305e2 0x154447e42f187ea 0x177e00a80fa8a67 0x6940d1814502cd)))) (q (q (q (w 0x17ae24f85768bc7 0x8f22fdc14502c5 0x22dc22082790292 0x15ca300c4950862) (w 0x16c386460781b2 0x14fc0f0844c80b7 0x51425941e1899a 0x30447c460f802a)) (q (w 0xe842b3461187ba 0x94612886328acf 0x90230cc27f0a61 0x9fc1e7461b8182) (w 0x175400a8572879f 0x22ac12a461f8966 0x167e2cf86088c53 0x1bf227ac01109e9))) (q (q (w 0x4425b460980b6 0x18ce02d800f0026 0x18ca013c09f004d 0x4c32a464d90f2) (w 0x193e02d8011001e 0x4400780130c25 0x22c3f8461380b6 0x195621b88c28ca3)) (q (w 0x245a2c6c4310b19 0xcc48a46598d42 0x25611180948067 0x4020ecc03503b1) (w 0x10bc44b40238046 0xde0c680368203 0x104e20980690829 0x105626d808109b9))))) (q (q (q (q (w 0x1b6203ac49900e9 0x63402b44db88fa 0xde111803680af 0x7bc26ec05b09e9) (w 0x198602381a289eb 0x202a335c0470349 0xd941824677824e 0xc7433cc33b067a)) (q (w 0x4c00786528cf7 0xe62329c05b0022 0xa1ccc37306be 0x3ea001c05b001e) (w 0x126c3c4467d813e 0x106603384188cff 0xbd4340c30f0705 0x195618786548d07))) (q (q (w 0x952343c4310da9 0x13241c146898306 0x1162347c30f0d17 0x5e40d041838306) (w 0x1a56000875e8d27 0x1a5e246837f09fd 0x142234fc20905ad 0x4e421546a388de)) (q (w 0x1aae2a885928d53 0x1d72330c46f0cc1 0x44409d46af8992 0x19f6091867c8277) (w 0x192359c01701b1 0x103403640658a9a 0xc02206c05b0812 0x1ad61e383cb07aa)))) (q (q (q (w 0x96422d867708b1 0x4c4b1467780b6 0x74412246b980b6 0x125408046bb83a6) (w 0x16c00989608203 0x1b060e781668d7f 0x1b22e3c4310b8d 0x1b1602d84070806)) (q (w 0x1b221dc05b0875 0x16c025406d80b6 0x12602d80488097 0x12b221ec05b0879) (w 0x16c25844ad80b6 0x12a602d84a88963 0x4a208c05b0821 0x16c007401380b6))) (q (q (w 0x4602d8010801f 0x164208dc05b0235 0xaa412a405b80b6 0xa34145806c8b23) (w 0x13ee27d84268517 0x18dc2c0826d0909 0x116a136c6730ce2 0x209a364c459121a)) (q (w 0x5dc01d46d588ca 0x1ba605f806c8db3 0xa46148828f00d9 0xf1a376c1e70121) (w 0x242378c3d9081a 0x19c0b146fd8392 0x31a259c4b3018e 0xc12c41198232))))))) (q (q (q (q (q (q (w 0xac430482af0e1b 0x6c610281b08e23 0x118c38ec6770e29 0x35412d472382fe) (w 0x1d96100819c8e5f 0x9ca3fcc27f11e5 0x9ce13f86190bc2 0x9122f0c29b0671)) (q (w 0xe5444147fd82c2 0x1a4e0ae86929003 0xce41afc35f05cd 0x15440fc480385f2) (w 0x1aa62a886a883f3 0x202e034806b053d 0xe8419185ef0b11 0x4ec212481f861e))) (q (q (w 0xe542a8857b0277 0x20961fd857107aa 0x187441589790fbd 0x1f5c18787aa9053) (w 0x20ce00087ca9063 0x1f5c3ee88310d15 0x23a4221468b8d9a 0x211e4ad87de9063)) (q (w 0x136a336c6230cda 0x1f643f380b510d6 0x5543a340b58fbe 0x110c26d875d8eba) (w 0x188c41848518c46 0x21ae07d83ee90b3 0x64182887180d2 0x14ac03f829b002a)))) (q (q (q (w 0x220e1d0877e90f3 0x1ee2443c2910479 0xb0c212488b8742 0x22c43f042c38846) (w 0x225e366843e9127 0x224e44b88930fc9 0xc04034836110d5 0x1fc2958019002a)) (q (w 0x227e0a8878a912f 0x6c60a381b10339 0x3ea450c1510f19 0xde41f748a9821a) (w 0x57c03643bd877a 0x15c245ec8870186 0x230e237889f0aa2 0x6c40ad86e901b1))) (q (q (w 0x56e00a817704b2 0x1e220d8c8c308e9 0x5443c286e98002 0x11ac03188a19142) (w 0x22f4291815b0362 0xf1c45483bd078e 0xadc040807f002a 0x149c03f80810572)) (q (w 0xccc19a832d05fe 0x56e2958879112e 0x14120d8c12507dd 0xa8405a43bd8aa2) (w 0x1a400a886a90f3 0x64182829b0362 0x21ae02b87608363 0x14fc3e784c50f95))))) (q (q (q (q (w 0x230e3258910912f 0x1b343f0848f0fc9 0x19cc47488929193 0x6c629581b09127) (w 0xc02466c8590ce5 0x1f400c801510e2 0xf1a438c15b0c42 0x56c31083ef1152)) (q (w 0x1f44388333002a 0x18820d8c5270362 0x21c609283ef0a4e 0x56c43881b10021) (w 0x6c60af81d482b7 0x1320adc52b02b5 0xa72469c32d05c2 0x109214ec06900d6))) (q (q (w 0xba443c48d98216 0x7c422e852311b7 0xc1a46ec8d303da 0x1ada46fc33106ca) (w 0x238e0268307002e 0x11bc44f48fd87de 0x241e00087e29207 0x7b40f8845d11b5)) (q (w 0x5443bd48db91a6 0x58c486c23d1213 0x15342a5806b053a 0x11ac2368505060e) (w 0x7c40f488df02b6 0x23f2489c8dd0a46 0x146247ec07d0536 0x27c12c49158ab2)))) (q (q (q (w 0x2454212810b122f 0x1b34298491d87de 0x1f8445787e49247 0x23f4199891c915f) (w 0x7b429188df0536 0x20cc3e748fd8566 0xccc0ef891d8fa6 0x237c14d83ef11c6)) (q (w 0x117446e891311fa 0x7c403e88d30a46 0x22a407841df83da 0x22a246ec09f01b2) (w 0xa6c1f748a9813a 0x108c331890291fb 0x70c386837d09e2 0x13c615c846108de))) (q (q (w 0x4c00786b70609 0x27c08588dc8d6f 0x13c420a845304b2 0x13c609282b91152) (w 0x13c423584650829 0xccc19a86b706fa 0x56c47e812511c6 0x77c46f88d30536)) (q (w 0x29e0b880a683bf 0x752152c4670549 0x14ac0ef416582ca 0xcc41b2839683bf) (w 0x14142898556872f 0x13243ed44f1872e 0x117405a46b78fc2 0x2376040831b0e1b)))))) (q (q (q (q (q (w 0xf5c46e82e10e19 0x20415082e909e2 0xccc0f481ed03e2 0x77c03e88a9078e) (w 0x227c23180b489e3 0x141428982bd047e 0x1c3615082e9072e 0x117408785c908f1)) (q (w 0xc0400b82e101f6 0xef42a883650842 0x204278870d07ae 0xccc0f481ed03e2) (w 0x77c03e88a9078e 0xb8448b803c8843 0x362278c47308ba 0xf7c12c870d813e))) (q (q (w 0x23f6170831a91bb 0xccc15988dd09e1 0x11cc47e845c89e3 0x225a481c33311fb) (w 0x11741208149119a 0x5c180831b1016 0x215c16b810f01f6 0xba448183df0a26)) (q (w 0xfbc45483c70666 0xf5c47e48cd8c42 0xccc21084f1119a 0x18841f788a9078e) (w 0x1f40f881ed03d2 0x77c0ad82a10102 0x13c603f88708843 0x21c62788421056d)))) (q (q (q (w 0x22a4466c663113d 0x118423185a307de 0xa8417480b509e2 0x146446e83ee91fb) (w 0x117c2a685a30386 0x13c447e846b08da 0x56e43881df02b6 0x56c210c4210571)) (q (w 0xe34319415b89e2 0x13541de44f389e6 0x10a408582bf001e 0x168c05a855109e6) (w 0x13c415082e90ae2 0x56c03182af0aa2 0xf1a0adc1df10e2 0x125434744f39152))) (q (q (w 0x1f7c3f387ad0fb2 0x1a3e357875a8c67 0x56e278815b0841 0x1f9c3f187f90ec1) (w 0xfba357c78b0fbe 0xd941cd44f389e6 0x137422a845306fa 0x168c1f784f311ba)) (q (w 0xabc27887d108ca 0x188c44988968737 0xa84174839b08a7 0x18841b982c28737) (w 0x11ca161c4f109e6 0x168c1f7870d107a 0xb0c19983d908f6 0x1084278839b00c6))))) (q (q (q (q (w 0x77c278887102b6 0x1414239415b8a46 0x14ac0ad41df8aae 0xb0e2ea825882b7) (w 0x90a1cdc30f12cd 0x29c3a242438522 0x1f3c3e587cd0ede 0x1d3402b8762814f)) (q (w 0x22a41f744218f1a 0xd8644383610482 0x11563c5886b0e95 0x13763c2857f0e75) (w 0x1d32139c21504e5 0x1f843bc87db1222 0x1f541cd873089e3 0x7521cdc7a90e8e))) (q (q (w 0x241c3ec4557857a 0x149c0ad457f8fce 0x1c36311889482b7 0xabc27847f99192) (w 0x22bc30e88170f3e 0x236c23584710ff2 0x7c40f6845d0c46 0xc1c46982e907e2)) (q (w 0x1e62435c15b06d6 0x118443c4871892a 0x1f3c45887cc90f3 0x48415885550856) (w 0xdf422e8013030a 0x23a4415853f097e 0x1c34332865f08d2 0xa8443c88c90a5e)))) (q (q (q (w 0x21e61f887e70032 0x4843cf854f0855 0x1fe41be87d30026 0x21e42358465082a) (w 0xc1c19983f110d6 0xa6c46988df073a 0x1fe6174815b06d6 0x18942b6889b0f75)) (q (w 0x1fe629187f890d7 0x21e63f385c10fc5 0xae2449c45d0c45 0x118405a42b98102) (w 0x7c444982a110f2 0xabc48a489383da 0x57c34d8078855f 0x7ac15e81d51142))) (q (q (w 0xabc28c82b303d2 0x224c235847108ca 0x10141f882e90602 0xdac4b583bb0d8a) (w 0x7560ad87f907f6 0x19b405181490aad 0x77e150847303be 0x11b404680f10c0d)) (q (w 0x4fe159813f122a 0x1f4a051c54d0145 0x28c157c8c90e1a 0xbec22e81df027e) (w 0xe5c0ea80170032 0x7c40f681eb03d2 0xfc4174808100fa 0x101436283c107f6)))))))) (q (q (q (q (q (q (q (w 0x25ac3fc84070776 0x1f42051c15b06d6 0x4fe0ad87f907f6 0x227c0eac291047d) (w 0x1e1c2d8878c83bf 0x49c12c41eb82a2 0x70c47382b70566 0x5920e1c46d08be)) (q (w 0x146433182c1057a 0x245415781b508ce 0xba418080190386 0x1b141e083fb07e2) (w 0xdac3fc83bb080a 0x28e09f80a302b6 0x11940f581d51229 0x4fc051846b08e2))) (q (q (w 0xfec1b583f105d2 0x1fe420283bb0782 0x9fc3a840a382b6 0x28e29380a2827f) (w 0x1d520adc07f0571 0x1ef20b2c77f012a 0x188c43c41b58742 0x7b623783008387)) (q (w 0xabe3ef843110f1 0x28a159c46b0601 0x13243ee40a38a56 0x130c3ea42b78fae) (w 0x188215bc2b7098a 0xfec1ce42b980fe 0xe5e00780fa8583 0x95a1ddc1550ec5)))) (q (q (q (w 0xa8c05a44078cfa 0x118c05ac78b0eee 0xfbc03484068aaf 0x2092203c5a30602) (w 0x2ec19f810b0572 0x47427942b9878e 0x7ca2d8c3ef084a 0x5400781890366)) (q (w 0xfbc085837d023a 0x626182829b00d6 0x6ce3b988670da1 0x16120f9c6870f0d) (w 0x6ec14181e50062 0xa8c15a87f70dea 0x13243fb41bb8436 0x1e343ed87e10ef2))) (q (q (w 0xccc198842283cb 0x19b634387de8c0f 0x1ddc39a82630375 0x9f4356878b0e96) (w 0x12bc2ed85ef0cce 0x187431288071056 0xf642ab87e70cda 0xd3c1b280f30b62)) (q (w 0xc04026840707de 0x1f442a886070b46 0x6ee3ce80a305d2 0x227c466815f0485) (w 0xb040f681de8487 0x6ec1b5839d0782 0xa8c0f941bb8f3a 0xa8c3bc41df8366))))) (q (q (q (q (w 0xa8c3b941ed8f1a 0xd3e151876a83e7 0x1da0ddc5230375 0x2ec148806d0362) (w 0x4cc28641b18186 0x6ee29381ba880f 0x198a2abc1510f05 0xfbc46c8015013a)) (q (w 0x11ec3e883310666 0x19b622a829b073a 0x10942aa82c90479 0xccc25b815f0c0e) (w 0xde431044b78662 0x1b425b86878b62 0xb042bd80c30176 0xcc419984750fa2))) (q (q (w 0x12de23d866d05fe 0x95c0c2470d8aae 0x4e406280150136 0x18842aa81370102) (w 0xccc2d88607084a 0x11720c2c47b0662 0xb042bd81850d0e 0xccc23a84b70e1a)) (q (w 0x19b423d8331065a 0x70a0c2c1bb0146 0xfc41b5830108d2 0xa8c12b876e8387) (w 0xfbc22987830cfa 0x114e1d08140865b 0xe5c33e84a30169 0xdf41f785550266)))) (q (q (q (w 0x237c1748607084a 0x105419988d30536 0xa6c174832d08d2 0x134234830500d2) (w 0xcb6000879a816b 0x1b621cbc7970f3e 0x117612b82550136 0x20a2239c71508e5)) (q (w 0x1f8c3bb86d10546 0x11cc23ac78b0fbe 0x8f2239c8c905d2 0x7cc3c3447b82c2) (w 0x18e433984830a7e 0x62c0ce81491062 0x11ec06282b7002a 0xb2c09c808100da))) (q (q (w 0x18842aa81370592 0x16c430384250682 0xcd419988c905d2 0x11a431182ff0662) (w 0x11cc19983c708ba 0x6140e180b50fa2 0x2d60dd80a305d2 0x6a062c7ed0c31)) (q (w 0x3c32986130022 0x2d629380b48037 0x1dda0c2c09b0071 0x148c05a41bb8436) (w 0xccc1988424816b 0x7ce08788f68387 0x4761f7811d0851 0x472091c12307dd)))))) (q (q (q (q (q (w 0x17bc32442c98aa2 0x1e2404a875e866b 0x11ce24884e688bb 0x79223dc4fd05a9) (w 0xa0f2c4f10c96 0x190427344a381aa 0x13c61f28998896f 0x836106807f09e5)) (q (w 0x188403f83730275 0xdce04a87508277 0xa7411e45558ef6 0x1ac12a89990bf6) (w 0xe740c484248c0f 0x1ac1088527082a 0x26620c4c3050c0e 0x237c05181890666))) (q (q (w 0x11c4235833311a6 0x62605a804d08ca 0x95409185fb06c1 0x29a108c29b04ae) (w 0x188c21f861d102e 0x245410885271192 0x28c0c482e900d6 0x11ac1998305073a)) (q (w 0x2d4026846508e2 0x11c42358554814f 0x266405380b5009a 0x228405a804d0666) (w 0x11ac2388465014e 0x16c2026c0b5009a 0xcfc19885270276 0x1341eb857b0582)))) (q (q (q (w 0x2d41eb8999016a 0x2d42388555009a 0x29e05a804d00c6 0x1e7c3cb80010d15) (w 0xba405389990a4e 0xe8c05a804d07ae 0x29e05a804d07ae 0x168c18083650b61)) (q (w 0xb041eb80a708ca 0x2452053c0b5009a 0x4ee05380b50666 0x72416681b10279) (w 0x30c036823d038e 0x29c05183c7067e 0x13417f82910666 0x1dc00d41898276))) (q (q (w 0x57c00dc07900f6 0x6241e086c5048a 0x2d423882910d36 0x228409d804d05fe) (w 0x4ee05380b508e2 0x156411f83bf0a31 0x215c1f74189853a 0x1f4c419868a8363)) (q (w 0xba409d8527038f 0x17bc1cd413b814e 0x188c22188b70c4a 0x149c3e988590cca) (w 0x8fc12082790292 0x153428c83bf07be 0x11ac23682e90f2a 0xb0647389088423))))) (q (q (q (q (w 0xf7c3ca81b105a1 0x84440582c10a26 0x11b415985a306d6 0x134051813b08d6) (w 0x36209dc0a7016a 0x130c3c341b18246 0x6cc0ef853f056a 0x197c474882b0bb6)) (q (w 0xb3413c85310cca 0x42c079807d0122 0x6ce3e783ef09e6 0x24540d882570fa6) (w 0x149c46480bb067e 0x1f40484211878e 0xfbc08580fb05aa 0x844289869b0312))) (q (q (w 0x1ac22f846705d2 0x168c180806906d6 0x6040c2418988ca 0xfba108c25704aa) (w 0x6cc3c642b592ca 0xad405c88c902a2 0xf1c29389090422 0x24403e813c8173)) (q (w 0xf7c48482cf05a2 0x62440580b90a26 0xc04034806b06d6 0x119422f84670b46) (w 0xba402680a70276 0x13629180b50146 0x1f32048c48709b5 0x14ac02640a78862)))) (q (q (q (w 0x4ee26187e48173 0x1f9a0c4c3bb0e99 0x1d020d9c7df0122 0x221a108c75502aa) (w 0xe843dd42b58292 0xb4c27e84288583 0x105c3ce83318aa2 0xd861f7852b0216)) (q (w 0x1b4103855105a9 0x3e623c83ef01f2 0x3e21cdc4fb0849 0x3e63ce82c906ca) (w 0x1d8424a803704e5 0x1e2c3f387df0e96 0xb2419883650522 0x118c3ce83ef01e6))) (q (q (w 0x14ac051836101f2 0xb8c08585230a4e 0xe6c19980b9002e 0x2e400b82e30216) (w 0x95c23a40378fa2 0x238c1e383d90362 0xba429188c91152 0x95c464847481e7)) (q (w 0x5c17480f30246 0xfbc29185270a56 0xb8c08581c305c6 0x10c43f040f3802e) (w 0xdc07987d081f3 0x265201bc0b90146 0x119c0e340f38a96 0x70e11f89088363))))))) (q (q (q (q (q (q (w 0xe6a139c29d1219 0x72c03642c987ae 0x15340f982d105aa 0x42c17e82c90f2a) (w 0x72e17183ef002e 0xb4208ec54b0239 0x2443e642c99016 0xb2411e827903ca)) (q (w 0x9cc236845f0a9a 0x61c0b1825d023a 0x237c03e812300d6 0x117c0e588e3060e) (w 0x42c174846b08da 0x6429583ef002e 0x834212411d85c6 0x7cc0e141cb87ae))) (q (q (w 0x22a420b84f30a26 0xa9207dc3ef01f6 0x48c26f81c384ae 0x11dc07d807f00fa) (w 0xbec17e81cb0362 0x5c08582e105d2 0x47417180190a56 0x42c46f840a81f7)) (q (w 0x70e0e184768363 0x137c0e184671239 0x238c03f807d0246 0x70c232891c8387) (w 0x14ac08e80fb0362 0xdc293852307de 0x5c00c82e305c2 0x6ca01bc0a30172)))) (q (q (q (w 0x1d843f3878b04fe 0x2e63ae805c8147 0xc1a07dc46b060d 0xbec319411d88ca) (w 0xba4293852b016a 0x7aa05ac037080a 0x64293852b0cc6 0xfc4174846d0566)) (q (w 0xfec20283c106d6 0x71a05ac0b5006e 0x149c295804d05f6 0xfec20282e9016a) (w 0xe341be404d806e 0x1f9c4358850816b 0x100435480c70cc6 0x6400b833311be))) (q (q (w 0xc14183846f0f3a 0x149c01b83f106d6 0x15fc3e882e9009a 0xe5c4cc891c8363) (w 0xc1c0d880fb0666 0x148c026803706d6 0xc1c23082ae809b 0x90c3ce40fb85d2)) (q (w 0x1b141fd82af08c6 0x149c29580fb0782 0xdc1b583f105d2 0x155a07dc523009a) (w 0xfec00c852b0cc6 0x119c08e83010782 0xdac02680fb08ca 0x1ac20c4037806e))))) (q (q (q (q (w 0xf2c06083ea81f7 0xfec1e141b18786 0x70e00786be8367 0x14fa0e3c84311e5) (w 0x17cc48741cb90fa 0xca41ab838483d7 0x7ce2b285fd064e 0xe2121c4390895)) (q (w 0xfcc2bb425d81a6 0x18ec33a427387ea 0xabe36e877a854b 0xace3c487f70ee9) (w 0x1e1a164c0bb0795 0x1b2170c7850992 0x1c4412b42e38726 0x19c413681c68603))) (q (q (w 0x9b60aa85c6838f 0x18ac338816d0dc1 0x15441fd857082db 0x154409c8800860f) (w 0xae615c83c28663 0xcce42988430c01 0xbde17b84a5087d 0xf541fd82b90735)) (q (w 0xba445d804c8573 0x6ce1ea81b2809b 0xdc2178c28705e1 0xd7421f435787fa) (w 0x5bc266844c86bb 0xd8600786b882df 0x227417783f50299 0x210c03084db05ee)))) (q (q (q (w 0x10bc488862b10a6 0xccc0b64061892a 0x1f7c0308777029b 0x1ab4371871b0fb2) (w 0x1d8406288c680c3 0x1f64295878b00c2 0x1f9c3ef84950e96 0xae43e840618f76)) (q (w 0x3141838150818b 0x1843ce852b0f16 0x18629184790a4e 0x3162a881330b91) (w 0x17220b6c13905ad 0x9543bb42b98aa2 0x14fc3fb81690542 0xccc31586710dc2))) (q (q (w 0x13243f3852b0f16 0x1fb405543078fb2 0x7ac1a1439b80ea 0x18ec41584830a7e) (w 0xbcc17686670cbe 0x14ac3c580a30c32 0x125426483070ec2 0x1f9c21785270fbe)) (q (w 0x1b8c38d87d90f5a 0xb3a030c06108de 0x28e10585510522 0x24a0f5c22d0769) (w 0xca2183c5630a16 0xca60458085061e 0x9f638182f504f9 0x672030c52300c1)))))) (q (q (q (q (w 0x247c2f243bb82c2 0x45a1e0c85310aa 0xe843b541178026 0x26c0af8572880b) (w 0x1ac11f8887018e 0x8841778032882b 0x15ac2c086d10dc2 0x105e1d0842f11d2)) (q (w 0x221a20cc2150981 0xcfa21cc06d02c2 0x264059447587ba 0x1ee400087bc8133) (w 0x444089823e8167 0x16430b83f88227 0x5d60ba876487f3 0x1f3a030c0610afd))) (q (q (w 0x1aec36244878002 0x204c011843e894b 0x148c03044cd885e 0x8e054802280c3) (w 0xb3209fc13f0a61 0x49c07744f3840a 0xd6c1ae44fb8242 0x73c087806c86b7)) (q (w 0xd761bc834c821f 0x22ca011c0b10045 0x1d8227ec21b0c5e 0xe4c148451384be) (w 0xbd410d84528aab 0x1ed43d38771092a 0x41e08383f88aaf 0x1e143ea85570fb5)))) (q (q (q (w 0x13243db43f98c46 0x158e26487a88aaf 0x40402e82b50171 0x8ac298405d85ea) (w 0x157440386670d1e 0x105424688510282 0xaec15f806d077a 0x108c21483e5026e)) (q (w 0x158c17a805d07e2 0x11b423585570742 0x56c031838d0c46 0x18b4439405d80c2) (w 0x1dca080c6230173 0xe84187874709fa 0x155c2b182e10992 0xe842d28910856b))) (q (q (w 0x1ea43d0877d0ed2 0xad405c82bf8e7e 0x1c441fc80b98c46 0x41c1da42e18542) (w 0xd3e1a7877e820f 0x18ac42981df05ea 0xad415f81ed10e6 0x8ca05cc6230172)) (q (w 0xe840efc90511c2 0x8ce18786230aae 0x52410884f10c3d 0xf4a15ac7b70b8e) (w 0x162c15a83a1120a 0x21cc315863110a6 0x8ce311830f0466 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8389533799),(1,113261375897751),(3,14647012050793696116740),(4,12101528029849228484633),(5,1153058409375604937),(6,25692699261632521009700884),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,9298240003517040574610),(14,1085498367583641769),(15,145140366901257),(17,25692219556204164505796614),(19,10403119255),(20,136904701575337),(21,831994842449396930543895257113),(22,213307940339721),(25,31132275009963457316519940),(27,129758010237125),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,77380144857966264442429647),(34,229253677752355),(36,11275534473),(37,13423018121),(38,13135131245652913725538),(43,1080962870575276073),(44,15089778950057228369924),(45,1139541013624791229),(46,12856981857887437499585537436435022682479218593203412095852647),(47,11363464597822077575204),(48,136355080093915),(49,136904298897601),(50,1121528812863496361),(54,13691617436),(56,222654191763462),(57,1121528813467541697),(58,195720250826797),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,25692699261632521009700889),(70,13423149193),(71,25637544127),(72,1035896640953155644),(73,12544348966810664149065),(74,131952670105653),(76,10182981076687983411221),(81,72846082585455016682102953),(83,15705309283),(85,208915598319661),(89,1135039061720621140),(90,8892402623948269371590),(92,5111746645579663452953982780375143),(98,8892344059559652171935),(99,954848893111279762),(100,9187518980837935972488),(103,16322195773351311785984006),(108,86871620378770),(109,100066162565266),(121,136905372737749),(122,227806659927713056307292815380),(124,138554169589859),(125,1135030266232471725),(128,8634112114890417709118),(129,16980279380),(131,56494705069932317411900250568668610564),(133,990912328102060178),(135,112162870960283),(137,12148023453),(139,123159128162462),(140,995412076083191954),(141,130306960498860),(142,9187528014428355788997),(145,990912328102043799),(149,1121528812863561921),(150,19327623196),(157,1135039055815106667),(158,1008894837821505688),(159,14020390286112150356027),(160,486442641329258546),(161,15532464787827211018276),(165,1153058409308496073),(166,824258246000599143),(168,123157383282747),(172,10773132750418941878306),(173,113812272791734),(177,94569275629730),(178,8855392020768249675860),(179,98967590576290),(182,9445746381770938777753),(183,196819493969961),(185,10846928735012546469922),(186,7121231435306416496776),(193,1071984270166646959),(194,106663500767381),(195,1035923583082487970),(196,1135006073419169829),(197,1035927981531652258),(199,15532644931812305838116),(200,1153058409979584713),(202,170980635459634),(203,70126184012814281074090120),(215,2072768),(216,74961665948361060144152757),(217,1013430326977437892),(218,138552693194835),(221,136351656140851),(224,1085496718383702182),(225,136353267695774),(227,7768472397364624291697602515845179),(229,563010433809350718),(234,112163139526804),(236,31132459499919443769819140),(237,210014304608303),(239,7010586963372864585798),(240,210030746722351),(242,76170960747878315168432252),(245,102761830983068566870712357),(246,1135009372893577279),(249,812122518387698581976068980742),(252,72846082657525256110481568),(253,1369121227842879528),(254,1369155862660497452),(255,1369155862660481064),(262,39881302545943306615117570471076888762),(263,107597534220988089853354004),(264,954862088324022309),(270,188022193176598),(281,2776761319732369525445065953791759780852588617),(283,1387139475112747028),(289,1612349146650951747),(293,138554371817629),(294,11437260581316170539046),(296,13245014476742516326422),(302,873798943896707223),(309,9445746396616224940185),(310,1603350194001715241),(312,2031851),(313,117270416607518954876960772),(314,927837191354384408),(317,141303956250848),(318,1477297239432437777),(325,112163139592379),(328,112163139592373),(332,117110606307481),(333,14228742341),(334,1135019818925662394),(338,3137899),(343,105565600006207),(345,14094393438491462467694),(347,131957100691567),(348,8892344059559652171936),(352,16644735059),(353,7822243745501602414744),(356,990909029164687507),(366,1121520016569147545),(368,41875428520588603228023012264989114536),(369,1085491219281576092),(373,1724175665335251888982071854546948),(376,1711436583582212125),(379,1603350193397997645),(384,113262651170966),(385,126457260597442),(386,116561924366530),(387,13135613073079688339529),(389,180324806451208),(397,113263121064130),(398,126457663250626),(399,1080987069898670280),(404,180326819766289),(405,199019188805674),(406,131954281259111),(408,1085491218744877209),(409,229260322119787),(410,3023177),(415,990910679572979865),(423,954865387798429759),(426,109419962021667378075025450),(427,71334925378498971968291012),(428,1040437629345521833),(429,195719647174733),(430,1076488967493869762),(431,941365035351441603),(432,927837192025522216),(441,1080969475766157371),(449,495455339551440964),(450,184725470322764),(459,138554573111488),(460,131956429430987),(461,68726657818669),(462,121510263562434),(463,28110624701342274331738116),(465,136905372737752),(471,72846304040963891955007624),(475,1139516820744839325),(476,6936791017816621072532),(477,6678514083336373452936),(478,72846562344933714600403120),(480,126034132639500296744484900),(486,230905831325756),(487,37782916625420250870333460),(507,1153058408838635544),(508,623992510446736261346921726054),(511,4612194985665668808784),(514,116560447037494),(515,72846082657525255842046111),(517,9187528011130357809312),(518,123709890928812),(520,139103322218668),(521,1135030266232520916),(523,8539161870528404977430092264374276),(524,1860040527677186101),(528,9298239979326845288572),(537,1751954682080706564),(538,8892375584755768656008),(540,918840439003750556),(541,139104127639708),(542,139101912703165),(550,196819964190758),(553,486442641530585138),(554,1117024661466939560),(558,1080966177231274096),(569,13577366650333441122352),(570,990909029500231833),(573,77380144835433420281069728),(575,927840490963058740),(576,9445746381771072995481),(579,131956428742759),(585,13577312605488443662409),(592,7870515798429806254981881165643780),(593,927842140230459543),(594,8744752106866795258004),(596,132507057873052),(598,139104396091548),(599,3383607),(600,1067481769648562348),(601,64079746917623837158973586),(602,138554573168874),(603,1873559574775955504),(605,181424519471173),(608,227055728476210),(614,7220805245081456353340006162628614),(621,1603407919570575428),(622,108207494967665988298145850),(624,9187491964736656015496),(630,202317723713553),(632,136904298733721),(633,7121298999746791547040),(634,131405465313438),(637,972882533544042632),(646,72846082657525255842046112),(648,237501088940082),(649,1116991667460038697),(650,9187564022333177299117),(665,614091105568206139407254225089),(682,8892344068356080902325),(685,14351864145614343290884),(686,3984938119419493122068),(687,14499438098204019703812),(688,1769969080590188548),(690,224853215019014),(691,563012082002993225),(692,255041340459950029028301619241),(693,3449191),(694,3514709),(695,3547445),(696,9445818456959310536905),(697,1035928530884771990),(699,14315015698961427202052),(700,188181697009966716149051817988),(702,233103042428978),(703,138555110064358),(704,231453774987314),(705,213858098741254),(706,22971287871306513439047684),(707,217706389438470),(708,235302065684530),(709,3514711),(710,1630365194897940554),(712,106115422937254),(713,77380144857966264442167465),(714,2547993),(716,1531270607449530393),(717,7969813182946242404488),(718,3514649),(719,2793753),(720,29621708125840470060711961),(721,13624737989),(724,187473309876274),(725,3219749),(726,3252519),(728,557139516679146727225459032250),(729,3186987),(730,1711436585461309485),(736,563012082405703748),(737,3449141),(739,195721459228708),(740,9445818439364976648352),(741,139104932995304),(743,3449143),(746,954862637811957911),(750,210014304657455),(751,837759151493054619),(752,70125519893996081396629640),(753,8560099994902725992584),(754,229254751731762),(757,117269973957713831009583108),(758,3481929),(759,3514697),(760,3187019),(761,3219787),(765,94569275646117),(769,3449173),(772,113262516822174),(773,3383639),(775,954862638013374616),(776,7859218298442515480729),(778,208915598368813),(780,1711436585125765173),(781,117110136406169),(785,15705358435),(788,210019003187310),(791,197368914526258),(794,3383659),(795,3416427),(797,3481963),(798,900826588974825544),(802,3481969),(803,9445602263833278390425),(806,8781695141206379839646),(807,113262583988382),(808,215509715238918),(810,196819762864201),(811,954869784503271508),(812,8485961682852914757660),(813,136904701452441),(814,136904701550793),(816,8892235963821471350937),(817,99517077930132),(820,1715922041267961876),(821,8560194570494699405465),(823,3615976216347537907748),(827,1044962119962255526),(828,70125667485961969869537416),(829,574473699432992604957456220296),(831,1080966173539803194),(832,495455339551465540),(833,495455339551563849),(836,127006345191599),(837,72544183289042120400044100),(841,8560329681232299581576),(842,1080962875004870708),(843,9445818464106940571729),(847,9445818439364976681120),(849,77380144848943669944123561),(851,11363757331797856657449),(853,72846562344937564031951017),(855,114857251139427585899315380),(857,107212988154007),(858,8302025742198999892116),(859,1135035764393869423),(864,103915929772194),(866,121510733455532),(868,1044962120566325414),(870,131957099831405),(872,195720318378052),(874,1139547610426187969),(880,196819762864166),(882,1085498367583789254),(883,3615944689499939160084),(884,1080966173539754042),(886,1080961228892078247),(888,1013427025690697876),(890,1396148323836420118),(894,1080961229026295973),(896,140754200436905),(898,106115154305177),(900,119860593279134),(904,113262651236535),(906,127006345191593),(908,4612194985665668546608),(910,1044962119425269926),(912,72846562326919315621159088),(913,132506654793897),(919,855784545655709849),(1012,972894630655205529),(1013,99517145047188),(1015,1153058408301666473),(1016,215507366182918),(1017,19948973277228446670438404),(1018,986402131136774339),(1019,210014103363639),(1021,1541626551262151142884897198227460),(1022,846776247359185044),(1023,14499483139698522718212),(1025,8560212598639050645640),(1026,11437260579666835947545),(1027,3481957),(1028,1603340847549161539),(1029,1135019818724311220),(1030,3121515),(1031,1630371791967707210),(1032,1630365194897940522),(1033,195720318345252),(1034,1603335349118509092),(1035,3383655),(1036,11363757331797856657444),(1037,1121528813937500376),(1038,1121528813870391512),(1039,31133455799765102011908146),(1040,136905372795073),(1041,208919893876844),(1043,139104932921537),(1045,3383679),(1046,2924853),(1047,3416405),(1050,8301940162808614428822),(1051,1607831801718931476),(1052,3615944689499939045396),(1053,139104932790465),(1054,127005875314838),(1055,33249260510079333622497321),(1056,1121523865665339585),(1057,3416445),(1058,140754200354985),(1059,136355147202671),(1060,1724940787072729136),(1061,9445818439365110866080),(1062,1603350194404778020),(1063,136903694819497),(1065,3416421),(1066,3416373),(1069,1071984270166646953),(1070,106115422937238),(1071,196820165517350),(1072,196819494158374),(1073,196819964190790),(1074,196820165517382),(1076,29621818896386251586568212),(1078,846776247627620519),(1079,2941257),(1080,128655746375789),(1081,1612349146651181129),(1082,1612349146919657545),(1083,8302025743848334500000),(1085,1860043277530087462),(1087,187473309761572),(1088,139101174407316),(1089,116560715472954),(1090,8302007716801951219848),(1092,117110941851805),(1093,131955623329875),(1094,8560329682332281020552),(1095,136355617038435),(1096,99517010829460),(1100,93090424327064095132295193),(1101,186923151433796),(1102,208915598762076),(1104,76171182108828090672513192),(1105,1540276157235519513),(1106,1531274456545771597),(1107,1531270607113986073),(1109,25637150830),(1110,13208364209366475661353),(1113,13208332681418425950249),(1114,93090424309049696622772249),(1115,208915598762044),(1116,12148047893),(1118,7859231815839272689813),(1119,231454446207012),(1120,3984938119419493163028),(1121,1724937488067649577),(1122,486442641329111076),(1123,1603340847884443689),(1124,138554573144173),(1125,1044931881914916901),(1127,1711436585461702748),(1128,140754200436967),(1130,1603343596931948585),(1131,196819964190793),(1138,117110606307475),(1140,3449189),(1141,954846689523851287),(1142,130857454854215),(1143,4612194985665668710460),(1144,633898146602654643770208157857),(1145,1711436585461702716),(1146,9445818456959310471328),(1148,7969898756287098986644),(1149,9445746381770938777757),(1151,65289632134584929007206536),(1152,7969898756287098986646),(1157,188185928729950706669736476676),(1159,1765445692505063430),(1160,1612347497383387177),(1164,14630748266),(1165,6198790602642570936341),(1166,138554573111520),(1168,1720437187243630647),(1169,1711499815500619836),(1170,138553162956906),(1175,231453775011890),(1176,131957100380271),(1177,1603340846676647972),(1179,16644915299),(1181,131957100642415),(1183,1603338097897578532),(1185,2072800),(1188,1711491018400964668),(1189,1896077572711030825),(1192,1878059875398467634),(1195,120410751189076),(1198,77380144848956864553558189),(1199,196271215050812),(1204,11437247068867953836057),(1206,1711436585461309493),(1212,210014305083454),(1216,2072824),(1220,1603343596932210761),(1222,210014304690223),(1223,196269402898482),(1224,140754200305865),(1225,136904298799297),(1226,140754200305877),(1228,136904298922177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472812,get4 s2472812 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472812 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4c0b484f10585 0x171c46386e10292 0x13044a8861d0c56 0xa3c28a42b5892a) (w 0x1d4c27885d50bf6 0xad410a825704aa 0x1ea43d0877d0742 0x8ce31182330e7e)) (q (w 0x1ebc1d0830f03bd 0x188c05c82330f7a 0x1d6c448866283bf 0x157410a80a104aa) (w 0xbd424a83a10282 0x1ed43d387db07f2 0x188c0ef87850faa 0x2d400b830283bf))) (q (q (w 0xff41a3840b0216 0x18423584bf00ba 0xb6c1c1405d871a 0x6a42c381d9000e) (w 0x88410f880f090a 0xe8420b82b50c72 0x1ea43d0877d092a 0x1cfc34886c70dfe)) (q (w 0x11b4235805d0202 0x17603082a10c46 0x1adc43a886f0011 0x1ef43d7874d0e6e) (w 0x14641f2805d0fc2 0x11ac0ef80b905c2 0x102a02ec06108da 0x8fc44d82bb07e2)))) (q (q (q (w 0x854050856d0eb6 0x136c0a0855d0c4a 0xe3417a84950742 0x1f543da87a70fb6) (w 0x77c02e82e10f0a 0x18c311846d08d6 0x205c32a405d80c2 0x1e6417a84db0c3a)) (q (w 0x226a05ac78f0f22 0x18ac05cc82f020e 0xe0c22584970932 0xe8418786b705ea) (w 0x1f84358871f0f5e 0x11ac3118791016a 0x1743cb806100ba 0xf0c27b803680bb))) (q (q (w 0x1741fd83d70846 0x18ac46b405d80c2 0x1e0c26481510666 0x1e94030846d00ba) (w 0x1f34030846b00ba 0xccc31540b580ba 0x2d43e9410190e6 0x17602e87cb00ba)) (q (w 0x174030854b04f5 0x2840a4886880bb 0x2d617a823f047a 0x10ac2cd812708f5) (w 0x23409c83e501de 0x41e2a5846b08da 0x172085c3e50a31 0x5343ee405d8a4e))))) (q (q (q (q (w 0x174243414d8002 0x8ce0a488b883bf 0xffa0efc1df0fa5 0x264c196427b8936) (w 0x1740ef806108ee 0x1eac17a868a856b 0xad423880010166 0xad6293805d00c2)) (q (w 0x18ac24f849d0171 0xe8417a88d70d02 0xf844cc879e8173 0x18426280b90f5e) (w 0x1743f2871f0d62 0x2e60ef82b50f7a 0xaca0efc1850cc5 0x1f743a487751186))) (q (q (w 0xfec1eb83c2856b 0xafc0a687d2857f 0x17429384b5006e 0xad20a6c0610172) (w 0xad615b879f0002 0x112c31588531099 0xb9c18487cf056e 0x8f40a4815f0036)) (q (w 0xa44362862307da 0x2ec0f28403056a 0xdc15f83c30792 0xf6c0a68527096a) (w 0x2e4030805d08ee 0xadc08087a48037 0xafc31187cd0fa6 0x17429384b5006e)))) (q (q (q (w 0x18400d84710172 0x4061b784bc8037 0x21d20a6c65f0a69 0x15ac00087ab056e) (w 0x1f343ac86190cca 0x12d44648037057e 0x6c02e86e90a4e 0xafa0afc0610172)) (q (w 0x18ac42987d3009a 0x1ebc217830f10ca 0x2e402e815f0fca 0x149c25a404d80c2) (w 0x6ce0d9803702bf 0x17402684711142 0x6e03080b90036 0x1f2c23b89930f2d))) (q (q (w 0x136030801b00ba 0x424140890b0a7d 0x19c404885c10926 0x1e9c19982f50c82) (w 0x1a84311804d08e2 0xadc3da870f0dae 0x1f5c3ed85270faa 0x18400d878500ba)) (q (w 0x25423887a6809b 0x23cc33288e91312 0x149c3ea87d704fe 0x174030804d0eb6) (w 0x6c3ed87b50f0a 0xdb410685b0809b 0xafc0d985a3006e 0x1843e583fb07ae)))))) (q (q (q (q (q (w 0x6e02e801b009a 0x6a026c5a90761 0xbd4026401b8a46 0x2461b38508809b) (w 0x24205cc01b0a2d 0x10bc026409186de 0x27408680c6809b 0x43600d8820813b)) (q (w 0x207c21f84bf0d2d 0x15f440382f511ae 0x43a0d9c3a1085e 0x27411f8241053a) (w 0x24740868794821f 0x7961308728821b 0x6c106c54b0a2d 0x18bc0d94241821a))) (q (q (w 0xb5c0e888f08367 0x6940a286c102ce 0x20a14ec20b0346 0xad61d0808384ca) (w 0x1cec39380830ef9 0x2ce05987b48587 0x9063cb82410659 0x434120854f0171)) (q (w 0x9061f2851e8173 0x10bc0d942db8a9e 0x2e43cf41b38742 0xb862a7800a8173) (w 0x2e4181c54f0a2d 0x146a05cc10d0036 0x1fdc3b7410d87ca 0xcb61f388f88613)))) (q (q (q (w 0x2e21c1c2c70349 0x74c08d40b98a46 0xd461a884ba8237 0xf3a1d8c2050775) (w 0x88c02b43bb842a 0x41e08382da80af 0x128214ec5510539 0x12440e343cf8b6a)) (q (w 0xfb609782d4838f 0x15f21fcc0b90fa1 0x4432b43ff8c76 0x4c008863c8807) (w 0x4c2014415801e 0xf9c0954403801e 0xa7614e8064882f 0x6940d081e70315))) (q (q (w 0x11ac2a5800a83cf 0x90e18882428017 0x2d223bc3330ce1 0x14ac1fc447b885e) (w 0x20e287808287f3 0x1c02243c17b0345 0x1c4c2c244918a9a 0x1d8a24bc6a50db6)) (q (w 0x69224cc75b0d2a 0x44416b44a18096 0x2e629580b88223 0x105420182b508fd) (w 0x12a13ac27506c2 0x152c236829d0482 0xad61a48370853b 0x12121b0c3330c81))))) (q (q (q (q (w 0x11b41204371886e 0xa2c16842418a96 0x11641bd845a8807 0xde41bb845686f7) (w 0x116c27a845686ef 0x10de26187b6882b 0x116c22b81ef09bd 0x12ee49987a888ff)) (q (w 0x1fd2264c5451089 0xf422d44db8632 0xa9429f403b8076 0x130c24784310906) (w 0x13f618c82e6854b 0x145617a84310ab9 0x160225dc5c70975 0x147e4748445045a))) (q (q (w 0x161221bc4370f71 0xdb408e455787ea 0x12ce2598662823b 0x47605c811d006d) (w 0x10561bb82e50829 0x22ca2b1c17f0e39 0x5c413180cd04a2 0x142c4514251861e)) (q (w 0x146a128c251061e 0x12941ef87e9006e 0xcfe1ef833f0182 0x1f9a22bc2e508ad) (w 0x692252c7df092a 0x9aa103c20702c2 0xc54173426b87b2 0x120c40689228af7)))) (q (q (q (w 0x33e01880ce8b0b 0x1df22d1c3990bc1 0xbd43d645a59312 0x16962d287868b53) (w 0xc601a80310439 0x8762da8273079d 0x652139c58b07a5 0xf3e3cc88050862)) (q (w 0xb4e0e681d305a5 0x1d9c394821b079d 0x16a62d487ba879f 0x1d822c6c4c30b19) (w 0x1fea2d8c78b0776 0x10aa04bc097020a 0xa1c1cf410586ea 0x10c444e88b706b6))) (q (q (w 0x1d642980751086 0x36a1adc3151005 0x6822dac31d002e 0x5de06d815d02ee) (w 0x22042bf45c18072 0x176e28b85d58416 0x176c165832d0ba9 0x20403e85b48597)) (q (w 0xc4c2e0432d8316 0x1c14069817b0006 0x68c3358145065a 0x1b2165c0470596) (w 0x4d41b282910ffa 0x11c47c833d0676 0x68c30482cc8b6b 0x206040807d0402))))))) (q (q (q (q (q (q (w 0x68c16682530315 0x7bc0c542538102 0x247410585030346 0x57419c836d1102) (w 0x247423783910596 0xf8c02380d31102 0xb2c19c450381ce 0xb2e023846f0722)) (q (w 0x24721c8c0e71101 0xe41c882f90596 0x57407383e30a06 0x19ac0a282530522) (w 0x11c105846f0cc2 0x220448e414581d2 0x5161f180e7028a 0x27c14d83ef0f7d))) (q (q (w 0xf8c17c836b0072 0x11a4023869307ba 0xe1c19c409f828a 0x66422d42cb862e) (w 0x1dc16683150333 0x20400180d1024e 0x11c34980e9048a 0x206073814508d2)) (q (w 0xd6e068835b00ed 0x5f60be82010345 0x11a4023809f0595 0xe2c2a9409f828a) (w 0x220418282d70672 0xc5c44680db002e 0xa44234817d0006 0xc140cc8244860b)))) (q (q (q (w 0xc18b809f0522 0x3a41ee83e307ce 0x514234817d01ce 0xd6c148409f808e) (w 0x1a4c04f807f0102 0x206023814508d2 0x27e14884f300d9 0x2f419e833b06ca)) (q (w 0x4bc03b88f9062a 0x1a4c04080d1024e 0x36a068c469008e 0xcf405b837510b6) (w 0x34400183170b6a 0x204023846902fa 0x1b4102825281a3 0x39e0c282f90522))) (q (q (w 0xc06d8201090d 0x614073833b0626 0x2dc05e80e502ee 0x36e0688081008e) (w 0x68c0ae817b0659 0x34402382010cd6 0x2472074c0810b6a 0x22040c581a30416)) (q (w 0xc4c2e0801501a6 0x16d409c80e90006 0x20402380db11f2 0xe3c3df400381a2) (w 0x58403683670246 0x1fc0cb80d503ce 0x2f4073833b05ca 0x23e40c2804701a2))))) (q (q (q (q (w 0x36e0018081025e 0x184406d80190cf5 0x11c001807f025e 0x8f2001c0d10102) (w 0x109206dc15d0526 0x39e1c78337073a 0xe74074c1230f7d 0x3a2091c0190536)) (q (w 0x48c19b839906ce 0x27c237801901ce 0xd7c19b40e7824e 0x27c073818505f2) (w 0x109407440e7824e 0xa4c29b82d081d3 0x104a00dc01b0826 0x6e00d852b0a4a))) (q (q (w 0x3a400d84110afd 0x39c197831d05ca 0x23e405e809f00d6 0x11c03f8127025e) (w 0x11c423780d10102 0x4e43df401b8006 0x11c00d859b013f 0xc23880610102)) (q (w 0xdac0ea401b81a2 0x6c06083c908ea 0x27c47c401b8102 0xc23880610102) (w 0xc4c47f406181a2 0x1b416682f90e22 0x8f40c281610336 0x15fa04fc29301b6)))) (q (q (q (w 0x27c238846f01a2 0x6c03080bd01ca 0xe02380810006 0x23e200dc3b100d9) (w 0x20605e8061826a 0xc02388850f7d 0x5740ba8010813f 0x584102866a81a3)) (q (w 0xc5c19e838700da 0x206040804708d2 0xc023888507f1 0x1efa040c09f0102) (w 0xf418a809f87f2 0x2214040812f01a2 0x240402380ed016e 0x4c33c403d8006))) (q (q (w 0x3b4060846902fa 0xc480812f008e 0x221404f803d0102 0x1f42001c003008e) (w 0xe00183e307ce 0x68c0d0820502cd 0x2061bb834c807b 0x158a04fc2330769)) (q (w 0x12742f540b788ce 0x36e1d087b081a3 0x1ec43e185150f45 0x39e17a87ae81cb) (w 0x3a63e484950f85 0x1e62076c3a1079d 0x117c10641238862 0x4d61d087b2825f)))))) (q (q (q (q (q (w 0x1b220a2c8210f3d 0x26c25940198032 0x20843ca41758cc6 0xf320bbc12f08be) (w 0xf843f74185831e 0x6040ba418b8a9e 0x21da0c7c25504ae 0x2e438441978812)) (q (w 0x4ae1ed812a8333 0x44007803b0331 0x12cc13a40138026 0xf84009819908ce) (w 0x4400783d707ca 0x266408b400f822e 0x1c82007c64f001e 0x70a008c20b08de))) (q (q (w 0x26243b9400f801e 0x117c23380948027 0x12bc1e886f48077 0x66618b86e4822f) (w 0x10a4213839507d1 0x135c26a800e8337 0x22d4416820e8343 0x2bc0aa825f0426)) (q (w 0x46c1b683ca8387 0x3a0eac23f03aa 0x10e203cc07b00f2 0x3141f5407b9112) (w 0x9c425a40c582ee 0xc6400780c503cf 0xf0c173804b02fa 0xa641b1857b06de)))) (q (q (q (w 0x1efa100c07b06da 0x8041eb82338a4e 0x5f400780c5096a 0xb9c1e1804b0632) (w 0xdb41b783630af6 0x1e2062c29900f6 0x119c0f3407780ee 0x57403b80c508c6)) (q (w 0x1e611f823d0176 0x31623383830a2d 0x3140f384630869 0x754060823b0096) (w 0xdb41b180770af6 0x67a03cc07900f6 0x12d2062c4630416 0x5740a380c50916))) (q (q (w 0xdbc164807902f2 0x1f8a03cc07b06da 0x119c4c041478986 0x1524099842883ab) (w 0x79c41381b083cf 0xc640ea817d001e 0x1dc2bd82e70096 0xa4c11e829902ba)) (q (w 0xda41b782c900f2 0x1e603d836d06c6 0x1ee22c837b09bd 0x4f20aec2ad001d) (w 0x65412641138226 0xf842ac41958436 0x11a40d8c5170a36 0x79e2a1810a83ab))))) (q (q (q (q (w 0x80626884d3001d 0x8fa126c2730b11 0xa4c25684f90222 0x94e2a4853a8223) (w 0x97e09c83e30859 0x2054139c2310769 0x9d6260861d0bfe 0x10a214ac2950d3d)) (q (w 0xa54208429b871a 0xab63768254852b 0x1c1442e80d301f9 0x19c0e282770a56) (w 0xb5a069c2cd055a 0x190a07ec1390aa2 0x1c42db41c5917e 0x35c01c4277835a))) (q (q (w 0x1cb40e187b08073 0x1db43d187430eae 0x70e03187be81af 0x148c06d8523035e) (w 0xb26207843c855b 0x61a14ac41d0529 0x95406c81ef002a 0xaec09983bd04ae)) (q (w 0x10f41c9840b058a 0x172c22f846d0a76 0x6bc28c829503ce 0x13e447d41878a82) (w 0x15040c384ad0a72 0x61e4a181af0b96 0x130426e821b0edd 0xa541d985ff102e)))) (q (q (q (w 0x8fc1f885190142 0xa4c08886230a76 0x11b42a085250a42 0x117c0c381af055a) (w 0x41c0d741118b96 0x44406b8943030e 0x11ac23683ab030e 0x35e08185230b96)) (q (w 0x146406b83d70f7d 0x1dfa06bc5410a46 0x1f420a41038586 0x41e1bc84df06ba) (w 0x20608384570101 0x1dea009c0130ed1 0xc243c140ed81da 0x14c432f882b1276))) (q (q (w 0x1c54083c8c90fa6 0x15642958279057a 0x2e40bb84670a2e 0x25e43e641118a46) (w 0x4d40e341878546 0x1f4c3e684310986 0x148c0bb87cf030e 0x14ac3b787830172)) (q (w 0x44411f809b107a 0xc6c23f409b8172 0x153c08783ef06ee 0x5c04d83e10836) (w 0x145c0bb852b0a46 0x5e05c802908ce 0xfba04dc3490101 0x1a4c03b809b021e)))))))) (q (q (q (q (q (q (q (w 0xf8420d854f0096 0x145c0bb852b0a46 0x43e05c802908ce 0x158c11f8279020d) (w 0x5dc29585230223 0x5c08780b908ce 0x1fac03b4187813a 0x20404d8069018e)) (q (w 0x20605c817708ce 0x61c1f781190221 0x5dc233810f0a56 0x5c04085230172) (w 0x1e0c13f8758802f 0xc0c4984081820e 0x31e42280b88137 0x148c05b80810fa5))) (q (q (w 0x153c00b80b90a56 0x153c4224081818e 0xe84091855c818f 0x1ca43c782f5015e) (w 0x232400b87510f22 0x2040ea80810a46 0x2072040c0b90a46 0x20405c879507c2)) (q (w 0x1d9c0f280ec820f 0x43e3a882af0f22 0x223400c81c902cd 0x12c087817f0192) (w 0x2e4233852b020e 0x5e0408491002e 0x1f34040c1c70fed 0xe8449d87830f9e)))) (q (q (q (w 0x1f4c053876f0f66 0x2e4291852b016e 0x124405c846705b6 0x4342ac40a7802e) (w 0x2e42338523108a 0x1e52064c0a7002e 0x29c00b80c90482 0x29e1ef8028802f)) (q (w 0xa400b83d70f29 0x6600c803c8193 0x1a743858075096d 0xeac49d87cf0f9a) (w 0x1d6429188c907ae 0xf5c0fa87d307ae 0xa406485230922 0x1a742bc403d802e))) (q (q (w 0x124c27681dd0212 0xcac491852f08e6 0x18d433386410a7e 0x187440388531056) (w 0x1f32083c4c30b8e 0x1f3c1eb810707ae 0x1f4c1eb83db0f4a 0x6dc29188c907ae)) (q (w 0xf40d2814902ce 0x640bc8491031a 0xf6c053804b0192 0x6623380170052) (w 0xf6163886d00f5 0x1b426d831f0569 0x8fc36280c3077e 0x1ee472816100ee))))) (q (q (q (q (w 0x1f4c061c95f088d 0x9e411d83cb05d2 0x5240b086c500f6 0x15640be803d034a) (w 0x145c34988c9096a 0xf5c025801902ee 0x119c053802907b6 0x146a00cc0170a46)) (q (w 0xafc01b803d87ae 0x247401e801680f7 0x247201ec5230032 0xf401b8523057e) (w 0x6400b8523096a 0xf4236881a807b 0x1e22053c01707ae 0x13c43e740c98a56))) (q (q (w 0x23427041078f36 0x43e0f486fc821b 0xb3c08a81cd00d9 0x1932088c36f05a2) (w 0x212208ac00f09b2 0xb4208cc98d03ee 0x1d9a087c2d7021e 0x48e394873d04c6)) (q (w 0x1cca0b0c137084d 0x5406c4107820e 0x36607b8076802b 0x25a203bc0bb00ed) (w 0x8404b40bb8436 0x25e23e85848043 0x3de285850f0781 0x59e24f81531265)))) (q (q (q (w 0x5f6312856d1135 0x1160a780f70089 0x1e0207bc3e71075 0x153c0a541878172) (w 0xc0c3bd41af8ef6 0x13c43bd41c98f06 0x119c23288830206 0xeac0c3874f0392)) (q (w 0x167c06f41038f06 0x32c05281c9876a 0x2d433388228197 0x1e1c2d28431100e) (w 0x19fc3c085270efa 0x4bc1d588830f12 0x7563c181870206 0x1e1c05ac4310169))) (q (q (w 0x7543c685210526 0xeac3be877b1106 0x61c3c181af0206 0x1dfc4ca87828207) (w 0x153c3bd41038206 0x52081c7830206 0x95412c8187824e 0x117c41041af8302)) (q (w 0x7961eb884083ab 0x14220f3c3d71039 0x212a0f4c20905a6 0x111a0f7c1390aa2) (w 0x3462bb80d102ae 0x8ee230838b09fd 0xb3c09b820900d9 0x9062a8829105a2)))))) (q (q (q (q (q (w 0x143214ac0b901d1 0x80c28042ad87c6 0x68402181a1001e 0x54408140438aa2) (w 0xaee0bb80b8856b 0x6620eac1d50d99 0x754438419989aa 0x40a0eac52d094a)) (q (w 0x103413542c38a56 0x82c1ca86a285a7 0x75414a42e58aa2 0xa720eac52d094a) (w 0xdc15f42958316 0xa760a882c2806f 0x78e22781e30895 0x159c1f981670aad))) (q (q (w 0x18c1f087550ea6 0x1bcc35e86851332 0x23a4415898d06e6 0x25439c86650cbe) (w 0x10ca173c10308ba 0x180c21f83b5014a 0x26342c140a591d2 0xbd410e80a50ce6)) (q (w 0x1d5439287530742 0x266403183e507c2 0x1bcc0a882e7027e 0x126c04a86850d7a) (w 0x4fe22e81030842 0x8f2173c133001d 0x1b42087c293021e 0x2fc1e2430585ea)))) (q (q (q (w 0xc6e23282b68627 0x1f0c18ec4c30f89 0xcae2c1821c863f 0x23a405281670aed) (w 0xfcc1fa832b0cca 0x29617a85670742 0x1d1c38986a50db6 0x59e29581030f52)) (q (w 0x59c39884f10f31 0x131c3e68037086e 0xc6c23387dd0fc2 0xadc18f88c9096a) (w 0x14c430a802082cf 0x17bc33380930616 0x1894403821f0ada 0xbd42ae86d10282))) (q (q (w 0x1b7c21884371116 0x24ea010c4c30e2e 0x232425a8021006e 0x1d24020831f0276) (w 0xc6c3d582b708ce 0x3240b384c3020e 0x860b384c3063e 0x1f0c01085230639)) (q (w 0x110a010c0210a46 0xde429882f013e 0x84261809b0f99 0x26e05088c08127) (w 0x843cd83030f9d 0xedc09e40938126 0xa4c16782d70242 0x2e43df409f8a8a))))) (q (q (q (q (w 0x4ee19987cc8193 0x17ec2d180fb07dd 0x27412c8317047a 0x198c0ba8711057a) (w 0x1fdc3b781af031e 0x40c3e9813b0ce2 0x145c02487bf0a56 0x24c41380c90cb6)) (q (w 0x4ee388818e81f7 0x1bf207dc23301f5 0x43c11e811300fa 0x151407b809f0526) (w 0x264c07d8465123a 0x6c204fc39700fb 0x27e04f807d08ca 0x1d0c3ab80570f01))) (q (q (w 0x1a24251825680af 0x186429381d481ef 0x118c2c940fb9086 0x3ee07d8706821f) (w 0x82c1ef83db0941 0x1792032c06508da 0x1f0410a842f01b6 0x226442287428227)) (q (w 0x1ec413f82150e5a 0x117c4b687c4827b 0x2154421813d05b6 0x842089c1130a9e) (w 0x206411186a71236 0x4f613f8215046a 0x44e3c981130f7d 0xf943c785990e51)))) (q (q (q (w 0x117c2a5851d07c2 0x1e543c8896d0f36 0x44c05c8843105e 0x41c44c874882cf) (w 0x9fc28b845f08ce 0x25b442a854f042a 0x59c08980b91086 0x4f41328740820f)) (q (w 0x117c16d82950e56 0x210c111896d0f72 0x59c08980b910aa 0x9fc4a44107820e) (w 0x41e08381131086 0x44e421896d0f9d 0x5240aa80650e89 0x4f613283f680cb))) (q (q (w 0x17c09e87010e89 0x44c3ca854d00ca 0x196083885504fe 0x1c02089c063020d) (w 0x3cc083413d8a96 0x25b43cd40f380ca 0x19408980f31086 0x1b8c35687f280cb)) (q (w 0x19413881d481e7 0xb02032c8430c32 0x8041de410787b2 0x7ea089c133083e) (w 0x149c383416783b6 0x1bfc1eb827c8363 0x9c62a786fa8423 0x9f637c852b0e0d))))))) (q (q (q (q (q (q (w 0x224045848f09d5 0xa4c45b871e852b 0x210c11e86fb04f2 0x13c0d884970c82) (w 0xade028805300de 0x125c27180930529 0x144029806f009e 0xa540bb8716852b)) (q (w 0xade38d81b1056e 0x38c2cb80fb04f9 0x79c3758703015e 0x117c042808705b6) (w 0x1bac278870a810b 0x190a043c6fb04ca 0x24c27580e39296 0x22404580850e2e))) (q (q (w 0x125c24a80870df6 0x14c037804f0362 0xadc379870b00a2 0x125c0718294810b) (w 0x144029806f009e 0x1c5c0d882b70de6 0x1c6c042871f01ae 0x145c138870a810b)) (q (w 0x123c0e284e8810f 0x21c22f87170126 0x2140a480890116 0x13c0d884970862) (w 0x1c6c028805300de 0x21e17d83c2810b 0xca4187887b0bcd 0x1bfc12a816901c7)))) (q (q (q (w 0x10bc2a6851708d6 0x13c02980850cb2 0x1c1a07dc06f00a2 0x145c07d82a900ba) (w 0x1bec2a6852d010a 0x5c407186fe80bb 0x1964217805d0dee 0x1440278053010a)) (q (w 0xb84385405d80de 0x17637d805d08d6 0x14c04280010cb1 0x1c5c0378051009e) (w 0x18a437b405d80ba 0x10bc42f88ad02d2 0x18fc41586430ad6 0x35c38b84c509da))) (q (q (w 0x21432c805d0e3e 0x1bc028804f00a6 0x11a433b404f8e36 0xfb2028c17f0e2a) (w 0x166c09382d3040a 0x14e0238139106a 0x3a02ec40903f1 0x524062406f871a)) (q (w 0x3161c68422810b 0x1c6c23388270df5 0x13ba071c04f0dde 0xf8424d8211066a) (w 0x38c38f80890116 0x5dc38b84670a36 0x1c2c38d804f0dde 0x13e383871b0172))))) (q (q (q (q (w 0x1b02044c3f31149 0xb1c0d181a502f2 0x1f1406b87c68117 0x3ee0ba857281c7) (w 0x1b3c37184490171 0x5e6057820e82eb 0xc9c2f3860b0061 0x1b2c017803505ea)) (q (w 0x1b7c0f386d2805f 0xc601781750dae 0x1b4c03d852302bd 0xc4271802f0d9e) (w 0x1b0c17086d2805f 0x1b5c01786c708ca 0xab2017c6e302ea 0x6ec3c540318272))) (q (q (w 0x9540858186806b 0x39c221407b84b2 0x57e2e387bd01f2 0x15da019c04f0065) (w 0x13c3ff4175809e 0x1660278058830f 0x1c6017804f00e1 0x68e017804f0ac9)) (q (w 0x6c6027802f0b05 0x6ee017804f0b0d 0x716017804f0fe1 0x1a0fcc02f0ab5) (w 0xbc2af4007805e 0x846027839e841f 0x966027802f1215 0x9c6017804f121d)))) (q (q (q (w 0x76213ec02f0ac1 0xbc32841d9809e 0xab60178432852b 0x7ce027802f03e5) (w 0xade027802f0999 0x8e027802f0045 0x872067c04f019d 0x13c03a421d809e)) (q (w 0xbc02782ea80eb 0xbc0278276857b 0x13c01780a484ef 0x29602780d0805f) (w 0x5d2027c04f01e5 0x1cc04f40d18362 0x144c3bb40f38316 0xd426042c18e96))) (q (q (w 0xb4e45b87e6858f 0x8420a3c1470fbd 0x24c0a341098212 0x8462f981c4828f) (w 0x5d2170c077078d 0x10f412942eb8be2 0x6ec2d6817284a7 0x26542a7879282e7)) (q (w 0x1f1217dc7bf0377 0x1efc3e48001027a 0x1f040638792827b 0x1a0a063c7bf027a) (w 0x843e087a3091e 0x148442284710f86 0xbec3d88545104e 0x1e4c06380d701c6)))))) (q (q (q (q (q (w 0x6b400283428043 0x7dc0ba85b30be2 0x23cc2398353050e 0x1904408858d119e) (w 0x201c42986350cce 0x130c46a839b0c3a 0x9a401087430d32 0x22d2002c5250f92)) (q (w 0xb6c39682650106 0x79c22f87a30f62 0x843a181550016 0x1db40b485908107) (w 0x20c3e089110dc2 0x189c2b7861d102e 0x1efc00287c504da 0x14943e480210e86))) (q (q (w 0x392002c7c30f26 0x8fc07980db0142 0x1d5c3c9828900c6 0x14943df80e9000a) (w 0xf9439640058a52 0x15bc02f82651076 0x1f0c0aa88d50c4e 0x38c14985210eae)) (q (w 0x40c3df80210e86 0x17e3c98279000a 0x40c01084e30129 0x43439640c7800a) (w 0x8e413280a100e6 0x1e4c13c87bf1032 0x854010874302aa 0x31c3e280050206)))) (q (q (q (w 0x1f0206bc05f0f92 0x1ec422f87a3127e 0x3a616e82db082e 0x1ec40bc81910f45) (w 0x3a439682650386 0x1f1406b85c5100e 0x1d0c3ab8155018e 0x1efc3c9854f0042)) (q (w 0x2401b85e8818f 0x1d0c09787c1085e 0x153c085872d0042 0x3cc3d182f501b6) (w 0x31c03187b100be 0x462004c7bf0f26 0x35e0178037898e 0x1e8c00487c50936))) (q (q (w 0x18c39687b101e6 0x17c3e480c70216 0x1d0c34c87930a9e 0x1408187bf0042) (w 0x28444087928013 0xbc3e4852101ca 0x40c01087430d32 0x36c3d887a3000a)) (q (w 0x8403e8792805f 0xdc017405f89c6 0x15c02f81030e86 0xbe002802109c6) (w 0xbc39684f10f25 0x123c48c402f8f7e 0x6ec01740578936 0x1cb2017c7bf00ae))))) (q (q (q (q (w 0x1e8c2b4826509e2 0x1ec43e287bf00e6 0x85401087430386 0xbc07187c904fe) (w 0x5e2002c0050206 0x1e8c396880704ca 0x20c00582db0b8a 0x1d0c00287c108be)) (q (w 0x1ec43e287bf0042 0x1e8a002c02f0386 0x3cc06d87c108f6 0x1ec40028757025e) (w 0x1f1400487bf0386 0x163c9802f01c6 0x2618b838b0679 0x139a010c0bf00c1))) (q (q (w 0x1f3c3e6809306c2 0xbd441b8932805f 0x24c218808080af 0x25a02fc7cf0f9a) (w 0x124c166834304f2 0x197435987a5023e 0x1f3c3ca87bf067e 0x23043d2406185b2)) (q (w 0x284030809f0f66 0x6042fb866303be 0xa8412a82570346 0x1dbc4bc81f50c82) (w 0x17c0e3802f0666 0x126c2968151006e 0x1d143e684310126 0x43e587bf0032)))) (q (q (q (w 0x18409a405f8f9e 0x95412b818103be 0x25e413882a10be6 0x7d432086710612) (w 0x54402f802f0666 0x1f3421880930936 0x43e587bf0032 0x63df82c30f9e)) (q (w 0x1e5414e84910079 0x42200cc7bf0466 0x124c46788f3037e 0xbe321866508e6) (w 0x1efa000c2330001 0x12000c0010576 0x10341e2403d8a56 0x1f4c031879e80bf))) (q (q (w 0x1e7c4cc87d280c3 0x3e44c7815e80e7 0x2e4002407d8fc2 0x20e29380168103) (w 0x382063c00500c2 0x9f42ce85a7025a 0x86c37a85a10ba6 0x1ac4295810303da)) (q (w 0x3340e480ad0196 0x6d407387af0082 0x1de4063874d04c6 0x1403087bd0e6e) (w 0x2b41f287d2815b 0x13c43cf407380e6 0x262449240ad8fa6 0x2841da8605100e))))))))) (q (q (q (q (q (q (q (q (w 0x6d405681af0cc6 0x1f943de80e70f5e 0x18405c807302ee 0x1ce05c8073016e) (w 0x62429381b500f9 0x1cc3b182150106 0x14030852b0206 0x20c04f813e80e7)) (q (w 0x18400280730a56 0x184235814480c3 0x150c4c8406180e6 0x1f6291800480e7) (w 0x2b6127859501bd 0x96203ec07d00c1 0x213c04f40b78506 0x31e0a58498813f))) (q (q (w 0x31c06dc0950205 0x27c01e854f0316 0x14b41d5800107c2 0x14b40148396818f) (w 0xf8401e80c701b6 0x27c06387510002 0x14b41d5800107c2 0x83204fc0010016)) (q (w 0x40c3a880950076 0x1405c852b002e 0x1200bc3ab0002 0x2e200bc0170a4e) (w 0x400b854f11a2 0x35c081403b800a 0x1ce434280050a56 0x27c3a9875f0936)))) (q (q (q (w 0xf408140c78e4a 0xee01d80c7012a 0x153c01d88450101 0x153c0858001002e) (w 0x3ba00bc001002e 0x20201dc13101aa 0x1e6c01ec001025e 0x29c09180ec812b)) (q (w 0x429582af0a4e 0x54c06840a7800a 0xa0406840c78186 0xdc1fa83f3018e) (w 0x1a3439e82f50ace 0x40c04f849b0f1e 0x1405c80290a56 0x404a80a707ca))) (q (q (w 0x19c419987988053 0x5c01e80930a7e 0x26a01bc0050a4e 0x1e64331849b0862) (w 0x20c0c085270f1e 0xa8412a80050172 0xa404f83ab006e 0xf43cd83a1002e)) (q (w 0xde455818e8053 0x1dcc3b484050169 0x248c3fb8279006e 0x13c401e86650ce6) (w 0x153c05c8845013e 0x14ac08180170002 0x4c15940378756 0xe241ab40138fee))))) (q (q (q (q (w 0x20ac009813b068e 0x9e414885310cbe 0x23a425d8149047a 0x14b40ea84b5006e) (w 0x474278803d013e 0x153c05c88450606 0x14ac08180170002 0xf429380930756)) (q (w 0x17d2009c0050052 0xa8c2d04017800e 0xde105816c8053 0xe4c1c687110481) (w 0x20e03885bc807b 0x48409b86090035 0x154405182910b92 0x1f200dc38d0726))) (q (q (w 0x26e3b580958026 0x26c3b380630edd 0x21840f181728137 0x82c07e409f885e) (w 0x2d61178530814f 0x6c410e40c78882 0xa4414c40d1931a 0x35609c83d900ba)) (q (w 0x572002c0050f8d 0xbac1a140d78556 0x154447a825281b7 0x21e04382e081bf) (w 0xb60d8802d03e5 0x2ca070c1030f15 0x12071c0610026 0x403040e58a56)))) (q (q (q (w 0x3a6291800481cf 0xe5a076c5270009 0x3be03e852d0cba 0xba07cc0ed028d) (w 0x1e6404986d111d2 0x1415f82e90a4e 0x126c3c7868d0026 0xe8c077879b00fa)) (q (w 0x1f4009879107ae 0x250c030402f8f2a 0x153c48e40ef8002 0xf6c01785191076) (w 0x42e32e802f0256 0xbc08580630f49 0x2e400587be8217 0x38c03980c88173))) (q (q (w 0x1b5401740738172 0x2c07981648173 0x18400980010316 0xbc07280730172) (w 0x2543d040018216 0xba000c10b0002 0x2e07282b500c6 0x119c26481e501cd)) (q (w 0x2e040802f0016 0x592039c1770101 0xbc2a78081108a 0x1f4005801300e6) (w 0x2ca005c0e50032 0xbc18184670922 0x6603e80130a5a 0x13c42a7860f00f5)))))) (q (q (q (q (q (w 0x3ea039c00b005e 0x2c00c802f09e2 0x11dc29f407380e6 0x1429380930f6e) (w 0x1cc0bb818f0542 0x64005802f09e2 0x255a005c07d0026 0x140bb87b912f2)) (q (w 0x162c33982510f6a 0x98c12785d30b9e 0x26c1a7821b11d6 0x1cac00c87410016) (w 0x40c03e84f10026 0x1ecc017800101ca 0x607480610026 0xbc000806301dd))) (q (q (w 0x1f62005c4790003 0x439a40138002 0xbe00087608033 0x1eb2030c0010f75) (w 0x43f340638002 0x1ee00087e280e7 0x1f7a03ec0010eed 0x43ce40818002)) (q (w 0x25600086ac8127 0x1d2a04dc0010fa1 0x444740b38002 0x32600084548173) (w 0x15fa071c0010d5d 0x429940e78002 0x3ce00084a481df 0x16c207dc0010b51)))) (q (q (q (w 0x40cd41038002 0x43600089368217 0x13a083c001020d 0x401a404f8002) (w 0x46600082c6806b 0xb0208ec00105a5 0x4423411f8002 0x4861f780048003)) (q (w 0x65a091c1a10039 0x46c088412b87aa 0x4b626a823a8223 0x82004c4610011) (w 0x1c4407b402187ba 0x9601282bc81ef 0x2da065c3a50195 0xf7402940b78502))) (q (q (w 0x4be1a3800480a7 0x12098c3fb0009 0x1004002413587fa 0x4f61a480048277) (w 0x34a002c34b0009 0x59c0ff40d38552 0xb60f1802c827f 0x9da0a2c2650031)) (q (w 0x3a4079414b83ba 0x546130801881e7 0x1b20a9c1330341 0x3820aec1350276) (w 0x1044216415f81ca 0xb2406f41658a92 0x4fa06fc297095a 0xa2c07040838106))))) (q (q (q (q (w 0x59e15082a3059a 0x1bc20b9c2970c8d 0x5b2033c067017e 0x1b20bbc20503a6) (w 0x15240b2816106d2 0xda40b241618822 0x5962a481770972 0x22c1c784f30979)) (q (w 0x5e62348427084a 0x5e408d84f30201 0x4e41f1859b09f6 0x210c0634101808e) (w 0x5c1a840c790a6 0x4e40b284b4802f 0x148408080e682cb 0x24c04d83e302ca))) (q (q (w 0x3b425a4101823e 0x15c0ab818682cb 0x9f421d80a901fe 0x18407d8141021a) (w 0x5dc0b083d9020e 0xe0404d81390a92 0x1ec04a848d023e 0x18c03e802f0426)) (q (w 0x43202bc0930202 0x55c09f40ff8a42 0x1914339844109de 0x4062be8581100e) (w 0x6fc02a80990471 0x15bc32084ef027e 0x187431388531056 0xea4107814f0882)))) (q (q (q (w 0x3fc08083a1074e 0x7142c785b900ae 0x25406e848d0362 0xbc0b2821300f6) (w 0x15e08f818d00fa 0x20440b6805b0101 0x26c0fa81d70a92 0x19d431b864509ce)) (q (w 0x123426385dd0ce2 0x1f40b2807b00ae 0x9cc49940578126 0x210c05a844680b7) (w 0x544017409990a6 0x7440d240b580fa 0x3fe023846f0bc6 0x82c256854702e5))) (q (q (w 0x46c189806c8203 0x3f41ec817700ba 0x3ec04d85510272 0x24c10580ff05d2) (w 0x54608f80b500ae 0xf6402e806700d9 0x23b419240678272 0x178c0d9803f0026)) (q (w 0x17a4214837f09ee 0xa3424480e100ca 0x4e403980630496 0x5dc03380610236) (w 0x3fc08080fd0aa2 0xbc10981510416 0x24c08f805700fa 0xa6c06b403f816a))))))) (q (q (q (q (q (q (w 0x46c01f829f00cf 0x4e40f780fd02ee 0x15c080820b0aa2 0x26c049811f016a) (w 0x15440988426807f 0x13ca02bc13907b2 0x4ac03680530116 0x1042029c59b024e)) (q (w 0x15240b6853b040a 0x1cc13d807a8117 0x2841ec805e81af 0x29411c82e901f6) (w 0x1540db8285037a 0x6c427385bd03f6 0x23a42e1864500e2 0x72c3328667054e))) (q (q (w 0x35c1c0849b0a5e 0x25405a811f031a 0x1ec03e802f0426 0x15604d807300c6) (w 0x30c07d83d90849 0x1cc24d828502ae 0x20ac2ee808280bf 0x1c629887190cbe)) (q (w 0x432041c5dd0529 0x20c33880c70a52 0xa1c13f818701c2 0xdfc1c0805f00e2) (w 0x126c1f88063012a 0xbcc084405f80e6 0x190447480991266 0x139411782850c86)))) (q (q (q (w 0x63424d805f11de 0x1f40178095023e 0x4e4039806300f6 0x15405a80930136) (w 0x10f202ac0e901f2 0x22c164825f071e 0xfc02a809b0a92 0x17e049811f016a)) (q (w 0x160433280e501c5 0x1f401782130742 0x1c602f80ed021a 0x11c09c80531069) (w 0x26c1ee802108d2 0x24c073807100c2 0x17c02a80b5023e 0x129c0ab84408043))) (q (q (w 0x4d4033880a808f 0x92422840538aa2 0x120a02ac30f049a 0x4c267808101e6) (w 0x84c2c0863900aa 0xfc172806300fa 0xa2c07080650c56 0x37c039802f00a6)) (q (w 0x2d4053813903de 0x12fc0498021023e 0x48408383410172 0x7c40078125084e) (w 0x14c145815b0aa2 0x29c09c81ef01be 0x24c010811f016a 0xc3c217802c80ab))))) (q (q (q (q (w 0x63402a810f0026 0x18c2a884e301ba 0x18ac2f4803f05ca 0x14c14580e100ca) (w 0x7bc06f8073005e 0x47c05a80a70272 0x3ca016c0930042 0x199429a805581da)) (q (w 0x18407d889b0c06 0x1cc01683f10262 0xb94053827901be 0x2d408f80930272) (w 0x8604d8021007e 0x6740cf846f0095 0x12ac08982d6805b 0x4d40ae82910412))) (q (q (w 0x3ec0be8304807f 0x3cc040806300c2 0x4e41ec805c80bf 0x446b801280bb) (w 0xf2c17486d080cf 0x17940f5881480e3 0x110a041c853105e 0x22e10c802503d6)) (q (w 0x20bc2f281eb0889 0x17d41aa409990a6 0x76400381a90996 0xffc24240078622) (w 0x29405482ac816b 0x21422240a5876a 0x15f40ca880702d2 0x4cc15882d4810b)))) (q (q (q (w 0x8d40dc814a8173 0x2d42b782a3046e 0x2bc1d085110b42 0x30e00c821300c2) (w 0x31e03080fb08a5 0x22d403180310031 0x106430e85bf102a 0x230206bc155042a)) (q (w 0x118c44640df8452 0xe412b40e38416 0x1c4418a8181022a 0x66437281c10306) (w 0x57207cc4cf08c2 0xac4099810b03d2 0x57a07fc5510342 0x13fc10484b101ae))) (q (q (w 0x11841ca80ff0a0e 0x2cc132800d00c6 0xe8400c80af0aa2 0x48a06bc10d00c2) (w 0x3fe2a8820b0172 0xe406c81330251 0x13fc0c081150952 0x1c4418a81c10306)) (q (w 0x6643728461072a 0x99400684cf00c6 0xe8407f80b301ae 0xbc0308019015e) (w 0x168206bc0930aa2 0x20408680c30a7a 0x1841d0801901e6 0xbc03e80ed0426)))))) (q (q (q (q (q (w 0x4b2061c0d70042 0xc407b82a90222 0xcc404940d78aa2 0x31c115818481b3) (w 0xe840398155001a 0x18c08680f300c2 0x23c397410181d2 0x760bf8123003a)) (q (w 0x59c145808501c1 0x82c0f7803700a6 0x84c04985510272 0x404059801d00fa) (w 0x36407d80990ce2 0x1841d0802f0186 0x76074810d01e6 0x38413f84190299))) (q (q (w 0x24c01880d707e2 0x31a029c0e900e6 0x84029806301be 0x30c079810d003a) (w 0x3b403083a1005e 0x5ec03783bc803b 0x82c05c802d0402 0xc3419140538aa2)) (q (w 0x17f40fc838505da 0x22a02cc05902ea 0x1142f280ab05e2 0x116429882f1086) (w 0x33c0aa887f114d 0x13c1e9809f05de 0x84c10b821903b2 0x13e1d0842f012a)))) (q (q (q (w 0x2ac17882f702e9 0x24bc26086650c3a 0x19c40f081b1009e 0x254022860d0c56) (w 0xe84009842f00e6 0x2c407a404581d2 0x19a2027c28707ea 0x612037c2f107ea)) (q (w 0xba042c28502ae 0x11600e8061008a 0x143c114806f00e5 0x257c15b406f81d2) (w 0x20e40378025094e 0x143c217806100e6 0x8a41138219042e 0x1be00980e9044a))) (q (q (w 0x5bc0b581fd0325 0x1764012801f04ce 0x61c22185750b76 0x2c405780a90462) (w 0x113200fc42f012a 0x123425f84411196 0x11bc17280110416 0xc400c82650166)) (q (w 0xecc1f88093085e 0xc8401784e3003e 0x18ac2d78021048e 0x17fc044861d0bca) (w 0x1cc030842f0982 0x130430e804701d2 0x3a4217802f00e6 0xbc022806f0742))))) (q (q (q (q (w 0x7e00e801300c2 0xfcc33280ab00b1 0x8b4115866f0286 0x18403980950162) (w 0x86410b850f085e 0x7bc029402581d2 0x3cc0a480930552 0x230441c80b3091a)) (q (w 0x3842718025001a 0x17a4109807d042a 0x10bc030850f0106 0x89c1148838801b) (w 0x10bc030800d0a1e 0x20540a78058801b 0xfcc30e84a70152 0x13040a086e70bd2))) (q (q (w 0x10bc041804d009e 0x138c04a80730742 0x9d2012c01301d2 0x3ec00680250742) (w 0x184017801f00c6 0x3600e8013085e 0x5fc09182b10e5d 0x26a00ec0e30096)) (q (w 0x25b40af400d801a 0x147a00fc0e900e6 0xeec01183ad014a 0x180c474849b1032) (w 0x961fa83f30b86 0x206401280231135 0x170c07280e10206 0x25400f86650c06)))) (q (q (q (w 0x3a4039802f0936 0x8e030800d00f6 0x16a012c0e50191 0x184028806301f6) (w 0x23a430180250742 0x184017801f0cca 0x1cc006807b0936 0x39c01180e90042)) (q (w 0x3a006c0e9001a 0x24390801f8406 0xc420380490342 0x1032004c46107aa) (w 0x1184004839512ba 0x4c413540238aa2 0x11e1088350808b 0x141c0d081330855))) (q (q (w 0x24011840d039a 0x261ea8461072a 0x13fc280838d003d 0x1ca00fc5510402) (w 0x3a4125402381d2 0x13e07480e6809b 0x18a028c0e90239 0x1f2029c0670ae2)) (q (w 0x15c40598117003a 0x199432f81550b02 0x85413f8619030a 0x57c2a8802f0046) (w 0x3cc086813100a6 0x8c04080750c56 0x341d5802f012a 0x9200ec09b0aa2)))))))) (q (q (q (q (q (q (w 0x6c42dc813f031a 0x1ec0a384e703b6 0x1d43208671003a 0x3b40798081010a) (w 0x8c04a800d0756 0x54360401d805e 0xb412d82cf0172 0x5610587110902)) (q (w 0xaa409c805d0805 0x7600e8092804b 0xef200ac4f50029 0xf64082842d0236) (w 0x4e4388838d001a 0x7401081ef006e 0x3201bc5510416 0x11604d8551008a))) (q (q (w 0x3c400f80bf0951 0x23400580670076 0x194315833100c6 0x341ec802501c2) (w 0xbc011801d0042 0x26c09c80370aa2 0x2e400a400b8126 0x742a880210416)) (q (w 0x5409880c4802b 0x994059801107aa 0x7400c80930aa2 0x38200ac00d005e) (w 0x19c31580e500ca 0x8c00a806301da 0x2e04d802f0016 0x11400ac145005d)))) (q (q (q (w 0x7401080ff0166 0x2e049809b0016 0x26340d8401f809e 0x3842eb80650ce2) (w 0xbc0c6835904ce 0x7c00e8021048e 0x96011800b00f6 0x97417e834509f9)) (q (w 0x164442e828b0302 0x9406480d301ee 0x7c04d80dd0272 0x34005801d0042) (w 0xe6c09f8718801b 0x16e413f8081028e 0x19c44c6849b0362 0x384011802f00ca))) (q (q (w 0x3400a80b306b2 0x1ec00f801d0042 0x2e04980ed0016 0xf54043400d8446) (w 0x4f409040158016 0x90414d8710803b 0x154403481370276 0x177c090401f8016)) (q (w 0x73c378402180fe 0x2c060861b0532 0x2403c82e4804b 0x54c15c40098016) (w 0x4cc085402f8022 0xdb416540378aa2 0x80c104806d001e 0x6840218721009a))))) (q (q (q (q (w 0xf4077403b88c2 0x2f417140438016 0x3c09380eb01de 0x80c104829b05a2) (w 0x2c2a880fd0272 0x262a88008808b 0x13609a839301dd 0xae40ad81f105cd)) (q (w 0x14e00582910146 0x574148820901f9 0x154409c8429026a 0x22f202cc00b007a) (w 0x541e183c705fe 0x56005813107aa 0x484010809d0771 0xdc162800f025e))) (q (q (w 0x8240ae806d0216 0x16400f85510406 0x1554077400f8016 0x354104815d008a) (w 0x87c00b40218016 0x179421f84830442 0x214c40488530c6e 0x187431a8006802f)) (q (w 0x23144098221043e 0x11340b4802d0292 0x10bc00b862b10c6 0x8042548504800f) (w 0xbe418a83ae805b 0xac418082410072 0x2c07c803b00fe 0xe4c04880ee8073)))) (q (q (q (w 0xc06a80a70522 0x2c2a8820b08c6 0xee01b81a08007 0x2a022c28f0015) (w 0x340ac405b848a 0x176331800a801b 0x2a032c2910015 0x81c00540698666)) (q (w 0x1be03c800a80db 0x2a039c0770015 0xf400540758482 0x6e00d800a807b) (w 0x11a005c03f0015 0x18dc1b8880f0352 0x403386810c56 0x18c076808101e6))) (q (q (w 0x8c0708013002a 0x1a01fc0e50136 0x384030820b0742 0x203a003c09500b2) (w 0x24bc0a0863906a2 0x71401985f30442 0x18ac0b786e10486 0x1c05983a1002e)) (q (w 0x3b404080f30002 0x18404d8013085e 0x25401180e1007e 0x341a88444800f) (w 0x6a40e285ab0be6 0x120c30e81a70356 0xe8431c8119016a 0x2040798001125e)))))) (q (q (q (q (q (w 0x4c217818d01da 0x1c01a803f00c2 0xc4031400d81c2 0x113c0058019061e) (w 0x654315800104c6 0x5c41d085e5107e 0xd4151800d0166 0x10bc070800700fa)) (q (w 0x18404d85510026 0x604980e5007e 0x1e04980570135 0x1aac284839300a5) (w 0x82c391806f0aa2 0x26c049800108c6 0x1d4013801c8017 0x141be400d84ae))) (q (q (w 0x3438884d50632 0x1cc01e80010262 0x1c00081af00ba 0x202002c00b0136) (w 0x3b4050885300e2 0x2b42e680550262 0xa8c13180cd100a 0x104002807d006a)) (q (w 0x64000800900c6 0x2cc04d80e1000e 0x1607280930016 0x16c333827900a1) (w 0x1ac3688163100e 0x1cc1e586b505d2 0x17c1f88042800f 0x12405c802d0072)))) (q (q (q (w 0x16439181af001e 0x1544072801f007a 0x2600280010136 0x8407e804d00c9) (w 0x40018331011a 0xda001c09b000a 0xb9402281a10962 0xc002802f0022)) (q (w 0x2e04d800101da 0x39407080350051 0x43400580b304c6 0xe84004807d01da) (w 0xc00c800500c2 0x141c0ae803a8017 0x118c105801b00da 0x62a880050002))) (q (q (w 0x17b42fc83070055 0x17441568853105e 0xa8c05d85a10b9a 0xe8427180e1006a) (w 0x1f413180410196 0x254011800500c2 0x12c00080b301ca 0x64005806301f6)) (q (w 0x14004809b0006 0xe03d80018126 0x202002c001009d 0x5404d400981da) (w 0x1c16c83428017 0x2dc38a85f3012e 0x124c4bc82a104e2 0x943208671035e))))) (q (q (q (w 0x18c04d80690262 0x15408681470016 0x1401180010012 0x24c0768003012a) (w 0x9bc242400581c2 0x199433385810c76 0xe840e3897901a2 0x2540048055028e)) (q (w 0x407680030046 0x384086800500c2 0x36a002c0e501da 0xd4c49186150506) (w 0x72c152884305be 0x24841518671038e 0x434002807d028e 0x15400180090002))) (w 0x57c0768023012a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h43 h44 h47 h50 h52 h58 h59 h60 h61 h63 h64 h92 h107 h114 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u111 := (R u47 Z2382 47)
  have u48 := (R u63 (R u47 (R u43 Z2388 43) 47) 63)
  have u45 := (R u63 (R u47 (R u43 Z2394 43) 47) 63)
  have u39 := (R u63 (R u47 (R u43 Z2399 43) 47) 63)
  have u15 := (R u63 (R u47 (R u43 Z2401 43) 47) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472812 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1194,Z2359,Z3708⟩,⟨(R u71 Z313 71),Z1490,Z2713,Z3905⟩,⟨(R u6 Z642 6),(R Z1742 u114 114),Z2907,Z3992⟩,⟨Z939,Z2023,Z3380,(R Z4081 u45 45)⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z1235 57),Z2479,Z3778⟩,⟨Z421,Z1534,Z2767,Z3927⟩,⟨(R u71 Z720 71),Z1799,(R u125 (R u121 Z3136 121) 125),Z4012⟩,⟨(R Z1001 u92 92),(R u57 (R u43 Z2067 43) 57),Z3443,Z4102⟩⟩,⟨⟨Z161,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3827⟩,⟨Z463,Z1622,Z2807,Z3952⟩,⟨(R u1 Z804 1),Z1852,Z3301,Z4037⟩,⟨(R u6 Z1073 6),Z2161,Z3564,(R Z4134 u45 45)⟩⟩,⟨⟨(R u70 Z274 70),Z1378,Z2679,Z3874⟩,⟨(R Z552 u44 44),(R u65 Z1670 65),(R Z2858 u127 127),Z3972⟩,⟨Z882,(R u70 Z1938 70),Z3320,(R Z4060 u60 60)⟩,⟨(R u7 Z1127 7),Z2266,Z3596,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1204,Z2366,Z3715⟩,⟨(R u7 (R u6 Z318 6) 7),Z1508,(R u125 Z2728 125),Z3910⟩,⟨(R u6 Z653 6),Z1746,Z2911,(R Z3998 u45 45)⟩,⟨Z948,Z2039,Z3386,Z4086⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1272,(R Z2485 u111 111),Z3784⟩,⟨Z431,Z1561,Z2782,Z3931⟩,⟨(R Z735 u111 111),(R (R Z1824 u44 44) u52 52),(R u125 (R u121 Z3149 121) 125),(R Z4019 u32 32)⟩,⟨Z1019,(R u57 (R u43 Z2080 43) 57),Z3472,Z4108⟩⟩,⟨⟨Z188,Z1330,Z2594,Z3831⟩,⟨Z474,Z1629,(R u63 Z2817 63),Z3956⟩,⟨Z845,Z1883,Z3306,Z4044⟩,⟨(R u70 Z1095 70),(R (R Z2167 u105 105) u122 122),Z3570,(R Z4138 u45 45)⟩⟩,⟨⟨(R u70 Z278 70),Z1428,Z2683,Z3878⟩,⟨Z560,Z1693,(R Z2882 u52 52),Z3976⟩,⟨Z898,(R u70 Z1947 70),Z3333,Z4065⟩,⟨(R u71 Z1144 71),(R Z2273 u107 107),Z3653,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1215,Z2371,Z3721⟩,⟨(R u71 (R u70 Z344 70) 71),Z1519,Z2755,Z3915⟩,⟨(R u70 Z670 70),(R u43 Z1760 43),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4004⟩,⟨Z962,Z2049,Z3415,(R Z4091 u32 32)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1283,(R u57 (R u50 Z2493 50) 57),Z3791⟩,⟨Z440,Z1566,Z2793,Z3935⟩,⟨Z772,Z1837,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4027⟩,⟨(R Z1054 u69 69),(R (R Z2138 u44 44) u58 58),Z3512,(R Z4114 u45 45)⟩⟩,⟨⟨(R u6 Z256 6),(R Z1346 u59 59),(R Z2620 u59 59),Z3839⟩,⟨Z501,(R Z1636 u92 92),Z2835,(R Z3962 u45 45)⟩,⟨Z856,(R u6 Z1912 6),Z3310,(R Z4050 u32 32)⟩,⟨(R u70 Z1102 70),(R u47 (R u43 Z2183 43) 47),Z3577,(R (R Z4144 u48 48) u60 60)⟩⟩,⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),(R Z1450 u61 61),Z2693,Z3882⟩,⟨(R Z579 u92 92),Z1704,Z2890,Z3982⟩,⟨Z907,Z1952,Z3341,Z4071⟩,⟨(R u71 Z1156 71),Z2329,Z3661,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1226 57),Z2381,Z3756⟩,⟨(R u1 Z377 1),Z1529,(R u50 Z2760 50),(R Z3921 u45 45)⟩,⟨(R u70 Z677 70),Z1784,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4008⟩,⟨Z978,Z2060,Z3434,(R Z4097 u32 32)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1294 u58 58),(R u57 Z2502 57),Z3805⟩,⟨Z451,(R Z1586 u127 127),(R Z2802 u114 114),Z3945⟩,⟨Z784,Z1848,(R u125 Z3193 125),Z4032⟩,⟨(R u6 Z1065 6),(R (R Z2143 u44 44) u58 58),Z3545,Z4119⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R Z2642 u113 113) u123 123),Z3861⟩,⟨(R Z522 u107 107),Z1640,Z2844,Z3968⟩,⟨Z866,(R u6 Z1920 6),(R Z3314 u127 127),(R Z4055 u48 48)⟩,⟨(R u7 Z1116 7),Z2262,Z3582,(R Z4155 u60 60)⟩⟩,⟨⟨(R u71 Z309 71),Z1481,(R Z2697 u114 114),Z3897⟩,⟨Z610,Z1720,Z2898,Z3987⟩,⟨Z928,(R u71 Z2000 71),Z3373,Z4075⟩,⟨Z1176,(R (R Z2353 u45 45) u48 48),Z3689,Z1176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1198,Z2360,Z3710⟩,⟨(R u71 (R Z314 u69 69) 71),Z1491,(R Z2721 u61 61),Z3906⟩,⟨(R u6 Z648 6),(R Z1743 u114 114),Z2908,Z3993⟩,⟨Z942,(R (R Z2033 u39 39) u48 48),Z3382,(R Z4082 u48 48)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),Z1269,(R Z2482 u111 111),Z3780⟩,⟨Z424,(R u63 Z1547 63),Z2768,Z3928⟩,⟨(R u71 Z723 71),(R (R Z1820 u44 44) u52 52),(R u125 (R u121 Z3137 121) 125),Z4015⟩,⟨(R Z1002 u92 92),(R u57 Z2072 57),Z3446,(R Z4104 u45 45)⟩⟩,⟨⟨Z162,(R (R Z1320 u89 89) u122 122),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3828⟩,⟨Z466,Z1623,(R u63 Z2808 63),(R Z3953 u32 32)⟩,⟨(R u1 Z811 1),(R (R (R Z1874 u5 5) u39 39) u45 45),Z3302,(R Z4039 u45 45)⟩,⟨(R u6 Z1074 6),(R (R Z2164 u105 105) u122 122),Z3566,(R Z4135 u45 45)⟩⟩,⟨⟨(R u70 Z275 70),Z1383,Z2680,Z3875⟩,⟨(R Z553 u44 44),(R u65 Z1673 65),Z2859,(R Z3973 u60 60)⟩,⟨(R Z894 u114 114),(R u70 Z1941 70),Z3321,Z4061⟩,⟨(R u7 Z1129 7),Z2267,Z3613,(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1207,Z2367,Z3716⟩,⟨(R u7 (R u6 Z319 6) 7),Z1509,(R u125 Z2735 125),Z3912⟩,⟨(R u70 Z661 70),(R u43 Z1748 43),(R u57 Z2926 57),(R Z3999 u48 48)⟩,⟨Z950,Z2043,Z3388,(R Z4087 u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1275,(R Z2486 u111 111),Z3786⟩,⟨Z433,Z1562,Z2783,Z3932⟩,⟨Z739,(R (R Z1825 u44 44) u52 52),(R u125 (R u121 Z3150 121) 125),Z4021⟩,⟨Z1022,Z2117,Z3489,Z4109⟩⟩,⟨⟨Z189,Z1333,(R (R Z2615 u52 52) u59 59),Z3833⟩,⟨(R u43 Z478 43),Z1633,Z2819,Z3957⟩,⟨Z847,Z1889,Z3307,(R Z4045 u60 60)⟩,⟨(R u70 Z1097 70),(R (R Z2168 u105 105) u122 122),Z3572,(R Z4141 u48 48)⟩⟩,⟨⟨(R u70 Z279 70),Z1430,Z2690,Z3879⟩,⟨(R Z574 u92 92),Z1694,(R Z2883 u64 64),Z3979⟩,⟨Z902,(R u70 Z1949 70),Z3335,Z4066⟩,⟨(R u71 Z1150 71),(R Z2274 u107 107),Z3654,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1220 57),Z2376,Z3722⟩,⟨(R u71 (R u70 Z345 70) 71),Z1520,Z2756,Z3916⟩,⟨(R u70 Z673 70),Z1773,Z3095,Z4005⟩,⟨(R Z974 u52 52),Z2051,Z3427,(R (R Z4093 u32 32) u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1291 u58 58),(R u57 (R u50 Z2496 50) 57),Z3792⟩,⟨Z443,(R Z1582 u127 127),Z2794,Z3936⟩,⟨Z775,Z1839,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4028⟩,⟨(R Z1055 u69 69),(R (R Z2140 u44 44) u58 58),Z3517,(R Z4115 u48 48)⟩⟩,⟨⟨(R u6 Z257 6),Z1365,Z2627,Z3840⟩,⟨Z503,Z1637,Z2836,(R Z3963 u48 48)⟩,⟨(R u50 Z858 50),(R u6 Z1914 6),(R Z3311 u127 127),Z4051⟩,⟨(R u70 Z1103 70),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3578,(R Z4145 u48 48)⟩⟩,⟨⟨(R u71 Z302 71),(R Z1451 u61 61),(R Z2694 u114 114),Z3883⟩,⟨Z580,(R u50 Z1705 50),Z2891,Z3983⟩,⟨Z919,(R u71 Z1988 71),Z3351,Z4072⟩,⟨Z1158,Z2346,Z3663,Z1158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1229 57),Z2473,Z3763⟩,⟨(R u65 Z396 65),Z1530,(R u50 Z2764 50),(R Z3922 u45 45)⟩,⟨(R u70 Z679 70),(R Z1794 u107 107),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4009 u60 60)⟩,⟨Z990,Z2061,Z3436,(R Z4098 u32 32)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1312,(R u57 Z2505 57),Z3806⟩,⟨Z457,Z1616,(R Z2804 u114 114),Z3946⟩,⟨Z786,Z1849,(R Z3210 u122 122),Z4034⟩,⟨(R u6 Z1067 6),Z2154,Z3546,(R Z4120 u60 60)⟩⟩,⟨⟨(R u70 Z271 70),(R (R Z1373 u92 92) u123 123),(R (R Z2644 u113 113) u123 123),Z3866⟩,⟨(R Z526 u107 107),(R u1 Z1647 1),(R Z2853 u127 127),Z3969⟩,⟨Z872,(R u6 Z1923 6),Z3317,Z4057⟩,⟨(R u7 Z1118 7),Z2263,Z3589,Z4156⟩⟩,⟨⟨(R u71 Z310 71),Z1486,(R Z2699 u114 114),Z3901⟩,⟨(R Z627 u69 69),Z1721,Z2902,(R Z3989 u32 32)⟩,⟨Z929,(R u71 Z2003 71),Z3375,(R Z4077 u32 32)⟩,⟨(R Z1184 u32 32),Z2356,Z3690,(R Z1184 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1200,Z2361,Z3712⟩,⟨(R u7 (R u6 Z316 6) 7),Z1499,(R Z2722 u61 61),Z3907⟩,⟨(R u6 Z650 6),(R Z1744 u114 114),Z2909,Z3994⟩,⟨Z945,(R (R Z2035 u39 39) u48 48),Z3384,Z4084⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1270,(R Z2483 u111 111),Z3782⟩,⟨Z425,(R u63 Z1549 63),(R u50 Z2770 50),Z3929⟩,⟨(R u71 Z726 71),(R Z1821 u44 44),(R u125 (R u121 Z3138 121) 125),Z4016⟩,⟨(R Z1003 u92 92),(R u57 Z2074 57),Z3469,(R Z4105 u48 48)⟩⟩,⟨⟨Z163,(R (R Z1321 u92 92) u122 122),(R (R u50 Z2566 50) u58 58),Z3829⟩,⟨Z468,Z1627,(R u63 Z2811 63),(R Z3954 u32 32)⟩,⟨(R u65 Z821 65),Z1879,Z3303,(R Z4040 u48 48)⟩,⟨(R u70 Z1086 70),(R Z2165 u105 105),Z3568,(R Z4136 u45 45)⟩⟩,⟨⟨(R u70 Z276 70),Z1389,Z2681,Z3876⟩,⟨Z554,(R u65 Z1679 65),(R (R Z2880 u52 52) u64 64),(R Z3974 u60 60)⟩,⟨(R Z895 u114 114),(R u70 Z1944 70),Z3328,Z4063⟩,⟨(R u7 Z1130 7),Z2268,Z3620,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1212,Z2368,Z3718⟩,⟨(R u71 (R u70 Z342 70) 71),Z1510,Z2753,(R Z3913 u32 32)⟩,⟨(R u70 Z664 70),Z1749,(R u57 Z2927 57),(R Z4000 u48 48)⟩,⟨Z951,Z2045,Z3390,Z4088⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1277,Z2487,Z3787⟩,⟨Z434,Z1563,Z2787,(R Z3933 u60 60)⟩,⟨(R (R (R Z763 u15 15) u32 32) u48 48),Z1828,Z3158,(R Z4023 u45 45)⟩,⟨(R Z1025 u5 5),Z2124,Z3501,(R Z4110 u60 60)⟩⟩,⟨⟨Z190,(R Z1344 u59 59),(R (R Z2616 u52 52) u59 59),Z3835⟩,⟨(R u43 Z484 43),(R Z1634 u92 92),(R u63 Z2824 63),Z3958⟩,⟨(R u50 Z849 50),(R Z1901 u69 69),Z3308,Z4046⟩,⟨(R u70 Z1099 70),(R Z2169 u122 122),Z3574,(R Z4142 u48 48)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1433,Z2691,Z3880⟩,⟨(R Z577 u92 92),(R u50 Z1696 50),(R (R Z2884 u52 52) u64 64),Z3980⟩,⟨Z903,(R u70 Z1950 70),Z3337,(R Z4068 u45 45)⟩,⟨(R u71 Z1153 71),(R u125 Z2310 125),Z3656,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1223 57),Z2378,Z3746⟩,⟨(R u1 Z373 1),Z1522,(R u50 Z2758 50),Z3917⟩,⟨(R u70 Z674 70),Z1775,(R (R Z3099 u122 122) u123 123),Z4006⟩,⟨(R Z975 u52 52),Z2054,Z3432,(R (R Z4094 u32 32) u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1292 u58 58),(R u57 (R u50 Z2497 50) 57),Z3801⟩,⟨Z446,(R Z1583 u127 127),(R Z2800 u114 114),Z3943⟩,⟨Z777,Z1841,(R (R Z3183 u58 58) u61 61),(R Z4029 u60 60)⟩,⟨(R Z1056 u69 69),(R (R Z2141 u44 44) u58 58),Z3519,Z4117⟩⟩,⟨⟨(R u6 Z261 6),(R (R (R Z1370 u89 89) u92 92) u123 123),Z2630,Z3841⟩,⟨Z506,(R Z1638 u92 92),Z2838,(R Z3964 u48 48)⟩,⟨(R u50 Z860 50),(R u6 Z1915 6),(R Z3312 u127 127),Z4052⟩,⟨Z1105,Z2260,Z3579,Z4153⟩⟩,⟨⟨(R u71 Z303 71),(R Z1453 u61 61),(R Z2695 u114 114),Z3884⟩,⟨(R (R (R Z602 u5 5) u15 15) u45 45),(R u50 Z1707 50),Z2895,Z3984⟩,⟨Z925,(R u71 Z1994 71),Z3352,Z4073⟩,⟨Z1163,Z2348,Z3665,Z1163⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1232 57),Z2474,Z3775⟩,⟨(R u65 Z399 65),Z1531,(R u50 Z2765 50),(R Z3923 u48 48)⟩,⟨(R u71 Z714 71),(R Z1796 u107 107),(R (R Z3103 u92 92) u123 123),(R Z4010 u60 60)⟩,⟨(R Z998 u92 92),Z2062,Z3437,(R (R Z4099 u32 32) u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1317 u89 89) u92 92) u122 122),(R u57 Z2506 57),Z3823⟩,⟨Z459,Z1617,(R Z2805 u114 114),Z3947⟩,⟨Z787,Z1850,(R u63 (R u47 Z3231 47) 63),(R Z4035 u32 32)⟩,⟨(R u6 Z1069 6),Z2156,Z3550,Z4121⟩⟩,⟨⟨(R u70 Z272 70),(R (R Z1374 u89 89) u123 123),(R (R Z2646 u113 113) u123 123),Z3868⟩,⟨Z527,(R u1 Z1650 1),(R Z2854 u127 127),Z3970⟩,⟨Z873,(R u6 Z1925 6),Z3318,Z4058⟩,⟨(R u7 Z1124 7),Z2264,Z3591,Z4158⟩⟩,⟨⟨(R u71 Z311 71),Z1487,Z2700,Z3903⟩,⟨(R Z628 u69 69),Z1724,Z2904,(R Z3990 u32 32)⟩,⟨Z931,(R Z2005 u111 111),Z3376,Z4078⟩,⟨(R Z1187 u32 32),Z2357,Z3696,(R Z1187 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1202,Z2362,Z3713⟩,⟨(R u7 (R u6 Z317 6) 7),Z1500,(R Z2726 u61 61),Z3908⟩,⟨(R u6 Z651 6),(R Z1745 u114 114),Z2910,(R Z3997 u45 45)⟩,⟨Z947,Z2038,Z3385,Z4085⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1271,(R Z2484 u111 111),Z3783⟩,⟨Z427,(R u63 Z1552 63),(R u50 Z2771 50),Z3930⟩,⟨(R u71 Z729 71),(R (R Z1823 u44 44) u52 52),(R u125 (R u121 Z3148 121) 125),Z4018⟩,⟨Z1013,(R u57 (R u43 Z2078 43) 57),Z3470,Z4107⟩⟩,⟨⟨Z187,Z1322,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3830⟩,⟨Z469,Z1628,(R u63 Z2815 63),Z3955⟩,⟨(R (R Z840 u89 89) u113 113),Z1880,Z3305,Z4043⟩,⟨(R u70 Z1089 70),(R (R Z2166 u105 105) u122 122),Z3569,(R (R Z4137 u45 45) u60 60)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1400 u32 32) u60 60),Z2682,Z3877⟩,⟨Z557,(R (R Z1687 u105 105) u113 113),(R (R Z2881 u52 52) u64 64),Z3975⟩,⟨(R Z896 u114 114),(R u70 Z1946 70),Z3331,(R Z4064 u32 32)⟩,⟨(R u71 Z1142 71),Z2269,Z3652,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1213,Z2369,Z3719⟩,⟨(R u71 (R u70 Z343 70) 71),Z1518,(R u50 Z2754 50),(R Z3914 u32 32)⟩,⟨(R u70 Z667 70),(R u43 Z1754 43),(R u57 Z2928 57),Z4003⟩,⟨Z952,Z2048,Z3412,(R Z4090 u32 32)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1280,(R u57 (R u50 Z2490 50) 57),Z3789⟩,⟨Z437,Z1565,Z2788,(R Z3934 u60 60)⟩,⟨Z771,Z1831,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4024 u48 48)⟩,⟨(R Z1027 u5 5),Z2126,Z3509,Z4111⟩⟩,⟨⟨(R u6 Z255 6),(R Z1345 u59 59),(R (R Z2618 u52 52) u59 59),Z3837⟩,⟨(R Z495 u15 15),(R Z1635 u92 92),Z2833,(R Z3961 u45 45)⟩,⟨(R u50 Z854 50),Z1905,Z3309,Z4049⟩,⟨(R u70 Z1100 70),(R u47 (R u43 Z2181 43) 47),Z3575,(R Z4143 u48 48)⟩⟩,⟨⟨(R u7 Z286 7),Z1439,Z2692,Z3881⟩,⟨(R Z578 u92 92),(R u50 Z1701 50),(R (R Z2885 u52 52) u64 64),Z3981⟩,⟨Z905,(R u70 Z1951 70),Z3339,(R Z4069 u48 48)⟩,⟨(R u71 Z1155 71),(R (R Z2324 u105 105) u111 111),Z3658,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1225 57),Z2379,Z3749⟩,⟨(R u1 Z376 1),Z1523,(R u50 Z2759 50),Z3918⟩,⟨(R u70 Z676 70),Z1778,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4007⟩,⟨(R Z977 u52 52),Z2059,Z3433,(R Z4096 u32 32)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1293 u58 58),(R u57 Z2499 57),Z3803⟩,⟨Z450,(R Z1584 u127 127),(R Z2801 u114 114),Z3944⟩,⟨Z781,Z1847,(R u125 Z3187 125),Z4030⟩,⟨Z1057,(R Z2142 u58 58),Z3524,Z4118⟩⟩,⟨⟨(R u6 Z262 6),(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R Z2641 u113 113) u123 123),Z3854⟩,⟨Z512,(R Z1639 u92 92),Z2839,Z3967⟩,⟨(R u50 Z863 50),(R u6 Z1918 6),(R Z3313 u127 127),(R Z4054 u45 45)⟩,⟨(R u7 Z1113 7),Z2261,Z3581,Z4154⟩⟩,⟨⟨(R u71 Z308 71),(R Z1475 u89 89),(R Z2696 u114 114),Z3886⟩,⟨Z607,(R u50 Z1710 50),Z2897,Z3985⟩,⟨Z926,(R u71 Z1997 71),Z3372,(R Z4074 u60 60)⟩,⟨Z1170,(R (R Z2351 u45 45) u48 48),Z3670,Z1170⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z1234 57),Z2476,Z3776⟩,⟨(R u65 Z405 65),Z1532,(R u50 Z2766 50),(R Z3924 u48 48)⟩,⟨(R u71 Z717 71),(R Z1798 u107 107),(R (R Z3104 u92 92) u122 122),Z4011⟩,⟨(R Z999 u92 92),Z2063,Z3439,(R Z4100 u32 32)⟩⟩,⟨⟨Z141,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3826⟩,⟨Z460,Z1621,Z2806,Z3948⟩,⟨Z789,Z1851,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4036⟩,⟨(R u6 Z1071 6),Z2158,Z3563,(R (R Z4132 u45 45) u48 48)⟩⟩,⟨⟨(R u70 Z273 70),Z1377,Z2678,Z3873⟩,⟨(R Z551 u44 44),(R u1 Z1658 1),(R Z2856 u127 127),Z3971⟩,⟨Z876,(R u70 Z1935 70),Z3319,Z4059⟩,⟨(R u7 Z1126 7),Z2265,Z3593,(R Z4159 u60 60)⟩⟩,⟨⟨(R u71 Z312 71),Z1488,Z2707,Z3904⟩,⟨Z633,Z1730,Z2906,Z3991⟩,⟨Z933,Z2011,Z3378,Z4079⟩,⟨(R Z1189 u32 32),Z2358,Z3707,(R Z1189 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
