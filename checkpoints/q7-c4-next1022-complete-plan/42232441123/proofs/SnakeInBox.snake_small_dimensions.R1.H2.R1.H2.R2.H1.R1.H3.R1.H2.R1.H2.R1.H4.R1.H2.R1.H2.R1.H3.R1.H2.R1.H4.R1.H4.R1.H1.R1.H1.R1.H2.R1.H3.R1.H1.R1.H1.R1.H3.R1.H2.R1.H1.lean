import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 548883) (lf 846777897163456660) (lf 12617996333166656897046) (lf 3514795)) (node (lf 1269787) (lf 4094124085) (lf 8389369885) (lf 3424597)) (node (lf 99517413499043) (lf 1017924579749298371) (lf 131407143526599) (lf 126455112319016)) (node (lf 15906218149) (lf 5167996997) (lf 1007699) (lf 128657491050586))) (node (node (lf 148439304618014) (lf 828762948696850582) (lf 729175) (lf 3326229)) (node (lf 6241361947) (lf 139100906021037) (lf 6376087631) (lf 3408225)) (node (lf 127005338427555) (lf 56630687883331) (lf 61030211084363) (lf 138550545711156)) (node (lf 11745452199) (lf 6376005711) (lf 8523833451) (lf 2080894))) (node (node (lf 1220629) (lf 66524279119913) (lf 136354006221012) (lf 3375413)) (node (lf 4228112407) (lf 8523341871) (lf 140202699612367) (lf 3506547)) (node (lf 58827026571307) (lf 1035945575865450695) (lf 1071986469458493610) (lf 119859250413626)) (node (lf 3959857203) (lf 8781650092566125297862) (lf 140754468831452) (lf 3959857203))) (node (node (lf 5838725143) (lf 94905178115550791936065562) (lf 999920078253801626) (lf 3408193)) (node (lf 11476967587) (lf 1144019320927797406) (lf 843875) (lf 3506557)) (node (lf 3288703019) (lf 1663051) (lf 69826438324271) (lf 117661971955796)) (node (lf 12550824083) (lf 1744981) (lf 140754603065534) (lf 12550824083)))) (node (node (node (lf 1597603) (lf 11437260579666835947542) (lf 122610110881943) (lf 3178765)) (node (lf 120407194837147) (lf 33539064504365) (lf 121510733455517) (lf 3408215)) (node (lf 98967590576290) (lf 5704884293) (lf 130857387704518) (lf 138549740404776)) (node (lf 3288719399) (lf 13758980293) (lf 1859763) (lf 139652607492186))) (node (node (lf 13825851550) (lf 3825655861) (lf 8120901717) (lf 3490073)) (node (lf 10537361557) (lf 851282596235411612) (lf 8523604055) (lf 3375461)) (node (lf 1035923583082487970) (lf 118210990497987) (lf 109412288167125515646877738) (lf 116560447045686)) (node (lf 16040452263) (lf 7449731143) (lf 8255266875) (lf 16040452263))) (node (node (lf 46732801187861) (lf 991289) (lf 51133398278171) (lf 3522869)) (node (lf 14966579355) (lf 69823216672799) (lf 1144036915530088654) (lf 3408249)) (node (lf 102816082665643) (lf 5436416069) (lf 8389501035) (lf 136351925076026)) (node (lf 3691405347) (lf 114912858317001) (lf 2089087) (lf 3691405347))) (node (node (lf 100615985488019) (lf 103916399648923) (lf 6241869909) (lf 3547567)) (node (lf 12013854883) (lf 175926021652528) (lf 7181492323) (lf 3408255)) (node (lf 7315267629) (lf 12175256455500821782594) (lf 140203773485287) (lf 1736788)) (node (lf 11363464596172608782372) (lf 121510599237829) (lf 17249059068) (lf 11363464596172608782372)))) (node (node (node (lf 1376393) (lf 101717107957927) (lf 118761685827734) (lf 3293453)) (node (lf 102815008776339) (lf 4094074909) (lf 139103053717661) (lf 3359067)) (node (lf 56628540203047) (lf 117111747322053) (lf 1071983720075411622) (lf 109963242962996)) (node (lf 7449468971) (lf 14832771277) (lf 17181909208) (lf 138553901154406))) (node (node (lf 1812127763) (lf 466999) (lf 8120901705) (lf 3277083)) (node (lf 14832378013) (lf 1135011022027194524) (lf 69825364451415) (lf 3457387)) (node (lf 101716168335497) (lf 127008023060679) (lf 130307900334283) (lf 128655075131446)) (node (lf 3288703017) (lf 14966989007) (lf 1711436586065690684) (lf 3288703017))) (node (node (lf 117110136283283) (lf 136901614280873) (lf 104576584816600607743361050) (lf 3506487)) (node (lf 8191210140627843104918) (lf 140200551866543) (lf 1144036915261587614) (lf 3539321)) (node (lf 129205167038635) (lf 119310502109321) (lf 138554371817676) (lf 117661166649416)) (node (lf 12282405043) (lf 6107603027) (lf 1720444884832075838) (lf 12282405043))) (node (node (lf 100066162565266) (lf 105015911211163) (lf 51133398294605) (lf 3162443)) (node (lf 8338730055520019054755) (lf 5033746499) (lf 15504007331) (lf 3539327)) (node (lf 11879686315) (lf 129206375243971) (lf 140203773485231) (lf 119861129461846)) (node (lf 101716973740181) (lf 120960776315076) (lf 3187075) (lf 101716973740181)))) (node (node (node (lf 1679517) (lf 105015642841239) (lf 66526426882133) (lf 3244303)) (node (lf 837756402579759250) (lf 68723570810909) (lf 1135028616763637916) (lf 3277149)) (node (lf 100617059377319) (lf 1630279) (lf 991305) (lf 126455917625396)) (node (lf 11879702699) (lf 15906611405) (lf 8523849851) (lf 138554169589866))) (node (node (lf 10403111059) (lf 3825639465) (lf 136903762043093) (lf 3309863)) (node (lf 8117414157133615939732) (lf 8523341883) (lf 69825364418591) (lf 3482023)) (node (lf 828755251310133384) (lf 127008023109831) (lf 131407411765419) (lf 139650191573046)) (node (lf 11879694504) (lf 16040714443) (lf 1711436585126035516) (lf 11879694504))) (node (node (lf 116560313417877) (lf 136351858458792) (lf 121510733373595) (lf 3440955)) (node (lf 2885984291) (lf 860289795624386718) (lf 193520355475536) (lf 3391869)) (node (lf 837765199746654370) (lf 936859236700815496) (lf 1957999) (lf 1638472)) (node (lf 12550856883) (lf 5839151171) (lf 141304358887615) (lf 12550856883))) (node (node (lf 5972877333) (lf 855787295844155546) (lf 6241820749) (lf 3244369)) (node (lf 29140078370853) (lf 15235326147) (lf 7315677221) (lf 109962437656616)) (node (lf 11879686309) (lf 129207314768067) (lf 1144045712696983726) (lf 136353804124246)) (node (lf 846777897163571364) (lf 1761367) (lf 3326211) (lf 846777897163571364))))) (node (node (node (node (lf 141841429446674) (lf 1499191) (lf 12617969311018801217558) (lf 3547567)) (node (lf 10404224882845128286226) (lf 4094124077) (lf 105181121517887267174711324) (lf 3490133)) (node (lf 99517413531813) (lf 1613893) (lf 131407143526567) (lf 128654135607336)) (node (lf 15906349229) (lf 6241787981) (lf 1007667) (lf 1785946))) (node (node (lf 1433759) (lf 855785096552431766) (lf 5973401673) (lf 3375385)) (node (lf 4093878293) (lf 139100906021021) (lf 8523604059) (lf 3440993)) (node (lf 127005875298467) (lf 56630687948871) (lf 61030211084331) (lf 139650057355316)) (node (lf 12819226795) (lf 7449747535) (lf 8523833435) (lf 138555109113976))) (node (node (lf 3556941843) (lf 8120639541) (lf 136354006221000) (lf 3391797)) (node (lf 6375858207) (lf 8523341855) (lf 140202699612319) (lf 3539315)) (node (lf 58826892337187) (lf 1035945575865442498) (lf 1062978719843958954) (lf 126456320278586)) (node (lf 3557187619) (lf 1712209) (lf 140754468831420) (lf 3557187619))) (node (node (lf 5838921751) (lf 105016045559979) (lf 120960977551514) (lf 3440961)) (node (lf 12013838499) (lf 1441185969646010416) (lf 876643) (lf 3539325)) (node (lf 7315234859) (lf 58829979623499) (lf 69826438291535) (lf 119860995244116)) (node (lf 6863008549520194945170) (lf 12544200349672429731908) (lf 140754602934462) (lf 6863008549520194945170)))) (node (node (node (lf 13020446866) (lf 11437233557518980268054) (lf 122609976533143) (lf 3195149)) (node (lf 102814874558611) (lf 68723570860085) (lf 139103053766861) (lf 3424599)) (node (lf 1368103) (lf 11953868503918762827842) (lf 130857387704486) (lf 139649252048936)) (node (lf 4228259887) (lf 14832738507) (lf 1851570) (lf 128658296356966))) (node (node (lf 1204243) (lf 3825655861) (lf 729173) (lf 3522841)) (node (lf 12684861595) (lf 1135011022429913260) (lf 6376054815) (lf 3424613)) (node (lf 1035927981531652258) (lf 127007083520195) (lf 131407546245347) (lf 117659958689846)) (node (lf 16040583343) (lf 7449862223) (lf 8255135803) (lf 16040583343))) (node (node (lf 10182981059645553156114) (lf 101717107974313) (lf 104576584825608357357961290) (lf 3359031)) (node (lf 12819095703) (lf 105015911309487) (lf 1004422578034032798) (lf 3424633)) (node (lf 129204361732267) (lf 119310502125765) (lf 68726792478797) (lf 138550948364346)) (node (lf 3691405331) (lf 14027440332) (lf 69827243532351) (lf 3691405331))) (node (node (lf 118208171532435) (lf 103916399583387) (lf 6241869901) (lf 3178821)) (node (lf 15235080355) (lf 175925887434800) (lf 7181459491) (lf 3441023)) (node (lf 4094009381) (lf 120410416455883) (lf 131407411994831) (lf 136353669906516)) (node (lf 11363464596172608782356) (lf 121510599237781) (lf 17249059064) (lf 11363464596172608782356)))) (node (node (node (lf 1638537) (lf 105015777091751) (lf 122060220711062) (lf 3326221)) (node (lf 120407194820755) (lf 8389107765) (lf 1135028616763703500) (lf 3391835)) (node (lf 10847144907794660253730) (lf 112163609419970) (lf 991335) (lf 116560312827956)) (node (lf 4228243495) (lf 15906513101) (lf 17181909176) (lf 139653412798566))) (node (node (lf 10134659219) (lf 8120639543) (lf 729161) (lf 3424547)) (node (lf 12684861589) (lf 1564735) (lf 69825364451407) (lf 3285391)) (node (lf 6789194545579406164104) (lf 118211393151171) (lf 130307900334251) (lf 1490998)) (node (lf 1369121227842879528) (lf 16040730831) (lf 1711436586065559612) (lf 1369121227842879528))) (node (node (lf 117110136348821) (lf 101717040857256) (lf 104576584825607806998102042) (lf 3522871)) (node (lf 1319070) (lf 140200551866527) (lf 6376104025) (lf 3187075)) (node (lf 102816082649251) (lf 119311039013001) (lf 138554371817644) (lf 119860189937736)) (node (lf 12550840499) (lf 5704933443) (lf 1720444884831944766) (lf 12550840499))) (node (node (lf 117658348609682) (lf 102816351084699) (lf 68725718605909) (lf 3244363)) (node (lf 1351717) (lf 6644392003) (lf 15772442819) (lf 98967321215016)) (node (lf 11611234469) (lf 129207314784459) (lf 140203773452495) (lf 126458199326806)) (node (lf 103915996995733) (lf 120960776315028) (lf 3195139) (lf 103915996995733)))) (node (node (node (lf 1679533) (lf 105015642742935) (lf 5973401685) (lf 3260687)) (node (lf 981871590655615122) (lf 103916399665325) (lf 1135028616360984732) (lf 3342685)) (node (lf 127005338443943) (lf 47833655337027) (lf 991273) (lf 128654940913716)) (node (lf 11879702695) (lf 8707854109071898132676) (lf 8389615723) (lf 139653681234026))) (node (node (lf 12013723795) (lf 466997) (lf 136903762043081) (lf 3195179)) (node (lf 2080595991) (lf 4228309039) (lf 122610245099727) (lf 3359091)) (node (lf 828759099802173576) (lf 963883583378350274) (lf 129207851638955) (lf 109963645616186)) (node (lf 11879678120) (lf 14966972615) (lf 141304224653533) (lf 11879678120))) (node (node (lf 1237015) (lf 1531963) (lf 122610245001371) (lf 3522875)) (node (lf 6644097059) (lf 1144019321196298414) (lf 193520355442768) (lf 3416479)) (node (lf 1053937981860438178) (lf 972888033719779464) (lf 69826438324327) (lf 136352864600136)) (node (lf 12282388643) (lf 5839151123) (lf 141304358756543) (lf 12282388643))) (node (node (lf 1261056277933637652) (lf 846779546229620890) (lf 8389369941) (lf 3342673)) (node (lf 3557105701) (lf 13624729795) (lf 1603340847549022244) (lf 116559507521576)) (node (lf 12685025453) (lf 981897982156300482) (lf 1076488969238724782) (lf 138552827412566)) (node (lf 846777897163571348) (lf 48934106488855) (lf 3350935) (lf 846777897163571348))))) (node (node (node (node (lf 1335443) (lf 34638307581975) (lf 12617996333166656798742) (lf 3383707)) (node (lf 10404368998033204142098) (lf 4094124061) (lf 121510733455565) (lf 3539285)) (node (lf 94569275629730) (lf 5704818755) (lf 127008828350631) (lf 1376296)) (node (lf 8707709976289488486564) (lf 7315628109) (lf 679987) (lf 136354072559706))) (node (node (lf 1695903) (lf 855784546461073558) (lf 8120901719) (lf 3408153)) (node (lf 6241361941) (lf 139100905971885) (lf 6376087583) (lf 3490145)) (node (lf 127005875364007) (lf 12027736546106405347394) (lf 109412288176133265261609034) (lf 102266795671606)) (node (lf 16040452267) (lf 5302214727) (lf 8523833403) (lf 139654620758136))) (node (node (lf 3557007381) (lf 466985) (lf 136354006204616) (lf 3424565)) (node (lf 10671579287) (lf 69823216705591) (lf 140202699579599) (lf 3252619)) (node (lf 10994520702001000833058) (lf 1646665) (lf 1071985919098699946) (lf 128655343566906)) (node (lf 3557187603) (lf 5436448841) (lf 140754468700348) (lf 3557187603))) (node (node (lf 47832446984211) (lf 105016045559963) (lf 122060489179290) (lf 3506497)) (node (lf 15235063971) (lf 175926021685304) (lf 811075) (lf 3359103)) (node (lf 3288703013) (lf 58829979639883) (lf 13503516619794991923246) (lf 126458065109076)) (node (lf 1482805) (lf 12544200349672429731860) (lf 140203706269886) (lf 1482805)))) (node (node (node (lf 4899282953) (lf 11437260579666835849238) (lf 122060287959238) (lf 3244301)) (node (lf 120407060603027) (lf 68723570860077) (lf 139103053766813) (lf 3490135)) (node (lf 56628540153895) (lf 117111478853827) (lf 127008761233574) (lf 100067638165556)) (node (lf 7449485359) (lf 15906480331) (lf 206716306915384) (lf 1884262))) (node (node (lf 1543675923) (lf 66524279136309) (lf 5973385289) (lf 3195163)) (node (lf 14832345243) (lf 1135011022429913244) (lf 8523604047) (lf 3539301)) (node (lf 1384489) (lf 118211393167559) (lf 131407546245323) (lf 119858981978166)) (node (lf 8781505959783715651750) (lf 14027448523) (lf 2072701) (lf 8781505959783715651750))) (node (node (lf 99516339626131) (lf 136901614297269) (lf 104576584825608357357961242) (lf 3408183)) (node (lf 14966579351) (lf 105015911309471) (lf 1144036915530088606) (lf 3449251)) (node (lf 102815948431523) (lf 110514274869385) (lf 139104127639757) (lf 139650460008506)) (node (lf 3959840803) (lf 14027423944) (lf 69826438225983) (lf 3959840803))) (node (node (lf 118209782145171) (lf 105015911276715) (lf 8389369947) (lf 3227975)) (node (lf 12013887651) (lf 1597507) (lf 15772475619) (lf 3473791)) (node (lf 7315234853) (lf 129206509478091) (lf 131407411994799) (lf 138552693194836)) (node (lf 11363446580124630417428) (lf 119311307415701) (lf 17249042680) (lf 11363446580124630417428)))) (node (node (node (lf 147339658756124) (lf 105015777091735) (lf 1777753) (lf 3162383)) (node (lf 120409073901723) (lf 8389107757) (lf 995415378645057692) (lf 3440987)) (node (lf 100616656707747) (lf 116561924366530) (lf 843849) (lf 117659824472116)) (node (lf 7449468967) (lf 14832738501) (lf 140754200232120) (lf 1917034))) (node (node (lf 10403094675) (lf 66524279136297) (lf 991321) (lf 3522851)) (node (lf 14832345237) (lf 4228341815) (lf 69825364451359) (lf 3309935)) (node (lf 828759099802173604) (lf 127007486173379) (lf 130307900137643) (lf 136351656640566)) (node (lf 97318524526761) (lf 13893198023) (lf 14020088513050138345532) (lf 97318524526761))) (node (node (lf 98966516703378) (lf 136351858475188) (lf 122610379350219) (lf 3359035)) (node (lf 1319068) (lf 140200551833775) (lf 1585318752055656528) (lf 3219847)) (node (lf 129205167055019) (lf 972891882211819716) (lf 130307833036972) (lf 126457259802696)) (node (lf 12148170915) (lf 5704933395) (lf 1720444884026638398) (lf 12148170915))) (node (node (lf 117659959222418) (lf 855787295844221098) (lf 51133398294557) (lf 3178833)) (node (lf 24741763391523) (lf 13356277955) (lf 15772442787) (lf 100066832859176)) (node (lf 12684992683) (lf 120410416439491) (lf 140203773452463) (lf 128657222615126)) (node (lf 103916265447573) (lf 118761551593620) (lf 3219847) (lf 103916265447573)))) (node (node (node (lf 13691617436) (lf 855785096552530086) (lf 5973401673) (lf 3293455)) (node (lf 981886983818403986) (lf 103916399665309) (lf 1826911) (lf 3318163)) (node (lf 127005875314855) (lf 56630687899719) (lf 598057) (lf 1474612)) (node (lf 12819243183) (lf 1695823) (lf 8389615707) (lf 2031736))) (node (node (lf 12013756563) (lf 8120639541) (lf 136903762026697) (lf 3309867)) (node (lf 4228112411) (lf 4228309023) (lf 140202699612375) (lf 3391859)) (node (lf 828759099802157192) (lf 1035941177416278210) (lf 1071986469458690250) (lf 116560715481146)) (node (lf 1466419) (lf 16040714439) (lf 141304224653501) (lf 1466419))) (node (node (lf 5838659603) (lf 94905178124558541550665770) (lf 122060556427466) (lf 3350935)) (node (lf 87650737709102135901454371) (lf 1144019321196298398) (lf 193520221225040) (lf 3441021)) (node (lf 1053944579064422562) (lf 972891882211819656) (lf 61030076833839) (lf 138551887888456)) (node (lf 12282388627) (lf 6107586627) (lf 140203773386943) (lf 12282388627))) (node (node (lf 1261056277933637640) (lf 855786745484361882) (lf 6241820701) (lf 3375445)) (node (lf 3557138469) (lf 15235342531) (lf 1892455) (lf 117659019165736)) (node (lf 15906250925) (lf 1053955576194228418) (lf 1144045712696787118) (lf 139652339056726)) (node (lf 828761849185206420) (lf 47834326425623) (lf 3416479) (lf 828761849185206420))))) (node (node (node (node (lf 1597587) (lf 11437260579666835947558) (lf 122610110881991) (lf 3211529)) (node (lf 102815008792731) (lf 8389107771) (lf 139103053766869) (lf 3359063)) (node (lf 98967322140834) (lf 5704851525) (lf 131407143297191) (lf 136350717116456)) (node (lf 1433647) (lf 14027432139) (lf 1666398938913718322) (lf 138553095848026))) (node (node (lf 1695919) (lf 1515577) (lf 5973385289) (lf 3424537)) (node (lf 6241624093) (lf 139100905971869) (lf 6376054863) (lf 3514795)) (node (lf 819750800968704162) (lf 113812943986883) (lf 109412288176133265261609002) (lf 109963377180726)) (node (lf 12819226791) (lf 7449731147) (lf 8255266907) (lf 139654889193596))) (node (node (lf 5704687637) (lf 8120639529) (lf 1794139) (lf 3506485)) (node (lf 12819095707) (lf 69823216705567) (lf 140202699579551) (lf 3375481)) (node (lf 10994736874783114616866) (lf 5436416071) (lf 1941613) (lf 1523770)) (node (lf 3959873587) (lf 1513254010252525640) (lf 139104060407996) (lf 3959873587))) (node (node (lf 47832447049751) (lf 103916399648939) (lf 1810525) (lf 3522881)) (node (lf 11476983971) (lf 175926021685296) (lf 811043) (lf 3383707)) (node (lf 4094042157) (lf 58829979607107) (lf 13503584176538181550126) (lf 128657088397396)) (node (lf 29140480991253) (lf 12544200349672429617172) (lf 141304359002361) (lf 29140480991253)))) (node (node (node (lf 145140367032329) (lf 11437260579116744491030) (lf 122060287959190) (lf 3260685)) (node (lf 120409073885339) (lf 4094074925) (lf 139103053717709) (lf 3539287)) (node (lf 56628540137507) (lf 117111747289283) (lf 130857387475110) (lf 102266661453876)) (node (lf 4228243499) (lf 14027432133) (lf 141303956054201) (lf 136354877866086))) (node (node (lf 1812111379) (lf 3825655849) (lf 8120901717) (lf 3244315)) (node (lf 10805813397) (lf 1135011022429847708) (lf 8523603999) (lf 3391851)) (node (lf 101716168335525) (lf 127007486189767) (lf 131407546245291) (lf 126456051843126)) (node (lf 1450033) (lf 14027448519) (lf 1711436586065690716) (lf 1450033))) (node (node (lf 117108525670547) (lf 136901614297257) (lf 104576584825608357357895706) (lf 3424567)) (node (lf 14966841503) (lf 140200551866551) (lf 1144036915530023070) (lf 3506553)) (node (lf 129204227498147) (lf 119310502125705) (lf 139104127639725) (lf 116561655005256)) (node (lf 3959840787) (lf 5839167571) (lf 1720444884832075870) (lf 3959840787))) (node (node (lf 118209782210711) (lf 105015911276699) (lf 6241869853) (lf 3342663)) (node (lf 15235113123) (lf 5033730115) (lf 15504007363) (lf 3506559)) (node (lf 7315365933) (lf 120410282221763) (lf 140203773485263) (lf 139652204838996)) (node (lf 11363464596172608667668) (lf 121510330671253) (lf 3162371) (lf 11363464596172608667668)))) (node (node (node (lf 1417373) (lf 101717107859607) (lf 5973401685) (lf 3211535)) (node (lf 120409073868947) (lf 8389107741) (lf 1135028616763703452) (lf 3490139)) (node (lf 127004935774371) (lf 116561924391109) (lf 843817) (lf 119858847760436)) (node (lf 7449600047) (lf 15906480325) (lf 16711876792) (lf 136355146301546))) (node (node (lf 12013707411) (lf 8120639543) (lf 119311441764553) (lf 3211559)) (node (lf 14832607389) (lf 4228341791) (lf 69825364418639) (lf 3342703)) (node (lf 792726454291169416) (lf 127008023044291) (lf 131407411962027) (lf 138550679928886)) (node (lf 11879694508) (lf 14966972619) (lf 14020088513050138345532) (lf 11879694508))) (node (node (lf 116558702747794) (lf 136351858475176) (lf 122610379350171) (lf 3391803)) (node (lf 1335331) (lf 140200551833759) (lf 193520355475544) (lf 3375485)) (node (lf 129205167022243) (lf 7969930299079227113608) (lf 138554371571884) (lf 128656283091016)) (node (lf 12148170899) (lf 6107619411) (lf 141304358887647) (lf 12148170899))) (node (node (lf 117659959279767) (lf 855787295844221082) (lf 68725718605853) (lf 3211601)) (node (lf 3557072931) (lf 13624713411) (lf 1053968771877191842) (lf 102265856147496)) (node (lf 15906218155) (lf 129207314800843) (lf 1144045712696983758) (lf 1753174)) (node (lf 103915996881045) (lf 120960574849172) (lf 3227907) (lf 103915996881045)))) (node (node (node (lf 647199) (lf 855785096552530070) (lf 8120901719) (lf 3326223)) (node (lf 1946378261) (lf 139100906021045) (lf 6376087639) (lf 3375457)) (node (lf 100617059360931) (lf 47834057990211) (lf 1925227) (lf 136351522422836)) (node (lf 16040468655) (lf 5436465223) (lf 8389615675) (lf 2064508))) (node (node (lf 801725406134829203) (lf 3825639465) (lf 119311374647496) (lf 3178801)) (node (lf 6375596059) (lf 8523341879) (lf 122610245099679) (lf 3424627)) (node (lf 1400875) (lf 1035945575462789314) (lf 1071986469458690218) (lf 117660227125306)) (node (lf 3691421747) (lf 16040845519) (lf 141304224522429) (lf 3691421747))) (node (node (lf 3691241495) (lf 94905178124558541550665754) (lf 122060556427418) (lf 3375425)) (node (lf 11208532131) (lf 1144019321196232862) (lf 1859683) (lf 3473789)) (node (lf 1417261) (lf 972891882211803272) (lf 69826438324303) (lf 139651399532616)) (node (lf 12550824099) (lf 6107586579) (lf 140754603065566) (lf 12550824099))) (node (node (lf 1261056277933621256) (lf 1548349) (lf 8389369933) (lf 3391829)) (node (lf 99517145063587) (lf 15235375299) (lf 61029808365639) (lf 119858042454056)) (node (lf 12684992677) (lf 1053962173398221003) (lf 1144045712428351662) (lf 126458467762266)) (node (lf 846776247694688404) (lf 12617996333166656897094) (lf 3449251) (lf 846776247694688404))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ea63b584170ef1 0x1eae214841f0ec1 0x144c3c647a98f52 0x1c323d7c79d0f5b) (w 0x1d423d8c233047a 0x14323d9c41f0862 0x1ede19887b5823a 0x16323dcc1170a19)) (q (w 0xbdc29e47bb8466 0x17fc36e47bd85f2 0x1f0630b80208f7f 0x842f986d50c2d) (w 0x43c08887c38006 0x4461ba8300821f 0xcc420647c5864e 0x1f2614985b08f8f))) (q (q (w 0x1ed23e5c2c50ba1 0x130422e47b58b12 0x723e7c3770f9b 0x17823e8c54f0a9a) (w 0x15d43d747d38bce 0x1f5e2f385de8fab 0x150a3ecc6e70c95 0xa3edc4f306f2)) (q (w 0x17d430545ef8bde 0x1f7630b860b802a 0x15140c1838d0039 0xa8c3e847df8a7e) (w 0x1f8e245801c8fc3 0x162a3f2c6050cf9 0x1f9434347e789da 0x1fae08682068fd3)))) (q (q (q (w 0x117a3f6c0630411 0x33c22f47ef812e 0x2dc13b47f184ee 0xb4c26385e48fe7) (w 0x1fde02083e48feb 0x1fe60338065021d 0x17023fdc14904f1 0xe3423147fd871a)) (q (w 0x20060d580288fff 0x200e27185490a49 0xa2402c1570a89 0x20262ba8807877a) (w 0x19aa400c3bd1001 0xb92335c6710da6 0x19c637286050cbe 0xa405c439081d))) (q (q (w 0x13962fa85f309ca 0x150a2fac38b0ff9 0x2dc24c838b0732 0x70414581e88ffb) (w 0xcc421d8410901b 0x7441268220901f 0x204e21b84109023 0x1baa336c6c50cd9)) (q (w 0x205e34588158d9a 0x195240cc3311025 0x206e12e86558c0a 0x104a40ec46d0b65) (w 0x1b9c372481f897a 0x165a411c6c71043 0x1b6c33f482584a2 0x20a63538646904f))))) (q (q (q (q (w 0x1804341482b8d06 0x74412582208c03 0x20be411858c905b 0x17f4418c6c90b19) (w 0x192630186489067 0x142a419c8330c85 0x12fc20948358ab2 0x20e624e840e906f)) (q (w 0x164241dc4a30ba5 0x10e42c8483d8876 0x21061268596907f 0x1b62421c4390b2d) (w 0x211e36488458db6 0x212625d837708c9 0x161c32086e70d75 0x213614385b29097))) (q (q (w 0x213e0e8824d043d 0x9da428c24d0b25 0x1b942e94853853e 0xea42e748558c0a) (w 0xde4231485787fe 0x216e21e859690b3 0x185c316c6d50c59 0x9da30bc021010a)) (q (w 0x1b34331485d83a6 0x68c13d485f8d96 0x17fc365486185c2 0x192c373865e90c7) (w 0x205640a85d090cb 0x18a2433c4391049 0x1b6c32146298d4e 0x21a61d185ce8c87)))) (q (q (q (w 0x1652435c6430cc1 0x11b426b486d849a 0x1b963f286e490df 0xa22ffc5ff0d45) (w 0x208434f47e5834e 0x21ce08e882c90e3 0x177a43ac3310a11 0x21e626288778ae6)) (q (w 0x9da43dc4a90ba5 0x142a43ec1d9059e 0x1efc340487f823a 0x1efe3df86449103) (w 0x93c2cb48838b66 0x221e0d382de910b 0x9f2444c5630b9d 0x14142c5488b812e))) (q (q (w 0x223e17a833c911b 0x224633f86db0d41 0x14fa449c09708c9 0xa2c12f48958b12) (w 0x842fd861e912f 0x187e1d088688bf7 0x1a2a434c6e70d0d 0x205c1ff468b8d9a)) (q (w 0xc74254887b1133 0x227615f85d29137 0x208436b489f8952 0xffa451c5af1143) (w 0x1422452c6050d0e 0x42c28548a789da 0x22ae162887a9153 0x1442456c10b040d)))))) (q (q (q (q (q (w 0x42c28848af8632 0x22ce0e987e69163 0x163245ac5a31139 0xad417248b7847a) (w 0x22ee19785089173 0x1be23f1c48d0fc5 0x1c0237cc5150a2e 0x1be445ec7550a3a)) (q (w 0x1d6428e8704917f 0x1df421c876e9183 0x8fc006807e9187 0x231e1ca8314918b) (w 0x4ea464c1210a15 0xec03848cb823a 0xab400b82aa919b 0xbdc1c483148557))) (q (q (w 0x233e02381ea855b 0x16ba468c2930b65 0xc741ff48d38a92 0x17be2f885ee91ab) (w 0xf3c2f8c04707c9 0x1826304801491af 0xb9246cc11d0449 0x6fc10448db8502)) (q (w 0x5ac0b282ea91bb 0x5ae031840282cb 0x8246fc3190805 0x1b542f947dd8fba) (w 0x81c40a864e8be7 0x161a470c2bf102b 0x16c2471c5a9038e 0x188a472c59b0a92)))) (q (q (q (w 0x822311c64b0dce 0x23a603188e7856a 0x8222f7c3d90bdd 0x179c2c948eb838e) (w 0xf9444085b691db 0x173a477c3cf08f6 0x180c33348f18952 0x199e27b858a8c07)) (q (w 0x1632479c37d08c9 0x48c28648f58492 0x23e6091851091ef 0x164a47dc3cf07c9) (w 0x93c11048fd84a2 0x2406434864091ff 0xf8a481c3cf07c5 0x3bc2c54905860e))) (q (q (w 0x240648081ea920f 0x1b1a484c0630801 0x1a8426b490b90d2 0x23ec2fec67f0bfa) (w 0x135a33fc417008e 0x181634386050d3e 0x1b2a486c0630802 0x9242c684d70bfe)) (q (w 0x1a2436d86bc8bff 0x1400384f68d97 0x1a343538650921f 0x244e21788f49223) (w 0xf8a48ac4ed0a79 0x193a48bc6ef0c02 0x2466375864f8d9a 0x246e15f889d040e))))) (q (q (q (q (w 0x165a48ec42b09ad 0x14dc13e491f8876 0x248e487858a9243 0x7fa2ffc4350bfd) (w 0x6fc0f4492580a2 0x24a607d81e8924f 0x135c2d988450d41 0x173a496c2931257)) (q (w 0x24c62d7892f9142 0x14f2499c8a10b65 0x19240f449358afe 0x167c42649378dc6) (w 0x167c14585b2909b 0x24ee1eb89089273 0xde43ed827308c9 0x1c04b88f2927b))) (q (q (w 0x234e2cd88d291e7 0x135a352c6a70d49 0x1864010493f90e2 0xafc48882088c33) (w 0x250603182311212 0x7aa4a1c2b90ba1 0x162a341c6831052 0x45c285482983ae)) (q (w 0x251e0f1858a928b 0x2624a4c03904ed 0x14ec13e494b807a 0x253e2d085d0929b) (w 0x7ea329c6690ca5 0x193c104495180a2 0x10dc3e349538dba 0x2344114895292ab)))) (q (q (q (w 0x14ec2324957837e 0x189e366862692b3 0x173a4adc5e70b21 0x257634686a70dde) (w 0x162a355c6cd0d55 0x1b34340495f83b2 0x25862cc85ae8d03 0x7a2478c59911e1)) (q (w 0x17b42ef49638382 0x161c36583fe92cb 0x25a617b837c92cf 0x242230ac6d30c29) (w 0x118a365c8e30d96 0x138c3c546d38156 0x14543a848e389c2 0xb5c26385e292d7))) (q (q (w 0x25be21c83f292db 0x25c60e081bf0e49 0x241621383d11209 0x25ce3a785150ec9) (w 0x161a4bac2d10bc1 0xad410346bd8d7a 0x25e61178977838e 0x15a4bdc2870e89)) (q (w 0x7f40fc897d8166 0x260606782de92ff 0x260e00c801b0551 0x129c26d839f07fd) (w 0x1244247801c873f 0x261e0d2815a930b 0x174a47bc4f111ed 0x120426b49898972))))))) (q (q (q (q (q (q (w 0x8c16d498b8d46 0x33c40542db85ba 0x17d400e42dd8196 0x11740c1898d8156) (w 0x121c2e2898f88be 0x6400b85549323 0x265609182249327 0x265e0e382c504bd)) (q (w 0x154a4ccc11d0439 0x1f7a2a8c5510036 0x154e13e82750156 0x17924cdc3d70ec5) (w 0xca4206499d897a 0x25260f08948933f 0x173a4d0c15704e9 0x1b642d849a38ab6))) (q (q (w 0xcac28446d98db6 0x269e23384d6934b 0x26a62ce846d0b5d 0x26ae07480e704e9) (w 0x24224d6c0e10211 0xcc445349af8b0a 0x225644a82749363 0x16c22f9c5f30005)) (q (w 0x211434449b38b32 0x82c4888404936b 0x26de0df80630456 0xffa4dcc46d0ec5) (w 0x18424ddc4b107ae 0x7aa308c0150d3a 0x174a022c0450532 0x65410349bd895e)))) (q (q (q (w 0xa642d94195832e 0x5dc0ad42998902 0x185630a8020937f 0x9da4e0c15104e9) (w 0x1b6436449c38192 0x27162c4850a8db3 0x1912357c6db0d5d 0x14d423146458d9a)) (q (w 0x23c641788f0938f 0x1ac236cc6d90b19 0xbd428646b18d72 0x272611587ec8d73) (w 0x14f24e5c4ed0a21 0x27361bb84ed0ad6 0x126c4e7c01b0561 0x8ec17249d1816e))) (q (q (w 0x27560ec899893a7 0x143a0b8c171036d 0x824085858511be 0x192c343820d841a) (w 0x18c2c686c70dce 0xe244b4464b884a 0x237e0b989ac8d0f 0x1f22401c59b1005)) (q (w 0x13c43dc49698b32 0x1f2e2d287ca8f73 0x214a4d6c41f116d 0x76c4ca485383a6) (w 0x22ae2d288aa932b 0x19c2491c03d1245 0x8dc32549d78456 0x192e27a8804846f))))) (q (q (q (q (w 0xa2fbc5f70005 0x183c00a40038bf2 0x183630680148bf3 0x8200ac6130029) (w 0x1874010460f8c36 0x184e31a80dc8043 0x161a06ec63301b9 0x1afc2c3461b8d76)) (q (w 0x18ce36085868c3b 0x1a322c3c6c30b0d 0x1a9c34b46358d4e 0x18ae334862a8d1b) (w 0x184a32dc6690cb5 0x1b9c34846138cd2 0x186e373861a8cd3 0x1a4a32bc6db0cad))) (q (q (w 0x1b6c35e46918db6 0x37636680dc8d27 0x18ea30ec6cd0c39 0x1b142fb463b8daa) (w 0x17e635985f88bef 0x82307c6b30c1d 0x197431040218d3a 0xe32e80028c43)) (q (w 0x5c200ac65d0029 0x105c47741718332 0x197612282ea8333 0x1a5e29e81770a89) (w 0x24a234ec3790601 0xfc2353c1c10472 0xde41b984550626 0x7ec0bf81048d67)))) (q (q (q (w 0x1af602886bb83fa 0x115424486970039 0x1b0607d880c8d7f 0x89c12688b90e65) (w 0x14f434b85568d87 0xff61fe820a8d8b 0x1b3638a841f0e3d 0x1af236ac4210ef1)) (q (w 0x1b1235ec00503ae 0x1d0236dc2f7061e 0x87a373c59d0b3e 0x121435f480580da) (w 0xfd405a83f08d7f 0x23be27a800a9173 0x18c396492989e6 0x91411886f493b3))) (q (q (w 0x162c07281f893b7 0x13bc28449dd83aa 0x1b5621a86d493bf 0x82a4f0c30d06ad) (w 0x160c20089e39222 0x33403949e58b02 0x27a6279858a93cf 0x27ae2cf85990e99)) (q (w 0x132626680250991 0x13d4266c1d50b15 0x27be01184d093db 0x174a4f8c3bf0afe) (w 0x15243ca49f3858a 0x27de44e872493eb 0x1e6a4fcc0c90131 0xae42e949fb8a92)))))) (q (q (q (q (q (w 0x1da4fbc9f713fb 0xedc18049ff819a 0x166c3a24a018776 0x1a5c0ac4a038b3e) (w 0x9c1db8a058a8a 0x28260908510940f 0x1012505c5490e61 0x55c2a9440580c6)) (q (w 0xad414382e28aa7 0x2c17e8410941b 0xec41dd835c941f 0x284e26380289423) (w 0x52c2a04a15898a 0x285e0e382068297 0x28663be849f0f11 0x286e25184a90ee1))) (q (q (w 0x16944fb4a199432 0x16942d18740943b 0x1a9e14086a6943f 0x1bd6379822d0de9) (w 0x1bd411a82410e19 0x91c11e86f2846b 0x91e1eb84008483 0x1f0237ac51b0e09)) (q (w 0x146c37b462d8c5a 0x1d8c24f87609443 0x1c5c24f87149447 0x11e418483e2944b) (w 0xc94001866e944f 0x1a4c3744003874a 0x13842738002874b 0x70c2fb862e8007)))) (q (q (q (w 0xc05d86930106 0x20a337c3ff0802 0x704349462d8c5a 0x1c0628d87009453) (w 0x138c3a185690e89 0x10f42c84a2b89c2 0x28be30189d2945b 0x162410f4a318de2)) (q (w 0x28d648487329467 0x173a51bc3bd0675 0xb141044a398dd2 0x28f630186f09477) (w 0x1d3a51fca3110f5 0x1252520c417083a 0x22943634a43816e 0xa2407c81e8914b))) (q (q (w 0xefc06684ce8513 0x29164aa881910ea 0x11ac1e2c3c509a9 0x292614081ea948f) (w 0x202a1efc3df0bed 0x174a525c49d00b6 0x17c2518c2811462 0x7041444a4d8856)) (q (w 0x11f423c860a8513 0x293e32d86f088f3 0xc4c00e82f70da5 0xfcc1fb843d072e) (w 0x27e2528c183090e 0x742fa8463006a 0x60c4c88a510166 0x264624385c50b82))))) (q (q (q (q (w 0x170a528c3b70d0d 0x263c2e04a538fa2 0x64430b498f8b8a 0x295e14089d294ab) (w 0x1bc43018a598572 0x7ac04f825e94b7 0x297e1e7840094bb 0x274c435c86b03d5)) (q (w 0xd7a531c04714c3 0x105c47d4a658876 0x10a6214858c94cf 0xa226ac61f09a9) (w 0x12ec014461f8672 0x29ae30f841314d3 0x29b60ed81dd0015 0x1ce2341c68311f5))) (q (q (w 0xf3c3be4a6f856a 0x298e1408a6294e3 0x8242e9805b1071 0x56241cc64d0dd2) (w 0xf542f94a7381ce 0xf4e23c8a4d07a6 0x139223cc4a914bd 0xcc420944e589ce)) (q (w 0x135625684d494eb 0x2222360c6450d81 0xffa53bc4b71132 0x12dc42b4a798752) (w 0x58c40d8640896f 0x1b0432c46418512 0x704145819104ba 0xbc31880848d83)))) (q (q (q (w 0x70414481eb0bf2 0xf6c01884008513 0x215e2ad878e9037 0xb601683db0801) (w 0x135a1e2c47f0789 0x190253dc6e10d4a 0xa2412f46418382 0x1bac37486450cae)) (q (w 0x182c3e086c10ba2 0x24e42d8847f0c82 0x12b425781c10516 0x17440218a548d83) (w 0x20840f5825f04ba 0x1b7436b86450caa 0x12bc0e0828b0d82 0x1efc0224a7d895a))) (q (q (w 0x195452e4a7f8532 0xa6436e86d70c8a 0x1f400683c68533 0x10d445b400d89b6) (w 0x704145829880fb 0x32360c6c10533 0xa2433b801f0176 0x1041f984150c16)) (q (w 0x195c35281eb04be 0x1ba437786270c8a 0x190436085d30dd6 0x24e42d8846708fe) (w 0x3614c81c10516 0x24e400fc8a10ba5 0x26e2144c46d0946 0x107c3be429988f6)))))))) (q (q (q (q (q (q (q (w 0x190614382e488ff 0x1902360c4350b19 0x71c51d49b98572 0x16c40b1825c9477) (w 0x7045314163851a 0x297632b8660851b 0x152531c0a907ed 0x1442540c0a9006a)) (q (w 0xe0c26b4a83824a 0x494285438389b6 0x2a1e0648462950b 0x1c22544ca8108c5) (w 0xcdc4ef4a8b8a36 0x22be08588ae951b 0x76c547c4f50b15 0x2a4e16287ec9523))) (q (q (w 0x1e7254ac3bb099d 0x7742c54a978dea 0x2a6e19b800a9533 0x117a543ca8708b9) (w 0x25ba54ec96f1502 0x128c3c14a9f9502 0x2a8e1d783ca9543 0x1f1a552c4e10c39)) (q (w 0x198c52c47c78876 0x2a9c32286a6954f 0x27f62d289fc954f 0x28c2554c3cf07fd) (w 0x2a72555c2b90b4a 0x12a437f86fd090e 0x1c24555849d0946 0xa3237fca97154e)))) (q (q (q (w 0x1bfc37d828d8476 0x24e237fcaa70572 0x211441c4aa788da 0x2abe1ec83fe955b) (w 0x8fc37186030c81 0x128c2d2823f001a 0x3637f8aab0572 0x7aa555c47b0ed1)) (q (w 0x8fc4674ab18f7e 0xa2c37586450ed2 0xa2453e4ab38382 0x8fc2d281c114fe) (w 0x1efe3df89388513 0x169455982890ba5 0x1c1437f800d0572 0xa2632281ea801b))) (q (q (w 0xfc237fc48707e5 0x29426b4a7d886e 0xc6e18d8aae94ff 0xfda006c00d0f41) (w 0xe241894aaf9502 0x43450b4ab385ee 0x36006871c956b 0x1a8c4c583c50c11)) (q (w 0x11c623883e29317 0x233a55bc1830551 0x180431948cf8476 0x196e32d86e29573) (w 0x2aee36b86690895 0x113252fc41914bd 0x12cc2e74abd87a2 0x10441dd888e8967))))) (q (q (q (q (w 0x2b061888a7c957f 0x7aa502c5891409 0x4e2561c043038a 0x82a562c11d049e) (w 0x1c2563c2090326 0x15cc2f24ac9818a 0x20ac1f24acb898a 0x93410e482b83d6)) (q (w 0x139c0e18692959b 0xc2e1c0830a959f 0x1ca568c2cf04e9 0x204410e8033059a) (w 0xaf430a4ad3849a 0x25a256ac209158e 0x254e15f81bf12a6 0x217413d81a3137d))) (q (q (w 0x9dc0ba827c95af 0x235e20d88d695b3 0x2b6e3c985170e15 0x2b7621084a70809) (w 0x118a56fc2f50685 0x11a45264ae1811e 0x72572c3d115c7 0xa841518ae7872e)) (q (w 0x264424385c50b82 0x741cb85c095d3 0x194c2c34aeb930a 0xa841518aea95db) (w 0xa94153801c95d7 0xc8419187c295df 0x2bc606382d88f87 0x2932579c3b708c5)))) (q (q (q (w 0x105c1e789090fd2 0x2bd630d86d68fd3 0xd7a57bc2110a19 0x2422551c35b1546) (w 0xf3c20d80471202 0x33c06482789203 0x2bee2cc88d095f3 0x81a4a1c5a51285)) (q (w 0x211c4684afd857e 0x55429f4aff8b1a 0x3f414781e89603 0x29c05188fa9607) (w 0xb1c4de40a385ca 0x186c36340a78b4a 0x2c163ec820a858f 0xda2583c0670801))) (q (q (w 0x10642c6436985de 0xacc04082769613 0x128c2d185d3089a 0x2c3624383f69617) (w 0x17e164805f0411 0x16ca164c55f0c29 0x2ac42d84b0f88ce 0x43418e89b69623)) (q (w 0x11c20d86829627 0xf942c088d08d07 0x191c32286010dba 0x11c23d842b03d6) (w 0x13a431946478526 0x211c3dd4b158b4e 0x2c5e18285f68f77 0x236e11482b511b5)))))) (q (q (q (q (q (w 0x163442fc85f05c9 0x2c6e0ad827a9633 0x9f258ec29305c5 0xb8258fc15505a2) (w 0x55413e4b218356 0x2c9608d850e9647 0x2c9e239859d0b65 0x832594c41b1211)) (q (w 0xf1a106c64f0d16 0xb8a1d0c4dd0742 0x25820c4c1930312 0x2114330419388ce) (w 0x2cae0d3812889bb 0x1792596c19d036d 0x14f2597c56f0982 0x1002598c45d077e))) (q (q (w 0x87a599c3d7093e 0x12c42e94b358566 0x16145264b378b46 0x100259cc47b0c8e) (w 0x156c4a74b3b8962 0x2cee1eb8b3a967b 0x178a59fc06f0449 0x127c1ff4b418566)) (q (w 0x7ba5a1c31d07ae 0x1ca5a2c28f01fa 0x15a42f04b47818a 0x13b42b68b009693) (w 0x1efe3df880c9603 0x7b25a5c06300f5 0x16e20f6c0f70386 0x9440824b4d8526)))) (q (q (q (w 0x26a5a7c1fb03fe 0x2ac04c4b51815a 0x2d561248b1896a7 0xdea5abc17b036d) (w 0x12c42e74b598712 0xe5c1894b5b8b46 0x2dc056827896bb 0xf4c303800e96bf)) (q (w 0x11c0f68b4500fe 0x1dcc55a873e801f 0x178c4f3822480ff 0xf4e059805483db) (w 0x81a303c47d09ad 0x23ea55ac1bf0452 0x105c02486071122 0x181e579845e8093))) (q (q (w 0x224602880530135 0x1f2c10385591161 0x180c17242c5858a 0x134c58c48b18dc6) (w 0x2bce45885b309a7 0x255440c80cd00e1 0x2d8608d850a968b 0xa9e3e882a70b89)) (q (w 0x112c05e80a10c59 0x734349445388a6 0x18c42fb84e50106 0x65c30786190f82) (w 0xe9c05e802f013e 0x168c2258abd0ba6 0xf741ef40bd8d22 0xe6405b801c874f))))) (q (q (q (q (w 0xf7e21c83f087bb 0x18b625f809308bd 0xd62346c68d0ddd 0x2d8e21f8abd8022) (w 0x425b2c4f90d25 0x7840054b6784a2 0xc925b5c1df16d3 0x12a42e783ff0752)) (q (w 0xa6c14e801c864b 0x2db60e981f9053b 0x2cae1108b2b043d 0x9d21fec58507f9) (w 0x164a5b7c29f03a6 0xa1c3924b71849e 0x2dd601d858a96e7 0xfa5bbc9ab024d))) (q (q (w 0xbe45ae4b7993fe 0x2df617c831296f7 0x103a5bfc09708c5 0x19dc1e34b81899e) (w 0x2e1614981ea9707 0xd0a5c3c09704f5 0xbf419e4b8985fa 0x7f4019897e9717)) (q (w 0x2e3e1bc845c971b 0x7fa5c8c2bf0fd9 0xa1c2d84b9380ae 0x208425b4b958b3e) (w 0xeac53c44b790d2 0x18425c84008757 0x29e602381ee80c3 0x174c060c0c10801)))) (q (q (q (w 0xf5c25888d4972f 0x2e6e0df81ea9733 0x1bac44f4b9d8526 0xbec19e4b9f8d16) (w 0x22d625188b49743 0x4f409d80df0211 0x11e620b84789747 0x2ce2566c1d11599)) (q (w 0x59c0d94b398476 0x5a40b782ea82cf 0xffc4da896082d3 0x2e9625483cf08f6) (w 0x25825d3c58f043d 0x1c02a4ba988f6 0x27260df89c89757 0x6fc36e864f0415))) (q (q (w 0x2ebe13f887c975b 0x234a105c1bf0415 0x62c0d94bb1908a 0x23aa0d9c2e505d6) (w 0xe422f48eb856a 0x2ed608a821c9767 0x171a5dbc1570a7d 0x3840824bb9853e)) (q (w 0x2ef620f8b329777 0x49a1fec3fd1211 0xafc55a4bbf81d2 0x25bc019880a9783) (w 0x2f1614585b09787 0x7aa444c4ad1111 0x2c425e3c0470456 0x227a5e4c59f0516))))))) (q (q (q (q (q (q (w 0x145954bcb8b32 0x2f360e8897f171a 0x8725e7c00500a9 0x249a5e8c1d9059e) (w 0x10446249278452 0x2f4e25383fe918b 0xa25a3c039168d 0xebc1af48bb9176)) (q (w 0xe456443af86b6 0x2e861da8ba09593 0x2b42539c1a114e5 0xbbc1854ad183b2) (w 0xc2e2b489ca85df 0x27ca4cbc5a5132d 0x13c450449f38b4a 0x2f162cf8bc49413))) (q (q (w 0xa503c3bf140d 0x8ec323400385e6 0x287612d8a1c8c8f 0x240236dc2f90db5) (w 0x76456949018456 0x254e114895295a7 0x320b1c59f02c5 0x206c3374bd583ca)) (q (w 0x124c00c84968cdf 0x15dc01385788927 0x15de054801c892f 0x24022bcc1dd1009) (w 0x8c45c84805837e 0x24062e48bd49037 0x16ba162c1c70589 0x6a40144b918532)))) (q (q (q (w 0x2f5e065880097ab 0xc525ecc19d0275 0xc561ad835d071e 0x1ea5edc5170e11) (w 0x18c02387ed0c46 0x1fb61148417037e 0x17825eec1ab0af5 0x15bc2ef4bdf8ae2)) (q (w 0xb545ef4be1898a 0x9f4073812897bf 0x2cc1584be3849e 0x11c11d807a97cb) (w 0x2f9e08c821c80f7 0x2fa621585fd1499 0x117405683950935 0xf2a5f5c2ad08ca))) (q (q (w 0x126a1c3c3ad070e 0x119422e80ad0722 0x14543ac43ad870e 0x1c125f7c78d17db) (w 0x2fce3c68bf18a2e 0x2fd611882b50c81 0x177a5fbc70d0e1e 0x2625fcc5e317ae)) (q (w 0x5c24d4bfb8072 0x1174056809897fb 0x32c16c4bff88ca 0x300e57a85ae9803) (w 0x8a44734c05879e 0x30261c5837c980f 0x302e38781c70e19 0x2e92606c1c71805))))) (q (q (q (q (w 0x4fc2934ba5882e 0x303e067821e827f 0x2a498c5991261 0xfa608c093132a) (w 0xb540144c138196 0x31c22f4c1585ae 0x156c38d4c17819e 0x306e196840c9833)) (q (w 0x258260ec08f04f5 0xed42844c1f88e6 0x308e07981849843 0x17925fdc0c517f5) (w 0x1b41124c258aea 0xed417d837a984f 0xa9e15385c09853 0x122c2468aef14a5))) (q (q (w 0x30b60d181589857 0x150c29e81a502b1 0x1e7c2cc87a0985f 0x16642d187869863) (w 0x1e9c2ce87889867 0x12a44a04c339866 0x17524a0c5830b02 0x107446a4c35857e)) (q (w 0x93401986ba91ab 0x30de0ee80051022 0x277c61cc1a9024d 0x270a61dc5890a1a) (w 0xcc03849c3819e 0x30fe0568bfa987b 0xee4232881f08ba 0x14345eb850a9883)))) (q (q (q (w 0x1f4429f4bd78442 0x311623d88d29887 0x5fc623c0b7055d 0x312e20589fe9893) (w 0xfda626c2bf0f41 0x892627c3970732 0xa2628c5e117aa 0x31562608c538986)) (q (w 0x170c62bc18103fd 0x13bc0054c5995de 0x2b0a62ec4f118b7 0x5fc0844c5f8476) (w 0x1224242801c98c3 0x3196197850e98c7 0xb1e1e782c71611 0x9ec13a80c716a1))) (q (q (w 0x1c06289870096a3 0x207622386e71039 0xa2616c2711859 0x17842f181a5077e) (w 0xa840a6827498cf 0x31a604d801d018e 0x1f72635c2a11309 0xa8400e4c6d86c6)) (q (w 0x31c04d4c6f8546 0x15d42f04c7184f6 0x142c51b850c98e7 0x31d607f81f8946f) (w 0x309263bc8451039 0x123c5774c7985aa 0x1d0263dc5c30b82 0x221263ec5a90b4e)))))) (q (q (q (q (q (w 0xa844e04c7f887a 0x320621c840c9383 0xb92641c24f0021 0x72642c2930cc6) (w 0x117c22e808f06e6 0xf7c0598ae6990f 0x4741104ae792de 0xb262b082c89913)) (q (w 0x2a645c06300f5 0x323e0eb8c8d83aa 0x324607480e3026d 0x104a649c2cf0bc9) (w 0x15d40144c95942a 0x87264cc573192f 0x26a264dc12505aa 0x5c0824c9d908a))) (q (q (w 0x25fe4bf8c9f80ae 0x32860e8824b17cd 0x6da651c56f0bc9 0x329609d813902f2) (w 0x1982653c0b500ad 0x31de143864118ee 0x2662654c27f03f5 0x9d2655c1d10496)) (q (w 0x141c209413f827e 0x104a656c4c700de 0x17f41f24caf80da 0x32ce0368c5c9963) (w 0xcdc2884cb59032 0x32e65ea850c996f 0x2cfa65dc29305c9 0x32dc0054b3f85ae)))) (q (q (q (w 0x309c64c8c5d196f 0x13140144cbd967e 0x1bc64c4cbf995e 0x31962b98c649983) (w 0x3252661c46917d1 0x32fa199c0290666 0x26fa64accaf098e 0xcac3da49bf81de)) (q (w 0xfd445c8054997f 0x331e16b8028998b 0x306a664c1190449 0x196c12f4c1b886e) (w 0xa40928c268cb7 0x102c5044ccb83ba 0x32f60928225197a 0x32f42c481db196d))) (q (q (w 0x131c2628ccb024a 0x270c0ba815a996f 0x5d606481d904fa 0x255265ecc5d0a21) (w 0xab41ac4ccb942a 0x333e0d38126999b 0x104a668c3310a1d 0x16240fe4cd380d6)) (q (w 0x335e2b485e499ab 0xf5c24f841f07fd 0x105441981ea99b3 0x20ce1fb83f10082) (w 0x336e303868708c5 0xff6344864d07f9 0x9f266ec48912dd 0x307266fc0cb018a))))) (q (q (q (q (w 0x74c5404c1d853a 0x338e151801c99c3 0x3396210842b0ec1 0x1de223fc47f0f49) (w 0x166c3cd4ce78952 0xc743ac4ce98b32 0x13c42c54ceb8f1a 0x1e84254877699db)) (q (w 0x33c6254877299df 0x33ce3d384a90ef5 0x7e25edcbdb0f21 0x94463a4cf584a2) (w 0x16844e9871a98eb 0x1b4441086030ba6 0x215c3cb4cf78d8e 0x16642d0879890af))) (q (q (w 0x1cfc1e7873c99f3 0x1d9c274876499f7 0x33fe1e7877699fb 0xa3438e4d018ed2) (w 0x3a42c54d038e8e 0x70444b4d058a22 0x1d6c20e8778912f 0x2a404c47b38f66)) (q (w 0x342600687469a0f 0x342e06780c708c1 0x14fa67cccf90f4d 0x174a686c1ab0346) (w 0x33a467c4d0f99de 0x1d9428b86fa99d3 0x33e64fa879e8df7 0xb44688c2d30051)))) (q (q (q (w 0x3c60a980f09a27 0x1dda68ac4070675 0x1c143ac87331626 0xa4c36c4b138f1a) (w 0x6400d82ae9a2f 0x34664fa85b0855f 0x280c3a585a90f31 0x341e01a8d069a37)) (q (w 0x34763a685a90f35 0x34742d285a10e89 0x8f411487349a3b 0x1e2c46a87749a3f) (w 0x174c2c085a10eae 0x612690c82110d2 0xbd419d4d23820e 0x1d1c5e4871c9a4b))) (q (q (w 0x306660c87189a4f 0x2a694c1d103f9 0x9c16c4d2b85ee 0x704140825e9a5b) (w 0xaac0c2801c9a5f 0x1bf2698c051009e 0x104a03fc72b00fe 0x148c12e4d339592)) (q (w 0x24960eb89248a47 0x34d601483b716fd 0x34ae3f78d2b08b9 0x26269bc29d03fd) (w 0x119269cc0ad018e 0x34ee01280c70d0e 0x2a69ecd3908c9 0x92c6944d3f807e))))))))) (q (q (q (q (q (q (q (q (w 0x2d405b81fe9a83 0x351649c871c9a87 0x34f26a3c1d70015 0x351a69ec00706f2) (w 0x15fa6a3c58b13da 0x352622a853d077e 0x103269bc1d31a6d 0x13d469f4d4b897a)) (q (w 0x77c0054d4d8b12 0x35465b5858a9a9f 0x1dd269dc0cf1a75 0x5442a14d538952) (w 0x355e26080289aab 0x2c6e16581d91635 0x35660d1819d0309 0x2a534ca691901))) (q (q (w 0x156c3ca48939126 0x234c4bd4d5b8f1a 0x943434d5d8b66 0x358615c87449abf) (w 0x2acc189839508b9 0x3596215876a9ac7 0x341a6b3c1250449 0x358443d4d698192)) (q (w 0x25c46054d6b8eea 0x11746b4846292e3 0x162c03688ee9817 0x53c2a148ef8822) (w 0xcc0054d6d89ea 0x9826b8c4111adf 0xafc3924d738516 0x35de1dc86869aeb)))) (q (q (q (w 0x7e268fcd1f0e39 0x144c3c84d798206 0x35166a287469af7 0x35f62d9859f0e8d) (w 0x1d1a6bfc0230afd 0x150a6c0c73313e6 0x1aea6c1c53d034a 0x2824005425784ae)) (q (w 0xad43944d858052 0x362615a87329b0f 0x1fa6c5c47b0ec1 0x1fe39f872b056a) (w 0x35ca6c6c2b504bd 0x63c0a34d738b3e 0x1a1a0a3c26104be 0x63e22f84630982))) (q (q (w 0x7e2130c5811b19 0x1cfa6c6c1d10496 0xddc5984d8f8952 0x29c6538876e9663) (w 0x1e92230c0c508c1 0x3342304ce799ce 0x364615c874288c3 0x364e3a5847b0e79)) (q (w 0x2a537ca6f0e99 0x240438e4d958072 0xeec19e4d978e8e 0x35842ad8d909b33) (w 0xae439d4d618ba6 0x2c16582867c9b37 0x367614382930e1d 0x16cc14388d10e1d))))) (q (q (q (q (w 0x25e608689789b3f 0x368642688a11285 0xfee1e783fb07c5 0x368e2318a871295) (w 0x1e7a6d2c47b0f21 0x362c3bd4da788f6 0x1d4421387609b17 0x10745894a419482)) (q (w 0x2c4e3ac87770e3a 0x34a42c580e50d75 0x24d2694c1d1049a 0x341a49acd831662) (w 0x336c3438da9804a 0x33ac3bb4dab9816 0x36be6b78b2a9b5b 0x15026d8c1250439))) (q (q (w 0x9c4f7415982b2 0x14f46c1857e93df 0x3c607880289b67 0x9f26dac47b0ecd) (w 0x369c3b44db782ae 0x36ee15f872e9b73 0x1cca6decc4d0e65 0x4840144dbf837e)) (q (w 0x3c60ef84f101e2 0x1cc26e0c09504f9 0x356c2e74dc3857e 0x36de0ef8db69b8b) (w 0x25324d0c1df1341 0x150a4a6c58908b6 0x1fa43994dc784e6 0x1c743bb87691b72)))) (q (q (q (w 0x2cc46c180289b73 0x22743984b31950e 0x1d6c28a878e9b93 0x372e15f87348eb7) (w 0x9d26e6cdbd0ba5 0x35842e74dcf853a 0x10c6218874e9ac3 0x37226e8c4e30f31)) (q (w 0x1c0a6e9c5cf0ab6 0x1cca6eac7570a3a 0x20163b48777100a 0x162a6ebc47b0e51) (w 0xefc2be4dd983a6 0x12ec25f80289bb7 0x2d4c00b8b4e9bbb 0x162a6efc0991a0e))) (q (q (w 0xa843fd4de183a2 0x6940d085108ff7 0x3ec11f87be9bc7 0x1c143cf87470e3a) (w 0x74c0b98dce847f 0x2bec38d47bf9a6e 0x74c5c94dcf8f36 0x33bc5894de5853a)) (q (w 0x379e15c8a6e9627 0x1e2a6f4c2930e3d 0x2542324deb91a6 0x5fc1584ded8052) (w 0x1e6664287989bdf 0x217413d81a302b5 0x11941c5829d1be3 0x10be21784309be7)))))) (q (q (q (q (q (w 0xa2218c01b17f9 0xdd40054bfd86ea 0x37de56c8c629beb 0x2a6fcc44307e1) (w 0x1541fb47c58f8a 0x126a6fecc631bf7 0x119463180b70716 0x25c3f78ad904ee)) (q (w 0x23c1b7801c9bff 0x1fba700c45f08ba 0x37ce0e980971be6 0x1742701cc6307ed) (w 0xef46d948a39146 0x36ce1bc83010a7a 0xa25c3c1e1170d 0x77c13e81ad012a))) (q (q (w 0x33c459e8d529c0b 0xa259ec8211a42 0x1f8a678c2cd0596 0xdd42324d218542) (w 0x37d43e64d5384de 0x381e1be8b7e9beb 0x2b6414d80971725 0x318c22f4e09802e)) (q (w 0x372e6e587a49c17 0x3732706cc630c0d 0x70412e4e0f9862 0x23422f4e118516) (w 0x380e0298e029c27 0x2aba70ac8290015 0x1bb270bce0b18c6 0x1441fb46ed8d62)))) (q (q (q (w 0x2eee0b98bba9c33 0x1a7270dc1510039 0x23c70d469d89e6 0x171a70dc27704ea) (w 0x27046714e1d95de 0x318c6434ce39c36 0x387e1e384d8990f 0x19ec710c3c709b5)) (q (w 0x7846ff4015802a 0x13d40ef85528cf7 0x388e0aa80288aa7 0x212413e8e25897e) (w 0x389e04b81e11bfe 0x7233bc6771c3d 0xa260ec1d3183a 0x304e0f08dff1826))) (q (q (w 0x1a5a6ffc84d0e85 0x7e270fc4f306f2 0x38a614d810303a6 0x2ed2715c9fd0e1d) (w 0x2046974bb583b6 0x35542c4827a9c5b 0x115c717c2a102a2 0x268a718c7e308aa)) (q (w 0x7842c549a38b42 0x15a71ac90f1c67 0xf3c3944e37800a 0x38ee66d83f69c73) (w 0x186a71ec14904e9 0x68c13b4e3f8382 0x390e0ef827a9c83 0x23724cfc99f191d))))) (q (q (q (q (w 0x1a5c643422d845a 0x30ae61582a69c8b 0x271e04789c71839 0x30d2723c37318dd) (w 0xde40054e498952 0x28a62d28a289c97 0x4aa726c0970015 0x2e1a095c1a101ce)) (q (w 0xecc29e4e4f82a2 0x336a728c3870796 0x394e1f983f11502 0x123472ac7e10b89) (w 0x302c1fb4e578fa2 0x2bbc1cb838d1cb3 0x121c2e285c1053e 0x176c61684649cb7))) (q (q (w 0x39760f889e8985b 0x9f2701c0171c05 0x2e1a72fc53f0b12 0x2cc24acc09712b2) (w 0x2a598c4f306f2 0x1cc2730c2d10aa6 0x15245ca4e639696 0x346c6ae8d931b6a)) (q (w 0x398e73187749b6b 0x399639b8b4b0ef5 0x37da733c00706f9 0x6fc4194df788ae) (w 0x39ae0e386929cd3 0x391271fc5a91c7d 0x7846fb4e4586ee 0x117c68383f69cdb)))) (q (q (q (w 0xfdc0638d069cdf 0x167c7084e7188be 0x39ce1c584649c23 0x39d6169867b0015) (w 0x186a73bc39908b9 0x1dec39b83cf038e 0x179273cc74b0eda 0x39ac3994e7b8af6)) (q (w 0xa1c3a34e6b9a02 0xddc3624e7d8b66 0x39fe1bb86968d8b 0x7fa620c3bd1881) (w 0x8c2bd4e818306 0xc040054e83804a 0x1c72742c3bd0772 0x40c6c64e878502))) (q (q (w 0x3a2e3f185bf1d13 0x3a363948a4d0e19 0x3a3e0bf80ab0039 0x1c1ba809908c9) (w 0x946964099804a 0x34b64c985c686eb 0x3a463928b4b0e7d 0x1c72749c2330e61)) (q (w 0x39ba74ac76900f6 0x641be4e97890e 0x1ccc4bc87049d33 0xee41be4e9b8f1a) (w 0x2e5415a865a9d3b 0x196e0e3859f050e 0xa32602c47b1809 0x30fc2324e9f856a))))))) (q (q (q (q (q (q (w 0x121c4c74c3f88ba 0x1d5c2ad875e9d43 0x306660c87229d47 0x156e3be855b0ee9) (w 0x3a962068ba1187d 0x35ba753c00700e1 0x34a42c58b2b09e6 0x3aa612689ed03a2)) (q (w 0x18ca752cea5081d 0x147437e46338c6a 0x3a9621c8ea48c6b 0x1ccc735864d12f1) (w 0x15bc0144eab8e0a 0x1ddc0cc87689d5b 0x3abe6b786ba8333 0xbfc60a8c3f109d))) (q (q (w 0x2660e8858b0132 0x178c2ef837517b9 0x1ddc341876897bb 0x3ac61cc85568d07) (w 0x1cea6bfc0251afd 0x2ae41f14eb38a2a 0x1d7c28e870a9573 0x1da46de8d028e17)) (q (w 0x3ade0368b2a9d6b 0x1f8c57781810b85 0x3a742324eb98916 0x340c3b44ebb800e) (w 0x8e40e086829a07 0x1c143a3871d1d0e 0x1a0e3018a568473 0x7ea440c8811671)))) (q (q (q (w 0x6f42c287f78fee 0xd405480569d7b 0x7f41578e8e9d7f 0x1ba2157cebf03f6) (w 0x1c8a514c9fd1452 0x193440d4e8f8c8e 0x3212760c1c70d26 0x8ec02382898512)) (q (w 0x165c21d8bec9d87 0x3b1e3408b389d8b 0x11ec14988811af9 0x1872440c7690e3a) (w 0x39f436e84e11a02 0x35f63b4847b0b3e 0x7f40bf8c4708bd 0x3af415783e50082))) (q (q (w 0x10546be81bd0b0a 0x1b7434088810b2e 0x1da423d859f1cfa 0x7f63c687471d8a) (w 0x1d1c270859f1d55 0x3af614386c29afb 0x3af2762cbf50e4d 0x167c73e86e30c06)) (q (w 0xeb45328eb308f6 0x1da45b38d7d17d6 0x22040fe824d04a2 0x1d420fec79f0f1a) (w 0x147439d46358c6a 0x8c4474451d8dee 0x70476146f7838e 0x219437b4881850e))))) (q (q (q (q (w 0x1d84394864111d3 0x35f66c387290462 0x21ea759c3750bc9 0x220275eca59147a) (w 0xf6c2f748818572 0x213426e89b88bdf 0x26e6031876089bb 0x3b2652b88651391)) (q (w 0x179c2f182b31a05 0x9345ee4ecb83fa 0x179c2c98ecb1856 0x10ec46041fd83fa) (w 0x1d1c15c8d029d97 0x3b3e0fe8ecd8f42 0x162c0fd890f00ad 0x1552768c24d03a2))) (q (q (w 0x2bb437b4ed3871a 0x3b5e73586e89dab 0x28d276cc2ff09ed 0x3394680877719de) (w 0x250c5278d2e946b 0xae444d4a4f8572 0x1d1c68087770eb2 0x3b6e0fe87a09137)) (q (w 0xe7c19085f31705 0xffc0e681cf09b6 0x1a2c30e86a5144e 0x27f437586ef0d02) (w 0x1ddc67785a509c2 0x1d1c3c687691a02 0xd1476d81fd19ca 0x7f612788c0839f)))) (q (q (q (w 0x1d1c3c685a51135 0x73e76d81cf1482 0xa366cd828d0e21 0x2d9c1c382ad06bd) (w 0x10ec2078597187e 0x73e0e78ecf17de 0x1eba190c4a91345 0x12ac26b439f839e)) (q (w 0x45416a8ca49137 0xadc58c4b83976a 0x167c57a8938856f 0xf7249cc1c108f6) (w 0xbdc5ac43dd8306 0xda61c0836895eb 0xfc21c0c3bb1a29 0x96c6f34b19890e))) (q (q (w 0x3456092861e96b3 0x23e25a1c41d1685 0x60c57348f989e2 0x31d60ea8c7495cf) (w 0x2e3a44bc59f112d 0x34d43f74d3d9a7a 0x35ce0e08d729a6b 0x29aa6cdc5711cc1)) (q (w 0x6fc6034a6b824a 0x25062108940980f 0x30ea5e4c1c11791 0x10ac03d4c3b8012) (w 0x20ee2d1883a80f7 0x1efa6d5c3ef1b55 0x74c56b47bf8036 0x12623e804895af)))))) (q (q (q (q (q (w 0x5d223ec01b18b1 0x13c468241758046 0x32de2ba8cb698b3 0x37c25aac41f16a9) (w 0x121c5574d0583a6 0x37c60ee8eb69bcf 0x29da527c5a5149d 0x31a404e4a778646)) (q (w 0x280e5018d5c98d3 0x3732609c0971825 0x271c00e4d5d8b92 0xc9620f8324938f) (w 0x3a130c58504c1 0x774613400f8476 0x2b9e1ee8ae6984f 0x38ba6a6c4f31a99))) (q (q (w 0x33c0ba4e2f8a9e 0x32de16a8cb682eb 0x31a26f8c0051be1 0x96c63b4c69800a) (w 0x343e2e48d0e98ef 0xada730c5a51d81 0xa4c76142b7883e 0x322e20b8c8a9d6f)) (q (w 0x24e205ec3d10179 0x24e63a387691a02 0x2012760c43f0b29 0x2dc45f84ec38502) (w 0x12743cf85e71d86 0x1e8249cc39f1272 0x24e43bb83cf1452 0x1d1c1cf8769093a)))) (q (q (q (w 0x24e64848738873f 0x27221cfc39f0f19 0x13843c64a299222 0xe7e3d7839f1d87) (w 0x3b3e0e386331211 0x11ec76dca7b1099 0x1ddc0e7849d082e 0x244437b4edd8f3e)) (q (w 0x16a475549099212 0x1c7461588fd0f2a 0x1714487897c9223 0x2f3475c858b1a52) (w 0x2dc461581d1049a 0x3b742f389110e3a 0x169476b8dcc9223 0x1da4488849d0f42))) (q (q (w 0x11e24bec39f039e 0x21ec02d86eb0d16 0x1e8442785a50572 0x73c4f789810e3a) (w 0x1da44be87771222 0x13843c68747073e 0x188c5a5439f8f1a 0x1eba43dc2310dee)) (q (w 0x16943d3439f873e 0x55c00549118b3e 0x240ad497d86f2 0x2d4609897d06fa) (w 0x2744218849b04f6 0x25422f84650716 0x6fc601497d8046 0x1e9c39c89fb08f6))))) (q (q (q (q (w 0x29c6674876f14e2 0x105c23d85991259 0x2f8c1124eab8952 0xfa5f1c1d9043e) (w 0x7844e18ad917ca 0x3b762188eb09daf 0x1e843b48eab0eed 0x3ac413885409d57)) (q (w 0x15bc3e684650862 0x3b7e2608b2f06ee 0x13cc770c3790a89 0x366e2b881551b36) (w 0x2c771c3791bd9 0x130c04a867b1b6e 0x25c72f4ee58046 0xa42b881551b36))) (q (q (w 0x151c76f8d131dca 0x1b7462285b90f2a 0x397e6d382931d8e 0x8c2618ee31ce9) (w 0x1da472f839e9d8f 0x78404b8b1e9cbf 0xb4c7724b1f9b36 0x397e72f879e9b37)) (q (w 0x1c7472f8eab0f3d 0x170469085c29cbf 0x1ccc3158c8a9a43 0x2fc446b8b710d0a) (w 0x1fb424e8b408d0b 0x2fc45b88733100a 0x1a1423385c504fe 0x1a163b485e70f1a)))) (q (q (q (w 0x1a043138645001d 0x397c3428776900b 0x235440246858e3a 0x4b420b83cf0d16) (w 0x1cc08c8d34900b 0x8743f1837308c2 0x93c4e08ce3043e 0x11861598dbd03b2)) (q (w 0x274c1c1828f0029 0xd1423085d50ac6 0x1e343d08e5f073e 0x1e545f6868519de) (w 0x198c35186eb0642 0x105c3c687a1100a 0x1a143b48cef0092 0x23fa00ac78d17e2))) (q (q (w 0x543bb404983b2 0xb4c2f140158e3a 0x23c13e44618986 0x1e9c6798c348ac7) (w 0x201656c815a8d0b 0xa246acc2d0a89 0x235e58f8b2f1dca 0x271a5a0c45904f1)) (q (w 0x271e3f18bb90a9a 0x36cc6c18d4917d5 0x1ffa49ac379126a 0xa723ffc5571d62) (w 0x376400a4c2d86e6 0x393c0054c35873e 0x2e1a4e3c29f138e 0x322e5dd810502fe)))))))) (q (q (q (q (q (q (q (w 0x20844348e0f1271 0x23ec232867d093a 0x33545b6804106e6 0x27fc2324939879e) (w 0xa740fa8373007e 0xb8266ac09703a6 0x256442e89ef1386 0x322c23d893919aa)) (q (w 0x105c47e8ea917b6 0x17a40058769012e 0x30d427984f5138e 0x24e61cf801503a6) (w 0xa2615c5e71855 0x30ac76f8b1f1b36 0x24e61cf80151272 0x213a342c6850e6d))) (q (q (w 0x1a12615c2cd00d2 0x1192342c5cf0b32 0x30b604b8959185a 0x6c00b8bbb1bc9) (w 0x322e0e98d0504f6 0xffa66acd5b0ba9 0x3412671c3cf19d6 0x33d40fd81031d7e)) (q (w 0xa7c0e9825119d7 0x352649c839f002a 0xa7c645808f1da1 0xe7c00a8c35121e) (w 0x1be26cdc9391a92 0x2d9c2c7878d06ba 0x36ce2548cd48df3 0x23ec33e882115b6)))) (q (q (q (w 0xf2c37c86bb0082 0x105c6cd82e1004e 0x2ee42e184670ed2 0x2dbc00d81810566) (w 0x23c5c98bbb020a 0xbf46a48c8b012a 0xa7c61a890f09ee 0x24e41cf801503a6)) (q (w 0x30d62548e0e8df3 0x9ea645c5e911f9 0x2e345a38bbb03ee 0x74c1268b2b0d76) (w 0x208461a8ada9a93 0x2f6c23d85af0dae 0x1da46748c8b1a92 0x541cf86f919f2))) (q (q (w 0x9344ee46f99272 0x1be400a839f053e 0x338c5b1835495b7 0x9c37583430d16) (w 0xacc68582e11b66 0x3b4c5b783970726 0x2e4c08080e1183a 0x140e98bb91326)) (q (w 0x24e437d84170012 0xa7c63a8adb0952 0xd0e37c8015073e 0x12343f181011725) (w 0xd0c3d046fb800a 0x540e9829f0df6 0x1e7a1a1c6f9073e 0x173c37488451752))))) (q (q (q (q (w 0x1e8467c8d5b0952 0x24e41a1876919d2 0x5dc5c38b928687 0x17144c987e31d72) (w 0x74c14f85e70b86 0x1bee5f687548df3 0x213c0e98b4704f9 0x382256dc39f059e)) (q (w 0x328456d815b02e6 0x2b6e1cf81d3059e 0x9ac2318ed90b15 0xb940c587c296c7) (w 0x18c44d840305d6 0x180c0e581c90462 0x1b8c602868b0d4a 0x16e42cd86dd0dc2))) (q (q (w 0x1e343cf87950e66 0x9fc6d383cf082e 0x238c1a186f919f2 0x62e1cf80151272) (w 0xd0c0e98adb19d6 0x541288939073e 0x1be61678bb48b73 0x1da42dc8c750316)) (q (w 0xd0c00a839f04a2 0x1e542cd8198802b 0x545f9418b8f3e 0x72c0e48b16802b) (w 0x1a0430e819987c6 0x5600a87768687 0x174c2dcc6e511f5 0x1b962cc847b0952)))) (q (q (q (w 0x9ea49ccab10b65 0x2d046aa4ab19d7e 0x2cc4718893c95b7 0x1f442dd8ae0962f) (w 0x7840058379162e 0x1f941104b1783be 0x25c03682cd1092 0x27a427a800b0af2)) (q (w 0x2d060ec895f049e 0x2dfa60ecb170b15 0x30d62df8c6f06e6 0x9dc0aa84bf05c1) (w 0x25c61a8b8712b2 0x162427984f50016 0x2d0600a8b41183a 0x2d04650ce571a41))) (q (q (w 0x30746504b418f3e 0x9ec7128958983b 0x24a404b8c351092 0x2f6c60e8ca10b12) (w 0xc5a494c0151682 0x20847074b41872e 0x2ea62d68ba90dae 0xac25edc1830ffd)) (q (w 0x2ea47474c1d8306 0x307413a81bd03b2 0x23c0aa85450356 0x2e3c231849d1bba) (w 0xde449a85471dba 0x67c09d49358b5a 0x30d60ef858a9753 0x24a400a89351aa1)))))) (q (q (q (q (q (w 0x16644998e0e926b 0x2e8422e4ce38b5a 0x5545c34ceb881a 0x12fc671802904fe) (w 0x338e04b8849093a 0x338c4ac89d10fdd 0x25c4248cf10f42 0x13cc27a800b1c4e)) (q (w 0x24a42d6847b126a 0x1502494c769002a 0xa7414d83730ffe 0xa45908155170e) (w 0x30b442484bf19e2 0x271c0058e27012e 0x74c4f6858b13d2 0x11923ffc0151252))) (q (q (w 0x103c17d89299592 0x268c6e14935881a 0x256666a8dbb19aa 0x1624d1c07b0e19) (w 0x8a446e40598166 0x171c1cd8c6e91bb 0x16fc0a4827a985b 0x1bca0a4c7e308ae)) (q (w 0x1c0a66ac229045e 0x2f9a28bc78b0a2e 0x9d2381c1d90596 0x16442cb85bf042a) (w 0x1e2e20781d919d6 0x381413a817b0375 0x3bc3c5832d19e2 0x103417e800b01d6)))) (q (q (q (w 0x4fa3c5c95f03b2 0x2d8a09fc5470b7a 0xa840dd81ad01de 0x1ba4357813f0b8e) (w 0x85c6ea85a10b9e 0x16442cb84110292 0x257c0ec88e31716 0x377416584bb093a)) (q (w 0xc5209fcd5b002a 0x8920a4c35b05f2 0x4fa0d6ca0f01d6 0x1e84008895f0292) (w 0x377416581ad0816 0x7644af88850f16 0x4fe3ff8497002a 0x119422f80251811))) (q (q (w 0x103c49a8ac900e2 0x3e215800e835b 0x1da45f783450e3a 0x1a043138645104a) (w 0x1e8409689590dd6 0x4fc0d6849d17e6 0xf3209fc7ff002a 0x6b622e83c10916)) (q (w 0x540ddc43b17dd 0x4fe3ff8e35027e 0x4fc10bc5e90b21 0x1194604845e827f) (w 0xcb41948ac9062b 0x9e23c5c40d081e 0x6ec09f47ff82b6 0xbfc231413f802a))))) (q (q (q (q (w 0x4645ec82228377 0x1f9442749358052 0x10240098934941f 0x73c25f84bb110a) (w 0x24d61278015027e 0x5449a843b1109 0x283e5078810926b 0x37c469480e5193d)) (q (w 0x7441268bcd0b16 0x4fc00a89351a12 0x2d8e46e8712926b 0x1ca2146c28d0e75) (w 0xafc104473b8462 0x10ec4128eb4979b 0x24d409f801517de 0x302674d874697cf))) (q (q (w 0xd741ad838f0795 0x1bac3278c08993f 0x4fc0e7849d1b02 0x4fe3d08be7126a) (w 0x24a249ac1bf1d6d 0x24a6206840f1742 0x1d3e219842b0e9d 0x2e866e98dbb0ba5)) (q (w 0x1192547c1df151d 0x2f9e17f82fd1a66 0x892671ce4104f5 0x24644fb4ceb8b12) (w 0x6400b85569a17 0x3526012897c9a43 0x1fd41698ee51d05 0x445324d9b804a)))) (q (q (q (w 0x2fac038843b110a 0x366c01482d10cf6 0xcb45fc85e7075a 0x2fbc21d8d4b081e) (w 0x5409f84bd039e 0x8c0128ee2802b 0x19ec6db800a827f 0x24e20e7c13f012a)) (q (w 0x87a532c1bf0452 0x2d1c1124bf9968e 0x2f1e0df8bc69b67 0x1caa6ddc5991145) (w 0x23c6f74dd59c72 0x2f5413e8275026e 0x37960118027034a 0x26ca6f8c1810211))) (q (q (w 0x22862cc85d31142 0x222a2b1c5631bdd 0xf3c594488b83c2 0x2ca62ac88a29367) (w 0x353a1d2c1bf0749 0x17126a7cce3170e 0x93c3814def853e 0x382675187548e07)) (q (w 0x1432707c7030051 0x2dda712c50b077a 0x2dde2458c6f12be 0x2a610c3b91841) (w 0x1422718c33b0f72 0x25471cc50d17aa 0x117422f8e4185f6 0x24f2718c7ef1c62))))))) (q (q (q (q (q (q (w 0x2264724493d8fa2 0x340467787a10e66 0x142c2ac8a410eee 0x37b4180811b0632) (w 0x1fec2be4e49802a 0x1f8c17d84590a12 0x2c49e8e491c9f 0x257c2c581df03c2)) (q (w 0x38c4246848b062e 0x122c3f74e31802a 0x39262768c5d11e6 0x2752718c0151c62) (w 0x39045b549d5849e 0x39062c5845d08be 0x395e2cb834f0275 0x2b6a720ce410029))) (q (q (w 0x1f8c24687d102a2 0x37b256dc48b18de 0xcac727850d0236 0x39042c58adb16d6) (w 0x2a718ce31002a 0x39247184e418fde 0x37040144e31802a 0x3706285812101ce)) (q (w 0x30ea724ce311181 0x162c5b58e490656 0x38c6718801512be 0x392600a87ef18b9) (w 0x122c727c8f318b9 0x38c472fc4ed1c92 0x15b40144e31802a 0x32e665c8d849d1f)))) (q (q (q (w 0x2e3c0058e8f0aa5 0x361633d8015039e 0xa461d811b0a19 0x257c2c5845f012a) (w 0x1172747c0151aa2 0x3a3e747833b05f6 0x143428481a90af9 0x6a41958d508353)) (q (w 0x38c400a8d851d1e 0x73c58080289b0b 0x3572747c015039f 0x1b5c410895f19de) (w 0x33e43d0879f12c2 0x3b742338e8f19d2 0x19ec62e8e311b0a 0x6a26c2c0151c62))) (q (q (w 0x6942854e3185f6 0x45c4604e8f8342 0x36143f7800b1c4a 0x2ff422e4e9b802a) (w 0x2302751c027004a 0x3a8c74d4eab8f72 0x2ff40d64e9b9b0a 0x7845b58e85066a)) (q (w 0x122c18b858b03be 0x6b600a8027004a 0xc0218bceab0015 0x9418b8bfd17d6) (w 0x6b400a867b004e 0x2c5b58cec862f 0x6b433d8317066a 0xc5e6c280151d36))))) (q (q (q (q (w 0x361400a8c2108b9 0x1cc43f6871a9d0b 0x1d9e3b387751b86 0x1ccc3f6c23111c1) (w 0x2c123b3c7670b42 0x1ce4481823100c6 0xc0c3b3876f0efa 0x7840e987c519ca)) (q (w 0x27543dc858b037a 0x3894085832f16ee 0xc5c45d856b0ab2 0x546c28027004a) (w 0x1f123b3ce8508ce 0x231c55e47c597d6 0x19ec3e280090f72 0x22ec1d98e850ece))) (q (q (w 0x9400a8317065e 0x1f8a18bcd85004e 0x25c33d87ef15b2 0x162427784f10016) (w 0x34ca18bc015062e 0x162c4af81df1536 0x1ee6278800a8ecf 0x1d9a3e2ca9b0351)) (q (w 0x1d9e3f7845f18ba 0x162c47981df0f89 0x393a3e2c48b15b6 0x1f1624587c509da) (w 0x10ec4a48c5d0359 0x1f1419c840d0826 0xc5c3b3848b18de 0x378c0ad41ad802a)))) (q (q (q (w 0xc041c5849b16be 0x1f16218800b1536 0x1d9c76e81cf186a 0x6b433d8c5d17d6) (w 0x1c20e7c015062e 0x273420987c511ee 0x31740e780250672 0x6b433d8edd17d6)) (q (w 0x6b600a83170ece 0x520e7cdd71d19 0xcd4088431798ba 0x1d9e1978abc8223) (w 0x2a3e2c1df19d9 0x117c04a8e3905f6 0x35406848e188ba 0x24f47184b0580ea))) (q (q (w 0x2384137848d08ca 0x1236719800b0b16 0x168429286ed129d 0x24f60d5857c8ddb) (w 0x6b400a87c50919 0x304a246c0151cbe 0x2c05a81e119c6 0x27441c583790936)) (q (w 0x253e6ec845f08ca 0x38e43f288010a15 0x253e04a894e96ef 0x352423282fb16d5) (w 0x253c0d480951bb2 0x12340d6801516ee 0x2ddc6ec897c929f 0x253c0ef848d002a)))))) (q (q (q (q (q (w 0x39cc479448d835a 0xc5c724809711e7 0xc5e00a848d09da 0x38cc2c58d530015) (w 0x9ea246c1ad062e 0xed447c494f829a 0x48c712497d8772 0xc5c013802505c2)) (q (w 0x12360d6848d002a 0x192e1bb856b0c95 0x143c08e8abd1181 0x940d68c1385c2) (w 0xe1c3f788c7004e 0x25c23283b50772 0x5427884ef0016 0x2e1a0d6c317091a))) (q (q (w 0x10c424d815b016e 0x1e6c2718a70862f 0x644e7448d8e46 0x273e4e8845e8f37) (w 0x23ce04b88f30fdd 0x9d2538c11b1181 0x37c070850b127a 0x79c30e40df83be)) (q (w 0x1ce20f3c6ab09f6 0x30d63be87231392 0x34ce1dd83bf0a11 0x142a6a4c1ad002a) (w 0x2a1a0cdc19f0336 0x33e417d879f0326 0x2016402827c8327 0x21140c98d5396d6)))) (q (q (q (w 0x33c2468d5d0dd2 0xa425f809502ea 0x37646a481ad093a 0x222c54d419399d2) (w 0x8c4f78e8f16ee 0x6b400a81a90326 0x12746dc41939a92 0x33c76b448d897e)) (q (w 0x7642464d85819a 0xde454389d104ee 0x2540678d850016 0x12360c98dd9035a) (w 0x38e45bb8e271535 0x540c9848d09a2 0x38e20c9cd49035a 0x353a246c4d11536))) (q (q (w 0x151422d837917b6 0x2c06580856d02aa 0x54c580856301bd 0x77c5bb802901e2) (w 0x36dc2be8dc081bf 0x37c0118095019e 0x546ec819303be 0x6b206fcd49035a)) (q (w 0x3c600a8e33091a 0x64e3bb8d0107fd 0x29046ae86eb0d16 0x12342d08794891b) (w 0x6a418c832b0f42 0x54719800b093a 0x6b46a480f1097e 0x2b6c42c448d92be))))) (q (q (q (q (w 0x254067800b091a 0x38cc6a481ad01e2 0x37e00a87c501be 0x173a078c2bf0e6d) (w 0x1642246c5991266 0x8c6a94563887e 0x694445800a90b3 0x68444549339bb6)) (q (w 0x24cc014850f0016 0x1f9449e850e9267 0x231c60949339266 0x2c04b8d35100a) (w 0x24cc01383b1077e 0x13c42778589035a 0x231e00a80df09da 0x162499cdbf03d5))) (q (q (w 0x338c01f859703ea 0x134404b840b080e 0x231c1dd800b0052 0x13c42778589035a) (w 0x201202cc01501be 0x1f8c4e848c785c2 0x2c0632788dc95b7 0xcc421d80110291)) (q (w 0x1e6c4e88e068293 0x254067885893a3 0x13bc27884ed00b2 0x16600a81ad01be) (w 0x37e2b983350a11 0x37c5bb8c250051 0x5462d81ad8016 0x22ec4604bdb80b2)))) (q (q (q (w 0x1642b98e25022e 0x2f6c014801509e2 0x304e1688c2497b7 0xddc1b587d7062d) (w 0x1fbc01484650ae6 0x1646098005012e 0x304c5ed8317802a 0x277a5edc059002a)) (q (w 0x34d62ba800b0656 0x2f6c26080150052 0x29c42854d4980b2 0x15d400584ef1aa7) (w 0x352426080150052 0x37026a4c05917b6 0x77c0148d130aea 0x94472b4d8589e2))) (q (q (w 0xfc020818a9b73 0x33e404b81e100ee 0x2c7c639827f0bce 0x25c0148ce305a2) (w 0x546c28d4903c2 0x1645ed84c1097a 0xcec2ba8a088317 0x142a504c0090052)) (q (w 0x2f6e27881231932 0x326c58f824d13a1 0x130463380290bce 0x25c18b888b04ee) (w 0xb3c5ed8d49000e 0x16400a818b03b2 0x273c21887fe8317 0x8c40281d308be)))))))))) (q (q (q (q (q (q (w 0x1f1404a82d30986 0xb4c2308cd70bce 0x5402c818b0986 0x1d1c50b87328317) (w 0x1ffe4bf86ba862f 0x25fe61082fb1c71 0x93c4e7cbd71331 0x15ac36249d1823a)) (q (w 0x15b62b68b608d8b 0x2d8645f843d193d 0x164a5edc4c110ed 0x63c1fb4c6784a6) (w 0x180c46d8732831f 0x1e7c38e8d9f0dc6 0x119c64ccd1b0e8e 0x352601b803d031e))) (q (q (w 0x243c2c588291532 0xfda6dfc88b1322 0x396c2e28ae907a6 0x445b04ae9890e) (w 0x1040c74b619712 0x8a432d8bc90102 0x1c7464c84670e66 0x6ea0c7c7470f3e)) (q (w 0x40c0058ddf18c6 0x63c128813301ca 0x4c67c85890046 0x67c0d58de48377) (w 0x2d8400981bb11fa 0x178c25e858903da 0x67c0d28dbf15d2 0x28b401181ab17aa)))) (q (q (q (w 0x33e447e818e8377 0xa4c0f4418f95d2 0x13ec356864903db 0x15422b83f70606) (w 0x424630801704f2 0x164c09b822701e6 0x2ba467c88e30026 0x63c0e981df0e3a)) (q (w 0x2ba42f1879f117e 0x22fa324c58b037a 0x192411186ad849e 0x36fc2f184bd13ce) (w 0x6ac5ea819f034a 0x6ee51681bb0046 0x243c2c588291a91 0x63c45f46499322))) (q (q (w 0xb541688a2d0c92 0x3a620c7c1bb0bc2 0xfdc605805505fe 0x2fdc14985b68377) (w 0x251a2dbc6630dba 0xc54003800905fe 0xb642ee80c708ca 0x8244328cba8c93)) (q (w 0x15ec62985de921f 0x10f4356418f831e 0x13045ee85910b26 0x10f44f046ad831e) (w 0x39427b8011117e 0x3a842a881b9030a 0x2ba61288e2893c3 0xb8c49381af1845))))) (q (q (q (q (w 0x1b8c32286030e66 0xa4c11d8b4d0dba 0x2784574879f0e3a 0x9c467c85510b16) (w 0x1ab4167826f04ca 0x1174232846718c6 0xacc40083b30772 0x13042f185df1d42)) (q (w 0x63e0c78025004e 0xb8e5598b7b0a89 0x1ab65ca8b4d0e1d 0x15042c481811d01) (w 0x318c22a86bf07d6 0x200670c800a8e1f 0xb8c2a0469d8d3a 0x1c3c34e89279566))) (q (q (w 0x130c2ee82d90346 0xfac6a6469d93da 0x30047388d47018e 0x34f42b88d6305b2) (w 0x63c2c8869d0bbe 0x1a7651683750682 0x130c387c5710051 0x1a742f185e1165e)) (q (w 0x1a76633883f031e 0x177a4f0c56f1a25 0x2c7c23089e11aae 0x1a7446bcca111ae) (w 0xb5c6ab469d831e 0x2d3475685de969b 0x314a5a6cbdf05ae 0x2f7c5a685e3165e)))) (q (q (q (w 0x23f434ec18f0d3a 0x13d4648858a965f 0x180c5c28bf6969b 0x25c436e86e30c8a) (w 0x107443d46ad8d5a 0x1d2c3ae87370ef6 0xfd423380410d5a 0x15042a382e307e2)) (q (w 0x26442ca86b3044e 0x16242798d3e8d67 0x2d8622b86bf07d6 0xc4c1fb80411a4d) (w 0x4240c0801b0fb6 0x1a740c78227026e 0x164c0098b2f12e2 0x1ccc43d8776970b))) (q (q (w 0x2c22d803f0082 0x34343ed85410b12 0x10545c285470e8e 0x2d3459786b316c2) (w 0x1f940d1819d0026 0x20fc4ff869d06ea 0x63c2ee84c305b2 0x1c84764877a88b7)) (q (w 0x116c2eec74b0e6e 0x2644597883f145a 0x1c3c2f0445b8566 0x63c26084c308b6) (w 0x1ace58e8bf688b7 0x19844228bed1bfd 0x7b45fb46b38d66 0x1b7437186450c06)))))) (q (q (q (q (q (w 0x6140798d4512e2 0x119c15586b3035e 0x382c2ee852d0a72 0x89c063846508be) (w 0xacc2b8859305b2 0x2cbc22d85e30bbe 0x28b40c78991107e 0x63e46b818e83db)) (q (w 0x1a740c78b7103d9 0x30244328bf4831f 0x2fd20f6c7330e8e 0x1ddc3a3845b91d2) (w 0x10f4412469d8e66 0x1cdc15a85dc8d67 0x1012474c74b11af 0x1b74422868b07fa))) (q (q (w 0x12c310869a87fb 0x135c1c18a7f0906 0x19440f283db0d4a 0x1bdc2ee890910f6) (w 0x1cdc3bd82b50842 0xf84223869d0e96 0x63c25e849d0bce 0x177660583f28097)) (q (w 0xdd416c87e517b1 0xa45ea8ba88c43 0x240f189e88ca3 0x1a743cf469b800e) (w 0x63c43dc5e70d3b 0x2cbe5fa8732963b 0x351437186030e8e 0x119c3cf81ed0d66)))) (q (q (q (w 0x202c7528ac908be 0x12c0c785e7163a 0x7b60128ec68097 0x391423284f31c99) (w 0x2c76260856f06ee 0x43a5a6c6b317e5 0x1f0c10583d915ba 0x10c327868b03ce)) (q (w 0x2c4415d82bd0dba 0x6fc06b890f0f92 0x2c031859b0526 0x1ccc3bb87950e3a) (w 0x331418188e30f1a 0xc342cb822719f2 0x38d421e8b4d198a 0x79e58e8028821f))) (q (q (w 0x43c58f8a8f03da 0x2fbc025818f0bce 0x7b617a8d62821f 0x166c15dc29314c9) (w 0x2c7c54781e6857b 0x1e5415e871c83cf 0x10e449442bd8e66 0x79c3c5810f097a)) (q (w 0x43c25e84391b36 0x1e7c025818f0bce 0x1792025c18f0bce 0x2b7c64f410f85aa) (w 0x2fbc63f8bf2831f 0x25f4005404b8096 0x2d1c40241e797fa 0x764278821f1936))))) (q (q (q (q (w 0x32923c5c2cf12be 0x79c5ff4929823a 0x25f60ae8d2283cf 0x385a56ec1db19d9) (w 0x2a56fc2ab12fa 0x2b7c70186bd0132 0x179c2a889290372 0x12c56e8c790b26)) (q (w 0x1af616a8c728133 0xa409289c51b61 0x130c2c985db0bae 0x1e2c00980990982) (w 0x176c51940998096 0x2d1c69285931c72 0x336c22e8a870f9a 0x264559859707d2))) (q (q (w 0x37dc33d40998096 0x1e2e58c83f1198a 0x2f6c23086bd0051 0xb3c0ec878b0b1e) (w 0x34c23c5c24d0096 0x9c0ae81b90aa2 0x359a0aec007062a 0x1304261802905aa)) (q (w 0x2a040ee803302ba 0xfc41fa8cc5090a 0x12c56e81071632 0x77666385e282bb) (w 0x314c02586bd17b6 0x5742c78bdb0d7a 0x934127804b0f16 0x1e2e5bf800a82bb)))) (w 0x257c2778b7d090a 0x2716559804b15ba 0x358c2778af70b15 0xa3383da)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,445897599628140562),(6,139650057699387),(7,102770059122647514674012200),(10,136904634491092),(15,1715941285204574270),(16,222656339492894),(22,12617996333166656397331),(34,11363757330148387864605),(36,9187320822454331687062),(37,1148554809613967573),(44,1144051209248342203),(47,11437553313642615029791),(48,12618144951954360123423),(61,153937332576278),(62,25233924149),(63,767592345487607844760214749240),(76,5172631013800981162730972014641335),(81,841895944026646574139248672797),(83,210015244214303),(94,69293757475227655951596053707677515797),(96,103366625961301253300936735),(110,127243058301481241373081635),(111,1148544913740783811),(120,1135007170179334207),(135,1148548761762848943),(136,8523413695980014960835),(149,126456052408487),(159,8670969634170376511647),(163,52178243294709244542988366859307597850),(164,75264155689208047080120488),(165,8781713157803979694253),(172,589330793994077818007768629410),(174,631424684301877582790286319799),(177,114859537981652103437107245),(178,175925618909221),(179,1369127825113989160),(180,175929175769133),(181,12617969311018801217591),(184,1450155),(186,8634080632029593223327),(196,1441184869865873447),(197,136903896236219),(199,69521204585164603517345928),(201,12618536833292132089926),(202,11437481256048577101871),(204,983027153281856454814268317747),(205,127008761061551),(212,9371999958766018216134),(214,77077544414130236149710994),(217,11807285334449940955176),(221,38884523528448632045054639130302382226),(231,102766516906484829317120054),(238,9445881505703886512302),(243,4685786330017304990491481010847890),(246,999919527222894789),(254,136902620946615),(261,11437233557519181594646),(262,8539483772414766191041708695150614),(267,139654890201304),(278,11437526295343385714710),(282,819754099503210553),(283,8781690577125961613367),(284,7896161328935352991836),(287,1135009372759720028),(288,98967321780281),(291,12617996334815991488534),(299,74960116246199239473119380),(304,11584929110047978872858),(324,37781219529469069218955284),(326,7379535397979081580616),(332,119860995530845),(334,112162871140533),(339,1153060608600146101),(341,138551150198964),(342,14228742341),(343,76170148892979588765204635),(347,4464503911994601439263),(349,4612235508163153403924),(350,8633895980592687448084),(354,7748648061243099940566988172492855),(355,36876702051712625482858546),(356,1751970081485447198),(365,139650796044470),(366,1121514519010992287),(369,8781717661403473027242),(375,1459212463790161989),(389,1148547113099509926),(394,8634076146023695663258),(395,11437819095290332250150),(397,12617996333166656823363),(400,1720444883825385559),(402,520008287764393781762728152431220899774530),(409,9408807858725817925782),(417,8539877404404399314884249531334711),(436,1486237360290619461),(442,113812272791734),(448,1004422027338637506),(449,193520355442765),(451,1712331),(463,1035948325181489338),(464,106397868765997448234106952),(466,14130755453497628876853),(467,218259165700130),(469,12618072894360322195535),(470,1135029166586626257),(471,972891332455989384),(482,12987070829527898366025),(489,103915929641106),(494,15906611389),(495,1121517267924459716),(509,102762089260012943998222359),(510,115153652702543886009425958),(514,12617996333166656798775),(532,206716306890808),(535,116561655308377),(536,138553297895597),(553,470971068452286386016636526280717447315474),(557,68725315690551),(560,1153061707037761695),(568,102762052371028396944760900),(572,1540300897388240918),(574,9445872475962764271764),(575,1144050659156279385),(582,4686036005155095937084),(585,138553297944788),(587,139654017663206),(601,14093884496544365502543),(603,124826276897692723404488783),(612,139652943790294),(614,15168086179),(617,4464539958933763620920),(618,115465402853049206768861263),(622,572025878327287864),(626,26374594578),(651,128658296864874),(654,109963646402618),(657,6368978706467923512339789586587698),(680,16913375466),(681,1071985916682657955),(685,9371999949412451016790),(689,1153058408167538888),(694,1058472921193111721),(699,112161730027669),(700,968378385838825619),(707,1945622115810689074),(731,1039925854765757070662756565084),(732,14130620340011585413140),(750,8117553799512148492474),(759,213860850753570),(760,12544200349672429731893),(761,216058464321554),(762,140754468577483),(763,218257487577106),(764,220457182003228),(765,224855362748446),(766,187473041522776),(767,8120942684),(768,3514709),(769,3547457),(770,188572553150552),(771,120960977592474),(772,213310356422684),(773,216059135492124),(774,217708402933788),(775,220457316237342),(776,222656205258780),(777,130869835760325128897200163),(778,213860246470686),(779,27203708840586732533669906),(780,217708537167902),(781,1860053722890649650),(782,1896082519909613618),(783,1040449724778659998),(784,57733070904156361382412424),(785,2547993),(787,3449113),(788,3514649),(789,3547417),(790,990912328974459027),(793,1544801748974714930),(794,117661167321174),(797,3219755),(800,1441220604396527672),(801,3416373),(802,3449141),(803,68725181423666),(804,42373990440961600873140891203558342830),(805,8671010166567828152483),(807,3449143),(808,8818471509922816442504),(809,3547447),(810,3383611),(811,3416379),(813,563009331009085466),(814,175925887369257),(819,1053968769662468258),(820,3383643),(821,2711877),(822,3252551),(823,312067686534668462601639141097926399679426297329844251),(824,210560637960248),(827,118487717253450498388361288),(829,9298158932676165722259),(831,423388948346871861),(832,3449173),(833,238048428646453),(834,945862966101698942509477904478),(835,128656686538949),(837,3449175),(838,3137883),(840,3416411),(841,1878068121400131634),(843,1071985919098699949),(845,1058453127299514548),(846,138552827920566),(850,3514721),(851,169328750534697),(853,3449189),(854,460568707380344803758585610260),(855,3416427),(856,3481963),(857,1121513418693976233),(860,1040455771958567078),(861,6789217068525479542932),(862,1153061707843035311),(863,71939757254721205549359317),(864,25233924152),(865,11807037705198301052987),(866,76170997645892054930809036),(869,264948790558036187702056411191),(870,1117010367412379700),(873,990912328102289565),(874,16644751449),(876,37783433413506081285963832),(877,9298230999067840258243),(882,38388006855147505353998356),(883,119859250700411),(886,38387453542908282603651134),(890,1376377),(891,170430141259831),(892,9408681751889541669027),(893,15436677192),(895,1139531116745236628),(896,15436415097),(897,1121499123834806441),(901,139651399876734),(903,1148549312391266462),(925,116560447045689),(935,14228717657),(941,136354878521464),(947,8523332624589249872040),(965,8117553791814291906722),(972,126946509272449804040339509),(973,138552223965364),(980,136353804877913),(981,117661972242521),(982,1884281),(983,2031846),(984,100067638714425),(985,136353804779609),(986,1040440377856123049),(987,8523413693780588945577),(988,127008828309650),(989,209465085984823),(990,1071986469458452675),(991,855786745685713044),(992,215509513912350),(993,31133049908326391303356434),(994,15503679651),(995,1121523315708190921),(996,1711436586065690677),(997,1720444884026351671),(998,1148538865957069002),(999,1148547112361484495),(1000,139104127639708),(1001,1148557009912447166),(1002,140204377497775),(1003,1148557009912447198),(1004,3383607),(1005,1062978719374139562),(1006,2878034374362090684444),(1007,8781708649255677542556),(1008,1139541013624758459),(1009,139103053766828),(1010,113262516822174),(1011,15772475570),(1012,3468402264857574301749),(1013,93695551328666912121307177),(1014,4686022494353596235814),(1015,999920078253678739),(1016,66499000599488435621978266),(1017,8154316667325106069658),(1018,1148548761293119647),(1019,6896484786313605472444369515225170),(1020,31133049939862585220587543),(1021,9334908288042316177562),(1022,76170997623371307947630762),(1023,64079857656643871738970258),(1024,8117526766917992751266),(1025,1630371791967707210),(1026,70729171052474814881349786),(1027,131404995608734),(1028,1148549312122773662),(1029,1121518367436087446),(1030,11363757331797856657444),(1031,1121523315238314134),(1032,1121496924677259414),(1033,968391031363518614),(1034,314473646274547786197221392422),(1035,3137879),(1036,1040449725718405270),(1037,1396185709312139314),(1038,1711470121371525180),(1039,1148538315932745878),(1040,3383679),(1041,3137913),(1042,136903694655657),(1043,3416405),(1044,15168086163),(1045,1866199586675567109017255218135060),(1046,824258248953872534),(1047,210564597612600),(1048,228706539470904),(1049,544757999817130445397331189810),(1050,127008760971375),(1051,986406529182982294),(1052,8438017250200515007395096481423410),(1053,210015244476478),(1054,140754200223945),(1055,140754200223957),(1056,136903694672053),(1057,136903627808952),(1058,3416445),(1059,3121529),(1060,1058466323385409690),(1061,1391679361644118066),(1062,208915598639163),(1063,1121500773102297238),(1064,140754199961781),(1065,1139515171880214682),(1066,1860056473280430142),(1067,9150639029325103300719),(1068,70729318639943150436868250),(1069,136903493492920),(1070,855787295844245658),(1071,207262103076920),(1072,628931273101677823104461815962),(1073,3449209),(1074,2629943),(1075,1121514519010910377),(1076,3383639),(1077,11843079942089057124372),(1078,1153058408301519029),(1079,1585335794620129368),(1080,3137889),(1081,1040432131384615062),(1082,1071983720075550921),(1083,1153061707843354831),(1084,1153061707843297487),(1085,9482775008695249486006),(1086,1148521271623344282),(1087,1071983720075288745),(1088,572025877857525813),(1089,1391681012522254396),(1090,136903694672041),(1091,1144019321196175518),(1092,1720444884832018511),(1093,986392784549527699),(1094,127006949130407),(1095,1035941177416278213),(1096,8043739782374401204373),(1097,8191340768109130113186),(1098,71939794188723605458084010),(1099,11585118262331840045082),(1100,14130629347210840129606),(1101,1585317652275585055),(1102,1720444884831944759),(1103,1720444884831887415),(1104,4686036004055584063548),(1105,38388007008282538612064318),(1106,13909268418326325510214),(1107,130857656180934),(1108,130857387704359),(1109,1720444882482847799),(1110,11437733460926311882802),(1111,1071983720074371111),(1112,209461126332472),(1113,129208119943349),(1114,210015244476471),(1115,206716306915381),(1116,118761551593629),(1117,8781690634857973399710),(1118,126457260343398),(1119,15436677288),(1120,1638568),(1121,9372067505057135509588),(1122,10330847766005238112297),(1123,5152311451789907329214400867582106),(1124,1071983720075223203),(1125,8523224525002375504008),(1126,100067571908759),(1127,1387155418501259314),(1128,1711436586065559605),(1129,208915598762076),(1130,42706621968369845023650999375186198690),(1131,76170222679954784024231995),(1132,8523251546600273944726),(1133,175925820317749),(1134,1396149973036736534),(1135,12080996517),(1136,4685796234444793402222001492607122),(1137,15705358435),(1138,208915598762044),(1139,11437247068867953836054),(1140,9298122885736667971708),(1141,1396148323836420118),(1142,140204713124024),(1143,71032361864182091096711346),(1144,38388007003778937642475576),(1145,8634076146023695605907),(1146,25233924184),(1147,127006882062499),(1148,1071983718196240547),(1149,12544200349672563974164),(1150,140754199945385),(1151,9187302805307043135638),(1152,92367500042293),(1153,12544200349672563974212),(1154,1531274456948449353),(1155,11946778787),(1156,3468384250458863525943),(1157,3088727),(1158,3468402265407464554551),(1159,37781219511454120953659414),(1160,139654889168955),(1161,25233924181),(1162,1071986469458731210),(1163,14130620340011451170884),(1164,3137847),(1165,38387896201687616417316902),(1166,193520355475541),(1167,136903627710648),(1168,72241988714110318246510746),(1169,128658296758419),(1170,959370086870974611),(1171,1071985917353828522),(1172,8523224525002241286280),(1173,4612235509265148346428),(1174,4612235509265148346421),(1175,1715941285204705374),(1176,4686036005156035477596),(1177,11364014037526372589588),(1178,562996686826692661),(1179,14056689230934203318308),(1180,309521885453314471244692078612),(1181,12617996334815991488567),(1182,1144045712696787135),(1183,210562785706072),(1184,69827243466807),(1185,210015244632123),(1186,1071983720075174051),(1187,8338766090915047293074),(1188,855787295843999891),(1189,837767947586076827),(1190,71032767728592055201939643),(1191,6936818042713255731354),(1192,7859159753297432559763),(1193,4686036004052966744086),(1194,1040453574143418569),(1195,37783433282876401110130710),(1196,14094366441082954178654),(1197,140204713124056),(1198,1544804499364626526),(1199,15168135351),(1200,1711437685778645084),(1201,11363464597822077575204),(1202,1148556460089524446),(1203,302086991736597595949030228018),(1204,1711437685778645045),(1205,117661166788694),(1206,1153061706769293471),(1207,1121517267924459668),(1208,102266796671027),(1209,126458065911892),(1210,1153061708312830127),(1211,1396148323836420134),(1212,1396172513293557801),(1213,1053944575775555645),(1214,39216972425023949205077171292744253602),(1215,1040455772361220254),(1216,1144036913717919918),(1217,112712626946228),(1218,139103053717676),(1219,1076488965346123938),(1220,14093884496542821761055),(1221,126951526295938898330198060),(1222,9445872488058130366619),(1223,1153060607727730907),(1224,9445872513348911407290),(1225,15906717853),(1226,1040435979809480854),(1227,11585127268431583174682),(1228,8523251547150365376681),(1229,981901272838471763),(1230,1148548761561784510),(1231,8191327264457543295155),(1232,1058450378654703779),(1233,10330996435371281530902),(1234,1071983720075436227),(1235,193528878317656),(1236,208915598770267),(1237,855787295844130979),(1238,206716306907189),(1239,12617996333166656675891),(1240,1071985919434350793),(1241,1540282755446382647),(1242,3121495),(1243,28413003779752412666306598),(1244,963886874127425559),(1245,12618144953603694714950),(1246,1720444884831682591),(1247,1067481769782395051),(1248,9335110951675620638893),(1249,1004406083547447455),(1250,631424683748448231834477093047),(1251,76473229046734922362298530),(1252,1396163717401862197),(1253,1071985919434211494),(1254,1062978720179642575),(1255,69823804839829100253487270),(1256,9187519004478375608489),(1257,175926021685301),(1258,9187518984687434784937),(1259,1724912746170343477),(1260,981884780365406231),(1261,12215189561),(1262,103366442524835),(1263,130857387475139),(1264,1148549312391143611),(1265,12654718666383810674710),(1266,304561662667983292341269348374),(1267,122609909031058),(1268,15772180658),(1269,139650460000379),(1270,15772065955),(1271,139652943757487),(1272,1144045712428490966),(1273,1720444882952609847),(1274,15704498285),(1275,14094150241908870299742),(1276,1004404981955256466),(1277,1144042956669296749),(1278,210015244501051),(1279,122609909285015),(1280,1017936125225369795),(1281,1711496513744511068),(1282,71939757146614470708412578),(1283,8670987650768714547362),(1284,77077544360078247078420638),(1285,1053942376752324662),(1286,11806479189566885912624),(1287,9187406390848056967318),(1288,1004421478052601992),(1289,1148540514956066990),(1290,140202699579566),(1291,11437260581316170539046),(1292,139652608213087),(1293,119861129764959),(1294,1720475121737252923),(1295,119859250716795),(1296,102265856663610),(1297,981902380738797652),(1298,981902378591313972),(1299,1531272257522516045),(1300,1544782505105088565),(1301,1148549309102055482),(1302,140754200207561),(1303,238048428654645),(1304,4686022485557973049397),(1305,69823657423511844659077303),(1306,1540370724900470966),(1307,8523413693230766112934),(1308,1873567272162672734),(1309,11437553315291949621270),(1310,3137857),(1311,4686022481709682360373),(1312,117661972889689),(1313,995415378645057725),(1314,76775312959224383389999305),(1315,12986931216290182438985),(1316,11363460092572981411860),(1317,1121514519010205719),(1318,1531274456545771573),(1319,572017629775437850),(1320,128657827389637),(1321,1153060608599883932),(1322,274849892430181496961257136146),(1323,175926021677109),(1324,175930383753269),(1325,210565000028213),(1326,2629947),(1327,12618117933655130808342),(1328,2287666511907509387284),(1329,990909029164490907),(1330,37783433282875301598502932),(1331,1531274456680013844),(1332,75263712913305982071062686),(1333,69823546725023656029962390),(1334,13020618931),(1335,1144016572148334655),(1336,127007016214695),(1337,102266125508775),(1338,1040453574143320214),(1339,38387896242237607397441615),(1340,11363577188362517651492),(1341,209463274078296),(1342,990910129817329860),(1343,1585318751786737685),(1344,12080865429),(1345,8781690634857772146863),(1346,1071983720075288751),(1347,120960977551519),(1348,990912328102215829),(1349,138549740404857),(1350,130857387614403),(1351,15772115107),(1352,15772082339),(1353,93696436884974090198638642),(1354,1144036915529965726),(1355,2031784),(1356,15168102547),(1357,1040449724778561682),(1358,75263823616291722141278388),(1359,9187469458837173862555),(1360,14630772831),(1361,972889683188547720),(1362,1896082520245157938),(1363,1711436583984914485),(1364,12617996333166656921670),(1365,14228103261),(1366,7728132914072706542556942686412850),(1367,990909029164679323),(1368,7822266266799079506069),(1369,13624737989),(1370,1396149973036736550),(1371,1067457028019355804),(1372,302086991662810618554680377394),(1373,115154685747236362636640330),(1374,936859236700815528),(1375,69521462848593782441025686),(1376,990910129817362633),(1377,1387141674337476627),(1378,9187518980837935972488),(1379,11437233557518980341782),(1380,12215083159),(1381,1148544913002586302),(1382,1121500773102297254),(1383,1878068120326152227),(1384,1148521271623344298),(1385,75263528319747961593839765),(1386,117579473290159948114051094),(1387,71637488735172821102379162),(1388,855786745484386458),(1389,8154447285458933547180),(1390,15503646883),(1392,990912328102273181),(1393,1531273906789957685),(1394,186923084324917),(1395,1121526613773295805),(1396,1121499123700572329),(1397,9445872493556225515707),(1398,1400686560898859058),(1399,139101912670389),(1400,860289795624386715),(1401,37783433413498932715552824),(1402,119860593516741),(1404,1004406083547381919),(1405,1711437685778513973),(1406,11437553313642615029798),(1407,37783433413497285192908853),(1408,1896049531674861590),(1409,1387139475112869933),(1410,549710061984640715279513632914),(1411,103366625961301253300871199),(1412,1693419986183954488),(1413,7748737179928536990979777603788882),(1414,1139531116543770772),(1415,1711489362825265212),(1416,309521886043610281603397730324),(1417,76775276011683142622937256),(1418,15790894868886461235250),(1419,9482765993799748903091),(1420,1139531116745236676),(1421,579413671530262612657850040474),(1422,77077691956552683652341922),(1423,1148547112294113455),(1424,1144045709810909342),(1425,8670825501388973662362),(1426,1071983718196175017),(1427,1711436583985127484),(1428,72238003757985846293921854),(1429,69520023853916902279889046),(1430,12819243180),(1431,175934075281467),(1432,1062978719441445059),(1433,1540281106246066198),(1434,828762948696719423),(1435,1720444882751512638),(1436,186925366026293),(1437,12618144953603694714902),(1438,124830224987382533820768318),(1439,9408807852129016660127),(1440,130306356609221),(1441,1540287703517159497),(1442,8523364153085176234130),(1443,14362566807),(1444,1153061708111863998),(1445,10330573045877071863828),(1447,75262569062031781549850772),(1448,66801195160903945496641682),(1449,851282594758877330),(1450,66526292459580),(1451,12685025454),(1452,139650191056955),(1453,1720444884026613847),(1454,130305551278274),(1455,995399983804268701),(1457,93699573250315130465869846),(1458,15385134056557192298533),(1459,136901614280841),(1460,106665178718370),(1461,13020651699),(1462,918837140670292132),(1463,1139515171880214698),(1464,140754199961769),(1465,837769594638147638),(1466,15167840403),(1467,1040455772562514078),(1468,67405510469732123230240915),(1469,130307363242181),(1470,124808261599429),(1471,990912328102273171),(1472,76774833298840820796080278),(1473,9408668240539964170376),(1475,986391685037899923),(1477,1035952722691031239),(1478,7822248249102035091607),(1479,1058467972988494019),(1480,14020507397294648148076),(1481,64080005230596461146898578),(1482,208915598770235),(1483,7748727257969705503761091743334431),(1484,103367843513966311968006217),(1485,11363464596172743024660),(1486,11363757330148522106900),(1487,1544804499364438071),(1488,115461049885351560631763038),(1489,6789212563826609037448),(1490,4686036004055114489926),(1491,77682671366174216857993366),(1493,107214464581781),(1494,14056671215985937924118),(1495,1148520721598857277),(1496,229256563875932),(1497,999920078253383827),(1498,855785096552456355),(1499,8781713157805590405283),(1500,1139540462862295221),(1501,11476992165),(1502,1540297599121809430),(1503,819753550150434983),(1504,1396185707164639270),(1505,9187478468785342161043),(1506,1711436585125765173),(1507,1387155418501275701),(1509,1720444885033214007),(1510,11437553313642615029782),(1511,98966986522773),(1512,1148520721666203814),(1513,12617969311018801291334),(1515,69823804871354847736512678),(1517,1153061707843330255),(1519,1153061708111470767),(1520,1153061708111732943),(1521,616563659809352239834249511062),(1522,1135011022027194517),(1523,8375821728992365928630),(1524,423388948212629557),(1525,1135029166586626245),(1527,1884360),(1528,1376359),(1529,1884328),(1530,175930249535543),(1531,11806753976772442693684),(1532,7896062248644240621723),(1533,102265051635863),(1535,8191340768108593004690),(1537,37783433354953788840624178),(1538,37783433354953788505104434),(1539,1396148323769294870),(1541,990912328102264981),(1542,309521886043781438182393339959),(1543,8228076619823156813974),(1544,571994493996662073095202496662),(1545,1148544913472184495),(1546,140201558532279),(1547,120960977461407),(1548,9371999958213174616116),(1549,999917329072120009),(1550,1135037410910306460),(1551,14020097521898660520021),(1552,127008761307339),(1554,1148544913472209071),(1555,968378385771577491),(1556,119860459299015),(1557,9187320822455136936083),(1558,76473265944734366996922555),(1559,71335294344902343740719266),(1560,17047715963),(1561,139654889947259),(1562,93701122929993593387991102),(1563,9187302806956243468435),(1564,1076460377775333538),(1565,8523287581994631192744),(1566,100066162565269),(1567,999919527357005975),(1568,77077839544019371282784442),(1569,9335124487216131555484),(1570,208915598762069),(1571,1135028614817333420),(1572,1135028614817333413),(1573,122608902652055),(1574,17046167607),(1575,130306423758996),(1576,633902376736029476273035395222),(1578,140202699612334),(1579,8744603467186022228116),(1580,130857387475107),(1581,127008828047506),(1582,15504007314),(1583,169328817643539),(1584,103915929772194),(1585,121510733455532),(1586,1148544912465666214),(1588,76472601789873624123146395),(1589,1139532216055341243),(1590,264946674347497482404600463388),(1591,139101912670395),(1592,539799590273130441112164728978),(1593,1153061707843092655),(1594,1121499673456353443),(1595,562999985361608760),(1596,1148544913472151727),(1597,1153060608667197621),(1598,119859250684011),(1599,1121513418693992617),(1600,1121518367436087494),(1601,136901614297225),(1602,1891580567133552693),(1603,8670969634171584471212),(1604,8523224525002509721750),(1605,1144052860528795817),(1606,106664776065170),(1607,13020602547),(1608,806241101665296520),(1609,1148548761762881719),(1610,9408807860375689478291),(1611,1148549312122831006),(1613,9408879910273146044591),(1614,229256563884123),(1615,972890782700191880),(1617,1148547112495603902),(1618,828758000290545800),(1619,121510263169170),(1620,828761849185075261),(1621,1040435979809628329),(1622,77077839584549566758051999),(1623,999917328065290387),(1624,3468402265407330336788),(1625,1040456322922242199),(1626,8523418197381021769911),(1627,9408879931715770310831),(1628,69823804938916539466498194),(1629,1441220604396503093),(1630,1071983718196101266),(1631,8523301092793580413097),(1632,9408915964910835785879),(1633,423388398456815669),(1634,972894630655197330),(1635,1148531167496429742),(1636,7010587004609718722710),(1637,9408879927317589729454),(1638,7822356347589263671432),(1639,860287595661549730),(1640,1071983719337238694),(1641,999917328065093779),(1642,98967321255991),(1643,1148547113099706558),(1644,1540297599121809478),(1645,1053963273782206618),(1646,9187464955237546303636),(1647,842270998262964375),(1648,102816350953621),(1649,846779546229661850),(1650,14363033689),(1651,1144050659156230239),(1652,139654890078331),(1653,1022421581300023446),(1654,15503605923),(1655,17047404639),(1656,113262516986039),(1657,1144052858179518559),(1658,9187325324955051434148),(1659,113949892385623054010007612),(1660,16913350765),(1661,963886880972759098),(1662,1053968770869780564),(1663,14361993299),(1664,14363033683),(1665,116560716267582),(1666,70729097265500169176367258),(1667,102265185853589),(1668,139650460450984),(1669,11474712583442113970270),(1671,1720492713923526718),(1672,1148531167496462510),(1673,140201558532283),(1674,8523364145387386757278),(1675,37783433413506081285931061),(1676,1711496509650845756),(1677,138554170097787),(1678,139653681725563),(1679,136351657132089),(1680,16913375389),(1682,963883583378350277),(1684,1121496924677275796),(1685,8191345281054807646370),(1686,1139539363350675613),(1687,11585104751532957933594),(1689,127008761438415),(1690,9408879919618457878674),(1691,918837140468826260),(1692,995400533492850834),(1693,1053962722549948575),(1694,8670969634170376544442),(1695,7158138430403755819156),(1696,824258248953856148),(1697,995395035397914781),(1698,1711470125062791260),(1699,129207784456373),(1701,1148538315999994054),(1702,1058470717337813140),(1703,66195846807381092649484442),(1704,15168192699),(1705,1071983720075428015),(1706,8707921672961711890605),(1708,8707723493685574607012),(1709,128658296529007),(1710,1720475121737482334),(1711,128656485163167),(1712,115461049885353759655018590),(1713,999919527222878402),(1714,136353669906521),(1716,122608030015637),(1717,115461049813296165617090666),(1718,1062978718233108643),(1719,106663500767381),(1720,7969961822627082551445),(1721,11585118260682169860122),(1722,837769594772381754),(1723,131407344656581),(1724,6936804533563976687785),(1725,138553901154425),(1726,7896161326732638060603),(1727,139654017630367),(1728,1720477324451766366),(1729,1062978719843958959),(1730,77077544382596244342857886),(1731,954863182198333499),(1732,12214329403),(1733,1135024768069378134),(1734,846777347407683748),(1735,963872583362273338),(1736,1035930177400258623),(1737,1135023666812919866),(1738,106663500800151),(1739,102266662355071),(1740,1035950523265114306),(1742,102266662002749),(1743,14020363264514386247772),(1744,572025879535517755),(1745,8117553791813754970268),(1746,1135033556780425301),(1747,16912195669),(1748,113811936993429),(1749,8634062631925674623125),(1750,126458200129607),(1751,569511057762752311693304676501),(1752,8523251547150365376687),(1753,7896062248094149165211),(1754,14020660531782445645949),(1755,1058450378587398298),(1756,75263048758444140826796198),(1757,4686036005156035461182),(1758,17047142463),(1761,1053942376886517823),(1762,14094366441079263150174),(1763,71335294344902343807885467),(1764,115461049669148541612539998),(1765,1144050657008746559),(1766,14094456486683531493470),(1767,114857324863320493289979996),(1768,138554169589859),(1769,115461049669148541612515422),(1770,963886880704323638),(1771,954863184950042678),(1772,15168135349),(1773,1144045712696926382),(1774,122610245099694),(1776,15168102581),(1777,1040455772025512107),(1779,9335038906726570426523),(1780,1116991672023973949),(1781,14020579464784290562140),(1782,8191340770308690239662),(1783,1153060607593242805),(1784,130304208838818),(1785,579423041849062757504434585747),(1786,9408830389920308936850),(1787,67405768890801585246396594),(1788,9150575970139999109316),(1789,8117526766917053022354),(1790,66196547819680842139271314),(1792,8191345281054673428652),(1794,4827755765672994872631162500858019),(1796,9371999958214516793416),(1797,999919528095088794),(1798,986405430275440794),(1799,9187406393047214530718),(1800,11585118262331840045098),(1801,999920078253432979),(1802,124257834541218),(1803,8191340774156578226348),(1804,990909029164687507),(1805,71032472495102539003814066),(1806,1139540462862434485),(1807,1071985918628880557),(1808,106397868761491648912392264),(1809,1058459174680486046),(1810,127008761307302),(1813,14094150240809358442548),(1814,11585253403306211369013),(1815,9335110958272690364570),(1818,128658297020563),(1819,116559172567189),(1820,1040455772562571422),(1821,8634067138824910356628),(1822,7010609527555859275949),(1823,15237492543925791449141),(1824,8191345281054606319778),(1825,846779545692692634),(1826,589330491430671611160809824443),(1827,9335110967619613073595),(1829,1058466322579734674),(1830,986394983572717723),(1832,1062978719844016332),(1833,8634067138825112166580),(1834,9445872506752915439803),(1836,8117553797862142804154),(1837,1153060607526346933),(1838,1058453127232397461),(1840,4685914395319967637559),(1841,693317152056286586710121709588),(1842,693322592222474862437012537364),(1843,1053955576194228371),(1844,544757999817130445397331206197),(1845,126038412856151823899967547),(1846,67405768890801585246396563),(1847,67103500542409780936261790),(1848,67103500542409780936302778),(1850,631425590553520425547173478559),(1851,1067475172176011466),(1852,8377259152773293323388272207937634),(1853,77077655112609079869554862),(1854,1711470121371779164),(1855,8781708649257691111597),(1857,131407344877727),(1859,12080095291),(1860,846777347407716521),(1861,77682818958157147962515625),(1863,127008761045163),(1864,693311106394170835538895372308),(1865,1053942376483864633),(1866,1261124455976599574),(1867,76472749431399451878441118),(1870,1076488967493869762),(1871,46733204054069),(1873,999920078253842627),(1875,107214598815895),(1876,9187537021075908370600),(1879,58639691468378040452792471),(1880,138554371711148),(1881,9408911456362869244086),(1882,1144030866068390068),(1885,72241951798120116749811859),(1886,4686022481709682352181),(1887,14228349077),(1888,9445854479708478570680),(1889,1884259),(1890,11806817027163534458939),(1893,136903762043048),(1894,139652205330612),(1895,302086991736597595949030137911),(1897,130307833028780),(1898,36875853451942888418500658),(1901,563001636642553915),(1902,138554371711188),(1903,77078319217912082685616315),(1904,8781708649257691013290),(1905,71032583243129772234465454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458785 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2df462a85751505 0xa42c786bc95bf 0x349456f84850bba 0x271451984c10986) (w 0x264025815d1566 0x179c36d8e588133 0x281434b8bdf18c6 0x2a644af800b06f2)) (q (w 0x26427685690fce 0x2c1204cc04b15ba 0x13bc0d682d3012a 0xfac01f415d8016) (w 0x25c73a80770fde 0x23820d6c00703c2 0x57427780df0912 0x329408b81ad0016))) (q (q (w 0x12c60985930bce 0x26400985971182 0x143c277838082bb 0xa408d850b035b) (w 0x23042cb85930bae 0x57402584c10986 0xe06277858a82bb 0x3aca34bc4ef0675)) (q (w 0xcec28449c58ae6 0x28ce17d89de940b 0x1794063831508ca 0x26443d859295bf) (w 0x5cc13d415d82ba 0x2bde0e98d370536 0x31524bac9750051 0x12c2c789750aea)))) (q (q (q (w 0x3152582c4c30982 0x94c0f8829b19c6 0x33142ed8e6c969b 0xfd45a682510b22) (w 0x2c141f8845718c6 0xa2582c15d0132 0x163c5ed8b4d88c2 0x2d860258c1302ba)) (q (w 0x10744e486231cc9 0x1cdc3bd875d0e42 0x331433d82b3057a 0x89c04c88c104a2) (w 0x1042338b1902ba 0x2c145b083f107ea 0x69c0d68b76883b 0x177c2f084c305b2))) (q (q (w 0x264434e41ad97b6 0x10740ae80990b1e 0xa419d8b248c47 0x164466285d7000e) (w 0x130426188c104a2 0x19ee311815d0096 0x1d762c58ced18b5 0x7c60f889c980a2)) (q (w 0x331454080070629 0x12c33d89c503e2 0xfd420e815d0132 0x325c4ba41f18c46) (w 0x12145be8e38883b 0x2dfc62d8e388c47 0x130c33dcd250c46 0x12c3e28ab30982))))) (q (q (q (q (w 0x37c6f6497583e2 0x304c6b18b0589de 0x7c4559804b12ea 0xa42ba81ac92eb) (w 0x349431185dd0b1e 0x26402584c10986 0x5740f889751566 0x30ec12881e2835b)) (q (w 0x1c00484ef0b16 0x12c0d681ed1ac6 0x25d40f8815d0132 0x2c62a8ee282bb) (w 0x2a3c58f81e1163a 0x7b602581ad8fce 0xfdc60580371c95 0x130426186bf1412))) (q (q (w 0x12c3f3856909da 0x28120f8c15d03da 0x13b466b89c51a7a 0xb8c29f46238ad2) (w 0x7c40148d251bc6 0x7b431184c10986 0x2640ae84ed0ad2 0x23cc00540998096)) (q (w 0xce43e281ed02bb 0x12c25e8c81066e 0xc5400c8bfa83e3 0x2dda171cc3f06fa) (w 0xb8c2768cd705ba 0x320419c833703e2 0x12c04c84bd1016 0x37dc66d83f08133)))) (q (q (q (w 0xa469a81e1012e 0x164426084c30bb6 0x12c3e28099087a 0xcac1aa41f183da) (w 0xfc4242800b0796 0x188c186800a8c47 0xfa4bac8f30c47 0x25c03b835b07de)) (q (w 0x1624720800b0262 0x22ec64989df024e 0x942b9832f18ca 0x7b40f88c1312ea) (w 0x10f4025885b0f8a 0x1ab447441ed8132 0xf2c1af8b671906 0xfd423384850082))) (q (q (w 0x7c6113843d07e2 0x142c414811b04a5 0x16245bc435b8052 0x8fa1adc85b06b6) (w 0x119c1ad8c7f1082 0x7c46d583f308ae 0xd6e21e885b19f2 0x33b4356c0e90a15)) (q (w 0xc341ad800b09e2 0x130426185d703e2 0x179c67c81ed10b6 0x264025843d0b22) (w 0x2fdc14982ea86b7 0x23a46a286e30c06 0x7541558185035e 0x33b40768add01c6)))))) (q (q (q (q (q (w 0x119c2a882270c46 0x7c46d583f318c6 0x38e21e885b19f2 0x24c0148c790d39) (w 0x7c4186831501c6 0x179c67c81ed10b6 0x264025843d0b22 0x84c2f240e386b6)) (q (w 0x38c2b989c518ca 0x12c04c885b06b6 0x84434e40e383da 0x13b42b487e70a16) (w 0x179c42d81ed01c6 0x26421e804b0b22 0x38c25e895481c7 0x1072025c04b0132))) (q (q (w 0x12c26084c30bda 0x38e2218b188133 0x1e8a04cc04b0132 0x2d320f6c7970a92) (w 0x25942b98c130bda 0x37d204cc0990096 0x2620f8cc2109e2 0x37a04cc04b01c6)) (q (w 0x1fbc0f840df89de 0x361433d40e388ba 0x26426084c314a2 0x358c5598b0483e3) (w 0x2640f882119826 0x7c624385ec8133 0xd6e1688e6d0015 0x44627781110051)))) (q (q (q (w 0x26220ec05115ed 0x20246a94099835a 0x130c2608e3918aa 0x15d4538850e835b) (w 0x6b4277833b18aa 0x1a5c28741ad8982 0x15d408d850b0887 0x19ee5ca8a208c47)) (q (w 0x1e7c68c880312f5 0x1a5e68d88450d5e 0x39ba45dc57512c9 0x117401380230d0e) (w 0x25d637b873691d3 0x37e24bdcaaf08bd 0x6b4025845d1566 0x177c02585ec940b))) (q (q (w 0xb644e286229413 0xa41da850e9443 0x179451082d5023a 0x29c60128ade9443) (w 0x281424381ad1411 0x3a4c3588802955f 0x1b24501858d0dbe 0x11941b086970f3e)) (q (w 0x17b42f180c705ae 0x15d4014804b0f3a 0x6b455785590ae6 0x121c04c84670f66) (w 0x178a502c04b140a 0x12c0f84aaf8bda 0x39c4582c5690bbe 0x2c7669e8d6319ae))))) (q (q (q (q (w 0x281404c81ad19ae 0xa424380e28133 0x304c02587f512ca 0x2546c240e3897a) (w 0x32e20d6c45f11c2 0x23862b981111012 0x121c47085ed08c1 0x15cc4798c5d035a)) (q (w 0x12c609821101c6 0x23a2071c099097a 0x12c01488bb090e 0x28220d6c4bd14e2) (w 0x6b406f8d631d2e 0x38c04c84bd14e2 0x162c0ea8e16835b 0xcdc0058e9d0036))) (q (q (w 0x18b40628c5d106e 0x117422f8ab31cde 0x6b40718099097a 0x26425e8aae81c7) (w 0x84607184870096 0xc5441b80091535 0x84406380cb1d76 0x15d407184850052)) (q (w 0x26425e81ad0ae6 0x271465781e681c7 0x6b625e80270672 0x304c72287f50051) (w 0x2c742b484ed097a 0x38c04c84bd19ae 0x38e57585c48133 0x704140823d1065)))) (q (q (q (w 0x2d4c69689f883cf 0x264c55b42119246 0x17042e28e5b08c3 0x238602587ae8c5b) (w 0xa40a98d1304e9 0x14643aa48e983be 0x12c3ad80990a26 0x79c3a540998132)) (q (w 0x2c7c62a41e78e42 0x17be2f786928eb7 0xc346fe8de70ff5 0x379c23147fb800e) (w 0x2a479c311071a 0xdf46378b7f11d2 0x130404c87fb11e6 0x1eba479c2d10986))) (q (q (w 0x25c005858b09de 0x74c5b7885302a6 0x12c2a8899311e6 0x2d2c386415385a2) (w 0x190c31489330e2a 0x92447a86c90d9e 0x1046b781a1044a 0x140f0888b082a)) (q (w 0x37f43fd83f1161a 0x31bc15082a30622 0x2645dc85c704fe 0x54e0a982d1097a) (w 0x12c3fdc5ed0bc1 0x1304014815305a2 0xc446fd41538986 0x2a0c4a348f38032))))))) (q (q (q (q (q (q (w 0xdf417d80090f5e 0x12c1fb8c0b0376 0x130404c88f302a6 0x23ce62c87ae8377) (w 0x36ac00583f30696 0x26402581bb061a 0x260c2e341bb82a6 0x4d4422867a9247)) (q (w 0x9543f2819d0d92 0x79c35e8c7311ea 0xa2c3a341358bda 0x90c41888451a32) (w 0x67668d879f0e3a 0x248c3338cf90269 0xdf400d838d0212 0x13041fb8c0b006e))) (q (q (w 0x1b5400380050986 0x2a5a09ac04b097a 0x12c3d7850f0236 0x95626f858a83cf) (w 0x36ac1f9834b03cd 0x54c04c81bb026a 0x54e1958300826b 0x6720ddc8c90015)) (q (w 0x13c4285419d8daa 0x34d208dc11b1a6a 0x26462e858b03aa 0x79e02581350f5e) (w 0x199e70e8aef18ad 0x143c3f285ed18e5 0xd2c00e86670f5e 0xc4466d83f3011a)))) (q (q (q (w 0x79c0eb8e1900a2 0x130404c804b026a 0x130c26080290986 0xb440f885e0826b) (w 0x16bc54541e78096 0x8d42c686c9108a 0x8d662e815283e3 0x46c285812503e1)) (q (w 0x33e436a87af18ba 0x232208dc4671a36 0xc3400587af18ba 0x12c0f3811a83e3) (w 0x4d424384bd0132 0x46e26184c10052 0x16bc36e8863116d 0x346c67c879f0e3a))) (q (q (w 0x1c014835b0daa 0x12f4025811b000a 0x121c26084670986 0x32342c5411b826a) (w 0x1ebc62e823503cf 0x46c02584550132 0x12c04c81f1026a 0x27fc16a87fa83e3)) (q (w 0x7c40eb8051007e 0x4d42438457097a 0x1304014811b0096 0x46e02587d50986) (w 0x4d6177866b06d1 0x130c260811b0051 0x7c61a681368237 0x264c2aa894b0ccd))))) (q (q (q (q (w 0x46c3ce42359c3a 0x36743cf411b8096 0xd6e1188b4a85df 0x35dc335c3b511e5) (w 0x12c6fd8d2b0d0e 0x117c047845d0fde 0x121c3cf467b8236 0x166c3ca47d58cf6)) (q (w 0x163436488450b5e 0x1b543ea871d0486 0x46c04c804b12aa 0x19ec2438cf908ce) (w 0x37b233dc04b0f5e 0x304c4b28d770ae6 0x1e723eac7af0096 0x200233dc67b0096))) (q (q (w 0x15cc0ae47fb890e 0x13c427787fb12ca 0x1ebc0e9804b0b16 0x576025811b0cf6) (w 0x19aa33dc2d11c79 0x1174695837d0772 0xc3408d804b090e 0x1f5404c815d0622)) (q (w 0x57608d804b02ba 0x25ea335c36f0015 0x31c2f247d58236 0x34e455747fb9d06) (w 0x46c0ae84870096 0x15cc4b248018faa 0x200404988318052 0x1f54243811b1176)))) (q (q (q (w 0x32fc55e48018096 0x13bc195858b03c6 0xe1c0ae80990016 0x78e08d880108ca) (w 0xdf474e83b518b1 0x3aec4b248b78012 0x121c24288b703c6 0x2004232804b0faa)) (q (w 0xbec18a41e38236 0x78c3d747d5876a 0x47454b41e38096 0xd2c025850f138a) (w 0x2640ae8dab0dfe 0x121c22e86871aee 0x12c3d781e30236 0x46c4aa819c83c7))) (q (q (w 0x12c04c81e302ba 0x12c3ce804b0f5e 0x138c2d48524833b 0x1abc3148e911cc6) (w 0x151c2c686c90d9e 0x7440f982490b8e 0x31742f2858b0ab2 0x29f436a8e711c32)) (q (w 0x2c34020804b0132 0x1ebc243845d06c2 0x6740ae811b0096 0x1a5c1b0846483c7) (w 0x23d42f186c9018e 0x2644aa86d50bda 0x28242b980290ab2 0x78c08d88bb02ba)))))) (q (q (q (q (q (w 0x78e02587af0096 0xb8c11280c70051 0x15cc2778503062a 0x140e02589651176) (w 0x117c22e8d5f0469 0xa211acdab090e 0x31740f34525938a 0x79e23285250126)) (q (w 0xc340f389c50d0d 0x26418882351176 0x140c2c541e78096 0xc4411a81e703a2) (w 0x5740ce87af0132 0x1e7402581e30236 0x5763ad811b8096 0xdc1bc86ad0015))) (q (q (w 0x13b41fb87e71816 0x23840ae811b0ad2 0x1afc27688e082bb 0x574014811b0ae2) (w 0x25ec0aec4c10986 0x38644f6800a833b 0x57408d8b8f033a 0x46c58288e0833b)) (q (w 0x315a0aec15d033a 0x6ec62a419d87ba 0xc343d784ed0ad2 0x12c04c811b02ba) (w 0x1f3c60b8b768377 0x46c5828cd709da 0x12c0dd81e38f5e 0xfcc1a585088377)))) (q (q (q (w 0x13b43f386bf006e 0x130c01485710132 0x57402587af0982 0x12c0f1811b0376) (w 0x47c0ed82248097 0x9042c6409985aa 0x47e0ad8ad08237 0x31920aec7d508c9)) (q (w 0x13b45bb41bb823a 0x78e011802719ae 0x130425e86231181 0x11842e041e78f5e) (w 0x14643ac42358b8a 0xd2e18c850e8483 0x1ddc0c9890b1359 0x222c0d0850f0632))) (q (q (w 0x127438e8d851a6a 0x12f43d484c30982 0xb442ba81e70096 0x138c71f41e78f3a) (w 0x138c71f86c688c3 0x1ddc3ca8747135a 0x12c25e871d1a02 0x79e3d7879d03ce)) (q (w 0x17b442980970eb9 0x15d416881d30bc2 0x149602587688a07 0x1a2473582d51955) (w 0x1c1459283191552 0x16a42ba84e30a36 0x127402587950e8e 0x1ea43bb8525097a))))) (q (q (q (q (w 0x79c281804b097a 0x326a0f3c7af0f3a 0x143a281c24d03a2 0x161c18c8653115a) (w 0x161e15a8cd512ce 0x22ba311c4170e7d 0x18741038aa909be 0x1ab61e7864f0d16)) (q (w 0x1274592831912cd 0x1cca357c7770aea 0x23f235fc5030d96 0x36d43cf46cb8bce) (w 0x191435e86dd0bce 0x1c142c386a70e66 0x127438e81c10d5e 0x1ddc20b8d010aea))) (q (q (w 0x138c3b487470b52 0x105c27186bf0f2a 0x34043bb87950e8e 0x79c00a818b0ed2) (w 0x79e25e849d0096 0x36d22c3c4e3058d 0x35f43b646af908e 0x36946f546bd8e7a)) (q (w 0x1d6e11e8afe8d7f 0x36243998233062d 0xc641858a830216 0x1f6443487470326) (w 0x15c458f849d0d8e 0x13b402584bd0f52 0xde470a419383ce 0x142c08d85450242)))) (q (q (q (w 0x15c40c9856d1d1e 0x13b402584bd0f52 0x46e3d7879d03ce 0x2dda090c7bb0e5d) (w 0x5427684c30982 0x13b42b641938096 0x130c2608e388adb 0x1306025801509da)) (q (w 0x1a3c32988a9040d 0x8bc26083191552 0x1cdc38481c7056a 0x12f424e877b0e96) (w 0x179c2768571163e 0x542b681931692 0x14940f3811b0096 0x8bc35686dc840f))) (q (q (w 0x1c146c4884d038e 0x15b42b88da70e66 0x1d1c2cf804b002a 0x64c5a485e70a4a) (w 0x79c58f811b002a 0x1ddc103804b093a 0x15c45424193897a 0x81e025801509da)) (q (w 0x81c0c984170eed 0x12f40f3811b0a4a 0x64e11985868237 0x31520f3c1c10b0d) (w 0x31745bb411b8236 0x2ffa103c023004e 0x16ec709422f85f6 0x12f6276853f1886)))))))) (q (q (q (q (q (q (q (w 0x1b1c434834b1551 0x1ccc2ba82330852 0x259a260c3f90f52 0x1e5a261c5a909c6) (w 0x71c1e784c303c6 0xb5439a8c130e92 0x1ea4260834b184a 0xb540d385750096)) (q (w 0x14941fc811b184a 0x13bc11785108697 0xa0c305422f800e 0x1f6437b87468507) (w 0x1ccc11984290d8e 0x16a476a44c185aa 0xac27284bd0f2e 0x1cd43e081c7040e))) (q (q (w 0x12ac25384c10e92 0x68c2ef81870696 0x304c29283cf05aa 0x81e2ba811b184a) (w 0x1eba1a5c3871999 0x374473c4207840e 0x1b2436388451b6a 0x11ec60644bd9a36)) (q (w 0x1cd40f683cf09c6 0x1dac3a487970f46 0x78c68d84bd11ea 0x46c6128c1305aa) (w 0x12c10383f90f52 0x12ae2558b06840f 0x1eba25ec6bf0f21 0x48425e4207840e)))) (q (q (q (w 0x1f0c5e941218a26 0x1a2c1a184ab0c32 0x301436e81cb0392 0xf3c23d81ed188a) (w 0x1e8c3cb859b09d2 0x46c609878c8393 0x81c3bb44ab8a26 0x207c1988240840f)) (q (w 0x15d40d3822f05c6 0x8c013811b184a 0xb8a103c2070956 0x10bc6a5840f0652) (w 0x1eba255c04b082a 0x81e08d81e3040e 0xab41c3844106a9 0x81e10387ae8883))) (q (q (w 0x12f620783310889 0x5aa103c2070f39 0x188c6da86dd0d16 0x33ec39f874b0e4a) (w 0x196c399416b8e7a 0xc640b584c18f3e 0xb5418a80810a1e 0x62c11787d719f2)) (q (w 0x46c61281a70046 0x12c10380150aea 0x81c00a81e3004e 0x340a0b5c11b0096) (w 0x162427886210d76 0x341c2c78b770026 0x9c1718315081e 0x8bc2ef82d50566))))) (q (q (q (q (w 0x15d40c58c25034e 0x12c00a87c70046 0x78c103811b02d6 0x46c0258207002a) (w 0x78e120879c82d7 0x1102103c5730051 0x81c04a84650faa 0x46c2f2804b02d6)) (q (w 0x45c712422f83c6 0x1104449411789e2 0xa406f832f022e 0x2a5c0b5811b0096) (w 0x45e11782d303c6 0x64a117c4a71551 0x1e5439985a9038e 0x1da43bb879d0e8e))) (q (q (w 0x2e320c9c1170096 0xcbe0e888730496 0x3a8c07f8bb30015 0x12c4398e8b065e) (w 0x32ac16b802917b6 0x1c7411e81e681ff 0x3fc37a41e78b52 0x1e743a3879503ce)) (q (w 0x45c0c987690eee 0x1ebc08d804b02d6 0x64e191822e81ff 0x8cc1438af30bfd) (w 0x1e7c6d38747056a 0x45c68d87690e66 0x149208bc04b01fe 0x12c3d480ff0242)))) (q (q (q (w 0xb3c5574117822e 0x45c07f811b03cf 0x17b443b81dc845f 0x1f320eec16b0236) (w 0x179416b81bb1442 0xcbe27886ba8647 0x35ec07f81dd022d 0x12c357411781fe)) (q (w 0x244c08b822f01fe 0x7b42d741178a4a 0x12c3b5847b108a 0x7763d187970b36) (w 0xda430681410a51 0x186448180a3144e 0xd0c34086b10ce6 0x311427186dd0dbe))) (q (q (w 0x166c1e7847b03da 0xe7411887a30f2e 0xb3c16987350052 0x1a8444d8661088e) (w 0x1e8c23d816b03ba 0x1ea408b87790ed6 0x3fc55782b30096 0x1bdc39a40a38236)) (q (w 0xb5c41841418ef2 0x2abc05187490282 0x3fc08b81dd0c9a 0x200a051c11b02d6) (w 0x1ac4481867306d2 0x1b7436f86810686 0x11ec0e48c450aba 0x13a43d1859b079e)))))) (q (q (q (q (q (w 0x1e3c0c984470f2e 0x3fc3bc81dd0d12 0x1ea405181170ed6 0x79c39a41418096) (w 0x45c051839f0282 0x28e07f811b0096 0xddc3258e7f11a9 0x13b416985df0052)) (q (w 0x5ac3d78cd70ad2 0x1eb207fc11b0146 0x45e051811b19ae 0x45c15982370e65) (w 0x15a43d741178f5e 0x335a08bc0a3022e 0x5ac3d78141998e 0x1ddc05181170236))) (q (q (w 0x1514539850a822f 0x3fc1bb84ed1cfe 0x1ebc05181170ade 0x3fe07381268147) (w 0x3a52051c0a30f39 0x214c47a86cf0c52 0x105441b805b0096 0x25423287d5081a)) (q (w 0x46c0b580a30052 0x5ac6888aae822f 0x5ac68881170236 0x1d1c4738732822f) (w 0x1b1c2c587d9037a 0x20dc02d824911ea 0x12ac014833709de 0x267408d857b022e)))) (q (q (q (w 0x34ba0c9c16b0146 0x1c743ca85a91b12 0x163436486570e8e 0x140454d84cd0f62) (w 0xc5440f80810126 0x12ac014819305c6 0x267408d857b022e 0x2a6a08bc16b0146)) (q (w 0x32b440f8995184e 0x15ec08b81939982 0x5ac0518029133a 0x31c0ae881e822f) (w 0xa408b81c98196 0x45e08d80a302d6 0x32c43a8445081d 0x12c66b856909da))) (q (q (w 0x46c0b580a30052 0x1ca208bc7af022e 0x8b438e41dd96c6 0x18a457b81dd1346) (w 0x1b3c3f1848b0fb2 0x30f447a87ef0d8e 0x944e280711592 0x16c56582b30096)) (q (w 0xce42068415103e 0x79e051811b022e 0x79c64a821b1979 0x2b2c19c8573103e) (w 0x1ebc08b80a302d6 0x6b601281ac83cf 0x56c6f98adb170d 0x12c00587ef0862))))) (q (q (q (q (w 0x44462c816b0236 0x940b583390ae6 0x79c08d8beb022e 0x1da2117c04b0146) (w 0x28c196842f0242 0x8bc02581e7022e 0x8bc71a80708243 0x48440f8117004a)) (q (w 0x1403841218146 0x12c76f8120845f 0x1eba090c1e7022e 0x28c09082cf1596) (w 0x8b439b4121822e 0x31040f38964845b 0x48408d80a3022e 0x45e04a83148147))) (q (q (w 0x2cfa051c0a30f39 0x31c0ae4121995a 0x543eb85691012 0x28c08d85e70bc6) (w 0x5ac01441e78096 0x5408d85e710ee 0x2af211bc04b0146 0x11941c3856311fa)) (q (w 0x62c0b58d3b0c92 0x543eb856910ee 0x31c16b81e70096 0x28c2f385e3046e) (w 0x15a411b81c90236 0x46c2f387d70bc6 0x79e02580a3002a 0x5ac08d82070bc9)))) (q (q (q (w 0x81e051804b002a 0x5411085051531 0x30fc0fe80a30096 0xcec1da8a6d17fe) (w 0x2fac088820705b2 0x79c00a816b0236 0x8de02580a30316 0x521a1c1b912f9)) (q (w 0xc8e025818b0646 0xc8c69482ab0685 0x2c1b5808d003a 0x117c22e8d070052) (w 0x2362a8804b0316 0x2d401f821b0a1d 0x2c1b584590936 0x2340148a6d0782))) (q (q (w 0xb642ec823711f2 0x4441d6818b040e 0x5ac0f3811b17d6 0xfe02580a3002a) (w 0x6ec5f583ad0ecd 0x46c16c803f0052 0x12c0c5801502d6 0xfe10381e70146)) (q (w 0x5ac08d88770051 0x236051804b002a 0x23401f81ad0051 0x28c0c5801502d6) (w 0x2b7c00a403f8096 0x46c046c0250096 0x1302088c0a3007e 0x16c10741ad99f2))))))) (q (q (q (q (q (q (w 0x1434058810b01a2 0xbfc0e382b50936 0x1a5c326831506de 0x574232845f06c2) (w 0x46c3a381ad0102 0xfc012818b002a 0x4442ac87330bb2 0x81e02580a303ce)) (q (w 0x57406281fd0445 0x12c00a811b0a0e 0x2742111c0a3007e 0x19ac00e83430f6a) (w 0x3174155800b0602 0x24c044884f132a 0x230211bc551018a 0xc54277850d023a))) (q (q (w 0x540b58223046e 0x28c01f80250316 0x12c0f3811b17d6 0x81e08885d9040e) (w 0x3012111cd431725 0x8de39f874b1456 0x6f411b8b2f0f3d 0x1a5c2c586bd0cc2)) (q (w 0xcac277830106c2 0xaae2ac8cf91a36 0x196c3408dd5039d 0x1af411b88d70b6e) (w 0x6f40ea8cf91a36 0x24c62e800b0b16 0x5415583150102 0x81c01f80250316)))) (q (q (q (w 0x12c0f38beb0222 0x2af2049c0a30236 0x73e5368cbf0656 0xcac27789d11579) (w 0xb8c6088314846f 0x73e01281cf046e 0x362c35e847b12e9 0xd8434b864d1b26)) (q (w 0x73c0498467150e 0x5408d8beb075a 0x28c01f804b0316 0x17642ac820703ce) (w 0x28c2b180938222 0x4c42c941118096 0xd642778abd0a1a 0x34ec1d6831502ba))) (q (q (w 0x24c2f180c7004a 0x4440f3803f0236 0x24e051804b002a 0x1434326810b041d) (w 0x207c1b0805b0d2e 0xc540ae846517ce 0x6b415a81c70102 0x1ccc012818b0e8e)) (q (w 0x24c04681e70ab2 0x28c00a811b007e 0x72404681930096 0x5408d803f0126) (w 0x1b1201fc04b0146 0x5041bb89cd1cee 0x29cc29f408d89da 0x142c22f84311dba))))) (q (q (q (q (w 0x79c0468af109da 0x5401f8cd70ad2 0x28c0c5816b0236 0x15d42ef403f8096) (w 0x23616785e28097 0x39a2049c571021d 0x38c2e2871d04fe 0x1ccc11984871cb6)) (q (w 0xfc2f5879d0f3e 0x17ac243862c8147 0x28e051879f007e 0x8cc37588630851) (w 0x1da439985a1113a 0x28c3d0879d0f2a 0x6a2051c49d007e 0x43e01f84bb0662))) (q (q (w 0x44624384a30e81 0x46e2eb85d901a1 0x30d4327866313a5 0xc7c1ff41418e46) (w 0x17cc01083d9094e 0x5ae08986370c72 0x2db402981810039 0x1dda0c9c1d303f6)) (q (w 0x1dc20d4c7831666 0x297a0d6c3d1079e 0xe6424a41c99216 0x132c01f84d0839f) (w 0x81e2c4830083cf 0xdf2107c0cd03cd 0x13b44e842379842 0xb8e1ee8c7a8557)))) (q (q (q (w 0x2982144c2930511 0x1db218ac229037e 0xa6614c878708d2 0xc7e1f080631185) (w 0x3342191c9090e71 0x133c50883bf0262 0x2554019806b0dfe 0x2cca098cb451032)) (q (w 0x10421a1c0630842 0xcc003880b1b32 0xc4a1acc3f5198a 0x1c41f98007091e) (w 0x223c6404369987a 0xda41b5c025019a 0x2afc405439f8872 0x121c54443ad8872))) (q (q (w 0x28f452b43d98dfe 0x10c611d8a48885f 0x1cca220c1df129d 0x11166de871d11ba) (w 0x10e41ac839f0759 0x301c4328a56873f 0x1c8c39c874d14de 0x1c3452c872488b3)) (q (w 0x180c24dcbcd0917 0x129e37586f10c9e 0x25244b884591b02 0xfcc01385bf05c2) (w 0x33461e8071099e 0x16c2f38439093a 0x4464a1811080e3 0x111432786eb1b9a)))))) (q (q (q (q (q (w 0x13dc50f814b0ab2 0x16ec56c858b08b2 0x2f0c035803b0052 0x306c02d85e7000a) (w 0x1bac08889588297 0x11646ad84450c9e 0x16fc2dd8d6d0882 0x10e4005805507e6)) (q (w 0x446564805b0bce 0x52c2df8ce305b5 0x2f0c035803b0052 0xc342f3801d0222) (w 0x32046148c1b1592 0x1ae1cf831100e2 0x171c2c584f51325 0x35d42e841118922))) (q (q (w 0x356c253814b9286 0xb6e4b88459143e 0x8c0db8c910221 0x2f0c1e98d6f187a) (w 0x1ac00b849112de 0x20fc0388c81069a 0x93c1cf830d044e 0x1ae21c88250b2e)) (q (w 0x121c54e80cd1879 0x93c412806b0dfe 0x386a035c4390b2e 0x1c658b8c6f10c2) (w 0x10c2088c9710935 0x3604375864512e2 0x295a1a6c7470e3a 0x1d34537828110d6)))) (q (q (q (w 0x11664b8834d0e46 0x1045408a5100e2 0x10e437f83d9097e 0x12741cf83110bce) (w 0x35342dd853c80e3 0xd343d0449b87e6 0x9da253c80b093a 0x129c255cc6f16d6)) (q (w 0xc3421c849b0082 0x32416e83111852 0x1c426780230afe 0x204c19685e71016) (w 0x269c1f9449b873e 0x1bbc02080790d4a 0x34743d089f7069a 0x32424d84ab05b6))) (q (q (w 0x127403884cf05ba 0x1ac409880b065a 0x179c113830d0622 0x165c127839f107e) (w 0x1162035c439104a 0x30a424e84f71c5e 0xdc6b8880b0b16 0x2a0400280070066)) (q (w 0x331424789850082 0x1ac1ef83f51632 0x89c412883f0bce 0x1ae21c8597049e) (w 0x422038c36b1879 0x6400d8055000a 0xc4c5be86b885b7 0xda2097c12f05b6))))) (q (q (q (q (w 0xb6e208840d019a 0x1bc432786030221 0x4463d08d5d0dd6 0x193c3018afd0915) (w 0x25c46ae86eb0de2 0x6dc4468136869b 0x2f0c01b84cf0046 0xc4c00c801b00aa)) (q (w 0x4bc16d82f50672 0xf7c4b78ab307b2 0x1ac0988013104a 0x179c21c8597049e) (w 0x292c5e6412f907e 0x2084331864f13ee 0x287c39982db8cbe 0xec1898cc486d3))) (q (q (w 0x10e4640880b066e 0xfd401b8cc486d7 0x33420883370626 0x162c1b58d33099e) (w 0x3a1c18a40378872 0x122c10287470e3a 0x34741b4834d0222 0x133c4e189710f42)) (q (w 0x35c44058339093a 0x2df41fa80411ade 0x162427684ef09e2 0x123c24385bf006e) (w 0x93c0358131025e 0x179c2cb8825044e 0x20fa01bc439107e 0x44601b806b8bd2)))) (q (q (q (w 0x227415f8b010dd5 0x2b645f28276825f 0x81614385b48263 0x1cb218ac1ad1335) (w 0x27643b8434d857e 0xdae4fd87a686d3 0x35d21cfca0b0e6d 0x1d821ecca6f16b2)) (q (w 0xf620d6c315035a 0x2c8218ac2b304ea 0x116613d8275018e 0x2aa2245cb730e6d) (w 0x11a4486449b8962 0x12ae44e872a894f 0x206a260c14910e9 0x1bac327868b135e))) (q (q (w 0x33cc4a0889d0987 0x130c5e544cb8f4e 0x1dc47008e40899b 0x1396233877b08da) (w 0x118c20483b7041d 0x279a280cc8908be 0x213c0918eaf000e 0x9344f78981159a)) (q (w 0xcc3ff450783a2 0x75467645258d76 0x132e26587368a53 0xa0a2a8c8711169) (w 0x20844fb4283850a 0x5c24c42858dae 0x133621084cc8abb 0x127c39c803f0e59))))))))) (q (q (q (q (q (q (q (q (w 0xfc3c145638952 0x350c1f784948aeb 0x26fa2c3c39503fe 0x15dc13d8ce30a66) (w 0x166e2c4829d1a6e 0x27422d4cc390a19 0x16de0e888731966 0x2f62d180bd0b9d)) (q (w 0x2fa20e7c993039d 0x17661e884690946 0xf8414680590ea6 0x1042146c75f0e22) (w 0x17b66998e39019a 0x17fe3b7847b0f4d 0xd72214c2330851 0x2c221d9cc9f0766))) (q (q (w 0x108426541c98392 0xe544b744cb8ef6 0x6fc144462187ea 0x22d2311c2bf0452) (w 0x1332316c3d1122e 0x2e7c23c44cd8952 0x243231cc0631282 0x12c44ae4649893e)) (q (w 0x1f442e3464b9676 0x197e0be81b68cb7 0x327a335c4a313f9 0xcc44aa86739422) (w 0x93442d46978872 0x31c0ad8b6e8d5b 0x153456b809b0046 0x7ec0c9805100a6)))) (q (q (q (w 0xa7c1288c751af2 0x31c45b746af83a6 0x1d8c53387708d73 0x74c14f86b88d7b) (w 0x338c170885c8d73 0x2d3a35fc1d30136 0x7411180b501c2 0x74c5a88177130a)) (q (w 0xa7c2e185c50732 0x5c05a8b4e8d8b 0x2b5c01a847c8e13 0x143848a53003a) (w 0x170c2e2839903a6 0x121c02c447d853e 0x11f4362803f0e4b 0x2d3a23ec29f0b8a))) (q (q (w 0x3840b9870900ae 0xd5c45f42238446 0x9417e84ef0796 0x9342c786bf0b16) (w 0x440fc85870016 0x2ba42478173029a 0x2d4411189850922 0x179c0e9829f0e4a)) (q (w 0x31745f9414d88fa 0x88e0e98ae90b16 0xfc41f983970aed 0x74c13d858f06af) (w 0x2c4ef8bee8797 0x10f46ed83bb13ba 0xf7c58c89ef09a2 0x15341c6839708ba))))) (q (q (q (q (w 0xf2c0fd81931122 0xa7c5b7827b018e 0x5345dc85e703a6 0x4ea1e5c47d0446) (w 0x2eec2a6815b0342 0x7e40c9801301c2 0x74c14f858f087a 0xfca070c47d02e2)) (q (w 0x23020c9c7d100a6 0x15541cb8b190d5e 0xd7a0c9cbb90326 0xe4c58c86af0022) (w 0x55c5a74587872e 0x161c00e855500a6 0xa7c1e580e10326 0x88c0a68bb903a6))) (q (q (w 0x1514013837a81c3 0x31c00c899305c2 0x116435c800901ca 0x2eec0828b6f04f6) (w 0x3960e9829f0302 0x162a082c5a30f05 0x2e4c00c80170b36 0xa7c128824d01ca)) (q (w 0x5345dc85e703a6 0x39623e80e10316 0x1cb423485b9166d 0x1e220c9c7690c72) (w 0x64c39c876f094e 0x64e50c81ad19ca 0x264c13d85330b15 0x3940fd80571d7e)))) (q (q (q (w 0xa7c0a68bb901c2 0x11a426b405783a6 0x2cdc37786a50ed2 0x7ec5dd8ab081c3) (w 0x93410d887303f2 0x1d8c3bf86390e5a 0x39667281d301c2 0x53621083d71219)) (q (w 0x1cca111c4211219 0xfcc2338783029a 0x1440fd824d0b1e 0x18e4396414d83a6) (w 0x38667280e10ec6 0x9340fd80e515a5 0x28640e9814d01c2 0xd43df8b4e81c3))) (q (q (w 0x140e9829f10a6 0x271c52840e580ae 0x1c943f78b7f1c32 0x1423e85e700b2) (w 0x24320a6c057000e 0x163c39c83f308ce 0x108402881fb049a 0x93434087f68797)) (q (w 0x243426b87390d46 0x10841e5876f08d2 0xacc070878907ae 0x15c0e9829f01ca) (w 0x11f42f3814d1432 0xf2e12681fa81c3 0x11a426b88550d3d 0x168c50c8ce50ec2)))))) (q (q (q (q (q (w 0x1dda22cc77d0ee2 0xe45c040e181c2 0x2eec170827b004e 0x10e401b82dd1a52) (w 0x74c14f8051124a 0x15c0a6847d0bce 0x125433344a781ca 0xa7c5a7801b002e)) (q (w 0x53402b800503a6 0x5dc24a8bb88b0f 0x128c65844958036 0x1dfc233842b07a2) (w 0x13b45dc87930eca 0x9ec24a8d050fa2 0x161c0208ebf009a 0x11f42f3829f094e))) (q (q (w 0x15c2c5814d000a 0x1252070c0e103a6 0xa7c13d8d05002e 0x2c2c3d0459b83a6) (w 0x209c34886eb0d7a 0xc641ff86890d16 0x64c6158a0f0782 0x132467281ad08b2)) (q (w 0x174a0c9c1d31432 0x1e84550893f020a 0x13f47548825082a 0x1343e88bb908ce) (w 0x161c0028ebf0b36 0x53407080e50566 0x41623e85e700ae 0x334c207843b1715)))) (q (q (q (w 0x41417080251386 0xe442c585370326 0x1f445dc84670716 0x338c2cd8495003a) (w 0x3afc026803304f6 0x74c14f85870082 0x53402b80050bce 0xacc23e80e109fa)) (q (w 0x9c170404d81ca 0xc4c048818f020b 0x163c00d83f5083a 0x7ec5a7824d16ce) (w 0x3940268051094e 0x1400380e109fa 0x74c23e85e700ae 0xe5c1f8404d853e))) (q (q (w 0x17841df85e280af 0x107c26b40e186ea 0x173c0cb85d281cb 0xb5c0dd8028831f) (w 0x2a94375419385aa 0xe5405b84988377 0x12c444c8b3686eb 0x2cdc40b8b3a8723)) (q (w 0x302c6708462883b 0x11f641789f288b3 0xa2212c4251275 0x131c1988495964a) (w 0x320c50844a7898a 0x4c49444c78b2e 0x11b42ce892c8a6f 0x1c743cf8421093e))))) (q (q (q (q (w 0x1cba2c3c7830eee 0x118a2cdc7430dee 0xd3c28745b98112 0xe461eb8390869f) (w 0x15f225ec4bd0825 0x38e231cc50b1c4a 0x10d46b246679a66 0xd5618683548d5f)) (q (w 0x2aec4d446bd8656 0x1b160ab8e428d7f 0x2a384cb8f1c81 0x62c550404f809e) (w 0x1c72397c7a10e4b 0x6fc58a4741949a 0x1e0c399878d0f2a 0x18063a086010e3a))) (q (q (w 0x18043a0c3d10f05 0xb4c01485730ade 0x177c04685e30356 0x124c02684670e5e) (w 0x25ca300c49d0316 0x178c689883d10f2 0x128c24f876f0ec2 0x62c24e86010ec6)) (q (w 0x178c6398a128c03 0x1cbe43c8d1310f2 0x22723a4cbe90e2d 0x1fa43b94753927e) (w 0x2fa438a475d8e32 0x1c743a08be88ebf 0x62c249804d08ce 0xf9a300c7690c02)))) (q (q (q (w 0x1c7418380470bfa 0xf445f4428d851a 0x1dbe396870d0e83 0x9ec13a80c705c1) (w 0x1e3e0ec8b0a8f13 0x1dba3c8c9050eb1 0x93c59a476f913a 0x1dbc2e9805b03b2)) (q (w 0x1a7c313882100f6 0x10ac2c084d70d46 0x1e8455087410e92 0x18042f3804d08ce) (w 0x1d063b4818b0926 0x208444e878f0e19 0x2474350869f0d22 0x1c8c1e885a30946))) (q (q (w 0x16fc3a087130e2e 0x124c02686010bce 0x322a249c18b08ce 0x18062e4871d009a) (w 0x2cb40d58db90a1d 0x2e34065810305be 0x7444398cab023a 0x1d262708ece8e83)) (q (w 0x440a483b30a11 0xb7a1d9c43b0662 0x12523b7c025004e 0x12ec25f84070ca2) (w 0x19461658b22892b 0x7d41f9839507e9 0x127c4ec41f5853a 0x29e2201c3ff0806))))))) (q (q (q (q (q (q (w 0xe9444e478f8526 0x71c5768a16874b 0x1ea60e9827a8f2f 0x28da082c0250209) (w 0x2da23d6c00909e2 0x1ec66a78ce301da 0x79a3dac49f1211 0x178474187bb877e)) (q (w 0x170a3dfc5e70bc6 0x27f23e6c5c11486 0x19cc20647cf927e 0x3a60748cec8ce7) (w 0x2894254803f0e45 0x25b401447d58e2a 0x14223f4cbe117be 0x2ec435045a98b52))) (q (q (w 0xa0e14187c08fef 0x1d843948cfd1d9d 0x9440fd47298e7a 0x1d142d587809003) (w 0x1a4005474598fa 0x178406785de80d3 0x18b6234862c8f03 0x2272191c3230e99)) (q (w 0x1cfc38a872b085e 0xf5c396442f87b2 0xad43cb48038e56 0x170c4c187cc8f2f) (w 0x206e1b28c6c9013 0x7440eb8a9b0b51 0x1cbe2f3872e903f 0x1c663bf8ae30e31)))) (q (q (q (w 0x20be41e85e70f41 0x20c611a81cf1011 0x1d2a2b7c56f0e1d 0x1cdc390876d1d3e) (w 0x17c63a785f08e1f 0x1e7c373c6e71b3d 0x8ec38648538dba 0x169c3ca48558462)) (q (w 0x73c11a48618f06 0x21963f48830839f 0x1bce11d82450de5 0xa3623484a30519) (w 0x9f415180390135 0x15ec62881a515a2 0x2342f083bf1d06 0x34420d2c1d9059e))) (q (q (w 0x12e2f188770096 0x27bc2688c171009 0x25c0f087ef0c0e 0x16843914097807e) (w 0x16843d041e18e36 0x15ee430803f0f2a 0x1fbe3e289df0015 0xf4e02a83d31a59)) (q (w 0x25e2438005012d 0x2fba430c4871ca5 0x79c6ed83bb0fde 0x2acc04a845d13de) (w 0x25c1e98b0d19b6 0xfc4308439087a 0x1cca04bc14d090e 0x1ba432b8747132e))))) (q (q (q (q (w 0x83432c414d9aba 0x1ce4130823100c6 0x5343a688c30646 0xfc1ec84150af6) (w 0x2dec10f85c704fe 0x2041f08d330b12 0x127466d8b470b1e 0x79c1df803f0ede)) (q (w 0x11744c8896f150e 0x36ac37f843d1566 0x11741088487012e 0x121c66d8ab3150e) (w 0x25c6d586ff087a 0x5fc0fb82a8829b 0x181c733417f8166 0x302c54083d31306))) (q (q (w 0x4e4460420d890e 0xdbc2c5800b01d6 0x83470c8e1d03e6 0x26442c785bd02fe) (w 0x121c04b8b0d1816 0x53458c843d0026 0x7ce09e88c082ff 0x15540c0858f02fa)) (q (w 0x171c5868c0b071a 0x25c4c8848702fe 0x53458c843d0026 0x8c62e897e812f) (w 0x5361dc857d1d3a 0x53451987b9046d 0x5fe02c8d08829b 0x5401f838d0299)))) (q (q (q (w 0x323c676420d812e 0x8342e380591306 0x540a6836f0016 0x11720a6c03f012e) (w 0x52106c03f13de 0x25c02c8da319da 0x2a108c14d007e 0x1646d182110702)) (q (w 0x53404b8015007e 0x264c36985c68423 0x13420a6c14d0422 0x340473042118ece) (w 0x8de3a387770e66 0x23f446042618f42 0x25c01f8059046a 0xaa441e82108553))) (q (q (w 0x23f454383970726 0x16411a8ed30aaa 0x263c04b8015007e 0x8462e085c50306) (w 0x3ad211ac38d1245 0xed4684850f023a 0x5411a8e9d06fa 0x25c02c814d000e)) (q (w 0x16475a4235807e 0x131a154c097007e 0x8340f38981174e 0x3422106c03f101e) (w 0x3422191c43f110a 0x8341918a6b11fe 0x117401e80390552 0x16411a8463150e)))))) (q (q (q (q (q (w 0x53404b8015007e 0x305c443403d8422 0x83601f884f1022 0x149401c85011049) (w 0xfc02c824d041a 0x28ec399420d800a 0x1c2c6ae86eb0c9e 0x2af428e832f044e)) (q (w 0x27fc6258409104a 0x117c1568387093a 0x16c01c803308c6 0x83441480590af6) (w 0xf401f8007191e 0xce04b8015029a 0x54460814904c1 0xfc04b805909be))) (q (q (w 0x1c647820d1052 0x25c00a814d007a 0x265c52e82e68073 0x6bc3d087470e66) (w 0x1414400813b04fe 0x117c2098081006a 0x20a4009843f092a 0x1c647820d07b2)) (q (w 0xcc01f8059029a 0xf401c882504a2 0x982019c097002a 0xe41288033123e) (w 0x20a464784df041a 0x1640a68007007a 0xce04b8015007e 0x543e38149021d)))) (q (q (q (w 0x71c3a34039812e 0x164766403d8e66 0x52601f8097021f 0x2302087c03f021d) (w 0x75440f40398072 0x16a419588c0829b 0x16240ea8c8f03a2 0x162c26f826083ab)) (q (w 0xfc02c803903aa 0x83604b80150292 0x10fc282834b08c9 0x21042838c371d7e) (w 0x162c62e820d1a52 0xfc02c803903aa 0x4404b8149002a 0x8040eb8ca68073))) (q (q (w 0xe4081825119ea 0xcc3f18149054a 0xfc6454033812e 0x8ec49b40398066) (w 0x43a02cc7c90526 0x5e408440398072 0x4c04bcac51196 0x43e127891f15ba)) (q (w 0x1644019803f0bd1 0x1ce421083fc8293 0x1b5c41086850efa 0x1c8c1b587c883ab) (w 0x8062b1872a83af 0x1c8c3d382930281 0x83626687148283 0x50440a81bf0e42))))) (q (q (q (q (w 0x8d615f87228423 0x2eb2130c1bf0fd9 0x9843d381d7063e 0xcc2bd8211046a) (w 0x1f22108c439007e 0xe7c386820103aa 0x10e42bd82110e6e 0x3720eac033007e)) (q (w 0x17dc07e81610386 0xb2430c84810c12 0xc6c1e284d705d6 0x1a9430182c318be) (w 0x1b8c45086450d16 0x1f2414986dd0dc2 0x80427185610abe 0x1cc438687270e56))) (q (q (w 0x215439b8739073e 0x82c57e831e81bb 0x15243cc40fd837e 0xa4c0eb85b1057e) (w 0x3f4326864f108a 0x374019803f0af6 0x105421e885503aa 0xcc21c84cb0af6)) (q (w 0x83439140fd807e 0x75406e84cb01fa 0xcc01f857b10aa 0x47421e8439082a) (w 0x3760a480390216 0x1a7204bc24f012d 0x5ec31c85890f12 0x3f60b8803f036a)))) (q (q (q (w 0x9c0cf84430335 0x2ca207ec0fd036e 0x25ec0a0850f08ce 0x13bc5be83150676) (w 0x27bc01384cb0b12 0x36f44514141807e 0xfdc23387a119f2 0x156400382f500aa)) (q (w 0x132c2858a370a1a 0x16438e4055807e 0x16240a0878912e2 0x42400d801700aa) (w 0x4dc07988df18c2 0x1eb40098cf901fa 0x1eb404b803f0996 0x10e4019857b01ba))) (q (q (w 0xe40a4843d0026 0x16244a88c5c80ab 0xfc645805480b3 0xfc3d040558066) (w 0x36f414988a081bb 0x4264a980dc81fb 0x1542cb843d17dd 0x18c08441378072)) (q (w 0x33e403584cb0eee 0x1ccc128871d0072 0xcc01f8137049e 0x336c18885768213) (w 0x4de63183f107e6 0x1ddc0318941025d 0x1e0a0a0c7a119de 0x1da4766818b0bb2)))))))) (q (q (q (q (q (q (w 0x93c39981410222 0xa320b0c7a103ca 0x3b340c58783123e 0x1da421581e50f42) (w 0x33c5bb416182c2 0x15e409187fe82e3 0x9340e885b7159a 0x67e44181e88337)) (q (w 0x294a0dac5a30749 0x14f20e1c5c50922 0x75655986db16ba 0x1e7c2ce85751861) (w 0x127c2ba8cee83af 0x5cc35c41e987f2 0x2d44c2848700a2 0x10644528b0882e7))) (q (q (w 0x27ac3a5420d879e 0x2a4400542119222 0xafc39542619532 0x27a4005428d8962) (w 0x31dc39e42a99052 0x1e0a156c76d0ec6 0x1d1c6c482e798ee 0x108432442eb8f3e)) (q (w 0xc7e5ba8074862b 0x1ccc62689350ed1 0x1c32191c79f0e3a 0x3c43d34235846a) (w 0xcbe38c876481e3 0x1dea19dc9fd0e8d 0x24a1a5c787093e 0x24e013802303ce)))) (q (q (q (w 0x26a039c00500e5 0x1c03a4005800a 0x26e003809a80eb 0x2a003c0070139) (w 0xd4005402b8056 0xee01d800a806b 0x2a036c06d0015 0x22c00540918122)) (q (w 0x2e028800a8117 0x2452028ccbf14d9 0x764328409d8ad2 0xdf6048885886d7) (w 0x8121adc42106b5 0x8ec3c742058b3e 0xe1e0e38a928703 0x23ba1c9c0c90ff5))) (q (q (w 0x1724342439794da 0xe960df890e873f 0x1d021e2c1c10861 0xfc0d243cf98fe) (w 0xf4e2e4842e834b 0x35ba101c20305b5 0x1d0a16dc4ef09e2 0xfc68e43fd8a26)) (q (w 0x10be25784d68833 0x19ca218c2c31311 0x209400884438662 0x16943a344958876) (w 0x106620c8744898f 0x227c21084a90985 0xb8c15344a99282 0x18145a142a78386))))) (q (q (q (q (w 0x1f72171c46d093e 0x25a465d81690582 0x1b41d641698476 0x130e647858a8583) (w 0x2a268c0510555 0x3454112450193da 0x141e06580728a0b 0x2a286c21d1022)) (q (w 0x74456e858b09de 0x744091850c8a3b 0xf5c18a450d849a 0x9862768260862b) (w 0x76c0e88013012d 0x43a2a4c9d109a2 0xb0c2e9410f8b6e 0x31404d44b5896a))) (q (q (w 0x31400245639b2a 0x12e45cb40c58ac6 0x158e290844a8973 0x143a2bcc9191155) (w 0x107c478457d8fca 0x4946758a828b53 0x86c2778510824b 0x28522d8c8f900da)) (q (w 0xed422e4605996e 0x393469f46398776 0x6fc4258bc68c93 0x1b3c35280e48c9b) (w 0x16ca072c49f08da 0xe545be46519162 0xd5619483548cb3 0xfd2339c2c31379)))) (q (q (q (w 0x13bc03646859502 0x1b4e276895e8d73 0x1d8a37fc10d0f2d 0x193c3f5470b808e) (w 0x1cc605982788e33 0x166415f8aad0f91 0x2a40624739837e 0x3a9c18983f48e7b)) (q (w 0x2f3c6b84741987a 0x2b9438e47439756 0xb4450a47458f06 0xf2a3a5c5df0bc2) (w 0x108c20243cb83a2 0x80c46d431d863a 0x193c39983870eee 0x2204642824f0ed2))) (q (q (w 0x89c3d082b91202 0x1d1c0e085ad03ae 0x11b4127823e8407 0x16b4113878305d6) (w 0x80c01f838783ca 0x1e343f389f48407 0x1e8424081691112 0x75c2d987c9070a)) (q (w 0x5a60ec82930b5a 0x36f2202ca810261 0x1bac64282c302d2 0x1e8411d86630dba) (w 0x21145874169807e 0x274c01486610c0e 0x4c415982cd0596 0xa4c0f285ad1502)))))) (q (q (q (q (w 0x1b8c1598a2e8587 0x119c63188d115b2 0x353434344818526 0x118c4b783f7041e) (w 0x62c240845f0c0e 0x7f42c944818b12 0xfcc0a0843d0e66 0x2a040c5803f12de)) (q (w 0xfa42c841fd83ca 0x10e467784d68e9b 0x1d341fa4763882a 0x234437086a50ec6) (w 0x75c54081fd08ce 0x62c01f81e50b5a 0xb0c311873283fb 0x16240fe84810082))) (q (q (w 0xfc2f487a103ae 0x292c44e41fd8b5a 0x11146de814113ae 0x75c0fe895f0e66) (w 0x1e8414981e50b5a 0x5a4327818b007e 0x3ec44287048283 0x12ca0b4c4fb01f7)) (q (w 0x7f625a86150592 0xa2161c0950fe1 0x338c22f8463076e 0x5342c542c38586) (w 0x10e4555414d89da 0x12ce1db85448903 0x181c0148c171299 0x1c24726836b08c6)))) (q (q (q (w 0x7644f4895f1522 0x27c44f781588c47 0xc4c6b182c10036 0x984548803f1566) (w 0x79c1278c0e82b3 0x35bc1bb8d9712f6 0xf7c1fb8c0b0016 0x29b4548803f0f42)) (q (w 0x31fc7548d968583 0xfc3d082c102b2 0x313c189415984c2 0x1774605843d07ee) (w 0x29b42c581590a62 0x116466e81e682b3 0xde46d18a07150e 0x5644f484f3171e))) (w 0x1599522 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,445897599628140562),(2,981874339568910491),(3,981891933634003099),(5,959373385405841557),(6,139650057699387),(7,102770059122647514674012200),(10,136904634491092),(15,1715941285204574270),(16,222656339492894),(21,13020446739),(22,12617996333166656397331),(25,139104932937947),(26,106663500800149),(27,1139547609352544425),(28,1121524964774281385),(29,106664641708183),(30,12483739699),(31,2089179),(34,11363757330148387864605),(36,9187320822454331687062),(37,1153061707843354811),(38,139104932552885),(39,959373384130732181),(40,1040442027123564713),(42,1121524965579645097),(43,1067474072463122637),(44,8523418196279832281269),(47,11437553313642615029791),(48,12618144951954360123423),(52,873798943896756375),(53,1144052860529074389),(54,968380584794800279),(56,5050889508714959228579277161291925),(57,117658684211351),(58,117660831891607),(61,153937332576278),(62,25233924149),(63,767592345487607844760214749240),(69,873801142919995547),(70,1153061707239088311),(72,873801142920011931),(73,1148547111958536367),(75,75264155491030419136331912),(76,1148518522038804630),(77,981891931754954907),(78,1148547663124029642),(81,9150639025482987126908),(83,210015244214303),(94,8458710629299623772347559611744277),(96,103366625961301253300936735),(98,119857237680279),(110,1794174),(111,140203236384963),(112,1153061706232447158),(113,9445872497405590020283),(114,1697925787116331095),(116,15503515811),(120,1144052856032034879),(125,1121515066752409637),(126,76773504732397662271946805),(127,819750801170038951),(130,139651869827254),(132,136904902926505),(135,1121523315238166697),(136,1144051208979914921),(139,70730351788226114873680031),(141,77682892826165798889537686),(143,631420149132809441467375648930),(144,77077839584549566758142111),(146,71939609554649681814216854),(149,126456052408487),(151,4686022485557503238166),(152,76169337240741745947525269),(154,3320792278522405650501),(155,8634062633576015929516),(159,8670969634170376511647),(160,1121516716288876597),(163,52178243294709244542988366859307597850),(164,136904902926552),(165,14094150241908870299758),(166,1058472920454963368),(169,8523413686633763471555),(172,75264303231637638455181495),(174,1053964373293850778),(176,9372067503963395924021),(177,114859537981652103437107245),(178,175925618909221),(179,1369127825113989160),(180,881488571573279424348842131509),(181,56826565843488468785105161222543884306),(184,1040455773703487679),(185,76472712510875412037148821),(186,8634080632029593223327),(191,9372067506162419269800),(196,1441184869865873447),(197,136903896236219),(199,1720444884831944751),(201,9408879919619531792553),(202,11437481256048577101871),(204,983027153281856454814268317747),(205,75264155635163200807690421),(206,8744752085973725454484),(207,309521885453314471244692078628),(210,77380661434353223074275511),(212,1540350933690155030),(214,119861130461267),(217,11807285334449940955176),(218,38387010757991321624305717),(221,1724945734405079090),(225,1153060608600088764),(228,4464535452037144838166),(231,633901773417015979155779961012),(234,76171108344370895294890181),(235,2064507),(238,93699573259375107755196438),(240,1144042960293158964),(241,2031816),(243,122609909481630),(244,778327),(246,1135043461243666541),(248,60755865127082347388518564),(249,900821092356358280),(250,7969952810479555911861),(254,117582129842019231404351534),(256,117659958763574),(257,1121498574212800565),(258,1711436585126035515),(259,909835989534924979),(261,11437233557519181594646),(262,4464535452037144952888),(263,122609909481623),(264,139654889685115),(267,139654890201304),(273,423388948346847287),(278,767598993398744847784148901910),(279,100066498166935),(282,1144014372990345268),(283,7896161328935486873698),(284,7896161328935352991836),(287,1135009372759720028),(288,1638521),(291,12617996334815991488534),(298,1458275),(299,74960116246199239473119380),(304,129208120000695),(321,2878034382609434656798),(322,14057256753761451196510),(324,4611965272394167631892),(326,7896026188505233973311),(332,138553096568925),(334,112162871140533),(339,1153060608600088757),(340,1058470169394167970),(341,9187537021625664159913),(342,76170370371003156592574520),(343,76170148892979588765204635),(347,4464503911994601439263),(349,4612235508163153403924),(350,8633895980592687448084),(353,8117553784117240676506),(354,7748648061243099940566988172492855),(355,36876702051712625482858546),(356,1751970081485447198),(365,127008827957397),(366,1121514519010992287),(369,4612149939222692421705),(371,981853442404737080),(373,1135026965348532280),(375,138550948823101),(389,1148547113099509926),(394,50583642497079),(395,11437819095290332250150),(397,12617996333166656823363),(398,12618036868861838041143),(399,124259176726679),(400,1720444883825385559),(401,1144052858045776052),(402,520008287764393781762728152431220899774530),(407,102767181151418665323511890),(409,9408807858725817925782),(413,210019204194398),(417,188022595969079),(421,1135026967227105375),(422,981884782848458815),(423,8781690629910171009161),(426,7969961830874359603395),(427,8744747601617900372123),(428,616563660768709048951132160180),(429,153937466810388),(436,981902378725490711),(437,1058448729051619482),(442,1135028616763580605),(446,8633950029289935356063),(448,1387177410411536420),(449,193520355442765),(451,9187460435693121019957),(456,4685882870672667492414),(457,1148546563276267675),(459,8670942610373790417079),(463,115461713896080620137594974),(464,106397868765997448234106952),(466,4611965272394301874198),(467,218259165700130),(469,12618072894360322195535),(470,75264118741675603815604374),(471,972891332455989384),(473,9187518998433008001192),(482,169328750534676),(485,1121499673590669460),(487,5152348603289970918692665712615593),(489,529894558580180398503828897878),(492,139650460467263),(494,15906611389),(495,1121517267924459716),(509,102762089260012943998222359),(510,126456320434234),(513,103371201177170448334078022),(514,9298014799895232659605),(524,15704998011),(526,4685882870672667426838),(530,12618117933655399260215),(532,206716306890807),(535,1585336893997514783),(536,1720444884831887391),(544,846779545894019226),(545,1040450275608436872),(546,1396255534676869142),(553,470971068452286386016636526280717447315474),(557,68725315690551),(560,1860045475479511093),(568,102762052371028396944760900),(572,1540300897388240918),(574,38387859308217061452742711),(575,1144050659156279385),(576,1121515618656297053),(581,1135009372893061174),(582,4686036005155095937084),(585,1121517817478733993),(586,1121523315238314165),(587,139654017663206),(589,103367843459921467104993350),(595,77077802691065819533222057),(596,8523538487),(597,115460311799385593230377046),(601,8781708649257959547050),(602,1720444884831920159),(603,124826276897692723404488783),(604,945889557857630063078484361247),(606,9150625514134081011862),(608,75264413961639477523325096),(609,15168192693),(611,12483289211),(612,139652943790294),(613,1144052858179993724),(614,69827377684535),(616,9187537021626872160425),(617,4464539958933763620920),(618,115465402853049206768861263),(622,572025878327287864),(626,623988883078869001715233562710),(640,1058463023441027221),(641,9408961000904961990831),(642,571993285255309899204398399638),(643,117660563300503),(646,9187518997881305866403),(651,128658296864874),(654,1040448624193347733),(657,6368978706467923512339789586587698),(658,64079857656643871738970263),(660,15503630499),(667,8523296583146639048873),(676,9187537021628549882025),(680,194072325873719),(681,1071985916682657955),(685,9371999949412451016790),(686,1135028616763637933),(689,7018015813784776965923695961530450),(694,129208119845033),(695,140203773485214),(698,2089050),(699,112161730027669),(700,1400689308939542583),(701,1917051),(702,8781690623862655934622),(707,138553096585396),(717,11438017255881013248087),(724,4686036011203483590712),(728,71939609631215274062962839),(731,9187518998431061680297),(732,990912328102043805),(748,69825095966773),(758,8523413698179642351814),(759,126044868811207473942118434),(760,102766516987501241413812277),(761,216058464321554),(762,140754468577483),(763,218257487577106),(764,220457182003228),(765,224855362748446),(766,187473041522776),(767,1144052858045317213),(768,1121499122894889012),(769,3547457),(770,1148544913539522743),(771,120960977592474),(772,213310356422684),(773,216059135492124),(774,217708402933788),(775,220457316237342),(776,222656205258780),(777,130869835760325128897200163),(778,213860246470686),(779,27203708840586732533669906),(780,217708537167902),(781,1860053722890649650),(782,1896082519909613618),(783,1040449724778659998),(784,9187451444438664585364),(785,1058466873409495223),(787,3449113),(788,3514649),(789,3547417),(790,4685882870672533258295),(793,1544801748974714930),(794,117661167321174),(796,120960977592519),(797,3219755),(800,1441220604396527672),(801,3416373),(802,3449141),(803,68725181423666),(804,66195846802872544347209876),(805,38387896273764454123626518),(806,36875853442935689230868533),(807,3449143),(808,4612235508163623223352),(809,3547447),(810,3383611),(811,3416379),(812,124809402450117),(813,1139539913106489500),(814,175925887369257),(815,15906250926),(819,1040455773703422110),(820,3383643),(821,210015244476475),(822,3252551),(823,312067686534668462601639141097926399679426297329844251),(824,210560637960248),(825,210015244730399),(827,118487717253450498388361288),(829,9408686257138100986029),(831,423388948346871861),(832,3449173),(833,238048428646453),(834,972894630655197339),(835,128656686538949),(837,3449175),(838,3137883),(840,3416411),(841,1878068121400131634),(843,9187518998433075110024),(845,1058453127299514548),(846,138552827920566),(850,3514721),(851,169328750534697),(853,3449189),(854,1121513418693992629),(855,16644735065),(856,3481963),(857,1121513418693976233),(860,8523418197379008184471),(861,6789217068525479542932),(862,8523368656685273522371),(863,309521886043763423784488026186),(864,25233924152),(865,11807037705198301052987),(866,1058449279075770522),(869,1148557009911980201),(870,1117010367412379700),(873,129208119943351),(874,16644751449),(876,37783433413506081285963832),(877,9298230999067840258243),(882,38388006855147505353998356),(883,14020507383004687999068),(886,38387453542908282603651134),(889,12080971833),(890,1376377),(891,170430141259831),(892,9408681751889541669027),(893,15436677192),(895,302088503041419029832503058473),(896,15436415097),(897,1121499123834806441),(900,8670969634721742938274),(901,981901273039544341),(903,9298113878537413230716),(908,127243242822972871719403561),(914,1121512867998195807),(916,318542515083837816112944865384311502307410),(919,9408979025202297626811),(920,7010605014608973611157),(924,534855081420124569127595991093),(925,116560447045689),(926,119857170538645),(928,65289853491009663064588439),(929,7969961822626142978197),(930,186931607928917),(932,302088502893872114235498520631),(933,1153061708313059515),(935,14228717657),(937,4686022485559986552887),(941,4612235524108555321397),(942,569517102243911594495095513143),(943,64684172600638144565125202),(951,139651869827258),(960,140754603065503),(965,8117553791814291906722),(968,1531333830643507285),(973,138552223965364),(980,846779546430947482),(981,117661972242521),(983,2031846),(984,8080547705979137286298),(985,136353804779609),(986,3357703786016606216247),(987,8523413693780588945577),(989,131406606549150),(990,1071986469458452675),(991,77078356174458872433131710),(992,215509513912350),(993,31133049908326391303356434),(994,15503679651),(995,1121523315708190921),(997,1720444884026351671),(998,9445872506202018709708),(999,572008835897294907),(1000,139104127639708),(1001,1148557009912447166),(1002,117659824545844),(1003,1148557009912447198),(1004,3383607),(1005,1062978719374139562),(1007,8781708649255677542556),(1008,1139541013624758459),(1011,15772475570),(1012,1153061708111732919),(1017,8154316667325106069658),(1018,1148548761293119647),(1019,194072191787100),(1020,31133049939862585220587543),(1022,76170997623371307947630762),(1024,9187325324955051434132),(1025,981902378725433398),(1026,70729171052474814881349786),(1027,131404995608734),(1028,77380587570806937269780660),(1029,1121518367436087446),(1030,11363757331797856657444),(1032,1121496924677259414),(1033,968391031363518614),(1034,314473646274547786197221392422),(1035,3137879),(1036,1040449725718405270),(1037,32342123319908009335046172),(1038,1711470121371525180),(1040,3383679),(1041,3137913),(1042,136903694655657),(1043,3416405),(1045,1866199586675567109017255218135060),(1046,824258248953872534),(1047,1139547609352446078),(1048,77380587561799738015039668),(1049,544757999817130445397331189810),(1050,127008760971375),(1051,986406529182982294),(1052,8438017250200515007395096481423410),(1053,210015244476478),(1054,140754200223945),(1055,140754200223957),(1056,136903694672053),(1057,136903627808952),(1058,3416445),(1059,3121529),(1060,1058466323385409690),(1061,1391679361644118066),(1062,208915598639163),(1063,1121500773102297238),(1064,140754199961781),(1065,15496400048881371873372),(1066,12215287865),(1067,9150639029325103300719),(1069,136903493492920),(1070,855787295844245658),(1071,207262103076920),(1073,3449209),(1074,5192928284427465011902608148193460),(1075,1121514519010910377),(1076,3383639),(1078,1153058408301519029),(1079,1585335794620129368),(1081,1040432131384615062),(1082,1071983720075550921),(1084,1153061707843297487),(1085,9482775008695249486006),(1086,1148521271623344282),(1087,1071983720075288745),(1088,572025877857525813),(1090,136903694672041),(1092,1720444884832018511),(1098,71939794188723605458084010),(1099,11585118262331840045082),(1102,1720444884831944759),(1104,4686036004055584063548),(1107,130857656180934),(1109,1720444882482847799),(1113,129208119943349),(1114,210015244476471),(1116,118761551593629),(1118,126457260343398),(1119,15436677288),(1120,1638568),(1122,10330847766005238112297),(1123,5152311451789907329214400867582106),(1125,8523224525002375504008),(1126,100067571908759),(1127,1387155418501259314),(1128,1711436586065559605),(1129,208915598762076),(1132,8523251546600273944726),(1135,12080996517),(1137,15705358435),(1138,208915598762044),(1140,9408767322481753350302),(1141,1396148323836420118),(1142,140204713124024),(1146,25233924184),(1147,127006882062499),(1149,12544200349672563974164),(1150,140754199945385),(1153,12544200349672563974212),(1154,1531274456948449353),(1155,11946778787),(1156,3468384250458863525943),(1161,25233924181),(1164,3137847),(1165,38387896201687616417316902),(1166,193520355475541),(1167,136903627710648),(1168,72241988714110318246510746),(1171,1071985917353828522),(1173,4612235509265148346428),(1175,1715941285204705374),(1176,4686036005156035477596),(1180,309521885453314471244692078612),(1182,1144045712696787135),(1183,210562785706072),(1185,210015244632123),(1186,1071983720075174051),(1194,1040453574143418569),(1195,37783433282876401110130710),(1197,140204713124056),(1199,15168135351),(1200,1711437685778645084),(1201,11363464597822077575204),(1204,1711437685778645045),(1205,117661166788694),(1207,1121517267924459668),(1208,102266796671027),(1209,126458065911892),(1211,1396148323836420134),(1212,1396172513293557801),(1218,139103053717676),(1219,1076488965346123938),(1221,126951526295938898330198060),(1222,9445872488058130366619),(1225,15906717853),(1226,1040435979809480854),(1228,8523251547150365376681),(1231,8191327264457543295155),(1232,1058450378654703779),(1234,1071983720075436227),(1236,208915598770267),(1237,855787295844130979),(1238,206716306907189),(1240,1071985919434350793),(1241,1540282755446382647),(1242,3121495),(1243,28413003779752412666306598),(1244,963886874127425559),(1245,12618144953603694714950),(1248,9335110951675620638893),(1252,1040448624059105429),(1253,1071985919434211494),(1255,69823804839829100253487270),(1257,175926021685301),(1258,9187518984687434784937),(1259,1724912746170343477),(1261,12215189561),(1263,130857387475139),(1264,1148549312391143611),(1265,12654718666383810674710),(1266,304561662667983292341269348374),(1268,15772180658),(1270,15772065955),(1273,1720444882952609847),(1274,15704498285),(1275,14094150241908870299742),(1278,210015244501051),(1280,1017936125225369795),(1281,1711496513744511068),(1286,11806479189566885912624),(1287,9187406390848056967318),(1288,1004421478052601992),(1290,140202699579566),(1292,139652608213087),(1293,119861129764959),(1294,1720475121737252923),(1297,981902380738797652),(1300,1544782505105088565),(1302,140754200207561),(1304,4686022485557973049397),(1306,1540370724900470966),(1308,1873567272162672734),(1309,11437553315291949621270),(1311,4686022481709682360373),(1312,117661972889689),(1314,76775312959224383389999305),(1315,12986931216290182438985),(1319,572017629775437850),(1320,128657827389637),(1322,274849892430181496961257136146),(1325,210565000028213),(1329,990909029164490907),(1330,37783433282875301598502932),(1332,75263712913305982071062686),(1334,13020618931),(1338,1040453574143320214),(1339,38387896242237607397441615),(1341,209463274078296),(1342,990910129817329860),(1343,1585318751786737685),(1344,12080865429),(1347,120960977551519),(1350,130857387614403),(1351,15772115107),(1352,15772082339),(1354,1144036915529965726),(1355,2031784),(1359,9187469458837173862555),(1360,14630772831),(1361,972889683188547720),(1363,1711436583984914485),(1364,12617996333166656921670),(1365,14228103261),(1369,13624737989),(1370,1396149973036736550),(1372,302086991662810618554680377394),(1376,990910129817362633),(1377,1387141674337476627),(1378,9187518980837935972488),(1379,11437233557518980341782),(1380,12215083159),(1381,1148544913002586302),(1382,1121500773102297254),(1383,1878068120326152227),(1384,1148521271623344298),(1386,117579473290159948114051094),(1387,71637488735172821102379162),(1388,855786745484386458),(1390,15503646883),(1392,990912328102273181),(1394,186923084324917),(1395,1121526613773295805),(1396,1121499123700572329),(1399,139101912670389),(1402,119860593516741),(1403,7527113854721228750996),(1404,1004406083547381919),(1405,1711437685778513973),(1406,11437553313642615029798),(1409,1387139475112869933),(1414,1139531116543770772),(1416,309521886043610281603397730324),(1417,76775276011683142622937256),(1421,579413671530262612657850040474),(1424,1144045709810909342),(1426,1071983718196175017),(1427,1711436583985127484),(1429,69520023853916902279889046),(1430,12819243180),(1432,1062978719441445059),(1433,1540281106246066198),(1435,1720444882751512638),(1436,186925366026293),(1437,12618144953603694714902),(1438,124830224987382533820768318),(1440,130306356609221),(1441,1540287703517159497),(1443,14362566807),(1447,75262569062031781549850772),(1450,66526292459580),(1451,12685025454),(1453,1720444884026613847),(1455,995399983804268701),(1458,15385134056557192298533),(1459,136901614280841),(1461,13020651699),(1463,1139515171880214698),(1464,140754199961769),(1469,130307363242181),(1470,124808261599429),(1473,9408668240539964170376),(1480,14020507397294648148076),(1482,208915598770235),(1484,103367843513966311968006217),(1485,11363464596172743024660),(1486,11363757330148522106900),(1488,115461049885351560631763038),(1489,6789212563826609037448),(1490,4686036004055114489926),(1493,107214464581781),(1495,1148520721598857277),(1496,229256563875932),(1498,855785096552456355),(1499,8781713157805590405283),(1501,11476992165),(1502,1540297599121809430),(1503,819753550150434983),(1504,1396185707164639270),(1506,1711436585125765173),(1511,98966986522773),(1512,1148520721666203814),(1515,69823804871354847736512678),(1521,616563659809352239834249511062),(1522,1135011022027194517),(1527,1884360),(1528,1376359),(1529,1884328),(1530,175930249535543),(1531,11806753976772442693684),(1532,7896062248644240621723),(1537,37783433354953788840624178),(1539,1396148323769294870),(1546,140201558532279),(1548,9371999958213174616116),(1549,999917329072120009),(1550,1135037410910306460),(1551,14020097521898660520021),(1554,1148544913472209071),(1556,119860459299015),(1558,76473265944734366996922555),(1559,71335294344902343740719266),(1561,139654889947259),(1562,93701122929993593387991102),(1565,8523287581994631192744),(1566,100066162565269),(1567,999919527357005975),(1569,9335124487216131555484),(1571,1135028614817333420),(1572,1135028614817333413),(1575,130306423758996),(1580,130857387475107),(1585,121510733455532),(1588,76472601789873624123146395),(1589,1139532216055341243),(1591,139101912670395),(1595,562999985361608760),(1596,1148544913472151727),(1599,1121513418693992617),(1600,1121518367436087494),(1601,136901614297225),(1603,8670969634171584471212),(1604,8523224525002509721750),(1605,1144052860528795817),(1607,13020602547),(1609,1148548761762881719),(1614,229256563884123),(1617,1148547112495603902),(1618,828758000290545800),(1620,828761849185075261),(1621,1040435979809628329),(1626,8523418197381021769911),(1632,9408915964910835785879),(1633,423388398456815669),(1636,7010587004609718722710),(1637,9408879927317589729454),(1639,860287595661549730),(1643,1148547113099706558),(1644,1540297599121809478),(1647,842270998262964375),(1649,846779546229661850),(1650,14363033689),(1651,1144050659156230239),(1652,139654890078331),(1654,15503605923),(1655,17047404639),(1656,113262516986039),(1657,1144052858179518559),(1659,113949892385623054010007612),(1660,16913350765),(1663,14361993299),(1665,116560716267582),(1666,70729097265500169176367258),(1667,102265185853589),(1668,139650460450984),(1669,11474712583442113970270),(1671,1720492713923526718),(1673,140201558532283),(1675,37783433413506081285931061),(1679,136351657132089),(1680,16913375389),(1684,1121496924677275796),(1685,8191345281054807646370),(1686,1139539363350675613),(1687,11585104751532957933594),(1691,918837140468826260),(1695,7158138430403755819156),(1696,824258248953856148),(1699,129207784456373),(1702,1058470717337813140),(1704,15168192699),(1706,8707921672961711890605),(1708,8707723493685574607012),(1709,128658296529007),(1710,1720475121737482334),(1712,115461049885353759655018590),(1713,999919527222878402),(1716,122608030015637),(1717,115461049813296165617090666),(1719,106663500767381),(1721,11585118260682169860122),(1727,139654017630367),(1729,1062978719843958959),(1731,954863182198333499),(1732,12214329403),(1734,846777347407683748),(1735,963872583362273338),(1736,1035930177400258623),(1737,1135023666812919866),(1738,106663500800151),(1739,102266662355071),(1742,102266662002749),(1744,572025879535517755),(1748,113811936993429),(1750,126458200129607),(1751,569511057762752311693304676501),(1752,8523251547150365376687),(1753,7896062248094149165211),(1755,1058450378587398298),(1757,4686036005156035461182),(1758,17047142463),(1761,1053942376886517823),(1762,14094366441079263150174),(1763,71335294344902343807885467),(1764,115461049669148541612539998),(1765,1144050657008746559),(1767,114857324863320493289979996),(1769,115461049669148541612515422),(1771,954863184950042678),(1772,15168135349),(1774,122610245099694),(1776,15168102581),(1780,1116991672023973949),(1783,1153060607593242805),(1784,130304208838818),(1787,67405768890801585246396594),(1794,4827755765672994872631162500858019),(1796,9371999958214516793416),(1797,999919528095088794),(1798,986405430275440794),(1799,9187406393047214530718),(1800,11585118262331840045098),(1803,8191340774156578226348),(1807,1071985918628880557),(1808,106397868761491648912392264),(1809,1058459174680486046),(1813,14094150240809358442548),(1814,11585253403306211369013),(1815,9335110958272690364570),(1819,116559172567189),(1821,8634067138824910356628),(1822,7010609527555859275949),(1827,9335110967619613073595),(1830,986394983572717723),(1832,1062978719844016332),(1834,9445872506752915439803),(1838,1058453127232397461),(1853,77077655112609079869554862),(1854,1711470121371779164),(1857,131407344877727),(1859,12080095291),(1860,846777347407716521),(1876,9187537021075908370600),(1880,138554371711148),(1881,9408911456362869244086),(1886,4686022481709682352181),(1887,14228349077),(1888,9445854479708478570680),(1889,1884259),(1890,11806817027163534458939),(1893,136903762043048),(1894,139652205330612),(1901,563001636642553915),(1904,8781708649257691013290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2458785 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12746778c3f1015 0x7442ac82ef091a 0x1e844f483791c3e 0x8fa160c79f007e) (w 0x12fc507833d18fe 0x1b41cb880b0776 0xb041308a910872 0x564233848718c6)) (q (w 0x33bc21087ce84c3 0x56423382610eee 0x56601f87a10e8e 0x9ec0a0829b0e39) (w 0x318c726879f02a2 0x76431189e9090e 0x34a20acca9102b2 0x93438e42618a3a))) (q (q (w 0x1a0c347429b870e 0x28a41a142c19686 0x1ddc38e82ef8e66 0x11a43c8433d8f06) (w 0x1e0c177877686ef 0x13bc278800a85df 0x10c440b8060870f 0x17242d6821680c3)) (q (w 0x50410185928863 0x10c421c85870bd2 0x5062d685c903ca 0x17a426688510e65) (w 0x1c742d684390eee 0x172410b85c90282 0xc645d241418b5a 0x1ddc2d68cf90ed2)))) (q (q (q (w 0xacc37242038282 0x34a42928041109e 0x1434101850f023a 0x1da46ad85590eee) (w 0x210420a824d03a2 0x16dc76542038282 0x80e6ad88410406 0x356c10bc4951181)) (q (w 0x2ae4300803c8863 0x165c3c1848107a2 0xc1c218810904a2 0x15ec24a8759085a) (w 0x7940a087691ab6 0xf63ca84e30406 0x8de3ca84e3046d 0x1e0c59d89b5183d))) (q (q (w 0x16b467c82370316 0x18c0a087690836 0x80c399803d0eee 0xe0420a80fa807b) (w 0x1b74340864507ca 0x1e0c1e88473164e 0x220414987470316 0x1c7402385ad0646)) (q (w 0x5043b485c9007a 0x1e0c2ec8768807b 0x1c7401e879f0066 0x11a425187ce81f7) (w 0x1344208747082a 0xcc3c1876901f6 0x184a07dc03d0f3e 0x13ac0a181cd01ea))))) (q (q (q (q (w 0x17cc30487050216 0x18543e088731022 0x18402d805d0636 0x11ac1eb841d0d16) (w 0x1d6437586f108de 0xae433587cf0eee 0x1d1c20a8439087a 0x15842bd804d1082)) (q (w 0x3ec25187950abe 0x1e7c01987831ab6 0x296c335405d807a 0x1d641a389ba80c3) (w 0x10e421e84db0eee 0x1e0c07d84a3082a 0x1a2c01e879f0066 0x3d637786a50dd6))) (q (q (w 0x26ec18c835d1181 0xf43cf80330f06 0x23143ac41418022 0x5043bb869712de) (w 0x1c7425184db0786 0xcc3c1846700ba 0x189c01e879f01f6 0x1bbc35286eb0d16)) (q (w 0x3d444287050022 0x1a5c3bb41419ab6 0x50421984210eb2 0x3ec07a88850022) (w 0xd1c1e341419ab6 0x1ddc21089bb09b6 0x1a940f7804112de 0x198c33286450d16)))) (q (q (q (w 0x1c140d880f90cba 0x1824159828f13aa 0x5040fe85d30cea 0x15ec233846f08d6) (w 0x128c3ca855f0ac2 0x1c7403087470476 0x1e0c6ad80fb00ba 0x3e601e879f0066)) (q (w 0x265404081251009 0x26ec02d844d0632 0x7643bb81a907ae 0xdf42828410824b) (w 0x2a3421c8ced00da 0x1a44092414183b2 0x135c35186a10d16 0x15ec0a087770842))) (q (q (w 0x1843a384a30ab2 0x356c07d805d0e3a 0xf43cf80330f06 0xce43bb40fb81f2) (w 0x135c10984210a1e 0x1bbc07a86a50b2e 0xb2c16685d30052 0x1d1c07c80fb0566)) (q (w 0x128c02e871d00c2 0x1e0c6ad85590af6 0x17601e879f0066 0x1ddc08880110d2d) (w 0x10cc21087690eb2 0x1866ad85c90856 0x71c361805f0505 0x193c3528603148e)))))) (q (q (q (q (q (w 0x1bbc37887590e8e 0x357434b804d0dd6 0x444113801104a6 0x157c2b0857b1086) (w 0x18402e87330f2a 0x1e0c2e48d5b0946 0x17e01e879f0066 0x356c2ac84c11181)) (q (w 0x1f3c3a340f580be 0x3d40b0871d009a 0x128c02f876908d2 0x1e7c01987830b92) (w 0x1dda01ec061007a 0x174399803d0952 0x1d2c41f8d02807b 0x1763e982b30bce))) (q (q (w 0x17e3b484690471 0x17c21e82c10eb1 0x93c3a3850f0f1a 0xbbc1dd82cf0426) (w 0x1c7402e877703ce 0x164c3c0803f0f06 0x16443e982b30fae 0x13a437f405d8bce)) (q (w 0x1da428783d10f1a 0x69c0f3883f080e 0xb6407087330e0a 0x13442882510e8e) (w 0x16442c9822700ba 0x179c3eb87d30f02 0x16d202ec03f0f06 0x198442286570a46)))) (q (q (q (w 0x71c6c4828717ea 0x2ec433040618e66 0x1e7c01f878308da 0xf43d0855900ba) (w 0x158a070c57b0f2a 0x137c30e8c030d2a 0x1843a381d30b16 0x1e5402e879f08da)) (q (w 0xfc3c1857b0ab2 0x300a07ac03d0f42 0x1ad42a5856709d2 0x129430a80210c12) (w 0x1e0c23680f50942 0xb9414b8295007e 0x8c407082e9031a 0x1e5402e879f0e66))) (q (q (w 0xf43d0857b0ab2 0x1b7438c878c8043 0x230438285af0d2e 0x210c1288b6719f2) (w 0x8c401083d10ed2 0x11b439983150eee 0x15643ca805d0f3e 0x1e8401f87830af6)) (q (w 0x20c2284021807a 0x386307881b0c62 0xd8c219860b0ced 0x38425286bf09ae) (w 0x1b8435286d70cd2 0x1afa070c46d0b5e 0x63407084a106ca 0xb941748295052e))))) (q (q (q (q (w 0x11b42d786e30c06 0x842c281cb19f2 0x11b439980610462 0x15643ca805d0f3e) (w 0x1e8401f87830af6 0x23a427b4021807a 0x2d9c2c581f50d2e 0x165c3b4875906aa)) (q (w 0x105421584330786 0x1fdc0e984d709b2 0xacc2f2849d098a 0xc543bb87f50042) (w 0x11b439980610e8e 0x1743cf803f0f06 0x1e842bd85590f2a 0x10244274021807a))) (q (q (w 0xdda030cc93059e 0x280c36e80e18d02 0x210c21d876900c2 0x1e7c01f878308da) (w 0x15ec2ac879500ba 0x2104126803d0f42 0x2ebc3a340618042 0x148404082050b6a)) (q (w 0x2114348844b089a 0x127c1eb84d70d42 0x210420a80610eee 0x1743cf846d0042) (w 0x1e0c2bd85590f2a 0x8601e87a1007e 0x156402e803f0b0d 0xe8c56a863e80c3)))) (q (q (q (w 0x135c26c81b300f2 0x94c0b2849d025a 0x193c35286030bca 0x1b8437182b31086) (w 0x67c32887690dba 0xaf4149864711a2 0x11b439981bf0456 0x1e7c38e803f0f06)) (q (w 0x84030855900ba 0x15ec3ca803d0f42 0xc0c67c816880f3 0x10cc1e1875906be) (w 0x127426f84d709b2 0xa6c6418c9312be 0x2ce43b488430872 0x1b8435586810d4a))) (q (q (w 0x18403c88d10dba 0x1e7c23680210e3a 0x1e8401f878300ba 0xf42ac857b0f2a) (w 0x21e4203857c8043 0x179c3eb87d30f02 0x19641fa403d92b6 0x1e7a02ec43912de)) (q (w 0x18634086dd0b5e 0x1f5a03cca8d0985 0x5e459640f58776 0x93c4658589043a) (w 0x3e6562887f023a 0x1f4a07dc43f1109 0x32aa092c7d702e2 0x1444cc41418326))))))) (q (q (q (q (q (q (w 0xdea0a1c193049e 0x58629f85430772 0xaa40ab87df0d89 0x15644ef416583a6) (w 0x1044066874082d3 0x21420b8c4391902 0xa341a6418d8bd2 0x1ccc37b87768327)) (q (w 0x30cc0c58210833f 0x173c0c985d0834f 0x6a61428e7c8327 0x6c63bb84a90e65) (w 0x20f40c681b38f42 0x391c161418d8bd2 0x5820e5ce4d08c6 0x34fa0b0c00909ea))) (q (q (w 0x2dc05985b906f2 0x7d672a85c083df 0x70e0fa8c6b0385 0x73627381cd0c35) (w 0x255440c80cd045d 0x34ac52884628407 0xc345d583f4840b 0x112c0018aa88423)) (q (w 0x84e27685488007 0x1dda115c23b03d5 0x203406c84f90bde 0x104233896f0476) (w 0x190c708822b0c12 0x7040b1828b0b3e 0x195c15c88970142 0x21144b48afb070a)))) (q (q (q (w 0x58e46787688143 0x704321828b0142 0x8ae55387828143 0x8ac01f80a10f41) (w 0x211411540a1908a 0x3646b9422b807e 0x7045b28449074e 0xa2c2d98bc50cae)) (q (w 0x1e7206cc8450b3e 0xa2c4b180a10486 0x364306422f8c86 0xa2c2d9838508ee) (w 0x21145e2816d0b3e 0x208405340d9845e 0x3dc0a386c7010a 0x1844318863d00fa))) (q (q (w 0x70412180450bf2 0x8bc0b686570c86 0x167c14585b3070a 0x2b0c4728845178a) (w 0xa2c3ce80d90486 0x1e840508643108a 0xde45b540458456 0x2161d084d680fb)) (q (w 0x2863c189bb0eed 0x29b406cc30d07e1 0x51e2d085d281ef 0xe920b6c051139d) (w 0x179c5b8422b8452 0x8de0ec82aa845f 0x1a042f883d10e15 0x1c744298939055a))))) (q (q (q (q (w 0x1c3c2cf81bd050e 0x162c6a3829910aa 0x1fd415982dd0e8e 0x21d450a861f19ae) (w 0x142401f803d151a 0x100a01ec4ed0ad2 0xda4396842113c6 0x160c2c0859d0ee2)) (q (w 0x90e21089b68473 0x3d628480f50249 0x2792092c49f0485 0x1cdc03184210462) (w 0x1cb2141c77b0696 0xa0c2ce82390462 0x11b418a87768473 0x13b443f856d007a))) (q (q (w 0x151c04e42838ad2 0x1a4422583611352 0x108426b86a1108a 0x200c100872b08da) (w 0x3d401f82390506 0x142c085856d007a 0x13b443f85090632 0xacc66b42398ad2)) (q (w 0x8ae121822b093a 0x1d1c1158dd90e2d 0x1dc41b4872d08b6 0x15b401e803f0472) (w 0x142418c850b0216 0x8ae2b484ed10fe 0x24243908dd90e8d 0x1cdc1eb8421024a)))) (q (q (q (w 0x8ac3bd87870696 0x42c2848319007e 0x15b443f850b007a 0xf6276856901ea) (w 0x3d646f8df10a7d 0x4963e582010b9d 0x21cc5eb82db03f5 0x74408e8cab0496)) (q (w 0x8e623487608457 0x1dda121c0c50821 0x141c10e42838f6a 0xc743c642218442) (w 0x192a142c6eb0d16 0x1dcc3bf80630846 0x145437d428b8eaa 0x1c541eb8716851b))) (q (q (w 0xa5e14882e4852b 0x1c5214dc59b0ee5 0xaae3b8876115ca 0x100420b82bf03b9) (w 0x127c01f878483bb 0x2f9215ec77919ce 0xfdc57c836f18de 0x8c631815b150e)) (q (w 0x7bc00e42c18012 0x9dc56c83731b6e 0x241c1be41ef812a 0x9408b80cf04fa) (w 0x2a1a08bcb6b012a 0x33c0668df703de 0x6ca0f7c11716d6 0x2a3c69f83eb081e)))))) (q (q (q (q (q (w 0xfc08b82cd0196 0x117c5b58e0b15b2 0x16ba08bc09503de 0x7be26581b393ea) (w 0xfdc16080171755 0xb6621e88c08583 0x7b46e58de91141 0x7b63d282bd0f46)) (q (w 0x10543d9846701b1 0x218c422858d0366 0x2692181c6eb0dd2 0x1ecc68b431b8b12) (w 0x51c2ac82350636 0x33a41cf8ba11b92 0x345c39141479a3e 0x33a4181814708fe))) (q (q (w 0x26b20a3c1ed1a3e 0x1dec3d385d31046 0x51a11ac72101e2 0x7b4674823513ea) (w 0xafc0208288828f 0x105423f86cd07ea 0x6cc36e88630b1a 0x117c23284670d0e)) (q (w 0x51c24e8cf30402 0x45c04a8025037a 0xfc0f68d1f19d2 0x218c36a858c828f) (w 0x8d2100c1b30dba 0x117c233820119e6 0x7b40a38805019e 0x2404a80231a3e)))) (q (q (q (w 0x51e01f8ce9022e 0x7640f6c2cd1009 0x2404a8023028e 0x60c57c4147822e) (w 0x2a1c63181511aaa 0x45c09f837909e6 0x1c7c6e58956827f 0x8b2100c7350f46)) (q (w 0x1f640d9872101e2 0x23d436486c7108a 0x103402d84150402 0x377401f8ce9106e) (w 0x119c17f895f0046 0x377422f846502ba 0x45c04a8023028e 0x57464040f1827e))) (q (q (w 0x5a459e41479bba 0x35406882b31b76 0x6cc36b8149087a 0x257c03a84cb13ea) (w 0x574233848905fe 0x33a408b845f08ca 0x3c40a3803f0f42 0x5260118095027e)) (q (w 0x9422a86870581 0x20d20aec13f022e 0x49e02a839f024e 0xc0436b83411042) (w 0x2a1c23383e90366 0x9421e84cb02ba 0x5d424e87a119d2 0x162401f80f1028e))))) (q (q (q (q (w 0x8c0a480cf100a 0x45c004813f012a 0x33a40938ba082bb 0x7ba093c03f0f42) (w 0xfc20b4cce908ce 0x1ba44228169040a 0x20142c4815d024e 0x52424e80cf02ea)) (q (w 0x8c01f80f1028e 0x4fc08b8009012a 0x117c0ba80a281e3 0x3c42d684870066) (w 0x4fc08b8009012a 0x119417f858a8147 0x28c0e98805019e 0x25408b8009027e))) (q (q (w 0x7b401440098046 0x334466409583b2 0x33e71587228147 0x3c645a891915f9) (w 0x1e0c399846d0629 0xfc38b41178eee 0x12a4111872308da 0x4fe2778152824f)) (q (w 0x52638e8d8905dd 0x54e38684a90e29 0x4a0aecd591c79 0x1dda04bc09718fe) (w 0x2c1f9416983d2 0xb3c6d9887c83db 0x80600d855c83df 0x306a078c10d01e1)))) (q (q (q (w 0x2be4267410d898a 0xdc3598dac840b 0x76e0ed8220845b 0xeb2110c66d0c31) (w 0x8c0f3407180e2 0x81c5b54235804e 0x25e56e80968513 0x1c61ef807112dd)) (q (w 0x4e609c81790275 0x2614243814f02c1 0x31a4220413b891e 0x123c4c2848718de) (w 0xcc425f866682f3 0x1f416142c192aa 0x121c32d808f15c2 0xb0e0258a1880fb))) (q (q (w 0x14da177c5750f41 0xc061278c790286 0xb3c43e873d109d 0x2ac06243038796) (w 0x8c1698804862b 0xc6e11a85e48047 0x4218ec2cf0aa5 0x332c34b85d7164a)) (q (w 0x3fa191c3311902 0xdec2a040ff8342 0xd2e2bc8a3a868f 0xe600a82130071) (w 0x11d41f2809f0899 0x1ba434886eb0d02 0xf9418280bc8427 0x1a2c41386eb1206)))))))) (q (q (q (q (q (q (q (w 0x6346cb40bd8d12 0x20f201cc18b0072 0xf44425434d8bd2 0x20aa0b1c76902c6) (w 0x23f438e8e87008e 0xc1c31687a10bce 0x71c23483d10eb2 0x8c415a8c770f3e)) (q (w 0x27ca1aac3e10e9e 0x24721aec4a3127e 0xd7e251870d0aa2 0x6a40c6818b0b0d) (w 0xf840d3847b02d2 0x16b41a687a10b5a 0xd36352891c8353 0x1e8425183638dde))) (q (q (w 0x62c73e436588f6 0xda62d683e1034e 0x21141b483650f05 0x1c9a1b2c47b0dd2) (w 0x17f44824381916a 0x11ec2518381084e 0x29521c0c3650f42 0xa1c12f825d013e)) (q (w 0xf8c1f3858507aa 0xc1c26a814b014e 0xd942d681a7084e 0xf840c583d90e8e) (w 0x1b5c32a86dd0d02 0x1e0c1b486e10d4a 0x11ec3d081a90702 0x62c7628746814f)))) (q (q (q (w 0xda43718603014e 0xf8423d83810f06 0x24bc0d940a78352 0x27c041414b8042) (w 0x543a241a9805e 0x1b7434083e1021e 0x63c217861484bf 0x2084350898b1112)) (q (w 0x1d1433e88270d02 0x16b40d3847b0f1a 0xf8400a87830946 0x1d3c08787590f42) (w 0x97c4b085b302de 0x69c23d824f123e 0x29c3d085ad07c2 0x97e468871c82df))) (q (q (w 0x11ec2d683e1034e 0x1a040bf8744850f 0xf840b782870dba 0x1e8423d8da082df) (w 0x62c0a687470042 0x16dc3d084a30f06 0x5fe05383e102de 0x69c23d814d0295)) (q (w 0xf842d685b70f42 0x52e0b7817f014e 0x9340a5891f17dd 0x11e20a5c0a702de) (w 0xacc427805b017a 0x1e840d3847b1a1e 0x6b43c18169014e 0x1ddc20b83e1002a))))) (q (q (q (q (w 0x1ddc20b893f0b5a 0x2f60a5816908f6 0x14341598525109d 0x69c12681d10ba6) (w 0x2f405381690f42 0x2f60a583e10b5a 0xf2c0208cff07c9 0x1a0442285b304fe)) (q (w 0x290405e86eb0dd2 0xf840d3847b031a 0x322c0a580a70b5a 0xe42c340bd8b5a) (w 0x16b42f48591087e 0x1e84053814b017a 0x1b745c8403987c2 0x11ec1f085f10d02))) (q (q (w 0xfc3c1859d07a2 0x214438e40a78072 0x1fa44fa843b014e 0x1841bb40a78072) (w 0xa465189f500c3 0x87403784090232 0x167423d85ad043e 0xe421d803f0f06)) (q (w 0x34fa037c0a70b1e 0xf9438e8041055e 0x86c34083330be2 0xb5c73e8ca50dba) (w 0x16b403782cf05aa 0x16741e8847b07c2 0x2e0c20a803f0f06 0x29c2c7843b0026)))) (q (q (q (w 0x1a042f8406f8072 0x7440ec871d10a6 0x1bc46040a787c2 0x11ec2d6843b014e) (w 0xe401f878307a2 0x29e2ce825e80df 0x1b7405ec6810e89 0xfc3c1847b014e)) (q (w 0x52e42080a78072 0x934053406f80de 0x2fe443e414d8b26 0x1b9c13f81d9059e) (w 0xc0a0b7c03f164e 0x39f4593816f04fe 0xfc3c1859d08f6 0x5342c7803900de))) (q (q (w 0x52c20a8a7b0296 0x1be23d806f02d2 0x104a0a5c34d0dc1 0x30540a6c3390b62) (w 0x28540cd8c150ae6 0x3a4667416f8a06 0x142c5df858a81d3 0x10ec221417f8636)) (q (w 0x129a0cdc0111182 0x10ec198840d0bae 0x11ec03041a7907a 0xfc3c1859d0b5a) (w 0xe40d3803d13ea 0x52c0d940618336 0x1e0c2ce847b0297 0xf40308169007e)))))) (q (q (q (q (q (w 0x3a4285419b8072 0x52c2b484ed02fe 0xfc3c1859d08f6 0x1840b4806f0072) (w 0x1a8448e40618336 0x3a60b4847b104e 0x135a0a5c06117e5 0x24aa0bfc3e119ca)) (q (w 0x1040a5880104fe 0xf8467280e907ca 0x1e0c2ce83d108f6 0xe40e98169007e) (w 0x105c3a440e9814e 0xf443c687770e66 0x3a43a3803f0f06 0x1674037806102d2))) (q (q (w 0xe601c803f0f06 0x2fca037c06117dd 0xe4037843b104a 0x4f201cc061014e) (w 0x18607a853d0cbe 0x55c4d0879b02c1 0x126405687f280df 0xdd467140a7872a)) (q (w 0x30f456483f307ea 0x3a601484cf081e 0x10141f980a707e9 0x4f60df8ac6814f) (w 0x22720a5c5711429 0x8cc15f867109a6 0x66e0e887e682c3 0x121c03e85bd1661)))) (q (q (q (w 0x69e129885a80fb 0x229a10ecc8f0551 0x2dac0e5425f8ad2 0x1f60e1848700fa) (w 0x393413e86071c45 0x72e0048b3116d6 0xfcc188804f0039 0x86c5eb428787e2)) (q (w 0x127470b8a18855f 0x20842e98c3485ab 0xb5e36e86d70c9e 0x19c10480c30391) (w 0x1e4c01f877e80cf 0xbc04f86168413 0x9746978191017e 0x1984322865703d6))) (q (q (w 0xbe14081c10cc6 0x1a4a04fc1f707e5 0xc5413e40bf87b6 0x7de06c81ec8323) (w 0xa1a12cc00b04b1 0x32401140d981b2 0x5e624881788047 0x97644a81511309)) (q (w 0x16ec12e42878b8e 0x71405f425d8386 0x13d45db40bf8f86 0x2bbc2a68418838b) (w 0xa440f54303853e 0x135c30480a5060f 0x172c53f40a58706 0x160c148829703d6))))) (q (q (q (q (w 0xa5e11e8b028523 0xcf218ac98501b1 0x93c16c4333857e 0x69219cc5930b22) (w 0xf5c3bb41a58bce 0xd363c18081089a 0xf041e6843d0421 0xbfc1a68ce3012a)) (q (w 0x5e42c584f705fa 0x119c2df8491091e 0x132424b81d9009a 0xce46e286e90d22) (w 0x69450c857b0f42 0x2eac1fb40958066 0xd362c582f905ff 0x112c182866f0e21))) (q (q (w 0x11a41fd8905089a 0x1a0434586910936 0x2d6c37586e90426 0x286452087770c96) (w 0xf843c183d10b46 0x1e7c010804d04b6 0x43c46042138072 0x43c1d942138426)) (q (w 0x1bbc352817e860b 0x843bb846916b6 0xf8410983051432 0x2f4375417f8f06) (w 0x8402685a30b9e 0x1da43d087830946 0x84e01c8768817b 0x5fc3b043658f3e)))) (q (q (q (w 0xacc02d87a1083a 0x2754644841517a2 0x8dc0878885023a 0x93c0c5878303b2) (w 0x179c0fa81a482ff 0xdb41a88c2c846f 0x31bc5ab8ba30792 0x1e0a1b4c5c70542)) (q (w 0x20405c437588d2 0xdd41f2844d0082 0x1a441b487d10fc2 0x34c37586e90d02) (w 0xacc1668d0f1c1e 0x1c0c12781d9043e 0xf443d085a3009a 0x221420a87830ed2))) (q (q (w 0x8dc0c58a19017a 0xd9407d849302fe 0x1e8420e87768173 0xa41b8806881a7) (w 0xd441a98369185a 0x6dc5d18c6f0fc2 0xacc5da89c104ee 0x93c3c181d901a6)) (q (w 0x221420a804d0e06 0x5fc0c58237017a 0x2e45a3805b0926 0x2e8a05cc36501f6) (w 0x2e8a069c2a116ae 0x196c2e380170cbe 0x2e448f801301a6 0x124c0bf8237017a))))))) (q (q (q (q (q (q (w 0x93c3818365009a 0x2f646080b98316 0x13cc299808b04f5 0x2f41828bf281f7) (w 0x1d143b440b98172 0x330a05ec6eb0d02 0x1e0c3b4871d02d2 0x5fe0c581ad009a)) (q (w 0x5fa166c5e70119 0x18d205cc3650172 0x5fe3c185a30c96 0x2e42d685e90671) (w 0x27a4547806c8673 0x4545f9435183b2 0x93c0ed41238246 0xce43cf8bf3006e))) (q (q (w 0x48e3e281230172 0x5440c2815d0371 0x13da0aec2a10a9e 0x5c0ae81858422) (w 0x31fc21e8107062a 0x2e40ec858b009a 0x5764428bf2820f 0x2541a682a31a59)) (q (w 0x7642c5804d09ee 0x1c0c06940958172 0xe3c1e040d3809a 0xa41fb855906da) (w 0x1a46b7817f06d6 0x34c595805b168e 0x132420a87a118de 0xcfc0e1858f0026)))) (q (q (q (w 0x41c0ec809513d2 0x10e419c879f0246 0xfda034c0b902ba 0x196c2e3804f16f6) (w 0x27a4083858b00d2 0x48c0ae8439012a 0x2e419c879f03b2 0xacc49f8d0e80d3)) (q (w 0x1a423389851382 0x105421c8a19012a 0x168c05c81d902ba 0xce43cf87830f42) (w 0x24fc5ad40698246 0x5d454a40958946 0x34e036880b0822 0x13bc20a84210eee))) (q (q (w 0x1b4c0ec81230b16 0x34a083c0b900d2 0x1a427786d30872 0x2e40ec81230b16) (w 0x1e0c083809481a7 0x34c3bb84670f42 0x25603486d30042 0x163c2e38265043d)) (q (w 0x34fc21e80e316f6 0x7642c583f307ee 0x25c16c415d8172 0x1e7c05c8069009a) (w 0xc54460417f8672 0x25c091817f0542 0x1e7c02680b900d2 0x5dc58d40978672))))) (q (q (q (q (w 0x25c2e3827b04ee 0x192c02d815d1502 0x34c3bb8095020e 0x1a436984ef0042) (w 0x1e7c02681230b16 0x7643d085a30672 0x26540ba40698f06 0x20fc2b987bb041e)) (q (w 0x1f4c16682370386 0x25616780b90bce 0x25e07381911355 0x34e74180cd1925) (w 0x1014069896f00e5 0x2e40ec8097159a 0x1ce0348095059e 0x2f8c05583930009))) (q (q (w 0x1cc11280991356 0x1a416781d90f8a 0x17841be87ba80e7 0xfdc2c782f9011a) (w 0x87c20280a712de 0x162c04a82cf109e 0x23603480b903b2 0x2b6440289870635)) (q (w 0xf7a04ccb4704fa 0x23404c806d05f2 0x2e40ec80730b16 0x7ba039c069059e) (w 0x24c5be81290f36 0x29c4b783f7087a 0x162c3f38ea9080a 0x7640398095059e)))) (q (q (q (w 0x1ba046c0b900d2 0x2ac66f884f183a 0x26846db81570ade 0x254039808d063a) (w 0x1be03482cf03b2 0x268427a81570ff9 0x2b3404b884e80e7 0x23603482cf03b2)) (q (w 0x12049c0b70561 0x24c43e8393015a 0x80403987c5011a 0xb3c05c81d902f2) (w 0x56a039c06f00d2 0x8940d081290fce 0x2b4443e80ad018a 0x2012046c2cf03b2))) (q (q (w 0x9f40d081290fce 0x24c566884f018a 0x764100808d016e 0x1cc0378069059e) (w 0xa8433d8028811b 0x26140e183bf0046 0x2342f387d3059a 0x2e40ec806f00e6)) (q (w 0x692011c069059e 0x275405c85e70386 0x1be03482cf0046 0xfd4039c4151255) (w 0x119c05b8499072a 0x23613f87830b3a 0x1054236859d1255 0x21f413f808d07e6)))))) (q (q (q (q (q (w 0xd446ca8d6f02d2 0x87c05c86f913d2 0xb3c0ec8023049e 0x1e0c037879f00d2) (w 0x5c055811e80df 0x87c0378805018a 0x8c12787030df2 0x8e0ec8069059e)) (q (w 0x393417e8a69168d 0x245da821f100a 0x8c0ec80b90b16 0x3832034c703049e) (w 0x1be10d8b470272 0x1d5c376813509f5 0xd2426d408d9c12 0x3634079808d09f6))) (q (q (w 0x3934132834d13ea 0x111c1f08607011e 0x5a420a839d09be 0x12407580330f3e) (w 0x2cf434f86a90b16 0x383c009806f1912 0xfc3d081d90012 0x93c01188430b2e)) (q (w 0x1a415980b918fe 0x2ba44698dce8093 0x1b5c024846718c6 0x4c0378c89167a) (w 0x383c03482b31086 0x240ec8c7f049e 0x1e7c01f87a10172 0x22fc024c0230066)))) (q (q (q (w 0x7646d8880480d3 0x7e00f81b280df 0xa4303808d88ce 0x393403782b30596) (w 0x2403484f109de 0x2e42c5803f0f42 0x1e7c0b4857b03b2 0x2e442180230066)) (q (w 0xeba034c0b910b6 0xa469f860707de 0x393456c82cb042a 0x84464181d90012) (w 0x10f40118137002e 0x1be034824d0172 0x854508840f1a1d 0x320c3d082b319e2))) (q (q (w 0x119c0d986d71042 0x1bc5e7857b07e6 0x93421e8137002e 0x1e7c01f80690172) (w 0x145a049c0230066 0x1f0431d81450a4e 0x61c24684af095a 0x306c70280290ab2)) (q (w 0x9d45a3827f02f6 0x96c13e8df7044a 0x12426f87a10012 0x1f1406b89f502be) (w 0x1b7c35880ef01d6 0x162c1f984670366 0x1bc5e7857b03b2 0x93421e8137002e))))) (q (q (q (q (w 0x1e7c01f80690172 0x1be04980230066 0x181c2338169003d 0x15ec01f87a1028e) (w 0x22fa00fc0330f3e 0xd3431c8e4d11ee 0x2a0402e8169011a 0xb2c014801f011e)) (q (w 0xfc3d080090566 0x15ec0ec80b90b16 0xcc3cf806f0092 0x7e034824d0046) (w 0x3ac72684ef117d 0x1740248b47044a 0x1a4126801f080a 0x76405c858b00de))) (q (q (w 0x38ea024c0230066 0x10140248ad918c6 0xcc034824d003e 0x7e01180b903b2) (w 0x212438e8a3f0eed 0xacc014827f053a 0x2b641b5859904f6 0x318c726879f02a2)) (q (w 0x188c5488487090a 0x243d0801f13d2 0x76405c8023007e 0x174c0358168803f) (w 0x9fc2d986d71042 0x119c6318e1f0f62 0x2a3c03e879f0b32 0x79a011c03f0f42)))) (q (q (q (w 0x1f4004803f00d6 0x2c84011845f151e 0xacc00f810505c2 0xfda011c009007e) (w 0x1ea414e838b0712 0x15bc59040498a76 0x1504627829c80d3 0x98c5a7406b8f52)) (q (w 0x124034806b02a2 0x37642808d3f0196 0x74c4f4801f151e 0x1ae21c86208093) (w 0x7c03482d31afd 0x54a037cd5109da 0x5a416b846d11a2 0x1f63c187a10b46))) (q (q (w 0x1f421c82dd01d1 0x12401182b30f3e 0x1f600f810516d6 0x68c67187e10a81) (w 0x196c1318540811b 0x32c6a6804f0fa2 0x38bc4c2808d0052 0x2dac00f810500fa)) (q (w 0x70a046c06f1aa2 0x1dc69f408f8bce 0x150460e804f0127 0x2dac024801f04c6) (w 0x23404782d300de 0xe6c1f68590812b 0x1dc69f804f003a 0x24c1f58590812f))))))))) (q (q (q (q (q (q (q (q (w 0x9ec0a88533012e 0x1d2c2ef83b1012a 0x1bc6a88b6b003e 0x23416982d10052) (w 0x161c086805c80df 0x1f5414a812680bb 0x35bc15d880b0e2a 0x1674399805d0082)) (q (w 0x17623687830f3e 0x23c3cf806f0bb6 0x23416982d10052 0x1240118783003e) (w 0x30a4206406f9aa2 0x1f43cd82d1142a 0x14ec13d80490046 0x10e45b58d5100de))) (q (q (w 0x16fc1c483de811b 0x9ec04681c318de 0x2dac6a8806f0a76 0x54c3228b9a811b) (w 0xfdc42a86eb0082 0x1e841c485a31a1e 0x70c0478c6f0b7e 0x9fc3c1801f0e66)) (q (w 0xdec1db805c8127 0x24c3cf807d0f36 0x1bc29d827b011a 0xacc00f8b6b1aa2) (w 0x17602480230f06 0x1be37786a510dd 0xacc03ec01f0679 0xfd2011c0490046)))) (q (q (q (w 0xbdc17d88b90e86 0x10e416e80690a8a 0x27a4279826d0046 0x2a3c024801f00ba) (w 0x2bd41c583f68047 0x2a8407e404986f6 0x740c081ff0e3a 0x1242a08547189e)) (q (w 0x1e7c1328d130f42 0xd404580c700d2 0x9bc4f48a8f1c9a 0x12600f802304e2) (w 0xfcc1fb843d124d 0xdb4627854080bb 0x22c72680490932 0x7c063806900ba))) (q (q (w 0x2a3c13789e9006a 0xd1a024c02304e2 0x23c3e8848f020a 0x22c034805d0092) (w 0x27a45478e4d006a 0x8c1378271018e 0x126402e4023803e 0x8c00e85891382)) (q (w 0x1b6c24c83f68093 0x2d7c0248d511886 0x1502024c02300ba 0x17402483990716) (w 0x2eac54087308093 0x12401181d316d6 0x27a401a827c80bb 0x154c024805d00d3))))) (q (q (q (q (w 0x393413e40498046 0x3b845b5405d93d2 0x154c024805d0b12 0x9cc4f440498046) (w 0xa41db86070f16 0x5440048c8718c6 0x171c2c3408d82aa 0x9ac5a78533011a)) (q (w 0x544045801d00d6 0x162c4f480350092 0x161a049c0230aa6 0x2d3c0358093130a) (w 0x22c01a826b003a 0x154c4f4808d02a2 0x1c72049c0490046 0x1ccc020850114ca))) (q (q (w 0x119c13f89e9003e 0x1e7c2ce809304ee 0x2343c18151130a 0x25602480230aa6) (w 0x25e1eb86330801 0x1ac1fa816900e5 0x1e7c1ca859d012a 0x119c05b8985003a)) (q (w 0x124046878302a2 0x24c13b827f0aa6 0x13943a940738046 0x25415f841c812b) (w 0x1e7c2ce801f0e66 0x1dc06685e50f42 0x7c20a815100b6 0x154c024808d0f06)))) (q (q (q (w 0x25621c81690046 0x25469f85010261 0x8c2a989e90126 0x163c0998b12812b) (w 0x1f4c0e18b5711be 0x10f40098095009a 0x13b409581550872 0x9dc024801f0b16)) (q (w 0xa204ac0230126 0x132406a83c101a2 0x14ec04681550fa6 0xfc45be838f0126) (w 0xcfc1f98d6f009e 0x54404a80d900e2 0x7c03989e90092 0x8c2a9858b09da))) (q (q (w 0xfc406c8b7d0f36 0x9dc039809503da 0x5444f4858b0126 0x13e01185530092) (w 0x1e8450d80fd0e39 0x1e7c36d8a010bca 0x8c2a9808d003e 0x13c5b581d30b12)) (q (w 0x2fca039c0490a8e 0xfc4095858f0266 0xc9c17a83350026 0xf0418683cc8127) (w 0x132407a8093040e 0x70c12e854d036e 0x54400f80730fa6 0x8c2a9808d02aa)))))) (q (q (q (q (q (w 0x99c5b581d30b12 0x1ce0248535009e 0x163c0308c3b17e5 0x4c06880af07e6) (w 0x70c12e84c9063e 0x154c046801f0fa6 0x99c0e985890046 0x554039802904e6)) (q (w 0x81c187801d061a 0x2dac024853502a2 0x13240684061809e 0xc3403081d48127) (w 0x13c5b58589040e 0x3ac2030c0490a6a 0x155a04ac04902a2 0x2541fb8bab0032))) (q (q (w 0xbd402481d302a2 0x2560278b6b00c2 0xfdc057831f01a1 0x1f4c12e87d10992) (w 0xa403082f5012a 0x2340aa801f00e6 0x2dac2c480230aa6 0x124027827304ce)) (q (w 0x184143858680c3 0x74c0118553011a 0x186024804f04ce 0x1ef41b888b90039) (w 0xe6402b40738a7a 0x25617a817080af 0x7445c8099861a 0x18421c807300ae)))) (q (q (q (w 0x544027858916d6 0xd5a024c01f0092 0x802027c01716be 0x10e417a840d08ae) (w 0x743e88a9f0d0a 0x37646a88279009e 0x14ac02b852f15ce 0x13e21c80490046)) (q (w 0x35543ed82fb0485 0x9d413c858916d6 0x17424c405782a2 0x54400d8a8f04d2) (w 0x10e402780570542 0x1f6c24c405d8046 0x6c02e8ad916d6 0x13c02b82a102a2))) (q (q (w 0x355202ec0230872 0x1862c48b6b05ee 0x1741f8896f00d2 0x2a3c21c802302a2) (w 0xdc46e3405d809e 0x1a601a89e909e6 0x1ce4f481d31755 0x2ae02e801d00d6)) (q (w 0x2de5b589211aa1 0x7403580690156 0x2a3c024802300ba 0x6404c404f809e) (w 0x2da02ec4391172 0x2a3c027805d0116 0x13e0248023003e 0x176027801f00e9))))) (q (q (q (q (w 0x1a62b7811b0b21 0x173c3bb82850df5 0x132406880290ad6 0x167402e80690f42) (w 0x2614058879f02d2 0x1ccc45c83f3061a 0x5c0278559003e 0x150c04687831b06)) (q (w 0x8c02480b709e6 0x344403405d951e 0x22e1f480b10512 0x171c3cf806f073d) (w 0x1e842648a190116 0x27a41338d830ab2 0x2a3c2a1808d0f06 0x13cc02e831f082a))) (q (q (w 0x7c0118049016e 0x23c2c3405d809e 0x13c2a1808d00ba 0x27a40e984f3151e) (w 0x1760118049016e 0xbdc29c8b5f07ed 0x8c02480b700ba 0xa42b4809280bb)) (q (w 0x22e41de843d0682 0x2dc4f4804f0512 0xa2a037c0230092 0x344014856b051a) (w 0x156439987a10992 0x1a43cf87830b3a 0x14e4037830d07da 0x72c2e3831f02aa)))) (q (q (q (w 0x2cc05a80af04f2 0x2a3c027801f00ba 0x8c02480b709e6 0x26140a8827880bb) (w 0x2343ed40698b7e 0x2dc02e807280df 0x173a039c0230092 0xd042b487a1127e)) (q (w 0x12641b88289077a 0x1242ac846707d2 0x1674027816913d2 0x105403787830f3e) (w 0x18400e408b887a 0x1a40e14061861e 0x1841fa83f70116 0x27a4547805d00e6))) (q (q (w 0x1760118049016e 0x1861fb80b31755 0x1f84030830f0aad 0x14bc13c818307ba) (w 0x2dc4f481d300ba 0x1e8202ec0490046 0x2b84043856f0666 0x74c027801f0e66)) (q (w 0x186024852d00ba 0x1a6009858f03e5 0x1b5c3d08821073d 0x26c06489a90bc6) (w 0x1c22039c79f0f06 0x1a403980090f76 0x1564011801f02d2 0x174547804f0092))))))) (q (q (q (q (q (q (w 0x1a45d583f280d3 0x1843e8801d02fa 0x2a3c187830d1be2 0x1862a389e903a6) (w 0x1841fb80a91755 0x1864f481d300ba 0x5a424c893101b9 0xe643e8879f08ce)) (q (w 0x8c2a3806116be 0x9cc02780490ab2 0x173a030c05d13d2 0x28642d1844f0d1a) (w 0x119c24c808f0f42 0x1e0c02780490ab2 0x1bc0e9808105fe 0xbdc1b88361151e))) (q (q (w 0x9cc27980610a86 0x298a034c05d13d2 0x150c17b806916be 0x27a4279827300c2) (w 0x6c2011c05d0046 0x15bc3d0804f003e 0x2a3c02e80230122 0x233420940238092)) (q (w 0x100453b87f88093 0x1a2c19782ab15fa 0x215437586810c9e 0x168c3998d5d19ca) (w 0x28640d687830f42 0x1ddc15f8390809f 0x142418c832b1482 0x6fc38e405d8e66)))) (q (q (q (w 0x1e0c399805d009e 0x357202ec2ed0f42 0x128c3c185a3017a 0x62c00f87830f42) (w 0x1a62f38061809a 0x81a037c58901f5 0x1ce19b87c71682 0x182034c02300d1)) (q (w 0x333c13c40618046 0x1d2c030408781fe 0x1f4c02e406180d2 0x144417d854504da) (w 0x21c037804d0316 0x7d424987d1015a 0x2a3c3f0802300d2 0x1760308b6b003e))) (q (q (w 0x1f5c13684b31a25 0x18402e804f0bc2 0x1bc026818b003e 0x1a40118a8f0fc2) (w 0x2dac17681bd0fa2 0xacc026807c809f 0x2b43f0852f04f2 0x13c3e8806903ea)) (q (w 0x1ca02ec0230316 0x8c0c5857f040a 0x186297852d16d6 0x941df83bd0091) (w 0x6ac4f0805d00c2 0x7c027852f04f2 0x1a40fa80ad0fc2 0x1d743b240258fa2))))) (q (q (q (q (w 0x1bc012858a8093 0x9654787e10fa2 0x1f5c2f389e10bc5 0x62c24e8a19009f) (w 0x13438e405d8046 0x6a4183808280c3 0x2ec17985f70c5e 0x1a44226844b0062)) (q (w 0x1bac37480db0c8a 0x227409781b51236 0xc62d181bf0452 0x7c399825b0f42) (w 0x8c0c581ad0f06 0x1f32030c06100ba 0x179c024809d0bea 0x7c3998bf100c2))) (q (q (w 0x9402680230316 0xd7c389402580ba 0x7c399825b0062 0x1e840c581ad0f06) (w 0x9424981f50bce 0x9602e8023009a 0x193c0ee84691371 0x168c44e86eb0d16)) (q (w 0x8e439981ad0f42 0x119c0fa85e70f06 0x62c00f805d004a 0x1c92012c04d0046) (w 0x13c3d040318046 0x178a018c49d0062 0x179c3a589e10296 0x35740c580bc8093)))) (q (q (q (w 0x1e842d1801f009a 0x62c3c180250092 0x1c4a012c0310046 0x941b2403193a6) (w 0x128c48e40238046 0x1bbc352878308d2 0x7c39982bf0ba2 0x62c011857b0042)) (q (w 0x1263d08769004b 0x11a41e882230ebd 0x62c00f87330f06 0x127401c879f009a) (w 0x12439785e70096 0x1263b480390f3e 0xd6a025c49d0585 0x44c31b85f30086))) (q (q (w 0x4f410582ed01b6 0x954315865316d6 0x18c1a180970d1e 0x1e0c09684fd0af6) (w 0x1ccc0df80230066 0x12c3bb871d003e 0x7c42a8591082a 0x8c0198049006e)) (q (w 0x1e0c1a187768087 0x15ec0c986eb0d16 0x1e8401180210066 0x10c00f87330bce) (w 0x161c021c049006e 0xc4a025c02300aa 0x10e403583f5012a 0x13c0208b9c809f)))))) (q (q (q (q (q (w 0x26a436e86450e3a 0xfc3c1832313ea 0x7c42a80230e66 0x12c41f80430f3e) (w 0x44402440438092 0x45a021c04b0086 0x20943cf843900aa 0x8c00f8043009a)) (q (w 0xe1c02740438092 0xd0c37e404b8b16 0x7c24a811680ab 0x176026803f0f3e) (w 0x174025801f022d 0x1343cf81d3007e 0x3272025c01f0092 0x128c6ae86e913ea))) (q (q (w 0x7c3d080230af6 0x176026804b0f3e 0xe1c27780770c91 0x242c587c5107e) (w 0x12c2f4805d0f06 0x13400f804903a6 0x128c64e8a388013 0x69c02188c08097)) (q (w 0x1240048043003e 0x10e51688c08013 0x1ccc39c8c190095 0x1e8421c80230af6) (w 0x1e82024c009003e 0xf443264025804a 0x171413f871d0f06 0x7c39980250bce)))) (q (q (q (w 0x2401188e30af6 0x1e7c249804d0316 0x29a012c7690072 0x4341868d1316d6) (w 0x13c01280370872 0x124588804107ea 0x10e42bd82290526 0x1ccc0df81e513ea)) (q (w 0x9401b879f003e 0x12601181090f06 0x12438e88670049 0x1260048bf2804b) (w 0xacc19e4025804a 0x1e7c3d0804d0f7e 0x1ccc3bb81170952 0x940048023003e))) (q (q (w 0x2601180490212 0x13c1298e5d0a01 0x13cc617401f9086 0xd641c589ed0a02) (w 0x3ac405a83ef0932 0xdc0388201009e 0xfc0048439003e 0x28ec031807e803f)) (q (w 0x8e00487470e66 0xa040e085ab02c5 0x2022012c0090e8e 0x175c07c40498012) (w 0x50c2c980130602 0x276c475404b849e 0x194c00487470e66 0x9843c18b330d1e))))) (q (q (q (q (w 0x1e84025887a809b 0x13447e802116b6 0xfe4599868b0dd6 0x1cca025c0090f06) (w 0x982026c04b00c6 0x12c02d804d10e6 0x1434154404b8842 0x12c27683f903a2)) (q (w 0x241fc869c809b 0x193c0cf405d809a 0x1e8445580618dd6 0x1d1c02e82a70bce) (w 0x1ccc025800907f2 0x17a4021404b809a 0x10e01f81090066 0x10c0cd80611439))) (q (q (w 0x240f483f90e8e 0x10e025803f0f42 0x93439980630695 0x1e840048747044e) (w 0x1360cd80328097 0xfe40c685e91d81 0x28d2025c0430096 0x13450e86eb0d16)) (q (w 0xfe400487470096 0x10c01f87a103d2 0x1aec0a083ce8097 0x1a0447d83770082) (w 0x9340e8850d0d46 0xa0c2348733123a 0x7a400487470ed2 0x339402581ad0f06)))) (q (q (q (w 0x1372021c3f90086 0x1e842f485910902 0x12e3cf80090e8e 0x243a38d870559) (w 0xbaa026c79f0072 0x12c01f89db0012 0x5bc2f4405d93b6 0x18e12688511086)) (q (w 0x361c39d803f05cd 0x94447e88430bd2 0x243a3806300ba 0x10c3bb879f0072) (w 0x10e021877680bb 0x10a031c037042d 0x15b46524069842e 0x20543c1810b0066))) (q (q (w 0x71c11883550b4a 0x179c39983d90f42 0x1a412888fd021e 0x4c00487470ed2) (w 0x18c02e8043092a 0x1e2009c04300ba 0x4c2ac802109da 0x46c2b740138086)) (q (w 0x17653d8e7c8087 0x11b40048edb0e8d 0x1e0c20a879f02d2 0x18e2cb8439007e) (w 0x18c126801f0d39 0x8a00fc0130012 0x246401140639a16 0x244ed80628047)))))))) (q (q (q (q (w 0x167c75480638f42 0x5a400980090e8e 0x7c2f440698f3e 0x1a2035c83f003f) (w 0x1a6035801f11fa 0x9442ca841500b9 0x5a400487470b3e 0x1e7c01f878308da)) (q (w 0x25ac171875880bb 0x21b434e406f882a 0x4c00488bd00de 0x1743cf803f0f06) (w 0x7e035801f00d2 0x4c754816900c5 0xa9c2f387a10b4a 0x1760048747003e))) (q (q (w 0x16941ec80611a1d 0x18600487470f42 0x286c6b185011619 0x10840504069893a) (w 0x1e84116877702b2 0x1bac34582a70bce 0x7444f480690676 0x179c03080090f42)) (q (w 0x4c00f805d054e 0x210c72e800a80bb 0xdc4f68ea9009e 0x7e009801f00ba) (w 0x1e843c680f10e09 0xa9c24385e70f06 0x7c35989db0026 0x243a38733038e)))) (q (q (q (w 0x246238b4e809f 0x80401f804a80bb 0x27a4280804f00ba 0x27b40fb86b313b6) (w 0x204a025c01f087a 0x323c4cf83290146 0x7c21e804b009f 0x12c356801e8097)) (q (w 0x1d1c2cf80628097 0x15202ec1690012 0x193c345829b12f2 0x15639980090e8e) (w 0x11b402a86dd1cf9 0x167c02e803f0f06 0x15600487470f3e 0xf642d280231a1d))) (q (w 0x1d1c15385e70f42 0x276c02580130012 0x12c02a801f0d66 0x2104009801f0d66) (w 0xfc01f087a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,31608786500783970503352006836163181080262914670610),(2,981874339568910491),(3,981891933634003099),(4,2039995),(5,959373385405841557),(6,139650057699387),(7,102770059122647514674012200),(9,16711999669),(10,136904634491092),(15,136904969986229),(16,16712024175),(18,1121512862025211957),(21,13020446739),(22,12617996333166656397331),(23,53337748059692798934392496456385101877),(24,11806871069256799731772),(25,139104932937947),(26,106663500800149),(27,1139547609352544425),(28,16711131221),(29,106664641708183),(30,1148554809949610153),(31,2089179),(33,77682892826207030642688150),(34,229256563482677),(36,77380587629363628433113268),(38,9298280529317825265720),(39,65289927318518904305131699),(40,1040442027123564713),(42,9298280535915029250216),(43,4787230563570185563709720277393564),(44,8523418196279832281269),(47,7896161328935352991835),(51,767559397573095418553797328927),(54,968380584794800279),(58,117660831891607),(61,153937332576278),(66,12988021087949761904712),(79,8117540287062388154533),(82,7870446529095261526764923421868076),(95,69288483989305655364324813164920455198),(96,103366625961301253300936735),(103,14094456488886111289396),(111,140203236384963),(112,231460620165205),(113,9445872497405590020283),(114,1697925787116331095),(123,8117540287063193477299),(132,136904902926505),(134,1148536116775346377),(135,1121523315238166697),(136,1144051208979914921),(144,77077839584549566758142111),(146,115460311799385593230508091),(156,828757450534731912),(157,9335115480016541622435),(159,1040442578087477443),(160,9408879919618994905257),(164,981902378726228027),(166,71939609662749818377199799),(176,4686022500403460407351),(178,71939757254701411655188634),(179,1369127825113989160),(180,1753183),(181,56826565843488468785105161222543884306),(182,69823804916390844010143910),(185,76472712510875412037148821),(188,9335047913925221171363),(194,4746653368287072370077392218374300),(196,1441184869865873447),(199,1720444884831944751),(202,11437481256048577101871),(204,983027153281856454814268317747),(206,8744752085973725454484),(207,170438665093179),(214,119861130461267),(217,1711496509650845788),(221,1724945734405079090),(225,1153060608600088763),(226,1071986469458370723),(228,4464535452037144838166),(230,1860053721816719395),(231,633901773417015979155779961012),(235,2064507),(237,963871487609323683),(240,1144042960293158964),(241,2031816),(248,60755865127082347388518564),(250,1153060608600146107),(254,117582129842019231404351534),(257,8523364153085176234147),(260,126452293746778),(262,4464535452037144952888),(265,16711843965),(270,1058470170266607778),(272,179775386009630),(277,1040434880298000553),(279,1148557009911996585),(282,14967029935),(284,963886874731700310),(287,1135009372759720028),(288,1638521),(291,12617996334815991488534),(299,74960116246199239473119380),(300,74961260002882452911833237),(302,626469599635634616806730596539),(303,140203505017030),(324,909835989534859443),(328,7140200555202504769917673007390749),(331,1387175209240772653),(332,138553096568925),(334,112162871140533),(339,1153060608600088757),(340,1058470169394167970),(343,69823804871354847736512663),(347,4464503911994601439263),(350,136353804124255),(352,8523413695980551971017),(354,7748648061243099940566988172492855),(355,36876702051712625482858546),(356,1751970081485447198),(362,76774685711366985132376159),(365,127008827957397),(375,1032282),(385,1139541010537685115),(386,9187518998433008001207),(389,1148547113099509926),(394,9335025395928023793826),(395,11437819095290332250150),(400,1720444883825385559),(401,77682892871240831584608457),(402,520008287764393781762728152431220899774530),(413,210019204194398),(423,8781690629910171009161),(430,4685887375921629323319),(433,210562785706069),(434,16913473748),(449,193520355442765),(451,1040456322788008085),(459,8670942610373790417079),(469,12618072894360322195535),(482,169328750534676),(489,529894558580180398503828897878),(492,139650460467263),(510,126456320434234),(524,15704998011),(526,4685882870672667426838),(530,12618117933655399260215),(532,206716306890807),(546,1396255534676869142),(553,470971068452286386016636526280717447315474),(560,1860045475479511093),(568,102762052371028396944760900),(574,38387859308217061452742711),(581,1135009372893061174),(597,115460311799385593230377046),(602,1720444884831920159),(603,124826276897692723404488783),(604,945889557857630063078484361247),(606,9150625514134081011862),(609,15168192693),(611,12483289211),(616,9187537021626872160425),(660,15503630499),(681,1071985916682657955),(685,9371999949412451016790),(698,2089050),(699,112161730027669),(701,1917051),(707,138553096585396),(724,4686036011203483590712),(758,8523413698179642351814),(761,216058464321554),(764,220457182003228),(765,224855362748446),(767,1144052858045317213),(769,3547457),(770,1148544913539522743),(778,213860246470686),(780,217708537167902),(782,1896082519909613618),(788,3514649),(800,1441220604396527672),(801,3416373),(802,3449141),(805,38387896273764454123626518),(807,3449143),(811,3416379),(813,1139539913106489500),(822,3252551),(825,210015244730399),(829,9408686257138100986029),(831,423388948346871861),(832,3449173),(835,128656686538949),(837,3449175),(840,3416411),(841,1878068121400131634),(845,1058453127299514548),(850,3514721),(851,169328750534697),(854,1121513418693992629),(855,16644735065),(857,1121513418693976233),(860,8523418197379008184471),(862,8523368656685273522371),(864,25233924152),(866,1058449279075770522),(869,1148557009911980201),(874,16644751449),(876,37783433413506081285963832),(889,12080971833),(890,1376377),(893,15436677192),(896,15436415097),(916,318542515083837816112944865384311502307410),(925,116560447045689),(941,4612235524108555321397),(951,139651869827258),(981,117661972242521),(983,2031846),(987,8523413693780588945577),(992,215509513912350),(1002,117659824545844),(1004,3383607),(1011,15772475570),(1012,1153061708111732919),(1026,70729171052474814881349786),(1030,11363757331797856657444),(1033,968391031363518614),(1036,1040449725718405270),(1038,1711470121371525180),(1040,3383679),(1042,136903694655657),(1043,3416405),(1045,1866199586675567109017255218135060),(1046,824258248953872534),(1047,1139547609352446078),(1048,77380587561799738015039668),(1049,544757999817130445397331189810),(1052,8438017250200515007395096481423410),(1053,210015244476478),(1057,136903627808952),(1058,3416445),(1059,3121529),(1062,208915598639163),(1063,1121500773102297238),(1067,9150639029325103300719),(1069,136903493492920),(1070,855787295844245658),(1071,207262103076920),(1073,3449209),(1074,5192928284427465011902608148193460),(1076,3383639),(1081,1040432131384615062),(1087,1071983720075288745),(1090,136903694672041),(1104,4686036004055584063548),(1113,129208119943349),(1119,15436677288),(1120,1638568),(1123,5152311451789907329214400867582106),(1125,8523224525002375504008),(1132,8523251546600273944726),(1137,15705358435),(1142,140204713124024),(1146,25233924184),(1150,140754199945385),(1161,25233924181),(1166,193520355475541),(1167,136903627710648),(1182,1144045712696787135),(1183,210562785706072),(1185,210015244632123),(1186,1071983720075174051),(1194,1040453574143418569),(1197,140204713124056),(1199,15168135351),(1208,102266796671027),(1209,126458065911892),(1211,1396148323836420134),(1218,139103053717676),(1222,9445872488058130366619),(1225,15906717853),(1228,8523251547150365376681),(1236,208915598770267),(1240,1071985919434350793),(1241,1540282755446382647),(1245,12618144953603694714950),(1252,1040448624059105429),(1253,1071985919434211494),(1257,175926021685301),(1259,1724912746170343477),(1274,15704498285),(1275,14094150241908870299742),(1278,210015244501051),(1286,11806479189566885912624),(1290,140202699579566),(1292,139652608213087),(1297,981902380738797652),(1302,140754200207561),(1304,4686022485557973049397),(1309,11437553315291949621270),(1311,4686022481709682360373),(1314,76775312959224383389999305),(1319,572017629775437850),(1320,128657827389637),(1334,13020618931),(1338,1040453574143320214),(1342,990910129817329860),(1344,12080865429),(1351,15772115107),(1352,15772082339),(1355,2031784),(1361,972889683188547720),(1365,14228103261),(1369,13624737989),(1370,1396149973036736550),(1376,990910129817362633),(1380,12215083159),(1381,1148544913002586302),(1383,1878068120326152227),(1387,71637488735172821102379162),(1394,186923084324917),(1399,139101912670389),(1403,7527113854721228750996),(1430,12819243180),(1435,1720444882751512638),(1437,12618144953603694714902),(1443,14362566807),(1450,66526292459580),(1453,1720444884026613847),(1461,13020651699),(1463,1139515171880214698),(1464,140754199961769),(1482,208915598770235),(1484,103367843513966311968006217),(1501,11476992165),(1502,1540297599121809430),(1504,1396185707164639270),(1511,98966986522773),(1529,1884328),(1531,11806753976772442693684),(1539,1396148323769294870),(1546,140201558532279),(1554,1148544913472209071),(1569,9335124487216131555484),(1572,1135028614817333413),(1580,130857387475107),(1591,139101912670395),(1604,8523224525002509721750),(1607,13020602547),(1614,229256563884123),(1620,828761849185075261),(1621,1040435979809628329),(1626,8523418197381021769911),(1632,9408915964910835785879),(1636,7010587004609718722710),(1637,9408879927317589729454),(1644,1540297599121809478),(1650,14363033689),(1655,17047404639),(1659,113949892385623054010007612),(1660,16913350765),(1666,70729097265500169176367258),(1667,102265185853589),(1668,139650460450984),(1673,140201558532283),(1680,16913375389),(1691,918837140468826260),(1695,7158138430403755819156),(1696,824258248953856148),(1702,1058470717337813140),(1710,1720475121737482334),(1712,115461049885353759655018590),(1716,122608030015637),(1717,115461049813296165617090666),(1719,106663500767381),(1731,954863182198333499),(1732,12214329403),(1735,963872583362273338),(1736,1035930177400258623),(1737,1135023666812919866),(1742,102266662002749),(1748,113811936993429),(1751,569511057762752311693304676501),(1758,17047142463),(1761,1053942376886517823),(1764,115461049669148541612539998),(1769,115461049669148541612515422),(1771,954863184950042678),(1776,15168102581),(1783,1153060607593242805),(1808,106397868761491648912392264),(1814,11585253403306211369013),(1819,116559172567189),(1830,986394983572717723),(1832,1062978719844016332),(1853,77077655112609079869554862),(1854,1711470121371779164),(1859,12080095291),(1860,846777347407716521),(1876,9187537021075908370600),(1881,9408911456362869244086),(1886,4686022481709682352181),(1887,14228349077),(1889,1884259),(1894,139652205330612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2458785 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1a94672816909ad 0x243a3884d0dc2 0x1e7c14c891f0047 0x176126891e8097) (w 0x339459d8239127d 0x1da2030c6eb0d16 0x1a63c1806388d2 0x10403483e50ed1)) (q (w 0xb7c063858b1a9a 0x16c416884f0232 0xcec375868100c2 0x2dc42f387a11432) (w 0x1740d68ce51d52 0x7c00a87830096 0x74412680090026 0xcec07086ea8097))) (q (q (w 0x1e8425180090ed2 0x10fa02ec0150f06 0xd92030c5950fd2 0x7c02e80610bce) (w 0x12e025824d0026 0x1e7c02680390e75 0x179c1ae87a0809b 0x11a400487470e66)) (q (w 0x1a447e8bf280d3 0x543c1804b009a 0x1da42158013003e 0x4c5f9401f803e) (w 0x6b451187288097 0x1acc412891f082a 0x4c004804b04a2 0x1a6223801f0af6)))) (q (q (q (w 0x1a603486ad0ed1 0x71c41c88451729 0x93439983d900aa 0x1e7c42d89f5044e) (w 0xcc3d086b3087a 0x243a3803f002a 0x15600f857b0026 0x247c2f381250f41)) (q (w 0x1bac025825111fa 0x1d1c39981c70c3a 0x4c471857b0012 0xe43cf802107a2) (w 0x7c02a878300d2 0x1e841b1833a8043 0x2dc448f85e71432 0x1e7c3c184690012))) (q (q (w 0x845f9824d0072 0x4c02a878300d2 0x156365804a8043 0x135c21084330ea1) (w 0x11b467c8c9d0d42 0x1e0c02a879f02d2 0x156010801f007e 0x10cc3bb8b990f19)) (q (w 0x8408487830df6 0x5a46b086eb0d16 0x242bd87a10096 0x7e00f801300aa) (w 0x1e7a02ac84300b9 0x7c02a80390d96 0x12c009802104a2 0x210c009802112e6))))) (q (q (q (q (w 0x4e0258251003e 0x230451685e70b0d 0x3200fc013007e 0x8600487470026) (w 0x364475e401f803e 0x243a385a50ee6 0x169415c8a3e8097 0xfc476858680bb)) (q (w 0x3a1c3bb805d0f42 0x93c00980090e8e 0x7e009871d003e 0x20aa034c0130e39) (w 0x1bcc0e080470502 0x1d1c034801316e2 0x339422381ad0012 0x179c7664047803e))) (q (q (w 0x1e7c0048013008e 0x7c3b4801f0046 0x172011c01f00c6 0x1763b080478502) (w 0x1e7c01984d10041 0xfc3d0805d0072 0x243a380230f06 0x1e0a011c069003e)) (q (w 0x24010803f00be 0x7c21f88850026 0x8bc3cf40238046 0x1da40118bf30072) (w 0x6ec0254033803e 0xcc3d08a1913fa 0x16ac0d680690382 0x1d1c01180150f06)))) (q (q (q (w 0x8200fc01f0012 0x7c01b843912b6 0x1e0c236823e8043 0x243cf8d09007e) (w 0x10e444280130042 0x73a010c01f0ed2 0x2302011c04900c2 0x7c08783e1060a)) (q (w 0x179c01140338042 0x54009800900aa 0x7c12783e10066 0x22fc01080390f3e) (w 0x179c43240238066 0x1e7c00f80130012 0xf8401980150072 0x10ec442800d0042))) (q (q (w 0x243a3801f0046 0x4c766401f8026 0x1d1c00681110012 0x204a006c0130012) (w 0x16c0d783f503e2 0x301c50680410216 0x7ac07982b5156a 0x216c1138bf7101a)) (q (w 0x7c4b887330e8e 0x1b7432786450876 0x1e0c40e86e30c06 0x4c3cf8d9d007e) (w 0x2400685c9105e 0x846c380308043 0x367440e86e30c06 0x7c417879f0072)))))) (q (q (q (q (q (w 0xfc3c185c90026 0x860048747001a 0x10ec109895b0f3d 0xc8c5164023801a) (w 0x84006802317e6 0x1143308640801b 0x1d1c15a80370f3e 0x7c39982290012)) (q (w 0x86034800d1182 0x4c00485e71061 0xf4026803f0042 0x8e010801f007e) (w 0x3b32017c02f1285 0x2400980210046 0x8c00688c08047 0x3b0c012400d8f1a))) (q (q (w 0x543c180130e3a 0x36010800d09fa 0x1cca00ac03f0291 0x169417740218462) (w 0x8e00487470b56 0x1a400480470e8d 0x2401183d2804b 0x34012801f0026)) (q (w 0x274c4eb802e804b 0x8c01284a3095a 0x243a38281056a 0x1a400f87330452) (w 0x8c00a87a08047 0x340048747003e 0x17ec35b40098026 0x4e0048a96801b)))) (q (q (q (w 0x1b5200ac0090f5d 0x24357401f8012 0x9612486c08047 0xbe339818f0c29) (w 0x1daa018c0090e3d 0x243bc40338012 0xe6004879c806f 0x17aa01ec0090e69)) (q (w 0x24383403f8012 0x11e00481e2808b 0x95a024c0090979 0x2415e404b8012) (w 0x1560048258809b 0x2662004c00910ad 0x1444658139165a 0xc0c0eb4051823a))) (q (q (w 0x17e0ef817880bb 0x2bda030c48f1581 0x168c325401b8036 0x1a62d184b480c7) (w 0x2912035c219055d 0x10646b0406f8582 0x1ce2d081fc80e3 0x1e0a03bc3730f05)) (q (w 0x12ec3c1407986f2 0x1fe25f878280fb 0x1e0a041c36f0f05 0x2243c14087890e) (w 0x22e24487828113 0x1e0a046c4850f05 0x117c3c1408f9c9a 0x24e22e87828123))))) (q (q (q (q (w 0xdea04ac4630f05 0x111c1bf4097888e 0x1622380048133 0x133a003c447000d) (w 0x854035409b888e 0x13e21b804e80d7 0xa204ec4191ad5 0x2b2c2f28c250242)) (q (w 0x18140a640a18c0a 0x242051cc150ae6 0x242053c805046a 0x2ae52886871b52) (w 0x2b60498d690129 0xa603f807d0051 0xf84024805b00f5 0x19cc16485d080f7))) (q (q (w 0x28c050407d8b42 0x29b402a8dae80ff 0x1ce0c7807280ab 0x12e419283ab0441) (w 0x168c20f8b5b031e 0x156462140a187ae 0x2c62788944815f 0x24205ac5ed0819)) (q (w 0x17140c18093131a 0x20cc0f040938b82 0x131c12480e303ea 0x12742e9858300ba) (w 0x17142e0827f0126 0x17604385c9007e 0x24e24185f90d31 0x17205bc30d027d)))) (q (q (q (w 0x2cc2e3405d9076 0x155400e898507e6 0x2ee06180c08173 0x5cc439865b0011) (w 0x7e45a380a91776 0xa7c42e8b6f03f6 0x107415982b90e8e 0x261fc81d100c6)) (q (w 0x112031c2a51d11 0x4540ed40a9848a 0xfdc1888aee817b 0x50400a40c183f6) (w 0x31601f8dee8187 0x2c0048083015a 0x18401b80bd003e 0x7440608053003a))) (q (q (w 0x30c3d08063130a 0x2a41138021008e 0x16c43980148013 0x8412280450012) (w 0xe1c03540098492 0x1160e889991912 0x39ea031c03f0b89 0x19ec6898a151996)) (q (w 0xfc15340a9821a 0x7ec1258012817b 0x168c2588d5c8183 0x32e0cf8746818f) (w 0x3463bb84b10675 0x34dc025c1030095 0x12c0ff40d383a6 0x261402f80d28097))))))) (q (q (q (q (q (q (w 0x404025405f891e 0x2ac1f8404b83fe 0x31c3bb40ab815a 0x1b1c41080870f42) (w 0x7c01c88f500c6 0x4c1158014818f 0xe1c05a40c7818e 0x11c00a84370662)) (q (w 0x294404840d7818e 0x128c2e740d9812a 0xcb4064809a81b7 0x1b4409840f1a7e) (w 0x323c0ff804b0202 0x31c21b83f5061a 0x35c0318087130a 0xe3404c406d808e))) (q (q (w 0x272464780b701be 0x1b40238575002a 0xedc1dc8eb2818f 0x31c2e340c98132) (w 0x74c06480b6818f 0xe1c294858b0016 0x123c02380150aea 0x2a8a06bc06d018e)) (q (w 0xfac06b8e890022 0x31c4c2848f07de 0x323c0254011808e 0xfdc188830d0aaa) (w 0x3242ba40c78b8e 0x32409f80148193 0x17c0258c8f061a 0x11c0638985091e)))) (q (q (q (w 0x30202fc01100da 0x46008805f03a2 0xc3464787e70029 0x196c029804707ee) (w 0x1af400a40538022 0xfac00584f31ca2 0x16ec09d848f008e 0x17e0088053054e)) (q (w 0x14f417d85090029 0x1c05e80750086 0x12c2c48c8f009e 0x21c023805f01a6) (w 0x124406a848f130a 0x14c15385bb0276 0x3a2438040078022 0x1c0e887e7130a))) (q (q (w 0x1e01c80530022 0x1d1a008c0ab07e5 0x2d543bb40439b12 0xe402380610086) (w 0x1c577829f04fe 0x1e8459b87768097 0x1e8415c8746809f 0xae46c7807080a7)) (q (w 0x17c289820880bf 0x1634363885f1042 0x20c0058529003e 0x241fb80ad00ee) (w 0x123c14f827f0072 0x2bbc02380610622 0x3443d0400b800e 0x1634363882100c2))))) (q (q (q (q (w 0x7c14f80390012 0x1c577804700c2 0x30c00940078016 0x12c00380470013) (w 0x2e5408090800f 0x36200fc0d907ed 0x5c18a404b9502 0xc5202fc65b0d8a)) (q (w 0x17c05982a1179e 0x25202fc3f31502 0x33a036c3f71566 0x24a038c7150962) (w 0x70a03ac4d70706 0xd9c2f94077807e 0x9e013809a8107 0xa84637831105a9))) (q (q (w 0x24e043800700c6 0x388204ac0070e39 0x157c01786750706 0xd142e78dc9005f) (w 0x1a943638821008e 0x10d4124858d0d9e 0x16846e1805c8137 0x163436388210136)) (q (w 0x18a02ec249086a 0x2f3c0534063810e 0xa8c18883f71502 0x21c003806318de) (w 0xa3c03a406380ee 0xacc2e98cf70522 0x25402e81d900c6 0x190c41086a50c06)))) (q (q (q (w 0x1b2436386cf0da2 0x16b421a80930b1a 0x1dc003824907c2 0x12c1f9405d808e) (w 0x1dc02e843714fa 0x12e0238007010e 0x2fa02ec36708a5 0x402e406389c2)) (q (w 0x1762d183d70142 0x1dc2d18dd31b92 0xd1425583d7096e 0x1b24348825b008e) (w 0x36c0cb85cd10d2 0x1b1c410883b0b46 0x24e12484350b1a 0x1c6c190855f00b9))) (q (q (w 0x1760cb85cd0e2a 0x600082f108a5 0xc9427f8acf017d 0x12dc30c866d0002) (w 0x168c1eb89bb0176 0x173443488210d22 0x20c2294095832e 0x292041c691159e)) (q (w 0xac0418585052e 0x1f044af84ef09e2 0x1a4039855f0ee6 0x17404a87750ab6) (w 0x1a4432185a304b6 0x1b1c43488210d92 0x17342c686cf0d4a 0x36c0498077032e)))))) (q (q (q (q (q (w 0x163436388211076 0x9240238345086a 0xae02585a3000e 0x5c0c286b91031) (w 0x257c13a80ef062a 0x10dc0038d5d03b2 0x17a02ec06118de 0xacc2ac805d04ba)) (q (w 0x168c003883b0b9e 0xac0308c6f086e 0xae02584a3008e 0x12e37588630049) (w 0xae3d080390056 0x363c04882b91c59 0x173a02ec49d0faa 0x106404e805d005e))) (q (q (w 0xbe0438345000e 0x1766c785a500b9 0x29b402fc079016d 0x144c6c840738fce) (w 0xbc2e989f700e6 0x17402386cf0d4a 0x1b1c4108657010e 0x10d42c686c90056)) (q (w 0x1d2017c0070492 0xbc2c18291052e 0x16b4043805d019e 0x195c321802b07c2) (w 0x1a9436388210d92 0x163436886030d9e 0xbe0038249086a 0x2b3c00080630141)))) (q (q (q (w 0x1cfc66c83d70756 0x168c34889fd00d2 0x20ec06d81970b9a 0x21a401785a300e2) (w 0x163436486c71042 0xac0238345086a 0x2a000c0070492 0x21c21b83f3000e)) (q (w 0x152005c0470002 0x1cc548840b1992 0x27dc159839701ee 0x10dc1f980110ba6) (w 0x12740438a7d061a 0x4015804b0052 0xac263800b008e 0xcc465a85088017))) (q (q (w 0x27dc4fe855907fa 0x2c25185a30b9e 0x12c023802b0002 0x169451f80368003) (w 0xac3a382810572 0x2e00380010062 0x293c27a814f015d 0x341c01a85770112)) (q (w 0x4403080910102 0x29f4186843707e6 0x19141e24011810e 0x4424e85d30dd6) (w 0x169404383f30082 0xc401587470572 0x2c21b80070002 0x128c518400b808e))))) (q (q (q (q (w 0x1d1c2d282b90016 0xac00380010062 0xb3c46c40018f42 0x1a4c0de81bf0e66) (w 0x97c3ca84e30026 0xf5c1ff80150632 0x15d45de805b086a 0x1e5412f80148017)) (q (w 0x1c74364800b0b4e 0xf5c0b483ff0632 0x1b1c43480010aea 0x10d400382490b1a) (w 0xa22005c0390eee 0x2a45b5830d0652 0x10dc2ba80b90132 0x460308c6f021a))) (q (q (w 0xc5400b854f00ad 0x446378d13151e 0x11c0308437021a 0x1e52005c0010016) (w 0x1ddc1eb874708c2 0x2c000871d0aea 0x92421a858d0d8e 0x3a1c4e94011800e)) (q (w 0x1b4430187470086 0x104a00bc2490b1a 0x29b42f283371982 0xa603f86050146) (w 0xa438e8435002d 0x1c00580010022 0x1940c4816a8023 0xadc28d81cd12ee)))) (q (q (q (w 0x1ccc12385ab0502 0x1f640b487470eee 0x1b4430186c710d2 0x25a00bc4350b1a) (w 0x310c2a28019076a 0x15a42ba80ed18b2 0x15d200cc7e709da 0x92438e84fd002e)) (q (w 0x5e003800b0002 0xec015c819008d 0x13b400b858b0032 0x1c00580010d36) (w 0xac3bb40178022 0x6401d857507ae 0x434d80170fce 0x5e00880070016))) (q (q (w 0x1c1418c811d0615 0x1d1c3bb86a719b2 0x1b1c32188690aea 0x1c7421a858d0d92) (w 0x92400580170052 0x540008011000e 0x3afc56b40018072 0x342b240079c6e)) (q (w 0x11c2005c067032a 0x25da006c3d10612 0x1c0ce40118466 0x5e0008768800f) (w 0x5b200cc87f0025 0xb92015c4ed023a 0x52017c2e902ce 0xcc44e540359362)))))))) (q (q (q (q (q (q (w 0x10614f85c28077 0x209c0968519001d 0x1b3c31486c90c86 0x8c124858d0e3a) (w 0x72007c0130ed2 0x74c0628399000e 0x44c9800f053e 0x1c020800e800f)) (q (w 0xba003c001007e 0x1b4430182490a36 0x174403e863f0ac2 0x14c48986c71042) (w 0x1e843b484190f2a 0x1e01c8001000e 0x1b1c1d487d90015 0x174c214820d0b06))) (q (q (w 0x646de87330042 0x147c3d081690eee 0x1da400384ed09fa 0x1c72005c5590002) (w 0x1e8418b8bc11166 0x843998dbd000e 0x42c01d82408043 0x1f642ac80070042)) (q (w 0x43b489130d8e 0x8427680188043 0x2e00385590016 0x16c112811d0de9) (w 0x36f412481d90392 0x5a43bb85d50566 0x1e844a187470ed2 0x127453a87588033)))) (q (q (q (w 0x11142ea805b0a32 0x1edc00940219b7a 0x1f64010804709da 0x6448988b30d8e) (w 0x1e8400589430e8e 0x12c0008769000e 0x2e2148732800f 0x1e01c80070029)) (q (w 0x1f6451d805b0091 0x16140cc40198d8e 0x2600482408043 0x3401086790109) (w 0x146441386930d4a 0x138c2d386c90d9e 0x1ccc21483d108d2 0x15d400087690f2a))) (q (q (w 0x24003400d800e 0x15d2006c00d0013 0x5e00b800708d2 0x8600688b30029) (w 0x71c0168003058d 0x1d1c0b487770b56 0xf94348851907a2 0x21a411983d1104e)) (q (w 0xe00586c90d8e 0x1d64008810b0075 0x1c28c85690e8e 0x1b1c3ec8003002a) (w 0x1ccc00385750016 0x3400080170ed2 0x8a001c0090042 0xe01c80030002))))) (q (q (q (q (w 0x2b246b7801b1a09 0x2e4138ae48013 0x15d438e858d0d92 0x421a82490ed2) (w 0x15d2006c003000e 0x1344d9400b8016 0x2472008c03d006e 0x11a4008807b093a)) (q (w 0x19fa008c5750066 0x440148037009a 0x2c31286890d42 0x1c742ba803308d2) (w 0x1c00680010006 0x13b40374001802a 0x11f424e80188007 0x2e00081d6800f))) (q (q (w 0xe2006c0010f3d 0x3942c6400f801e 0x33e421a86d88023 0x4005879f0526) (w 0x58443f8732802f 0x10d42d4875b0ab2 0x5c27680030eee 0x4005879f0526)) (q (w 0x4c007871d008e 0x12c421240038f42 0x1ddc21a8010801f 0x15d44fa8569006a) (w 0x218c3604011808e 0x4400bc9a90dba 0x540018575001a 0x4600586d88007)))) (q (q (q (w 0x357200cc0011b25 0x2c73e40218016 0xb6000848a8053 0x3122017c0010bfd) (w 0x2c0d940338002 0x60008d208017 0x7201ac0030071 0x1cca00ec08b011a)) (q (w 0xa007c777001e 0xd2001c71d047a 0xe00180310476 0x1b22018c08d1581) (w 0x8ac0014035993a 0x640038dd6806f 0x211400a800b005e 0x1632003c58d0d92))) (q (q (w 0xb1439940198046 0x1f6441080150e8e 0x162a017c7a10d8e 0xee00181d1196a) (w 0x872003c023000d 0x15a428480b10656 0x15d201ec00309da 0x5401e89f5002e)) (q (w 0xcc1a7809e802f 0x8ac3b7893d00a2 0x26646a0811d0056 0xc0e8824b008a) (w 0xaa019c0150026 0x5400980030496 0xb6c65480108057 0x2664439802300d6)))))) (q (q (q (q (q (w 0x4c00181d10496 0x54019802b13ea 0x13b402f84c28023 0x2d2015c003002a) (w 0x542768331086e 0x1b1c410804e8067 0xcc00883d9004a 0xbc00c402b8056)) (q (w 0x5427680110662 0x2aac01440198056 0xa601586c9108a 0x6401487ab0b19) (w 0x28ec3a340198056 0x2284375802d0c9e 0x206424e805b0042 0x441ec801512aa))) (q (q (w 0x1e84003801913ea 0x32a003c0190022 0x1c01286c70fb2 0x1e00980170022) (w 0x11a008cde10005 0x3c3d04007800e 0x924003800c801f 0x1634423800a800f)) (q (w 0x5e12580028017 0xa00cc1d30005 0x32ac0014029853a 0x6e00d80028057) (w 0xa016c0590005 0x14a4001402f82ca 0xf61c380028067 0xa01fc2a90005)))) (q (q (q (w 0x2400140419392 0x2600c858a8007 0x6e00d801d00d9 0x13b42b481c5007d) (w 0x23c00d401d8032 0x24020803309de 0x23c00f401b8032 0x44019803d09de)) (q (w 0x7e27680088023 0xc427780290005 0xcc004803b1032 0xa2001c0070036) (w 0x444af802d011a 0xb4c0024009802e 0xfc0008553005e 0x64276801d0ad2))) (q (q (w 0x5a401040018aea 0x1c00f8014800b 0x1b1c434800e8023 0x143d0400f804a) (w 0x2401286c71042 0xe00a80070006 0x9fc67788a10f41 0xac01b82b30076)) (q (w 0x444fa8047002a 0x33401388c6800b 0x80c40c89551592 0x3c00a80070032) (w 0x440238003000a 0x92423d800a8007 0x4400180230ed2 0x27d401a80248007))))) (w 0x5400385750002 0xe400680130006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h48 h50 h52 h56 h58 h59 h64 h76 h105 h112 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u12 := (R (R (R Z4028 u56 56) u76 76) u120 120)
  have u16 := (R u48 (R u32 (R u12 Z758 12) 32) 48)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z1321 u122 122),(R Z2193 u59 59),Z3337⟩,⟨Z580,(R u32 Z1482 32),(R u48 Z2345 48),Z3710⟩,⟨Z876,(R Z1687 u105 105),Z2632,Z4042⟩,⟨(R u70 Z1102 70),(R u6 Z1912 6),(R u57 Z2924 57),Z4135⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1372 u123 123),(R u48 (R u12 Z2230 12) 48),Z3420⟩,⟨(R u6 Z642 6),Z1516,(R u48 Z2384 48),Z3759⟩,⟨Z937,Z1760,Z2703,Z4061⟩,⟨(R u71 Z1148 71),(R u7 Z1967 7),(R u57 Z3116 57),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨Z421,Z1390,(R (R Z2272 u76 76) u112 112),Z3563⟩,⟨(R u7 Z703 7),(R u32 Z1543 32),Z2422,Z3840⟩,⟨Z1008,(R Z1797 u67 67),(R Z2750 u125 125),Z4081⟩,⟨(R u57 Z1223 57),Z2005,(R (R Z3205 u122 122) u125 125),(R u57 Z1223 57)⟩⟩,⟨⟨(R u12 Z481 12),Z1453,(R Z2326 u125 125),Z3615⟩,⟨(R u65 Z824 65),(R Z1585 u96 96),(R u57 (R u50 Z2490 50) 57),Z3878⟩,⟨(R u6 Z1060 6),Z1852,Z2821,Z4113⟩,⟨(R u121 Z1261 121),Z2117,(R (R Z3259 u123 123) u125 125),(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1345 u59 59),Z2203,Z3372⟩,⟨Z610,Z1486,Z2362,Z3718⟩,⟨(R (R Z896 u66 66) u114 114),(R u50 Z1710 50),(R (R Z2641 u116 116) u123 123),Z4046⟩,⟨(R u7 Z1116 7),(R u70 Z1938 70),(R u121 Z2943 121),Z4139⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u32 Z1376 32),(R u48 Z2235 48),Z3437⟩,⟨(R u70 Z664 70),(R Z1528 u96 96),(R u48 Z2388 48),Z3775⟩,⟨(R Z947 u67 67),Z1774,Z2725,Z4066⟩,⟨(R u71 Z1155 71),(R u7 Z1977 7),(R u57 Z3123 57),(R u71 Z1155 71)⟩⟩,⟨⟨Z440,(R u32 (R u12 Z1394 12) 32),Z2283,Z3570⟩,⟨(R u71 Z727 71),Z1553,(R Z2429 u112 112),Z3859⟩,⟨Z1032,(R u52 Z1811 52),(R u50 Z2758 50),Z4087⟩,⟨(R u57 Z1231 57),Z2038,Z3211,(R u57 Z1231 57)⟩⟩,⟨⟨Z512,Z1460,(R u48 Z2330 48),Z3620⟩,⟨(R u65 Z832 65),(R (R u32 (R Z1612 u16 16) 32) u64 64),(R u57 Z2499 57),Z3882⟩,⟨(R u6 Z1073 6),(R Z1874 u5 5),Z2843,(R (R Z4119 u56 56) u120 120)⟩,⟨(R Z1291 u58 58),Z2154,(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z1291 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z1350,(R (R Z2220 u105 105) u123 123),Z3378⟩,⟨Z618,(R u32 Z1493 32),Z2374,Z3733⟩,⟨Z916,Z1730,(R Z2646 u123 123),Z4051⟩,⟨(R u7 Z1126 7),(R u70 Z1946 70),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4156⟩⟩,⟨⟨(R u1 Z379 1),(R u32 (R u12 Z1381 12) 32),(R u48 Z2240 48),Z3446⟩,⟨(R u70 Z674 70),(R Z1533 u96 96),Z2394,Z3806⟩,⟨Z985,Z1780,Z2732,Z4072⟩,⟨(R u32 Z1174 32),(R u71 Z1993 71),(R (R Z3180 u58 58) u64 64),(R u32 Z1174 32)⟩⟩,⟨⟨Z457,Z1416,Z2301,Z3578⟩,⟨Z735,Z1575,(R Z2433 u112 112),Z3864⟩,⟨Z1039,Z1840,(R (R Z2800 u114 114) u120 120),Z4103⟩,⟨(R u121 Z1246 121),(R u57 Z2070 57),(R (R Z3233 u59 59) u64 64),(R u121 Z1246 121)⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z1468,Z2334,Z3661⟩,⟨Z840,(R u1 Z1653 1),(R u121 Z2529 121),Z3886⟩,⟨(R u70 Z1086 70),Z1884,Z2847,Z4123⟩,⟨Z1298,(R (R Z2164 u105 105) u122 122),Z3318,Z1298⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1360,Z2226,Z3385⟩,⟨(R Z627 u69 69),Z1500,(R Z2379 u112 112),Z3746⟩,⟨Z929,Z1746,(R u52 (R u50 Z2661 50) 52),Z4057⟩,⟨(R u71 Z1139 71),(R u70 Z1951 70),(R u57 Z3106 57),Z4160⟩⟩,⟨⟨(R u65 Z405 65),(R u32 Z1386 32),Z2252,Z3505⟩,⟨Z682,(R u32 Z1538 32),Z2401,Z3830⟩,⟨(R Z1001 u116 116),Z1789,Z2742,Z4076⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),(R u71 Z2000 71),(R (R Z3184 u58 58) u64 64),(R (R (R Z1214 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R (R Z473 u66 66) u76 76),(R (R Z1427 u76 76) u96 96),Z2311,Z3593⟩,⟨(R u1 Z798 1),(R Z1581 u96 96),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3874⟩,⟨(R Z1051 u69 69),(R Z1848 u116 116),Z2806,(R (R Z4109 u56 56) u120 120)⟩,⟨(R u121 Z1255 121),(R u57 Z2078 57),Z3246,(R u121 Z1255 121)⟩⟩,⟨⟨(R u12 Z531 12),(R Z1478 u125 125),(R u48 Z2340 48),Z3691⟩,⟨Z856,(R u65 Z1676 65),(R u50 Z2548 50),Z4036⟩,⟨(R u70 Z1095 70),Z1895,(R Z2854 u120 120),Z4129⟩,⟨(R Z1317 u122 122),Z2170,Z3327,(R Z1317 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1322,(R Z2194 u59 59),Z3339⟩,⟨(R Z601 u5 5),(R u32 Z1483 32),Z2354,Z3713⟩,⟨Z882,Z1693,Z2633,Z4043⟩,⟨(R u70 Z1103 70),(R u6 Z1920 6),(R u57 Z2925 57),(R (R Z4136 u56 56) u120 120)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1373 u123 123),(R u12 Z2232 12),Z3432⟩,⟨(R u6 Z650 6),Z1517,(R u48 Z2385 48),Z3760⟩,⟨Z939,Z1763,Z2704,Z4062⟩,⟨(R u71 Z1150 71),(R u7 Z1968 7),(R u57 Z3117 57),Z4165⟩⟩,⟨⟨(R u12 Z424 12),(R u12 Z1391 12),(R (R Z2274 u76 76) u112 112),Z3564⟩,⟨(R u7 Z706 7),(R u32 Z1544 32),Z2424,Z3841⟩,⟨Z1011,(R Z1798 u67 67),(R Z2751 u125 125),Z4084⟩,⟨(R u57 Z1225 57),Z2011,(R (R Z3206 u122 122) u125 125),(R u57 Z1225 57)⟩⟩,⟨⟨(R u12 Z484 12),Z1456,(R (R Z2327 u105 105) u125 125),Z3616⟩,⟨(R u65 Z826 65),(R (R u32 Z1609 32) u64 64),(R u57 (R u50 Z2493 50) 57),Z3879⟩,⟨(R u6 Z1067 6),Z1860,Z2823,Z4114⟩,⟨Z1263,(R Z2138 u58 58),(R (R Z3260 u123 123) u125 125),Z1263⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1346 u59 59),Z2214,Z3373⟩,⟨Z612,Z1488,Z2363,Z3719⟩,⟨Z898,(R Z1715 u2 2),(R (R Z2642 u116 116) u123 123),Z4047⟩,⟨(R u7 Z1118 7),(R u70 Z1940 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4153⟩⟩,⟨⟨Z368,(R u12 Z1378 12),(R u48 (R u12 Z2236 12) 48),Z3439⟩,⟨(R u70 Z667 70),(R Z1529 u96 96),(R u48 Z2389 48),Z3778⟩,⟨(R Z950 u67 67),Z1775,Z2727,Z4067⟩,⟨(R u71 Z1156 71),(R u7 Z1978 7),(R u57 Z3124 57),(R u71 Z1156 71)⟩⟩,⟨⟨(R Z446 u2 2),Z1403,Z2297,Z3572⟩,⟨(R u71 Z729 71),Z1571,(R Z2430 u112 112),Z3860⟩,⟨Z1034,Z1827,Z2761,Z4088⟩,⟨(R u57 Z1232 57),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3227,(R u57 Z1232 57)⟩⟩,⟨⟨Z513,Z1462,(R u48 Z2331 48),Z3632⟩,⟨(R u65 Z834 65),(R (R u32 (R Z1613 u16 16) 32) u64 64),(R u57 Z2506 57),Z3883⟩,⟨(R u6 Z1074 6),Z1880,Z2844,Z4120⟩,⟨(R Z1292 u58 58),Z2156,(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z1292 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z1353,(R (R Z2222 u105 105) u123 123),Z3380⟩,⟨Z619,(R u32 Z1494 32),(R Z2376 u112 112),Z3735⟩,⟨(R Z921 u3 3),(R (R Z1742 u66 66) u114 114),(R u52 (R u50 Z2649 50) 52),Z4052⟩,⟨(R u7 Z1127 7),(R u70 Z1947 70),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4157⟩⟩,⟨⟨(R u65 Z396 65),(R u32 Z1382 32),(R u48 (R u12 Z2241 12) 48),Z3481⟩,⟨(R u70 Z676 70),Z1534,Z2396,Z3823⟩,⟨Z998,Z1783,Z2733,(R (R Z4073 u56 56) u120 120)⟩,⟨(R (R Z1186 u8 8) u56 56),(R u71 Z1994 71),(R (R Z3181 u58 58) u64 64),(R (R Z1186 u8 8) u56 56)⟩⟩,⟨⟨Z466,(R (R Z1422 u76 76) u96 96),Z2302,Z3579⟩,⟨(R (R (R (R Z790 u72 72) u76 76) u96 96) u112 112),Z1576,(R u48 Z2436 48),Z3866⟩,⟨Z1041,Z1843,(R (R Z2801 u114 114) u120 120),Z4104⟩,⟨(R u121 Z1249 121),(R u57 Z2072 57),(R (R Z3234 u59 59) u64 64),(R u121 Z1249 121)⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z1471,Z2335,Z3665⟩,⟨Z845,(R u1 Z1659 1),(R u121 Z2531 121),Z4032⟩,⟨(R u70 Z1089 70),Z1886,Z2849,Z4126⟩,⟨Z1301,(R (R Z2166 u105 105) u122 122),Z3319,Z1301⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1365,(R u12 Z2227 12),Z3386⟩,⟨(R Z628 u69 69),Z1512,(R Z2381 u112 112),Z3749⟩,⟨Z931,Z1748,(R u52 (R u50 Z2662 50) 52),Z4058⟩,⟨(R u71 Z1142 71),Z1952,(R u57 Z3110 57),Z4161⟩⟩,⟨⟨(R u65 Z408 65),(R u32 (R u12 Z1387 12) 32),Z2257,Z3519⟩,⟨(R u7 Z697 7),(R u32 Z1539 32),Z2419,Z3833⟩,⟨(R Z1002 u116 116),(R Z1794 u67 67),Z2745,Z4078⟩,⟨(R (R (R Z1215 u72 72) u96 96) u120 120),(R u71 Z2002 71),Z3198,(R (R (R Z1215 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z474,Z1428,Z2317,Z3596⟩,⟨(R u1 Z808 1),(R Z1582 u96 96),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3875⟩,⟨(R Z1053 u69 69),(R Z1849 u116 116),Z2817,Z4110⟩,⟨(R u121 Z1257 121),(R u57 Z2080 57),Z3247,(R u121 Z1257 121)⟩⟩,⟨⟨(R (R u12 Z550 12) u16 16),(R Z1479 u125 125),(R u48 Z2341 48),Z3696⟩,⟨(R u50 Z860 50),(R u65 Z1679 65),(R (R u50 Z2566 50) u58 58),Z4037⟩,⟨(R u70 Z1097 70),(R Z1900 u69 69),(R Z2855 u120 120),Z4130⟩,⟨(R Z1318 u122 122),Z2179,Z3328,(R Z1318 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1339,(R Z2195 u59 59),Z3341⟩,⟨(R Z602 u5 5),(R u32 Z1484 32),Z2360,Z3715⟩,⟨(R (R Z894 u66 66) u114 114),(R u50 Z1701 50),Z2636,(R (R Z4044 u56 56) u120 120)⟩,⟨Z1105,(R u6 Z1925 6),(R u57 Z2928 57),Z4137⟩⟩,⟨⟨(R u71 Z312 71),(R Z1374 u123 123),(R u12 Z2233 12),Z3433⟩,⟨(R u6 Z651 6),Z1525,(R u48 Z2386 48),Z3762⟩,⟨Z942,(R Z1769 u3 3),Z2721,Z4063⟩,⟨(R u71 Z1152 71),(R u7 Z1971 7),(R u57 Z3118 57),Z4166⟩⟩,⟨⟨(R u12 Z433 12),(R u32 (R u12 Z1392 12) 32),(R (R Z2275 u76 76) u112 112),Z3566⟩,⟨(R u71 Z723 71),Z1547,Z2425,Z3854⟩,⟨(R Z1025 u5 5),Z1799,(R Z2752 u125 125),Z4085⟩,⟨(R u57 Z1226 57),(R u48 Z2022 48),(R (R Z3207 u122 122) u125 125),(R u57 Z1226 57)⟩⟩,⟨⟨Z490,Z1457,(R (R Z2328 u105 105) u125 125),Z3618⟩,⟨(R u65 Z828 65),(R (R u32 (R Z1610 u16 16) 32) u64 64),(R u57 (R u50 Z2496 50) 57),Z3880⟩,⟨(R u6 Z1069 6),Z1866,(R Z2829 u56 56),Z4117⟩,⟨Z1269,(R Z2140 u58 58),(R (R Z3263 u123 123) u125 125),Z1269⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z1347 u59 59),(R (R Z2217 u105 105) u123 123),Z3375⟩,⟨Z613,Z1490,Z2365,Z3722⟩,⟨Z907,Z1721,(R (R Z2644 u116 116) u123 123),Z4048⟩,⟨(R u7 Z1120 7),(R u70 Z1941 70),(R (R (R Z3075 u58 58) u59 59) u64 64),(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z370 1),Z1379,(R u12 Z2238 12),Z3443⟩,⟨(R u70 Z668 70),(R Z1530 u96 96),(R u48 Z2390 48),Z3783⟩,⟨Z951,Z1777,Z2729,Z4068⟩,⟨Z1158,(R u71 Z1988 71),Z3158,Z1158⟩⟩,⟨⟨Z453,Z1405,Z2299,Z3574⟩,⟨(R u71 Z730 71),Z1572,(R Z2431 u112 112),Z3861⟩,⟨Z1035,Z1829,Z2787,Z4089⟩,⟨(R u57 Z1234 57),(R (R (R Z2063 u72 72) u112 112) u120 120),Z3231,(R u57 Z1234 57)⟩⟩,⟨⟨Z516,Z1465,(R u48 Z2332 48),Z3645⟩,⟨(R u65 Z835 65),Z1640,(R u121 Z2525 121),Z3884⟩,⟨(R u6 Z1076 6),Z1881,Z2845,Z4121⟩,⟨(R Z1293 u58 58),Z2158,(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z1293 u58 58)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1354,Z2223,Z3382⟩,⟨Z622,(R u32 Z1496 32),(R Z2377 u112 112),Z3737⟩,⟨Z926,(R (R Z1744 u66 66) u114 114),(R u52 (R u50 Z2650 50) 52),Z4053⟩,⟨(R u7 Z1129 7),(R u70 Z1949 70),(R (R Z3101 u122 122) u123 123),(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z399 65),Z1384,(R u48 (R u12 Z2242 12) 48),Z3486⟩,⟨(R u70 Z677 70),(R u32 Z1535 32),Z2398,Z3824⟩,⟨(R Z999 u116 116),Z1784,Z2736,Z4074⟩,⟨Z1190,(R u71 Z1997 71),(R Z3182 u64 64),Z1190⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),(R (R Z1424 u76 76) u96 96),Z2304,Z3589⟩,⟨(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112),Z1578,(R (R u48 Z2456 48) u64 64),Z3868⟩,⟨Z1045,(R Z1846 u116 116),(R (R Z2802 u114 114) u120 120),Z4107⟩,⟨(R u121 Z1251 121),(R u57 Z2074 57),(R (R Z3236 u59 59) u64 64),(R u121 Z1251 121)⟩⟩,⟨⟨(R (R Z524 u67 67) u76 76),(R Z1476 u125 125),Z2336,Z3689⟩,⟨Z846,(R u65 Z1670 65),(R u121 Z2532 121),Z4033⟩,⟨(R u70 Z1091 70),Z1889,Z2850,Z4127⟩,⟨Z1307,(R (R Z2167 u105 105) u122 122),Z3320,Z1307⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1370 u123 123),(R u48 Z2228 48),Z3388⟩,⟨(R Z631 u69 69),Z1513,Z2382,Z3756⟩,⟨Z933,Z1754,(R u52 (R u50 Z2663 50) 52),(R (R Z4059 u56 56) u120 120)⟩,⟨(R u71 Z1144 71),Z1958,(R u57 Z3111 57),(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z411 65),(R u32 Z1388 32),Z2263,Z3524⟩,⟨(R u7 Z700 7),(R u32 Z1540 32),Z2420,Z3835⟩,⟨(R Z1003 u116 116),(R Z1795 u67 67),(R Z2747 u125 125),Z4079⟩,⟨Z1216,(R u71 Z2003 71),Z3199,Z1216⟩⟩,⟨⟨(R u12 Z478 12),Z1450,(R (R Z2323 u105 105) u125 125),Z3613⟩,⟨Z814,(R Z1583 u96 96),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3876⟩,⟨(R Z1056 u69 69),(R Z1850 u116 116),Z2819,Z4111⟩,⟨(R u121 Z1258 121),(R u57 Z2081 57),Z3257,(R u121 Z1258 121)⟩⟩,⟨⟨(R (R u12 Z552 12) u16 16),(R Z1480 u125 125),(R u48 Z2342 48),Z3707⟩,⟨(R u50 Z863 50),(R u65 Z1682 65),Z2594,Z4038⟩,⟨(R u70 Z1099 70),(R Z1901 u69 69),(R Z2856 u120 120),Z4131⟩,⟨(R Z1319 u122 122),Z2185,Z3331,(R Z1319 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1344 u59 59),Z2201,Z3352⟩,⟨Z609,(R u32 Z1485 32),Z2361,Z3716⟩,⟨(R (R Z895 u66 66) u114 114),(R u50 Z1707 50),Z2639,Z4045⟩,⟨Z1110,(R u70 Z1935 70),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4138⟩⟩,⟨⟨(R u71 Z313 71),Z1375,(R u48 Z2234 48),Z3434⟩,⟨(R u6 Z653 6),Z1526,(R u48 Z2387 48),Z3763⟩,⟨(R Z945 u67 67),Z1773,Z2722,Z4065⟩,⟨(R u71 Z1153 71),(R u7 Z1974 7),(R u57 Z3122 57),Z4167⟩⟩,⟨⟨(R u12 Z437 12),(R u32 Z1393 32),Z2276,Z3569⟩,⟨(R u71 Z726 71),Z1550,Z2427,Z3858⟩,⟨(R Z1027 u5 5),(R u52 Z1805 52),Z2753,(R (R Z4086 u56 56) u120 120)⟩,⟨(R u57 Z1229 57),(R (R Z2034 u8 8) u56 56),(R (R Z3209 u122 122) u125 125),(R u57 Z1229 57)⟩⟩,⟨⟨Z493,Z1459,Z2329,Z3619⟩,⟨(R u65 Z830 65),(R (R u32 (R Z1611 u16 16) 32) u64 64),(R u57 (R u50 Z2497 50) 57),Z3881⟩,⟨(R u6 Z1071 6),Z1869,(R Z2831 u56 56),Z4118⟩,⟨Z1277,(R Z2143 u58 58),Z3291,Z1277⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z1348 u59 59),(R (R Z2219 u105 105) u123 123),Z3376⟩,⟨Z616,(R u32 Z1492 32),Z2372,Z3724⟩,⟨Z913,Z1724,(R (R Z2645 u116 116) u123 123),Z4049⟩,⟨(R u7 Z1124 7),(R u70 Z1944 70),Z3097,Z4155⟩⟩,⟨⟨(R u1 Z373 1),(R u32 Z1380 32),(R u12 Z2239 12),Z3445⟩,⟨(R u70 Z670 70),(R Z1531 u96 96),(R u48 Z2392 48),Z3803⟩,⟨Z979,Z1778,Z2730,Z4071⟩,⟨Z1163,(R u71 Z1991 71),(R (R Z3179 u58 58) u64 64),Z1163⟩⟩,⟨⟨Z454,Z1410,Z2300,Z3575⟩,⟨(R u71 Z732 71),Z1573,(R Z2432 u112 112),Z3863⟩,⟨Z1037,Z1834,Z2788,Z4102⟩,⟨(R u57 Z1235 57),(R u57 Z2067 57),(R (R Z3232 u59 59) u64 64),(R u57 Z1235 57)⟩⟩,⟨⟨Z519,Z1466,(R u48 Z2333 48),Z3651⟩,⟨(R u65 Z837 65),(R u1 Z1647 1),(R u121 Z2528 121),Z3885⟩,⟨(R u6 Z1077 6),Z1883,Z2846,Z4122⟩,⟨(R Z1295 u58 58),Z2161,Z3317,(R Z1295 u58 58)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1356,(R u48 Z2224 48),Z3384⟩,⟨Z625,(R u32 Z1497 32),(R Z2378 u112 112),Z3739⟩,⟨Z928,(R (R Z1745 u66 66) u114 114),(R u52 (R u50 Z2651 50) 52),Z4054⟩,⟨(R u7 Z1130 7),(R u70 Z1950 70),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4159⟩⟩,⟨⟨(R u65 Z402 65),(R u12 Z1385 12),Z2251,Z3500⟩,⟨(R u70 Z679 70),(R u32 Z1537 32),Z2399,Z3825⟩,⟨(R Z1000 u116 116),Z1786,Z2739,Z4075⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R u71 Z1999 71),(R Z3183 u58 58),(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),(R (R Z1426 u76 76) u96 96),Z2306,Z3591⟩,⟨Z792,Z1579,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3873⟩,⟨Z1048,Z1847,(R (R Z2805 u114 114) u120 120),Z4108⟩,⟨(R u121 Z1252 121),(R u57 Z2076 57),Z3245,(R u121 Z1252 121)⟩⟩,⟨⟨(R (R Z525 u67 67) u76 76),(R Z1477 u125 125),Z2339,Z3690⟩,⟨(R u50 Z854 50),(R u65 Z1673 65),(R Z2537 u114 114),Z4034⟩,⟨(R u70 Z1093 70),Z1892,(R Z2853 u120 120),(R (R Z4128 u56 56) u120 120)⟩,⟨Z1312,(R (R Z2168 u105 105) u122 122),Z3321,Z1312⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z1371 u123 123),(R u48 Z2229 48),Z3390⟩,⟨(R u6 Z638 6),Z1514,(R u48 Z2383 48),Z3758⟩,⟨Z935,Z1757,Z2700,Z4060⟩,⟨(R u71 Z1146 71),(R u7 Z1965 7),(R u57 Z3112 57),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R Z417 u105 105),(R u12 Z1389 12),(R (R Z2271 u76 76) u112 112),Z3545⟩,⟨(R u7 Z701 7),(R u32 Z1541 32),Z2421,Z3837⟩,⟨Z1004,(R Z1796 u67 67),(R Z2748 u125 125),Z4080⟩,⟨(R u57 Z1220 57),(R u71 Z2004 71),Z3200,(R u57 Z1220 57)⟩⟩,⟨⟨(R u12 Z480 12),Z1451,(R (R Z2325 u105 105) u125 125),Z3614⟩,⟨(R u65 Z821 65),(R Z1584 u96 96),Z2488,Z3877⟩,⟨Z1057,(R Z1851 u116 116),Z2820,Z4112⟩,⟨(R u121 Z1260 121),(R u57 Z2083 57),(R (R Z3258 u123 123) u125 125),(R u121 Z1260 121)⟩⟩,⟨⟨(R (R u12 Z553 12) u16 16),Z1481,(R u48 Z2343 48),Z3708⟩,⟨Z873,(R u65 Z1685 65),Z2606,Z4039⟩,⟨(R u70 Z1100 70),(R Z1902 u69 69),(R Z2857 u120 120),Z4134⟩,⟨(R Z1320 u122 122),(R Z2191 u59 59),Z3333,(R Z1320 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
