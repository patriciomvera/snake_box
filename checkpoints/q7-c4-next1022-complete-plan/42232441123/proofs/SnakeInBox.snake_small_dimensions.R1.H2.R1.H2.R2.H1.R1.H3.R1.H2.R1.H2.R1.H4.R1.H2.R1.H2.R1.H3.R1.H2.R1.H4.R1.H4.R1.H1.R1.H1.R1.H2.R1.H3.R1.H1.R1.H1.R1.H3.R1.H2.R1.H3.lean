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
private def s2475851 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 97318457409680) (lf 52232909905947) (lf 3375445)) (node (lf 401425) (lf 8389107765) (lf 1585318752055590944) (lf 12080021509)) (node (lf 120409073901723) (lf 118210990497987) (lf 909393) (lf 1638545)) (node (lf 100617059377319) (lf 13893198023) (lf 3293443) (lf 116560715481146))) (node (node (lf 1122437) (lf 1387141674136010772) (lf 6241869901) (lf 3375457)) (node (lf 29138736029715) (lf 4228341791) (lf 15973802150) (lf 15704342533)) (node (lf 14832607389) (lf 936859236700815496) (lf 8389615675) (lf 17046839422)) (node (lf 58826892337187) (lf 6107619411) (lf 3244303) (lf 117661971955796))) (node (node (lf 237585) (lf 105015642742935) (lf 139103053717661) (lf 3506545)) (node (lf 1237015) (lf 1144019321196298414) (lf 1071986469458493610) (lf 12214255623)) (node (lf 12819095703) (lf 129207314800843) (lf 141304224522429) (lf 12483625018)) (node (lf 4094042157) (lf 120960574849172) (lf 3277083) (lf 138553095848026))) (node (node (lf 647185) (lf 105016045559979) (lf 69825364451415) (lf 3539325)) (node (lf 48929945346069) (lf 13624713411) (lf 138554371571884) (lf 2031623)) (node (lf 6644097059) (lf 14027432133) (lf 141304358756543) (lf 15436513332)) (node (lf 7449468971) (lf 1777753) (lf 3359035) (lf 7449468971)))) (node (node (node (lf 1204359) (lf 1482915) (lf 104576584825608357357895706) (lf 3539285)) (node (lf 1450129) (lf 139100906021045) (lf 811075) (lf 12482723845)) (node (lf 1286173) (lf 127008023060679) (lf 1657385143260282928) (lf 14362484822)) (node (lf 127005875298467) (lf 16040714439) (lf 3514795) (lf 128655343566906))) (node (node (lf 73735) (lf 12685058197) (lf 6241820749) (lf 3514795)) (node (lf 46731190542357) (lf 8523341879) (lf 1925227) (lf 16912449541)) (node (lf 2214846487) (lf 1663051) (lf 8255266907) (lf 12482723864)) (node (lf 10994520702001000833058) (lf 6107586579) (lf 3277077) (lf 16644735060))) (node (node (lf 1286289) (lf 31339772813337) (lf 1135028616763637916) (lf 3506547)) (node (lf 47830836387863) (lf 1441185969646010416) (lf 893035) (lf 1638407)) (node (lf 1318945) (lf 1053962173398221003) (lf 139104060407996) (lf 14631108698)) (node (lf 15906218155) (lf 12617996333166656897046) (lf 3260715) (lf 16913318012))) (node (node (lf 1433745) (lf 12819325083) (lf 122610245099679) (lf 3441023)) (node (lf 84628054252200188107194376) (lf 5704818755) (lf 8523735119) (lf 17046757502)) (node (lf 1368227) (lf 15906611405) (lf 140754602934462) (lf 139650057355316)) (node (lf 12819243183) (lf 5973385241) (lf 3350935) (lf 12819243183)))) (node (node (node (lf 1597587) (lf 1499283) (lf 121510733373595) (lf 3490135)) (node (lf 1812127763) (lf 139100905971869) (lf 811045) (lf 14227767301)) (node (lf 6241361941) (lf 7896134315035445444742) (lf 141303956054201) (lf 1884305)) (node (lf 101716168335497) (lf 663631) (lf 3211529) (lf 14228717652))) (node (node (lf 1122439) (lf 1396149973103861798) (lf 8389369885) (lf 3359083)) (node (lf 83418980732527781374738436) (lf 69823216705591) (lf 109411845445267746617638954) (lf 1187847)) (node (lf 4228112411) (lf 58829979607107) (lf 1711436586065690716) (lf 14630469656)) (node (lf 129205167038635) (lf 12544182333624451366932) (lf 3375385) (lf 15436791894))) (node (node (lf 1417349) (lf 136901614297257) (lf 6376087631) (lf 3187075)) (node (lf 84023517438318590189256710) (lf 1441184869865881632) (lf 893005) (lf 14362001415)) (node (lf 270365) (lf 6241787981) (lf 1720444884832075870) (lf 16912810108)) (node (lf 15906349229) (lf 122610110881991) (lf 3424565) (lf 139653681234026))) (node (node (lf 1695879) (lf 1548349) (lf 140202699579551) (lf 1105925)) (node (lf 50031738707987) (lf 117111747322053) (lf 131407411994799) (lf 1376401)) (node (lf 3557138469) (lf 6375989323) (lf 17249059064) (lf 117659958689846)) (node (lf 16040452267) (lf 136903762026697) (lf 3522881) (lf 16040452267)))) (node (node (node (lf 73733) (lf 1482805) (lf 120960977551514) (lf 3440987)) (node (lf 10403111059) (lf 1135011022027194524) (lf 565285) (lf 14630469637)) (node (lf 10805813397) (lf 110514274869385) (lf 16711876792) (lf 2031761)) (node (lf 828755251310133384) (lf 5839167571) (lf 3244301) (lf 15705112682))) (node (node (lf 1122313) (lf 12819308727) (lf 121510733455517) (lf 3506539)) (node (lf 117110136348821) (lf 140200551866527) (lf 130307900137643) (lf 1376263)) (node (lf 14966595743) (lf 129206375243971) (lf 14020088513050138345532) (lf 16912449560)) (node (lf 1053937981860438178) (lf 121510330671253) (lf 3522841) (lf 139652339056726))) (node (node (lf 1679533) (lf 11585104751533025091626) (lf 8523604055) (lf 3416479)) (node (lf 819742003734659206) (lf 5033746499) (lf 139104127639725) (lf 1884167)) (node (lf 1335331) (lf 14027432139) (lf 1720444884026638398) (lf 13423247412)) (node (lf 3288719399) (lf 122060287959190) (lf 3408183) (lf 3288719399))) (node (node (lf 927837191354318982) (lf 8389107771) (lf 1144036915530023070) (lf 196613)) (node (lf 120407194837147) (lf 1630279) (lf 140203773452463) (lf 12215001142)) (node (lf 810742502000967812) (lf 14027448523) (lf 3195139) (lf 16644489270)) (node (lf 1450033) (lf 1794139) (lf 3342663) (lf 1450033))))) (node (node (node (node (lf 1204357) (lf 97318457376912) (lf 52232909840411) (lf 3391829)) (node (lf 663569) (lf 8389107757) (lf 1585318751787155488) (lf 12080685108)) (node (lf 120409073868947) (lf 127007083520195) (lf 909361) (lf 14227767313)) (node (lf 127005338443943) (lf 14966972619) (lf 3326211) (lf 117660227125306))) (node (node (lf 1220741) (lf 11363464596172608667668) (lf 8389369947) (lf 3408225)) (node (lf 46730922074131) (lf 8523341883) (lf 15503769766) (lf 15704563818)) (node (lf 8117414157133615939732) (lf 972888033719779464) (lf 8523833451) (lf 1376280)) (node (lf 58827831877675) (lf 5839151171) (lf 3293455) (lf 119860995244116))) (node (node (lf 368657) (lf 855785096552431766) (lf 1135028616763703500) (lf 3359091)) (node (lf 30238247673875) (lf 1144019321196298398) (lf 129758144315562) (lf 12214919222)) (node (lf 14966579351) (lf 129207314768067) (lf 140754468831452) (lf 1638568)) (node (lf 7315267629) (lf 990910679573102740) (lf 3211559) (lf 139652607492186))) (node (node (lf 385055) (lf 12685107371) (lf 69825364418591) (lf 3359103)) (node (lf 84628054252200188107210772) (lf 13624729795) (lf 1957999) (lf 2031751)) (node (lf 11476967587) (lf 14832771277) (lf 140203773386943) (lf 128654940913716)) (node (lf 4228243495) (lf 5973401685) (lf 3391803) (lf 4228243495)))) (node (node (node (lf 1335431) (lf 1482899) (lf 104576584825607806998102042) (lf 3359063)) (node (lf 1712273) (lf 139100906021037) (lf 811043) (lf 12483338298)) (node (lf 2214830107) (lf 127007486173379) (lf 1007715) (lf 14630469649)) (node (lf 127005875364007) (lf 16040845519) (lf 3547567) (lf 16644522042))) (node (node (lf 188423) (lf 846777897163456660) (lf 8389369941) (lf 3539297)) (node (lf 46732801155093) (lf 8523341855) (lf 61030076801099) (lf 16912523388)) (node (lf 4228128799) (lf 50033081294923) (lf 8255266875) (lf 1638424)) (node (lf 10994736874783114616866) (lf 1744981) (lf 3326229) (lf 138552693194836))) (node (node (lf 1417361) (lf 3825655833) (lf 1135028616360984732) (lf 3539315)) (node (lf 47832447000599) (lf 1441185969646010400) (lf 8389501035) (lf 1638535)) (node (lf 2214846489) (lf 1679437) (lf 2089087) (lf 1884328)) (node (lf 11879686309) (lf 12617969311018801217558) (lf 3309867) (lf 17047535742))) (node (node (lf 1695889) (lf 105015911211163) (lf 140202699612367) (lf 3473791)) (node (lf 1269787) (lf 5704884293) (lf 8523735087) (lf 196625)) (node (lf 1400995) (lf 5436465227) (lf 140203706269886) (lf 102266795671606)) (node (lf 16040468655) (lf 119311441764553) (lf 3375425) (lf 16040468655)))) (node (node (node (lf 1597603) (lf 1532067) (lf 122060556427466) (lf 3539287)) (node (lf 10134659219) (lf 851282596235411612) (lf 7315677253) (lf 14228168788)) (node (lf 10537361557) (lf 8486430125394151096454) (lf 17181909208) (lf 15704342545)) (node (lf 101716705222793) (lf 663629) (lf 3227913) (lf 14362935382))) (node (node (lf 1237127) (lf 1396149973103861782) (lf 105181121517887267174711324) (lf 3391851)) (node (lf 83418980840616371454885892) (lf 69823216672799) (lf 109412288176133265261412394) (lf 1187975)) (node (lf 6375596059) (lf 12175328513094859710530) (lf 1711436586065690684) (lf 1884184)) (node (lf 129205167055019) (lf 12544200349672429617172) (lf 3408153) (lf 128657222615126))) (node (node (lf 1679493) (lf 136901614280873) (lf 8523604059) (lf 3219847)) (node (lf 118208171532435) (lf 1597507) (lf 8389501005) (lf 14362402902)) (node (lf 270361) (lf 6241755205) (lf 1720444884832075838) (lf 17047027838)) (node (lf 8707709976289488486564) (lf 122610110881943) (lf 3506485) (lf 16913465468))) (node (node (lf 1433759) (lf 4094124085) (lf 1144036915530088654) (lf 1106053)) (node (lf 10404224882845128286226) (lf 918844288368394372) (lf 140203773485263) (lf 12080021521)) (node (lf 95119098552483) (lf 7449731147) (lf 17249042680) (lf 119858981978166)) (node (lf 12819226791) (lf 119311374647496) (lf 3547567) (lf 12819226791)))) (node (node (node (lf 172037) (lf 1387141674337476644) (lf 122060489179290) (lf 3490139)) (node (lf 1237139) (lf 1564735) (lf 1603340847549022244) (lf 14630821978)) (node (lf 14832378013) (lf 119310502125705) (lf 8523849851) (lf 16912449553)) (node (lf 828759099802173576) (lf 6107603027) (lf 3260685) (lf 2031816))) (node (node (lf 1188959098322862084) (lf 12416639143) (lf 139103053766861) (lf 3539307)) (node (lf 810733704834072708) (lf 140200551833775) (lf 131407411765419) (lf 1376391)) (node (lf 10671579287) (lf 129207314784459) (lf 1711436585126035516) (lf 17046683672)) (node (lf 1053944579064422562) (lf 120960776315076) (lf 3162395) (lf 15436824666))) (node (node (lf 918828892453732484) (lf 11585104751533025091610) (lf 6376054815) (lf 3441021)) (node (lf 963857191810515078) (lf 6644392003) (lf 138554371817676) (lf 1884295)) (node (lf 2617548835) (lf 13758980293) (lf 14093884496544365527102) (lf 116560312827956)) (node (lf 4228259887) (lf 118761685827734) (lf 3424567) (lf 4228259887))) (node (node (lf 1187857) (lf 68723570860085) (lf 1144036915261587614) (lf 1089560)) (node (lf 120407060603027) (lf 47834057990211) (lf 1076488969238724782) (lf 12482723857)) (node (lf 1368103) (lf 14027448519) (lf 3219847) (lf 138550679928886)) (node (lf 401455) (lf 52233044189259) (lf 3260747) (lf 401455))))) (node (node (node (node (lf 1335429) (lf 1499317) (lf 104576584825608357357961290) (lf 3424597)) (node (lf 1187977) (lf 68723570810925) (lf 1585317652275527712) (lf 12214255621)) (node (lf 837756402579759250) (lf 118211393167559) (lf 7449747505) (lf 14228267092)) (node (lf 127005875314855) (lf 16040714443) (lf 3416479) (lf 119859250413626))) (node (node (lf 1351813) (lf 12685090997) (lf 6241869853) (lf 3440993)) (node (lf 46732801122323) (lf 4228309039) (lf 130857387475110) (lf 2031621)) (node (lf 1302559) (lf 972891882211819656) (lf 8523833435) (lf 12080021528)) (node (lf 58827831894059) (lf 5839151123) (lf 3178773) (lf 15436775508))) (node (node (lf 630801) (lf 1515577) (lf 995415378645057692) (lf 3391859)) (node (lf 47830433718291) (lf 1144019320927797406) (lf 130857655943338) (lf 12482723847)) (node (lf 14966841503) (lf 981897982156300482) (lf 140754468831420) (lf 14228455508)) (node (lf 4094009381) (lf 1761367) (lf 3227943) (lf 15705358442))) (node (node (lf 9961593105864873607174) (lf 12685107355) (lf 122610245099727) (lf 3383707)) (node (lf 84628054252196339615170568) (lf 111063963566275) (lf 8523735147) (lf 16912539772)) (node (lf 1351843) (lf 14832738501) (lf 140754603065566) (lf 16644472884)) (node (lf 7449600047) (lf 48934106603545) (lf 3440955) (lf 7449600047)))) (node (node (node (lf 1597575) (lf 1532087) (lf 122610379350219) (lf 3408215)) (node (lf 1543675923) (lf 139100906021021) (lf 7181459523) (lf 1638405)) (node (lf 1946378261) (lf 127008023044291) (lf 1007699) (lf 14630920282)) (node (lf 6715398561535624495238) (lf 8781650092566125297862) (lf 3383707) (lf 138550948364346))) (node (node (lf 319495) (lf 1499191) (lf 6241820701) (lf 3375461)) (node (lf 46732801187861) (lf 34638576148527) (lf 109412288176133265261609034) (lf 17046683653)) (node (lf 6375612447) (lf 58829979623499) (lf 8255135803) (lf 14227767320)) (node (lf 102816082665643) (lf 12544200349672429731908) (lf 3211543) (lf 139652204838996))) (node (node (lf 1679505) (lf 3825639449) (lf 1826911) (lf 3252619)) (node (lf 47832446984211) (lf 1441185969645944864) (lf 8389501035) (lf 14227767303)) (node (lf 270367) (lf 5436448843) (lf 69827243663455) (lf 15704850538)) (node (lf 15906250925) (lf 12617996333166656798742) (lf 3375413) (lf 16644915306))) (node (node (lf 1302663) (lf 12550758555) (lf 140202699612319) (lf 3506559)) (node (lf 50031738724379) (lf 117111478853827) (lf 140203773485287) (lf 1187864)) (node (lf 1351717) (lf 5436465223) (lf 141304359002361) (lf 13423263798)) (node (lf 11745452199) (lf 136903762043093) (lf 3408193) (lf 11745452199)))) (node (node (node (lf 873787397950718084) (lf 1532051) (lf 122060556427418) (lf 3359067)) (node (lf 10403094675) (lf 1135011022429913260) (lf 7315677221) (lf 14362001413)) (node (lf 12684861595) (lf 8486466157489772093574) (lf 17181909176) (lf 15704662122)) (node (lf 6789194545579406164104) (lf 114912791199888) (lf 3178765) (lf 14631370842))) (node (node (lf 1368199) (lf 1396146674501730326) (lf 121510733455565) (lf 3441003)) (node (lf 117108525670547) (lf 140200551866551) (lf 131407546245323) (lf 196615)) (node (lf 6375596055) (lf 120410416455883) (lf 1711436586065559612) (lf 15704342552)) (node (lf 129205167022243) (lf 121510599237829) (lf 3424537) (lf 16644751446))) (node (node (lf 1417373) (lf 101717040857256) (lf 6376087583) (lf 3375485)) (node (lf 118209782145171) (lf 4765294659) (lf 8389500973) (lf 14630469639)) (node (lf 10805821584) (lf 7315628109) (lf 1720444884831944766) (lf 100067638165556)) (node (lf 1433647) (lf 122609976533143) (lf 3522869) (lf 17047683198))) (node (node (lf 1695903) (lf 4094124077) (lf 1004422578034032798) (lf 1187845)) (node (lf 10404368998033204142098) (lf 954875284410613892) (lf 140203773485231) (lf 12080783412)) (node (lf 99517413531813) (lf 7449862223) (lf 3162371) (lf 15436529718)) (node (lf 16040452263) (lf 136354006221012) (lf 3391811) (lf 16040452263)))) (node (node (node (lf 303109) (lf 1387141674337476628) (lf 1810525) (lf 3342685)) (node (lf 1269907) (lf 4228341815) (lf 131407143297191) (lf 1884165)) (node (lf 12684861589) (lf 972891882211819716) (lf 8389615723) (lf 16912621692)) (node (lf 828759099802157192) (lf 5704933443) (lf 3162383) (lf 16913072252))) (node (node (lf 756683911430455428) (lf 105015777091751) (lf 139103053766813) (lf 3285391)) (node (lf 954848892909928580) (lf 140200551833759) (lf 130857723322570) (lf 12080021511)) (node (lf 12819095707) (lf 120410416439491) (lf 141304224653533) (lf 12080971828)) (node (lf 1417261) (lf 120960776315028) (lf 3195163) (lf 128657491050586))) (node (node (lf 253969) (lf 11585104751532957843482) (lf 8523604047) (lf 3473789)) (node (lf 963870385950048390) (lf 97322144410151951708749891) (lf 138554371817644) (lf 15704342535)) (node (lf 2885984291) (lf 14832738507) (lf 141304358887647) (lf 117659824472116)) (node (lf 7449485359) (lf 999917878962077846) (lf 3506487) (lf 7449485359))) (node (node (lf 139273) (lf 4094074925) (lf 1585318752055656528) (lf 1376261)) (node (lf 120409073885339) (lf 1468216364241534982) (lf 1144045712696787118) (lf 12483436602)) (node (lf 1324083581831888902) (lf 14966989007) (lf 3227907) (lf 139650191573046)) (node (lf 401453) (lf 51133398278171) (lf 3391821) (lf 401453))))) (node (node (node (node (lf 1597573) (lf 1532085) (lf 104576584825608357357961242) (lf 3490133)) (node (lf 1319057) (lf 68723570810909) (lf 876643) (lf 12214902838)) (node (lf 981871590655615122) (lf 127007486189767) (lf 663601) (lf 14362001425)) (node (lf 127005338427555) (lf 14966972615) (lf 3449251) (lf 15436562490))) (node (node (lf 1613957) (lf 12416622741) (lf 68725718605909) (lf 3490145)) (node (lf 29139004497941) (lf 4228309023) (lf 130857387475110) (lf 2031749)) (node (lf 2214846491) (lf 972891882211803272) (lf 8523833403) (lf 12214255640)) (node (lf 58827831861283) (lf 6107586627) (lf 3195157) (lf 128657088397396))) (node (node (lf 9887797121271134814212) (lf 3825655861) (lf 1135028616763703452) (lf 3424627)) (node (lf 30238650343447) (lf 4228358177) (lf 1941613) (lf 12483354682)) (node (lf 8191210140627843104918) (lf 1053955576194228418) (lf 140754468700348) (lf 14362673238)) (node (lf 11611234469) (lf 12617996333166656897094) (lf 3309863) (lf 2031846))) (node (node (lf 1302673) (lf 12819325099) (lf 140202699612375) (lf 3408255)) (node (lf 84628054252200188107210760) (lf 1613893) (lf 7449960495) (lf 17046683655)) (node (lf 11476983971) (lf 15906480325) (lf 140754603065534) (lf 138550545711156)) (node (lf 11879702695) (lf 5973401625) (lf 3522875) (lf 11879702695)))) (node (node (node (lf 1335443) (lf 1499299) (lf 122610379350171) (lf 3424599)) (node (lf 1812111379) (lf 139100905971885) (lf 7181459491) (lf 1638533)) (node (lf 6241394717) (lf 127008023109831) (lf 203417839222866) (lf 1884177)) (node (lf 8486322024707295297670) (lf 1712209) (lf 3178761) (lf 139650460008506))) (node (node (lf 581639) (lf 11437260579666835849238) (lf 8389369933) (lf 3424613)) (node (lf 83417800140907063963435012) (lf 34638576148511) (lf 109412288176133265261609002) (lf 17046741118)) (node (lf 2080595991) (lf 58829979639883) (lf 2072701) (lf 14362001432)) (node (lf 129204227498147) (lf 12544200349672429731860) (lf 3277079) (lf 119861129461846))) (node (node (lf 1286277) (lf 136901614297269) (lf 6376087639) (lf 3449251)) (node (lf 47832447049751) (lf 1441185969377509408) (lf 1024109) (lf 14228185172)) (node (lf 2214830105) (lf 5436448837) (lf 69826438225983) (lf 2031784)) (node (lf 15906218149) (lf 12617996332616565440534) (lf 3391797) (lf 138554169589866))) (node (node (lf 1433735) (lf 855787295844155546) (lf 140202699579599) (lf 3539327)) (node (lf 50031738740763) (lf 117111747289283) (lf 131407411994831) (lf 1376273)) (node (lf 3557072931) (lf 5302214727) (lf 17249059068) (lf 116560447045686)) (node (lf 12819226795) (lf 136903762043081) (lf 3440961) (lf 12819226795)))) (node (node (node (lf 1089541) (lf 837769598329962642) (lf 999920078253801626) (lf 3391835)) (node (lf 1220755) (lf 1135011022429913244) (lf 6644342821) (lf 14362386518)) (node (lf 14832345243) (lf 8486466157489704943750) (lf 140754200232120) (lf 2031633)) (node (lf 792726454291169416) (lf 114912656949392) (lf 3195149) (lf 1884360))) (node (node (lf 1630343) (lf 1396149973036613654) (lf 139103053766869) (lf 3457387)) (node (lf 117110136283283) (lf 140200551866543) (lf 131407546245291) (lf 1105944)) (node (lf 12819112095) (lf 120410282221763) (lf 14020088513050138345532) (lf 2031640)) (node (lf 837765199746654370) (lf 119311307415701) (lf 3490073) (lf 138552827412566))) (node (node (lf 1679517) (lf 1531963) (lf 6376054863) (lf 3391869)) (node (lf 118209782210711) (lf 5033730115) (lf 139104127639757) (lf 14630838362)) (node (lf 10805805200) (lf 100344827939109294114947140) (lf 14093884496544365527102) (lf 102266661453876)) (node (lf 3288719403) (lf 122060287959238) (lf 3359031) (lf 139654889193596))) (node (node (lf 1695919) (lf 4094124061) (lf 1144036915530088606) (lf 1187973)) (node (lf 102815008792731) (lf 954875284611965060) (lf 140203773452495) (lf 12214255633)) (node (lf 810740302977712260) (lf 100949364644900102929465414) (lf 3187075) (lf 128655075131446)) (node (lf 16040583343) (lf 136354006204616) (lf 3227975) (lf 16040583343)))) (node (node (node (lf 565253) (lf 1387139475112755220) (lf 6241869909) (lf 3318163)) (node (lf 1220629) (lf 4228341807) (lf 15973802182) (lf 1884293)) (node (lf 14832345237) (lf 7969930299079227113608) (lf 8389615707) (lf 17046683665)) (node (lf 1400875) (lf 5704933395) (lf 3211535) (lf 17047289982))) (node (node (lf 900799099506311300) (lf 12819292327) (lf 139103053717709) (lf 3482023)) (node (lf 954862087049461892) (lf 860289795624386718) (lf 130857723322538) (lf 12080701492)) (node (lf 14966579355) (lf 129206509461699) (lf 141304224653501) (lf 12215189558)) (node (lf 3288703013) (lf 118761551593620) (lf 3244315) (lf 16644784218))) (node (node (lf 385041) (lf 12819341499) (lf 8523603999) (lf 3506557)) (node (lf 18143619768341) (lf 13356277955) (lf 130307833036972) (lf 15704580202)) (node (lf 2886000675) (lf 15906480331) (lf 141304358887615) (lf 119858847760436)) (node (lf 3154468903) (lf 122060220711062) (lf 3522871) (lf 3154468903))) (node (node (lf 270353) (lf 4094074909) (lf 1585318752055656480) (lf 1376389)) (node (lf 120407194820755) (lf 113812943986883) (lf 1144045712428351662) (lf 1638417)) (node (lf 127004935774371) (lf 16040730831) (lf 3260675) (lf 13423296570)) (node (lf 97318524526761) (lf 52232909905995) (lf 3440975) (lf 97318524526761))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f66082800300b5 0x1f6e3d483e30f69 0x128a3eec24b0df1 0x1f8618487df830a) (w 0x12f23f1c17f0945 0x161c32d47e585c2 0x1fa62cf80648fcf 0xcf417247eb8af6)) (q (w 0xf5a3f7c2ff0fdb 0xa0429947f18612 0x154a3fac4cf0fe7 0x11ac20947f78562) (w 0x16a3fdc3410ff3 0x159a3fec4d909ae 0x15b42b247ff8ada 0x200e33285d69003))) (q (q (w 0x11c2ba86510b29 0x130a403c001100b 0x15d400048098686 0x11c2bd85968aeb) (w 0x522cfc59f1017 0x1ff2406c213042a 0x10ec02d480f851a 0x40b888049023)) (q (w 0x204e2c68600900b 0x20562c285cf0439 0x8ca409c8130c15 0x40c20a48178196) (w 0xae4238856a9033 0x6b60d6826e9037 0x150a132c2650829 0x7dc03c481d86be)))) (q (q (q (w 0x19543328630903f 0x121c26684ac9043 0x121c26484ae9047 0x6d60da84c4904b) (w 0x209e27c838900f1 0x8ca40fc389103d 0x176c10e82cb01be 0x16342c385cd0bd6)) (q (w 0xf62414c6630cd2 0x1224000482b87da 0x20722bdc57b0af2 0x1354023481d86ba) (w 0x9ec10d44d389a6 0x170431e85c8905b 0xc241f783da8b93 0x20c61cd8690905f))) (q (q (w 0x17da419c3eb07b5 0xc2425145f78c9a 0x20de3278668906b 0xc2441948398c1e) (w 0x7400d821e9077 0x17862c685e0907b 0x522e2c64d0b89 0x14d241fc211041e)) (q (w 0x119c1ef48418846 0x211633286629087 0x180a423c2530a31 0x18a42e948498cb2) (w 0x87c426c6071097 0x21462c48606909f 0x1752429c4670ad1 0x138c25045d58b16))))) (q (q (q (q (w 0x215e23483de90ab 0x173242cc44d07b1 0xfbc289485b9006 0x217e1f6851290bb) (w 0x1462430c24f0a31 0x196432b486387da 0x219e21583b290cb 0x21a623283410835)) (q (w 0xec2435c2790a69 0x93c28a486d8732 0x7c00d886c90df 0x21ce1a1841890e3) (w 0x16f243ac3f10a31 0xaa411845bd8ca6 0x1074138854690ef 0x15541ba855290f3))) (q (q (w 0x21ee423867c86eb 0x163433188590aa9 0x21fe1f0851290fb 0x1a022ddc6510b75) (w 0x21ee165828110f6 0x22062eb86650bd5 0x211a41bc8370aa5 0x18a42db488387da)) (q (w 0xf6c184868c8b6f 0x19642e7488587c2 0x145a444c5ed110f 0x108c23f488b849e) (w 0x223e1028680911b 0x16cc2c285cf107a 0x224600d801901d2 0x1892449c24d111d)))) (q (q (q (w 0x225630284850b0e 0x16ca44bc1f300f1 0x21143104899910e 0x2276184849e9137) (w 0x11bc44fc4f70ac9 0x228e22c85549143 0x1812452c1850941 0x1f9c2e848a78fce)) (q (w 0x1a54442869c8fcf 0x87c44748858182 0x223e2d985850b9e 0x14d2454c3e1108d) (w 0xf8428c48ab8fce 0x22be1288518915b 0x3a2442c3e71109 0x21f42d848b182a6))) (q (q (w 0x6c00c815301d2 0x21f634a88850182 0x16d42c385ef10f5 0x15b4354815301d2) (w 0x6c00c887d0d5a 0xfbc346487b910a 0x21ee34a887b0d1b 0x1a1243ec4cf0a61)) (q (w 0xa8c1548689041a 0x108c34c487b90f6 0x22ce226846708fe 0x22cc41588670d21) (w 0x16142c386030c4a 0x54c07485b30b6a 0x21ec356856d0d52 0x30400f801b0032)))))) (q (q (q (q (q (w 0xc4a43dc695110a 0x151c35448b385be 0xb2c20e842b04e2 0x161c30185ef0766) (w 0x3a42d985b50b0a 0x7c00d801902a6 0x22d643d85128d53 0xecc20f88530d31)) (q (w 0x214e2d985850c06 0x1aa61f686a90d21 0xaa4074888f0d09 0x7400d801902a6) (w 0x3a442986ac911f 0x1aa414d8153111e 0x21ec45a83ed0d22 0x221400f801b0032))) (q (q (w 0x91428c46a98d2a 0x180c32c862290a7 0xece44a83b290f7 0x1aa4346c68d10a5) (w 0x82400a46a98d2a 0xeec1de82df016e 0xf6c226847f083a 0x1a0434883ed1056)) (q (w 0x180c312821f0762 0x16d42c285870b9e 0x5c0a980e90b66 0x7c00e801b0032) (w 0x106a00bc50d0ce2 0x1a3400b45cf8206 0x221406086950d52 0x1a140a98890802f)))) (q (q (q (w 0x19c600b80cb110a 0x19c2346c27b04b5 0x5c06586851126 0x7c00d8866802f) (w 0x5e00b86a4803f 0x182a338c4cf0a65 0x193c30746a98cca 0x219e41c83c690a7)) (q (w 0x18b2442c2a90aa9 0x1164442488f8cca 0x224e42286549123 0x5c33c48958a62) (w 0x22d615888a2802f 0xa7445bc17b0461 0xbe425348b98942 0x22f60bd84a69177))) (q (q (w 0x127a45fc5251109 0xffc28748c1860e 0x16343188643095a 0x20421ffc5390caa) (w 0xfb43d64631887a 0xd9417a48118f72 0x23160c2819a9187 0x1fda463c09b01b1)) (q (w 0x14d432a858d0cc6 0x15414a48c98a36 0xd6c17a4295852e 0xa8c2ab429785c2) (w 0xcc419688068aaf 0x101c20280ed01e2 0x872465c1a3034e 0xa0429a48cd8156))))) (q (q (q (q (w 0x23462668530919f 0xc822bac5770ae9 0xf1c1d882f905ce 0x15de3f585968763) (w 0xe642cbc0ab075d 0xfbc38486ed0fd7 0x165402348d387c2 0x235613982ca8b2b)) (q (w 0xb42436c0ab10d9 0x19246bc1c5037e 0x54c168459f8b3e 0x15e6329857891b3) (w 0x176a46dc0010b86 0xaa441bc231106e 0x1c14436870891bb 0xf8438083f107de))) (q (q (w 0xc841f9486d8c06 0x150c1e5843705f2 0x162438e870d0c22 0x143c2ee851d0a52) (w 0x2141e280cb046a 0x237e37683e10116 0x1c02470c3ef0e01 0x239638288e387e2)) (q (w 0x238438488df0732 0x1bb426f886d05ce 0x144412986f90dea 0x6740bd8185048a) (w 0x12c3888719032e 0x121c0448085009a 0x21b6322816d0e2a 0x14ca46fc56d0a85)))) (q (q (q (w 0x19942d848e7899a 0x82c00a48e98bae 0x21b437848eb8412 0x23b614e823290db) (w 0x81437c88ef8196 0x23ce1d1857491e3 0x23d604480850339 0x1c2247bc0cb0dd9)) (q (w 0x5ec11a80cb11c2 0x9440cb86f90dda 0x5b404480850de2 0x54c07148f9848a) (w 0x23f612986f091f7 0x21b42c285d911f1 0x54c376486d8e32 0x23fe2b6851491f3))) (q (q (w 0x5b443688f50de1 0x139422c855090db 0x17c247ac56d0e42 0xd1c20d458b8b16) (w 0x240626f85448be3 0xf1c481c2f90641 0x241e0c484a2920b 0xeba484c189094d)) (q (w 0x1164390490b8732 0x181448588e4921b 0xf84298865b0b0e 0x2392470c8e10e12) (w 0x1c5428e88e10856 0x2396129851491c3 0x104a321c6430a1d 0x183c1d8490f886e))))))) (q (q (q (q (q (q (w 0x19a42c685870c02 0xe6404580850cc6 0x244627285508763 0x1c8429184590762) (w 0xfc438283e10e2a 0x23d42a149138e02 0x242c20e842b0e3a 0xe64321858d0c02)) (q (w 0x242c426822091eb 0xa24138841d0dea 0x1bf42b685450a86 0x23d428e852b0e3a) (w 0x121c026804b09be 0xec4489886d0e2a 0xf8438083f10e0a 0xec635485cc8443))) (q (q (w 0x22404282511189 0x15b4470871c91eb 0x8ca470c7150992 0xa6c37a821f10b6) (w 0x14542b4824504a6 0x23d437c80cb11c2 0x1bb443686f10e22 0x8864898221089a)) (q (w 0xeb242dc44f08f9 0x5ac0db48e18732 0x159c2a284bf04c2 0x872130c0690096) (w 0xc9438043b18762 0x245606583c89227 0x11fa48bc2730df9 0x1614311891982a6)))) (q (q (q (w 0xf8c055890b0c06 0x246e38286ed0c07 0x182c2c6862108fd 0x247606581530792) (w 0x222c37c891f8dda 0xf8c2b6891b0dea 0x134024847b0896 0x113420e806b00ce)) (q (w 0x1c6438287090732 0x1bb405586f49117 0x183432c86449237 0x184431485dc9243) (w 0x1be410689169247 0x182c2e98915043a 0x1804303858d0b12 0x9141cc88d30156))) (q (q (w 0x245449188f08b13 0x81410386f90dfa 0x1bb41f985890dea 0x1c1438483e30732) (w 0x107447f8589848a 0x112c445844d07ea 0x19c23d804d0092 0x193c2ed488b80d6)) (q (w 0x8c4478c6690bb7 0x246248bc2a9110a 0xfbc28c492587d2 0xc241f78324924f) (w 0x1c44494c08b010a 0x22c04283249257 0x24462918910925b 0x24ae380892b0e31))))) (q (q (q (q (w 0x223c2eb488b9116 0x1c642b6885e8baf 0x12402684670892 0x10dc23c488f9116) (w 0x24be445806b00ce 0x1bf2498c8650c45 0x15541518933841a 0x14d432a858d0cc6)) (q (w 0x107412786f50502 0x24bc38e851b089a 0xfb428c888f0e42 0x154249ac7191116) (w 0x1bf249bc5311126 0x9e437a8939840e 0x195449dc5350502 0x146c44286630b1a))) (q (q (w 0x12f22c6c6f90e42 0x163438e466389fe 0x223c497844d083a 0x175410d458d926a) (w 0x24c06c488f8cc2 0x11ea497c0670d66 0x24d62c6806b00ce 0x1ac033843708e9)) (q (w 0x1882445c58d1116 0x1484435493d8d52 0x148413d853490d7 0x250613184c2927f) (w 0x23de12288f70465 0x24ea4a1c87f0e31 0x11fc31185850cae 0x247c376850d02a6)))) (q (q (q (w 0x1c74226841d1286 0x247e2c687091116 0x147426384bd0e29 0x11fa49dc5350a76) (w 0x1614311894391f2 0x1bd4140893b0cae 0x21ac49c493b8e3a 0x250c31185850cae)) (q (w 0x1bb249cc71d1276 0x103449c893b87ce 0x19c48f855d08ea 0x1c24226841d00d6) (w 0x247e44589350b1a 0x1614311893b1285 0x113420e886b0cae 0x222c38e858d0e12))) (q (q (w 0x161648f86f91266 0xd0c404826d0835 0x222e41084ae8b1b 0x203448fc4e10b19) (w 0x1acc026804b0cee 0xbb438049358b0a 0x86c04f886d077e 0x196c2c385d1043a)) (q (w 0x1bd412382810a76 0x83440682070df2 0x132c20e86b30cee 0x112422589350e2a) (w 0x12438c856d0e3a 0x40c2f84587809a 0x147446849358022 0x23e647c82ca91a3)))))) (q (q (q (q (q (w 0x11fa313c6290c4d 0x113c48c49399136 0x111447187189287 0x1924a2c049009a) (w 0x248c11945a18b42 0x32c12589150552 0x25261518552928f 0x181e303884b0439)) (q (w 0x1122425c2f9078d 0x1be24a5c049009a 0x228c44882a31266 0xf1a499c70d0a4a) (w 0x1c0449682f91276 0x24cc334864f0c1e 0x1c8422989450742 0x24b64a5870d0ada))) (q (q (w 0x24c497824f0175 0x24a418682f3077e 0x20ac28c83d70e22 0x19dc026892d0e12) (w 0x24b64a285850092 0x144a47cc24511f1 0x111438c8945125a 0x20fa496c049009a)) (q (w 0xb3a41fc6770d66 0x274082492f8a0a 0x24ee03380491267 0x25162c285870ad1) (w 0x177a4a5c5230aa5 0x176c11945df8be6 0x1fc24a7c65b129b 0x91c4a7495187d6)))) (q (q (q (w 0x24ac3844953919e 0x16d632785b49257 0x246a4aac56d0a25 0x1c1428a822111fa) (w 0x23f6495892d086e 0x127c2a882f910cd 0x13f422c84e50a46 0x1ac47e856d0e42)) (q (w 0xe641f0871500d2 0x24ac49684370e0a 0x18a4336855091fb 0x238c225491b8c22) (w 0x238e02688fd0092 0x244a317c64f0c5d 0x193c30783c705f2 0x148c22c85510cd2))) (q (q (w 0xf8c2b6872109ca 0x10dc38285130732 0x24ac496808b010a 0x23f647a86f08c1f) (w 0x1c8422c88951221 0x244e38e84cb0a3a 0x23e414e88fd0df1 0x14dc32b86590bda)) (q (w 0x244c2c386fd04f2 0x1474495841d0a32 0x238c307871d0996 0x183e47185130e2a) (w 0x1812471c4ed0ac9 0x229c1d646058c9e 0x8e415f48f98a62 0x13b42b2856b0b0e))))) (q (q (q (q (w 0x183c2c2806900ce 0x106c48f893a8473 0x161e025804d0686 0xac433485db11ed) (w 0x146411c8721116a 0x1be4290870107e2 0x161c406883f0dfa 0x1acc026871d0896)) (q (w 0x24ac2c280490cee 0x23aa11cc60f125a 0xf2a2c3c6770d66 0x180406586650c16) (w 0xc8446982f90dda 0xe640458085064e 0x1be42c386f50e02 0x19dc02682f5107e))) (q (q (w 0x1622305c70507c6 0x25142898515121a 0x24ec2c682690a7a 0x107430583430836) (w 0x183c49583c50b0a 0x8e64968239086e 0x242a2c4c51b0a61 0x8e4388460b81be)) (q (w 0x1592307c7190473 0x9c1e0480d8ae6 0x24841e3483f8046 0xfc43ca48d38a1e) (w 0xb841a348eb8f7e 0x1676328859c91ef 0x1f12328c1150831 0x1b8c03c490d890e)))) (q (q (q (w 0xaf423885689227 0x24861f683bc923f 0x24ae0118027077d 0x225a496c2b70acd) (w 0x19142874897806a 0x24ee13c87888c8b 0xa4a4a2c3e311c1 0xf1a4abc05700b2)) (q (w 0x256622b848306da 0x256e220843f00b5 0xb024aec4630aa9 0x20aa160c2c300e6) (w 0x16a161c141028a 0x104c0e88115103a 0x257e21b8547082a 0x258602b805509bd))) (q (q (w 0x13724b1c2b104b5 0x1e8a26dc4db00b2 0x119c2b544dd8742 0x259e18083d692cb) (w 0x24524b4c30107b5 0x32c396496b9072 0x25be211853092db 0x58c0bc49718a3e)) (q (w 0x25ce26487a682c7 0x24bac09f0439 0x146c29945798af2 0x25e6432860c92ef) (w 0x92411a89230799 0x108c3d1497b8196 0x196432b867092fb 0x11841d083c68caf)))))))) (q (q (q (q (q (q (q (w 0x29c143821c92ff 0x134e2bb84d2814f 0x2606159845f0aa9 0xa1c142842f008d) (w 0x14d24c1c5330a62 0x26042698431050e 0x167403242878a36 0x26042bb898289a7)) (q (w 0x146c27484eb050e 0x15de32c8632850f 0x18da2cec64f0ba1 0x226c24145d18c7e) (w 0x18de12488168c67 0x12f231fc9150e59 0x129a4c0c34109de 0x16414c4983861e))) (q (q (w 0xb2a4c2c1210896 0xa5a4c3c153049a 0xd6c47b4297804e 0x5de012817691ef) (w 0xbda0bcc02502f1 0x9c17942f7804e 0xbd601382f485e7 0x8020c7c035031d)) (q (w 0xd40c642018112 0x37601980dc831b 0x36206dc03301b5 0xdc40f40d98066) (w 0xfe018803e903f 0xf20abc08702ad 0x21c0aa403d8062 0x5560448202810f)))) (q (q (q (w 0x2fa05ec0230179 0x8c05d40bf8046 0x80e04583948177 0xc4a1cac08b072d) (w 0xdc18a4313806e 0xc4601b8310862b 0x231a18bc037062d 0x9c46143978066)) (q (w 0x22ce01b88b29187 0x208a0b1c1c702c5 0x146c3f941c78a3a 0x2be00d80ae9047) (w 0xbf201dc0190075 0xb40be42fd805e 0x1fde29387f682fb 0x2c2059c01b0165))) (q (q (w 0xac06840b18036 0x209e01b882681a3 0x98245ac5271169 0x149c2ab42618ada) (w 0x20a612488288aaf 0xffa463c52b1195 0x15f400043ff8a3a 0x15fe2bf80008afb)) (q (w 0x22c0c5810001 0x166c02340018b06 0x11e2cc80468b07 0xb72032c5a300c9) (w 0x17f41ab42dd8bea 0xdde2ff837686af 0x143a2ccc6470a1d 0x192c287459b8c92))))) (q (q (q (q (w 0x168e31486108a1f 0x16e22fac6290c35 0x17cc2f345b98be6 0x17ce33286148bcf) (w 0x178a2fec6650c85 0x196430b45e38cb2 0xb7632c82dc8bff 0x19121abc65906ad)) (q (w 0x193c2cc46118cb2 0x169e32985a68b33 0x15f22c9c64d0b25 0x18f42fd457d8c9a) (w 0x15fe31e857e8bf7 0x16022c1c63d0b05 0x187c03245818c3e 0x16ae2f485aa80cb))) (q (q (w 0x52000c5e90001 0x1c400a40338066 0xc6018801480e3 0x5201ac0350029) (w 0x1b400a4037806e 0x1be037801480db 0x522f4c6b30029 0x1b1c00a46158dae)) (q (w 0x186e35d80148c2f 0x5230fc6db0029 0x1afc00a46298d6e 0x190e36580148c7b) (w 0x52322c6df0029 0x1b8c00a46478dd2 0x192e37280148c93 0x52326c6c30029)))) (q (q (q (w 0x1b4c00a464f8d9e 0x260048078802b 0x1e2005c00b00f1 0x19cc03c400d801a) (w 0x1f4014803a80f3 0xfe010803e8077 0x58a01ec0210079 0x840184163804a)) (q (w 0x17a633b85e88063 0x185203cc67700f1 0x1a2c30b46158d36 0x186e33f861a8c2f) (w 0x18a230fc69f0c3d 0x1a0c31e46298cf6 0x190e34786428c7b 0x191a322c6a30c89))) (q (q (w 0x1a9c32446478d5e 0x192e355864a8c93 0x193a326c6870c99 0x1a5c00a464f8d26) (w 0x12f40e484c4802b 0x19661a182e48ca7 0x103421c865300b5 0xd9c1b483c28ccb)) (q (w 0xf0e25e865309c2 0x19ce25e865309c1 0x19fe01b8035094d 0x9601280230455) (w 0x1a6e3da83e70e6d 0x1a7e17082ef0ce5 0x1a8e28f85210f09 0x16162c284350cc9)))))) (q (q (q (q (q (w 0x19961df811f0775 0x1a9e39880cb0ee5 0x1aae0018005042d 0x1c8a359c3e708fd) (w 0x8d235bc73f0496 0x14341e486bb9246 0x148428d878e8d7f 0x11dc03a84728d87)) (q (w 0x11de039847a88e7 0x1daa363c2b10aa9 0x4fc08246cb910a 0x1b1c48887768d9f) (w 0x1b5e26687d08da7 0x1b2c36dc2a30aa9 0x1b7e21187bc8d97 0x1b8e28f851d0f79))) (q (q (w 0x1c9a372c1530901 0xf6a374c7290d8e 0xb92465c0370066 0x1e224c4c3870706) (w 0x6da4c5c5210a3a 0xe0c4c6c4c50ca6 0x61c253498f80ee 0x264606583cc830f)) (q (w 0x264e1c983910b3d 0x265614e82790591 0x265e1be83870649 0x26663dc844f0f85) (w 0x266e22984590f5d 0x149c36549999332 0x149c2928784933b 0x1e8c22787a0933f)))) (q (q (q (w 0x1d7c227875c9343 0x10a417583ac9347 0xbf400085f8934b 0xdbe017836f0003) (w 0xbc48580a50001 0x150a000c48b0912 0x2074172836706ca 0x269e30886668bf3)) (q (w 0xfa439749a98d8e 0x26b6245836e9357 0x4a4048810b01e5 0xf1c4d68610935f) (w 0x2400586149363 0x1e22386c70d001a 0x26ce243878709da 0x26d62ff89b10809))) (q (q (w 0x26de041807f0905 0x1c8a4dcc3f10a25 0x26ee337858b130e 0x16a2403c0f1100d) (w 0xc424dec0b10afe 0xac411949bf8712 0x270e2c5866e9383 0x1e424e2c8a3130e)) (q (w 0x15fc2d749c787c6 0x16be09084448aff 0x179430c88c704b1 0xe2c0a184789393) (w 0x272e4a8883b113a 0x8724e6c38f08f9 0x1b642cf49cf84e6 0xea42be49d18e1e))))) (q (q (q (q (w 0x9cc4dd85548753 0x165e1f485969377 0x202a427c0ab109e 0x19ba4e9c42d0852) (w 0xb8432849d58bce 0xfc41b382f300b6 0x10dc41f83bd0782 0x25436749d783a2)) (q (w 0x47402d881d0832 0x74441f895f13ae 0x257e21b85470a86 0x15124ebc38311ed) (w 0x2401a49d98ffa 0x2b410e49db801a 0x277e1cc859893bb 0xb2a4f0c0cb0e45))) (q (q (w 0xf224f1c273029a 0x222410e49e58732 0x279e05589871113 0x12361ce848d0b31) (w 0x6aa4f4c3ef064d 0x1f320d5c0f50b92 0xc3c4ed45c9890e 0x84432349eb8312)) (q (w 0x181c4854647841e 0x27be14e877c93db 0x279a4f8c3990f71 0x30442c49f384e6) (w 0x176433382330aaa 0x27d60b381b690b3 0xe761ce839f0af1 0x27924fbc9d30b2e)))) (q (q (q (w 0x122c2bd49f988b2 0x27ee18483de8af7 0x1d8a4fec4e50ec5 0x2441e449ff890e) (w 0x16dc0724a01874a 0x6445840e58ba6 0x189c23f48b18036 0x2c3244a038cbe)) (q (w 0x4bc04880f4940b 0x25f6215897c940f 0x18f2504c0df08fd 0x1bd4004800d0016) (w 0x28360a982ca9417 0x28461518a0f84f2 0x17b21aac3551015 0x44c1e04a138bc6))) (q (q (w 0x44c04a80ba942b 0x28660c584a6942f 0xd46241835108fd 0x127a50dc13f0831) (w 0x3b42034a1d861a 0x28861398986943f 0x109450f4a238546 0x28961868648943f)) (q (w 0x1052513ca1b0825 0x2482514c921142e 0xdec1014a2b942e 0x28b62f9862086f7) (w 0x1b6a3f8c3ef0fe1 0xe641e346db8a4e 0xa8c29389ba945f 0x1d1c21b8a289377))))))) (q (q (q (q (q (q (w 0x113422984590e92 0x26ee3a787511376 0x1c8c518c24d13e5 0x26ee15189bb0e8a) (w 0xf1a519c0831325 0x1f9c10e4a358746 0x9ec32b86668fcf 0xa1c43285d88caf)) (q (w 0x83c0be873f046e 0x171404d861b02b2 0x16843a5830d0182 0x13ac1f683d71056) (w 0x154c226845f0e8e 0x195c2aa88a306ea 0x149c35c867d0dde 0xa1e4dd874f0546))) (q (q (w 0x1d0a2e2c3991095 0x1d1c271874b113a 0x211415188a30aa6 0x1d14215893f0caa) (w 0xa1e29389bb050e 0xef232bc59d0439 0x234068484b886e 0x28de1f583ba9377)) (q (w 0x4460a8811108fd 0x1d4a51cc58b0c55 0x280c49f4287850e 0x28361518a0c9477) (w 0xbca51eca170781 0x1cf21adc2e106b6 0x24c42984287850e 0x242c50489e49263)))) (q (q (q (w 0x242e30288530c4e 0x214c302860b13c9 0x28260e882928c17 0x166a466c24d1199) (w 0x179c3304a3f90a2 0x19542f984048bcf 0x290e2dc86129483 0x5c41e80e50cf1)) (q (w 0x101a00cc01b0032 0xe1c45940e58736 0x340194a4587b6 0xbc451b4a478016) (w 0x61412881989493 0x8cc0f182349497 0x293e09d80d8949b 0x213610e884d075d))) (q (q (w 0x1662402c16f1009 0x253c4114a518916 0x84c01b494f8552 0x20542ec4a53812e) (w 0x1faa52ac233102b 0x32c39d4a5787ca 0x296e04f83bc94b3 0x165a52ec0fd0831)) (q (w 0x29861cd8a5f883e 0x16a531c5df0a1d 0x2672532c28f0522 0x81c30b4a6788b2) (w 0x2ac14e86838d06 0x16e42ef80e30466 0x92c00380050006 0x29ae09e82be94d3))))) (q (q (q (q (w 0x185412f81f7082a 0x113422788010ad2 0x151c00380050006 0x89447f4a6d8ada) (w 0x29a430942258d56 0x18a40658153122a 0x14001868714da 0x1a4c1f18399000e)) (q (w 0xa4a355c697107e 0x151c3558205041a 0x1aae028804f0ada 0x263247fc3830831) (w 0x28c433d4a6d89de 0x83431e868b0546 0x1c0028003040a 0x1aac357883f0d26))) (q (q (w 0x11644a3867a94df 0xf8c53786870732 0x1abc34b883f0d26 0x204c2cb46ab8d56) (w 0x204e1f18399122a 0x17f432a4a6f8cf6 0x165c435868294e3 0x54c53486090cc2)) (q (w 0x1c00280030196 0x19ec21583e30732 0x1aac32586970d0e 0x1a4c0018005000e) (w 0x165c33d4683907e 0x10ac435865b0c0a 0x1c102863d0d26 0x83434580050006)))) (q (q (q (w 0xe64355864b0d06 0x14001883f0d26 0x106a341c697000e 0x13e41a38079027a) (w 0x15942b484ed09ee 0x14c22684590d5e 0xfc4347468b800e 0x112c355c92b0d1f)) (q (w 0x1a0c02780530a5e 0x13ec25a841a907f 0x89403a813d0a8a 0x15a440081f7057e) (w 0xe1420d4a698ada 0xaf403c87d914e7 0x144027805314d2 0x15b42b481f70cee))) (q (q (w 0x29cc03c46779002 0x7dc33b82b904d2 0x15b440085690d16 0x116422786af0c2a) (w 0x1c0028003089a 0x151427984de8c2b 0x14c15c825f00f2 0x15a440081f700a2)) (q (w 0xc30f46778ada 0x2402345c007000a 0x1e415e8225844a 0x19dc34584ed09ee) (w 0x14c400856903ee 0x128233bc56d00a2 0x129a3ecc07903e6 0x1dc1c382bf047e)))))) (q (q (q (q (q (w 0x158c30f81450fb2 0x1c41f864b0cee 0x89211fc003000a 0x1462b6805100a6) (w 0x1454112c23b0945 0x24ac1f8831100a2 0x13e403c846d088a 0x159c1c5868b09da)) (q (w 0x15b40278053047e 0x1c41f864b0cee 0x13e3418003000a 0x1a1c3558a6f0d25) (w 0x13c103820d0c7a 0x192c30a8683083a 0xc0028007107e 0x204c343404f8d2e))) (q (q (w 0xc103820d0c7a 0x1a1a028c007000a 0x186a03cc205128e 0x14403c821704a2) (w 0x1c00280030c52 0xf8c1cc8615083a 0x21ec23f40518d26 0xc8c1bd832680f3)) (q (w 0x86013802100a6 0x192c34186ab00a1 0xc0028007107e 0x13e34b804f0d5e) (w 0x150401286030c79 0x1400186290a2a 0x1a4c30a841d000e 0x20fc32586830d1e)))) (q (q (q (w 0x1a5c0018005000e 0x180c33d4051809e 0x150434980250c7a 0x13c0288517077e) (w 0x107441f864b0c2a 0x1c00280030d06 0x8e34b80270046 0x2452012c3e5128d)) (q (w 0xe641f280ab0762 0x190c1f78020804f 0x1c00280030046 0x122424585748043) (w 0x51409f826e8047 0x14628d88ce809f 0x212430884930759 0x2522029c8650a62))) (q (q (w 0x6cc25f423f8a4e 0xc010864886f7 0x278a001c007000a 0x11342b540058542) (w 0x864018234800f 0x8ca1d8c4370781 0x14ca159c2b3018e 0x181c3f544938fce)) (q (w 0xf7a303c0ab07ca 0x1434467461581b2 0x1674428865b075e 0x10ac1f4821d0ba6) (w 0x252a30dc2810156 0xa7446a464989ca 0x9fc4ee4677848e 0xa9c06782328cf7))))) (q (q (q (q (w 0xa041644683848e 0x1a2e0fb82c48d0f 0x1a3e2f68865119d 0xb22349c1830949) (w 0x6fe13e821b037e 0xeba34bc8db02f9 0x2452355c39b084e 0xe7c30846af87ca)) (q (w 0x7660ec82c8873f 0x7620adc15b0435 0x10742c441d983c6 0x1f6643285ec83c7) (w 0x4b6095812d0aa9 0x1fae279846b0ad5 0x20fe209838b0979 0xf22428c44d0ad1))) (q (q (w 0x155246ac3a1089e 0x28ca46dc52508c2 0xf22480c27d03f6 0x15a2495c3a108c2) (w 0xc4c1ef49498536 0x9f40b8822293bb 0x29a6276856693c7 0x38a1bdc4f106f5)) (q (w 0x5bc10f4a6f8196 0xbac174880494e7 0x2016140853a85d3 0x41253ac45908f9) (w 0x11842a84a77822a 0xd9c1794a798a4a 0xdc251861e94f7 0x9ba53ec003006a)))) (q (q (q (w 0xea53fc121022e 0x278c07489f70b22 0x1646055815314e6 0x27de358807b0cea) (w 0x1ff2407c003101d 0xc02d47fd8006 0x18c6001863080b7 0x19fa4adc00312b5)) (q (w 0xc01b467f8006 0x232e00188ca806f 0x1c201ac0030069 0xc01940718006) (w 0x1b6001806c8067 0x1ba2c2c0030b09 0xc4ed406f8006 0x27ae00189ea93b7))) (q (q (w 0x2762529c00314a5 0xc52349d98006 0xe0018a64948f 0x167a16ac2d51469) (w 0x47405d4a3583fa 0x544216847e94cb 0xe4c2148a749503 0x2a0e123823094eb)) (q (w 0x2c00680090c51 0x17ec2e046298dda 0x23fc20a43338666 0x8c427188bc8b83) (w 0x86a2fdc2b10fee 0x62401b4495892a 0x22f6250849f0606 0xdd409681dd0fd1))))))))) (q (q (q (q (q (q (q (q (w 0x50c06c412d8aa6 0x19320eec9511076 0x1be40058009001a 0x23fe0c184a086eb) (w 0xa463fe82910a8d 0x7943f4857b0c21 0x15541b98131011e 0x17fc292840501ca)) (q (w 0x7961d383a88263 0x4861b4812100b5 0x19b21b9c3ed0775 0xf419043a98bea) (w 0x2a1e129803c950b 0x193610982150c99 0x1452544c4c90959 0x5ec2514a8b84a2))) (q (q (w 0x2a3e0b4818c951b 0x2a461d089a711b5 0x1c32549c86511a1 0x10ac468470d8826) (w 0x2a5e3ec82ca952b 0x1c7254cc1970de1 0x132c47c48df91be 0x2a6e140821c91f3)) (q (w 0x241254ec14b08fd 0xd0c20949058732 0x2a861548816953f 0x2a8e29082790a65) (w 0x32606484630791 0x28d2231c8fd0e21 0x211c37a4a3583f6 0x205c4918990954b)))) (q (q (q (w 0x2ea4c8c45907ce 0x1c244908aa7812e 0x91c17c86ed1322 0xfc44238a0b064a) (w 0x1a4033804900d6 0x1be4154808b010a 0x2242024c7010472 0x1bb211cc8530cd2)) (q (w 0x11641cc83e3128e 0x12438286f90e12 0x85418685e89323 0x1c44250849f02fe) (w 0x156429384e30dfa 0xb3a2f4c2a9110a 0x2aa624186fd8a0e 0x19b433786270b16))) (q (q (w 0x54c1f482a90bd2 0xfbc55245e98496 0xfa438089f7154b 0x92c2ce85b50c0a) (w 0x9fc55249f78df2 0x274c24289930e02 0xb3c0e081fb0fd2 0x27dc2f786250596)) (q (w 0x92c2f4845d08be 0x1ec33a83e902a6 0x1c1437c82a90d62 0x1c6437689910092) (w 0x1ee17183128093 0x16222f4c453117d 0x19d621185e91126 0x27e2024c0490de1))))) (q (q (q (q (w 0x93430d46b187c6 0x1c6423180488c37 0xf1c4bc85888093 0x118e22c83990856) (w 0x22fe19282df05e9 0x2ea4c8c42b0b11 0x20ec38449938022 0x1c324fbc0c10196)) (q (w 0x126c31686a911aa 0x1c541a384cf090e 0xb9c17684ed0e3a 0x12841f3855d0ada) (w 0xfc43848513064e 0x1ac02687191252 0x22c042806900ce 0x18b602487210c1e))) (q (q (w 0x5b404480851531 0x147446f40898c5a 0xf2c243860d0c22 0x13b417c871509be) (w 0x1c2425084a30732 0x183c025804d1252 0x18b638280490e42 0x22438283e90e32)) (q (w 0xf2c384408982f6 0x1c22386c2f90612 0x2240bd80cb106a 0x237e47e87188113) (w 0x22638080890df2 0x1c7438a84ed04c1 0x1c8426384cf0992 0x176c11a42618092)))) (q (q (q (w 0x282c4fb87f50cb6 0x1ac47a82530df2 0x914044806900ce 0x144c2b6871d10ea) (w 0x124390870107e2 0x1c7438a851d0de2 0x1c041f885130ada 0xef2033c0490e42)) (q (w 0x12fc25089f514a6 0xbb4270806709da 0x144c19383250ada 0x1a4025804d07e2) (w 0x124390808b010a 0x12e38c87010c1e 0x1c2411088bf064d 0x22c042804d1252))) (q (q (w 0x1c1405587010e32 0x248c38640678096 0x1be412580cb046a 0xe64378806b91ea) (w 0x1c644948709093e 0x124390806709da 0x1c141f487010112 0x22403540678096)) (q (w 0x24a4384839907d2 0x1ae02587050e02 0x1bd424f83030b0d 0xbd2110c70100ce) (w 0x12740c683210026 0x13437c80cb0c5a 0xfa4045808500d2 0x24a4384804b0e0a)))))) (q (q (q (q (q (w 0x12e46f82210e02 0xb9c11a85d70935 0x1be443683210196 0x12c47a884700d6) (w 0x1bd4044808b010a 0x1c04494870900ce 0x13b438a848704c2 0x12602487210442)) (q (w 0x12c02488f50fb9 0x11fa024c7110e32 0x1bb2003c29b000e 0x9ec29940498092) (w 0x2ac124821c8097 0x19e28d8890809b 0x1a632d890b0cbd 0x2442035c00f0175))) (q (q (w 0x91c10d408588b2 0x2512045c2810113 0x16e430442218856 0xbd600589da84c3) (w 0x1f1a2c3c049112d 0x19fa2ebc74f030a 0x124004800d0016 0x293a316c8c10c1f)) (q (w 0xe0403d46ed8132 0x1bd60f689f48de3 0x258a37cc4ed094d 0x149c36347018a4e) (w 0x12e290804a8d8f 0x26b2382c38b131d 0xb641b7470985b6 0x1c362968a1e86df)))) (q (q (q (w 0x2672388c4871511 0x1a744e8471584ae 0x9e12480268e33 0x1b4a38ec247129d) (w 0x86414346d38a4e 0x182e1f2860a8e43 0x23e2174c01d05d1 0xe844da47dd8a3a)) (q (w 0x225e50089b090db 0x110e2218057088d 0x111e024811300b5 0x1c8245fc24b1541) (w 0x25f429847218a96 0xbd602482f49183 0x50440f48df83ea 0x23e60f4819a91eb))) (q (q (w 0x2c00680090c95 0x205440b464b8092 0x205c47480e2902b 0xf8c06580ab02a6) (w 0x7dc27d48fd848e 0x24a627a85669217 0x253e23784f30ac9 0x1ce2494c2bb1251)) (q (w 0x47414c4963922a 0x2ac12688fa8533 0x54c03c859691f7 0xd94225407987d2) (w 0xa5c20d8413022e 0xde41ac8202931f 0x45c1b1844a86b3 0xd8e1ac841b0826))))) (q (q (q (q (w 0xde63b0861b0e65 0x26760248009148d 0x26b6125829d141d 0x26c63aa87250eae) (w 0x1242b488f50ac9 0x26d604c810491eb 0x4124e8c0550895 0x276e20d8413022e)) (q (w 0xe644faca710a61 0x27e612388ec93ef 0xd1a42dc3e310b5 0x224c36d4a1f86ba) (w 0x27f43b44a479546 0x118e1f1846293fb 0x293e11f88931545 0x2212529c60b08fd))) (q (q (w 0x2a2628d85891126 0x8da49bc51b126d 0x64c01e4a998562 0x34c03641938092) (w 0x2a962678aa29543 0x2aae15e82bb1415 0x2ab60a2813d0829 0x1622557c30507ad)) (q (w 0xe0424f4ab1884e 0x26d609d89b49567 0xd1255ac4f90ad5 0x150a55bc38105c6) (w 0x2762148c0490522 0x12421d843d0006 0x6de0f781b69573 0x185a2d3c5a70b59)))) (q (q (q (w 0x1240058009001a 0x146c29287c08c2f 0x1f5c28f87c29577 0x11644a34abb9576) (w 0xaa42ac49478a1a 0x2afe21a8418957b 0x128c24f81f50319 0x2b0e04980d89583)) (q (w 0x104c562c1171369 0xe14563c41b1086 0x1243fe84be9593 0x2a160248a849597) (w 0x2b3650887d91545 0x124235846d1225 0x1240068a049227 0x10e421a805a940b))) (q (q (w 0xc1c2524acf8092 0x203e024880e95a3 0x16a3fec0490ff9 0x12440f405b8092) (w 0xfe024803e903f 0x209a01ec0490079 0x12431848278092 0x256e024895a8c63)) (q (w 0x22006c0490019 0x12400540098092 0x27ae02489ea8017 0x27624afc04912bd) (w 0x12400149d98092 0x2a1e0248a868007 0x2102024c0490241 0x6da090c3f90d46))))))) (q (q (q (q (q (q (w 0x178c38041b784d6 0xa2c4ad48418cce 0x2b56196859e95a7 0x2b5e146828b00b5) (w 0x128a56cc4f90acd 0x16224dfc4a1137e 0x21940904adb899e 0x2b7e15d8ab495bb)) (q (w 0x15142a1843f0005 0x14ac294878495c3 0x2b961f888ae95c7 0xf2573c3ed07ad) (w 0x43c1aa4ae984a2 0x208c46781c3025a 0x196c33486870596 0x43e140851b0bde))) (q (q (w 0x104c07e833b00b5 0xd9c02d40fd882a 0x4b64908373023a 0x23ea0e1c39911a5) (w 0x5940cb43558196 0x13e44ce482382d2 0x21944b84aeb89ee 0x6640e5820095db)) (q (w 0x47c05e41998336 0x283c56e85ec95df 0x163c01d4add84f2 0x24005801495e3) (w 0x13dc4c14015801a 0xda4c1c1890016 0x2bce186830f0012 0xf7a57ac0a91465)))) (q (q (q (w 0xc342534af781aa 0x2bee46f84a295f3 0x2baa57ec2810595 0xc3401b4aeb81ae) (w 0x2b4627b8ad095ff 0x2ea580c3030fbd 0x32581c3bf0cca 0x2aba582c2bb057a)) (q (w 0x22640714aaf87d6 0x1b2583c09f043a 0x179c12d4b09841e 0x83c57f84a68bcf) (w 0x2672585c2110316 0x254441d847108de 0x2c3e14b8320961b 0x12920f9c1f30319))) (q (q (w 0x3b44034b118612 0x2c4e276856a900f 0x23841d6839b0f5d 0x170447b8418962b) (w 0xab415787e8962f 0xabe1038a16855b 0x1cb24d5c9ab0f41 0x26ae4d583e307ce)) (q (w 0x1eb258cc4590f69 0x14743e84b1b8442 0x2c6c3dc4b1d8a36 0x2c7e22c87b09637) (w 0x2c863eb84590f6d 0x2c8e28d85230f9d 0x2c963c183990f01 0x1e1c3b08a210e65))))) (q (q (q (q (w 0x2ca60b484a6964f 0x2a595c1130209 0x1f5a596c2bd0576 0x7bc25f4b239646) (w 0x2c7c2aa4b2f83ee 0x2c7658e8b229663 0x2c8e26784c90f9d 0x262c3c6852b0f9d)) (q (w 0x2cae04a8b2a9667 0x2cd63c7852b0fa1 0x2cd429385230f11 0x2cde1238778966b) (w 0x155459cc5230f31 0x5dc0e94b3b908a 0x2cf616f831082ef 0x2cfe47b82e100e1))) (q (q (w 0x96a5a0c077057d 0x22c433c4b4384e6 0x2d1612d878a9163 0xf7a5a3c4fd0c1d) (w 0x2cfc2094b498dda 0x4f40824b4b9032 0x23dc20d4b4d822e 0x106a5a7c075027a)) (q (w 0x8440384b51969a 0x7dc2b24b53841e 0x2d5e468878896ab 0x24fe49f88d10ec5) (w 0x2d66104820b1195 0x2d6e3d583990f6d 0x161c00681f7094d 0x1cea5aec14508ca)))) (q (q (q (w 0x2d7e3d6876900f2 0x2d46008834316a1 0x2d86104820b00d9 0x103425e838b09fd) (w 0x2d9623383d696c7 0x130a5a7c145169d 0x7a40e94b678362 0x173c03841e983de)) (q (w 0x173e27287c483df 0x2da629a88d11275 0x4125b5c07511ed 0xa8c3c44b6d8012) (w 0x2dc6151878c96df 0xd6c17983650825 0x1cdc1f487a896e7 0x2dde09f8b2a96eb))) (q (q (w 0x228a158c2b10edd 0x10625b7c7b316de 0x130a5bcc41316ee 0x24c4654b7b835e) (w 0xaa43b54b7d87b6 0x2e061c288f696ff 0x104a5c1cb370ec9 0x12a5c2c56b1702)) (q (w 0x844584404b899e 0x2e1e07f806c9613 0x2e263c386c70ee9 0x2e2e25e81f10985) (w 0x19fa5c6c0930065 0x1dba5c7c60f030e 0x10ac3d04b91853a 0x1a0641e86809727)))))) (q (q (q (q (q (w 0x2e563d989150e69 0x2e5e3d889150e65 0x20fa5ccca770831 0x27c43d6483f8682) (w 0x2c6658c87d493e3 0x1e025cdc2a30f0d 0x1e3a5cec78d0856 0x26401949ef93de)) (q (w 0x1b4c48887888133 0xc4e1c383128da7 0x2e7e17a899d0485 0x18025d0c2a30efd) (w 0xa043ab40218042 0x233c3ab4ba384f2 0x1d5a5d2c53504f2 0x14d413c878f00a2))) (q (q (w 0x289c4994ba78d86 0x10ac3e44ba98832 0x2e4e5c987b69757 0x1e4a5d5cbab0f49) (w 0xa743ba49c7938e 0x2e2c41f8662975b 0x2ebe03a8b2a8cc7 0x2ec65bc8b1711ee)) (q (w 0x1d0223bc07708ed 0x2e2c27f4bb3850e 0xa044734bb5897a 0xaa43ba4bb78a3a) (w 0x1c40368b469773 0x222c4734bbb80de 0x2eea445c51d0996 0xe2c25348e78426)))) (q (q (q (w 0xaa43bb4bbd870e 0x20fc5c5800c977f 0x22143bb483f944e 0x2f0e15487789783) (w 0x1f3a5e2c9111781 0x10ac3b74bc7890e 0x2f2e1c584fc9793 0x129a0d6c28b0359)) (q (w 0xf720f8c1f103da 0x22a5e6c0370066 0xa8c4f74bcf8b3a 0x2f4e140876497a3) (w 0x2f5600681010835 0x1b74350810f0f9d 0x1644e84bd78e26 0x2f6619e800c93a3))) (q (q (w 0x2772142c2850a69 0xf7a4eec00d133a 0x8343264bdb8de2 0x28160048a048c9b) (w 0xf023f7c7ef00e1 0x22542a94bdd959e 0x12f41c48bb4912b 0x2cea5dac34305ca)) (q (w 0xa2c3184b3b963e 0x9a419e841a97bf 0x2f8e215879097c3 0x1e724bcc979119d) (w 0x2b3c20a4be597c6 0x2f0e5e187d497cf 0x1f225f4cbb90aa9 0x9625f5cbe90a36))))) (q (q (q (q (w 0x2e45ee427b84f6 0x2f9c5678a3c8173 0x19ae2e8866a97bb 0x15225f6c63101f9) (w 0x2041674bef8006 0x2b3c07e4bf180fe 0x2fce215864e81fb 0x74a5fac3430ca5)) (q (w 0xd1a0b9c173035e 0x1fc2424bf780e2 0x11643c94bf98106 0x18c42068b6697f7) (w 0x2ffe1cc876e97fb 0x3006394886b0e71 0x3f24b3c96716b1 0x2ae414840fd8ca6))) (q (q (w 0xc7e101831e9573 0x18425acc34300dd 0x59c0c74c038a4e 0x285c58b4c0583da) (w 0x151a603c3bd0776 0x1ff421e8c09901e 0x30365bc83c09817 0xa24001836706be)) (q (w 0x303e21b85470a86 0x106a174c0a505d1 0x2e720dbc561036e 0x14ee29d85330a42) (w 0x20fa05cc0550171 0x84c037483f8686 0x2db400685f09823 0x304e00883468be3)))) (q (q (q (w 0x2caa07ec34101f9 0x305620a83c1027a 0x106a13dc52104f5 0x8540364c1786ba) (w 0x306e1b484129833 0x2eae3c38bab10d5 0x194a339c3410ce5 0x24fc5ab4c1d8682)) (q (w 0x2b261c48ac8927f 0x2d5e03a807309f5 0xe241c282e500e1 0x1d542cb8726983f) (w 0x49c0d54c218ede 0x49e16482cb03ae 0x4419e81050835 0x1d45a041ab80ea))) (q (q (w 0xcf64b0854883af 0xd1a5a0c1530e69 0xa742f34c23870a 0x179e29082791546) (w 0x29524fbc42b13ed 0x15aa52ac0cd014a 0x2b41744c258536 0x309e14e8a3085d3)) (q (w 0x2e1e54f8b870829 0x2b162098ac50835 0x15942b48ac91215 0xf5c3788ac49853) (w 0xac615887809857 0xf62616c01101b1 0x168c2cd4c2b9856 0x30be1f68c2a8b37)))))))) (q (q (q (q (q (q (q (w 0x2642618c4f30c2d 0x1c418f4c339126 0x75c485431f806e 0x17c261ac5690aca) (w 0x30de036807100de 0x28c261cc36909c1 0x1f5c39c876716e2 0x2b125b8c78d0f56)) (q (w 0x30ee1828301068e 0x105420986f11691 0x24a415e8c30987b 0xeb2618c5690aca) (w 0x2e6c5184a3f947e 0x30fe3d287610e66 0x31060088c230835 0x193a0d5c1ab1185))) (q (q (w 0x2cb400486291462 0x30c42798aab160a 0x15a415e81f70536 0x150c25a84169557) (w 0x1cba582c56d1002 0x2cb63c187a11462 0x1ce2618c4590c05 0x310e3db8b210c06)) (q (w 0x2f2622c61b0e75 0x1da205ec0950226 0xde43d24c47988a 0x43e32b810e86f3) (w 0x195e1f786ed07b1 0x14524efc9df0cd1 0x2f6c20d4c498ade 0xfbc4ee813d0282)))) (q (q (q (w 0x2f6e30d872893bb 0x162c4d682050ee9 0x1e1c5d587330cc2 0x26b43b64bab86f2) (w 0x162c4d64c4b8e56 0x2eac3e44c4d8cc2 0x23be12588ee9757 0x1cb45078c4f9102)) (q (w 0x1cb412587a10ede 0x1c9a628cb910ede 0x4dc0434c53853a 0x31560eb856a810f) (w 0x159262bca330909 0x270c4514aab9556 0x1cb41518c599446 0x316e3d087ad0eb6))) (q (q (w 0xb443f481fd13a5 0x1aa431385ed12b2 0xa7c2e685d3110e 0x28c446689ed0542) (w 0xf8c0a980ab049a 0x240a150c2730732 0x39c1e582e70072 0x21242db85a3128a)) (q (w 0x92c47785d90bba 0xe641f181530196 0x91c12587248b47 0x2ac12488148b9b) (w 0x174e22c8a528493 0x277240ac3a511e5 0x30a42b4894f09ea 0x1f6450848f38aca))))) (q (q (q (q (w 0x25b43d047d990d6 0x1d544f987269207 0x15b461a496d8ede 0x220431b49d39756) (w 0x1d6c39689dd9442 0x2cb43ae49f38f42 0x27ce4f9876e9423 0x1c92124c2490e65)) (q (w 0x27cc4b682490b46 0x9243b545a39422 0x168c50887810eae 0x80c4ec827107e6) (w 0x2c1420e843b087a 0x274c27982bf027a 0x20042b481f70536 0x144c4798515048a))) (q (q (w 0x6aa124cbab0ada 0x20041c28413087a 0x242c1f9837f0642 0x1454574851311e6) (w 0x200412482bd103e 0x2aac5d5856d0ad2 0x6ae5d5856d0492 0x6ac55c824f1869)) (q (w 0x6ae5d5856d0a2a 0x1ca43b584590049 0x1e043c18b250f1e 0x1ca422c8078804b) (w 0x1e0c592878f0eae 0x2ac3b442498f02 0x180459883af0e76 0xe6430885fd0cce)))) (q (q (q (w 0x9462d8bd11422 0x162c59340259356 0x2f442d1c23f0cde 0x1e7c3bf85cf0356) (w 0x23943a548f387de 0x1cec51887689217 0x2434479802492db 0x30aa479c1ab166a)) (q (w 0x23cc1ec83d71876 0x6ac59a890d004a 0x965d5843b083a 0x1c7c39d82a10ed1) (w 0x23ce3dc86ad0dce 0xa8c11f89df1421 0x23cc2e7890d13a7 0x9261248b3518b6))) (q (q (w 0x1dfc2e782a30b45 0x146412483ef0f3e 0x6ac012841d04a2 0x1e3a012c1ab1766) (w 0x1cca124c7ad11e6 0x189c22c847f02a6 0x26ac3d8823f0cda 0x10743e587870b9e)) (q (w 0x1d2c1f788468b47 0x940d585a30f2e 0x168e1af84de804b 0x168c2a481150525) (w 0x9244e98c5a822b 0x2cd412485cf0f0e 0x1ea124c1ab121a 0xf641ef807507de)))))) (q (q (q (q (q (w 0x45402a89b5020a 0x92420a8413013a 0x23ba03dc0251756 0x1cec4f8877d14c6) (w 0x1dba08ac7b90f1e 0x9263d0872d11de 0x2c7c149cb970ee9 0x25ac04245a38732)) (q (w 0x1ca43b5878908b2 0x23ce4d58783164a 0x19a43d888530b45 0x176c124823f0b47) (w 0x173c479823f0cd2 0x6ac4868b35022a 0x45603d82051356 0x105410286571879))) (q (q (w 0x96012807b022a 0xa8c11f89d51685 0x4560d587ca80f7 0x1d8432bc2a10e65) (w 0x1b6438787a50f62 0x1e92479c7870d3a 0x149c5e88b310b46 0x6ac10287871356)) (q (w 0x1d0a08ac8f3022a 0x26c5e645a384a2 0x18c42a0853d02e6 0x9543768193082a) (w 0xd6414b89e915d2 0x14642898ac50602 0x5ce1f783d907ae 0x2eac01281150f3e)))) (q (q (q (w 0x28c439541938356 0x23ce5d087590357 0x5cc3bf8c3f0325 0x965d58025022a) (w 0x2a1c1ac8297064d 0xfbc1ec8519158a 0x9601281150f2e 0x17c208aca711749)) (q (w 0x53423f4173857a 0x10b44f6419388b6 0x20416840ad815a 0xe4423e45f180fe) (w 0x1260e8804892d7 0x2f424e9c4370775 0x62c4f549d584ae 0x4b60e8812c93bf))) (q (q (w 0x2a7a346c5210d19 0x95c53349eb96a2 0x251e1f3894693db 0x216a529c467158d) (w 0x4c560485b883e 0x23ee1f488fa94c7 0x29d21dcc3b91761 0x13e45854a6787c6)) (q (w 0x2aae21b8a3c94eb 0x2b203dc52700f5 0x262c5b440ad87c6 0xc7e018831e9317) (w 0x279a29dc52f0a75 0x14a44e449e7849a 0x4c600d81309393 0x4b22c8c24d0b21))))) (q (q (q (q (w 0xc345ae412d8092 0x239e10a88e69573 0x2b72548c5251521 0xf8c1aa4ac784ae) (w 0x4c61cd813086ab 0x27ca56eca330905 0xfcc28b49f39722 0x8740b789bc8a2f)) (q (w 0x193a4dec2470112 0x934393464f8016 0x9c43c8812960b 0x340058642804f) (w 0x3432746438012 0x9c1ba464f8012 0x280c29848798c52 0x2ccc3c68b9d0996))) (q (q (w 0x1b6432b4b0b8f12 0x1e9438787870d3a 0x248c31b46578f62 0x2336466873a963f) (w 0x280a592c59b1229 0x84406d4a0382a6 0x15845cf81810486 0x23ba06dca8b04a2)) (q (w 0x1ccc596c9151246 0x1ec41cc83e30eea 0x1e1c012844d040a 0x195e32b87a50ec2) (w 0x16fc13a8a070e01 0x122c011857d0b2a 0x23bc4748a6e8e03 0x1f1a474c1530496)))) (q (q (q (w 0x149c4d446578cae 0x148429387d69353 0x19c4498050940f 0x1e843d5876f0f5a) (w 0x1b5c21589f480a3 0x2c743d689f10fae 0x2d46174821a9663 0x13025aec9d11871)) (q (w 0x106c4e88c3904d6 0x1fac1a084f30ff2 0xd0c262426b88d6 0x13d40d98c110fd7) (w 0x2e861a18bd496d3 0x2eae039846d1832 0x8545b44bb18426 0xde61bc87c896d3))) (q (q (w 0x2f362a18bdf0a89 0x25221aac5b906a9 0x9e47e8027089a 0x15b454587750e66) (w 0x16424a4c7a50e96 0x2f4630285b50b3a 0x1d841bc89490f61 0x23ec52189e486f3)) (q (w 0x8343ba494987c6 0x195c39989490196 0x1e941bc87cb08b2 0x53c23f43798f62) (w 0xde61bc8760829f 0x252623682b90ad1 0x290e3eb8b211579 0xa9615281fb059d))))))) (q (q (q (q (q (q (w 0x1f5a55ec27f1465 0x6dc2624bdf988a 0x1936006864c836f 0x2472614c41104dd) (w 0x263a615c3990856 0x198c5da8b8b16c6 0x81c1bc46638686 0x290c3bd43798cae)) (q (w 0x1562521c5510a36 0x15bc4724b638b9e 0x126e0b6849a976b 0xe6435783550c25) (w 0x30d63f3853486ab 0x1632614cc2916cd 0x29725fec83f17fa 0xd0c5fe87fd0a7a))) (q (q (w 0x302e6058bcc97fb 0x30ee10a82130c3d 0x2ff63e48c0b17fa 0x2faa605c36705ed) (w 0x14bc4c88655108a 0x2a7c226820d188e 0x14bc33184c716ba 0x66e0f5819a8cc7)) (q (w 0x1e945fe86631875 0x1bb420d4663840e 0xf5c1ec82e31323 0x2d8e5dc8b6297d7) (w 0x8ca44cc89911f5 0x91c39e4bfd848e 0x105403a8a1e9877 0x2fac37680d90836)))) (q (q (q (w 0xfa42c84beb87b2 0x1b6438787330ec2 0x167442387a50d3a 0x2d8c33486050b6a) (w 0x2fac226874b0f96 0x16463318379041a 0x104c1c6843b0729 0x1c3e1f787968cc7)) (q (w 0x164610a859106f2 0x144a5f5c3e917a1 0x287c20a4c3d8ade 0xc043768a1f8836) (w 0x30fe1eb83d9060a 0x1e1a622c1b904dd 0x2e6c39987611462 0x317e17a819898bb))) (q (q (w 0x317c0c088f90485 0x119445783d3007e 0xde42c8802508d2 0xfbc457418184a2) (w 0x2eca0c0c3790302 0x6062c88181040a 0x1dfa1e9cbfd0eb5 0x92c3b748f391e6)) (q (w 0x28843c04c618e5a 0xac6158872d0eb6 0x1e3c4f7896d0f59 0x3196154823298c7) (w 0x19bc2c58c5d0561 0xfbc4238c631712 0x9422683790f2e 0x80a0c0c1810b22))))) (q (q (q (q (w 0xac6192832306c2 0xc8e1f481531551 0x26420c0c1810e95 0xd861eb83d90de2) (w 0x16463c883e90e55 0x1c9a378c0ab01d1 0x25a24c8c7550c36 0x19a24b4c8cb01b2)) (q (w 0xcc1ef4aa997a2 0x1c4c2cf4033806e 0x2d5a2cfc6a10dba 0x2d5e03a881b1762) (w 0xfbc457803d13d1 0x2d5c10a898f01b2 0xf6447a856d06c6 0x943cb83ef16ca))) (q (q (w 0x961bc818108ce 0x60603980751741 0x60410a821300d9 0x23d61238c3486f3) (w 0x1dc244ac51b1129 0x73c0bc49e997fe 0x1554449897696cb 0x2edc3e249778a36)) (q (w 0xe643574bff8ec2 0x304610a8c108d5f 0x128a582c5cd1609 0x128a62ec311006a) (w 0x2a3a633c4a10712 0xe145594a8f841a 0x4c54f8b4a9567 0xc443f18c5c98d3)))) (q (q (q (w 0x128c46f849e98d7 0x31be171810118db 0x20646358413082a 0x16363fe858c98d7) (w 0x1e4c5fd85230385 0x1e644e384870f3e 0x70e17282f90f22 0x104424f81ad09f9)) (q (w 0x70c0d6c63105c6 0x84c10a8c5d0b1a 0x31ac21e843b05ee 0x13642a441c3804a) (w 0x239a132cbed04ca 0x1046209841518de 0x1ddc3938aa90109 0x1d5437b86c10d0a))) (q (q (w 0x10422c6c7710efa 0x30a2208c02504ca 0x18c421e87fd0362 0x2f52554c43b15ae) (w 0xc0c0d684a30306 0x942088aa911ce 0x13943d341ad8386 0x30a60d687428387)) (q (w 0x30a462ec30314c5 0x1044554820d11ce 0x190a0d6c1ad004a 0x10461888b8f09e2) (w 0xda57dcafb171d 0xde454f8afb0426 0x925c7c215004a 0x60c2514c2991ce)))))) (q (q (q (q (q (w 0x1054080800d14c6 0x2e3c0128c29041a 0xc4417184129853 0x7d427e4c299852) (w 0x239a0fac4a3093e 0x30a4635c1f50606 0x10425c7c025171e 0x941bc837b001a)) (q (w 0x1443ad4411842a 0x8345fd8bc480a3 0x1e742c48655108a 0x104458e8b230f3e) (w 0x6b45c78b5d083a 0x2c01b8afa8823 0x8541bc837b001a 0x2e3c5ae841118d6))) (q (q (w 0x1d0a0d6c1ad004a 0x1c4633841182fe 0x2bee01281ad1032 0x1dc03a8bd90825) (w 0x30a63f18742971f 0x2bee0d68b8f15f5 0x2e3e4c08aa916b9 0x307c1858bd90cc5)) (q (w 0xbdc109821511ce 0x2e3c03b80750876 0x30a403842f7804a 0x2f644c782e48cc7) (w 0x85403b80750cc6 0x239a331c2f7004a 0x2bec5c786630616 0x104a331c1ad004a)))) (q (q (q (w 0x2bee0d680251566 0x1ddc3b188fd0e69 0x23f63d387b3177e 0x16364d5858d0edd) (w 0x148c2c685cd11b9 0x32c010458d91fa 0x1df439d88e10b9a 0xb9c2c687ad0f72)) (q (w 0x85410387ef1356 0xc1c547820d0fc6 0x13bc2718c6702f6 0x1dc03a86630c5a) (w 0x2bec20e8025035a 0x84c57f8b488043 0x2bfc0fa41ad841a 0x20640d684148b1b))) (q (q (w 0x24d4109858c835b 0xbda2c6c43b1552 0x163418783d707de 0xbde0128021035a) (w 0xdec006800b0065 0x6e2019c21506f2 0xd742258a7f03e2 0x27445dd8aff05ca)) (q (w 0x2d74019821306f3 0xbdc10a898f035a 0x362019c0250042 0x26041ef8379120e) (w 0x263c0198075061e 0x6b417b821516ba 0x128a010c0250042 0x3082019c035006e))))) (q (q (q (q (w 0x2143cc41ad9792 0xc2c3f642f78f26 0xdee1838a8486f3 0x40463682e3006d) (w 0x51a2c6c413082a 0x252a331c0dd02ae 0x121c335c4ad0cd6 0x1f8e27285230992)) (q (w 0xca335c5230cd5 0x9420d8343042a 0x161c40f84a08fdb 0x4043f647ef98da) (w 0x106c17188e68fdb 0x1fb40fa8101004a 0x84c01080250fde 0x207e60b89348fdb))) (q (q (w 0x1fb410a8be100e1 0xe0448440718042 0x62463348dd870a 0x1fb403b8075058a) (w 0x860108071004a 0x19aa038c4ef0369 0x1c20c4c48709ca 0x121c59840718682)) (q (w 0x261420a466b8fa2 0x40c40f88188fdb 0x23f60c18742903f 0x1da43be86370e75) (w 0xe2c24f49078f72 0x840128935870e 0x7ac0f384a0930b 0x1e740f18a2683cf)))) (q (q (q (w 0x239c591830305c6 0x19ac5e2866710ca 0x11345a38469041a 0x2c7401289850042) (w 0x19ae10a8afe83c7 0x940fa81e308ee 0x2c6a0f1c9850042 0x195430288451486)) (q (w 0x146c5af4a8f8cb6 0x2a3e547887d0a1a 0x1445478c430ecd 0x196451382e7083a) (w 0x146234844d0686 0x11a4028830307e5 0x834012856f0a26 0x289c5ae84bd09c6))) (q (q (w 0x8410a80330686 0x1460f18025040e 0x14423d866b18d9 0x1464c28021004a) (w 0x78e23d8aff18d9 0x82028c21300a1 0x78e012821503c6 0x15dc3cc84e51049)) (q (w 0x1e7c59c8bc50cce 0x10ec56b804f033e 0x7d418182e3144e 0x9410a806d089a) (w 0x834010898503c6 0x2aa4439465980a2 0x4040a2806d0cb2 0x8544c2802103c6)))))))))) (q (q (q (q (q (w 0x144a010c21300a2 0x176c5fe405187e6 0x13dc185849e83c7 0x1fbc55a800c8cb3) (w 0x94019c0330cb2 0x18b43a1466b8042 0x8427b8c6702fe 0x19ae335800b004a)) (q (w 0x19aa439c2b71569 0x840128873042a 0xf8c61586288cd7 0x54326864f0c96) (w 0x1bc181849e8c9b 0x21e431e498589f2 0x183c2ae864d040e 0x261400a800d0c9e))) (q (q (w 0x11ac233844d004a 0x128231ec0210cd6 0x9432184f911fa 0x84335863d08d6) (w 0x61a31ec213042a 0x4c005831109f2 0x18f6106863c830f 0x10543f689d11889)) (q (w 0xae42368073040e 0x2c4c2b682130202 0x18f423682b91292 0x131231ec0250042) (w 0xb8c636464d89e2 0x13bc339466b9566 0x1fb627888fe8ce7 0x145243cc46b113d)))) (q (q (q (w 0x37c39948fd84aa 0x2a3e140821a81bf 0x14e257dc9b90f2d 0x17bc32d89b10502) (w 0x4400982168a73 0xafc2b1813d143e 0x8cc4408afc8ac7 0x2cc61f887969637)) (q (w 0x1d5a59cc35b0989 0x26c25a3caa3100a 0x19842ce858b1536 0x2e3e5a38b498cb6) (w 0x1ce43b389dd0f6d 0x26c24eec78d0ef6 0x2a3c4d846878d0e 0x196c330859d0b16))) (q (q (w 0x2d1e2678b46951f 0x26b25dfcc4d1545 0xfc44234bc9989e 0x1dec14e89dc97c3) (w 0xc72614c78d182f 0x2efc3ba4c2b8406 0x133c3c38bbf8e66 0x2cc2d5861c9887)) (q (w 0x11fc1a881110866 0x177410c83a50c4e 0x23bc4ee8b2d11d2 0x1edc14e815307ce) (w 0x310c3c6877b0e72 0x11342b683ab07f2 0xef2059cafb08ce 0x161c47c411196f2))))) (q (q (q (q (w 0x63a1d2c1d7057e 0x63e03981990412 0x2c6a1d2c253074a 0x1ca43ab80cb02a6) (w 0x66a219c7830ed6 0x276a0cdcc5f11be 0x66c1c2841b013a 0x63e129818f0ad6)) (q (w 0x1e1a0cdcbbf0865 0x1d2c5f0819b175a 0xfc428c8245099e 0xe940c7419b8f2e) (w 0x16dc07380390ea2 0x23bc06589dd0bba 0xa740a9824b07ce 0x1e343bd87390f6e))) (q (q (w 0x2cc57d856d0336 0x57404781268073 0x2bf413d868d02a2 0x26c45d681278502) (w 0x2a3c2f0858b0f0e 0x2d1c32a86611692 0x1464122874b17c2 0x6f43e484a907da)) (q (w 0x30fc20a8be7083a 0xfb44158c2f0dda 0x2bec2b683f90072 0x1f9c40240398166) (w 0x57603a8baa8167 0x63e004800d0061 0x3f623584f301f9 0x2bc20cdcbe10e95)))) (q (q (q (w 0x16d42cc80e7102a 0x32c28e865b02b2 0x2ffc30f815307ce 0x1ccc3e287b10eea) (w 0x1464122869d0db2 0xfc40cd8b0305da 0xac20acc215121a 0x340c7819b806e)) (q (w 0x84c0ae80fd0012 0xfc401c815916d2 0xb7c5b941598f2e 0x201412387e682bb) (w 0xa0447a427b8502 0x2da407e899c874b 0x119c1f683608867 0x2d5c2198c3f02b2))) (q (q (w 0x56423383ed1056 0x2bec2b687c90072 0x11ac236800c8073 0x1e5c572874a82b3) (w 0x2fda01cc03906c3 0x662219cbd911ba 0x10cc4ed45ab830a 0x2f740dd81768867)) (q (w 0x16ac0aa8205052a 0x2b7c28a856d09b6 0x2b620aac039041e 0x62c25041778576) (w 0x15842ae8b9f0317 0x554235846d0a2a 0x55601c820d007e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,56494198007217252920441580942581473284),(1,139101912670389),(2,1441184320110108703),(3,106394881037472254000619552),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,963883581633183830),(11,188421),(12,48382270152709),(15,1531292598688980997),(16,1144051209248342203),(17,1751954682080706564),(18,136904634491092),(19,633902378469559494555789074457),(24,106663500726409),(25,9408879931162457522322),(26,106663836401810),(27,109414427410578),(28,1148554809613967573),(29,2162697),(30,1376393),(31,1638537),(35,14610163604140780027908),(36,15906611389),(37,208915598368821),(38,11363577188362450542617),(39,1004406083547381919),(40,1153058408167538888),(41,126035128930333256831377490),(45,13691617436),(50,14942214005766452543494),(51,1720444885033214007),(52,115153652720558836355342361),(53,98966986522773),(54,106663500832914),(55,106664373272722),(56,8671010166567828152483),(60,3468402263757861330969),(61,572017629775437850),(66,210015244607575),(67,1564833),(68,1387141674270367780),(69,1387177408398270500),(76,106663500800151),(83,11363757330148387692569),(86,3210116307782895837213),(87,10182836931263069331474),(88,10182981046451145187346),(89,37782916774041237798166548),(92,986405429537317021),(93,98966516703378),(94,14228349077),(95,116560313360530),(100,103367843446410118131081241),(104,10256777031044749778962),(108,100066162565266),(109,631424683896026691321376088222),(110,117659959222418),(111,126446051975189),(114,104576584825608357357985818),(126,9408897943915122516155),(135,21104029887808696766106342045383704580),(136,8117553799512148492474),(138,56221692002963822270447698),(144,1711470121371525180),(147,3568546647189089993761070111858103518268530709),(150,1121526613773295805),(152,567654461237064957555474871973291189469190),(167,12986931216839937859609),(170,5172631013800981158220225293254839),(171,1319068),(172,1148540515224412334),(173,11363464596172608692259),(174,999919527222894789),(177,12080996517),(185,347126898681471153537009208638884063592604),(187,1153061707843035311),(188,98967590576290),(190,161631296610338),(192,8670969634170376511647),(195,77077544360078247078420638),(196,572016533485207614),(197,130857387352239),(198,819750800968704162),(199,927837191622869129),(201,1585317652275585055),(204,828758000290545800),(205,65289595223078532371595400),(213,900766658879512629),(214,102766516906484829317120054),(218,1071985917487964323),(219,5213210689498272066079103405883554),(223,11807303349947962138669),(225,1053958869560975444),(227,1630371791967707210),(235,113812272791734),(236,1441184869865873447),(238,8523364153085176234130),(241,1896049531674861590),(242,14647124667723489001476),(243,15503597743),(244,8707723493685574607012),(247,67103463594872390540550306),(248,127006881996971),(249,860287595661549730),(250,1144042963716391110),(256,11879694508),(257,14027440332),(272,1531292598621872196),(274,127006882078903),(284,1544804499364438071),(287,210015244632123),(292,11437945212580626333755),(304,2793753),(306,9335110969270021611707),(309,77078319217912082685616315),(317,4612172457768370216980),(322,14020088513049064284205),(323,139650057699387),(328,1153060608600146101),(329,103371644043195082955489362),(330,138551150198964),(331,14228742341),(332,1135011022027194517),(336,215427258686277483925356986372),(338,1441182670775509024),(342,118477608298068373619736582),(343,12550627477),(344,972890782700191880),(345,11437553313642614874137),(352,139650796044470),(353,1121514519010992287),(362,12617996333166656790595),(366,126034132625999394608021571),(372,25692219556204164505796614),(377,112163609419970),(378,113261375971486),(379,1720503714878914687),(382,179225630400578),(392,963883583378350274),(393,1035950523265114306),(394,1035945575865450695),(395,1035945575865442498),(399,65289521436103339192631442),(401,106397278465679639865393177),(409,10441334570166161858626),(414,1139539363350675613),(424,1585318751787130912),(426,3468379745757912539161),(427,126034501605920164077453380),(428,1712331),(429,13624737989),(432,136904634441911),(433,1135029166586626257),(439,337809006997422084),(441,1121517267924459716),(442,927841590474686518),(443,126941269766614630185648198),(444,1040451924338966723),(445,8523332624589249872040),(458,14027423944),(459,12215107735),(462,14499523693536048365572),(463,1878068121400156179),(466,4612235508163153403924),(468,3137883),(472,1139531116543770772),(473,27808540860943397254594580),(476,8634062631925674623125),(481,76171108344365397736767636),(489,93699573250315130465869846),(511,2535573579910046760885642238582844),(520,127007016149155),(537,318542681399613903564864835070977213972626),(545,138553297944788),(547,112161730027669),(561,4686036004055114489926),(569,139652943790294),(571,139652943757487),(582,1896082520513617987),(585,37783433354932895703539732),(586,11363685296194319745077),(589,1603372184301748292),(617,14351918195407746891782),(621,16913375466),(622,981901272838471763),(647,237502699683922),(651,9445854479708478570680),(668,1039925854765757070662756565084),(669,14020480361403232649276),(683,1720444884026638395),(689,42373990440961600873140891203558342830),(698,14351864145614343290884),(699,3416427),(700,14499438098204019703812),(701,1769969080590188548),(702,14647012050793696116740),(703,10293580449398241935364),(704,14942159955973048942596),(705,14794631044877875544068),(706,8781708647608557986005),(707,113262516822174),(708,1711437685778645084),(709,3547457),(710,571995401650388092935436779666),(712,14228717657),(713,3252489),(714,14315015698961427202052),(715,12544200348022960726041),(716,231455385731154),(717,188574432247890),(718,3449141),(719,579387977797812130688010534940),(720,14610172612439680614406),(721,136902620946615),(723,2285845),(725,8523224525002241286280),(727,995415378645057725),(730,3449113),(731,3514649),(732,3547417),(733,3186971),(734,3219739),(736,120960977592474),(738,12618469214426132832341),(740,16644915299),(742,12080062519),(743,128658296529007),(744,3481963),(745,1042451903236303653104731725849),(746,3547445),(747,16644497575),(749,3449143),(751,3547447),(752,3383611),(753,3416379),(755,563009331009085466),(756,210015244476471),(760,175925887434769),(761,3383643),(762,3514715),(763,3252551),(764,1153060606586699971),(765,945879890288338208386951086135),(766,227057339220050),(767,3416411),(769,3468402264857574285337),(770,3449173),(771,27808503967444253914079257),(773,127242910916704578211946521),(775,1071983718733037726),(776,229256362475602),(778,8191322751510791831698),(779,927843789497942074),(781,68725181423641),(787,3514721),(788,113261375897624),(790,1071983718397493406),(791,3449189),(792,139103053766828),(793,1724930340235640864),(795,11437373172956055117849),(798,136903896236219),(799,846815063408023933836258328631),(801,113263120859294),(802,1053948976305422442),(803,139650997346430),(804,210015244607550),(805,1135020367473262716),(806,1058472919582498986),(807,954876382378442836),(808,990912328102289565),(809,130857655943341),(811,1035948325181489338),(812,140203236384963),(817,549710061984640715279513632914),(818,118761551593629),(821,127007217705118),(824,208915598884924),(825,9298217486070337626316),(826,572025879401291831),(827,1441184320042999840),(829,1387155418232823837),(831,1071983717927633042),(832,169336870731781),(833,1396163716932083743),(835,792337846908681015678904762416),(837,1144045709810909342),(838,11585118262331840045082),(839,1445724208050700341),(841,1071983718196175017),(843,19948973299755241034530820),(845,16644751449),(847,9298230999067840258243),(849,119859250700411),(851,981884780365406231),(852,3383639),(853,12544348970109601751060),(855,12617996332616766644249),(856,1540300897388240918),(857,12986931216839870775321),(859,12215189561),(861,1544765462204956694),(863,304561662667983292341269348374),(865,139650460000379),(867,1720444882952609847),(869,14094150241908870299742),(871,1004404981955256466),(873,14094366416893698367582),(875,1144042956669296749),(877,210015244501051),(879,1053962167961600093),(881,128657491206267),(882,1585318752055590937),(884,115459278781717465495486488),(886,12215083159),(888,693273021504043199034315448328),(890,102266125508775),(892,1148547113099509926),(894,1441196415140692000),(896,234974297003670316004045373371446145005264809475751940),(898,1058468521871622306),(900,445897599560597508),(902,12765570287405265018909),(903,136904634474711),(904,1630370142700265546),(906,1720475121737252923),(908,69516112662215539636289564),(910,4686036004052966744086),(912,92367500042293),(1004,4686035995257142181913),(1005,136353804877913),(1006,37782879880568485488246852),(1007,127006882062505),(1008,1040449724912951465),(1009,69826169618494),(1010,1071986469458452675),(1012,14462598659850004201478),(1013,1071985918628880554),(1014,129208119845033),(1015,127007418998942),(1016,1121523315708190921),(1017,1711436586065690677),(1018,208915598884917),(1019,1720444884026351671),(1020,1148538865957069002),(1021,1148547112361484495),(1022,139104127639708),(1023,1148557009912447166),(1024,1148557009912447198),(1025,3383607),(1026,1711436585126035509),(1027,15121510078609214046209153087049875460),(1028,1062978719374139562),(1029,14499483139698522718212),(1030,1148556460089524446),(1031,1139541013624758459),(1032,9372067505057135509588),(1033,28413151353713248679927833),(1034,14351958748145626693636),(1035,11437373172956122243097),(1036,999920078253678739),(1037,1148548761293119647),(1038,140754468577483),(1039,8634076146023695605907),(1040,3121515),(1041,96768365977736),(1042,1630370142700265514),(1043,1148549312122773662),(1044,14130485216627453763609),(1045,1121518367436087446),(1046,11363757331797856657444),(1047,1121523315238314134),(1048,116554340130821),(1049,968391031363518614),(1050,127008023060646),(1051,38387896273748509057277990),(1052,3137879),(1053,1040449725718405270),(1054,169328549208069),(1055,1062978719441445059),(1056,14130777950603501297690),(1057,1148538315932745878),(1058,3383679),(1059,136903694655657),(1060,3416405),(1061,1139531116745236628),(1062,227807566732857313112457912340),(1063,27808430166954960969039897),(1064,140754602672223),(1065,3449175),(1066,15503507567),(1067,986406529182982294),(1068,1030031402612367554613659238455),(1069,1585317102452645968),(1070,140754200223945),(1071,140754200223957),(1072,136903694672053),(1073,136903627808952),(1074,3416445),(1075,14130629347210840129606),(1076,1058466323385409690),(1077,208915598639163),(1078,567647814995631894392016481083748604067844),(1079,140754199961781),(1080,1531272257656758277),(1081,1148544913472184495),(1082,136903493492920),(1083,1396185707231764518),(1084,1153061707843330255),(1085,2892117),(1086,208915598884956),(1087,17181909081),(1088,2629943),(1089,1121514519010910377),(1090,1720444884831944759),(1091,3416373),(1092,1445688469493293076),(1093,4612181473216847904810),(1094,12987070829528099782688),(1095,1715904447135522852),(1096,1720444884831887415),(1097,3137917),(1098,4686036005156035461182),(1099,567647814995631893182943060488334919032836),(1100,1391659017658638358),(1101,3137889),(1102,130857387614409),(1103,1153061707843354831),(1104,1153061707843297487),(1105,1720444884831887422),(1106,130857387352233),(1107,3121493),(1108,136901345747033),(1109,1391681012522254396),(1110,16711614553),(1111,136903694672041),(1112,153937533927429),(1113,1035941177416278213),(1114,1720444882482847799),(1115,1396207697866981431),(1116,11438053309408789069879),(1117,130857387212871),(1118,1071983718397567122),(1119,1396185709312139289),(1120,14020507397294648148076),(1121,121510263562434),(1122,8523224525002375504008),(1123,470968576149796767899684002923542193684484),(1124,38388006954229444257472567),(1125,972895730032459922),(1126,11364338332985373196341),(1127,1711436586065559605),(1128,208915598762076),(1129,36875853483471386224246854),(1130,1540281106246066198),(1131,1441182670104338464),(1132,1441184869865881625),(1133,1720444882751512638),(1136,12544200349672563974212),(1137,1153061708111864030),(1138,140754199945385),(1139,1144042963716292795),(1140,3247018802579746529300),(1141,119861331796058),(1142,1396148323836420118),(1143,1396163717200535577),(1144,3137847),(1145,900822192136118357),(1147,128656686538949),(1149,1261054628464893974),(1150,1153058406019793064),(1151,130857387286697),(1152,200564724438556292318079533060),(1153,963886874127425559),(1154,6937099128260968175037560423899221),(1155,93701122929993593387991102),(1156,1071983718196240547),(1157,140754200346805),(1159,1139532766214004938),(1160,210015244607582),(1161,1148554259388391598),(1162,103366625961301253300871193),(1163,4686022485557570363430),(1164,1585318752055656473),(1165,1544804499364626526),(1166,28413151358217949630881817),(1167,1153061706769293471),(1168,1121517267924459668),(1169,2810167),(1170,1585318752055631897),(1171,136903627710648),(1172,1153061708111470767),(1173,12618144953603694714902),(1174,1153061708312830127),(1175,11806416151267133292576),(1176,1589839396126687324),(1177,102265185861787),(1178,15503974607),(1179,4686036005156035477596),(1180,1724930340504141856),(1181,1053944575775555645),(1182,2892119),(1183,14020579440598725927004),(1184,1062978718233239739),(1185,12986922209090927779865),(1186,1531274456680013892),(1187,572024778480082969),(1188,1153061707037761695),(1189,1720444884026744894),(1190,1896049531741986838),(1191,1153061708111732943),(1192,1040453574143418569),(1193,37783433282876401110130710),(1194,140204713124056),(1195,112712626946228),(1196,106398090095398386175434784),(1197,139103053717676),(1198,14093884496542821761055),(1199,9445872513348911407290),(1200,15906717853),(1201,846827153773051746698299850807),(1202,1148548761561784510),(1203,999917878962102453),(1204,65289927264465262073856146),(1205,1585318752055656527),(1206,9371756706652316221499),(1207,1711436586065690715),(1208,208915598770267),(1209,128657088421972),(1210,1387190602873372725),(1211,4686036004055584063548),(1212,1544803399852851253),(1213,232759326963731764562383650841),(1214,119860995530845),(1215,12618144953603694714950),(1216,1062978720179642575),(1217,77077544364569200577241246),(1218,9408879919618457878674),(1219,1441185969645985817),(1220,122609439637699),(1221,1711496513744511068),(1222,8781708636061336715426),(1223,1135029166586626245),(1224,819754096617234486),(1225,107214464581781),(1226,11806479189566885912624),(1227,1004421478052601992),(1228,139652608213087),(1229,119861129764959),(1231,119859250716795),(1232,981902380738797652),(1233,981902378591313972),(1234,1531272257522516045),(1235,210564664803410),(1236,4685914399168258334775),(1237,14363033689),(1238,1441220604195168281),(1239,1270046982970499095),(1240,11806753976772442693684),(1241,1148549309102055482),(1242,102265051635863),(1243,193520355442705),(1244,140754200207561),(1245,10256777031044749778965),(1246,419241834279339531873953000630527138512900),(1247,1040449175090118822),(1248,11437553315291949621270),(1249,3137857),(1250,38387896170165717896175641),(1251,117661972889689),(1252,4683302148164768178871033038794696302478278660),(1253,9371986440819572383945),(1254,1585381974108504152),(1255,1387141124581662740),(1256,138553297895597),(1257,1139531116745236676),(1258,139650191056955),(1259,128657827389637),(1260,1153060608599883932),(1261,8191340768108593004690),(1262,76170222679954784024231998),(1263,8523364145387386757278),(1264,92364815654935),(1265,1387139475112828948),(1266,12617996333166656921622),(1267,382840057213919257),(1268,963886880704323638),(1269,8670969634170376544442),(1270,1720475121737195579),(1271,1144016572148334655),(1272,1144031967324389459),(1273,7896161326736329048123),(1274,4612235516962132426834),(1275,4612235516962132385877),(1276,1396148323769294870),(1277,1040453574143320214),(1278,1144042960293060660),(1279,128654940856372),(1280,12617996333166656446483),(1281,1715923141249400857),(1282,136353267695774),(1283,139654889168955),(1284,1067457028019355804),(1285,927840490963058740),(1286,11806488197316097802265),(1287,11806479191216354689049),(1288,7896161328935352320062),(1289,2629947),(1290,990909029164490907),(1291,12080865429),(1292,1071983718196240559),(1293,1004423677881172127),(1294,130857387614403),(1295,8634076146023695663258),(1296,1441185969578876953),(1297,1441221703706779673),(1298,9150625510284716163218),(1299,120960977551519),(1300,75263823616291722141278388),(1301,9187469458837173862555),(1302,2892123),(1303,12617996333166656921670),(1304,382840057146810393),(1305,24482445145825900224364548),(1306,193141617527008043445176549380),(1307,990910129817329860),(1308,2892097),(1309,37782400265222567294836768),(1310,990909029164679323),(1311,36875853474464186835288132),(1312,115154685747236362636640330),(1313,945862966101698942509477904478),(1314,69521462848593782441025686),(1315,572025879401316411),(1316,990910129817362633),(1317,9187518980837935972488),(1318,1396146674501804054),(1319,572025879535648827),(1320,231455385600035),(1321,9408825884121323061434),(1322,215427258796989490610053750803),(1323,12544200349122673680409),(1324,1143983580423577623),(1325,120960776314901),(1326,990912328102273181),(1327,12544195844423333355545),(1328,1531273906789720089),(1329,1040440378661453992),(1330,103915929641106),(1331,1585336893661945933),(1332,1153061708111863998),(1333,860289795624386715),(1334,71032915230477703850606754),(1335,693273021577830176428665282580),(1336,209465153175634),(1337,1387139475112747028),(1338,1148544913002389679),(1339,851282594758877330),(1340,1720444884026613847),(1341,130305551278274),(1342,13020446866),(1343,995399983804268701),(1344,1585318751787196445),(1345,1396149973036736550),(1346,936859236700815528),(1347,136901614280841),(1348,4686036004055584309303),(1349,140754199961769),(1350,15503769639),(1351,115157047326842945460961316),(1352,572011034853433406),(1353,229256563875932),(1354,208915598762069),(1355,1715905546915610656),(1356,11437553315291882373142),(1357,1387177408465379348),(1358,12986931216839937875993),(1359,1058467972988494019),(1360,968380583385489559),(1361,208915598770235),(1362,25502392379),(1363,12080873621),(1364,9335110968720198451387),(1365,9335038906726570426523),(1366,120960977461407),(1367,999917329072120009),(1368,14020097521898660520021),(1369,15503843531),(1370,1148544913472209071),(1371,119860459299015),(1372,8523400185181669712063),(1373,139654889947259),(1374,200564724438542789215913033732),(1375,986405430141468826),(1376,1040440377788924066),(1377,100066162565269),(1378,999919527357005975),(1379,4612095880082298961945),(1380,77077839544019371282784442),(1381,1139541563380416668),(1382,4686036004053235204121),(1383,121510733455532),(1384,1148544912465666214),(1385,1139532216055341243),(1386,145655974592827369775372087065332959723524),(1387,139101912670395),(1388,1153061707843092655),(1389,208915733127260),(1390,58487938578930392849397468480780943364),(1391,1148544913472151727),(1392,1153060608667197621),(1393,119859250684011),(1394,1121513418693992617),(1395,1121518367436087494),(1396,136901614297225),(1397,9408915964910835785879),(1398,229256563884123),(1399,121510263169170),(1401,8523364145386782736542),(1402,1724205376501026591808506092896260),(1403,999917328065290387),(1404,1071983719337189542),(1406,11806479191216153337888),(1407,1040449724778561682),(1408,1040442027928903849),(1409,972894630655197330),(1410,100067638190133),(1411,368932730288936363325267320854),(1412,13020618911),(1413,623992509782536322822372278304),(1414,9408879927317589729454),(1415,7822356347589263671432),(1416,1071983719337238694),(1417,1148547113099706558),(1418,102766738411480520912969796),(1419,1053963273782206618),(1420,139654621479007),(1421,37781219511454120953511958),(1422,139654890078331),(1423,12654858281820885524505),(1424,1144052858179518559),(1425,16913350765),(1426,302086991736597595949030105113),(1427,1441278337079476286),(1428,130857387475107),(1429,102265185853589),(1430,28413003779759010004525081),(1431,129758144225455),(1432,136904634474709),(1433,138554170097787),(1434,139653681725563),(1435,136351656124469),(1436,1071985917353828522),(1437,124830224987382533820768318),(1438,963883583378350277),(1439,1053953926456688786),(1440,15704342561),(1441,11585104751532957933594),(1442,94909827262545555213484058),(1443,1711470125062791260),(1445,70730351792736861527957666),(1446,995400533492850834),(1447,1053962722549948575),(1448,6247192628587577255094402257387526),(1449,13893124279),(1450,1153061707239121071),(1452,8670956114574058995858),(1453,1135024768069632083),(1454,138554371711188),(1455,76774611775733413911953490),(1456,13020602527),(1457,14094366441082954178654),(1458,130304208838818),(1459,1062978718233223341),(1460,1148547112294113455),(1461,128656485163167),(1462,7600896323567142273179),(1463,115461049813296165617090666),(1464,9372081013111265853564),(1465,999919527222878402),(1466,16644735065),(1467,122608030015637),(1468,990912328102264981),(1469,1062978718233108643),(1470,7969961822627082551445),(1471,837769594772381754),(1472,131407344656581),(1473,136351657132089),(1474,77077655076579184211435710),(1475,8670969634721742733471),(1476,14094348402495188885598),(1477,129758144315567),(1478,106663500767381),(1479,460568707380344803758585610260),(1480,954863182198333499),(1481,1135024768069378134),(1482,846821716927331460628863402039),(1483,103371644043146704041164855),(1484,66499000662539930453655698),(1485,126456320483391),(1486,1135023666812919866),(1488,71032583243129772234465454),(1489,102266662002749),(1490,14020363264514386247772),(1491,14020669512591273336924),(1492,990912328102264988),(1494,126456051523643),(1495,113811936993429),(1496,9408897943914652590239),(1497,139650460450984),(1498,1144052860528795817),(1499,208915598762037),(1500,126456052047935),(1501,9371999958763870371986),(1502,127008559980710),(1504,115461049669148541612539998),(1505,139654621216831),(1506,14094366414690984083550),(1507,138554169589859),(1508,562997786136993817),(1509,1144045712696926382),(1510,1153060608667246779),(1511,1896084166291136548),(1512,1042372112582506910362749681668),(1513,136351522463805),(1514,67103463590368790980288686),(1515,1039945803960003394480294527029),(1517,837738255872376885),(1518,8191340774156578226348),(1519,1144052852273618997),(1520,1121513418693976233),(1521,116561655341149),(1522,138552693817437),(1524,14094348400292474601566),(1525,127242578699636776481374212),(1526,9335110969269954240684),(1527,1139540462862434485),(1528,175926021652497),(1529,7822293274650800529501),(1530,1071985918628880557),(1531,8633995072433504403602),(1532,193520221224977),(1533,117661166985311),(1534,1396149973036736534),(1536,1711506409348890648),(1537,1878070870179201083),(1538,126456052408487),(1539,8634067138825112166580),(1540,9445872506752915439803),(1541,130306356609221),(1542,8117553797862142804154),(1543,1153060607526346933),(1544,13020651695),(1545,1053955576194228371),(1546,67103500542409780936302778),(1547,76170222679954784024231995),(1548,106665178579103),(1549,1067475172176011466),(1550,1071985918628978861),(1551,1076474123549687954),(1552,102766516906484827102527542),(1553,1076488967493869762),(1554,140203706269759),(1555,382838407610933273),(1556,9298122885736667971708),(1557,7969921293529441157316),(1558,107214598815895),(1560,4685887373722404691993),(1561,1724948484660756565),(1562,37783433282875301665611796),(1563,4746633558828149357329325988479122),(1564,138554371711148),(1565,98967321255991),(1566,139654890201304),(1568,72241951798120116749811859),(1571,1144013269855346773),(1572,139654890201272),(1573,1441261844136173627),(1576,7896161326732638060603),(1577,100059786469400),(1578,9408911456362869244086),(1579,58487898014111185546056620586278371332),(1580,38387896170165717829066777),(1581,76774685706854585518948411),(1582,1040442027928895656),(1583,7600887316368625746056),(1584,116560447045689),(1585,9371900854832251437182),(1586,1396185707231764502),(1587,15503843494),(1588,8191345281054807711931),(1590,127007419056286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475851,get4 s2475851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe40ddcb3d18d9 0xd6c28c83b5144e 0x2c0a0aac03902aa 0x1540b945618422) (w 0x21e45ee856900b2 0x190a0b9c03902ee 0x21e40bb817308da 0xe410685610a22)) (q (w 0x5741124173849e 0x56427c8a18844b 0x14440bb456185e6 0x10d455f811116da) (w 0x11b459e856100ae 0xd6c106822508d6 0x4460aa803902e6 0x2b3c2b6869f1819))) (q (q (w 0xd0c4c686531252 0x13b4108820d0cfe 0x44601c820f0222 0x198a059c2810165) (w 0xce01982b90202 0xcc32c84390b19 0x6640bf8215006a 0xfc3a1803910e6)) (q (w 0x23fc62f40338222 0x190a0aac5150aba 0x1d0a0b9c46d08d6 0x11ac236815582aa) (w 0xce0198039007e 0x127a0bbc4f718a9 0xb8c24f42258622 0x4f450f841b0ac3)))) (q (q (q (w 0x26b43bf458d8ad6 0x19842c5876d0e56 0x23a43bf461d9316 0x27c3b687930e56) (w 0x1e7430e841d0782 0x146428a83e10ada 0x552019c0330222 0x289c209846b007e)) (q (w 0xe41ad8519076a 0x24b430740338066 0x55427c817282ab 0x11b423580390a22) (w 0x5ce113825482ab 0x5cc12982151605 0xcc0888155077e 0x21e44a4864282ab))) (q (q (w 0xe443980330a22 0x89e059875882e7 0x1e7230fc1510595 0x9143a18253044e) (w 0x10744e98b230066 0x89e1dd83bf013e 0x1e720aac15502e6 0x11b43f741738c3a)) (q (w 0x187643c85650ace 0x5431488e90c2d 0x30542b4465386ea 0xf0404f865308da) (w 0x187427c8173083a 0xf84288887912be 0x55401981110072 0x11b40dd4155844e))))) (q (q (q (q (w 0x5ce0aa803908d6 0x21cc5b9865917a9 0x5541ad803902e6 0x298c12982168377) (w 0x5745b980110026 0xcc088803902e6 0x2e82019c1bb02aa 0x85407e867f02b2)) (q (w 0xe4276821316d2 0x2de404b8b5881fb 0x16140c3860f0782 0xe4276846b08da) (w 0x8920aac03301fa 0x13b4589817713d6 0x2cf40f88b3882bb 0x11ac23681550c1e))) (q (q (w 0xcc27680fd02ba 0x232a019c0390222 0xfb410980fd103e 0x119c573830d061e) (w 0x15c4da41118072 0x5565628347143e 0x55458982c30fdd 0x2b9c187830d0222)) (q (w 0xe401984671056 0x183c10a89848067 0x144c235846d0aba 0xe4109803307e2) (w 0x80c181831c8223 0x5561dd8435063e 0x55417680310335 0x18b20aec81f02ab)))) (q (q (q (w 0x21cc0ae807509ee 0xe410980fd0222 0x30a207ec03307e2 0xc9c5438ae9171e) (w 0x107421a809f0406 0x9141f883bb077e 0x82c0c182548223 0x57643a860f0942)) (q (w 0x1cf40a983e71475 0x1d443a087470e46 0x11340ae8ae510c2 0x4441dc83bd083a) (w 0x5761f888751646 0x57403781690941 0x1574307811105da 0x3f443a846b08da))) (q (q (w 0xfc4289856d1646 0x1ca2037c0330072 0xa04168815318a6 0x19842c589b10d0e) (w 0x74c0fc8c29127e 0x83c0b28209052a 0x136c122815502d6 0xee41de8acf083a)) (q (w 0xfc443a8b230222 0x24fc0b68a8e82ab 0x136c14a89dd03d2 0x9e412d415d8536) (w 0x262c32a85e10e82 0x5745f08b330ea2 0x2456f8ab50536 0x1074567815501fe)))))) (q (q (q (q (q (w 0xee450f83bd01d6 0x21d4122811105da 0x144c2b68b2301fa 0x1bc019803907e2) (w 0x2b4411e856a8223 0x1bc08884f702ee 0x3f401c803310ea 0x261c093872880df)) (q (w 0x17842c589b10502 0x2d1c32a8661151e 0xa6c4ee84cf171e 0x2b3c2c281bd1626) (w 0x25c10583bd083a 0xc0c11d8169006a 0x12a4276849f0942 0x9141fc80fd00de))) (q (q (w 0xe4289856d10ea 0x254201ac03307e2 0xe4019803508ce 0x1f3426687d28067) (w 0xe621b8572806b 0x32037c21314f9 0x13e447f40fd86f2 0x49e38887ce8223)) (q (w 0x49c33881c71275 0x55659988650aee 0x1dea0aec4f91019 0x30043db816591de) (w 0x28f420a41699316 0x1594019857282d7 0x15ac0bb87ee82e7 0x66e019879a830f)))) (q (q (q (w 0xe20ddc5730ad1 0xe627685650066 0x10ca0e9c50b0961 0x1dc187817715ee) (w 0xcf436741e988ce 0x282204ec09d14ee 0x284c4c3420392c2 0x2812112c765168a)) (q (w 0x2aac20c42279762 0x1f1a11dc2f106be 0xc0c172425b9652 0xd4c1a7847c852b) (w 0x8ec0e884de863f 0x10dc60785430a8e 0xcc47f89128477 0x244c3a787c709f2))) (q (q (w 0xc640cb43278066 0x52e0a58a32869f 0xd4e5f789611265 0x29ba0e9c1d30965) (w 0x96a1bcc1530496 0x2d2c47b8b810702 0x12b4410867084b7 0x96c20944338a3a)) (q (w 0xcc21b84151556 0x12c641081c684b7 0x106c20e832911a2 0x13dc5028101082a) (w 0x1f4c439880d09c6 0x1f3412d87c70066 0x96e10383270066 0x15c19b806d0209))))) (q (q (q (q (w 0x5ae193816a820b 0x10dc0198b4d0375 0x12ce0b5832704b6 0x3fc00484f71019) (w 0x10dc193815d0966 0x2a12259c03302d6 0x2fdc18182171602 0x96c0b584350336)) (q (w 0xc9c259841b06b2 0x308c1c08b28842f 0x203226dc013068e 0x10d426d82171882) (w 0x106c019816b086e 0x287a0b5c3270966 0x1f1a10bc38105c6 0x1e2a0b5c03302d6))) (q (q (w 0x309411243818bce 0x3ac5c0873704e6 0xc9c21b84150826 0x1f34295876502d6) (w 0x896019825b0f16 0xe040758177143d 0x1f1c3e982ed0ef2 0x1f34264825b044a)) (q (w 0xcc0cd832702d6 0x13dc5848a048703 0x1f1c0ae8381101a 0xcc0b582ed044a) (w 0x6ea0b5c3270336 0x82461b41bb982a 0x89620d80ff052a 0x10542098b6b06a5)))) (q (q (q (w 0x2d3c15f4353886e 0x5dc5b64381970a 0x82403644b38836 0x12ce20d84b301fe) (w 0x10e4259817711ed 0xd4c0ae82ed0702 0x814019819b05e2 0x27c47441778f8e)) (q (w 0x1de40dd83538762 0x1cdc4a887b50d36 0x6ee019878b0336 0x281425683290449) (w 0x197427184f70ba2 0x107421a88d102e6 0x2c8c0ae84870376 0x14ac3bc83530fa6))) (q (q (w 0x2e412d878b0f9a 0x254434d87b50e6e 0x5ac019819b064e 0xcc3e3816b040a) (w 0xc9c12d816b02ee 0xd044ed40b98066 0x2ab43f7415d80ea 0x2e401c8b130ff6)) (q (w 0x236439440398f8e 0x5ae26787508173 0xce01983270071 0x15aa01cc8ef0e6d) (w 0x85c20d41738572 0x66e0c28ad082ef 0x6ee2a382030a85 0x1f1c27c88ff0e9d))))))) (q (q (q (q (q (q (w 0x27cc06d87448407 0x1dac1aa8728844b 0x36e3c1844d01b6 0xbe42ef88b70949) (w 0xa7461d88d30a1e 0x1d1c2958399090e 0xf8c3a3425b8e7e 0x1d8c1508734864f)) (q (w 0x1e2438986dd0d42 0x8943c043538f66 0x1d5c06d8740844b 0x13e40c5825a81b7) (w 0x36c2268111064e 0x36e1128353044a 0x1d140c5c56d11c9 0x8963c08c510f56))) (q (q (w 0x54c3a0818b1615 0x444012418b8e52 0x1cfa088c0330406 0x1d1c1cc8723165a) (w 0x26ac112818b0222 0x11b422680db040a 0x80c01980250c7a 0x1eaa06dc46708d6)) (q (w 0x1652088c78118a2 0x2a040c984d30506 0x1fb43a7418b8856 0x14ea101c7c701b6) (w 0xc7c519818b09aa 0x2a04110819308fa 0x62e438878d173a 0x94236846b0fdd)))) (q (q (q (w 0x1fb43a242258066 0x36c1018033004a 0x29a42b6875084b7 0xcc01287ed044a) (w 0x62a141c0db0406 0x2124432862512d6 0xbe4517860d10a6 0x1bec3c18b9d18da)) (q (w 0x1714542418b8d8a 0x11f41738743071e 0x181442986270442 0x10ac435865b0cbe) (w 0x62c01980250fda 0x894534856d04b6 0x36c5b48203004a 0x119c235846d03aa))) (q (q (w 0x1d1c1418033089a 0xcc01287ed08ce 0x96c19380db0406 0x36c10180250fda) (w 0x244c06dc4670066 0x7564e683208317 0x11341ba8b2d0c51 0x119c00a83e30732)) (q (w 0xcc31e86170c9e 0x62c06d846d08d6 0x107430186288407 0x814505864f089a) (w 0x5410182050376 0xbd437c863d08ce 0x2401b8033004a 0x11b406d800b02b2))))) (q (q (q (q (w 0x80e0c5856d08d6 0x190c173862703a9 0x2fcc46887dd0cbe 0x1be432282030c96) (w 0xdc1f1818b004a 0x2400580310732 0x193c0ac801505ea 0x119c235846d01b6)) (q (w 0x1fba00ac033089a 0x202a018c07300ee 0x176401c403784ea 0x2ad201cc52b0c22) (w 0x2c3a018c0150062 0xc43e340db86b2 0xd641fa831c8063 0xc241fb4159852e))) (q (q (w 0xaec0c3418b87b2 0x18f403984f9156a 0xcc0188025002a 0x61e27b8a048063) (w 0x40420d821702b1 0x15ac0198031030e 0x319a0eac79b002a 0x5640f7420382fe)) (q (w 0x183c32c83070406 0x1d3c01880150066 0x61c0ea82b90f36 0x5660ea82b90062) (w 0xe20c3c1530e55 0x1de43c58399090e 0x5643d487b50f9a 0xa8439b40398066)))) (q (q (q (w 0x1ea438b86e10d4a 0x1d920eac78b0066 0x1ed40ea81ef840a 0xe63e3803902b2) (w 0x56627d81731409 0x1cda0b9c48714e1 0x30740db41d58496 0x1594307834100e2)) (q (w 0x1c658984ed0572 0x2fb429e81b10981 0x1f1a0dbc3410ff2 0x5401c803100e2) (w 0x80e554826480e3 0x6de27981b70ac9 0x6dc50282b90405 0x13b415e860e836f))) (q (q (w 0x59c0c642039626 0x221c5a883ac82cf 0x176445c42179092 0x5fc45d82dc8443) (w 0x16545c385750046 0x5c40b782e9083a 0x1a944d2874f042e 0x87442487170dc2)) (q (w 0x295413988870436 0x2cdc13980ad0442 0x1d943bc87b50732 0x1ea420d832916c2) (w 0xa6c276878b0066 0x2c4c502813d13d6 0x195c3ed80310406 0xe403880150066)))))) (q (q (q (q (q (w 0x129c183879a815b 0xd0460e84c50dea 0x1c432b84ed015a 0x1c4201cc0330072) (w 0x2bfa038c7770a56 0x210c056c20f0422 0x5dc421421795d6 0x2c9a110c141027a)) (q (w 0xf4c3b74225975a 0x99610a861484b7 0xa0e56481d712c9 0xc3c0f4833514a5) (w 0x40450f429780ea 0xb76187830d140a 0x56417ac3050f35 0x74a0acc1b705ba))) (q (q (w 0x23ec0cf85b30aee 0xca42a0876504de 0x106c20a82070e6e 0x206c080894909c6) (w 0x30401987a90572 0x13240ac884304ca 0xc400a81b70f9a 0xe2430a41598072)) (q (w 0x106c0808103140a 0x203427181c70652 0x174401c8031002a 0x5643e98a950cba) (w 0x40e3e680330f52 0xcc081826b044d 0x40e10681590062 0x38c24282a515e9)))) (q (q (q (w 0x6f42da86270b16 0x18c431a86390c76 0xca420a8711083a 0x92c0a980c10dda) (w 0x1cdc4218a5307d2 0x1b84352879b0612 0x1e2c29580330f52 0x1f340818779024a)) (q (w 0x8844b284fb09c6 0x5401c8031140a 0x83c1088a24824b 0x13ec09280d71086) (w 0x54502822112ca 0x7ba092c0390062 0xa6c14187371462 0x540928ac912ca))) (q (q (w 0x1e2c01987a90072 0xc243cd41258206 0x2c4c0a0884302b3 0x540a0c7c7140a) (w 0x6de09280390062 0x6dc1a082f514a5 0x4960818039024a 0x259427d81590071)) (q (w 0x540188a050442 0x12c454a41598072 0x294c19487cd0fa6 0x1ea4092810302b2) (w 0x8844b284e30066 0xe400a8031140a 0x6de01c82f502b3 0x7a20dec5010909))))) (q (q (q (q (w 0x6dc529833500ea 0x1f1c01c81590206 0x112c60d84bc82b3 0x21a43fd815d01f6) (w 0x50401984f30682 0x4940ac80310206 0x5da01cc039002a 0x20042768827027a)) (q (w 0x542b68569004a 0x276a07dc0330072 0x2c0c7864301b6 0x18f401880db8012) (w 0x9400a856d113e 0x40e07d80330072 0xd6402888e51509 0xc45a785630836))) (q (q (w 0x2004276889f0c7a 0xaf407d8033004a 0x15b42b48103027a 0x40c11080150072) (w 0x15b4400856909da 0xcc01c8025002a 0x13dc41380da81f7 0x9401880150ad6)) (q (w 0x36e01c80330c7a 0x36c15f8b530621 0xc400a898f01fa 0xe431e80fb004a) (w 0x4141a341038066 0x2450f89db0012 0x40c4848b53020b 0x18f406d82bf0abe)))) (q (q (q (w 0x3ec00a898f01fa 0xcc01c80250062 0x263c1b1837a81fb 0xafc07e860f0336) (w 0x9401880150abe 0x3ec01c80330c7a 0x2c08240fd81b6 0xc400a889f001a)) (q (w 0xe4019863d004a 0x3f414b860e8207 0xc406d81030abe 0xcc01c863d004a) (w 0xcc2c6802481b7 0x36c00a80fd80ea 0x179c3ce41038072 0x8da082cb230eda))) (q (q (w 0x46c0bd81470182 0xcdc14e844b0946 0xca40aa85d9143e 0x3ac0bb841b082a) (w 0x9400a877f020a 0x157c06d80750c7a 0x3ec08184e30eda 0x90a092c0330072)) (q (w 0x12740bb813b0b46 0x36c0198025002a 0x6143a141418072 0xe401281410946) (w 0x40c2af81250066 0x50624389f4824b 0x1e0c3c689b313ed 0x26b40e3873482b3)))))))) (q (q (q (q (q (q (q (w 0x19742e8812700e2 0x17642f6815902d2 0xb9419481550222 0x138c5918b330606) (w 0x18144f481ac80e3 0x56460b85390bce 0x8245918b330222 0x287c07580ff00da)) (q (w 0x1d431e802500e2 0x263c081812501b6 0xe400a803301f6 0x2c041818a8480db) (w 0x59439c40719612 0x2e745c981110856 0x289c19481550bb2 0xd8c038806d083a))) (q (q (w 0x18f40128015131e 0x3ec01c80db0066 0x1b608184e3024a 0x146019803900a2) (w 0x2a1425181910a29 0x2d3c1b181770642 0x540368569027a 0x9402880fb01b6)) (q (w 0x8da028c0390066 0x55425185d902f6 0x106c42183290182 0x41414e80eb02ee) (w 0x138c3b6863d0efe 0x14407e80fb0fe2 0xe4012801501b6 0x14407e82170066)))) (q (q (q (w 0xe4012801501b6 0x2f3c32d40518066 0x260460d867280db 0x12fa038c2030682) (w 0x10544e88b5d0dea 0x3ec0388a6b0942 0x940288b1309da 0xe431e8031002a)) (q (w 0x2f6c3ab40158066 0xce27c85648063 0x1e6a01cc2b50ad1 0x1f4c00a85710476) (w 0xb1455c847680a3 0x724027826f11ce 0x5420786310092 0x56c0ec869680e3))) (q (q (w 0xe7c2ce848d0b16 0x19a4333866f122e 0x1d945c189110a46 0x1b843d487d50ef2) (w 0xa243e684870d4a 0x2f34038854704e2 0x1c600a8571089a 0x170c0be81d50461)) (q (w 0x12bc0d281a7073a 0x19a433385db0aee 0x132436984e51352 0x1de45e1878b090e) (w 0x1b843d487cd0faa 0x540388b350d4a 0x1f1c3e98051089a 0x4ac094823280a3))))) (q (q (q (q (w 0x148c272871080e3 0x10dc229878481b7 0x15742af814681f7 0x3fe00a878481fb) (w 0xa0410c8121174e 0x176c2f789868207 0x4163b489070e76 0xe8c22b82fb078d)) (q (w 0x170c2e3857900ca 0xfc43cf412582fa 0x16842c9803a824f 0x16dc2f780e7054a) (w 0x17742ed845708b6 0x81c3c788ef165a 0x54c065871f0dce 0x4a63be873b0496))) (q (q (w 0xf14139829d0209 0x4163be878f0ed2 0x4ae39d88991199 0x104c4b0870508f5) (w 0x83c1708ba9144e 0x10dc1d885490c8e 0x9cc082812b0f5a 0x4f63b4878f078a)) (q (w 0xd6c1088a271731 0x4f442583b107e2 0x9cc09587ad086e 0x2c1c08287690f1e) (w 0x1cec126815307ce 0x4163b4878f04e6 0x4ac08288110a31 0x4163b4878f04e6)))) (q (q (q (w 0xa6c12181850ea5 0x943d68c6313ce 0x1da43c782730e76 0x315a082c1050182) (w 0x188c33d82a511ae 0x212422a85d50b16 0xfa45af884f0c12 0x1ab40a9841f14c2)) (q (w 0x1da439d87ad0dce 0x4f60108c628257 0x1f0c3d6839b0255 0x94c128877d048a) (w 0x554129813c82ab 0x55628c813d84a2 0x5664be841f0f81 0x56e1cd83990f5d))) (q (q (w 0x5660ad8159075d 0x11ea0aec3690889 0xd1a0b2c475002a 0x12457041699566) (w 0x43e140810e831f 0x25f43e0841f0f55 0x53e212814e8337 0x6b61d58a591021)) (q (w 0x1eb457280890ef9 0x93446b82230156 0x854037408984fa 0x6de510873a80df) (w 0x265c1c581911621 0x24c069884b08f2 0x34e0ee883b12a2 0x72606583e711a9)))))) (q (q (q (q (q (w 0x44415831307b5 0x24e1df8b030126 0xef4008843f05e5 0x2b9a0e9cac301b2) (w 0x74c03a81431166 0x291441541dd87da 0x270c51041e987da 0x80e12689ce83df)) (q (w 0x85e29185250f79 0xfb404981dd03d1 0x27e444081b68127 0x1da43be878f13de) (w 0x1c9c511876a836f 0x162c63281dd8eaa 0x2e24334866f0bb6 0x50c06c8215036e))) (q (q (w 0x366060856d089a 0x3ea0f4cc650ee9 0x176c3348b63047e 0x84c0db85cf03d2) (w 0x2ec1de853d16f6 0x3042b683ed1196 0x2adc176805b0136 0x24c17880d915ce)) (q (w 0x8fc5bf855281f7 0x1cc100882283d3 0x11044908b8d1586 0x2b9c18c80fb00aa) (w 0xbb4122885f01b2 0x211c28c82510126 0x50c56140d987da 0x36442584371452)))) (q (q (q (w 0xfb428c8251108e 0x3ee112878681b3 0x8865c4866f0b16 0x20ac226806f0f96) (w 0x217c2b682ed01b2 0x211c28c82510126 0x222433b409387da 0x25c58140d984e6)) (q (w 0x211c0498097877e 0x50c0e9409387da 0x2a9a0e9c3db07ae 0x74c16f82f300ae) (w 0x34c42383731242 0xfb428c82510126 0x2c0a0e9c85f0ada 0x20ac186809b05e6))) (q (q (w 0x25a112c3ed15ce 0x50c1ed830d05e6 0xfb4112893508f2 0x34c0e9843f086e) (w 0x146442382510126 0x24e1f6885f0ada 0x24c04bc56f10bd 0xaa40f1866881a7)) (q (w 0xa0424941d3910a 0x3a613080e883c7 0x8c2112c2790a6d 0x2464397422793aa) (w 0x8ee0ad84dc846f 0x1eba121c2a90ee5 0x1b5c3eb42618d4e 0x27bc4ea8b7e84cb))))) (q (q (q (q (w 0x8ec0ad87a084d7 0x8ee4f8801502b7 0x11644518839145d 0xa0e49c85e884fb) (w 0x1f040a983e908a6 0x1ce43bd87ab0fae 0x19a42ed88be852f 0x2c844a38885056b)) (q (w 0xad403342bf8fae 0x1edc21187ae80cf 0xafe15f877a85bb 0x1ce217ac89b0bd1) (w 0x9dc01b42bf857e 0x9de0d28258806f 0xc1632a88450d95 0x1dca188c0550891))) (q (q (w 0x1164227877d002a 0x1c2c00a871e8627 0x1e3c1f28b2c8633 0x1df43dc87ad0e76) (w 0x14940988550863b 0x2a605483ae8263 0x190a193c96102b9 0x21443bf80330572)) (q (w 0x54c03c80d9089a 0x944395876d0156 0xe6c28a88a1048a 0x36600a8795083e) (w 0xe6c20f845300f1 0x1cac47980210f2a 0xcd63cf87590756 0xd061ea814318d9)))) (q (q (q (w 0x1d6419a80d90e85 0x147c45388ce81b3 0x1e543ce8be514c2 0x1cac19a80150ada) (w 0x1f5a1a3c7590756 0xc921a9c7ad0856 0x1eda192c2b106fe 0xd9449042bf857e)) (q (w 0x66c14b4355877e 0x1540d88aca852f 0xaa4123810e86b3 0x251c11c86b0821f) (w 0x113c48e42398196 0x240058a7c86c7 0x118448d4009801a 0x1ff42a4400b9256))) (q (q (w 0xdce0e68200801b 0xac21bac4cf12e1 0xc244a8837b932e 0x10dc010437f87da) (w 0xef41b384468703 0x17dc17e439d8776 0xdb407982d90b7e 0x216c0c98407080a)) (q (w 0x247216cca81083e 0x1ef43bb83e70742 0xf9c48e42fd8e6a 0x1de03b82c486db) (w 0x15a21b3c3670775 0x75e0eb85670716 0x1dda15ec2bd0011 0x1b021cfc74d04a2))))))) (q (q (q (q (q (q (w 0xb6015802d046a 0xf4e230886711b5 0x138c251817b106d 0x10621eac89d0612) (w 0x22157cb79055e 0x11bc23883090d26 0xf9601f85aa87b3 0x22943a182111179)) (q (w 0x1ee400a87ae87eb 0xf4a1fbc5270a5a 0x82c5dd43d38742 0x19ac53644358412) (w 0x267c2a8444b8012 0x62e0c583de88af 0x13f222dc41f0ee5 0x7d2233c4a118ce))) (q (q (w 0x1e7a0fac49f183e 0xc341f9446b88a6 0x11d649a8c6c88db 0x11ee004818d1779) (w 0x123639d84e50e69 0xd061ed834107ad 0x108c24eca4112e1 0x2ac445386aa8963)) (q (w 0x2a7c40c8a7c8967 0x2d605a8a7c89ab 0x136e4cc885d0f29 0x136a26ec85d0b21) (w 0x1e7a26dc63d08a6 0x266426d84fb90ba 0x165c39944db8c7a 0x70455e45018ec2)))) (q (q (q (w 0xb3c4c38485054a 0x22c401581350eda 0x1ccc58288fb02a6 0x16e42c586230eb2) (w 0x70628086091092 0x704280c39b0f29 0x24020e0c85d09ba 0x261c24282cf04fe)) (q (w 0x38c01688b1026a 0x200c2dc858b0c46 0x1804304884902a6 0x145412280ab0b2e) (w 0x113c397402d87d2 0x56c4d1802d0e62 0xae400484f70382 0xe42b481f70536))) (q (q (w 0x81c20e84db0aca 0x1e42016c44d0c7a 0x1e8c22787a110ba 0x28d2016c63d005a) (w 0x56c48e403984fe 0x1cb44d5876f0f42 0x38e20e8a8b10ba 0x2b6409ac4710011)) (q (w 0x38c3c841c18ad2 0x702071c02d0c7a 0xadc00441c19142 0x22840e084db8572) (w 0x1d7c03c87308383 0x81c42e80d889bb 0xb641e340d981c6 0x189c07282371402))))) (q (q (q (q (w 0x199c33688530bfe 0x137429288850cd2 0x18f40ad825716be 0x29a40a2862c85b3) (w 0x142e27688e30fda 0x19640c888c30641 0x2b4444f838706fa 0xc8615c82b70012)) (q (w 0x111456b89610a89 0x110c60c83030bf2 0x15a427b81650426 0xb6428583210ace) (w 0x144c1f080d907e6 0x18f4103841d0a2a 0x1ec206cc0e3005a 0xb663b087331026))) (q (q (w 0x38c0168207083a 0x140403c40d981b2 0x2174190c72b0eb2 0x18f4103841d01b2) (w 0x1dc206cc0e3005a 0x2a2c39387550c06 0x38c0168207083a 0xe6c03c40d981b2)) (q (w 0x81c20e832086fb 0x364071885d005a 0xdf4393402d8c7a 0x1cba06cc7730eaa) (w 0xc863ae80e380f2 0x11f4079836b0665 0x8343aa41938326 0x1c943ae82390667)))) (q (q (q (w 0x83406c436b8eb6 0x225a1bec8db0552 0x2514072840505aa 0x181442985ff10e2) (w 0x14941be86690cce 0x38e4cc84dd01c6 0x2474072c20d0edd 0xdac07187a10e5a)) (q (w 0x26640ad89ab16be 0xb42b68207083a 0xb3a071c63d0886 0x31c2c589870072) (w 0xaa42f481d30cde 0xe4c1c888af0ede 0x1b343c886e507de 0x114c29286910e06))) (q (q (w 0xe6396824d02a6 0x188442285e901c9 0x1eb4071841d0072 0x1e8c221802d0ada) (w 0x1fc41a340398c7a 0x31e22684530f76 0x1df41288927068d 0x1cec1cd824d0256)) (q (w 0x221406c40e58f86 0xd1c1f788af01b3 0x342095c601108a 0xb6c09780910afe) (w 0x17fc0b08405080e 0x19a433389170b32 0x91461080d903a6 0xf141f78927115e)))))) (q (q (q (q (q (w 0x165c35a86790a4a 0x149409583350736 0xe42b680e5018e 0x110c103802d01c6) (w 0x362095c63d083a 0x11fc3108845041a 0x13741f481530a1a 0x394063812b0e62)) (q (w 0xb42b68207083a 0xe4071863d0886 0x31e49287248073 0x188442288850665) (w 0x1da42928453018e 0x15b401c875b0ebe 0x10742218207005a 0x81418e402d8c7a))) (q (q (w 0x41201cc927040e 0x107c3e180d98042 0xe61d5803916be 0xe641f182050251) (w 0x38e12989270f72 0x38e0718be10f59 0x249c11d89990071 0xeac07180d90756)) (q (w 0x2b7201cc3ab027a 0x189452686830112 0x109444385df0b16 0x2474306861310a6) (w 0x1f0c4cc83a10392 0xf9c12386e70d5a 0x2260a987b90196 0x274c06cc2ed00dd)))) (q (q (q (w 0x1cec06581b70112 0x1df41f880930f72 0x1da401c87ad15ca 0xc9424f403981c6) (w 0xfbc044c309007a 0x3963cf803901c7 0x1a9a082c03907e5 0x4a61e383cb089e)) (q (w 0x2a22095c9a71109 0x1d743ad8461084e 0x4f63af87690eaa 0x312203bc07500ed) (w 0x4c4df41b784a2 0xc761c5816485ab 0xc96104820b14f9 0xcce2a185af0a89))) (q (q (w 0xf5a1a3c3a90809 0x543b4436b86f6 0xdee3ae89a308b2 0x253c494891f0011) (w 0x151c0ae854486fb 0x11fc0a5847c82bb 0xf7457582548297 0xc242b7855d0a32)) (q (w 0xd021e5c3ef10ba 0xfbc18487f10716 0x1ec423087ba8683 0x1e2429687bc87bb) (w 0x1e4399444395c6 0x159c0a28564888b 0x7760ee877c8a17 0x1d743b881ef1109))))) (q (q (q (q (w 0x7be13587830e5e 0x14763dc83a10f85 0x14ae3b883a10ee5 0x14e63dd839b0f49) (w 0xcca29dc4530f45 0x1d622afc54512ae 0x1cac3ca856394c2 0x1c141c389088ae7)) (q (w 0x238c0a2816503ae 0x2b522bfca6909da 0x2bfc5604585865e 0x7022c6c2050416) (w 0x5fc41a41c18ada 0x1eec52f87608b27 0x15b401c45978e66 0x50c4b445a390ba))) (q (q (w 0xc0412883d707b6 0x4c008892707de 0xcd619a87908b5f 0x157a2dbca610e55) (w 0x222e2c1bb064e 0x1e322eec4f309ea 0x1dec3b387ab184e 0x14a43e045f78e72)) (q (w 0xebc055872a8bf3 0x1a8c5d2460f8b22 0x1d5230ac65b0f3a 0x6ea30bc5cd160a) (w 0x28843914327864e 0xdf61be85c48c3b 0x18a6391824d0e79 0x85c3e885290f85)))) (q (q (q (w 0x18d629487ba842f 0x1ef231cc5290f89 0x1f3a31ac6390c6a 0x9a2fcc6e30bf2) (w 0x24f448a40278ada 0xae400446398906 0xce2b4889f0066 0x9c3d383f10f31)) (q (w 0x1cd428a839f0a26 0x81c29487630f66 0x17e42b686350382 0x1e8a31dc443042e) (w 0x1dcc398802711d6 0x1d7c3d7820d0a26 0x15b431a81c10c76 0x110c10b85f9040e))) (q (q (w 0x7d417182ae842f 0x7d653e80150762 0x2cfc6348a2708e9 0x85453e81f505be) (w 0x18f458e82130702 0x7d610b8015166a 0xe041038c070c79 0x85c00a8b1d166a)) (q (w 0x1f14291879e8703 0x18f41c083f103ea 0x7d610b8015166a 0x85e21b8207180d) (w 0x2f2c1c3849f0f2d 0xd6c209847702ca 0x10dc00a8b170202 0x85e10b83f107da))))))))) (q (q (q (q (q (q (q (q (w 0xcf605d8a650679 0x10dc10b83b1042a 0x24d40b24215840e 0x289c04e8412842f) (w 0xfc421b8b1706b6 0x27610a83b91096 0xcf44ab85c11825 0x8a421b8b79142e)) (q (w 0x8a604e82150762 0x73419ec19d0e85 0xd7c26f81cf0a22 0x8a42a483b116f2) (w 0xfc10a895f086e 0x27604e89d307e2 0x13f461180730cd5 0x15840b441cf870a))) (q (q (w 0x845d94169839e 0x85604e8015039f 0x9400a835f02d1 0x10d44ab4229813a) (w 0xcdc11485490042 0x5404e802502d2 0x540108ba882d3 0x1522114c169013a)) (q (w 0x5a411489610ca2 0x8a63248b6e82d3 0x1ca43b582390f05 0x1194615435f8f02) (w 0x1fc418483ef1186 0x1cd21c0c0250b5e 0x162c24389ff1442 0x8a4333866f0c22)))) (q (q (q (w 0x8a662d8a110732 0x8a41c088f30f21 0x8421d81f50546 0x8540b48015013a) (w 0x19a404287828453 0x23cc1f48bd10702 0x1ca434486c50eae 0x8a43c486fb0f02)) (q (w 0x5404e80210876 0x1e7a114c21502d2 0x8a400a83818072 0x8242c64215842a) (w 0x2b0418187428453 0x541048435040a 0xe1604e8215004a 0x94c115820b15dd))) (q (q (w 0x854147838502ea 0x27604e81690c62 0x1e0c5c984e51191 0x2c8422c87710f66) (w 0x2d6c59287b682d3 0x19c45e387390ef6 0x5a4369866710ca 0x1f5c1a9814082d3)) (q (w 0x2c8c0b487d10476 0x27400a8bb48283 0x2dc413c803082d3 0x223a018c1410222) (w 0x4463f98281160a 0xcd2018c9ab0061 0x27400a856f10ba 0xc20bac1690283))))) (q (q (q (q (w 0x2740fa8175036e 0x860b480150042 0x292c46281cb02f1 0x249c107803f0063) (w 0xd0444e416984a2 0x72e00a856e82eb 0x1fca105c513013a 0x1dc210ac76904ca)) (q (w 0x19c3ae42658626 0x21dc0d640678e4a 0x13345eb41ad846a 0xa0410a85330552) (w 0x6b42ec85db10ca 0x1db404e801503ea 0xfb415f83f10c2e 0x1da20d6c015013a))) (q (q (w 0x1db415f81ad00ce 0xfc41f6809d002a 0x82c010817b030a 0xc6128803080cf) (w 0x6b600a81ff08cd 0x6b60d681e70401 0x14c432a884505ed 0xf0420e879f1646)) (q (w 0x128c00882df0176 0x15400a82bf137e 0xfc0d6819702f2 0x19c16a803105aa) (w 0xfc1f6809d03ea 0x2ed4010820b07e2 0x1f2a033c09d002a 0xa044bb40bb802a)))) (q (q (q (w 0x1c7405d41799772 0x19c59885188177 0x32c05d41978042 0x2c8c04b82bf0f62) (w 0x94c3b087330042 0x540cb82510eea 0x1fba010c09d00ce 0x15b41e540bb828a)) (q (w 0x86a0cbc85d113a 0xe0c0da41ad9156 0x142c15b847b02ca 0x13b453488e30afe) (w 0x79e292812a836b 0x7fe2a3844113b1 0xd6c34f8a7b0979 0x24277862c842b))) (q (q (w 0x281c361878c851f 0xbde3f6828e85ab 0x846108820f14f9 0x1dc20f8c1f10c99) (w 0x1cb2189c4610552 0x1eac3d18781158e 0xd0614e8ac6866b 0x108c1a9c3e706c5)) (q (w 0xd6e3ca872b0eda 0x1ce204dc09b01b9 0x1b4402436382a6 0x1b63af87c10ee6) (w 0x1eda1c2c5970f49 0x2ca1d8c7c1089e 0x41a059c24b0156 0x4406e400f801e)))))) (q (q (q (q (q (w 0x41e008810681bb 0x29f2008c011017d 0x35453e4095812a 0x2de05b8a7c817f) (w 0x12f206acb010421 0x21fc3ed43b989da 0xde61f383788797 0x552112c5210449)) (q (w 0x8b41134155802a 0x10d6009844a844f 0x9f2220c3e70c71 0x21c4000427d87c6) (w 0x110e2a58a428003 0x2a3a0acc3ab02b1 0x152c0f7444b8c2e 0x44610c811083df))) (q (q (w 0xeba233c02b0e01 0xab413b40e981d2 0x9de2be85790b42 0x2a72156c5c702f9) (w 0xaac4ae447788be 0x1336184836a88f7 0x2261f788470111 0x1a8a07fc0ff0f1d)) (q (w 0x137e3c682d5002a 0xfbc39489430f05 0xad444844fd87c2 0x14ce3c182b5928e) (w 0x63c14845618e52 0x286c18e418f83fe 0xc0c54f8343093e 0x5d41d5835f0422)))) (q (q (q (w 0x543c78787013a 0x107c5ce87850efe 0x1daa2bfc41d0756 0x1d0457280d30a66) (w 0x15fc3c0877f0e52 0x26e43bf45338a96 0x1e14211878d0ada 0x15fe2bf8781002a)) (q (w 0x15863c780d30ac1 0x14ce2bf85330f1d 0x93c2bfc8750efd 0xd4e1d083528b1b) (w 0x158429980150f0a 0x1d0442383ed0f06 0x1586394858d0ed6 0x3fe15a835301fd))) (q (q (w 0x3fc3b582510afd 0x1ca429980930f06 0x11344a8457f8e82 0xd4c51987830dca) (w 0x29c0b880150f0a 0x1dac225826b054e 0x261c0ed877f15ca 0x1674313858b0172)) (q (w 0x40c32d865f0cc2 0x14cc3c386890d8a 0x1d043ab8729049a 0x15842bf878d1746) (w 0xd7c1f7877e8173 0x146428a856d0f1e 0x20d2081c22d0172 0xc241b5803d0322))))) (q (q (q (q (w 0x40c3c3877f07de 0x3fe07f87828207 0x40e39485330206 0x3fe394853301fd) (w 0x2cc3ab80890efd 0x1e042998787099e 0x1e3407f87290172 0xfc01840b38206)) (q (w 0x3fe06a820f040a 0x1d5a081c20502d1 0x1e042998079040a 0x2664059876b0172) (w 0x146428a83ef0ada 0xe6c1fc877f0e52 0x1d020b4c0b90f02 0x76e059876b04a2))) (q (q (w 0x30c43ab416982d2 0x1e3c0ba82050f06 0x14cc0b48785002a 0x1dfc39480b90f02) (w 0x2ce3c380b30ed6 0xfa41f785d30f05 0x1dfc3948781187a 0x14c432f86270cb6)) (q (w 0x1e3429984df099e 0x543c780b90166 0x76c27e85188173 0x197c31380b90f0a) (w 0x1e3426f84cf0a62 0x2ce3bf85330166 0x41a05cc36505e5 0x3a04cc0990276)))) (q (q (q (w 0x3a2007c0990276 0x23c445a40998156 0x11a423280088277 0x108c4bc83c682d3) (w 0x161c25241db8742 0x90612084a6845b 0x14d209ac46f0269 0x285c1df435f952e)) (q (w 0x12c425589f486cb 0x1cf2225c4230742 0x1e8a232c0b30e42 0x181a255c7310156) (w 0x1cac3ac8273049a 0x13f608e826e89bf 0x2b0c61682f3077d 0x264c0358b7c8a67))) (q (q (w 0x159c15b813480d7 0x108c14242b78aca 0xfb41f78be2850b 0x158643283748a6b) (w 0xe0c26245658c46 0x72449188168707 0x15fe3af87250eaa 0x1ef22c3cb1f0391)) (q (w 0x8145e0458d89ca 0x1e431089fd108a 0x114c20f83e908fe 0x152c0fa848d1682) (w 0x16340e1839b09ca 0x34c3a6458d813a 0x152c3bb82b50f66 0x2294272874c8b43))))))) (q (q (q (q (q (q (w 0x138c2c6848d0b42 0x163627285cf0a96 0x14543d982b5073d 0x27f430d81c310be) (w 0x15bc27287cf11ca 0x13943a6854b0b1a 0x3220e1c54b091a 0x1d0a064c47b1072)) (q (w 0xf41bf439f8112 0x15ac226848088f7 0x2bf4168829b0a0a 0x1206271828102a6) (w 0x1202246c3d912a1 0x197c33086270b16 0x218c12288d10903 0x25441ec847a8a0b))) (q (q (w 0x138c28287610eb2 0x1e4444e87a488f7 0x1204467450589c6 0x218c23d82450ec6) (w 0x11ee0fa83e90a0a 0x233c240c24d0901 0x120446845058ec6 0x16360fa84230a0a)) (q (w 0xfbc184844d07ad 0x188a2d0c75908fe 0x1d840a985a11526 0x7d423d85050b1a) (w 0x2edc36f447b8846 0x108c3dd4505919e 0x5423d87ba8b1b 0x11ee39981c30f96)))) (q (q (q (w 0x11ec12989270f2d 0x81c3b0447b8e96 0x219411285050f0e 0xf9c227847f0c46) (w 0x1ccc23d81530f62 0x7d43e287bb0996 0x70c3e580150b1a 0x28c459887a4844b)) (q (w 0x144c3ff829b0166 0x8943e4856d0e66 0x1d840e187cb09c6 0x1dd42c387b088f7) (w 0x1d8423d820d056e 0x1f243ff829b0ada 0x543dd84e3044a 0x11ee39981c30f96))) (q (q (w 0x145423d82530e95 0x1f2c11287c90ada 0xf4411642258386 0x20043ff850b1142) (w 0x1e7c116c9550ada 0x8940e184e3113a 0x70c2b784fa87a3 0x2e41df447b87a2)) (q (w 0x138c50e889d1242 0x2e3205cc3ed044a 0x128444e80b90822 0x2e611284e3143a) (w 0x277c0c1832504a9 0x2e44158471026a 0x138c50e849f0942 0x89205cc47b044a))))) (q (q (q (q (w 0x9520c1c253073e 0x60c11284e307ea 0x11c61ec87f08823 0x181432d85310f39) (w 0x1e44280860e89f7 0x1044238875909f6 0x89427181f51646 0xf4400a80b90336)) (q (w 0x1e7a05cc18308f6 0x287419241838386 0x104611283d189c6 0x78c3c885b70955) (w 0x13ec30b85f70eb2 0x2c8c0cd821100de 0x10440a081830ada 0x218c50e81f50a2a))) (q (q (w 0x894271889d0172 0x5061c388008173 0x12920f1c4cb12dd 0x1454004823d070e) (w 0x1ffc2b682bb028a 0x22943a1423d9002 0x85a1c3c22509c6 0x51640087ff028a)) (q (w 0x543c983a10f29 0x541ad80b90306 0x5143ce83870306 0x60c05c84e3044a) (w 0x85e227844a8307 0x60e05c81830f25 0x258a1adcbe10ea1 0xe1e3bd86110c1a)))) (q (q (q (w 0x2f1c1c383e70e71 0xe1e05c83b103ea 0x2ee40080bb0ffd 0x60c0e180390ea5) (w 0x2e41c381450823 0x1f021c3c4e3044a 0x8ec1d083f112aa 0x2e40e183870a3a)) (q (w 0x2743eb43878306 0x10443eb444b802a 0x8143b344118386 0xec43d5819b0c06) (w 0x2b943a844718e72 0xe1c208823d08e2 0x8940e184e30896 0x234211ec1830172))) (q (q (w 0x1ddc13287271406 0x132c10b8730870f 0x104617e836d042f 0x197c4a68627000d) (w 0xd4c3de88d10cb6 0x541f380cb02a6 0x112e1f38386800f 0xf9c0a9856508fd)) (q (w 0x1d2422784230e46 0x8f40e18753002a 0x1e125800688f7 0xe1c208844f0e62) (w 0x21d411d897d1356 0x2e40e184e303ea 0x11ec06a8015047a 0x1cd211dc2250306)))))) (q (q (q (q (q (w 0x296c2494217842e 0xfc4265875f0502 0x10744be86df0846 0x138c0fa8217000e) (w 0x8ec1298245002a 0x1e0c1823d08f6 0x1dcc39384230895 0x89400a80d5000e)) (q (w 0x11ec11e81830172 0x239462387ac800f 0x11ec003856f1372 0x60c0e1823d0a5e) (w 0x1d742408504800f 0x543d7842303ea 0x197c31381bc842f 0x85c5f088c11356))) (q (q (w 0x132c0fa872f02a6 0x543d784230f66 0x1c0e181830f72 0x2e400387470172) (w 0x60c0a287b68307 0x70c27180070f72 0x16aa003c0b9044a 0x2e645288c503d6)) (q (w 0xaa45db88931295 0x60e271849e828b 0x2b9c1ed81430a65 0x317419241bd87da) (w 0xc0c03741c3840a 0x85e2b7886e83d7 0xb52112c3130485 0x199a11dcabb0c7a)))) (q (q (q (w 0x8942a9405380a6 0x70c01242258aa2 0x8f6182887c8387 0x8ec3a98297040e) (w 0x70e0e189990336 0x70a14bc2b50e65 0x70e2b7885d042e 0x201c2bd832b0fd1)) (q (w 0x150a10bc48901e2 0x2b4c0ff42d59812 0x114423e41ff85aa 0x275c20c43058722) (w 0x2b943cf43139696 0x128a195c0150ea6 0x61406a821108da 0x543a9802502aa))) (q (q (w 0x39408241858656 0x1d4c4b688e50ade 0x1e3c0c2826b0f5a 0x1d4c01281550c7a) (w 0x26e43cf40e5802a 0x5407284370ade 0x10143848a2e81cb 0x55600a86d4820b)) (q (w 0x1baa025c8650095 0x9144ba4185849a 0x1ba108c519077a 0x2ed43b4432b8686) (w 0x1eb43cf803917be 0x15ba01cc1270ea6 0x1d4c01c85130702 0x1c1a093c7d50073))))) (q (q (q (q (w 0x26dc5fc84590a6a 0x2fe21c0c3e10e3e 0xe1e1f1842b1262 0x17c2208c2ed0775) (w 0xfa404c444b8502 0x1fc381839b083e 0x148c2aa409980fa 0x113c22c831888db)) (q (w 0x189c4568bf888f7 0x167c26585090c82 0x20c02184e309da 0x17c02e80450082) (w 0x120638b808100c2 0x1c1c1a988a50ded 0xc6437788630dd6 0x133c1c344a58e2e))) (q (q (w 0x1c0c37f89270e0e 0x108c28f8481094a 0xe1e18c87170e3e 0x94c379868f0895) (w 0xe1c38b86ef048a 0xe1e18c851f0846 0x1c1c23d83a10881 0x94404c86f710be)) (q (w 0x145437586f3048a 0xe1c38d856d11ca 0x1fc041871f0632 0x1bc204cc6ef0e2e) (w 0x24c41787030b22 0x22fc11987070182 0xb3c2f785b50bb6 0x1bcc37586f70552)))) (q (q (q (w 0x1fc122825304a2 0x1bbc38b808100fa 0x249c37f407d8132 0x1bda18cc7170103) (w 0x2fc417c82a90fbe 0x18ac429858b078e 0x11ec1cc84830c4a 0x1fc04183190e0e)) (q (w 0x1f428c83e10132 0x1bda18cc6ef0e2e 0x1c1c01f82b50172 0x1c5c06988750dd6) (w 0x2e604c854b0dde 0x2e438181850631 0x18cc45140b980fa 0x20e03f808308f6))) (q (q (w 0x149c04180810e0d 0x1bcc10386fb0546 0x1f428c83e10172 0x1bca03ec0990e2e) (w 0x1bac3818bb50c36 0x152c38b86ef07da 0x1c0a040c71b0132 0x167420e842b0422)) (q (w 0x112c14085ef06be 0x1bdc37982a9048e 0x1fc04088af108e 0x1c6c28d86ef0e2e) (w 0x2c6a040c09900fa 0x32c3754083848e 0x1c6c03f82a90106 0x264040870700fa)))))))) (q (q (q (q (q (q (w 0x12c10686fa80ff 0x1c6c2a583810c46 0x1bdc457809900fa 0x1fe38b86ef00fe) (w 0x1f403f8bb50de5 0x2642a586ef0e2e 0x18402080450e32 0x10602e805f0086)) (q (w 0x12aa021c56d1515 0xcd4302860f0736 0x9e43ac8615186a 0x66c30b85f70a42) (w 0xa6c16180b316c2 0x4d45798b131036 0x541168a1d113a 0x1eda022c4ed093e))) (q (q (w 0x1f043bd873906a6 0xf9c35d812880bb 0x1ebc13087730e62 0x25ea02fc50d0a3e) (w 0x50405d406187ce 0x113c030407d893e 0xf9c12586be80ff 0x1edc1d8877b0196)) (q (w 0x17c12587728103 0x1ce202fc0810a3e 0x17e02f87310a3e 0xf8409485610c19) (w 0x1cc41d082f9108e 0xbc41a283c28103 0x1cac1df8303060e 0xe941f089ab013e)))) (q (q (q (w 0x108c040872503b6 0x1cc43938739089e 0x1f400a805f0e5e 0x5ec3f6817f008a) (w 0x229424f82f90942 0xa74059408189da 0xc0c140835f00de 0xf8442387930eba)) (q (w 0x2660a9824b093e 0xa3c15c8ac70165 0x1134589829b0f26 0xd4c04c8565046e) (w 0x1f400a805f0846 0x5ec3f6817f008a 0x229424f82f90942 0x266040824b09da))) (q (q (w 0xca44b884c70771 0x188c43285ff080a 0x108c0a983e708fe 0x26429582650ee2) (w 0x11403e801500be 0x12840bd87ed02fe 0x13b4452849f05f2 0xa6c589405f8102)) (q (w 0x54c0308083089a 0x184103875e80c3 0x9843b98bc90166 0x11400a805f0f5e) (w 0x12840bd87ed02fe 0x13b4452849f05f2 0x81c059405f8102 0x1fc596876700c3))))) (q (q (q (q (w 0xec43bd83a107ce 0x20402f87b70f82 0x5ec24f82f9002a 0x2294250817f008a) (w 0x116276807d0fda 0x17e0b18b65097d 0x206112863d03d1 0x1ad2041c41f0f41)) (q (w 0x5d4364409987ce 0x55437340b98db2 0x1b2457286b88177 0xac47d86b48283) (w 0x5060a086cd0b62 0x5060a082050d79 0x54c12583e701cd 0x2ea014c0290056))) (q (q (w 0xbc1e688d508b2 0xa435a402b8056 0x2e436881410d82 0x26401540298b62) (w 0xa435480b90da2 0x3c1ed40298dc2 0xae15a872a801f 0x1ec2017c2b50e49)) (q (w 0x1044634099852e 0x1042ca40b98052 0x39e020880a8177 0x160a023c041008d) (w 0x10403241418082 0xa426940658052 0x1043f441558082 0xa42ba417f8052)))) (q (q (q (w 0x76e014857c830b 0x7a602080291391 0x1602108c0290af1 0xa4519422d8052) (w 0xa3e014857a84c3 0x8a0f2c02903c9 0x10440340238052 0xa417442978052)) (q (w 0x10451a42e98082 0xa415043078052 0x1045f542a18082 0x10423343198052) (w 0xe0601489bc868b 0x43a1c3c0291029 0x492087c0290082 0x4c2092c0290082))) (q (q (w 0x52a098c0290082 0x10401b414b8052 0x1040148584806f 0xa402082768787) (w 0xa4020821684ef 0x1d741d0875e8053 0x85e13f861e8083 0x96a015c02b0f25)) (q (w 0xf361e483e30552 0x633486050001 0x10240f28425008d 0x543df440b8816) (w 0x11063da8b19089e 0x13c19b8ad70531 0x2b3c0dc8a270782 0x1f320dcc01300e6)))))) (q (q (q (q (q (w 0x21f415f429989ca 0x6e402a8992866f 0x2f4c4bb41b98782 0x11043e980351786) (w 0xd610680150faa 0x6c45b381d1009d 0x6041a18a27159e 0x2f0c4a9418180de)) (q (w 0x3043bc87d30eca 0x83400a8b1d10ae 0x5a420a8177083a 0x6040808073006a) (w 0x5a40bb8ae6806b 0x22540c18b3a82d3 0xfc40ab81470536 0x133c43e86550416))) (q (q (w 0x10e410680dd057e 0x1bc20a8177083a 0x5a400a8039163a 0x1cc0808181006a) (w 0x103447b81b882ef 0x6e60c0806f00ea 0x19c221818d10a9 0x195418a8845031b)) (q (w 0x10741da887d05ca 0xfc415f81b9144e 0x113401c8b1d00ea 0x5401a8169041a) (w 0x604080807302ee 0x2fa20dcc06f0026 0x5401c8b1d031a 0x2c7420e8336831b)))) (q (q (q (w 0x82c18983ba8417 0x6e40c6866710ca 0x5a40bb844d041a 0x4040398015006a) (w 0x4e0c0806f0026 0x27420a820d00a1 0x404009852f086e 0xa62009c2070302)) (q (w 0x50c1cb4035800e 0x1ce15d82bc80a3 0x5a62f488f110ed 0x1dd40bbc42306a5) (w 0x1efa0c0c7330f76 0x6362268453121e 0x15a20dcc03702fd 0x82e0b2800916aa))) (q (q (w 0xbe3aa802f0eb9 0xc60188ae5007d 0xc4205bc0b70779 0x11bc557429980b2) (w 0x13e02784788577 0x68e0d281a30785 0x53e3868a2d029d 0x20120d2c2e500dd)) (q (w 0x181432d82bd899e 0x9141408c348623 0xebc3d7850d124e 0xc46055831114ae) (w 0x19a4242892f0aa5 0x54c12185ef0c4a 0x168c49382510632 0x295c1d787af0a1a))))) (q (q (w 0xc443e080ab0d32 0x85c1304313849a 0x1dcc12182a5090a 0x249c23b825102a6) (w 0x90e12686990b46 0x29bc31b82c70099 0x1372026c24d0156 0x1dcc545856d1332)) (q (w 0x90c3d7815b009a 0x17542c5862313c6 0x182442488030b72 0xeac12683130c02) (w 0xc443e080ab0432 0x26c3e90f2a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7768408018134909147619573228953653),(1,139101912670389),(2,1441184320110108703),(3,16712024175),(4,13825851550),(5,38387896273764454123626518),(6,1139539913106489500),(7,8043753311867665350811),(8,116561320247445),(9,120410818961567),(10,2089179),(11,188421),(12,48382270152709),(15,1531292598688980997),(16,136904902926505),(17,213861655527428),(18,136904634491092),(19,631425893780504974101727059993),(20,16451042332821105475138180444626051076),(21,117661166985271),(22,1121517817478733993),(23,963870387896049716),(24,75264155626140057963143330),(25,1153061707843354811),(26,15704514671),(27,1769956439092584452),(28,17047691390),(29,2162697),(30,1376393),(31,1638537),(32,981902378591215668),(33,1148557009911996585),(34,1148554809949610153),(35,1783467236833591300),(36,15906611389),(37,229256563482677),(38,616560032256702251753059819545),(39,76775017775283808136290474),(40,14966767767),(41,115759259463608908846374994),(45,13691617436),(46,9298140915528339783772),(47,1071985916011389090),(48,16711589946),(50,222656339492894),(51,1121524965579645097),(52,115153652720558836355342361),(53,7969961822626142978197),(54,623987672972426205982186225700),(55,1589435),(56,1396146674501689375),(57,140201558532279),(59,139651869827254),(60,3468402263757861330969),(61,572017629775437850),(62,1148557009912447207),(63,27506272444983853229326361),(64,945861453542462867421828956270),(65,963886874731700310),(66,210015244607575),(67,1564833),(68,1121523315238314165),(69,1387177408398270500),(73,1139547609352544425),(74,106663500800149),(75,1144052860529074389),(76,126458199531575),(77,14362787991),(78,139104932937947),(83,11363757330148387692569),(84,102762089264516544363470873),(86,127008023044279),(87,10182836931263069331474),(88,10182981046451145187346),(89,16711630906),(90,959373384130732181),(91,8117540287062723698850),(92,7017978670445036409790575547867140),(93,1747438439814627332),(94,14228349077),(95,968380584794800279),(99,12987318527507672244276),(100,38387896174683062895108121),(104,10256777031044749778962),(105,1144051208979914921),(106,127007083389097),(108,117111478853819),(109,199020128329802),(110,117660831891607),(111,126446051975189),(113,1121523315238314152),(114,136904030511230),(115,1769956437951479812),(116,1866199586675567090989660689825800),(125,1441278337079492788),(126,77682892826165798889537686),(127,136904701305001),(129,1121523315238166697),(130,31608786500783970503352006836163181080262914228228),(131,981891931754954907),(135,4686035974915774119940),(136,6715177859861155586084),(138,56221692002963822270447698),(144,1711470121371525180),(146,6936801988191619364650387192823812),(147,2080894),(148,103371201177170448334078022),(149,4686022487759143977015),(150,1121526613773295805),(152,1032557449865676730022895460373),(154,140202699579566),(157,1400689308939542583),(158,5152271845870006302106468158898228),(160,1805985234970443780),(162,4686036005155968049205),(165,7139640941021314326004331381465092),(167,28413114464727051888992281),(170,213860246470686),(171,1319068),(172,102767992808159001881255956),(173,119861130461267),(174,9445872496306011209884),(177,12080996517),(178,122609909481630),(179,819750801170038951),(180,572007184213663782),(181,16912810093),(185,209465153249362),(186,136904701567177),(187,562999987039297561),(188,69519949814709887223709749),(190,161631296610338),(191,215509513912350),(192,1035947773277478999),(193,15503769711),(194,1751936541212688388),(195,1638433),(196,572016533485207614),(197,9150625514134081011862),(198,9335169511116166389855),(199,1153060608600088757),(201,32154218088736844192799426168134458004792840249362),(203,77078208519431042157150376),(204,828758000290545800),(205,138553096568925),(209,264946674236744958718098243588),(210,111063963566267),(213,900766658879512629),(214,37783433282875301665611812),(218,77380661353286779440382120),(219,1144052860528812201),(220,23576857662336488708489220),(221,9445872505102641086644),(222,75263565330341245471998134),(223,11807303349947962138669),(224,9408979025202297626811),(225,76776087826054971146018984),(227,1630371791967707210),(228,1540281106178695193),(229,17249042651),(231,9372067506162419269800),(233,4686022485557503238166),(234,16643465271),(235,1153061706232447158),(236,1441184869865873447),(237,1787965338231652356),(238,11807060223746261811254),(241,1711436586065682523),(242,1787979085415464964),(243,4685914399168862502967),(244,69786640229296210093364611846129541124),(245,127007083520187),(247,529894558580180398503828897878),(248,1058472919582687407),(249,860287595661549730),(250,16712024187),(255,1153060608600088763),(256,11879694508),(257,1387141124380106772),(261,1153061706702373022),(264,1769950939722170372),(266,9298230999067840282821),(267,1441185969377550365),(272,8486340043504723419230),(274,115460459517483607888183406),(275,11438125272444625674278),(276,127008022896808),(278,1823994135250616324),(283,12987471649895002865750),(284,572004987136565273),(285,1144052860529049723),(286,56221765798948967241465948),(287,210015244632123),(288,8781690619464139595927),(292,11437945212580626333755),(301,93699573259375107755196438),(304,2988579729715075710980),(306,117659958763574),(309,139650460467263),(315,3501383071744371886189833775923639871424577540),(317,4612172457768370216980),(318,4686022481711225946174),(321,38386863175031533095804960),(322,14020088513048997175341),(323,139650057699387),(327,216060678782980),(328,1153060608600146101),(329,103371644043195082955489362),(330,1040442578087477443),(331,225328059175747842285173432324),(332,138553297944749),(336,3210116307232938467332),(338,1441182670775509024),(342,222104436138018),(343,120960977551509),(344,972890782700191880),(345,11437553313642614874137),(346,69824827285529),(347,1153061708313059515),(349,1148536116775346377),(350,208915598639157),(351,1144052858179993724),(352,139650796044470),(353,1121514519010992287),(362,1153060608600146107),(364,69521130645004341381603383),(366,1135026967226851414),(372,382843905034723349),(377,112163609419970),(378,194072325873719),(379,1058472919515340958),(382,70730204047585356691505239),(386,1585317652476919887),(387,2878034376010418585604),(394,1035945575865450695),(395,1035945575865442498),(396,1896062175924133892),(398,131406606549150),(399,1585318751787130949),(400,64684172600638144565125202),(401,106397278465679639865393177),(402,1589429),(403,633901773417015979155779961012),(405,129207314768059),(409,9445872506202018709708),(410,76170370371003156592574520),(414,900821092356358280),(416,4612095878432830185497),(418,3501389876062725722850045164994092956263792644),(419,115759148657043677223993418),(423,60755865127082347388518564),(424,1585318751787130912),(425,414381199336071193),(426,9187451444438664585364),(427,126034501605920164077453380),(428,1139541563380555949),(429,9298280526568307990652),(431,37783433282876401445699616),(432,136904634441911),(433,16912449569),(434,972894630655197339),(435,1067474072463122637),(437,972895730502516872),(438,3468402264857372975129),(439,337809006997422084),(441,15906250926),(442,25502392411),(443,126941269766614630185648198),(444,1261055728110739476),(445,117659824545844),(446,5192928284427465011902608148193460),(447,9187518998433075110024),(448,51176981723552188949457153397281144836),(449,1071985918897414314),(450,12544821917897786294354),(451,1751948089373245444),(458,14027423944),(459,12215107735),(462,8744747601617900372123),(463,1121523315238150312),(466,4612235508163153403924),(468,3137883),(472,1135026967227105375),(473,27808540860943397254594580),(476,1148547663124029642),(481,264946674236686412472698241028),(485,140751851389017),(486,465557789833001984062773272826359650377750),(488,127008022896751),(489,4685882870672667492414),(490,571993285328813115179822153783),(492,77077802691065819533222057),(494,1035947775424979039),(498,8523296583146639048873),(506,15973802167),(507,117655999266875),(511,2535573579910046760885642238582844),(517,57491585504429490259167491184356704260),(520,990910679573143747),(537,37782990633100968016298044),(538,8671010153372279226526),(544,16644751455),(545,115461713896080620137594974),(546,8485925662854606372917),(547,112161730027669),(555,14094294359295969312862),(557,981884780566716470),(561,4686036004055114489926),(562,1121498573877608575),(565,139651399278683),(566,1720444883825311806),(568,76170370380024656142762071),(569,139652943790294),(570,127008559906974),(582,77077802691061421352493225),(585,37783433354932895703539732),(586,11363685296194319745077),(589,1603372184301748292),(590,309521886043763423784488026186),(600,37783433354951589750259786),(601,38388006945221697126178836),(614,1040450275608436872),(618,8670969634721742938274),(621,140201558532283),(623,7379508328000121380923),(637,12581814475335362510940),(638,7010605014608973611157),(642,14020579458187220959285),(645,140754603065503),(647,237502699683922),(651,9445854479708478570680),(661,981902378725433398),(666,1121515618656297053),(668,126458468663379),(669,981901275522916436),(683,1720444884026638395),(687,77380587570806937269780660),(689,12544686789010123300889),(697,1531343733496643669),(699,3416427),(703,65893172594535886141980724),(708,1711437685778645084),(709,3547457),(712,14228717657),(713,1040449724912836771),(715,12544821917895638032466),(716,231455385731154),(717,188574432247890),(718,3449141),(721,9335174015815238623358),(723,2285845),(730,3449113),(732,3547417),(733,3186971),(734,3219739),(736,120960977592474),(738,77380587561799738015039668),(740,16644915299),(742,12080062519),(744,3481963),(746,3547445),(747,16644497575),(749,3449143),(750,140203773485214),(751,3547447),(752,3383611),(753,3416379),(755,563009331009085466),(756,210015244476471),(761,3383643),(762,3514715),(765,945879890288338208386951086135),(766,227057339220050),(767,3416411),(769,3468402264857574285337),(770,3449173),(773,127242910916704578211946521),(776,229256362475602),(779,12215287865),(781,68725181423641),(782,1441244243896524853),(787,3514721),(788,12080971833),(791,3449189),(795,11437373172956055117849),(798,136903896236219),(799,846815063408023933836258328631),(804,210015244607550),(818,118761551593629),(826,572025879401291831),(827,1441184320042999840),(832,169336870731781),(837,1144045709810909342),(838,11585118262331840045082),(841,1071983718196175017),(845,16644751449),(847,9298230999067840258243),(855,12617996332616766644249),(856,1540300897388240918),(857,12986931216839870775321),(859,12215189561),(867,1720444882952609847),(877,210015244501051),(882,1585318752055590937),(884,115459278781717465495486488),(886,12215083159),(894,1441196415140692000),(898,1058468521871622306),(902,12765570287405265018909),(903,136904634474711),(904,1630370142700265546),(906,1720475121737252923),(1004,4686035995257142181913),(1006,37782879880568485488246852),(1007,127006882062505),(1008,1040449724912951465),(1009,69826169618494),(1010,1071986469458452675),(1013,1071985918628880554),(1014,129208119845033),(1016,1121523315708190921),(1018,208915598884917),(1019,1720444884026351671),(1022,139104127639708),(1023,1148557009912447166),(1024,1148557009912447198),(1028,1062978719374139562),(1031,1139541013624758459),(1038,140754468577483),(1042,1630370142700265514),(1044,14130485216627453763609),(1045,1121518367436087446),(1046,11363757331797856657444),(1048,116554340130821),(1049,968391031363518614),(1050,127008023060646),(1051,38387896273748509057277990),(1053,1040449725718405270),(1054,169328549208069),(1055,1062978719441445059),(1056,14130777950603501297690),(1058,3383679),(1059,136903694655657),(1060,3416405),(1062,227807566732857313112457912340),(1065,3449175),(1067,986406529182982294),(1068,1030031402612367554613659238455),(1070,140754200223945),(1071,140754200223957),(1072,136903694672053),(1073,136903627808952),(1074,3416445),(1077,208915598639163),(1078,567647814995631894392016481083748604067844),(1079,140754199961781),(1080,1531272257656758277),(1082,136903493492920),(1083,1396185707231764518),(1085,2892117),(1086,208915598884956),(1089,1121514519010910377),(1090,1720444884831944759),(1091,3416373),(1093,4612181473216847904810),(1094,12987070829528099782688),(1096,1720444884831887415),(1102,130857387614409),(1103,1153061707843354831),(1105,1720444884831887422),(1106,130857387352233),(1108,136901345747033),(1111,136903694672041),(1112,153937533927429),(1114,1720444882482847799),(1119,1396185709312139289),(1127,1711436586065559605),(1130,1540281106246066198),(1133,1720444882751512638),(1136,12544200349672563974212),(1137,1153061708111864030),(1138,140754199945385),(1142,1396148323836420118),(1147,128656686538949),(1149,1261054628464893974),(1150,1153058406019793064),(1153,963886874127425559),(1154,6937099128260968175037560423899221),(1155,93701122929993593387991102),(1157,140754200346805),(1163,4686022485557570363430),(1168,1121517267924459668),(1170,1585318752055631897),(1171,136903627710648),(1173,12618144953603694714902),(1179,4686036005156035477596),(1180,1724930340504141856),(1184,1062978718233239739),(1189,1720444884026744894),(1192,1040453574143418569),(1194,140204713124056),(1196,106398090095398386175434784),(1197,139103053717676),(1200,15906717853),(1203,999917878962102453),(1208,208915598770267),(1209,128657088421972),(1215,12618144953603694714950),(1217,77077544364569200577241246),(1219,1441185969645985817),(1220,122609439637699),(1224,819754096617234486),(1225,107214464581781),(1226,11806479189566885912624),(1228,139652608213087),(1229,119861129764959),(1232,981902380738797652),(1236,4685914399168258334775),(1237,14363033689),(1238,1441220604195168281),(1239,1270046982970499095),(1240,11806753976772442693684),(1244,140754200207561),(1245,10256777031044749778965),(1248,11437553315291949621270),(1250,38387896170165717896175641),(1251,117661972889689),(1253,9371986440819572383945),(1259,128657827389637),(1260,1153060608599883932),(1264,92364815654935),(1266,12617996333166656921622),(1268,963886880704323638),(1270,1720475121737195579),(1274,4612235516962132426834),(1276,1396148323769294870),(1277,1040453574143320214),(1280,12617996333166656446483),(1286,11806488197316097802265),(1287,11806479191216354689049),(1288,7896161328935352320062),(1290,990909029164490907),(1291,12080865429),(1294,130857387614403),(1296,1441185969578876953),(1297,1441221703706779673),(1299,120960977551519),(1301,9187469458837173862555),(1302,2892123),(1303,12617996333166656921670),(1304,382840057146810393),(1307,990910129817329860),(1308,2892097),(1311,36875853474464186835288132),(1315,572025879401316411),(1316,990910129817362633),(1318,1396146674501804054),(1319,572025879535648827),(1320,231455385600035),(1326,990912328102273181),(1328,1531273906789720089),(1329,1040440378661453992),(1331,1585336893661945933),(1337,1387139475112747028),(1338,1148544913002389679),(1340,1720444884026613847),(1343,995399983804268701),(1344,1585318751787196445),(1345,1396149973036736550),(1346,936859236700815528),(1347,136901614280841),(1349,140754199961769),(1350,15503769639),(1352,572011034853433406),(1356,11437553315291882373142),(1357,1387177408465379348),(1359,1058467972988494019),(1360,968380583385489559),(1361,208915598770235),(1362,25502392379),(1376,1040440377788924066),(1379,4612095880082298961945),(1381,1139541563380416668),(1382,4686036004053235204121),(1383,121510733455532),(1387,139101912670395),(1389,208915733127260),(1391,1148544913472151727),(1394,1121513418693992617),(1395,1121518367436087494),(1397,9408915964910835785879),(1398,229256563884123),(1404,1071983719337189542),(1414,9408879927317589729454),(1416,1071983719337238694),(1418,102766738411480520912969796),(1425,16913350765),(1427,1441278337079476286),(1429,102265185853589),(1430,28413003779759010004525081),(1431,129758144225455),(1436,1071985917353828522),(1440,15704342561),(1441,11585104751532957933594),(1442,94909827262545555213484058),(1458,130304208838818),(1459,1062978718233223341),(1466,16644735065),(1467,122608030015637),(1477,129758144315567),(1478,106663500767381),(1480,954863182198333499),(1482,846821716927331460628863402039),(1483,103371644043146704041164855),(1485,126456320483391),(1489,102266662002749),(1495,113811936993429),(1498,1144052860528795817),(1499,208915598762037),(1505,139654621216831),(1506,14094366414690984083550),(1507,138554169589859),(1520,1121513418693976233),(1524,14094348400292474601566),(1530,1071985918628880557),(1533,117661166985311),(1534,1396149973036736534),(1537,1878070870179201083),(1538,126456052408487),(1541,130306356609221),(1544,13020651695),(1552,102766516906484827102527542),(1561,1724948484660756565),(1564,138554371711148),(1565,98967321255991),(1573,1441261844136173627),(1577,100059786469400),(1580,38387896170165717829066777),(1584,116560447045689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475851 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a626780690b11 0x1ebc45480391332 0x1d7c3ca884707de 0x5cc43e4243809a) (w 0x56c02281f50f7a 0x211c12183ab07de 0x1eec026875f0f2a 0x1ebc15a877282e7)) (q (w 0xe43ca83ef040a 0x94c47285190ada 0x1343af81730f82 0x2114448404d8e62) (w 0x90e5f0879482e7 0x192163c04d0f46 0x9842e586e506e2 0xa9c0b781a9014e))) (q (q (w 0x121c44581c7135a 0x1ef4003877300da 0x1140fd81fd15ca 0x15bc4c382d10f2a) (w 0x1a64140824d02a6 0x167439884cf0a5e 0x189c32e85d10cb6 0xaf4330858b0cbe)) (q (w 0x1e8c163875f0f76 0x8340594065809a 0x11fc31088450db6 0xf9c15a81530ee6) (w 0x1ebc01c89990e62 0x1943e080930ada 0x1e52032c04d0f46 0x1e8c032806d9372)))) (q (q (q (w 0x7d4282404d809a 0xe42ce80450cb6 0x1dcc122810f1536 0x1eec34c88af0a32) (w 0xfb449087c1013e 0x196026841d0126 0x2ea018c20f0061 0x5c40b78599070e)) (q (w 0x10c408884870cb6 0x1ef42678505085e 0x15b402287c103ea 0x13434c82b50072) (w 0xc403287af0ee6 0x1d7a032c2190f76 0x1cc403680650486 0x1940cd804c80cb))) (q (q (w 0x1d7c0138772809b 0x3542d188e50f5e 0x1943d1854b0ada 0x1343ca87310f76) (w 0x11e41c58b10804f 0xdac1eb81430322 0xfbc493830907b6 0x1e8c3b982390f5e)) (q (w 0x1e5439887bb00ca 0x1e5406a80270072 0x5fa013c7490f76 0x25840ae404d89d2) (w 0x4c17b40658a8a 0xc24234847480db 0xcac52e410f92a2 0x2662088c437001a))))) (q (q (q (q (w 0x5401341438066 0x57622c844f0072 0x5743d841a98f66 0x11344cc8033038f) (w 0x144c1f88bfa841f 0x83c00a863d0072 0x914566872e841f 0x133c00a80390a2a)) (q (w 0x8e60ae820f0166 0x71c11c88e31331 0x10ca11cc44d0352 0x9e424385e70806) (w 0x8b611682ac8487 0x227c039824304c9 0x2cc267844d0ad2 0x8e42548007041e))) (q (q (w 0x1d1a156c015004e 0x133c52742bd82ba 0x12a4003820f0166 0x71a107c0390472) (w 0x1662107c20f055a 0x2a8c2f3865b0802 0x83c29781ca8473 0x2b7c06a83e48397)) (q (w 0x121c1ff420f84a2 0x72c003802707f6 0x19742e887110352 0xdec26582810a0a) (w 0x6a400380270a3e 0xab60e58999008a 0x14bc591824300c1 0x1140d48007004e)))) (q (q (q (w 0x72c4cc820f04ca 0xaf40e382ad089a 0x1dec152815480c3 0xec2c582510b1e) (w 0x11540748609124e 0x2ac53083b108a2 0x1eac1f4839b00f2 0x93400a80270336)) (q (w 0x541a980268077 0x21bc301876681d3 0x1edc39c80e90ef6 0x21740cd87ab0762) (w 0x3a63ce80151372 0x1dec0aac0d50ea1 0x127c0bd82f900fe 0x1d9c00a80270942))) (q (q (w 0x5543ce407f8f3a 0x18345e3861082ab 0x7d40aa877b0392 0x9c3db83a10e72) (w 0x13b403f4155802a 0x1fe39c87b702aa 0xdfc2ae86930079 0x5561848ae7161a)) (q (w 0x1fc0aa803b032d 0xd8c39c879d0ece 0x11c402e403b81d2 0x2243db80150336) (w 0xec1ad879d0076 0x7b40b3403b8f3a 0xee01d87c880bb 0xafa03fc13b1381)))))) (q (q (q (q (q (w 0x1d4401d856f1516 0x3fe07f802481d3 0x2ec06280230b31 0x19a409883ae8047) (w 0x4c630688531092 0x18f407f81c308c9 0x4ee2b7885c81ff 0xee3ce803b01d2)) (q (w 0xa0a074c11902ad 0x23942b6803908d6 0x107c2c88a310eb2 0xa74563803b02a6) (w 0x1b1a0abc24b0756 0x1cba0b3c4531272 0x186c4c8865502e6 0x8ec01c842b119e))) (q (q (w 0x5ce10c852f0756 0x1c943aa82f51249 0x14bc5da819788a6 0x6a601380390856) (w 0x30ca034c42b00d1 0x72e3b886c7099e 0xe6403480530dd1 0x1844d5842b0396)) (q (w 0x9431e80b302ea 0xeac11d80390352 0x14bc09d40538a5e 0xdba029c05302e6) (w 0x12cc528801b014a 0x196c258813d08c6 0x56c1f18375099e 0x70c31e8747004e)))) (q (q (q (w 0x8ec2158061047a 0x14c01c852f0756 0x21f2029c52f0276 0x1a629783ab0476) (w 0x296215866710ca 0x29401c85e90ed9 0x3d42de817e814b 0x18f462580b281eb)) (q (w 0x9c03486610b16 0x14c1d5842b014a 0x23c08680f280a7 0x9c2b1872a80d3) (w 0x249c0818796814b 0x21f209ec05304a2 0xeac11d81738856 0x73c05241758a5e))) (q (q (w 0x5d432d86050276 0x8141d5852f027a 0x81402940a580a6 0x4f629781b68277) (w 0x43404780850325 0x101c11b831f05ae 0x189c0ac8b15080a 0x197c30288450be6)) (q (w 0x95c56d865b0caa 0x3fc232802702b6 0x15bc28983cb07e6 0x4ec09e852f0476) (w 0xe402980a500c2 0x2ba029c3ab0856 0x101c4928a81011e 0x18142f98627075e))))) (q (q (q (q (w 0xe6c32d86550cbe 0x196c3028596814b 0x54013839b06ea 0x1c3c057c86100a6) (w 0x9c28f817281ff 0x1cca09dc053002a 0x189c23f82370c16 0xf8409d865b0cbe)) (q (w 0x10ac07f8061015e 0xbe406a8a84815f 0x214c3058a2f0e56 0xe6c30283ad05ce) (w 0x196c0578015004e 0x11f41c7847f00a6 0xeac4d58061046e 0x3fe215865f0c4e))) (q (q (w 0x3fc00a8375004d 0x9041ef40ff80a6 0xf7a039c073061e 0x15aa056caeb015a) (w 0x3fc039c0ad00e6 0x4d2056c053015e 0x3fc056813b94ea 0x1332056c0af00a6)) (q (w 0x2be01e874307de 0xc241eb855d07b1 0x1caa07fc85d07de 0x1db410380b302ae) (w 0x3fc0568015004e 0x15ca09ec053015e 0x4f4215852f09f6 0x133c00a80270a3e)))) (q (q (q (w 0x2be02980af01fe 0x249439282e90115 0x189c1d783ad1842 0x196c32f86050b3a) (w 0x147c1cd842b10fa 0x1840568015004e 0x14c1d580af1356 0x6140d08140827b)) (q (w 0xbf42d285a9104a 0xc7c16b80a5011e 0xeb420382371502 0x17cc313801f075e) (w 0x195432f86050ba2 0x21f4258865b0cba 0x133c09e8219000e 0x9c28f839b0856))) (q (q (w 0x26ac03080ad002a 0x14c02283ab015e 0x189c4928722803f 0x147c215887d0cbe) (w 0x1840298015004e 0x1d8400fc01f015e 0x10ac26789f4814b 0x54013851f0736)) (q (w 0x12440d640af80a6 0x1dd41408247015e 0x7c052851f0856 0x14c00a8027015a) (w 0x2be1a08722814b 0x241209ec01f0e95 0x26ac23e8237071e 0x3745c641418756))))))) (q (q (q (q (q (q (w 0x2f607480bd028e 0xe6c1d589ab0525 0x10ac43e865b10a6 0x14c00a80270a3e) (w 0x14e056801f00c2 0x14c1f788470279 0x7e00f8797014a 0x17c25e83730339)) (q (w 0x236046823280a7 0x792052c4f50269 0x16640f440ad9062 0x123c13b40e98a52) (w 0x3c4198832f0b32 0x17cc203840501de 0x4f632d86550bc2 0x1c1416f81f10011))) (q (q (w 0x55e1a18a9f0782 0x55413286b30ee1 0x197c31387751372 0x108c00f876f06ea) (w 0x1c9c0a980150ee6 0x249431e845a82b3 0x17bc312844d03ba 0xfbc184831907ae)) (q (w 0x1dbc3ba87270d0a 0x5ce069876d0432 0x5cc3aa80890ed9 0x1db20b9c54b0eea) (w 0x1dd40b9877d01fe 0x26e40ac856e82e7 0x1db400f876f0a5e 0x44429f883e82b3)))) (q (q (q (w 0xa843b54111886e 0x1a14301845b0c7a 0x5cc3b882650e4e 0x9d401141758ede) (w 0x2a044ac8307059a 0x189c2c586b106a2 0x19a4336866f10a6 0x1df429389ed0192)) (q (w 0x81c2b6876b04d6 0x27a40ba875511ca 0xf9c13286850ede 0x1dec0a981730ee2) (w 0x3162011c72702b2 0x1df43b5826b0a4e 0x1b6036809c8193 0x15dc4bf836f0e21))) (q (q (w 0x199c062885314a2 0x1c5e2800b0cd2 0xf9c13286850eee 0x1b43b985250a56) (w 0x1dc45f087550192 0x1df43ba872702e6 0x1db401189b90ada 0x128a036c1590ef6)) (q (w 0x1d40f582b10322 0x1d54064806d05ee 0x26e45f083f10ada 0x1dec3b6802310ea) (w 0x5cc3b8877502b2 0x55a011c73f0e4e 0x95443a406d855e 0x326276849e818b))))) (q (q (q (q (w 0x4460ff811100dd 0x16a0abc83f00dd 0xeec1de82f1016a 0x21142aa8906816b) (w 0x56632d86550bb6 0x3d2013c0270f7d 0x784099808f021a 0x178c10e82591686)) (q (w 0x9cc2f785ed0b3a 0x2de20880b6811f 0xd1205ac4110169 0x6c44ad40f58912) (w 0x4ce2a4810d897e 0x4360ff853d0219 0x2d20b9c27f0439 0x2cc3c540b592b6))) (q (q (w 0x6164c983c082eb 0x7600d801d0445 0x5360a682ab0595 0x6461cd841f0889) (w 0x38a0c9c76108a6 0xb9c0a040e38206 0x1814429862711c2 0x26ac53c86690cda)) (q (w 0x64a0a0c41f0756 0x1e9401c8027040e 0xbe40c141938c7a 0x21144bf85510343) (w 0x1494312862110a6 0x1f6276807c8353 0x5060a0841f046d 0x6de33486050709)))) (q (q (q (w 0x2ea0e5c01f0e89 0x42c4d7834d0b76 0x2c458847f08fa 0x101c31386690b6a) (w 0x29e433685f5080a 0x2e22983a10a4a 0x2ee5678bf51821 0x4c00a809702c9)) (q (w 0x1a2c05d84150222 0x541068077058a 0x177434540978026 0x42e1f683548177) (w 0x2a088c56d03fd 0xbc2718237050a 0x189c26384bf0846 0x15540ac866d12e2))) (q (q (w 0x95c1f080610c2e 0x83401c803b0a3e 0x59628f83a482b3 0x104230834711b5) (w 0x9c28f81650eba 0xefc20e809f0652 0x136c01c81590776 0x83401182e1067e)) (q (w 0x81c04b80270536 0x56601d806f04ce 0xe41128aed0ccd 0x138c05d84c70572) (w 0x147c0ac84c50986 0x25c013820d0076 0x30c397415984ce 0x71402381db019a)))))) (q (q (q (q (q (w 0x108410e8a73043e 0x185c3408233005e 0x30e0848123013e 0xeec1d083e1046d) (w 0x42619482e1080a 0xaa005c00b046d 0x138c00583e1016a 0x87c0e28109098a)) (q (w 0x185c061802f043a 0x3402a8123013e 0x1674169802304ae 0x199c2ff86690bb6) (w 0x14942aa866d0c4e 0x2e0888039041a 0x1041238a8d02d1 0x13fc19482e3080a))) (q (q (w 0x14f459784bf0986 0x17fc043800b083a 0x1dc29285550cce 0x7fc08889990072) (w 0xa6c106802302b2 0x97c1038097004e 0xefa005c06f04ce 0xb84171866500d6)) (q (w 0xfb416180bb098a 0x83403782670016 0x2ce2005c213040e 0x361de83c107e2) (w 0xf02005c2690015 0x1bc565869f0892 0x1ae005800d14fe 0x1ac1b4835d0981)))) (q (q (q (w 0x285c27e400d801a 0x2c103806f1326 0x1fac037400d801a 0x9b42e0400d801a) (w 0x6c40098acf0012 0x166c1e4406b8366 0x5e43b040778742 0x15ac185803907ba)) (q (w 0xec34f8989034a 0x81c005806b041a 0x3425c84c700de 0x14440ca874a810f) (w 0xc2c01f83bb180a 0xe5204bc2ff05be 0x25c172838d05da 0x135c100847300be))) (q (q (w 0x21c3ff81ff021a 0x1ac0d981b1041a 0x1bc103800b0426 0x1d2a043c00d0972) (w 0xef4288805314c6 0x26c01f81470232 0x1ffc0ff810d08e6 0x2c109806b041a)) (q (w 0x21c004826d040e 0xbbc02d82ed0366 0x3425c81b105ca 0x189c446405380de) (w 0x2ee2398146812f 0xb9417680530429 0x14e00684b900de 0x30e00681b11871))))) (q (q (q (q (w 0xf044c9805709c1 0x3410381b10186 0x30e037805305be 0xf0408c809b028d) (w 0x1ffc08687fd08e6 0x2402982df0186 0x1ac0d9820d010e 0x34136806f0016)) (q (w 0x21e0c0874680a7 0x1444100819d093e 0xec01f820d0ace 0x46c08c83c08187) (w 0x4cc0618473028e 0x2433283f10136 0xb8c19f805f00b6 0x14c25e87e50672))) (q (q (w 0x1ac0d981b1041a 0x1bc103800b0426 0x14e006826d04c6 0x1f9419c866500b5) (w 0xda41b3405f897a 0x42616f81bc8187 0x16c332810d85da 0x14c1f6805f0186)) (q (w 0x83400681b100de 0x15453f839c801b 0xf5c207829880a7 0x28ac1b283ed05be) (w 0x9bc029805b0ffa 0x12dc096820700de 0xfb4006800b0186 0x2024171800e80a7)))) (q (q (q (w 0x6c4137806f16ce 0x1bc4048448801f 0x3c14581b100b2 0x16600583ed00a6) (w 0x17e03782e116cd 0x14c1f680590776 0x166103899280a7 0x1bc029805b0216)) (q (w 0x199402b810c80a7 0x834029806f07da 0x14c10680dc80a7 0x177407e851280af) (w 0x2427787968187 0x30c06ec473028e 0xbb408d80570187 0x2e2c0298665077a))) (q (q (w 0x3403784c300d6 0xe2400440578016 0xed408d81a5028e 0x110c04b866c81fb) (w 0x1524091803b0292 0xe4239899901fa 0x9c1318b8b09c6 0x26c1f084c300d6)) (q (w 0x834005800d00ae 0x674043409780a6 0x4e42b482010a22 0xb940b183b50246) (w 0x1774279803b062a 0xfc04b81110772 0x1ac131805707e2 0x14c10684c31716)))))))) (q (q (q (q (q (q (q (w 0x2c006806f040e 0x29fc1e0405780aa 0x1bc02b82e10976 0x2ea02bc00b001a) (w 0xfc418a800909da 0x14c0d286650712 0x30a043c00b001a 0x12ec04382ed076e)) (q (w 0x9bc0ab809b0366 0x15c08e811f0232 0x340378053041a 0x6c413740578016) (w 0x2022043c54112b6 0x15c02c406b80d6 0x24e42a8405980de 0x13b401c80dd0292))) (q (q (w 0x2e2c0d28389062a 0x10741da84490672 0x26c00684e30016 0x147c0298061041a) (w 0xf8403580270076 0x17c02d409787e2 0x21c0ff405f85de 0x17c1df83c1012e)) (q (w 0x2c037805700b2 0xf0408e899280af 0x16417784e080b3 0x9bc0e88049101e) (w 0x1bc1038057096e 0xe2024c00d0016 0x8c07b85dd0056 0x340248053041a)))) (q (q (q (w 0xfc288833c80af 0xe4422844280b3 0x4fc4b885690caa 0x17e01d8027020e) (w 0x17c009831d09a9 0x2c106806100b2 0x84c029800d09c6 0xef2009c03b0092)) (q (w 0x16c0e680131326 0xbb45b280570ffa 0x131c103821305de 0xf0408989928027) (w 0x4e10380490026 0x184224893701c9 0xda43fe803b083a 0x2c263801314fe))) (q (q (w 0x9b4029800d09c6 0xea42a840138092 0xe44cc85250812 0x138c20e84490222) (w 0x6140138053001a 0xca4035820701d6 0x4c26182e10672 0x2852006c04904da)) (q (w 0x130c170800d14fe 0x124005826d0026 0x83404c80228017 0x2e005806e801b) (w 0x48a009c39707bd 0x2fa2008c1370022 0x9c01c8525036e 0xf4a024c99902b6))))) (q (q (q (q (w 0xc0c4e387930552 0x124011849f05f2 0xe12029c039004e 0x1e9430280270736) (w 0x9c2928be90cd2 0x15e013803908a6 0x18f41068053143a 0x12202cc56d040e)) (q (w 0xe2c1c484ef0026 0x44137405f80ea 0x124278800901ee 0x12dc29e880f0ffa) (w 0x81c2b6806f00be 0x46106800b0c7a 0xc343f88c0b05c9 0x13c008805700d7))) (q (q (w 0x81c25a84b700be 0x18f42b6820d101e 0x1bc02c806f0016 0x2c0c940118016) (w 0x1740f9826e80af 0xadc57c805680b3 0xb43fe811700b2 0x203c005801105aa)) (q (w 0x15e037820d0426 0x131413387ff00a5 0x81c31e84a705c6 0xb43fe811700b2) (w 0x203c005801105aa 0x15c037820d0426 0x99c1c184da80a7 0x14c02485671002)))) (q (q (q (w 0x81c31e820d00ae 0x136a024c0110016 0x2804436405389e6 0x101c30b82370032) (w 0x214c313873d0bfe 0xf2c33486670cda 0x8340ad89990ab6 0xb4c016841d040e)) (q (w 0x149414d84e300de 0x12dc13780530072 0x4416a8117101e 0x18f401380490ffa) (w 0x13c03540578016 0x1bc005863d09fe 0x4a027c4b7096a 0x13c03a838b0712))) (q (q (w 0x9bc0fb805300ae 0x203c1068049096e 0x1ff400882d5022e 0x4e25083168023) (w 0x15a2024c2d90f49 0x13e400856d00a6 0x2c31e844d1332 0x166103873c80af)) (q (w 0x16fc034817301e5 0x24409782db03b6 0x16742ff8407080a 0x19a4333801702c2) (w 0x22140e981e7122e 0xe402ec525048e 0x9c106802304ae 0x15c005863d02b6)))))) (q (q (q (q (q (w 0x2074199405980b2 0x1642b680490772 0x2c31e820d0046 0x16602b8011040e) (w 0x95c02e81970eb5 0x56c013820d0046 0xb542b680390c7a 0x2c1038059005a)) (q (w 0x107c481405980ae 0x19a442985db079a 0x56c01c8525110a 0x15b401380830046) (w 0x15c02c841d05aa 0x81c005863d041a 0x39c2d689ba80af 0x6fc414821d029a))) (q (q (w 0x1a443ad825b048e 0x16741548425083e 0x19bc2c586690bb6 0x138c1318aca80b3) (w 0x149415480590aa6 0x2b5c2b6834b0072 0x152416a8271051a 0x9c1068023083a)) (q (w 0x44103800b0c7a 0x2b0202cc057078a 0x114c013405f861a 0x49a034c00b0c7a) (w 0x13e2268069009e 0xadc02980a50ad1 0xce44a040538ada 0x1a6008806f15ae)))) (q (q (q (w 0x1d84013853900b9 0xe4106802304ae 0x1bc02f863d040e 0x13c0348549005a) (w 0x83402c82130022 0x46005805700a6 0x219446782070eb5 0xe429d88850cce)) (q (w 0x9c28f820d0046 0x7c005863d0336 0x1d12027c0110076 0xa9c1af4053808a) (w 0x169c068405780e2 0x85c04689870162 0x1663ad824704b6 0x7c02780530f49))) (q (q (w 0x2e00580110076 0x56c3d080610c7d 0x1e4432d80ff10a6 0x211c1f08bb503c6) (w 0x9c0fa820d0046 0x14bc00587a70c7a 0x56c2fe40118e8a 0x7d4243879101fe)) (q (w 0x49c00587a70c7a 0x1c5db81450caa 0x1d6c3a2800b0f4e 0x4610680230022) (w 0x7d4481848700ed 0x268400587a7004e 0x1e842b683cb0c7a 0x8c008803b0382))))) (q (q (q (q (w 0x2b40234011841a 0x20940f3832d02be 0x85c4b984870312 0x16742bb858b037e) (w 0x5a433486670cde 0xe4154853b0bd2 0x1c3ad82470022 0x8c34887a7040e)) (q (w 0x9c00581f5041a 0x17439240118c7a 0x95c20f8453124a 0x19b431380270736) (w 0x83401182a90aa6 0x81c00581f5000e 0x11e01c80110c7a 0x15b4103820d11f9))) (q (q (w 0x11c008801f0076 0x175424c821a809f 0x1c94243850f147e 0xe6c190836d05fa) (w 0x8340118027083e 0x81c31e800b03ea 0x14542a3824504e2 0xcc226804f005a)) (q (w 0x11c0e0856d0796 0x46008801f0076 0xde2016c44d0285 0x5f42e182110142) (w 0x293411a82d302c2 0x184c2dc85df00de 0x1cac06581c900ee 0x2c04e802703ea)))) (q (q (q (w 0x1d6410680230032 0x144c1f0802d0f26 0x24c10686171372 0x66005809d0022) (w 0x214c2cc84871729 0xacc0ef83c2805b 0x36c15481bf042e 0x20f43d9872f104a)) (q (w 0x166424387348067 0xcc023c3a10392 0x15dc429859d004e 0x21dc337858b0cce) (w 0x89433485db005e 0x2c003809d03ea 0x8c30b856d0072 0x440498019041a))) (q (q (w 0xce42980468033 0x1cbc11b80e104f5 0x133c01384230066 0x11e2ed82350067) (w 0x1d74392842306d9 0x185c02380270082 0x197c313865b00c2 0xec01384cf12e2)) (q (w 0x2c0fa820d0046 0x15c0b882608083 0xa0404580a703b2 0x18416e872f0dca) (w 0x10432f86270bb6 0x185c41e86610b16 0x133c4b8865b0b3a 0x8c00c803b004e))))))) (q (q (q (q (q (q (w 0x11e00581f5041a 0x128c17c8033079d 0x214c03080470742 0x5ec32f86270cb6) (w 0x9c26789710082 0x6401d800b03ea 0x1c92019c20d0046 0x214c019875d0392)) (q (w 0x9c26789710cb6 0x83401180190076 0x11fa019c00b00ce 0x4241794041830e) (w 0x11e1f6810b077e 0x1d64023809f1535 0x133c4b8865b0b3a 0x185c00a802702aa))) (q (q (w 0x217c00c803b041a 0x4200cc0110066 0x81c019801901a6 0x83406287430033) (w 0x4600882070032 0x15b400cc9b90e85 0x1e5c22985a28067 0x9c00887610322)) (q (w 0x7c01d82070c7a 0x14e00887a4809f 0x11c06c804f809e 0xa04249809f077e) (w 0x133c1f681f5048e 0x24c01d820d0046 0x13a005c00b009e 0x2c00887611106)))) (q (q (q (w 0x2c008874a8017 0x11e0c0803a8017 0x36008800b0019 0x8344dc856d008d) (w 0x54008800b0f62 0x443cb800d024e 0x1d82023c053001b 0x2c00881c70322)) (q (w 0x81c006863d004e 0x362af800b808e 0x1454107855d1149 0x1adc476401184a2) (w 0x177c00580b30046 0x81401388d50c26 0x15b40f1803a808f 0x1c3cc8a79024e))) (q (q (w 0x19a402388e517c2 0x2354306885310ca 0x2c05980270a5a 0x11e5f0872a800f) (w 0x132c211813d0a6d 0x1c8a027c52d04f2 0x1c01180cb008e 0xe845964007840a)) (q (w 0xf9c4238722808f 0xe2003c00707c2 0x2cc296815d047a 0xec21182050016) (w 0x1adc0574053804e 0x9c01d8053008a 0x8c003800b0166 0x2f843914053840a))))) (q (q (q (q (w 0x22d433488530392 0x814011800b0166 0x15b401c802b004e 0x1c1e28053031e) (w 0x62003c2050046 0x54010809d0ade 0xd0c513806c8033 0x15bc4dc802a8043)) (q (w 0x8c1928021086e 0xf1400c82050412 0x1c00a80390016 0x8c4f0807e800f) (w 0x2cc1228253049e 0x3d200cc0390016 0x299c54089a9019a 0x924438839913ca))) (q (q (w 0x57400580b30046 0x26ac00a803907f2 0x176c30283c5000e 0x199c2f1866910a6) (w 0x145a010c66d0c4e 0xf145da81c30ade 0x1c52015c0070032 0x2c05982050042)) (q (w 0x8600a803902ba 0x14e23f841f0f21 0x1c1f988470e85 0x255400c405d878a) (w 0x6841e340198a32 0xf1409881a90282 0x7a202fc41f02ba 0xb433c873518a6)))) (q (q (q (w 0x1940118271008e 0x49c2b6807d10de 0x14b40ad815d00be 0x1c4d5800b0166) (w 0x84013841f078a 0x26a42ff8104805b 0x8c00b80cd0cce 0x814098892b08ae)) (q (w 0x14540c1856d0072 0x107c0168a870636 0x9c296815b02ba 0x26ac00580b30042) (w 0x1c02e8019078a 0x2cb41028022802f 0x2c05980170e5a 0x26ac010815b02ba))) (q (q (w 0x92200bc3c5000e 0x176c01587450022 0x66c00f886b0cb6 0x1c01080170076) (w 0x1e00580b3078a 0x8c00a8341004d 0x26e4122824f0ade 0x2cc3d0872f10ea)) (q (w 0xec00f80070016 0x1f6439640118112 0x15bc289885f0a6a 0x7c00580b30072) (w 0x2e4419a40178076 0xec00f800b0166 0x2c05780b28033 0x9c01d86b70046)))))) (q (q (q (q (q (w 0x5e35b8017002a 0x318400a8ac7004d 0x218c2b7872d1722 0x81400b825311ca) (w 0xec00f800b0166 0x4600380110f26 0x5e0038be10f25 0x6e2010c0070f25)) (q (w 0xd441528a0d0722 0x189c2c582b30906 0x19a4336866f0bb6 0xae1258153110a) (w 0x54c15281b91419 0xc0c009402d8496 0x2042fd817b09c6 0x17ac2ed8845044e))) (q (q (w 0xe400580b30bde 0xa3c24d40138046 0x1894051822b0c5e 0x82424283b3017a) (w 0xe4c21482eb09a2 0x2834016817f04e2 0xbdc03a8013054a 0x266c22e845f013a)) (q (w 0x54c125802b089a 0x81439780230582 0xe400b87a10042 0x2394423856d07c2) (w 0x2cc1fb869504a6 0x4e00380110016 0x5e25781a30959 0x1e00380130e8d)))) (q (q (q (w 0x1c0088093073d 0x8611480068027 0x1134013841f0081 0x2a6406083df10ae) (w 0x20dc2ed862718c2 0xc3421a86690cda 0xc943fb852702f6 0x8c13580390332)) (q (w 0x94c08180450fda 0x164400580b30042 0x1c044803f0026 0x54c20f872c8043) (w 0x19b431380530082 0x8c01c87f708a6 0x2cc47281030ada 0x22400985910016))) (q (q (w 0x8404e8027000e 0x1c04487430022 0x102c21084088023 0x1c1e880108027) (w 0x1d2a008c797000f 0x860088be1000e 0x259c18080511065 0x18423f402b864a)) (q (w 0x189c39681531356 0x2c059886b0cbe 0x7c630402d803e 0x2e5a00cc03b0032) (w 0x15b401c89990262 0xe6c49388e51356 0x91463086b7083e 0x81400c8023004e))))) (q (q (q (q (w 0x1c01080250022 0xebc06f89c08023 0x155433486050bb6 0xe4135845302ce) (w 0x2cc011852d0ada 0x242c1cd841f0016 0x9c00882050032 0x460038021004a)) (q (w 0x1c00883e90e65 0x1e00380210f4a 0x52a008c015004d 0x18740b883e7053e) (w 0x18a40d68723107a 0x197c313865b0b3a 0x2cc43586610b16 0x1cf4003800b1746))) (q (q (w 0xe842f9870d000e 0x108c43587470caa 0x26e42b6803b00c2 0x54013852d0e86) (w 0xa1a010c00b0166 0xfe00580b3000e 0xa5c00940218042 0x1ccc5cd8c588027)) (q (w 0x2c05985270f62 0xc600380308083 0x860108ae50f2e 0x11e29382a31389) (w 0x94013841f018d 0x19b417c86270fbe 0xa8c36d828704fa 0x2c05980390a4e)))) (q (q (q (w 0xdec3ae80210eb6 0x2a2c39e4051800e 0x7c01d80510ada 0x14601080070eb6) (w 0x56c0ae80790e45 0x9cc426405387f2 0x18a4029872f0156 0x2cc02880071516)) (q (w 0x26ac1fc815b0016 0xc1400040538042 0x6a42aa83d31522 0xe44cc83210546) (w 0x14400380530ada 0x56c00580b30a5a 0xb401d89ab07f2 0x3543a240018042))) (q (q (w 0x60108001005b 0x84000841f0059 0x5406a803e8003 0x1e4a000c001004e) (w 0x54013841f09be 0x1c00580b3007e 0x401083f3115e 0xb40008790805b)) (q (w 0x10c01d40018042 0x1e94000874b003e 0xe2010c0210002 0x402880210082) (w 0xf41bf87428003 0x1d2a010c0010062 0x17b4025803b0126 0x1d8400580b3164e))))))))) (q (q (q (q (q (q (q (w 0xe40108b9b000e 0x260a010c0010016 0xc3406b80bf15be 0xd8409d8ae71056) (w 0x1d12010c0010042 0x401087a50206 0x40c07187428043 0x54093402d8002)) (q (w 0xb43cb4031804e 0x2c2b6837c807b 0x7c01d8001000e 0x841d5802d004a) (w 0xf41f788af050e 0x1c00580b30002 0x9c22982208003 0x1c0008039004a))) (q (q (w 0x9ac1ea40218016 0x8c01c86170a4e 0x4003800b0166 0x2cc14380d30042) (w 0x20ca010c0070016 0x3040fc83bf069e 0x27e44ca809f02f6 0x8740b6829d1506)) (q (w 0x21d412289b1105a 0xfbc00080230166 0x162c32d85db0b3a 0x5401381210cc2) (w 0x168c003803b1746 0x9600580210a96 0x91c10e805700b1 0x162c0128b910eb6)))) (q (q (q (w 0x196c330859d0bb6 0x7c5d184230242 0x401185a30076 0x14b42a583c5000e) (w 0x2cc0108015004e 0x255401d401f8016 0x7c01083ef0396 0x1d2c0aa89b8804b)) (q (w 0x7e00f8021004a 0xbcc07882d30701 0x178408583bf0d1a 0x195400d809f0b3a) (w 0x108c09083a50cb6 0x85c0938015004e 0x12c2f68859141e 0x7c049803b0a42))) (q (q (w 0x9cc14e83ed0756 0x8c123800b0166 0x6e00f87430002 0x6c003801f0eb1) (w 0x2c2b685c48037 0x6400a801b000e 0x6c0008015008a 0x86047823e8033)) (q (w 0x6413581ab0f21 0x2cc000801f0036 0x1c00f87590016 0x6400f87428033) (w 0x12200cc01f0f2e 0x1c0e387a5083e 0x9c00c80010046 0x6d4193401b802a))))) (q (q (q (q (w 0x1c005856d001a 0xfc00a80190002 0xfa006c1cb0076 0xea006c00d0036) (w 0x342f6804b0066 0x3a2006c00b0166 0x6ec3a6841d090e 0x2c059856d036a)) (q (w 0x19f400382bd0e96 0x643a383a10002 0xa200dc015004e 0x4542f3849d0916) (w 0x6c01d816b0846 0x19f40fe81fb0742 0x141648747057a 0x9c2968273001a))) (q (q (w 0x540118c3b053a 0x6400580b30002 0xfc003873d000e 0x1c00c802e801b) (w 0x542bf401b8002 0x2cc14e801b024e 0x1d7400080230016 0x173200dc0070032)) (q (w 0x7e0008023000e 0x2cc29685270061 0x7c00d40258016 0x33c4d581248037) (w 0x19a4429807f019a 0x162c123827303b2 0x300a00fc8b50cde 0xeac1c083a30912)))) (q (q (q (w 0x19bc2c58217003e 0x6402388b50cce 0x8740468877003a 0x86c0b7829d0bb6) (w 0x2c05982730b3a 0x6c0008023048e 0x2c01281ee803f 0x6400f8001000e)) (q (w 0x261c41480208053 0xa4229845d0e5e 0xa7400c8025003e 0x91c00580b304e6) (w 0x7e00d80010046 0x19a451188a30e5d 0x64012801f0bde 0x6c00580b3053a))) (q (q (w 0x1cba00fc0010046 0x17bc07d40218032 0xa600580070002 0x4c18382fb06ed) (w 0xf0c0d382610842 0x1145a086790172 0xe8428584e30052 0x75c010820b02ba)) (q (w 0x7ec090803b0ada 0x85c33b82c903fa 0x196c12c8a21000a 0x942f285ef0c32) (w 0x91c139829d001a 0x5401380230036 0x2cc000801f024e 0x128a002c0190016)))))) (q (q (q (q (q (w 0x25541f0812905f2 0x214c39a804f0076 0x574139859d003a 0x5401383a10c6e) (w 0x142ed823102f6 0x8c14e801b048e 0x11400580b30002 0x1ccc00f8127001a)) (q (w 0x142ed829d0c6e 0x8c00d800b0166 0x26e43c940058002 0x17b4025803b0ada) (w 0xa743978a11130e 0x49c00d82730046 0x2c0598001003e 0x600280070032))) (q (q (w 0x146c09340058fa6 0x1f4a003c015000a 0x400380270a3e 0x2e000874e800f) (w 0x1de2006c0010f8d 0x1a6a009c00103aa 0x45ba40158002 0x6e1d089f48033)) (q (w 0x1d9200ec0010e6d 0x43d4401f8002 0x8e00087b48043 0x1de2012c0010f35) (w 0x43e640298002 0xbe0008570805b 0x175a018c0010d49 0x45a240338002)))) (q (q (q (w 0xee0008bc28073 0x62a01ec0010b91 0x40c6403f8002 0x600084408083) (w 0x9a021c41b004d 0x10fc5244045882e 0x12608789ca808f 0x1fd200bc529002d)) (q (w 0x9a025c52f000e 0xd0c013404f8676 0x14e234802680a3 0x9a02bc43b004d) (w 0x4040134059886e 0x17e07c802680bb 0x9a030c43d004d 0x104c0134065882a))) (q (q (w 0x9e20c802680cf 0xaa034c3f90691 0x21ec492402b87d6 0x1b6264802c80d7) (w 0x97401b80ef02fd 0x2104236403784b2 0x164013804101d6 0x23dc5d780648083)) (q (w 0x2ddc013407193ae 0x10b4054407580ce 0x1f6518801c80f3 0x7401f80c111f5) (w 0x2b5c2a4403f8756 0x1ae03583ac80ff 0x2062028a2d08fd 0x2b2a033c41d00cd))))) (q (q (q (q (w 0x6c011408389c6 0x12f4027805a8037 0x136275804c80b7 0x254458684f907b1) (w 0x2261028012810f 0x5d40a880170081 0x9c414482cb029a 0x1b92020c2a90062)) (q (w 0x114c00e81530dfa 0x1042a3841d00b2 0x152c01e8089005e 0x189c3f1832900da) (w 0x15dc337858b0cda 0xa415486490cce 0x2da020c035005a 0x22601283eb0412))) (q (q (w 0xe84596820702e9 0x2240118001002a 0x2260088029003a 0x92045c041024e) (w 0xae1a980230056 0x49c0088029003a 0x106045841d0082 0x1040c78089005d)) (q (w 0x22420e802a8113 0xbc0088029003a 0xae1028041031e 0x10603a80710775) (w 0x9e01389d700c9 0x9a020c0410779 0xbc0ff4027942e 0x1d6126801c80e3)))) (q (q (q (w 0x9e51b80270779 0x7415a820d0051 0x16401340898046 0x32013c3eb0056) (w 0xa40e980c11076 0x114c0168523003e 0x2240158027041a 0x9e0938071004a)) (q (w 0x149c01189c50039 0x9c0ba82730546 0x20a038c02b003e 0x111c02f807b035e) (w 0x1940758b2b012a 0xfac1de8041008e 0x10602c8a3705da 0x19a42ce82030039))) (q (q (w 0x27c020844d0aaa 0xa8c2938059077a 0xac00f802702ea 0x106012807107d6) (w 0x19bc2c58a230039 0xa8c02084530aaa 0xac00f81750a4e 0x322013c127004e)) (q (w 0x32c00e404183d6 0x8c000802900ee 0xf410680110a52 0x940068041005a) (w 0x69200ac015004e 0x1a403782ed0602 0x10602382bb0022 0x2d402a84d9001d))))))) (q (q (q (q (q (q (w 0x10456b84db0426 0x9402383eb0576 0x1ca007c027002a 0x122411640158276) (w 0x288451c86e48083 0xff414b83810726 0xa7413983a70802 0xeac30880ed01e2)) (q (w 0xa7401c88870062 0x9cc008852d0052 0x9c00f800f02ea 0xd5a023c5e30056) (w 0x131421083930652 0x125424b84ed052e 0x67c023803d0912 0xa414e803904b2))) (q (q (w 0x178c008852d0062 0x221c10d816f02e2 0x7c007817504e6 0x5a013c02b004e) (w 0x9201cc06309ce 0x2c013804781aa 0xa744c3801c804f 0x9c2f682730052)) (q (w 0xac00f800f02ea 0x9e023800a801f 0x11e00584ed1149 0x7c03a8027001d) (w 0x132007c00d0056 0x1ff402d4027851e 0x13c25a807e8057 0x13bc004805d008a)))) (q (q (q (w 0x334020404589e2 0xa45fe8a830256 0x1061cc80310076 0x2a026c03b1295) (w 0xd402680250fc2 0x49c01680850046 0x8c1cc8610809b 0x1212027c5230042)) (q (w 0x141c226845300ce 0x4c01d82cf0646 0x643f0801d02a6 0x12b4194800b009e) (w 0x19bc2bb86270b16 0x9402686670cda 0x1b40078021007a 0x49c0168523006a))) (q (q (w 0xc4ec404d801a 0xe148806100ae 0xd64015806105a9 0x15c56b89d88057) (w 0x15616a804f80c2 0xc2f482050051 0x189c492801c80af 0x107422980570cda)) (q (w 0x8401782910006 0xe0268127001e 0x9cc04785030591 0x15342a7805502ea) (w 0x15e00f84e908a6 0x5d202cc555024d 0x176151805b841a 0x49c442802900b2))))) (q (q (q (q (w 0x149c015817480b3 0x15c02c402b8a4a 0xbc02684e30056 0xfd430b4059824e) (w 0xcc253405f801a 0x9f452882f90082 0x176c00680230732 0x10644e80248067)) (q (w 0x7c00780210066 0xbc026800d0056 0x298400e4033824e 0xcc02e803a80c3) (w 0x17c02b80590cd2 0x49c27184eb0006 0x5d2019c04d005e 0x13401782a300aa))) (q (q (w 0x11202bc12708a6 0x149c0158175009e 0x113422980570aa6 0x134019802f024e) (w 0x155c02d803a8057 0xcc093802b0ab2 0x5d4151807c8057 0xbc02a801f024e)) (q (w 0xc0078021009a 0x7c007802100c2 0xac33486050006 0x1abc00e4003801a) (w 0xbe00780188057 0xa4000836d0039 0x3c010841f0736 0x81401180030022)))) (q (q (q (w 0x15dc03c80168067 0x5ec11785d91092 0x30424f883509c6 0xe6c226845513f6) (w 0x4e00983090022 0x15dc05c8039006d 0x188c19785e30bfe 0x53c492808105d6)) (q (w 0x740a9801300d6 0x14a420f839b0062 0x5d414e8011004a 0x8401982070052) (w 0xb40368003001e 0x13b40204013807a 0x3400180330026 0x182009c02f040a))) (q (q (w 0xaa00bc0111092 0xae01480230002 0x7401f844d1249 0x44010841f0056) (w 0x4301801c8057 0x188c01580150046 0x107c00b85b30c1a 0x4c00f80110042)) (q (w 0xe0068003001e 0x1bb455080510085 0x3e2c989fb05ee 0x3c184805308e9) (w 0x1e0018006801f 0x17f2009c0030009 0x7200ac007007a 0x84002801f0c36)))))) (q (q (q (q (w 0x1c2a840038006 0x5e0038884800b 0x21f2015c0070e21 0x1c11c402f800e) (w 0x1e003801a8067 0x1401484e31149 0x940248001002e 0x2c00681270006)) (q (w 0x4c0258655108a 0x72400e4001803e 0x8c00880470052 0x21c01183a1002a) (w 0x214c0058025001a 0xc1ba865b0caa 0x600080110026 0xc0c1924003840a))) (q (q (w 0x1600084ed093e 0x200ac0870031 0x5dc0094001840e 0x662678012802f) (w 0x196c2ed88bf0039 0x8c0148175154a 0x4c00680d5001e 0x3e01281270002)) (q (w 0x3bc07880270065 0xc452785e7148e 0x6400180290026 0x6e0ba800f024e) (w 0xa200bc0170039 0x6400d820d0cea 0x3e0098127001e 0x3400780050049)))) (q (q (q (w 0x3e01680058016 0x5d40938035149d 0x400c8013000a 0x8a008c0110003) (w 0x123400bc029002e 0x138c00580250006 0x6e0088001001a 0x1c00ec89d0019)) (q (w 0x6c0108427004a 0x4c008803d09c6 0xaa002c0050032 0xb9c14a85d10652) (w 0xbc3ee8aa10cba 0x241cd842707be 0x13dc27c8021026a 0x740438593002a))) (q (w 0x3c00283090016 0x40088013001a 0xc00b4001804a 0x110002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h50 h52 h56 h58 h59 h64 h76 h89 h105 h112 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1216 89)
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u50 Z2648 50) 52) 56)
  have u60 := (R u56 (R u52 (R u50 Z2658 50) 52) 56)
  have u36 := (R u56 (R u52 (R u50 Z2659 50) 52) 56)
  have u20 := (R u56 (R u52 (R u50 Z2660 50) 52) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475851 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1213 u96 96) u120 120),Z2289,Z3707⟩,⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1494 32),(R (R u48 Z2459 48) u64 64),Z3907⟩,⟨Z622,Z1774,(R u56 (R u52 Z2865 52) 56),(R Z3992 u36 36)⟩,⟨Z929,(R u71 Z1997 71),Z3325,Z4079⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z1294 u25 25) u58 58),(R u48 Z2331 48),Z3758⟩,⟨Z424,(R u32 Z1537 32),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3929⟩,⟨(R u70 Z679 70),(R Z1848 u116 116),(R u57 Z3112 57),Z4014⟩,⟨Z1011,(R u57 Z2076 57),Z3385,Z4113⟩⟩,⟨⟨(R u6 Z255 6),Z1365,Z2374,Z3831⟩,⟨Z474,(R Z1582 u96 96),(R Z2750 u125 125),Z3949⟩,⟨(R u71 Z729 71),Z1892,Z3200,(R Z4034 u20 20)⟩,⟨(R u6 Z1071 6),(R (R Z2168 u105 105) u122 122),Z3446,Z4138⟩⟩,⟨⟨(R u7 Z287 7),Z1456,Z2394,Z3879⟩,⟨Z531,(R u65 Z1673 65),(R (R Z2805 u114 114) u120 120),(R Z3973 u60 60)⟩,⟨(R u1 Z808 1),(R u70 Z1944 70),Z3247,(R Z4057 u51 51)⟩,⟨(R u7 Z1126 7),Z2223,Z3589,(R u7 Z1126 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 (R u89 Z1251 89) 121),Z2300,Z3715⟩,⟨(R u71 (R u70 Z344 70) 71),Z1514,(R u57 (R u50 Z2496 50) 57),Z3911⟩,⟨Z633,Z1780,(R (R u56 Z2883 56) u64 64),Z3996⟩,⟨Z939,(R u71 Z2003 71),Z3337,Z4085⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u89 Z1301 89),(R u48 Z2340 48),Z3763⟩,⟨Z434,(R u32 Z1541 32),Z2700,Z3935⟩,⟨(R u7 Z691 7),Z1852,(R u57 Z3122 57),(R Z4018 u76 76)⟩,⟨(R Z1025 u5 5),(R u57 Z2083 57),Z3417,(R Z4120 u60 60)⟩⟩,⟨⟨(R u70 Z271 70),Z1378,(R Z2379 u112 112),Z3840⟩,⟨Z481,(R (R u32 Z1609 32) u64 64),(R u56 (R u50 Z2754 50) 56),(R Z3955 u36 36)⟩,⟨Z739,(R Z1902 u69 69),(R (R Z3209 u122 122) u125 125),(R Z4039 u20 20)⟩,⟨(R u70 Z1093 70),(R Z2193 u59 59),Z3522,(R Z4156 u51 51)⟩⟩,⟨⟨(R u71 Z302 71),(R u89 Z1466 89),Z2421,Z3883⟩,⟨Z553,(R u50 Z1701 50),(R u56 Z2814 56),Z3978⟩,⟨(R u89 (R u65 Z832 65) 89),(R u70 Z1951 70),(R (R Z3260 u123 123) u125 125),Z4062⟩,⟨(R u71 Z1144 71),(R u48 Z2236 48),Z3613,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u89 Z1258 89) 121),Z2311,Z3722⟩,⟨(R u1 Z379 1),Z1526,(R u52 (R u50 Z2545 50) 52),Z3917⟩,⟨(R u6 Z651 6),Z1794,Z3097,(R Z4004 u51 51)⟩,⟨Z985,(R u56 (R u48 Z2019 48) 56),Z3352,(R Z4102 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1344 u25 25) u59 59),(R u48 Z2345 48),Z3801⟩,⟨Z443,Z1547,Z2723,Z3940⟩,⟨(R u7 Z700 7),Z1869,(R (R Z3179 u58 58) u64 64),(R Z4023 u76 76)⟩,⟨Z1039,(R Z2141 u58 58),Z3432,(R Z4126 u51 51)⟩⟩,⟨⟨(R u70 Z275 70),Z1410,(R u48 Z2384 48),Z3866⟩,⟨Z496,(R (R u32 Z1613 32) u64 64),(R u56 (R u50 Z2765 50) 56),Z3959⟩,⟨(R u48 (R u32 Z755 32) 48),(R u6 Z1920 6),(R (R Z3232 u59 59) u64 64),(R Z4046 u20 20)⟩,⟨(R u70 Z1103 70),Z2201,Z3566,Z4161⟩⟩,⟨⟨(R u71 Z310 71),Z1481,Z2427,Z3896⟩,⟨Z599,Z1730,Z2845,(R Z3982 u20 20)⟩,⟨(R u50 Z863 50),(R u7 Z1973 7),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4067⟩,⟨(R u71 Z1152 71),Z2263,Z3619,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1269,(R (R Z2327 u105 105) u125 125),Z3737⟩,⟨(R u65 Z405 65),(R Z1533 u96 96),(R u52 (R u50 Z2557 50) 52),Z3921⟩,⟨(R u70 Z670 70),Z1829,(R (R (R Z3102 u116 116) u122 122) u123 123),(R Z4010 u60 60)⟩,⟨(R Z1001 u116 116),(R u57 Z2067 57),Z3375,(R Z4108 u36 36)⟩⟩,⟨⟨Z141,(R u89 Z1349 89),Z2362,Z3808⟩,⟨Z466,Z1576,Z2736,(R Z3945 u20 20)⟩,⟨(R u71 Z721 71),Z1884,(R Z3183 u58 58),(R Z4030 u76 76)⟩,⟨(R Z1053 u69 69),Z2161,Z3439,Z4131⟩⟩,⟨⟨(R u70 Z279 70),(R Z1450 u25 25),(R u48 Z2388 48),Z3875⟩,⟨(R Z521 u76 76),(R u1 Z1653 1),Z2788,(R Z3967 u51 51)⟩,⟨Z792,(R u70 Z1935 70),(R (R Z3236 u59 59) u64 64),(R Z4051 u36 36)⟩,⟨(R u7 Z1116 7),(R (R Z2219 u105 105) u123 123),Z3574,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1485 32),(R Z2432 u112 112),(R Z3903 u76 76)⟩,⟨Z610,Z1746,Z2850,Z3986⟩,⟨(R Z896 u114 114),(R u71 Z1988 71),Z3319,(R Z4074 u60 60)⟩,⟨Z1163,Z2276,Z3651,Z1163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1214 u96 96) u120 120),Z2291,Z3708⟩,⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1496 32),(R (R u48 Z2460 48) u64 64),Z3908⟩,⟨Z625,Z1775,(R u56 (R u52 Z2866 52) 56),Z3993⟩,⟨Z931,(R u71 Z1999 71),Z3327,Z4080⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1295 u58 58),(R u48 Z2332 48),Z3759⟩,⟨Z425,(R u32 Z1538 32),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3930⟩,⟨Z682,(R Z1849 u116 116),(R u57 Z3116 57),(R (R Z4015 u20 20) u76 76)⟩,⟨Z1013,(R u57 Z2078 57),Z3388,Z4114⟩⟩,⟨⟨(R u6 Z256 6),(R Z1373 u123 123),(R Z2376 u112 112),Z3833⟩,⟨Z477,(R Z1583 u96 96),(R (R Z2751 u113 113) u125 125),Z3950⟩,⟨(R u71 Z730 71),Z1895,(R (R Z3205 u122 122) u125 125),(R (R Z4036 u20 20) u36 36)⟩,⟨(R u6 Z1073 6),(R Z2169 u122 122),Z3500,Z4139⟩⟩,⟨⟨(R u7 Z295 7),(R u89 Z1459 89),Z2401,Z3880⟩,⟨Z550,(R u65 Z1679 65),Z2806,(R Z3974 u60 60)⟩,⟨(R u65 Z824 65),(R u70 Z1946 70),Z3257,Z4058⟩,⟨(R u7 Z1127 7),(R u48 Z2224 48),Z3591,(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 (R u89 Z1252 89) 121),Z2302,Z3716⟩,⟨(R u71 (R u70 Z345 70) 71),Z1516,(R u57 (R u50 Z2497 50) 57),Z3912⟩,⟨(R u6 Z635 6),Z1784,(R u57 Z2923 57),Z3997⟩,⟨Z942,(R u71 Z2004 71),Z3339,(R Z4087 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1321 u122 122),(R u48 Z2341 48),Z3764⟩,⟨Z437,(R u32 Z1544 32),Z2712,Z3936⟩,⟨(R u7 Z694 7),Z1854,(R u57 Z3123 57),(R (R Z4020 u36 36) u76 76)⟩,⟨(R Z1027 u5 5),Z2117,Z3420,Z4121⟩⟩,⟨⟨(R u70 Z272 70),(R u32 Z1381 32),(R Z2381 u112 112),Z3841⟩,⟨Z484,(R (R u32 Z1610 32) u64 64),(R u56 Z2755 56),(R Z3956 u36 36)⟩,⟨(R u48 Z746 48),Z1905,Z3211,(R (R Z4042 u20 20) u51 51)⟩,⟨(R u70 Z1095 70),(R Z2194 u59 59),Z3524,(R Z4157 u51 51)⟩⟩,⟨⟨(R u71 Z303 71),Z1468,Z2422,Z3884⟩,⟨Z580,(R u50 Z1710 50),(R u56 Z2815 56),(R Z3979 u76 76)⟩,⟨(R u89 (R u65 Z835 65) 89),(R u7 Z1962 7),(R (R Z3263 u123 123) u125 125),Z4063⟩,⟨(R u71 Z1146 71),Z2251,Z3614,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u89 Z1260 89) 121),(R (R Z2323 u105 105) u125 125),Z3724⟩,⟨(R u65 Z396 65),(R Z1528 u96 96),(R u50 Z2547 50),Z3918⟩,⟨(R u70 Z664 70),Z1795,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4005⟩,⟨Z994,(R u56 (R u48 Z2025 48) 56),Z3353,(R Z4103 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1345 u25 25) u59 59),Z2354,Z3803⟩,⟨Z446,Z1553,Z2724,Z3942⟩,⟨(R u7 Z701 7),(R Z1875 u5 5),(R (R Z3180 u58 58) u64 64),(R (R Z4026 u51 51) u76 76)⟩,⟨Z1045,(R Z2143 u58 58),Z3433,Z4127⟩⟩,⟨⟨(R u70 Z276 70),Z1416,(R u48 Z2385 48),Z3868⟩,⟨Z513,Z1640,(R u56 Z2767 56),Z3960⟩,⟨(R u48 (R u32 Z758 32) 48),(R u6 Z1923 6),(R (R Z3233 u59 59) u64 64),(R Z4047 u20 20)⟩,⟨Z1105,Z2203,Z3569,(R Z4165 u60 60)⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1482 32),(R Z2429 u112 112),Z3898⟩,⟨(R Z601 u5 5),(R Z1742 u114 114),Z2846,Z3983⟩,⟨Z872,(R u7 Z1974 7),(R (R (R Z3316 u96 96) u112 112) u120 120),Z4068⟩,⟨(R u71 Z1153 71),(R (R Z2271 u76 76) u112 112),Z3620,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1291 u25 25) u58 58),(R (R Z2328 u105 105) u125 125),Z3739⟩,⟨(R u89 (R u65 Z408 65) 89),Z1534,(R (R u50 Z2566 50) u58 58),Z3922⟩,⟨(R u70 Z674 70),Z1834,(R u57 Z3106 57),Z4011⟩,⟨(R Z1002 u116 116),(R u57 Z2070 57),Z3376,(R (R Z4110 u36 36) u60 60)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u89 Z1350 89),Z2363,Z3809⟩,⟨(R Z468 u76 76),Z1578,Z2742,(R Z3946 u20 20)⟩,⟨(R u71 Z723 71),Z1886,(R (R Z3184 u58 58) u64 64),(R Z4031 u76 76)⟩,⟨(R Z1056 u69 69),(R (R Z2164 u105 105) u122 122),Z3441,(R Z4134 u51 51)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1451 u25 25),(R u48 Z2389 48),Z3876⟩,⟨(R Z522 u76 76),(R u1 Z1659 1),(R (R Z2800 u114 114) u120 120),(R Z3968 u51 51)⟩,⟨(R u1 Z795 1),(R u70 Z1938 70),(R Z3237 u59 59),Z4052⟩,⟨(R u7 Z1118 7),(R (R Z2220 u105 105) u123 123),Z3575,(R u7 Z1118 7)⟩⟩,⟨⟨Z315,Z1488,(R Z2433 u112 112),(R Z3904 u76 76)⟩,⟨Z613,Z1757,(R Z2855 u120 120),Z3987⟩,⟨Z898,(R u71 Z1991 71),Z3320,Z4075⟩,⟨(R u56 (R u32 Z1172 32) 56),Z2278,Z3666,(R u56 (R u32 Z1172 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u89 Z1246 89) 121),Z2297,Z3710⟩,⟨(R u71 (R u70 Z342 70) 71),Z1499,(R (R u48 Z2461 48) u64 64),Z3909⟩,⟨(R Z627 u69 69),Z1777,(R u56 Z2869 56),Z3994⟩,⟨Z933,(R u71 Z2000 71),Z3331,Z4081⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u89 Z1296 89),(R u48 Z2333 48),Z3760⟩,⟨Z431,(R u32 Z1539 32),(R (R Z2645 u116 116) u123 123),(R Z3933 u60 60)⟩,⟨Z686,(R Z1850 u116 116),(R u57 Z3117 57),(R Z4016 u76 76)⟩,⟨Z1019,(R u57 Z2080 57),Z3412,(R Z4117 u51 51)⟩⟩,⟨⟨(R u6 Z257 6),Z1375,(R Z2377 u112 112),Z3835⟩,⟨Z478,(R Z1585 u96 96),(R (R Z2752 u113 113) u125 125),Z3951⟩,⟨(R u71 Z732 71),(R Z1900 u69 69),(R (R Z3206 u122 122) u125 125),(R Z4037 u20 20)⟩,⟨(R u6 Z1074 6),Z2170,Z3501,(R Z4153 u51 51)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u89 Z1460 89),Z2419,Z3881⟩,⟨Z551,(R (R Z1687 u105 105) u113 113),(R u56 Z2808 56),Z3976⟩,⟨(R u89 (R u65 Z826 65) 89),(R u70 Z1949 70),(R (R Z3258 u123 123) u125 125),(R Z4060 u60 60)⟩,⟨(R u7 Z1130 7),Z2227,Z3593,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 (R u89 Z1255 89) 121),Z2304,Z3718⟩,⟨(R u1 Z370 1),Z1517,(R u57 Z2505 57),(R Z3915 u36 36)⟩,⟨(R u6 Z638 6),Z1786,(R u57 Z2924 57),Z3998⟩,⟨Z945,Z2005,Z3341,Z4088⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1322,(R u48 Z2342 48),Z3775⟩,⟨Z440,Z1545,Z2721,Z3937⟩,⟨(R u7 Z695 7),Z1860,(R u57 Z3124 57),(R Z4021 u76 76)⟩,⟨Z1032,(R Z2138 u58 58),Z3424,Z4122⟩⟩,⟨⟨(R u70 Z273 70),(R u32 Z1387 32),Z2382,Z3854⟩,⟨Z490,(R (R u32 Z1611 32) u64 64),(R u50 Z2758 50),Z3957⟩,⟨(R u48 (R u32 Z749 32) 48),(R u6 Z1909 6),Z3225,(R Z4043 u20 20)⟩,⟨(R u70 Z1099 70),(R Z2195 u59 59),Z3563,(R Z4159 u60 60)⟩⟩,⟨⟨(R u71 Z308 71),(R u89 Z1471 89),Z2424,Z3885⟩,⟨Z590,Z1721,Z2843,(R Z3980 u76 76)⟩,⟨Z845,(R u7 Z1965 7),Z3291,(R Z4065 u36 36)⟩,⟨(R u71 Z1148 71),Z2252,Z3615,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u89 Z1261 89) 121),(R (R Z2325 u105 105) u125 125),Z3733⟩,⟨(R u65 Z399 65),(R Z1529 u96 96),(R u50 Z2548 50),Z3919⟩,⟨(R u70 Z667 70),Z1797,(R (R (R Z3100 u116 116) u122 122) u123 123),Z4006⟩,⟨Z998,(R (R Z2061 u112 112) u120 120),Z3372,(R Z4104 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1346 u25 25) u59 59),Z2360,Z3805⟩,⟨Z454,Z1573,Z2729,(R Z3943 u76 76)⟩,⟨(R u7 Z704 7),Z1880,(R (R Z3181 u58 58) u64 64),(R Z4027 u76 76)⟩,⟨Z1048,Z2154,Z3434,(R Z4129 u60 60)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1422 u76 76) u96 96),(R u48 Z2386 48),Z3873⟩,⟨Z516,(R u1 Z1644 1),(R u56 Z2768 56),Z3961⟩,⟨(R (R (R Z790 u76 76) u96 96) u112 112),(R u6 Z1925 6),(R (R Z3234 u59 59) u64 64),Z4048⟩,⟨Z1110,Z2214,Z3570,(R Z4166 u60 60)⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1483 32),(R Z2430 u112 112),Z3900⟩,⟨(R Z602 u5 5),(R Z1744 u114 114),Z2847,Z3984⟩,⟨Z882,(R u7 Z1978 7),Z3317,(R Z4071 u51 51)⟩,⟨(R u71 Z1155 71),(R (R Z2272 u76 76) u112 112),Z3623,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z1292 u25 25) u58 58),Z2329,Z3749⟩,⟨(R u89 (R u65 Z411 65) 89),(R u32 Z1535 32),Z2639,(R Z3927 u51 51)⟩,⟨(R u70 Z676 70),(R Z1846 u116 116),(R u57 Z3110 57),Z4012⟩,⟨(R Z1003 u116 116),(R u57 Z2072 57),Z3382,(R Z4111 u36 36)⟩⟩,⟨⟨(R Z188 u76 76),Z1353,Z2365,Z3823⟩,⟨(R Z469 u76 76),Z1579,(R (R Z2747 u113 113) u125 125),Z3947⟩,⟨(R u71 Z726 71),Z1889,Z3198,(R Z4032 u20 20)⟩,⟨Z1057,(R (R Z2166 u105 105) u122 122),Z3443,Z4135⟩⟩,⟨⟨(R u7 Z285 7),(R Z1454 u25 25),(R u48 Z2390 48),Z3877⟩,⟨(R Z524 u76 76),Z1661,(R (R Z2801 u114 114) u120 120),Z3969⟩,⟨(R u1 Z798 1),(R u70 Z1940 70),Z3245,Z4053⟩,⟨(R u7 Z1120 7),(R Z2221 u123 123),Z3578,(R u7 Z1120 7)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1492 32),(R (R u48 Z2456 48) u64 64),(R Z3905 u20 20)⟩,⟨Z616,(R (R Z1769 u36 36) u51 51),(R Z2856 u120 120),Z3988⟩,⟨(R (R Z921 u20 20) u51 51),(R u71 Z1993 71),Z3321,Z4076⟩,⟨(R u56 (R u32 Z1178 32) 56),Z2283,Z3672,(R u56 (R u32 Z1178 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 (R u89 Z1249 89) 121),Z2299,Z3713⟩,⟨(R u71 (R u70 Z343 70) 71),Z1500,(R u57 (R u50 Z2493 50) 57),Z3910⟩,⟨(R Z628 u69 69),Z1778,(R u56 (R u52 Z2878 52) 56),Z3995⟩,⟨Z937,(R u71 Z2002 71),Z3333,(R Z4084 u51 51)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u89 Z1298 89),Z2335,Z3762⟩,⟨Z433,(R u32 Z1540 32),(R (R Z2646 u113 113) u123 123),(R Z3934 u60 60)⟩,⟨(R u7 Z688 7),(R Z1851 u116 116),(R u57 Z3118 57),(R Z4017 u76 76)⟩,⟨Z1022,(R u57 Z2081 57),Z3413,Z4118⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u32 Z1376 32),(R Z2378 u112 112),Z3837⟩,⟨Z480,(R u32 Z1590 32),Z2753,Z3952⟩,⟨Z735,(R Z1901 u69 69),(R (R Z3207 u122 122) u125 125),(R Z4038 u20 20)⟩,⟨(R u70 Z1089 70),(R Z2191 u59 59),Z3505,(R (R Z4155 u51 51) u60 60)⟩⟩,⟨⟨(R u71 Z301 71),(R u89 Z1465 89),Z2420,Z3882⟩,⟨Z552,Z1693,(R u56 Z2810 56),Z3977⟩,⟨(R u65 Z830 65),(R u70 Z1950 70),(R (R Z3259 u123 123) u125 125),Z4061⟩,⟨(R u71 Z1142 71),(R u48 Z2230 48),Z3596,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 (R u89 Z1257 89) 121),Z2306,Z3719⟩,⟨(R u1 Z373 1),Z1525,(R u57 Z2506 57),(R Z3916 u36 36)⟩,⟨(R u6 Z648 6),Z1789,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),(R Z4003 u51 51)⟩,⟨Z950,Z2011,Z3351,Z4089⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1343 u25 25),(R u48 Z2343 48),Z3778⟩,⟨Z442,Z1546,Z2722,Z3938⟩,⟨(R u7 Z697 7),Z1866,Z3158,(R Z4022 u76 76)⟩,⟨Z1037,(R Z2140 u58 58),Z3427,Z4123⟩⟩,⟨⟨(R u70 Z274 70),Z1405,(R u48 Z2383 48),Z3861⟩,⟨Z493,(R (R u32 Z1612 32) u64 64),(R u56 (R u50 Z2764 50) 56),Z3958⟩,⟨(R u48 Z752 48),(R u6 Z1918 6),Z3231,(R (R Z4045 u20 20) u60 60)⟩,⟨(R u70 Z1102 70),(R Z2196 u59 59),Z3564,Z4160⟩⟩,⟨⟨(R u71 Z309 71),(R Z1478 u125 125),Z2425,Z3886⟩,⟨Z596,Z1724,Z2844,(R Z3981 u20 20)⟩,⟨(R u50 Z854 50),(R u7 Z1971 7),(R (R (R Z3314 u96 96) u112 112) u120 120),Z4066⟩,⟨(R u71 Z1150 71),Z2257,Z3616,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨Z35,(R u89 Z1263 89),(R Z2326 u125 125),Z3735⟩,⟨(R u89 (R u65 Z402 65) 89),(R Z1530 u96 96),(R u50 Z2551 50),Z3920⟩,⟨(R u70 Z668 70),Z1798,(R (R Z3101 u122 122) u123 123),(R Z4009 u60 60)⟩,⟨(R Z1000 u116 116),(R (R Z2063 u112 112) u120 120),Z3373,(R (R Z4107 u36 36) u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1348 u25 25) u59 59),Z2361,Z3806⟩,⟨Z457,Z1575,Z2730,(R Z3944 u76 76)⟩,⟨(R u71 Z720 71),Z1883,(R Z3182 u64 64),(R (R Z4029 u60 60) u76 76)⟩,⟨(R Z1051 u69 69),Z2158,Z3437,Z4130⟩⟩,⟨⟨(R u70 Z278 70),Z1428,(R u48 Z2387 48),Z3874⟩,⟨Z519,(R u1 Z1647 1),Z2787,Z3962⟩,⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z1926,(R Z3235 u64 64),Z4049⟩,⟨(R u7 Z1113 7),(R (R Z2217 u105 105) u123 123),Z3572,Z4167⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1484 32),(R Z2431 u112 112),Z3902⟩,⟨Z609,(R Z1745 u114 114),Z2849,Z3985⟩,⟨(R Z895 u114 114),Z1979,Z3318,Z4072⟩,⟨(R u71 Z1156 71),(R (R Z2275 u76 76) u112 112),Z3645,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z1293 u25 25) u58 58),(R u48 Z2330 48),Z3756⟩,⟨Z421,(R u32 Z1536 32),(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z3928 u51 51)⟩,⟨(R u70 Z677 70),Z1847,(R u57 Z3111 57),Z4013⟩,⟨Z1004,(R u57 Z2074 57),Z3384,(R Z4112 u36 36)⟩⟩,⟨⟨(R Z189 u76 76),(R u89 Z1359 89),Z2372,Z3830⟩,⟨(R Z471 u76 76),(R Z1581 u96 96),(R (R Z2748 u113 113) u125 125),Z3948⟩,⟨(R u71 Z727 71),Z1890,Z3199,(R Z4033 u20 20)⟩,⟨(R u6 Z1069 6),(R (R Z2167 u105 105) u122 122),Z3445,(R Z4137 u60 60)⟩⟩,⟨⟨(R u7 Z286 7),(R u89 Z1455 89),(R u48 Z2392 48),Z3878⟩,⟨Z528,(R u65 Z1670 65),(R (R Z2802 u114 114) u120 120),Z3970⟩,⟨(R u1 Z804 1),(R u70 Z1941 70),Z3246,Z4054⟩,⟨(R u7 Z1122 7),(R (R Z2222 u105 105) u123 123),Z3579,(R u7 Z1122 7)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1493 32),(R (R u48 Z2458 48) u64 64),(R Z3906 u20 20)⟩,⟨Z619,Z1773,(R Z2857 u120 120),(R Z3991 u36 36)⟩,⟨Z928,(R u71 Z1994 71),Z3323,(R Z4078 u36 36)⟩,⟨Z1190,Z2287,Z3683,Z1190⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
