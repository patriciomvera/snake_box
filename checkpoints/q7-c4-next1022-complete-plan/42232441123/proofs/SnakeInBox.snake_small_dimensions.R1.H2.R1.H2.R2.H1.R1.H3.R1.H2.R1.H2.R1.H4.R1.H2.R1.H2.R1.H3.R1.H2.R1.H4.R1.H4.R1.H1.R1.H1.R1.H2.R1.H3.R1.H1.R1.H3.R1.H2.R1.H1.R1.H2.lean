import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2268531 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506547) (lf 155653) (lf 155653)) (lf 1400875) (lf 58829979607107) (lf 892965)) (node (node (lf 1302673) (lf 1187847) (lf 1302673) (lf 1302673)) (lf 3691405331) (lf 6107586627) (lf 1144042963649282222)) (node (node (lf 48929945346069) (lf 12214255640) (lf 48929945346069) (lf 48929945346069)) (lf 34638576050203) (lf 66526426865737) (lf 3178761)) (node (node (lf 14966841503) (lf 136352864600136) (lf 14966841503) (lf 14966841503)) (lf 104466222612656) (lf 69825364451407) (lf 3522875))) (node (node (node (lf 873787397950718084) (lf 3506557) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 7315497035) (lf 991273)) (node (node (lf 1450129) (lf 14362001415) (lf 1450129) (lf 1450129)) (lf 11363464596172608782372) (lf 1531272257522516036) (lf 134155586912434)) (node (node (lf 10404368998033204142098) (lf 116559507521576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855786745484361882) (lf 136904298930377) (lf 3227927)) (node (node (lf 11208532131) (lf 138552827412566) (lf 11208532131) (lf 11208532131)) (lf 15235375299) (lf 140202699612367) (lf 3490125))) (node (node (node (lf 1368199) (lf 1187973) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 5436465223) (lf 1941613)) (node (node (lf 1220629) (lf 196625) (lf 1220629) (lf 1220629)) (lf 101717107957927) (lf 47834326425623) (lf 25502392380)) (node (node (lf 4093911069) (lf 15435874356) (lf 4093911069) (lf 4093911069)) (lf 16980091053) (lf 999919527894007962) (lf 3391779)) (node (node (lf 94569275629700) (lf 139653412798566) (lf 94569275629700) (lf 94569275629700)) (lf 47833655337027) (lf 123710025212065) (lf 3473751))) (node (node (node (lf 1417361) (lf 14362386518) (lf 1417361) (lf 1417361)) (lf 26941189365801) (lf 123709085573321) (lf 1925351)) (node (node (lf 47830836387863) (lf 14630469649) (lf 47830836387863) (lf 47830836387863)) (lf 31339638497305) (lf 999917878962077846) (lf 17114579134)) (node (node (lf 4228128799) (lf 109963645616186) (lf 4228128799) (lf 4228128799)) (lf 12819292319) (lf 139103053717661) (lf 3391797)) (node (lf 127005875314855) (lf 7896134315035445444742) (lf 811075) (lf 3457381)))) (node (node (node (node (lf 548871) (lf 3408249) (lf 548871) (lf 548871)) (lf 58827831861283) (lf 120410282221763) (lf 1892455)) (node (node (lf 1433735) (lf 11274616839) (lf 1433735) (lf 1433735)) (lf 12282388643) (lf 14698586323) (lf 15906513073)) (node (node (lf 31338296188949) (lf 14362001432) (lf 31338296188949) (lf 31338296188949)) (lf 11584825526706189451290) (lf 53332287234073) (lf 3244301)) (node (node (lf 53328528777241) (lf 119860995244116) (lf 53328528777241) (lf 53328528777241)) (lf 103366442483872) (lf 123710025195735) (lf 3277119))) (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (lf 90673421238059478307651620) (lf 12249124497688531386436) (lf 1925227)) (node (node (lf 3422724115) (lf 15033171975) (lf 3422724115) (lf 3422724115)) (lf 11363464596172608667668) (lf 1531272257522401300) (lf 138555110105300)) (node (node (lf 120409073885339) (lf 126455112319016) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 1117015867454554312) (lf 3424537)) (node (node (lf 12013854883) (lf 128657491050586) (lf 12013854883) (lf 12013854883)) (lf 5704818755) (lf 9371954918371161194702) (lf 3260753))) (node (node (node (lf 79791760605864921497911300) (lf 11275378728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243499) (lf 6375989319) (lf 68726792478797)) (node (node (lf 29139004497941) (lf 426001) (lf 29139004497941) (lf 29139004497941)) (lf 855785096552530086) (lf 12617996333166656897046) (lf 139104127525053)) (node (node (lf 10537361557) (lf 17046683700) (lf 10537361557) (lf 10537361557)) (lf 34638576148511) (lf 123709890977949) (lf 3260711)) (node (node (lf 30239724216359) (lf 138555109113976) (lf 30239724216359) (lf 30239724216359)) (lf 56630687883331) (lf 123709890961569) (lf 3391835))) (node (node (node (lf 1417373) (lf 15033475168) (lf 1417373) (lf 1417373)) (lf 1450159) (lf 14027432137) (lf 2089191)) (node (node (lf 84022336846697872777953286) (lf 15435874321) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11511308765289750265880) (lf 48934106603593) (lf 3219847)) (node (node (lf 4228112407) (lf 123157785346106) (lf 4228112407) (lf 4228112407)) (lf 105015911309487) (lf 9298167940976408625308) (lf 3522869)) (node (lf 6715398561535624495238) (lf 1646665) (lf 7181459491) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 129207314800843) (lf 127008761233574)) (node (node (lf 1695919) (lf 12214255623) (lf 1695919) (lf 1695919)) (lf 837769598262853778) (lf 14430134467) (lf 679987)) (node (node (lf 84628054252200188107194376) (lf 15704342552) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103916399583387) (lf 119311441764553) (lf 3162383)) (node (node (lf 15100813471) (lf 136353669906516) (lf 15100813471) (lf 15100813471)) (lf 5570650179) (lf 123710025162959) (lf 3342661))) (node (node (node (lf 1351813) (lf 3539327) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 15906480331) (lf 1630362445917470762)) (node (node (lf 3422773267) (lf 15704342535) (lf 3422773267) (lf 3422773267)) (lf 34638307680295) (lf 121510330671253) (lf 16712106200)) (node (node (lf 120409073868947) (lf 139649252048936) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810909) (lf 12765570287405265141786) (lf 3195163)) (node (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 97926090784102505085681668) (lf 9371954918370892693662) (lf 3391829))) (node (node (node (lf 368657) (lf 12214902838) (lf 368657) (lf 368657)) (lf 1450159) (lf 14966972619) (lf 16980484331)) (node (node (lf 83417800140907063963435012) (lf 12482723857) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 855784546461073558) (lf 122610110882003) (lf 139104060407996)) (node (node (lf 12684894365) (lf 117659958689846) (lf 12684894365) (lf 12684894365)) (lf 69823216672815) (lf 139103053766861) (lf 3260715)) (node (lf 88858040197222780681601030) (lf 118210990497987) (lf 8302034753247350751392) (lf 3375457))) (node (node (node (lf 253969) (lf 15704563818) (lf 253969) (lf 253969)) (lf 1450153) (lf 1728595) (lf 2089135)) (node (node (lf 118208171532435) (lf 16643981329) (lf 118208171532435) (lf 118208171532435)) (lf 16711622825) (lf 66526963769431) (lf 3285391)) (node (node (lf 10805829783) (lf 138550948364346) (lf 10805829783) (lf 10805829783)) (lf 140200551866527) (lf 69825498701915) (lf 3506487)) (node (lf 1384489) (lf 7969930299079227113608) (lf 15772442819) (lf 3457387)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (lf 129205167055019) (lf 1053962173398221003) (lf 8121016393)) (node (node (lf 270353) (lf 13422362631) (lf 270353) (lf 270353)) (lf 29140480991253) (lf 1744981) (lf 2007219)) (node (node (lf 50031738724379) (lf 11274715176) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844221098) (lf 136903762043081) (lf 3178773)) (node (node (lf 2617548835) (lf 123159664394326) (lf 2617548835) (lf 2617548835)) (lf 14161584323) (lf 140202833862815) (lf 3195211))) (node (node (node (lf 319495) (lf 1106053) (lf 319495) (lf 319495)) (lf 12684992677) (lf 15906480325) (lf 15772442827)) (node (node (lf 12013723795) (lf 16912449543) (lf 12013723795) (lf 12013723795)) (lf 11437260579666835947558) (lf 9002984002601856041108) (lf 16711876792)) (node (node (lf 2214830107) (lf 14227767348) (lf 2214830107) (lf 2214830107)) (lf 12685107357) (lf 999920078253867210) (lf 3178785)) (node (node (lf 3557105701) (lf 139653010145376) (lf 3557105701) (lf 3557105701)) (lf 918844288368394372) (lf 1585320401457250336) (lf 3539285))) (node (node (node (lf 630813) (lf 13422862408) (lf 630813) (lf 630813)) (lf 12819226791) (lf 1827023) (lf 139104127639725)) (node (node (lf 1237015) (lf 14227767313) (lf 1237015) (lf 1237015)) (lf 66524279136309) (lf 122609976533143) (lf 25636626494)) (node (node (lf 14832607389) (lf 128655075131446) (lf 14832607389) (lf 14832607389)) (lf 12819325103) (lf 123709890928797) (lf 3440943)) (node (lf 96218610196643) (lf 127008023060679) (lf 1013430876934635680) (lf 3514795))) (node (node (node (lf 647175) (lf 16912523388) (lf 647175) (lf 647175)) (lf 3557187619) (lf 5704933395) (lf 17114685647)) (node (node (lf 963857191810515078) (lf 17046683665) (lf 963857191810515078) (lf 963857191810515078)) (lf 34638710399003) (lf 66526426882073) (lf 3482023)) (node (node (lf 12819095707) (lf 119860189937736) (lf 12819095707) (lf 12819095707)) (lf 12685090993) (lf 69825498701903) (lf 3359035)) (node (lf 792726454291169416) (lf 972891882211803272) (lf 811045) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3539315) (lf 286725) (lf 286725)) (lf 32438613270563) (lf 12175256455500821782594) (lf 565285)) (node (node (lf 1433745) (lf 1187975) (lf 1433745) (lf 1433745)) (lf 3959840803) (lf 6107586579) (lf 1941713)) (node (node (lf 31338296188951) (lf 12482723864) (lf 31338296188951) (lf 31338296188951)) (lf 32439015923739) (lf 48933972287513) (lf 3227913)) (node (node (lf 8191210140627843104918) (lf 138551887888456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222612640) (lf 69825364451359) (lf 3178813))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (lf 4094009387) (lf 5436448837) (lf 598057)) (node (node (lf 1712273) (lf 14362402902) (lf 1712273) (lf 1712273)) (lf 11363464596172608782356) (lf 1531272257522515988) (lf 16980582645)) (node (node (lf 102815008792731) (lf 117659019165736) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 1008925627905638600) (lf 3277079)) (node (node (lf 11476967587) (lf 139652339056726) (lf 11476967587) (lf 11476967587)) (lf 8338874188302428700867) (lf 140202699612319) (lf 3178833))) (node (node (node (lf 1630343) (lf 196613) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 6376005711) (lf 8389501035)) (node (node (lf 29138736029715) (lf 1187864) (lf 29138736029715) (lf 29138736029715)) (lf 101717107859607) (lf 52232641372183) (lf 208915598770236)) (node (node (lf 4093878293) (lf 15704342580) (lf 4093878293) (lf 4093878293)) (lf 16980091037) (lf 123709890978005) (lf 3522851)) (node (node (lf 1368103) (lf 136355146301546) (lf 1368103) (lf 1368103)) (lf 47834058006599) (lf 123710025179345) (lf 3490135))) (node (node (node (lf 1679505) (lf 14630469637) (lf 1679505) (lf 1679505)) (lf 1369121227842879504) (lf 14027448521) (lf 2089195)) (node (node (lf 47832447000599) (lf 14630920282) (lf 47832447000599) (lf 47832447000599)) (lf 66524279119913) (lf 999917328870719638) (lf 3162371)) (node (node (lf 6375612447) (lf 116560715481146) (lf 6375612447) (lf 6375612447)) (lf 17114325175) (lf 8265136760400524181660) (lf 3424565)) (node (lf 100617059360931) (lf 8486430125394151096454) (lf 811043) (lf 3408231)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (lf 10994520702001000833058) (lf 129206375243971) (lf 1612345298024710182)) (node (node (lf 1695879) (lf 11275395112) (lf 1695879) (lf 1695879)) (lf 12282388627) (lf 14295916739) (lf 15839396016)) (node (node (lf 84628054252200188107210772) (lf 14630469656) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11584834533905444192282) (lf 66526963769369) (lf 3260685)) (node (node (lf 10625473221738958618640) (lf 123159530176596) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1597507) (lf 123710025195727) (lf 3350935))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (lf 11879686315) (lf 14027432139) (lf 59930565173323)) (node (node (lf 5570207763) (lf 15033491552) (lf 5570207763) (lf 5570207763)) (lf 1499191) (lf 121510599237829) (lf 2039929)) (node (node (lf 102815008776339) (lf 128654135607336) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 1794139) (lf 3490073)) (node (node (lf 15235080355) (lf 136354072559706) (lf 15235080355) (lf 15235080355)) (lf 5167980613) (lf 8265145767599913156766) (lf 3342673))) (node (node (node (lf 756683911430455428) (lf 425989) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228243495) (lf 14966989007) (lf 68726792478765)) (node (node (lf 46731190542357) (lf 1187892) (lf 46731190542357) (lf 46731190542357)) (lf 855785096552530070) (lf 12617969311018801217558) (lf 139104597410012)) (node (node (lf 12684861595) (lf 102266795671606) (lf 12684861595) (lf 12684861595)) (lf 69823216705591) (lf 121510733455565) (lf 3408169)) (node (node (lf 56628540153895) (lf 139654620758136) (lf 56628540153895) (lf 56628540153895)) (lf 56630687948871) (lf 123709890896033) (lf 3440987))) (node (node (node (lf 1679517) (lf 15435874309) (lf 1679517) (lf 1679517)) (lf 11879686313) (lf 15101206733) (lf 1892559)) (node (node (lf 84023517438318590189256710) (lf 15436226662) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12416639145) (lf 66526426882133) (lf 3227907)) (node (node (lf 6375596055) (lf 126456320278586) (lf 6375596055) (lf 6375596055)) (lf 105015911309471) (lf 1826911) (lf 3359031)) (node (lf 8486285992611741450374) (lf 44535120437257) (lf 15772475619) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 129207314768067) (lf 991335)) (node (node (lf 927837191354318982) (lf 12214919222) (lf 927837191354318982) (lf 927837191354318982)) (lf 33538930286643) (lf 14430134419) (lf 203416228479026)) (node (node (lf 1269787) (lf 16643981336) (lf 1269787) (lf 1269787)) (lf 105015911276699) (lf 136903762043093) (lf 3211535)) (node (node (lf 15100813469) (lf 138552693194836) (lf 15100813469) (lf 15100813469)) (lf 6644392003) (lf 140202833862871) (lf 3211591))) (node (node (node (lf 1613957) (lf 57349) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 14027432133) (lf 13355929156955920744490)) (node (node (lf 10134659219) (lf 15704580202) (lf 10134659219) (lf 10134659219)) (lf 34638307680279) (lf 9003002018649834406084) (lf 16712106168)) (node (node (lf 837756402579759250) (lf 12214255668) (lf 837756402579759250) (lf 837756402579759250)) (lf 11658617006051033448476) (lf 122610379350219) (lf 3244315)) (node (node (lf 2751766563) (lf 128657893703776) (lf 2751766563) (lf 2751766563)) (lf 117111478853827) (lf 1843297) (lf 3424597))) (node (node (node (lf 630801) (lf 12482723845) (lf 630801) (lf 630801)) (lf 11745452199) (lf 1695947) (lf 15906726093)) (node (node (lf 83418980732527781374738436) (lf 12483436602) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1515577) (lf 119311441748167) (lf 1139544861982818492)) (node (node (lf 14832378013) (lf 119858981978166) (lf 14832378013) (lf 14832378013)) (lf 69823216672799) (lf 139103053766813) (lf 3309867)) (node (lf 88859811084653856798556166) (lf 127007083520195) (lf 1013431976714764448) (lf 3408225))) (node (node (node (lf 385041) (lf 16643981317) (lf 385041) (lf 385041)) (lf 1466419) (lf 5839167571) (lf 17114685671)) (node (node (lf 118209782145171) (lf 16644186232) (lf 118209782145171) (lf 118209782145171)) (lf 136351858475176) (lf 53332287348761) (lf 3326211)) (node (node (lf 12819112095) (lf 139650460008506) (lf 12819112095) (lf 12819112095)) (lf 9371806279240076607646) (lf 53332690001999) (lf 3522871)) (node (lf 89462576903014139050622984) (lf 936859236700815496) (lf 15772442787) (lf 3539307)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 1679437) (lf 8121016361)) (node (node (lf 663569) (lf 13422878792) (lf 663569) (lf 663569)) (lf 33538930286629) (lf 48933972369477) (lf 1859795)) (node (node (lf 50031738740763) (lf 100066832859176) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844221082) (lf 123709622493385) (lf 3277077)) (node (node (lf 2885984291) (lf 126458199326806) (lf 2885984291) (lf 2885984291)) (lf 15235326147) (lf 122610245099727) (lf 3244363))) (node (node (node (lf 581639) (lf 139269) (lf 581639) (lf 581639)) (lf 15906218149) (lf 15906611405) (lf 15772442795)) (node (node (lf 14161207443) (lf 16912539772) (lf 14161207443) (lf 14161207443)) (lf 11437260579666835947542) (lf 9003002017000365523092) (lf 2072701)) (node (node (lf 1946378261) (lf 14362001460) (lf 1946378261) (lf 1946378261)) (lf 16980091067) (lf 999920078253867162) (lf 3211553)) (node (node (lf 3557138469) (lf 128658296356966) (lf 3557138469) (lf 3557138469)) (lf 954875284410613892) (lf 12986944728738332016672) (lf 3359063))) (node (node (node (lf 630829) (lf 14227767301) (lf 630829) (lf 630829)) (lf 1433767) (lf 1712209) (lf 16980484301)) (node (node (lf 30238247673875) (lf 14228267092) (lf 30238247673875) (lf 30238247673875)) (lf 31339772715033) (lf 999917878962176198) (lf 210015244501054)) (node (node (lf 8117414157133615939732) (lf 136351656640566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819325087) (lf 139103322218701) (lf 3457327)) (node (lf 100616656707747) (lf 118211393151171) (lf 1859683) (lf 3375461))) (node (node (node (lf 647199) (lf 17046683653) (lf 647199) (lf 647199)) (lf 3557187603) (lf 6107619411) (lf 17114685615)) (node (node (lf 963870385950048390) (lf 17046839422) (lf 963870385950048390) (lf 963870385950048390)) (lf 33539064487963) (lf 53332287332425) (lf 3514795)) (node (node (lf 14966579355) (lf 123158724870216) (lf 14966579355) (lf 14966579355)) (lf 12685090977) (lf 69825498701855) (lf 3391803)) (node (lf 828755251310133384) (lf 1663051) (lf 7315677253) (lf 3391859))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (lf 58827831877675) (lf 12175328513094859710530) (lf 7315431461)) (node (node (lf 1695889) (lf 196615) (lf 1695889) (lf 1695889)) (lf 3959840787) (lf 102157552558725185994768402) (lf 1941681)) (node (node (lf 48930482233367) (lf 13422362648) (lf 48930482233367) (lf 48930482233367)) (lf 11584834534455804051498) (lf 66526426865689) (lf 3178765)) (node (node (lf 1318945) (lf 139651399532616) (lf 1318945) (lf 1318945)) (lf 104466222547104) (lf 69825364418639) (lf 3277117))) (node (node (node (lf 73733) (lf 3359103) (lf 73733) (lf 73733)) (lf 4094009381) (lf 7315529805) (lf 8120770601)) (node (node (lf 1543675923) (lf 14630469639) (lf 1543675923) (lf 1543675923)) (lf 11363446580124630417428) (lf 12544182333624451366932) (lf 16712114389)) (node (node (lf 120407194837147) (lf 119858042454056) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504365) (lf 1117015867454570708) (lf 3375385)) (node (node (lf 15235063971) (lf 123159932829786) (lf 15235063971) (lf 15235063971)) (lf 1613893) (lf 140202699579599) (lf 3211601))) (node (node (node (lf 1122313) (lf 1089560) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 5302214727) (lf 7315742797)) (node (node (lf 46730922074131) (lf 11274616849) (lf 46730922074131) (lf 46730922074131)) (lf 100617327796375) (lf 12617996333166656897094) (lf 139104664527069)) (node (node (lf 10478020867438799962132) (lf 16643981364) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1135011022429847708) (lf 123709890977997) (lf 3211559)) (node (node (lf 25841275035683) (lf 138554169589866) (lf 25841275035683) (lf 25841275035683)) (lf 56630687899719) (lf 123710025113761) (lf 3539287))) (node (node (node (lf 1286277) (lf 14630821978) (lf 1286277) (lf 1286277)) (lf 11879702697) (lf 15101206735) (lf 1925327)) (node (node (lf 47832446984211) (lf 15033171985) (lf 47832446984211) (lf 47832446984211)) (lf 66524279119897) (lf 1777753) (lf 3187075)) (node (node (lf 2080595991) (lf 117660227125306) (lf 2080595991) (lf 2080595991)) (lf 17114325167) (lf 9298167940976811278492) (lf 3473717)) (node (lf 127005875298467) (lf 8486466157489772093574) (lf 7181492323) (lf 3424615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609451) (lf 129207314784459) (lf 15504007367)) (node (node (lf 1433759) (lf 425991) (lf 1433759) (lf 1433759)) (lf 12550824099) (lf 14295916691) (lf 811091)) (node (node (lf 84628054252196339615170568) (lf 15033171992) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103916399648939) (lf 66526426767385) (lf 3293453)) (node (node (lf 10625756950164884652048) (lf 126458065109076) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5033730115) (lf 140202833862875) (lf 3547567))) (node (node (node (lf 1122437) (lf 3473791) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 13758980293) (lf 59930564976683)) (node (node (lf 1812127763) (lf 15435874311) (lf 1812127763) (lf 1812127763)) (lf 34638441930775) (lf 119311307415701) (lf 206716306915384)) (node (node (lf 120407194820755) (lf 136350717116456) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860061) (lf 1558297154224275530) (lf 3522841)) (node (node (lf 15235113123) (lf 138553095848026) (lf 15235113123) (lf 15235113123)) (lf 5704851525) (lf 9371954918371161194654) (lf 3342675))) (node (node (node (lf 900799099506311300) (lf 1089588) (lf 900799099506311300) (lf 900799099506311300)) (lf 11142112670088899674150) (lf 1712335) (lf 8389501005)) (node (node (lf 46732801155093) (lf 12214255633) (lf 46732801155093) (lf 46732801155093)) (lf 828762948696850582) (lf 12617996333166656798742) (lf 139104597409980)) (node (node (lf 14832345243) (lf 109963377180726) (lf 14832345243) (lf 14832345243)) (lf 69823216705583) (lf 139103053766869) (lf 3457321)) (node (node (lf 56628540137507) (lf 139654889193596) (lf 56628540137507) (lf 56628540137507)) (lf 98530627489893313900199942) (lf 123709622460577) (lf 3490139))) (node (node (node (lf 1679533) (lf 15436128358) (lf 1679533) (lf 1679533)) (lf 11879686313) (lf 15101206729) (lf 1892527)) (node (node (lf 84023517546408279781031942) (lf 15704342545) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711622839) (lf 48934106603545) (lf 3252619)) (node (node (lf 6375858207) (lf 128655343566906) (lf 6375858207) (lf 6375858207)) (lf 140200551866551) (lf 53332690034775) (lf 3408183)) (node (lf 8486322024707362447494) (lf 119311039013063) (lf 15504007363) (lf 3391851)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 981897982156300482) (lf 843849)) (node (node (lf 1187857) (lf 12482723847) (lf 1187857) (lf 1187857)) (lf 31339638579221) (lf 14698569923) (lf 2007267)) (node (node (lf 32437673631771) (lf 16912449560) (lf 32437673631771) (lf 32437673631771)) (lf 105015911211163) (lf 123709622509769) (lf 3244303)) (node (node (lf 1008894837821505680) (lf 139652204838996) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 13356277955) (lf 123710025162911) (lf 3342663))) (node (node (node (lf 73735) (lf 1105925) (lf 73735) (lf 73735)) (lf 12685025453) (lf 14832771277) (lf 1630361895557480490)) (node (node (lf 10403094675) (lf 16643981319) (lf 10403094675) (lf 10403094675)) (lf 30239992635415) (lf 8117540287063797563540) (lf 136905573990584)) (node (node (lf 981871590655615122) (lf 12482723892) (lf 981871590655615122) (lf 981871590655615122)) (lf 11658900734477227884572) (lf 122610379350171) (lf 3277083)) (node (node (lf 3557072931) (lf 136354475212896) (lf 3557072931) (lf 3557072931)) (lf 117111747289283) (lf 1585320401457315920) (lf 3473749))) (node (node (node (lf 237573) (lf 12483338298) (lf 237573) (lf 237573)) (lf 12819226795) (lf 14966972615) (lf 15906726061)) (node (node (lf 85771907383428) (lf 13422362641) (lf 85771907383428) (lf 85771907383428)) (lf 31339772813353) (lf 119311441748119) (lf 2089087)) (node (node (lf 12684861589) (lf 123157516910646) (lf 12684861589) (lf 12684861589)) (lf 11732412989545260630046) (lf 123709890928845) (lf 3457325)) (node (lf 88859811120682653817520134) (lf 118211393167559) (lf 1013431976714698912) (lf 3440993))) (node (node (node (lf 647185) (lf 16644087928) (lf 647185) (lf 647185)) (lf 3691421747) (lf 6107603027) (lf 15772475599)) (node (node (lf 118209782210711) (lf 16912449553) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 66526426882121) (lf 3416479)) (node (node (lf 14966595743) (lf 116561655005256) (lf 14966595743) (lf 14966595743)) (lf 12819341497) (lf 69825498701911) (lf 3178809)) (node (lf 101716705222793) (lf 972888033719779464) (lf 1053968771877191842) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 5436448843) (lf 6912811049)) (node (node (lf 1187977) (lf 14227767303) (lf 1187977) (lf 1187977)) (lf 31339638464533) (lf 46734814781461) (lf 1859763)) (node (node (lf 50031738707987) (lf 102265856147496) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844155546) (lf 136904298930389) (lf 3162391)) (node (node (lf 2886000675) (lf 128657222615126) (lf 2886000675) (lf 2886000675)) (lf 13624729795) (lf 140202699612375) (lf 3260747))) (node (node (node (lf 1122439) (lf 1187845) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 1695823) (lf 15772246187)) (node (node (lf 12013756563) (lf 17046683655) (lf 12013756563) (lf 12013756563)) (lf 11437233557518980268054) (lf 9003002018649834291348) (lf 25502392428)) (node (node (lf 4093878299) (lf 14630469684) (lf 4093878299) (lf 4093878299)) (lf 139100906021037) (lf 999920078253801626) (lf 3244321)) (node (node (lf 95119098552483) (lf 136354877866086) (lf 95119098552483) (lf 95119098552483)) (lf 954875284611965060) (lf 1585320401054597152) (lf 3408215))) (node (node (node (lf 9887797121271134814212) (lf 14228168788) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1564847) (lf 53331750395977) (lf 16980484269)) (node (node (lf 47830433718291) (lf 14362001425) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136297) (lf 999917878962176150) (lf 210015244501054)) (node (node (lf 1302559) (lf 138550679928886) (lf 1302559) (lf 1302559)) (lf 17114325179) (lf 139103322218653) (lf 3178801)) (node (lf 127004935774371) (lf 127008023044291) (lf 843875) (lf 3391845))) (node (node (node (lf 647215) (lf 17046741118) (lf 647215) (lf 647215)) (lf 3959873587) (lf 5839151171) (lf 17114652879)) (node (node (lf 18143619768341) (lf 11274616856) (lf 18143619768341) (lf 18143619768341)) (lf 33539064422427) (lf 66526963769429) (lf 3547567)) (node (node (lf 12819095703) (lf 126457259802696) (lf 12819095703) (lf 12819095703)) (lf 12685025441) (lf 52232909938767) (lf 3440955)) (node (lf 828759099802173576) (lf 58829979623499) (lf 6644342821) (lf 3424627))))) (node (node (node (node (node (lf 286727) (lf 3375481) (lf 286727) (lf 286727)) (lf 58827831894059) (lf 120410416455883) (lf 1603340847549022244)) (node (node (lf 1302663) (lf 1105944) (lf 1302663) (lf 1302663)) (lf 12550856883) (lf 14430150867) (lf 1712305)) (node (node (lf 48932092846103) (lf 14227767320) (lf 48932092846103) (lf 48932092846103)) (lf 11584834534455804051482) (lf 66526963769417) (lf 3195149)) (node (node (lf 53328528793625) (lf 117661971955796) (lf 53328528793625) (lf 53328528793625)) (lf 104465954111648) (lf 69825364418591) (lf 3309885))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (lf 7315365933) (lf 7315497029) (lf 1621361843396739112)) (node (node (lf 1812111379) (lf 14630838362) (lf 1812111379) (lf 1812111379)) (lf 11363464594523139899412) (lf 1531270608053633044) (lf 16980549845)) (node (node (lf 102814874558611) (lf 123156577386536) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504349) (lf 1117012018962530504) (lf 3408153)) (node (node (lf 11476983971) (lf 126458467762266) (lf 11476983971) (lf 11476983971)) (lf 46734412128323) (lf 140202699579551) (lf 3244369))) (node (node (node (lf 40134926082057) (lf 11274616837) (lf 40134926082057) (lf 40134926082057)) (lf 3154468903) (lf 6375989323) (lf 7315742765)) (node (node (lf 46732801122323) (lf 11275477032) (lf 46732801122323) (lf 46732801122323)) (lf 105015642742935) (lf 103366625961301253300994070) (lf 139104664527037)) (node (node (lf 10805813403) (lf 16912449588) (lf 10805813403) (lf 10805813403)) (lf 1564735) (lf 139103322218715) (lf 3227943)) (node (node (lf 30239321546787) (lf 139653681234026) (lf 30239321546787) (lf 30239321546787)) (lf 47834057990211) (lf 123709890961617) (lf 3359067))) (node (node (node (lf 1679493) (lf 15033171973) (lf 1679493) (lf 1679493)) (lf 11879702697) (lf 123709085556937) (lf 1925295)) (node (node (lf 47832447049751) (lf 15033573472) (lf 47832447049751) (lf 47832447049751)) (lf 66524279021593) (lf 53332287348821) (lf 3195139)) (node (node (lf 4228112411) (lf 119859250413626) (lf 4228112411) (lf 4228112411)) (lf 17114325151) (lf 9298154428528259072156) (lf 3506485)) (node (lf 127005875364007) (lf 8486466157489704943750) (lf 7181459523) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 120410416439491) (lf 15503777959)) (node (node (lf 1695903) (lf 1105972) (lf 1695903) (lf 1695903)) (lf 12550824083) (lf 14698602707) (lf 811059)) (node (node (lf 84628054252200188107210760) (lf 15435874328) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916399648923) (lf 123709622509781) (lf 3326221)) (node (node (lf 10805829789) (lf 128657088397396) (lf 10805829789) (lf 10805829789)) (lf 5033746499) (lf 123710025195679) (lf 3178821))) (node (node (node (lf 1220741) (lf 3506559) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 14832738507) (lf 1630362445917470794)) (node (node (lf 5570224147) (lf 15436144742) (lf 5570224147) (lf 5570224147)) (lf 31339772698647) (lf 134705007206597) (lf 136905641107641)) (node (node (lf 120409073901723) (lf 138549740404776) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810925) (lf 1558297154224275482) (lf 3162395)) (node (node (lf 8338730055520019054755) (lf 139652607492186) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5704884293) (lf 9371954918371161129118) (lf 3375445))) (node (node (node (lf 237585) (lf 12214255621) (lf 237585) (lf 237585)) (lf 11879702695) (lf 13893198023) (lf 8389500973)) (node (node (lf 46732801187861) (lf 12215001142) (lf 46732801187861) (lf 46732801187861)) (lf 855785096552431766) (lf 12617996332616565440534) (lf 139104597278908)) (node (node (lf 10805813397) (lf 116560447045686) (lf 10805813397) (lf 10805813397)) (lf 69823216705567) (lf 121510733455517) (lf 3195179)) (node (lf 56628540203047) (lf 98531217785703672605851654) (lf 1013431976714764496) (lf 3318163))) (node (node (node (lf 918828892453732484) (lf 15704342533) (lf 918828892453732484) (lf 918828892453732484)) (lf 1450157) (lf 8265082710607389065360) (lf 2089167)) (node (node (lf 100615985488019) (lf 15704662122) (lf 100615985488019) (lf 100615985488019)) (lf 136901614297257) (lf 53332287348809) (lf 3260675)) (node (node (lf 10805829787) (lf 136351925076026) (lf 10805829787) (lf 10805829787)) (lf 140200551866543) (lf 53332690034767) (lf 3424567)) (node (lf 8486322024707295297670) (lf 972891882211819716) (lf 15504007331) (lf 3441003)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 1053955576194228418) (lf 843817)) (node (node (lf 139273) (lf 12483354682) (lf 139273) (lf 139273)) (lf 33538661834773) (lf 14698569875) (lf 2007251)) (node (node (lf 32437539397651) (lf 17046683672) (lf 32437539397651) (lf 32437539397651)) (lf 102816351084699) (lf 136904298930391) (lf 3260687)) (node (node (lf 1335331) (lf 119861129461846) (lf 1335331) (lf 1335331)) (lf 13624713411) (lf 140202833862863) (lf 3162443))) (node (node (node (lf 188423) (lf 1089543) (lf 188423) (lf 188423)) (lf 15906250925) (lf 14832738501) (lf 15906726059)) (node (node (lf 10403111059) (lf 16644104312) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 9003002018649834406036) (lf 136905573990584)) (node (node (lf 981886983818403986) (lf 13422362676) (lf 981886983818403986) (lf 981886983818403986)) (lf 12685107373) (lf 121510733373595) (lf 3440925)) (node (node (lf 3020234789) (lf 138553498501216) (lf 3020234789) (lf 3020234789)) (lf 117111747322053) (lf 1585320401457315872) (lf 3490133))) (node (node (node (lf 368645) (lf 13422362629) (lf 368645) (lf 368645)) (lf 1433771) (lf 1695943) (lf 139104127639757)) (node (node (lf 116558702747780) (lf 13422960712) (lf 116558702747780) (lf 116558702747780)) (lf 31339772813337) (lf 122610110881943) (lf 25636626526)) (node (node (lf 14832345237) (lf 126456051843126) (lf 14832345237) (lf 14832345237)) (lf 12819325111) (lf 139103322218709) (lf 3359023)) (node (lf 88859811120685952352403462) (lf 127007486189767) (lf 1013431976446263456) (lf 3490145))) (node (node (node (lf 253959) (lf 16912449541) (lf 253959) (lf 253959)) (lf 3959857203) (lf 5704933443) (lf 15772475567)) (node (node (lf 819742003734659206) (lf 16912621692) (lf 819742003734659206) (lf 819742003734659206)) (lf 34638710399019) (lf 48934106505241) (lf 3449251)) (node (node (lf 10671579287) (lf 117661166649416) (lf 10671579287) (lf 10671579287)) (lf 12819308705) (lf 53332690001951) (lf 3211577)) (node (lf 828759099802173604) (lf 972891882211819656) (lf 811077) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 5167996997) (lf 991305)) (node (node (lf 1319057) (lf 14228185172) (lf 1319057) (lf 1319057)) (lf 93089501971846011145191444) (lf 48933972254741) (lf 1728691)) (node (node (lf 10404224882845128286226) (lf 109962437656616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846779546229620890) (lf 136903762026697) (lf 3211543)) (node (node (lf 87650737709102135901454371) (lf 136353804124246) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 15235342531) (lf 122610245099679) (lf 3342667))) (node (node (node (lf 1237127) (lf 1089553) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 5436465227) (lf 1062978719843958954)) (node (node (lf 7748434236364146507923) (lf 17046757502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437260579116744491030) (lf 1761367) (lf 208915598770236)) (node (node (lf 2214830101) (lf 15033172020) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 990912328639266970) (lf 3277089)) (node (node (lf 94569074278532) (lf 138553901154406) (lf 94569074278532) (lf 94569074278532)) (lf 1630279) (lf 123710025212121) (lf 3424599))) (node (node (node (lf 1286289) (lf 14362001413) (lf 1286289) (lf 1286289)) (lf 1450033) (lf 12396576851988690042896) (lf 1135037413930401964)) (node (node (lf 30238650343447) (lf 14362484822) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136281) (lf 972895731106496662) (lf 17114587327)) (node (node (lf 2214846487) (lf 139650191573046) (lf 2214846487) (lf 2214846487)) (lf 12819292335) (lf 139103053717709) (lf 3375413)) (node (lf 100617059377319) (lf 127008023109831) (lf 876643) (lf 3424613))) (node (node (node (lf 9961593105864873607174) (lf 139271) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405347) (lf 5839151123) (lf 17114652847)) (node (node (lf 31337759301653) (lf 426008) (lf 31337759301653) (lf 31337759301653)) (lf 34638576115739) (lf 53332287332377) (lf 3383707)) (node (node (lf 14966579351) (lf 128656283091016) (lf 14966579351) (lf 14966579351)) (lf 855787295642878112) (lf 69825364451415) (lf 3473723)) (node (lf 828759099802157192) (lf 58829979639883) (lf 892997) (lf 3473779))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x524099808100dd 0x26d24e7c02f016a 0x27464c8899f09ce 0x274e27e84eb1331) (w 0x274c4c384f11315 0x78430849d193a2 0x18424eac3d913a7 0x124c01049d783ba)) (q (w 0x209c40349d98922 0x277637b881c93b7 0x1c4a4efc71300fd 0x3403f86e7102a) (w 0x73e0e681cf13c3 0x1b624f1c3d909b5 0x1a744e949e58696 0x196432b806e93a7))) (q (q (w 0x196632e806e8caf 0x1c124f3c8270ed5 0x3402e86e31026 0x17c4209863e93d3) (w 0x27b6371800c93d7 0x1c1e02e86e90e0d 0x19e404947138e26 0xa3c01046798cf6)) (q (w 0xcfc32b467b851a 0x27c62a8806e93df 0x1a824f9c6ff0f5d 0x1d8415149f58bd6) (w 0x27cc3dd49f78dea 0x33426484a313e7 0x27ee07182ba93f3 0x1f824fec1b9124d)))) (q (q (q (w 0xd6c18d47e18df2 0x2806098853a93ff 0x24fa3f3c7f70fcd 0x73a501c90d019a) (w 0x2022502c0e701ca 0x10c43654a079036 0x282e2ef86349413 0x24a506c5ef0041)) (q (w 0x209c3f54a0f84ba 0x18ba508c8170fd7 0x24a509c5df0c86 0x115c5074a158cd6) (w 0x1e5c409878e941f 0x121c28984dc8f1f 0x1b9c2f0800c942f 0x10bc5044a198dd2))) (q (q (w 0x286e23a86929413 0x287613b83290541 0x82c39a87f50ea1 0x1540018001023e) (w 0x1a6c26f475180ae 0x287e1ec85190c22 0x1d82510c5170d61 0x144426f4a23940e)) (q (w 0x11d42524a25890e 0x18442ed8692944f 0x1a4a514c4c5077e 0xf643084a2b8bca) (w 0x287c3118856945b 0x217c3108873145f 0x21ac0e180d901c6 0x1eec3fc8a289463))))) (q (q (q (q (w 0x212c14f875f0dfe 0x1fc076857d08f6 0x1cc438a87230242 0x1d2437486ed0de2) (w 0x28c40eb87450e8e 0xc000883310d6 0x15441d8029004e 0xc0c0e181050206)) (q (w 0x594123875105fa 0xa94425429f8c2e 0x15f61ec8a2485fb 0xbb435a475190ae) (w 0xa401382a49453 0x1de2519c2771463 0x28cc4254a358dfe 0x72c517886a946f))) (q (q (w 0x70c310887301b2 0x1f430b81d6945f 0x1aca0ebc0031066 0x28ee3518a3985da) (w 0x92c182832910ee 0x1bfc3bc81d700fe 0x47c13b8a330ebe 0x1bc439887150e92)) (q (w 0x1c8c42586e90dda 0x213c076871f0e42 0x217c3108873145e 0x15441d80011066) (w 0x75e14f810302ca 0x8214fc8050e8d 0x8c376c28b0512 0x14743584747906a)))) (q (q (q (w 0x28f634c86b2945f 0x29061768a3f859a 0x1a9451c4a438386 0x18845218872948b) (w 0x3640eb80e3109e 0x290e2ce84e283af 0x201c523c8271049 0x1d92525c6d91493)) (q (w 0x206c3d847658fc2 0x29363ec87668fc3 0x29461528a4f8f6e 0x1ab2529c6fb0f6d) (w 0xd040374a559492 0x286c37b87fc94af 0x167c36e88631056 0x138c049887b0ad6))) (q (q (w 0x216c335866d0cd2 0x184451285db0d36 0x21ac30f885707b2 0x70c41e88350c26) (w 0x286e40486ac8bb7 0x296e3d88a598dea 0x1aca52ec61310d5 0x9c40fe4a5f85e2)) (q (w 0x2982531c2f114c3 0xbc435c8519009a 0xad415b85db10e6 0x36441e88350046) (w 0x217c0eb88470386 0x184c5208872856f 0x1c8c378874903aa 0x20cc15b884f01da)))))) (q (q (q (q (q (w 0x59406c80030002 0x1da20eac1d70386 0x29643b042b78dfa 0x212c378c2a50bb7) (w 0x41437ec029004e 0x209436c47498206 0x292c35647698dfe 0x214c1b6887b1483)) (q (w 0x70c168884b04ee 0x38c427874904e6 0x364081810503aa 0x21cc1778a3e8e93) (w 0x213c42381c30e92 0x3640eb81d501c6 0x212c2ed82a08e93 0xb3c17788730052))) (q (q (w 0x1cc408f82ff05f2 0x92c0e887450dd2 0xc0008833068e 0x213c42381c300aa) (w 0x176e34c8a388007 0x75407180030e91 0x40c0b280d903ae 0x183c2714003820a)) (q (w 0x16942d3809283ab 0x75641e883503aa 0x1dac37f88070d59 0x9d442541d78572) (w 0x211a0ebc1d70e93 0x9c41c34a3f8c42 0x299e30d884694cb 0x121c287859309b9)))) (q (q (q (w 0x212c13b86fc94d3 0x29b623685d694d7 0x47a537c5710db5 0x1c7c374873114d6) (w 0x441981d701da 0x414081816500aa 0x1a5c35841d78006 0x29ce2c984dd14e3)) (q (w 0xae453ac9e70ebd 0xa40138275054a 0x29e628c86b094ef 0x1ac253bca771095) (w 0x29f63528a7b8a26 0x28f41654a7f90b6 0xbbc541c3631503 0xac0138a26950b))) (q (q (w 0x1bfc41286dc944f 0xa94544c75f150f 0x2a3642582771517 0x21ec0c68a8f8ae2) (w 0x20ec0148027150a 0xf744e94a8580aa 0x2a460f082cd0e8e 0xe1c144824f03d5)) (q (w 0xbb41b182cb059e 0x1ac2549c185106a 0x2a5e42d8a958d4a 0x1d9c37d87b7144e) (w 0x145c4258277054a 0x1ad254cc029004e 0x2a3c4334a9b8a26 0x1824549887b1532))))) (q (q (q (q (w 0x752549c029004e 0xb2c167869f03ce 0x21ea0eac2ed06c6 0x21ac0c681d5151e) (w 0xa40138a851526 0x2a420eac0551076 0x1a9454d4a8585de 0x47c0ea8120951f)) (q (w 0x1b9437487390e62 0x213c076871d0e3e 0x154000883314ee 0x414081816501b2) (w 0x217c0eb88730006 0x75e40d881883ab 0x19e420b4a919012 0x60c1ce842f089e))) (q (q (w 0x167429d854109c6 0x19e641e8835091e 0x21ca549c55f0d95 0x1bc237ec2b30dfa) (w 0x1ba4398811f05fe 0x1bf4076871f1096 0x9c000883310e6 0x40c0b280550052)) (q (w 0x1b5a37ec1d5020a 0x1d7c54cc6ff104a 0x2a7e42582a5153b 0x1bec3db8a2714fd) (w 0x218c42582a50ece 0x61401480270cf2 0x1a94254885a8cf3 0x7ca53fc02b004e)))) (q (q (q (w 0x29fc52f884704c6 0x1bd437d874b0f6e 0xa943ae87610ece 0x47c397884b0dca) (w 0x19e443d834b06a2 0x9c01280010566 0x15c02a883b0052 0x40c0b2811301b2)) (q (w 0x15e1a38003020a 0x1edc5138a9b10b5 0x1cc43b381210df6 0x1ba41398699054a) (w 0xbb438f82cb1096 0x1bf402b884f01da 0xa401380011066 0x40c0b280d900aa))) (q (q (w 0x7541a3885f020a 0x166c208854080af 0x1d7c41387f883ab 0x11cc25242638d26) (w 0x1bf601580270cf3 0x28ba3a5c51d0d6d 0x1bf442d875d8d4a 0x28be3b386fb0f6e)) (q (w 0x211a54dc2870595 0x28bc15441f383e6 0xbb41c1884b0646 0xa40138a6b10e6) (w 0x292436d4a6b909e 0x21ec1a38a498d5a 0x28bc1524aa186c6 0xa4013884b04ee))))))) (q (q (q (q (q (q (w 0x21ec2bf8aa110e6 0x47c0908a6b06c6 0x63439c86e50e5e 0x15441d80010b66) (w 0xc6a41dc84f030a 0x97c0f94a2f8676 0xc8c1c1838505d6 0x1d843a6884b0552)) (q (w 0x202440786f50df2 0xa401380250d5a 0xbb454041f3909e 0x213c0f988730df3) (w 0x1d362ba8a4883e7 0x1aca407c51f0d6d 0x1bfc3d78a4994fe 0x21cc17686db104a))) (q (q (w 0xd8c43d85750e9a 0x20ec43381f3068e 0x28ba0f9c84f030a 0x38c0f9474d850e) (w 0x40c082800300ae 0x1cc2001c16501b2 0x29a44334057902a 0x40e282850b10b6)) (q (w 0x1ac20f9c1cb108d 0x204c397483b8d46 0x28be37b880a8e5f 0x219a534c4e51529) (w 0x29a442d84ff14e6 0xf6452e4a6989ca 0x143442d8857144a 0xf642704a5d8a0a)))) (q (q (q (w 0x29ce3ec872a94d7 0x2a8635681111022 0xae253bc10714ed 0x1c9437f876b0e92) (w 0x2a8e01380250222 0x212a3eec81b0fb9 0x29dc5518aa585ae 0x2a2c4254a778006)) (q (w 0xa40138a170ad6 0x21ac17881f29517 0x140c42b8a1f0d72 0x13940e18a8b10b6) (w 0x7cc52e887283e7 0x40c534887283e7 0xbf20f9c1f310f6 0x137217ec029004e))) (q (q (w 0x1d8417e4a698b12 0x2a2e08887270dea 0x29dc15782b503e6 0xc06c8027004a) (w 0xabe40d876083e7 0x211c1ec861710d5 0x1ae434b82f109be 0x1a9451042b58d62)) (q (w 0x1424281886710b6 0xad627282b510ae 0x29de01380251516 0x9c26e856b153d) (w 0x21ec24384e50052 0x2a2e282810310b6 0x2a8254fc5790dad 0xacc53b88731516))))) (q (q (q (q (w 0x9442781f3055a 0x217c00180d9004e 0x9641b0809283e7 0x137c16682cb08aa) (w 0x1ad434b869909ba 0x20d427282ed055b 0x7cc42f80d9107a 0x1d8451b42b390e6)) (q (w 0x9408887270dea 0x1bdc3ea4a77804e 0x96612c80929517 0xab641e88350559) (w 0x21ea41ac5710b6d 0x1bd43e988351506 0x219c42d84a90f62 0xb4c15685170a26))) (q (q (w 0xac01382b314ee 0x47c42f800301b2 0x1c7c37487310242 0x20cc0f982ab01da) (w 0x21cc02a81650002 0xaa415787268567 0xa401380250222 0x29de52387d0906b)) (q (w 0x21ec01480271519 0x121c26e856b0206 0x40e272850510b6 0xd1c16582eb14cd) (w 0xf4443587470206 0x216c42b8a2507b2 0x36408385050a1a 0x1ba4398811f10be)))) (q (q (q (w 0x7cc15580ed0e3e 0x402a81651066 0x9455040018566 0xb944254055804e) (w 0xc02ac0550207 0x21ca000c0010566 0x139427c84ed152e 0x7ce2ba86da820f)) (q (w 0xace143836d0635 0x1c92374c3571535 0x9401381110ed2 0x214c17d82fc8e63) (w 0xc8c398887b0566 0x1bd43b0884b106a 0x9c01281110e4e 0x1bf442d47318226))) (q (q (w 0x1d1e352880e8dfb 0x1ebc35986a50df9 0x177434946fd85a6 0x216c0f0847310d6) (w 0x1acc34c86a5059a 0x212c1708277108e 0x214c37e86ff0ff2 0x41c39882d30dd2)) (q (w 0xc00080e3109e 0x27743d9473181b2 0x20d64ee8762901f 0x36439883470df1) (w 0x1be600080e3109e 0x1a2a398c65b0cb1 0x154439487b8cb6 0xc00081070df2)))))) (q (q (q (q (q (w 0x217c06c82b48003 0x15641a86c08007 0x1ada15ac4e50d61 0xbb415646f985de) (w 0x217c06c8a5c93bb 0xc82001c00310e6 0x41c0014a5d8262 0x41e1ca83e28007)) (q (w 0x1bec3db8a7f0d61 0x213c13a82a50ece 0xa401389dd1096 0x277642f800301b2) (w 0x12a23a4c74905f9 0x214a533c02b004e 0x213c17686e9146e 0x1edc37d87670e92))) (q (q (w 0x2774289885b14ce 0x1d2642f800301b2 0x27763d8881b0fa5 0xb4c1568aa5109d) (w 0x28de16986b2855b 0x211c542861510d5 0x212c16b82e1109e 0x1d24156851910ae)) (q (w 0x29a2156c85f01b2 0x15b42974749891e 0x1edc5244a6788f6 0x9c15287670df6) (w 0x1ba442982770052 0xc06c884b05da 0x1bee15680e3109e 0x21dc1a38329060d)))) (q (q (q (w 0x1acc34c86a30596 0x1bfc3bc884b04ee 0xb4c37486fd10a6 0xc00080d90df6) (w 0x615680e3109e 0x1b5a156c75110d5 0x189415646fb8886 0x204c39c42ad8c36)) (q (w 0x9d437846fd8e3a 0xb940018029004e 0x211a378c00110e6 0x1294175885b055a) (w 0xa9442986910dd2 0x9c3b087b11466 0xb9452c802b0052 0x217c42586f1109e))) (q (q (w 0x364001800110e6 0x1ba41758a3e8053 0x1d844258a3310a6 0x36435688090dea) (w 0x213c00088730006 0x1e22001c02901c6 0x1fc1aa87170fea 0x21cc08180028053)) (q (w 0x209c3dd40018002 0x40e4f984c48007 0x205a156c80d0f7d 0x44214355948e) (w 0x1bc63f088088003 0x138238ec34b03e5 0x1a2a3a8c59107aa 0x9c41c0477984a2))))) (q (q (q (q (w 0x54c21d86588f13 0x210e3368a148cb3 0x1b82427c5910b9d 0x154c4f84a1586c6) (w 0x5c40be838493e3 0x13741f684e29467 0x185430b891e87db 0x25f43118928947f)) (q (w 0x27c252cca3f1493 0x29a636586cd0682 0x1bc53fc3430d9d 0x29a432e865b13e2) (w 0x2a1631188589507 0x18c051865f0d15 0x145c2eb4a8d80c2 0x27c05188df11ce))) (q (q (w 0x2a6e21b83ba952f 0xf74308866d03d1 0x3d40494aa1803e 0x2a84271866d0cd6) (w 0x197a550c49107ba 0x2a8e21d806f0aba 0x295a552c2eb0591 0x7840fe4a578686)) (q (w 0x3da554c2eb154f 0xc8c1c44aab8172 0x20944f24aad85a6 0x1b0440b8aaf8dfe) (w 0x26f433089c29563 0x1cc2559c5dd0bbe 0x1a9c36786cd0ac2 0x295c32d8a92956b)))) (q (q (q (w 0x14ea549c6a7156a 0x204c3cb4ab78912 0x10041fe89e89573 0x14bc2968119023a) (w 0x75255dc2050412 0x33415141d5891e 0x2afe1b18386957b 0x233a546c0a11519)) (q (w 0x190c35e4abf957e 0x2b0e1e284c49583 0xd1c562c3230709 0x1b9637289ec958f) (w 0xefc4f6c3a507e5 0x235a564c4c5094a 0x2b3628a8acb8c3e 0x3342514acf91be))) (q (q (w 0x230c569c47315a3 0x139428c88df15ab 0x2b660f088ce95af 0xb943564adb83fa) (w 0xe1256fc8c315bb 0xbca570c0a1013e 0xa940e181b103f2 0x230c06682d70572)) (q (w 0x9dc3b580a1013a 0x1d8446788cb11a6 0x2b8e320868a8ec3 0x1d82572c0a30142) (w 0xe2416c86ad140e 0x23ec1ae8363119e 0x1394050809f0db2 0x20941a388cb11e6)))))))) (q (q (q (q (q (q (q (w 0x1a8c4798adf13b6 0x2b8435388db1196 0x180c252476189ca 0x1d863b08a8c93b7) (w 0x281e05180a10d15 0x14ea56fc70500b9 0x1b1c5034ae78ad6 0x23aa3b0ca8d0ec2)) (q (w 0x33433c4ae98c26 0x236c46f88c30cf3 0x235c28f85191196 0x184c30a860311e6) (w 0x10842014aeb89ca 0x2baa576c6350c62 0x38c15e4aeb8f62 0x1c4e389807e95df))) (q (q (w 0x232a373c8150dcd 0x2bc616982bd04ea 0xf64271856b0dad 0x237c238861f11ae) (w 0x230c13a80e30d26 0x20943fd85df1196 0xb4c35688070dfe 0x1dac57880d909ca)) (q (w 0x139435688070dfe 0x19a447d82d3119e 0x70c0f081ff11de 0x6c4050809d03f2) (w 0x236a3b5caeb11d6 0x146428988d7075a 0x2bce17881fe95d7 0x28404e876b11e6)))) (q (q (q (w 0x9f4349476b8362 0x2bde32186be95eb 0x232a57cc66911d5 0x1dac57dc8c70372) (w 0x11dc23c89e88ed7 0x7fc16986ac95fb 0x28404e8621118e 0xcec4694aff8362)) (q (w 0x2c061a3834b070a 0x1dac37a880915fd 0x1d843594aff89ca 0x2bea581caff11e6) (w 0x2bfc4798b0305e2 0x2bfe2ba86d695f7 0x27431081ff118d 0x105c2a04b038142))) (q (q (w 0x2c1e2a386ce960b 0x1842584cacb11e5 0x184c57c4b0b83ca 0xb4c16f8ada95f3) (w 0x128a56dc0a1013a 0xbbc1664b0d88e6 0x188c52f88c6961f 0x233a589c7611623)) (q (w 0xd1c36d4b1585da 0x235a58cc2cb162f 0x1efc5644b139626 0x20ac37f86f70f5e) (w 0x11cc051809d104a 0x148447385750dae 0x139428f88db11f6 0xc3af46f79626))))) (q (q (q (q (w 0x9d415284c91593 0xbbc46788cb01c6 0x23ac1698617118e 0x1d8427286690d66) (w 0x236c23988c315f6 0x2c4e37b8b130a3e 0x28404e82ef154d 0xa9453a82ba9637)) (q (w 0x233c46580e304ea 0xd1c30b88c705de 0x1acc37088eb05a6 0x1bdc589856b0cd2) (w 0x1bde4618afb0ec2 0x1282589c4730941 0x2b241514b1d875a 0x1bfc3dd84c89593))) (q (q (w 0x132258fc7af01c6 0xfdc5654b2181c6 0x2c9600188069647 0x27e2593c3f911ad) (w 0x237c23988c309da 0x236c2b588cb01b2 0x13240718b1493f3 0x2ca63d786ff0f76)) (q (w 0xa92595c0cd161a 0x1f442db4b2d8372 0x2caa597c7bb0dfe 0x2cae465847309da) (w 0x230a081c1031619 0x237c46d856b1656 0x2c8458c88ce9657 0x1ebc37f87bb104a)))) (q (q (q (w 0x3342c68b0d11f6 0x1a8c46585690ace 0x18c02f86b50d32 0x230c27684730ad6) (w 0x237c46d89f91656 0x2a2e545880a93f3 0x27c16982df157d 0x3344654abf8142)) (q (w 0x1ec4595cb0d1633 0x1ab4598c8090dea 0x2042d888c3157e 0x27e447984eb010a) (w 0x2cc2599c8db11be 0x2b6c5744b3189d6 0x1ab459ac2e7118e 0x2cc446f84eb166f))) (q (q (w 0x237c4fc88f31186 0x28324fcc5bf11b6 0x283644188410bda 0x198c37b8b191185) (w 0x13144f984a09633 0x2cc623983c5075a 0x2ce63de881b0ff5 0x17d600d801d0be9)) (q (w 0x2cee3e187d90ee1 0x232c2398b2915ad 0x239c27388c30a46 0x1acc56bc8db11be) (w 0x27e4599856b0a4a 0x2cce3628a069653 0x16342b34b299652 0x18c02f8b290ad2)))))) (q (q (q (q (q (w 0x2ca44fc85b09653 0x159a4fcc0850102 0x18c02f85690b12 0xb94461456793f2) (w 0x296e52d84a29653 0x2ca44618505019a 0x162447184751196 0x1f92594c8db13f2)) (q (w 0x20343b747e5901a 0x23ca59fc82b167b 0x159c2df8b291076 0x2ca606682a48b7f) (w 0xfda5a0c5190d6d 0x28c04e83d90a32 0x2d1616f88c29687 0x1ec458e4b478d5a))) (q (q (w 0x2d2e3e98b498dea 0x231c0fe8b4715b1 0xb4c309862111d6 0x28404e84fd0d5a) (w 0x1dac575860695b3 0x177c3148ae50d62 0x201c56c88f30d46 0x20a437f86f50fb6)) (q (w 0x23bc47d86d7104a 0x1bfe30988f28deb 0xc823b5c651140d 0x1dac37a463b8c76) (w 0x236c2b585bf11ce 0x158a2b3c56713f2 0x27e42b385930b3a 0x29ea2b3c06300be)))) (q (q (q (w 0x16742b285670d4e 0x16fe02f80630b26 0x16fe2df8af911e5 0x2042a685570b5d) (w 0x1f4a37ac567010a 0x187c593476b83ae 0x1b5a4fcc0a3013a 0x2b9635e8ad986aa)) (q (w 0x1b02575c68b0c82 0x2cc07b4b2786aa 0x2baa5a3c0811106 0x15ac575c0a30142) (w 0x1bd637a88f711f6 0x155c2d545bf8b7e 0x159c04280810a9a 0x69c10f45678b7e))) (q (q (w 0x2d3600187d08b7f 0x159c5a7c6631519 0x2aa447545678dea 0x2d4619486c08deb) (w 0xe1a37ac6f5118d 0x28404f836305da 0x2d56508863096a7 0x2d5e00e81311609)) (q (w 0x1f5a5acc48713c5 0x2b6c46347d78fb2 0x29dc2db4adb85ce 0x2d6e41586d694ef) (w 0x2d6c406880b166d 0x230c47384e50ae2 0x2d7657c88fa966f 0x18544754b37966e))))) (q (q (q (q (w 0x147c46b8b5f8cd2 0x2c6c31188c696c3 0xd1c18e88d29637 0x1b7408982010602) (w 0x1fb4417852f0c62 0x1f0c40d87d90f92 0x2c6c4678b210f7a 0x23bc32086c90bbe)) (q (w 0x28c05086610d16 0x2c6e2b6847b09ca 0x1f6441786d711f5 0x23ac1e284c50f86) (w 0x2d8447d8b1b09ca 0x235c46f847b0ada 0x2cdc479851f0a26 0x158c2b288e71186))) (q (q (w 0x2c6e471805f00c6 0x3420285e90d25 0x234c371879705f6 0x233c38282b31026) (w 0x44c0568b2100ba 0x4f41138445071e 0x14bc46184210646 0x23dc35e86c10a5a)) (q (w 0x20644408095107a 0x202440d87fb0f92 0x209c3dd84c9098a 0x238c23d84e5100e) (w 0x2741f98526812b 0xefc35584bf0146 0x201c41387bb098a 0x236c25083a509ca)))) (q (q (q (w 0x206c3d880950aae 0x11ec27286ad1012 0x230a04acb1b11c6 0x230a04ac095157e) (w 0x20345ad45e9966a 0x1c1635686e39016 0x139404a88fb0bd2 0x1c5638a807e812b)) (q (w 0x1e5e15d8a050571 0x238c04a857f16b9 0x1ec659d82ba812b 0x23ec3ddc57f0dad) (w 0x1ebc41388251632 0x236c46b83ad0942 0x254479851d0a42 0x2c6c27288e308f6))) (q (q (w 0x1edc52682a2812b 0x2a5c28a8b088f6f 0x2c6c2d9809511be 0x121c26d40958ace) (w 0x1bc637884a0907b 0x2206321866111dd 0x17c03185d70ac9 0x159c0518095013e)) (q (w 0x28404f8b00940b 0x2143288680949b 0x28c050868b0106 0x293458a83869603) (w 0x2936050809f068e 0x25450286a70d61 0x2c5457488f2962b 0x13141df8b229637))))))) (q (q (q (q (q (q (w 0x1b5c415880d0f7e 0x28c04e866911f6 0x15b423d8b1b012a 0x155c47384f111c6) (w 0x1efe58a88f3140a 0xf741ec83b913f1 0x2c6c3df88df107a 0x2542b3884100c6)) (q (w 0x158a3dfcb1511e6 0x18c04a87bf0bae 0x159c051809f00be 0x2aac05b831a812b) (w 0x1efe040888301ee 0x1bb24fcc3ad0951 0x4ca376c8411106 0x20402f80bd817a))) (q (q (w 0x234c19d87be940b 0x1efe1a388cf0696 0x235a58ac3470709 0x2c6e272850716b2) (w 0x2c8e00e80b71609 0x198416287610d41 0x136c5748a0d0c22 0x3cc04a848f0ace)) (q (w 0x1b143454b3791be 0x28341ee86ed0d42 0x25424780a30142 0x2be40798b371602) (w 0x19843b04b3791be 0xf74376860d0d42 0x2cdc27184dd15d2 0x25446f848f0ace)))) (q (q (q (w 0x15043308416966f 0x2ccc350867b140a 0x21403183dd0c1a 0x123c2b388411106) (w 0x2cce574860d812a 0x29023b9c78d0ee5 0x2ccc27187bf168a 0x123c2b38b37119e)) (q (w 0x13f446f8af911f6 0x151c473854d11b6 0x2c6c35647bf812a 0x206457186bc9483) (w 0x1ab457cc8091036 0x18c2b485d709ca 0x28c050809f00be 0x239a58dc8f70ace))) (q (q (w 0x159c58d85431482 0x2074406880b012a 0x290647b88810d7a 0x2ba258dcb45119d) (w 0x1bd2520cb1b1482 0x145446b86190c4a 0x28404f809d0bae 0x2d62574c5670146)) (q (w 0x189446b8b1b8a22 0x184c4758aa9118e 0x1efc5208ae90ad2 0x28404e805f00c6) (w 0x1a823dfc8df0ace 0x123c1ee8a0d0dda 0x290630b88c68ddb 0x1bb435b88eb05de))))) (q (q (q (q (w 0x136c07985130d4a 0x18c2b48513142e 0x254247856700be 0x1bb646f87bf11e6) (w 0x159c37685b3152d 0x15a2376c7bf11e6 0x27c02f80630bae 0x150254bc5670146)) (q (w 0x2dc3508b230c72 0x18c07b848f09ba 0x13740408883010a 0x237c54b86a5091e) (w 0x1efc47986ed0ace 0x2d1c25c4639812a 0x2104441867b072a 0x123c26e86a509b6))) (q (q (w 0x1efc479856711be 0xb4c1bf467b812a 0x1b541a583730576 0x28404f80830102) (w 0x20343b788cf04ea 0xdce4698b51103a 0x9d415d82d30d69 0x2ba41a386e095d3)) (q (w 0x20343b7837311f6 0x234c1a28b51103a 0x1a9446586390cf6 0x17c26e80d9152e) (w 0x254247856700c2 0x23dc46f87bf11e6 0x15a21b9c6ed119e 0x17c03185130a2e)))) (q (q (q (w 0xdcc3df88f311be 0x1efc479883b06e7 0x19ee40687288c73 0xe74306c60d07c5) (w 0x18e428c8883010a 0x237c1b987bf11e6 0xc4c1878ae08ddb 0x1a843768541140a)) (q (w 0x25446f848f0ace 0x1efc47983730d46 0x1bb41cf860c8ddb 0x14641b98883010a) (w 0x237c3df88f30c72 0x28342f58b228c1b 0x235a376c08500c6 0x18e428c87298c2a))) (q (q (w 0x138c37688eb0c73 0x123c3df88f30c1a 0x1bb62b3809511be 0x237c3df863911e5) (w 0x18e430888ea8c73 0x1bb43508aab058a 0xdcc351860d09c6 0x237c24787bf11e6)) (q (w 0x2542b380811106 0x1f6441786d6858b 0x15d456b43738f86 0x239c33486b311f6) (w 0x12fc04a85470a9a 0x1f7a306c761058a 0x18345464639901a 0x1ac435285688c1b)))))) (q (q (q (q (q (w 0x27c02f80630bae 0x1a82376c5670146 0x20ec3764761850e 0x1eca306c60d0ddb) (w 0x1984306476f901a 0x175c29087288c1b 0x27c02f80630ad2 0x183447585670146)) (q (w 0x23ec2ba8aea80bf 0x239c16288f7169e 0x17e04a805f0a86 0x2c023d9c81d0d85) (w 0x1bb2306c05f0c1a 0x236c162860d1632 0x17e04a805f0a9a 0xb42306c0fd1619))) (q (q (w 0x9dc15046ed86da 0x1f7e33488fa8f7f 0x220e01780330975 0x28163498b390989) (w 0x1c42506c397082d 0x2ce45904a8d9026 0x52c29f4a9795ea 0x17742ef89ba95af)) (q (w 0x2ba60be84e295c3 0x12da575c8b70125 0x252a57ac4870a26 0x2c72580c27704ea) (w 0x2c8e27d8b1d88ea 0x258c4b0896912ce 0xbc01984b89667 0x29e43348a58966f)))) (q (q (q (w 0x18544c64b398d46 0x1a8c52f8b38968b 0x96602082589673 0x2c4a3fdc7fb0d25) (w 0x15740374b4789ce 0x157c0374b598ab6 0xdac5074b5d8ac2 0x38c27b84ca96c3)) (q (w 0x2c2e2f78b0a96c7 0x1f5436081410b6d 0x2c942664b65903a 0x28240374b678d5a) (w 0x2da629c823d0296 0x12242a686cf156e 0x2db60f282d096d7 0x2dbe13e834b060d))) (q (q (w 0x26325b8c1e10591 0xb240f08b738c26 0x26225bac2eb050e 0x139435c4b7788f6) (w 0xe040a8819496f3 0x5c45324b7b870e 0x2dea532c2eb0dd2 0x18544ba852104e2)) (q (w 0x2dd44c88a650d72 0x236c16481e1131a 0x241a532c2eb050e 0x26445bac98709f2) (w 0x644097818296f7 0x2dfe0c285ba96fb 0x2e060b781470329 0x137a5c1cb731321))))) (q (q (q (q (w 0x86c18c4b8587a2 0x2e2628c86b8970f 0x1afa5c5cb810635 0x1bc2348ae395c6) (w 0xcec19c83371326 0x124c09a4b8d8646 0xaf23a4c74909ba 0x275c4ec4b8f8386)) (q (w 0x5d40ca49d98d36 0x2e461c083870672 0x2e4e40d88190d7d 0xaf25cac0e3120d) (w 0x6c40e182a114ea 0x29d613a81ff03fa 0x2e5e0d481a70631 0x2e3a5ccc1a3037d))) (q (q (w 0x2e643ec81f70ee2 0x2e0408783210e56 0x29d434c8521008a 0x21743598b790d72) (w 0xcdc19180e311b6 0xb5c13a8387030a 0x253c48383811272 0xcec3664a7594ca)) (q (w 0x2e6e1918318971f 0xae25cec2190631 0x32121c2450486 0x21745c642458dce) (w 0x3240c646e791b6 0x1c04024810d021e 0x1c443fa88130e7e 0x15d42c2807f0e2e)))) (q (q (q (w 0xc845cc81fe831b 0x75c3de4701809a 0xaf459d84cc8e23 0x204e13a80e305ae) (w 0x1a2a5c6c175070d 0x11ec26245cd8b9a 0x1f3c3864b9f8afe 0xcc4151470d80ba)) (q (w 0x15ec36d47cf8192 0xcc43604ba186a6 0x2e962c986e09747 0x1ba546ca8d00fd) (w 0x1b3a5d3c6530caa 0x175232cc6cd0cb2 0x11ec4c34ba988d6 0x2eb60bd831a9757))) (q (q (w 0x20225d7c16f0635 0x184c4c84b939726 0x206c40c8ac09763 0x142c3568bb39012) (w 0x25d25dac2d3120e 0x29d44c34bb78c3e 0x2ee60a3838294eb 0x26223f6c81b0fd9)) (q (w 0x20343b14bbb8afe 0xbc45c48a748ec7 0x274452a8afe94eb 0x2ef64c58991130e) (w 0x1e225dfc61f1321 0x2f064c68bb105e2 0x1b5c04986711329 0x14e42b5845902ea))))))))) (q (q (q (q (q (q (q (q (w 0x28ac238847b1312 0x203441387fd104a 0x263c57b881d102e 0x1a2c218843b0ca6) (w 0x261c1388469070e 0x227c46d82f11712 0x264c0378bb104ea 0xcec19c83371272)) (q (w 0x21744c68bc10646 0x28ae532894f11b6 0x6345e0c3510db1 0x1f642c3882b0e56) (w 0x202c40886e3101a 0x261c5bd80e30d5a 0x7c446c885b113a 0x253c0c6c99107d2))) (q (q (w 0x14845c5472b920e 0x297c1c186b90d32 0x54c2b14b7b85e2 0xf644ec84e29717) (w 0x26545198175031a 0x236c42e86691086 0x29944a78385113e 0x1e2449c890705a6)) (q (w 0x9c446d8a2b16f6 0x2dee5c986ac831b 0x138a5c9c6691455 0x27640ca8b9102e2) (w 0x236c42e8bbd07b2 0x264416c8339113e 0x63449c8a65129e 0x28ac53a8b93132a)))) (q (q (q (w 0x14541f749d9870e 0x119c3958b9187b2 0x217419c806f1456 0x264416c833711b6) (w 0x265449c8a65129e 0x29d44ec818d1726 0x174c5da898a88cf 0x1b5c1bd84e50ad6)) (q (w 0x202c41284670d5a 0x203441384390876 0x263c40e88170d16 0x265433086e708d2) (w 0x29d44c882d91726 0x1bc5158a65129e 0xcdc46d885d0672 0x63449c833b1326))) (q (q (w 0x119e3fb87f0831b 0x1c020c6c2710319 0x1a6419b884302de 0xbc452f8381070e) (w 0x263444f88db10ba 0x2efc0c689750c2a 0x636138818d12ea 0x241a373c2d713f5)) (q (w 0x113434547019642 0x1cac32086bc8e57 0x1b64414881b1032 0xd641ad8093068e) (w 0x2654138889f11b6 0x2ec23f8c18d06ba 0xcec1c486590d46 0x236c42e87f11326))))) (q (q (q (q (w 0x1b323f8c271131a 0xbc45c1480b8ca2 0x236c1ad88430fe2 0x2dc20c6c18d113e) (w 0x13e459047f1850e 0x10b62168a0c9033 0x6fa412c09f1701 0xcc1de41bf8062)) (q (w 0xee601983b8877b 0x7aa1ddc0330775 0x1040f741eb8082 0x70601881c083df) (w 0x7a206bc02f01ad 0x1040f641e98082 0x3ee01f80fa83db 0x3da07cc03f01f1))) (q (q (w 0x10c50740f7807e 0x65604f81949087 0x12a026c03d0099 0xbc06a404b807a) (w 0x11be051846e81ab 0xf921f1c04307c5 0x10c1f043e58086 0xf9e02183e687c3)) (q (w 0x2a6a4ecc03f1555 0x10c0834a0d8066 0x283e3528af4820f 0x342116c22d1731) (w 0x9402440d1804e 0x117e04d845e8093 0xf3a1d8c02b0761 0xec1e643cf8076)))) (q (q (q (w 0x74601c81d0879b 0x3a20e9c03903a5 0xdc07640e9806e 0x34e01380d281db) (w 0x3aa0c5c0990315 0xa245b640eb806e 0x29960218b609457 0x2d5a53ac5e50c15)) (q (w 0x27c32c4a9b892e 0x73e01c81ce8cb3 0x32550c0191541 0x1bbc00646eb8dd6) (w 0x36379800c8ddf 0x172379c70b00b9 0x1c3c02e47098e12 0x1fe38b807e80bb))) (q (q (w 0x67a0a2c7370289 0x1d040cf470b8e86 0x8a63aa8228833f 0x932387c7590499) (w 0x1d6c12647178eae 0x10a63d08428849b 0x1a4a242c7ad0909 0x1fe434947378ffe)) (q (w 0x1d0e3fe86928e83 0x1a4a3aac8010d25 0x1fdc11446939006 0x9363fb824c8453) (w 0x1f323abc7d90f85 0x1f6421447598fb2 0x1cb63c6872c8853 0x1c2a3adc78d0f01)))))) (q (q (q (q (q (w 0x209c3e3470b8f1a 0x1c5e41387168f03 0x1dea3a0c8270e81 0x206c3e4477b9036) (w 0x67e40d819e8f1b 0x1d0a3d0c81b0ff5 0x20543a74743901a 0x1e6640a87988e9f)) (q (w 0x1c82381c8050e05 0x20143754721900a 0x1e763fa879c8dd7 0x1bba3d4c7f50f51) (w 0x1fd437946ef8fea 0x1fe3fa807e8de7 0x172006c78b0019 0xfc010405d8f16))) (q (q (w 0x22e0458020807f 0x8201ec03d0041 0x10c01040418082 0x21e04380208087) (w 0x82044c0890041 0x225c010478b914e 0x1f0e44580208f5b 0x823e3c8af0041)) (q (w 0x223c01047c9910e 0x1f6644d80208f9b 0x823fac8b30041 0x22dc01047f7917e) (w 0x1fee45580208ff3 0x823fec8bb0041 0x227c01047ff9126 0x8645180209003)))) (q (q (q (w 0x24a00ac0150125 0x640494017802e 0x24e41c80928033 0x12604b80350091) (w 0x12a026c02d0099 0xc4116404b805a 0xf6016803c845b 0x1d32049c8410125)) (q (w 0x21943c5474d86ae 0x1eb642a87ac8f17 0x1f1a3e1c8490f85 0x21143e447c790da) (w 0x1f3642687cc8f93 0x1fd23ecc8590fb1 0x21f43fb47f590e2 0x1fe643a87f88fef))) (q (q (w 0x1ff23fdc8690ff5 0x21443ff47fd90f2 0x200642e88008fff 0x2cc2010c8610041) (w 0x17b4550480389d2 0x20360dc8a1c900b 0xb3a260c4c10579 0x2056148803f0082)) (q (w 0x26d44cf84f31225 0x1fec27880209037 0x13c42858908904f 0x221e07982ca9073) (w 0x222e25c81570965 0x20e44cc84f91219 0x223e40689329073 0x260240dc8391035))))) (q (q (q (q (w 0x14264da89130a12 0x224e4bd850b1209 0x224c283850d1219 0x2cec15e45098a12) (w 0x225e0bf80f89127 0x226e24585f10d41 0x227e04580870b61 0x16a62d6808f0b51)) (q (w 0x1b6a2d6c08d0b61 0x2042d848a38696 0x5ec09948a7810a 0x22be32189c69157) (w 0x22ce48188a31201 0x22de021803f09bd 0x22ee12b825b035d 0x24c245fc1750329))) (q (q (w 0x190c4ac4aa18c42 0xb7c16e88fc9557 0x246c173890085bb 0x22cc48b42dd85ba) (w 0x2bd607184cc9167 0x248a598c6131335 0x1ab4310892709e2 0x22dc1cf84de96af)) (q (w 0x112c22a83f696c3 0x2db613e82b88897 0x26e44d1856d135d 0x15c42ba89969703) (w 0x26942bf89989707 0x14ba5c0cb811706 0x11ec2644b9385f2 0x1d0c2fb84a09733)))) (q (q (q (w 0x11ec36b882b0ede 0x2464491892504ee 0x24722fbc6211242 0x17de2fb8bb18c42) (w 0x14b42f085df0809 0x106c3af87810e82 0x1e641918a570f7e 0x1bec0c289df0706)) (q (w 0xd3c13b85b50b6e 0x1efa3ccc6db069a 0x1f4c3b1878d1726 0x1e6636d87990faa) (w 0x128c5c9c76f0f95 0x62c09c813f0a5e 0x16dc37d807f0e7e 0x62a09fc4750b6a))) (q (q (w 0x334372811b0e72 0x14bc2db80a70276 0x1f5c25185e10bc6 0x20bc3b787430f1a) (w 0x9dc36b882b1052 0x26ac4b7894508ea 0x264443989b5116a 0x27a22fbc9d10bee)) (q (w 0x2a844e54bb5864a 0x243409f890a977b 0x2cb25dfc8851182 0x2e042fb4b2d819a) (w 0x19cc4cd45f7977a 0x19cc4d94bc3933a 0x2f0c2b68bc59362 0x261a5e3c5dd0bbe))))))) (q (q (q (q (q (q (w 0x2f264c589890ada 0x2f2e49e856d1275 0x18844924bcd927e 0x2f463108922979f) (w 0x2f4e20286eb0f35 0x26325eac6211231 0x1b842fb4bd78bba 0x2f6630b89bc8bef)) (q (w 0x2b7c5edc3af0941 0x33c06383250dca 0x1efc2f085e317bb 0x1f8415787a1054a) (w 0x28e44a94bdf84ee 0x2f7c4148be19146 0x139c47088a510c6 0x28dc23986a30372))) (q (q (w 0x24944d689970d46 0x2f8e5c089af134a 0x217c51bca3717bd 0x1e625f2c8a111ba) (w 0xd34176813f05c2 0x228c36d8951069e 0x1a8c5f287d31052 0x237c46e88a11332)) (q (w 0x11d443089a31342 0x343ca413f8372 0xec22283cf879e 0x10143ce873e8f33) (w 0x16d42db843f0316 0x1e6426280030fa2 0x33c06680c70236 0x178c2ef83ad075e)))) (q (q (q (w 0x14bc29685dd0bc2 0x1e8451384a1161a 0x11d413b87e10f1a 0x62c379873e8f3b) (w 0x107406683250e7f 0x14b458687bf0232 0x1f2c52982b70a5e 0x9dc3a187550d26)) (q (w 0x2f9e04d81b908ea 0x2c341d680c7079d 0x17842ee803b0942 0x10745da43cf8bc6) (w 0x14b43df8119023a 0x1ee43c082b70a5e 0x17842f183cf0f5e 0xec0dc847517ce))) (q (q (w 0x3a25dac09b0882 0x46408e818b0dfa 0xf3c3a140e982be 0x3a429787cb0ede) (w 0x57c5da82d505c2 0x16d42db84410002 0x1ef43e984c50992 0x1bf623a82770f3a)) (q (w 0x9dc1528bdd0f7d 0x219c4548a368f3b 0x1b2a5dac6a311ca 0x28241d18439086e) (w 0x1b3c5c5838297bb 0xa2c40a8bdd14ae 0xb2c34e869f0512 0x3644aa881585da))))) (q (q (q (q (w 0x131426488a3077e 0x1a8c5da87bd1052 0x26e44db886911ce 0x11d45c0813f0dfa) (w 0x1e84414413f8372 0x24325eec8a31717 0x24225f3c4ed09ce 0x2f9c4cc8be989fe)) (q (w 0x28e448d413f827e 0x28da5f5c8291146 0x1f843d084a10bfa 0x248c35184e717d6) (w 0x24bc46288471112 0x11d409f89271262 0x4fe13b8b8117c6 0xefc06c8815129d))) (q (q (w 0x20a426284c91146 0x11ec42e88db0f7a 0x195a40ac6a31312 0x28de36586cf0686) (w 0x13125f1c6230f31 0x4745f18beb86e6 0x17842f1852f0a5a 0x20543c687a10bba)) (q (w 0x20564c4847b10b6 0x20545f6c4f3120d 0x24844c589871326 0x9dc5c0813f132a) (w 0x205651c8932827f 0x2fc64148bef9146 0x2fce2ee85e30f31 0x1e8414186170f31)))) (q (q (q (w 0x4745f58bf597e6 0x14bc29683ad0752 0x2fc43f0878d0942 0x24ec351847509ce) (w 0x24fc4258947127a 0x4fc4a489391232 0x191c114413f9702 0x97c202820717e3)) (q (w 0x2a34383838f0646 0x131c1c183871572 0x62c07487390e76 0x16dc0c2841d087e) (w 0x46c3de87d30b6a 0x4e408f44c78232 0x1b5a056c15f015a 0x1bac39941399052))) (q (q (w 0x5943d0811f04f2 0x59626284c917e6 0xea406780c706e6 0x2c34297852d07d2) (w 0x1f843c68b330942 0x259423a84e70272 0x214c44a893512ce 0x4fc4b4896312e6)) (q (w 0x2aec318413f9702 0x4fa55cc7810fd6 0x2ed209fc5f70dc2 0x17de4db89270372) (w 0x13142968445079d 0xab43a1878d144e 0x11cc41588290ede 0x1bf449843cf84ee)))))) (q (q (q (q (q (w 0xf3e1e786db1372 0xeb41d480a517e9 0x2c3426284c90a5a 0x1dbc156878d0942) (w 0x212c36d882b1052 0x11cc1e789491232 0xb8448543cf97ce 0x139c0dc882917be)) (q (w 0x2384492893d0db6 0x26bc4d28863114a 0x2f921e7c473079e 0x6e423a882917d2) (w 0x24ec4cc86db0d46 0x268c4d08923132e 0x13121e7cb81079e 0x14b408e8be317da))) (q (q (w 0x17742f085e30a5e 0x20a415687430f1a 0x1b6c23d82771056 0x262c4c489871272) (w 0xf3c4ca892110b6 0x31c0b243cf9702 0x14b41f483a9019e 0x2ccc5a38b0d0a5e)) (q (w 0x20ac3f0878d055a 0x139c36d813908ea 0x225449a896712ca 0x25a44b1897310a6) (w 0x18844da41659702 0x2ed631089aa90b7 0x9dc3d04be5924a 0x2fd45f9891917ef)))) (q (q (q (w 0x2fd65e8899e97e7 0x2941c783ad17e5 0x289c251852d0942 0x18844c840a58f1a) (w 0x2945fcc92117e7 0x2fd423d84c50992 0x20a43b782ad17ca 0x27445de86db1056)) (q (w 0x2965c08165079e 0x5962ee85df1789 0xb5415c81c70f39 0xd8c1c783cf92aa) (w 0x294c3ac82b70a5a 0x13140b287550d26 0x9dc2fb876d0f7a 0x2394493893f0372))) (q (q (w 0x11cc1a388a910ce 0x2fee06688fc978b 0x24aa5fec4730946 0x17742ef89290ce6) (w 0x1d545298bfc97ff 0x11cc13b86fd17fe 0x128c07e88fe97fb 0x250433989429803)) (q (w 0x2fc2601c5dd0bbe 0x1c242028261036e 0x91437589df0f36 0x1d5414182fb0606) (w 0x46408e838f083a 0x294c3c0852f0a5a 0x57c60087af0f6a 0x13242da85b70882))))) (q (q (q (q (w 0x11cc3de87d3098a 0xbee464888d1096 0x1e8413e8a151265 0x2ff448c8c0305f6) (w 0x26a217dc473178a 0x17742ef89a70ce6 0x71c3b982b88607 0xea44a982d50f3a)) (q (w 0x1ebc3af84a106c6 0xc0e18187410d26 0x249449e81b904ee 0xbec43188a511c2) (w 0x242217dc34708e6 0x2f0a3cdc4a3019a 0x1ebc3a085dd0bbe 0x24ec23a82770f36))) (q (q (w 0x263a17dc2fb132e 0x17742ef898d0ce6 0xd8c380894e8f3b 0x9dc3ce87550eae) (w 0x26244c3893908f6 0x20ec4db42fb85f6 0x2682380c4e509ce 0x1c0627287011076)) (q (w 0x1c044c58bed130d 0x5943d042fb85f6 0xb8c13b86ad1012 0x1ed649389b5127e) (w 0x2ffa5e1c6211251 0xb640744bc58dfa 0x2d5c56e84c90a5e 0x201c3ab87590b6e)))) (q (q (q (w 0x2f143a087550fa2 0x9dc23986fd125a 0x1ab45ef880881d3 0x2f160dc82e30dfb) (w 0x229447089251356 0x11cc0748bed90c6 0x2fc6310894481d3 0x1ed40748bfd9232)) (q (w 0x11d437e40e988e6 0x265c49d82e30372 0x248c42f88dd1142 0x1e82074c0e9133e) (w 0xb8c35688090f3a 0x24e44c8847b04ee 0x3a44908989130e 0x1e2a074c2fb13a2))) (q (q (w 0x238c00c8015002e 0xd8c1d483ce85f7 0x1d043d7875f0942 0x17dc0dc876d02ca) (w 0x22a443388e5124e 0xc0a0b2c277068e 0x229447089250372 0x11cc0b2856d10c6)) (q (w 0x1e6a0b2c277068e 0x11d45e387410f5e 0x9dc3808165132e 0x22845e24165979a) (w 0x267c491885f11ba 0xc0e23a87b50ada 0xc0c4cb847317d9 0x2f240b289d1179a)))))))) (q (q (q (q (q (q (q (w 0x19cc4b640e981d2 0x5962ee85df12d6 0x2b439a87a908bd 0x128429783e9075e) (w 0x1d543d787591666 0x258c4b384750e82 0x285458040ad8882 0x13242da85b7015a)) (q (w 0x11d43de87d3098a 0x25942b6896309ce 0x2b60b2896712d2 0x128c0b2c0cd1205) (w 0x259c23a80ad0fc2 0x25a44b1896509ce 0xc0e310896e815b 0x29407480ad1269))) (q (q (w 0x1b32052c13f068e 0x157c056c65714ae 0x2552074ca370ac2 0x1e844148a451146) (w 0x9dc07489b30bbe 0x26dc43488e7127e 0x16ea09fc6a51372 0x3a21e7c09b0132)) (q (w 0xd2c4ac8851119e 0x157e2ef86a51472 0x21f447d80e9138d 0x177c352855f0bef) (w 0x1bf651c895c8abf 0x1a942af89cd0696 0xb4c16a84c68abf 0xbe415387bf01fa)))) (q (q (q (w 0x11ec297852d0b6e 0x41e781b904ee 0x1d5c3ac803b0992 0x1cdc50287d10ebe) (w 0x157c3a087550f42 0x2f8a263c27708f6 0x14bc2968001023a 0xab43c684c50992)) (q (w 0x177423d882b1052 0x17da2afc5e30bc2 0x1a942ef855f0db6 0x1b940e2870e8e03) (w 0xe1456f825f151a 0x2aec1828323064a 0x46408e838f0bee 0x10740c2815f0002))) (q (q (w 0x14bc29686db0882 0xf3c2da85b70992 0x1d64414877d0076 0x1d0c50287d10eae) (w 0x1c043a087550f42 0x613b847b0d4a 0x7cc415855f0e85 0x131c00089cd02bf)) (q (w 0x24aa000c27708f6 0x1a942ef81c581d2 0x2a4a220c849118e 0x449788c71092) (w 0x177c07489428003 0xb2a263c8cb109a 0xd2c40a470181b2 0xbb4165470f8d4a))))) (q (q (q (q (w 0x9f406c89330f37 0xab43a184c904e6 0x131c38781f31056 0x1a940008949128e) (w 0x157c0f9400188f6 0x177c35285f7068e 0x28e44af44418882 0x157e35289171642)) (q (w 0x157a387c6171381 0x1e843ab88290db6 0x11ec13b84410eaa 0x81c1264441868e) (w 0x1bac38a870904c2 0x38449b83c10786 0xb3447f851f0386 0x3a417689430d6a))) (q (q (w 0x232c425884d0d4a 0x46406c88c9111a 0x14b42da852f083a 0xa0c13e82851266) (w 0x1f5c26284c904e6 0x20bc15687430f1a 0x131c4158829105a 0x11044a4891903e6)) (q (w 0x3861a3847b0d4a 0x24bc4e6827702bd 0x41a380e1128e 0x2e2a000c47b027e) (w 0xad400040e184fa 0x1bbc38d40018d4a 0x71c071832701a6 0xae415d87bf054a)))) (q (q (q (w 0x29144a9834b05aa 0x2cf43a1847d08fe 0x177c5f0882b0ec6 0x6e413b80e91352) (w 0x2494471893d135a 0x26bc43188a510ca 0x635284990002 0x4fe4518a3912a1)) (q (w 0x34c07e81010b6d 0x71c19386e50e32 0xae415d87bf054a 0x29144a8834b05aa) (w 0x1d0c3eb84830902 0x20ac4178763167a 0x3a44ce85df027e 0x24ec4cc81b904ee))) (q (q (w 0x217c46f88a1132e 0x21844d189a11246 0x12645c086a50002 0x23cc07489c28003) (w 0x2d5a080c6a710ea 0x40409fc2e30dc6 0x21240e2415f8bbe 0x177c353815f118e)) (q (w 0x57c35385f682bf 0x2d5a0afcb810bbe 0x1e8409c41c585c6 0x24c2126c27708f6) (w 0x201c12689cb038a 0x71613b847b0e82 0x9361a7834d0e25 0x2e040af81c517c9)))))) (q (q (q (q (q (w 0x27320afcbf517fa 0x251c4e4892f027e 0x2945c0800102be 0xf82000c5a905ea) (w 0xd2c15d40a588ae 0x1f2c55d8304827f 0x228c37e415f8efa 0x98617186ac838b)) (q (w 0x15f422c817f0b5d 0x6141c244419636 0x131e025844a88ff 0x157e47488ad0e25) (w 0x144459b88f31525 0x188c4c084870d4e 0x17de31086a714f6 0x17dc3108a7d1391))) (q (q (w 0x131c2d745f78002 0x144458d857d02fe 0x187c309891f1252 0x231c3538a7b125a) (w 0x131e00085f7125e 0x1baa074c6a701d1 0x13fc56844838906 0x1eba377c8fd0bef)) (q (w 0x248423a86ef1532 0x23f2377c9250ae2 0x25d238cca2f15ba 0x1ac428c879d8c46) (w 0x1c223d4c7a108ea 0x30c37585b508ba 0xf3c44e890712ea 0x3344428bde8f6b)))) (q (q (q (w 0x139428c83cf0f6a 0x1a342f185e10d62 0x28c441787d71052 0xc941938277054a) (w 0x1ea441587630f7e 0x1ea60dc882904ee 0x14644838b1d1209 0xb4c17086b509ca)) (q (w 0x1ea6415876f0f52 0x14643dac62312f1 0x11e437248158d62 0x1ea440a486588ee) (w 0x1ea42b888148f53 0x107421f84048f53 0x1cec3cf818b0b72 0x177c2f18245001a))) (q (q (w 0x46408e811b0726 0xe4e2fb852f0a5a 0x26ac23a85710e86 0x10764c88873116a) (w 0x20ac3b782770f52 0x20bc3eb88290f1a 0x1ea4351841c8f53 0x20bc3b7878d0fae)) (q (w 0x107613b882b1052 0x1a8c4518a39129d 0x33452885f68f53 0x205451488b2902b) (w 0x2052459c6b505a6 0x2d2c48248e385c2 0x139428c88e3177e 0xa8a459c1b91166))))) (q (q (q (q (w 0x1e0415b852f05f2 0x3342fb87af0f72 0xbe623a827705c2 0x1a8c3d484751165) (w 0xd341a7827705ea 0xbe448947a98db6 0x1ea636d87a91322 0x1ea44d586a317c1)) (q (w 0xeb453c89788f53 0xa943b38a530952 0x6e427f82e1019a 0x1a8c2b882771216) (w 0x1ea42b889891356 0x1f5c1c9441d883a 0x20bc3b787430f1a 0x22e413b882b1052))) (q (q (w 0xe4e2b8847510ee 0xe4c36d82f91229 0x10744c989ad0ae2 0xbe431086ee85f3) (w 0xbe626380010dde 0x9dc0dc88e3122d 0x26bc4ca84751262 0x243217cc4c705f2)) (q (w 0x334486439385c2 0x6e41c98277054a 0x33415a84a2883b 0x10743b38a53121a) (w 0x20c220ec9270d46 0x10744db46ef8eb6 0xbe44c589a508ea 0xbe4493885b098e)))) (q (q (q (w 0x47421f8bd285f3 0x14bc29685b5075e 0x12842f085e30bbe 0x1dbc3a1878d0fae) (w 0x11d44158829105e 0x15c4446884b0dae 0x1b943d1845e883b 0xea41d783ad087e)) (q (w 0x1f5c250852d0b6a 0x20a4417876f0f1a 0xa1414184751056 0x12841d68936850b) (w 0x1f2c35a876f0a32 0x1b6c17f852f05da 0x107413e8933050a 0x11d42b8888d1096))) (q (q (w 0x1a8c49c893f127a 0x251c5f886a3056a 0x131c17c89491232 0x293454440018002) (w 0x10e4169806f0546 0x12cc35a80c102aa 0x1a8c4418513141e 0x2b5a142c23d0646)) (q (w 0x10e41dc806f072e 0x220c25b84bb0a3e 0x8f424486a30a9a 0xbfe05a88aa85f3) (w 0x5540378a090a7e 0x12244418b6b05f2 0x153436786cb047a 0x1bbc18342f98d46))))))) (q (q (q (q (w 0x2adc526811303e6 0x1b3c19188df114e 0x10b220ec6a30a9a 0x273c573443f88a2) (w 0x18c20e8a0f050a 0x1b3c365823d05f2 0x9dc17a84890a9a 0x195c36640638d46)) (q (w 0x15442a980ac850b 0x236c54140ad946e 0x2da429d441d90ba 0x1072263c6cf0d96) (w 0xb84483441d8d46 0x18e031841c8ddf 0x18c47d82f91329 0xaec37e406385ea))) (q (q (w 0x2454352827701fa 0xe0c176895c883b 0x61420e83470696 0x1efc15283230b6e) (w 0x20bc3b18b3d0fae 0xad40dc82771056 0x71449789930d4a 0x24520e2c9930d4a)) (q (w 0x71649781c505c2 0x7142ba8a7b1341 0x18c4c989cd0d4a 0x231c54140638002) (w 0x1a9c2a684891106 0x14fc17f84ba838b 0xd0c52b8a090872 0xbfe0dc87be856b)))) (q (q (q (w 0x153444188f31505 0x71431084890d4e 0x10763108920838b 0x27220e2c1c517f1) (w 0x229e49787a98c42 0x22ae00c80150081 0x229a459c1750709 0x18e0008063038a)) (q (w 0x9dc19380cf0545 0x273e2398742838b 0x231c518c6a31505 0x11cc2644a379092) (w 0x11dc2f3874294a3 0x2aee28c83f89513 0x33435188451505 0x17c0dc8ad1854a))) (w 0x20ac3b182770d9e 0x2b5e3518a370dae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9371954915619025944635),(1,3383639),(6,15089733908562725355524),(10,927837191354343568),(11,927837191689978000),(12,927848737300267152),(16,963876983758012502),(20,193137688850243785514731831302),(30,106663500726409),(31,873787398286360708),(32,873790147803627652),(33,896322989347455108),(36,145140367032329),(37,11275468937),(38,13422952585),(42,20737663036),(43,3219739),(46,15089778950057228369924),(47,16711917713),(49,628941246001536107334693511221),(63,14794640053176776130566),(67,873787398823231620),(68,873794545850138756),(69,932351786366419076),(73,113261375897733),(74,14832844945),(82,117661167575234),(86,9335151508813425803396),(94,837767947586076827),(104,10182836931263069331474),(105,10182981046451145187346),(106,10470203538),(107,14228357269),(112,1724932538856071223),(116,1139539912636366980),(117,10256777031044749778962),(118,10256777044239291965458),(123,100066162565266),(124,117658348609682),(125,117659959222418),(128,1139547059461750890),(129,28413003779760660815593492),(131,1035941177416278213),(156,27918327902),(159,93696436758871651297673238),(162,15495535255487798001684),(175,4683302148164747874172463977097869418901323780),(178,837716263827841045),(197,1297054836638056472),(198,116560783286356),(202,123156108132508),(207,126034132481866612198375459),(223,11544076450),(224,11544101029),(226,11363577187812761837597),(231,2089281327771555914135819929124868),(232,10846928735012546469922),(233,10847144907794660253730),(234,1058466323385409690),(235,3416445),(244,819750800968704162),(245,1035923583082487970),(246,1035927981531660455),(247,1035927981531652258),(249,1720444883154165822),(276,128452353101016640017219620),(278,1400997),(289,11437233557518980358191),(290,14499438098204019703812),(294,21103076649220553042591711637287256068),(300,927846537807249552),(304,1693419986250801193),(305,169881123831858),(322,76473561160182542556594308),(335,3252519),(342,3449175),(343,3416373),(345,1148521271623344282),(346,2821376422587141560574169505836752675401760900),(347,3547445),(354,14832246870),(366,100066833408057),(380,9335174018015067324560),(381,981897980142665818),(382,169328549183493),(383,11363464597822077575209),(385,136351924568105),(426,3137917),(441,23019380830),(457,1008859096914763817),(472,11953868503918762827842),(476,112163609419970),(477,116561924366530),(478,116561924391109),(486,12027664488512367419458),(487,1585320401457315857),(496,963883583378350274),(497,1035941177416278210),(498,1035945575865450695),(499,1035945575865442498),(502,8191322758109673889942),(526,116559507824724),(532,15827792847988184399940),(534,128656686538949),(543,128657827389637),(544,76775312950217184135258313),(549,1004421478052601992),(559,1513254010252525640),(563,3481963),(567,1008921229322191048),(575,104466222546977),(577,119989245278008415965200388),(578,123313754401981196552126482),(608,767549121555991691221352726566),(611,626471412544744192534293643396),(644,136354475868249),(687,4665206772184756009858194104090628),(691,14967087249),(702,1040449725718405270),(724,1144037465621479638),(726,9371954918370892693679),(735,1053937981860438183),(742,1062973221681627297),(749,16711606451),(756,9731776569),(762,128658297348243),(763,12544222866021097578521),(774,102761941686060351771320343),(796,3449189),(797,8670992136225057816730),(811,9335119983611806351492),(812,1139544858761109636),(828,102761941686060354120359961),(829,3449113),(841,237501088940082),(881,25301082206),(882,14351864145614343290884),(883,93694961032856003525623833),(884,102816686727318),(885,14647012050793696116740),(886,9408681751339450286230),(887,954809304316551209),(888,1697905443735224388),(889,14794631044877875544068),(890,6752301044235833753640),(891,9187532510326904512532),(892,1121530462130856105),(893,210015244394575),(894,1135044011670601782),(895,16644186215),(896,855785096552529943),(897,3252489),(898,572023679438487608),(899,14499483139698522718212),(900,14610163604140780027908),(901,130869835760325128897200163),(902,14942204997467551956996),(903,139653412798505),(904,3121495),(905,1582216129875072045039775274549252),(906,14610172612439680614406),(907,15237289854452420132902),(908,15532915181327200198696),(910,14093884482798926389303),(912,3252503),(916,13422960743),(917,15839387824),(918,3547417),(919,3186971),(920,1139541008322789508),(923,233103042428978),(927,188180185373013794954013704196),(928,227055728476210),(929,231453774987314),(931,136903493492920),(932,557140121031371536258101895318),(933,1121530462735081656),(934,139100771770522),(935,3219755),(936,8302007728900203421846),(938,235302065684530),(939,3514711),(940,3514715),(941,3547451),(942,16711950549),(944,1099002567986733239),(945,3449141),(946,2924853),(948,27717001278),(949,3121505),(951,3449173),(953,3547447),(956,15839396015),(957,3416379),(960,3383643),(964,104466222612649),(965,981891382267494490),(966,3416411),(967,2711877),(971,3456755716564354659121853792878012350811127812),(972,252562438029986288850331385860),(973,1121500773102272662),(974,116561655005225),(976,229254751731762),(980,138555109113897),(982,873800593164091450),(984,12654745688531666354198),(985,230905831325756),(986,119860189937705),(987,12580949705037439189012),(989,210015244476503),(991,11363464597822077575204),(993,873790697559441448),(995,1035934577795940454),(996,106663500726296),(998,106663500726324),(999,93091900048575593386844185),(1003,3514721),(1004,900826588974825544),(1006,3416421),(1007,15503335550),(1008,3416405),(1010,3449191),(1011,3481959),(1013,3383659),(1014,3416427),(1016,8523251548799699968169),(1018,1053948976305422442),(1019,1144020968852832382),(1020,1116999371088609400),(1021,1008912980031717472),(1022,1135013769598091388),(1023,873798394140835894),(1024,954869784503271508),(1025,463922444504834121),(1026,8523395679381676687504),(1029,139104597401788),(1030,11363757331797856657449),(1031,3121493),(1033,232759326963731764562383650841),(1034,240186060320548843008305692697),(1036,103367622112502831380881433),(1037,136354475982937),(1042,15033704603),(1043,67707741978670179422249049),(1050,3121461),(1052,123159664599129),(1053,16980582616),(1054,999917878962200774),(1057,109414226051216),(1063,8302025743849005646031),(1069,136354475016233),(1074,14351949740946371952644),(1085,139102181236912),(1088,127003324817517),(1089,1098999269653364869),(1091,7932955736791659724947),(1093,9002984002601856041117),(1095,93094003288151669502033961),(1097,12654718666383810674710),(1099,122609909031058),(1101,1099007515990450354),(1103,628941248031083332740756684932),(1105,1720444882952609847),(1107,138555109474428),(1109,62266099929281262238433412),(1111,1144042956669296749),(1113,1004407183126167711),(1115,65289927305004255789858948),(1117,1017911384065999011),(1119,123160268906652),(1137,240186060320535330559552159769),(1255,1896069325031907378),(1256,1117015867253227609),(1257,1040440377856123049),(1258,8523413693780588945577),(1259,1040455772025462947),(1260,100067571908759),(1261,12544182333624451112980),(1262,2892117),(1263,14462598659850004201478),(1264,1582191371073917402547305542893572),(1265,8523395679932775022793),(1266,210015244214327),(1267,3383607),(1268,1541626551262151142884897198227460),(1269,1062978719374139562),(1270,936859236700323909),(1271,76473302905766062459060356),(1272,9335047917222749143172),(1273,2810197),(1274,1099007517198532786),(1275,15384854804241291034644),(1276,1531272257522442260),(1277,93694961032856553415655449),(1278,1008898681950609445),(1279,846779546229530778),(1280,8191345281055680061587),(1281,123151745458197),(1282,29622150964808873643917362),(1283,1933457),(1284,139104597156043),(1285,199018785882154),(1286,121510263562434),(1287,1121517267924459668),(1288,3121515),(1289,199019994112074),(1290,17114579127),(1291,1121518367436087446),(1292,14499586716991722930180),(1293,228706539470904),(1294,11363757331797856657444),(1295,9187518998432269516950),(1296,136905574064343),(1297,3088693),(1298,968391031363518614),(1299,1531273906991308805),(1300,136905573990583),(1301,1040435979809480854),(1302,1040455773166575782),(1303,3449209),(1304,1139547609620414596),(1305,103365905473687),(1306,3383611),(1307,1139547609620611112),(1308,16712106167),(1309,16980582583),(1310,16711614643),(1311,13423149159),(1312,11275477095),(1313,9408825884121859932310),(1314,16711852215),(1315,3383679),(1316,126457260343398),(1317,25301082174),(1318,1139547604654219327),(1319,2793781),(1320,12617996333166656921622),(1321,3514709),(1322,210564597612600),(1323,1139522868595523716),(1324,15436677288),(1325,4464508429339667660820),(1326,8080529691030267969683),(1327,16712106153),(1328,101166412513416),(1329,136900540416136),(1330,896321341758038160),(1331,1558298803491758106),(1332,9335151509363181617284),(1333,8523395679932774949014),(1334,1013431976446206112),(1335,1720444883154198590),(1336,16711876819),(1337,3514649),(1338,1612347497383510054),(1339,1724931989905801248),(1340,136905573982409),(1341,136905573982421),(1342,16711868629),(1343,139104597278877),(1344,1121500773169422486),(1345,1139544860841345156),(1346,13422862377),(1347,227057674731582),(1348,1896074272699867186),(1349,3088737),(1350,14351918195407746891782),(1351,136903627808952),(1352,3121529),(1353,139102516281476),(1354,16711876821),(1355,242664660703714292890232872985),(1356,27717001310),(1357,70730351788226115544768659),(1358,20737679454),(1359,210015244525647),(1360,139649252049017),(1361,71637488901824698408632452),(1362,855784546461098150),(1363,8523224525002375504008),(1364,1040432131049070728),(1365,1053942376752324662),(1366,96767761162297),(1367,227057674444855),(1368,572025876179804215),(1369,16643981411),(1370,1139527816330739844),(1371,999920078253891738),(1372,562164416901793930257322160461637841108996),(1373,9187446936989941137544),(1374,93090424327065744601137177),(1375,1148497627693129753),(1376,25502392427),(1377,103366958029716727928602697),(1378,104465417109565),(1379,96767761178685),(1380,12654736681332277395476),(1381,13422960761),(1382,1013429227599569017),(1383,1013429222901751894),(1384,51180409903909318545202238309007769636),(1385,12544182334724164198425),(1386,12544439040452814610485),(1387,344407131987671749965536679737756498722869),(1388,25569517662),(1389,1040411236636237849),(1390,1693419986250801177),(1391,14315015698961427202052),(1392,15705358435),(1393,1711482219422261308),(1394,69827377856606),(1396,8191322758108935610527),(1397,9150512897751291920504),(1398,896368328770778159954463834154),(1399,93694961005834405559975961),(1400,11437814571349269856278),(1401,1121493075581239432),(1402,103366625961301252495564825),(1403,208915598762044),(1404,207271901921405),(1405,128657424261157),(1406,1724210337328127398455371941068804),(1407,210015244525655),(1408,102266795630643),(1409,101166076797049),(1410,579423041849166354041907200154),(1411,1139544861244612796),(1412,16644636817),(1413,127006882062499),(1414,1531272257656758292),(1415,9187302805307043135638),(1416,136905573408841),(1417,1531272257656758340),(1418,103365905481791),(1419,210019539738718),(1420,9408960993205829689429),(1421,1040453574143418569),(1423,103064394506397596007194649),(1424,103366625961301253300871193),(1425,1531277205727518793),(1426,3088727),(1427,25703718972),(1428,93090424309049696622772249),(1429,12544439040452814610457),(1430,93090424309049696622813209),(1431,1544788004810981408),(1432,126458199482454),(1434,79722713653273),(1435,1098997070630109317),(1436,140204713124055),(1437,2810167),(1438,3449143),(1439,3137847),(1440,1121530462063894712),(1441,1121523315238314129),(1442,126458064961609),(1443,1531277205459083332),(1444,1878049428830044233),(1446,2892119),(1447,17114824849),(1448,208915598368821),(1449,140204444147857),(1450,1715930838837510186),(1452,9335065932720770252932),(1453,28186763358),(1454,9335047913924214259844),(1455,17113948233),(1456,562090067762867631467000905860),(1457,103366367679854926216224793),(1458,15495828025202067570717),(1459,36573474427592990593056790),(1462,11437260581316170539046),(1463,11585127268431583174682),(1464,8523251547150365376681),(1465,126458065264724),(1466,963886876610732116),(1467,981901272838471763),(1468,16711614553),(1469,4612231013361833705528),(1470,68010268694084402667577494),(1471,12987232960764153888848),(1472,1144037465285902431),(1473,981902375034560607),(1474,7969961829224622350486),(1475,8670825501939333480611),(1476,136903627710648),(1478,1004407182857732255),(1479,139104597409979),(1480,8523409190181431484612),(1481,2842965),(1482,954810955395948567),(1483,855787295844130979),(1484,12617996334815991488534),(1485,855786745484361789),(1486,8670825501939333480623),(1487,12618144953603694714950),(1488,1720444883153903647),(1489,208915598319645),(1490,140202833797310),(1491,1067482314773233796),(1492,1013431976714674336),(1493,963886874597425235),(1494,8228103644170304241823),(1495,7010609527555859161247),(1496,102265856663610),(1497,25301065835),(1498,136354072313897),(1499,116561655308372),(1500,855787295642722459),(1501,8043735249083731468372),(1502,139654621102206),(1504,210015244181551),(1505,126455112474726),(1508,8265123247402617921620),(1509,981902373021278260),(1511,119858042708058),(1512,117659019452502),(1514,11275280436),(1515,126458065084500),(1516,136354877866025),(1517,1531272257522516045),(1518,38387010757986372278476850),(1523,123151275712597),(1524,963823652544626773),(1525,4685896381471549702214),(1527,115461603350693927916625972),(1529,136353669611561),(1531,1878054926186668085),(1533,756651470199521301),(1534,16644374580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2268531,get4 s2268531 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2268531 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b5c17fc32305fd 0x28dc36b882b0ec6 0x27c4066884495af 0xc8c1a0805f0546) (w 0x2b9e35186cd0d96 0x28da58ec55314fd 0x9dc5684b338372 0x1efc19186cf00be)) (q (w 0x2b46351882b0ec6 0x21143ec80cd13f1 0xbb435a84e50a32 0x44009886110a2) (w 0x1d9c4f88a53001e 0x1b343658ae70682 0xbb44804ae78d46 0x8dc42289f09697))) (q (q (w 0x3343678b4b0702 0x9dc3df82a50646 0x1c8c0764b578d46 0x238c085807f08f2) (w 0x224446684ff019a 0xe141768b4b030a 0x1b244f882370702 0x1b262ef899c80ff)) (q (w 0x131c238848f0e82 0x1a8c58e865700fe 0x28e4428407f95ce 0x1d7c3b38a7300fe) (w 0x1a8c13b8ae716ae 0x27941a3834d149a 0x15d45998ad10db2 0x2b5c2b5857b0af2)))) (q (q (q (w 0x1a8c359407f946e 0x1fe03f82d30e47 0x16d251bc4fd0d59 0xe9c2504a4d8df6) (w 0x31c52d43a788ee 0x2b7c1d386eb08f2 0x15e41a68a8d0e2a 0x1f8436b86d90af6)) (q (w 0xabc0e28807148e 0x2b4627e86ad1012 0x2a3456f83af0951 0x21941d78ade95af) (w 0x20243f08a5b0952 0x6d45684ae78d5a 0x222442388c50376 0x2b445fd82a495a3))) (q (q (w 0x13f43568809055e 0x244a568c277125a 0x1d8c58ec2a5019a 0x2c72599c2771056) (w 0x2ccc36c4b1d84ee 0x13fc4894b578372 0x11e4076810a96d3 0x1c8456b88e30312)) (q (w 0x1b42076c0cd0e2a 0x270c2068a570ca2 0x14e40898309040a 0x88419289f10a76) (w 0x294c539891301da 0x2c743af8767146a 0x15e42ba899f091e 0x21d443982770ad6))))) (q (q (q (q (w 0x3b647888b511e6 0x1b5a390c5df1385 0x2da40dc8b3301da 0x2d5c1a7834b069a) (w 0x3b603f8ad10c42 0x22aa471c3ad0949 0x244a568c1e507be 0x1fc58ec2e305c2)) (q (w 0x187c48f4b3381da 0x2da617288fc96af 0x1fc0768b33125a 0xa2414587f680ff) (w 0x23ec43e8a8281db 0x24c431089cb0d46 0x2dae23989a29667 0x18c000807f1665))) (q (q (w 0x1bac1d38ade80ff 0xe0a599ca8d0e2a 0xbb42bc86fb16fe 0xd2c1a6895d15ae) (w 0x23d445c8347069e 0x294c3eb86d910ee 0xa943af8767148e 0x33417084ff04ee)) (q (w 0x6e419283270646 0x5fc22888aa8df7 0x26fc29f853b03ca 0xd1430b81590296) (w 0xe0c1c38235049e 0xb2c06c810b030a 0x28e434b86990592 0xd1c1a5895d05da)))) (q (q (q (w 0xb8447b887905ea 0x1d7c52384ff0db2 0x1bec151876714e6 0x9dc17086211392) (w 0x11e41224235819a 0x8d448a46fb88ee 0x18c03f892f139a 0x28c442d40638002)) (q (w 0x26dc49388e710d2 0x2942031c00100c6 0x178c50c407f8aea 0x2b7c1d38244846b) (w 0x2a0a1d3c0cb018a 0x216e35188cb109a 0x251243cc5df1285 0x216e4a38bd510b6))) (q (q (w 0x1b3c24482b5098d 0xad6353854d0d96 0x6000806310b5 0x244a031c5791499) (w 0xca415180cd146e 0x2074517876304ee 0x2d42263cb1d16a2 0x2866404885b83ae)) (q (w 0x286435685051219 0x131e26389b505c6 0x13f45a887191039 0x131e2638927125a) (w 0x2d4440e87631019 0x15d45c489088e33 0x2414067818b0b6e 0x1ce40dc8623054e)))))) (q (q (q (q (q (w 0x18c4608885151a 0xd341a782770652 0x205c523881d0ec6 0xb4c5a888210fae) (w 0xb4c5bc871905c2 0x2fec15147398e32 0x6d437d4a3184ee 0xba406685f7054e)) (q (w 0x18c54689df0eea 0x211c46286ab04ee 0x13fc47e47759112 0x1f5c39c8a310eea) (w 0x20843b78763148e 0xca45a8881d102e 0x1ce61a6834b069e 0x2d423bac58517d5))) (q (q (w 0x33415182b71046 0xe4c13b8329121a 0x42638739124e 0x11e406384a28727) (w 0x1ce606782a6898f 0x205a411c2d30d71 0x28c65a888478ed2 0x28c2526c85b1051)) (q (w 0x245a1c9c0010726 0x24c438c8b7f85c2 0x22d21c9c0010726 0x13c45b34b8b8c42) (w 0x1d9c539810c96cf 0x2f1631088f0977f 0x1ad25e3c5131211 0x1a2a5e6c2ed0d4a)))) (q (q (q (w 0x2c7438c4bd384de 0x1bbc38c4b1d8002 0x2f7e56c8b508ddf 0x1a945148bc70aea) (w 0x1bbc1a582e11202 0xe4c0008719163a 0x142c50c86ac8ddf 0x24b250ccb6911fa)) (q (w 0x248448d8a19148a 0xe4c000834b0dde 0x28662858adc8ddf 0x1b6a58ec0170ff1) (w 0x5c3e14bc7949a 0x43778a3097c3 0x188452289b48ddf 0x28c41a589551316))) (q (q (w 0xe4c00086ef124e 0x24c438c80008727 0xe4c4988b7f0726 0x17443f800c8727) (w 0x2f1a202c4050f3e 0x142c47e46ef8ae2 0x28c62b886d690ff 0x2f1e40b8b7f948e)) (q (w 0x1c1a5f1c4f11345 0xd3c1a689df0c9a 0x1b64464888d1096 0x1af4031832b065a) (w 0x75c52387d70d82 0x13f440488071022 0x1f425f2c93f146e 0x277c2bc85b71532))))) (q (q (q (q (w 0x23fc27f864d0e0e 0xcac1968383030a 0x212c36086bd0646 0xd3c1a388c9111a) (w 0xd2c49982ed069a 0x8d40d9860697d7 0x2b5c1d780c5074e 0x277c3838a8d09fe)) (q (w 0x31642587070c9a 0x6ce3118b89126d 0x8d62ba893b05da 0x2fb61a583a79266) (w 0x232403180c513bd 0x13fc2db8189111a 0x2fc6311845e818b 0x2fb42da80c500b6))) (q (q (w 0x13fc0318a8d0f46 0x1dbc52387d711fe 0x207440b88210c72 0x24641a7834d17d6) (w 0x24fa02dc8c9111a 0x7245994235846a 0xaec5b680db038e 0x1b64415876f167a)) (q (w 0x15e411a893304fa 0x2324446884b0af6 0x1b04196832b00b6 0x2f944a288ff09fe) (w 0x1f320e4c93f1232 0x232c00a8019002e 0x2ccc21e8bf09667 0xbb41c1835f06c2)))) (q (q (q (w 0x1c1c3d285b7030a 0x212c46485b5084a 0x71c43284a297db 0x9f415d8b6d01fa) (w 0x109456f8bed1266 0x2cf43eb85b70b6a 0x1b6c415882f0ede 0xcb447f84ff0392)) (q (w 0x1b0435e83230656 0x16c464888d1096 0x24fc48c8be5128a 0x2f944a2805b108e) (w 0x8d436d405b927e 0x24fc5ea894517d6 0x16c47f82db1266 0xb6c1d341c99232))) (q (q (w 0x1bec1018228874f 0x193c1c384a304be 0xcac0c28109036e 0x277c1d380c50b6e) (w 0x212c1a3834f069a 0x18e416988c9111a 0x31627f80630ede 0x3140f981b31275)) (q (w 0x207440f88210fae 0x23fc49f82d30392 0x2f544a2891900b6 0xcac1968bec818b) (w 0x1b0435e82350646 0x20a441781d70fae 0x13fc16d8933018a 0x16c5ea894511fe))))))) (q (q (q (q (q (q (w 0x1afa02dc93f1232 0x109438940c58c9e 0x1af42da80630656 0x1b6c1a6834f0d82) (w 0x6ce1c98bfc8213 0x24cc09fc27d027d 0x1ad406c82d305da 0x15d449d8513142e)) (q (w 0x24ea0dbc6a50ad6 0x2fbc352857514f6 0x24e40d986a5127e 0xe4c000894900b6) (w 0xe0c17689328393 0x27ea101c3470696 0x2914499827d05b6 0x13cc2db81850406))) (q (q (w 0x6dc47f8a7d1276 0x1f5c0eb86c10646 0x20ac414882f167a 0x24fc48c81b30392) (w 0x44a4805b1272 0x1f5c1e740018726 0x1884493405b9022 0x6de0a484ba8367)) (q (w 0xb2202dc05b0d59 0x62c2db41c983c6 0x80e0bd853e83c7 0x1a82114c1190a5d) (w 0xd2c4fd42358be6 0xcae50c88fc84bf 0x14e2196c2e316d1 0x14644f142038406)))) (q (q (q (w 0xe9e23984c48727 0x16d25f2c0d914a1 0x13125f5cb510ed6 0x12245c04bed88fa) (w 0x20d41514bef890e 0x2af61708abc906b 0x12821e0c3c117d9 0x1c0c3844bed88ea)) (q (w 0x2fc62b8893c8e07 0x1af25fac1cb16d9 0x1834528476b8ed6 0x722306c2ad0ede) (w 0x188c48c41c98512 0x278a5fec93717f3 0x33425249e38a2a 0x9dc193873897ff))) (q (q (w 0x1eae02e87aa8e73 0x1b3a600c5e50f41 0x1a5c26d4c038aae 0x27c05185d6980b) (w 0x155c24384b6980f 0x159c2ec4c098d4e 0x12f22b3c09f0146 0xbc019885d0aae)) (q (w 0x159e2b38c069817 0x301e41585df0e85 0x30362ca85911155 0x2482607c5210d61) (w 0x294c3aa4c1188e6 0x1ae260ac4a51827 0x3340864c1785da 0x306e2758a509833))))) (q (q (q (q (w 0x33456e8a230545 0x1a242ec4a238a0a 0x1a9c6014689870a 0x307605980d49807) (w 0x23cc4e48a931321 0x14ba60fc62110ea 0x64c3444c2188ea 0x1a262b386d10e62)) (q (w 0x1d7c559cab30e81 0x6e44d582a508ea 0xb8406686890a8e 0x2af2344c8751226) (w 0x173c2b58913153a 0xc8c52b855b08d6 0x21d447989c90d12 0x9dc0008c1f0c42))) (q (q (w 0x9bc5ac4689868e 0xe1254ec5c9070a 0x1b4439881930d0a 0x23cc54e88f310ea) (w 0x2a761a3862110ea 0x189628d86251305 0x1efa54eca9d0f51 0xb840dc85df04c6)) (q (w 0x267c48989ab08f6 0xbd42878101056a 0x406479887504ee 0x188c4cf85151301) (w 0x2af43af8ab308e6 0x188408089911226 0x2452080c32304ee 0xb8c31289931446)))) (q (q (q (w 0x2a7419181011392 0x40613b80010d12 0x2f32131c6231209 0x13dc4cf42b58a3a) (w 0x115408346258a1a 0x1194427468989be 0xbc01984bc8f7f 0x5c00c803e909f)) (q (w 0xbfc60187a8953b 0x155c3d442ff85c2 0x291c36d856b0b9e 0x2fcc23682ff0ebe) (w 0xa943b4875e85ff 0x9dc17f80cd0372 0xbbc0fd42ff85c2 0x92c15e47a983c2))) (q (q (w 0x5b44ef4ab38576 0x17bc3fa4bcd8892 0x5dc07b4bf38bda 0xec3838bcc9807) (w 0x31619780c4979b 0x15040ac842f00dd 0x1fea60fc6970a76 0x308e4738017002a)) (q (w 0xec25c7c699171d 0x6741054c25883e 0x8bc1904247848e 0x27dc3b64c278636) (w 0x30a62768ad293ef 0x2704615c6171261 0x30be23685d8985b 0xfda618c39507cd)))))) (q (q (q (q (q (w 0x1edc2524c3388da 0x30d623984ed019a 0x2ffe23984ed17fd 0x1a4a61bc4750bed) (w 0x1a432f4c398ee6 0xbe43c54c3b80d6 0x2c84528847b1002 0x38c15d87710eae)) (q (w 0x21040098011001e 0x3c19d829085f3 0x2a143e148418022 0x30fe228853e987b) (w 0x11cc59089f30bed 0x310e4228c4189ce 0x3116430857510a2 0xd74370856b1885))) (q (q (w 0x1f341488c4510fa 0x21840098011001e 0x1a7c441885d10a2 0x205a621c8690d32) (w 0xea44f44c458e82 0x176c62149e9875e 0x24c0bc85409887 0x1b84338866f082e)) (q (w 0x1a7c00980670cc6 0x190c33087f4988f 0x20a40eb86bd1893 0x3c334887d15fe) (w 0x312e43080130022 0x312c626c6150f8d 0x4c007801110b2 0x1a7c2b48b370a3e)))) (q (q (q (w 0x19403386bb0d32 0x1b82625c8691886 0x311c3c54c4f86ba 0x15ac2ba856d10fa) (w 0x311e0098011001e 0x1842628c66f0125 0x2142160c69d0582 0x3c14387cd1882)) (q (w 0x1f0a629c0130022 0x20541778c558372 0x1f2462987cd0522 0x9cc0098011001e) (w 0x217423982d3188e 0xefc160429190d2 0x2b0c26287ff10da 0x4c008800f1642))) (q (q (w 0x2bbc4284c5389ca 0x1a7430882c10386 0xf82160c2d304e6 0x21b43fa82c10cea) (w 0x1e843b985dd0bbe 0x11ec62987bd0f8a 0x147c3c588590f92 0x1a64148854d166e)) (q (w 0x311c62182730d3e 0x440098c4b0ffa 0x28f44308869001e 0x3345648b208523) (w 0x1ffa160c47309da 0x4c34c82d71472 0x2134422800f0022 0x1a6428e8b36947b))))) (q (q (q (q (w 0x2efc1524ac98d3e 0xbc462a82a4977f 0xeb425287b9056e 0x1ac4359852110b2) (w 0x1f343e484ed019a 0x28f4564885d08e6 0x4400788610522 0xa4613986990026)) (q (w 0x212251ec27103fd 0x1acc28c8a8505e2 0xa4614886990d62 0x17862f085e30dc9) (w 0x178e308866d03d1 0x1f1a564c67118a1 0x2122621c6690c26 0x14144224c47947a))) (q (q (w 0x314651187c89897 0x314e0c0817b0639 0x311a62ac46d07f1 0x1fe401680310c42) (w 0x4c008800f0522 0xb40188a3c988f 0x315e30f8858947b 0x21a42ba80210a22)) (q (w 0x4400782910ff2 0x1a6434f8b370026 0x21842bf878a98b3 0x1b5c62c850f0a86) (w 0x2cdc0098011001e 0x316652386990d3e 0x3c14886ad0ff1 0xfca62dc0130022)))) (q (q (q (w 0x317643683d90d06 0x11cc3ec80210c26 0x21c42ef87410c3e 0x9cc019802d0ca2) (w 0xa443fc8c5b100e 0xb4c0098011001e 0xc8c62887cc98bf 0x9cc34c8c5f0d9a)) (q (w 0x316c4038c5910ba 0xa443fc8c4705a6 0x31460098011001e 0x316615286050951) (w 0x1f843d085fb0941 0x184c330886c98bf 0x4400782910ff2 0x1af432187f50026))) (q (q (w 0x20240eb8c510ffa 0x3c62382d318b6 0x2172628c0130022 0xbc27284b91896) (w 0x1fe434f86990066 0x4c008800f0522 0x1f0a628cc511897 0x21041758c5b8c42)) (q (w 0xa443fc8c470d9e 0x31440098011001e 0x317c35e48418d32 0x18843fc4c5f83ae) (w 0xa940da8ae698c3 0x1f2406280cd0f9e 0x20240eb82af0f9a 0x217442087fd0d5a)))))))) (q (q (q (q (q (q (q (w 0x20dc0118c511106 0x9cc34f8699107e 0x4400782910ff2 0x312c62382d30026) (w 0x2104621887c9083 0x4400782910ff2 0x153425d42918026 0x2b9e5e089de9083)) (q (w 0x6ec1504c438e0e 0x312e1948b7a988f 0x1e2c628c4750945 0x4c008800f0a8e) (w 0x31961728a2298c7 0x319e3c5847b10c1 0x319a634c741100d 0x4400785a30b4e))) (q (q (w 0xd9c3704c678026 0x319e5648c6718d7 0x31b60e5866910d9 0x31b442482f103f5) (w 0x9d416b82bd0386 0x4400780310f9a 0x1dcc071802d0026 0x1f242798b210f8a)) (q (w 0x16642d3886910c2 0x4400786e10ad6 0x1b82636c3670026 0x18f41904c6f8b32) (w 0x212413881f898e3 0x19a43e381ef0c36 0x1fe4046802d0062 0x21445648c6718da)))) (q (q (q (w 0x2b260098011001e 0x319e0978c710a81 0x1e1637987850665 0x1e2a073c0e70991) (w 0x1ec459048419082 0x2a4451b4c6d81c6 0x100e1c684029523 0x2ac2638c2d71089)) (q (w 0x3c3e68ab18652 0x215442880130022 0x12d2639cac910fa 0x1af263ac84f0d2e) (w 0x14746054c778c9a 0x4c008800f1002 0x15fc17c4c798d46 0x139428b88610f92))) (q (q (w 0x9f40098011001e 0x27da17cc8550696 0x33458382bb0646 0x21843e4878b01c6) (w 0x31e441d851705f2 0x21541a5827d18e2 0x3c00986a30f9a 0x297c00042f98022)) (q (w 0x21f417c885518e3 0x1ff435188511592 0x3c008801318e6 0x2cde2438b3685f3) (w 0x228c2b88bef1081 0x1f3450c8807148e 0x4c008800f0d4e 0x21f42d98033005e))))) (q (q (q (q (w 0xd2c5258adc9083 0x1a9c42e8c7b8a0a 0x4400780130f9a 0x1f3463d887c98fb) (w 0x4c008800f0ff2 0x1dc43ab881898f7 0x38c3c582bb0afe 0x220c43084710912)) (q (w 0x21a460585570a1e 0x31f463d88011082 0x21f41a5827d05be 0x4400787f90ffa) (w 0x13ac35648418026 0xb462a8a849107 0x21044224a858066 0x2b2442a8c7305f2))) (q (q (w 0x17f43d042f990a2 0xd4412187168bfb 0x219454681990336 0x279c41f88370046) (w 0xd1c089831a8333 0x122425d419b8a5e 0xcc017854d0487 0xd1c23f47178d4e)) (q (w 0x291c3eb86db0b6e 0x28642b888071022 0x1e2c2ab88690a16 0x3c35387170d9e) (w 0xa9223fc0130022 0x1ee43a082b70bf2 0x19c2b18c630f5e 0x11d4066850500ca)))) (q (q (q (w 0x3c00980110f16 0x180c15245f990ba 0x1a4c52982b7094a 0x21c42ef88418eaa) (w 0x11d42fc86d10ca2 0x4c008800f0f16 0x302e42e80cd0a0a 0x187c3098c5d0fb1)) (q (w 0xb40098011001e 0x210423980210066 0x1b4432888710bbe 0x14140098011001e) (w 0xfac22f4871819a 0x1640a085bd0222 0x6643c187a3066a 0xa945d08063044a))) (q (q (w 0x291c53987d70952 0x201c40887e1055e 0x28645118a5b1012 0x302c438854710d2) (w 0x11fc42e8505019a 0x1ff419d87c904e2 0x21f40098011001e 0x9d417c82f51592)) (q (w 0x310a0a0c85105b2 0x2e84031832f0c9a 0x1f5c36086bd1746 0x201c40881d7148e) (w 0x20dc01186ad1012 0x2112011c2d9107e 0x8e01181998a16 0xfcc12d860f03dd)))))) (q (q (q (q (q (w 0x187c3ec846d03f2 0xc4138802310d2 0xb40098011001e 0x2b2443e88510066) (w 0x14541fc40238282 0x506019802d08da 0x8963568b250995 0x37e1a980df0575)) (q (w 0xd4c15d816b0db5 0x3c0118c5a82d7 0x8e42680130022 0x212419ac2f11479) (w 0x20d435f43538c2e 0x1d8c40e86bc87d7 0xb5c06681b9054a 0xcd43e18c4904ea))) (q (q (w 0x21d43e6835310da 0x4400780130046 0x31021a9c84510a2 0x140c422447f8aea) (w 0x13fc0a088688f07 0x443c187d90f92 0x21120a0c013001e 0x5060a0886109da)) (q (w 0x12e442784890ac9 0x194019802f00ce 0x147c19a8c3c80cb 0x1aec352875d00ca) (w 0x2004008800f0026 0x4c011887506a6 0x66a033c011001e 0x1f143b982bb0f1a)))) (q (q (q (w 0x1e2c23d84c90f7a 0x38c23f88010e2e 0x4c008800f05ae 0x21142ba82750522) (w 0x4400780130f9a 0x30f20cdc4e50676 0x8428c86b305e2 0x4400780130336)) (q (w 0x214435888690d46 0x21d43518ac910fa 0x4c03387fd0046 0x66e17c800f0022) (w 0x13b4569857f163d 0x145c41d433588ea 0x1e2c3e483350042 0x1a8c0cd8c79160e))) (q (q (w 0x1f3403387fd0676 0x21f417c802310ea 0x4c008800f1592 0x140c4fc402390a2) (w 0x13b43db8ad280cf 0x6142e9419b819a 0xea4375410b8216 0xcc0178c7485f3)) (q (w 0xcc0168c5486a7 0x1c5e10c832088ff 0x2c823c1c6230f85 0x2a143e147a389da) (w 0x16f4221845e8f6f 0xa0423c87a08887 0x20ee62d87f8906f 0x5860b081630db5))))) (q (q (q (q (w 0x132a0b1c4590a71 0xc43d4483f88e6 0x24a018c023005a 0x28f4424484f88b2) (w 0x3c3e687c905c2 0x214616980130022 0x21c623d856d0991 0x18844368b711091)) (q (w 0x212601182910c26 0x21b606c83470595 0x1b823a5c6a50e95 0x132244bc519112e) (w 0x21243fc49f98afe 0x3c0188c4c9093 0x21d43c180130022 0x4c008800f18ae))) (q (q (w 0x11ec4fc403190b2 0xb2412d884e8f07 0x8c1488363142a 0x17141278386909f) (w 0x13642c883f10126 0x3c16582c901f2 0x8c1488033005a 0x17e2016c56b162e)) (q (w 0x11842e785570a8e 0xd7c42a809304ee 0x4c3e6802306ae 0x42a019c011001e) (w 0x302442e80cd18c6 0xcc16580d901f2 0x8c148802f005a 0x1f243e6803110a2)))) (q (q (q (w 0xb6009800f0022 0x215413b85fd0549 0x11cc06686e9094a 0x145442e886101f2) (w 0x2144011802d0a36 0xabc3f087cd0062 0x4c00780110f92 0x213c0bf82ca805b)) (q (w 0x8c1488363142a 0xb44128382805f 0x1ba43a6833b02ee 0x29cc404802306ae) (w 0x1ab44038a471022 0x1fe4428802f10fa 0x4c008800f0e46 0x146c066885c805b))) (q (q (w 0x6e408082ff054a 0x9dc51e87c30002 0xabc3e4802d10aa 0x1c8c3fc86ad1012) (w 0x1ff43e6802f10fa 0x21440098011001e 0x2034426402d8062 0x21443568809055e)) (q (w 0x66c430402f805a 0x146413b832910ba 0x21d435c87cd0a3e 0x4c008800f005e) (w 0xb6016803110a2 0x218403f89f315a5 0x148428c885d10d2 0x3c35c87cd0a3e))))))) (q (q (q (q (q (q (w 0x36463080130022 0x1f2401687ad0dd2 0x8c0098011001e 0x96c0f5402d8062) (w 0x3c01687c2805f 0xb651e80130022 0xb2c00788970d71 0x2124148802306c6)) (q (w 0xc4016887d06c6 0x8c0098011001e 0xcc406482a8805b 0xce1f184e28063) (w 0x24e23d856d0989 0xbac41d4101878a 0x4c008800f05da 0x4d2016c02d0046))) (q (q (w 0x5dc07c410b82ee 0x21a427988448337 0x1a9c2ab8b3710c2 0x1fe2148c4e506a6) (w 0x21a403286a50332 0x13940098011001e 0x143442240658522 0x194272847f10b2)) (q (w 0x44009802d1002 0xbbc3db4199801e 0x1940cc88750e96 0x4c008800f1002) (w 0x3e01684e50046 0x3e00781410059 0xb3a008c5210d71 0x9e4152401385d6)))) (q (q (q (w 0xd5c3f84023836a 0x1124264402d85d6 0x11b41f940658996 0x6662ba85b48283) (w 0x652148c14d0269 0x155c36542ff82a6 0x5640a6831c86a7 0x112600789ee87e3)) (q (w 0x1ba230c00f0cad 0x3c4f8406f801e 0x17160078a8288ff 0x2a4a2fcc00f14ad) (w 0x3c39845fd801e 0x1cc60078aa28caf 0x2e9a3dbc00f1569 0x3c5ac47cd801e))) (q (q (w 0x20ee0078b5c8fe3 0x2d8232cc00f0cb1 0x3c0214845801e 0x212600788b68087) (w 0x22a020c00f0081 0x3c01f408b801e 0x21e0078086807f 0x222426c00f113d)) (q (w 0x3c4554089801e 0x21460078ad0909f 0x2b242ac00f14d1 0x3c07440ad801e) (w 0xa16007828481d3 0x303242cc00f1539 0x3c60f485d801e 0x266c5fa8964801f))))) (q (q (q (q (w 0x72c071890e90c3 0x21a643082b90576 0x5c00c80150f91 0x30fc55b47c99186) (w 0x9fc37548758912 0x9c4345487d906e 0x5400c87fe912f 0x31aa44fc8cf002e)) (q (w 0x146c2e748ab8b4e 0xcfc32b48b788da 0x1b324f7c6cf0d96 0x15743f88657067a) (w 0x19b442e49ef93de 0x12441cd84db0c22 0x19b444f485d803e 0x15f458d817f0b22))) (q (q (w 0x11b45c8885d141a 0x217646783d90a2a 0x16542e8817109c1 0x2174336866b113e) (w 0x217623683d90a2a 0x120a4f8c1470269 0x56403744818902 0x144c25944838876)) (q (w 0x20ba4fcc4870d4a 0x30a44994a238eb2 0xa3c3ff4a3d9696 0x86c31f4a57851a) (w 0x130634884c094d3 0xfe2541c2ef0d65 0x1842542c3f71862 0x2e43504a938386)))) (q (q (q (w 0x1db44fd40b98176 0x159a54ec7a10177 0x2c6446f4aa38a2e 0x1a543584ab59672) (w 0x2b461cd83ba9593 0x117a3d2c7a508bd 0xbac165445f8f56 0x2b4e098831e8f57)) (q (w 0x252583c1870b6d 0x2a643ed40958a8e 0x23bc57d85df0c0e 0x23be1d688fb0c82) (w 0x23ba58bc2e11869 0x2542ea856b0ca2 0x235c50380a3013e 0x159c28e88db0a42))) (q (q (w 0x159c29088d716be 0x1f842728ad4812b 0x139435685671012 0x281e04a88f30ace) (w 0x281c46d851b1595 0x232c04a88f30ace 0x2544798567159e 0x25604a88f30bd2)) (q (w 0x28c04f8acd0ba1 0x23ea162c2c511be 0xb142b585930e0a 0x230c59a850511be) (w 0xb1455188f2858b 0x125c50042c591be 0x232e1758b708bd3 0xc82500c4950d41)))))) (q (q (q (q (q (w 0x28457c4a07834e 0xd1c36c4aa38146 0x27c35682d3070e 0x23cc46184ed0142) (w 0x25447b8aa3058a 0x2ab43604aa380be 0x20a451781d70d5a 0x17c4798aa31056)) (q (w 0x230c27680a1013e 0x25604a88f7058a 0x1ab407f89ed0949 0x28c04e88f30a4e) (w 0x230c27684bf0932 0x198447740ff88e6 0x235c56188eb0d16 0x13141df80ff0a42))) (q (q (w 0x1dbc1568a2f0992 0x230c27680a11056 0x17542b5856708e6 0x1b54051809f012a) (w 0x17542b586d7058a 0x256051809f012a 0xb1446184ed1655 0x2d2207fc8090fc2)) (q (w 0x233a477c47309da 0x23bc3de8b2116a6 0x14842ea88d70ad6 0x13b4051809f00be) (w 0x159c16284731186 0x1ab202fc09511f6 0x3fc02f88f3157e 0x23ec46182c509da)))) (q (q (q (w 0x5a4264405f812a 0x2c2207fc6db012b 0x236c2b3851d0a36 0x15fc561405f80be) (w 0xe741f1416988f6 0x159e5a188de858b 0x1af203fc4e700fd 0x15d423984c50e22)) (q (w 0xc8c59386d88e23 0x27c1c38389068e 0xbc4520409f8142 0x1aca04fc09f11df) (w 0x27c47b86a311de 0x235c37b8566813f 0x19844618623019a 0x297c59988c70d62))) (q (q (w 0x20c04080850d46 0x231a2b3c09f11d6 0x181c0d8862315e6 0x13ec1d684a10d1a) (w 0x17c47380a1013a 0x2d0c57f88de8def 0x1dbc52386f711ae 0x1af440e88170c72)) (q (w 0x23ac2b388f71102 0x27e02f88e7013e 0x236c2b3c51f1529 0x7406a46f7813e) (w 0x1b9e13a86e69103 0x1bdc46b86a51621 0xa8204fc09f11b6 0x184c37a46f78ebe))))) (q (q (q (q (w 0x23cc050809d0c42 0x286446146f5813e 0x27c479805f11ce 0x21404180811666) (w 0x198457d83f680bf 0x2bc407188df07b2 0x6c458181f90386 0x279c05180a1013a)) (q (w 0x1884463805f100e 0x187c46b861311d6 0x1bd4467809f11e6 0x15f446f40a39186) (w 0xc6246fc0d901c6 0x7e40df822d051a 0xd1c1a581c311a6 0x236c46f82bb057a))) (q (q (w 0x28c1508b290646 0x233c4618adb04ea 0x1bd446388eb11ae 0x279c31086130c3e) (w 0x17c4048807055e 0x21404f88f31666 0x274041808100c2 0x1863ef805f8142)) (q (w 0x2063af89e716d9 0x23ea041c2750579 0x1ac2042c05f169e 0x17c47d86a3156a) (w 0x21403088eb0dfe 0x1ac437f405f91b6 0x1bfa04ec6a711d6 0x1ca4475809d0a3e)))) (q (q (q (w 0x21402f806111d6 0x1860ed82c880bf 0x2c82042c48f1485 0xca435f409d8982) (w 0x33416b82a2813f 0x28e19483ea8143 0xb22260ca910d79 0x16d237ac28706da)) (q (w 0xcec36746ff8ae2 0x1f7e39687b88e53 0x264c4e6807f1341 0x213e00b884e9187) (w 0x26f212cc05f04b1 0x66a463c92d03c2 0x643e3419b816e 0x233e02f8017002a))) (q (q (w 0x300a469c5eb17e5 0x113c16248d7816e 0xe361c68c24858b 0x211246dc5f314d1) (w 0xe3c3cc48458d36 0x157e435855e8f33 0x2160c2d70581 0x13b430648df8daa)) (q (w 0x21f6347887c8c1b 0x239e02f814900dd 0xb02443c28b110d 0x44c19042c184ea) (w 0x23be331899c91d7 0x17c42748f38c86 0x23de07a84dc909f 0x248a47dc25b109d))))))))) (q (q (q (q (q (q (q (q (w 0x169437049ed8c2e 0x290e0be88429483 0x145c2c984dd180a 0x164e5d2805f0d2e) (w 0xfd41fb84330775 0x2a4630b892e94d3 0x26fc34c82c905de 0x543fe4aa38d46)) (q (w 0x2ab602f80170032 0x1b842cb85990ce2 0x18544c14ab58d46 0x27de4fb89fa957f) (w 0x27ec3b687e10945 0x11cc06684ed05ae 0x19bc5564acb84ea 0x2ad4566c25d06ce))) (q (q (w 0xf546024ab58d46 0x2b563738914959f 0x1b8452085a71559 0x5fc47d4adb8d46) (w 0xf243b9879695e3 0x139c50286930796 0x1a8c56643c988e6 0xc840d381ea8f2f)) (q (w 0x2a8c1658acd85de 0x9d413b895d12e2 0x5ec0bf89470d32 0x2452551c6a3155a) (w 0x2a8c3aa8a530bee 0x19c456d89a108e6 0x264c3cb86e108b2 0x26fc2ee89470d4a)))) (q (q (q (w 0x1e5e3518ab5136e 0x2162551c1df0591 0x258a42cc05f002a 0x2dc099416582ca) (w 0x2b6e0348568956b 0x150429c814d0265 0x223c48d4af38d2e 0x2be60dc891c911f)) (q (w 0x11cc57dcc450d79 0x2c261ec8c049607 0x24ca588c42f082d 0x2cca58cc93504fa) (w 0x2c7e12e866f06ce 0x1ae41bbc3770bad 0x185449b4b2b8a42 0x11344a08b2b166b))) (q (q (w 0x1ebc2504b378cd6 0x177c5a1c7411673 0x25025a4c6a51272 0x250c3308b4f8c2a) (w 0x11cc27483ad1692 0x2caa5a4c6a51272 0x9f45a4893708da 0xd841ad8933126a)) (q (w 0x2cae12e8b371666 0xfe41fb83951419 0x1ae42e782f10096 0x2cde02f846d0a42) (w 0x2d3a5a4c66d169d 0x2d245998b538cd6 0x29625a4c5d70322 0x23ec336825103fa))))) (q (q (q (q (w 0x94649b8b531666 0x190c5acc6611285 0x207430b86c31282 0x9c458989190ede) (w 0x6441c183870646 0x2d24357804d04a2 0x2cdc49b83ad09d2 0x251c59586a51272)) (q (w 0x2fe2128c05f0d46 0x2ccc0c8838705e2 0x1a9459b89370cda 0x2d4c1288687169e) (w 0x1a9459b89371656 0x2cae17886b884a3 0x24dc48c8b498a42 0x24d25a9c6150c2e))) (q (q (w 0x2d4c4a048eb91d6 0x166433f8b3296a7 0x2b045ac4b5d88b2 0x252436b882903ae) (w 0x1a8c4a38b5316ba 0x185c48c4b538ad6 0x2d7e1b28b3296bb 0x1c425b0c1d70d79)) (q (w 0x2b645604ba589ce 0x2ae44758c20974f 0x212c44686990f02 0x251c32185df1192) (w 0x24e423a856b0d46 0x20a436e48eb8d4a 0x2e9c4a34bf38f42 0x2fd64a4856b0d46)))) (q (q (q (w 0x2fe65fa86a5166d 0x2cd2601c51709b5 0x3026336894117f2 0x74437d82b115f5) (w 0xefc53a8617033a 0x277c38a8c05053e 0x24dc0b685790a32 0x24ec30a86d9174e)) (q (w 0x19b43188aff1282 0x177c464884b111a 0x20743f2824117ea 0x205c523881f08ce) (w 0x24e4604893f0d7a 0x251c32189490d4a 0x4b405f419d8d46 0x74634c869701e2))) (q (q (w 0x13402181dd03f5 0x137427186af07ba 0x284a14fc05f0d2e 0xa7c0bb854107f6) (w 0x19ac49e8b3303a2 0x24ec06084751232 0x12a425086230362 0x1dbc2338607168e)) (q (w 0x13ec40e881f0c72 0x190c2ef86970d7a 0x6745fa86a3128e 0x1a9449c8937075a) (w 0x24f43b78bec8183 0x105c5608541103a 0x175c47f846b0a06 0x30140bb817107ba)))))) (q (q (q (q (q (w 0x19ac28b8b3309ba 0x18a435189470d2e 0x24e41d6819d17ea 0x284456041d18d4a) (w 0x1a5c2a083fb1426 0x744128893a853f 0x24dc060893f17ea 0x2fc2060c937169e)) (q (w 0x1a8c4a38ba7053e 0xf5459981771292 0x146426e819d180a 0x74634b8bf50182) (w 0x5c40e88a6d127d 0x137460283d51666 0x6745fa86970a32 0x2fe4060419d8182))) (q (q (w 0x7462ba8ba68183 0x67449d80c1127e 0x30635189471292 0x1b820cec5190589) (w 0x18c2128c0c1163e 0x205c23388eb0402 0x251c32185df103e 0x168c49e86df0d46)) (q (w 0x30422c86711666 0x251c32186bd04a2 0x77c55240c18d46 0x5fc0c082ca84a3) (w 0x449a429f8d32 0xe1418d82710563 0x20a40eb86c10646 0x1a6433189490dae)))) (q (q (q (w 0x5d40c08b530ad6 0x250c3338b3302f6 0x116435189470182 0x1b7e176829e89f7) (w 0x23ae34c869718cd 0x1ec61a5827d0f61 0xaea508cb351281 0x27944158b3d1046)) (q (w 0xc8449a834b04fa 0x3d40bb817d1266 0x1a64333863d1666 0x3044a186631292) (w 0xf5434b84dd01b2 0xaee27d8519180a 0x11d449a80e113c9 0x1504424893d0436))) (q (q (w 0x3d40bb80f11266 0xaec31f86671666 0x1a9449c86950c82 0x250c33189490bba) (w 0xf5434b84dd0182 0x13ec28c8c0507a2 0x291c4f2893481c3 0x24cc42488170436)) (q (w 0x2ccc07a80f10d7a 0x252435189470cce 0x137406089430cc6 0x1af215dc69709f6) (w 0x211e1a58823908e 0x250a536c2ef0d71 0x24d258fc0c10cce 0x5f44998321108e))))) (q (q (q (q (w 0x2c7c59980f502ee 0xf541e880e10576 0x284428c84dd180a 0x1a8c4a386990d2e) (w 0x13ec33189491282 0x12a070c0c11286 0x1994542805f03ea 0x175c0a987cd0d16)) (q (w 0x148423686b90b9e 0x250c49f8b4f126e 0x17c07084fb0182 0xf2c327845e83eb) (w 0x1b040cc83af0286 0x2c4c58684c50d7a 0x1dbc15681d70fae 0x11cc4158829105e))) (q (q (w 0xaee2ba880309ce 0x24ec0fa845f95fe 0x1a9449c894101c2 0x198c4a488c91096) (w 0x1a8c4a380c11286 0x7d60be80be81c3 0x30607080c116b1 0x24da070c0f1010d)) (q (w 0x184c4a040f18c3e 0x13ee2e08384898b 0x23fa423c36716bd 0xb7c4994a118a16) (w 0x2cd61ea84da963f 0x105255ac1771569 0x2bfa5a7c44f073a 0x643d64b539056)))) (q (q (q (w 0x2d6602f8017002a 0x14fa5afc0fb0305 0x15640374bed8a96 0x2eb25f8c05f0aaa) (w 0x2cc07b4bad8302 0x2fe60a68ab497eb 0x17c1668a430c21 0x17c00c8be09487)) (q (w 0x25540e589b097c3 0x302e47d82d09813 0x17c2d085a315d5 0x17c00c8b1c95d7) (w 0x303611c81be963b 0x17c2a7854b00dd 0x11dc23c81ce983f 0x11cc6348882984b))) (q (q (w 0x30d635189149863 0xc7c18c81790521 0x30f611387848523 0x1182224c05f0891) (w 0x17c037446180be 0x210e02f884280df 0x12a026c05f0099 0x17c23f404b80be)) (q (w 0x171602f85c488ff 0x17f22fcc05f0bf1 0x17c32b45fd80be 0x1cc602f87308caf) (w 0x20123dbc05f0f6d 0x17c3e6480580be 0x1fc602f87f08f9b 0x20ea532c05f14c9))))))) (q (q (q (q (q (q (w 0x17c00c483b80be 0x5602f80148033 0x214200bc05f002d 0x17c42a485180be) (w 0x2b602f80ac90ab 0xa12074c05f01d1 0x17c007428580be 0x27be02f89ee801f)) (q (w 0x2f0a02fc05f0905 0xb7c48444838c26 0x30fe1ab82c89787 0x24ec171892303b6) (w 0x123424580210d3e 0x2542621c2d3090e 0x2f0e2438c431786 0x11b42e8cbf10ba1))) (q (q (w 0x21640bf81711036 0x1a6c0d788bb0422 0x310e27284870d3e 0xc64190814b0215) (w 0x28ac3568c430346 0x2f0c35584890d3e 0x2c2c0f2845707c2 0x122c01086131336)) (q (w 0x2c2c5328487091a 0x266c246848b0042 0x210a085c4870c26 0x266c34d861106b6) (w 0x2f42515c4870c26 0x1234245802103ba 0x299624386131336 0xc8c13a87410ded)))) (q (q (q (w 0x6c40d183191276 0x2bdc3218b548def 0x20ec3654b558bbe 0x2d544d0833f0cae) (w 0x2f4624386970646 0x1bc23485d11035 0xc6c5d6812302de 0x6bc100821117a2)) (q (w 0x5c4ce85df0dee 0x115c1f0866d0cc2 0x139453286111456 0x266c08589510d5a) (w 0x1a7c238869b0c26 0x121c246848b0042 0x1ca2085cbc30d56 0x8410886971076))) (q (q (w 0x1746243848d0916 0x26742e88ac11341 0x123424580210436 0x42c40481d7090e) (w 0x1afc1b88b9a8ba3 0x19bc33888f3002e 0x123424580210d3e 0x42c40481d7090e)) (q (w 0xcf441d46f78ba2 0x268439487b711e7 0x1bde24386970dee 0x2bdc4ce86611661) (w 0x28ae30f89768f6f 0x2fbc24385d30a36 0xd1c4f886db0ad6 0xa4418f831902f2))))) (q (q (q (q (w 0x17f44d087b70646 0x20240eb848d0d3e 0x17440858807148e 0x121c37b89a30912) (w 0xa461fe87128217 0xcfe19f833d00dd 0x174619c833700dd 0x121c30986691335)) (q (w 0x1ede1b38c6e8def 0x11c413e8c0713c9 0x1bdc4d1810b12ca 0x184c4cd8661133a) (w 0xd84552410b890e 0x5c34f86211246 0x266c3368a650cd6 0x123424580210c26))) (q (q (w 0x42e243810b12a2 0x1f32052c0a50c21 0x1a8c35045598ab2 0x1a9428f86f88def) (w 0x27c6289883c8df3 0x14e4094840d00dd 0x2e6e2448ab714cb 0x1ba532ca650a75)) (q (w 0x283c4fc81550872 0x2f462828adc9787 0x28125f7c1e10599 0x17b401f4c0788e6) (w 0x21442714c438bde 0x5c010485183ce 0x10a624c019002a 0x31361ee83df002a)))) (q (q (q (w 0x3156335866d10b1 0x315e33b867510b1 0x1fda62dc0171899 0x232a62ec0150032) (w 0x17e43684a439486 0x7841758a4298c3 0x319e1ab831a98c7 0x316a637c2eb17dd)) (q (w 0x316e1ef836106be 0x31ce07a836105a1 0x241263ac8fb0c21 0x274a63cc5050a02) (w 0x222c06a4c7b87a6 0x144459a40d58972 0x2d5e3108b5698fb 0xc845d6822f043d))) (q (q (w 0x216263fc17b050e 0x272640c6650cce 0xe1204ec7bd0eda 0x10dc2ec4c83832a) (w 0x5c62e44338866 0x26645f4898698bb 0x241c279898a97d3 0x272a5f4cbe917ce)) (q (w 0x26d25f1c9b917c6 0x1a82642c99f0aea 0x15d44cd4c878bde 0x15d44db4c899362) (w 0x26fa645c9cd1342 0x11cc4b14c8d9522 0x30244934c8f92ca 0x263c2f2898c9813)))))) (q (q (q (q (q (w 0x5260a481329923 0x2634649c6171241 0xdbc1b88016992b 0x326610b81ae992f) (w 0x270264dc50b122d 0x52264ec9850c2a 0x44b14149816a 0x32862ef896c993f)) (q (w 0x166c00c80151091 0x2be657c89349947 0x329621683970115 0x25bc4a28277060d) (w 0x25444308922994f 0x32a646b84e290c3 0x32ae2f48ca50a71 0x1502651c48f1945))) (q (q (w 0x32b60478179085a 0x256c4a28acb1225 0x2422565c991133e 0x240a657c50509d6) (w 0x24ca658c96501c6 0x11cc4d04cb393ca 0x15240374cb59326 0x251c56a895c996f)) (q (w 0x6046564ad59342 0x32e610a863e995b 0x4ca65dc8250709 0x6e44a34cbd802a) (w 0x25c41a5895c997f 0x330e1a5895a9983 0x26d448984ff1321 0x242427a8904998b)))) (q (q (q (w 0x33261a5894e998f 0x30ba58ccb011631 0x114c2164ccb8322 0x12be2578a0c885b) (w 0x21a666c613137d 0x19e448a4ccf825a 0x33464d08993128e 0x334e16c82e51201)) (q (w 0xfa66ac2570c7d 0x9f44ad4cd78166 0x336e1e788e499b3 0x33764a68ac312ad) (w 0x25925dcc14b1771 0x32bc5ba4cdf96a2 0x2644276891296eb 0x24325bacb75133e))) (q (q (w 0x262c4cc893f0cf2 0x266c590890e8cf3 0x2f60a580bc995f 0x338601f80410025) (w 0x26520b1c41102c5 0x32144e54b6b96d6 0x338e11781ae990b 0xf8a05bc0b7007d)) (q (w 0x21641674ce588aa 0x13e44bb4ce7909e 0x16b2312ccc70c4a 0x326400b45ad8122) (w 0x331e310892a9933 0x24ba674c21b0641 0xa346744cbf997e 0x14fc188863e99d3))))) (q (q (q (q (w 0x2e1e1468b868623 0x62675c3170c7d 0x1254101816319aa 0x260430a89bc82c7) (w 0x33be2398ac299db 0x2482280c50112f5 0x62678c9390372 0x241a679c38504d2)) (q (w 0x262a577c94f15de 0x25b267ac9750a0e 0xbac1bf4cf78c86 0x177c4e24cf984e2) (w 0x33f6134838499f7 0x33fe4bf86231255 0x260c680c623125d 0x162c2c780189a07))) (q (q (w 0x166c2cf80189a0b 0x215635188549a0f 0xef2684c5d10639 0xfc27043bd886e) (w 0x2b044dd44e18086 0x6409785409a17 0x10c1ed8d0d892a 0x15040988211041e)) (q (w 0x13f42804211891e 0x1b456d450199ea 0x33d6207801895b7 0x33f2687cc27183d) (w 0x21640194cfd86b2 0xb1427140338032 0x32de2a28cb69a23 0x295a5cec25d1739)))) (q (q (q (w 0x13d43ec4a57850e 0x5c00c80151892 0x2c7600a8b1c89eb 0x309c34c800f0635) (w 0x10bc2b44d138d32 0x150460f8cb702b2 0x4c42f48c270636 0x345e16982c89a2b)) (q (w 0x14e4094840900dd 0x2b4a68cc4950a76 0x103c2a04ad3851e 0x2ada189c0190626) (w 0xa1c6334d1b983e 0xcdc118831898cf 0x347e2e88c669a3b 0xb8e17182e711fd))) (q (q (w 0x25d2416c4671059 0x31e663c89070a1a 0x348607983d10085 0x173a691c543116d) (w 0x1b42692c46d0a2a 0x8540374d278676 0x34a618d83190252 0x2302695c01517c1)) (q (w 0x307c5cd4d2d8a16 0xd641ad8b1c9737 0x34c61478d149a5f 0xc842cf82190029) (w 0x4c41478d1503aa 0x199c6864d33891e 0x5269ac4130cca 0x7d61478d1503ea)))))))) (q (q (q (q (q (q (q (w 0x8fa68ac40d11b5 0x24fa0dec1bd0426 0x2bf2109c96916a2 0x8fe25484a1019e) (w 0x34a214cc2990949 0xa240304afd8ba2 0x17e4175878880c3 0x26c04c85bc9a53)) (q (w 0x25dc2ba897a9a6f 0x25a413b893e9a73 0x1844438ce09a77 0x256a69fc2eb1a7b) (w 0x34a61a3834b1a52 0x17d62fa828f0d41 0x35062e883590709 0x1b42611c0191845))) (q (q (w 0x253a1a0c65d0682 0x10346304d4388e6 0xd0c65e4d458ca2 0x14fc101831119aa) (w 0x19443328d450da2 0xc462e286970d2a 0xc6a6a2c2770e81 0x604459425584aa)) (q (w 0x11cc1a38bf29167 0x16240c9899f070a 0xa3418f4d478ad6 0x2ae05580d29a93) (w 0xcec1ac8cbb0635 0x26dc285891481a7 0x4e65fb81389a97 0x353623f826b0701)))) (q (q (q (w 0x353e49a82e51205 0x262a508ca11127d 0x20026a8c50b0a0a 0xdc464b8019002a) (w 0x17c42098162992f 0x543108be082c7 0x35560c985d49aa7 0x2c1665e80191609)) (q (w 0x90a29ac5351a1d 0x15020a4cab70292 0x51c65e4243885e 0x125c698414782de) (w 0x268461489469a1f 0x9ac1bf4d319326 0xd941b38aac86ff 0x11cc2ee87409aaf))) (q (q (w 0x5444f880104fa 0x233c00c80171892 0x356612e836716b2 0x253c49985f71201) (w 0x52c0374d5b92aa 0x103c09985409abb 0x24426afc08f003a 0x105a6b0c99d13f6)) (q (w 0x273c4cf4d6388a6 0xd941b38b1c939f 0x14e45fc85409acb 0x359e16a894497f3) (w 0x35a64ba861d1241 0x3da664ccc912c5 0x30444914d6b803a 0x13a427b89069823))))) (q (q (q (q (w 0x35be3ab87549adb 0x304a6b8c6231245 0x24526b9c5dd08e6 0xb146544d319a62) (w 0x35d6247853b0a72 0x24026bbc61512c1 0x1b9a6bcc2d505c2 0x185c4934d7b868e)) (q (w 0x35fe30b891c9afb 0x25aa056c6a30159 0xd840ca4d818002 0x17e41358d4d0712) (w 0x11fc2a9855105de 0x261431189309b07 0x247430b8d809b0b 0x20544814d878002))) (q (q (w 0x4647893515f2 0x1a2a6c4cb19193e 0x54c1c44d8b886a 0x10ec6c54d8d82b2) (w 0x362c6c685689b17 0x31126c7c2711b1b 0xeb45a14d9184fa 0x28fc6c04d938bba)) (q (w 0x365e28c8a3e9b2b 0x36666c682711b0d 0x36666cc82f11b0d 0x1da26cdc0cd00cd) (w 0x1b041c38817068e 0x265464f832904e2 0xc1a3b4c99312c6 0x205c1c38a35068e)))) (q (q (q (w 0x9dc1948b5104e2 0x259251ac0c10002 0x28d442988d108be 0x304c614445f8226) (w 0x2dac48b82770bba 0x30422f89731346 0x9dc6b9445f904a 0x117c4b889a11a62)) (q (w 0x1acc06088250ed2 0x366435986970a76 0xf2616b83c888bf 0x2ee41af845310b1) (w 0xb1427180f5156a 0x146429d85391aea 0x2bfa3b4c6b9091e 0x11cc51acc5f1052))) (q (q (w 0x27044a0899b04ee 0x117c4b589bf131a 0x36643b486b909ca 0x1d0c40e821288bf) (w 0x266469d85dd08e6 0x117c4db898b1362 0x14ea109cd990ed2 0x123c6cb84dd11ae)) (q (w 0xd2c040445f9b12 0x2554604880d0103 0x25a44dc893f124e 0xbb46c0845f136e) (w 0x366410982d305e2 0x10bc099853a8427 0x645798d6300d6 0xd9c099c697002a)))))) (q (q (q (q (q (w 0x198c22fc66f0dc2 0x15023b4c2130ce2 0xcc0bc817d1a22 0x2f82579c48f0a32) (w 0x545ac875f101a 0x355c1b388471ab2 0xb4c5798a1505e2 0x19c43b486b30d62)) (q (w 0x84e10986e10cde 0x7ba3b4cd7712d5 0x7f40ff81a104b6 0x13451f884784e2) (w 0x292410986b90a42 0x1ae4290804d108e 0x8ec2e648478426 0x68460681bf0712))) (q (q (w 0x173613881fd03fe 0x266c4be83ad162d 0x28fc494898d121e 0x30413b83290b9a) (w 0x148402688471472 0x1da410986b90a2e 0x211e10986b90a42 0x2582579c6151299)) (q (w 0x296258bc91d0c46 0x84c4238b3705e2 0xefc22d83ee908f 0x84c59b8abe97c3) (w 0x1b9a109c847137e 0x3324483871d167e 0x26544c58939129e 0x33416b89f6908f)))) (q (q (q (w 0x2d444078c2893ef 0x23ec0fe4c09921e 0x2e565ca8986993f 0x1d7a664c72f0241) (w 0x1712688c2a31a8a 0x84e1098d578d46 0x11be345872b08dd 0x136a6accd7d1361)) (q (w 0x348628c84dd1a42 0x1fa657ccaf12ad 0x24fc47f893301c6 0x13740ce84e29ae7) (w 0x3606309896e833b 0x2d426c4c6131381 0x1b82622c277188a 0x17a6b2c66f1aca))) (q (q (w 0xc3c05e405f847a 0x100e20f8402817b 0x2fb2312c6ab0c49 0x13bc0804bed8912) (w 0x31f62438c7c8203 0x33ba5e1c23d1785 0x9dc0514cef89d2 0x32661468c988147)) (q (w 0x31fa51ec2ed1479 0x17c6a64c7f811a 0x1dd61e587749a9b 0x34a33ccbe90cf1) (w 0x4c40fa40d384ca 0x4261e7810883eb 0x31fa132c05f1785 0x167c65143cf8302))))) (q (q (q (q (w 0x27de13a89f69787 0x4e263fc5471b05 0x11cc6b289cb190a 0x33c2514139933e) (w 0x21ee234887a9947 0x84c4c8813912dd 0x4e610989bd0bba 0x3345ff8603054d)) (q (w 0x1d043af87af1226 0xca44c8899f08e6 0x1a2a6c1c2771392 0x1904368837d86fa) (w 0xfec236862f0baa 0x270c29c87ef1302 0xc4434b87430c2a 0x365e2a384730b8a))) (q (q (w 0x360a6ccc4670e6d 0x267c4c889bd1b2e 0x4e4109896f04ee 0x4e610989bd0bba) (w 0x246a6c1c0171001 0x5c3ec4d978c2e 0x360a6cec0150032 0x2a5a6c1c0150032)) (q (w 0xd8c6734d9f88e6 0x360c6cf889f05da 0x168c3388c490f92 0x367e5f4856b0b42) (w 0x368622c86df0b61 0x261c42380011506 0x245c590895e908f 0x36962398c449b47)))) (q (q (q (w 0x245466083c912b9 0x21dc47a88b9139a 0xb021e4c2771b4a 0x24344db89550652) (w 0xd5445143c98792 0x268c4d0895119be 0x30a448b43c98792 0xf246d08a3890ef)) (q (w 0x355c2b58d9f108e 0x211e3388b588793 0x21b266fc5a10b46 0xbb40f98a5104e6) (w 0x252c52380030e82 0x139c2fb8c410f5e 0x25a466f89731206 0xf244b28c8f12c6))) (q (q (w 0x233a1e4c1390ad6 0x21b62d085a30ce2 0x328c6ab8109137d 0x1f4c414881d14a6) (w 0x27045fb87430eaa 0x139c239827710da 0x2634435899b12d6 0x15ac1e488ad1362)) (q (w 0x2b457043c98272 0x16c40c08b8c815b 0x21b6178827108b2 0x26344b58c09137d) (w 0xf2405685dd1336 0xf262368778815b 0x1de62908b2b1925 0x173617885cd1655))))))) (q (q (q (q (q (w 0x1de63bc804d147e 0x30262908b2b13d9 0x25dc02685cd1ae1 0x2a12604cda51812) (w 0x11b4542cb2b0096 0x30243bc4cdf8a42 0x33bc66f89829813 0x268423987550eae)) (q (w 0x162c2b587791812 0x355c13b8139015a 0x77c30e891c8ef3 0x2c64176835f0592) (w 0xf142748c0704e6 0x2d644b28cdf12c2 0x163c2b5877912c6 0x1de609c80ad0b16))) (q (q (w 0x243c4be83ad17fd 0x9dc3aa8a5319be 0x26344cd847312d6 0x4e4056858b0ef2) (w 0x233c3338ae08ef3 0x1de42c5858f0bba 0x2722056c139015a 0x19c45754779988a)) (q (w 0xd2c3d5895a980f 0x185c36e892d068e 0x1de406c85c50d32 0x2fdc3de882900fe) (w 0x4e42b58c071396 0x26444cf8473137a 0x177405689b512de 0x2b8a3bcc0ad137a)))) (q (q (q (w 0x33bc4c0826908da 0xca42398bf70f7a 0x162c58e856b1392 0x1b1c6a347ab8b1e) (w 0x9a4236868b0cae 0x163c2c58b1d0b8a 0x26043d5858d1396 0x273c3de881d19de)) (q (w 0x11cc4de856b17ee 0x1de42ee8277133e 0x2b44c889bd12de 0x19c459941398272) (w 0x2363c5a10b46 0x84c49a86c710da 0xb6c07188928d8f 0x24c448b8da30396))) (q (q (w 0x4e4363477992be 0x1eae6038d648d8f 0x2512449c27d17b9 0x245a363c6c70272) (w 0x17c45004ae3819a 0xb2c56682d09403 0x195c3664acd850e 0x1ca42a88553067e)) (q (w 0xdbe1b78c9697bb 0x2c3a603c4131a19 0x6242db4b0f850e 0x360c2d186e09813) (w 0xdbe338866f06de 0x325e2d183710dc1 0x33be338866f1666 0x19c43378c970f91))))) (q (q (w 0x359613a895e9a8f 0x87a6b8c2870591 0x295c3764d83984e 0x213c00c8859113e) (w 0x40e23981028ddb 0x1284140827f05f1 0x312217cc76f0e86 0x367e338866f192e)) (q (w 0x1fc6d0c2ad16a5 0x320443688ea9b4b 0x194c68a8a39005e 0xbb46b882cb15fa) (w 0x1aac3638357050e 0xca7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139653010489403),(1,3383639),(6,15089733908562725355524),(7,9039904515644164767898),(8,136904298799288),(9,855784545857093782),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,963876983758012502),(17,1387139475112747028),(20,193137688850243785514731831302),(22,127006143865001),(23,126455112851618),(24,93091900048575592447320089),(25,569519521387309359252769194142),(30,106663500726409),(31,106663500767378),(32,106663836401810),(33,109414427410578),(36,145140367032329),(37,1376393),(38,1638537),(42,20737663036),(43,3219739),(45,4464548966684518973457),(46,15089778950057228369924),(47,15906611389),(48,855785096552456355),(49,14094897809208430493775),(50,12617969311018801291286),(51,1531270607449301012),(55,13691617436),(63,12618144956902162472982),(64,11400659827144530518054),(65,11437233557519181594646),(66,1148538315932745878),(67,106663500832914),(68,106664373272722),(69,113812473921682),(73,12618009845614873600070),(74,103366625961301253300936735),(78,8437715154446058632630768436035609),(79,1711436585125765173),(80,93090424327065194845323289),(81,4612172439626495467540),(82,8523413693230766112934),(85,10182981076687983411221),(86,616563660879385009243066138677),(91,106663500800151),(92,134155586429075),(93,125731495252644226545369113),(94,103915862605979),(96,16712114228),(98,208915598319661),(104,10182836931263069331474),(105,9335061410429848117417),(106,9002984002601856041106),(107,14228357269),(111,93696436745360302324047897),(112,968380583385489559),(115,103366625961301253300871199),(116,16980467925),(117,10256777031044749778962),(118,1144020970262388862),(120,13422764084),(123,100066162565266),(124,117658348609682),(125,117659959222418),(127,945889557857503962288917987359),(128,12618036870511374032969),(129,3468384250459064942612),(131,1035941177416278213),(132,4259959620605676836568078430245443832916262916),(133,117112149319766),(153,606661349601624560814907572382),(156,69521315265632343302275125),(159,11437553315291949621270),(160,1013420430366113928),(162,15495535255487798001684),(163,927843789497966747),(164,604181842671807983931708883102),(175,4683302148164747874172463977097869418901323780),(176,210015244001311),(177,1062978719441445059),(178,954865379476676629),(180,103367843513966311968006217),(181,115463853326510728799469599),(197,1297054836638056472),(198,116560783286356),(202,123156108132508),(204,12987079838376420630608),(205,14362566807),(206,75264118773201901389963414),(207,126034132481866612198375459),(217,123156577591392),(219,73752592523266994365243547),(222,71335294173751263377039523),(223,11544076450),(224,11544101029),(226,11363577187812761837597),(228,855785096552505507),(231,2089281327771555914135819929124868),(232,572025879334232151),(233,10847144907794660253730),(234,1058466323385409690),(235,3416445),(241,871596833895011703874713255960),(244,819750800968704162),(245,1035923583082487970),(246,1035927981531660455),(247,1035927981531652258),(249,1720444883154165822),(250,5111716931694100839933007115747475),(257,990912328639266975),(264,549711574064342531236320092331),(265,9187514498682141180090),(274,36573253062157757671997462),(276,12765570287405265018909),(278,1400997),(282,1099007515788984483),(287,462798642244622948134849258319754435805188),(289,8191349784655307579546),(290,14499438098204019703812),(291,1342104577746755623),(294,21103076649220553042591711637287256068),(296,855784546461147305),(298,6936818042713390014618),(300,113262516822174),(303,767561210961707746907247755289),(304,1693419986250801193),(305,13422108696),(306,1121526613773295805),(322,1139544861915447452),(328,145655974592827369775372087065332959723524),(332,841825826218405933860268695589),(335,1103504516601798815),(342,3449175),(343,3416373),(344,1144037463138041908),(345,1148521271623344282),(346,136904298897591),(347,3547445),(349,7768477352751300588094965812428804),(352,28412966877251568434323481),(354,126457461932231),(366,100066833408057),(369,8120639529),(380,8539877397150475430786502351699972),(381,981897980142665818),(382,169328549183493),(383,123160134688926),(385,136351924568105),(392,139103993299163),(393,4503237213223678450923819177984158),(405,13872708214693944533032),(406,92367097372725),(410,38386752472045791952150553),(415,139101912670395),(416,16980345005),(425,1139544861982859477),(426,3137917),(439,1148538315731329108),(441,23019380830),(443,8302034751047790485689),(446,129756332269729),(447,7010609525906256240800),(454,1459212463790161989),(457,9187519002281500098761),(467,12617996333166656921670),(472,11953868503918762827842),(476,112163609419970),(477,116561924366530),(478,121510263587013),(480,12617996333166656823363),(484,129757473218735),(486,12027664488512367419458),(487,8634080632029593223327),(496,963883583378350274),(497,1035941177416278210),(498,1035945575865450695),(499,1035945575865442498),(501,37782916629923850497703956),(502,8191322758109673889942),(504,995399983804268701),(513,1486237360290619461),(514,17613853160288775911932482322849480708),(526,116559507824724),(532,15827792847988184399940),(534,15705137349),(537,1013428677173092512),(543,128657827389637),(544,76775312950217184135258313),(545,871611341004851583027524468768),(548,1139541013624758459),(549,1004421478052601992),(559,77078060958993100861554862),(560,139104127639708),(563,3481963),(567,1062972671053594800),(575,139103053766828),(576,14647124667723489001476),(577,15436415097),(578,123313754401981196552126482),(599,134705007075522),(608,4612231013362437890104),(610,15436030004),(611,1531272257522278419),(624,8191327264457073377426),(634,64685132308756622771953753),(637,8302039257394988941488),(640,1008922878186299481),(644,136354475868249),(666,67405768890801585246396594),(684,1067482319404376277),(687,569483248557709473859642834972),(691,16711852233),(702,1040449725718405270),(713,1148554810620649687),(724,1144037465621479638),(726,1144037465621446831),(735,1053937981860438183),(738,16980541659),(742,136904298537096),(744,13691756731),(749,16711606451),(752,1751954682080706564),(753,8523413684433464918178),(756,999920078253678739),(762,9003065076740997472403),(763,12544222866021097578521),(764,16980213949),(766,2072789),(774,15532581896262875619353),(786,117661166936153),(796,3449189),(797,8670992136225057816730),(809,5152348604499966820619599415509175),(811,16980484252),(812,139104597016737),(828,12544794894100998127684),(829,3449113),(836,569519823655680271254642270358),(841,237501088940082),(867,69521499755592179791642744),(868,128657222557782),(879,1121531012356432031),(881,25301082206),(882,14351864145614343290884),(883,11437373172956055117849),(884,102816686727318),(885,14647012050793696116740),(886,9408767321931125080118),(887,38388006895682099480059957),(888,1697905443735224388),(889,14794631044877875544068),(890,1148520721666203814),(891,1139547610090717362),(892,1121513418693992617),(893,14499523693536048365572),(894,1135044011670601782),(895,12987079838376621965392),(896,855785096552529943),(897,9777116656828877504516),(898,572023679438487608),(899,14499483139698522718212),(900,14610163604140780027908),(901,130869835760325128897200163),(902,14942204997467551956996),(903,139653412798505),(904,314474552895283164455555997766),(905,1582216129875072045039775274549252),(906,14610172612439680614406),(907,8670825501388973662362),(908,562982392772861993),(910,14093884482798926389303),(912,136355146301539),(913,16980582584),(916,139104597278907),(917,15839387824),(918,3547417),(919,3186971),(920,1067481769648562348),(923,233103042428978),(924,11363577187812560371741),(927,188180185373013794954013704196),(928,227055728476210),(929,231453774987314),(931,136903493492920),(932,557140121031371536258101895318),(933,136904298897592),(934,139100771770522),(935,3219755),(936,8302007728900203421846),(938,235302065684530),(939,3514711),(940,3514715),(941,3547451),(942,16711950549),(944,1099002567986733239),(945,3449141),(946,2924853),(948,126457260490810),(949,23690453100),(951,3449173),(953,3547447),(954,4685936913868196036687),(956,42206680680704881732371331682235203634),(957,3416379),(960,3383643),(961,12618144953603694714902),(962,188185324230183448801647394820),(964,104466222612649),(965,981891382267494490),(966,3416411),(967,2711877),(971,1148554810620690556),(972,30830375736082308503060484),(973,1121500773102272662),(974,116561655005225),(976,229254751731762),(977,103366625956796554161872921),(978,1765455589385273416),(980,9187518980837935972488),(981,140204377333880),(982,873800593164091450),(984,12655038424156780027926),(985,230905831325756),(986,119860189937705),(987,17114603679),(989,210015244476503),(991,1013430876934693071),(993,873790697559441448),(995,1035934577795940454),(996,113261375897624),(998,15906726044),(999,93091900048575593386844185),(1003,3514721),(1004,900826588974825544),(1006,3416421),(1007,2793753),(1008,3416405),(1010,3449191),(1011,3481959),(1013,3383659),(1014,3416427),(1016,139103322218668),(1018,1053948976305422442),(1019,1144020968852832382),(1020,1116999371088609400),(1021,1008912980031717472),(1022,1135013769598091388),(1023,873798394140835894),(1024,954869784503271508),(1025,463922444504834121),(1026,1040453574143271080),(1029,139104597401788),(1030,11363757331797856657449),(1031,3121493),(1033,232759326963731764562383650841),(1034,240186060320548843008305692697),(1036,103367622112502831380881433),(1037,136354475982937),(1041,69827377856574),(1042,15033704603),(1043,67707741978670179422249049),(1046,3137899),(1050,14056689230934203318292),(1051,1878054926387961875),(1052,123159664599129),(1053,139103053717676),(1054,999917878962200774),(1055,12617969311019002544150),(1056,242662847204281874212022796308),(1057,13356228766),(1058,8375794705192021311634),(1059,1148531167160680506),(1060,7969961829224152318098),(1062,76775054691294352141205650),(1063,113261375971486),(1064,571995401465880107155968999574),(1066,139104932954331),(1068,113261375897751),(1069,229256563482677),(1070,8523409190180961566774),(1072,6288116494234483464275679225823288),(1074,14351949740946371952644),(1076,6288116494234482923782149209735209),(1078,9372067508911936815273),(1080,12618009845614873600022),(1082,990912328840634522),(1083,12544929953702918922293),(1084,15704285236),(1085,139101979877552),(1086,1032561981787847661557481783300),(1087,756671264362012712),(1088,13087506581),(1089,1693419986183954488),(1091,968378385838825619),(1093,9002984002601856041117),(1095,93094003481842737564024886),(1097,4685914399168258334775),(1099,15839396009),(1101,1099007515990450354),(1103,927841590474686518),(1105,1720444882952609847),(1107,138555109474428),(1109,17114521759),(1111,1144042956669296749),(1113,122608164405407),(1115,1013431976714739913),(1117,1017911384065999011),(1119,123160268906652),(1121,846827762958868537010020950038),(1123,9150409311109021220904),(1125,1040435979809603753),(1127,1035941175671111782),(1129,127008827916394),(1131,12215083159),(1133,1062978718233223331),(1135,123156577640507),(1137,12544182333624451407892),(1139,112161730027669),(1143,140202094706774),(1145,1139532216055341243),(1147,8191327264458147291295),(1149,13825794206),(1255,127248593063336578107744306),(1256,1117015867253227609),(1257,1040440377856123049),(1258,8523413693780588945577),(1259,1040455772025462947),(1260,100067571908759),(1261,12544182333624451112980),(1262,2892117),(1263,14462598659850004201478),(1264,1582191371073917402547305542893572),(1265,8523409194030192017609),(1266,210015244214327),(1267,3383607),(1268,1724175665335251888982071854546948),(1269,1062978719374139562),(1270,117659019305046),(1271,139104597319867),(1272,1121518367436087494),(1273,2810197),(1274,1099007517198532786),(1275,26297272802366881110859801),(1276,1121517267924459716),(1277,93694961032856553415655449),(1278,1008898681950609445),(1279,846779546229530778),(1280,1099007516393103538),(1281,123151745458197),(1282,29622150964808873643917362),(1283,7010605019007691284634),(1284,139104597156043),(1285,199018785882154),(1286,121510263562434),(1287,1121517267924459668),(1288,123153423212596),(1289,199019994112074),(1290,17114579127),(1291,1121518367436087446),(1292,1693419986854780953),(1293,228706539470904),(1294,11363757331797856657444),(1295,9187518998432269516950),(1296,136905574064343),(1297,3137883),(1298,968391031363518614),(1299,1531273906991308805),(1300,136905573990583),(1301,117661166936150),(1302,1040455773166575782),(1303,3449209),(1304,210015244525659),(1305,103365905473687),(1306,314474552489414261887409471538),(1307,1693419986855043128),(1308,16712106167),(1309,16980582583),(1310,12544907468140375089206),(1311,13423149159),(1312,140202162643134),(1313,69823804839829100253487270),(1314,16711852215),(1315,3383679),(1316,126457260343398),(1317,25301082174),(1318,210564865810485),(1319,2793781),(1320,12617996333166656921622),(1321,3514709),(1322,210564597612600),(1323,106665178718262),(1324,15436677288),(1325,4464508429339667660820),(1326,8080529691030267969683),(1327,16712106153),(1328,101166412513416),(1329,136900540416136),(1330,71032583247640519694049452),(1331,1558298803491758106),(1332,7969948313477736579208),(1333,8523395679932774949014),(1334,136903694672041),(1335,1720444883154198590),(1336,16711876819),(1337,3514649),(1338,1612347497383510054),(1339,1724931989905801248),(1340,136905573982409),(1341,136905573982421),(1342,16711868629),(1343,139104597278877),(1344,1121500773169422486),(1345,136905573720233),(1346,75264118746179753735733449),(1347,227057674731582),(1348,1896074272699867186),(1349,3088737),(1350,14351918195407746891782),(1351,136903627808952),(1352,138549740404839),(1353,127008761233447),(1354,16711876821),(1355,242664660703714292890232872985),(1356,27717001310),(1357,70730351788226115544768659),(1358,242662544862056434120058617881),(1359,210015244525647),(1360,139649252049017),(1361,7010591510958326538409),(1362,855784546461098150),(1363,8523224525002375504008),(1364,1040432131049070728),(1365,1053942376752324662),(1366,1135020367473262716),(1367,227057674444855),(1368,572025876112662581),(1369,11437233557518980341782),(1370,102265051635863),(1371,999920078253891738),(1372,562164416901793930257322160461637841108996),(1373,9187446936989941137544),(1374,93090424327064095132295193),(1375,138551887888487),(1376,25502392427),(1377,103366958029716727928602697),(1378,104465417109565),(1379,96767761178685),(1380,16711966936),(1381,9150548947440642228286),(1382,616563659809352239834249511062),(1383,9039904513996642443465),(1384,124808798503109),(1385,986391685037899923),(1386,11438116350465978368062),(1387,3791246477267991701467810099309557759476809732),(1388,25569517662),(1389,1135030266232471725),(1390,1693419986250801177),(1391,14315015698961427202052),(1392,15705358435),(1393,1143983580289343509),(1394,69827377856606),(1395,970660447901335638338842001414),(1396,8191322758108935610527),(1397,9408956492909703970936),(1398,896368328770778159954463834154),(1399,767586904140382047964821340198),(1400,122609372291223),(1401,109963377434678),(1402,103366625961301252495564825),(1403,208915598762044),(1404,102265856147493),(1405,563009333626552370),(1407,210015244525655),(1408,102266795630643),(1409,4612172461069052846130),(1410,38884422113922013366774196199052525724),(1411,12986944728738331615257),(1412,9039945049691890835657),(1413,127006882062499),(1414,1531272257656758292),(1415,9187320822454331687062),(1416,1053963822665654466),(1417,1531272257656758340),(1418,103365905481791),(1419,109963646402618),(1420,12483739699),(1421,1040453574143418569),(1422,1117005968963780728),(1423,819721656460541977),(1424,103366625961301253300871193),(1425,1531277205727518793),(1426,3088727),(1427,25703718972),(1428,93090424309049696622772249),(1429,16711876777),(1430,93090424309049696622813209),(1431,1544788004810981408),(1432,126458199482454),(1433,113261375897652),(1434,8191327264458147487945),(1435,1121520017173283017),(1436,1855531430693191748),(1437,2810167),(1438,3449143),(1439,3137847),(1440,1121530462063894712),(1441,3615958201949028384818),(1442,126458064961609),(1443,1531277205459083332),(1444,136904298799273),(1445,136901613240344),(1446,2892119),(1447,119860459299015),(1448,208915598368821),(1449,230905965453399),(1450,68726657876010),(1451,13423149177),(1452,927843789497942074),(1453,28186763358),(1454,11275132980),(1455,549710061984640715829470773394),(1456,27985420396),(1457,103366367679854926216224793),(1458,15495828025202067570717),(1459,36573585135079030614589462),(1460,756671261677363240),(1461,1144031967324389459),(1462,11437260581316170539046),(1463,11585127268431583174682),(1464,8523251547150365376681),(1465,126458065264724),(1466,136353804877913),(1467,981901272838471763),(1468,16711614553),(1469,4612231013361833705528),(1470,68010268694084402667577494),(1471,227057674756187),(1472,1144037465285902431),(1473,981902375034560607),(1474,7969961829224622350486),(1475,1058450378654703779),(1476,136903627710648),(1477,16643334151),(1478,1004407182857732255),(1479,139104060137651),(1480,8523409190181431484612),(1481,2842965),(1482,963886874127425559),(1483,855787295844130979),(1484,12617996334815991488534),(1485,8670969634171584471212),(1486,1058449279075893423),(1487,12618144953603694714950),(1488,1720444883153903647),(1489,208915598319645),(1490,38388006945224995593953350),(1491,69827377848414),(1492,1013431976714674336),(1493,963886874597425235),(1494,1004406083547447455),(1495,7010609527555859161247),(1496,102265856663610),(1497,25301065835),(1498,136354072313897),(1499,116561655308372),(1500,104465953955995),(1501,8043735249083731468372),(1502,139654621102206),(1503,1784990710425858906342686292344840),(1504,210015244181551),(1505,8228234263954539790498),(1506,16643334161),(1507,209465488711771),(1508,8265123247402617921620),(1509,981902373021278260),(1510,1927017100693637863179502787624964),(1511,119858042708058),(1512,1693419986049474585),(1513,15839396013),(1514,11275280436),(1515,126458065084500),(1516,136354877866025),(1517,1531272257522516045),(1518,139104597270715),(1519,572025878461505589),(1520,972888033584619591),(1521,9372063005311704744025),(1522,12618253041644019048533),(1523,123151275712597),(1524,123159665344601),(1525,37782510954694210216222773),(1526,986405430141468826),(1527,8523224525002509721750),(1528,123709890928812),(1529,4685914399168258359346),(1530,100066162565269),(1531,1878054926186668085),(1532,8191340772507713486999),(1533,756651470199521301),(1534,13423149108),(1535,12544177830023884349465),(1536,1878059875398467634),(1537,9187491980683735875782),(1538,1103503968993730758),(1539,71032583243129772234465454),(1540,12986944728738331598873),(1541,7600914342914796273814),(1542,12684927138),(1543,136905574064329),(1544,963886879764799528),(1545,187473309876274),(1546,29621929590366440528429076),(1547,16711876791),(1548,693273021504043199033845661704),(1549,12618117933655130808342),(1550,10470219925),(1551,121510733455532),(1552,1558297154224300058),(1553,1008919577906888800),(1554,2089298664070889265111775794298884),(1555,855786745484386458),(1556,1531271707766464537),(1557,139649252048999),(1558,139653413142654),(1559,1013430876934578336),(1560,4464553466435654320178),(1561,1013428676904665224),(1562,136905640345624),(1563,12544222869319833788441),(1564,170980635459634),(1565,138554371817629),(1566,269893900405549592242462785540),(1567,842274297670418598),(1568,29319919505400515399163929),(1569,127008827957394),(1570,563003834994483253),(1571,11363464596172608782381),(1572,963883581633183830),(1573,37783396461460141648576565),(1574,8523364145386782736542),(1575,17114579131),(1576,1531273906991308820),(1577,1004406083547381919),(1578,15503442071),(1579,129208119705751),(1580,6896781869252243332683779398844436),(1581,1040449724778799287),(1582,1144027566728003710),(1583,15385147555811403907122),(1584,139104060408012),(1585,1040455771018903721),(1586,4464494904794943995929),(1587,103366643867802),(1588,207264519176242),(1589,17114579103),(1590,1906764406487333368679663697018905),(1591,1040432131183288470),(1592,1144051210926161979),(1593,968374537145335967),(1594,1040455772562571422),(1595,25502392397),(1596,116561655308377),(1597,8523301092793580413097),(1598,999917329072120009),(1599,9335174019114981580969),(1601,8264997132316984983708),(1602,9372063005311704694879),(1603,1099005316765728931),(1604,8486511197879192567903),(1605,9372081019710214209631),(1606,138553901514876),(1607,963886880972759098),(1608,1053968770869780564),(1609,116559507677268),(1610,126458065649748),(1611,140202430914719),(1612,68311909709049317496742046),(1613,1143983582705623129),(1614,139653413404798),(1615,7600887317468137373832),(1616,128655343509562),(1617,12544182333624451244061),(1618,1053953926456688786),(1619,94909827262544455701856282),(1620,8191322758108935536795),(1621,579423041886100376784526074018),(1622,8634062630276407222431),(1623,846820508001854123969818067026),(1624,963872578731434007),(1625,1720475121736966196),(1626,1135024768069632083),(1627,123709890977964),(1628,8707921672961711890605),(1629,1008910782753538203),(1630,7600896323567142273179),(1631,138549740404773),(1632,9297996782744386895935),(1633,9150404785519160975419),(1634,1117015867118256217),(1635,128654135730282),(1636,14351972229807048187922),(1637,1013430876934578335),(1638,138553901154425),(1639,986394981894971547),(1640,102767992790143506276089924),(1641,100063678767157),(1642,1062978719843958959),(1643,106663500767381),(1644,1116992771199557683),(1645,1585390220445679633),(1646,6937153597319948578877451872649270),(1647,9187514500331073028297),(1648,7158192485145163088018),(1649,68311282479222263150575779),(1650,1035950523265114306),(1651,7600914343464887763102),(1652,1058450378587398298),(1653,71335294344902343807885467),(1654,136354878521464),(1655,140202430914612),(1656,116559507521573),(1657,7600936864761894928542),(1658,986399931912011934),(1659,1053944575775580218),(1660,855787295575711904),(1661,138554169589859),(1662,103366643802272),(1663,128656283598954),(1664,138549740404809),(1665,138551888248956),(1666,1013432526403297454),(1667,1004423127856865454),(1668,918838790138970266),(1669,1711496516697301094),(1670,67103463590368790980288686),(1671,9298158932676165722259),(1672,242661032893111665791353634836),(1673,9039904515644231999642),(1675,855784546461073465),(1676,8191345281054673428652),(1677,999919528095088794),(1678,1067457577842262189),(1679,112162736890010),(1680,75263823593768775262331042),(1681,1013431976647631049),(1682,1013431976714756297),(1683,139104060407995),(1684,626472620806251286345353257019),(1685,927837192025522216),(1686,66526963769361),(1687,1117005970104868984),(1688,1531362426134102140),(1689,76170997591842810142089363),(1690,1058467972921188539),(1691,193520556769297),(1692,8265105225301822791752),(1693,123157785346099),(1694,7932973754488771240105),(1695,968380585264734377),(1696,918837140133372064),(1697,954863182399823926),(1698,1860040527677186101),(1699,140202430914584),(1700,846779545692692634),(1701,1135030259722166361),(1702,76473302842732160551944361),(1703,102262702030905),(1704,1008922872884437017),(1705,927837192025522297),(1706,1013431976714698909),(1707,16980582619),(1708,126458870956128),(1709,12544794892999473119286),(1710,112162871017627),(1711,67103463608385938268831900),(1712,767593554413067105440985702450),(1713,128656552321218),(1714,1144014369366384691),(1715,1116958682111205417),(1716,954873083440455764),(1717,107214598815895),(1718,116554205945929),(1719,188572821504050),(1720,855786745887121574),(1721,103371422538120773325463604),(1722,69521425973122233561317558),(1723,109963645870138),(1724,100059383767081),(1725,11437841561061196996633),(1726,123156577443936),(1727,102265856516154),(1728,136351924936762),(1729,579413369261873683508621492378),(1730,139651399876734),(1731,1144040764223209640),(1732,139653412798585),(1733,14832738480),(1734,9298167940976408461488),(1735,9298167940976408461481),(1736,1715925339601330231),(1737,3800425642686123941938),(1738,9371981940517473042600),(1739,100066833260598),(1740,199567937781810),(1741,1531270607449530393),(1742,927851486079336520),(1743,1148538315865546838),(1744,188574767784023),(1745,846827760375927985049873080402),(1746,572010484829167638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2268531 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbc3a182751ab5 0x1de2475caff1056 0x36846b947799aca 0x1d0c5a94afd9292) (w 0x2bf43bc8d9704ea 0x177452f84e708e6 0x1de42ba8c2a8ef3 0x35f23bcc65314be)) (q (w 0x324a3bcc77914be 0x1b1c3bc8c81831a 0x9d451a47798d56 0x26fc4ab847309ce) (w 0x26344d889411382 0x4bc0ca8388946b 0x299429d8069066e 0x9c4178886d1b1a))) (q (q (w 0x23ac0604a659aae 0x299461585dd08e6 0x194c51a87790d2e 0x35f435586c71aae) (w 0x28d43bc869714ca 0x1aac3638d570ca6 0x1de434b8a651926 0x1aac3638653146a)) (q (w 0x16b42df46539aae 0x28e46898321184e 0xbb41658d710336 0x194c2d6c28706ae) (w 0x2bf22dfc6ab0d8e 0x21da3bcc47311d6 0x257c13a87410f5e 0x11cc57087791292)))) (q (q (q (w 0x132c1978bcc8ef3 0x2844fd87cf1566 0x107c16b80e31642 0x1ebc5098679121a) (w 0x1db43de8467056e 0x300439b86930e82 0x2554595827509ca 0x23944d989b71ab2)) (q (w 0x11cc3bc893f10ce 0x1b1c2df8c8115c2 0x107e3298d570d56 0x369451e83570e01) (w 0x9cc13a876f12ae 0x190c35e8b03103a 0x25044e089bb137e 0x2b8420f898d1362))) (q (q (w 0x355c35586c70ca6 0x308c6208d46883f 0x33bc64b856b0dda 0xdbc338866f0dc2) (w 0x1aac363841f06ba 0x107e60985f686df 0xbfa2dfc8350d81 0x1aca329c38906b6)) (q (w 0x27b41788a650d2e 0xdbc4cd86ab0d8e 0x277c01186fa8cf3 0x92406682d70bee) (w 0x18c436c890912a2 0x1d8c2338a470b5a 0x205c2bd85790ede 0x2b045d3881d103e))))) (q (q (q (q (w 0x1b1c33c899d0c86 0x228446e885f0d56 0x26844cd85dd130e 0xdbc4cc89a31aae) (w 0xdbc6cf836f1276 0xb321b7c6ab0d8e 0x14e2166c03f0082 0x16b624784db058a)) (q (w 0xe7433cc8d70a81 0x1b1e24784db09ba 0x2a8a376c15501ad 0x2f0a380c28706d2) (w 0x1cde2cd859f002e 0xe6e1fa839b14d1 0x167c26b884f161d 0xbbc5c447798b36))) (q (q (w 0x1504588853a906b 0xf541e888d710bf 0x219e24784db09ba 0x19e2475c001162d) (w 0x123c26d84dd058a 0xbbc38087788cf3 0x1cde17787010e6e 0x150211ac28d0469)) (q (w 0x2e123bcc48f1952 0x216251ac84901ee 0x190c4a14a3d81ea 0x2a8e311898294cb) (w 0x25ea57ec61d126d 0x187447e4b0f8c3a 0xe841cf87789623 0xe863338d06873f)))) (q (q (q (w 0x26fa12ac255063d 0x10ec44b4b858c2a 0x4a463f8569086a 0x338420785410a72) (w 0x1cdc3808061109e 0xd5c4438d71091e 0xdbc17686e901ea 0xc844128386881f)) (q (w 0x7ac127c24f04a6 0x35c424787610356 0x103c14382ed06de 0x72400b41ab86ae) (w 0x296428c8d21159e 0xdbc24786e901ea 0x103c1ab81ab05da 0x166c1278ce68357))) (q (q (w 0x3d46b882870356 0xd5c1b782ed0dd2 0x353413586528357 0x215419d872908fe) (w 0xfa127c2f10d46 0x4a42a0819d0826 0x754019440f8ad2 0x34cc098835b06b2)) (q (w 0x87c2178d0883ab 0x23409780871a1a 0x363c6ba4435811e 0x1ca616b8b288ca7) (w 0x9d44a3895d122a 0x35a39bc94712ba 0x2e2206bc0bf0672 0x194c1b7833985e2)))))) (q (q (q (q (q (w 0xdbc12782f10356 0x7646068318849f 0x7fc12c884f04a6 0xbc4138804d03fa) (w 0x93c2cd859f1712 0xdbc1788a5f0d32 0x123c2078d7483b3 0x34d4021424f86de)) (q (w 0xdbc127840d0ef2 0x75624781d4849f 0x32a40f6800f04a9 0x19940e083e3035e) (w 0xa342f9821b046a 0x2b6c0ea824f003e 0x7561b7848f1aea 0x93e3e186230fb1))) (q (q (w 0x166c69983590029 0x199c00b42538b3e 0xe84129824f04b3 0xdbc0ea859b0b3e) (w 0x7566ab81d90356 0x335c699835903e9 0x22ea0fac48f09c2 0xd6c07b440f8382)) (q (w 0x235c0fa8d130036 0x123c26e8acf0d8e 0x94c12c884883eb 0x7d42cd859f0742) (w 0x123c0ea851914f2 0x7566ab81ab06de 0x7d6021803f09c5 0x15041ed80bd19e5)))) (q (q (q (w 0xbfc07b819d09c6 0x2f624781f5086a 0x2f41ad83590625 0x123c0fa839f0d42) (w 0x32a422b83e2817b 0x138a12cc32104a7 0x9641ad80f71086 0x7c14686a1035a)) (q (w 0x75424785f5017a 0xdbc0d58d7515b6 0x9a46c540bd9aae 0x32a42b483db0032) (w 0x10d468981f50252 0x35d456d848f1a1e 0x2f40d58d5706de 0x3c569425983aa))) (q (q (w 0xf6c3bc400f8262 0x87c00781f519ea 0x9641ad83590066 0x35d456d81d5091e) (w 0x2f46ab836f0356 0x22c44768712801f 0x94c689403390de 0x2f40d5836f091e)) (q (w 0x672129c00f003e 0x6bc18a854101ee 0x94c1ad835903da 0x1a640e0800f0036) (w 0x35d456d80bd0d2a 0x7640d5836f091e 0x18743e3400f9aae 0x95205ec7d90f86))))) (q (q (q (q (w 0x4c400a80bf0dda 0x2c9c36b419d851e 0xc8c0e0cc9d035f 0xd6410b81ed8632) (w 0xc72129c28d002e 0x95c0e083231976 0x2f4683826906b2 0x17d42cd8c8d04a6)) (q (w 0x3c2b5859f091e 0xdbc0ec8d5703aa 0xd6412b83208383 0x94e34c8131002a) (w 0x85c18c8337081d 0x2f210bc01706b2 0x95c0f640bd84a6 0x85c05e8d0706b2))) (q (q (w 0x70434a8699191a 0x3c2b5859b0b3e 0x3e6ab81d906de 0x14640ea81ab10cd) (w 0x3a05ec36f001e 0x35a0e0c36f14f2 0x54534825509b2 0x166c247801d0262)) (q (w 0x85c51a40d78b3e 0x1a5434c804b01ae 0x2f42cd859f0382 0x6ac0ec800f0a32) (w 0x34aa007c36f091e 0x35e6ce80bd8c46 0x327a0d5c0cd054d 0x7061788271009a)))) (q (q (q (w 0x84c2cf859b1b2a 0x361a0eac36f001e 0x3c0ea85191656 0x313c109400f86de) (w 0x3e1b7800f0b3a 0x756046808f180d 0x4bc6878ce9010d 0x9d405041d583aa)) (q (w 0x7666a189508143 0x257c4a482c1122d 0x255a0f6c9951346 0x32dc68c421795e6) (w 0x95611d81be84a7 0x26fa12cc6231b39 0xd5435f4313957e 0xd5602685cc862b))) (q (q (w 0xdbe2c5858f01ad 0x3c1cfc35514b1 0xf6e1478a5c8743 0x18c2207c4730f45) (w 0x303c1d0459d8bca 0x148454245cd801e 0x3c59b83a08beb 0x162c66f839e8743)) (q (w 0x344a1cfc00f0742 0x19e21d0c12f02fa 0x1744108831906ae 0x16b41628545196e) (w 0x300c59b85890d32 0x3c1cf85890a2e 0x84a108c5cd0d2e 0x30410880ad0b12))))))) (q (q (q (q (q (q (w 0x2b600786ab0b9a 0x31d2108c615119d 0x19dc00c80170086 0x7d20eacd0f03aa) (w 0x7d2109c5ed0bde 0x1842162c019002e 0x27121cfc0410086 0x263c4d9899d0e22)) (q (w 0x245416089468b5b 0xb0664589a112ba 0x10a2e6c6a317b9 0x14ec0978c75073a) (w 0x19b400c46538a72 0x12543298adb086a 0x343c05681d5073e 0xdec5af41d58b9a))) (q (q (w 0x344c18d8a390d66 0xa343368017025e 0x173468780ad03aa 0x840e887fc86f7) (w 0x17bc46987f70ff6 0x19ac1bd40218bda 0x173468780ad0042 0x5c0978d1283a3)) (q (w 0x754146866d190e 0x74424782130cd6 0x74605685cd1a1e 0xe7a0eac84318e9) (w 0x2a6a1bdc495092e 0x56456942438486 0x75221ac569043e 0x19ac0e880ad06b6)))) (q (q (q (w 0x139c4d041d1815a 0x90c2f44569936e 0x84c01042438262 0x101c21a40218d36) (w 0x90c2a08adb0122 0x17ac01081310bd2 0x17340e8869b0bde 0x9d46094021815a)) (q (w 0xd6c5198b7c83a3 0x1744137866d0032 0xe7c32982530a8a 0x84330837b0486) (w 0xdd41904213815a 0xf8430881a7063e 0x123c35986b10a42 0x5c097885f0d2e))) (q (q (w 0x84c00f828d0cda 0x84e01080ad0cc2 0x94e4ca88771345 0x12a1bacaef130d) (w 0xf8629083f71656 0x84e056866b0425 0x90c044808701ad 0x1ac42908a5f0cd6)) (q (w 0x1a6c2f685ef0bd6 0x2b401082130d2a 0x341400a839e8043 0x360c19042138b1e) (w 0x16c46268c748487 0xf6e12b83da873f 0x10d6176829f0ec1 0x116433680170425))))) (q (q (q (q (w 0xe7c1ed824e8427 0xf640e083dd03aa 0x116463a82130b62 0x5a0e0c0ad0042) (w 0x8422c81c10cda 0x148c35841c1815a 0x19841e982430d32 0x75600f81e90c22)) (q (w 0x234043828f0485 0x84e160899283d3 0x2eb419181ed035e 0x17342b581e9051a) (w 0x604436843503aa 0x842c7859f025e 0x198405681c1011a 0x2d542d641d5815a))) (q (q (w 0x11a41df868b0c82 0x148c0f682130c22 0xc8c2e88201034e 0xc8467484e506f2) (w 0x1ac451c86b3175a 0x75434b869f06f6 0x163c2cf812f0302 0x15ac05685cd0382)) (q (w 0x20b431a41c18042 0x297c336836e83ab 0x1a5401086b10a42 0xe6a0f6c0ad0382) (w 0x84e1ec85190096 0x21340208a1f049d 0x1062f785ed1886 0x672127c66b0b61)))) (q (q (q (w 0x104127859b09ae 0x840f68a5f0d62 0x2b40e0869b0d2a 0x4bc0c081e88083) (w 0x17b42f785eb0082 0x8605680210382 0x2b2020c79d1241 0x706010819d8cd2)) (q (w 0x150429c814d1abd 0x252c3d1890283db 0x93e4b28963191e 0xb060f082ef1485) (w 0x233a1b7c5a318d5 0x34ac6ce86690c3a 0x19bc2b3867114be 0x321a1b7c36f0d4a))) (q (q (w 0x1ac55a437b8512 0xe6e5fc841710be 0xe7e4e186431391 0x5221edc61f1639) (w 0x187c4bf41338266 0x4b6096885e8293 0x10d6309861f12f9 0x19a41b78ced0cd2)) (q (w 0x16b602681f889af 0x233a2e6c6151301 0x1e3c20145e98c32 0xe7442f438d871a) (w 0x2c7c47f4403889e 0x2f64496444f99a6 0x19a446746538906 0x2bac33cc6130cef)))))) (q (q (q (q (q (w 0x16841b786710d8f 0x1bb6627836f8b46 0x4ca201c4030a81 0x122429d86e102f2) (w 0x31ac58241338cde 0x19bc099854f0a96 0xdbc24486710dda 0x307c1378cba8267)) (q (w 0xd7421685390a82 0x135c1db84890ba2 0x32f465686e08ddb 0x14e42a0854f0cde) (w 0x4cc33886ed085a 0xe12099c36f0912 0x43c460436f85fe 0x4ce3318132885b))) (q (q (w 0x135c099858d1a45 0x135e2ef8d448267 0xd122c6ca971225 0xe1c2e8823d02a2) (w 0x184c4d843458702 0x16842d186c68ddb 0x1686099819d0ce2 0x39a2d1c5df1409)) (q (w 0x4cc5b940e78aee 0x1b1e68589be8aef 0x1c4626e83d90a51 0x2602376c4fd0dd9) (w 0x135c3fa4713875a 0x5c5ac8b3308e6 0x135e62480150032 0x22822b9c573074d)))) (q (q (q (w 0x1de601d8037107e 0x17121e5c3cb0ae5 0x19c42d08c4f08be 0x15ce2d08c4e88bf) (w 0x255c4b58d910d8d 0x15dc239861315c2 0x2cc4334857308be 0x168450a445f8cd2)) (q (w 0x117e33187ab08be 0x212162c0150589 0x123c0be81790806 0x19c424782c50dc2) (w 0x21633185a108be 0x354448384fd1219 0x26fc5a8894088bf 0x15de1d284a88ae7))) (q (q (w 0x3da042c66f0109 0x4bc42f40f78036 0x132e3ab84ca8b43 0x21604281330339) (w 0xe12099c36d0dc1 0x26420cec237047a 0x28c4a246c78e26 0x27c499471392de)) (q (w 0x2144b3478f9296 0x113422c85d68f57 0x26fc30989c8889b 0x11d423989968f8f) (w 0x306a3fac4a30fb3 0x2142d847f7964a 0x1a7c1d145ab8b56 0x9ac0df45b18d3a))))) (q (q (q (q (w 0x16aa0fdc1fd03f6 0x17ac16041fd82fe 0x1ff614b86c08ff7 0x20b634c86950581) (w 0x20fe06685030949 0x2962426c61f1395 0x13cc43848559656 0x339426f485f81c6)) (q (w 0x354059801d142e 0x2ce24386a50972 0x23c0bf810713e1 0x121c3448a1690cf) (w 0x219c5fa46898a26 0x108409e8c3c90cf 0x442437c6bd0d82 0x1f645bb48778fbe))) (q (q (w 0x246c311894c910f 0x1ed63da89249163 0x26a245dc3ad1305 0x2732469c9ad0c86) (w 0x2aac4ae48af915e 0x221c3ec898691db 0x221e2ef8d608fb3 0x27165b580850fb1)) (q (w 0x262a502c57f074d 0x25ea50bc99908e6 0x188c47e4a358c46 0x4244374a43920a) (w 0x2074415852d0a5e 0x28d4493486f8f96 0x27342b889ac94bb 0x257c0428952950b)))) (q (q (q (w 0x317a54dc5750ada 0x17843d040a98152 0x1c6c05480d1052e 0x50c2138adf0de6) (w 0x1b0435e84a1044e 0x2a60eb87e108ea 0x346470808511f1 0x116463a817f09bd)) (q (w 0x301434a86970bc3 0x2aae28c83d914f2 0x136626c817f18e9 0x220a535c51514d5) (w 0x1a9452f47f78fee 0x12e421b8a0e957f 0x2b6e3098b1c95a7 0x7d23e1ca610f85))) (q (q (w 0x15ac624878b091e 0x5436d81f314de 0x1e820fac019002e 0x209a2f3c47d0bce) (w 0x10c01e84f51866 0x13d600b8019002a 0x213c3e182611665 0x6400b8015007a)) (q (w 0x1f0e356826185a6 0x13d4413c8450c21 0x216400c804309ca 0x13d600a884f002e) (w 0x13d43fc8ac918e9 0x5c00c80150086 0x1f22108c21109ca 0x11b46118c4909e6)))))))) (q (q (q (q (q (q (q (w 0x54021803d07ee 0x367427280170032 0x36745348a250422 0x10c01e88590422) (w 0x139400b8019002a 0x1a9c2ab84b68423 0x127e24f82a489eb 0x30ca3fcc4871091)) (q (w 0x287c12c48458a42 0x9666958859109e 0xb323fcc5130ff1 0x5c00a82ed0bb6) (w 0x17745fb42cd8032 0xbec15c84750eda 0x9d446780ad0396 0x31741a58d2b05aa))) (q (q (w 0x5440082cd113e 0x1d7a2edc0170032 0x1f2412c8b2909ae 0x9d42ed86610372) (w 0xb3444f8d2b05aa 0x6400a88010f5a 0x20345564259802e 0x1d5c3c1878b0b8a)) (q (w 0x38c3b68771055e 0x1fe462487c90dce 0x1eb41a582590d4a 0x84400b8019002a) (w 0x227c69582d518ba 0x159c06b4259859a 0x312428c84e089af 0x21142d787c9066a)))) (q (q (q (w 0xb3444f8043007a 0x5c00c80151002 0x317426b802105f6 0x298c59980d704b2) (w 0x6400b8015007a 0x298c05e4021909e 0x6400b8015007a 0x15b462040bd909e)) (q (w 0x159c61188010f92 0xf405e8d9d108a 0x5c00c80150086 0x21417d82cd113e) (w 0x29a205ec0211666 0x367206bca7d0a32 0x200423a80d71b26 0x9d405e8c4914fa))) (q (q (w 0x19a417d88cf1666 0x10c01e8021010a 0x84400b8019002a 0xdca010c2cd113e) (w 0x1f0a05ec7830afe 0x8458e82110dc6 0x841ed40d78afe 0x10e41dd42599b3a)) (q (w 0x11b40a08d230d16 0x1e2c36b856b04e2 0x1f0c4038a4701ae 0x6400a8043007a) (w 0x8458e8211002e 0x95434540d784b2 0x186433b425988da 0xf40fc82591b3a))))) (q (q (q (q (w 0x2c7400b8019002a 0x35c62e884f0042 0x145461940d784e2 0x6400a8043007a) (w 0x170c3454259802e 0x1a6c0df82c50476 0x213c4138c7503f2 0x54021803d10b2)) (q (w 0x35c62480170032 0x9646ce85e904e2 0x8458e80d71892 0x10e23a8814807b) (w 0x35e01086791639 0x1ab412ccb7f100d 0x8458e8211059b 0xf461180d718ba))) (q (q (w 0x135e23086d287b7 0x54670834703e9 0x35c62e8019002e 0xb120fac03d1846) (w 0x15ac2ba8c49091e 0x201c523878b0dae 0x8458e82110d5a 0x308c06b8c5d07b6)) (q (w 0x6400a8017007a 0x35e2a88310807b 0x201c3ff8a4703e9 0x2ccc01e826105b2) (w 0x84400c8017002a 0x2b6a00ac021163a 0x295c16840178042 0xf63d08a1a8033)))) (q (q (q (w 0x620fac51b1865 0x546a9401986ae 0x1af2108c021163a 0xcbc35f42618c92) (w 0x22ac01042c58c96 0xf6e4ee8b228623 0x12cc25b843911cd 0x138622c86e0896f)) (q (w 0x1ab2136c26d0d15 0x13c42db45c389f2 0xe404188908b8b 0x18ac29645db806e) (w 0x1a340eb878d0d7a 0x18663c088168bd3 0x228a324c47515f5 0x1a5c25e467794aa))) (q (q (w 0x11b429344b5896a 0x84225ec5d50ba6 0x368a33cc66d0cd6 0x27144d1825313e6) (w 0x17441ad838484a7 0x1e2e30f89848ee3 0x8423d6c1250a7d 0x21e043808b0112)) (q (w 0x2ba2044c27103ed 0x1c44271408b8302 0x125c24a80868e23 0x1f261ad82108f87) (w 0x244c4c885031301 0x116463a47f998f2 0x117e22f8cc48fff 0x267c48984f71301)))))) (q (q (q (q (q (w 0x136426d46258c4a 0x136c2c8880189be 0x21262f683dd104f 0x5a427c3b307dd) (w 0x352200bc36706ca 0x203c62848598436 0x9d4394489f8d7a 0x22ae19d83188e53)) (q (w 0x842467c57115c9 0x27cc3d148e78b4e 0x24fc4cc890d1852 0x274e4e98bee8f47) (w 0x1ba238bc3690e2d 0x124404349dd85d6 0x114c31f44938926 0x9f461c8b6c93e7))) (q (q (w 0x199c33287c89437 0x29561298948943f 0x84252bc6a713dd 0x292530c6650cce) (w 0x2a9a052c01f0bde 0x20b45414a69809a 0xf4c4c2884d155b 0x2b260f085ed0c22)) (q (w 0x2dc45f7817d18a9 0x132e265875482fb 0x3b456dc2eb02f9 0xa3c04340ed9592) (w 0x16662cc8210851f 0x1662564c4590b55 0x1ec459045978b2e 0x25222ccc0e305b6)))) (q (q (q (w 0x24ec5e58575010a 0x15de2bb83f28f63 0x2852574c74d12b5 0x2da448c4aeb8b2e) (w 0x2bce321892a95df 0xe4a575c67115d5 0xe4e28c83d90bc2 0x1a8c35983791b15)) (q (w 0x1a8c36586cd0bf2 0x93c4518a54960b 0x294c3ab8be91ab6 0x2c643a187551056) (w 0x221c6ad424f95c2 0x2fcc415876f167a 0xd6c58c8a550dba 0xd1c33486791702))) (q (q (w 0x98a443c4e50fb2 0x107a52ac1b9102a 0x295449588fd0bbe 0x11d43da4a5597fa) (w 0x2c6452e804114aa 0x221c28c867906b6 0x1944398805f070a 0x54c32e883b08fe)) (q (w 0xb4c3588b050cae 0xfa020c6a30d66 0x9dc4a4403f81de 0x28e402040ef92e6) (w 0xe6437b40418d46 0xfcc1398ad1141a 0x844231845717e6 0xe146a08771068e))))) (q (q (q (q (w 0x2e04616804b049e 0x17c32d85190fb2 0x195c0a9847f0e62 0x1a8c358865d1076) (w 0x28ec52c865115c2 0xe12020cb050082 0x54c02f824f86ce 0x19c410843998cae)) (q (w 0x104337839907e7 0x1063518a5f160a 0xe6647e8617121d 0x10658286850081) (w 0x1bde33885970dc1 0x246205fc0bf010d 0x1a0241dc91d04ee 0x29fa443c08f011a))) (q (q (w 0x1a8c58286570082 0x249430e89a68083 0xd0252ac47b12f2 0xd0603680690ac6) (w 0x17e22b1c6590711 0x2e4c2964ad18ab6 0x23f41d6883e960b 0x24942bf8930907f)) (q (w 0x2c7e13b8754963b 0xa42592c67b021d 0x30dc49a429187fe 0x2c9e4b389631206) (w 0x304a598c1dd1459 0x842599cc3708ea 0x1b841b383650cde 0x10e13a804286cb)))) (q (q (q (w 0x1a5c1b284d10d61 0x134628b8a7086cf 0xb0634f869b0581 0x8be137822f1165) (w 0xac400081650b7d 0xca458b41659632 0x28fa0b2cd0302ca 0x14ba51fc69714be)) (q (w 0x29742b886c10c32 0x2e5c19083230226 0x31d4308835b034e 0x1a6c51f8a490cd6) (w 0x29c426984930d3e 0x340c23883671b0a 0x297c3da84d10082 0x1bba269c48f0d2e))) (q (q (w 0x247448d89270696 0x361426981651af2 0x13440208d0306ce 0x1a5c52f84870f6a) (w 0x30244374165891e 0x15c459183db0ede 0x23fc49f8939126e 0x594464888d1096)) (q (w 0x29c4272848f0f6a 0x340c23883671b0a 0x1344020869714be 0x188c4934165890e) (w 0xbb437488ea87b7 0x297c268836702ca 0x59653884d50d2e 0x24821b3c2751029))))))) (q (q (q (q (q (q (w 0x2d3459044d18c46 0xdc410844d38b76 0xe040b982fe86e3 0x323c20f41738712) (w 0xbfe4818969126a 0x1356177882d0d6d 0x125c00e808f0259 0x2a9c11981be825b)) (q (w 0xdec02682338f52 0xdee177882d1682 0x167c3078ca90a75 0x3634026821114c6) (w 0x2cac28b85190cd6 0x20b434b827105e2 0x125e0568a5f0cda 0x148e59583550a45))) (q (q (w 0x114c1c381790421 0x363429d8539104a 0x125c2918b4910da 0xbc413886970cda) (w 0x2b4020808514be 0x150465280d482f3 0x254206ac489025a 0x8ca096c9551536)) (q (w 0x1b4237423385de 0x7ea0dfc255037e 0x2afc0bc41fb814a 0x16ee3ae8178892f) (w 0x84c58584930725 0x293c614421387b2 0x1ffc16388508c33 0xb1e62d83610c22)))) (q (q (q (w 0xa1202ac0550541 0x1cfa142c6cf0ac2 0x8dc0374561844e 0x10ec1c1838102a6) (w 0x1bbe28a87508707 0x220a146c28d051d 0xa3e27584730de2 0x1374271851507c5)) (q (w 0x1d466608ad48de3 0x1ea64d88a19121d 0x132456180e31209 0x3ea436ccaf19ba) (w 0x15b44d040b98172 0x3e207dc9ad136e 0x6c09a40f98036 0x6e00d813690df))) (q (q (w 0x21a00ec01d0269 0x2d404341358516 0x4de2468086816b 0x21a098c131010d) (w 0x4ac04340f381e6 0x21e09380868257 0x4da093c2890269 0x31ec09341358916)) (q (w 0xa2e0bf83a0826f 0x21221d0c2870e2d 0x1f0c655448d8922 0x212627f8c088e2f) (w 0x7b20f4c12b03d1 0x139c1e541ed892a 0x6615580188797 0x34a212fc27d04bd))))) (q (q (q (q (w 0x13cc26944958082 0x21b625f886c89a7 0xa92413c515104d 0x25aa475c27b018e) (w 0x1a6434a8c630c26 0x2ec44b886a312de 0x252c4b886a312de 0x292606c8870947f)) (q (w 0x2a63f080a918a1 0x25aa52ec57b160d 0x2b044b686130cc2 0x142c56e880903ae) (w 0x28fe51f8969126a 0x29c62bd81610b6d 0x240a0b0c1610315 0x2f94165418b947e))) (q (q (w 0x30a43d782ed0006 0x258c27380c10d32 0xd1c48185750d4a 0x2b251fc97303e6) (w 0x1b6c2b88967058e 0x1a9434b8695068e 0x166c67a81ec858f 0x79c0f28b5901e6)) (q (w 0x259a0f3c0f5015a 0xb2c16481e71462 0x28fc4b282ed058e 0x25a44a5869912e6) (w 0x79e0c5896f0d4a 0x302a0f6c0f5108d 0xb2c35784dd0b4e 0x1a6434b8a4103da)))) (q (q (q (w 0x1b7c56441ed86c6 0x252c0f381ed142a 0x25820f3c18b12de 0x33405680671556) (w 0x25a44b18903164e 0x240a0f6c0c10d4a 0x1dbc0f689651852 0x3044b181e71056)) (q (w 0x62e0c5896f0d4a 0xbb40088523162d 0x12fc352818b1296 0xa3c21386bc83cf) (w 0x7b6441880903ae 0x296a163c1e5007d 0x193c35e40cb8196 0x1c1c441880903ae))) (q (q (w 0x13ac16f80cb03da 0x240c42988d108e6 0x16145238ae712de 0x220c3fb88070b0e) (w 0x12fc65888d1112a 0x25c44b7890305be 0x148e16f8902884f 0x97400a45859296)) (q (w 0x64c22c88b3070a 0x197432b87311aaa 0x9c4236868b0ca2 0xd8c1758380802b) (w 0x15bc3d589728b4f 0x187c4b7456f8af2 0x1b7e30a896a8d5f 0x16cc51c8b1905fd)))))) (q (q (q (q (q (w 0x14844b442ff92c6 0x1774358851905fe 0x30a217fc76912d6 0x74606081e703a2) (w 0x62c3b4c275083d 0x7444b2859312d2 0x177417f89030182 0x2b44b3847512d6)) (q (w 0x297408f41d192c6 0x1f5c3998c211092 0x20bc17c878d106e 0x15c423a882b1052) (w 0x214c44a86d709fe 0x25a42b8896b0bba 0xbfe3d784a285f3 0x24d458c80cd0e82))) (q (q (w 0x1cce57c87288b27 0x25ac23a85dd0b25 0x259c4b189030556 0x2d2457c4593815a) (w 0x2c643a0875f0e52 0x164c2818961126a 0x11d42ee82ab05f2 0x25cc4b5896312ce)) (q (w 0x74648180ad03a2 0x35dc008c2ed0021 0xbe60e8894b12d6 0x7440c58a391295) (w 0x2a0c52c41d185f2 0x35fc28f8b2a85f3 0x25ac0e886df12c2 0x15b4597810083a3)))) (q (q (q (w 0x164e52f8b168203 0x1b7e25287df0219 0x164a0fdc1e103f5 0x19a2c9c6a50ace) (w 0x258c49a80cd0ede 0x19844b647ab8b26 0x1044b88ac10fbf 0x25843d5881d03a2)) (q (w 0x1ccc4a547ab9206 0x1ee415b8a3914be 0x25a44b189350bee 0x146464789030a42) (w 0x25ca399c5930f56 0x15ac2ba83470dc2 0x310413a82d713f6 0x1ebc4f3873303ce))) (q (q (w 0x259464789350bee 0x148428c89691206 0x79e2c989630f56 0x294c5558c2912c9) (w 0x1ca4311876712c2 0x2be417689031296 0x2cac49a86b9123a 0x79c0e8859312c6)) (q (w 0x79e026823283a3 0x164e34c869518c5 0x164c48e81d10605 0x148c35643039296) (w 0x2bfa35cc1d112de 0x1ae44038733948e 0x25bc278866912e6 0xc0c4b4896503a2))))) (q (q (q (q (w 0x30c42ef87de8d73 0x1a9c2c28b1912c6 0x109a2c2c1d112de 0x9bc562442783a2) (w 0x175c5f881810d82 0x109c4b1851b185e 0x11b40c8858512e2 0xc0c15589650cf2)) (q (w 0x75c35c866912e6 0x67434544279012 0x13e4481458584de 0x744291896e8d73) (w 0x109c35c86ac8a47 0x148c4b281d112de 0x1a5441343038606 0x21f2213c3d90d2e))) (q (q (w 0x3641cd82bd0716 0x15c438a871112ce 0x1b5c1a8856b0ade 0x201c52389e70db2) (w 0x144435689631012 0x20040ae850b05be 0x19ac33c890312e6 0x234444a86610cd2)) (q (w 0x1a5c0e8896f10a6 0x25a41ec86110386 0x1a5418184270316 0x1a5c2f08b088317) (w 0x3602181c69507b2 0x62e0c5896b03a2 0xe6e16c827502d5 0x62c4b081d10d5d)))) (q (q (q (w 0x93e0c8824e8317 0x148e28783df09b5 0x15be05b81770039 0x15be2b7817710dd) (w 0xb6c357c6431221 0xb6c48a46b995e6 0x251a35cc6b9125e 0x1eae497891505c2)) (q (w 0xb9c1cf80c11471 0x1eac3578af305c2 0x842173c6b911da 0x25fa35cc35f06c2) (w 0x190c4c747ab8c86 0x1fde321899c8fbf 0x26ca07fc58701fd 0x20062ba85878c86))) (q (q (w 0x209e321864f0065 0x211e34d89d70925 0x1ba2424c5950cf1 0x40e8485385da) (w 0x21f604281c102f2 0x178c1df8da115e9 0x1aec47681e90bda 0x20c59e8b528bc7)) (q (w 0xd6c2f180a50386 0x1fdc07182e714ca 0x1aec33488af11da 0x178e59f871c814b) (w 0x2f7a44ac64319fd 0x3112481c5b31002 0x19a43ef8ae108ea 0x2144698a5f0d4a))))))))) (q (q (q (q (q (q (q (q (w 0x15c45f5491d8d76 0x139422d817911a6 0x9c4595868b14fa 0x22bc48187f70c82) (w 0x26ea481c6bb123a 0x214000491d8c86 0x25a653e87f69297 0x240c173871915e5)) (q (w 0x1cac34047198d76 0x9dc63286ae9207 0x1aec38c839f0652 0x275e09b817c92db) (w 0x3342bb4a3f85d6 0x1f5c2da8a6508b6 0x28dc40488110fc2 0x145428c8587073e))) (q (q (w 0x137c3ef856b09ca 0x1abc173857d09c6 0xf6458584930096 0x19e222dc6bb147e) (w 0x21f222dc45b01ea 0x1ab4469839f0e8e 0x200427986e3017a 0x15de35d88af0b0e)) (q (w 0xe7c3ef83a5051d 0x15dc42281f50282 0x1aec35780d90fee 0x17b430886690586) (w 0x2c2c33c803f0096 0x116c35d8a3f05ce 0x19e416382c8807f 0xa3e35c812705da)))) (q (q (q (w 0x19a4457880116cd 0x3643fb86bb0b0e 0x32dc05e88d28587 0x19a413784e5115e) (w 0x5fc2ea868b0bae 0xb0c33c846d0322 0xb9c320828f073e 0x116c3fb86bb147e)) (q (w 0xf4c1eb83bf01b2 0x28342e7403f807e 0x11b4290875d07f2 0xd1c52585c2817b) (w 0x19a430788af05a2 0x1fdc35d8a3f05ce 0xe7c147c03f08b6 0x1abc09386bb017a))) (q (q (w 0xeea05eca3f0096 0x8441fc81750866 0xe7c1e485210eba 0x1aec23680bd051e) (w 0x12c35781270c82 0x19a445740bd947e 0x234c3d78003140a 0x1f7c0e084730bee)) (q (w 0x1c640e884f30d76 0x1fdc2c38a650ace 0x18841cf428f88b6 0x1abc05e828f0587) (w 0x1eac35d8a3f15e6 0x188457940bd877e 0x2c2c1b581e8851f 0x74438c8586858f))))) (q (q (q (q (w 0x299416382c3108a 0x28fc02586bb15e6 0x2f63d580bd0cf2 0xe943ef8bff14c9) (w 0x2bfc2c3814103ea 0x202440387e1148e 0x28fc17385c30096 0x22bc1cf845b0fee)) (q (w 0x1abc35d83d30cd2 0x7d602588448283 0x744143836b0f35 0x19a40a081f50002) (w 0x2f42f683d318ea 0x19ac3d5803f147e 0x2f63118af2807f 0x1aec01f861f073d))) (q (q (w 0x7d61aa88948283 0x50401f8aad0179 0x16442ca8210807f 0x50616f86ae817b) (w 0x1ab2161c50b0d5d 0x11ac3b841418282 0x209a163c1910d0e 0x234c62885810286)) (q (w 0x1b045f88cb70fbe 0x175c34584e504de 0x15ac1a882c70baa 0x279436b86d919ee) (w 0x201c3f081d7148e 0x193432086bb1012 0x1aba0a1c19102ba 0x11b43d581410a1a)))) (q (q (q (w 0x50c14782710d16 0x19e401f88ed0c82 0x50e35d8669115e 0xd444138ba314c9) (w 0x291c36b86d90af2 0x1934404880703ae 0xfc476814102ba 0x1aec33488af0cf2)) (q (w 0x161c16181430b0e 0x1c6453241418286 0xa3e30284a68287 0x1f7c06684751652) (w 0xfc47682d704ea 0x1d8c3b786bb14ca 0x161c42f87f68587 0xab4161875d14fa))) (q (q (w 0x5041cf803f11da 0x2e8c41342c38d76 0x1b5c36c858106a2 0x1abc161881d1056) (w 0x57432688d314ca 0x23b433488af0cf2 0x1fda161c6bb007e 0x7043ae8a7d1002)) (q (w 0xe7c4f286d703a2 0x23b433488af0282 0xf5e16186bb007e 0x1fdc27288010149) (w 0x453e86b103a2 0x19a445786790ace 0x1d742c386a5007e 0x29635d8141073e)))))) (q (q (q (q (q (w 0x2bcc0528b2d0fbd 0x1d8c161849705ce 0x299413a83d71056 0xfc4768141073e) (w 0xc4201fc6af0d76 0x26ea052c6710cde 0x2bcc01f86430c2e 0x24720a0c51d1656)) (q (w 0x11b434542c3807e 0xc465f888b685cf 0xb0a173c27105cd 0x169447343d78c26) (w 0x313c0a181d08867 0x1aec1eb839f0ad6 0x2cdc30a87aa88b7 0x15ac161845b0b0e))) (q (q (w 0x116e35d83d7073e 0x1aec1eb8141073d 0x5040a185868283 0xe7c62781d108b6) (w 0x5062b586bb07ae 0x504457857512d1 0x50e35d83d7073e 0x116e595861715e5)) (q (w 0xb0c0a185870a3a 0x50e35d83d7073e 0x15c42c38b3703e9 0x22bc0a180ad11a6) (w 0xe7c01f856b0282 0x1a020a0c6bb07ae 0xf242908b370896 0x190402586230f56)))) (q (q (q (w 0x1aec1eb839f007e 0x2d241aa414395e6 0x1aec1eb839f0286 0x2d2c5bc8c508287) (w 0x1d0c61b8275052e 0x1b5c0d7882b0ede 0x1f7c0a08ae108ea 0xe7c01f80ad11a6)) (q (w 0x50c2c386bb07ae 0x1aba0a1ca650daa 0x5ec56688ed1882 0x2941f987f703fa) (w 0x19c41ae8c4f0cde 0x5042d9896d03a2 0x22bc53287df007e 0x1aec1eb839f0286))) (q (q (w 0x19c42cb8c4e83eb 0xa5c62281d0852f 0x50c45781f50b0e 0x234c23a8ae114ca) (w 0xf5c1cf803f015a 0x116a0a1c7df0d76 0xe7c0a182c30a3e 0x21520fac6bb07ae)) (q (w 0x1aec1eb839f007e 0x70c53143f383ea 0x50430e881315e6 0x13435784e514ca) (w 0xfcc28987f7078a 0x1aec1eb839f0286 0x50616181f50f56 0x7d40a082f911d9))))) (q (q (q (q (w 0xf5c1cf81430d4a 0x23da01fc03f0d76 0xf4442741418b2a 0x7d61b886e08287) (w 0x1a9452f85671161 0x3ca17cca450587 0x3344c443718bda 0xb6c49943f39216)) (q (w 0x2c42225cd7911fe 0x260a22dc3c516c6 0x1d7c22d891f101a 0x295458f87410eae) (w 0x165a22dc9ed0bba 0x12e2286c3650ce2 0x15de5fa8d6b0772 0x161e00081c103a1))) (q (q (w 0x15b443880fd0b89 0x13dc57a40fd8a16 0x1a9435045a5878a 0x1a6434f84b28c1f) (w 0x184c33089c08d03 0x137c2ca8d6a8d0f 0x124628b84911806 0xeea34fc2750e81)) (q (w 0xfdc1ca8c0f0d4a 0x842357c52107f2 0x1c6618c836b06d2 0x105631f84530829) (w 0xf4c1fc84af1995 0x1ac41f0804b0cf2 0x30b41e9c52108da 0x1a7c4af44af9b0a)))) (q (q (q (w 0x137c0bf85768d3f 0x121c28986a513e2 0x74419485be8aef 0x1e6e52486e88e8f) (w 0x257c00189af05da 0x3bc13a87af0382 0x26544e288150bee 0x245c17084f30ace)) (q (w 0x6e46c284af1372 0x2aac4d189311292 0xa3435044af9b0a 0x24c4257870e8d43) (w 0x1c3e3d1898a895f 0xe942da8be1074d 0x261a3d1cb4709ce 0x17cc20a47ab9776))) (q (q (w 0x163c55b4415803e 0x2fa2f9c543025e 0x5640aa87ad0826 0x112436740bf8f86) (w 0x23cc14241598d96 0x4bc4ff415982b2 0x1c5c21f853e850b 0x297c257443f8f86)) (q (w 0x1c5e44084b88893 0xb5c3a347ad8766 0x3bc4ca8917019a 0x252402089cd0382) (w 0x21445240ef810a 0x1f7e30f88d48e8f 0x33c23fbc2e51181 0xa8c50e880d17f6))))))) (q (q (q (q (q (q (w 0x247a400c32904ee 0x23f2406cc1111c6 0x112e225891b05ae 0x205645a887313c1) (w 0x17c413c51b185d 0x6840df484585ce 0xbc41388a6303fe 0x6fe02684af0343)) (q (w 0x26bc34f879b12e5 0x270405685dd163e 0x12bc17889c51346 0x3bc5c041ff8006) (w 0x297c416895f04a6 0x294c0ff8949095e 0x26e44a485f70f5e 0x14644e2899509ca))) (q (q (w 0x1122077c1bf122e 0x12bc59580ef0d4a 0x3bc2dd84ae81df 0x12bc1aa80ee837f) (w 0x7fc5a484ae83ff 0x1a1c4e540ef81de 0x3bc42641ff81de 0x6445304449930a)) (q (w 0x110e22185b6895f 0x15ba2ddc0ef1779 0x38c08746879772 0x139469b88e48d3f) (w 0x139c3b58d368f37 0x159c46e88d90ed7 0x239447a864314f2 0x188c46a83d30082)))) (q (q (q (w 0x1d4027803303e2 0x144029807100e6 0x1dac46e484d8cc2 0x23541e9839311ca) (w 0x23d446c86430c46 0x1a5434b86a30d4a 0x198401981f1109a 0x1c40398075009e)) (q (w 0xce5e2805100a6 0x14c01986170abd 0x1cc0288075009e 0xa1c61f403380e2) (w 0x49c1d986808727 0x1dae3fb88c88d03 0x1fde2b6857501a1 0x23a2426c66b0d71))) (q (q (w 0xcc462861315b6 0x235409b88e8909f 0xcc462861f0c26 0x364216484f909e) (w 0x16e3b5805a885b 0x26434f48958fee 0x213c466876b012e 0x5432d85f88d3f)) (q (w 0x17c2ea401585ce 0x19bc1088191049e 0x19c42cb82e704e2 0x165446e424f88da) (w 0x165e27284f90bae 0x15ac46e80d914d5 0x29cc36b869f021e 0x1ab44038811148e))))) (q (q (q (q (w 0x2640c888c10b2e 0x23e4236876b012e 0x19e430988e90cd2 0x165e30988e9021f) (w 0x19da278c4f11129 0x138c468845f0ad6 0x38447c81e90afa 0x17b433c86690116)) (q (w 0xf6434d85eb0bde 0x239427888dd145a 0x1aac30988e90b2e 0x1f7c42788cd0ed6) (w 0x119422c85ce8b2f 0x1afc56386d88d3f 0x202440381d7148e 0x187c08788d48fbf))) (q (q (w 0x16a087c61311d2 0x237458d856b1a5a 0x23a408788e509e2 0x213e30f88d50c26) (w 0x15ac539842d09c5 0x13f4356805b1022 0x124c1ec884f11b2 0x25c04c84f111ba)) (q (w 0x77430f88d50ed6 0xcc462861311d2 0x16e08788e50b2e 0x23c2087c66911f1) (w 0x23120eec05b0082 0x16c47880331656 0x23c46cd80c0885b 0x1dbc52f84f180b6)))) (q (q (q (w 0x14643ea88c111aa 0x2a3c46c842d0f36 0x16c47885b305e2 0x2392216c033118a) (w 0x16c478842d1442 0x140c43b84f08b2f 0x25c04c80cd05ae 0x165c21388c111aa)) (q (w 0x145c46484d5119a 0xcc462842d11ca 0x2362213c05b11e2 0x10b447284270eba) (w 0x2302213c05b11e2 0x109c46e810f066a 0xd2c4fb88c0885b 0x23840e088d10652))) (q (q (w 0x16c47888d9085a 0x23740ee88f5021e 0x2c943ea410f884e 0x13943cd80e305ae) (w 0x1a943ae86b71182 0x25c04c82f1021e 0xcc462805b11e2 0x233204bc42711ba)) (q (w 0x16c4788097155a 0x25e4648033118a 0x2cac28c804d0341 0xcc462805b11e2) (w 0x43c28b8b2a821f 0x16c4788033118a 0x23e419a88c8821f 0x230408788dd0a1a)))))) (q (q (q (q (q (w 0x77453688cc83bb 0x16c4788033118a 0x77454a88d883bb 0x23c20eec05b11e2) (w 0x235219ac05b152a 0x147429088d91006 0x143447c857f03ba 0x43c46e805b11e2)) (q (w 0x13c02980970abe 0x1c4039805100ea 0x236461b88c883bb 0x4043b788d50df2) (w 0x16e427988cd0faa 0x77447287f709a6 0x231404c809b08f6 0x157c02d88f10066))) (q (q (w 0x1d40278053012e 0x2374038807300a2 0x1f42019c8c1021e 0x1fdc2798cdb0e66) (w 0x230408788dd11ca 0xcd2027c03301a2 0x2384056804f0a3a 0x16c47880970066)) (q (w 0x9438180488067 0x13cc40940258066 0x13e1aa81a08093 0xca440e87630355) (w 0x4b436b405196a2 0x216c3a8405393ca 0x14c4158829167a 0x9d462f405383a2)))) (q (q (q (w 0x14c6ad8d31031a 0x20a43b787d917d2 0x26aa029c6d71056 0x225c496405b8082) (w 0x11a433089bd0c2e 0x1c62fc86510082 0x33b2039cbd308fd 0xfb409c40758082)) (q (w 0x9bc1088a33050a 0x199433380730a66 0x1a5c36880e908fe 0x1d403886cd0d32) (w 0x194402089450cc2 0x22c1b08aca812f 0x12bc1c28a61068e 0x1a5c074826f0682))) (q (q (w 0x198403a80710d9a 0x25ba045c6510082 0x1d0c58f827515d2 0x15c429687cb0eb2) (w 0x1fc403789b5029a 0x16c5a784750116 0x3a44c883fb012e 0x198c4e586d10bba)) (q (w 0x19444a2807500e2 0x22e3308041137a 0x25bc4898277083d 0xc6c4b740978e9a) (w 0x9d45f983470696 0x5342b8809712b6 0x11d43f8806f136a 0xb9c1b082f28133))))) (q (q (q (q (w 0xd042578389070a 0x264402d809904de 0x1a6436885dd01d2 0x29844de86631396) (w 0x198403a80710d9a 0x2663288041128a 0x8bc09c8bf907d9 0x26423f8073050a)) (q (w 0x3a4045863f14c2 0x1a6434b86950da2 0x198403a80710d9a 0x1ce3288041128a) (w 0x6c5f980971985 0x6e4b7821d04ee 0x267c4e882ad0125 0xe8c1e887cb077e))) (q (q (w 0xc6c089812b1842 0x15c400d821b1a5e 0x26d423a866514c2 0x10dc02d863f19aa) (w 0x1b406b842f0ab6 0x198c4e5807300d6 0x1b4434a86970d32 0x1d42ee80710d9a)) (q (w 0x26444a28661137a 0x6e328804101d2 0x221202dc7b1127d 0x204c446407189e6) (w 0x2242039c0390076 0x221427980731472 0x21445e88a90aea 0x1ce30480ad0d4a)))) (q (q (q (w 0x1824039875d0159 0x1d630988b480e7 0x1434454407380e6 0x22e2bf856d01de) (w 0x193c326813d0809 0x14b429786bd0d82 0x1441980411172 0x75c03c8009000e)) (q (w 0x1f9c53a87bd0f1a 0xdc2bf84cf0f82 0xe403988a508f6 0x2212002c0750076) (w 0x159c446889d0bee 0x143445486151132 0x1ef43f08005117a 0xec03a808b099e))) (q (q (w 0x1cc452847b006e 0x1e3388432800b 0xce44444009942a 0x228430a86171132) (w 0x2222002c075000a 0x22b455588990c46 0x2aac026804f000a 0x223201cc005115a)) (q (w 0xdc1d686df019a 0x22742748473006a 0x2242039c0391142 0xb8416b888903f6) (w 0xe400288ad111a 0x1cc16983e9009a 0x1d63a388bc80e7 0x1332039c0731109)))))))) (q (q (q (q (q (q (w 0xdc01d85751b42 0x1cc3ae88a909de 0x22f2039c0391142 0x1445680730cd2) (w 0x21c42ba807480e7 0x1d601b803b099a 0x1e603985671131 0x1b042db84230ac1)) (q (w 0x2d1c5d285f70332 0x1dc419803b1172 0x22f42ba87d1102e 0x228423984e71946) (w 0xcc44e87af0072 0x28ec16985da80ef 0x1f143b980770e46 0x1e444e84e7074e))) (q (q (w 0x22a445e85750076 0xee44680391142 0x159c44e8c371109 0xec04288a5111a) (w 0x1ebc03988991152 0x334276810c8077 0x305c44e88851af2 0x14843ae8889111a)) (q (w 0xdc392803b1692 0x226401c88a1006a 0x13b4442403580e6 0xd4001889d0ef2) (w 0xde3ae80391142 0xe4450807100e9 0xdc45480350006 0xd430f88b4806b)))) (q (q (q (w 0x22341728884806f 0x22d430f88988073 0x211c4f1403b806a 0xd45c5407187b2) (w 0x1c6424807080e7 0x224416f85db1119 0x279c01b8899147e 0x221401a88b5100e)) (q (w 0x1445680731112 0xdc5e8888c806f 0x227401a88b5110a 0x274c5858370806f) (w 0x1d61ec82eb13aa 0x221203bc5fd006d 0xd445a86ad0a16 0x22e45985d680f3))) (q (q (w 0x11b433c8191108a 0x146c00288ad04e2 0x1e4454803b006e 0x202201bc0731112) (w 0x22e401b803b96c2 0x19841eb403780ee 0xd445a8005115a 0x1601b80771172)) (q (w 0x1401a80391169 0x11d427e8a5a800b 0xde2b784de806b 0x38201cc6d71541) (w 0x25ba039c5ed0bde 0x10bc20a407799b2 0x187c4c1407991b6 0x25e30b88fc8127))))) (q (q (q (q (w 0x2b7a04cc033039d 0xcc383409b8066 0x35e019870881a3 0x1c3202ec03300b9) (w 0xcc37941018066 0xcc0028a8c821f 0x140198714825b 0x1401989de8273)) (q (w 0x73e00286e48333 0x57a0eec0050dd5 0x9120afc033000a 0x1400641fb800a) (w 0x4260028108801b 0x87601980050499 0x8be019800515ad 0x1bea122c00510c9))) (q (q (w 0x14240424d800a 0x140198ab8850b 0xbce0198c2485bf 0xaea19ac0331879) (w 0x1411f42bb8066 0xcc3c2423f8066 0x1401989e88683 0x14019802886e3)) (q (w 0xcc00282908053 0x1401980a88523 0x2a6019873e800b 0x132a019c0331029) (w 0x24ac07184f70bca 0x295430e83c511fa 0x1b9c59d85a4874f 0x2c7448c88fd123e)))) (q (q (q (w 0x73c04d43ad9246 0x24ec23d893c878b 0x4e60ee813887af 0x26a202c7d70f45) (w 0x359c4ad44159992 0xa4216ec2dd125a 0x2144d544238452 0x26d44cf8c850ada)) (q (w 0x1f0c098853e884f 0x314c20485d0885b 0x122460f821f0406 0x1ba21bc01f011a) (w 0x309c2068ce9017e 0x272205fc12f0636 0x75436b446995ee 0x7564e589c30e42))) (q (q (w 0x1ab44038a470071 0x15ac0ea808905ba 0x1a2a01cc08507f6 0x10ac218803906f2) (w 0xb4440d808f082e 0x2eb40bf859f0be6 0x7a40d181a70402 0x14d4101812f0642)) (q (w 0xa3404785a10302 0x7a40d6860f0912 0x12242d081810642 0xe6146812f011e) (w 0x23e29a80bf0405 0xa34244818102fe 0xd6c61340398072 0x4bc14680391a36)))))) (q (q (q (q (q (w 0x2fe01f86bc8073 0xd6c689808f0485 0x23424486990516 0x23e01c801f025e) (w 0x2fb460f82151a11 0x4bc24484130406 0x1dc20bfc35b0072 0x152c68481a38456)) (q (w 0x5d41ad812f183e 0x10dc034888083ab 0x12240ea843f0976 0x23c01c801f025e) (w 0x68c68d41d582fe 0x75455b854b1a12 0x17120d1c35b025e 0x26844db86ad1516))) (q (q (w 0x16da100c9c91916 0x1f5c35689b5084e 0x2fc40e8821145e 0x147c23742018402) (w 0x13940c282d30402 0x5c406a84e30702 0x3424118822b0346 0x100c2a6854b066e)) (q (w 0x5fc0ea8ab71a36 0x4bc244808506b6 0x23c01c801f0be6 0x243c27c899a8073) (w 0x24dc04f8960811f 0x5c630e89b081ab 0x5fe4bb861d1335 0x50a0b8c17112f5)))) (q (q (q (w 0x13cc43641438a22 0x75643386888347 0x68c43684ef1209 0x81c10282908347) (w 0x15f433584d88403 0x2342d542039636 0x16c414642058122 0xb7630989a68517)) (q (w 0x1d8c25186910545 0x2074360435b8ede 0x1a8c4d680cd06b6 0x20d44bc435b94be) (w 0x1dbc6148067132e 0xb5c4a986c1103a 0x1a8c4d680cd06b6 0x2e244bc435b94be))) (q (q (w 0x1dbc6148067132e 0xe021bcc2f1019a 0x26b405f8271143e 0x7441bc881d05e2) (w 0x26b41ad83230652 0x26921adca5f0d46 0x140c27f89791692 0x30452f435b86b6)) (q (w 0xd6e485835b06f3 0xd6e1ad8abf1311 0x7564fc81d5141d 0x1012201c617134d) (w 0x1fd2202c76f055a 0x1f840eb8c5f0ffa 0x1ba406c807f0f7a 0x26b400081d105da))))) (q (q (q (q (w 0xd6c51c80c10d46 0x139c2d984990fb2 0x2e22215c0ef132e 0x10ac311897905da) (w 0x1ed2215c35b124a 0x2494201835b1556 0x3104485440386b6 0x2e042158953127a)) (q (w 0x100e20189970b66 0x26242b3835b0f69 0xf4c4d344038806 0x2494311861712f2) (w 0x1a1c633442b86b6 0x10c617686e906ae 0x100e201842b1349 0x249430b8669134d))) (q (q (w 0x2ed41adc35b0806 0x167c3ff442b924a 0x5a21bcb1b07b2 0x298221fc6e10cde) (w 0x2141ad446f8072 0x11fe2ba856d01de 0x248a240c9b3133a 0x266a265c92708fe)) (q (w 0x2bea266c9b108fe 0x19a43ec803f15c2 0x30413b86290d4a 0x134e3118d38899f) (w 0x31e06380cf0789 0x66226ac14b0add 0x11bc0e044d98e9e 0x31c2237c6d51702)))) (q (q (q (w 0x11bc35281d10daa 0x2e04330800e88df 0x198c077846f0cc6 0x132c2b384d2801f) (w 0x1a9452f808501de 0x1334225845a88df 0xbe43348a5f0556 0x9dc35286bb0ace)) (q (w 0x15ac5c08c4f03a2 0x133217cc46f00b6 0x297c26586690c2e 0x120462781d1099e) (w 0x3bc042856b001e 0x1b5443e8b8088b7 0x2e1217cc2f908b6 0x251a22dc9830cd2))) (q (w 0x11be28689b71882 0x120633487970d61 0x26844c9846f0df9 0x120428c851f01f6) (w 0x116c2868085122a 0x7dc6690f2e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139653010489403),(1,3383639),(2,126035128790719469157810180),(3,17114587351),(4,17114521783),(6,1842008533760098308),(7,1121525514865655903),(8,136904298799287),(9,855784545857093782),(10,139103322054825),(11,140201558532199),(12,873801144329355414),(13,16980467832),(14,981891931754954907),(16,136903023509662),(17,1387139475112747028),(18,2804229382568962916361),(20,2877975834164675854366),(22,127006143865001),(23,126455112851618),(24,93091900048575592447320089),(25,614054530138126393590352691218),(26,4464548965035050205204),(27,65894427130826514442191003),(28,120410818961567),(29,25301065836),(30,4464553466985208807474),(31,15704498285),(32,2072825),(33,240187873819958730494038016025),(36,240188780588173468155540455449),(37,1376393),(38,1638537),(39,136902620815496),(40,37782068075191210762076185),(41,343046002621474334438081924667977023340597),(42,4611956265194912890916),(43,3219739),(45,123159664386100),(46,1842014031989407748),(47,15906611389),(48,855785096552456355),(49,14094897809208430493775),(50,12617969311018801291286),(51,1531270607449301012),(55,13691617436),(56,1040455223410761897),(57,1040456322922045591),(58,1040449724912951465),(59,1116994974384062515),(60,71335294322393141763981475),(63,12618144956902162472982),(64,11400659827144530518054),(65,11437233557519181594646),(66,2089179),(67,873801142919995547),(68,101166412513444),(69,68010047283614822002065567),(71,1035945570160394329),(73,138551887888505),(74,103366625961301253300936735),(75,11275132952),(76,255039224581488759049782706180),(77,1747438439814627332),(78,8437715154446058632630768436035609),(79,1711436585125765173),(80,11363577188362450542617),(81,4612172439626495467540),(82,17114800343),(84,22971214034791723016847364),(85,10182981076687983411221),(86,136904634491092),(89,75264118746180303827042500),(90,106663500800149),(91,106663500800151),(92,1099002568255127703),(93,125731495252644226545369113),(94,123710025162926),(95,25503285373),(96,16712114228),(98,208915598319661),(99,210472778704296257388619669508),(101,36573253053150557477511193),(104,1769956437951479812),(105,9335061410429848117417),(106,14020426318207704203336),(107,1783467236833591300),(111,93696436745360302324047897),(112,968380583385489559),(115,103366736641765695558180895),(116,16980467925),(117,10256777031044749778962),(118,1144041311227420798),(119,17047691390),(120,13422764084),(121,968380584794800279),(123,100066498166935),(124,117658684211351),(125,140204646015100),(126,871613155279033729358605000725),(127,115465033918149040544563231),(128,1823999633479925764),(129,3468384250459064942612),(131,1035941177416278213),(132,520014602124716410713876761504570780385284),(133,117112149319766),(135,1805985234970443780),(147,13020618931),(149,873801142920011931),(150,213860246470686),(152,986394983572717723),(153,140202632241335),(154,14295916706),(155,1040442027123564713),(156,23576488659887275137712132),(159,11437553315291949621270),(160,8302007728900404600991),(161,968391031833305283),(162,15495535255487798001684),(163,927843789497966747),(164,128656283213930),(172,1139544861915652283),(175,69786640229295907529778241769937715204),(176,14094609578827983323160),(177,1062978719441445059),(178,136903627792584),(180,103367843513966311968006217),(181,115463853326510728799469599),(184,1035951073020084265),(185,1008927825183834288),(188,136903896236201),(190,1040432681274720425),(191,1035945575461863465),(197,16443195450),(198,116560783286356),(202,123156108132508),(204,215509513912350),(205,14362566807),(206,130304879992992),(207,126034132481866612198375459),(208,1121519465940721800),(209,846820507485345287157171544146),(213,93090424327064095132254233),(215,69827377741884),(217,123156577591392),(219,73752592523266994365243547),(222,71335294173751263377039523),(223,139654688628862),(224,136903896236219),(226,11363577187812761837597),(228,855785096552505507),(231,1751936541212688388),(232,16711630906),(233,10847144907794660253730),(234,75264118764194702336524470),(235,3416445),(236,963886880704323638),(238,1787965338231652356),(241,871596833895011703874713255960),(243,9187518990184724373666),(244,8633950029289935356063),(245,1035923583082487970),(246,4612231001816760426552),(247,1035927981531652258),(249,1720444883154165822),(250,1148539964596117678),(253,1769950939722170372),(254,1008928926440472727),(255,17047576702),(256,264946674236744958718098243588),(257,1040455773166674121),(258,123160269340847),(264,13825851550),(265,75264155635163201545887912),(267,126457260458038),(270,314460346836157933512206548996),(274,36573253062157757671997462),(276,12765570287405265018909),(278,1400997),(279,56493974883377428374704869081222381572),(281,9187518980837935956104),(282,1099007515789058211),(287,6896237168380960049254436169859076),(289,70729171052474814881349786),(290,1751946989861617668),(291,1342104577746755623),(294,1769961388371099652),(295,140202833682601),(296,855784546461147305),(297,628938225310561773970174705717),(298,15906152610),(300,207266465456219),(303,93696436884974090198638617),(304,208915598762061),(305,13422108696),(306,1121526613773295805),(310,129756332138665),(322,1787979085415464964),(325,909835989534859443),(326,13020651699),(327,12544276909216625893396),(328,264946674236686412472698241028),(331,17114603707),(332,841825826218405933860268695589),(335,1103504516601798815),(342,3449175),(343,3416373),(344,1144037463138041908),(345,1148521271623344282),(346,136904298897591),(347,3547445),(349,948300458099523997570186256388),(352,1121523314969731241),(353,136903493337142),(354,1711436585058607149),(355,123709085409439),(358,4686017983609559515192),(366,126458467917914),(367,8376902593699007187147768742764548),(369,8120639529),(371,129757473218729),(377,255041340828965974745089818628),(380,1121519466879885407),(381,981897980142665818),(382,169328549183493),(383,1855531430693191700),(385,1103508916796055753),(392,1013431976244879532),(393,138553901777020),(394,210564866211900),(405,13872708214693944533032),(406,92367097372725),(410,32946032764349315459284996),(412,136903627710633),(415,139101912670395),(416,22971841336692315527544836),(418,9298226478424239046832),(425,1139544861982859477),(426,136904298791081),(429,16711893082),(434,2089182),(435,240186060320548844108018647065),(439,8265136745005750550686),(440,25692219515670119061798916),(441,23019380830),(442,767587509710524341666581987366),(443,8302034751047790485689),(444,16711491636),(445,9187518998432873636009),(446,129756332269729),(447,7010609525906256240800),(449,1067474620473901240),(454,3320792278522405650501),(457,102816686727334),(460,15436415000),(461,115463853326546462927396895),(463,1135043461243666541),(464,1058448729051619482),(467,38884584370719938784610323057433042994),(470,5152271845869563517155968920510504),(472,11953868503918762827842),(476,112163609419970),(477,116561924366530),(478,121510263587013),(480,12617996333166656823363),(482,22972025741072761161400324),(484,129757473218735),(485,12618036870511105581135),(486,12027664488512367419458),(487,8634080632029593223327),(489,1121523315909402792),(491,119861129404468),(493,123156577386569),(496,1121520016233668806),(497,1035941177416278210),(498,1035945575865450695),(499,1035945575865442498),(501,37782916629923850497703956),(502,8191322758109673889942),(504,995399983804268701),(505,981901273039544341),(513,139654688620634),(514,1062279801119269432284337070165),(519,12617996332616766644249),(522,222852178285389729306398310404),(526,116559507824724),(527,29622261631759766293725209),(529,470968576149794289299264083614695965310980),(531,1117015867252473951),(532,15827792847988184399940),(533,14631108698),(534,8117553791814291906722),(536,1121516166600679607),(537,140202699579566),(538,15436677241),(539,8523413695980551971017),(543,17114579047),(544,76775312950217184135258313),(545,106397868775002447660253216),(548,17047289982),(549,100066832883765),(550,123709555335328),(551,12214804537),(559,136354475966553),(560,139104127639708),(563,3481963),(564,14020660539472852377660),(575,136895707996247),(577,15436415097),(578,123313754401981196552126482),(582,1040455223477985475),(584,9187491976834304204982),(585,14430134434),(586,76472085123385532864782395),(587,16711901353),(591,762597965935537946531792830500),(599,15772426401),(602,990910679573102740),(603,604186376143618027993171329179),(606,74961702850860256048349344),(608,4612231013362437890104),(610,15436030004),(611,1531272257522278419),(616,116559507521609),(618,119859452272791),(619,9335151508813493272732),(620,164382223220766),(624,17114456254),(634,9335065929974743187604),(637,8302039257394988941488),(640,1008922878186299481),(644,136354475868249),(646,2089185),(657,69823768117495333209653455),(684,1067482319404376277),(687,569483248557709473859642834972),(689,1139544858761298096),(691,16711852233),(692,9298167937122211405909),(695,119857237680279),(697,1711506412301762619),(699,75263565330341245471998134),(702,1040449725718405270),(706,114361961390240),(707,9372067508911668363432),(710,5030334716937193721213767752572983),(713,134705678049449),(716,2576098778990725929651257982918681),(718,1630362445917511722),(721,32342234058941789287006258),(722,103366958029716177233043481),(723,1148521271354851497),(724,1144037465621479638),(725,1008928926440472734),(726,900816693840101540),(733,17047027838),(735,4611956265194912890900),(737,1693419986183716889),(742,136352864600167),(744,13691756731),(752,69823805015487630146158790),(753,11474446824332170059831),(755,1878059874324602930),(756,15385147566257703993435),(762,75264118786712150382067913),(763,12544222866021097578521),(764,16980213949),(766,2072789),(774,15532581896262875619353),(780,1391660119317979161),(786,136353804779609),(796,3449189),(797,8670992136225057816730),(804,4612172461069321281586),(809,16644882600),(811,16980484252),(812,139104597016737),(827,38387859308217061452742711),(828,1892510),(829,3449113),(832,8117540287063193477299),(841,237501088940082),(847,123709823844559),(848,1099002567986790587),(855,9187491972986416210056),(860,13825990839),(867,1117009269243183173),(868,128657222557782),(881,25301082206),(883,11437373172956055117849),(884,102816686727318),(886,1035951067718426709),(887,1013428127551529110),(888,569520428339951007454146871446),(890,1148520721666203814),(891,17114603710),(895,12987079838376621965392),(896,842274297670394025),(898,572023679438487608),(901,130869835760325128897200163),(903,67707742059698685341220919),(904,614088083216772623535689056406),(905,74960263567918360152178708),(907,73752444949314404689141916),(908,7600905337914900496554),(910,14093884482798926389303),(912,136355146301539),(916,11363577185613537116185),(917,15839387824),(918,3547417),(919,3186971),(920,1067481769648562348),(923,11364329356575061483556),(924,11363577187812560371741),(928,227055728476210),(929,231453774987314),(932,557140121031371536258101895318),(933,136904298897592),(934,139100771770522),(938,235302065684530),(939,3514711),(940,3514715),(941,3547451),(942,16711950549),(944,1099002567986733239),(945,3449141),(946,2924853),(948,29622261631759766427967513),(951,3449173),(952,918837140133249183),(953,3547447),(954,4685936913868196036687),(957,3416379),(960,3383643),(961,12618144953603694714902),(964,104466222612649),(965,139651399532665),(966,3416411),(967,14020363265613897760822),(972,30830375736082308503060484),(974,116561655005225),(976,229254751731762),(978,1765455589385273416),(980,13872987494497301348405),(981,8043744303014377939028),(982,73752444949314405024686236),(985,230905831325756),(987,17114603679),(989,210015244476503),(991,1013430876934693071),(993,14698569890),(995,138555109982332),(996,113262516986030),(998,15906726044),(999,93091900048575593386844185),(1003,3514721),(1004,119861130461267),(1006,3416421),(1007,13909637753080873197676),(1008,3416405),(1010,3449191),(1013,3383659),(1014,3416427),(1016,139103322218668),(1020,136353670561881),(1021,9187537021625664159913),(1024,93095110286487160137121845),(1026,1040453574143271080),(1029,139104597401788),(1030,6896549167658829980757673956933652),(1031,3121493),(1036,103367622112502831380881433),(1037,136354475982937),(1041,69827377856574),(1042,15033704603),(1043,1013430876733251744),(1046,1121531012893302953),(1050,1121514518205620393),(1051,1878054926387961875),(1052,123159664599129),(1053,102265856090152),(1054,999917878962200774),(1055,102764893156103299461980200),(1056,242662847204281874212022796308),(1057,13356228766),(1060,127008694329559),(1062,15503712439),(1064,571995401465880107155968999574),(1065,136901748514966),(1066,136904634466504),(1068,1058449279075770522),(1069,229256563482677),(1070,8523409190180961566774),(1071,12618009845614806229017),(1072,6288116494234483464275679225823288),(1076,6288116494234482923782149209735209),(1078,846820507485345285507501449298),(1079,981874339568910491),(1080,12618009845614873600022),(1082,990912328840634522),(1084,15704285236),(1085,139101979877552),(1087,756671264362012712),(1088,13087506581),(1089,1693419986183954488),(1091,139653682086047),(1093,9002984002601856041117),(1095,93094003481842737564024886),(1097,4685914399168258334775),(1099,15839396009),(1101,1099007515990450354),(1103,4612172457220829257748),(1105,1720444882952609847),(1107,138555109474428),(1109,1139515171880190122),(1112,109963377967158),(1113,122608164405407),(1115,1013431976714739913),(1117,1135017065582338117),(1119,123160268906652),(1121,846827762958868537010020950038),(1123,9150409311109021220904),(1125,1040435979809603753),(1127,572025879401341019),(1131,12215083159),(1133,1062978718233223331),(1135,123156577640507),(1141,11363577186163292930067),(1143,140202094706774),(1149,13825794206),(1153,9372008967614808588462),(1189,123160000528443),(1250,117661972283475),(1255,127248593063336578107744306),(1259,1040442027190706345),(1260,100067571908759),(1261,12544182333624451112980),(1262,102816619503766),(1265,8523409194030192017609),(1266,210015244214327),(1267,3383607),(1269,1062978719374139562),(1271,139104597319867),(1273,1062978719843999914),(1274,1099007517198532786),(1277,93694961032856553415655449),(1278,1008898681950609445),(1280,1099007516393103538),(1281,123151745458197),(1283,7010605019007691284634),(1284,139104597156043),(1285,199018785882154),(1287,1121517267924459668),(1288,123153423212596),(1289,199019994112074),(1290,17114579127),(1291,1008923978503028819),(1292,1693419986854780953),(1293,29621708125842119395303462),(1294,11363757331797856657444),(1295,15772147899),(1297,3137883),(1298,968391031363518614),(1299,1531273906991308805),(1300,136905573990583),(1301,117661166936150),(1303,3449209),(1304,210015244525659),(1305,103365905473687),(1306,123158724870185),(1308,16712106167),(1309,16980582583),(1310,968387181864665239),(1311,127007083389097),(1313,13423149080),(1314,16711852215),(1315,3383679),(1318,210564865810485),(1319,2793781),(1320,12617996333166656921622),(1321,3514709),(1322,8486484168587598291027),(1323,139103322153147),(1324,15436677288),(1327,16712106153),(1328,1925278),(1331,1558298803491758106),(1332,8523296583146639065257),(1335,1720444883154198590),(1336,14094897809208430493727),(1337,3514649),(1338,1612347497383510054),(1339,1724931989905801248),(1340,136905573982409),(1341,136905573982421),(1342,16711868629),(1343,139104597278877),(1344,1121500773169422486),(1346,9372081016405639307359),(1347,227057674731582),(1348,1896074272699867186),(1352,138549740404839),(1353,127008761233447),(1354,16711876821),(1355,242664660703714292890232872985),(1356,27717001310),(1358,242662544862056434120058617881),(1359,210015244525647),(1361,138551887888425),(1362,855784546461098150),(1364,1040432131049070728),(1365,136904701567177),(1367,227057674444855),(1368,572025876112662581),(1369,11437233557518980341782),(1370,102265051635863),(1373,9187446936989941137544),(1374,93090424327064095132295193),(1375,16711852201),(1376,25502392427),(1380,123160269340830),(1383,9039904513996642443465),(1384,139103322218685),(1385,616567892009077700153914794132),(1388,25569517662),(1390,1693419986250801177),(1392,15705358435),(1393,1143983580289343509),(1394,69827377856606),(1397,17114603703),(1398,896368328770778159954463834154),(1399,92367097372712),(1400,122609372291223),(1402,103366625961301252495564825),(1405,563009333626552370),(1406,109958075416617),(1407,210015244525655),(1408,102266795630643),(1409,4612172461069052846130),(1410,1535779156087423050),(1413,127006882062499),(1414,1531272257656758292),(1415,1008916274606768169),(1417,1531272257656758340),(1418,103365905481791),(1420,12483739699),(1421,1040453574143418569),(1423,1927594522087743541),(1424,103366625961301253300871193),(1425,1531277205727518793),(1428,93090424309049696622772249),(1429,16711876777),(1432,8523413693780588830883),(1433,29622261658783013325389849),(1434,8191327264458147487945),(1435,1121520017173283017),(1436,1855531430693191748),(1438,3449143),(1441,3615958201949028384818),(1442,126458064961609),(1444,136904298799273),(1448,208915598368821),(1449,230905965453399),(1451,13423149177),(1453,28186763358),(1454,11275132980),(1456,27985420396),(1458,15495828025202067570717),(1463,11585127268431583174682),(1465,126458065264724),(1466,136353804877913),(1469,4612231013361833705528),(1471,227057674756187),(1472,1144037465285902431),(1473,981902375034560607),(1474,138553901154377),(1475,1058450378654703779),(1478,1004407182857732255),(1479,139104060137651),(1480,8523409190181431484612),(1482,963886874127425559),(1483,855787295844130979),(1484,12617996334815991488534),(1485,8670969634171584471212),(1486,1058449279075893423),(1487,12618144953603694714950),(1488,1720444883153903647),(1489,208915598319645),(1491,69827377848414),(1492,1013431976714674336),(1493,963886874597425235),(1494,1004406083547447455),(1495,7010609527555859161247),(1496,102265856663610),(1497,25301065835),(1499,116561655308372),(1503,1784990710425858906342686292344840),(1504,210015244181551),(1507,209465488711771),(1508,8265123247402617921620),(1511,119858042708058),(1512,1693419986049474585),(1513,15839396013),(1514,11275280436),(1515,126458065084500),(1517,1531272257522516045),(1519,572025878461505589),(1521,9372063005311704744025),(1523,123151275712597),(1524,123159665344601),(1528,123709890928812),(1529,4685914399168258359346),(1531,1878054926186668085),(1534,13423149108),(1535,12544177830023884349465),(1536,1878059875398467634),(1538,1103503968993730758),(1541,7600914342914796273814),(1542,12684927138),(1543,136905574064329),(1544,963886879764799528),(1545,187473309876274),(1546,29621929590366440528429076),(1547,16711876791),(1548,693273021504043199033845661704),(1550,10470219925),(1551,121510733455532),(1552,1558297154224300058),(1555,855786745484386458),(1556,1531271707766464537),(1560,4464553466435654320178),(1562,136905640345624),(1563,12544222869319833788441),(1565,138554371817629),(1568,29319919505400515399163929),(1571,11363464596172608782381),(1573,37783396461460141648576565),(1574,8523364145386782736542),(1576,1531273906991308820),(1579,129208119705751),(1580,6896781869252243332683779398844436),(1584,139104060408012),(1585,1040455771018903721),(1586,4464494904794943995929),(1587,103366643867802),(1588,207264519176242),(1590,1906764406487333368679663697018905),(1591,1040432131183288470),(1592,1144051210926161979),(1593,968374537145335967),(1594,1040455772562571422),(1595,25502392397),(1598,999917329072120009),(1601,8264997132316984983708),(1603,1099005316765728931),(1604,8486511197879192567903),(1605,9372081019710214209631),(1606,138553901514876),(1608,1053968770869780564),(1610,126458065649748),(1612,68311909709049317496742046),(1613,1143983582705623129),(1616,128655343509562),(1617,12544182333624451244061),(1619,94909827262544455701856282),(1623,846820508001854123969818067026),(1625,1720475121736966196),(1626,1135024768069632083),(1628,8707921672961711890605),(1631,138549740404773),(1635,128654135730282),(1637,1013430876934578335),(1638,138553901154425),(1639,986394981894971547),(1640,102767992790143506276089924),(1642,1062978719843958959),(1649,68311282479222263150575779),(1652,1058450378587398298),(1653,71335294344902343807885467),(1656,116559507521573),(1660,855787295575711904),(1661,138554169589859),(1662,103366643802272),(1664,138549740404809),(1665,138551888248956),(1668,918838790138970266),(1672,242661032893111665791353634836),(1675,855784546461073465),(1678,1067457577842262189),(1679,112162736890010),(1682,1013431976714756297),(1683,139104060407995),(1693,123157785346099),(1694,7932973754488771240105),(1695,968380585264734377),(1698,1860040527677186101),(1701,1135030259722166361),(1703,102262702030905),(1709,12544794892999473119286),(1710,112162871017627),(1713,128656552321218),(1716,954873083440455764),(1718,116554205945929),(1719,188572821504050),(1725,11437841561061196996633),(1726,123156577443936),(1732,139653412798585),(1733,14832738480),(1739,100066833260598),(1740,199567937781810),(1744,188574767784023),(1745,846827760375927985049873080402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2268531 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260a22dc5e3027d 0x2afc49786230ace 0x12065958d0088df 0x177420184751829) (w 0x11bc4c989bf015a 0x12044c144cb81f6 0x1ef43f08cd08903 0x11bc07d89cd0f06)) (q (w 0x24544ae89a101c6 0x13340bc89ac899b 0x11bc4c988bb0a2e 0x1340d0848109ca) (w 0x3402240c9831a02 0x13364c1846f02f2 0xdec28180cd0995 0x264c45d8983122a))) (q (q (w 0x59413b848108de 0x596551892f128e 0x251c6a287af19a1 0x33ec20184751176) (w 0x268427480fb099a 0x260c237899302ca 0xb0464381e682cb 0x25c41438313105a)) (q (w 0x260c680848102ca 0x1fec144823282cb 0x260c0268d03170a 0x14ba0b2c1650902) (w 0x20ac3b784a30276 0x20ba0f3c8290f1a 0x2452119c82b080a 0x11bc4c985b70c1a)))) (q (q (q (w 0xa2641787d71056 0xaa44b883230861 0x100c23a82af17ee 0xc4e237899301f6) (w 0x3232201c591159d 0x10160b285191656 0xbbe1a382ef1501 0x25742078c3514bd)) (q (w 0x230c0f980d905de 0x2a144e683730512 0x268405680fb136e 0x11bc4c984050ad2) (w 0x2a420f9c9bf1522 0x26fc0f985211656 0x2d241e941f382ca 0x20b4620895c8513))) (q (q (w 0x11bc4a3899314be 0x322c4db89a1122a 0x7cc55580fb0512 0x198467d42ef82ca) (w 0xdce152875f0e82 0xc4c06c87bd1185 0x9dc4b881c10dd2 0x257417683730d1e)) (q (w 0x24bc65f82e11882 0xa244db8c8b05de 0x2aac06689a1196a 0x251c0b28993122a) (w 0x3ee07d846f03e6 0x145c48441658082 0xbbe41f891e83e7 0xf6a189c70f12a9))))) (q (q (q (q (w 0x686026897b0342 0xe4c374845915e1 0xb2a1b9c2ed0266 0x28e41768699109a) (w 0x3644868b2112aa 0x1ef45f48a510727 0x7040e8893f10b6 0x126450b82f91332)) (q (w 0x3bc1c9878287a7 0x31443d786690006 0x285c17c89991406 0x2f9c24c83d306b6) (w 0x36442943939332 0xc3a08a511a76 0x1c3c61489550f5e 0xbe44cc890d17d2))) (q (q (w 0x3042ee8499142e 0xc4a1c9c3931362 0x126450b82f91472 0x20d46be43138726) (w 0xc4c28c83031362 0x2cac4fe43938342 0x9d43a0875f0e52 0x11d4486839312aa)) (q (w 0x2b44d885dd06b6 0x146424c80c10606 0xc4c53c81a10626 0x7646ad41a18342) (w 0x216c41482f91146 0x2d4440e876f0932 0x74419c837901de 0xde435d80528607)))) (q (q (q (w 0xc0c0e0835b0ae2 0xce40d080ef0932 0xc0e330803e80a7 0x3bc3308ad9017d) (w 0x25a189caab05f2 0x365c2ee8275083e 0xd6c23a8a790182 0x14c1898499015a)) (q (w 0x6e41b340978342 0x304358433985b6 0x24a44ab890f0672 0x2b41ad8475012e) (w 0x14c18985190932 0x33400240978342 0x1af43608c77066a 0x1dbc0eb8a270946))) (q (q (w 0x11d4415882903ce 0x45f486d70ae2 0x14c077835b0ae2 0xc4c05680970342) (w 0x15c0cc40058932 0x125c24c858680a7 0x25e33080be80af 0xd6c330803f119d)) (q (w 0x79e0d080ef00ae 0xc4e0d08a3101dd 0x1d0c44982750665 0x25f408085dd0f0e) (w 0x4f41138b2310ae 0x1b04296852f0842 0x1dbc0eb878d0d7a 0x11d4189882b1052)))))) (q (q (q (q (q (w 0x85c0d080ef0ae2 0x1402b835b03ce 0x29c09d811e800b 0x24dc066890480af) (w 0x5e45bf835a827b 0x5e640b80ef0002 0x3040d0849916a2 0x10c419181ae83cf)) (q (w 0x12640e881c1035f 0x7440e0835b0ae2 0x684077849903ce 0x28e400241e7800a) (w 0xb041bd400583ce 0x85e004800483cf 0x89e370829f1591 0x85c1b182ed1472))) (q (q (w 0x19a40024217800a 0x16aa189c3990583 0x19bc21f8017171a 0x243c189827105e2) (w 0x2b2200bc2c1000a 0x9c421f835d171a 0x32bc2ee841f1602 0xbc423a82c117d2)) (q (w 0xc17c8499042e 0x5c0d08c370f5e 0xc4e002808506b6 0x9d420f85e511dd) (w 0x103c6cb433392a2 0xc65783130666 0x11d40d08c370f5e 0xbe4002808506b6)))) (q (q (q (w 0x12645f482170582 0x297c5ae4017802e 0x5c16089410182 0x160528004802f) (w 0x19c4337843303e9 0x160028016814b 0x129a00bc7811841 0xf220d0c02b004e)) (q (w 0x7d635782110872 0x2cdc025859507f2 0x11b453c84031656 0x85e24c80050a42) (w 0x2cdc1f084550be9 0x85c160c46d0512 0x2aea10bc0050932 0x12c2c8859503ea))) (q (q (w 0x11b45a48b370582 0x291c4f2888e83eb 0xb0640e88170ec6 0x24ec1a584731539) (w 0x27c3c7887911fe 0x1984160803f1632 0x1acc0e8851705a6 0xd5405681c10d62)) (q (w 0x1264002850d01de 0x198452c42c1842e 0x141aa8313817e 0x15fc0f94333842e) (w 0x6e454c86b10e52 0x143407788b105de 0x1dbc3b18bfd08ea 0xd54199881d102e))))) (q (q (q (q (w 0xb041ad8217000a 0x145c60b41f39472 0x200455e844b101a 0x85c002876f0ec6) (w 0x7040e8832904ee 0x7cc06080cd0932 0x304181809e8583 0x7040e880ad03e6)) (q (w 0x140c48f43338932 0x9dc10b82c1157a 0x12640e081d10652 0x20743b181f30182) (w 0xb0610b8a430666 0x23ac018832f06e1 0xb8425380230552 0xbbc0dc8263019a))) (q (q (w 0xc63b787630342 0x1d0452985fb094d 0x686152875f0ece 0x11d4018881d0625) (w 0x30410b82c106b6 0xd54002403183e6 0x29c2002c031042e 0x20443eb8807148e)) (q (w 0x20745178a188063 0x7ce4df89b10d7a 0x137a10bc2751565 0x2c2c246849301e6) (w 0x26aa131c51507b2 0xb42160c35b0c3e 0x57a177c3cf140e 0x2b2450a43138e86)))) (q (q (q (w 0x42421283348667 0x2d942da86bd0d82 0x4263ea881d1056 0x257400282c3129d) (w 0x30c5df42c38082 0x84206ec27b01ba 0x4c419088750432 0x58e01c8163051a)) (q (w 0xcd61ad86131355 0x5ec1774339934e 0xa1c3378ac903fa 0x4ce2d9813306da) (w 0xc62177c61f12f1 0xb94485435589aa 0xd6c4d5893d06cf 0xdee4128cf886f3))) (q (q (w 0x19fc3db867d0421 0xe6632680d08727 0x2621e4c3590f91 0x26609f80df01b6) (w 0x2f3a06dcba918c1 0x26ac160897905ce 0x19e416e42c186b6 0xb761ad89ab0322)) (q (w 0x22cc1c2825d0421 0x176422685d700be 0x28bc35684e505ba 0xd6c4d586bd103a) (w 0xb0434186850c82 0x116410842dd86f2 0xe142ea825d0302 0x195c2fc855d0326))))))) (q (q (q (q (q (q (w 0xf3e34186850cb6 0xb041e782dd1359 0xd6c1b389aa8583 0xd9e26a832085bb) (w 0x16ba1e9c2870e32 0x2c6c4bc43db88b2 0xd6c4d585071072 0x21ba1f0c2c1134a)) (q (w 0x2e1c674817b0296 0xce6330833882f7 0x42c4d28aff135d 0xde43568807148e) (w 0x26ac16084871072 0x1cec0f143f986b6 0x39413a85e703f6 0x1f5c40480e71032))) (q (q (w 0x13245178b651022 0x39635688070006 0x259c072813312a5 0x2694431893d10b6) (w 0x42c23889a9032e 0xde435688090672 0x121c41c85fd135a 0xfe41ad89ab0582)) (q (w 0x19a421f89a681cb 0x3961fc80e50ad6 0x2024073c1d7017d 0xd92099c6ad0217) (w 0x1a145c74007800e 0x1b845648bad1166 0xf220f1c33b06ba 0x86417d41fb8cea)))) (q (q (q (w 0xa3418d83190256 0x2a4c04142fb970e 0x364356880713ce 0x17ac26d84e309ca) (w 0xb665c3849305b2 0xb641ef83dd05f5 0xd6c4d5893d03f6 0x7ee19d8335134e)) (q (w 0xb664a9802d179d 0x15ac1ad89ab03f6 0x269c16089a51706 0x3d462b42fb866a) (w 0x78433a86b90026 0x13f41f089888027 0xb044d2835b1356 0x7ec4f2896683c3))) (q (q (w 0x1ab44038a47135e 0xd6c4d5856b03c2 0x237a0fdc335134e 0xbec4a989670026) (w 0xb0433989af03f6 0x2e02009c335134e 0x269c16080130ce6 0x1d41774013866a)) (q (w 0xcd44d38621124a 0x8a0fdc35b1356 0x1e840cc824d07e6 0x7ec4a982751782) (w 0x202415788630bbe 0x24f43568807148e 0x26a44c4835b1356 0x26bc2bc857b0026))))) (q (q (q (q (w 0xb043348b81134a 0xcd44d3856b03c2 0x1c12009c3790bfa 0x4c1ad89ab06f2) (w 0x269c33489af03c2 0x19a42d441fb866a 0x269c16081fb097e 0x19fc21942ef866a)) (q (w 0x259c33b895285f7 0x242c19d82eb0a16 0x10ac13888b3070e 0x26940c0817505ba) (w 0xd6c4d5893d0582 0x265c17d89af0026 0xcd44d381fb05de 0x265c17d82c107b6))) (q (q (w 0xcd44d381fb05de 0x19a436b89ae8027 0x242c50c8807148e 0x269c49e89a51356) (w 0x15ac1ad82c1066a 0x7ee2bd86d68303 0xb7637185790331 0x291c16e8ba105b1)) (q (w 0x34442d8967100e 0x218c4d48261058a 0x75c49e83391746 0x6040f086ad1012) (w 0x26ac1bc8335134e 0x26941ad8013135a 0x2f0416c42c18582 0x259c4038a470582)))) (q (q (q (w 0x784356880910b6 0xde419a89a70302 0x26b449e835b1356 0x19a44d740138026) (w 0x4e19a89a70026 0x12120c0c27b03b9 0x39409a41dd801a 0x3cc42882d081cb)) (q (w 0x27d42f785ed03d2 0x1e920f0c2870ec2 0x326c35641e981a2 0x10041fe83c48583) (w 0xb6607789ca858b 0x12ea16ec1d112dd 0x140b242ef9102 0x79e0f3821285f7))) (q (q (w 0x10407d80050319 0x3ec0028c948427 0xcd651c82130d46 0x3ec00281e70f39) (w 0x79c3d581ae83cf 0x3bc1098921066a 0x1a8c07d800506e6 0x6be52281c11472)) (q (w 0x79e0d38367172d 0xcd6352851315a5 0x1e219cc6a502b1 0x159203cc21b00be) (w 0x2d4190421b8eba 0x4c4190435b9136 0xc5c50043219136 0x8442288875085a)))))) (q (q (q (q (q (w 0x85401c8b9b183e 0x35bc264435d8432 0x16a40c1436588f6 0xdce1ca857686cf) (w 0xfc425b43798766 0x99418e87cd00d2 0x121c2898a1f0c6e 0xe7401b42658d4a)) (q (w 0x1a741468cb913d6 0xde10a8319063a 0x8d418783210435 0xcf410a806d0d4a) (w 0x121c2898265006e 0x12442b2421b943e 0xa3465c89eb073a 0x6bc10d8c270d3a))) (q (q (w 0xdc19e821500da 0x287c243851304ca 0xa341cb8cb8806f 0x283c1ad806d8d3a) (w 0x287c10a80370966 0x1a9424382350a26 0x102c675403784ca 0x2d605a889b0be2)) (q (w 0xdc03788810669 0x18ec350421b890e 0x2d410d830f851a 0x287c01b806f066a) (w 0x9943528487046a 0x222c0358378806f 0x2d635284870a26 0xdc05a8087061d)))) (q (q (q (w 0x1a940d78487046a 0x60c5304037943e 0x115c01040878b52 0x12ac0a9828b0306) (w 0x56c0c78a608043 0xc3466a85a90042 0x8d431f835d1136 0x17c454a80b90a3a)) (q (w 0x6bc3528a1f061e 0x12ea010c663006e 0x841cb863d07e2 0x863528a1f061e) (w 0xf94108867306cd 0x222c22b851d0a3e 0xc3c44d80370516 0x1ac205ac6a5143e))) (q (q (w 0x86431e80b5095a 0x53c18e81630172 0x6bc010815502ae 0xc3c2f88235006e) (w 0x27aa010c6a5143e 0x8444040b586ba 0x54e3528a1f061e 0x1f5c5cf85b71331)) (q (w 0x1b5c415882f055a 0x19cc0778087030a 0xa2c1df845707ca 0x287c25585650816) (w 0x6bc2f880b91136 0x2d40098037001e 0x21e28f84e50d4a 0x1b61da806d00dd))))) (q (q (q (q (w 0x12ec0ac851d010d 0x840a9806d0972 0x287c187889b046a 0x55444040218d4a) (w 0x3422036c6a50976 0xc7402f806d076a 0x287c18780210c6e 0x48c53040218d4a)) (q (w 0x1c5a036c7cd0042 0x1b431f83970a3a 0x1a9444d83170be2 0x288c36b40878042) (w 0xbbc19c85648173 0x102c11a80b5010e 0x17c4036863f072e 0x84352889b062e))) (q (q (w 0x21c1f881b6810f 0xc5c036863f072e 0x287c352889b0be2 0x4ac530406d8042) (w 0x1a9411a802100da 0x5ec28e85d28043 0x52c437816f00f2 0x4d46748489170e)) (q (w 0x14c2036ca1f0042 0x3bc00783fb0172 0x190418a86d680f3 0x21c03c88da810f) (w 0x3ec007866301de 0xc8c0728471006e 0x33a42448b870226 0x1b450f8021026a)))) (q (q (q (w 0x19844c6400f81d2 0x3c02080fb000a 0x140c689210c2e 0x3e007804101f6) (w 0x864ba818d09a1 0x2c841b285e90f79 0x2f245f48907172a 0x9d4020828901f6)) (q (w 0x1f644c380211272 0x70400981af0586 0x8201bc00f131e 0x8617d80371556) (w 0xdcc1dc40378eba 0x121c35283350972 0x2afc010406d8a26 0x23f442f892280f3))) (q (q (w 0x10446780fa810f 0x249c2b38a34816b 0x1e401080b50173 0xde33480ef006e) (w 0x4c01080390cf1 0xfc0b24021806e 0x84a010c00f0042 0x8464a8037957e)) (q (w 0x29f402080fb000a 0x1e626c820a8073 0x24e448c856715f9 0x3040108a5f1282) (w 0x2d602080fb000a 0x35a2072c75d1271 0x14010898d03ea 0x1d2a074c75d02ca)))))))) (q (q (q (q (q (q (q (w 0x14074818d05e2 0x159c58740e982ca 0x844d8898b124e 0x3ec002803701d2) (w 0x2bfc0df412b8082 0x30044158a55010a 0xaf404e897f167a 0x13cc07180490c3a)) (q (w 0xdc13a8021001e 0x3a402080fb05f2 0x2d416a812b0072 0x159c0d782c30396) (w 0x12430e89048093 0x1db41ba40498ace 0x7043ec8c910f42 0xe400781cb0092))) (q (q (w 0x3ec00282750042 0x6bc16182d50082 0xffc0294049816a 0x1b9c10b816700ae) (w 0x1dcc297852d021a 0x1ef43e2878d0e5a 0x38c0098a5510be 0x85c0e3813880a7)) (q (w 0xb5413a808301be 0xf0406183c3167a 0x19ec156810d15ea 0x14c04281bf16a6) (w 0x243c277804701c6 0x21ac4c6856712fa 0xbd416a80491376 0x840d7800f0586)))) (q (q (q (w 0xbe40028037016a 0xe4074804101f6 0x36840df40478256 0x23f41d385a5010a) (w 0x24a44908567123e 0x9d4010800f008e 0x1401b81af0586 0x10407d82f9016a)) (q (w 0x3e095803901d2 0x261c491856702fd 0x10407d8005001e 0x3e0108039006e) (w 0x248a010ca7d02fd 0x29f401086a514be 0x18c4100862e8043 0xe62798904806f))) (q (q (w 0xe2023c0850025 0x216c3de403989de 0x21422d81be8093 0x15e03d812080a7) (w 0x14e007805303a1 0x14b45b0864b0521 0x19cc4bf804101f6 0x2acc1a481cb12fa)) (q (w 0x1dcc11489fb057a 0x1ef43e282d90f1a 0x4c23d88710b32 0x215c07182db00a6) (w 0x1aac48f8039120a 0x3c0e8827d08fe 0x28e42b382c3157e 0x216c05d40398d4a))))) (q (q (q (q (w 0x2c6449b834b05a6 0x3bc16186b5120a 0x14340b282b50a3a 0x74401c856712f6) (w 0x25da01cc6a5001e 0x159c01c86a514f6 0x2cac0fa80008073 0x14e00781d10a32)) (q (w 0x2e040028bd71125 0x74402081f501f6 0x2b43ec80ef001e 0x31c204ec2c300a6) (w 0x3c0e886a3181e 0x20a442d8938816b 0x3c0e8898b0e3a 0xe4002898701de))) (q (q (w 0x27405a80fb0512 0x14e01c80530586 0x3c0e880110001 0x262c0bc86c08023) (w 0x30407d8329000a 0x445a48a5f1476 0xe400781d100a6 0x24e40248b208023)) (q (w 0x1417c8987120e 0x5945f4800f03a2 0x1c36a89c50a1a 0x10ca024c0110072) (w 0x89c37082c904b6 0xbb41b18a390d32 0x4428680490586 0x4417d89748023)))) (q (q (q (w 0xbc443040118072 0xb0c35a834b05ae 0x1a9415a851d1212 0x1db428680ef130e) (w 0x3c0e8816510b6 0xd2c43483ac8073 0x1ad416182d305e2 0x9dc1f486a5056a)) (q (w 0xe40b484e50eda 0x216c3de801305f6 0x3bc00781d102ca 0x5a46b680110a1a) (w 0x59442d87bd0022 0xbec01c800f03a2 0x126009850d01de 0xad448784f710d9))) (q (q (w 0x11ec2bf8049131a 0x74442d87bd0072 0x4c00883e9001e 0x1434077816505f6) (w 0x5c452f89268073 0x262c352801107d2 0xe4072404985f6 0x215201cc2fb0092)) (q (w 0x12628b801107d2 0x2cc0ea84b100d9 0x28a4289801107d2 0x262c029c5130d4a) (w 0xe617d80390092 0x15cc57e8a5f1231 0x68c3de81d710b6 0xfa400781d108f6)))))) (q (q (q (q (q (w 0x16cc17c86a50022 0x14c009803901f6 0x28e400883e90042 0x42010c0410d4a) (w 0x8617d8021168a 0x3c0e8851d0001 0x2b43528a5f010a 0x2b435286b10042)) (q (w 0x6e404340218042 0x20743b180b9143a 0x74442d809f0f7a 0xb4c3ae8a7d001e) (w 0x198401f82c30d66 0x3ec35280211472 0x21e454b40398082 0xe449d83d711fe))) (q (q (w 0x139400781d10a56 0x28e433082c30d62 0x10407d82f90d4a 0x8653e80210eba) (w 0x1d74010894b0025 0x1a9452f800f03a2 0x248417080548043 0x134483804f19e2)) (q (w 0xca413b801107d2 0x1449c800f03a2 0x16010804101f6 0x270c08e81190589) (w 0x3e002887312de 0xd2008c005114d 0x2c41624021819a 0x192c31587a116ca)))) (q (q (q (w 0x1e345b0852f0a5a 0x11ec5cc87bd055a 0x270c4cf8427136a 0x14042801310e6) (w 0x19bc0bb8210806b 0x75c36083230566 0x36401a86ad1012 0x79c37a82d3032e)) (q (w 0xd6143808506da 0x90c10f80690add 0x1433486528073 0x12633481ea8083) (w 0xd52020c9dd0081 0xf4a01cc2430072 0xa1c0428c0b04ae 0x13e046809106da))) (q (q (w 0x14e00286690f8d 0x84407a881b0069 0x14c02780390cde 0xa5c1b68287010a) (w 0x173201ac0050082 0x16344b74039800a 0x106002895b133e 0x13e002808f1379)) (q (w 0x206a029c27518d1 0x1422f4055800a 0x1b6309890e80d3 0x26f2042c47b15f5) (w 0x144894087800a 0x23e0028944811b 0x14a2048c0051321 0x14293409d800a))))) (q (q (q (q (w 0x2c6002899e815b 0x2722059c0051301 0x1435440b5800a 0x2ee002895a8173) (w 0x1492060c0051385 0x1443940e5800a 0x3be00289b481d3 0x142207dc0051259)) (q (w 0x14463410d800a 0x4ae0028be2823b 0x329a09ac00516e9 0x144e74139800a) (w 0x54e002839e8297 0x1c4a0aac0050d8d 0x143fc4157800a 0x56e002862482b3))) (q (q (w 0x1c820b1c0050979 0x140194165800a 0x5a600287108067 0x11a203bc00500ed) (w 0x14213416f800a 0x5c652688a2800b 0x1ab430987a91421 0x5ee2a0801282f3)) (q (w 0xd20bfc53d0025 0x2bbc07d41838cc6 0x68e508808e832f 0x2cc20d7cd4f05b9) (w 0x352c05a41b78bde 0x706131885c837f 0x148a0e5c05f0705 0x1a9c1a941d1890e)))) (q (q (q (w 0x78e14b81e283ab 0xdc20f3c35f04a1 0x9c063402b8056 0x31e093817c804f) (w 0x1eb2065c5050195 0x9dc028417d8916 0x7d621b844080a3 0x4a100c13504a5)) (q (w 0x123c009420b8912 0x86e3e180128427 0x4a113c40d0025 0x101c00942358826) (w 0x9462cd80128487 0x4a129c4110025 0x151400942658a86 0xa2e2a380128513))) (q (q (w 0x4a14bc5490025 0x162c00942b38b12 0xaf62c78012856b 0x4a161c59f0025) (w 0x102400942c58aa2 0x4be09780128593 0x4a094c1290025 0x14dc0094125824a)) (q (w 0xbb62a9801285b7 0x4a177c54f0025 0x4c400942f18a96 0xbe666780128263) (w 0x4a17dc53b0025 0x14fc009430d8a72 0xc3e29584188027 0x21ba00ec52b0039))))))) (q (q (q (q (q (q (w 0x14ac2d743158a56 0x7462c881d0862f 0x34420f1c00703c5 0xd8c270431d84ee) (w 0x6a413880488643 0x5d416782cb070e 0xd8c19085ab03fa 0x23c169844f040a)) (q (w 0x186c33489408093 0x93c0784175811e 0x5d604781751232 0x24ec58680fd11fd) (w 0x17f4003893917d2 0x5d449f808f008e 0x201c00188090fc2 0x251a001c8110fae))) (q (q (w 0x75c00180fd817e 0x2852001c6631012 0x1c41c86ad0092 0x1260ba808f0006) (w 0x126024844f011d 0x23c02481a30d59 0x42001c00302ea 0xa0c0074049807e)) (q (w 0x14b461081e305ba 0x2c4c5a187af0f02 0x177c25f80050bfe 0x11ec06081530c8e) (w 0x3e077804709ce 0x2d0a0bac61701f5 0x2405280770bfe 0x3042ef800f0162)))) (q (q (q (w 0x1264034804708ea 0x2962fe8090801f 0x21a007c153001e 0x7f605981a98c2a) (w 0x816184862d0a61 0x872141c62301f5 0xc2618483050232 0x54a190c75b0615)) (q (w 0x9dc04740a5814a 0xd3c211852c866b 0x1d0c5f987cb069a 0x5cc009433988ea) (w 0xc2c18281130646 0x3d40ca417385d6 0xb1436586990596 0xd1c24a838700d6))) (q (q (w 0x5ca035c2eb04e2 0x1dec3f6863507f6 0x9c403586dd1052 0x5ce2ef81750412) (w 0x181417484ff0951 0x1dbc3b18739038a 0x3ec03586dd1056 0x9143bb809b0c2e)) (q (w 0x2c40b98027049a 0x1904238847708e6 0x177c32383390c8a 0x5ce15580e901de) (w 0x2fa41e58ca30439 0x126407780e90162 0xba6170808c8597 0x1d5c165806b02e9))))) (q (q (q (q (w 0x5cc58f8bf314a6 0xcd419c8087011e 0xb6405286410c8a 0x3042ef8647001e) (w 0x1c2a0b9c15301d2 0x177c10481b5039a 0x26c30087388597 0x3a404782cb048a)) (q (w 0x2fcc41886470c8a 0x228c41587630696 0x21c0b980bb0bbe 0x3c052833505b2) (w 0x105418541738182 0x20a43b1877b0e72 0x19e436e815d1056 0x8240da889308ea))) (q (q (w 0xd2c2ef80e90016 0x26a005c08f0176 0x20dc0e78305064e 0x20ac4148a890ef6) (w 0xd2c2ef80e90dba 0xb2e005808f0176 0x4540e980eb057d 0x7145b780a105aa)) (q (w 0x1d8c59e877b064e 0x20a438f87450136 0x11cc12682451056 0x81c5f986dd08f2) (w 0xd2c047800b0596 0x19142ef80e90176 0x2e30482d90c8e 0x1ce43028069047d)))) (q (q (q (w 0x20ac04d876f0ec6 0x3a45f986dd048a 0x181439c40a18932 0x33c3b78763094e) (w 0x45631180b281d7 0x191c32285df0141 0x12920e9c20905b2 0x6ac3b38a530bfe)) (q (w 0x12640468069019a 0x1b2c16285f8857f 0x6240a242cb8d9a 0x6ac12287630136) (w 0x3a404682bf019a 0x6e4323864501de 0x516320806b01f6 0xa9c10e83c7004d))) (q (q (w 0x1a4c52982b71946 0x11cc2d181b9163e 0x232c0588be901f6 0xce41658699028a) (w 0x74c1a382f70602 0x177c07486410412 0x126416c86470c8a 0x111410e40278016)) (q (w 0x1fbc5298a0b1946 0x168c3a18b1f17e6 0x3a40588be908e6 0x51624c82d90bbe) (w 0x19e416180f502d1 0x8a20c4c4990426 0x6ae23a80eb0f96 0x6ac61b82911609)))))) (q (q (q (q (q (w 0xd3c0c48475011a 0x191c07780e9069a 0x30dc54387ae8357 0x2fca0e9c0ef011a) (w 0x2bb2114c2d90bbe 0x43c3cf873500ae 0x1fb439c830b00ba 0x20ac41487630ef6)) (q (w 0x11dc05086dd036a 0x6ac0e9822908f2 0x19142ef80e9028a 0x9c00582d90c8e) (w 0xb0c12882108017 0x5cc005808e804f 0x54c00780a5066a 0x6d439c400b8182))) (q (q (w 0x3a40cc803301a2 0x3ec138890280af 0x11e402b82410c2e 0x21c3b187431512) (w 0x5ea02bc0c10bbe 0xc2c31a811307f6 0x2ec03580008143 0x15c41586d90696)) (q (w 0xb642b885790af6 0x15e047800501de 0x1ae1a581890175 0xcc162838b1ac5) (w 0x44c08b82fb02f6 0x66406883270272 0x30407482070412 0x284047821305ea)))) (q (q (q (w 0x84c060877d0fde 0x1ce40da824c8143 0x3ae3b180d101d6 0x34233879f15d9) (w 0x1ce418281b50efe 0x11dc23c85df064e 0x48419087f2801b 0x43c3cf873515da)) (q (w 0x11e423b800d00ba 0x66410387430bbe 0x1ac050876301d6 0x15ec2bc808f00ae) (w 0x2c2b580050ae2 0x3bc0748641066a 0x54c32386450bbe 0x294060800f05b2))) (q (q (w 0xf24097831a8017 0x2e3c19d866b0cf2 0x54c00582dd0c82 0x47c0b386dc801b) (w 0x1f2c4158c21014e 0x43c39a84750e86 0x1d0c3e58c210276 0x19142ef80e90946)) (q (w 0x11d416c85710c8e 0x3bc23a85df1826 0x304007800d00d2 0x3600580a50932) (w 0x2e3c13880d31205 0x54c320861701f6 0x34043800b05ba 0x9bc641400d801e))))) (q (q (q (q (w 0xbb4162812f00de 0x2e3c19d8d270636 0x1ae30b808680af 0x21a050c2c500dd) (w 0x33404640a782ea 0xb142b88c2081d7 0x1ebc115878100de 0x23441285f7070a)) (q (w 0xd5c089814d0632 0x23c13a80bb0e9a 0x9cc348833b1a4e 0x29400582dd001a) (w 0x19040a9800f05b2 0x5c3d7400b81de 0xb7401a80ba801b 0xbb4050400f84ea))) (q (q (w 0xd61ab8cf8802f 0xbea03cc24900f1 0x9c42d640a1804e 0x20141618678814b) (w 0xbec2178d62822f 0xe945a1412182f6 0x19040ea81528273 0x4b20a2c00b0277)) (q (w 0x81c04d86dd0b02 0xc1c182811b0232 0x279208cc77d1056 0x23208dc7431056) (w 0x1c04780b10dce 0x1a4c3b9811b05b2 0xd2c37b82d88237 0x11d408d414d868e)))) (q (q (q (w 0x15ac17d411b829a 0x1d6c5b7811317e6 0x19b437841678d26 0xb241218ab5028e) (w 0xacc06d830d05f6 0xd0c0b384730162 0x1a5c3688c610646 0x11c165828b05b2)) (q (w 0x19040b2814d0236 0xb740a280910176 0x23208dc00b00ee 0x46c0a9414785ae) (w 0x172c67e82108237 0x9bc345872b058e 0x53619d86d10fe2 0x234066828f0e51))) (q (q (w 0x9d43a087af0ebe 0x11d405d8165011e 0x349a0a2c1450122 0x2c32081530516) (w 0xc7208dc1450236 0x96c36586991a2e 0xcec2fc82dd0ab6 0xd7c04680cd0646)) (q (w 0x51604785fd0122 0x9a40a284fb0da1 0xacc05e847506be 0xe120b3c5fd0122) (w 0x170413784590d72 0x8120b9c6d10fe2 0xad418481190602 0xc7208cc56b087a))))))))) (q (q (q (q (q (q (q (q (w 0xa7c04682d3019a 0x1d6c0a281190422 0x1b2c34987430eb2 0xb742ad8277163e) (w 0x5cc191833b0bf2 0x23c0b380b108e6 0x191c16c85fd0122 0x54c0b28aeb0c8a)) (q (w 0x46c06080e90c82 0x64433c41198016 0x59e5688152828b 0x17e406d846b06f9) (w 0x464005864102a6 0x1ba0b3c00b02ce 0xbfa0b9c289052e 0x33427285e51a8a))) (q (q (w 0x19ac04685d7010e 0x1ae404782dd08ca 0x464060838506ae 0xa2c23a811b02ce) (w 0x2c0a987f104de 0x2c460286588313 0x11d413b8bf30afe 0xd5c42182dd011e)) (q (w 0x179457582d9068e 0x6ae0c88679010e 0x83c0f580b70031 0x1d344558315003a) (w 0x684139827705ba 0x3ec04780cd0372 0x6ac1c082d305d6 0x6442e4808d0cf2)))) (q (q (q (w 0x157423a826f0312 0x3040a9828b0fe2 0x59c08c800b0236 0x6436881528033) (w 0x24200cc1670c82 0x2e00580190276 0x17b41ee84930745 0x9b407d4019803e)) (q (w 0x2cc0a085c70c46 0x8e4671401d84c6 0x1a5c24986cd03ca 0x7433c40b78d36) (w 0xef400c8127016e 0xb4200cc7f104c6 0x4a4009401d82ee 0x46622780ba816f))) (q (q (w 0xa6c3c883b10c0d 0x31dc5d1847d00ba 0x75c3d080c50d7e 0x23a08dcb030fba) (w 0x46608c844f028e 0x181a09dc0850161 0x1284254868d053a 0x1af440e86390ede)) (q (w 0x54e12983c8828f 0x32e41e482db1a11 0x4c418f4167842a 0x59a098c69d0be2) (w 0x136a098c13113e6 0x10c04741678bc2 0x10e04680bb0232 0x35720bbc2530619))))) (q (q (q (q (w 0x8f418682fb1412 0x1ab20c4c6cb0d9e 0x540ba41a19072 0x9dc16e41ab810e) (w 0x21c0d5803883a7 0x11b413681748357 0x5d601c87f10cba 0x7563f8865d0299)) (q (w 0x71433c815d006d 0xb7400580e90232 0x1d043af87430fde 0x11d403b862902ca) (w 0xa2c2ab808f0122 0xde0ea8175010e 0x1de3f8865d17a5 0x15fc27482df1671))) (q (q (w 0x55418780190162 0x1dc23684650166 0x19742ad800b01d2 0x155c04884750fe2) (w 0xb740ba80870516 0x18a40b2803703aa 0xde0b680948033 0x1de2b685711345)) (q (w 0x298204ac1df03f1 0x89c009815d825e 0x3cc62684e282eb 0x7842f6836906d6) (w 0x7163b085ef0ec2 0x19443698175067d 0x184c330894083ab 0x60613c818083c3)))) (q (q (q (w 0x13d40a786830bb1 0x21620a7c6570aae 0x84c4f141e58252 0x84c15984da83f3) (w 0x5fe20b817e840b 0x81e09782bd05f5 0x1f843d082990c0d 0x3344ed42098fba)) (q (w 0x8a615787e11652 0x1bc12982ed016d 0x86c1b582150422 0xcfc42c831b063e) (w 0x86a05bc3a1050e 0xb14113817511b6 0x2de328815d016e 0x67e0e6820d033d))) (q (q (w 0x2eaa0e6cd990c61 0x11cc49d420d88ea 0xb8c0cb42279272 0x9ac0de81308457) (w 0xb14230806f042a 0x86a098c33b05da 0xcec0ea84d703ca 0xbec0978210837b)) (q (w 0x2eb4564417782ee 0x1a645ce8177004e 0xcec09881bd0d2e 0x5de1468d1c8263) (w 0x15ac2b8821309b5 0x7561ab88aa837b 0x87a0f2c2e51831 0x184455882506fe)))))) (q (q (q (q (q (w 0xd5c3a682870e02 0x36a10dc2eb0676 0x2f41088191079e 0x30400c866d0cd6) (w 0x8e633482d90cc2 0x522120c2eb14d1 0x9d442041498bbe 0x187c49b813d129a)) (q (w 0x90e08c84750292 0xbec06d81250cad 0xe1206dc1910516 0x36a092c33b0792) (w 0x2f410881590486 0x198434b866d0cd6 0x8e413880150482 0x90e0ac8242848b))) (q (q (w 0xa2c15982130311 0x90433082450486 0x2edc11c8271002a 0x31820c4c0150472) (w 0x121c0a7889708d6 0x53e0c485570a1e 0xf740b488d70241 0x84c3368167004e)) (q (w 0x195c00b8a7e82cf 0x1a540c4c2cb0cba 0x234599816782ce 0x9d40778091013a) (w 0x198413882410176 0x53c330808f02ca 0x187c09e88408473 0x240209ec47504ea)))) (q (q (q (w 0x46409e89550042 0x59a010c14901e2 0x198404e80210cc2 0x8e428082710482) (w 0x8611c8bb7029e 0x3bc04682751665 0x23c04881650176 0x28cc4598168813b)) (q (w 0x21ec24985f90cf2 0x53c1388021036e 0xd841c340218bfa 0x10d40d5413d8322) (w 0x7f20a4c021002a 0x59e010814f886a 0x298451988b307d9 0x194440588970d2e))) (q (q (w 0x5a6138887b0bf2 0x274599821b03a5 0x23c04880ef011a 0x59c0b48ae10292) (w 0x1da4487409d8042 0x74e30989b112ae 0x7f623a8ae1098a 0x243450182e51081)) (q (w 0x29ba11cc93f1a76 0xd1c11c857114ee 0x86c1c48789030a 0x9c423a81fd05d6) (w 0x2dcc0108ae10292 0x5240348021013a 0x5a4138887b0bf2 0x9741b7409d82ce))))) (q (q (q (q (w 0x17e448186d1110e 0x1b720fec27110f6 0x20a415c80990af2 0x12a204cc34b0eda) (w 0x1f8415782a50c06 0x28210dc275019a 0x286109812901a6 0x1da423b821b0131)) (q (w 0x3bc07481190176 0x2660478277010e 0xe24013882505f5 0x8e610982eb03ce) (w 0x1a404880990119 0x86c487409995c2 0x291c659861312ae 0x4640bc8809100e))) (q (q (w 0x8e40c5809916e6 0x5c36786990142 0x21ec2fc8069013a 0x7f432b865d04e2) (w 0x840a4816702d2 0x362416c4099800e 0x17f401080070132 0xa8c11180788043)) (q (w 0xdc1a580650046 0x2a740e687bd056e 0x33423987a10d26 0x38c13a8091026a) (w 0x23201bc0b1011a 0xd2c6364065883e 0x2fcc19a82dc8133 0x17e43c4834706ae)))) (q (q (q (w 0x6ac059800510f6 0x11cc13886090c2a 0x27617580210162 0x7c1b08c0d0701) (w 0x47404480c70cf2 0x7c4175809d010e 0x24400d816504e2 0x3104047401f8bfa)) (q (w 0x2440778005011a 0x22605d80210162 0x1d545298bff0119 0x540aa808f04ea) (w 0x11cc00f80bb0112 0x6c0b285fd0122 0x10d200fc0210162 0x114c0bd4089802a))) (q (q (w 0xe2435c882508b2 0x9c443d85f90f12 0x10d40c4869705d6 0x196c6c586ca813b) (w 0x7a050c5630bf2 0x318c04e40c78c26 0x2760c486950d32 0xbac13885930141)) (q (w 0x29bc07282328143 0x21ec2fc8789068e 0x266c644861f12fa 0x27406389b1131a) (w 0xbac00f82710042 0x28404480a10bfa 0x15d433b409d803e 0x25ac12c8130823b))))))) (q (q (q (q (q (q (w 0x26c464486771106 0x266c2fe898d09d6 0x255c04480210cc2 0x7c3308119018e) (w 0x2abc4034089813a 0x4c608c81d90342 0x177c4ac811d1365 0x47658c8119007a)) (q (w 0x4c408e86c90079 0x46441c8b190316 0x15d43718882807b 0x20e45018840823b) (w 0x9d408c801f0042 0x177c04e8955127e 0x11cc08c811d1366 0x840c4803d031a))) (q (q (w 0x7c04e80890bfa 0xf245d78210823b 0x19ac092c33b024a 0xf4069811d1336) (w 0x840c485fd0d32 0x31c044801f04e2 0x15fc382403d813a 0x1b24029893a818f)) (q (w 0x83406386ad12a2 0x20e408c803d0bfa 0x22404e801f0042 0x14e15e80da807b) (w 0x10d4336869f0422 0x6242fe8697015a 0x5400f80210516 0x35bc43640d3807a)))) (q (q (q (w 0x26448840db95c2 0x46465085df12b2 0x17e41c240999632 0x2fcc44b834708d6) (w 0x26433c83cf0322 0x56c1388b1901b6 0xf400a8021013a 0x34c2bf847b0112)) (q (w 0x54010801f1456 0x1b1434f4089807a 0x9c4336814d024a 0x2b421a89ef0d32) (w 0xf400a808914ae 0xcca00fc021003e 0xf650a8363171a 0xf416c80a11b11))) (q (q (w 0x7c010827105d6 0x22602381fe807b 0x257c13a8ae31081 0x271404489c70bbe) (w 0x17f408c8949132a 0x7c01080470256 0x1dc1004089807a 0x17f433189491372)) (q (w 0x2fa402040998042 0x140b281e30bfa 0x26423d802105b2 0x10600f803d0112) (w 0x177c3aa87571b45 0x271c4a4807704ea 0x26423d89b912be 0x20e401e801f0112))))) (q (q (q (q (w 0x263203bc0210082 0x19a4570861303a6 0xc2fe804108f6 0xf4044809900ee) (w 0x2ccc4844041803e 0x198c13a89870d92 0x254449d80470bfa 0xf402089a31332)) (q (w 0x53a010c01f0042 0x5400f84490726 0x3941fa40158042 0x181c05983a50096) (w 0x168c3ed83bf0c46 0x30400582771a8a 0x5407d81b90036 0x2c42398be9000a))) (q (q (w 0x5a00fc5fd0122 0x654693838504de 0x1d34094812f0cae 0x48200bc33b06ae) (w 0x45c58582c305f2 0x45433583d918ea 0x5c16e801f00d6 0x3ec0c486950d2e)) (q (w 0x23200bc01b002a 0x9dc2fe80911666 0x2440068c36803f 0x1d342fe8113011a) (w 0x5c2b8801f05ba 0x19a4035400d81de 0x59400682d9002f 0x5407d801b011e)))) (q (q (q (w 0x624000818a801b 0x7e3318015016e 0x24d44b2832d018d 0x16ec41c80150002) (w 0xbc00e4021802a 0xa1c5c3866114c2 0x8419d83570e9a 0x3400a8663003e)) (q (w 0x540008bb0803b 0x863348482803f 0x7e0068015003e 0xe140d3826f043d) (w 0x66c41282d119fa 0xd5c3a6828703aa 0x7600e801f0676 0x198453081eb18e5))) (q (q (w 0xa1c0ea8b870432 0x5400f833b06ae 0x19ac241402f803a 0x6b45cb8c731932) (w 0x33f41c2826f043e 0xa1c0ea8825045a 0x7c19d83570e9a 0x54006801d005e)) (q (w 0x7600a81b2801b 0xb3200fc0150905 0x74017c00d0232 0xf600380150b76) (w 0x7401e84fd0839 0x20e4017403d802a 0x542dd801d007a 0x195a00ec0150042)))))) (q (q (q (q (q (w 0x1a6402b831b0252 0xf22010c33b0312 0x7c010c0210cd6 0x11c0c480010316) (w 0x62fe8015003a 0x5407d81b90085 0x3bc0108091011e 0x5407d8617010e)) (q (w 0xaa00ec001001a 0x71c1938325098e 0x1d0c50d815f14a6 0x11d42b88b430eaa) (w 0x20200fc34b04ea 0x23430887290386 0x6e431180b307b2 0x11cc5f940218122))) (q (q (w 0x1a5401080b1000a 0xb741a5801f0312 0x59430b8087003a 0x3ec07481190182) (w 0x2ec13a80ef002a 0xb64048808f001a 0x36000801b0002 0x5e00a801701f5)) (q (w 0x17f4034800d0002 0x21c10180b28003 0x842006c6170c46 0x95c33586570246) (w 0x7543098929029a 0x2104139883b0e9a 0x177c23a8505019a 0x246c48c892111fa)))) (q (q (q (w 0x5411586211256 0x334420401d8002 0x11d447e801f8a0a 0x246449085df04ea) (w 0xaac08c86211256 0x14a00ec015003a 0x120a010c1890d2e 0x5400e80210cf2)) (q (w 0x2ca4046401d8002 0x6e413b8d450ebe 0xb741e78d26805f 0x3ec0008019005e) (w 0xba40608475002a 0x5407d801705b2 0x6aa00bc091011e 0x5c00080210cf2))) (q (q (w 0x120a000c01d02ca 0x400d80150cc2 0x5630c8b288003 0x19e2000c5fd0001) (w 0x5e13882eb027a 0xaa00cc0010091 0x6e065827904f6 0xcbc10488fd003e)) (q (w 0x30443568b7b1012 0x4d42ef8621125e 0x331c00b80190002 0x2f5420e80170456) (w 0x9c45544019802e 0x663308018803b 0x9e413d87991425 0x1ebc00a81030fd6))))) (q (q (q (q (w 0x188c0dc857f18a2 0x5ca00ac0cd05c2 0x5415e81630b0a 0x182433c83610322) (w 0x188c059846d026a 0x23405a80e901f6 0x406080910162 0x23c16c80170cc2)) (q (w 0x1e6431940158032 0x1fb41a0861f0446 0x202413e828104fe 0x2dec3568c31044a) (w 0xfc07181ed0196 0x23fc49d82271266 0x212c43c89431272 0x408c8135128e))) (q (q (w 0x32d413a801e8033 0x44ae8cfb122a 0x8408c81328043 0x258a010c119026a) (w 0x18844908c4b031a 0xbe4c789930c86 0x46409a80190042 0x182400a86610002)) (q (w 0x258c0c6841c8033 0x86356880910b6 0x2c0608165006d 0x23c16c80bb0cc2) (w 0x5600a81190032 0x6600a826301e1 0x2b7201bc0010125 0x187c482403d8216)))) (q (q (q (w 0x19841318037007a 0x5413181590032 0xde15981f88033 0x75c330800101f9) (w 0x23fc28286ad1012 0xf600c81191272 0x11d415989e30125 0x245413a801f08e2)) (q (w 0x7e000895d19f6 0x1922020c1190266 0x244410282750bbe 0x56428283d90382) (w 0x7c01f804109ca 0xf400c8119002a 0x4017401f8cc2 0xbc0388158805f))) (q (q (w 0x7c33086211242 0x5400c8119007a 0xacc10981c48033 0x405a889f02ae) (w 0x3ea00fc08f019a 0x56400f82e1002e 0x23c00a80b904c6 0x400c808d0122)) (q (w 0x2e4423a8138802f 0xf6428a846d040a 0x8c23b83c4803f 0xabc41b87a104c2) (w 0x19a017c27503ae 0x3340608ac1101e 0x59413a801f0166 0x2ec0478015016a)))))))) (q (q (q (q (q (w 0x234048800b002e 0xb9a00bc0010032 0xfdc1dd804b0872 0xf64236848d1722) (w 0x5400b84e502b2 0x4200ac6690cc2 0x84c26e40178002 0x127c30340198566)) (q (w 0x7e3a087db0ebe 0x1f34530818f0fbd 0xf617382710c82 0x3332020c0150989) (w 0x31400d40438002 0x1f840eb822917fe 0xb942e184731012 0x10c309890f1336))) (q (q (w 0x199c05e401b826a 0x11404a40499a4a 0x8440f281a504ce 0xf441ea80d901e6) (w 0x81400c81410ec2 0x29cc628896b0426 0x202440887e110b6 0x243c28280cd17a2)) (q (w 0x145402184830c26 0x2b8401789ba808b 0x20241978331007a 0x33413a8bd118ca) (w 0x243c4e0886b12ae 0x46402184830c26 0x5405c801b008a 0x5421a80010082)))) (q (q (q (w 0x6c12784828037 0x6e00a8435002a 0xbe191815d18cd 0x6e00a801b16e5) (w 0x207415486050d85 0x1063dc876f056e 0x128a022c80f047d 0x16fa020c3310082)) (q (w 0x442025c331019e 0x61439380cd004a 0xe1c104808d0836 0xd5c1758641068a) (w 0x3ec1f482e704e2 0x2ec13b82dd0d22 0x9e413d802b04ea 0x10402240538002))) (q (q (w 0x1a4402c8ba3019e 0x2d4074805304f2 0x21c04886170bba 0x400d808f002a) (w 0x1d8c07582a88083 0xcbc0dd80c5103a 0x24404780b50082 0x3062020c0010036)) (q (w 0x92c305808d0986 0x940cc86d70db2 0x1ebc07f8bdb01a2 0x1d0439387bd0fc6) (w 0x11cc3ba882b0f42 0x177407480b10296 0x12c16c83e9010e 0x2bea022c001016a))))) (q (q (q (q (w 0x405a82e70c82 0x5b4223807880a7 0x2e9c509859d0046 0x207c060876308ce) (w 0x208c32a80a3103a 0x2340b980cd0d7a 0x2d41738d250c82 0x14c23a80010566)) (q (w 0x1774048808f008a 0x21c30b80fb05b2 0x116020801b002a 0x6ec15087630f65) (w 0x11402bc64f065e 0x6c04780b50082 0x1dbc25140418002 0x190417340458f66))) (q (q (w 0x185c07d80b5008a 0xa541498001010e 0xb72022c0910d22 0x9c41c0805986ae) (w 0x180c15383230652 0x185c07d80eb182a 0x17743a0875f016a 0xb4c048808f0002)) (q (w 0xd7c0e4406b8232 0xf441ea80f30422 0x14540a082050032 0x11c423984750162) (w 0xb4c08c804500d6 0x21c048808f0082 0x3a020c0150036 0x3142007c00104ee)))) (q (q (w 0x3c02384751826 0x21c2ee80eb0cc6 0x54048808f0082 0x5404380390036) (w 0x1a7c47d40418036 0xbac55281cb027a 0x1161ab82e704e2 0x9dc16e827309ca)) (q (w 0x3ec04782750176 0x5404380410c2e 0x124c59a406b8036 0x77c0ed88fb017a) (w 0xa943b2860680e3 0x4f403881f680ef 0x14a038c27105d6 0x14e30b80fb0bba)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(1,2089012),(2,123159664590943),(3,2089175),(4,17114521783),(5,15704457325),(6,1017931727580889129),(7,1148546555893424179),(8,16912810108),(9,990907380299677786),(10,15503990996),(11,1376380),(12,1013428677843796058),(13,15101231225),(14,127005875314824),(15,2190742900343816142564172455362596),(16,64077680670577712708386869),(17,1387139475112747028),(18,2804229382568962916361),(19,122609976328282),(20,2877975834164675854366),(21,3136257265096450080786),(22,127006143865001),(23,1058448729050923069),(24,1697926885017321503),(25,36270652577777240387076114),(26,846779546565157024),(27,1040455223410761818),(28,13422755943),(29,25301065836),(30,113949929481813871624708221),(31,15704498285),(32,15101231192),(33,15436054649),(34,68010047252089075324567721),(35,2089050),(36,1058469622255902921),(37,4612068855185597153309),(38,1638537),(39,126458199326809),(40,4612068856834864480281),(41,8301940122672010248242),(42,15034138713),(43,562980743304069165),(44,105015642357818),(45,123159664386100),(46,1842014031989407748),(47,15906611389),(48,855785096552456355),(49,14094897809208430493775),(50,36271390587173220915781682),(51,1531270607449301012),(52,15034122329),(53,123709286850611),(54,15436029976),(55,13691617436),(56,68010047315147166689075364),(57,1040456322922045591),(58,1040449724912951465),(59,267424669677232122537036775444),(60,23576378033471526839533598),(63,12618144956902162472982),(65,11437233557519181594646),(66,4612172461069321297970),(67,15436021862),(69,68010047283614822002065567),(70,983064),(71,983092),(72,14228062292),(73,138551887888505),(75,25503260797),(77,1747438439814627332),(79,1711436585125765173),(82,109962505535652),(83,15436415096),(84,22971214034791723016847364),(85,10182981076687983411221),(88,14362280022),(89,13422755912),(90,16912449656),(92,16913440980),(93,12214796342),(95,25503285373),(96,15704457322),(98,208915598319661),(104,1769956437951479812),(106,14020426318207704203336),(107,1783467236833591300),(110,217903743117077593395403317256),(111,93696436745360302324047897),(112,968380583385489559),(115,27986313341),(116,983045),(118,1144041311227420798),(119,15033368672),(120,13422764084),(123,100066498166935),(124,117658684211351),(125,11275272232),(128,1823999633479925764),(131,1035941177416278213),(132,1039908021006615114665756622852),(133,25301958781),(134,15034024025),(135,1805985234970443780),(138,13422755881),(140,1491001),(141,69288544848913866712194393554786074628),(147,13020618931),(150,213860246470686),(154,14363033689),(155,1040442027123564713),(157,64682143575892423724458034),(158,1013411083510481055),(159,11437553315291949621270),(161,968391031833305283),(162,15503990945),(163,37782916756040583989370933),(169,1058457525681610842),(171,6862751811351320395796),(173,14362935385),(174,129205166891098),(176,14094609578827983323160),(178,15704457315),(181,115463853326510728799469599),(183,1711506404919828540),(184,4686035996356653801525),(185,123709890592858),(186,8670960622023990534234),(187,1067459777066918061),(188,1693479918761877560),(189,999914579554418778),(190,9002984002601252053148),(191,579423041886041826690633777242),(192,1787965339506991108),(193,140204645507255),(203,11274756136),(204,215509513912350),(206,130304879992992),(207,4650111008089364958651736194094351541703311395),(209,15033114676),(212,15436021833),(215,12482723897),(219,1040449724912836771),(222,7969961822622585725023),(223,138553498501209),(229,130306960507064),(231,1751936541212688388),(232,1040455223410860239),(235,3416445),(238,222855202075917003447540531204),(240,15771574324),(243,100617260753065),(244,24483625881584896529629188),(247,1035927981531652258),(249,623991301299145839683968606233),(250,76775312959227681924882633),(253,210015244525599),(257,1040455773166674121),(258,1013428677844189274),(259,8302025740548591312986),(261,14295916634),(264,13825851550),(265,14430134362),(267,11437233557519181668374),(269,126033763704618822687694873),(270,314460346836157933512206548996),(277,11275280441),(279,56493974883377428374704869081222381572),(282,129206240960602),(291,1342104577746755623),(294,1769961388371099652),(295,140202833682601),(296,122609976598618),(297,129206509461594),(298,15906152610),(303,93696436884974090198638617),(306,123709890928730),(321,11275272265),(322,1787979085415464964),(326,13020651699),(328,264946674236686412472698241028),(331,123709890469978),(342,3449175),(343,3416373),(344,1144037463138041908),(345,123710025162842),(346,123710025097306),(349,948300458099523997570186256388),(352,13873095527012288438328),(364,17046683768),(366,12483231802),(367,8376902593699007187147768742764548),(371,129757473218729),(372,65974523306025),(375,121510330343514),(376,121510330736730),(377,255041340828965974745089818628),(382,169328549183493),(385,15503171693),(392,1013431976244879532),(393,17780412352524641137382975011207659524),(395,9371954918370355429467),(405,13872708214693944533032),(406,92367097372725),(443,8302034751047790485689),(445,8264997132317454835867),(454,3320792278522405650501),(457,17114652897),(460,14499703851815465615364),(461,115463853326546462927396895),(476,112163609419970),(484,13825990843),(486,12027664488512367419458),(497,1035941177416278210),(499,1035945575865442498),(501,37782916629923850497703956),(527,29622261631759766293725209),(532,15827792847988184399940),(538,15436677241),(545,106397868775002447660253216),(563,3481963),(577,15436415097),(582,1040455223477985475),(599,15772426401),(602,990910679573102740),(608,4612231013362437890104),(610,15436030004),(640,1008922878186299481),(646,2089185),(684,1067482319404376277),(687,569483248557709473859642834972),(702,1040449725718405270),(718,1630362445917511722),(723,1148521271354851497),(733,17047027838),(735,4611956265194912890900),(737,1693419986183716889),(744,13691756731),(763,12544222866021097578521),(796,3449189),(804,4612172461069321281586),(828,1892510),(832,8117540287063193477299),(847,123709823844559),(860,13825990839),(886,1035951067718426709),(887,1013428127551529110),(895,12987079838376621965392),(898,572023679438487608),(919,3186971),(920,1067481769648562348),(923,11364329356575061483556),(929,231453774987314),(932,557140121031371536258101895318),(944,1099002567986733239),(945,3449141),(948,29622261631759766427967513),(951,3449173),(952,918837140133249183),(965,139651399532665),(966,3416411),(976,229254751731762),(989,210015244476503),(991,1013430876934693071),(999,93091900048575593386844185),(1003,3514721),(1008,3416405),(1010,3449191),(1013,3383659),(1014,3416427),(1041,69827377856574),(1043,1013430876733251744),(1052,123159664599129),(1054,999917878962200774),(1060,127008694329559),(1069,229256563482677),(1087,756671264362012712),(1088,13087506581),(1091,139653682086047),(1115,1013431976714739913),(1119,123160268906652),(1127,572025879401341019),(1131,12215083159),(1149,13825794206),(1259,1040442027190706345),(1260,100067571908759),(1262,102816619503766),(1267,3383607),(1277,93694961032856553415655449),(1289,199019994112074),(1290,17114579127),(1294,11363757331797856657444),(1298,968391031363518614),(1303,3449209),(1304,210015244525659),(1305,103365905473687),(1310,968387181864665239),(1311,127007083389097),(1315,3383679),(1319,2793781),(1328,1925278),(1331,1558298803491758106),(1338,1612347497383510054),(1356,27717001310),(1359,210015244525647),(1368,572025876112662581),(1376,25502392427),(1392,15705358435),(1394,69827377856606),(1405,563009333626552370),(1407,210015244525655),(1418,103365905481791),(1433,29622261658783013325389849),(1438,3449143),(1451,13423149177),(1453,28186763358),(1465,126458065264724),(1471,227057674756187),(1489,208915598319645),(1491,69827377848414),(1497,25301065835),(1504,210015244181551),(1507,209465488711771),(1513,15839396013),(1514,11275280436),(1519,572025878461505589),(1528,123709890928812),(1542,12684927138),(1550,10470219925),(1555,855786745484386458),(1565,138554371817629),(1571,11363464596172608782381),(1580,6896781869252243332683779398844436),(1587,103366643867802),(1591,1040432131183288470),(1595,25502392397),(1598,999917329072120009),(1604,8486511197879192567903),(1605,9372081019710214209631),(1617,12544182333624451244061),(1637,1013430876934578335),(1638,138553901154425),(1661,138554169589859),(1668,918838790138970266),(1679,112162736890010),(1694,7932973754488771240105),(1695,968380585264734377),(1725,11437841561061196996633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2268531 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xc6468489d90e91 0x1bbc07b81ee8103 0xddc1e4835903ee 0xfac19482dd0102) (w 0x5cc14b81910462 0x173c2eb843b00be 0x1c402984750566 0x23406680770362)) (q (w 0xb9c1388641026a 0x1774048808f016a 0x3ec236804109ca 0x6c00a80870c2e) (w 0x180c00f40538002 0xb9c02986410936 0x23c035861701f6 0x6c04385dd0122))) (q (q (w 0x21c01c80150082 0x1ae200fc01b002a 0x298403087310d3e 0x1c409e82550476) (w 0x13941738271026a 0x7c08c82d30082 0xe400d8015014e 0x5600a801b010e)) (q (w 0x44a381e1007d 0x44a3893f0982 0xfc26089268037 0x433080110c42) (w 0x25c4016895c803f 0xac250402d8002 0xb40628ba30057 0x9d413c827b003e)))) (q (q (q (w 0x1f8400d869104ee 0x54356880903ae 0x7e00a801e805b 0x1ab44038c8b1531) (w 0x14e00089cd0083 0x6d412680630331 0x1cdc3d08bc101be 0x1d467d891512ba)) (q (w 0x27344db80530cc2 0x201c4f38a470036 0xabc17e88110fae 0x7c00a86ad1012) (w 0x25a00fc001005a 0x202400f802d83ae 0x5403486690d5a 0x9e413d802a803f))) (q (q (w 0x2e8c06287e10d22 0xae356880903ae 0x7a406680a90b79 0x31dc018806318b2) (w 0x184c4d889c10982 0x3145d1802b05fa 0xabc52387d70086 0x201c40887e103ae)) (q (w 0x10a018c6ad1012 0x10c01f86490056 0xc4023866315c2 0x6c1f4801f0dda) (w 0x8449c401b802a 0x1a400d80011326 0x364637401b802a 0xab4310807f1232))))) (q (q (q (q (w 0x46402d893b0212 0x24fc27e89471096 0x1d4115401f8002 0x4dc15840218232) (w 0x464010801f050e 0x7e26280031292 0xb9416989d700d9 0x5400f8119065a)) (q (w 0x275c5b9401f8036 0x46400f8939065a 0x24c00dc01b05a6 0x20240eb80970002) (w 0x5400d85010d5a 0x7200fc01b086a 0xcb421a801d809a 0x7c08c801b01e2))) (q (q (w 0x1e9c0b084428037 0x6042fb8ca30e7a 0x127457d401f8d22 0xea41d7801f054a) (w 0x1d8c52387d70c0e 0x205c41086390ede 0x2c0b280bf103a 0x2d407780e90cc2)) (q (w 0x6e400082d907d2 0x1fa401181ce803f 0x189c23c84770ec6 0x59405f8afb103a) (w 0x23406686610016 0x3ec51f80bb04ea 0x2d404780e9003e 0x19a4000860907d2)))) (q (q (q (w 0xd5c2f88d3c803f 0x1b02010c2dd0ec2 0x2dfc40e80bf005e 0x232015c7af0ede) (w 0x9dc16e802b0bee 0x405a808f0d22 0xd5c1bd8c668057 0x16fc191832905ba)) (q (w 0x23400080b5019a 0xb6430b80fb0056 0x23c077801f010e 0x8bc5278022805f) (w 0xbcc15c83510066 0x1f4c41480df00c6 0x11dc197821b0eda 0x3343b485bf08f2))) (q (q (w 0xb642ee80ef01d2 0x405a82750096 0x23c01780bb011a 0x192011c01f010e) (w 0x11c3318475001e 0x7c04385dd0046 0x24403480ef011e 0xa0a00fc01b002a)) (q (w 0x25a011c0b3003a 0x334033876f103a 0x2cc05a8091011a 0x6c00f808f0002) (w 0x6c00f80b30352 0x28fc17480fa803f 0x7c08c801b011e 0x7c08c801b0046)))))) (q (q (q (q (q (w 0x2c415d86d68047 0x2d407780e9000a 0x144014402f8002 0x15e431886030492) (w 0x2e9c41184670af6 0x30405f8147103e 0x177416c80b50016 0x182a014c001010e)) (q (w 0x9340e18793079a 0x6c40da806303ee 0x1443e987e31052 0x177405a80e910b6) (w 0x840008477011a 0x2ccc20f82130052 0xb8407d82710056 0xaac169808f011a))) (q (q (w 0x21c2ee82d90232 0x1a401784bf07d2 0x7c07780910172 0x6c043801505b2) (w 0x21c01c80010046 0xb7a010c01b0046 0x1b0c40b8009000a 0x3040b282dd0652)) (q (w 0x198c0c184750016 0x23c0748021008e 0x6c05a8091002a 0x26000801f0232) (w 0x5628d8ccb0cf1 0x251a00dca3f0039 0x19e200ec0010606 0x6dc246857d01c2)))) (q (q (q (w 0x13940d1893b003f 0x207451786ad0b86 0x187c49b88ff0d7a 0x2f544a38009003a) (w 0x2f4c5f8401d8002 0x42010c01508da 0x248a008c0010606 0x19e43dd8a330afa)) (q (w 0x1af41378817148e 0x540108bf100be 0x2074517832a8047 0x2d5c01189270d7a) (w 0x2400880170c42 0x7a008c5bb003a 0x1eec4d0401f8a36 0x26da011c001003e))) (q (q (w 0x187c4c180231462 0x440048807148e 0x7c4d040238002 0x260c48a81bf09f2) (w 0x2401186ad0c3e 0x2022011c0010022 0xae0118029805a 0x17c36c81911629)) (q (w 0x9c417380150cf2 0x1af440b8a4702b6 0x284c02b8290805b 0x20743b189050f9e) (w 0x279c5e0839b012e 0x9d442b8a470fd6 0x19844bf801b129a 0xe12017c009003e))))) (q (q (q (q (w 0x35419183c9028a 0x74401788170d7e 0x9c4181802d003e 0xb6356861f0012) (w 0xbe2be80730cf1 0xb441c810d03ea 0x8c008801d0012 0x212011c02b0d5a)) (q (w 0x44e68661007e 0x268c00f878a8057 0x271c2ef80090056 0x3b44af82750cc2) (w 0xec160401d803a 0x7400089cd1372 0x8c4e68661007e 0x2d5a008c0010022))) (q (q (w 0x760048265002a 0x64c1dc8c1d0969 0x173c2e983dd08d6 0x76008801c803f) (w 0xc0c41c803b0d59 0xa601486ac8047 0xa4310887f124d 0x24a00bc01d002e)) (q (w 0x40048265002a 0xec0ad86ac803b 0x5fa014c265002a 0x642e788d708d6) (w 0x7442878661091a 0x6c18180290566 0x7600e800904ca 0x102014c1b500f1)))) (q (q (q (w 0x80a015c0011072 0xac049802d805e 0x4400b801d0012 0x74011402b8002) (w 0xec08686ac8047 0x24011802d0606 0x5c008802b003a 0x441328014802f)) (q (w 0x4600b878b0012 0x19841608bb3138d 0x5c00889b9139a 0x2bc04140118002) (w 0x19a400840178386 0x19e40c8808a8023 0x845f8823d046e 0x5628d846d002a))) (q (q (w 0x298200ec0110905 0x155413784af0ee2 0x2982010c04917e2 0xb9a011c51b1996) (w 0x3332015c0490ab2 0x812018c0010022 0x13c35640338a1e 0xc4085803b8022)) (q (w 0x1f3c14840418c26 0x119c13a8bc11426 0x207440f89570ec6 0x72c1108ac105d6) (w 0x160c1a388b70622 0x243c36b86d90ad6 0x39c414843505ce 0x21ac004801d0062))))))) (q (q (q (q (q (q (w 0x444dd89c11282 0xacc45b84348087 0x44004804304ca 0xf9a020c6130082) (w 0x12d422b8c3b1102 0x146c23682e707de 0xea021c0010012 0x25ac21a8021007a)) (q (w 0x10400e800910b6 0xc400889c11282 0xec01584348043 0x202201dc0110012) (w 0x10400e803b0042 0x93c21a401d8c26 0x76008801d0906 0x8664488390e09))) (q (q (w 0x157a01dc80902f1 0x31dc5d181fb153e 0x25040eb80c51362 0x34f201ec011003a) (w 0xbac1ab81bd07a2 0x1045e089568083 0x216c4b5803d0dae 0x26c421a85110906)) (q (w 0x4400e89410042 0x28bc0bc40218012 0x4400e80211056 0x7400889c10076) (w 0x94c0bd40218062 0xee17881748063 0x67a010c6130041 0x4041428753036a)))) (q (q (q (w 0xf613a85dd01ae 0x198c01f81f3121d 0x840018613137e 0xe0008011003a) (w 0x4601d815d1a3d 0x1bc11a82ef0025 0x342418d8215051a 0x7601d815d0ba2)) (q (w 0x41c1f188810969 0x173c45b819308ca 0x143c01982b30ba6 0x54c009402184ca) (w 0x4e105815d003a 0x8e17385590045 0xca413b80c90b7d 0xee32783988067))) (q (q (w 0x5741e482510061 0x197a018c487003a 0x405a403f8002 0x12e0008c3a8093) (w 0x292000c00102dd 0x126401681dd002e 0x87436c4017897e 0x216c0198829153e)) (q (w 0x16e2019c64d0c9e 0x13603d818703d2 0x41410b80350175 0x66437f85b9030a) (w 0x3a42b8804d03d2 0x27740f38a3c806b 0xf43a1404f850e 0x1f402780bb04ea))))) (q (q (q (q (w 0x20bc3eb8035087a 0x2d6c59e8a311052 0x2e8c360803b0646 0xb74326864f0bba) (w 0x15c402480e90066 0xcc16e8031178e 0x3ec30a804901d2 0x2ea019c6290c2e)) (q (w 0x1b6c0b883471a7e 0xd6024885b1052 0xe2c69f8c7d0d71 0x12fc24c81dd004e) (w 0xbac0fb81df1462 0x6c40da8ab10176 0x20743b18743143a 0x216c04f80c31052))) (q (q (w 0x3a416e815704ee 0x2cc2ee808f0092 0x185c07d82710c2a 0x233c018403b811a) (w 0x23c02480330076 0xd4405d4031811a 0x1b642bd80410332 0xf32019ca9f0dae)) (q (w 0x91c53a8445071e 0x1f943f6859d1426 0x1e54019882b1052 0x40402e80d10ea6) (w 0x3a40628c771746 0xbd405984bf0092 0x181c0dd80288067 0x1b5c36c838d0af6)))) (q (q (q (w 0x291c2ce8a13153e 0x207c40b863908ce 0x233c17a8033103a 0xc400580c10076) (w 0x185c05980fb0a22 0x12424c85dd0c2a 0xa616c80ef011e 0x122018c3030091)) (q (w 0x2f0409640339582 0x6d41c880168077 0x117430384290362 0x15e401d40178756) (w 0x23201dc6d70136 0x311a01ec0490f9e 0x5c01e803b065e 0x2cf43a18a4702d6))) (q (q (w 0x205c41086390ec6 0x1240748033103a 0xb446780b304ea 0x23c024801b0176) (w 0xc433081650182 0xa404380ef05b2 0x2ca00bc0030012 0x3ec311800d005e)) (q (w 0x240148087002e 0x82c008400d8006 0xb645ef80488023 0x47c5334017800a) (w 0x23402a804d01ba 0x2c400280ef0022 0x3a404d872f05ba 0x2ac6bd801c8053)))))) (q (q (q (q (q (w 0x1e84152847108f6 0x1c6c01480bb04ea 0x1f5c5d1810f004a 0x1d8c59e81d70f1a) (w 0x1b5c4158829105e 0x2b94327864d0c02 0xb6402480e90932 0x18542ee80b1000a)) (q (w 0x5e00b82dd0c2e 0x21c00b8ba70181 0x5e00282d90092 0x2400b803115c9) (w 0x1416c808f0092 0x2c2006c003001a 0x3c57d847b000e 0x23c331800b02ca))) (q (q (w 0xc024800d008e 0x81400f8018800f 0x143c13282b3006e 0x994009400d8012) (w 0x4f407c8c0c801f 0x1ae40fb82cf0702 0x82009c27105d6 0x5da006c009001a)) (q (w 0xecc1db806f0792 0xb9c0218193056a 0x241328827116e 0x27ec0464017801a) (w 0x12442d834b0eda 0x81c33c401984ea 0x6c05d801905ba 0x24132820b011e)))) (q (q (q (w 0xc003800d0162 0x1bc1078080801b 0x64423582110ba2 0x1efc2e985cf0326) (w 0x6742e080808033 0x137200ec231066e 0x2ec09f80d91092 0x1c28784870036)) (q (w 0x23c42d876d0012 0x309a00fc0030092 0x6426e8bf111ae 0x6c246828d1092) (w 0x7441e4850f090e 0x97c04640218012 0x124047885b0eda 0x72c2e740258006))) (q (q (w 0x1b5c36c856b068e 0x216c41482e705d6 0x112014c46d0092 0xb74016c2870a36) (w 0x3ec16c808f0052 0x1854059851b0c2e 0x1c0048003010e 0x3c015813a8053)) (q (w 0x3e17386410092 0x6418885550039 0x1eec2b583470162 0x39c41486d70db2) (w 0x3c00b88870096 0x185c07d85dd05ce 0x2430a80b30a36 0x2ac416e8275000e))))) (q (q (q (q (w 0xb6404380290176 0x3e0018049011e 0x452009c8fb0025 0x2c200ac0fb002a) (w 0x6c05d8025003e 0x4ec00640178006 0xb74330802102ca 0x6c05d8275002e)) (q (w 0x12400480150606 0xb640038003011e 0xe2006c00f0006 0xc0068007049e) (w 0x3e001861701f6 0x1c0078393010d 0x1b2001c003001a 0x1e262800305ca))) (q (q (w 0x34fa006c0f5062d 0x3e1e883d50d72 0x49c34082ef02f9 0x20f401381e70d32) (w 0x46401c800f0a22 0xc04682e101f6 0xd402c4015811e 0x118c00640179a7e)) (q (w 0x14440a18a25107a 0x15c400b8039001e 0x23417080fb002a 0x23c00181190012) (w 0x1c077808705b2 0x10e411d803e801b 0xb9c007807107de 0xe4287846d0056)))) (q (q (q (w 0x23417080fb0012 0x21c0018119011e 0x1d0a006c00d000e 0x205c3608b5b0526) (w 0x1774008847b16fe 0x46c1498000801f 0x2c57f882903ae 0x2f7c16e800f0182)) (q (w 0x18542ee80e90092 0xc04381190012 0x3bc0588005011e 0x6006800705b2) (w 0x464138813d0025 0xc4a002c00305a6 0x72c23d857f068e 0xca4002869f04ca))) (q (q (w 0xb406081af04ee 0xb4c01182e70a36 0x2c407480490232 0xc04682e101f6) (w 0x177401c8009011e 0x1c006808705b2 0x22fc50a40018002 0x9c42d3838702a2)) (q (w 0x1c043861701f6 0x46400082d306c6 0x143400040058006 0x6c1154001800a) (w 0x1600180010232 0x6c0cb82e9011d 0x1400180010232 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h46 h50 h52 h58 h59 h61 h64 h76 h90 h96 h114 h119 h120 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u55 := (R u119 Z2806 119)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268531 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1004,Z1869,(R u52 (R u50 Z2554 50) 52)⟩,⟨⟨(R u71 Z301 71),Z3940,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1232 57),(R u57 Z2081 57),(R u119 Z2858 119)⟩,⟨⟨Z531,(R Z4017 u76 76),Z531,Z531⟩,Z1442,Z2237,Z3351⟩,⟨⟨(R u71 Z732 71),Z4110,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R u96 Z1635 96) u128 128),Z2396,Z3596⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1057,(R u6 Z1915 6),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3959,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1291 u58 58),(R (R Z2138 u46 46) u58 58),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R Z602 u5 5),Z4037,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1480 u125 125),Z2266,Z3425⟩,⟨⟨(R u65 Z821 65),Z4130,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1685 65),Z2422,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1110,(R u7 Z1965 7),Z2753⟩,⟨⟨Z421,(R Z3979 u76 76),Z421,Z421⟩,Z1350,Z2185,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z647 6),(R Z4057 u90 90),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1522 96),(R Z2328 u125 125),Z3479⟩,⟨⟨(R (R Z897 u90 90) u114 114),Z4157,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1748,Z2465,Z3721⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3920,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1164,Z2042,(R u120 (R u119 Z2833 119) 120)⟩,⟨⟨Z481,Z3997,Z481,Z481⟩,Z1389,(R Z2221 u123 123),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z694 7),Z4078,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1566 96),Z2374,Z3564⟩,⟨Z933,Z1794,(R u57 (R u50 Z2496 50) 57),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3859,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1022,Z1883,Z2594⟩,⟨⟨(R u71 Z309 71),Z3945,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1257 121),(R u121 Z2096 121),(R u120 Z2901 120)⟩,⟨⟨Z539,(R Z4022 u76 76),Z539,Z539⟩,(R Z1453 u61 61),Z2241,Z3375⟩,⟨⟨Z752,Z4114,Z752,Z752⟩,(R (R u96 Z1639 96) u128 128),Z2409,Z3610⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3882,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1079,(R Z1926 u46 46),Z2700⟩,⟨⟨(R u1 Z376 1),Z3963,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1295 u58 58),(R (R Z2143 u46 46) u58 58),(R (R Z2998 u90 90) u114 114)⟩,⟨⟨Z616,Z4042,Z616,Z616⟩,Z1488,(R Z2275 u76 76),Z3434⟩,⟨⟨(R u65 Z832 65),Z4135,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u50 Z1701 50),Z2429,Z3692⟩⟩,⟨⟨⟨Z164,Z3906,Z164,Z164⟩,(R u7 Z1124 7),(R u7 Z1976 7),Z2761⟩,⟨⟨Z433,(R Z3983 u90 90),Z433,Z433⟩,(R Z1370 u123 123),(R Z2193 u59 59),Z3204⟩,⟨⟨(R u70 Z664 70),(R Z4062 u90 90),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1546,Z2359,Z3503⟩,⟨⟨Z903,Z4165,Z903,Z903⟩,Z1760,Z2474,Z3735⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3924,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u120 (R u96 Z1198 96) 120),(R u120 Z2049 120),(R u120 (R u119 Z2837 119) 120)⟩,⟨⟨Z495,Z4003,Z495,Z495⟩,(R Z1400 u32 32),Z2225,Z3320⟩,⟨⟨(R u7 Z703 7),Z4082,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1571,Z2381,Z3570⟩,⟨Z945,Z1799,(R u57 Z2506 57),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,Z1892,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u71 Z313 71),Z3949,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1263 u90 90),(R u121 Z2104 121),(R u57 Z2928 57)⟩,⟨⟨Z553,(R Z4027 u76 76),Z553,Z553⟩,Z1462,Z2251,Z3382⟩,⟨⟨(R u96 Z775 96),Z4120,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u1 Z1658 1),Z2413,Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3886,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),(R u70 Z1941 70),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u1 Z385 1),Z3969,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1333,Z2161,(R (R (R Z3099 u116 116) u123 123) u128 128)⟩,⟨⟨Z625,Z4047,Z625,Z625⟩,Z1500,(R Z2302 u61 61),Z3443⟩,⟨⟨Z845,Z4141,Z845,Z845⟩,Z1715,Z2433,Z3708⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3910,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u119 (R u71 Z1146 71) 119),(R u71 Z1999 71),(R u120 Z2781 120)⟩,⟨⟨Z442,Z3987,Z442,Z442⟩,(R Z1374 u123 123),Z2197,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u70 Z673 70),Z4067,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1552,Z2363,Z3522⟩,⟨Z919,Z1774,Z2483,Z3758⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3930,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u120 (R u96 Z1207 96) 120),Z2064,(R u120 (R u119 Z2841 119) 120)⟩,⟨⟨Z513,Z4009,Z513,Z513⟩,(R u96 Z1419 96),Z2229,Z3324⟩,⟨⟨(R u71 Z717 71),Z4088,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1576,Z2385,Z3578⟩,⟨Z951,Z1847,(R u121 Z2531 121),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1045,(R Z1902 u69 69),(R u52 Z2655 52)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3955,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1277,Z2117,(R u121 Z2934 121)⟩,⟨⟨Z590,(R Z4032 u90 90),Z590,Z590⟩,(R Z1476 u125 125),Z2257,Z3412⟩,⟨⟨(R u1 Z795 1),Z4124,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1675 65),Z2418,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1100 70),(R u70 Z1950 70),(R u119 Z2738 119)⟩,⟨⟨(R u65 Z408 65),Z3975,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1344 u59 59),Z2167,(R (R (R Z3103 u116 116) u123 123) u128 128)⟩,⟨⟨(R u6 Z635 6),(R Z4052 u90 90),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1510 96),(R Z2323 u125 125),Z3469⟩,⟨⟨(R u50 Z860 50),Z4146,(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1742 u114 114),(R (R Z2459 u46 46) u64 64),Z3715⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3916,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1153 71),(R u119 (R u71 Z2004 71) 119),Z2788⟩,⟨⟨Z474,Z3993,Z474,Z474⟩,Z1379,Z2214,(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4072,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1562 96),Z2368,Z3539⟩,⟨Z925,Z1780,(R Z2487 u128 128),Z3763⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3936,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u57 Z1225 57),(R u57 Z2074 57),(R u119 Z2846 119)⟩,⟨⟨(R Z522 u76 76),Z4013,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1431,Z2233,Z3335⟩,⟨⟨(R u71 Z726 71),Z4104,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1624 96),Z2390,Z3589⟩,⟨(R Z1000 u116 116),(R Z1851 u116 116),(R u52 (R u50 Z2545 50) 52),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3841,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1009,(R Z1874 u5 5),(R u52 (R u50 Z2557 50) 52)⟩,⟨⟨(R u71 Z302 71),Z3942,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1234 57),(R u57 Z2083 57),(R u120 (R u119 Z2888 119) 120)⟩,⟨⟨Z533,(R Z4018 u76 76),Z533,Z533⟩,Z1445,Z2238,Z3353⟩,⟨⟨Z735,Z4111,Z735,Z735⟩,(R (R u96 Z1636 96) u128 128),Z2398,Z3598⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,(R u6 Z1065 6),(R u6 Z1918 6),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3960,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1292 u58 58),(R (R Z2140 u46 46) u58 58),(R u121 Z2973 121)⟩,⟨⟨Z609,Z4038,Z609,Z609⟩,Z1481,(R Z2271 u76 76),Z3427⟩,⟨⟨(R u65 Z824 65),Z4131,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1687,Z2424,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1116 7),(R u7 Z1967 7),(R u50 Z2758 50)⟩,⟨⟨Z424,(R Z3980 u76 76),Z424,Z424⟩,Z1356,Z2188,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u6 Z650 6),(R Z4058 u90 90),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1523 96),Z2356,Z3486⟩,⟨⟨Z898,Z4159,Z898,Z898⟩,Z1751,Z2466,Z3722⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3921,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1187 u32 32) u56 56),(R u120 Z2043 120),(R u120 (R u119 Z2834 119) 120)⟩,⟨⟨Z484,Z3998,Z484,Z484⟩,Z1390,(R Z2222 u123 123),Z3317⟩,⟨⟨(R u7 Z695 7),Z4079,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1567 96),Z2377,Z3566⟩,⟨Z935,Z1795,(R u57 (R u50 Z2497 50) 57),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1025 u5 5),Z1884,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u71 Z310 71),Z3946,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1258 121),(R u121 Z2098 121),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z550,(R Z4023 u76 76),Z550,Z550⟩,(R Z1454 u61 61),Z2242,Z3376⟩,⟨⟨(R Z760 u32 32),Z4115,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1640,Z2410,Z3613⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3883,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1086 70),(R u70 Z1935 70),Z2706⟩,⟨⟨(R u1 Z377 1),Z3964,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1322,Z2154,Z3052⟩,⟨⟨Z618,Z4043,Z618,Z618⟩,Z1490,Z2276,Z3437⟩,⟨⟨(R u65 Z834 65),Z4137,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u50 Z1705 50),Z2430,Z3696⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z3907 u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u7 Z1127 7),(R u71 Z1993 71),Z2762⟩,⟨⟨Z434,(R Z3984 u90 90),Z434,Z434⟩,(R Z1371 u123 123),(R Z2194 u59 59),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u70 Z667 70),Z4063,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1547,Z2360,Z3509⟩,⟨⟨Z907,Z4166,Z907,Z907⟩,Z1763,Z2476,Z3737⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3927,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u96 Z1200 96),(R u120 Z2051 120),(R u120 (R u119 Z2838 119) 120)⟩,⟨⟨Z496,Z4004,Z496,Z496⟩,(R u96 Z1406 96),Z2226,Z3321⟩,⟨⟨(R u7 Z704 7),Z4084,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1572,Z2382,Z3572⟩,⟨Z947,Z1812,(R u121 Z2525 121),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,Z1895,(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3950,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1270,(R u121 Z2106 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z580,(R Z4029 u76 76),Z580,Z580⟩,Z1466,Z2252,Z3384⟩,⟨⟨(R u96 Z781 96),Z4121,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u1 Z1659 1),Z2414,Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3895,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),(R u70 Z1944 70),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z396 65),Z3970,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1334,Z2164,(R (R (R Z3100 u116 116) u123 123) u128 128)⟩,⟨⟨(R Z627 u69 69),(R Z4048 u90 90),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1502 u32 32),Z2304,Z3445⟩,⟨⟨(R u50 Z849 50),Z4142,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1721,Z2435,Z3710⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3911,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1148 71),(R u119 (R u71 Z2000 71) 119),(R u120 Z2782 120)⟩,⟨⟨Z443,Z3988,Z443,Z443⟩,Z1375,Z2198,(R Z3209 u125 125)⟩,⟨⟨(R u70 Z674 70),Z4068,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1553,Z2365,Z3524⟩,⟨Z921,Z1775,(R Z2484 u128 128),Z3759⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3933,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1216,(R u57 Z2067 57),(R u119 Z2843 119)⟩,⟨⟨Z516,Z4010,Z516,Z516⟩,(R (R Z1425 u76 76) u90 90),Z2230,Z3327⟩,⟨⟨(R u71 Z720 71),Z4089,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1586,Z2387,Z3579⟩,⟨Z972,(R Z1848 u116 116),(R u121 Z2532 121),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,Z1905,(R u52 Z2656 52)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3956,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1280,Z2119,(R u121 Z2942 121)⟩,⟨⟨Z596,Z4033,Z596,Z596⟩,(R Z1477 u125 125),Z2260,Z3417⟩,⟨⟨(R u1 Z798 1),Z4126,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1676 65),Z2419,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3899,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1102 70),(R u70 Z1951 70),(R u119 Z2739 119)⟩,⟨⟨(R u65 Z409 65),Z3976,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1345 u59 59),Z2168,Z3158⟩,⟨⟨(R u6 Z638 6),(R Z4053 u90 90),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1511 96),(R Z2325 u125 125),Z3470⟩,⟨⟨(R u50 Z863 50),Z4153,(R u50 Z863 50),(R u50 Z863 50)⟩,(R Z1744 u114 114),(R Z2460 u64 64),Z3716⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3917,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u119 (R u71 Z1155 71) 119),Z2011,(R u120 Z2793 120)⟩,⟨⟨Z477,Z3994,Z477,Z477⟩,Z1383,(R Z2217 u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z682,Z4074,Z682,Z682⟩,(R u96 Z1563 96),Z2369,Z3540⟩,⟨Z926,Z1783,Z2488,Z3775⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3937,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1226 57),(R u57 Z2076 57),(R u119 Z2847 119)⟩,⟨⟨(R Z524 u76 76),Z4014,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1434,Z2234,Z3337⟩,⟨⟨(R u71 Z727 71),Z4105,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1625 96),Z2392,Z3591⟩,⟨(R Z1001 u116 116),Z1852,(R u50 Z2547 50),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1013,(R Z1875 u5 5),(R u50 Z2560 50)⟩,⟨⟨(R u71 Z303 71),(R Z3943 u76 76),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1235 57),Z2086,(R u120 (R u119 Z2889 119) 120)⟩,⟨⟨Z534,(R Z4020 u76 76),Z534,Z534⟩,(R Z1450 u61 61),Z2239,Z3372⟩,⟨⟨Z739,Z4112,Z739,Z739⟩,(R (R u96 Z1637 96) u128 128),Z2399,Z3602⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3880,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1074 6),(R u6 Z1921 6),(R u52 Z2667 52)⟩,⟨⟨(R u1 Z370 1),Z3961,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1293 u58 58),(R Z2141 u58 58),(R u121 Z2975 121)⟩,⟨⟨Z610,Z4039,Z610,Z610⟩,Z1486,(R Z2272 u76 76),Z3432⟩,⟨⟨(R u65 Z828 65),Z4132,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1693,Z2425,Z3690⟩⟩,⟨⟨⟨Z141,(R Z3904 u76 76),Z141,Z141⟩,(R u7 Z1118 7),(R u7 Z1971 7),(R u50 Z2759 50)⟩,⟨⟨Z425,Z3981,Z425,Z425⟩,Z1362,(R Z2191 u59 59),Z3201⟩,⟨⟨(R Z656 u46 46),(R Z4060 u90 90),(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1532 u90 90),Z2357,Z3500⟩,⟨⟨Z899,Z4160,Z899,Z899⟩,Z1754,Z2470,Z3724⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3922,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u96 Z1194 96),(R u120 Z2045 120),(R u120 (R u119 Z2835 119) 120)⟩,⟨⟨Z490,Z3999,Z490,Z490⟩,Z1391,Z2223,Z3318⟩,⟨⟨(R u7 Z697 7),Z4080,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1569 96),Z2379,Z3568⟩,⟨Z939,Z1797,(R u57 Z2499 57),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3861,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1028 u5 5),Z1886,(R u119 Z2632 119)⟩,⟨⟨(R u71 Z311 71),(R Z3947 u90 90),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1260 121),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨Z551,(R Z4024 u76 76),Z551,Z551⟩,Z1459,Z2243,Z3378⟩,⟨⟨(R Z763 u32 32),Z4117,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u1 Z1647 1),Z2411,Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3884,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),(R u70 Z1938 70),Z2710⟩,⟨⟨(R u1 Z379 1),Z3967,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1328,Z2158,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z619,Z4045,Z619,Z619⟩,Z1491,(R (R Z2297 u46 46) u61 61),Z3439⟩,⟨⟨(R u65 Z837 65),Z4138,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u50 Z1707 50),Z2431,Z3706⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3908 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,(R Z1132 u55 55),(R u119 (R u71 Z1994 71) 119),(R u50 Z2770 50)⟩,⟨⟨Z437,Z3985,Z437,Z437⟩,(R Z1372 u123 123),(R Z2195 u59 59),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u70 Z668 70),Z4065,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1549,Z2361,Z3512⟩,⟨⟨Z913,Z4167,Z913,Z913⟩,Z1768,Z2479,Z3739⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3928,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u120 Z1202 120),(R u120 Z2054 120),(R u120 (R u119 Z2839 119) 120)⟩,⟨⟨Z500,Z4005,Z500,Z500⟩,(R u96 Z1408 96),Z2227,Z3322⟩,⟨⟨(R u7 Z706 7),Z4085,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1573,Z2383,Z3574⟩,⟨Z949,Z1830,(R u121 Z2528 121),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R Z1900 u69 69),(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨Z315,Z3951,Z315,Z315⟩,Z1272,(R u121 Z2107 121),(R u121 Z2932 121)⟩,⟨⟨Z583,(R Z4030 u76 76),Z583,Z583⟩,Z1468,Z2254,Z3385⟩,⟨⟨(R Z787 u76 76),Z4122,(R Z787 u76 76),(R Z787 u76 76)⟩,(R u65 Z1670 65),Z2415,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3896,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),(R u70 Z1946 70),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u65 Z399 65),Z3973,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1336,Z2165,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R Z628 u69 69),(R Z4049 u90 90),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1505 u32 32),Z2306,Z3446⟩,⟨⟨(R u50 Z854 50),Z4144,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1724,(R (R Z2456 u46 46) u64 64),Z3712⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3912,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1150 71),(R u71 Z2002 71),(R u120 Z2783 120)⟩,⟨⟨(R (R Z468 u76 76) u90 90),Z3991,(R (R Z468 u76 76) u90 90),(R (R Z468 u76 76) u90 90)⟩,Z1377,Z2200,Z3211⟩,⟨⟨(R u70 Z676 70),Z4069,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1555 u32 32),Z2366,Z3531⟩,⟨Z922,Z1777,(R Z2485 u128 128),Z3760⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3934,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1220 57),(R u57 Z2070 57),(R u119 Z2844 119)⟩,⟨⟨Z519,Z4011,Z519,Z519⟩,Z1428,Z2231,Z3331⟩,⟨⟨(R u71 Z721 71),Z4102,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1614 96),Z2388,Z3581⟩,⟨Z994,(R Z1849 u116 116),(R Z2537 u114 114),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1051 u69 69),(R u6 Z1909 6),(R u52 Z2657 52)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3957,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1283,Z2126,(R u121 Z2943 121)⟩,⟨⟨Z599,Z4034,Z599,Z599⟩,(R Z1478 u125 125),Z2261,Z3422⟩,⟨⟨(R u1 Z804 1),Z4127,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1679 65),Z2420,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1103 70),Z1958,(R u119 Z2742 119)⟩,⟨⟨(R u65 Z411 65),Z3977,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1346 u59 59),Z2169,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z641 6),(R Z4054 u90 90),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1516,(R Z2326 u125 125),Z3471⟩,⟨⟨Z872,Z4155,Z872,Z872⟩,(R Z1745 u114 114),(R (R Z2461 u46 46) u64 64),Z3718⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3918,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u119 (R u71 Z1156 71) 119),Z2022,(R u120 Z2794 120)⟩,⟨⟨Z478,Z3995,Z478,Z478⟩,Z1384,(R Z2219 u123 123),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨⟨Z686,Z4075,Z686,Z686⟩,(R u96 Z1564 96),Z2371,Z3545⟩,⟨Z928,Z1786,(R u57 (R u50 Z2490 50) 57),Z3776⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3938,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 Z1229 57),(R u57 Z2078 57),(R u119 Z2849 119)⟩,⟨⟨Z528,(R Z4015 u76 76),Z528,Z528⟩,Z1436,Z2235,Z3339⟩,⟨⟨(R u71 Z729 71),Z4107,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1627 96),Z2393,Z3593⟩,⟨(R Z1002 u116 116),Z1860,(R u50 Z2551 50),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3858,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1019,Z1880,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u71 Z308 71),(R Z3944 u76 76),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1255 121),(R u121 Z2093 121),(R u120 (R u119 Z2895 119) 120)⟩,⟨⟨Z537,(R Z4021 u76 76),Z537,Z537⟩,(R Z1451 u61 61),Z2240,Z3373⟩,⟨⟨Z746,Z4113,Z746,Z746⟩,(R (R u96 Z1638 96) u128 128),Z2401,Z3603⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3881,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1077 6),(R u6 Z1924 6),(R (R u52 Z2672 52) u56 56)⟩,⟨⟨(R u1 Z373 1),Z3962,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1294 u58 58),(R (R Z2142 u46 46) u58 58),(R u121 Z2978 121)⟩,⟨⟨Z612,Z4040,Z612,Z612⟩,Z1487,(R Z2273 u76 76),Z3433⟩,⟨⟨(R u65 Z830 65),Z4134,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1698,Z2427,Z3691⟩⟩,⟨⟨⟨Z161,Z3905,Z161,Z161⟩,(R u7 Z1122 7),(R u7 Z1973 7),(R u50 Z2760 50)⟩,⟨⟨Z431,Z3982,Z431,Z431⟩,Z1365,Z2192,Z3202⟩,⟨⟨(R u70 Z661 70),(R Z4061 u90 90),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1534,Z2358,Z3501⟩,⟨⟨Z900,Z4161,Z900,Z900⟩,Z1757,Z2472,Z3733⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3923,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u120 Z1196 120),Z2048,(R u120 (R u119 Z2836 119) 120)⟩,⟨⟨Z493,Z4000,Z493,Z493⟩,Z1395,Z2224,Z3319⟩,⟨⟨(R u7 Z700 7),Z4081,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1570 96),Z2380,Z3569⟩,⟨Z942,Z1798,(R u57 Z2505 57),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1032,Z1889,(R u119 Z2639 119)⟩,⟨⟨(R u71 Z312 71),(R Z3948 u90 90),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1261 121),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨Z552,(R Z4026 u76 76),Z552,Z552⟩,Z1460,Z2250,Z3380⟩,⟨⟨(R u96 Z768 96),Z4118,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u1 Z1653 1),Z2412,Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3885,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),(R u70 Z1940 70),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u1 Z383 1),Z3968,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1330,Z2160,Z3094⟩,⟨⟨Z622,Z4046,Z622,Z622⟩,Z1499,(R (R Z2299 u46 46) u61 61),Z3441⟩,⟨⟨Z840,Z4139,Z840,Z840⟩,(R u50 Z1710 50),Z2432,Z3707⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3909,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1142 71),(R u71 Z1997 71),(R u50 Z2771 50)⟩,⟨⟨Z440,Z3986,Z440,Z440⟩,(R Z1373 u123 123),(R Z2196 u59 59),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u70 Z670 70),Z4066,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1550,Z2362,Z3519⟩,⟨Z916,Z1769,(R Z2482 u128 128),Z3756⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3929,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u120 (R u96 Z1204 96) 120),Z2059,(R u120 (R u119 Z2840 119) 120)⟩,⟨⟨Z512,Z4006,Z512,Z512⟩,Z1410,Z2228,Z3323⟩,⟨⟨(R u71 Z714 71),Z4087,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1575,Z2384,Z3575⟩,⟨Z950,(R Z1846 u116 116),(R u121 Z2529 121),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R Z1901 u69 69),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3952,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1275,(R u121 Z2109 121),(R u121 Z2933 121)⟩,⟨⟨Z586,(R Z4031 u76 76),Z586,Z586⟩,Z1471,Z2255,Z3386⟩,⟨⟨Z792,Z4123,Z792,Z792⟩,(R u65 Z1673 65),Z2416,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3897,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1099 70),(R u70 Z1949 70),(R u119 Z2730 119)⟩,⟨⟨(R u65 Z405 65),Z3974,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1339,Z2166,(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R Z631 u69 69),(R Z4051 u90 90),(R Z631 u69 69),(R Z631 u69 69)⟩,(R u96 Z1509 96),Z2311,Z3454⟩,⟨⟨(R u50 Z858 50),Z4145,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1730,(R (R Z2458 u46 46) u64 64),Z3713⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3915,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u119 (R u71 Z1152 71) 119),(R u119 (R u71 Z2003 71) 119),Z2787⟩,⟨⟨(R (R Z473 u76 76) u90 90),Z3992,(R (R Z473 u76 76) u90 90),(R (R Z473 u76 76) u90 90)⟩,Z1378,Z2203,(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4071,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1561 96),Z2367,Z3536⟩,⟨Z924,Z1778,(R Z2486 u128 128),Z3762⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3935,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u57 Z1223 57),(R u57 Z2072 57),(R u119 Z2845 119)⟩,⟨⟨(R Z521 u76 76),Z4012,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1430,Z2232,Z3333⟩,⟨⟨(R u71 Z723 71),Z4103,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1619 96),Z2389,Z3582⟩,⟨(R Z999 u116 116),(R Z1850 u116 116),(R u52 (R u50 Z2544 50) 52),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1053 u69 69),(R u6 Z1912 6),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3958,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1290,Z2132,(R u121 Z2944 121)⟩,⟨⟨(R Z601 u5 5),Z4036,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1479 u125 125),Z2263,Z3424⟩,⟨⟨Z814,Z4129,Z814,Z814⟩,(R u65 Z1682 65),Z2421,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,(R u7 Z1962 7),(R Z2751 u125 125)⟩,⟨⟨Z417,Z3978,Z417,Z417⟩,(R Z1348 u59 59),Z2170,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),(R Z4055 u90 90),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,(R Z2327 u125 125),Z3472⟩,⟨⟨(R (R Z896 u90 90) u114 114),Z4156,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1746,Z2462,Z3719⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3919,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1163,(R Z2034 u56 56),(R Z2804 u114 114)⟩,⟨⟨Z480,Z3996,Z480,Z480⟩,Z1385,(R Z2220 u123 123),(R u119 Z3257 119)⟩,⟨⟨(R u7 Z691 7),Z4076,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1565 96),Z2372,Z3563⟩,⟨Z929,Z1789,(R u57 (R u50 Z2493 50) 57),Z3778⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3939,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1231 57),(R u57 Z2080 57),(R u119 Z2850 119)⟩,⟨⟨Z530,(R (R Z4016 u76 76) u90 90),Z530,Z530⟩,Z1440,Z2236,Z3341⟩,⟨⟨(R u71 Z730 71),Z4108,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1634 96),Z2394,Z3594⟩,⟨(R Z1003 u116 116),Z1866,(R u52 (R u50 Z2553 50) 52),Z3839⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
