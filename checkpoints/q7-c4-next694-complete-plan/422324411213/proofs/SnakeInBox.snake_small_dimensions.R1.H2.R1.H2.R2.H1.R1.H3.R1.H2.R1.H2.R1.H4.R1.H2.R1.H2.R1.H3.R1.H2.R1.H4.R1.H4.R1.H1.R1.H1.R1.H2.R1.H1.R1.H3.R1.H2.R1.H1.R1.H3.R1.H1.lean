import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2439461 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (lf 12685025453) (lf 1044949476249747652) (lf 8389501035)) (node (node (lf 117658348617879) (lf 117660227125306) (lf 117658348617879) (lf 117658348617879)) (lf 33538661834789) (lf 114912858317001) (lf 1657386792661942320)) (node (lf 14966595743) (lf 33539064504365) (lf 122610245001371) (lf 3162371)) (node (lf 126455515512999) (lf 106115557171361) (lf 7181459523) (lf 3309887))) (node (node (node (lf 630829) (lf 105563317338136) (lf 630829) (lf 630829)) (lf 11879702699) (lf 129207314784459) (lf 139104127639757)) (node (node (lf 828750302635278472) (lf 117661166649416) (lf 828750302635278472) (lf 828750302635278472)) (lf 9002857884217955877012) (lf 6107586627) (lf 203416228479026)) (node (lf 12953329821) (lf 139101174472891) (lf 16980353243) (lf 3244301)) (node (lf 101716168335497) (lf 13624713411) (lf 1612349146651181126) (lf 3211601))) (node (node (node (lf 5570256915) (lf 119858042454056) (lf 5570256915) (lf 5570256915)) (lf 11215908654132681343016) (lf 14027432139) (lf 69826572574767)) (node (node (lf 120409073868947) (lf 128657491050586) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 6376054855) (lf 136905574121656)) (node (lf 15235080355) (lf 9298023808193998979228) (lf 14967070927) (lf 3227941)) (node (lf 1400875) (lf 13691822274) (lf 136904835915977) (lf 3359079))) (node (node (node (lf 3557007381) (lf 136351522422836) (lf 3557007381) (lf 3557007381)) (lf 1080969475564880040) (lf 5302214727) (lf 140203773485287)) (node (node (lf 12684894365) (lf 139654083887216) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051482) (lf 991305) (lf 139104060407996)) (node (lf 810742502202319010) (lf 864796144299262110) (lf 14967087265) (lf 3326257)) (node (lf 837765199746654370) (lf 127008023044291) (lf 13355938164705535475786) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 1044949476249731208) (lf 68726792478765)) (node (node (lf 88520954929301) (lf 136351925076026) (lf 88520954929301) (lf 88520954929301)) (lf 11363446580124630417428) (lf 14027432137) (lf 132507192074417)) (node (lf 12819095703) (lf 68723570860061) (lf 999920078253801626) (lf 3227907)) (node (lf 31338833174565) (lf 869299194305118384) (lf 15504007331) (lf 3440961))) (node (node (node (lf 1679533) (lf 126454038577176) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 129207314768067) (lf 1135039063399416012)) (node (node (lf 50031738740763) (lf 131954818023496) (lf 50031738740763) (lf 50031738740763)) (lf 35737953542169) (lf 14698569923) (lf 1859795)) (node (lf 2617548835) (lf 139100906021037) (lf 16980353229) (lf 3162383)) (node (lf 101716168319113) (lf 15235342531) (lf 131407277777095) (lf 3359067))) (node (node (node (lf 12013707411) (lf 136350717116456) (lf 12013707411) (lf 12013707411)) (lf 106114751783085) (lf 14027432133) (lf 69826438324271)) (node (node (lf 1946378261) (lf 139652607492186) (lf 1946378261) (lf 1946378261)) (lf 136902151184553) (lf 122609976533143) (lf 2072701)) (node (lf 29139809902627) (lf 69823350956079) (lf 17114587351) (lf 3227943)) (node (lf 10994520702001000833058) (lf 56630687883331) (lf 136905372803241) (lf 3359083))) (node (node (node (lf 99516339658901) (lf 1572928) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 14027448519) (lf 140203773485231)) (node (lf 14832607389) (lf 103916399583387) (lf 1794139) (lf 210015244632158)) (node (lf 98967590600869) (lf 1144019321196232862) (lf 122060556337312) (lf 3375413)) (node (lf 7315234859) (lf 1035945575865442498) (lf 131407546245291) (lf 3506547)))) (node (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 58829979607107) (lf 68727060930637)) (node (node (lf 101715094462601) (lf 117660629778496) (lf 101715094462601) (lf 101715094462601)) (lf 103916265447589) (lf 1080978823360118984) (lf 1085498367919587504)) (node (lf 1318945) (lf 68723839311917) (lf 6241869901) (lf 3416479)) (node (lf 10920724715757726105608) (lf 869298094524989600) (lf 7315677221) (lf 3211591))) (node (node (node (lf 1433759) (lf 138548666662936) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 5167996997) (lf 1135039063399170220)) (node (node (lf 102815008792731) (lf 119861129461846) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119897) (lf 6241804357) (lf 16980582645)) (node (lf 3422871587) (lf 139101174472885) (lf 69825364451415) (lf 3293455)) (node (lf 128105521225897) (lf 1613893) (lf 1071984270166999238) (lf 3318163))) (node (node (node (lf 14161207443) (lf 102266661453876) (lf 14161207443) (lf 14161207443)) (lf 132504104607919) (lf 15906480325) (lf 140203907735787)) (node (node (lf 4093878293) (lf 138553901154406) (lf 4093878293) (lf 4093878293)) (lf 1116998273120764072) (lf 122060220711062) (lf 1711436585126035516)) (node (lf 3020234789) (lf 11732417495893935505438) (lf 140202699612375) (lf 3522857)) (node (lf 129204361732267) (lf 113812943986883) (lf 1117024664621465768) (lf 3178861))) (node (node (node (lf 1237015) (lf 1884262) (lf 1237015) (lf 1237015)) (lf 11289668610479358230546) (lf 14966972619) (lf 9372026984762366017710)) (node (lf 6375612447) (lf 855787295844221098) (lf 52232909905947) (lf 1720444884026638398)) (node (lf 56628003266595) (lf 11806208975238779502624) (lf 14765654176) (lf 3506485)) (node (lf 4094009381) (lf 5436416069) (lf 1071986469458690218) (lf 3408249)))) (node (node (node (node (lf 13423018121) (lf 92369177608216) (lf 13423018121) (lf 13423018121)) (lf 7449468971) (lf 120410416455883) (lf 110016824881924623630434348)) (node (node (lf 6789122479188201341064) (lf 131954281152576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 6936804533563976614036) (lf 680003) (lf 1085497268139327664)) (node (lf 10805829785) (lf 95507501207548606221221916) (lf 68725718605853) (lf 3383707)) (node (lf 128104447402149) (lf 5570617411) (lf 195719646969892) (lf 3195211))) (node (node (node (lf 1204243) (lf 102265856147496) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 7315529805) (lf 69826572574823)) (node (node (lf 120409073885339) (lf 136353804124246) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 761877) (lf 2039929)) (node (lf 12013838499) (lf 139100905971869) (lf 69825364418591) (lf 3195163)) (node (lf 8560081976655523119240) (lf 630853) (lf 1071983720075411622) (lf 3391845))) (node (node (node (lf 1220629) (lf 119858847760436) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 5436465227) (lf 132507192058063)) (node (node (lf 10537361557) (lf 138554169589866) (lf 10537361557) (lf 10537361557)) (lf 34638710399019) (lf 712729) (lf 139104127525053)) (node (lf 95119098552483) (lf 140200686117039) (lf 140202699579599) (lf 3326251)) (node (lf 102816082649251) (lf 127007486189767) (lf 1925227) (lf 3408241))) (node (node (node (lf 118208171548823) (lf 2064508) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 16040845519) (lf 9372022478413690945710)) (node (lf 6375858207) (lf 855786745484361882) (lf 122610379350219) (lf 17114710206)) (node (lf 127004935774371) (lf 106115691421857) (lf 811075) (lf 3440955)) (node (lf 11611234469) (lf 114912455614601) (lf 1941613) (lf 3506553))))) (node (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (lf 15906250925) (lf 936859236700815496) (lf 7315742797)) (node (node (lf 117658348609682) (lf 126456320278586) (lf 117658348609682) (lf 117658348609682)) (lf 29140480991253) (lf 14027448525) (lf 1657386792527724592)) (node (lf 10671579287) (lf 33539064504349) (lf 120410684874907) (lf 3187075)) (node (lf 126455515504802) (lf 106115557105825) (lf 7181459491) (lf 3350935))) (node (node (node (lf 147339658756124) (lf 109961363914776) (lf 147339658756124) (lf 147339658756124)) (lf 11879702695) (lf 120410416439491) (lf 139104127639725)) (node (node (lf 828750302635262088) (lf 119860189937736) (lf 828750302635262088) (lf 828750302635262088)) (lf 9002857885867424645268) (lf 14698602707) (lf 2007267)) (node (lf 12953329817) (lf 103916399665325) (lf 14832853149) (lf 3260685)) (node (lf 128104447402121) (lf 15235326147) (lf 1612349146651181094) (lf 3342673))) (node (node (node (lf 82814444134824463330082835) (lf 126455112319016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11216124826914795126824) (lf 13758980293) (lf 69826438324327)) (node (node (lf 837756402579759250) (lf 131956025983066) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 52232641470535) (lf 16712106168)) (node (lf 15235113123) (lf 1564735) (lf 17114587355) (lf 3309861)) (node (lf 58827831877675) (lf 13691846853) (lf 136904835915945) (lf 3408231))) (node (node (node (lf 86321931657363) (lf 138550545711156) (lf 86321931657363) (lf 86321931657363)) (lf 1080969475564863656) (lf 6375989319) (lf 131407411994831)) (node (node (lf 14832378013) (lf 138555109113976) (lf 14832378013) (lf 14832378013)) (lf 11584825526706189451290) (lf 598041) (lf 1139544861982818492)) (node (lf 94569275629730) (lf 1144019871287689390) (lf 14966988961) (lf 3162419)) (node (lf 1053937981860438178) (lf 127008023109831) (lf 13355938164705535475754) (lf 3391859)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (lf 8707709976289488486564) (lf 1663051) (lf 8389533805)) (node (node (lf 101715094462613) (lf 138550948364346) (lf 101715094462613) (lf 101715094462613)) (lf 11363464594523139899412) (lf 132505178579145) (lf 132507057856721)) (node (lf 14966579351) (lf 35738221977645) (lf 990912328639266970) (lf 3260675)) (node (lf 26940786663433) (lf 869299194305118368) (lf 15772442819) (lf 3522881))) (node (node (node (lf 13691617436) (lf 128653061865496) (lf 13691617436) (lf 13691617436)) (lf 12819226795) (lf 981897982156300482) (lf 1135039063399415980)) (node (node (lf 50031738707987) (lf 136352864600136) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023605) (lf 14698569875) (lf 1859763)) (node (lf 2885984291) (lf 139100906021021) (lf 16980353181) (lf 3211535)) (node (lf 128105521160357) (lf 14161633475) (lf 131407277777063) (lf 3391835))) (node (node (node (lf 14161191059) (lf 138549740404776) (lf 14161191059) (lf 14161191059)) (lf 132503030849709) (lf 14832771277) (lf 69826438291535)) (node (node (lf 4093878299) (lf 128658296356966) (lf 4093878299) (lf 4093878299)) (lf 136902151184537) (lf 122060220809414) (lf 208915598770268)) (node (lf 2751766563) (lf 69823350956063) (lf 14967038111) (lf 3309863)) (node (lf 10994736874783114616866) (lf 56630687948871) (lf 132506789159081) (lf 3391851))) (node (node (node (lf 85772108734610) (lf 1638472) (lf 85772108734610) (lf 85772108734610)) (lf 3557187603) (lf 14966989007) (lf 140203773452495)) (node (lf 8117414157133615939732) (lf 105015911276699) (lf 52233044189259) (lf 210015244632126)) (node (lf 1368103) (lf 1581121) (lf 14899970208) (lf 3391797)) (node (lf 3288703013) (lf 1646665) (lf 130307900137643) (lf 3539315)))) (node (node (node (node (lf 145140366901257) (lf 3441023) (lf 145140366901257) (lf 145140366901257)) (lf 7449485359) (lf 12175256455500821782594) (lf 68727060930605)) (node (node (lf 88520954912905) (lf 119859653066816) (lf 88520954912905) (lf 88520954912905)) (lf 103915996881045) (lf 1728595) (lf 8892402629997261095088)) (node (lf 35736342732825) (lf 68723839311901) (lf 8389369947) (lf 3449251)) (node (lf 10920724719606218129416) (lf 4765294659) (lf 6644342821) (lf 3227975))) (node (node (node (lf 1695903) (lf 139648178307096) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 7315497035) (lf 1957999)) (node (node (lf 120407194837147) (lf 126458199326806) (lf 120407194837147) (lf 120407194837147)) (lf 35737953443865) (lf 6241804309) (lf 16712114357)) (node (lf 6644129827) (lf 139101174472877) (lf 69825364451407) (lf 3326223)) (node (lf 128104984289417) (lf 565315) (lf 1071984270166999206) (lf 3342687))) (node (node (node (lf 12013756563) (lf 105565196386356) (lf 12013756563) (lf 12013756563)) (lf 106114751766697) (lf 15906611405) (lf 132507192090831)) (node (node (lf 6241361941) (lf 139653412798566) (lf 6241361941) (lf 6241361941)) (lf 1116994424494424216) (lf 999917328870719638) (lf 1711436585126035516)) (node (lf 3557105701) (lf 106115691405487) (lf 122610245099679) (lf 3162411)) (node (lf 102815948431523) (lf 118210990497987) (lf 1080992019110232232) (lf 3309933))) (node (node (node (lf 47830433718291) (lf 1917034) (lf 47830433718291) (lf 47830433718291)) (lf 12550840499) (lf 16040714443) (lf 8855513644349823500462)) (node (lf 4228112411) (lf 855787295844221082) (lf 12765570287955625001034) (lf 1720444884026638398)) (node (lf 1324083581899038754) (lf 11806208975238511067168) (lf 1859683) (lf 3522869)) (node (lf 7315234853) (lf 128106595147973) (lf 1071986469458493610) (lf 3424633)))) (node (node (node (node (lf 13423149193) (lf 98966247473176) (lf 13423149193) (lf 13423149193)) (lf 4228243495) (lf 129206509478091) (lf 139104396091627)) (node (node (lf 720660063086346376) (lf 136352327729216) (lf 720660063086346376) (lf 720660063086346376)) (lf 9002857885867424759972) (lf 679955) (lf 811091)) (node (lf 12953329823) (lf 106115557187765) (lf 8389369933) (lf 3211529)) (node (lf 101716705222823) (lf 6644392003) (lf 1603340847549022244) (lf 3293515))) (node (node (node (lf 1812111379) (lf 105564391079976) (lf 1812111379) (lf 1812111379)) (lf 35737416605737) (lf 6241755205) (lf 62129856897103)) (node (node (lf 102815008776339) (lf 138552827412566) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703145) (lf 565269) (lf 25233924152)) (node (lf 15235063971) (lf 7084401006900703232156) (lf 12913148743045081579550) (lf 3277083)) (node (lf 8560118005452542083208) (lf 112713432342723) (lf 136905372803303) (lf 3424613))) (node (node (node (lf 29138736029715) (lf 126455917625396) (lf 29138736029715) (lf 29138736029715)) (lf 864788446912544936) (lf 5436465223) (lf 132507192058031)) (node (node (lf 12684861595) (lf 139653681234026) (lf 12684861595) (lf 12684861595)) (lf 34638710399003) (lf 8120885321) (lf 139104597410012)) (node (lf 99517145063587) (lf 140200686117023) (lf 140202699579551) (lf 3178801)) (node (lf 129204361715875) (lf 127008023060679) (lf 61030211084331) (lf 3441009))) (node (node (node (lf 118208171532435) (lf 2080894) (lf 118208171532435) (lf 118208171532435)) (lf 12550824083) (lf 8781650092566125297862) (lf 1974385)) (node (lf 10805829787) (lf 1548349) (lf 122610379350171) (lf 17114579134)) (node (lf 127005338443943) (lf 106115691389105) (lf 811043) (lf 3522875)) (node (lf 12684992683) (lf 128107132035269) (lf 7584194667) (lf 3539321))))) (node (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (lf 12684992677) (lf 1044945627757707400) (lf 7315742765)) (node (node (lf 1253401) (lf 128655343566906) (lf 1253401) (lf 1253401)) (lf 11363464596172608782372) (lf 14027448521) (lf 132507192107241)) (node (lf 12819095707) (lf 68723570860085) (lf 999920078253867210) (lf 3195139)) (node (lf 1384489) (lf 106115288670369) (lf 15772475619) (lf 3375425))) (node (node (node (lf 1417373) (lf 117657945423896) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 129206509461699) (lf 139104396091597)) (node (node (lf 1269787) (lf 126457259802696) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 14430134467) (lf 2007251)) (node (lf 864779649745649816) (lf 103916399665309) (lf 139103053766861) (lf 3293453)) (node (lf 97318121808009) (lf 13624729795) (lf 1612345298024710182) (lf 3391829))) (node (node (node (lf 10134659219) (lf 128654135607336) (lf 10134659219) (lf 10134659219)) (lf 11216124835161333678124) (lf 14832738507) (lf 61030076833871)) (node (node (lf 981871590655615122) (lf 136354072559706) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 122609976631495) (lf 136905574121656)) (node (lf 8338730055520019054755) (lf 35738356244511) (lf 14967070879) (lf 3326245)) (node (lf 58827831894059) (lf 1630279) (lf 128108608430249) (lf 3424615))) (node (node (node (lf 99516071190675) (lf 139650057355316) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 7449862223) (lf 131407411994799)) (node (node (lf 12684861589) (lf 139654620758136) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 991257) (lf 2089087)) (node (lf 98967322140834) (lf 1144019871287689374) (lf 14832771233) (lf 3195187)) (node (lf 1417261) (lf 963883583378350274) (lf 13355938164155175485482) (lf 3424627)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 58829979623499) (lf 7584194637)) (node (node (lf 88520954929289) (lf 139650460008506) (lf 88520954929289) (lf 88520954929289)) (lf 11363464596172608667668) (lf 16174948557) (lf 132506789224625)) (node (lf 14966841503) (lf 35738221977629) (lf 999919527894007962) (lf 3293443)) (node (lf 31339370061861) (lf 869299194305052832) (lf 15772442787) (lf 3547567))) (node (node (node (lf 385055) (lf 131951596797976) (lf 385055) (lf 385055)) (lf 16040452267) (lf 1053955576194228418) (lf 1080994218401956012)) (node (node (lf 10404224882845128286226) (lf 138551887888456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638497305) (lf 680005) (lf 1728691)) (node (lf 3422855203) (lf 106115557138605) (lf 1135028616763637916) (lf 3244303)) (node (lf 128104447385737) (lf 15235375299) (lf 128108608413863) (lf 3440987))) (node (node (node (lf 10403111059) (lf 139649252048936) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 15906513101) (lf 69826438291503)) (node (node (lf 4093911069) (lf 131956831289446) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 122060220809366) (lf 208915598770236)) (node (lf 3557072931) (lf 69823216705583) (lf 17114587343) (lf 3326247)) (node (lf 96218878664867) (lf 12027664488512367419458) (lf 136904835670185) (lf 3441003))) (node (node (node (lf 98966516703378) (lf 1753174) (lf 98966516703378) (lf 98966516703378)) (lf 3959840803) (lf 16040730831) (lf 140203773452463)) (node (lf 1302559) (lf 105015911211163) (lf 51133398278171) (lf 210015244501054)) (node (lf 56627600613411) (lf 11806208975238779568176) (lf 122060556337312) (lf 3424565)) (node (lf 4094042157) (lf 44535120453701) (lf 129207851638955) (lf 3252619)))) (node (node (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (lf 3154468903) (lf 12175328513094859710530) (lf 8389501005)) (node (node (lf 101715094446217) (lf 126456722931776) (lf 101715094446217) (lf 101715094446217)) (lf 134702859460773) (lf 712787) (lf 1085498367919390896)) (node (lf 1297054836638056472) (lf 68723570810925) (lf 6241869853) (lf 3482023)) (node (lf 97318121824421) (lf 5033730115) (lf 195720318304324) (lf 3342663))) (node (node (node (lf 1695919) (lf 98967321215016) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 5436448837) (lf 62129856929895)) (node (node (lf 102814874558611) (lf 128657222615126) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023593) (lf 5570600981) (lf 16980549813)) (node (lf 11208532131) (lf 139101174472861) (lf 69825364451359) (lf 3490067)) (node (lf 6789194545579406164104) (lf 5167980613) (lf 1044962122311188646) (lf 3514795))) (node (node (node (lf 14161240211) (lf 109963242962996) (lf 14161240211) (lf 14161240211)) (lf 132503030833321) (lf 8707854109071898132676) (lf 132507192090799)) (node (node (lf 6241624093) (lf 131957099724906) (lf 6241624093) (lf 6241624093)) (lf 1116998273120665752) (lf 712777) (lf 139104664527069)) (node (lf 3557138469) (lf 106115691405471) (lf 140202699612367) (lf 3195179)) (node (lf 129204227498147) (lf 127007083520195) (lf 1117020816129196200) (lf 3285391))) (node (node (node (lf 87421443301523) (lf 1966192) (lf 87421443301523) (lf 87421443301523)) (lf 12148170915) (lf 14966972615) (lf 9372026984762365821102)) (node (lf 6375596059) (lf 855787295844155546) (lf 12765570287955625000986) (lf 140203773386943)) (node (lf 1324114368627269666) (lf 11806208974138999439392) (lf 843875) (lf 3359035)) (node (lf 7315365933) (lf 110514274869385) (lf 1062978719843958954) (lf 3449251)))) (node (node (node (node (lf 368669) (lf 1245208) (lf 368669) (lf 368669)) (lf 7449468967) (lf 120410282221763) (lf 132507057873101)) (node (node (lf 828750302635278484) (lf 138551351017536) (lf 828750302635278484) (lf 828750302635278484)) (lf 9002857885867424759956) (lf 6107619411) (lf 811059)) (node (lf 106113677893785) (lf 106115557187757) (lf 8389369885) (lf 3178765)) (node (lf 97318121824393) (lf 97322144410151951708749891) (lf 195720318058532) (lf 3342667))) (node (node (node (lf 3422724115) (lf 109962437656616) (lf 3422724115) (lf 3422724115)) (lf 62126769446957) (lf 7315497029) (lf 62129856897071)) (node (node (lf 120407194820755) (lf 139652339056726) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703129) (lf 1531274456344330260) (lf 136905641238713)) (node (lf 11476983971) (lf 9298023808194401632412) (lf 12913288357382309134366) (lf 3277089)) (node (lf 8560118009301034123400) (lf 112163609419970) (lf 132506789404873) (lf 3457381))) (node (node (node (lf 3556941843) (lf 128654940913716) (lf 3556941843) (lf 3556941843)) (lf 1080961229026328744) (lf 6376005711) (lf 140203907735759)) (node (node (lf 14832345243) (lf 136355548954736) (lf 14832345243) (lf 14832345243)) (lf 34638576115755) (lf 5839069209) (lf 139104597409980)) (node (lf 99517413499043) (lf 140200551866543) (lf 9371950412022486253726) (lf 3211569)) (node (lf 129205167055019) (lf 118211393151171) (lf 59930565173291) (lf 3457393))) (node (node (node (lf 86871620378770) (lf 105565599039546) (lf 86871620378770) (lf 86871620378770)) (lf 1482805) (lf 1712209) (lf 1657386792662171728)) (node (lf 10805829783) (lf 35738222026805) (lf 121510733439131) (lf 140203706269886)) (node (lf 127005338427555) (lf 106115691389089) (lf 7181492323) (lf 3277117)) (node (lf 15906218155) (lf 128106595131529) (lf 68727060930667) (lf 3187075))))) (node (node (node (node (node (lf 141841429446674) (lf 3441021) (lf 141841429446674) (lf 141841429446674)) (lf 15906218149) (lf 1044949476249747592) (lf 68726792478797)) (node (node (lf 84626873552489231146975240) (lf 131953878499386) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464596172608782356) (lf 16174948559) (lf 132507192074449)) (node (lf 14966579355) (lf 68723570860077) (lf 999920078253867162) (lf 3219847)) (node (lf 26940786663461) (lf 7121298999747529801888) (lf 15504007363) (lf 3408193))) (node (node (node (lf 1679517) (lf 119856968712216) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 129207314800843) (lf 139104396091565)) (node (node (lf 50031738724379) (lf 128656283091016) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542185) (lf 14430134419) (lf 2007219)) (node (lf 1335331) (lf 139100906021045) (lf 139103053766813) (lf 3326221)) (node (lf 128104984289445) (lf 14161600707) (lf 128108608643271) (lf 3424597))) (node (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (lf 97318524526761) (lf 15906480331) (lf 69826438324303)) (node (node (lf 1286173) (lf 138553095848026) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 122609976631447) (lf 16712007864)) (node (lf 1351717) (lf 69823350956091) (lf 14967038159) (lf 3211559)) (node (lf 58827831861283) (lf 56630687899719) (lf 136905372803273) (lf 3457383))) (node (node (node (lf 99516339626131) (lf 1523770) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 14027448523) (lf 140203773485263)) (node (node (lf 14832345237) (lf 139654889193596) (lf 14832345237) (lf 14832345237)) (lf 103916399648923) (lf 8120770585) (lf 69826438225983)) (node (lf 98967590576290) (lf 1144019871287591070) (lf 14899970256) (lf 3277107)) (node (lf 3020251173) (lf 1035941177416278210) (lf 131407546245323) (lf 3473779)))) (node (node (node (node (lf 13020446866) (lf 3383707) (lf 13020446866) (lf 13020446866)) (lf 3288719399) (lf 58829979639883) (lf 7584194605)) (node (node (lf 101715631349911) (lf 109964048269376) (lf 101715631349911) (lf 101715631349911)) (lf 99517816152213) (lf 16174948553) (lf 1085498367919587536)) (node (lf 8191210140627843104918) (lf 68723839311925) (lf 1810525) (lf 3350935)) (node (lf 10920724719606218145828) (lf 869299194036617376) (lf 1053968771877191842) (lf 3391811))) (node (node (node (lf 148439304618014) (lf 136349643374616) (lf 148439304618014) (lf 148439304618014)) (lf 12819226791) (lf 1053962173398221003) (lf 1135037413930401964)) (node (node (lf 10404368998033204142098) (lf 139651399532616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 679957) (lf 134155586912434)) (node (lf 2886000675) (lf 106115557138589) (lf 1826911) (lf 3260687)) (node (lf 101716705222793) (lf 8338874188302428700867) (lf 131407143297191) (lf 3277151))) (node (node (node (lf 12013723795) (lf 1474612) (lf 12013723795) (lf 12013723795)) (lf 132503030849705) (lf 14832738501) (lf 132507192090855)) (node (node (lf 6241394717) (lf 136354877866086) (lf 6241394717) (lf 6241394717)) (lf 864792845361676440) (lf 118211594469526) (lf 208915598639164)) (node (lf 29140078370853) (lf 69823216705567) (lf 17114587295) (lf 3457321)) (node (lf 102816082665643) (lf 12027736550504854519879) (lf 1117024664621465800) (lf 3457387))) (node (node (node (lf 98966516727957) (lf 1785946) (lf 98966516727957) (lf 98966516727957)) (lf 3959840787) (lf 13893198023) (lf 9372026984762366017742)) (node (lf 4228128799) (lf 102816351084699) (lf 52232909905995) (lf 1720444884026638398)) (node (lf 56628003282983) (lf 11806208975238779568160) (lf 14899871904) (lf 3473717)) (node (lf 7315267629) (lf 5436416071) (lf 1071986469458690250) (lf 3375481)))) (node (node (node (node (lf 11275534473) (lf 3539327) (lf 11275534473) (lf 11275534473)) (lf 4228243499) (lf 12175328519692063703115) (lf 8389500973)) (node (node (lf 101715631349897) (lf 128655746220096) (lf 101715631349897) (lf 101715631349897)) (lf 134702322458773) (lf 745555) (lf 1085498367650955440)) (node (lf 106113677910169) (lf 68723570810909) (lf 68725718605901) (lf 3547567)) (node (lf 92919941079177) (lf 5033746499) (lf 195720318304292) (lf 3162443))) (node (node (node (lf 13825851550) (lf 1376296) (lf 13825851550) (lf 13825851550)) (lf 1450033) (lf 6241787981) (lf 69826572574827)) (node (node (lf 120407060603027) (lf 131955757547606) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023577) (lf 761925) (lf 138555110105268)) (node (lf 11476967587) (lf 139100905971885) (lf 69825364418639) (lf 3490073)) (node (lf 8560118009301034123428) (lf 598085) (lf 1071984270166769830) (lf 3375461))) (node (node (node (lf 7748434236364146507923) (lf 117659824472116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607917) (lf 1695823) (lf 140203907735783)) (node (node (lf 10805813403) (lf 136355146301546) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 991319) (lf 139104664395965)) (node (lf 10773132750418941878306) (lf 140200686117051) (lf 140202699612319) (lf 3309867)) (node (lf 129205167038635) (lf 118211393167559) (lf 1117024664621220008) (lf 3375473))) (node (node (node (lf 118207768879251) (lf 2031736) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 16040714439) (lf 9372026984762097385646)) (node (lf 6375596055) (lf 846779546229620890) (lf 12765561280206010400794) (lf 17114710238)) (node (lf 96218610196643) (lf 106115691421881) (lf 876643) (lf 3391803)) (node (lf 11879686315) (lf 128107132035271) (lf 1071985919098699946) (lf 3473785)))) (node (node (node (node (lf 630813) (lf 102264782405656) (lf 630813) (lf 630813)) (lf 7449600047) (lf 129206375243971) (lf 132507057873069)) (node (node (lf 828746454143238280) (lf 139650862661696) (lf 828746454143238280) (lf 828746454143238280)) (lf 9002839869819446395028) (lf 5839151123) (lf 679987)) (node (lf 10805813401) (lf 106115557187741) (lf 14832853197) (lf 3195149)) (node (lf 128104984289447) (lf 13356277955) (lf 1892455) (lf 3178833))) (node (node (node (lf 3422773267) (lf 117659019165736) (lf 3422773267) (lf 3422773267)) (lf 62126769446953) (lf 7315628109) (lf 69826572574799)) (node (node (lf 120409073901723) (lf 126458467762266) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184565) (lf 1761367) (lf 16712106216)) (node (lf 12013854883) (lf 9298010295745849426076) (lf 14967070935) (lf 3178789)) (node (lf 8560118009301034107016) (lf 13423386818) (lf 132506789404841) (lf 3539301))) (node (node (node (lf 3556974613) (lf 131953475846196) (lf 3556974613) (lf 3556974613)) (lf 1080969475564880044) (lf 7449747535) (lf 140203907735727)) (node (node (lf 10805813397) (lf 138554572243056) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051498) (lf 8120885273) (lf 139104597278908)) (node (lf 99517413531813) (lf 140200551866527) (lf 14967087313) (lf 3309873)) (node (lf 129205167022243) (lf 127007486173379) (lf 61030076801067) (lf 3482023))) (node (node (node (lf 963857191877664914) (lf 109963645616186) (lf 963857191877664914) (lf 963857191877664914)) (lf 31339638579237) (lf 1513254010252525640) (lf 1657386792662171696)) (node (lf 12819112095) (lf 68723839311931) (lf 122610245066907) (lf 140203706269886)) (node (lf 95668787273890) (lf 106115691323553) (lf 6913024035) (lf 3277119)) (node (lf 11879686309) (lf 128107132035209) (lf 62129722712109) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa6c43482ab109d 0x136c43648e9854a 0xad441b48eb90d6 0x21a2477c86911db) (w 0x5e42da48f18556 0xe8c1d085ee91e7 0x1f8440787ee91eb 0x201a47bc6a10d76)) (q (w 0x23ee36588f98e26 0x1caa47ec72b005d 0x1c01787050ffe 0x240621183ae91ff) (w 0x240e35286a307a2 0x1b32482c3db0995 0x24263058907861e 0x242e31186210055))) (q (q (w 0x11fc39487fd0f3d 0x1ff438e490d805e 0x1c487c0230e02 0x17d2489c0611223) (w 0x1a48ac58b0852 0x1c0c02e87018e02 0x1c7e383871e922f 0x246e39589198046)) (q (w 0x17dc10484470055 0xcac485491d8be2 0x2486292802a923f 0x243e0038155121d) (w 0x1aba491c705000d 0x1c543de49258b0a 0x1fdc493c5950f7b 0x24ae06085069253)))) (q (q (q (w 0x24b61af855b0dfd 0x1fc23e3c7df0f8d 0x24c63dc892f900a 0xda499c65d0ded) (w 0x141a49ac35f06ba 0x1b6a49bc6ad05ce 0x1a9c1784939888e 0x24f6223850a9277)) (q (w 0x24fe22381fd0055 0xda4a0c5770bc9 0x203c3e449438466 0x17844a3c801128b) (w 0x25262bb8601120e 0x252e2bb86010bc1 0x16d24a6c6b30d5d 0x178a4a7c1790b86))) (q (q (w 0x17da4a8c5770bf6 0x11dc4a1495383be 0x1c142bc800692ab 0x111449c49578e0e) (w 0x256624b86a09273 0x16624adc5750b2d 0x203c3e0495d876e 0x99c182828492bf)) (q (w 0x1ad419886dc92c3 0x24be497876a92c7 0x16d23c9c7ed0f25 0x152c2b7496587b6) (w 0x25a615f86c092cf 0x1dd24b5c7f51025 0x1fb43a447758e32 0x25b62a884d28e93))))) (q (q (q (q (w 0x25be3f987f50fb5 0x20324b8c95f0fdd 0x25d63f78973901e 0x1ef43b749778dd6) (w 0x1acc16186c492f3 0x1e9640287a492f7 0x1fc4402876b0511 0x25fe199802a92fb)) (q (w 0x1dca4c0c65f006d 0x9641c847738e2e 0x26162a484cc9307 0x1f0a4c3c48f0add) (w 0x152c26649898e22 0x263640288029317 0x1b062e182c90d81 0x1a843b4880f0fc1))) (q (q (w 0x1c5638a874e931f 0x19fa3a7c2ff0d9d 0x264640687190fae 0x1bb24c9c259071d) (w 0x1ba24cac719101a 0x26543b449978c7e 0x2666305895a932b 0x1cac39cc7ff0e71)) (q (w 0x1baa395c02f015e 0x13324cdc6ed08ca 0x1fcc35d499d8d4a 0x1fbc35d499f8e26) (w 0x268e40687191343 0x1afa4d2c7130fe5 0xf6c26849a78d4a 0x26ae2e386be9353)))) (q (q (q (w 0x1baa4d6c6390dd5 0x18e44bb496b92d6 0x1ed439b49af8d76 0x26c6313802a8e6f) (w 0x13324d9c8050f71 0x268c37449b58a7e 0x26de402876a9347 0x1b0a4bec97d0d75)) (q (w 0x1ba24dcc6b3057e 0x26dc3c3445f88be 0x26f635986c29377 0x1afa4dfc3c50b41) (w 0x8bc01b49c18b76 0x27161ed85b09387 0x15644e3c66b0ded 0x15d431c85a29393))) (q (q (w 0x27362ba85a49397 0x18e44e7c5750b41 0x274e47c876c93a3 0x1bea4d8c6251361) (w 0x25cc3db49d58a92 0x276632586e893af 0x1b7a3a8c7170ea1 0x1f044e649db8662)) (q (w 0xbe24e6c9a10e32 0x182c36549dd8182 0x26d625189b493bf 0x1cca4f0c30505c1) (w 0x1ecc399c02f0e1e 0x9cc18d829a8f67 0x279615d898293c7 0x1b3222fc45d08bd)))))) (q (q (q (q (q (w 0x27a617f89e78c16 0x15f44f5c3c70b41 0x120e241845493db 0xd4439787d50efd) (w 0xb144de477f805e 0x27be4af87b6937b 0x27c616286b30d89 0x1bda4f9c8070d95)) (q (w 0x25cc40049f58ca2 0x1bca4fcc6cb13ef 0x1edc31c8719101a 0x27f63f886ba93f7) (w 0x268a3b5c76b0e22 0x19642d849ff8c66 0x151c1eb84d09403 0x28160bb81ba9407))) (q (q (w 0x281e34c82270d1d 0x16c24c1c1231305 0xcc414e4a0987b2 0x283609180a09417) (w 0x13bc3504a0f858e 0x1c643e487e10bc2 0x248629389208f93 0x284607e81090719)) (q (w 0x1b6c36e83331241 0x285619a86de9427 0x189c31289210056 0x196c34b4a179426) (w 0x286e22783c09433 0x16c42da865b02fd 0x287e00683e1143b 0x114c015852b0c5d)))) (q (q (q (w 0x28061f18a009443 0x1bdc37d835b12a9 0x484295856a9447 0x289e0be85b2944b) (w 0xcd44bf4a298cb6 0x13e027807c92ff 0xe84515c4430781 0x1e5e3fe8796945b)) (q (w 0x2442377c3470ddd 0x29c0558411081a 0x70c0e384f509e6 0x165447d87ba838f) (w 0x28be02f8286881b 0x1b2a518c30f0d9d 0x1c0c3804a338c02 0x1652381c26b0e03))) (q (q (w 0x23ec3f94a35876e 0x1c7638e80228fe7 0xaac13382fd0509 0x104c387879c91f7) (w 0x246c017470f8eb2 0x1c1c1d989228eb3 0x1c163ff87048e0f 0x15dc3cec5fb0b29)) (q (w 0x248e30086cc9237 0x15dc30183b90b29 0x28e631985a2946f 0x1eea51dc6430b45) (w 0x28f636888f991f2 0x248a51fc1870cfd 0x1eec2cb4a4191f2 0x1682521c8070e26))))) (q (q (q (q (w 0x291e1e38a458c86 0x1e2a524c7b70b2d 0x163c35747178e2e 0x292e216850c8f17) (w 0x165a526c5770b2d 0x1ee63f887110f72 0x1bda527c5210dbd 0x12ac0614a518c66)) (q (w 0x295631b86e894a7 0x163a52bc23f0cfd 0x1a822c7c0090016 0xb823f0c7190fc2) (w 0x16142f74a5985fa 0xa2425d859894b7 0xa144bc895c94bb 0x1fd43e24a5f82a6))) (q (q (w 0x1f8a531c81314c3 0x17c14449899312 0x299e2fc859494cb 0x1c4c534c8130dd1) (w 0x54c4ad47138f8a 0x163e2c786ae94d7 0x16824a9c58d12a5 0xa12536c6350afa)) (q (w 0x267c4034a6f82a6 0x1aea538c6cf133f 0x27dc3744a738fe6 0x29de4fb86ce94eb) (w 0x17ba53cc27305e5 0x203c3eb4a7b8cee 0x1fca406c80d14fb 0x1b2a3f9c6bb0c16)))) (q (q (q (w 0x1b2a388c7111006 0x1c663e087191002 0x1b3a401c2ab0d75 0x201c3674a7f860a) (w 0x2a0e30585949503 0x292a542c9470bc5 0xba543c00b0182 0x17ec526472d8e5a)) (q (w 0x2a2e1e389ce9513 0x1f72546c3470dd5 0x5e42d947dd8fbe 0x274453186ec951f) (w 0x2a4632b86f694c7 0x17c2549c2c7070d 0x182c51a4a958c66 0x14c0614a358aea))) (q (q (w 0x17b62f682f8952f 0x292e005804d1495 0x1c66305871913a1 0x1eea54cc3610dfd) (w 0x1c443ec47bb8fea 0x198437b47118cfa 0x1e9e3fa87a69537 0xc1454ec8070da1)) (q (w 0x2a860a3895a953f 0x1a0a551c2670509 0x27bc2ca4aa5847a 0xe8421649ef8b42) (w 0x2aa64bc8284954f 0x1ca2493c9270fcd 0x26242d047298ffa 0x262613383c70d42))))))) (q (q (q (q (q (q (w 0x2aae2ba85771195 0x141c28483ab0859 0x54c5548a6a8757 0x2ab62ad86fa9553) (w 0x2562557c037126a 0x219a493c3b7124e 0x152437b495984ce 0x93c32f86969563)) (q (w 0x2ad62ac89329567 0x2ade32f835d0df1 0x134255cc1090999 0xa943614abb87ce) (w 0x1f8e3f186a0957b 0x1afa55fc2650d5d 0xbfc44b4ac18d62 0x3940354ac3910a))) (q (q (w 0xcea562c29f0536 0xaa563c0270052 0x1f12564c5290a56 0xc41b147c592d6) (w 0x94316436386ca 0xd1c4344365804e 0x163a565c6eb12d7 0xa4315458f80aa)) (q (w 0x36c48e46298c52 0x1f62315c2f905e2 0x2b3633f86cd131a 0x1a5a567c5750b45) (w 0x17343634ad1891e 0x1f0653e87c095a7 0x100a53ec60b1599 0x545074ad588fa)))) (q (q (q (w 0x46c05f810e95af 0x2b561e28ad4821f 0x6d256cc4a30d5d 0x132a56dc23702d6) (w 0xbec1c44add87a6 0x2b86226840295bf 0xbc2571c27305e1 0x27dc3664ae583be)) (q (w 0x2ba600a80a095cf 0xbc2575c6b313c5 0x101a576c13f027a 0x4dc0b34aef878a) (w 0x11c06c806c95e3 0x2bd619086dc95e7 0x1d7257bc1dd05e1 0x1a38fc0230e3e))) (q (q (w 0x2be638d87058e0a 0x2b4612c85cb15a1 0x1b1a57dc5c30d8d 0x113434b4afd8b92) (w 0xb243634aff8d22 0x2c0e2fe86cc9603 0x1c9601187b10e49 0x78a582c0d3050d)) (q (w 0x1ca40174b0783fa 0x2c2635a86dc8e53 0xaa585c1d705e1 0xbca586c61d0c3e) (w 0x20143e54b0f820e 0x1db63fa876c8f97 0x2952588c5eb0a15 0x540514b1392e6))))) (q (q (q (q (w 0x2c5e2978568962b 0x1f3a58cc3db0801 0x128c26547cf8fbe 0x161433185ee8fbf) (w 0x1ac457a4b1b884e 0xfb61f6867c95eb 0x2c7623c846b0d2d 0x2bf258fc11d0721)) (q (w 0x20343754afd8592 0x2c8e09185709643 0xd02592c4810805 0x7dc12f4b278052) (w 0x2a9e2218aa69653 0x2bc2575c2bf15d5 0x16244a74af183f2 0x28a62c48a28929f))) (q (q (w 0x276a595c2cd15d1 0xb3456949db8d6a 0x27b631a89ec965b 0x292a543c4ab150d) (w 0x14c2c74a4b8956 0x163e2ba89ee80a7 0x1a493c577124d 0x1c2c00347098e12)) (q (w 0x1e38680068e17 0x8a386c7230045 0x1c9c01147218e42 0x1c8e397802e8047) (w 0x10a017c731005d 0x1d8c13840438e6a 0x1cbe3b282708e4f 0xe72138c76704e1)))) (q (q (q (w 0x1f9c350439d8f1e 0x1cd63f286a08e63 0x1a823b1c7e90d41 0x1ed402146a18fd6) (w 0x1d963c6877a8087 0x1dda3b3c80f0f51 0x20143d54777900a 0xe76402839c8ef7)) (q (w 0x1cd23c6c8050fc5 0x1ff43a947358fea 0x1c9e3fe87268ea7 0x1e623aac7ff0ea9) (w 0x1ffc397478f8ffe 0x1d063f687408e5f 0x1c2a384c7ed0e11 0x1f54386470b8faa))) (q (q (w 0x1c8e3ea87228e1b 0x1a3ccc7b10f35 0x1ec401740078f62 0x1d363c1874c805f) (w 0x1d823a2c7830e89 0x1e0c01147618f06 0x1e0e1108b288047 0x256a3cdc587143d)) (q (w 0x7e40b047a982a2 0x17bc0fe85f682c3 0x99c1538a6e8f57 0xa7410281628f63) (w 0x54c4b047b5853e 0x58609b81608fab 0x1f8e2f787ab0c61 0x1b323f2c0270185)))))) (q (q (q (q (q (w 0x182c3ea87e793a6 0x1f5442747e9860a 0x20dc159881c8fd7 0x1fb62c385b08567) (w 0x1fa3fac10b0105 0x9d4357407f8216 0x180446a47fd8b1a 0x15dc2ca47ff8c16)) (q (w 0x203e3008594900b 0x201446d49d39556 0x287e08380c293df 0x21ca594c6350bc1) (w 0x236a597c87514aa 0x27be4f78b318c02 0x2cce433896b0dd9 0xfa251dc57d1475))) (q (q (w 0x16f42d84b3588ea 0x17dc3d581e0966f 0x2cee01a84711673 0x2cf60ef8b0d0be1) (w 0x51259fc17d0b71 0x21ca5a0c22d0462 0xae440e4b438c02 0x77c3154b45906e)) (q (w 0x11ac23a8406968f 0x2d2e0e885f29693 0x213a3d8c2fd0f61 0x1aec5a6c837055e) (w 0x2d4640989a5169f 0x2d4e41d82af10a5 0x2d4c15a82ab1069 0xd1c4ca87b096a7)))) (q (q (q (w 0x2d562ba88b2932b 0x1b6a5abc5750f19 0x24e41d78451089e 0x2d6e16586c296b3) (w 0x1b7c5aec3351215 0x99c3c64b5f8db6 0x220c330888496c3 0x1b725b1c5750aee)) (q (w 0x1afa5b2c90b12fe 0x2ac4884b678b82 0x2dae15786ba96d3 0x2db61a7834d0eb1) (w 0x165c47e86031231 0x2dc640886e896df 0x2dce11f82a706d9 0xb7a5bac717102d))) (q (q (w 0x71e3bc87ad038e 0xa125bbc23f0d01 0xdb20a7c301029e 0x2dcc46e4b79847e) (w 0x5b447f4b739092 0x12843c64b7b82de 0xd3c37644a18b02 0x2df65a986ba8b03)) (q (w 0x1c025bfc05f1031 0x27425c0c4990936 0x12d42cc4b83878a 0x2e1e1448b858d36) (w 0xabc0a7c267029d 0x2e2e11b86809713 0x2a9a5c6c64f0b61 0x242c36e447188e2))))) (q (q (q (q (w 0x14942938b64971f 0x8643954b6596be 0x2e460a9859c8e57 0x1dae0a9876b1545) (w 0x2dbe2bb864916dd 0x15dc5c9c6030bc5 0xb8c01d80ae972b 0x2e5e39c87550396)) (q (w 0xa1a5ccc1010719 0x99c1818b9b80c2 0x16340ea85f0973b 0x28562938a14973f) (w 0x22625d0c5771169 0x22525d1c8970c6e 0xedc2ce4ba58c72 0x2ea605282e0974f))) (q (q (w 0x8740c74bab85f6 0x294283421d8426 0x2ebe2bb88d6975b 0x29225d8c3db099d) (w 0x125445e4a498fc2 0x2ed63588b5a9767 0x1c125dbc13d03c1 0x255a5dcc4990936)) (q (w 0x9b438349578af6 0x1c1e4ab87e10b32 0x27125ddc3db0b71 0x18dc42f4bbd8b7a) (w 0x18e442d4bbf90ba 0xee43ac4bc190be 0x201c3b687d49787 0x1f1c3984bc594fe)))) (q (q (q (w 0x2f26030828a978f 0x1bb25e5c5dd0395 0x185c3664bcd93ee 0x1ea25e8c307179f) (w 0xd3447e4bd38c2e 0x7a416f4bd5869e 0xa225ebc3070d9a 0x1d540e54bd98292)) (q (w 0x2f7621f891897b7 0x1caa582c3031609 0xb8416f805d01ea 0x2c12395c267050e) (w 0x41c2854b0584ce 0x11bc2164bdf8a0a 0xe7c1f983bc97c3 0x2f9650f850a97c7))) (q (q (w 0x1cd25f3c3470dd9 0x17ec44b4be98aea 0x279e18289e697d7 0x86447e863717b5) (w 0x266c375814901ea 0x2fbe3b6828697db 0x234a5e5c1331795 0xbf43b54bf18aea)) (q (w 0xe8422183bc97e7 0x15fc0b685a297eb 0x182c51f895a97ef 0x184c3664a3f9396) (w 0x1b3a183c3070c27 0xbf45b94bf98612 0x2fcc44c4b739136 0x2de25f9c8dd055e)))))))) (q (q (q (q (q (q (q (w 0x2fb416f4bfb85fa 0x25cc0a78aa305c2 0x1e1c3c2876d0eee 0x1ec444d4bed8f12) (w 0x1aec5b94bfd8d76 0x1c5c5fd886896e7 0x2fcc4b58bfd0ff6 0xabc153889a97e7)) (q (w 0x1fec3c38b7297fb 0x12425b9c773136e 0x13844564bff8842 0x2fec5ba86ec9803) (w 0x13844474b75868e 0x1743838bd49807 0x18fc0a98289170a 0x26dc4b986ed0dd2))) (q (q (w 0x1aec3f887ef1366 0x2e425eac267055e 0x1c72602c3b90c1a 0x53c5ce8289122e) (w 0xc0c5e4491784ce 0x8c3d1430384ce 0x2f5443b402388fe 0x148429f856a9793)) (q (w 0x2f265e4887497ab 0x912603c57d0f19 0x4c0c98191041e 0x1c1c38a871b0eba) (w 0x2e1402e87f70fde 0x54c14486bb00be 0x99c4d989b71712 0x27f4157836b07d6)))) (q (q (q (w 0x1baa0c8c8dd055e 0x1a94265471b8c6e 0x17405580429813 0x26d2605c49704ce) (w 0x303608d80c3009a 0x2e3c607c3331591 0x15ec48b4c1196be 0xa245c2878d0af2)) (q (w 0x99c4d98153180a 0xabc35d87f1136e 0x304e21587e2922f 0x1da446b85770fc1) (w 0x17c37082891216 0x1224417897f055a 0x28942b585670246 0x2314290849502a6))) (q (q (w 0x141a60ac52f0a62 0x14842518bd5181a 0x2f1c4e84c0d944a 0xf141ed88cf0aea) (w 0x15dc2fd8a48982f 0x305c6048c1111ae 0x54c60688c5092e 0x238c60a88b9144a)) (q (w 0x2f242978191122e 0x2dca0c8c26705ae 0x6445fe8bf312d6 0x292627088a88323) (w 0xedc48d4b7391ba 0xd3432086ea9793 0x30363de873097e7 0x6445b9891710ed))))) (q (q (q (q (w 0x245e5f68bfa8323 0x246c5b9c9d714a9 0xda60ac84517db 0x304260bc54b0a8e) (w 0x20da5afcb5f0a56 0x17ec43941918322 0x30663588b5e9823 0x21cc544c1531511)) (q (w 0x2cbc40987bb1832 0x64443a88791832 0x26564ca88989833 0x265443482a716e9) (w 0x11344bf49959832 0x148450986df0ace 0x1f243db4b7590de 0x18dc2bb85fb1512))) (q (q (w 0x14bc5ba8b5f10e6 0x2dd63d9853a8f93 0x1f2635882670f91 0x1edc16c894512a1) (w 0x1dbc3de8a8885b3 0x1f263e488749833 0x21e260dc4d51159 0x82419d47c98f92)) (q (w 0x1b6c36f80e1183b 0x2f6a60fc5210ad6 0x1f8447e85df0266 0xdb427882190476) (w 0x1e1c16f82e10dd6 0x1da44db877512e6 0x230c29985350f62 0x14bc13382d7183e)))) (q (q (q (w 0xa9c17e83470d62 0x18dc5cb42199132 0x1bac0a480c911fa 0xa1c0a782e117e6) (w 0x1db43bb89731546 0x2fec3c487870f0a 0x224c1a382fd054e 0x99c29c85370a62)) (q (w 0x5263d888688193 0x12420a7c34717f5 0x143c2b386db0c42 0x13dc2688b6707c6) (w 0x15d420a8071112a 0x1f840018c0b0156 0x225c24b8c050e0e 0x23f40a98a890f1e))) (q (q (w 0x224c44885330a6a 0x25cc3c38bf3029e 0x1dc44db87bd0ece 0x2af40a4876f0ed2) (w 0x99c16b8c1f0192 0x1c610c86b10a5e 0xd1c17e82a7122d 0x1f2403888df113a)) (q (w 0x1c60c88267132a 0x15aa064c2a9145d 0x1c441b41498246 0x53e3b2880a80e3) (w 0x646400876709e5 0x86628b851916d9 0x204c16f85db0dd5 0x1e8423f423b8ef2)))))) (q (q (q (q (q (w 0x176e48c845f076e 0x1db42ce84bb0515 0x182c36688070f76 0x21d4182826702a6) (w 0x182c423407180e2 0x4ac0f381ca8bbf 0x1dbe497828683cf 0x63a3b8c071106d)) (q (w 0x1a520bac175048a 0x125c27a424584ae 0x15ec2ba81748eeb 0x1c1c3c687470eba) (w 0x1c54144805d170a 0x1fdc3f789b3136e 0x99c0a986bb0fe2 0xd3433d8301055e))) (q (q (w 0x5d6157876b068e 0x21da180c48d0ae1 0x1ba20bac77102ea 0xe04361434d8a66) (w 0x137445c47078ae2 0x193c2d944e789ce 0x1dae29989d88e8f 0x2ce23c2c1230145)) (q (w 0x9ac14347878d56 0x3e447e405b80b6 0x162400747a188c6 0x40c03e47c98b0e) (w 0x24be15e89e2922f 0x19fa4caca230995 0x86c10889cb0f82 0x1e823e0c6390c16)))) (q (q (q (w 0x3543e089e39232 0x1b3437581f1076a 0x25cc4ad85950d96 0x1f643eb87bb131a) (w 0x18e42ba860b0fb6 0xed41f7867c876b 0x16521dac6390c16 0x20543dd87dd07da)) (q (w 0x182c1da86e91026 0x55a1dac6390aea 0x1d743a18241120e 0x83c06a89190e4a) (w 0x19fc0f881290876 0x272c51f86cb0d9a 0x26343ee895b0b2a 0x204440a87bb14c2))) (q (q (w 0x18e42ba860b1026 0x118c21a847e87db 0x1b2c21b847e87df 0xfbc2ca87bd1012) (w 0x182c33e87290f3e 0x1bac3e080f90aea 0xfb43748463076a 0x12dc36543b58c72)) (q (w 0x1f643dd898d0b2a 0x15d430583b50fb6 0x3540f885da876b 0x1f6c4ad86cd0cfa) (w 0x298421d89b3131a 0x16842c787190f86 0x15d431c83ed076a 0x9a43c643b58c16))))) (q (q (q (q (w 0xc545e743ed8af6 0x10de2c28b8c87df 0x1cd22edc14d121d 0xaa38cc57b04d2) (w 0x141c28680e9088a 0x30342ca47438d4a 0x1f0608081248ebb 0x243e377880d14ad)) (q (w 0x165c517c69d0509 0x2a8e3dd876d147f 0x2af62bb8c0d1511 0x295c59cc9b30fb1) (w 0x15dc31b8595170b 0xa9c0a98aa2971b 0x8ac5834b97861e 0x722583ca7905ee))) (q (q (w 0x15a25e7c215025e 0x25bc35d4bdb81f6 0x7ec17c496f8cfa 0x1eec2ca4bfb85e6) (w 0x15c2606c8071817 0xe7c1f44c1f891e 0x308e24784069843 0x309619b83390055)) (q (w 0xf261e483cb11fd 0x18ba47fc5c70811 0x2932613c027004a 0x4141b04c2982aa) (w 0x30b6113838e9857 0x20023c3c6630f0d 0xecc4884c2f8fc2 0xd5c37d4c318772)))) (q (q (q (w 0x30d62e083e49867 0xdb261bc5b30b72 0x54c11f8aa30f12 0x30ee40386cc9873) (w 0x1afa3f3c7e7050d 0x15244ca4c3d8d4e 0x8fc0c749958d5a 0x310616686c2987f)) (q (w 0x310e2bc857b0e01 0x1c8c3d784d70a75 0x26608480988a77 0x1aea3d7c54d1265) (w 0x31160a987b98f72 0x17c2623c1230721 0x150c37d4c4983ba 0xdcc066836c9897))) (q (q (w 0x313619082f0819b 0x1bea627c7e10fdd 0xc62628c35b0a9e 0x104a18cc70d0efa) (w 0x1cd454e4395872a 0xdde1bb82a08efb 0x2b218ac3150c25 0x10ec36540ad8076)) (q (w 0x314e30a8b910c27 0x16e262ac6470e51 0x171c3634c5782fe 0x316e4038a3098b3) (w 0x1b1262ec34105e5 0xc345cd4c5f8b86 0x3186187836c9737 0x144c2988bcd1461))))))) (q (q (q (q (q (q (w 0x3196119836698c7 0x1b3a633c4630b41 0xc9c1504c698a26 0x31b62a686f698d7) (w 0xa12637c20f06d9 0x31ba638c1310252 0x143c3654c6f8436 0x31d6135878c98e7)) (q (w 0x31de11f830f1599 0x1bb263cc1250add 0x17ba077c0ef01e2 0x1bb2078c50508f2) (w 0xd2c3ac4c7b8a62 0x31fe32186ea98fb 0x1bb2640c223071d 0x99c5544c838a6a))) (q (q (w 0x5541464c8585fa 0xc443664c878616 0x19946244c898c2e 0x9a41444c498b0a) (w 0x52c4884c8b829a 0x168a646c1511223 0x246210ec16f043a 0x2dec47e818f03de)) (q (w 0x256c3d48910831f 0x244410e818e9223 0x176a0c7c575191a 0x1b4a2edc3b90766) (w 0xd2c3784911861e 0x16142dc4c8d8a72 0xa841618162991f 0x3740624c91853a)))) (q (q (q (w 0x32560fc81e09927 0x30a64bc6330b71 0x14c43744c9981b6 0x3a406e82f49937) (w 0x327e11e8758993b 0x328614f804b1589 0x246a028c05100fd 0x28ba03fc6bb1262)) (q (w 0x1a9c14c4ca38b22 0x84c47e42998546 0xa8e375899b01de 0x9d4652c277001d) (w 0x32a61ac86f8994f 0xd6c37d4cab8cda 0x32be0bd85b2995b 0x1662658c48f0acd))) (q (q (w 0x28be3dd876d145e 0x32ce48583390dbd 0x1b7c36d832b1361 0x32de19486dc996b) (w 0x32d42958ac91362 0x132c32d8c169973 0x286c65dc4a50fda 0x16f41ed848f1632)) (q (w 0x16dc1118692997b 0x151c23d4cbf8cb6 0x1342661c6591983 0xdc2a5856901fa) (w 0x28b42288cbf1986 0x2c6465e8cbb0782 0x32ee24785bd07b6 0x32f622980e90055))))) (q (q (q (q (w 0x19a443883b510f5 0x16443c64cbf8cca 0xb0c16280169987 0x1844184871c998b) (w 0x25ea308c6cb0d9e 0x8240154cc78b86 0xc8c192802a9993 0xa6c0728cc89997)) (q (w 0x77c2fa4cc9853e 0x333e005806a999b 0x334640b871706d9 0x2b8a669c5fb0bc1) (w 0xbfc4334ae3864e 0x335e3a5817299ab 0x30842044cd9805e 0x1a741444cdb880e))) (q (q (w 0x1140414cdd8b32 0x9c266fc0a30142 0x9a45ec42718e16 0x2f66060850a8e17) (w 0x2422670c3a30781 0x1b2a671c7bd1012 0x182c2064ce58a26 0x33a628b86ca99cf)) (q (w 0xbda675c6010b2d 0x24c42cc4ced8182 0x33c60f7836c99df 0x2b121d4c3a907cd) (w 0x1412679c29f008a 0x119433e4cf58852 0x1ac1504cf788ba 0x33ee35684a719f3)))) (q (q (q (w 0x1baa67ec2ff0d99 0x24aa67fc3490c9a 0x17c146492b8956 0x241c5cb88069a03) (w 0x327e11c8c9e972f 0xc4c681c51d0d9d 0x146428b89189a0b 0x341e13986ae8a2f)) (q (w 0x1b6a684c0cf06dd 0xe941f34d0b8c36 0x18dc5908a569a1b 0x343e307871c9643) (w 0x512688c2b50d75 0xd2c3764d1382d2 0x7b60f682429a2b 0x308647f8c21080d))) (q (q (w 0x1baa68bc39f0781 0x346e17d8d1994ee 0x1f268ec4950fc1 0x86c5674d1f96b6) (w 0x1b6a690c64d0dd6 0x341f24d238d62 0x15ec09485969a4b 0x34a616186c29a4f)) (q (w 0xdbc1ba82110485 0x90e004806c8423 0x17c21bac4a312d9 0x26fc201496d83be) (w 0x1ad419386e2937f 0x34b609b81629a57 0x1b3209fc13f02fd 0xb0414f4d2f860a)))))) (q (q (q (q (q (w 0x34ce18287e69a63 0x1b7a69ac00b0185 0x1ac443b4d378642 0x282401b4d3990f2) (w 0x245e02689169413 0x343264ac1371929 0x8a45db4d0d88de 0x2f2e0f48bca976f)) (q (w 0x3332647c661191d 0x162459f4ccd8b1a 0x25a63598968967f 0x2cea522c57d1489) (w 0xa9c6424b3b88f2 0x334e2bb8cd2990b 0x3242622c2af1889 0x1a9467d4c918d66))) (q (q (w 0x1dc613e877099f7 0x5d261cc2a71871 0xd43384175830a 0x364015466f8cde) (w 0x30a63028c288ce3 0x2e324e9c5d913a5 0x6140384b8d8bf6 0x5d613e817480e3)) (q (w 0x6f269dc231006d 0x540df4d3d802a 0x350608489549a7f 0x152426686f71812) (w 0xf026a1c9d50d4a 0x351620284070892 0x1ae469c4d4787d2 0x352e1eb8c089a93)))) (q (q (q (w 0x1be26a6c2330ce5 0x199c37b4d4f8cd2 0xd026a9c5591aa3 0x7743154d5581ca) (w 0x29b2315c6a70d46 0x1e42664a6d978e 0xfd41fc8454978f 0x1dc03680a287eb)) (q (w 0x355e2ba859487f3 0x350637d8d410ded 0x221a6acc04d0185 0x182c44c4d5b8c16) (w 0x357e08483609abb 0x20da6b0c2a7106d 0x30bc36547eb8fd6 0x358e222842c985f))) (q (q (w 0x10026b2c6b3109d 0xf1c2c74d678b8e 0x286a6b5c3b71ad3 0x35b647f8407073e) (w 0x159c16582c9002e 0x35be2e3848f18b2 0x28326b8c4d510a9 0x15dc4074a0d8596)) (q (w 0x35ce3368036901f 0x33f46bac9f717cd 0xf1c321858e9aef 0x35e623a89c2878f) (w 0x43435185b30b62 0x35f6205894a9af7 0x6ea2c7c3b70b1d 0x27dc67e4d7f82f2))))) (q (q (q (q (w 0x360e4288d81951a 0x1a521bdc37b0d8d 0x36162b18121161a 0x217a6c3c1f704b5) (w 0x32b401b4d89876a 0x363624885669b17 0x3a6c7c11b006d 0xb3458a4d9180ea)) (q (w 0x365629185069b27 0x30846cbc1af002d 0x36660be80369843 0x2c326cdc10900ad) (w 0x28a40074d9d8a46 0x2cc6ca4d9f806e 0x1ee03d800e9b43 0x21526d1c97f0dc1))) (q (q (w 0x135c42b4da589c2 0x36a612b83909b4f 0xd6c6d5c359006d 0x36be00a84029b5b) (w 0x2b26d8c5cb0d31 0x2b627b84f301ea 0x15ba07ac7530e39 0x15dc62747538246)) (q (w 0x36ce5ab885a989f 0x34f26dac99f19f9 0x190c42e4d3d8b96 0x36e605c82f69b6f) (w 0x4142834dbb8d4e 0xf8c6044dbd821a 0x35660818d589b7f 0x9ec6e0c279001d)))) (q (q (q (w 0x25962e289649b87 0xaa6e2c5c30b65 0x78a6d0c4211b42 0x36526e3c00d084a) (w 0xe942154d958d4a 0x32cc36d4dc988de 0x149c6128b8e9967 0x8ac0f04dcb8a4a)) (q (w 0x17bc2f9858d1b9b 0x17bc11681e09b9f 0x8c40bf4dd18bea 0x1aac2da87ed1ba7) (w 0x2c3e0868b0e8fdb 0x35626eac04500f9 0x14341ba850501ba 0x17c26ebc4730946))) (q (q (w 0x17042004dd99216 0x82410382989bb7 0x1344253807c9bbb 0x1bdc1af89550996) (w 0x15ba6efc54913aa 0x3fc2688de187ee 0x1bdc11983611abe 0x12426f1c54913aa)) (q (w 0x37962b5856f0896 0x379e2aa8557006d 0x1b746f4c2070541 0xaa402d4deb984a) (w 0x37b606d80c480b7 0x37be0da89650031 0x23da675c57719d5 0xa1247bc2670556))))))))) (q (q (q (q (q (q (q (q (w 0x37c60aa895b03ea 0x75c6f9c0b90055 0x1a9c6fac2f105e6 0xbc40828c929bef) (w 0x7d418c4c9385ee 0x37ee32980369bf3 0x37f62f785f5045a 0x37f42c5858d001d)) (q (w 0x37fe32a80369bfb 0x25d45464e018ca6 0x74c17849758d76 0x33c60fa8cf09c07) (w 0x15dc49186011509 0x8242238630950b 0x1aa44a985f1123e 0xcac194802a9c0b))) (q (q (w 0xc7c18e802a9c0f 0x382e33686f89c13 0x36aa706c6a50db5 0x1bdc37c810d0a9a) (w 0x383e0ed80369b57 0x1842708c0170805 0x14d439488fd0a2e 0x263418386ed1336)) (q (w 0x1fbc4b98bf30fe2 0x86439486108a2f 0xd3210cc34f060e 0x2fcc28b82190c7e) (w 0x1fc43f7898d12e6 0x1ec42ba898e8433 0x145e3128c24860f 0x28ea308c6df0db6)))) (q (q (q (w 0x1f52389c6430e26 0x1aba4bcca8912f2 0x1f042b3498f8d62 0xadc43447c18ae2) (w 0xca45854bf3903a 0xdb44dd82849617 0x384e255800e9377 0x15417b4e158952)) (q (w 0x1ab436e81fd1926 0x2f7270bc3290d4a 0x28c40f782a3019e 0x204c630836f120e) (w 0x7be1878789100e 0x141405c84210055 0x114401542a38a0e 0xcbc196802a97bb))) (q (q (w 0x318628984f6865f 0x315270cc0690539 0x38c0154c558c92 0xb241c4838b04a6) (w 0x97430d81e29c37 0x3274179822104f2 0x114c101802b01ba 0x9ec29080c4993b)) (q (w 0x7f417a82f101f6 0x32741c680e30056 0x15146d04c9d88a6 0x282e35a8a0a9b43) (w 0xf926b9c66b1ae5 0x17142db4e1d88d2 0x38860ff825c9c3f 0x2b14035802502c5))))) (q (q (q (q (w 0x22b449188a6958b 0x6ec0ff825e9c47 0x39c035425f837a 0x389e07081249c4b) (w 0x2b32714c3e3006d 0x1d043904e2b847e 0x1a3c101825a9c5b 0x196c01b4e2f8d2e)) (q (w 0x198c01b4e318cb2 0x1f242dc4e338cca 0x11e408689429c6b 0x17ec5c285969c6f) (w 0x38ee11286949c73 0x16e271ec4910ae1 0xc3c1b74e3f87c2 0x139427088229c83))) (q (q (w 0x1f2471f800e9c87 0x391e1f0800e9c8b 0x1be2724c24d0369 0x25542684e4b8cbe) (w 0x2a242fd8b849c9b 0x39462a48a909c9f 0x394e2ad8559006d 0x387a72ac22f02fd)) (q (w 0x29c5b44e1f87b6 0x395e03c803696d3 0xa7a72cc15f0531 0x1f8272dc6a30d56) (w 0x267c4844e5d84de 0x56c6bf499f8556 0xac1978e189aff 0x1ad41398c6a9c33)))) (q (q (q (w 0xcdc3138b0898d7 0x29b62be8a6c9cbf 0x3986224844f0ae1 0x22f267ac4a919e9) (w 0x1aea731c4d70a7e 0xcfa4b8cacf12e2 0x22fa19fc0270052 0x20a732c8d10a26)) (q (w 0xd9a733c103009a 0x332c6dc4e69845e 0x2e407282f69b73 0x39b61fd85669cd7) (w 0x246c45a4e6f8b9e 0x2fb446c4e71916e 0x1aa739c8df11ce 0x39d614d82a10582))) (q (q (w 0x159a73bc5410a09 0x150400683c10892 0x39ee4eb85949cf3 0x15dc6224e7d8dda) (w 0x235442388dd10be 0x3a062c486ae9cff 0x2192741c2c30535 0x23944268b31188a)) (q (w 0x1eec2cc4b3191ce 0x3a1e49889ee9d0b 0x238c63f89d713a5 0x238a4ebc8d7119e) (w 0x2112407c8d7101e 0x16644e9885d02a6 0x2342745caab1d13 0x22b445d88d9148e)))))) (q (q (q (q (q (w 0x204c3dd8a611d16 0x3a363dd8e8a948f 0x3a3674688130dd9 0x2202742caab1d09) (w 0x125445b4e8f892a 0x3a4e2be85a29d23 0x27c05080df00d9 0x3a5e48d88d89d2b)) (q (w 0x3a2a4f0c26713c1 0x1ffc2ca4e999366 0x3a5e74b88de9d37 0x3640614e9b9d36) (w 0x3a7e1da88869d3b 0x8ac28586ad0289 0x2401b89c30186 0x43408285089d43))) (q (q (w 0xefa750cea11d47 0x150c2844ea5801a 0x2392753c0090186 0x25cc3fb86ed0d76) (w 0x275a754c7b70f7a 0x34444724eab89ae 0x1fdc376884d113e 0x16643db87bd12e6)) (q (w 0x2392756caab0a5e 0x1bb473149d793ae 0x14bc2cc87b712e6 0x3ac655589d71d5f) (w 0x3ace36d81470686 0x8fc31a82ff14f9 0x5a44dc836294fb 0x1a9459f8eb30b9a)))) (q (q (q (w 0x14242f78ea70a16 0x2401b80c30466 0x3a8c0138ea10052 0x341d883c1145a) (w 0x3a8673c8ea507e6 0x3a96119822b0be1 0x28b40138be50a09 0x2475086a90782)) (q (w 0x344444f4be5801a 0x34444484ea1909a 0x3a847558ea7907e 0x2aac2cc87bd0fee) (w 0x2e3444a4eab93ae 0x3ace42188cd1196 0x212446b8b8d1135 0x3a8275ac4d711ba))) (q (q (w 0xa6a743c8e71d0e 0x2d3c35d8ea1854a 0x3a1c3768813134a 0x1a8c354850b05ca) (w 0x9e47568147028a 0xd0c66689d70a5e 0x6d40a38eae9d6f 0x204c4d286bb054a)) (q (w 0x275c75b887b0dda 0x3334555852f0686 0x1b8c172850a9d6f 0x33ba75cc6a30d52) (w 0x2fcc35d4cef9556 0x3af626c882e9d77 0x33bc75d8ebf9172 0x6ac29f8083013e))))) (q (q (q (q (w 0x3ae40a2814702d2 0x2475b8d2b00da 0x7644e18ccd04f2 0xdc112835d06a6) (w 0x17ec46f4cef821a 0x3a6a75bc7ff11b2 0x21ec37688130f76 0x3b062978e9b9556)) (q (w 0x3b046958eb91a25 0x2cfc67785cd0b8e 0xdc4e181d906ba 0xfcc2b3810d1c6e) (w 0xa42248ccd07fa 0xf0451683bf004e 0x39e400683430762 0xda5f2cbe504f2))) (q (q (w 0x7640a24cef86be 0x38de2a185049a27 0x39e645784db1179 0x20ba75cc12319bd) (w 0x3b0e45588b909ba 0x219c4398a7d106d 0x5641054a7d90d2 0x5760ae820a9d8b)) (q (w 0x3a3643c8e8d10f5 0x238444f8ce313dd 0x1ffc73e8ce390ca 0x1bb42fd8e7a9d8f) (w 0x3b1c47388d911be 0x3a365558e8d0b92 0x3b1e1f9839f077d 0xcf601380290679)))) (q (q (q (w 0xf0a764c4490d29 0x1f92765c3fb0892 0x1f961df83c30016 0x229a766c9ef11cd) (w 0x135c45d4ecf89c2 0x3b4e1da88dc9da3 0x1b3276ac8f919f9 0x1e7446f4ed78ffe)) (q (w 0xdf42b84ed991b2 0x245c74e80a29db7 0x3b2c34a4edd809a 0xd8a76fc2250466) (w 0x28b470a85050a86 0x133c0268e349dc3 0x275c73e8e629c6b 0x39cc3ff8e351556))) (q (q (w 0x39f45984ee38a5e 0x39f41bb87b49cfb 0x3c014804702c6 0x1a8c355858719c2) (w 0xdde1a183b10ae6 0x16e273ec0471d39 0x8bc1198ec706ee 0x17141d88e730ffe)) (q (w 0x6d21bbc0310fca 0xddc2e88eb1028e 0x3b2c1a183b11db6 0xff42978225045e) (w 0x3a6a1bbc0310fca 0x150c77083770b82 0x14bc1a183b11dbe 0x385428587e50a0a))))))) (q (q (q (q (q (q (w 0xdde0188a2d17ca 0x2b1c06d8d350781 0x1ffe36d86e10d6a 0x238269ac03106b2) (w 0x3ad448dc8db1236 0x1ed41528ea91ce2 0x1aac67086e3158e 0x171471a85b90d46)) (q (w 0x239271ac3b11d8e 0x237274dc8bd09ae 0x39c426b88d70f3a 0x3a6c37688130f76) (w 0x38d429f8aab0f3b 0x3b2c1a183b10d2a 0x14bc112822f0466 0x141469a8e7d0fca))) (q (q (w 0x2f9470a850b06ee 0x1b8a69ac031145a 0x170435880531932 0xddc01887e51a6a) (w 0x28b45f28e150a16 0x1b841bc857080a7 0x14e765837700a6 0xdc2aa8e150a09)) (q (w 0x28b47518369145a 0x203a029cbe500a6 0x1bb440989a50d76 0x22821bbcea91d9a) (w 0x135c5d7437989c2 0x1bb440987bb1ce2 0x27b23cec87b0f3a 0x234c45787b712be)))) (q (q (q (w 0x236c4708ecd117a 0x204c0a38e84901f 0x3a3437686b31d06 0x1e742dc880f0ba6) (w 0x203e29786950a7e 0x171c2de85cb1d59 0x14bc771879c93db 0x1e742e08ec08f3b)) (q (w 0xac105814713da 0x3b1c1d8880f0776 0x21da3cec3a31d96 0x1b843ce480f91e2) (w 0xb9405c82eb001e 0x385428585050182 0xd4c1ae822b044a 0x2f941a18233045e))) (q (q (w 0x3a3cec053145a 0x24ac28288f18952 0x2ebe2a0803693db 0x1e745168ea313da) (w 0x315a029cbe500a6 0xb0414e479d8b86 0x222403f888693db 0x190c4684c57910a)) (q (w 0xf1a71ac8d91a6b 0x22ac45c88cf0c02 0x216a1e3c8d711c6 0x391c2674db79b6e) (w 0x22bc26d88e49d07 0xe840074e85917a 0x3a7601a83609d1b 0x3aa644b8c7f1129))))) (q (q (q (q (w 0x238252cc26714b1 0x22f2756c8db0bfa 0x215a758c8af09aa 0x99c1704eb58ee2) (w 0xa8276dc88910c2 0x1c44314edf865e 0x3b8644588e71096 0x34ba5dfcbbf10c9)) (q (w 0x220c13383050476 0x114267423b98fe 0x2f662558bd89dc7 0x3a364958e8d0a09) (w 0x3b961198b4b1b9d 0x11e467080291b9d 0xdc70a85051676 0x373e5168ea31dca))) (q (q (w 0x23944718ed3119d 0x1aec133876e9da7 0x2f946e780529dcf 0x3c25585069b9f) (w 0xbb42fa4ee9820a 0x3bae28285090d52 0x3bb611988f5001d 0x17cc35482ed0a15)) (q (w 0x11e401b4eef8bde 0x3bac7768eef1de3 0x2f945168ea317b2 0x20ca029cdcf00a6) (w 0x21d25f2c8bd09be 0x26343668dcf8c16 0x332c1504eeb9022 0x37408280c29ddb)))) (q (q (q (w 0x26343658ed89ddf 0x150c2864ef39366 0x3bd60058eef0952 0x12a40058eef0a19) (w 0x3bbe51680531436 0x3bde45d84d711c5 0x1b0a206caab0819 0x103277cc56f06fa)) (q (w 0x135c45a4efb9d6e 0x1b2c5e68e9a9dfb 0xd0c29f86951d6e 0x894119852f0a1e) (w 0xddc0c48eae979b 0x172c468884b0e26 0x238c73985770b7a 0xd0c5e688d911ce))) (q (q (w 0x27ec4684bcd8a5e 0x2aac77d88df1db2 0x2f342e385c110f6 0x2ebc297850f0686) (w 0xec477a8eef021a 0xf0c50d8ecb145a 0x14c2908053089e 0x238c67388dc93f7)) (q (w 0x414553850c9d5f 0x3adc7794ef58066 0x15cc2dc8aaa9de7 0x3bfe01a83689df7) (w 0x226a71dc2331c75 0x3a159cb530566 0xbfc4294f0180ae 0x2cec01b4f03860a)))))) (q (q (q (q (q (w 0x113c50d8ce1001a 0x3bbc27c8ee5021a 0x20924fdc9fb00a6 0x3a777c4e509ae) (w 0xdf42b74f05828a 0x3c1e11986f686fb 0xa8277fc0331dfd 0xaa784c0e701d2)) (q (w 0x1ff46524f0b8a46 0x42401b47fd8d5e 0x3c362138676994b 0x3bb2787ca1b00a5) (w 0x15443ef4eed84e6 0x3a6674c87f09e23 0x24a675b89290d75 0x154478889550ded))) (q (q (w 0x3c5613c81649e27 0x1aba74cce99169d 0x43477a4f179b86 0x3c662e583bc9deb) (w 0x2a0e4708a8311cd 0xdc2aa865d08f5 0xda78dc35d06be 0x2f360868541179a)) (q (w 0x2f347528dfb11e9 0xf0c1d183b1021a 0x3b2c78d8053089e 0x27ec78783a1073e) (w 0x3c7617586ae9bf7 0x38ec344847b006d 0x3bbc4eb46898416 0x1a240a38eab0ea6)))) (q (q (q (w 0xac48a8f1d1812 0x148c05f82ed05ca 0xd0c1d88dfb0a1a 0x3c6c2e583a30952) (w 0x3c3c1d0839f1d96 0x113c1e185bd13f6 0x1484029468980a6 0x75c2fa46898d12)) (q (w 0xd742aa80369bf7 0x23525e6cbcd1d57 0x1f6433f88df1466 0x16543de89b31012) (w 0x82c11b8eb71e37 0x174455586b702be 0x11ec319866b0d5e 0xb94176835d006e))) (q (q (w 0x3c76254850d05d6 0x1fdc753c4d71d4d 0x3c7e75b859d0f7a 0x3abe46b85771d5d) (w 0x89410581471e3d 0x28278fceaf06ce 0xa64105806b06fe 0x1aec4bb8be486ff)) (q (w 0xdfc14b809f168a 0x11ec31986af0d6e 0x3c7c1a9837d006e 0xd0c2e284cb0106) (w 0xbac17282ed0016 0x3c7475784a90a1a 0x239c40889ac86ff 0x103477988d111be))))) (q (q (q (q (w 0xac78e837f1556 0xec475b8bcd0a46 0xe7c1d0850f0686 0xff476586890746) (w 0x3bd4029844f0786 0x14844fd8f0f0952 0x434778437f80a6 0x3a9447a82ed0a1a)) (q (w 0xe8c1d084a90bea 0x27ec787837f0d13 0x8ac112820a86ff 0x25de1398f1491eb) (w 0x82c35786b302c9 0xbb417282eb0056 0x3aac130850d01ba 0x12a4006835d06ae))) (q (q (w 0x2e4760850c85d7 0x26b61a189210056 0x103675b840d10f1 0x10325e6c54108f5) (w 0xbac4d6850f196e 0x1ac420642eb8952 0x171c2e685c105d6 0x113c28783b10786)) (q (w 0xe8c1d0837f00a6 0x3c3c34484a91dea 0x190c46a405393f6 0x18dc46542eb919a) (w 0x2b0a175c2eb0c72 0x38da1bfc6cf1466 0x10365fa83bd089e 0x1a2650d8a2d1c6d)))) (q (q (q (w 0x150c4d6ca1b0acd 0x2f96128869493f7 0x103620683fb13f5 0x312a4fdc15310c5) (w 0xd1c44b4cb780a6 0xd1c4eb4e37910a 0x22724ebc8891136 0x1412755c88b068e)) (q (w 0xef65fa83bd089e 0x1412760c9b70fd5 0x3bd650d8ef1945a 0x3c3e4398b431009) (w 0x239c76688f91465 0x3c3c43c4ecd91b6 0x213a78ac7f11366 0x2d1435d480f901e))) (q (q (w 0x1aea78ec8771e2a 0x136c4114f159e2a 0x34d437444db904a 0x1fbc4d9897313a6) (w 0xddc35d8e370fe2 0xa9414c8b5286ef 0x48c60f437786ee 0x38de3dd8f0e9a6b)) (q (w 0x2ccc43c8f0f9026 0xa9466f8f1f8246 0x21dc43d8f151e3a 0x14fc1df83fd0b96) (w 0xec477a852f0a8a 0x41c73e4f21996e 0x398e73188e49e47 0x48c75fceef1d7d)))))))) (q (q (q (q (q (q (q (w 0x41c29f85710ffe 0xefc1fd8a2d0a16 0x41e7908a1b1de2 0x30a3ffc2bd0141) (w 0x282790c50917b6 0x3c7478a82a51e3e 0x14bc3fa887710f6 0x172c36d80271e42)) (q (w 0xefc7658a2d07fa 0x128c2558a1b0782 0xec465b81070d4a 0x1fd64ac884e820f) (w 0x142c0b18e7d0541 0xf045168029067a 0x39f65cf800e92b3 0x2fd42ea864f14b5))) (q (q (w 0x1414791850a94b7 0x3c7e5a989a29e3b 0x3a3a791c5451cd9 0x204415987351d82) (w 0x1fd4599809f1026 0x133c4ac8e6305a2 0x2a5c6ac85730b1a 0x142c78e85ef0a5e)) (q (w 0xf0451680270a0a 0x10341f983fd10f2 0x41c700810714b6 0xb465168bde8567) (w 0x28b42f742b38566 0xaa1f9ce010d46 0x103605980bd1cfa 0xacc168c2d107e5)))) (q (q (q (w 0x172c1df42b3820e 0x17d2159c2b307e7 0xaca4acc58d03aa 0x2f940f042b39436) (w 0xa42f785f30b1a 0x17c273ec3c1145a 0xaca760c58d1c1e 0x41c52d83fb1cfa)) (q (w 0xb8a52dc1071c02 0xfcc52d4e7d860a 0x3c9608d8c1e94b7 0xacc52d8bdf17ea) (w 0x3c8c70742b39436 0x17bc2fa8dd10ca6 0xf041df8a2d0052 0x41c15986a91436))) (q (q (w 0x296e32886f88567 0x41c1598a1b1a15 0xb4650d810705a2 0x286c16886a51a15) (w 0x2a9a083c1070566 0x39ec37442b388e6 0x39ee74d82d185d6 0x2262791c24d071d)) (q (w 0x3c9e44a889d076a 0x1412794c3b510e9 0xace2a186ff0566 0x3c54152809f1689) (w 0x142c78e8d5910ee 0xec41e08a2d004e 0x3c5608385d707fa 0x1ba2795ca1b0565))))) (q (q (q (q (w 0x171474d82eb1e1e 0x14fc1d88e73077e 0x3c547958ef50a5e 0x3c3e08380531436) (w 0x1eec43b84d71ce1 0x3a6c31986e91026 0x150401b8e15167e 0x3c8429785430a8a)) (q (w 0x3c5625584a30ba2 0x3c8429785431cf5 0x9c78a85c51556 0xefc7658a2d1d8e) (w 0x128c2558a1b0782 0x41c1d88eb71e1e 0x2f7c7078dd09cf7 0xf0451680290bea))) (q (q (w 0x2c6e2c28b1b1436 0x3a787c1d1176d 0x19dc20640bd817a 0x5dc0a2440d8062) (w 0x2a0a78ac1d1001e 0x25cc3748a8397e2 0x2fc63f887ef1366 0x3cae438863910e9)) (q (w 0x1fc45f889b31506 0xac6158881c9507 0x17d258dcb1b1cf5 0x3bba5f8c5ef045a) (w 0x2a0c35d82a5013e 0x9c2858f1d1ab2 0x14bc1d883c1145a 0x2c6c2e78ed307fa)))) (q (q (q (w 0x1a2450d8ef50a7e 0x11e42844689820e 0xa7a541c0c31c1e 0x1514790429f8576) (w 0x17d46e88a831637 0x28b401380290bde 0x12ac50d83c11d96 0x1a2673d86890d52)) (q (w 0x2a0e4398bed10e9 0x39ee3f78973165d 0x150c29f8a831d35 0x41c1d88ef10a5e) (w 0x11400741079436 0x374435186da9507 0xa428580c30012 0x286c1e08a2d004e))) (q (q (w 0x1aea083c1070d12 0x2f6c283476f8ede 0x2f7c5fa83fb0a8a 0x3a083ca1b020e) (w 0x38325fac037167e 0x41e34481071436 0x3852344ce2d02ad 0x1bf2716c6ad1682)) (q (w 0xc3c43e4eef8ca2 0xb8410b81ca9deb 0x137441641cb85c6 0x17c469d8f049e5b) (w 0x39de2138e769e0b 0x39dc2a2840d0a0d 0x3cbe06d8a96881b 0x5125d2cba51131)))))) (q (q (q (q (q (w 0x9241054f319c1e 0x3c621380f09e67 0x1422795cf2b0dd1 0x134a5edc54517b6) (w 0xd1c44a44d38b5a 0x13400745ad9106 0x22143b8885c9e6b 0x221c3b8885e9e6f)) (q (w 0x3cee26b88909e73 0x228279ec5fd0cfd 0x136e26d84e709be 0xe3a26fc5410acd) (w 0x2e9437444e78d1a 0x14fc2824ba597ce 0xad44344f3f8946 0x201c4d28ea69e83))) (q (q (w 0x221c3a788989e87 0x1b3c3658ac30bfa 0x3c0c77a88509e8b 0x2144518887c9e8f) (w 0x22027a4c6cf1e06 0x35d43a74f4b89ae 0x142c5ef8a969aeb 0xb140354a978d5a)) (q (w 0x32127a6c2a10536 0x1ec442d4f4f8c16 0x3c727a8c843112a 0x2a5c7a682a10956) (w 0x2fc40788a7a9ea7 0x3d563b8884e94f7 0x3cb64548f2d116d 0x19bc2a08235006d)))) (q (q (q (w 0x242fa8b1b1e42 0x3d4c0b18137026a 0x9c19e82630d66 0x286c51683c10052) (w 0x3d4c09d81629e43 0x26e419e8f210d66 0x3b2c50d8cb700a6 0xf040148027145a)) (q (w 0xefc2e085cd0b8e 0x3d544334f21820e 0x32dc7abc87b1ea7 0x41c1df85cd0b8e) (w 0x3d3c44f4f219e42 0x20127a7c84d10ca 0x286c36d4f598f76 0x41e0838f210d62))) (q (q (w 0x3c862f78bf10ced 0x159a7adcccd001d 0x24bc67c4f5d8a86 0xda67cc2730636) (w 0xda716cbf51c5a 0x18dc43a4d139a26 0x3ab431a8e2a9ebf 0x2384426889f11b6)) (q (w 0x22ca756c8e711a6 0x5dc01b4f6189ae 0x15142844f639a26 0x3a1c4724f65817e) (w 0x1d6669087589d0f 0x21dc7b3c4d710d9 0x3dae5168f3f1ed3 0x1a527b6c4ff05f1))))) (q (q (q (q (w 0xdc6898b410446 0x290652089d29edf 0x41c5168bd91eb5 0x3dce09e85b89ee3) (w 0xc405f867505f2 0x3b5a7bac5890066 0x168c43c87c3131a 0xbac759823502d6)) (q (w 0xbec18d8ead04c6 0x2f3401b81d905e2 0x3c6668aab0cde 0x34ac1398c4b1eca) (w 0x171c2e685c117b2 0x3b2c76380291ed6 0x28b41d883c1077e 0x98e50d810700a6))) (q (q (w 0x3d8a756c1df05f1 0x38b27b1c6ad0d52 0x1aa40078f7509be 0x32dc7ad84ab0d5a) (w 0x3b2c255810700a6 0x5a42de8ec7145a 0xa413183bf0b8a 0x69c11a4e2d8782)) (q (w 0xdc7b181d902ee 0x3d6c3378f65179a 0x14c2e88f5d001e 0x28b476584ab020e) (w 0x3dba716ce2d1d8e 0x137e35686a909be 0x137a4fdc9fb1095 0x28b47658e131eca)))) (q (q (q (w 0x98c1df85cb02d2 0x41c71683c10052 0x384e0cc823489bf 0x2ff43218a2f14d1) (w 0x17041df4a6982a6 0xbe427f8e6c97fb 0x3d945e6803703b2 0x3b2c356810700a6)) (q (w 0x3c3378ec7145a 0x137c5fe83bf0b8e 0x20da26fccb70956 0x137a65bc8751512) (w 0x41c2558a2d1eb6 0x38b60e9814489bf 0x9e42c48d991a25 0x5a400785411cdb))) (q (q (w 0x17145ec8bdf0a0a 0xf041df8a2d0052 0x3d6e26f810704c6 0x3dae23a84790b71) (w 0x264652a86371321 0x28ae26f8a2b0a09 0xdc7b7c0bf05f1 0x141c2218df29eeb)) (q (w 0x13944194df38a0a 0x3de65ec800e9eef 0x137c0838e8d08e2 0x235c52088e29ef7) (w 0x137c02982b29efb 0x3dfe32f8be48567 0x3e0643c8a4110e5 0x1ba2494c80f1251))))))) (q (q (q (q (q (q (w 0x25cc4f78f8385d6 0x3e1640388010f76 0x2ebe17881d9175d 0x39cc7c28ed705f6) (w 0x39ce29782790762 0x8d40d88e951d7d 0x14fc01b81771cce 0x19bc2e880090a82)) (q (w 0x173c5ef82e907fa 0xacc73784710a16 0x14c1318f5b1ef6 0x344a0d8c10709be) (w 0x1a8c5788d138a82 0x6c437182f115da 0x39bc2388bdf1ce6 0x9e426f826300a6))) (q (q (w 0x3d6c15981071ef6 0x233c32189488363 0x218446b88e31136 0x3a244fd85989293) (w 0x2df43f889b31556 0xc7459889491cdf 0x102c0e982f10652 0xef42828df30b96)) (q (w 0x137c13180530762 0x41c7bd82791556 0xef60d88f5b0566 0x25261d882fb1f01) (w 0x344a598ce6f1ef9 0xbc457681610286 0x3dec13c80531292 0xef42388bdf1eb6)))) (q (q (q (w 0x50e131810709be 0x252646d8a4111cd 0xa941c7812309b5 0x344e34a86331346) (w 0x9647be8f3f1292 0x14c1d882fb0682 0x142c05c852f1eb6 0x41c26f83bd08e2)) (q (w 0xa42e582b304c6 0x6c40a18f190892 0x3dec13c8053175e 0x41c1de847117be) (w 0x190c422414389be 0x36dc2cc81531086 0x1fc44d98aab1e3e 0x29a44674e6f96fa))) (q (q (w 0x39bc43088d71092 0xec417d83211cc6 0xacc13186e10a5e 0x50c08383bd1eb6) (w 0x3ab20a1c1b107e6 0xba42fa41b184f2 0x2f7c6fe42638a16 0x370c17942b397b2)) (q (w 0x3a1decf210a02 0xacc28082f304f6 0x50c26f810700a6 0x30400742b39456) (w 0x29a613c8ae487e7 0x50c08380530566 0x98e51682628567 0x3de435585010bd9))))) (q (q (q (q (w 0x6c2131c2630bdb 0x98a572cccd0a02 0x50c5158ae509be 0xace1598053020e) (w 0x41c51585430779 0x3c47ad82b300a6 0x2b942f6814309be 0x14c08381431456)) (q (w 0x14c5158ae504c6 0x50e0a184df020e 0x98e0a185c7077d 0x2f7c7bc8279175d) (w 0x9e470142b388e2 0x14c1598e8d1be6 0xace7b884df020e 0xef645a84d91055))) (q (q (w 0x1eec4c68ed71db1 0xbac37488131022 0x98c2f6caab1292 0xbec5fe852f0762) (w 0x98e0a182b31ee2 0xec443c8c0d1dad 0x2aac55b8eb705f6 0x2ff41318555006e)) (q (w 0x3dc42388bdf0286 0x348c08382b309be 0x50e26f8ef10286 0x2f7c0788bf1006d) (w 0x203c4d142638952 0x8d41c4863310ee 0x203a159c1990356 0x18cc1e389a31a26)))) (q (q (q (w 0x82c01584490d2a 0xb9c1778e850566 0xace2ea824f0762 0x73c1168ec90055) (w 0x11c63218872878f 0x203c26fc9a310e2 0x3822515c9491efa 0x25245158d130892)) (q (w 0xf1c17882fb1efa 0xec42ea824f0566 0x12a428580b900a6 0x50c1d083a304c6) (w 0xbec7048b308567 0x5940e7824b0416 0xacc1dd85cb0056 0xec42a0853f006e))) (q (q (w 0x98c05c852f001a 0x12a42858bdf0746 0x1a52159c1430742 0x388a515c46b08f2) (w 0x1ba4408898d09c2 0x252422486950c66 0xbc417d8ccb1efa 0x150401b824f078e)) (q (w 0x14bc02983b10baa 0x28ac01b4ae584e6 0xbc40e781f71663 0x2b941dd802b1996) (w 0x2e402982b304e6 0x142c5ef83a304c6 0xace0a183a10952 0x7dc178813f1ed5)))))) (q (q (q (q (q (w 0x82a09fc0371456 0xe8c09f824b078e 0xdc0bf8f6a95cb 0x16e2606c00d175f) (w 0x196c34a8d138446 0xac2248c0d1be7 0x5941d1839f15ca 0x16f41e14ae5801a)) (q (w 0x2f941a04c0d8566 0x196c60680290892 0x14c5728541006e 0x12a42858bdf0172) (w 0xacc2df81430742 0x3409f81e295cb 0xf1e11083c6827f 0x4fe1d182f1027e))) (q (q (w 0x37cc01b825b1455 0xc8c18d84491457 0x2b94139813f1996 0xe7c02982b30b7e) (w 0x12a428580b917be 0x50c1d083a304c6 0x73c709820a827f 0x2b96270886a8567)) (q (w 0x21ea35bc6b70d5d 0x3adc60588131f06 0x98c29783b11556 0x4fc0a183a10746) (w 0x30360e78f3297cb 0x39ec5a74df3863a 0xe226fec8770a5e 0x150401b8c0d0356)))) (q (q (q (w 0x2dcc4024e0384a6 0xbc25b9c8d711ba 0x380c0e78c0d12ee 0x14fc4758b729c07) (w 0x380c01583bb1cc6 0xdc2978eb700a6 0x380e1d880b90a82 0x380c173831b0d6d)) (q (w 0xbc235bc3a30952 0x37f41398e039996 0xf0c0e785c51d0e 0x150401b80530056) (w 0x3cfc4754dfd8762 0x37f41dd887b16e6 0x4fc5f28eb70d6e 0x2e45ef852f0762))) (q (q (w 0xe8c13184a90a16 0x297a09fc1430742 0x150c09f46b7861e 0xac19486e0827f) (w 0x12a428580b9027e 0x21c25f2c1430742 0x4fa6fec9a30c86 0x37f473c4e138dc2)) (q (w 0x14fc43b880f1d9e 0xeec70983210a5e 0x34ac1d1826317ca 0x37f60a183a1027e) (w 0x235c46e85fb16e5 0x1b841908a2a96e7 0x2f7c1cf8dfd0b7e 0x12a409f8ecb0746))))) (q (q (q (q (w 0x50c5f280290742 0x8a411685b89457 0x1a9c17881e31bfb 0x203c4ff4e138dc6) (w 0x5ec74d8b730b72 0x2f7c2a0853f006e 0xec429785d71a56 0x28ac2e78e130642)) (q (w 0x2f9401484a90776 0xe7c1d183a104c6 0x4fc0298143001a 0x94401b413f8a86) (w 0x227a4ffc541071a 0x2234473894905fe 0x287c01383c29293 0x12a41d0850b0016))) (q (q (w 0x275a515c143027e 0x172c4a4816306ee 0xec44ff8a2b0b7a 0x326478e852f001a) (w 0x287c06b802517be 0x98c254850b0016 0x50c09f83a10746 0x150471e437780a6)) (q (w 0x25241fd85709293 0x287c06b802706ee 0x12a4285813f0016 0xdde2a181430742) (w 0x142c5ef8c990dc1 0x12a4005813f06ee 0x12a428281430742 0x1ba209fc1430742)))) (q (q (q (w 0x3b2c2b8437788e2 0x21b468e87b687f7 0x2aac13288791d12 0x18cc52386e888e3) (w 0x94457586951d62 0x11c417849d79556 0x29044564a2b8682 0xbec43684d5114e)) (q (w 0x275c515827305e2 0x158c1e1802902c6 0x14bc00683b107f6 0x16ec29f85c90b8e) (w 0x14c62583a317e2 0x12a428580b9078e 0x150401b813f0742 0x20921e3c1430a8a))) (q (q (w 0x208a1fdc8a109c6 0x28ae26a89d789b2 0x1f9428543fb87f6 0x15142e383a10952) (w 0x348c0a1813f078e 0x25dc10543c7827e 0x9441c647e585ce 0x2dce606802a948f)) (q (w 0xbec5b94be59c12 0xec42e985ed0776 0x303651588b496e7 0x1d743db8b131d21) (w 0x48c6068577100a 0x9941e183b11cc2 0x5945b985c10d5e 0xe8c75b852f001a)))))))))) (q (q (q (q (q (w 0xbc40fc81629627 0x2c4c139831b19f2 0xe22589c00d0016 0x21125b9c2f10442) (w 0x237a67cc8051722 0x202476b88d914aa 0x33e43db87bd12e6 0x1af46b28b7305f6)) (q (w 0x14bc1d88b130d4e 0x2afc3984b139d6e 0x27bc3de88db0aee 0x1af45b94abf91ce) (w 0x3b5c17d8abf0d4e 0x27bc5d987bd1012 0xe8c1d88b1311ce 0x93456f85ec93df))) (q (q (w 0xec44f785c30592 0x89c68945ed8a5e 0x33e4402885c93df 0x204c56fc7bb157f) (w 0x338c4734b139d6e 0x9cc671cb13165e 0x338a67cc52f0d5e 0xe8c1d88cf90d66)) (q (w 0x338e2548c4b0a5e 0x3adc55582d11d61 0x17b467185cd0b86 0x2e41e3852f0762) (w 0x4fc625853f0a16 0xdc1d1826300a6 0x12a41d08bdf0a82 0xafc5b942638286)))) (q (q (q (w 0x201a168c2730636 0xeec5f243c795be 0x17b600681650ba6 0x150456fc545006d) (w 0x33e623c867499c7 0x287e50f80d70ae1 0x142a605caab1815 0x12a40058ecb143e)) (q (w 0x141413181430742 0x12a41d0813f1a46 0x50e50d813f8286 0x4fc27c8bf119c5) (w 0x11c20a1c1430746 0xec45fd82f50646 0x50c29f84fb00a6 0x92c34a865b045a))) (q (q (w 0x338c2af85230056 0x4fc22783c30b96 0x1b3c17d89fe84c7 0x1ba4408898d06fe) (w 0x15142978ef71d9a 0x18cc13185430a7e 0x14c1d8824b0d2a 0x157c67181430a1e)) (q (w 0x113c291802b0ac2 0x2fb445b424b827e 0x3abc76684d7116a 0xec42a1853f0496) (w 0x50c297813f0a1e 0x92e27088a48287 0x50e09f85210285 0x113c131c5c70785))))) (q (q (q (q (w 0x2042238c143027e 0x3b345558f831de6 0x338c1e18bf10b82 0x143c1d88a1b0746) (w 0x4fc27c852f089e 0x284a0a1c4710286 0x14840a144718d62 0x50e0298c4b027e)) (q (w 0xf0a27cce0905e9 0x197437e45618b82 0x9cc0fc8e0293ff 0x135c46b4a139dda) (w 0x13f45fd4a1f916a 0x25ac43d4bed8d5a 0x347607e8de49a27 0x3a6443c4e038066))) (q (q (w 0x21dc4c380891426 0x12a428689170b96 0xc8c704880e9427 0xdc35d82470566) (w 0x19bc779847b0fe2 0x13445098ed30ba2 0x143c02983b11812 0x2fc1e18ecb17c6)) (q (w 0xac6fd8aab0a1a 0xf0425481430a46 0x4fc2278ce1145a 0x1d4c75f42b39ed2) (w 0x30c07d856e9427 0x2c76582b31c27 0x50c2918a2d0a1a 0x4fc22783c10952)))) (w 0x567 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,222655534088210),(17,2988723862498156314652),(23,222656339492894),(33,129660319644891343849947155),(39,98416895131799),(40,1004420378809008279),(41,1062977619862528191),(45,11363487116369768685587),(56,8855247873136459685929),(61,968380583385489559),(63,544997684500004920),(76,57732997009081030029770888),(86,7018411948854286449054533474811925),(94,986394981894971547),(100,11363487116369768890393),(102,11806208975238511067165),(119,210015244001311),(120,71335294344912241560273103),(122,164382088986652),(131,8707912661913830965434),(135,67103463531815398217605270),(159,1062977619929817285),(161,1062977620131143877),(164,122060556214425),(167,3121467),(174,71333560148283137287602339),(176,98967523492005),(186,9150157052351189786665),(199,3992318001811002084079546990054010034137038866),(200,14056842373115293614154),(216,1058450378587398298),(227,69786640229296210093364611846129541170),(229,6369414459848786694579663816376346),(243,1342130966160039973),(246,11216124833512066236456),(247,126941897095516477280682037),(264,6491123774564741343056225133461536),(268,13909417057456738754619),(270,886454532439454422123831173156),(285,69792218600080628219829489914876510261),(289,98966986522773),(290,8892402629995650359469),(293,126457259958374),(303,594281343638898662748470952072),(305,1121528814004437189),(312,2435231455098773454866),(332,846777897163456660),(335,73751596254954231975674004),(337,71032583247640519694049452),(344,83571004350517),(345,628949711434256939467300102341),(360,9187347847901594689711),(364,107900798860221099312390203),(373,1080992568865448047),(384,132505916776608),(385,1387141124380196893),(387,31132865413871204544430121),(394,1711436585461260333),(396,22971952030670855738851356),(407,112163139592373),(414,1135019818925662394),(415,1135019818724311220),(422,1720444884026613839),(433,139650863194298),(434,131957302050973),(442,1148538315932745878),(443,1720503709039648862),(444,117661166936150),(445,1121523863517651121),(446,999913479439114425),(447,14020579443897663463516),(458,12175256455500821782597),(462,126034132625999394608021571),(468,1035952722691031239),(469,70730351792736862132076698),(474,69827377897575),(478,128657222991978),(483,14057472925446804701252),(484,31133049908326391303356434),(502,229253677752355),(503,208915598319661),(505,986394983572717723),(506,71334740848004541286244489),(508,532369834121964319396653621384),(509,14362935448),(518,345766766418777594156586245780629360230559),(539,1085496718383702214),(559,210015244394575),(568,1139547610761879745),(577,8707854108522142318788),(592,1878059874593038386),(617,70428452388231532109947030),(621,1117010368755073145),(623,8634112124237474676792),(627,72846377755878194171805856),(636,7527140881267734954138),(651,1139543212782231733),(669,4464539957285569806366),(688,1121524415823708357),(704,1720444882952609823),(711,495455339551465542),(726,8486367067297953923135),(749,310777513829957650),(751,1080956277935153192),(758,2676410689096478962145628034299633500889088156),(776,1139544862318362805),(777,1711436585125912645),(788,138554573168874),(789,9039976582034362949807),(823,1144046262788374758),(824,112161730027669),(836,22971509232241996432949276),(848,237501088940082),(859,309514631197443026666817732649),(864,1121530463137570985),(887,14093884489946221781051),(896,213859441066002),(897,1751936542488027170),(898,216058464321554),(899,9187577547976674386109),(900,218257487577106),(901,11363446580124026429460),(902,220457182003228),(903,11031558322930829582402),(904,4612194985665668808784),(905,572015983461122086),(906,3481897),(907,3547457),(908,231452701007907),(909,1720444884228071486),(910,213310356422684),(911,167680623869980),(912,217708402933788),(913,220457316237342),(914,222656205258780),(915,14351828126715143798802),(916,213860246470686),(917,3501636242490319922688932704070194952864702492),(918,217708537167902),(919,14499402079304820211730),(920,233103042428978),(921,224855362748446),(922,231453774987314),(923,3514649),(924,3219739),(928,3252517),(929,9039904515644164767898),(930,3350821),(931,8892389116999288766630),(932,3252519),(934,3350823),(935,1711436584052072507),(936,3547433),(937,122059750908057),(938,3219755),(940,7748766872050261587590893558546460),(942,486442641329258546),(944,3350833),(945,235302065684530),(946,3547451),(947,3383643),(949,1720444883556851791),(950,3449141),(951,4464382312605236477972),(952,1080956278068961333),(953,3547445),(954,1558297154291458074),(955,3416379),(957,3416411),(958,37782916801080429493321778),(959,2877980340513350729758),(961,131954281685163),(962,869295893421129864),(963,581901641568073349944506171554),(965,73753109108662251763941538),(966,229254751731762),(967,3219787),(969,3252551),(971,3187019),(972,3318091),(973,8892375605649576845480),(974,616566079247609641456335437986),(976,1765463285496799278),(978,3416405),(979,3449173),(980,1603340847884378153),(981,1071985919098699949),(983,17114734799),(984,1387144423317872681),(985,192969525542942),(986,73751264213560905136619668),(988,544994935116857380),(989,3449189),(990,3481957),(992,990906280116977816),(994,197370860912702),(995,3481959),(996,15504007314),(997,3416427),(999,3481963),(1002,11363757331797856657449),(1006,3481969),(1007,122060489285830),(1008,227055728476210),(1009,76171182144862937689981130),(1010,584364222429493580707906519195),(1011,37782916629923850497703956),(1012,4612194957624632320041),(1013,11364005089705376309304),(1014,70126220825230486562734242),(1017,563016481458847800),(1018,12483723315),(1022,9003069578141601644725),(1023,7121258451955640090760),(1025,206716306726965),(1026,195720318378052),(1030,3137905),(1031,136352328220729),(1140,73751559392991281612267577),(1141,14362935417),(1142,92367097438265),(1143,105564391546937),(1144,120410684539026),(1145,8560329705973257412771),(1146,8707723493685574607012),(1147,4464553463685533098037),(1148,3121509),(1149,11363739320698083385380),(1150,215509513912350),(1151,9187564030580252770440),(1152,68312389428000567644946627),(1153,9039890998249018392771),(1154,1040453574143393993),(1155,1711436585125814325),(1156,1711436585461358645),(1157,139104127639708),(1158,2988723862498156331038),(1159,314470926191660839755829436457),(1160,14020088505352482988085),(1161,22972025781610655768551442),(1162,1062978719374139562),(1163,10403119255),(1164,216059135492124),(1165,13135225826743652696132),(1166,8781708649255677542556),(1167,1139541013624758459),(1168,139103053766828),(1169,208915598762044),(1170,1099007517198532786),(1171,486447589735604274),(1172,5111781310923889613345396464828484),(1173,999920078253678739),(1174,1148548761293119647),(1175,9002880405514828939417),(1176,3088741),(1177,140203907596495),(1178,140201558532283),(1179,8191345281054270775475),(1180,139104597156043),(1181,1103486374928408746),(1182,8744747603266966757530),(1183,130305752391836),(1184,1630363545428901930),(1185,131405465510046),(1186,3383659),(1187,3121515),(1188,72543777415646953178988704),(1189,1630371791967707210),(1190,1121520566123536562),(1191,1121523314097201315),(1192,1630365194897940522),(1193,1071985917487964323),(1194,131404995747998),(1195,26374594578),(1196,1062978718233108643),(1197,195720318345252),(1198,195719647010852),(1199,3383655),(1200,11363757331797856657444),(1201,139104060186805),(1202,8523413693780588830886),(1203,118211459940511),(1204,136904768495797),(1205,105561639608379),(1206,8781713157805590405283),(1207,4464621033075992297528),(1208,544996034964029478),(1209,3383679),(1210,4686017990754640027704),(1211,102816351060133),(1212,37783101309035419548426281),(1213,136904768397481),(1214,4464364296557258113044),(1215,139101912703165),(1216,1148550412171329694),(1217,8892199941622528811161),(1218,140202162667670),(1219,132506050961568),(1220,272377942098592433878585532469),(1221,118211594150038),(1222,3416445),(1223,1139547610090717362),(1224,4685981960860928294960),(1225,8892199942722040438944),(1226,140202162528435),(1227,1720444884227965007),(1228,1603350194404778020),(1229,210015244378174),(1230,134705074331798),(1231,563016481458626613),(1232,27649843256),(1233,572023680512278584),(1234,3449209),(1235,16712007891),(1236,1040453574143320214),(1237,136905574195401),(1238,122059750940866),(1239,4686017992406457630776),(1240,139104396091548),(1241,3416421),(1242,14698602646),(1243,3416373),(1244,16711688373),(1245,160950945671164982053787009060),(1246,16711590041),(1247,886427939687426135477235540066),(1248,136905574195431),(1249,113262516822174),(1250,8781695141208057897161),(1251,140203236507855),(1252,140203236450511),(1253,1612358493171146790),(1254,544992184458739750),(1255,196819964190790),(1256,1612358493171146822),(1257,1603407919570575428),(1258,17114521790),(1259,109961364037704),(1260,1720444883556876367),(1261,139102986444981),(1262,8080529691030267969683),(1263,208915598811228),(1264,11585118262331840045082),(1265,28714792440736857998065692),(1266,8892199941622327484576),(1267,1711436585461309493),(1268,1711436585461358651),(1269,13208364209366475923529),(1270,73751411787513494880067732),(1271,1040455772025528495),(1272,136904768397465),(1273,230905831325788),(1274,140203907703006),(1275,3137917),(1276,210564866211932),(1277,1135006073419169829),(1278,27918278712),(1279,1148550411030487230),(1280,8892375605650315206863),(1281,118211393167510),(1282,70124486727690471777525896),(1283,1085497268139327663),(1284,71939646596776409353797790),(1285,9334921797192333541524),(1286,1121502420356219016),(1287,869287647083937928),(1288,869298093987979415),(1289,1117014767741567169),(1290,1139544860841746589),(1291,1139544862318354625),(1292,8892375605649106927791),(1293,14832672962),(1294,72846340961487381033451682),(1295,136355147071594),(1296,130307833176236),(1297,140202632339649),(1298,139103120662685),(1299,8781695141208057569443),(1300,1085495069048692899),(1301,13423018071),(1302,1663173),(1303,15532464787827211018276),(1304,1711436584052072501),(1305,208915598762076),(1306,1603350194404778057),(1307,23891632205),(1308,1612420065151172646),(1309,1612358492768493606),(1310,1607853793696514108),(1311,107605761626473150496022564),(1312,1035896640953155644),(1313,209464213651492),(1314,1612358492768493638),(1315,8892199942722308923552),(1316,131954818097264),(1317,70730351788226115544473747),(1318,195720318378020),(1319,139104597270716),(1320,17114579055),(1321,8080624266071344644251),(1322,1720444884228071518),(1323,13577312605488510672937),(1324,11584848046354197815322),(1325,140203907702974),(1326,107605761581434954997710884),(1327,29621376075439943899824169),(1328,3449191),(1329,4685981958111276613694),(1330,11363446580124630417433),(1331,195728975347780),(1332,1058450378654703779),(1333,1603340847884443689),(1334,4169446102448839639090),(1335,11363464596172608782377),(1336,563016480049299512),(1337,563016481123303480),(1338,209465488818270),(1339,210564866080828),(1340,855787295844245658),(1341,42207857228854686786719679103767298250),(1342,70729244834942009245311079),(1343,1711436584052023349),(1344,230905831194684),(1345,106663500767381),(1346,563010433741979690),(1347,70730351788226115544768659),(1348,1603343596931948585),(1349,1612349146651091017),(1350,1720444884026400827),(1351,8781695141208057520291),(1352,140203907670238),(1353,58337681405927365620793497),(1354,1062978719843696751),(1355,8117553791813754970268),(1356,77077802650516378510278814),(1357,140203505017054),(1358,1891580570220855356),(1359,15495828031249247068213),(1360,195724143591527),(1361,15532644931812305838116),(1362,13577312604387119996973),(1363,128656686538949),(1364,32644797429120939409686569),(1365,15705358435),(1366,140202162503839),(1367,1148536116305420462),(1368,17114710231),(1369,9408924972659376513193),(1370,140203907539151),(1371,140203907309743),(1372,999917328870662303),(1373,69521425950597087592202390),(1374,4169446090902021226537),(1375,13135135721761327120452),(1376,16980582632),(1377,8633941019887496151101),(1378,4949363559935925738530310989193362),(1379,923343489412317364),(1380,16980353196),(1381,1720480619295522875),(1382,4612194985665668546608),(1383,196819964190758),(1384,1085498365570457769),(1385,136902688047273),(1386,905331286368460871),(1387,905329639316201622),(1388,1099002568590942386),(1389,6789163017631221293095),(1390,999917328870744259),(1391,122610245025966),(1392,8744680039376146169992),(1393,1139515171880214698),(1394,1638521),(1395,210564866211900),(1396,7416419872882147139734),(1397,1121502422638174372),(1398,855787295844130979),(1399,1044949476249239623),(1400,12080996517),(1401,12080865429),(1402,1139547610761666747),(1403,8670825501939333480623),(1404,145689720143890),(1405,136904701313193),(1406,136905372475561),(1407,1085498367650930864),(1408,136904768495785),(1409,1711436585461702716),(1410,11363613216609780801565),(1411,586854307718535750471763902618),(1412,139104060145845),(1413,9335110951675620638893),(1414,132507057873052),(1415,1004406083547447455),(1416,71637525772793750729613466),(1417,115763945468106458602471492),(1418,7416419872882147139732),(1419,120960239009887),(1420,8560329699926614810820),(1421,544759813648946585956085104786),(1422,1085495068512084144),(1423,7121289990348714778777),(1424,38387564223372722646269993),(1425,120960239280281),(1426,7637875394953573073032),(1427,9298082356639026282652),(1428,109411956125732189210689610),(1429,9187383865151929393302),(1430,136902687924377),(1431,1720507014755377246),(1432,8892393615647422398622),(1433,1720480623255085150),(1434,1035950524204638402),(1435,8892402627248079315142),(1436,3023205),(1437,8670987650768714547362),(1438,72846562340430663319314588),(1439,1071983718196175011),(1440,8818561578617231671459),(1441,15704498285),(1442,92369178271801),(1443,71939757254703061325463715),(1444,1044957722989633672),(1445,8781713157803979694253),(1446,98967321780281),(1447,206720266993785),(1448,210568557691001),(1449,864790095776915513),(1450,126458199302230),(1451,229255087276082),(1452,76473561119662243826942147),(1453,136905573802137),(1454,1139541013624791229),(1455,139104597401793),(1456,1878054926186668085),(1457,1148549309102055482),(1458,1139544861915701441),(1459,136905574113481),(1460,27505866598602031528951835),(1461,206716306628649),(1462,38386272807148185243189276),(1463,7220852289221612606357741884391452),(1464,228706942304350),(1465,58337681405933413941526703),(1466,3505286745255513014302),(1467,13577312605486631624745),(1468,96718234826099057001693225),(1469,31132717844412317951049746),(1470,1693459025088544889),(1471,756688303839051797),(1472,26106028066),(1473,1612398076529352807),(1474,13171484235866900537385),(1475,107605761513880960587153444),(1476,11363739317399145783337),(1477,1657421977235603536),(1478,4685981960308554997801),(1479,1139544861915447452),(1480,1603340845535633449),(1481,13355938164155175510058),(1482,1630363545428926506),(1483,563009331411722281),(1484,8228117156068765073567),(1485,11363487114170745634845),(1486,1387141124581662749),(1487,1071986469458256035),(1488,128657222557782),(1489,8855491103255029473344),(1490,115461271246285942704291899),(1491,195720318099492),(1492,11585253370320728318002),(1493,11585406543835483824178),(1494,999920078253867035),(1495,69823805015464537247465630),(1496,1040449725517078678),(1497,139652339056723),(1498,139104932602009),(1499,102266125508775),(1500,26374463522),(1501,8781690634858913144998),(1502,8892402627248079429833),(1503,9372026982009962094644),(1504,8855473082259450224692),(1505,2878002849164699090972),(1506,4612100382032457539625),(1507,999917328870400153),(1508,195720653922377),(1509,1342132618984276011),(1510,8781636581767243186374),(1511,1342104577746755623),(1512,208915598368813),(1513,1603350193733214249),(1514,139102919516320),(1515,114859537981652103437107245),(1516,990912328102273171),(1517,990912328505049247),(1518,130305349746844),(1519,990912328639266975),(1520,1053954476615459010),(1521,128106796474565),(1522,71334150498142738969821340),(1523,1720444882952659003),(1524,231454110531634),(1525,1053947873505157184),(1526,8154447284909244899501),(1527,15532428756830967447572),(1528,1062978719843958959),(1529,105563317805113),(1530,71939609590682877617750162),(1531,1612349146650714147),(1532,1711436584052023325),(1533,855786745484386458),(1534,1121524415823651010),(1535,72544220132995625156960456),(1536,138551887888505),(1537,109964048670784),(1538,1603343594918682665),(1539,1878059875398467634),(1540,134705074331846),(1541,1896144101419352132),(1542,1053959973971886186),(1543,139103053553853),(1544,15704399981),(1545,5111761503278835184085114667237570),(1546,70728359125483854521466920),(1547,14967038126),(1548,1391674414445535273),(1549,138551887888471),(1550,8744621485983115149468),(1551,132505916743840),(1552,338961285152716275350657272241308573245592),(1553,1085495067035615368),(1554,139101912670389),(1555,138554371817629),(1556,195720250826797),(1557,864796144299262107),(1558,8818412966427202281632),(1559,4612172461069388365874),(1560,310772565826306066),(1561,140202632290491),(1562,75264229494198190269325506),(1563,616566079173800140566827647142),(1564,34156139193601260115107881),(1565,230905831325756),(1566,16712007859),(1567,89464679908407982143356964),(1568,136905573605529),(1569,26106159122),(1570,544994935116832809),(1571,869298094524989593),(1572,1062978720179380399),(1573,17114554558),(1574,9334921800491271078058),(1575,207265123156018),(1576,17114341535),(1577,14021128846211247677481),(1578,1751970081485447198),(1579,74962256307206961366515768),(1580,136905372541112),(1581,1891580569146892341),(1582,5111642646526182857584522764189850),(1583,1121530463137497257),(1584,12765709898993713627162),(1585,38388006868658302893932597),(1586,1144045709878091934),(1587,13208364209366475989071),(1588,208915598630972),(1589,1139513522209980564),(1590,17114710223),(1591,11806208974138999431207),(1592,11363464596172608692259),(1593,208922041360492),(1594,1878054926186618899),(1595,37783101322573157069398057),(1596,8191291223013254725784),(1597,1720444882751512638),(1598,314460346836166942910618894364),(1599,1720444883825385534),(1600,7121298997547902492832),(1601,1720444882751307807),(1602,3984960626420970070057),(1603,11363487114170745593876),(1604,208915598417965),(1605,1387139475112747028),(1606,14093884489945752018975),(1607,1148547113099509926),(1608,75262569062031781549850772),(1609,66801195160903945496641682),(1610,102266259726501),(1611,1040455772025438319),(1612,851282594758877330),(1613,1720444884026613847),(1614,626469296887544765651485155496),(1615,34155032438498081972142108),(1616,73752260351253334273065112),(1617,11363685296194319745077),(1618,113262516879511),(1619,13020602547),(1620,140203706032303),(1621,140203236270255),(1622,140202632290463),(1623,8781695141208057569449),(1624,132506051117257),(1625,1139544861915709621),(1626,1139544862318362811),(1627,1603413420014395445),(1628,139104597450939),(1629,132506655056073),(1630,130306960498860),(1631,1076489515302887537),(1632,8781618567368733704390),(1633,1878060973500547109),(1634,136901614280841),(1635,136904701288617),(1636,73753219672018809186042020),(1637,112162871140533),(1638,1062978718233223331),(1639,107212853936277),(1640,14130498728526183071792),(1641,1630365194897940554),(1642,102262970523709),(1643,1819479540909793314),(1644,2877899263074399174686),(1645,70126184003807081819349128),(1646,107605761446326966176481300),(1647,7896035213850658939016),(1648,15235383493),(1649,14967070894),(1650,208915598770267),(1651,563012082405703748),(1652,1711436585126027341),(1653,195721459228708),(1654,8080520683831013228691),(1655,1148531167496462510),(1656,11806407135271785529389),(1657,73751264213560904868102295),(1658,1058467972988494019),(1659,1657386792527847503),(1660,9372026984762365960366),(1661,64987548177061670326337688),(1662,1711436585125814331),(1663,1720444883556638767),(1664,11363464596172608667673),(1665,208915598376989),(1666,208915598417949),(1667,1099002567986733237),(1668,96717496956336108619628573),(1669,1139544862318485724),(1670,126457461932231),(1671,1747458785142210588),(1672,206716306726953),(1673,139650862145595),(1674,1720444882952658975),(1675,13691838661),(1676,4686036005154961473596),(1677,6973441285741746028606),(1678,8855437067760981762199),(1679,9187577533129911623826),(1680,1720571878760570927),(1681,139104932954332),(1682,963883583378350243),(1683,195720317820963),(1684,136905573703849),(1685,1139540462862295221),(1686,94569476980901),(1687,1711436585125765173),(1688,73751153519580715926364308),(1689,37782916625420250870333460),(1690,1085488469965807769),(1691,1139544860908855483),(1692,16442687608),(1693,131405465313438),(1694,72845197051658138817970329),(1695,70125113957525223174865049),(1696,140202632339607),(1697,17114767575),(1698,1044945627757691016),(1699,70126184003805981972119688),(1700,16712114300),(1701,1103503968926556361),(1702,8855513644349823500479),(1703,140203504681135),(1704,140203504943311),(1705,140203504885967),(1706,9298023808193998979221),(1707,195720318345284),(1708,102265051635863),(1709,1080966173539803194),(1710,1080969472074686528),(1711,864796144299262103),(1712,92363339276341),(1713,1053963822665654466),(1714,16712114228),(1715,9187564030580252786884),(1716,4058770141606545268804),(1717,495455339551580233),(1718,75264524646610817674453128),(1719,1121528813266215105),(1720,109963243085876),(1721,140203773452446),(1722,4686035996358868475963),(1723,4686036004055584088123),(1724,1004412131129745566),(1725,9039976580387847266495),(1726,1630414673927848043),(1727,70126220762172394527023240),(1728,4686036005156035239995),(1729,460568100962080125731371229236),(1730,72846562340429014454632609),(1731,864788446912536744),(1732,8855247873140889280564),(1733,1148539964596166830),(1734,8855437075457966178504),(1735,113262651097249),(1736,873787398823288983),(1737,9187383865151929393300),(1738,1103503969194582170),(1739,101716705083529),(1740,1040444774828761246),(1741,63475652987732343903125651),(1742,1085497818096574683),(1743,72846340961476385648656530),(1744,8670956118424228823199),(1745,1139540462862434497),(1746,109963243364404),(1747,117659824758836),(1748,8892199941622528843936),(1749,17114710209),(1750,140201558548671),(1751,7674750867053080813721),(1752,8892393607402762928297),(1753,15385620484349611114546),(1754,4612231013360290193464),(1755,8634112153374935605300),(1756,66196215737755668879589533),(1757,9039890987802718191773),(1758,990912328639176863),(1759,1103508917198708943),(1760,106665178718354),(1761,13020651699),(1762,9187550532427431878822),(1763,7637866384454172639403),(1764,119860459299015),(1765,9335151508813560635573),(1766,860289794953273506),(1767,16107151469),(1768,71335294344902343740719266),(1769,131402915176610),(1770,86871620378773),(1771,631421661544606689548570247354),(1772,9335124487216131555484),(1773,9187518994583979081924),(1774,1067454278904684692),(1775,140202162479256),(1776,1049460772458520736),(1777,9408888934516039090362),(1778,1080985970185666720),(1779,140202699612334),(1780,73753219599959565679304852),(1781,76473561020567107294044308),(1782,981888633220063378),(1783,4685796232327844858647966997840024),(1784,107605761603952953134563373),(1785,8707732500335073534116),(1786,71032472495102539003814066),(1787,74055377407511161772409019),(1788,32946032777861764011687964),(1789,8707921672961711890605),(1790,1040455772025512107),(1791,1085498917608079518),(1792,132507192090782),(1793,1080985969782677655),(1794,594283158614169680468738654371),(1795,139101912670395),(1796,112163139592379),(1797,140203236245679),(1798,139104060408019),(1799,1058459173606678686),(1800,7674750867053080805528),(1801,8191291219714585616530),(1802,14698569890),(1803,9335047916675610927277),(1804,604176401509337894539754832025),(1805,75263786650731685355159721),(1806,963885232645791938),(1807,8781690628810659405990),(1808,1080961229026295973),(1810,121506236637330),(1811,864795043109781656),(1812,1040449724778659998),(1813,37783101322573157069455401),(1814,68311208692245968312369315),(1815,72846562326909969168187560),(1816,132507192058014),(1817,131407411994782),(1818,9298212981914779746415),(1819,231462902145092),(1820,34156213169748530847621156),(1821,1085497266528575663),(1822,8855428060561995792544),(1823,8781690634858913095846),(1824,96718677547956825762471968),(1825,13423018105),(1826,8781690628808310538386),(1827,1040449724778561682),(1828,58337459986447837458366600),(1829,140203907334319),(1830,8818543584560760995990),(1831,4169459615445604016169),(1832,140203907670231),(1833,140202699579566),(1834,105014636109986),(1835,968387181260513431),(1836,6936804533563641110676),(1837,1022418282630906004),(1838,1860040527677186067),(1839,139104395632813),(1840,13758931104),(1842,1135033564565127261),(1843,14362566807),(1844,1144019871287533726),(1845,8080516175283046555797),(1846,8523323606392395554974),(1848,13135162773048992120900),(1850,604171565363310550058253123730),(1851,1058466873409683663),(1854,94905288791508336031121434),(1855,74962256307203669542961260),(1856,1099005316765728931),(1857,8523364151433291284626),(1860,881484038617951225741583335492),(1861,107603032057855374236033092),(1863,117660227100730),(1864,131955757547603),(1865,1612349146919657510),(1866,6789212551180748734600),(1867,13135216819544397938756),(1870,932350688801276062),(1871,8855274894738653503546),(1872,9002857884217955876921),(1873,990912328102305951),(1874,1062978719843868847),(1875,1693471120521756793),(1876,115461049885357058189426750),(1877,9298023806541174374463),(1879,76171477301774759427276868),(1880,139652339662974),(1881,594281949503797045160649211972),(1882,72543445194081598597414971),(1883,138554573144173),(1884,7896075759441444806792),(1885,206721072169081),(1886,136349643374679),(1887,16644751512),(1888,8781713157804248031390),(1889,1117010368755073144),(1890,71333560125763489681973411),(1891,15637995717),(1893,15638077637),(1894,9372081025201866506308),(1895,128656283213930),(1896,138552827412601),(1898,1607853793696292923),(1899,1711499815500619836),(1901,777501304935034428973220593690),(1902,56221839734562193939816584),(1903,73752002137368698985676948),(1904,76776087785508279439130748),(1905,968389381894348947),(1906,8707921659766834151599),(1907,4464382314254705270804),(1908,67103500542399335240056991),(1909,210572583870524),(1911,1148550411903025342),(1913,126039814934830801083924548),(1914,7084387462558729584693),(1915,138555109851260),(1916,9187577549076186013887),(1917,1071985367463542883),(1918,128657222738026),(1919,139651869827258),(1920,63475763668198435427893396),(1921,864790092890742843),(1922,39216992801523040988052408341697380498),(1923,140202632274095),(1924,9003006503005659103389),(1925,121510733381804),(1926,628946084324752197003370913966),(1927,1058448178758901927),(1928,140202431144134),(1929,1148538315932688542),(1930,4766925864395369621936667918368914),(1931,1099002567986790587),(1933,5111761502065297146961323725717552),(1934,8117553796212875280533),(1935,58035080926043300332159070),(1936,628946084214071732561583390922),(1937,7121298997547902509216),(1938,1085488469965807775),(1939,9298240003516906070080),(1940,131949919182951),(1941,1720507014486941790),(1942,1080981571736109168),(1943,851282596168188059),(1944,581900130373797246123438792862),(1946,106663500800151),(1947,72544183090872744565268586),(1948,8855274923878597517424),(1949,117660630065216),(1950,13577366650333441122352),(1951,120960977658058),(1952,105561236906025),(1953,1715989118658609273),(1954,114856808354493030586097756),(1955,864793395117137981),(1956,14020390289414376366172),(1957,117660227412026),(1958,616567890975906890394308411538),(1959,5152207462710470429897522471034939),(1960,93095774477390448622878779),(1961,1080966177231274111),(1962,1080962877890748475),(1963,1144046259231162536),(1964,231454446280772),(1966,140202498285776),(1967,131949919068267),(1968,126458199482470),(1969,63778437885496107359035550),(1970,990912328102273183),(1971,1753209),(1972,2031830),(1974,67405695067783848804106410),(1975,8080529691030267969695),(1977,8781690634857772048547),(1978,66196289538246061134823594),(1979,139648178307193),(1983,9408924974858399916207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2439461,get4 s2439461 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2439461 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27fc01b865f0df9 0x24a64948eae9c47 0x20245678a331195 0x16543db87bd12be) (w 0x1bfc0da863302d6 0x9cc16082f103ee 0x3afc4948ccb02be 0x3adc555802b1dee)) (q (w 0x37ec71185d11426 0x338428783b1017e 0x14341e183fd1d96 0x3c44291802b145a) (w 0x12a40a18be30566 0x14c09f844f0782 0x50c28685231c26 0x12a40058ecb145a))) (q (q (w 0xace09f844f0782 0x5ac11a82371e35 0xbac75987c30b46 0x3adc5558ecd1de6) (w 0xb442f642358cde 0x11ec01b81cf046a 0x2fc0158dfb0cde 0x14c1d8850d0a46)) (q (w 0x28b45f181430a1e 0xf042548ecb19c2 0xf0c15985cd04c6 0x384a11ac13f089e) (w 0x28b40a1850d0a46 0xf04254800b1d96 0x312c11a813f089e 0x14e09f852100a6)))) (q (q (q (w 0x3adc3658f59100d 0x148c0158dfb143e 0x16f425484cb1dee 0x28b467083c30782) (w 0x14c0a1850f0762 0x8d609f844f17c6 0x30c07d8ecb0add 0xe8428680dd0016)) (q (w 0x4fc11a81070952 0x30e09f85210286 0x12a401b80bf0a19 0x4fc2278560820f) (w 0x41a061c0530186 0x74c0e7800f07ba 0x4fe251850d0182 0x23620a1c2050681))) (q (q (w 0x7bc468423583de 0x1bac6db823518fe 0x1fbc4d289731d52 0xda11acb5316fa) (w 0xd4c52342638846 0x109c32985ee8567 0xff632a862a8743 0x147c78544239d4a)) (q (w 0x15867528af688f7 0x1baa2f6c2bd1c31 0x3a494c34316a2 0x1d0c17949039206) (w 0x2bb471647438d4e 0x11ec2b54a1f863a 0x1a9c5fd874295ef 0x2d460e082f08e87))))) (q (q (q (q (w 0x3044958bfb08f5 0x2e420e802a97c7 0x384e25485070a0a 0xeba70cc1230ad1) (w 0x27e43754e2387a6 0x17c4118867693f3 0x33340ef8145084e 0x17bc23b8f209c5b)) (q (w 0x398e2548429075e 0x137a676c27b19d9 0xca449044df96a6 0x24ce2aa89329cdf) (w 0xbda739c63910e1 0xa8c28486ad0bd6 0x37066768dc08bd7 0x21cc11d8175106d))) (q (q (w 0x26344b98867109e 0x2d3c3f887ef134a 0xc1413382de8477 0x1bac0e08a949cf3) (w 0x2a563bc881305be 0x141428685231ab1 0x1f7c2668d0d1cf7 0x135c45b4e858946)) (q (w 0x38ae17f8e2a9d0f 0x3a3601985450755 0x206274ccacb10cd 0x235274dc2b5056e) (w 0x722754c8cd1476 0x252c2f184630e1e 0xe4c21d81f10252 0x28ec5228a331246)))) (q (q (q (w 0x348467586e70c02 0x21cc43888791d12 0x8d455584df12d6 0x1fc43e5898d1366) (w 0x1fbc4b987f70f8e 0x35f4282412996fa 0x4a211aca330a1e 0x263411a412989d2)) (q (w 0x104c4a042358f96 0x1d543c78393179e 0xe4e3d085990c06 0xbec2f186ad16a1) (w 0x14bc4918601046a 0x2aac32189a31252 0x1fc43e5898d169a 0x54c67544df969e))) (q (q (w 0x26cc26f884310b6 0x8ee5a7823b0fe2 0x2dd226fc48f0ea5 0x1684375846301f2) (w 0x25cc3fb87c71346 0x159a387c6bb0fde 0x14fc122892988f6 0x18cc3874b51891e)) (q (w 0x1c3e27484bf16a2 0x1c543e3821d1dfa 0x54c35d85f90fee 0x217442282af188a) (w 0x8ee555823b1196 0x118c07c81750efd 0x8ec2ea477f98fe 0x1dfc522423b8252)))))) (q (q (q (q (q (w 0x1fbc0b787c712e6 0x1aec4d189710fee 0x212c71a8863055e 0xdac11d88d111b2) (w 0x54c1c941298252 0x86c2318175188a 0x322c0b9423b9852 0x28dc38e874b00c2)) (q (w 0x30a411d8729005e 0x8ee10d80f908c6 0x17842f28605179d 0xe4e39780030826) (w 0x1d543c78bb90f1a 0x1e845fb8347146e 0x13a411d883510a6 0x26dc4d98b531556))) (q (q (w 0x291423187f10f96 0x31fc10d86431e3e 0x1f1c51d87ef12e6 0xd4211dcb7d0fee) (w 0x1cbe0178b9d0f02 0x31fc07c821b13c6 0x26dc4b98c29146e 0x1aec3f887ef1366)) (q (w 0x268c52284631476 0x2d3a10dc643169a 0x213c10d87c70fee 0x32c210dc23b06d6) (w 0x1dfe297823b8a42 0x3ec06bc0d70249 0x1dfe3bf89a293c7 0xbec5a7c5210dc1)))) (q (q (q (w 0x1b9c29d80ef06de 0x1c5c3f7897309d2 0x191c32486bb0ff6 0x184186828c8c93) (w 0x1924376834b16de 0x26dc4d9877f0c8e 0x1aec3f789730fe2 0x210c1578153112a)) (q (w 0x240c01b464790b6 0x30449081cf03a6 0x1b84324c2f1017e 0x5d444183210e86) (w 0x268c375852f0686 0xabc35d87ef12e6 0xe0c2b6477f8d4e 0x148424786950dc2))) (q (q (w 0xbca481c6330a5e 0x220c19086e10c92 0x240c376834302ea 0x191c50b86a70efe) (w 0x1aec06187ef12e6 0x311415785f90c0a 0x175410d884310b6 0x31d20bac1291556)) (q (w 0x3e43d08b7b1772 0x1fc44d186eb08c6 0x16842d187ef12e6 0x1aec3fb87c717ee) (w 0x1f1c38a821d055e 0x26cc2cc83b30fee 0x54c15786bb0fe2 0x3bc186836e8437))))) (q (q (q (q (w 0x1f443e987290e4a 0x63a323ccf10c32 0x186400e8df104d6 0x63e15787290fa2) (w 0x192c0c7834b0c8d 0x1fbc4b989b70436 0x1c5410e87fb0e2e 0x311421e87f70f8e)) (q (w 0x1fc44d985990766 0x191e0a982af0d76 0x18438587030511 0x18643e887d30e4a) (w 0xc843704619855e 0x2e2449088850c93 0x191c44b861903ca 0x26dc2cc843d0766))) (q (q (w 0x17e435d87f11366 0x21146228153055e 0x1b240ba88cb10ba 0x4a6555867b0252) (w 0xe4a0bac45100a5 0x25021c9c78f0eaa 0x9bc16e8b7b072e 0x130c1cc83cc8c33)) (q (w 0x7245ca44c388c6 0x1e321c9c3930042 0x1e4c1a884c30c32 0x5bc017872d0f02) (w 0x186607c84630f96 0x2a3426183930f19 0x1cb430c87550f26 0x5b40b786430f42)))) (q (q (q (w 0x31fc07c84630f96 0x1fbc3e38973148a 0x25c44d187f10fee 0x190c13e84e90d76) (w 0x186667588788727 0x1792381ca3b0312 0xf34398839705ba 0x1e043c983510986)) (q (w 0x118c07c802f0e5a 0x104c3c7879085bb 0x25045c98397079a 0x118c26082dd042e) (w 0x274c25b8a3285bb 0xd464d9898d10f2 0x1edc3de894505b9 0x20445228c7f0e06))) (q (q (w 0xfac27483510f86 0xb7615a86431556 0x204c0c487bb0c31 0xb7432186e90e26) (w 0x1ad450b88688313 0xfac1c982b50312 0x4c43c641899556 0x1d2c3c981730986)) (q (w 0xd2407c802f0e5a 0x25cc5228c7f08c6 0x1fc43fb87ef0f8e 0xb7632186bb12e2) (w 0x4a42ea8189106d 0x18542ca412990e2 0xf342d241898772 0x159a002c00502da))))))) (q (q (q (q (q (q (w 0x263438785f918e6 0x33c43d4416d891e 0x4a6094887286a3 0x5b21c9cd0518f9) (w 0x7e4696416d8a7e 0xec453380528827 0x2d446ce856680a7 0xc5c68144c3891e)) (q (w 0x17962108454862f 0x3e42d084630a75 0x1fdc3e38d210dce 0x18662ba87ef12e6) (w 0x2082373c1ef109d 0x1b9c434470389ca 0x1fc44d2857502da 0x25cc3fb87c71a42))) (q (q (w 0x31d4384416d8fde 0xecc3c880051702 0x166448c871d0e42 0x1f1c4c68153062e) (w 0x26cc0c48bd30fee 0x5b2373c5750fe2 0x1b9c42b84c316a6 0x266c29783eb09ae)) (q (w 0x13a430c86eb0c66 0x22ea0b6c7ef12e6 0xecc261818f0a72 0x18cc325889d087a) (w 0x191c622821d0b32 0x218c4fd82af0436 0x14bc2ec867b02da 0x1fc44d98715136e)))) (q (q (q (w 0x5b62ba87f70f8e 0x26cc30a86131aad 0x3424367418f931a 0x1c5c3f8898d0626) (w 0x147c22a421b8ff6 0x3a309c61d0842 0x1f7c1eb83d31d82 0x2e7c48a800e8e17)) (q (w 0x47c2b5470f83ae 0x2094387847b0056 0x21c2fc870b1102 0x16940c3818b0b2e) (w 0xf401c8003079a 0x145c0878d0e4e 0x246438e82ff0f22 0xfac682837306de))) (q (q (w 0x26cc5e98575131a 0x14bc26188688007 0xac0908af6800b 0xe430f82448073) (w 0x144484039891e 0x1c5c3fc87370006 0x1fc43fb87c70ff6 0x14bc01c80f701da)) (q (w 0x14ec07780391e82 0x1bac4cd863309ae 0x348429784e90c32 0x1fbc4b987f70f8e) (w 0x123c30987f1031e 0x1627288308007 0x1c5c3f889b306a1 0x19c4150403d8ff6))))) (q (q (q (q (w 0x37dc17981d702c6 0x9cc66582f114d2 0x2b3a043c3431d56 0x21e207bc16f0c9a) (w 0x14c0b6827d0006 0x15d409487f11366 0x19546c740038baa 0x123c01c856f0ca6)) (q (w 0x5b428f856682db 0x123c0018d1110d2 0x20dc29781290baa 0x187406186128007) (w 0x8ec001887082df 0xe4a001c5d50a5e 0x218a0c5c98d031e 0x62c043c0870c8e))) (q (q (w 0x25cc2ec89d90dda 0x3dc2ba87f10fde 0x62e1b587f70f8e 0x1aec247816f0cf6) (w 0x2f4c043803c848b 0x5bc2ec867b048a 0x1aec3f889b3091e 0x37d201ec36b0aea)) (q (w 0x2ccc4298ccb04e6 0x5bc1f584bf0dce 0x1bb41a189d9091e 0x227479d87ef12e6) (w 0x5bc4d186330072 0xc01e86bb091e 0x21a01cc1290baa 0x1764376818b17a6)))) (q (q (q (w 0x1fc44d987ef12e6 0x19ec35d836b0aea 0x1b9c1978856807b 0x9446c2838d1176) (w 0xd0c26b8891006e 0x268c4ec86ed0c66 0xf435d87ef12e6 0xe429f85450a82)) (q (w 0x123c0b7800307d6 0x21a2001c1290baa 0xe6247816f02da 0xe401ec53f1ecd) (w 0x4a42ea8003056a 0xe628e8bf88007 0x21e4ec8b6d0dd9 0x96a001c003106d))) (q (q (w 0x1a542f882210402 0x15044bf86a31bfe 0x1b84685816f0a8a 0x186c290848f0476) (w 0x1ad461286e282db 0x62e22d85a082df 0x4a42ea816d0005 0x10a4711400390e2)) (q (w 0x7540ae41298b16 0xe001887682bb 0x5b632583cb0b41 0x201c0f783490725) (w 0x91613d8be28477 0xd462c68279168d 0x82a1c9c1dd006d 0xc8c12a81d702be)))))) (q (q (q (q (q (w 0xc2e58ae484ab 0x9cc6dc802a8007 0x116e05c850c8797 0xf2e1e584210be9) (w 0x9ec5f18d9b006d 0x14ee2108ccc8987 0x184e00780770999 0x82a30cc2c7188d)) (q (w 0x17c20acc15903aa 0x952323c1d10d46 0xc43b42558c3e 0x1b9e7048df48007) (w 0xda067c0cf0421 0x99c42b470b81f6 0x1ad4659470f9102 0xaec0af81b48e27))) (q (q (w 0x1cde004806a8e4f 0x26cc4db8b870f19 0x38241a9838c8eff 0x2c3432a8b4a8f03) (w 0x1e860e782f08f27 0x1ea62828a530a11 0x1f4612886551b09 0x1f823e9c40b0a11)) (q (w 0x8ac17947df84ce 0x1a9c6dd80b90ff3 0x25060868b989207 0x22ba4e9c27905ed) (w 0x135c45e4a1789c2 0xe001887a9467 0x1e34137826d0e01 0xf2a522c3b30962)))) (q (q (q (w 0x4ee0b1813b026e 0xf2e5c08e5d0e01 0x1b841c8811d1361 0x108e351842294a7) (w 0x299e45b83b51175 0x29a628f84890acd 0x3c3257bcc650fc5 0x16344ac8b9f1e2a)) (q (w 0x329c3098cc90012 0x2d1e0af84a30252 0x132a5a5cadd194d 0x2d46251856707ee) (w 0x20b25b7c80f0d75 0xc7944b8189ca 0x1fbc4b98f2a970f 0x2e4e0bb8e489713))) (q (q (w 0x2e1e4388b8710f1 0x147418c8a450e39 0x263436686cb03e2 0x4b43a08156948b) (w 0x34143c683110e42 0x2912096c98d0d9a 0x2e1c43d43118876 0x2d1c33889ec8e83)) (q (w 0x3cfc35a8421184a 0x14fc5a585210a0e 0x24fa4f6c2c10946 0xd0c5718d2b0172) (w 0x1f3c40a86eb1d32 0xbac205887319a6 0x3cfc4f68875127f 0x128c29f85210a0e))))) (q (q (q (q (w 0xa840ad800e93db 0x188c4858671016e 0x4a42108c2502de 0x14842838f3f0d6a) (w 0x24fc251853f1696 0x3cfc51689ed1702 0x128c29f85210a0e 0x1ad46e58cb28253)) (q (w 0xb7616e89a28ce3 0xc2e781290ba1 0x12242f241298e82 0x1a408f8b148bcb) (w 0x2e0c7b0493f8582 0x12244af84031d0e 0x57c2cb802b0f6e 0x334c77e49ed828e))) (q (q (w 0x3a6420588110f96 0xa6c43a8273152e 0x2f744f64a4585d6 0x1b8c2fc8a4502be) (w 0xfa2522c5210d6a 0x34c25a3c419083a 0x2cd42548a971e3a 0x11542fc89ed14d2)) (q (w 0x148435a8403168e 0x1224193893f002a 0x29146128175184a 0x5449f86711556) (w 0x173c2e88ebf0582 0x4a63a081290006 0x1ad40948331149d 0x14843a041298e82)))) (q (q (q (w 0x4a6094887682eb 0xd1c17e82671529 0x17d423986768ce3 0x188c3c182471bb2) (w 0x56429d802a848f 0x1b8c48a800f1b76 0x256c44385f919da 0x51c57881a711f6)) (q (w 0x91c105415990be 0x1084443802b03ae 0x1a8c3528a7b0ce2 0x1e0e44c890b0dc6) (w 0x10344438561006d 0x1a9c73180f10ce2 0x23ee37186a30d4a 0x2e42f5853f1d0d))) (q (q (w 0x266c3954915804a 0xbf45468ba50e57 0x23ec48a8887068e 0x5643c18027018e) (w 0x26dc3bb897300a6 0x1fc43f789a51366 0x217c2ba82ab0d76 0x56627488cd1132)) (q (w 0x1e0e3f789731d31 0x19dc2b0880f0d76 0x1a9c0788dd90c66 0x242c37186a30d4a) (w 0x368429f8cde81e3 0x1b8c2fa86a51b2a 0x28c06c858d004a 0x2b5433e4561823e)))))))) (q (q (q (q (q (q (q (w 0x26cc4af87d90b42 0x15d431c895b0f6e 0xaac17e8ee68cef 0x19dc44a885b1106) (w 0x39ac1e085610bf2 0x28c006813900b2 0x9c012811f02ce 0x51c57881ab01e2)) (q (w 0x5d40ac85cf002a 0xc2e887410252 0x82c0e8803681e3 0x1084015840d048e) (w 0x1a947318e7714f6 0x242c06186e30d46 0x240c1b38df68273 0x76c7824167804e))) (q (q (w 0x28c01b80631506 0x18e474c41db8142 0x216c3388882848f 0x26944b98247112a) (w 0x76c15286bb0fde 0x398c73b840d02ce 0x1b8c35186a50d4e 0x47c01380150186)) (q (w 0x14c4df41678272 0x1aea0edc5750c72 0x151466f82a51712 0x2e42f5852f0a7e) (w 0x91e08f8025002a 0x1f1c33e847d03b5 0x1fc43fb89b30fba 0x540948b6f0c72)))) (q (q (q (w 0x103600185cf0ba2 0x1643bb8ba901d5 0x99c35d876f0fe2 0x16b444182ab05fa) (w 0x91c206889510b6 0x4e408f81670bf2 0x173c2e8815901e2 0x5d409487410006)) (q (w 0x2e45888dba81e3 0x14bc5d641398d4a 0x99c5d282e10d52 0x381c4438671068e) (w 0x56644c82fb0bca 0x221c2b5852f1749 0x564485891f023e 0x26cc3bb897300a6))) (q (q (w 0x1aec3f887ef134a 0x226442f85750556 0x1d0400185cf119a 0x14e07881750252) (w 0x5665b786390f05 0x25cc546872b0dd9 0x1fbc03089b70eee 0x99c35d876f0fe2)) (q (w 0x216c2d688830556 0x381c0ac8167912a 0x1d0427480c30bca 0x3c417d81750252) (w 0x56600185cf00a6 0x17e448f840d02cd 0x4a43a084e902b2 0x14e02980f105f6))))) (q (q (q (q (w 0x3a078cb4f0e81 0x1c66b41598852 0xb7c020812f042a 0x272c4e883991db6) (w 0x204453087350eee 0xd1c1338a8d1026 0x18e42ba88611112 0x14e0298876800f)) (q (w 0x217c46a82ab05b9 0x4be17588cd1132 0x4a40298aab081a 0x173c2e8818507d6) (w 0xe520b3c5f90006 0x11fc2f0879f0f2e 0x1fc421a845d0f96 0x1fc35d896f1346))) (q (q (w 0x216c46582ab02eb 0x3c42fc8167112a 0x2aac09782eb09d2 0x173c1f5812900a6) (w 0x3c600185d1030a 0x2a342448e071109 0x26cc3e3897303b6 0x200c3f887f70fde)) (q (w 0x10342fd889710ba 0x4bc17580150e82 0xfac09480531556 0x173c07885d1030a) (w 0x17ec0ba40f18006 0x225442d88cb0556 0x4bc17584e901e2 0xfac09480531556)))) (q (q (q (w 0xc2e881850b9e 0x151466f405390ee 0x1484091856b17aa 0x2dc2078c2c7002a) (w 0x204c378412996c2 0x17440788052825f 0x14e3a080030b9e 0x2d42078c1d719d9)) (q (w 0x14c2908ebf0a7e 0xe00185cf0e82 0x149c48f81390dbd 0x1e643af40539216) (w 0xe001887a8273 0x19fa0b3c05d0bb5 0x1f7431e8acf041e 0x150c37b41758f8e))) (q (q (w 0x83e001865103b7 0x1bda10ac077001d 0x3c0c36642478aa2 0xe66090856c85bb) (w 0x2ae2206c5430a46 0x158678985518aa2 0x15844ea45e58df6 0xc47585618946)) (q (w 0x19c62478f5c8bd7 0x143c43c8f4306fd 0x15842f585cb0ce2 0x10b21bfc20f0006) (w 0x2b1c2828dbd04c6 0x1b6c37086a50d6a 0x1bdc37d86850cbe 0x197454c45eb9266)))))) (q (q (q (q (q (w 0x1f7a338c033006a 0x19de4508855092a 0x17aa2f2c4a30bc9 0xc1bf85430a42) (w 0x3434265420f841e 0xda1bfc4a30a0a 0x1bec1ae835f1266 0xc2a1820f0006)) (q (w 0xc64258812c841f 0x35621d81f101aa 0x1bf2096c65f1951 0x123c50943198686) (w 0x150c2b088eb0877 0x83e43b8003041e 0x362a1d0cb0d0741 0x13ec5fd45eb9bce))) (q (q (w 0x1bc6222850c8d0b 0x1bf2395c0ff06c1 0x22ea3a0c65f06b2 0x114c3d4476f89b2) (w 0x36bc75f4783804e 0x1e6612983868f2f 0x23ee15d815b0531 0x90248ace570999)) (q (w 0xbfc44c41398272 0x1b2c3678d5b0c16 0x1b3406a8d56937f 0x26cc4438d5b1332) (w 0x21f44848575131a 0x3564c689bf110e 0x355c67e8d2f0621 0x35443a860b1332)))) (q (q (q (w 0x3fc08480a081ab 0x26fa4f6ccdf0623 0x26344d9857501aa 0x375c01b40d58fe2) (w 0x8cc251855112aa 0x1bdc00145518df6 0x18a406187969427 0x1e5e333846d08ee)) (q (w 0xda06ac0d510e1 0x35437d823306b6 0x48c1b040d5830a 0x1bec119831113da) (w 0x1aec75f82a5002a 0x284c2a8879701aa 0xc10785cf0ba2 0x91e1238ed081ab))) (q (q (w 0x35412385511da1 0x109c3d540d58006 0x15462be8b28848f 0x292c28684450a0d) (w 0x11dc6eb45cf809a 0xcc01886728ba3 0x11cc1d7800e8f2f 0x15d442d49ed88ee)) (q (w 0x1a942f386da9427 0x19a438585070a12 0x14842b586f70cce 0x3a72385c0d50006) (w 0x353437d4a458066 0x1422525c50508e6 0x14845254a7b88e6 0x29ec6a64a4b8dee))))) (q (q (q (q (w 0x12ac52786fb1932 0x1bdc3cb8a4b0d4a 0x29944104a4b8a42 0x295c43e4a6590a6) (w 0x292a53dc8871072 0x83c00180d50e16 0x59e030816681ab 0x29642a880a50fa5)) (q (w 0x1a8439887650f9e 0x35443b420f84ce 0x15463338dac81ab 0x22ba385c0ff0add) (w 0x21923b2c8a70c86 0x135445247d39b6e 0x22f432188b494b3 0x2a5e1db8e8a952b))) (q (q (w 0x21fa54ccc1b1175 0x148c0364ab989aa 0xab61568a5e959f 0x15bc66f810909cd) (w 0x6c16581230142 0x21b2273c5c70b92 0x3a1456ac86b09aa 0x297a588c0d50b8e)) (q (w 0x224442b82a704ce 0x13544544b29907e 0x2d1e76a8a34966b 0x22325a7cf2910f5) (w 0x2c445a74b519d3e 0x21d43058710969f 0x15ac2b7850f08fa 0x18cc334836101fe)))) (q (q (q (w 0x2d3c62589b90dee 0x22da5b7cb1101aa 0x2d1c44f4b35966a 0x2d1e30583b5115e) (w 0x2dc64408d6b10fd 0x34a42e989bd1c21 0x1e5c6a6895508da 0x3543598c4b0dee)) (q (w 0x2dbc31480c3169e 0x22ba5a7c8791622 0x2a0c3da4b6f876e 0x13346a084ca9707) (w 0x2060408056970f 0x119c5c4c4410921 0xbac31a88da972b 0x2e7e36180d49733))) (q (q (w 0x3ce45d4c3b510f1 0x2f144264bad90f6 0x2ee67a988e7111a 0x2f1645e84d91065) (w 0x143c7a98bb910c9 0x2d3c5888bac9773 0x2f3e2298630975b 0x23823b7c76f1061)) (q (w 0x20044b98acb168e 0x2b2e54c8b511e92 0x2f4e46f863911cd 0x2f4c5a88b4710e9) (w 0xb245cf4acb9596 0x2eb42e68e851596 0x143c5a78b1101aa 0x3a441da8bb29597))))))) (q (q (q (q (q (q (w 0x2e7e79c88e0968f 0x3b845a883b51e9d 0xedc3ae4b9f973e 0xed430588af1766) (w 0x2f7659a8bd58aea 0x2c441bf8a990fea 0x20043684be3969e 0x35941338bdc97ef)) (q (w 0x2f767428a9916a2 0x2eb42e68acb17c5 0xbac2c74acb81aa 0x22ba5f1c8e11152) (w 0x2f8c1da8b990b1e 0x17345ee8aca9733 0x2b2e58880d5175a 0x20043dd8a350ced))) (q (q (w 0x182c2ba82dd100e 0x22a44c4885e8cef 0x15d444388b71d22 0x1cd454f88549313) (w 0x2a7e2ba849509aa 0x22841828a3d1469 0x1ea42878a9f10ae 0x362c239846d081a)) (q (w 0x1bec1ad83590fea 0x1bdc31989890c16 0x2dc45888b4f1596 0x1bdc31989890c16) (w 0x10365658b4f1622 0x35a24c4ca511311 0x220443f83b714a2 0x10344c4860b0cee)))) (q (q (q (w 0x2a645658b4f1622 0x213c5358836881b 0x21b424a87e10f6e 0x21d430585750b9a) (w 0x103443c80d50fea 0x2b2c2f28b4f1622 0x37940198cde881b 0x21c233bc1230596)) (q (w 0x124035440d881a 0x28d607f8de49313 0x145c36f4a3d806e 0x1ac472f89211a46) (w 0x29462fd8b208a2f 0x81c6ee89890535 0x11345ed87829313 0x293c6918c25088e))) (q (q (w 0x3543c1c6b10a42 0x1ac45b24a9f881a 0x11345ed87a89597 0x148450a897f1272) (w 0x3842b547a9949e 0x348c10487a90676 0x1ac454f8521149e 0x15b206ac0d5081a)) (q (w 0x3841d5850908ce 0x81c36e40db81b6 0x20d452b88528757 0x28562fd885c881b) (w 0x224441f8e4f1169 0xc1452f4a9f90ae 0x2c4606a86c694bf 0x2c8644784e31041))))) (q (q (q (q (w 0x1aa5a7c2cd0d89 0x204206cc04701b2 0x12545f38b6596c2 0x2eb65f781ee96e3) (w 0x13325edc2a900be 0x13644104bdd922e 0x12d46734be39122 0x201c30587350fce)) (q (w 0x15d47818a7f10ea 0x352435f44b58fea 0x2fe6156883e97df 0x3fc2b7848f1455) (w 0x312c37b865f06c2 0x1a5c30f86789837 0xcc0188c210d32 0x159c071847b024a))) (q (q (w 0x28ac33cc48f0ade 0x35b260dc0d51836 0x123c4c38567012e 0x261c26a886a930f) (w 0x260260dc0d51836 0x312c37b893301fe 0x308624786790ade 0x209461084e31141)) (q (w 0x2ca44504c2181aa 0x308416282cd130e 0x15d460d889105fe 0x2ca64388b1101aa) (w 0x306e44084d9103d 0x1fd441c86b710fd 0xb14166898710a2 0x220c43e85751836)))) (q (q (q (w 0x2c4415280d51652 0x2ca626c88288d6f 0x159c07180fd0249 0x123c60dc9870ade) (w 0x1adc25184cd1d0a 0x20fa35bcb1101aa 0x28ac450885714be 0x28ac4594a5f8aea)) (q (w 0x297c51588809843 0xb2c74287f51842 0x1adc6b782bf0592 0xb7235bcb11054a) (w 0x1cd44038a5f9b9e 0x1afa588c4950fea 0x3545888c738d66 0x2c4643685750d6e))) (q (q (w 0x2f6e17f826717b5 0x1b1a588cb1110e1 0x2c444334c75859a 0x31f624280369623) (w 0x312c656835906fa 0xb247ab8c7f8d8e 0x1adc06a86c7057e 0x11b46c54c999622)) (q (w 0x312c37b835906fa 0xb2c3fa8f2d17aa 0x35464c86c7057e 0x3d4a5eacb110d6e) (w 0x1b1c46982bf0592 0x1b1a63fc0d518fe 0x31fc5154c998596 0x326435b8bd51166)))))) (q (q (q (q (q (w 0x12d2588c0d51622 0x2cb448b85070a1e 0x35946a182a5173e 0x35435f86c70d66) (w 0x2c4425184cd0d6e 0x12d65888e8510e2 0x12d44418d4116a1 0x1adc25184cb099a)) (q (w 0x2ee428344b59622 0x1b1c15282c9122e 0x179425a8c991372 0x1adc58884a3099a) (w 0x3545f744b581aa 0x261c33c44b5896a 0x306c36345e58d8e 0x32542fa4679891e))) (q (q (w 0xd1c5ed46b797e2 0x15b406b8508930f 0xa1c3ef876881af 0x2b1c06d833a9623) (w 0x293c69182090f52 0x36e35885210f06 0x1e323c1c4470c59 0x2b0425a47a99556)) (q (w 0x31bc2d144b581aa 0x5c42d14b518c7a 0xb1c69f41718c7a 0x2e7e1048cbc8c7b) (w 0x3cba028c4c700a1 0x10c41ca44c785ce 0x2ee601a8dc6872b 0x2cf226dc6b909b5)))) (q (q (q (w 0x123c6b34b3d8b1a 0x2f6e1338e7c97ab 0x1e4a393c2530e4d 0x1ab45a54793804a) (w 0x2fbe1338d329697 0x3ba23f6c00d0fd9 0xd4c1684c1b821a 0x5c62bf817085a3)) (q (w 0x2c1a038c27d00e1 0xa46f5457f84e6 0x1b6636c8c9c960f 0x3d32637c1df1c09) (w 0x40c76e4c7f8d66 0x287e13c8a1e992b 0x32625b9c35316e5 0x3d9458d44e789ce))) (q (q (w 0x130e06084c29637 0x17dc75284471b91 0x270c2dc80370456 0x16142a686f9021a) (w 0x327633086f70a86 0x1ad472f8ac90c21 0x318624b8c608c23 0x2bd2583c6b5160d)) (q (w 0x5544ad46d98db2 0x123c5774ca98c1e 0x5ac30588dd0b4a 0x51c42480150376) (w 0xa2c45582a5054e 0x1d3c25c84d5050e 0x1f1c064882f0d9a 0x1f8439888010ed2))))) (q (q (q (q (w 0x22e424a88cf01aa 0x238c44d82fd04ce 0x233c2ba84b51112 0x32c445540d5896a) (w 0x239225cc52109aa 0x17ec525820f068e 0x148444488cf0bb2 0x1c4003420f91ba)) (q (w 0x237444482fd04fa 0x1c608c856a800f 0x19a433380371d7e 0x235c00388e503b6) (w 0x125446784b9041e 0x148425a889b1172 0x12d4467857501aa 0x135421d88aa800f))) (q (q (w 0x12dc36840d59172 0x35446e860b0b2a 0xc143f087b71002 0x99c45c849511c6) (w 0x14840a48ebc81ab 0x12d444488b901aa 0xe1434c4007800e 0x76e23686f681ab)) (q (w 0x12d44678575000d 0x83e2e48690800f 0x227445d8b7111cd 0x12e6154881c8877) (w 0x2e922d2c4b3050d 0xb2c62c488996ca 0x233e1ac8d4e9173 0x22ba107c24f041d)))) (q (q (q (w 0x281a525c88f17ce 0x2382503c5c7091e 0x292c50388890c16 0x135416e80370bf2) (w 0x1f843c688011022 0x1254133827d0876 0x22261528aa88877 0xa2c390812b0e11)) (q (w 0x12642598bd705be 0x1cd44c687770936 0x2f9c40988110eda 0xd1c17e851b0a3a) (w 0x22f444888bb1aea 0x316221dc2670876 0x3562478c1f01aa 0x17e406a8087115d))) (q (q (w 0x34bc1f7850f0a36 0x20044088a7f062e 0x125426a87e10f1a 0x222441f40d584ce) (w 0x281c57e8c590bf2 0x228457e8bf88933 0x35401b88250932 0x228206ac30504ce)) (q (w 0x28ac412883f055a 0x99c06a85c90b8e 0x6c66f40d5860a 0xb2c45c85c9055b) (w 0x336a24ccc990246 0x123c57e849b802e 0x10ec24c80d49113 0x182c04388e081ab))))))))) (q (q (q (q (q (q (q (q (w 0xc5c69783ef0a36 0x1e34400881114fe 0x3541338b470fc2 0x15142a085430a5e) (w 0x12642e38888810f 0x1c043887881ab 0x22bc3b286ee810f 0x1e3440884d5111e)) (q (w 0x302c409443b892a 0x2a541a383b70de6 0x10ec45e88911142 0x17e4133861b183e) (w 0x348c104833b01c2 0x1ac429086df04fa 0x21d431c86f28877 0x1e34408887b1a26))) (q (q (w 0x3244124a2b84ce 0x1dc44098d930eda 0x3a4444886390dde 0x99c5158bb3092a) (w 0x384072843b1c7a 0xbec13e8ac70676 0x348c35886df0412 0x1134383443b8a42)) (q (w 0x1b7c21d86ef92fe 0x21c35885211a46 0x1c2a185410a5e 0x10ee3fa8734810f) (w 0x281c2fc8907100e 0x3a7c43e888b04fa 0x2f0a383cab91116 0x1654654816d191a)))) (q (q (q (w 0x1f5c3dd8a6112e6 0x11f431c867d0fb6 0x223460f8571110e 0x31c0708ab90bf2) (w 0x348c36f82090676 0x21f438386b10a42 0x5b6106888d04fa 0x2ae444580d51d3d)) (q (w 0x1bbc52747079102 0x11c6358852108e2 0x223401b816d0e0e 0x151404388811d1e) (w 0x21e00385430a82 0x22520b6c5c918e9 0x18fc5b646ef97ce 0xc5c18a86ed087e))) (q (q (w 0x233469781290d9e 0x1f844008b611022 0x220c18288d304ce 0x4a424c8b288253) (w 0x2342094c8b3092a 0x2044377812908e2 0x220c469849516c2 0x151429780871166)) (q (w 0x2f2a043c0070a86 0x2f5c73c87250eae 0x1474408898d0eee 0x35d46bb86ed0a36) (w 0x2254468820d0b5a 0x14bc2ba803711a6 0x1a742a185410a8a 0x1ac46858aaa8253))))) (q (q (q (q (w 0x20a45968e3c841b 0x1dc4409876d0192 0x15d44698895174a 0x2b1c19d80e1041a) (w 0x293c69182fb0412 0x9f409486b10a42 0x1a742a185410a5e 0x8361648ad28253)) (q (w 0x296446980d50ee2 0x151409485751166 0x220a094c5430a82 0x1c04381290aea) (w 0x6ec1118182800f 0x154437b4087837e 0x281c6b841298df6 0x35dc1da85f910be))) (q (q (w 0x342c5e041bb90a6 0x204a18ac8650fa6 0x148418a86f30876 0x14bc6b281bb10c6) (w 0x15142a0803710b6 0x150c4328347092a 0x284c42b8853096a 0x17e4503886a8377)) (q (w 0xdc43c8d7709aa 0x1514297887b10d2 0xc5625a85430a82 0xc5443a8ba910f5) (w 0xc5643684b50a86 0xf1441b8daf0f81 0x21a44358a63121e 0x21b443a84d51a26)))) (q (q (q (w 0x1144226887b05d6 0x1c4c2fc8365184a 0x145c2908d230dbe 0x150c2978d65062a) (w 0x219c43881bb096a 0xc5679488788377 0xcee213845b0741 0x149c70389b10db9)) (q (w 0x18aa1d0ccb50a4a 0x41a21dc35d0cd2 0x17345a7445b8852 0x1b6c73786dc88e3) (w 0x14765c28a6a8a2f 0x1bea293c5570df5 0x155e2ab855186be 0x27a377c0b905f1))) (q (q (w 0x2fec0f147079cce 0x24d429380368fa7 0x24f2293cab71266 0x33b2487c631179e) (w 0x24ce2098163040a 0x15e032807500ad 0x145a49ece1b0db1 0x11441e1405380a6)) (q (w 0x243e104890e9427 0x6f21a0c2090681 0x8140b44a2b844e 0x245e48b850c9497) (w 0x21d21bbc37710e1 0x217a52cc8730bf6 0x393c41b4a15942a 0x213c439886910ea)))))) (q (q (q (q (q (w 0x351254ac2eb14c7 0x212a55cc4050746 0x218c44e88df1c9e 0x358c2834ad391b2) (w 0x12bc1434aef8a1a 0x13346868916895f 0x133a48bc4a30996 0x89c12d4b4780ee)) (q (w 0xbda5b2c6990d1e 0x2dc605c87f98ff2 0x34da5a7c5c9169d 0x17da36cc6b10db2) (w 0x943184b858462 0x36244314ba9804e 0x159a42dc85b10ca 0x293c28b8e07089a))) (q (q (w 0x110474645178a42 0xcc22d4bc18ad2 0x6c4007445b8062 0x2f0e22d80bf048a) (w 0xc5643d831510e1 0xcc7518bff0ad1 0x31bc17b4bd781fe 0x2fc5e08f6497f3)) (q (w 0x2ffe28b83149783 0x21c2605c0ef06dd 0x2e7c6fd4c599e52 0x32ce2148cf508f6) (w 0x20b265ac47b0545 0x22ca65ec829076a 0x32f426c8a6794ce 0x135626a88a69993)))) (q (q (q (w 0x335e62085d30d7d 0x3ae2450c9d71141 0x6cc1c749d78596 0xb2c0918cdf0ba6) (w 0x136465e4ced9932 0x2a647588a6719da 0x926124878099db 0x1c0dd89b9109d)) (q (w 0x33c611286968377 0xbc40dc80b90285 0xd41168d3b05f2 0xd043d04cf58062) (w 0x340e23d8e128f43 0x22544488d6b111d 0x22b427188309a0b 0x34a616786c29a13))) (q (q (w 0x35e06b852318f1 0xddc40987bb152d 0x2b9c3764c7990d6 0x31fa696c2fb15cf) (w 0xbc405c80c10826 0x1352698c27314f2 0x21ac1db886d1482 0x2e7c223850889ab)) (q (w 0x275a520cccb05ca 0x3082273c4e70a8a 0x27ac4364d338c86 0x308454b87b712be) (w 0xef24f5caab10d6 0x27ae43d89eb1a66 0x2772377c6ef0285 0x15145e149dd84f6))))) (q (q (q (q (w 0x381c24487c09843 0x34ce29086df0656 0x12141e882631799 0xf46699831484c7) (w 0x14c5968a9510f5 0x2b541e8831515aa 0x2a566e087f887a3 0x2f062a280ff1781)) (q (w 0x22744258a5111b1 0x178a5e6c8e711be 0xc9c36f45e38afa 0xf461e883150a42) (w 0x6bc01b86550d2d 0x33c41b346558b8e 0xd041784cf198ca 0x1a5c34c822d184e))) (q (q (w 0x6be2e381af006e 0xf4656a89ab07a1 0x332643c8cc910f5 0x83436c86c30596) (w 0x20c2699cad507a2 0x98c01b4d3f997a 0xac50f8df3001e 0x2dc4015426395e2)) (q (w 0x12242b18e090492 0x83464c849a8493 0x15042428ef88937 0x34cc1aa8353006e) (w 0x35ba578c3d115aa 0x22e42e388890a82 0x6ec56a83d115e2 0x163c46841bb8d72)))) (q (q (q (w 0xf464738e35115a 0xf4462c8b9911a5 0x2ffc25a43d19d6e 0x17ca2c7c1bb0a7e) (w 0x1aba444ce01161a 0x1a2c34683a90fca 0x245c047856f090e 0x172423d850d027e)) (q (w 0x1afc361837f1a1a 0x128c26684cb1356 0x14fc25a858f0a7e 0x1ac418a41bb8376) (w 0xb3474a43a98376 0x147c151458f802a 0x38b400742a38052 0x37d465983410286))) (q (q (w 0x1a8c3a182450172 0x1a2e35282a30d4e 0x346a3f2c6331a31 0x141c17b83430a1e) (w 0x21ec01b80bf1786 0x108c2f8863310f2 0xcec65a81d70c3e 0x1ac435386a50d46)) (q (w 0x1792578c3a90376 0x1d9445245e58b8e 0x2bfc3d0862e8ecb 0x1e861278cf50d22) (w 0x21e4434830f09a9 0x35943588af10bca 0x36ea26ac3a90376 0x2c343b7887b1a5a))))))) (q (q (q (q (q (q (w 0x108c0ee83430bf2 0x309c10745e587fa 0x1ac43538cf50f42 0x1e8612785c90d66) (w 0x6e410782070c5d 0x33c47348c65091a 0xdc12785e50f42 0x1ac42e4816d0032)) (q (w 0x150429783a90376 0x240a0dcc4d50a8a 0x17e45868ae705f6 0x31e41fe84230686) (w 0x6e4671887910f6 0xea40dd86b30d62 0x6ba0dcc4d50a5e 0x6be2e38cf10caa))) (q (q (w 0x25c60f868508f5 0x336c67881af059e 0x6e42e3848f0d8e 0xea426a85410a8a) (w 0x6ec35986b10d4e 0x1ac457e8314835f 0x1b9a0dcc1bb035e 0x83e35386a50546)) (q (w 0x108c127c355006d 0xcec65a861f041e 0x21e41d484e713d6 0x1a9435181b90036) (w 0x6ec0d786b30d62 0x19bc31482628373 0x83c17880bf0172 0x1a9c3518743048a)))) (q (q (q (w 0x48c664420f9c12 0xdc242856f04c7 0x29a4107835506a6 0x1acc35881b91ade) (w 0x27aa0dcc1bb035e 0x126443c803707fa 0x1acc3588ced15fa 0xcec1a980368677)) (q (w 0x147c13185708677 0x126c35e8b731c12 0xcec06a80370492 0x6bc0dc85410a8a) (w 0x3560dd86b10d4e 0x2a5c45287650b41 0x1b3c40387bb14c2 0x2bdc34541af9556))) (q (q (w 0x143405f86a307a2 0xc3c43441b98d4a 0x222443c81af0493 0x2fc48b81b902da) (w 0x148c23d850d027e 0xdfc686850f0a3e 0xf143598d650d62 0x6ec352853f0996)) (q (w 0x4243a141af81aa 0x171c33c41b9817e 0x1a9426681af0752 0x6be0dd80d50a7e) (w 0xdc09184690add 0x4fc1788353122e 0x343428f847b1c12 0x13340dc86a706fe))))) (q (q (q (q (w 0x83a09fc53f0d4a 0x35bc534803706a6 0x6e40d7813f1a96 0x35429f84cb099a) (w 0x6ec35986b10d4a 0x1c29f84b481ab 0x1ae40dd8d6501aa 0x35616286c2800f)) (q (w 0x24d4239846d01ad 0x35e2a186f706be 0x3adc5558a430da5 0x30cc66b80d6827f) (w 0x1c2a184b51896 0x1c2a184b50a4e 0x49404b840281af 0x15bc31485230186))) (q (q (w 0x24d424286670ace 0x35c35f86c30b8e 0x1bdc4aa8c330a2e 0x150c25a8c4b06be) (w 0x8dc76240d7800e 0x1c5c72083711ac2 0xf0c4f689111016 0xbb41728111061e)) (q (w 0x143c28f847b0182 0x1414286856f1a0a 0x11cc2368eb70c52 0x30cc2b089350cce) (w 0x18cc25a8c4b0686 0x1a9435185430dee 0x35c6a48d650d62 0xc3c09f41af800e)))) (q (q (q (w 0x984105814710d2 0x399c17289e30b1e 0x143c23d80c105da 0x159c2b786290a1a) (w 0x24d4242866708e6 0xd746198561035e 0x150c25a8c4b0dee 0x1acc6b286b10d4a)) (q (w 0x35e00380d71a92 0x1c2a184b50a4e 0x16cc23b85b4800f 0x11cc23785b0827f) (w 0xf944a7800e835f 0x16d469d85b08373 0x2fd409e8f6e8377 0x4f47ba420f8b72))) (q (q (w 0x1e72130c5b302fa 0xf543f642638cea 0xd44332803685cb 0x16c4118867485db) (w 0x312401b433b8b6a 0x138c41943719786 0x2e9c453437f915e 0xf4672384ca8753)) (q (w 0x132a1fec1431cd9 0x1ac469b449987c6 0x1ac436086d8896b 0x139e139894c89ab) (w 0x376a293c3df1201 0x1ac41d0456187b2 0x6ec1d2800e8743 0x16862828507017e)))))) (q (q (q (q (q (w 0x1796255827b131d 0x19d2317cf5f14c5 0x25542d946558466 0x213233cc1bb1386) (w 0x2a1a342c89f16f2 0x11bc3ce468b8de2 0x1b9e0e982f68da7 0x9e429289211c0e)) (q (w 0x109c33189528a4b 0x1d960138b268de3 0x1a2e060868b1255 0x21ea28bc6b10a2d) (w 0x2cac54c87a19a32 0x182c61c47ed82fe 0x2226470889f109a 0x2cac480cd391a32))) (q (q (w 0x18cc3f685b507ca 0x1abc17d891d1aca 0x9ec078850f00de 0x130c1a1810901fe) (w 0x116c610800f1836 0x940eb86b90062 0x145c70a84e7196a 0x19943f1445b800e)) (q (w 0x130e0078429006e 0x116a3f1c679048a 0x30840848355136a 0x1c70a82a30fc6) (w 0x1c2c610445b8a2e 0xdc5cf8c488fc7 0x1f8c261892b01e2 0x145c1518cb50922)))) (q (q (q (w 0x3854003845b0b82 0xdc41038e6c81e3 0x5e448042a39786 0x24741028633028a) (w 0x141c17b850f05f6 0xd0c33c8355017e 0x3a040128d650546 0x9e400386b9196a)) (q (w 0xbb2151c0f103be 0x2fc5fc42ed9786 0x77c13c82ed0cf2 0x116e77586ea86e3) (w 0x1f8e68484c390f6 0x1f8c5eb8acf0135 0xd0c00381b90036 0x1dba3f1c0ff0212))) (q (q (w 0x2222261cb2b0986 0x116c43247ed88b6 0x1f8c26188790fda 0x4241a1800d0012) (w 0x116e003867901fe 0x116c520853b1995 0xbdc17d83710c66 0x128c33c8355017e)) (q (w 0xbb40ef82790546 0xa8e003851701e2 0xdc73682071891 0xbb465a8de501fe) (w 0xc8c09d43718b82 0x16ac3f181451482 0xbdc17d8c6f0c66 0x9e40068009017e))))) (q (q (q (q (w 0x170c28b82ed03be 0xa8c1b884a30b82 0x2fd209dc00701e2 0xf9409d80370cca) (w 0xa8c2e083710946 0x1c0788009001a 0x4ee31b88a681e3 0x2afc1db88af1152)) (q (w 0x1b3c40387bb0547 0x1abc176ca631a72 0x82c6f982fb098e 0x5ec75b862902ca) (w 0xc427386b90446 0xb3400c4323839e 0x298c1138cf5036e 0xc427384c70286))) (q (q (w 0x50e00385b30c66 0x201c3b68285109d 0x21521b8c8790d9e 0x116e42f885d1792) (w 0x1eec3b68a65061e 0xdc43b786cb100e 0x310400c81bd054a 0x1a9c132814702ca)) (q (w 0x139c0a182f10416 0x73c291850f1c2a 0x1c2d9822708f6 0x50e28b86291d6e) (w 0x37cc7048e1b02c9 0x19e419186290286 0x11ec083850d0062 0xe941ea850f0a3e)))) (q (q (q (w 0x1a2c723800f0b42 0x1c70a833b09ce 0xbb20a1c0f10a2e 0x1ae435785670a1e) (w 0xbec0788eb70b86 0x145c27387650922 0x21ca176c0070b82 0x1eec3e782a31296)) (q (w 0x21e436788071012 0x24dc286850f0816 0x170c17d82ed05ce 0x139c0788eb70b82) (w 0xda151c517000e 0xb9e3a187f901fe 0xb9c579870713c5 0x6c35786bd1bca))) (q (q (w 0x1c27385c10b86 0x23d417a42e78546 0xe9423d8263039e 0x145c314850d0a0e) (w 0x3c2e184e702ca 0xe944f742638d16 0xbb670985050416 0x2afc1db813b115d)) (q (w 0x1f7440387bb0cfe 0x8dc43a86cb1012 0xbb4287847b0416 0x98c05f82ef006e) (w 0x170415182e710f2 0x139c0b286291d6e 0x1a2c00781430b86 0x4ee28b800701e2)))))))) (q (q (q (q (q (q (w 0xc7401b80bf04c5 0xf4409d8d031be6 0x139c3458165001e 0x1c0a186290b86) (w 0x4ee70a851701e2 0x143429180bf07f9 0x343b2842d0a0a 0x81458081688287)) (q (w 0x145c33c82f10286 0x764736827909ce 0x3457780bf006e 0x98e67583a88287) (w 0x1b2c151c8070f76 0x159c1a1850f179a 0x81424882f116e6 0x170435e81690052))) (q (q (w 0x7640a381430b86 0x2bbc05f80371cda 0x1c2738e811d6e 0x9e4006851701e2) (w 0x6a467a41438276 0x19d41138b410caa 0xb9e13c81791b8a 0x2382176c62f10e5)) (q (w 0x202c38b82ed0d0a 0x9841a188790d9a 0x292c73680310cea 0xbec152827905ce) (w 0x2a9c20442e79d6e 0x147c2448e6d1636 0x332c1928291198a 0x1b14004851705ce)))) (q (q (q (w 0x34078833b07ca 0x1a9400384a30276 0x195417842918286 0x4d409b85b305cf) (w 0x4f42d942ef84f2 0xc405f867505ee 0x1c14882ef1cda 0xa4609d827901e2)) (q (w 0x51c43c82a30d99 0x170428b80f11d6e 0xa8e17d80070522 0xbb61768b6f157d) (w 0xbb4665851f1781 0x21e436688070f76 0x39b40188675041e 0x9e400482fb0546))) (q (q (w 0x3c428b8eb70b86 0x1c14885c107ca 0x50c251813b001a 0x4dc17385b88547) (w 0xbda173c279026a 0xc405f86751ee6 0xf9415182e71cda 0x3c400382910b82)) (q (w 0x128c09d8279001a 0x19d410742918286 0x34004803106aa 0x292c17342a384f2) (w 0xa8c01b8e6d05a2 0x1b0435f85c107ca 0x50c35284a30522 0x1c078813b001a))))) (q (q (q (q (w 0x75c30f85f081e3 0x4ec4d38cb48277 0x1dba0a1c5bb0c9e 0xd0c0bf816d0f42) (w 0x2fc1d287430b6a 0x196c01b81070d7e 0x8045cf86910c66 0x340c1e8851705f6)) (q (w 0x1a2c2d0850f001e 0x3c42dd8e150286 0xc3c5904291800e 0x5b43b7887b1a32) (w 0xbcc6b2834302fe 0x196c05f8c3d0d5e 0x16c40dd85b50c66 0x168428783d10a2e))) (q (q (w 0x16ec70a81430d16 0xa8e148800701e2 0x19e4168cc3d05e1 0x73e2dd8031039e) (w 0x2a9c1d28bd50545 0x340c14881cf020e 0x50c70a868b001e 0x43a083c00701e2)) (q (w 0x73c01b83551422 0x147c0838e0904ae 0x1a2c00785a11a06 0x3c40a185bb1c2a) (w 0x269c5774107800e 0x345148037017e 0x3c42dd8143020e 0x11ec28240f1800e)))) (q (q (q (w 0x109c33182471c2a 0x1d5447e41078de2 0x85c07c810f8392 0x5345e28d19165e) (w 0xef42bb8a850b36 0x201c40087bb12e6 0x3adc00a876f0d9e 0x166c14187348287)) (q (w 0x9243b741cf8f76 0xf0c203858f0286 0x1b120a1c3b11aca 0x50c1e184070342) (w 0x18cc0f2850f0106 0xf1c36541438b62 0x11b40a18ad31d6e 0xebc2d883b10c66))) (q (q (w 0x30400783d107be 0x1434287851f08f6 0xb5c09f81af0a0a 0x139c08384570066) (w 0x145c00380f11c2a 0xedc0a9883c8287 0x201c3dd8abf04c6 0x143c75b8bcd0d96)) (q (w 0x3594122892b0686 0x1c2e085c30a2e 0x30c293800f1e2e 0x41c28b81430c52) (w 0x1c0788e1509ce 0x101c10680168287 0x11b41e181e59932 0x3c1ef83af0b62)))))) (q (q (q (q (w 0x1414286851f0182 0x91e70a8007035e 0x30428684730da5 0x18a40618527001e) (w 0x145c70a8143048e 0x1c0788107006a 0x91e24285608287 0xa4640387bb05d9)) (q (w 0xa8e75b88790d96 0x14142878a1b048e 0x145c09f81af02f2 0x50c273800d020e) (w 0xa8a173c00701e2 0x145c27381070a1e 0x1c17385c30b82 0x119c2b342a381e2))) (q (q (w 0x3c415182e78a0a 0xbb61db88a08547 0xc764f987bb157e 0x382450f837b0415) (w 0x4f4282851f08f6 0x18a409f81af026a 0x3c428b81070286 0x22a2191c2a3000e)) (q (w 0x342219dc82d09c6 0xcc28789d7063a 0x41c28b8eb709ce 0x6c15180f10932) (w 0x1c19185c30b82 0x5a151c0f105ce 0x1b146a28569012e 0x1b32173c3d9090a)))) (q (q (q (w 0xbec75b88790522 0xa442418cca8523 0x13f431482e7077e 0x4f41b382f915da) (w 0x145c09f81af02f2 0x3c408380350066 0x50c13c800d000e 0x2fb2173c2a30d4a)) (q (w 0x2bb218ec47b06ce 0x120c01542918522 0xbcc0e980b90a06 0x16e2191c27905e2) (w 0xba4284846f08e6 0xa441918a4b028a 0x17042e1827906ce 0xb9c314800d17fa))) (w 0xa8c18e8517020e 0x3c401980350286 0x291800e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1144050660432199899),(2,138548666663033),(3,16711991515),(17,2988723862498156314652),(23,222656339492894),(28,208915598368797),(30,14967070841),(33,129660319644891343849947155),(39,98416895131799),(40,122609707712663),(41,1139544861915701435),(43,63475284052850869712134291),(45,11363487116369768685587),(56,122060555935897),(61,968380583385489559),(63,544997684500004920),(64,529901811987425069342819254419),(67,70126183868677649702600840),(76,57732997009081030029770888),(86,7018411948854286449054533474811925),(94,986394981894971547),(97,129758010237125),(100,11363487116369768890393),(102,11806208975238511067165),(103,53175285961242823747539360430483111965),(106,136905573703833),(107,136905305669851),(108,10403119253),(109,9335174026262008783034),(119,210015244001311),(120,76775977042013236225491131),(122,164382088986652),(123,1612358492499599401),(131,71032915316057094101786811),(135,23576193511987594215571486),(148,140203504943297),(150,140203907358895),(151,1891581669866717246),(156,12212032834112997130280),(157,8892402629447102455981),(159,1044962122311262374),(161,628948804444699281271740129442),(164,122060556214425),(167,3121467),(172,1058466322579734674),(174,71335294173754012357468323),(176,98967523492005),(179,37936708231189),(182,136905372278937),(183,1139540462862434485),(184,1612350795918204963),(186,1914091971288031279),(196,195721459155021),(197,13208364209366475874383),(199,229256563843149),(200,14056842373115293614154),(215,1044962122311262411),(216,1058450378587398298),(220,616563962926336436769712840850),(221,8560329705973794521246),(227,69786640229296210093364611846129541170),(229,6369414459848786694579663816376346),(231,127243427452557489923858453),(237,140202632421583),(242,9187523498183606452417),(243,1342130966160039973),(246,11216124833512066236456),(247,126941897095516477280682037),(262,136902688121001),(263,2654103137087312339701208929777900621367894162),(264,6491123774564741343056225133461536),(266,968380583385440407),(268,13909417057456738754619),(269,13909408017268712341533),(270,886454532439454422123831173156),(282,126038708035597594008600683),(285,8518926508085489961989639883890732),(289,98966986522773),(290,999919526551707795),(291,1121523314701443268),(292,105561505374261),(293,126457259958374),(295,927847638929727662),(298,8892389092256921264297),(303,594281343638898662748470952072),(304,39549238965625904945682279631582281891),(305,13135135732753557717028),(312,2435231455098773454866),(328,5152348606010976512178095476138164),(332,846777897163456660),(335,73751596254954231975674004),(337,628948804444699281271740317883),(342,64684910875766845819043993),(344,83571004350517),(345,8892199941622730186912),(360,9187523488287129297066),(364,107900798860221099312390203),(366,14020390286112150356027),(370,8560329692229160820904),(371,5152348606011197891123029579661499),(373,1080992568865448047),(374,117661167190085),(375,345766766378205347611499949924736346398883),(384,132505916776608),(385,1387141124380196893),(387,31132865413871204544430121),(392,860288694569083016),(394,139654890127590),(395,208915598319645),(396,140203706269759),(398,628940341189131157282483454110),(401,39216688548049337299971665277276872867),(407,112163139592373),(413,131954818351216),(414,1135019818925662394),(415,1135019818724311220),(416,9298226471827102138524),(422,1720444884026613839),(424,1071985916682657955),(433,139650863194298),(434,131957302050973),(442,1148538315932745878),(443,1720503715952058462),(444,117661166936150),(446,999913479439114425),(447,139651399745662),(457,1058459174680486046),(458,1486237360290619461),(460,999920077515530397),(462,126034132625999394608021571),(464,1139547611097424059),(469,1139544858761207973),(474,69827377897575),(478,128657222991978),(484,31133049908326391303356434),(485,15238762559019636187170),(488,8523395679382683271314),(502,229253677752355),(503,208915598319661),(505,986394983572717723),(506,71334740848004541286244489),(508,532369834121964319396653621384),(509,14362935448),(518,911181903994965917928767979572),(521,11476992165),(529,9039990093386020774063),(539,1085496718383702214),(541,1148552610925994159),(557,13135162773048053366836),(559,210015244394575),(568,1121530461124108441),(573,14832853164),(577,8707854108522142318788),(588,1040453574143393999),(589,616564265748123183981583212737),(592,1878059874593038386),(599,11363568181163262910514),(602,1139547609687924923),(604,83567246254133),(611,103915862605979),(617,70428452388231532109947030),(618,9335174024610794946747),(621,117661167190137),(623,1085489569477435545),(627,1121520566123585717),(636,7527140881267734954138),(651,1139547609822355643),(654,34156213174254879254159401),(658,9335047917223755931802),(680,140202632241311),(683,140202430914719),(703,71637488735172821102379162),(704,1720444882952609823),(722,93090719578555914608091186),(726,8486367067297953923135),(743,70730351788228314701947027),(744,77077839544019371282784442),(749,310777513829957650),(751,1080956277935153192),(753,13355938164705535516714),(754,9335174021863760683155),(757,1148538315328725166),(758,73752002137368698985742489),(776,16980517045),(777,8191322758108666937497),(780,869298093988061337),(788,138554573168874),(789,9039976582034362949807),(798,70125113998057619821199513),(803,9039976582587138564269),(804,1139540462862344379),(810,9372026984762365821119),(823,1144046262788374758),(824,9408924967161751404730),(827,616566683304614503661660479624),(828,8560329705973794463902),(836,22971509232241996432949276),(837,70730351788228314702241939),(848,237501088940082),(859,8707921672961711882405),(864,1121530463137570985),(876,9335174003719872667816),(883,6936818042713255731354),(887,41875124190354455748022019254446801061),(896,213859441066002),(897,105563317805120),(898,216058464321554),(900,218257487577106),(901,122059750891679),(902,220457182003228),(903,963872586918969395),(904,4612194985665668808784),(905,139103993299125),(906,3481897),(907,3547457),(908,231452701007907),(909,1720444884228071486),(910,213310356422684),(911,167680623869980),(912,217708402933788),(913,220457316237342),(914,222656205258780),(915,7121258459103539544200),(916,213860246470686),(917,864796144299262113),(918,217708537167902),(919,6247175295915980665716711136411677),(920,233103042428978),(921,224855362748446),(922,231453774987314),(923,89620667891861),(924,3219739),(928,1148550411030372527),(930,3350821),(931,8892389116999288766630),(932,3252519),(934,3350823),(935,1711436584052072507),(936,3547433),(937,122059750908057),(938,3219755),(940,7748766872050261587590893558546460),(942,486442641329258546),(944,3350833),(945,235302065684530),(946,1135019818925662388),(947,3383643),(949,1720444883556851791),(950,3449141),(952,1080956278068961333),(953,3547445),(954,1558297154291458074),(955,3416379),(957,3416411),(958,37782916801080429493321778),(959,15385025941027131113508),(960,7527140879617729355936),(961,1080994218401947820),(962,869295893421129864),(963,581901641568073349944506171554),(965,73753109108662251763941538),(966,229254751731762),(967,3219787),(969,1085496716369977517),(971,1080995317913796767),(972,58337681405931763935813792),(973,8892375605649576845480),(974,616566079247609641456335437986),(978,3416405),(979,3449173),(980,1878129702909657138),(981,1071985919098699949),(983,17114734799),(984,1387144423317872681),(985,192969525542942),(986,73751264213560905136619668),(988,544994935116857380),(989,3449189),(990,3481957),(992,990906280116977816),(994,197370860912702),(995,3481959),(996,15504007314),(997,3416427),(999,3481963),(1000,8892389112048935887009),(1001,579413369261873683508621492378),(1002,11363757331797856657449),(1006,3481969),(1007,1860040527677186101),(1008,227055728476210),(1010,8818115693111492984892),(1011,37782916629923850497703956),(1012,4612194957624632320041),(1013,11364005089705376309304),(1017,563016481458847800),(1018,12483723315),(1020,846779546229661850),(1022,9003069578141601644725),(1023,7121258451955640090760),(1025,206716306726965),(1026,195720318378052),(1030,3137905),(1031,136352328220729),(1069,9372081028507381432372),(1104,117661167190088),(1116,1121528811856863385),(1127,140203504705711),(1140,73751559392991281612267577),(1141,14362935417),(1142,92367097438265),(1143,105564391546937),(1144,120410684539026),(1145,8560329705973257412771),(1146,8707723493685574607012),(1147,4464553463685533098037),(1148,3121509),(1149,7121289988698977624212),(1150,215509513912350),(1151,9187564030580252770440),(1154,1040453574143393993),(1155,1711436585125814325),(1156,1711436585461358645),(1157,139104127639708),(1158,2988723862498156331038),(1159,76171182140350540895723674),(1161,22972025781610655768551442),(1162,8191322758109472342169),(1164,216059135492124),(1165,13135225826743652696132),(1166,8781708649255677542556),(1167,1139541013624758459),(1169,208915598762044),(1170,1099007517198532786),(1171,486447589735604274),(1172,122060489228460),(1173,999920078253678739),(1174,1148548761293119647),(1175,9002880405514828939417),(1176,3088741),(1177,8080516169785152913555),(1178,140201558532283),(1180,139104597156043),(1181,1103486374928408746),(1182,626472923665053150784312017083),(1183,905323042246467737),(1184,1004408832393609375),(1185,131405465510046),(1186,3383659),(1187,3121515),(1188,72543777415646953178988704),(1192,1630365194897940522),(1193,1071985917487964323),(1194,131404995747998),(1195,26374594578),(1196,1062978718233108643),(1197,195720318345252),(1198,195719647010852),(1199,3383655),(1200,11363757331797856657444),(1201,139104060186805),(1202,8523413693780588830886),(1203,118211459940511),(1204,136904768495797),(1205,105561639608379),(1206,8781713157805590405283),(1207,4464621033075992297528),(1208,544996034964029478),(1209,3383679),(1210,4686017990754640027704),(1211,102816351060133),(1212,37783101309035419548426281),(1213,136904768397481),(1214,4464364296557258113044),(1215,139101912703165),(1216,1148550412171329694),(1217,8892199941622528811161),(1218,140202162667670),(1219,4686035980413735182361),(1220,604186374962882274493014966424),(1221,118211594150038),(1222,3416445),(1223,1139547610090717362),(1224,4685981960860928294960),(1225,8892199942722040438944),(1226,140202162528435),(1227,1720444884227965007),(1228,1603350194404778020),(1229,210015244378174),(1230,134705074331798),(1231,563016481458626613),(1232,27649843256),(1233,572023680512278584),(1234,3449209),(1235,16712007891),(1236,1040453574143320214),(1237,136905574195401),(1238,122059750940866),(1239,4686017992406457630776),(1240,139104396091548),(1241,3416421),(1242,14698602646),(1243,3416373),(1244,16711688373),(1245,160950945671164982053787009060),(1246,16711590041),(1247,14020606465495427686492),(1248,136905574195431),(1249,113262516822174),(1250,8781695141208057897161),(1251,140203236507855),(1252,140203236450511),(1253,1612358493171146790),(1254,544992184458739750),(1255,196819964190790),(1256,1612358493171146822),(1257,846779545692692634),(1258,17114521790),(1259,9187442425141090525320),(1260,1720444883556876367),(1261,139102986444981),(1262,986392784549527699),(1263,208915598811228),(1264,11585118262331840045082),(1265,105563922063512),(1266,8892199941622327484576),(1267,1711436585461309493),(1268,1711436585461358651),(1272,136904768397465),(1274,140203907703006),(1275,3137917),(1276,4686036005156035461182),(1277,1135006073419169829),(1278,27918278712),(1279,1148550411030487230),(1280,8892375605650315206863),(1281,118211393167510),(1282,70124486727690471777525896),(1283,1121528814205739183),(1284,71939646596776409353797790),(1285,9334921797192333541524),(1286,1121502420356219016),(1287,869287647083937928),(1288,869298093987979415),(1289,15906439365),(1290,1080992565509857332),(1291,139651399532665),(1292,8892375605649106927791),(1293,14832672962),(1294,72846340961487381033451682),(1296,130307833176236),(1297,140202632339649),(1298,139103120662685),(1299,8781695141208057569443),(1300,1085495069048692899),(1301,72241877839982844467003528),(1302,1663173),(1303,15532464787827211018276),(1304,1711436584052072501),(1305,139652339056761),(1306,8855437067760982024351),(1307,23891632205),(1308,1612420065151172646),(1309,1612358492768493606),(1310,8855437067760982024366),(1311,107605761626473150496022564),(1314,113812339941562),(1315,8892199942722308923552),(1316,131954818097264),(1317,103915929796773),(1318,195720318378020),(1319,139104597270716),(1320,4685981960308353646633),(1321,626470505776470891033460605081),(1322,1720444884228071518),(1323,13577312605488510672937),(1324,16108044397),(1325,140203907702974),(1326,107605761581434954997710884),(1327,14020606465495025033275),(1328,3449191),(1331,9298240003518382465110),(1333,1603340847884443689),(1334,4169446102448839639090),(1335,11363464596172608782377),(1336,563016480049299512),(1337,563016481123303480),(1338,209465488818270),(1339,210564866080828),(1340,855787295844245658),(1341,911196411547604246277756125242),(1342,70729244834942009245311079),(1343,1711436584052023349),(1344,230905831194684),(1345,106663500767381),(1348,1603343596931948585),(1349,1612349146651091017),(1350,1720444884026400827),(1351,8781695141208057520291),(1352,140203907670238),(1353,58337681405927365620793497),(1354,66195846807381092649484442),(1356,138552828035196),(1357,140203505017054),(1358,1891580570220855356),(1359,579420623001267815917592363094),(1360,195724143591527),(1361,15532644931812305838116),(1362,13577312604387119996973),(1364,32644797429120939409686569),(1365,15705358435),(1366,140202162503839),(1367,1148536116305420462),(1368,17114710231),(1369,9408924972659376513193),(1370,140203907539151),(1371,140203907309743),(1372,1044959921610211464),(1373,69521425950597087592202390),(1374,4169446090902021226537),(1375,13135135721761327120452),(1376,16980582632),(1377,8633941019887496151101),(1378,4949363559935925738530310989193362),(1379,923343489412317364),(1380,16980353196),(1381,1139547610694770881),(1382,4612194985665668546608),(1384,1085498365570457769),(1386,1753288),(1387,905329639316201622),(1388,1099002568590942386),(1389,6789163017631221293095),(1390,999917328870744259),(1391,122610245025966),(1392,8744680039376146169992),(1393,1139515171880214698),(1394,1638521),(1395,4686036004055584063548),(1396,7416419872882147139734),(1397,1121502422638174372),(1399,70730351788228314702299290),(1401,12080865429),(1402,1139547610761666747),(1404,145689720143890),(1405,136904701313193),(1406,136905372475561),(1407,1085498367650930864),(1408,136904768495785),(1409,1711436585461702716),(1410,11363613216609780801565),(1411,1139510223473844372),(1412,139104060145845),(1413,9335110951675620638893),(1414,132507057873052),(1415,1004406083547447455),(1416,242661032893111665791353634836),(1417,115763945468106458602471492),(1418,7416419872882147139732),(1419,120960239009887),(1420,8560329699926614810820),(1422,1085495068512084144),(1423,7121289990348714778777),(1425,120960239280281),(1426,7637875394953573073032),(1428,126454038577239),(1429,9187383865151929393302),(1430,136902687924377),(1431,1720507014755377246),(1432,8892393615647422398622),(1433,1720480623255085150),(1434,131955758268528),(1435,8892402627248079315142),(1436,3023205),(1437,8670987650768714547362),(1438,8892402629444485013660),(1439,1071983718196175011),(1440,8818561578617231671459),(1441,15704498285),(1442,92369178271801),(1443,968389381894381715),(1444,1044957722989633672),(1445,999917328266600627),(1446,98967321780281),(1447,1121530463808463001),(1448,7261894953888395529930011390181423),(1449,864790095776915513),(1450,126458199302230),(1451,229255087276082),(1452,76473561119662243826942147),(1453,136905573802137),(1454,1139541013624791229),(1455,139104597401793),(1456,1878054926186668085),(1457,1148549309102055482),(1458,72846488539933674329964712),(1459,136905574113481),(1460,27505866598602031528951835),(1461,206716306628649),(1462,38386272807148185243189276),(1465,7121289991998519263407),(1466,3505286745255513014302),(1467,13577312605486631624745),(1469,31132717844412317951049746),(1470,1693459025088544889),(1471,756688303839051797),(1472,131951596871792),(1473,604173378862733952191225413783),(1474,8670987639221694840999),(1475,140202632470738),(1476,1080978823360110792),(1477,1657421977235603536),(1478,4685981960308554997801),(1479,1139544861915447452),(1480,1603340845535633449),(1481,58337459986447837324140680),(1482,131955422748872),(1483,563009331411722281),(1485,11363487114170745634845),(1486,1387141124581662749),(1487,15906611389),(1488,128657222557782),(1489,8855491103255029473344),(1490,115461271246285942704291899),(1492,138554573168797),(1493,11585406543835483824178),(1494,2576175524320915724159657292742676),(1495,69823805015464537247465630),(1496,1040449725517078678),(1497,139652339056723),(1498,139104932602009),(1499,102266125508775),(1500,932356736383549611),(1501,8781690634858913144998),(1502,8892402627248079429833),(1503,9372026982009962094644),(1506,139652339269758),(1507,999917328870400153),(1508,195720653922377),(1509,1342132618984276011),(1511,1135039063399309484),(1512,208915598368813),(1513,9372081028500267327591),(1514,1121528811856904388),(1516,990912328102273171),(1517,11585118260682169860122),(1518,999917328870367384),(1519,990912328639266975),(1520,1053954476615459010),(1521,117660630319168),(1522,71334150498142738969821340),(1523,1720444882952659003),(1524,231454110531634),(1525,1053947873505157184),(1526,8154447284909244899501),(1527,4612172439626495467540),(1528,1062978719843958959),(1529,105563317805113),(1530,71939609590682877617750162),(1531,1855551773201891388),(1533,855786745484386458),(1534,1121524415823651010),(1536,138551887888505),(1537,109964048670784),(1538,1603343594918682665),(1539,1878059875398467634),(1540,134705074331846),(1541,945882908765365463143800045599),(1542,1053959973971886186),(1543,139103053553853),(1544,15704399981),(1545,5111761503278835184085114667237570),(1546,70728359125483854521466920),(1547,14967038126),(1548,1391674414445535273),(1550,8744621485983115149468),(1551,132505916743840),(1553,1085495067035615368),(1554,139101912670389),(1555,138554371817629),(1556,195720250826797),(1557,864796144299262107),(1558,8818412966427202281632),(1559,4612172461069388365874),(1560,310772565826306066),(1561,140202632290491),(1562,75264229494198190269325506),(1563,616566079173800140566827647142),(1565,230905831325756),(1567,89464679908407982143356964),(1568,136905573605529),(1569,26106159122),(1570,544994935116832809),(1571,869298094524989593),(1572,1062978720179380399),(1573,17114554558),(1574,9334921800491271078058),(1575,207265123156018),(1576,17114341535),(1577,14021128846211247677481),(1578,1751970081485447198),(1579,74962256307206961366515768),(1581,1891580569146892341),(1582,5111642646526182857584522764189850),(1583,1121530463137497257),(1584,1558314196654440474),(1585,38388006868658302893932597),(1586,1144045709878091934),(1587,13208364209366475989071),(1588,208915598630972),(1589,1139513522209980564),(1590,17114710223),(1592,11363464596172608692259),(1593,16712007861),(1594,136904768299161),(1595,37783101322573157069398057),(1597,1720444882751512638),(1598,114912455409822),(1599,75262569062031781012930706),(1600,7121298997547902492832),(1601,1720444882751307807),(1602,3984960626420970070057),(1603,11363487114170745593876),(1604,208915598417965),(1605,1387139475112747028),(1606,14093884489945752018975),(1607,1148547113099509926),(1608,75262569062031781549850772),(1609,66801195160903945496641682),(1610,6863017545722722705544),(1611,1040455772025438319),(1612,136904768495769),(1613,1720444884026613847),(1614,17114685671),(1615,34155032438498081972142108),(1616,73752260351253334273065112),(1617,11363685296194319745077),(1618,113262516879511),(1619,13020602547),(1620,1603343596663513133),(1621,140203236270255),(1622,140202632290463),(1623,8781695141208057569449),(1624,132506051117257),(1627,1603413420014395445),(1628,139104597450939),(1629,132506655056073),(1630,8855473066866287550488),(1631,1076489515302887537),(1632,8781618567368733704390),(1633,1878060973500547109),(1634,136901614280841),(1635,136904701288617),(1637,112162871140533),(1638,1062978718233223331),(1639,107212853936277),(1640,14130498728526183071792),(1641,1630365194897940554),(1642,102262970523709),(1643,9187577558973267116185),(1644,2877899263074399174686),(1645,70126184003807081819349128),(1646,107605761446326966176481300),(1647,7896035213850658939016),(1648,15235383493),(1650,208915598770267),(1651,563012082405703748),(1652,1711436585126027341),(1653,195721459228708),(1655,1148531167496462510),(1656,76775681921121956243431582),(1657,73751264213560904868102295),(1659,1657386792527847503),(1660,9372026984762365960366),(1661,64987548177061670326337688),(1662,1711436585125814331),(1663,1720444883556638767),(1664,11363464596172608667673),(1666,69521130735130211206922304),(1667,1099002567986733237),(1668,138551888117884),(1669,1139544862318485724),(1670,126457461932231),(1671,1747458785142210588),(1672,206716306726953),(1673,139650862145595),(1674,1720444882952658975),(1675,13691838661),(1678,8855437067760981762199),(1679,9187577533129911623826),(1680,1720571878760570927),(1681,139104932954332),(1682,963883583378350243),(1683,195720317820963),(1684,9187577532581632344216),(1685,1139540462862295221),(1687,1711436585125765173),(1688,75263712800702246753312936),(1690,1085488469965807769),(1691,1139544860908855483),(1693,131405465313438),(1694,72845197051658138817970329),(1695,9298240003514221715480),(1697,17114767575),(1698,1044945627757691016),(1699,70126184003805981972119688),(1700,16712114300),(1701,1103503968926556361),(1702,8855513644349823500479),(1704,140203504943311),(1705,140203504885967),(1706,9298023808193998979221),(1707,195720318345284),(1708,102265051635863),(1709,1080966173539803194),(1710,1080969472074686528),(1711,864796144299262103),(1712,92363339276341),(1714,16712114228),(1719,1121528813266215105),(1721,140203773452446),(1724,1004412131129745566),(1725,9039976580387847266495),(1727,70126220762172394527023240),(1728,4686036005156035239995),(1729,460568100962080125731371229236),(1731,864788446912536744),(1734,8855437075457966178504),(1736,873787398823288983),(1739,101716705083529),(1740,1040444774828761246),(1743,72846340961476385648656530),(1745,1139540462862434497),(1746,109963243364404),(1747,117659824758836),(1748,8892199941622528843936),(1749,17114710209),(1750,140201558548671),(1752,8892393607402762928297),(1753,15385620484349611114546),(1754,4612231013360290193464),(1759,1103508917198708943),(1761,13020651699),(1764,119860459299015),(1766,860289794953273506),(1768,71335294344902343740719266),(1769,131402915176610),(1770,86871620378773),(1772,9335124487216131555484),(1774,1067454278904684692),(1775,140202162479256),(1776,1049460772458520736),(1777,9408888934516039090362),(1778,1080985970185666720),(1780,73753219599959565679304852),(1782,981888633220063378),(1783,4685796232327844858647966997840024),(1785,8707732500335073534116),(1788,32946032777861764011687964),(1790,1040455772025512107),(1792,132507192090782),(1793,1080985969782677655),(1795,139101912670395),(1796,112163139592379),(1797,140203236245679),(1798,139104060408019),(1799,1058459173606678686),(1802,14698569890),(1803,9335047916675610927277),(1804,999920077515530393),(1806,963885232645791938),(1807,8781690628810659405990),(1808,1080961229026295973),(1810,121506236637330),(1811,864795043109781656),(1812,1040449724778659998),(1813,37783101322573157069447209),(1815,72846562326909969168187560),(1816,132507192058014),(1817,131407411994782),(1819,231462902145092),(1820,34156213169748530847621156),(1821,1085497266528575663),(1823,8781690634858913095846),(1824,96718677547956825762471968),(1825,13423018105),(1826,8781690628808310538386),(1827,1040449724778561682),(1829,140203907334319),(1830,8818543584560760995990),(1831,4169459615445604016169),(1832,140203907670231),(1833,140202699579566),(1834,105014636109986),(1836,6936804533563641110676),(1837,1022418282630906004),(1840,13758931104),(1842,1135033564565127261),(1843,14362566807),(1844,1144019871287533726),(1846,8523323606392395554974),(1848,13135162773048992120900),(1849,126452360945775),(1850,604171565363310550058253123730),(1852,11585118262331840045098),(1853,8191340772507713486999),(1855,74962256307203669542961260),(1856,1099005316765728931),(1857,8523364151433291284626),(1859,131955757621360),(1865,1612349146919657510),(1867,13135216819544397938756),(1868,1720480623255085166),(1869,756688308402659385),(1872,9002857884217955876921),(1874,1062978719843868847),(1875,1693471120521756793),(1876,108207716346633456886612006),(1882,72543445194081598597414971),(1883,138554573144173),(1884,7896075759441444806792),(1885,206721072169081),(1887,16644751512),(1888,8781713157804248031390),(1889,1117010368755073144),(1891,15637995717),(1893,15638077637),(1895,128656283213930),(1896,138552827412601),(1899,1711499815500619836),(1903,73752002137368698985676948),(1905,968389381894348947),(1906,8707921659766834151599),(1911,1148550411903025342),(1914,7084387462558729584693),(1915,138555109851260),(1917,1071985367463542883),(1919,139651869827258),(1920,63475763668198435427893396),(1921,864790092890742843),(1923,140202632274095),(1924,9003006503005659103389),(1927,1058448178758901927),(1929,1148538315932688542),(1931,1099002567986790587),(1936,628946084214071732561583390922),(1937,7121298997547902509216),(1938,1085488469965807775),(1939,9298240003516906070080),(1941,1720507014486941790),(1942,1080981571736109168),(1944,581900130373797246123438792862),(1946,106663500800151),(1947,72544183090872744565268586),(1949,117660630065216),(1950,13577366650333441122352),(1954,114856808354493030586097756),(1955,864793395117137981),(1956,14020390289414376366172),(1957,117660227412026),(1960,93095774477390448622878779),(1961,1080966177231274111),(1962,1080962877890748475),(1969,63778437885496107359035550),(1971,1753209),(1972,2031830),(1974,67405695067783848804106410),(1979,139648178307193),(1983,9408924974858399916207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2439461 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26341db8907111d 0xba675b88111626 0x34c21b8c4190905 0xa441b88ccb06ce) (w 0x170c5fe8629063a 0xd4019851705ce 0x3400380f1020e 0x11ea148c2a30286)) (q (w 0x382419142e797da 0x1b9a173c2e706e2 0x147c23d84fd1c12 0x51c131431d84f2) (w 0x48401581d30416 0x19fc23e82370ad2 0x20543dd87dd0cfa 0x74e70486eb1026))) (q (q (w 0xdfc0e986371819 0x18a475b8d090676 0xd0c4eb831d06e2 0x2ff4314801b05ce) (w 0xa4436089a70b82 0x3415186a50946 0x41c01985170286 0x24a2083c00701e2)) (q (w 0x121c34b868f0406 0x3c408385bb0cb2 0xd9c12240f1800e 0x161c0198035001e) (w 0x41e00380f10b12 0x1aa4083868b0f91 0x41e00380f10b0a 0x6c33b806f0101)))) (q (q (q (w 0x148c50d8aeb048e 0x3c060892b1266 0x1be00380330932 0x1b04037868b001d) (w 0x1aac35486a3020e 0x3c42c285890b0e 0x3c435189c1000e 0x2062a0806f800e)) (q (w 0x3c6114822d0b65 0x238446d8bc9115d 0x20043dd8973165e 0x88c2d94107900e) (w 0xbec1684143844e 0x14bc08388791dae 0x277400783d500de 0x19e40dd803701e2))) (q (q (w 0x204037854503a7 0x27740ac420b800e 0x56633281dd0bee 0x151433c8adf0416) (w 0x82e003808100de 0x1b32122c7d305f1 0x2cba123c879020e 0x3adc483889f05d2)) (q (w 0x213c083c879020e 0x170c273852f0523 0x1bc003820b0b82 0x10a44878a948417) (w 0x19940ee85f70a02 0x82c56f82a39892 0x82e003808100de 0x76415186ef05dd))))) (q (q (q (q (w 0x9e433c80371cda 0x6c433a826085a3 0xb4401880bf021a 0xa8c08342d184f2) (w 0x170c6b2852f006e 0x9e474082d10b82 0x1bc04084e70416 0x6c41484107800e)) (q (w 0x170408380bf021a 0x139c10582d10b86 0x204037852f000e 0x2cfa105ce15020f) (w 0x19e411985c107ca 0xa4601b81d905f2 0x6c409e8675186d 0xa44018810d05f2))) (q (q (w 0x12a425184ff0416 0x1bc00381070d5a 0x107428541078102 0x14845278e07098e) (w 0x17944c7800f0d62 0x23c4083806f0a8a 0x83a105c1070bca 0x6c433a8261186a)) (q (w 0x13fc1488031021a 0x3413c8e8115b2 0x41c35885e50416 0x20603780070102) (w 0x41e23a84790b61 0x309c35f83411275 0x196c07881430d22 0x16ec0838679006e)))) (q (q (q (w 0x151470a84e70742 0x82e003808100de 0x151433c8159006d 0x2042dd81070416) (w 0x2b7a0acc00700de 0x16ec08381591452 0x20603780070102 0x1c037810703a5)) (q (w 0xfd429f81b882b3 0x18a452582c9037a 0xbc427d85011c12 0x9e4736817d05f2) (w 0x2042738159001a 0x3c44ee81430376 0x1bc0838679006e 0x1ab47b64159800e))) (q (q (w 0xdc33c80f102b2 0x5660378007020e 0xebc280841d09f1 0xef20dcc3531bfa) (w 0xe3c11b8bc51322 0x1abc35e89d70676 0x17042e1801b0a5e 0xd4c29f81591d6e)) (q (w 0x1c0378541006e 0x26441bf41d38102 0xe3419d8237181a 0x158c0e984c713ae) (w 0x142c05c802b08aa 0x6c29781b9074a 0x30c75b85c10b86 0xd4c29f81590c52)))))) (q (q (q (q (q (w 0x1c0378541006e 0x2772061c47b0102 0x30c00783e51bfa 0x150401b83531be6) (w 0x1704040806f0a7e 0x170c27381650c52 0x2dca061c00702b2 0x9e401b8e6d1496)) (q (w 0x9e474086bd0a82 0x20403784e70186 0x30e00381590b86 0x13fc00785410521) (w 0x1ab425484ab0946 0x30e03780070186 0x149423a879d020d 0xd4c27d803719f2))) (q (q (w 0x1c06184d5096a 0xda061c08100de 0x1c56585410546 0x30e03780810186) (w 0x1c2a082911c29 0x13fc25184a90d5a 0x1bc2a2806f0186 0x56653b86e88187)) (q (w 0x286457f85630f01 0x41c56f865b04a2 0x6e6514803682cb 0x30c2dd81650101) (w 0x912040c00700de 0x30e018800f04f6 0x59604086a30d7d 0x1484703893917b1)))) (q (q (q (w 0x74c75b824683a7 0x1614351852f05f6 0x1fe403780070102 0x1aac3e480c1006e) (w 0x1c0b285c10102 0x592060c06f0a82 0x30600380c10b76 0x30405f810d0185)) (q (w 0x2042c385890b0a 0x24d2037c00700de 0x150c6258081938e 0x382a060c06f000e) (w 0x54c42a40c386ba 0x5965e48263107a 0x1ed20e9c6650bed 0xe940dd420b958a))) (q (q (w 0x1994657420f835e 0x91e2aa89c6848b 0x220a130c5cd0d7d 0x34ec51542639ea2) (w 0x5ec2db427b806e 0x2bbc0138d588523 0x1ec2151ce7b085a 0x45c54942d19832)) (q (w 0xa8e15184cc85cf 0xeba174c3651839 0x1a8c51342ef87aa 0x17844a38ed6863b) (w 0xdc61638ae88647 0xdee23783a515dd 0x3cc2158c2b1109d 0x23421bfc6a70d46))))) (q (q (q (q (w 0x2e7c6f443a1939e 0xefe2ef884a8753 0x14321e3c01519b5 0x42437f437b86f6) (w 0x1b7c17486da87eb 0xa462e2829085d3 0xb4642782d1106d 0xff62c285c30489)) (q (w 0x4fa20ccbc910fd 0x221220ec58902f2 0x17fc33f442d8832 0x7e40f14455847a) (w 0x1a8c2c487b483c7 0x2bc09582e283f3 0x21cc669887488af 0x4141bd837488df))) (q (q (w 0x20e21bac4a30212 0x3c2463f437b94ae 0x120e781885088f7 0x90612087610f45) (w 0x2752254c66d0ded 0x150c7b484ab9e0e 0x130e3d78036896b 0x131e41d82b91041)) (q (w 0x155c7b38f1313a9 0x27541ba803689ab 0xdd625a85431ece 0xdd47b385d10ded) (w 0xdd643b854309aa 0x12ac01b81091369 0x35447b3854313aa 0xdd643b83750a86)))) (q (q (q (w 0x30464e80db10f1 0x12d61ba8543000e 0x170453d8b390831 0x120a20cc8870b86) (w 0xdec191897b061e 0x8d428687d90816 0x221c2fe841910fa 0x2a443198c9d110a)) (q (w 0x150c37b8b63000e 0x10644d383750182 0x327444288870bfa 0x150c54886f70c66) (w 0x8d61ba80070182 0x211441e87bb1791 0x21a467e8e2b100e 0x8d42e18eb70b82))) (q (q (w 0x312c2548c2b096a 0x36c54886f70c66 0x1c64e80c10a86 0x1c548887506ea) (w 0x11ba06dc3750a86 0x143c7a288090f9e 0x2a4428685070816 0x30ac25a86f70c66)) (q (w 0x1c64e8c4b0952 0x269c1ba80c10a86 0x17aa06dc0db06ea 0x150c00382470952) (w 0x1e8a06dc0db06ea 0x8d623f81570e8a 0x3912123c63719a5 0x14a4612437580ee))))))) (q (q (q (q (q (q (w 0x1ad436e8d2306f7 0x11b423c856e8833 0x1b6c226857088df 0x12a653388bc8907) (w 0x12d61978e590055 0x101c202811d0892 0x13561638015162a 0x9340de89c3070d)) (q (w 0x6f2273c0350062 0x16d2273c4e70306 0x9340de44f9832a 0x1e6401544fb82f6) (w 0x101422484fd865e 0x2c541ea8069080e 0x1d40848117001e 0x171416380151afe))) (q (q (w 0x2ae44e2808280eb 0x1354203806508da 0x13ec03a803707b2 0x1d616380150b8a) (w 0xcbc015825309cd 0x3512224ca830776 0x281401b808307ae 0x20a26ac00d02b6)) (q (w 0x2a0c224840507a6 0x194034808909aa 0x20e03a82c7002a 0xb1c04181231629) (w 0x57c244802a8107 0xcc03c8cdb010e 0x2c5400a807500d2 0x21e04182c7022e)))) (q (q (q (w 0x1e4043800d1a8d 0x1d400a80830066 0xcc435a8e748107 0x15a2043c15b04ea) (w 0x101624484031436 0x112624b84951161 0x13f4085800d0809 0x122420144e78212)) (q (w 0x13f42738a830776 0xfdc3a944e78212 0x42c58a806909ce 0x20c1638015022e) (w 0xe06d800287ef 0xb1c00a83f71d71 0xdc2a3840487ef 0xeec541815b1726))) (q (q (w 0x5458a806909fa 0x20c7638079058e 0xa6a273c12307ee 0x1204235832f1a96) (w 0x2e4c01b83d70806 0x1206653800f02b6 0xb1c034808909f9 0x2c5408e84b48113)) (q (w 0x100c24482c70112 0x54273848107a6 0xfdc03c8077058e 0x1c9c24485ec8113) (w 0x2b74201846b1386 0x5435186ab0746 0xfdc25283d300f2 0x1104233842e89cf))))) (q (q (q (q (w 0x2c5227dcecb075e 0x13f61638069023a 0x57c39388f50305 0x100c1dd832f0056) (w 0xf4c25284e709f6 0x17340018015001a 0x13f41fb80750106 0x13fe3378cc089f7)) (q (w 0xdc27f85590ea5 0x3b2c7638a2d1726 0x13ec007848102b6 0x172c16380150c52) (w 0x1d41fb807900ee 0xda240c0890106 0xda227dc3591aa6 0x3c0ad8b93125e))) (q (q (w 0x1dc16386a5094a 0xeec59244ff80f2 0x75c0ef802b001e 0xf5c18d827305ee) (w 0xeba280c03706d2 0xeec20f83d309ce 0x1c9c0ad802b001e 0x1404126822f036a)) (q (w 0xb1c00a84fb09fe 0x173400184fd018a 0x1e403b80750106 0xe044848107ee) (w 0x100c39383bb0055 0x20e01a846b0306 0x20c01b824d0c31 0xf4c1988079002a)))) (q (q (q (w 0xc03b8087001e 0x132c03a83f709fa 0x21c00783d3094a 0xfdc03b84fd0006) (w 0x1d625284ce8007 0xeba001c00315ad 0x2e12041c6ab0d5a 0xc3c5d64087976e)) (q (w 0x1c04186871c8113 0x1e341f6828d04d6 0xca45644183936e 0x1ac41fbc6dd0db6) (w 0x7ac0c386888903 0x61e4ad867f1a4e 0x7ae0a9860b1545 0x139e36f86231591))) (q (q (w 0x1b9a27dc60d1a1d 0x42c265427984f2 0x10cc0658df889fb 0xbca065c6cb0d9e) (w 0x1f9a27fcbfb1aaa 0x159a280cbef1dea 0x50c50c45038a92 0x145e289889c8a1b)) (q (w 0x21e2292c6591c5d 0x344c43345279686 0x387401a85248a77 0x414632452587ca) (w 0x21e22a1c2f705e2 0x11222aac86919aa 0x15865d9855781b6 0x28722c7c5bb18e5)))))) (q (q (q (q (q (w 0x82a2cdc587073e 0x2072105c7b5008a 0x23e45c844d989b2 0x19142f045a18d96) (w 0x1ac436145d1881e 0x179607181248bbf 0x38c22f5c5670ade 0x17f65d88bbd00f2)) (q (w 0x13f22ffcdd30b69 0x13e13a804f1c8e 0x41c0dd810b099d 0x302435186a509fb) (w 0x132408581ba8c5f 0x1e403b8d9e8c8b 0x1dc26a800e8cb7 0x135600a82c100f2))) (q (q (w 0x16d44828231182d 0x19de074852c8cdf 0x1a1601281d71bb1 0x1f82345c5c71845) (w 0x99c18346b9892e 0x139e48f84e6860f 0x1b0624785cb080d 0x44e3ad81130421)) (q (w 0x1b72108c4e707ed 0x168a273c6db06f6 0x1c245bd872d0c9a 0x168e34e826904d6) (w 0x12aa19bc3371611 0xd6c55644ab8a92 0x1b164678d53006e 0x3242369cbc910e5)))) (q (q (q (w 0xac23d80e7026e 0x114c1398c9303fa 0xc9c58486b10dbe 0x940738c9088f7) (w 0x15fc0238b068dcf 0x243738b8f0056 0x1ac436f845304e6 0x11ea373c3271612)) (q (w 0xd9a23dc6e70182 0xafc2ef46e7806a 0x1be423c86fa857f 0x162c21545df948a) (w 0x1b6c2f885f30a52 0xeb4243842a8ddf 0xeb62f9891d0d2a 0x1bc644987b11081))) (q (q (w 0x1bfe36f852b171d 0x21a235cc5750d71 0x201c63447078192 0x21ec64d886c8e4f) (w 0x1cae3958de48e87 0x1d1601b854d1aa1 0x264a3adcc51119e 0x170c3b84761858e)) (q (w 0x87c376476f8b76 0x4345e3421f8dd2 0x1e863b388008f3b 0x13520c8c19119c9) (w 0x17942b344d587a6 0x1b0600a86c08bcb 0x37423d1c5490df9 0xe8c006802908a2))))) (q (q (q (q (w 0x7de0fb825c8747 0x23923d7c48f1565 0x20a23d8c8e302b2 0x15dc2ba882b193a) (w 0x10cc0f48b688f6b 0x13cc36881330736 0x1eb440382e105be 0x16143a341338ef2)) (q (w 0xe6e1ec8b3683d3 0x23123a3c6a50f39 0x1b2c47347798a26 0x25cc597891a8f3b) (w 0x1f3e3f887ef1366 0x1e1a3e9c5c312d1 0x83e2c28037041e 0x13a3c3cb2f10f5))) (q (q (w 0xe1c0d3829b0d5a 0xaec03e810901fa 0x3a0a027c6b50662 0x1d23f1c6ad04ea) (w 0xa6c0ad800f1c8e 0xcc415d804f0fc6 0x138c455404f8d6a 0x276a03ace43105e)) (q (w 0x19c103802b08a6 0xaec13b8a0b0536 0xe42033c6b50662 0x391c07185b5032a) (w 0xa7447d84b50d56 0x276c2298e250532 0x13c35a83310576 0x13e3e98ebf00ce)))) (q (q (q (w 0xd9401582530c31 0x19e19889db08a6 0x13a0cac1a70721 0xb9c01b406780ce) (w 0x6d20cfc17b033e 0x294a049c3870126 0x9644d889e501c6 0x83a173c3310576)) (q (w 0x9340d381a50132 0x9dc00783910716 0x17b414c88fb04e6 0x242c311811d00d2) (w 0x13c17380670c42 0x13e15d83310d6a 0x272033ca1711c9 0x1a62fb89550212))) (q (q (w 0x161413980831b9a 0x8ac1274099801e 0xf7c034811d9b9a 0x26414e86a5075e) (w 0xe1c47d8585001e 0x41402b40698576 0x74c01b405784ee 0x16e204cc585023a)) (q (w 0x15a20ccc5b10332 0x264331819908ea 0x9dc14e86a500ae 0x23ec2c2838700d2) (w 0x28a02bc2bb0532 0xc5098057034a 0x111c14c8ddd179e 0x13c5d484b5089a)))))))) (q (q (q (q (q (q (q (w 0xbc202bc1230576 0x69c27c406986aa 0x6960d683108133 0x6942da81970621) (w 0x161415d8099070e 0x5e40a24099822e 0xa6c35283af001e 0x1ab404187fc834b)) (q (w 0xaec04c81a50d4e 0x17a401b80650b0a 0xc50985e70cca 0xc4401b409980ae) (w 0x16e40bd81a3033e 0x161415d80990b62 0x20c352829a8133 0x5e40078425075e))) (q (q (w 0x26433181990b72 0xc50985850576 0x282041c05700ca 0x29e40ce80999cce) (w 0x1eac08e8bb7070e 0x342c282bb0bee 0xdc08b83a507c2 0x66604183df02f6)) (q (w 0x78408b809914f1 0x24c12681b3006e 0x16cc2fb87ab023a 0x3402b85850332) (w 0x20c1ef83a507c2 0x23ac3bc40998576 0x1ba4408898d0d96 0x2f7c58b8ef700ce)))) (q (q (q (w 0x25ec3188bcf089a 0xdc0db811704a6 0x198433285a90b5e 0xaec2fc80990c66) (w 0xe9c1f0804f0006 0x19e04183df074a 0x249204cc10b19bd 0xe9c0338297051e)) (q (w 0x3862033c08300ae 0x24a08ec3e508ea 0x1334050810d0366 0xf8c7078079022e) (w 0x18c45e7844d023a 0x7f42f486a50b66 0x9d40ad81450536 0x20c033800f02f2))) (q (q (w 0x161415d805700ca 0x1d202bc04f0006 0x3282033cebf07b6 0x1aa041c6a50d5a) (w 0x81c6ee80831dc6 0x5ec60b406b804a 0x42c2c28e330b72 0x3afc03384cf0996)) (q (w 0x45e02786290127 0x58a083c1070375 0x38cc609411d840e 0x1ad4201862908d6) (w 0x42c76f83c10d46 0x5ee02282770016 0x5ec0ccc45115c1 0x1d408b8017023a))))) (q (q (q (q (w 0x3afc03384cf0996 0xcf431841178012 0x1ac10582990d6a 0x11413b800905aa) (w 0x2e7c2418c2480d7 0x49435a82a102f7 0x1ac04983650c52 0x11413b84cb0216)) (q (w 0x45c75f8067099e 0x1144226840080d7 0x47404985c50c5a 0x1d4033806b040e) (w 0xc9c314406b8012 0x332a049c5850afe 0xb5408e82990332 0x24c08385c5002e))) (q (q (w 0x132c085811700d6 0x134022800900ea 0x1ae75f8067099e 0x5c0d081971cb5) (w 0x38c40838d450b6e 0x3aec43b40938b7a 0x122458c83b10f9e 0x20cc5738830822f)) (q (w 0x238c3bc87b0823b 0x309475b811d09ca 0x8b417c853b022e 0x11e46b980370caa) (w 0x68417d8e1f0c66 0x14bc67982a1053e 0x114049804d04ee 0x5c08385850d46)))) (q (q (q (w 0x132c267810b1a8a 0x2c0338ebf00ea 0x263476b8e968333 0x1e1c40988110f76) (w 0x2c641d881171416 0x47208bc2fb0912 0x309429d8eb709ca 0xbe443b8117065e)) (q (w 0x35cc01b8655045a 0xa7470f82fb08f2 0x5c0cc81a9032e 0x41c6a286a30b0a) (w 0x24c02682770a5e 0x133c085800b008a 0x19c75f80750996 0x2cbc76b88e6809b))) (q (q (w 0x161416a8331022f 0x47617d86af1706 0x17c42dc8f0f006d 0x14bc08b8e331676) (w 0x106c01b41178216 0x65e71985ef1892 0x332c0cb8ed710f1 0x47435186b5022e)) (q (w 0x133c17d810b0a5e 0x3adc3dc41178996 0x8cc2dc85f30ae6 0x157c1c6822f0dc2) (w 0x11ac2b180370856 0xa40ff83c10806 0xb540a3841302c6 0x9dc0048b830542)))))) (q (q (q (q (q (w 0x42c00580450126 0x133c5a280170996 0x1f3c25b879c823b 0x25cc3f8898d165e) (w 0x17c20cbceb70fde 0x2ebc6fe81971c66 0x45c08e86a30d6a 0x1fc43f7898d12e6)) (q (w 0x9dc004852f0d76 0x2c022809300d6 0x133c5a284cb0216 0x1342e28ebf00ce) (w 0x157c201404580ea 0x11443b404d9436 0x13944d18832808b 0x1524022807c80d7))) (q (q (w 0x133c265810b0a7e 0x2b22022cebf00ce 0x276c36e8e250752 0x113431640938662) (w 0x2b242b387130db6 0x16d40bc8016822f 0xfd403e411d9a8a 0x4244ea41978b56)) (q (w 0x26a40cb85b91ae6 0x129c007811d0a92 0x3afc02286a9094a 0x21d20cbc07500ce) (w 0x1adc3ee85f90cfa 0xb5435d8cf30fee 0x182c0024199968a 0x664049887512de)))) (q (q (q (w 0xf04215840308fa 0x19d45a284050362 0xc407e81090206 0x5c00780750066) (w 0x1a942dc807d0c66 0x65c2e284a30d5a 0x129c007811d0b7a 0x1d443b86a9094a)) (q (w 0x1140288ebf00ce 0x20cc31b882a8333 0x3adc4b784e5033b 0x10ac20185f708fa) (w 0xb5420280930782 0x2d14041803301fa 0x4f409a85ab00fa 0x1ab435280510332))) (q (q (w 0x65c2e280170946 0x3c08e85bd1702 0x21dc35484a5094e 0x3afc0338075008a) (w 0x18cc5a2806a80a3 0x280c297854b17ea 0x17140cb805109a2 0x129400786a9023a)) (q (w 0x1d40228877094e 0x3b0a022cebf00ce 0x1914265405189b6 0x13f42654067899e) (w 0x1d62c383e100d7 0x16240be8b410b65 0x97c018827a8127 0x4d60ef89d2823b))))) (q (q (q (q (w 0x24f20cbcaf309fd 0x156c01b41999c12 0x1afa0cfc6fb1c16 0x27240cf41a18b86) (w 0x1b720cfc9c9126a 0x4141b341a386ca 0x12f2082c2f705e2 0x1cd44ae81a58506)) (q (w 0x22920d3c7bb0f4e 0x6a645488ad076a 0x1a2413f8b5102e5 0x183c0c341ad8262) (w 0xa040d641879952 0x30c43a485990d12 0x144428a81870e42 0x34020d6c1310aea))) (q (q (w 0x129400741b3861e 0x111c21541b7894e 0x128c0ddc5f10bee 0x17d20f0c6a9094a) (w 0x7fe35485f108e6 0x82e37589f705b9 0x1b9a107c27305ed 0x62c33e425f8066)) (q (w 0x1a7c0c1418b8c76 0x321c144843d0766 0x26cc4db8a6b0b32 0x60e15381530aea) (w 0xa34135830d1861 0x9ee64382891916 0x972140c54f006d 0xa0e1c58391044a)))) (q (q (q (w 0x12ac0cf89c90e55 0x67e5b389d50a92 0x1b6a140c54d0501 0xd440db428d9592) (w 0x1bfc5cf8418851f 0xce40d142978e26 0xa762ff85b08347 0x1a5214fc3331b51)) (q (w 0xa7c56442a18fca 0xb761da8842853f 0xb9e1288359071d 0x379401380e31b19) (w 0x20f4271881885ef 0x1bdc2d484d08673 0x15dc71c433d8a92 0xe9e372806e86a3))) (q (q (w 0xd440a8814b0391 0x334c20788fd0eaa 0x295c3ec87cb12a2 0x29441a4834b0bf6) (w 0x52c1d388588297 0x3444727886110a2 0x17ec52b87db134a 0x17041ed866e8297)) (q (w 0x8c4111869082a3 0x213c53788368393 0x2fa413142318fea 0x22fa131c7f50eda) (w 0xe321a8c8b30a62 0x43437b43a786b6 0x5040bf43df8df2 0x1bea0a0c5b70b62))))))) (q (q (q (q (q (q (w 0xfd672583e58502 0x100645184e3104d 0x101640e84e310d5 0x103e56085bb000d) (w 0x227c426830711a5 0xeb2209c865111a 0x1a521d6c1fb0402 0x125c43744259c02)) (q (w 0x219a207c40f087b 0x20dc4278cb9060e 0x2b0420785c90d62 0x2b042dd887110d2) (w 0x171c2028bb50c22 0x391c14e440f9582 0x5e44b2427784ee 0x36ac68f8e4c853b))) (q (q (w 0x1a9462889d50a92 0x1a940d04473894e 0x11cc0d0c6a51a52 0xf8c03e84d089b7) (w 0x199c334803689f3 0x6dc70781e089fb 0x357c5228aba89ff 0x275425585491bbe)) (q (w 0x136e252847309b6 0xf9c23480330bd5 0x379417b81248a2b 0x156e69f883285ef) (w 0x156c43d84e30351 0xbde51a82f689c7 0x157e237846d0bc9 0x21744298a5110bd)))) (q (q (q (w 0x13e601984f88b6b 0x138a2f2c6a51a51 0x380c03e44db89b6 0x12942e4851509a2) (w 0x34a44d381a1094e 0x2b2417441a18d4a 0x5147b18e0f039a 0x5dc26d86c30356)) (q (w 0x1aa42f285c30b92 0xdc0db86ad0d4a 0x1afc0d085470a96 0x37b417841778d4a) (w 0x6860ec835305f2 0xcc08d854b1bc9 0x5943f4885c8357 0xcec40387bb085a))) (q (q (w 0x342419c840119ca 0x13fc0d081659d6e 0x134427c85a9006e 0x1f425181b70d5a) (w 0x19940b24339894e 0x151c01b8bf50342 0x1ab42e98339098a 0x128c25384a5036e)) (q (w 0x1b0c16482a50d7e 0x5960bb81ab0d4a 0x1a940b48a4b0755 0x37941c086de8673) (w 0x37f40e684c51592 0x1aa401b817d028a 0x6ac0db86ad0d4a 0x5f42a384f882fb))))) (q (q (q (q (w 0x129c0b285d30672 0x1a9436182c90d7e 0x114c34a416582ee 0x11dc1c281210a5a) (w 0x1f4268856f0ace 0x129c0198547090e 0x19dc508417d8946 0x15ac2b7848d0d1a)) (q (w 0x129c2688d1f01fa 0x103c35286bf0946 0x219c3b987ea81fb 0xce655581cd8d42) (w 0x124c3548b4109fe 0x1fd401b81b70d5a 0xeae3f588668677 0xa421587930671))) (q (q (w 0x6843fa833b02d2 0xf9c07e854b006e 0x103c2dd8d0902fa 0x1b0c15282c902ca) (w 0x124c35281770d7e 0x129c25281b70d5a 0x1e8427a40fd8946 0x5de30585a082cb)) (q (w 0x5f607e86a516b5 0x242418781eb100d 0x270443841a1854e 0xedc0bb41eb8d4a) (w 0x68443c41778a26 0x20dc0f5887510d2 0x174a0f5c17d109e 0x67e560840f033e)))) (q (q (q (w 0x14ec3fa82fb1375 0x2e3443982110dfe 0x21ec11f83b702a6 0x21a4435884f106e) (w 0x1a940cf86c3054a 0x5f40f5840f10ea 0x5f607e86a51882 0x5f42cf8cd701f9)) (q (w 0x21d20bec6a50cf6 0x28bc62d419f881e 0x144c18783b702a6 0x3584251886f10f2) (w 0x213c43a8b4f106e 0x1a940cf886910d6 0x1a945ad817d01fa 0x8bc0c040fd81fa))) (q (q (w 0x6062388cd682fb 0x2bd41ab84530331 0x20437d41999a6e 0x1ac45b384048103) (w 0x21aa06bc40f01ae 0x7ae43a819f8da6 0x1b0c4de82cb05d1 0x36c03786b101ae)) (q (w 0x21ea06bc521081e 0x9d413b42a781b6 0x331c00342778d56 0x14ec10588668673) (w 0xb2457d80068417 0xd5e24c85ce8677 0x214c5df8d8310c9 0x207c6c088208803)))))) (q (q (q (q (q (w 0x20b44188833033a 0x2e8c1548500833b 0x1fd4200820b00be 0x21ec75b819d10f2) (w 0x36c03780d70676 0x66c34b419d8672 0x143c7a4419b8b66 0x21e44088567131a)) (q (w 0x18cc7188e990a8a 0x270436386a30336 0x170c06d806f091e 0xce4153819d000e) (w 0x12540e7419b81ae 0x2242bb8601076e 0x20ac411882503de 0x17c5a185008113))) (q (q (w 0x1fd443484b90112 0x213c29d8bc510f2 0x36c03780d70336 0xd5c1e840898672) (w 0x128c003853f136a 0x36c03782a28337 0x10740dc85530946 0x6742e1819b001a)) (q (w 0x67457e80070112 0x2260a889c480df 0x1bc00385c318e9 0x213c154886880df) (w 0x169c5a34151903a 0x1dc3e4419b8f92 0x6766a186be80ef 0x17042e18c510559)))) (q (q (q (w 0x6e61658c990246 0x38820e7c0fd170d 0x13c58441ef844a 0x80c015404f8662) (w 0x114c1c5838901c6 0x1b2c25885948417 0x198c50442258d36 0x2dc00742a3806e)) (q (w 0xe440f7838a816f 0xab6298886c83df 0x1bec37c86690501 0xd7c1ae87448673) (w 0x154401b433b8672 0xe2626c886c86af 0x20c21e8c5171125 0x1f2200c82718d2))) (q (q (w 0x24062407d8012 0x31600580c48013 0x3a005c00b00d9 0x12c0074047808e) (w 0x15602a800e8097 0x3a024c049001d 0x18c007406580ca 0x1b605d800e80c7)) (q (w 0x35a007c0b5001d 0x129403a405380a6 0x2d62528adc80eb 0x6ca05dc57d0ba1) (w 0x342cd41b38552 0x62e2ba818a8553 0x61a191c5d90645 0x53c73c41878042))))) (q (q (q (q (w 0x1a6c34f877e829f 0x9ac02e8288883b 0x132464b86e8885b 0xd2437544938a5e) (w 0x28fa253c641094b 0x556307830b02aa 0x26a2185c18f0eb1 0xe32258c54b00f2)) (q (w 0x48423c89411286 0x189c4d88a210732 0x172c56886990c36 0x33921ccc259091e) (w 0x84c39444b99ab6 0x1ad45af421388ca 0x3a941ef836088cb 0x186c6858a5b0d46))) (q (q (w 0x7441b044c58ca2 0x1a8c2f883f507be 0x131456486510c36 0x7441d686fe83a3) (w 0x13142958ac90a52 0x74606d861b0ca2 0xa340fd8c6d0ddd 0x2aca0fdc6ff01b6)) (q (w 0x10741f643ad8b96 0x14fc26543f5829a 0x265a20ec3db0946 0x38c450444c58a6e) (w 0x1366351848f0a1a 0x31a226dc3db0c5d 0x48c3b044e3861e 0x13fe29a8d1489f3)))) (q (q (q (w 0x14064ec864b18cd 0x14563a98f7f0501 0x1bf21d3c11b074d 0xf8c32d45378502) (w 0x23cc0db455187c2 0x1dc08345538d52 0x154c26784cb00f2 0x41e2a984ce80ef)) (q (w 0x2adc2bec2810ded 0x123c2ea86908b37 0x36c22d0cf7f0cbe 0x1f022d3c259091e) (w 0x16a6013848d089e 0x173e55b8ab5155d 0xda2e8c34b1815 0x19408c815b140a))) (q (q (w 0x5426a809f0142 0x1a5226ac3d307ae 0x2e5c42a45d5846e 0x213a2f2c83d111e) (w 0xb3441b82c5172e 0x137626e886a858b 0x17a652b880d1935 0xa020a7c14f14fd)) (q (w 0xf92040c0810186 0x2adc1f240c39c16 0xe3c196825c8bdb 0x1e2a12ec11b0716) (w 0x156062800900aa 0x45c5b386230ce5 0x35414086f705ee 0x177c20c840f0d66))))))))) (q (q (q (q (q (q (q (q (w 0x130a2ffc47b1372 0x2302261c35906b6 0x188646388c312f2 0x22ec45b89791169) (w 0x18be2e188368c4f 0x18bc6bd46318d7e 0x18be31886f90dee 0x21bc4398a59124d)) (q (w 0x35ec2dd85c110d6 0x327406d86f90dee 0x21a40dc84048c63 0x21cc43a8ab105a2) (w 0x6140408867193a 0x18c45b389c10c5e 0xa020dcc0810fea 0xb4637c86f706ba))) (q (q (w 0xc1c466435d8fea 0x20ea317c899108e 0x165c53589fb1212 0x18c63f087b71002) (w 0x20da310c6211081 0x1f843db859702a6 0x188475b8aab093a 0xa9443380db109e)) (q (w 0x98435f85c70d86 0x189e55886268c43 0x213a31dcab1107d 0x219c310863b0c4e) (w 0xa941ae81b905a2 0x98435f85c70d86 0x18ee30588788c4f 0x19064688c851139)))) (q (q (q (w 0xc140d08aa91129 0xb44433863b0c82 0x1274318463b8eb6 0x210441f83bf0aea) (w 0x21d4427863b1086 0x189c37b875b0a92 0xa941ae81b901b6 0x98435f85c70d86)) (q (w 0x21c4554884e877f 0x7ec17d85f9106e 0x6e4152835d0dfe 0x7ee3618261077e) (w 0x21cc43482fd038d 0x1cd43b4884f0de2 0xba428785610fc2 0x15241ac81fb1556))) (q (q (w 0xf7c1a180370a5e 0xefc37c8c6d0dee 0x36c37285c704c2 0xd740dc82d110ce) (w 0x73443c41c78d7e 0x7362ba85d3081e 0xb440e680db0879 0xa9435f835d0372)) (q (w 0xbda0e6c1c70d86 0xfea0fdc6fd148a 0x17240c081fb0a92 0x1afc0dc82d1039a) (w 0x149c4934181838e 0xce4435886f10e6 0xb242e9840f0986 0xd740dc80db0302))))) (q (q (q (q (w 0x21c40e386c30d7e 0x1ebc43a41818372 0x17345968be31212 0x17e47728b42838f) (w 0x144c27986d10816 0x201c3b481c70de2 0x158439a87e10f5a 0x36c43383050dca)) (q (w 0x2cb413141c786b2 0x399445981331652 0x2b540e38575117e 0xd0c297828106b2) (w 0x1be437b8561060a 0x1ac46b28d431a92 0x1b940dc835d0302 0x4ce168886701b6))) (q (q (w 0x21d41b6823f106d 0x60617f880b0e2e 0x21a40c089e910e9 0x21d419c8a7c8303) (w 0x219c0c0834310e2 0x6e61688de28303 0xe220e3c6b3052d 0x1acc35f80d50372)) (q (w 0x207426e81331372 0x4cc43686b301aa 0x3fc4ea41339562 0x1a1c01b856f0373) (w 0x7362a4865f0cba 0x15242e982c3039d 0x6740e68d430d86 0x347401b41cf8266)))) (q (q (q (w 0x73c336866b067a 0x4cc0ce81cd0a92 0x1e5c0848338839f 0x7ec255803683f7) (w 0x6742e08133039a 0x24d46f141cd839e 0x7344c286fb08e6 0x6760e78549033a)) (q (w 0x132c04784730bd5 0xf5c2428a0308de 0x1b0c0e7819d0066 0x67609985491a86) (w 0x286c1dd86b10a59 0x23404784030d86 0x11dc2b385eb01c6 0x36c019848508de))) (q (q (w 0x8cc652408d8266 0x4cc04686fb011f 0x7365228d4c811b 0x2d9c4d5818110f1) (w 0x73e36182a504c2 0x100c1d88ce710f1 0x17ac04b850f10ea 0x121423784770ace)) (q (w 0xcec49a835f1556 0x1b0c37d8133039e 0x1d720e7cb671356 0x33841d8898f04ca) (w 0x2b2429484031c2e 0x12142378567012e 0xb3c4aa85f90ac2 0xd7c2408d4d1556)))))) (q (q (q (q (q (w 0x67406d86e50676 0x9845b389ab0d86 0x4cc11981cf0bfe 0x1da411841fb8df6) (w 0x1abc2b987f50fc2 0x2c12180490096 0x14ac1ff85610136 0xbec07f80710ade)) (q (w 0x73437f8361059e 0xa940e785ff03f6 0x1b0c4d58b6704c2 0x2340ce86e50d7e) (w 0x12609986fb0466 0x18bc131860b1539 0x17c3da404b9e8e 0x15843b68735050e))) (q (q (w 0x23613386e5033a 0x12c59681511502 0x3fc7a3856b0a1e 0x327432883611a92) (w 0x1acc09986fb0466 0x219c372819d0ac2 0x31f2025c0491aca 0x143c2b5856701fe)) (q (w 0x3d1c3f088010da2 0x8cc6a48aab1686 0x158435981330df6 0x219c13386e5033a) (w 0x73602580491aca 0x1f542bb8b2d1089 0x201c3b68735011a 0x1b940ce85610da2)))) (q (q (q (w 0x1acc6a48f4704ce 0x1ac475b8d6510ce 0x3fc152856b0a1e 0x19ac2e080370d8e) (w 0x8cc02581cd0cae 0x12e02481330df6 0x21a45a18c77106d 0x19742f58b2d10ea)) (q (w 0xd7c6a48037090a 0x1246b2804b0676 0x4cc31986fb0466 0x14b422784028093) (w 0x159c3a98121002e 0x8cc01b848508de 0x1ac437d8c511446 0x3532025c20d01b6))) (q (q (w 0x2d9c37d837d090a 0x4a402586c31356 0x152024c1330092 0x12e17882f9063e) (w 0x1f1c40086d10741 0xf142b087310fc2 0xe042b884030a1e 0xbd424483bb05f6)) (q (w 0x1e0202ac0c517ca 0x25dc02a80270242 0x2aac02582651b86 0x18844364027802e) (w 0x3adc31480270fea 0x153c31980db0dca 0x8b4113865f0dea 0x2d6c10689b90cd2))))) (q (q (q (q (w 0x124140866d0d86 0x10a013c19d0266 0x210440c80ab00e6 0x165c0b381530bb6) (w 0x1cc43de87630eba 0x1b74199828c8087 0x213c5ce80430bf2 0x1fd43f0876910da)) (q (w 0x9c0cc855710ce 0x36c3618b5b054a 0x19a43368aab033a 0x26e409980490502) (w 0xbc44334027841a 0x21ca021c2fb060a 0x21ba025c7bb196e 0x201c36880558a26))) (q (q (w 0x352475b80430096 0x9c35386b11aca 0x197c37a80db041a 0x1241408669045a) (w 0x144c3ba40278266 0x219c17c886f014a 0x200439a876704ce 0x3adc02186cd100e)) (q (w 0x1ac46b28d490ac2 0x67406d86e50d4e 0x8b432f86f50a5e 0xa04334866d1556) (w 0x12a039c1330092 0x12414086690cbe 0x12e03982610266 0x2360398261106d)))) (q (q (q (w 0x9a42088af90025 0x334c3a8819304d6 0x21cc3df823f157a 0x4e0a9859710d2) (w 0x2ae2fc83f71d6d 0xb3c04288750026 0x2aac32f83eb0c66 0x12414086690cda)) (q (w 0xa9413080270266 0x1f3413e80730d86 0x21ca009c08d0096 0x219c3178267157a) (w 0x19a4336865f0026 0x9c09980490502 0x21bc046807304c2 0x67406d844901b6))) (q (q (w 0x132025c84f0027 0x12242b8804d87d2 0x332c1928e27018a 0x331413982f105f2) (w 0x67406d804b01aa 0x19b437a854d0a9e 0x4cc0248281045a 0x12e03986c3004e)) (q (w 0xebc43883c514d9 0x1d741d8887510e6 0xea435586ad04ca 0x14a4217804d199e) (w 0x4940bd86df1592 0x21e420c81a30bf2 0x35466281810aae 0x15342a7819d01b6))))))) (q (q (q (q (q (q (w 0x19a43368aab0cbe 0x9c09980490502 0x1cc36182a504c2 0x4e009884f0096) (w 0x1ef44508bc90779 0xb5c3fa8f2d0e62 0x2a2c43640279556 0x1edc4af887110d6)) (q (w 0x219c17680ab0b2a 0x6740998633004e 0x155c0098cd71556 0x4cc14086690cbe) (w 0xcc2af4027833a 0x335c2e982c905ee 0x1b0c35f80130266 0x1a1c38580368093))) (q (q (w 0x1bec11980490cba 0x9e09986bf004e 0x1fd47a3850f0ef9 0x2d0c07f835f0ad6) (w 0x27d426180371556 0x12609982330cba 0x21c2025c0331469 0x1c5c720827f1332)) (q (w 0x201c4058c2f0f76 0x1df2026c3431212 0x30cc43387f5060a 0x143c59a804d1a0a) (w 0x2aac5a181110ace 0xdc333846f08da 0x1bec11980490096 0x359400981330c66)))) (q (q (q (w 0x67401385611a92 0x1eec0f540498dca 0x2d0c0218c3b0026 0x1bd4334865f045a) (w 0x35946a480490502 0x9e09980270d4e 0x19ac06182811479 0x4cc01386570cda)) (q (w 0xedc43540278026 0x1b4440387bb0b2a 0x21e45a18d0505fe 0x143c07f85ed10ce) (w 0xdc55585670ade 0x197432886870502 0x18cc2e9840f0cbe 0x26e4009819d0266))) (q (q (w 0x1acc36182c30d7e 0xbdc37d4049804e 0x163c336866b0502 0x1acc4dc80d50092) (w 0x4e0998013004e 0x21d4434860b0589 0x9e5ad86c310f2 0x10ba024c01310f5)) (q (w 0x132c5ac83af0a8e 0x284c1088f1707c2 0x219a026c3f700a6 0x124026884f0ede) (w 0x1afc0138cd70336 0x1aa40cd402781fa 0x9e4de8026809b 0x1a4a039c28106ad))))) (q (q (q (q (w 0x268a042c0f11b0e 0xd32046c63f0a66 0x2ae27f872918aa 0xa6a06accab07c9) (w 0x3f635a833103de 0x17c2088c3b30b31 0xedc40241218c9e 0x4a63588210824b)) (q (w 0x21ca099cbd311a1 0x12643a80490c6e 0x1ee0bc807b1315 0x16c42d983e31b31) (w 0xf020b3c6a9036e 0x1a2c204839f0b52 0x5ee24785c7002e 0x4be29d8263025d))) (q (q (w 0x606014845316c9 0x38bc2098633025d 0x11242ae8031161e 0x21c1bf412f8a5e) (w 0x3c0401b8cf10362 0x309c09783d30a96 0x9406e8b6502d2 0x1c6e486770a5a)) (q (w 0x2544f8840f0026 0x2f542b784750122 0x26ac35386a50d46 0x23fc04b85710302) (w 0x171c24786c702f6 0x946138b64810f 0xdc32785450a5a 0x604043850d1c5e)))) (q (q (q (w 0x15bc23a89ab0d46 0x2f5447f80970ae2 0x171c363848f081e 0x11bc717408782f6) (w 0x133c2b7812f006a 0x1a2c33b8091012e 0x286c154839f000e 0x103c00986a50d4e)) (q (w 0x1b1c0bd89f1091e 0x2464d580870b8e 0x307c04b8d170d15 0x5ec2e386c70122) (w 0x11445b24091810e 0x123c04380910052 0x345c20340878b8e 0x4c18a40918812))) (q (q (w 0x219c3b8887a812b 0x41411785b2812f 0x6a06ec2f10a86 0x3942b8878507fe) (w 0xcfc100802b01d2 0xb2c091838f0716 0x286c79240e99932 0x5c26c83d50812)) (q (w 0x123c45c89c103ca 0x262a097c5c1010e 0x2142f8416980f2 0x5ee1728ca6810b) (w 0x33920c0c2ad10dd 0xec4ab419993ee 0x10520cdcce7097a 0x1e3c0cd84310766)))))) (q (q (q (q (q (w 0x87c31f80f311fa 0x201c3d386e90dda 0x182c365880112e6 0xed4463419b89ea) (w 0x67625483510a62 0x3dc32683490f89 0x6060c086e881ef 0x73618a86b316cd)) (q (w 0x73e10280e50055 0x15ec0f5c26d0fc1 0x118423184f283f7 0x8544da4205879a) (w 0x8c617f8a70843f 0x14b2056c0ad0979 0x38ea121c029004a 0x48c623838f173e))) (q (q (w 0x1464538426184a2 0x5b464c8a5e84c7 0x233c2be427f8b86 0x21d2146cc511c02) (w 0x2d0a14bc98d1212 0x5b420042a98bb2 0x263418286c90de2 0x161409042c3936e)) (q (w 0x32463482c3000e 0x26dc4c6830504ce 0x70414b8b4306d6 0x241c1a385f91cf2) (w 0x3d2064c777131a 0x16445b481cb0606 0x99c5b083ed0af2 0x185c3bb89b7060a)))) (q (q (q (w 0x144c36886010c2a 0x3d64c68305092e 0x1f545bf412190de 0xa5e1828267050e) (w 0x17c41d827f1041 0x1b1c15282870faa 0x9f44f388990b76 0x26dc4c6830504ce)) (q (w 0x32609080070192 0xa9416482cb052d 0x1b1c2dd887484ff 0x26dc4c6827f13ce) (w 0x3260648121000e 0xa9a090c02d015d 0x31a4464427f8192 0x3244c683050026))) (q (q (w 0x2da417140c984fe 0x9fe3bb84a10bba 0x3bbc29b87d105cd 0xd642be42978ca2) (w 0x16841638050854f 0xa5c7bf8251091e 0xa9c06a89d50a6e 0x14643980c90ca2)) (q (w 0x5fa14bc0c910ed 0x121c24781431a4a 0x1a3c34885b30b62 0x1de415585a4854f) (w 0x36c06489b704ce 0xf444c683050d9e 0xc1436780db0d92 0x301c44a42c3931a))))) (q (q (q (q (w 0xb163288657112e 0x39e475285dd112d 0xb262b985f90686 0x9fe2c1860904fd) (w 0x1e3414082c90df1 0x263469782c3058a 0xb7a164c2670eee 0x17c40e082c90632)) (q (w 0x15cc162827f112e 0x1ddc13388930f1a 0x34bc21f85f901b6 0xb0c4c683050d9e) (w 0xaac651878c84ff 0xc1469789b704ce 0xa5c13f82c3131a 0xa5e173828084ff))) (q (q (w 0x17e413f82a900a1 0x15b2028c98d1a5e 0x233c76b427f88da 0xaa6182898d00a2) (w 0xc144c680511dad 0x314433380368587 0xaa615482c31b56 0x3546d5866b1b59)) (q (w 0x34bc30588dc81ab 0xb0e4c680510192 0xb1669782ab1ab9 0xb845ed821703cd) (w 0x230a164c30504ce 0x79c73c42df98d2 0xb8e016834503cf 0xb8c05784ed1985)))) (q (q (q (w 0xb7c58182c90076 0x1c9439d875707a2 0xa1c58281f30e1a 0x10fc16182c512c2) (w 0x1441548d2f0d9e 0xc14364826701b6 0xee3bb89b7131a 0x39e44f081211795)) (q (w 0x1743c680af01e6 0x34bc3bb82670966 0x263418b83050d9e 0x1cec3ab81cb0a26) (w 0xfbc1f6870d0e4a 0x34bc21f877704ce 0x263418286cf01a6 0x17644db83050516))) (q (q (w 0x99c4c68d2f1686 0xa2c4c686cf0966 0x1464db8267060a 0x2bc01680f303cd) (w 0x99c49181cb0082 0x1d5c386873b0eee 0xc14367843f0e4a 0x1444c68d2f03e6)) (q (w 0x278409584ed005b 0x1b3c02887771cf2 0x115a020c98d060a 0xd3c07a802d0002) (w 0x164439d878d0082 0x7cc3bb82670e1a 0xc14367843f00a2 0x263418b898d1a5e)))))))) (q (q (q (q (q (q (w 0x1092000c03b10f6 0x29ca016c11b0aca 0xa7c60f403b9686 0x143c22982a08083) (w 0x3e007802a80a3 0x25fa057c2c71a79 0x34e2d383990c4a 0x1ca057c259015d)) (q (w 0x1ce2cd8ab70cba 0x46c1d38b9f0ad9 0x169c12c865d006e 0x123c559828115a2) (w 0x46459540f38b96 0xa8c2d981791b22 0x3d62e183fd0b0a 0x3d432785af0239))) (q (q (w 0x170c00a83d507b2 0x1a940b440f5859a 0x6040608e98823b 0x277c48483d08243) (w 0x47608e8e2882f3 0x2a620c0c17910f1 0x604060886713ce 0x2b520c0c6b11aca)) (q (w 0x3d61fe80f5023a 0x1a942e1807b03d1 0x262a03dc3fd006e 0xdc03d854b1a3a) (w 0x170c1f083e30112 0xe24352858507fa 0x2cb40c0407b81ea 0xe240908811131a)))) (q (q (q (w 0x4c21b887510f6 0x170c03d85b10c66 0x16c433180670b0a 0x1a942c285c300f6) (w 0x21da033c5c31602 0x8a40bf407b881e 0xc40824089827a 0x2c420f802a81eb)) (q (w 0x1b60ef81d700da 0x27fa082c2db0dd9 0xf6c03b411d8ab2 0x154c482413d8b8a) (w 0xda0c0c3db0b8a 0x151c24c41cb8e82 0xaf402080fc83cf 0x305a020c1230006))) (q (q (w 0x3f6247875304c2 0xa0a0f4c003106d 0x7ce1218489065e 0x80e1c882030505) (w 0xcc409186110dba 0x1a9c00182bd10f2 0xc15e8202850f 0x1224591428b8246)) (q (w 0xa2e145832f173e 0x1b2418a89951ecd 0x32ac23780368543 0x15ba151cc511b56) (w 0x974086831107fe 0x48c00182bd006e 0x9741198c2c84bb 0x97609182bd08de))))) (q (q (q (q (w 0x16e40bf8e551901 0x9d435582bd04ba 0xf54001817b0246 0x102c177425d994e) (w 0x18dc154c3230776 0x21cc17d832f0aee 0x395411185f1070e 0xaf42dc817f0452)) (q (w 0xf5413a86ad0d56 0x21d4001860b194e 0xbec154832e8447 0x89c43983870aee) (w 0x21d43058cbf0466 0x33ac43942278c66 0x63417787bb083e 0x1b3456683bb100e))) (q (q (w 0x9d630582fb065e 0x25cc5a584931761 0x1aac33f87d71ece 0xaa643d88750d5a) (w 0x43428783ff0ad1 0x23c1b489f90142 0x8dc1c383431dfe 0x16ac11382750552)) (q (w 0xa8c43d82230c66 0xa2c150817b0c16 0x1ab435582bd10ea 0x9cc14381e9194e) (w 0x3d9a0bdc1230006 0x5ec0f4cc1f01fa 0x137a0bdc2bd0246 0x3d9a111c123052e)))) (q (q (q (w 0x7cc2b542278a92 0x36c11182270ea6 0x1040918003057a 0x1d1c7b341f382f6) (w 0xe2c14d88f5006e 0xcbc10181ef0506 0x15bc26f8489090a 0x5ec0918003057a)) (q (w 0x150412185708447 0x23d4086803708d6 0x80c0f782830716 0x3d9c5db8bba846f) (w 0x21c443985850be6 0x56431986390c6e 0x15c42878453088a 0xcbc18d832d0912))) (q (q (w 0x48c001823705f6 0xaf40bd804110f2 0x88c29781f310f6 0x7a443a41598cf6) (w 0x56615e812302b2 0x25cc3b38a550335 0x182c0c886cb1002 0xc520bdc513092e)) (q (w 0x3d9c0c8c041083a 0xcc435a8a4e8337 0x184412e87a883d3 0x21bc24b826508ca) (w 0x7a40ac86bb0fe2 0x2d2c0c840418082 0x307c06d8f670a7e 0x21e402a81230a1e)))))) (q (q (q (q (w 0x1fcc43a40558082 0x21e40ac8c1f0323 0x7a602a81230082 0x90c3a9848f0505) (w 0xbec091800303d2 0xaf40ac805514e2 0x32a0f4c04110f2 0x13cc27a887b020a)) (q (w 0x9f41b5852f044e 0x25cc3f8877b131a 0x29c424b86bb0fde 0x10443c815900aa) (w 0x3d9a020c86f03d2 0x137c0cd40559696 0xf402080db00aa 0x144c3f9403d8082))) (q (q (w 0x7da02ac8e10083 0x80c19b40cb8442 0x852082c3310506 0xf6c3cd84cf0b12) (w 0x85404e41598bfa 0x2ad40e5409d80ca 0x48c07e8c1e8337 0x72e1478d0681fb)) (q (w 0x21a0f4c8ed0461 0x211a0f9c16d1172 0x230a0fbc843076a 0x6762548531033a) (w 0x32e1c780cb05f1 0x1c72101cb4d10ed 0x33ba110c6090c0e 0x1b2a111c6690cce)))) (q (q (q (w 0x332c3fc42279686 0x132c1f18de4846f 0x3adc2c685f484bb 0x4346bc42658bf2) (w 0xa0e31286e084eb 0x2e3a109c2130e39 0x3c82143c71306f6 0x412145c3a507ba)) (q (w 0x282082c2bd0246 0x25f207dc0fb0206 0x24c42ce410382a6 0x122c204428f8d76) (w 0x13044e742978b96 0x40e15781028543 0x1a151c05d1225 0x1c8c39e42a9883a))) (w 0xb1662185988587 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,905329640121639065),(2,138548666663033),(3,16711991515),(4,981874339568910491),(5,107214464581781),(7,7527145383217088184475),(9,2089209),(17,2988723862498156314652),(19,9187577558972260483225),(22,72846488553451620104798369),(23,222656339492894),(28,208915598368797),(29,1053911040402358328),(30,905329640121507961),(32,563016481458839608),(33,7010564482210179031093),(34,136354945474712),(35,106663500800149),(36,136905305702511),(37,1080985969782939807),(38,1049465722005807257),(39,1139537712271237289),(40,4888607946849123287987092768407612),(41,1139547611298750651),(42,76775644550206613824954424),(43,4868365159487937339417254643966105),(45,11363487116369768685587),(49,873787398689071253),(50,873797844385079445),(51,1121531013162131625),(52,7121289991998116544671),(53,8560329705974398599366),(54,8670884048183659585691),(55,136904902926505),(56,122060555935897),(57,17114734779),(58,127558852731075),(59,8560329699925943459993),(61,16980516984),(62,89620802109591),(63,544997684500004920),(64,17114652859),(65,950360688592978072),(66,40047821170884991263719642327080763560),(67,1121528811856855208),(68,11476992167),(70,4686017992405652463672),(71,131405465510039),(72,1044949476451098760),(73,8560329679583434801315),(74,138555177173222),(75,1144046259231064117),(76,67405510478729426813247624),(78,64986920969748765557915801),(85,117582129842010983993188398),(86,57496007535188843879516166207763333148),(87,8892235973167320187033),(90,122060220735683),(91,986394981894955163),(93,13355929156956256428111),(94,986394981894971547),(96,16711901371),(97,17114652862),(98,981891931754954907),(100,1878137942200246325),(101,4868256207162441401272103788085402),(102,11806208975238511067165),(103,53175285961242823747539360430483111965),(105,1139543210366345385),(106,17114652865),(107,139104932937947),(108,10403119253),(109,2089179),(110,5152306513329557579990801675862186),(116,623997042553401667863033741465),(119,210015244001311),(120,1044962122311000235),(121,1148550409621086377),(122,76773873942032803291283615),(123,572013781887344681),(125,828749753013706888),(126,8892299027961760645273),(129,544964695325745172),(130,9335133471322622197913),(131,8560329699925943459990),(135,23576193511987594215571486),(136,195719646961700),(137,64474048443959804428725739461720383513),(139,9335151511562406502572),(142,1148550410560725182),(144,14094433986281942802542),(146,195720318378057),(148,139104932946107),(150,140203907358895),(151,1121528813870194856),(153,9372081028507380973679),(154,1058449279075770522),(156,12212032834112997130280),(157,8892402629447102455981),(158,1040449724912836761),(159,1044962122311262374),(160,8781695141206178513064),(161,1044962122311016623),(164,122060556214425),(165,445696801706969278885585698857),(167,4612100383681926307882),(168,105565197107257),(170,107605761648993897411944493),(172,596757225156455092429419511961),(174,71335294173754012357468323),(176,98967523492005),(178,14056842373115293614106),(179,8781695141207319666846),(180,118211594150041),(182,136905372278937),(183,1139540462862434485),(184,1612350795918204963),(186,1914091971288031279),(187,4612194975217959215145),(188,114857251004293201483669557),(189,572025879736860763),(190,126456656363687),(192,1040453574143320233),(193,15385048463973070217236),(195,911231467481445197567542747164),(196,195721459155021),(197,13578415989046484197455),(199,229256563843149),(200,1080932638166581304),(202,70427050282542497671717024),(203,76169411041232688092954773),(204,210564866211931),(205,9408924967162288283806),(206,628949711139082004442771349599),(207,195728774856817),(208,563012080190791721),(209,9335151511563211808925),(210,102762089237485598804434981),(211,127243058490654418304270389),(212,9298240003517442941000),(213,1080982121492258975),(214,275402997568442908734746769877891544500447111664689170),(215,1044962122311262411),(216,1058450378587398298),(217,11363757335096190074905),(219,14430134434),(220,140202162266271),(221,71939757254718455763452074),(227,139104932946101),(228,1085497268139057319),(229,604186678928520290956194832565),(230,9372081033455855018165),(231,112162870960277),(232,9408979020804519362746),(233,8671010170415783207082),(237,140202632421583),(240,8781708643209840279722),(241,1053937981793280162),(242,9187523498183606452417),(243,127008023134415),(244,6198669025246458683451),(245,1860040527677186083),(246,11216124833512066236456),(247,72542670466868098660343968),(249,136905372541081),(251,8855473075662380572712),(252,69823841733316148160954516),(253,227054654545955),(255,1062978718837366954),(257,136351522816057),(258,7018520887577743580537522093613122),(261,8744752092571600650424),(262,136902688121001),(263,846779546430947482),(264,139104597401787),(265,33551196717980477080977436),(266,968380583385440407),(268,13909417057456738754619),(269,13909408017268712341533),(270,886454532439454422123831173156),(271,986406528914571417),(272,1747465382212231196),(273,1148549312391143611),(274,1711563579860025427),(275,208922913775708),(280,4612231004564197171256),(282,1643068319514160961698552676130850),(283,7527113854721564467354),(285,8518926508085489961989639883890732),(288,12433393762997511749672),(289,138553297944749),(290,8671014676765800259753),(291,1630372891680661578),(292,105561505374261),(293,126457259958374),(295,927847638929727662),(298,8892389092256921264297),(302,72544072572557133165953184),(303,139651869835455),(304,72845935029516825112469657),(305,4612231004014105788445),(306,9298239988122267181165),(312,2435231455098773454866),(314,122608902725799),(315,8560329699924802691240),(316,846779545894019226),(317,93089834053773384032223252),(319,1076482371497877664),(320,17114587310),(321,1139543211641512124),(323,1139544861915390108),(325,5152326321881675633144491742388419),(326,140203907702977),(327,544994933103591460),(328,8781690621113876734121),(331,8892253991965688144008),(332,846777897163456660),(334,8523413693780588830883),(335,9335137990316217794720),(336,1612349146651156567),(337,2804202365919269502997),(339,596759038729728527850492575912),(340,136903896260809),(342,117656267776091),(344,98966248038457),(345,8892199941622730186912),(351,139104932602037),(353,158884665081886),(354,1752095972680564754),(360,17114710203),(364,107900798860221099312390203),(366,8486258948471169884200),(371,9408924951217289158816),(373,1080992568865448047),(384,132505916776608),(387,3800398610091699773481),(389,69293758047160790948467864244087668764),(392,860288694569083016),(394,139654890127590),(395,208915598319645),(398,9039976580387846873251),(407,112163139592373),(416,9298226471827102138524),(433,139650863194298),(434,131957302050973),(440,7416460405278793474198),(442,71939609631197679930515607),(443,1720503715952058462),(444,117661166936150),(447,74055377348943474150629534),(452,1753240),(457,1058459174680486046),(458,1486237360290619461),(461,8892402627248079364297),(462,126034132625999394608021571),(464,13209003790334295916614),(465,8670893063630996660410),(468,73753219748578353382531220),(469,11364032117903096520760),(470,9408924959464767217833),(474,69827377897575),(483,574473699359187614264108327065),(484,31133049908326391303356434),(485,15238762559019636187170),(502,229253677752355),(503,208915598319661),(505,986394983572717723),(506,229251932921891),(507,139104597409979),(508,532369834121964319396653621384),(514,1638552),(518,911181903994965917928767979572),(519,16980582641),(529,9039990093386020774063),(530,8892393622246639665310),(534,1387139475112755219),(541,1148552610925994159),(554,13577312605488443564077),(557,13135162773048053366836),(559,210015244394575),(562,139103993077941),(567,16040714400),(568,1121530461124108441),(573,139104932552885),(576,139104932954299),(577,1139544860908953760),(589,616564265748123183981583212737),(594,1720444884026400815),(595,1720444884227727407),(597,17114521775),(599,11363568181163262910514),(600,1040449724912754841),(602,61662338072320388378099860),(604,14020606462192798883898),(610,1720444884227907663),(611,7084306412612870471737),(617,70428452388231532109947030),(618,574469165407708168995638419609),(621,1103509467558502601),(623,1085489569477435545),(625,1711436583984963637),(627,139104597409973),(636,1085473625820438681),(637,213312839983132),(638,140203773485214),(639,1720444882751332383),(640,14094924830806597451855),(641,140202498253008),(646,8892375605650315149487),(650,9408924974858399916185),(651,1135012665455501376),(654,34156213174254879254159401),(658,4888635188481643178656563182698664),(669,139650863153215),(673,76775607953990680858476714),(680,72846340961481333786484887),(682,138551351525437),(685,9372081028507381202968),(688,14362329171),(703,71637488735172821102379162),(704,1720444882952609823),(721,7261417106009994342781856164159518),(723,1085497266058829993),(726,8486367067297953923135),(730,594281948101790429818843988009),(743,140203907539131),(744,115464222261397151128420383),(746,1085498367919390769),(749,310777513829957650),(751,140201625649338),(753,13355938164705535516714),(754,60453375341196063496044616),(756,314470926191660838108038438953),(757,999913479371735192),(776,16980517045),(777,8191322758108666937497),(780,869298093988061337),(788,138554573168874),(789,9039976582034362949807),(798,70125113998057619821199513),(803,9039976582587138564269),(804,1139540462862344379),(824,9408924967161751404730),(827,1135028616763637949),(828,8560329705973794463902),(834,9335124487216131694765),(860,227056064094258),(864,1085478024403820697),(866,140203504885953),(873,195728774144073),(876,9335174003719872667816),(895,139104597401788),(896,213859441066002),(897,105563317805120),(898,216058464321554),(899,11364059073522444943385),(900,218257487577106),(903,963872586918969395),(904,4612194985665668808784),(905,139103993299125),(906,3481897),(907,3547457),(908,231452701007907),(909,1720444884228071486),(910,213310356422684),(911,167680623869980),(914,222656205258780),(915,230905831186492),(916,213860246470686),(918,217708537167902),(919,6247175295915980665716711136411677),(921,224855362748446),(922,231453774987314),(923,89620667891861),(924,3219739),(929,1720514709994455131),(932,3252519),(934,3350823),(935,1711436584052072507),(936,3547433),(937,122059750908057),(941,17114685633),(942,486442641329258546),(946,1135019818925662388),(947,3383643),(949,1720444883556851791),(950,3449141),(951,9187528014422650347573),(952,1080956278068961333),(954,1558297154291458074),(955,3416379),(957,3416411),(961,1080994218401947820),(962,869295893421129864),(966,229254751731762),(967,3219787),(971,1080995317913796767),(972,58337681405931763935813792),(977,140203706212542),(978,3416405),(979,3449173),(985,192969525542942),(988,544994935116857380),(989,3449189),(992,990906280116977816),(995,3481959),(997,3416427),(1000,8892389112048935887009),(1006,3481969),(1007,1860040527677186101),(1008,227055728476210),(1011,37782916629923850497703956),(1017,563016481458847800),(1018,12483723315),(1020,846779546229661850),(1023,7121258451955640090760),(1025,206716306726965),(1026,195720318378052),(1031,136352328220729),(1069,9372081028507381432372),(1140,73751559392991281612267577),(1141,14362935417),(1142,92367097438265),(1143,105564391546937),(1147,4464553463685533098037),(1150,215509513912350),(1151,9187564030580252770440),(1154,1040453574143393993),(1157,139104127639708),(1158,2988723862498156331038),(1162,8191322758109472342169),(1164,216059135492124),(1174,1148548761293119647),(1178,140201558532283),(1183,905323042246467737),(1184,1004408832393609375),(1186,3383659),(1188,72543777415646953178988704),(1192,1630365194897940522),(1193,1071985917487964323),(1195,26374594578),(1196,1062978718233108643),(1197,195720318345252),(1199,3383655),(1201,139104060186805),(1203,118211459940511),(1205,105561639608379),(1206,8781713157805590405283),(1207,4464621033075992297528),(1208,544996034964029478),(1209,3383679),(1210,4686017990754640027704),(1215,139101912703165),(1216,1148550412171329694),(1217,8892199941622528811161),(1219,4686035980413735182361),(1220,604186374962882274493014966424),(1222,3416445),(1228,1603350194404778020),(1229,210015244378174),(1230,134705074331798),(1231,563016481458626613),(1232,27649843256),(1233,572023680512278584),(1234,3449209),(1236,1040453574143320214),(1237,136905574195401),(1238,122059750940866),(1239,4686017992406457630776),(1240,139104396091548),(1241,3416421),(1242,14698602646),(1243,3416373),(1246,16711590041),(1247,14020606465495427686492),(1248,136905574195431),(1249,113262516822174),(1253,1612358493171146790),(1254,544992184458739750),(1255,196819964190790),(1256,1612358493171146822),(1258,17114521790),(1259,9187442425141090525320),(1261,139102986444981),(1263,208915598811228),(1265,105563922063512),(1276,4686036005156035461182),(1277,1135006073419169829),(1278,27918278712),(1280,8892375605650315206863),(1281,118211393167510),(1283,1121528814205739183),(1286,1121502420356219016),(1287,869287647083937928),(1290,1080992565509857332),(1291,139651399532665),(1293,14832672962),(1296,130307833176236),(1297,140202632339649),(1298,139103120662685),(1304,1711436584052072501),(1305,139652339056761),(1307,23891632205),(1308,1612420065151172646),(1309,1612358492768493606),(1314,113812339941562),(1315,8892199942722308923552),(1316,131954818097264),(1317,103915929796773),(1318,195720318378020),(1319,139104597270716),(1320,4685981960308353646633),(1322,1720444884228071518),(1324,16108044397),(1326,107605761581434954997710884),(1328,3449191),(1333,1603340847884443689),(1336,563016480049299512),(1337,563016481123303480),(1338,209465488818270),(1340,855787295844245658),(1345,106663500767381),(1348,1603343596931948585),(1350,1720444884026400827),(1351,8781695141208057520291),(1357,140203505017054),(1359,579420623001267815917592363094),(1360,195724143591527),(1362,13577312604387119996973),(1364,32644797429120939409686569),(1365,15705358435),(1368,17114710231),(1375,13135135721761327120452),(1376,16980582632),(1377,8633941019887496151101),(1379,923343489412317364),(1380,16980353196),(1384,1085498365570457769),(1386,1753288),(1387,905329639316201622),(1389,6789163017631221293095),(1393,1139515171880214698),(1394,1638521),(1401,12080865429),(1413,9335110951675620638893),(1414,132507057873052),(1415,1004406083547447455),(1416,242661032893111665791353634836),(1420,8560329699926614810820),(1422,1085495068512084144),(1423,7121289990348714778777),(1425,120960239280281),(1432,8892393615647422398622),(1433,1720480623255085150),(1438,8892402629444485013660),(1441,15704498285),(1442,92369178271801),(1444,1044957722989633672),(1446,98967321780281),(1449,864790095776915513),(1450,126458199302230),(1451,229255087276082),(1453,136905573802137),(1454,1139541013624791229),(1455,139104597401793),(1459,136905574113481),(1461,206716306628649),(1462,38386272807148185243189276),(1466,3505286745255513014302),(1467,13577312605486631624745),(1470,1693459025088544889),(1472,131951596871792),(1475,140202632470738),(1476,1080978823360110792),(1477,1657421977235603536),(1482,131955422748872),(1485,11363487114170745634845),(1487,15906611389),(1488,128657222557782),(1489,8855491103255029473344),(1490,115461271246285942704291899),(1492,138554573168797),(1493,11585406543835483824178),(1496,1040449725517078678),(1500,932356736383549611),(1511,1135039063399309484),(1512,208915598368813),(1518,999917328870367384),(1520,1053954476615459010),(1521,117660630319168),(1523,1720444882952659003),(1525,1053947873505157184),(1527,4612172439626495467540),(1528,1062978719843958959),(1529,105563317805113),(1531,1855551773201891388),(1536,138551887888505),(1537,109964048670784),(1538,1603343594918682665),(1539,1878059875398467634),(1543,139103053553853),(1544,15704399981),(1546,70728359125483854521466920),(1547,14967038126),(1551,132505916743840),(1555,138554371817629),(1556,195720250826797),(1559,4612172461069388365874),(1560,310772565826306066),(1567,89464679908407982143356964),(1568,136905573605529),(1570,544994935116832809),(1571,869298094524989593),(1572,1062978720179380399),(1574,9334921800491271078058),(1575,207265123156018),(1577,14021128846211247677481),(1578,1751970081485447198),(1579,74962256307206961366515768),(1582,5111642646526182857584522764189850),(1583,1121530463137497257),(1584,1558314196654440474),(1585,38388006868658302893932597),(1586,1144045709878091934),(1588,208915598630972),(1589,1139513522209980564),(1590,17114710223),(1592,11363464596172608692259),(1597,1720444882751512638),(1601,1720444882751307807),(1603,11363487114170745593876),(1604,208915598417965),(1606,14093884489945752018975),(1607,1148547113099509926),(1610,6863017545722722705544),(1612,136904768495769),(1613,1720444884026613847),(1615,34155032438498081972142108),(1619,13020602547),(1620,1603343596663513133),(1622,140202632290463),(1624,132506051117257),(1628,139104597450939),(1629,132506655056073),(1630,8855473066866287550488),(1637,112162871140533),(1638,1062978718233223331),(1640,14130498728526183071792),(1643,9187577558973267116185),(1644,2877899263074399174686),(1646,107605761446326966176481300),(1647,7896035213850658939016),(1650,208915598770267),(1652,1711436585126027341),(1659,1657386792527847503),(1661,64987548177061670326337688),(1662,1711436585125814331),(1663,1720444883556638767),(1667,1099002567986733237),(1670,126457461932231),(1672,206716306726953),(1680,1720571878760570927),(1681,139104932954332),(1683,195720317820963),(1685,1139540462862295221),(1690,1085488469965807769),(1701,1103503968926556361),(1702,8855513644349823500479),(1705,140203504885967),(1707,195720318345284),(1711,864796144299262103),(1714,16712114228),(1719,1121528813266215105),(1739,101716705083529),(1745,1139540462862434497),(1746,109963243364404),(1747,117659824758836),(1750,140201558548671),(1753,15385620484349611114546),(1754,4612231013360290193464),(1759,1103508917198708943),(1761,13020651699),(1770,86871620378773),(1772,9335124487216131555484),(1774,1067454278904684692),(1775,140202162479256),(1776,1049460772458520736),(1778,1080985970185666720),(1783,4685796232327844858647966997840024),(1790,1040455772025512107),(1792,132507192090782),(1795,139101912670395),(1796,112163139592379),(1798,139104060408019),(1802,14698569890),(1804,999920077515530393),(1811,864795043109781656),(1816,132507192058014),(1817,131407411994782),(1819,231462902145092),(1821,1085497266528575663),(1823,8781690634858913095846),(1825,13423018105),(1832,140203907670231),(1833,140202699579566),(1840,13758931104),(1844,1144019871287533726),(1846,8523323606392395554974),(1848,13135162773048992120900),(1849,126452360945775),(1855,74962256307203669542961260),(1859,131955757621360),(1865,1612349146919657510),(1868,1720480623255085166),(1869,756688308402659385),(1872,9002857884217955876921),(1874,1062978719843868847),(1875,1693471120521756793),(1876,108207716346633456886612006),(1882,72543445194081598597414971),(1888,8781713157804248031390),(1895,128656283213930),(1896,138552827412601),(1899,1711499815500619836),(1917,1071985367463542883),(1919,139651869827258),(1931,1099002567986790587),(1936,628946084214071732561583390922),(1937,7121298997547902509216),(1939,9298240003516906070080),(1941,1720507014486941790),(1946,106663500800151),(1947,72544183090872744565268586),(1949,117660630065216),(1950,13577366650333441122352),(1955,864793395117137981),(1957,117660227412026),(1961,1080966177231274111),(1962,1080962877890748475),(1971,1753209),(1979,139648178307193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2439461 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x352a08ac2c30229 0x83409742c38a8e 0x21cc5288836825f 0x71c43488750a76) (w 0x21ec20782cf08f6 0x1ac43618ac10b9a 0x1e5410241c78026 0x1ccc27784eb0822)) (q (w 0x91c05d85310a6a 0x1d4437989cf043a 0x25cc4af89450ece 0x2a240a987b70f7e) (w 0xfac43d85fb109e 0x21c40248aab10de 0x1b0c15282bf16be 0x1ac45b380070026))) (q (q (w 0x17340e38837081e 0x71c5af88731582 0x2ee20788750d62 0x20dc53582d91551) (w 0x21d44398a59109e 0xd0c36c88670fea 0x2d7c02488710176 0x2d9c20781c7057e)) (q (w 0x1b0c1528ac10b9a 0x1dc443340bb8d62 0x214c1a3814a838f 0x81631b85d90b6a) (w 0x147205dc0bb10f1 0x120402488710bf2 0x103c3b888670252 0x20dc434801310f6)))) (q (q (q (w 0x26f41658875109e 0x2b0436185cd0176 0x21e4358840f16ce 0x31ec17d8cd08177) (w 0x215c11f885d0dfe 0x14ec3b78835040a 0x21ec358840f10ce 0x3052102c01310de)) (q (w 0x2a7c2f483b70a62 0x1204024886b0bf2 0x26f443782050252 0xa940138ac11882) (w 0x1ac466b86c30596 0x103c43a801310f6 0x47c4a4856a8253 0x293c6918ac71216))) (q (q (w 0x103c29080d700a6 0x1ac436182cb137a 0x14c094886880a7 0x101435886c30596) (w 0x1e7a029c8790176 0x1c0408940bb8796 0x12453a822681af 0x25636480948227)) (q (w 0x170426d412996ce 0x35a04ac129012a 0x12f464385db0766 0x1c6402f81b300b6) (w 0x1e9c3b68717103a 0x28c418788071016 0x6144348513092e 0x35940f9867b010e))))) (q (q (q (q (w 0x171c36382a51356 0xdc2288a0680b7 0x2462a588ff0122 0x16c1068d6f002e) (w 0x123c4d585c70586 0x304437809503e6 0x79423a849a812b 0x171c247812f1ade)) (q (w 0x2c746cb8b4881af 0xce24780330bd6 0x4043b28677183d 0x304009855d161e) (w 0xcc4d586b30d4e 0xce0f985c70d8e 0x278c07180ff18b9 0x159c2b785eb0486))) (q (q (w 0x1a9c35980d70066 0x3040f9848f1356 0x21b4298817a8067 0x20fc0d088908253) (w 0x21bc0948874825f 0x1b2404a80330182 0x215a019c01310f6 0x2ea41a04095825e)) (q (w 0x102c05285ef05e6 0x13d41a186330b0a 0x31ec64d811309e6 0x25cc3b380950a62) (w 0x125c36489df1002 0x21ec060886f0a26 0x12409040958026 0x216a024c87b00ce)))) (q (q (q (w 0x2960098d6516ce 0x734019820d012e 0x1f9a089c6c90026 0x99c02f860b02a2) (w 0x2e92097c81d10ea 0x11c40248007033a 0x32404b8811025e 0x44c7a3887b10ce)) (q (w 0x1b2400981cd0066 0x1b2400981cd109e 0x4c0e6884e8093 0x1c1c40e41138d92) (w 0xc544338267027a 0x3d1c63488070eda 0x21bc3648013039a 0xcc08980490552))) (q (q (w 0x219c43d81130ee2 0x292024c0130066 0x734024820d0ee2 0x219c364801310f6) (w 0x151c04840498066 0x8346b780d7002e 0x5e2e3848f03e6 0x5c154805b10dd)) (q (w 0x19c037405b8092 0x261c412406f800e 0x1bc4378be318c6 0x5c043896b00b6) (w 0x1240f989ab1aca 0x4c43d803310ce 0x672019c405002f 0x204462f8b33000e)))))) (q (q (q (q (q (w 0x219c04b80c9059a 0x9c364801310f6 0x12600b884f0066 0x124060812910dd) (w 0x21ec43a8033004e 0x69a013c0170026 0x1b3c4358807076e 0x15d424b85130492)) (q (w 0x126003887110de 0x9c42780171382 0x9c5ad8032804f 0x5c033819e804f) (w 0x182c67288070f76 0x21bc019816d10ea 0xed4438802700de 0x4c43d816d10ea))) (q (q (w 0x5dc437405b8066 0x21ec00382dd0352 0x359400b86c90026 0x19e43a805b004e) (w 0xb2c18880fb0195 0x25c04a89d70246 0x9c6b286a70026 0x21d400b805b0036)) (q (w 0x3a2037c0670066 0x270c2dc408785f2 0xdc6fe8087011e 0x28457985470992) (w 0x48c0d5878504ba 0x1eec36940878036 0x6ec403886b0123 0x38fc060822b02f2)))) (q (q (q (w 0x3194734836306ce 0x3594009831104be 0x1bc04388750036 0x1a9c019805b00ce) (w 0x5c01386a30d4a 0x24440340958d92 0x19945a18ed70bca 0x179436988748123)) (q (w 0x201c3dd801700b6 0x18ac0e340978d9a 0x21c0488095012e 0x19c03786a30d4e) (w 0x3594019805b10ea 0x1b2400b80270d4a 0x2d0a052c01310f6 0x24405285f90be2))) (q (q (w 0x19c037808710ea 0x1a8c352803300b6 0x25402186c9002e 0x29601386a71aca) (w 0xdfc7a38b43012d 0x1a8c35380871cda 0x16c0b086c9002e 0x79c01b80a50452)) (q (w 0xcc037816900ce 0x53a065c0270d4a 0x21bc433853b0a26 0xdd404f89b5032e) (w 0x704114822d0196 0x1b240438095014a 0x359435386a30026 0xdc00b805b0036))))) (q (q (q (q (w 0x1bc0b4806703ce 0x21e01386a50066 0x25c18e821f0375 0x3c4021860b0122) (w 0xb2c35e80750cf2 0x5a40f38037010e 0x5c43a806700de 0x359435386a50d46)) (q (w 0x19e02d8033004e 0x1640cb8bef10cd 0x13342b185f90136 0xa942a8850d0392) (w 0x1ac33c80370b66 0x28047188c990d8e 0x1a9c35186c90b76 0x5c02d801b1aca))) (q (q (w 0x1a94019816900ce 0x69c3934059804e 0x21ac2ba83b70492 0x1ae289849710e2) (w 0x16c00d8d65141a 0x21bc0138033002e 0x852037c059000e 0x5f411581450016)) (q (w 0x311c1c78a4b01ca 0x1d4a043c12304a2 0x24601b84870a8e 0x1ac1658785010e) (w 0x164003886f00de 0x1a9c35286a302d2 0x6c01980271aca 0x1e033801700b6)))) (q (q (q (w 0x42c1c7868d0ea5 0xb2c05089d70622 0x359202ccc990246 0x19c00380590092) (w 0x9c019805b0036 0x342924049802e 0x1ae2d985b102fe 0x339443380c110dd)) (q (w 0x2d0c408898d0192 0x21ec319864f0242 0x16c00d80591aca 0x19c0248017004e) (w 0x4e00980070066 0x1db41a082f10755 0x1b342fb8807184e 0x8a42928043074a))) (q (q (w 0x16c403585f9045e 0xa9400982a70b66 0x16402485bb0d8e 0x16c00d8067000e) (w 0x1a8c3538d650066 0x1e00b86c9004e 0x1e00389bd0065 0x16242c3806503f1)) (q (w 0x217402f882a8027 0x9e1638b1e802f 0x14a019ce9b098d 0x14041854007800e) (w 0x9b41e540438aea 0x14e1a9824e8093 0xdc20d8bb9001d 0x3e0ee81d700da))))))) (q (q (q (q (q (q (w 0xe5202cc3011b45 0x19fc0c581750272 0x2a242fd807f0bc2 0x1fdc3e387dd0f96) (w 0x1aec3f889b31952 0x17e24f878c80b7 0x2b22033c48f0bd5 0x77c0ff406b8d0a)) (q (w 0x32b40cd406d836e 0x1bc0968e5280df 0x21e05a821480df 0x17a04ac26b0e11) (w 0x25b202fc3c904d6 0x34427d40978b1a 0x54c6228103050a 0x27e54488968137))) (q (q (w 0x9fa052c4fd18c9 0x88c37d40b588f2 0x27e04f883a8183 0x78a064c19503dd) (w 0x13fc08a40cb826e 0x204c06683731336 0x1aac00940cd8f12 0x34606d886e8027)) (q (w 0x260206bcf27113d 0x20ca072c7a3023a 0x3c2f740e9856e 0x1fd45ab400f8be2) (w 0x194463640f18fe2 0x1c5f988768207 0x4565588ad48227 0x7a408985cb078d)))) (q (q (q (w 0x21e4434855514e2 0x38ea08ec59f091e 0x159c08f8281161a 0xa62090c48f0ae2) (w 0x1fc407889b31542 0x38ec16a85f90d76 0x389c14080df075a 0x15c42b387c10202)) (q (w 0x36c437849d091e 0x143c09080070226 0x74408a8ab1023a 0x19441468103126a) (w 0x219c3288ab110da 0x1c43b8103126a 0x74c1d281ba81bf 0xa044e1822b191e))) (q (q (w 0x36c2c28a9b021a 0x19441468a4510e2 0x194437c807301be 0x37e00385d681b7) (w 0x2372078c00711c5 0x1c43b4101800e 0x45600382d28207 0x226a08ec00711ad)) (q (w 0x1c4244121800e 0x4b60038c568253 0x112097c0071cfd 0x1c1014045800e) (w 0x1e003880e826f 0x218c07882ab1139 0x516284886e8273 0x4720a7cb4d0251))))) (q (q (q (q (w 0x3b4407841519d9e 0x5a679d812082c3 0xa72080cb810201 0x3d9c081416d8b12) (w 0x5e62c2824482ef 0xe8a0bdc2bb0969 0x19641cd417d8886 0x6565cf820a82ff)) (q (w 0x12a0cbc6b5050d 0x1a407a404b821a 0x3d6104898880d3 0x68a0cdc5290905) (w 0xaac0aa419d8d6a 0x56609e815882ab 0xa2a0a5c6370295 0x1ad408b419f8b16))) (q (q (w 0x68616084d4822f 0x21ba028c44b00a1 0x385443741a38946 0x6ae210886e834f) (w 0x21ba0d9c42910dd 0x147c43741bb884e 0x726290886e838f 0x21ba0e6c52310dd)) (q (w 0x150443741d18a7e 0x78e2a2886e83a7 0x21ba05fc0bf10dd 0x2cc43740b98172) (w 0x2de05b886e8167 0x21ba0f2c3f310dd 0x141c43740bd817a 0x7a6282886e83cf)))) (q (q (q (w 0x10aa0f7c50b10dd 0x13a406241f389d2 0x262748008818b 0x3a0fcc4e90a59) (w 0x9407a400f812e 0x67e1f0819e81eb 0x61a08bc611022d 0x10e4340401d803a)) (q (w 0x99c58841878cfe 0x80e476810283ff 0x81615884f9026d 0x1e5438281710e65) (w 0x22620b8c3cd0f22 0x1ad4273420b97d6 0xadc2898230841b 0x3c5a10ec82d1132))) (q (q (w 0x16f40ac421f8b12 0xc4065806882b3 0x83c3fc80ca8063 0x32e20581e880d3) (w 0x21e0db80870999 0x43a111ce070dc5 0x69c0f4410f842e 0x8a65d581e6842f)) (q (w 0x1d4a115c3a517c1 0x11a117c32f091a 0xa7c02c4047818a 0x71c0e6802a80b3) (w 0xa401281f8818b 0x20040248734804b 0x7ac1e54029900e 0x8042e5825a8093)))))) (q (q (q (q (q (w 0x7ae24786950d1e 0x85a100c1e503cd 0x4e44d142178392 0xabc0a740f181e2) (w 0x9d4057414f84fa 0x1c10284df0d82 0x6f2102c2b1026e 0xdc4e1824d1bc2)) (q (w 0x42466f83d70992 0xa940038123141e 0x286a121c137002a 0x386420180e70016) (w 0x73c064400b802a 0x270c064c1bd036a 0x12242428037049a 0x39e09b8007054a))) (q (q (w 0x270c1268e610191 0x100c0058547182e 0x42466f824301ce 0x1c09180a3141e) (w 0x2e1528137002a 0x337a064cac90ae1 0x48c3a9810b182e 0xa947918015141e)) (q (w 0x2c09b80070246 0xda073c2b1040a 0xa940bb80791e46 0x540038a0f0246) (w 0x1214102800b026e 0x40c158810301ce 0x28404c856a8017 0x21ac27081028133)))) (q (q (q (w 0x7a2005c00b01cf 0x2d42f941098356 0x4de2b4849108ce 0x6d60dd81d303d1) (w 0x9a0dec1bb0bdd 0x82430c41cf866a 0x6cc0f7420584a6 0x4d407581a700c6)) (q (w 0x113406440638172 0x2f3a075c2050c5a 0x42c2b58b9f0f32 0x48c56b8cdf0622) (w 0x18a2085c13d002a 0x262075c12301d6 0x1b54512824d182e 0x2d7c4858b5d004e))) (q (q (w 0x73c4d840278246 0x1544266409984b2 0x724370407780ee 0x81660b8914839f) (w 0x2b22121c1ab0055 0x91630c86e104a6 0x2e22121c2430bdd 0x132c0f4856907c6)) (q (w 0x1b2c0d181d10a1e 0x198c0de424999ca 0x78c0f441bd8b0a 0x2fc46668037034e) (w 0x3824031802a849b 0x48c062824d0356 0x6dc03a861280c7 0x6dc102424d982e))))) (q (q (q (q (w 0x25fa127c0971892 0x9146078b230912 0x541fc837084b7 0x9ae2c48a8e84bb) (w 0x9fe0d9858b0bdd 0x2e413f8b3d03c9 0xa1e0d585f4850b 0x95c30f802d0721)) (q (w 0xa2e0e380c5065e 0x22020ddc1bb03d1 0x13da14cc70f05c2 0x3aa4470429d8d3e) (w 0x23841a38886853f 0x43e0878950854f 0xd1c3ef84f10531 0x22444408ba105fa))) (q (q (w 0x2fc70042998a62 0x6ac0f78285850a 0xf8410f82148553 0x13ea10fc4cb099a) (w 0x1ecc29e42ab861a 0x2561348094855f 0x15fa100c1a70401 0x43a158c73701b2)) (q (w 0x1c6c31b8cf701f2 0x11fc5bb410f94aa 0x7240d181e8857f 0x254c10b42c983a2) (w 0x80405c8134842f 0x6ac0d98e070056 0x90a100c1c9042e 0x327c34142179216)))) (q (q (q (w 0xb2e27d824388fe 0x6dc12f81df03c1 0x72e35a8d070396 0x6ac2f386a50445) (w 0xdc05f814503ce 0x8020a2c6650cc6 0x7242c281450d0a 0x8e011868083c3)) (q (w 0x198c0a281e3006d 0x2e401541458cca 0x68c16481e70356 0x5ba111cac903a2) (w 0x5be0e482c90356 0x1fe42fb81b31b85 0xdc19580b903ba 0x78c0e98685042e))) (q (q (w 0x16140e481e1028a 0x6dc0ef8542828b 0x9cc1938d070396 0x3b020e5c5850d6a) (w 0x7946e182f10466 0xca40eb80bf006e 0x7440f381bb0366 0x7240d182c90446)) (q (w 0x74e3cf82ca8377 0x1f744b98c29021d 0x1fbc4d987cb07da 0xfda0eec7f10fee) (w 0x17e41fb41e18d6a 0x242e2816283cb 0x122422882c91632 0x81c018802b0f06)))))))) (q (q (q (q (q (q (q (w 0xd94193827300d2 0x39b40db403183c2 0x22c2588a031762 0xc4635829b0562) (w 0x9cc35a81e106ca 0x51c4744031864e 0x1eec4d2895b0d76 0x70443885e30f9a)) (q (w 0x9cc35a834315c6 0x51c7504069864e 0x1eec4d285970d76 0x1ad4034871b1026) (w 0x2aac439832704e6 0xc417588750206 0x1ad40f280e702ee 0x8b463282f88063))) (q (q (w 0x41c1488dc31e6a 0x17142a58c1700ea 0x1a61ed818102da 0x8f4045c3f5021d) (w 0x18dc206867f013e 0xa2204fc7cb1366 0xecc34e857b0546 0x5546228153180a)) (q (w 0x225c42e8845157e 0x26dc3ee8973013e 0x1fc43fb87ef1366 0x4a204fcb7d16a6) (w 0x27c090811d0296 0x18413d409f825e 0xfd421685991862 0x211c302857702a6)))) (q (q (q (w 0x41e4db89b311aa 0x1664026801704f5 0x5e2db8efb0b72 0x33742bd85790545) (w 0x11f420183b10b32 0x4400b863316ee 0x54c61f819302d6 0x2114307860d047e)) (q (w 0x1f7438a81070bf6 0x1fc43fb89b3136e 0x82c50a8b7d16a6 0xf6c034809f0206) (w 0xee4486401185ae 0x1c4b7807f08be 0x5e37584a70696 0x1c35d404d85d6))) (q (q (w 0x134087c813134a 0x1aec24b81dc809b 0x2254003885300b6 0x13655582eb009a) (w 0xf340b9874d0f29 0x16544e8818b0766 0x26cc3ee87c702ea 0x25c43f887f7029a)) (q (w 0x217400388030f72 0x12fc02688971196 0x27c0c282eb1556 0xb5c1f588750206) (w 0x39c0bb80310022 0x14041a58cd8809b 0x1bac1fa8cff030a 0x2aac4668107053e))))) (q (q (q (q (w 0x1fdc3e387f105d6 0x40c35d87ef12e6 0x82c50a80071822 0x5dc0188011009a) (w 0x3a62008c87b01ce 0x4ac11a40318c6e 0x254433e845508b2 0x28dc5268d11048e)) (q (w 0x1eec4d287cb0fba 0xc44098811102a 0x21cc13e86370bf6 0x902018c3eb10ea) (w 0x7140e1847f031a 0x254433e867f08b2 0x28dc52686bb048e 0x1eec4d287cb0fba))) (q (q (w 0x3a644098811102a 0x225c44c820b10fa 0xc61f580311746 0x602026c00712e9) (w 0x3cdc02dc291182e 0x18cc175863707b6 0x43c2fd8016813f 0x5e43a809f07d6)) (q (w 0x27c00b804d1109 0x2ec23f401790ea 0x11743f784350766 0x1aec4d1807f029a) (w 0x21f42bb87b912de 0x2264105800710a6 0xfac00b8ba3112e 0xf6c02d40178062)))) (q (q (q (w 0x5e00b887a8063 0x40a026c1a31209 0x39c0088177002e 0x349c1558c708023) (w 0x26cc394809b19b2 0x5e35d87f1136e 0x69202dc13102e5 0xecc1ce859909d6)) (q (w 0x1e944d9878d012a 0x144425e407f892e 0x10b402e89190b26 0x1fc34e89571736) (w 0x1ccc3968795079e 0x51424b808d11fa 0x26dc0aa87a50b3e 0x10cc20b405d9366))) (q (q (w 0x2541d9839d0b2a 0x26cc1f6878d00be 0x1e3c3968575092a 0x1f0c150405f91fa) (w 0x1ba425384c500be 0x355a02fcc8d1936 0x1ca448c84fb0772 0x61c011407f91fa)) (q (w 0x16c00f82be8047 0x44c49f8202803f 0x2560af8ac880b7 0x1ca403f802103a5) (w 0xdcc0f6836e8043 0x88c31181ba8137 0xee428880ac813f 0x31c2058243092e)))))) (q (q (q (q (q (w 0x17c46ec85f70bf2 0x2b62c285b90112 0x18cc374805d109d 0x1e9425f83eb015a) (w 0x1fdc3ee87f10ef6 0x1e7c47e873905ae 0x129c04684ff0e52 0x1aec3f78973013e)) (q (w 0x1a40e583db10ea 0x176073801102ee 0x125c010801f0f19 0x39cc43885751396) (w 0x1d243fb87c70fba 0x13fc394879f0e5a 0x1fc44d984a7011a 0x17435d87ef12e6))) (q (q (w 0x27c073887507d6 0x7e43d801102ee 0x20dc11f84e50199 0x129c01889050346) (w 0x25cc4d288710c66 0x14bc4d786bb0fde 0x25cc29d8b331d32 0x5dc43a86bb0fde)) (q (w 0x7e43d801f01ce 0x860d181d10995 0xa6a00fc01f10d1 0x9cc1938d2b012a) (w 0x29c14e40318d6a 0x5c411c83970046 0x8e137826d19b2 0x176299846109e5)))) (q (q (q (w 0x8c29a80a90ee9 0x9bc0d6801d00ba 0x1f7438b89d11396 0x1eec53087350ef6) (w 0x204c4088815102e 0x125c0188e9910ce 0x21c40b786390aea 0x80c02d813d1216)) (q (w 0xfac43d800b0226 0xa9443a80e7097e 0x7c15a801102ee 0x3362008c10310d2) (w 0x7627f876b094e 0x9a451d8cff19b1 0x14d460387c712e6 0x1fc43fb87ef0a66))) (q (q (w 0x175200fc6bb1346 0xbec703836d091a 0xa6442740238dc2 0x16e30880108063) (w 0x17605f81e303cd 0x10241ea8a1b0ae1 0xe2400a86c10232 0x2c3a034c5bd091e)) (q (w 0x4642b785710dae 0xdc65c86a70712 0x32e4351817f0a1a 0x23ac00885bd091e) (w 0x25cc0188b32811b 0xc63f887ef0eee 0xf5434786250781 0x543608e310812))))) (q (q (q (q (w 0x16f4247838900d2 0x15c2034c8eb0022 0x1b7c36d89b101c2 0x79a04ac1c9091e) (w 0x78c038856d13c6 0x1a940bf850d006e 0x123c0e480950d46 0xc475340718b7a)) (q (w 0x44046806900e2 0xdda018c05b11d6 0x1a63f78973055a 0x123c2b3852f06ed) (w 0x1fbc4b9801111d6 0x2c35d80690392 0xc6519805b0062 0x1b8463d81eb06f1))) (q (q (w 0x18cc09d8ac90402 0x1a8c37686eb0a5e 0xc430d8cb90846 0x18cc3a1405b8022) (w 0x381c1548ad503d6 0xd0c5858ac90dc2 0x1aec3f7897300b6 0x1a9c35286110016)) (q (w 0xc430d8cb90846 0x219a02dca330022 0x72470686e10452 0x31ec43640698c36) (w 0x1ddc376852f00d2 0x1fd429d87ef12e6 0x28cc00886110fe2 0x184400586bb00b6)))) (q (q (q (w 0x2b92018c0110062 0x16e00880311976 0xb246588d0d0041 0x1c72034c1c903a2) (w 0x1814301818300c2 0x3dc62287f10e52 0x7c35d85330a6a 0x213c24b86431346)) (q (w 0x2aac005887310e2 0xc402d806910d2 0x7e43d80110c22 0xf0450d8ac70505) (w 0x541e981a10812 0x123c2e588330d82 0x4427088af09ca 0x2b240114061909a))) (q (q (w 0x1c5c37586330276 0x186c3f787fb12e6 0x2b92011ccb90d46 0xd0c5858ac91962) (w 0x1a9c60b86bb0046 0x2c30d8cb90846 0x2c4d040238c22 0x1c435c887080e3)) (q (w 0x7c30880230fea 0x44018805b00d2 0x1a9416182048047 0x1c630d8cb90846) (w 0x20ca011c02310d1 0x138427288af00e2 0x2234183806080e3 0x234c432849700e2))))))) (q (q (q (q (q (q (w 0x16c0348023113e 0x44018801f0c22 0x12bc3c640118206 0x4442d1401f936e) (w 0x1edc3b48a5c8047 0x1fc43e5808a8063 0x1fbc4b987f70fba 0xd7c004804680b7)) (q (w 0x7f41d48ae3041e 0xc9c13986df1592 0x11e10686b501a2 0x1860cb852b0e25) (w 0x33ec6a684b10095 0x82410385df06c2 0x67408b8b87008e 0x15244ea8ab10956))) (q (q (w 0x5dc0088611041a 0x1e5c496404780c2 0xd844d4804a80c3 0x2ac42558e51011e) (w 0x20452281770a92 0x302025c0110186 0x84421d82d10502 0x2e7c004827880d3)) (q (w 0xfdc281811f1592 0x1a940db846d08de 0x1846ef8b87126a 0x5dc2a489d51562) (w 0x2600880d100e6 0x342b7848f07cd 0x357c0db80ff09a2 0x177c5c38d4d06c2)))) (q (q (q (w 0x15244ea8ab10956 0x12c008800902ee 0x22045aa88f68013 0x1860b4856109ae) (w 0x7cc5648b9f12b1 0x66c37f800d0ad6 0x29435281b701fe 0x27545588d53170e)) (q (w 0x2403480610a92 0x213c06886e50096 0x260818011008e 0x1b8417980b11215) (w 0x36004832106aa 0x96a008c5fb03b9 0x5245ee404781d6 0x1a940e481d103ce))) (q (q (w 0xe4a025c00916be 0x13c004400d801a 0x138409e88a8809f 0x1a674380618202) (w 0x2447580470711 0x73c223822a808f 0x912038c2c90042 0x20aa040c00901d6)) (q (w 0x20440d86bb0022 0xc842728071092e 0x1c6023800905ae 0x842b384410455) (w 0x860e482c903a2 0x4b435d84ad0021 0x21ca045c851110a 0x8424b86bb189e))))) (q (q (q (q (w 0x13c00580710fea 0x9a023c04700d2 0xe2400a825b058e 0x32013c00911d6) (w 0x14c5858c4d1592 0x360048b5f0d4e 0x138440e813d10d5 0x9e023802709ca)) (q (w 0x11e00481050089 0x206a018c7e10061 0x2e2a008c82b0022 0xd0c2b7838d08fa) (w 0x18dc52a871b0a5e 0x440918873009f 0xc8401084e5092e 0x1fdc3ee800905ae))) (q (q (w 0x2c35d87ef12e6 0x447aa808a8023 0x5dc023800b10ea 0x1a140644011804e) (w 0x16140068663090a 0x219c26b8eb4808f 0x23ac1c48123008e 0x36fa023c00908ca)) (q (w 0x347a940538a8e 0x11945af804700a6 0x4600480270022 0x22013c4e51039) (w 0x3d44b1404793b6 0xaec04080471592 0x11e00486b50662 0xc8422d87f5003d)))) (q (q (q (w 0x3ac040825b05f6 0x1aec3f889b3004e 0x2aac00480470016 0x414013401f8022) (w 0x15aa00fc01f0012 0x268c027852f181e 0x25cc013812310e6 0x1aec3fb87ef0fba)) (q (w 0xbac00f800b10ea 0x3c8200fc0110012 0x242c12e8d0d08d2 0x14bc51284cb0ade) (w 0x207409182c71e56 0x1aec3f7897309ca 0x119400581770022 0x7c5af86a50d46))) (q (q (w 0x1ac2b540478012 0x1a8c006854708de 0x36ca027c00916be 0x13c43387f50ee2) (w 0x139424b881d0246 0x2c02386bb0fe2 0x5dc00f84650096 0x4643d80110012)) (q (w 0x68c0d9819f075d 0x17ec614805a803f 0x22023c7f11366 0x48c03e404b8eb6) (w 0x13446a6846f036e 0x2ac41ad8a23170e 0x2406a89d50a92 0x460bb80110096)))))) (q (q (q (q (q (w 0x34c202404b8206 0x162027c04b0012 0x240918099058e 0xc2027c04b009e) (w 0xc624b81530aee 0x13c5a6884f0fea 0xb0c435405990e6 0x1a942708177040a)) (q (w 0x1641908cb90566 0x20dc00480270246 0x34d44754059809e 0x72400480210712) (w 0x2cc2010c10300b2 0x159c08d87d10706 0x1b846d1848d0602 0x23aa02cc61b0012))) (q (q (w 0x454102894109be 0xe347528eff06d2 0x2b2412b802d0722 0x1a12016c059181e) (w 0x19240068ac90ca6 0x245af86a30c36 0xa34027802c801b 0x3435286a30c36)) (q (w 0x84004807b16be 0x184400840098096 0x132004c1030012 0x24002400d83a2) (w 0xe2465d8404800b 0x56471881668023 0x1332010c4b10b7a 0x21aa016c1d10346)))) (q (q (q (w 0x4427081770042 0x5e4135824c8023 0xb12025c64f0b7e 0x314c216871d1862) (w 0x26dc1fa83ef062e 0x2dac3f889b3131a 0x24600404d82a6 0xc143ef8bf6809f)) (q (w 0x46008810280b3 0x305a02dc4b70b29 0x123c65885710fa2 0x5cc51c8ad080d3) (w 0x1c9411d874b1042 0x15d4280818f1a42 0x13427288291032 0x1f1c4b983ef062e))) (q (q (w 0x1fbc4d2898d07ea 0x3ddc35d87f10fee 0x213c008800b000a 0x212c4fd802280d7) (w 0x582011c0090aea 0x9d427c40718012 0x53c26f86c1015e 0x2443c407b800e)) (q (w 0xf14360883680fb 0x1c943a58173139a 0x134438818f1a42 0x1f1c4b983ef062e) (w 0x1fdc3f7898d07ea 0x1ec00886bb0fe2 0x213c035807d10f6 0x2c34142406b95ca))))) (q (q (q (q (w 0x3cc0a740818172 0x22e004884f0272 0x113c4258015052d 0x13940fc80311062) (w 0x15bc44580e304ce 0x1c42a485cf1962 0x36c42788d90116 0x24247806b01a2)) (q (w 0xe2403d8a728063 0x1ee06d8b43109e 0xda02cc059103d 0x46433880e51c76) (w 0x94510805909be 0x15242e78cb10ade 0x125c42784e500f6 0x144c24780111556))) (q (q (w 0x36c0188b4301a2 0x7fa012c00900d6 0x219c3ae83050976 0x23ac2e7800b0fea) (w 0x213c012804f1686 0x36c55580d1092e 0x46081801100d6 0x1fcc289800d1b4d)) (q (w 0x24431801110be 0x216c012cda50016 0x18a018c0090022 0x18f408581bd04a6) (w 0xb1c44081470ae6 0xa3c2ca8e710b8a 0x12dc41f89b30002 0x1fcc02687f10a26)))) (q (q (q (w 0xe24743860b0d76 0x135c018801102c2 0x13442340018012 0x1f428987f300c2) (w 0xc40088001001a 0x48c12440018016 0x13c52484050c16 0x1aec3f8898d11d6)) (q (w 0x600580110002 0x3e4231872f00fd 0xe843748ca91a42 0x237c47388d10dd6) (w 0x1fdc3e389b70266 0x1fc44d987ef12e6 0xc52018c0090d76 0x44000804d8012))) (q (q (w 0x16628981908003 0x44000807d01a2 0x138c00640018016 0x135c44c88b71492) (w 0x5a428b800c8017 0x2c4cf87f3111e 0x1aec27087f1131a 0x9403e8009000e)) (q (w 0x8a005c0110002 0x2dd400b801d030a 0x33fc280834b00be 0x25c437580470aea) (w 0x23440188a8d01e2 0xfd409988df11ce 0x1fbc4b987f70f8e 0x1c35d87f11366))))))))) (q (q (q (q (q (q (q (w 0x8ea00bc00910b6 0x23340c785750a02 0x26341f7889911c2 0x744cf80d6803b) (w 0x26943e38973002e 0x1aec3f887f70fde 0x5e004885b000e 0x144c27187f31131)) (q (w 0x1aec3f8898d00fa 0x5c068884f000e 0x40c00880010016 0x123c2de80848003) (w 0x2aa003c64f0b0a 0x2e27f8c55094a 0x63c1858b6d1905 0x26345e885750a02))) (q (q (w 0x4418482628023 0x25cc3fb87c70fe2 0x165a008c6bb0fde 0x5e30b86cd03e2) (w 0xc4c3af80cf14e1 0x14046908043005e 0x1c7c04d401d8aea 0x74077834b0436)) (q (w 0x263400b87fb0e2e 0x1fc40c785751366 0x25cc3fb87c71a42 0x1d4a00ec6bb0fde) (w 0xb9c6d68281090e 0x8e09182c709f2 0x20c2012c0091095 0x2444e402f8012)))) (q (q (q (w 0x11e00485548063 0x6a202fc0090a2d 0x2479340618012 0x1ae004855a80c7) (w 0x2ea203dc00904c9 0x33a438e40098012 0x143c065407f8442 0x26343e586cb0bc2)) (q (w 0x46c2478966810b 0x2360cc86e88117 0x15341408dad148d 0x34d426f8515173e) (w 0x259a047c123091e 0x19e24780670372 0x25628981650d95 0x160204cc1a30211))) (q (q (w 0x6d401b409b8a72 0x75c062405d80ba 0x2052c05d013f 0x89402440a784fa) (w 0x355c18483b30e3a 0x263400b87ef0d9a 0x1aec3f889b30aea 0x17e42128b428153)) (q (w 0x1744109836c8157 0x1c5c5e88be7151a 0x86c28d898d12e6 0x8c43f887ef0ff6) (w 0x16b4056c2ff0d76 0xa2a057c883112a 0x1a42b780ab070a 0x7445a1848f0116))))) (q (q (q (q (w 0xa2c2b540698002 0x40e88123057a 0x2d0c03484050163 0x1fc40c780110152) (w 0xed443388750d76 0x139401e88288023 0x44034c0010496 0x2b4434401190f6)) (q (w 0x1f400888670a76 0x3d4062401190f6 0xf4658899d0b4e 0x2a600082bb03a2) (w 0x21b404d80390615 0x25cc00b850110ce 0x1fbc4d9898d0f8e 0x15d435d87f10fee))) (q (q (w 0x28cc03480178022 0x4403840398022 0x5c05740398072 0x1c40088a330072) (w 0x3f457240118022 0x21d200bc001057a 0x48c3ff40398432 0x49443f40698002)) (q (w 0xe2404788ea80e3 0x17a037c01100de 0x26344338a7319fa 0x36c0378b4301a2) (w 0x19a02fc9fd0022 0x19e1c484050a92 0x10241cf82811359 0x172c3608015075a)))) (q (q (q (w 0x17c03e406f891e 0x23e01e800080bf 0x3443628513044d 0xe2435d87f1131a) (w 0x292204dc011011e 0x17c00880d10082 0x144c4df40418136 0x26e35d87f1131a)) (q (w 0x17c00880d10082 0x1d4c0ed8de48023 0x221a020c1230a92 0x4403e405f843a) (w 0x4401e80448023 0x840bb40af8002 0x4402280110043 0x36d47a540b98002))) (q (q (w 0x56c04140bb82d2 0x5ea041c001034e 0x7a406c80b30356 0x415d808303ce) (w 0x263401c84b88107 0x4201cc0550fe2 0xa9c056400d801a 0x2e405788e11132)) (q (w 0x2ea02ac0b9110e 0x2bc04d40ad815e 0xe435d409b8172 0x3605680b9001a) (w 0x36006860b00a9 0x36006809b01a1 0x23ac00680b11c85 0x3b0405b4039801a)))))) (q (q (q (q (q (w 0xda02ac27f0166 0xac32381d5017a 0x1b3a02ac27f00aa 0x1540f3850f008e) (w 0x9fc0d58ca70d5e 0x16140de85ef0be2 0x1aec3f8898d0022 0x11c366409b8002)) (q (w 0x68c0e8809b0bf2 0x1aec3f8898d0c9e 0x3447580110072 0x7c0be83c28073) (w 0x574032401f81a2 0xcbc015817b04a6 0x15409b402b8002 0x48c0f380990cca))) (q (q (w 0x1abc0de81d1040a 0x40d18585194e 0x38cc02a85f0808f 0x74404181e70132) (w 0x329c35781bd008e 0x11e00081a30b0a 0x646f784d3037d 0x94c0af815d1506)) (q (w 0x734062817b0056 0x1b3c17d81d1038e 0xaec00f80470a1e 0x1aec3f8898d0b0a) (w 0x440d18039001a 0x325403440198002 0x11400082bd0246 0x7e000801b0022)))) (q (q (q (w 0x7c0f3850f0321 0xe4006801903a2 0x3640bd40198346 0x15c0e881e70132) (w 0x1b3417d80090346 0x42fc86cb0a1e 0x74400f81e68013 0x17e4365850f0012)) (q (w 0x263400881a30032 0xe400686bb0fe2 0x159a004c00d11d6 0x68c0e881e9172a) (w 0x244df88eb0a1e 0x3435d87f1131a 0x5c02240098072 0x23aa00bc0110002))) (q (q (w 0x2200bc017001a 0x300a00bc01700b2 0x263443385130e9e 0x5c00686bb0fe2) (w 0x74403b40098012 0x5e0d185bf080a 0x144c28781d10291 0x2400880450076)) (q (w 0x4600688eb0002 0x1c417f8125111d 0x26cc4c686cd1586 0x3400889fd1686) (w 0x10447540098012 0x2403e400d880a 0x411789828013 0x37546ee80c48023))))) (q (q (q (q (w 0x2a40458cb10b4e 0x101400081d10022 0x2415281d10022 0x123413083008033) (w 0x440868369065e 0x409184f91306 0xd0c0ca8cb08023 0x18cc04689f90a5e)) (q (w 0x2b4404585a70156 0x390c2898259091e 0xa9400c801110f6 0xae441940118012) (w 0x1441804019909a 0xe3c17d832f0686 0x1e404882510722 0xf4091801b0142))) (q (q (w 0xa940088b4510f6 0x23aa008c0010012 0xe2400080110006 0xf4475401f8022) (w 0x24008801f168a 0x23c02740118002 0x1600880050022 0x4641482b71129)) (q (w 0x68200fc0e9113d 0xae00086c10b96 0xe608988ef15ca 0x1600281770012) (w 0x9601282b9005d 0xee1138e37100d 0x1062708061115d 0x2b92023c0050099)))) (q (q (q (w 0x11c02280010006 0xae40fb40518002 0x102012c025197a 0x1060008005007a) (w 0x1c4401d83f110d5 0x38cc05a807b0a1e 0x6bc0a080890c66 0x37c01a83e3027e)) (q (w 0x24c1498386806b 0x401b86790286 0xec01a8a488077 0x1a4051809d00f2) (w 0x4c091827700ea 0x2403e82a50082 0x14401e80df0036 0xf44758001000a))) (q (q (w 0x11401240138002 0x1400480130032 0x2b92009c00100a2 0x5dc0238019827a) (w 0x18c15b806a8037 0x6c0028045003e 0x23bc00080090026 0x8c002c0090026)) (q (w 0x4c00680048027 0xe01380010006 0x2d14006c08f15c9 0x12001c0030012) (w 0x11fc552401380de 0x6e39f879f02ae 0x6241d9804910d2 0x26642ba8d570316))))))) (q (q (q (q (q (w 0x219c43880a70c16 0x15240438497024e 0x29843ee8177027a 0x201c40488010f76) (w 0x4c43a860b19ca 0x61400280d107d6 0x5da009c00300fa 0x4c572401f8072)) (q (w 0x4e001800911de 0x8e002800300ce 0x2401882b7005d 0x6a012c0130006) (w 0x125c1d981fb0052 0x6244cc8d570316 0x29843ee881f0aea 0xfac15b80110f76))) (q (q (w 0x11440388091002 0x182c67284050e06 0x14068802300be 0xc0098033030a) (w 0x405380250012 0x332c30e82868007 0x2040ef81350b1a 0xac0bb40058002)) (q (w 0x1740d582368013 0x314008c1a703de 0x9cc12a8081000a 0x2143f840138002) (w 0x92c0a886bb0c86 0x23ac0e881a3003e 0x4c5a1800d1556 0x5c47540138006)))) (q (q (q (w 0x1f40048a170026 0x5e00e824a8027 0x54428c800b00fd 0x322400b804b044e) (w 0x1fc43f7898d12e6 0x23ac00f8c030d76 0x285c0c2867b001a 0x13a005c0130012)) (q (w 0x10a004c00b0012 0x27c107400b8626 0x2d0c555805a8027 0x2040028010802f) (w 0x9cc28780170023 0x69c05240178002 0x20400287f9041e 0x5c367822705f6))) (q (q (w 0x1aec3f889b3131a 0x4477800304e6 0x17e40038b42800b 0x84002400794e6) (w 0x42002c009001a 0x4c008c00104e6 0x4e11382fb0102 0x13fc189804310e1)) (q (w 0x23bc53881f510d2 0x29cc3e38973001a 0x144c3f887f70fde 0x5e00688ef0d76) (w 0x23bc00b8513000d 0x24002887b001a 0x54425b8804800b 0xc28780111686))))) (q (q (q (q (w 0x23bc35d87f11366 0x4c5384007801a 0x1fc44c68003000e 0x400688ef0d76) (w 0x92c27f800a800f 0x23aa005c00d1806 0x3c53c825f049e 0x7d400585850c9e)) (q (w 0x29cc11382fb0bf2 0xc003851314e2 0x1fdc3e387f1131a 0x23bc35d87ef12e6) (w 0x40068009000a 0x1603e8005142e 0x1600280730005 0x2003c2c10001))) (q (q (w 0x56c0004009852a 0x613980008017 0x29ca007c0a704e1 0x132008c00d11de) (w 0x372009c00501a2 0x764004800b01be 0x1e401b82151cda 0xb4351805307c2)) (q (w 0x4c482821f0996 0x406881d10346 0x6002800d0006 0x6c2004c0050099) (w 0x199c27e893501f6 0x1c00a8087012e 0x143058a488027 0x242a48012802f)))) (q (q (q (w 0x5c52c85f90006 0x23bc0c84013800a 0x400685130026 0x13f44a9400d800a) (w 0x3a4c56d8f3c8027 0x3b400988730c6a 0x318404a840b055e 0x30bc1d9800f007e)) (q (w 0x15d40ba8d570316 0x1b9400182d710e2 0x1f745308875000e 0x1eec40087671012) (w 0x125c00286cb100e 0x54043800b024e 0x144c0048549097e 0x13844358001001a))) (q (q (w 0x262898010800f 0x1e000800d000e 0x12c4482806d006d 0x29646248017182e) (w 0x1c00280030bf2 0x2400c80068007 0x1f40bb80010006 0x103004e)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h42 h44 h50 h52 h58 h59 h61 h64 h91 h106 h112 h114 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2439461 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1097 70),(R Z1846 u108 108),(R u50 Z2758 50)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z4080,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1274,Z2038,(R (R Z2884 u52 52) u64 64)⟩,⟨(R u71 Z721 71),Z1486,Z2317,Z3317⟩,⟨(R (R Z949 u67 67) u91 91),Z1625,(R u57 Z2505 57),Z3611⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4019,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1139 71),Z1886,Z2787⟩,⟨⟨(R Z578 u108 108),Z4103,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1320,(R u57 Z2081 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u112 Z781 112),Z1511,(R u112 Z2358 112),Z3375⟩,⟨Z985,(R u65 Z1673 65),(R (R Z2615 u52 52) u59 59),Z3690⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4039,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1184 u8 8),(R u70 Z1935 70),Z2815⟩,⟨⟨Z625,Z4135,Z625,Z625⟩,Z1415,(R u44 Z2175 44),(R (R Z3100 u123 123) u128 128)⟩,⟨(R u65 Z834 65),Z1533,(R u112 Z2410 112),Z3491⟩,⟨Z1004,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2681,Z3784⟩⟩,⟨⟨⟨(R u42 Z440 42),Z4060,(R u42 Z440 42),(R u42 Z440 42)⟩,(R Z1214 u72 72),(R u7 Z1971 7),Z2843⟩,⟨⟨(R u70 Z673 70),Z4164,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1451 u61 61),(R u44 (R u42 Z2237 42) 44),(R (R Z3208 u125 125) u128 128)⟩,⟨(R Z892 u66 66),(R Z1581 u91 91),(R u112 Z2465 112),Z3551⟩,⟨(R Z1051 u69 69),Z1786,(R Z2721 u61 61),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1103 70),(R Z1851 u108 108),Z2762⟩,⟨⟨Z554,Z4087,Z554,Z554⟩,(R Z1293 u58 58),(R u112 Z2048 112),Z2892⟩,⟨(R u71 Z729 71),Z1491,(R Z2326 u125 125),Z3321⟩,⟨Z953,(R Z1635 u128 128),(R u121 Z2529 121),Z3616⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4026,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),Z1895,(R Z2800 u114 114)⟩,⟨⟨Z596,Z4109,Z596,Z596⟩,Z1387,(R u121 Z2107 121),(R u121 Z2942 121)⟩,⟨(R u1 Z795 1),Z1516,(R u112 Z2369 112),Z3382⟩,⟨Z991,(R u65 Z1682 65),Z2626,Z3733⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4045,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1191,(R u70 Z1944 70),Z2821⟩,⟨⟨(R u6 Z638 6),Z4139,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1419,Z2214,Z3158⟩,⟨Z847,Z1543,(R u112 Z2414 112),Z3501⟩,⟨(R Z1025 u5 5),Z1760,Z2691,Z3801⟩⟩,⟨⟨⟨Z459,(R (R Z4064 u27 27) u91 91),Z459,Z459⟩,(R u57 Z1225 57),(R u71 Z1991 71),Z2847⟩,⟨(R u70 Z679 70),Z1462,Z2276,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R (R Z897 u66 66) u114 114),(R Z1586 u91 91),(R u112 (R Z2483 u108 108) 112),Z3563⟩,⟨(R u6 Z1067 6),(R Z1798 u67 67),Z2730,Z3840⟩⟩⟩,⟨⟨⟨⟨Z141,Z3882,Z141,Z141⟩,(R u7 Z1118 7),Z1869,Z2767⟩,⟨⟨Z561,Z4092,Z561,Z561⟩,Z1306,(R Z2060 u72 72),(R Z2907 u128 128)⟩,⟨Z739,Z1496,(R u42 Z2334 42),Z3331⟩,⟨(R Z975 u52 52),(R Z1639 u128 128),(R u50 Z2548 50),Z3644⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4030,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),(R u6 Z1912 6),(R Z2805 u114 114)⟩,⟨⟨Z609,Z4123,Z609,Z609⟩,Z1391,(R u42 Z2122 42),(R u121 Z2973 121)⟩,⟨(R u1 Z806 1),Z1520,Z2394,Z3388⟩,⟨Z995,Z1693,(R Z2641 u123 123),Z3756⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4049,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1198,(R u70 Z1950 70),Z2834⟩,⟨⟨(R u6 Z650 6),Z4156,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1423 u91 91),(R (R Z2221 u108 108) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u50 Z858 50),(R Z1555 u27 27),Z2420,Z3515⟩,⟨Z1034,Z1773,(R Z2695 u114 114),Z3810⟩⟩,⟨⟨⟨Z474,(R (R Z4071 u27 27) u91 91),Z474,Z474⟩,(R Z1237 u27 27),(R u71 Z1999 71),Z2854⟩,⟨(R u7 Z695 7),(R Z1476 u125 125),Z2289,(R (R Z3236 u59 59) u64 64)⟩,⟨Z911,(R Z1611 u64 64),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3569⟩,⟨(R u6 Z1074 6),(R u44 Z1810 44),(R Z2748 u125 125),Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4015,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),Z1880,Z2777⟩,⟨⟨Z574,Z4098,Z574,Z574⟩,Z1316,(R u57 (R u42 Z2072 42) 57),(R Z2911 u128 128)⟩,⟨(R u112 Z772 112),Z1502,Z2339,Z3341⟩,⟨Z981,(R u1 Z1655 1),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3663⟩⟩,⟨⟨⟨Z368,Z4034,Z368,Z368⟩,Z1172,(R u6 Z1921 6),Z2811⟩,⟨⟨Z616,Z4129,Z616,Z616⟩,Z1395,(R u44 (R u42 Z2130 42) 44),Z3052⟩,⟨(R u65 Z826 65),Z1526,Z2401,Z3443⟩,⟨Z1000,(R u50 (R u42 Z1710 42) 50),(R Z2646 u123 123),Z3776⟩⟩,⟨⟨⟨Z421,Z4054,Z421,Z421⟩,Z1207,(R u7 Z1962 7),Z2838⟩,⟨⟨(R u70 Z664 70),Z4160,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1430,(R u44 (R u42 Z2227 42) 44),Z3204⟩,⟨Z872,Z1569,Z2425,Z3525⟩,⟨Z1041,Z1778,Z2700,Z3827⟩⟩,⟨⟨⟨Z507,(R (R Z4075 u27 27) u91 91),Z507,Z507⟩,(R u121 Z1260 121),(R u71 Z2004 71),Z2858⟩,⟨(R u7 Z706 7),(R Z1480 u125 125),Z2304,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z928,Z1616,(R u57 (R u50 Z2496 50) 57),Z3593⟩,⟨(R u70 Z1089 70),Z1832,Z2753,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1099 70),(R Z1847 u108 108),(R u50 Z2759 50)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4084,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1277,(R u112 Z2039 112),(R (R Z2885 u52 52) u64 64)⟩,⟨(R u71 Z723 71),Z1487,Z2320,Z3318⟩,⟨(R (R Z950 u67 67) u91 91),Z1627,(R u57 Z2506 57),Z3613⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4020,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1142 71),Z1889,Z2788⟩,⟨⟨(R Z579 u108 108),Z4104,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1321,(R u121 Z2102 121),(R u121 Z2932 121)⟩,⟨(R u112 Z784 112),Z1512,(R u112 Z2359 112),Z3376⟩,⟨Z987,(R u65 Z1676 65),(R (R Z2616 u52 52) u59 59),Z3696⟩⟩,⟨⟨⟨Z391,Z4042,Z391,Z391⟩,(R Z1186 u8 8),(R u70 Z1938 70),Z2817⟩,⟨⟨(R Z627 u69 69),Z4136,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,Z2181,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨(R u65 Z837 65),Z1534,(R u112 Z2411 112),Z3495⟩,⟨Z1013,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2682,Z3786⟩⟩,⟨⟨⟨Z448,Z4061,Z448,Z448⟩,(R Z1215 u72 72),(R u7 Z1976 7),Z2844⟩,⟨⟨(R u70 Z674 70),Z4165,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1453 u61 61),(R u44 (R u42 Z2238 42) 44),(R Z3209 u125 125)⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1582 u91 91),(R u112 Z2470 112),Z3553⟩,⟨(R Z1053 u69 69),Z1789,(R Z2722 u61 61),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,Z1852,(R u50 Z2764 50)⟩,⟨⟨Z556,Z4088,Z556,Z556⟩,(R Z1294 u58 58),Z2049,Z2897⟩,⟨(R u71 Z730 71),Z1492,(R Z2327 u125 125),Z3323⟩,⟨Z957,(R Z1636 u128 128),(R u121 Z2531 121),Z3619⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4027,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1150 71),(R Z1900 u69 69),(R Z2801 u114 114)⟩,⟨⟨Z599,Z4110,Z599,Z599⟩,Z1388,(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨(R u1 Z798 1),Z1517,(R u112 Z2371 112),Z3384⟩,⟨Z992,(R u65 Z1684 65),Z2627,Z3735⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4046,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1193,(R u70 Z1946 70),Z2823⟩,⟨⟨(R u6 Z641 6),Z4153,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1420,(R (R Z2217 u108 108) u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u50 Z849 50),Z1544,(R u112 Z2415 112),Z3505⟩,⟨(R Z1027 u5 5),Z1763,Z2692,Z3803⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),(R (R Z4065 u27 27) u91 91),(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u57 Z1226 57),(R u71 Z1993 71),Z2849⟩,⟨Z682,Z1466,Z2278,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z898,Z1587,(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3564⟩,⟨(R u6 Z1069 6),Z1799,Z2736,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3883,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1120 7),(R Z1874 u5 5),Z2768⟩,⟨⟨Z564,Z4093,Z564,Z564⟩,Z1312,Z2064,Z2908⟩,⟨Z751,Z1497,(R u42 Z2335 42),Z3333⟩,⟨(R Z977 u52 52),(R u1 Z1644 1),(R u50 Z2551 50),Z3645⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4031,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),(R u6 Z1915 6),Z2806⟩,⟨⟨Z610,Z4126,Z610,Z610⟩,Z1392,(R u42 Z2124 42),(R u121 Z2976 121)⟩,⟨(R u1 Z811 1),Z1522,Z2396,Z3390⟩,⟨Z996,(R u50 (R u42 Z1701 42) 50),(R Z2642 u123 123),Z3757⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4050,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1200,(R u70 Z1951 70),Z2835⟩,⟨⟨(R u6 Z651 6),Z4157,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1425 u91 91),(R Z2222 u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u50 Z860 50),Z1562,Z2421,Z3517⟩,⟨Z1035,Z1774,(R Z2696 u114 114),Z3816⟩⟩,⟨⟨⟨Z478,(R (R Z4072 u27 27) u91 91),Z478,Z478⟩,(R u121 Z1249 121),(R u71 Z2000 71),Z2855⟩,⟨(R u7 Z700 7),(R Z1477 u125 125),(R Z2297 u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨(R (R Z919 u3 3) u27 27),(R Z1612 u64 64),Z2488,Z3570⟩,⟨(R u6 Z1076 6),Z1828,(R Z2750 u125 125),Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4016,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),Z1881,Z2781⟩,⟨⟨(R Z575 u108 108),Z4099,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1317,(R u57 (R u42 Z2074 42) 57),(R u57 Z2926 57)⟩,⟨(R u112 Z775 112),Z1508,(R u42 Z2346 42),Z3352⟩,⟨Z982,(R u1 Z1659 1),(R (R u50 Z2566 50) u58 58),Z3668⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4035,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1174,(R u6 Z1923 6),Z2812⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,Z1412,(R u44 (R u42 Z2132 42) 44),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u65 Z828 65),Z1528,(R Z2404 u48 48),Z3446⟩,⟨Z1001,Z1720,Z2678,Z3778⟩⟩,⟨⟨⟨Z424,Z4057,Z424,Z424⟩,(R Z1210 u72 72),(R u7 Z1965 7),Z2839⟩,⟨⟨(R u70 Z667 70),Z4161,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1431,(R u44 Z2231 44),(R (R Z3205 u125 125) u128 128)⟩,⟨Z873,Z1570,Z2427,Z3545⟩,⟨Z1043,Z1780,Z2704,Z3828⟩⟩,⟨⟨⟨Z513,(R (R Z4076 u27 27) u91 91),Z513,Z513⟩,(R u121 Z1261 121),Z2005,Z2859⟩,⟨(R u71 Z714 71),Z1481,Z2306,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z931,Z1618,(R u57 (R u50 Z2497 50) 57),Z3596⟩,⟨(R u70 Z1091 70),Z1837,(R u50 Z2754 50),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1100 70),(R Z1849 u108 108),(R u50 Z2760 50)⟩,⟨⟨Z527,Z4085,Z527,Z527⟩,(R Z1291 u58 58),(R u112 Z2042 112),Z2886⟩,⟨(R u71 Z726 71),Z1488,(R Z2323 u125 125),Z3319⟩,⟨Z951,Z1630,(R u121 Z2525 121),Z3614⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4022,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),Z1890,Z2793⟩,⟨⟨Z580,Z4107,Z580,Z580⟩,Z1375,(R u121 Z2104 121),(R u121 Z2933 121)⟩,⟨(R Z786 u72 72),Z1513,Z2363,Z3378⟩,⟨Z989,(R u65 Z1679 65),(R (R Z2618 u52 52) u59 59),Z3708⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4043,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1187 u8 8),(R u70 Z1940 70),Z2818⟩,⟨⟨(R Z628 u69 69),Z4137,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,Z2207,(R (R Z3102 u108 108) u123 123)⟩,⟨Z840,Z1537,(R u112 Z2412 112),Z3496⟩,⟨Z1019,Z1746,Z2683,Z3787⟩⟩,⟨⟨⟨Z450,Z4062,Z450,Z450⟩,Z1216,(R u7 Z1978 7),Z2845⟩,⟨⟨(R u70 Z676 70),Z4166,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,(R u44 (R u42 Z2239 42) 44),Z3211⟩,⟨(R (R Z895 u66 66) u114 114),(R Z1583 u91 91),(R u112 Z2476 112),Z3555⟩,⟨Z1057,(R Z1794 u67 67),(R Z2726 u61 61),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1110,Z1860,(R u50 Z2765 50)⟩,⟨⟨Z558,Z4089,Z558,Z558⟩,(R Z1295 u58 58),(R u112 Z2051 112),Z2904⟩,⟨(R u71 Z732 71),Z1493,(R Z2328 u125 125),Z3325⟩,⟨Z962,(R Z1637 u128 128),(R u121 Z2532 121),Z3620⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4028,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),(R Z1901 u69 69),(R Z2802 u114 114)⟩,⟨⟨(R Z601 u5 5),Z4111,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1389,(R u44 (R u42 Z2119 42) 44),(R u121 Z2944 121)⟩,⟨(R u1 Z800 1),Z1518,(R Z2380 u106 106),Z3385⟩,⟨Z993,(R u65 Z1685 65),Z2630,Z3737⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4047,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1194,(R u70 Z1947 70),Z2824⟩,⟨⟨(R u6 Z647 6),Z4154,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,(R (R Z2219 u108 108) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u50 Z854 50),Z1549,(R u112 Z2416 112),Z3506⟩,⟨Z1031,(R Z1768 u3 3),Z2693,Z3805⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),(R (R Z4067 u27 27) u91 91),(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u57 Z1234 57),(R u71 Z1994 71),Z2850⟩,⟨Z686,Z1468,Z2283,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z902,(R Z1609 u64 64),(R (R u112 Z2485 112) u128 128),Z3566⟩,⟨(R u6 Z1071 6),Z1800,Z2745,Z3854⟩⟩⟩,⟨⟨⟨⟨Z187,Z3884,Z187,Z187⟩,(R u7 Z1122 7),(R Z1875 u5 5),(R u50 Z2770 50)⟩,⟨⟨Z567,Z4096,Z567,Z567⟩,Z1313,(R u57 (R u42 Z2067 42) 57),(R Z2909 u128 128)⟩,⟨(R (R Z761 u8 8) u48 48),Z1499,(R u42 Z2336 42),Z3335⟩,⟨Z978,(R u1 Z1647 1),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3651⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4032,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,(R u6 Z1918 6),Z2807⟩,⟨⟨Z612,Z4127,Z612,Z612⟩,Z1393,(R u42 Z2126 42),(R u121 Z2979 121)⟩,⟨(R u65 Z821 65),Z1523,Z2398,Z3408⟩,⟨Z998,(R u50 Z1705 50),(R Z2644 u123 123),Z3763⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4051,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1202,Z1952,Z2836⟩,⟨⟨(R u6 Z653 6),Z4158,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1426 u91 91),(R u44 (R u42 Z2225 42) 44),Z3201⟩,⟨(R u50 Z863 50),Z1563,Z2422,Z3519⟩,⟨Z1037,Z1775,(R Z2697 u114 114),Z3823⟩⟩,⟨⟨⟨Z501,(R (R Z4073 u27 27) u91 91),Z501,Z501⟩,(R u121 Z1251 121),(R u71 Z2002 71),Z2856⟩,⟨(R u7 Z701 7),(R Z1478 u125 125),(R Z2299 u61 61),Z3257⟩,⟨(R (R Z924 u3 3) u27 27),(R Z1613 u64 64),(R u57 (R u50 Z2490 50) 57),Z3589⟩,⟨(R u6 Z1077 6),Z1829,(R Z2751 u125 125),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z4017 u27 27) u91 91),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1129 7),Z1883,Z2782⟩,⟨⟨(R Z576 u108 108),Z4100,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1318,(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨Z777,Z1509,(R u42 Z2348 42),Z3372⟩,⟨Z983,Z1661,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3670⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4036,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1178,(R u6 Z1924 6),Z2813⟩,⟨⟨Z619,Z4131,Z619,Z619⟩,Z1413,(R (R u42 Z2142 42) u58 58),Z3093⟩,⟨(R u65 Z830 65),Z1531,(R Z2407 u48 48),Z3472⟩,⟨Z1002,(R (R Z1742 u66 66) u114 114),Z2679,Z3780⟩⟩,⟨⟨⟨(R u42 Z431 42),Z4058,(R u42 Z431 42),(R u42 Z431 42)⟩,(R Z1212 u72 72),(R u7 Z1967 7),Z2840⟩,⟨⟨(R u70 Z668 70),Z4162,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1439,(R u44 Z2232 44),(R (R Z3206 u125 125) u128 128)⟩,⟨Z876,Z1575,Z2434,Z3546⟩,⟨Z1045,Z1783,Z2707,Z3829⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z4077,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1269,Z2011,(R (R Z2880 u52 52) u64 64)⟩,⟨(R u71 Z717 71),Z1482,Z2309,(R (R Z3262 u123 123) u128 128)⟩,⟨Z937,Z1619,(R u57 Z2499 57),Z3602⟩,⟨(R u70 Z1093 70),Z1841,Z2755,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3876,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1102 70),(R Z1850 u108 108),Z2761⟩,⟨⟨Z548,Z4086,Z548,Z548⟩,(R Z1292 u58 58),(R u112 Z2045 112),Z2891⟩,⟨(R u71 Z727 71),Z1490,(R Z2325 u125 125),Z3320⟩,⟨Z952,Z1634,(R u121 Z2528 121),Z3615⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4023,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),Z1892,Z2794⟩,⟨⟨Z590,Z4108,Z590,Z590⟩,Z1386,(R u121 Z2106 121),(R u121 Z2934 121)⟩,⟨Z792,Z1514,Z2365,Z3380⟩,⟨Z990,(R u65 Z1681 65),Z2623,Z3710⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4044,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1190,(R u70 Z1941 70),Z2820⟩,⟨⟨Z633,Z4138,Z633,Z633⟩,Z1418,Z2209,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨Z845,Z1538,(R u112 Z2413 112),Z3500⟩,⟨Z1022,Z1754,Z2690,Z3789⟩⟩,⟨⟨⟨Z453,(R (R Z4063 u27 27) u91 91),Z453,Z453⟩,(R u57 Z1223 57),(R u71 Z1988 71),Z2846⟩,⟨⟨(R u70 Z677 70),Z4167,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1460,(R u44 Z2243 44),Z3231⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1585 u91 91),(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3559⟩,⟨(R u6 Z1063 6),(R Z1795 u67 67),Z2729,Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3881,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1116 7),Z1866,(R u50 Z2766 50)⟩,⟨⟨Z559,Z4090,Z559,Z559⟩,Z1303,(R u112 Z2054 112),(R Z2906 u128 128)⟩,⟨Z735,Z1494,Z2329,Z3328⟩,⟨(R Z973 u52 52),(R Z1638 u128 128),(R Z2537 u114 114),Z3623⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4029,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1153 71),(R Z1902 u69 69),(R Z2804 u114 114)⟩,⟨⟨(R Z602 u5 5),Z4112,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,(R u44 (R u42 Z2121 42) 44),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨(R u1 Z804 1),Z1519,Z2382,Z3386⟩,⟨Z994,Z1687,Z2639,Z3754⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z4048 u27 27) u91 91),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1196,(R u70 Z1949 70),Z2833⟩,⟨⟨(R u6 Z648 6),Z4155,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1422 u91 91),(R (R Z2220 u108 108) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z856,Z1550,(R u112 Z2418 112),Z3512⟩,⟨Z1032,(R Z1771 u3 3),(R Z2694 u114 114),Z3806⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),(R (R Z4068 u27 27) u91 91),(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R u57 Z1235 57),(R u71 Z1997 71),Z2853⟩,⟨(R u7 Z694 7),Z1471,Z2287,(R (R Z3235 u61 61) u64 64)⟩,⟨Z905,(R Z1610 u64 64),(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3568⟩,⟨(R u6 Z1073 6),(R u44 Z1804 44),(R Z2747 u125 125),Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3886,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),(R Z1876 u5 5),(R u50 Z2771 50)⟩,⟨⟨Z570,Z4097,Z570,Z570⟩,Z1315,(R u57 (R u42 Z2070 42) 57),(R Z2910 u128 128)⟩,⟨Z771,Z1500,Z2337,Z3339⟩,⟨Z980,(R u1 Z1653 1),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3661⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4033 u27 27) u91 91),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1163,(R u6 Z1920 6),Z2808⟩,⟨⟨Z613,Z4128,Z613,Z613⟩,Z1394,(R u44 (R u42 Z2128 42) 44),(R (R Z2998 u106 106) u114 114)⟩,⟨(R u65 Z824 65),Z1525,Z2399,Z3437⟩,⟨Z999,(R u50 (R u42 Z1707 42) 50),(R Z2645 u123 123),Z3775⟩⟩,⟨⟨⟨Z417,Z4053,Z417,Z417⟩,Z1204,Z1958,Z2837⟩,⟨⟨(R u70 Z661 70),Z4159,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R u44 (R u42 Z2226 42) 44),Z3203⟩,⟨(R Z866 u2 2),Z1564,Z2424,Z3524⟩,⟨Z1039,Z1777,(R Z2699 u114 114),Z3826⟩⟩,⟨⟨⟨Z504,(R (R Z4074 u27 27) u91 91),Z504,Z504⟩,(R u121 Z1252 121),(R u71 Z2003 71),Z2857⟩,⟨(R u7 Z704 7),(R Z1479 u125 125),(R Z2301 u61 61),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z925,Z1614,(R u57 (R u50 Z2493 50) 57),Z3591⟩,⟨(R u70 Z1086 70),Z1831,(R Z2752 u125 125),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4018,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1130 7),Z1884,Z2783⟩,⟨⟨(R Z577 u108 108),Z4101,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1319,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨(R u112 Z778 112),Z1510,(R u112 Z2357 112),Z3373⟩,⟨Z984,(R u65 Z1670 65),Z2594,Z3689⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4038,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1181,(R u6 Z1925 6),Z2814⟩,⟨⟨Z622,Z4134,Z622,Z622⟩,Z1414,Z2170,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨(R u65 Z832 65),Z1532,(R u112 Z2409 112),Z3488⟩,⟨Z1003,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2680,Z3783⟩⟩,⟨⟨⟨(R u42 Z437 42),Z4059,(R u42 Z437 42),(R u42 Z437 42)⟩,(R Z1213 u72 72),(R u7 Z1968 7),Z2841⟩,⟨⟨(R u70 Z670 70),Z4163,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1450 u61 61),(R u44 Z2233 44),(R (R Z3207 u125 125) u128 128)⟩,⟨Z882,Z1576,(R u112 Z2463 112),Z3550⟩,⟨Z1048,Z1784,Z2713,Z3830⟩⟩,⟨⟨⟨(R Z522 u67 67),Z4078,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1271,(R (R Z2033 u8 8) u48 48),(R (R Z2881 u52 52) u64 64)⟩,⟨(R u71 Z720 71),Z1485,Z2315,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z945 u67 67) u91 91),Z1621,(R u57 Z2503 57),Z3610⟩,⟨(R u70 Z1095 70),Z1844,Z2757,Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
