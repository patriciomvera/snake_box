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
private def s2388822 : Store4 := (node (node (node (node (node (lf 286739) (lf 10994736874783114616866) (lf 14027432139) (lf 3293443)) (node (lf 1695919) (lf 3557187603) (lf 123709622395033) (lf 3318163)) (node (lf 119307280507029) (lf 68723570860061) (lf 130857454854342) (lf 15435874311)) (node (lf 93469629776035) (lf 5704851525) (lf 132507192090831) (lf 116560312827956))) (node (node (lf 303109) (lf 7315365933) (lf 1071971074416656582) (lf 3326223)) (node (lf 1812127763) (lf 270245118056103956) (lf 121510733455517) (lf 10201636888)) (node (lf 837756402579759250) (lf 9298010295745849426076) (lf 495455339820105802) (lf 12483436602)) (node (lf 810742502202318980) (lf 12027736542807803314182) (lf 132507192107217) (lf 138550679928886))) (node (node (lf 40134926082057) (lf 7449468971) (lf 8855446076609906966672) (lf 3227943)) (node (lf 83417800140907063963435012) (lf 279253966913847318) (lf 123709622460577) (lf 1835141)) (node (lf 12684894365) (lf 106115691421873) (lf 68726792478765) (lf 16107315312)) (node (lf 127005338443943) (lf 128107132035271) (lf 9445818463007429755056) (lf 16107700336))) (node (node (lf 1286277) (lf 11215841098488869093392) (lf 119311307415701) (lf 3227973)) (node (lf 10256632912558071889926) (lf 3825541145) (lf 7315677253) (lf 12080021511)) (node (lf 106113677893785) (lf 4765294659) (lf 1135039063399416012) (lf 98967321215016)) (node (lf 252227970163589128) (lf 120410416455883) (lf 17249050845) (lf 15436824678)))) (node (node (node (lf 1335429) (lf 1053944579064430763) (lf 14832771277) (lf 3211529)) (node (lf 270353) (lf 3959840803) (lf 120960977551514) (lf 3252619)) (node (lf 7969714099905612644488) (lf 11658900734477227884572) (lf 130857387475110) (lf 16107044871)) (node (lf 3557072931) (lf 117111478853827) (lf 131407411994831) (lf 128654940913716))) (node (node (lf 1351813) (lf 12685025453) (lf 1513271052884082704) (lf 3162391)) (node (lf 10134659219) (lf 12617949348) (lf 139103322218709) (lf 12080685108)) (node (lf 4093878299) (lf 4228309039) (lf 495454789460115498) (lf 13422960712)) (node (lf 56628003282983) (lf 127007486173379) (lf 132507191877809) (lf 14631256122))) (node (node (lf 110512261243017) (lf 11879702699) (lf 5704933395) (lf 3309867)) (node (lf 99516339658901) (lf 12752183446) (lf 1153045214430625952) (lf 15704563818)) (node (lf 14832607389) (lf 141300197744817) (lf 68727060930637) (lf 98966247473176)) (node (lf 127005875298467) (lf 128106595131529) (lf 6577340466) (lf 15034024008))) (node (node (lf 1679533) (lf 132503030849705) (lf 120960776315028) (lf 3342663)) (node (lf 100615985488019) (lf 33539064487979) (lf 7248560196) (lf 12482723847)) (node (lf 7084274890716363292816) (lf 6644359235) (lf 1135039063399170220) (lf 109962437656616)) (node (lf 128104984289447) (lf 120410416439491) (lf 141304224686305) (lf 15436873830)))) (node (node (node (lf 1597575) (lf 3020251173) (lf 15906611405) (lf 3260685)) (node (lf 1319057) (lf 33538661834789) (lf 1567303803253391388) (lf 1105925)) (node (lf 972865490711117960) (lf 139101174472891) (lf 132506789159081) (lf 10200743953)) (node (lf 3557138469) (lf 954873085387358340) (lf 1080995317913600174) (lf 12886392886))) (node (node (lf 188423) (lf 15906349229) (lf 123709085573321) (lf 3277083)) (node (lf 1220629) (lf 103366241058964) (lf 9298167940976811344076) (lf 12483338298)) (node (lf 6241394717) (lf 106115691405471) (lf 1941613) (lf 1786001)) (node (lf 56628540203047) (lf 40136939708425) (lf 141303419314385) (lf 131953878499386))) (node (node (lf 237585) (lf 12819226795) (lf 51132995625029) (lf 3309873)) (node (lf 6641530511650192507012) (lf 31339772813337) (lf 876643) (lf 16912523388)) (node (lf 10671579287) (lf 141300197728417) (lf 110016824881924623630434348) (lf 109961363914776)) (node (lf 8486322021408760414342) (lf 8560226109437932765320) (lf 1925339) (lf 138551887888456))) (node (node (lf 1302673) (lf 132504104607917) (lf 680007) (lf 3342667)) (node (lf 819742003734659206) (lf 270248416591036442) (lf 7248314404) (lf 13422362631)) (node (lf 3422855203) (lf 13624729795) (lf 7584211047) (lf 126455112319016)) (node (lf 1044931881915957412) (lf 6241755211) (lf 141304157569248) (lf 128658296356966)))) (node (node (node (lf 873787397950718084) (lf 4094042157) (lf 16040730831) (lf 3211535)) (node (lf 1543675923) (lf 33538661720085) (lf 139103322218715) (lf 1187845)) (node (lf 155035032059931) (lf 139101174472885) (lf 131957033337000) (lf 12080783412)) (node (lf 99517413499043) (lf 4899528771) (lf 62129789829168) (lf 15033876534))) (node (node (lf 1237127) (lf 4228259887) (lf 132505178579145) (lf 3277089)) (node (lf 29139004497941) (lf 34638307581975) (lf 9298167940976408625308) (lf 14228168788)) (node (lf 10805813403) (lf 864796144299327662) (lf 8389501035) (lf 15436226662)) (node (lf 96218610196643) (lf 43985364631560) (lf 9445818464107210014896) (lf 1786048))) (node (node (lf 368669) (lf 8781505959783715651750) (lf 50583239802948) (lf 3277119)) (node (lf 30238247673875) (lf 3825655833) (lf 6913024067) (lf 10200743943)) (node (lf 158331889221648) (lf 1153027620231151776) (lf 139104127639757) (lf 126454038577176)) (node (lf 31339370061861) (lf 1663051) (lf 68726792364093) (lf 128657088397396))) (node (node (lf 1433735) (lf 8855301943827497320592) (lf 5503500310) (lf 3178845)) (node (lf 252215324504653832) (lf 33539064504365) (lf 56631426072614) (lf 1785863)) (node (lf 3615787041520735256611) (lf 46734412128323) (lf 7449960495) (lf 100067638165556)) (node (lf 1044931881915941000) (lf 7315529805) (lf 3187075) (lf 138554169589866))))) (node (node (node (node (lf 548899) (lf 10994736881380318609451) (lf 13758980293) (lf 3326211)) (node (lf 927837191354318982) (lf 3959873587) (lf 123159866671304) (lf 3342701)) (node (lf 119307817394327) (lf 68723570810925) (lf 130857454854310) (lf 15436144742)) (node (lf 1351717) (lf 5704884293) (lf 132507192090799) (lf 14631206964))) (node (node (lf 565253) (lf 11879686315) (lf 1712209) (lf 3178773)) (node (lf 5570224147) (lf 270246767524872212) (lf 139103053766861) (lf 11274616837)) (node (lf 981871590655615122) (lf 1564735) (lf 495455339820105770) (lf 1572881)) (node (lf 1368103) (lf 113812943986883) (lf 141303419363561) (lf 12886425658))) (node (node (lf 79790579942186610048679940) (lf 4228243495) (lf 8855446076609772716176) (lf 3309863)) (node (lf 83418980732527781374738436) (lf 279253416822489110) (lf 1153045214430691536) (lf 15435874309)) (node (lf 14832378013) (lf 106115691421857) (lf 8389533805) (lf 16912449553)) (node (lf 127005875314855) (lf 128107668906183) (lf 811091) (lf 16913006716))) (node (node (lf 1417349) (lf 11216124826914795126800) (lf 121510330671253) (lf 3342661)) (node (lf 87421443301523) (lf 11511025036863824265240) (lf 7315677221) (lf 12080701492)) (node (lf 123705863938201) (lf 5033730115) (lf 1135039063399415980) (lf 100066832859176)) (node (lf 252227970163572744) (lf 129206509478091) (lf 1153060608667254972) (lf 15705260138)))) (node (node (node (lf 1597573) (lf 1053944578930204834) (lf 15906513101) (lf 3178765)) (node (lf 401425) (lf 3959840787) (lf 1810525) (lf 3187075)) (node (lf 972865490711134356) (lf 106115557187765) (lf 132506789404873) (lf 16107233392)) (node (lf 29140078370853) (lf 117111747289283) (lf 131407411994799) (lf 131953475846196))) (node (node (lf 1613957) (lf 15906250925) (lf 114912858317001) (lf 3277079)) (node (lf 10403094675) (lf 12617949332) (lf 123709890928797) (lf 12214255621)) (node (lf 6241361947) (lf 1432179320012849198) (lf 16040960235) (lf 14227767313)) (node (lf 56628540153895) (lf 927851487757353094) (lf 141303419347177) (lf 15033909306))) (node (node (lf 6198790635083801870468) (lf 11879702695) (lf 680003) (lf 3178801)) (node (lf 117108525703317) (lf 12282282134) (lf 1153045214162190496) (lf 16107044869)) (node (lf 10805829787) (lf 141300197744801) (lf 68727060930605) (lf 100065759117336)) (node (lf 127005875364007) (lf 128107132035209) (lf 2072811) (lf 126457259802696))) (node (node (lf 918828892453732484) (lf 132504104607919) (lf 118761551593620) (lf 3162443)) (node (lf 711652314142883974) (lf 34638576115755) (lf 7248560164) (lf 12483354682)) (node (lf 8264866511433774596240) (lf 3615931174303144902723) (lf 1957999) (lf 116559507521576)) (node (lf 128104984289445) (lf 1053955576194228418) (lf 141304224686273) (lf 15705309290)))) (node (node (node (lf 1335443) (lf 4094009387) (lf 8707854109071898132676) (lf 3293453)) (node (lf 1450129) (lf 29140480991253) (lf 1567320846287601692) (lf 1089543)) (node (lf 1269787) (lf 103916399665309) (lf 131957033582792) (lf 11274616849)) (node (lf 88253503491431971867082756) (lf 954875284410613892) (lf 1076488969238724782) (lf 109963377180726))) (node (node (lf 319495) (lf 8707709976289488486564) (lf 132505178595529) (lf 3178785)) (node (lf 29138736029715) (lf 1499191) (lf 8265136760400524181660) (lf 1572997)) (node (lf 4093878293) (lf 106115691372719) (lf 7584194667) (lf 1835025)) (node (lf 88858040197222780681601030) (lf 44535120453641) (lf 141303419314353) (lf 138550948364346))) (node (node (lf 368657) (lf 12819226791) (lf 51132995624981) (lf 3211577)) (node (lf 7822122132367603810436) (lf 3825655861) (lf 811075) (lf 1187847)) (node (lf 12819095707) (lf 141300197630113) (lf 139104396091627) (lf 116558433779736)) (node (lf 8486322024707295297670) (lf 8560262138234951729288) (lf 1925307) (lf 14631469140))) (node (node (lf 1433745) (lf 132504104607913) (lf 679959) (lf 3178833)) (node (lf 1253401) (lf 279255615845777434) (lf 1892455) (lf 13422878792)) (node (lf 2886000675) (lf 111063963566275) (lf 62129856897071) (lf 128654135607336)) (node (lf 8560081976655523119240) (lf 7315497035) (lf 141304157569216) (lf 131956831289446)))) (node (node (node (lf 1089541) (lf 7315267629) (lf 13893198023) (lf 3244303)) (node (lf 1812111379) (lf 270246767524986916) (lf 123709890977949) (lf 1089553)) (node (lf 102815008792731) (lf 139101174472877) (lf 1925227) (lf 12214255633)) (node (lf 99517413531813) (lf 56629748359235) (lf 62129789599792) (lf 126456051843126))) (node (node (lf 1368199) (lf 7449485359) (lf 132506252353741) (lf 3195173)) (node (lf 46731190542357) (lf 279253966913945638) (lf 123709890961569) (lf 1785861)) (node (lf 10537361557) (lf 864796144299327646) (lf 7315742797) (lf 15704342545)) (node (lf 100616656707747) (lf 43985364615176) (lf 8892402629997261095088) (lf 1835200))) (node (node (lf 630829) (lf 1450033) (lf 50583239802900) (lf 3309887)) (node (lf 1677910035) (lf 31339638497305) (lf 6913024035) (lf 10201653272)) (node (lf 106113677910169) (lf 9445602264933595480224) (lf 139104127639725) (lf 128653061865496)) (node (lf 2066251531580122365960) (lf 181424519471170) (lf 8389492828) (lf 131955623329876))) (node (node (lf 1695879) (lf 3691421747) (lf 123709622493385) (lf 3195229)) (node (lf 252219172996694024) (lf 33539064504349) (lf 60480052314150) (lf 1785991)) (node (lf 11208532131) (lf 5704818755) (lf 7449927727) (lf 102266661453876)) (node (lf 1400875) (lf 6241755205) (lf 3195139) (lf 138554572243056))))) (node (node (node (node (lf 9518817198302440767492) (lf 837765199746654370) (lf 15906480331) (lf 3350935)) (node (lf 1187857) (lf 3691405347) (lf 119311240331416) (lf 3285391)) (node (lf 119307817394325) (lf 68723570810909) (lf 1071984270166769830) (lf 15704342535)) (node (lf 29139809902627) (lf 97926090784102505085681668) (lf 132507192058063) (lf 15033860148))) (node (node (lf 1122437) (lf 11611234469) (lf 62127843418185) (lf 3227925)) (node (lf 5570256915) (lf 103915996881045) (lf 139103053766813) (lf 11275378728)) (node (lf 1286173) (lf 4228341815) (lf 495455339819909162) (lf 1573009)) (node (lf 56627600613411) (lf 127007083520195) (lf 132507192074449) (lf 109963645616186))) (node (node (lf 79791760533807327459983364) (lf 7449468967) (lf 696403) (lf 3162411)) (node (lf 99516071190675) (lf 105015642742935) (lf 1013430876934635680) (lf 15436128358)) (node (lf 12684861589) (lf 141300197744829) (lf 7584194637) (lf 16912621692)) (node (lf 100617059360931) (lf 128107132035269) (lf 811059) (lf 116561655005256))) (node (node (lf 1417373) (lf 11216124826914660876304) (lf 120960776315076) (lf 3162439)) (node (lf 100615582834835) (lf 1531963) (lf 6644342821) (lf 12214255623)) (node (lf 123708011454621) (lf 5570601027) (lf 1080994218401956012) (lf 102265856147496)) (node (lf 97318121824421) (lf 120410282221763) (lf 909375) (lf 16107913328)))) (node (node (node (lf 1204359) (lf 1053944579064422562) (lf 14832738501) (lf 3195149)) (node (lf 663569) (lf 1482805) (lf 68725718556749) (lf 3219847)) (node (lf 972861642219094152) (lf 106115557187757) (lf 132506789404841) (lf 16912449543)) (node (lf 3020234789) (lf 117111747322053) (lf 1080995317913796814) (lf 138550545711156))) (node (node (lf 1105927) (lf 12684992677) (lf 123709085573325) (lf 3162395)) (node (lf 10403111059) (lf 12148048020) (lf 139103322218701) (lf 12214902838)) (node (lf 2214830101) (lf 106115691405495) (lf 15906726059) (lf 14228267092)) (node (lf 56628003266595) (lf 1035941177349128326) (lf 132507057856689) (lf 126456320278586))) (node (node (lf 7379382255801213173892) (lf 12819243183) (lf 679955) (lf 3211569)) (node (lf 117110136316053) (lf 104465886920854) (lf 9445746396616225063072) (lf 16107217008)) (node (lf 10805829783) (lf 106115557105825) (lf 8389501005) (lf 102264782405656)) (node (lf 6715398561535624495238) (lf 128107668906121) (lf 2072795) (lf 128656283091016))) (node (node (lf 385041) (lf 106114751766697) (lf 120960574849172) (lf 3195211)) (node (lf 819738705199775878) (lf 279256166205636650) (lf 6577225764) (lf 1572871)) (node (lf 2617548835) (lf 13356277955) (lf 62129856929895) (lf 14631108648)) (node (lf 128104984289417) (lf 1679437) (lf 141304224555201) (lf 16107962480)))) (node (node (node (lf 1597587) (lf 7315234859) (lf 14027448523) (lf 3326221)) (node (lf 1712273) (lf 33538930286629) (lf 123709890978005) (lf 1106053)) (node (lf 1270046982634954770) (lf 106115557138605) (lf 131957033582760) (lf 11275477032)) (node (lf 95119098552483) (lf 954875284611965060) (lf 1974385) (lf 116560447045686))) (node (node (lf 581639) (lf 1433647) (lf 132506252353743) (lf 3211553)) (node (lf 46730922074131) (lf 34638307680295) (lf 9298167940976811344028) (lf 13422862408)) (node (lf 6241361941) (lf 106115691372703) (lf 68727060930667) (lf 1835153)) (node (lf 88859811084653856798556166) (lf 43985364631620) (lf 132506789224625) (lf 13423345736))) (node (node (lf 630801) (lf 16040452263) (lf 46734814781461) (lf 3178813)) (node (lf 7822230220957683957892) (lf 31339772715033) (lf 811043) (lf 1105937)) (node (lf 12819095703) (lf 869299194305052832) (lf 132507057873101) (lf 14630977560)) (node (lf 1384489) (lf 8560262142083443769480) (lf 1794235) (lf 15034122324))) (node (node (lf 1695889) (lf 7084346957107568115856) (lf 5570617367) (lf 3211601)) (node (lf 144128933447761928) (lf 855787295844155546) (lf 60480052543558) (lf 14227767303)) (node (lf 3422871587) (lf 1613893) (lf 7584210991) (lf 131952670539816)) (node (lf 1044928033423917192) (lf 5436448837) (lf 141304157438144) (lf 138553901154406)))) (node (node (node (lf 73733) (lf 4094009381) (lf 16040714443) (lf 3260687)) (node (lf 3422724115) (lf 270246767524986900) (lf 121510733455565) (lf 1187973)) (node (lf 120407194837147) (lf 139101174472861) (lf 61030211084331) (lf 12215001142)) (node (lf 774711505958748292) (lf 6912811079) (lf 62129655382064) (lf 128655075131446))) (node (node (lf 1630343) (lf 3154468903) (lf 132506252353737) (lf 3227941)) (node (lf 46732801155093) (lf 279253966913945622) (lf 141302345474257) (lf 1785989)) (node (lf 12684861595) (lf 864796144299262110) (lf 7315742765) (lf 15704662122)) (node (lf 127004935774371) (lf 128106595147973) (lf 9445818464107209818288) (lf 15436611686))) (node (node (lf 9887797121271134814212) (lf 62125695688745) (lf 46734747664404) (lf 3350935)) (node (lf 3691192343) (lf 3825639465) (lf 7181459523) (lf 11274616839)) (node (lf 123705863954585) (lf 1153027620231053472) (lf 139104396091597) (lf 131951596797976)) (node (lf 252227970163589156) (lf 181426532745291) (lf 8389492796) (lf 138552693194836))) (node (node (lf 1433759) (lf 3959857203) (lf 123709622493337) (lf 3277149)) (node (lf 252219172996677640) (lf 68723570860085) (lf 131407277777063) (lf 1835015)) (node (lf 11476967587) (lf 46734412161093) (lf 13503521126143666995246) (lf 12886376500)) (node (lf 58827831894059) (lf 7315497029) (lf 3219847) (lf 58827831894059))))) (node (node (node (node (lf 1204357) (lf 1053937981860438178) (lf 14027432133) (lf 3178761)) (node (lf 139273) (lf 3691405331) (lf 123159866572952) (lf 3309935)) (node (lf 720660063086346376) (lf 11658617006051033448476) (lf 127558852591782) (lf 15704580202)) (node (lf 2751766563) (lf 112713432342723) (lf 132507192058031) (lf 126455917625396))) (node (node (lf 1220741) (lf 11879686309) (lf 1513254010118275088) (lf 3277077)) (node (lf 3025491222364862709779) (lf 103366241058964) (lf 123709890928845) (lf 12080021509)) (node (lf 1946378261) (lf 4228341807) (lf 486447590205374506) (lf 13422362641)) (node (lf 30239724216359) (lf 127007486189767) (lf 141303419363537) (lf 116560715481146))) (node (node (lf 79791760605864921497911300) (lf 7449600047) (lf 5704933443) (lf 3195179)) (node (lf 117110136283283) (lf 12752183462) (lf 1153045214430691488) (lf 15704342533)) (node (lf 14832345237) (lf 106115691323553) (lf 7584194605) (lf 92369177608216)) (node (lf 127005338427555) (lf 128107668906181) (lf 679987) (lf 14631370824))) (node (node (lf 1679517) (lf 106114751783081) (lf 990910679573102740) (lf 3227975)) (node (lf 100615985504407) (lf 34638710399019) (lf 7315431461) (lf 12214919222)) (node (lf 123708011454617) (lf 5033746499) (lf 1135037413930401964) (lf 12886278184)) (node (lf 128104447402149) (lf 129206375243971) (lf 901182) (lf 16913219708)))) (node (node (node (lf 1335431) (lf 1417261) (lf 15906480325) (lf 3244301)) (node (lf 1187977) (lf 31339638579237) (lf 68725718556701) (lf 57349)) (node (lf 972865490711134344) (lf 106115557187741) (lf 128108608430249) (lf 16912539772)) (node (lf 3557105701) (lf 918844288368394372) (lf 1080995317913796782) (lf 102266795671606))) (node (node (lf 73735) (lf 15906218149) (lf 132505178595533) (lf 3195163)) (node (lf 84672462880915) (lf 103366241058964) (lf 139103322218653) (lf 12482723845)) (node (lf 4093911069) (lf 106115691405487) (lf 1071986469458493610) (lf 1785873)) (node (lf 56628540137507) (lf 1646665) (lf 132507057660081) (lf 128655343566906))) (node (node (lf 7379454313395251101828) (lf 11745452199) (lf 1744981) (lf 3244337)) (node (lf 117110136348821) (lf 104465886920854) (lf 843875) (lf 16912449541)) (node (lf 12819112095) (lf 141300197728433) (lf 8389500973) (lf 12886147096)) (node (lf 8486285992611741450374) (lf 7969930299079227113608) (lf 2072763) (lf 131954818023496))) (node (node (lf 148437156888582) (lf 132503030833321) (lf 990910679573102740) (lf 3244363)) (node (lf 819742003801809030) (lf 279256166205636634) (lf 59380205125668) (lf 1572999)) (node (lf 2885984291) (lf 13624713411) (lf 7584211051) (lf 15033761832)) (node (lf 792726454291169416) (lf 5167996997) (lf 141303419248833) (lf 16913268860)))) (node (node (node (lf 1597603) (lf 3288703013) (lf 14027448519) (lf 3162383)) (node (lf 1204243) (lf 31339638464533) (lf 123709890977997) (lf 139269)) (node (lf 155033018785810) (lf 106115557138589) (lf 128108541313192) (lf 12080021521)) (node (lf 99517145063587) (lf 1630279) (lf 62129789829200) (lf 14631223350))) (node (node (lf 1122439) (lf 3288719399) (lf 123709085556937) (lf 3244321)) (node (lf 46732801122323) (lf 34638307680279) (lf 9298154428528259072156) (lf 14227767301)) (node (lf 6241624093) (lf 105015911309471) (lf 62129722712141) (lf 15435874321)) (node (lf 88859811120685952352403462) (lf 40136872591368) (lf 9445818464107210014928) (lf 14228652116))) (node (node (lf 237573) (lf 16040583343) (lf 51132995510293) (lf 3277117)) (node (lf 1237015) (lf 3825655849) (lf 7181492323) (lf 1187975)) (node (lf 1318945) (lf 1153027620231151792) (lf 132507057873069) (lf 15033630744)) (node (lf 31338833174565) (lf 8560262142083443753096) (lf 2072701) (lf 126458065109076))) (node (node (lf 1302663) (lf 8855234388183685070992) (lf 581655) (lf 3342673)) (node (lf 252219172996694036) (lf 1548349) (lf 60480052543526) (lf 14228185172)) (node (lf 6644097059) (lf 4899512387) (lf 7449960551) (lf 138549740404776)) (node (lf 1044931881915957384) (lf 6241787981) (lf 3162371) (lf 131957099724906)))) (node (node (node (lf 172037) (lf 7315234853) (lf 16040714439) (lf 3293455)) (node (lf 5570207763) (lf 252230719546621972) (lf 139103053766869) (lf 10200743941)) (node (lf 120407194820755) (lf 9298023808194401632412) (lf 61030076801067) (lf 12482723857)) (node (lf 810742502000967812) (lf 6912794691) (lf 141303419363565) (lf 131953610063926))) (node (node (lf 1122313) (lf 4228243499) (lf 8265082710607389065360) (lf 3211559)) (node (lf 46732801187861) (lf 252231819058266134) (lf 123709890896033) (lf 1835013)) (node (lf 10805813397) (lf 860289795624386718) (lf 68726792478797) (lf 16107044881)) (node (lf 100617059377319) (lf 119311039013063) (lf 9445818464106941382832) (lf 15705047146))) (node (node (lf 1286289) (lf 62125695672361) (lf 50583239688212) (lf 3178821)) (node (lf 3691175955) (lf 3825639449) (lf 7181459491) (lf 11275395112)) (node (lf 123708011454623) (lf 1153027620096835744) (lf 139104396091565) (lf 138548666662936)) (node (lf 252224121671548936) (lf 113813212455107) (lf 8389361724) (lf 1835226))) (node (node (lf 1695903) (lf 3557187619) (lf 119311307448473) (lf 3342685)) (node (lf 88520954929301) (lf 68723570860077) (lf 131407143297191) (lf 1835143)) (node (lf 11476983971) (lf 5167980613) (lf 132507192090855) (lf 109963242962996)) (node (lf 10994520702001000833058) (lf 7315628109) (lf 3227907) (lf 10994520702001000833058))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e443fec2d30ef9 0x200630c806e8fff 0x1bc2fd868d0c31 0x6bc0d88803800a) (w 0x201e1f48372900b 0x179a404c3810f91 0x1564035480b864a 0x1a2c339480d8ab6)) (q (w 0x1a2c305480f8c2e 0x14408c05d0bee 0x17de2fb80049027 0x183240ac5f9016e) (w 0x206602e88178bfa 0x1a3431a481b8c32 0x128e251806a903b 0x204600281911021))) (q (q (w 0x1f5240fc5fb0009 0x6ac15d48099012 0x208e06e82bc9043 0xa7a412c37b09d1) (w 0x2c422d48278162 0x20ae06f88049053 0x20a416c4d10a51 0x14e4290482f84ae)) (q (w 0x1614041483189a2 0x134429985229067 0x20be20f882e906b 0x17f42fd84d30009) (w 0x15242a5805c906f 0x20ee26784ea9073 0xa6a41ec38109d9 0xb2a41fc27d05fa)))) (q (q (q (w 0x210e0d1884181ae 0x199a422c39d076d 0x7c14f46678d12 0x1a2432048478042) (w 0x212e26784ec9093 0x1192426c5710bcd 0xc6c035484f8952 0x214e13981f690a3)) (q (w 0xd7a42ac57b00dd 0x21542f3485784e6 0xb2a42ac6970d1e 0x5f410348598386) (w 0x21761c5846490b7 0x7c42fc44508b9 0x76c35148618046 0x218e139835c83b7))) (q (q (w 0x18ba432c5431075 0x45c30c862f8d1a 0x1a2c316486780de 0x21a61c684648c5b) (w 0x20a435c55f00d5 0xc8c164486d84a6 0x21c60e1850290df 0x13da439c32d0591)) (q (w 0x1ada43ac4cf0ae2 0x133c27c487790c2 0x13d243dc39d10f3 0x21fe2b8887d899e) (w 0x212a435c55d10d5 0x1b0c440c0230042 0x221613d829e9107 0xbba443c5c708b9))))) (q (q (q (q (w 0x1814310488985fa 0x9cc1aa460580de 0x222e18582a88c43 0x2152446c26706a9) (w 0x70c441485590de 0x8400f888490df 0x22462a185dc911f 0x135c449c39d09e9)) (q (w 0x8ec0e181da912b 0x185c42a806f0d86 0x68c0ac86330bf2 0xb2419182cb0bce) (w 0x1a5c010801d0d1e 0x7c00e80fd00ae 0x76e40e867a80af 0x37435580d700ad))) (q (q (w 0x1874342865880af 0xb2a319c06f0656 0x15c17086a310de 0x15e06b80dd0d56) (w 0x142232cc5390d8d 0xb4c44746978346 0x21561398356903b 0x21be066847d0215)) (q (w 0x20f2419c5871065 0xe9c280488f8b86 0x226618c82aa912f 0x43a44dc4810995) (w 0x1294251489d82ce 0x129602080fc8947 0x10341c9489f85b6 0x1ac25785669143)))) (q (q (q (w 0xc7442848a38822 0x22960e181f690a3 0xe4a453c17b0559 0x19aa454c36f0806) (w 0x1a04343466b8d16 0x15f6037857d0c3e 0x176a343c0bd0539 0x17e42fb48ab8a72)) (q (w 0x17e61c084e88bef 0x13da305c60b00b9 0x2f442f48ad8aee 0x22c605c829c915f) (w 0x14a429183f307b5 0x14a613d82bc87e7 0x1ba459c1a303dd 0xdec40f481b9036))) (q (q (w 0x33424145fd8bfa 0x17ee34685fa903f 0x134445ac53309d1 0x177417b82a8916f) (w 0x22ee29c85dc9173 0x134429d838309d1 0x111c2248812917b 0x230629c88b8917f)) (q (w 0x13a2461c5cd0e61 0xc8c2f348c586fe 0x13d2464c56f118f 0x134427548cb8aee) (w 0x233e2f68724919b 0x1722468c1c90a11 0x111422d48d3888a 0x235e222845891ab)))))) (q (q (q (q (q (w 0xa7a46cc38108b1 0x236439448db831e 0x237e0c782a291bb 0x13da470c2f70bbd) (w 0x116a471c4cf035e 0x6ac27b48e5817a 0x23a605e829e91cf 0x13b2475c53109d1)) (q (w 0x33408848ed831e 0x23c62a185da91df 0x23ce28584cf0e71 0x176a47ac2fd0bbd) (w 0x15ac2de48f78a6a 0x23ee06b810691f3 0x13ea47ec61b00dd 0x14cc46642b98572))) (q (q (w 0x24061ce887c91ff 0x1c92481c56b0bcd 0x1cf2482c7410bde 0x14c429c85bb0afe) (w 0x23c2483c0950126 0xc8c1ae49098916 0x24361c0845e9217 0x1cf2487c5430b2d)) (q (w 0x1754390473d8ba2 0x1cf62b7873c9223 0xa6a23bc4770771 0x1a14315491384fa) (w 0x18ae03780e10c3a 0x150c3a0850b120d 0x11641c087290bb6 0x1cd424a872d088a)))) (q (q (q (w 0x230c3a287310916 0x11b2483c7391187 0xfaa48ac0270056 0x1a2c30b43eb86de) (w 0x133c26887f0922f 0x9f413d878e9233 0x21b601d886c9237 0xcd448ec0e70591)) (q (w 0xaa40a280d2923f 0x14d42cb4921855a 0x24961a282c69247 0x249e25684af00d5) (w 0xeac20b841f0b75 0xcec03e83389253 0xa0c19282ee8673 0x24ae0e182c68677))) (q (q (w 0x158a496c68b0cc9 0xd522b0c56100d2 0xb4c3c085638616 0x24c626784f6925f) (w 0x70c3eb82c70346 0x10f42df4933858e 0x174c3ec49358bde 0x24e63eb8577126f)) (q (w 0x24ce16389330386 0x35249dc5c308f1 0x1f7249ec30b061e 0x24fe17b83111122) (w 0x13d24a0c2f70bb9 0x1204087493b9276 0x22ca4a1c04902ce 0x166427b818304b6))))) (q (q (q (q (w 0x1f724a2c4cf09d6 0x60c0f849478b9e 0xbdc1ab49498536 0x150c2cc85dd04b6) (w 0xbdc1a789489297 0x60c41381109293 0x68c0fb81f506a6 0xd4e169827b057e)) (q (w 0x982413c1830535 0x108c344859b0c9e 0xd841c283cf0cc2 0x7bc0c184ed06ea) (w 0x21fc0d181b1072e 0x25142a2854710ea 0x15c426783af03aa 0x193e2e785f08363))) (q (q (w 0x251a407c80f00dd 0x253e2b8894d9296 0x6c24a8c4370989 0x1cac35b80490902) (w 0x143c3eb89330f2a 0x13120d8c5110fb6 0x251424583cb079a 0x150c077814d11e2)) (q (w 0x1f542f687dd0362 0x1f5c49986f70ae2 0x6c628887db0a1e 0x17b44a285430fb9) (w 0x7b41e5c5710faa 0x14443eb87db0362 0x17bc3ea41b18a1e 0x24f21e6c7db03db)))) (q (q (q (w 0x4441aa893d8152 0x2516024848102ce 0x3bc0a6894106a9 0x16542a185f1128a) (w 0x24cc2e787dd0d72 0x81a077c3cd0dee 0x4c05682f50ba6 0x174c42d888a928b)) (q (w 0x1204327495385ea 0x6c406b879506a6 0x1e04076804904e6 0x2514078815112a6) (w 0x9b41a786f71266 0x3ea076c0ef04ce 0x1243a980dd05b2 0x55c1e580ef807e))) (q (q (w 0x1f6c28787d706aa 0x24fc49987950a22 0x1f520d8c5110fb6 0x19941d043539286) (w 0x13b423c868b06c2 0x11c2e285c70c0e 0x37416c80fb057e 0x1bd443a83530ea6)) (q (w 0xebc0ea872b0d6e 0x60c1e681a302ae 0x55c07781f903ee 0x3b4499879506aa) (w 0x3743a940ed8362 0x68c0fc82bf0092 0x24bc14d89490306 0xc2c1a8878104f6))))))) (q (q (q (q (q (q (w 0x1e540d880ed05ee 0x15d440740ed9266 0x16742cc83f7084e 0x17b43ee854311e2) (w 0xebc39586f50faa 0x3b413987db04b6 0x6c62a1894081db 0x67a1e5c049020d)) (q (w 0x24f41ac464f82fa 0x1f5424081670222 0xd4c07680490d72 0x3bc0c188b286a7) (w 0x9ec168829b057e 0xbdc18581570f02 0x374076835706ba 0x24cc3ca83530ea6))) (q (q (w 0xafc2e3847881df 0x140c28081a3072e 0x1f5c287894d0ad6 0x9cc3ed82d9129e) (w 0xd4c3a980dd01de 0x3b607689330f2a 0xa1434486410369 0x1bc16082bd0c36)) (q (w 0xbdc41340ef8bca 0xaea1a9c35703f2 0x198230dc239046e 0x205c32646418d12) (w 0x12330c26100ba 0x5941ad45fb8bf6 0x205e2b789368ccb 0x209e2dc840b0b7d)))) (q (q (q (w 0x3ba497c5350bb9 0x982077c0dd05b2 0x150c2ee85990432 0x1bc30b868b0c96) (w 0x184a30bc5e70652 0xa72309c05d0d02 0xc142ef8937826a 0x17b430b87dc927b)) (q (w 0x1cac37a88170faa 0x185e499879503aa 0x24fe05c83050539 0x91e12382450575) (w 0x24ea1e6c6170799 0x245c0374617873a 0x1bd42ba80ee922f 0x1d4c4a7894d0e56))) (q (q (w 0x754185835902ce 0x1f541e689330f2a 0xc444a587dc81df 0x24ee40b83cd06ae) (w 0x20e24a2c1350bbd 0x1864346860d127a 0x9ec2f3832900de 0x96c2cc894705a6)) (q (w 0x3bc3c088171276 0x1e5439586b70dea 0x138c27b40ef9266 0x7bc3eb856b0346) (w 0x14c40c1850d0b7a 0x10ec2ee829b06a6 0x1ac026827b05a6 0xc340b387810fba))))) (q (q (q (q (w 0xbdc1858311061e 0x1f6c139835706ba 0x1cb435c87d501de 0x24cc3ca80ed0dee) (w 0x155c03540ed879a 0x10ec26440ef8aaa 0xf36024811086a7 0xf52168c2d11045)) (q (w 0xfdc2cb460d8092 0xc8c40b85e68c33 0x7b440bc7db01da 0x16e420c85c083db) (w 0x24ce0b0835e9073 0x3b419189390bcd 0x130c0b384849273 0x105c280493b8992))) (q (q (w 0x9cc419850d0b7e 0x20c0f68939102e 0x1bdc396832f0662 0x10ac1e740ed81da) (w 0x205e024810e83db 0xfaa419c02b1151 0xa40ce43eb8806 0x67e014819e833b)) (q (w 0xe3a1cac02b0729 0xac1c9438f8056 0x73e01d81ce8727 0x7420e9c03b03a5) (w 0xa40d041d18076 0x9e604982788343 0x732078c03901e1 0xe407541cd8076)))) (q (q (q (w 0x20be01e882e81d7 0x1320b5c09102d5 0xdc025404d806e 0x5a604881688097) (w 0x9da13ac09304e9 0x9c06a42778126 0x34e01380d281ab 0x1102068c02701a1)) (q (w 0x25421f4441812a 0x110e04a8442887f 0xe42027c037009d 0xf41d543918056) (w 0xeb601e83ac8757 0x193a450c02b1141 0x7c060464f844a 0x11e00e80468183))) (q (q (w 0x10a214c08d0851 0x740224043803a 0x109e0468426808b 0xe821c2c0230709) (w 0xcc0db43a1806a 0x6ce01981b2836f 0x3820dac0330369 0x840c940e18062)) (q (w 0x98604582608327 0x562061c01f0185 0x22c13241598112 0x98e045826284cb) (w 0x24a22b6c56d1129 0xcc40248a9807a 0x20ae018882a900b 0x122ffc5ff0009)))))) (q (q (q (q (q (w 0x180c00246018c02 0x180e308805c800b 0x172307c60f00b9 0x1874037405d8c2a) (w 0x1be30f806e8c23 0x191230ac68b0c51 0x1a3431d461d8d16 0x18a634686468c3f)) (q (w 0x19ea31dc68d0cd9 0x1a2431246458d1a 0x18f6344863c8c4b 0x180a2ffc6890bfd) (w 0x1a1430846038d0a 0x180634086008c23 0x12037c68100dd 0x197402e40058cba))) (q (q (w 0xe601c801880bb 0x6203dc07b0031 0xb400c46478d22 0xde01b8018805b) (w 0x6201dc03b0031 0x1dc00c403d807a 0x1e603c801880ef 0x6232ec6d50031)) (q (w 0x1bec00c466d8dae 0x1a0637580188cf7 0x62342c6df0031 0x1b6c00c46898e06) (w 0x1a3637180188d17 0x62348c6f30031 0x1bfc00c46d58e0e 0x1b6e38780188daf)))) (q (q (q (w 0x6236fc6e70031 0x1bdc00c46e38dde 0x6638580188dcf 0x20a006c00d0105) (w 0x44041400f801e 0x20e34a80828023 0x10a023c02f008d 0xbc0224043805e)) (q (w 0x11e0438046808b 0x112021c0870085 0x940264045810e 0x12e012804a809b) (w 0x193a027c025009d 0x6c323464f8052 0xb6349802c8c8f 0x197201bc025006d))) (q (q (w 0x1a74336465d8d36 0x20e34e80828cdb 0x1a0233dc6bd0cf5 0x1a9434246818d62) (w 0x1a2636286888d0b 0x1a32345c6a10d15 0x1ad4348468d8d52 0x1a5636486d48d23)) (q (w 0x1b6a34ec6c10dad 0x1ab436f46bd8da2 0x1b5635986e28da3 0x6236bc6b90dcd) (w 0x63441d40198d9a 0xaac116819c8db7 0x1b8e06386df855a 0xafa373c18f107d))))) (q (q (q (q (w 0x6ac2e484f908ea 0xec2844475899e 0x19c09046eb807a 0x1b8e00986e28ddf) (w 0x1bce3aa80dd0f2d 0x13a37bc6e70ef1 0xe241e7404f811e 0xa401382ac8df7)) (q (w 0x150c29c87f68dff 0x1c1e26884e88e07 0x2464385c53909d1 0x24a619287908e1f) (w 0x1402456c4d71159 0x71c28449398a16 0xb8402081e2838f 0x252629c879c928f))) (q (q (w 0x252e16c82d70e8d 0x252c3b182e10e95 0x33c18b82aa9297 0x253e14182ba929b) (w 0x254e3b082d30ec5 0x254c16b82dd0ef1 0x1d9c16e877c92a7 0x255e26785c892ab)) (q (w 0x11624acc4cf0fad 0x172c3f1495b8706 0xe84002866892bb 0xc9c3154005806a) (w 0x34007867a92bf 0xb224b0c7310022 0x172c3df496381ae 0x259e26885c892cb)))) (q (q (q (w 0xbec4b4c3271035 0x97612e859a92d7 0xaf220bc417087d 0x6ac456496d864a) (w 0x7840b681b692df 0x62c14d497183c6 0x694401497385f2 0x17434149758352)) (q (w 0x11242fb49778aa2 0x11542764979888e 0x25ee14f84558b86 0xb744b9c27d12e5) (w 0x25fe2b7880a92fb 0x179a4c0c57f0a01 0x136c40149838af2 0x261e46687d8930b))) (q (q (w 0x13c2433c24110cd 0x63c4894989831e 0x1fe24c6c2f71317 0x1041dd498f8ba2) (w 0x264e02081e09323 0x2656008800d0075 0x9f417d80bf0539 0x1efc2b787c0932f)) (q (w 0x266e1c084f09333 0xde6223837908b1 0x267622480b708b5 0x267e11d824503b9) (w 0x223e1c0888f08b1 0x2686043808b03c5 0x8124d1c38108b9 0x11242fd49a582fe)))))))) (q (q (q (q (q (q (q (w 0x15bc3f549a7888e 0x17343f749a98fda 0x135441b49ab8fbe 0x13b414485fc906f) (w 0x17ea2fec8370b92 0x20f21bcc60b06f2 0xe041db49ad899e 0xe041cb83b4935f)) (q (w 0x1e242b7878a9363 0x26d626887889367 0xde648b83791001 0x8024dbc0b7022d) (w 0xb744c5451f8a3e 0x1dbc4ddc2fd1373 0x61440949bd9356 0x7402b80f8830b))) (q (q (w 0x9c42e0401d803e 0x207640e86aa80af 0x19f24dfc00f0d09 0x7824e0c4910c06) (w 0x28408b49c38472 0x44007868c8143 0x17724e2c719001a 0x272617f89c78a9e)) (q (w 0x1b6a4b6c28312d9 0xc9c40049cb8a9e 0x9762ba825c939b 0xbfc2ee821505d9) (w 0x273e4de8784842b 0x22c613e82fb1161 0x20624e8c3b90e4d 0x17944e6859707fe)))) (q (q (q (w 0x24de17d893693a7 0x116426d837d0741 0x199c22284790b92 0xde447e88190006) (w 0xc9c19289cd12be 0x274c1fb881886f3 0x2dc433495f939a 0x9f414e82ef05da)) (q (w 0x134c1ff881290cf 0x9f449b49d389aa 0x27562e687de926f 0x275e3c885eb0f3d) (w 0x77a4ecc5cd0ed9 0x276e0178033031e 0x14de21285370b2d 0xe3a4eec3251045))) (q (q (w 0x263a4efc36d077a 0x25cc40c498f8ade 0xe824f0c2db1162 0xbf4448436986d2) (w 0x97c2a5859893c7 0x279e24588f493cb 0x16724f4c2db0d0d 0x2c423649eb84c2)) (q (w 0xdbc201838e93db 0x136c0d284f693df 0x8ec12281e093e3 0x27d62a585dc93e7) (w 0x97c2ce49f785fe 0xc042ef425f8a96 0x13ac059883693f3 0x25a40c78545053e))))) (q (q (q (q (w 0x1d0c386827d139a 0xb74458897d0d9e 0x257c4ce837893f7 0xd521bcc27d132e) (w 0x27f62cd82f704b6 0x125426284231316 0x1c343f383790fba 0x25f416e86cf0e86)) (q (w 0x12040b385e50646 0x1f9a4fdc9fb0ebe 0x179c2b787f90ba2 0x17343dc49fb93f6) (w 0x28061fe899093ff 0x17944b484250b2e 0x11de23b80fa9407 0x18e44f08159084a))) (q (q (w 0x179c2ba86111002 0x22c402089731406 0x280e31c815893c3 0x1b3c3a1870d13c1) (w 0x27f414e49e185ba 0x44426280b10846 0xde43ee847d092a 0x1c3413e83230bca)) (q (w 0x1d7c0b386cf0e86 0x263c2f343798fce 0x25cc3fd87e706f2 0xde63e889e105ba) (w 0x26224c7c5cd0fc9 0x182a4f0c3830a8a 0x25cc4cb829f102a 0x135c2e4481584fa)))) (q (q (q (w 0x77c11b826292e7 0x263c3fd41e383c6 0x263e1fa8968846f 0x179a4fec6070089) (w 0xc423c4a058ade 0x12a42344a07806a 0x1f62505c47b1413 0x2c450585cb11fe)) (q (w 0xb7413e818f053e 0x24404a84ca9417 0x77c0198814941b 0x172402284d309aa) (w 0x206405e84550c12 0x63c4f089a1053e 0xebc4e78a0b132e 0xb744be827d108e))) (q (q (w 0x11611b89cf13f6 0x11440ac9ff0f85 0x27ee2e687c6808b 0xd62505c5cd12b9) (w 0x63c4d04a0f82ce 0x1be44b5898a9343 0xe0445b496b85ba 0x14dc2e6896a9423)) (q (w 0x27ec505856f0bce 0x25f413e88471342 0x15d42f3453785ba 0x166a4fdc32712d7) (w 0xde2505c08d0116 0x13c4e782370a6e 0x1dda022c815008a 0x19cc213437993b2)))))) (q (q (q (q (q (w 0x11602283788a6f 0x268a4ecc18f11fd 0x4c40ac4a13817a 0x285e24a8468942b) (w 0x1daa4d7c041135d 0x59c2634a19888a 0xbb428e85e69437 0x28764dd80448a3b)) (q (w 0x1dd250fc675084d 0x150c3ba4a2193c6 0xe861d084789447 0x28960b782110401) (w 0x1160228a1d1441 0x288625484950fcd 0x6de0db826303b9 0x283a513c2710b79))) (q (q (w 0x28a63e1875f0bde 0xa7c0588a170fcd 0xa7c0588a0904fa 0x28ae16e827d031e) (w 0x1f74516c5cd0fa5 0x28ae4e78a2b145f 0x193426a84cf036d 0x11542fe85c90c7e)) (q (w 0x211c14f89db016e 0x6de16e827d031e 0xc9c192859505f2 0x4422fec2dd1316) (w 0x10ec266463f82ce 0x263616e898c908f 0x17f602285fd1455 0x28b414f837513d9)))) (q (q (q (w 0xb7413e818f09e2 0x17a4515c5e30a62 0x28c61388926945b 0x126439886b906b6) (w 0xc8c51684a90976 0x12a45154a2d8bd2 0x28ae2f48a2d0f6e 0x261e2988553130d)) (q (w 0x16544be81b71455 0xeda515c327064a 0x25c24c7c3b9131e 0x1bc424865104c6) (w 0x1044c7839d11fa 0xc9c192847b0fa2 0x263e36787430e1a 0x22c44c781b70fb9))) (q (q (w 0x28ac51482dd12fa 0xc9c19283230b2a 0x21c1dd8726836f 0x26340db48b1811a) (w 0x6de02289cf0bfa 0x11be013802b08dd 0x6da2fec5ef0985 0x15fc281498d9376)) (q (w 0x27a613e89e8931f 0x28a600780110071 0x17bc21e8a210985 0x130c51885bc9457) (w 0x63c4c385e70ad6 0x283451587dd0d72 0x236a4c3c43d0bde 0xb6c13e8987017a))))) (q (q (q (q (w 0xaf412182be930f 0x28b612188749457 0x19cc27483f5084d 0x150c5058597122e) (w 0xd42f38a2d099e 0x206a516c571073a 0x28b427a4a31806a 0x1722516c4cf0ae2)) (q (w 0x271a519c4d504fe 0x62440849c78606 0x3c006869c9023 0xfbc1c24a358e6a) (w 0x13ac2e2829a946f 0x8f40b981fe9473 0x28ee1b683ac847b 0x159a51ec39f1005))) (q (q (w 0xaaa51fc06700ca 0x6444664a41819a 0x29162e6867a9487 0x204a523c5430031) (w 0x2fc524c38306f6 0x293651686889497 0x293e26984d51025 0x62528c5c308b9)) (q (w 0x13542fb4a53949a 0x293c41e4a5589a6 0x1a6c349801b13c2 0x161c0e649e1831e) (w 0x7e2527c5010a0e 0x63c2754a5784e6 0x940148a5694b3 0x29760b3835c94b7)))) (q (q (q (w 0x116252fc18f1199 0xa7a270c5c909c2 0x26240c78a6188ae 0x299627085da94c7) (w 0x21f2533c49f08d9 0x179c34483291462 0x6c003856b0afe 0x29a634d800b0012)) (q (w 0x29ae19482470bcd 0x29b60df83330599 0x962537c2fd0bb9 0x28c423c4a7184ce) (w 0x6c22280dd1456 0x4cc46a4a738d36 0xfdc46b4a75826e 0x12040844a7787ea))) (q (q (w 0x29e6013802502ce 0x2400384990cf5 0xb7c3434a7b8016 0x29fe37f86a894fb) (w 0x9c0148319055d 0x180c32b83069503 0x941a181069507 0xd8c1ed4a85804e)) (q (w 0x9c012863e950f 0xffc43389c09513 0x23d410a85e7126e 0x1a6c349801b0bba) (w 0x219e17e83250506 0x219a545c46f0dad 0x12342ed486785a6 0x1ab44338a7e951b))))))) (q (q (q (q (q (q (w 0x2c52248678d62 0x219c35e8009000e 0x219e00380090016 0x195a547c4e50b91) (w 0x299a184c3090c06 0x1af232bc02b004e 0x240038a678b9e 0x80a548c8670016)) (q (w 0x6bc0bc82bb047e 0xa6427683770bee 0x9ec349801b013e 0x20020bcc4cf0c3a) (w 0x17dc05181af9456 0x1a6c349801b0736 0xa7c0c484e7076a 0x1a2426785c902f2))) (q (q (w 0x16f42dc84230a1a 0x182c40c869514d2 0xc14298854d0a72 0x1c2ef85db138e) (w 0x1a6c00580090036 0x62051c2d304f6 0x2c004800711e2 0x95427f81d282f3)) (q (w 0x10f40f9893507a2 0x17bc05186910a22 0xa40bc82730d82 0x940058009000e) (w 0x219c17286ad0056 0x144452d40a39522 0x123c1818a7282f3 0x1a2c35c8687091a)))) (q (q (q (w 0x24003848108f6 0x80e169827b0016 0x1c22284670dad 0xac013800b0012) (w 0x37453c86a094d3 0xe5c534847901ae 0x29a6015802507a6 0x80c534850f1499)) (q (w 0x1c0bc80190d82 0x5e6245800b0012 0x165c19484251035 0x1a6c349801b0bce) (w 0xdfc1fb83b48407 0x192c1fb89ea949b 0x91c40089171032 0x6c2a189c70406))) (q (q (w 0xb4c49f869b0d26 0xc0c4fa420384f6 0x6244bc845c93eb 0x2f414f83810c16) (w 0x1a6c349801b091a 0x24fc4e38a8b14d3 0x240038a890d16 0x122c169827b0016)) (q (w 0x13d2539c1790d6a 0x1a24267839d0bca 0x68c13981f30a1a 0x80c15f82bd0d9a) (w 0xa423e868b01ba 0x940058009000e 0x1ad416981d504f6 0x35c0d741f382f2))))) (q (q (q (q (w 0x29a43508167020e 0x1ae4246848f1032 0x9400d89c703e6 0x9ec34d8693004e) (w 0x29cc16981790d6a 0x28e0518a910d5a 0x17dc06c80b3014d 0x6c2e48a3309a6)) (q (w 0x1b020bcc27b0d26 0x174c34a40a38146 0x1c2ec8a5909a2 0x9ec14d800b0012) (w 0x119a0d7c2d3031e 0x1b5c23e867b092a 0x9c0058009000e 0x1382015c6a10056))) (q (q (w 0xa7c360802b08aa 0x6bc169827b0bb6 0xfec2ed402b831e 0x7ce2a68989035f) (w 0xe144a3861b04c5 0x2964276854306ca 0x2cc08a81790b86 0x18b4320802b017a)) (q (w 0x2064305860f0c9a 0xa7c14d830503e6 0xb9434d801b138e 0x299c0c782d304f6) (w 0x1a140058009000e 0x2c00480070146 0x20d2015c8670d5a 0xc2c15740a38ade)))) (q (q (q (w 0xa401586a9022b 0x1a02015c867004e 0x55c26341798b9e 0xdec2ff420381ee) (w 0x13c44e984ec857b 0x1a6c349801b11ae 0x6160c5818486cb 0x1322015c02b0d65)) (q (w 0x29442fc418b82ae 0x11242e444558702 0x23ec23c461b850e 0x120c222839d02ce) (w 0x1ad40138025090a 0xb7453f46418d72 0x73e12981ce8d5b 0x2a2213cc24d04f1))) (q (q (w 0x120432048678902 0x6c435e46419512 0x6c63548a81054e 0xa4320868b05be) (w 0x9c0058009000e 0xab435448fb889e 0x23ee47d86b293a7 0xe5c528c44508f1)) (q (w 0xac165850901ae 0x1a8454282a694cf 0x1a1416e82e10d52 0x15ac53382c50386) (w 0x1c01483230bce 0xac013800b0012 0xb740d84a678d66 0x1acc533892b0d0a)))))) (q (q (q (q (q (w 0x1c01488fb0d8a 0xac013800b0012 0x1a942868a5a8363 0x274a356c6b30d5a) (w 0x1b54320868b05be 0x6c436686ad0d12 0x2c00480070052 0x6c6360844f004e)) (q (w 0x1a84360847d1511 0x1b5c37f868d05be 0x1c00580090362 0x181c02141b18d66) (w 0x1ab621a85b68c0f 0x1a54366c5cb0d79 0x2dc05f89e091f7 0x63c41e85c308ba))) (q (q (w 0x151c35e8a810d1a 0x2c00480070a86 0x250435e49e18702 0x26243548a81054e) (w 0x1c014838113c2 0x1acc013800b0012 0x9dc08183548d53 0xb1c05981cb0d42)) (q (w 0xcb443985f708de 0x23c4340860b0916 0x18c00d82fd138e 0x64015869b0d26) (w 0x1c00586ff0d1a 0x1b3409982f70012 0x171426a829b053e 0x13ac1bb837f0d8a)))) (q (q (q (w 0x75435984f11076 0x1a344ec8695031e 0x6c435486d70dfe 0x2c00480070032) (w 0x2c00488fa88df 0x134c27646a1800e 0x150c350437786ee 0x1bfc34689d908de)) (q (w 0x2c00480070032 0x108c12d85ba88df 0xe5c0d183b503ba 0x1a542bf89810a06) (w 0x212c29884d10d8a 0x24003898909da 0x11e21dac18f0016 0x182c1cb85f70132))) (q (q (w 0x1b1434a81331302 0x133c268829b053e 0x1c2e185c509aa 0x1a4c00580090036) (w 0x96c45440998d36 0x260428181a303ba 0x1ab2349c00b0afe 0x20c4e785810bde)) (q (w 0xcb419983350d62 0xec40ef46a18056 0xb1c0d183b190f2 0xac34986890d42) (w 0x2c00486b503aa 0x15dc2f346a1800e 0x68c16383230d53 0x26f21d8c02b0762))))) (q (q (q (q (w 0x1ac404185850d5a 0xac1968333066a 0xd740a680828d9b 0x72c0ee825b1072) (w 0x1b3416482c70346 0x1af42f583b10d8a 0x14c435086c90a72 0xac0058009000e)) (q (w 0x63c14681d50d6a 0x1a4c2a986bc8763 0x134404c8695138e 0xec441d84eb0d8a) (w 0x63c1bb83b506fe 0x1acc0058009000e 0x274c35a846f0362 0x6204cc0270052))) (q (q (w 0x296c0d1868910ea 0x1a941d8c1f50386 0x2400380290132 0x1acc01580250016) (w 0x236c2e2883c8133 0x279c35e43b5831e 0x1c33d8657122a 0x1a34358800b0012)) (q (w 0x24003800b0dfe 0x11bc2ea867a88df 0x11be0058009000e 0xd641aa85b30be1) (w 0x1a2c05e89d28caf 0x111422e80270052 0xe040058009000e 0x1a4e23786b90d6a)))) (q (q (q (w 0x153c342818f06c9 0xc842ee832d1256 0xac031806105ee 0x2dc46b81350d66) (w 0x24003800b0d1a 0x175c1c0844508ba 0x283c2f7851880c3 0x18e015832d1256)) (q (w 0x20fc53784e30b91 0x18403186b104fa 0x6c437f868d088a 0x1c00586b30d6a) (w 0x291435e40618012 0x1904362806100c7 0x1c04c86b30d26 0x11bc35c800b0012))) (q (q (w 0x219c36040618d82 0xc8603086b30133 0x20c2188a7b0985 0x20e2f6802b0666) (w 0x1ae405e8a7b0405 0x20c16480d71412 0x1840d8802b004e 0x243458a810d1a)) (q (w 0x1acc2f6800b000e 0x9f4547829e8107 0x2f4439845d0d62 0x11ec35c80eb088a) (w 0x1840d8802b0106 0x1a2c3598a810d1a 0x20e00580070012 0x7a4358898b0d09))))))))) (q (q (q (q (q (q (q (q (w 0xd641ae82f70622 0x20c19a815f058e 0x2c540868d0056 0x6c41908009000e) (w 0x20e36086b30bda 0x2400380290761 0x9601580250016 0xa7c23d80bd0d71)) (q (w 0x273c0c781b7130e 0x9f40128685143a 0xc8434585cf0d62 0x1af4540868d0106) (w 0x6c40058009000e 0x29fa041c0610d66 0x6de04181b10dce 0x45601380290229))) (q (q (w 0x17bc075815f06b9 0x63c0ee86c104b6 0xb1c0d181150d1a 0x6dc340832d10e6) (w 0xac0058009000e 0x1acc04c86b30362 0x24003868500c2 0x298c1c2402b8016)) (q (w 0x1742e284d30cc6 0x271c0f98a591312 0xbdc09b82a70d1a 0x6c01488f10bba) (w 0xebc0d8869b004e 0x64041854300c2 0x2400386850056 0x28b400c401b8016)))) (q (q (q (w 0x14442878a52804f 0x24003801b004a 0x20c03086b30016 0xc1405c82a2800f) (w 0x2e2b8859a8013 0x132200dc50d10e1 0x10a44c840258b42 0xae05e83b48053)) (q (w 0x1860c4827f053d 0x204a041c32d1255 0x142204cc18d030e 0x62c07b41158ad6) (w 0x62e2bd84f681ef 0x6c621e850b07a1 0x200a0dbc57f0a09 0x13dc1b081750486))) (q (q (w 0x171404e85e709ea 0xe0c1bd88108407 0x1b441928178854f 0xc8c01d8039059a) (w 0x1c34a856f0bce 0xa6a190c0190ac2 0xcfa1b2c2d304f6 0xc642e783570596)) (q (w 0x67415443858bd6 0x1e41c2827304e2 0xc6403b803b0072 0x173c19f4385800e) (w 0xed60ce82ae8763 0xec2237c31906ad 0x1c237807700f2 0x1c01d80390596))))) (q (q (q (q (w 0x178c2e583208763 0x19ea190c3850632 0x19b415482270946 0xec418c8321000e) (w 0xe1611282048643 0xc8619085ed0d39 0x20321d8c13d0241 0x1c035446f800e)) (q (w 0x128e003885080d7 0x228a320c00710d5 0x1c4904663800e 0x3be00380ee8cdb) (w 0x1baa342c007124d 0x1c01e468b800e 0xee003803a807b 0xe203dc00700f5))) (q (q (w 0x1c03b4039800e 0x1e6003807880ef 0x28a2346c0071329 0x15ac34b4007800e) (w 0x1a4e192880b0576 0x1a5e011802109e1 0x1a6e21e85ef0999 0x1a862f582730b81)) (q (w 0x140a352c54d1189 0x11ec26146b18382 0x4e409046b3887a 0x1ad624485d50296) (w 0x1ae6208814900d5 0x177c2a483010c15 0x8e44b546c18bb6 0xb2c0e782c88d8b)))) (q (q (q (w 0x1e3c4b787ae8d93 0x1b5e29985208d9b 0xaa2375c2730b71 0xd542e9824910b6) (w 0xaac09d813f05ea 0x158a124c32d00ca 0x6ca2b1c0930122 0x1d0237fc06f0c86)) (q (w 0x17b42f78745145a 0xf5451d83d69007 0x200e4018724901b 0x204627685c5053d) (w 0x283241fc0cd08d1 0x1cd2401c7351006 0x241c04a8091098a 0x2a407848039006))) (q (q (w 0xa8a428c111021e 0x13aa42dc305128a 0x2f444348678a72 0x1cc2343c2df0d0e) (w 0x24426444998932 0x233c24c886b812a 0x126447887448933 0x1b142cd4887920a)) (q (w 0x206433b8801084e 0x1b4c042869900ba 0x177410c85989147 0x1d1445188a98a96) (w 0x8642ce48c58932 0x152c21385dd119f 0x200448b88190ce6 0x12141d788c50aea)))))) (q (q (q (q (q (w 0x1a642f787411006 0x123c22786d3010a 0x12643a28887091a 0x15d419485e6910f) (w 0x23ee213859c918b 0x228a443c8870e49 0x15241108a750ae2 0x230c2ed85df0e72)) (q (w 0x25404884c90916 0x221c5068485075e 0x228e24c8745089e 0x23cc2b582030b91) (w 0x14c439c85c10b7a 0x116c22c85db1186 0x25404980850d32 0x240a049c48b0da6))) (q (q (w 0x24c3a242038646 0x228c3a084450932 0x113c4438a0d090a 0x221c04a80910992) (w 0x12341be84588127 0x221e24785de86fb 0x176c24c854d0e89 0x228e24c8745091a)) (q (w 0x24c401848111b9 0x23762f7893a9187 0x200c240844f012a 0x266a04ac7250126) (w 0x20642a585dd043a 0x21434c88c51002 0xcb42b1454b8da6 0x27dc38c87210ac7)))) (q (q (q (w 0x27ec400471993ea 0x1a6404288190da6 0x41c04b80d491e7 0x23c02f80d701c2) (w 0x78202fc0f30122 0x1ce4495871505ba 0x17c23c839d0766 0x1b142f3859b0486)) (q (w 0x158c4e289170aea 0x18544798721065a 0x152c38e87190c16 0x122c24780950e82) (w 0x1c434c80751186 0x113c369808500e6 0x1c9424087291146 0x24c40184990e8a))) (q (q (w 0x1254398405f888a 0x17e435805f0e5a 0x2242047c0130241 0x245c360895f026e) (w 0x21434c832713ee 0x12643a287410da6 0x1c944b085ef1222 0x1c4039807500be)) (q (w 0x21439e85e6810b 0x1cc038807512c2 0x17c39285ef0e82 0x7dc0bd819e80bf) (w 0x151c305407183f2 0x1d60bd819c80e7 0x13ac17b81830551 0x21629c84d11176))))) (q (q (q (q (w 0xb4202fc05f0e69 0x133c274409184f6 0x25610e881a8127 0x15ec2f382431261) (w 0x13540b684ea812f 0xb4613d82be81c3 0xece23f80cd0799 0x117c24cc0b10561)) (q (w 0x158e0be819c8a97 0x253a30ac0cd0559 0x3c3464699864a 0x1b4e02f886c8d1b) (w 0x34008800f0d15 0x1c6644b871580be 0x3c00680110da9 0x4434446d580be))) (q (q (w 0x1a2602f800f001a 0x26920bec17d0709 0xd8c51b4385849e 0x1c7601a880086c7) (w 0x232a390c08d1001 0xd9c002472589ae 0x1b5e26886d6800b 0x112394c03312e9)) (q (w 0xd451e4045851a 0xa9e01082a68e5b 0x263204cc0210131 0x19c25a473183aa) (w 0x2042c744b18962 0x14f452144b58b1a 0x163e28d870e8b1b 0x1cc2387c1d51439)))) (q (q (q (w 0xa0c3494731851a 0x1a3602f868c8d27 0x7e239ac04903ed 0x55441747398092) (w 0xf5420383928e7b 0x1d161d6874187a6 0x3c008800d0d79 0x6fc16346bd80be)) (q (w 0x105420084409007 0x21b620484b890d7 0x1e02f800d000d 0x1ec244bc0ad0241) (w 0x1bdc3b148a38a86 0x230e0c787648def 0x232e3bd82830ef1 0xb1a385c4d10e15))) (q (q (w 0x29c40d048f38396 0x72c28141a182f6 0x241e0de81f4920b 0x1da488ca2d0f15) (w 0xa0c161491581c6 0x108c2cb42c3864a 0x1a1425185e29243 0x16e42db82710876)) (q (w 0xa0c2e4492780be 0x9c41af4945888a 0x257e28885c0929f 0x1baa4b5c1670995) (w 0xb643bc49758bde 0x1cd62888734930f 0x5a24c6c5770f11 0x133c2fc4995827e))))))) (q (q (q (q (q (q (w 0x225e0a88896934b 0x8124dec01501d5 0x12ac03549d384a2 0x67a4f0c05f094e) (w 0x54009839300d2 0x141c39e850293cf 0x26fa39ec05f0596 0x924dfc05f0022)) (q (w 0x32415540258b3e 0x8b40a4831e8b3f 0x2836116819e9413 0x1aa433c4d110cd) (w 0x128602f84a1093a 0x64441d82210535 0x111c2248804941f 0x28a61108a82943b))) (q (q (w 0x1aa237c05f08dd 0x17c417406b80be 0x13602f804c905f 0x128a025c05f0095) (w 0x17c32044a380be 0x198e02f86628c83 0x1a12077c05f01dd 0x17c008468580be)) (q (w 0x3602f800c8023 0x1ae2007c05f001d 0x15f42f3405f80be 0xc3c186806a8afb) (w 0xc3e2d884c6861b 0x1e4235cc1bb0075 0x1aa51bc74f05b2 0xc540354a3b8196)))) (q (q (q (w 0x16ac1194a3d862e 0x14343504a438b66 0x29162bc89168d43 0x16ea529c24b04ed) (w 0x27842344a5b84d2 0x89c13b4a6388fa 0x140c0e5871884ef 0xb8402081de94cf)) (q (w 0xb8402080f894d3 0x34c032819c94e3 0x10a41dd466d8cda 0x1084203837294e7) (w 0x18f43074a7987be 0x162c2c4800694f7 0x2a0600382ca94ff 0x2a1619a86d30666))) (q (q (w 0x24aa104c26d0411 0x70c2868a898e7a 0x2a3e07382cc9517 0x1192548c26703dd) (w 0xf42549c46d0202 0x66c1584a959066 0x2a6614585c8952f 0x241a44dc43d1135)) (q (w 0x28f42cf4907832e 0x10041b94a9b80d6 0x2a7e1c383d1153b 0x2a862c08583000d) (w 0x2a8e23680b10539 0x2a96139850d03ed 0x13aa553c33306b9 0x17bc4234aa98a86))))) (q (q (q (q (w 0x2aae2f7896a908f 0x1312556c2211035 0x10f42f78a17132a 0x265624a86b308f6) (w 0x1e22557c3f71381 0x1faa558c78b116e 0x13442764ab3916e 0x2ade38184f0956b)) (q (w 0x1fa255cc8ff0ff1 0x17d42de4abb945a 0x2464276427584ea 0x2afe2c787be957b) (w 0x2afc3fc86a90fe9 0x2b0e29c8a589583 0x163c3c4818f0ee5 0x2b1e48c8ac589da))) (q (q (w 0x19c564c1210911 0x4c00b83931597 0x2b362ea807f1066 0x1f6a567ca3d0551) (w 0xd2c2624ad1888a 0x22dc3fc4ad38986 0x2b5e13e888895ab 0x13b256acad50ff5)) (q (w 0x100c5644ad98306 0x5c009838f00ce 0x1eba56dc07f0baa 0x2b764e787ad0d52) (w 0x8260c0820903dd 0x122256fc13b0241 0x1aa570c8d1083a 0x2b8e56780cf0332)))) (q (q (q (w 0x144456e85ef0d65 0x65451d80ea95cb 0x4c0dd82cb0412 0x8265728514832b) (w 0x822572ca2d0f61 0x2b842348ae3032a 0x1fc009846915be 0xcfc19e83230102)) (q (w 0xe342e8807f0102 0x2b6c1e383c9077a 0x12220cac5d5159a 0x17bc2de420982a6) (w 0x19c0098ac8959b 0x5c1c988330412 0x1fb42b887e88413 0x14cc3fd4ac98bce))) (q (q (w 0x82256dc7030ff2 0x2b2c1c742098baa 0xfac03e80170026 0x2b7c2344acb832a) (w 0x4c0ca83eb0912 0x82403e8acb078e 0x17441f542098ba2 0x3a565c1530912)) (q (w 0x17540ca8acb0412 0xef41b68390832b 0x19c034831e8413 0x17d435a84c4863f) (w 0x541e383c50b7a 0x17344198393072a 0x122444b82ca95c3 0x20cc1998ae100ce)))))) (q (q (q (q (q (w 0x2b861298257049a 0x28f41a284070b79 0xaa2573c24d04ae 0x2b9c48c8ae995b2) (w 0xdd45744aeb86ea 0x94c12b85091232 0xe52573cae70412 0xce2574c3c5080e)) (q (w 0x1bba570cae115ce 0x2b9e1c88395002a 0x1222576cac70f85 0x20cc576851115ce) (w 0x2b72577c3750b9a 0x12245738add8a22 0x2b845778acd1066 0x93403e8ae90646))) (q (q (w 0x82412982570a12 0x2af40c181ee95c3 0x2b8428985150792 0x95c284824d06ea) (w 0x1772570c20904a6 0x22d43fd4aef8e06 0x2aec3f648b58ff2 0x2b7c0884abb8fde)) (q (w 0x2b7a578c0ad01d6 0x17ac2de4adf8156 0x2b762858adc95e7 0x2b7257ac8330911) (w 0x10842d184c30dbe 0x142c28881cf1502 0xe4a0e7c33f0646 0x1bbe008800d0dde)))) (q (q (q (w 0xb2c05686b515e1 0x2b7c0e784b509fa 0x1bbc2108153067e 0x54c57383c70792) (w 0x824419819515ea 0x620e7cae115d2 0x17540e744b5801a 0xf14203843e839f)) (q (w 0x1ebc45b87b08ddf 0x1f0c3818a6e9503 0x1fd2558cab11502 0x2b02570c7f90aee) (w 0x2041d58ac18a12 0x2bc41b68ac095e3 0x94c12b832306ea 0x1f456f8469078e))) (q (q (w 0x14e452f4ac1839e 0x1ecc3b2877b14bf 0x1f32578c9cf0f5e 0xfc3f48577108a) (w 0x179c55e818303de 0xd141558af10a1a 0xc8c1ba86ef0b7a 0x215c28b4845878e)) (q (w 0xdb40908509027a 0x101c260838f002a 0x2b044228acd0bde 0x93412982570102) (w 0x1f456f8469078e 0x2b4075413d839e 0x21161b683aa8983 0x2b0615582f715dd))))) (q (q (q (q (w 0xf1c28988450a11 0xfac2448adf08d2 0x94c1f58489027a 0x73c040807d04ae) (w 0x2b2e03f8aca827b 0xcf257ac3bd1089 0x2ad257bcacb027a 0x2be63d7877b1186)) (q (w 0x122456f86df139e 0xdd4285850d13de 0x31c56e4afb9596 0xfac1b789ef00f6) (w 0x1e2257ecadf0912 0x15dc3d787f915ae 0x44c2f382ad0fd2 0x2af44f781830912))) (q (q (w 0x2bec57e8469078e 0x654565832306ea 0x4f419f4ad7839e 0x169421a8714827b) (w 0x342c28acc8b4b 0x169426486b5068e 0x10d434645a58bde 0x15ac0c185bd03de)) (q (w 0x145c13985e7157a 0x285c23e804d0b4a 0x1acc4f7848915be 0x17bc565832306ea) (w 0x73c57b8ad70666 0x2b5e56f84688b4b 0x4f24c6c98d0f0d 0x12222d2cacb0b4a)))) (q (q (q (w 0x1b8c4e74ad795ae 0xdbc4f7807b0a1e 0x240c2844afb87d6 0x1c056807b06da) (w 0xf1c28c81c310b2 0x1eac57d848915ae 0x2b241998acb0646 0x10545694afb8646)) (q (w 0x10565658ad707d6 0x122426088590a25 0xf1c23e851913de 0x10565658afb082a) (w 0x4f2260c8c30ef5 0x65457b85a5082a 0x4f62e681cf1596 0x6562fa85bd0a25))) (q (q (w 0x1ef209ec5d50279 0x1a7a0e7c7bf0d52 0x28f4157401d803a 0x1ddc387878c882b) (w 0x1b343b245a58f66 0x25bc3bb46cd8f5a 0x2b2e3fc87a10fea 0x9f417e851d14dd)) (q (w 0x8ca28ec6a90f5a 0x174409e4ad3868a 0x22d62ed88b4827b 0x126c03588e10465) (w 0x122c55e85f50306 0x17bc5758adc95ef 0x2ba419185bd15ee 0x934128839506ea)))))))) (q (q (q (q (q (q (q (w 0x95c10482530a12 0x13a256ec13d081a 0x24641ba8add15b6 0x95c10482530a12) (w 0x2bae46b87dc95bb 0x4f41ba848b15ba 0x2bde48c84e895bb 0x1f6257dc5390f7d)) (q (w 0x252429c87af128a 0x246457b8afb066a 0x142c48184210022 0x2b6c2ed4afd8646) (w 0x122c5758afd15ff 0x2ba4450839515ba 0x4f420688330412 0x9c4579420986ea))) (q (q (w 0x8262e6820895bb 0x246245acadb1169 0x20419f4af38a12 0x16f457988b495fb) (w 0x94c12b83330bea 0x2b645214b01849a 0x2bcc45a8a27068a 0x94c12b8b010672)) (q (w 0x127c245837504a2 0x1bbc20689df0942 0x4f410484950102 0x289c0c18ad284a3) (w 0x6562898195157a 0x8a413782af15e1 0x94e48185bd044e 0x14642c881c30a11)))) (q (q (q (w 0x17d403f82530a26 0x1bbe191833d0672 0x143428483350399 0x240c0ca84210e2a) (w 0x1fba0cac32304e2 0x1bbc0ca87ed11e2 0x2bc20cac20d0916 0x177c3fc46ef8dbe)) (q (w 0x60c11982f70d52 0x1bbc2868abd0fd2 0x8340ca84430b6a 0xc8c4f7838f002e) (w 0x94425084630916 0x8241ba849f092a 0x65609e840d13be 0x83619185f504a5))) (q (q (w 0x2bc4129ca3d0555 0x118c288820d0887 0x103424f84950942 0x8240ca83c5027a) (w 0x2344057868a841b 0x1fc0aa81530b22 0x273c129833d0672 0x83456487ab0a1e)) (q (w 0x125419181950712 0x10344ef820908c6 0x1df209ec251027a 0x174409e419585fa) (w 0x82603f8afc827b 0x5260a38149055d 0x1aa106c4450fb9 0x55400342518936))))) (q (q (q (q (w 0x17d648c88b48673 0x1d6a45ac511071d 0x277e3b987cd1322 0x1fda09ec5d50279) (w 0x1fc2521c7f30aee 0x290e52185710ade 0xfaa55ec8ab0f7d 0x12544504ad380fe)) (q (w 0x2bce0c7878c95b3 0x122457ec8970591 0x2afc3e14b01881a 0x13f40e582749607) (w 0x10342448897059e 0x145c0338069080e 0x72e09e89ef071e 0x142c3e18375157d))) (q (q (w 0x2c020e5c1cb04eb 0x72c45a80670806 0x2ad43df41cb827a 0xdd457882a90306) (w 0x2afe19d87ae8807 0x252455e858f0bb2 0x1f0c580c91909d2 0x44c2018b058a1a)) (q (w 0xe3c206831f0912 0x9d40e5837513de 0x12240338afc8397 0x100e4f7838f04eb) (w 0x9d61c9883304e9 0x20fc35a8ad31329 0x2bb44cac469018e 0x1444262827515a7)))) (q (q (q (w 0x100c1e383c50a16 0x52c56b427586ea 0xcea576c489098a 0x23b237bc6f7032a) (w 0x1fe43bb878d09a2 0xaac4aa8af90dee 0x2bb42308b050def 0x1224203831f0226)) (q (w 0xdd44f7838f0722 0x82c12c48ed95b2 0x52c009800d03a2 0x1a424486b50842) (w 0x16cc56983931066 0x144426284c30b46 0xf1c1de83c50a16 0x2b641ba827511da))) (q (q (w 0x1faa0e5c13d0396 0xb2456581d18b1e 0x142c2888489112e 0xe4c1c8883300ce) (w 0x31c01c420b86ea 0x11a457882c915c6 0x100c1e38511071a 0x252438342598416)) (q (w 0x1c2c3d742758f3a 0x16ce13a86930b47 0x16cc3d986930f41 0x2bc441f85b39296) (w 0xdd456b807f15ea 0x206a349c51713de 0x85418082470062 0xc9419d880b12da)))))) (q (q (q (q (q (w 0x23b613a85a30506 0x121c37186b5020d 0x13c349846115e2 0x21455f469393de) (w 0x1b8e31082f704ea 0x202a476c01d11d9 0x1fd43fc87a10aee 0x14340e88abf8f66)) (q (w 0x122403388970d26 0x82c1ba89ef071e 0x11cc2e441d184b2 0x2b2c13a828312da) (w 0x2bc441f894b0d9a 0xf1c28585111232 0xdd4105825903a2 0xf1c1e284c283a3))) (q (q (w 0x252c45888ec8417 0xc944a5882284b3 0x1ecc3d0875f0506 0xc943d7425984b2) (w 0x240c55f858f04ea 0x9642868273159a 0x101c0898aed08fa 0xe44201848907da)) (q (w 0x17bc10589ef071e 0x72c09e837503a2 0x1bbc0cc841483a3 0x22d4221425995e2) (w 0x1034450846315b2 0x168a0e5c1cb03a2 0x1e820e8c275064a 0x2ad2201c7b3064a)))) (q (q (q (w 0xc943ce44158306 0x161c1358acc8887 0x1a4e19287948b47 0x1a0e5c5cd0395) (w 0xb241638039038a 0x1b3648d88ca838b 0x2082157cadf055d 0xbf417846ef864a)) (q (w 0x130442587ac916b 0x57c34d48cb939e 0x72e2e881ca91db 0x4c28488a70d15) (w 0x145428c83bd0dbe 0x1ad444b810e914f 0x20cc1e483c70912 0x19c45080d30793))) (q (q (w 0xb242d9491b8726 0x246c05480c5157f 0xef428a8375114e 0x273c3d548a78a32) (w 0x225c0b38abe9237 0x82c24484c50be6 0xef41e3851506ea 0x246c4198519078a)) (q (w 0x19c45088a7157f 0x2ac36f48a78726 0xb3c2d983c90026 0x14541ba8489112e) (w 0x19c4198519077a 0x229c27e83931142 0x19c4508abf0a2a 0x2acc3f642cf8726))))) (q (q (q (q (w 0xd4415443c986ea 0x66410584c50be6 0xd461e283c70d16 0x229e576841d07d5) (w 0x33c063806b06a2 0x14541e48ad9142e 0xb3c1c683c5078e 0xf2648d83518a32)) (q (w 0x4c05482c90399 0x594040816701a2 0x82c26283eb0be6 0x14641e283c715da) (w 0x344453850881a3 0xd441e48ad9142e 0xf141de83c70a2a 0x72c09e82cf0a32))) (q (q (w 0xe3c28785f481a3 0x13a20e6c48b081a 0x143c48c8adb06ea 0x6f4284420b8722) (w 0x1f457a80770b22 0x11a456b80ab00fe 0x10543fc42cf8912 0x1e121a8cac1055a)) (q (w 0xd4456d87ef14de 0x82c16784610f56 0xb3e1ba851313de 0x1ef43e18a2d0f81) (w 0xb1c05486b886a3 0x28b43cf43918592 0xe443cd8403077b 0x11a456487ab064a)))) (q (q (q (w 0x82c16783c70a1e 0x8410e89c0859f 0x176c2ee8ab7026e 0xfb456d88b115aa) (w 0xf262278375071e 0x14842f384430f5d 0x2b6c57683d91486 0x143c48c83c5078e)) (q (w 0xf241e384690722 0x3440e6820b059e 0x3460e5813d06ea 0x1d7a08fc11f00ed) (w 0x72e3ee878d115e 0x1af4344800f004d 0xb7c3a54027801a 0x174406841cd85a6))) (q (q (w 0x82e054803881a3 0x71e38a81c70d15 0xb3e22e813508b1 0x3421c8ca7b0325) (w 0xf1426240d18b9a 0x7a41aa43c5878e 0xbbc11f820083d3 0xec166420185e2)) (q (w 0xb5c37743c98072 0x52c26443d98506 0x54424444038912 0x100e2f78402882b) (w 0x1e2a221c0ad0071 0x1662230c7b1008a 0x29bc3c345f38a6a 0x11f441f45f58f5a))))))) (q (q (q (q (q (q (w 0x1ae62bb88928d17 0x1e8a377c0e7000d 0x235c3db4195832a 0x1ec03b80268e2b) (w 0x105407548a780f2 0x27be058845c9237 0x1ae250bc0971035 0x1fd43fc87d109ae)) (q (w 0x29ee1858a408d73 0x1dda559c5d501a1 0x1c1c29c8ab795e6 0x15dc3b94abf956a) (w 0xb5c3b34ac18ee2 0x3741684ac98f22 0x1e040c7876a9597 0x1f0c38587be95a7))) (q (q (w 0x13b40c18ace8e17 0x16d42644ad79232 0x2c0256cc5ef06b6 0x1bda576c6b90592) (w 0x246c576850d0592 0x2b9c56c806514c6 0xdd41d88adf0242 0x44c2e685d50d6a)) (q (w 0x14e43d746f78912 0x9bc2f7835c95e7 0x145c244811d00d6 0xc3e18784c4823b) (w 0x2bb420184070239 0x122408985cd06ea 0x2afc4ef411d882a 0x101c5748a3d08fa)))) (q (q (q (w 0xdd42018ad90846 0xdd43854403861e 0x1bdc08e850d0806 0x17342e885d5027a) (w 0x2acc00a836f0d6a 0xdbc35a830f078e 0xaba08ecab3002a 0x188458142af8762)) (q (w 0x1e22201c3750762 0x1aa436687af1112 0x2bb43f481d10dc6 0x100c20a82c90d72) (w 0x122408986b50a2e 0x2bc2089c3750b9a 0x484032819d055e 0x1b7c40f810e8243))) (q (q (w 0x105457882c90b66 0x44c286804f0242 0x5435a836d06ea 0x5c2e885d50912) (w 0x1c2a089c36f0b9a 0x142c28888cb15ae 0xdd408e8113070e 0x17342e885d5027a)) (q (w 0x7a428441139566 0x179a08ec5190a26 0x2ac2090cad503a2 0x142408e81e7055a) (w 0x246c16481210ad6 0x2b7c573846908fa 0x173428985190762 0xaa4558412186ea))))) (q (q (q (q (w 0x2b542ee82f7023a 0x144c28481e715b6 0x1fc03e85910a32 0x1ad41b683750242) (w 0x17342e885d5002a 0x1ad41e2836f0912 0x2b5208ec01506de 0x2b6c3dd86571282)) (q (w 0x74626887f88243 0x5435a83750241 0xdbc2e6811d0ba2 0x44e559813d0226) (w 0x1dca08ec26b06b5 0x1e22090c7071312 0x1faa090c1210e0e 0x1ae42ed813d8a72))) (q (q (w 0x17442ea80d10712 0x44c24a849f0916 0x79e25f835a81a3 0x2bda0f4cac715d5) (w 0x1b7c0f442af95b6 0x2ba424d8aab01a6 0x1c5400b8015078e 0x10341c983950a22)) (q (w 0x3442e881130916 0x60c0a441e986ea 0x7a425c8af109da 0x174448c85d506ea) (w 0x44c20683950a22 0xdd42e882af01a2 0x23c43fc40d18b9a 0x2baa0a4c7ed116e)))) (q (q (q (w 0xe542858adb0bb6 0x96438541e986ea 0x128424a81490a1a 0x17442ea81e908c6) (w 0x44c206848b06ea 0x98a089c5cd01a2 0x121a0a4c9170c96 0x7a6232846d019a)) (q (w 0x47212cc49508c9 0xcb4166411d865e 0x94624b825084c7 0x16f2157c4a108d9) (w 0xe743e842cd885e 0x1d9416b878e86df 0xec624a868a872b 0xedc1dc83f50851))) (q (q (w 0xf1e0d489c2878b 0xfd616e82e10e91 0xf1630286770789 0x1e52157c0cf055d) (w 0x1e4a201c78105a6 0x185a217c77f05a6 0x13d215cc39d0572 0x39401c449f89b2)) (q (w 0x123c246860a8b67 0x195e49487a28c43 0x1aa35cc0c708d9 0x2a1416446e38876) (w 0x28f454283568def 0x17bc21d85b5086a 0xba422889728e17 0x22ec2918ad30982)))))) (q (q (q (q (q (w 0x14e456288671156 0xba648c85770baa 0x13063b88ac30f0d 0x204a174c91905d2) (w 0x234c13f828110b6 0x153c2a68ac506f6 0x1f6416e8a59031e 0x1c1436387890ee6)) (q (w 0xba648c82e90e76 0x1c5635487310c65 0xd8c32f866b150d 0x2b14455883107f6) (w 0x113c48c83af0aee 0x1aca1b1c9190982 0x17543d744c1892a 0x1e243b982dd0dce))) (q (q (w 0xba628b82e906c6 0x24c40d481ab0e29 0x1fe43bb8ae10f1a 0xba438687430fea) (w 0x52c09c816885d3 0x52e2e682e88273 0x17bc0b4c1671135 0xd8e4ca846485d3)) (q (w 0xbac39483671059 0xcac23885c90516 0x6a4019806f0cb6 0x1c9435485770356) (w 0xcae48c8881115a 0x173419580850e85 0xfec09b8a308657 0x22ec3928097043a)))) (q (q (q (w 0xd9e433858f1156 0x173438986a30eee 0x20c2195c14b0656 0x182c3388a87148a) (w 0x8741fd813700ba 0x219c2c788ab1176 0x163e36187010e6e 0xcac2c785cd0fe9)) (q (w 0xe0c2a684e88657 0x196e53a85de8b1f 0x200440c865f891e 0x1cec3ec858f0dcf) (w 0x25c4e586c70e0a 0x12541b1830e8e2b 0x1dcc38a87eb08f6 0x246428b85cd0ff2))) (q (q (w 0x52e19587f10296 0x342187c2250ac5 0x962068c37511d6 0xc14443432b88f6) (w 0x24c401986e686c7 0x163c04b88810bca 0xcc27c4563899e 0x6bc04946e7806a)) (q (w 0x125c20941af8a9a 0x204e1ff84e88e2b 0x207e0d4857b1261 0x7720a5c5d10295) (w 0x267c2f382390486 0x20b624789f883bb 0x1f72418c00d137d 0x216e3fa87d1134a))))) (q (q (q (w 0x22062f7815f10ad 0x215a443c16706bd 0xa6422f48898bde 0x1f643c4883d0702) (w 0x226e45585df0f9a 0x182433a804314e5 0x123c34388190087 0x1b1c3e687d90702)) (q (w 0x14e42a685d90e76 0x232e4d382ce8d0f 0x1f343ec83810a95 0xbb22a5c8ab11c2) (w 0x18f451281930512 0x158c04b883d0c3a 0x1f343d7860b0c1e 0x176439d86c70fe2))) (q (w 0x158e247858f0a72 0x1c9c3e583670f99 0x158e2b186970bf2 0x1f6439586b706cd) (w 0x152c2b1861d8fae 0x152e146891903aa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,30830375736082308503060484),(3,113261375897751),(4,4611938249145994944537),(5,62129319837744),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1085498367583641769),(14,10201006085),(18,8892407134146174615712),(19,76171182108818195604684958),(20,101553901260615070033190937),(21,3136275286093304504345),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,118478862735219878479069208),(34,131952670105653),(35,145140367032329),(37,11275534473),(38,13423018121),(39,13423149193),(43,77380144848956864553558189),(46,15089778950057228369924),(47,130306960498860),(48,30789882634260),(49,106663500726396),(53,13691617436),(55,222654191763462),(56,8560099994902725992584),(57,117269973957713831009583108),(58,94569275646117),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,1040437629345521833),(66,12147728491),(71,837759151493054619),(72,34088551882777),(73,7248601156),(74,188185323787394028241309188100),(75,843823),(76,188186834760201105790816354310),(80,155033018785815),(81,7584178218),(96,10182836931263069331474),(97,10182981046451145187346),(104,1049465171712974946),(105,954848893111279762),(106,954862087519248530),(112,7248076835),(117,86871620378770),(118,954869236425367636),(119,132507057873052),(120,100066162565266),(123,633893310308972195582128078868),(137,129758010237125),(138,127006881923183),(142,77380144655277889911382176),(143,986394981894971547),(144,1053941280126369860),(156,105563922063512),(158,128657893859437),(164,4132291374184401076230),(165,1085495618737758376),(172,19327623196),(180,9445818456958035304601),(181,1008894837821505688),(188,1139517369225461818),(190,102266259726501),(194,12629004730224578821920678820347691012),(197,56631425884198),(201,10773132750418941878306),(202,864793395117137981),(206,94569275629730),(207,98967590576290),(208,4827691387954879765471482304831651),(215,8389451853),(216,72846304040963891955007624),(217,10846928735012546469922),(218,10847144907794660253730),(219,8892389116999288537254),(226,7600932361161931997330),(227,71939609590682877617750162),(229,9298113875236864622660),(230,100065759141941),(231,128658297061438),(232,138554169589859),(233,1035927981531652258),(237,2859297),(238,30789480030244),(241,91882494613610099357548552),(243,633893310345870262656795377840),(244,8265132254051312369845),(246,65289632134584929007206536),(249,68724644552745),(256,737844302162181460226912567322),(257,1958079),(260,113812272791734),(261,106663500767381),(262,138552693194835),(266,562984042241605677),(283,16107143280),(286,1342104577746755623),(291,499930348655099951),(292,7121289991998452179101),(296,123709890977964),(297,112163139526804),(300,1013430327178862788),(302,62127776063529),(303,563012081197359145),(304,1369121227842879528),(305,869297544701984918),(306,1369155862660481064),(314,1053942376751988790),(315,1080961229026295973),(316,1080969476504428716),(339,210470662604424519479910858758),(343,8080633278769701159069),(348,495452588759048247),(350,119989023854011543407607812),(353,32439284318230),(358,77380144857966262764544176),(359,46734747664413),(360,252231819259592726),(372,1085491218744877209),(388,307032101584110996091390001156),(390,112163139592379),(391,11476992165),(399,1135019818925662394),(400,9334926305739763105938),(405,1013430326977437892),(412,113262516879511),(413,32989308706842),(424,138554573111488),(425,9445818456959310471328),(433,68725181423645),(434,32989040255012),(435,8486065282690599485444),(436,1468229560260165703),(439,1135017065582485575),(443,4899495972),(444,11275305000),(446,562996688169050185),(450,102266125508775),(455,112163609419970),(456,1541591888941272553707278082113540),(457,116561924366530),(458,837769597523804217),(464,12027736548305428561942),(469,113263121064130),(470,126457663250626),(472,1013430326977274009),(473,7859218298442515480729),(474,6936791017816621072532),(478,1080963974516498486),(482,33852616489121642243489798),(483,3800313036750172004360),(484,873802793596764306),(485,7416352313939464470676),(486,7969898756287098986644),(492,56628808704041),(501,128656686538949),(505,12175346543437764116522),(506,98966247514153),(513,954863188640956473),(522,990912328102043799),(523,1008921229187940551),(531,184723389907016),(532,184725470322764),(535,900819993112412217),(543,1008921229322191048),(544,1080987069898670284),(545,106663500800151),(554,59379332751380),(560,1080966177231274096),(567,139104127639708),(570,463901551636135977),(571,2951807845354799570952),(588,103366241058837),(591,60480052314179),(592,121510733455532),(593,139101912703165),(594,2693476858882863341588),(600,1135030266232520916),(602,72543150109230114912059504),(608,9445818456959243428041),(624,490942942623186994),(654,8486340012163742548021),(655,90069069184355891866329122),(660,279253966913970198),(667,213310692229192),(677,38884584355864658977619872269206528044),(688,138554573168874),(689,318542514799819690340560706937937698586664),(694,62129588461641),(702,33853834118354493256105990),(710,7181082669),(711,68726054101069),(719,103366241001625),(721,72846488535439421625344175),(722,9298239979326845288572),(729,873798943896707223),(761,563012083211132976),(762,8486340042401520648294),(763,14351864145614343290884),(764,59380205264969),(765,14499438098204019703812),(766,8892344074404938514625),(767,14647012050793696116740),(768,14942159955973048942596),(769,14794631044877875544068),(770,224853215019014),(771,213307940339721),(773,14315015698961427202052),(774,70125667467947571359850649),(775,14610163604140780027908),(776,220455168507910),(777,14942204997467551956996),(778,117110136406169),(779,60480052338710),(780,508967238280912973),(781,53881774465043),(782,1053968770869993556),(783,3219749),(784,117270416607518954876960772),(786,3252501),(788,3219755),(789,16322195773351311785984006),(790,3186971),(791,3219739),(793,2324550991755692081158),(797,3219787),(799,8302007716801951203464),(800,139104396091548),(802,3219805),(803,106663500726277),(807,12080996517),(811,105565600006207),(812,128651249950725),(813,68725651447837),(814,106663500726289),(815,8389304349),(816,188181697009966716149051817988),(817,1067481769648562348),(818,77379554359468630784475293),(819,3252551),(821,3187019),(822,64079746917623837158973586),(829,119859787874450),(832,873800593164091450),(834,139103322218668),(835,38884219242758562215142916453002739752),(836,1035941175671111782),(837,1013430876733087897),(838,113261375971486),(840,900826588974825544),(841,954863182198333499),(842,1053948976305422442),(843,884741),(844,32439351566374),(845,72846082657525255842046112),(846,123158322757778),(848,76473450484245342916714665),(850,68726054035529),(852,7181492286),(854,77380144857966264442429647),(856,1071984270166581417),(857,9445818456959310536905),(858,990912328102060178),(860,990909029164687507),(862,1135020367473262716),(864,960679253586696574746052657156),(866,7583703087),(868,1035928530884771990),(870,102266796671027),(872,873798394140835894),(873,113262516822174),(874,113262583988382),(875,62129789821002),(877,59380540481577),(879,99517077930132),(881,1085491219281576092),(883,6913015815),(885,77380144857966264442167465),(887,927842140230459543),(889,119858982486039),(891,113262651170966),(893,65289853509024612403929224),(895,16322195845417702990675974),(897,131957099831405),(899,7248633924),(901,72846377827944584504074421),(903,1080962870575276073),(906,71334925378498971968291012),(908,8781695141206379839646),(910,215509044150288),(912,215509715238918),(914,7181492294),(916,31132275009963457316519940),(918,31132459499919443769819140),(920,34638576132137),(922,8892235963821471350937),(924,8560194570494699405465),(926,1044962119962255526),(928,70125667485961969869537416),(930,574473699432992604957456220296),(1022,105565196329015),(1023,105565331554361),(1024,215507366182918),(1025,104465886994601),(1026,31132275073013852099706884),(1027,986402131136774339),(1028,123159531028549),(1029,7382458423),(1030,70126184012814281074090120),(1031,185270796419078),(1032,306275564543836180),(1033,53882311516228),(1034,1572988),(1035,7969898756287098986646),(1036,14499483139698522718212),(1037,22971287871306513439047684),(1038,12214247429),(1039,6912598057),(1040,3800308533151081578537),(1041,279253966913945625),(1042,59380205264963),(1043,9445818464106941358256),(1044,81919790981202),(1045,31132275073013852435251204),(1046,68725181472797),(1047,131404995747998),(1048,927837192025522216),(1049,14228742341),(1050,62129789820970),(1051,1769969080590188548),(1052,9445818463007429746864),(1053,7248601124),(1054,53881774612516),(1055,990910679572979865),(1056,12282282007),(1057,12281241623),(1058,113263121064133),(1059,72846082657525256110481568),(1060,3252519),(1061,6912770084),(1062,7584145470),(1063,1139534415280120004),(1064,7969813182946242404488),(1065,8892375584755768672392),(1066,9445818439365111021737),(1067,9445818439364976648352),(1068,127005875314838),(1069,9298194957625564561516),(1070,990910679573176515),(1071,5704810516),(1072,696325),(1073,9445818439365110866080),(1074,68727060881444),(1075,8389484580),(1076,990910679573176521),(1077,131956429430987),(1078,9298167940976408666268),(1079,8301994199406469128342),(1080,1071984270166646953),(1081,106115422937238),(1082,7584145446),(1083,1736709),(1084,6912786470),(1085,6912811046),(1086,7382818886),(1087,7584145478),(1088,8892344059559652171935),(1089,1884165),(1090,252231819259576340),(1091,9445746381770938777753),(1092,8892344059559652171936),(1093,106115422920868),(1094,7121298999746925764768),(1095,50583239729188),(1096,8389533756),(1097,60480052543561),(1098,60480321019977),(1099,102265051635863),(1100,139101174407316),(1101,70729982767761949480206428),(1102,8302007716801951219848),(1103,2693463348083981230100),(1104,121510263562434),(1105,1080966173539803194),(1106,8560329682332281020552),(1107,9298240003517040574610),(1108,68727060938797),(1109,8389484636),(1110,7181492262),(1111,46733808017433),(1112,13422329873),(1113,792726454156722215),(1114,4611951759945816686618),(1115,7584178244),(1116,99516809191532),(1117,8389484604),(1118,7181344845),(1119,1724210337328127398455371941068804),(1120,99516809191531),(1121,837761893560393765),(1122,7583752239),(1123,1564782),(1124,12818718827),(1125,118780098029893315343728644),(1126,7248633892),(1127,508966136889974829),(1128,1071983718196240547),(1129,6577365042),(1130,6174711828),(1131,6174711876),(1132,50583239802953),(1133,252230719546662932),(1134,72846082657523057288609985),(1135,270246767524913172),(1136,12684599388),(1137,60480052191267),(1138,414377900465627161),(1139,495452590436704297),(1140,3136198723250170396697),(1142,72846082657525255842046111),(1143,7969952806079697199240),(1144,8389533788),(1145,127006345191599),(1146,68725651234869),(1147,68727060914268),(1148,9445818463005818880111),(1149,12396720983669440315440),(1150,217706389438470),(1151,7584178212),(1152,7382818889),(1153,1957950),(1154,1071984270166646959),(1155,8560329681232299581576),(1156,14832083057),(1157,1153027619291398207),(1158,50583239729172),(1159,68727060938832),(1160,1080962875004870708),(1161,270248416993779748),(1162,873787398823288983),(1163,213858098741254),(1164,15705358435),(1166,104465886863513),(1167,106115154305177),(1168,114906549305452),(1169,563012083211133008),(1170,1157531219791372454),(1171,633901773564607956040913002689),(1173,127006345191593),(1174,3187015),(1175,68727060914236),(1176,7382818854),(1177,9445602263833278390425),(1178,72846562326919315621159088),(1179,418867204697006109),(1180,1085498367583789254),(1181,77379554481077916693758145),(1182,562980743304069149),(1183,4611938249146934468633),(1184,12684599404),(1185,8301940162808614428822),(1186,53881774497847),(1187,328789163828871193),(1188,1053942376752324662),(1189,100066833662009),(1190,117110941851805),(1191,9445818439364976681120),(1192,8302025743848334500000),(1193,100067639099449),(1194,105565197238329),(1195,6912884786),(1196,126458065084500),(1197,50583239802957),(1198,16980328554),(1199,77380144848943669944123561),(1200,119860593279134),(1201,12752183319),(1202,16980115562),(1203,7181320242),(1204,188185928729950706669736476676),(1205,9445746394416664813721),(1206,32439351566358),(1207,58830784749609),(1208,727939572774482331711354249224),(1210,72846562344937564031951017),(1211,2515296122368746694291070814126084),(1212,14351949740946371952644),(1213,3136320322089578283044),(1214,32439150157865),(1215,62129588101175),(1216,1085496718383702214),(1217,7181156399),(1218,255045571442001191910491865092),(1219,819754092053561369),(1220,59378191736873),(1221,270248416993779753),(1222,1053968768722395188),(1223,1085496718383702182),(1224,360328106927792153),(1225,2693476862731758125081),(1227,382838407678042141),(1228,131957100380271),(1229,59379332751396),(1230,50583239565331),(1231,499930348118155300),(1232,30789882683409),(1233,46734747705364),(1235,14499523693536048365572),(1236,131957100642415),(1237,1835132),(1238,56630553681956),(1239,382846105198862361),(1240,109407111872585),(1241,1080992565509873716),(1242,128654940856372),(1243,10404346492679451009045),(1244,32989308690473),(1245,68723436593193),(1246,107212988154007),(1248,28110624701342274331738116),(1250,927840490963058740),(1251,8389042221),(1252,8389091373),(1253,68726389317673),(1254,1765445692505063430),(1255,123157383282747),(1256,900763910636969992),(1257,860289794953273506),(1258,2072800),(1259,1157564204669861942),(1260,62129588052009),(1261,30789882683399),(1262,265743168031834137),(1264,123709890928812),(1265,68727060521013),(1266,563012083210625065),(1267,954871434978828435),(1268,3136216740947416129561),(1269,91882531741305218944827432),(1270,120960574849045),(1271,81919321194564),(1272,60480052076579),(1273,499930348118155272),(1274,68727060471853),(1275,68727060521005),(1277,7583785007),(1278,213310087823369),(1279,2072768),(1280,4021750538374968844313),(1281,26843815964),(1282,7584178238),(1283,671751),(1284,9298154414233064259749),(1285,7584202769),(1286,103915929772194),(1287,463901551501918253),(1288,62129588314185),(1289,382851053202612249),(1290,19328114721),(1291,31132643958349682941411332),(1292,116559507513384),(1293,9445746396616224940185),(1294,31132976175398240131350532),(1295,215509715484744),(1296,123709890928764),(1297,1080956277935153192),(1299,77380144857966262831554733),(1300,269893900405549592242462785540),(1301,252231819058339862),(1302,8389533799),(1303,14228095060),(1304,22972210217526195069779972),(1305,5503361059),(1306,1008919579249197214),(1307,105565331324985),(1308,486421748863377444),(1309,959378882359926933),(1310,112163139592373),(1311,138554371817629),(1312,117110606307481),(1313,131957100691567),(1314,1751961285123244038),(1315,8855310942778535420013),(1316,1724175665335251888982071854546948),(1317,14124447072712326717601454937149063172),(1318,51132458672198),(1319,72846340961471986796920994),(1320,5704826902),(1321,1080961228892078247),(1322,1751954682080706564),(1323,8892375584755768656008),(1324,59380205002793),(1325,72846562344937562890952873),(1326,9445746381771072995481),(1327,68726657818665),(1328,28110661563311823107014692),(1329,1013427025690697876),(1330,563000536661114930),(1331,8781695141206379913374),(1332,328785315336847385),(1333,30790016974895),(1334,869295345141883030),(1335,68726724976693),(1336,328785314464317460),(1338,5704753181),(1339,5704917069),(1340,1071970524526592195),(1341,959372836052836505),(1342,382838957232504857),(1343,1076489519061254295),(1344,1080992565912174650),(1345,188185324230183448801647394820),(1346,113262651236535),(1347,181424519471173),(1348,1044962119425269926),(1349,132506654793897),(1350,68726725189709),(1351,855784545655709849),(1352,7121231435306550722696),(1353,990909029164458135),(1354,70125519893996081396629640),(1355,846776247359185044),(1356,53881573171219),(1357,918840439003775129),(1358,941365035351441603),(1359,8560212598639050645640),(1360,1085498917607686295),(1361,66498779274518520949809202),(1362,8892371081156141301896),(1363,9445602261084499468448),(1364,68727060840484),(1365,8892344072205378265241),(1366,269893900405495535851989417988),(1367,28110624723860272468590596),(1370,7181205540),(1371,1135006073419169829),(1372,1135035757280239652),(1373,138554573111520),(1374,128655746375772),(1376,1053968767917088808),(1377,563008783870500905),(1380,105565331456057),(1381,252231819259592729),(1382,72846562344933714600403120),(1383,112163139526820),(1384,131955623329875),(1385,954862088324022309),(1386,1135039063197188164),(1389,138554573144173),(1390,76473450493255290950525101),(1391,102265185853589),(1392,1135035764393869423),(1393,7859231815839272689813),(1394,1080966173539754042),(1399,131957099831356),(1401,1053944575775580218),(1405,128655746375789),(1407,1135039063197196380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2388822,get4 s2388822 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2388822 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b451888cb1399 0xd9c3e5463d8486 0x14e434b85f90e4e 0x1afc39983668d6f) (w 0x1a1a465c7e90fd6 0x1f343c485f9138e 0x152a343c89b0d6e 0x20f42fc8183043e)) (q (w 0x152e30e89190f9a 0x22ec455821d0ac5 0x24640ea854b10ce 0x1874343828d0c3a) (w 0x152e48c81d50b2a 0xe0445e853d0c79 0x22b439286a9107a 0x1f443ee87b310b6))) (q (q (w 0x1c343a187f50ff2 0x14442ea854b0d9e 0x152e2e889190296 0x2b342b1c56b1125) (w 0x22cc43c461d8f7e 0x1fc41d8804d073a 0x73a31ec8cb0f9a 0x230431e41cf8cae)) (q (w 0xc8c52e46578336 0x4ac16f82ef0eb6 0x27042d887bf126e 0x1b1c39d844f0c3a) (w 0x23d413e82fd035e 0x1f343d787891196 0x179428e461d8fe2 0x8cc0fd8523131a)))) (q (q (q (w 0x219c45d818305ee 0x9bc32b861d0a72 0x7ee28885d5041e 0x1ad42d8835f0f7d) (w 0xa9434a83e50826 0x1ae4288863d032e 0x9cc3df423388da 0x1ac042823307cb)) (q (w 0x1872119c4a1055e 0x14443d789c907ca 0x148c173871e855f 0x22ec2bb83670d52) (w 0xf962fa85390d2e 0x7ec11982af0a72 0x1eba0fdc0d10baa 0x8ce2ea878905fa))) (q (q (w 0x195c11985d507c9 0x73a119c5310bba 0x2b7c0a982c906ae 0x12242ea889708da) (w 0x122c1198567080a 0x28fc2ee85db05ee 0x7ec29885ab0b5a 0x52c48c851101a2)) (q (w 0x13aa0a9c54b0ba2 0xc9411e853d0422 0x21241f981730366 0xe6c47e86290c76) (w 0x1c9435482430e3a 0x1fe43e88ae1115a 0x54c38687430fea 0x24640a5851103aa))))) (q (q (q (q (w 0x2fc45f414b8ba2 0x179a0a9c45f08b2 0x28f41ab41cf8486 0x11720fdc2730bde) (w 0x170c1be42338526 0xe741dc423d8d4a 0x1772157c08d010e 0x17340a5439b843a)) (q (w 0xf960cd81ee8297 0x28d222fc97b0b91 0xc6c2f1451d8022 0x11143ca454b8abe) (w 0x25e454c85f68aef 0x1ac0cd8ace8b57 0x16c623f883e8b5b 0x200a068c0d10655))) (q (q (w 0x27c061432b8666 0x1f6c51687dc8beb 0x4fc0a082aa8c3b 0x5061698528827f) (w 0x1cfc1b385d10fed 0xd9e0a58a2d0d96 0x2012068c4cf01a1 0x5d437f45298c36)) (q (w 0x14a42f385c90486 0x124a294c445073e 0x21d230dc05d0cfe 0x14540ea887f0a52) (w 0x1d0c38686cf099e 0x18741b387fb0ae2 0x6e454843678296 0x144c06883668373)))) (q (q (q (w 0x174452140d18296 0x1b141fb881a86cf 0x4dc2cc85970432 0x1cdc2ed85dd06ce) (w 0x1fcc2a186c30e02 0x109c46743678fea 0x52c06883668a27 0x176c24585b081a3)) (q (w 0x52c0688aba86cf 0x3240b183cc81a3 0x8a40f7414b8902 0xb7c3a64163845a) (w 0x173406845158ef6 0xa9e05b82a681a3 0x132223ac5c708e9 0x664250452982ca))) (q (q (w 0x18a623686df055a 0xabe39b82af0e4d 0xd5231ecab90ff5 0x3c523465784da) (w 0x150c3e0467f801a 0x55408746878bb6 0x133c3c346b7829e 0x200e1fd88128dff)) (q (w 0x28f2153c0bf054d 0x1a4c3d348058876 0x71654281c48d27 0x20f2409c17b0075) (w 0x12d241fc2a90306 0x10442b444b5801e 0x21d62b887fa90b7 0x226e20884090b81)))))) (q (q (q (q (q (w 0x171c414c8290555 0x2ac09d80d29167 0xae16d802a8157 0xaaa069c61d0fad) (w 0x202c3cc413b818a 0x18761c087a485b7 0x17a04dc09b0401 0xfbc543405f8462)) (q (w 0x152e2f5854a87df 0x2b723ebc27d1169 0x9b41f248b58abe 0x22fe2f7892687cb) (w 0x1c3a33fc0110cfd 0x44013470f851a 0x5260458148804f 0x9220d0c64f0341))) (q (q (w 0xc5c2cf42498626 0x6860d0819e8627 0x20ea2cfc9f70d81 0x18320c8c5470322) (w 0x1a42306c481087a 0x193e0068011001e 0x7e40fa824b03a5 0x1b062e88aee8d23)) (q (w 0x1e82465c0ef1599 0x37c16843bd877a 0x127e1cf849e919f 0xaf614382850579) (w 0xf541e984070881 0x23ae29c87888883 0x7da47ac9ad0fe9 0x9a6134891b837e)))) (q (q (q (w 0x1b1c382873b1035 0x1e1c488878c9037 0x249e1de879a9223 0x24a63ac8a2d0eb9) (w 0x1e343bb802b0ebd 0x1d7a015c7dd0fa2 0x3bc29749739252 0x106c280497b9542)) (q (w 0x15bc3ec4995883a 0x26b64cd87cc934b 0x2342403c3a9100d 0x1f3220ec41d0836) (w 0x26b2468c7cf0ade 0x63c3b449ad90ce 0x26943ed49bf8702 0x19b633686de934b))) (q (q (w 0x1ac24e1c1c31511 0x56c1aa458b8b16 0x201e40380108d63 0x277e3c68a590eed) (w 0x9bc0fc822f0b75 0x9bc0cd81f893f3 0x286e23e8a1a84df 0x1e3243dc87b0fa1)) (q (w 0x28963c4878b125e 0x1d22518c3a506e5 0x2b2a4c3c1cd130e 0x1d7c3c687a105be) (w 0x21f643e87f4946b 0x1dda521c5430125 0x1241344a239446 0x291e21985ba84d3))))) (q (q (q (q (w 0x2a52315c0310c55 0x187c0c94a7390d6 0x187e1418a648327 0x2942543c27b11a5) (w 0x1e62544c0350062 0x1fa426b87ab128a 0x8961128206928b 0x17fc48b80df1455)) (q (w 0x2a1a515c60f0c16 0xb4c3c54a9189a2 0x25143f54a958f3e 0x5ec0e949458faa) (w 0xa0c4ab4a998e72 0x27dc310859e92af 0x45c0b782f08b3f 0x1f7447887da85e3))) (q (q (w 0x2a862eb8afe8c43 0x1d3a546c5491519 0x1a52558c76705c2 0x1a56008800d001e) (w 0xd6a25ac0110969 0x1b5a559c22b0462 0x17a435946d78ade 0x1e3c53787789573)) (q (w 0x1ea45378782957f 0x2b1e20c84ca958b 0x22ec40183051381 0x2b2e2c684d11156) (w 0xb7c14080b3053d 0x2b5e1d28a9e8167 0x2b66071815b0795 0x3c256ec155067d)))) (q (q (q (w 0x7d2573c3ad002a 0x3c4574c1970376 0xeca576c03915d7 0x29440698a41069a) (w 0xe5c06b82731132 0x20403e8ae695e3 0xe8c5764ae783a6 0x247c07281bf000e)) (q (w 0x7dc39c817b15ce 0x1aa578c04915e2 0x101c54bca3d152e 0xf341ea83d302c2) (w 0x1b4c1aa4af58092 0x20403e826703ee 0xd5416281d295ef 0x74a162caf703ee))) (q (q (w 0x9cc2dd81f704aa 0xf4420788991576 0x144421c8af1032e 0x12407288991576) (w 0xf4257cc1010902 0x124288843915e2 0x2bf6080889895e3 0x2bf41c38af11575)) (q (w 0x4042408af90072 0x5ec1628a3d032e 0x9cc28887350e72 0x2aea578c1030092) (w 0x12040808af11132 0x2be624487de95e3 0x103401c80ad1066 0x241c23f8481070e))))))) (q (q (q (q (q (q (w 0x2b6578850f0092 0x2bf61d3842b07a1 0xe940f2c1e50a0d 0x38c0aa807706aa) (w 0x40c1588af7000e 0x2bc42878049120e 0x2b5c03b4aff8202 0x99c0fb4b0181c6)) (q (w 0x2b457e4b038382 0x2b6578850f0092 0xd7c1e884330be1 0x3c400a88990726) (w 0x2c0c00383a7114a 0xac2582ca3d0a1e 0x2b451e8b0503ca 0x11fc2408007074e))) (q (q (w 0x143c58181010206 0x28f2056c04915e2 0x2b403f8aff1602 0x124578850f120e) (w 0x28f432b806a815b 0xf541e984070203 0x1dc1e683a50192 0x2b4071815502b6)) (q (w 0x38e2878049120e 0x31420c887101e1 0x1c1d38af507aa 0x1242878b0301c6) (w 0x9b416240e3815a 0x82c1c38a3d00d6 0x3c4133891a8207 0x40c1e983a3000e)))) (q (q (q (w 0x32407f8aeb0416 0x38c0568049018a 0x65c0df8ae681e3 0x124133873903ee) (w 0x7960568af501c6 0x7dc162c2731575 0x4c072889903a6 0x79400383a315da)) (q (w 0x3c41e68af502ce 0x3c607180ad0092 0x102420a84370fbd 0x39c348819b00d6) (w 0xf4c1b8807f101a 0x12407180c90206 0x2b40ad83cd0416 0x5c3a2410381e2))) (q (q (w 0x1fc0ad83b30206 0x38c056804901e2 0x40e18c82a881e3 0x228426241e5832e) (w 0x1f7a1d9c437079e 0x20cc4508415882a 0x102420a4419802e 0xecc20c83cf10d6)) (q (w 0x5540808511002e 0xe1c54e83ce8767 0x55408083b30416 0x105626284148767) (w 0x12c418c85e106b1 0x2944069441981a2 0x105420c86850963 0xe5c1e083ad06e2))))) (q (q (q (q (w 0x32408080690766 0x1fc0aa815b079a 0x38c05680d70092 0x1f7a1d9c0f10a22) (w 0xecc428841582ce 0x3c406880ad0092 0x103412943b381c6 0x1066066846b0b62)) (q (w 0x10621d9c0ad0766 0x10541e6446b815a 0x38c07880d1015a 0x178606887de882b) (w 0x7b2348c0e301e2 0xd541c38a850746 0x82c0cd81eb00d6 0x79618c81e50552))) (q (q (w 0x35c1e783970961 0x3fc0f2851101c6 0xecc23584150192 0x7b602480ad01e2) (w 0x10dc00383330201 0x217c06941018862 0x1a4408081ed06ea 0x2c406480ff03ca)) (q (w 0xecc073846b082a 0x3c428880ad0092 0xf9403540ad81c6 0x3240b083cc81c7) (w 0x12444e87de81e3 0x4062e680ff815a 0x6e60cb81b9001d 0x7960cd826d0e71)))) (q (q (q (w 0xe9c1ea842b00d6 0x7b607880490a1e 0x66c1d18a9f00d5 0x7dc39c817b0076) (w 0x43406880c501e2 0xcce0f680ad0092 0xf841eb840d0d69 0xccc136806b0856)) (q (w 0x205c07880ff01a2 0x124056810d018a 0x21b440640ff83da 0xdc43ef80d10d6a) (w 0x56c0dc803d074a 0x3c4066810101fe 0x12408680c5113a 0x1aa080c0ad102e))) (q (q (w 0xf4c220840704de 0x443a041ed901a 0x434066850f1606 0x2b440b815b0092) (w 0x7b2199c10101fe 0x40419987df01a2 0x12444e80f101fe 0xe1c01d40f1815a)) (q (w 0x9cc21c873507a2 0x10241e8403b8092 0x29cc45383870d6a 0x11fc02480d10076) (w 0x41454b87df0902 0x1240dc80f10902 0x9bc01d806a81ff 0x12043ef403b8092)))))) (q (q (q (q (q (w 0xa9439c410181e2 0x124083826715ee 0x34401d8027015a 0x1240dc80ff0202) (w 0x17542e88944804f 0x9c0068a6d0fbe 0x3c423f8481015a 0x12454c81f6804f)) (q (w 0xa9419a86b081ff 0x1784162873901fe 0x41c03e80f10902 0x406056804902b6) (w 0x2b406481610795 0xb241a182aa8373 0x178416280ff03db 0x3c424080ad0796))) (q (q (w 0x6e408080270102 0xec2f8835e804f 0x7dc39c817b054a 0x120402485e1058a) (w 0x9c08280c50372 0x21e43f4402781e2 0x2aec13987350346 0x3c42408027072e)) (q (w 0x4061398734804f 0xf2c158834d0e71 0x12044ea4105815a 0x9e013817b81e2) (w 0x796013850f03c9 0x124013850f15ad 0x1a740dc81e500d6 0x143c48380f10902)))) (q (q (q (w 0x4ec078c0270092 0x1624577863c8277 0x34082818302f6 0x2c0c07880c515b2) (w 0xbdc02480270a1e 0x31456c87190276 0x1242878b0301e2 0x103c2dd40f1804e)) (q (w 0x41621c8afd0b0a 0x31401d83a51025 0x414346815b020e 0x3c41398aa50e72) (w 0x2c0c48381e500d6 0x2b40dc80270a1e 0x6f40cf40278092 0x9c1398aa50e72))) (q (q (w 0x169c49c403b8092 0xefc4fc40ad87a2 0x3544f380ad09fe 0x1adc0aa847f020e) (w 0x194116865706be 0x1ce4346815b0076 0x2c0c0138273154a 0xcd4417403b8092)) (q (w 0x1ce2a28072815b 0x1f42078c4450fa5 0x14e43f141058702 0x1e820bdc7e70277) (w 0x14c42ee419f9292 0x79622287d48373 0x1d6a162c5d30fd5 0x2a433643338ba6))))) (q (q (q (q (w 0x1cf416340a98dbe 0x17543f343718392 0x174c3d343a38f66 0xefe2e987a88767) (w 0x26121e5c4a712a1 0x20ac27d84f90ae6 0x13742e443d181be 0x10f41e743e58896)) (q (w 0x10561e486d0881b 0x127c2f383d10646 0x191c01685710c2e 0x12d21e8c39d0cba) (w 0x1a3406883d110a6 0x44007800d006e 0xf464b0864f0d12 0x266a220c56b038d))) (q (q (w 0x19fc46285dd012a 0x1974323802d0032 0x256008800f001a 0x2520dbc50d036d) (w 0x23c409b844506fa 0x44007800d0032 0x27aa04ac67f0bba 0x254248805b084a)) (q (w 0x200448b86450c96 0x4dc32e802d118a 0x3c006801911e2 0x25633f85dd0022) (w 0x3404a88590da1 0x7540038011001e 0x3401b868d154a 0x173435e800f0022)))) (q (q (q (w 0x3432783d10cf6 0x7da04ac00f0022 0xdc45382730a22 0x109c362880e86fb) (w 0x23c42cb859907ee 0x1a340db80190cfe 0x3401e865d005a 0xe4a1e8c011001e)) (q (w 0x6c426085c1081e 0x164413985ef087a 0x141433d856b07a2 0x1a342eb837d0a1e) (w 0x44006803d006e 0x18c04a83af001e 0xde0078011001a 0x18e13985111269))) (q (q (w 0x25621e851107a9 0xde36a80370a39 0xf1a1bec5d30d29 0x37c39685f713fa) (w 0x13ec4f882b901ba 0x171415f82bb09b2 0xae60d582d709ee 0x23f20e2c1c50da1)) (q (w 0xa042ff87290316 0xdf20c5c5c504fe 0x98c368437d8d52 0x3c00680070d1a) (w 0xb42f282b90022 0xdc418865d0c8e 0xdf40078011001a 0x1a041ec81c4800f)))))))) (q (q (q (q (q (q (q (w 0x44007800d000e 0x1e36a80371062 0x1c344803d038d 0xb60068011001e) (w 0x1cc40bc41c58ad6 0x1b5419089c50bce 0x20c40068011001e 0xc220bcc1c5006e)) (q (w 0xa7c14d81330442 0xf422085e6838b 0x3400780070d12 0xc9420a41c78022) (w 0x3434081c70646 0x2a0a131c011001e 0x13443528137031a 0x193c45d88ab10ce))) (q (q (w 0x1a542c88a4f0a16 0x20c401e865d0c8e 0xb940038689006e 0x3400780110792) (w 0x4dc1fb8a82807b 0x19fc47885dd0b2e 0x2794172865d0c8e 0xc8c01e857f0032)) (q (w 0x3c008800d04c6 0xdc41880070d12 0x5e435e802d0ad6 0x174c1314007838e) (w 0x123429f85da801b 0x3452f8694801f 0x1af401b8831000e 0xe043a8400782f2)))) (q (q (q (w 0x462e68796801b 0xc401982d10dc9 0x269c1b0845c8033 0x12842d8402d8bf6) (w 0x174404287be806f 0x27fc3e1803d8f72 0x12404a41798ffe 0x259c3df40958902)) (q (w 0x17543d182830ba2 0x25b20e3c7910f72 0x1e8c0e3826388e6 0x5e43c887b90baa) (w 0x71e1d3893882f3 0xa6e2f684a306b1 0x1324263843d0909 0x161c2c280068573))) (q (q (w 0x70c286898e85a3 0xc861c2898e8613 0xd86186833106b5 0x10042e983210a5d) (w 0x15fc03485550b76 0x6de0d181b68643 0x94c02f840f08d9 0xb0c3d442538556)) (q (w 0x1a161c6f30f2e 0x16b203cc07b00f2 0x2204243407b929a 0x140c0d182c286fb) (w 0x174c4e185d10a56 0x1bcc23c42c38ac2 0x1c1be82c2870b 0xdcc0268b030752))))) (q (q (q (q (w 0x1014518841108ca 0xb0e03d840f1482 0x2aa203bc07700f1 0x1f943f383850b86) (w 0x1e21bec32b00f3 0x1c0af8355066a 0x158424385d106fa 0xe5c1d4850d03d6)) (q (w 0x28c41b982c308ca 0x31c0c1819700ee 0x101415582a91482 0x1e603d840f0822) (w 0x24aa0f5c5dd0fcd 0x17440f542c3950a 0x295a0f5c5310ac2 0xa9402681eb0a1a))) (q (q (w 0x1dc5188253019a 0xbdc03d840f080a 0x9cc0f8407980f2 0x14b42b041eb8a1a) (w 0x6f40cb818103d6 0x103c20886b900f2 0x23fc3f2407980f6 0x1734129c7e30303)) (q (w 0xa9618c82a90306 0xa921b9c15f0991 0x1ec03c855d0ab2 0x1e7c16c875c80f3) (w 0x12cc1368886854b 0xcc4003437d80d6 0xe4e117819c870b 0x11a21e3c5330b2d)))) (q (q (q (w 0x1312067c0cf0956 0x17bc29443c9829a 0x15ec19385e687a3 0x4fe09f816a87b3) (w 0xcf20b5c3231255 0x1a19ec07f0102 0x178a200c5810b06 0x105618c84058bda)) (q (w 0x1332006c00d0ea5 0x1052220c1670902 0xc4c13886410d0a 0x59c2f5831906be) (w 0x11ae14b845c8627 0x253a243c26b154d 0x10d426444a18636 0x121c48f80070957))) (q (q (w 0x247c3a344b382ce 0x1306128876c896b 0x289a250c4a10d09 0xd7402f83231206) (w 0x10d4260827106be 0x12cc24384b5000e 0x1d92259c74702ce 0xb1a25ac32d008a)) (q (w 0x12d411484c194a6 0x12cc25a835d06b2 0x8a63a381670ec2 0x247c43980e50245) (w 0x19411182f50baa 0x1db2111c3550982 0x17bc02287650baa 0x25544a982df0452)))))) (q (q (q (q (q (w 0x14e43b942298ec2 0x16ec1a785b68967 0x8a6114876e896b 0x13060b385ef06bd) (w 0x7fe0ff806f0c91 0x92e12a824b0b71 0x1da01cc0e90071 0x12b425140af815e)) (q (w 0x95625d84a081d3 0x1da25dca130e8d 0xb6c3d544d9900e 0xc5c1aa42db9352) (w 0x13de2e987f6862f 0x39607380e509b1 0x1aa13bc24d04ed 0xd641ab81430456))) (q (q (w 0x114427441438822 0x1c6226cc5c30bb6 0x131227fc0070b12 0x13fa28ec1670902) (w 0x9dc1ac45298b16 0x5c1d6427786be 0x14ae0b284c6875b 0x1d7c3bb8a710fa1)) (q (w 0x1ddc53487d08a5b 0x3ae00980ea8a7f 0x48a009c0130245 0x5406a4123802a) (w 0x3160628076802b 0x2ae203bc0c700ed 0xa0c4ee40c78952 0x170c2e3845e81ab)))) (q (q (q (w 0xa0405b829e88bf 0x15ce0d78a168ab3 0x123446b83fd0bb5 0x123c05d845a8b03) (w 0x190433183d08177 0x256a2afc5530abe 0x117c51945839006 0x17343d445878312)) (q (w 0x1eb457285918f66 0x17862e887a88b4f 0x1eba2f8c0b508b9 0x55407545e18bc2) (w 0x72430bc2c70596 0x11644ce8a4a8c8f 0x1394530464f91aa 0x1dec013874c8cbb))) (q (q (w 0xacc16982d9072a 0x17bc431466d8f46 0x9ec2e4467b82ce 0x9ec169893c8cff) (w 0x110c0a881228d03 0x48c0a880128247 0x5fc112888a8027 0xb1c00982f5049e)) (q (w 0xc2c124832d10e6 0x142c21985b68027 0x594138806a8247 0x17bc51e835906ae) (w 0x89629c875a82a3 0x9263bb82e10ebd 0x92411282e10965 0x93e57d87c28493))))) (q (q (q (q (w 0x1f4443d81d711e9 0x18a40bd41d78fea 0x3340c1884b06ea 0x1ddc0eb87dd0c2a) (w 0x1f720ebc7f50492 0x2b341a08a41107e 0xb4454287ef086a 0x1082221c7d1123e)) (q (w 0x2b6c21a815107be 0x16cc1d487ef049e 0xb2416380070392 0x744298844311e6) (w 0x2b6c0eb891f05a2 0x5ea0ebc249049e 0x5a43f743df81a2 0x75c124824f15b6))) (q (q (w 0x75c2f787ee83af 0x67a0ebc24f15b6 0x75e3bb81d705ae 0x1ddc0eb82dd0f19) (w 0x110e29c87cc83af 0x23aa314c5390fb1 0x1a260eb84b305ba 0x153c39d85730fe1)) (q (w 0x120434d468d8a72 0x11b41ba84ec8d23 0x33448c85df0916 0x1854520818305ee) (w 0x1a560eb82490d12 0x21dc2ef848f0d19 0x1a3234ec6291512 0x21dc544869d14ea)))) (q (q (q (w 0x1a560eb86950c52 0x444058880908b9 0x18a4222804f0906 0x1a742858a468d3b) (w 0xd141a583491482 0x247c16885310bde 0x1a545428adb0492 0x12cc16b819f0d12)) (q (w 0x24ea1a2c24f03ae 0x1a74138843504a2 0xb321a5ca4106be 0x4f2166ca3d0682) (w 0x48c0bd834b02ce 0xb445428345059a 0x12cc16b819f123e 0x1a2434a824903ae))) (q (q (w 0xb362988adb049e 0x14040bd811301c9 0x1c0e485b30752 0xb3416488f3058e) (w 0x67c34a891f05a2 0x93c0eb84b305ae 0x39656d85310492 0x75e035825107a1)) (q (w 0x93e2f78715144e 0x108451383e103ad 0x206a0ebc5ef086a 0x16ea166c5390a9e) (w 0x65c0f5434185a2 0x1c13585b8868b 0x17bc16886ad05a2 0x1a2629c87f08697))))))) (q (q (q (q (q (q (w 0x164e2dc88390b25 0x1704138825102f5 0x17bc0af86958992 0x14c409e834b087a) (w 0x2bec2eb87030a16 0x16140e3469d8886 0x8940208970838f 0x12cc0728149123a)) (q (w 0x175c15987030b2a 0x212449583270646 0x17543d7832711fa 0x1cec2f3832302f6) (w 0x13cc29c854f0e0a 0x1c0c168856b0d3a 0x70c28243278bae 0x26c40eb45058a1a))) (q (q (w 0x247c1d880070c52 0x11da356c7030a62 0x10a435682250082 0x206431a867502b2) (w 0x1c0c2ca86c70a9e 0x4f411a806d0a9a 0x10a629c85d702f6 0x10a4475818f03b9)) (q (w 0x286c44f82248853 0x18a42458131026a 0x17bc18283630bbe 0x4c407e44778e06) (w 0xbdc05885df0c6b 0x1ab602082a9055a 0x10d420d8113049d 0x247c003834b03ae)))) (q (q (q (w 0x11dc47586ad044a 0x4f40ee818302f6 0x39425982350852 0x1a741938afb0036) (w 0x44e2eb85310e06 0x11f4245865b0c51 0x1c0c2f78aab0992 0x247c1a5870b02ce)) (q (w 0x2bec2988703027a 0x77c019814883af 0x1043568183128e 0xb3402c81d7044a) (w 0x394089854d0b2a 0xc9c00d84b30bae 0x227a02cc7030d3a 0xc1405c85df0262))) (q (q (w 0x23ac23b82cc83af 0x12cc2a6813d00b2 0x1a741938afb0036 0x23aa02cc1130e06) (w 0x1754579411382a2 0xc9e382857c849f 0x29ec15889ef0c51 0x23ac020830b044a)) (q (w 0x9ec0f0818309ce 0x69c0ee823b0b8e 0x179c579844314d6 0x69e53583290506) (w 0x16541938325049d 0x39409d81a709e6 0x1c0c285850d0966 0x1cec2eb8059033e))))) (q (q (q (q (w 0xd2c09e423b8a72 0x93e11d87030a62 0xbd4103817f0a05 0xc94579830d0236) (w 0x1cec0d3857d0646 0x9c429c806b0e0a 0x12cc072843d0876 0x17bc37585b70b72)) (q (w 0x1c0c2ca8531027a 0x175c02c819f09e6 0x1f6127807d0476 0x17bc2d4843b06c1) (w 0x2bcc34a811b82be 0x15ac29885d71016 0x67c0af87030bde 0x1f4127823b00b2))) (q (q (w 0x16657d813d0bae 0x1a3203ec9e11435 0x10ec0358a89024a 0x196438182510992) (w 0x2972092c13b00b2 0x9c42c985b904ae 0x14c409d80d1024a 0x59c38185ef00b2)) (q (w 0x122c4708886824b 0x18a403e8a1b04e2 0x1f638185ef024a 0x179c2b583df0dd5) (w 0x175c2f780590a62 0x17bc1ae83230e06 0x1702092c70304e6 0x164298813b87be)))) (q (q (q (w 0x1c0c13985d70bde 0x67e02c868882ff 0x9cc298824b03ed 0x1642eb870307be) (w 0x10f421a804d000e 0x1c0c03e85ef02fe 0x257a092c12502be 0x75c089417f887a)) (q (w 0x10ec11a8257059a 0x14c42e085b90b26 0x16438185ef0a9a 0x2642089c07d044a) (w 0x16da0d3c42309ce 0x96c4a381a70ac6 0x14c41d785170226 0x1f411287030bde))) (q (q (w 0x16448c819f0966 0x69e4f086b28227 0x69c31484450175 0x196434641a78e06) (w 0x16448c819f0dce 0x1f411285ef034e 0x1c0c09281130886 0x1f4138813a80fb)) (q (w 0x4940898443087a 0x17bc02c85310bae 0x9cc0bf407d8e06 0x1f409e41138bde) (w 0x49615a85c880fb 0x13d209dc07d15f5 0x116209ec4f9048a 0x16cc086417f8bb2)))))) (q (q (q (q (q (w 0x18341eb836d018a 0x124574843d0902 0x1d5405e87d2821b 0x69e5088794833f) (w 0xce20ebc15f000d 0x174c3f1420784ae 0x1fec05187f8844b 0x29c44218a68846b)) (q (w 0x9161ce87b48477 0x26e06180010135 0x92e18c82770551 0x58a127c50f1149) (w 0x2a140038657037e 0x9461bd84ec82c7 0x1fd215ac3810e0d 0x15bc3f242cd90ea))) (q (q (w 0x17543f242f58fc6 0x57c1b043278f62 0xd8604287ea8673 0x1db43c1870f0f51) (w 0x4bc09980fc86db 0x23cc37782c8825f 0x9fc524845887bf 0xa242e4441b8b8e)) (q (w 0xe82221c4d50853 0x182c04c892d01b6 0x34222cc21d0722 0x106c27040d18a1a) (w 0x63c4e385db08be 0x12da20dc2dd133a 0x4ea032c06900ca 0x12ce53784778ba2)))) (q (q (q (w 0x1cba25bc5430b39 0xd8c4db44b38966 0x189c324809b0402 0x28cc30186130c62) (w 0x7c259827d138e 0x177c09a8a6f07fe 0x146c17e82a105fa 0xb7c13e8a6f0276)) (q (w 0x180a04dc2fd1226 0xffc2598627138e 0x138617e85df14de 0x27c27082df0185) (w 0x7c489809b08a6 0xbf415085df026a 0x17bc52e409b84fa 0x1e4433d81cc813f))) (q (q (w 0xb7411482d30f32 0x17c01240c3851a 0x9621a88390b7e 0x13a0e6c1670982) (w 0xa86083810b0902 0x9f43aa8a7d0fa5 0x24fc4e044e185fa 0x84259827d05be)) (q (w 0x87c17e85df07fe 0x113c3aa809b14de 0x11de537847709c2 0x278c3f282fd0d81) (w 0x1134225860089c3 0x138c10085c90c92 0x112e10f80211176 0x22ec10080a5022d))))) (q (q (q (q (w 0x1924301863104fa 0xffc25980210c26 0x29bc10f82fd0bbe 0x417840a58136) (w 0x18c427185c9014a 0x84259827d0c06 0x177c1ff809b043e 0x112a000ca6f05fa)) (q (w 0x5bc139809f0dfa 0xbbc3eb82290646 0x409589371376 0xa3453785df09c2) (w 0x11dc04d82fd04fa 0x29624a8a1a813f 0x1f5c0b786ed0895 0x26c13e80010256))) (q (q (w 0xbf404f85df14de 0x1ac4f088688003 0x27e136806a8137 0x57c25f84011599) (w 0xbfc2218390822f 0x177441d84d90602 0x806570887c8257 0xb2a130c6c504c1)) (q (w 0x1cba177c50914fe 0x12dc3a142f18ba2 0x22c04687230632 0x112e16e89a085fb) (w 0x11de39383811161 0x3ea259c5d50e5d 0x23425b44e181ba 0x59c47744b78116)))) (q (q (q (w 0xaa418c872289eb 0x1d0c460881a89f3 0x1b402882f109f2 0x1c5a27cc05300aa) (w 0x206a225c4f90896 0x112c0c182f110ce 0x14c02a806d00a2 0x1d0c2e6872e80a3)) (q (w 0x1192028c05100a7 0x128434d40558712 0x18540cd8a6280db 0x11dc39542f1819a) (w 0x1d0c2e5873a8897 0x11de2ce84b70a66 0x23408684a18e7e 0x43602887130116))) (q (q (w 0x23408685110941 0x112c02887130116 0x436028871305e2 0x2a140e680d10e5d) (w 0x1c4c13985ef0cf6 0x2742068c72300a2 0x142443883970a1e 0x2342b887370386)) (q (w 0x15ac0288713010e 0x112e39f8a0b039b 0x190420a40d181a2 0xd7c20ac68502ca) (w 0x9cc08183190336 0x141415744a18bde 0x21c04683b9072e 0x1cfc2b580630e4e))))))))) (q (q (q (q (q (q (q (q (w 0x7360288713039a 0x10ec17b81b90b79 0x179c191815106ae 0x12843a18273039a) (w 0x6e62f780510e26 0xbdc200807d0bb9 0xc8c431835702be 0x12de2f782730bce)) (q (w 0x1c4c25087430372 0x1cfa0dcc1cd00a2 0x1c8c0e681b90b36 0x34438882df0e2e) (w 0x11da068c08b011a 0x73639f808b011a 0x132420888f90bcd 0x11de1918a3d0876))) (q (q (w 0x9cc2f7867b0982 0x1c443918167039a 0x1c6c16982d90e2e 0x1ccc028871301a2) (w 0x1cfc0dc872281a3 0x3f405882ab05fa 0x1c4406880870112 0x143c39e41b98e66)) (q (w 0x1cca0e6c1c31256 0x3ea086c1b9021a 0x22433d871112c6 0x112c0288713010e) (w 0x402941b981a2 0x1c5c0dc832d0e3e 0x14e3918733021a 0x344043808909c1)))) (q (q (q (w 0x128a044c0530e36 0x44c399410d8aba 0x7c40c1883b0a62 0x14438982730a22) (w 0x6e4005873e8373 0x2e391808b011a 0x1c8c08080890e21 0x140a044c0510e26)) (q (w 0x1c4c00587370a1e 0x15ac505400b80a2 0x2e044873f0016 0x143439f81151415) (w 0xabc1dc83970a0e 0x1443898087011a 0x211a005c00b0e4e 0x1a6438f4051894e))) (q (q (w 0x68c029871b01a2 0x256a005c4b30016 0x6f45064053891a 0xd3c043c1f703f2) (w 0x56c48a88168113 0xcc01a88788117 0x3463018a02811b 0x299a080ca890de9)) (q (w 0x6e648f811585a2 0x1be2157c8c71255 0x55c07a42fd8b9a 0x29426480b10db2) (w 0xdd437c849508da 0xd41dc83b70846 0x17bc080802f0062 0x1c2437686f10dfa))))) (q (q (q (q (w 0x1ba40418018814b 0x96408040198002 0x34407d40f58dfa 0x1a3c4fa82df127e) (w 0xbf4386802f0062 0x21438240d18016 0x1b6406886e10ba2 0x171c37c80f508fa)) (q (w 0xee423c8375084a 0xd405286fd076e 0x1c34080802f0062 0x13d201ac6f105fa) (w 0x6438040a588fa 0xbf438686ed011a 0x2c41e58a968033 0x33c07d80f902ae))) (q (q (w 0x6437080270db2 0x11ec376802f0062 0x270200cc0350202 0x170c09685db1006) (w 0x1a3c50380fb01f2 0x404227802f0062 0x63400582fd0e1a 0x1b74017803303be)) (q (w 0xd9c36c40318032 0xbf438681010062 0x1b744ed86e1006a 0x15fc49a40318032) (w 0x1f42a187090a16 0x1c34376808d0e02 0x96c018803505fa 0x1b74019802f03c2)))) (q (q (q (w 0x1b9200cc6fd0032 0xb7416986dd039a 0xd404687010dc2 0xdc37c402f8032) (w 0xd430a8a41045a 0x1b72018c02f0202 0xc436c82e1039a 0x6401a808d0e02)) (q (w 0x1b7401386d88063 0xc437282d705b2 0x1bb401a8019005e 0xbe23f84188033) (w 0x2062018c1670d21 0x181440086770a26 0x1dd451185dd118a 0x1dbc0b384810d36))) (q (q (w 0xebc245848f091a 0x175c3b587630d46 0x1d92019c0190016 0xcc2ea8a190c3e) (w 0x9c3b587630eda 0x9c3b64033805e 0x9c01987770b9a 0x17b4036824a8067)) (q (w 0x1e7201ac167004e 0x122c2ef406d90ce 0x122c478879e80fb 0x1e840b384c702d2) (w 0xcc16b8481006a 0x10dc24b84c4811b 0x167c2ea8394819f 0x1474211825d122e)))))) (q (q (q (q (q (w 0x9c3ca87971212 0x120401a87a10d56 0xb5c04685ef0f3e 0x23600c800b0066) (w 0x23452083cb1479 0xb5c3cc81670902 0x120401a40338066 0x23612f8818806b)) (q (w 0x1474211825d1002 0x59c34d879f0d56 0x123400c800b0902 0x1d8c1d88795091e) (w 0x122c00887a1004e 0x267a068c7970f32 0xac42f388010306 0x160405889691032))) (q (q (w 0x88417b86ab11aa 0x177c18087950bb6 0x28a207ac00b0032 0x1e7c2a480f514ea) (w 0x1d8c355828d05d2 0x29043ca85db004e 0xcc06885df05ee 0x2c3cc80110f42)) (q (w 0xbcc09480a08023 0x5dc107851f05da 0x18c432485c900d6 0x184403782630192) (w 0x1a6440580d70216 0xa0c4b68a6b064a 0x232068c00b0032 0x200433b84270cbe)))) (q (q (q (w 0x23646285810c0a 0x1abc3b287a70f62 0x6400580d10f66 0xcc01383af0baa) (w 0x173417483b10022 0x33e2408167019e 0x1f92068c96d0f51 0x21843b687e7011a)) (q (w 0x23600c800b0fa6 0x23434d80651535 0x59c0088027075e 0x120451e8a41019e) (w 0x10dc240896a81eb 0x232080c03501ea 0x4401384a7075e 0x17bc01a80f5019e))) (q (q (w 0x3d421b851d0202 0x2363ef8035806a 0x197c55640cf8b9a 0x1afc2c085df0bb6) (w 0x640058a6b0fde 0xe82080c8b301eb 0xaf447e412981be 0x1eca096c00b0032)) (q (w 0x40417b830b0bbe 0x3d63ea80f50506 0x188c060812d08b9 0xa342f38579148a) (w 0x6414385c701e6 0x30401641018016 0x245c40084790c46 0x123c0808329056e))))) (q (q (q (q (w 0x171c079828d10c2 0x2c00c8287050a 0xb63f587d50fde 0x23f433481290bfd) (w 0x218426f84d70c0a 0x6453588d3088a 0xb41f287d50016 0x33c2e880f50fd6)) (q (w 0xd40088033075e 0xc545204011811a 0x460468011006e 0x176a016c50f0a51) (w 0x28b43ba403380b2 0x2c30540358ee2 0x1660058818806f 0x172046c00b0c1d))) (q (q (w 0x2c309405d8016 0x3d60058602819f 0x1be00c800b00dd 0x40600c800b0c09) (w 0x4a60058019122d 0x4b600c800b11f9 0x5de00c800b1001 0x17fa0efc0190bed)) (q (w 0x642fd41e18032 0x92e00589c08443 0x966005801912d1 0x97e00c800b1399) (w 0x25e2131c019106d 0x2c39642b78032 0xbce005871c857b 0x26217ec0190e41)))) (q (q (q (w 0x287204cc0190016 0x2c522434f8016 0x6452a43678032 0x2c00c857c8743) (w 0x2c00c81528763 0x2c00c83c482a7 0x52600c8148876f 0x186a1dcc00b1505)) (q (w 0x6415343c58016 0x642d542a78016 0xf9600589768797 0x18aa20cc00b0cc1) (w 0x2c2cf444b8016 0x640058a2a88ff 0xe4600583908943 0x2b2a0e2c00b0389))) (q (q (w 0x2c52444b38016 0x640c544df8032 0x640c2418b8016 0x2c03941858016) (w 0x6400581fe80e7 0x2c00c857283ff 0x64005863289c3 0x2c00c864e89eb)) (q (w 0x140e0058aae89f3 0x116600c800b08b1 0x6600c800b0835 0xb02005c00b0255) (w 0x11e2095c0dd05aa 0x4a401b42c1857a 0x14160ef80368837 0xca414282870581))))))) (q (q (q (q (q (q (w 0x37416a812b057e 0x784096412b8356 0xafe09d85da8357 0xb063c482d30f39) (w 0x87416ac1370495 0x204542888c8653 0x147e36285988a27 0x232294c1290a6d)) (q (w 0x18ec0bb45378c4a 0x153603b84688a93 0x10122b9c66b006d 0x4d431a44058946) (w 0x57448a8108826b 0x4b442481b28213 0x164e2e7836c8afb 0x10d421d8339000d))) (q (q (w 0x172c3f34339959a 0x5a60b487b88b3f 0x39c00384351275 0x122c22e80b10542) (w 0x1f1c1c088d701e2 0x59c3e9848702d2 0x4741c241698f72 0x10ec0688a3d02a2)) (q (w 0xa8449d80d7086a 0x235c22e848b0162 0x1db416b816701e2 0x3463e987c70702) (w 0x1ee40b487970022 0x7d411381f682d3 0x7de073881683eb 0xa861d3843307a9)))) (q (q (q (w 0x236a2d4c0cf0ca1 0x122c15f45ab85ba 0x2dc05f85048b67 0x14162e987b2817f) (w 0x19da2d2c5d30b49 0x13b202ec42700ba 0x134c27444278742 0x12ec3b445d986f6)) (q (w 0x17de2e982be8977 0x223a2fdc62f02ed 0x39c08745ff831e 0x784337410f82ba) (w 0x1e2405e875a8c03 0x18164e380368c07 0x1442a58a3b08d1 0x152e0b384a908fa))) (q (q (w 0x1a12305c273110d 0x2a140a8460f916a 0x1942308c43b086a 0xb6406a461380de) (w 0x1e0a30dc7550f52 0x17bc111461f93c6 0x59c185832d06b2 0x188e17089928447)) (q (w 0xf0c03583e30841 0x3bc20085b7144e 0x154c15a87e28787 0x24343e944218a62) (w 0x1084202848b0f8e 0x1f4c21e87c70876 0x1b4c0714629833e 0x28f442b814f02ca))))) (q (q (q (q (w 0x10d421d85ef03f6 0x77c181803681c7 0x23a405982a304fe 0x1620a7c2df017a) (w 0xa8e35d87d3091a 0x15f2315c1a314d1 0x4f62678879027a 0x302317c5810835)) (q (w 0x1282060c45d059e 0x14a2250c5c509a6 0x8642ce8599048e 0x91e26a85c50942) (w 0x1e0c3aa80110f71 0x1f1c12382d305b2 0x1aec4cd8aa90bba 0xacc22280530a86))) (q (q (w 0xac43c14247891e 0x115417b80b10532 0xa662a181830bba 0x17720bfc4e702fd) (w 0xf741b544a189ce 0x1ee21cfc39f06d7 0x142c21e85b70bde 0x1f842bf80290f8e)) (q (w 0xe440ef80c1073e 0x5ec2e48171013a 0x128429c84e308ba 0x19ac29885d7088a) (w 0x189c02c8675006e 0x177410f86bb01ea 0x9cc260409d8fca 0x5ee14a85dc82e3)))) (q (q (q (w 0xe7e267854309d6 0x24ac3f0867b0fca 0x1d5400087a9065a 0x1e5c16e876d05be) (w 0x7da1eec7b905a6 0xf743ef415b82b6 0x9c3aa41f78f06 0x1e5a1eec2d90f72)) (q (w 0xb5c3aa87b90446 0x1f92250c76d05c2 0x22243f083811486 0x59c18580830f8e) (w 0x7dc3ef84a1004e 0x10e02c804289c7 0x266a271c4e30f71 0x1f9414cc5430532))) (q (q (w 0x1f1c0b3830b1112 0x138c3cb83dd0f72 0xf760fb87df0942 0x1774247821d0771) (w 0x163c2a188f110ca 0x17bc42a44e3899e 0x20c3f084e30fca 0x1ee43cb830b065a)) (q (w 0x1aec1ee875505b2 0x1f7c25082e5051a 0xbfc2ee43dd83ee 0xb3c4e482a28943) (w 0x1f1c329838111ae 0x75401382e301e2 0x1ea422781f7051a 0x1d543dc82b307ba)))))) (q (q (q (q (q (w 0x5a62f781688547 0xb8e4fd812908fd 0xa8c0b4847f8fca 0x1f7c0fb86bb0eaa) (w 0x1ee41ee87a9089e 0x266c01687c682d3 0x24ac1c8833504a6 0x2c26c87e10886)) (q (w 0x23c4246848f13ee 0xa3435d85950a86 0x15ac25b402d8eda 0x8f400587e084a7) (w 0x16f43e3850d0a62 0x1aec12980630b7e 0xf743d481f7051a 0x1db413987df0bde))) (q (q (w 0xb43f286110017 0x1f7c0fb816905c2 0xb63dc83dd0f52 0x1ee400882990f8d) (w 0x1e5c16c875503ee 0x10ec0054169805a 0x5a43f28889147a 0x1ee43aa876d02ce)) (q (w 0xb43cb82d905ae 0x2902005c7df03ee 0x59c23e8051147a 0x5a642e854c805b) (w 0x1ec25386110bf9 0x16f42aa87e28533 0x9cc03d8253010a 0xb843cb876d0c22)))) (q (q (q (w 0x17bc016875505b2 0x1f7c00587d30f72 0x150c3f242a383ee 0x20c3f042a38546) (w 0x87417f87a91076 0xa8c2ed85dd05aa 0xb643cb807b07da 0x1ee435d847d0eaa)) (q (w 0x7dc3ef800b0fa6 0x5a40cb88b887bb 0x1ee403d83dd094e 0xa8c3ef800b0fa6) (w 0x10dc220416983ee 0x13c51e89e1124a 0x23bc155822d00ea 0x59c066847d0c2a))) (q (q (w 0xb8416b87550f2e 0x1f4c3dc81690eda 0x2e0fb87df0016 0x23bc233838d009d) (w 0x28f40b380cd08fa 0x92a0b4c31513c2 0x17742ef821b026a 0x11ec3e38041128e)) (q (w 0x1aec156818308d2 0xfb44f0844f0016 0x76c0ac41358eaa 0x3f42ef81310922) (w 0x2c23d87c70082 0x4c41254197889e 0x1443f289f70bbe 0x1aec02080fd02ae))))) (q (q (q (q (w 0xfb40cb844f0016 0x65c232838d0f8e 0x5a43aa81350162 0xc2c4f083ed0f52) (w 0x1db417b8315147a 0x8ec43487c680a3 0x4c625381830eaa 0x8640ac80f50c71)) (q (w 0x1044a3812f01fa 0x4c423d81970f8e 0x1d5400586bb07da 0x210407c41318306) (w 0x1f1c0208a690346 0x54207cc00b08f6 0x1844566840d015a 0x119424588f10fca))) (q (q (w 0x3e411d87c70712 0x1ac03b8393044e 0x2c40c1813115c6 0xaac15487550096) (w 0x25343b680511482 0x4fc0a686f680a3 0x1f7a056ca8506aa 0x11fc3d440f980a2)) (q (w 0x122c3ef82230062 0x4c607c87d30d76 0x238407c87d31052 0x4c607c80f10262) (w 0x1f9409ac61111b9 0x1f7c11187a905c6 0x3e43e986bb0916 0x3e43e988d90262)))) (q (q (q (w 0x3e407881310f8e 0x251c0b686228263 0x854096814903c2 0x179c3d482e313e6) (w 0x2c35d8323065a 0x10422484470b8e 0x114c47082b0827f 0x29a453881830162)) (q (w 0xb1c16481a301ae 0x174c009413f827e 0x22240cd84148027 0x173c30d41498632) (w 0x185c3cb414d8626 0x5240a6839300ea 0x1f8c0c0822f0626 0x1b220a4c1830b96))) (q (q (w 0x22d42e082cb09fa 0x5343cb86110152 0x66447f87e50626 0x288434282270336) (w 0xc640c181490bc6 0x1f9c2e587e30bda 0x28b4081c7e70206 0x53617187d28293)) (q (w 0x1aec191892b01f2 0x1a44e9852e82b3 0xbc419a83e301d6 0xb0c03c885900f6) (w 0xb8c3e980511256 0xbd42b582e50d76 0x5243f081590bce 0x1ea2028c5950206)))))))) (q (q (q (q (q (q (w 0x1242009c0510026 0xc1c02d821d048e 0x1e5c2ed85dd026e 0x195433c8543051a) (w 0x4c3cb88c50252 0x21bc0a640518206 0x25b430d80d702ce 0x40c00586bb05ca)) (q (w 0x4e02880130f2e 0xf42028c5f90651 0x634433405b887a 0x3bc1f687e30772) (w 0x122c09b805b00d6 0x1aec29885db0bba 0x1db41388103051a 0x16e00987e504e6))) (q (q (w 0x142c3f084750255 0x17bc35d805b0b6e 0x1d5421e82730eda 0xacc008861b05ca) (w 0x40c00580130fca 0x29c4185849880b7 0x251c06e861b0306 0xb406840eb81e6)) (q (w 0x16c3e380eb0eaa 0x17bc12d82730eda 0x2b3202dc0130fca 0x28f42ee843b0a62) (w 0x8644a340d185ee 0xee43e3876d01d7 0x1f841fd850b0a1a 0x4dc35d883b09e2)))) (q (q (q (w 0x36424c80a68257 0x134c31681df0232 0x19542e185c509aa 0x8741dc83071006) (w 0xa3435d812b0306 0x25bc3f140a7826e 0x29c2ee40d98fc2 0x16fc56685310bb6)) (q (w 0x186c17287550bde 0x4c3f280d10982 0x87407540a78206 0x17741fd81370772) (w 0x1bcc07d40eb8bb6 0x14c419c811d02ae 0x1db4020899101d6 0x10f43e3804d01c6))) (q (q (w 0x186c17280a70846 0x16c06884c10eaa 0x40c005828d0d76 0xacc00987e50bde) (w 0x100416880d880b7 0x29c0af8358814f 0xc8c2f782530eda 0x40c00987e50bce)) (q (w 0x15ac40587a90616 0x87c276405b80b6 0x19d41d080590bf2 0xb3c01480b50ce6) (w 0xe0409f823d08ba 0x4c43aa876d0d76 0x1162014c0f90fa6 0x2740c3817f0bb2))))) (q (q (q (q (w 0x272427a409d8d76 0x774433862f0762 0x3c432f8581013a 0xa3435d84f30052) (w 0x1d543b6800b0026 0x1e5c07c87d30262 0x18ba005c10300b6 0x1f4c35d80298cbe)) (q (w 0x3e43b689cb103e 0x1f84081805b0f2e 0x3bc3f1400b8016 0x1f8419181650d52) (w 0x34428688551112 0x9cc1298acd0b7e 0x16c3cb86110016 0x4c3f285ef0206))) (q (q (w 0x22ec02888668017 0x1aec3f1813b057e 0x62009c4d10d4a 0x27843f387d306c6) (w 0x132c26482550916 0xd2400587830d76 0x9cc3b68271068e 0x27d41b1862e8033)) (q (w 0x231426489e10fa6 0x28144ae40518d76 0x106a04ec7e500b7 0x9ec3408a6b07ee) (w 0xcb43cb88f113ea 0x1f9c2a18ac50b3a 0x1aec00c87e5013a 0x96c191800b0f06)))) (q (q (q (w 0x150c2cf82f48033 0x96c3f2859d0b36 0x1f9c4dd87a8814f 0x1db400388bf0662) (w 0x9cc21a85b50b5e 0x9340058783014e 0x27200cc0190846 0x15bc1e3409d886a)) (q (w 0xe1205ac42312ba 0x17fc3b640d1865e 0x182c31440d98a1a 0x3643f088210eda) (w 0x108445f85e30916 0x9ec2f6843d0f8e 0x3663e9800b0f06 0x3ae256840b0bc5))) (q (q (w 0x3642a588230ea9 0x1e0c13d80b50fca 0x17ec05040b58016 0xcec4fd8141024e) (w 0x128c21d87e5053a 0x3443d480b505ee 0x274542879704f6 0x276191800b0f06)) (q (w 0x178c2378a050fc5 0x16a050c067095a 0xf44320405b8646 0x1f94566860f016b) (w 0x16e00c809d00b6 0x13240a081670de5 0x122c562832d0f2e 0x1e0c56685310bb6)))))) (q (q (q (q (q (w 0x1f9c00c83230016 0x11f4032401980b6 0x59c26480510996 0xcb43cb81410de6) (w 0x2c3c1861f0f52 0x1722028c7e70646 0x19606f847304c6 0x1e5c13d814102ee)) (q (w 0x1ea42f3832d0aea 0x1aec2f787e50c3e 0x1f9c191800b0f06 0x1443f2409d80b6) (w 0x6604e805b0032 0x1ea42f385d305e9 0xc8c00585950c3e 0x1ea2028c05b0fce))) (q (q (w 0x1f9421a80d10002 0x16c3f3801900a2 0x182a00cc00b0f06 0x9cc21a8acd021a) (w 0x59c26440518bda 0x12b418d837c80b7 0x17b425484af0d0a 0x14c412d859c813b)) (q (w 0x10b4251840506be 0x1f9404e805b0846 0x17b4542816700a2 0x1f9c3cb876d0eaa) (w 0x7dc16982dd05be 0x6600587830032 0x1f8c0e1856d0fc1 0x99c00385cb151e)))) (q (q (q (w 0x10dc3d487c7008a 0xd6414d8311085a 0x2c3c1816714ba 0x1162f685950032) (w 0xd7417a825b0b35 0x10b4003815f0b96 0x17b421185950032 0xd5c0b2809e80a3)) (q (w 0x27e2f684a30536 0x99c0df81a103dd 0x134028809f00d2 0x64005809f086e) (w 0x27641124045808a 0x1e0c022876d06da 0x1f8a022c5950016 0xc443d485cb12fe))) (q (q (w 0x17b400c816706b2 0x29a028c0450f2e 0xf1a053c5950846 0x178c2ad87e305ea) (w 0xd6c0b284bf00d6 0x17b4211859501d6 0x364188861a81b3 0x1e5c00c8051014e)) (q (w 0x187c1df4045808a 0x1143f380518016 0x1f8c17a8922814f 0x1f9c2118595014e) (w 0x15cc1ed4045808a 0x148c29284dd07e2 0x16417e8596814f 0x29c11f861901b3))))) (q (q (q (q (w 0x24bc47b8a05060a 0x1f8c29a82f513ea 0x165400587830d76 0x186428f80d881d7) (w 0x14407540d98d76 0x1f4a075c59f00a3 0x13ac1ba82a71546 0x134429988b7053a)) (q (w 0x96405040f98fc6 0x3e417b82f905f6 0x1aec04f83ed095a 0x1443f385ed0032) (w 0x1e0c3d4827d01d6 0x27643b640a18016 0x1f8c00587830142 0x27402d40a181d6))) (q (q (w 0xb7416f876d0eaa 0x17b4022800b0f06 0x173c05080510fce 0x178a022c0510fce) (w 0x16e2f7860f016a 0x22fc20285b503cd 0x199204ec43b0bde 0x16c04e86410b5e)) (q (w 0xd342de405b8bde 0x12b421d855d0992 0x1f942f7805b0946 0x1ea200cc019008a) (w 0x1db40008a5f044a 0x1f9c005878300c6 0x11602287e50032 0x643f38001077d)))) (w 0x1f8a02dc00b0f06 0x1f1c02d80138026 0x6600c87e7008a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389091381),(2,30830375736082308503060484),(3,13825851550),(4,4611938249145994944537),(5,123709689438389),(6,954873082366435352),(7,68726658080845),(8,905329640188846233),(9,128657491206217),(10,954870335467126933),(12,130856984985793),(13,1085498367583641769),(14,10201006085),(18,633898146455049156085656453280),(19,905329640121639065),(20,562996685752860676),(21,76170148956027783652507772),(22,8892344070555104092313),(23,959377234502000793),(24,8892344074403931758745),(25,128658363621468),(26,1080990365681426472),(27,1747438439814627332),(28,873798943896756375),(29,596757225156414555084433989785),(30,12886384765),(33,2271818064560363628625259464425476),(35,145140367032329),(37,11275534473),(38,13423018121),(39,13423149193),(40,1013429775878824049),(41,68725181661261),(42,990910679573143747),(43,77380144848956864553558189),(44,1769956437951479812),(46,2988714853097999138820),(47,15906611389),(48,30789882634260),(49,8892402623947866644649),(50,1769944893482000388),(53,13691617436),(54,1053942376751874084),(55,3317806),(56,8560099994902725992584),(57,1747458785141817348),(58,94569275646117),(59,959373385405841557),(60,8744797139563191902377),(61,959378883769442473),(62,14832083004),(65,1040437629345521833),(66,12147728491),(67,70126220784689843377873032),(68,636371306413488170488107966600),(69,534850852651925902119444668569),(70,1783467236833591300),(71,837759151493054619),(72,34088551882777),(73,7248601156),(74,8892344063958369771673),(75,843823),(76,2804202359321729925138),(77,8302007727800288903324),(79,9335065923376331079849),(81,7584178218),(82,8301994206004948181128),(83,272379453587935346196788510724),(84,7822234731155253559447),(85,116558635663509),(86,554659404400850506356599685272),(87,873787398487720084),(89,29139474259987),(93,562996688168656921),(95,210472778704296257388619669508),(96,83419017869234500008083474),(97,1085471976015208501),(98,873797844385079445),(99,1139543211977121993),(103,1823999633479925764),(104,113262651236539),(105,1135039062929473620),(106,32439351566361),(108,65890626628613287260291100),(112,7248076835),(113,72846082607973014214877320),(114,1135035760232996921),(116,1139534415615500477),(118,954869236425367636),(119,132507057873052),(120,14631469139),(122,1805985234970443780),(123,633893310308972195582128078868),(124,579422437348926129141763711026),(127,574473698879455158262861996185),(128,3350574),(130,1135017065582338117),(132,557138306830746684840423358600),(135,8302007711304795758728),(137,8892393616748611903657),(138,8892375605648637223070),(139,596758434229893701691321483425),(141,72846599188873469018726559),(143,986394981894971547),(144,1053941280126369860),(145,77380144857966264375173321),(146,441397847687356455),(148,3186734),(150,3244078),(151,274750365541539848),(154,596755109130428880909776642229),(156,105563922063512),(157,15704498285),(158,463909248150339618),(161,9445800440359965671612),(165,8301940156211544694937),(167,2535511673235163099246396581289988),(168,8892344065607301841077),(169,227806659706388154569925607428),(173,65289410719602951413031065),(177,510089633608660625748821000328),(181,127005875314751),(184,8892344059559652171929),(187,3211310),(188,1573046),(189,563009330874851365),(190,102266259726501),(194,188186835202940982906828505092),(197,3800326545900055109636),(200,62129319616557),(201,14499375053308271304738),(202,864793395117137981),(206,94569275629730),(207,981901277200293909),(211,7822239204514619531318),(213,297262866455740420),(215,8389451853),(216,72846304040963891955007624),(217,10846928735012546469922),(218,10847144907794660253730),(219,8892389116447317893159),(220,72846340961473636802683033),(226,2515288684753101992690611342573572),(227,132506654990537),(229,9298113875236864622660),(230,127007083389097),(231,7382360103),(232,138554169589859),(233,1035927981531652258),(235,1013423178809458849),(238,30789480030244),(240,1787965338231652356),(241,91882494613610099357548552),(242,15034122323),(244,8265132254051312369845),(245,8892371081156141301924),(246,7121267470700303794324),(249,68724644552745),(250,1044930232648515720),(253,72846082585455016682102953),(255,261234070108069922),(256,1135035764393869382),(257,1958079),(259,131405465510039),(260,113812272791734),(261,106663500767381),(262,138552693194835),(266,562984042241605677),(272,1769950939722170372),(276,98967321255976),(281,3136315825087020687397),(282,1135039063197188138),(283,16107143280),(285,6751837116292898430996),(286,68725181620297),(290,109964048523335),(292,9298212947831596884025),(293,3431472741863070597124),(295,8523301086196040802440),(296,53881774563364),(300,2804188858418922225668),(302,62127776063529),(303,26307190843),(304,1369156412416294952),(305,216060678782980),(306,1369155862660481064),(308,72846340826355751168843929),(311,8892375578158967365768),(314,1053942376751988790),(315,77380107761789741217128608),(316,1080969476504428716),(332,596755108982859428070765797545),(336,72846340961481884079562888),(338,1080963976328511545),(343,127005875314798),(346,59380809244745),(347,1751946989861617668),(348,77380144799410671850881176),(350,3800349060048760225796),(351,15704498268),(352,1053942380443287609),(353,1040444776573755561),(354,15033917546),(358,1135039062928752751),(359,46734747664413),(360,132507192058014),(362,3431472741864211578884),(365,1080992568463278262),(369,563012081533018116),(372,1085491218744877209),(375,8671010155021345276062),(376,1013427026294808729),(377,26307256366),(388,1085496718316200105),(390,112163139592379),(391,11476992165),(395,7121298995898702102685),(399,1135019818925662394),(400,8892389116999288594608),(403,16107044922),(404,3431472741864211521540),(405,106115154436265),(409,102814538612760),(414,113812339941562),(416,72846488539946319787458718),(418,72846303896837706816471203),(421,72846488539946320928448670),(423,3800412130785917984772),(424,138554573111488),(425,9445818456959310471328),(432,128657894318205),(433,68725181423645),(434,32989040255012),(435,26106257515),(436,1468229560260165703),(437,817072466078501944509208232003),(439,1135017065582485575),(440,127558852468899),(441,9445746396615688069279),(443,4899495972),(444,11275305000),(455,112163609419970),(456,188182603630526434778720468996),(457,130303403532450),(458,837769597523804217),(461,68726724861989),(463,563012082740961333),(464,213861655527428),(465,16912449594),(469,113263121064130),(470,126457663250595),(472,504461439227379758),(473,129206844031034),(474,6936791017816621072532),(475,504443295137906696),(476,22971841336692315527544836),(478,1135039059707355190),(481,42540184507729198350114710351758213276),(482,4575211406829709131780),(484,8302025743848535482519),(485,117571651902203390482202628),(486,7969898756287098986644),(488,8892344074404401520797),(492,6912696367),(495,1040444776372428953),(498,307042983687591149205452980228),(501,128656686538949),(503,22146539589),(505,12175346543437764116522),(506,98966247514153),(512,132507192090782),(513,954863188640956473),(514,9335115474518916300993),(523,1008921229187940551),(524,22971398560786952654913540),(525,342298863400615940),(526,1040445327000658083),(531,1751937640858533892),(532,53881573171235),(535,900819993112412217),(543,1008921229322191048),(544,77379554481075717200683161),(545,5503410211),(549,243219670256246802),(554,59379332751380),(559,382851601817575460),(560,1080966177231274096),(565,3136315825087289139237),(567,139104127639708),(571,5192893613642961838649785495978144),(579,9445818439364641153184),(591,7382818883),(592,68726724976685),(593,139101912703165),(594,2693476858882863341588),(597,9445818456959310487712),(600,9298240003518247780374),(601,563008782930976772),(602,72846562344937562891100349),(605,60452489771334103252508712),(608,8892344059559652229273),(620,68726725189715),(623,25692219515670119061798916),(624,563006581223161860),(634,34638509031470),(635,131953945608298),(636,27808430166953311097602052),(639,8671014676764122529950),(641,3431472744611849666564),(642,138554236698682),(649,7121289989798891954336),(650,837768496938434617),(654,8302025739450019487897),(661,9445746396616224940189),(662,76169706090039430430769172),(667,1247538881176502276),(671,76169706090024031496732697),(676,2711598),(678,8117540287062723698850),(684,382836758209134611),(687,9335137999114458497217),(688,138554573168874),(689,131398552535113),(694,62129588461641),(699,116560447037494),(702,243219671330119714),(704,8389304397),(705,53881774686285),(707,46733002711075),(709,1058473471284469929),(710,7181082669),(711,68726054101069),(712,12483264570),(713,1139542661751275688),(721,72846488535439421625344175),(722,9298240006264880169084),(723,131956831895610),(724,1373639670742876164),(725,29140413915156),(726,918840439003750556),(728,990909029500231833),(729,15705284733),(752,12483117114),(760,382851052866838547),(761,563012083211132976),(762,10182981076687983411221),(763,12550381660),(764,59380205264969),(768,1490727762825199620),(769,8633886957998994792469),(770,14315236392937032220676),(771,213307940339721),(773,77380144799395826833367193),(774,72846340934452039373889689),(776,8892344068356080853173),(777,2498606),(778,117110136406169),(779,100616455348376),(782,900822185760301114),(784,1135039061720531028),(786,3252501),(789,752141272697045017),(791,4612068849687434854404),(797,3219787),(798,1135039063197188132),(799,8302007716801951203464),(800,139104396091548),(802,3219805),(803,127005875265688),(811,7121298999746791547040),(814,29924345512703687286759474),(815,8389304349),(817,1067481769648562348),(819,3252551),(822,905325783575633975),(829,8892344059559786389657),(831,53881573138485),(834,139103322218668),(835,131954281259100),(837,1013430876733087897),(841,954865387798429759),(843,884741),(844,32439351566374),(848,76473450484245342916714665),(850,68726054035529),(852,7181492286),(856,7121298999746992791705),(857,9445818456959310536905),(859,972882533544042632),(866,7583703087),(870,102266796671027),(873,113262516822174),(875,7584178250),(877,59380540481577),(879,99517077930132),(881,1085491219281576092),(891,113262651170966),(893,65289853509024612403929224),(895,126455917600820),(899,7248633924),(903,131945355190313),(914,7181492294),(920,34638576132137),(1022,105565196329015),(1023,105565331554361),(1025,6577430605),(1026,8892344068356080902325),(1029,7382458423),(1030,70126184012814281074090120),(1032,306275564543836180),(1034,1572988),(1038,12214247429),(1041,279253966913945625),(1042,59380205264963),(1043,9445818464106941358256),(1046,68725181472797),(1050,62129789820970),(1053,7248601124),(1054,53881774612516),(1058,113263121064133),(1059,72846082657525256110481568),(1060,3252519),(1061,6912770084),(1062,7584145470),(1063,1139534415280120004),(1064,7969813182946242404488),(1066,9445818439365111021737),(1068,127005875314838),(1069,1135039063399309484),(1072,696325),(1074,68727060881444),(1075,8389484580),(1083,1736709),(1085,1135017065582485542),(1086,1135033558256959558),(1087,7584145478),(1089,1884165),(1090,252231819259576340),(1091,9445746381770938777753),(1092,8892344059559652171936),(1096,8389533756),(1097,60480052543561),(1098,60480321019977),(1099,102265051635863),(1101,9445818460807668277424),(1102,8302007716801951219848),(1104,121510263562434),(1105,1080966173539803194),(1106,8560329682332281020552),(1108,68727060938797),(1110,7181492262),(1111,46733808017433),(1115,7584178244),(1118,7181344845),(1121,837761893560393765),(1122,7583752239),(1123,1564782),(1124,12818718827),(1125,596759038692803501859083255964),(1126,7248633892),(1127,252231819259592723),(1128,1080992566852051016),(1129,6577365042),(1130,6174711828),(1131,6174711876),(1132,50583239802953),(1134,72846082657523057288609985),(1135,270246767524913172),(1137,60480052191267),(1138,414377900465627161),(1139,495452590436704297),(1142,72846082657525255842046111),(1144,8389533788),(1149,12396720983669440315440),(1151,7584178212),(1152,7382818889),(1153,1957950),(1154,1071984270166646959),(1155,8560329681232299581576),(1157,1153027619291398207),(1159,68727060938832),(1160,1135039062929211444),(1161,270248416993779748),(1162,873787398823288983),(1164,15705358435),(1167,106115154305177),(1168,114906549305452),(1171,1135039062929227830),(1172,1080990364607684632),(1173,127006345191593),(1176,7382818854),(1177,9445602263833278390425),(1178,72846562326919315621159088),(1180,1085498367583789254),(1184,12684599404),(1185,8301940162808614428822),(1187,328789163828871193),(1189,100066833662009),(1190,117110941851805),(1193,100067639099449),(1194,105565197238329),(1195,56630352240695),(1196,126458065084500),(1202,16980115562),(1203,7181320242),(1206,32439351566358),(1209,1135039062928982040),(1210,72846562344937564031951017),(1213,72846451511316645086986391),(1214,32439150157865),(1215,62129588101175),(1216,1085496718383702214),(1217,7181156399),(1219,100067638968377),(1220,59378191736873),(1221,270248416993779753),(1222,1053968768722395188),(1223,1085496718383702182),(1226,127558852665547),(1227,382838407678042141),(1228,131957100380271),(1229,59379332751396),(1233,46734747705364),(1234,1080992567657357396),(1237,1835132),(1238,8633977015148269445156),(1239,382846105198862361),(1241,1080992565509873716),(1242,128654940856372),(1244,32989308690473),(1246,107212988154007),(1247,7379454280955094016037),(1249,127558852468905),(1251,8389042221),(1252,8389091373),(1255,123157383282747),(1259,1157564204669861942),(1260,62129588052009),(1263,9297969753449839820898),(1264,123709890928812),(1268,3136216740947416129561),(1270,120960574849045),(1274,68727060471853),(1275,68727060521005),(1276,72846562326909967893078152),(1277,7583785007),(1280,4021750538374968844313),(1282,7584178238),(1284,9298154414233064259749),(1287,463901551501918253),(1288,62129588314185),(1290,19328114721),(1292,116559507513384),(1293,9445746396616023613593),(1295,215509715484744),(1298,9298240005715123470388),(1299,77380144857966262831554733),(1303,14228095060),(1304,1040442578087477443),(1305,5503361059),(1306,9297978767248043507750),(1307,105565331324985),(1308,486421748863377444),(1310,112163139592373),(1311,138554371817629),(1312,117110606307481),(1318,51132458672198),(1320,5704826902),(1324,59380205002793),(1325,72846562344937562890952873),(1327,68726657818665),(1329,1013427025690697876),(1330,563000536661114930),(1333,30790016974895),(1335,68726724976693),(1339,5704917069),(1340,1071970524526592195),(1344,1080992565912174650),(1346,113262651236535),(1347,53881774465077),(1349,132506654793897),(1350,68727060734029),(1351,855784545655709849),(1352,58829576790069),(1353,990909029164458135),(1354,1080963978207559737),(1355,7527140876318724554900),(1360,131957099831388),(1362,8892371081156141301896),(1368,105564391800889),(1369,9445800424966601416864),(1370,7181205540),(1371,1135006073419169829),(1373,138554573111520),(1374,128655746375772),(1375,6863008549516570624054),(1376,1053968767917088808),(1377,563008783870500905),(1379,9445809449759787311264),(1380,105565331456057),(1382,72846562344933714600403120),(1383,112163139526820),(1384,131955623329875),(1385,954862088324022309),(1386,1135039063197188164),(1389,138554573144173),(1390,860289795624386711),(1391,102265185853589),(1392,1135035764393869423),(1393,7859231815839272689813),(1399,131957099831356),(1404,123160067915930),(1406,70126220865768382243831944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2388822 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a022c27b14d5 0x15ac48087e10afe 0xd4c20240138032 0x22f40a9405b8bde) (w 0x1f4c10783810b0e 0x1aec24584a90d0a 0x1a844c5876c813b 0xbdc188843b0f52)) (q (w 0x1e0c04e85e3080a 0x4c3f385ef0016 0x4e00c857f0fc6 0x1db43aa83350cf5) (w 0xb4c16e82df0f2e 0x2c3c182d10026 0x158c00c40138032 0x4e00987e1099e))) (q (q (w 0x117c47284c10ea9 0x2c3c1818f05ba 0x1a143e9831b04e2 0x44c3b6848b0952) (w 0x1f4a04ec0130f8e 0x1d5406387a913d2 0x178c22082f70622 0x1db421e85ef013a)) (q (w 0x1e0c00987c70226 0xdcc168409d8016 0x1f1c21e85ef0032 0x6140a740a18026) (w 0x3dc246848f01b6 0x15ac35d849f11aa 0x2c3c182dd0032 0x2c3c1819f0fa6)))) (q (q (q (w 0x44c3b686b30eaa 0x17bc220809d0fce 0x1f8400987c7087a 0x17dc3d440138142) (w 0x1f9c00587830002 0x4e009848b013a 0x27600985310bb5 0x1722050c5a10abd)) (q (w 0x24c16a829108a2 0x13ac3f081af0b1a 0xb443f189190bba 0x13241e8815f01de) (w 0x2843f3809d0916 0x17bc00985310b42 0x6400587830d76 0x177418280d88027))) (q (q (w 0x2c3c185db13ea 0x4c3f280190ad6 0x2acc46487e2813b 0x1f94257868508de) (w 0x1322050c5ed0026 0x642b580a11242 0x1f9c2f680130fca 0x982050c531013a)) (q (w 0x16342cc82390c26 0x11bc3f189d9140a 0x2c3c180a102ca 0x4c3f280190ad6) (w 0x276298809d0fce 0x166c2f3825b1215 0x642b584c90846 0x2862f680130fca))))) (q (q (q (q (w 0xc6c13688c706b5 0x642b580a10d0a 0x4c00585930bda 0x67c078845a8033) (w 0x59c24584a90fa6 0x28600587830032 0x1ea413e85cb01f1 0x2842f182f70622)) (q (w 0x640b3875505be 0x1f9400587830bda 0x1f9a005c09d0026 0x4c3f2800b00a2) (w 0x4e22685c88017 0x280200cc0550a99 0x181c1db405187f2 0xa2c0f040558252))) (q (q (w 0x1f7c00587b8813b 0x2860fe80a68017 0xe6a05ac5410941 0xa040f040c78a82) (w 0x110c1bd83ca81b3 0x137c31280c081b7 0x139422e40c1811a 0xc1f940eb8b86)) (q (w 0x4a001c1b302e6 0x1eda009c2bd0502 0x175400540f181da 0x3e62e6800a81ef) (w 0x1f3207dc5d10015 0x1e22081c00b0ba2 0x2464291877314b2 0x1f7408288b6821b)))) (q (q (q (w 0xf0a08cc7f90ff6 0x47621a84c307a2 0x49e3fa89570f41 0x4ae23685b1071d) (w 0x24aa098c5d30ef5 0x70c12781f504f2 0x130c2a98662827f 0x1c20f85b713f2)) (q (w 0x43c21e860d0bd2 0x1eec28882690092 0x526244800a8283 0x4fe024850f027d) (w 0x53600085cb0f85 0x5360a685d30f45 0x1ffc2b5801b1331 0x6e168801a829f))) (q (q (w 0x1df40a6814f055d 0x50a0a6c7ff12aa 0x1614091414380be 0x53e28582a08247) (w 0xe420a9ca8507bd 0x8c26f41598042 0xee287803a82d3 0x129205fc01f017d)) (q (w 0x11ec04d416d85c2 0x5ce22485f08137 0x1120bfc50b0371 0xf84005404585a6) (w 0x61624a800a8303 0x2a0c3c4970015 0x127400541978936 0x66e1f4800a8333)))))) (q (q (q (q (q (w 0x1972005c11f0015 0x984132411f8b8a 0x68646987b6833f 0x1f0a0dcc84f06a1) (w 0xa3c43288ff12ca 0x6840a687bd0efa 0x5343de84cf0f82 0x13b414785c88343)) (q (w 0x5343de84cf0efa 0x68423881b906ea 0xb7c3a78481029a 0x1f020d0c7bb0efa) (w 0x5340d087bd10fe 0x6e60e784fa8343 0x13ec26d81cf0af9 0x1ed43e085711126))) (q (q (w 0xb740a687bd0342 0x1ed41ce877d0ffa 0x6860a687bd0342 0x6fe1cb80950489) (w 0x165402a857b0371 0x1d3c0d081bf05ba 0x5343de877d05be 0x1e8a0a6c7bb12aa)) (q (w 0x5043e1800101ee 0x6840a687b50902 0x25543be82df0e9e 0x1d7a0a0c7bb0ffe) (w 0xa3416f85150002 0x261c33d8952829b 0xcac0eb835c8343 0x14fc3af41b984e6)))) (q (q (q (w 0x73e1b385e6837f 0xa0edc23f03fd 0x135c45688e3035a 0x6b6191867a8007) (w 0x77e00485a903c5 0x20320f3c15f05a1 0x1aa0fbc3d5083e 0xf2a0fec187032e)) (q (w 0xb74114420f8852 0xba43ff421f851a 0x544504223930e 0x14741e7814708c6) (w 0x214200ac4810092 0x1ffc0b3889d02aa 0x51e24089530092 0x8961ae85ed0779))) (q (q (w 0x8e62f686850999 0x59c112826d077a 0x7f41e442258902 0x1e6c28781f510a2) (w 0x1240b3889d044a 0x22c42842258902 0x59c02481bd074a 0x17b449382458902)) (q (w 0x59c08880150996 0x1ffc11284810092 0x261c111814712a6 0x7060e08926802b) (w 0x51c21b809f124d 0x254c3ff80150446 0x100c2bb845c844b 0xf4c04583750712))))) (q (q (q (q (w 0x2c4112850f037a 0x27c0e080070222 0x59c1118147086e 0x1ffc24080150862) (w 0x74a045c9530092 0x7040458245075a 0x5421b809f0862 0x254c3ff8223028e)) (q (w 0x32c52884028117 0xe5c1e081f500d6 0x10dc44e80d70222 0x12043ff8167002a) (w 0x141a065c9530092 0x27c06589270a1e 0x1ffc0a38015086e 0x56045822312a6))) (q (q (w 0x204219834101fd 0x1e62040c51104e6 0x1e8200ac987002a 0x2a5407c808b9122) (w 0x172c160409f85ee 0x27a07fc8ff0197 0x254c3ff808704e6 0x17c48185b8810f)) (q (w 0x100c1c083ba828f 0x51c2648a1b0846 0x27c0d082730646 0x10bc4c389530ffe) (w 0x21e043803f002a 0x17bc3d088911529 0xbdc3ff80870bda 0x59c3cc40878f32)))) (q (q (q (w 0x21e4c387ff010e 0x9406880010f1d 0x1e6406181670bde 0x9cc3bc89870f42) (w 0x209a012c9530ffe 0x944eb84a30ac6 0x1ffc4a9859504e6 0x1e6c2678015085e)) (q (w 0x15b41604025810e 0x1e6c00a842f0b96 0x21c0128a950116 0xbdc045402585ee) (w 0x268c14b80fe810f 0x5421784030aee 0x17b40748a1b0ef2 0x1e644c387ff010e))) (q (q (w 0x1904074805a810f 0x1b342e4405b863a 0x286c21a857701a2 0x1f42f781670992) (w 0x30c0b3805b0f42 0x14343cd84cf0f32 0xbdc01280870f3e 0x1de44c389530ffe)) (q (w 0x9cc2608798804b 0x1ffc4c3802512a6 0x22e309819e810f 0x109402c83050bb9) (w 0x5dc2a1819f0b3a 0x179c2ba81290c96 0x271c355895303aa 0x1de400a842f0f42))))))) (q (q (q (q (q (q (w 0x132200ac087152a 0x178c298859d0846 0x221c12d826d0d0a 0x944a980150bda) (w 0x1e640b38087152a 0x166200ac9870ffe 0x96c3d085430bca 0xc8c1ac83550bda)) (q (w 0x2a543cc8167002a 0x261c3ff8025010e 0x9618e8932802b 0x166446282190831) (w 0x221a043c5dd151a 0xb8a04fc26d0462 0x13c2061c78d0d4e 0xdfc32684d50326))) (q (q (w 0x86420c819f0d4a 0x19f4061849081d3 0x4dc35380f50772 0x27dc09840c387ee) (w 0x17742ed85610186 0x541698a950f1a 0x4dc074859d0a62 0x14c40ea85db0bba)) (q (w 0xb4c2ba878d0d4e 0x10bc54a8953002a 0x179c19186568187 0x195a07ac05f10b6) (w 0x13142058569061a 0x179c40583230ef6 0x1e140b380c301ea 0x1ffc4a9801505a6)))) (q (q (q (w 0x100c247808681eb 0x30c07a847d11e2 0x14c40ea878d0f0a 0xb4c3538953152a) (w 0x1b1420c4087802a 0x165c2cc821707ee 0x111446b84f1059e 0x75423e84030702)) (q (w 0x5416986a70a62 0x102c03540c392a6 0x1a142f682390a56 0x30c2e589b281eb) (w 0x59c2f6809f01ea 0xb4c4a98a950ffe 0x1e14043842f002a 0x8e2043c01505a6))) (q (q (w 0x17b404f85650816 0x172c3c281670902 0x5416989530ffe 0x195c2b4409f810e) (w 0x131c2628089086e 0x195c42d40898a1e 0x214435b808900be 0x1e1402481670902)) (q (w 0xb4c043809f1222 0x21e00a87ff12a6 0x266a044c60107dd 0x5ec278409f88d6) (w 0x1c411781f88187 0x92038c0490a22 0x9613986410bd6 0x13c426a821d02b1))))) (q (q (q (q (w 0x250426040f589d2 0x94169878d0f0a 0x1ffc298808704e6 0x964c3801512a6) (w 0x8542f382410835 0x344366877b05da 0x122c1ff848f0956 0x16c3c685dd0bbe)) (q (w 0x6842f781670646 0xb4c35389870ffe 0xb4c3c28403002a 0x13043c2405b802a) (w 0x261c3ff827300b6 0x16e4a9801505a6 0x175c02d80fb1449 0x32a043c01505a6))) (q (q (w 0x178c188877b12fe 0x943ff85ed0d0a 0x21c3c6805b152a 0x1e12012c01505a6) (w 0xd7a02dc01505a6 0x17b4012831b04da 0x254c3ff805b02ce 0xb4c043878d130e)) (q (w 0x243c54a4025802a 0xc8c26281a10846 0x173c3c685e700fa 0x54169880b0ef6) (w 0x16c23e87ff02ce 0x1e3203ec025130e 0x2a544d985cb1122 0x1f603e801505a6)))) (q (q (q (w 0x11f42f78185098d 0x1f43c2808782ce 0x5416989870ffe 0x3ec4d94025804a) (w 0x5416983250bce 0x9cc260805a80fb 0xbdc4c387ff12a6 0x202012c07d004a)) (q (w 0x1dea02dc03b00fe 0x54169802501ee 0x962ba8176802b 0x7bc0f885110099) (w 0x155c08b835e80fb 0x61c0fe8a3d04e2 0x5941a388ca8103 0x3461c48a308197))) (q (q (w 0x4a07fc1bb0c2d 0xe5c09e41179466 0x36613f80d8828f 0x1e4c3cf81a70f39) (w 0x5ee167849282b3 0x64e2e482331079 0x6aa0cfc4d3017d 0x11c408b41a186f6)) (q (w 0x5d60ba81b2822f 0x16403983830125 0x172039c1770252 0x2a443be405d94ee) (w 0x69e3db87bf0f22 0xec20d5c4d10fb1 0x224c3bf41b394d6 0xda0ddc787131a)))))) (q (q (q (q (q (w 0x8cc27641c18b1a 0x62a0e9c28102d2 0x8cc27741ef84a2 0x207435341f18b92) (w 0x8440886a683eb 0x70200fc023003e 0xd3c0924021917a 0x14f40c684ea8047)) (q (w 0xa4c55a412589a2 0x1724140816908ba 0x16342688587056e 0x3ac14f40218042) (w 0x1c1c3fb40bf817e 0xda406f8a5081d7 0x134c096866703c2 0x9ec46988c50b0e))) (q (q (w 0x25b4032802481bf 0x11143c040259016 0xdec0bd88d680cb 0x171414585830442) (w 0x1a4c502417b8c8a 0xbac0ff418d8fb2 0x259c0b7823f0422 0x15bc47f8a05106a)) (q (w 0x1d844d7877e82df 0xfd411441c18e92 0x85613184e88423 0x85e3e6860308a9) (w 0x2812111c18d0fb5 0x324088422585ce 0x11ec1eb411182c2 0x57c19a835c845f)))) (q (q (q (w 0x28640c7845e8463 0xbec29b85f48467 0x13b4489829f06fe 0x4960c784d1024a) (w 0xdc1dc80db0e0d 0x16042ee8867018e 0x1e343a486a70176 0x1e04032813b01f2)) (q (w 0x3e43c689b50f12 0x57c0fe82b8818f 0x168c2e0800704e2 0x142c2f785310246) (w 0xa040b440db887a 0x8e62e480bb04fe 0x177418181f10e8e 0x134452c87771432))) (q (q (w 0x36e0e680db01f2 0x4ec52c85c50b55 0x36c3fc87730c06 0x1f7206dc0f9039a) (w 0x1dac3ec81ab1586 0x3e40e680c701b6 0x9cc28688a481b7 0xc14010821683e3)) (q (w 0x4ec34b82110bba 0x1dac52f87d88043 0x7c401580c70042 0x8607c80db009a) (w 0x72427f80390591 0x263c4828a85074a 0x15fc28581c71272 0x142404c862a818f))))) (q (q (q (q (w 0xe041cb839902e6 0x1d840e0823d0cbe 0xac3c087490efe 0x774094409981f2) (w 0x271c029818f006e 0x84400e82330976 0x36e07c802b06c6 0x271c0f9804103bd)) (q (w 0x1dac3a98ad30f8a 0xac00e809901b6 0xc242bf8211018e 0x8607c85950042) (w 0x17bc13982310035 0x111426882388057 0x271c3a787bf115e 0x2663be87b7102a))) (q (q (w 0xe416483370f45 0x24141d281c909fe 0x15fc2858939131e 0xc2440a800101b6) (w 0x843db80990efa 0x84c00285268043 0xa1c14283b90bf2 0x177446984790506)) (q (w 0x4ec06e85810176 0x1e043a480650ef2 0x1e3435389b50f12 0x83433f400581f2) (w 0x26607c87a103a2 0xadc22e811f0471 0x1d2a030c0bd00c2 0xdc030875b1522)))) (q (q (q (w 0xc0c18282bf091a 0x4ec00a85dd03ea 0x3b40d340998132 0x29643b58a6f0f4e) (w 0x1f640d587dd0a72 0x3ec07c80050132 0x17e2002c4f30042 0x3e43c6813b136a)) (q (w 0x18603080368043 0x1dac53780f10f4d 0x1f7409d81ab14b2 0xc43be409981f2) (w 0x8415f877f0916 0x8600280f90f1a 0xf1422b813711bd 0x14f413f84f909da))) (q (q (w 0x2adc52c89670a76 0x2ee07c86cf0eee 0x3e454381cd0f41 0x4140c987d081b7) (w 0x2ee07c80bb01b6 0x1f0c00a802b043d 0x74410680f90176 0x2ee07c80210ff2)) (q (w 0xc43df8a5f0ecd 0x69a06dc2bf0916 0x2541d3803b039a 0x48201dc00501b6) (w 0x36e09d89ad137e 0x177454783370329 0x3760e1802b0036 0x177417b8171034d)))))))) (q (q (q (q (q (q (q (w 0xec06d80dd0276 0x2ec09d8021000a 0x5a4213400581f6 0xd8c0f98559006e) (w 0x860c78587138e 0xee04c80010765 0x1404cc7dd0f02 0xe6c41d400581f2)) (q (w 0x1a9c32f84e10a9e 0x143c380f90f1a 0x11c50a80fc8177 0x36411086370c12) (w 0xa040e5837b0316 0x133c2e488d504fe 0x8343fa82df017a 0x11e07c86cf0ebe))) (q (q (w 0xdc15b81d30b91 0x2f64e383630b1e 0x14c53280610eb1 0x2f42e185c5099e) (w 0x1864e383630b0e 0x18416f84e10eb1 0x11c1b18883138e 0x11e1d780bb000a)) (q (w 0x1b3c3bb8ab703dd 0x252030c0f9099e 0x9ec03081d5028e 0x11c05d85870b92) (w 0x143fa84cf041a 0x17c089406181f2 0x36e10f81710062 0x11c05d80610f86)))) (q (q (q (w 0x18c3de406181f2 0x1dc4288804903ee 0x2f206ec481087a 0x220c01080dd099e) (w 0x161c05e40218b0e 0x36e06d814081bb 0x36c002802100c1 0x64a010c0bb008e)) (q (w 0x1f4408287f5099e 0x1812023c0f9041a 0x123405b81930742 0xe041b188d91346) (w 0x18636187cb088a 0x220c05e84451465 0x11e0238061099e 0x1600280bb0042))) (q (q (w 0x112c0c782dd0011 0xaf42708479027a 0x1724519827b0502 0x1f72004c097138e) (w 0x863c080f90076 0x3b410f4005800a 0x271c1b181d28077 0xaf2030c5870b92)) (q (w 0x1c9445686a90486 0x1c61398070816f 0x171c2e280610fdd 0x186002878501f2) (w 0x14e2698053017d 0x14a05dc0051355 0x234c029c5c309aa 0x1e1403080bb138e))))) (q (q (q (q (w 0x143ea4061800a 0x79400440bb80c2 0x73435f87e9099e 0x143c28015043e) (w 0x2600289ab0176 0x372029c5c500a5 0x14e4e38053003e 0x70c00d8335151d)) (q (w 0x87c02381f1009a 0x1eec00a80090f0a 0x1eea004c00500c2 0x43d380bb0076) (w 0x1400487810fba 0x1c402d400581f2 0xb8c0984009839a 0x1a9c3c6816f0f12))) (q (q (w 0x19cc47d401b81f2 0x177431781290432 0x19400d403b918a 0x169200dc0050f16) (w 0x8340b787f9039a 0x14c07c80050ff6 0x1fec06f87a080b7 0x16c02980f910c2)) (q (w 0x6c00283af09e6 0x540e6821e80b7 0x17412e862e80c3 0x6c030805a80bb) (w 0x3e407d811880b7 0x16c00d805300c3 0x151c0cf4065800a 0x268c0c98a330a8a)))) (q (q (q (w 0x4143fd820d013e 0x30a038c0f90fa2 0x1c400088a30c3a 0x19400a821f0106) (w 0x16e02d801b000a 0x1cc011899709e9 0x179c2678191012e 0xb343fd87f51262)) (q (w 0x8e02980f91106 0x58c03581450a25 0xf3c2188437000e 0x12c422e839706ea) (w 0xf3406b80b1088a 0x59c0ad89430092 0x87c16f89730902 0x1402d801b002a))) (q (q (w 0x16c00d802301f2 0x11c00d4023800a 0x1f0c011c02300b6 0x504029404781f2) (w 0x6e011801b008e 0x82011c0f906a1 0x864d5801b8036 0x8400d80530f09)) (q (w 0x20c00087aa808f 0x11c3dd8015043e 0x26400d87850042 0x3e455d402181f2) (w 0x14010801b008f 0x6e07d813a800b 0x1a010c0f90f1a 0xb440a7893504d6)))))) (q (q (q (q (q (w 0x11ec01888ed0096 0x87412540318a16 0x14e09b84eb1006 0x121c255810f000d) (w 0x16e2f7816708fa 0x19602980fb1369 0xc940d940718bba 0x14227806480e7)) (q (w 0x1e342ee85db0d4e 0x8ba010c02101f2 0x1722032c50b087a 0x10406c81c5024a) (w 0xfc03287d106ee 0x194427681e306ea 0xf94067808d09a2 0xfe07c87fb089e))) (q (q (w 0xc421e805713c1 0x18fa02bc5ef0a16 0x2c405c875f08fa 0x202c3d9406581f2) (w 0x17042b582d10236 0x9cc28685ef12ea 0x15fc4ba409981f2 0x27e28685310276)) (q (w 0x4ba05cc4f70f61 0x1943af88df0082 0x10607c818500b6 0x1e841b281331109) (w 0xfa020c0f90082 0xfe4a3821b00a2 0x232028c1851435 0x28e40f0837f0432)))) (q (q (q (w 0x2cc01f80e11312 0x21c3af81bf128e 0x2adc3e883770082 0x614018804f0eee) (w 0x40a01fc0f9003e 0x3ec09040418966 0x1042ee82d506fe 0x6c2ed89c7003e)) (q (w 0x6142278031007e 0x3dc230401f800a 0xe8a00fc021003e 0x230a01fc0f9139e) (w 0x27b414f404181ee 0x13c427583750b8a 0x6c2ed848b0082 0x273c010803f000a))) (q (q (w 0x3ec3fb401f803e 0x28d40d682ba807f 0x190a020c0f90f42 0x10407081b500de) (w 0x1e8413d81d509e6 0x264298804501f2 0x3e43fd8a8b0f42 0x13d446782148083)) (q (w 0x16e34b83b102ee 0x16c02280f7157d 0x13c40c181eb0346 0x177425982d507f6) (w 0x176c0008697138e 0x2a2c04f84f3089e 0xc9a032c041000a 0x6240ed406f8002))))) (q (q (q (q (w 0x21e26884ef0a4e 0x106032806f0081 0x196010801f1356 0x21c046c0fb0fd5) (w 0x9ec00487571046 0x16a004ca8b0f32 0x29343f58397036e 0xfec00487c90966)) (q (w 0x1e6416a804507e2 0x7d42798005089e 0x17742ed89c71516 0x1bc02080010036) (w 0x2600f802100ca 0x119200fc0f90f86 0x52407d899507d6 0x1060c284c50272))) (q (q (w 0x3dc01080010f45 0xfba004c009003e 0x1b5c502823f0a92 0x16543fc8ad5046a) (w 0x2400fc0fb01f2 0xb541fd8120808b 0x2b6c57782bf0d2e 0x27d42ca8005089e)) (q (w 0x2401080fb01f2 0x15d4045405b808a 0xb541fb890f0b3a 0x23c434b89f515de) (w 0x3e42ca8adb03aa 0x240108005089e 0x2607d805b008a 0x132a022c2fb1371)))) (q (q (q (w 0x8ac2df82d102be 0x10f4018805713c2 0x13d2018c47b0a16 0x2b842f388e70e62) (w 0x3e43fa84cf012e 0x1144be83e480af 0x165428280f90d9e 0x2adc42583fd0f1a)) (q (w 0x3e428d87f50eee 0x213447384f4808b 0x1143fd870f059a 0x1e344ef809700ae) (w 0x243fa84cf0eee 0xb9c0ff404581f2 0x69436d85dd0bce 0x2634498810d0352))) (q (q (w 0x4ec00487870ec2 0x1a8c259877280af 0x15c09d891914b2 0x1140048005089e) (w 0x19c41b58220808b 0xa2c15e810102ee 0x3ec02240578b8e 0x21240018012808b)) (q (w 0x804179863b025a 0x1fd43678ae10ff2 0x23b4200400381f2 0x242009c47b00c6) (w 0x283c2a8405b8bca 0x62407084ed07fa 0x212402d857d02ea 0x40409680550d06))))))) (q (q (q (q (q (q (w 0x21ec1b787d110fa 0x7542ca81850026 0x146c3fa84cf012e 0x45c43f401381f2) (w 0xc36780130ff6 0x7543fa84cf012e 0x114002881501f2 0xe07c80090f1a)) (q (w 0x1e1c009c4b30fe1 0x24002844f0d86 0xca42ee40458006 0x176c441883b1006) (w 0x2464002844f008a 0x3ec001813b0012 0x177410e84ea8007 0xc4d540458a9e))) (q (q (w 0x12cc16287aa80ab 0xc0028001089e 0x15401080091106 0x2607c85608007) (w 0x12e2010c0f90acd 0x3e43e8405581f2 0x19607c87f480b7 0x1e32037c0f90ebd)) (q (w 0x3e43d0408781f2 0x24607c87f88117 0x28fa04bc0f90d9d 0x3e418f409981f2) (w 0x2ce07c8ada813f 0x34a05dc0f915c1 0x3e448840bd81f2 0x30e07c863c817f)))) (q (q (q (w 0x1882067c0f910f9 0x3e40e840d381f2 0x36e07c820c81b3 0xb3206ec0f90a59) (w 0x3e450440df81f2 0x3b607c824881c3 0x8d2072c0f901c9 0x3e41b740f181f2)) (q (w 0x40607c812681fb 0xd7207cc0f90299 0x40e2f784ab150a 0x16c05d88950121) (w 0x3dc3d540bb80ca 0x4163c289ab0002 0x2b1c266805f1599 0x2a1421a800508fa))) (q (q (w 0x5433d860b02ce 0x17e2f782730006 0x1bc07c84b30665 0x1422782df0d3e) (w 0xc10f814100be 0x144002405f820a 0x6ea028c1050bde 0x1bfc0c286b301f6)) (q (w 0x5042f7805f000a 0x1e1202fc003020a 0x17c00a8a8b043e 0x1441fa40f98006) (w 0xc00a802b0452 0xc0a080f900be 0x12cc00080b88057 0x1e2c3658005089e))))) (q (q (q (q (w 0x2fc001839f0056 0x1b0c00940518056 0x1e1c00280fb089e 0x11c4067401380a2) (w 0xac06f85c900a3 0x194267808704fa 0x3dc00985910026 0x17e00087b08027)) (q (w 0x2bbc3d7829511fd 0x17c07d802b0002 0xac009821f0106 0x1472000c003002a) (w 0x1c447840138862 0xac3c586a70a86 0x60008005089e 0x4002c01f046d))) (q (q (w 0x50400140018056 0xe14680018002 0x5600080850bc1 0x7e07d83610001) (w 0xdec01b84d9041d 0x1774049830105aa 0x6c26780450bb6 0x4ec20085bc8037)) (q (w 0x17bc118802b8a62 0xaa02fc0010c22 0x9cc071808106e6 0xae00085ef0276) (w 0x6a014c0290fa9 0x6e4418015035e 0x404280fb0fe1 0x11ec14c401b8036)))) (q (q (q (w 0x423d801880e3 0x3ec35980ba8033 0x272040c1850bde 0x127c02885c90886) (w 0x4b404b808101be 0x133c4d5859107b2 0x15a028c01b00ca 0x160c1ec80b70342)) (q (w 0x172422184cf0516 0x14451780db00af 0x1942678591012e 0x6c40a40518036) (w 0x12ac542401b80a2 0x19c0b2819702a2 0x1e72033c0010bde 0x179c4058259016a))) (q (q (w 0x1fc04781488103 0x404287ae8107 0x29041168a62810b 0x21e00080cd0c2a) (w 0x24e0ce82270159 0xdc44e182a9038e 0x276000817f0a16 0x14c409d857f0969)) (q (w 0xbdc51e85dd0872 0x276000850b013a 0x1d5c06a801b0f32 0x6c04e80110f56) (w 0x3543cc409d8002 0x1eea056c7ab0eae 0xe4c091409d813a 0x5fc05482a90dee)))))) (q (q (q (q (q (w 0xbdc000850b06e2 0xc4063813b0bba 0x27400d85ef039a 0xc403c8112816b) (w 0x79c44440318002 0x57c15c40b780c6 0x103c57e40b98bde 0x9ac138806b000e)) (q (w 0xb441a589350132 0x12c05c80998a16 0x177424582f7016e 0xc407d813b057e) (w 0x27405a80110bde 0x28205ac0010036 0xbfc3db862f0af2 0x177409b88770f46))) (q (q (w 0xb4452d80068143 0x6143458040817f 0x421e850b08f6 0x10600d809d016a) (w 0xe9405f80c50211 0x12404a8907029e 0x421e850b0902 0x2d402080a0812b)) (q (w 0x3ec09d87bf157a 0x103c0104041816a 0x1204024826f07ae 0x2bba010c001087a) (w 0xbdc18a807505de 0x247c0138a410c2a 0x1260008153074e 0x4c3f689fb0051)))) (q (q (q (w 0x122c042869705fe 0x12409d8aef0bb6 0x4400d81530082 0xea009c0fb0002) (w 0x228c3c785810cbe 0x1041d787b10f4e 0x1d7406a879e8053 0x1e5406a87528077)) (q (w 0x104a01dc03b05c6 0x6041c6842b0332 0x12600082c300f6 0xaa400c819b0125) (w 0x1dc17b848b01a2 0x12436f8aef0bb6 0x4ec00980410c8e 0x12600080fb0036))) (q (q (w 0x22dc3ad80d50f39 0x11941ba8a8101d6 0x124056847b030a 0x3ec09d80130082) (w 0x1fac11280a28093 0x1d657787ab0fda 0x259c221828b02d1 0x1f6c56887f701d6)) (q (w 0x1f6402e87728127 0x281417380a6813b 0xbfc09b809d0ade 0x21417f8093013b) (w 0xafc5778137039a 0x4c00e83af0276 0x6c02080fb0092 0x7401d80288143))))) (q (q (q (q (w 0x12400980a10082 0x10407d80088027 0x22dc07540098026 0x1eec23d846506ea) (w 0x122c07d813b0f7e 0x4e02080090d0e 0x7602080090f81 0x243d140298a86)) (q (w 0x1d9c02e87b68077 0x4dc1d7803b05fe 0x7400485db0bba 0x6c0e680290d2e) (w 0x2600481790026 0x1e7c009c28300e5 0x961418024803b 0x7600e82e30f2a))) (q (q (w 0x2a34014c38101e9 0x4dc3d887a50f4e 0x228c00185db0bba 0x1dc1f3852e8077) (w 0x289c36f820500d6 0xb430886470b46 0x44a6857f0bde 0x16ec20b89808083)) (q (w 0x143413989750642 0x185407f40498afe 0xf8c297817d040a 0xcac03d858900d2) (w 0x17600080790586 0x1eba039c5430d2d 0x1a6403640a190ce 0x68c0c180fb0142)))) (q (q (q (w 0x9cc0f88aa503f2 0x24026801b0a1a 0x1d6c11d877280db 0x2c443380a18f9a) (w 0x415482ab0306 0x4e009879c8147 0x20601b83670101 0x4c053c4d100a5)) (q (w 0x4ec34b801b09e6 0x290403640ad81f6 0x3ec09d85dd05ee 0x2904051406d8002) (w 0x2b42ed40b58002 0x2d4056c0fb0276 0x113c2ee808505ee 0x2fe00480fb0276))) (q (q (w 0x14a036c59500da 0x1f243f584d10bf2 0x34609d85dd0d2e 0x1b8a075c1350001) (w 0x55408388dd0192 0x9c42558359000e 0x17bc260816704d6 0x3c04040f98002)) (q (w 0x3440758013015a 0xcc245859509e6 0xbfc18086970036 0x3ec042813b0bba) (w 0x29a007c06d0012 0x1efc15f8697089e 0x3c07d813b0bba 0x1ed415a87b68027))))))))) (q (q (q (q (q (q (q (w 0x4c019c13b0f7e 0x3e07d8009001e 0x9d2009c07b0001 0x4c05a80bf004a) (w 0x176c16a83ed07f6 0xbfc09d869705ee 0x3ec0048aef010a 0xa2009c44f001e)) (q (w 0x4ec4d288d1047a 0x5ac0ac40258006 0x754012880b0bce 0x52456f82aa8053) (w 0x40a9891f132a 0xb2446480a080db 0xaa405480b10306 0xdc403680010556))) (q (q (w 0x88c508801c80db 0x1464049809d00da 0xbdc00d84f30052 0x1a5c2ed848b026e) (w 0x2bbc04282ff0276 0x3c07d80130012 0x22a428185968027 0xcc3e0856f089e)) (q (w 0x4dc34b80130f7e 0x240078aef0bb6 0x26ac004c0fb0276 0x4e2f78030801f) (w 0x73a00ec01b001e 0x1bda01bc03704b2 0x5b406b81570956 0xde436f80b101ba)))) (q (q (q (w 0x17bc02d8a8b0c8e 0x4016806f030a 0x16c06a808a80b7 0x6c007802d00de) (w 0x4004801d0b22 0x97c4c18176801f 0x36c469828902f6 0x25c07d809101b2)) (q (w 0x240078591145e 0x240028009102a 0x281417585c8800b 0x8dc04880d901e2) (w 0x1dbc17087568013 0x1e6416c8756801f 0x1dbc16b8798803b 0x1b64e484e080b7))) (q (q (w 0x2063a682d90f1d 0x7b2049c5ad0001 0x6040a480ab112e 0x19c13981030126) (w 0xb643a940938002 0x2564029409d8f2a 0x80c1ab40a19106 0x61c51e40a78b7e)) (q (w 0x9cc0b381710206 0x20ec3d640a98002 0x177416a82ff043a 0x1ec1f688830bb6) (w 0x4139805f089e 0x177417b80a6815b 0xd0c04981b8814f 0x9cc08180a90bde))))) (q (q (q (q (w 0x21540498a848163 0x24e05485ef0162 0x15ac04988c70285 0x24e2f780630226) (w 0x24c2ed848b11b9 0x9cc02f8611015a 0x2372049c01f0002 0x5c451e81870876)) (q (w 0x24c00f8011005a 0x13401540a98002 0x13aa015c5310226 0x1f406581831232) (w 0x82419f86d304ae 0xbdc444885502be 0x17bc02680e30bba 0x2a4015809304e6))) (q (q (w 0x75a03ec001003e 0x7ec444820904ae 0x29a049c001147a 0xac03e843d0a22) (w 0x9cc00f85ef0152 0x28f413884c08057 0x59c264818703fa 0x1f600086110bde)) (q (w 0x1194234838d15c5 0x40c2847b0032 0xb8414580c08153 0x2b0402285c90886) (w 0x179c08e8919010a 0x13642468323150a 0x4dc17b80a106ae 0x8c42ed85dd0916)))) (q (q (q (w 0x220c2f7800500be 0xed2022c0030152 0x6040a480830156 0xae405c834d000e) (w 0x9ac13881fd00d6 0x403e80670bde 0x7c0548045000f 0x14c2ee40458056)) (q (w 0x3ec0768919057e 0x14441844f00fa 0x145c02f80a680d7 0x1c00086110bde) (w 0xac00f804500d6 0x3e440288dc800f 0x4016827103fa 0x130423b835c808b))) (q (q (w 0x59c022c04f008a 0x14003894b0022 0x4015801f0bde 0x1f4015c9ab000f) (w 0xb406d810080bf 0x1c2c8805f1356 0x1c4000405f8002 0xa2c144808880d7)) (q (w 0x20942e484e90a42 0x1ac51780db099e 0x14c42b584010122 0x17bc118811300c6) (w 0x9cc2c880970056 0xb841bc82d90116 0x194002805f00de 0x3bc2de406b800e)))))) (q (q (q (q (q (w 0x184403380bb0802 0x413985ef0462 0xde4045806b0056 0x17c03782e105b2) (w 0xca003c005000e 0x5c095402b81f6 0x38404f80cd0dbe 0x145588a410c2a)) (q (w 0xf400040178002 0x1e0038815000e 0x1ba019c2f10001 0x177201ec37905c2) (w 0x1074165897b01ca 0x1b7c17b830f0392 0x247c0668a410c2a 0x4545894d02a6))) (q (q (w 0x144d58a8b001e 0x15457c405f800e 0x2b7c1d4819b14f2 0x54c36f8001018a) (w 0x1560008111123e 0x2be4033c0fb0b65 0x247c02a841d011e 0x120c08881530b0a)) (q (w 0x4545817f009e 0x14007805f000e 0x1564d580071516 0xf407289410145) (w 0x17c077804080bf 0x2a2c009802d129a 0x4003800500aa 0x10603e80548027)))) (q (q (q (w 0xe41c383a50361 0x1fc19a86f702a2 0xe600080c70132 0xf401c806701d5) (w 0x2a2c02086470096 0x4c003800500aa 0x140201cc7bb0027 0x42c06283a51206)) (q (w 0xf7c0ae80e70646 0x12040e3811506e2 0x205401580010a16 0x2a2c01c8ab1010e) (w 0x4e0028013000e 0xe600081bd0689 0x10604582d900dd 0x1561bc82d70115))) (q (q (w 0x4c00280110039 0x101c0f4406b8002 0xc5a037c0010812 0x2a5c21f81610412) (w 0x1be00080cd00de 0x451e88c70d61 0x245400580ae80e3 0x7a2005c001019a)) (q (w 0x4005838b0332 0x16ec2b582d100e2 0x9cc286807900de 0x4c003806b0072) (w 0x162c56e400b8002 0x3240b083170216 0x9cc286804901de 0xd844d540398002))))) (q (q (q (q (w 0x2c24180390002 0x2e003806b0026 0x7201cc2d90f25 0x2e00280130016) (w 0x28f421d889b11b9 0x1434013802d02e2 0x7600085ef04e6 0x28f420880b905a1)) (q (w 0x2dc08980630062 0x211a016c0010bde 0x1e4208815f090a 0x16fc2e082d10126) (w 0x74016804d01c6 0x1434139800b0bde 0x2e0008013000e 0x2c009805b0009))) (q (q (w 0x59c2f78044803b 0x2c4a58011003a 0x2e0008013000a 0x3bc010401d8f76) (w 0x4286814b012a 0x28dc40a80330056 0x4c003801d1592 0x11c003c0050016)) (q (w 0x1fb4502808c8017 0x2c003892b0646 0x4e07d80748017 0x2c07d800705b5) (w 0x37c07e80ce8017 0x14c577401d80ca 0x3ec48c80b31542 0x740038883089e)))) (q (q (q (w 0x253403d80690136 0x7600080070016 0x220c171806d0fe5 0x133c02b40218cbe) (w 0x220c222802100ca 0x1c2d3801d017a 0x860408004803b 0xbdc0c185dd0185)) (q (w 0x2cc10582ab055a 0xcc02e80ff137a 0xcd442c800b000e 0xb6000801d1256) (w 0x2bbc4d2848f0051 0xc8c2f380fb057e 0x73449581d50076 0x18400e8007005a))) (q (q (w 0x74003802d039a 0x92c1f6807a805b 0x177418082ff0d2e 0x84152854311e2) (w 0x1422780330082 0x4016800b000e 0x3ec0148aee8017 0xec00e87db105a)) (q (w 0x2c013800703aa 0x94405401d8002 0x6340ac8aef105a 0x75401d801d01f6) (w 0x1c013800b005a 0x20b4021401d8002 0x1f6c1c0823d1392 0x140c2ce40258f9e))))))) (q (q (q (q (q (w 0x150c2ee830101d2 0x27ec4fb80d30f8a 0x20b420d40298006 0x27dc4fd8029151a) (w 0xec012c877004a 0x740304029800e 0x400380270016 0xe0401c800c803b)) (q (w 0x1774247848d01ea 0x274020854311e2 0x1672001c003054a 0x27ec20c8059143e) (w 0x123c24682ff0d2e 0x150c47883af0bba 0x27401082a50006 0xb4005801d0082))) (q (q (w 0xe003800503aa 0x26aa005c02f0001 0x294000400d803e 0xc005804f001a) (w 0x24a417080348017 0x12fc13b400d807a 0x2b3c1d286fb097a 0x6404d84a7062a)) (q (w 0x66000894d08f6 0x1dc00c80fb00bd 0x3400786470dbe 0x2c4a5804b000e) (w 0x2e0008003000a 0x364d580070025 0x2332007c0670989 0x1f644d285f303b2)))) (q (q (q (w 0x3a009c76b0a86 0x3e0b384810862 0x4e3ed80fb0025 0x8f44e48037007d) (w 0x21dc3d887cf105a 0x5200cc00b000e 0x4c00c801d85c6 0x1440028153001e)) (q (w 0x34003800310ee 0x3ec004400d8016 0x2c006859101b6 0xb8c3cf4009800e) (w 0x9416b87950d56 0x241ca80550022 0xc005800501e6 0x1dd2004c001000e))) (q (q (w 0x4a006c75d05c2 0x54006887705c6 0x1c0028009007a 0x2a4a001c00b0006) (w 0x430a8a4101c2 0x2054001802a8013 0x81c28488450012 0x70c4958859067a)) (q (w 0xc003801b027e 0xc17887ba8013 0xb8c3db40018002 0x1f043c880730cda) (w 0x140018815000e 0x205407981d50052 0x600080030012 0x5544de83ab0a11))))) (q (w 0x21640e6833d040e 0x1c01181c31256 0x140018001146e 0x72000c003002e) (w 0x1edc3e0881510ee 0x3dc00380030002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h32 h43 h44 h47 h50 h52 h58 h59 h60 h61 h63 h64 h92 h107 h114 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2388822 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1027 u5 5),(R u70 Z1935 70),Z3325⟩,⟨(R u71 Z313 71),(R u57 Z1226 57),Z2267,Z3756⟩,⟨Z557,Z1491,(R (R Z2641 u113 113) u123 123),Z3967⟩,⟨(R (R Z840 u89 89) u113 113),(R u50 Z1707 50),Z2835,Z4052⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u6 Z1077 6),(R Z2005 u111 111),Z3390⟩,⟨(R u1 Z379 1),(R (R Z1294 u58 58) u154 154),Z2362,Z3904⟩,⟨(R Z627 u69 69),Z1532,(R (R Z2721 u61 61) u181 181),Z3988⟩,⟨(R Z897 u114 114),(R Z1769 u39 39),Z2888,Z4075⟩⟩,⟨⟨Z161,(R u7 Z1126 7),Z2061,Z3501⟩,⟨Z442,(R (R Z1347 u59 59) u155 155),Z2479,(R Z3924 u48 48)⟩,⟨(R u70 Z673 70),Z1615,Z2762,Z4008⟩,⟨Z931,Z1831,Z2911,(R Z4098 u32 32)⟩⟩,⟨⟨(R u70 Z274 70),(R Z1184 u32 32),Z2158,Z3635⟩,⟨(R Z495 u15 15),(R u60 Z1395 60),(R u50 Z2547 50),Z3947⟩,⟨Z777,(R u1 Z1644 1),(R Z2800 u114 114),Z4032⟩,⟨(R (R Z976 u52 52) u148 148),Z1880,(R u125 Z3187 125),(R Z4134 u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1054 u69 69),(R u70 Z1946 70),Z3352⟩,⟨(R u7 (R u6 Z317 6) 7),(R u57 Z1234 57),(R (R Z2324 u105 105) u111 111),Z3854⟩,⟨Z575,(R Z1505 u32 32),(R (R Z2646 u113 113) u123 123),Z3971⟩,⟨(R u50 Z854 50),Z1721,Z2844,Z4058⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u70 Z1097 70),(R (R Z2035 u39 39) u48 48),Z3422⟩,⟨(R u65 Z396 65),(R (R (R Z1317 u89 89) u92 92) u122 122),Z2367,Z3908⟩,⟨(R u6 Z641 6),(R u63 Z1552 63),(R (R Z2726 u61 61) u181 181),Z3992⟩,⟨Z905,Z1784,Z2895,(R Z4081 u45 45)⟩⟩,⟨⟨Z187,(R u71 Z1139 71),(R u57 Z2074 57),Z3524⟩,⟨Z459,(R (R (R Z1371 u89 89) u92 92) u123 123),(R Z2485 u111 111),Z3930⟩,⟨(R u70 Z679 70),Z1622,Z2767,Z4016⟩,⟨Z939,Z1841,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z4105 u48 48)⟩⟩,⟨⟨(R u70 Z279 70),Z1196,(R (R Z2166 u105 105) u122 122),Z3651⟩,⟨Z512,Z1433,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3951⟩,⟨Z786,(R u1 Z1656 1),(R Z2805 u114 114),Z4036⟩,⟨Z984,Z1889,Z3304,(R Z4141 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u6 Z1063 6),(R u70 Z1951 70),Z3376⟩,⟨(R u71 (R u70 Z343 70) 71),Z1274,(R (R Z2351 u45 45) u48 48),Z3896⟩,⟨(R Z579 u92 92),Z1511,Z2692,Z3979⟩,⟨(R u50 Z863 50),(R Z1743 u114 114),(R Z2856 u127 127),(R Z4064 u32 32)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u70 Z1103 70),Z2042,Z3446⟩,⟨Z421,(R (R Z1321 u92 92) u122 122),Z2376,Z3912⟩,⟨(R u6 Z648 6),Z1563,Z2753,(R Z3998 u45 45)⟩,⟨Z916,Z1803,Z2902,Z4086⟩⟩,⟨⟨(R u6 Z255 6),(R u71 Z1150 71),Z2122,Z3550⟩,⟨Z468,Z1378,(R u57 (R u50 Z2493 50) 57),Z3936⟩,⟨(R u71 Z723 71),Z1629,Z2777,Z4020⟩,⟨Z948,Z1848,(R u125 (R u121 Z3148 121) 125),Z4111⟩⟩,⟨⟨(R u71 Z301 71),Z1204,(R u47 (R u43 Z2181 43) 47),Z3670⟩,⟨(R Z526 u107 107),(R (R Z1453 u61 61) u157 157),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3955⟩,⟨(R u1 Z800 1),(R u65 Z1679 65),(R u63 Z2811 63),Z4042⟩,⟨(R Z999 u92 92),(R u6 Z1914 6),(R (R Z3311 u124 124) u127 127),Z4153⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u6 Z1071 6),(R u71 Z1994 71),Z3384⟩,⟨(R u1 Z370 1),Z1286,Z2358,Z3900⟩,⟨(R (R (R Z604 u5 5) u15 15) u45 45),Z1520,(R (R Z2699 u114 114) u124 124),Z3984⟩,⟨Z876,(R u43 Z1748 43),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4069 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1118 7),Z2049,Z3472⟩,⟨Z433,Z1339,Z2381,Z3918⟩,⟨(R u70 Z661 70),(R Z1582 u127 127),(R u50 Z2758 50),Z4004⟩,⟨Z925,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2907,(R (R Z4093 u32 32) u45 45)⟩⟩,⟨⟨(R u6 Z261 6),Z1158,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3610⟩,⟨Z477,(R u60 Z1385 60),(R u57 Z2502 57),Z3943⟩,⟨(R (R (R Z763 u15 15) u32 32) u48 48),(R Z1636 u92 92),Z2787,Z4026⟩,⟨Z962,Z1852,Z3178,Z4118⟩⟩,⟨⟨(R u71 Z309 71),Z1213,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3742⟩,⟨(R (R Z551 u44 44) u140 140),Z1486,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3961 u45 45)⟩,⟨(R Z814 u145 145),Z1698,(R u63 Z2821 63),Z4048⟩,⟨(R Z1003 u92 92),(R u6 Z1921 6),Z3318,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1028 u5 5),(R u70 Z1938 70),Z3327⟩,⟨(R u71 (R Z314 u69 69) 71),(R u57 Z1229 57),(R (R Z2270 u107 107) u124 124),Z3817⟩,⟨Z560,Z1499,(R (R Z2642 u113 113) u123 123),Z3968⟩,⟨Z845,(R u50 Z1710 50),Z2836,(R Z4054 u45 45)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u70 Z1086 70),Z2011,Z3412⟩,⟨(R u1 Z383 1),(R (R Z1295 u58 58) u154 154),Z2363,Z3905⟩,⟨(R Z628 u69 69),Z1534,(R (R Z2722 u61 61) u181 181),(R Z3989 u32 32)⟩,⟨Z898,Z1773,Z2890,(R Z4077 u32 32)⟩⟩,⟨⟨Z162,(R u7 Z1127 7),Z2063,Z3505⟩,⟨Z443,(R (R Z1348 u59 59) u155 155),(R Z2482 u111 111),Z3927⟩,⟨(R u70 Z674 70),Z1616,(R u50 Z2764 50),Z4011⟩,⟨Z933,Z1833,(R u57 Z2926 57),(R Z4100 u32 32)⟩⟩,⟨⟨(R u70 Z275 70),(R Z1187 u32 32),Z2161,Z3641⟩,⟨Z501,(R Z1396 u32 32),(R u50 Z2548 50),Z3948⟩,⟨Z778,(R u1 Z1647 1),(R Z2801 u114 114),Z4033⟩,⟨(R (R Z977 u52 52) u148 148),Z1881,(R Z3210 u122 122),(R Z4135 u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1055 u69 69),(R u70 Z1947 70),Z3372⟩,⟨(R u7 (R u6 Z318 6) 7),(R u57 Z1235 57),Z2329,Z3866⟩,⟨(R Z576 u92 92),Z1508,Z2679,Z3972⟩,⟨Z856,Z1724,Z2845,Z4059⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u70 Z1099 70),Z2038,Z3427⟩,⟨(R u65 Z399 65),(R (R (R Z1318 u89 89) u92 92) u122 122),Z2368,Z3909⟩,⟨(R u6 Z642 6),(R (R Z1555 u15 15) u32 32),(R u125 Z2728 125),Z3993⟩,⟨Z907,(R Z1794 u107 107),Z2896,(R Z4082 u48 48)⟩⟩,⟨⟨Z188,(R u71 Z1142 71),(R u57 (R u43 Z2078 43) 57),Z3545⟩,⟨Z460,(R (R (R Z1372 u89 89) u92 92) u123 123),(R Z2486 u111 111),Z3931⟩,⟨(R u71 Z714 71),Z1623,Z2768,Z4017⟩,⟨Z942,Z1844,(R u125 (R u121 Z3136 121) 125),Z4107⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1198,(R (R Z2167 u105 105) u122 122),Z3661⟩,⟨(R Z522 u107 107),Z1439,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3952⟩,⟨Z787,(R Z1661 u161 161),Z2806,Z4037⟩,⟨Z990,(R Z1901 u69 69),Z3305,(R Z4142 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u6 Z1065 6),Z1952,Z3378⟩,⟨(R u71 (R u70 Z344 70) 71),Z1277,(R (R Z2353 u45 45) u48 48),Z3897⟩,⟨Z580,Z1513,(R (R Z2694 u114 114) u124 124),Z3981⟩,⟨Z866,(R Z1744 u114 114),(R Z2858 u127 127),Z4065⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1105,Z2043,Z3469⟩,⟨Z424,Z1322,Z2377,(R Z3914 u32 32)⟩,⟨(R u6 Z650 6),Z1565,(R u50 Z2754 50),(R Z3999 u48 48)⟩,⟨Z919,Z1806,Z2903,Z4088⟩⟩,⟨⟨(R u6 Z256 6),(R u71 Z1153 71),Z2124,Z3582⟩,⟨Z469,(R u60 Z1379 60),(R u57 (R u50 Z2496 50) 57),Z3940⟩,⟨(R u71 Z726 71),Z1633,Z2781,Z4021⟩,⟨Z950,Z1849,(R u125 (R u121 Z3149 121) 125),(R Z4114 u45 45)⟩⟩,⟨⟨(R u71 Z302 71),Z1207,(R u47 (R u43 Z2183 43) 47),Z3689⟩,⟨Z527,(R (R Z1454 u61 61) u157 157),Z2594,Z3956⟩,⟨(R u1 Z804 1),(R (R Z1687 u105 105) u113 113),Z2813,Z4043⟩,⟨Z1000,(R u6 Z1915 6),(R (R Z3312 u124 124) u127 127),Z4154⟩⟩⟩,⟨⟨⟨Z35,(R u6 Z1073 6),(R u71 Z1997 71),Z3385⟩,⟨(R u1 Z373 1),(R (R Z1291 u58 58) u154 154),Z2359,Z3901⟩,⟨Z609,Z1522,Z2700,Z3985⟩,⟨Z882,Z1749,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4071⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1120 7),Z2051,Z3489⟩,⟨Z434,(R (R Z1344 u59 59) u155 155),Z2474,(R Z3921 u45 45)⟩,⟨(R u70 Z664 70),(R Z1583 u127 127),(R u50 Z2759 50),Z4005⟩,⟨Z926,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2908,(R (R Z4094 u32 32) u48 48)⟩⟩,⟨⟨(R u6 Z263 6),Z1163,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3611⟩,⟨(R u43 Z478 43),Z1389,(R u57 Z2503 57),Z3944⟩,⟨Z771,Z1637,Z2788,Z4027⟩,⟨(R Z972 u148 148),(R (R (R Z1874 u5 5) u39 39) u45 45),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z4119⟩⟩,⟨⟨(R u71 Z310 71),(R u57 Z1220 57),Z2260,Z3743⟩,⟨(R (R Z552 u44 44) u140 140),Z1487,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3962 u45 45)⟩,⟨(R u65 Z821 65),(R u50 Z1701 50),(R u63 Z2824 63),Z4049⟩,⟨Z1004,(R u6 Z1923 6),Z3319,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1051 u69 69),(R u70 Z1941 70),Z3328⟩,⟨Z315,(R u57 Z1231 57),(R (R Z2273 u107 107) u124 124),Z3823⟩,⟨Z566,Z1500,(R Z2643 u113 113),Z3969⟩,⟨Z847,Z1715,Z2838,(R Z4055 u48 48)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u70 Z1089 70),Z2023,Z3415⟩,⟨(R u1 Z386 1),Z1312,Z2365,Z3906⟩,⟨Z633,(R u63 Z1547 63),(R (R Z2724 u61 61) u181 181),(R Z3990 u32 32)⟩,⟨Z902,Z1775,Z2891,Z4078⟩⟩,⟨⟨Z163,(R u7 Z1129 7),(R u57 (R u43 Z2067 43) 57),Z3517⟩,⟨Z450,Z1365,(R Z2483 u111 111),Z3928⟩,⟨(R u70 Z676 70),Z1617,(R u50 Z2765 50),Z4012⟩,⟨Z935,Z1837,(R u57 Z2927 57),Z4102⟩⟩,⟨⟨(R u70 Z277 70),(R Z1189 u32 32),(R (R Z2164 u105 105) u122 122),Z3642⟩,⟨Z503,Z1428,(R u50 Z2551 50),Z3949⟩,⟨Z781,(R u1 Z1649 1),(R Z2802 u114 114),Z4034⟩,⟨Z978,Z1883,(R u63 (R u47 Z3231 47) 63),(R Z4136 u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1056 u69 69),(R u70 Z1949 70),Z3373⟩,⟨(R u7 (R u6 Z319 6) 7),Z1269,Z2346,Z3868⟩,⟨(R Z577 u92 92),Z1509,Z2680,Z3975⟩,⟨(R u50 Z858 50),Z1730,(R Z2853 u127 127),Z4061⟩⟩,⟨⟨Z88,(R u70 Z1100 70),Z2039,Z3441⟩,⟨(R u65 Z405 65),(R (R (R Z1319 u89 89) u92 92) u122 122),Z2369,Z3910⟩,⟨(R u6 Z644 6),Z1561,(R u125 Z2735 125),Z3994⟩,⟨Z911,(R Z1798 u107 107),Z2898,Z4084⟩⟩,⟨⟨Z189,(R u71 Z1144 71),(R u57 (R u43 Z2080 43) 57),Z3546⟩,⟨Z463,(R (R Z1373 u92 92) u123 123),Z2487,Z3932⟩,⟨(R u71 Z717 71),Z1627,(R u50 Z2770 50),Z4018⟩,⟨Z945,Z1845,(R u125 (R u121 Z3137 121) 125),Z4108⟩⟩,⟨⟨(R u7 Z286 7),Z1200,(R (R Z2168 u105 105) u122 122),Z3663⟩,⟨(R Z524 u107 107),(R (R Z1450 u61 61) u157 157),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R Z3953 u32 32)⟩,⟨(R u1 Z795 1),(R u65 Z1670 65),Z2807,(R Z4039 u45 45)⟩,⟨Z996,Z1905,Z3306,(R Z4143 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u6 Z1067 6),(R u71 Z1988 71),Z3380⟩,⟨(R u71 (R u70 Z345 70) 71),Z1280,Z2356,Z3898⟩,⟨(R (R Z601 u5 5) u15 15),Z1518,(R (R Z2695 u114 114) u124 124),Z3982⟩,⟨Z872,(R Z1745 u114 114),Z2859,Z4066⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1110,Z2045,Z3470⟩,⟨Z425,Z1333,Z2378,Z3916⟩,⟨(R u6 Z651 6),Z1566,Z2755,(R Z4000 u48 48)⟩,⟨Z921,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2904,(R Z4090 u32 32)⟩⟩,⟨⟨(R u6 Z257 6),(R u71 Z1155 71),Z2126,Z3598⟩,⟨Z472,Z1383,(R u57 (R u50 Z2497 50) 57),Z3941⟩,⟨(R u71 Z729 71),(R Z1634 u92 92),Z2782,(R Z4023 u45 45)⟩,⟨Z951,Z1850,(R u125 (R u121 Z3150 121) 125),(R Z4115 u48 48)⟩⟩,⟨⟨(R u71 Z303 71),Z1210,(R u43 Z2185 43),Z3690⟩,⟨(R (R Z549 u44 44) u140 140),(R Z1475 u89 89),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3957⟩,⟨(R u1 Z806 1),Z1693,(R u63 Z2815 63),Z4044⟩,⟨(R Z1001 u92 92),(R u6 Z1918 6),(R (R Z3313 u124 124) u127 127),Z4156⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u6 Z1074 6),(R u71 Z2000 71),Z3386⟩,⟨(R u1 Z376 1),(R (R Z1292 u58 58) u154 154),Z2360,Z3902⟩,⟨Z610,Z1523,Z2704,Z3986⟩,⟨(R Z894 u114 114),(R u43 Z1754 43),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4072⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1122 7),Z2054,Z3491⟩,⟨Z437,(R (R Z1345 u59 59) u155 155),Z2475,(R Z3922 u45 45)⟩,⟨(R u70 Z667 70),(R Z1584 u127 127),(R u50 Z2760 50),Z4006⟩,⟨Z928,Z1828,Z2909,(R Z4096 u32 32)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1170,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3613⟩,⟨(R u43 Z484 43),(R u60 Z1390 60),(R u57 Z2505 57),Z3945⟩,⟨Z772,(R Z1638 u92 92),Z2793,Z4028⟩,⟨(R (R Z973 u52 52) u148 148),(R (R (R Z1876 u5 5) u39 39) u45 45),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z4121⟩⟩,⟨⟨(R u71 Z311 71),(R u57 Z1223 57),Z2262,Z3746⟩,⟨(R (R Z553 u44 44) u140 140),Z1488,Z2627,(R Z3963 u48 48)⟩,⟨(R u65 Z824 65),Z1704,(R Z2829 u39 39),(R Z4050 u32 32)⟩,⟨Z1019,(R u6 Z1924 6),Z3320,Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1053 u69 69),(R u70 Z1944 70),Z3351⟩,⟨(R u7 (R u6 Z316 6) 7),(R u57 Z1232 57),(R (R Z2274 u107 107) u124 124),Z3824⟩,⟨(R Z574 u92 92),(R Z1502 u32 32),(R (R Z2644 u113 113) u123 123),Z3970⟩,⟨(R u50 Z849 50),Z1720,Z2839,Z4057⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u70 Z1095 70),(R (R Z2033 u39 39) u48 48),Z3417⟩,⟨(R Z391 u137 137),(R (R Z1316 u89 89) u92 92),Z2366,Z3907⟩,⟨(R u6 Z638 6),(R u63 Z1549 63),(R (R Z2725 u61 61) u181 181),Z3991⟩,⟨Z903,Z1778,Z2893,Z4079⟩⟩,⟨⟨Z164,(R u7 Z1130 7),(R u57 Z2072 57),Z3519⟩,⟨Z457,(R (R (R Z1370 u89 89) u92 92) u123 123),(R Z2484 u111 111),Z3929⟩,⟨(R u70 Z677 70),Z1621,(R u50 Z2766 50),Z4015⟩,⟨Z937,Z1839,(R u57 Z2928 57),(R Z4104 u45 45)⟩⟩,⟨⟨(R u70 Z278 70),Z1194,(R Z2165 u105 105),Z3645⟩,⟨Z506,Z1430,(R u50 Z2560 50),Z3950⟩,⟨Z784,(R u1 Z1653 1),(R Z2804 u114 114),(R Z4035 u32 32)⟩,⟨Z981,Z1884,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z4138 u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1057,(R u70 Z1950 70),Z3375⟩,⟨(R u71 (R u70 Z342 70) 71),Z1271,Z2348,Z3895⟩,⟨(R Z578 u92 92),Z1510,Z2683,Z3976⟩,⟨(R u50 Z860 50),(R Z1742 u114 114),(R Z2854 u127 127),Z4063⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u70 Z1102 70),Z2040,Z3443⟩,⟨(R (R Z417 u89 89) u105 105),(R (R Z1320 u89 89) u122 122),Z2371,Z3911⟩,⟨(R u6 Z647 6),Z1562,(R Z2749 u113 113),(R Z3997 u45 45)⟩,⟨Z913,Z1799,Z2901,Z4085⟩⟩,⟨⟨Z190,(R u71 Z1148 71),Z2117,Z3547⟩,⟨Z466,(R (R Z1374 u89 89) u123 123),(R u57 (R u50 Z2490 50) 57),Z3935⟩,⟨(R u71 Z720 71),Z1628,(R u50 Z2771 50),(R Z4019 u32 32)⟩,⟨Z947,Z1847,(R u125 (R u121 Z3138 121) 125),Z4109⟩⟩,⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),Z1202,(R Z2169 u122 122),Z3665⟩,⟨(R Z525 u107 107),(R (R Z1451 u61 61) u157 157),(R (R (R u50 Z2566 50) u58 58) u178 178),(R Z3954 u32 32)⟩,⟨(R u1 Z798 1),(R u65 Z1673 65),(R u63 Z2808 63),(R Z4040 u48 48)⟩,⟨(R Z998 u92 92),(R u6 Z1912 6),Z3310,(R Z4145 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u6 Z1069 6),(R u71 Z1991 71),Z3382⟩,⟨Z368,Z1283,Z2357,Z3899⟩,⟨(R (R (R Z602 u5 5) u15 15) u45 45),Z1519,(R (R Z2697 u114 114) u124 124),Z3983⟩,⟨Z873,Z1746,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4068 u45 45)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1116 7),Z2048,Z3471⟩,⟨Z431,Z1334,Z2380,Z3917⟩,⟨(R u6 Z653 6),Z1572,Z2756,Z4003⟩,⟨Z924,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2906,(R Z4091 u32 32)⟩⟩,⟨⟨(R u6 Z258 6),(R u71 Z1156 71),Z2135,Z3602⟩,⟨Z474,(R u60 Z1384 60),(R u57 Z2499 57),Z3942⟩,⟨Z739,(R Z1635 u92 92),Z2783,(R Z4024 u48 48)⟩,⟨Z953,Z1851,Z3158,Z4117⟩⟩,⟨⟨(R u71 Z308 71),Z1212,(R u47 (R u43 Z2188 43) 47),Z3696⟩,⟨(R (R Z550 u44 44) u140 140),Z1481,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3958⟩,⟨(R u1 Z808 1),(R u50 Z1696 50),(R u63 Z2817 63),Z4046⟩,⟨(R Z1002 u92 92),(R u6 Z1920 6),Z3317,Z4158⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u6 Z1076 6),(R u71 Z2003 71),Z3388⟩,⟨(R u1 Z377 1),(R (R Z1293 u58 58) u154 154),Z2361,Z3903⟩,⟨Z619,Z1531,Z2713,Z3987⟩,⟨(R Z896 u114 114),(R u43 Z1760 43),Z2887,Z4073⟩⟩,⟨⟨Z141,(R u7 Z1124 7),Z2059,Z3500⟩,⟨Z440,(R (R Z1346 u59 59) u155 155),Z2476,(R Z3923 u48 48)⟩,⟨(R u70 Z670 70),(R Z1586 u127 127),Z2761,Z4007⟩,⟨Z929,Z1830,Z2910,(R Z4097 u32 32)⟩⟩,⟨⟨(R u70 Z271 70),Z1176,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3632⟩,⟨(R u43 Z490 43),(R u60 Z1391 60),(R u57 Z2506 57),Z3946⟩,⟨Z775,(R Z1639 u92 92),Z2794,Z4030⟩,⟨(R (R Z975 u52 52) u148 148),Z1879,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R (R Z4132 u45 45) u48 48)⟩⟩,⟨⟨(R u71 Z312 71),(R u57 Z1225 57),Z2264,Z3749⟩,⟨Z554,Z1490,Z2639,(R Z3964 u48 48)⟩,⟨(R u65 Z830 65),(R u50 Z1705 50),Z2833,Z4051⟩,⟨(R Z1025 u5 5),(R u6 Z1925 6),Z3321,(R Z1025 u5 5)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
