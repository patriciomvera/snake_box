import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2441140 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128654135607336) (lf 286739) (lf 286739)) (lf 12684992677) (lf 129207314784459) (lf 69826438291535)) (node (node (lf 100615985504407) (lf 138553095848026) (lf 100615985504407) (lf 100615985504407)) (lf 101716973740181) (lf 46734814781461) (lf 141304224653501)) (node (lf 14966579355) (lf 105016045559963) (lf 1135028616763637916) (lf 3211553)) (node (lf 819750800968704162) (lf 13624713411) (lf 132506789159081) (lf 3359079))) (node (node (node (lf 1679517) (lf 102266795671606) (lf 1679517) (lf 1679517)) (lf 11879702695) (lf 13758980293) (lf 140203773485263)) (node (node (lf 828746454143238280) (lf 139654889193596) (lf 828746454143238280) (lf 828746454143238280)) (lf 105015777091751) (lf 14899789974) (lf 141304358887615)) (node (lf 87650737709102135901454371) (lf 68723570860085) (lf 1144036915530023070) (lf 3260715)) (node (lf 101716168335497) (lf 117111747322053) (lf 131407546245291) (lf 3482023))) (node (node (node (lf 5570256915) (lf 128655343566906) (lf 5570256915) (lf 5570256915)) (lf 132503030849705) (lf 7449731147) (lf 141303419347177)) (node (lf 120409073868947) (lf 66524279136297) (lf 122610379350219) (lf 3187075)) (node (lf 3020234789) (lf 1135011022429847708) (lf 15772442787) (lf 3391803)) (node (lf 10994736881380318609451) (lf 15503777987) (lf 7315742797) (lf 3416479))) (node (node (node (lf 117108257235091) (lf 126457259802696) (lf 117108257235091) (lf 117108257235091)) (lf 12550840499) (lf 7583965263) (lf 1851570)) (node (lf 12684861589) (lf 833265998702641304) (lf 6241820749) (lf 3260685)) (node (lf 56628003282983) (lf 140200551866527) (lf 131407143526567) (lf 3162443)) (node (lf 3020251173) (lf 1044949476249747652) (lf 139104396091565) (lf 116558433779736)))) (node (node (node (node (lf 1597587) (lf 139649252048936) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 129207314768067) (lf 132507192090855)) (node (node (lf 10671546515) (lf 136354877866086) (lf 10671546515) (lf 10671546515)) (lf 846777897163571364) (lf 121510330671253) (lf 140754468831420)) (node (lf 1318945) (lf 105015911276715) (lf 8523604059) (lf 3522851)) (node (lf 1035927981531652258) (lf 15235375299) (lf 1080992019110232232) (lf 3539303))) (node (node (node (lf 148439304618014) (lf 119858981978166) (lf 148439304618014) (lf 148439304618014)) (lf 12819226795) (lf 14832771277) (lf 9372026984762366017742)) (node (lf 50029859676187) (lf 100617327796375) (lf 8120868937) (lf 140754603065534)) (node (lf 15235063971) (lf 68723570810909) (lf 1859683) (lf 3309873)) (node (lf 128104447385737) (lf 116561924391109) (lf 131407411962059) (lf 3473779))) (node (node (node (lf 10403111059) (lf 139650460008506) (lf 10403111059) (lf 10403111059)) (lf 131953275027624) (lf 14027448523) (lf 141303419314353)) (node (lf 981886983818403986) (lf 66524279119897) (lf 122060556427466) (lf 3293443)) (node (lf 95119098552483) (lf 34638576148511) (lf 195720318304292) (lf 3309887)) (node (lf 102815948431523) (lf 44535120453701) (lf 8389533805) (lf 3359103))) (node (node (node (lf 117108525703317) (lf 138551887888456) (lf 117108525703317) (lf 117108525703317)) (lf 12282388643) (lf 132505178579145) (lf 140754200363192)) (node (lf 4228112411) (lf 1116994424494424216) (lf 8389369885) (lf 3211535)) (node (lf 10846928735012546469922) (lf 1144019321196298414) (lf 1071984270166999206) (lf 3277139)) (node (lf 4094042157) (lf 1044949476249747592) (lf 1135039063399170220) (lf 131951596797976)))) (node (node (node (node (lf 145140366901257) (lf 109963242962996) (lf 145140366901257) (lf 145140366901257)) (lf 7449485359) (lf 1679437) (lf 140203907735783)) (node (node (lf 1253401) (lf 136355146301546) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 14295793812) (lf 2089087)) (node (lf 10805821592) (lf 855787295844221098) (lf 69825364451407) (lf 3227943)) (node (lf 31339370061863) (lf 5704818755) (lf 59930565173291) (lf 3457387))) (node (node (node (lf 13825851550) (lf 136351656640566) (lf 13825851550) (lf 13825851550)) (lf 16040583343) (lf 15906611405) (lf 9372026984762097385646)) (node (lf 10404368998033204142098) (lf 828762948696850582) (lf 1794139) (lf 141304359002353)) (node (lf 12013887651) (lf 139100906021045) (lf 811043) (lf 3473717)) (node (lf 6789194545579406164104) (lf 113812943986883) (lf 1071986469458690218) (lf 3424633))) (node (node (node (lf 1220629) (lf 1884262) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 13893198023) (lf 9445818464107209818288)) (node (lf 6241361941) (lf 136901614297269) (lf 122060489179290) (lf 3449251)) (node (lf 810742502202319010) (lf 69823216672815) (lf 1612349146651181126) (lf 3195205)) (node (lf 129204361715875) (lf 114912455614661) (lf 8389501005) (lf 3473791))) (node (node (node (lf 954848893111279762) (lf 128657088397396) (lf 954848893111279762) (lf 954848893111279762)) (lf 6863008549520194945170) (lf 5704933443) (lf 2072701)) (node (lf 6375858207) (lf 33539064487963) (lf 121510733455517) (lf 3326223)) (node (lf 127004935774371) (lf 1597507) (lf 136905372803303) (lf 3318163)) (node (lf 7315365933) (lf 58829979639883) (lf 69826572574823) (lf 98967321215016)))) (node (node (node (node (lf 13423149193) (lf 131953475846196) (lf 13423149193) (lf 13423149193)) (lf 4228243495) (lf 6241755205) (lf 140203907735727)) (node (node (lf 101715094462601) (lf 138554572243056) (lf 101715094462601) (lf 101715094462601)) (lf 11437233557518980268054) (lf 1818822) (lf 210015244501054)) (node (lf 3422855203) (lf 855786745484361882) (lf 140202699612367) (lf 3457321)) (node (lf 10920724719606218129416) (lf 11953868503918762827842) (lf 13355938164705535475754) (lf 3375473))) (node (node (node (lf 5570207763) (lf 109963645616186) (lf 5570207763) (lf 5570207763)) (lf 1369121227842879528) (lf 5436465223) (lf 1657386792661942320)) (node (lf 120409073885339) (lf 31339772813353) (lf 12765570287955625000986) (lf 141304291885296)) (node (lf 29139809902627) (lf 139100905971869) (lf 15772475619) (lf 3424567)) (node (lf 1400875) (lf 127007486189767) (lf 1941613) (lf 3187075))) (node (node (node (lf 46732801155093) (lf 2064508) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 16040714439) (lf 811059)) (node (lf 14832345243) (lf 101716973658265) (lf 8389369947) (lf 3227913)) (node (lf 98967590600869) (lf 105015911309487) (lf 128108608643271) (lf 3162439)) (node (lf 1053937981860438178) (lf 128106595147913) (lf 132507057873069) (lf 100065759117336))) (node (node (node (lf 30238650343447) (lf 139652204838996) (lf 30238650343447) (lf 30238650343447)) (lf 11363464596172608782356) (lf 12470404363979179180050) (lf 208915598639164)) (node (lf 12819112095) (lf 11584825526706189451290) (lf 139103053717661) (lf 3195163)) (node (lf 100617059360931) (lf 5033746499) (lf 136904835915945) (lf 3391845)) (node (lf 15906218155) (lf 120410416455883) (lf 69826438324327) (lf 109962437656616))))) (node (node (node (node (node (lf 548899) (lf 131952670539816) (lf 548899) (lf 548899)) (lf 15906218149) (lf 120410416439491) (lf 69826438291503)) (node (node (lf 10671562903) (lf 139652607492186) (lf 10671562903) (lf 10671562903)) (lf 103915996995733) (lf 6241820741) (lf 141304224522429)) (node (lf 12819095703) (lf 103916399648939) (lf 1135028616360984732) (lf 3277089)) (node (lf 1035923583082487970) (lf 15235326147) (lf 136904835670185) (lf 3408231))) (node (node (node (lf 1679533) (lf 1490998) (lf 1679533) (lf 1679533)) (lf 12819243183) (lf 14832738507) (lf 140203773485231)) (node (lf 828750302635278472) (lf 105015777091735) (lf 696393) (lf 141304358756543)) (node (lf 11208532131) (lf 68723570860077) (lf 778333) (lf 3309867)) (node (lf 128104447402121) (lf 112163609419970) (lf 130307900334283) (lf 3359091))) (node (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 6375989319) (lf 132507057856721)) (node (lf 837756402579759250) (lf 66524279136281) (lf 122610379350171) (lf 3195139)) (node (lf 3557105701) (lf 1135011022027194524) (lf 1053968771877191842) (lf 3440955)) (node (lf 96218878664867) (lf 15503843527) (lf 7315742765) (lf 3441021))) (node (node (node (lf 117108525670547) (lf 128656283091016) (lf 117108525670547) (lf 117108525670547)) (lf 12148170915) (lf 7583965261) (lf 25233924152)) (node (lf 14832345237) (lf 1116994424628740264) (lf 8389369941) (lf 3293453)) (node (lf 56628540153895) (lf 140200551833775) (lf 127008828350631) (lf 3195211)) (node (lf 4094009387) (lf 936859236700815496) (lf 1135039063399416012) (lf 119856968712216)))) (node (node (node (node (lf 1597603) (lf 100067638165556) (lf 1597603) (lf 1597603)) (lf 3288719403) (lf 981897982156300482) (lf 140203907735787)) (node (node (lf 12282159251) (lf 138553901154406) (lf 12282159251) (lf 12282159251)) (lf 846777897163571348) (lf 14765695172) (lf 140754468700348)) (node (lf 2214846489) (lf 105015911276699) (lf 6376087583) (lf 3178789)) (node (lf 1384489) (lf 1017924579749298371) (lf 1117020816129196200) (lf 3359083))) (node (node (node (lf 1433759) (lf 126456051843126) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 15906513101) (lf 9372026984762366017710)) (node (lf 50031738724379) (lf 105015642742935) (lf 991305) (lf 140754602934462)) (node (lf 11476983971) (lf 11658900734477227884572) (lf 843875) (lf 3375413)) (node (lf 101716705222793) (lf 1630279) (lf 131407411962027) (lf 3252619))) (node (node (node (lf 12013723795) (lf 1638472) (lf 12013723795) (lf 12013723795)) (lf 131953275011240) (lf 14027448519) (lf 9445818464107210014928)) (node (lf 1286173) (lf 66524279021593) (lf 122060556427418) (lf 3326211)) (node (lf 99517145063587) (lf 69823216705591) (lf 195719646969892) (lf 3350935)) (node (lf 129204227498147) (lf 4899528773) (lf 7584194637) (lf 3383707))) (node (node (node (lf 117110136316053) (lf 139651399532616) (lf 117110136316053) (lf 117110136316053)) (lf 12282388627) (lf 114912791199944) (lf 17181909176)) (node (lf 6375596059) (lf 1531963) (lf 68725718556701) (lf 3244303)) (node (lf 10847144912193109418018) (lf 1144019321196298398) (lf 1044962122311188646) (lf 3424597)) (node (lf 7315267629) (lf 1044949476249731208) (lf 1957999) (lf 136349643374616)))) (node (node (node (node (lf 110512261243017) (lf 116560312827956) (lf 110512261243017) (lf 110512261243017)) (lf 3154468903) (lf 5436448843) (lf 132507192058063)) (node (node (lf 3825410069) (lf 138554169589866) (lf 3825410069) (lf 3825410069)) (lf 1499191) (lf 120960574849172) (lf 69826438225983)) (node (lf 1335331) (lf 855787295844221082) (lf 14967070927) (lf 3309863)) (node (lf 10920724719606218145828) (lf 5167980613) (lf 59930564976683) (lf 3162479))) (node (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 8707854109071898132676) (lf 1974385)) (node (lf 120407194837147) (lf 855785096552431766) (lf 51133398278171) (lf 141304358969585)) (node (lf 15235113123) (lf 139100906021037) (lf 7181492323) (lf 3522869)) (node (lf 8560081976655523119240) (lf 13490512067) (lf 1071986469458493610) (lf 3449251))) (node (node (node (lf 29138736029715) (lf 1917034) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 14966972619) (lf 9445818464106941382832)) (node (lf 6241624093) (lf 101717107875993) (lf 1810525) (lf 3482023)) (node (lf 94569275629730) (lf 69823216672799) (lf 1612349146651181094) (lf 3227973)) (node (lf 129205167055019) (lf 128106595147973) (lf 8389500973) (lf 3506559))) (node (node (node (lf 954862087519248530) (lf 131955623329876) (lf 954862087519248530) (lf 954862087519248530)) (lf 1482805) (lf 5704933395) (lf 68726792364093)) (node (lf 86441664369572614550798358) (lf 34638576115755) (lf 139103053766861) (lf 3227925)) (node (lf 100617059377319) (lf 4765294659) (lf 132506789404873) (lf 3490145)) (node (lf 11879686315) (lf 58829979607107) (lf 62129856897103) (lf 100066832859176)))) (node (node (node (node (lf 368669) (lf 136351522422836) (lf 368669) (lf 368669)) (lf 7449468967) (lf 7315497029) (lf 140203773485287)) (node (node (lf 101715094446217) (lf 139654083887216) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579116744491030) (lf 1818774) (lf 1720444884026638398)) (node (lf 2886000675) (lf 1548349) (lf 140202699612319) (lf 3522857)) (node (lf 97318121824421) (lf 112713432342723) (lf 13355938164155175485482) (lf 3408241))) (node (node (node (lf 1812127763) (lf 116560715481146) (lf 1812127763) (lf 1812127763)) (lf 1369155862660497452) (lf 6376005711) (lf 1657386792527724592)) (node (lf 102815008776339) (lf 31339772813337) (lf 12765570287955624935450) (lf 141304291852528)) (node (lf 2751766563) (lf 851282596235411612) (lf 15504007363) (lf 3473719)) (node (lf 58827831861283) (lf 15503794375) (lf 7584194667) (lf 3219847))) (node (node (node (lf 46732801187861) (lf 2080894) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 16040845519) (lf 679987)) (node (lf 10805813397) (lf 136901614280873) (lf 6241869853) (lf 3178765)) (node (lf 1368103) (lf 105015911309471) (lf 128108608643239) (lf 3211591)) (node (lf 1053944578930204834) (lf 128107132035269) (lf 139104127639757) (lf 102264782405656))) (node (node (node (lf 1252017190694215698) (lf 126458467762266) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11363446580124630417428) (lf 1744981) (lf 1711436585126035516)) (node (lf 14966595743) (lf 11584834533905444192282) (lf 1135028616763703500) (lf 3244315)) (node (lf 127005338427555) (lf 5570617411) (lf 128108608430249) (lf 3424613)) (node (lf 11879686309) (lf 129206509478091) (lf 61030076833871) (lf 116559507521576))))) (node (node (node (node (node (lf 141841429446674) (lf 136350717116456) (lf 141841429446674) (lf 141841429446674)) (lf 15906349229) (lf 129206509461699) (lf 110620845065368920025317422)) (node (node (lf 12282175639) (lf 128658296356966) (lf 12282175639) (lf 12282175639)) (lf 99517816152213) (lf 5704818709) (lf 139104127525053)) (node (lf 14966579351) (lf 103916399648923) (lf 1826911) (lf 3359011)) (node (lf 1035927981128999074) (lf 13624729795) (lf 1117024664621465800) (lf 3424615))) (node (node (node (lf 13691617436) (lf 109963377180726) (lf 13691617436) (lf 13691617436)) (lf 16040468655) (lf 15906480331) (lf 140203773452495)) (node (lf 828750302635262088) (lf 101717107859607) (lf 991317) (lf 140203773386943)) (node (lf 11476967587) (lf 68723570860061) (lf 6376104017) (lf 3178801)) (node (lf 101716168319113) (lf 116561655931074) (lf 130307900334251) (lf 3391859))) (node (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (lf 97318457409704) (lf 7449731143) (lf 141303419347153)) (node (lf 981871590655615122) (lf 31339638497305) (lf 121510733373595) (lf 3219847)) (node (lf 3557138469) (lf 1564735) (lf 7315677221) (lf 3178813)) (node (lf 102816082665643) (lf 1035941177416278210) (lf 68726792478797) (lf 3473789))) (node (node (node (lf 117110136283283) (lf 131954818023496) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 7583965257) (lf 141303956185273)) (node (lf 14832607389) (lf 1116994424628740248) (lf 6241820701) (lf 3326221)) (node (lf 56628540137507) (lf 140200551833759) (lf 131407143297191) (lf 3342667)) (node (lf 7315234859) (lf 8560226109437932765320) (lf 1135039063399415980) (lf 126454038577176)))) (node (node (node (node (lf 13020446866) (lf 102266661453876) (lf 13020446866) (lf 13020446866)) (lf 3288719399) (lf 1053955576194228418) (lf 132507192090831)) (node (node (lf 12282224791) (lf 139653412798566) (lf 12282224791) (lf 12282224791)) (lf 828761849185206420) (lf 120960574849172) (lf 1153060608667254972)) (node (lf 1297054836638056472) (lf 105015911211163) (lf 8523604047) (lf 3309861)) (node (lf 26940786663461) (lf 1613893) (lf 1117024664621220008) (lf 3391851))) (node (node (node (lf 1695903) (lf 128655075131446) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 14832738501) (lf 8855513644349823500462)) (node (lf 50031738740763) (lf 855785096552530086) (lf 598041) (lf 140203706269886)) (node (lf 12013854883) (lf 103916399665325) (lf 876643) (lf 3391797)) (node (lf 128104984289417) (lf 56630151028807) (lf 129207851638955) (lf 3375481))) (node (node (node (lf 12013756563) (lf 1736788) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 14966989007) (lf 9445818464107210014896)) (node (lf 1946378261) (lf 101717107974313) (lf 999920078253801626) (lf 3350935)) (node (lf 99517413499043) (lf 69823216705583) (lf 195720318058532) (lf 3547567)) (node (lf 129205167038635) (lf 40136939708425) (lf 7584194605) (lf 3408255))) (node (node (node (lf 117110136348821) (lf 119860995244116) (lf 117110136348821) (lf 117110136348821)) (lf 12550824099) (lf 131955422773452) (lf 16712007864)) (node (lf 4228112407) (lf 34638710399019) (lf 121510733455565) (lf 3260687)) (node (lf 96218610196643) (lf 1144019321196232862) (lf 1071984270166769830) (lf 3359067)) (node (lf 4094009381) (lf 1663051) (lf 62129856929895) (lf 138548666662936)))) (node (node (node (node (lf 11275534473) (lf 126455917625396) (lf 11275534473) (lf 11275534473)) (lf 4228243499) (lf 5167996997) (lf 132507192058031)) (node (node (lf 84122774184073) (lf 139653681234026) (lf 84122774184073) (lf 84122774184073)) (lf 11437260579666835947558) (lf 120960574849172) (lf 210015244632158)) (node (lf 2617548835) (lf 855787295844155546) (lf 17114587355) (lf 3408169)) (node (lf 10920724715757726105608) (lf 5704851525) (lf 61030076801067) (lf 3285391))) (node (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 1695823) (lf 1657386792662171728)) (node (lf 102814874558611) (lf 855784546461073558) (lf 50033349713947) (lf 141304224751857)) (node (lf 8338730055520019054755) (lf 139100906021021) (lf 6913024067) (lf 3359031)) (node (lf 8560118005452542083208) (lf 127007083520195) (lf 1062978719843958954) (lf 3473785))) (node (node (node (lf 46732801122323) (lf 1966192) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 16040714443) (lf 9445818463007429755056)) (node (lf 10537361557) (lf 136901614297257) (lf 6241869909) (lf 3547567)) (node (lf 98967322140834) (lf 11732412989545260630046) (lf 1612345298024710182) (lf 3293509)) (node (lf 129205167022243) (lf 110514274869385) (lf 139104396091627) (lf 92369177608216))) (node (node (node (lf 954862087519273109) (lf 136353669906516) (lf 954862087519273109) (lf 954862087519273109)) (lf 33538661834789) (lf 6107586627) (lf 208915598770268)) (node (lf 10805829787) (lf 11584834534455804051498) (lf 139103053766813) (lf 3277077)) (node (lf 127005338443943) (lf 5033730115) (lf 132506789404841) (lf 3514795)) (node (lf 11611234469) (lf 12175256455500821782594) (lf 62129856897071) (lf 102265856147496)))) (node (node (node (node (lf 147339658756124) (lf 138550545711156) (lf 147339658756124) (lf 147339658756124)) (lf 7449600047) (lf 7315628109) (lf 131407411994831)) (node (node (lf 720660063086346376) (lf 138555109113976) (lf 720660063086346376) (lf 720660063086346376)) (lf 101717107957927) (lf 1622166) (lf 1720444884026638398)) (node (lf 3422871587) (lf 33539064504365) (lf 17114587343) (lf 3162411)) (node (lf 128104447402149) (lf 117111478853827) (lf 131407546245347) (lf 3441009))) (node (node (node (lf 5570224147) (lf 119859250413626) (lf 5570224147) (lf 5570224147)) (lf 97318524526761) (lf 5302214727) (lf 141303419363561)) (node (lf 120407194820755) (lf 66524279136309) (lf 12765561280206010400794) (lf 141304157634800)) (node (lf 3557072931) (lf 1135011022429913260) (lf 15504007331) (lf 3522871)) (node (lf 10994520702001000833058) (lf 13893165251) (lf 68727060930667) (lf 3375485))) (node (node (node (lf 10182981046451145187346) (lf 116561655005256) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959840787) (lf 8781650092566125297862) (lf 203416228479026)) (node (lf 12684894365) (lf 136901614280857) (lf 68725718605909) (lf 3195149)) (node (lf 30239321546787) (lf 140200551866551) (lf 131407277777095) (lf 3227975)) (node (lf 1417261) (lf 114912455598217) (lf 139104127639725) (lf 1245208))) (node (node (node (lf 100615582834835) (lf 131956025983066) (lf 100615582834835) (lf 100615582834835)) (lf 11363464594523139899412) (lf 5704933397) (lf 1711436585126035516)) (node (lf 10671579287) (lf 105016045559987) (lf 995415378645057692) (lf 3277083)) (node (lf 127005875298467) (lf 6644392003) (lf 136905372803273) (lf 3457381)) (node (lf 12685025453) (lf 120410282221763) (lf 61030076833839) (lf 119858042454056))))) (node (node (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 129207314800843) (lf 110621361578709332567638062)) (node (node (lf 100615985488019) (lf 131956831289446) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447573) (lf 12544200348022960848916) (lf 140754468831452)) (node (lf 14966841503) (lf 103916399583387) (lf 6376087631) (lf 3391779)) (node (lf 1035927981531660455) (lf 15235342531) (lf 1117024664621465768) (lf 3457383))) (node (node (node (lf 385055) (lf 116560447045686) (lf 385055) (lf 385055)) (lf 11745452199) (lf 14027432133) (lf 140203773452463)) (node (lf 1269787) (lf 105015642841239) (lf 696345) (lf 140754603065566)) (node (lf 12013838499) (lf 68723570810925) (lf 1585318752055590944) (lf 3211569)) (node (lf 128105521160357) (lf 116561924366530) (lf 130307900137643) (lf 3424627))) (node (node (node (lf 12013707411) (lf 138550948364346) (lf 12013707411) (lf 12013707411)) (lf 131953275027628) (lf 7449862223) (lf 141303419314385)) (node (lf 981886983952629915) (lf 66524279119913) (lf 122610245001371) (lf 3227907)) (node (lf 10773132750418941878306) (lf 34638576148527) (lf 195720318304324) (lf 3277119)) (node (lf 129204361732267) (lf 1646665) (lf 68726792478765) (lf 3539325))) (node (node (node (lf 99516339658901) (lf 136352864600136) (lf 99516339658901) (lf 99516339658901)) (lf 12550856883) (lf 132505178595529) (lf 17181909224)) (node (lf 8117414157133615939732) (lf 1116994424628641944) (lf 8389369933) (lf 3162383)) (node (lf 56628540203047) (lf 860289795624386718) (lf 1071984270166999238) (lf 3227987)) (node (lf 3288703013) (lf 1044945627757707400) (lf 1080994218401956012) (lf 128653061865496)))) (node (node (node (node (lf 40134926082057) (lf 1474612) (lf 40134926082057) (lf 40134926082057)) (lf 4228259887) (lf 1053962173398221003) (lf 132507192090799)) (node (node (lf 819742003801809042) (lf 131957099724906) (lf 819742003801809042) (lf 819742003801809042)) (lf 846776247694688404) (lf 14765695124) (lf 139104060407996)) (node (lf 10805821596) (lf 102816351084699) (lf 8523603999) (lf 3211559)) (node (lf 31338833174565) (lf 4899512387) (lf 1925227) (lf 3441003))) (node (node (node (lf 1695919) (lf 131953610063926) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 15906480325) (lf 9372026984762365821102)) (node (lf 50031738707987) (lf 855785096552530070) (lf 991257) (lf 141304359002361)) (node (lf 15235080355) (lf 103916399665309) (lf 811075) (lf 3424565)) (node (lf 128105521160329) (lf 1468216364308684866) (lf 1071986469458690250) (lf 3408249))) (node (node (node (lf 801725406134829203) (lf 1785946) (lf 801725406134829203) (lf 801725406134829203)) (lf 3691421747) (lf 16040730831) (lf 8892402629997261095088)) (node (lf 4093878293) (lf 101717107974297) (lf 120960977551514) (lf 3416479)) (node (lf 99517413531813) (lf 69823216705567) (lf 1892455) (lf 3178821)) (node (lf 102816082649251) (lf 5436416071) (lf 68727060930605) (lf 3441023))) (node (node (node (lf 810733705035423890) (lf 126458065109076) (lf 810733705035423890) (lf 810733705035423890)) (lf 12550824083) (lf 6107603027) (lf 140754200363192)) (node (lf 6375596055) (lf 34638710399003) (lf 139103053766869) (lf 3293455)) (node (lf 100616656707747) (lf 1144019320927797406) (lf 1071983720075411622) (lf 3391835)) (node (lf 7315234853) (lf 50033081278531) (lf 69826572574827) (lf 139648178307096)))) (node (node (node (node (lf 13423018121) (lf 128654940913716) (lf 13423018121) (lf 13423018121)) (lf 7449468971) (lf 7315497035) (lf 140203907735759)) (node (node (lf 101715094462613) (lf 136355548954736) (lf 101715094462613) (lf 101715094462613)) (lf 11437260579666835947542) (lf 14966907031) (lf 210015244632126)) (node (lf 2885984291) (lf 846779546229620890) (lf 14967070879) (lf 3424553)) (node (lf 10920724719606218145800) (lf 5704884293) (lf 13355938164705535475786) (lf 3309935))) (node (node (node (lf 1812111379) (lf 1523770) (lf 1812111379) (lf 1812111379)) (lf 62125695688745) (lf 5436465227) (lf 1657386792662171696)) (node (lf 120407060603027) (lf 1515577) (lf 12765570287955625001034) (lf 141304291885304)) (node (lf 1351717) (lf 139100905971885) (lf 6913024035) (lf 3408183)) (node (lf 8560118009301034123400) (lf 13893181639) (lf 1071985919098699946) (lf 3539321))) (node (node (node (lf 29139004497941) (lf 2031736) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 14966972615) (lf 811091)) (node (lf 12684861595) (lf 136901614297241) (lf 6241869901) (lf 3383707)) (node (lf 98967590576290) (lf 11732696719070832476190) (lf 1612349146650951718) (lf 3342661)) (node (lf 837765199746654370) (lf 114912455614601) (lf 132507057873101) (lf 98966247473176))) (node (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 11363464596172608782372) (lf 6107586579) (lf 208915598770236)) (node (lf 10805829783) (lf 11584834534455804051482) (lf 139103053717709) (lf 3227927)) (node (lf 127005875314855) (lf 5570601027) (lf 136904835915977) (lf 3375461)) (node (lf 12684992683) (lf 12175328513094859710530) (lf 69826572574799) (lf 1376296)))) (node (node (node (node (lf 1417373) (lf 139650057355316) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 14027432139) (lf 131407411994799)) (node (node (lf 828750302635278484) (lf 139654620758136) (lf 828750302635278484) (lf 828750302635278484)) (lf 101717107957911) (lf 14899789974) (lf 141304358887647)) (node (lf 6644129827) (lf 33539064504349) (lf 17114587295) (lf 3195179)) (node (lf 101716705222823) (lf 117111747289283) (lf 131407546245323) (lf 3457393))) (node (node (node (lf 3422773267) (lf 126456320278586) (lf 3422773267) (lf 3422773267)) (lf 132503030849709) (lf 6375989323) (lf 141303419363537)) (node (lf 120409073901723) (lf 31339772715033) (lf 12765570287405265141786) (lf 3162371)) (node (lf 29140078370853) (lf 1135011022429913244) (lf 15772442819) (lf 3359035)) (node (lf 10994736874783114616866) (lf 127007486173379) (lf 8389501035) (lf 3391869))) (node (node (node (lf 99516071190675) (lf 119860189937736) (lf 99516071190675) (lf 99516071190675)) (lf 12282405043) (lf 1712209) (lf 1859763)) (node (lf 14832378013) (lf 136901614182553) (lf 68725718605853) (lf 3244301)) (node (lf 56627600613411) (lf 140200551866543) (lf 131407277777063) (lf 3342663)) (node (lf 3288703019) (lf 128106595131529) (lf 139104396091597) (lf 109961363914776))) (node (node (node (lf 10268893331) (lf 136354072559706) (lf 10268893331) (lf 10268893331)) (lf 11363464596172608667668) (lf 51132995624981) (lf 141304224653533)) (node (lf 12819095707) (lf 105016045559979) (lf 1135028616763703452) (lf 3440927)) (node (lf 127005875364007) (lf 13356277955) (lf 136905372803241) (lf 3539301)) (node (lf 15906250925) (lf 129206375243971) (lf 69826438324303) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203a451c0d50049 0x1242452c823057a 0x19424848a780d6 0x22ae042849c9153) (w 0x22b61c183810b5d 0x19d4457c6d10f85 0x22ce37480289163 0xa436187bb0dd1)) (q (w 0x100c1c548b5800a 0x12621d8c3b1116f 0xd2c34b48b98776 0x22f628c84c89177) (w 0x176c01248bf880e 0x1f2c39a48c18bba 0x1b6a462c7ad1187 0x1400e86bf0f72))) (q (q (w 0x14fc20485b4918f 0x1afe35f80049193 0x1b72465c5ed0aa5 0x233e00e88cd8d8a) (w 0x109401248d18dd2 0x234e2d885b7040a 0x9246ac3351181 0x1b0c00248d789e6)) (q (w 0x236e29c866091b3 0x1df246ec1630529 0x237e2a3877d8da6 0x30426548e18f6a) (w 0xc4c08384ca91c7 0x239e072831291cb 0x23a61b0851f0d59 0x1cec475c7a10f0d)))) (q (q (q (w 0x23be3e087ae91db 0x1ac435348f18ef2 0xd7c01848f38c2e 0x71418a48f586c2) (w 0x23e618284ca91ef 0x133a47dc4250d0d 0x14b42cd48fd884a 0x240635986a691ff)) (q (w 0x1e2a481c2310061 0x24163de878b8f96 0x241e29685bf0b2d 0x1662484c6090b6d) (w 0x16da485c52d0b76 0x1164018490d83aa 0x1164481490f8c4e 0x1d843dc874e9223))) (q (q (w 0x82e10581bc9227 0x1b14361852f0009 0x23ee21188fa922b 0x123a48bc46f0cb9) (w 0x10c42da491980ca 0x246e07285010846 0x152a48ec52b0a91 0x1f2c3c0491f872a)) (q (w 0x9ec2aa872b1243 0x248e12782b902c6 0x2496128832104ed 0x1c8637e87950e41) (w 0xac2493c3bb0939 0x1cb2494c25f05a2 0x1eac3ae48ef91de 0x24ae3d987ce8ebb))))) (q (q (q (q (w 0xbd439fc6d70e7d 0x1c463d58710925b 0x1de4497c52b0a95 0x19e2498c7af0d9e) (w 0x1454250493389b2 0x1ec43d9879c926b 0x24e649087ac926f 0x1eb449dc7cb0f91)) (q (w 0x24fe3be8730927b 0x9ea4a0c2db0cd9 0x250e3d787c10e5a 0x147c4a2c6190061) (w 0x1cce36a8732928f 0x1024268494984f6 0x253628b84a09297 0x1e0a4a7c5090d31))) (q (q (w 0x230c39549518d9e 0x25563e087be92a7 0x1a524abc6110d51 0x13424acc6d70f92) (w 0x2576289895b880e 0x197439587cb0f45 0x1b4e369871892bf 0x1c6612f82d1055d)) (q (w 0x1f2436b87990c6d 0x1b5c3e4869892c3 0x24f649e869892c7 0x1be24b2c5c91239) (w 0x2c437486f98f76 0x111c34b49678052 0x160c4a049698d32 0x1b443d8866292d7)))) (q (q (q (w 0x1b5c3d6866292db 0x1b443d8496f8f92 0x25ce1d0848a92e3 0x1a5a4bac57d0ccd) (w 0x1784012492b9256 0x25e63e0877892ef 0x1cb24bdc96f0d29 0x250c331497d8f82)) (q (w 0xcae3a2832a9287 0x15423a2c2d10cd5 0x15c4333497f8756 0x260e11680309303) (w 0x251e35489470d55 0x1a9a4c2c3bb0acd 0x262628e89878c4a 0x262e133835d0625))) (q (q (w 0x263629585f10aa5 0x15424c7c52b0aa9 0x264e2f889918a56 0x25da4cac8af0e5d) (w 0x1ddc2a549778bbe 0xdb24cbc7c90dae 0x1dda4ccc107045a 0x1ecc38b499b9276)) (q (w 0x267630086948e2f 0xc6236ac6d50e35 0x172433a471b8182 0x26861bf83c4933f) (w 0x16c24d1c0c109a1 0xc8417b49a58cbe 0xa436686f0934f 0x1bc62ef80248d9b)))))) (q (q (q (q (q (w 0x1bc24d4c5c90ced 0x1d1a378c339066e 0xd543a3c6ed0f2a 0x15fc35c49ab8052) (w 0x26be4908776935b 0x19aa4d8c2dd0cd9 0x1f0c33a49b385ba 0x26de3058900936b)) (q (w 0x19b24dcc93b0f79 0x26e433a49bb856e 0x26fe15b866a937b 0x17c436b87c90d39) (w 0x14e42b349c18eee 0x27163d786629387 0x56c2b749c78d9e 0x1cb64e3872c9393))) (q (q (w 0x127a4e3c6130acd 0x16e42a649cb876e 0x273e1dc8566939b 0xe9a46bc4f511ad) (w 0x18540c049d1885a 0x2c1e085670ad6 0x271e1e189c693a7 0x15a24eac8fb0815)) (q (w 0x6da4ebc61502f6 0x12c04741b782ee 0x276e27c897693b3 0xcf24eec68b0d12) (w 0xe9a19ec33f003e 0x1d8219fc3810842 0x1dc43cb47618f72 0x181601486050dde)))) (q (q (q (w 0x1e5e2a388b10ef5 0x16413c49df872a 0x278e2df867493c3 0x151a35fc6c10d7d) (w 0x22c43d846c1872a 0x1b6e36d801c8f63 0xfd2458c57b0acd 0x105e2cd8599082e)) (q (w 0x2362468c8d10051 0x1b0a362c6c50722 0x16ec2a346c38f76 0x1ce24f2c52d11b3) (w 0xa22495c2951256 0x16fc33b49e78636 0x27ae0b1855493d3 0x19d24f6c5b90d1d))) (q (q (w 0x17e42a949ef89c6 0x27ce232863a93e3 0xa224fac4650c69 0x1dea4fbc2d104be) (w 0x63431b48af915e 0x27e645789e8831b 0x1f0c368877b0a91 0x27f62fc855093f7)) (q (w 0x1b5c4ffc7770a91 0x150c3304a018f92 0x281635886869407 0x1342503c6b10d11) (w 0x10342644a09881a 0x283629685489417 0x1ebc36787790a91 0x17bc50086948ef3))))) (q (q (q (q (w 0x283e0be856a9403 0x1a3a508c17d0add 0x16ec5004a138636 0x17bc34a4a018a5a) (w 0x285e0998660942b 0x9ea50cc2dd0149 0xeac1f14a1b8286 0xe1c1c183e4943b)) (q (w 0x1c004854287cb 0x1b5c3d1865c943f 0x14ac0b285528f47 0x288e04280a29443) (w 0x247a512c5390b5d 0x247e0a18277127e 0x1f3c513c7b30f09 0x1ce63d987389453))) (q (q (w 0x25443d24a2b8f9e 0x58c32e855312a3 0x28be0b18552945b 0x28c61dd857707d1) (w 0x1a52519c5b90a8d 0x1e143688a358f9e 0x1e162f886948da3 0x247251bc5ab0631)) (q (w 0x287c3304a398286 0x28f61c684909477 0x28fe171806b05cd 0x1aa2520c065051d) (w 0xa542a983450bd6 0x1a2239ac7350f02 0x14451e49cd939a 0x290e2dc8688947b)))) (q (q (q (w 0x1542486c5411219 0x9da522c5ed0a66 0xb5c0514a478286 0x25b43e14a49810a) (w 0x198a525c67912db 0x1adc3284a4d8f62 0x29464dc8694949f 0x26e433c4a538cea)) (q (w 0x295e130831294ab 0x1e6252cc6310b5d 0x18d43e48a5b8f96 0x297649087bc8f93) (w 0x1ec252fc52b13d5 0x19d23d8c6630b92 0x19d2367c6cf0f7e 0x1b5e3c086d70f7a))) (q (q (w 0x19e23dfc4d3133d 0xc0c2da4a618642 0x298e2e485468607 0x1024464830f09a1) (w 0x240608a0894cb 0x29a6028849094cf 0x1dca535c5bd0ce9 0x1e1c2a847738eea)) (q (w 0x1bac01447758f42 0x29b62dd8a0c8dd7 0x18e43cfc7a10f3d 0x5c42b44a6f8fa2) (w 0x29ce368899294e3 0x29d64c98a290d31 0xa5c53bc0770935 0x29ee1d5849894f3))))))) (q (q (q (q (q (q (w 0xc4a53ec2710cc1 0x17243604a7f8092 0x13406146c18a56 0x2a0e2d683189503) (w 0x2a1600480491411 0x264239ec74d0e79 0x1b5c4c94a878bd6 0x97c33046d78b92)) (q (w 0x2a2e2d684d09513 0x1ab2546c2e10cd9 0x50c4914a8f86ce 0x1dd63ba87d09247) (w 0x19d23bdc7b30ef5 0x99c33049fb93f6 0x18d4367879a9523 0x1dae3d9876a8d9f))) (q (q (w 0x2472549c6af0d4d 0x94413b4a95826e 0x1e4e3dc8792952f 0x204a54cc6bd0d4d) (w 0x3842474a9b8de2 0x1a2c54d8977153b 0x3844bb4a9b940a 0x15444d78546953f)) (q (w 0x2a861c0840c935f 0x1ea249fc93f04ed 0x1ee437348df91be 0x19744a885508dcf) (w 0x14ac296888492a3 0x240058a7c9547 0x50c49f8a38954b 0x2a9e28f86aa927f)))) (q (q (q (w 0x23d45534aa986ca 0x10a43434aa78062 0x245a321c64308d6 0x1ff43fd839511be) (w 0x218246fcaa30ff2 0x247e49f886f123e 0x237c48f82b91045 0x93c410491f9546)) (q (w 0x123c48f8aab84a2 0x16e434285d5153e 0xc6c1b382230ca2 0x247e1b180308d0b) (w 0x15f42bf86430d0a 0x147428f85150ae2 0x1a1635986a90d4e 0x193432985df08d5))) (q (q (w 0x1acc34286668bbf 0x2ab6081849a8d0b 0x1864018851f0d56 0x1a1635986850c2e) (w 0x212a557c3850819 0x2ace4268ab18946 0x1acc4ba868513ba 0x2ad628e88f28d0b)) (q (w 0x2ade30c835f0d51 0x2ad43598685154e 0x2ae635989808d0b 0x134425084f3155d) (w 0xc407f81030996 0x1aac35389b70c32 0x2abe55a86b30a2a 0x2ad4018851f1559))))) (q (q (q (q (w 0x151c1ca885e9577 0x276424e4917922e 0x4dc148828f05ba 0x204c42e83cb0a9a) (w 0x25d434589dd01c6 0x16e44bb80e50756 0x1e1c2aa89171536 0x1f043d087770f4a)) (q (w 0x1cd439b873b0f96 0xd145578685052a 0x2a8c2dc83630056 0x177c32186510baa) (w 0x18643598ab512ea 0x58c55c8abb0446 0x2a7239ac6b3137e 0x237c4bb89dd01ca))) (q (q (w 0x19723c3c5d50b72 0x1cd43c347a58f4a 0x177c321865104ae 0x2abc55d86190446) (w 0x1acc4ba8ab51572 0x2774251883a8e6b 0x20e440689770672 0x177c32186510e6a)) (q (w 0x23d455d86190446 0x1acc4ba8ab50d0a 0x277425188268e6b 0x202c41289770672) (w 0x177c32186510e6a 0x2aec30c822306c6 0x1acc4ba8ab50d0a 0x2774251886e8e6b)))) (q (q (q (w 0x205443089770672 0x19443428ab90e6a 0x2ad44ba85df0c86 0x2aec11186190d66) (w 0x186411185df0afe 0x2ad435989751576 0x177e55a86b3128e 0x11aa321c6b30ccd)) (q (w 0x38403846858856 0x18d239ac28d0512 0x1e1e23285ed0b7a 0x126a46fc10706d9) (w 0x36c48bc10f01f6 0x2a6e1ec849c928f 0xb5c04289470146 0x84011833a928f))) (q (q (w 0x69c0d283ea953b 0x13e427b8024834b 0x23be4778276955f 0x2ad632c87750d2d) (w 0x22ea507c53d141d 0xac1b447c98f92 0x41c24d436986d6 0x23ec012436b8206)) (q (w 0x132c264820501ae 0x2af6277868b1577 0x2afe010801f0bcd 0x208a560c17d0569) (w 0xd2c17b4ac39176 0x5dc1564ac584ae 0x15342978398958f 0x1ee43ac4ac98a92)))))) (q (q (q (q (q (w 0x178c01185e48eb3 0xc4406b88d28bc7 0x25543cd45e58632 0x2b2e295855291a7) (w 0x1f82566c4050715 0x160c3374acf895e 0x1e0652d878095a3 0x160c3364a5b8c6a)) (q (w 0x2b5628a86ac95a7 0x126256bc4d90f61 0x141424c4ad98766 0x29fa56ec69515b7) (w 0xeac56e4a7f84de 0x2b86130831095bf 0xc42571c3b30939 0x17e434a4ae583aa))) (q (q (w 0xd5a574c50915cf 0x17cc2fa80290e8e 0x1d1e0fa831086af 0xc42575c4d90ce9) (w 0x21c2576c12d0256 0x1eec3a84aef8b76 0x2bc602882788ea3 0x270a579c1d30621)) (q (w 0x1eac3a949c38776 0x26964d283108ea7 0x1c9a1bdc37b075d 0x233611c801d119a) (w 0x1d5257ac4d914d5 0x1b0c00247558ee2 0x2bde2bc866e8d87 0x21b257cc5290cc1)))) (q (q (q (w 0x12ac42e486d89b2 0x2bf62de867695f7 0x1b8e00e87710dc5 0x15e02b832904f1) (w 0xa5257fc50f0d31 0x72580c21d0436 0x19d4194832709ce 0xca433c4b038cee)) (q (w 0x762583c4e9160b 0x1b9c0144b0983f2 0x2c2e0e683108dcf 0x2c362eb85d90049) (w 0x72587c1010625 0x1b7458185c70b8a 0x17fc01486e90f76 0x1f043c645c5960e))) (q (q (w 0x17fe3d9872e8b8f 0x1e422d3c5a7099d 0x101c22e46dd8f42 0x1cbe2bc866c8dd3) (w 0x101c29c861d0b5d 0xf261e486348f1b 0x1e46326844f0ca9 0x13223d0c3c30add)) (q (w 0x8c1a14b03880e 0x2c4e07285031623 0x91a58ac267158d 0x10845504b1783e6) (w 0x77e0ef820a9543 0x275a105c5391211 0x9a456049098a7a 0x28ee0268a3a93af))))) (q (q (q (q (w 0x27ea4d7c52b135d 0x17c41ab49fb8b92 0x1b1e363800486af 0x12364c6c90009) (w 0x1b8400e40058d96 0x1b7e36f801c8d97 0xa200ec6e50039 0x1bbc01446e18dda)) (q (w 0x3ce37f80f28053 0x482372c7050241 0x1c1c09046ed8e12 0x1bbe3b384788243) (w 0x197223cc76908f1 0x1e9c32e46ff8f52 0x1bb63a686ec8cbb 0x1b92382c7cb0ed9))) (q (q (w 0x1f043a046e58f96 0x1c263e0876e8e0f 0x1e92090c7c10241 0x1ecc32e47418f82) (w 0x1c763dc871c8cbb 0x1d8a38fc7bb0e3d 0x1eac36c474d8f76 0x1bce3d586f28db3)) (q (w 0x1b1a37bc7ab0ded 0x1eac37746c78f56 0x1b2e3ca86ca8ddf 0x1b22370c7950dc1) (w 0x1dc401446c98ee2 0x163a580048053 0x2c5a00ec74b0039 0x14ec4e9474b843e)))) (q (q (q (w 0x5060a0891c8ec7 0x16da0a8c1f502a1 0xe2a3b3c5af03f2 0xf5424847698812) (w 0x2144a3849d0142 0x15dc336476d8cda 0x13041d1848a8edf 0x54a3b8c4090802)) (q (w 0x1e56146828b0402 0x1d9c01247a580ca 0x12523d3c4c109e2 0x24923d4c42f0862) (w 0x4940a847ab8286 0x16bc3b385e882a3 0x1ee601080c28f67 0x1eac3ddc9950ced))) (q (q (w 0x1e923e0c3210b92 0x1eca3d2c00704ca 0x16c23e5c381073e 0x22c15749d383e6) (w 0x1e9e27687a69583 0x122a58bc2650cc1 0x122a58cc49101c6 0x16da58dcb190a02)) (q (w 0x2c7600581310816 0x54a58fc0c3099d 0x2c86145829104c6 0x98c33081290511) (w 0x2c9629d85669647 0x219a593c39d07c5 0x1f7a433c7eb095a 0x219e43384ab095e)))))))) (q (q (q (q (q (q (q (w 0x16ba594c53f0cc1 0x1982595c63d0c82 0x2cbe2a08b2d84c6 0x414318855d0939) (w 0x2cc622d85210056 0x20244468a5f1069 0x2cce256886a94bf 0xd2c34c4b358fde)) (q (w 0x17242df888e966f 0x2cee29685469673 0x2a8c59ec5bf0a8d 0x2d0659d8894967f) (w 0x165a5a1c1010185 0x16fc44a4b458bda 0x208a5a0cb41168f 0xd2c4114b49966e))) (q (q (w 0x2d265a488369697 0x27c25a6c08f0939 0x114c1c549f18a66 0x1d9c0eb4b4f88ae) (w 0xbc2298b518b6e 0x2d5658685ae96a7 0x2d5e0ea8b0d0b61 0x4d25acc17b0add)) (q (w 0x220a5adc22b045e 0x3c0cc488389b2 0x4040624b5d8596 0x2d8625587f896bf) (w 0x1f525b1c5bf1059 0x1f625b2c2c30582 0x2d965b287f30596 0x2d9e231846111a1)))) (q (q (q (w 0x12722f2c1d50bc9 0xfa25b4c00d070e 0xc25b5c44d08ae 0x2dbe28e8b6d8a3e) (w 0x2dc6248837f0939 0xa525b9c1c70b65 0xaf43f94b7584ae 0xb1c40547f18fe2)) (q (w 0x198c3f8c7f10582 0x1fdc163880e96ef 0x2dee295874096f3 0x28b25bec52b10dd) (w 0x143af4b7f8a56 0x2cdc3a087cc9703 0x1bde37b86ea9707 0x1b7a5c2c5770ccd))) (q (q (w 0x2bc4634b878de6 0x2e2e16b866a9713 0x2e3633582d70fb9 0x19a25c7cb851095) (w 0xb1c3314b918ae2 0x21442f888549727 0x2e5e1a58296972b 0x2c402e86f30df5)) (q (w 0x2e6e1a588dc9733 0xae40b18a2b16e9 0x13f25cecb370696 0x2e5434a4b9f81ca) (w 0x223c23288629743 0x11d405688b49747 0x58c4f84ba588ee 0xc7409f8276974f))))) (q (q (q (q (w 0x2eae04282ae9753 0x261422d81050a41 0x22d25d6c8b9124e 0x1d025d7c16102be) (w 0x21424d4bb188ea 0x152c51e827a9767 0x1fba5dac97912fa 0x50c5da4bb7895a)) (q (w 0x198c3d7852d1773 0x2ed25ddc2c704a2 0x2ef60a1852d04a2 0x2ef415b866b10ad) (w 0x26044284bbd9776 0x1a542fc885710aa 0x50c5008bbd0f9a 0x17bc31a4bbd9776))) (q (q (w 0x217c43e85bb08ca 0x27f443d88b91302 0xadc5da87830f36 0x50c24c866b0756) (w 0x1414284887f0a5a 0x216c1288bbb177a 0x2ef604289269777 0x198a5ddcbbb0fed)) (q (w 0x77411d4bbf96f2 0x6643438725155e 0x214c00785d50dce 0x17c42be8b8d1096) (w 0x2e841a7834d1696 0x1f3434c8695133a 0x19ac15b8bb50e2a 0x153c0a182510cce)))) (q (q (q (w 0x2f0642c88570a56 0x15bc01782a50301 0x12640828b310a42 0xe8c005837f16e2) (w 0x144247849109ee 0x25f45da827b0a52 0x12b45c64bc3856e 0x2f0c3e686991696)) (q (w 0x2e144c0866b1096 0x21440a182510cce 0x2f065e0885910ae 0x2f045e1c509109d) (w 0x50c2958bb49783 0x12441c689cc978b 0x25f413d805112f2 0xb1c4be82770636))) (q (q (w 0x195c25c49cd8286 0x1c242478bb509a6 0x22044be827b00a2 0x24ec34c82ef139a) (w 0x1ebc4be82770f5a 0x50c16382510cc6 0x2eec3fb8bc11786 0x11dc36342ef90b6)) (q (w 0xbbe177880e939b 0x201253bc50514ed 0x290c2a44bb5894a 0x2172521c7cf0ef6) (w 0x2ac23f0c7e1095a 0x2eee2958851170a 0x21325e0c4a30fbd 0x2a5c18d8a431776)))))) (q (q (q (q (q (w 0x26fc0a187cf0bfe 0x11c423986be9487 0x104c21b83f69777 0x1c043b2810d0a4e) (w 0x14b429886c3000a 0x2ac05780ad06fa 0xdf625384b9096e 0x11bc26a85090cba)) (q (w 0x944521887510fe 0x1dcc3e687090f9e 0x2e345a444138fa6 0xbac4268437894e) (w 0x148401581828e03 0x127424d83c1077a 0x2f0c38088569487 0x1dcc1be44138826))) (q (q (w 0x1f343e9865d0e12 0x104c42c437d8f9e 0x195c240854a8827 0x21325e3c27b0e03) (w 0x9445d44bc9894a 0x139427088ce9753 0x1fdc5e4841289c3 0x129444f42ef85de)) (q (w 0xbbe177885a8827 0x203a272c6090acd 0x38419d42ef85de 0x123a5e5c205091e) (w 0x1145a14bcd89de 0x38401288fb099e 0x1a1c1028abd179a 0x2a8255ec4ef0d16)))) (q (q (q (w 0x2f2c3434bcf88a6 0x2f2e17584ef0d16 0x2e625e8c8c10d11 0x2aec3434b99806e) (w 0x85c4b34abb8d16 0x21645e5884c92cf 0x1442474bcb85de 0x2f562ff827917a7)) (q (w 0x215a5ebc1430a99 0x4342934bd9858e 0x172c2318634821b 0x9e406682f697b7) (w 0xc7c02d8278819b 0x72c2d84bdd84a2 0x2f864608bdf8a82 0x214c29681430a91))) (q (q (w 0x2f8e2dc84f51182 0x18dc31a823716cd 0x1216242854c846f 0x9ea5f2c1430fed) (w 0x16e43bd8251090a 0x17fc54b831b0d12 0x129c5c644858f9e 0x2f942428ac317cf)) (q (w 0x2fa62f78854890b 0x24ec21b4beb90a6 0x1a2418d8a970e56 0x2f8c345443785d6) (w 0x1dec2ff8a970636 0x25dc4608bea97c7 0x15341ca8b8e97db 0x94449f88510b72))))) (q (q (q (q (w 0x1cc43be87f70b72 0x13d4345831b152e 0x1fdc0a1843717da 0x11ac22484d0886f) (w 0x153632686510afa 0x214c42885390b61 0x17ac42a85ef0be2 0x1cfc17b80a70a9a)) (q (w 0xcec39581fd03ee 0xc6c54e84f5152e 0x17ac12886890d0e 0x13d45f6454d85d6) (w 0xbdc05384ca971f 0x1d0c5c7868b0636 0x1414349854d17c6 0x12140a18251086e))) (q (q (w 0x2e3441144378fee 0x1fdc21b82b9058a 0x12162528856886f 0x1ea2a6cbb31061) (w 0x1ee14b8b010dee 0x64a21bc4370909 0x64a37bc2110436 0xf0c0184b8d82d6)) (q (w 0x2f8e2898030971f 0x27fa5f7cb8f0942 0x10dc42d49ff8f46 0x57c0088194886f) (w 0x1b6c36f86bf0db2 0xbba5f8c05b00aa 0x1a62177cbcb086e 0x1cdc3e6829714ee)))) (q (q (q (w 0x2f2e09581d6886f 0x2fce23884730d85 0x21625fac4a70fd9 0x2f543e742ef85de) (w 0x2456298891497ab 0x1e8c2a5825b0d89 0x15cc4c246c5922a 0x1b1638086c497ef)) (q (w 0x2062380c4a70fad 0x203a5fcc8170bde 0x17fc3d542ef85de 0x29845fec7c317f7) (w 0x2142600c4e317ff 0x19bc425852b0aee 0x9f423e84a30f46 0xc8460082b70286))) (q (q (w 0x1ef43e185ff04a2 0x1fca23ec4e314c2 0x12141a5847d17ce 0x154058447d85de) (w 0x2f9e1288bdd04f2 0x1be45f382b90a99 0x129425387eb1166 0x1f0c2ff84b10642)) (q (w 0x14145da84e314c2 0x9f22a6c50d0a1e 0x16540df405b80b6 0x9f402a86c48df3) (w 0x94419088b30286 0x1f0c2ff877b0f7a 0x15f440146c5842e 0xadc3ff866f0be2))))))) (q (q (q (q (q (q (w 0x1bf424c8be70776 0x128c36287f90dc2 0x1414287850d0a9a 0xbd434b8699042e) (w 0x17fc39f893b05ee 0x138c53087c30f7a 0x153625882510642 0x2ea40f2892d0e55)) (q (w 0x2c402a827c8cdf 0x16540df801b027e 0x1cfc17b82f5023e 0x1f0c3de85ff0cba) (w 0x174c36d401b84a2 0xbd45fd87428b2b 0x1b161288321042e 0x1532496cbfb0f9d))) (q (q (w 0x11f642d82ef08fa 0x5ac39886d30325 0x267409f8ba903d6 0x1bbc37086cb0006) (w 0x2c437d86fd0e22 0xd341a5834f0082 0x400184788a9b 0x1b8c3658723037e)) (q (w 0x17142a682f903ca 0xd3c12885230d2a 0xc8433b8b07069a 0x1f3c3a18a6109ce) (w 0x15362e988ce88f3 0x1b2c01b86fd0161 0x1bbe1288ba904f2 0x8ec00081431719)))) (q (q (q (w 0x1bf44ce85f70162 0x1b2c38787271166 0x1cc436985d3119e 0xd2c1a783210dde) (w 0x1eaa37dc695069a 0x1c8c0df811f12be 0x1bec17c81e50dc6 0x11e429186950b8a)) (q (w 0xd341a784b104a2 0x139c1908677160e 0x2fec3e7874314c2 0x1bee04280a088f3) (w 0x153223ccbfd08f1 0x139c1908677160e 0xd341a788b314c2 0x16462c881be8a9b))) (q (q (w 0x32387c5051765 0x9a4135848b06fe 0x1d0e04282af093a 0x1d0a09fc13f04f9) (w 0x1fac1a28a6109a6 0x257e43a834b1062 0x22441e085f91111 0x9a413587a7001a)) (q (w 0x21424e82af0cbe 0x9f23d3c5eb1766 0x2ed60a18b8d97a6 0x17fc49d86950f4e) (w 0x1c3c4af87c30f7a 0xc8443a88310fd6 0xadc1a5834504a2 0x11f423c82c5058e))))) (q (q (q (q (w 0x11e415b866b05de 0x11e63fb847d05de 0x19ba3d3cb8700b9 0x1bbc17b466f84a2) (w 0x1f3c3e685ff0e0e 0x233c45986c50d2e 0x298433b84e70cde 0x143428782510642)) (q (w 0x1a5c02989668cdf 0x24ec13c82f705ea 0x1f0c3de85ff0e7e 0x143c12883210cde) (w 0x265402b466f8a1a 0x1cfc06646c5960e 0x2c1c3e187bd0bfe 0x148e2918a60819b))) (q (q (w 0x33612883210199 0x134c2918bd50d31 0x1bbe128832114c2 0x1faa4afc84d17fa) (w 0x2e1e33588310e1e 0x50c13e803700b9 0x139c0f286df0de6 0xc845308b070cee)) (q (w 0xbdc17a895504a2 0x1f3c3e685ff0e0e 0xb1c1628b870d32 0xc844af82b70572) (w 0xdc4b3495f84a2 0x9e417b82f50d2e 0x1ef42ff873f1276 0x143c28685230f86)))) (q (q (q (w 0x148e06682510642 0x2c44f48027037d 0x1b8c36587230dfa 0x78408b803709ce) (w 0x9e453082f705ea 0x17fc4aa8707152e 0x148c34c87cf0f9a 0x148e1288321019a)) (q (w 0x1fc4164870f0fa9 0x2e1e335880492cf 0x257c29182b716f2 0x11f425882ef08f2) (w 0x26e434c447990b6 0x11f626c850914c2 0x213a291c0df0149 0x1ccc3e38a6109b2))) (q (q (w 0x1fdc23c82ef0f56 0x21b6271886c92bf 0x9a41358a430019 0x290e04282b3055e) (w 0x11e41a288310fd6 0xadc15c82c7058a 0x2e2c3f14bd392be 0xadc3358bd297ab)) (q (w 0x2f5443f4bd392be 0xb145e9847d1052 0x11e417782b9058e 0x290c3ea487f92be) (w 0x1fcc5c382b70592 0x1ff423e83450696 0xbbc4af82b710fe 0x233a177c85b08f2)))))) (q (q (q (q (q (w 0xd3c1a688b30ba2 0x21fe20f846a88f3 0xc8c4afc5d30ced 0xbbe177880e970f) (w 0x2e5a5e9c4af0fad 0x174c0a04b9784ae 0xd3c1a688b297ab 0x286e0288a1a97cf)) (q (w 0x345f783c11299 0xacc4eb826b02fe 0x21325f7c085055e 0x2ecc3ee4485890a) (w 0x286c2474bfb9046 0x2ff6460868e9437 0x9e4016831b081a 0x11406183810842))) (q (q (w 0x132c264805101aa 0x3006277848b091e 0x22e44148b9b10f5 0x30043f1885f1766) (w 0x1ebc3d6897d1186 0x198c282825105d6 0x1cb460047e3858e 0xbac3f187fd12ce)) (q (w 0x12ac284850504a2 0x198c4628b748e5b 0x20cc445834b02c6 0x21a41638bb31172) (w 0x12ac39688070fda 0x215c2578505090a 0x354022806e8e5b 0x1ff60bc82ac8fc7)))) (q (q (q (w 0x21443318bc50f5d 0x208c255884b177a 0xb1c59b82510fba 0x1216242872d095e) (w 0x1cb612884ef1435 0x1272086cb670219 0x4042674829820a 0x121624287f6918b)) (q (w 0x324b3c7e3099d 0x132413582690812 0x286e29c84ef0cc2 0x9a45b3c39d0019) (w 0x215a5cdc48b04d6 0x2ac25c4485890a 0x2f5c18d89ec9803 0x300e3f1848e93db))) (q (q (w 0x9a4602c5410cc1 0x1f3c4b88b92980f 0x115c2904485890a 0x121624287f69727) (w 0x215a600c4db1801 0x9ac3304485890a 0x121433886b69813 0x2314264448585de)) (q (w 0x102460184ce918b 0x19841358269001a 0x17c442988510a72 0x1ad442a8a151817) (w 0x303634a88591692 0x303660684ef10b1 0x303e24787e30995 0x30461bf83d30745))))) (q (q (q (q (w 0x141442c84ef181d 0x304e1758091181a 0x2fbe2f88bef10a1 0x1ad45a4885505ae) (w 0x303660688590d2a 0x1a4c3ee8bb31585 0xbac6098c0d0a0a 0x17bc6054c0d868a)) (q (w 0x1cb442c4c0b89de 0x121460687cf0bfe 0xc7409f472d85de 0x16e411b413f84a2) (w 0x9f418d831f0d1e 0x1445f7813f0286 0x2d2c3ee8855091e 0xd1412886b509de))) (q (q (w 0x216416282b7069e 0x1f442ff879f0e5a 0x12141778c0d0f9e 0x8de6058854827f) (w 0x1dbc18ec4ad1095 0x17c417088510e5b 0x1ad40488855046e 0x133a605c2ef090a)) (q (w 0x1843b88c0d9686 0x123c3b78a1b00d2 0x17c416b885310a2 0xbac42a82370bde) (w 0x2f84550423789de 0x228c061802d001a 0xe043f1806900c2 0x132c247848b0842)))) (q (q (q (w 0x13bc34c85050992 0x9e45f68a128ee3 0xae4247805100d2 0x1f3c2ff87dd1046) (w 0x17ac60582370ee2 0x121435a825105d6 0x9f211bc4ef05de 0x1441c6814313da)) (q (w 0x1dec2ff848f0916 0x13bc11b86970f9e 0x288a09fc13f04a2 0x119411bc5270212) (w 0x4fe09f88588ee3 0x19942b4829d0cc1 0x2144396829d8a72 0x1a5442985eb0be2))) (q (q (w 0x213c42a8509142a 0x2f0c34c472d8d6a 0x27b43968b4a93db 0x27b6225846c8e5b) (w 0x280442985391759 0x280642785090286 0x2804509cbc510a1 0x21543e682c504a2)) (q (w 0x28042bb8a129403 0xc743e682c504a2 0xbbc24286b50e5a 0xd1416b8a428e5b) (w 0x1f7428486991692 0x121439682eb109e 0x1a3c26982369403 0x1a413e8bed0636))))))))) (q (q (q (q (q (q (q (q (w 0x212c23286fb00a2 0x21440a1876f0032 0x197211bc2d70be2 0xb5c3b64a138a56) (w 0x286e2dd88528edb 0xc6c3b884d30d1d 0x16e4028814304fa 0x212c23286350df6)) (q (w 0xb5c11b876d0032 0x214a11bc5090bfe 0x17ac2f785690a72 0x149c26b86ca8df7) (w 0x27402e81090dea 0x2a5c0288035063e 0x50c03b825104f6 0x249c00c884b08ca))) (q (q (w 0x2e745d4807710a2 0x2d2c41182b9052e 0x213c3ee8509046e 0x1f443cf873904a2) (w 0x17fc42a87d30ee6 0x280423d86b50f9e 0x216424282ef0e5a 0x30240064035827e)) (q (w 0x15a42b3817d076a 0x214c42885390aee 0x1a5450a85eb0be2 0x198429489508213) (w 0x2144089826917e6 0xeac1d983bb001a 0x2f9c24d84990116 0x424282850d0d26)))) (q (q (q (w 0x2142084cb4b109a 0x129c426413f9172 0x9ac134800c846f 0x1a640848ab2863f) (w 0x4fc558410984a2 0x1f745d98ac30be2 0x21540848505109a 0x1384381810c8213)) (q (w 0x2fc2086c8b30dc2 0x264c13d854b06e6 0x21440a1852b17b6 0xb5c1e3866d0aee) (w 0x17dc55884e18fba 0x9445d48bdd021a 0x4365a5834d069e 0x2632293cbef0fb9))) (q (q (w 0x15dc31c88510322 0x1a4e55881918cda 0x14ac0af8bf30e81 0x19b42bb8851131a) (w 0x118423288b31096 0xb5c08685270d26 0xd141a7834d1696 0x208a086c7dd04a2)) (q (w 0x19b40ad82d716ea 0x17c442885770df6 0x249a293c7dd1562 0x2e7414b885100ee) (w 0x1dec12884e11046 0x1e7c51387390e2e 0x1f3c2ff8ba90fa2 0x1f3c39c85271562))))) (q (q (q (q (w 0x149e3b78ab089c3 0xeba349c5f110a2 0x11c45f986fb8eb6 0x14ac53a815f0e82) (w 0x1dbc2308851131a 0x2ac415b83c70322 0x43427082b70d26 0x1c5c3bd87cd04a2)) (q (w 0x1e7c3e78a270bfe 0x4363e987730fa2 0x208c03b82b9052d 0x14145d9849b1696) (w 0x94442687dd021a 0x42442a87cf0e72 0xb5c2934109846e 0x129c2f887dd10a2))) (q (q (w 0x142417586951692 0x142423784d506fa 0x2154128884d109e 0x2612084c6b50212) (w 0x42442c410d8aee 0x1fdc24282ef006a 0x426269848e806b 0x2c1c33b84e70b29)) (q (w 0x26a20c8c32114c2 0x1364530437d8642 0x267414e885088e3 0x1f1c2e2854d10a6) (w 0xd3c39587331276 0x25642f58b4b069a 0x11e214ec7ab0e56 0x214449f85d30c02)))) (q (q (q (w 0x19b419082510ae2 0x11e612882c50d8a 0xa7423c892d0d29 0x2554377429d858a) (w 0xb1414e86990f9a 0xeb43ba899c853b 0x28f413e43ad8c02 0x1f0c3bd85ff0a96)) (q (w 0x14ac1d686e70322 0x15f4428884b0286 0x1f7416b866d0ae2 0x9441a7834d1696) (w 0x134c5da41918642 0x1f342ff895514c2 0xa740c886990f9e 0x2ffa0c8c32104a2))) (q (q (w 0x1f7460782c509a6 0xa765a5884f1766 0xb1436285090cdd 0xae45fd434d84a2) (w 0x9e45cc82f688f3 0x1f0c3de85ff0e7e 0xd3423c80cd0dde 0x1414284850f053a)) (q (w 0xbbc23d86b90322 0xc84338848504a2 0x265413c40cd806a 0xa7616289e08323) (w 0x212c1a6c57d0cd9 0x1f7423cc2d70946 0x29843e185ff053a 0x1ae44268b4b09c6)))))) (q (q (q (q (q (w 0xa76190867104a2 0x16a270c99514c1 0x11cc5f980b10272 0x22cc39186fd0036) (w 0x1f0c2ff80290dc2 0x1cfc17a821705ee 0x1a5c07582510f7a 0x24ec17b869912d2)) (q (w 0x138c53087bd0e7e 0x33414e847d109a 0xc84242825105de 0x164200dc7f7006a) (w 0x14ac4464035823e 0x336255886a80b7 0x3ae231841b0c69 0x216a08fc4a510f1))) (q (q (w 0x1f8c24942178036 0x85e10b880e853b 0xe04177c4210745 0x14dc0af85528837) (w 0x6540f3823a88c7 0x63448e447d832e 0x19da0c6c98d0b92 0x9a43fe44858b9e)) (q (w 0x13a419286788a4f 0x16462b8866c8a9b 0x8ea2cac5330e81 0x17160cc8195041a) (w 0x27922e7c5ef0d2d 0x1df437f466f872a 0x1b164cd8a148d27 0x17c444246e193ca)))) (q (q (q (w 0x29b2377c695142a 0x81419d46ff8286 0x1ef438284b68e07 0x45c0f081be8e2f) (w 0x1cae021806e83c3 0x122a396c46f0971 0x115c4d04771871a 0x18242b44773893a)) (q (w 0x1f1e32f8b508eeb 0xf9a3e9c5331195 0xb540da47fd8026 0x3c445948cb82ee) (w 0x14f4006492d8886 0x23a4acc53b12a3 0x1894356499581fa 0x1e0431b49a98a3a))) (q (q (w 0x172410c820f131a 0x134c24547818be2 0x1e04467892c93c3 0x1a5c0f6839301a6) (w 0x24742a386750cee 0x1e643bd89551276 0x14ac2e4879d0f36 0xf3c31a4a018be2)) (q (w 0xf3e2f885c91402 0x1dec3cf83c90a8d 0xf3c34a87cf0fa2 0xf262f8852b0b92) (w 0x106410680d31199 0x19d433b863703da 0x24742a3898d031a 0x1dec51389550f3e))))) (q (q (q (q (w 0x17243e787cd0fa2 0xeba069c5f10a56 0x19d20c6c44306e6 0x151c3be87c50a4a) (w 0x18d4366875f031a 0x1e04078852b0b92 0x1a5422183c90d2e 0xab20c6c5f101a6)) (q (w 0x120c1cc43cf85a2 0xdcc37d84190ea2 0x1dec4aa85470cea 0x110c0c6879d0f36) (w 0x1a5429585c90792 0x18d20c6c5f101a6 0x1b5c513879d0a4a 0x34c34a818d0aa2))) (q (q (w 0x34e2e4852b0be2 0x63629882530e81 0x13921e4c32712bd 0x10541cc44838a72) (w 0x14961ae831089cb 0x1bfa36bc65904ed 0x1e6a349c52d0d26 0x1dc42a346fb92f2)) (q (w 0xc5c1148b088ea3 0x46c0de477194ae 0x24dc33142138426 0x3b41ab47818c6a) (w 0x230c2a98299052a 0x28e40b187771242 0xc621abc24f0a56 0x151a49bc31303ee)))) (q (q (q (w 0x28063e1895f8ef6 0x9251ec0b9099d 0xccc19a8a43885e 0x2af4277868b0d0e) (w 0x94217868694db 0x2af61998335155e 0x2c2619b83390049 0xa2a5a8c57d07d5)) (q (w 0x2e7616e8b9980d6 0x43a506c1451419 0x1abc3354ba981f6 0x2f1622984ce976b) (w 0xfaa5f0c7a30f79 0x43a4f6c3e713da 0x3de05280a101ee 0x29823ddc7bb04f1))) (q (q (w 0xb7c3354be789c6 0x14bc29886be97db 0x2eec38581468a5f 0x289c32e854b1442) (w 0x1f243e785cd0ef6 0x1c2e1ca84651176 0x2eee08381010629 0x1de60a187790cc5)) (q (w 0x1a5a5f7c1d30b61 0x1a521a8c3511602 0x2bfa5f8c5f70a1a 0x14cc5164aff869e) (w 0x1cf414c4a2d8bda 0x2ffe1ba83f497e7 0x19d2242c3270909 0x17445eb84198832))))))) (q (q (q (q (q (q (w 0xa5c07786989817 0x6042b740ef86a6 0x304e2f7890a86a7 0xc5a60ac14313f5) (w 0xd7c18c4c1783b2 0x8c41b74c1983a6 0x30760e985b69837 0xc6260fc4430aa1)) (q (w 0x245c04e4c2183a6 0x308e26e8678922f 0x309612c84730e81 0x1aaa613c22d0305) (w 0x1ab2614c6ad0c7a 0x16ba615c6210a32 0x232a616c4c908b6 0x1ac435548cb8af2))) (q (q (w 0x30c62fc8696985f 0x1aa2619c08d0569 0x187c5f74c358c36 0x13844924bef8a72) (w 0x4f4129827a89c3 0x231e09d88c6986f 0x30e60b086f70aa5 0x50648e8141118d)) (q (w 0x54a463c5390add 0x30ee145828f05b6 0xaf412788ef0cc5 0x30f606c80c491df) (w 0x30a61fc1f503ad 0x10842054c4181ae 0x311621783a29887 0xc521abc2b906ad)))) (q (q (q (w 0x1ba623c0e501b2 0x2f142654c4981c2 0x19403680c4978b 0xa542f589c89897) (w 0x27924e4c34b1176 0x32626c66311e2 0x31461318c4f84ca 0x22e44938105011d)) (q (w 0x31560ba856898a7 0x1dec2ff86d70a95 0x230419c868a8daf 0x1a1c19a897698af) (w 0x1fc4a84c598d16 0x249c5fb8b2518b7 0x9845cc4c5d8776 0x273623a89cc98bf))) (q (q (w 0x318621880e50049 0x318e16d82dd0029 0x32632c5791281 0x31a61368c6784de) (w 0x92635c2050049 0xa24197c32d065e 0x3846354c6d84c2 0x16d2635c28d0512)) (q (w 0x309c1574c6f83aa 0x22b41774c278562 0x31c62dd859685df 0x208a570c33115c1) (w 0xe142d74c7384be 0x31de035848e98eb 0x24fa63cc3831889 0xe0c1d14c7b8572))))) (q (q (q (q (w 0x277e27189de98fb 0x18d463fc6fb0a8d 0x133a640c465072a 0xe0c1d34c838182) (w 0x321e290849a990b 0x1e5a13fc31b04fd 0x174433a4c898b92 0x32362df85489917)) (q (w 0x152a647c0c1062d 0xe1c1e24c9191e2 0xa3402187349927 0x325e20484c8992b) (w 0x10ee21d84470c69 0x19e264cc2d70cd9 0x9843304c9b89d6 0x327e2bf8940993b))) (q (q (w 0xf12650c5d50d0d 0x173436d4ca3870a 0xc6c09b82888b9b 0x16fc29689e90a92) (w 0x329e1688590994b 0x1a5a654c25f079d 0x28a434d4cab94aa 0x32b6004806e8d37)) (q (w 0x32be1dd85730905 0x180c34b82191595 0x14c408a85489963 0x32ce2718c88822b) (w 0xe742454cb5872a 0x1c0918734996f 0xd5e2e483569973 0xa3a65dc16f0559)))) (q (q (q (w 0x7542d84cbd80d6 0x25fe4bf83e2997f 0x54a660c3310d1d 0x14ac4ef4cc3824a) (w 0x2fce5f9878893bf 0x126a662c12d0301 0x19da663c48f0086 0xb641464cc98642)) (q (w 0x14344ce4ccb80d6 0x333e19087ba999b 0x1cd464a8007184d 0x1c0374c9584be) (w 0x21416782b099a3 0xd741564cd384be 0x273c0184cd584ce 0xf9c22583ea939f))) (q (q (w 0x265602489948897 0x328a61fc125187d 0x89c5e54ca388a2 0xd60f280349797) (w 0x13920f2c2670a49 0x1504637437586ea 0x149629e8b5889cb 0x2d4a4fec53313f9)) (q (w 0x14b46384b5388b6 0x2c7632f8b1c96b3 0x1de23e5c3830f95 0x1a4400d4779858e) (w 0x31be34882168037 0x13fa638c18b042d 0x18aa27dc4fb0042 0x2b0227fc629005e)))))) (q (q (q (q (q (w 0x170c506462984d6 0x18ae2c78b3e8b87 0x31ba00dc2730035 0x9cc6384a0d8316) (w 0x272612b89c89583 0xc259fc08d0935 0x40c4884c6f845e 0xfa421383a698e3)) (q (w 0x188c3544cd787ce 0x147431086a699b3 0x33661b18cd899b7 0xb5418c812b0305) (w 0x337e070834299bb 0x44406d80130141 0x5cc1564ce1821e 0x3396041849a99c7))) (q (q (w 0x132406c842d0a05 0x11b2673c33f09a2 0x140a674c449083e 0x134426480d90852) (w 0x128c4304ceb99d2 0x33be25387e899db 0x151a678c4a70fc9 0x8dc3ee4cf38a56)) (q (w 0x1aac63886a699eb 0x33e602480c299ef 0x30a67dc01f0a05 0x33f626884c901b2) (w 0x1fd267fc10306cd 0xd5c4104d018286 0x340e42187f5107e 0x10325f0cbe10ce9)))) (q (q (q (w 0x95c4054d058846 0x14b459e480b901a 0x8742208604967b 0x1c1434c8695096e) (w 0xfb448344419276 0x341e52889e28c0b 0x1a763a087cd0d39 0x13a684c395135d)) (q (w 0x1662685c089017a 0x7cc1224d0d8372 0x344606988189a1f 0x188c3078815103e) (w 0x85c4064d138c3e 0xd2c12b829a9a2b 0x1126224887e8537 0x13a0d5c1ab0029))) (q (q (w 0x2240064d178206 0x346e11f86509a33 0x205a68ec6170d4d 0xedc24c4d1f8bf2) (w 0x348e05c83169a43 0x33e2692c137040d 0x189c3564cf981fa 0x34a6136800c9a4f)) (q (w 0x15a2695c08b0569 0xe142054d2d8af2 0x315c3434d2f88a2 0x13d45848bd098af) (w 0x8a40eb4d3189e6 0x16bc2d985411a67 0x16bc11581d69a6b 0x13b426741d78b6a))))) (q (q (q (q (w 0x17c434d898c9a6f 0x34e611781808d37 0x7a406786e70655 0x9dc13d844501da) (w 0xa5414c8c390326 0x1b543998acb0aaa 0x1ddc3bf89211186 0x58c29581430a96)) (q (w 0x41c58740ed8572 0xc4411586ac83d3 0x10c047432b86be 0x33e261cc49b161f) (w 0x24d42648d3b81b2 0x34fe22a8d3d89a2 0xac42b58c710ad1 0x350646085b098e3))) (q (q (w 0xa426a1c4e313c5 0xd026a2c2050406 0x35261008d4781ca 0xad26a5cb99051a) (w 0xc26a6c6a918de 0xa3a6a7c5190a36 0x2c243448d518406 0x355610081569aa7)) (q (w 0x123a646c52d1919 0x355e03580df81be 0x356627884ed0049 0x288a6adc5d50b65) (w 0xee42b64a2385a6 0x24740f882769abb 0x3fc61e41f1828a 0x123a61ec3170622)))) (q (q (q (w 0x18340184d5f80c2 0x358e2a0800c9ac3 0x183c0184d658a7e 0xa343f84d678c1a) (w 0xc346994d69856e 0x35ae0e483109a67 0x31401280ff0666 0x33e45a1849a9adb)) (q (w 0x35be2478d5f00d2 0x35c61448a3f051d 0x2aba6b9c6b118b1 0x1ac46b989dd0666) (w 0xcd419980249ae7 0xc5c07f80c49aeb 0x35e631386a89aef 0x24ca0e8c1d10061))) (q (q (w 0x541f14d7b92da 0x35fe2e48aea9afb 0x360634586f10d0d 0x27c26c1c14b0511) (w 0x349a368c5f90da2 0x13dc5844d8586c6 0x190a6c3c6890d0e 0x1bc46c34d898afa)) (q (w 0xb0c41146f193ba 0xb5433642c38fba 0xccc5854d8b8b06 0xb5c16a80149617) (w 0x2e420080249b1b 0x290a6c7c4cb0992 0x290e247848b01c2 0x36463248641040d)))))))) (q (q (q (q (q (q (q (w 0xc26c9c1770561 0x365655b86a90c2e 0x49e09681270365 0x365e30782410c9d) (w 0x12826ccc35d0d59 0x189c0184d9b96de 0xd8c1564d9d8c4a 0x15ec2b64d9f82fe)) (q (w 0x15a40bf89ce9b43 0x368e4aa8aea939f 0x3696038801f02a5 0x14ec00647358e6a) (w 0x21a44f488629b4f 0x97c1668ce29b53 0xd8c63786ac9b57 0x1af43554dad8062))) (q (q (w 0x97c1668d929b5f 0xc431287a09b63 0x2b1a3d0c17d0a7a 0xc426d9c25f059a) (w 0x10240eb4d0d9a1a 0x2342b284a09b6b 0x7fc1224db78a3e 0xc26dcc6530c96)) (q (w 0xc26ddc6130c2a 0x12826dec61f0c3a 0x41c4814dbf8116 0x88c328490388b6) (w 0x22e42268b269b83 0x371604589589b87 0x2d3c2074dc7924e 0xf042b74b4f8716)))) (q (q (q (w 0x372e637856a9b93 0x32619c3651865 0x36744ac8dcd9b92 0x36726e7cc331a56) (w 0xf040064d9d811a 0xd9404082b29ba3 0x35763128d5c9ba7 0x366e01883bd1b35)) (q (w 0x2dbc6eac1730565 0x124458c806e9baf 0x376e1b280309bb3 0x5cc15a4ddd86c6) (w 0x2bf61908afc9bbf 0x127a6f0c3830915 0x1a9c1b28d9d1222 0xaac2b74de38d56))) (q (q (w 0x2e3c006853b1b36 0xd8c1b286a10f42 0x275c6e884a08d43 0x1a8635086ad1b3a) (w 0x9ac35685651a55 0xd945c745659b7e 0x15966df856506c6 0x15962b286a11bc5)) (q (w 0x1a862b2862716dd 0x147c350891f0d51 0x34aa350c5650a3a 0x1e86135803102fe) (w 0xad46e784970a49 0x9a46e6491f82fe 0x1e840bf891f0cbe 0x1a7c5b6851f0a3a))))) (q (q (q (q (w 0x1a8628e86a10d46 0x7dc0ec491f8aca 0x404133831903d2 0x366e03f804e9a57) (w 0x31726cec6b10de1 0x2dbc45c4c5d8ae6 0x378e11681809b9f 0x2e226d0c3bb1b41)) (q (w 0x20c01840ab8156 0x37960a782909713 0x123c2168aaf1612 0xa326f3c8a700d6) (w 0x186c3564de98cbe 0x2f1455084ce9bd7 0xcdc2f086889bdb 0x126c22b8c928bc3))) (q (q (w 0x24e43314def893a 0xc626f8cacb1273 0x348a6f9c10301fa 0x10045aa4d23865e) (w 0x1b844394df5804a 0x224a6fbc87910e2 0x37e644c88a10dc2 0x1a1a6fdc5130991)) (q (w 0x266c2a34dfd8d76 0x1982700c6991bff 0x131c24c4e038a7a 0x37ee5e28dfb08a2) (w 0x4d2702c26d0cc1 0x1b444474187830e 0x20d2703c89b110e 0x2024446881f06ae)))) (q (q (q (w 0x3b612780ec86af 0x222c4038833103a 0x2d0437d87869c13 0x382e4358895111a) (w 0x1b426c1c2db1b05 0x1de440f4e0d82c6 0x2d1e44f8809168e 0x2282707c245149d)) (q (w 0x32443314b47968e 0x30c44cd862a9923 0x38464488889113a 0x38445bc8aa31921) (w 0x3812648caa3168e 0x2cf444e4e138a7a 0x50c4004e159122 0x385e2a5862b102e))) (q (q (w 0x1a6270cc77b1546 0x126270cce190f9e 0x14cc2a94e1b87a6 0x28c06d80729c3b) (w 0x4b433040738142 0x27944494e1f8ade 0x269e12889a69c43 0x2262711cb390a8d)) (q (w 0x388e7118e219c42 0x389606180d5091d 0x30a713c217108d 0x34c4214e2981aa) (w 0x38ae10b8849107e 0x3fc2664e2d9c4e 0x198c44f4e2f820e 0x1df449d87b50d32)))))) (q (q (q (q (q (w 0x1a6442d4e318eee 0x14142a587771276 0x384444f4e339546 0x24ec34c811e9c23) (w 0x38d6282854b0eee 0x38bc0108007163d 0x2c7e00583a7067e 0x38de11882290b61)) (q (w 0x38e610b8b771089 0x58c3bb89210fa5 0x225444d88351682 0x38ee40488a1111a) (w 0xa2271eca29174d 0x25c45bb8663056e 0xc0442d86990f9e 0x9b47198137099e))) (q (q (w 0xd142728e110a0a 0x6c409b8e349c67 0x1f3c4b88663056e 0x3844719885b0d32) (w 0x13945518505068a 0x1a3c18084ce9c67 0x390616186629c7f 0xd7c4c18e3f1c65)) (q (w 0x41c01883590446 0x224c2dd88989c67 0x1dec7114e439672 0x2a8c71d86990f9e) (w 0x38fc722c5051c47 0x149471985830afa 0x240c018835f06b2 0xf7c1e984c9020e)))) (q (q (q (w 0xe3419f83a509ca 0x2c7c6fd800b068a 0x38ce1b08030963f 0x37b271fc1cf0269) (w 0xac58f80071c4a 0x391e2a08e369c4b 0x12bc3f74e259c4a 0x392e15e8c4c9c93)) (q (w 0x393644a889b106a 0xa8c727c6b90cd5 0x394e07f84ca9ca3 0x38940184e55820e) (w 0x3902712cdfb1caa 0x384c712493d927a 0x1eb44b18b409caf 0x258e1618e411c62))) (q (q (w 0x24f64b1893d1141 0x258e1d18427149d 0x16040128d251921 0x258e4b1838d0742) (w 0xe840128149040d 0x31dc4b18e230b0a 0xe3472b8e11127a 0x8a4118800b068a)) (q (w 0xc41ac835f0446 0x132428280b91caa 0xc043478dfb1542 0x24f67128b1f1bda) (w 0xe8a4b1c6651645 0x32462be8651084e 0xe84012814d040d 0x258c6488d830b12))))) (q (q (q (q (w 0x216a648ce030016 0x216a692ce091c32 0x37fa700cb391c02 0x224c44c86990b76) (w 0x34942bf8e011142 0x380c6488d259546 0x8c41a2838d127a 0xbac1ac82230452)) (q (w 0x132428280b904da 0x37b4180868f1542 0x2c7c72a803106be 0xc47238e251bf6) (w 0xe9249ecdfb1caa 0xd0258fc3d306fe 0x1942648c0210046 0x109c1d44dfb884e))) (q (q (w 0x243dc4dff87b6 0x22823dcc3a50752 0x12a44384e019682 0x129443b4e1990c6) (w 0x391e06988969c4b 0x20ec72bc4a70fb5 0x2ce433b4e59842e 0x224c46c88989cb7)) (q (w 0x341c1866091b3 0x127402482a71cbb 0xda419f84cf163e 0x397e19f84c90a2a) (w 0x207a714c0451c51 0x397a726c89f1c9a 0x31043474e5f927a 0x226c2968cb49cc3)))) (q (q (q (w 0x21e444a886b1142 0x3996252883a9cc7 0x1f3c4b886631c29 0x38567188e010d32) (w 0x215a209c41310f1 0xc2c72e4e31914a 0x24f42678e5d8182 0x1f4a72fce5f067e)) (q (w 0xc2c3304e6782c6 0x39ae2bc83529cd3 0x133c736c0c10019 0x39c6714848e9cdf) (w 0x39ce72f8ded01fe 0x39d61ed842708d5 0x222a73bc2d90515 0x1f9a73cc8930bf2))) (q (q (w 0x3273dc863095a 0xe7424e8e7d8116 0xef40064e7f87a6 0x3a0624c80310116) (w 0x206a68fcd1f1029 0x224444e889715fa 0x34044064afd908a 0x3a1612f828c9d07)) (q (w 0x3a1e43584ab113d 0x382e4508e0b1135 0x340a7839f0049 0x5c032806d0362) (w 0x32744cc77091e 0x14542644e8b8702 0x24f472e8dec9d1b 0xbc1b34e5d9ce6))))))) (q (q (q (q (q (q (w 0x27415180a49ce7 0x21042de88429d1f 0x283650688069d23 0x211a5fccbf9103d) (w 0x2e9c4034a0d941a 0x3a4e44988331116 0x1272520c2651481 0x320a74ac48f0086)) (q (w 0x132274bc03108a6 0x30c2745c8e31d16 0x2dcc69a4e999452 0x8c69a4e9b8462) (w 0x13245a9845b190a 0xcfc7178e9b0062 0x2274723888896a7 0xf4c74a4e2f913e))) (q (q (w 0x3a6c45682ef001a 0x24f472e8b530462 0x391e73884ca85df 0x2f8a74ecc7d03ad) (w 0x395472382ef1caa 0xbbe49e8e5d16a6 0x32581cb030061 0x133a5a9c231115a)) (q (w 0x18c274fc5b3061a 0xc2750c57d0aee 0x3a9674f8ea388b6 0x325c753c8e30019) (w 0xbbc72e893d1d53 0xd5e1ab889a9d57 0x123c756cb0f0939 0x3a7c20d83d31abe)))) (q (q (q (w 0x24f4118835916a6 0x397c72a82ef1cba 0x395420d8ea496a7 0xe7474b800c9d4b) (w 0x2d4c72e893d1d4a 0x397c72a82ef1d56 0x24f6197828e85df 0x2d4e06c80ff0185)) (q (w 0x25e44aa867511b1 0x2d4c28a84d09cbb 0x2d4c2684e5f8012 0xbbc4e880091d4b) (w 0x2a8c3cb4eab867e 0x2ce2757ce430f2f 0x134c2b78797149e 0x293e111822d0462))) (q (q (w 0x1b4470a818f1c69 0x15cc2c0888b100e 0x228444e8df90a5a 0x14141a28a4f1126) (w 0x23644e0888a831f 0x216c5518eaf1132 0xd140c7857d0aee 0x41c5f1850509a6)) (q (w 0xcfc1c68e5f1d56 0x32144e88dff163e 0x2706177842d0752 0x37743448b0914f9) (w 0x2c00486a30a32 0x12741538660949f 0xda2527ca4f06d2 0x134259cc661054e))))) (q (q (q (q (w 0x245a989c1149e 0xcfc58f89d1190a 0x225a4e0c2ef085a 0x1342527c89d1912) (w 0x38d601680ff1542 0xe8a72ece431cb9 0x397e177842d1c36 0x397c00483811d49)) (q (w 0x3aae28a8e5f85de 0x3702758c6b90e89 0xdb435b8dc18462 0x270473a84ef1d56) (w 0x397c083851305de 0x24ec34c8e009d67 0x19d43e187bd0ef6 0x3acc75ace431bf2))) (q (q (w 0x13bc2698345071a 0x141475582ef1382 0x31f459c4e5f9cbe 0x397c24e8eab0afa) (w 0x2ce6177842d1822 0x127459c8e5106d1 0x2704277842d1822 0x270672f82ef1d56)) (q (w 0x2ce62168c110931 0x3a6c0184e5185de 0x41c26085131cbf 0x27064e082ef1ca2) (w 0x203a728c04f0019 0x2cbc0064e9b8642 0x3ace1678e849d57 0x3a1275bc1350019)))) (q (q (q (w 0x3941474eb9859a 0x30c44374ebb81c6 0x206453588169d7b 0x3af443c4ebf94c2) (w 0x3a4433a4ebd90e2 0x12ac4344e919d7e 0xc4118856e9d7f 0x3b0608385131306)) (q (w 0x21e4761c4a70fdd 0x242048ea49d8b 0x19845978c4e9d4b 0x16bc22d8630989f) (w 0xbf41034ec78982 0x101c31842fd8612 0x38dc0e685b10b6a 0x3b2e4e882ee9d93))) (q (q (w 0x126249ec2611279 0x23843314ecd8a2a 0x1ba2768ce431d9f 0x3b32374c5190c42) (w 0x3b562168ed39822 0x24443534ed785de 0x126276cc5151d9a 0x3b761ad8edb97c6)) (q (w 0x3b7e0818107093d 0x3942770cedd06de 0x552771c65f0a82 0x37047704ee584da) (w 0x3b2c27789c10d6e 0xe8c1ed8c111dae 0x3702773c2ef085a 0xc5a774c02f1cea)))))) (q (q (q (q (q (w 0x7d40a68eeb9cda 0x3bb6130832f127a 0x3b842828bef1d69 0xe8c2c383451172) (w 0x13bc773838d1822 0x27047658ed709a6 0x1982773c2ef085a 0x41c71a4eef98d2)) (q (w 0x3bc62c083a29c6b 0x216276ec3591db9 0x1262779ce430f2e 0x8c45b98ef58982) (w 0x228277bcd591dc2 0x3bca531c89b14c6 0x15ec27784d31dee 0x27041c68c110746))) (q (q (w 0x3b5c2168ee71de2 0x1172765c2ef1d96 0xd8401885190c2e 0x63c018445d86be) (w 0x22b20c7c1070a26 0x41c0c78e371ac2 0x10b41d48383071a 0xdfc6ff845d05de)) (q (w 0x339c4e08ecb0702 0x24ec2528ebc9ac3 0x215c551854b0eee 0x8a41118207026e) (w 0xccc22e8ee1068a 0x3b2c1bf8381071a 0x10b41d485731bfe 0x35844e082ef11ae)))) (q (q (q (w 0x3af60e685b488bb 0xbbc6b088d708ba 0x3b2c1c183811382 0x1adc774836e88bb) (w 0x38d476683831522 0x13bc4e08ecb06fe 0x20926b0c2ef08ba 0x39a42684ed78956)) (q (w 0x356475e8d609cd3 0xe044e082ef08ba 0xc222ececb0706 0x63c6b0c35f0a32) (w 0x22442968a4e831f 0xe340c78ce6949f 0xea46ff838306fe 0x3b2c71a82ef085a))) (q (q (w 0x3b0424c418f9382 0xccc35d86889bff 0x27040c78ecd11ae 0xbbc22e8ecb06fe) (w 0x13440838ea2831f 0x16d471b88ad061a 0x1612751c3830702 0x11740c7839d1bfe)) (q (w 0x3b2c751838306fe 0x99c60b418f9382 0x88c103445d86b2 0x15f41d14c178452) (w 0x3b2e1308ee49bff 0xbac76e87971c11 0x5345014edd9c86 0x2802770c261127a))))) (q (q (q (q (w 0x3b8476e4ee59546 0x13bc6ac85830aee 0x30441d383a30912 0x37fc4e084d3071a) (w 0x3b76177842d031e 0xd7c1b086e90061 0x116c4d1800c8dd3 0x3bd42d982311d42)) (q (w 0x7343748ec90a82 0xe8c6ac83db0aee 0x37fc4e08c11074e 0x3b74177842d031e) (w 0x268e6b08e688dd3 0x394268845d1c89 0xd1446b80250172 0x305c76586609ac3))) (q (q (w 0x3916548833306de 0x1e5c72e87831d25 0x391471d8e431546 0x268c6b084d31522) (w 0x15f42c185770016 0xbbc216838d0752 0x38d41c18381031e 0x1e5e4e086e91d46)) (q (w 0x88c3308ecb05f9 0x38d41bf8edb0afe 0x63c37483831d46 0xbbc3cb8d591382) (w 0xc0428284d085fb 0xd1449e8c171a4a 0x69c335430185d6 0x15bc35c85890602)))) (q (q (q (w 0x3b6c5488231045a 0x35641ce82fd1346 0xe343cb848909de 0xe040c782ef085a) (w 0x3a8c71a838306fe 0x223a0c7c9c10dd2 0x22120d3c8870bf2 0x69e0d385f10bde)) (q (w 0x3a32177c9e310a5 0xbf620d83a3085a 0x2244180c4a510e1 0x1e5e1e98ecc8dd3) (w 0xb455042fd85fa 0x27062648e471347 0x2072692c4ef13a1 0xd2c7084d618286))) (q (q (w 0x1322708c8451062 0x391620d83a3085a 0x14b42a54e699c36 0x2cea746c8411d06) (w 0x21025b1c82d16c6 0x17e445d4b3d967a 0x211c44588931066 0x380445789e29d43)) (q (w 0x2cf2700c8951142 0x20ca59ecb630696 0x20e25b1c8470696 0x85c4228ea38956) (w 0x3a8459e86989d93 0x1ebc3d689791276 0x1fac25388749dbb 0x17e4315888a8fd7)))))))))) (q (q (q (q (q (w 0x2d94331487590a6 0x227a770ce111dba 0x47a770cee11c92 0x227e44f8b4718ee) (w 0x54c7648c91051d 0x12725a3c0070046 0x2d1c2ba8513078a 0x2d0c67c8045009a)) (q (w 0xe8c1d280211a6e 0x33e424e4b478836 0x3b9e26780211d93 0x2744774c3a7067e) (w 0x24ec43a86949de7 0x198c3d787ad12f2 0x3277ac2b710eb 0x145c31480310a4e))) (q (q (w 0x3bd442b4ef78a26 0x14141c6885b1dee 0x11415b80a09deb 0x3b745a18cf90cc6) (w 0x227c01084cf1c22 0x2a8c4e883a7067e 0x3be61c685051dc2 0x227e70084d3113d)) (q (w 0x352c3d282630019 0x198c63b806b056e 0x227c7088edd1c72 0x2a8c77a8ee11df2) (w 0x2d1c1ef85730b02 0x141417e818f071a 0x25e459e489f9cd2 0x38543318b630f5e)))) (q (q (q (w 0x2cdc4cd8b3a968f 0x224444e88310b7e 0xa445bc4831908a 0xcfa43ac875056e) (w 0xad26a5c4c91382 0x2f322adc6610ab6 0x845a18e11808a 0x106c1d183a5099e)) (q (w 0x385644f8d251a96 0x2f3471cc1011c51 0xf4c7644e699bda 0xe9c19f84cf0042) (w 0x34946a58e151cd2 0xd2c413489f913e 0x340bc80309a97 0x2aac4054e15855a))) (q (q (w 0x2aae031800c9017 0x39a601083a7091e 0x114764cbdf0019 0x203a76ec4cb1146) (w 0x20fa770c7f70f56 0x25f47708e83125e 0x1fc45bb87af12f2 0x162c3048a248fe3)) (q (w 0x38e42674a258836 0x22c6b14ee18992 0x9277ac49d0cc2 0x1b40328ec99d92) (w 0x3bee55580249df3 0x3bec77ec1c70061 0x198a77fc5b103a2 0x3a0c41f8b791262))))) (q (q (w 0x3be4498c217108a 0x2de44bd4e83871a 0x85c42288491df3 0x3c0618f8ef49093) (w 0x3c0e44f8a2507a6 0x614012823f0465 0x15042d68e690062 0x123c77084071dfe)) (q (w 0xf4c0c78ee90742 0x227c51285731e06 0x383a734c89f1ace 0x383e01583a70046) (w 0x383c1d08e83091d 0x28942b983db05fa 0x707ce69113e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(13,92367500042293),(14,224855228514332),(20,222656339492894),(26,1342132618984276011),(43,93091900048575593386844185),(45,139653412798563),(57,64079857652126527008161928),(61,51509836377268881955445993092006739986),(85,27505866598602031528951835),(102,139651399532665),(105,69827377897575),(111,117108794171540),(117,1657386792661917765),(118,37480500743609352773345321),(119,115463853326510728799469599),(121,126940679326662691903455254),(123,828748103612006536),(132,14295400541),(134,1121527164602958025),(138,195720317820963),(143,139652204839033),(144,126034132481866612198375459),(147,8560095491302897246344),(159,14899814502),(160,881445952768691939758376714258),(168,98967523492005),(195,4665513812750333806467795175899299),(198,229253677752355),(199,1062977619862528191),(200,14056689230934203318292),(210,7674750865952830988453),(211,1080992568865448047),(213,101716705083529),(219,70126220762173494508462216),(232,1058459173606678686),(235,71335294344902343740719266),(239,1342104578082299938),(240,1342130966160039973),(242,1148521271623344298),(244,1004406083547447455),(248,107605761603952953134563373),(261,1085496718316355754),(265,1342104577746755623),(267,139650057699387),(283,1736729),(319,11364045560524539461652),(333,11437553315291882373142),(334,8117526766917053014168),(353,100065759666233),(375,208922913775708),(382,1148546012782567618),(384,128657088520298),(385,71335294344902343942168755),(398,1638425),(399,13020618931),(405,9408839380075791401135),(407,112162871140533),(414,138551150198964),(415,14228742341),(422,136905372541112),(424,115463853326510728799469615),(425,589329282504743889796995547298),(427,5152326320066331323638861588832314),(436,139650796044470),(437,1564831),(442,1459212463790161989),(445,1468219113490415687),(446,1711436585461309493),(470,4685936919366223913033),(472,8338914723448055431363),(484,208915598319661),(487,9187334333254019203238),(498,8560311681679344820360),(521,139654621462654),(523,7343049350197241128486661276581930),(524,1711436585125912645),(525,13624737989),(539,15348263060567642005554),(541,1657386792527847503),(544,68623971425746554798507030023783464990),(548,14027415752),(549,1044948926493917320),(558,579413671530262612657850040474),(561,1612349146650714147),(568,1711436583984914485),(572,1121528810648576085),(574,752757008528485589079187308552),(577,1085496718383702214),(578,1711436585461260333),(624,4612100382032457539620),(626,1062978718233223331),(637,138553297944788),(639,1144046262788374758),(657,8154289629232989634696),(658,1071983718196175011),(659,855785096552505507),(663,26106159122),(678,208915598368797),(685,8597223174328460656790),(690,140203236507831),(712,136905372786872),(714,1878059875398467634),(723,8744815157811736830106),(737,195720250826797),(738,752757008528485587979675664392),(739,3416427),(742,1747458785142210588),(743,1720444884228071486),(751,140204713124081),(752,1153060609002479789),(753,138554573168874),(754,71939757254703061325463715),(767,3449141),(770,1630414673927848043),(788,104465954168979),(789,1603407919570575428),(801,140204444623080),(814,231453774987314),(823,1603343596932210761),(834,130306155331784),(841,4169446090902021226537),(845,4685981958111276548134),(846,38387453497865138430525490),(848,140203236516023),(863,213859441066002),(864,13134644792563941941321),(865,216058464321554),(866,1607854893543809118),(867,218257487577106),(868,222655534088210),(869,220457182003228),(870,224855362748446),(871,4612194985665668808784),(872,572015983461122086),(873,3481897),(874,3547433),(875,15532464787827211018276),(876,3252489),(877,213310356422684),(878,3481963),(879,217708402933788),(880,572019282264440900),(881,222656205258780),(882,124825206662251983023669283),(883,213860246470686),(884,136355147055210),(885,217708537167902),(886,130869835760325128897200163),(887,14094366441079263076446),(888,1153060609002741941),(889,3252501),(891,10920972421984172711972),(892,90069069184355891866329122),(893,3023205),(895,1603343596931948585),(896,98966247743540),(897,1067457028019355804),(898,3383643),(899,3416379),(900,3416411),(901,1416251146015517106566712997208465890458615848),(903,12282175583),(904,3252519),(907,14056842373115293614154),(908,1121500773102297238),(909,8080529691030267969683),(910,3186987),(911,3219755),(912,2449691),(917,810733705035440277),(918,12765570287955625025562),(919,136904701313193),(921,3547445),(922,4300326452619072284963998948040850),(924,3449143),(926,3547447),(927,3383611),(928,229254751731762),(929,8117526763618786795673),(930,140754199961781),(931,7010609527555859259557),(933,16107577515),(934,3219787),(936,1603402427918024802),(937,3252549),(938,3318085),(940,3187015),(942,3252551),(944,3187019),(945,8892375605648234561704),(947,1071985919098699949),(948,8670987648569087393987),(949,3449173),(950,1121513418693992601),(951,136904701452472),(952,586854307718535750471763902618),(953,1035950523265097878),(954,8892389116999288766630),(956,544994935116832809),(957,3449189),(958,3481957),(960,4464621033075992297528),(962,1720444884228038750),(963,13577366650333239763017),(965,3383659),(966,1062978720179642575),(968,9445818463007429746864),(969,3187055),(970,6789217068525479542932),(971,1148546012782600389),(975,3481969),(976,8523323608042938024083),(977,227055728476210),(978,959367887847751827),(979,25390246315180194898550802),(980,130306423758996),(981,11363757331797856657449),(984,563016481458847800),(985,76171182144862937689981130),(988,7822320315492702863515),(989,37782916629923850497703956),(991,208922041360497),(992,4612194957624632320041),(995,71939757146614470708412578),(996,38387564232380472663433271),(997,76171182144862936817508547),(1001,1612350796187099174),(1008,116561655562324),(1009,98966449619093),(1013,136353670168696),(1016,569508639837312589840790790212),(1022,8560194582591139291289),(1029,102266796671027),(1044,14966898847),(1048,5111781309108729951427243186831428),(1060,76775939968358010544046174),(1075,16644636824),(1078,119860995530845),(1082,343043510440602405035955163612139454447684),(1087,114912791191752),(1089,1144034160576274525),(1103,5030634340139807301380159997231290),(1105,112161730027669),(1106,100067638714425),(1107,117111143178393),(1108,117111143178387),(1109,13289054361),(1110,1071986469458452675),(1111,3121509),(1112,8781690634857973596329),(1113,215509513912350),(1114,2877989338365145890834),(1115,8338914723447854104771),(1116,15503966409),(1117,1720444884026351671),(1118,1148538865957069002),(1119,1148547112361484495),(1120,139104127639708),(1121,3383607),(1122,120960977551519),(1123,1071985919434211494),(1124,1062978719374139562),(1125,9187518980837935972488),(1126,2804125800877313556508),(1127,216059135492124),(1128,2878034374362090684444),(1129,3121521),(1130,1139541013624758459),(1131,139103053766828),(1132,107603696185707707914534980),(1133,15772475570),(1134,93695551328666912121307177),(1135,1144036913717919918),(1136,207265190395972),(1137,999920078253678739),(1138,66499000599488435621978266),(1139,8154316667325106069658),(1140,140203705983135),(1141,3481959),(1142,2941239),(1143,544968543952085028),(1144,3088741),(1145,1148557009375445199),(1146,140201558532283),(1147,7010609527555657932954),(1148,8191345281054270775475),(1149,140754468577483),(1150,1067474072664383642),(1151,1630363545428901930),(1152,1148554810352320734),(1153,16040845503),(1154,3121515),(1155,1630371791967707210),(1156,1085495069048692899),(1157,1630365194897940522),(1158,1071985917487964323),(1159,1148549312122773662),(1160,131404995747998),(1161,2711877),(1162,26374594578),(1163,702645664576864392),(1164,120960574726291),(1165,76170997623371307947630762),(1166,195720318345252),(1167,17114652855),(1168,3383655),(1169,31133455732197362363605012),(1170,11363757331797856657444),(1171,15503794326),(1172,1121496924677259414),(1173,38387453335714659312222246),(1174,1765463285496799278),(1175,195719982514212),(1176,76775940166519693489012804),(1177,208915598630972),(1178,140202431004822),(1179,855786745484386458),(1180,24093073464),(1181,3383679),(1182,918837140468826260),(1183,32644797429120939409686569),(1184,136904768397481),(1185,4464364296557258113044),(1186,1148550412171329694),(1187,9187527997933734797461),(1188,15975132598552018321428),(1189,1058467972921188506),(1190,120409812099222),(1191,210015244476478),(1192,127008828309650),(1193,2548021),(1194,3416445),(1195,1153061708514517182),(1196,15504007314),(1197,1058467972921286810),(1198,129207314800794),(1199,231454446207044),(1200,1724940787072729136),(1201,9482747978299647369379),(1202,1603350194404778020),(1203,8117553791813352095893),(1204,210015244378174),(1205,136902688022697),(1206,25569468472),(1207,25703686200),(1208,3449209),(1209,120960574922953),(1210,140754200436937),(1211,139104396091548),(1212,3416421),(1213,572023680512278584),(1214,3416373),(1215,886427939687426135477235540066),(1216,140754200436967),(1217,113262516822174),(1218,1071984270166999241),(1219,1153061707843354831),(1220,140754603008207),(1221,1148521271623344282),(1222,1612358493171146790),(1223,196819494158374),(1224,196819964190790),(1225,1612358493171146822),(1226,100065961246871),(1227,210563053944868),(1228,1144036913717919911),(1229,3137893),(1230,1720444883556876367),(1231,208915598811228),(1232,1035941177416278213),(1233,128656485163167),(1234,71939794188723605458084010),(1235,11585118262331840045082),(1236,140203236384958),(1237,2877975834164675854366),(1238,9482770506747238752425),(1239,495455339551440964),(1240,136904768397465),(1241,140754199945369),(1242,230905831325788),(1243,1148554810352296158),(1244,3137917),(1245,16712007737),(1246,210564866211932),(1247,17181909049),(1248,70730351792736862601781434),(1249,1071985919501590729),(1250,27918278712),(1251,1085495069049110735),(1252,7748648061243099940566988172492855),(1253,122059683864726),(1254,218259165700130),(1255,71939646596776409353871518),(1256,121510263562434),(1257,8781713157805590323373),(1258,9445872496305608679618),(1259,1040435979809480854),(1260,819753549076562071),(1261,1139543212782493909),(1262,1153060609002741948),(1263,563009333962121289),(1264,14295793757),(1265,208915598762076),(1266,195720653922372),(1267,828761849185206333),(1268,208915598762044),(1269,13208332681418425950249),(1270,8855482102657811251336),(1271,208915598770261),(1272,1612358492768493606),(1273,1657386792527667248),(1274,1657386792662171721),(1275,1121499673590669476),(1276,196271215042620),(1277,563012082405703716),(1278,1612358492768493638),(1279,486442641329111076),(1280,209464213651524),(1281,1053968769662468258),(1282,1148557009375559900),(1283,1148557009375559868),(1284,70730351788226115544826010),(1285,70730351792736862132076738),(1286,9297996781647626756220),(1287,1044962120432017571),(1288,8781690634857772146851),(1289,231454110531634),(1290,1720444884228071518),(1291,11946778787),(1292,9187293788211109855368),(1293,15704399981),(1294,936859236566106183),(1295,128658297348243),(1296,1612349146650828835),(1297,824251651280019592),(1298,614091105974102074567610114216),(1299,3449191),(1300,3137895),(1301,3137847),(1302,34156102471260893316792361),(1303,13208364209366475661353),(1304,1121523314768552072),(1305,195728975347780),(1306,230905965559902),(1307,72241988714110318246510746),(1308,1603340847884443689),(1309,128658296758419),(1310,990912328102273181),(1311,9150544428997608276117),(1312,959370086870974611),(1313,1067474072261599404),(1314,1612350796187099206),(1315,11363464596172608782377),(1316,1121496923267866760),(1317,563016480049299512),(1318,563016481123303480),(1319,76171477301774759427276868),(1320,209465488818270),(1321,4686036005156035477596),(1322,210564866080828),(1323,855787295844245658),(1324,5152326321881675633144491138433198),(1325,1616854396015837264),(1326,3121511),(1327,108208232837426736717086790),(1328,1711436584052023349),(1329,107603770026730496950288452),(1330,71335294326897291684176051),(1331,70730351788226115544768659),(1332,14295793685),(1333,1711436585461702748),(1334,1153060607526346949),(1335,1724940787072499760),(1336,8781695141208057520291),(1337,4685981961960171487302),(1338,4685981958111276613694),(1339,778263),(1340,11437981158905817260082),(1341,1818695),(1342,8338766090915047293074),(1343,855787295843999891),(1344,837767947586076827),(1345,71032767638504118662086810),(1346,70730351788226115544473747),(1347,196828621234246),(1348,15168102581),(1349,8670992153819391287450),(1350,9187523483888545759384),(1351,77077802650513079706960030),(1352,15168135351),(1353,1148557009912447198),(1354,195724143591527),(1355,11363464597822077575204),(1356,9408974521053518610654),(1357,128106594746505),(1358,112712626946228),(1359,1139543212782231701),(1360,128656686538949),(1361,15705358435),(1362,1017920730653180084),(1363,1153061706165346478),(1364,140754602614943),(1365,959373384130732181),(1366,14899732639),(1367,139103053717676),(1368,1638485),(1369,1736904),(1370,4685968447310783823923),(1371,1153061708514156719),(1372,140204444623079),(1373,1153060607727730907),(1374,9445872493556225515707),(1375,131957302050973),(1376,139641936584745),(1377,1720475121737383995),(1378,11585127268431583174682),(1379,8523251547150365376681),(1380,107606351922296704683540516),(1381,196819964190758),(1382,8670987641972017627331),(1383,116558434082900),(1384,1153058407294894249),(1385,136902688047273),(1386,140203706245310),(1387,563016481458839608),(1388,14899814595),(1389,1622111),(1390,210020009500782),(1391,210015244632135),(1392,1139515171880214698),(1393,13490479254),(1394,8670825501939333480611),(1395,1720444883825385566),(1396,1720444883825385563),(1397,208915598770267),(1398,855787295844130979),(1399,1053958868621434964),(1400,11363865418738669363250),(1401,8670825501939333480623),(1402,1711436585461702747),(1403,1153058409308160169),(1404,1458275),(1405,116561655308372),(1406,940910601334190783687191593080),(1407,210015244214303),(1408,11437481256048577101871),(1409,8670969634721742831774),(1410,1711436584051974173),(1411,208915598319645),(1412,139101912670389),(1413,9335110951675620638893),(1414,132507057873052),(1415,819742003801809045),(1416,1135019818724262044),(1417,1135028616360861876),(1418,8523251548799699968169),(1419,15168086163),(1420,14295793821),(1421,1135026967160651972),(1422,71939757218683061540380835),(1423,128107333345477),(1424,6936804533563573993620),(1425,103366442524835),(1426,1071984270166769859),(1427,7859249834636969795720),(1428,15772180658),(1429,9482711950605160300746),(1430,15168086179),(1431,15772065955),(1432,9372026984762298851546),(1433,139651399532569),(1434,139651399745662),(1435,1720444882952609847),(1436,128108004614341),(1437,195720318378052),(1438,881484036994646731914408919103),(1439,14899667103),(1440,13135225823437870047300),(1441,1004404981955256466),(1442,109411956125732189210689610),(1443,345768760504157697594550693127412781711416),(1444,1720477324451766366),(1445,100064081469499),(1446,891812792381931666),(1447,579424250922595948957863018691),(1448,9187564030580252770440),(1449,995400533492850834),(1450,8892402629447102578844),(1451,72846562340430663319314588),(1452,1630365194897940554),(1453,8818561578617231671459),(1454,89464975092337560468619289),(1455,1004422574141300882),(1456,109962438058024),(1457,9297996782744386895935),(1458,819747501359702073),(1459,959377234770280594),(1460,124805442617490),(1461,1044957722989633672),(1462,140202699505838),(1463,17114587310),(1464,117111075815572),(1465,8781713157803979694253),(1466,11437260581316170539046),(1467,1693453527530406009),(1468,98967321780281),(1469,229255087276082),(1470,126458065084500),(1471,4058747612061388652585),(1472,179774580604946),(1473,38387010757986372278476850),(1474,140754200355017),(1475,208915598368813),(1476,113261375856791),(1477,140754199961753),(1478,93095405637018588191014948),(1479,127006949097630),(1480,1153058409979633848),(1481,1144036915529965726),(1482,131956831412335),(1483,11437553315291949621270),(1484,7859159753297432559769),(1485,990909029500248243),(1486,9187437918794227794073),(1487,995415378645057725),(1488,1720507014486941790),(1489,1080992566852010065),(1490,27506124907062259125338139),(1491,13208440772759499759657),(1492,14966595740),(1493,855785096552530073),(1494,9371990951566763573449),(1495,31132717844412317951049746),(1496,1878054926790713394),(1497,14899667097),(1498,140204713124024),(1499,139648178307145),(1500,126038375449184045097173033),(1501,1004406083547381919),(1502,127007083389081),(1503,206720266993785),(1504,109961364021272),(1505,14630772831),(1506,120960977592474),(1507,881506398395621404264207106084),(1508,1736825),(1509,102266125508775),(1510,139102919499924),(1511,128657827389637),(1512,1153060608599883932),(1513,98966248038452),(1514,1603350193733214249),(1515,1603340845535633449),(1516,136343267483689),(1517,202317723713613),(1518,11363577187812761837597),(1519,1071986469458256035),(1520,4612172461069388365874),(1521,122610244763806),(1522,11274723365),(1523,1711436583582261301),(1524,131949919068267),(1525,131957099847791),(1526,140754199847065),(1527,1062978720179380399),(1528,210015244656719),(1529,13245014476742516326422),(1530,138548666662997),(1531,1085498367583994057),(1532,9372026982009962094644),(1533,14898610200),(1534,1139539913106489500),(1535,12175256455500821782597),(1536,12765570287405265018909),(1537,990909028090732696),(1538,15772041379),(1539,15772082339),(1540,15168102547),(1541,14021128846211247677481),(1542,67405731997307390244651154),(1543,8191345281055881330840),(1544,128106796474565),(1545,1630372891680661546),(1546,4612194979067524980777),(1547,8707723493685574607012),(1548,9408897926320587399322),(1549,1144045709810909342),(1550,8781708649256550097071),(1551,13208364209366475989071),(1552,8670825501388973662362),(1553,1711436583985127484),(1554,1878054926387961875),(1555,69520023853916902279889046),(1556,1148550411768807614),(1557,1148547112294277310),(1558,71335294344912241560248522),(1559,1148557009375445182),(1560,1720444883825385534),(1561,1148518522240155807),(1562,1153061708111863998),(1563,1387139475112747028),(1564,999899183438823573),(1565,75262569062031781549850772),(1566,66801195160903945496641682),(1567,102266259726501),(1568,851282594758877330),(1569,981897982089142466),(1570,130305551278274),(1571,995399983804268701),(1572,851279295821291666),(1573,8043739782374401204373),(1574,544997684500004920),(1575,129207784456373),(1576,13020602547),(1577,1040442027056234642),(1578,8781695141208057569449),(1579,1153060608600146101),(1580,1153060609002799291),(1581,1040456321512710295),(1582,1085498367583789209),(1583,7859159754946901352601),(1584,130306960498860),(1585,136901614280841),(1586,136904701288617),(1587,106665178718370),(1588,13020651699),(1589,8744675526429528965284),(1590,918837140670292132),(1591,131405465313438),(1592,574474002033287802400930152614),(1593,12148170806),(1594,8781713157805590503619),(1595,120960574726297),(1596,130307363242181),(1597,32644797429120389653872681),(1598,124808261599429),(1599,202867143884868),(1600,4169459615997574684745),(1601,990912328102273171),(1602,124808798503109),(1603,1144034165945254038),(1604,563012082405703748),(1605,208915598639181),(1606,195721459228708),(1607,8080520683831013228691),(1608,138552223965370),(1609,1035952722691031239),(1610,569516497928940579173858312344),(1611,1058467972988494019),(1612,136904768413849),(1613,1711436583582269469),(1614,15168135349),(1615,136905372377257),(1616,1153060609002922204),(1617,126457461932231),(1618,114861087773932101982724203),(1619,1121528813870047413),(1620,1121500773102297254),(1621,4686036005154961473596),(1622,878300893853974677),(1623,132506923622601),(1624,1720571878760570927),(1625,563012082405646404),(1626,563012082405646409),(1627,120960574890179),(1628,64079857656643871671869592),(1629,7010591510958326489251),(1630,7859159751647963676825),(1631,8781713157805590405283),(1632,1139540462862295221),(1633,94569476980901),(1634,819753550150434983),(1635,122060556378259),(1636,1711436585125765173),(1637,7859128224800700661913),(1638,210015244574799),(1639,37782916625420250870333460),(1640,810737553594581141),(1641,100617462005913),(1642,1148520721666203814),(1643,8560244123836442230920),(1644,1153061708111470767),(1645,140754603040975),(1646,41376886793488085464959554867162308762),(1647,1135011022027194517),(1648,7416419872882214289558),(1649,7010591510958326538409),(1650,14899470489),(1651,1135029166586626245),(1652,16107839691),(1653,9298239999120672194769),(1654,126457259802709),(1655,131951596798037),(1656,126454038577237),(1657,195720318345284),(1658,1736856),(1659,1153061707239186583),(1660,102265051635863),(1661,1135028616360984749),(1662,8191340768108593004690),(1663,860289795624386711),(1664,837761893560393765),(1665,594280738954618916048625680437),(1666,1053963822665654466),(1667,4686036005155968368732),(1668,4058770141606411051078),(1669,986386185600532627),(1670,7342702750563246543845719276347490),(1671,97318457401512),(1672,8855247873140889280564),(1673,8818602112113389314100),(1674,1144016572014460980),(1675,7047457964312231051411),(1676,106663500832919),(1677,77380144857966262831407277),(1678,1153061708514443471),(1679,8634112153374935605300),(1680,14899863753),(1681,66196215737755668879589533),(1682,1139532216458059970),(1683,1148544913472209071),(1684,106665178718354),(1685,579423343010606505986220114079),(1686,9187550532427431878822),(1687,119860459299015),(1688,9445872505652464279733),(1689,860282098304696475),(1690,71939794188730202729169068),(1691,986405430141468826),(1692,1076460377775333538),(1693,121508518387863),(1694,9408839397119228428474),(1695,77077839544019370745839802),(1696,9335124487216131555484),(1697,208915598762069),(1698,1067454278904684692),(1699,1135028614817333420),(1700,1135028614817333413),(1701,7822239212209657339963),(1702,633902376736029476273035395222),(1703,140202699612334),(1704,8744603467186022228116),(1705,77380587426671405947003028),(1706,103915929772194),(1707,959366237238042777),(1708,121510733455532),(1709,9335137999664885350570),(1710,9408884439712907468966),(1711,120960574496915),(1712,1135006070465699877),(1713,129207851565202),(1714,15772442770),(1715,132507192090782),(1716,55012692590050775334330425),(1717,7010609527555859259555),(1718,5131989433243117727418520215707794),(1719,990909028493385881),(1720,614082641722238621718240624804),(1721,1148557009375371451),(1722,139101912670395),(1723,539799590273130441112164728978),(1724,1153061707843092655),(1725,563016479982190648),(1726,7674750867053080805528),(1727,208915598811227),(1728,1153060609002799285),(1729,9187325324955051434147),(1730,1148544913472151727),(1731,1153060608667197621),(1732,140204444623049),(1733,136902688039081),(1734,136901614297225),(1735,8670969634721742938284),(1736,77682376290325531360313508),(1737,8523224525002509721750),(1738,9445881516148173267102),(1739,72846488553457668425375913),(1740,1148548761762881719),(1741,801725406336155795),(1742,1148557009375371445),(1743,9408879910273146044591),(1744,1071983718397452454),(1745,229256563884123),(1746,64079267288767121828520082),(1747,127008828047506),(1748,14020660531781639405628),(1749,855784546662473897),(1750,9408839389971127525534),(1751,9408974521053518479550),(1752,1040432131384615062),(1753,1040435979809628329),(1754,584378731273516566066379456674),(1755,9408915964908688171167),(1756,77380144857964063808143528),(1757,132507192058014),(1758,131407411994782),(1759,122059079737491),(1760,9445818463005819003055),(1761,69823325328075872181706888),(1762,127008828219543),(1763,127008828367031),(1764,1071983720075387046),(1765,72241878051680066983215262),(1766,8781690634855624491154),(1767,140203236335790),(1768,127006948999314),(1769,9408668240539762811033),(1770,7010591510958125162646),(1771,77077249104074580899995798),(1772,959374484850278546),(1773,1148531167496429742),(1774,140201558532279),(1775,7010587004609718722710),(1776,124809335447747),(1777,860287595661549730),(1778,6936804533563641110676),(1779,9335011869184880877721),(1780,1022418282630906004),(1781,1148547113099706558),(1782,1053963273782206618),(1783,126459072544918),(1784,544996034964029478),(1785,842270998262964375),(1786,72846562340430665466871964),(1787,76775645036643200524779588),(1788,76776087785534663959494724),(1789,77380144857966262630260912),(1790,9372085536505726861532),(1791,9187564044324349452482),(1792,9372081025201866506308),(1793,15503605923),(1794,15168135331),(1795,76775645036653097337471014),(1796,623991299749885082857206480954),(1797,628949711139100025437411065924),(1798,4685954936513512267817),(1799,2810231495170665257673642527998183967896846504),(1800,1139531116543434899),(1801,15503679651),(1802,510089936098419493731738828946),(1803,881484038617951225741583335492),(1804,1053958874460004458),(1805,128108004450501),(1806,1612349146919657510),(1807,1071983720075411619),(1808,13135216819544397938756),(1809,42208100627673148689394718033385652286),(1810,138552693194873),(1811,9372080998817211940988),(1812,102265185853589),(1813,76775645018614514136187005),(1814,76776087785532469097693352),(1815,9372081032906099441784),(1816,136351657132089),(1817,1148531167496462510),(1818,1053962722549948575),(1819,1062978719843868847),(1820,122608030015637),(1821,5152356033651507408373378666446916),(1822,14130777976444977340457),(1823,68311208692247067823997091),(1824,206720401080441),(1825,138554573144173),(1826,999919527222878402),(1827,8191345281055881379998),(1828,139648178307193),(1829,4464621031424040296501),(1830,628948502213280384418615115844),(1831,1144052860529279160),(1832,7158138430403755819156),(1833,999920078253711519),(1834,120960977461407),(1835,102264782626874),(1836,9371900854832117121176),(1837,1711499815500619836),(1838,126039814934830801083924548),(1839,71335294254830351528968350),(1840,76473265944722269415891090),(1841,76776087785534669865943166),(1842,116560715784250),(1843,13208377722364716572713),(1844,337600155766169589365440685044340402487454),(1845,5050909321196418182810300444950690),(1846,986394983572717723),(1847,8117553791814291906722),(1848,990909028493410459),(1849,932350138709885086),(1850,128107132076229),(1851,6936791021115222990996),(1852,9298212981914779746415),(1853,128656283467882),(1854,106664910143639),(1855,8597142115583421505698),(1856,8191178623127234265239),(1858,828762948898160788),(1859,139654621364350),(1860,36558090532566326410640192794772422818),(1861,8191345281054807646370),(1862,107603031859696990631264314),(1863,7047480482860056608904),(1864,114856808354489731648561244),(1865,886441239089080152942978261116),(1866,120960574865555),(1867,67405731997299143102152851),(1868,1616862092395864126),(1869,98964435607611),(1870,4787230559942928534560860313845922),(1871,589330793994158900944882360507),(1872,945862360974778408338099003516),(1873,109963646017594),(1874,71032583252144118314819770),(1875,8191345281054606319778),(1876,8670969634721742938274),(1877,129205636866194),(1878,891812792381931669),(1879,76171182126845783622516804),(1880,9372081033455854870709),(1881,824258248618221716),(1882,628949711139099950663372144702),(1883,68311466946661350978650258),(1884,824258248953856148),(1885,995395035397914781),(1886,8707921672961711890605),(1887,138551887888505),(1888,8523413698179843539135),(1889,139648178307157),(1890,139652205052030),(1891,42207857228854686786719680753169031342),(1892,71939794188731302441877650),(1893,102816351060133),(1894,17114554566),(1895,544994935116955704),(1896,76171182126785858426667064),(1897,1148546012782624965),(1898,1148546012916965573),(1899,109963377582134),(1900,1153061707037794462),(1901,120409812222110),(1902,4827797864400223508029717484159125),(1903,13289119903),(1904,990912328102264981),(1905,8670992138421866250388),(1906,1716000116324532292),(1907,8117553793464096309434),(1908,66499000707580875268178106),(1909,66195846807381092850811042),(1910,66196215769284165007417492),(1911,15168192699),(1912,8892380094404589273257),(1913,8080628776270659338426),(1914,1058454777103835314),(1915,8228234251858234245303),(1916,6641584541099946262622),(1917,7859231816388424515733),(1918,1058459173740961950),(1920,129205905408183),(1921,41210956514424998664843452134551117992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441140,get4 s2441140 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441140 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d40518c4f00dd 0x132c06a804519f2 0x141462788489d07 0x16a42478a3f1d06) (w 0x383c2f588c5067e 0x28941ef8f031cd2 0x3b22707c2fd113e 0x123a734c0b3017a)) (q (w 0x10841d28e839dc2 0x383e7078ef10b02 0x16cc764c4070061 0x359c32881f3047e) (w 0x1fc44224eff8d6e 0xa3c043821710b2 0x7f42d8865f1dc6 0x194400681f303f6))) (q (q (w 0x3bfc35b8e6917be 0x15040e585b4810f 0x2124132804e8fe3 0x2f42688505020a) (w 0x24c2424c7f1001a 0x17ac42485a9189e 0xf6c2b98eff010e 0x12246ac83a31de2)) (q (w 0xe34707842d13a2 0x16c2043c2fd113e 0x3217ec54103a2 0x212624e83db8086) (w 0x2122498cd251dd1 0x2c24070833b17be 0x18f449883a1179a 0x21c6928ca10d1e)))) (q (q (q (w 0x227e44f8a2507a6 0xe94498cee11799 0x227c77885810842 0x38a2043c0871a4a) (w 0x27046f6848f0a36 0x21c3cb858c913f 0x2d965b28b46944b 0x104c4188d69168d)) (q (w 0x2a04003855b02a6 0x23142828b4319f2 0x8c26484cf1dc2 0x27441d3833f0042) (w 0xa3a2adc587071a 0x11545504d6983ee 0x37b471c848e9c1f 0x98c70149c19382))) (q (q (w 0x22c03f8b649dd3 0x126424e800d0a0a 0x293c70085871dd2 0x210c2968c8896cb) (w 0x2d9410b8e271082 0x28942ad89c109a6 0x63c1c6858d07a6 0x2c7c766455b810e)) (q (w 0x227e76a889f144b 0x2d962678a3b1685 0xcfc010857b0992 0x2cf2713c3a7074a) (w 0x34c42a499b9336 0x3b564288859167b 0x389a77fc14f0511 0x1f3456e4e279382))))) (q (q (q (q (w 0x15ec55181a71cba 0x10b47008c110746 0x156c44f8e2709a6 0x33222adc087071a) (w 0x7440eb489f915e 0xcfc01185b5118a 0x14e43c689d1074e 0x15bc0e38bca915f)) (q (w 0x145c0188dbd0b62 0xf4c29c878d0932 0x21c2c6858715bb 0x4040184bcb8ab6) (w 0x39142d78d370c3e 0x14e4457841b0746 0x2052457c57b0f1a 0xdf641f888706fa))) (q (q (w 0x2062713c0bd0019 0x1612781c84314c2 0x2f2c4578f058f2e 0x18c2783c0870ab6) (w 0x391c76e8f098056 0x3b762648407091e 0x4d2785c10f0139 0x12bc3f64f0d8292)) (q (w 0x22bc70d85849e1f 0x3c46043855b1796 0x2dca789c16d0269 0x344c40e4f158c46) (w 0x39043d7897d04f6 0xbf45ad81370586 0x2d6e77a880b001a 0x345ad82691d59)))) (q (q (q (w 0x21225adc0510062 0x18c5ad4d138a82 0x344c012806900da 0x71c789800c96b7) (w 0x53c018800d04c6 0x16c5314ead80ca 0x198c3d7897912f6 0x3c3400680610586)) (q (w 0x71c2d885eb045e 0x16e6898ef50a0a 0x1bc04b81490361 0x16c023849d1092) (w 0x8f40e385b1045e 0x344c5ad801f1d5a 0x298a02dc5130062 0x198c4bd87af12f2))) (q (q (w 0x197c027807f0586 0x3473f85eb0a52 0x71c3f88b730b6a 0x123c6ac84c10986) (w 0x14141ef838d00b6 0xc41e98ef30742 0x20aa02dc8af0a26 0x210a415c83f166e)) (q (w 0x20ac2f8882f166e 0x3c1c02d8e2e9057 0x2f2c45785851e22 0x3c4428b80870ab6) (w 0xaf416487d880b7 0x16bc11585b48ab7 0xcfc58f8ee694c7 0x2d6e02d8d25074e)))))) (q (q (q (q (q (w 0x2f2e41686e1105d 0x16c69289c116b5 0x344e173879496b7 0x21c4578add0b19) (w 0x145435d48af96b6 0xf4c77986871c8e 0x349404388af0b0a 0x15041ed48af80b6)) (q (w 0x2a842008ed295bb 0x349445788c5005a 0x21c34386bb00b6 0x3202dc05b1a4a) (w 0x22d2043c0310a4a 0xbe41a383490376 0x2cc012452585ee 0xbdc10a81be915f))) (q (q (w 0x7ac31a4b5b85f2 0x3a405841eb8c72 0x133c28c8aa09cff 0x31bc75b4ead8996) (w 0xb341444eb78b62 0x74475b4ed384be 0x30b62038c2c83a3 0x1a52773c069091d)) (q (w 0x3f4266482b9056 0x3c1e07e84a0899b 0x20ea266c1050999 0x32788c84709c6) (w 0x6c40b4f138092 0x33e426548419082 0x3c6622b83c49e2f 0x17e44284f1b8936)))) (q (q (q (w 0x21ba78fc8531e3b 0x25c15a4f21894a 0x2eac64a4f23855a 0x28a47504f2584be) (w 0xc7c3304a299d26 0x3a8674d88369d27 0x3b3456a84590789 0x3ca675086789e4f)) (q (w 0x3cae26788c51501 0xa3c14482dd00e1 0x3cbe09487949e5b 0x97c1688e850cc2) (w 0xe8c2168e829e63 0x340c4064f338836 0x28943cb8f32901b 0x298c6168a58944b))) (q (q (w 0x340e0168e2894b3 0x3cd67708ded1542 0x32ca79bca291141 0x223444d88790a56) (w 0x2c7c7794cb39142 0x3bce1ed8c26963f 0x123c1e98b2f1091 0x18ac4294f39963e)) (q (w 0x3cee51487cf0ef6 0x3cec5a485051c35 0x1d1442d838d1e72 0x289402d85830d72) (w 0x14a464488549e73 0x3abc42c838d189e 0xe3479c84d310b2 0x16c2c18a251c5a))))) (q (q (q (q (w 0x3a0a757cb1f1e66 0x37fc2168e838836 0x16c58f8eaf0afa 0x3cce2bb8f329d5f) (w 0x3aba79cc217106d 0x2c7e02d8b1f1e66 0x19847708f2f1bd1 0x1a1c33283a50b06)) (q (w 0xce458484211e56 0x2c7c692805b0d1e 0x1a3c58484211262 0x2082498cb1f1a4a) (w 0x85c3fa883f01da 0x15dc76e8ef7101e 0xe9c1d189c10b06 0x199435a8931153a))) (q (q (w 0x19c469286870d1e 0xe3402d8a25163e 0x298c318405b831e 0x182c6fa47f58b5e) (w 0x24c671f80309043 0x1c6416884cd1c29 0x234665888d0899b 0x21644fcc9f90c55)) (q (w 0x73c188831b0dd2 0x132446285130062 0x9841c6800d09ca 0x33040c7833f1906) (w 0x98470146e980b6 0xcfc64186e9001a 0x138c43846e980b6 0xc440928f2c944b)))) (q (q (q (w 0x396c42c4b1f84c2 0x390c2a3877d0f8a 0x2c7c18d8d259546 0x15f42bb800d09ca) (w 0xe9c1d280210dd2 0xcfc6418cc1071a 0x1ba64e8805b031e 0x9418881c90019)) (q (w 0x219a58fc261065e 0x1b40328b1f0742 0x1ba40c78c77091e 0x16fc4294b1f80b6) (w 0x7240e685429bd3 0xcbc01283110cc2 0x37d603682610742 0xf1426689950939))) (q (q (w 0xe8c7228d370a26 0x9840c78df50836 0x19463b805b163e 0x32266c6e9091e) (w 0x1942668b1f9c06 0x16c3748261091e 0xcbc3a3893c899b 0x133421684891ab2)) (q (w 0x16c0c782610dd2 0x1ba60ea8318899b 0x1d1e44c85ef1141 0x3b426fac24f0d25) (w 0x201a70ac1b1056e 0x6741194d619ac2 0x17e436b8a349c7f 0x1fca51ac14317b2))))))) (q (q (q (q (q (q (w 0x1fce127882f0dfe 0x14f4498817b0061 0x116c2b74bd984da 0x17bc4b04eaf88ae) (w 0x17bc3c04961942a 0x215442b885308ca 0x323c0c84b1c62 0x37b40608ed19c26)) (q (w 0x9bc3304edd80b6 0x3cce199868e9e5f 0x16c79dcf2f0019 0xc6279ecedd0a72) (w 0x75479fc031017e 0x1e345f78f3d04da 0x3b7602d818f1dba 0x132c21080b90049))) (q (q (w 0x2f3c7374f3d8992 0x3d0e02d8e8b1e83 0x3d1644889f91139 0x162a782cedd1e09) (w 0x8ca3cbcedd0f2e 0x18640e7816d0482 0x160420d88bd0062 0x3ab405f8f050f2e)) (q (w 0x1e5e7a1805b031e 0xe34330812f1c29 0x5242c283df1546 0xccc0fe8e2f0b0e) (w 0x9b479e81c90622 0x38be0d386949c2b 0x1ef43bd893b1682 0x73c5f14b418f86)))) (q (q (q (w 0x396c18d8ead8622 0x9b41c68df91682 0x2f3c4628dfd0a0a 0x3b747a187971c2a) (w 0x152a5a0c05b031e 0x25e45518e171ac2 0x215c6b0cbbf0f5e 0x72418883331bfb)) (q (w 0xe347228f3d0b02 0x3d0c13684cd031e 0x38565a08edd00b6 0xe3418d8d611e89) (w 0x4cc28989309ac3 0x35841888aed02a2 0x3b747a1826d031e 0x16c70a8bcf118a))) (q (q (w 0x27e44504151899a 0x2e41a14931912a 0x16c70a8bcf099e 0x5447788023099a) (w 0x9b40c78ead1682 0x38545e788c51e86 0x17e4400415180b6 0x347c2a581430ffe)) (q (w 0x1ebc4bc8aa31df2 0x28d44444d61977e 0x358440d8891100a 0xccc01283a10826) (w 0x1a3c282838d0636 0x3b743cb84cd0b16 0x38545e784cf0172 0x8ca209c15100b6))))) (q (q (q (q (w 0x19245f1879782da 0x1a3c55e83070c7a 0x5442098581074a 0x38545e784cf118a) (w 0x2d047a1805b031e 0x8046b18eb682a3 0x73405f88e311f2 0xe946348310874b)) (q (w 0x132c6c78407039a 0x54402d818f0992 0x30460c8e96874b 0x13a209c51b04de) (w 0x9b43744649820a 0x133c18385b48dd3 0x343248e96946b 0x7340e9802501c2))) (q (q (w 0x131c3748c670632 0x9b45724649946a 0x197c2638a82957b 0x1ba2572ce6f1507) (w 0xc4a5a0c4e5098e 0x2d046b1c4c718ce 0x5440c7805b074a 0x5441d28b411cde)) (q (w 0x192270ac18f00b6 0x38545728a350842 0x16c0c783a51682 0x358c737415182a2) (w 0xe960c7805b157a 0x16d2324cc690625 0xe947534a35861e 0xe9602d818f157a)))) (q (q (q (w 0x16c5a08a831e75 0x16c5a08e6f031e 0x15040e84ae5831e 0x2fc1008407001a) (w 0x13242658d8f11f2 0x16c1d28ae511c6 0x93c15c894883a3 0x9b475643a58efe)) (q (w 0x2b965e788c51cde 0x35aa6b1c06f091d 0x2b947458f3d04da 0x2b960e8805b031e) (w 0x37fa0c3ca91030d 0x2f3c26780b91622 0x16c266815115ca 0x396c46c4d6b83a2))) (q (q (w 0x1f3c3e6877b12aa 0x2a8c49881a70d2a 0x14141c68d6b11b3 0xc1418d8f411c06) (w 0x2b940e88bcf099e 0x1acc55b4d6b80b6 0x3a9e58883a29c2b 0x3c8c7048a011cb5)) (q (w 0x3a9c2c1848f1892 0x2a8c721831b071a 0x3a9c58883a69d4f 0x19840978e1505d6) (w 0x380c6b585190062 0x544266818f1e82 0xc1405c88c51906 0x2b940e88bcf099e)))))) (q (q (q (q (q (w 0x29bc34a4d6b80b6 0x22545d1888f034e 0x21542dd896094df 0x31fc31c4ea794de) (w 0x226c23285bb0bda 0x29bc753888d10d6 0x8cc11a824b0b06 0x4bc27f85130062)) (q (w 0x1984294800d1c06 0xccc34386af0d6a 0x231418283071ad6 0x14145e78c83099e) (w 0x54402d818f071a 0x396a31ccae503a2 0x4bc7918e091dca 0x160c24781871892))) (q (q (w 0xbc722833f1c86 0x380c19982011bfe 0x23e42108aa1060e 0x13242658e8b1e7a) (w 0x2b9418d863911c6 0x13340c7838d03a2 0x5460a8805b05d6 0x23146168a630061)) (q (w 0x215c718897a830f 0x67411981d18bd6 0x8ac6fd8024899b 0x3c7c4bd4639838a) (w 0x23e64988f451c62 0x29be226845b0ca1 0xc4410382670999 0x90c5378031038a)))) (q (q (q (w 0x74432842438a0a 0x144c54880310482 0x63c1218025084e 0x162c05c85050706) (w 0x1d0c47c41d19d0e 0x90e18d838d0752 0xe7c71289f91c31 0xadc0d880170486)) (q (w 0x19442f58c6f12f6 0x144c0188e750482 0x74418d8d551e8a 0x63c1c6858b1d0e) (w 0xe0c0c385050016 0x5441c084cf118a 0x7442c08dfc83a3 0xe041c18187071a))) (q (q (w 0x27e443b41d182a2 0x25546d48e190952 0x19442f586950f9a 0x3d144988427073e) (w 0x18e4188831b065e 0x162c28980310482 0x984282818f071a 0x7cc53780308487)) (q (w 0x941978311038a 0x74413082430736 0xe0c0c380b9031e 0x5441c084cf118a) (w 0x99c6628eae83a3 0xc453781f30622 0x8fc31c82068487 0x3aba254c3830486))))) (q (q (q (q (w 0x2c266c0310302 0x24c6110856e8e87 0x1d0c572c6150ca2 0x12a401284271522) (w 0x2c0aa838306fe 0x7f473a86508953 0x144c0188615004a 0x2e42ba818f0952)) (q (w 0x5441c088c5099e 0x63c2548b1103a2 0xe0426788c50172 0x12a60e8857502a2) (w 0x90e005824303b1 0xc44121821f0c71 0x91453742438706 0xb043fb46398062))) (q (q (w 0x18e2616c8230e87 0xcbc196842715ca 0x15d425482610486 0x23141bf818f03a2) (w 0xe0c0c384cf0172 0x2f8a0e8c1510702 0x38fc1034243838a 0x27e440b44a9838a)) (q (w 0x138c5294639903a 0x5ce0b9823294a7 0x39320e8c6b703a1 0x257c3e78e2f1522) (w 0xc424afcaa31c86 0xc6c4af82610486 0x16141cd88d9004a 0x2314282818f071a)))) (q (q (q (w 0xe0c0c384cf0172 0x90e0e881510702 0x257e4298a1510a9 0x9847184c7f9276) (w 0xc442f5826712f6 0x5d40e2823d0466 0x35ae28285130062 0x224444b86c51675)) (q (w 0x216c2828d6b0d8b 0x16341c68e43031e 0x2e41cf8025073a 0x216c63f87bc9ad7) (w 0x390c6b5831b0cee 0x31fe1c685051bf2 0x1b126b5c3050cc1 0x31fc6fb885b094a))) (q (q (w 0xe340e882431c86 0x61c26788c50a0a 0x14540a883810706 0x225c2dd86c483a3) (w 0x35ac34742439122 0xe0426781d10706 0x8ac2b741d182a2 0x31fe0ec86c5844e)) (q (w 0x35ae29685ef1901 0xea26fccf1f0d29 0x245a180211382 0xe041c18187099e) (w 0x215a6fdc15103a2 0x216c43ac15310ea 0xe346fd85730b02 0x310477085050016)))))))) (q (q (q (q (q (q (q (w 0x245a1801f118a 0xe041c18187099e 0x38c26fdc15103a2 0xadc24e8e89010a) (w 0xe34121897b10ce 0x15bc2f5822502ea 0x216c289803102ea 0x2c1d485850b1a)) (q (w 0x37f6282838306fe 0x37dc42d84a50485 0x37ec6fe839d0487 0x61c4628505071a) (w 0x245a180210706 0x5441c084cf03a2 0x129457d4b438a2a 0x39d4572803095f7))) (q (q (w 0xe0c1bf85130a2e 0x133c4628e6095cb 0xe0400481d11686 0x5441c084c902a2) (w 0x1ee63dc84ce83a3 0x7141828ecb040d 0xdfc76d8661047e 0xe0c0e888c50afe)) (q (w 0x133c05c839f004a 0xbba5a1c1510702 0x385c3be84e30f8a 0x213464e8aa31c12) (w 0x15fc1c68a9105d6 0xe041c181870ae2 0x2d0e0e88b4302a2 0x7445a186b50d0d)))) (q (q (q (w 0xea40108c0c9687 0x61c5a189c0981b 0x37ee0a883810706 0x146428d89450d51) (w 0x1f3c3bd8e8c928b 0x30326fecdf9042e 0x7442be80091bf6 0x2d0e0a883811686)) (q (w 0x303659d8bd71001 0x3b2c10382251261 0x7142c48661060a 0x12a418d88d8844b) (w 0x8942bc823d09fe 0xe341ce839f004a 0x38ea112c38306fe 0x2cec40b44a99daa))) (q (q (w 0x1f3c46cc77b181a 0x23643e149319c86 0x2194251887291b3 0x21a46b58876981b) (w 0x138c4134d6b9126 0xe044628be29bf7 0x385e498895e97c7 0xe34731866104c2)) (q (w 0xc4413384a89c33 0x9469281c50636 0xe3470c839b0aee 0x35aa1cdc5050706) (w 0x390c42a885101a6 0x160c2bc84a99cc6 0x63c5f182250736 0x14141c1818703a2))))) (q (q (q (q (w 0xe0426780b91686 0x2fd443b422582a2 0x89628a82248737 0x3b6a5f1c45b0c5d) (w 0x145c0184bf58a2e 0x1ee26b5c5131a4b 0x266c71747b98056 0x38b24cdce231452)) (q (w 0x15dc659899b1d62 0x35ac4e087b90b06 0xe0c0c381d1071a 0x2d0c28281510702) (w 0x31020e8c515044a 0x133c4628661060a 0x74426442258d1e 0x241c08383044a))) (q (q (w 0x72418c415182a2 0x319c49b41d184da 0x130c6ac87b983a2 0x63c02d842d074e) (w 0x298c6b543a782a2 0xe9c1c181510982 0x23e435b8ae49337 0x35ac0e283150636)) (q (w 0xdfc282838d1d9a 0x98427783a71336 0x130c6ac893704ce 0x3a1a47cc18f02a2) (w 0x23e47218ecd0f02 0x63c49b826104ce 0xe744cd837f0986 0x54427783a71ab2)))) (q (q (q (w 0x127404288668f03 0x12ac6d448f994fa 0xc6c6fc87cd12aa 0x27062c5814f0522) (w 0x15d45b082c11dad 0x20c45a382b71382 0x3b3447c8a891d0e 0x2c0048505071a)) (q (w 0xe744cd838306fe 0x13bc6ac8489074e 0x2f2a418c78102a2 0x3a8c433834b010a) (w 0x3b3424e8e871d6a 0x13bc3c08831149e 0x1414269838d073a 0x266c1d3837f02a2))) (q (q (w 0x20c62fc8d068f03 0x38042b9858110e9 0x134c1c685150752 0x266c1d3800b0a0a) (w 0x140c07280e3003e 0xe9e0a8842d0f02 0x14546fb84a5149d 0x1414269838d074e)) (q (w 0xe9e3c0899b02a2 0x39d401886191a35 0x235c28c851b0d62 0x23da1d3c151074e) (w 0x3c9441148758666 0x198c09b82b70e86 0x1f3c3bd89710a96 0x2a8c1c68d611bf2)))))) (q (q (q (q (q (w 0x160442b8505023e 0x1e0421683a90ae6 0x266c1d3818f02a2 0x90e2828242823f) (w 0x145408f8781071a 0x1acc4a2411f9336 0xae40a186d6874f 0x18e43e18801105a)) (q (w 0xc5418d867913f2 0x2a440e282611c12 0x37f4700463985d6 0x23c5d48a188daf) (w 0x298c31c86d71e62 0x145c76d8b710cc2 0x12246ac84ef074e 0xea400c800909e2))) (q (q (w 0x15c46ff8c1118fa 0x63c1c6857d0afe 0x1304282842d09a6 0xe9e08f81510986) (w 0x18e67178e5d0f99 0x98413382ef1c11 0x1df43e282eb0626 0x1b5e7218aa30a8e)) (q (w 0x382c55185050c71 0xb7470b8e008c73 0x1e06335829f011e 0x1fa40a182c509c1) (w 0x200c44c88431032 0x15e435c8780858b 0x243308a630c72 0xe8c63e8bf5093a)))) (q (q (q (w 0x10b4269838d1822 0x14541d384c10a0a 0x544277811f0a2e 0xe743dc805a89c3) (w 0x130c0c78d5909c2 0x58c703405b82a2 0x13864018887105e 0x54431cc42d0751)) (q (w 0x39436b478180b6 0x235a36bc4d30a06 0x20b236bc6d710ea 0x2b2c2dd880102c6) (w 0x1f3c3bd8a270a8e 0x2a8c0d3885112be 0x3ce412f885b09c2 0xc43fa86d70cc2))) (q (q (w 0x1e042c18577190a 0x1454289851700b6 0x10b40c7838d074e 0x54426184c10a0a) (w 0x7dc2da405b823e 0x63e2bb83a8823f 0x2ce21d3c4ab10c5 0x209a02dc15100b6)) (q (w 0x21720a8c7fb02c6 0x2d2c42d44e188ca 0xc405f84d08daf 0x1ee60118cfa8f03) (w 0x3247bc4030061 0x57c37248f98806 0x8ea09cc13904a6 0x3562372c6e70e4a))))) (q (q (q (q (w 0xd640184945926e 0x101c30685ae9337 0x270671b8af28c1b 0x122a1d8c3b10019) (w 0x108c2814a199ab2 0xc4c2688d5901ca 0x28a606088e3126e 0x29164498a451131)) (q (w 0xe2a527c3db0921 0x35642494ae58766 0x26f64de869695e7 0xe2c2d784590fe9) (w 0x9bc6474b398812 0x2d1e05f80309687 0x2f2e13683190466 0x235a4cdc35b1335))) (q (q (w 0x130c6144bf58666 0x146468e4c8f8626 0x23e647c88bc9967 0x320a67dce9711c5) (w 0x35642654d07881a 0x35860d386969a37 0x36a6190825105e9 0x2092579c06d15e5)) (q (w 0x20962558811057a 0x13426fbcbb310cd 0x289c4fe4dfd81b2 0x10ee21d84430f3a) (w 0x20da700c07d0019 0x22ec4174e079586 0x2e8c31a4e099086 0xecc0064ba3911e)))) (q (q (q (w 0x18142644e0b8116 0x171c4aa89e309a6 0x17e477c85050c0b 0x214c5df87af10a2) (w 0x84c1fa88fe9c2f 0x170438f874d06e6 0x2162109c92d0a96 0x50c64643f59c2e)) (q (w 0x2b6e1d58ada925b 0x1e0c3e68adf13f9 0x12bc0084adf8bf2 0x1ca436c823b0332) (w 0x84a008c6e30dbe 0x110c56087790286 0x203c3fb85c30432 0x171c4bc8aa30962))) (q (q (w 0x17e477c89fd0f5e 0x27c43d6893b1862 0x6665df87b511d6 0x1904109c05b0915) (w 0x1a3c028827e8b87 0x25f479084ef0926 0x16e4331805b0f5e 0x20543bc8143058e)) (q (w 0xfd455181990ffe 0xde447f419990a6 0x9fe12e82f3175e 0x1d02179c44306f5) (w 0x1d741aa82f304fe 0x58401486eb0e92 0x3c422185c702c6 0x24ec4fe8c310bf2))))))) (q (q (q (q (q (q (w 0x1ebc3da87ad11d6 0x17e43318df112f6 0x25e44aa8ca484ff 0x1b440ad8cd285e7) (w 0xb2c41187dd0e1e 0x2a8c1e3827f0582 0x6660cc858b0fee 0x214213fc43f17fd)) (q (w 0x17442a341998332 0x7d46614355872e 0xe34519805a86f7 0x1b662738c8a87eb) (w 0x214a387c4af0fcd 0xca464d41998332 0x1d7620084328e93 0x25e42e8841919e5))) (q (q (w 0x734012441992aa 0x5843018aca8fff 0x1da629f876882c3 0x64a47fc50517f5) (w 0x1bdc34b820f0432 0xb0416588fe841f 0xc4405c87fe8433 0x2c2434742c18626)) (q (w 0x100423484328def 0x11a427984328fff 0xc5a47fc5d50802 0x10e42a84a33898a) (w 0x73451985b28873 0xcbc130848b1ab2 0x2b0625787dc9467 0x2c1c4078baf914e)))) (q (q (q (w 0x143428788b3119e 0x2f2442c8bd50832 0x1ebc4bc895500b6 0x2f563da88eb02c2) (w 0x1fdc5ea82190cc5 0x346c451848e8433 0x141410c85d91ab2 0x10ca10cc1991792)) (q (w 0x100423483a109da 0x86442844338bae 0x162c0cc8bc90866 0x302c1e480108433) (w 0x203c42c8143160e 0x180c4bc89550da6 0x2de477c87af0f6a 0x1fdc1e38baf177e))) (q (q (w 0x2ebe594800c8023 0x2f2410c805b0021 0x1f925eac6330b16 0x2f544284bfb895e) (w 0x302e036848e97ab 0x23c41fa4c8b9ab2 0x322c2958011177e 0x176458688510b16)) (q (w 0x2f24319821917aa 0x175410940118332 0x6645e4801109de 0x14fc2048ae48023) (w 0x8666ac8d8e8333 0x215a478ccf90935 0x19475540118022 0x2f561378a2895cb))))) (q (q (q (q (w 0x17962a0826d0bc9 0x145c64dc1d30061 0x28a44ae8319194b 0x50270bc0c104de) (w 0xd544f1839109d6 0x25e44aa8c250c56 0x16fc2958ba70f06 0xd56277848a8283)) (q (w 0x13ae1308d230049 0x9bc5148d170061 0x28a62c08afa8c57 0x1d9a612c40109c9) (w 0x81a68bc53f0812 0x219a691c1490396 0x38662c08867914e 0x20963318df71049))) (q (q (w 0x37de018860f05f9 0xe544264e23801a 0x2c29f8db49c77 0x15043068df69b6b) (w 0x38fe1e486da9bef 0xcb40a782610511 0x366e0308d9a9c9b 0x12ac00885811095)) (q (w 0x9a465d401190ae 0x3af432f83169977 0x1a3272dc333039a 0x130c72d468d9aea) (w 0x3cba72ec8d70982 0x2f1c3a04e61943e 0x2dca5e3c97912fa 0x124a73acb0d0c1e)))) (q (q (q (w 0x25dc54f80d71bda 0x13bc4ee8ca10d0e 0x3a1e0e28310953f 0x1e0a744c2290625) (w 0x50c15c8ba7178e 0x19425d3c24f0a56 0x9b418b4bc7843e 0x3a5e0e98b429d1b)) (q (w 0x3642751c15b1be1 0x263a753c1c9029a 0x4442d4ead8756 0x194443f85b28023) (w 0x3ad601c805c90ff 0x3ade43980d310ed 0xa2a56ccad918a1 0x3c3a765c0db01ba))) (q (q (w 0x4476a4ed7914e 0x4d60ea81349dab 0x3b763148cbb0019 0x3562772c4af0fd1) (w 0x3b5442d4ef19a8a 0x3041378d9a9dab 0x1d9e3b382189b37 0x260a698cd3118ad)) (q (w 0x334c5d585130a2e 0xf8a77cc25f1766 0x31441d883b308da 0xa2432f826504c6) (w 0x13cc46b8b09029e 0x2921d8c01305b2 0x2c2408788fb1dc2 0x1a2c28b8abf0662)))))) (q (q (q (q (q (w 0x3b866988abb0d0e 0xe341e982430931 0xb640098ee10762 0x1aec69885850b0e) (w 0x2b82121ced50022 0x24ec6b08e07068a 0x3b4c0fc8e410f5a 0x235c584814f0d12)) (q (w 0xec669881a709e6 0xcc458488fb16c9 0x2aec343868b157e 0x161c1218d310762) (w 0x90e76a80110d76 0x123c34583311e69 0x34c412184ef0916 0x90e76a80110d76))) (q (q (w 0xec605c85a709d5 0x215a275c6bb0d15 0x2b0c73242438486 0x13d41008bd08b4f) (w 0x4476a86bb11ae 0x16d422a863091f7 0x17743a5823d1a82 0x1aec27a8bd08e97)) (q (w 0x338255dc0111daa 0x1f4051862901f2 0x37c4718816f001a 0x2e54428815b0026) (w 0x169a03ec0130362 0x198c3d6893b172a 0x232403e82b705a6 0x2aec19981f703fa)))) (q (q (q (w 0x13bc46b85dd11f6 0x3b5400885850b0e 0xfd44bf407d8486 0x2e822d3c52b0be2) (w 0x117c2d348fb9276 0x25e43cf88eb0c6a 0x117e2f887af0f6a 0x1f476a801109d5)) (q (w 0x169e2008d7489d7 0x6c24bfc01110a9 0x3b5255dc20103fa 0x4435d807d0d0e) (w 0x117e009845e80fb 0x117c3318a231c61 0x16142c380130486 0x230406e88510022))) (q (q (w 0x13ac4bf807d0b72 0x2f2203ec8571daa 0x1aec34580dd89de 0x1a1a22fc0111daa) (w 0x4435d8ed501ba 0x10bc50c8bc889d7 0x13ac1028abf004a 0x215c008845f00fa)) (q (w 0x1dec54a81b080fb 0x25843e7815b046a 0x117e2dd8e2f0da2 0x3102275c1cd1685) (w 0x2586265849b0092 0x13bc4bfc4a5159d 0x2a5603e8ed51433 0x16c54a848b12fd))))) (q (q (q (q (w 0x1f47724a9580fa 0x1d7c1d74acf8022 0x514230801d06e6 0x33cc31a80eb1326) (w 0x25e43cf88eb123a 0x3ae2f887af0f6a 0x3bdc24e82a71de9 0x122c1ce83d31c36)) (q (w 0x198c15b855b12fe 0x32c5e98acf01d6 0x2a5450c85b91182 0xf1c76a824300fa) (w 0x37b2008c0110b0a 0x32e247848b0fc6 0x1f450c801112fe 0x2fea008ced50486))) (q (q (w 0x4642b801100fa 0x13d403ec8d50d15 0x2e041d740eb9182 0x46008885a8487) (w 0x17d4565820d0c6d 0x84a106c8eb0f3e 0x34cc268421389de 0x1fc00643738d46)) (q (w 0x3a7c32386a887a7 0x182c01284010eba 0x1454265455b80b6 0x247628a86a68ebf) (w 0x1a8c75288a90019 0x3c540184a198022 0x2b3e28d8a958982 0x16c50c8c2b1852)))) (q (q (q (w 0x2866008860b17be 0x28643538cb3159d 0x10cc3058a330916 0x445e4858b00b6) (w 0x286464580249433 0x28665e4858b0866 0x2bca519c2811651 0x386450c4acf803e)) (q (w 0x302a50ccbc900b6 0x2f2450c8b0d09e2 0x23d45418c289433 0x7342d885b3080e) (w 0x2c0a579c0110c16 0x71c6a78c291ca6 0x182c5ef81551b22 0x443dc8af3067a))) (q (q (w 0x146c60b803096cb 0x2d9465986a70d52 0x182c5ef8155067a 0x28125b2c01115e6) (w 0x1aa428d8e5f0982 0x2d943588cb30d4e 0x2d96008860b15e6 0x44614895b11e9)) (q (w 0xb0432f8b2a92b7 0x2e44ad86a30982 0x323a595c011004a 0x20842d9865f06e6) (w 0x2cac0108401184a 0x1aa21b9c0110c16 0xdcc659882191ea 0xdce008860b1626))))))))) (q (q (q (q (q (q (q (q (w 0x326c2d8865f0631 0x146c28c860b0d46 0x1464410801112b6 0xdcc2ad80b912b6) (w 0x28645b280110c16 0x23fc46b868c86e7 0x16c00883730d62 0xdce50c8b650b16)) (q (w 0xdcc2adcf2910b1 0x28645df87af12aa 0x25542ad468d89a6 0x134c5df87af0ab7) (w 0x1d7e05b875e9043 0x3ca47888e9b05e9 0xd141b288591016 0x146c2d88c290372))) (q (q (w 0x1d7c0068df70a82 0x946da87070c16 0x25545b2805b0ffe 0xdcc3468bbf0f5e) (w 0xdce0088a190b16 0x2d941b988d71409 0x2d0a1b9ca190022 0xdca346c0c11516)) (q (w 0x249440743739452 0x14fc20481868ebf 0x22fc28d8e22830f 0x35646c78413030e) (w 0x104e1b9801115e6 0x20823ffc0450921 0x1ac450c84130b02 0x38a424948218022)))) (q (q (q (w 0x132c492ce6911ff 0x443058821192e 0xdcc219841300b6 0x146454a8d589043) (w 0x71c6c8495b8a36 0x94031848c940b 0xc4219800d140a 0x37dc0aa895b030e)) (q (w 0x160441085190a36 0x104c19e837300b6 0x18e00886b11432 0x20943d786b10ab5) (w 0x104c0318a190022 0x1d74492406389a6 0x182c0318c970996 0x191c1b9805b0022))) (q (q (w 0x247400885150826 0x2472031c0110c16 0x3a6c33b433d8c16 0xd7c2f2800c86e7) (w 0x18c320833c8827 0x160441240638022 0xbbc42c433d977e 0x156e4aa84d30867)) (q (w 0x124c71480ff1851 0x2f9c43846478996 0x3c441b985bf102e 0x156c3238e2505de) (w 0x18c19e87af12aa 0x44358864100b6 0xedc6ee8c28867b 0x219c4538ecd0586))))) (q (q (q (q (w 0x156e320805b0cc6 0xbbc320805b1dad 0xcf42ad87af12aa 0x18c00886b109a6) (w 0x2ecc3a18826867b 0x2bec4bf8581094a 0xbbc712455b8cc6 0xcf42ad87af12aa)) (q (w 0x18c00886b109a6 0x350c426433d8b86 0x38942c0c2ef144a 0xcf42ad87af12aa) (w 0x145403180110d62 0x1454556433d8022 0x170e6148ed90ab7 0x3b3428a8cf70935))) (q (q (w 0x1d761b186a88c8f 0xcf619e86470021 0x20cc40e824f14f1 0x2554461885313c6) (w 0x38c433187af0f5a 0x53c61c893c9043 0x36641a28821114e 0x162c00888e915aa)) (q (w 0x18c2768d5909a6 0x18f400886b1067a 0x18e57d864100b6 0x12622c5ca251125) (w 0x2bea410c4c91946 0x190402d80630916 0xa340a68d5880c7 0xc2320c4930f2a)))) (q (q (q (w 0x2b541af88259a42 0xcf403188e910cf 0x2512031c0110c7a 0x1454031433d8986) (w 0x14542e140638022 0x4403186468b87 0x18f61ae8d9480c7 0x1aa2031c06310ad)) (q (w 0x2c3430649258c32 0x95c1908c7a928b 0x28161968ea692b7 0x22fa3b3c4070ecd) (w 0x251620389451bfa 0x132a50cc42f0915 0x3fc7144a2991fe 0x2a2e2658a798926))) (q (q (w 0xc254ac42309a1 0x2f540064af381ea 0x267c7814b2b86c2 0x2d9621884c8933f) (w 0x33ca50ec0131439 0x1af25e9c7c30ef6 0x3fc3564be780c6 0x33e41d98a0897f7)) (q (w 0x1ab2504c49b1d9a 0x2e2424d4c258c5a 0x132c07e849a9713 0x19d42e488549853) (w 0x3e408180a298f7 0x244469f80309917 0x1a9c647c2310ab6 0x445f38c9b8d56)))))) (q (q (q (q (q (w 0x1ece20387b297cf 0x2d12647cc8f0d55 0x108c2654b458a66 0x2a160248a8509a2) (w 0x32ce016802b0c59 0x39a2699cc910819 0x132405984011182 0x13bc2658e47192e)) (q (w 0xa9c602800c9a7f 0x386c0cc849b0116 0x36460a78ed29ac3 0x208a6cac8d70d06) (w 0x2b5403b8345052e 0x53c60b42978936 0x13442d188d70d06 0x99402486610996))) (q (q (w 0x2b545978cff001a 0x34c470d81990936 0x25fc5d98e310b47 0x1ab269fcd3f0cc6) (w 0x4403185851ac2 0x38c440582969ac3 0x34fc3d688c31ac2 0x445f380630b0a)) (q (w 0x1ab445f8ddc852f 0xa5c2d18d311b2a 0x445f380630b0a 0x168e25387d8852f) (w 0x2f9a3ecc1990019 0x1c8405840dd81ba 0x34fe04480308e43 0x31023ecc49b0fb2)))) (q (q (q (w 0x1984347804d1852 0x132c26485a90b3e 0x161c14b8be701ba 0x6b41f1404d80c6) (w 0x13441038ce908a2 0x150c06181330252 0x161418f8661143e 0xb402d84f511ae)) (q (w 0x2f9c00886a70d06 0x6b6031804d0b0e 0x2420180c309a1 0xd9c56a4297805a) (w 0x440168297035a 0x2b520d6cbe709ea 0x6b401884038ab6 0xd8c35641ad8022))) (q (q (w 0x6b40178a088ab7 0x18c02685850022 0x6b65f384f509e6 0x191a504c02d1ce5) (w 0x2f9c00881ad0cfe 0x258455f868e835b 0x132c24d840319f2 0x1345f38011035a)) (q (w 0xecc20641ad80c6 0x126c67c80210932 0x37426584c908aa 0x18c02681ad0b0a) (w 0x3762778a28809b 0x215a0d6c4550819 0x1e2c3cc404d809a 0x325c71384ca8807))))) (q (q (q (q (w 0x132469d84d08b0b 0x218c2fc886a8c8f 0x1264651864692c3 0x30a66a5883a97cf) (w 0x3422620c009011d 0x2ecc64a4d0994f6 0x56c1a283ce9a77 0x1e0c3e689f11862)) (q (w 0xf3e2fc825f0c0a 0x1984613853f07b5 0xb44597825f1e62 0x2f9e5f3849a9a97) (w 0xa6a6b0c04d0afa 0x128c435429b82c6 0x34c1e7888e9b2b 0x36d62e489de879f))) (q (q (w 0x37c60fd81fd051d 0x16b41b482330496 0x1f640c283db0b52 0x352c59786610c8e) (w 0xedc56c849b1c36 0x162402684990766 0x1341e7885a8b53 0x20ba1e7cd610b52)) (q (w 0x226c43988030282 0x29746a14141911e 0x34c43c889514be 0x12641d583cf0282) (w 0x3ae20a0cd610b52 0x1344016819d1c52 0x22c65183c51252 0x198429f800d1b7e)))) (q (q (q (w 0x134597858304be 0xf3e2c18be6833b 0x1e520a0c04d0282 0x34cc4b147d987b6) (w 0x198433287d90a82 0x191c1db83b319ee 0x162424d849915b2 0x1341e7804d1ac2)) (q (w 0x34ea0a0c14112c7 0xa6c4194a5f85a2 0x1cf42a4813714be 0x26443c1878912f2) (w 0x390c24c80770756 0x13440385a90936 0x258c45085f1108e 0x5042958d611132))) (q (q (w 0x20cc12b870a8537 0x17c44238273033a 0x358444c89631142 0x160c434818b0a56) (w 0x390c684419d809a 0xa6c2c18869033a 0x228444c88770be2 0x358402689630282)) (q (w 0x20bc71e8e088283 0x3ac20cec88f1006 0xa6e0268d6112c6 0x3459482811c9d) (w 0x1342488065165e 0x290475542819ac2 0xe742f482050406 0x1624140805b0742))))))) (q (q (q (q (q (q (w 0x17b444a42819ac2 0x34c0ce470b834e 0xa0442d81a710b2 0x258c0a08d610536) (w 0x6761e7804c8283 0x50602683cf0281 0x2c8c330812f1575 0x3584716428184c6)) (q (w 0x17244ad429b8282 0x258e21885e892b7 0x62252fc02d1e11 0x10343234abb845a) (w 0x216a684c3b70766 0xae43e04d3381a6 0x350e25188649a77 0xa6e02683cf0535))) (q (q (w 0x3433283630a4d 0xedc1d98cf70062 0x126c045808d0932 0xa6e14d804d17ce) (w 0x1f0c3bd8a390fed 0x203442a85c906e6 0x160c42c8373901e 0x3584026829b17ce)) (q (w 0x11c03841418282 0x5060a088508537 0x1ad42f088d71b01 0x149e02681410b52) (w 0x80c6a2829b0511 0x842798f168537 0x12641c28451081a 0x504293849b0c8e)))) (q (q (q (w 0x1341e78f39033a 0xf3e0458c26833b 0x149e00481ad09a1 0x16ec40b45a99476) (w 0x1abc6478a929473 0x1360268141033a 0x395a0a0c4a70fb9 0x134333419d842e)) (q (w 0x7845ee87209477 0xbdc407875f0c06 0x30c457f869705ea 0x197449d873f08e6) (w 0x3a6c3e187bd0bfe 0x21645a5880b1e52 0x85c16a852b10b6 0x12c441b884d056e))) (q (q (w 0x11ce026866c85ef 0x1dec301cc8d10a5 0x16c479b82ef0f86 0x30ec09b8cc30252) (w 0x10a428180e31d76 0x27445a886450c7e 0xb445f38ad90766 0x351c26982db18c6)) (q (w 0x19b424c87b91476 0x19b426982f7009a 0xb7c3364645809a 0x1cfe168866c8e43) (w 0x1c2322c64510a1 0x126a06ac04501aa 0xb74265875f932a 0x138c17b49d185a2))))) (q (q (q (q (w 0x11cc32289d1109a 0x64217bc85110b2 0x3c0c19082bb00b2 0x202c40c882f0fd2) (w 0x64616e8cf480b3 0x214442c8d3310a9 0x208a17bc2f70c8b 0x13432149d184ae)) (q (w 0x1b043ef42f785ee 0x1b063bd84a70fd2 0x1f0c7818db51095 0x3222360c4e30d82) (w 0x172432e87bb0902 0x3a6c53080590f86 0x138c41b880b0a56 0x1b041f58d8d101e))) (q (q (w 0xb7c1b94059856e 0xbdc23988511766 0x214402c884c86e7 0x1346738ceb06e6) (w 0x212a02cc2f708e6 0x33ac1f58855196a 0x2134631804d19ce 0x14ac17b805908e6)) (q (w 0x1f7202cc85910a2 0xb4433442bb8576 0xdce75b887885ef 0xa2a239ca090d59) (w 0x23b42ab448180be 0x1b0635786668cd3 0x199a3ddc059009a 0x1640268a3b8d6a)))) (q (q (q (w 0x19543c8846a94c3 0x235c4bb868903fa 0x320232ac4f309ea 0x34245f347918b76) (w 0x164279849b0932 0x214c3c8884a96a3 0x126c705849897bb 0x323621285e69863)) (q (w 0x323434780d70675 0x323400f88f0991b 0x16453084cb0992 0xe242a14c8d96a2) (w 0x3a14330814b191f 0x1d7c168825f1e62 0x323426584c901aa 0x1e4443040d596a2))) (q (q (w 0x21bc5a8c887110a 0xb7c16e8f38991b 0x13406a866d196b 0x12c33040d58f76) (w 0x348c103800d0b5a 0x132c46b86830cfe 0xb844ca81ab034a 0xcfc1f58d8d0132)) (q (w 0x199c32383b319d2 0x2f9c24d84990cda 0x13402c8a6101aa 0x33a419f83ea80b3) (w 0x126c336864718c6 0x134530805917ce 0x35601b8b5a80b3 0x6962fe81671c39)))))) (q (q (q (q (q (w 0x310a0d5c20518c1 0x10545ff433f8702 0x29861398e308f77 0x2d5a13fc41504fd) (w 0x5fc5c74b578a82 0x284629e8a10971f 0x360a521c2051485 0x3a9464b4bff84c6)) (q (w 0x4e629b81389887 0x104a29bc54f0e15 0x7c73a44138c46 0x31861678ef88e17) (w 0x333a661c4f11dcd 0x145469e4ccf84a2 0x34261db8dc299d7 0x3cd2691c53b1d81))) (q (q (w 0x14644a24d338912 0x1dc61308770928b 0x34aa69ec0231aa5 0x14f470f4d2b8056) (w 0xf3e13583ce9a8b 0x18aa064cd6d0191 0xec4012462b8182 0x149612b85248763)) (q (w 0x16dc71b84251a5d 0x260c2b780310452 0x30d44c486a70a3e 0x30d630d891d0a72) (w 0x14da521c1ab1485 0xb646f345378c66 0x358629f8ee29aa7 0x396a691c3c11a45)))) (q (q (q (w 0x41c6954d6d8bba 0xf3e00383ce9a57 0x1262064c0070191 0x2346d64d819dee) (w 0x36b60098f0a9b07 0x28ea215c42b08d9 0x17b43c84db58afe 0x249635989248f23)) (q (w 0x1a1632986850c99 0x375205bc0b701cd 0xd8c49240e785a6 0x1fdc7338822924b) (w 0x2e0e12b8b829b87 0x375620481d50019 0x3754206800b03b1 0x140c18b80e30c56))) (q (q (w 0x13442118b130f72 0x375601580bf0996 0x1a541a285eb0bc9 0x337415a4de78d32) (w 0x13a66ec267055e 0x9bc0f4893719be 0x35d44bb86889bfb 0x1ad462c84f309ea)) (q (w 0x382e3dc89629c13 0x1ee44b1830d0b65 0x101c31088bd09a2 0x16da45ec5191856) (w 0x104c29f8e198812 0x1e02209c62303a6 0x160c3904e1b8812 0x146c70d8b2a9c3f))))) (q (q (q (q (w 0x2fc3748b2b8056 0x9bc0608c189c47 0xd8471144138826 0x1a1c5fa86889833) (w 0x389650f8c0897eb 0x389e28d83610d55 0x762156c2670559 0x388c0184e2d926e)) (q (w 0xc52615c4131856 0x3b1c6734e3d898a 0x102452c8b3914c6 0x17a44b188fc94b3) (w 0x2ce6200832e91fb 0xec21b9c37310dd 0xec646b8cc10bb6 0xcc41d884eb0019))) (q (q (w 0x13ae60c80308763 0x33ec18981ab0c19 0x1836060836f0062 0x134267dc57f0cd9) (w 0x2ce6060868d1672 0xc1c2678c8f0cc1 0x323e1ae8cba860f 0x132426880b90a05)) (q (w 0x38f671e8ebc9ca7 0x395e0c38e5d14c9 0x395c460867f1479 0x9b4137800d0812) (w 0x396e4c182b09caf 0x304045835b12ba 0x2ca42a0800d0c52 0x39761338a9105aa)))) (q (q (q (w 0x320a72fce570cc1 0x39963418d750802 0x397c075c0eb17e9 0xc5c652868c9cbf) (w 0x35940608e6512ba 0x329672f80eb0cbe 0xb5c5d585131335 0x21626b2c2671766)) (q (w 0x10bc1d44ca5994a 0x8c45a084988753 0x16c42038ca30c62 0x1ef2272c1d509ca) (w 0x2fb247dc9ef11f6 0x27be65286710d72 0x2d0c5a0c20511f9 0x145c01881d31c6e))) (q (q (w 0x25741e284991cbf 0x39960068e170182 0x216a739c2050685 0x325c47dc50511f6) (w 0x19c452c85b91c16 0x3c342898d8e94b3 0xb5476e816f1336 0x2d326c7c1d504da)) (q (w 0x20842898517078a 0x1c2728e0b1b1e 0x19c44f78a591cca 0x29545d043c5994a) (w 0x2d0c18d885b09cb 0x141428b803103a6 0x3044ae84e30932 0x34060895d1926)))))))) (q (q (q (q (q (q (w 0x32941e2853f0a82 0x382c4e08030878b 0x25744718dd51626 0x3044ae8e5f0182) (w 0x160c33349c19c2e 0x19c435c83c513df 0x296465243c5994a 0x2d36101815894b3)) (q (w 0x5624e0c26f1381 0x381400642018402 0x329433889c114b2 0x29661ad80309383) (w 0x1394018831b1d2d 0x3044ae85050a2e 0x1a3458988e289cb 0x25744cd835709ca))) (q (q (w 0x15040068e170182 0x138c1e289c10a7e 0x21341758ca50ce2 0x100447e85b286af) (w 0x74c5a1832f065a 0x145c4cd80311836 0x385c0608b3912ba 0x198459483b1001a)) (q (w 0xd5e1ab8261165e 0xe141d8c99509a1 0x35d21e2c4990936 0x896112868f07fa) (w 0x21443fb8e0d10a5 0xc4c070807489cb 0x35940458359009e 0x1e4444a48fd8182)))) (q (q (q (w 0x2a8c446889b10d6 0x28e651c88189383 0xc5a5eecbdd10a9 0x235c2618683038a) (w 0x27040d38bdc838b 0xb7c3368583194b 0x32926c7c3571546 0x2e9c4294ca59546)) (q (w 0x208c428880f0fee 0x383616e8ba790b6 0x38345d383311645 0x383624c83b3001a) (w 0x14146b284e51045 0x35946528e0d10b6 0x329642683571b1e 0x27f26b2c4a310c5))) (q (q (w 0x35945a88d8f9d32 0xe1c0068cbb068a 0x69c55184990756 0x99c1ac8ce296a3) (w 0x2d465a889c099c7 0x21bc43c8d8f10e1 0x3465d834516a2 0x35ac24c83ab070e)) (q (w 0xb54336858319c6 0xc425a8ca9106ae 0x199c33686830546 0x126c13385891042) (w 0x397e0fe824a9c1b 0xedc4cd8bcb0622 0x3409781331c1a 0x2a441338499070e))))) (q (q (q (q (w 0x16e43408d0c9c1b 0x8cc09983069a1b 0x343434783330496 0x39ec34a87cd0b8e) (w 0x19b424e81c5054a 0x2a8c2c48c930cce 0x144c2828a9104ce 0x92e0d38d6b06b2)) (q (w 0x56c42886d110a5 0x335a156c359055a 0xad2183c3e70706 0x2da65b486d1825e) (w 0x10ac1f1842f1909 0xab4183866517ea 0x141400a8a910496 0x125c42d8d6b0a26))) (q (q (w 0x38346b5835916d2 0x13fc1338a9116a2 0x3412125cca506ae 0x23c26884cb005a) (w 0xab624d83c5132a 0x10ae678899319dd 0x10ac437899310e5 0x3b146fc87cf144e)) (q (w 0x145c047849d0756 0x329412582ad0a0a 0x270443c424b86ae 0x10ae5518c8c855b) (w 0x92e1ab8e610495 0x8ca4e0c2d515a1 0x73c0bc83111cbe 0xedc046899b0062)))) (q (q (q (w 0x99c24c849b1862 0x69c529885895a3 0x2b44282885b1c86 0x13fc1b984a91382) (w 0x13fe1ab824b0d72 0x92c25486b913dd 0x26cc5d349c186ae 0x134468284ca94a7)) (q (w 0x294c5a8c99515a3 0x126424d83b70766 0x12a44e0885911f6 0xd5c27f8e4306e6) (w 0xc52125c24b0d72 0x324c2db435783b2 0x127411482311946 0x3602073c08501ce))) (q (q (w 0x1da424e8ef5054e 0x289c1fa85510756 0x14ac34a87cf0ef6 0x3b1442a88510be2) (w 0x14146b5866d01ce 0xb5412580590a26 0x8c470c800c81cf 0x9a4135836d0452)) (q (w 0x12a615882b30cbe 0x85c41c84ad0fb5 0x352c2c48c9909ff 0x32073c24b01ce) (w 0x12a41e783b302f2 0x12a604282d7093a 0x362c2548d4b0339 0x92c02c85171ad6)))))) (q (q (q (q (q (w 0x21c2073c84d01ce 0x215422f819d9aca 0x5c15681a70856 0x15441d5849d010a) (w 0x10ac71787cf144e 0x141455182ad034e 0xb5412580e700b2 0xf3c03940e79b16)) (q (w 0xab6630808505ae 0xb4422fc5890cd9 0x12a6073824b1e72 0xb5c3368a9b0559) (w 0x4a46d24839810a 0x325433083cf1e62 0x20e479c825f05a2 0x39e12580e70952))) (q (q (w 0x1da2156c2ad09fd 0x127403f800d07ea 0x33b443743f58756 0x13fe0a087e08953) (w 0x168c47dcb97106d 0x264c1d5849d00ee 0x289c4dd884d10a2 0x216c41587cf0e72)) (q (w 0x2acc2c18e1f10aa 0x39c12580590a0a 0x264c29583f48b47 0x30a40a8869a87eb) (w 0xfd659783f482a3 0x21441fa8dc310a5 0x20ac3e78a270ef6 0x3ce416e866d10aa)))) (q (q (q (w 0x39c12580590a0a 0x11b21fac85b0b46 0xf9e1f483e7084e 0x1e5450f86651a61) (w 0x2c3c4ec80070cc2 0x212c24e83e7011e 0x29d442c83ab0946 0x54441b8b4b01a6)) (q (w 0x141479c885510a2 0x92c02c85170a26 0x168c07383f5002a 0x328c1d840e790b6) (w 0x1f7a125c4990936 0x2d421d8c85d094e 0x126424d83c5076e 0x109e16a8cfa87eb))) (q (q (w 0x13fa2d1c26d1809 0x1a6e073857f0e42 0x19e433b85bf0b15 0x1ef449d8df88fbf) (w 0x8a45a147df8fbe 0x385c137868d0c1a 0x126c1e2800d0112 0xf1400688e31626)) (q (w 0x340478ae2878b 0x1a36271884c8c1b 0xc6c3e689550cf2 0xd1411483170d32) (w 0x385c13780c10062 0x144c28b860d1377 0x1ad41cd83c50a0a 0x1c8472e85a312ea))))) (q (q (q (q (w 0x39c2bf869b1282 0x27060468030878b 0x138c428883110a5 0x14141cd8831909a) (w 0x25d46c586b507ea 0x39c2bf869b0e42 0x12721cdc85b078a 0x17c00643c580fe)) (q (w 0x3447e8d6a80bf 0x99c2d18b291862 0x103420f83ea8d37 0x2c4c24b84c919ce) (w 0x266c099831116d2 0x39841db83b3001a 0xb446c6869b060e 0x19b470482671522))) (q (q (w 0x107e55980e70afa 0x339c24d819907a5 0x35ac3078c1c8d37 0x2162307c53f0812) (w 0x248c41a48fd9376 0x23f44468809103e 0x13c29483ab00a2 0x30403f8661093a)) (q (w 0x145c307800d04de 0x168c34d85050a26 0x107c1cd82e11c12 0x2acc073857d0cda) (w 0x1a6e74483168c1f 0xfac234840d1ca5 0x126404c83b70766 0x19b47048ce70936)))) (q (q (q (w 0x141441848358afa 0x183c42c885b106a 0x19b4704839b05c2 0x107c55980e70afa) (w 0x13c143869a8737 0x2ce428b84970062 0x19842d1800d0182 0x2e434d460f84c2)) (q (w 0x2252418c2611e5a 0xfac1c687df13f2 0x20c418d832f08d2 0x141428b80310252) (w 0xfd473088590a86 0xc1c1db83b30c1e 0x98463182dd0cc2 0x3824336841f0736))) (q (q (w 0xe6e0738ab30afa 0xab61cd80190559 0x109c15688391cb1 0xc2156c39b01ce) (w 0x328446b84c10e16 0x145c28980e70d6a 0x3ca220fc39b00b2 0x1f344aa84278d1a)) (q (w 0x11a642d88591692 0x29f2307c57f0e41 0xe26004800b0712 0x25dc06b84cf081a) (w 0x1a363458687153a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(8,1144050660432199899),(13,92367500042293),(14,224855228514332),(20,222656339492894),(26,1342132618984276011),(38,1049465171914481850),(43,93091900048575593386844185),(44,9187514498682141180090),(45,129758010237125),(47,873797844385079445),(49,1117025214377279707),(57,64079857652126527008161928),(61,51509836377268881955445993092006739986),(62,9445872506752915439803),(67,71939609590682877617750162),(85,27505866598602031528951835),(91,66499000599473590805627027),(100,76472601789873624123146395),(101,8634067138824910569624),(102,139651399532665),(105,69827377897575),(106,52178243255081260601996605983754985491),(110,76472749431399451878441118),(111,117108794171540),(115,9372067517708499640532),(117,1153060608600137915),(118,37480500743609352773345321),(119,115463853326510728799469599),(121,126940679326662691903455254),(123,828748103612006536),(132,14295400541),(134,1121527164602958025),(138,195720317820963),(143,8707921672961711906989),(144,126034132481866612198375459),(147,8560095491302897246344),(154,71032730672951778725888163),(156,15237474504785585840163),(159,14899814502),(160,1245269),(168,4300331404681091761832755601326164),(176,1612358492499599401),(185,71938096854073946102120617),(195,1062978719441445059),(198,229253677752355),(199,9187528014428355788997),(200,136903426252981),(204,1058466322445795523),(206,128657089167466),(210,1612347497383387183),(211,1080992568865448047),(213,15906611389),(214,1076488967493869762),(219,70126220762173494508462216),(226,636377652979019359394632974511),(232,855786745148760218),(235,71335294344902343740719266),(239,1342104578082299938),(240,1342130966160039973),(242,1148521271623344298),(244,1004406083547447455),(245,1657386792661942317),(248,107605761603952953134563373),(256,103915929796773),(261,1085496718316355754),(262,1914091971288031279),(263,115463336817676664395079716),(265,1139540463734972629),(267,139650057699387),(268,8670969634171584471212),(274,626468994840678915864614363282),(283,1736729),(289,2878016373708952977426),(293,8486502193433616498840),(319,1486240109874995269),(320,6789217065776767590536),(331,8191340770857976283292),(333,586847658626514359212085313688),(334,8117526766917053014168),(342,76775977060025984997580980),(349,83566709366837),(352,71032472495102539003814066),(353,100065759666233),(354,623994322212008072021699067996),(375,208922913775708),(377,15385413319322950934635),(379,1153058409375260853),(382,8781713157804248031390),(384,128657088520298),(385,71335294344902343942168755),(387,8560311683878368100488),(398,1638425),(399,13020618931),(405,9408839380075791401135),(407,112162871140533),(414,67405768890801585246396594),(415,119860593516741),(422,136905372541112),(424,115463853326510728799469615),(425,589329282504743889796995547298),(426,139102919499972),(427,579413369298807704052754038938),(436,139650796044470),(437,1564831),(441,9372081028507381694548),(442,1459212463790161989),(445,11476992165),(446,114856808336475333139079270),(452,914337939223658676),(461,9372067512210203246779),(466,13171222995747935125524),(467,128656283213930),(468,130306356609221),(470,4685936919366223913033),(472,116561655562312),(482,13288808595),(484,208915598319661),(487,1035929081647267987),(489,106663500783767),(493,106663500767381),(498,8560311681679344820360),(499,8855482103757322895496),(506,8634076146023360020632),(513,3023211),(521,1148547112294113455),(523,7343049350197241128486661276581930),(524,229256563843149),(525,13624737989),(527,76776124719555764895310036),(531,1711484419117056125),(533,72544183289048722502959206),(537,208924122628188),(539,15348263060567642005554),(540,13208364209366475874383),(541,38387564223372725196677199),(544,68623971425746554798507030023783464990),(548,14027415752),(549,1044948926493917320),(558,579413671530262612657850040474),(559,9187559539075186098344),(561,1612349146650714147),(564,76776087659407490007072862),(568,1711436583984914485),(569,9408911456362869244086),(572,1121528810648576085),(574,752757008528485589079187308552),(576,6936804533563976523923),(577,1085496718383702214),(578,1711436585461260333),(596,126458065911910),(614,571996610686721521227194974366),(624,954873079749312593),(626,8634112146777865699383),(629,77078319217912082282799278),(637,138553297944788),(639,14228717720),(657,8154289629232989634696),(658,6368941558291520307449680810426386),(659,72241951798120116749811859),(663,26106159122),(667,1144042955796766823),(678,208915598368797),(685,1148548761762848943),(690,140203236507831),(704,208922914488445),(706,8670969634721742733471),(709,1135035763185762397),(712,136905372786872),(714,1878059875398467634),(721,15772115107),(723,9335110967619613073595),(724,72241951834150564043260051),(737,1153061708514533595),(738,752757008528485587979675664392),(739,3416427),(742,1747458785142210588),(743,1720444884228071486),(751,140204713124081),(752,1153060609002479789),(753,138554573168874),(754,1071985916682657955),(767,3449141),(769,195728774242340),(770,15385584476995955048555),(774,7416410861834467475602),(775,136905372278937),(788,104465954168979),(789,623988883263422019092392083603),(796,121510263587013),(798,9445881516147971907742),(800,542282119738843478152698986644),(801,140204444623080),(802,139654890127590),(803,999919527357005975),(804,873802793932513434),(810,77380587593332632592277704),(814,231453774987314),(820,1400679964164538406),(823,1603343596932210761),(834,77380144857964063674138800),(838,42540427911504861019093626904422826164),(841,4169446090902021226537),(845,846779546229661850),(846,38387453497865138430525490),(848,140203236516023),(863,213859441066002),(864,140204713124072),(865,216058464321554),(866,1040455772025512107),(867,218257487577106),(868,222655534088210),(869,220457182003228),(870,224855362748446),(871,4612194985665668808784),(872,8375677594010597482646),(873,3481897),(874,3547433),(875,139650191056955),(876,25502392397),(877,213310356422684),(878,3481963),(879,217708402933788),(880,572019282264440900),(881,222656205258780),(882,4132421980222996709406),(883,213860246470686),(884,1058450378587398298),(885,217708537167902),(886,130869835760325128897200163),(887,14094366441079263076446),(888,1153060609002741941),(889,3252501),(891,1139540462862434485),(892,90069069184355891866329122),(893,3023205),(895,1603343596931948585),(896,98966247743540),(897,1067457028019355804),(898,3383643),(899,3416379),(900,3416411),(903,128653061988458),(904,3252519),(907,14056842373115293614154),(908,1121500773102297238),(909,8080529691030267969683),(910,3186987),(911,3219755),(912,136904768299161),(917,810733705035440277),(918,12765570287955625025562),(919,136904701313193),(921,3547445),(922,4300326452619072284963998948040850),(924,3449143),(926,3547447),(927,136904768413877),(928,229254751731762),(929,92367097372727),(930,140754199961781),(931,9372081028500267327595),(932,1711436583582212125),(933,42208120910083054572718208974639669404),(934,3219787),(936,1603402427918024802),(937,3252549),(938,3318085),(940,3187015),(942,1153061708312797359),(943,122058005766296),(944,3187019),(945,8892375605648234561704),(947,589330491430671611160809824443),(948,1058466322244468931),(949,3449173),(950,1121513418693992601),(951,136904701452472),(952,71637488735172821102379162),(953,1035950523265097878),(954,8892389116999288766630),(956,544994935116832809),(957,3449189),(958,3481957),(960,8191340770308690239662),(962,1720444884228038750),(963,13577366650333239763017),(965,3383659),(966,1062978720179642575),(968,4169446102449913503817),(969,3187055),(970,6789217068525479542932),(971,71938096822548198619160739),(975,3481969),(976,8523323608042938024083),(977,227055728476210),(978,959367887847751827),(979,25390246315180194898550802),(980,130306423758996),(981,11363757331797856657449),(984,563016481458847800),(985,623994324130717185557332091084),(988,138553297895597),(989,1486237360290619461),(991,208922041360497),(992,4612194957624632320041),(995,71939757146614470708412578),(996,38387564232380472663433271),(997,76171182144862936817508547),(1001,1612350796187099174),(1004,58639691468378040452792471),(1008,116561655562324),(1009,98966449619093),(1013,136353670168696),(1016,1062978718233108643),(1017,107603253202604875472871475),(1018,628946084214071732561583390922),(1022,8560194582591139291289),(1023,117111142965395),(1029,102266796671027),(1030,594280738954618922648581677114),(1040,1035949974851641544),(1042,122059280990366),(1044,14966898847),(1045,115461271246282647860666462),(1056,8633913994994082898026),(1060,108864671596693),(1075,77077802650531222923993246),(1078,119860995530845),(1082,9334908288042316177562),(1087,5192893617573557370555400063418538),(1089,1144034160576274525),(1103,1607853793696243765),(1105,112161730027669),(1106,100067638714425),(1107,117111143178393),(1108,117111143178387),(1109,13289054361),(1110,1071986469458452675),(1111,986400480124199067),(1112,8781690634857973596329),(1113,215509513912350),(1114,2877989338365145890834),(1115,8338914723447854104771),(1116,15503966409),(1117,1720444884026351671),(1118,631425591217675283540328702139),(1119,1148547112361484495),(1120,139104127639708),(1121,3383607),(1122,120960977551519),(1123,1071985919434211494),(1124,1062978719374139562),(1125,9187518980837935972488),(1126,2804125800877313556508),(1127,216059135492124),(1128,7748766872050261587590893558546460),(1129,3121521),(1130,1139541013624758459),(1131,139103053766828),(1132,14057472925446804701252),(1133,15772475570),(1134,93695551328666912121307177),(1135,1144036913717919918),(1136,207265190395972),(1137,999920078253678739),(1138,66499000599488435621978266),(1139,8154316667325106069658),(1140,140203705983135),(1141,3481959),(1142,2941239),(1143,544968543952085028),(1144,122058274209947),(1145,1148557009375445199),(1146,140201558532283),(1147,986399931912011934),(1148,9408830389920308936850),(1149,11437819065053359824918),(1151,8117526766917455691931),(1152,1148554810352320734),(1153,16040845503),(1154,3121515),(1155,1630371791967707210),(1156,1085495069048692899),(1157,1630365194897940522),(1158,1071985917487964323),(1159,1148549312122773662),(1160,131404995747998),(1161,2711877),(1162,26374594578),(1163,702645664576864392),(1164,120960574726291),(1165,76170997623371307947630762),(1166,140754603065563),(1167,17114652855),(1168,3383655),(1170,1148554810351870127),(1171,15503794326),(1172,1121496924677259414),(1173,38387453335714659312222246),(1174,1603350194001715241),(1175,195719982514212),(1176,115763945468106458602471492),(1177,208915598630972),(1178,140202431004822),(1179,855786745484386458),(1180,24093073464),(1181,3383679),(1182,918837140468826260),(1183,32644797429120939409686569),(1184,136904768397481),(1185,4464364296557258113044),(1186,9408924974309852274895),(1187,9187527997933734797461),(1188,15975132598552018321428),(1189,1058467972921188506),(1190,120409812099222),(1191,210015244476478),(1192,127008828309650),(1193,2548021),(1194,3416445),(1195,1153061708514517182),(1196,15504007314),(1197,37783101291021020971835433),(1198,129207314800794),(1199,1720507014755377246),(1200,9371999941715869622344),(1201,1135039063399309484),(1202,1603350194404778020),(1203,8117553791813352095893),(1204,210015244378174),(1205,136902688022697),(1206,25569468472),(1207,25703686200),(1208,3449209),(1209,120960574922953),(1210,140754200436937),(1211,139104396091548),(1212,3416421),(1213,572023680512278584),(1214,3416373),(1215,14228324473),(1216,140754200436967),(1217,113262516822174),(1218,1071984270166999241),(1219,1153061707843354831),(1220,140754603008207),(1221,1148521271623344282),(1222,1612358493171146790),(1223,196819494158374),(1224,196819964190790),(1225,1612358493171146822),(1226,100065961246871),(1227,210563053944868),(1228,1144036913717919911),(1229,113262516986039),(1230,1720444883556876367),(1231,14020606462196490149980),(1232,1035941177416278213),(1233,128656485163167),(1234,71939794188723605458084010),(1235,11585118262331840045082),(1236,140203236384958),(1237,2877975834164675854366),(1238,9482770506747238752425),(1239,495455339551440964),(1240,136904768397465),(1241,140754199945369),(1242,230905831325788),(1243,1148554810352296158),(1244,3137917),(1246,4686036005156035461182),(1247,17181909049),(1248,113261980008599),(1249,1071985919501590729),(1250,27918278712),(1251,1085495069049110735),(1252,7748648061243099940566988172492855),(1253,122059683864726),(1254,218259165700130),(1255,71939646596776409353871518),(1256,12214296627),(1257,8781713157805590323373),(1258,9445872496305608679618),(1259,1040435979809480854),(1260,819753549076562071),(1261,1139543212782493909),(1262,1153060609002741948),(1263,563009333962121289),(1264,14295793757),(1265,208915598762076),(1266,195720653922372),(1267,828761849185206333),(1268,208915598762044),(1269,13208332681418425950249),(1270,8855482102657811251336),(1271,140754200109225),(1272,1612358492768493606),(1273,1657386792527667248),(1274,1657386792662171721),(1275,1121499673590669476),(1277,563012082405703716),(1278,1612358492768493638),(1279,486442641329111076),(1280,209464213651524),(1281,1053968769662468258),(1282,77682376290324982141395107),(1283,1148557009375559868),(1284,113812272791734),(1285,70730351792736862132076738),(1286,9297996781647626756220),(1287,1044962120432017571),(1288,1071983718196240547),(1289,231454110531634),(1290,1720444884228071518),(1291,11946778787),(1292,130306893586637),(1293,15704399981),(1294,7674750865951757115463),(1296,1612349146650828835),(1297,824251651280019592),(1298,1053958869426716765),(1299,3449191),(1300,67103500542409780936261790),(1301,3137847),(1302,34156102471260893316792361),(1303,13208364209366475661353),(1304,1121523314768552072),(1305,1058453127232397461),(1306,71335294344902343807885467),(1307,72241988714110318246510746),(1308,1080992565509857332),(1309,139104932995304),(1310,990912328102273181),(1311,9150544428997608276117),(1312,959370086870974611),(1313,15906545853),(1314,108208159095515022501929030),(1315,11363464596172608782377),(1316,1121496923267866760),(1317,563016480049299512),(1318,563016481123303480),(1319,959374485789884567),(1320,209465488818270),(1322,210564866080828),(1323,855787295844245658),(1324,927846539149631662),(1325,1616854396015837264),(1326,3121511),(1327,1144046262788341919),(1328,136351656124469),(1329,1062978719843958959),(1330,71335294326897291684176051),(1331,70730351788226115544768659),(1332,14295793685),(1333,1711436585461702748),(1334,1153060607526346949),(1335,9445818463006825767088),(1336,8781695141208057520291),(1337,4685981961960171487302),(1338,4685981958111276613694),(1339,778263),(1340,8117526766917791465627),(1341,1818695),(1343,855787295843999891),(1344,837767947586076827),(1345,71032767728592055201939643),(1346,8634076146023695310995),(1347,196828621234246),(1348,15168102581),(1349,67103500542409780936302778),(1350,9187523483888545759384),(1351,77077802650513079706960030),(1352,15168135351),(1353,1148557009912447198),(1354,999920628009640090),(1355,11363464597822077575204),(1356,9408974521053518610654),(1358,112712626946228),(1359,1153060609002791125),(1360,128656686538949),(1361,15705358435),(1362,1017920730653180084),(1363,1153061706165346478),(1364,140754602614943),(1365,959373384130732181),(1366,14899732639),(1367,139103053717676),(1368,1638485),(1369,1736904),(1370,4685968447310783823923),(1371,1153061708514156719),(1372,140204444623079),(1373,1035932929870848162),(1374,1058450378654703779),(1375,131957302050973),(1376,1245305),(1377,1720475121737383995),(1378,11585127268431583174682),(1379,8523251547150365376681),(1380,107606351922296704683540516),(1381,196819964190758),(1382,8670987641972017627331),(1383,986405429537317021),(1384,8634076146023695663258),(1385,136902688047273),(1386,140203706245310),(1387,563016481458839608),(1388,122059281047731),(1389,778311),(1390,1058470720022175893),(1391,228706942279783),(1392,1139515171880214698),(1394,1058463023441027221),(1395,1720444883825385566),(1396,1720444883825385563),(1397,208915598770267),(1398,855787295844130979),(1399,1053958868621434964),(1400,11363865418738669363250),(1401,113261375922331),(1402,1711436585461702747),(1403,1153058409308160169),(1404,1458275),(1405,14228717689),(1406,940910601334190783687191593080),(1407,210015244214303),(1408,11437481256048577101871),(1409,8670969634721742831774),(1410,1711436584051974173),(1411,208915598319645),(1412,139101912670389),(1413,9335110951675620638893),(1414,132507057873052),(1415,819742003801809045),(1416,1135019818724262044),(1417,1135028616360861876),(1418,8523251548799699968169),(1419,15168086163),(1420,14295793821),(1421,1135026967160651972),(1422,71939757218683061540380835),(1423,127006613586066),(1424,6936804533563573993620),(1425,103366442524835),(1426,1071984270166769859),(1427,7859249834636969795720),(1428,15772180658),(1429,631425591033135778060691587231),(1430,15168086179),(1431,15772065955),(1432,9372026984762298851546),(1433,139651399532569),(1434,139651399745662),(1435,1720444882952609847),(1437,195720318378052),(1438,131949919182951),(1439,14899667103),(1440,9298240007367009214618),(1441,986391685037899923),(1442,13355951675504417628234),(1443,986401580642582683),(1444,1720477324451766366),(1446,130304208863397),(1447,579424250922595948957863018691),(1449,995400533492850834),(1450,8892402629447102578844),(1451,8892402629444485013660),(1452,1630365194897940554),(1453,6369414459848786694579663816376346),(1454,89464975092337560468619289),(1455,1004422574141300882),(1456,109962438058024),(1457,9297996782744386895935),(1458,1067475172176011466),(1459,959377234770280594),(1461,1044957722989633672),(1462,140202699505838),(1463,17114587310),(1464,117111075815572),(1465,8781713157803979694253),(1466,11437260581316170539046),(1467,1693453527530406009),(1468,98967321780281),(1469,229255087276082),(1470,126458065084500),(1471,4058747612061388652585),(1472,179774580604946),(1473,4685914399168258334775),(1474,140754200355017),(1475,208915598368813),(1476,122059616534681),(1477,140754199961753),(1478,93095405637018588191014948),(1479,1040440927611838622),(1480,1153058409979633848),(1481,1144036915529965726),(1482,131956831412335),(1483,11437553315291949621270),(1484,7859159753297432559769),(1485,990909029500248243),(1486,9187437918794227794073),(1487,995415378645057725),(1488,1720507014486941790),(1489,111230030895653536008077418),(1490,27506124907062259125338139),(1492,14966595740),(1493,855785096552530073),(1494,9371990951566763573449),(1495,129204562968722),(1496,1878054926790713394),(1497,14899667097),(1498,140204713124024),(1499,139648178307145),(1500,126038375449184045097173033),(1501,1004406083547381919),(1502,127007083389081),(1503,206720266993785),(1504,109961364021272),(1505,14630772831),(1506,120960977592474),(1507,77380144857966262831407275),(1508,1736825),(1509,4827755765672994872631162500858019),(1510,139102919499924),(1511,128657827389637),(1512,1153060608599883932),(1513,209464213692484),(1514,9298158932676165722259),(1515,1603340845535633449),(1516,8523323606392395554974),(1517,202317723713613),(1518,8855491107651935027285),(1519,1071986469458256035),(1520,4612172461069388365874),(1521,9372026984762365960366),(1522,11274723365),(1523,1035949974784377018),(1524,131949919068267),(1525,131957099847791),(1526,140754199847065),(1527,1062978720179380399),(1528,210015244656719),(1529,13245014476742516326422),(1531,1085498367583994057),(1532,9372026982009962094644),(1533,1148548761762652315),(1534,1139539913106489500),(1535,1121499673456353443),(1536,12765570287405265018909),(1537,990909028090732696),(1539,15772082339),(1540,15168102547),(1541,120960574726301),(1542,131955624050800),(1543,8191345281055881330840),(1544,128106796474565),(1545,1630372891680661546),(1546,4612194979067524980777),(1547,8707723493685574607012),(1548,77078319217912082282799263),(1549,1144045709810909342),(1551,13208364209366475989071),(1552,8670825501388973662362),(1553,1711436583985127484),(1554,631421964218832994419017760942),(1555,69520023853916902279889046),(1557,9408974513905283350715),(1558,100066833408057),(1559,1148557009375445182),(1560,122059281064098),(1561,1148518522240155807),(1562,140754603040999),(1563,1387139475112747028),(1564,999899183438823573),(1565,75262569062031781549850772),(1566,66801195160903945496641682),(1567,102266259726501),(1568,878301993499820183),(1569,8670969634170376544442),(1570,130305551278274),(1571,995399983804268701),(1572,851279295821291666),(1573,8043739782374401204373),(1574,544997684500004920),(1575,129207784456373),(1576,13020602547),(1577,1040442027056234642),(1578,8781695141208057569449),(1579,1153060608600146101),(1580,1153060609002799291),(1581,1040456321512710295),(1582,1085498367583789209),(1583,7859159754946901352601),(1585,136901614280841),(1586,136904701288617),(1587,106665178718370),(1588,13020651699),(1589,8744675526429528965284),(1590,918837140670292132),(1591,131405465313438),(1592,574474002033287802400930152614),(1593,12148170806),(1594,8781713157805590503619),(1595,120960574726297),(1596,130307363242181),(1597,208923316428892),(1598,124808261599429),(1599,70730683861140239514165410),(1600,4169459615997574684745),(1601,990912328102273171),(1603,1144034165945254038),(1604,563012082405703748),(1605,860288694569083016),(1607,9408681751889541669027),(1608,138552223965370),(1609,1035952722691031239),(1610,569516497928940579173858312344),(1611,1058467972988494019),(1612,136904768413849),(1613,1153061707239350458),(1614,15168135349),(1615,136905372377257),(1616,1153060609002922204),(1617,126457461932231),(1619,1121528813870047413),(1620,1121500773102297254),(1621,4686036005154961473596),(1622,878300893853974677),(1623,132506923622601),(1624,1720571878760570927),(1625,1080995317913796767),(1626,1144051207033528473),(1627,120960574890179),(1628,64079857656643871671869592),(1629,855785096552456355),(1630,7859159751647963676825),(1631,8781713157805590405283),(1632,1139540462862295221),(1633,120410818715801),(1634,819753550150434983),(1635,122060556378259),(1636,1711436585125765173),(1637,7859128224800700661913),(1638,210015244574799),(1639,4612172439626495467540),(1640,810737553594581141),(1641,100617462005913),(1642,1148520721666203814),(1644,1153061708111470767),(1645,140754603040975),(1646,616563659809352239834249511062),(1647,1135011022027194517),(1648,7416419872882214289558),(1649,842274297670394025),(1650,14899470489),(1651,1135029166586626245),(1652,16107839691),(1653,1148538315060330682),(1654,126457259802709),(1655,131951596798037),(1656,126454038577237),(1657,195720318345284),(1658,1736856),(1659,1153061707239186583),(1660,102265051635863),(1662,8191340768108593004690),(1663,860289795624386711),(1664,837761893560393765),(1665,113811936993429),(1667,579422437386238531228627591315),(1668,8523355142587386716296),(1669,986386185600532627),(1671,97318457401512),(1672,8855247873140889280564),(1673,614073272288864169763793993876),(1674,1144016572014460980),(1675,1071985918628880557),(1676,106663500832919),(1677,999919528095088794),(1678,1153061708514443471),(1679,8634112153374935605300),(1680,14899863753),(1681,1040454124167520447),(1682,122610245025966),(1683,1148544913472209071),(1684,106665178718354),(1685,8634080632029593223327),(1686,9187550532427431878822),(1687,119860459299015),(1689,8634062631925674623125),(1690,71939794188730202729169068),(1691,986405430141468826),(1692,1076460377775333538),(1693,4612194957624565211177),(1694,9445872475962764271764),(1695,113261375840403),(1696,9335124487216131555484),(1697,131954818023509),(1698,130857387475107),(1699,1135028614817333420),(1700,1135028614817333413),(1701,9187537021075908370600),(1702,633902376736029476273035395222),(1703,140202699612334),(1704,8744603467186022228116),(1705,1139527815861182617),(1706,103915929772194),(1707,959366237238042777),(1708,121510733455532),(1709,9335137999664885350570),(1710,9408884439712907468966),(1711,120960574496915),(1712,1058470717337813140),(1713,8117526758119349354642),(1715,132507192090782),(1716,6678523090535762395284),(1717,14967070894),(1718,9335110958272690364570),(1719,990909028493385881),(1720,614082641722238621718240624804),(1721,1148557009375371451),(1722,139101912670395),(1723,539799590273130441112164728978),(1724,1153061707843092655),(1725,563016479982190648),(1726,7674750867053080805528),(1727,208915598811227),(1729,9408839389971127525527),(1730,1148544913472151727),(1731,1153060608667197621),(1732,140204444623049),(1733,136902688039081),(1734,136901614297225),(1735,572015983460925502),(1736,846777347407716521),(1737,8523224525002509721750),(1738,139651399532629),(1739,72846488553457668425375913),(1740,1148548761762881719),(1741,986405428933107859),(1742,1148557009375371445),(1743,9408879910273146044591),(1744,1071983718397452454),(1745,229256563884123),(1747,127008828047506),(1748,11585118262331840045098),(1749,855784546662473897),(1750,60754758146786543157821588),(1751,9408974521053518479550),(1752,1040432131384615062),(1753,1040435979809628329),(1754,139104932995241),(1755,9408915964908688171167),(1756,77380144857964063808143528),(1757,132507192058014),(1758,131407411994782),(1759,122059079737491),(1760,9445818463005819003055),(1762,127008828219543),(1763,127008828367031),(1764,1071983720075387046),(1765,72241878051680066983215262),(1766,8781690634855624491154),(1767,140203236335790),(1768,127006948999314),(1769,9408668240539762811033),(1770,5111716931694174626909302356852895),(1771,77077249104074580899995798),(1772,959374484850278546),(1773,1148531167496429742),(1774,140201558532279),(1775,7010587004609718722710),(1776,124809335447747),(1777,860287595661549730),(1778,6936804533563641110676),(1779,14094370921041806483550),(1780,15704498285),(1781,1148547113099706558),(1782,1053963273782206618),(1783,126459072544918),(1784,815249400968618132),(1785,842270998262964375),(1786,4169446090902155468841),(1787,8892393622247377756318),(1788,1720503715952058462),(1789,954863184950042678),(1790,5111719398808618551151119941419155),(1791,9187564044324349452482),(1792,873798943896707223),(1793,15503605923),(1794,15168135331),(1795,1720477324451766382),(1796,1139547611097424059),(1797,1135039063399309524),(1799,131407344656581),(1800,1139531116543434899),(1801,15503679651),(1802,1148554810351902895),(1804,8781708649257691013290),(1805,71032583243129772234465454),(1806,1612349146919657510),(1807,136902687924377),(1808,13135216819544397938756),(1809,631425591033135778060893118623),(1810,128658296987795),(1811,1153061707037761695),(1812,102265185853589),(1813,76775645018614514136187005),(1814,579413369261873683508621492378),(1815,14094393464882962882654),(1816,136351657132089),(1817,1148531167496462510),(1818,1053962722549948575),(1819,1062978719843868847),(1820,122608030015637),(1821,14227677253),(1822,39216992801527575382267219979256832170),(1823,14316384837781590286364),(1824,206720401080441),(1825,138554573144173),(1826,999919527222878402),(1827,8191345281055881379998),(1828,139648178307193),(1829,4464621031424040296501),(1830,842274297536159913),(1831,1144052860529279160),(1832,7158138430403755819156),(1834,120960977461407),(1835,9482765993799748903091),(1837,62266727195152508242870422),(1840,128658297020563),(1841,76776087785534669865943166),(1843,13208377722364716572713),(1844,589330793994154389098380648603),(1845,5050909321196418182810300444950690),(1846,986394983572717723),(1847,8117553791814291906722),(1848,990909028493410459),(1849,1135037410910306460),(1851,6936791021115222990996),(1852,9298212981914779746415),(1853,128656283467882),(1854,106664910143639),(1855,10404369016175146000402),(1856,8191178623127234265239),(1857,8117553797862008594618),(1859,7010609527555859275949),(1861,8191345281054807646370),(1862,846779545692692634),(1863,7047480482860056608904),(1864,114856808354489731648561244),(1865,15168192695),(1866,120960574865555),(1870,4787230559942928534560860313845922),(1872,102266662002749),(1873,752167665607172152),(1876,8670969634721742938274),(1877,129205636866194),(1878,196825936879654),(1879,1040455773703495846),(1880,9372081033455854870709),(1881,824258248618221716),(1882,10182981076687983411221),(1885,995395035397914781),(1886,8707921672961711890605),(1887,138551887888505),(1889,139648178307157),(1890,139652205052030),(1892,1058466322579832990),(1893,828761849185181853),(1894,17114554566),(1895,544994935116955704),(1896,127006613659794),(1897,846777347407683748),(1900,1153061707037794462),(1901,120409812222110),(1903,13289119903),(1906,131951596871792),(1908,15503630499),(1909,66195846807381092850811042),(1910,66196215769284165007417492),(1911,15168192699),(1912,71637009259452786955165844),(1913,569511057762752311693304676501),(1917,7859231816388424515733),(1918,1058459173740961950),(1919,6936804533563976687785),(1920,129205905408183),(1921,114856808138313647308800092),(1923,122059079540891),(1927,138548666663033),(1929,106663500800151),(1930,9408902456310104449197),(1932,1035950523265114306),(1933,1035937878814245014),(1934,126452360929387),(1937,7010587004609114611861),(1939,9408875425916113141950),(1940,1711470125062791260),(1941,8117553791813754970268),(1942,616558219569349973360910762130),(1943,15168135315),(1944,1121496924677275796),(1945,1139540462862295213),(1948,139650460450984),(1951,66196289538246061134823594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441140 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3432a857f1e71 0x11a435a841f12ea 0x144c28280e7055a 0x19b2156c39b00b2) (w 0x15f455941918322 0x58c3fb439b8322 0x39c1cd82ac883f 0xb5c72d8baa81cf)) (q (w 0x14ac64042ad810a 0x17a21cdc89910d2 0x2072234c021003e 0x195640a881f1a22) (w 0x1aac71389110931 0x1a3628a86af1526 0x3752385c08d1d01 0x388c65947df805a))) (q (q (w 0x207e01688e906c2 0x2e8c302839b10ed 0x15443c18a270f3a 0x17ac21584990756) (w 0x104c56a8e431546 0x1a3440f803106be 0xe6e073851500b2 0x226443487911125)) (q (w 0x10ac4ef884a8857 0x2a8c721884d10a2 0x164346839b117a 0x199a1cdc0e70a2a) (w 0xe6c359842b8b86 0x3b64355439b81ce 0x19f4302858a8b87 0x26443c1895510b2)))) (q (q (q (w 0xcac721831b10a2 0x2f542f5800d04da 0xc41af841315aa 0x33dc35786b3103e) (w 0x126c1d583b70766 0x145402c839b1d9a 0xb470d405981ce 0x1ba400640e78056)) (q (w 0xcae07380bf17aa 0x1fa21cdcb3d10a1 0x199a2c5c7e501a6 0x9bc38d468d8b12) (w 0x1a6c5a18d288e37 0x20c60b1892a8f23 0x1fb241ac5330b31 0x11441f0458b8b16))) (q (q (w 0x22f616a8ce29073 0x15aa47ec96110c1 0x159a491c56908b2 0x159a4b0c45508a2) (w 0x29924ddc56b18de 0x14b45ee49df9182 0xb5458a49f990a6 0x23040e68e3c943f)) (q (w 0x13cc6ba88d709ea 0x3b0c2f78cee94a7 0x5ec0958f3e94cb 0x17bc438417b8ad2) (w 0x2a6e3178e6a94fb 0x2ace02c88e312b1 0x18ba571cdcb010d 0x2c562b58567045e))))) (q (q (q (q (w 0xcae1958bef0061 0x126259cc6b90ccd 0x19841368b3d9ba2 0x2d4647189591697) (w 0x2d2a5b4c3c30931 0x294e2798a5314ce 0x14e45a5ca6712b1 0x2d445b484f314a6)) (q (w 0x31fc6234a5380b2 0x37441c584230a06 0xcac70287b9001a 0x25646738b511c16) (w 0x2da402c8a5317aa 0x256402c4a5380b2 0x22de1df88b696a3 0x2fc64e8b130629))) (q (q (w 0x159c30a8c6f03b2 0x1ee402c85710ad6 0x2e44a54ba79c12 0x2f541958b0d001a) (w 0x26ec1c2800c8657 0x252e26484cb017e 0x88421884290c9d 0x185405c85690a06)) (q (w 0x2e9c1c2878109a2 0x15c4195800d1296 0x384c7048bd500b2 0x38245ea8959138e) (w 0x88602c8a530ae2 0x13444ef83851629 0x19844a5830b09ea 0x277c006432b801a)))) (q (q (q (w 0x294e116856e93bf 0x341c28a9b0462 0x132c26884f513be 0xcac3308a910616) (w 0x8c4317432b9e5e 0x164702832a89eb 0x13cc5a5432b8442 0x16419585391566)) (q (w 0x9bc34d862a8657 0x1024281800d01c6 0x132c2688b130846 0x24442b444f3993a) (w 0x13ca4efc9bb1306 0xe1463444f3817e 0x2fc64e87df09a2 0x1644ef84f3162a))) (q (q (w 0x32279c32b0442 0x140c71b80e30c56 0x132c21184091c16 0x18ae195822109a2) (w 0x3464b8e0b1191 0x88431580c1061a 0x294c54d462b8656 0x2c4c206845d070a)) (q (w 0x134426584230f72 0x13cc31584f50656 0x117602c8c9d0442 0x2fc06089831b99) (w 0x18ac11084f508ba 0x32746ea445d80b2 0x18ae1958b3889e7 0xc45ec8b4d17dd)))))) (q (q (q (q (q (w 0x9b402c8c9d09e6 0x18ac2bc845d0656 0x1ee450547df80b2 0x13cc5ec81590046) (w 0x9b40058059193a 0x18ac2bc845d0fbe 0x299a195c32b00b2 0x2acc060845d952a)) (q (w 0x164195853916a2 0x7260e483168657 0x18ae22a84511421 0xcae1958b6900b1) (w 0x1f7e2b682a10cd9 0x140c0ec80e51685 0x2532505c7b90a07 0x1344137800d070a))) (q (q (w 0x277c08180bf09e6 0x382411080590ae2 0xefc736494d8656 0x184c4b0856709a2) (w 0x1641958571129a 0x294e0108b10929b 0x277a533cb130995 0x9b4704822109e6)) (q (w 0x1641958571129a 0x1641958571138e 0x30422e88e28443 0xbc1fc850288bb) (w 0x238c22e84d10f72 0x14f429c89590182 0x1641958e090442 0x7342ec85b08443)))) (q (q (q (w 0x13ce0a187f88657 0x212a281ca7d10e5 0x20b2498c931072a 0x2a44662482d8572) (w 0x116c2b385790cc2 0x1640178eaf08ae 0x8ac2b4494d8442 0x38b418c4a7d844e)) (q (w 0x4140838dfc952b 0x2ace6e889ba9537 0x213442d893112bd 0x10245a087909263) (w 0x187c0e985b7098e 0x14144984b1197de 0x15dc2bc8c9d0442 0x1da2498c0591672))) (q (q (w 0x382c2d7805b0aba 0x2a6c0068409118a 0x24c45888031017e 0x32744a682211672) (w 0x1da602c8e1300b2 0x63a498c3fd099d 0x8941c5818f885e 0x16479784c3098e)) (q (w 0x235c4988d74844b 0x1b141128875062a 0x340188dd11a46 0x1641108f2f1566) (w 0x1da44a682210a2e 0x116c2b342259c0a 0x2455944c788ae 0x1c6a362c571098e))))) (q (q (q (q (w 0x1b14006803114fa 0x145c2b884c713be 0x1b1602c8221044a 0x131c36289091a49) (w 0x88402c82250ae2 0x1b1652a8694844b 0x2a523b4c9090061 0x21d6015800d04de)) (q (w 0x2f8c115871b0019 0x1c6e113871a9213 0x2424018856d001a 0x260c27a856c9213) (w 0x1f7c1b744f59212 0x116c00680c1152a 0x197c11084f5005e 0x89429c853d0a76))) (q (q (w 0x1fcc0ce44f580b2 0x1f7e3bd85ff04f2 0x1f342e385971472 0x1fce4af87cf033a) (w 0x1f3c3f987df17f1 0xb7c1f6885b12be 0xadc03a8c83055a 0xa1c07086b9038a)) (q (w 0x199c336831b00a2 0xeec24b869b009e 0x115c00680310182 0x14a4110850509ea) (w 0x14e429e853b0cbe 0x2a5203ac059044a 0x27e442641c586de 0x140c5328e7a89eb)))) (q (q (q (w 0x127403f8ec509ea 0x8944ac85590a72 0x1d603a80590aee 0x127433680990029) (w 0x341a04cc3bb060e 0x19b2183ca531626 0x13e24b804f050e 0x13c2b689830e35)) (q (w 0xbc30a869b060e 0x8844ac80c1038a 0x14e429e853b0cbe 0x382402c8571044a) (w 0xd643d0404f80ea 0x88428989590062 0x13e0278059044a 0x13c05f810710e9))) (q (q (w 0x89429d853d0a72 0x159a027c0590442 0x349a03ac625077e 0x2a4c505422186be) (w 0x1344312840707f2 0x1c06088e30062 0x30602c804f0442 0x3445b8a9319cd)) (q (w 0xc402780590c4a 0x30402c804f0442 0x30602c80c112b2 0x302112cecb021d) (w 0x5ea060c0591c26 0x9b401888f50c4e 0xb743b7417b8a7a 0x13c28a80c0860f))))))) (q (q (q (q (q (q (w 0x299c3dc83568183 0xac54a82610996 0x384c05f83610a36 0xd847138deb0d5e) (w 0x16402780c10a36 0x132406c82968183 0x1cd43ca435789a2 0x1640c7805a877f)) (q (w 0x25841c289ba831f 0xb546388ac687f3 0x18743d944f582ee 0x187e30f8c548a37) (w 0x1aaa37dc6fb0c69 0x218238dc2310a2a 0x1e863f28735895a 0x16a38dc71b1239))) (q (q (w 0xe2456847b398f2 0xd9c35280ff09a2 0x10ac316891c8713 0xb6c726442b8e36) (w 0x1a9c4888eda8d4b 0xb401785190d56 0x31e42db442b8856 0x1c6e20d85b30836)) (q (w 0x23d23dcc5151935 0x30ac48e87df8c42 0x3ae21587b901d6 0x10ae41b8ccf101d) (w 0xb74453805b0cd9 0x31dc03582dd1de2 0x1fce03084908f73 0x2400582711651)))) (q (q (q (w 0x346c6ac8c0290eb 0x33f47078dd89213 0x24240118cb30b52 0x144631842a9263) (w 0x32241c6849107d6 0x214442a852b0b92 0x2164674866d056e 0x265432384cb09a6)) (q (w 0x1acc357849b17ce 0x10ae28a804d01d6 0x2144411895b0fed 0x203c42c880d10aa) (w 0x3ac35986af0f72 0x1454026866d05be 0xb4595442b8856 0x43c06d80de901b))) (q (q (w 0x134429f8e6c81b7 0x146431084070ece 0x14663bd896481bf 0x214c23285ed0d9d) (w 0x390c42888551096 0x253606f80308ecf 0x1d9a4adc4130b46 0x207c4ad882109a6)) (q (w 0x145407586af0d66 0x264409f47678856 0x134c33e87c3144e 0xc6c529840d0992) (w 0x9b456a83110bd6 0x390c006835f039e 0xecc3dc8d9b0062 0x256c3b383f51a42))))) (q (q (q (q (w 0x145424c881f0756 0x10ac07586b30d5e 0x168c406894c827f 0x21623b3c4130857) (w 0x4fe07586af027e 0x1f5e3eb84ad1021 0x3c9a406c2670679 0x2f9c1ae8a91070e)) (q (w 0x253628a8499027e 0xe3418d88d90cf9 0x37640f2885909a6 0x8ac7218931181e) (w 0xc46038ad51952 0x30c46c58ddd1b06 0x22c046894d1a42 0x4fc28a8bb30936))) (q (q (w 0x3ae07586af0d66 0x18942af8dd30061 0x18ac006413f9b0a 0x33f4018855f91ee) (w 0x361409f86ad06ca 0x157e2af8cfc827f 0x3052315c2691c05 0x184448048d98a5a)) (q (w 0x253629d86609263 0x11ca4adc6b31721 0xe147354a0b8c4a 0x2b44268800b0a76) (w 0x295601586ad01fe 0x1344532c3851649 0x299e35680ff15a2 0x24f419681f5062d)))) (q (q (q (w 0x5d42b64a7d84c2 0x16c53685e29537 0x1d43c04a6d8cca 0x353c70d40758a76) (w 0x104c13780df001a 0x3ac137c8db0b46 0x2acc22e800c9567 0x12641e083c31c26)) (q (w 0x33e2559c0eb0a2a 0x191c2068ad10042 0x1fdc69d880e9623 0x216442a88371046) (w 0xdac15389831a5a 0x186c46d8deb18a2 0x1acc5598b110a72 0xf0c1e08cf70d5e))) (q (q (w 0x3ac28a849b0932 0xa9e6f6848a81d7 0x3423683b507c1 0x2ace5b3848b09da) (w 0x238c4b0853d11f1 0x106c03a48f98992 0xc203ac2211c8a 0x2a7a45bc53b116e)) (q (w 0x25542194a9f8d62 0x2c4e0158e468867 0xd4a58ac6271531 0x1344005853b070a) (w 0xb407f836515a2 0xac5508a2886a7 0x299a514c4c9005e 0x3fc0184b2b805a)))))) (q (q (q (q (q (w 0x22fc2658b131683 0x13bc35e4b139bd6 0x2d0e30d86a701d6 0x23dc7684b139626) (w 0x132411088e3017e 0x2b52471c5150996 0x23de28a84cb14f2 0x23dc2ae8f071c8d)) (q (w 0x1324265841b11c6 0x157424c48e38a2a 0x23de5b480308abb 0x13bc07586bd1239) (w 0x238e28a88e30aba 0x2a6401884ef11f1 0x145411080eb11d2 0x252c05f817a91f3))) (q (q (w 0x243c571417b8996 0x2cf245bc625116e 0x22dc1b080bf03a2 0x11744ac817b1ab2) (w 0x88403a88f90c4a 0x28a203ac8e30a2a 0x3ac0188b1509de 0x14545b485151656)) (q (w 0x126a0bdc07511c6 0x22de1e081d19622 0x5ec28a86250932 0x2f4568407580ea) (w 0x20743bc880682f7 0x88447488f68ef3 0x238e03a86110a2a 0x260c28a88b70add)))) (q (q (q (w 0x36fc2af48b795aa 0x145401783c31416 0x22dc29d81d08abf 0x238c03a86110abe) (w 0x15d41a948b78a2a 0x2b5445b802b1656 0x1d628a80750c22 0x2c4a1a9c4030c69)) (q (w 0x100e03a851504de 0xc245bca8b1bd5 0x13c45868e37155a 0x9bc6218e45116e) (w 0x14e44a285151bd6 0x1c0a03ac0750806 0x23d4188426f957e 0x100e1368031039e))) (q (q (w 0x1c0e03a85151041 0x24dc30c8617168d 0x170a410c2671b32 0x170e07586bd103e) (w 0x3afa40fc35d1041 0x278a410c70309de 0x208445283a712da 0x145403a85c3103e)) (q (w 0x1c0c2778d5909a6 0xe9e28a807517ce 0x207c63e88a70495 0x356428a80750b86) (w 0x198438184ed09de 0x18d2125c3a704c2 0x2f9a1d3c4650bda 0x215c28a80750496))))) (q (q (q (q (w 0xc6c201424b81d6 0x170e6598bfa8807 0x193a381c2cf055d 0x263a0f9c5b303e6) (w 0xbe2410c2b502b6 0x325c72248b79cfe 0x247435e84ef01ba 0x104c311802b01d6)) (q (w 0x3cca06ec5150496 0x2a64471c4ef0bba 0x3ac12585150432 0x23a431084ea91d3) (w 0x145410c88e301ba 0x145403a8be70496 0x101c48680de81bb 0x1d45f340df8c42))) (q (q (w 0x23d435640758a2a 0x92c28a860b01be 0x2cc5868e688497 0x325c26484cb0802) (w 0x374125807489d7 0x19461f8d6880eb 0xd5c00685b30f8e 0x3765ef802f080e)) (q (w 0xf841f180130b0d 0xd5e1da838a8497 0x35421bec37d1115 0xcf23e3c6f71612) (w 0x244c3dd48e984c2 0x2a043e348f786ea 0x23e637b8abf0bce 0x2382486c5bd199d)))) (q (q (q (w 0x229434786630b72 0x36641c689731aea 0x383c745826d15f2 0x2a6426480750916) (w 0x1324075848b1c1e 0x88401848e18a2a 0x243c35e8e26921f 0x13bc0758a990c4a)) (q (w 0x222c50e8a44921f 0x244e5518e430ef2 0x20cc48982bd1271 0x22943314913903a) (w 0x244c4da88a592e2 0x13bc017846d1c86 0x1d447084d309da 0x99c1178f229227))) (q (q (w 0x3ac1af89131532 0x1454470890f09de 0x14543168a98845f 0x244e07588e109de) (w 0x2a6422c844f0495 0x145447084ef1226 0x243c11780eb00ea 0x8be47085150922)) (q (w 0x92e28a88b900e9 0x8bc1258e611bb1 0x383c3128780845f 0x113e07582211532) (w 0x226440e8e4b1065 0x100c33e481d9126 0x229422e87c3001a 0x244a201c02f0056)))))))) (q (q (q (q (q (q (q (w 0x100e40e84031a42 0x113c201835d1b5d 0x3ac117838d073a 0x390c269851500ea) (w 0x24da117c8e109de 0x2a82201c361017e 0x1176264844f9a42 0x19f603a84ef06aa)) (q (w 0xfb45358905120d 0x2fc26584d109a6 0x2a642f586250062 0x3ac44e88970442) (w 0x1b7447b89068443 0x14b45358c890f8a 0x1e3c3bd8750914b 0x134c26483ed120e))) (q (q (w 0x1e6c31a8461114a 0x88444485ed0c0a 0x14b42dd867d113a 0x12c41178891112e) (w 0x1d41e380eb08f6 0xd7c74342218a2a 0x14544128074845f 0x3564196822f0806)) (q (w 0x100e11082610916 0x13bc2648d210819 0x100c1d0839d0a2a 0x115454c446180ea) (w 0xe7407584c9081a 0x3bb2302c0750742 0x11843028d590912 0x1d4201839d0742)))) (q (q (q (w 0x36ba110c2210a2a 0x88427780eb16a6 0x100e3ff848b0a2a 0x3764559809b027d) (w 0x19841388491164e 0x3414b853b076a 0x88424584f100ea 0x145420184d119d2)) (q (w 0x6b42288d448137 0x2a6209fc00b081a 0x13b409f809b0a4e 0x1344075848b09de) (w 0x126a04dc5150806 0x4fe11085150c8e 0x9c6228838515a1 0x4fc67484c507c2))) (q (q (w 0x145403a809b009a 0x2f3204dc48b0442 0x26c110813f9a66 0x26c28a845c852f) (w 0x280474843b580ea 0x33f2201ce43103a 0x2a647128cb31c1e 0x134c1258aa30806)) (q (w 0x14540758297076a 0xed604d838d0442 0x16ec14b8a0115f9 0xed444888970a5a) (w 0x884075809b071a 0x22645a2888a8137 0x3ac54c42979126 0x100e1388498876b))))) (q (q (q (q (w 0x32cc2d48cfd0186 0x26c5678515076a 0x122c27683550442 0x2d0415a424b8496) (w 0x14ec2b08ad11622 0x3ac54c8b150c4a 0x13244d188f888c3 0x131669984ef0996)) (q (w 0x32293ca0b0061 0x149c05e8959165a 0x282c55040bd89a2 0x131458a839d017a) (w 0x2f607580750742 0x2f412f84610cc1 0x2f603a83a1098a 0x383c65985a919f9))) (q (q (w 0x1d41d084c5076a 0x88428a824b017a 0x25424d409b8136 0x13403a849107d6) (w 0x2f63118a98812b 0x26c277822181d6 0xed6215809a8497 0x2554475899106f9)) (q (w 0x33f21bec7af0f6a 0x252215c02d080e 0x13b41da842b08da 0x92c04d8b4309de) (w 0x2566ec85150916 0x2546908d3f0935 0x1454245824b00ea 0x1d40cc8eaa812b)))) (q (q (q (w 0x35420ccc0950136 0x22a40cc424b8356 0x227c6794095812a 0x206c422889d1112) (w 0x277c60880868333 0x14e430d88bf1caa 0xe7404d8b431bd6 0x30a043c0750742)) (q (w 0x24221dac02511c6 0x26c1da801f1986 0x132c04a80750742 0x132a1dac51509de) (w 0x2fc60184ef1ade 0x145427784cb076a 0x2f605e8030876b 0xed428a809b01d6))) (q (q (w 0x13164578d1a88c3 0x6d60a482e50369 0x225c44e85c90331 0x118428a8ce48333) (w 0x6d41be8b7685cb 0xeac1ea85eb025a 0xb9424c8a990cc2 0x150460384c50332)) (q (w 0x118460c800d009a 0xe741c6809b076a 0x25428a80870742 0x10aa026c0eb00ea) (w 0x26c28a804d01be 0x277c608856e809b 0x384426540879306 0x37e28a804d09de)))))) (q (q (q (q (q (w 0x348424d80890179 0x26c03a80eb01be 0x2302026c515009a 0x2c246af8111016e) (w 0x2de03284ef0dee 0x2f610282031481 0x1341ce8eab0135 0x2da06fc075012a)) (q (w 0x2de00384ef0b0a 0x88205ec0bd0bd1 0x37c04d8515016e 0x1d404a83a1009a) (w 0x188406e8d588223 0x44468580311606 0x19405b8767017a 0x13428a80df04ca))) (q (q (w 0x26c03a80950742 0x2561208172809b 0x26e6d682e3013d 0x27e5df84330f5d) (w 0xd8c0bc82690569 0x18442b9856c816f 0x18e2b98062817b 0x23fa06ec3d10c9d)) (q (w 0xac26586ad06be 0x37e28a804d0c32 0x145430c835f0d59 0x27c42b4111809a) (w 0x1ff40478934813f 0x156c2698a9f013e 0x33f427880c304e2 0x37c01585150222)))) (q (q (q (w 0x1d402680630c32 0x43c04d40c381d6 0x4b61fa80748137 0x2a145688e290136) (w 0x4442ad80c30012 0xac30c80df09e2 0x13428a8075005e 0x119c41c40c381d6)) (q (w 0x4461b086ac81bf 0x145403a80c31049 0x9c431f83e082e7 0xd8408884d10d56) (w 0x1340318173017e 0x5ce28a80eb00ea 0x4b20bcc1d903c9 0x1a44784199903e))) (q (q (w 0x1454265829d091a 0x9c426841b582e6 0x1ff456a80ff0443 0x18c54f8a8f013e) (w 0x30c28a80eb009a 0x1d40da84d302e6 0x18fc1c486aa84e3 0x185c04f801307d6)) (q (w 0x1340318a9f04e2 0x5cc061851501d6 0x2ecc03a81b509a6 0x145409641738a2a) (w 0x9c60bb8d5c836b 0x145403a83651049 0xa760b981b50186 0xb8e30b8b3f0061))))) (q (q (q (q (w 0x1340da829d0d5a 0x30e0b980c30a2a 0x30a0b9c17b0061 0xa7628a807508ba) (w 0x1454088886700e9 0x186430b87808223 0x145402681111c1e 0x2c4404d41118186)) (q (w 0x4c04f409b9412 0x38d4087809b1d1e 0x3ac0268a9f0d5a 0x34cc03a839d0a2a) (w 0xa7427884d30222 0x38d4412409b8186 0x26c0da855b0d5a 0x26e03a80c30a2a))) (q (q (w 0xad214ec0130139 0xa740da831f02de 0x27c0b98e35001a 0x191c57984d30062) (w 0x186430b84c909a2 0x444699809b1c1e 0x14540268a9f01d6 0x26e03a80c3073a)) (q (w 0x1454264844f0915 0x664026409f80ea 0x229c04f8d590a2a 0x229c0da40c38136) (w 0x37c67e41118136 0x9c4150864081bf 0x37c71280651aba 0x156c35683650062)))) (q (q (q (w 0x37e12f804d00ea 0x44406f861905c5 0x1454075804d00c6 0x30e06180750136) (w 0x92c11f83dd0c9d 0x43c5408031013a 0x2b442448d5909e2 0x1ab206fc39d1622)) (q (w 0x13403180df1c6a 0xe742448eed01d6 0x356427680750186 0x11cc28a809b013e) (w 0x30c1ce84891dda 0x27c6ac84ed00ea 0x33aa06fc5150136 0x191c579809d07aa))) (q (q (w 0x383c30c861709a2 0x1224776804d01be 0x13b403a80c3073a 0x145404d809f1ab2) (w 0xc206fc515025a 0x1ab43278e3508ce 0x44602680750ab6 0x150c3238ddd0da1)) (q (w 0x4443088e0f0c2e 0x97c544824b1be2 0xe742448eed01be 0x27c6ac84ed0186) (w 0x3ac03a804d00c6 0x39c204dc09b0a2a 0x132c04d84130056 0xf44527409f8a2a))))))) (q (q (q (q (q (q (w 0x37dc32784990936 0x35645868d17047e 0x182c015809f09e2 0x1d402680630136) (w 0xc204fc51501d6 0x1454026860b09d6 0x30e04d88bf013e 0xc4233840703e5)) (q (w 0x182c6ac84f1161a 0x134031809f0186 0x18e04d80eb00ea 0x18c00680890935) (w 0x2c345ef8d170a2a 0x13404d860b09e2 0x1ab2026c0c31ab2 0x9bc34340638206))) (q (q (w 0x138443940758d16 0x27e2bd8a9a8137 0x30e168825f1b3d 0x37e29c85790c3d) (w 0x14ec2b7838519f9 0x13442640eb8012 0x1262088c857094a 0x100c268412d870a)) (q (w 0x3ac01781d082df 0x189c0608d27045a 0x145402680590056 0x7c67c40eb8222) (w 0x10942f4849b0996 0x14e471b85b71c16 0x8a44808a9301d6 0x1640608d270c4e)))) (q (q (q (w 0x3ae28a804d0222 0x20612f80810e05 0x7620b3c1671595 0x14f43ca417383ea) (w 0x6d60e685b28333 0x6020e8cddb1bd5 0x17d40b341f38256 0x3fc110893482cf)) (q (w 0x116424c41f58206 0x9be016855e847f 0x30ca138c0bf15a1 0x3ac018429d9b6e) (w 0x16428a86af130e 0x2d62171c04d0222 0x21c4439809b06a6 0x186c0fa82e285cb))) (q (q (w 0x14543578a930d56 0x7d6026811100b2 0x164075826f0061 0x9be02681110182) (w 0x13402c8a5514cd 0xb8e3568365005a 0x21dc439809b0d9d 0xfb44fc82e486a7)) (q (w 0x3cb2172c4d3118a 0x27e41a943659d76 0x7d472188b90bd6 0x145413782e30c22) (w 0xb94026811100b2 0x184472185eb1172 0x16428a826f05c6 0x9be0fa804d0222))))) (q (q (q (q (w 0x101c3c68b650a35 0x126a0e8c53903a2 0x30407581d119fe 0x9bc6f5893103ea) (w 0x44428a804d00b2 0x3ae30c875c809b 0x1f72088c6270d4d 0x1aaa0e8c7f70596)) (q (w 0x274c32641f586ba 0xaec14a426f8bb2 0xb8e25588648597 0x20f2172c5ef16b1) (w 0x2c721a9c4ef0a12 0x12c00680310c46 0x126424e851d0a3e 0xe26741848a86fb))) (q (q (w 0x3ca21daccf70931 0x92201cb491372 0xa2c636806d0406 0xb7c762441384c2) (w 0xb746ab80a48857 0x14c13d40a580da 0x42219c2c904aa 0x147424c4011809a)) (q (w 0x10c427e444f876e 0x117632f838a88b3 0x1252230c9610819 0x1a0c584848d8742) (w 0x361a262cb9d00d6 0xf6400c44d18356 0x13863518dd687b3 0x21b444084d510ed)))) (q (q (q (w 0x13f62e585cc89d7 0x2dac22d81a11b41 0x10c0448bcd0a42 0x145662989271172) (w 0x146e24d8f190939 0x12446ec80430012 0x156e27b83a28a4f 0x2c3c047848f0012)) (q (w 0x4144d084988abf 0x16a62af8585805a 0x16a42e5c7730935 0xb6c16a85cd8a4e) (w 0x199c3358bed0af2 0x13bc4b345e993de 0xaa43304605979a 0x91c00581570362))) (q (q (w 0x8400f83a318fa 0x187e045801700de 0xc743f486e10fcd 0x19fc1d188ad166a) (w 0xbc30f848f09ee 0x36d42828b310a42 0xe342f486650d5e 0x15e42e585a9011a)) (q (w 0x187e2c1841b0c0a 0x304401084f71ac5 0x16a4045861f0932 0x187e2c185790b96) (w 0xbc65d8cc106d9 0x268400684f7085e 0x237a320cc1106fe 0x342908cbb005e)))))) (q (q (q (q (q (w 0x10bc1cf805b1982 0x2c2477f80248c8f 0x97c247806d0c8e 0x22c04686410932) (w 0x160c33285790b96 0x3bfa045c5e90d5e 0x97c0458aaf0d06 0x160c2e585a90c3e)) (q (w 0x22e2bc85e90cca 0x1f3c51385510e69 0x142443d45a99692 0x2b0c3e78a270aa2) (w 0x216c0d385a906a6 0x190636b8d8e8c3f 0x1fbc3f287db0fce 0xeac3a58aa30c3e))) (q (q (w 0x4140c484990362 0x1abc6da89d90056 0xa0435283551632 0x197c0a78ed3002e) (w 0x17a433286831dfe 0x2abc2bc85830a4e 0x29d20c4c08b0916 0x1f943f487db0dae)) (q (w 0x69c2d442818fde 0x16bc551828110b6 0x141459883ab1946 0x197c0c4849b093a) (w 0x1a940a78eff1da6 0xd5455786830cfe 0x36d4045848b0a4e 0x17a433285830d5e)))) (q (q (q (w 0x1fc4006408b8af2 0x1904428418990ea 0x216c0c4883710a6 0x19fc65183ab0d5e) (w 0xa060118c110916 0x18d20e4c26d0391 0x218444284650b76 0x289c3cf8551110e)) (q (w 0x1a522d4c7cf0fa2 0x69c2d4861f9786 0xe1c00645a99546 0x296a320c7f11d7a) (w 0x119429b85510b76 0x226c435888d112a 0xa043208aa30b52 0x1fcc24583550cfe))) (q (q (w 0x1abc1d58ca31822 0xf2c2a842818046 0x1e743bd8a271676 0x225429b85bb0c6a) (w 0x6221e5c52b08ca 0x2d7c29084531ada 0x2304109801f1182 0xf2c4464189803e)) (q (w 0x27d2109c89b10d6 0x212c42a83cb9436 0x69c6fc87d10f3e 0x20c28281890426) (w 0xa0424e849900fe 0x24ec30f41898d5e 0x69c42583cb0f32 0x2a74347421390aa))))) (q (q (q (q (w 0x33ca1e5c5a30503 0x119429b85bb0df6 0x226c435888d112a 0x16c00683cb0426) (w 0x184012842f073e 0x122c247838d00d2 0x6263578189155e 0x29241b581a30565)) (q (w 0x2c641aa8ba90a42 0x2ecc45585cb08ae 0x22c6a98189010a 0x36d42c186650af2) (w 0x208a045c5e90d5e 0x84e39c818991f6 0x29fc42d882b0f9e 0x123c017868306de))) (q (q (w 0x414587808f0a42 0xf2e03b86af0a0a 0x2e841a9cac306a5 0x17ac0c487390f9e) (w 0x198442d854316e6 0x12c018867f126e 0x1abc0038cc70112 0x37e22d4cd2100ee)) (q (w 0x62439c87cf06a6 0x1fc40e4885b034e 0x1bc24786830cfe 0x265403b86af001a) (w 0x1a0c34d836880df 0x22402580310b52 0x1abc012806f198e 0x34bc6908995073a)))) (q (q (q (w 0x17341d083cb0932 0x19842a08abe80df 0x91c09384f90d1e 0x31241ed8b0f0056) (w 0x7c27c848f198e 0xf2c24c83d500de 0xe7415b85e91b6a 0x250433682d50b9a)) (q (w 0x2c3a037c08b0e42 0x13bc6078089820a 0x2504390806f179a 0x1be045866d05aa) (w 0xb04093c69b06dd 0x2152123ce571aea 0xb0636b885114ea 0xb044218993107d))) (q (q (w 0x216c41587cf144e 0x1f8c5e782470583 0x1abc5e686050a2e 0x91e28285cd0742) (w 0x141424e83ab0581 0x35d432443538936 0xe841ce835306d3 0x91c290810106d6)) (q (w 0xedc357849b0756 0x36d403785cd093a 0x250433682d50bd2 0xb02037c08b0e42) (w 0x34bc28285431ada 0x212424d86610756 0x1c0048043008e 0x376427b8aaf0fc6))))))))) (q (q (q (q (q (q (q (q (w 0x1bc245849106aa 0x1c842f486af1b6a 0x22c33682d51282 0x1264082855e80df) (w 0xc743ee4247893a 0xb5403785150583 0x1abc045866d0e42 0xc8441b406f8bd2)) (q (w 0x22e405880f04f2 0x2d243e785ff10b2 0x23c082849884f3 0xe8c004837f16e2) (w 0xd4e2478491085a 0x14424784d30805 0x84c3e1427984f2 0x6244a9808a8427))) (q (q (w 0x3ca4269848f00a2 0x141424d80770426 0xe84453408b84f2 0x337c1894189865e) (w 0xb45874213926e 0x2dd213cc5cb1342 0x1b5c41b43cb8dae 0x145629c8c4e8807)) (q (w 0x369a0c8c5710321 0x2c7a2afc6611c06 0x1d8c628848f00ca 0x16a626981910ae2) (w 0x16a22f4cdfb1065 0xefa2d4c5711282 0x2282021c7950086 0x1cfc2d446059106)))) (q (q (q (w 0x142444045a98ae2 0x24ec5a4461f9142 0x10dc41146418f7a 0x25544e886910806) (w 0x182463a85148c8f 0xbbc2dc84830a72 0x120e2d485710cea 0xb0228ac5391939)) (q (w 0x20da2d4c59105ba 0x148447484830c8e 0x15b40828e951306 0x249c62984670c7e) (w 0x15c451888b90776 0x260463182dd056e 0xb4434881910b52 0x7c28041918b22))) (q (q (w 0x64455c885a8907 0x164621685008323 0x2943dc88a718ee 0x18fe28b84988b53) (w 0x10b41c0811f0049 0x47e0d580e50a7e 0xfc61f885fb0b2d 0x249c5fb80831b75)) (q (w 0x191e69c856a8b2f 0x97c6d88dc509e9 0x3e411244f58af2 0xb7412f8a491756) (w 0x89603580f681f3 0x192616e80a5814a 0x26ea22ccabf08b1 0x26ea33ec4c71052))))) (q (q (q (q (w 0x32352c497020a 0x1b46041807f0ed2 0x1b5e248842d091d 0x1bee33589ad0cd9) (w 0x267430084430aad 0x1c0e2dd88628887 0x2140d183d9093d 0x68e4d880f919a6)) (q (w 0x1a5442985391729 0xf9a39ac855142a 0x15dc45c83e796d6 0x10d4018474b8776) (w 0x1d6c0f48359075e 0x1b0c41184991952 0x118c51783ab02b6 0x21445ca8993131a))) (q (q (w 0x215413083c70e96 0x1cd43e78a27063a 0x1bc33080150fee 0x98432b847708ea) (w 0xcc435a87dd046e 0x7a6357885b0a12 0x1ad413087350cc1 0xdba18ec6af10b6)) (q (w 0xdec1b5828905a2 0xc5c34d8a5700de 0x1f3438484b9014e 0x98428481e9063a) (w 0x1abc42d87dd046e 0x141427241e98662 0x2304168882307ea 0x10bc036874b0826)))) (q (q (q (w 0x1984245848f18f2 0x216c35a82610662 0x542778cc10d5e 0x104a18ec7dd046e) (w 0x330418e82db1432 0xcc43ee823709de 0x3fc0ec8ae0863b 0x176c3b880c50056)) (q (w 0xa2c209806500da 0xcc416d8bff1dfe 0x35dc57043f584c2 0xa2c3d2837b00da) (w 0x104e13083310512 0x984460855f09c9 0x2464357885b0a12 0x104c16888231816))) (q (q (w 0x7a42698cc107ea 0x1f7411b831d109e 0xebc01f8b8083d3 0x1cb425b8391087a) (w 0x152c4c68993023a 0x1dec513865d0e12 0x14ac34a87cf0f9a 0x212c1838851172a)) (q (w 0x1354284846f0946 0x3044268137109e 0x7a416e8c5f0512 0x984198885b10aa) (w 0x30ea08ec6b50d5e 0x941b280e3024a 0x98461e81f9155e 0xcc4344868b0862)))))) (q (q (q (q (q (w 0x7c0718c3a83d3 0x1dc40228d3c846f 0x1c11b8bd1004a 0x1a24345843104c2) (w 0x13bc02742378662 0x1a2c11b81e9009a 0x228a08ec11d0662 0x7a6245848f085e)) (q (w 0x1b3a11bc02f06dd 0x1a6218ec46509b2 0x3382198c695043a 0x2ecc0428a2301f6) (w 0x33c3d343658026 0x4f40008c3704ee 0xfd60728500819f 0x10d62488413885a))) (q (q (w 0x2e5a2afc4ab1095 0x2fda2edcb3714ee 0x56c49546578c22 0x2eaa2b5c5eb0ad6) (w 0x27c01846cf859e 0x1cd628e851f0776 0x133a3a8c5390ee9 0x10c424540b38166)) (q (w 0x3b7c4c1442f885e 0x21aa3adcdd10ade 0x131c4dd47678a12 0x1da64bf87ea898f) (w 0x17be3f785ef0fcd 0x1dc624e86a50931 0x2ec21f0c39d07c1 0x1c5c57545358a6a)))) (q (q (q (w 0x3a323b9c4d90e2f 0x13c402c477583aa 0x27bc5f684fe8f03 0x1e3e3118b6e8f1b) (w 0x26243558d7916d9 0x1cba3ccc98911ea 0x3fc1b747a585be 0x90a3d3c3170622)) (q (w 0x197421e837904aa 0x21842958993031a 0x12dc3e78a270946 0x350c23787cd0e12) (w 0x128c42f47db9742 0x3046ca87db0fd3 0x365428487e88fb7 0xb7c70f872f0fb6))) (q (q (w 0x1e3435786b509a6 0x50442680c109f6 0x387c380478d909a 0x1e3440984a31022) (w 0x13ee06084fb023a 0x219443480d310c1 0x11ec2158ad28f1b 0x10ac03788788857)) (q (w 0xb4017836c8857 0x1ad427b8c588fb7 0x39424747e99aea 0xd6461047eb80d2) (w 0x1fce21684908fe3 0xc23fec97509fd 0x1a9c3548ab7020e 0x16dc212840a8fff))))) (q (q (q (q (w 0x98418b48118b62 0x8de01682369027 0x10e62f984390c69 0x2eac66989990345) (w 0x22aa0d1c25f05ae 0x15f435c481b8766 0x31c240ec66d0cd6 0x15d45638d931b8a)) (q (w 0x4c4633481f82ee 0x1a223c8c7910d36 0x1262412c687173e 0x19c29143e787ce) (w 0x336455480308a47 0x191c2b3482999b6 0x22e422d87708c8f 0x1a9a3b8c5770776))) (q (q (w 0x2772415c6a9020e 0x24ba3f4c6b50fd2 0x50c15c8195079a 0x1fdc411816313d6) (w 0x1b4c39b89790a56 0x15f4425873b11d6 0x6564078a3b0afe 0x20dc07687e91c75)) (q (w 0x208c0b182b90796 0x19c40ca880f0fee 0x15fc2be85df1096 0x28ec2b888511476) (w 0x414587849081db 0x65624c849d048e 0x15f42b886f10b99 0x3b2123c6b51476)))) (q (q (q (w 0x3b612386b51366 0x27743308a9d18f9 0x2172123c5cb053e 0x21ba14fc85f08de) (w 0x2ac21e5c87b08de 0x20921e6ca3b0afa 0x21322e6c689153a 0x1f82076c0ed079a)) (q (w 0xf3451d857d0fd2 0x177e35a80ed1716 0x213433582470a4d 0xf3451d857d0ae2) (w 0x177c35a80ed1716 0x3b607686b50e8a 0x191a123c42710b1 0x99612f82651ba2))) (q (q (w 0x10aa1e6c6af0f31 0x203a213c9ef0d5e 0x41430642bb8576 0xecc16a8499093a) (w 0x10ae005800915a6 0x116603a84590b99 0x177e31086230061 0x3472306c24f1425)) (q (w 0x20a422c46b58a3a 0x162e2c587ee8de3 0x93c3fb8a2d10a5 0x124062473b901e) (w 0x8ac0f28319066a 0x116c659862d1a9a 0x99c1ae81f50d52 0x261c0888e328457))))))) (q (q (q (q (q (q (w 0xf7c3d941118d56 0xb5c548866d0146 0x1f8627780ca866b 0x1bfa19ac0850669) (w 0xcd44118143074a 0x14403480bf021e 0x123c3fb87e11bda 0x474407806f0916)) (q (w 0x13bc42980ed10aa 0xfe209fc355027e 0x18bc0d6802b12b2 0xf0459241ad88aa) (w 0x29944a88460866b 0x13c79c41ad835a 0xa6c1aac13f009a 0x2afc102868b0cca))) (q (q (w 0x10940d685790bce 0x3b409f8059009a 0x31440cc86608537 0x1bdc19c83fd00e2) (w 0x1642bc868f06aa 0xa6c3438665027e 0xd56628866080e3 0xa6c347804f153a)) (q (w 0x6b41fe800d0a7a 0x13409f805900e2 0x3cac701407181da 0x4fc02c804d009e) (w 0x253400641ad80e2 0x1340278f2b035a 0x6b6038813f00b2 0x2afc34780d7099d)))) (q (q (q (w 0x1c60768071035a 0x26c41385030f91 0xa020d6c87310f2 0x1242504281884a) (w 0x103422984510996 0x13c03880090502 0x13fa140c04d027e 0xa6e09f8059124e)) (q (w 0xa6a1d2c2d50e5d 0x1c414084cf0092 0x13fc2bb80988093 0x12458b813f00b2) (w 0x1640248c6500e2 0x387c79c4049827e 0x164026804f060e 0x4fc0ce4071827e))) (q (q (w 0x212a0cec04900e2 0x173c42d42818cde 0xa6e20187771276 0xa0457781ad1075) (w 0x1c40ce8c0d0536 0x4fc027804901da 0x1564604419d809a 0x68c336801900e6)) (q (w 0x13c3d280851156 0x1c416b8059009a 0x1260ce813f0092 0x13409f804f1969) (w 0x13c3d28f38833b 0x6b609f8059009a 0x117207bc01901ed 0x18e46e884990982))))) (q (q (q (q (w 0x1c43308b1718a2 0x4fc02c819d1646 0x12446b81ad066e 0x197c240895880e3) (w 0x1640d6833700e2 0x67402488d7027e 0x992024c13f19ea 0x4fe32f807184c6)) (q (w 0x5ea0cecc6500b1 0x5ee28b8009005a 0x18d428184a70bdd 0x1f143cf83b108ca) (w 0x216c42c8b850b02 0x16402686b910aa 0x55a0d6c0491c86 0x5c46581b703f6))) (q (q (w 0x15e416a8ad30c56 0x208c165880e802f 0x21642c087c30e72 0x100c405804902b6) (w 0x13c02c819d002e 0x145c6dd404f809a 0x13c27f88b91b42 0x2612027c1ad00b2)) (q (w 0x1e9402c41578ee2 0x1e94160404f809e 0x6740ba8da0833b 0x25640bd8030835b) (w 0xfa423386b882f7 0x6861dc856d0342 0x6b40d0817b02ad 0x15e4333804d033a)))) (q (q (q (w 0x1dc40d0c72f0092 0x184c0bd419d833a 0x6840ce86b90c2a 0x15e4024804d0cce) (w 0x67615d882282f7 0x23da0d0cdbb0ad9 0x6b614b863508ca 0x1e0c51385c70f3a)) (q (w 0x12641d58993135e 0x11ec25885050876 0x1344508e791126 0x6de02488991116) (w 0x171c3cf84390359 0x1f3c3e687d1144e 0x39e444986ef0dc2 0x12c40db88991116))) (q (q (w 0x12402688a108f6 0x6b60248e431546 0x6de024804d1671 0x221c5738adb13f9) (w 0x69c3c68ba313ea 0xe9c43541fb9c86 0x7ec44a889b111a 0x1ef4513879f1276)) (q (w 0x134c33a87c30f8a 0x12472181ad0916 0x6dc2c1805b009a 0x5ec02780490bc6) (w 0x6b63dc8bb6809f 0x123c6f683a11145 0x16220dbcd590916 0x11dc60041fb809e)))))) (q (q (q (q (q (w 0x1afc00e81df0a16 0x1d3c3ab871d0dce 0x98e0378b3883bf 0x275a04cc09902ad) (w 0xefa132cdd1092e 0x13d4654862902fa 0x1d6a140c2d104be 0xab4488826904d6)) (q (w 0x22ac1e18bb3020e 0x996314826484d3 0x41c134865f0559 0x2ecc45583c304ca) (w 0x15ac4c2426585ae 0xf12134c5770776 0x2562135c9590ab2 0x249c0ab807f80fe))) (q (q (w 0x24b440142978aee 0x93c0a189fe8537 0x322c034810e855b 0x28e15780a30142) (w 0x2f42087c3391641 0x1a1a15dc68b09f2 0xaec19988d5155e 0x28c1ec866c8597)) (q (w 0x21416b82671156 0xce651588dc8147 0x62613081891731 0x3bc0b084430dc9) (w 0x1cdc3c187cd0326 0x2ee20b0c1630e2a 0xe9e127852b0572 0x106c3e58c450b5d)))) (q (q (q (w 0xee60358eb28763 0x1a321dfc0190c91 0x3e403943c58d5e 0x21416b8019079e) (w 0xac40978c2680e7 0x2c5c5d743cf8cbe 0x1fdc15f882287f3 0x27d442543fd8fba)) (q (w 0x10965b78498881b 0x10ee427846f1099 0x312047c007011d 0x240624007800e) (w 0xce019800c8013 0x32022c0450019 0x11c006404b8096 0x186030800c808f))) (q (q (w 0x3205dc0bb0019 0x19400640b5816a 0x19612f86ce801b 0xfc2062c2670fe1) (w 0x7ec00843f18a66 0x7ee62887d88023 0x1ff2221c1010b85 0x14ac21c446188f6)) (q (w 0xdf6026837c8873 0x1ca115c04d0455 0x1abc354407384ca 0x13d60828dbc8903) (w 0x140e29d853d07b5 0x23421b2c2d306c9 0x543a545338832 0xab22e1c96b0ad7))))) (q (q (q (q (w 0x1ee402c42ad8a56 0x18be3578bec8c53 0x183c64f819d0115 0xb5437d408b81da) (w 0xaec2688c568c73 0x134673e85ca8577 0x14e40abc57702ad 0x1b3e1c0848a8cdf)) (q (w 0x18ac330853b0019 0xc1c1df462b84be 0x19da372c7a50dc3 0x25543a0896504ea) (w 0x3ba13ac52b12f2 0x307a377c2bd049e 0xe8a300c99d0c02 0x53414746f7885a))) (q (q (w 0x3c4c07e80088e3b 0x1cbc07e80068e5f 0xf041e186d081fb 0x20c03f84c68da3) (w 0x39f203fc49d0932 0x249c0468dbb066a 0x1cbe2b983bb141e 0x39f4155853b0add)) (q (w 0x11343ff42ab9422 0x3942088c6b30222 0x137c582474f9cda 0x50c1d3816089bf) (w 0xe9c39b4757849e 0x1d6e30782c08e6f 0x2a9a3b8c0a3106d 0x1ad63598e150d6a)))) (q (q (q (w 0x9e42e580890931 0x2e62044c48f0916 0x86c2a84279859e 0x10b463e421b8aaa) (w 0xf861d983e08f1b 0x2e22112c2d90449 0x34523eccb6f1a42 0x6c3b847e18146)) (q (w 0x6405287e110b6 0x19b41a686b30afe 0x29641182d71716 0x151c33a838d13c1) (w 0x2b7c3b8c97912aa 0x2b7c4bc892c8fc3 0x1fc629d8e7c8fd3 0xbda3fec5391521))) (q (q (w 0x14e477742f78b12 0x31041d184909007 0xf041aa4825961e 0x304c44948278ab2) (w 0x334442448399132 0x23b446e483b995a 0x1aa41af8b6e907b 0x95c41846a78d4e)) (q (w 0x17400080d49063 0x79c10888cc81ab 0x203a108c6350c76 0x18d64298855121a) (w 0x239231dc7e30425 0x114c018483f817e 0x20fc34d84cb099e 0xf040c7845c907f)))))))) (q (q (q (q (q (q (w 0x198462880710812 0xe5459d418f8a72 0x240c22985b6872b 0xf3c0ea899b1396) (w 0x99c0428bab184e 0xc472a8a82879f 0x39b406284cf178a 0x2ca45488c071d52)) (q (w 0x18ac798484384ce 0x1340248e628c57 0x50c0d68bf8908b 0x2284269884513f6) (w 0x14b402788090092 0x22342bb886b112a 0x6b6026889b0a6e 0x178c02d848b1089))) (q (q (w 0x14dc44685770092 0x6b60d6804d1136 0x214c2bb85ed10a1 0x17b4429453790aa) (w 0x1f72404c85510a2 0x21343248845895a 0x217e00c884b0946 0x217a3eac4ad0fa9)) (q (w 0x219e40485370af2 0x21a642c88d9101d 0x213c436c4d910b1 0x21a63fb886910f3) (w 0x20242bc885510ce 0x20b413d486790a6 0x210429486591522 0x12440a1805113f6)))) (q (q (q (w 0x225440087b9102e 0x19d43e185ff009a 0x205e44784a310e2 0x13440b84ad0bdd) (w 0x122c51245ef911e 0x16c72185ef09a6 0x15e429b88630bc6 0x2fa443388091126)) (q (w 0x2dba0d6c867035a 0x17ac54986af0eba 0x116229bc85b035a 0x9ea2f1c6af0092) (w 0x1bfc429427b97ca 0x1df43aec7f70bdf 0x144407827b0e62 0xb8413580870922))) (q (q (w 0x178c27b866b056e 0x20ac405807510aa 0x1a9c28e85790a6e 0x216c2408a930d5e) (w 0x13fa03ac1ad0bd6 0x209c4d98577032a 0x216c357853700ea 0x3bba03ac809035a)) (q (w 0x2fac03a40878ab2 0x14ec29e800c80eb 0x9ae03a866c835b 0x21a213dc7351171) (w 0xb744298855009a 0x14de5f5885b05be 0x2fac29b86c110b5 0x109c2b5453780ea))))) (q (q (q (q (w 0x2fac4048537166a 0x2cca2b5c0750d82 0x2fac3f786b9170a 0x178e2b585371012) (w 0x43424786f70921 0x202403a85eb066a 0x5c442f82e08def 0x14dc15286f707b6)) (q (w 0x17ac19a8569021a 0xb82086c80900ea 0x19845c7817518a2 0x43424d851f16de) (w 0x17ac19a85670ad2 0x1d42f185371012 0x543a583a2821b 0x123c2488175085a))) (q (q (w 0x158c24c884916de 0x1e3424841718a7a 0x18d442c42a5891e 0x126c3518213106e) (w 0x14402283db001a 0x5c42b683bb054a 0x199c086865f0a7a 0x202403a85eb066a)) (q (w 0x15ac2f18537056e 0x20242e1885e80eb 0x2152086c2db0a6e 0x134086885310d2) (w 0x13fa086c56b0bc6 0x20242f5810d04f6 0x1d62f180750a6e 0x126c356810313bd)))) (q (q (q (w 0x9aa086c5670786 0x340cc407580ea 0x5c632f853d0a76 0x2e12135c00d0515) (w 0xe9c3c1427b8d72 0x14de4cd8310874f 0x16c42da84550815 0x15ae07f80068ac7)) (q (w 0x20922f1c061091d 0x18d624c849d020a 0xf8a28cc5190f85 0x14646bf46f78852) (w 0x84c0628a588a33 0x12441f587e308ce 0xf5404e473184ce 0x21445ca8830813b))) (q (q (w 0x21f21eac7f71046 0x34c43d477d8a12 0x34e3be85090c3e 0x322424380371229) (w 0x10541c883f6806f 0x3a4459874d006e 0x1a5434c83310bee 0x1ef449d87c30ed6)) (q (w 0xde25c85c90cea 0x162a20ac64118f5 0x169c41f4487894e 0x158a2c5ce6d099e) (w 0x12422b1c00b0a82 0x102472845a780c2 0x2ce07280e10166 0x17de30286791141)))))) (q (q (q (q (q (w 0xe8a03ec07d0d0d 0x47e2478491023e 0x96e298825b0f45 0x3401283b30ded) (w 0x122c2488b19002a 0x4140474605914e 0x216a30fc8b9124e 0x2ca40064641809a)) (q (w 0x53c12f828d0def 0xe7465684908ed7 0xcf43af89368efb 0x134c526475f9ab2) (w 0x123c15b8af08f1b 0xbac12347a38cda 0x91e4aa867104e6 0x784404c0270161))) (q (q (w 0xd2c5c18da90082 0xd3c0df8da8902f 0x301c01980b1004e 0x132c28288171046) (w 0x1c8c37e8b5b014e 0x4f42a286e30d96 0x2c1c499870704a2 0x61c1e4858f083a)) (q (w 0x16e4190867909a6 0x9445c689551992 0x19e4269824712fa 0x25546648de90642) (w 0x25541908933109e 0x23740b186688067 0x6fe238887c814f 0x17da1a7c0330c81)))) (q (q (q (w 0xcc4aa83210ce2 0x1c6c2454033869e 0x1aa41a28da90372 0x11c63598d890c16) (w 0x134c23885c9037d 0x1c1c12383210cf2 0x25546648de9069e 0x7846d440338066)) (q (w 0x269c4048034837f 0x1d0405880e91b52 0x1c1c128847f00aa 0x1d2419086791992) (w 0x3545ad84dd12aa 0x1b8c37e86f50e46 0x9441e4818d0d96 0x344664841d0e0e))) (q (q (w 0x9f44aa83210cf2 0x37a42c7897d0642 0xd612889551992 0xd4029852f1c7d) (w 0x344664841d0e82 0xc8413e89550cf2 0x1b2a01ac97d04a2 0x332420e86f50792)) (q (w 0x14e4aa83210cf2 0xe4029809300b9 0x34454b803508fe 0xc8413e89550cf2) (w 0x394201ac97d04a2 0x3a40df40399cfa 0x2d6c02080b1004e 0x1bf4383825113d2))))) (q (q (q (q (w 0x107437187230d96 0x33240f783210cf2 0x12cc013c03512aa 0x1c1c6d489a7022e) (w 0x25541908679006a 0x14e4aa854c8083 0x9c0008117116d 0x151437e87410082)) (q (w 0x19e40f7841d0d96 0xc8412889331992 0x14c01a870712aa 0xd62048c68804f) (w 0x1ee424887eb0b21 0xb7c0358b9918ee 0x2a428584ba8083 0x1c943b086e707ee))) (q (q (w 0x14e0f382110472 0x57c4c78445075d 0x34247405588c6 0x126427a849c80bb) (w 0x24e29c83c10ade 0x912054c39d0921 0x16c4326826f043e 0x3466f48a4c8163)) (q (w 0x36a06ac12319a5 0x36e5d98a4901f6 0x14e430d8b6f0219 0xfda06fc57901be) (w 0x14dc3d340fb8eca 0x1552086c02b005a 0xeec03f411797e6 0x2ef457d415f8af6)))) (q (q (q (w 0x6fe6dd89ce831b 0x2a6628806b0151 0x24ec3828a15006d 0x172438b86750f7a) (w 0x1be201bc4dd08de 0x1d0456282fb03c6 0xa401e803b0e46 0xd44077844700f6)) (q (w 0x22ec59b834b172e 0x1272014c70704ae 0x165c1dd876318b6 0xf607e849c8077) (w 0x3462077cc510511 0x1b7a0f0c53b0a7a 0x12fc25d89cd09b6 0x1ba4059802483c7))) (w 0x2fc18989370802 0x167 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,224854557343762),(3,981874339568910491),(4,981891931754954907),(6,959373385405841557),(8,8855491125801930940616),(11,9187518980838674210968),(13,92367500042293),(14,224855228514332),(19,229256563482677),(20,8458710684609197356187678014717976),(25,1878137942200246325),(26,1058466322579939507),(27,4686036006804363370581),(28,7158160957198522597524),(29,72846340961473636064362649),(30,119860056260763),(32,76171514073636583742185625),(33,524942193923226597285644402839),(34,106663500800149),(35,106664641708181),(36,139104932937947),(37,106664641708183),(38,2089179),(39,1121528264315855017),(41,2256092354415704541802486498930710489556335517893422022693),(42,108210888596555718231138339),(43,93091900048575593386844185),(44,136904634491092),(45,129758010237125),(46,990909029030469794),(47,873797844385079445),(48,959373384130699413),(49,1148548761762652311),(50,104465887043737),(55,139104932765865),(56,8560329705972116644008),(57,9187433421791804326041),(58,136905305702511),(61,51509836377268881955445993092006739986),(62,1153060608600146107),(63,127558852591769),(64,855784546662342809),(67,1049465720126587067),(68,8486493182935826874520),(69,616566985203901903305400377469),(71,819744752983539863),(73,129208120008870),(74,72846562137745039782396073),(76,9187523510828728393896),(77,1080980472223924305),(78,60755865127073550221623444),(79,8781690621113876734121),(81,9187437918244606115993),(82,1121528812661841974),(83,272377941065462161465307185193),(84,959377233696678041),(85,27505866598602031528951835),(88,633898146676459639962121027752),(89,581898014642986510821465776278),(90,873801142919995547),(91,1148518522038804630),(93,873801142920011931),(94,9408924972109151125670),(96,136903896236219),(97,9408961000904961990831),(98,1058448729051619482),(100,76472601789873624123146395),(101,8634067138824910569624),(102,139651399532665),(103,6247190154822971281194417232568344),(104,1053911040402358328),(105,76776087785532471244742751),(106,824258248685412505),(109,1121513417485787272),(110,596759038729728511356006080688),(111,1148554809949610153),(115,8670969634170376511647),(117,1153061708514123951),(118,16980582641),(119,873801694152401060),(121,126940679326662691903455254),(123,7379526384184703787156),(124,1121496924677152904),(125,15053020588593549762626),(126,119857237680279),(132,14295400541),(134,9371792768990681841823),(135,76471347307690522244784276),(136,77078208564479684828078267),(138,195720317820963),(139,255045269358165297182395383830),(142,139104932552885),(143,8670929093527728529556),(144,126034132481866612198375459),(147,628931273101677823104461815962),(150,14899830979),(154,71032730672951778725888163),(156,15237474504785585840163),(159,1044962119291134120),(160,1245269),(168,4300331404681091761832755601326164),(171,136904701657289),(175,127007083274393),(176,69122431924164989859205128439862730788),(179,1612350795918270511),(183,128657760411802),(184,8523418196279563821224),(185,1053937981793280162),(188,631420149132809441467375648930),(189,1121524965579645097),(195,1062978719441445059),(196,7859218301742057169049),(198,1040448074437304441),(199,75264303281177234289107112),(200,1121528813870030973),(202,9335011877982114857112),(204,69823841733316148160954516),(206,100067638968377),(208,8892375605648435757214),(209,9372067488018531262617),(210,1612347497383387183),(211,1080992568865448047),(213,15906611389),(214,1040456322788008085),(218,8781713157803979792557),(219,1053962723623772332),(223,72846340961487381234901150),(226,5152311451789907329214400867582106),(228,846779545894019226),(232,92369178271801),(235,71335294344902343740719266),(239,471004797551800011191103465346832666026018),(240,127008828022935),(241,856682920299893829687501406234),(242,1148521271623344298),(244,1067474072261460123),(245,1657386792661942317),(248,107605761603952953134563373),(249,819750801170038951),(250,1153061707239088311),(253,7158165462447820128407),(256,103915929796773),(261,1085496718316355754),(262,1914091971288031279),(263,115463336817676664395079716),(265,76169337240741745947525269),(267,139650057699387),(268,8670969634171584471212),(269,1612345298024710191),(272,1053964373293850778),(274,7859128219852025831560),(277,633902378470248627224138178743),(279,9408686257138100986029),(283,139651869827254),(287,16040837327),(289,2878016373708952977426),(291,1878117601235132469),(293,8744752085973725454484),(301,227054654545955),(305,9372067517708633809065),(306,136904701304985),(308,5050891987919140752585289871319090),(309,64382458077957500022702242),(312,70730351788226114873680031),(314,126035128889809657284673589),(316,7859159752747676745881),(317,9372081033455855263945),(319,1486240109874995269),(320,75264155621640306827894936),(331,136904701452441),(333,107603253139530841525674037),(334,9408915964908688261279),(335,981901280421765192),(338,124808865579156),(339,1053963273782337690),(341,8781690619464139595927),(342,3984960635766550470697),(349,1153060608600088757),(352,1638552),(353,100065759666233),(354,623994322212008072021699067996),(357,1153060608600088763),(369,131954818097264),(370,1630372891680661578),(375,208922913775708),(377,15385413319322950934635),(379,633900564601858804672802234536),(382,8781713157804248031390),(384,128657088520298),(385,71335294344902343942168755),(387,1121523314298626201),(398,4612194985665668800585),(399,13020618931),(405,8892402629447102455981),(407,112162871140533),(408,210015244501039),(410,130857454854339),(412,115758447536633894559694889),(414,67405768890801585246396594),(415,119860593516741),(422,136905372541112),(424,115463853326510728799469615),(425,959376684007751828),(426,15168192693),(427,8523413686633763471555),(434,110513200898201),(436,9334971342286396809370),(437,1564831),(441,9372081028507381694548),(442,1459212463790161989),(445,11476992165),(446,9408897935667778568371),(452,990912328840577210),(458,1603340848153141321),(461,131956831412349),(466,136904701305001),(467,13245721568272628228137),(468,130306356609221),(470,4685936919366223913033),(472,623994324130717185556929380549),(474,140754602934423),(476,959367338091905177),(479,9187437925391297478809),(482,77078356174462170967900328),(484,208915598319661),(485,1035947775290556499),(486,1148557009912389819),(487,581901339115189962309044076697),(489,106663500783767),(490,594280738806981890519949860920),(492,128106460676233),(493,106663500767381),(496,1044952225498603715),(498,8560311681679344820360),(499,1080991467408244872),(504,13355929156956256428111),(506,1135028616763637949),(508,1058470169394167970),(510,100066833662009),(513,139650460467263),(518,1657434621619322988),(521,1135028616763580605),(522,72542412185398129994743900),(523,7343049350197241128486661276581930),(524,229256563843149),(525,13624737989),(527,92365889396775),(530,17114382510),(531,1139547608412659838),(533,1121506821221458072),(535,15906545869),(537,11363739314099469885459),(538,9298154428528326058132),(539,15348263060567642005554),(540,13578415989046484197455),(541,14631469139),(544,68623971425746554798507030023783464990),(545,9408920470160737034395),(548,14027415752),(549,1044948926493917320),(551,17114456265),(556,633901773527696443598037270708),(558,909835989534924979),(559,9187559539075186098344),(560,1153058409978986581),(561,1612349146650714147),(564,138554573168797),(569,9408911456362869244086),(572,1121528810648576085),(574,752757008528485589079187308552),(576,1148557009912447166),(577,1135028616763637933),(578,1711436585461260333),(579,9372081028507381203029),(582,990909029768831124),(596,126458065911910),(610,636377653938214012534503391385),(611,8560329705974935371934),(614,571996610686721521227194974366),(616,8486403102146783797410),(623,1711436583984865309),(624,77682892754121400601878678),(626,8634112146777865699383),(629,138553096568925),(633,900812289283104805),(637,1121517817478733993),(638,213312839983132),(639,14228717720),(641,127008827957397),(650,129208119943349),(652,563012082741239844),(653,126457260556438),(657,8154289642427397644424),(658,6368941558291520307449680810426386),(659,8486461650591341248664),(663,26106159122),(665,69293758047160790948467864244087668764),(666,1878057675569782834),(667,7600905337914900496554),(678,208915598368797),(685,9335047913926093742274),(686,131407277777118),(687,1638521),(689,8707921668563799457955),(690,140203236507831),(693,981889733067243675),(704,208922914488445),(706,1035937878679740567),(709,626468692387858565978746405026),(714,1878059875398467634),(721,15772115107),(723,959374485789884569),(724,9298280526566965584008),(737,9187559539625008996504),(738,752757008528485587979675664392),(739,3416427),(741,126457260581014),(742,77380587570806937269780660),(743,1720444884228071486),(749,14094708658021530533943),(751,140203773485214),(752,1153060609002479789),(753,990909029030314137),(754,1071985916682657955),(756,1135023666544484406),(759,1603410117788082217),(767,3449141),(768,14094924830806597451855),(769,195728774242340),(770,64382716368401679103885474),(774,1896072073475186741),(775,136905372278937),(783,1040442027056324760),(788,1121522765750771865),(789,9187518997331550052520),(791,1148557009911881881),(794,7859231819688704393368),(796,1144052860528812201),(797,76169337240741745947508885),(798,9445881516147971907742),(799,14698463391),(801,140204444623080),(802,139654890127590),(803,70126220951332925597876386),(804,1121513417351569544),(810,9372081028507381432372),(811,1148550411634622665),(814,231453774987314),(823,136904970133705),(830,1044962122311393478),(834,77380144857964063674138800),(838,9445854494003337691304),(841,4169446090902021226537),(845,846779546229661850),(846,38387453497865138430525490),(848,140203236516023),(850,8560329705974935437463),(851,140754603065531),(858,140204444623035),(863,213859441066002),(864,140204713124072),(865,216058464321554),(866,4686036005155095937084),(867,218257487577106),(868,222655534088210),(870,224855362748446),(871,120960574906563),(872,8892375605648502759575),(873,3481897),(874,3547433),(875,14295867540),(876,25502392397),(877,213310356422684),(878,3481963),(879,217708402933788),(880,9187518997331415728281),(881,222656205258780),(882,1121523315103932569),(883,213860246470686),(884,1058450378587398298),(885,217708537167902),(886,130869835760325128897200163),(887,115463853326546462927396895),(888,5192928284428276682152650250576052),(889,3252501),(891,8670929080881868193941),(893,1144052860528820393),(895,1603343596931948585),(896,98966247743540),(897,1053952271551668296),(898,3383643),(899,3416379),(900,3416411),(901,999899734268461207),(903,128653061988458),(904,3252519),(908,1121500773102297238),(909,1071985917353828522),(910,6936791021115491508372),(911,3219755),(912,136904768299161),(917,810733705035440277),(918,12765570287955625025562),(919,132506654941367),(920,2810221966267348723145442639536528797256056968),(921,3547445),(922,9408911461311745433769),(923,11474834137196511273001),(924,3449143),(925,70728802031989208876990519),(926,3547447),(927,136904768413877),(928,229254751731762),(929,92367097372727),(930,140754199961781),(931,9372081028500267327595),(933,1121528264114380936),(934,3219787),(935,66195846802872544347209876),(936,1085496718383702182),(937,3252549),(938,3318085),(939,4320467716201507517611209220522025),(940,3187015),(941,136905372532905),(942,1603410121479561269),(943,547235693911930744598749921432),(945,8892375605648234561704),(947,1144024262890971208),(948,16644735128),(949,581896200553249285580478816418),(950,1121513418693992601),(951,136904701452472),(952,1878118150991347810),(953,4612172458870298001482),(954,1058449279075770522),(956,76168968220261088685293666),(957,3449189),(958,7859218306139835039896),(960,1121522765885300893),(962,1720444884228038750),(963,13577366650333239763017),(965,3383659),(966,995364245246672952),(967,140203773485279),(968,8080547705979137286298),(969,3187055),(970,6789217068525479542932),(971,71938096822548198619160739),(972,140754603008187),(975,3481969),(976,126457260212326),(977,762646328392345419225254764594),(978,136904701190297),(980,130306423758996),(981,11363757331797856657449),(984,563016481458847800),(985,1049463522445557957),(988,1121516718034165913),(989,1486237360290619461),(991,208922041360497),(992,4612194957624632320041),(995,76472675576851569235566740),(996,38387564232380472663433271),(997,76171182144862936817508547),(1001,1612350796187099174),(1002,92369177878568),(1003,109963243618356),(1004,140201222848665),(1005,139651869827258),(1007,1148549312391143611),(1008,64379985930483060009918562),(1009,98966449619093),(1012,4686036003506432155689),(1013,117110673219737),(1016,1040456320774586519),(1017,121510330736788),(1018,628946084214071732561583390922),(1022,129208119943351),(1023,9445881516151394648251),(1025,129208120000699),(1029,102266796671027),(1030,67405768890801585246396599),(1032,71939757254718455763452074),(1033,846779546430947482),(1037,110514006319257),(1038,1144052860528959672),(1039,8892371076209278599337),(1040,108205871442513919176663110),(1043,128108608413877),(1044,140754603040951),(1045,140754603065503),(1050,13355938164705535516714),(1052,109417084915129651878133802),(1053,891811692736086165),(1054,108504892618946119511457833),(1055,8117553784117240676506),(1057,1058466873409495223),(1058,1245257),(1060,108864671596693),(1078,16912195675),(1082,1058453127299514548),(1084,16913219677),(1087,5192893617573557370555400063418538),(1107,117111143178393),(1109,13289054361),(1110,1071986469458452675),(1112,8781690634857973596329),(1113,215509513912350),(1114,2877989338365145890834),(1116,15503966409),(1117,1720444884026351671),(1118,1121499123834806441),(1120,139104127639708),(1121,3383607),(1122,120960977551519),(1123,1071985919434211494),(1124,1062978719374139562),(1127,216059135492124),(1129,3121521),(1130,1139541013624758459),(1133,15772475570),(1134,93695551328666912121307177),(1135,1144036913717919918),(1139,8154316667325106069658),(1141,3481959),(1143,544968543952085028),(1145,1148557009375445199),(1146,140201558532283),(1147,3320792278522405650501),(1150,9371999958214516793416),(1152,1148554810352320734),(1153,16040845503),(1157,1630365194897940522),(1163,702645664576864392),(1165,76170997623371307947630762),(1167,17114652855),(1168,3383655),(1169,1044962122311262374),(1170,1148554810351870127),(1171,15503794326),(1172,1121496924677259414),(1173,38387453335714659312222246),(1174,1603350194001715241),(1175,195719982514212),(1176,1148554810352263390),(1177,208915598630972),(1179,855786745484386458),(1181,3383679),(1182,918837140468826260),(1183,32644797429120939409686569),(1184,136904768397481),(1185,4464364296557258113044),(1187,9187527997933734797461),(1188,15975132598552018321428),(1191,210015244476478),(1194,3416445),(1195,1153061708514517182),(1197,1148554810352263352),(1198,129207314800794),(1199,1720507014755377246),(1201,1135039063399309484),(1204,210015244378174),(1205,136902688022697),(1206,25569468472),(1207,25703686200),(1208,3449209),(1209,120960574922953),(1211,139104396091548),(1212,3416421),(1213,572023680512278584),(1214,3416373),(1217,113262516822174),(1220,140754603008207),(1221,1148521271623344282),(1223,196819494158374),(1224,196819964190790),(1226,100065961246871),(1227,210563053944868),(1229,113262516986039),(1231,14020606462196490149980),(1234,71939794188723605458084010),(1236,140203236384958),(1237,2877975834164675854366),(1239,495455339551440964),(1240,136904768397465),(1241,140754199945369),(1243,1148554810352296158),(1246,4686036005156035461182),(1247,17181909049),(1248,113261980008599),(1249,1071985919501590729),(1250,27918278712),(1251,1085495069049110735),(1252,7748648061243099940566988172492855),(1253,122059683864726),(1254,218259165700130),(1258,9445872496305608679618),(1260,819753549076562071),(1261,1139543212782493909),(1262,1153060609002741948),(1265,208915598762076),(1266,195720653922372),(1267,828761849185206333),(1270,8855482102657811251336),(1272,1612358492768493606),(1273,1657386792527667248),(1274,1657386792662171721),(1275,1121499673590669476),(1276,1080992566852042837),(1281,1053968769662468258),(1282,77682376290324982141395107),(1283,1148557009375559868),(1286,9297996781647626756220),(1288,1071983718196240547),(1290,1720444884228071518),(1291,11946778787),(1293,15704399981),(1295,9187518984687434784937),(1296,1612349146650828835),(1299,3449191),(1303,13208364209366475661353),(1305,1058453127232397461),(1306,71335294344902343807885467),(1307,72241988714110318246510746),(1308,1080992565509857332),(1310,990912328102273181),(1311,9150544428997608276117),(1313,15906545853),(1315,11363464596172608782377),(1317,563016480049299512),(1318,563016481123303480),(1320,209465488818270),(1321,138552223965364),(1326,3121511),(1327,1144046262788341919),(1328,136351656124469),(1329,1062978719843958959),(1332,14295793685),(1334,616566683747421940270312759481),(1335,9445818463006825767088),(1336,8781695141208057520291),(1337,4685981961960171487302),(1341,1818695),(1342,7527113854721228750996),(1344,837767947586076827),(1347,196828621234246),(1350,9187523483888545759384),(1352,15168135351),(1353,1148557009912447198),(1354,70729171052474814881349786),(1358,112712626946228),(1360,128656686538949),(1361,15705358435),(1362,1017920730653180084),(1365,959373384130732181),(1367,139103053717676),(1368,1638485),(1370,4685968447310783823923),(1372,140204444623079),(1373,1035932929870848162),(1374,1058450378654703779),(1375,131957302050973),(1376,1245305),(1377,1720475121737383995),(1380,107606351922296704683540516),(1381,196819964190758),(1382,8670987641972017627331),(1385,136902688047273),(1387,563016481458839608),(1388,122059281047731),(1390,1058470720022175893),(1391,228706942279783),(1392,1139515171880214698),(1394,1058463023441027221),(1395,1720444883825385566),(1396,1720444883825385563),(1397,208915598770267),(1398,855787295844130979),(1399,1053958868621434964),(1402,1711436585461702747),(1403,1153058409308160169),(1405,14228717689),(1407,210015244214303),(1408,11437481256048577101871),(1411,208915598319645),(1412,139101912670389),(1413,9335110951675620638893),(1414,132507057873052),(1415,819742003801809045),(1420,14295793821),(1421,1135026967160651972),(1425,103366442524835),(1427,7859249834636969795720),(1428,15772180658),(1431,15772065955),(1436,1144052860529279208),(1442,13355951675504417628234),(1444,1720477324451766366),(1447,579424250922595948957863018691),(1450,8892402629447102578844),(1451,8892402629444485013660),(1452,1630365194897940554),(1454,89464975092337560468619289),(1456,109962438058024),(1457,9297996782744386895935),(1461,1044957722989633672),(1463,17114587310),(1465,8781713157803979694253),(1468,98967321780281),(1469,229255087276082),(1470,126458065084500),(1471,4058747612061388652585),(1473,4685914399168258334775),(1474,140754200355017),(1475,208915598368813),(1476,122059616534681),(1477,140754199961753),(1481,1144036915529965726),(1484,7859159753297432559769),(1485,990909029500248243),(1488,1720507014486941790),(1489,111230030895653536008077418),(1490,27506124907062259125338139),(1493,855785096552530073),(1494,9371990951566763573449),(1497,14899667097),(1498,140204713124024),(1501,1004406083547381919),(1502,127007083389081),(1503,206720266993785),(1504,109961364021272),(1505,14630772831),(1506,120960977592474),(1507,77380144857966262831407275),(1508,1736825),(1509,4827755765672994872631162500858019),(1511,128657827389637),(1513,209464213692484),(1515,1603340845535633449),(1517,202317723713613),(1520,4612172461069388365874),(1526,140754199847065),(1527,1062978720179380399),(1528,210015244656719),(1531,1085498367583994057),(1534,1139539913106489500),(1536,12765570287405265018909),(1539,15772082339),(1541,120960574726301),(1543,8191345281055881330840),(1544,128106796474565),(1547,8707723493685574607012),(1549,1144045709810909342),(1553,1711436583985127484),(1554,631421964218832994419017760942),(1555,69520023853916902279889046),(1558,100066833408057),(1559,1148557009375445182),(1560,122059281064098),(1561,1148518522240155807),(1562,140754603040999),(1564,999899183438823573),(1565,75262569062031781549850772),(1568,878301993499820183),(1570,130305551278274),(1571,995399983804268701),(1573,8043739782374401204373),(1574,544997684500004920),(1576,13020602547),(1579,1153060608600146101),(1582,1085498367583789209),(1588,13020651699),(1589,8744675526429528965284),(1593,12148170806),(1595,120960574726297),(1596,130307363242181),(1597,208923316428892),(1598,124808261599429),(1603,1144034165945254038),(1604,563012082405703748),(1607,9408681751889541669027),(1608,138552223965370),(1609,1035952722691031239),(1610,569516497928940579173858312344),(1612,136904768413849),(1614,15168135349),(1615,136905372377257),(1616,1153060609002922204),(1617,126457461932231),(1619,1121528813870047413),(1620,1121500773102297254),(1621,4686036005154961473596),(1622,878300893853974677),(1623,132506923622601),(1624,1720571878760570927),(1625,1080995317913796767),(1627,120960574890179),(1628,64079857656643871671869592),(1629,855785096552456355),(1630,7859159751647963676825),(1631,8781713157805590405283),(1633,120410818715801),(1634,819753550150434983),(1637,7859128224800700661913),(1638,210015244574799),(1640,810737553594581141),(1641,100617462005913),(1642,1148520721666203814),(1644,1153061708111470767),(1645,140754603040975),(1646,616563659809352239834249511062),(1650,14899470489),(1654,126457259802709),(1656,126454038577237),(1657,195720318345284),(1658,1736856),(1664,837761893560393765),(1665,113811936993429),(1668,8523355142587386716296),(1671,97318457401512),(1673,614073272288864169763793993876),(1674,1144016572014460980),(1675,1071985918628880557),(1676,106663500832919),(1677,999919528095088794),(1679,8634112153374935605300),(1680,14899863753),(1683,1148544913472209071),(1685,8634080632029593223327),(1687,119860459299015),(1690,71939794188730202729169068),(1691,986405430141468826),(1696,9335124487216131555484),(1698,130857387475107),(1699,1135028614817333420),(1700,1135028614817333413),(1701,9187537021075908370600),(1705,1139527815861182617),(1706,103915929772194),(1708,121510733455532),(1709,9335137999664885350570),(1712,1058470717337813140),(1715,132507192090782),(1717,14967070894),(1718,9335110958272690364570),(1720,614082641722238621718240624804),(1721,1148557009375371451),(1722,139101912670395),(1725,563016479982190648),(1726,7674750867053080805528),(1727,208915598811227),(1731,1153060608667197621),(1732,140204444623049),(1733,136902688039081),(1734,136901614297225),(1736,846777347407716521),(1737,8523224525002509721750),(1739,72846488553457668425375913),(1740,1148548761762881719),(1742,1148557009375371445),(1745,229256563884123),(1749,855784546662473897),(1752,1040432131384615062),(1753,1040435979809628329),(1756,77380144857964063808143528),(1757,132507192058014),(1760,9445818463005819003055),(1763,127008828367031),(1764,1071983720075387046),(1767,140203236335790),(1774,140201558532279),(1775,7010587004609718722710),(1776,124809335447747),(1777,860287595661549730),(1778,6936804533563641110676),(1779,14094370921041806483550),(1780,15704498285),(1783,126459072544918),(1784,815249400968618132),(1785,842270998262964375),(1786,4169446090902155468841),(1788,1720503715952058462),(1791,9187564044324349452482),(1792,873798943896707223),(1793,15503605923),(1795,1720477324451766382),(1801,15503679651),(1802,1148554810351902895),(1804,8781708649257691013290),(1806,1612349146919657510),(1807,136902687924377),(1808,13135216819544397938756),(1812,102265185853589),(1813,76775645018614514136187005),(1815,14094393464882962882654),(1816,136351657132089),(1819,1062978719843868847),(1820,122608030015637),(1824,206720401080441),(1825,138554573144173),(1828,139648178307193),(1831,1144052860529279160),(1832,7158138430403755819156),(1843,13208377722364716572713),(1845,5050909321196418182810300444950690),(1846,986394983572717723),(1847,8117553791814291906722),(1849,1135037410910306460),(1851,6936791021115222990996),(1852,9298212981914779746415),(1853,128656283467882),(1854,106664910143639),(1859,7010609527555859275949),(1865,15168192695),(1870,4787230559942928534560860313845922),(1872,102266662002749),(1873,752167665607172152),(1878,196825936879654),(1880,9372081033455854870709),(1882,10182981076687983411221),(1886,8707921672961711890605),(1887,138551887888505),(1892,1058466322579832990),(1895,544994935116955704),(1897,846777347407683748),(1901,120409812222110),(1906,131951596871792),(1908,15503630499),(1909,66195846807381092850811042),(1911,15168192699),(1913,569511057762752311693304676501),(1917,7859231816388424515733),(1918,1058459173740961950),(1920,129205905408183),(1921,114856808138313647308800092),(1927,138548666663033),(1929,106663500800151),(1930,9408902456310104449197),(1933,1035937878814245014),(1934,126452360929387),(1948,139650460450984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441140 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41c19e80bf054d 0xb6634802d04e2 0x41419e80b31189 0xb60168c69020e) (w 0x346c634836b126d 0x2eea016c0bf005a 0x35640e68ebd040a 0x39c204853f118a)) (q (w 0x88431f402d805a 0xb405f802b1ad6 0x2ce6b5816e805b 0x2762073c00b02a5) (w 0x1d344594107820a 0x79e29d835682df 0x248a0f7cc171d0d 0x8160178661198a))) (q (q (w 0x3792108c06f1519 0x97c13c421f85b2 0x8e601184828443 0x1ac5578683043d) (w 0xf840d78b2684df 0xed424d4271870e 0xa9e5dd852084fb 0xb7e4d980a90989)) (q (w 0x216a17dc83d1ccd 0xc862f585f10902 0xd2e2168c110c69 0x309a1a7c5850b95) (w 0x1a921abc31f1cfa 0x22e449385730c26 0x117463443af97ee 0x10760808cdc876b)))) (q (q (q (w 0xd74492863d020a 0xec43e58adc888f 0x11c6245848f0b96 0x1484015835b0839) (w 0x301c1db8c311cfa 0x99c5948caf1e02 0x25f42e98160883b 0x93c15c8277127e)) (q (w 0xd1419042778286 0x18dc0ef83748643 0x17b45a2883517b6 0x11fe0a1894283bf) (w 0xb6463b85230449 0xb1c23f42258026 0x13bc0e58562858f 0x7220e5c4f7155e))) (q (q (w 0x2abc2778d750192 0x13e42d380c989ee 0xeec28b84c68393 0xef456642d99172) (w 0x28f401a883e877b 0xd62778bfd0172 0x19843d981ad0921 0x11fe13085770182)) (q (w 0x3f2241c4d305dd 0xd8454a44bf81ae 0x2dbc5c444c58056 0x258c2d78a630c42) (w 0x2c6c24580230846 0xd3c2ef44c7809a 0x182263c4c70762 0x131c152853f0a82))))) (q (q (q (q (w 0x199c5b7855c898f 0x108c28044db8c4e 0xd7c0e98c470b66 0x31f41d844dd809a) (w 0x17ac02684f59636 0x14fc006452380ea 0x149c24885af165e 0x148c2a2c42d0846)) (q (w 0x134238823912c6 0x13d2291c0750bd6 0x16e402684710a8a 0x32740eb44719c86) (w 0x328c6498239165e 0xd3c24c848b0a4e 0x1884311803116de 0x1342dc8e4308e2))) (q (q (w 0x23c62081fa869f 0x7ee1ae85e4811f 0x52091c1230305 0x373c3a5869f013e) (w 0x27e1dd86b30932 0x90a0f9c22703e5 0x1e6c4c88a210872 0x140424744718f06)) (q (w 0x151620585b289eb 0x1556127873711b9 0x1ac1dc80d50f29 0x157663c866081ab) (w 0x22ac28283ab14e5 0xe9c517456f9766 0x257401843a78a56 0x152a2c2ce6d018a)))) (q (q (q (w 0x41404743998732 0x1342047c499093a 0x1d3a2a5c5271652 0x210c60384891cfa) (w 0x5420e87311652 0x99c2be873f0c72 0x16cc0628ec88b23 0x31658681cd1cda)) (q (w 0xbea2cbc0bb0625 0x208c42887f704ae 0x90a17dc85310aa 0x1e2c4c8846307e2) (w 0x1ddc23a84771242 0x118e2dd86ff0d26 0x172e70f896b0e01 0x5ea2fbcb4910b5))) (q (q (w 0x142442780590cde 0x20dc12387cd0bee 0x91e2e5885b08f6 0x17de23d815f19e9) (w 0x14245d0860f0281 0x11ec12380c1109e 0x208a309c5f710b6 0x184c3e788510c1a)) (q (w 0x213c23785cb0bee 0x91e23d82470182 0x15dc123847b0131 0x121e33884868b97) (w 0x213c284803710a9 0xde42d847b00b2 0xae40a1874102c1 0xc9c41187f7049e)))))) (q (q (q (q (q (w 0x93c41141618a56 0x58461187c30cba 0x2144295846f101e 0x11ec02c884f1362) (w 0xdc2be863310b6 0x2ac412385cb0282 0x1d452882ee806f 0x91e2538bc082c3)) (q (w 0xbbc29c8a91133d 0x2e2a253c03709c6 0x129c24385cb8d72 0x172a243c0370ce2) (w 0x1e1467844a78ce2 0x213c42a8509094e 0xdc42d847b00b2 0x121e24387bd1276))) (q (q (w 0x121c132827b048d 0x3ac2243c0370ce2 0x121e01b84870ce2 0x333425c80e91355) (w 0x24ec38286990662 0x11e467a43318a12 0xde23d8487006e 0x111e359844703e9)) (q (w 0x251c05083d90939 0xb5c33680851c3e 0x1cc2708bb28143 0xb5c23d8b8b0142) (w 0x91c050c037010a 0x1fdc0a1851887b3 0x213c42a8851101e 0x214223cc037009a)))) (q (q (q (w 0x4dc243c8550a32 0x11e41688c95094f 0x213c23d83d91b16 0xf6601b80a1009a) (w 0x2841ec86b308c1 0x129c4fb40a1806e 0xf6618d804d109e 0xaae1e182ab0941)) (q (w 0xa046ee86251bba 0x282061c0c316de 0xdc35080370aca 0x37a420640a18142) (w 0xa0603a82ef11a6 0x2ac2230c5c90819 0x1acc4ab4479852e 0xeec35983e6894f))) (q (q (w 0x541238577170a 0x1cd21f3c03708f2 0x2e141dd84990d3e 0x11ec1f384ff0973) (w 0x1dca1f3c479006e 0x22cc2f6850b07ee 0x1b0c21c84710eca 0x9641c88397000a)) (q (w 0x464513879f041a 0x1f144aa8be11912 0x128c2e485190f86 0x46623784e31afe) (w 0xdc2518d891095 0x1c542ca885284b3 0x14ac08c439184ae 0xe5e2b583168233))))) (q (q (q (q (w 0x213c42881191045 0xf9c0508037009a 0x194201bc25910aa 0x662050c5b11a1e) (w 0x17e29e853b00be 0x75455e8a530ac5 0x2c6c20886de8233 0x93c02b8be1139a)) (q (w 0x387c41182b70fba 0xdc4268d8b15a6 0x15e427867110f2 0x1e1c2fa85f300a5) (w 0xc744f98393071e 0x1c1402b884b08ca 0xe343fb85ff0f3e 0x50c3e187c50f7a))) (q (q (w 0x17246448145027a 0x21e42438d7f0a56 0xe6c42d804d109e 0x14e428867110aa) (w 0x14c2bf87211089 0xae43ab40579096 0xdc4268277064e 0x216c3fb80530c66)) (q (w 0x3146ac414590a2 0x359c4218b290f02 0x316133802d0b46 0x208c06287e910a5) (w 0x14c01b884d028a 0x216c00d88370fee 0x2112062c05710a2 0x2134272882301b6)))) (q (q (q (w 0x152a0ccc509006e 0x168c411826701b6 0xdc4268273028a 0x64062884f0332) (w 0x216c00d88371096 0x155441140c580ae 0x182c35483451052 0x1acc33582b710a2)) (q (w 0x1eac35a88368333 0x664301877f0e66 0x1acc33582b70286 0x213402b87f7018a) (w 0x21e202bc053006e 0x2b7a062c4d30196 0x214c06282ef12aa 0xb5c10b88370b22))) (q (q (w 0x19c440e82730c72 0xdc4268d8910b6 0x213c3af8c0e8197 0x2b9c57483450a0a) (w 0x1ef44aa893b086e 0x9cc42982ef10b6 0x208c1278037109a 0x140406c88e68333)) (q (w 0x12443af8259885a 0x126a13bc63b091e 0x3bac34d82a71e26 0x74c33c831b071f) (w 0xdac21b803112aa 0x168c13b8345046e 0x10ac0458c690332 0x207415b885b05c2))))))) (q (q (q (q (q (q (w 0x208c12786711b12 0x9cc01b884d0196 0x208c6c481448333 0x15c02988510196) (w 0xf445868d96828b 0x168c4248aab1ad6 0x314245848f181e 0x22c0cc84d310f2)) (q (w 0x32c0a28e1f0856 0x15c6c4857d10b6 0x19c4426885100a6 0x1242062c273006e) (w 0x193c1eb83dd1092 0x160c6aa8a430366 0x359c12081d3071e 0x2aec11b836b0062))) (q (q (w 0x1ae431c85a304ee 0x10ac63485830cce 0x1244209869a8197 0x126c5878995091e) (w 0x12420a2c0310a42 0x66631d848f04b2 0x1a2205ec3bb0179 0x23cc22985b305fe)) (q (w 0xd7c01886170baa 0x29bc47941b386c2 0x9de12f88da84b3 0x2d141f883f303bd) (w 0xd4340818683bf 0xb843b7403589de 0xe3e62883f8830f 0x13bc01a8c690b15)))) (q (q (q (w 0xe8477d40358596 0x4d21c9c48b091e 0x23cc6ee413584da 0x1ac40758b6f185e) (w 0x9b625f831081d7 0xf4629586010a65 0xc621a8c24f06a1 0x99c29b83d7897e)) (q (w 0xf9e65b805c87bb 0xba6030800d05d1 0x30ca1c9ccb70725 0xa7401843f382b6) (w 0xfe608084c4853b 0x322208c0d7000d 0x74c5b740c989f2 0x682209c1e51b32))) (q (q (w 0x122c27544398786 0x954363447189a6 0x1ac40d986a884ab 0x73455741b38c16) (w 0x121e3478479934a 0x11e6165867f08f1 0x264225fc06b1ced 0x272a10dc21b0c0e)) (q (w 0x1946ee80850a3a 0xa4000807a898b 0x105a000c96904ae 0xa60b4811b0006) (w 0x309a03dc541197d 0x46e12f82b11972 0x1fba0b4caaf0725 0x12ac257886b02be))))) (q (q (q (q (w 0x1f443cf840c8563 0x3b4357822a882f 0xe5e1cb83108457 0xe5c0dc859910a5) (w 0x124133868f0b72 0x2621cbc0ed00ea 0x91a04cc577074a 0x214442a8d8b0ade)) (q (w 0x91e42d80ed00ea 0x213208ac11503bd 0x2dbc6cc4247848e 0x22f42a985eb09c7) (w 0x287c4378cd502b6 0x21bc29582d506ba 0x216401b835d143e 0x1ae457b837289cb))) (q (q (w 0x19d43e18a2709ca 0x172406082d509d6 0xdce42c803710e6 0xdcc16a84470df5) (w 0xb541338373103e 0x1abc03e822a86e7 0x39f478d8f0089cb 0x13ae54885a30a7e)) (q (w 0xe9427282471b16 0x13fa123c37309f6 0xdce123807380e6 0x14fc2d280b5062d) (w 0x14843578cd88a17 0x2ec66e45198062 0xedc28c802b06b6 0x14fc6188e7d1e02)))) (q (q (q (w 0x2640608a910b46 0x11346be451986e6 0xecc29083831156 0x30c45488d2b0a86) (w 0x146411582470182 0x90a123c3730132 0xfc4c8843d06f2 0x1974384872d096e)) (q (w 0x1a543e787cd144e 0x213426a885108de 0x216c28482470226 0x146403a8aa30456) (w 0x213c1b983c70132 0x7d201fc0ed0182 0x129c22341f58d5e 0xdc426424386ba))) (q (q (w 0xfe01f824790b2 0x19c41688ca71c9d 0x1364284816086e7 0x58642d884f0ffa) (w 0xd6415084390061 0x6642b8866d06b6 0xfc2b88c9904ce 0x5861b9867102c2)) (q (w 0x99c5948ae50549 0xb4440e8a91007e 0x311458d42a18ce2 0x2ca433885d7083a) (w 0x9121b9c03f04ce 0xfa43278d2f036a 0xd646b3803108ce 0x32646c6819906b6)))))) (q (q (q (q (q (w 0xe8c6ff881d1b16 0x19c41b982671652 0x1cc20dac03f0542 0x20742be82d71b1a) (w 0x6d458d4245807e 0x149a0dac03f0ce2 0x2ca40b082450b4e 0x19c4548854104ce)) (q (w 0x1342122c03f0542 0x15040da82450742 0xfc1338b291522 0x31440a41b582c2) (w 0x12b4430881d05a2 0x1ef449d8ae70fca 0x1364338885b13c6 0x12b447e4245909e))) (q (q (w 0x91416887e7103a 0x1f3434a80c51a3e 0x216c3388de91b46 0x2942848245909e) (w 0x213c01f8293036a 0x1482052c85b02c2 0xedc618819906b6 0x168c31c87450b12)) (q (w 0x91459486671e02 0x29406986b91716 0x99c0b0867110b6 0x4bc33040a5807e) (w 0x2afc1cb40d384ce 0x99c06480ed0d1e 0x38ba0b0caa3007e 0x56409a41b59bce)))) (q (q (q (w 0x1a3c0b085dd0a82 0xfc13380c9023a 0x4d20acc7cd0b8e 0x17bc40741358a82) (w 0x80409a87f710aa 0x6d43e6815912f2 0x216408e80ed10b6 0x213c28480d3014a)) (q (w 0x29442c806f10b6 0x922069ce13007e 0x17740e6820703de 0x28c3be41358666) (w 0x5a400f81350a86 0x4740768d8b02aa 0x28e01f82670cc2 0x4742a183830a4d))) (q (q (w 0x13ac01f82670cc2 0x28c07685891932 0x1bc052885901a6 0x28e0528859007e) (w 0x126c24e8d2b1725 0x34c330853b1cfa 0x28e05187fd04ce 0x139200bc7a5002d)) (q (w 0xd74357848109b6 0x34e1338e02814b 0x4ae09583d715d9 0x32a416b863b091d) (w 0xfc133812b19aa 0x4d605180a506ba 0x337406b8443000d 0x4d415a80b715da))))) (q (q (q (q (w 0x90c1ae826701a6 0xb5c0cc41358146 0x2941ae8719055e 0x556051803f04ce) (w 0x19840aa8de11cf9 0x4d601f8267026a 0x178c46d8d4b0331 0x4d459480a506ba)) (q (w 0x55601f80a304ce 0x37cc38c8e730231 0x1ba40ea85df01ae 0x4d40aa81fb157a) (w 0x28c1ae8267014a 0x15040ea891a814b 0x4ac38c4119957a 0x28c1ae82671952))) (q (q (w 0x4d607283428257 0x262c22180d9000d 0x464069812b026a 0xfc13380c90472) (w 0x294051824306ba 0x60c46d81d8800f 0x36407e82b5044e 0xd7413381e51316)) (q (w 0x60c46d8a948193 0x1c6407e8319044e 0x32407281351952 0x28c1ae82670472) (w 0xc2064c007014a 0x116c1fc8333045e 0x12040fa8aaf0596 0x29400380c90d5e)))) (q (q (q (w 0x28c1ae803f04ce 0x1abc165822a800f 0xd740038a1f007e 0x10d424740a58146) (w 0x2ca478983db1316 0xb54157803f191e 0x28c1ae8267000e 0x35c0bc40a5814a)) (q (w 0x29454a80fd003e 0xb5445e8c8f055e 0x99c051835d000e 0x15fc2bc8010800f) (w 0x1c6c582d50cda 0x12641ac880c8147 0xfc003802d1db6 0x2ecc5028cd0814b))) (q (q (w 0x324c22b83570022 0x356405283870ab2 0x1ecc24584911632 0xfc330866d0cd6) (w 0x20740518267000e 0x460038049009a 0x39445e284890895 0x24dc1ac82a30062)) (q (w 0xb42a18e6d0aee 0x1df46c682670cc2 0xfc00381b7003e 0x28e00882d105ae) (w 0x266c1518b6b0935 0x2212052c0111b1a 0x1c7c0de8599135e 0x1b14287850d1166)))))))) (q (q (q (q (q (q (q (w 0x2f2c01885eb0412 0xc6c0fe8d210756 0xbac19e83110932 0x774294885b005a) (w 0x4bc70981131bd2 0x1b74248838d0266 0x123c26982ef0f8a 0x28c66882670cc2)) (q (w 0xb4416b81b7003e 0x21640268011007e 0x29b2064c0070092 0x124406480a50afa) (w 0xb5c16880a319a2 0x1c0db801f0022 0x1f8c15240a3807e 0xfc33083590166))) (q (q (w 0x1c05182d704ce 0xa92052c01105a2 0xb5c16880a50c76 0xfc33080a30022) (w 0x46003804904ce 0x445948c070b09 0x99c01f8007005a 0x32c170881c800f)) (q (w 0x12641e98ca30023 0x6ac5b984c10936 0x345c77787910a72 0x168c01a80071ab2) (w 0x44044403f809a 0x168c01a804d000e 0x102477785e30a72 0xdbc60d803f099e)))) (q (q (q (w 0x168c016804d000e 0xcbc2008d368023 0xdbc00882291026 0x46003804d005a) (w 0xcbc21184210925 0x306a01ac5ad1026 0x1ea4197403f8bbe 0x30ea051c8130b66)) (q (w 0xfc05181cd05fe 0x2b947288103006a 0x2ca400385a3193a 0x1364655403584c2) (w 0x216c0768859109e 0xc5c1b08a5f0636 0x1c2f585ab007e 0x14e46348011068a))) (q (q (w 0x4d409340a39dde 0x178c72882390206 0x186634800700c2 0x44030836b0289) (w 0x1c11b8c69006a 0x1a6c46a85b280c3 0xbfc2d940a58452 0x358455588c117fa)) (q (w 0x2abc05280310206 0x1c11b80611ada 0x2960518eef18d2 0x1a9a059c6af0595) (w 0xa92051c0a50146 0xf6c24d40c9889e 0xc405186a30192 0x3bbc052836106be))))) (q (q (q (q (w 0x2dbc69784988147 0x440308a5306be 0x28c2d68317006a 0x122a01acc691dde) (w 0xb2c6ba86830842 0x28c2d68317006a 0x148201acc691dde 0xe14202849911ea)) (q (w 0xc241b5803f0b6e 0x1c01a8b290a7e 0x2402008c5a30022 0x124a01ac23708a6) (w 0xd4205833f0846 0x216a01acb0d0b66 0x14e447a80618736 0xfc01a88590cc2))) (q (q (w 0x39b402280b501fe 0xc341858b290b46 0x16ca01ac0070022 0xd428083fb0f52) (w 0xfc24780b51cda 0x2ca4022800701fe 0x4418685a30616 0x13dc11b8544806b)) (q (w 0x123c01a80b31182 0x39b402280b5007e 0xc3407f8b290b46 0x4600380110616) (w 0x9432f8b0b09e9 0x1f2c24840358022 0xd47778d410656 0x442478c47004a)))) (q (q (q (w 0x10c421185b2806b 0xd62478035007f 0x197c29f80450425 0x26942d8832f1aea) (w 0x230428040a38bca 0x44623803f0146 0x1b3c2db403f806a 0xfe01f865f18d2)) (q (w 0x28e59480450631 0x442f28035007e 0x2ca47368318806b 0x197c70c8c68807f) (w 0x442f28035007e 0x39bc1878b28806b 0x35640188453178a 0x74c0e6802d0432))) (q (q (w 0x2ca4022848e814b 0x943f980110bca 0x2ca40e680b5008a 0x2ce01a80110bca) (w 0x2cc5948ae50425 0xd400881cd155e 0x394012842d0922 0x2cc1898035039a)) (q (w 0xe4c04440b38022 0x198429c80b30bc6 0xd40e680071652 0x92059c0110bca) (w 0x16bc45683ff1632 0x13345e988508193 0x21641d8860f15d6 0x1a42478aaf071a)))))) (q (q (q (q (q (w 0x127424c8635020a 0x9458c839d06fe 0x31a406485b9085e 0x29442780b30cbe) (w 0x179401a81cd03a6 0x7a201ac011000e 0x393a052c01f188e 0x127424c80970f1e)) (q (w 0x122c247837f0fc6 0x126426182388167 0x31432a40c986fe 0xecc1e087e3098e) (w 0x2cc06483b50922 0x944608b0d10b2 0x32747778315014a 0x16842cf8a430cc2))) (q (q (w 0xd4008859d085e 0x23241c2803c814b 0xc5432f8c691d7a 0x140201ec1cd0622) (w 0x8c2d18305007e 0x29401e8333039a 0x2324280403f8022 0x8c01f893718d2)) (q (w 0x29401e8333039a 0xe0475e403d8022 0x123c051865f18d2 0x440e6803d0916) (w 0x28d201ec0a50b46 0x114594853f07fe 0x289c4c88850807f 0x1e3c42d86950f9e)))) (q (q (q (w 0xc4041849b0a0a 0x298c65683ab0782 0xffc13083b5077a 0x17ac594853f073e) (w 0xf401286d7006a 0x28dc7774045814a 0xfc02280a398d2 0x4401e80250dae)) (q (w 0xf605285a3006a 0x1094041845b0a41 0x298c24e84991986 0xe741c0837f0c6a) (w 0xfe58c80210a7e 0xf401f80b50145 0x4400385a3014a 0xe7c2804011806a))) (q (q (w 0x159a01ac48f0922 0x4b42db403d9cd6 0x1abc46a8811054e 0x214201fc0110182) (w 0x213c237865d0a56 0x2e843e78045909a 0x28e427885b0a12 0x93405183c10079)) (q (w 0x3b406080070cc2 0x74c777803d8d5e 0xfe2d18011007e 0x1984052c65f0a15) (w 0x2ce2d188d51182 0x117205ac45b047d 0x3261e088b90752 0x168405a82a70146))))) (q (q (q (q (w 0x1abc46a80ed0b3e 0x31a412680110182 0xbc01e40cb8166 0x2cc63480cb007e) (w 0x235446080a50022 0x934051403d8b46 0xfe07680110182 0xc52051c5210931)) (q (w 0xfa059c1f31bc6 0x2cc05286a71b92 0x1f427d88c101b2 0x168c46a8011007a) (w 0x32201fcc69000e 0x440608631054e 0x2d42d0859f18d2 0x168418a82310fbe))) (q (q (w 0x36446a80ed007e 0x1984460803d00fa 0x168c46a88c1014a 0x1abc3ef86aa807b) (w 0x604049403f9526 0x440608bc280fb 0x29401f885a814b 0x1e3c355403f8a0a)) (q (w 0x1abc052c6a70fbe 0x93c15c8a468167 0x1f3c2ff880f0fee 0x372205ac0071046) (w 0x2fbc2f58eef0302 0x3265d086950a72 0xf408e80ed016a 0x2cc42d80070b46)))) (q (q (q (w 0x198205ac31b007e 0x35d429f83ff0606 0xf4c70f8dee8197 0x32c777853919ea) (w 0x442d1803d016a 0x32e21d865c816b 0x34e294880f049e 0x1f2022c0c10089)) (q (w 0x3bbc126804517de 0x3243e780d30cc2 0xfc05a868f09f6 0x168c01e811d01da) (w 0x2cc42d80071046 0x213201ec0110182 0xf442c80370022 0x115c0cf856c8023))) (q (q (w 0x4446dc895b0ca6 0x24c43598e150ffe 0x50201ec5710c22 0x3b403a89f91c3e) (w 0x213401b88590022 0x21546fa87f6807f 0x11bc008880f10a6 0x47407680c1109e)) (q (w 0x208c426803710b2 0x1bc022c03f000e 0x212c4fa885480fb 0x2bac3e2879f0167) (w 0x1d4064cde9016b 0x213c01e809f01a7 0x21643d28011009a 0x3fe2bc866700fa))))))) (q (q (q (q (q (q (w 0x15e4333875b0d71 0x123c1fa869a8223 0x140c78986d7038a 0x10ac32f81e102f6) (w 0x4440ab861f124e 0x44003807d01fe 0xd4a03ec0450f4a 0x170a07fc661035a)) (q (w 0xf403e80450dc2 0x114370826101fe 0x368a07fc07d000e 0x257c3e681119bd2) (w 0x64442d80110a12 0x46608e80ff10b2 0x464427847f0ccd 0x216407f81910d72))) (q (q (w 0x105c42a40ff823a 0x4403a85090d2a 0xa5c0c3411990b6 0x3fc03e80070232) (w 0x2e8c14d88188233 0xa5c04f4127881a 0x1dec3cf8127013f 0x216457587c30f8a)) (q (w 0x1f408c83cd0f32 0x466008807501fe 0x255442a87bf0915 0x19ac333879b14da) (w 0x1f402286b9024e 0x9ec07f885900ea 0x213c02680110092 0x1e6c05941278232)))) (q (q (q (w 0x12413d812712f2 0x1d408c884f009a 0x3b443640b38022 0x24b440741198166) (w 0x1dec03e88530fee 0x216408c86750f86 0x4407f80b301da 0x14ec73681c48233)) (q (w 0x49e01782050cbe 0x19845298c5d18f9 0x31a473687910b4e 0x49c0188dbb01da) (w 0x442b8803d1c26 0x3fc1708045005a 0x15c43b1800700fa 0x19b4003807d0166))) (q (q (w 0x2cc08c884f0ae2 0x208c12787a2805b 0x1f3c2ff8a390636 0x213c07f85090d2a) (w 0x216c07680750092 0x13dc34380070d5e 0x21642dc80451aea 0xf6008802d1bd2)) (q (w 0xe7c043c0871091 0xf424586d71c26 0x37a442c8d7509ee 0xf601680450022) (w 0x14ec1e08b4f0931 0x72404382108167 0x1c24480b318d2 0x13dc008804901fe))))) (q (q (q (q (w 0xf401685b90d1e 0x191a043c0451c26 0xa5c15283a306fe 0xd2a059c4910422) (w 0x2cc2bb866501ee 0x1c70980870922 0x13e434480ff00fa 0xf42dc868f09ee)) (q (w 0x440168de910b2 0x2974733402d808a 0x128c381403d95ea 0x216401680c480fb) (w 0x203a043c03f00de 0x312a059c087193e 0x2d207bc3190886 0x216403a8de912d6))) (q (q (w 0x2cc008804f109e 0x21c407803f00de 0x208c39d8850807f 0x304427846f10aa) (w 0x1c0168011023a 0x1fea027c84d007e 0xdc438886f007a 0x208c42a804f10b2)) (q (w 0xfc0168011000e 0x18201ec0c1109e 0x4cc07b404f805a 0x13413086610c0a) (w 0x32422788f5101e 0x122c2488239018a 0x1f0c3bd8547071a 0x213c338807515d6)))) (q (q (q (w 0xfc6f4804f009a 0x440168aa3007a 0x203c1d387f6809f 0x13c42c811d10a2) (w 0xfc01680071046 0x1e01e801100ea 0x214a01ec02d10a1 0xb4551803d0fc2)) (q (w 0x21646f486b510b6 0x114008800701da 0x460928172800f 0x2b414c873901e5) (w 0x95c08580790692 0x2dbc53d80a6805b 0x95c10485fd068e 0x32201ec007106e))) (q (q (w 0x6140ed82330c32 0x126c28d8b6f0016 0x237411a8077068a 0x1b5439e81970532) (w 0x20dc12b8e1d0f12 0x58c0c5884f000e 0x13414980890472 0x4ec301403f8ce2)) (q (w 0x1c541c88979139a 0x1b9c375872508fa 0x20dc01f85ed0bf6 0x58c026884f000e) (w 0x212c0078853007a 0x20dc04882bf005a 0x58c026884f000e 0x213c03a80b4805b)))))) (q (q (q (q (q (w 0x203a01ecde9009a 0x62c06287dd077e 0x3b41e2402d805a 0xb442c803f8316) (w 0x21fc58c8b0c805b 0x2dbc11482230e36 0x1acc3058cdb0d52 0x28cc5724045936e)) (q (w 0x19b4263835305c2 0x13e02285890d82 0xb60c58293005a 0x1e60c58293009d) (w 0x1acc4df8aa3022d 0x58c003883704ae 0x212c3c38852810f 0x155c513879d10aa))) (q (q (w 0x1dc1d5808700ea 0xfc24d849910b2 0x1e4016850502c6 0x190c2bf87f6805b) (w 0x1de2de80b4807f 0xfc01ec03d10b1 0x1e403783c480f3 0x131a016c02d007e)) (q (w 0x14fc0eb403f80de 0x149c2118b2f15ca 0x258c07184890a02 0xfc044823906a6) (w 0x1c022804f00de 0xa4c016803f809a 0xb041df8216805b 0x2162022c007106e)))) (q (q (q (w 0x1f5a027c0ed00ae 0x1acc411866b05ae 0x13c40a8d15005a 0xb4022404f800e) (w 0x13c16880459046 0x37a4551877080f3 0x214a043c8591a96 0x1140438adf1a96)) (q (w 0x1e433586b310b6 0x16a43d080ed009e 0x21340768019009e 0x1160768859006e) (w 0x1fe2027c2d11769 0x11422f40798faa 0x114346408785a2 0x1e6c29184608113))) (q (q (w 0x20dc42c80450066 0x1c2e64033800e 0x1abc01987d68123 0x6403980db0112) (w 0x208c02288550067 0xefa044c851005a 0x1abc4d940a785be 0x2d60038f388167)) (q (w 0x112060c06f0df5 0x112064c0ed103a 0x216206dcd891572 0x3ce07680e38322) (w 0x170a02fc65f00bd 0x236a079c30701e6 0x213c069853900e2 0x3cc42c8b39009a))))) (q (q (q (q (w 0x23a038c94101c6 0x23e0388579104e 0x199442a8c350501 0x1c407180f3011e) (w 0x2164026884f09b2 0x23c324884c811f 0x15e400c8859006e 0x1052047c0f300e2)) (q (w 0x1c42784d90a12 0x24ec2ed40d390b6 0x20dc3e187bd0e72 0xe2207bc823000e) (w 0x63c2c040ff800e 0x3dc63d84d301fe 0x1ae44d983fd01a6 0x3cc42c808f10b6))) (q (q (w 0x23e038857901c6 0x30a069c0e31d62 0x23c07c80d30c56 0x3cc03885790032) (w 0x10342dd8e7a80e3 0x1b942e182c0811f 0x1272061c07101da 0x170c27f40d3820e)) (q (w 0x38e061807101da 0x13f203ec07d15dd 0x2e0c60080af0a5e 0x1354284846f0e5a) (w 0x1f40c7884f109a 0x1f44384879f081a 0x208c42d88bb0f9a 0xc1c3d282650d5e)))) (q (q (q (w 0x20dc06180e31366 0x122057c071000e 0x2bc42a40c3831e 0x12ea057c07101da) (w 0xd52079c1e309ae 0x3b403a8539066a 0xc6c07740f78bd6 0x7cc1bd82f51b92)) (q (w 0x20dc41182570372 0x19c08740ef800e 0x3bc6a08067803e 0x14245a487cd0e0e) (w 0x30c201885b109e 0x26cc37282650d5e 0x3dc2bc80e305ba 0x2bc2f580750a72))) (q (q (w 0x1c6003807101da 0x6e41bd89e705e9 0x30e0a8886e815f 0x16d422d8ad9015d) (w 0xfb429487f50b5e 0x135423784b71706 0x1c2403388c10186 0x14245a487cd0e0e)) (q (w 0x29c12b8059109e 0x208c20188550b12 0x26cc0d180c90d72 0x216c16e80711362) (w 0x68a033c007106e 0xb7437d40a7800e 0x2fb41378c76815f 0x2df42958cec8187))))))))) (q (q (q (q (q (q (q (q (w 0x1407d80f28193 0xeb40f58bdb174a 0x26c2f881671442 0x11dc237829f0796) (w 0x30c0648b8308ea 0x1e7c05780ed10aa 0x1f343e88a270e12 0x29c4118b490f9e)) (q (w 0x18a470f884f0a12 0x216c2c7807100ce 0x91a002c007106e 0x91a033c0050166) (w 0x352424a409b8d5e 0x2a41ef8b99051a 0xb743368649000e 0x324408f40af80d6))) (q (q (w 0x640d480e38522 0x1ac33586af015e 0x1403386490cda 0x32002c00705ba) (w 0x2ca463581f70ac6 0x1c64882830682 0xfa033c06d009a 0x1c071806713ee)) (q (w 0xa1437b406780e2 0x10b44b18e9c81c7 0x38c248848f0836 0x19b42c4814f0296) (w 0x1acc0388067000e 0x19c168803e80cf 0xb6c022403f80e2 0x304022406780e2)))) (q (q (q (w 0x1c401f86b900ce 0xb6c0228588807f 0xfc038866b0cce 0x19b4519800c807f) (w 0x2cbc2c48d4b06a6 0x1c401f80ed00de 0x100c1ea403f800a 0x1c415d86af10b6)) (q (w 0x1401f896b07fa 0x30ea033c007106e 0x2ce2077c0071a8e 0x8e4125804d00b6) (w 0x2b94248806701de 0xfc59783e71652 0x2b641d980d280b7 0xfc02d806798a2))) (q (q (w 0x1c46a5405b800a 0x1fda069c03f12d6 0x14244288b490672 0x208c12b83fd109e) (w 0x1c201885b106e 0x95c46e87f681df 0x17ac06e849881ef 0x20dc5a48ac30a0a)) (q (w 0x214206ec57d000e 0x3743e7873901ee 0x356424885d91be2 0x2ca4597805d15ca) (w 0x36c42d840301de 0x208c1fe806700b6 0x1c4003883701a6 0xfe01f896b000a))))) (q (q (q (q (w 0x50202dcb7f0fed 0x1601f884d000a 0x1c407780db05f5 0x1c41b84b1000a) (w 0xbb4292403f87fa 0x2d6448583f1096a 0x11d423b87070b8e 0x2b2c02d85bb0f06)) (q (w 0x214c6c4807510aa 0x95c002803f0806 0x208c0b18007106e 0x16e4b5803f8fee) (w 0x32a43ed81030145 0x15440ad83ab1252 0x2e843e78a270aa6 0x2a8c003885b0a12))) (q (q (w 0x1403a84b100e2 0x27dc6488b1a80bb 0x15242a38137071a 0xf6433d87c30ef6) (w 0x1abc42c8e4309b2 0x1d1439f857d00ba 0x1c258805b109a 0x16e03880051546)) (q (w 0x214c2fc841f1255 0xb44411840304ae 0x216c4b5881d056e 0x1c41b804d0092) (w 0xfc42740a3800a 0x22d201fc96b0146 0x12dc0568379087a 0x97455a87090e5a)))) (q (q (q (w 0x14245d0869d0f9a 0x13c1b6885b0412 0x32e465483450206 0x362c08d80430226) (w 0x1d401f82d104be 0x1354237885901da 0x213c02d847b006e 0x2a8c00388370146)) (q (w 0x1c44288071000a 0xbda021c4ff007f 0x13e01f807101da 0x13c35780ed00b9) (w 0x21440028049109e 0x58c03c404f80e2 0x216c201892b10a2 0xfc03880ed00ea))) (q (q (w 0x208c12b83fd000a 0x16e0038837009e 0x16c428802d09fd 0xfc038804f1046) (w 0x16e0168822809f 0x16c01f8071010d 0x1c401b803f109a 0x1c43d0804f10b2)) (q (w 0x100c17d405b807e 0x1ae43358745056e 0x1c4003883700b6 0x1c4022804f000a) (w 0x134427404f807e 0x17664f804e80b7 0x219203cc0c109fd 0x1bc01e40878e06)))))) (q (q (q (q (q (w 0xb6c02e80790086 0xf6002803f009e 0xa4462887eb0069 0x640d480c30082) (w 0x1924336806b0f72 0x217201ac03d05ba 0x21647218037063a 0x2e0c411403f80ea)) (q (w 0x20dc42d80a70ece 0x2a8c427803d000e 0xd402c829f000a 0x213c01f80b300e2) (w 0x215401a807100b2 0xf2020c005007a 0x1f43e440438166 0x10c42d80a71046))) (q (q (w 0xfc03a8007106e 0xd40388059109e 0x21540208465000a 0x68c4114035807a) (w 0x1abc42d85091706 0x213401b846f10b2 0x1c41b8059109e 0x1c44d980051546)) (q (w 0xb7c0574005807a 0x1601e8035000a 0x141a6860f0089 0x16038803d05ba) (w 0x3144074035816a 0xf60768859000a 0x1c076808b10b1 0xf4002801710b6)))) (q (q (q (w 0x3b442c8037109a 0x1c41b8005042e 0x3ca00bc03d1572 0x118c429403d8156) (w 0x214a020c80f0cb6 0x10440782510d26 0x1400388370fee 0x2152020c01700ea)) (q (w 0x20a40208043802e 0x1bc026884f0d5e 0x2192020c06f006a 0x11600b80050066) (w 0x1cac18f83ab1041 0x2c64248877d1076 0xb142958c89071a 0x1142278ddd0eda))) (q (q (w 0x136449987c3144e 0x5c715804d109e 0x153c00388591d42 0x212a020c0050082) (w 0x10642680411b16 0x5c019808910e5 0x1041e3854f000a 0x140038837042e)) (q (w 0xb54060884c8067 0x138433540458066 0x13e16a80851766 0xf1c019804509fe) (w 0x148c18e405d8082 0x5c0378859069e 0xf1c027804d109e 0xcc020854f00ba))))) (q (q (q (q (w 0xce00b8855008a 0xf0404982a90939 0x10629c88db1d26 0x23c3ce877b0eb9) (w 0x1402080750fae 0x9941d280150e96 0x10c0198851002e 0x11ec04c84fe8067)) (q (w 0x1e2021c03304ca 0xdc42c82d5176a 0x17c42b740458066 0x2154027885b19da) (w 0xcc0218017008a 0x116019847b00e6 0x1400386af0de1 0x16401b8859002e))) (q (q (w 0x85c019847b0086 0x1c41b80451b16 0x11bc34e4033800a 0x214442685f10a56) (w 0x202c02c884f0a12 0x2154019885b0806 0x10e00b8007000a 0x1d0421d804904f5)) (q (w 0x9a42948539086e 0x387c0ce84031016 0x20dc411885b042e 0xcc0028017000e) (w 0x160c13140438086 0x20dc10b8043002e 0x203a021c005000e 0x1442c84b900a6)))) (q (q (q (w 0x5c0218691084e 0x21442dc82ac808b 0x21643578b850122 0x213421d87f7006e) (w 0xcc4118005101e 0xde0228043009a 0x21642aa8321074d 0x215401b885100a6)) (q (w 0x1440782b9002e 0xcc41180450fee 0xdc04f8b84806f 0x2a941d140378086) (w 0x1c15286d70922 0x10e01b8033000a 0x15c42c806f042d 0x1c41b854f005a))) (q (q (w 0x1440780331046 0x1444a4402d806e 0x1d740a180430efe 0x1c40586af186a) (w 0xb4428801710aa 0x1440787f70572 0x10e01a80331046 0xae402187c110b1)) (q (w 0x208c00388370fee 0x2154002880f0066 0x1dc73d4043802e 0x13442780df00ea) (w 0x15e43d2885904c6 0xb4428804300de 0xb601b801710aa 0x13fa021c6af08b1))))))) (q (q (q (q (q (q (w 0x11601680370f4a 0x126016803709fd 0x140038043007d 0x213c0168037002e) (w 0x26c61a403f809a 0x215401a802d007e 0xdc2548017008a 0x3240654035805a)) (q (w 0x216c2848b490f9e 0xcc01b80051016 0xd42a78059109e 0x91a002c007005a) (w 0x18bc0244007805a 0x1c1e28007000a 0x153c01b8017000a 0x11c5014005806a))) (q (q (w 0x4bc4cd82b4800f 0x2ec643401784ce 0x99c00b8e511cda 0xcbc6a440179522) (w 0x10b425f8ccb1aa6 0x12fc6b8402d914e 0x39f41734033800a 0xe0c094814f07a6)) (q (w 0x14248828b051e 0x74c1ac8094806b 0xad415b8ea2806f 0x142f5889d055e) (w 0x10e6348596807f 0x37cc18884110631 0x76400f80fc808b 0x15842714049952a)))) (q (q (q (w 0xad4330812f0306 0x215a027c26706ba 0xfc4454051800a 0x25c43318050807f) (w 0xfc6f48aeb0f86 0xadc026884f1b32 0xd7415782b502ee 0x13e0278b6f04ce)) (q (w 0x12654a804904d9 0x13c0248a170089 0x116133804d06ba 0x1ebc4aa82ef1e1d) (w 0xe0c02884710cc6 0xadc73e80851522 0xf7411381cf19aa 0x114017835d009a))) (q (q (w 0x280c06b80088093 0x89c0bf83110632 0xac02482b5016e 0xd74133804d008a) (w 0x1266f48aea808b 0x215a027c39d0715 0x1d0a029c0050586 0x141498e31044a)) (q (w 0xcc11c815280af 0x2cbc0548c77044a 0x15c525831b1d42 0x12ac257884b0fba) (w 0xa4c43c88590876 0x213402b884a8067 0x12942558e410cc6 0x95c01987410f5e))))) (q (q (q (q (w 0x14ac41b804d0526 0x2dbc05b83568067 0x22ac5d983650766 0xadc4118ac1010a) (w 0x86a02bc54f0abe 0x1afc25e837907de 0x1b6c12e82f10f26 0x1c243a088eb04b6)) (q (w 0x1eb419283230ba2 0x292c52687af0f6a 0x1a442c780570cc6 0x14ac41b804d109e) (w 0x15400785c480b3 0xa3c16681370fee 0x1d6435f87270516 0x1b6c46787dd15ca))) (q (q (w 0x1b4c47582791652 0xc941918c730ba2 0x29343da831b1d42 0x10ec02b86631496) (w 0x208c02c847708ea 0x20dc42c884f0066 0x212a007c04d10f2 0x2144019c4ab195e)) (q (w 0x1f62007c633001e 0x212c3ee83e709ba 0x129425584af109a 0x15640785b900f6) (w 0x2134016c02d18ed 0x29340298c2d094a 0x21e4407826100aa 0x2b0202ac04d10b2)))) (q (q (q (w 0x203c02a835d00ca 0x181a02ac00f0c16 0x28844c784451602 0x230c3c989cd02ca) (w 0x1b6c36f874111d6 0x17443d787b50f5a 0x29343318329064e 0x208c530824f1496)) (q (w 0x14ac026884f0d22 0x2de45254057800a 0x104c5b7831b006e 0x214402b860b1b32) (w 0x21e402a82730066 0x163c319800f10b2 0x108c69a400f809a 0x1a2462b8b090d52))) (q (q (w 0x1ac40d9860b0bc2 0x27546ad40338baa 0x7dc12c8d410a7e 0x134072833b03fa) (w 0xcc2ea81b30c16 0x175450386b11942 0xcc00788568067 0x39f424d400f800a)) (q (w 0x1364b68aea8067 0x143b4836515f5 0x15e002858680ab 0x1af202cc0050b19) (w 0x1444e405d800a 0x1c600286b680df 0x2242039c005112d 0x1435d4075800a)))))) (q (q (q (q (q (w 0x1e6002880480ef 0x28fa03dc00505cd 0x146b8407d800a 0x22e0028d128113) (w 0xba2047c0051c61 0x240c2504005800a 0x197c18f83c11b92 0x2460bb8d930566)) (q (w 0x1f745bc8365011d 0x23e2af880f0592 0x1e2048c0850121 0x13dc4b9407996c2) (w 0x256787806e8127 0x3722048c2d30121 0x8c53e40998a76 0x1be3bc806e8137))) (q (q (w 0x2eb201dc15f0075 0x2a4033409f85b2 0x28e15e835080cf 0x14ec00583c10c8d) (w 0x29e200884e8017 0x213a055c409109d 0x101c42740ad8a26 0x2ce28b884e815f)) (q (w 0x213a05ac4ef109d 0x2e442740b7817e 0x2ee278884e8173 0x213a05fc4ed109d) (w 0x132c42740c19cda 0x316264884e8187 0x31a064c4cf109d 0x12c420540c78962)))) (q (q (q (w 0x34e258840e8197 0x1482004c4b10011 0x12c428040db8962 0x8e01187c681bb) (w 0x33a01dcbbd0075 0xb343b540cf84a6 0x334c116806481bf 0x16c007804881cb)) (q (w 0x3be0ba81a081db 0x1c2a01dc5730075 0x255407640f796de 0x16c207cc6630f5e) (w 0x3c540e380cb0a7e 0x5a435685dd16de 0x16c22780931bba 0x5a42ee848681f7))) (q (q (w 0x24c2d188f51aea 0x349c14e40fd889e 0x3fe35089a90d5a 0x17a081c80f04be) (w 0x97c1678e011b26 0x1ca02fc53d0a76 0xaaa039c0750b76 0x1d66ee86250d42)) (q (w 0x23401f41038206 0x2dbc6ee80310d5a 0x3ac0728094807f 0x41e407800f1bd2) (w 0x2ecc085cd210581 0x37a40838b6f007e 0x203c12f800f01d6 0x14fc019403f8206))))) (q (q (q (q (w 0x2dbc12f8c070cc2 0x41e50d88548067 0x3772087c5bb0e1d 0x2ecc5b786ad0216) (w 0x8fc316410b96de 0x203c5b780330216 0x20a2085c03f0206 0x394208bce4300ba)) (q (w 0x108c063868f050e 0x2b842d980cb0042 0x39f41ab82b5044e 0x188c17e86610a7e) (w 0xac017825f00b6 0x1ca08cc3631b56 0x4640398ee5021e 0x203c08580e5022e))) (q (q (w 0xfe081803f0b72 0x12dc0dd84750079 0xecc027403d8b36 0x123a027c65f18d2) (w 0x340c0614073816a 0x322081cbcf1542 0x122a085c0c51c72 0x1ce039810b0206)) (q (w 0x3ca081c101018d 0x1c1c17c85930376 0x12cc01e40f38e12 0x1c242e380f3096a) (w 0x4f40b286ec807b 0xc2079c52d0376 0x432056c0b3015a 0x3fa008c02b0022)))) (q (q (q (w 0x14779402b80ea 0x11342364005863e 0x22e400a83e30852 0x1d624588a70776) (w 0x16ba059c20d0229 0x1b4424d40ff815e 0x187407f410b80fe 0x14f453840ff8a72)) (q (w 0x2ac29f85ae821f 0x4545ab80c0822b 0x40454041178172 0x9aa08dc0c9018a) (w 0x47632f85410a7e 0x31208fc67d0931 0xe740f340af815e 0x1e3c17e8168818b))) (q (q (w 0x147c5b7844f1e2a 0x123c070868e824b 0x1a093c025155e 0x1a8c34f87970e6a) (w 0x189c39a412996de 0x1a095c8b91b9e 0x8f439a81290386 0x1d72003c69f16de)) (q (w 0x2efc3d7885512f2 0x1df40098b268253 0x8f40d8412d8766 0x1f6404b814902da) (w 0x126c39583db0026 0x4e00f812d000e 0x3b3a04bc129101d 0xadc1f5803f071a)))))))) (q (q (q (q (q (q (w 0x53459180150112 0x9cc56c806b1612 0x24c227846d012e 0x12641d983db1546) (w 0x22e435880570936 0x32cc031403f80a2 0x8945848ed31872 0xf6c01f80130292)) (q (w 0x22e424d84990766 0x24c22786b108da 0x2c9c0d78288807f 0x53c03383e10766) (w 0x24c00980071612 0x345848b22800f 0x203c09480508027 0x15c03e83e10026))) (q (q (w 0x113c049846d000e 0x4e2f38126800f 0xa3c003c007007d 0x19c0098b09029e) (w 0x41c2a340638126 0x21840438cf280fb 0x25e284897a810f 0x142093cc2d00a1)) (q (w 0xcdc10f41298abe 0x14c6a98126825b 0x460088008824f 0x1b4012814f03a1) (w 0x2c24110828b0512 0x144093825f056e 0x49c27b8c76824f 0x5064bb80768277)))) (q (q (q (w 0xb020a2cd671ab5 0x4ec09381498126 0xd60d68034824f 0x36741f38ee900c5) (w 0x18c03d8b2280c7 0x2c22031c68b07ce 0x373c612413b8292 0x113c11788f516de)) (q (w 0xd601a89268293 0xe8c1bf8f150849 0x2dba0a8c8a70836 0xfc097869f0466) (w 0x123c1f381f903fe 0x113c33085e71bba 0x150a01fc25f0126 0x27b41f284890e3a))) (q (q (w 0x113c015846d00ae 0x8846c8801504be 0x40c24d402b8cc2 0x39f41db80171ca2) (w 0x97c5948ae51e02 0x4be6058bfc802f 0x97c46d81190065 0x466035848c8067)) (q (w 0x1a3c622837f0329 0x122a0aacc770916 0x55412f868f0aba 0x55e2848df882ab) (w 0x534147814f0115 0x4404d414f851e 0x332008c261127a 0x100c3d6893b129e))))) (q (q (q (q (w 0x229c1d180110cc6 0x49c160806b0442 0x13e455780b500a2 0x21a008c15509ee) (w 0x198c3d789790956 0x229c1c683a30016 0x1ac110812d00b2 0x49c0088d9d0582)) (q (w 0x55427b8aaf00a2 0x35042028efc8017 0x4629f8d6716aa 0x8dc00480cb0289) (w 0x2c2c0e6809b021a 0x20c48b400984c2 0x6445383a30022 0x1dc160806b025a))) (q (q (w 0x2c15d84f709f2 0xb02008c155155e 0x2c2ee801102a2 0x2e0aa8aaf09ee) (w 0x4634581410d1d 0x15ec08f401980da 0x1b61dd8075035a 0x216c03681a7012d)) (q (w 0x1b60058051024e 0x55a03ac1ad075d 0x49c724807512de 0x2d4244806d00a2) (w 0x27b200cc00b0032 0x2f3c061405780ae 0x64247406d8192 0xedc08080da8107)))) (q (q (q (w 0x39f424e849b1ca2 0x3144147814f029a 0x2d45578491073a 0x6600580190106) (w 0x2b84201408398ee 0x265c4a74087868a 0xf4c493885b1546 0x12441c6839d010e)) (q (w 0x20c05a8aaf029a 0x12fc65e837b026e 0x6403582210152 0x115423940198016) (w 0x18a041c0d308a6 0x2c345868f007e 0x31201fc0191b3a 0x198400682610106))) (q (q (w 0x18e02d81ad1dd2 0x198400a81ad00ad 0x15e6ce825f1b22 0x12dc23b84750d91) (w 0x51c386875506ea 0x1c2408985490a8e 0x9c43d7800d12f2 0x22414486630316)) (q (w 0x361c28285b90406 0x11b4033866104fa 0x18c551844f000e 0x13dc24481dd00ae) (w 0x11ec01f84d3155e 0xf1c028812704e6 0x646ce805b0016 0x179c628814e800f)))))) (w 0x1a3c24983a1073a 0x18e033814e80af 0x36740058057155e 0x3c0070032))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,567654464948785534241815476311057653547032),(2,69521093814615522114027669),(3,76473192126221878308544664),(4,23204159864966949872548842793901720393385034023003),(5,1139527817136406709),(6,959373385405841557),(7,17114734827),(8,1144053408338509980),(9,9335133493864758345900),(11,5152313935528704726266687691915355),(12,9372085528807333134517),(13,92367500042293),(14,224855228514332),(17,9335043392732803735700),(19,229256563482677),(20,4036884102509738602490587085209888001314062375),(21,2843671722769300368126044589796087618814230701),(22,959366238378991769),(25,9408979018055740219573),(26,571996912549327119500671598765),(27,72846562340409222574235817),(28,7158160957198522597524),(29,132506654941337),(30,38091613112303468879838015128378790213469920968748),(31,76473192157760819998138520),(32,15772475575),(33,7158192487895150117023),(34,1148556459149582519),(35,106664641708181),(36,208922913775707),(37,106664641708183),(38,563016481123295288),(39,959377784794734771),(40,120),(41,12215058489),(42,116560514850937),(44,131957033337000),(45,2089050),(46,17249042672),(47,1040456320774742169),(48,139654084739197),(49,527423212194803158587442135188),(50,104465887043737),(51,959377233763803315),(54,1053963272305459290),(55,9297969753449839820898),(56,17249059068),(57,9335106464570412580954),(58,8892371092153405186197),(59,17249059056),(60,13423149096),(61,101717040758936),(62,1603413424443506756),(63,127558852591769),(64,855784546662342809),(69,55012803315553413828378772),(71,12080586809),(72,127005875314841),(73,139102516781257),(74,16912679036),(75,572023680512254008),(76,130857387450534),(77,842272647731691668),(78,60755865127073550221623444),(79,1144041864204927177),(80,5192893617573557370566395716550824),(81,115463853326546462927396911),(82,140754603040955),(83,129206375243866),(84,959377233696678041),(85,129206240960602),(86,14966702170),(87,1058467972988395610),(88,633898146676459639962121027752),(89,2605517822834954946840016541699012247391963693459031031847),(90,139103053717594),(91,102815008776282),(92,102814874558554),(93,121510330343514),(94,1148550411634417830),(95,121510330736730),(96,873801142919979098),(97,122060555894874),(98,1040448625468580035),(99,837756402579759195),(100,120959836307546),(101,927853687049044059),(103,762596454446163486473525157912),(104,1053911040402358328),(105,1053955576194228315),(106,64382089120556378225967257),(109,1144036914724323419),(110,1135028615823720539),(111,71032251039593113505308834),(113,8670929080880995778709),(114,100617462079641),(115,107213927809189),(117,140204713058487),(118,208924324012157),(119,72846340961471986327167134),(121,1072088416587109031195374403619),(123,1148518521971687575),(124,1148550404520222776),(125,631425893375343207603510894754),(126,77078356124919825146912955),(127,1062978720179544154),(129,1004404981955256411),(131,16108044397),(132,14295400541),(133,1085495069049077913),(135,1071984270166532259),(136,229263878889563),(138,1071986469458436186),(139,72846562344939210748944474),(140,8117526771866264838297),(141,8117477221823526699098),(142,8670992148869508694197),(144,126034132481866612198375459),(145,1035923583082487973),(146,631425893301556236807036289225),(148,200),(149,140203236335785),(151,9335110968170039967925),(154,1135028614817284268),(156,15237474504785585840163),(157,1139527816398151832),(159,1044962119291134120),(164,631421964218702371336851177645),(175,127007083274393),(180,1139527817203384482),(183,181974409265182),(184,8523418196279563821224),(196,7859218301742057169049),(198,1040448074437304441),(210,1612347497383387183),(223,72846340961487381234901150),(229,9335115480016541622435),(232,92369178271801),(239,275403362832066760837184323448685361324166206487625762),(240,127008828022935),(248,107605761603952953134563373),(249,100067035119783),(261,1085496718316355754),(263,115463336817676664395079716),(265,76169337240741745947525269),(267,139650057699387),(272,959370087005331609),(274,959377233696596121),(298,1787965339506991138),(314,126035128889809657284673589),(315,129208119910581),(319,1486240109874995269),(344,1144041310287544441),(349,1153060608600088757),(352,1638552),(355,544964695325745172),(357,1153060608600088763),(369,131954818097264),(370,1630372891680661578),(375,208922913775708),(377,15385413319322950934635),(384,128657088520298),(399,13020618931),(407,112162871140533),(408,1022576859644940531926141714486),(410,130857454854339),(434,110513200898201),(436,9334971342286396809370),(446,9408897935667778568371),(455,1058470170266607778),(458,1603340848153141321),(460,881511234578519723293373120548),(471,132506655146185),(476,959367338091905177),(484,208915598319661),(487,581901339115189962309044076697),(488,8458710699116307488826641302667292),(489,106663500783767),(504,13355929156956256428111),(505,1148518522240098343),(521,9408911463508419764407),(524,229256563843149),(530,17114382510),(537,11363739314099469885459),(544,68623971425746554798507030023783464990),(548,14027415752),(551,17114456265),(564,138554573168797),(572,626469599635634616806730596539),(577,208922914562173),(578,1711436585461260333),(610,1148528418180472985),(614,571996610686721521227194974366),(623,1711436583984865309),(633,900812289283104805),(641,127008827957397),(650,129208119943349),(658,6368941558291520307449680810426386),(666,1878057675569782834),(678,208915598368797),(685,9335047913926093742274),(687,1638521),(721,15772115107),(739,3416427),(743,1720444884228071486),(751,140203773485214),(756,1135023666544484406),(768,14094924830806597451855),(783,1040442027056324760),(802,139654890127590),(811,1148550411634622665),(834,77380144857964063674138800),(863,213859441066002),(870,224855362748446),(873,3481897),(876,25502392397),(877,213310356422684),(879,217708402933788),(881,222656205258780),(885,217708537167902),(887,115463853326546462927396895),(889,3252501),(895,1603343596931948585),(899,3416379),(900,3416411),(904,3252519),(919,132506654941367),(928,229254751731762),(931,9372081028500267327595),(936,1085496718383702182),(937,3252549),(942,1603410121479561269),(954,1058449279075770522),(958,7859218306139835039896),(966,995364245246672952),(975,3481969),(984,563016481458847800),(989,1486237360290619461),(1001,1612350796187099174),(1004,140201222848665),(1009,98966449619093),(1016,1040456320774586519),(1025,129208120000699),(1029,102266796671027),(1037,110514006319257),(1045,140754603065503),(1052,109417084915129651878133802),(1082,1058453127299514548),(1107,117111143178393),(1112,8781690634857973596329),(1113,215509513912350),(1116,15503966409),(1121,3383607),(1123,1071985919434211494),(1127,216059135492124),(1133,15772475570),(1135,1144036913717919918),(1141,3481959),(1143,544968543952085028),(1146,140201558532283),(1147,3320792278522405650501),(1167,17114652855),(1171,15503794326),(1175,195719982514212),(1179,855786745484386458),(1181,3383679),(1182,918837140468826260),(1191,210015244476478),(1194,3416445),(1195,1153061708514517182),(1199,1720507014755377246),(1207,25703686200),(1209,120960574922953),(1212,3416421),(1213,572023680512278584),(1214,3416373),(1217,113262516822174),(1220,140754603008207),(1226,100065961246871),(1246,4686036005156035461182),(1248,113261980008599),(1249,1071985919501590729),(1250,27918278712),(1251,1085495069049110735),(1252,7748648061243099940566988172492855),(1254,218259165700130),(1261,1139543212782493909),(1262,1153060609002741948),(1266,195720653922372),(1272,1612358492768493606),(1286,9297996781647626756220),(1288,1071983718196240547),(1290,1720444884228071518),(1296,1612349146650828835),(1318,563016481123303480),(1332,14295793685),(1347,196828621234246),(1352,15168135351),(1358,112712626946228),(1361,15705358435),(1367,139103053717676),(1376,1245305),(1380,107606351922296704683540516),(1381,196819964190758),(1387,563016481458839608),(1394,1058463023441027221),(1395,1720444883825385566),(1396,1720444883825385563),(1397,208915598770267),(1405,14228717689),(1407,210015244214303),(1411,208915598319645),(1412,139101912670389),(1414,132507057873052),(1428,15772180658),(1431,15772065955),(1444,1720477324451766366),(1454,89464975092337560468619289),(1457,9297996782744386895935),(1469,229255087276082),(1475,208915598368813),(1485,990909029500248243),(1490,27506124907062259125338139),(1493,855785096552530073),(1497,14899667097),(1502,127007083389081),(1507,77380144857966262831407275),(1508,1736825),(1515,1603340845535633449),(1528,210015244656719),(1534,1139539913106489500),(1539,15772082339),(1558,100066833408057),(1574,544997684500004920),(1576,13020602547),(1582,1085498367583789209),(1595,120960574726297),(1597,208923316428892),(1598,124808261599429),(1623,132506923622601),(1624,1720571878760570927),(1629,855785096552456355),(1630,7859159751647963676825),(1640,810737553594581141),(1641,100617462005913),(1650,14899470489),(1658,1736856),(1664,837761893560393765),(1668,8523355142587386716296),(1676,106663500832919),(1696,9335124487216131555484),(1698,130857387475107),(1715,132507192090782),(1721,1148557009375371451),(1722,139101912670395),(1725,563016479982190648),(1727,208915598811227),(1742,1148557009375371445),(1749,855784546662473897),(1752,1040432131384615062),(1753,1040435979809628329),(1760,9445818463005819003055),(1763,127008828367031),(1774,140201558532279),(1775,7010587004609718722710),(1779,14094370921041806483550),(1780,15704498285),(1788,1720503715952058462),(1795,1720477324451766382),(1808,13135216819544397938756),(1812,102265185853589),(1819,1062978719843868847),(1825,138554573144173),(1832,7158138430403755819156),(1852,9298212981914779746415),(1854,106664910143639),(1878,196825936879654),(1882,10182981076687983411221),(1887,138551887888505),(1897,846777347407683748),(1906,131951596871792),(1908,15503630499),(1920,129205905408183),(1921,114856808138313647308800092),(1930,9408902456310104449197),(1934,126452360929387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2441140 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xfc55784f70055 0x3674005800704be 0x8c2f340078032 0x2a403581190d1e) (w 0x198401a85428047 0x2abc0a68491073a 0x1ac0548cbd0046 0x2c00c8d9d000e)) (q (w 0x198200cc12f000f 0x3429f802380ce 0xaec33f81cb0016 0x2c03180070032) (w 0x2a015c019155e 0x72c27c80b5002e 0x1c01582bb0cfe 0x19fc01580330032))) (q (q (w 0x5e00382bb0032 0x31c24f80f50139 0xe741e98e510206 0x1dc0a684910012) (w 0x2d455784f909ee 0xa3c11082bb0032 0x2c054800700d6 0x32c78a4009802e)) (q (w 0x12441ce844f0fb2 0x6455784f70cfe 0x5c035800900b6 0x1e00580070576) (w 0x2c2427b8c770276 0x1f8c0364007800e 0x1dd400f81688013 0x33440b4400b97fa)))) (q (q (q (w 0x1f8c00580e10666 0x2dc6b3400b891e 0x29c0648017822e 0xae01780da8033) (w 0x175434780191ae9 0x6605a82cb00ee 0x123c6ba80690021 0x24247401192e6)) (q (w 0x2d400c80110916 0xda2004c129000e 0x249c62e853b132a 0x24c6fc895f075e) (w 0xbe3f889268033 0xbc2a1881b0ef9 0xc440998169003e 0x1c00c82671522))) (q (q (w 0x2a00cc0931aea 0x17ac00c84790022 0x1c4a78695068a 0x142409480931aea) (w 0x1c047896f0012 0x312004c85b00a2 0x236c18f800b8156 0x38a467287e28023)) (q (w 0x123c00480070186 0x377c0024019816a 0x2e6c0088c07092e 0x1a645a483451e02) (w 0x122c1ce848f00e6 0x25bc0568505016a 0x4a4003808f0012 0x5468440058032))))) (q (q (q (q (w 0x284445880db1cfa 0xeec5de8dc7011a 0x2b02008c9271172 0x85c4b78b4906ca) (w 0x23c0028509106e 0x1440048129000e 0x13c0a4400590b6 0x35cc02d801301a6)) (q (w 0x260498d75089e 0x177c24c83b30085 0xb2c07e85a30d3e 0x113c6ba88f50012) (w 0x144002855f0126 0x212c0af87dc8013 0x198c3d789790eba 0x203c25584af10aa))) (q (q (w 0x276c6e04013811e 0x2641d1846b0916 0xd9c54e8983017a 0x18444ee89891056) (w 0x1448f86b112ae 0x1c0098009000e 0x8422880ca8027 0x4c46a28d410b6e)) (q (w 0x236c29c861b00b6 0x12442ad848e802b 0x54023804b124e 0x1443a85390cc2) (w 0x247c00980070012 0xeac5434013800a 0x1984098837d0b6e 0x16c04980cb0a82)))) (q (q (q (w 0x34640184015889e 0x17740928f150936 0x113c00a80cb02d2 0x77a00ac05b0126) (w 0x157c083807d078e 0x214c428852b10aa 0x11dc5d285248033 0xfc42e0803c8043)) (q (w 0xc6c01085070bf6 0x69400c86b113ba 0x208c23d885301e6 0x171c38487070f6e) (w 0x14ac3a0805b0a6a 0x1ed4475879f106e 0x1ebc4bc897d03e2 0x203c004880b0cc6))) (q (q (w 0x2144003808f000a 0x542af40198026 0x1ed4475801910ea 0x2400288510cc6) (w 0x660098007011e 0x3ec1d986230849 0x2ca00acc07002a 0x41c03e87d3078e)) (q (w 0x214429588530abe 0x8642a88eb0f3e 0x7c401080150abd 0x25f438485c711d6) (w 0x1ebc3da80eb12f2 0x20dc42882510cc6 0x203c02d847b0032 0x1c0478009000a)))))) (q (q (q (q (q (w 0x90434240058026 0x160028050800f 0x452004c25304a9 0xeec46340138bd6) (w 0x663dd82e4802b 0x2792002c0051791 0x662e389790032 0x1282002c00500a1)) (q (w 0x334c042815b1d5a 0x8407280ac8043 0xbe5e480508043 0x2064443824f16f5) (w 0x14e404f4033905e 0x15ec4e140358af6 0x30c05b8030807b 0x12ac47b4031815e))) (q (q (w 0xb946268bf10a12 0x1ebc2e38801142a 0xfe33187ad1276 0x334a018c0ad0061) (w 0x2bea021c0e50246 0x5a023ccf50076 0x33d200bc0b9161a 0x2d741cc404b8076)) (q (w 0x5ac00180cf0a62 0x50c107823b0326 0x273428884408007 0x1bbc0ae86731166) (w 0x50c001819311de 0x1ed4369897d12f2 0x16fc3d688c31276 0x1b7c3a98713119e)))) (q (q (q (w 0x174437187290476 0x198c3d7895509be 0x1442c404f8ba6 0xc051804e80af) (w 0x1b4c4be89790fee 0x1eb4461893b0f6a 0x1d4c37187290e26 0x1ebc4aa84df0dbe)) (q (w 0x153c2e985d10cc6 0x203c017847b00ae 0xc02680568007 0x140c084400390b6) (w 0x32bc1d7892705de 0x13422485ae809b 0x16e429c86090c96 0x15d40388aeb0092))) (q (q (w 0xbc3d7895510aa 0xe00280570006 0x198a024c15f1dc9 0x13cc56440038006) (w 0x12ac3a98ac8809f 0xca403c86df0286 0xf2433b804d0db2 0x198c3d7897912aa)) (q (w 0x3bc056406388f6 0x22e41dd892703c2 0x252034c575075e 0x3afa036c0050076) (w 0x282036c06d000a 0x2c42b98449178e 0x14e430485b10b5e 0x1b403185b91bd2))))) (q (q (q (q (w 0x14017880f00e2 0x1854003406390aa 0x1fc08583c3015a 0x1c403485750582) (w 0xe00280630006 0x18c001804905c5 0x41401584cc8007 0x3afc45c89270022)) (q (w 0x14e42848a0d1bce 0xf475f4007800a 0x1d1c49d8893000e 0x198c04b87ad0bd6) (w 0x140018633005e 0x5ba003c00315ae 0x85421f827f01e2 0x20e41728a150b9e))) (q (q (w 0x1431988931c42 0xbc00588028023 0x171c3d6893b0022 0x1c33187af12f2) (w 0x3afc0028003141a 0xd475f402b800a 0x171c49d80110056 0x198c3d787ad12f2)) (q (w 0x4600280070006 0xfc0a184ab1591 0x1d4c33187af12f2 0xbbc58384e70dbe) (w 0x18cc017847b1c86 0x198c3d78955090a 0x1440780030022 0x2b244018d008057)))) (q (q (q (w 0xbc23d83c70016 0x1ebc4bc89550db2 0x12ac027400b8cc6 0xca436f87530016) (w 0x11ec2e486d90cee 0x25e400d8007005e 0x198c3d78955090a 0xac40780030022)) (q (w 0x1d9400c88528017 0x24ec2428bf1003a 0x1ebc3d684e912aa 0x663d8866309ce) (w 0x2c00c80350abd 0x203c00180070022 0x3b442a400390b6 0xc33187af12aa))) (q (q (w 0x5402c400780ae 0x16c448f81f30ad2 0x186c29c86330b72 0x203c40386ff1126) (w 0xb1a005c00512f2 0x2f5c32c838d14d2 0xbc403800b00de 0x1ebc4bc8003101e)) (q (w 0x2e00280070cc6 0x12bc3f6815f1d7d 0x25546bf800b000a 0x16c00386630f5e) (w 0x7b42a440038006 0x9d2003c5d30cee 0x27c2005c0330b92 0x224c73c8ae90052))))))) (q (q (q (q (q (q (w 0x1bac38886cd0eca 0x46002888b0c02 0x24bc21983770d7d 0xcc200ac1430272) (w 0x5475a401989b2 0x12ea00ac65b058e 0x6e23a84d907ee 0xa62e884e71499)) (q (w 0x5c1b882130071 0x99c3a080190012 0x1401388371046 0x24dc09a80308013) (w 0x1fdc00b80370626 0x99c00480150036 0xd1407481c11bce 0x214c41b88230bd6))) (q (q (w 0x143c4bd869915ce 0x32c4300870912fa 0xf4437786db004e 0x230c49d87b511d6) (w 0x1c8c36f86f30f5a 0x106400e87650dc6 0x25542958979000e 0x2600286630f5e)) (q (w 0x198c3d78955160d 0x5423d8008802b 0x216c407800510b2 0x19140018851005e) (w 0x2162004c0050006 0x16c33187af0222 0x560028009001e 0x17ac2ef83f31595)))) (q (q (q (w 0x70200bc2670826 0x288414a8121043a 0x196c4e6813d02ca 0x1c8c00b800b105e) (w 0x19e436f86e30636 0x13640148d7f1e06 0x1eb446187b511d6 0x14ac4bc8007004e)) (q (w 0x198c3d7895509be 0x4442c7880f00b6 0x198c3d7800900b6 0x1442c8003002a) (w 0x221c00780d08017 0x2c44584d90f62 0x14001800900b6 0x2600288468007))) (q (q (w 0x2282005c0050681 0x144454015800a 0x660028876802f 0x17200dc0050fd9) (w 0x14419401d800a 0xa60028070804f 0x17a2015c00516c5 0x14234402f800a)) (q (w 0xce00280448063 0x142002c00501b9 0xf42001c08f0006 0xd64aa854d15fe) (w 0x2a001c00300a1 0x39f406f8e5101ae 0x19846038ae5023a 0xc166825f1652))))) (q (q (q (q (w 0x225400380348017 0x25544bc82f3110a 0x2142003caa30006 0x860018ac10042) (w 0x1c001814b01c5 0x35ec18d8ed30516 0xb3412f8021106e 0x1eb449d87b511d6)) (q (w 0x1e00186630f5e 0x8600180430771 0x42003c0071582 0x171c149818b0016) (w 0x2bfc3da88eb0f5e 0x2433187ad1276 0x12bc00d400b802a 0x24ec658800b0042))) (q (q (w 0x198c3da87ad11d6 0x1c00b80150a56 0x1ed44758034800f 0x25545c387ad1276) (w 0x214442d86630f5e 0x12bc000400b906e 0x24ec461869715fe 0xac33187af0f5a)) (q (w 0x2c0048015004e 0x129400c4001800e 0x3e4000c0010016 0x262628002800f) (w 0x31ea003c00700ad 0x198c3d7895509b2 0x4008c05b0017 0x1cbc000c057000e)))) (q (q (q (w 0x24ec5a482b0800f 0x187c28287bd0116 0x1d4026803b00ce 0xc00080071172) (w 0x540238000802b 0x4ac03d8170802b 0x5400086570076 0x40258003000e)) (q (w 0x97c6e38660800f 0x8c00ac0010006 0x5e00180010a72 0x230c63d89c9005d) (w 0x1ebc3d689551276 0x1c42d88370cc6 0xeec00b8539002a 0x25bc4af40158002))) (q (q (w 0x1c00088b90a0a 0x1c008885b002a 0x15d40f9820a800f 0xe3c04c83350156) (w 0x182429c8041165e 0x1982008c0010006 0x270200ac059027e 0x14e46d98db11c6e)) (q (w 0x4c70340178006 0x14e4774885b071e 0x3fc00b800300b6 0x198c3d6893b0002) (w 0x4c00a80028027 0x4400380010a72 0xe3c055811a8027 0xc29c8ee90cc2)))))) (q (q (q (q (q (w 0x31ec009803109a6 0x4433187af12aa 0x7cc04c40118002 0x3ba413b85b1071e) (w 0xb02009c0030a72 0x66c1464015800e 0x1a14628800d033e 0x1d4408783350052)) (q (w 0x182429c8575138e 0x4a006c003001e 0x343048aeb0b72 0x1ebc4aa8001000e) (w 0x1c57d80110cc6 0x400580108003 0x134c63b80148003 0xc0008de9149a))) (q (q (w 0x212c1ca884c8017 0x27146f4897910a6 0x15c00080070016 0x1e01680028003) (w 0x154001825f1582 0x19446f8bb28017 0xc00081d101ca 0x894094400b8016)) (q (w 0xc0008053185a 0x2f22005c00b1792 0x360948003044a 0x30b412f82b701a9) (w 0x46001800d0002 0x30b4008800915f5 0x260058001001a 0x32ec6d580f7055d)))) (q (q (q (w 0xc12f844f1bba 0x14c0e882b70016 0x2416080010012 0x413080068003) (w 0x30404d40098006 0xe74012893d029a 0x31dc24880bb017e 0x202005c00300d6)) (q (w 0x2f22008c1bf06b6 0x2005c0010016 0x4e00182cf0312 0x37a41808f1d1379) (w 0x9845d583cf068a 0x136400182cf0002 0x15cc02f8010802b 0xc0008013002a))) (q (q (w 0x3643ba81528023 0xcbc002893d003e 0x229c26983a105de 0x2554001806b091e) (w 0x30b400086630f5e 0x340058bc90022 0x31f4330400b90b6 0x9842478491017e)) (q (w 0x2c03580030002 0x460058afb0006 0x24f41d1801f01cd 0x123c453842d000a) (w 0x2c001806b0002 0x2c57d8011001a 0x30b43c6400580ae 0x41308007091e))))) (q (q (q (w 0x2f24005c00300d6 0x3c6f480010066 0xa002c057000a 0x984001400d865a) (w 0x460358002801f 0xa009ccd30005 0x88400140158772 0xe28a8002802f)) (q (w 0x2c08380a500c1 0x400780070042 0x165e48005003a 0x4c048817d02a5) (w 0x1400b800d002a 0x1e002818d0002 0x4424780030905 0x433187af12aa))) (w 0x1c0048c2d000a 0x14456080571792 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h32 h44 h48 h50 h52 h58 h59 h61 h64 h96 h105 h107 h112 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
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
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4043,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1100 70),Z1886,Z2823⟩,⟨⟨Z506,Z4138,Z506,Z506⟩,Z1298,Z2126,Z3199⟩,⟨(R u71 Z727 71),Z1457,(R Z2379 u112 112),Z3470⟩,⟨(R Z945 u67 67),(R u65 Z1673 65),Z2692,Z3784⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4063,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1142 71),(R u70 Z1938 70),Z2846⟩,⟨⟨(R Z577 u108 108),Z4167,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1353,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3246⟩,⟨Z814,Z1488,(R Z2432 u112 112),Z3522⟩,⟨Z985,Z1730,Z2730,Z3830⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4085,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1196,(R u7 Z1974 7),Z2896⟩,⟨Z625,Z1384,Z2304,Z3318⟩,⟨(R u50 Z858 50),(R Z1531 u96 96),(R u121 Z2532 121),Z3591⟩,⟨(R Z1028 u5 5),(R u107 Z1786 107),(R u50 Z2759 50),Z3875⟩⟩,⟨⟨⟨Z451,Z4107,Z451,Z451⟩,(R u121 Z1249 121),(R u48 Z2019 48),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u70 Z676 70),(R Z1422 u96 96),(R u48 Z2340 48),Z3376⟩,⟨Z905,Z1576,Z2633,Z3661⟩,⟨(R u6 Z1063 6),(R Z1846 u108 108),Z2794,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4047,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1110,Z1895,Z2833⟩,⟨⟨(R u107 Z513 107),Z4155,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1317 u122 122),Z2161,(R (R Z3206 u122 122) u125 125)⟩,⟨Z739,Z1465,(R u48 Z2385 48),Z3486⟩,⟨(R Z950 u67 67),(R u65 Z1685 65),(R Z2696 u114 114),Z3792⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4068,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1150 71),(R u70 Z1946 70),Z2853⟩,⟨Z584,Z1362,(R u44 Z2237 44),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u65 Z828 65),Z1500,Z2488,Z3550⟩,⟨Z993,(R (R Z1745 u66 66) u114 114),Z2738,Z3839⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4089,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1214 u72 72) u96 96),(R u71 Z1988 71),Z2903⟩,⟨(R Z631 u69 69),Z1391,(R (R Z2323 u105 105) u125 125),Z3325⟩,⟨Z872,Z1546,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3611⟩,⟨Z1035,Z1800,(R u50 Z2764 50),Z3880⟩⟩,⟨⟨⟨Z460,Z4111,Z460,Z460⟩,(R u121 Z1257 121),Z2049,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u7 Z700 7),(R Z1427 u96 96),(R u48 Z2345 48),Z3384⟩,⟨(R Z919 u3 3),(R Z1582 u96 96),(R Z2642 u123 123),Z3703⟩,⟨(R u6 Z1071 6),(R Z1850 u108 108),(R Z2805 u114 114),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4051,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1120 7),Z1905,Z2837⟩,⟨⟨Z527,Z4159,Z527,Z527⟩,(R Z1321 u122 122),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3211⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z1476 u125 125),Z2396,Z3501⟩,⟨Z956,(R u50 Z1701 50),Z2707,Z3806⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4074,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1156 71),(R u70 Z1951 70),Z2857⟩,⟨(R Z602 u5 5),(R Z1372 u123 123),Z2276,Z3292⟩,⟨(R u65 Z835 65),Z1514,(R u57 (R u50 Z2497 50) 57),Z3568⟩,⟨Z998,Z1773,(R Z2748 u125 125),Z3860⟩⟩,⟨⟨⟨Z421,(R (R Z4096 u32 32) u96 96),Z421,Z421⟩,(R u57 Z1223 57),(R u71 Z1997 71),Z2909⟩,⟨(R u6 Z651 6),Z1405,(R (R Z2328 u105 105) u125 125),Z3333⟩,⟨(R Z892 u66 66),Z1552,(R (R Z2615 u52 52) u59 59),Z3633⟩,⟨Z1043,Z1826,(R u50 Z2770 50),Z3884⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4118,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1263,(R u57 Z2072 57),Z3158⟩,⟨(R u7 Z706 7),Z1434,Z2362,Z3390⟩,⟨Z928,Z1640,Z2678,Z3756⟩,⟨(R u6 Z1077 6),Z1866,Z2811,Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4059,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),(R u6 Z1923 6),Z2841⟩,⟨⟨Z561,Z4163,Z561,Z561⟩,(R Z1346 u59 59),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z800 1),(R Z1480 u125 125),Z2422,Z3512⟩,⟨(R Z977 u52 52),(R Z1715 u2 2),(R Z2722 u61 61),Z3826⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4078,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1184 u8 8) u32 32),(R u7 Z1965 7),(R (R Z2884 u52 52) u64 64)⟩,⟨Z616,Z1377,(R Z2299 u61 61),(R (R Z3314 u96 96) u112 112)⟩,⟨Z847,Z1526,(R u121 Z2525 121),Z3575⟩,⟨Z1004,Z1778,Z2753,Z3866⟩⟩,⟨⟨⟨Z437,(R (R Z4100 u32 32) u96 96),Z437,Z437⟩,(R u57 Z1232 57),(R u71 Z2003 71),(R u57 Z2927 57)⟩,⟨(R u70 Z668 70),Z1415,(R u48 Z2332 48),Z3353⟩,⟨(R (R Z897 u66 66) u114 114),Z1571,Z2623,Z3642⟩,⟨(R Z1053 u69 69),Z1835,Z2783,Z4017⟩⟩,⟨⟨⟨Z480,Z4122,Z480,Z480⟩,(R Z1292 u58 58),(R Z2086 u43 43),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z720 71),(R Z1453 u61 61),Z2374,Z3443⟩,⟨Z935,(R u1 Z1653 1),Z2682,Z3776⟩,⟨(R u70 Z1093 70),Z1880,Z2817,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4044,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1102 70),Z1889,Z2824⟩,⟨⟨(R u107 Z507 107),Z4139,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1301,(R u44 Z2128 44),Z3200⟩,⟨(R u71 Z729 71),Z1459,(R Z2381 u112 112),Z3472⟩,⟨(R Z947 u67 67),(R u65 Z1676 65),Z2693,Z3786⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4064 u32 32) u96 96),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1144 71),(R u70 Z1940 70),Z2847⟩,⟨(R Z578 u108 108),Z1354,(R u48 (R u44 Z2234 44) 48),Z3247⟩,⟨(R u65 Z821 65),Z1490,(R u48 (R u44 Z2436 44) 48),Z3524⟩,⟨Z987,(R (R Z1742 u66 66) u114 114),Z2732,Z3833⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4086,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1202,(R u7 Z1976 7),Z2897⟩,⟨(R Z627 u69 69),Z1385,Z2306,Z3319⟩,⟨(R u50 Z860 50),(R Z1533 u96 96),(R Z2537 u114 114),Z3593⟩,⟨Z1031,(R u107 Z1789 107),(R u50 Z2760 50),Z3876⟩⟩,⟨⟨⟨Z454,Z4108,Z454,Z454⟩,(R u121 Z1251 121),(R u48 Z2025 48),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u70 Z677 70),(R Z1423 u96 96),(R u48 Z2341 48),Z3378⟩,⟨Z907,Z1578,Z2636,Z3663⟩,⟨(R u6 Z1065 6),(R Z1847 u108 108),(R Z2800 u114 114),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4048,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1113 7),(R Z1900 u69 69),Z2834⟩,⟨⟨(R u107 Z516 107),Z4156,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1318 u122 122),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u48 Z746 48),Z1466,(R u48 Z2386 48),Z3488⟩,⟨Z951,(R Z1687 u105 105),(R Z2697 u114 114),Z3801⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4071,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),(R u70 Z1947 70),Z2854⟩,⟨Z590,Z1365,(R u48 (R u44 Z2240 44) 48),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z830 65),(R Z1505 u32 32),(R u57 (R u50 Z2490 50) 57),Z3563⟩,⟨Z994,Z1746,Z2739,Z3854⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z4090 u32 32) u96 96),(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1215 u72 72) u96 96),(R u71 Z1991 71),Z2906⟩,⟨Z633,Z1395,(R (R Z2325 u105 105) u125 125),Z3327⟩,⟨Z873,Z1547,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3613⟩,⟨Z1037,(R u44 Z1801 44),(R u50 Z2765 50),Z3881⟩⟩,⟨⟨⟨Z463,Z4112,Z463,Z463⟩,(R u121 Z1258 121),(R (R Z2059 u72 72) u112 112),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u7 Z701 7),Z1428,Z2348,Z3385⟩,⟨(R Z924 u3 3),(R Z1583 u96 96),(R Z2644 u123 123),Z3710⟩,⟨(R u6 Z1073 6),(R Z1851 u108 108),Z2806,Z4029⟩⟩⟩,⟨⟨⟨⟨Z187,Z4052,Z187,Z187⟩,(R u7 Z1122 7),(R u6 Z1909 6),Z2838⟩,⟨⟨(R u44 Z543 44),Z4160,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1322,(R (R Z2168 u105 105) u122 122),Z3231⟩,⟨Z792,(R Z1477 u125 125),(R u107 Z2419 107),Z3505⟩,⟨(R Z973 u52 52),(R u50 Z1705 50),Z2710,Z3818⟩⟩,⟨⟨⟨Z368,Z4075,Z368,Z368⟩,Z1158,Z1952,Z2859⟩,⟨Z610,(R Z1373 u123 123),Z2283,Z3295⟩,⟨(R u65 Z837 65),Z1516,(R u57 Z2499 57),Z3570⟩,⟨Z1000,(R u107 Z1774 107),(R Z2750 u125 125),Z3861⟩⟩,⟨⟨⟨Z424,(R (R Z4097 u32 32) u96 96),Z424,Z424⟩,(R u57 Z1225 57),(R u71 Z1999 71),Z2910⟩,⟨(R u6 Z653 6),Z1409,Z2329,Z3335⟩,⟨(R (R Z894 u66 66) u114 114),Z1553,(R (R Z2616 u52 52) u59 59),Z3635⟩,⟨Z1045,Z1828,(R u50 Z2771 50),Z3885⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4119,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1269,(R u57 Z2074 57),Z3178⟩,⟨Z709,Z1439,Z2363,Z3415⟩,⟨Z929,(R u1 Z1644 1),Z2679,Z3762⟩,⟨(R u70 Z1086 70),Z1869,Z2812,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4060,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1129 7),(R u6 Z1924 6),Z2843⟩,⟨⟨Z567,Z4164,Z567,Z567⟩,(R Z1348 u59 59),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z804 1),Z1481,Z2424,Z3515⟩,⟨Z978,Z1720,(R Z2726 u61 61),Z3827⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4079,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1187 u8 8) u32 32),(R u7 Z1967 7),(R (R Z2885 u52 52) u64 64)⟩,⟨Z618,Z1378,(R Z2300 u61 61),(R (R Z3315 u96 96) u112 112)⟩,⟨(R u50 Z849 50),(R Z1528 u96 96),(R u121 Z2528 121),Z3577⟩,⟨Z1022,(R u107 Z1780 107),(R u50 Z2754 50),Z3868⟩⟩,⟨⟨⟨Z440,(R (R Z4101 u32 32) u96 96),Z440,Z440⟩,(R u57 Z1234 57),(R u71 Z2004 71),(R u57 Z2928 57)⟩,⟨(R u70 Z670 70),Z1416,(R u48 Z2333 48),Z3372⟩,⟨Z898,Z1572,Z2624,Z3644⟩,⟨(R Z1055 u69 69),Z1837,Z2787,Z4018⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z4134,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R Z1293 u58 58),Z2117,(R (R Z3182 u61 61) u64 64)⟩,⟨(R u71 Z721 71),(R Z1454 u61 61),(R Z2376 u112 112),Z3445⟩,⟨Z937,(R u1 Z1655 1),Z2683,Z3778⟩,⟨(R u70 Z1095 70),Z1881,Z2818,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4045,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1103 70),Z1890,Z2829⟩,⟨⟨(R u107 Z510 107),Z4153,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1303,(R u44 Z2132 44),Z3204⟩,⟨(R u71 Z730 71),Z1460,Z2382,Z3477⟩,⟨(R Z948 u67 67),(R u65 Z1679 65),(R Z2694 u114 114),Z3787⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4065,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1146 71),(R u70 Z1941 70),Z2849⟩,⟨(R Z579 u108 108),Z1356,(R u48 (R u44 Z2235 44) 48),Z3257⟩,⟨(R u65 Z824 65),Z1491,(R u48 Z2437 48),Z3545⟩,⟨Z991,(R (R Z1743 u66 66) u114 114),Z2733,Z3835⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4087,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1210 u72 72) u96 96),(R u7 Z1977 7),Z2899⟩,⟨(R Z628 u69 69),Z1389,Z2311,Z3320⟩,⟨(R u50 Z863 50),Z1534,(R u50 Z2548 50),Z3598⟩,⟨Z1032,(R Z1795 u67 67),Z2761,Z3877⟩⟩,⟨⟨⟨Z457,Z4109,Z457,Z457⟩,(R u121 Z1252 121),(R u48 Z2028 48),Z3096⟩,⟨(R u70 Z679 70),(R Z1424 u96 96),(R u48 Z2342 48),Z3380⟩,⟨Z913,Z1579,Z2639,Z3670⟩,⟨(R u6 Z1067 6),Z1848,(R Z2801 u114 114),Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4049,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1116 7),(R Z1901 u69 69),Z2835⟩,⟨⟨(R u107 Z519 107),Z4157,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1319 u122 122),(R (R Z2165 u105 105) u108 108),(R Z3208 u125 125)⟩,⟨(R (R Z760 u8 8) u32 32),Z1468,(R u48 Z2390 48),Z3495⟩,⟨Z952,Z1693,(R Z2699 u114 114),Z3803⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4072,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),(R u70 Z1949 70),Z2855⟩,⟨Z596,(R Z1370 u123 123),(R u48 (R u44 Z2241 44) 48),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z832 65),Z1512,(R u57 (R u50 Z2493 50) 57),Z3564⟩,⟨Z996,Z1752,Z2745,Z3858⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z4091 u32 32) u96 96),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1216,(R u71 Z1993 71),Z2907⟩,⟨(R u6 Z638 6),Z1403,(R Z2326 u125 125),Z3328⟩,⟨Z876,Z1549,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3620⟩,⟨Z1039,Z1803,(R u50 Z2766 50),Z3882⟩⟩,⟨⟨⟨Z466,Z4114,Z466,Z466⟩,(R u121 Z1260 121),(R (R Z2061 u72 72) u112 112),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u7 Z703 7),Z1430,Z2360,Z3386⟩,⟨Z925,(R Z1584 u96 96),(R Z2645 u123 123),Z3733⟩,⟨(R u6 Z1074 6),Z1852,Z2807,Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4057,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),(R u6 Z1912 6),Z2839⟩,⟨⟨Z555,Z4161,Z555,Z555⟩,(R Z1344 u59 59),(R (R Z2169 u108 108) u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z795 1),(R Z1478 u125 125),(R u107 Z2420 107),Z3509⟩,⟨(R Z975 u52 52),(R u50 Z1707 50),Z2713,Z3823⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4076,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,Z1958,(R (R Z2880 u52 52) u64 64)⟩,⟨Z612,(R Z1374 u123 123),Z2294,Z3301⟩,⟨Z840,Z1517,(R u57 Z2502 57),Z3572⟩,⟨Z1001,Z1775,(R Z2751 u125 125),Z3862⟩⟩,⟨⟨⟨Z431,(R (R Z4098 u32 32) u96 96),Z431,Z431⟩,(R u57 Z1226 57),(R u71 Z2000 71),Z2911⟩,⟨(R u70 Z664 70),Z1410,(R u48 Z2330 48),Z3339⟩,⟨(R (R Z895 u66 66) u114 114),(R Z1555 u32 32),(R (R Z2618 u52 52) u59 59),Z3639⟩,⟨Z1048,Z1829,Z2781,Z4015⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4120,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1274,(R u57 Z2081 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z714 71),(R Z1450 u61 61),Z2365,Z3417⟩,⟨Z931,(R u1 Z1647 1),Z2680,Z3763⟩,⟨(R u70 Z1089 70),(R Z1874 u5 5),Z2813,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4061,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1130 7),(R u6 Z1925 6),Z2844⟩,⟨⟨(R Z575 u108 108),Z4165,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1350,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u1 Z806 1),Z1486,(R u107 Z2425 107),Z3517⟩,⟨Z981,Z1721,Z2727,Z3828⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4081,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1190,(R u7 Z1971 7),Z2890⟩,⟨Z619,Z1379,(R Z2301 u61 61),(R (R Z3316 u96 96) u112 112)⟩,⟨(R u50 Z854 50),(R Z1529 u96 96),(R u121 Z2529 121),Z3579⟩,⟨(R Z1025 u5 5),(R u107 Z1783 107),Z2755,Z3873⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4102,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1235 57),Z2005,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u70 Z673 70),Z1417,Z2335,Z3373⟩,⟨Z900,Z1573,Z2626,Z3645⟩,⟨Z1057,Z1838,Z2788,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨⟨Z503,Z4136,Z503,Z503⟩,(R Z1294 u58 58),(R u44 Z2121 44),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u71 Z723 71),Z1455,(R Z2377 u112 112),Z3446⟩,⟨Z939,(R u1 Z1659 1),Z2690,Z3780⟩,⟨(R u70 Z1097 70),Z1883,Z2819,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1105,Z1892,Z2830⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,Z1307,(R Z2142 u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z732 71),Z1462,(R u48 Z2384 48),Z3479⟩,⟨(R Z949 u67 67),(R u65 Z1682 65),(R Z2695 u114 114),Z3789⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4066,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1148 71),(R u70 Z1944 70),Z2850⟩,⟨Z580,Z1360,(R u48 (R u44 Z2236 44) 48),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u65 Z826 65),Z1499,(R (R u48 Z2459 48) u64 64),Z3546⟩,⟨Z992,(R (R Z1744 u66 66) u114 114),Z2736,Z3837⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4088,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1213 u72 72) u96 96),(R u7 Z1978 7),Z2902⟩,⟨(R Z630 u69 69),Z1390,Z2317,Z3321⟩,⟨(R Z866 u2 2),Z1545,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3610⟩,⟨Z1034,Z1799,Z2762,Z3879⟩⟩,⟨⟨⟨Z459,Z4110,Z459,Z459⟩,(R u121 Z1255 121),Z2043,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨Z682,(R Z1426 u96 96),(R u48 Z2343 48),Z3382⟩,⟨Z916,(R Z1581 u96 96),(R Z2641 u123 123),Z3701⟩,⟨(R u6 Z1069 6),(R Z1849 u108 108),(R Z2802 u114 114),Z4027⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z4050 u32 32) u96 96),Z161,Z161⟩,(R u7 Z1118 7),(R Z1902 u69 69),Z2836⟩,⟨⟨(R Z521 u67 67),Z4158,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1320 u122 122),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1471,(R u48 Z2392 48),Z3500⟩,⟨Z953,(R u50 Z1696 50),Z2700,Z3805⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4073,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),(R u70 Z1950 70),Z2856⟩,⟨Z599,(R Z1371 u123 123),(R u48 (R u44 Z2242 44) 48),Z3291⟩,⟨(R u65 Z834 65),Z1513,(R u57 (R u50 Z2496 50) 57),Z3566⟩,⟨Z997,(R (R Z1768 u3 3) u43 43),(R Z2747 u125 125),Z3859⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z4093 u32 32) u96 96),(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 Z1220 57),(R u71 Z1994 71),Z2908⟩,⟨(R u6 Z650 6),Z1404,(R (R Z2327 u105 105) u125 125),Z3331⟩,⟨Z882,Z1550,Z2594,Z3632⟩,⟨Z1041,(R u44 Z1804 44),Z2768,Z3883⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4117,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1261 121),(R u57 Z2070 57),(R (R Z3103 u108 108) u123 123)⟩,⟨(R u7 Z704 7),Z1431,Z2361,Z3388⟩,⟨Z926,(R Z1585 u96 96),(R Z2646 u123 123),Z3735⟩,⟨(R u6 Z1076 6),Z1863,Z2808,Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4058,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),(R u6 Z1915 6),Z2840⟩,⟨⟨Z556,Z4162,Z556,Z556⟩,(R Z1345 u59 59),(R u107 Z2214 107),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z798 1),(R Z1479 u125 125),(R u107 Z2421 107),Z3510⟩,⟨(R Z976 u52 52),(R u50 Z1710 50),(R Z2721 u61 61),Z3824⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4077 u32 32) u96 96),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1170,(R u7 Z1962 7),(R (R Z2881 u52 52) u64 64)⟩,⟨Z613,Z1375,(R Z2297 u61 61),(R (R Z3313 u96 96) u112 112)⟩,⟨Z845,Z1525,(R u57 Z2503 57),Z3574⟩,⟨Z1002,(R u107 Z1777 107),(R Z2752 u125 125),Z3864⟩⟩,⟨⟨⟨Z433,(R (R Z4099 u32 32) u96 96),Z433,Z433⟩,(R u57 Z1229 57),(R u71 Z2002 71),(R u57 Z2926 57)⟩,⟨(R u70 Z667 70),Z1411,(R u48 Z2331 48),Z3341⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1558 u32 32),(R (R Z2619 u52 52) u59 59),Z3641⟩,⟨(R Z1051 u69 69),Z1832,Z2782,Z4016⟩⟩,⟨⟨⟨Z474,Z4121,Z474,Z474⟩,(R Z1291 u58 58),(R u57 Z2083 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z717 71),(R Z1451 u61 61),Z2372,Z3425⟩,⟨Z933,(R u1 Z1649 1),Z2681,Z3775⟩,⟨(R u70 Z1091 70),(R Z1875 u5 5),Z2814,(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4062,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),(R u70 Z1935 70),Z2845⟩,⟨⟨(R Z576 u108 108),Z4166,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1351,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3245⟩,⟨(R u1 Z811 1),Z1487,(R u107 Z2427 107),Z3519⟩,⟨Z982,Z1724,Z2729,Z3829⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4084,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1193,(R u7 Z1973 7),Z2893⟩,⟨Z622,Z1383,(R Z2302 u61 61),Z3317⟩,⟨Z856,(R Z1530 u96 96),(R u121 Z2531 121),Z3589⟩,⟨(R Z1027 u5 5),Z1784,(R u50 Z2758 50),Z3874⟩⟩,⟨⟨⟨Z450,Z4104,Z450,Z450⟩,(R u121 Z1246 121),Z2011,(R u121 Z2943 121)⟩,⟨(R u70 Z674 70),Z1421,Z2339,Z3375⟩,⟨Z902,Z1575,Z2627,Z3651⟩,⟨(R u6 Z1060 6),Z1841,Z2793,Z4020⟩⟩,⟨⟨⟨(R u107 Z504 107),Z4137,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1295 u58 58),Z2124,Z3198⟩,⟨(R u71 Z726 71),Z1456,(R Z2378 u112 112),Z3463⟩,⟨Z942,(R u65 Z1670 65),Z2691,Z3783⟩,⟨(R u70 Z1099 70),Z1884,Z2820,Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
