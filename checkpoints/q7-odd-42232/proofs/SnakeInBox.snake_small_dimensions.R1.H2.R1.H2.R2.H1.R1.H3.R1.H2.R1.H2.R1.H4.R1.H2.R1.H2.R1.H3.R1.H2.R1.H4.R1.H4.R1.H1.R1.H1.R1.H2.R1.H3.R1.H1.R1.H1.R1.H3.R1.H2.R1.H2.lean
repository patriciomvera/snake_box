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
private def s2476082 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 138553095848026) (lf 548899) (lf 548899)) (lf 7449485359) (lf 12544182333624451366932) (lf 3162395)) (node (lf 401425) (lf 101717107974313) (lf 8389369885) (lf 3441003)) (node (lf 120409073885339) (lf 1144019321196298414) (lf 131407546245291) (lf 12080701492)) (node (lf 99517413531813) (lf 129207314800843) (lf 14020088513050138345532) (lf 12483625018))) (node (node (lf 565253) (lf 8781505959783715651750) (lf 122610110881991) (lf 3522869)) (node (lf 1220629) (lf 104466222637210) (lf 6376087631) (lf 3375485)) (node (lf 10537361557) (lf 1614019) (lf 138554371817644) (lf 15704580202)) (node (lf 8486322024707295297670) (lf 15906480331) (lf 141304358887615) (lf 15436513332))) (node (node (lf 900799099506311300) (lf 1482805) (lf 136903762026697) (lf 3342661)) (node (lf 1237015) (lf 103916399665325) (lf 140202699612319) (lf 1089553)) (node (lf 86441664369572614550798358) (lf 1468216364241534982) (lf 1076488969238724782) (lf 1638545)) (node (lf 10994520702001000833058) (lf 7449862223) (lf 3260675) (lf 116560715481146))) (node (node (lf 385041) (lf 11437233557518980268054) (lf 122610245001371) (lf 3359067)) (node (lf 963870386419851398) (lf 8523341883) (lf 1925315) (lf 14630821978)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 16711876792) (lf 17046839422)) (node (lf 4094009381) (lf 114912791199888) (lf 3162383) (lf 117661971955796)))) (node (node (node (node (lf 1597573) (lf 16913318012) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 119311307415701) (lf 3408159)) (node (lf 1450129) (lf 101717040857256) (lf 121510733455517) (lf 3285391)) (node (lf 120409073868947) (lf 4228358177) (lf 131407411765419) (lf 12483354682)) (node (lf 1368103) (lf 1053962173398212802) (lf 141304224522429) (lf 14631108698))) (node (node (lf 1613957) (lf 97318524526761) (lf 122060287959238) (lf 3506487)) (node (lf 46732801155093) (lf 1548349) (lf 8523604055) (lf 3473789)) (node (lf 14832345237) (lf 1613893) (lf 8523735147) (lf 17046683655)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 140754603065534) (lf 139650057355316))) (node (node (lf 9887797121271134814212) (lf 11363446580124630417428) (lf 1794139) (lf 3260747)) (node (lf 47830836387863) (lf 139100906021021) (lf 1004422578034032798) (lf 1376389)) (node (lf 12819095703) (lf 127007486189767) (lf 909361) (lf 14362484822)) (node (lf 102815948431523) (lf 14966989007) (lf 3514795) (lf 128655343566906))) (node (node (lf 1302673) (lf 101717107859607) (lf 120960977551514) (lf 3277149)) (node (lf 84628054252200188107210772) (lf 8523341871) (lf 195720318058532) (lf 15704563818)) (node (lf 3422904355) (lf 972891882211803272) (lf 8389615675) (lf 12482723864)) (node (lf 15906218155) (lf 6107603027) (lf 3293455) (lf 16644735060)))) (node (node (node (node (lf 1335443) (lf 139653681234026) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 118761551593620) (lf 3260715)) (node (lf 1812111379) (lf 94905178124558541550665770) (lf 139103053717661) (lf 3391859)) (node (lf 2214830107) (lf 1441185969377509408) (lf 893035) (lf 14228185172)) (node (lf 100617059377319) (lf 6241755211) (lf 139104060407996) (lf 16912810108))) (node (node (lf 581639) (lf 3691421747) (lf 1777753) (lf 3440955)) (node (lf 83418980840616371454885892) (lf 8389107771) (lf 69825364451415) (lf 3383707)) (node (lf 2214846487) (lf 11953868503918561476612) (lf 69826438324303) (lf 1376401)) (node (lf 828759099802173576) (lf 1695823) (lf 17249059068) (lf 117659958689846))) (node (node (lf 1286277) (lf 103915996881045) (lf 52232909905947) (lf 3424597)) (node (lf 84022336846697872777953286) (lf 1135011022429913260) (lf 1585318752055656528) (lf 12482723845)) (node (lf 2214846489) (lf 7896134315035445444742) (lf 1007699) (lf 1884305)) (node (lf 129205167022243) (lf 16040714443) (lf 3211529) (lf 14228717652))) (node (node (lf 1433735) (lf 101167352037526) (lf 6241869901) (lf 3408225)) (node (lf 50031738724379) (lf 105015911309487) (lf 131407143297191) (lf 17046683653)) (node (lf 11476983971) (lf 58829979607107) (lf 8255266907) (lf 14630469656)) (node (lf 12684992677) (lf 5839151171) (lf 3326229) (lf 15436791894)))) (node (node (node (lf 1089541) (lf 16040452267) (lf 103366625961301253300994070) (lf 3391797)) (node (lf 10134659219) (lf 105016045559963) (lf 1135028616763637916) (lf 3252619)) (node (lf 6241394717) (lf 5033730115) (lf 8389500973) (lf 14630838362)) (node (lf 127005875298467) (lf 7315628109) (lf 1720444884831944766) (lf 13423247412))) (node (node (lf 1630343) (lf 3959873587) (lf 5973385241) (lf 3408193)) (node (lf 117110136348821) (lf 8389107765) (lf 122610245099727) (lf 3506559)) (node (lf 4228112411) (lf 954873085387358340) (lf 140203773452495) (lf 12215001142)) (node (lf 58826892337187) (lf 6375989323) (lf 3187075) (lf 16644489270))) (node (node (lf 1679517) (lf 103366241058964) (lf 104576584825608357357895706) (lf 3408215)) (node (lf 118209782145171) (lf 1564735) (lf 1585317652275527712) (lf 14228168788)) (node (lf 270365) (lf 119310502125765) (lf 141303956054201) (lf 2031761)) (node (lf 1417261) (lf 8781650092566125297862) (lf 3244301) (lf 15705112682))) (node (node (lf 1695919) (lf 3825655861) (lf 6241820749) (lf 3539297)) (node (lf 10404368998033204142098) (lf 140200551866527) (lf 13355992209000642732074) (lf 1105944)) (node (lf 3557072931) (lf 129206509478091) (lf 1711436586065690716) (lf 16912449560)) (node (lf 1433647) (lf 1744981) (lf 3408153) (lf 139652339056726))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139652607492186) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3154468903) (lf 12544200349672429617172) (lf 3195163)) (node (lf 663569) (lf 136901614297269) (lf 105181121517887267174711324) (lf 3457387)) (node (lf 102815008776339) (lf 1144019321196298398) (lf 15906726059) (lf 12214255623)) (node (lf 774711505958748292) (lf 129207314768067) (lf 1711436585126035516) (lf 1638568))) (node (node (lf 1122437) (lf 1450033) (lf 122610110881943) (lf 3359031)) (node (lf 46732801122323) (lf 855787295844155546) (lf 8523604059) (lf 3391869)) (node (lf 12684861595) (lf 13624729795) (lf 130307833036972) (lf 2031623)) (node (lf 101716168335497) (lf 14027432133) (lf 141304358756543) (lf 128654940913716))) (node (node (lf 237585) (lf 29140480991253) (lf 119311374647496) (lf 3227975)) (node (lf 30238247673875) (lf 103916399665309) (lf 140202699579599) (lf 1187973)) (node (lf 10671579287) (lf 118210990497987) (lf 1144045712696787118) (lf 14227767313)) (node (lf 10994736874783114616866) (lf 100949364644900102929465414) (lf 3326211) (lf 117660227125306))) (node (node (lf 647185) (lf 11437260579666835849238) (lf 122060556427466) (lf 3391835)) (node (lf 18143619768341) (lf 4228309039) (lf 1925283) (lf 1884165)) (node (lf 2885984291) (lf 936859236700815496) (lf 8523849851) (lf 1376280)) (node (lf 11879686315) (lf 114912791167120) (lf 3211535) (lf 119860995244116)))) (node (node (node (node (lf 1204359) (lf 17047535742) (lf 1204359) (lf 1204359)) (lf 91277957943850287122169894) (lf 121510330671253) (lf 3211559)) (node (lf 1712273) (lf 136351858475176) (lf 139103053766861) (lf 3457393)) (node (lf 837756402579759250) (lf 1441185969646010416) (lf 15772246187) (lf 1638407)) (node (lf 1324083581831888902) (lf 1679437) (lf 140754468831452) (lf 1884328))) (node (node (lf 73735) (lf 97318457409680) (lf 122060287959190) (lf 3522871)) (node (lf 46732801187861) (lf 4094124085) (lf 6376054815) (lf 3506557)) (node (lf 14832607389) (lf 46734412128323) (lf 7449960495) (lf 196625)) (node (lf 828759099802173604) (lf 15906480325) (lf 140754602934462) (lf 102266795671606))) (node (node (lf 1286289) (lf 11363464594523139899412) (lf 52233044189259) (lf 3440975)) (node (lf 47832447000599) (lf 139100905971885) (lf 1144036915530088606) (lf 12080685108)) (node (lf 14966579351) (lf 127008023060679) (lf 7449747505) (lf 14630469649)) (node (lf 129205167038635) (lf 16040730831) (lf 3547567) (lf 16644522042))) (node (node (lf 1433745) (lf 105015642742935) (lf 122060489179290) (lf 3342685)) (node (lf 84628054252200188107210760) (lf 8523341855) (lf 16040911047) (lf 2031621)) (node (lf 11208532131) (lf 1663051) (lf 8523833451) (lf 1638424)) (node (lf 11879686309) (lf 5704933443) (lf 3178773) (lf 138552693194836)))) (node (node (node (node (lf 1597587) (lf 16913465468) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 120960574849172) (lf 3309867)) (node (lf 3422724115) (lf 94905178124558541550665754) (lf 1135028616763703500) (lf 3424627)) (node (lf 1946378261) (lf 1441184869865881632) (lf 8389501035) (lf 14362001415)) (node (lf 127005338443943) (lf 5436448837) (lf 2089087) (lf 17047027838))) (node (node (lf 1122439) (lf 3959857203) (lf 5973401685) (lf 3522875)) (node (lf 99516339626131) (lf 68723570860085) (lf 52232909938719) (lf 3408255)) (node (lf 4228128799) (lf 117111478853827) (lf 140203773485287) (lf 12080021521)) (node (lf 828759099802157192) (lf 5436465227) (lf 17249059064) (lf 119858981978166))) (node (node (lf 1417349) (lf 103366442524836) (lf 52232909840411) (lf 3490133)) (node (lf 84023517438318590189256710) (lf 1135011022429913244) (lf 1585318752055656480) (lf 12483338298)) (node (lf 2214846489) (lf 8486430125394151096454) (lf 1007667) (lf 15704342545)) (node (lf 837765199746654370) (lf 14966972615) (lf 3227913) (lf 14362935382))) (node (node (lf 1695879) (lf 855785096552431766) (lf 8389369947) (lf 3440993)) (node (lf 50031738740763) (lf 105015911309471) (lf 130857387475110) (lf 17046741118)) (node (lf 1368227) (lf 12175256455500821782594) (lf 8255266875) (lf 1884184)) (node (lf 15906218149) (lf 5839151123) (lf 3211543) (lf 128657222615126)))) (node (node (node (lf 73733) (lf 12819226791) (lf 12617996333166656897046) (lf 3424565)) (node (lf 10403094675) (lf 103916399583387) (lf 1135028616360984732) (lf 3449251)) (node (lf 4093878293) (lf 5033746499) (lf 139104127639757) (lf 1884167)) (node (lf 127005875364007) (lf 14027432139) (lf 14093884496544365527102) (lf 116560312827956))) (node (node (lf 1122313) (lf 3691405347) (lf 119311441764553) (lf 3440961)) (node (lf 810733704834072708) (lf 8389107757) (lf 140202699612375) (lf 3539327)) (node (lf 6375596059) (lf 954875284410613892) (lf 140203773452463) (lf 12482723857)) (node (lf 58827831877675) (lf 7449731147) (lf 3195139) (lf 138550679928886))) (node (node (lf 1679533) (lf 1499191) (lf 104576584825607806998102042) (lf 3424599)) (node (lf 118209782210711) (lf 4228341815) (lf 1925351) (lf 14362001413)) (node (lf 270361) (lf 110514274869385) (lf 17181909208) (lf 16912449553)) (node (lf 3288703013) (lf 1712209) (lf 3260685) (lf 2031816))) (node (node (lf 927837191354318982) (lf 31339772813337) (lf 8389369941) (lf 3424613)) (node (lf 120407194837147) (lf 140200551833775) (lf 13355938164705535279146) (lf 1376263)) (node (lf 3557138469) (lf 120410282221763) (lf 1711436586065690684) (lf 17046683672)) (node (lf 3288719403) (lf 51132995625029) (lf 3424537) (lf 15436824666))))) (node (node (node (node (node (lf 1204357) (lf 15705358442) (lf 1204357) (lf 1204357)) (lf 7449468971) (lf 121510599237829) (lf 3244315)) (node (lf 1187977) (lf 136901614297257) (lf 121510733455565) (lf 3506539)) (node (lf 120407194820755) (lf 1144019321196232862) (lf 130307900137643) (lf 12214919222)) (node (lf 810740302977712260) (lf 981897982156300482) (lf 141304224653533) (lf 14228455508))) (node (node (lf 1220741) (lf 401455) (lf 119311441649815) (lf 3408183)) (node (lf 29139004497941) (lf 103366643761306) (lf 6376087583) (lf 3416479)) (node (lf 14832345243) (lf 1630403) (lf 138554371571884) (lf 2031751)) (node (lf 101716168319113) (lf 14832771277) (lf 140203773386943) (lf 16644472884))) (node (node (lf 368657) (lf 11363464596172608782372) (lf 136354006221012) (lf 3342663)) (node (lf 47830433718291) (lf 139100906021045) (lf 140202699579551) (lf 196613)) (node (lf 12819095707) (lf 127007083520195) (lf 1144045712428351662) (lf 14228267092)) (node (lf 102816082665643) (lf 14027448523) (lf 3416479) (lf 119859250413626))) (node (node (lf 385055) (lf 105015777091751) (lf 122060556427418) (lf 3440987)) (node (lf 31337759301653) (lf 4228309023) (lf 128658297077922) (lf 1884293)) (node (lf 2886000675) (lf 972888033719779464) (lf 8389615723) (lf 12080021528)) (node (lf 11611234469) (lf 114912656949392) (lf 3244303) (lf 15436775508)))) (node (node (node (node (lf 1335431) (lf 16644915306) (lf 1335431) (lf 1335431)) (lf 11879702699) (lf 120960776315076) (lf 3309863)) (node (lf 1204243) (lf 136351858458792) (lf 139103053766813) (lf 3482023)) (node (lf 981871590655615122) (lf 1441185969646010400) (lf 1071986469458493610) (lf 1638535)) (node (lf 100616656707747) (lf 5436448843) (lf 140754468831420) (lf 15704850538))) (node (node (lf 188423) (lf 97318457376912) (lf 118761685827734) (lf 3359035)) (node (lf 83417800140907063963435012) (lf 4094124077) (lf 8523604047) (lf 3539325)) (node (lf 1302559) (lf 5704818755) (lf 8523735119) (lf 1187864)) (node (lf 792726454291169416) (lf 15906611405) (lf 140203706269886) (lf 13423263798))) (node (node (lf 1417361) (lf 11363464596172608667668) (lf 51133398278171) (lf 3375445)) (node (lf 47832446984211) (lf 139100905971869) (lf 1144036915530023070) (lf 12214255621)) (node (lf 14966841503) (lf 127008023044291) (lf 663601) (lf 14630920282)) (node (lf 102816082649251) (lf 13893198023) (lf 3383707) (lf 138550948364346))) (node (node (lf 1695889) (lf 104465954168998) (lf 1810525) (lf 3318163)) (node (lf 84628054252200188107194376) (lf 69823216705591) (lf 16040911015) (lf 2031749)) (node (lf 11476967587) (lf 58829979623499) (lf 8523833435) (lf 14227767320)) (node (lf 12685025453) (lf 5704933395) (lf 3195157) (lf 139652204838996)))) (node (node (node (node (lf 1597603) (lf 17047683198) (lf 1597603) (lf 1597603)) (lf 11745452199) (lf 1761367) (lf 3457327)) (node (lf 1812127763) (lf 94905178124557991190806554) (lf 995415378645057692) (lf 3506547)) (node (lf 6241361947) (lf 1597507) (lf 8389501035) (lf 14362402902)) (node (lf 127005875314855) (lf 6241787981) (lf 1720444884832075870) (lf 100067638165556))) (node (node (lf 1237127) (lf 3557187619) (lf 48934106603545) (lf 3350935)) (node (lf 117108525670547) (lf 4094074925) (lf 69825364418639) (lf 3441023)) (node (lf 6375612447) (lf 117111747322053) (lf 140203773485263) (lf 12080783412)) (node (lf 1400875) (lf 5436465223) (lf 17249042680) (lf 15436529718))) (node (node (lf 1679493) (lf 103366442524820) (lf 104576584825608357357961290) (lf 3539285)) (node (lf 100615985488019) (lf 1135011022429847708) (lf 1585318752055590944) (lf 1638533)) (node (lf 270367) (lf 8486466154191170060422) (lf 679987) (lf 15704662122)) (node (lf 1053937981860438178) (lf 16040714439) (lf 3178765) (lf 14631370842))) (node (node (lf 1433759) (lf 104465886920854) (lf 6241869853) (lf 3490145)) (node (lf 50031738707987) (lf 140200551866551) (lf 1925227) (lf 1187975)) (node (lf 1400995) (lf 12175328513094859710530) (lf 8255135803) (lf 15704342552)) (node (lf 15906349229) (lf 6107586627) (lf 3277079) (lf 16644751446)))) (node (node (node (lf 172037) (lf 16040452263) (lf 12617969311018801217558) (lf 3473717)) (node (lf 10403111059) (lf 105015911211163) (lf 1826911) (lf 3187075)) (node (lf 6241361941) (lf 13356277955) (lf 139104127639725) (lf 1884295)) (node (lf 6715398561535624495238) (lf 13758980293) (lf 1720444884026638398) (lf 117659824472116))) (node (node (lf 1188959098322862084) (lf 3691405331) (lf 136903762043093) (lf 3522881)) (node (lf 954848892909928580) (lf 8389107741) (lf 122610245099679) (lf 1089543)) (node (lf 6375596055) (lf 1630279) (lf 1144045712696983758) (lf 12483436602)) (node (lf 58827831894059) (lf 6375989319) (lf 3219847) (lf 139650191573046))) (node (node (lf 918828892453732484) (lf 11437260579666835947558) (lf 122610379350171) (lf 3490135)) (node (lf 819742003734659206) (lf 4228341807) (lf 1892547) (lf 14362386518)) (node (lf 10805805200) (lf 119310502125705) (lf 17181909176) (lf 16912621692)) (node (lf 4094042157) (lf 663631) (lf 3293453) (lf 16913072252))) (node (node (lf 139273) (lf 3825655833) (lf 6241820701) (lf 3359083)) (node (lf 102814874558611) (lf 140200551833759) (lf 13355992207901063725098) (lf 1376391)) (node (lf 99517145063587) (lf 129207314784459) (lf 1711436586065559612) (lf 12080971828)) (node (lf 3288719399) (lf 12544200349672429731908) (lf 3490073) (lf 128657491050586))))) (node (node (node (node (node (lf 1335429) (lf 2031846) (lf 1335429) (lf 1335429)) (lf 4228243495) (lf 121510599237781) (lf 3277083)) (node (lf 1319057) (lf 136901614280873) (lf 139103053766869) (lf 3539307)) (node (lf 120409073901723) (lf 1144019320927797406) (lf 16040943787) (lf 12482723847)) (node (lf 810742502000967812) (lf 1053955576194228418) (lf 141304224653501) (lf 14362673238))) (node (node (lf 1351813) (lf 401453) (lf 122609976533143) (lf 3424567)) (node (lf 46731190542357) (lf 104466155389082) (lf 6376054863) (lf 3441021)) (node (lf 12684861589) (lf 1663171) (lf 1957999) (lf 16912539772)) (node (lf 101716705222793) (lf 15906513101) (lf 140754603065566) (lf 138550545711156))) (node (node (lf 630801) (lf 11363464596172608782356) (lf 136354006204616) (lf 3244363)) (node (lf 30238650343447) (lf 139100906021037) (lf 1144036915530088654) (lf 1089560)) (node (lf 14966579355) (lf 118211393167559) (lf 909393) (lf 14362001425)) (node (lf 129204361732267) (lf 14027448519) (lf 3449251) (lf 15436562490))) (node (node (lf 9961593105864873607174) (lf 105015777091735) (lf 999920078253801626) (lf 3490139)) (node (lf 48929945346069) (lf 8523341879) (lf 565285) (lf 15704342533)) (node (lf 3422871587) (lf 972891882211819656) (lf 8389615707) (lf 12214255640)) (node (lf 12684992683) (lf 5839167571) (lf 3260687) (lf 128657088397396)))) (node (node (node (node (lf 1597575) (lf 138554169589866) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 120960776315028) (lf 3195179)) (node (lf 1543675923) (lf 1531963) (lf 139103053717709) (lf 3359091)) (node (lf 981886983818403986) (lf 1441185969645944864) (lf 1941613) (lf 14227767303)) (node (lf 127004935774371) (lf 5167996997) (lf 140754468700348) (lf 2031784))) (node (node (lf 319495) (lf 97318323159184) (lf 122060220711062) (lf 3391803)) (node (lf 83418980732527781374738436) (lf 4094124061) (lf 8523603999) (lf 3359103)) (node (lf 2214846491) (lf 5704884293) (lf 8523735087) (lf 1376273)) (node (lf 828755251310133384) (lf 8707854109071898132676) (lf 141304359002361) (lf 116560447045686))) (node (node (lf 1679505) (lf 103916265447573) (lf 52232909905995) (lf 3391829)) (node (lf 47832447049751) (lf 851282596235411612) (lf 1144036915261587614) (lf 12214902838)) (node (lf 8191210140627843104918) (lf 127008023109831) (lf 1657385143260282928) (lf 1884177)) (node (lf 129205167055019) (lf 14966972619) (lf 3178761) (lf 139650460008506))) (node (node (lf 1302663) (lf 104465954168982) (lf 6241869909) (lf 3375457)) (node (lf 1269787) (lf 69823216672799) (lf 15503777959) (lf 16912523388)) (node (lf 1351843) (lf 58829979639883) (lf 8523833403) (lf 14362001432)) (node (lf 15906250925) (lf 6107619411) (lf 3277077) (lf 119861129461846)))) (node (node (node (node (lf 873787397950718084) (lf 139654889193596) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226795) (lf 12617996333166656897094) (lf 3375413)) (node (lf 3422740499) (lf 105016045559979) (lf 1135028616763703452) (lf 3539315)) (node (lf 2214830101) (lf 4765294659) (lf 1024109) (lf 14630469639)) (node (lf 100617059360931) (lf 6241755205) (lf 1720444884832075838) (lf 102266661453876))) (node (node (lf 1368199) (lf 3557187603) (lf 5973401625) (lf 3375425)) (node (lf 117110136283283) (lf 4094074909) (lf 69825364418591) (lf 3473791)) (node (lf 2080595991) (lf 918844288368394372) (lf 140203773485231) (lf 12214255633)) (node (lf 58827026571307) (lf 5302214727) (lf 3162371) (lf 128655075131446))) (node (node (lf 1417373) (lf 101167217803412) (lf 104576584825608357357961242) (lf 3359063)) (node (lf 118208171532435) (lf 1135011022027194524) (lf 1585318751787155488) (lf 14227767301)) (node (lf 2214830105) (lf 8486466157489704943750) (lf 203417839091762) (lf 2031633)) (node (lf 1053944579064422562) (lf 16040845519) (lf 3195149) (lf 1884360))) (node (node (lf 1695903) (lf 1515577) (lf 68725718605909) (lf 3514795)) (node (lf 10404224882845128286226) (lf 140200551866543) (lf 13355992209000642732106) (lf 196615)) (node (lf 1351717) (lf 120410416455883) (lf 2072701) (lf 2031640)) (node (lf 8707709976289488486564) (lf 6107586579) (lf 3375385) (lf 138552827412566)))) (node (node (node (lf 303109) (lf 16040583343) (lf 12617996333166656798742) (lf 3506485)) (node (lf 84672462880915) (lf 104466222637226) (lf 6376087639) (lf 3219847)) (node (lf 6241624093) (lf 13624713411) (lf 138554371817676) (lf 15704342535)) (node (lf 8486285992611741450374) (lf 14832738507) (lf 141304358887647) (lf 119858847760436))) (node (node (lf 756683911430455428) (lf 3959840803) (lf 136903762043081) (lf 3547567)) (node (lf 954862087519248516) (lf 68723570810909) (lf 140202699612367) (lf 1106053)) (node (lf 6375858207) (lf 47834057990211) (lf 1144045712696983726) (lf 1638417)) (node (lf 58827831861283) (lf 7449731143) (lf 3227907) (lf 13423296570))) (node (node (lf 253969) (lf 11437260579666835947542) (lf 121510733373595) (lf 3539287)) (node (lf 963857191810515078) (lf 4228341791) (lf 1892515) (lf 14630469637)) (node (lf 1335331) (lf 972891882211819716) (lf 140754200232120) (lf 17046683665)) (node (lf 7315267629) (lf 663629) (lf 3326221) (lf 17047289982))) (node (node (lf 270353) (lf 3825639449) (lf 8389369933) (lf 3391851)) (node (lf 120407060603027) (lf 860289795624386718) (lf 131407546245323) (lf 12080021511)) (node (lf 99517413499043) (lf 120410416439491) (lf 14020088513050138345532) (lf 12215189558)) (node (lf 4228259887) (lf 12544200349672429731860) (lf 3522841) (lf 16644784218))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20663f484330fe9 0x19a40dc5c70d4d 0x1a7c2f1481d8bc6 0x207e00180670b76) (w 0x15ea410c34b0851 0x209628b88238572 0x118a413c2ed0b2d 0x20ae1c08829897e)) (q (w 0x20b628e851b00b9 0x201a417c5af0b51 0x16bc2d348318a76 0x20d635886229067) (w 0x1242db869d0ba9 0x5a41cc003106f 0xa41dc4e109c6 0x16f42eb45b78b6e))) (q (q (w 0x175e2f185bd8092 0x1722f1c2c91059 0x5ec41b483d8916 0x173432648378006) (w 0x171430c8246907f 0x20fe41f86569083 0x1192421c0cb04bd 0x53423248458212)) (q (w 0x4ac15048478542 0xbe426285ac9093 0x213605083fe9097 0x162a427c1c50545) (w 0xe8423448518742 0x215626f801690a7 0x19f242bc21f00f5 0x216e35088598d62)))) (q (q (q (w 0x13e242ec51509ed 0xf5403d485f8a22 0xf5442b48618a76 0xc34071825e90af) (w 0x185c31b8627048e 0x1abc35a85cd0b8e 0x10f421548638462 0x21461cf885090cb)) (q (w 0x219e11982b30489 0x184630386890c21 0x21a61a5843f0859 0x1b5a435c28304e1) (w 0x10ec216486d87d2 0x190e34c864290df 0x21c632d869b0d69 0x922439c34b10dd))) (q (q (w 0x18b243ac01f003a 0x11cc2be462d8b9a 0x21e625d842e90ef 0x158243dc6b10d5d) (w 0x1a94327487d850e 0x220633b861e90ff 0x221612488838ca6 0x9c2443c5c90ca5)) (q (w 0x172c31048898502 0x222e24e842a8c43 0x156a446c8350c2d 0x10f42ad488f887e) (w 0x224e14185609123 0x1a8a44ac43d0ac1 0x11ec20148978d4a 0x12e41c0846a8807))))) (q (q (q (q (w 0x226e158857c9133 0x100244ec28304dd 0xa0c2ae489f87ce 0x8400e889e9143) (w 0x229616282a09147 0x229e2e686af0b31 0xefe20b83bf0b29 0x180a454c4410ac1)) (q (w 0xaa42c746038d3e 0xf042cb48ab88da 0x10c42ad43c18b32 0x180634e8600915b) (w 0x22be18382170549 0x22c631186b10c6d 0x17f2459c43d10f9 0x1a9430c45fd8cee))) (q (q (w 0x157a45ac6390c33 0x18e418648b78506 0x22ee10d807a9173 0x19ba45ec6190bf1) (w 0x65444448bf90f6 0x230e29c85a69183 0x12a42cc48c58986 0x232617a82a0918f)) (q (w 0x186a465c81b0ca1 0x12b42ce481b9036 0x233e218887c919b 0x1582468c81b0af9) (w 0xa142b048d38862 0x235e10d830491ab 0x3b246cc109054d 0x145c2bc48db82b6)))) (q (q (q (w 0x237e18e835291bb 0x238632786a50ce1 0xa4a471c10908d5 0x7420148e58566) (w 0x145c2bd44038042 0x23a6358865691cf 0x196a475c83f082d 0xb9c2cc48ed8d36)) (q (w 0x1a82478c4a911df 0x23d62bc88f390f6 0x97247bc2ed118d 0x15b447748f98312) (w 0x13dc227855691f7 0x1a842e6867d0d1e 0x123441e467d8b02 0x274246810a907b))) (q (q (w 0x23f62358463085e 0x23fe3fc843d0fd9 0x6c2480c3a90675 0x1abc4134903832a) (w 0x158c2be86a10b9a 0xb4c02b82d0920b 0xc7c1ce833a85a3 0x166e170859a85a7)) (q (w 0x3d41b8836d1071 0x6fc22b845501e2 0x2a412349078376 0x242e15c857c9213) (w 0x16da486c5150af1 0xca41b145b78b72 0x16e620b8401067a 0xf9c487c0a907fd)))))) (q (q (q (q (q (w 0x17562ea80489223 0x227a489c2ab0619 0x8c412f489f8152 0x7840ed8312922b) (w 0x245e065841c83c3 0x19a48cc33d0839 0x56c18945d78bae 0x16ee34f85ba9237)) (q (w 0x10fc3a2889f0e91 0x193c21887410882 0xcf41b18442913f 0x19742c5841d090e) (w 0x15c42e4875d0e9a 0x9842ab86290aca 0x22c04284150196 0x1d022e4c72d0862))) (q (q (w 0x11043a0491d887e 0xf9c490c745123f 0xca448e87490b92 0x1cb41188523113e) (w 0x156414387390e6a 0x6cc0c4819504ee 0x1343a88759035a 0x1d540448085009e)) (q (w 0x94a2e4c69102ee 0x14542bd489f8552 0x17da492c5651247 0x1cc2493c6230d62) (w 0xb6c12f45c98b92 0x16da495c0cb1253 0x2140d9492d87e2 0x8e412f492f8112)))) (q (q (q (w 0x32c48e87489263 0x1cb40c4823104c2 0x1cc414281ad0e72 0x9dc0bb8089010a) (w 0x24d60ad80e89267 0x1cd449bc2870e61 0x17242e286251266 0x56c39645c98eb2)) (q (w 0x160646585809267 0x5dc2e4892f0e61 0x11ec2c083fe8b93 0x12a42ca458187ce) (w 0x24be2d787610a52 0x110405f824f0ab9 0x24e602586c30e82 0x11040d98251017d))) (q (q (w 0x24e42ac87410e62 0x224042804b0d86 0x172e2e5863c9273 0x1d6231ec5110ea9) (w 0xe1c23549399272 0x134c45f859a9277 0xa94235873d093a 0x4c04d81d5070e)) (q (w 0x11b420380bd0022 0x148c294859102b6 0x13c026804b0d86 0x24e4218806d00d6) (w 0x24f63aa87610ad6 0x148c2c884070929 0x13c026804b127a 0x148c2c6493d9272))))) (q (q (q (q (w 0x250619e8362927f 0x16bc49f4943882e 0x24f43ac804f009a 0xf9c1ff49399272) (w 0x171c3288921127b 0x1d2421885790d4e 0x11ec490491d923a 0x24763aa8565123a)) (q (w 0x1d62490c2870ab9 0x18f449c875d123a 0x9c231ec72d0142 0x24fe0ca8939850a) (w 0x106c06080cb0e72 0x121c23149458cae 0x193432d85b8928f 0x1abc35a85cd0b8e))) (q (q (w 0x16e61f3808b010a 0x16e42e3c5290b29 0x1d543b0856b0952 0x1d0422087450862) (w 0x1d74497858a9293 0x193449e846d08f6 0x24be1f389450b9a 0x1cd449e88830495)) (q (w 0x162c16282a908da 0x1d7439e85af0b1a 0x24bc2a985650ae6 0x13429187310ea2) (w 0x1cb42e48755009e 0x11043a285b91292 0x185a125c4310e82 0xa1448145b991d2)))) (q (q (q (w 0x1d72497c089010a 0x1d5428885af123a 0x924446825e923b 0xa1c16c87350462) (w 0x24742ae85ab04ee 0x1d4449787390196 0x127439685c90e62 0x1342125c9490496)) (q (w 0xf9c1fe45c9893e 0x16e62dc8246911b 0x106a48ec3670e81 0x95439a49458196) (w 0xda24a4c0a10152 0x134a4a5c08b010a 0x1714338894d82b6 0x10cc054893d0c9e))) (q (q (w 0x253e3a2872d0c9f 0x195c2e6866f09a5 0x2546065815b0836 0x22dc39c89538e5a) (w 0x10cc2d7894f0e6a 0x13c02584cf0936 0x1274236806d00d2 0x253e3a2874907ce)) (q (w 0x1d62475c8eb1279 0x137442a494f929e 0x1cd242ac6f50d86 0x1cd24aac72d0152) (w 0x1cb407080a90506 0x18f4125809f0aba 0x16bc3a884db10aa 0x1d1403486f50eb2))))))) (q (q (q (q (q (q (w 0x1a94348463d8e92 0x4c27249578cb2 0x18f44a749598022 0x1a403684c908ba) (w 0x197433b86288c7b 0x12c31e849a929f 0x1b403484cf009e 0x189e34d86268c7b)) (q (w 0x10e44a6495b8d6a 0x257e21f856092bb 0x2141a5843f06cd 0x258e3a889618116) (w 0x2596045808506cd 0x1d622e3c56b0b8d 0x18f44b1c74112c6 0x259e28382a68c7b))) (q (q (w 0x9124b4c0b704b1 0x16bc448496b8462 0x13c25d84990eb2 0x13324b6c63d0096) (w 0x18f40368069090e 0x25c644b867092df 0x1d424b9c4d30afa 0x25d62e3875509b6)) (q (w 0x15f435085cd0d5e 0x11b414187350572 0x25bc3ae8563093a 0x10f42b0896d0ec2) (w 0x16524bbc7590c7a 0x25ee2bc897991e6 0x1cf24bec8f30af9 0x15f415482b10542)))) (q (q (q (w 0x1abc2e686a112ff 0x1ac034830711de 0x1d7439c87610ac6 0x1b403484cd08ba) (w 0x25b44b7849d08da 0x188412246af92ee 0x26406e496d8d5a 0x133a4b7c0690dea)) (q (w 0x25de357806d00d2 0x1b403484870991 0x19ba4c0c6af0c7a 0x15a444d498391d2) (w 0x15a4159857c9137 0x11b428b8582930b 0x261e15489810eba 0xa824c4c8ad0eb1))) (q (q (w 0x15f416c873d0552 0x188c351825f1136 0x19bc33885cd0b8a 0x32c0ad845d09a6) (w 0x1cb426485510aaa 0x26242ae895304ee 0x1274236806d00d2 0x1d243ac89810eba)) (q (w 0x24cc26946238d5e 0x25142a8897e92a7 0x171432b86a30e5a 0x254c33786710b9a) (w 0x10dc39645cd8eba 0x132422e85cd0caf 0x1b403486230b46 0x1abc3a4849d08da))))) (q (q (q (q (w 0x254a2e6c98112ee 0x1a8c2e286710cae 0x1d2424e846d1136 0x188e4c0875d0d5e) (w 0x1cf4464845d0931 0x13402582d70c46 0x1ce44bb8981009e 0x141c0ea46238b9a)) (q (w 0xbd42d4816f054e 0x95412b845d05aa 0x12c45b84070992 0x1b40358069009a) (w 0x25dc31e89810d5e 0x1ce431187590506 0x1a8c4c348b78b9a 0x19c405b85c504aa))) (q (q (w 0x227421b895301be 0xa0c39688b70b46 0x1d642e687390c46 0x18f4357874912ee) (w 0x11b403486f5093a 0x215441d854080d3 0x1b403586f50d86 0xa9c284838680d7)) (q (w 0x1ac009810908d6 0x13c02584990b5a 0x14262c4806900da 0x13e2035c10900d5) (w 0x1ac15045cd90b6 0x1d642d785ad0932 0x1a4027804b0a12 0x142642a875080d7)))) (q (q (q (w 0x188e00981091275 0x1a4036804f0a12 0x9f40ad88b880db 0x160c351872d0b8a) (w 0x145c28582a50552 0x1b441d810908d6 0x1a423686f50d86 0x1594486406d8eba)) (q (w 0x1ce416c806c8a13 0xc32035c06b05ea 0x1ac24c406d9266 0x19d2035c04f0096) (w 0x22fc26945c58cee 0x19d624f894c8c7b 0x13c24a891f0eb1 0x179403346af8096))) (q (q (w 0xb9c4a7825e8bcb 0x1bd6065827d128a 0x91a41dc2e10b2d 0x1a2a329c6531102) (w 0x13c24c468b8d1a 0x128c4ba48818096 0x195c20b48b78e9a 0x196c3a08965067a)) (q (w 0xfbc45b86b50d36 0x16bc3b084a30d5e 0x2ea32bc8810e9a 0x104404c896f0506) (w 0x1d444b0834d066e 0x1d2443285610852 0x12c361804f0cae 0x1b2034c6af00d2)))))) (q (q (q (q (q (w 0x1a42ad406d84ee 0x13c24a87590d5e 0x56c26c40698096 0x1abe04e82a08caf) (w 0xa9a440c54b0621 0x15ac2cb48b78a16 0x4c04e893a9173 0x18ae31f862a921b)) (q (w 0x24ce353862704bd 0x24ca4a9c43b1041 0x2596118890b04f2 0x1d224b7c50b08d5) (w 0x1a6c2fd496392c6 0x25d62d7855a8bf7 0x1574125893712a9 0x19dc35c8594926f))) (q (q (w 0x247c24d49558cba 0x1a6c33d404b8096 0x12e027804a8cf7 0x16242ac89490e59) (w 0x24dc03484870e8a 0x12c24387450496 0x2472025c96300d2 0x1a6c32d8417067a)) (q (w 0x15ac25485950d6a 0x10cc2d787610a52 0x121c3a2855b07ce 0x258c034808b010a) (w 0x196e497873080d3 0x1d8425488f50b8d 0x1d863ae85130aca 0x1b416d865b0e71)))) (q (q (q (w 0x15fc35186a50c72 0x1d84035873d0562 0x15944b1846d0ac2 0x12c034875d0a26) (w 0x12e025855b0eaa 0x1942034c5330b4d 0x232c1fe406b8d36 0x136c025406d8af2)) (q (w 0x19462b185788097 0x1d4232dc0e31279 0xbd413a404b8096 0x1d5611982448e7b) (w 0x3442f386890be9 0x16d42d340d180ce 0x9401484128beb 0x155c4ab84168ebb))) (q (q (w 0x1ffc22087d48ec3 0x247e18f8386923b 0x11a22f0c69d0bc1 0x524217469d8246) (w 0x24de392807a925f 0x252617e84c50b55 0x1eaa4abc43d081d 0x91a4b1c2330462)) (q (w 0xa42084977917a 0xbdc2d4497f804a 0x22ee01b88ba9303 0x1f22348c6910aad) (w 0x49c05e49878562 0x22324c4c25704a6 0x534182498b8866 0x16402d82ce931b))))) (q (q (q (q (w 0x135c1da8416931f 0x6941b44991894e 0x1244247805c834b 0x265610c81d49327) (w 0x16624cbc2f310ad 0x1d41804999896e 0x53443243018606 0x214402e43038292)) (q (w 0x119423181f50246 0x2676243858f1337 0x267e02c80570a45 0xa4a4d0c19904e9) (w 0x9b24d1c23905da 0x16c29049a5832a 0xfbc3f1451f8a3e 0x269e25d85ac8a43))) (q (q (w 0x16b24d4c3430859 0x21c44a249ab8a4e 0x26be065876c935b 0x15e24d8c46d09a5) (w 0x26d62b389b388e6 0x61a4dbc171053d 0x14443f349b982da 0x26f62aa89449377)) (q (w 0xa4dfc0a1048d 0x158c2bd45bb8b76 0x270e44b86589383 0x239a4e2c4730fc5) (w 0x105a351c6a50d46 0x17724e3c4b107de 0x91a2eec0490cda 0x1662052c0a5057e)))) (q (q (q (w 0x7a40ea42bf895e 0x17862f080669393 0xa824e5c1cb053d 0x1a9433f49cd828e) (w 0x186e34d861a8cff 0x1a0a282c50508d1 0x22fc26b46838d1a 0x274613d8842939f)) (q (w 0xb5a4e9c9450ed9 0x4ac24d89d580b6 0x56c13f830c93af 0x78e0f1822a93b3) (w 0x276e0be818103a9 0x6242aa891909e5 0xb4a131c26304be 0xe7448f42d38052))) (q (q (w 0x61601381849233 0x61a0c1c0270305 0xa419b4187804e 0xcee014833a866f) (w 0x6820cfc037033d 0x22411541a1806e 0x2fe01280be8457 0x3820cec0370339)) (q (w 0xd406f40e1806a 0x37601a80dc81bf 0x10242bc03910ad 0x21c0ae40418066) (w 0xfe019803e810f 0x8b20aec089045d 0x9405e422d8112 0x2ee01280ba817b)))))))) (q (q (q (q (q (q (q (w 0xf92117c08b07c1 0xa419c43e18116 0xd4e01c83528673 0xd421aac03906a9) (w 0xe41ab43518072 0xf8e04583e286af 0x237a1f2c0291201 0x2240f148df8072)) (q (w 0x24060f289b883c7 0x208a42ec56510b9 0x74056491f8ac6 0xf600d803c815b) (w 0xd02010c0210661 0xbc0c543318062 0xd062b788268317 0x2ba058c01d0161))) (q (q (w 0xb406940af803a 0x209e01c886081a7 0x23da430c039132d 0x15bc2cd48f78ade) (w 0x218e13d88628b37 0x19f2483c573120d 0x16fc001467d8aca 0x17062e080028b7f)) (q (w 0x122001c5c30005 0x176402445c38bb6 0x1262ef80488bb3 0x19a2edc5e700cd) (w 0x18240a040678bd2 0x82e30a820a8283 0x155a1e1c64b0785 0x1a4c2ab45df8d1e)))) (q (q (q (w 0x17a634a85568bcf 0x82a2abc6970aad 0x19dc32e420b8d1a 0x185633b86668c13) (w 0x18ca2ffc63f0bfd 0x1ac433046338c7e 0x177e35885de8c7f 0x198a317c6a50c5d)) (q (w 0x1a94348464b8d4a 0x179e34d85e68cbb 0x183a2f6c69f0bd9 0x1a642e9460f8d3e) (w 0x16fe34c85be8ba7 0x1702324c6890c91 0x1a242e145c18d12 0x176e34485da8b87))) (q (q (w 0x17c2033c66d00cd 0x18d400145f18c6a 0x12631a80488007 0x5a01ac035002d) (w 0xcc00b407380e6 0xde01b80168067 0x5a01cc039002d 0x1c400b406f80de)) (q (w 0x18d638c801680e3 0x5a330c709002d 0x1c7400b46638dfa 0x19b637c80168ccf) (w 0x5a33bc701002d 0x1c8400b46898e1a 0x1a3e39280168d1b 0x5a348c727002d))))) (q (q (q (q (w 0x1c4400b46938e0a 0x5e38a80168d2b 0x1ea005c00b00f5 0x3c03d400d801a) (w 0x1ee35f807a801f 0xf603e802b0079 0xfa020c0230081 0x8340f1403f8046)) (q (w 0x1a5e013890083c7 0x1ea019c0230065 0x1b8431a407b8d86 0x198636986608c6b) (w 0x199a331c6c90cc5 0x1b1c33646678dca 0x19de36586768cdb 0x1a32344c6d50d11))) (q (q (w 0x1bb4347468d8dd2 0x1a4637786908d1f 0x1a52349c6cf0d25 0x1b7400b46958db2) (w 0x16062198580802f 0x95c12a81f10305 0x1dda34dc0b70d33 0x1a6a34fc7f5086e)) (q (w 0x15a43e2469b8022 0x36413746a58ace 0x1044094840c8d63 0x1dc406587b28d7f) (w 0x1b4e21b84d28d87 0x1b763bf827d0ec5 0x982370c16f04a5 0x15442a9841b129e)))) (q (q (q (w 0x1ba60a580de8dcb 0x1bb62b485630f9d 0x131e2658077098d 0x1662265c075099d) (w 0x23bc3d546ef85da 0x1bf60a3810a8df3 0x1c0637785c70f6d 0x1662382c5151021)) (q (w 0x1be637c870985c2 0x1ff2386c4730ff9 0x1352388c5670aca 0x52c070471582b6) (w 0xe401a842c8e33 0x15a42b287c88e3b 0x1c960a3810c8e43 0x175a393c0cb083d))) (q (q (w 0xc2a480c3df07ba 0x10b24cbc2db0562 0xd9a4dcc71d064a 0x3a4eec3c907a6) (w 0x14324efc4c3098a 0x127c40141c7838e 0x12a43f749e18ff2 0x27864f089e38946)) (q (w 0x1f124f2c56f0df1 0x20724f3c56f0ada 0x127c3f049e98c06 0x127c3ce49eb8fc6) (w 0xcbc1fe49ed8f3e 0xc32249ef88f2 0xe01883b70662 0x1bbc1dbc65d0d65)))))) (q (q (q (q (q (w 0x27c621c876e8c8b 0x4c404a811101ed 0x8d42df860493e7 0x106c09b865d01ee) (w 0x27a64f480f6826f 0x18fc42c890709f1 0x27d6119865c90b3 0x3c005800d0c69)) (q (w 0x11042ad474d8e9a 0x172c4ec876293ef 0x3d441c49f98d76 0x17062e085ee93f7) (w 0xbb412f49fd815e 0x28062e586ba93ff 0x1f42501c8c713b2 0x4ac24a4a058866))) (q (q (w 0x19944838290940f 0xf6c2684a098c62 0x283615582469417 0x283e3a7871b0bad) (w 0x21921fbc3f70b7d 0x1662508c49d0182 0x243a4fcc2ab13f2 0x2a4442890f8872)) (q (w 0x11f423c85bc910b 0x17418f869c9427 0x104c22083ab066e 0x7d4243875d081e) (w 0x11a404d86fc8d3b 0x1a74093805d10a2 0x162c0fa875d133a 0x246234ec4870b1e)))) (q (q (q (w 0x20b42c6475d879e 0x163c4cd858a933b 0x3c00580369337 0x285e0558246942b) (w 0x1d8a50cc3e70bcd 0x5541864a1b8196 0xf9c20d4a1d8556 0x22d645a8246943f)) (q (w 0x179a510c0a913b2 0x10fc1b44a2387d6 0x3e430881c2944b 0xfac19583fc8387) (w 0x6641a78a148657 0x10bc25c8a148c23 0x24f2513c6110332 0xb6c3de4a298ca6))) (q (q (w 0x28b61f387f89457 0x222a517c2ab1441 0x1acc12f85990182 0xfb42dd4a318c4a) (w 0xfae509890f07d6 0x10ba1f6c4a9143d 0xcac2dd4a338696 0x14a43d1432b8baa)) (q (w 0x1784195881c946b 0xefe25a83be8657 0x2561f980950835 0x6e00e801b11b5) (w 0x12d604783f30835 0x236e35585c509a5 0x166251bc00d0d1d 0x11ec4e24a3991e6))))) (q (q (q (q (w 0x28ee07184d2938b 0x2c007800d0ced 0x56c1864a3d8e6a 0xb84520c2b1147f) (w 0x27fe11c89fe9487 0x16f2522c233145d 0x18bc31c43998732 0x48404d80ba948f)) (q (w 0x292e0cb826c9493 0xe5626b839509a5 0x11a2526c14708d1 0x3c422b4a4f9492) (w 0x294e1e984cc94a3 0xb8452ac2ab13b1 0x294623a8a5094af 0x118a52cc34d0d1d))) (q (q (w 0x29242324a4d949a 0x18fc3374a5b92ae 0x208621f882094bb 0x1c2252fc63b14ad) (w 0xf9c20b47098ade 0xb842b789f894c3 0x1e1c2438a5a93f3 0x127425184a90f12)) (q (w 0x27e63c7879113f2 0x1d8c522c27f1489 0x27e617089f90f0a 0x28c2531c0831201) (w 0xfc420b4a65912e 0x206e40d824694cf 0x1a8e15986a30d65 0x14a43c684db0f15)))) (q (q (q (w 0xb842b786a30b2e 0x186c12346a393f2 0x29a6243840e93f3 0x134a535c43b0819) (w 0x19e208ec159023a 0x1a8c3c94a6d8b96 0x29be46d89848d47 0x104a51fc2e1147d)) (q (w 0xe7419b4a719492 0x1a8c3be4a73863e 0x29d64b885788d47 0x171449e8a3b143d) (w 0x1ae451dc06b11da 0x196c50f4a778d6a 0x107232dc8ed00d6 0xb3a53cc031005a))) (q (q (w 0x9fc4844a7b83ea 0x29f6112830a9213 0x1ab253fc8870bd1 0x18fc22a46338c66) (w 0x17fc32f4a818d42 0x2a161f484569507 0x2a1e21683d311bd 0x2a26006800f0069)) (q (w 0x6ba545c33514d5 0x982546c195050a 0x2072547c25f040e 0x37209fc3bd027e) (w 0x14e42d643bd8286 0x220c1ff4a918986 0x16f409f4883848e 0xa0c136413f8062))))))) (q (q (q (q (q (q (w 0x2a5611a865c9527 0x179a41bc179106d 0xbd414f4a97846a 0x26417980de9533) (w 0x2a6e141886b04da 0xb9c1188933123d 0xa9410b89c89267 0x79c1534a9d8542)) (q (w 0x21043124a9f8542 0x2a8621a89109083 0x103a551c0cb0ef5 0x11bc4874aa58142) (w 0x162a554c3e9154f 0x264c02e8aab8756 0x2abe3158556955b 0x2ab616382c91559))) (q (q (w 0x2ac616582cd00b9 0x11a24f2c4a913c9 0x20fc4874ab3879e 0x20fe21983e7128a) (w 0x20e255ac5df0d41 0x1b5241cc32f065a 0x134a55bc97f0882 0x10d437a4ab991c2)) (q (w 0x2a42dc89449577 0x8aa2dcc3e7086a 0x9c0d781b3041e 0x242a011c0530046) (w 0x15bc41d420f8ac6 0x2af6173825c9077 0x46e08f811b1279 0xc3408c81171279)))) (q (q (q (w 0x14b446641178236 0x47e16f8a1c8237 0xdca296c49d0b59 0x3bc15043738632) (w 0x15b42cc845705b2 0x121c20948cd8946 0xa60148025143b 0xbbe17780c704bd)) (q (w 0x244255fc81b0af5 0x194e05484350ca6 0x11e423e82b5027d 0x97c5478a1f083a) (w 0x20d44748911048e 0x17e42fb887f0c32 0x6405483e701d2 0x56c11882790d82))) (q (q (w 0x4fe36780cb086e 0x75428089b10b15 0x1c9426482a700ea 0x16ac2d4866107ae) (w 0x19cc12f82d905b6 0x197c47685af0c56 0x127c37a841b0de6 0x1a54014863507de)) (q (w 0x105421b80cb027e 0x1440048007000a 0x1b3c118827900a6 0x10f44bf402982b6) (w 0x16ac22e849480a7 0x1bcc15085af0b1e 0xaac16c82e70cc2 0x20d4123825f0552))))) (q (q (q (q (w 0x3a42fc85f70c32 0x8c413c805100aa 0x10e4054815b0d9e 0xa400b80530db2) (w 0x1560028009000e 0x1c9403d8219054d 0x16ac25d84c3098a 0x198437985af0b52)) (q (w 0x1416c82db05ce 0x1b3c0288009000e 0x135c45f811a80a3 0x1ec0fc8901103a) (w 0x10ac1e9849d097a 0x11bc5098635085a 0x240038019000a 0xcaa03dc6c10d7a))) (q (q (w 0x46c1888161044a 0x21ec2e5824904ba 0x19e4035861b0c4e 0x1af400c86730cde) (w 0x1b3c11882790d82 0x6444584d28033 0x30406380c300f6 0x10e4054815b00aa)) (q (w 0xadc15a85af0de6 0x144118855b1442 0xa400b80530db2 0x9e40028009000e) (w 0x10fc36a40198d9e 0x1c01480170032 0x10ba00cc0050012 0x1544485402981ba)))) (q (q (q (w 0x186c44386a707fe 0x11ec21c82470c3e 0x1a52028c2b90152 0x643488051156e) (w 0x9e40048007000a 0x1c34786cf0462 0x16fa00cc0050012 0x14a445c4053865a)) (q (w 0x9e416d891280ab 0x30e15b8a1680f7 0x9e417280cf04bd 0x64363411b8462) (w 0x4fe0ea82a48033 0xa9a0b0c2b90615 0xc1a195c1cf05ee 0x225c4854479843e))) (q (q (w 0x73c15345018c72 0x1af60c984f28c6b 0xad412281db0615 0x1b0617b829e83b7) (w 0x1b1e12b82870cc5 0x1b3e1f4847707fd 0x1c00280270d8d 0x6436580250012)) (q (w 0x2400380050d1e 0x9621a89448033 0x9e31388ed04c5 0x7f610381fd0615) (w 0x67a103c8970c71 0x84411542638436 0x4cc09a85988d8f 0x14d425f85ac826b)))))) (q (q (q (q (q (w 0x1b5624e85aa8d97 0x1b661f7849f0835 0x1662379c2d904dd 0x243a392c56d0962) (w 0x298a443c0510aaa 0x221a445c2b5044a 0x12c420d488788f6 0x14331490187de)) (q (w 0x8e0118009000e 0x16aa331c0db04e9 0xd4c217491185b2 0xad40bd824c9227) (w 0x1b24142868e92ff 0x640048007000a 0x12c42e340058046 0x260a180de800f))) (q (q (w 0x92200cc0cb01d1 0x20da011c179046a 0x160a11ac32f065a 0xa1c0c142498572) (w 0x432364c25504b2 0x48c0854837824a 0x285e0f6822a9363 0x165255bc39d0709)) (q (w 0xcda560c56d0962 0x4941514ac38756 0x174401e4ac58256 0x8c4bf80ed07d6) (w 0x178a011c0a902b6 0x1441643eb800a 0x176002805c8ba3 0x26222f1c0051079)))) (q (q (q (w 0x144c9482d800a 0x262600289b8907b 0x1c7201cc0050071 0x1401b471d800a) (w 0x1ce0028072806f 0x1ba01ac0050069 0x14038406f800a 0x264e0028a2680e3)) (q (w 0x18424dcc0051429 0x144cd4611800a 0x2676002899c9337 0x2ac250ac0051511) (w 0x145564a27800a 0xc5e18b8a66800b 0x2ea533c2270bad 0x11f42694a89824e))) (q (q (w 0x9e412e4aad82b2 0x2c336425d8462 0x19b6396800d001e 0xdd61ba86490c0d) (w 0x432324cab308c9 0x2072558c0b70172 0x165c1e081350402 0x21cc0a580dc826b)) (q (w 0x3c349420192a6 0xf0639c800d0016 0x163a39cc57110b1 0x27a2166c5d1059a) (w 0x116c22a8139022a 0x3dc11f865c822b 0x176c2f286070b7e 0x4e404881130412))))) (q (q (q (q (w 0x115454285990776 0xfda09cc64b0ada 0x4ac02e43bb87ea 0x10f420643f7875a) (w 0x181e01f83628bb7 0xa1c01f48598886 0xb04161805c93d3 0x9ba559c2530587)) (q (w 0x13da131c27104c6 0xb1414f4ac78a22 0x2b2e142855c9593 0x2b361f783b70e49) (w 0x210a567c719013d 0x2b0a568c65d0c4a 0xc8419b4ac38642 0x2b5644b850895a7))) (q (q (w 0xcea56bc10908d1 0xfe44a58ad98642 0x11ec284494b809e 0x252e4a5874095b7) (w 0x10aa56ec15b0c79 0x81c1864adf899a 0x13bc0d6873095c3 0x215405b8367030e)) (q (w 0xc8419b875109be 0x252c3a2840d081e 0x224042804d009e 0x1cd2025c04b0116) (w 0x13bc05481b1050e 0x1d1456c83630496 0x258422087490e5a 0x1d443a0873109b6)))) (q (q (q (w 0x22c0448085009e 0x144c036404b8096 0x13e15c8246809b 0xa92025c04b0eb1) (w 0xc941a9406d8212 0x2260a984d2810b 0x22e12b80991059 0x118a125c3e71285)) (q (w 0xb9c421472d8706 0x1cd605e82588e63 0x1d062b482b10af5 0xefe474887b077d) (w 0x12de06484b70835 0x299a3a2c86b060d 0x8c41234749844a 0x23c23acc2b90ea3))) (q (q (w 0xc4242ac8ed0d6a 0x252e26b89438a9a 0x23ea4b0c32306a5 0x5ac0c348fb8946) (w 0xfb20b5c1b30362 0x9fc44343ed8866 0x105c4e18650910f 0x270e25483e708f6)) (q (w 0x1942533c55904dd 0x4c05d4ae388f6 0x274611889d095cb 0x134a130c23104c1) (w 0x24c2296c2d90a5a 0x274232493185b6 0x2ba60c6826c95cf 0x60a575c2c50b21))))))))) (q (q (q (q (q (q (q (q (w 0x2644324aed82da 0xacc2bd4aef92ae 0x2a413d824695e3 0x15a41598abe95e7) (w 0x2bde2b188f095eb 0x28ee3538a3b0d55 0x20b4045801104c5 0x2bee00880ba95f3)) (q (w 0x171a57ec2f504d9 0x9e44b54aff8952 0x1952580c2b912d7 0x344dc4b038bfe) (w 0x22ee02588ba9373 0x2c163c78195100d 0x199a004c09d0011 0x12c006800b001e))) (q (q (w 0xd941e38368960f 0xef604e83bc878f 0x268a584c3cd12c1 0x15bc37749a38ade) (w 0x2bc62b48af08ddf 0x2942001c31b0005 0x9fc0284a518aea 0x283e3718a0e80a3)) (q (w 0x24ca2dcc27b0b71 0x15bc380493384f2 0x2c2e12086a28e03 0x8d232dc4350cb5) (w 0x15940264235803e 0x4de04a8136809b 0x124e2498059092d 0x125e29e80790a7d)))) (q (q (q (w 0x14f6025812100b9 0x1cc229fc2310b71 0x164c58545b984fa 0x4de53c81368e63) (w 0x9d253cc9c50af1 0x2c1e08037006a 0x12c26289df001a 0x26e602589b893bf)) (q (w 0x26e2585c0510ecd 0x52442b4b0d843a 0x2c4610881b0961f 0xd941b383a30675) (w 0x3c00586909627 0x210a348c04b001a 0x249c07448419082 0x32c054815b1086))) (q (q (w 0x2c5613c84330462 0x16a258bc21f0a81 0x14d42d34b198a6e 0xbec58c4b1b8986) (w 0x2c764a287789633 0xa141538171033d 0x2c8609382d6963f 0x24d6054827f1269)) (q (w 0x243a591c19104d9 0x2c9621c815b1572 0x118c09283a90935 0x8ba593c2d308d6) (w 0x126a1cdc3c50736 0x11ac2318125074a 0x221c3b943c58736 0x2c50a4b298f42))))) (q (q (q (q (w 0xb6c5204a158096 0x1d943cb8b2b84fa 0x2c3c2d34b2d8f2a 0x42a587c04b0b56) (w 0x15c24d4b2f813a 0x118c092810a9663 0x52417f4b3388d6 0x2ad655a8578966b)) (q (w 0x9e44944b3787ce 0x172621985c89253 0x1e5259cc39f070d 0x2ad259dc7970472) (w 0x28d43d44b3d8472 0x270e21989c2946b 0x2cfe2b289790a11 0x1d025a0c18f035d))) (q (q (w 0x1e5c5a1c83b11e6 0x2d1e0da84f8968b 0x23ba5a4c65b09a5 0x2d2e2b1865111e6) (w 0xfa4bdc56312f5 0x1ba0d3c04b034e 0x145c3a04b4d81ae 0x28f25a8c897169f)) (q (w 0x2b25a9c2fd05f6 0x51423245c18b82 0xd1c2144b55829a 0x2d6608082a496af) (w 0x2cba5adc4770ca1 0x14ec2d64b2f8286 0x2d7e06c827496bb 0x2d861e683230709)))) (q (q (q (w 0xb3602582cd0b15 0x122c2468a271339 0x85c0e94b638096 0x17b42f941d389c6) (w 0x74e0e9850c8bdb 0x34005800f0cc1 0x15b440045f38096 0x159c40146618ac6)) (q (w 0x1bd2330c661102e 0x1bd62a985510952 0x1a625b2c48508d1 0x4443582830132) (w 0x27360a689cc96cf 0x2cba5b4c09901b9 0x21e42318b6b824a 0x2dbe1e88b6d88d6))) (q (q (w 0x1d02303c04b0c0d 0xb525b8ca43040e 0x12c1614b738256 0xeac1d684128587) (w 0x16a4586827496eb 0x12fc260893696ef 0x3c51b49378096 0x7cc12c4a378096)) (q (w 0x12c513858d16f3 0x137c26e868e96f7 0x2dfe0f8818696fb 0x12c244848500b9) (w 0x3401c84f29703 0x12c4dc800b001e 0x2e161a484f29707 0xa9414f8145106d)))))) (q (q (q (q (q (w 0xfae02583ea906f 0x1722e8c04b0ba1 0x12c42b405d8096 0x106025804090af) (w 0x209a01fc04b007d 0x12c2f148278096 0x218602588608bc7 0x3a41ec04b1079)) (q (w 0x12c005400f8096 0x36025800c8017 0x18424c9c04b1325 0x12c34e46118096) (w 0x266e025899a8d3b 0x289a4cec04b1339 0x12c0024a278096 0x21660258858800b))) (q (q (w 0x27a2559c04b1565 0x12c1fb49e98096 0x112435288768097 0x8641eb800a87ef) (w 0xa7a43bc5a90b56 0x1740a282c70392 0x18bc4d14b87821a 0xb1c41e4b898d66)) (q (w 0x175e1b685d69717 0x2e3616482c700b9 0x2e3e15281450219 0x19425c8c53b0b51) (w 0x280447d4b938a2e 0x5f41294b95947e 0x2e6644b83f6972f 0x289a5cdc2fb16b9)))) (q (q (q (w 0x2e762c6858b091e 0x2e7e2b985710f89 0x272a5d0c44111a9 0x10f42144ba3858e) (w 0x2e9e142803e974b 0x77c09a81190731 0x584186891f1216 0x158c31d86a70d6a)) (q (w 0xdf402e41198572 0x4d623284630202 0x1d820b0c19504e1 0x32c49a41df87ce) (w 0x247e17a85ac8733 0x2ea629c853b1429 0x2eae0cd82fb04d9 0x60a5d6c8971369))) (q (q (w 0x20b45d7c0bd00ae 0x137c26e8034905b 0x2ece1408b229763 0x6c40d781eb0455) (w 0x29045cc8638976b 0x173c01e4b998562 0x66c308842e976f 0x2c00680168c23)) (q (w 0x2c01c4bb9801e 0x26925ddc34d069e 0x2d1c14f4bbd8502 0x29e0538a62968f) (w 0x131406d84f1085d 0x2efe06c842e89e3 0x2ec255ccab907fd 0x2f0e4398bc181b2))))) (q (q (q (q (w 0x198a5e2c2b90619 0x2d7c5d8466385fa 0x130c0054bb184ea 0x14e45c24bc7977e) (w 0xbf406a8274970b 0x2f2e2378b249793 0x2f1e5df84c5178d 0x2ea4e4c1751391)) (q (w 0x3a5e6c4110d7e 0x2d5a5e7c2fb05fa 0x22f40744b578876 0xa4a5e8c0a1048e) (w 0xacc57886338c66 0x2f560cd8bb097a7 0xa9c4e681e703a9 0x130c50a41e7828e))) (q (q (w 0x2f5e4a98873098a 0x13ca5ecc2d306c5 0x3c44fd4bdb8696 0x2f7629985ac93f7) (w 0x1fba5a0c17d1681 0x2f7e44683fd07d2 0x2f86324891908d1 0x2f8e0a48143054d)) (q (w 0x1f825acc2c316b1 0x10dc3b649f193e2 0x1fd24f8c9f10866 0x15944084be58952) (w 0x12a43f84be78ac6 0x205c25487f697d3 0x2fb6143825297d7 0x203a5cbc287172d)))) (q (q (q (w 0x1f025f7c5630ad6 0x1dca5f8c7c307ce 0x2fce3e387a114aa 0x42a472c23311c9) (w 0xbec0064bf58242 0x5142334bf785fa 0x2fbc40b4bf9829a 0x2fee5f4859897df)) (q (w 0x203a5f3cbe717dd 0x325f7c5170a22 0xd425fec2f705f2 0x16c16a4bff8842) (w 0x15cc40742d580b2 0x2fd2600c7210f9a 0x15cc4084bf58136 0x15ac3e44c038f9e))) (q (q (w 0x7da601cc030ade 0xc741a84c05830a 0x3c005871c980f 0x2bc2605c4b91813) (w 0x203440987a50a22 0xc7c0394c0d8f96 0x1e417f4c0f9232 0x8cc15582929823)) (q (w 0x6e00d86c49827 0x17260ac5130fe5 0x2dc05a82d103ee 0x1e941198292982f) (w 0x144c5e94c198f96 0x1f2c40687a50466 0x30761de842e9837 0x30525e9c23317a5))))))) (q (q (q (q (q (q (w 0xf3c56b4c1587ce 0x303c2314c1f8016 0xb0c12c4c0f908a 0x4940a2810a9843) (w 0x51448c846a9847 0x27c0374c2580ee 0x25ee254897a984f 0x1f22614c21f0b4d)) (q (w 0x4ac12c4c2b8a12 0x14243d14c2d8252 0xf9c3fb4985930a 0x2c943bd4c2f8fd6) (w 0x10a2618c7ed0f52 0x138c6134c338976 0x30960a68c24984f 0x7da09fc2f1027d))) (q (q (w 0x1ca61ac2170422 0x14a440248e391c6 0x15f42848986986f 0x30e6005810a930f) (w 0x1f2261dc48707c9 0xb843e64c3d85c2 0xcdc1d48462987f 0x10e43f44c4194e6)) (q (w 0x66c13a4c438eee 0x311e0a38bf4988b 0x1eba624cbe114d2 0x30f446342ed85da) (w 0x258c59d4c3d8fe6 0x118c623846892c7 0x10b404c871c9677 0x313617387aa9897)))) (q (q (q (w 0x94a627c3d11231 0x313c2314c518302 0x145c5784c538b5a 0x151603a854498ab) (w 0x315e3e386ef0f69 0x1ee262cc0990069 0xb6c3d74c5b8472 0x317e23d87e098bb)) (q (w 0xa4a630c2390ec1 0x25143b94c6385b6 0x15446314c658fe2 0x319e140825298c7) (w 0x2052516ca2d0fd9 0xb843e34be597ca 0x1f3423d87c098d3 0x28ae51587ce98d7))) (q (q (w 0x1f22636c09d0069 0xd4a380c7010b8e 0x2854139435387a6 0xb843df4c6f9372) (w 0xac415c879698e3 0x1f3c107879698e7 0x31d6376857d0562 0x31de44d88f31075)) (q (w 0x1fda63cc47b1011 0x31e43f24c5f98be 0x281650287d298f7 0x1a6263ec2db0f69) (w 0x31fe141825702de 0x2464640c07717e9 0x9b2641cb3b17c2 0x1e42654c858336))))) (q (q (q (q (w 0x321e35187808997 0x1f944028c790099 0x322e23d87e69913 0x248a646c1d1054d) (w 0x1ed2647c5650572 0x17344914c9185ce 0x16522e6c5650a26 0x118445b4923986e)) (q (w 0x22de47787b688c3 0x22da649c2e70f71 0xb0c14f45c78b8e 0x325e1eb8542992b) (w 0x3252427c2c7109d 0x2c0264acc2103ca 0xb845154c998c36 0x3c083846a9937))) (q (q (w 0x1b9c08c880e993b 0x75264fc7530e3e 0x328615082a5042e 0x3a598c05b1661) (w 0xdfc0394ca386fe 0x329e54f8b80994b 0x244e0078a151225 0x28da654cb09085d)) (q (w 0xe7c24d4a378016 0xa842358b810256 0x32ae0848845153e 0x118c080837b00b9) (w 0x2e042094cad88ca 0x23d647a8596995f 0xa9c11081070019 0xbcc178800c9963)))) (q (q (q (w 0x32d616385e29967 0x1f42652cca51051 0xe1c56b4cb788f6 0x32ee65b87dc9973) (w 0x2a7c16081090e69 0x2e042324cbd80ae 0x324e6498814997f 0x2022660cc910b31)) (q (w 0xa42661ccc10ac6 0x32ba662c2b30466 0x2e045384caf8172 0x1a0c35b4cc7997e) (w 0x332e41d87969993 0x2bb2666c0b70825 0x178c09a4aed83ca 0x33460e5805c999f))) (q (q (w 0xaee28c82bb1381 0xa8414f810119a1 0x334651385908a33 0x334e03f80810621) (w 0x2a09acb810269 0xa9c66ac4bd039e 0x335e0848cab1132 0x1a525accb5900b9)) (q (w 0x1cc1c34cd988f6 0x33761608c5099b7 0x337e041807f09b1 0xa92670c4a90fa5) (w 0x1eba671c2c70396 0x2f842094ce587ce 0x33a60e2829e99cf 0xa82675c2330bbd)))))) (q (q (q (q (q (w 0x2d8c1664ced842e 0x33be117836096c7 0x1416080850516b1 0x6a2678c37d1719) (w 0x27d2679c1f103da 0x42403949f58ade 0x8540b881a099eb 0x33e60e5806c99ef)) (q (w 0x103c2068a4917c1 0x33f61f5858e99f7 0x8d267fc5d1091a 0x29043e142358146) (w 0x15c6574d018fee 0x4244b7806c995f 0x340e271807092df 0x31ac64585150e81))) (q (q (w 0x24ea682cc01130e 0x203a49dcc39001e 0x4c1c34c8b9916 0x329e22e8ca69a0f) (w 0x34263f08adb0fed 0x33aa685c2390cb9 0x5145fa4ceb8ae6 0x3312686c4650826)) (q (w 0xe7c2354cc58ad2 0xbe4655806e9a1f 0x344e1d684629a23 0x16b25e9c56917a5) (w 0x31ec44d4d158a82 0x26146154d178f8e 0x11ac1cf8464930b 0x2dba486c09d121a)))) (q (q (q (w 0x1d42a04b6f87aa 0x6046334c2b80ee 0x346e2f185891a33 0x1ebc3ca890f0ecd) (w 0x7ec09781c29a3b 0x172097c30b061a 0x7ee0f881c38246 0x4c1bf810b08d5)) (q (w 0x1dc608437f80ee 0x347e4cf85909823 0x1dd2690c15b0ee9 0xe1a691c7f31086) (w 0x24d43b14d2587a2 0x18ca693c7850efa 0x15a4158874105b6 0x11ec59b46338472))) (q (q (w 0x34a616c85ac966f 0x11aa11ac0ab0469 0x2c5a5b5c46316d6 0x34ae2d385ab16de) (w 0x34b62148b0916d5 0x372176c2ed0f81 0x138462c4d2f8026 0xa0c2718c7f04c6)) (q (w 0x34b6696842a9a63 0x34b22f4c6090bd1 0x14d42f94d33887a 0x34de62c86989a6b) (w 0xc9c5e78b6b1139 0x1cc6774d3986fe 0x304458b4cef8072 0x33ca69dc5ab0b4e))))) (q (q (q (q (w 0x1492679c6e102e6 0x30fc5224d3d875a 0x1fac40b87790f4e 0x1dc2a24c3f8f9a) (w 0xd0c1c38b6a8a8b 0x2c2460e4d3f868e 0x34d260ec46508c6 0x16ac2d38b1905fa)) (q (w 0x29fe53f83fc9a6b 0x1e843b98c691489 0x3641314d418fca 0x289c0f9858c9a87) (w 0x11aa6a2c48b0bc6 0xf926a3c0131a4a 0x291434a437f86fe 0x2f3c5fb800b0cda))) (q (q (w 0xb6469a853516a6 0x2d4e2d582fd043e 0x20cc2c584ff08cd 0x29143b744ff8b5e) (w 0x221a5e7c7c30fc2 0x1443bd48879196 0x2136426825497ef 0x34d604d81210179)) (q (w 0x95412b82d503f5 0x2fdc3d441fb9a6a 0x8cc028877285ab 0x4625fbc7e50f42) (w 0xef4215411993f2 0x286435a49f9887e 0x35262d8855c9433 0x5140a48ca908d5)))) (q (q (q (w 0x1d9a489c43f1226 0x1f1a654c2391482 0x1443b44bf797ee 0x2cc45b982549a97) (w 0x1fc42c084650142 0xac43eb895f03f6 0x1f943e385690a2e 0x2cac3d64b7397ee)) (q (w 0x172c5954d4d8ed6 0x1dcc3da8d4f8d5a 0x2dcc14187c71a2e 0x24aa5b9c80917ee) (w 0x22c4495c23904fa 0x1f843d7876d1482 0x31743d7876d04fa 0x345e16d876697ef))) (q (q (w 0x13626a8cc110b59 0x2d4c2d34d5394c6 0x295c50088c696a7 0x1e6c3b682e11aab) (w 0x284a6abc7e10fda 0x2644189881d044e 0x186447485c50c72 0xb7c16e86170c3e)) (q (w 0x9fc52289091452 0xf9c219815b0152 0x2502509c2ab0466 0x3ac20e83290076) (w 0x21fc2fe86091316 0x9f449586250c52 0xf9c219815b0196 0x9e413e8764883b)))))))) (q (q (q (q (q (q (q (w 0x250635988b88c13 0x2106054827b1081 0x24b2514c4a91691 0x14dc489492d87e6) (w 0x169c69585ab1636 0x226c1038a429227 0x26be4d787e09487 0x1ebc3ca8a2f0ecd)) (q (w 0x2dcc2d78d3a945f 0x295445889d09693 0x1f843cd876d1a57 0x2f3e5e7879c9ab3) (w 0x1dca6accd590f5d 0x10743b248419082 0x2f3c6ac8a2f1082 0x21043d5441d92c6))) (q (q (w 0x10745e787c10f2e 0x267415489630886 0x11b4245848d045e 0x14d417f814509fe) (w 0x16ac10f82d91692 0x244c2ae82771066 0x10765b985af0ab6 0xf44231848d06fd)) (q (w 0x110c1e583631066 0x2e9c2ad8913162e 0x107417e88570aba 0x2dcc2d785ab1066) (w 0x2dcc2d7841d16a6 0x2d8c1418d3a86ff 0x2dcc2d7855d06fe 0x1eac2548aba86ff)))) (q (q (q (w 0x1f0c5f887cf0ed2 0x12a4592441d8f82 0x2fc43e787970ed2 0x1ea227fc7c10f86) (w 0x2fec1ff877b0152 0x19742ef86b30c9a 0x355c64d8bcf07ce 0x21064b189f1083a)) (q (w 0x20ec35d85cb17e5 0x30dc1bf8c9b10af 0x244e21f87df0f7e 0x1ea255dc9210f15) (w 0x210258bc77b148a 0x244e1bf8c031226 0x10ac2148d3f1a59 0xdfc60188411226))) (q (q (w 0x21065b9848b08da 0x1d7c3bd8a130f51 0x244e3fc86f10e52 0x286641d8a19179d) (w 0x2b725a4c23305c2 0x1e743b28ccb0952 0x355c4898c371692 0x215a27fc4ff1806)) (q (w 0x1f7c3df8c3705c2 0x158421884ff087e 0xdfc420846d050a 0x1f3a27fc37f190e) (w 0x1dca420c7ed1226 0x171425484d302b6 0x27c43f8883b0d72 0x11b440587c7186e))))) (q (q (q (q (w 0x1e2c21f887c90af 0x13fc1bf88570fae 0x215e1d0852289ff 0x10746ab8c9b1431) (w 0xb3a20ec84112c6 0x244e42b85910246 0x2cbc085814504dd 0x118c4ac891300ae)) (q (w 0x30dc20e828508ca 0x13fc6018c871082 0x258220ec37f16e6 0x10ac2178077087e) (w 0x244c02b8b2f0216 0x1074232846312b2 0x24aa20ec4ff16e6 0x28b43de8239155e))) (q (q (w 0x21063fc87cf0ef6 0x1f843b6892b0f5d 0x258663287b49227 0x2bfa50cc3e717d2) (w 0x1eac3e484a9135a 0x27c43e18bf10ed2 0x1fc44768a18935b 0x244c41d8a198d6a)) (q (w 0x26b441d86b50c4e 0xdfc6018841186e 0x5bc12b484193e2 0x118c69a832709ca) (w 0x13fc420828308ca 0x27e460e4841883a 0x27e619384e4935b 0xa0c63f825702fa)))) (q (q (q (w 0x11942318d35135a 0x107627f841d1082 0x1dca27fc37f1015 0x1fc43d088419426) (w 0x1b8c38d874f0fca 0x289c12a49ad8f8e 0x11942318d3506fa 0x2d8c1418d311a36)) (q (w 0x1f9256ecb73083a 0x15bc64d8bfb1432 0xdfc56e87c713e2 0x1e0a27fc9ad09fe) (w 0x142c0fb49ad850a 0x11942f185890b0a 0xa241de81a7034a 0xe6c1698a25174e))) (q (q (w 0x10ac2b0855b16d6 0x13fc3ef81a5887e 0x69e1bf8b73083a 0xdfe3cc8a570ed5) (w 0x1e6450cca450ed5 0x35040d34add98e2 0x107427f81a50f7e 0xb4c1b441a596e6)) (q (w 0x15845b589e90736 0x13fc3eb843f0856 0xbf449d41a5834a 0x10760aa84d2834f) (w 0x20418944ff8956 0x7d4025493b80fe 0xc7e18f8ab68097 0x2ffa1b9c38f06e5)))))) (q (q (q (q (q (w 0x121c206438f87a6 0x2d261478c9a956f 0x2112472c56911c9 0x66c4c94b53983e) (w 0x279614789e49327 0x1bd2494c2311251 0x8cc57a46f5886e 0x2db625d8b6c95eb)) (q (w 0x24d22e4c46f0b91 0x102c64149358872 0x2fa602d8c9496e7 0x2dea4efc4c313bd) (w 0x1d40f34b7b80b6 0x2ffe6248ab683cf 0x43a60ec48714e1 0x1c844c3410f970e))) (q (q (w 0x2e1e0198cee930f 0x306a510c27f1441 0x141402e47218e42 0x306e2aa8c628a0b) (w 0x4e2504c5711411 0x9fc0114139803a 0x307e2708c268047 0x2f520f3c14d03cd)) (q (w 0x12f46054bd585f6 0x2ffe2438bfe9817 0x2b32613c0111a85 0x440874acd8ada) (w 0x2e661478b98821f 0x4e21ccc4330731 0x11f41ff413987d2 0x298c26b40ab8156)))) (q (q (q (w 0x312662e8d5888fb 0x27f2631c4430abd 0x9e44b5824702f2 0x31c6006869493fb) (w 0x20fa641c27f0ecd 0x1a2229fc53f1156 0x22ae005800f001a 0x31c6005800f18e1)) (q (w 0x32563bd89450f79 0x326e336853f0781 0x31ac28988db0af1 0x332e3e48c010f9a) (w 0x1f1c371871b1081 0x21063f887e50e9e 0x1dea677c94f13a1 0x17a44a249099212))) (q (q (w 0x56c46d4d3b8472 0x168c5918c6e91b7 0x24aa69fcacb050a 0xfb26a0c945129e) (w 0x1dca6a1c6b511da 0xf9c21987b51a82 0x28434c4d598fe2 0x2d3c353806b127a)) (q (w 0x16a42d78c791012 0x2ecc5258a93043a 0x2c1c6ac828305f6 0x69424e84bf0982) (w 0x1f9421987a10f8e 0x342c3da4b4f8fe2 0x23b41f680c1113a 0x15bc38486b50d66))))) (q (q (q (q (w 0x2d3c265880b131a 0x1fc43e387a107ce 0x69424e88410fca 0x24ac49380189083) (w 0x201a5a7c15b04fa 0x8e432248419082 0x15bc40b46458ade 0x2c7c13a4d0b8ad2)) (q (w 0xa742864b1f84de 0x20a42358b311a7a 0x12fc36583810a6a 0x340e2708d029ab3) (w 0x344464ec3831939 0x2ca26adc0750982 0x145c2c186a700d6 0x160e3f28c7b0572))) (q (q (w 0x2ca60838c8d1ab5 0xcae68181090655 0x202263dc2f91651 0x16322c1c7a10b06) (w 0xe6265ac58b196a 0x127448843998bfe 0x1dcc29fcb150a7e 0x1e2c2d78acb0f6a)) (q (w 0x186c01149118fca 0x1fc258ac06b0bf6 0x160e3d085831222 0x10cc49a8a83143d) (w 0xdc1798b529223 0x1384137821b031a 0x1dca50fc2851272 0x1d3c38d86e3162a)))) (q (q (q (w 0x287c3da4a838866 0x2444065846d0182 0x2bfc40287730c9e 0x12a44208a830d6a) (w 0x1f942c1878b1016 0x55c26945838fe2 0x160e2c187a09223 0x287e26082f90b55)) (q (w 0xb8e17182250621 0x15f2541c2b714c5 0xae423d80510aa6 0x752028c8170ef6) (w 0x1cf41e04d03953e 0x254239ec9b9142a 0x16026aec3e708f6 0x16063dd87b70aca))) (q (q (w 0x178c575851b0a09 0x149469e88528a0b 0x214e1be82c28a4b 0x1c403780350e89) (w 0x141467c8ba3006e 0x7c40364505858a 0x32523a2caed0306 0x127443d88e91986)) (q (w 0xdf449e846b0c9a 0xf9c12b8ab30142 0x27c38c846a992b 0x424161824f06fa) (w 0x132c4e6830699f3 0x325467c896f0542 0x34c4404874508f6 0x1f9408484331242))))))) (q (q (q (q (q (q (w 0x138c28285b10cce 0x1d16420858309c2 0x2ca25b1c5af16c5 0x3256195800d17fa) (w 0x356464a8d5b160d 0x160c3a2832b16c6 0xf9c47547459082 0x25bc429846a91d7)) (q (w 0x30dc2ce48538212 0x60469a8ca096c7 0xb141438bed04aa 0x1e2c3a288410b06) (w 0x33e62548cc2992b 0xa9269ec5b11241 0x22c0048aed04a2 0x357e14182630d32))) (q (q (w 0x1a8443d8cf91015 0x357c404847b0af2 0x2fbc3f28be71a7a 0x1d142c18841192a) (w 0xb1414186e0992b 0x33e664a85831082 0xd5c3eb885906bd 0xe9c5fc830700f2)) (q (w 0x2d6442b8ac90756 0x267c39a817f02da 0x1d1400a801115d6 0x21041628b9719f2) (w 0x1cd21abcc950b06 0x4424685e302fe 0x21042c182c506ae 0x2b8c3c8417f992a)))) (q (q (q (w 0x12a42ca86b3112e 0x34f43c98bef186e 0x160c0bf87e517ce 0x1b439a417f8e8a) (w 0x267c2f18d4503d2 0xb142d7858d0b1e 0x227400482a686af 0x32f2246c84105ea)) (q (w 0x2ecc24681d503ca 0x11a2246c84105ea 0xb8a42cc29b13f2 0x129c2f2827d02b6) (w 0x319427f85bf0ee6 0x17142e5823d0476 0x1aac3568b3711da 0x14242b2832d0d4e))) (q (q (w 0x20143da88091912 0xf9c371871b0e9e 0xd5c5f78c790866 0x21042c1874502fe) (w 0x1d140bf848d0b7f 0xbd4574448d8b06 0x1f9424685bf0e8b 0x5fc2c18841050e)) (q (w 0x8ec029417f8f16 0x1ac2f383fd047a 0x5fe0bf87f080a7 0xf9c01283990cbd) (w 0x123640d857c8733 0x9c22c1cd350549 0x2b5a2dfc035006e 0x21062c48b8d06fa))))) (q (q (q (q (w 0x199a4fcccff1969 0x25ba574c4e309c2 0x210444c82a519aa 0x20244fc8ae90212) (w 0x7d416b484182fe 0x2ba610981b093f3 0x15dc2b1897d1985 0x10a45848462966f)) (q (w 0xbc41798b0696b3 0xaa40e7806c960f 0x127425e8b370016 0x211259bc1091132) (w 0x202c59b896f13ae 0x335c0848899160e 0x11ec27084e30cce 0x1f940bf88410aee))) (q (q (w 0xdf4292850c9083 0x73c03682c30582 0x12f4583800b08f2 0x335c08488531132) (w 0x138c27085050cce 0x11aa292c17f1082 0x10ac1918841877a 0x32445b148538852)) (q (w 0x22f645e893492df 0x1eda05fc127017d 0x9e448a4b078a22 0x16240e282a4922b) (w 0x1df259bc5e308ba 0xbc45914b6384f2 0x12f40068c0a9647 0x99c14f4bb38972)))) (q (q (q (w 0x2d642ad85610b12 0x7b40ae4b598856 0xd1c6598cb1053e 0x1c740b9817516b2) (w 0x2d1a5acc429064a 0x21625a3c50f0b0e 0xb1c0ae822102ea 0x1acc33f8b470b22)) (q (w 0x9a43ec856b0b2a 0x156c2b0842d166e 0xbc425c849d010a 0x21661b817f1766) (w 0x5761b283211625 0x9a64c4817304e9 0x202c01f815d0109 0x2ecc1788269084e))) (q (q (w 0x125c0bf88d516b2 0x1dc59c40858a4a 0xef406e846b08ca 0x8a134c42b10a6) (w 0x1d3c3b987a10872 0x21f43f286e30e36 0x1ad403585fb0c36 0x12743c5880b12de)) (q (w 0x14940bf808504d2 0x21621f87d68047 0x14944ac802302fe 0x9a621c8b148047) (w 0x156a16ac23105a9 0x8e01185258b62 0x1d3e2358b3908c9 0x10ac1a38343077a)))))) (q (q (q (q (q (w 0x21401148538852 0x29143e3402382fe 0x216663487730f42 0x9ca4c4c9b91769) (w 0x1044c481911622 0x12f425c88d50846 0xa140bf8023034a 0x2c4c21f88d49627)) (q (w 0x5bc5d74b1382fe 0xa0c57c8c2718fe 0x8c0bf8b13190e 0x2c4e48a879a95f3) (w 0x1eba56ecadd0f7d 0x1f0259bc76d04fa 0xbb43b6879b14aa 0x28ac58b87ec85db))) (q (q (w 0xb9c12f4b178f9e 0x172c42c82ec9673 0x21f458b8c570d76 0x12740bf87d7087e) (w 0x8e57c8023034a 0xd9c1b283a3045d 0x10e40ad894a85db 0x8e011878a86cf)) (q (w 0x10a42158b091081 0x1f4421c876a9083 0x252e05480ec90b3 0x1e9a16ac2d50f51) (w 0x83a57cc779126a 0x1e543b3820f910e 0x3744d4488788f6 0x11ec10749a98e3a)))) (q (q (q (w 0x2c2667682a4841f 0x2d1e01c8035085d 0x212c17c8b291855 0xfc5124b2980ee) (w 0x2c9c06e843f11aa 0x2ca450a82f71956 0xd1c58785af078a 0x1f5c21f8c330856)) (q (w 0x5fc01184bb034a 0x1d403b8c9c82ff 0x32ac646806e834b 0x1232512c1a5020e) (w 0x9d2587c23104f2 0x8c45794b598012 0x2ebe2b188f495e7 0x1c25d9cce50f61))) (q (q (w 0x21140e681c5195a 0x166447989c0838b 0x323c40241cd8ac6 0xf9c01249c18f42) (w 0x23d629388f497f3 0x163a605c231076d 0xa145914c27858a 0x30ce3048c829647)) (q (w 0x31e626f84dd0d11 0x31e4311848b1089 0x2692641c17f09b6 0xd740d84c89850a) (w 0xe6c1b1435d8ac2 0x118c60780390066 0xcc1b14c95908a 0x8bc3118c9d8072))))) (q (q (q (q (w 0x136c64a848b1876 0x5fc64184dd09be 0x320e29487e69877 0x31e459383c51939) (w 0x32ac64ec4dd09be 0x118a65ac17f1876 0x32f603c80771946 0x32ac4228a9f0bc5)) (q (w 0x137426f80730212 0x31e265ac17f196a 0x137426f84db192a 0x25ea63cc84502fe) (w 0x25ee3f9880f1916 0x181a64ecc9d02fd 0x332445c4cc38692 0x15ac2888cc989ee))) (q (q (w 0x15ac6644cd58a52 0x335e10f85429993 0x424311cd0f0c45 0x30ec26d8c9d18f2) (w 0x7241524c3b82fe 0x32762948cc898f3 0x13cc0ca86070f05 0x1dc65a8cc9860e)) (q (w 0xe6c42283e500f2 0x42423583cd07a2 0x5fc26f84dd00e6 0x4ac0364c3b9876) (w 0x1b6598849b03aa 0x21124eac05913a9 0x179a311c1090c46 0x90e33d84e90486)))) (q (q (q (w 0x1ea43de89d10ef5 0x340c1534cb58ff2 0x33b617387ba99cb 0x25f62b1897d0b29) (w 0x1c267cc07519c9 0x33fe64b821911b2 0x13cc038821511b1 0x13ca67fccff1706)) (q (w 0x335e67f88bb19ae 0x2d4c67283e51991 0xf241eb80730212 0x137461d8cd700f2) (w 0x2d4e0bf84db09be 0x27c2b0824f017d 0x42421384211612 0xf4c01c8b83099e))) (q (q (w 0x137461d8b5309d6 0x245205fc17f09be 0xfc0ae44278c4e 0x32e2275c34b087e) (w 0x33e248ac9d513ae 0x136c05f8107029a 0x2fe0bf8c3b09be 0xf941b183a5045d)) (q (w 0xcc0398689192a 0x5fc26e84db0072 0x275e26f817e8d13 0xbdc5ae4b538d12) (w 0xddc419806c9877 0x2c23585390702 0x30ec0088109108a 0x2d4c036c17f017e)))))))))) (q (q (q (q (q (q (w 0x10cc6ae866c96a7 0x2ee439e8c710d22 0x332626e80709973 0x32e41ab8c9b0ced) (w 0x31c45c185330b3e 0x5fc6648bb9001e 0x2d4c25f84bb093a 0xa1c1ae4357817e)) (q (w 0x11b449e878686bb 0x1a0c27e836b15ae 0x249435386a900d6 0x322c47546778aca) (w 0x19dc3c848eb8fe6 0x38404f80a111d6 0x1e145f7810913e2 0x13cc19e835106ba))) (q (q (w 0x6d41068215122a 0x2e4415488d90b5e 0x2c2429d82f70656 0xd5c00981090016) (w 0x12ec24e817f09be 0x83605f8b53097e 0x1a2425f8cc90e79 0x83412d80bf02fe)) (q (w 0xcac141891486af 0x21dc39e85af1756 0x1b446c82a1097e 0x137c1ab80130212) (w 0x5fc106825b05ea 0xbe467c406d817e 0x2f7426f8107041b 0x2fc03684c105f2)))) (q (q (q (w 0x136c2a1406d82fe 0xe401b807109e6 0x1eac012876886af 0x963e187c117e2) (w 0x230a2a1c82d0d31 0xa242ae4677897e 0x20b607187728d13 0x1f5a43bc2b90489)) (q (w 0xc9c3a7491593ee 0xbfc2d2814508d6 0x97c4588bc4924b 0x322e22087d696a7) (w 0x1e5a64dc28719b9 0x143265cc7410492 0x2cb266bca731586 0x1ab430d85cb009e))) (q (q (w 0x32e4027c9630d4e 0x1e9c69587f699bb 0x33fe3e687bb0ef2 0x186c2e588771659) (w 0x21de4b186a70d5a 0x1d0265cc5171971 0x110443e4d039a9e 0x1eec16d8cfe9a1f)) (q (w 0x8bc1af4d2b8f9a 0x1dcc68187b49a8b 0x353e28b87c71a07 0x120c05885f10cd5) (w 0x17142698395023a 0x2d3c314824107e6 0x10dc4958cff1a82 0x1de43fb82db02b6))))) (q (q (q (q (w 0x11246a787cd0f76 0x12ec24e85af07f2 0x2cec20740b1922a 0xbfc45d8b1087e7) (w 0x33cc0d045f19822 0x1d40a28bb5197e 0x2d4a335c2870be2 0x1da43cb80cb02b6)) (q (w 0x2ba2588c7c30f56 0x2cca574c989161a 0x1b2c1e88b0d92b2 0x6821e8c5ad15d2) (w 0x1d46158bb509c6 0x6862d6828707a2 0xf4668189631621 0x343c1e88c7d0f8d))) (q (q (w 0x158413b85170f16 0x6821e8c7d70882 0x3ac01d87910cd6 0x32c67f86290bfa) (w 0x56c13e84371256 0x1eec3bc87f705b6 0x24542d783d10f9a 0x244097403b8162)) (q (w 0x3314472815902c6 0x2cb463e82b9178a 0x21dc31685cb0f8e 0x32e435086ad009e) (w 0x158413b878b1a1e 0x76440484f5087a 0x214c2328cbf08da 0x10f44328d33077a)))) (q (q (q (w 0x24542d784490076 0x206c124403b8162 0x2c603b8d5a809f 0x4be005800f0065) (w 0xe0423584e119e9 0x343c3c541a1897e 0x3ac4968bb687a3 0x57c55f85fb0486)) (q (w 0x159415c82310d4e 0x199c0ad84370196 0x1fc43da87a11382 0x1b8c38d8773100a) (w 0xca4199856104ee 0x2fbc22083d1179a 0xe4176424392b2 0x2c007812f07a3))) (q (q (w 0xcac27180b10342 0xec48a85af0486 0x206a058c7d70882 0xae4124823104f2) (w 0x19ae15c8b0e8487 0xcac27181a11429 0x12ec21e88408343 0x2ca40d088530162)) (q (w 0x2c425d843d10ca 0x202401d89150b5e 0x3a01dc9150b5e 0x16b2058c4bf0982) (w 0x2e843c541a185f6 0xee01d832b8fae 0x206e65184df19b5 0x9bc5d5800919c9)))))) (q (q (q (q (w 0x2ed2420c2f509be 0x206c5994853832a 0x24560eb8c049037 0x16fa4e0c2d1198e) (w 0x2704657869b1a72 0x16bc28f8853045a 0xec26f8b9b0aba 0x270617d8b908d37)) (q (w 0x15742d18c8518dd 0x10434d84bf0982 0x9ba34dc03b1082 0x118c004855d0b46) (w 0x29cc2b0840517c2 0x329c655469b8d36 0x210655b840d179a 0x19dc50f89c10e79))) (q (q (w 0xec17a88410ab2 0x305a420c28304b6 0x1e40eb822d0a3e 0x31120ebc0130e9e) (w 0x12fc260800b05f6 0x1214524809903ae 0x2adc2068411179a 0x75e01d84df030a)) (q (w 0x16ac02d8057034d 0xec4e08677198e 0x69c26088aa834f 0x75c2ac86771382) (w 0xa0c142803b1082 0x2b5c038873c834f 0x310424284bf0982 0x137c12d84dd15a6)))) (w 0xebca730076 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,337809006997422084),(2,9445872493556225515707),(3,1720444883825287255),(4,14362566807),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,963876983758012502),(12,693273021577830176428665282580),(13,153937533927429),(16,1459212463857246274),(17,1144051209986597076),(18,103371053738379729923981370),(19,8539483772414766191041708695150614),(20,8191322751510791831698),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(29,1148554809613967573),(30,2162697),(31,1376393),(32,1638537),(36,15089778950057228369924),(37,15906611389),(38,37782879880568485488246852),(39,309517654212945820042580606996),(40,14020669548871532847157),(41,69958675696879025651214885177293586436),(42,210015244607550),(46,13691617436),(51,14942214005766452543494),(52,1153061708111864030),(53,3449173),(54,136903896236219),(55,106663500832914),(56,106664373272722),(57,113812473921682),(61,1441184320042999840),(66,136904634474711),(67,1319068),(68,12986931216839937875993),(69,954864288220348567),(74,12617996333166656446483),(82,93091900048575593386844185),(83,1724205376501026591808506092896260),(85,12544182333624451244061),(86,10182836931263069331474),(87,10182981046451145187346),(88,1148540515224412334),(93,98966516703378),(94,116558702747794),(95,1144051209248342203),(97,11363577186163293044765),(104,1582161660512826952449269436645382),(105,10256777031044749778962),(110,100066162565266),(111,117658348609682),(112,117659959279767),(135,9335034398176925941915),(138,31606333380699177568241962379605092994321309892614),(139,841895944026646574139248672797),(140,172884212840928843907943289145971823394820),(141,1396163716932083743),(142,1585318751786737685),(143,1441184320110108703),(151,927837191622869129),(154,8670969634171584471212),(155,38094200016439021313676652965723364259997073760260),(156,4650225346454036132294450151205226163478855686),(159,579413671530262612657850040474),(160,125731753507048062728749078),(174,972894081235075208),(176,1040432681274646678),(181,6789212563826609037448),(191,136904634491092),(193,94569275629730),(194,98967322140834),(195,98967590576290),(197,161631296610338),(206,819750800968704162),(207,1035923583082487970),(208,1148548761762848943),(210,8670969634170376511647),(211,5172631013800981158220225293263031),(225,112162871017627),(226,8191345281054136459435),(227,8781713157803979694253),(230,4686036004055584063548),(233,71939794188730202729169068),(235,631424683748448231834477093047),(237,96725429042773705840017453),(239,36875705882496648893481010),(240,1441182670104338464),(241,1450155),(243,1053964920901877919),(253,9298113878537547456667),(254,1441184869865873447),(256,8523364153085176234130),(259,3121473),(261,128452426897000134244384806),(262,9408893422719886155930),(263,572025877857476633),(277,11879694508),(278,11879694504),(279,14027440332),(282,25692219556204164505796614),(289,4612172457768370216980),(292,1711436585126035509),(293,6937099128260968175037560423899221),(302,1396149973036736550),(304,11437233557519181594646),(305,8486331036854419472534),(308,127242578699636776481374212),(349,208915733127213),(351,1720444884831682591),(353,112162871140533),(358,1153060608600146101),(360,138551150198964),(361,14228742341),(362,9371756706655000764471),(369,1441182670775509024),(374,972890782700191880),(375,93696436745360302324047897),(384,139650796044470),(385,1121514519010992287),(395,12617996333166656790595),(399,119860593516741),(405,136904634441911),(408,179225630400578),(411,112163609419970),(412,116561655931074),(413,116561924366530),(416,1720444884026351671),(424,963883583378350274),(425,1035950523265114306),(426,1035945575462789314),(427,9371986434221092913298),(430,75263048758444140826796198),(435,106397278465679639865393177),(441,1486237360290619461),(442,10441334570166161858626),(447,1441261844001972283),(455,1004422027338637506),(458,1585318751787130912),(460,3468379745757912539161),(461,1712331),(475,210564664672306),(477,14647124667723489001476),(478,12215083159),(479,124826276897692723404488783),(480,927841590474686518),(481,126941269766614630185648198),(482,1135029166586626257),(483,972891332455989384),(488,65289595223078532371595400),(496,14027423944),(497,14027440328),(498,121510263562434),(501,1139541013624758459),(502,1540300897388240918),(505,8117553799512148492474),(507,1711470121371525180),(513,1531292598688980997),(526,1585318752055656479),(531,1896049531674861590),(560,8670974137770540777659),(572,1144045709810909342),(574,58487938578930392849397468480780943364),(582,309521885453314471244692078612),(585,138553297944788),(587,139654017663206),(602,12617996333166656397331),(603,103367843446410118131081241),(611,139652943790294),(613,139652943757487),(629,9187518998433008001192),(632,77077839584549566758051999),(639,1585317652275585055),(640,1445724208050700341),(642,5152358512251705917221993971097762),(644,208915598762076),(652,8670956115124821655739),(655,16913375466),(656,981901272838471763),(658,139654890201304),(662,106394881037472254000619552),(670,112161730027669),(671,633902378469559494555789074457),(673,7822248249101363986578),(674,139654017630367),(683,237502699552818),(704,5111746631068716185848809678880788),(705,954866487646306453),(717,1720444884026638395),(731,14351864145614343290884),(732,11437553330685045260313),(733,14499438098204019703812),(734,14499483139698522718212),(735,873799495061880978),(736,1338767789881998520019520950681604),(737,14794631044877875544068),(738,3514721),(739,14094366414690984083550),(740,1585317102452645968),(741,3547457),(742,563010433741979690),(744,139104127639708),(745,3252489),(746,14315015698961427202052),(747,145655974592827369775372087065332959723524),(748,14610163604140780027908),(749,1121517267924459716),(750,14942204997467551956996),(751,227057339088946),(752,14351918195407746891782),(753,139103053766828),(754,14610172612439680614406),(755,231455385600050),(756,188574432116786),(758,2285845),(760,57733070904156361382412424),(761,927843789497942074),(762,1148556460089524446),(765,3449113),(766,3514649),(767,3547417),(768,3186971),(769,3219739),(771,936859236700815528),(772,12080062519),(775,3219755),(776,69823657405488098287272086),(778,3514715),(780,3416373),(781,3449141),(784,3547445),(785,8634076146023695605907),(787,3449143),(789,3547447),(790,3383611),(791,3416379),(793,563009331009085466),(794,1058450378587496602),(798,1724930340504141856),(799,3383643),(801,3252551),(802,572008835225968695),(804,120960977592474),(805,3416411),(807,3468402264857574285337),(808,1711437685778645084),(809,227807264501303328064137478169),(811,1585317652275527705),(813,127242910916704578211946521),(814,229256362344498),(816,139654889947259),(817,1148536114761744543),(819,126456857641106),(821,4612235508163153403924),(822,113261375897624),(826,12986922209090927779865),(827,1153061707843330255),(829,3449189),(830,2535573579910046747373194021666866),(831,3416427),(833,3481963),(836,1153058406019793064),(837,3481969),(838,1053948976305422442),(839,136352462291090),(840,1135020367473262716),(841,873798394140835894),(842,954869784503271508),(843,12080996517),(844,828761848514101396),(845,5172631013800981162730972014641335),(846,9445872513348911407290),(847,16644751449),(849,139650057699387),(850,119859250700411),(855,855787295843999891),(856,968378385838825619),(862,1071983718196175017),(863,118761551593629),(864,1148521271623278762),(865,981884780365406231),(867,12819243180),(868,9187325324954648723604),(869,1148547112294277310),(871,12544348970109601751060),(873,12986931216839870775321),(874,140754602672223),(876,1540281106246066198),(878,12215189561),(880,103366442524835),(882,304561662667983292341269348374),(884,122609909031058),(886,139650460000379),(887,1720444882952609847),(889,101167351906367),(890,572024778480082969),(892,14094150241908870299742),(894,1004404981955256466),(896,14094366416893698367582),(898,1144042956669296749),(900,210015244501051),(902,1053962167961600093),(904,128657491206267),(906,1585318752055590937),(908,122609909285015),(910,972895730032459922),(912,74962034730102000028467226),(914,1720444882751512638),(915,103366625961301252495564825),(918,1058467972988494019),(920,92367500042293),(922,7822266263499604983954),(924,4605253625684767285335540758245291471973433348),(926,9408767321931125080118),(928,208915598770235),(930,9408681751889541669027),(932,193141617527008043445176549380),(934,981897980142665818),(935,8634076146023695663258),(936,11363464596172743024660),(938,11363464597822077575204),(940,11363757330148522106900),(942,128657827389637),(944,36875705882496648692154418),(1036,136353804877913),(1037,4746655842656104306243454419320978),(1038,14462598659850004201478),(1039,1582191371073917402547305542893572),(1040,1121523315708190921),(1041,1711436586065690677),(1042,208915598884917),(1043,1148549312122773662),(1044,1148538865957069002),(1045,1148547112361484495),(1046,126446051975189),(1047,1148557009912447166),(1048,140204377497775),(1049,1148557009912447198),(1050,3383607),(1051,8154442768665032343698),(1052,1724175665335251888982071854546948),(1053,210015244632123),(1054,139103053717676),(1055,28413151353713248679927833),(1057,93694961032856553415655449),(1058,999920078253678739),(1059,8117553784117240520858),(1060,995399983804162202),(1061,1148548761293119647),(1062,841856053016797495743725871186),(1063,9334908288042316177562),(1064,140754468577483),(1065,8523224525002241286280),(1066,1544804499364438071),(1067,130307833028780),(1068,14228717657),(1069,3121515),(1070,1630371791967707210),(1071,1630370142700265514),(1072,1076469725167837367),(1073,14130485216627453763609),(1074,1121518367436087446),(1075,11363757331797856657444),(1076,1121523315238314134),(1077,1121496924677259414),(1078,116554340130821),(1079,968391031363518614),(1080,3137879),(1081,1040449725718405270),(1082,1387139475112869893),(1083,115157047326842945460961316),(1084,1148538315932745878),(1085,3383679),(1086,136903694655657),(1087,3416405),(1088,11806416151267133292576),(1089,1866199586675567109017255218135060),(1090,227806659927695040259314450457),(1091,6715425560590581145654),(1092,824258248953872534),(1093,200564724438556292318079533060),(1094,12544200349672563974212),(1095,140754200223945),(1096,140754200223957),(1097,136903694672053),(1098,136903627808952),(1099,3416445),(1100,1058466323385409690),(1101,208915598639163),(1102,1121500773102297238),(1103,101167217803325),(1104,140754199961781),(1105,1531272257656758277),(1106,1139515171880214682),(1107,1860056473280430142),(1108,136903493492920),(1109,113263120859294),(1110,17181909081),(1111,76773837048544656140517530),(1112,2629943),(1113,1121514519010910377),(1114,11843079942089057124372),(1115,115461049669148541612539998),(1116,1720444884026744894),(1117,113262516822174),(1118,1391659017658638358),(1119,3137889),(1120,1040432131384615062),(1121,1153061707843354831),(1122,1153061707843297487),(1123,1720444884831887422),(1124,1148521271623344282),(1125,3121493),(1126,945890769034245210116815806546),(1127,136901345747033),(1128,1391681012522254396),(1129,16711614553),(1130,136903694672041),(1131,1144019321196175518),(1132,986392784549527699),(1133,1715923141249400857),(1134,208915598884956),(1135,1035941177416278213),(1136,2892117),(1137,67103463594872390540550306),(1138,11585118262331840045082),(1139,208915598884924),(1140,3383639),(1141,41875428480974518281064589434330595348),(1142,3449175),(1143,1720444884831944759),(1144,1720444884831887415),(1145,3137917),(1146,72238003757985846293921854),(1147,1720444882482847799),(1148,11437733460926311882802),(1149,210015244476471),(1150,626464763342033320286784798878),(1151,9372067505057135509588),(1152,12618144953603694714902),(1153,8523224525002375504008),(1154,38388006954229444257472567),(1155,470968576149796767899684002923542193684484),(1156,93096659623816177224425522),(1157,1711436586065559605),(1158,8634076146023695310995),(1159,12544200348022960726041),(1160,12986931216839937859609),(1161,11437945212580626333755),(1162,39216972425023949205077171292744253602),(1163,103366404595866019574505497),(1164,128656686538949),(1165,1441184869865881625),(1166,119861331796058),(1167,1148548761762881719),(1168,140754199945385),(1169,14094366441079263150174),(1170,5172606255000195419084581445746862),(1171,2547993),(1172,1396148323769294870),(1173,1396163717200535577),(1174,14351958748145626693636),(1175,999917328065355935),(1176,1396148323836420118),(1177,4686036004052966744086),(1178,1261054628464893974),(1179,1148554259388391598),(1180,1121496923871953046),(1181,175925887434769),(1182,12544200349672563974164),(1183,1121523313090568342),(1184,1873567271357341758),(1185,1441196415140692000),(1186,103366625961301253300871193),(1187,1139532766214004938),(1188,1153061706769293471),(1189,693273021504043199034315448328),(1190,1585318752055656473),(1191,2810167),(1192,28413151358217949630881817),(1193,1040453574143418569),(1194,1544804499364626526),(1195,1121517267924459668),(1196,15705358483),(1197,3137847),(1198,1585318752055631897),(1199,136903627710648),(1200,103371644043195082955489362),(1201,102266796671027),(1202,37783433282876401110130710),(1203,1076489516310028442),(1204,959370086870974611),(1205,1387141674270367780),(1206,14056689230934203318308),(1207,14094366441082954178654),(1208,3121505),(1209,37783433291900095253938208),(1210,140204713124056),(1211,10367340416192292995092),(1212,1715941285204705374),(1213,623992509856440410850940780650),(1214,4686036005155095937084),(1215,1387139475112828948),(1216,1153061708312830127),(1217,2892119),(1218,14020579440598725927004),(1219,1711496513744511068),(1220,7600887316368625746056),(1221,1531274456680013892),(1222,1144036913717919918),(1223,112712626946228),(1224,106398090095398386175434784),(1225,69823546725023656029962390),(1226,1076488965346123938),(1227,11806479189566885912624),(1228,14093884496542821761055),(1229,1153060607727730907),(1230,1153060608599883932),(1231,15906717853),(1232,1040435979809480854),(1233,11585127268431583174682),(1234,1040435979876753577),(1235,1148548761561784510),(1236,65289927264465262073856146),(1237,140202632265839),(1238,136902620946615),(1239,963886874127425559),(1240,851282594758877330),(1241,1711436586065690715),(1242,208915598770267),(1243,855787295844130979),(1244,113261375971486),(1245,128657088421972),(1246,103366625961301251488899097),(1247,11363865418738669363250),(1248,1153061707843035311),(1249,4686036004055114489926),(1250,119860995530845),(1251,12618144953603694714950),(1252,130307832791211),(1253,1058450378654703789),(1254,122608164495519),(1255,1724930340235640864),(1256,11437373172956055117849),(1257,846815063408023933836258328631),(1258,138552223965364),(1259,136903896236195),(1260,1441185969645985817),(1261,8633891473697612832933),(1262,1004421478052601992),(1263,9408843898519027040310),(1264,139652608213087),(1265,119861129764959),(1266,1720475121737195579),(1267,119859250716795),(1268,136901614280841),(1269,981902380738797652),(1270,981902378591313972),(1271,1531272257522516045),(1272,14363033689),(1273,1270046982970499095),(1274,1878070869105270837),(1275,140754200207561),(1276,1135037410910306460),(1277,15121510078609214046209153087049875460),(1278,3434429106416349445111423792840035259767635972),(1279,11437553315291949621270),(1280,3137857),(1281,38387896170165717896175641),(1282,117661972889689),(1283,995415378645057725),(1284,38365611197765780921311502653806152128594427559940),(1285,1585381974108504152),(1286,11363460092572981411860),(1287,69516112662215539636289564),(1288,1121514519010205719),(1289,215427258686277483925356986372),(1290,113261375897751),(1291,12685025454),(1292,900766658879512629),(1293,92364815654935),(1294,1139531116543770772),(1295,1153061707037761695),(1296,3136225748696426758169),(1297,1896082519037075506),(1298,76170997605355808047456415),(1299,139101912670389),(1300,1042451903236303653104731725849),(1301,1144016572148334655),(1302,1144031967324389459),(1303,524941589422900824336364912690),(1304,8438017250200515007395096481423410),(1305,1040453574143320214),(1306,1144042960293060660),(1307,136353267695774),(1308,1715941285204574270),(1309,115153652720558836355342361),(1310,927840490963058740),(1311,11806488197316097802265),(1312,11806479191216354689049),(1313,4686035995257142181913),(1314,382840057146810393),(1315,2629947),(1316,12080865429),(1317,855785096552505507),(1318,120960977551519),(1319,990912328102215829),(1320,12765570287405265018909),(1321,1144036915529965726),(1322,1441185969578876953),(1323,1441221703706779673),(1324,9150625510284716163218),(1325,75263823616291722141278388),(1326,2892123),(1327,1891581666443829273),(1328,12617996333166656921670),(1329,24482445145825900224364548),(1330,7728132914072706542556942686412850),(1331,9482747969503688581270),(1332,1139531116745236628),(1333,990910129817329860),(1334,2892097),(1335,37782400265222567294836768),(1336,990909029164679323),(1337,13624737989),(1338,1589839396126687324),(1339,115758115630366150942695449),(1340,14020507397294648148076),(1341,1067457028019355804),(1342,1441185969646010415),(1343,36875632095519254342303794),(1344,115154685747236362636640330),(1345,200564724438542789215913033732),(1346,104576584825608357357985818),(1347,69521462848593782441025686),(1348,103915929641106),(1349,990910129817362633),(1350,9187518980837935972488),(1351,11437233557518980341782),(1352,1148544913002586302),(1353,1121500773102297254),(1354,1878068120326152227),(1355,1896082518835634211),(1356,1148521271623344298),(1357,75263528319747961593839765),(1358,8744810636617775857818),(1359,104466155413658),(1360,12544200349122673680409),(1361,1143983580423577623),(1362,120960776314901),(1363,12544195844423333355545),(1364,1531273906789720089),(1365,1153060607593390277),(1366,1585318751787196445),(1367,170982246072370),(1368,8043739782374401204373),(1369,918837140670292132),(1370,4612235516961729691698),(1371,1139531116745236676),(1372,28413151358216850119065620),(1373,140754200346805),(1374,11437553313642615029798),(1375,309521886043610281603397730324),(1376,1720444884026613847),(1377,15906439365),(1378,995399983804268701),(1379,1630370142700265546),(1380,1139515171880214698),(1381,140754199961769),(1382,572007186294095922),(1383,8228211727260611412115),(1384,302083666747754687315216580633),(1385,13691846853),(1386,229256563875932),(1387,990912328102273171),(1388,14228750533),(1389,208915598762069),(1390,900822192136118357),(1391,76774833298840820796080278),(1392,1715905546915610656),(1393,1711437685778645077),(1394,107214464581781),(1395,999920078253383827),(1396,8818471509922816442504),(1397,1139540462862295221),(1398,11476992165),(1399,9187478468785342161043),(1400,1711436585125765173),(1401,11363577188362450542617),(1402,4612172439626495467540),(1403,1720444885033214007),(1404,10331311687347814965270),(1405,98966986522773),(1406,1148520721666203814),(1407,210015244607575),(1408,1387177408398270500),(1409,2793753),(1410,16644497575),(1411,128655075156022),(1412,103366643802266),(1413,6715177839516566593586),(1414,70730646949649240471060638),(1417,93699573250315130465869846),(1418,1042372112582506910362749681668),(1419,9371900854832251437182),(1420,1153061708111470767),(1421,1153061708111732943),(1422,846827153773051746698299850807),(1423,616563659809352239834249511062),(1424,1135011022027194517),(1425,1121499123834806441),(1426,3468402263757861330969),(1427,1135029166586626245),(1429,1441220604195168281),(1430,11806753976772442693684),(1431,102265051635863),(1432,138553297895597),(1433,8191340768108593004690),(1434,860289795624386711),(1435,116560447045689),(1436,11437553313642615029782),(1437,990912328102264981),(1438,37783433354950489634463799),(1439,4686036005155968368732),(1440,8523224523902394065032),(1441,572025879535648827),(1442,56221692011972671598067764),(1443,999917327796682898),(1444,139650191056955),(1445,4686036004055584309303),(1446,968380583385489559),(1447,3247018802579746529300),(1448,27985420347),(1449,309503750237832158852378001430),(1450,120960977461407),(1451,999917329072120009),(1452,963874786144207003),(1453,14020097521898660520021),(1454,1148544913472209071),(1455,968378385771577491),(1456,119860459299015),(1457,98967321255991),(1458,986405430141468826),(1459,9187302806956243468435),(1460,100066162565269),(1461,999919527357005975),(1462,9408825884121323061434),(1463,77077839544019371282784442),(1464,4686036004053235204121),(1465,8634062631925674623125),(1466,130306423758996),(1467,77380661222659848177696918),(1468,1067456477927940244),(1469,1153060604975882388),(1470,16644890770),(1471,103915929772194),(1472,121510733455532),(1473,1071983718733037726),(1474,1148544912465666214),(1475,65289521436103339192631442),(1476,14130777950603501297690),(1477,1139532216055341243),(1478,139101912670395),(1479,65893504672012992762839186),(1480,1153061707843092655),(1481,208915733127260),(1482,38386752350434308429111321),(1483,1121499673456353443),(1484,4612095880082298961945),(1485,1148544913472151727),(1486,1153060608667197621),(1487,119859250684011),(1488,1121513418693992617),(1489,1139539911093215405),(1490,1121518367436087494),(1491,136901614297225),(1492,1148549312122437783),(1493,1148544910922014895),(1494,229256563884123),(1495,4686036005156035461182),(1496,1040449724174753958),(1497,963886880704323638),(1498,828758000290545800),(1500,963883581633183830),(1501,8523364145386782736542),(1502,1040435979809628329),(1503,999917328065290387),(1504,127008022913175),(1505,1040449725718405303),(1506,11806479191216153337888),(1507,9408807860375689478291),(1508,1148518521434792083),(1509,3468397760158233960473),(1510,972894630655197330),(1511,7896161328935352320062),(1512,3022296926526966688370485966872598),(1513,4612172441275964235802),(1514,1148544913002389679),(1515,9408879927317589729454),(1516,7822356347589263671432),(1517,1071983719337238694),(1518,1148547113099706558),(1519,102766738411480520912969796),(1520,1053963273782206618),(1521,102815747006615),(1522,139654621479007),(1523,139654890078331),(1524,855786745685713044),(1525,1144052858179518559),(1526,1121499673456353444),(1527,16913350765),(1528,963886880972759098),(1529,1441278337079476286),(1530,102265185853589),(1531,7896161326732638060603),(1532,12617996332616766644249),(1533,14094348417884660645950),(1534,1148531167496462499),(1535,76473192171274919294443706),(1536,138554170097787),(1537,139653681725563),(1539,963883583378350277),(1540,7969961827023786885278),(1541,1724945732995571765),(1542,14020660539480503435444),(1543,70730351792736861527957666),(1544,113812272791734),(1545,11585104751532957933594),(1546,8634040065543119741011),(1548,777501304935034430072732221466),(1549,11584929110047978872858),(1550,9335038906726570426523),(1551,1058433333942468756),(1552,918837140468826260),(1553,995400533492850834),(1554,1053962722549948575),(1555,1153060607593242805),(1556,1153061707239121071),(1557,131407344877727),(1558,121508182917277),(1559,1135024768069632083),(1560,76774611775733413911953490),(1561,100067638190133),(1562,8707723493685574607012),(1563,128658296529007),(1564,7600896323567142273179),(1565,1148544913472184495),(1566,115461049813296165617090666),(1567,9372081013111265853564),(1568,999919527222878402),(1569,16644735065),(1571,122608030015637),(1572,7896161326736329048123),(1573,7969961822627082551445),(1574,837769594772381754),(1575,131407344656581),(1576,846777897163530409),(1577,77077655076579184211435710),(1578,208915598368821),(1579,14094348402495188885598),(1580,106663500767381),(1581,136351656140851),(1582,954863182198333499),(1583,1135024768069378134),(1584,302085782589412546086129066039),(1585,9445854479708478570680),(1586,103371644043146704041164855),(1587,846777347407683748),(1588,126456320483391),(1589,1135023666812919866),(1590,106663500800151),(1592,954876382378442836),(1593,102266662002749),(1594,14020669512591273336924),(1595,572025879535517755),(1596,846779545894019226),(1597,77078319217912082282799263),(1598,126456051523643),(1599,1121496924677275796),(1600,113811936993429),(1601,1053958869560975444),(1602,1040435979876753583),(1603,139650460450984),(1604,1121523313560445097),(1605,136904634474709),(1606,1058450378587398298),(1607,208915598762037),(1608,126456052047935),(1609,139654621216831),(1610,579423041886100371836522422434),(1611,1144045712696926382),(1612,1896084166291136548),(1613,1121499123700572329),(1614,572016533485207614),(1615,1039945803960003394480294527029),(1616,8633923006041897058458),(1617,986399931912011934),(1618,9408830389920308936850),(1619,8228243272802927886523),(1620,96720780746997206494937139),(1622,8191345281054673428652),(1623,986405429537317021),(1624,4827755765672994872631162500858019),(1625,927846539149631651),(1626,93701122929993593387991102),(1627,116561655341149),(1629,138552693817437),(1630,999920078253842627),(1631,999919528095088794),(1632,14094348400292474601566),(1633,8523332624589249872040),(1636,127005338386578),(1637,623992509782536322822372278304),(1638,990909029164687507),(1639,9335110969269954240684),(1640,1139540462862434485),(1641,175926021652497),(1642,69826169618494),(1643,1071985917353828522),(1644,7822293274650800529501),(1645,8633995072433504403602),(1646,460568707380344803758585610260),(1647,193520221224977),(1648,117661166985311),(1649,1139539910891774106),(1650,8633932013241286017178),(1651,8634067138824910356628),(1652,855787295844196525),(1653,1860045475479511093),(1654,1135007170179334207),(1655,12654858281820885524505),(1656,9335110967619613073595),(1659,126456052408487),(1660,8633932013240480686234),(1661,8634067138825112166580),(1662,9445872506752915439803),(1663,76170222679954784024231998),(1664,792357795365323277934986199065),(1666,14020660531782445645949),(1667,1053955576194228371),(1668,14020660520787328720982),(1669,139654889168955),(1670,67103500542409780936302778),(1671,1121513418693976233),(1672,631425590553520425547173478559),(1673,1067475172176011466),(1674,77077655112609079869554862),(1675,100059786469400),(1676,846777347407716521),(1677,77682818958157147962515625),(1678,102766516906484827102527542),(1679,1139539363350675613),(1680,15704342561),(1681,767593554413067105440985702450),(1682,1076488967493869762),(1683,10331131543365672960022),(1684,140203706269759),(1685,9298122885736667971708),(1686,69521425968616984666505402),(1687,107214598815895),(1688,9187537021075908370600),(1690,14228349077),(1691,7158165462447820128407),(1693,302085782589412546085390835737),(1694,1144052860528795817),(1695,77078208483397296127811742),(1696,28413003779759010004525081),(1697,1724948482110431254),(1698,7969921293529441157316),(1699,72241951798120116749811859),(1700,139654890201272),(1701,6862751792106511441970),(1702,1441261844136173627),(1704,9408911456362869244086),(1705,58487898014111185546056620586278371332),(1706,38387896170165717829066777),(1707,76774685706854585518948411),(1708,77078319217912082685616315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476082,get4 s2476082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2702420c4dd1881 0x2d941f98c390ab2 0x13045698059090a 0x29cc0eb8841097e) (w 0x136c34d803b034e 0xae402741a78076 0x137401b404f8462 0x2114203809e83af)) (q (w 0x4c0848d1101c2 0x16bc5da818f03ae 0x1e0c01d8c3b0aba 0x63e0d380410ac2) (w 0x75e27984dd071d 0x15742cf89890326 0x12fc455438f8ac2 0xe3c3c1469b8982))) (q (q (w 0x10425f84c1071f 0xd420c7c18f0076 0x14e46a8498989ba 0x2c4626e874e961f) (w 0x1eb43b58b2b0f7d 0x2ca64c386ad0b96 0x1f4c3b58b4f0f7d 0x11b420980a10f5a)) (q (w 0x10c42d787dd1652 0x63c0d385610aba 0x12fc020838e831f 0x15842028a4d08c6) (w 0x63e0c7803b14e6 0x308416081e50549 0x10164c08b82871f 0x1564202853b0d35)))) (q (q (q (w 0x1a6e26084bf0076 0x10342ad85a3194d 0x22aa34dc18f0d36 0x63c2ac8677143e) (w 0x1e624c0c03b1876 0xc325b2c7ad009e 0x2d943ee4bb782b2 0x9dc0d38783050e)) (q (w 0x11b455b8bef031e 0x2d9620684110142 0x1f7234dc69b1302 0x86c0eb49819652) (w 0x169c2d484c105fe 0x19b45a785f283af 0x16aa594c3c11772 0x28459484c11a1a))) (q (q (w 0x14ec4c0846d0826 0x156433b869d03ae 0x63c0d3803b0862 0x22aa34dcb650d36) (w 0x19dc50f84050a76 0x101601d818f0ab2 0x13ca4c0c48515a5 0x156c2cf84dd006e)) (q (w 0x12fc603898115ae 0x101401d84df14e6 0x1a6c01d88410d36 0x30e429d81d6806f) (w 0x2f841f980590ab2 0x12fc260898115a6 0xdc53981a70076 0xec420818f0d36))))) (q (q (q (q (w 0x136c01d40378d36 0xec26d8036831f 0x63c311871c806f 0xd341a7843d09be) (w 0x69e01d84bb174a 0xe1c3a78059165d 0x69c26d81d796d6 0x21945d2834f069a)) (q (w 0xde01d80370976 0x4246538be10819 0x168c2cf8b831992 0x11042ad84bf0982) (w 0x63c01d84df006e 0x8bc1a2835e834f 0xd162068485170e 0xd14199803307a1))) (q (q (w 0x27a1e8c623068b 0x42407083650816 0x67464a80730346 0xd245c2891f09ba) (w 0x30ec1e880770a72 0x22a426f818f034e 0x63e01b84410076 0x27a45d38cdd1a55)) (q (w 0x1214050822f06d2 0x1104206841108da 0x10dc53741a784ee 0x1e1c3b1877d02b6) (w 0x2e8444987910f02 0x1174236849d159e 0x2fbc0d38b73081e 0x1c21b2c4411152)))) (q (q (q (w 0xccc1b283d189be 0x13042cf8b83034e 0x2fbc0c788a9097e 0xec220855b0b5e) (w 0x137c1a24365806e 0x5dc43b43458882 0xb4467f8c35130a 0xa4a202c2d90a3e)) (q (w 0x172c3c082b11952 0x261c35086ad0c5a 0x10146878c010f22 0x2c5cd8b5d05b2) (w 0x11b45c08345020a 0x2dcc3a7840f01de 0x22a413b81a70666 0x156c2d78bef031e))) (q (q (w 0xd9401b803b0882 0x2e1413285ac834f 0xd940d38539161e 0x63c01d80371152) (w 0x254a0c7c03b09b6 0xec01b818f0976 0x203428a8812806f 0x63e24385b48077)) (q (w 0x13ca0d3c7211025 0x14ec0c983459312 0x225c4c3879086cb 0x1a6e29d85f4880b) (w 0x1c8626e84df00dd 0x16d2420ca7108c9 0xd924c0c5a7006e 0x13ca1b2c2ff161e)))))) (q (q (q (q (q (w 0xbec0ca8b83079a 0x13ca1b2c5ad06ca 0xbfc587821b06a2 0x1f6a4c4c4dd0b5a) (w 0x16d42d54a6f806e 0x2c3c5df881a94e3 0x206e25d8079069e 0x1bf2002c0050b1d)) (q (w 0x1bf64ac89b11a3e 0x201a4d8c99f14f5 0x291c4ec4a7b806e 0x28da523c7a51832) (w 0x16d42d44acf98f6 0xf4626e83d09653 0x1642597c4df100d 0xe4c2684b65931e))) (q (q (w 0x289c5bc4393872e 0x16d45c8439799a2 0xbdc0c785a896f3 0x25dc00c418f806e) (w 0x85413a87b90462 0xaa454488d90132 0x215c13f815b0b22 0x284234884f0eee)) (q (w 0x2adc50e8c1d0862 0xbdc3d284bb0fea 0x2ca24bbc037126e 0x20c401b893705ee) (w 0x25de01b893712ee 0x13dc26b854b0625 0x186434185c50c72 0x56c123861d0c3e)))) (q (q (q (w 0x1ddc1b582ab04fe 0x287421880a11676 0x15cc119849d17fe 0x187e01b880d0f96) (w 0x1ee404c82fb04e9 0x1ddc19e87270826 0xf440c984f30d3e 0x12ec3fa8937093a)) (q (w 0x1e3c403853b006e 0x187c60686a711da 0x2034288893712ee 0x63a30fc0370f4a) (w 0x63e01b89371062 0x1ee44b581771869 0x201c5bc82fb05a2 0x186c0c787cb0566))) (q (q (w 0x204c28f85090d4e 0x187c2368b81090e 0xdc3d2880d126e 0xace597868e831f) (w 0xb6c3dc461f95ae 0x13cc1558a470336 0x29bc5ff83590eee 0x15cc5f080ef0f4a)) (q (w 0x24dc29d880d0f96 0xb645bc468f806e 0x3bc49b868f034e 0xccc3ae8be10c3e) (w 0x201c01b818f14de 0xd6c0d641a7806e 0x13a4279817706b7 0x14ec33d82290326))))) (q (q (q (q (w 0x15e440386a70f1e 0x2e0424388130aca 0x63c19481a708da 0x2034288893714de) (w 0x2df4403418f806e 0x69e0c78037199a 0x55c0a9c15314c5 0x1aac2e284d109a6)) (q (w 0x121c0ec88130a12 0x1ddc0d3846d1702 0x1bac25d849d0d3e 0x24dc0fc880d0e46) (w 0xe5c2914157806e 0x64c3c741a799a2 0xd64403853b09e6 0xdc49b861f07e6))) (q (q (w 0x55c3ae8a6f0666 0x8a41ad84f286b3 0x1e3c29d81930302 0x55c1ac8b81100e) (w 0x29bc01b8937031e 0x56c13e801882af 0xd665978c0e831f 0x159427b885b11cd)) (q (w 0x11941ac8c1c87e7 0x217230fc037090e 0xdac284868f90b6 0x41c232846b08da) (w 0x17d42938539146e 0x201c01b88131876 0xdc406861f0e4f 0x714360461f82ae)))) (q (q (q (w 0x1b0617b8ce8838b 0x7140838ca30565 0x11941628463199a 0x55c3938037090e) (w 0x71601b880d0c3e 0x1c9c01b848706b1 0x55c01b880d038a 0xdec037810a838b)) (q (w 0x55c420410b80b2 0x30ac0a285ac8567 0xdc6118a7086b3 0xacc0ab81c5090e) (w 0x1c9e29c85f48c3f 0x1a6c30f81050016 0xdc159848702ae 0x121426e8cda8c3f))) (q (q (w 0x55c30f846b0566 0x20c46a385f49063 0xacc243848509be 0xace0ab861f006e) (w 0xc8e1e683230e9d 0xace01b82b3100d 0x291a30fc6330f95 0x313c3bb82ab1a52)) (q (w 0x121c232846301de 0x15cc3d282b302ae 0xdc0e287cb101a 0x3bc587874e9063) (w 0x204c19987b90c3e 0x14440e28831100e 0x29bc0ab82b3101a 0x309413a461f806e))))))) (q (q (q (q (q (q (w 0x2c1429c8a3703ae 0x201c34d861f0bea 0xdc15983331062 0xace0e2815714de) (w 0x1c8230fcd0d14e1 0x20c62358105820a 0x75c13a81451871 0x14e426e84ed0e9e)) (q (w 0x13b601b85f50d36 0x69e5b98487034d 0x216e6298c2505fd 0x4142358b0f1871) (w 0x2c3c48c497788d6 0x1a6c42d848912ee 0xdc5378335034e 0x118c24484ec90b7))) (q (q (w 0xdc42d85f5189e 0x201c5378335034e 0x28740508b4e834f 0x1a7c3dc861f10b7) (w 0x29bc3bb89530fea 0x20c230fc0370f96 0x1a0c51b84f706d6 0x260435485270a72)) (q (w 0x1a6c30f846d0a12 0x1ee442d881317de 0x7143e5880d0ae6 0x254c34f87f50eee) (w 0x187e01b8a6f02ae 0x2df427684871999 0x7140ab80370c3e 0xdc40382b3195e)))) (q (q (q (w 0x55c0e282b3034e 0xde53d84db006e 0x55e03b83811665 0x1da20d3c4db100d) (w 0x1a5c11041c59236 0x24ac3bb42218356 0xbec0cb82748567 0x13b617c85ac832f)) (q (w 0x11aa30fc1d51531 0x6545c2469b8646 0x178c22e884e9063 0x163c4d8858a88bb) (w 0xc4c2a584fa909f 0x18ec339868109ae 0x9dc3bb8b1502b6 0x78c1b582a90442))) (q (q (w 0x236456b8b09036a 0x1e3c1e881930212 0x1c8c37582f70a76 0xdc3f487a50eae) (w 0x16d422e880d0a22 0x206424e82f70b52 0x88629d80370976 0x1d843c7833d0d79)) (q (w 0x8cc3fa83e70a76 0x1e943e587e90ae6 0x206424e8221101a 0x88640380370976) (w 0x16d4452810907a1 0x117629d82f70b52 0x1ee242dc2fb1779 0xcf442d87f518c2))))) (q (q (q (q (w 0x15cc1f3878f0d7a 0x1f2c40687f50fd2 0x206424e853b08ba 0x201c11080370976) (w 0x312469f87848443 0x216e1418baa88bb 0x34fc3d583990ed1 0x29121ccc7c3093a)) (q (w 0x246e5c8876705b2 0x246c58585af0f75 0x77c5e7491b8f2a 0x1af419e891b05b6) (w 0x127469f853b12c6 0x18ac47c84f283bf 0x2d8c3b08557067a 0x1e1c2b983e705b6))) (q (q (w 0x2be23b0c9630efe 0x197c44b85ff0e82 0xf9c20c47418cb2 0x23e621987c28833) (w 0x1dd248dc4330f0d 0x1c7c37387a31426 0x1b9e3f987c90ea6 0x1e0222ec45d0f81)) (q (w 0x77a1ccc7970732 0x1d0420c41df93e2 0x2fbc13a80c10f0e 0x270427985af067a) (w 0x14ec3b0819b05f6 0x12742b981df1236 0x1174373845d0732 0xe662d7892083bf)))) (q (q (q (w 0x1f045fb87eb0f0a 0x1e041cc8cca8833 0x16021ccc76902b6 0xf9c63087bb0562) (w 0x9f41038d0088bb 0x1ec43b78d0905b6 0x27c44758c0108ba 0x2fbc0fd809f0142)) (q (w 0xf4435e85af067a 0x1c6429d82871242 0x27c442d84190732 0x12fc260817f03be) (w 0x1274110806d0976 0x35043bf445d806e 0x11743c383e70ec6 0x216c4f884190732))) (q (q (w 0x1b4260849d03be 0x12fc110803702fe 0x2fdc3f541df8976 0xdc3f442218f82) (w 0x201c26d81de8733 0xdc26d817e8833 0x3420efc1df0832 0x77c49b40d1805a)) (q (w 0x117650583628833 0x12741e08d410cd9 0x12ec5dc843307ce 0xdc03685f318e2) (w 0x10640ef84c1097e 0x11b4327866c8783 0x21ac51e8c71093a 0x21ac4278a151372)))))) (q (q (q (q (q (w 0x285425d8bb90782 0x5fc4dc84db00da 0x12fc26081df006e 0x11721e0c4190b5e) (w 0x1aac45583290b8a 0x1a4466c8509009a 0x5fc26d868d0782 0xf9c01c84330832)) (q (w 0x2ee4005800d0066 0x13040ef8c710162 0xdc24e84bb097e 0x2c615685bc809b) (w 0x15cc32e86250565 0x8e426d880d03bf 0xf9c17d87cb0f72 0x1345ae8c3b0732))) (q (q (w 0xe661cd8bd88567 0x201a159c2b3100d 0xd7a1e0c04d1876 0xb4e169839b088a) (w 0xd7e215834b088d 0xd2c43c84dd03ad 0x1fd440387db00f2 0x69c1e0804d0566)) (q (w 0x2d7417d89888567 0x1da21cdc0750a76 0x341435388ed122e 0x1f0c3e687ab11f2) (w 0x1e421e0c7c117e2 0x1a6220cccff06ba 0x172c520835d04ee 0x18cc35687670f2a)))) (q (q (q (w 0xf0420c8d0517a6 0xe6c27984df067a 0xb643a780ef17ea 0x20cc5f7821105f6) (w 0x86c03a806d09ba 0x5fc29d804d16ba 0x136c03c80370566 0x86e01b82b302fe)) (q (w 0x172c3df88e51659 0x341435086ad0c5a 0x137c2f886990fba 0x3bc5fa85590082) (w 0x1e40eb874f0856 0x169c41982fb05b2 0x14ec0368b5d09ba 0xdc0bf882100ea))) (q (q (w 0x136c159804d0436 0x75e01b82b302fe 0xb4a10dc539146d 0x86c083846b0646) (w 0x1342d6803703ae 0xb4c47142b38fb6 0x2e0c26e834909be 0x1f6c0eb804d006e)) (q (w 0x75c10d82b305f2 0x1daa10dc2b305f2 0x8e40ef42b382b6 0x20343dc87cb07ce) (w 0xdc10d87e90fea 0x2304140808a83bf 0x5f4573807285a7 0x230468d82d3197a))))) (q (q (q (q (w 0x230450a8677006e 0x1bac509877685a7 0xdc3f487570e46 0xbf416943238f96) (w 0xc8c3d2878f177a 0x86c3fa804d03ae 0x28da0efc80703be 0x752169c54109da)) (q (w 0x150448f432383ca 0x319c50b81aa8737 0x346c652817d031a 0xd9441441ab8502) (w 0xd962d682fd1062 0x11ec44b803b0af1 0x20342b280370fd2 0x33ac3e543c19026))) (q (q (w 0x1e9448586a10436 0x11ec406856507ce 0xdc3fa87e91026 0x6dc27e421b83be) (w 0x45c4f783730bb2 0x1a0c32385e5111a 0x1a9c354805300d6 0x1c8c375803b15b6)) (q (w 0x15941f3847b0eae 0x1dda01dc813101a 0xec401d811784fa 0xbd417c87b9146e) (w 0x19c427f86390892 0x204c23d81d70782 0xdc40c87f50fd2 0x1340ef8a7105b2)))) (q (q (q (w 0x2440df85c08077 0xa4c1488a230226 0x1bac3dc892b0472 0x28da0dbc7f50e46) (w 0x24f40db82fd0e4e 0x1a9c350806b0c5a 0xec3e582b11136 0x29c416c821b0482)) (q (w 0x20342b287e908f6 0x1fd41e086251026 0x75c01b881903be 0x143201dc807009a) (w 0x20a466785850396 0x69c01d41b78702 0x1bc28388d88077 0x169a0d3c107191a))) (q (q (w 0x1cf20dbc535036e 0x96c17a86cb144a 0xbe40d384ec83bf 0x6960db8a37034a) (w 0x69e3cd8a550ed9 0xbe45fe800f168d 0x1340eb862314e2 0x1a6c43c41b78076)) (q (w 0x2fca10dc149028a 0x31740d3437398fa 0xdc2238d2c834f 0x106658987ae8783) (w 0x269a222c9590051 0x23f2223cb6f1822 0x1dc1a7881b06ee 0x206c1bb8b6c88bb)))))))) (q (q (q (q (q (q (q (w 0x1d3a25dc077069e 0xd3451b84bf820e 0xd1c3ed44c1869e 0x69426082d309db) (w 0x17e433f84fa85a7 0x1e941518935036a 0x22943bb836b0b12 0x287c293846b08ca)) (q (w 0x1fa417c884b020e 0x97a151c0c1006e 0x8c449a85f7106a 0xddc2f1838f0f4a) (w 0x2da413e846b08ca 0x2a4416c8777077a 0x3043dc80370fd2 0x21e41518445146e))) (q (q (w 0x694406851105a6 0xa8e01d81d7009a 0x42451b83d50051 0x21741b5846b020e) (w 0x75c02685f50a4e 0x2b6c35486830076 0xdc3f482a31026 0x35645674029901a)) (q (w 0xa8c0eb80370052 0xa8e27886628053 0xb4e48f8a370736 0xb4c1cdc539100d) (w 0x6da0d2c91f034a 0xa401d81a503be 0x247c1cd804d03ae 0x29a014c04d0052)))) (q (q (q (w 0x172c07484d905c6 0x1a1c0ec85fb0b8a 0x11b42f186810d0a 0xef41b58465158e) (w 0x10e413e815b0182 0xd2c3bb887916da 0x1fa439186eb0fb6 0x4b43e58573006e)) (q (w 0x149c40680290f72 0x28dc10d89a70a82 0x29e026803b03ae 0x21e44d08bc914b1) (w 0x150405380db09e2 0x13451b821b134e 0x304a053c03b03ae 0xf3458640db8c5e))) (q (q (w 0xfa096c45d00ee 0x29141cc87a50356 0x23f45e387770782 0xb64223845d025a) (w 0x1dc5b789a70b4e 0xec0eb804d014e 0xa43e580370fd2 0x4b61a587da814f)) (q (w 0x28dc5ee814910f2 0x75c02681a5900e 0x2db20d5c0a70076 0x29c0d5838109da) (w 0xea053c0290076 0x86c4d38541025a 0xec02681d7146e 0x204c3478ada825b))))) (q (q (q (q (w 0x4b45b6836b101a 0xdc3f480a70052 0x28dc10d89a70a4e 0x4b601d804d03ae) (w 0x13620d5c03b09da 0x1dc40d41b78a8e 0xa40d58b6d06ee 0x4b6403803b025a)) (q (w 0x2cc424d8d1303a5 0x2264415815701fe 0xdc36585350702 0x6ae13d848c82af) (w 0x75c01481570349 0xec02680a7025a 0x209c0a2869a8053 0x16ac0bf88330a66))) (q (q (w 0xdc014804d0b5e 0x22ac1cc8b328077 0x29e005800d025e 0x16bc461806d03ae) (w 0xdc014817f009a 0x75c492403b8076 0x20cc29988c300da 0xec17e803702fe)) (q (w 0x13401485af0b56 0x14e441380a68077 0x5fc0eb804d0b5a 0x29e014803700da) (w 0xdc0bf84ef04e1 0xf345b589ad0052 0x137405382ff06a2 0x1b40bf81d7009a)))) (q (q (q (w 0xe1a096c0370052 0x2452085c00b0216 0xd940bf412f845a 0x4ba0abc03700da) (w 0x1740ab8c7f05a2 0x42c039837701fe 0x1b4232846317ea 0x2cca07fc51f006e)) (q (w 0x42e005874f0216 0x4a404f826b09e5 0x1cc1bb845f0936 0x137c07f810b07b2) (w 0x29c17f85a1025a 0x13426e83c500da 0xa40bf81d70076 0xf1466140ff806e))) (q (q (w 0x3fc5c18831164e 0x75c02685a105fe 0xa401b806d02fe 0x42a01dc0a70076) (w 0x134461800f001a 0xdc036817f03ae 0x12ec5c140ff8052 0x29c07f85a10076)) (q (w 0xa4036817f03ae 0x414588403b806e 0xa401d807702fe 0x1cd201dc037009a) (w 0x3264353404d985a 0x5fc26d803a814f 0x1e5a014c0370052 0x14ec2d340379a96)))))) (q (q (q (q (q (w 0x3fe17a85aa8077 0x97a082c5370341 0x2b1a085c1330262 0x1f12096c56b0a52) (w 0x1e7a097c4870946 0x1f12098c7c515e2 0xfdc63a81338052 0x27620abc2b90482)) (q (w 0x32d43bd86270c76 0xcfc20b41a18f52 0x16ec03383f1094e 0x62e0c5860b0c1a) (w 0x10340d2c4410fbd 0xb1424385910756 0x7cc02e41d3817e 0x75e12a8ab30172))) (q (q (w 0x74c0eb82870f25 0xb1405f84870b22 0x17942e9803c83a7 0x17f431d80eb05c6) (w 0x18a431384a70956 0x74c3e7892b1a82 0x56c065875f0e52 0x74e3de877b04fa)) (q (w 0x105415582db0341 0x77e3de87cf0f52 0x86e3bd88bd1211 0x28742c884411585) (w 0x86c3f6848714d2 0x1ea43e782330556 0x263c2208ad284f7 0x1fb413d8a69143a)))) (q (q (q (w 0x1f3c11982ab0436 0x8cc21b8bd10f52 0xaac3bd827f02b6 0x158213dc7a90f9e) (w 0xaac10d827b11fe 0x86e3d487cf0466 0xb6413981950f25 0x5fc3f68b171442)) (q (w 0x1f3c15582330ef6 0x86e10d80c10f52 0x30c17181e11aa5 0x129431085cb0ce2) (w 0x30c4442865510fe 0x56c2378aa90872 0x1dec3f687290de2 0x2c5a061c7a90462))) (q (q (w 0xfa40614273817e 0x1ef413b88030fda 0x9ca13dc287050a 0x9ce142827b050e) (w 0x9ee4e2846f1001 0xb461f483e70fdd 0x9ee168827b07fd 0x133a169c3ad0929)) (q (w 0x52c1b2c4c90052 0xe062378bde86ef 0x63a025c04b1739 0xe6e4e88437124e) (w 0x1faa08cc2b90231 0xf064e2880108de 0x23fa1e2c4751221 0x1ef21eac3f91546))))) (q (q (q (q (w 0x2a43f68ba112d6 0xad413f81e1049a 0x111652a877a83c3 0x2f6a223cd410f79) (w 0x13344ee83d70346 0x254c04c80d714d2 0x1b62100c20110e6 0x10b222ec0cb086e)) (q (w 0x264009886506a6 0xcda1a9c411179a 0x3742078013091e 0x237c5d2445f96d2) (w 0x117c24dc0770296 0x2a1c43244bb887a 0x121c52744c1887a 0x280452a44c994d2))) (q (q (w 0x13c613f8a0c89db 0x13ee2b5856d0ff9 0x10f41a984bb0981 0x24a4458844486a7) (w 0x1ea43de87cf1456 0x1d9c52b87aa8977 0x172c59c84fd8f2a 0x315c35a86bb0c4e)) (q (w 0xc1c35789630976 0x133420780790b12 0x12740a58b6901ba 0x37606085af087a) (w 0x14ce4b18b390f69 0x3304097c83b025d 0x149c29986270d6a 0x12ec27289e7038e)))) (q (q (q (w 0x35c0058585153e 0x3042d7801115de 0x4bc4b741c796ae 0x30dc29986270d6a) (w 0x16242718c790976 0x10f438e80bb081e 0x4be1de80c10b5e 0x71c2c48b090601)) (q (w 0x4bc57780d70016 0xef419985af00ba 0x3745d28b6116ae 0x267a06bc353066a) (w 0x4be248859109c6 0x71e41d8c4d0b2d 0x2bbc544812f18b1 0x37406b849112ae))) (q (q (w 0xd4c19982771122 0x10f443e8561050a 0x296c0a58b6881af 0x21f406b8a69090e) (w 0x35e21e8561050a 0x3765c688af0a31 0x172c097c3730f8d 0x1112180cc570d76)) (q (w 0x1f3c51582ab116a 0xdce4b183010f52 0x284524875d01ba 0x10f453484c9097a) (w 0x12741a983350b5e 0x11165c682a081bb 0x51c22283011015 0x127406e84cd0606))))))) (q (q (q (q (q (q (w 0x35c4378865068e 0x22442d78277066a 0x21f42b0828506a6 0x22d403d40d7887a) (w 0x338c1b940dd8556 0x264432849d09ca 0x28452480110026 0x176c2088bcd107a)) (q (w 0x21f444885af01ae 0x10f42b0828504ee 0xd1e24d8b6881af 0x16c05d8011030d) (w 0x117a1a9cad300b2 0xdce21684290296 0x189c2e58abd09f9 0x258c2e386b50d76))) (q (q (w 0x8ac27781ac88bf 0x2ec57784cd00ea 0xd3c19b805900b6 0x13241a98373063a) (w 0x21f42ed895714e6 0xa1406b82010082 0x22442d7843d0ac2 0x1be45088b3886a7)) (q (w 0x18dc43d863b0c4e 0x1efa1b9c9e70f5a 0x258c3ef837306fe 0x21941a784cd139a) (w 0x2b4c2088c591896 0x121c2c484dd09be 0x35c1008353091e 0x158443e8277050a)))) (q (q (q (w 0x35e21e88910b5e 0x35c100c5b11121 0xb9c21386b486a7 0x2c84150437391de) (w 0xae455f437f953e 0x37611880dc884f 0x15fa076cb0301d9 0x25343b7449b8562)) (q (w 0x146616885208993 0x1fba290c2e70f65 0x1c1440b45338d86 0x28ac5a48c4c8a8f) (w 0x146416887e08acb 0x14660ce84f285a3 0x15ce16c829f0ac9 0xa9414f814508f1))) (q (q (w 0x28b401482d08b03 0x231c4388a608b0b 0x18f447d45a18952 0x20040ad84390946) (w 0x1de43dd87eb102e 0x1f045ca87e28b7b 0x17063d7876d0fda 0x189c47689bd0b71)) (q (w 0x256c49545d38d6a 0x174c47745f191e2 0x17ce40b8beb0dea 0x5a2fac5d315ed) (w 0x11cc3f78cad108a 0xdda00bc46d0fee 0x11942348423079e 0x4c374442382c2))))) (q (q (q (q (w 0x2a4c44e81991a6e 0x17f614184cb131a 0x26634c80990a85 0x182e3fb84730fdd) (w 0x1c841e880731705 0x17cc3dd460d89be 0x188e45f88fa8be7 0x2c22f9c5f30ef1)) (q (w 0x21ec37c40b1855e 0x15c24c42af8d42 0x17d621b85f48c53 0x127c3de80290f65) (w 0xa43af46478952 0x10d46a046778e96 0x1fe43f6877b0f9e 0x102c24a46818f7a))) (q (q (w 0x1a161d48259185a 0xa9458485031391 0x1a1e1618c210a7a 0x1652346cbc11181) (w 0xb4a09cc56d0272 0xbe4455468f933e 0x127436a87bf0076 0x2a40ad8b2501ba)) (q (w 0x9dc142876b0f5a 0x11bc1f4855d118a 0x2c92348c0290faa 0x1f541f4846f0946) (w 0xfe43b58add017e 0x1e0a357c7df0f32 0x1a463cc86af0d22 0x2aa42b388cb1215)))) (q (q (q (w 0x16bc3ea87dd1976 0xfe43b586af0052 0x11ec40b46c38f32 0x10dc2f946cb8fda) (w 0x255a2f9c7f70ef2 0x17ca36ac4110752 0xf042de46e78402 0x30fc43e87908b7b)) (q (w 0x1b9e37385bd017e 0xe401982ed1155 0x10c4007800b001a 0x9e411881188dd3) (w 0x8c42f4411985ce 0x17d625485f48df3 0x32c37a885507d9 0x1c6624f89508e0b))) (q (q (w 0x2c00683570ccd 0x346044357801e 0x199c21f88aa8ccf 0x1a4c4358a3c8ccf) (w 0x28544dc8951164a 0x2ee424f83ef0dd2 0x1a54237866d0cce 0x3c00588ab0882)) (q (w 0xd5c014874d001a 0xe401988ab05da 0x2e006800f0016 0x3648084b112a9) (w 0x12cc06480db0281 0x15d4079815105be 0xce0058a36801f 0x26d201cc5d10b21)))))) (q (q (q (q (q (w 0x21ec46640c98a2e 0x36e338866f0c96 0x254c0a0c9dd05d9 0x2b220a8c43d0696) (w 0x43403a814503aa 0x2dc05c851b153a 0x2e5c628825503ae 0x2b2216fc2c5050e)) (q (w 0x2a1abc2c5171e 0x12ce039807100de 0x43458483070541 0x4a40b686c88ccf) (w 0x7a441e805d009a 0x16342c783ad106e 0x4a4364466d858a 0x26c5bd412980ae))) (q (q (w 0x4a44ce805d153a 0x16342c783ad0022 0x121c05f4693858a 0x1a4c33680290d2b) (w 0x1b22336c2c50b1e 0x5b40f28129017a 0xd843eb404d809a 0x1dc19284dd045e)) (q (w 0x12cc14185590cce 0x72401f82530d0a 0x124464d848f03ca 0x1a5441b804d107a) (w 0x13633685af058a 0x41c18383d10f15 0x2b2415283570506 0x15c0f48c9b03ae)))) (q (q (q (w 0x19b42d782c500b6 0x14f2094c04d15d6 0x1564206840f0756 0x13743eb41c9854a) (w 0xc1c37085bf06af 0x176c55b84cb0882 0x2ac41d083ab08c6 0x5140e4825503ae)) (q (w 0x16bc1628ac9054a 0x19b4094804d15d6 0x75410a81b08393 0x1040b68aed0a36) (w 0x1564220825303ae 0xd8633681e3058a 0xf462e880b9081d 0xeac55b82df0f05))) (q (q (w 0xf4657583d10a46 0x2adc16f803f06d1 0x1b2216fc3ab074e 0x17429180b903a2) (w 0x7241b083d105be 0x4a40268aeb058a 0x7cc0b781828253 0x16402b86868307)) (q (w 0xb1414381830e6a 0x60e094804d15d6 0x34d44cf85030549 0x4a40c18255017a) (w 0x136162804d15d6 0xc6c30286430661 0x115c22a83b501ee 0x2ab423785c909fe))))) (q (q (q (q (w 0x1ebc4608784817b 0x30405e89af0fca 0x192c2e284170836 0x1ad435986b911da) (w 0x160a094c56d0e4a 0x2304129825515da 0x1c143d9828304d6 0x4a43b887e30ff6)) (q (w 0x60e4f882d1051e 0x1edc21b83ef12a1 0x115a0e4c7750ffa 0x1acc325878907de) (w 0x25420e8c56b15fe 0x7440e4426b886e 0xc1c03c83850a1a 0x1604077810308da))) (q (q (w 0x7cc0f2838f081e 0xa1c141855900b6 0x2dc4b482550d92 0x1eca0e8c0130022) (w 0x4a43b887e30e0a 0x2a6a094c9f105a2 0x4a414182550306 0x2784046828f03a2)) (q (w 0x26c5f486c88253 0x13400882c5114a 0x3334282875c8307 0x2fc34a884515ae) (w 0x4c008866d0b5e 0x11b44a841d1809a 0xa0c2ac87bd081e 0x79621b80b704aa)))) (q (q (q (w 0x19cc141806b1099 0x11bc4a884d30f7a 0x56c21b81e50fda 0x4a4401877b07de) (w 0x134162818305b2 0x19b42d781d113c2 0x79614182548253 0x132416fc8a70cdd)) (q (w 0x27844f887e108de 0xc6e3fc87ef0ada 0x2dc12a82870f0d 0x4a40c182d90636) (w 0x13433685af058a 0x27456f412983a2 0x2bb418382a500f2 0x10f406b830318fe))) (q (q (w 0x16bc16280b712d2 0x60c02681d10cda 0x15c24a83968307 0x4416286c900b6) (w 0x2baa18dc1d1009a 0xcc602d81e9092a 0x10e41f484a31571 0x1f943fd846d02b6)) (q (w 0x136c57587731016 0xa941988ca10ba2 0xc6c0508d350166 0x19b42d782c50306) (w 0x4a402681d10022 0x2ce03c8306809b 0x30442d483d70b55 0x60e17e80328253))))))))) (q (q (q (q (q (q (q (q (w 0xc6e3c682850f6d 0x8262ca82090b31 0xb401782610e05 0x13bc0cd8bc6805f) (w 0xbec5dd8bc68663 0x137c198866304ea 0x20c4019433181b2 0x12621b0c2fb05fa)) (q (w 0x24021b4c3a90256 0x1ec21dac72510e2 0xca1e8c7c30472 0x13141a584958d7a) (w 0x2f541b244b38986 0x141603c80751736 0x6544188bc90065 0xbb22c0c7db0f1e))) (q (q (w 0x9bc3c18559174e 0x3540ca84ef0b52 0x16040198bc905fa 0xbb628284dd0c1a) (w 0xbf62b08ba713b9 0x339420285f91a4d 0xf040608d37013a 0x10c42ac844104de)) (q (w 0x16b42d485af05fa 0x25c42e444058052 0x1e443c28789136a 0x2fbc1ec83db0f0e) (w 0xfc2d185af0732 0x101413288a90aba 0xa43c18b850692 0x160419884df09b6)))) (q (q (q (w 0xbb428284dd0c1a 0xd2602088528663 0xbb41988831050a 0x141426e860d0b02) (w 0x1fe401487ee85db 0x4c2198c56f0aea 0x4c65f7898508e6 0xca07dc0fb08d1)) (q (w 0x1be037807300e2 0x10ba038c14d125d 0x11bc3d9407386be 0x101625187de86bf) (w 0x1dec3b8800d0edd 0x1dec29487748a0b 0x11cc54089b48b03 0x93c46983fe8b07))) (q (q (w 0x232c367424f8142 0x211403745bf96b6 0x2d403745c98e5a 0x278444787d4816b) (w 0x183644788588c0b 0x181603684a30c09 0x1814321c88f0fbd 0x1dca302c06d13c2)) (q (w 0x2a0a331c7a1121e 0x276426c82e303ba 0xb409e87ad0622 0x30cc49a815b0036) (w 0x172c33887990ee6 0x198c32a887f0bfe 0x198e1f487d483bb 0x776447860d03ba))))) (q (q (q (q (w 0x136418882b71115 0xbc00d813d13b2 0x17fc2e5867101d2 0x195443f815b106a) (w 0x9dc054890f0c9a 0x1dba017c4390aba 0x27b40178771093e 0xcc29c81dd05a2)) (q (w 0x16ac10f82d905f2 0x11b430285a701fe 0x12740368493009a 0x1f8444787d0805f) (w 0x1b401787e3093e 0x3a615b8748805f 0x1ebc3f082d112a1 0x2b2c447876d13e2))) (q (q (w 0x1314019413d88da 0x13162d58b9103bb 0xbc036813d0fa1 0x131646284c4827b) (w 0x181617c82f70065 0x30c2262c8c5098a 0x1dc2306c80307d2 0x1a42333c79f164a)) (q (w 0x124c09e804d111e 0x2f420b466d80da 0x171454284c9012a 0x1acc35c88ed0c96) (w 0x199c2b688ef0d6a 0x1b4168828f1862 0x68c1f28362812b 0x230c1e983c909ba)))) (q (q (q (w 0xbe417b8033170a 0x51c26f8cf8817b 0x16a42d5853906ca 0x110c04a84db017a) (w 0x15742ad84310cda 0x1b4249804d08da 0x1fc204ac13d005e 0x2f63d08773107e)) (q (w 0x19b64a88b250f39 0x124c026846d0179 0x25409e802f00da 0x1e643318b24812b) (w 0x25444786858ed6 0x1b4249804d08da 0x1ec204ac13d005e 0x2b2c3b387950c9e))) (q (q (w 0x1b4249804d08da 0x25604a813d005e 0x1a12343c3e91649 0x223c017804d08da) (w 0x1b42498095027a 0x1e543438766805f 0x2c943b740958f66 0xdd2342c79d027b)) (q (w 0x13fc26880f70766 0xdd626d87e481ef 0xc1a003c8bf000d 0xece152829f028a) (w 0x13fe0ad80db09a5 0x27c416887650f3e 0xa144d287728d0f 0xb641738b25012a)))))) (q (q (q (q (q (w 0xc5c09b46918e4a 0x228c055898b150a 0x1acc03588ed0c96 0x15b414786910d6a) (w 0x2ae4f08667027a 0x2ac3f184ff0ed9 0xb444f88c310d0e 0x16bc026846d13c2)) (q (w 0x1b4249802f0b12 0x276407483108157 0xdcc35d80c70b96 0x23543d782e711f6) (w 0x1c5421f83df07ba 0x1b5c3a1870f0fa2 0x9fc0ad84a30ada 0xdd464140c78eda))) (q (q (w 0x31c337887b0b2a 0x128c2b680ab08da 0x124c01785af0fda 0x1b0a063c06d0fc6) (w 0x127425187fb1042 0xa144af86c281d3 0xfa413f80c30f7a 0x252061c8030ef6)) (q (w 0x10fc46a809591de 0x4de326887b0d86 0x235468e8c0b0129 0x1abc1f4856d087e) (w 0x30c074856d026e 0xbc05580c70b5e 0x1b42368493009a 0x30414286f2826f)))) (q (q (q (w 0x21ec49a80950b32 0x134c339866f0bf6 0x199c21c815b0aa2 0x30c07481370ee2) (w 0xbc2d7804d08da 0x31c055806d0926 0x2ae4ae8764812b 0x1ea41f484a301b6)) (q (w 0x162404a879b0f3e 0x124c026802f0b5e 0x322204ac06d08da 0xd7427940c385b2) (w 0x60418286c7043e 0x2ef40ca808b0292 0x134340808b9182 0x2fc10d40c792be))) (q (q (w 0x30c4237880301b7 0x1832074c3f9018e 0x5fc401846f07f2 0x202a074c3f901d2) (w 0x1fe41f383f9018e 0x74a063c28712be 0x31c4f080230116 0x1341fc83e70866)) (q (w 0x8e143895f0ff2 0x8e0118d0f0fd9 0x161401189e101d1 0x8c06d83f912be) (w 0x31e1fc827307f2 0x2a3c08d81e108f9 0x186431585cb0ce6 0x196432f88ed08ea))))) (q (q (q (q (w 0x27841f7845d12a2 0x8c439486f11006 0x1fe4065843704f2 0xb6422240db82b6) (w 0xcd40508a490736 0x12ec06d8ab714d2 0x35c3fc877b0196 0x1fb45d087bd0882)) (q (w 0x8e01187a9018e 0xc12063c7df09d6 0x125206dc07700f2 0x12e425e842115d2) (w 0x46e178863481d3 0x2d2a09bcc0b11dd 0x1e743cd84b108ee 0x4f63cf87a90f2a))) (q (q (w 0x3522059c0770165 0x10540d041e1850a 0x22c4af89128437 0x87e3e08785050e) (w 0xd92139c94f08b9 0x281c2c6431787ae 0x504214435d8b16 0xe6e6a18afe8283)) (q (w 0x27b425480290f51 0x252401944458f3a 0x163223bcb1b1632 0x1342169c58f05a6) (w 0x9520a9c4d302a6 0x15d43fe447d850e 0xd224acb9f0f92 0x2c943b9403581aa)))) (q (q (q (w 0x16a40a685a681ab 0x13f627e87bc8977 0x13fe4b18a2f0f55 0x4da04fc09f00dd) (w 0x297a306c7c50946 0x18364b1860d0bce 0x1e7c3cb84a30c89 0xfa43cd460d8c1a)) (q (w 0xaac2e046358f3e 0x29143e245c18f82 0x183431a85c107d2 0x1dea27fc56509fe) (w 0x23ba223c7cf088e 0x1dbc3ce87b109da 0x200a276c5650f86 0x1eca2e0c7f907de))) (q (q (w 0x1f92306c7b107de 0x1f8a343c7fb07d2 0x263c1ae46918946 0x2aa43cc435d8b1a) (w 0x1b0e3b587d50d27 0x13122ebc36f0bad 0x2a9c3d044c58b5e 0x8a367c7730ff6)) (q (w 0x1ba370c88f0b5e 0x2ed41088a4b16be 0xa144af80410362 0x10b40a589a88423) (w 0x10fc1a182850852 0xd0e00a801312be 0xd72357c6af0fa1 0xca1aec84f0d1e))))))) (q (q (q (q (q (q (w 0x2002347c5350a6e 0x2a43b546e98ae2 0x1e52378c85907fe 0x1d8a379c6091866) (w 0x11dc1ae471d94aa 0x1d8c13f877c8e3f 0x144465890e8e43 0x15c440140518ef6)) (q (w 0x43227dc4fb1022 0x2a6415382c9013a 0x30ac2a08b770432 0xbd407f85a907ae) (w 0x1c962b887fa8a83 0x1ff2393c5711009 0x203a392c7270e4a 0x14fa374c7110dd2))) (q (q (w 0x260c4a2453f8b5e 0xbe4019471189ae 0xee2d588c30076 0x14cc21881890dc9) (w 0x1ecc13c855b09e6 0x1314026879f0fde 0xf4c2d282f5093a 0xec17b82f90066)) (q (w 0x13ec37485af0e4a 0x9cc6914533892a 0x1edc13c87f30eea 0xbd429985710f46) (w 0x1314026855305b2 0x125427d86e90e4a 0x1f9c22087d884e7 0x157418d855b0a7e)))) (q (q (q (w 0x15c43d187f30eea 0x16bc39284c5009a 0x14ce24a84fb0dd2 0x1dc429f891d0fc5) (w 0x1e24644855b0f66 0x9cc299879f0fde 0x1342d78725098a 0x9ce24a84fb0dd2)) (q (w 0x132c2678b5519c9 0xa408488450c92 0x14ce26e806e89f7 0x137c34a843d09f6) (w 0xa4601806d17ce 0x1a540268cfb04e6 0xa4601806d17ce 0x33ec036455384e6))) (q (q (w 0x2f9c6018695009a 0x1f7a2d2c2730052 0x11042a988050ad6 0xa4601806d0b4a) (w 0x74467d427384e6 0x137c2994553890e 0x2f8408487d70b4b 0x1a562a98441090e)) (q (w 0x2ee05d8a891a3d 0x2ec243801109f5 0x154c21e8695143a 0x13a20e8c1d1090e) (w 0x171c35a867b0a22 0x32c013863089f7 0x1dec3de8c1b04fa 0x13ec3e788ff088e))))) (q (q (q (q (w 0xa42b2843104e6 0x1dd42f887b6888f 0x111c40887c90fe6 0xaa44c7825702ee) (w 0x2b0c569826f0b22 0x3bc19483f904e6 0x12745f080090ab2 0xd941eb802901b6)) (q (w 0x118c34e8957149a 0x2dcc534844114e6 0x118c37e848703a2 0x121c5f08a73149a) (w 0x7445b98a690882 0x7c412882ce888f 0x192468341f1824e 0x2cec52480bb131e))) (q (q (w 0x6bc3c140bb890e 0x33441bd806f02e6 0x161c0f880bb199a 0x287459d869d0ab2) (w 0x1104020848703a2 0x1e0a05dc447156e 0x7cc2ac81ef0366 0x287459d83a10a46)) (q (w 0x1a7424380bb0b22 0x2adc220804103a2 0x2fc64340bb888e 0x7be05d802903a3) (w 0x1fcc3ba87050f6d 0xa4265846283e3 0x14cc05d89d684a3 0x3342167c0bb02fe)))) (q (q (q (w 0x133a223c059133e 0x161434044cf9986 0x213c490878289f7 0x14ce05d8029017e) (w 0xe9c299888f099d 0x148c4908a4d0756 0xa405f884f10ae 0x7d44cd80bb02fe)) (q (w 0x2d921d3c58b0b1e 0x1bcc22f43ab8742 0x86c27981890952 0x2fc1398565179e) (w 0x86e05d817f0052 0x117e64e81f10fcd 0xaa42c8850f03be 0x6542b2821b179e))) (q (q (w 0x2742178c8709e6 0xe1c1e783cd08ca 0x5fc1b583ab1a4a 0x2ec05f82cf0026) (w 0xf9c0d341df8052 0x23b42f385cb004a 0x2f3c2e386b50d76 0x69e2b2896309f6)) (q (w 0x9cc0d388690d5d 0x2ec0bf8029017e 0x299c17e41a7893a 0x21a41288365131a) (w 0x2354643421b8052 0x24e464342518886 0x69c10d82511326 0x11a45268463013a)))))) (q (q (q (q (q (w 0x5fc01480bf03be 0x69e1d382cf0176 0x22744358b5511ad 0x108c43e41df8052) (w 0xa0c0ef8099013a 0x2760088029017e 0x77e13985a10f0d 0x77c3fc858503a5)) (q (w 0x5744f8833d0f0a 0x15940bf878309d6 0xfc01480bb017e 0xcf40ef878482bb) (w 0x1594275839909f6 0x28fc3b541d3807e 0x171c35d86dd0b96 0xaa40e987df0f02))) (q (q (w 0xf3c1c383a10b22 0x2cec69a8465093a 0x57421885590d32 0x27400880bf04e6) (w 0xe9c0d380290026 0x57605d817f059e 0x18bc3df89a30f59 0x1543ec41d38d66)) (q (w 0xaa42b280c703a6 0x1194077809b08fa 0x274020844301d2 0xa1c01480bf059e) (w 0x5fc0d3815d10fa 0x15461e40c78176 0x117c28881f081d3 0x1ec20e9c565043e)))) (q (q (q (w 0x7c64d189130b42 0x7c43e085a10f85 0x1eac38287c283e3 0x327210dc7c10ed2) (w 0x1b343db823f0006 0x86c4d18293160e 0x18bc35a862703e2 0x74a0f8c0e90d66)) (q (w 0x1ad4313846906d6 0x8c143895f01d2 0x2742b2815d018e 0x2fc0bf82cf034e) (w 0x74e13980290176 0x26c0f882a908f9 0x8c4af81d301de 0xa1c43e8431018e))) (q (q (w 0x69c04e856502ba 0x2fc13982cf011a 0x27605d817f0052 0x31e05d84eb02fd) (w 0x5763d682390f7d 0x15940d3c3b701d1 0x74e01487d307ce 0x10fc1f284b91a89)) (q (w 0x5fc1a188210696 0x2f3c1f381a683e3 0x2b743e841a79aae 0x9cc17081a703e2) (w 0xa405d80bf0916 0x1f0a0d3c1ef013a 0x2c540f886b515fe 0x1c1c3cb8add0872))))) (q (q (q (q (w 0x1cec3e087690da2 0x2fc24581a70f92 0x7bc04e80290176 0x7c601187de834f) (w 0xddc486421f8052 0x26940b0821101b6 0xa140ca84dd0b4a 0x7bc10f81a712c6)) (q (w 0x2ec0bf8029017e 0x31e063878281b7 0x1e143ef815d03a5 0x1e428c415d8052) (w 0xcf4303822f0796 0x1e140ae879303be 0x2b6426f89f10aca 0x9cc01480bf018e))) (q (q (w 0x27424580bb02fe 0x13bc1cc846a82bb 0x17f45b38d350886 0x16940ae8c7f1126) (w 0x5fc01480bf018e 0x2ee01f80bb01b6 0xb2c05d818117d9 0x27604e85e301b6)) (q (w 0x1f0c62f85291209 0x2fac25487b10fe6 0x30bc69d87f68177 0x9447387790f76) (w 0x1ad435988ed112e 0x2cf2012c0bb0e02 0x16143de88170d96 0x965f780250f9e)))) (q (q (q (w 0x2ee04e80291a79 0x88461f82b1006d 0x25b2012c02512c6 0xde41182b91866) (w 0x1aba012c9f10049 0x27401485b1111e 0x2d143d440c78176 0x78401240db946a)) (q (w 0x2fc04e8273018e 0x61a012c0bb0052 0x2ee546890303d6 0xa144af84df0082) (w 0x31e01485b0817f 0x208a0aec55b013a 0x1ec20d3c7a90a8e 0xae40d041d38c8e))) (q (q (w 0x1e720d0c7a9102e 0xf520efc7650bea 0x7be1188261157a 0x15ec1738515193d) (w 0x189c44b82b9034e 0xa413981ef0c4a 0x110437987ad013a 0xa404e843d0be6)) (q (w 0x69c0ef87a8834f 0x27401487ad0be6 0x6240ca8441087a 0x2ea0d3c15d004a) (w 0x11b44c340bb850a 0x1acc05088970826 0x36c0d080e9084e 0x2b4c1d9857312c6)))))))) (q (q (q (q (q (q (w 0x1bcc02d822903da 0x78c5f780290be6 0x1e4109834481d3 0x23d2074c0e90456) (w 0x21040d084f308da 0x1374569857306a2 0xa426580790be6 0x258c01b80da8343)) (q (w 0x61c02d81a10766 0x6b40bb869716fe 0x137c0208bef01d2 0x137c05d80290be6) (w 0x10f404e8273034e 0x940ae84410082 0x36e04e80291a7a 0x732074c0291015))) (q (q (w 0x3a20aecc910572 0x322c2b040e99266 0x3a20c3c02501b6 0x8042f987f10196) (w 0x1e843b9802517de 0x61c14287b5050e 0x3a604e80db0052 0x103c5f083350a79)) (q (w 0x150a0c3cb81081a 0x1a3454986b10332 0x234412241a18506 0x4de2b68136834f) (w 0x6b62c784911339 0x73668586ed0f99 0x1ec20efc4a30ff5 0x1db20f1c4b105ce)))) (q (q (q (w 0x1fac3f187c11732 0x84616d8b9883df 0x11cc109c4370e31 0x87e3ea876b0f5a) (w 0x922110c15b0ef1 0x1e7c40087b3014e 0x8a66768816814f 0x1f1a117c6cf0fc9)) (q (w 0x81c596423f8e12 0x200424f87f6840f 0x1d41b2810484a3 0x11bc20e410580f2) (w 0x9f4054804e8527 0x37e00880de809f 0x432008c0110219 0x23403740138026))) (q (q (w 0x26e04d806e811b 0x1ba084c10900dd 0x40c03740d981b2 0x3f607e806e8207) (w 0x33e2037c0b700dd 0x22b440c40b78206 0x63e21b818e821b 0xd62167c5690935)) (q (w 0x9e406e42fd828e 0xd1621b871081bb 0x2d4a1a8c41512c1 0x8cc27843598462) (w 0x9ee1fc827a870f 0x1502045cba10115 0x1bcc43b43998052 0xe9e2c984ec8743))))) (q (q (q (q (w 0xffa01bc241006d 0xa460140ed81da 0x22625780888757 0x5021dbc2eb1331) (w 0x21f401f83cd8696 0x4cc3e743d5887e 0xf960ca82748267 0x1f340e680290d49)) (q (w 0xeae1d58494883b 0x10fc3b486750f85 0x12a42e944238862 0x109e37a88f1086e) (w 0x122e3b4845f8f86 0x12e0d6804b0599 0x1f1c166c4db0139 0xfe42378c6b0f8a))) (q (q (w 0xd4c22f87aa892b 0x1efc3b487811742 0x117e2c984950f82 0x1f342d789f70f7d) (w 0x1f0401487c508e6 0xd4c2454495892a 0x117c3e7448b8f9e 0x138c037445f892a)) (q (w 0x126e0a480de892b 0x1ba258c26d10d6 0x12c2265c4df09ba 0x1efa258c2830332) (w 0x13b614184cf9152 0x1f14109c3ef0425 0x1f0c245845f0052 0x1eac3c0887d087a)))) (q (q (q (w 0x4ca245c76909da 0x133a099c4270426 0x1f0c09987ab050a 0x1e043b4845f01ae) (w 0x1c5424e8952899f 0x1f141098a630f86 0xb94052817b0052 0x1eac4b183a10aca)) (q (w 0x27640ff87bf1742 0x186c2e285cb038a 0x55c35386ab0d5a 0x117c3e386d10e0e) (w 0x1e043cb876904fe 0x122c26787cd18e6 0x86c21f87be82af 0x15842ae85af0f9e))) (q (q (w 0x13fa0e2c25b02ae 0xfc26d83ab004a 0x16bc0a087cf13d2 0x1efc21f888f0696) (w 0x9f412d81570f8e 0x1f0a0e2c1c50ed2 0x117c0e281338266 0x117c09941c58ed2)) (q (w 0xf543df41338ed2 0x1f1c28b804f0f2e 0x1da40ab87c108be 0x13e0e287cd0266) (w 0x1e0205fc68d017d 0x13e02787ab050a 0x1f3c21180070f91 0x10fc2d784db0f86)))))) (q (q (q (q (w 0x117c02785610aba 0x1f12003c7c70f7e 0x1e3e38007059a 0x10e421f8a290f85) (w 0x1efc3b487c10a4a 0x15e435585c50d4e 0x1f3422f841d0a2e 0xa43e78157000e)) (q (w 0x13c21185608267 0x1aac2e281330f8a 0x1f3420e85170af2 0x1e3df845f000e) (w 0x13e63681430025 0x13e02781430021 0x3b2099c23b0cb9 0x256c47b41438152))) (q (q (w 0x12f425c803282af 0x7fe45d84f2838b 0x36210dc19509e5 0x2f544ef43a189ba) (w 0x42404f425b84b6 0x77626181dc8757 0x2b4a20ecae10af9 0xbac15f44238752)) (q (w 0x11cc1f78ab4857f 0x1c398877c88bf 0xaac13f86528917 0x12f63b587990466) (w 0x158c1738a651045 0xcdc20844cf8462 0x1a276cb691a5e 0xbdc0ee44f180da)))) (w 0xdfa27dc5a70b52 0x41c42344ff9492 0xa33 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,337809006997422084),(2,9445872497405590020283),(3,16711630906),(4,14362566807),(5,136903023509662),(6,38387896273764454123626518),(7,3357699267021869670425),(8,981874339568910491),(9,981891931754954907),(11,623988883078869001715233562710),(12,693273021577830176428665282580),(13,153937533927429),(16,1459212463857246274),(17,9372085537052864880766),(18,1121524964774281385),(19,8539483772414766191041708695150614),(20,2089179),(23,9445854483556769161385),(25,13825851550),(26,873798943896756375),(27,55010737027982586561314852),(28,1139539913106489500),(29,1153061707843354811),(30,2162697),(31,1376393),(32,1638537),(36,15089778950057228369924),(37,1153060608600088757),(38,139104932552885),(39,119857237680279),(40,76776087272046238496342069),(41,69958675696879025651214885177293586436),(42,210015244607550),(46,13691617436),(51,14942214005766452543494),(52,1153061708111864030),(53,3449173),(54,136903896236219),(55,959373385405841557),(56,118210789105823),(57,9150625514134081011862),(61,1441184320042999840),(66,136904634474711),(67,1319068),(68,12987079835627641102361),(69,5152348603289970918692665712615593),(70,13020446739),(74,1121517817478733993),(76,7822248249101363986583),(77,106663500800149),(78,139104932937947),(79,873787398487720084),(82,93091900048575593386844185),(83,623987672972426205982186225700),(85,12987318527507672244276),(86,10182836931263069331474),(87,10182981046451145187346),(88,14499483149046451929092),(89,139651869827254),(90,959373384130732181),(91,8633950029289935356063),(93,75264155491030419136331912),(94,69521130645004341381603383),(95,1121523315238166697),(97,1121523313090568255),(99,17249042651),(100,25502392411),(104,193134968324319696343904960528),(105,10256777031044749778962),(106,8485925662854606372917),(107,1139547609352544425),(108,968380584794800279),(109,1121524965579645097),(110,265742618141655060),(111,117658684211351),(112,117659959279767),(116,136904902926505),(118,1866199586675567090989660689825800),(123,32154218088736844192799426168134458004792840249362),(125,990912328102043805),(126,873801142919995547),(127,1153061707239088311),(129,873801142920011931),(130,1148547111958536367),(132,986394983572717723),(133,11437233557518980227103),(134,140751851389017),(135,9335034398176925941915),(138,31606333380699177568241962379605092994321309892614),(139,16643465271),(140,314474550939730096870578503684),(141,1058448729051619482),(142,1585318751786737685),(143,1441184320110108703),(148,1153061706232447158),(150,199020128329802),(151,1441278337079492788),(152,114857251076365093266948221),(153,1878068120326168611),(154,8670969634171584471212),(155,4685896383120481378357),(156,567654461237022866989639338716439488102406),(158,5152271845870006302106468158898228),(159,579413671530262612657850040474),(160,972895730502516872),(161,1866199586675567091001206031720456),(168,9187518998433075110024),(169,58487938588846606958627482676962050052),(171,1400689308939542583),(174,69519949814709887223709749),(176,1040432681274646678),(181,6789212563826609037448),(191,136904634491092),(193,1148531167496429742),(194,98967322140834),(195,8634062633576015929516),(197,465520901220480989882089241670555780825092),(199,1261055728110739476),(203,1148518522038804630),(206,819750800968704162),(207,1035923583082487970),(208,75264155635163200807690421),(210,1144051209114132606),(211,309521885453314471244692078628),(213,2535603285633552143932917880659988),(214,1153060608600088764),(219,1585328097904492576),(225,112162871017627),(226,122610245099694),(227,14094150241908870299758),(228,70730204047585356691505239),(230,139654889685115),(232,9372067506162419269800),(233,117659958763574),(235,71636714043979869497786549),(237,96725429042773705840017453),(238,140202699579566),(239,126458467967071),(240,1144052860528812201),(241,7896026188505233973311),(242,1121499673590669460),(243,1053964920901877919),(247,76170370371003156592574520),(248,1144053410284511358),(253,9298113878537547456667),(254,1441184869865873447),(255,8781690623862655934622),(256,1144052860529074389),(259,14057256753765007990836),(260,1720444884831944751),(261,128452426897000134244384806),(262,9408893422719886155930),(263,572025877857476633),(264,4612095878432830185497),(265,414381199336071193),(269,1071983718196240553),(271,8043681236126786052178),(272,16912449569),(276,1144052856032034879),(277,11879694508),(278,11879694504),(279,12544821917897786294354),(282,25692219556204164505796614),(287,1720501513976012894),(289,4612172457768370216980),(292,1711436585126035509),(293,6937099128260968175037560423899221),(295,841874489320014090912085483602),(296,1135026967227105375),(301,9408879931715770368183),(302,1396149973036736550),(304,11437233557519181594646),(305,8486331036854419472534),(308,127242578699636776481374212),(309,3468402264857372975129),(313,16712024187),(317,102767992808159001881255956),(329,12986931216290182504479),(337,9408915964910835785887),(343,14057256753761451196510),(345,1638433),(349,208915733127213),(351,210015244730399),(353,112162871140533),(358,139104932913371),(359,1711436585126035515),(360,119861130461267),(361,9445872496306011209884),(362,9371756706655000764471),(367,1589840495638200382),(369,1441182670775509024),(374,140203706343607),(375,93696436745360302324047897),(382,1148546563276267675),(384,8486340043504723419230),(385,1121514519010992287),(395,131406606549150),(397,1121524962491711542),(399,119860593516741),(401,1053937981793280162),(405,136904634441911),(408,117655999266875),(411,112163609419970),(412,116561655931074),(413,116561924366530),(416,1720444884026351671),(417,1121514518205718697),(418,28412966863751764668317721),(419,5050889508714959228579277161291925),(420,8523296583146639048873),(424,103371643899031515965349970),(425,1144051208979914921),(426,1035945575462789314),(427,1638595),(428,37781219511454120953511958),(429,60755865127082347388518564),(430,77380587561799738015039668),(431,981884780566716470),(432,9408879919619531792553),(434,122609909481630),(435,106397278465679639865393177),(436,1135028616763580605),(441,4686022485557503238166),(442,15772319828),(443,122609909481623),(447,9298014799895232462997),(448,102766738411479971157155908),(451,1387141124380106772),(455,7527113854721228750996),(457,1585318751787130949),(458,1585318751787130912),(459,9335043405377388781716),(460,77380661434353223074275511),(461,572015982387306518),(464,1040449723704819863),(467,529894558580180398503828897878),(469,8080547705427703546004),(473,9371792768990950310058),(474,4685882870672667426838),(475,1720444884831887391),(477,14647124667723489001476),(478,12215083159),(479,124826276897692723404488783),(480,138553096568925),(481,126941269766614630185648198),(482,12986931216290182045721),(483,972891332455989384),(486,1040450275608436872),(488,963872587053187123),(490,1121523315238314165),(496,14027423944),(497,14027440328),(498,1040435979809530006),(501,1139541013624758459),(502,1540300897388240918),(505,4612181473767207813180),(507,1711470121371525180),(513,1531292598688980997),(514,139651399278683),(524,93699573259375107755196438),(526,37783433282876401445699616),(529,14832697541),(531,69824827285529),(546,117659824545844),(547,1139539363350618269),(558,1540281106178695193),(559,4612235516961662623794),(560,8670974137770540777659),(571,1153061708111732919),(572,1144045709810909342),(574,1121499673456353428),(581,1121498573877608575),(582,309521885453314471244692078612),(585,138553297944788),(586,1058463023441027221),(587,139654017663206),(589,117660563300503),(600,9187518997881305866403),(601,77077802691065819533222057),(602,12617996333166656397331),(603,103367843446410118131081241),(605,140754603065503),(606,7379508328000121380923),(607,70730351788226114873680031),(608,75264118741675603815604374),(610,9408979025202297626811),(611,139652943790294),(612,12987471649895002865750),(613,127007888679061),(615,534855081420124569127595991093),(629,9187518998433008001192),(630,65289853491009663064588439),(632,136903896236090),(637,1153061708313059515),(638,11807060223746261811254),(639,1135011572252835989),(640,1445724208050700341),(642,628939434309898140120049188886),(644,208915598762076),(652,990912327162749087),(655,16913375466),(656,981884782848458815),(662,106394881037472254000619552),(671,631425893780504974101727059993),(674,139654017630367),(683,237502699552818),(690,139650460467263),(704,139653681111064),(705,37783433354951589750259786),(706,117661972283475),(717,1720444884026638395),(731,14351864145614343290884),(732,11437553330685045260313),(733,14499438098204019703812),(734,9372081016411545583740),(735,38388006945221697126178836),(736,1144034166481862739),(737,14794631044877875544068),(738,3514721),(739,14094366414690984083550),(740,8670969634721742938274),(741,3547457),(742,563010433741979690),(744,139104127639708),(746,14315015698961427202052),(747,17780270328602092265278209970992627716),(748,14610163604140780027908),(749,1121517267924459716),(750,14942204997467551956996),(751,227057339088946),(752,14351918195407746891782),(754,14610172612439680614406),(755,231455385600050),(756,188574432116786),(758,2285845),(761,1144052858179993724),(765,3449113),(767,3547417),(768,3186971),(769,3219739),(770,140201558532283),(771,936859236700815528),(772,12080062519),(773,1135026967226851414),(774,981902378725433398),(775,3219755),(776,69823657405488098287272086),(778,3514715),(780,3416373),(781,3449141),(783,631420149132809441467375648930),(784,3547445),(785,194072325873719),(787,3449143),(788,1135028616763637933),(789,3547447),(790,3383611),(791,3416379),(793,563009331009085466),(794,981901279079587892),(798,1724930340504141856),(799,3383643),(801,1153061159295443070),(802,572008835225968695),(804,120960977592474),(805,3416411),(807,3468402264857574285337),(808,1711437685778645084),(811,1585317652275527705),(813,127242910916704578211946521),(814,229256362344498),(816,139654889947259),(817,119860189896787),(819,65893098420252774008266834),(821,4612235508163153403924),(822,4340881342008751565840525579182105),(827,8456454161),(829,3449189),(830,2535573579910046747373194021666866),(831,3416427),(833,3481963),(834,64684172600638144565125202),(835,126458468663379),(836,1153058406019793064),(837,3481969),(838,1040449723704975529),(839,140203773485214),(840,981901275522916436),(841,12544686789010123300889),(843,12080996517),(844,828761848514101396),(845,1053964373293850778),(847,16644751449),(849,139650057699387),(862,1071983718196175017),(863,118761551593629),(864,1148521271623278765),(865,1531343733496643669),(867,12819243180),(868,9187325324954648723604),(869,1144052858045317213),(871,12544821917895638032466),(873,12986931216839870775321),(874,9187451444438664585364),(876,1540281106246066198),(878,12215189561),(880,9335174015815238623358),(883,9372081033454244249724),(887,1720444882952609847),(888,102766516987501241413812277),(889,12215287865),(892,1544801747900751925),(898,572004987136565273),(900,210015244501051),(902,1053962167961600093),(906,1585318752055590937),(910,1441244243896524853),(911,5192928284427465011902608148193460),(912,12080971833),(924,4605253625684767285335540758245291471973433348),(930,9408681751889541669027),(932,193141617527008043445176549380),(936,11363464596172743024660),(938,11363464597822077575204),(940,11363757330148522106900),(942,128657827389637),(1038,14462598659850004201478),(1039,1582191371073917402547305542893572),(1040,1121523315708190921),(1042,208915598884917),(1046,126446051975189),(1047,1148557009912447166),(1048,9408879922918737764521),(1049,1148557009912447198),(1050,3383607),(1052,1724175665335251888982071854546948),(1053,210015244632123),(1054,139103053717676),(1057,93694961032856553415655449),(1060,995399983804162202),(1064,140754468577483),(1068,14228717657),(1069,9408961000904961990831),(1070,1630371791967707210),(1071,1630370142700265514),(1072,1076469725167837367),(1073,14130485216627453763609),(1074,1121518367436087446),(1075,11363757331797856657444),(1076,1121523315238314134),(1078,116554340130821),(1079,968391031363518614),(1080,3137879),(1081,1040449725718405270),(1082,1387139475112869893),(1085,3383679),(1086,136903694655657),(1087,3416405),(1088,11806416151267133292576),(1089,1866199586675567109017255218135060),(1091,6715425560590581145654),(1092,824258248953872534),(1094,12544200349672563974212),(1095,140754200223945),(1096,140754200223957),(1097,136903694672053),(1098,136903627808952),(1099,3416445),(1100,1058466323385409690),(1101,208915598639163),(1102,1121500773102297238),(1103,101167217803325),(1104,140754199961781),(1108,136903493492920),(1113,1121514519010910377),(1115,115461049669148541612539998),(1116,1720444884026744894),(1117,113262516822174),(1120,1040432131384615062),(1121,1153061707843354831),(1122,1153061707843297487),(1123,1720444884831887422),(1124,1148521271623344282),(1127,136901345747033),(1130,136903694672041),(1133,1715923141249400857),(1134,208915598884956),(1136,2892117),(1138,11585118262331840045082),(1139,208915598884924),(1140,3383639),(1142,3449175),(1143,1720444884831944759),(1144,1720444884831887415),(1145,3137917),(1147,1720444882482847799),(1149,210015244476471),(1152,12618144953603694714902),(1153,8523224525002375504008),(1155,470968576149796767899684002923542193684484),(1157,1711436586065559605),(1161,11437945212580626333755),(1164,128656686538949),(1166,119861331796058),(1167,1148548761762881719),(1168,140754199945385),(1169,14094366441079263150174),(1172,1396148323769294870),(1173,1396163717200535577),(1174,14351958748145626693636),(1176,1396148323836420118),(1178,1261054628464893974),(1181,175925887434769),(1183,1121523313090568342),(1184,1873567271357341758),(1185,1441196415140692000),(1187,1139532766214004938),(1189,693273021504043199034315448328),(1191,2810167),(1193,1040453574143418569),(1195,1121517267924459668),(1197,3137847),(1198,1585318752055631897),(1199,136903627710648),(1200,103371644043195082955489362),(1201,102266796671027),(1202,37783433282876401110130710),(1203,1076489516310028442),(1209,37783433291900095253938208),(1210,140204713124056),(1212,1715941285204705374),(1213,623992509856440410850940780650),(1214,4686036005155095937084),(1215,1387139475112828948),(1224,106398090095398386175434784),(1226,1076488965346123938),(1227,11806479189566885912624),(1231,15906717853),(1232,1040435979809480854),(1237,140202632265839),(1239,963886874127425559),(1241,1711436586065690715),(1242,208915598770267),(1243,855787295844130979),(1245,128657088421972),(1247,11363865418738669363250),(1249,4686036004055114489926),(1250,119860995530845),(1251,12618144953603694714950),(1253,1058450378654703789),(1255,1724930340235640864),(1256,11437373172956055117849),(1257,846815063408023933836258328631),(1258,138552223965364),(1260,1441185969645985817),(1261,8633891473697612832933),(1262,1004421478052601992),(1264,139652608213087),(1265,119861129764959),(1266,1720475121737195579),(1268,136901614280841),(1269,981902380738797652),(1272,14363033689),(1273,1270046982970499095),(1274,1878070869105270837),(1275,140754200207561),(1276,1135037410910306460),(1277,15121510078609214046209153087049875460),(1278,3434429106416349445111423792840035259767635972),(1279,11437553315291949621270),(1281,38387896170165717896175641),(1282,117661972889689),(1284,38365611197765780921311502653806152128594427559940),(1287,69516112662215539636289564),(1289,215427258686277483925356986372),(1291,12685025454),(1292,900766658879512629),(1293,92364815654935),(1299,139101912670389),(1304,8438017250200515007395096481423410),(1305,1040453574143320214),(1306,1144042960293060660),(1308,1715941285204574270),(1309,115153652720558836355342361),(1311,11806488197316097802265),(1312,11806479191216354689049),(1313,4686035995257142181913),(1314,382840057146810393),(1316,12080865429),(1318,120960977551519),(1320,12765570287405265018909),(1321,1144036915529965726),(1322,1441185969578876953),(1323,1441221703706779673),(1326,2892123),(1328,12617996333166656921670),(1329,24482445145825900224364548),(1333,990910129817329860),(1334,2892097),(1338,1589839396126687324),(1339,115758115630366150942695449),(1340,14020507397294648148076),(1342,1441185969646010415),(1343,36875632095519254342303794),(1349,990910129817362633),(1350,9187518980837935972488),(1352,1148544913002586302),(1353,1121500773102297254),(1354,1878068120326152227),(1355,1896082518835634211),(1356,1148521271623344298),(1359,104466155413658),(1360,12544200349122673680409),(1362,120960776314901),(1364,1531273906789720089),(1365,1153060607593390277),(1366,1585318751787196445),(1367,170982246072370),(1370,4612235516961729691698),(1373,140754200346805),(1374,11437553313642615029798),(1375,309521886043610281603397730324),(1376,1720444884026613847),(1377,15906439365),(1378,995399983804268701),(1379,1630370142700265546),(1380,1139515171880214698),(1381,140754199961769),(1382,572007186294095922),(1384,302083666747754687315216580633),(1385,13691846853),(1386,229256563875932),(1393,1711437685778645077),(1394,107214464581781),(1397,1139540462862295221),(1398,11476992165),(1401,11363577188362450542617),(1402,4612172439626495467540),(1405,98966986522773),(1406,1148520721666203814),(1407,210015244607575),(1408,1387177408398270500),(1412,103366643802266),(1422,846827153773051746698299850807),(1423,616563659809352239834249511062),(1425,1121499123834806441),(1426,3468402263757861330969),(1429,1441220604195168281),(1430,11806753976772442693684),(1434,860289795624386711),(1435,116560447045689),(1439,4686036005155968368732),(1440,8523224523902394065032),(1441,572025879535648827),(1446,968380583385489559),(1448,27985420347),(1450,120960977461407),(1451,999917329072120009),(1452,963874786144207003),(1453,14020097521898660520021),(1454,1148544913472209071),(1456,119860459299015),(1460,100066162565269),(1464,4686036004053235204121),(1466,130306423758996),(1472,121510733455532),(1474,1148544912465666214),(1476,14130777950603501297690),(1477,1139532216055341243),(1478,139101912670395),(1481,208915733127260),(1484,4612095880082298961945),(1485,1148544913472151727),(1488,1121513418693992617),(1489,1139539911093215405),(1490,1121518367436087494),(1491,136901614297225),(1492,1148549312122437783),(1494,229256563884123),(1495,4686036005156035461182),(1496,1040449724174753958),(1497,963886880704323638),(1499,1441185969646010397),(1501,8523364145386782736542),(1502,1040435979809628329),(1504,127008022913175),(1505,1040449725718405303),(1506,11806479191216153337888),(1509,3468397760158233960473),(1511,7896161328935352320062),(1514,1148544913002389679),(1515,9408879927317589729454),(1517,1071983719337238694),(1519,102766738411480520912969796),(1521,102815747006615),(1522,139654621479007),(1527,16913350765),(1529,1441278337079476286),(1532,12617996332616766644249),(1533,14094348417884660645950),(1545,11585104751532957933594),(1546,8634040065543119741011),(1548,777501304935034430072732221466),(1551,1058433333942468756),(1552,918837140468826260),(1555,1153060607593242805),(1556,1153061707239121071),(1557,131407344877727),(1562,8707723493685574607012),(1563,128658296529007),(1565,1148544913472184495),(1566,115461049813296165617090666),(1569,16644735065),(1571,122608030015637),(1573,7969961822627082551445),(1578,208915598368821),(1580,106663500767381),(1581,136351656140851),(1582,954863182198333499),(1585,9445854479708478570680),(1586,103371644043146704041164855),(1588,126456320483391),(1590,106663500800151),(1593,102266662002749),(1595,572025879535517755),(1596,846779545894019226),(1598,126456051523643),(1599,1121496924677275796),(1600,113811936993429),(1601,1053958869560975444),(1602,1040435979876753583),(1604,1121523313560445097),(1605,136904634474709),(1606,1058450378587398298),(1607,208915598762037),(1609,139654621216831),(1611,1144045712696926382),(1614,572016533485207614),(1616,8633923006041897058458),(1619,8228243272802927886523),(1624,4827755765672994872631162500858019),(1625,927846539149631651),(1626,93701122929993593387991102),(1627,116561655341149),(1631,999919528095088794),(1632,14094348400292474601566),(1641,175926021652497),(1642,69826169618494),(1643,1071985917353828522),(1647,193520221224977),(1648,117661166985311),(1649,1139539910891774106),(1650,8633932013241286017178),(1651,8634067138824910356628),(1652,855787295844196525),(1655,12654858281820885524505),(1656,9335110967619613073595),(1659,126456052408487),(1662,9445872506752915439803),(1671,1121513418693976233),(1674,77077655112609079869554862),(1675,100059786469400),(1676,846777347407716521),(1678,102766516906484827102527542),(1679,1139539363350675613),(1680,15704342561),(1688,9187537021075908370600),(1690,14228349077),(1694,1144052860528795817),(1696,28413003779759010004525081),(1700,139654890201272),(1702,1441261844136173627),(1706,38387896170165717829066777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119423483cf0065 0x32da28cc5191612 0x322292c43d087e 0x14f63388533912e) (w 0x19240198b5508c1 0x1724084811b08d2 0x31fa230c4e109c6 0x253c42145418996)) (q (w 0x1e7c3b2879508ba 0x151e677845c8a87 0x1e322a9c5290ff9 0x13445b8c3d0d1a) (w 0x2c943378a3510f6 0x128c237843909a6 0x164c13985811a42 0x320c1f48529186e))) (q (q (w 0x1e322a9c09d0aa6 0x1edc21387f306a6 0x14a43c645738b26 0x2ec0c086c68af7) (w 0x137c0d781b104da 0xa145d081950082 0x16042b9857b035f 0x14a461b85930aa6)) (q (w 0x1fcc213831a8363 0x83c64188910aba 0x14a44078921146a 0x1e342c981b10b62) (w 0x6c62c985810a52 0xc6e1db8871096d 0x5421dbc3d50f05 0x127426a44b7807e)))) (q (q (q (w 0xc4c16c854b0b5a 0x149c15c815b178a 0x1aac35685c50b96 0x225413b850909ab) (w 0x254c25984b68a97 0x149c2a587a10f32 0x13ac25984288a97 0x149c3e887e50696)) (q (w 0x1e8c26a890a8aa7 0x154c44a854b04ee 0x152e13984310872 0x242c26ac27f09a9) (w 0x135428445538f46 0x15ce13984730aa6 0x10fc1a5849d0851 0x19c22bdc79909a6))) (q (q (w 0x1e840ad857b15aa 0x9cc2a585530ae6 0x323c386454b88e6 0x11cc3fd45539216) (w 0xa42a587fa8ae7 0x152e3b981b11016 0xa1c2bdc95f0fad 0x23222a5c78b0a96)) (q (w 0x115c3e382a901de 0x225c32582cf0afe 0x84c26987b50ce2 0x1fc421b849f07de) (w 0x144c3b9854b02b6 0x15cc13988050ff6 0xb3e0d8880b0052 0x1c5228c8b0fc9))))) (q (q (q (q (w 0x1dcc2ad882f05b2 0x149c16788090b5e 0x152e3d081b11016 0x13ec3da85470fe1) (w 0x16bc3d0854b0732 0xb3c404882f05b2 0x202c01487fb0a4e 0x1e2a2a3c7730362)) (q (w 0x16bc2ae8547050e 0x6c440582cf1012 0x1b8425b84ea859f 0x231421081fe896f) (w 0x16bc419882f0976 0x149c25b87df12ea 0x190a0ffc2cf0362 0x10860ff81b10b62))) (q (q (w 0xea401f8151066d 0x7744ab84110326 0x10f427784291896 0x108c20844b789be) (w 0x4c2211c43d12ae 0x4c65f78af5040e 0x8843d380dd0f75 0x96c1bf80070262)) (q (w 0x316403788650b46 0xd2c21180a10136 0x224426f84b709e6 0x9dc167852709ba) (w 0x3760ff84210052 0x4c614383b7059d 0xb3c29382ed0511 0x2082103c4210262)))) (q (q (q (w 0x15e43ee425b8966 0x1bc2176c06b0d4e 0xbb43e884b78cc6 0x81c12d879909df) (w 0xb3c293827317de 0x7fc01480dd0782 0x1f7a06ec1310842 0xf0427741318362)) (q (w 0x152418941ff97de 0x1eb43b5827d02b6 0x1a642e582a90d1a 0x15e405086ad04aa) (w 0x137c33187dd07fe 0x10c41e087d105da 0x16bc5f781ff0f32 0x158421f84210052))) (q (q (w 0xb3c06e88950aba 0x1bc12a40dd84e6 0x9b40f586c683ff 0x2a340ca82851206) (w 0x81e28989b283d7 0xcc13283d309e5 0x16bc17d814d0aba 0x1e0a132c833105e)) (q (w 0x1086167804103d6 0x13be31589d10f59 0x13bc32f845d0f59 0x2abc12e44ef8f32) (w 0x151e3b387650462 0x1f4c2a384ef1239 0xfbc3e944ef8886 0x110c277891d0a8f)))))) (q (q (q (q (q (w 0x4a4279804d0312 0xb640a6836507a6 0x20cc4ba882f0b5e 0x1f52277c02904e6) (w 0x4c401487d307de 0x4c4014821f01ba 0xb3c27787dd0842 0x4c421080dd0a4e)) (q (w 0x23b400184168263 0x160c353823d0476 0x87e24f89b508be 0x4c606e81310fa5) (w 0x1eec1e082130ef1 0x343c3c8423b9002 0x2c72210c7a7047b 0x1084118865d0cb2))) (q (q (w 0x10dc3bc44218f76 0x4c4139823b0842 0x1e4a11dc0dd04a2 0x108609881b10046) (w 0xd8c0178aab0675 0x137c0ce81a30252 0xf4c5c284dd0792 0x5342ae836500f2)) (q (w 0x25d441785af0882 0x4c411d84211066 0xbe29382cf01ba 0xfbc22089751001) (w 0x6c401785c10b0a 0x205a017c13101ba 0x205a11dc029013a 0x2ef219dc1b10842)))) (q (q (q (w 0x1e9c3c883d386c2 0x9443f583c10c9e 0x2e843c844218ef2 0xbc19d82650842) (w 0xb3c0d885270476 0x1422017c13101ba 0x1edc0e9876711b6 0x1d41b28c3a8477)) (q (w 0x87c3b8433b80f2 0x72413585130d8a 0x9c2e2852c843f 0x1ff428486a70d56) (w 0x10dc065815b0426 0x10dc11d40278052 0x117e118845e89df 0x10dc0ad853d09a5))) (q (q (w 0x1e2424f84730ec6 0xbc0d887930052 0x14f61b08c888a5b 0x1dc4013c27d004d) (w 0x27c411d821f093e 0x9cc4548585138a 0xbc06e81b10a4e 0x4c4296853d0052)) (q (w 0x144c22f421f859e 0x8ee3ba87710eca 0xae41188aa5157d 0x11cc22085130f3e) (w 0x9c23689c50e1a 0xa429382730476 0x14b410f828704ee 0x9e1678131005e))))) (q (q (q (q (w 0x1ecc3b3847309dd 0xb3c014853d004e 0x14b4017813101ba 0x248416a87ec804f) (w 0x7843de85b113ee 0xbc2bb852d004e 0x154a013c1310362 0x11cc139879d09aa)) (q (w 0x6da017c0290fde 0x29e44f886ab0b8a 0x1dbc0ad802f1a1e 0x11cc3f9851304e6) (w 0x4c43fc80290fde 0x1e1c06e80270362 0x19b2017c0dd004e 0x11bc26f819d1242))) (q (q (w 0x16143f08079170a 0x11043d8876f06ca 0x99424e84bb0862 0x1fdc41989750b5e) (w 0x1fe401487ef005e 0x6c42938131004e 0x22e2013c0dd059e 0xbe1738c8f11e6)) (q (w 0x37617982f10065 0x52c2764131853e 0x67621e8ba5085a 0x14820dbc5b11141) (w 0x1b40e641e383c6 0x24ac27841cd8cc2 0x1ad400686271002 0x1fdc2cb80cb086a)))) (q (q (q (w 0x1fac3bc82290f76 0x2d44359421f839a 0x7340368007038e 0x165a0e3c793043e) (w 0x6c20f1c59503c6 0x223c0db81c709b6 0x71e2d8879302fe 0x25ea10fc2af11b9)) (q (w 0x136c0d88bef167e 0x27841e087930b7a 0x109c3b941b1838e 0x8a63f887b5038f) (w 0x223c0db87930362 0x33c428c41b18b62 0x27a0dbc10908d2 0x4ac09380fb0706))) (q (q (w 0x8ee67e858a81f7 0x6b611d8b8b0359 0x1042132c4a50525 0x1c5a149c33315ca) (w 0x225c62a42af8052 0xb5613f872a859f 0x15842078277137d 0x1c8c375881e8707)) (q (w 0x14469e87a8886b 0x10fc01185850d96 0x6943c987ed0fbe 0x156c0f885b08047) (w 0x2054011c7930046 0x11ec53a8cde80a3 0xccc20641a58866 0x117e15c893a83e3))))))) (q (q (q (q (q (q (w 0xfa423784390285 0x50e03e807f0e86 0x19da26ac56b0b31 0x1cda276c49f0952) (w 0x1d1c10984ef83d6 0x22a444a872b0082 0x13c63ab86770e5e 0x257c3a385170349)) (q (w 0x159c27887430e7e 0x69633b875708e6 0xa1c399850108bd 0x6943ab872f04ee) (w 0x69633b856708e6 0x1d1c27683ef0689 0xa140a187371122 0x1574395873304ee))) (q (q (w 0x6943ad85af1242 0x1fc041875f0cee 0x252a0a1c72f0eae 0x35c434874310b2) (w 0x16e412f87470182 0xc4431d85fb0c4e 0x1cac39b82e70462 0x9dc14382850e66)) (q (w 0x1d5c040807d00fe 0x1cfa03ec1430e5e 0x6963ab808192be 0x30417381610e6d) (w 0x23b42e583ed19a6 0x13b426b86730cf2 0x1fc04181a50e8e 0x1f42b084310286)))) (q (q (q (w 0x13ba0d2c72f0eae 0x1cac3a38041084e 0x1cbc3ab83531152 0x6921a2c1430b26) (w 0x1f41a2874305aa 0x13b44e788c6834b 0x1d1a041c07f0106 0xb842b780830102)) (q (w 0x694399804d0e76 0x1d5c03e85610862 0x83c399407d8286 0x10f439587431a7a) (w 0x50c2c987570e5e 0xe0c3a140818eb6 0x107430d846d08f6 0x9e422f82b90c76))) (q (q (w 0x1cdc399823105ce 0x1fc04088d510fa 0x1d6c2b1872f0eae 0xd62040c14300fa) (w 0x32c39541a584f2 0x1d6c03f82e7034a 0x50c040874700fa 0x158c061808280ff)) (q (w 0x1d1c0a1807d0eb6 0x1cdc46a84310102 0x1fe3ab872f00fe 0x1f403f8d3d0e65) (w 0x50c2c9872f0eae 0x18c0218047141e 0x10e02f8061008a 0x1fda022c5af1595))))) (q (q (q (q (w 0x20043dd87790426 0x17e1e084b6808f 0x1d403b81310765 0x18e23787e080c3) (w 0x96a03ec4370ded 0xd0c5a685b11752 0x1c2c1a5842d09be 0x1c2a03fc71b0df6)) (q (w 0x1fe03f8081887e 0x23545d3815109d5 0xf5437f83730e06 0x128c040870b12be) (w 0x1ca438d802d0ada 0x1c5a040c07f0b5e 0x1c6c03f8081059a 0x1fc447870a80ff))) (q (q (w 0x206157872880ff 0x20e3858ba10df5 0x17dc01689350ded 0x22a041c0830e1e) (w 0x1bec29e8d3d009a 0x1c2c04186ff0506 0x10dc07540838e36 0xac016815b04fa)) (q (w 0x1b6425480808057 0xb60168031083e 0x20c381802b0ded 0xae2fb807f0e26) (w 0x1fc389807d0059 0xae391802b11d2 0xb626e84df1699 0x9b2018cc5b0f95)))) (q (q (q (w 0x1d9203ec2710936 0x71c3f8407f884e 0xac02189068103 0x30e02185d48107) (w 0x122075c0430bb1 0x10c2ee40498086 0x69602185c28287 0x19e015804300cd)) (q (w 0x71e021802b0bc1 0x96e01580430bc9 0x9b601580431039 0x2822138c02b0b6d) (w 0x16ea157c0430056 0xac53142d58056 0xd1601583ba8687 0xd6601580430e71))) (q (q (w 0x45601580430229 0xe0e015804313f5 0x8d6021802b0469 0xeee01580430e91) (w 0x284a029c02b00a5 0x9a220fc0430056 0x27f2134c02b0086 0xac496445f8056)) (q (w 0x34602180d08937 0x46601580430231 0x62e01580430315 0x12de01580431071) (w 0x4e601580430271 0x2c20a9c02b02a5 0xac2eb40b18086 0x10c21a402b8086)))))) (q (q (q (q (q (w 0x1fdc08c879c8087 0xfbc3cf41198db6 0xadc5db44358f3a 0x10cc1738418856f) (w 0x11d407544ed8836 0x116e22d8459068a 0x2f9424f80290ffd 0x42423444758fea)) (q (w 0x323407d805c89df 0x41c1508a9f06fa 0xdf6294880c81f7 0x5341538175016d) (w 0x12fe0838077097e 0x52c65380fb1499 0x46207dc4bf029a 0x21ec2cc81d311e2))) (q (q (w 0x1b9c2b1857d0d42 0x138c04f80a1080e 0xb6423680230606 0xb0415482f30292) (w 0x2a7c25f81cb00c2 0x11942438cbf0052 0x205208cc10701f6 0x136c203842b0452)) (q (w 0xbcc0a484e3013e 0x2a7c0148119097e 0x41c07d8465197e 0x466220878281f7) (w 0x3ea114c2f319c9 0xc9c23542c189c2 0x71434d8ba488d7 0x41c23580fa838b)))) (q (q (q (w 0x11ac0a68ce488d7 0x3ec00a810700ea 0x147c1d740158582 0x8a401940fb87c6) (w 0x536013837c820f 0x2af20c1c2fb0305 0x84a114c8fb12b6 0x1fec3da82c188e6)) (q (w 0xa43cf42fb8ee6 0x109c13587a908e6 0x128c4a387fe86fb 0x2c413643e3893a) (w 0xcc61485aa88d7 0x1fc3ce44bf86ca 0x30d4674407f8f2a 0x2ec5d0804089e3))) (q (q (w 0x1406037840e8177 0x146617a8b591191 0x2d5a294c05b0c51 0xd1c26044c38986) (w 0x127423389e0868f 0x6f40dd802a88cf 0x294452e83c48377 0x59c0b4820a837b)) (q (w 0x1e403a836482cf 0x92628b82488417 0x12321e2c06b0d4e 0x15544af82770572) (w 0x2a841ff87ef0aa2 0x165a1e2c0a9078a 0x19cc35a84d91102 0x9a40ad85210c76))))) (q (q (q (q (w 0x1544370895f050a 0x1b7c55083ff0fde 0x9fc1e288010152 0x136415b8342891b) (w 0x56c3d9852105c6 0x1b844af8089050a 0x2bca044c27f0dbe 0x2a400c89d10612)) (q (w 0x2784333401984fe 0x643d98acb0b5e 0x25fc04487ef05a2 0x17fc31085cb0ce2) (w 0x193432a887f106a 0x9041fc827f091a 0x1f541e288010152 0x28ec32840198872))) (q (q (w 0x233c01189e10a2e 0x1f5443e843f0fde 0x96a044c0190f3e 0x172c25584a705c6) (w 0x1ab413e826b00a6 0x9cc46e87b30d4e 0x233c36f84db07a6 0xfe421f82d10fde)) (q (w 0x1f5443e808902b6 0x14e3fd80190f3e 0x22c3f784270f65 0x16bc01187d5087e) (w 0xa1c3fd89210ac2 0x1e7c0298801009a 0x23c200cc7710032 0x343c3ea405390f6)))) (q (q (q (w 0x96e00c87e30113 0x184c38a83b900cd 0x5e40e080a50686 0x21741188b2b05ca) (w 0x9c3d980a70b9a 0x8941138ba10ffa 0x276418987d509b6 0x1b7c15c827f02b6)) (q (w 0x186c3b885170aee 0x171435486830d4e 0x92435685cb0d56 0x1f8c12d879f0ff6) (w 0x136c3fe40678032 0x19bc43d8aff0ff6 0x1dc421b815b09a6 0x16bc3f7802313c2))) (q (q (w 0x1f8c033880101ae 0x27dc3ea40678032 0x643f18067014f 0x1a9c13985528033) (w 0x9dc3ac861b09b6 0x1fec46a85610f66 0x10f44ab88010142 0x19e00c846d01ae)) (q (w 0x30a05dc4df0175 0x5ec0bc85e70936 0x11fc24080370d4e 0x200413985170aa6) (w 0x109c01185af09b6 0x1ecc11880190dbe 0x1fec05d80670fde 0x2243cf40378482)))))))) (q (q (q (q (q (q (q (w 0xd1c4ab4037806e 0xdc05340678bb6 0xf0400c40378ee2 0x14fc3d94019806e) (w 0x1b8449087ef0f3e 0x1f8c2c985af0a7a 0x1f543b887fb006e 0xf5c5ed40198032)) (q (w 0x10a40a581a3099a 0x257c1a5842d0282 0x1ecc38287ef087e 0x1dc43fd80370fc6) (w 0x22600c80230faa 0x1ff43f780c10735 0xa1426d895f02c2 0x1f5400c80230112))) (q (q (w 0x1e2401b87e30ff6 0x16344cf82d28033 0x2e340878c78806f 0x226247883d090e) (w 0x62053c03b13c1 0x12a424f80230052 0x1fc20a0c7f3021f 0x278401d81a3821e)) (q (w 0x11046704249893a 0xa403680230ab6 0x2dc43b742498492 0xa4011855d04ee) (w 0x43c12480070a2e 0x96c03489e084b7 0x1a624e81410346 0xac4319845307e5)))) (q (q (q (w 0x230c0c181d304b7 0x1c28b849d0b56 0x1a427a80270492 0x1e1a158c0290032) (w 0x145c5a142d3821e 0x13d40138249000e 0x68a034c02300d2 0x31a034c0690562)) (q (w 0xd22034c0690aee 0x31e1428b9b0a7a 0x9c00c844b0cf9 0x8c4563814100d2) (w 0xae42a986a90d06 0x642b384450a26 0x74c26d8141004e 0x127403489e1018e))) (q (q (w 0x2fbc44f83f28493 0x136c0a080270aee 0x4a158c249050e 0xa7c090809b05f2) (w 0x276c3648ca10243 0x1c1f9833b0552 0x5f40c08bef04b6 0x9c00c85770562)) (q (w 0x31c0e984db0282 0x92424e806913c2 0x328409082548563 0xc2632b876e8243) (w 0x124c18483db075d 0xb0c24f87d31a1e 0x60427483290242 0x10c4143817702fa))))) (q (q (q (q (w 0x147c1b5824910fa 0x74c12d80070aee 0x1a9c33d849d018e 0x13e40da86ab0b8a) (w 0x112c28486a90d06 0x642b380270562 0x278426d81410a2a 0x343c4f5412180d2)) (q (w 0x285c12781b30082 0xcec090825304ae 0x96c353800700d6 0x50401385150a12) (w 0x278406381d309b6 0x112c1248287093a 0x1a400c82b1089e 0x48c02740698346))) (q (q (w 0x1a603482d2818f 0x71a090c20b0b59 0xa142e787bb05c6 0x19544af803d0b96) (w 0x94425084a501da 0xfa459280a91552 0x641e087eb0872 0x6201ec27f0052)) (q (w 0x1e9a076c0290426 0x3b43dd88a10c9e 0x1fac12887f70ef2 0xa44fb888f0782) (w 0x14f43c840ed8fba 0x1be422e41418fba 0x1de413981410f76 0x643fb83ef0f4e)))) (q (q (q (w 0xfa0a0c4db0052 0x2f5c0a8859f0d7a 0x13aa0d9c34b174a 0x1e9c0a081b3007a) (w 0x3b411087790fba 0xf042108046807b 0xf41ea87f70052 0x1f7401e823d0fba)) (q (w 0xe14286403d9012 0x3b60ab89fe808f 0xf42d88acb0be5 0x136c01241418f22) (w 0x38c188402582fe 0x59c25b840101ca 0x9b429782e90bce 0x1ac18d80c50776))) (q (q (w 0x39626d802681c7 0x22341ff832d0271 0x1964476887f0d6a 0x940d8848a8273) (w 0x16c4447415780da 0x1f7401e814102cf 0x128c31e86ee807b 0x1a84029876e8283)) (q (w 0x11ec485820f110e 0x15dc1fc81cd0046 0x188c4ae40538482 0x34f425187650f2a) (w 0x64011847b0aee 0x59a012c3f9004a 0x9601280530aee 0x2a5c00e80a30005)))))) (q (q (q (q (q (w 0x160c09e89c30b7e 0x10cc06485170d4e 0x1b43c3801905a2 0x11ec034821f0362) (w 0x8c2bb83f9039a 0x962bb8167004a 0x15dc1fc81cd11b9 0x11ec359889700a7)) (q (w 0x8c47d87ac8147 0x180c13640a38146 0x353400340f981f2 0x14c35685cb00da) (w 0xfe423d80a30032 0x25e446e4025804a 0x1a4c3b54053804e 0x2fc3eb40a38032))) (q (q (w 0x4f6012828512be 0x7340e3c47b11b9 0x28a10fc57707f2 0x1a9c035816703a2) (w 0xfe42bb813d043e 0x8c23d8c768147 0x1b426d8007004e 0xfe401184a30032)) (q (w 0x11ec26d8052827b 0xfe42bb8023039a 0x28c141857b027a 0x4e41f64053804a) (w 0x2fec16c889d0182 0x9401181cd08f6 0x5fc168801900d2 0x15dc3f8843307f2)))) (q (q (q (w 0x1fc4219877314ee 0x28e029806908f6 0x12c416c80991139 0x8c0e682830b32) (w 0x15dc051802500d2 0x305204cc05307f2 0x79405083ff09b6 0x225c328857d0552)) (q (w 0x26435a86b300d6 0x73423d81b1140a 0x94011857707f2 0x15dc69e80a300a6) (w 0x28e2bb81e08133 0x44c0488aff01ed 0x115c26483930632 0x171413d8bdf08aa))) (q (q (w 0x1aac035887b0c7e 0xa3c5c986a70d42 0x55c245801905a2 0x16c42ad810d0886) (w 0x2640518577039a 0x8c012805300d2 0x2b2012c3f908f6 0x115c4ae8aad0122)) (q (w 0x1ac31f85c507fe 0xfa435386a10d56 0x1a9c03586ce80a7 0xa400c83e90192) (w 0x21404cc893004a 0x642b381c6810b 0x1dca051c0250052 0x171426984c90cb6))))) (q (q (q (q (w 0x10c405186a70d56 0x11ec04280690132 0xcf429e8606810b 0x23b432d8a610ed6) (w 0xfa403583fd0652 0x1a9c04280290032 0x13441ed84d3004a 0xfe44f880690992)) (q (w 0x26623d86ab0b8a 0x26401480c90031 0x2f042174099804a 0x2b60c180a3869e) (w 0x3de42d81dd0342 0x14ec09ec2a30065 0x2b42d641578a72 0x94042809902ae))) (q (q (w 0x55e5ea81dc815b 0x2140128099015a 0x1e0c21f83cc810b 0x167c2594099807e) (w 0x223c21f834b0852 0x153c0ac83ba815b 0xdac1d783db09b2 0x99416184f70716)) (q (w 0x171423e83b10fb2 0x22ec59a868b0d06 0x1aac050879900e2 0x17c2d6842f0d52) (w 0x77446e840307fe 0x64c013851f05da 0x11ec26e84f30672 0x159c1f485770926)))) (q (q (q (w 0x145c04280290032 0x94056885909b6 0x10ba02fc09907f2 0x14e401981dd005a) (w 0x9402f80718a76 0x15dc17686c280bf 0xb0c0fd419388f6 0x284212847d013e)) (q (w 0xffc143887d1682 0xe24176819301f6 0x17c1a7834d0672 0x145c05688590082) (w 0x124c23d809909b6 0x159c1f4857707f2 0x17e01280290032 0x25743b282351601))) (q (q (w 0x17141ff83fd1a3a 0x1a9c355806b0c36 0x159c1f4847b11ba 0x1a404280290032) (w 0x941fc805f13e2 0x9c40dc81a48133 0x7242f585ef10be 0xe4c18c80530122)) (q (w 0xff422b84c9155a 0x18fc2e2840307fe 0x1a84355806b0d06 0x23742c186a70d52) (w 0x145c04c8241004e 0x642b383e908f6 0x27c403480850052 0x9426d83f900be))))))) (q (q (q (q (q (q (w 0x2ad202fc7a100a7 0x159c1f4847b0a2e 0x8c401280290032 0x214029805f0f6a) (w 0x266108876280bf 0x92a07dc0530f15 0x27c426884c907b6 0x27c44b0419387f2)) (q (w 0x1a9c47683e907f2 0x642b3847b11ba 0x14c03480250052 0x21f407d4025810a) (w 0x1f5c02f8025087e 0x23c12f402580a6 0x1264092884880a7 0xda4584405f8752))) (q (q (w 0x2da41de840f0822 0x21601984cd0856 0x13fc207805f0821 0x23e29b81dc80bf) (w 0x1ec207dc86d0689 0x27dc0d981d30da6 0x32435585c50f6a 0x1ecc23980250f5e)) (q (w 0x6863b3815b0052 0x13f44ae806d06bd 0x10a431d8673093a 0x1b3421f834b04d2) (w 0x9043d787b50ece 0x1eb20dcc3530f5a 0x1ed40dc879507aa 0x2b43d641b98b26)))) (q (q (q (w 0x6e63da81b90f7a 0x15dc4fb81a10b61 0x6863d680250f5e 0xd7c036841f0f55) (w 0x74c3b386cd0c9e 0x71e3d781b90f62 0xc3c15680b101c5 0xe5455689910776)) (q (w 0x23b42e285cb07da 0x1ad435b86b90d76 0x1ef42b789e50636 0x1342d787ab0aca) (w 0x2ecc0e387951242 0x10dc0e986cd0f5e 0x1eec0ad81b90f62 0x2b1a071c7670342))) (q (q (w 0x2a5c33f89c70006 0x1ad435980c511da 0x1edc01385c7001a 0x183421b81d30d9a) (w 0x1e5416687b30ada 0x1d9c0dc87b11a1e 0x27dc2d787bd0f6a 0x6843dd87ad01c6)) (q (w 0x3163bf87b509b6 0x135a071c2891151 0x13840db41a18686 0x2d402e41b7890e) (w 0x6e6206840f066a 0x189c43d85991969 0x1ffa0e3c6a70d42 0x44c07c40198032))))) (q (q (q (q (w 0x304c102813b0122 0x186c31782470522 0xaac119863b0c72 0x3e608e81a08123) (w 0x9d2089c0c7053d 0x87408d829f018e 0xb24027411d8432 0xa9a09dc29f054e)) (q (w 0x4c609880c7818e 0x6e20d0c1f10a01 0x51c10641b983e2 0x7360918010828f) (w 0x14a044c4910111 0x184413a40538126 0x137c26e80b701b2 0x20f40dc409389b6))) (q (q (w 0x74e00387ca83a3 0x15742ad82850231 0x7962d7839883c3 0xfbc0da885f0fe5) (w 0x3bc009845700c2 0x110414940618032 0x2c2408383d907c2 0x1394192832700c2)) (q (w 0x1624248848f0112 0x125c013804d08da 0x1acc33f864b098e 0x9cc02881e11246) (w 0x18604e81e513c2 0x41e1908ae50825 0x7e00e801f0499 0x7c60aa82eb0619)))) (q (q (q (w 0x7ee1f4846f01a9 0x2f2a102c7a10946 0x1dac202801907d2 0xf402680190f32) (w 0x2fc275420d804a 0x22341948192843b 0x1ae403588ed0b8a 0xfe44f88ac10d6a)) (q (w 0xfc3c3819388de 0x18c592421f804e 0x30400685050f3a 0x27c410f828502c2) (w 0x15b4106821d13c2 0x13400c83e907f2 0x836012803d004e 0x8c00c804d0409))) (q (q (w 0x32243f2421f8fca 0x352401e802505ea 0x8343f04221850a 0xb640608023076a) (w 0x32240b0843115fa 0x136c05f88d5032a 0x586142806d0032 0x8d62d7823b03c9)) (q (w 0x58411a806d043d 0x5aa0b0c221012a 0x1e0a0b5c2c7142e 0x3f4152421f82c2) (w 0x1e2a110c4e10a06 0x8f60b0821f043a 0x19bc43d80e50b29 0x141c09d42498ada)))))) (q (q (q (q (q (w 0x1e1209dc27500da 0x1ad4194806b0702 0x27841e5859d06c6 0xbd443080330046) (w 0x67c09d82d905e6 0x1b427184db0032 0xfc11e89f10a4e 0xbc408e413b82c2)) (q (w 0x47610f806d0276 0x4ee0c9846f0991 0x166435a806b045d 0xbd401189e10ada) (w 0x1b4168801905b2 0x3543d04193809a 0x20bc4f087e508de 0x6426d811d0326))) (q (q (w 0x1b411e82d1009a 0x4762d780fe81ab 0xc5a0c9c20d0045 0xbd42d4811d028e) (w 0x1b426f81930b5e 0x8a0c9c0d5047a 0x640c981e5040a 0x1e1406a804d00da)) (q (w 0x943c240d582c2 0x58406a803d0327 0x15b400687d281ab 0x16c40f041618032) (w 0x13220f0c0d50aee 0x1aac47685c51202 0x1b6426442058d4e 0x1ae4106c8ed0b8a)))) (q (q (q (w 0xb0c0eb421f8d6a 0x138427180d883af 0x6640c6878a845f 0x35c142807c847b) (w 0x3540f0803d0f16 0x8b211ec4df047a 0x14740e581f709e2 0xa4c27241f7858e)) (q (w 0x6140e8805703ee 0x3540268ba10882 0x7de46a878a830b 0x18408382c91a3d) (w 0x18606a804d09ca 0x5ae0268b2302d5 0x149c1bc83a307b1 0x58408d80330826))) (q (q (w 0x304004803518b2 0x8c5c6816b04c6 0x156402084c70862 0x1842708355035a) (w 0x78401e823d030a 0xd606a81f7087a 0x164405a8ac30825 0x13840c280350072)) (q (w 0x8f40fb843d00c2 0xd606a81e1007a 0x171422b83ef0991 0x2fec35986b90c96) (w 0x2e8c15282d901de 0x11b42c4883d0396 0x278403081ad006a 0x3540fb8431087a))))) (q (q (q (q (w 0xf400c80230ada 0x30a01ac23d03c2 0x4444f9838d0c02 0x3400d84d309a2) (w 0x115c2e286b50bf6 0x2b0435c861508aa 0x6e25183ef0ada 0x219421681e714a5)) (q (w 0x10dc3c3806181b2 0x1d8c11e84dd0862 0x35401a84db0176 0x30e0f0803d009a) (w 0x137426d843d00c1 0x18606a823d006a 0xa3c06187210035 0x76423680230032))) (q (q (w 0x9c0308787107a 0x13406a803509b6 0x9ba00dc1e1007a 0x2b0c2ac85910532) (w 0x104c04f8441000a 0x462002c0d5081e 0x35401a804d0176 0x1e0a088c1e1007a)) (q (w 0x8f408882c703a2 0x13406a80350176 0x4fa088c1e1007a 0x164415282a103d2) (w 0x3040028a490222 0x1e1c00d80c3001a 0x137401380610176 0x13411e803509b6)))) (q (q (q (w 0x8c2b681e1007a 0x79a002c01901aa 0x14e418b83771342 0x47411a81ad1122) (w 0xbd406a85af105e 0x5c406389b68037 0x30ac0a5891e806b 0x1844ab80de80c3)) (q (w 0x35401a8a9309fe 0x186002801b05ea 0x2c7c09182fd0021 0x18413a8197136e) (w 0x18600282f509be 0x3fc2d480b7062d 0x255c20985590642 0x227413784ff00be))) (q (q (w 0x1406a801b05ea 0x33944ca8120816f 0x2ee00482a7153e 0x2ec06c83210bb5) (w 0xbd406a8061016e 0x275428c4061800a 0x11040828ad3033e 0x13fc02f89570826)) (q (w 0x6c17a84db1a62 0x138c06a800500c2 0xd444e401b80c2 0xd600282f51526) (w 0x42030c12b05ad 0x18446482fd024a 0x14a427184df006a 0x6c00280d50112))))))))) (q (q (q (q (q (q (q (q (w 0x67c26d81d48023 0x4940278275042a 0xd617a8a991192 0x8540cf84db19c9) (w 0x2a4c44e804f054e 0x14a401a812b00c2 0x4400d800505ea 0xb1c360800a806b)) (q (w 0x20f40d683d7028e 0xd42d7882f023a 0xbd406a801b0022 0x6b40f24011800a) (w 0x4464480d50b5e 0x1aaa00dc00505ea 0xd62be86a7041a 0x12641d484110862))) (q (q (w 0x642b3846d0256 0x159c01a40618552 0x184207843108e6 0x316403488c90552) (w 0x1d14270822f18da 0xa1413780c101aa 0xf400282f50022 0x187a00dc0190036)) (q (w 0x13c01ac0570246 0x1d14137801b19ca 0xbd400882851646 0x32146724005800a) (w 0x6e51c88dc8023 0x2c324806188da 0x42400882d905e2 0x543eb84df09ba)))) (q (q (q (w 0x9cc06a80290046 0x1404e803d00d2 0x35445480d5112a 0x192420583c68023) (w 0xbc4133800b013e 0x2e9c00a8109153e 0x140c380570526 0x4414180d50882)) (q (w 0x10ac03485988113 0xb64659826713ba 0x1a8443d8ba70046 0x9cc207846d11ba) (w 0x61c02b808915f6 0x4406a82830882 0x1404e803d0052 0x70427c8804816f))) (q (q (w 0x12bc256826d0c1e 0x2c29381f912fa 0xaa40f68b571962 0x329c13a829f0012) (w 0x8c00a828f054e 0x137c0af851703b2 0x1aa4341817502e6 0x9cc207846d11ba)) (q (w 0x61c02b808915f6 0x4406a82830882 0x1404e803d0052 0x1a400d4089816e) (w 0x8c0e2864908da 0x27401e82730052 0x42426f87d68037 0x108c0348061020e))))) (q (q (q (q (w 0xcc00d81011492 0x8c00a82d905e2 0x22413980d50052 0xa0c002809d007a) (w 0xd5c084401b8022 0x108c004827502e6 0x44141801b09fe 0x1404e80d50112)) (q (w 0x2a7c5c08ce680c3 0xa0c00d84ff00c2 0x1406a809d0022 0x1e8450187f08023) (w 0xaa416187731132 0x158c15282d90066 0xf40e58a9f0236 0x121c2428b810212))) (q (q (w 0x138423084db09c6 0xa400a80230022 0x1a2002c0d5000a 0x1a8443d85990402) (w 0x11b458482a90afa 0x138c0db803d0ac6 0xd92008c0290046 0x6dc00a80290402)) (q (w 0xc1c008846509c6 0xa416c80050166 0xe742094011802a 0x142c15282c3073e) (w 0x18634784788037 0xa942868b750585 0x72c14b86c88113 0x52400d80610112)))) (q (q (q (w 0x142718495013e 0x10f436a401b89c2 0x151205bc0e10113 0x136c002806105f2) (w 0x11cc485807e8177 0x8c2b68069038e 0xc0c04240c38032 0xb6401e80c3087a)) (q (w 0x14059801b0022 0x2c241f5850c810b 0xa5c28640c3842e 0x307c05a85d10072) (w 0x20f406180330292 0x14059808519c6 0x16bc0d640c38176 0x356070809e818f))) (q (q (w 0xa5c28689f9016a 0xbe405d801b000a 0x156a06fc0c3018e 0x2d402e83af0812) (w 0x156a07fc0e1013e 0x140c07f80d5080e 0xf2406f82a50396 0x2ec00284fb0b4e)) (q (w 0x30c17c82f70066 0x3044b287a08177 0xf42b380c5013e 0xdf43b240d58032) (w 0x21943ce8445086a 0x3540508c590cd6 0x6401e8567018a 0x2ec2d180d588e6)))))) (q (q (q (q (q (w 0x1406180c7007a 0x6c008801905b2 0x2d8421440bb89b6 0x2144ea82f703ba) (w 0x142c152801b0022 0x176a042c43d0176 0x6b45c68589073a 0x2ec28582a5010a)) (q (w 0x1fc30d8750810b 0x104c37986b50142 0x8c1ce856d17f6 0x6b40638b8d0b12) (w 0x136c00c8005018a 0xf3c06a40c38552 0x30c01e89d5070a 0x2ec28582a5010a))) (q (q (w 0x6416c800509b6 0x2a008c01b0022 0x4200dc2f905ee 0x104a008c4e309c2) (w 0x2161c2831f073e 0x9643d081df02b9 0x143c5ba805d03e6 0x6c01180850a1a)) (q (w 0x18401e84db0532 0x42404d80fd028a 0x4414e84e109c6 0x110466b4085800a) (w 0x143205dc40f0826 0x21424c837916ea 0x18405d80fd0212 0x138404d8005028a)))) (q (q (q (w 0x216008829d09c6 0x174424780b3008d 0x18405d8085018e 0x138c084809b01fa) (w 0x4414e814509c2 0x126405d4011800a 0x2b14008805d1746 0x1432023c0110176)) (q (w 0x2ec02383ad073e 0x138404d82a6808f 0x44271804700c3 0x138408482a6808f) (w 0x442718047010b 0xf3c27084ee808f 0x5409a8b810066 0xd42059c1cf0396))) (q (q (w 0x1e1c3be83ef0df2 0x16a42ac822b0352 0x159c05dc3d9098e 0xe8c034804106aa) (w 0x104c2188441007a 0x64062840f0b22 0x33dc28585030166 0x1a5c0e781030066)) (q (w 0x174044829b0d92 0x26c02381cb01fa 0x138c26d800509c2 0xd5405d40c38022) (w 0x159c21884410082 0xe9401e80690822 0x1a5c061883d0752 0x17436480330112))))) (q (q (q (q (w 0x3f404d829b0206 0x640e781cb018a 0x33dc28584e10166 0x1400884e309b6) (w 0x2dc04f4033808e 0x1dcc11881aa816f 0x2ee05084950f42 0x140628077016e)) (q (w 0x11b415484db09c2 0xcc150812b00ba 0x72c41e803d0ace 0x138c02380b30032) (w 0x2ec06240778022 0xaa426d84e1000a 0x159c01982a108da 0x640e5883d007a))) (q (q (w 0x11c00884e30166 0xfbc2f4841a816f 0x8c102857c8177 0xddc03484310b5a) (w 0x27c04484110182 0xea42b38077016e 0x4ac41e805d007a 0x2cc00c81cb08da)) (q (w 0xaa427184e1008e 0x1de00880330542 0x5e00b821f11dd 0x31400b82e70769) (w 0x8c01e8567000a 0x304070814b0b5a 0x6400284310396 0x4427180470166)))) (q (q (q (w 0x5e21e803d00d2 0x5c04f849506fd 0x4427184e10066 0x8c42a385e6802f) (w 0x15b466087a10d6a 0x134417802308ce 0x31421e8441002e 0x136c28580b30032)) (q (w 0x1dc0198047000a 0x2a00bc01109c6 0x131c04383d9029e 0x142c05981cf105e) (w 0x103456983a30066 0xd542078c59016a 0x72c00b81b900ce 0x1403b84e1008e))) (q (q (w 0x275400884e309b6 0x140420681b915a6 0xcc1508077002e 0x138c02381cb09c2) (w 0xc740ce400b8022 0x1262019c333002f 0x72c02d84e3010a 0x11e00889cb058e)) (q (w 0x72c023806112ad 0x26a023c4e30022 0x174044896709c2 0x138c0058011008e) (w 0x1afc02c8032808f 0x3f44b34033887a 0x1427180470066 0x259a019c00b0022))))))) (q (q (q (q (q (q (w 0x312008c00b0022 0xcc023c0050102 0x40c347802309b6 0x2c271801109c2) (w 0x4629a801a8017 0x16aa019c0bd0fc9 0x16641985af0022 0x2c036849d13c2)) (q (w 0x31426d803280c3 0x184026800b000a 0x13b423789ae8067 0x23bc35a88ed0c4e) (w 0x31416880230ada 0x8ec2d7801900c6 0x14030803308da 0xce026800b00da))) (q (q (w 0x2c03684a30031 0x18402c805080c3 0x23c2d54059893a 0x462d784fb0022) (w 0x179a030c4db1981 0x136c3d082310d0e 0x18435a80190ada 0x14062804d00b2)) (q (w 0xcc00880230ada 0x46005806d0032 0xce08582e50839 0x276405785ed01a5) (w 0x9e420c82b700a6 0x941ba40598f36 0x2e0058011007a 0xb443f0806913a5)))) (q (q (q (w 0x1f4435380ad11da 0x21f42188d3d040e 0x641398005018a 0x15dc00587e700da) (w 0xb442ef40118f0a 0x1b413987d1015a 0xbc35080510016 0x2c3f38027191e)) (q (w 0x443cd82310f0a 0x2ea008c005018a 0x2c00c8273135e 0x27ac026879b0462) (w 0x1f842d7810d00da 0x314008803d098a 0x3ec075402f800a 0x217c09b836d02ca))) (q (q (w 0x76c15b89bb193a 0x1aec30d867f0b96 0x23ec11486b50d66 0xbc01182e70d22) (w 0x9c3cd823104f2 0x1f9c008803d009a 0x9cc00280c50dae 0x4603680190016)) (q (w 0x128c4ae81370ec9 0x171400c83e908de 0x31417385970d72 0x2c1398027000a) (w 0x1b4012803d009a 0x1a22017c0230022 0xf42d7804d000a 0x1860178011004a))))) (q (q (q (q (w 0x29fc31084e70489 0x9ac3b282310aae 0x6423783e90d0a 0x2c1398005018a) (w 0x9401e804d00da 0x15742c782770552 0xec24e8061012a 0xbc26285af021a)) (q (w 0x460088025007a 0x2ea017c49d014d 0x64139876b0196 0x314118800b013a) (w 0xbc3e98799000a 0x35c4fb855b0862 0xbe005809d0022 0xadc17782030055))) (q (q (w 0x217c09682e703b6 0x8c443a87f30ede 0x1861f785e68077 0x19fc30d80190076) (w 0x2af435d85cb0d66 0x1ad4313807f0462 0x9c04e827303c6 0x1bcc2d780230016)) (q (w 0x35c0178005018a 0x39c121402f8022 0x11cc030876f0992 0x98411885170032) (w 0x11cc135403b8c4e 0x6421a879d0eca 0x1a9c03486f30076 0x145c4da86ab0b8a)))) (q (q (q (w 0x14062803d0032 0xd0a01dc00b04e6 0x2940fe803302f6 0x1dbc38a82b91602) (w 0x171431380690c16 0x1ab42e5803b0d56 0x186c379823110ea 0x6428b89b50d4e)) (q (w 0x14062802f007a 0x8c4030800b04e6 0x6428b89b50d4e 0xbc01e800b04e6) (w 0x1d9201dc005018a 0x23b401d879d08ba 0x6428b89b50d4e 0x14062802f007a))) (q (q (w 0x134a01dc00b01b6 0x5c19b40618566 0x5e21e80890822 0x1e6400b80a10eb1) (w 0x145c4da86a70c36 0x31401480190366 0xbc01e80050de6 0xbe008803b1122)) (q (w 0xec01783530021 0x11cc3388060805f 0x36c0348019175a 0xf4218843d0a2e) (w 0xbc026887d1a1e 0x5a017c0110016 0x11743c3403b8996 0x19e5d686590ec6)))))) (q (q (q (q (q (w 0xbc06283d50a2e 0xa400c803d000a 0x7243f94077809a 0x31403480670a26) (w 0xec239800b000a 0xf4014801900ee 0xbc0028011009a 0x171c29986b28077)) (q (w 0x8c00582730946 0x13401d803d000a 0x137407083aa80cf 0x5426f88910996) (w 0xec2d880670032 0x5602680050022 0x14071802f0f05 0x460088015005e))) (q (q (w 0x1e0a00ac23108bd 0x133c3d0402f93ee 0x14011843d018a 0x128c370403b8022) (w 0x443d081fb0fae 0xf4026806d0032 0x443f24067804a 0x17a033c06700ef)) (q (w 0x35c21e84c30036 0x2afc050801700ce 0x9cc13c82b90076 0x31411882410a2e) (w 0x19c06b803d000a 0x19a005c00b01d2 0x2c00887a11166 0x2c008878a8017)))) (q (q (q (w 0x5e17d803c8017 0x6e008800b008d 0x144fb85af002d 0xa4008800b0fe2) (w 0x443eb801b00a2 0x1e8200bc077000b 0x2c00881a303f6 0x134002806d0032)) (q (w 0x1600b8025007a 0x7aa005c16d0645 0x24c2008c53d0082 0x1400380c50dba) (w 0x6436c865f0c56 0x81c01e40178a82 0x1f6456080510b5e 0x5c4908d0f004e))) (q (q (w 0x196447688970d6a 0x1c00c85750db2 0x343c3b54017800a 0x5c06280cb0ec6) (w 0x6c46085408037 0x350200bc0170182 0x21f43b1401b87de 0x136c00b8431086e)) (q (w 0x2742d8802e802f 0x5c26d802901d2 0x31450d80ec802f 0x1c13b82870506) (w 0x318a017c023000a 0x105469e81b10b62 0xb34017c017005e 0x11bc3e8403b8052))))) (q (q (q (q (w 0x21f43c1404189a6 0x11e20a80170886 0x105412480e50275 0x345c157404d821e) (w 0x6c2f386c50eea 0xdc06282a90472 0x1442d784db1142 0x15d4168810f009a)) (q (w 0x5c4f88005000e 0xec00c846f082a 0x22c32280c48037 0xfc2ae85af0046) (w 0xb44087801b13d2 0x105400280070076 0x1e1200dc017008e 0xa0c45085af0116))) (q (q (w 0x6c3b68d41018a 0x43c0028007008e 0x5c4f8803b05a2 0x44489401b882a) (w 0x1a9c313802f0f0a 0xf41e080251136 0x105400b803b0036 0x62008c005000e)) (q (w 0x16c406280290422 0x22a44fb82770506 0x1400387e10ede 0xf5401e80250022) (w 0x1494521876c802f 0x8c2d8855b1122 0xf40128005000e 0x1c62e81ee8037)))) (q (q (q (w 0xbe01e8025000a 0x3140028099000d 0xa400c803d0dba 0x16c200dc6dd0036) (w 0xa0c450889501ee 0xa45cc8018806f 0x16c43b68c5d166e 0x6c1438921112a)) (q (w 0x940028007006e 0x4400b87d3007a 0x6e00887d2802f 0xb8c51f83dd08d5) (w 0x172c17784d7072a 0x1ae435d86270b8a 0x9f40ad88ef0d6a 0xdc16689e2806f))) (q (q (w 0x22c3b780c507a2 0x16bc21880230036 0x1b6c143892110fa 0x5c00280070662) (w 0x6ec27b401b8022 0x6c3c3403789f2 0x35c1db40118022 0x1db200dc011002e)) (q (w 0x104030815b08de 0xd0425186b90b8a 0x2fc2d780c50046 0x216400280071242) (w 0x6400883d50036 0x1e0c00b84db013a 0x1162008c01107aa 0x4200bc45b08e2)))))))) (q (q (q (q (q (w 0x1714030401181ca 0xee00887d68037 0x343c023c0110f15 0x1a4269404d8076) (w 0x17143b6815b13e2 0x14003889b0d56 0xf044af805f804a 0xa0c4af4061807a)) (q (w 0x2404031821e80cf 0x1b635a88ed13e2 0x1de00c846f0fc9 0x28403b83ff0fc9) (w 0x6441828145183e 0x1b40608889113a 0x278411f86b500d6 0x34c456585af0046))) (q (q (w 0x18403382d113e2 0x44026817f0032 0x1ae2030c283000a 0x2164002823f0036) (w 0x5fc00c80230946 0x56c16f80408037 0x15d4237876d05c2 0x8c00d84a310b2)) (q (w 0x5fc00c8005000e 0x157c23b84428037 0xf401287d08083 0x13400d80410b5e) (w 0x6e03082830022 0xf40178025166d 0x1fc409c8c64805f 0x27c42d7802313c2)))) (q (q (q (w 0x11bc1f4895f1242 0x6413b8b370dba 0xec00d802f018a 0xee008804d02fe) (w 0x189c1ff882d13fd 0x5042cc86b500d6 0x16bc01185650946 0x1400380c50aea)) (q (w 0xbc55d83e908de 0x5fc00c803b0036 0x1dca00dc011009a 0x1f94008801b0872) (w 0xd6200dc011009a 0x257433780270a22 0x1a1c0d1801908de 0x343c4af817f0fca))) (q (q (w 0x140038283008e 0x6c40287730dc6 0x2b443f840278022 0x343c4af817f0d0e) (w 0x140038239050e 0x31463e827d0f16 0x140038773004e 0x6e00d82730022)) (q (w 0x62013c4370ed5 0x6c3eb403b8052 0x9c3e940118022 0x10dc16e81528037) (w 0x1d8c43a871d02f6 0x186c3908233034e 0x172c35585c50d4e 0x31cc003889b0d5a))))) (q (w 0x443be8011000a 0x1a841f7863f14a2 0x1a4239889b0f0e 0x1e0c4fb85af007a) (w 0x1c01480190aea 0x27800a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,337809006997422084),(2,2039995),(3,16711630906),(4,14362566807),(5,128654538793125),(6,38387896273764454123626518),(7,3357699267021869670425),(8,2039989),(9,981891931754954907),(10,51176981723552188949457153397281144836),(11,7018015808646178001128589038403588),(12,1785946),(13,14362935385),(15,1387141674337476613),(16,1459212463857246274),(17,17047691390),(18,16711131221),(19,1148554808540176552),(20,2089179),(21,264946674236686412472698241028),(22,127008022716567),(23,1135044009926492342),(24,136351925583923),(25,6287856499017471145894892724961311),(26,631420149095897933972839309467),(27,60150041535618542340615338285408157700),(28,1139539913106489500),(29,2089050),(30,16913473660),(31,1376393),(33,74956278805445373977673746),(34,1148557009911996585),(36,1842014031989407748),(37,1153060608600088757),(39,119857237680279),(40,2080894),(41,11437260579666835709971),(42,210015244607550),(44,3568541217128115398872953891295872770784870421),(46,13691617436),(47,1121513969187528796),(49,963886874731700310),(53,3449173),(55,959373385405841557),(56,1148549312122904774),(57,9150625514134081011862),(61,1441184320042999840),(62,963871487609323683),(63,963870387896049716),(65,7017978670445036409790575547867140),(68,1121514519011106964),(70,13020446739),(72,53337748059692798934392496456385101877),(73,8523395679381341298871),(77,106663500800149),(78,139104932937947),(81,1040453574143369399),(85,12987318527507672244276),(88,1769956439092584452),(93,36875705896007997665460246),(95,1121523315238166697),(98,16711598134),(100,25502392411),(104,23576045938027306682605586),(107,1139547609352544425),(108,968380584794800279),(110,113262516986039),(118,4685864840329158909974),(124,7139640939810838970873714414100484),(132,986394983572717723),(135,16710885463),(137,8043636202882311872663),(138,470971068452286386016636526280717447315474),(139,16643465271),(143,1441184320110108703),(148,1153061706232447158),(151,1441278337079492788),(152,65894058083342404176658583),(153,1878068120326168611),(158,77077839584549568301686958),(161,1823999633479925764),(166,15704514671),(168,9187518998433075110024),(171,1148544913539522743),(179,1144052860529074377),(191,136904634491092),(193,140201558532279),(197,6936801988191619364650387192823812),(199,1261055728110739476),(201,136903426113661),(203,1148518522038804630),(208,8117540287063193460898),(210,1805985234970443780),(214,1153060608600088763),(215,1121523315103948969),(217,77682892871240831584608457),(222,28413114464727051888992281),(225,112162871017627),(230,981888633555632283),(232,9335025395928023793826),(233,1523770),(235,8744716069821694279861),(238,140202699579566),(248,1441221703773913119),(254,1441184869865873447),(255,7859186777094421389474),(260,1720444884831944751),(261,14967029935),(263,572025877857476633),(265,414381199336071193),(269,1071983718196240553),(270,9187518998433008001207),(272,8744815140217403228317),(302,1396149973036736550),(308,1896062175924133892),(309,3468402264857372975129),(310,215509513912350),(347,1441185969377550365),(349,208915733127213),(351,210015244730399),(352,562999987039297561),(358,139104932913371),(359,229256563482677),(360,119861130461267),(362,1769950939722170372),(382,1148546563276267675),(384,8486340043504723419230),(405,136904634441911),(411,112163609419970),(413,1148544912935313583),(417,2988579729715075710980),(425,1144051208979914921),(429,60755865127082347388518564),(430,77380587561799738015039668),(432,9408879919619531792553),(435,106397278465679639865393177),(441,4686022485557503238166),(443,122609909481623),(449,225328059175747842285173432324),(451,1387141124380106772),(455,7527113854721228750996),(458,1585318751787130912),(459,9335043405377388781716),(461,572015982387306518),(464,1040449723704819863),(467,529894558580180398503828897878),(473,9371792768990950310058),(474,4685882870672667426838),(477,2878034376010418585604),(478,12215083159),(479,124826276897692723404488783),(481,126941269766614630185648198),(489,9408879919618994905257),(497,9335169511116166389855),(498,1040435979809530006),(502,1540300897388240918),(507,1711470121371525180),(546,117659824545844),(547,1139539363350618269),(558,1540281106178695193),(559,419241834279339531873953099711918366670852),(570,16644751455),(586,1058463023441027221),(601,77077802691065819533222057),(602,12617996333166656397331),(605,140754603065503),(606,7379508328000121380923),(607,1153061706702373022),(609,1148536116775346377),(613,127007888679061),(618,1720444883825311806),(670,9408961000906169966761),(673,539796869894437979275106091058),(690,139650460467263),(717,1720444884026638395),(738,3514721),(739,14094366414690984083550),(741,3547457),(751,227057339088946),(755,231455385600050),(767,3547417),(770,140201558532283),(772,12080062519),(780,3416373),(781,3449141),(787,3449143),(790,3383611),(791,3416379),(794,981901279079587892),(799,3383643),(805,3416411),(807,3468402264857574285337),(814,229256362344498),(821,4612235508163153403924),(829,3449189),(831,3416427),(833,3481963),(834,64684172600638144565125202),(847,16644751449),(849,139650057699387),(862,1071983718196175017),(864,1148521271623278765),(880,9335174015815238623358),(889,12215287865),(900,210015244501051),(906,1585318752055590937),(911,5192928284427465011902608148193460),(912,12080971833),(938,11363464597822077575204),(942,128657827389637),(1042,208915598884917),(1048,9408879922918737764521),(1053,210015244632123),(1054,139103053717676),(1064,140754468577483),(1071,1630370142700265514),(1073,14130485216627453763609),(1074,1121518367436087446),(1075,11363757331797856657444),(1079,968391031363518614),(1081,1040449725718405270),(1085,3383679),(1087,3416405),(1089,1866199586675567109017255218135060),(1099,3416445),(1108,136903493492920),(1116,1720444884026744894),(1120,1040432131384615062),(1123,1720444884831887422),(1130,136903694672041),(1136,2892117),(1138,11585118262331840045082),(1139,208915598884924),(1142,3449175),(1143,1720444884831944759),(1147,1720444882482847799),(1152,12618144953603694714902),(1164,128656686538949),(1167,1148548761762881719),(1172,1396148323769294870),(1178,1261054628464893974),(1183,1121523313090568342),(1184,1873567271357341758),(1185,1441196415140692000),(1193,1040453574143418569),(1198,1585318752055631897),(1201,102266796671027),(1209,37783433291900095253938208),(1210,140204713124056),(1227,11806479189566885912624),(1237,140202632265839),(1251,12618144953603694714950),(1253,1058450378654703789),(1260,1441185969645985817),(1264,139652608213087),(1272,14363033689),(1274,1878070869105270837),(1275,140754200207561),(1281,38387896170165717896175641),(1292,900766658879512629),(1299,139101912670389),(1304,8438017250200515007395096481423410),(1305,1040453574143320214),(1311,11806488197316097802265),(1312,11806479191216354689049),(1316,12080865429),(1320,12765570287405265018909),(1322,1441185969578876953),(1323,1441221703706779673),(1326,2892123),(1333,990910129817329860),(1334,2892097),(1342,1441185969646010415),(1349,990910129817362633),(1352,1148544913002586302),(1354,1878068120326152227),(1355,1896082518835634211),(1364,1531273906789720089),(1374,11437553313642615029798),(1380,1139515171880214698),(1381,140754199961769),(1382,572007186294095922),(1393,1711437685778645077),(1397,1139540462862295221),(1398,11476992165),(1405,98966986522773),(1407,210015244607575),(1412,103366643802266),(1426,3468402263757861330969),(1430,11806753976772442693684),(1441,572025879535648827),(1453,14020097521898660520021),(1454,1148544913472209071),(1476,14130777950603501297690),(1478,139101912670395),(1488,1121513418693992617),(1490,1121518367436087494),(1492,1148549312122437783),(1495,4686036005156035461182),(1496,1040449724174753958),(1501,8523364145386782736542),(1502,1040435979809628329),(1504,127008022913175),(1505,1040449725718405303),(1511,7896161328935352320062),(1515,9408879927317589729454),(1521,102815747006615),(1529,1441278337079476286),(1532,12617996332616766644249),(1548,777501304935034430072732221466),(1552,918837140468826260),(1555,1153060607593242805),(1569,16644735065),(1571,122608030015637),(1580,106663500767381),(1582,954863182198333499),(1588,126456320483391),(1590,106663500800151),(1593,102266662002749),(1600,113811936993429),(1609,139654621216831),(1611,1144045712696926382),(1616,8633923006041897058458),(1642,69826169618494),(1650,8633932013241286017178),(1674,77077655112609079869554862),(1676,846777347407716521),(1680,15704342561),(1690,14228349077),(1696,28413003779759010004525081),(1706,38387896170165717829066777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1400380110d45 0x5a013c0270083 0x31a46aa40178706 0x1c2b787f10ee6) (w 0x6bc3eb4047800a 0x280a013c0271742 0x2aa026c56f05c2 0x24fc0bf801908de)) (q (w 0x23b42e283ed0182 0x1c2435186b50d72 0x1e6c00280070046 0x44222879d004e) (w 0x16bc565877c80c3 0x1e6c012803d00c2 0x1d8a030c0270022 0x1124168810f164a))) (q (q (w 0x2a4155888280cf 0x1c8403382330ede 0x1c03080111596 0x27c422482d1000a) (w 0xb845664067804e 0x16bc01189e10d0a 0x184119801100ce 0x11241688005000e)) (q (w 0x17e013805f007a 0x134028853d0f09 0x1f84033c76d0556 0x184002800700be) (w 0x19c031405f804e 0x184013805f08de 0x13202fc005000e 0x18e3f0876d0556)))) (q (q (q (w 0x18c01282cd0079 0x17c00c80290046 0x1840138005000e 0x11bc25e87d280bf) (w 0x1c02080290032 0x110c46a8011000a 0x1f42020c05f004e 0x106013804100be)) (q (w 0x1e2c01280450079 0x9c02087e50082 0x9c0238022804f 0x1e0a013c04100c2) (w 0x9c0d7803f02a2 0xf406b878a807f 0x1c5f98639059e 0x31a400887a1000a))) (q (q (w 0x9c0028023007e 0xd3426f80d8807f 0xcac0ab8ba510ca 0x1e1201fc027007e) (w 0x9c01f87e5017e 0xfe410e8782807f 0x10601f8027017e 0x11600c802900a1)) (q (w 0x1c7a023c0410fad 0x9c00880050b5e 0x1040bf8025007a 0x2354351803f07f2) (w 0x1c0138047087e 0xc02013c011000a 0x8c0bf80190946 0xfe0028011004e))))) (q (q (q (q (w 0x59a020c3730c69 0x30424e8041013a 0x10b42148a310cba 0x10fc4b1834b09b6) (w 0x8c379856f0aca 0x440028007018a 0x1a8c1a9803f004e 0x8e0088005000e)) (q (w 0x88c208835b10dd 0x265c05081890182 0x5dc16d825d1252 0x9dc5968867048e) (w 0x258c06280071152 0x189c30d843f004e 0xfdc35685cb0d4e 0xf463980290032))) (q (q (w 0x8c2c986e10022 0xcc02c403f800a 0x31743cd8279048e 0x186c31385cb007e) (w 0x11cc1fb86a70d5a 0x1b8401e802518e6 0x440138963018a 0x642ba8593082a)) (q (w 0x1400380230052 0x64c4ba803c804b 0xce0128023087e 0xcc3c581b313ed) (w 0x117a011c0250046 0x239419b80f5062a 0x186c31680890822 0x1a9c350801d0142)))) (q (q (q (w 0x6423983f70cd6 0x290415b80510052 0x15a416786391462 0x444b180d7007a) (w 0xb6c21e83f90046 0x9e400280070556 0x8c3c18027018a 0x440118798803b)) (q (w 0x16bc1ae401d803a 0xa400e8011000a 0x9c01484db005e 0x24441d4025803a) (w 0x159450c87d0805f 0x9c011801d004a 0x8c3cc8005000e 0x7601187d70022))) (q (q (w 0x8e013801100fe 0x8c02880290a85 0x1400382db12c6 0x743ce8027018a) (w 0x4430440238022 0x112012c027018a 0x1400385750ade 0x8e01280228067)) (q (w 0x33406789f10315 0x7f435a88ed01da 0x1aec2e582790556 0xfc44fa402591ee) (w 0xadc01283f908be 0x23dc35986bb0b96 0x2af400f801d009a 0x444b1824700a6)))))) (q (q (q (q (q (w 0x1d540bc82db0c4e 0x1400382ab0c36 0x8c01380c504f2 0x1401983a6803f) (w 0x7400f80270022 0x2764431802e804b 0x9425184ad0ede 0xb6c00e8033003e)) (q (w 0x9e400280070556 0x7e0118027018a 0x1ad452b88c70edd 0x74019801f0c76) (w 0x8c002800705b6 0x1dba00fc027018a 0x18ec0974025803a 0xbe0028011004e))) (q (q (w 0x5c1dd833f0785 0xac0df834308e2 0x136c69086c50106 0xfbc25d8527005e) (w 0x4a401284bf021e 0x8941fb803d0b5e 0xadc03d830b044e 0x1a9c1488a55023e)) (q (w 0xcc318863b0cca 0x9e415582db12c6 0xa400c80c50046 0x1c013801f00a2) (w 0x5e008801d000a 0x444b180330bcd 0x5c014801907de 0x7c0288005004e)))) (q (q (q (w 0x16bc4fb87d2802f 0x276431c82cf007a 0x31416d876f179e 0x7c02880230556) (w 0x740028007004e 0xa2a002c0170022 0xc840b7818101b2 0x14208825504b2)) (q (w 0x460028812800f 0xa4008856300a1 0x642b38812802f 0xa9a00bc005002e) (w 0x765f1829f039a 0x33940ea8057009d 0x8e002878e803f 0xbf427280350025))) (q (q (w 0x8c0ca818d19ca 0x9617a802904ea 0x7e672801f0225 0x72013c0050b69) (w 0xbd4012801f02ea 0x82c48f401d8052 0x1e417a81310432 0x201a00fc01d0052)) (q (w 0x4c410a801f1762 0x74014807905ea 0x48c009401f800a 0x66c14f82a709ca) (w 0x7c13a8197042a 0xbd4014801d00ea 0x7600288068027 0x1ee200fc0050519))))) (q (q (q (q (w 0x1a7a012c005022e 0x146214029800a 0x23bc10480d08057 0xefc1ff841b096a) (w 0x55403588ed10f6 0x25cc35386a102b6 0xbe1f3847b0afa 0x1e92019c0050eed)) (q (w 0x143f44035800a 0xfe00287f4807b 0x1ee2020c0050fb5 0x144064045800a) (w 0x13600285b2808f 0xa2a027c0050dd5 0x1460c4053800a 0x1660028c9280af))) (q (q (w 0x1ca021c0050085 0x14018405f800a 0x18600283e28063 0x2a2a002c00508e9) (w 0x16c1c74063891e 0x362b6800c80cf 0x209201bc571006d 0x62034c577002e)) (q (w 0xdec00c406d8972 0x1d6243801880e7 0x6203bc4890031 0x42400c4079890a) (w 0x1fe232801880f7 0x62040c4630031 0x16c1cb401988d2 0x16b45ae813c80b7)))) (q (q (q (w 0x2572042c1571522 0x1444023408791c2 0x60c0ab80a28113 0x2c4079826c8117) (w 0x1fa047c291052a 0x1352048cce50416 0x6403080ef1712 0x320403f406180ea)) (q (w 0x6204ac75d1232 0x17a04cc081188e 0x1426f84dd01b2 0x30449a409d893a) (w 0x17e1fc803300be 0x34d41528b090015 0x202005c25304aa 0x4c022409f86d6))) (q (q (w 0xff2009c23103a6 0x22c0424087810e 0x115452e84d2810b 0x28e23680808117) (w 0x29627184e103fd 0x20403f88510385 0x2062c5858f03ea 0x29e24181a50cd1)) (q (w 0x164c24e804d0101 0x49c2c8408180ea 0x2a602e883d081e 0x2f5c055c53b0965) (w 0x148c05440ad92a6 0x2be0cc807c8153 0x2bb4058c8c10039 0xa8456482530012))))))) (q (q (q (q (q (q (w 0xb6417081d3058a 0x3462004c415076a 0x63403e40b38596 0x104c19a8a2680fb) (w 0xf4c00e40b584aa 0x2640268c26816f 0xa4037800900e6 0x174031803f00fa)) (q (w 0x2cc41e80b50172 0x9402080b700a2 0x2c2004c02304ee 0x9401180090182) (w 0x1be026858e8013 0x182003c4cb000d 0x7c40e98159006e 0x13c15482c5061a))) (q (q (w 0x250c38a406185ce 0x1d4251803302b6 0x134030858f08da 0xdac04485930012) (w 0x172c35c85c519aa 0x154359867f0d76 0x534023804505ce 0x68426f801c80ab)) (q (w 0x104a030c0410876 0x28402d805d066a 0x197c2ff8041031e 0xcc030803f08ba) (w 0x144223803b008a 0x2f5c68a405b80aa 0x130c360860503ba 0x10ec003887280c3)))) (q (q (q (w 0x84c01f8041003a 0x14401d80450066 0x20f4165846d00aa 0x5f4110400780b6) (w 0x75c05c80531842 0xb1457580390a36 0xfbc0028d4080ab 0x16e019803f0052)) (q (w 0x16c21d84e30341 0x11402a81d30082 0x1c025804d0076 0x138424a825880ab) (w 0x2940c0805280b7 0x15441e858900b6 0x202003c0070096 0x18dc43d859b0946))) (q (q (w 0x74c154814d147e 0x10405b806e80ab 0x10202dc023000e 0x1540288007016e) (w 0x24019805b058a 0x346401140098046 0x2441e82cb00ab 0xa040114009800e)) (q (w 0xe601c80b904aa 0x2401c80551079 0x12542094007800e 0x1624020833509c2) (w 0x240258007144e 0x26404a840c800f 0x643ae807e8013 0x26004840e8033))))) (q (q (q (q (w 0x104a01cc0b70045 0x292400c404b8032 0x134c1ca80a68033 0x13602681ac80ab) (w 0x10ba02dc37105a9 0xbc417980d91776 0x1ce26f809309ba 0x1ba03ec27f0065)) (q (w 0x2bec048406f80ea 0xb2419a84131492 0x1d4003806f171a 0xad402a406f809a) (w 0x29ac00c840e80ab 0x2a5402d81148033 0x7c137405b8c96 0x240419e80c10436))) (q (q (w 0x16c32c8029138e 0x137c037808d07de 0x74298826d09ba 0xafc16c80590a4e) (w 0xa3c10485990b2a 0xfc0038035009e 0x7e023856b000a 0xb644ec82b700a9)) (q (w 0xa413f815b00de 0x13c1fc85770066 0x17140028007006a 0x15635d85cb0d72) (w 0x13c4e3800319a9 0x2a5c4768029008e 0x15ac01f805507de 0x1ad40038035008e)))) (q (q (q (w 0xfbc2f38237003e 0x11c2b5803f00aa 0x1c01a801f0d6a 0x45429884f680b7) (w 0xdbc021406f8ad6 0xba4175806f06e2 0x2a5c2f3823700b6 0x192c33f805507de)) (q (w 0x15ac00f86b50d66 0xa3c0208089008e 0x1401f8007006a 0x1d400c401f809a) (w 0x7200cc43b000e 0x21cc00e40439786 0xd402283730182 0x10c25180470ad6))) (q (q (w 0x10400f80070032 0xca00cc051009a 0xb842b7803f1406 0xd400c81d30556) (w 0x138c04d401f800e 0x10ec207800900fe 0x2603a8a6b0666 0x1ad430d83870065)) (q (w 0x284004849d0b32 0xb842b78075081e 0x1c01a801903a6 0x26020801f0876) (w 0x1aec2e58a570065 0xb8400484a30b32 0x1c01a81d30ade 0x8a004c0510032)))))) (q (q (q (q (q (w 0xbd46728c6d07ca 0x11400cc4df09ba 0x32c019401f8462 0xfc00280450176) (w 0x7c00c803b0ae2 0xd419d84db008e 0xa4004801d000e 0x10ec03080a88033)) (q (w 0x74200fc063171a 0x2e3430284e31396 0x18c21d84c3003e 0x6600480190082) (w 0xf7c52a8a6d0e29 0x11442268383002a 0x3d416d82ab07ea 0x13c1fc865d01e2))) (q (q (w 0x11416d80570c32 0xaac01d85750466 0x2401a801903a6 0x5e40bd862f000e) (w 0x8cc1558619048a 0x1c01a801903a6 0x1942958036802b 0xddc4d58036803f)) (q (w 0x20c401983e5001e 0x224023804106c2 0xfbc0028a51009e 0x136c007c03b007e) (w 0x19fc0118015010a 0xd400c81d30c96 0xca00ac0070012 0xaac02282db13b2)))) (q (q (q (w 0x640e980150c72 0x3e201bc007006a 0x13c019802902b6 0x5ec1238005023e) (w 0xa611982ab048a 0xa2021c2dd14f9 0x74c1558043010a 0x1a0c00780228053)) (q (w 0x187430b863f09b6 0x19c401b80850052 0x640e980150c72 0x1f40038009006a) (w 0x1e00e8007006a 0xf92004c0591171 0x1cc06c8c9705e2 0x137c0ca84dd09e6))) (q (q (w 0x2402080230696 0x11c57f803f029a 0x2742cd400f80a2 0x534004800f03a6) (w 0x3e003804700a2 0x197404b81690005 0x141f3839b082e 0xf402789f1007e)) (q (w 0x28c26c40038ad6 0xd9c2a6849d0946 0x56c01280590622 0xe8446040158066) (w 0xac1348035002a 0x8c00184df0066 0x172c27b84f906d6 0x1aec476867f0b8a))))) (q (q (q (q (w 0x3c35a86b30d72 0x224003803d009e 0x144023856b029a 0x2aa40194003803a) (w 0x5626d801c801f 0x2fe401940038006 0x96003802a8033 0x114002826b0065)) (q (w 0x1c01e846f07d2 0xa601f80030076 0xc01183d30081 0x3282014c01d0052) (w 0xae1de8c5900ce 0xac21780ab03b9 0xae1a584df09ba 0xb1401580530015))) (q (q (w 0xbfa005c003000e 0xb45d485ad0d7a 0xae1a5849d1466 0x19fc041801f011d) (w 0x19c41b7862f0c96 0x6f44ae808b065e 0xcc0ad802b010e 0x15c423783e9009e)) (q (w 0xb6c018803b0082 0x2c011804503a6 0x1c01e80290082 0x136c02380890006) (w 0x21400e400b803a 0x9401480030016 0xec43f800e8017 0xfc0028018803f)))) (q (q (q (w 0x12744ae4019808a 0x11bc00c803300be 0xca00cc03b007a 0x21401f80050c9e) (w 0x17e432c86710032 0xec01e846f003e 0xc003800b006a 0x1e00b8003803a)) (q (w 0xfa005c2330025 0x1440088005005e 0x42009c003000e 0x2c2ef40178006) (w 0x27c4009400b800e 0x14410780328027 0xc01e8011006a 0x64007803a8033))) (q (q (w 0x15e4353806b006a 0x4428b803d08f6 0x13da007c003000e 0x1c27c4011800e) (w 0x7e00385788033 0x9a012c00710bd 0x1c2ca40038006 0xa600388e6804f)) (q (w 0x4ca015c0070b8d 0x2f0c0154007800e 0xae4a984db093a 0x1401384db0299) (w 0x14400780410056 0x1a4350887b003a 0x2a002c035002e 0x2b401f83ef09b6)))))))) (q (q (q (q (w 0x1a840118041003a 0xd400b800f0192 0xf2002c0050076 0x11b404f400b8026) (w 0x225c33f801f0022 0x4601c8004801f 0x12009c2810009 0x2304002401f977a)) (q (w 0xae0338004804f 0x12016c4cb0009 0x1ec02540058342 0xbe26f802d09ba) (w 0x1a0c14f81b50031 0x2b8c5d786a905b2 0xaa400b803d08f6 0x172005c0510016))) (q (q (w 0x1e403b807b0056 0x137c017802d09ba 0xb0400b401989b6 0xb628b80168057) (w 0xbe00e80dd003d 0x11a015c02b0065 0x5345a14031802a 0x540e9803380a2)) (q (w 0x250201ac02d002e 0xbc16c806d001e 0x1440a68023003e 0x740188017006a) (w 0x2a007c015005a 0x3c028814d0032 0xb4018801d006a 0x2f04013400b802a)))) (q (q (q (w 0x11b4002400f803a 0x345d784310036 0x53400780af007e 0x9c060801300a2) (w 0x2c011801f05b2 0x5400e802d002e 0x21ec251859c800b 0x1401e8b5b0d42)) (q (w 0x2c011801f05b2 0x5c00e8051029a 0xca002c015005a 0x2e00a8017005a) (w 0x58c27483fb0041 0x7e40e08001000e 0x1241d986130c82 0xaa415e81b50286))) (q (q (w 0x19fc15d8029004a 0x1acc1c8867b112e 0x245d78cd50d6a 0x53400581d300b2) (w 0xb4002804500a2 0x5400b804f0062 0xfa002c03b0003 0x169a003c0450056)) (q (w 0x401184b30006 0x741a58071003a 0x1a001c0410002 0x1400080030022) (w 0x82 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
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
  have u51 := (R u56 (R u52 (R u50 Z2648 50) 52) 56)
  have u60 := (R u56 (R u52 (R u50 Z2658 50) 52) 56)
  have u36 := (R u56 (R u52 (R u50 Z2659 50) 52) 56)
  have u20 := (R u56 (R u52 (R u50 Z2660 50) 52) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2476082 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4138,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1120 7),(R Z2141 u58 58),Z3441⟩,⟨(R u7 (R u6 Z318 6) 7),Z1403,(R u48 Z2345 48),Z3805⟩,⟨Z616,(R Z1582 u96 96),Z2730,Z3948⟩,⟨Z882,Z1892,(R Z3183 u58 58),(R Z4034 u20 20)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1158,Z2201,Z3570⟩,⟨Z421,(R (R Z1477 u89 89) u125 125),(R u48 Z2384 48),Z3873⟩,⟨(R u70 Z664 70),(R u113 (R u65 Z1676 65) 113),(R (R Z2801 u114 114) u120 120),Z3970⟩,⟨Z950,(R u70 Z1941 70),Z3246,(R Z4057 u51 51)⟩⟩,⟨⟨(R Z189 u76 76),Z1269,Z2263,Z3641⟩,⟨Z474,Z1512,Z2424,Z3901⟩,⟨Z709,(R (R Z1769 u36 36) u51 51),(R Z2855 u120 120),(R Z3992 u36 36)⟩,⟨(R Z1025 u5 5),(R u7 Z1978 7),Z3323,Z4079⟩⟩,⟨⟨(R u7 Z286 7),(R Z1346 u59 59),Z2317,Z3733⟩,⟨(R Z525 u76 76),(R u32 Z1538 32),(R u121 (R u113 Z2531 113) 121),Z3922⟩,⟨(R u1 Z795 1),Z1847,(R (R (R Z3102 u116 116) u122 122) u123 123),Z4014⟩,⟨(R u6 Z1074 6),(R (R Z2061 u112 112) u120 120),Z3382,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4156 u51 51),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1130 7),Z2158,Z3462⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1422 u76 76) u96 96),Z2362,Z3823⟩,⟨Z625,(R u32 Z1590 32),Z2742,Z3952⟩,⟨Z898,(R Z1904 u69 69),Z3200,(R Z4039 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1190,(R (R Z2217 u105 105) u123 123),Z3578⟩,⟨Z437,Z1481,(R u48 Z2388 48),Z3877⟩,⟨(R u70 Z677 70),Z1693,(R u56 Z2808 56),Z3977⟩,⟨Z998,(R u70 Z1949 70),(R (R Z3259 u123 123) u125 125),Z4062⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1293 u58 58),Z2276,Z3666⟩,⟨Z481,Z1517,(R Z2430 u112 112),(R Z3906 u20 20)⟩,⟨(R u71 Z729 71),Z1778,(R u56 (R u52 Z2866 52) 56),Z3996⟩,⟨Z1035,(R u71 Z1993 71),Z3337,Z4085⟩⟩,⟨⟨(R u71 Z301 71),Z1356,(R (R Z2327 u105 105) u125 125),Z3746⟩,⟨Z550,(R u32 Z1543 32),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3930⟩,⟨(R u1 Z809 1),(R Z1851 u116 116),(R u57 Z3112 57),(R Z4018 u76 76)⟩,⟨(R u70 Z1093 70),(R u57 Z2070 57),Z3388,(R Z4120 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1144 71),(R (R Z2167 u105 105) u122 122),Z3522⟩,⟨(R u1 Z373 1),Z1450,Z2374,Z3835⟩,⟨(R u6 Z635 6),(R (R u32 Z1612 32) u64 64),(R u56 (R u50 Z2754 50) 56),Z3958⟩,⟨Z929,(R u6 Z1914 6),(R (R Z3209 u122 122) u125 125),(R Z4046 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1220 57),Z2223,Z3593⟩,⟨Z446,(R u32 Z1485 32),Z2394,Z3881⟩,⟨(R u7 Z691 7),(R Z1715 u36 36),Z2820,(R Z3982 u20 20)⟩,⟨(R Z1002 u116 116),Z1958,(R (R (R Z3314 u96 96) u112 112) u120 120),Z4067⟩⟩,⟨⟨(R u70 Z274 70),Z1312,Z2289,Z3710⟩,⟨Z495,(R Z1529 u96 96),(R (R u48 Z2456 48) u64 64),Z3911⟩,⟨(R u32 Z745 32),Z1794,(R u57 Z2924 57),(R Z4004 u51 51)⟩,⟨Z1048,(R u71 Z2000 71),Z3352,(R Z4102 u36 36)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1372 u89 89) u123 123),(R u48 Z2331 48),Z3759⟩,⟨Z590,Z1571,Z2639,Z3937⟩,⟨(R u65 Z830 65),Z1869,(R u57 Z3122 57),(R Z4023 u76 76)⟩,⟨(R u70 Z1100 70),(R u57 Z2078 57),Z3420,(R Z4126 u51 51)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1152 71),Z2192,Z3564⟩,⟨(R u65 Z396 65),Z1457,(R Z2379 u112 112),Z3854⟩,⟨(R u6 Z648 6),(R u1 Z1647 1),(R u50 Z2771 50),Z3962⟩,⟨Z939,(R u6 Z1925 6),(R (R Z3234 u59 59) u64 64),(R Z4051 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1229 57),(R u48 Z2236 48),Z3615⟩,⟨Z466,(R u32 Z1494 32),Z2419,Z3885⟩,⟨(R u7 Z700 7),(R Z1743 u114 114),Z2849,Z3986⟩,⟨Z1011,(R u7 Z1973 7),Z3318,(R Z4074 u60 60)⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1320 u89 89) u122 122),Z2300,Z3718⟩,⟨Z516,Z1534,(R (R u48 Z2461 48) u64 64),Z3918⟩,⟨(R u48 (R u32 Z755 32) 48),Z1827,Z3097,(R Z4010 u60 60)⟩,⟨Z1057,Z2005,Z3375,(R Z4108 u36 36)⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1376 32),(R u48 Z2340 48),Z3764⟩,⟨(R Z602 u5 5),Z1576,(R Z2722 u49 49),(R Z3944 u76 76)⟩,⟨(R u50 Z854 50),Z1881,(R (R Z3179 u58 58) u64 64),(R Z4030 u76 76)⟩,⟨Z1110,Z2117,Z3433,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1122 7),(R Z2143 u58 58),Z3443⟩,⟨(R u7 (R u6 Z319 6) 7),Z1405,Z2354,Z3806⟩,⟨Z618,(R Z1583 u96 96),(R u113 Z2733 113),Z3949⟩,⟨(R Z894 u114 114),Z1895,(R (R Z3184 u58 58) u64 64),(R (R Z4036 u20 20) u36 36)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1163,Z2203,Z3572⟩,⟨Z431,(R Z1478 u125 125),(R u48 Z2385 48),Z3874⟩,⟨(R u70 Z667 70),(R u65 Z1679 65),(R (R Z2802 u114 114) u120 120),(R Z3973 u60 60)⟩,⟨Z985,(R u70 Z1944 70),Z3247,Z4058⟩⟩,⟨⟨(R u6 Z255 6),Z1277,(R (R Z2271 u76 76) u112 112),Z3645⟩,⟨Z477,Z1513,Z2425,Z3902⟩,⟨(R u71 Z723 71),Z1774,(R Z2856 u120 120),Z3993⟩,⟨(R Z1027 u5 5),Z1979,Z3327,Z4080⟩⟩,⟨⟨(R u7 Z287 7),(R Z1347 u59 59),(R (R Z2323 u105 105) u125 125),Z3735⟩,⟨Z528,(R u32 Z1539 32),(R u121 (R u113 Z2532 113) 121),(R Z3927 u51 51)⟩,⟨(R u1 Z798 1),(R Z1848 u116 116),(R u57 Z3106 57),(R (R Z4015 u20 20) u76 76)⟩,⟨(R u70 Z1086 70),(R (R Z2062 u112 112) u120 120),Z3384,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4157 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1132,Z2161,Z3500⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R Z1426 u76 76) u96 96),Z2363,Z3829⟩,⟨(R Z627 u69 69),(R (R u32 Z1609 32) u64 64),(R u113 Z2745 113),(R Z3955 u36 36)⟩,⟨(R (R Z921 u20 20) u51 51),Z1905,(R (R Z3205 u122 122) u125 125),(R (R Z4042 u20 20) u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1213 u96 96) u120 120),(R (R Z2219 u105 105) u123 123),Z3579⟩,⟨Z440,(R u32 Z1482 32),(R u48 Z2389 48),Z3878⟩,⟨(R u70 Z679 70),Z1698,(R u56 Z2810 56),(R Z3979 u76 76)⟩,⟨(R Z999 u116 116),(R u70 Z1950 70),(R (R Z3260 u123 123) u125 125),Z4063⟩⟩,⟨⟨(R u70 Z271 70),(R Z1294 u58 58),Z2278,Z3683⟩,⟨Z484,Z1525,(R Z2431 u112 112),Z3908⟩,⟨(R u71 Z730 71),Z1780,(R u56 Z2869 56),Z3997⟩,⟨Z1039,(R u71 Z1994 71),Z3339,(R Z4087 u60 60)⟩⟩,⟨⟨(R u71 Z302 71),Z1365,(R (R Z2328 u105 105) u125 125),Z3749⟩,⟨Z552,(R u32 Z1544 32),(R u113 Z2632 113),(R Z3933 u60 60)⟩,⟨(R u65 Z821 65),Z1852,(R u57 Z3116 57),(R (R Z4020 u36 36) u76 76)⟩,⟨(R u70 Z1095 70),(R u57 Z2072 57),Z3412,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4165 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1146 71),(R (R Z2168 u105 105) u122 122),Z3524⟩,⟨(R u1 Z376 1),Z1451,(R Z2376 u112 112),Z3837⟩,⟨(R u6 Z638 6),(R (R u32 Z1613 32) u64 64),(R u56 Z2755 56),Z3959⟩,⟨Z931,(R u6 Z1918 6),Z3211,(R Z4047 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1223 57),(R u48 Z2224 48),Z3596⟩,⟨Z453,Z1488,Z2395,Z3882⟩,⟨(R u7 Z694 7),Z1721,Z2843,Z3983⟩,⟨(R Z1003 u116 116),(R u7 Z1962 7),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4068⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z1317 u89 89) u122 122),Z2291,Z3713⟩,⟨Z496,(R Z1530 u96 96),(R (R u48 Z2458 48) u64 64),Z3912⟩,⟨(R u48 Z746 48),Z1795,(R u57 Z2925 57),Z4005⟩,⟨(R Z1051 u69 69),(R u71 Z2002 71),Z3353,(R Z4103 u36 36)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1373 u123 123),(R u48 Z2332 48),Z3760⟩,⟨Z596,Z1572,(R (R Z2645 u116 116) u123 123),Z3938⟩,⟨(R u113 (R u65 Z834 65) 113),(R Z1874 u5 5),(R u57 Z3123 57),(R (R Z4026 u51 51) u76 76)⟩,⟨(R u70 Z1102 70),(R u57 Z2080 57),Z3424,Z4127⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1153 71),(R Z2193 u59 59),Z3566⟩,⟨(R u65 Z399 65),Z1462,(R Z2381 u112 112),Z3861⟩,⟨(R u6 Z650 6),(R u1 Z1653 1),Z2787,(R Z3967 u51 51)⟩,⟨Z942,(R u70 Z1935 70),(R Z3235 u64 64),Z4052⟩⟩,⟨⟨Z141,(R u57 Z1231 57),Z2251,Z3616⟩,⟨(R Z468 u76 76),(R u32 Z1496 32),Z2420,Z3886⟩,⟨(R u7 Z701 7),(R Z1744 u114 114),Z2850,Z3987⟩,⟨Z1013,(R u7 Z1974 7),Z3319,Z4075⟩⟩,⟨⟨(R u70 Z279 70),Z1322,Z2302,Z3719⟩,⟨Z519,(R u32 Z1535 32),(R u121 (R u113 Z2525 113) 121),Z3919⟩,⟨(R u48 (R u32 Z758 32) 48),Z1829,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4011⟩,⟨(R u6 Z1069 6),Z2011,Z3376,(R (R Z4110 u36 36) u60 60)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1378,(R u48 Z2341 48),Z3778⟩,⟨Z610,Z1578,(R Z2723 u49 49),(R Z3945 u20 20)⟩,⟨(R u50 Z863 50),Z1883,(R (R Z3180 u58 58) u64 64),(R Z4031 u76 76)⟩,⟨(R u7 Z1113 7),Z2122,Z3434,(R Z4134 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4153 u51 51),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1126 7),Z2154,Z3445⟩,⟨(R u71 (R u70 Z342 70) 71),Z1410,Z2360,Z3808⟩,⟨Z619,(R Z1584 u96 96),Z2736,Z3950⟩,⟨(R Z895 u114 114),(R Z1900 u69 69),Z3198,(R Z4037 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u56 (R u32 Z1172 32) 56),Z2205,Z3574⟩,⟨Z433,(R (R Z1479 u89 89) u125 125),(R u48 Z2386 48),Z3875⟩,⟨(R u70 Z668 70),(R u113 (R u65 Z1682 65) 113),(R (R Z2805 u114 114) u120 120),(R Z3974 u60 60)⟩,⟨Z991,(R u70 Z1946 70),Z3257,(R Z4060 u60 60)⟩⟩,⟨⟨(R u6 Z256 6),(R Z1291 u58 58),(R (R Z2272 u76 76) u112 112),Z3651⟩,⟨Z478,Z1514,Z2427,(R Z3903 u76 76)⟩,⟨(R u71 Z726 71),Z1775,(R Z2857 u120 120),Z3994⟩,⟨Z1032,(R u71 Z1988 71),Z3331,Z4081⟩⟩,⟨⟨(R u7 Z295 7),Z1353,(R (R Z2325 u105 105) u125 125),Z3737⟩,⟨Z530,(R u32 Z1540 32),(R (R u113 Z2537 113) u114 114),(R Z3928 u51 51)⟩,⟨(R u1 Z804 1),(R Z1849 u116 116),(R u57 Z3110 57),(R Z4016 u76 76)⟩,⟨(R u70 Z1089 70),(R (R Z2063 u112 112) u120 120),Z3385,(R Z4117 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4159 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1139 71),(R (R Z2164 u105 105) u122 122),Z3505⟩,⟨Z368,(R (R Z1427 u76 76) u96 96),Z2365,Z3830⟩,⟨(R Z628 u69 69),(R (R u32 Z1610 32) u64 64),(R Z2750 u125 125),(R Z3956 u36 36)⟩,⟨Z926,(R u6 Z1909 6),(R (R Z3206 u122 122) u125 125),(R Z4043 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1214 u96 96) u120 120),(R (R Z2220 u105 105) u123 123),Z3589⟩,⟨Z442,(R u32 Z1483 32),(R u48 Z2390 48),Z3879⟩,⟨Z686,(R u50 Z1701 50),(R u56 Z2814 56),(R Z3980 u76 76)⟩,⟨(R Z1000 u116 116),(R u70 Z1951 70),(R (R Z3263 u123 123) u125 125),(R Z4065 u36 36)⟩⟩,⟨⟨(R u70 Z272 70),(R Z1295 u58 58),Z2283,Z3707⟩,⟨Z490,Z1526,(R Z2432 u112 112),Z3909⟩,⟨(R u71 Z732 71),Z1786,(R u56 (R u52 Z2878 52) 56),Z3998⟩,⟨Z1041,(R u71 Z1997 71),Z3341,Z4088⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1370 u89 89) u123 123),Z2329,Z3756⟩,⟨Z553,Z1547,(R u113 Z2633 113),(R Z3934 u60 60)⟩,⟨(R u65 Z824 65),Z1860,(R u57 Z3117 57),(R Z4021 u76 76)⟩,⟨(R u70 Z1097 70),(R u57 Z2074 57),Z3413,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4166 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1148 71),Z2170,Z3540⟩,⟨(R u1 Z379 1),Z1454,(R Z2377 u112 112),Z3840⟩,⟨(R u6 Z642 6),Z1640,(R u50 Z2758 50),Z3960⟩,⟨Z933,(R u6 Z1920 6),(R (R Z3232 u59 59) u64 64),Z4048⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1225 57),Z2227,Z3613⟩,⟨Z454,(R u32 Z1492 32),Z2399,Z3883⟩,⟨(R u7 Z695 7),Z1730,Z2846,Z3984⟩,⟨Z1004,(R u7 Z1965 7),(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z4071 u51 51)⟩⟩,⟨⟨(R u70 Z276 70),(R (R Z1318 u89 89) u122 122),Z2297,Z3715⟩,⟨Z512,(R Z1531 u96 96),(R (R u48 Z2459 48) u64 64),(R Z3916 u36 36)⟩,⟨(R u48 (R u32 Z749 32) 48),Z1796,(R u57 Z2928 57),Z4006⟩,⟨(R Z1053 u69 69),(R u71 Z2003 71),Z3372,(R Z4104 u36 36)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1374 u89 89) u123 123),(R u48 Z2333 48),Z3762⟩,⟨Z599,Z1573,Z2700,Z3942⟩,⟨(R u113 (R u65 Z837 65) 113),(R Z1875 u5 5),(R u57 Z3124 57),(R Z4027 u76 76)⟩,⟨(R u70 Z1103 70),(R u57 Z2081 57),Z3427,(R Z4129 u60 60)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1155 71),(R Z2194 u59 59),Z3568⟩,⟨(R u65 Z405 65),Z1468,Z2382,Z3866⟩,⟨(R u6 Z651 6),(R u65 Z1670 65),Z2788,(R Z3968 u51 51)⟩,⟨Z945,(R u70 Z1938 70),(R (R Z3236 u59 59) u64 64),Z4053⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u57 Z1232 57),Z2252,Z3619⟩,⟨(R Z469 u76 76),(R u32 Z1497 32),Z2421,Z3897⟩,⟨(R u7 Z704 7),Z1746,(R Z2853 u120 120),Z3988⟩,⟨Z1019,(R u7 Z1976 7),Z3320,Z4076⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1344 u59 59),Z2306,Z3722⟩,⟨(R Z521 u76 76),(R u32 Z1536 32),(R u121 (R u113 Z2528 113) 121),Z3920⟩,⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z1834,(R (R (R Z3100 u116 116) u122 122) u123 123),Z4012⟩,⟨(R u6 Z1071 6),(R u56 (R u48 Z2019 48) 56),Z3378,(R Z4111 u36 36)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1381 32),(R u48 Z2342 48),Z3801⟩,⟨Z612,Z1579,(R Z2725 u49 49),(R Z3946 u20 20)⟩,⟨Z873,Z1886,(R (R Z3181 u58 58) u64 64),(R Z4032 u20 20)⟩,⟨(R u7 Z1116 7),(R Z2138 u58 58),Z3437,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4155 u51 51) u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1127 7),Z2156,Z3446⟩,⟨(R u71 (R u70 Z343 70) 71),Z1416,Z2361,Z3809⟩,⟨Z622,(R Z1585 u96 96),(R u113 Z2739 113),Z3951⟩,⟨(R Z896 u114 114),(R Z1901 u69 69),Z3199,(R Z4038 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u56 (R u32 Z1178 32) 56),Z2214,Z3575⟩,⟨Z434,(R (R Z1480 u89 89) u125 125),(R u48 Z2387 48),Z3876⟩,⟨(R u70 Z676 70),(R u113 (R u65 Z1685 65) 113),Z2806,Z3976⟩,⟨Z994,(R u70 Z1947 70),(R (R Z3258 u123 123) u125 125),Z4061⟩⟩,⟨⟨(R u6 Z257 6),(R Z1292 u58 58),(R (R Z2275 u76 76) u112 112),Z3665⟩,⟨Z480,Z1516,(R Z2429 u112 112),(R Z3904 u76 76)⟩,⟨(R u71 Z727 71),Z1777,(R u56 (R u52 Z2865 52) 56),Z3995⟩,⟨Z1034,(R u71 Z1991 71),Z3333,(R Z4084 u51 51)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1354,(R Z2326 u125 125),Z3739⟩,⟨Z531,(R u32 Z1541 32),(R u52 (R u50 Z2557 50) 52),Z3929⟩,⟨(R u1 Z806 1),(R Z1850 u116 116),(R u57 Z3111 57),(R Z4017 u76 76)⟩,⟨(R u70 Z1091 70),(R u57 Z2067 57),Z3386,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1142 71),(R (R Z2166 u105 105) u122 122),Z3519⟩,⟨(R u1 Z370 1),Z1428,Z2372,Z3833⟩,⟨(R Z631 u69 69),(R (R u32 Z1611 32) u64 64),Z2753,Z3957⟩,⟨Z928,(R u6 Z1912 6),(R (R Z3207 u122 122) u125 125),(R (R Z4045 u20 20) u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1215 u96 96) u120 120),(R (R Z2222 u105 105) u123 123),Z3591⟩,⟨Z443,(R u32 Z1484 32),(R u48 Z2392 48),Z3880⟩,⟨(R u7 Z688 7),(R u50 Z1710 50),(R u56 Z2815 56),(R Z3981 u20 20)⟩,⟨(R Z1001 u116 116),Z1952,Z3291,Z4066⟩⟩,⟨⟨(R u70 Z273 70),Z1307,Z2287,Z3708⟩,⟨Z493,(R Z1528 u96 96),(R Z2433 u112 112),Z3910⟩,⟨Z735,Z1789,(R (R u56 Z2883 56) u64 64),(R Z4003 u51 51)⟩,⟨Z1045,(R u71 Z1999 71),Z3351,Z4089⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1371 u89 89) u123 123),(R u48 Z2330 48),Z3758⟩,⟨Z580,Z1553,(R u113 Z2636 113),Z3936⟩,⟨(R u113 (R u65 Z828 65) 113),Z1866,(R u57 Z3118 57),(R Z4022 u76 76)⟩,⟨(R u70 Z1099 70),(R u57 Z2076 57),Z3417,Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4167,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1150 71),(R Z2191 u59 59),Z3563⟩,⟨(R u1 Z382 1),Z1456,(R Z2378 u112 112),Z3841⟩,⟨(R u6 Z644 6),(R u1 Z1644 1),(R u56 (R u50 Z2764 50) 56),Z3961⟩,⟨Z935,(R u6 Z1923 6),(R (R Z3233 u59 59) u64 64),Z4049⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1226 57),(R u48 Z2230 48),Z3614⟩,⟨Z457,(R u32 Z1493 32),Z2401,Z3884⟩,⟨(R u7 Z697 7),(R Z1742 u114 114),Z2847,Z3985⟩,⟨Z1008,(R u7 Z1971 7),Z3317,Z4072⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1319 u89 89) u122 122),Z2299,Z3716⟩,⟨Z513,(R Z1533 u96 96),(R (R u48 Z2460 48) u64 64),Z3917⟩,⟨(R u48 Z752 48),Z1798,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),(R Z4009 u60 60)⟩,⟨(R Z1056 u69 69),(R u71 Z2004 71),Z3373,(R (R Z4107 u36 36) u51 51)⟩⟩,⟨⟨(R u71 Z312 71),Z1375,Z2335,Z3763⟩,⟨(R Z601 u5 5),Z1575,(R Z2721 u49 49),(R Z3943 u76 76)⟩,⟨Z845,Z1880,Z3158,(R (R Z4029 u60 60) u76 76)⟩,⟨Z1105,(R u57 Z2083 57),Z3432,Z4130⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1156 71),(R Z2195 u59 59),Z3569⟩,⟨(R (R Z417 u89 89) u105 105),(R (R Z1476 u89 89) u125 125),(R u48 Z2383 48),Z3868⟩,⟨(R u6 Z653 6),(R u65 Z1673 65),(R (R Z2800 u114 114) u120 120),Z3969⟩,⟨Z947,(R u70 Z1940 70),Z3245,Z4054⟩⟩,⟨⟨(R Z188 u76 76),(R u57 Z1234 57),Z2257,Z3620⟩,⟨(R Z473 u76 76),Z1500,Z2422,Z3898⟩,⟨(R u7 Z706 7),Z1757,(R Z2854 u120 120),(R Z3991 u36 36)⟩,⟨Z1022,(R u7 Z1977 7),Z3321,(R Z4078 u36 36)⟩⟩,⟨⟨(R u7 Z285 7),(R Z1345 u59 59),Z2311,Z3724⟩,⟨(R Z522 u76 76),(R u32 Z1537 32),(R u121 (R u113 Z2529 113) 121),Z3921⟩,⟨Z792,(R Z1846 u116 116),(R (R Z3101 u122 122) u123 123),Z4013⟩,⟨(R u6 Z1073 6),(R u56 (R u48 Z2025 48) 56),Z3380,(R Z4112 u36 36)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1387 32),(R u48 Z2343 48),Z3803⟩,⟨Z613,(R Z1581 u96 96),Z2729,Z3947⟩,⟨Z876,Z1889,(R Z3182 u64 64),(R Z4033 u20 20)⟩,⟨(R u7 Z1118 7),(R Z2140 u58 58),Z3439,(R Z4137 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
