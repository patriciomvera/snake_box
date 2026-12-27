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
private def s2268531 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440955) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 116561655005256) (lf 127005338427555) (lf 127005338427555)) (lf 56630687899719) (lf 9371954918371161194654)) (node (node (lf 647199) (lf 3539307) (lf 647199) (lf 647199)) (lf 11745452199) (lf 14832738501) (lf 8121016361)) (node (node (lf 963870385950048390) (lf 15436128358) (lf 963870385950048390) (lf 963870385950048390)) (lf 31339772813353) (lf 134705007239381) (lf 1728691)) (node (node (lf 12819112095) (lf 16912449553) (lf 12819112095) (lf 12819112095)) (lf 69823216672799) (lf 1794139) (lf 3211535))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 32438613270563) (lf 139652204838996) (lf 32438613270563) (lf 32438613270563)) (lf 8486430125394151096454) (lf 123709890961569)) (node (node (lf 1319057) (lf 3473785) (lf 1319057) (lf 1319057)) (lf 3691421747) (lf 14966989007) (lf 13355929156955920744490)) (node (node (lf 50031738740763) (lf 1105972) (lf 50031738740763) (lf 50031738740763)) (lf 34638710399019) (lf 12617996333166656897046) (lf 25502392428)) (node (node (lf 15100813471) (lf 16912449560) (lf 15100813471) (lf 15100813471)) (lf 140200551866527) (lf 139103322218715) (lf 3473689))) (node (node (node (lf 1122439) (lf 3424597) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 136354475212896) (lf 837765199746654370) (lf 837765199746654370)) (lf 58829979623499) (lf 7181459523)) (node (node (lf 12013756563) (lf 3473791) (lf 12013756563) (lf 12013756563)) (lf 33538930286643) (lf 15101206733) (lf 8389501005)) (node (node (lf 1286173) (lf 15436144742) (lf 1286173) (lf 1286173)) (lf 105015911276715) (lf 66526426882133) (lf 210015244501054)) (node (node (lf 12013887651) (lf 12482723892) (lf 12013887651) (lf 12013887651)) (lf 104465954111648) (lf 9298167940976408625308) (lf 3195173))) (node (node (node (lf 9887797121271134814212) (lf 3408225) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 1053962173263995074) (lf 565285)) (node (node (lf 30238247673875) (lf 1089588) (lf 30238247673875) (lf 30238247673875)) (lf 34638307680279) (lf 14295916739) (lf 15906513073)) (node (node (lf 14832345237) (lf 12215001142) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 66526963769369) (lf 3326211)) (node (node (lf 25841275035683) (lf 123157516910646) (lf 25841275035683) (lf 25841275035683)) (lf 46734143692867) (lf 123710025195727) (lf 3375413)))) (node (node (node (node (lf 548871) (lf 3277117) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 126457259802696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 98530627489893313900199942) (lf 1843297)) (node (node (lf 1695889) (lf 3482023) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 1695823) (lf 598057)) (node (node (lf 31338296188951) (lf 16644087928) (lf 31338296188951) (lf 31338296188951)) (lf 66524279136281) (lf 121510330671253) (lf 16980549845)) (node (node (lf 14966579355) (lf 11274616856) (lf 14966579355) (lf 14966579355)) (lf 12819325103) (lf 1558295504352788506) (lf 3326223))) (node (node (node (lf 73733) (lf 3244363) (lf 73733) (lf 73733)) (node (lf 10994520702001000833058) (lf 128657222615126) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4899528773) (lf 8302034753247350751392)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 999913480378728646) (lf 129207851638955)) (node (node (lf 87421711769747) (lf 12483354682) (lf 87421711769747) (lf 87421711769747)) (lf 34638576115755) (lf 122610110881991) (lf 139104664527069)) (node (node (lf 2617548835) (lf 102265856147496) (lf 2617548835) (lf 2617548835)) (lf 12819341473) (lf 121510733455517) (lf 3195163))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094009381) (lf 136354877866086) (lf 4094009381) (lf 4094009381)) (lf 12175328513094859710530) (lf 15504007331)) (node (node (lf 46730922074131) (lf 1105925) (lf 46730922074131) (lf 46730922074131)) (lf 33538930286629) (lf 5839167571) (lf 15906726061)) (node (node (lf 2214830101) (lf 16644104312) (lf 2214830101) (lf 2214830101)) (lf 855787295844221098) (lf 53332287348761) (lf 2089150)) (node (node (lf 29139809902627) (lf 14630469684) (lf 29139809902627) (lf 29139809902627)) (lf 5033746499) (lf 53332690001999) (lf 3408169))) (node (node (node (lf 1679493) (lf 3375461) (lf 1679493) (lf 1679493)) (lf 4228259887) (lf 7315497035) (lf 7449927751)) (node (node (lf 47832447000599) (lf 12483338298) (lf 47832447000599) (lf 47832447000599)) (lf 11437233557518980268054) (lf 14430134419) (lf 15839396016)) (node (node (lf 2214846491) (lf 14227767313) (lf 2214846491) (lf 2214846491)) (lf 12685107357) (lf 136903762043093) (lf 3482023)) (node (node (lf 56628540137507) (lf 138550679928886) (lf 56628540137507) (lf 56628540137507)) (lf 5704851525) (lf 123710025162911) (lf 3506485)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277119) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89462576903014139050622984) (lf 139651399532616) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 118211393167559) (lf 12986944728738332016672)) (node (node (lf 1433759) (lf 3473779) (lf 1433759) (lf 1433759)) (lf 11879702697) (lf 7449747535) (lf 61030211084363)) (node (node (lf 84628054252200188107210772) (lf 17046741118) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279021593) (lf 9002984002601856041108) (lf 136905641107641)) (node (node (lf 8191210140627843104918) (lf 13422362648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819292319) (lf 121510733373595) (lf 3277077))) (node (node (node (lf 1122437) (lf 3178833) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 123159932829786) (lf 129204361732267) (lf 129204361732267)) (lf 114912455614601) (lf 1013430876934635680)) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (lf 3959840787) (lf 12396576851988690042896) (lf 1062978719843958954)) (node (node (lf 120407060603027) (lf 14228185172) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455804051498) (lf 999917878962176198) (lf 139104597409980)) (node (node (lf 2886000675) (lf 119858042454056) (lf 2886000675) (lf 2886000675)) (lf 12685090993) (lf 139103322218709) (lf 3178785))) (node (node (node (lf 237585) (lf 3539287) (lf 237585) (lf 237585)) (node (lf 11611234469) (lf 138554169589866) (lf 11611234469) (lf 11611234469)) (lf 129206375243971) (lf 893027)) (node (node (lf 46732801155093) (lf 1187845) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782372) (lf 6107619411) (lf 16980484269)) (node (node (lf 10805813403) (lf 17046757502) (lf 10805813403) (lf 10805813403)) (lf 855786745484361882) (lf 53332287332425) (lf 3162371)) (node (node (lf 3020234789) (lf 16643981364) (lf 3020234789) (lf 3020234789)) (lf 13356277955) (lf 69825498701855) (lf 3260715))) (node (node (node (lf 918828892453732484) (lf 3408231) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468971) (lf 12249124497688531386436) (lf 15503999174)) (node (node (lf 84023517438318590189256710) (lf 14228168788) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101717107957927) (lf 48933972369429) (lf 811059)) (node (node (lf 2080595991) (lf 14630469649) (lf 2080595991) (lf 2080595991)) (lf 16980091053) (lf 123709622493385) (lf 3227913)) (node (node (lf 88859811120685952352403462) (lf 117660227125306) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 117111747289283) (lf 140202699612375) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 126458065109076) (lf 828755251310133384) (lf 828755251310133384)) (lf 127007486173379) (lf 123710025212065)) (node (node (lf 139273) (lf 3375481) (lf 139273) (lf 139273)) (lf 11879686313) (lf 7449731143) (lf 61030076801099)) (node (node (lf 1269787) (lf 1105944) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 52232775720983) (lf 136905573990584)) (node (node (lf 10625473221738958618640) (lf 15033171992) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911309487) (lf 990912328639266970) (lf 3277079))) (node (node (node (lf 73735) (lf 3277139) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 138553095848026) (lf 102816082649251) (lf 102816082649251)) (lf 972888033719779464) (lf 811075)) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 14027448521) (lf 7315742797)) (node (node (lf 120409073901723) (lf 14630838362) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559979) (lf 999917328870719638) (lf 2089087)) (node (node (lf 11476967587) (lf 136350717116456) (lf 11476967587) (lf 11476967587)) (lf 855787295642878112) (lf 139103053717709) (lf 3391779))) (node (node (node (lf 368645) (lf 3490139) (lf 368645) (lf 368645)) (node (lf 12685025453) (lf 139654889193596) (lf 12685025453) (lf 12685025453)) (lf 129207314800843) (lf 7315677221)) (node (node (lf 117108525670547) (lf 1089560) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608667668) (lf 6107586579) (lf 69826438324271)) (node (node (lf 10805813397) (lf 11275477032) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 48933972287513) (lf 3227907)) (node (node (lf 92370051022980) (lf 109963377180726) (lf 92370051022980) (lf 92370051022980)) (lf 15235342531) (lf 69825364418639) (lf 3440943))) (node (node (node (lf 253959) (lf 3359083) (lf 253959) (lf 253959)) (lf 91277957943850287122169894) (lf 15906480331) (lf 127008761233574)) (node (node (lf 118209782145171) (lf 14630821978) (lf 118209782145171) (lf 118209782145171)) (lf 828762948696850582) (lf 12544182333624451366932) (lf 2007251)) (node (node (lf 6375596055) (lf 15435874321) (lf 6375596055) (lf 6375596055)) (lf 69823216705591) (lf 1008925627905638600) (lf 3260685)) (node (node (lf 100617059377319) (lf 128655343566906) (lf 100617059377319) (lf 100617059377319)) (lf 954875284611965060) (lf 140202699579599) (lf 3178809))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 117661166649416) (lf 127005875298467) (lf 127005875298467)) (lf 47834057990211) (lf 9371954918371161129118)) (node (node (lf 647215) (lf 3211631) (lf 647215) (lf 647215)) (lf 12819226795) (lf 15906480325) (lf 6912811049)) (node (node (lf 963870386419851398) (lf 15704342533) (lf 963870386419851398) (lf 963870386419851398)) (lf 31339772813337) (lf 121510599237781) (lf 134155586912434)) (node (node (lf 14966595743) (lf 16912621692) (lf 14966595743) (lf 14966595743)) (lf 11732412989545260630046) (lf 1558297154224275530) (lf 3244303))) (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 119861129461846) (lf 58827831877675) (lf 58827831877675)) (lf 8486466154191170060422) (lf 123709890896033)) (node (node (lf 1450129) (lf 3506553) (lf 1450129) (lf 1450129)) (lf 3959857203) (lf 13893198023) (lf 13355938164155175485482)) (node (node (lf 50031738707987) (lf 12214255623) (lf 50031738707987) (lf 50031738707987)) (lf 34638710399003) (lf 12617969311018801217558) (lf 208915598770236)) (node (node (lf 15100813469) (lf 17046683672) (lf 15100813469) (lf 15100813469)) (lf 140200551833775) (lf 123709890977949) (lf 3490073))) (node (node (node (lf 1237127) (lf 3490133) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438178) (lf 138553498501216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 58829979639883) (lf 7181459491)) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661834789) (lf 15101206729) (lf 8389500973)) (node (node (lf 2214830107) (lf 15704342535) (lf 2214830107) (lf 2214830107)) (lf 105015911276699) (lf 48934106603545) (lf 1720444884026638398)) (node (node (lf 15235113123) (lf 13422362676) (lf 15235113123) (lf 15235113123)) (lf 103366442483872) (lf 1826911) (lf 3211559))) (node (node (node (lf 1679505) (lf 3440993) (lf 1679505) (lf 1679505)) (lf 8707709976289488486564) (lf 1679437) (lf 7315431461)) (node (node (lf 47830433718291) (lf 12214255621) (lf 47830433718291) (lf 47830433718291)) (lf 30239992635415) (lf 14295916691) (lf 1933520)) (node (node (lf 14832607389) (lf 12482723857) (lf 14832607389) (lf 14832607389)) (lf 11658617006051033448476) (lf 66526426767385) (lf 3350935)) (node (node (lf 30239321546787) (lf 126456051843126) (lf 30239321546787) (lf 30239321546787)) (lf 46734412128323) (lf 123710025195679) (lf 3391797)))) (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (node (lf 8486322024707362447494) (lf 128656283091016) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 98531217785703672605851654) (lf 1585320401457315920)) (node (node (lf 1302663) (lf 3359091) (lf 1302663) (lf 1302663)) (lf 26941189365801) (lf 5436465227) (lf 8120770601)) (node (node (lf 48930482233367) (lf 16912449541) (lf 48930482233367) (lf 48930482233367)) (lf 31339638497305) (lf 9003002018649834406084) (lf 138555110105300)) (node (node (lf 12819095703) (lf 426008) (lf 12819095703) (lf 12819095703)) (lf 12819325087) (lf 12765570287405265141786) (lf 3178773))) (node (node (node (lf 172037) (lf 3260747) (lf 172037) (lf 172037)) (node (lf 10994736874783114616866) (lf 136353804124246) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 44535120437257) (lf 1013431976714764448)) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (lf 3691405347) (lf 1712209) (lf 129758144512202)) (node (node (lf 102815008792731) (lf 13422362631) (lf 102815008792731) (lf 102815008792731)) (lf 34638576115739) (lf 122610110881943) (lf 139104664527037)) (node (node (lf 2885984291) (lf 109962437656616) (lf 2885984291) (lf 2885984291)) (lf 12819308721) (lf 139103053766861) (lf 3244315))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315365933) (lf 138553901154406) (lf 7315365933) (lf 7315365933)) (lf 120410416455883) (lf 15772442819)) (node (node (lf 46732801122323) (lf 1089543) (lf 46732801122323) (lf 46732801122323)) (lf 31339638464533) (lf 6107603027) (lf 139104127639757)) (node (node (lf 4093911069) (lf 16912449543) (lf 4093911069) (lf 4093911069)) (lf 855787295844221082) (lf 66526426882121) (lf 17114579134)) (node (node (lf 2751766563) (lf 15033172020) (lf 2751766563) (lf 2751766563)) (lf 6644359235) (lf 69825498701911) (lf 3457321))) (node (node (node (lf 1417373) (lf 3391845) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 5436448837) (lf 7449927719)) (node (node (lf 47832446984211) (lf 13422362629) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835849238) (lf 14698569923) (lf 1704112)) (node (node (lf 2214846487) (lf 14228267092) (lf 2214846487) (lf 2214846487)) (lf 16980091067) (lf 123709622509769) (lf 3514795)) (node (node (lf 56628540203047) (lf 139650191573046) (lf 56628540203047) (lf 56628540203047)) (lf 5704884293) (lf 140202833862863) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 1204357) (lf 1204357)) (node (lf 101716705222793) (lf 117661971955796) (lf 101716705222793) (lf 101716705222793)) (lf 127007486189767) (lf 1585320401054597152)) (node (node (lf 1695903) (lf 3506547) (lf 1695903) (lf 1695903)) (lf 11879702697) (lf 5302214727) (lf 61030211084331)) (node (node (lf 84628054252196339615170568) (lf 139271) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11511308765289750265880) (lf 9003002017000365523092) (lf 16712106200)) (node (node (lf 1318945) (lf 14227767320) (lf 1318945) (lf 1318945)) (lf 17114325175) (lf 999920078253867210) (lf 3162391))) (node (node (node (lf 1220741) (lf 3211601) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 126458467762266) (lf 102815948431523) (lf 102815948431523)) (lf 972891882211819716) (lf 1859683)) (node (node (lf 3422740499) (lf 3473789) (lf 3422740499) (lf 3422740499)) (lf 92484965266054652776169490) (lf 114912858317001) (lf 129207784521898)) (node (node (lf 120409073885339) (lf 14362001415) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455804051482) (lf 999917878962176150) (lf 139104597278908)) (node (node (lf 3422904355) (lf 123156577386536) (lf 3422904355) (lf 3422904355)) (lf 12685090977) (lf 123709890928797) (lf 3211553))) (node (node (node (lf 368657) (lf 3359067) (lf 368657) (lf 368657)) (node (lf 12684992683) (lf 139653681234026) (lf 12684992683) (lf 12684992683)) (lf 129207314784459) (lf 811077)) (node (node (lf 46732801187861) (lf 1089553) (lf 46732801187861) (lf 46732801187861)) (lf 11363464596172608782356) (lf 5839151171) (lf 1135037413930401964)) (node (node (lf 10537361557) (lf 196625) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 66526963769429) (lf 3187075)) (node (node (lf 3557105701) (lf 16912449588) (lf 3557105701) (lf 3557105701)) (lf 13624713411) (lf 52232909938767) (lf 3309867))) (node (node (node (lf 253969) (lf 3424615) (lf 253969) (lf 253969)) (lf 4228243495) (lf 14027432139) (lf 15503999142)) (node (node (lf 84023517546408279781031942) (lf 14362001413) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015777091751) (lf 46734814781461) (lf 679987)) (node (node (lf 4228112411) (lf 14630920282) (lf 4228112411) (lf 4228112411)) (lf 16980091037) (lf 136904298930389) (lf 3178765)) (node (node (lf 96218610196643) (lf 119859250413626) (lf 96218610196643) (lf 96218610196643)) (lf 117111747322053) (lf 122610245099679) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 828759099802173576) (lf 128657088397396) (lf 828759099802173576) (lf 828759099802173576)) (lf 127008023044291) (lf 123710025179345)) (node (node (lf 270353) (lf 3408249) (lf 270353) (lf 270353)) (lf 1450157) (lf 7449862223) (lf 61030076801067)) (node (node (lf 32437673631771) (lf 11274616839) (lf 32437673631771) (lf 32437673631771)) (lf 16711622825) (lf 47834326425623) (lf 16711876792)) (node (node (lf 10625756950164884652048) (lf 15435874328) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105015911309471) (lf 999919527894007962) (lf 3375385))) (node (node (node (lf 188423) (lf 3342675) (lf 188423) (lf 188423)) (node (lf 129204361715875) (lf 139652607492186) (lf 129204361715875) (lf 129204361715875)) (lf 972891882211819656) (lf 811043)) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 15101206735) (lf 7315742765)) (node (node (lf 120409073868947) (lf 15033171975) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559963) (lf 1777753) (lf 69826438225983)) (node (node (lf 11476983971) (lf 138549740404776) (lf 11476983971) (lf 11476983971)) (lf 104466222612656) (lf 139103053717661) (lf 3424547))) (node (node (node (lf 368669) (lf 3318163) (lf 368669) (lf 368669)) (lf 15906250925) (lf 129207314768067) (lf 6644342821)) (node (node (lf 85771907383428) (lf 11274616837) (lf 85771907383428) (lf 85771907383428)) (lf 1499191) (lf 102157552558725185994768402) (lf 69826438291535)) (node (node (lf 12684894365) (lf 426001) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 66526426865689) (lf 3252619)) (node (node (lf 94569074278532) (lf 116560447045686) (lf 94569074278532) (lf 94569074278532)) (lf 15235375299) (lf 69825364418591) (lf 3457327))) (node (node (node (lf 385031) (lf 3391851) (lf 385031) (lf 385031)) (lf 11879702699) (lf 14027432133) (lf 991335)) (node (node (lf 118209782210711) (lf 15033171973) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552431766) (lf 1531270608053633044) (lf 2007219)) (node (node (lf 6375858207) (lf 15704342545) (lf 6375858207) (lf 6375858207)) (lf 69823216705583) (lf 1117015867454570708) (lf 3293453)) (node (node (lf 127005338443943) (lf 136351925076026) (lf 127005338443943) (lf 127005338443943)) (lf 1630279) (lf 140202699579551) (lf 3211577))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 119860189937736) (lf 127005875364007) (lf 127005875364007)) (lf 56630687883331) (lf 9371954918370892693662)) (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 15906611405) (lf 991305)) (node (node (lf 18143619768341) (lf 15704563818) (lf 18143619768341) (lf 18143619768341)) (lf 66524279136309) (lf 119311307415701) (lf 16980582645)) (node (node (lf 10671579287) (lf 17046683665) (lf 10671579287) (lf 10671579287)) (lf 11732696719070564040734) (lf 1558297154224275482) (lf 3260687))) (node (node (node (lf 873787397950718084) (lf 3162443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831894059) (lf 123159664394326) (lf 58827831894059) (lf 58827831894059)) (lf 8486466157489704943750) (lf 123709622460577)) (node (node (lf 1712273) (lf 3539321) (lf 1712273) (lf 1712273)) (lf 3557187619) (lf 14966972619) (lf 130307900334251)) (node (node (lf 10404224882845128286226) (lf 12214919222) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064487963) (lf 12617996333166656798742) (lf 25502392380)) (node (node (lf 1008894837821505680) (lf 11274715176) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 140200551833759) (lf 121510733455565) (lf 3522841))) (node (node (node (lf 1368199) (lf 3539285) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 139653010145376) (lf 1417261) (lf 1417261)) (lf 58829979607107) (lf 15772475619)) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (lf 33538661834773) (lf 8265082710607389065360) (lf 16980484331)) (node (node (lf 1946378261) (lf 15704580202) (lf 1946378261) (lf 1946378261)) (lf 105015911211163) (lf 53332287348809) (lf 1720444884026638398)) (node (node (lf 8338730055520019054755) (lf 14227767348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1597507) (lf 53332690034775) (lf 3227943))) (node (node (node (lf 1286277) (lf 3490145) (lf 1286277) (lf 1286277)) (lf 1433647) (lf 5436448843) (lf 1603340847549022244)) (node (node (lf 30238650343447) (lf 12214902838) (lf 30238650343447) (lf 30238650343447)) (lf 11437260579666835947558) (lf 14698602707) (lf 1933488)) (node (node (lf 8117414157133615939732) (lf 12483436602) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11658900734477227884572) (lf 123709622509781) (lf 3416479)) (node (node (lf 30239724216359) (lf 128655075131446) (lf 30239724216359) (lf 30239724216359)) (lf 5704818755) (lf 123710025162959) (lf 3424565)))) (node (node (node (node (lf 548883) (lf 3162431) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 136352864600136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 118210990497987) (lf 1585320401457315872)) (node (node (lf 1433735) (lf 3391859) (lf 1433735) (lf 1433735)) (lf 1369121227842879504) (lf 5436465223) (lf 1621361843396739112)) (node (node (lf 48932092846103) (lf 16912523388) (lf 48932092846103) (lf 48932092846103)) (lf 66524279119913) (lf 8117540287063797563540) (lf 2039929)) (node (node (lf 14966579351) (lf 12214255640) (lf 14966579351) (lf 14966579351)) (lf 17114325179) (lf 122610379350219) (lf 3195157))) (node (node (node (lf 303109) (lf 3342667) (lf 303109) (lf 303109)) (node (lf 10994736881380318609451) (lf 138552827412566) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5973286981) (lf 1013431976714698912)) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (lf 3691405331) (lf 53331750412361) (lf 129758144512170)) (node (node (lf 120407194837147) (lf 13422878792) (lf 120407194837147) (lf 120407194837147)) (lf 34638576050203) (lf 119311441649815) (lf 139104127525053)) (node (node (lf 3422855203) (lf 116559507521576) (lf 3422855203) (lf 3422855203)) (lf 12819308705) (lf 139103053766813) (lf 3277083))) (node (node (node (lf 756683911430455428) (lf 3473751) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90673421238059478307651620) (lf 139653412798566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129206509478091) (lf 15772442787)) (node (node (lf 29139004497941) (lf 1106053) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 5704933443) (lf 139104127639725)) (node (node (lf 4093878293) (lf 16912539772) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 48934106505241) (lf 17114579134)) (node (node (lf 3557072931) (lf 15435874356) (lf 3557072931) (lf 3557072931)) (lf 5570650179) (lf 53332690001951) (lf 3162411))) (node (node (node (lf 1679517) (lf 3424613) (lf 1679517) (lf 1679517)) (lf 3154468903) (lf 7315529805) (lf 6912794663)) (node (node (lf 47832447049751) (lf 13422862408) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579116744491030) (lf 14698569875) (lf 15839396016)) (node (node (lf 4228128799) (lf 14362001425) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 136904298930391) (lf 3547567)) (node (node (lf 88858040197222780681601030) (lf 109963645616186) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97926090784102505085681668) (lf 140202833862815) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 828759099802173604) (lf 119860995244116) (lf 828759099802173604) (lf 828759099802173604)) (lf 127008023060679) (lf 123710025212121)) (node (node (lf 1695919) (lf 3539315) (lf 1695919) (lf 1695919)) (lf 1450159) (lf 7449731147) (lf 59930565173323)) (node (node (lf 84628054252200188107210760) (lf 1187975) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416639145) (lf 9003002018649834291348) (lf 16712106168)) (node (node (lf 53328528793625) (lf 14362001432) (lf 53328528793625) (lf 53328528793625)) (lf 17114325167) (lf 999920078253867162) (lf 3211543))) (node (node (node (lf 1351813) (lf 3244369) (lf 1351813) (lf 1351813)) (node (lf 129204227498147) (lf 128657491050586) (lf 129204227498147) (lf 129204227498147)) (lf 7969930299079227113608) (lf 843875)) (node (node (lf 5570224147) (lf 3506557) (lf 5570224147) (lf 5570224147)) (lf 12550856883) (lf 14027448525) (lf 1941613)) (node (node (lf 102815008776339) (lf 14362402902) (lf 102815008776339) (lf 102815008776339)) (lf 11584825526706189451290) (lf 972895731106496662) (lf 139104060407996)) (node (node (lf 87650737709102135901454371) (lf 126455112319016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12685025441) (lf 139103322218701) (lf 3244321))) (node (node (node (lf 630801) (lf 3391835) (lf 630801) (lf 630801)) (node (lf 15906218155) (lf 138555109113976) (lf 15906218155) (lf 15906218155)) (lf 120410416439491) (lf 811045)) (node (node (lf 83417800140907063963435012) (lf 1187973) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363446580124630417428) (lf 5839151123) (lf 69826438324327)) (node (node (lf 12684861595) (lf 1187864) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 53332287332377) (lf 3195139)) (node (node (lf 3557138469) (lf 17046683700) (lf 3557138469) (lf 3557138469)) (lf 15235326147) (lf 69825364451415) (lf 3457325))) (node (node (node (lf 385041) (lf 3457383) (lf 385041) (lf 385041)) (lf 7449468967) (lf 13758980293) (lf 127008761233574)) (node (node (lf 100615985488019) (lf 14362386518) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552530086) (lf 1531272257522516036) (lf 203416228479026)) (node (node (lf 6375596059) (lf 15033171985) (lf 6375596059) (lf 6375596059)) (lf 1135011022429847708) (lf 136903762026697) (lf 3195149)) (node (node (lf 100616656707747) (lf 123157785346106) (lf 100616656707747) (lf 100616656707747)) (lf 918844288368394372) (lf 140202699612367) (lf 3506487)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 828759099802157192) (lf 136353669906516) (lf 828759099802157192) (lf 828759099802157192)) (lf 127008023109831) (lf 123710025113761)) (node (node (lf 401425) (lf 3424633) (lf 401425) (lf 401425)) (lf 1450153) (lf 14027448523) (lf 13355938164705535475786)) (node (node (lf 32437539397651) (lf 11275395112) (lf 32437539397651) (lf 32437539397651)) (lf 1531963) (lf 12617996333166656897094) (lf 136905573990584)) (node (node (lf 10805829789) (lf 15704342552) (lf 10805829789) (lf 10805829789)) (lf 140200551866551) (lf 123709890978005) (lf 3408153))) (node (node (node (lf 319495) (lf 3375445) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 126458870415456) (lf 129205167055019) (lf 129205167055019)) (lf 972891882211803272) (lf 7181492323)) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (lf 12550824083) (lf 123709085556937) (lf 68726792478797)) (node (node (lf 837756402579759250) (lf 15033491552) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399648939) (lf 53332287348821) (lf 210015244632158)) (node (node (lf 12013854883) (lf 139649252048936) (lf 12013854883) (lf 12013854883)) (lf 104466222612640) (lf 8265136760400524181660) (lf 3457315))) (node (node (node (lf 630813) (lf 3342687) (lf 630813) (lf 630813)) (lf 12684992677) (lf 981897982156300482) (lf 892997)) (node (node (lf 116558702747780) (lf 11275378728) (lf 116558702747780) (lf 116558702747780)) (lf 34638441930775) (lf 14430150867) (lf 69826438291503)) (node (node (lf 14832378013) (lf 1187892) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 66526963769417) (lf 3260675)) (node (node (lf 94569275629700) (lf 117659958689846) (lf 94569275629700) (lf 94569275629700)) (lf 8338874188302428700867) (lf 105784551419033653416149022) (lf 3178801))) (node (node (node (lf 647175) (lf 3441003) (lf 647175) (lf 647175)) (lf 11879702695) (lf 14832771277) (lf 843849)) (node (node (lf 819742003734659206) (lf 15033475168) (lf 819742003734659206) (lf 819742003734659206)) (lf 855784546461073558) (lf 1531272257522401300) (lf 1859795)) (node (node (lf 10805829787) (lf 16643981329) (lf 10805829787) (lf 10805829787)) (lf 69823216705567) (lf 1117012018962530504) (lf 3326221)) (node (node (lf 127005875314855) (lf 138550948364346) (lf 127005875314855) (lf 127005875314855)) (lf 47833655337027) (lf 9371954918371161194702) (lf 3359035))))) (node (node (node (node (node (lf 286727) (lf 3178813) (lf 286727) (lf 286727)) (node (lf 6715398561535624495238) (lf 123158724870216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687948871) (lf 9371950412022486253726)) (node (node (lf 1302673) (lf 3309935) (lf 1302673) (lf 1302673)) (lf 855780697969082534) (lf 8707854109071898132676) (lf 991273)) (node (node (lf 48929945346069) (lf 16643981317) (lf 48929945346069) (lf 48929945346069)) (lf 31339772715033) (lf 134705007206597) (lf 16712114389)) (node (node (lf 12819095707) (lf 17046839422) (lf 12819095707) (lf 12819095707)) (lf 12819325111) (lf 1558297154224209946) (lf 3293455))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 58827831861283) (lf 126458199326806) (lf 58827831861283) (lf 58827831861283)) (lf 1646665) (lf 1013431976714764496)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 14966972615) (lf 130307900137643)) (node (node (lf 10404368998033204142098) (lf 12482723847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064422427) (lf 12617996332616565440534) (lf 208915598770236)) (node (node (lf 1335331) (lf 100066832859176) (lf 1335331) (lf 1335331)) (lf 12819341497) (lf 139103053766869) (lf 3162395))) (node (node (node (lf 1630343) (lf 3359063) (lf 1630343) (lf 1630343)) (node (lf 4094009387) (lf 128658296356966) (lf 4094009387) (lf 4094009387)) (lf 12175256455500821782594) (lf 15504007363)) (node (node (lf 29138736029715) (lf 57349) (lf 29138736029715) (lf 29138736029715)) (lf 29140480991253) (lf 1728595) (lf 15906726093)) (node (node (lf 4093878299) (lf 16643981319) (lf 4093878299) (lf 4093878299)) (lf 102816351084699) (lf 66526963769431) (lf 2089182)) (node (node (lf 1351717) (lf 14362001460) (lf 1351717) (lf 1351717)) (lf 5033730115) (lf 69825498701915) (lf 3260711))) (node (node (node (lf 1417349) (lf 3514795) (lf 1417349) (lf 1417349)) (lf 3288719399) (lf 5167996997) (lf 1892455)) (node (node (lf 47830836387863) (lf 12482723845) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579666835947542) (lf 14430134467) (lf 15839396016)) (node (node (lf 1302559) (lf 13422362641) (lf 1302559) (lf 1302559)) (lf 12685107373) (lf 119311441764553) (lf 3449251)) (node (node (lf 56628540153895) (lf 136351656640566) (lf 56628540153895) (lf 56628540153895)) (lf 5167980613) (lf 140202833862871) (lf 3473717)))) (node (node (node (node (lf 548899) (lf 3211583) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 138551887888456) (lf 1384489) (lf 1384489)) (lf 127007083520195) (lf 1585320401457250336)) (node (node (lf 1695879) (lf 3424627) (lf 1695879) (lf 1695879)) (lf 11879702701) (lf 6376005711) (lf 1925227)) (node (node (lf 31338296188949) (lf 17046683653) (lf 31338296188949) (lf 31338296188949)) (lf 66524279119897) (lf 9003002018649834406036) (lf 206716306915384)) (node (node (lf 14966841503) (lf 12482723864) (lf 14966841503) (lf 14966841503)) (lf 12819292335) (lf 122610379350171) (lf 3227925))) (node (node (node (lf 565253) (lf 3490125) (lf 565253) (lf 565253)) (node (lf 102816082665643) (lf 139652339056726) (lf 102816082665643) (lf 102816082665643)) (lf 119311039013063) (lf 1013431976446263456)) (node (node (lf 5570207763) (lf 3416479) (lf 5570207763) (lf 5570207763)) (lf 3959840803) (lf 53331750395977) (lf 129758144315562)) (node (node (lf 102814874558611) (lf 14227767303) (lf 102814874558611) (lf 102814874558611)) (lf 32439015923739) (lf 122609976533143) (lf 139104597410012)) (node (node (lf 6644080675) (lf 117659019165736) (lf 6644080675) (lf 6644080675)) (lf 12819243169) (lf 123709890928845) (lf 3440925))) (node (node (node (lf 900799099506311300) (lf 3490135) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686315) (lf 136355146301546) (lf 11879686315) (lf 11879686315)) (lf 120410282221763) (lf 1053968771877191842)) (node (node (lf 46731190542357) (lf 139269) (lf 46731190542357) (lf 46731190542357)) (lf 93089501971846011145191444) (lf 5704933395) (lf 16980484301)) (node (node (lf 10478020867438799962132) (lf 17046683655) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 846779546229620890) (lf 66526426882073) (lf 17114579134)) (node (node (lf 29140078370853) (lf 15704342580) (lf 29140078370853) (lf 29140078370853)) (lf 6644392003) (lf 69825498701903) (lf 3195179))) (node (node (node (lf 1679533) (lf 3457381) (lf 1679533) (lf 1679533)) (lf 4228243499) (lf 7315497029) (lf 13208364209366475784230)) (node (node (lf 84022336846697872777953286) (lf 14227767301) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015777091763) (lf 1744981) (lf 811091)) (node (node (lf 6375612447) (lf 14362484822) (lf 6375612447) (lf 6375612447)) (lf 139100906021021) (lf 136903762043081) (lf 3383707)) (node (node (lf 88859811084653856798556166) (lf 116560715481146) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111478853827) (lf 122610245099727) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 792726454291169416) (lf 123159530176596) (lf 792726454291169416) (lf 792726454291169416)) (lf 118211393151171) (lf 123710025212113)) (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686313) (lf 6375989319) (lf 59930564976683)) (node (node (lf 84628054252200188107194376) (lf 196615) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16711622839) (lf 1761367) (lf 136905573990584)) (node (node (lf 53328528777241) (lf 14630469656) (lf 53328528777241) (lf 53328528777241)) (lf 17114325151) (lf 999920078253801626) (lf 3227927))) (node (node (node (lf 1613957) (lf 3342673) (lf 1613957) (lf 1613957)) (node (lf 129205167038635) (lf 136354072559706) (lf 129205167038635) (lf 129205167038635)) (lf 936859236700815496) (lf 876643)) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (lf 12282388643) (lf 123709085573321) (lf 8389501035)) (node (node (lf 120407194820755) (lf 14630469639) (lf 120407194820755) (lf 120407194820755)) (lf 11584834533905444192282) (lf 999917878962077846) (lf 1139544861982818492)) (node (node (lf 11208532131) (lf 128654135607336) (lf 11208532131) (lf 11208532131)) (lf 12416589985) (lf 139103322218653) (lf 3277089))) (node (node (node (lf 237573) (lf 3440987) (lf 237573) (lf 237573)) (node (lf 11879686309) (lf 139654620758136) (lf 11879686309) (lf 11879686309)) (lf 129206509461699) (lf 7315677253)) (node (node (lf 83418980732527781374738436) (lf 196613) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464594523139899412) (lf 6107586627) (lf 69826438324303)) (node (node (lf 14832345243) (lf 11274616849) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 66526426865737) (lf 3219847)) (node (node (lf 88253503491431971867082756) (lf 102266795671606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13624729795) (lf 69825364451407) (lf 3359023))) (node (node (node (lf 647185) (lf 3178857) (lf 647185) (lf 647185)) (lf 7449600047) (lf 14832738507) (lf 15503769766)) (node (node (lf 118208171532435) (lf 14630469637) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552530070) (lf 1531272257522515988) (lf 2007267)) (node (node (lf 4228112407) (lf 15033573472) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 136904298930377) (lf 3244301)) (node (node (lf 127004935774371) (lf 126456320278586) (lf 127004935774371) (lf 127004935774371)) (lf 954875284410613892) (lf 140202699612319) (lf 3522871)))) (node (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 138552693194836) (lf 1400875) (lf 1400875)) (lf 7896134315035445444742) (lf 123709890961617)) (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (lf 1466419) (lf 14027448519) (lf 13355938164705535475754)) (node (node (lf 50031738724379) (lf 425991) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399027) (lf 103366625961301253300994070) (lf 2072701)) (node (node (lf 123705863954589) (lf 16643981336) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866543) (lf 123709890977997) (lf 3424537))) (node (node (node (lf 581639) (lf 3391829) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 128657893703776) (lf 129205167022243) (lf 129205167022243)) (lf 1663051) (lf 6913024067)) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (lf 837769598262853778) (lf 14027432137) (lf 68726792478765)) (node (node (lf 981871590655615122) (lf 15435874311) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399648923) (lf 48934106603593) (lf 210015244632126)) (node (node (lf 15235080355) (lf 12214255668) (lf 15235080355) (lf 15235080355)) (lf 104466222547104) (lf 9298167940976811278492) (lf 3522851))) (node (node (node (lf 630829) (lf 3375457) (lf 630829) (lf 630829)) (lf 15906218149) (lf 1053955576194228418) (lf 892965)) (node (node (lf 1237015) (lf 425989) (lf 1237015) (lf 1237015)) (lf 31339772698647) (lf 14698586323) (lf 13503516619794991923246)) (node (node (lf 12684861589) (lf 12214255633) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 53332287234073) (lf 3285391)) (node (node (lf 1368103) (lf 119858981978166) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 123710025195735) (lf 3195187))) (node (node (node (lf 385055) (lf 3457387) (lf 385055) (lf 385055)) (lf 12819243183) (lf 15906513101) (lf 843817)) (node (node (lf 963857191810515078) (lf 15435874309) (lf 963857191810515078) (lf 963857191810515078)) (lf 1515577) (lf 121510599237829) (lf 1859763)) (node (node (lf 10805829783) (lf 16644186232) (lf 10805829783) (lf 10805829783)) (lf 69823216672815) (lf 1117015867454554312) (lf 3162383)) (node (node (lf 100617059360931) (lf 139650460008506) (lf 100617059360931) (lf 100617059360931)) (lf 47834058006599) (lf 8265145767599913156766) (lf 3391803))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54c09e808700e1 0x290252dc0330172 0x297650e8a2b0a7a 0x297e2a985411449) (w 0x297c5098547142d 0x7f433a4a5d94ba 0x1aaa530c41514bf 0x22c2531c3d507a6)) (q (w 0x1e040424a658ece 0x1d54454878094cf 0x7ac534c011010a 0x105429841eb83d2) (w 0x29b61bc873e94d7 0x1c252fc6ff14bd 0x20c2366c6cd0d96 0x1c2537c77f114e))) (q (q (w 0x22ec3f64a718da2 0x1dca53ac89914e7 0x29de0308751114e 0x116c3584a798022) (w 0x1d440084a7b8c96 0x1843ab87748ea3 0x71253fc78114fb 0x11e40384a81850a)) (q (w 0x2a0e35686b304c2 0x2a1615d82bd0049 0x29da543c5ab00e1 0x20f253bc01103aa) (w 0x1d540084a898ede 0x2a3632287029517 0x2a3e3b287e305a5 0x2a461a586fb0e61)))) (q (q (q (w 0x211a549c6c50d55 0x3a41734a959512 0x2a660e989b2952f 0xd2a437c76910dd) (w 0x4ec2ca4a9b8716 0x21d64448874953b 0x2a7e4cc80d11395 0x2a8607680eb03d5)) (q (w 0x1cba551c8af1135 0xe7c3a44aa588f2 0x2aa631b86a2954f 0x22ac43cc8bb10f1) (w 0x18dc35b869c9557 0x2abe11f86b2955b 0x206641288a71031 0x2ac626e85690a65))) (q (q (w 0x1d5c3aa86390021 0x2a9623b8aa49567 0x2ad6151835905a1 0x1eb43e8c8850fa1) (w 0xc00081250452 0x14d255bc05900ae 0x10542b786750dfa 0x2aee2b687129573)) (q (w 0x14d2551caa30fc5 0x13e255ec4dd0ace 0x18cc37a4abf8996 0x2b0628e83fb0cea) (w 0x1e0c410c8971041 0x2b1620a86749587 0x2b1e55c868911d5 0x3a44798687120e))))) (q (q (q (q (w 0x2b2647f81df01be 0x2b2e425889f117d 0x1dbc423888b1581 0x134446f82cf0fc2) (w 0x49c04280f30ba6 0x1d7c3d487830f32 0x1f143e387570eb6 0x23fc56481f10f86)) (q (w 0xac0018001118e 0x42402b88cf005a 0xc9c19781df0216 0x19fc0b8826d156e) (w 0xc9e16a88de859f 0x23ac197c4151579 0x1f1618b87168ba7 0x2ade016802b05a9))) (q (q (w 0xe6404b4ac18546 0xbf446888c90736 0x1dbc3fe4ac9856a 0xb52567c331159b) (w 0x2b0446f4ad18546 0x79c56388fe95a7 0x77c343890701be 0x20c33f81f0958f)) (q (w 0x1c520f8c003118e 0x2b5e3828ad5862e 0x9cc19883591216 0x1dbc3fe81f1010a) (w 0x4941518ac10fc2 0x1d7c3d487830f8e 0x1e6446f87570eb6 0x238c07987950f2e)))) (q (q (q (w 0x23cc3438907158e 0x15c4678001118e 0x7c6167810902e2 0x9c15c82b70049) (w 0x15cc38942cf9192 0x1f1e37d87148ebf 0x77c18b8ac785f2 0x2b6e3838ad495b3)) (q (w 0x238c3438ad9120d 0x7c606f81f101d2 0x226456cc8bb1171 0x2b7e457883e95bb) (w 0x210c570c8670fd1 0x13e4572c2d515c7 0x2ba63b5884295cf 0x1c2575cadd0e1d))) (q (q (w 0x105433b4aed86e2 0x23fc34288eb15df 0x1c3a578c1df0cf6 0x2bd63b28af39136) (w 0x19ec47f4af7907e 0x2bee18d871495f3 0xc6c57ec29d0435 0x15bc0278afc95ff)) (q (w 0x2bc4483831b0e36 0x77c46888c9004e 0x2bc647981f111b6 0x2123b6c76d0fd5) (w 0x116c2cd47eb8dba 0x2c0657a87e295fb 0xac46f8b0385aa 0x4240858b05805a)))))) (q (q (q (q (q (w 0x1dbc45c873e960f 0x1c3c042889904ea 0x122448787570f02 0x494564839d0f52) (w 0xbf446f82a311ce 0x15c4678001118e 0x238c583829f03be 0x4240858af101d2)) (q (w 0x2b1a564c0df02e2 0x77c56489070632 0x2bc407488e311b6 0xb42563c0df03e2) (w 0x241c01688df1602 0xcac19182fb0632 0x1f0c3ab87a9024a 0x231c1bb827303da))) (q (q (w 0x77c02b80030002 0x2b520f6c8e311b6 0x7b45634ac98df6 0x37c0f88af101d2) (w 0x7b6085810902e2 0x25c0f8c3970e99 0x23444648539083a 0x17e42fd8096958f)) (q (w 0x2b1e46888c9158e 0x1fb43b788990e1d 0x237a580c2e515e3 0x2c065808b078542) (w 0x236a584c68711b5 0x179c2994b0b8d02 0x2c12586c4dd0aca 0x18ba587c8df0546)))) (q (q (q (w 0x170c2994b118986 0x2c562e387409627 0x1d5c3d48b0f0249 0x231c58080f30f2a) (w 0x4240b880570002 0x1c4a580c1ed0216 0x2c5e2f385330df2 0xb541728a730fc1)) (q (w 0x2c66016802b0542 0x237a58dc56f0e25 0x15a43894b199632 0x23bc58fc707163b) (w 0x2c8e3e382f69643 0x2c9e18c8b258726 0x2afe017802b157d 0x22e43a286db0fd5))) (q (q (w 0xa8c16a87e10ede 0x243c0cd85c711be 0xb401588c7164e 0x297a3f5c057119e) (w 0x7f417c82cf0836 0xc643f588ff164f 0xadc13e82088fd7 0xe4c17b82fb0782)) (q (w 0x2ca60c988c9062e 0x23bc595c7070e25 0x1dac4218abf165b 0x237c15182d50fd2) (w 0x2cbe016802b0ada 0xa32598c5690e2d 0x1f243a282110dba 0x1f8c3b787651172))))) (q (q (q (q (w 0x237c15182d50fc2 0x243c59788fb0b8e 0xac01486671652 0x236c02c88cf005a) (w 0x1c041028ac69653 0xc5c1c982f705f6 0x844135828c958f 0x1d9445c87c90e8a)) (q (w 0xb543f087e30ede 0x243c2e388df0546 0x2ca447f819b158e 0xac01487eb11b6) (w 0x16402b88cf005a 0x2b1e18c8b268fd7 0x49a593c7071661 0x1ea43c181250fd6))) (q (q (w 0x1d5c3ad87b10fba 0x1e4c3ca87970ea6 0x231c58c88e301e6 0x5c406f80570002) (w 0x241c0f6810b0212 0x1c923f5c8f31602 0x22b2580c765115a 0x2cbe44d8b29915e)) (q (w 0x1cba599c5f10e9d 0x2c144834b358b72 0xcac5814b0585c2 0x237c3ab87a9024a) (w 0x241c58280f30f2a 0xb40158001118e 0x42c084817100ae 0x22e439e4b058fd6)))) (q (q (q (w 0x237c16a87e10ede 0x210c55f8b20966f 0x237c16a87e90ed6 0xb40158b3311ee) (w 0x1c1c27e88ee9643 0x842599c02f0056 0x2ccc57d88db051a 0x1d943b587c91086)) (q (w 0xb543ee87e30fd2 0x4943d388df0ea6 0x2c84487837906fe 0xac014800105c2) (w 0x16402b88cf005a 0x7b4085810902e2 0x2cc4477405986ee 0x49c3b58843157e))) (q (q (w 0x1bec16a87a90fd2 0xbdc46f8757053e 0x238c07983170f2a 0x44638b0500b2) (w 0x37c02b802d0056 0x23cc085810902e2 0x166a02cc7eb06ee 0x222a146c5ef08b2)) (q (w 0x1f7637a87e11176 0x13e23f5c7690f95 0xbc0158b058992 0x2cc62b987189643) (w 0x23bc3afc7070ebd 0x1fa43b588431642 0x2cee15a82f69673 0x1d0259ec21111b5))))))) (q (q (q (q (q (q (w 0x1cf259fc76f1172 0xb625a0c51d0932 0xef446f83531672 0xac5878907062e) (w 0x1d02587c8e3005a 0xddc5a1c70f15ba 0xb525a2c393121e 0xac46f82a31672)) (q (w 0x17545a28907005a 0x49c5878393121e 0x1ec43a987a7024a 0x233c00086090336) (w 0x66e471819300ae 0x2cf2587c36b0695 0xef41df83150512 0x1f2c46f82d906a6))) (q (q (w 0x22843b287690fc6 0xac014870f1136 0x2c8a450c8e3005a 0x22844838b39862e) (w 0x172c5a148a191c6 0x2cfe59f87e0967b 0x2ccc38a4b4385aa 0x22e43b7883d168b)) (q (w 0x2cf448383170e82 0xddc1c9890f0b96 0x64c0cd88fb1142 0xad4587419b91c6) (w 0x164074819a9143 0x37c084810b03da 0x22a43d4405982e2 0x21409387810337)))) (q (q (q (w 0x1d0424d873e83db 0x23bc58688fa961f 0x236a586c55b0ac2 0x1c143894b4783ce) (w 0x1e9e45387a69693 0x2caa3b3c7671139 0x2c5c47d489d8a76 0x14ec44e88ef0aaa)) (q (w 0x2af420a8af8913b 0x156c2b188ef11d6 0x2c5e36a866e95f3 0x228c3d1c8670f45) (w 0x2c625a5c70f022e 0x2c1c1724b19821a 0x45c3cd876f0fda 0x21aa3f6c02b0052))) (q (q (w 0xc0c46f486b915e 0x16458c87ed169b 0x170c5a188de8fdb 0x2c66016802b1562) (w 0x1c6c47f831b168d 0x23bc2ac88eb1572 0x2c6629d81df1632 0x2c6658c8af9120d)) (q (w 0x243c586889d120d 0xac193489d9632 0x177c2994327805a 0x1d943f183269633) (w 0x22745a1c1170f3a 0xa43f682df05c6 0xb7e02c80df0056 0x23fa171c8af0fc5))))) (q (q (q (q (w 0x14d446d84150cfe 0x1c4c38d86f90636 0x23bc3838aba8fdb 0x23ac2af855911f6) (w 0x2d0c3f6c53b0fda 0x2cda44ec02b0052 0x10542e188ff0db6 0xb40158abd0a66)) (q (w 0x1e0404284dd0a76 0xde409287a90eae 0x23bc475890f06fe 0x231c2ad8563161a) (w 0x2cde02b88cf0002 0x18445a1c4910e79 0x2cdc5a54b478b9e 0xb74170889d120e))) (q (q (w 0xac01488e305be 0x23cc02c817101be 0xa141c8809685bf 0x14d417c82f7094e) (w 0x1c5c37c86fb0a66 0x232429d8317113b 0xb7c47980df11a2 0x1f8c5694b37920e)) (q (w 0xa408b879d0eca 0x2a2445c4b4f8056 0x2d4614280969513 0x227646888c91139) (w 0x243a5a9c5c70c19 0x1d944308b53164a 0x23ec47784fd107e 0xbfc44e856d0ad2)))) (q (q (q (w 0xbc0158b37169e 0x494479805901be 0x1e543ab87a9024e 0x231c16f82db01e6) (w 0x241c02b81710002 0xb64171879c964b 0xb40158029022e 0x2d3e56c885e966f)) (q (w 0x1dbc3f08ad111bd 0xb401587451172 0x14cc2e18b0d121e 0x14ec2ad88ef09ba) (w 0xbdc18a8b0a95a3 0x21436d8ad106ee 0x17a4167809704ca 0x14cc253840d11fe))) (q (q (w 0x243c26e8abd082a 0x2c3447788fb11d6 0x4342ad85610ac6 0x234446488cf0a76) (w 0x1d6c3c188f301be 0x1d5c3d481250f2e 0xb7c16d80f30f2a 0x402b8171118e)) (q (w 0xa45a5410d964a 0xc3c46f42cf8056 0x19c2167c2cf05bf 0x164167475b882a) (w 0x241a086c10d164a 0x14ec2a78543165a 0x175413581ec9193 0x231c3a0873f0bb2)))))) (q (q (q (q (q (w 0x234602b88cf0002 0xd2a568c5cb0e81 0x19ca585c2b5073a 0x2c963228b0d83fa) (w 0x84447f890311b6 0x21413a86dd0db2 0x49c3d487570f02 0x234439f85d90baa)) (q (w 0xa400088c70e82 0x602b88cf005a 0x202bc3871675 0x1f2c3cd876f1172) (w 0xac08b87a10ed2 0xc9419340018052 0x44878b0b11ce 0x1f8c46f8b3706a6))) (q (q (w 0xa408b879d0eca 0x23ba000c1190056 0x20f438a87071642 0x18d437a476985fe) (w 0x23bc0fe84c911fe 0x1c5437d870705f2 0x237c18582a311b6 0x239c3b4876f1116)) (q (w 0x232400082ff00ae 0x16408680e911c6 0x2102000c0df02e2 0x29943f247a194ca) (w 0x41bb8b388f53 0x43407488e301be 0x1f2e3678a708003 0x241a467c6cf0dd9)))) (q (q (q (w 0x4344648001059e 0x37c3f6400180b2 0x1ea4392405991e6 0xb3e29d8712821b) (w 0x1cf23f6c3190e31 0xc5c44e48d18db6 0x23cc06f8af8921f 0xd4202cc059120e)) (q (w 0x232402c4a658276 0x23261e8842080b3 0x1dac4218b330e25 0x238c15082d50fd2) (w 0xb4015890f11be 0x243e479805901be 0x2be63b2883f09f9 0x13f2585cb07064d))) (q (q (w 0x239a596c02f0056 0x238c18b805715a6 0x210c3b587e91616 0x243c2b488ef165a) (w 0x243e479805901be 0xbfc44e8b4d11c5 0x2b4e17f8714913b 0x236c563867d11fd)) (q (w 0x237c181830b11c6 0x243c44e856f11d6 0x2c6244ec8f301be 0x17142c2490f89ca) (w 0x210c5a24ac789a2 0xac16a87e90ed6 0x15c47382a3005a 0x1324573476b862e))))) (q (q (q (q (w 0x37c3b588de95cf 0x227407488e300b2 0xddc1ac83328ed7 0x2b42585c2f71216) (w 0x1c145854b1986ee 0x237c15187150df6 0x1da4473876f0ffa 0x37c3b582ff00ae)) (q (w 0x3a447180590002 0x1d8c3c44001913a 0x1da642e8763810a 0x226a2e9c5d311fd) (w 0x123c5a1476b95f2 0x1a0434585d28f13 0x1e4c45387b08ba7 0xac1508b028d03))) (q (q (w 0xc3c02c8793805a 0x236a3fec001120e 0x13e418a88ef0ba6 0xb5447386f300ae) (w 0xac3f1883f1582 0xc3c57a802f005a 0x23cc46f87fd11c6 0x37c02c8001120e)) (q (w 0x15c18a8b088ba7 0x1f8c46f8ac111ce 0x37c387889b0eca 0x238c000890700b2) (w 0x204202cc5d301d2 0x2141c18785110a 0x241c16f80588ba7 0x22ec42340018002)))) (q (q (q (w 0xb7e54a851c80b3 0x14723f1c89f1095 0x2b6445547fd9596 0x147242ec7211023) (w 0x19c244ec76f108e 0x446b4af58c8a 0x18cc0ef867295f3 0x2c2656f889a9607)) (q (w 0x2b42585c6b71205 0xfec33c4b3386f2 0x2ce614e83ba966f 0x29c60ae848514e1) (w 0x19c259dc5e50c4d 0xe4c3a54b438826 0x2d2e25c86ea968b 0x2a1a5a6c49d0dd5))) (q (q (w 0x62c1df4a878b5a 0x10bc29c4b5382fe 0x19fc4d54b558a66 0x1a244da4b578cfa) (w 0x2d6e5ab8b599412 0x2d761858049022d 0x1cbc3988371150d 0x2d861b9873296bf)) (q (w 0x1b443678a8700e2 0x1a244764b6396be 0x2d9e24083f696cb 0x2da62b785771449) (w 0x2da4503856d1405 0x2dae20d867096d3 0x121403885b70da5 0x2dbe20e867096db)))))))) (q (q (q (q (q (q (q (w 0x19ca5b8c31505e9 0xdcc5764b738402 0x2dd60fe821a95db 0x2f407e4b77862a) (w 0x1dbc45c8a6c96f3 0x1f2a45cc7251156 0x1c2439987310b76 0x2bb43678b3496f7)) (q (w 0x165259ac70916f6 0x11d41fb4b7b89be 0x229c4124b7d87a6 0x11142208a78904b) (w 0x16142c1811f0246 0x221a5bfc223044e 0x21436f878710b6 0xa36272828c910f))) (q (q (w 0x1c825c0c0d105a5 0x100428e4b838d6e 0x2e1e1a983be970b 0x13da3a8c7530ea1) (w 0x2e26264875381a2 0x1baa5c5c30f0e1d 0x1825c6c0a50146 0x170c2ca47738ee6)) (q (w 0x2c160688b04971f 0x1a8c34f8469088d 0x2e4e15082e69723 0x2125cac0e905d1) (w 0xf945454a7f94fe 0x65c08847578eae 0x1d5645487549517 0x1c8a5cbc2a90de9)))) (q (q (q (w 0x133c53c4b998d6e 0x134c3a84b9b899a 0xefc1b58964973b 0x1c9a4b2c37706f2) (w 0x172c39e4b9f8f42 0x2e8e22f859a9743 0x19d25d2c5a10e65 0x6543084ba78406)) (q (w 0x2eae26484f69753 0x25825d6c31905f1 0xddc3a04baf862e 0x2ece02c87e09763) (w 0xb425dac4c909e9 0xfa427a4bb786a6 0x2ece5d982d29773 0x3a43b788470a41))) (q (q (w 0x3a42904bbb907a 0x2efe02c8898977b 0x18325e0c1d305a9 0x1dbe423876f10be) (w 0x13d216fc2df1755 0x10041f4851d152a 0x22bc44648478992 0x843274bc39092)) (q (w 0x219c3fa464f803e 0x2bdc27b4bc5909e 0x21ce44f887295ef 0x22fc3f8c89f0fe1) (w 0x2f2606882d4978f 0x2125e5c56f0e31 0x20fc5dc4ac39586 0x1d223b2c8610eca))))) (q (q (q (q (w 0x2ca4430483f86ee 0x2f3e408873c979b 0x20443924bd18e42 0x2f560dd824297a7) (w 0xd2a5ebc05910bd 0x1c925ecc6ab0dfe 0xd1c2cd4bdb86b2 0x29ee380845b14f6)) (q (w 0x2e8e010813b1745 0x21925eec4dd14d5 0x2bc4173486590ce 0x2d3e5a7860c95e3) (w 0xb923c1c7830109 0xb9a550c2e71542 0x2b841694bdf978a 0x137429848439086))) (q (q (w 0x2c2658484f495c3 0x25925f0c1f70ce5 0xf024b2c0a30142 0x2841bb8965175e) (w 0xfa427e49658146 0x306060813c975f 0x2f723fbc8170fed 0x227c3cf4bdd8ace)) (q (w 0x21b644f886c8f3f 0x21025f1c2b50e05 0x22c43934841913e 0x2f9e0828baa97cb) (w 0xb421cec39d05f9 0x22143cc4be98546 0x1e6604280ef0f0a 0x2fae01980370a25)))) (q (q (q (w 0x2fb637a8bc30a39 0x1dfa5f7c3d308bd 0x2f0c5de477f914e 0x5542cc4b97972e) (w 0x18d431b8a469787 0x2fce4a4809697e3 0x2fd626e85690a1d 0x2fde15182a113ad)) (q (w 0x15445dcc4cb1771 0x27b44fa89f317f3 0xdc2884bfb93de 0xbcc1034bfd8066) (w 0x19dc3248045050a 0x1d2429487150ce2 0x1c1458d8b5b0e8e 0x19f450c42f39692))) (q (q (w 0x1c1457d82f297ff 0x2d460228b5085e7 0x1312446c88d0de9 0x14f45da4c0188fe) (w 0x16d42db80709807 0x16ec2dc8070980b 0x2e9e3248ba6980f 0x30261c085db0e81)) (q (w 0x218c392814b0c19 0x2a940384c0b9162 0x2dec2c9826102aa 0x303626f85a70e66) (w 0xcca607c20305f9 0xbd2608c2a906f2 0x5545414c1383fa 0x286260ac3510692)))))) (q (q (q (q (q (w 0x130c3754c178cf6 0x306e2688a149833 0x1c6a60ec6c50e15 0x153c4c94c1f8a76) (w 0x4e40c84c219426 0x64c3084c238342 0x5f40a881a4984b 0x30a660b8a1c984f)) (q (w 0xd22615c40d0a69 0x29bc0424c2d847e 0x1b5439e4a6f8962 0x30c62b7871a985f) (w 0x4fa619cc270695 0x243e487853309d2 0x30d645788ad0e45 0x2a16542840f0ce1))) (q (q (w 0x19c261bc0e91325 0x6ec1a44c3987f6 0x6e40ed4c3b837a 0x2cde59b85248373) (w 0x2cda61ec3fb0a49 0x212c2904b378e76 0xdac398484b913e 0x206e454881a987f)) (q (w 0x99e134826705c9 0xefa134c41515e9 0x1d540084c339866 0x31060d183be8eab) (w 0x1492621cb291091 0x3a418182e9178a 0x60c1e04c458542 0x1b9423f86ea988f)))) (q (q (q (w 0x312631286ec88ff 0x312e2ea84d10a39 0x1dee030885b0ef5 0x3136066836105a5) (w 0xe04627c5d10e81 0x9dc13a82e498a3 0x31561b0872498a7 0x21262bc2550485)) (q (w 0x1074254477f8efe 0x316e11b834898b3 0x317636386c900e1 0x29c63988a710e65) (w 0x284a62fc4c10c59 0x5f41a54c6189a2 0x30d661a889a98c7 0x2e0a632c67b1439))) (q (q (w 0x319e44d88af115a 0x1c8435f86bd00c1 0x2143c088a90eea 0x28023bacc550dae) (w 0x1bfc54247818d0a 0x30ce60c8c32950b 0x3112634c47f00e1 0x5441de4c6b8b96)) (q (w 0x21ee457887a98db 0x1f92637c5d51429 0x2a1461947e5913e 0xeec18d8a1d182e) (w 0xa74498896b11e2 0x23c41b48c68950b 0xa74542836712d6 0x189424f8c00950b))))) (q (q (q (q (w 0xa7437286eb0782 0x2bec38d86f70ce2 0x2872619c96b0636 0x28646198c698d0a) (w 0x2a165428a010cfa 0x16f2619c37f0e7d 0x30d43874c7182ba 0x10542b58432986b)) (q (w 0x21fe444887e98e7 0x19e263ac303152d 0x1c1461f4c778c8a 0x76c106821498f3) (w 0x1b9450d86c9155e 0x28841c388f10daa 0x25c5a68a19071a 0x25ac54283890716))) (q (q (w 0x1baa63dc29d1262 0x1ad43904c7d8942 0x22f445788ad0dca 0x1c5437b8c7b0e7e) (w 0xe34510829d06ee 0x22b650c8c65150a 0xf0c538870518c9 0x23c44568a1f06d6)) (q (w 0x22b614e8a1912d6 0x30a2632c6c50e61 0x19e2456c8ad0636 0x2bec6344c29883a) (w 0x127c50086710dee 0x22b414e86eb0972 0x25ac1c4838b012e 0x304a456ca851262)))) (q (q (q (w 0x153c5de4a85856a 0x2df601b8b7c98d3 0x309a5f7c47517dd 0xd40ec4c278142) (w 0x76e01a81da83b3 0xfd21fcc03707f1 0xdc1fb43f5806e 0x826022820887ef)) (q (w 0x772106c0450419 0xcc06e41dd806a 0x81e022820681bb 0x402105c0450415) (w 0x10c08141018086 0x3fe02180fe8207 0x69207ec04301f9 0x10402741a58142))) (q (q (w 0x136020804c809f 0x131206dc03301b5 0x11c21044c5814a 0x108e02384228843) (w 0x109220fc047083d 0x10c5bc4425808e 0x2d9e01b8b6696f3 0x2fd2464c0471191)) (q (w 0x2946004bf58e0e 0x6e612881b8814b 0x12a06ac02b01a9 0x27c258404b8052) (w 0xfb601783ec84a3 0x1022205c03f0815 0xf40f74409807e 0x3be01d80ee83df))))))) (q (q (q (q (q (q (w 0x75a079c03b01e5 0xac06b41d7805a 0x66604d819881af 0x3c2258c6450d65) (w 0xc143c940f18076 0x2dce3248b728f27 0x2c5a600c2b7181d 0x13b45d14b178c7a)) (q (w 0x29c60508a709747 0x2aba0f5c03d03d5 0x1d640084aaf8c9a 0x1d763ae80108eb3) (w 0x182008c7610021 0x1ddc03047618ef2 0x1863be80608eef 0x2123bcc7850109))) (q (q (w 0x1ebc0a740858f0e 0x1df63df81b4829f 0x6d23c2c7bb0369 0x1ef40da47878f72) (w 0x9363ea824c836b 0x9e23d7c7d904f1 0x1f6c13c47b98fae 0xace3ef82b284f3)) (q (w 0x136a238c82f08e1 0x20e426d47bb9076 0x1ef644886f489b7 0x1bd23dfc88b0de9) (w 0x224c37a47d5911e 0x1bd644a86f48faf 0x9320dac8890369 0x222413c424d9112)))) (q (q (q (w 0x1f66433884e84f3 0x11c23edc86710b1 0x205c3d2447190ce 0x1f7e40b88048f4b) (w 0x214a3bec8170ef9 0x22ec3dc48059176 0x1efe45d87be8f73 0x21523ffc8af0ffd)) (q (w 0x22bc3c34817915e 0x20be457888c8f0f 0x1f523c2c89f0f09 0x229c3e647d5913e) (w 0x2036453880c8f9b 0x1f023c6c8a90f19 0x22a43e747c19152 0x209e45488268f9f))) (q (q (w 0x1dc2159c8a90565 0x225c3c74771912e 0x1e5e44b87968f1f 0x20aa3acc8970eb1) (w 0x22143ae482b910a 0x1d8644287608ebb 0x2123bcc8850ef1 0x2054008408590b6)) (q (w 0x18640a80608023 0x92021c0430049 0x104012408f811e 0x11602280248083) (w 0x92023c0470049 0x234012408b8116 0x205648a8024811b 0x9241cc9390049))))) (q (q (q (q (w 0x2474012483b9252 0x214e4a08024909f 0x9242ac9190049 0x24b401248599242) (w 0x219e4a2802490b7 0x92442c9510049 0x24f401248899292 0x22364a680249117)) (q (w 0x92447c9250049 0x24d401248919262 0x6600c8096804b 0x25a00dc01b012d) (w 0x233404b401d803a 0x26401c804a812f 0x13e018804e8097 0x6e2026c0310099))) (q (q (w 0xc402041b9806a 0x205646a88148083 0x228204bc8d5012d 0x23e441c4893870e) (w 0x20ee474883a9073 0x214a427c8dd109d 0x236442a48539202 0x2166470885890ab)) (q (w 0x219a42dc8ed10b5 0x24444424867920a 0x22264848888910b 0x2232445c8fd1115) (w 0x2394447488d921a 0x22464788890911f 0x211a012c8f50049 0x191c5b548478a7e)))) (q (q (q (w 0x1aac12a86b2912b 0x227e0e98ab4912f 0x19e228dc51b05d1 0xbea450c047008a) (w 0x229e15f8043008a 0x29045158549133d 0x222c2a380249153 0x151c2b08994915f)) (q (w 0x233612786ac9177 0x142a48ac0f905ed 0x1aca48cc51102c2 0x247601181c108ba) (w 0x22ec512854f1331 0x265c07489de9177 0x249644f89be9243 0x19c23f9c1b50fe5))) (q (q (w 0x22ec45449298c8e 0x267c2af8a0c9153 0x15844c8492d9482 0x158c4cc4931940e) (w 0x24b649689310aba 0x3fa498cbc505d1 0x192c3814935831a 0x22c302493989c2)) (q (w 0x24c2fe493d811e 0x24430245fd8c02 0x25061bc87408c03 0x21e04480870c09) (w 0x294a044c1890279 0x25044c649458d6e 0x10c29a4949931e 0x225c120494d808e)))))) (q (q (q (q (q (w 0x254604a84a50d66 0x1ab25b5cc5d0d55 0x19e2607c23f18ba 0x60c0d24c7b8402) (w 0x320634389bc98ff 0x268a641c6b713c9 0x3a429249499292 0x321e33d8a26990b)) (q (w 0x1a1c4d98547135d 0x8fc60a4c898e1e 0x25341ec85349917 0x1284253843a991b) (w 0x324611886ae991f 0x28ea649c2a905c9 0x32565228a2f0b8a 0x325e2e385cb1445))) (q (q (w 0x325c51885d51449 0xc8c2c24c95992a 0x326e26885209933 0x3276533878d01a9) (w 0x12640a480ab020a 0x13dc30685850a42 0x27244e384cb0a3a 0x27144e5891f12b6)) (q (w 0x328631d8a68993f 0x182c055848b14d1 0x16142c186390c76 0x205c417886509ee) (w 0x328e44d88a315be 0x1b8c1de83730f95 0x182c30684ab0326 0x1f5432984f4994b)))) (q (q (q (w 0x256465288631082 0x26c415184d111ba 0x26ec4d689a5135e 0x299a652c6871366) (w 0x1a1c4d44ca78336 0x1122652cca51953 0x1efc2c186390c6e 0x2fa423187e1100a)) (q (w 0xef4413835315da 0x18343c4819314ce 0xdec1be82a30c16 0x32645f44cab8e82) (w 0x218c43087e5102e 0x215a64cc7411956 0x161427b8cab9082 0x1edc0cc81430292))) (q (q (w 0x182c30687890ef2 0x12645344cad8996 0x18e431d85850156 0x1f5440b84f70a3a) (w 0x218c43088410fc6 0xdec64c830b195a 0x74c3a0873d06fa 0x662657c2a30996)) (q (w 0x3443a881210f62 0x161430680ab028a 0x13dc658c6390c76 0x21043ea881710ca) (w 0x32bc45f88bd1186 0x28ac4e884cb0546 0x25f451b89fb14aa 0x25fc52089b9128e))))) (q (q (q (q (w 0x329450e89071212 0xd5453c4ca594ba 0x32d66408a569967 0x254c4cc8cad132d) (w 0x3445e04cb7922e 0x18e46504bc1996e 0x20bc24c80c71973 0x74c268851d05aa)) (q (w 0x24bc50a8a131326 0x1cf41718bc112d2 0x26c42688ca29783 0x26b44ab891b135e) (w 0xa8c5608bc11366 0x1cf41be837b193e 0x16456c88650e82 0x228c56f82e3102e))) (q (q (w 0xbfc387889b1132 0x32d464a8a5d194a 0x2b8c5d54ac19952 0xbfc4cf80d105aa) (w 0x25fc4848907195e 0xa8c0e9897d128e 0x32c45d54bc193f6 0x21043ea881710ca)) (q (w 0x2f0445f88bd1186 0x28ac4e884cb0546 0x251c51b89fb14aa 0x28744838a411372) (w 0x297464a8cb51582 0x28542e28a129583 0x17144e34bc1942e 0x1a1c4d84c9f9392)))) (q (q (q (w 0x329634389ae9947 0x20a622487591051 0x2862657c6871349 0x1d2c5604cb18c6a) (w 0x32ee1f584f49583 0x32c1aa87510ee6 0x2fa431c863b01a6 0x2b7c171882f05aa)) (q (w 0x2b544ef4cbd8546 0x32f445e8cbf9282 0x14f44b8893711ee 0x2b4c264870503a6) (w 0x26c451c8a230e0a 0x330664a8a3b1462 0x23cc569cad31979 0x3262661c93312da))) (q (q (w 0xdec18b8cad0616 0x25043a089dd06fa 0x1c146618861117a 0x25bc4b68933144a) (w 0x132c47a8a2f145a 0x444114c9983a6 0xfc2498cad8816 0x112441587b6998b)) (q (w 0x1834245882b8332 0x147402c885f0c16 0x3440658121198a 0x18dc1f483eb01a6) (w 0x160c31a86390c76 0x2afc27a8bab0b0a 0xa8c56f8817105e 0x1d843db4cc78996))))))))) (q (q (q (q (q (q (q (q (w 0x3441aa8cc98332 0x2eac5f4811f08ca 0x2ba43b685850b06 0x1f543eb86f510ae) (w 0x27c0e984cb0546 0xfa40658cac9997 0x18d401f84f51756 0x32ca656c63b0c72)) (q (w 0x2fa408f812308ca 0x20143b685850b06 0x18ec656883d108a 0x74c2658ccb0c72) (w 0x32ce04f848d007e 0x48c0cc868101dd 0x1f52077c16b023e 0x161442b8841195a))) (q (q (w 0x32cc180830b01de 0x18342468af902d6 0x218428e85210c16 0x132c1518cc71092) (w 0x23ec49d8ad28d03 0x1cba659c70512ea 0x2a941ee84830902 0x1ccc63883bc998f)) (q (w 0xae44538cc715da 0xbdc37f8701056e 0x37c4f088a7862e 0x1474290894107f6) (w 0x1c146598849117a 0x291452188fd12ee 0x132c64a8c990d02 0x20bc45e4c7183a6)))) (q (q (q (w 0x2662659c9411933 0x2652663c5430a7a 0x331c5128ccb8aaa 0x2b544d34c7198e2) (w 0x2b4a666c8bd1282 0x2b7c41784f50cb6 0x26bc382853d199a 0x26ec4ab88db1236)) (q (w 0x132c63889b3137a 0x2b4e1518c951982 0x276a638c7970f05 0x25041fd80df114e) (w 0x212445e851d0a42 0x285426888f112d6 0xdcc36648a78e0a 0x33121b9c72f0e66))) (q (q (w 0x12545334cc18d12 0x230c3a0873d06f6 0x1d54660851d0fb2 0x16142c181210246) (w 0x20bc31a86390c76 0x25a447788a7102e 0x229e50a84d1125e 0x229c666c5491325)) (q (w 0x26b450b8a13143e 0xa8c64a8ad31442 0x2b4e56a89be914f 0x334645e8ccf9282) (w 0x334e31a863b1989 0x20bc157867f1989 0x18ec3aa4cd599a6 0xcac24a8a67105e))))) (q (q (q (q (w 0x230c3a0873d06f6 0x48c66a851d0fb2 0x160c1f483e50242 0x2b7c40b84f50b0a) (w 0x1c14265853d19a2 0x256c4e989c9138e 0x26944e588df123e 0x325445389d5138a)) (q (w 0x89435d824c914f 0xf241a982890892 0xf04412877f14fa 0x1ec43d9851f077a) (w 0x1194245819901de 0x2184305860d0326 0x3be08f81211092 0x5ac05881430249))) (q (q (w 0x109c1f582508287 0x215c4208bfb09ea 0x20dc3d681430b0a 0x5ac13b87630ef2) (w 0x18343a0873d091a 0x22f428e85210c16 0x258c493884910c2 0x27d429e89f30996)) (q (w 0x1d643d5414393de 0x5c44178125054a 0x334628e852119a6 0x125413b8ca70249) (w 0x1d0439e860d02da 0x1f6402c88c310be 0xf9406980cb19a2 0x2eac2c28583084e)))) (q (q (q (w 0x2b7c40b8bfb09ea 0x27c4265853d0286 0x249c4b189c113e6 0x27d44f789ff11ce) (w 0x1a7a453cc95114e 0x329e402887916fe 0x229e560874b114d 0x14742c184931959)) (q (w 0x1f8c3ea8817157e 0x132445f88bd1082 0x1a044de4ac18546 0x1a065608741148a) (w 0xfa41f280a919a9 0x2eac28e85210b06 0x21043f1881709ea 0x237c3a088bf117a))) (q (q (w 0x132434089d5134a 0xc2c4cb4681998e 0x14f40e988bd197a 0x25c44d889c90e82) (w 0x28ec51888f7126e 0x330a340c4c90d02 0x74c26588bd1996 0x271c51287410e0a)) (q (w 0x28bc51689af1446 0x1472340cc950d02 0x160c0918cc1199a 0x18d431c863b0b0a) (w 0x22f43f187d5102e 0x1d0426882a3117e 0x285c50a8a13138a 0x1a0451089ad11de)))))) (q (q (q (q (q (w 0x32c6684681992a 0x160c21383e501a6 0x2fec6018bab0b0a 0x22fc56f88170fc6) (w 0x14f43a081430996 0x249c4e089f313e2 0x27d44f789ff11ce 0x1a1c5204143992a)) (q (w 0x2b063438a3691df 0xa8c4174bfb9362 0x335466989a5195b 0x33366528a2a9987) (w 0x2a41e483e91985 0x2afc27b858309ea 0x1a1c50e4cc3902e 0x330c669c9ad19a3))) (q (q (w 0x3334268851d0a42 0x22f442087e317f6 0x297465a8741117e 0x50e64a81430d02) (w 0x26d2340c0d11311 0x1a1c4e84cc38d0e 0x20e266bc9a519ab 0x25cc00e80190036)) (q (w 0x336e34389fa99b3 0x229c1bb87470285 0x1b3457687308287 0xdcc2dd85b9114f) (w 0x2b6c4a089e08b73 0x28fc31b882f117a 0x25dc4e582a30b72 0x1c1c5228a4311fa)))) (q (q (q (w 0x27c04d86108b77 0x1264561840a99bb 0x2b0e01f837b0e7a 0x337e47289610b71) (w 0xc8c0cc830b17d1 0xde466f89e499c3 0x337e31b870715aa 0x24444c385b914a5)) (q (w 0x18dc3838cdf19c7 0x339656a89e899bf 0x337c52c8ce786f2 0x47c6704cdf8e0e) (w 0x1de43db85850c1a 0xfc1bd873d0932 0x1dda670c17719ba 0xc040774ce98f1e))) (q (q (w 0xb5c5f4810505fe 0x16142c1860d0646 0x33740e982a309a2 0x1f6c01f852115f2) (w 0x2fb442f87e10fb2 0x1efc3eb882f0f7a 0x3be15184d119be 0x330266fc6c50e5d)) (q (w 0x16142c18af90246 0x1f8c40b851d0a42 0x18d426888bf117a 0x338a660c63b0c72) (w 0x1c1c31b8cc10e82 0x314c0f087ae99d7 0xa243bf875113d6 0xefc3b982ff062e))))) (q (q (q (q (w 0xcc41a98355077a 0x48c1e48ce316fe 0x64c0b58af9023e 0x160c3a0848d08ca) (w 0x182c30685210b0a 0x22f4400803f19ba 0x217c3ec87db0fde 0x1f5c41787d517da)) (q (w 0x13443838ceb0f7e 0x33043ea41e18546 0x29643d7cad1117e 0xa8c26880ef03c2) (w 0x7862dc89b681df 0x23744ac87070c6e 0x256446e8b3495f3 0x273a077c0ef1376))) (q (q (w 0x257447086370b72 0x33b606f82f699d7 0x2b4e383837915a5 0x37c4df831705ed) (w 0x1f54290829f0552 0x2b4c56888bf0fc6 0x3bc4ea89d319d6 0x2b42077c4d10e0e)) (q (w 0x1c1c67183771982 0x27aa569caf90c6e 0x1c1c4d18bbd15aa 0x330633f8a4c95f3) (w 0x1f6445e874115f1 0xa8c56987d7105e 0x9e2569c37709a2 0x1ddc14586d9044a)))) (q (q (q (w 0xff41ff87590f06 0x15d40ef80e71386 0x273c38b82f91316 0x238438385b9062e) (w 0x256c48f895d11be 0x1614232811f01be 0xac44df85830c16 0x148414f82af0552)) (q (w 0x1f5440b88650a3a 0x22f446088c30fc6 0x26945688ceb117e 0x13443838ad313aa) (w 0xa8c3d7427986ee 0x9e44e989bb14b2 0x13442dd80ef06ee 0x1e42077c707059e))) (q (q (w 0x3a41ab80d70eba 0xb9c5f482d503c6 0x277c1bc830105ca 0x1f5426984d515b6) (w 0x32fc45f87e50fe2 0xa8c2dc8a350c6e 0x25cc4e48a3903a6 0x23dc49b88f91362)) (q (w 0x1c1c27780ef1476 0x250456a89dc81df 0x414083860c84f3 0xd5c3a8878b01ae) (w 0xb9c5f482d503c6 0x27741bc830105ca 0x219426c84d715b6 0x230c3f287f10faa))))))) (q (q (q (q (q (q (w 0x28a431b8279117e 0x28940e982a30b72 0x25bc4998a23138e 0x28bc51689af11e6) (w 0x325438380ef11ea 0x18dc41740ef89de 0x32242dc889b147e 0x28c452084d1061a)) (q (w 0x1c2447e89771366 0x338429042798546 0xa2e02c88650a3a 0x226445182e3102e) (w 0x293c1868c891136 0x1a2456145bb8e82 0x2124430851d19ba 0xdf431c86350dde))) (q (q (w 0xa2c45147af8e82 0x24241868c891132 0xc345db428b8e82 0x284051897f077e) (w 0xb8c40b828b0b72 0xa8c38485bb0f5e 0xddc0e986370dde 0x16e452740a18e82)) (q (w 0x28e384890912fe 0x151c6448add0141 0x28631b80a3061a 0x14742908ce10e81) (w 0x205c02c8ad910ca 0x226c44c88a305c6 0x256446e81e08147 0x28631b87090142)))) (q (q (q (w 0x28d20f0c70919c5 0x28447c89730b72 0x1c2464a863703c2 0xc3464440a184f2) (w 0x25fc4848b3483c3 0x13443df889903c2 0x1bfc17b428b8546 0xbfc1fd80df0ce2)) (q (w 0x32245f68521136a 0x26e44d385470cf6 0x1d044a083770516 0x1f5c3ec87bf1132) (w 0xa8c268882f117a 0x295c0f089bc8517 0x13443df88990516 0xdec53f428b8546))) (q (q (w 0xa2c5fd45bb86fa 0x335c64a82790142 0x74c05140a1999a 0x2964268854703c2) (w 0x274c52a8a2d1376 0x3bc0508a391486 0x17f418e8143192a 0x28e24f84c48143)) (q (w 0xb9a077c8bd0e79 0x1514500414386f2 0x14fc50341e18a7a 0xcc20f0c1e1142e) (w 0x9e6400885716fe 0xa2e45188650c15 0x33923d7c89d1131 0xc5c4ec489d9282))))) (q (q (q (q (w 0xd540e782d09183 0x23e6186870e839f 0x182a4b9c193077d 0x1346474ac3895e) (w 0x25e449f8a7e95a7 0x2ff44bf8b3495f3 0x283426e87090ace 0x1a1c3848b1d0d12)) (q (w 0x1a1c58f8a54976f 0x180a5dbc0a1176e 0x2f74197818d15a6 0x19ec4d589b50ace) (w 0x1c2458e89b90d0a 0x2845db89bb12b2 0x16e638485b895a7 0x1d4a5dbc4d90eb1))) (q (q (w 0x2fee4c487538aaa 0xdec644c4951941 0x1cf40918121079e 0x1efc2c285830e82) (w 0x2fec41e880515b2 0x246c46d89570546 0x26c42e389ad0996 0x1d9c5c5898897f7)) (q (w 0x32863448a00991f 0x20bc26587130ade 0x182c2578776999b 0x264c50080c70eb2) (w 0x32f2670ccdd125e 0x337467080d1122e 0x18e4389853b0ade 0x219445e86ef0c76)))) (q (q (q (w 0xa8c16a8ab71186 0x1f945f4835506ae 0x22f41518ccd117e 0x2ee44c84ab783a6) (w 0x1c5c29d856f1326 0x210455b82ff0616 0x1a245024ab7917e 0x32f6389856f1773)) (q (w 0x333626684cf0ea1 0x32f255bcab71979 0x112255bcab70b8e 0x66430784650916) (w 0x1d5400887b3105a 0x4841e786370c76 0x16142c1811f0246 0x171c3ea8cbd8ea6))) (q (q (w 0x241c4a38a370996 0xa8c55b8ce1943a 0x22f440b88bf1082 0x338255bc8c310ca) (w 0x205c4328ab70e0a 0x22fc45e88c31082 0x2b544ed4ab78546 0x338e382894119c3)) (q (w 0x2b960688ae50ea5 0xbfc57287c51291 0xc2c57249498e2e 0x32dc3b2899099d7) (w 0x252429d856f19d6 0xc8c169476583a6 0x2114402876d0b0a 0xc2c0688753107a)))))) (q (q (q (q (q (w 0x1d924a4c4cb0546 0xc743828ce30996 0x1d041bd837d0546 0x28744a4899e8ecb) (w 0x32fa3b2c7410eca 0x1d963b28a370e0a 0x13f41f48b1b1409 0x34416a87e915d2)) (q (w 0x265c0e985550616 0x28dc38285c70546 0x2adc3b285c7142a 0x205c4328cbc8ecb) (w 0x22f446188410faa 0x242c4a582a3117e 0x268255bc5c70996 0x171c55b87411292))) (q (q (w 0x1d963b28a1f1472 0x73a4a4c68717f5 0x25243b241cf8546 0x1d9656980a117f6) (w 0xa8c0e98ceb1345 0x28ec51084cb137a 0x26623b2cad30eca 0x3444cc49498616)) (q (w 0x74c4a482a305aa 0x34416784f6956f 0x2adc3f48ae91332 0x231255bc9b30e0a) (w 0x2adc5214bfb8fbe 0x1d9450b8a310996 0x1d944d988ef15a6 0x48c24588288ecb)))) (q (q (q (w 0x16142c1860b07d6 0x13d431c863b0c6e 0x21043ea881710ca 0x132c45f88bd1186) (w 0x160c31c8c889053 0x13d441e88050f7e 0x262c4e180c907d2 0x26fc18b87170ade)) (q (w 0x250439e837d06f6 0x247c46f88290e82 0x20a626585c712b6 0x1d4455bc83104a1) (w 0xf941f583e90916 0x219427a85830c16 0x22f44618841102e 0xac415784cb117e))) (q (q (w 0x13d41f489c29913 0x1c5c420856f196f 0xcac2c2831710ae 0xaa44df8c890e82) (w 0x171c48f88df1052 0x2b6466748298996 0x171c41484f7107a 0x27144e589c90996)) (q (w 0x335438282cf0e0a 0x1d944ea89a513a6 0x2cfa050c0a115a6 0xbfc03882d312ca) (w 0x1c5c062815f0906 0x2fac2b48bf50a16 0x1d9613083530e0a 0xfd403883d31785))))) (q (q (q (q (w 0x143c28985750906 0x137c38285a717d6 0x2e4044482984c2 0x57c0388aa50b32) (w 0x137c5f58c0d1052 0x169c399872f04c2 0x2fec19940898e0a 0x2dec4b2811915a2)) (q (w 0x1ccc1a9896f010e 0x2fba043c7050b4e 0x296c5c74829894a 0x18c0438bf50eca) (w 0x1ccc39782610112 0xa8c18e84df0b4e 0x1b3439840638e0a 0x16ac2d688a6810f))) (q (q (w 0x25ac5b146cd86e6 0x264a3b2c70511e2 0x9c40f648a78616 0x18e031876492d7) (w 0x18c4c380891441 0xb9c6724063863a 0x268438382a3020a 0xef418b89e88ecb)) (q (w 0x64c3b2837706f2 0x2fa416a83530c1a 0x230c3f287f110ca 0xb3c0e982a3117e) (w 0x22744dd8a1f0e0e 0x26823b2ca1f0e0e 0x1d964dd87650616 0x1d942e58b1d1459)))) (q (q (q (w 0x18c50f8a590e0e 0x25645b140638142 0x1c242d384df17d6 0x22760e98be88ecb) (w 0x169c5f5897f16c5 0x1d9434384df0e12 0x25be34389ac8ecb 0x228400c8b530185)) (q (w 0x116c1278231046a 0x1aac356859108b2 0x1be437b8729150e 0x1d9466945918df6) (w 0x296e3438a548ecb 0x5141994ad39376 0x640224b3f85a6 0x60c1df4b8f803a))) (q (q (w 0x18c3b28ad29787 0x34c16940638142 0x1f523b2c2a306ae 0x1c145b14bfb8992) (w 0x322646e8959181b 0x148265ec6c5136d 0x8d43564cbf8992 0x19043ea42358c9a)) (q (w 0x15bc21e4cd3899a 0x3374664860c99ab 0x1c1446c8b6299c7 0x2272677c2d501a2) (w 0x5c4173489d86a6 0x33ce18b898c99e3 0x239267ac6371451 0x1f946774cf795aa)))))))) (q (q (q (q (q (q (q (w 0x2d8a677c2a3117e 0x33bc4a0870519ee 0x2c6c5b24cef971a 0x2e343828c0d11ea) (w 0x32240e98cef0b96 0x33be38287149913 0x1c3a644cc8905fe 0x1e243054cf98aa6)) (q (w 0x33f63d8877f19f7 0x33fe199896b0661 0xb9c6298c7101e1 0x3406343899e98e3) (w 0xf8e26683e309e9 0x340e26780cb15ed 0x1e0c3b983e30eb2 0x17442e7837b0efe))) (q (q (w 0x2b6456f873d0e7e 0x226c17187651132 0x2a1a682c5530e1e 0x256646e89590536) (w 0x1dfc3b983eb09f9 0x341c36b8cbc9a0f 0xd4c1df89590e6a 0x64c0cc80d105a6)) (q (w 0xdf41bd860d19fa 0x2b7c151874106ee 0x228c432889915b2 0x73468282e30eca) (w 0x154c387889b03aa 0x25664ab88db1236 0x13f466683eb0ee5 0x1c3c44d8adf15ee)))) (q (q (q (w 0x32f41668cfe997b 0x1d943ff82a31a06 0x734387889b05c6 0x33f61388336859b) (w 0x17442e7873b0599 0x7540e68d0512b2 0x246c46d89570b02 0x1a0416a42cd8aa6)) (q (w 0x1c3c44d82e3059a 0xb3615189b90aa6 0x1eb43c1812719f9 0x267a3aec75d0eb2) (w 0x33f616a895981a2 0x33fe15188bf0fca 0x33f2681c6891419 0x6d43ae4cfd8546))) (q (q (w 0x2a2c683827104ea 0x1bbc26684cf133e 0x256429c84f701be 0x160433f8a49082a) (w 0x25f44a389070546 0x1f845668a2b09ca 0x2ba43448a0d0f46 0x6d667e87e70fd2)) (q (w 0x2a1c19981190b29 0x2b340da824506aa 0x24241518cfd0fc2 0x174451584e512fe) (w 0x1cfc56885c30b9e 0x6d60e98cff0e82 0x6d43aec555133d 0x133c0798110836b))))) (q (q (q (q (w 0x1e5c6838ceb032e 0x1cd2079c0d10f06 0x293c2298aed0d8a 0x164c08c83350446) (w 0x9141aa8a870b2a 0x2ba43d1899f01e6 0x33f43f087e9159a 0x173c2e58a2b09ca)) (q (w 0x242448382a30b86 0x3ce4be894712fe 0x942111c637149d 0x341c344860b00ba) (w 0x1efa3cbc77f1062 0xcd2329c4f90ca6 0x133c09387590442 0x16c1aa8653099a))) (q (q (w 0x241c15189590f2e 0x251c533819b0f06 0x2ba44328acd12fa 0x160467e87e10fd2) (w 0x1642329c1d301e6 0x2bb439a85ad01ba 0x1b1432286ab08a6 0x1b5c5248a4f16c6)) (q (w 0x3cc39e865311a2 0x24240e984ef19fe 0xde41bd875d12fe 0xb3434381b506fa) (w 0xfa427c40f39912 0x80c20e8b8e836b 0xc34185899e859b 0x194e0798c890b23)))) (q (q (q (w 0x26223cbc6851355 0x194c4dc8959861e 0x2d8a079cc8901e6 0x194e38289871222) (w 0x1f7616a86370fb9 0x26f4343865314ad 0x261e2648a2e8ca7 0x18c05080f30ca5)) (q (w 0x1d0406f8b1281e7 0x194e3f788bd05ce 0x19cc545c1bb0481 0x1d641f187729627) (w 0x78c644c77f0f06 0xb9c1728c5301c2 0x17442e78ad513d2 0x252c67387410e7e))) (q (q (w 0xd5c2aa890b1302 0x1f8456c8a7306aa 0xa8c16a87e915d2 0xef2673c30b01a2) (w 0xc5c2e78789184a 0xde41bd89e91a0e 0x26044a5837706fa 0x1d6c5074c259216)) (q (w 0x9d452582110092 0x173c68386dd04d6 0x1d0439f8a2d0ba2 0x339c37b8c2515a2) (w 0x1fac56c8ae910ca 0xb543f387e10fd2 0x242c4c0894b0546 0xd4c068830b0aaa)))))) (q (q (q (q (q (w 0x9ae0e9835506ae 0x80c0c684a5171d 0x55452585990b2a 0x9f41ba867f02c6) (w 0x64c1de83c104b2 0xbd417b80df0222 0xc5c56a86f90df6 0xc741bb837913d2)) (q (w 0x1f9e1858983121a 0x65c09384cf19d5 0x15bc29947eb82ea 0x2d740888a0f01be) (w 0x1394533819b0fd6 0x9c451685c30b9e 0x2b443a0873f02ea 0x252c3f383330662))) (q (q (w 0x2b6456685551302 0xb4c3f487a30fc2 0x16043438a5504d6 0x9ae06882a30616) (w 0x1f9e26684cf0ea9 0x29644d081d304d5 0x28403180f31376 0x23f460688ee80c7)) (q (w 0x18c52189b312ee 0x172c65f40638142 0x9ae31d8ab281e7 0x3243b983e30ea9) (w 0x23845b143e3819e 0x273a3f5c70512ba 0x1fac4e848ef8c6e 0x28403189d3195e)))) (q (q (q (w 0x2862e78cfa80c7 0x33e44cf47eb9912 0xa8c1ac82d301a2 0x2f6c45887670fca) (w 0xdd40a08198921b 0xf043bf82590f62 0x182c0c98491077a 0x24321bac60d0e7a)) (q (w 0x2ca45ed44918b22 0x26624c1c89b121b 0xc344c1870f0ab6 0x22c2248c4911482) (w 0x26e42a98bdb191e 0x1faa248c4911366 0x227a559c953122e 0x2f6c4588c0d8fca))) (q (q (w 0x172c6188994984b 0x264406981990c1a 0x1ec40e9868905ae 0x2844a989170efe) (w 0xdec1be82a306b2 0x22ac56c88b10fca 0xbfc5ed88b510ca 0xbfc60f8c250616)) (q (w 0x1a0416947b1984a 0x7343f34c8f8546 0xc4c068875305ae 0x2843bf8a670ff2) (w 0x236c4ab870d0546 0x15544c44ce79236 0x21943d88c8f19ce 0x22d442087e515b2))))) (q (q (q (q (w 0xd645ed88b11156 0x1ec61bd837906fa 0x323e2ec87fd11a1 0x2d0224cc4990a39) (w 0x22dc5ed4b418bb2 0x34445bc2d30eda 0x252415183591332 0x18c24887b11366)) (q (w 0x72406587ea8923 0x73c169894712fa 0xd6467c8be90eca 0x2b643b387e50546) (w 0x2cb445a88651156 0x1ec65ed88b11082 0x1fae26780cb09ed 0xb5c27b81c90fcd))) (q (q (w 0x1fac673c12701a6 0x251c4be8a670336 0xd6459687b1061a 0x22c43f288410546) (w 0x32c09347b197b6 0x33ae151876505a6 0x16043d885530eb9 0x26e44ac8cf88ebb)) (q (w 0x2f6c45887670eba 0x2aca3aec5cf0ba2 0x73c16981c901a2 0x1f941518be90eca) (w 0x1d042e8873f04e2 0x339a3d8c8410fd6 0x2ace3bc8a670f5a 0x2aca673c0d305ad)))) (q (q (q (w 0x1ec41858953122e 0x9c43f285810546 0x1d042e785d10e7e 0x1f9a3d8c8410fd6) (w 0x34c16b84f70356 0x1de453387ad024e 0x1fac3d889571236 0x1f944208581165a)) (q (w 0xccc45a88651162 0xa8c566833104e2 0x173c2e8873f06b2 0x2f6c4558ad90e82) (w 0x8ae34d822a8f63 0x13c43d687d50fa2 0x73c1698ceb0392 0x9c43f282a317d2))) (q (q (w 0x73e17f871a8393 0x22c42c083590392 0x73c67541c98a76 0x255c48d87790f5a) (w 0x1d743d8853b0392 0x1d0413885d10b9e 0x2b6419983310e7e 0x22c445587e5159a)) (q (w 0x1604151835917b6 0x2b3467583328393 0xa8c45888ab0fca 0x13c656787e0839f) (w 0x1de43d681cf17b5 0x243445e41cf86b2 0x25240e78b0f0d37 0x26cc4ba893b0b02))))))) (q (q (q (q (q (w 0x1d766068800839f 0xa8c1ac82710662 0x1ec434d873e8f63 0x73e4d981cf1292) (w 0xd640ba875d0665 0x303445f475d8546 0x25243ae87410fa3 0x12440e489b3039e)) (q (w 0x5b430641c980c6 0x124618589a2839f 0x7243aec9bd184a 0x3c26d41c980c6) (w 0x1a1c4a3400f8016 0x1fa43d181129567 0x3036343897c959f 0x2652675c4530989))) (q (q (w 0x1c1c38b4cfb8ad2 0x1b545244cfd862e 0x341614d86ec99ff 0x342603185911849) (w 0x342e53e80a114cd 0x343605484d50a41 0xdd2687c8a71849 0x22ac45a8ad910ca)) (q (w 0x33ec4a985cb17b6 0xddc38f831d0f8a 0x1c1c48b837b06fa 0xde418582ff131a) (w 0x1c7629d871c9a23 0x342468787071a22 0x7240318c2505fe 0x260e4c1870e9a13)))) (q (q (q (w 0x343e4ac89890ac2 0x269c6878adb1371 0x18c1bc8d09135a 0x33a406b4d098392) (w 0x1cfc063896a99d3 0x2b6416983330662 0x22c445587e5159a 0x1744151835917b6)) (q (w 0x1ea46264d0f8b9e 0x1d044c98d0f18aa 0x25a42c082a30fa2 0x2b3459f47d1925e) (w 0x315445888ab0fca 0x1f4645387d0967f 0x2e2a453c79311c5 0xd6459f48e38ac2))) (q (q (w 0x33ec38b4b3f8546 0x33ee2e5899f0e0e 0x1d02687c01b1111 0xc2c67d8d118d36) (w 0x1f4461282ff061a 0x1cfc055896a8fa3 0x2b6416983330662 0x22c445587e5159a)) (q (w 0xd642e885cf17b6 0x2cfc48d89570546 0x2c9c4dc496b9a22 0xbfc2e589af12b2) (w 0x344e00d884e967f 0x26b44b58b3f1a21 0x16040318d090fa2 0x2b6c52047d18392))))) (q (q (w 0xde44f08a170d0e 0x1ec40ba81ec92d7 0x1d0458781450156 0x2b6416983330e7e) (w 0x22c445587e5159a 0x24ec151835917b6 0x26cc4b5894912ea 0x7242c080630fa2)) (w 0x393 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(7,14757800630218742456355),(8,15089733908562725355524),(12,927837191354343568),(13,927837191689978000),(14,927848737300267152),(18,963876983758012502),(32,106663500726409),(33,873787398286360708),(34,873790147803627652),(35,896322989347455108),(37,145140367032329),(38,11275468937),(39,13422952585),(43,102816686727318),(44,3383639),(48,15089778950057228369924),(49,1144037461929721915),(66,14942214005766452543494),(67,76473561160182542556594308),(68,9335174018015067324560),(69,873787398823231620),(70,873794545850138756),(71,932351786366419076),(75,113261375897733),(80,14094897809208430493775),(81,1008921229187940551),(82,1067476271016558792),(96,837767947586076827),(106,10182836931263069331474),(107,10182981046451145187346),(109,10470203538),(110,14228357269),(119,228706942304350),(120,10256777031044749778962),(121,103367843486943064869216278),(126,100066162565266),(127,117658348609682),(128,117659959222418),(129,117659959279767),(134,20737663036),(161,93696436758871651297673238),(167,15495535255487798001684),(204,1297054836638056472),(205,3219739),(210,123156108132508),(218,12544182333624451407892),(220,1400997),(228,76775054673254660367147061),(231,12986944728738331877407),(235,10773132750418941878306),(236,11275640994),(237,11544076450),(238,11544101029),(240,1008922878186037335),(245,2089281327771555914135819929124868),(247,10847144907794660253730),(248,17114579103),(259,819750800968704162),(260,1035923583082487970),(261,1035927981531660455),(262,1035927981531652258),(273,136355146301539),(277,90069069184355891866329122),(282,129758144077987),(294,128452353101016640017219620),(296,1513254010252525640),(307,11437233557518980358191),(308,129208120172745),(309,1769969080590188548),(316,4683302148164747874172463977097869418901323780),(325,1697910392141578320),(326,1058466323385409690),(345,118779101842672837326028818),(358,4685768992811240399326955795775620),(359,16712106073),(367,28413003779760660815593492),(369,3416373),(377,140204713124055),(403,169328549183493),(407,1040449725718405270),(441,9335151508813492912260),(442,2341916607134934112175321778474924226692325192496146677766),(462,9408681751339450286230),(497,4382624606238703627174215860396850762869686276),(502,11953868503918762827842),(506,112163609419970),(507,116561924366530),(508,116561924391109),(516,12027664488512367419458),(517,12027736546106405347394),(527,963883583378350274),(528,1035941177416278210),(529,1035945575462789314),(530,1035945575865442498),(568,15827792847988184399940),(575,1679536),(584,1143983578410295337),(588,103367253177621907281428559),(600,129208120066218),(610,1008921229322191048),(621,120895902762751938202714130),(632,11400367093718708535338),(653,767549121555991691221352726566),(712,136343267483689),(732,1139539912636366980),(733,21103076649220553042591711637287256068),(745,193137688850243785514731831302),(766,1144037465621479638),(768,9371954918370892693679),(807,128658297348243),(809,8438017250203577189429330403844146),(832,756651470199521301),(845,210564865810485),(870,9335151508813425803396),(890,237501088940082),(910,136905573728345),(936,14351864145614343290884),(937,12544222866021097578521),(938,14499438098204019703812),(939,118780098034396914232901636),(940,14647012050793696116740),(941,127008761372873),(942,9371702663459472105525),(943,16711950549),(944,14794631044877875544068),(945,15089787958356128956422),(946,11363577187812761837597),(947,3449209),(948,12949965645805820968966),(949,1697905443735109652),(950,3547445),(951,1544788004810981408),(952,3252489),(953,14315015698961427202052),(954,517250301749835605489713145393023891324932),(955,14610163604140780027908),(956,14794640053176776130566),(957,14942204997467551956996),(958,130869835760325128897200163),(959,14351918195407746891782),(960,116561655308372),(961,14610172612439680614406),(962,127243058301481241373081635),(963,126034132481866612198375459),(964,210015244394575),(966,3219733),(967,3252501),(969,544983937114873861),(971,109962438058024),(972,1582161660512826952449269436645382),(975,3449113),(976,3121493),(977,3514649),(978,3547417),(979,3186971),(980,3121461),(983,13909268418326325510214),(988,124825649438156246720266278),(989,123313754401981196552126482),(990,233103042428978),(991,227055728476210),(992,3219749),(994,136905573990583),(995,16711614643),(997,1139541008322789508),(998,3186987),(999,3219755),(1002,231453774987314),(1003,235302065684530),(1004,3514711),(1005,3514715),(1006,32341791192950138336477204),(1007,3547451),(1009,3449175),(1010,3449141),(1011,14499523693536048365572),(1013,1531272257522278419),(1014,1121530462130856105),(1016,3449143),(1017,93997598262078939068661795),(1019,3547447),(1022,14130629347210840129606),(1023,3416379),(1026,3383643),(1030,3187007),(1032,3137917),(1034,106663500726417),(1035,3416411),(1036,2711877),(1037,3219781),(1040,3252551),(1042,3187019),(1043,3219787),(1044,128657827389637),(1045,2150128559605563465806023013662744),(1047,229254751731762),(1052,981891382267494490),(1053,873800593164091450),(1055,2089023),(1056,3449173),(1057,12580949705037439189012),(1059,463922444504834121),(1061,15532581896812766052374),(1063,873790697559441448),(1065,1035934577795940454),(1066,106663500726296),(1068,106663500726324),(1069,900826588974825544),(1070,25703719020),(1074,3514721),(1075,1053948976305422442),(1077,3416421),(1078,3449189),(1079,3481957),(1081,3449191),(1082,3481959),(1084,3383659),(1085,3416427),(1087,3481963),(1090,1144020968852832382),(1091,274854729019061305799199555590),(1092,1116999371088609400),(1093,1008912980031717472),(1094,1135013769598091388),(1095,873798394140835894),(1096,954869784503271508),(1097,139100771770522),(1098,15503909059),(1099,129207784521901),(1102,11364045562174008369193),(1103,11363757331797856657449),(1104,8523413682233099305092),(1107,819721658540924933),(1108,136354475982937),(1110,116560783286356),(1111,67707741978670179422249049),(1115,37781145737989174753378324),(1116,4686036005152813965367),(1117,123159664599129),(1120,1121506270793760822),(1124,1035941177416278213),(1126,1062978719843754157),(1127,139102181236912),(1128,1720444883556876367),(1137,1693419986854780953),(1143,15704285236),(1148,1693419986250801193),(1158,229256563482677),(1159,557140121031371536258101895318),(1162,7932955736791659724947),(1164,9002984002601856041117),(1166,71032730812578762887422115),(1168,981884780365406231),(1170,93094003288151669502033961),(1172,15503769795),(1174,136354475868249),(1176,12654718666383810674710),(1178,122609909031058),(1180,1099007515990450354),(1182,628941248031083332740756684932),(1184,1720444882952609847),(1186,1144042956669296749),(1190,65289927305004255789858948),(1192,8670987650768714547362),(1196,756671261677363240),(1202,1139547604654219327),(1207,116559507824724),(1209,104466222546977),(1217,4612231002364771237941),(1219,1144031961552691283),(1325,138555109113897),(1326,1117015867253227609),(1327,1040440377856123049),(1328,8523413693780588945577),(1329,129758144274627),(1330,8080529691030267969683),(1331,14462598659850004201478),(1332,1582191371073917402547305542893572),(1333,8523395679932775022793),(1334,1720444884026351671),(1335,200569863221943473470368251910),(1336,1139544858761109636),(1337,3383607),(1338,3088695),(1339,12629004730223369785420599748915675140),(1340,1541626551262151142884897198227460),(1341,71335294326897291684176051),(1342,14499483139698522718212),(1343,1582216129875072045039775274549252),(1344,68311356266199657768845475),(1345,71032730681954579262865540),(1346,8523251548799699968169),(1347,9335047917222749143172),(1348,3137877),(1349,837765199746654375),(1350,1099007517198532786),(1351,15384854804241291034644),(1352,9335115455275315191962),(1353,139103993348298),(1354,2810197),(1355,93694961032856553415655449),(1356,1008898681950609445),(1357,846779546229530778),(1358,8191345281055680061587),(1359,123151745458197),(1360,3456755716564354659121853792878012350811127812),(1361,3088693),(1362,139104597156043),(1363,17114292399),(1364,1630363545428901930),(1365,3121515),(1366,1630371791967707210),(1367,129206173786275),(1368,1121518367436087446),(1369,16643334151),(1370,11363757331797856657444),(1371,1747441190875791432),(1372,9187518998432269516950),(1373,136905574064343),(1374,968391031363518614),(1375,1531273906991308805),(1376,136354072313897),(1377,12986944728738331992137),(1378,1040455773166575782),(1379,1558298803491758106),(1380,16711606451),(1381,3137879),(1382,3383611),(1383,93392766444402401131790344),(1384,1720444883154165822),(1385,138555109474428),(1386,16712106167),(1387,16980582583),(1388,3383679),(1389,16711852215),(1390,3137913),(1391,3416405),(1392,999917878962200774),(1393,2793781),(1394,240186060320548843008305692697),(1395,1785067472380365329710804568932372),(1396,3514709),(1397,210564597612600),(1398,1139522868595523716),(1399,127008023060646),(1400,36573252949553472329891862),(1401,228706539470904),(1402,15772475590),(1403,4464508429339667660820),(1404,4665206772184756009858194104090628),(1405,16712106153),(1406,8670969634171383210138),(1407,136900540416136),(1408,27985420348),(1409,15502958631),(1410,102761941686060354120359961),(1411,3691405317),(1412,1697905443735224388),(1413,128651249950725),(1414,127008761110697),(1415,210015244378174),(1416,1013431976446206112),(1417,8523413677835858313387),(1418,1720444883154198590),(1419,13208440772759499882534),(1420,1720480069539602519),(1421,136905573982409),(1422,136905573982421),(1423,16711868629),(1424,1531272257656758277),(1425,1121500773169422486),(1426,129208119910569),(1427,136903627808952),(1428,3416445),(1429,16711876821),(1430,186922882998277),(1431,3121529),(1432,1121530462735081656),(1433,14093884482798926389303),(1434,139102516281476),(1435,56829182616022669966984517672401100822),(1436,104466222612649),(1437,8302025743849005646031),(1438,38387859321727862213951544),(1440,115465033918149040544563279),(1441,127008761307337),(1442,17114579127),(1443,115465402853035462605004832),(1444,16980582616),(1445,13893181616),(1446,13893198000),(1447,1724931989905801248),(1448,927846537807249552),(1449,103365905473687),(1450,8191322758109673889942),(1451,13423149159),(1452,126457260343398),(1453,15436677288),(1454,693273021061307823869334331412),(1455,9335151509363181617284),(1456,139104597278877),(1457,1139544860841345156),(1458,13422862377),(1459,121510263562434),(1460,1121515610670022728),(1461,8670987639220419559556),(1462,71637488901824698408632452),(1463,127008761372879),(1464,855784546461098150),(1465,15503581347),(1466,8523224525002375504008),(1467,1040432131049070728),(1468,100067571908759),(1469,999920078253891738),(1470,14228742341),(1471,57491281268285435705404506314727538692),(1472,93090424327065744601137177),(1473,25502392427),(1474,103366958029716727928602697),(1475,104465417109565),(1476,12544182334724164198425),(1477,1693419986250801177),(1478,145),(1479,62266099929281262238433412),(1480,7343049350197241128486661276581930),(1481,11437260579666835972118),(1482,93694961005834405559975961),(1483,242664660703714292890232872985),(1484,208915598762044),(1485,1724210337328127398455371941068804),(1486,117571246064808974679588868),(1487,187475122028604),(1488,1720444884026662999),(1489,70730351788226115544768659),(1490,1139544861244612796),(1491,127006882062499),(1492,106389051217824415880568857),(1493,1531272257656758292),(1494,9187302805307043135638),(1495,1531272257522442260),(1496,210019539738718),(1497,12654736681332277395476),(1498,1531272257656758340),(1499,119989245278008415965200388),(1500,119860189937705),(1501,103064394506397596007194649),(1502,103366625961301253300871193),(1503,3088727),(1504,8265123247402617921620),(1505,1004407183126167711),(1506,2810167),(1507,3137847),(1508,93090424309049696622772249),(1509,1121530462063894712),(1510,3121505),(1511,209465488818270),(1512,572025879535648862),(1513,25703718972),(1514,1053937981860438183),(1515,2892119),(1516,71335294236809355748401306),(1517,208915598368821),(1518,1040453574143418569),(1519,12654745688531666354198),(1520,127008760996003),(1521,1099002567986733239),(1522,230905831325756),(1523,102761941686060351771320343),(1524,11363464597822077575204),(1525,1098999269653364869),(1526,29622150964808873643917362),(1527,128656686538949),(1528,15705358435),(1529,9150512897751291920504),(1530,1121517267924459668),(1531,102266795630643),(1532,1531277205727518793),(1533,1896069325031907378),(1534,1098997070630109317),(1535,126458064961609),(1536,1040435979809480854),(1537,1531277205459083332),(1538,9335065932720770252932),(1539,9335047913924214259844),(1540,1720444882482815007),(1541,15495828025202067570717),(1542,16643334161),(1543,71032730672943531717427332),(1544,11585127268431583174682),(1545,8523251547150365376681),(1546,581900129783541974758851739780),(1547,126458065264724),(1548,15101141168),(1549,981901272838471763),(1550,1117027413669011668),(1551,16711614553),(1552,963886876610732116),(1553,68010268694084402667577494),(1554,562982392772861993),(1555,15033704603),(1556,1040455773166624934),(1557,7969961829224622350486),(1558,8670825501939333480611),(1559,1720444883825385566),(1560,136903627710648),(1561,1720444884026318895),(1562,4612231013361833705528),(1563,954810955395948567),(1564,15503999047),(1565,855787295844130979),(1566,12618469214426132832278),(1567,139104597409979),(1568,1013414382380908701),(1569,3121495),(1570,232759326963731764562383650841),(1571,1004407182857732255),(1572,1062973221681627297),(1573,12618144953603694714950),(1574,93091900048575593386844185),(1575,1720444883153960991),(1576,1720444883153903647),(1577,11437481256048577101871),(1578,208915598319645),(1579,1067481766225600674),(1580,8523395679382549422282),(1581,8670825501939333480621),(1582,1067482314773233796),(1583,1013431976714674336),(1584,963886874597425235),(1585,7010609527555859161247),(1586,139104597401788),(1587,25301065835),(1588,103367622112502831380881433),(1589,2576106206630961587887512691720217),(1590,855787295642722459),(1591,8043735249083731468372),(1592,28317832031714857941190544562782150670487830790150),(1593,8523409190181431484612),(1594,93694961032856003525623833),(1595,129208120033446),(1596,139104932954299),(1597,1040455772025512099),(1598,14966972592),(1599,123160268906652),(1600,139649252049017),(1601,1053942376752324662),(1602,103366625961301252495564825),(1603,126458199482454),(1604,31057891141779388018424301542543539786455239933956),(1605,581900129783541974758381977732),(1606,562090067762867631467000905860),(1607,38387195198408261932539974),(1608,1062978718233125037),(1609,11437260581316170539046),(1610,1144037465285902431),(1611,981902375034560607),(1612,210563054059570),(1613,12617996334815991488534),(1614,12961027758101871238702025169201922054),(1615,981902373021278260),(1616,116561655005225),(1617,119858042708058),(1618,117659019452502),(1619,4605253625684767295239665535438140985753780228),(1620,102265856663610),(1621,2842965),(1622,1878054926186668085),(1623,11275280436),(1624,126458065084500),(1625,38387010757986372278476850),(1626,139654621102206),(1627,12544686738432185745460),(1628,245135703529223352365711671300),(1629,1531272257522516045),(1630,164711288821831329285105720970662887079940),(1631,12617996333166656921622),(1632,139653412798505),(1633,126455112474726),(1634,252562438029986288850331385860),(1635,123151275712597),(1636,188180185373013794954013704196),(1637,963823652544626773),(1638,14351949740946371952644),(1639,115461603350693927916625972),(1640,136353669611561),(1641,1896074272699867186),(1642,9187446936989941137544),(1643,16644374580),(1644,981897980142665818),(1645,136351924568105),(1646,1585320401457315857),(1647,139104597401820),(1648,1121530461861609526),(1649,58487999441027179177584921140598603780),(1650,1135044011670601782),(1651,93090424327064095132254237),(1652,1703910586891928834940339568640004),(1653,71032657030107717078442184),(1654,855785096552529943),(1655,16980582584),(1656,93694038668630720082337819),(1657,136901613240344),(1658,128657222557782),(1659,136905573310518),(1660,1693419986855043128),(1661,64382088868321258552156184),(1662,136903694917815),(1663,9150620958301275152491),(1664,16643334168),(1665,136352864600105),(1666,15839396013),(1667,3791246477267991701467810099309557759476809732),(1669,34897276695309809632111743123459251721102380023812),(1670,12617996333166656397331),(1671,614080526323379183558149144696),(1672,4686035996356855160885),(1673,510089935508051612032952303656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2268531,get4 s2268531 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2268531 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f40f6cc2500c5 0x2c409347b18392 0x12443d847d182e2 0x29a20e4c1c9137a) (w 0x42248c495079e 0x112441680611226 0x244e2e38d108f63 0x1c3c4a4c5611311)) (q (w 0x6bc248496b9366 0x132c06587d50b06 0x26bc0828c9a8923 0x262429d85690c1a) (w 0x12444d687070e2e 0x1cf44b589b9062e 0x2b644328be905a6 0x1f943f18767100a))) (q (q (w 0x22c445588b5134e 0x2f6c1be837906f6 0x246c4d885c71226 0x7b44d9895711b6) (w 0x724151806306b2 0x664232860e83db 0x1de441687b70892 0x1a641e7811f0ec6)) (q (w 0x160c2c2873d092a 0x1f544028ad910ca 0x2f6c45888ab116a 0x251c4be84cb0b8e) (w 0xdf41518a1d146e 0x11ac415449186f6 0x307c27a860d0c16 0x125434c83cf023e)))) (q (q (q (w 0x132c3ea85830b0a 0x171c420837d0546 0x24bc60f83749057 0x171c39e882b12d2) (w 0x201456c8865132e 0x2f6c45888ab116a 0xddc18e871f0922 0x7b2248c37b06fa)) (q (w 0x33741ba45918b22 0xdf41bb871f063a 0x21944558ad906f6 0x245c38e8bdb116a) (w 0x124467d85910e0e 0xc3417f81c900c6 0xc2c4cc81ed0616 0x244c4cb449183da))) (q (q (w 0x18c18584911332 0xc4a248c1ed0392 0x12542a9877f0ff2 0x132c3a9858306ea) (w 0xdd62e3873d05fe 0x18344d781091935 0x262438b853b0ad2 0x26b44ac89b90e0e)) (q (w 0x201456c886506ea 0x22ac45a88410fc6 0xdf41bc837b1162 0x171c4898bdb06ee) (w 0x26cc4ab891b1362 0x1c7c0f682ff0922 0x4260e4831d00c6 0x1d720e4c547145d))))) (q (q (q (q (w 0x29f2084c0630212 0xdec1baca670d82 0x256c48f88df06fa 0x164613489cc8923) (w 0x273c4e18a670dba 0x1b0435b868914fa 0x1c764ad891f11be 0x1b8c5b7875b19d5)) (q (w 0x174438e475d8d56 0x2b4439f8741138e 0x2841ad835d0922 0x2b6443287250e42) (w 0x226c44c88a31652 0x12464e58cf90aa6 0x1ab414d82951625 0x1b5c4e689cf0c8a))) (q (q (w 0x217c56c873d11a2 0x29f453385cf0c1a 0x64c4c585550d82 0xd7435a83bd0776) (w 0x1c94390835306b6 0x256c48f88df063a 0xc5c1bd837d06ee 0x199238ec379137e)) (q (w 0x3241f1826b0396 0x1dfc2aa8d0707d6 0x29f43608a6714fa 0x30c44e140c991be) (w 0xf8e18b81cb8d12 0x26fc3fcc5cb138e 0x299a4b5c3791057 0x247c4ad80a10192)))) (q (q (q (w 0x3262aa860d032e 0x17c589c68904a1 0x20c44b5860b0192 0x262c2aa80a10efe) (w 0x21b44208ad910ca 0x1c7445888ab116a 0x247c4d2837d06f6 0x19143ae405f92b6)) (q (w 0x1b7436c89cd139e 0x1fe63fc89ca8ebb 0x247c46f875d06e9 0x173c2e886b512b6) (w 0xdd64e585cb138e 0x3840f181e51911 0x21043f882e71926 0xaa41ba873f117e))) (q (q (w 0x17442e787f9137e 0x17c4ad891f11be 0x1c941ae835b0e42 0x12444e8898b0aaa) (w 0x21620f2c9cb134a 0x257400c801d0036 0xdd42448b1286eb 0xc5c1de838f0722)) (q (w 0x29f4419860d0326 0x237c4ad860b08da 0x78c66684f68ebb 0xaa41738c93020a) (w 0x11b43b9875d137e 0x1fc4432860d0c16 0x1d0445f88c31082 0xd744c5855503ca)))))) (q (q (q (q (q (w 0x1c94390835306b6 0x17c4ad891f11be 0x272c4d2849113a2 0x271c1f189a483cb) (w 0x270c1f084f487c7 0x299c3c187e70eb2 0x314c07081e30ade 0xaa41738c930ca6)) (q (w 0x262c2aa83e3137e 0x2c3c4e385d109ca 0x2b64568873f0e82 0x22ac59488410fe2) (w 0x274402f81e51162 0x247c46f89a50922 0x131202fc9cb12b6 0x1b8c35581e588e6))) (q (q (w 0x1c743fc874087c3 0x26fc4e58caf13a2 0x269402f898b060e 0x1246183882a87c7) (w 0xa243f382210499 0x74436183c109ee 0x18341ad8193021e 0xdec53384910192)) (q (w 0x247c46f837706fa 0x210443682ff12b6 0x271a064c5550142 0x21940648ad10396) (w 0xf8c45888b3116a 0x17c4c589cb05fe 0x32665789d1134a 0xd4c1ad835d0eb9)))) (q (q (q (w 0x219439287210ff2 0x32445e88c31652 0x262c2aa8307137e 0x269402f8caf13a2) (w 0x32e43ea405f9396 0x160c091832b092a 0x22c445588050b0a 0x201442f80a08193)) (q (w 0x29f42c2855514ce 0x1b041ae83231316 0x32439087250496 0x1d0439e837d06f6) (w 0x171c4ad891f11be 0x3264e484cb1396 0x182c30785550331 0xf3c34a84490916))) (q (q (w 0x1d843ea882d0f6e 0xd74090832500c2 0x16142c1824b08d2 0x205c43287210e4a) (w 0x22fc45e88c31652 0x27242e384cb0192 0x256c46f89cb00be 0x326361872280bf)) (q (w 0x2841ad846d14fd 0xdf439287210c16 0x335a087c74106f6 0xaa40a141cb8212) (w 0xbfc18b89bf0287 0x15a4558871701be 0x1c1c2e185cb138e 0x172c58e89c683a3))))) (q (q (q (q (w 0x1c1c4e58ccf0e0e 0x275402f89c50396 0x26fa110c10900c6 0xddc1bc83bd062e) (w 0xaa41838a96849b 0x64c1268adb137e 0x2c7c4e385490c1a 0x1c941a981d11316)) (q (w 0xdec53341d19652 0x21940e8424d86fa 0x22fc45e88c30fe2 0x272c4d281cb0442) (w 0x18c4ea805f138a 0x219466e405f8212 0x1a1c4d940639146 0x72e34389888213))) (q (q (w 0x36a031c0630e1d 0xbd20a9c1530172 0x66430641d183fe 0x6643bc87b68443) (w 0xc8e10286728513 0x26ea1e7c1890b31 0x47c2c243e38d0e 0x124632687028917)) (q (w 0x2622262c379152d 0xc344ac471d91c6 0xf3e1e785928ebb 0x14723dbc7e7105d) (w 0x37c65f47f98992 0x2f6c5e6860a9057 0x25ae269851c92bb 0x3252589c30b1849)))) (q (q (q (w 0xb4a59fc4dd09be 0xc2c5c047a98f52 0xff61fe896a9703 0x1dda4b5c4cb09e9) (w 0x132c2c147718ee2 0x32262e389c897d3 0x11d61e9847507e9 0x1c8264dc1e71925)) (q (w 0x2f9c65f4bcd979a 0x7425f3c7e31082 0xd7439241d1856e 0x32e634489a486bb) (w 0x1a244e14ccf9386 0x29ae2b58a6a99af 0x339a675c0d109f1 0x20da673c2a306ae))) (q (q (w 0x18f44174cfb80c2 0xfc01d85229a13 0x34562d887329a23 0x301268bc6f90a61) (w 0x21e1b9808706e2 0x143a68cc6370f7d 0x346e38485b109ba 0xdc47885b10a29)) (q (w 0x16dc0434d1d8066 0x15dc389408786e6 0x3441f48ae686e7 0x9ac3df4ae78616) (w 0x17763b485dc9a3f 0x282c26480d10369 0x347c53347699436 0x348626489ac9a3f))))))) (q (q (q (q (q (q (w 0x160a691cae90fad 0x1c6a692c8ab100a 0x18fc3ea4d27862e 0x14845df870e9a53) (w 0x34b62a08cbe9a57 0x3445c58aa305a5 0x1b843184aa38ab6 0x1c2468a4d2f877e)) (q (w 0x34c605b80da9a2b 0x25fc52a8b351439 0x1612699c6871212 0xa6c1df4d358996) (w 0x1f2c0d18d2e9a6f 0x1f72697cb8d0e6a 0x28dc52784cb03a6 0x25fc4848b63010e))) (q (q (w 0x1f764cf80d10616 0xa6c1df86230dd1 0x1f746978729180a 0x1ba2697c97f1212) (w 0x1b3c31883b5876a 0x34bc57685b50982 0x1a1c484897f14aa 0xddc151805f1a66)) (q (w 0xefc14d8c049a5f 0x15c46814d338c42 0x19c42948a2a9a07 0x1efc37084c90c5a) (w 0x68c5248637077e 0x1b143e5867f149e 0x34cc4bf89090e6a 0x1bdc0e982d50fc2)))) (q (q (q (w 0x340c50e87dd01a2 0x24244bf899f0616 0x1f761bb82a30d0e 0x340e2b8868b141d) (w 0x1b8a3eec7dd14b5 0x25fc57684c10d9e 0x26824bfc6871212 0xc346818a1f1546)) (q (w 0x1f741a9897f14aa 0x1f76151805f1a5e 0x25fe5a4857319c1 0x1a244604ce18e0a) (w 0x23063e581a3077a 0x1c144608d330e6d 0x74c57347378aee 0x1cdc46c88f511da))) (q (q (w 0x15b429d837712ca 0xa8c6708b490aee 0xde44bf473786f2 0x1a244c848c18e0a) (w 0x2da2573cb8112ff 0x28a25b4c4c90d12 0x2da43df86370ed2 0x34623b4c53b09de)) (q (w 0x1da44cb899d0996 0x2b9c3f087e915d2 0x1c143048b63010e 0x33dc2bb856d06a6) (w 0x6d2043c70512ca 0x2e0426487e915d2 0x21c5a4476981a2 0xde415187371182))))) (q (q (q (q (w 0x1cde2b98cfc810f 0x2d743ce8adf0369 0x15dc5168a0f0992 0x344693853b0ada) (w 0xddc4d083bd0326 0x27a439b8a1f062e 0x283a3cec08706f2 0x15dc4d08a2d0ed2)) (q (w 0xd4c693853b0ada 0x27a439b8a1f0f3a 0xa8c02f87dd010e 0x1534515408786f2) (w 0x129c46447698ac6 0x12ec59d479d8a6a 0xcc01b85149183 0x3404589808692cb))) (q (q (w 0x2b9e2eb88d0810f 0x2c4e00d801d0085 0xc2c44e8d1514b5 0x189c2d88a5a913b) (w 0x1f8456c87410b86 0x227666884c3113a 0x296e60287cb1a09 0x295426585a1146d)) (q (w 0x295247cc8f909ee 0x23e42ad890914b6 0x170c313862f0346 0x2b6457488a50e82) (w 0xb543f087e90eda 0x130c44e80d103a6 0x22765c6830b0546 0x22960fe83190431)))) (q (q (q (w 0x9ce173827305d1 0x23e624b817b14cd 0x13da52dc18501f9 0x2cee1ac82d315c6) (w 0x23e601f8a7d11f1 0x2d7631d82a5105d 0x29da064c35f0191 0x11dc0384a77839a)) (q (w 0x1be42ca859b02c6 0x6c00c888a96d3 0x1bec61f488b92ee 0x30fe23383ec92ef) (w 0x8a2668c6f105a1 0xd420d8c26d0362 0x1fba136c34b04a6 0x33861738a8f951e))) (q (q (w 0x26f267bc5431711 0x34065268cfd8cfe 0x1092681c4c30c61 0x130c21d442587a2) (w 0x34442184f89a2b 0x33aa68cc4c90a86 0x1d4a675c4c90a86 0x1fdc37a4d2f8996)) (q (w 0x1b403586d29a67 0x224404488389a73 0x1f645de8cbf09a2 0x4c07482e70fea) (w 0x22646a8017002a 0x54009836b057d 0x34ee5b2884e91ab 0x1d4a69ec4a50b31)))))) (q (q (q (q (q (w 0x14f42648bbd152a 0x23946a0c8d91a7f 0x35026a1c8f50b96 0x24441c6874b0b86) (w 0x4c42c82bf1a86 0x239447a8017002a 0x1bec3808beb11e2 0x1efc4554d4191fa)) (q (w 0xfac1f28a789a87 0x35065648d4094f3 0x21646a2cc4511c9 0x128c2cd813d056a) (w 0xfec20f8093094e 0x4c339867103be 0x1bfc0328017002a 0x214a6a3c8f50e02))) (q (q (w 0x14ec6a38d498cfa 0x4c00a885511da 0x17045fe8575002e 0x1c7c2df86fb0e02) (w 0x351e6a0806500d2 0x24426a5c38d0e95 0x35362e185cb0e8e 0x351e47e88f51a8e)) (q (w 0x353e37f82f10ce9 0xad442c8d3f11c9 0x354600b80150026 0xc646a9c1d3109d) (w 0x354442c82bf15ca 0x5c00a801310aa 0x132417f8d4d053e 0x353a15fc8fd11e2)))) (q (q (q (w 0x1474447890107f6 0x540098bbd170a 0x23926a8c53b002e 0x19d46a781df172a) (w 0x353e17f829f0dfe 0x19cc0ef82f11a89 0x18d44808d4f07f6 0x2124428882f0fee)) (q (w 0x215426888591aa2 0x15d441c853b11da 0x1bfc15f85a717fa 0x350414f87010df6) (w 0x5c6a3888d1a9a 0x23d447e8013002a 0x2ecc5de42bf8f8e 0xbc6264854301a2))) (q (q (w 0x1bec1818ad5111d 0x23640098015002e 0x15cc5fe47c791c2 0xb525d9c7010df6) (w 0x354c16a4acf959e 0x13e4422876d0636 0x1c542bb88ed07d2 0x21542a180d10e26)) (q (w 0x2ecc47884c910b2 0x4c47a82bf0f8e 0xa7c37d8017002a 0x1f1e14e821c857f) (w 0x17ec2fc8395012d 0xc6c46e4bb38e92 0x1c4c38a856f16ca 0x1d4215fc2bf0df6))))) (q (q (q (q (w 0x2bc26a0c6390c76 0xa7c07483090a9e 0x5400982bf1112 0x1f1c46e4af1802e) (w 0x351e2ad88d89a8b 0xd326a6caa310a9 0x10f26a7c18f0312 0x1a1c6a24d518986)) (q (w 0xafc4448031006a 0x351600b80150026 0x1f1e01880350f8d 0x23b26a9c3930e91) (w 0x942b38d558d0a 0x222447e85cb1aaf 0x5c00a8013057e 0x356637d870117fa))) (q (q (w 0x167447a85d51071 0x1d046accd590aca 0x2ff400b80150026 0x160a6adc6fb0e02) (w 0x167447a883909a2 0x5c00a80130aca 0x302c0b68a7e9abb 0x357447e860d0142)) (q (w 0x1cec13b86ab087e 0x1bfc46988cb004e 0x2b6437d870117fa 0x356439e4d5d900a) (w 0x1b044338d5b1aba 0x1c9435a824b0d6e 0x1d9c59488650e42 0xbfc387889b1146)))) (q (q (q (w 0x4c15f88891a8a 0x1c045fe8017002a 0x7b26accad90df6 0x23544748859062a) (w 0xbfc37d873112ee 0x5c00a80130e72 0x1efc2688d5683db 0x7b436289050c6e)) (q (w 0x22342d385b11072 0x22246a2829f1ab2 0x5c00a8013057e 0x7b637d870117fa) (w 0x4c15f870f1111 0x24026abc017002a 0x216c012867b0eb6 0x1efc6acc6850992))) (q (q (w 0x1bfc36289050c6e 0x22246ab8899053e 0x5c00a8013057e 0x353442c4d5b85fe) (w 0x1bec6ad873106a6 0x22640f688f1053e 0x22246a282ff1aae 0x5c00a8013057e)) (q (w 0xb5433184fc9a9b 0x20bc32b84f49ab7 0x1d6c42d4d5d95be 0x1bfc33d86851202) (w 0x5400982bf1112 0x35742648025002e 0x23c46a6888d0e42 0x226c44c8b2903da)))))))) (q (q (q (q (q (q (q (w 0x351417f829f1aae 0x7b600b80150026 0x14ec2888d4711e1 0x1c0437d80370066) (w 0x5400982bf1112 0x7b60f68d47802e 0xc546a6c687109d 0x22246a2873311aa)) (q (w 0x5c00a8013057e 0x1c8246ac6fb03da 0x22226abcb291aba 0x73465e4d5d8d0e) (w 0x3240688c4d05aa 0x2ca4171885910aa 0x2354446870f1136 0x9c0f68beb11e2))) (q (q (w 0x1c0437d88d31196 0x4c15f8889053e 0x351417f8017002a 0x2bc447a41ed9a8e) (w 0x239404b88550bf2 0x63c1bb82ef072a 0x5400987470e92 0x35140f68911002e)) (q (w 0xafe2d3851283db 0x1cfa177c23d0d59 0x299c46ac37f18a6 0x7541684af194fa) (w 0x35161ac8c34997b 0x7ec143c291050d 0x942f888389a8f 0x35862358bb49abf)))) (q (q (q (w 0x20e46b1c4cb09ed 0x5c00a80130b42 0x359e1878aa29acb 0x2382627c37d189d) (w 0xc144704d698602 0x132c2648d5e9ad7 0x357e00b80150026 0x2cea6b6c7bf1131)) (q (w 0x20241b14b3b81a2 0x29cc17448098ec2 0x35c607685209adf 0x24220e7c5cd039d) (w 0x35ce17f83050e2a 0x240259dc4cb1675 0xb940ef866d0cee 0x134437a8bed0fee))) (q (q (w 0x17ac47a8839115e 0x25c2fc84a70bea 0x1d243198395072e 0xa842e181ed0e06) (w 0x54009801710b2 0xafe15f88389aeb 0x23943a3883f1ae9 0x23642a480889aeb)) (q (w 0xe5c04b85eb11fa 0x1d241bb838d072a 0xa845d988f50b86 0x54009801710b2) (w 0x3a45ef8bbc9aef 0x17ac45788551af3 0xddc1ca8397012e 0x22246ba84c70e92))))) (q (q (q (q (w 0x5442c82a11aee 0x23d400985c3002e 0x35d647287471766 0x19b434288210815) (w 0x2ed422284670eee 0x122c2c1835505ca 0x215c13c87ef15d2 0x1f5441787d717da)) (q (w 0x254441c89050c6e 0x23a404b84890bea 0xe5c1508d5f0a82 0x23c41bb838d072a) (w 0x1c243a488591112 0x4c6ba86f70e0a 0x232c00b8015004e 0x2ecc47a85c311a6))) (q (q (w 0x2222336c8e50e8e 0x4c3828859060a 0x2372410c017002a 0x35ac4848d6915f6) (w 0x19b6472866d1042 0x111a410cb2f19f1 0x1b4c3714b2f878e 0x254403380691767)) (q (w 0x357e25080150dee 0x18f40ef86791201 0x1fc43ea82e50c66 0x234c465802704f2) (w 0x1f545f24d698552 0x254435786330d6a 0x35cc1ac8d6910ce 0x129c47482a90b86)))) (q (q (q (w 0x17e447a84d1094a 0x5c00a85f51072 0x25c6af88e10026 0xe341ca83970482) (w 0x19b4446874906ee 0x5c00a80130e8e 0x1f42033c8e500ce 0x19b616982e7028a)) (q (w 0x19b43e8c30311b1 0xcc41388a670336 0x2b346288b0f0666 0x22ac3f287f115b2) (w 0xd645ed88b91162 0x4c47e88591226 0x234c4658017002a 0x23a447283790552))) (q (q (w 0x227a138c0671222 0x3a417387ef05c6 0x1f441548abb11ea 0x5c00a8013109e) (w 0x79c33989008cdb 0x1f8453982e503be 0xaa433686f7113e 0xc6c42788550fa2)) (q (w 0x1c6c00b80150026 0x3382336c91106f2 0x23c442a80e901a2 0x19b42b6857311ea) (w 0xaa400b80150026 0x1f441ac891106f2 0x259437c850c8cdb 0x5c428c8c7099c3)))))) (q (q (q (q (q (w 0x2c3c19980a9020e 0x2b6456682e71282 0x22e445888ab0fe2 0xaa446988cb17b6) (w 0x260c45b835906f2 0xd643e8866d1112 0xaa400b80150026 0x1b0439040a99222)) (q (w 0x9c405488e0820f 0x2a6474806711ca 0x4c44885731a39 0x9c63828017002a) (w 0x23d442a85d50111 0x54009853b0ada 0x23a41bc82a9002e 0xb9c1a98a8e8113))) (q (q (w 0x20e407480d1174a 0x15b404488f510aa 0xaa43e882711692 0x1c1442c88e906f2) (w 0x22600a8013002e 0x23a428ccafb00bd 0x239403389110112 0x5c054888d0e0a)) (q (w 0x2ff2044c013002a 0x2cfc15f466d89ba 0x226456c89410b8e 0x4c384885911c6) (w 0xdc0198017002a 0x1eda15fc9110c12 0x314c0708a6704d6 0xb9c17281a902f2)))) (q (q (q (w 0xb544a0873f161e 0x22641718ad914e6 0x232c0138b8b1136 0xc241bc82a911a6) (w 0x23c43dbc0d10ab6 0x4c00b88590e12 0x1edc48847d1802a 0x54009888910b2)) (q (w 0x1f6463447b7802e 0x20e417385d50fea 0x23d426384df01d2 0x34742d8856517d6) (w 0x1edc44882bf11fa 0xde415483090fa2 0x4c444888d1222 0x1c3a15fc017002a))) (q (q (w 0x35445b247b78a82 0x23623e8c0370062 0x23a40548089057e 0x20ba044c8e500ce) (w 0x314c3dc40a98cb6 0x6a40d5837f04ce 0x232c0138ccd0efe 0xd2a0d4ca7311a6)) (q (w 0x6ae2c283770232 0x144a133c5c70e82 0xdc01985a709be 0xddc4b942bf8e12) (w 0x2b6443287410c1a 0x238c2e388991146 0x20e42d888fd0ac2 0x4c38482bf0e66))))) (q (q (q (q (w 0xb522d3c017002a 0x1efc3b6865b8caa 0x16f46b2883d108a 0x3442ad806500d2) (w 0x5c00a88390996 0xb523dcc8f10026 0x2ba43b684f90cc2 0x18dc45bc7d70dea)) (q (w 0x1ee439a86c5120a 0x5400988390996 0x23c4068855b002e 0x18dc6ac88b69173) (w 0x1cd437b86c5120a 0x5c00a80130e66 0x942482c0d10ab6 0x52c30981170856))) (q (q (w 0x201c418836500ba 0x314405082490352 0x1e8c43284fd05aa 0x228c56f82e315b2) (w 0x2a8c57b889b1132 0x24142d088fd11c6 0x23c42ad80d11172 0xdac42a829d0b4e)) (q (w 0x5c00a8013111a 0x22418e80671222 0x17647283050542 0x2841af86c115e1) (w 0x1c943908c5518a2 0x2ca456c8a7310ca 0x1c3c44d88991146 0xa8446988cb004e)))) (q (q (q (w 0x158446c4027860a 0x216a013c0270353 0x9c47e86851832 0x5c00a8013053a) (w 0x174033891111ca 0x130c2b5843c804f 0x2cda02ec0370062 0x148a124c2e903be)) (q (w 0xb9a1b2c70f177e 0x492072c38101ca 0x5e43a0442b8156 0x1dfa0bcc38105ce) (w 0x9c6a645a78dae 0x9e00b80150026 0x8f4403c2070ce5 0x22e614086729063))) (q (q (w 0x1f1a013c02711c1 0x19fc46e88cb8636 0x24163d4872291a7 0xb543f288b10e41) (w 0xa8418180d103a6 0x191441886ac92e7 0x25cc35a86b710ce 0x234c48088cb109e)) (q (w 0x224013890910b2 0x239400a8013002e 0x172c69f483191b2 0x25ce2ac88d891a7) (w 0x21542aa805d11f9 0x4c00a897310b6 0x150c46c405d802e 0x16fa02ec05d11ea))))))) (q (q (q (q (q (q (w 0x1a4288896509be 0x19603280370066 0x1942ba88cb1a75 0x5c38f87070ebe) (w 0x20c444880150026 0x4c00b80271212 0x205c0d54069802a 0x212442887f705ce)) (q (w 0xafc41c84d10a42 0xc0c07488d31122 0x7b400b80150026 0x216446c85cb0542) (w 0xdac00a8013002e 0xc6c69d41ab8a76 0x6ac012856f0e2a 0x1c1400a8013002e))) (q (q (w 0x2444472871311fa 0x9c484870500ce 0x5400b8069111a 0x2eea0d5c0890026) (w 0x132c2a18b890baa 0x942b68b48857f 0x2e9441c8855057e 0xdac38281ab04e2)) (q (w 0x242442c8069111a 0x19c4888089004e 0x239400b80150026 0x19e2ac8bae804f) (w 0x3442a188431711 0x4440c9862a80d3 0x4461f287588113 0x6ae01b803319c1)))) (q (q (q (w 0x9c601b80311aa1 0x20c62ec83ff0a39 0x1c3a421c23d0d65 0x8f41a848cb8aae) (w 0x2596344884e91cb 0x2ef24b9c1fb0ced 0x1f4442749838a86 0x184c24782508fa3)) (q (w 0xab4267882e891f 0x2bc66a688889547 0x5b60b6816f0e81 0x22920b7c4c90a45) (w 0xd60138031006a 0x237259bc4590d55 0x216442a830b0f8e 0xbfc00b80150026))) (q (q (w 0x13442e285209693 0x240460988dc96cb 0x9c0f6867b0d0e 0x24061bb82f691bb) (w 0x24025d2c5d50e81 0x1c1c598490181be 0x15bc49a874a9663 0x2ebe25d86e2926b)) (q (w 0x22225ddc5d50a41 0x1b5439f48dd91ba 0x4c01a8d4897d7 0x24244b28017002a) (w 0x5c00a80131aaa 0x13445dd403591da 0x2eee6a9802692cb 0x25c30e827d0781))))) (q (q (q (q (w 0x3fc29785e5086a 0xc400982f705ea 0x2ec401381ed006e 0x16843dc40318b86) (w 0xa8c25b86270b62 0xe1c1c788e9012e 0x4c00b8859004e 0x35940444037802a)) (q (w 0x3fc68d88f101a2 0xc401b82f701be 0x2d2401381ed0066 0x5442a8859006a) (w 0xb52018c0170026 0x13e447482a30152 0x3fc26480d100ae 0x15c42b588f111ea))) (q (q (w 0xd45a480270062 0x21541718adf10b2 0xc600b8013002a 0x6140188c270779) (w 0xe1c02b889306d6 0x228c3d1889b004e 0x2444387889915b2 0x33bc4448b491776)) (q (w 0xc600b80150026 0xb542b880d111e1 0x17c0e987dd113a 0x23a415187c7109e) (w 0x226c17188550062 0x244467788890e1e 0x4c44688591776 0xd45a48017002a)))) (q (q (q (w 0xb8c44f88e08063 0xc45a4870f1136 0x23c403488f48067 0x15d42b782a306b2) (w 0xcc484871b10b2 0x2d2400b80150026 0x2e22018c031006a 0x23f447a80f3152a)) (q (w 0x15d42bb856f11e2 0x54009871b10b2 0x15c06f8d5d002e 0x4c42a80311076) (w 0xd40138017002a 0x5c00a8013109e 0x24d438d40318f8e 0x9c1c982f70026))) (q (q (w 0x24441c988dd03da 0x5400980350062 0x2342018c027002e 0x33416c40338bb2) (w 0x108429c403586c2 0x13442e2851c806f 0xc5457840698802 0x5c00a8013062e)) (q (w 0x3fa018c031004e 0x19141774089830a 0x23f42a488d8812f 0x1c242d8866d11ea) (w 0x2222054c53b0356 0x23f403287070352 0x14ec00b80150026 0x158c46c40658152)))))) (q (q (q (q (q (w 0x19429d827111da 0x5400b80311122 0xc643e840a98026 0x19405489091662) (w 0x5c00a80131122 0x4e018853b004e 0x4e009805d0061 0xbea00ac5770e35)) (q (w 0xa9416a4017862a 0xe1c5424027839a 0x125c2904031862a 0xf9453b405d8a46) (w 0x172c305406587d6 0x6a60ae81a48153 0x2cd20d5c5b10e5d 0xfd20f6c013102a))) (q (q (w 0x55c1a642718906 0x4c541443582c6 0x1c60098070892f 0x2d8a25bc013150d) (w 0x4c576466d8026 0x1f1e0098b348f73 0x2db23e5c0130f95 0x4c62e47d18026)) (q (w 0x20560098c148fbb 0x301a44ec0131809 0x4c53848d98026 0x23860098c8c91bb) (w 0x11a450c0131141 0x4c4a640478026 0x116009804491d3 0x10a047c013011d)))) (q (q (q (w 0x4c04540438026 0x23b60098b6a8117 0x232478c0131279 0x4c645408d8026) (w 0x23f60098c0e91eb 0xb32484c013171d 0x4c5af42cd8026 0x1b3600986cc9223)) (q (w 0x2c4a2dcc0130b71 0x4c5b449358026 0x289c64d89f08027 0x79c074899a927b) (w 0xb9e49e82e505ce 0x6c00e801910a9 0x34f45bd485592aa 0x80c023494d89be))) (q (q (w 0x25563398671081e 0x223a538c29d0dd9 0x258400d8019003a 0x2a0e1ca874894ef) (w 0x1f52542c5fb03e1 0x16142c1832b0d32 0x2a1e45588051162 0x1834256814b14fd)) (q (w 0x1dca256cac30c16 0xd641af8383101a 0x2bb614d83ba901b 0x2bb41de819d00e1) (w 0x2bb60fd8672877b 0x2bc626185710c4d 0x1ccc397836f0f95 0x1f2c1b687309627))))) (q (q (q (q (w 0x16de58985b7113a 0x9ac09282af105d 0x1e0c53387ad0eb2 0x2ac0a282770ef2) (w 0x34d43a0849502e6 0x1baa3bcc8170b06 0x6342f28a77051e 0x16cc1978bdd00e2)) (q (w 0x31cc494848116ce 0x25864b084150986 0x223c37b80b70a1d 0x179453b8b730eb6) (w 0x13741978bdd031a 0x10542b5892912c2 0x19dc13e86e69627 0x2d262f284a8966b))) (q (q (w 0x17a4314817f0a6d 0x120c59a8b4914ee 0x24a458983f716fa 0x10542b58c7312c2) (w 0x135c5db49618986 0x12140b180709627 0x1c1c2b4850a966b 0x33dc4df4b4989ba)) (q (w 0x13421b4b5f99e6 0x223a5b4c57916c7 0x2052447c2bb057a 0x2a06326825f1502) (w 0x146a358c23f0d61 0xc6438a451b8de6 0x2db614e86e496d7 0x109621d84250879)))) (q (q (q (w 0x2bd25bec1df0ce9 0x2f43814b8987f6 0x30ec10340bf817e 0x134464c8ba4971f) (w 0x2ede4248bbc9763 0x20bc5ddc7ef152d 0x30161ea827097fb 0x1c4a603c3d507e9)) (q (w 0x20cc1284c0f8dee 0x305667d82509067 0xd3a62ec31505ed 0x6543064c8b8276) (w 0x32661858d18991b 0x2a7264dc45b0b25 0x2b645a04a9d89da 0x126c24c4b4180b2))) (q (q (w 0x338618a8c128933 0x1aaa67dc4eb0e05 0x148268dc43f0d6a 0x34ee3a08d1d82ee) (w 0x34f626885d51709 0x3ca6a4c3d70841 0x310c39040f38a7a 0x310e2e584c90a3a)) (q (w 0x36a6a6c5751655 0xa8463a4d518042 0x3556011841e98eb 0x35663f08a731925) (w 0x1d226aec2a105d1 0x7d417a4d5f871a 0x359611f86ac83eb 0x1c8a28dc51b1779))))))))) (q (q (q (q (q (q (q (q (w 0x173c4684d6986b2 0x34418182d29ad7 0x24161ac89049ae7 0x4f2410c8210e41) (w 0x2b2c5684d758042 0x171c3054acb8a4a 0x35ee1bc8c929aef 0x21126bec36b0e65)) (q (w 0x3cc5164d7f8f4a 0x24226c0ca1f14b2 0x2e345a849098036 0x26e40fe8a4896a3) (w 0x27a438289e69b07 0x7400d88a09b0b 0x2226c3cb8d0032 0x2d0c6c340898176))) (q (q (w 0x362e25386709b13 0x214a6c6c6f70e8e 0x2e3400d8019003a 0x296e05d8a5a9b1f) (w 0x2a2a6a4c4a31a91 0xf1c61f4a8b8502 0x1ac632686b0987f 0x238263dc64918f5)) (q (w 0xf2466248e18dfa 0x2be647f8af8998b 0xa2248ec6ff1239 0xc0c17842898136) (w 0x2cee1518b3a85e3 0x2f9a6c8c73900bd 0xb40324be78a86 0x1961078086805b)))) (q (q (q (w 0x2452043c3611019 0xa84178480d8572 0x24265c6890885e3 0x2b9248ac67f135d) (w 0x1c4417c4d9383a6 0x7400c88e9126a 0xe941d18b510036 0xe965c686fb0df2)) (q (w 0xfda2f3c5e70e8d 0x365621c843b08f6 0x22326cbc67f1375 0x2e3400d801d0032) (w 0x366633e8a0e911b 0x345a547ca8f152d 0x31d44d04d9b8822 0x367e2fc87469b3b))) (q (q (w 0x101c20287f71541 0x132429e8bed0dea 0x1bd43fb8d9c9543 0x1d1c2fc8a2d0992) (w 0xa841cb8395111a 0x1c341bb83931b0a 0x18d44e98707143e 0x1c1452587490e0a)) (q (w 0x1bdc11e88149b0b 0xbd240acb8d0df6 0x6449a4d9d83f2 0x2ec09e4935971a) (w 0x368e03585c09b43 0x166c2c981570279 0x24944d34da58df2 0x369e0e989a8924b))))) (q (q (q (q (w 0x13246d4cd430e41 0x36b620a8d169b57 0x27526d7c47708bd 0x170c2e58db18e8e) (w 0x13243ec83fb0a3a 0x1c1c4e289c70a7a 0x270415489be9b67 0x36a26dbcda91b6b)) (q (w 0x36ee4e08db98552 0x13d26dec67d1385 0x27326dfc7bf107a 0xf445b34dc18cfa) (w 0xc6c026843d0876 0x130c2bb871b0c4e 0x116c20f4dc3971a 0xc6c38d4dc588b2))) (q (q (w 0x7126e4c5771b8f 0x372e37d86f70402 0x221a6e6c54301a9 0x1cf42c18277092a) (w 0x373e56c88050e82 0x1ab41a5824f1515 0x1c9435a83530dca 0x1a3c6e788ab0e42)) (q (w 0x262a6e8c6fb0dee 0x1f8c28e8dd38a86 0x37444e78b831162 0x181c0b3818f0312) (w 0x145c4ad891f1392 0x170c38389c50992 0x181e38289d30e72 0x269437584c319ad)))) (q (q (q (w 0x178c1ba8aed04fa 0x19c41fd84a70c0e 0x181e37b86670ce6 0x270266bc4c31b79) (w 0x161459a832b0696 0x2b6440286310e82 0x36a44e188ab0aee 0x6244e488470e42)) (q (w 0x132437d81830bc6 0x1bac12d86b50c6a 0x273438289d319ae 0x1c1c4e285c30c0e) (w 0x19fc4d24dd1971a 0x10ec38d82131bab 0x129c42389c30aee 0x3742109c5c319ae))) (q (q (w 0x1b8c1098375031e 0x271466b86eb052a 0x84e30389cd0e0e 0x1d24303c39506e9) (w 0x27542f585ed19af 0x1ab44e742138426 0x2ca43908b830d6a 0xddc1418741117a)) (q (w 0x374638289d30dee 0x375e356827b0dc9 0x1c845c186b5139e 0x376638289d30dee) (w 0xcac091826b1b51 0x205435589c10d6a 0x274c46f891f0dee 0x22e41a8426b8e0a)))))) (q (q (q (q (q (w 0x1b5454389cd1382 0x5cc533826b139e 0x161424a843f0232 0x20143a0873d0b06) (w 0x37446ec88ab15b2 0x256c48f86fb0dee 0xb84293426b84ca 0x19c410283fb137e)) (q (w 0x1cf436a89cd0ce6 0x22ac3f18ad90e82 0x1adc5c18da91162 0x271426486f70c6e) (w 0xcae38289d30e0e 0xeec1e0815b092d 0xc5c17a828104fa 0x1bec37b8941137e))) (q (q (w 0x2a1e5c688151382 0x1ad46ecc2950dc9 0x2a1c45e8b290e42 0x274c6e8832b139e) (w 0x2a04046432b8e0a 0x114c099813b00e2 0x2752540cb8d08b6 0xcae10987470656)) (q (w 0x270c1eb86711b81 0x1bac23f84c308be 0x374604a86f704fa 0x2ab443f88b30e41) (w 0x374433989cd0daa 0x84c3a389d50dee 0x1c144e989cf0d6e 0xca41144dd1887e)))) (q (q (q (w 0x6ce34f873f0366 0x81413083491b69 0x273433986e50502 0x2b6414781b30daa) (w 0x22cc455824510fe 0x167c5c18da900e2 0x299c2c987cf0b46 0x17642ea85db1392)) (q (w 0x1be437b82650656 0x13244ad891f0df6 0x1adc31b8707138a 0x1d244ea870513a6) (w 0x13d2194cb8d0426 0xabc3aa83e51ba6 0x132446f891f0562 0x2eac29f89c28657))) (q (q (w 0x1bdc05380ad12aa 0x10f24aac707138a 0x270c2bb84c3009a 0x6b4332868907be) (w 0x2c344d289550566 0xcac43686f7137e 0x36a45c188b11082 0x274c31b86b70992)) (q (w 0x275436a89cd0e0a 0x1c1c4e282130e8e 0x4e400d41ad971a 0x270c2cd82070826) (w 0x75c29f89c9041e 0x199427a843f088a 0x1d5411483e50d42 0x6b416d82ad0556))))) (q (q (q (q (w 0x1f043e7832b1382 0x1b6446f891f0df2 0x1b544e686730ce2 0x1bdc109874713aa) (w 0x1c1c4e284c91b52 0x210443686370d6e 0x2e0c459887f1162 0x75e5c6870513a6)) (q (w 0x176c3a081770a4d 0x13d46e684fa8567 0xaac02d875507ca 0x1e340d681d7055a) (w 0x21043f182b314ce 0x247c5c18da91162 0x2714264895b11be 0x274c35b86370e0e))) (q (q (w 0xfec36b86d90e0a 0x1b544e686f70ce2 0x16e109874713aa 0x19cc1428dd10651) (w 0x1bdc36a805b139a 0x1a3c109874713aa 0x6cc122807080b7 0x164c3e785a30b3e)) (q (w 0x10fc13789c914ce 0x1a7c2ec85d50bb6 0x16c39e873f155a 0x2e0c6d488b310fe) (w 0x13244ad891f0df2 0x1d1c4ea8707138a 0x274c35b86370426 0x1c8202dcb8d0e0a)))) (q (q (q (w 0x217402d41ad9652 0x16e38289d30d6e 0x1ab20d9c6711399 0xdd442c823b1502) (w 0x1bec37b845908b6 0x7720ebc13b0272 0x2732122c1b7050e 0x372c0f982879baa)) (q (w 0x1bec37b8245038a 0x1b546d842458472 0x6ce37b81b3139e 0x19cc33884a716a1) (w 0x310a159c18f0dee 0x84c4e343298a7a 0x17a44e3432b8bce 0x2f3c5c1478d8426))) (q (q (w 0x20bc45e87448f83 0x1c143e089d292ab 0x17941ba4a818b86 0x1e36109878d138e) (w 0x17cc4e18bf91391 0x22d44208db30eb6 0xdd44e587211162 0x1adc38389c50f1a)) (q (w 0x19c4253870513a6 0x2a0436a89cd0dee 0x216453289c0979f 0x1814301841b00be) (w 0x9aa6d8c4a70df6 0x271c2ef89c90996 0x2dcc1408db10426 0xacc5e7809115da))))))) (q (q (q (q (q (q (w 0x1b544e686730ce2 0x271437b85c31502 0x333a135c9d50e0e 0x2a0637b8aed0eb6) (w 0x1bac371828f0fa1 0x270c2618627171a 0x15b454089cd0cfa 0x9ac347805b138e)) (q (w 0x9ac3838dc29503 0x36c62b68530979f 0x3694023806f0489 0x166c0ab80bb0b82) (w 0x14cc4e4840d0b26 0x10fc4e385c71a2e 0x2ab45d087c106ee 0x9ac37c86d517d6))) (q (q (w 0x2b64459887f0122 0x2a044e587211156 0x1c144e986b70e0e 0x36cc338424593aa) (w 0x271a6d2c6f70eb6 0x1b541228ba10ade 0x2b6445a8da5139a 0x2a044e587211156)) (q (w 0x1c144e986b713aa 0x1a2457689a4848b 0x9144e1867d139a 0x4dc06142458dee) (w 0x2a0637d86f901ee 0x13c02381f70431 0x14cc29c87110836 0x6ca6d9cb8d0df2)))) (q (q (q (w 0x11dc556845f07ae 0x6142cd8595087e 0x27241ba8a811b66 0x31426589a516de) (w 0x13d434481c7138e 0x21fc3328c0309fa 0x22c4459886d1082 0x1be437b87210aa2)) (q (w 0x274c35b86370d1e 0xfa4122826b0e0a 0x36ce38389c51386 0x22c44e4884112d5) (w 0x156422f8b830b36 0x106c317898b0982 0x14cc68b818502fe 0x1bdc5b7856d06ea))) (q (q (w 0x1a3c38289d30df2 0x27141f4824504d6 0x2aac5c1496b8e0e 0x1be42cd843f155a) (w 0x25ac02d89c69557 0x37044e18db31396 0x2aac644405b9386 0x1b5438289d30f82)) (q (w 0x6144ea8dad139a 0x91468b841106ea 0x9ac02d856f0a66 0x2c444e5496b8df2) (w 0x10441ba817f12d6 0x1be42b785331a2e 0x5fe02d824504d6 0x6ca02dcbcf00b5))))) (q (q (q (q (w 0x14f43e08c4307f6 0x271c02d89cb0b96 0x27144ea826b02fe 0x274c35b868f0e0e) (w 0x15bc6a4405b8e0a 0x6ce3a3805a82ff 0x27041d28db9137d 0xdd42658aa70e92)) (q (w 0x17c42fc85fb1392 0x1adc31b8707138a 0x16c0d9870513a6 0x10dc14e804c848b) (w 0x96c69c80710906 0x211c37589c30dc6 0x129c2508d8d139a 0x27142e1868f0e0a))) (q (q (w 0x2e3402d81b30e0e 0x2a9c1d18db684d7 0x1d240c7826b06ea 0x1c144e986b70c6e) (w 0x271c264805b0366 0x16e38389c5048a 0xdd44df839f1b75 0x1c144e985f9074a)) (q (w 0xa0c1ba41b3831e 0x1bdc35586ad094a 0x9160c7805b139e 0x132c4e385f11391) (w 0x1c1c4e281b30992 0x1c6c1fb8b688367 0x25441d5829d0046 0xdd425384a118fa)))) (q (q (q (w 0x1c1c37b838d072a 0x63c195805b139e 0x1ad436381b3171a 0xacc4e68635048a) (w 0x6ce02d89cf0e92 0x41413b81491939 0x2b443068d0d02ee 0x21945d580f31742)) (q (w 0x21043f18ad91682 0x14f445888ab116a 0x132410989cb0e42 0x256c38389c5123e) (w 0x274c0d989d50b86 0xfa453741498e0a 0x183427a846b02da 0x271448f860b0142))) (q (q (w 0x1d0413b895b0e0e 0x6cc4ea85c30e7a 0x5dc2aa898a82ef 0x22c44208707138a) (w 0x22ac56c88b510ca 0x5de38289d30e42 0x26fc109c1f916e1 0x20544e0894100be)) (q (w 0x27242f785f306ea 0x1bec30481770996 0x16c4e78707138a 0x1d041bb8149138e) (w 0x170c39088ab15b2 0x1c144e981b313aa 0x272c543878c8293 0x2b643a083770292)))))) (q (q (q (q (q (w 0x16c4e787211156 0x274c0d989d50b86 0x1f7437441498e0a 0x5de5c6861d0346) (w 0x1bdc0a486b51bad 0x2722135c05b139e 0xda4038845317d2 0xd4c39288ab100a)) (q (w 0x271437d834b046e 0x1c144e985c30e0e 0x62421f82450d5a 0x1aac252826b06ea) (w 0x16c4e781490d6a 0x17a122cb8d0dee 0x6cc12289c116da 0x9ac3c681490d6a))) (q (q (w 0x6340c782f68293 0x17c4e041b38df6 0x9ae18b81b2848b 0xcae1bc82a917bd) (w 0x29b21d2c4cb1391 0x12740f2478d917a 0x25466de89cc83cb 0xde4154882f0ca5)) (q (w 0xd2c0d389c1199a 0x1dcc00989bf11d2 0x4b407d80f70316 0x117403883750282) (w 0x1b9425f827b049e 0x247c37d82ff0dc6 0x256c46f8707138a 0x14cc3a389d50c6a)))) (q (q (q (w 0x345c20684110df2 0x1b0c36081490ade 0x1ad4356870513a6 0x2e3402d89cf0dee) (w 0x1ad4355856f0e36 0x25ae02d89cf0dee 0x1be42cd83a51b51 0x1c144e98707138a)) (q (w 0x1e0a1d2c1490c6a 0xbb439f8b0f04ea 0x13343f88ad90eb2 0x36a445888ab099e) (w 0x29be1bc82a90e42 0x23a40d3823f1382 0x59c07d80f7137e 0x237c38389c5123e))) (q (q (w 0x18d438289d312b6 0x16c4e7874713aa 0x1be40a4853301be 0xe9435386e4950f) (w 0x3e405d89bf0552 0x8ec13d89c110b2 0x273c5438375047a 0x1be40a4853300b6)) (q (w 0x2c3c62881ea874b 0x13343f88ad905da 0x36a44e588b11156 0x2ec2ca85a30e42) (w 0x1c1c4e286f9014e 0x1c144e9895b11be 0x5243a389d50c6a 0xc6438d4a8781be))))) (q (q (q (q (w 0x7fc0e281dd1557 0x1bec05d8a5b11d2 0x103436486f90a66 0x15bc37b86ad1a2e) (w 0x7fe0a4805b139e 0x36a427a82b10ead 0xde454342b18fce 0xabc42c80f9137e)) (q (w 0x28453382b1034e 0x210456c8865189e 0x22c445588b50aaa 0x16542d187211396) (w 0x271448f898b03fe 0x274c4ad88df0e0e 0x1d1c4ea86350e0a 0x1f7413286f90a66))) (q (q (w 0x1acc35686c708ba 0x10344b583a50dee 0x15bc0a48d170822 0x7fe5c6805b139e) (w 0x27040eb8013069d 0x1b24363845d03fe 0x1bec37b86ad0d66 0x25ac1d2805b139e)) (q (w 0x52468b8411081a 0x29ba0ffcb8d0ade 0xd4447489c1034e 0x61407b818b137e) (w 0x7fc1ba816701f6 0x1044206896b074a 0x15bc2998d1701be 0x247c37d86f912a2)))) (q (q (q (w 0x256c46f8707138a 0x273431a870513a6 0x7fe0a4874713aa 0x18bc0ae87dd0dc5) (w 0x270c2bb84c30c4e 0x16c4e789cb1b82 0x182a158cb8d0292 0x1b9425586b5179a)) (q (w 0x1b0c60a43a58dd6 0x2a41f5814d080e 0x2eac28e87210e4a 0x1f8c5948865176a) (w 0x22fc45e88c31082 0x172c423853d0992 0x27040eb834a8eaf 0xd4c18f89c90d56))) (q (q (w 0x1c941f287790d6a 0xc7e5da8bab0e42 0x1bdc56f8b29105e 0x132431a891f0df6) (w 0x2b441bb853d0b96 0x256c4e687571742 0x274c38389c511be 0x1d1c4ea82b10e0a)) (q (w 0x271c02d89cf0292 0x1e84390495183fe 0x20dc12886c11ac2 0x218405481cf0ec6) (w 0x2e8401986dd12a2 0x14f4423875715a2 0x7fc4e382b10b96 0x1c1c4e2891f139a)))))))) (q (q (q (q (q (q (w 0x1d1c4ea895b11be 0x7fe38289d30292 0x1bec37b831f1aad 0x2b7c4ad88df123e) (w 0xddc39e88491652 0x14743f188bf0e82 0xfec38389c50992 0x1c144e981ff15ea)) (q (w 0x273c0a4874713aa 0x1c1c4e28dd300b6 0x27142ac898a8563 0x1bdc3ad89c30e0e) (w 0xbfc649431f83fe 0x22fc2b687f10e36 0x26fc4a0805f06f2 0x2bb440a82051382))) (q (q (w 0x1d1c4ea8b5106ea 0x273c33981df0292 0xac44e38b6f00b6 0x32e24a8c1ff0dee) (w 0x14cc07b88e903ee 0x106c33981490df2 0x1bdc3ad89c315ea 0x271c02d89cf03fe)) (q (w 0x1b8a4b5c9510562 0x1c8430586b50956 0x22f44618b2910ca 0x4b400983bc94df) (w 0x132c3a089c906ee 0x1c84458884109ea 0x1ad436487dd0d8e 0x1bdc3ad89c307d2)))) (q (q (q (w 0x2714537871112a2 0x25ac2b689cb0e0e 0x7fc15889c7063e 0x273c0a4874713aa) (w 0x2e3438289d300b6 0x1d6c4b5856d07c2 0x1bdc15889c716de 0xac60ff805b139e)) (q (w 0xd2c1f0c18b0185 0x75c2ca801302c2 0x11741ba808b00e2 0xa040dd824f1516) (w 0x1ab437283d708e6 0x52437d86f90d56 0x2bd424f86f70ce6 0x2e340ff805b139e))) (q (q (w 0x2946d288b483af 0x274c2d187211396 0x7fc57a849f0e0a 0x16c4e787dd0d6a) (w 0x2dcc42c4711971a 0x1654096813106ea 0x1be41eb845d0e22 0x7fc57a849f0292)) (q (w 0x16c4e786c70fba 0xc7c65b4131971a 0x175426589c70eb6 0x4ac420859b1392) (w 0xa0454588b106ea 0x1f7409884b10e42 0x127c0eb86b50d92 0x274c38389c50df2))))) (q (q (q (q (w 0x5243a389d50e0a 0x16c4e7867315ea 0x2e3415886f703fe 0x15b40cf862e8263) (w 0x17542e389c71396 0x22c0fb805e833f 0x27042e589c71502 0x168c0b0834f1396)) (q (w 0x165400983d70d4e 0x67c4e4812d0b36 0x1d1c4ea86fb0df2 0x1bdc3398af50292) (w 0x1b8c3ee86c90562 0x16c4e781ff0262 0x21045da4149971a 0x1c841f4853f1162))) (q (q (w 0x2dbc20989c71386 0x1ad413e814906ea 0x271409886e30dd6 0x2bd438289d30e0e) (w 0x7fc02d89cf0ce6 0x3dc045405b8dee 0x22743dc87348263 0x1b94371829b0982)) (q (w 0x1a144e14149971a 0x67e33d89cc82c3 0x1d2c0ebc619077d 0xac61cb860683ff) (w 0x16242c181750855 0xc7e2b0898a82eb 0x26fa215c29d18f9 0x1b544e745898612)))) (q (q (q (w 0x186620885308c0f 0x3682388c4a30ce1 0x115c1214859830a 0xf5c22e49518046) (w 0x92c53e496b8946 0x1c943908a671ac2 0xcc36e860b1816 0x218c2e58ba118a2)) (q (w 0xa0c1204033917e 0x29be35586af0c9a 0x6c00c801d1075 0x4040c84a81971a) (w 0x2c462d28598950f 0x1c25b4c5451709 0x16be5c685af0b66 0x344a2d9c0b701f9))) (q (q (w 0x2d8a5e7cb8d003a 0x79c51e4b63971a 0x17dc5f94bdf93c2 0x343a5f4cb8d0bea) (w 0x76a5f9cb8d003a 0x1694038425d84ba 0x19da60acb8d0b52 0x7400d8c43808e)) (q (w 0x32265c689090032 0x1c264ec4130ced 0xd241a582370266 0x7aa65bcb8d0df6) (w 0x1eda65cc4cd099e 0x2682686c4c91ada 0x92c4044d0f8e0a 0x125e5c684969a27)))))) (q (q (w 0x13a038cb8d00e1 0x2e34026404f971a 0x12de5c684b6809b 0x1ee2336cb8d0cd9) (w 0x2e343e347b9971a 0x1f2e5c687ca8f8f 0x1f723e8cb8d0fa1 0x2e3444e47dd971a)) (q (w 0x23665c688d8913b 0x6200ecb8d0039 0x2e3400d4019971a 0x23b65c688ec8037) (w 0x23f247acb8d11e9 0x8fd971a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(7,14757800630218742456355),(8,15089733908562725355524),(9,74054897792156997778620560),(10,136904298799288),(11,855784545857093782),(12,113261375897747),(13,113261375938718),(14,113262785314974),(18,963876983758012502),(19,1387139475112747028),(22,210470662604424519479910858758),(24,127006143865001),(25,314316026546823540438706257258051848606577444176052228),(26,93091900048575592447320089),(27,569519521387309359252769357974),(32,106663500726409),(33,106663500767378),(34,106663836401810),(35,109414427410578),(37,145140367032329),(38,1376393),(39,1638537),(43,102816686727318),(44,3383639),(45,16712114228),(46,12617969311018801291286),(47,139653010489403),(48,15089778950057228369924),(49,4464548966684518973457),(50,76775939702581303783628841),(51,1531270607449301012),(52,103366958043229176145305673),(56,13691617436),(66,14942214005766452543494),(67,20770729053268071102268319071845089284),(68,14362566807),(69,106663500832914),(70,106664373272722),(71,113812473921682),(75,1062978720179380399),(80,14094897809208430493775),(81,1008921229187940551),(82,1067476271016558792),(84,12987079838376420630608),(95,134155586429075),(96,837767947586076827),(100,208915598319661),(106,10182836931263069331474),(107,10182981046451145187346),(109,10470203538),(110,14228357269),(114,93696436745360302324047897),(119,228706942304350),(120,10256777031044749778962),(121,12618144956902162472982),(126,100066162565266),(127,117658348609682),(128,117659959222418),(129,117659959279767),(131,25502392397),(132,123156577591392),(134,20737663036),(135,34897589212001704645165698500570675879250696912900),(136,119989023854011543407607812),(152,968380583385489559),(161,11437553315291949621270),(164,16980476129),(167,15495535255487798001684),(169,1269909),(176,13422764084),(182,210015244001311),(183,12617969311019002544150),(186,856739739813442738857416294421),(187,1058469622456909985),(188,115463853326510728799469599),(191,9187514495933093601479),(204,1297054836638056472),(205,3219739),(207,15436030004),(210,123156108132508),(212,123160134688926),(213,1139544861982859477),(214,27985420396),(216,1342104577746755623),(217,1103504516601798815),(218,12544182333624451407892),(220,1400997),(228,9371909829042063024217),(229,11275280408),(231,12986944725439729885215),(232,855785096552505507),(235,8302039257394988941488),(236,11275640994),(237,11544076450),(238,11544101029),(240,1008922878186037335),(242,123159329726664),(245,2089281327771555914135819929124868),(246,1139527816733540498),(247,10847144907794660253730),(248,17114579103),(250,7010591510958326489251),(255,9408852909016816779440),(259,819750800968704162),(260,1035923583082487970),(261,1035927981531660455),(262,1035927981531652258),(265,855784546461147305),(272,871596833895011703874713255960),(273,136355146301539),(277,90069069184355891866329122),(282,129758144077987),(290,1144037463138041908),(292,31243054427912282425159634401272026868148097925142),(294,118479416146543790858043398),(296,1513254010252525640),(302,12684927138),(307,7748737179928536990979777939333202),(308,129208120172745),(309,1121531012356432031),(310,855786745484386458),(312,130305551278274),(313,11437233557518980341782),(316,4683302148164747874172463977097869418901323780),(323,15436415028),(324,23575750731575332442406918),(325,1697910392141578320),(326,1058466323385409690),(344,140201558532148),(345,134705678377151),(351,38386752472045791952150553),(358,571993285255278369058466283664),(359,16712106073),(367,28413003779760660815593492),(369,3416373),(371,6288116494234482923782149209735209),(375,1062978719843836079),(376,28412966877251568434323481),(377,140204713124055),(399,66526963769396),(401,127008761110703),(403,169328549183493),(404,38388006945224995593953350),(405,12655038424156780027926),(407,1040449725718405270),(430,208915598368797),(434,36573253062157757671997462),(441,136905574064329),(442,113261375897652),(462,9408681751339450286230),(466,792702260404273240),(474,129756332269729),(478,7527127369369139798160),(487,990912328639266975),(496,63475652987732343903125651),(497,138549740404857),(502,11953868503918762827842),(506,112163609419970),(507,116561924366530),(508,116561924391109),(510,12617996333166656823363),(516,12027664488512367419458),(517,12027736546106405347394),(527,963883583378350274),(528,1035941177416278210),(529,1035945575462789314),(530,69521204585165703364550792),(533,14966972585),(538,995399983804268701),(568,15827792847988184399940),(570,13624737989),(575,1679536),(581,12765570287405265018909),(583,871611341004851583027524468768),(584,1099007515788984483),(587,1058470169930973340),(588,12618072894360322195535),(598,3925063200119968980309676610664108356343480324),(600,129208120066218),(603,139103053766828),(610,767561210961707746907247755289),(621,120895902762751938202714130),(632,11400367093718708535338),(652,1144051210926161979),(653,56830784599541612548205444186784448537),(708,819721656460541977),(712,1058464123421769780),(723,963155738054457713162245505030),(727,123709890928812),(729,100066162565269),(731,1139544861244350608),(732,139103993241744),(733,21103076649220553042591711637287256068),(745,193137688850243785514731831302),(750,1947346557762028715567063146561542),(755,17114603735),(766,1144037465621479638),(768,9371954918370892693679),(771,1053912139242987572),(780,8191327264458147487945),(807,128658297348243),(809,8438017250203577189429330403844146),(813,11363640236558076231700),(822,16980541659),(832,756651470199521301),(845,210564865810485),(856,1062978718233223331),(870,1139544861915701392),(890,237501088940082),(904,127008761307339),(910,13872708214693944533032),(923,136904298897591),(936,14351864145614343290884),(937,12544222866021097578521),(938,14499438098204019703812),(939,7768477352751300588094965812428804),(940,14647012050793696116740),(941,127008761372873),(942,92367097372725),(943,16711950549),(944,14794631044877875544068),(945,15089787958356128956422),(946,11363577187812761837597),(947,3449209),(948,1117010361305341977),(949,1697905443735109652),(950,3547445),(951,1544788004810981408),(952,9777116656828877504516),(953,14315015698961427202052),(954,517250301749835605489713145393023891324932),(955,14610163604140780027908),(956,38094646038151463995753657945095232084282968162308),(957,14942204997467551956996),(958,130869835760325128897200163),(959,14351918195407746891782),(960,116561655308372),(961,14610172612439680614406),(962,127243058301481241373081635),(963,126034132481866612198375459),(964,210015244394575),(966,1873567271356948535),(967,3252501),(969,544983937114873861),(971,109962438058024),(972,1582161660512826952449269436645382),(974,569519823655680271254642270358),(975,3449113),(976,3121493),(977,3514649),(978,3547417),(979,3186971),(980,14056689230934203318292),(983,13909268418326325510214),(984,17613853160288775911932482322849480708),(987,1693419986183954488),(988,16980213949),(989,123313754401981196552126482),(990,233103042428978),(991,227055728476210),(992,572025879535640670),(994,136905573990583),(995,2072789),(997,16980484252),(998,3186987),(999,3219755),(1000,1067481769648562348),(1002,231453774987314),(1003,235302065684530),(1004,3514711),(1005,3514715),(1006,15906726044),(1007,3547451),(1009,3449175),(1010,3449141),(1011,14499523693536048365572),(1013,1531272257522278419),(1014,1121530462130856105),(1016,3449143),(1017,93997598262078939068661795),(1019,3547447),(1020,12617996333166656921670),(1022,14130629347210840129606),(1023,3416379),(1026,3383643),(1027,8523413675636835025058),(1028,188185324230183448801647394820),(1030,968378385838825619),(1032,3137917),(1034,1103511114074251439),(1035,3416411),(1036,2711877),(1037,3219781),(1040,4612231013362437890104),(1042,3187019),(1043,3219787),(1044,128657827389637),(1045,12618253041644019048533),(1047,229254751731762),(1048,103367843446410118131474505),(1049,1765455589385273416),(1052,981891382267494490),(1053,873800593164091450),(1055,2089023),(1056,3449173),(1057,1058470170803527855),(1059,463922444504834121),(1061,15532581896812766052374),(1063,873790697559441448),(1065,1035934577795940454),(1066,113261375897624),(1068,102265051635863),(1069,900826588974825544),(1070,25703719020),(1074,3514721),(1075,1053948976305422442),(1077,3416421),(1078,3449189),(1079,3481957),(1081,3449191),(1082,3481959),(1084,3383659),(1085,3416427),(1087,3481963),(1090,1144020968852832382),(1091,274854729019061305799199555590),(1092,1116999371088609400),(1093,8265069193209423577184),(1094,1135020367473262716),(1095,873801144262352950),(1096,954869784503271508),(1097,139100771770522),(1098,15503909059),(1099,129207784521901),(1102,139103322218668),(1103,11363757331797856657449),(1104,1040455771756970130),(1106,9187518980837935972488),(1107,819721658540924933),(1108,136354475982937),(1110,116560783286356),(1111,67707741978670179422249049),(1115,242662847204281874212022796308),(1116,127008761045163),(1117,123159664599129),(1120,1013430876934693071),(1124,1035941177416278213),(1125,1693419986049638456),(1126,1062978719843754157),(1127,139102181236912),(1128,1720444883556876367),(1129,38386973832974676466769945),(1130,115463853326510728799469615),(1132,139103053717676),(1134,139104597016737),(1136,8375794705192021311634),(1137,1693419986854780953),(1138,8670825501388973662362),(1140,7969961829224152318098),(1142,129207784521884),(1143,15704285236),(1144,76775054691294352141205650),(1146,8670987632625430446243),(1148,1927017100693637863179502787624964),(1150,1058470169796698268),(1152,828762948696006679),(1154,37782916625420250870333460),(1156,113261375971486),(1158,229256563482677),(1159,557140121031371536258101895318),(1160,1139544861982810256),(1161,38388006895682099480059957),(1162,117659019305046),(1164,9002984002601856041117),(1166,8670951612625645363363),(1168,981884780365406231),(1170,93094003481842737564024886),(1172,15503769795),(1174,136354475868249),(1176,12654718666383810674710),(1178,113261375897751),(1180,1099007515990450354),(1182,6288116494234483031871838868660265),(1184,1720444882952609847),(1186,1144042956669296749),(1188,756671264362012712),(1190,990912328840634522),(1192,7637866384454172639403),(1194,38387453497865138430525490),(1196,756671261677363240),(1198,37782510954694210216222773),(1200,8523409190180961566774),(1202,12618144953603694714902),(1205,119860459299015),(1207,116559507824724),(1209,127006881996969),(1211,139104060137651),(1215,13422108696),(1217,103366625956796554161872921),(1219,1144031961552691283),(1325,12215083159),(1326,1117015867253227609),(1327,1040440377856123049),(1328,8523413693780588945577),(1329,129758144274627),(1330,8080529691030267969683),(1331,14462598659850004201478),(1332,1582191371073917402547305542893572),(1333,8523409194030192017609),(1334,1720444884026351671),(1335,8707921659766834151596),(1336,15839396009),(1337,3383607),(1338,3088695),(1339,927841590474686518),(1340,1724175665335251888982071854546948),(1341,71335294326897291684176051),(1342,14499483139698522718212),(1343,1582216129875072045039775274549252),(1344,927843789497942074),(1345,2089135),(1346,17114521759),(1347,549710061984640715829470773394),(1348,3137877),(1349,102266125508775),(1350,1099007517198532786),(1351,1764723158218520291320311362822164),(1352,9335115455275315191962),(1353,139103993348298),(1354,2810197),(1355,93694961032856553415655449),(1356,1008898681950609445),(1357,846779546229530778),(1358,999920078253678739),(1359,123151745458197),(1360,9409509658877594095524857010892727743852979470340),(1361,1878054926387961875),(1362,139104597156043),(1363,17114292399),(1364,1630363545428901930),(1365,136903694672041),(1366,1630371791967707210),(1367,129206173786275),(1368,1121518367436087446),(1369,16643334151),(1370,11363757331797856657444),(1371,1747441190875791432),(1372,9187518998432269516950),(1373,136905574064343),(1374,968391031363518614),(1375,1531273906991308805),(1376,136354072313897),(1377,12986944728738331992137),(1378,1040455773166575782),(1379,1558298803491758106),(1380,16711606451),(1381,314466089897996495039922421782),(1382,3383611),(1383,1784990710425858906342686292344840),(1384,1720444883154165822),(1385,138555109474428),(1386,16712106167),(1387,16980582583),(1388,3383679),(1389,16711852215),(1390,3137913),(1391,3416405),(1392,999917878962200774),(1393,2793781),(1394,240186060320548843008305692697),(1395,1720444883556851791),(1396,3514709),(1397,210564597612600),(1398,127008761045161),(1399,127008023060646),(1400,1013431976714739913),(1401,228706539470904),(1402,15772475590),(1403,4464508429339667660820),(1404,569483248557709473859642834972),(1405,16712106153),(1406,8670969634171383210138),(1407,136900540416136),(1408,27985420348),(1409,15502958631),(1410,102761941686060354120359961),(1411,3691405317),(1412,1697905443735224388),(1413,128651249950725),(1414,127008761110697),(1415,210015244378174),(1416,8080633286467893411994),(1417,14647124667723489001476),(1418,1720444883154198590),(1419,13208440772759499882534),(1420,1720480069539602519),(1421,136905573982409),(1422,136905573982421),(1423,16711868629),(1424,1531272257656758277),(1425,1121500773169422486),(1426,129208119910569),(1427,136903627808952),(1428,3416445),(1429,16711876821),(1430,186922882998277),(1431,12175256455500821782597),(1432,136904298897592),(1433,14093884482798926389303),(1434,1067474620406661264),(1435,1062978719844098255),(1436,104466222612649),(1437,309512516130751096919064748057),(1438,38387859321727862213951544),(1439,1144037464950333535),(1440,15237582610421116452943),(1441,127008761307337),(1442,17114579127),(1443,115465402853035462605004832),(1444,1121517267924459716),(1445,13893181616),(1446,13893198000),(1447,1724931989905801248),(1448,113262516822174),(1449,103365905473687),(1450,8191322758109673889942),(1451,13423149159),(1452,126457260343398),(1453,15436677288),(1454,229253677752355),(1455,102767881979058179667566646),(1456,139104597278877),(1457,936859236700815528),(1458,12618009845614873600022),(1459,121510263562434),(1460,103366958043230825345597513),(1461,136905573720233),(1462,1933481),(1463,127008761372879),(1464,855784546461098150),(1465,15503581347),(1466,8523224525002375504008),(1467,1040432131049070728),(1468,100067571908759),(1469,999920078253891738),(1470,127008761233447),(1471,57491281268285435705404506314727538692),(1472,93090424327064095132295193),(1473,25502392427),(1474,103366958029716727928602697),(1475,104465417109565),(1476,15772475463),(1477,1693419986250801177),(1478,145),(1479,57430913249739798144680103),(1480,7343049350197241128486661276581930),(1481,11437260579666835972118),(1482,93694961005834405559975961),(1483,242664660703714292890232872985),(1484,208915598762044),(1485,1724210337328127398455371941068804),(1486,117571246064808974679588868),(1487,187475122028604),(1488,1720444884026662999),(1489,70730351788226115544768659),(1490,1720444882751512638),(1491,127006882062499),(1492,106389051217824415880568857),(1493,1531272257656758292),(1494,9187302805307043135638),(1495,15839535311),(1496,4685914397519326462002),(1497,1135035762918129836),(1498,1531272257656758340),(1499,125731753624171893032935449),(1500,119860189937705),(1501,125731495252644226545369113),(1502,103366625961301253300871193),(1503,3088727),(1504,8265123247402617921620),(1505,1004407183126167711),(1506,2810167),(1507,3137847),(1508,93090424309049696622772249),(1509,1121530462063894712),(1510,23690453100),(1511,7600842277073078861864),(1512,572025879535648862),(1513,25703718972),(1514,1053937981860438183),(1515,2892119),(1516,71335294236809355748401306),(1517,208915598368821),(1518,1040453574143418569),(1519,8486511180284925648935),(1520,127008760996003),(1521,1099002567986733239),(1522,230905831325756),(1523,15532581896262875619353),(1524,9408956492909703970936),(1525,1720444883825385534),(1526,29622150964808873643917362),(1527,128656686538949),(1528,15705358435),(1529,9150512897751291936888),(1530,1121517267924459668),(1531,102266795630643),(1532,1531277205727518793),(1533,1896069325031907378),(1534,242662544862056434120058617881),(1535,126458064961609),(1536,1040435979809480854),(1537,1531277205459083332),(1538,130307363242181),(1539,124808261599429),(1540,1720444882482815007),(1541,15495828025202067570717),(1542,16643334161),(1543,16711966936),(1544,11585127268431583174682),(1545,8523251547150365376681),(1546,121510733455532),(1547,126458065264724),(1548,15101141168),(1549,981901272838471763),(1550,1117027413669011668),(1551,16711614553),(1552,963886876610732116),(1553,68010268694084402667577494),(1554,562982392772861993),(1555,15033704603),(1556,1040455773166624934),(1557,7969961829224622350486),(1558,8670825501939333480611),(1559,1720444883825385566),(1560,136903627710648),(1561,1720444884026318895),(1562,4612231013361833705528),(1563,954810955395948567),(1564,15503999047),(1565,855787295844130979),(1566,12618469214426132832278),(1567,1459212463790161989),(1568,1013414382380908701),(1569,1040438177691877522),(1570,232759326963731764562383650841),(1571,1004407182857732255),(1572,1062973221681627297),(1573,12618144953603694714950),(1574,93091900048575593386844185),(1575,1720444883153936415),(1576,1720444883153903647),(1577,11437481256048577101871),(1578,208915598319645),(1579,1067481766225600674),(1580,8523395679382549422282),(1581,8670825501939333480621),(1582,855784546461098134),(1583,1013431976714674336),(1584,963886874597425235),(1585,7010609527555859161247),(1586,139104597401788),(1587,25301065835),(1588,103367622112502831380881433),(1589,2576106206630961587887512691720217),(1590,855787295642722459),(1591,8043735249083731468372),(1592,28317832031714857941190544562782150670487830790150),(1593,8523409190181431484612),(1594,11437373172956055117849),(1595,129208120033446),(1596,139104932954299),(1597,127006881996963),(1598,14966972592),(1599,123160268906652),(1600,139649252049017),(1601,1053942376752324662),(1602,103366625961301252495564825),(1603,126458199482454),(1604,127007418859678),(1605,8080520683831013228691),(1606,12986944728738331615257),(1607,38387195198408261932539974),(1608,1062978718233125037),(1609,11437260581316170539046),(1610,1144037465285902431),(1611,981902375034560607),(1612,215427259018350417844965285913),(1613,8670969634721743126723),(1614,127007486189734),(1615,981902373021278260),(1616,116561655005225),(1617,119858042708058),(1618,117659019452502),(1619,4605253625684767295239665535438140985753780228),(1620,102265856663610),(1621,2842965),(1622,1878054926186668085),(1623,11275280436),(1624,126458065084500),(1625,38387010757986372278476850),(1626,139654621102206),(1627,74055377407511161772409019),(1628,2089298664070889265111775794298884),(1629,1531272257522516045),(1630,11363464596172608782381),(1631,12617996333166656921622),(1632,139653412798505),(1633,126455112474726),(1634,30830375736082308503060484),(1635,123151275712597),(1636,188180185373013794954013704196),(1637,963823652544626773),(1638,14351949740946371952644),(1639,13423149108),(1640,11363640238757300838436),(1641,1896074272699867186),(1642,9187446936989941137544),(1643,140201558261812),(1644,981897980142665818),(1645,136351924568105),(1646,1585320401457315857),(1647,139104597401820),(1648,1040435979809603753),(1649,58487999441027179177584921140598603780),(1650,1135044011670601782),(1651,11363577187812560371741),(1652,1703910586891928834940339568640004),(1653,12544177830023884349465),(1654,855785096552529943),(1655,16980582584),(1656,93694038668630720082337819),(1657,136901613240344),(1658,128657222557782),(1659,1531271707766464537),(1660,1693419986855043128),(1661,1099002568590778546),(1662,139649252048999),(1663,9150620958301275152491),(1664,139653413142654),(1665,1013430876934578336),(1666,15839396013),(1667,3791246477267991701467810099309557759476809732),(1668,1878059875398467634),(1669,34897276695309809632111743123459251721102380023812),(1670,4464553466435654320178),(1671,136905640345624),(1672,1540279456911474695),(1673,269893900405549592242462785540),(1674,1013428676904665224),(1676,215427259018350419494434127897),(1677,129207783759947),(1678,103366625961301253300936735),(1679,68623058633117540774133881577303752708),(1680,954855485818429480),(1681,187473309876274),(1682,1715923141182242890),(1683,16711876791),(1684,1896072073475285042),(1685,36573474427592991398363158),(1686,12618117933655130808342),(1687,12544222869319833788441),(1688,10470219925),(1689,170980635459634),(1690,1558297154224300058),(1691,104466222522528),(1692,138554371817629),(1693,945889557857503962288917987359),(1694,103367843513966311968006217),(1695,29319919505400515399163929),(1696,1751954682080706564),(1697,209463542431794),(1698,37783396461460141648576565),(1699,1040435979272667305),(1700,126457461932231),(1701,17114579131),(1702,16711852233),(1703,1004406083547381919),(1704,13087506581),(1705,2089143),(1706,963883583378350243),(1707,15385147555811403907122),(1708,11400367093168751435814),(1709,6896781869252243332683779398844436),(1710,11437233557519181594646),(1711,2089147),(1713,1531273906991308820),(1714,1062978719843836067),(1715,4464494904794943995929),(1716,1711436585125765173),(1717,1720444883556900943),(1718,207264519176242),(1719,15237262836703147900950),(1720,103366625961301253300871199),(1721,93090424327065194845323289),(1722,878304192523108507),(1723,12987079838376621965392),(1724,1906764406487333368679663697018905),(1725,11437553315291949621286),(1726,139104597278907),(1727,2793753),(1728,846827762958868537010020950038),(1729,9150409311109021220904),(1730,1148554810620690556),(1731,1040455772562374814),(1732,1040455772226830494),(1733,127008761438415),(1735,1035941175671111782),(1736,123156577640507),(1737,240186060320548843008305733657),(1738,7969948313477736579208),(1739,138549740404839),(1740,138551887888487),(1741,9039904513996642443465),(1742,7010591510958326538409),(1743,17114521807),(1745,9298167940976408625325),(1747,837761893560393765),(1748,563009333626552370),(1749,4612172461069052846130),(1751,1053963822665654466),(1752,9187491980683735875782),(1754,102266795622451),(1759,3615958201949028384818),(1761,1121520017173283017),(1762,8670956120623252308167),(1763,16711876777),(1764,136904298799273),(1767,68623971410890065106101430615932010502),(1770,11275132980),(1772,1933487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2268531 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2442166cb8d0599 0x2e343664911971a 0x16e65c685b88d9b 0x16da009cb8d0025) (w 0x2e3459a45b7971a 0xef65c683bc966b 0x221a5c6c67b1985 0x3292661c73f161e)) (q (w 0x138c270802503ee 0x329626e867b144e 0x29fa68bc6851405 0xdb40384d618882) (w 0xd9c038436f86de 0x8ec00d4d8d86d2 0x1bf465286728477 0x329626e867b144e))) (q (q (w 0x36864d7867f144d 0x1fb638385750fd9 0x2b821b6c36d18b5 0x225c5454c5b8ad2) (w 0x36b637e86b31b4b 0x164c099845300e1 0x36de26f8b7b1b67 0x2e2a6d9cdb30b29)) (q (w 0x7f417c4db98ab6 0x36f61cb87489b77 0x9022d3c6d90b4d 0x90635786ab0386) (w 0x9ec15d86c50485 0x1c40ab84350696 0x4fa6e0c48504b6 0x309c0be82bd0b42)))) (q (q (q (w 0x1c412a834d0692 0x12146e083bf02ba 0x37062648bec82fb 0x10a6e5c49f083d) (w 0x14e26e6c6490c8e 0x92166c205059a 0x9600e80190036 0x106c20e8019008d)) (q (w 0x22126e9c01b1ba3 0x3732442c019003a 0x1cd26ebc32f01f2 0xe1c1a54ddb8f72) (w 0x377e18a8dba9bbb 0x374a6f0c41b0cf1 0x374e20e8391071e 0x378e07d839105f9))) (q (q (w 0x37962ad85571321 0x36a6f3c40f14bd 0x186206dc5111232 0x1e9c09246198ace) (w 0x1e5e34387969bd3 0x7b615c82b703d9 0xe126f5c285040d 0x146a1c2c0851026)) (q (w 0xefa28dc8490fde 0x12043184813834a 0x6c4424ded88f6 0x326e2758c9a910b) (w 0x37be038845311d9 0x332e5128ccb1425 0x331c4c98549142d 0x72452b4ccb9996))))) (q (q (q (q (w 0x172c52041c9948a 0x19243814df19456 0x28f42e58a269be7 0x28b42e58a429beb) (w 0x365c5254df794b2 0x33fe67f8a4e9bf3 0x37ee4f884c913dd 0x28625efcbdf1365)) (q (w 0x1c0a6feca1b0c7a 0x1ab20dec679037a 0x19fc4d64dff8506 0x6a701ca191c03) (w 0x712702c39f0742 0x15844d14e078472 0x382e294841e9c13 0xeb638b83ad0c61))) (q (q (w 0x18c627584ed0119 0x23a706c05f13dd 0x2892707c4eb09da 0x7641314e118aa2) (w 0x98e31b89f883b3 0x17bc00e801911d1 0x181e30389cc9c27 0x23a6d3cda71381)) (q (w 0x1d125f7cbef07a6 0xa8c1994e158daa 0x26ba70bc9fb13a2 0x14e249ec9dd127a) (w 0x2fbc2c94e1994b6 0x13947094bef953a 0x290c2a38a2c9c27 0x156c2a089949c37)))) (q (q (q (w 0x387e074898e9c3b 0x181c5364e2193e2 0x13245164607937e 0x168c0384e23943e) (w 0x27ec5ed89d09c4b 0xaf415d88e89c4f 0x309c1df4e298e06 0x38b60e989d29c57)) (q (w 0x38be4fe837913d1 0x29044cf85551439 0x26542a589909c63 0x38d61bc89da9c67) (w 0x22a6dacbf71b69 0x4b409b8071046a 0x14d405b88e8826f 0x38de0d08d02846b))) (q (q (w 0x292a283c50716cd 0x2c144d04b678cf6 0x38e65168a1f13a6 0x263271dc67b1b1d) (w 0x10a71ec305061e 0x31ec4504e3f816e 0xaa44f34c7b9b0e 0x390e66e89749c83)) (q (w 0x39164ec8b8513c5 0x27c2636c15518d9 0x38746104e4797b6 0x28742a1899e9843) (w 0x2662610cc211456 0x285c51289cb160a 0x28a45de899c960b 0x289c5de899a9c3b)))))) (q (q (q (q (q (w 0x3060aa80c09c93 0x392e4fa85cb13e1 0x39360218045002d 0x295a4c3c9871441) (w 0x2ec0214df19be2 0x393e25384208177 0xbee484893505f5 0x38cc3b4854f1405)) (q (w 0x7b60f687028ed3 0x7845018e111425 0x180604a860083c3 0x26da703ce070035) (w 0x8fc1a84e118d0e 0x38b671689ba9c67 0xd42728c4a70cf1 0x29cc6ae4e538272))) (q (q (w 0x38ce15d8e329cab 0x2922616c2bb1859 0x2e1272bca0d0cfa 0x155c5034e598992) (w 0x396e0748d5c8aaf 0x39764e281d31359 0x397e1df82950039 0x2e564ed8b951325)) (q (w 0x3986500855d142d 0xee2731c6b713f1 0x2942732c29d062a 0xa541df4a518c6e) (w 0x282c34489b69ccf 0x39ae34489ba9cd3 0x39b62f085e30039 0x39be2f785f30039)))) (q (q (q (w 0xd32488c7051221 0x10c29b4e719b1a 0x34dc0384537808e 0x166a310c5a30c42) (w 0x34de275801d0272 0x8cc1178047082e 0x8ce272859b0276 0x155a739cb4115f1)) (q (w 0x368a2abce610aa6 0x115400e4da380de 0x39d61368c149cc3 0xda733c3891ccd) (w 0x389201bc01d126a 0xad44474e258b3e 0x942a5885a911f 0x152e00d801d0032))) (q (q (w 0xd2a5f9c01917e5 0x1bec13686fb0026 0x58c23b85c09cef 0xd2c2cd8c151c4a) (w 0x39e609d8a9d04da 0x164c099844f00e1 0x1cfa73dc4eb0b2a 0xaf46454e7d90ba)) (q (w 0xd0c22a859a9917 0x17d43a34e7f803a 0x3a0e60a8b7a9d03 0x36346eec2b51bb9) (w 0xc34188898a9d0b 0xd6415183309d0f 0x25b449985dc9d13 0x264c2b18a008bbb))))) (q (q (q (q (w 0x103402345639bca 0xdac39a4de581f2 0x3a3611b80709d17 0x3a3e1a583490266) (w 0x27d21aec35d0b75 0x645e74e9180be 0x3a4e2b08952979f 0x2ea26dbcc151b6d)) (q (w 0x29f441b8a6704a2 0xaf473c425180c2 0x193415d88f4906f 0x17cc11e801891eb) (w 0xaf473c828d06a2 0x166a5d4c4e50276 0xbbc69b4e958266 0xbbe325845b166e))) (q (q (w 0xaf473c83e10031 0x192c22d889687c3 0x27d45ed89ca9cf3 0x1b0c1ad87229d2f) (w 0x13d40698b9a86b7 0xd6c1ae4b9b89fa 0xb1e16384f886b7 0x7d21aecd8d1d1d)) (q (w 0xc5459c41f5856e 0x26c3094e8f8f72 0x172c5034e99813e 0xa8c4e54e9b9406) (w 0x20347264e9d93ea 0x3a8618a8e9f83ea 0xddc1bc8e8f13cd 0x193c15e87029d1f)))) (q (q (q (w 0x36341c483be8c9f 0x32463ee8c909d47 0x1cd2445c01d1115 0x276a752c6d106e2) (w 0x114c6ed4ea78992 0x1bdc36286ab0d8a 0xa540bb4ea98cda 0x3aae15187be82ef)) (q (w 0x2f0a141c2830695 0xaec1a74bc3831e 0x2be05780d69d5b 0xdac1c48e2b0695) (w 0x2e4e1828b929c57 0x3abe52185611341 0x3ba758c13b011d 0xa5c1dd40ef995a))) (q (q (w 0xc7c4e54eb3896e 0x15842ad8a16863f 0x7400c88909d6b 0x18b275bc3a11c0a) (w 0xe8c3a44eb98346 0x163e2c78e748747 0x166a73ac7dd166d 0x13b441b4ebb88ee)) (q (w 0x1d361ca874c906f 0x287c5168cf713a5 0xee614b83b89d7b 0x3afe1ca83971119) (w 0x263244bc459112d 0x27844ed89bf0ea6 0x5560aa80709d83 0x8422a813d0b35))))))) (q (q (q (q (q (q (w 0xe5c5f9413d8126 0x1a0c4d64ec3872a 0x1a0c4dd4ec59402 0x1b545084ec7941e) (w 0x1b545144ec99416 0x38d44f74ecb945e 0x3b3601080fc9c6b 0x264a690cd21135d)) (q (w 0x1f5a767c53f0a9a 0x1a244d74ed18fb2 0x18d42648d229da7 0x3af675e89a09dab) (w 0x16542c98d491c31 0x19f44f64ed789ca 0x3b6e21184a89db3 0x3b76180830b1319))) (q (q (w 0x26ca76fc37718e9 0x19fc4d44ee18cfe 0x1b3638286cc9dc7 0x692772c05f13ed) (w 0xa5c75983c30722 0x16b42d583190f72 0x1a244de4ee7896e 0x19fc7724ee99422)) (q (w 0x263a775c05f1352 0x37ec4e08da715ca 0x3bb66da8e0d00be 0xf0a777c47d0dd9) (w 0x3bba778c16302ba 0x3bc42e04eef890a 0x3bce14e8ef19dde 0x3bd631a83e91b7d)))) (q (q (q (w 0x2d5a77bcb571dc9 0xa747754ef98ade 0xc6c7754efb9de2 0x3440334efb9df6) (w 0x3bfe14e83a49dfb 0x28845098e0d0b96 0xddc1994e0d943e 0xa7445583c1159a)) (q (w 0x17c151835917b6 0xa6c6f74f0180b6 0xddc4fc83c118da 0x172c3ab8741185e) (w 0x3c04473896313e2 0x33da780c1190dee 0xa8c31a8f039a46 0x27fc51789871346))) (q (q (w 0x3c06613805b1e02 0x28b475e82a31da9 0x14ec7068f0113fa 0x165438a805b0e36) (w 0x383677d87150df2 0x2eca550c3031541 0xe3c49a8459093a 0x2164036806b18da)) (q (w 0x3b5c6a4853901f6 0x13942b785950b26 0x37d477f48598e36 0x38345258a4d1dca) (w 0x3bec42c871b0a76 0x1f544588e969767 0x289474e86350992 0x2ecc5218a17147a))))) (q (q (q (q (w 0x165242ccefb10b2 0x139477c853314b6 0xde46ac4bb39dda 0x27845ef889f1ab3) (w 0x27d452289cb1366 0xc5c7728bb31486 0x3bec42c82ff0636 0x3b644fb48598e8e)) (q (w 0x1bac31283c09767 0x8740db820d050a 0x2d5c142c29d0436 0x216438d8577009e) (w 0x15dc027828516b2 0x3122142c8590e36 0x9740ed83c304be 0xa7410d821d036e))) (q (q (w 0x28241f48c988c4b 0x26d450c899b144e 0xa8c1ac862516ae 0x13c1428ad500b6) (w 0x216438d856d0aee 0x216438d85771766 0x2d6633e89d8850b 0x31264d4868913d9)) (q (w 0xa146e1831b16b5 0x12ac219428590b2 0xc0c68c4c9987f6 0x366268cc2a906b2) (w 0xa1452588591b86 0x21660ae8190850b 0x264c5998bc718e9 0x285c4e289db1c6a)))) (q (q (q (w 0xc0c5474d999442 0x1e8467b4a8f81a2 0x2e72706c99b17b6 0x30dc5094b9d89aa) (w 0xb4c75587e0986f 0x3af6382866c9d2f 0x3b8451e4285850a 0x14cc6f285309dab)) (q (w 0x39244f14de58ade 0x26fc07480f29c93 0x14e2772c9cb1316 0x30ba0bfc53302fe) (w 0x19ec4fd4eed8b96 0x3bee33d8a4c9df3 0x350e1518d4317b5 0x3bfe7408ec30e95))) (q (q (w 0x30259ac2611669 0x119c59740c1867e 0x254604a8950867f 0x1da2597c4a71c15) (w 0x193447e47698e1a 0x2c4626f8b1091fb 0x1862034c54500d1 0x1b44682461989ba)) (q (w 0x396629f8e589c17 0x2412648c06b1921 0xaec70349058546 0x2d7e18b8b5e9c0f) (w 0x6f20bec72d02f9 0x1c240f641bd8c92 0x18862cf862083db 0x323a396cb351d65)))))) (q (q (q (q (q (w 0x1ce40324c8f880e 0x2c166658b0480cb 0xf82148c2911c55 0x2cb401943e18276) (w 0x12b666e84ac8067 0x1de2128ccdd04a1 0x337408747798056 0x5f60be8c78821f)) (q (w 0x2a3a596c5f31c25 0x16847734a8f8542 0x1dd636c877498f3 0x1de2019c53d0065) (w 0x19a46e047798996 0x3bfc52b8df101de 0x292451584c90546 0x384e06984f681df))) (q (q (w 0x27ea467c4bf119d 0xa1452e8a1d01de 0x3be1428a490c6a 0x344675866105ad) (w 0x1efc3f0883d133e 0xd6450e8a2b0992 0x1cd2715c2a314aa 0x1a7431686b5076a)) (q (w 0x283436a843f0986 0x295c527859310fa 0x3aa437c87d50cfa 0x1684264866d1dfe) (w 0x3aa643f87bc8d3b 0x2874524869d1c55 0xa144fd82a31456 0xa14524863501de)))) (q (q (q (w 0x134c2028bec81df 0x96612c86e8880b 0x269a34ec01b1121 0x6c42d4e2b8cfe) (w 0x1a72759c019003a 0x2e5a34ec019003a 0xe4c17d4ee78992 0x1a747738a77062e)) (q (w 0x17dc541802510aa 0x3b9e66585c30bea 0x2dac63e826b0c09 0x284c6cc805f053a) (w 0x268c5de89ea9b33 0x3c062648d429dff 0x26847178aa113d1 0x242c4c0894b14b2))) (q (q (w 0xbc2485c2a31e02 0x266452189e106b2 0x20444a0490b9216 0x28bc51689dd1c8e) (w 0x33dc4d148119216 0x181421589ba9217 0x2b545e4826b0616 0x38e470980e3005a)) (q (w 0x21243b6883d1b02 0x268465686f50f7e 0xa8c78089811296 0x2662135c4c91996) (w 0xa8c264826b1e06 0x12ac14e86ea84d7 0x28b44ae805f1543 0x3664408826b144a))))) (q (q (q (q (w 0x3af42e18ccb1dce 0x17dc5418a8084d7 0xa7c48048118bea 0x1efc18b8ad1197e) (w 0x20f44eb8ad900b2 0x263c29e87531a7e 0x27bc4fa881113fe 0x170c13589f11bf6)) (q (w 0x2a0c6c7426b81de 0x292a408c5f50bee 0x2ba47098ebd021e 0x1f5c43088bd1162) (w 0x20445268cad0faa 0x27dc29e84c90546 0x28f450c88ff144e 0x3bc2e1826b127e))) (q (q (w 0x1bac05286e484d7 0x1b363668bf0814b 0x31f4302818f188d 0x292a408c31b053a) (w 0x289c50c89f71c1a 0x9ae13586cd0c6a 0x3802480c4c30dc5 0x371a4aec5771b8e)) (q (w 0x2d5c312c31b0c4a 0x24524aec95d009e 0x3b4a5abc5771b8e 0x2d5c501804f0c4a) (w 0x1342124b579e02 0x15dc26184259b8e 0x2d5e5ab895c9b33 0x1f6472c8d99141d)))) (q (q (q (w 0x2d5c51684c90fae 0x9ac2f085c312ba 0x257675e82a301de 0xbd40fc86831351) (w 0xa7c6da8317071e 0x27b4200853f1b82 0x27bc54089f11b32 0x17842f185c312ba)) (q (w 0x33aa4aec0ef04d6 0x36644cd8a0907d2 0x27dc15187d715d2 0x257450c8a270992) (w 0x2576077826b0bc2 0xe3c5f881770781 0x266c17889e3062e 0x289c50c85c3052a))) (q (q (w 0x18d452583591b1e 0x5de2f085e30d9a 0x25740bb863513ed 0x29520bbc0ef04d6) (w 0x3b0c3a4426b9a86 0x31744f342f18bea 0x1d144dc837706f2 0x19b437d86690cfe)) (q (w 0x22f4079826b01be 0x295c6568dc11092 0x292407785c305e2 0xa8c50e8a2b0992) (w 0x5dc52e8a4113f6 0x9ae0bb8a490c6a 0x17845f982951831 0x212472c8a0d0bc6)))))))) (q (q (q (q (q (q (q (w 0x132452485c3195a 0x27ec13586351456 0x3bc0bb8a1d1492 0x17d42fb8cd681df) (w 0x9ac408805e84d7 0x24c2135c2851382 0x3bfc0f3830701d2 0xbc64f589bd1346)) (q (w 0x32ca135c0ef04d5 0x3bc4e846cd8552 0x3444d1426b84d6 0x116474a8e749263) (w 0x29763258cfa92bb 0x2d5e3a0837711e9 0x16b41b787cb0e61 0x3ada62ecd7d0b56))) (q (q (w 0x116c3594cb3873e 0x33ee22d8d3699af 0x18325d6c2b51759 0x17dc3a54dc1832e) (w 0x2a9c7408cb30d3a 0x17dc1d0874a8d3b 0x2a9c74083751967 0x3a0465988549c1b)) (q (w 0xa844f54e2f954e 0x391e15a82f49c73 0xe7272cc26d0485 0x7449a8a77111e) (w 0x132416f439d9212 0xab4155811085bf 0x44642087d509ea 0x2a9c7408cb30049)))) (q (q (q (w 0x267469f89e4911f 0x116470785989d2b 0x1d045448baa9c1f 0x9dc0434a898b96) (w 0x2e845688d1302da 0x1c843928e430c1a 0x218c45f8c0b1642 0x21243f18adf1652)) (q (w 0x2c8629e85cb01e6 0x364e4de8d931345 0x390e4f48d3f1341 0x1bc56a86f71bdd) (w 0xe1c15a835d00da 0x390a1aec70d04d6 0x3b02721c9d31bee 0x22fc42087d50542))) (q (q (w 0x38e41784eb79742 0x3444a9875685e3 0xddc5448ad10056 0x2b7c59480329513) (w 0x26fc77288490fc6 0x38e64ad891f13aa 0x245c41e88ab0065 0x34fc3df87d512a6)) (q (w 0x38e41788e2b0542 0x18d457d853d0992 0xcc2e58cfc8067 0xd7475e8e4315f6) (w 0xcc57d8ee08067 0xbc64568e008067 0xce386826b0066 0x2b4416e8c53110d))))) (q (q (q (q (w 0x3cc0508ba118a2 0x1fbc4248861117a 0x132429e82a11aae 0x27345268a4b13c6) (w 0x24fc4bc8a19147a 0x4e40d283c2910f 0x36cc2ca806b06ce 0xa7418d88111de2)) (q (w 0x2a2465b43679d7a 0xa6c6f7806d06d2 0x16c37b85cb074a 0xd9c7218cfd0a7a) (w 0xd7444380330df2 0x1c341358ebd0d1e 0xcc37c83671dc2 0x3af4347835d110e))) (q (q (w 0xd9c700870d04d6 0xd7444380330df2 0x3af4386826b0d1e 0x212456f8cba8067) (w 0x14f426480f31642 0x9b43008bd486bb 0x22456a8e7706a2 0xe1c18b82f71c8e)) (q (w 0x9ac0198887856a 0x1b5474a4a898e1a 0x13242e58e391d6e 0x1efc41e890a9643) (w 0x2c844ea89eb0542 0x2c862648bf11c86 0x9cc291835f11f1 0x2ef46b98a97189a)))) (q (q (q (w 0x2664233830301d2 0x1db441e8aad160a 0x1efc3f7884910fe 0x14ec68487bd0dea) (w 0x278436a8dc70542 0x291451f8a431daa 0x2c844e588fb12ea 0x2a241788bf10992)) (q (w 0xcc75e870d04d6 0x2d7c1c38cec85e3 0xa8442089e306ba 0x1c846d588b1053e) (w 0x29345238a4b0d6e 0xbc450c8a3d139a 0x9ac18e803317e2 0x38ba019cebd0e1a))) (q (q (w 0x170c1ce888b1a7e 0x3a043a58e0d1966 0xcc1c6869d1506 0x1d4a019c70d04d6) (w 0x1ea439242f19a46 0xf0c1c581a886bb 0x119e37c8714873b 0x9ac48a831b06ce)) (q (w 0xd9e0198a270e1a 0x1d4c53380270fcd 0x277413780d10606 0x221c34f873f132a) (w 0x21043f2887f15b2 0x22cc45585d10b9e 0x1adc5c187c11162 0x9ac1b38a291d96)))))) (q (q (q (q (q (w 0x24cc4b688f30e1a 0x28b451386351426 0xcc5128a2f1d7a 0xcc4478033138e) (w 0xbe2019c70d04d6 0xfe2135c043008a 0x35242c942f98906 0x166a1b3c4e50a62)) (q (w 0x14cc1eb83f994b6 0x37234ec4e50a62 0xe646ce47a982be 0x6c5964887856a) (w 0x3652447c5ef0be6 0x2eb21eac43907aa 0x17bc2f9852b1212 0x23ee18c8c3091f3))) (q (q (w 0x2a262cd8daf0b29 0x14cc208840d14b6 0x26a2582c4e50a62 0x35241fc4b218d12) (w 0xfe627285310a66 0x2cb62a8855f1325 0x2cb450085551321 0xc6444388f8965b)) (q (w 0x223e18c8887111e 0x166a248c2bb0921 0x30aa47cc4e51c32 0x24d25afc8e901fa) (w 0x1adc4e74bad81f6 0x30ae7638a4a97ab 0x281a65bc6831385 0xf6447c4ced8d06)))) (q (q (q (w 0x210c73743db87b6 0xd3a421c64b08b6 0x19f452542838506 0xa4c0fc821a99fb) (w 0x11f42428a709b3b 0x164c0998c790b82 0x242472684550b36 0x1394447888703ea)) (q (w 0x3ec1c3880d1c8e 0x1156019831700ae 0x5f6382817d1af9 0xa041a88c270781) (w 0x6fc104880d84fa 0xcc72384e517c6 0xe1c22a82b5062e 0x366c0e8801a8413))) (q (q (w 0x3ec5ad856f1bca 0xc5c01984e500ae 0x74622a83870412 0x7442f7880d05f5) (w 0x15c07d8e47056a 0x7461c38033062e 0x12dc39682970739 0x1c14488836b1afa)) (q (w 0x116c02142098636 0x1704099859b02fe 0xe24146803685f7 0xa365d4813b0716) (w 0x34dc12184771ce1 0x24c04881390116 0x11567798ed6873b 0x2684396c3031791))))) (q (q (q (q (w 0x27a415089d313d2 0xda406e480d93a6 0xc6c61840dd8186 0x74422a8033111f) (w 0x82601982090636 0xa040f9825d0691 0x86c10e8b511212 0x30c418d829d009e)) (q (w 0x1bec10485ef0be6 0x7ce019831b15f6 0xcc27282fb1dad 0x23e417780468413) (w 0xcc10484530d8e 0x976272828c8413 0x386410580130505 0x25740ee8421038a))) (q (q (w 0xaec326823f0922 0x368c12e82090046 0x82601984e51dae 0x976427868910b5) (w 0x17bc5d483890031 0x124412e428d8be6 0x6c1c4881485df 0xa34177825d05f7)) (q (w 0x8242f785f31086 0x7cc0e8803309ca 0xe241f042099d7a 0x139429b8e3f1752) (w 0x7c1c580fc85df 0x1a7452d82ef1cee 0xbbe27285331b36 0x210c14682fb11d1)))) (q (q (q (w 0x2c6c17785ef0be6 0xcc27282090ade 0x14e2104cebd03a2 0x397a146c0470086) (w 0x14e42cd84170182 0xe740d480fd02fe 0x39fa060c4e5051a 0x1c0c060838b0712)) (q (w 0x306272828d07b6 0x363459a847d0dc5 0x121437142ef8692 0x166c09985c105f7) (w 0xdc0bf8539093e 0xbbc1c5838901fa 0x30415d87030386 0x368c10484e50c9e))) (q (q (w 0x3af401981d11dae 0x7414a8eee8183 0x4cc70c85c1082e 0x20dc1ce8e77051a) (w 0xcc76b8da309ca 0x82406081d11d7a 0x4ec0098c8a85df 0x398420b88f88027)) (q (w 0xdc1218013051a 0x1394177838b0712 0x74476b8da30412 0x4e0608ebd0066) (w 0x240c4a1897b14fd 0x108424f82fa806f 0x39dc0998e190b82 0x3af40198ed709ca))))))) (q (q (q (q (q (q (w 0x4c01180c103a2 0x166c07e817e85df 0xe2410581c5068a 0x4c00f82ef0716) (w 0x30437b86fb03ba 0xcc2728ed71b46 0x4e75e81f303a2 0x216c427868310a5)) (q (w 0x30c3d482828183 0x5fe15e813b0032 0x2920e2cbd30e79 0x82e73781dd852a) (w 0x6a177c1dd0031 0xbbc06042fb83ba 0x17bc2f982fb0416 0x4e0f980330026))) (q (q (w 0x15bc10481d11609 0x4a060c0330026 0x372104c0331636 0x646ca82830a5e) (w 0x17bc27280210276 0x11fc6c640dd8be6 0x8e41c482950692 0x13406e8b5f0036)) (q (w 0x17bc2f982090df6 0x7cc009856f0182 0x4e01984e503a2 0x3acc060c689179d) (w 0x74606882d681bb 0x3bdc0f9c29d0149 0xcc00982850bde 0x15bc6e38eea8413)))) (q (q (q (w 0x4e01980130412 0x4c2f88d4b0509 0x16846be40138066 0x2440498cfa8067) (w 0x20dc719808a8413 0x36ca104c2090272 0xa846b9420b9c4a 0xbbe75389dc8473)) (q (w 0x39ea17dcb5913c5 0x97c0ed43db9c4a 0x105e3448eb287c3 0x37222ac04f0c49) (w 0x1c522f8c5e10bc6 0xa6c712862d076e 0x193e22a8b5a8c4b 0x3894316469d8026))) (q (q (w 0x1784375829b075e 0xaf453247a98976 0x210e2648982902b 0x1a72427c63d0d3d) (w 0x1092429c01306e6 0x3b2450444258aee 0x4c6e1869c90b7 0x17846cc864e8d3b)) (q (w 0x39da327c0130d3a 0xfe234ec1390316 0x36341198349070e 0xd9c6a4859f1c4a) (w 0x36c46e185df0df6 0x4c32785df0ada 0xa12119c8530df2 0x16c11981770bbe))))) (q (q (q (q (w 0x5de009870d10a6 0x3222119c67d1b1d 0x19cc10081bb1ca6 0x6c0238c7a8403) (w 0x20dc1048097003a 0x191c324828c850b 0xd9e3828c5c851b 0x2284099863115f9)) (q (w 0x82414287dd1b0e 0xf5c0234209906e 0x772142c5930ce2 0xe74338801d081e) (w 0x228427582851b46 0xd9c41b81770412 0x1c541d98a8683bb 0x4e473b834b15aa))) (q (q (w 0x77415d8b730036 0x8261b3883702ee 0x191c32480451885 0xec42338592873b) (w 0x363437186eb090a 0x106424f808f1876 0x82433987110ce2 0xd9c41b8177073a)) (q (w 0x6c09c8e768413 0x77415d8b731be6 0x824272828d16de 0x7760bb8367106e) (w 0x2282104cb510ce5 0x2e8a146c4eb09da 0x58c64543f99d76 0x822233c5c10486)))) (q (q (q (w 0x17060ee81770716 0x19c42cd84191d61 0x5dc14685c10e22 0x290c29e8a2c8c63) (w 0xeac2bc871a8c9f 0x36243388dcb0dd6 0x2dcc2e0809316de 0x5dc0ee86310046)) (q (w 0x4ec1fc8a9c83bb 0x254225846687f3 0x2a741fc859b1b46 0x1924322839d0276) (w 0x5dc1b381dd0dfa 0xce382803283bb 0x107a1b3c1bb0ce5 0x1ab21cec7130aee))) (q (q (w 0xe72225c2370d92 0x82c1ed86f909ca 0x348a105caf50896 0x1bec389439d8542) (w 0x8bc104861f0692 0xa3e048828f0dd6 0x741c58b531845 0x167c6c6829b051e)) (q (w 0xfe4450828507b6 0x5dc0ee820b051a 0xd3c1d38350850b 0x15dc20f86750376) (w 0x1be427287150e26 0x2dcc00d81391512 0x82c14280230576 0x28ba105c1dd02ee)))))) (q (q (q (q (q (w 0x284a142ca211216 0x371c026428f972a 0x18921edc5770876 0x96c71285930df2) (w 0x12ec38886eb0dc6 0x82e0ee81770416 0x96e04787a9106d 0xfe4046808b01b9)) (q (w 0x1c4c2bb8afb04b6 0x1bf432386490c8a 0x774019820b0dee 0x186c389403382ee) (w 0x82e13e867283bb 0x178c73680191141 0xfe672c835084b7 0x119e3028dd10ce1))) (q (q (w 0x2f8a2e0c8b91029 0x3a8a30dc3170366 0x1876375847f0c3a 0x6c12d4625852a) (w 0x97212dcd8b0c4a 0x106c10484670b82 0x96c302841503e6 0x5dc0198d8b0ce2)) (q (w 0x96e5b9801a83e7 0x5dc0198d8b03e6 0x119e011880683e7 0x24404582bd07f1) (w 0x170415d82008b83 0x204430d84671b16 0x178c2f98139031e 0x5dc0f980910066)))) (q (q (q (w 0x119c719880688cf 0x63c09c80910c36 0x178c0bb85f31022 0xa32233c03303e6) (w 0x63c23387010402 0xcc0bb8d8b03e6 0x2bec31285f083e7 0x1bdc01987130aee)) (q (w 0x1341ea420183e6 0x972146c4150ade 0x373447880451572 0x3272022c6490c8e) (w 0x18143008579040e 0x17bc295817e84bb 0x2bec389804504ba 0x1bf437b80330402))) (q (q (w 0x1160bb81f30c92 0x1120bfc2050ced 0x1160f986f715aa 0x11409c818f0b81) (w 0x7cc32386490c8a 0x3222019c1770066 0xcc0bb8aa71d02 0x4f2022c0331966)) (q (w 0x4f62cd859302ae 0x37ec4eb8983131d 0x7c20f9c9f113de 0x2bec06e42018bee) (w 0x1c1c7408d4d1506 0x301435942018402 0x97623a86af08ea 0x2ca43f1851b1909))))) (q (q (q (q (w 0x387c4eb43d59162 0xadc6f9446793e2 0x14ae15d8df288eb 0x17c652786b714a9) (w 0x1b9a300c6851415 0x97e14c821d04be 0xa6633d86851411 0x1b9a10bc04f042d)) (q (w 0x19f4506461b8956 0x101631f84048c4b 0x114c09687dd026d 0x4de64d85930b2a) (w 0xcfa318c46b0c15 0x262a31fcc3f1032 0x396a2c4ce3d0b12 0x26844e989e9061e))) (q (q (w 0x32246c74815945a 0x20665418be90cf6 0x1d1c2fb85f50402 0x322471d8bf28403) (w 0x214e08a8952906f 0x20662fa85f71031 0x267a450c6371d55 0x18dc68648f1972e)) (q (w 0x5ac082828891f3 0x242e33d8a3c9207 0x182c306848d1205 0x2eac3fc8d2d1a22) (w 0x2b7c02c88651816 0x226c44c88a30ece 0x1914576448d8992 0x206464481769207)))) (q (q (q (w 0x8042fa85f71506 0x17d631b8bec8403 0x15fa2e6c5cd1ae1 0x242a2fbc533082a) (w 0xfa450648198aa6 0x132445088669223 0x7400d8a8106ea 0x1fe2433c0250032)) (q (w 0x3ac02e45c98b92 0x24ca450c77f0ea2 0x5be01f803b02de 0x17224aec2a11a19) (w 0x8043a34407880e 0x228407582728403 0x17263bb87730eb2 0x18dc450c30512b9))) (q (q (w 0x8360db820c92bb 0x2662532c1bb040d 0x29fe75a89930aa6 0x2a1e5258bdb1399) (w 0x3f254ec3df09f9 0x4e454440fd803e 0x2bf63ec85229513 0xb92582c3d7083d)) (q (w 0x1b92581c82f1606 0x2872466c6c9119a 0x77c33b49119222 0x2d7e23b807096b3) (w 0x24164fd890513a1 0x2e564eb8d69137d 0x247435684790d65 0x10da48ec1c10dfe))))))))) (q (q (q (q (q (q (q (q (w 0x288a259c4130966 0x13dc5d1c4cb0992 0x2efe5df8d2c9753 0x17fe2ff82010c09) (w 0x181637f870107b9 0x86c10c829703b5 0x1e64006840a852f 0x208c2648cbf0a3a)) (q (w 0x6342ff400d8ec6 0x1e66388845e8817 0x27d44e08c6b131d 0x2f4e4ff89f113ae) (w 0x2c325f4c2c50e49 0x190c4174c058dee 0x281c2ac89988c87 0x156427c4c23965a))) (q (q (w 0x1a1452b4c4381a2 0x31ae6e38b5a98bb 0x31e6074854916c9 0x845588e4f0a69) (w 0x1c1c28880db016e 0x232462d40b789ba 0x2ac206dc093031a 0x1e762b484dd0f3a)) (q (w 0x344a06dc0db0b65 0x1c843928469028e 0x45e6bf81169917 0x306a64dc20b0dd5) (w 0x1a244ec4c1b9746 0x2ee44d84cb3934e 0x33ee1f48a0e9773 0x28d2688c9211445)))) (q (q (q (w 0x296269bca390d6e 0x38841754945928a 0x320c4f442eb9926 0x306c5d18a129907) (w 0x306e10386769747 0x261e4c382011745 0x285a6a4c5d50ff1 0x281a6b8ca250992)) (q (w 0x1a244c44d738d12 0x43c6454d879322 0x22c445f85830b0a 0x171c51c4d9990ae) (w 0x2b46ab4d9b94b2 0xb146a0882e815b 0x1d843c880ad01aa 0x92c0a6846f0ee6))) (q (q (w 0x132c392872109ea 0x2612056cb2915be 0x277a06ac9710402 0x368e1008d419aa6) (w 0x36be379830f05a5 0x19c23bcc7790e79 0x105458d8db18dee 0x14be29786709b67)) (q (w 0x8725dfcbbf0f6d 0x1c1c57d420d841a 0x14442408bf49bcb 0x2fce33d8bf29be7) (w 0x19062698641105d 0x22ba68dcd1b0b05 0x11c020854b1a2a 0x152e00d801d0032))))) (q (q (q (q (w 0x14ec2a588e10ce9 0x6c49a801d008e 0x31ea2a5c0191212 0x11c2a58889181e) (w 0x14ec00d801d0032 0x152442a42338466 0x10ec261888b004a 0x7400c80470082)) (q (w 0x8cc759853b0036 0x8cc7598d95157a 0x640238041126a 0x8ce29d801b003a) (w 0x34522a5c4dd11d1 0x2ae420b48898aee 0x105e5e789351212 0x9aa2a5c5690a95))) (q (q (w 0x6c00c83171592 0x18d4656426b803a 0x336417284cb0fde 0xa846c7817703ce) (w 0x22141bc8bcf0602 0x64448826b14ee 0x1f82457c01b003a 0x215420b8bc910ce)) (q (w 0x11c4578af503a6 0x29dc5e783010542 0x64448883b04d6 0x223220bc01b003a) (w 0x259441c866d113e 0x1fbc3fa82e30fb2 0x9442a8c7501d2 0xde420b87070a96)))) (q (q (q (w 0x6c00e80191076 0x2f3c18088850466 0x37220bc26b14ee 0x15bc29b454b9a9a) (w 0x180c42a82bf004a 0x29dc02380411112 0x7400c889104d6 0x152c0198cd90036)) (q (w 0xdd406e8417110a 0x6c00c804115fe 0x302019c909003a 0x6c00c804115fe) (w 0x34fa060c909003a 0x222c44888550b8a 0x30475988891a9a 0x7400c80470082))) (q (q (w 0x33641358a770036 0x30601983750402 0x37658f856f1b29 0x132c06e8ef51d65) (w 0x3040128b1f1122 0x33646c783750542 0x10401982011912 0x6c00e8019008e)) (q (w 0x661358a770466 0x1bb200dc29d1831 0x132c572401d87c2 0xce00c8836804b) (w 0x284020c2890c19 0x30600c8bf2808f 0x13d206ec82f15e5 0x1af439042338c62)))))) (q (q (q (q (q (w 0x1afc1af872284d7 0x367c54280188513 0x201413343759506 0x120c285426795b2) (w 0x14de2a7870e882f 0x1d022a5c5470c19 0x248a336c73d04ee 0x1af601d803d1aba)) (q (w 0x205c39086950b05 0x33a234ac6ef1652 0x2c01382d1029a 0x1ff45d2414d839a) (w 0x132c6d446bf8baa 0x1d6422285828feb 0x12b23fec2ab055a 0x20de2e38c510cda))) (q (q (w 0xca41ccaeb1281 0x17e42fd841512e6 0x215632288ec9077 0x12c2433c6450ce5) (w 0x357c2528e511b4a 0x1452442c6450e8e 0x15f2286c50d0df2 0x1456316862b0986)) (q (w 0x28bc1428a951dfd 0x83410d4285930e 0x8363838b6b009e 0x86e6c6838b077d) (w 0x130c444c6851421 0x1b8a445ca570dd6 0x222a446c6c70982 0x77c433488b853a)))) (q (q (q (w 0x22be09685989123 0x1b1c373847310a9 0x1bcc6b7485580da 0x3a429b83651132) (w 0x268c4548a2f0612 0x2c944f58a570eb6 0xfec43381df1116 0x295c44486450ce2)) (q (w 0x23c04680328a6f 0x134435f408b8116 0x23e2fb8538811b 0x13b627684eb0115) (w 0x358a2fbc38b0065 0x171c50b46bf973e 0x11e44b586709117 0x156450648e18c8a))) (q (q (w 0x158e2b1899f143a 0x23a601982071ca1 0x2832476ca7f1c61 0x1da4515899f0a9a) (w 0x14d429785308ed3 0x2426323841b0a5f 0x302219c3ef0865 0x1c82060c397072a)) (q (w 0x8fc75649359a4a 0x1c843d08d6292cb 0x1cb6150872c94ef 0xd2a53fc36b0691) (w 0x3640454a859b1a 0x2ae62e38bd081b3 0x260a564c5fb0065 0x28944cc8cf7152a))))) (q (q (q (q (w 0x297c6dd49839396 0x23961cc88e4952b 0x2482579c31500ad 0x148e28e85230b8a) (w 0x1d24553818f0065 0x139c04549218e8e 0x128c35944e989d2 0x1acc23c845c973f)) (q (w 0x1bf43564bcf8d5a 0xaa46998c9297a3 0x303e14289d497e7 0x19ca63dc7090b6d) (w 0x13c5ba4c898c92 0x34566028b6a99d3 0x367410a84310039 0x19dc64e80330526))) (q (q (w 0x76c10c401d83fa 0x746e5804f04be 0x3734324867701f2 0x304c6dd818b0ce6) (w 0x2bf43eb401d83fa 0x97e6e586ea8433 0xca149c2bd0115 0x17fa15ec5eb0bda)) (q (w 0xcac5de45eb831e 0x2752195c0e9060e 0x271c64f85cb0402 0x2a7654e84368bdb) (w 0x2d1257ec89313cd 0x25644d24c9f857a 0x349635b89b692b3 0x1b9264fc3a3193d)))) (q (q (q (w 0xec4777427d84fa 0x1cc43dc87050e2a 0x3852699c7050e5e 0x38746078d6f86f2) (w 0x332c76081f31c92 0x1f5c45f8ae90fb2 0x7ce5f88db50faa 0x19c433b86491bd5)) (q (w 0x303e2bc86eb085e 0x2dbc33b8649040d 0x363e0528095083a 0x363a6cac63705e1) (w 0x2cd41df8c0f0ade 0x1b4446c86c50fa2 0x1c4c69987cb02ba 0x364c4ea4c0f8e0a))) (q (q (w 0x10e07a80429b1f 0x3d64ff82a313a9 0x303e3828ad5181d 0x3a8c10d8b4b0065) (w 0x15bc5d18c9503e6 0x57425b87d10d9e 0x1c4c36888d90f96 0x2b5c5ad86c50e0a)) (q (w 0x1d1a0f9cd33181e 0xe5c1df4c0f98fa 0x364e3e5815d166a 0x364c01985ff0e99) (w 0x1f440f982f3181e 0x2bec69986c50da2 0x373433841f38e0a 0xcc0c8852d01ee))))))) (q (q (q (q (q (q (w 0x3de44a846118b2 0x19dc33881bf040d 0x225407b8b2f037f 0x2bec14a83ab16b6) (w 0x2c6c38a8713062e 0x12dc36286cf0e0a 0x1f2c0ae81570da2 0x3de69981f30dc2)) (q (w 0x28944ca8cf505e1 0x2d62179c9c71426 0x17d45f9846187f6 0x263c4ce83790c6e) (w 0x33dc71a8b028a5b 0x2b7c41787f711de 0x14b45de884910a2 0x36544ed452d9b6a))) (q (q (w 0x26fc4f08cf313ca 0x363c5104b03862e 0xbcc581852d148a 0xc5c1d5817d1b6a) (w 0xb3c17f8c951746 0x23640f987050e2a 0x1b443e884b701ee 0x1c520becd330d8a)) (q (w 0x36d41a582cf8756 0x19fc4cd42f3853e 0x2ba467b852d9312 0x2e8c1438e030fae) (w 0x2b5c1798da117e2 0x55c59a870502fa 0x3dc46c81f30f96 0x34cc36286d1096e)))) (q (q (q (w 0x1d2207bc1f3053a 0x1c140f980f7059e 0x5f615e874a81ef 0x2692061c0c30115) (w 0x2d820f9c9a90546 0x1c1469987cb01ee 0xa1e697899481ef 0x28144d886831465)) (q (w 0x16f475242cf89a2 0x265a037c06f00d6 0x2852179c9930996 0x23741e145bd9116) (w 0x23762da87b89117 0x310a581ccab0b05 0x26f259ac98907d2 0x1f5a5acc9b10baa))) (q (q (w 0x1e7c08a4c438546 0x31662218d60822b 0x27bc4c78d2f1381 0x7dc5624cab93e6) (w 0x28f43a989cc958b 0x34bc4e74d339336 0x348a6b0c99d146a 0x286a6c7cd2f0996)) (q (w 0xa840124d619ac2 0x35866b08a3e804b 0x2f0a6c9c6fd1619 0x244a129c29b04a6) (w 0x1a244d9491386f2 0x36961508ae49b2b 0x19ca6e6c6891359 0x2ef26d6caaf1b5a))))) (q (q (q (q (w 0xca308c61117ae 0x6040d44e0d8742 0x306a0c0c3c30776 0x37ec17841a9812a) (w 0x306e4c789f51382 0x385618c8c050e31 0x22945ba825703b5 0x30145e58475009e)) (q (w 0x2dbc05241db8632 0xa746e3856d0ade 0x95e0bb8afb0dee 0x11d66e384550af1) (w 0x2d341e081870065 0x3bc42ca8593184e 0x95c23a8dc91022 0xa7437b86f915da))) (q (q (w 0x3dc1008afb0636 0x12e421d425782ee 0xf562a483d49023 0xa5a452c3e10dc9) (w 0x379412b42979912 0x83404a80a496eb 0xc6c6e3829d0aea 0x2f2e3af8256841b)) (q (w 0x33da146c28d0eb5 0x63c1044c8995c6 0x374e6e986708413 0x102086c10d05a1) (w 0x21846058c090cda 0x2b7c4208ad91682 0x1b7a020c5cb107a 0x152a03fc07f0102)))) (q (q (q (w 0x92c664414b8296 0x123456c866c9c33 0xa4a246c5471132 0x2c243db42938576) (w 0x2d0215dc5410992 0x1eda584c4c90a82 0x1ebe26485410f5e 0x387651e88e31335)) (q (w 0x14845c280e91321 0x4025c2ce491c8a 0x308c50b40bf817e 0x34cc50c4c23965a) (w 0x56c0a889649a67 0x290c2e28a2c82a3 0x34453b4e1f9472 0x38964e38a23132a))) (q (q (w 0x4fa07fc01f01fd 0x84080401f803e 0x86010813e8203 0x22a053c0a70115) (w 0x2e4045413f8572 0xae6271808a8173 0x22a05ec0bd0115 0x3e4045413b8276)) (q (w 0x4d609a808a81f3 0x22a094c1290115 0xadc09f408b825e 0x4fe27082b8825f) (w 0x1a7215ccde7025d 0xad447244e3831a 0x239653d82928d3b 0x2fba273c4e71211)))))) (q (q (q (q (q (w 0x13a411a490989da 0x29ee2aa8dc0846b 0x4f22e0c1350b81 0x14f4203413d89d6) (w 0x131615484c4880f 0x192275c0f71d1d 0x172c56540658e1a 0x18462a486109597)) (q (w 0x1c0a5c2c5171709 0x15ac2974bef827e 0x191c3248e3e8a5f 0xa9c06582d49bcf) (w 0x38c633d89f69c5f 0x1c144fd86f7161a 0x1c144fd8ca913fa 0x2d9271ac9d713fa))) (q (q (w 0x2b46b14e3981be 0x1c7c38540ad95be 0x38ee71a84ef0e1a 0x14ca646c5d11919) (w 0x27c409b80fb0a02 0x19b454085c30b96 0x2846468a6704ca 0x27cc6d18b3713fe)) (q (w 0x275c37c86f7124e 0x228c432889915b2 0x315453e86b513f2 0x258c06486c111ce) (w 0x226c59487211706 0x27bc4e085611716 0x4de71a89f51c76 0x171c646866d010d)))) (q (q (q (w 0x219444c8ad9162a 0x14062b08b8b1146 0x4dc2808d5313fd 0x2ca439086c10e4a) (w 0x258c2b08b8b1136 0x38d44fa89d711ce 0x5b430641379382 0x5b40cc45018ba2)) (q (w 0x4de09b898e8333 0xc5c02c882b05ed 0x16c37d8cf7107a 0x172c38389ef0a7a) (w 0x27fc5688377131e 0x27cc6e981769057 0x1bdc1bb87410b8e 0x398409e4b378e0e))) (q (q (w 0x80c54080f90bde 0x4f607d8177040a 0x22c43928c8d010d 0x1d0433686c110c2) (w 0x171c53b8adf1082 0xbd409e89f31956 0x34418b8b3705ee 0x20ac4f8898f0aaa)) (q (w 0x1bec473896313fe 0x27bc02d89f513ae 0x38d409b89fb0e0e 0x27b209ec9d71aa6) (w 0x3440bb80671b66 0x27d44f7898f1956 0x263a415c05b0e0e 0x210441589f119ee))))) (q (q (q (q (w 0x16c4f7813d117e 0x4de09b89fb0e0e 0xc5c00a84751891 0x145c383813713ae) (w 0xaec2378720827b 0xaee3db889b1652 0x1c82067c0cf15ed 0x1edc44d8b290d86)) (q (w 0xc2406782bb14fa 0x239c4b184c90a82 0x1cfa237c9fb131e 0x299c1bf82eb04ea) (w 0x176456c8a7308de 0x1edc5df88990bb6 0x145c7108963124e 0x27f44fd898f0612))) (q (q (w 0xbae184898e84eb 0xc541dd446f93ae 0xae417e44758726 0x2b6460445d983fa) (w 0x2a0634289fa9057 0x306a59bc67d13ed 0x27bc3048ad51b6a 0x306c2bb89f49837)) (q (w 0x27dc31a87130ade 0xe7467b4bb39766 0xbc21cec05b027a 0x27d409b8c1b8542) (w 0x16c1ce89f10bce 0x27dc31a8bb3131e 0x27bc0bb89f30996 0x29ec6468124873b)))) (q (q (q (w 0x2a8c43287ab1a6a 0x22f44618111102e 0x15542e384cb117e 0x36646da82f08f57) (w 0x4444fe88631816 0x2b9c336878301ee 0x258c49387ab18a2 0x27dc265863511ce)) (q (w 0xb6c4fa85c70aaa 0x1efc41e84f68f57 0x239e4e08db501a2 0x239a53dcda70e59) (w 0xb6c4fb84cb0c6a 0x5dc4f989ef131e 0x1cb46e48da691cf 0x27046da87bf0fc2))) (q (q (w 0x1eac473855913da 0x27cc265863505b6 0xe744ff89f713de 0x521cec98f02ee) (w 0x27dc76c8015862e 0x275a3d5c39d13ae 0x1eac1ce813715aa 0xe765b58b5a826f)) (q (w 0x27b477185751b8d 0x4de4fb8137166e 0x1a62e2876f00d1 0x44a3b7cafb1891) (w 0x2f4a3d5c4f91afe 0x19c433983fb03be 0xa5e0fe829691cf 0x1dbe3838d4d0edd)))))))) (q (q (q (q (q (q (q (w 0x2704068884100cd 0x2c8259bc76f13de 0x27f439086b516da 0x27b459b88b101ee) (w 0x29ec4eb4b21931e 0x21143b68ad515f6 0x27d44f789c10ea6 0x15bc6fd898f0aee)) (q (w 0x27fa53dc76f1642 0x170c2e583770e96 0x34fc1508303152e 0x20f45398a7b027a) (w 0x27c46fd89c10ea6 0x15dc2b789f5131e 0x4f63b789ef1642 0x2ba46d98cf713e1))) (q (q (w 0x1cb434487e913da 0x369c18b898f13ae 0x371c4e0871b1352 0x4f409b876f13de) (w 0x4f625285ea826f 0x30144d4813719b5 0x326c6c4476f93ae 0x29ee37b89a98986)) (q (w 0x1bdc5418dbd1b11 0xb6c37b88e69643 0x4dc4fd85471642 0x239e3b789f513e2) (w 0x18dc4fc8c1d0291 0x11bc6da89ef1a1a 0x11be09b89fb0e12 0x2e1a13ac13704e9)))) (q (q (q (w 0x16bc0c787250536 0x27bc2b88d030c5e 0x68423789fd04ea 0xb6c4f88a7b0986) (w 0x239c59089ff0ede 0x263a13ac89b1652 0xbac4fd446f8a9e 0x11bc38742eb826e)) (q (w 0x27c409b89fb04ea 0x14ba13ac76f05d6 0xbae20a86f90dee 0x9d637b875b04e9) (w 0x3be2237c6f70eb5 0x9d613a89f7026e 0x2a2a297cadd1749 0x18be37b8867119a))) (q (q (w 0x1d1c35584a50181 0x5e23b7c6f70e92 0x2a02473c3050542 0x9d613a89ed026e) (w 0x2a062b2841d0a61 0x8605d81850041 0x860108185003d 0x1d0451b85c71481)) (q (w 0x22ac3b38ad90e1e 0x171c41c41859162 0x2c8625c86e295bb 0x2cde37184a10e8d) (w 0xc1c5b5c6b71339 0xc1c4d04b879a4a 0x274a5c3cb871376 0x2e964dd89a10616))))) (q (q (q (q (w 0xc442f8805b15a9 0x2e945b58d250616 0xca188cb871906 0x282a1c8c38f0722) (w 0x1adc50d4b878d6e 0x28a635b8a28974b 0x28fa5d9c5db1a75 0x30762e58bd38d6e)) (q (w 0x312635b86c3006d 0xca321c2ab0c85 0x17942f48cab9bb2 0x340e44a80f899b7) (w 0x32aa69dc31700ad 0x17c09b4baf975e 0x80402282571aff 0x170432386729b33))) (q (q (w 0x19c26d1c091040e 0x368c0118649083e 0x19da6d1c0930716 0x127c1d583b1171e) (w 0x32ac37186e5012a 0x2cca6d1c6b51b46 0x1adc7344bc7978e 0x374e35a8b6c9b4f)) (q (w 0x17a6ecc6b7148d 0x2c7c5144dfb8402 0xc446128d249c6b 0x2e1a612c71f1ba6) (w 0x10c43734e3b8d0a 0xcc13f8d9d12e6 0xae46098dbb0316 0xc540c5c1fd193a)))) (q (q (q (w 0x34454e44318d6a 0x21943058bd50956 0x33e444d88a315be 0x15ac2b78bd30be2) (w 0x14d45d285c30a76 0x2dac188832f0a72 0x10545d384e9009a 0x2e9c681871f0862)) (q (w 0x1ad43714a9d882a 0x357c4a24c138986 0x34dc41e80591a92 0x2e9402284c90ea6) (w 0x309409b85490e3e 0x28a45e98bd51a9a 0x1a1c2f84a9d953a 0x2dac6098a9d1a07))) (q (q (w 0x2e1c38f84311a4a 0x2d4433b4a9d87f6 0x304e1cd85c096a3 0x309409b4d9d974e) (w 0x34945ea8d9d1a06 0xca218c4310e3e 0x2e1c54e843102fe 0x5fc207892882ff)) (q (w 0x1ad4590417f970e 0x34920bfc17f170e 0x1a142f844318d12 0x369a54ec71f02fe) (w 0x34542184d0388aa 0x31220bfca9d02fe 0x7f433b44318cda 0x17942f48032953b)))))) (q (q (q (q (q (w 0x129c25185928bd3 0x1adc4a18cc29b3b 0x1b042e88c4900a2 0x10c2624cb0f0e82) (w 0x96a218c6c118a2 0x225409d864916de 0x33743618d0a84b7 0x2194605866d0d7a)) (q (w 0x1d9c56c8a731056 0x1e4c38788991146 0x2f4c3608c1d0a8e 0x1c7c6418305128a) (w 0x79423e85988f27 0xd2c6c686e3097e 0x139444a825b0526 0x5fc5ea87931452))) (q (q (w 0x96e10086b5175e 0xcc3428b21170d 0x1ad412d838919bb 0x369e1848b6a84b7) (w 0x320c60e85471072 0x36ee38f894517a6 0x1b9c71ec4b90065 0x3122721c29d12e6)) (q (w 0x324c13287f1117e 0x77c7218311040e 0x10543ad86770c92 0x25141bc8bd30cce) (w 0x36ec514871f1906 0x2ebc100825b1cc6 0x312212dc17f0d6a 0x1c3c44c8a7311aa)))) (q (q (q (w 0xaa41bc8bd30cce 0x1c7c0bf8c831cc6 0x96e12d8e3a84cb 0x2daa59bcb371955) (w 0x369c3874c498ac2 0x35dc43187671957 0x320c14a86e70956 0x251412d8d3702fe)) (q (w 0x2f4c624871f166e 0x1ad466e86b5175e 0x302c050843084b7 0x228c3b38ad910ca) (w 0x320c65585c71132 0x10c6624871f02fe 0x1c7c0bf8da71905 0x1e4c44a8a28966f))) (q (q (w 0x4e41a58bd50526 0x1c9413283530716 0x226c44c8b2915b2 0x96c0bf8b370e1e) (w 0x34dc39c8c490c12 0x1c3a132c71f0862 0x170c18884ab0516 0x25140f88b6d0dc6)) (q (w 0x1ad438f8c4904ca 0x130c71d425b84b6 0x1ad412d8bd30dc6 0x2a9c15e874684b7) (w 0xa2e6128bd484cb 0xc463a384a11241 0xc44218c28b026d 0x17c4188c6b50dc6))))) (q (q (q (q (w 0x2f223c9c71f04b6 0x21143df876d0cb2 0xc0c0688d63107a 0xa842658b6b0ab2) (w 0x1145ea8b871a6e 0x320c3af84c3174a 0x4dc35a86e302fe 0x1c7c12d85f10516)) (q (w 0x31e471a8ba49243 0x218c42087e31a5e 0x17c40bf8c831aee 0x1c5259bc71f04b6) (w 0x1143838b1f1b46 0x2e1c2af8b371a6e 0x1c7c12d85f102fe 0x307469f4c2597a6))) (q (q (w 0x36cc6a68a29174a 0x5fc641825b0be2 0x30920bfcbd30e3e 0x157c59b8d3716ea) (w 0x96c2f8817f170e 0x2f545b58bd30e3e 0x4dc490871f128a 0x1ad437184ab0516)) (q (w 0x1c7c3c9825b0be2 0x96e33184fa82ff 0x16ba145c4bb0dd1 0x5fc6ec455f9a0a) (w 0x1bb626186ec8f27 0x19ec3c94921853a 0x1dcc1928de8966f 0x20bc2c2816b0166)))) (q (q (q (w 0x14840a5854b1d32 0x2ce40b854709a2 0x2ca0a5c5f91591 0x16443287250496) (w 0x226c44c88a31652 0x352c21840b38b8a 0x1c7c59b85f10b86 0x25142e58e3482d7)) (q (w 0x1c7c59b85f102d6 0x371c33f8d248863 0x10c45e985730bf3 0x1c7c59b85f10f26) (w 0x2f4c6e18d028863 0x10c40bb8d370b8e 0x5fc2e1816b128a 0x5ae38f8b370be2))) (q (q (w 0x1ad43448901170d 0x372422a44319a4a 0x1c7c59b85f10862 0x33cc60f8d628863) (w 0x1f5469782a1058a 0x1cf40e288bf1082 0x34bc0564ac98996 0x35dc43188611082)) (q (w 0x30742aa8b6a983b 0x1b8c4a1897b0956 0x2c2c35a8ac90daa 0x34dc5d2816b17e2) (w 0x2cdc2f8817f02ee 0x10c45e987930e3e 0xc444a2443197aa 0x1c7c59b85f10862))))))) (q (q (q (q (q (q (w 0x1e4c2ba85f88623 0x1c7c59b85f10622 0x17c40bf8c6a8863 0x17e6218871f166e) (w 0x311469281df15fd 0x14ec5ea816b0d06 0x28a4200804f16d6 0x17c418885f90ad2)) (q (w 0x10c45c3871f166e 0xe74641416b8f26 0xc44383843102d6 0x5fc38f8b370be2) (w 0x5fe2408c0682d7 0x1d2a188c40d0865 0x3534659439d9c1a 0x36a2218c70715f6))) (q (q (w 0x10ce26889350d32 0x22c445f8c510ee9 0x1d2e32380f88bf3 0x1e4e4cb80d11429) (w 0x3b744c58307137d 0x1d2415987469287 0x1d1c1ca82bc8567 0xd2409b49458e92)) (q (w 0xd324bdc35306b2 0x19147144a2982be 0x3b341fa85109593 0x11409b45b38b66) (w 0x4142a54b0b80be 0x152e2b085c516ca 0x2dae200854d1909 0x11426f87070e05)))) (q (q (q (w 0x1bec380850a970f 0x19ec29b8a4c974b 0x312a5e9c70d1902 0x20ec5ee4bd587f6) (w 0x2fd40bf85109077 0x5fe26e85690e0e 0x29a260ec2b315f5 0x1efa073c0e701c6)) (q (w 0x1c1c1fb4c1f8542 0x10f421d83d106e6 0x141c71b4c258aee 0x13453d840f087a) (w 0x15dc261871307b6 0x7e0c3801e8a0f 0x61e77485071a01 0x16ca53dcc1f13d5))) (q (q (w 0x1c1c62d8535031a 0xd722d9c4dd0ad2 0x15a60fc13706b2 0x28ec18b8c499c72) (w 0x20f402289eb00b2 0x2b943a980f50542 0x15246a68a21130e 0x61c52289a30616)) (q (w 0x26f44ea81d31dd2 0x61e7748db3145e 0x3302625c2930e05 0x285a0c3c9bd030e) (w 0x32643fc49839306 0x300c29e83df0c16 0x316e6378a12937b 0x8c635682311bdd))))) (q (q (q (q (w 0x30a637c64d0d59 0x58c0af88af08b6 0x7f410a415f89da 0xcbc0c680fc915f) (w 0x4e454d40fd97ba 0x242441485989907 0x2bec0c3482989da 0x326609d834e9213)) (q (w 0x32ae1f78d510a21 0x268c0688303183d 0x296402280f51442 0x3d610089d501ee) (w 0x259a60fc201126d 0xc3c4a94cc18d0a 0x33ce32286ac99bb 0x2ad444f86811cb9))) (q (q (w 0x1a061ac82a305a6 0x6d669081b51355 0x250c4d383031311 0x8266c582089a03) (w 0x130c1058d55040d 0x1b9433986710976 0x241c534420b8dc6 0xc544574a69928e)) (q (w 0x8740db88a4915f 0x6de18d829d15fe 0x27fa10ec04f030e 0x310c51d8a7b1892) (w 0x28bc52681770c6a 0x1640c3831b130e 0xa1407a8c94914b 0x61c57d8c0513d6)))) (q (q (q (w 0x20f457488a513aa 0x14ec52289d50ea6 0x268c2b789871442 0x1c1c48440f5843a) (w 0x3d60c38dc701ea 0x229607a8bcb030d 0x3d410e8dc9030d 0x3d45e98a5681eb)) (q (w 0x284407a8c5c830f 0x123e247860c843b 0x18ba484c0f51969 0x1cd40ab86fb1536) (w 0xcc3dc807118ca 0x233413d849d08e6 0x1ab435586e50dc6 0x303213dc6450d8a))) (q (q (w 0xc2c4a949a381ee 0x74c04e80990422 0x1f7409988e0813b 0x258c1a784b10d5a) (w 0x77c04e87c9121a 0x268c4c0864510ce 0x24343e4421192b6 0x77c149809d12c6)) (q (w 0x2bd443384b107ae 0x125a470c9a31302 0x1f24486896306d2 0x125c448809c892f) (w 0x260432288e10422 0x1f22108c95b1346 0x219c0ef809d1602 0x256c4d1898106a6)))))) (q (q (w 0x866368020892f 0x25f45c3831700ae 0x19141c38ddd0d0e 0x1f244868963056a) (w 0x260443381df013a 0x22e40dd82071346 0x256c322820f10ce 0x25d204ec4970422)) (q (w 0x3a62108c53b1d32 0x25a424bc53d179a 0x1adc58d8d4d12da 0x141c07b89751302) (w 0xdc107868912ce 0x1cc03a807700a2 0x1f2604e805300aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1677910021),(6,255924100824383227276415687547757750397237235858669574),(7,14757800630218742456355),(8,15089733908562725355524),(9,1121522766086627540),(10,136904298799287),(11,855784545857093782),(12,136903023509662),(13,15101141161),(14,8523269561548874858665),(15,981889733067243675),(16,981889184720707735),(18,240187873819958730494038016025),(19,1387139475112747028),(22,210470662604424519479910858758),(24,127006143865001),(25,13825851550),(26,93091900048575592447320089),(27,579387977797812130688010534940),(32,56660919495866032364158155951760932870),(33,873798943896756375),(34,136903896236219),(35,520009945263114716914831270363861405073414),(37,145140367032329),(38,1376393),(39,1638537),(43,102816686727318),(44,3383639),(45,16712114228),(46,12617969311018801291286),(47,139653010489403),(48,15089778950057228369924),(49,4464548966684518973457),(50,4686017964915714072617),(51,1531270607449301012),(52,31133418933302951343104032),(55,1139533865658515629),(56,13691617436),(63,1648378493627318303),(66,14942214005766452543494),(67,20770729053268071102268319071845089284),(68,14362566807),(69,873801142919995547),(70,4685882870672667492414),(71,614088083216772623535689056406),(75,1062978720179380399),(78,129208118747153),(80,14094897809208430493775),(81,1008921229187940551),(82,123159128375472),(83,13020446739),(84,12987079838376420630608),(86,8458074317238877317863678712791044),(87,10182981076687983411221),(89,62642404902179053321040163937266008068),(91,75264118746180303827042500),(92,106663500800149),(93,106663500800151),(94,106664641708183),(95,1099002568255127703),(96,140201558532199),(97,63475763668198435427893396),(100,208915598319661),(103,36573253053150557477511193),(106,8456454161),(107,10182981046451145187346),(108,959373384130732181),(109,5050889508714959228579277161291925),(110,4464553466985208807474),(114,93696436745360302324047897),(115,14456936645532034035208933836733857796),(119,69521315265632343302275125),(120,10256777031044749778962),(121,12618144956902162472982),(122,17047691390),(123,2072825),(124,968380584794800279),(126,8523364153085176234147),(127,117658684211351),(128,117660831891607),(129,117659959279767),(131,25502392397),(132,123156577591392),(134,4611956265194912890916),(135,4259959620605676836568078430245443832916262916),(136,8539877397150475430786502351699972),(138,127242689393615866515603464),(139,103064173001323283021463560),(148,873787398823321755),(151,13020618931),(152,968380583385489559),(154,873801142920011931),(155,16711630906),(157,986394983572717723),(158,1008928926440448191),(159,14295916706),(161,11437553315291949621270),(164,16980476129),(165,140202699579566),(166,419241834482153723785581903619685368332292),(167,15495535255487798001684),(168,1058448727709327517),(169,1269909),(170,112162871017627),(175,4766908531723662293540040319647894),(176,13422764084),(181,15704498285),(182,210015244001311),(183,1540348726211158023),(186,856739739813442738857416294421),(187,136904634491092),(188,115463853326510728799469599),(190,140202833592494),(191,9187500984034565619860),(192,1008927825183834288),(194,943385271601399076047504785464),(195,17047576702),(197,8707903644818099069097),(204,14094609578827983323160),(205,3219739),(207,15436030004),(210,123156108132508),(212,8523328116040544878754),(213,1139544861982859477),(214,27985420396),(216,1342104577746755623),(217,1103504516601798815),(218,6896549167658829980757673956933652),(219,16711491720),(220,1400997),(222,1099005316765892771),(223,1040440377788973224),(226,572025879535534140),(228,9372063005311704744025),(229,11275280408),(231,12986944725439729885215),(232,93090424327064095132254233),(235,8302039257394988941488),(236,71333560125763489681965218),(237,9187518998432873636009),(238,1121530462735163601),(240,1008923978503880793),(242,123159329726664),(245,2089281327771555914135819929124868),(246,9335070431924901658807),(247,10847144907794660253730),(248,17114579103),(249,102265856090152),(250,855785096552456355),(255,9408852909016816779440),(256,2089179),(259,819750800968704162),(260,127008761438399),(261,71335146770962400327155880),(262,1121522766086578345),(264,193529080651793),(265,855784546461147305),(267,900816693840101540),(268,29621929599373639917387798),(269,918837140133249183),(270,17047289982),(272,871596833895011703874713255960),(273,136355146301539),(277,90069069184355891866329122),(280,8707921672962852642972),(281,871612549930666694057675866189),(282,7969961822627082551445),(284,11363577188362450542617),(285,1058459173606678686),(288,8707921659766498508972),(290,1144037463138041908),(292,31243054427912282425159634401272026868148097925142),(294,118479416146543790858043398),(296,32154117735382785988146064872088966711526622806020),(297,122607157731487),(299,136903896236201),(300,129756332269741),(301,12544276909216625893396),(302,129206039650474),(303,963880284776317104),(305,128655343509562),(306,17114603707),(307,1022595298863129988764430721106),(308,129208120172745),(309,208915598762061),(310,855786745484386458),(312,130305551278274),(313,11437233557518980341782),(314,16443195450),(316,4683302148164747874172463977097869418901323780),(317,16980467943),(318,15839125671),(321,846779546229661850),(322,628938225310561773970174705717),(323,102766590310606224944177205),(324,1711436585058607149),(325,129757473267888),(326,9187518998433008001192),(327,767587509710524341666581987366),(328,9335061410429848117417),(329,13020651699),(331,1040432681274646664),(332,15436677241),(344,140201558532148),(345,17114767591),(348,1040442027123564713),(349,4612231001816760426552),(350,140202833862830),(351,38386752472045791952150553),(355,841825826218405933860268695589),(358,571995401465880107155968999574),(359,8486484168587598291027),(367,3468384250459064942612),(369,3416373),(371,6288116494234482923782149209735209),(373,1103508917400035529),(375,963886880704323638),(376,29622261631759766293725209),(377,119860995186712),(380,130306356609221),(381,126457260458038),(392,7969961830874359603395),(399,123153423212596),(401,127008761110703),(403,169328549183493),(404,38388006945224995593953350),(405,2576098778990725929651257982918681),(407,1040449725718405270),(415,1486237360290619461),(429,63140905975311754404091089074960515076),(430,4611956265194912890900),(434,36573253062157757671997462),(435,127008761012387),(438,9335110951675620638893),(439,139101912670395),(441,136905574064329),(442,17114800343),(450,311984466277931287501548421126),(456,13825990839),(462,1148539964596117678),(465,17114259631),(466,792702260404273240),(470,75264635295549513321283775),(474,129756332269729),(476,7010609525906256240800),(478,918838790206193823),(487,990912328639266975),(490,943339629854965154045613096985),(493,1121520016233668806),(496,15906152610),(497,138549740404857),(502,11953868503918762827842),(506,112163609419970),(507,116561924366530),(508,70729171052474814881349786),(510,12617996333166656823363),(514,3800452665933491101746),(515,12618036870511105581135),(516,12027664488512367419458),(517,1008928926440472727),(523,73753219744093997557760205),(527,963883583378350274),(528,1035941177416278210),(529,1035945575462789314),(530,75264118786712150382067913),(533,14966972585),(536,136903493337142),(537,309518561497818031448925069362),(538,995399983804268701),(549,129207784399021),(554,136904298791081),(560,15502729255),(563,963872587052957719),(567,134705678311625),(568,15827792847988184399940),(570,1148521271354851497),(575,1679536),(581,12765570287405265018909),(582,933445177628180499065159213141),(583,106397868775002447660253216),(584,1099007515789058211),(587,4612172460519297032209),(588,12618072894360322195535),(598,479133691420894650916708570637708539510788),(600,129208120066218),(601,8523328119890110873736),(603,139103053766828),(610,93696436884974090198638617),(621,120895902762751938202714130),(625,1103502317779673239),(627,127008090284227),(628,14430134434),(629,76472085123385532864782395),(630,14698569890),(632,11400367093718708535338),(640,14094897809208430493727),(643,1121523315909402792),(646,990910679573102740),(650,74961702850860256048349344),(652,1144051210926161979),(653,8437715154446058632630768436035609),(657,846816880043420845699504947270),(661,1099005316765802659),(662,15436415000),(663,1697926884614660158),(667,9372063011360159899774),(677,871613155279033729358605000725),(683,1008922878186299481),(687,1062973221950365904),(689,136353670561881),(708,12214804537),(711,67405768890801585246396594),(712,1058464123421769780),(723,117572721930475793989894150),(727,123709890928812),(729,75263565330341245471998134),(731,139104597319867),(732,16980467925),(733,21103076649220553042591711637287256068),(734,8265123246297402040404),(736,8633950029289935356063),(740,140706207402770414577313733230421839910680591713272024777334243332),(742,103366736641765695558180895),(745,193137688850243785514731831302),(748,8523301090044801261718),(750,529867354539100254012531130398),(755,17114603735),(756,123710025162926),(757,1008928926440472767),(758,117654254510132),(760,1135043461243666541),(762,32342234058941789287006258),(763,113262516986030),(764,571695480457185759645476436605634275753988),(766,1144037465621479638),(767,1008928926440472734),(768,128656283213930),(770,909835989534924979),(771,115461049885351560631246900),(776,240188780588227525095098417177),(780,999917329072120009),(781,15839133777),(782,1013432524255658159),(784,8302030249098034528444),(786,136352864600167),(791,1103511116825706667),(792,12986944728738331992133),(799,3320792278522405650501),(800,1878059874324602930),(801,1878059873988960291),(807,9298167937122211405909),(809,8438017250203577189429330403844146),(813,11363640236558076231700),(822,210015244501039),(832,93095110286487160137121845),(842,15385147566257703993435),(845,210564865810485),(846,1058448729051619482),(856,1062978718233223331),(862,1396215943801511943),(863,37782916769553033279799316),(870,4685914399168258334775),(886,129757473218736),(890,237501088940082),(904,127008761307339),(910,13872708214693944533032),(918,11363577185613537116185),(923,136904298897591),(933,8523418197379008184471),(934,17114579119),(936,14351864145614343290884),(937,12544222866021097578521),(938,14499438098204019703812),(939,7768477352751300588094965812428804),(940,14647012050793696116740),(941,127008761372873),(942,92367097372725),(943,16711950549),(944,14794631044877875544068),(945,15089787958356128956422),(946,11363577187812761837597),(947,3449209),(948,136353804779609),(949,1697905443735109652),(950,3547445),(951,1148552610993496167),(952,9777116656828877504516),(953,14315015698961427202052),(954,63140905975321729185755990396451733508),(955,14610163604140780027908),(956,69293757475222517906150688145845387270),(957,14942204997467551956996),(958,130869835760325128897200163),(959,14351918195407746891782),(960,116561655308372),(961,14610172612439680614406),(962,127243058301481241373081635),(963,126034132481866612198375459),(964,210015244394575),(966,1873567271356948535),(967,3252501),(969,981901273039544341),(971,13423149177),(972,8634116682268498550978),(974,75264118741675603815604374),(975,3449113),(976,3121493),(977,3514649),(978,3547417),(979,3186971),(980,123709756661951),(981,1785062519713513823463338049437704),(983,4464535452037144952888),(984,17613853160288775911932482322849480708),(987,1693419986183954488),(988,16980213949),(989,123313754401981196552126482),(990,233103042428978),(991,227055728476210),(992,572025879535640670),(994,136905573990583),(995,2072789),(996,1121530463136325649),(997,16980484252),(998,3186987),(999,3219755),(1000,1067481769648562348),(1002,231453774987314),(1003,235302065684530),(1004,3514711),(1005,3514715),(1006,15906726044),(1007,3547451),(1009,3449175),(1010,3449141),(1011,14499523693536048365572),(1013,1531272257522278419),(1014,1121513418693992617),(1016,3449143),(1017,93997598262078939068661795),(1018,4612172461069321281586),(1019,3547447),(1020,12617996333166656921670),(1022,65969957269496895192327180553950380036),(1023,3416379),(1026,3383643),(1027,8523413675636835025058),(1028,188185324230183448801647394820),(1030,11364329356575061483556),(1032,972891332456005768),(1033,8264997132316984983708),(1034,93701049143017294791647270),(1035,3416411),(1036,1035951067718426709),(1037,3219781),(1040,4612231013362437890104),(1042,3187019),(1043,3219787),(1044,70730278001244871763181722),(1045,1860056470931300383),(1047,229254751731762),(1048,103367843446410118131474505),(1049,1765455589385273416),(1051,4259921471595435753538658527372277394480087044),(1052,38387859308217061452742711),(1053,9408879927317589729449),(1055,2089023),(1056,3449173),(1057,12617996332616766644249),(1059,463922444504834121),(1061,15532581896812766052374),(1063,13355938164705535516714),(1065,84628054252200187905843208),(1066,129208120090800),(1068,67103537305263849730162838),(1069,9371999958214516793416),(1070,25703719020),(1074,3514721),(1075,15772475558),(1077,3416421),(1078,3449189),(1079,3481957),(1081,3449191),(1082,3481959),(1084,3383659),(1085,3416427),(1087,3481963),(1090,140203505017039),(1091,842274297670394025),(1092,139651399532665),(1093,1139544858761298096),(1094,15772426445),(1095,136903627710633),(1097,139100771770522),(1098,15503909059),(1099,1058470171944542381),(1102,139103322218668),(1103,11363757331797856657449),(1104,4464553466435654311989),(1106,139654688628862),(1107,819721658540924933),(1108,136354475982937),(1110,116560783286356),(1111,1040432131049070756),(1115,242662847204281874212022796308),(1116,127008761045163),(1117,123159664599129),(1120,1013430876934693071),(1124,1035941177416278213),(1125,1693419986049638456),(1126,15772434605),(1127,139101979877552),(1128,1720444883556876367),(1129,38386973832974676466769945),(1130,115463853326510728799469615),(1132,139103053717676),(1134,139103322218685),(1137,1693419986854780953),(1138,8707921670763829485747),(1139,115463853326546462927396895),(1140,571996610686721521227194974366),(1142,136354475966553),(1143,15704285236),(1144,5030334716937193721213767752572983),(1146,129205368479907),(1148,4464593998832300654642),(1149,1121514518205620393),(1150,129205166956700),(1152,15839535305),(1153,129208119845033),(1154,74960263567918360152178708),(1156,17047027838),(1157,126458870571104),(1158,229256563482677),(1159,557140121031371536258101895318),(1160,1117009269243183173),(1161,38388006895682099278700597),(1162,117659019305046),(1164,9002984002601856041117),(1166,1058465773025386659),(1168,129757473218729),(1170,93094003481842737564024886),(1172,15503769795),(1174,136354475868249),(1176,1143983580289343509),(1178,4612172458870298001482),(1180,1099007515990450354),(1182,6288116494234483464275679225823288),(1184,1720444882952609847),(1185,12214280233),(1186,2089185),(1188,756671264362012712),(1190,990912328840634522),(1192,932356736383549611),(1194,38387453497865138430525490),(1196,92367097372712),(1198,4464593998832300646453),(1200,8523409190180961566774),(1202,1058449279075770522),(1205,119860459299015),(1207,116559507824724),(1209,127006881996969),(1211,139104060137651),(1213,75262642835492876304490549),(1215,13422108696),(1217,67707742059698685341220919),(1219,117661972283475),(1236,1040455773837664414),(1246,7140255034238923755297643554332757),(1300,7010605014608973611157),(1320,138554169589859),(1325,12215083159),(1326,1099007516393103538),(1327,1040440377856123049),(1328,8523413693780588945577),(1329,129758144274627),(1330,819750801170038951),(1331,14462598659850004201478),(1332,5030334710891531416292169246457872),(1333,8523409194030192017609),(1334,1720444884026351671),(1335,8707921659766834151596),(1336,15839396009),(1337,3383607),(1338,3088695),(1339,4612172457220829257748),(1340,1724175665335251888982071854546948),(1342,14499483139698522718212),(1343,1139515171880190122),(1344,69823768117495333209653455),(1345,2089135),(1346,918838790139035802),(1347,1711506412301762619),(1348,579423041849166354041236054175),(1349,102266125508775),(1350,1099007517198532786),(1351,26297272802366881110859801),(1352,9335115455275315191962),(1353,139103993348298),(1354,8523287575947384266902),(1355,93694961032856553415655449),(1356,1008898681950609445),(1358,127006882062505),(1359,123151745458197),(1360,1384529),(1361,1878054926387961875),(1362,139104597156043),(1363,17114292399),(1364,1630363545428901930),(1365,136903694672041),(1366,1630371791967707210),(1367,129206173786275),(1368,1121518367436087446),(1369,16643334151),(1370,11363757331797856657444),(1371,1747441190875791432),(1372,4686036005156035502171),(1373,136905574064343),(1374,968391031363518614),(1375,1531273906991308805),(1376,136354072313897),(1377,12986944728738331992137),(1378,8523413693780588830883),(1379,1558298803491758106),(1380,604185772086536591399705919675),(1381,38386973837479376612474902),(1382,3383611),(1383,1784990710425858906342686292344840),(1384,1720444883154165822),(1385,138555109474428),(1386,16712106167),(1387,16980582583),(1388,3383679),(1389,16711852215),(1390,314473343563608158605127647287),(1391,3416405),(1392,999917878962200774),(1393,2793781),(1394,240186060320548843008305692697),(1395,1720444883556851791),(1396,3514709),(1397,210564597612600),(1398,127008761045161),(1399,127008023060646),(1400,1013431976714739913),(1401,102816619503766),(1402,15772475590),(1403,4464508429339667660820),(1404,569483248557709473859642834972),(1405,16712106153),(1406,9335169496819293945910),(1409,1535779156087423050),(1410,963883583579685063),(1411,3691405317),(1412,15237582628563058335823),(1413,9372067508911668363432),(1414,127008761110697),(1415,210015244378174),(1416,986405430141468826),(1417,14647124667723489001476),(1418,1720444883154198590),(1419,13208440772759499882534),(1420,1720480069539602519),(1421,136905573982409),(1422,136905573982421),(1423,16711868629),(1424,15839387849),(1425,1121500773169422486),(1426,129208119910569),(1427,136903627808952),(1428,3416445),(1429,16711876821),(1430,116561655111769),(1431,1004422027338637506),(1432,136904298897592),(1433,14093884482798926389303),(1434,102764893156103299461980200),(1435,128651250049133),(1436,104466222612649),(1437,309512516130751096919064748057),(1438,38387859321727862213951544),(1439,1144037464950333535),(1440,15237582610421116452943),(1441,127008761307337),(1442,17114579127),(1443,115465402853035462605004832),(1444,1121517267924459716),(1445,13893181616),(1446,13893198000),(1447,1724931989905801248),(1448,1040444776909365406),(1449,103365905473687),(1450,8191322758109673889942),(1451,14094370921041806483550),(1452,9371927866528571777064),(1453,15436677288),(1454,229253677752355),(1455,121509659377820),(1456,139104597278877),(1457,936859236700815528),(1458,12618009845614873600022),(1459,138553901154425),(1460,103366958043230825345597513),(1461,103366958029716177233043481),(1462,1933481),(1463,127008761372879),(1464,855784546461098150),(1465,15503581347),(1466,16711901353),(1467,1040432131049070728),(1468,100067571908759),(1469,999920078253891738),(1470,127008761233447),(1471,57491281268285435705404506314727538692),(1472,93090424327064095132295193),(1473,25502392427),(1474,846820507485345285507501449298),(1476,15772475463),(1477,1693419986250801177),(1478,15436415097),(1479,57430913249739798144680103),(1480,7343049350197241128486661276581930),(1481,11437526295343385714710),(1482,14020363265613897760822),(1483,242664660703714292890232872985),(1484,208915598762044),(1485,462798642244622948134849258319754435805188),(1486,14351958748145626693636),(1487,1058470171139170474),(1488,1720444884026662999),(1489,119861130461267),(1490,990910679573102771),(1491,127006882062499),(1492,12544767872494912315412),(1493,1531272257656758292),(1494,968387181864665239),(1495,15839535262),(1496,4685914397519326462002),(1497,115465033918149040544563231),(1498,1531272257656758340),(1499,125731753624171893032935449),(1500,119860190576730),(1501,125731495252644226545369113),(1502,103366625961301253300871193),(1503,4464535452037144838166),(1504,8265123247402617921620),(1505,122608164405407),(1506,2810167),(1507,11474446824332170059831),(1508,93090424309049696622772249),(1511,8670987648019868434602),(1512,129758144389290),(1514,12618469232568276025431),(1515,2892119),(1516,71335294236809355748401306),(1517,208915598368821),(1518,1040453574143418569),(1519,8486511180289757937703),(1520,127008760996003),(1521,1099002567986733239),(1522,230905831325756),(1523,15532581896262875619353),(1524,1711436581434712085),(1525,1720444883825385534),(1526,29622150964808873643917362),(1527,1099002568187986082),(1528,15705358435),(1529,29621708125842119395303462),(1530,1121517267924459668),(1531,102266795630643),(1532,1531277205727518793),(1533,1896069325031907378),(1534,242662544862056434120058617881),(1535,126458064961609),(1536,1040435979809480854),(1537,1531277205459083332),(1538,134705678049449),(1539,124808261599429),(1540,1720444882482815007),(1541,15495828025202067570717),(1542,16643334161),(1543,17114456240),(1544,11585127268431583174682),(1545,8633950027640399478943),(1546,121510733455532),(1547,126458065264724),(1548,15101141168),(1549,29622261631759766427967513),(1550,140204444541097),(1551,17113497607),(1552,136353804877913),(1553,123159531028569),(1554,9187491972986416210056),(1555,15033704603),(1556,1040455773166624934),(1557,1135033563357708412),(1558,1058450378654703779),(1559,1720444883825385566),(1560,136903627710648),(1561,1720444884026318895),(1562,4612231013361833705528),(1563,963886874127425559),(1564,15503999047),(1565,855787295844130979),(1566,12618469214426132832278),(1567,1459212463790161989),(1568,1013414382380908701),(1569,1927594522087743541),(1570,232759326963731764562383650841),(1571,1004407182857732255),(1573,1099002567986790587),(1574,93091900048575593386844185),(1575,1720444883153936415),(1576,1720444883153903647),(1577,11437481256048577101871),(1578,208915598319645),(1579,1067481766225600674),(1580,17780270328602092265278209970992627716),(1581,8043744303014377939028),(1583,1013431976714674336),(1584,963886874597425235),(1585,7010609527555859161247),(1586,139104597401788),(1587,25301065835),(1588,103367622112502831380881433),(1589,136904634466504),(1591,129758144053411),(1592,28317832031714857941190544562782150670487830790150),(1593,8523409190181431484612),(1594,11437373172956055117849),(1595,129208120033446),(1596,12618009845614806229017),(1597,139103322153147),(1598,14966972592),(1599,123160268906652),(1600,139649252049017),(1601,986391685037965471),(1602,103366625961301252495564825),(1603,126458199482454),(1604,1391660119317979161),(1605,940872211556024814508978601988),(1606,12987079838376420171801),(1607,4685936913868196036687),(1608,129206173687981),(1609,11437260581316170539046),(1610,1144037465285902431),(1611,981902375034560607),(1612,66195846807381092850811042),(1613,127008761315503),(1614,127007486189734),(1615,17114603703),(1616,116561655005225),(1617,119858042708058),(1618,117112149319766),(1619,4605253625684767295239665535438140985753780228),(1620,102265856663610),(1621,73752444949314405024686236),(1622,1878054926186668085),(1623,11275280436),(1624,126458065084500),(1625,109963377967158),(1627,109958075416617),(1628,2089298664070889265111775794298884),(1629,1531272257522516045),(1630,11363464596172608782381),(1631,12617996333166656921622),(1632,13422764049),(1633,7748194937405214223364851924860934),(1634,30830375736082308503060484),(1635,123151275712597),(1636,188180185373013794954013704196),(1637,123159665344601),(1638,14351949740946371952644),(1639,13423149108),(1640,11363640238757300838436),(1641,1896074272699867186),(1642,9187446936989941137544),(1643,1058470171944444074),(1644,981897980142665818),(1645,129757473398999),(1646,66524279119889),(1647,139104597401820),(1648,1040435979809603753),(1649,58487999441027179177584921140598603780),(1650,1135044011670601782),(1651,11363577187812560371741),(1652,8523296583146639065257),(1653,12544177830023884349465),(1654,1008916274606768169),(1655,16980582584),(1656,93694038668630720082337819),(1657,129758144553130),(1658,128657222557782),(1659,1531271707766464537),(1660,1693419986855043128),(1661,1135017065582338117),(1662,138553901154377),(1663,9150639029325103300719),(1664,100066832883765),(1666,15839396013),(1667,3791246477267991701467810099309557759476809732),(1668,1878059875398467634),(1669,34897276695309809632111743123459251721102380023812),(1670,4464553466435654320178),(1671,136905640345624),(1672,981902378725490711),(1673,269893900405549592242462785540),(1674,136904701305001),(1675,117661166936150),(1676,309511307094174456653900324889),(1677,104580754384253512579768402),(1678,103366625961301253300936735),(1679,68623058633117540774133881577303752708),(1680,963886879764799528),(1681,187473309876274),(1683,16711876791),(1684,1896072073475285042),(1685,36573474427592991398363158),(1686,12618117933655130808342),(1687,12544222869319833788441),(1688,10470219925),(1689,12544821921196320538706),(1690,1558297154224300058),(1692,138554371817629),(1693,136901748514966),(1694,103367843513966311968006217),(1695,29319919505400515399163929),(1696,140202363011126),(1697,563003834994483253),(1698,37783396461460141648576565),(1699,1040435979272667305),(1700,103367843459921467104993350),(1701,17114579131),(1702,16711852233),(1703,1004406083547381919),(1704,13087506581),(1705,2089143),(1707,15385147555811403907122),(1708,11400659827144530518054),(1709,6896781869252243332683779398844436),(1710,11437233557519181594646),(1711,2089147),(1712,12544839935595233575018),(1713,1531273906991308820),(1714,1062978719843836067),(1715,4464494904794943995929),(1716,1711436585125765173),(1717,1720444883556900943),(1718,207264519176242),(1719,115457101728133599696740407),(1720,1008923978503028819),(1721,123158724870185),(1722,878304192523108507),(1723,12987079838376621965392),(1724,1906764406487333368679663697018905),(1725,11437553315291949621286),(1726,139104597278907),(1727,1144051209583673512),(1728,846827762958868537010020950038),(1729,9150409311109021220904),(1730,1148554810620690556),(1731,13423149080),(1732,1040455772226830494),(1734,13691756731),(1735,29622261658783013325389849),(1736,123156577640507),(1737,127007754477737),(1738,123156577386569),(1739,138549740404839),(1740,136904231837908),(1741,9372081016405639307359),(1742,990912328639307975),(1743,17114521807),(1744,126458199867478),(1746,240186060320548844108018647065),(1748,563009333626552370),(1749,4612172461069052846130),(1750,8671010170416387408035),(1751,93091752596224042141425684),(1752,16443564230),(1753,136904701567177),(1754,12483739699),(1755,8670969634171584471212),(1756,1693419986049474585),(1758,2089119),(1759,3615958201949028384818),(1760,12986944728738331598873),(1761,1121520017173283017),(1762,8670956120623252308167),(1763,16711876777),(1764,136904298799273),(1765,963885232645791938),(1766,116559507521609),(1767,68623971410890065106101430615932010502),(1768,8523364145386782736542),(1769,1384557),(1770,11275132980),(1771,8523418197381021769911),(1773,139104060408012),(1774,103366643867802),(1775,1040432131183288470),(1776,1040455773166526630),(1777,968374537145335967),(1778,16711852201),(1779,127008827957397),(1781,860287595661549730),(1782,1013428677173092512),(1784,9372063005311704694879),(1785,616567892009077700153914794132),(1786,8486511197879192567903),(1787,9372081019710214209631),(1788,138553901514876),(1789,123160000528443),(1790,1053968770869780564),(1791,1062978719843868847),(1792,116559507677268),(1793,126458065649748),(1794,1148531167496462499),(1795,68311909709049317496742046),(1796,1143983582705623129),(1797,16980246701),(1799,8670960626971926872218),(1800,128654135730282),(1801,12544182333624451244061),(1802,1121523315305275561),(1803,94909827262544455701856282),(1804,2210970832121339823367378396381188),(1805,9298167937122211668057),(1806,13872987494497301348405),(1807,9298167939327274745951),(1808,963872578731434007),(1809,1135024768069632083),(1810,65894352938470170665074773),(1811,1711504210325905528),(1813,100066833260598),(1814,138549740404773),(1815,11363577186163292930067),(1816,126456320434234),(1817,1058450378587398298),(1819,1013430876934578335),(1822,114912455409822),(1823,106663500767381),(1824,1116992771199557683),(1828,846820508001854123969818067026),(1829,8265105217605241397306),(1832,1040455773703495846),(1834,15237262836703349227542),(1835,136354878521464),(1838,116559507521573),(1842,855787295575711904),(1843,103366643802272),(1844,128656283598954),(1845,138549740404809),(1848,918838790138970266),(1849,4605416964377704398882368157083777097883959324),(1850,1058470171944542364),(1851,9039904515644231999642),(1852,129207314702509),(1854,572025879535648830),(1857,999919528095088794),(1858,112162736890010),(1859,8120639529),(1860,11585118262331840045098),(1861,139104060407995),(1862,1058458075168858268),(1864,1144037463138041952),(1865,66526963769361),(1867,242661032893111665791353634836),(1869,8265105225301822791752),(1870,123157785346099),(1871,7932973754488771240105),(1872,968380585264734377),(1876,199567937781810),(1877,1860040527677186101),(1879,1135030259722166361),(1884,1013431976714698909),(1887,1148556457270567036),(1888,12544794892999473119286),(1889,1148554258247311480),(1890,954873083440455764),(1895,116554205945929),(1896,188572821504050),(1901,569519521350406864455985594562),(1902,100059383767081),(1903,11437841561061196996633),(1904,123156577443936),(1910,14093884488297558581335),(1911,14832738480),(1914,3800425642686123941938),(1917,139653412798585),(1918,1531270607449530393),(1919,846827760375927985049873080402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2268531 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6c4ba849712d9 0x1adc34489670a0e 0x1c14383898112d2 0xdc10787c90dee) (w 0x1d403b8051013a 0x3034029805500e6 0x2761f7850a806f 0x15401b867f15f1)) (q (w 0x1d4029807700a2 0xfbc5d2403780e6 0x33744ad420f825e 0x17142e580d4892f) (w 0x1f2606f885281ab 0x354031c49700c5 0x2246045807090a7 0x238601b801b12ad))) (q (q (w 0x25b2429c54710a5 0x23844ba885315de 0x268e660867b12f2 0x189a4ffc4bb0065) (w 0x319253dc4bb18fa 0x6844ff4a9b86d6 0x259a4ffc3bf0dd6 0x18a470c68511c2)) (q (w 0x25b45ee85c31d26 0x25e4470897510a6 0x2bfe34289670cf6 0x170c3d187c90a71) (w 0x154c38780631146 0x13a420a8aff12d2 0x26404d885312da 0x7dc3428967092e)))) (q (q (q (w 0xdc4ab867b12f2 0x18e47089751346 0x25f401b8c1d12ad 0x25f224bc98500c6) (w 0x255a3d1c06301ee 0x18c4be80371b8e 0x25f477e805a8f93 0x210457d885380c6)) (q (w 0x15bc431895312ce 0x2c9c4b487c90422 0x18c4be86090636 0x25d23e4c03712ae) (w 0x18c4be87c91576 0x156408b885291c3 0x26404d80d10606 0x2384175895312ce))) (q (q (w 0x15b44ad8e1512be 0xdc4ab87c912ea 0x25a208bc06312fa 0x1f244ba81170ebe) (w 0x254a08bc06312fa 0x45c4b68497057e 0xde4547895285d7 0x25c4022896306b2)) (q (w 0x18c4be896905d6 0x25b43d18981092e 0x45443142eb822e 0x14ec10880e90606) (w 0x1c1c3af871912a6 0x26404d831b05d6 0xdc4ab806312fa 0x257a04cc11712da))))) (q (q (q (q (w 0x18c4be80991a2a 0x2664ad803712ae 0x15bc08ac04f036d 0x255c031897d1b8e) (w 0x15140344117806e 0x261415f895a8423 0x254c08b896d128a 0xafc555895e857f)) (q (w 0x18c4be803712ae 0xafc5958968857f 0x25f215fc06312fa 0x259a175c0631656) (w 0x15cc2bb8969108e 0x25144c285d5057e 0x45c4b6806312fa 0x14402a809915f2))) (q (q (w 0x1cc03a805300ee 0x25a4697895a857f 0x1a442089670fda 0x183c2a4895f10c6) (w 0xafc4ba80d50c22 0x255c04d809f09a2 0x2be4031897d006e 0x1dc02880550132)) (q (w 0x25b4039807500a6 0x255a028c953022e 0x25c40bb8037041a 0x18c4be809900a2) (w 0xdc2b982ea806f 0x264028897102ee 0x12a01bc06312fa 0xa601b80290ee2)))) (q (q (q (w 0x3112025c70717dd 0xacc38a40518a92 0x1562ea82de80a7 0xd6445887e503a1) (w 0x127c375406397b6 0x10bc3754069814a 0xc6c38d8af5053a 0x3dc51b4073822a)) (q (w 0x19fc53889b880eb 0x3dc25f827b1492 0x12da03bc7b90d8a 0x3dc72b40999a0a) (w 0x320c5aa80ee8137 0x163414d803316a6 0x16b473a82310132 0x1bdc39a85b9096e))) (q (q (w 0x1dc39886fb0df2 0x3dc4e8827b0136 0x1bb403740998d8a 0x9ec04d85b90536) (w 0x2bf44fd406f8d8a 0x1f6c3ea8c430542 0x55c2e3858310ae 0x1bc44e80711482)) (q (w 0x10fc04c80750996 0x1cd431a85b9143a 0x1dc398876f14ae 0x292436289d10136) (w 0x1bdc355827b01ee 0x9ec04d80770e62 0x11dc355406f8d8a 0x1cc439a86f700de)))))) (q (q (q (q (q (w 0x1b1413d809b00ee 0x4ac228807080df 0x1d611f8237026a 0x347a03bc5ed1395) (w 0x2c243a0866d05c2 0x16469680eb15b2 0x9fc3a44099806e 0x152448b409b8dd6)) (q (w 0xfc622891e813f 0x2b5449140d5807a 0x172c48b854901aa 0x1c1c100894f1276) (w 0x5da06ac66702ee 0x35633380d50ebe 0x354077c67b128d 0x3d44a2893a81ab))) (q (q (w 0x1ec208bc5d50b8a 0x1c9436186c1028e 0x252c2c185850e42 0x1c00288c701ee) (w 0x205c594807d0012 0x213443a8b171092 0x134401d85d50a4e 0xfc01e80d5126e)) (q (w 0x1d4c48b400581de 0x24ac6a6891f125e 0x253c4a2893b0cfa 0x149c4248adf000a) (w 0xec01f80ef022e 0x1606a893709a2 0x1e5a283a30295 0x1d243a38dff0295)))) (q (q (q (w 0x24ac447891a8013 0x14499867d0cfe 0x1a2448d400581de 0x1449f8db31256) (w 0x24fc6d9804f036e 0x34448f40d5800a 0xe401d83e90f56 0x24cc497853f0992)) (q (w 0xa5c49140ef81aa 0x247c18583031236 0x109c0278005127e 0x253a077c0ef05fe) (w 0x3bc48b420d983e 0x220c5cc86de81df 0x3246228a7d010e 0x2e8448b8c0b123e))) (q (q (w 0x2ca443188bf1586 0x149456588490fc6 0xec463803f0b96 0x1f403d803d00f2) (w 0x24ec2a280f71296 0x24cc07780050ebe 0x249a01ec03701aa 0x21246af891f121a)) (q (w 0x24dc26881170a3e 0x151401e894f0402 0x3dc3af894b1276 0x354499803b007e) (w 0x172c106403d81de 0xec01f852516ca 0xf46a6892a80f7 0x18342358e1880fb))))) (q (q (q (q (w 0xca43a980a90e4a 0x231c01f894b1806 0x172c42f88ab00f2 0x132429e8e13129e) (w 0x24bc41e80d51266 0xbfc35e4079806e 0x1fdc03c8cef15ae 0x24bc29e87f910a2)) (q (w 0x253c2e5803f00fa 0x247c06a89331276 0x24bc6978916807f 0x80449b891f1a9a) (w 0xf4495893b007e 0x150c089403f907a 0x24bc48b8edd01a2 0x1d7c48d891f1a4e))) (q (q (w 0x1e6c01f8dc90aee 0x35449980390076 0x245a01cc03d1256 0x164497816f0a86) (w 0x1d7c06a89330072 0xf604f807a8077 0xe402c80d51266 0x251a01cc03b1276)) (q (w 0x245a01dc0390d0a 0x24aa01fc91f061e 0x1e601c89470d0a 0x246c03dc0391565) (w 0x24cc2a0816e80fb 0xf82043c039128e 0x22bc18a818b174e 0x1af448f409f853a)))) (q (q (q (w 0x105404f89230612 0x16401d80871256 0xe44a3889914e6 0x1ec48d8917125e) (w 0x247a01dc005127e 0x251c48b803b1b72 0x1d2a01dc92f0072 0xc545308a95174e)) (q (w 0x1f1c01d4087882a 0x27e3a680328077 0x251c3878561122d 0x6c03c40a98072) (w 0x246c054893b01ab 0x35403e407b80f6 0x226402c803c80fb 0xf603e893b00f6))) (q (q (w 0x1ec03ec1ad1135 0x2cda03dc03b1296 0x251c002893f04d2 0x24cc01d894b0072) (w 0x1601e807b00f2 0x1401c803f128d 0x132c2a98af6800b 0x19b460580468073)) (q (w 0xb84290403b800a 0xf637985cb15a2 0x304419b82470455 0x2d405887d3105e) (w 0x5e424d8c71010a 0x25041bc814311aa 0x143ff82a914da 0x367c04f403f806e))))))) (q (q (q (q (q (q (w 0x191c3248130808f 0x1acc2528bce80f3 0x27e72089fa80f7 0x283a054c7d10c59) (w 0x2f5c0e740b18d0a 0x19fc4c440d59766 0x45e01b81ea81df 0x5be002803716fd)) (q (w 0x62e01b80050ee9 0x29f20e7c0370ee5 0xdc3bb41eb806e 0x18601b8060841b) (w 0x1d82115c0370ef5 0xdc0424231806e 0xdc3b14085800a 0x143bf427f800a))) (q (q (w 0xdc3c14297806e 0xdc53342bf800a 0x143a842e1800a 0xe8e002875885d7) (w 0x9e601b800504f1 0x421f4c0050ea9 0xdc6384011800a 0x14087442f800a)) (q (w 0x1401b8d0a821f 0xdc00285ba88d7 0x1401b824c892f 0xdc0028d06849b) (w 0x12de0028ccc8937 0xb228fc0050fcd 0x12b2016c005006e 0x1458944ad800a)))) (q (q (q (w 0x1401b8ca68a4f 0x1401b8dce8a7f 0x163601b8cb88a83 0x1d5a2ddc0371a25) (w 0xdc2d345ed806e 0x1466145a7800a 0x145cd4611806e 0x141c246bd806e)) (q (w 0x141284385806e 0x1bb601b880884a3 0xd6e01b800506b5 0x2e72088c0050221) (w 0xdc2e44719800a 0xdc64545c9800a 0x1401b8a788e37 0x1401b800c8e97))) (q (q (w 0x1401b8778801b 0x1d4600288368e9b 0x1ff20a6c0370299 0x140204755800a) (w 0x1401b85d28083 0xdc0028c588ba7 0x1401b85f88eaf 0x1401b80e68bf3)) (q (w 0x1401b80ac81cf 0x1d6601b8cc8815b 0x26201bc03714d1 0x18f410c4005800a) (w 0x26244db80e90a9a 0x26616786830802 0x26ac63a8bc516d5 0x26bc5ac89a51312))))) (q (q (q (q (w 0x100617581ce8433 0x16142c189410e35 0x18f642b88b1117e 0x1c6e4e384d11391) (w 0xafa143c287138d 0x31e401d47618746 0xe044248861117a 0x13445d8882f0faa)) (q (w 0xee431803a8ec7 0x334416a836101ad 0x1f943c783a3035e 0x19b401d82dd057e) (w 0xee07582a115a2 0x31540648ac319c5 0x22f44618b2910ca 0x20c45b285cd0076))) (q (q (w 0x15143b184d107fa 0x3243a8403b8542 0x2ca443188bf0e4a 0x151401d88490fc6) (w 0x15d44c8899911ae 0x21944de403b89de 0x6be245875681af 0x37c42e28201146d)) (q (w 0x166216eca411456 0x36323a8c4ed0276 0x90c1e78d4f089e 0x8c04884df182a) (w 0x38cc0af8070889f 0x4e41a5826d08a6 0x1d8e5cc8a5482bf 0x117c23984790dc5)))) (q (q (q (w 0x63c2c783cf0126 0x137c14980931512 0x163c0af83ce88e7 0x137c0c7818d02bf) (w 0x9b2239c4730526 0xa4c2398e830716 0x5ac39044738272 0x39dc0af83f888f3)) (q (w 0x137c37d84e30716 0x11cc01181390122 0x305411b8e7082bf 0x137c22d83cf1622) (w 0xf3e1c584730272 0x1694738824f0435 0x60c1c58139182a 0x113c0358d5087f3))) (q (q (w 0x137c1fc88290a26 0x57c23980230272 0x93c372406b879e 0x3a0c2d28e7104aa) (w 0x4e41c5806b16f6 0x270c6b489ec80d7 0x2dbc191803282bf 0xfe63418a3c879f)) (q (w 0x113e5018683144d 0xb821fcc3f9140d 0x159c1884473904e 0x138e2a48b848623) (w 0x1e72239c4730891 0x15144c840db81b6 0x17fa271c4e3170a 0xa4a2c7c0950122)))))) (q (q (q (q (q (w 0x4f435546058c0a 0xfec565413d8e92 0x288c6188a048dcb 0x3444208cf700ce) (w 0x374c390476f8636 0x1dbc4588a390ee3 0x2bea3b7cafb0e0a 0x265c3b7877380b6)) (q (w 0x1dbc6f28a148edf 0x2d2406d8bf48edf 0x1dd633f8a3281b7 0x35e42087e301ad) (w 0x2ca46ab8be91751 0x37c079884915be 0x17c09b831700ae 0x2b5402d87051472))) (q (q (w 0x18242778ba30ede 0x1dde07a8a230a7a 0x1a2450283171861 0x1dde3b789b10eee) (w 0x1dd43b78db31771 0x265a3bac76f1362 0x1ddc4ef89c91a7e 0x1dd45118609192a)) (q (w 0x35343b78bb88eeb 0x28ca3bbc775142a 0x1a2433f8a050a0e 0x37723bcc76f1362) (w 0xc5c02b83870042 0x8dc63781d88043 0x1de451841d98536 0x354c5fb47778eee)))) (q (q (q (w 0x28c40e98ae51abe 0x36cc5d18945142a 0x265c02982ff1a9a 0x1a24502867f1466) (w 0x27243b787771362 0x1de64d88ac10edf 0x39523bdc4131021 0x1bf4287477f81be)) (q (w 0x1a433846fd8dee 0x79412c4069853a 0x39e447286af1932 0x36dc24886c9046e) (w 0x8043b7425989be 0x1b262e585c501ea 0x3a6a3c1c9b3135e 0x34c200478f8d12))) (q (q (w 0x1f3c17040cb8196 0x1c1c6a682588f37 0x1ce464a85c3008a 0x4dc39c851884b3) (w 0x17a12cc2590e0e 0x4c022813700e6 0x9642e18747192a 0x4e2e1874701ea)) (q (w 0x3d43c18d4d0f1d 0x9663838afb0402 0x170c3c1c7471929 0x170c3a3425984b2) (w 0x32523cec0f50f1f 0x9643ce87391b32 0x17ec2948b5084b3 0x1c4c3a487471b3e))))) (q (q (q (q (w 0xeac63e45298566 0x1d1c3a480531d7e 0x33f460e8c2b00a7 0x34fc4e945fb941e) (w 0x29923cec9451486 0x103c5e782818502 0x191433986710826 0x361438947a38402)) (q (w 0x1e7467247ab80a6 0x15d470f8a2d143e 0x8044d087ab0ade 0x14c6c285fb128a) (w 0x17ee5e3814280a7 0x1e763c48297156d 0x283a3d5c5a7039d 0x37944dd86891a9a))) (q (q (w 0x283c08a8e6a8f63 0x13dc0a28584822b 0x22f440b88bf1082 0x1f4609a834a8f93) (w 0x35e45f80d71185 0x2ed427b83e50e99 0x21243f18adf117e 0x18345f389a08e9b)) (q (w 0x219445f87b1143e 0xd4c010460d9186 0x32b416c89fd0fcf 0x14c3bb84cb05c6) (w 0x37e23f6c7b1143e 0x1ff608a856f1b8e 0xc661bb83191645 0x27a44218d0f15f5)))) (q (q (q (w 0x360456880df0632 0x132c52c874d0c1a 0x14c5218d9b0eee 0x1ff43278a2d02ee) (w 0x292c6cb87b1143e 0x15dc6e38d968633 0xc6608a8a4b0632 0x27a2283cdc90a0d)) (q (w 0x287c57d8c051a7e 0x28b44d087b113a6 0x14c2838df71486 0x183608a83191b66) (w 0x1efc28e8b8914a1 0x193e16a87e100b2 0x1fb406f88491b01 0xa8c4fe804500ae))) (q (q (w 0x27a418b864f0de2 0x26ec716830b1a7e 0x141c5218df70c1a 0x3445168e230a86) (w 0x45450f89a11b66 0x14c3d8831913a6 0x265202bc0f700a7 0x2cd44d541158ada)) (q (w 0x264c1798ef48633 0x2782179cc231322 0x6dc6ca45439306 0x2d6a306c04f140e) (w 0x36c456a464f95f6 0xfec4cc8bbd13c2 0x212466587f90eef 0x11409b89cb121a)))))))) (q (q (q (q (q (q (q (w 0x13bc6b88259144a 0x3d43bb8d488f63 0x278441e8d5300b2 0x289454f89831ac6) (w 0x1ec43b78d7104b2 0xacc389477789de 0x289466387768567 0x3a7406f8d3a8eef)) (q (w 0x20f402c87bf197e 0x332c4c18cf713c2 0x35c412c8a251332 0x28f402d863509de) (w 0x2b542a147778eee 0x1ddc2778d7104b2 0x28f447d8ee08a87 0x1dde306854308de))) (q (q (w 0x1f843968dc71531 0x1ddc4f082a10f7e 0x18d43b784cb1332 0x16c2378177147a) (w 0x18342a1856f09de 0x150e30685431636 0x3b02306cc1d0f45 0x22f412c894105de)) (q (w 0x22c442084ef121a 0x223c3b980f517b6 0x14ec1d24773826e 0x1dbc2e38dc7053a) (w 0x3d42778773008a 0xca471247738a86 0x19140dd8bce8653 0x5ac04b8867040e)))) (q (q (q (w 0x104c20783290d6a 0xf4219432987f6 0x2b647608d610e7a 0x22c445588410fc6) (w 0x2bd40b584791c4a 0x1143b78ba30652 0x13bc02f8ccb026e 0x9643b9854301ea)) (q (w 0xbc4077403d9b66 0x16c71586350542 0x5dc3b784cb1636 0x150c3b9803d09de) (w 0xc1c0e98da481df 0xca402d87128653 0x3bc4da89e31336 0x13bc0bb876f0996))) (q (q (w 0x150c3b9803d0ade 0x16ec06880ac81df 0x13dc3908725020e 0x1f244208b29157e) (w 0x171c26588bf117a 0xd2c08080bc8653 0x1c4019812b0322 0x30b437184bf0972)) (q (w 0x2f639084790d6a 0x18d46288111057d 0x34cc7608abf0142 0x22c445a884110ca) (w 0x19b42778ccb0996 0xef401941018b8e 0x2f425f84b9076e 0x1c9435a83530dc6))))) (q (q (q (q (w 0xa6c14a81010e42 0xca43a08377074a 0x171c02f8ccb026e 0x150c3b980f50ede) (w 0xf40bb80ef0bfa 0x66c170403d89de 0x2dd42778b0a817b 0x81c0dd86ae81df)) (q (w 0x219c371827d03ca 0x1c8423c86b500e6 0x81c5578d7e8203 0x1aac36380a31936) (w 0x19140398af510ce 0x7965fc89d880e7 0xafc3ea8b070ea9 0x19b42a084950d32))) (q (q (w 0x5ac0f28c511572 0x20142c1843f00e6 0x22c4455884115b2 0x132c01e86670202) (w 0x3d4077876f0b8e 0x2fe442d40738a86 0xafc59681108203 0x23ac50486351ad6)) (q (w 0x19b426584ef17f2 0x150c07a8c510b8e 0x1ad41a98bd88223 0x796392843f0232) (w 0x22c42c185850e42 0x132c080811110ae 0x4dc39e874106ee 0x3d42a185c71282)))) (q (q (q (w 0x1c840f284788203 0x201445885830b0a 0x4dc080883d1082 0x132c3a0894106ee) (w 0x4062a180f50b8e 0x1f5436682a106c5 0x282411586351016 0x51c1258bf911d6)) (q (w 0x1c942c1858508d2 0x210459488170e42 0x132c08088bf117a 0xbec2a180f50b8e) (w 0xf4077876f00e6 0x2ac0a28124807b 0x270c068899080e7 0x40656c874281df))) (q (q (w 0x132c02f82570ee9 0x18d42a0411189de 0x2fc43b7868f0b8e 0x313c3df8c0504ae) (w 0x16c15180f500be 0x22f4455811103cb 0x150c277890d17b6 0x174a088c05b007a)) (q (w 0x160c2c28173092a 0x2b6440287410cda 0xd4c39281c51156 0x132c16d80218042) (w 0x13bc09b80450ede 0x16140b985d2838b 0x20143a0866d1ad6 0x71212bc5c715b2)))))) (q (q (q (q (q (w 0x4dc022876f0b8e 0x150c07a84ef0222 0x2b5401e4111807a 0x364c0ed403d8222) (w 0x7166a9803c8223 0xf20edc5290079 0x15e4159427d983a 0xace0ed803d09de)) (q (w 0x2d8c1fd8523050d 0x13d430583df0956 0x22d442087e310ca 0x132c2a187211162) (w 0x332c12c82010ede 0x5ac13e84ef03b6 0xacc0e2803d0c1a 0x17fa13ec52d03b7))) (q (q (w 0x2d2c3a380c1188e 0x9f4179829d0636 0x26344cd898b0542 0x76c01e820109de) (w 0x357c5fb40c1838a 0x332c724863505e2 0x13bc0e284cb03b6 0x34bc41e805904b2)) (q (w 0x8043b780c10a86 0x2bec6ea40c1807a 0x3040ed89cd00b6 0xf61ba803c8183) (w 0x2a9c6cf814b0739 0xf601e80c0838b 0x13ea060c8051a69 0x24020edc02f0056)))) (q (q (q (w 0x10f413ecc250906 0x15dc2618dc7009a 0x129c2124287807a 0x130c2838dc307b6) (w 0xbce0e9872c8567 0xacc026827d19a9 0x49213ec4c31b92 0x371425842b38336)) (q (w 0x219c57a88cd1516 0x188431642fb8c8a 0x97c3d483b1076e 0x15b4597841f1b96) (w 0x77430f859684bf 0x81c0488c9b1aea 0x34e412f802307ae 0x1c5433886730416))) (q (q (w 0x776389856d05f6 0x1f9456c8a6d1249 0x2ff212fc8b11156 0x262c4e383790992) (w 0x36d46b48b9511de 0x18cc5fd432982d6 0x25040bc81dd0bba 0x2b6436b86d9124a)) (q (w 0x22ac12f87e50fe2 0xbec73483291162 0x4dc6da856d05fe 0x5dc02287130e2a) (w 0x115438f86090b02 0x13bc01e894501ea 0x15b410541dd850e 0x1ad45ad86450e26))))) (q (q (q (q (w 0xf422a84790e42 0xa84667420b850e 0x97e26587d51966 0x1c4c39685d50229) (w 0xc640bc81d30a82 0x3d431b8cb30c6a 0x1bc456c84cb128a 0x1f943f8825f199e)) (q (w 0x82c45888ab1082 0x1dbc143803d08aa 0x34044d2411583ba 0x115408a81dd9286) (w 0x45656a8287007a 0x2f6c39287e7026d 0x97e3178cf28417 0x34040da856d1a4d))) (q (q (w 0x21043f286811702 0xd641518287007a 0x3442778045026e 0x5aa0dac11500b6) (w 0x16c6b486b504be 0x11409b8177022a 0x15644d5425f89de 0xa8c14381b51702)) (q (w 0x13bc022813706b2 0x22c43f2811500b6 0x6d61438d8704be 0x38bc01a835f0e95) (w 0xc2c27d802705b2 0xc640e9897f01a2 0x76e42087e503b6 0x1efc574865709f5)))) (q (q (q (w 0x36fa12fc7e10fd2 0x196433189ab0ab2 0x34412f8bc903a6 0x97e12f82d485b3) (w 0x97c0ba843f0d55 0x26240e781d30f4e 0x32cc15082d911ae 0x1ad4360820b1a02)) (q (w 0x3245ed872108f2 0x76c42b88b118aa 0xa1c0da876f0996 0x45608a805b0dee) (w 0x45414384550079 0x4563888b04807b 0x14020bace0b1139 0x228c432889915b2))) (q (q (w 0x22c43b388e2836b 0x76e5258a3d0e42 0x14d2105c2a104e5 0x2e9c27384e901f2) (w 0x1d1a12fc56b082a 0x1cc2139c6c5027a 0x129437b86af0672 0x714362874704e6)) (q (w 0x9ce1d0839f0066 0x2ca440b8d1b0e41 0x16ea143c6ef0c66 0x1c84392810f08da) (w 0x22c445f8c0b0c16 0x10c44ed410f90c6 0xb6607b89e9007a 0x35342b481150961))))))) (q (q (q (q (q (q (w 0xa0457a86450e26 0x31c567411590ce 0x2762071c2a701c6 0x2842e942fb8d0a) (w 0xc664518865036a 0x143c1f980d900e1 0x28da194c13f0a16 0x28cc19cc76f0cf6)) (q (w 0xe763428a0486c7 0x27241cfc30f132d 0x39921d0c76f146e 0xc244cb43b7984e) (w 0x1f72184c76f146e 0x1b040f543bd8346 0xf6e1c485f687af 0xcc22689511121))) (q (q (w 0x1d611e823700ea 0x5d439a8eb90f95 0x1f2c3708c4087e7 0x18b220fc3f30292) (w 0x16d426086cf076a 0x26c21dac41f0f72 0x1a143438a050036 0x235220fc76f146e)) (q (w 0x38408b44258542 0x376a08bc14301ca 0xe7c51b443198be 0x2a74519439f8ede) (w 0x28dc343867b1362 0x2bbc50244558ede 0x28dc33d86851466 0x27419444698ede)))) (q (q (q (w 0x357c4f9409d827e 0x6ec728823a8653 0xe7211dc07b031e 0x1dbc51b818d065e) (w 0x2e9c0fb828088db 0x180c2538e5100f6 0x17f4326802308da 0x235430841f7883e)) (q (w 0x226456c8a7308db 0x28c441c870f0ba2 0xe843b78a37083e 0x2812258c2a906f2) (w 0x28dc2ae88bb17ba 0x12fe20f8a310ede 0x1c3c44d890d1391 0x140617f876f146e))) (q (q (w 0x131c6528b3f1a55 0x1dbc51b841f03da 0x14a647a89f28a47 0xbfc2918a390a02) (w 0x300410180df05ea 0x12fc3268023056e 0x12c429442b783ee 0x1c0a17ac6670d1e)) (q (w 0x32940ef8c29123a 0x29cc5998d7b1446 0x107c518864d15b2 0x277a258c76f146e) (w 0x7dc25f82b705ea 0x80c33941f79476 0x2e9a15bc30913be 0x329459f851d07f6))))) (q (q (q (q (w 0x7b601181ed098e 0x27ca17acad11949 0x277c17a8c4b0962 0x226456c805903da) (w 0x193401182b70e1e 0x28dc20f8a311476 0x1c240fb83770ede 0x82610484be83db)) (q (w 0x7b60fb864d03da 0xb844ef82a118a5 0x41c4f981eb070e 0x272448680c918aa) (w 0x2c3c2e883a111ee 0x2b64539873f0e82 0x1c3c0c2889b1132 0x7b451c83a10412))) (q (q (w 0x28dc51d81f706ee 0x193420f8a310ede 0x7045cf891c830b 0x6f63268a8d037a) (w 0x2abc0ef84a318ed 0x29cc4f982e51c0a 0xa8444d8899121a 0x28e44e483a10e1e)) (q (w 0x277c3b78a370e12 0x61425f83771aa6 0x7b632686708383 0x8c2518367179d) (w 0x6f40f68dad0c9a 0x8c11d864d0382 0xd9c03d41bd8c9a 0x8c0c281bd0e9e)))) (q (q (q (w 0x2cf20c2c3630c9a 0x1dbc51b8a231176 0x6f61d0841f1462 0x28cc06f8c011a21) (w 0x6f4776852106ee 0x28d45188a3b167e 0x2b640c28ca5098e 0xe84387889900b2)) (q (w 0x28dc20f84dd1176 0x1ecc11041bd8ede 0x3ac150864107d2 0x219444d85cd18d2) (w 0x14843b38c0b1146 0x3504387889900b2 0x69c51888f71392 0x61465284c7146a))) (q (q (w 0x22ec3e38a390742 0x1dbc51b841f09ba 0x3ae0de878f037a 0x26c44e4806513e5) (w 0x28dc17e8017056a 0x11e2032c3770ede 0x1c3c0c2c89b1652 0x11e0f88046834f)) (q (w 0x11c0deca830295 0x7062d38a6c808f 0x19140f6cb6f07b5 0x4d411e8cd883e3) (w 0x30b4149834b0692 0x29cc5be8d5c83ef 0x14ec06f870f1132 0xc1432285310a72)))))) (q (q (q (q (q (w 0x7da104cc2d09d2 0x7c4104841d0836 0x28cc3b78a371392 0x328a0f8c36b0672) (w 0x7c40fbc9df0062 0x325c2e1876f146e 0xce4519841f1462 0x33846f0812e8413)) (q (w 0x19140fe8c290722 0x154c25f8a148443 0x107c518876f146e 0x27cc1bc846c8477) (w 0x28c451d81f10ba2 0x22645398ad9083e 0x28dc2e1823b0e1e 0xce4519868f0ede))) (q (q (w 0x364215bc9c90542 0x8244ef89f30442 0x107c3a38a3b056e 0x1e0c2e183391466) (w 0xe72104c5c3083e 0x28cc34389b1010e 0x8863b78a370672 0xb8428f8793004d)) (q (w 0x277c15088d5105e 0xb8c47b86370442 0x22645398ad91136 0x1dbc51b89c90e1e) (w 0x82451a82b7942a 0x28c451d85cf0ba2 0x8ec20f8747192a 0x1f1c19c8a330b86)))) (q (q (q (w 0x1f1c15b42098742 0x28d439e88e70dae 0x277c41c89f303e2 0x226456c8a730442) (w 0x28dc4e483a10e1e 0x28ec11d82090ede 0x7c619c8a330e8e 0x1f1c50a8ba30009)) (q (w 0x2264415820911ee 0x28dc4e483050e1e 0x8ec0f88a230ede 0xce451987471476) (w 0x1d4449422193be 0x17c5d386ad13e6 0x191459286c51526 0xce45198747083e))) (q (q (w 0x23e451a42b78442 0x8243d783fb056e 0x1dbc51b81f11446 0xadc3e38a14856f) (w 0x2ecc5a085d2856f 0x1bcc1518ad10cda 0x226456c8059056e 0x272420f8a310e1e)) (q (w 0x8ec104876f146e 0xce451987471476 0x88416d81f11446 0x338415c839c856f) (w 0x1dbc51b8ad106ee 0xce4519841f1462 0x37c61e8a5e85eb 0x7f41bb806519c2))))) (q (q (q (q (w 0x22fc3f183391466 0x37c372406585ea 0x7f4670801714be 0xe4464e839c802f) (w 0x26c40fe8065002e 0x288c11082b7061a 0x8ec3a38a3b03e2 0x28dc4e4841f1462)) (q (w 0x82419c8a330ede 0x29cc6888b92802f 0x151c182870f1132 0x277c3b78a371462) (w 0x145c2fe8d531392 0x17f441f841f002e 0x19600b841f0a2e 0x15844f9883913bd))) (q (q (w 0xf044cb836b062a 0xe7c3bc829d1786 0x107c518818f0306 0x8243b78a371392) (w 0x19451181bd1476 0x10ac6514183802e 0x28dc20f81830c06 0x19451181bd0ede)) (q (w 0x24341944017802e 0x22ec2fe870f1136 0x28e41d08a371392 0x1963b7841f002e) (w 0x1a1c4d881fb08d1 0x1940a5876f146e 0x22620a5c3391466 0x28544718abd0efe)))) (q (q (q (w 0x277c0b58821132e 0x11540ef8af5140a 0x180c20e84690d0a 0x28c451b80650296) (w 0xe8419c8a331392 0x1dbc20f80171472 0x9a42fc8a3480cb 0x357c51d85fd0e7a)) (q (w 0x1d9c4868ad913e6 0x265c471889b1132 0x26c450285d913be 0x28dc47b86870d0a) (w 0xce451989c91462 0x1dbc20f80171472 0x1940c6818f0b86 0x2b640c5873c80cb))) (q (q (w 0x52e44d88991652 0x1c3c44d8b29020d 0x1dbc51b83a10476 0x28cc03280171472) (w 0x10944ef41838672 0x8fc17080751bba 0xd4c35586ad03d6 0x1c9405086b50496)) (q (w 0x2b6447b81b50e42 0x228c432889914e6 0x2ca462a8a3b0c8a 0x24344f98d4b1462) (w 0xe8411d870f1136 0x28e43b7841f146e 0x28cc03289c9002e 0x1cf20c1c1830672))))))))) (q (q (q (q (q (q (q (q (w 0xb8203fc5d100fe 0x7da0a5c14b0b9e 0x226456c814b18a2 0xa240f5890d13e6) (w 0x315447b8a3504d6 0x226c59489c90306 0x28cc032823b0e1e 0x28e451b83a10672)) (q (w 0x107c518876f002e 0x60c21281f68307 0x27cc44c8a7315b2 0x8ec387889b121a) (w 0xe8419c8a3300ca 0x28e44e4876f146e 0x1d1c51d4017802e 0xe8a00bc065002e))) (q (q (w 0x9cc3a44065854e 0x62e31883ec8307 0x4fa0c6c0110f75 0x2c21740eb81d6) (w 0x2e58782a9007e 0x170407c82cd05f9 0x2f8c54686490c8e 0x19346b2403f856a)) (q (w 0x6f60f58832831f 0x10020f8ce090e1d 0x295a0fbc4450882 0x4dc4fd41fb81ea) (w 0x88601e80568413 0x22b2088c1110519 0x8ee07b8053007a 0x1c14029803d1c05)))) (q (q (q (w 0x3282125cad50476 0x446029803d0222 0x5c16d831d0041 0x92c0888c5b1746) (w 0x357c07a823b135a 0x2b543828053007a 0x225a010cadb008a 0x363411b834f0dfe)) (q (w 0xf6c70785a5182a 0x44638384df0922 0x3b6a125c5730c51 0x9ae5588d4d096a) (w 0x141411a83ad0bf9 0x17f2139c707090e 0x16bc2818235846a 0x9ac25084a704e6))) (q (q (w 0x36606c8e3f00e2 0x9ce38385691be5 0x5fa144c13f0206 0x36406181031a9a) (w 0x191411b86a50d52 0x1c1c1498c4b069e 0x4441c583db027e 0x1aca06cc021071a)) (q (w 0x24e432584570682 0x9aa0bfc3db0e0e 0x2c9c08185730bfa 0x36341d3844d0e2e) (w 0x5fc62580d90c8a 0x841ed838b071a 0x36609f81110e0e 0x3644b283690fb9))))) (q (q (q (q (w 0x364248823f17a2 0x22f45ab40d98e0e 0x92c64a858b102e 0x2abc03d843f093a) (w 0x193449c83450232 0x55c0a880eb098e 0x36400f834307b6 0x13741c684df01ea)) (q (w 0x144a00fc7070922 0x9740ec86af16be 0xcec6a68afb0fba 0x4fc04580b9068a) (w 0xd0c00f87071272 0x15d412e401f81b2 0x1c1c37e807b8a26 0x3643af85be81b3))) (q (q (w 0x23d409f86ff06da 0x1c4225801f00e2 0x1c1c03d850e81b3 0x1ee00f88f5027e) (w 0x7c03d843501b1 0x121423b86ae81b3 0x28a203dc07b01b2 0x7c1498d5102a6)) (q (w 0x2e41a840d980f6 0x1c1c03d80d91272 0xd4203dc01f11ea 0xa4a06cc9390276) (w 0x1ec06c86ff19ae 0x1ee00f88f50e0e 0x25343a8834714b9 0x36dc60a8033094a)))) (q (q (q (w 0x36611e823700d6 0x108c25487490bf9 0x15cc2ba847b01d7 0x1aa406c86fd0a26) (w 0x9cc11e81350066 0x1ec11b808b00e2 0x4fc38389390172 0x7c47a804b0c8a)) (q (w 0x14442ba80ea8207 0x40c2d7848108fa 0x4d4038803304e6 0x8f411b808b0172) (w 0x1c1c09f893901b2 0x23d402586450d52 0x30a045c07b003e 0x8d205cc13f0512))) (q (q (w 0x140c6af826b094e 0x8404980b91c7e 0x12c35486451272 0xd2c0b180710b5e) (w 0x1ec06c82370116 0x24e383801f11ea 0x2da05cc3b30e2d 0x2e40c885fd1a9a)) (q (w 0x24e471f85031abe 0x12042d7804b0c8a 0x22c1a5816300e2 0x7c47a80d9046e) (w 0x8f404980190e0e 0x3b4429040eb80f6 0xa846d0810389a2 0x1c6c425863c8223)))))) (q (q (q (q (q (w 0x2bec08888df138e 0x8400b870705b2 0x44607a80530026 0x37c205853b0e9e) (w 0x3ac06182730a22 0x16bc03884810126 0x36411b816311b2 0x1c1c09f893900f6)) (q (w 0x23d402586450c66 0x24e00f808b0696 0x15cc2b4853b0221 0x3a401d898a8187) (w 0x2bec48a403b8ae6 0x3d4061803b144e 0x8431982d91abe 0x36400b804b0c8a))) (q (q (w 0x1c1c00f88f500f6 0x15cc2b480530026 0x64400c40c381ee 0x37b42fe40eb8952) (w 0x108c6af80b901d6 0x301c23d8e3f01b6 0x30c285850f013a 0x1aa4045834b0126)) (q (w 0x8449c804b0c8a 0x36411e8237027e 0x1c1c00f88f500f6 0x22e1d28a248097) (w 0x218c1748d7717bd 0xec42887e30fee 0xbfc04584d1170a 0x12a425586e10776)))) (q (q (q (w 0x81c0ce86790066 0x298c0388afb02ca 0xfc427f83d307a2 0xa7c00b823d05b2) (w 0x4c01080f5068e 0x357c2fe85b900a6 0x1d7c59585750a76 0x12c37f8293067a)) (q (w 0x1ec11b870701b2 0x193a01dc01f11ea 0x644019808b8832 0x1214302807102ba) (w 0x17f41a3823d0d4e 0x2cac05f85751abe 0x8dc06c82930ebe 0x8402586ff00f6))) (q (q (w 0x4fc383803b0a26 0x62049c01f11ea 0x114422b807110b2 0xec28980930d56) (w 0x357c2fe8347047a 0x364149875f017e 0x23d409f807b046e 0x12c37f8707003e)) (q (w 0x22c302403b8042 0x5640c8803308ae 0x2fc01d85051aa2 0x1d7c2fe8b2b0aea) (w 0x36411e80211abe 0x1bfc383801f11ea 0x1ec02583470526 0x114448c80708077))))) (q (q (q (q (w 0x105a045c6ab14c6 0xf442d94093890a 0x1c448c83ef013b 0xec2b4808b0126) (w 0x8dc02586ff0526 0x8447a813f00f6 0x14e200fc01f0e0e 0x1c04301803b96f2)) (q (w 0xa046f5834c8097 0x7841fd808c80f7 0x362461486791426 0xf6c1c58deb01ea) (w 0x841bb8389071a 0x7c4568045002e 0x191407b8053007a 0x24e3228806811b))) (q (q (w 0x1acc35a843f1269 0x4c049823d012e 0x11400b80211746 0xf400f8645115a) (w 0x23a2009c0f700a6 0x106c025803b012a 0xdd427487031896 0x22b402280210026)) (q (w 0x3dc029803d003e 0x24404940138c8a 0x286401088ad0026 0x7c07b8053007a) (w 0x25ec14086728027 0x191404680130df6 0x26b41808e5d021a 0x28644e282a1115a)))) (q (q (q (w 0x7c07b8053007a 0x2172009c02105b2 0x4c0c78b570d6a 0xf46af80f50b7a) (w 0x7c02280f700a6 0xa044b586b28027 0x26b433f80128077 0x3dc029803d115a)) (q (w 0x7c7004013803e 0x19ca025c057007a 0x191444686710076 0x84022804b1432) (w 0x4c02b803d003e 0x15c01e801f115a 0x28044568dcc8027 0x40c34a8848803f))) (q (q (w 0x332c4c98c37177a 0x3dc28380531782 0x284c00f89c50542 0x5c01082d91746) (w 0xee0098a1b008a 0x88401d8db3003d 0xfd201dc75f003f 0x1c1c1398511013a)) (q (w 0x7a025c56909ba 0x31e44d7408d9bca 0x1a243ce40919312 0xa6c37186d308c6) (w 0x2446bb83a50956 0x19b43898b1f0a76 0x8416c85c718a2 0x1f8c046801f0e0e))))))) (q (q (q (q (q (q (w 0x21944558ad91162 0x3dc0298721116a 0x35346b940938026 0x7c04980959366) (w 0x357c07a803b011a 0x30546ce86768127 0xeac1d88b8f0032 0x23401082950536)) (q (w 0x1c1c38a806b09be 0x127c0d44019803e 0x353400c86eb014a 0x137c295808d0042) (w 0x24c00b801f0e0e 0x5ac02b40198076 0x8ea00cc0130032 0x64701801f9bca))) (q (q (w 0x2c7c07b8053007a 0x1ae3cd82288077 0x27144d28d4d196d 0x16c00c8afb139a) (w 0x23607b8053007a 0x3b12049c75f1389 0xf400c8a1904fa 0x2cc204ec75f00ae)) (q (w 0xf404e88ad0636 0x3534676409d80ae 0x6451e8a171366 0x14c01e801f013a) (w 0x216c5d040b981ee 0x22fc1678201114a 0x146c50587f11a12 0x3a4028868305d2)))) (q (q (q (w 0xa8400c80130a92 0xec04e8259003e 0x79c04683010172 0x1466a6802105b2) (w 0x353402886831321 0x20bc3f7828e80a3 0x1440228ba31bfa 0x6401d801303ce)) (q (w 0x3dc029803d0542 0x23401082d90602 0x1cc22180bc808b 0x44c63a820b02e6) (w 0x1e943fb85850b06 0x31e44248851102e 0x1460748017059e 0x2f645f85f91741))) (q (q (w 0x39410581e30ec1 0x1fc418082a11aba 0x32141fe80c707fe 0x2f43cf87e30226) (w 0x3a40288201114a 0x28244cd85450092 0x291c47f8a191a9a 0xb6418e8301008a)) (q (w 0x23400c80210026 0x14c12c803d003e 0x2e401d809d01ee 0x22943f180bc808b) (w 0x262404c8b6b0402 0x26b446d8d4d1356 0x4c02289b5136e 0x8416c82a10032))))) (q (q (q (q (w 0x964046803d003e 0xec04e80f700a6 0x353422740138172 0xf40098a13135e) (w 0xec00f80f700a6 0x2c7c22740138032 0x1c1c57d89ae8033 0x264200ccb1f0032)) (q (w 0x80400b401f8a92 0x7e2a2801e8043 0x229201dc90d1091 0x49a022c2010bf6) (w 0x11409b40498102 0x20fc54b40458026 0xcac42881fb0fee 0x11400b84d116ca))) (q (q (w 0x7c4c880e9060e 0xaa4364870d1356 0xb646f28013026e 0x7e3838ad51a9a) (w 0xde417f890d1775 0x1c5c4c88db51386 0x1cdc2b980f505b2 0x3534503894500ae)) (q (w 0x1c1c0098137003e 0x1c1c58e8a02803f 0x17a00fcd4d003e 0x4dc2b78dc704fa) (w 0x32c436640458026 0x9f40298c95007a 0x3d4009813701ee 0xb6402281771746)))) (q (q (q (w 0x1c141b9851880a3 0x2712046c013026e 0x285c59988bd121a 0x284c07a8013026e) (w 0x14c283801f007a 0x11416c8051011a 0x2c645b84051803e 0x24340fe82b9117a)) (q (w 0x4c09b89c500be 0x285c0228a1301ea 0x33bc029803d002a 0x5402f408d862e) (w 0x22aa00ac013026e 0x22f450b872503ca 0x14c4868359007a 0x372457d8ad700b6))) (q (q (w 0x2340bb8ba3002a 0x4c09b804500a2 0xec5de4015803e 0x9645098993138a) (w 0x332c0098137007a 0x1ce44c3894500ae 0xee00a801f008e 0x5401d8d5305b1)) (q (w 0x541108a00802b 0xc6c49e4015803e 0xb6438b83790606 0x1c1c39b8573132a) (w 0x1fbc4a280f51426 0x4c09b8057121a 0xde41738218803f 0x1c5c16c82ff0636)))))) (q (q (q (q (q (w 0xa8c21387070e6e 0x7c69e853b0fde 0x243442480170442 0x3d4009813700ae) (w 0x34f47678015128a 0x15c4868849002a 0x88400f8013026e 0xee00b894501ea)) (q (w 0x1cdc4cd854d1709 0x13442ea803b1432 0x4dc4868849003e 0x5c00a84270026) (w 0x251407a80570442 0xfe457d89b2803f 0x285c3838015084e 0x7c049403b8442))) (q (q (w 0x31aa00fc2210076 0xee2b68015084e 0x2dc06d85090095 0x1f142b48015084e) (w 0x285c022c5690e0e 0x7e110801f0076 0x2a1c65b8afb1349 0x138c4248b29121a)) (q (w 0x109c009813709a2 0x182412c8707002a 0x11400b801f00a6 0x2b5400a84270032) (w 0x5200cc0f70e0e 0x66110801917fe 0x4c09b857300bd 0x5dc3838afb0402)))) (q (q (q (w 0x5dc38387130032 0x74c04840198032 0x22c43f28095156a 0x4dc4868d691092) (w 0xbfc3af8b1f0026 0x4540b582d90e2a 0x14c383801915aa 0x23bc5cb401f81ee)) (q (w 0x7c4e3871b1316 0x14ec00981370b02 0x2b5408a82d90e26 0x643af82590e0e) (w 0x37ec00b4019963e 0x4c09b875f0032 0x43200cc70715f6 0x6dc72e89ad0616))) (q (q (w 0x54213804f1326 0x4c09b83590546 0x3dc029803d138a 0x47c0fb40138032) (w 0x241c4fd8a4f0246 0x4c56940158026 0x1ab403a86aa8033 0xee14987d0803f)) (q (w 0x10da01ec0d10071 0xb742c14045897a 0x80400b8a2b09a2 0x4c312404b8026) (w 0x28ac47889fa80a3 0x1722029c01313ce 0x17fa02bc6390c76 0x25143a388851b7a))))) (q (q (q (q (w 0xc94417405b808e 0x161459482870e4a 0x2a84305408d902e 0x5c0468861171a) (w 0x251402388bb0402 0x1714643408d80b6 0x80400b8b67011a 0x321a046c05b008e)) (q (w 0x80400b808d09a2 0x16c718805b008e 0x2364a2805b1216 0x232048c2a11ad9) (w 0x11dc537408d9abe 0x2409e40938e92 0x1b144a286f70e8e 0xdc404987b88013))) (q (q (w 0x1b140048cdf0e62 0x902004c9450306 0x12c21f87470b1e 0x251404f87d70fb6) (w 0x11c51584d11aa6 0x292431a8201002e 0x4c004808d00b6 0x1abc12980328127)) (q (w 0x10fc25c8c910e8e 0x1f6c5b4804b141a 0x20bc3eb8d051092 0x29046af809f0126) (w 0x13444a282dd1aa6 0x80400b80471456 0x23402d8a490c6a 0x36a2049c0130012)))) (q (q (q (w 0x1ad46af8013013e 0x292426886350126 0x354c023805b1456 0x80400b808d14aa) (w 0x22a2004c0130012 0x4c476405b8026 0x24e33d899a811b 0x292204ac4d11b51)) (q (w 0x4c4cf40998026 0x2de00989d0813b 0x15fa05cc0131439 0x4c2be40bd8026) (w 0x30e0098a2a817f 0x295206cc0131419 0x4c38540db8026 0x3d600989e681d7))) (q (q (w 0x15ea07bc013149d 0x4c48341118026 0x4560098a408227 0x24b2091c0131371) (w 0x4c6c141358026 0x4f600981c8826f 0x30820a8c0131c4d 0x4c70b41538026)) (q (w 0x5760098ec282b3 0x24420b1c0130be1 0x4c48241778026 0x60e009856282ff) (w 0x14da0cec0130ed1 0x4c28a41a98026 0x7260098222836f 0x23a01bc013006d)))))))) (q (q (q (q (q (q (w 0x4c04f408f8026 0x7660098762813f 0x33fa0f0c01305b9 0x1a6c4a040138026) (w 0x19ec70e831e83cb 0x3e417e41e78e1e 0x1bfc32482050c8e 0xf6437f801c83ef)) (q (w 0x5a00eca9d161a 0x165c00b41fd8b36 0x8164ac81228403 0x36a10cc31f016d) (w 0x240d442219c36 0x88e3248ac48353 0x1d211ac8a70225 0x3abc06d4075847e))) (q (q (w 0x8f612f89608477 0x6aa11fc4dd1501 0xe3c10941ab8e12 0xbe017874a8427) (w 0x39a120c6451b11 0xac06540018002 0x32e40a80da8057 0x32aa067c55b019d)) (q (w 0xa8c03140e789c2 0x92e083835a80c7 0x1092129c1530509 0xc0a64259860a) (w 0x22e270808a8007 0x15a0a6c4d10e99 0x137c00b40578de2 0x9ae272801684bb)))) (q (q (q (w 0x5a139c4ed002d 0x116c00b427d88a6 0xa1e2f78016850b 0x5a144c459002d) (w 0x167c00b428d8b3a 0xade2d08016851f 0x5a166c5a3002d 0x178400b42cf8bbe)) (q (w 0xb762f1801685b3 0x5a173c5f3002d 0x4e400b42f58b56 0x4ce09980168273) (w 0x5a096c12d002d 0x16a400b43058b5a 0xc262d28016860f 0x5a09dc13b002d))) (q (q (w 0x164c00b430d8b2a 0x5e2cc8016862f 0x180a18dc58108b9 0x16042df431f8b02) (w 0x8fe2f2823e864b 0x123200fc18f003d 0xa9400143298b96 0x22e325808a8007)) (q (w 0x15a0a6c5d50299 0xa8c74b40578dde 0x2dc6a985888657 0xebc14d80a88673) (w 0x2425d86eb0dc6 0x2a61ca82bd0562 0x270c261809b02f9 0x26e05b80a90d16))))) (q (q (q (q (w 0x26c4d2801b02c1 0x152c4c5409b816e 0x271466589c71756 0x2dc01087c7008e) (w 0x226c56f809b1396 0x228c432889900b2 0x5f623c89d28153 0x2444d8b290152)) (q (w 0x22ec19c870e8153 0x26c05b80a9008e 0x1b2c252831a8137 0x81c35686b30046) (w 0x1ebc50f40a98502 0x62103ca2d01b6 0xabc00a428182d6 0x160c69a8d5f0412))) (q (q (w 0x2ed46df883d100a 0x18dc28b81e10cba 0x14f426880f70d76 0x48a00ac1150042) (w 0x19746df42af8cfe 0x30c00381c5013e 0x132c07b8637002a 0x56277808d0042)) (q (w 0x540e2c7c70171 0x19f404c401582c6 0x162a15ec0d90563 0x48a19cc3350d2e) (w 0x47c24b433b8d12 0xcda19ac3350662 0x7140b1433d8fbe 0xd0615180b6838b)))) (q (q (q (w 0xdec1be81af0b05 0x132c3ea895510ae 0xd4c0c08016835f 0xc5419b83310232) (w 0xbdc07d81a48303 0x1b417a872f0df6 0xa741bb84eb0782 0x10fc0c04343862a)) (q (w 0x22f43ff887b0d46 0x89c14e83430e8a 0x13f20c0c637055e 0x1d9433183130aaa) (w 0x22fc42087e519ce 0x19fc09183430e8a 0x147c25b87fb039e 0x132406181810056))) (q (q (w 0x1ae435a84c7099a 0x45431b86bb035e 0x125a0c0c2db0226 0x30c66584071c26) (w 0xc4e27781150226 0xaba1a2c30b0139 0x2ba43ec83130686 0x2dc0c08c4312aa)) (q (w 0xd0400981af0132 0x7ec0e286b50d72 0x3dc31b86bb002a 0x1df20c0c1630226) (w 0x18dc11381cd03d2 0x73c32f8ce68627 0x44c05b8313096e 0x255446286bb0d72)))))) (q (q (w 0x35bc45f87e506f2 0x4c0c080f50c6e 0x7141a081fb0132 0x324a0c0c0f7002a) (w 0x48c0ee81e30fe6 0x89c0e68b6d01ea 0x2dc07a83790c6e 0xcc41ab81ce8627)) (q (w 0x334c3ff8aa305d6 0xcda1a3c8bf117a 0x1bd440087f719e2 0x73c17084b70faa) (w 0x34d83d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,26297014565956549695709207),(1,762596454446163486473525157912),(2,68623971448025848174742170976536215556),(3,17114521783),(4,2089195),(5,4650225376860451096516206047551847865478529048),(6,3813566279774654318040843122419085359532195864),(7,14757800630218742456355),(8,1842008533760098308),(9,1053968765165699183),(10,1148546562873294957),(11,990907380299677786),(12,16912810108),(13,15101141161),(14,127005942538409),(15,1062978719843836059),(16,2089050),(18,240187873819958730494038016025),(19,1387139475112747028),(20,2804229382568962916361),(21,25692477869176789232009237),(22,3136257270044453732370),(23,3136257265096450080786),(24,127006143865001),(25,13825851550),(26,93091900048575592447320089),(27,36270652577777240387076114),(28,4464548965035050205204),(29,7158192487895150117023),(30,36573585121567131281301529),(31,604184562828671077094010609847),(32,6916616149397709028827899896455192),(33,873798943896756375),(34,8301958181607116931208),(35,2089175),(36,10404369024971239022610),(37,12766295440071653785674),(38,1376393),(39,1638537),(40,13422755943),(41,529894558579910166581388968018),(42,38386752476550493104554004),(43,3813849395534700036205296175829909152198787076),(44,3383639),(45,15034138713),(46,12617969311018801291286),(47,139653010489403),(48,1842014031989407748),(49,4612068856834864480281),(50,14647012061241271402500),(51,1531270607449301012),(52,1040455773770547369),(53,23576193511987594215571486),(55,16980467832),(56,13691617436),(57,1270046982769172501),(58,1058457525413044379),(59,123159664386100),(60,1040456322922045591),(61,56826413423918640950165658),(62,25301065836),(63,115465919361874475214446623),(66,222656339492894),(67,1040449724912951465),(68,14362566807),(69,73753182918159844549091500),(70,15034122329),(71,69823731224007185723441302),(72,1697910941091815477),(73,15436029976),(74,4612172461069321297970),(75,1062978720179380399),(76,15436021862),(77,2089012),(78,983064),(79,102266796179507),(80,14094897809208430493775),(81,1008921229187940551),(82,123159128375472),(83,13020446739),(84,5132031529854873621822080963371099),(86,126035128790719469157810180),(87,10182981076687983411221),(88,138551887888505),(89,62642404902179053321040163937266008068),(91,983092),(92,14228062292),(93,106663500800151),(94,123159866671304),(95,119311374647496),(96,1860038329258123290),(97,14362280022),(100,208915598319661),(101,11438116350465978368038),(103,4464494916889773056025),(106,945824576987868009400348696607),(107,115762617126817443728777301),(108,13422755912),(109,16912449656),(110,4464553466985208807474),(113,217903743117077593395403317256),(114,93696436745360302324047897),(115,9002984002601252053148),(117,16913440980),(119,109956867620885),(120,10256777031044749778962),(121,12618144956902162472982),(122,12214796342),(123,15704457322),(124,968380584794800279),(126,8523364153085176234147),(127,117658684211351),(128,1860056472475123774),(129,29622150978320222617223190),(131,25502392397),(132,123156577591392),(134,4611956265194912890916),(135,1039908021006615114665756622852),(136,123159866687700),(137,983045),(138,15033368672),(139,3456788386330035060783271328283228950782746628),(145,11275272232),(148,873787398823321755),(150,87421711769690),(151,13020618931),(152,968380583385489559),(153,102814874558554),(154,15034024025),(155,824250549083619368),(156,102815008776282),(157,873801142919979098),(158,1144037465016746073),(159,14295916706),(161,11437553315291949621270),(164,16980476129),(165,65139818576356007310426031131403206660),(166,12655038441751113818197),(167,15495535255487798001684),(168,208919692550264),(169,14363033689),(170,112162871017627),(172,11585393013795148234778),(174,140201558532216),(175,14020426318207704203336),(176,13422764084),(177,138554169557101),(181,15704498285),(182,210015244001311),(183,856686849419555600068040286212),(186,139103322218704),(187,116561655300165),(188,115463853326510728799469599),(190,208924122628148),(191,6862751811351320395796),(192,70730646958602007658348603),(193,14228717657),(194,25301958781),(195,17047576702),(197,7140210394950764425551133496877122),(198,222855202075917003447540531204),(199,129758144192675),(204,14094609578827983323160),(205,3219739),(206,14362935385),(207,15436030004),(210,123156108132508),(211,1053911040402325560),(212,129208119795838),(213,139104060448981),(214,27985420396),(215,172881721451239274284189849022261241413636),(216,1342104577746755623),(217,1103504516601798815),(218,1697926885017321503),(219,8302034753247216566432),(220,1400997),(222,24483625881584896529629188),(223,1040440377788973224),(224,117582129842010981845622814),(226,128650914406484),(228,15704457315),(229,11275280408),(231,1747438439814627332),(232,93090424327064095132254233),(235,8302039257394988941488),(236,1711506404919828540),(237,623991301299145839683968606233),(238,12215189561),(240,123159664590943),(242,4686035996356653801525),(243,1693479918761877560),(245,1769956437951479812),(246,1040455773166493883),(247,10847144907794660253730),(248,13873095527012288438328),(249,102265856090152),(250,855785096552456355),(251,8523418197379478118575),(253,17046683768),(254,999914579554418778),(255,9408852909016816779440),(256,999920077112557658),(258,11274756136),(259,76170222797016482726854712),(260,12483231802),(261,11437233557519181668374),(262,1783467236833591300),(263,8117540287063193477299),(264,3800466178381640704032),(265,100617260753065),(267,900816693840101540),(268,15033114676),(269,918837140133249183),(270,17047289982),(272,1135030265761988697),(273,1040449724912836771),(277,1823999633479925764),(280,1805985234970443780),(281,871612549930666694057675866189),(282,100061464141829),(284,11363577188362450542617),(285,138553498501209),(286,1040455223410761782),(287,1040455223410860239),(288,1058472919515381918),(290,1144037463138041908),(292,31243054427912282425159634401272026868148097925142),(293,114852638899377332426334212),(294,1765480878152605755),(296,3925063200119968992693611434581172694278152196),(297,76774685706855685299093557),(299,1022576859644963049924278566966),(300,115463853326546462927396911),(301,12544276909216625893396),(302,14295916634),(303,1040455223410761911),(305,128655343509562),(306,17114603707),(307,1022595298863129988764430721106),(308,129208120172745),(309,14430134362),(310,855786745484386458),(312,130305551278274),(313,14161297498),(314,16443195450),(316,69786640229295907529778241769937715204),(317,16980467943),(318,129206375243866),(319,224855362748446),(320,138554169950317),(321,846779546229661850),(322,129206240960602),(323,122609976598618),(324,129206509461594),(325,129757473267888),(326,123709890928730),(327,123709890863194),(328,9335061410429848117417),(329,13020651699),(331,213860246470686),(332,15436677241),(343,11275272295),(344,15436021833),(345,14499402067208648744978),(347,139103322218586),(348,1040442027123564713),(349,4612231001816760426552),(350,15436677240),(351,217708537167902),(355,841825826218405933860268695589),(358,123709890469978),(359,123710025162842),(364,123710025097306),(366,123710024704090),(367,3468384250459064942612),(368,215509513912350),(369,3416373),(371,122609976205402),(373,1751936541212688388),(375,963886880704323638),(376,29622261631759766293725209),(377,11363577185613537157145),(378,139103053652058),(380,130306356609221),(381,109963377582134),(386,139103053258842),(387,121510330343514),(388,121510330736730),(390,999920077649428570),(392,968391031833305283),(393,584362709353505440885178253347),(395,999920077649821786),(396,7748813913771533116141305598492718),(397,927853687049044059),(399,9371954918370355429467),(401,127008761110703),(402,9298167940975871361115),(403,169328549183493),(404,113945944534690002327232597),(405,29621708116834920140546068),(407,1040449725718405270),(410,427415756193024211199715830480135178764292),(412,471002970228460985760875516395121507975194),(413,11275272265),(414,15975159623448317476890),(415,1486237360290619461),(416,8053547059),(417,344404972093657500792644472400946596929595),(418,65974523306025),(419,286604399959092612423012536557155285318541590128771076),(422,600801863696353068076999337741961944966349131194793426948),(430,4611956265194912890900),(434,36573253062157757671997462),(439,139101912670395),(450,4648930821983982436382),(456,13825990839),(465,1787965338231652356),(474,139103322226878),(475,8264997132317454835867),(476,7010609525906256240800),(478,130307900317857),(487,1040455773166428318),(490,943339629854965154045613096985),(491,14499703851815465615364),(493,13825990843),(496,15906152610),(497,138549740404857),(500,1769950939722170372),(502,11953868503918762827842),(505,1139534415682732220),(506,112163609419970),(507,116561924366530),(514,3800452665933491101746),(516,12027664488512367419458),(528,1035941177416278210),(533,14966972585),(536,9335115474519050649760),(537,309518561497818031448925069362),(549,129207784399021),(560,15502729255),(563,963872587052957719),(565,520009945263114715100999819091845329420292),(567,134705678311625),(568,15827792847988184399940),(569,32039412254177979615526942),(570,1148521271354851497),(572,25503285373),(575,1679536),(581,12765570287405265018909),(583,106397868775002447660253216),(587,314460346836157933512206548996),(588,12618072894360322195535),(589,56493974883377428374704869081222381572),(598,58487999441027179066981026689173405700),(601,8523328119890110873736),(603,1751946989861617668),(610,93696436884974090198638617),(621,120895902762751938202714130),(627,127008090284227),(628,14430134434),(632,11400367093718708535338),(646,990910679573102740),(655,1769961388371099652),(659,1787979085415464964),(663,1697926884614660158),(671,68623626614880074489707731238575890436),(672,1022576859755666034014544347166),(683,1008922878186299481),(687,1062973221950365904),(708,12214804537),(710,255041340828965974745089818628),(712,1058464123421769780),(723,1751970081485447198),(727,123709890928812),(731,139104597319867),(745,2877975834164675854366),(755,17114603735),(756,123710025162926),(757,1008928926440472767),(758,948300458099523997570186256388),(762,32342234058941789287006258),(767,1008928926440472734),(768,128656283213930),(771,115461049885351560631246900),(776,115457101723629448165965854),(780,999917329072120009),(781,15839133777),(782,1013432524255658159),(799,3320792278522405650501),(800,1878059874324602930),(801,1878059873988960291),(809,8438017250203577189429330403844146),(813,11363640236558076231700),(822,210015244501039),(846,1058448729051619482),(856,1062978718233223331),(862,6896237168380960049254436169859076),(863,37782916769553033279799316),(886,22971841336692315527544836),(890,237501088940082),(894,1022438076189417620),(908,1751948089373245444),(910,13872708214693944533032),(918,11363577185613537116185),(937,12544222866021097578521),(939,264946674236686412472698241028),(940,22971214034791723016847364),(941,127008761372873),(942,92367097372725),(944,23576488659887275137712132),(946,11363577187812761837597),(947,3449209),(949,1697905443735109652),(950,3547445),(952,25502752893),(957,1040450275071565960),(960,116561655308372),(962,127243058301481241373081635),(963,126034132481866612198375459),(964,210015244394575),(966,1873567271356948535),(971,13423149177),(972,8634116682268498550978),(974,115457101611025164501631006),(976,3121493),(979,3186971),(981,314470321617926425320769159172),(983,4464535452037144952888),(987,1693419986183954488),(988,16980213949),(990,233103042428978),(991,227055728476210),(992,572025879535640670),(995,2072789),(997,16980484252),(998,3186987),(999,3219755),(1002,231453774987314),(1003,235302065684530),(1004,3514711),(1005,3514715),(1006,15906726044),(1007,3547451),(1009,3449175),(1010,3449141),(1013,1531272257522278419),(1016,3449143),(1018,4612172461069321281586),(1019,3547447),(1023,3416379),(1026,3383643),(1030,11364329356575061483556),(1033,8264997132316984983708),(1035,3416411),(1036,1035951067718426709),(1037,3219781),(1040,4612231013362437890104),(1042,3187019),(1047,229254751731762),(1052,38387859308217061452742711),(1053,9408879927317589729449),(1056,3449173),(1063,13355938164705535516714),(1066,129208120090800),(1074,3514721),(1075,15772475558),(1077,3416421),(1078,3449189),(1079,3481957),(1081,3449191),(1084,3383659),(1085,3416427),(1087,3481963),(1091,842274297670394025),(1092,139651399532665),(1093,1139544858761298096),(1094,15772426445),(1097,139100771770522),(1098,15503909059),(1102,139103322218668),(1103,11363757331797856657449),(1104,4464553466435654311989),(1110,116560783286356),(1115,242662847204281874212022796308),(1116,127008761045163),(1117,123159664599129),(1120,1013430876934693071),(1124,1035941177416278213),(1125,1693419986049638456),(1126,15772434605),(1127,139101979877552),(1128,1720444883556876367),(1129,38386973832974676466769945),(1130,115463853326510728799469615),(1134,139103322218685),(1137,1693419986854780953),(1139,115463853326546462927396895),(1143,15704285236),(1150,129205166956700),(1153,129208119845033),(1156,17047027838),(1158,229256563482677),(1159,557140121031371536258101895318),(1161,38388006895682099278700597),(1168,129757473218729),(1172,15503769795),(1176,1143983580289343509),(1186,2089185),(1188,756671264362012712),(1194,38387453497865138430525490),(1198,4464593998832300646453),(1202,1058449279075770522),(1207,116559507824724),(1209,127006881996969),(1211,139104060137651),(1219,117661972283475),(1236,1040455773837664414),(1279,1013414382380908718),(1320,138554169589859),(1325,12215083159),(1333,8523409194030192017609),(1334,1720444884026351671),(1336,15839396009),(1337,3383607),(1338,3088695),(1339,4612172457220829257748),(1341,1013430876934627504),(1343,1139515171880190122),(1345,2089135),(1346,918838790139035802),(1350,1099007517198532786),(1352,9335115455275315191962),(1353,139103993348298),(1355,93694961032856553415655449),(1357,139104597401787),(1359,123151745458197),(1362,139104597156043),(1364,1630363545428901930),(1366,1630371791967707210),(1367,129206173786275),(1370,11363757331797856657444),(1372,4686036005156035502171),(1374,968391031363518614),(1379,1558298803491758106),(1380,604185772086536591399705919675),(1382,3383611),(1384,1720444883154165822),(1388,3383679),(1390,314473343563608158605127647287),(1391,3416405),(1392,999917878962200774),(1393,2793781),(1395,1720444883556851791),(1396,3514709),(1397,210564597612600),(1398,127008761045161),(1400,1013431976714739913),(1401,102816619503766),(1402,15772475590),(1404,569483248557709473859642834972),(1409,1535779156087423050),(1412,15237582628563058335823),(1414,127008761110697),(1418,1720444883154198590),(1419,13208440772759499882534),(1424,15839387849),(1426,129208119910569),(1428,3416445),(1436,104466222612649),(1437,309512516130751096919064748057),(1441,127008761307337),(1442,17114579127),(1443,115465402853035462605004832),(1446,13893198000),(1447,1724931989905801248),(1449,103365905473687),(1451,14094370921041806483550),(1454,229253677752355),(1456,139104597278877),(1459,138553901154425),(1462,1933481),(1463,127008761372879),(1465,15503581347),(1467,1040432131049070728),(1468,100067571908759),(1473,25502392427),(1474,846820507485345285507501449298),(1477,1693419986250801177),(1478,15436415097),(1479,57430913249739798144680103),(1480,7343049350197241128486661276581930),(1488,1720444884026662999),(1494,968387181864665239),(1495,15839535262),(1497,115465033918149040544563231),(1499,125731753624171893032935449),(1503,4464535452037144838166),(1505,122608164405407),(1508,93090424309049696622772249),(1514,12618469232568276025431),(1518,1040453574143418569),(1520,127008760996003),(1521,1099002567986733239),(1522,230905831325756),(1525,1720444883825385534),(1526,29622150964808873643917362),(1528,15705358435),(1529,29621708125842119395303462),(1532,1531277205727518793),(1534,242662544862056434120058617881),(1537,1531277205459083332),(1538,134705678049449),(1540,1720444882482815007),(1541,15495828025202067570717),(1543,17114456240),(1544,11585127268431583174682),(1545,8633950027640399478943),(1547,126458065264724),(1548,15101141168),(1549,29622261631759766427967513),(1555,15033704603),(1559,1720444883825385566),(1561,1720444884026318895),(1562,4612231013361833705528),(1564,15503999047),(1565,855787295844130979),(1567,1459212463790161989),(1569,1927594522087743541),(1573,1099002567986790587),(1574,93091900048575593386844185),(1575,1720444883153936415),(1576,1720444883153903647),(1578,208915598319645),(1579,1067481766225600674),(1584,963886874597425235),(1585,7010609527555859161247),(1586,139104597401788),(1587,25301065835),(1593,8523409190181431484612),(1594,11437373172956055117849),(1596,12618009845614806229017),(1597,139103322153147),(1598,14966972592),(1599,123160268906652),(1600,139649252049017),(1602,103366625961301252495564825),(1604,1391660119317979161),(1606,12987079838376420171801),(1607,4685936913868196036687),(1615,17114603703),(1620,102265856663610),(1623,11275280436),(1629,1531272257522516045),(1630,11363464596172608782381),(1631,12617996333166656921622),(1634,30830375736082308503060484),(1637,123159665344601),(1641,1896074272699867186),(1645,129757473398999),(1648,1040435979809603753),(1651,11363577187812560371741),(1652,8523296583146639065257),(1653,12544177830023884349465),(1658,128657222557782),(1659,1531271707766464537),(1660,1693419986855043128),(1661,1135017065582338117),(1670,4464553466435654320178),(1675,117661166936150),(1676,309511307094174456653900324889),(1678,103366625961301253300936735),(1680,963886879764799528),(1681,187473309876274),(1684,1896072073475285042),(1687,12544222869319833788441),(1688,10470219925),(1690,1558297154224300058),(1692,138554371817629),(1695,29319919505400515399163929),(1697,563003834994483253),(1698,37783396461460141648576565),(1699,1040435979272667305),(1704,13087506581),(1705,2089143),(1707,15385147555811403907122),(1708,11400659827144530518054),(1709,6896781869252243332683779398844436),(1710,11437233557519181594646),(1711,2089147),(1713,1531273906991308820),(1715,4464494904794943995929),(1716,1711436585125765173),(1717,1720444883556900943),(1720,1008923978503028819),(1723,12987079838376621965392),(1724,1906764406487333368679663697018905),(1725,11437553315291949621286),(1726,139104597278907),(1728,846827762958868537010020950038),(1732,1040455772226830494),(1734,13691756731),(1735,29622261658783013325389849),(1748,563009333626552370),(1749,4612172461069052846130),(1751,93091752596224042141425684),(1754,12483739699),(1758,2089119),(1759,3615958201949028384818),(1760,12986944728738331598873),(1768,8523364145386782736542),(1769,1384557),(1771,8523418197381021769911),(1773,139104060408012),(1774,103366643867802),(1775,1040432131183288470),(1777,968374537145335967),(1779,127008827957397),(1786,8486511197879192567903),(1787,9372081019710214209631),(1795,68311909709049317496742046),(1797,16980246701),(1800,128654135730282),(1801,12544182333624451244061),(1808,963872578731434007),(1809,1135024768069632083),(1819,1013430876934578335),(1822,114912455409822),(1829,8265105217605241397306),(1832,1040455773703495846),(1842,855787295575711904),(1843,103366643802272),(1848,918838790138970266),(1849,4605416964377704398882368157083777097883959324),(1854,572025879535648830),(1858,112162736890010),(1859,8120639529),(1860,11585118262331840045098),(1861,139104060407995),(1862,1058458075168858268),(1864,1144037463138041952),(1870,123157785346099),(1871,7932973754488771240105),(1872,968380585264734377),(1876,199567937781810),(1877,1860040527677186101),(1884,1013431976714698909),(1896,188572821504050),(1903,11437841561061196996633),(1910,14093884488297558581335),(1911,14832738480),(1917,139653412798585),(1919,846827760375927985049873080402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2268531 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd341ab84f119cd 0x2db409181dd03a6 0xd1c3a286d70db2 0x3d41bc86370226) (w 0xbb20eec313016e 0xc0408d81ef01e2 0xd5c3b28c110472 0x73c3f287f10ffe)) (q (w 0x22fc45e87950f86 0x133c264851f096e 0x89434989550e8a 0xde405b831303ba) (w 0x18dc08986b501ea 0x199c0fd86bb0d72 0x198c04686bc8237 0x73c42087e519ce))) (q (q (w 0x25543a284b7117e 0x339a0eec4ef0226 0x21043f284fb0cc6 0x1a2406c423981a6) (w 0x772180c12305db 0x7ec35d86b90c6e 0x13e2189c2270d26 0x7443f48ae90cba)) (q (w 0x13bc04e808d01a2 0x1cbc17a87b8868f 0x65c0a7434d8e62 0x74425b87e5039e) (w 0x44c04e834701a2 0x74c35d86b9022a 0x53e35a83430246 0xb5c24b84030055)))) (q (q (q (w 0x1bd4574876d1c26 0x13242fa81d31886 0x33840618ccb0246 0x6bc1a686fb029e) (w 0xc4c1bb8321065a 0x44c35a8693044e 0x7ec35d86b90c6e 0x125a0a7c11b09de)) (q (w 0x2ba45548e130926 0x1f54621895510fa 0x30c66584c90bea 0x13bc0fd86370226) (w 0xb9c07d808e832f 0x9ac1a686f7079e 0x215c24541af89de 0x2c0a0e8c4cb0472))) (q (q (w 0x2740e88d2f0eae 0xdec1be81af0996 0x1aec08a81130d6a 0x34bc080883c83a3) (w 0x2552080c115013a 0x2e42189c1fb0c6e 0x8c441687ad0092 0x21ec673833700c2)) (q (w 0x22fc45e87e50ffe 0x13340ee8745039a 0x7440808313099e 0x1ae431b8113032e) (w 0x53c08d81fb0d76 0x4063ad82ec8093 0x5a430786890379 0x7ac5b682e10246))))) (q (q (q (q (w 0x2194198833706ae 0x44c3f087e9159a 0xca0b4c6d90dae 0x2c843ad839103ee) (w 0xb840b3868901b2 0x48c0e98ce703d6 0x1ad40e8816916da 0x1aec35c81150226)) (q (w 0xcda0b4c6d90dae 0x7ac24b82e102e2 0x2ba43ec8e13197e 0x13243ea8c431002) (w 0x1b640b480c31996 0x44c0a780490dae 0x7ec35d86b90c6e 0xca024c11b09de))) (q (q (w 0x2da08dc2e7050e 0x7141a081810092 0x12607b8163002a 0xdc0f581cd19cd) (w 0x48a0a7c11305c2 0x2640b4c67f16da 0x46421f81fc82e3 0x3d20c0c3370d46)) (q (w 0x382a0cbc379035e 0xf14038845f093a 0xc340fe803705ea 0xd5c0ac8119023a) (w 0x89c17081eb0282 0xc7407b8113044a 0x1eaa08ec0b704d6 0x474198818106ae)))) (q (q (q (w 0x3dc089880110fa 0x53a08ec0b704d6 0x1b643ea8cd3099e 0x147a0a0c7e50c6e) (w 0x7ac11c8ce7039a 0x20b45c8414f8fca 0x734401801110fe 0x18dc1ab8ce70662)) (q (w 0x2202008c4cd099e 0x1eb45c88127067a 0x440308231105a 0x1f5431b84cf099a) (w 0x5040a782e1044a 0x5c40cb811d0fca 0x171c2e885cf016e 0xd0402485c303c2))) (q (q (w 0x18dc08a81130d6a 0x7ec0b186bb0d72 0x460e280f7002a 0x1d6c06c8b6d0675) (w 0x58c35a834d0dee 0x2dc67b809c8093 0x30c26487bf107a 0x71407b86370092)) (q (w 0x4940b987448093 0x160c69a86910156 0x132c3ea8857117e 0x34d40a282310f5a) (w 0x44c27b87d510ae 0x171c35d86b90c6e 0x18dc69184cb03f6 0x12404681150996)))))) (q (q (q (q (q (w 0x71427780f7002a 0x1ad40b440498022 0x204a024c0490132 0xbd409c80710536) (w 0xdac745834b060a 0x19fc04c411d92ee 0x50617a8070824f 0x1c417a85c71a69)) (q (w 0xefc41e824f100a 0xd2404e8c270ea6 0x224c1c3811902ae 0x3a2c05b82a101ea) (w 0x12414f86f306d6 0x7ec0e280110412 0x45435a8163002a 0x56060883c8023))) (q (q (w 0xd42024cd5f0411 0xc140a040c18276 0x5161c38e648283 0xc32035c26f00d5) (w 0xa7410b414f8236 0xc3423b879882af 0xf7c6df415983fa 0x1ad40d5816282d3)) (q (w 0x175c14b41718022 0x1a4c11281cf0e8a 0xccc1988121023e 0x29b208fc801117e) (w 0x6063ea88bf0d26 0x2dc0618c750139 0x1fdc0c081fb008e 0x5740ff41818dea)))) (q (q (q (w 0x1cd444e829b0516 0x5740e081fa82bb 0x51c0908353039e 0x1ad40c083370662) (w 0x1f7c35d86b90226 0x51e3ea88bf0dea 0xddc1bc874903f5 0x574265814682bb)) (q (w 0x25542e1830c828f 0xcc460886930232 0xed20c0c6f50fbe 0xb3c0cbc4310752) (w 0xd4c0c084c90186 0xadc0fd86f90e6a 0x5740a38021069a 0x3d407b86b50392))) (q (q (w 0x27c10481710172 0xc0c04e409f8022 0x27e04f8162828f 0x274068825b0e59) (w 0xa843df883d0fc2 0x132c07a81c9016e 0x3a2a0aec1710172 0x4435a8163056e)) (q (w 0x18b204fc15d013e 0x6da0aec4bb05b2 0xb740d0830d04d6 0xa5437441718272) (w 0x1cd20c0c7b90982 0xe3c14a818103ae 0x185c0ba41ab8bd2 0xcb419c41af8e6a))))) (q (q (q (q (w 0x122416c8335023e 0x344195411f8b86 0xcc0d9809d05fe 0x1f6c3ef8181023e) (w 0x310c39786f50faa 0x1ee410485b50546 0x13240d7835306d6 0x2e405b81ab0186)) (q (w 0x1ae435d81fb0f8e 0x1ad40b181c9193e 0x4404f80f70226 0x12ec0ba8162823f) (w 0x23740b141758022 0x1ad40cb81628303 0x440c0811f0022 0xa3c16680708303))) (q (q (w 0xefc0ba8390832f 0x227414d809f0302 0xfca04fc01102c6 0x440b1809f0c46) (w 0x58a008c181023e 0x60435a80110e6a 0x106c27483dc8023 0xc5a04fc0230c8e)) (q (w 0x27f208fc4c70996 0x4cc00b41639abe 0x6062c480f482eb 0xb2440e83ed0cc9) (w 0x41c62a84d300c2 0x2ca441780c90e46 0x2da0d5cdab10d6 0x51e0c08589028e)))) (q (q (q (w 0x199204ac0950185 0x13d427e86ef0596 0x1c84458886d1082 0xdfc1c0846a8303) (w 0x6ce30d860a835f 0x2b645848c0905c1 0x71615b87348383 0xcc01dcd8d0075)) (q (w 0xa24142827d07b6 0x25c322818f0d56 0x149c69483a2812f 0x746486878c831f) (w 0x1ba20ebc64917c1 0x28e57a88550146 0x776142864b0d55 0x4ea0fbc0411805))) (q (q (w 0x77609981dd11fa 0x1a8434f86d7088d 0x51c01280b683ff 0xc6a012c09d01ea) (w 0x8c47e8aaf00da 0x80c07f82fc80db 0x8e0118293070e 0xc5c1868aa502a9)) (q (w 0x3fe397873304c2 0xaba0aac8bb0e1d 0x82210bc0990036 0x85c02842258546) (w 0x1b440a442278132 0x5ec68e4239913a 0x93e3428a0682f7 0x96e2e285c7145d))))))) (q (q (q (q (q (q (w 0x5a130cc3f0d41 0x14e2145c27d03ba 0xe641cd80f91ba2 0xfe5f1803f0c8e) (w 0xfa07cc8951591 0x164201fcbe30c92 0xa94032428f8cf6 0x9c41e8892880cb)) (q (w 0x9c62d887090a16 0x3b62ed80ed177d 0x29aa157c2dd0065 0xb6401942c984d6) (w 0xb3629787b68597 0xb6613582cf0a61 0x304a100c45f0401 0xc8c3388d89081e))) (q (q (w 0x4e416e830c85cf 0xc32189c2b70607 0x1cac09982830596 0x1be418982b70f96) (w 0xb1c33242838b6e 0xb1e4358adf105e 0x36434481370ce5 0x237a09bc66704be)) (q (w 0x1cc69a4235846a 0x132c56f881709ee 0xc1417a8e8c80e7 0xa2418281748597) (w 0xe6c11b803300e2 0x25941a5834f04e6 0x5d634e82b506de 0x9f414586b104e5)))) (q (q (q (w 0x1b140ee817505ea 0x2b9c1e3847282eb 0x8cc27a85830cda 0x205c56c854110ca) (w 0x226445181b515be 0x8ce2e384cb1136 0x1e1a015c02b0cb5 0x1a7a0f4c1e9045a)) (q (w 0x1754002427d9d52 0x318217ac9c5138e 0x13244e343058996 0x3a1c1024313938a) (w 0x388412489f0840b 0x226402c8a731072 0x2fe44f642498e1e 0x1218bc9f513de))) (q (q (w 0x162648ad918a2 0x170c2e3826b0a61 0x359c1aa849a8637 0xc86151876501a2) (w 0xcae4c9830f1389 0xca196c38714fd 0x19146de80a91ca2 0x2a63a38a830042)) (q (w 0x29fc61383b90485 0x224c15a888703ea 0x7d618a836b070e 0x2fca198c6c516d9) (w 0x1e640ef8377023e 0x225433989ff0412 0x10c4260872b0436 0x17a401981a10c5a))))) (q (q (q (q (w 0xa7437b8aed16de 0x55a08fc3310472 0x77c332821b838e 0xcce3de8bf310de) (w 0x131c26582cf01fd 0x35f410483790666 0x51c07a82a1023e 0x8e400880b70036)) (q (w 0x47e02381fb0662 0x47a199c31519d1 0xcc405c81770392 0x47e14e801b0666) (w 0x22da19ac6370c01 0x270c07789d90542 0x51c26583350d0a 0x10c409687ca866f))) (q (q (w 0x4b60d082b7061a 0x35ec39681df0435 0x20f44228a730eda 0xce61ed83be8437) (w 0xcdc096433d86d6 0x2dbc2f480330306 0xcc437b86f915da 0x47c14e801b0666)) (q (w 0xcde0c183368687 0xadc167826b01fd 0xccc1988343066e 0x1e0408f829d0036) (w 0x376a07fc01b023e 0x13741388a710982 0x6c07f85b10aca 0x23c52d815881ff)))) (q (q (q (w 0x2bb4338811b0836 0x5045b0411f84d6 0x5661a686d10f96 0x363c08fc11f0dee) (w 0xa8408a80b9013a 0xcc414e833301ea 0x3fc19880b70392 0x1a1407788b684e3)) (q (w 0x2632077c4cb0542 0x51c07789e1007a 0x47a01ec33502c2 0xccc198803d0662) (w 0x3fc1388557053a 0x363a01ec2710f02 0x3d408a809d0542 0x47e05b80b90392))) (q (q (w 0x23e5a98bc3011d 0x23c37589731c79 0x105446784e90f72 0x3fc14e803d0446) (w 0xa64113403d8f8e 0xaf2047c03d0036 0x89207fc03d0532 0x27408f8d8f03ea)) (q (w 0x23c05b80b9022a 0x47e01e833117e2 0x28f44f18c1b1335 0x132c5f8819f0cf6) (w 0x2a7c18788b68447 0x8964e58e9d1332 0x8942e38b4f1629 0xf0c59c819306ee)))))) (q (q (q (q (q (w 0x132c111831503ea 0xf45f8808f053a 0x23401e811f182e 0xa7446787b9011e) (w 0x1d1208fc0ff0662 0x22f417281170b9e 0x13f208bc3790fde 0x2b7c17182d50cc2)) (q (w 0x53a0fac2a101a2 0x53e13581330522 0x306c26681f5022d 0x454089814701ea) (w 0x2dc15180130132 0x46c613830c822f 0x9ac18a82130786 0x2e408b809c8447))) (q (q (w 0x266a08bcbf1011a 0x181c33d89e303ea 0x79c44d889915b2 0x9d408b8c17028e) (w 0x1ccc37d814f0446 0x1ee4046811f0282 0x1f2c368829d119e 0x23c07f833116da)) (q (w 0x3bec0fd408f807a 0x1f1c01e8047011e 0x23e2ea8102807b 0x9c169824700d5) (w 0x1db40bd837900ba 0x1bd45fe827d1092 0x54c06884c9105e 0x27407482a10172)))) (q (q (q (w 0xbc404e405d8186 0x40e1bc8d7881ff 0xe1c4aa83410411 0x233c3dc8b3906ee) (w 0x19f411380d903c2 0x3dc14e86670daa 0xf406184c900de 0x7404c4117862a)) (q (w 0x1bc0e48315022e 0x2da08bc7c70172 0x4540f0809d1a7e 0x3d401e80c30172) (w 0x2ba4675809c823f 0x5dc05b82a10fae 0x45c07a811f0036 0x7243e380b90992))) (q (q (w 0x45e01e80c300de 0x7f208fc01b0531 0xe446138c7d169a 0x233c3dc8b390786) (w 0x56437c8315053a 0x3bbc397414f8532 0x5ee44587b90d9e 0x53a111c67b022d)) (q (w 0x53e0ac86f7161a 0xc5414e8c0502f5 0x2c5408880d682f7 0x233c3dc8b3906ee) (w 0x289c6fa86851412 0x53c1118a3d1432 0xc5408b829d007a 0x5ec08f817b0f8e))))) (q (q (q (q (w 0x172c41c40d7822e 0x22ec6b882ef029f 0x2354190800a844b 0xb8c56c8a7314da) (w 0x22642e885cf15be 0x284c0aa88391136 0xc4c112837911e6 0x51c45d8d7105de)) (q (w 0x27940a78a3e8017 0x36d40a380dd0c6e 0x53c67a80dc829f 0x22ec6da82750016) (w 0x22844e6400b828e 0x1eba0a7cbf113c6 0x22da0aac5cb1872 0x45c01e88bb153e))) (q (q (w 0x27844e582a1028e 0x89651f863701ae 0x132437b814702aa 0x56400588ad029e) (w 0xcc411187c7007a 0xca0a7c11701ae 0xdac19e83db18c6 0x5545a1806882ab)) (q (w 0x2c148814f144e 0x5643e386f70df6 0xcc408b829d007a 0x27e2005c0d70446) (w 0x372034c9e51072 0x13442ea80690c6e 0x22ec0058db50662 0x35c0a38117007a)))) (q (q (q (w 0x277456e89f080d3 0xf445d8069144a 0x2c06b8147022e 0xc640cd81c080d3) (w 0x226c44c866d00e6 0x1edc16681b515d6 0xcc411240738baa 0x22b401e800b060a)) (q (w 0x271a06ec0690f8e 0x1c3c4ee8cf50122 0xc1445680dd00e6 0x2c034831d0f8e) (w 0x45c01e88bb028e 0xbea005c33101ae 0x4b2034c7ef1af6 0x29ec019809185ba))) (q (q (w 0x1be405f829915da 0xadc0ac87c70dee 0x6c08b829d007a 0x3b445c240dd8016) (w 0x1a4233412d97e2 0x13440ce808f105e 0x2672034cdb5028e 0x98c31b89e50206)) (q (w 0x1a2047cdb5028e 0x4b40478bed08c2 0x35c0ce81171b6a 0xcc4005801b007a) (w 0x345c06e85d509a2 0x2c00d803d022e 0xdac14181c480d3 0x29ea047c5b70df6)))))))) (q (q (q (q (q (q (q (w 0x2bb40a481550e52 0x16dc37d86f7053a 0x1a463d80bf0532 0xf408b800b0036) (w 0x7ec0bd8efa8017 0x61a034c00b1aa6 0x24c445b40bf8042 0x294c31b89eb0542)) (q (w 0x27545108987017e 0x8409e87c7028e 0x2fe034800b007a 0x2754522825b04a5) (w 0x35e01e87c70012 0x357c3e38ccb00a5 0xf40fd81e10392 0x1a405f80d709a2))) (q (q (w 0x1f6477f40538016 0x96c15086370fae 0x29144f58a5313aa 0x2c05f80d709a2) (w 0xf402988bb00d2 0x1d2421585ea80a7 0x14e01e80530e8e 0x284c67a8d8f1329)) (q (w 0x843e380090542 0x28bc51289dd138e 0x2c01e806900a6 0x2c4a2821c807b) (w 0x10e2005c03d0036 0x3641ef804d0222 0x21a41fd86890cca 0x441518eab0bea)))) (q (q (q (w 0x48c0e9806f01ee 0x132466581e10016 0xf63e380b90186 0x3a2c1df829b0281) (w 0x4cc09c87cb034a 0x14e1b583871126 0xf4034c101024d 0x56437b80530412)) (q (w 0x27201ec00b0246 0xa8c3e380b91b1e 0x2e400a8d2e80a7 0x224c3e38119013a) (w 0xf42e380530412 0x354c0fd4015822a 0x1bc05b81c9002a 0xf602f8274802b))) (q (q (w 0x24005817502b2 0x27bc3ae807280a7 0x2c02f89c113e2 0x2c74880739176) (w 0x2a4a05fc00b1212 0xcb454d80750dee 0x2fc06bc893056a 0x543e3800900a6)) (q (w 0x2c02f8ca880a7 0x90a05fc0151aa6 0x399c1df81bb0536 0xcb40448c2705fa) (w 0xdac1c38893056a 0x2fa029c053017e 0x2dbc5c6408981ae 0x70c61d8de31c0e))))) (q (q (q (q (w 0x399c1df829b0486 0xad41968c270372 0x2fc1b583871126 0x2c00a80530112) (w 0x14e0058108802b 0x1d82044c00b1719 0x6d432180ab088a 0xe418c8d350b06)) (q (w 0x2c5444d88170996 0x2b6439e86d70cda 0x25bc2e3870f1132 0x2ae0a382350016) (w 0x1c3c05582331435 0xdac54840ab828e 0x2a4c356831700ea 0x2ac362864504d2))) (q (q (w 0x2b7c56c8b1506ee 0x17c387889b1132 0x11c00a81470016 0x2c484808900a6) (w 0x154c4b74075808e 0x1d6005805300ea 0x319444c86fb04cd 0xc741b5870f0156)) (q (w 0x22ec00a814700e6 0x24240298075060a 0x129c0df40538016 0x1d1c3a483970bfe) (w 0x1d40298b8d1506 0x1f2a029c0150016 0x1bec08e834b0266 0x1ce0f6836b02b2)))) (q (q (q (w 0x1bdc02f82750112 0x2c029802102b2 0x26944ae89ae80eb 0x2c34389b7134e) (w 0x2c4b7801500ea 0x3a2c165834e80eb 0x56437d836b03ba 0x56403a803d0d8a)) (q (w 0x1f1c00580530042 0x48c0e98024807b 0x9605c80b70016 0x14e0ac86f700e5) (w 0x7842648c3917d9 0x1bdc02980738186 0xa8408a802502b2 0x48c33f80990392))) (q (q (w 0x3d405c80b70016 0xba012c03d002a 0x78c1ab83550fd6 0x1f545f9827915d2) (w 0x132c2e38dbf0fae 0x3562029c3790542 0x27433a872d03be 0x74c34480d9082a)) (q (w 0x56437b80730172 0x264012820900a6 0x51c07b81c90cfe 0x45400581230226) (w 0x2dc00a80f50542 0x1bc01e81fb0172 0xfec0df4025807a 0x30c0f08a830bea)))))) (q (q (q (q (q (w 0x3dc33f80470132 0x3d4150800b0246 0x14e01e80b7002a 0x132c02980a9024d) (w 0x48c00a80250042 0x23401e80b90016 0x4ac01940158f8e 0x52445c8b430f96)) (q (w 0x19ec37b89b50f2e 0x7cc2db8893065a 0x156c06888b7053e 0x26b44c486370996) (w 0x1a1c4db89a7134a 0x9600a800b040a 0xf62ad80d1116d 0x18dc15084cb1312))) (q (q (w 0x1a1c4db89a5135a 0x2c01282db028e 0x56437c8090804b 0x2e344d4879680a7) (w 0x940ac86f700a6 0x272012c0150016 0xa8c75587e11792 0x8c62b405383a6)) (q (w 0xcb409b83b50312 0x1bec37b83871126 0x1f2c0d18e670b6e 0xf6c5c7407386d6) (w 0x19c433980d90826 0x68c73380730d12 0x16dc74586f70f96 0x8e4029820906d6)))) (q (q (q (w 0x2c0918015044e 0x2c09183450996 0x30a039c0b9016e 0x48c02984c90202) (w 0x8240ac86f70016 0xd1400a8227011e 0x2dc05c81c900e6 0x5600580250246)) (q (w 0x1bc005827b1719 0x32245e4400b802a 0x2e3e3800a802b 0xa9c01740258502) (w 0x262401e80cf054a 0x30d444d835f058e 0x1a1c4dd8d210e1e 0x9400581530c6e))) (q (q (w 0x6c1028e110036 0x9600d8caf12de 0x1e5c037c29d16ed 0xf8a012c025009e) (w 0x29dc4b740738016 0xec40b280c500e6 0x64417b861505ba 0x4a402181a1087a)) (q (w 0x1ad43ee812f07ee 0xe4420782030482 0x223419186eb0dc6 0x130c5a1867110ce) (w 0x1e5c592804d0c8a 0x960a98025164a 0x4e40b8826d032d 0xad41c3803300aa))))) (q (q (q (q (w 0x11410484b307f6 0xa5436980530906 0x130c37586e30536 0x48c185868901b2) (w 0x2740688153009a 0x72405c80c30992 0xc5400e40458016 0x6442e182de80a7)) (q (w 0x1f7402181290342 0xc8c37182030482 0xe441fd840f10ce 0x3645a186710986) (w 0x48c02286890c8a 0x7ec06180d100a6 0x9405b80b9013a 0x3314350402582a6))) (q (q (w 0x21ec3768685048e 0x226c15482ad0556 0x30d43878d0d06ca 0x5ac07482bb019e) (w 0x262c4e38313137e 0x237c47789cf138a 0x2c0a3815313a6 0x388c150803c8087)) (q (w 0x2c4f48a511342 0x1140a381a6808b 0x27ba022c14702a6 0x1a1c4d68d45115a) (w 0x15650d8a1f0d6e 0x51c0a98043008a 0xef40db40438016 0x19142258197012e)))) (q (q (q (w 0x170c53984c51382 0x3b45df889905ea 0xc4c4df80e90e1e 0x27544e2898b138e) (w 0x10c0a3815311be 0x283a022c667004a 0x1a1c34289bb0036 0x57415740738016)) (q (w 0x1c40cb81a31d72 0x306444688cd052a 0x1e5a03ac6450986 0x2b7c6b180750ee2) (w 0x51c387889b1652 0x15c450407582a6 0x26544c682bb01da 0x15c068807480af))) (q (q (w 0x29cc02c8c550192 0x1c3c44d88991652 0x51c0a98073046a 0x11433380250086) (w 0x15c0d48c8080af 0x10e33380250086 0x24344f788ad12dd 0x287c02bc70f1136)) (q (w 0x51c0a980450086 0x2eda021c00b004a 0x1744178bfd0e76 0x54c00880f70392) (w 0x2e406184c9013a 0x74c00a40458542 0xda419c40158542 0x17468c820880bb))))))) (q (q (q (q (q (q (w 0x1f740bb84bb0346 0xa745b6801b0dd6 0x3d402280150246 0x2e404e81fb0186) (w 0x51c02180db016e 0x58200ac00b004a 0x2c2012c01504be 0x6145c540438016)) (q (w 0x1143428990808b 0x1e5a021c25f0086 0x9412f8043164a 0x9600a825f0306) (w 0x5f2021c2cf0591 0x9a40b040458016 0x1c3c44d8b29008a 0x544e2898b0ab6))) (q (q (w 0x2c2022c025028e 0x131c26582cf14d6 0x29444d082a1007a 0x69c039c00b13d2) (w 0x18dc3fa4075828e 0x8f44ce82d90542 0x14ec0c1855b082a 0x54039816b00ea)) (q (w 0x1ce0228025028e 0x283c068876b1195 0x2c13489a119f6 0x133c01684fc80eb) (w 0xa7c5e48655007a 0x358c62a826b0e06 0x226c56f8b2905c6 0x191406881470e1e)))) (q (q (q (w 0xbe4142809e805b 0x263c13580971896 0x232c44d890d015a 0x1d401688d71322) (w 0x114012814701d6 0x1cc13481830c8a 0x152016c00b002a 0x6c0c140558016)) (q (w 0x1ce34389ad00aa 0xb403982690f01 0x540128147008a 0xb3c135803e804b) (w 0x2c06d8a7702fe 0x48a016c0b701a2 0x60c016830b00a6 0x2dc00a80eb04be))) (q (q (w 0x2c012809d0172 0x31cc2658168805b 0x10542b584c305b2 0x2e0c3d08066807f) (w 0xfc06c80d101ee 0x5406d81c90542 0x4401680f5016e 0x2c012809d0172)) (q (w 0x1342418920805b 0x139c639843b07ee 0x14ec0c184150986 0xcea016c015005a) (w 0xfe13480d9164a 0x13a435a8c4b02fd 0x48c0eb8b6d112a 0x36401f81470d12))))) (q (q (q (q (w 0x344016864504d2 0x36c05b80b9013a 0x2c0758015004a 0x34415188b6802b) (w 0x29444d089fd061e 0x2cec65440258016 0x132c01282050396 0x27e431b803c805b)) (q (w 0x3ba01ec4cb1676 0x26744c686370036 0x327c0a38db5007a 0x2404d8025005a) (w 0xb601084cb04ca 0x15201fc5e702a5 0x2404d802d0656 0x1afa016c015007e))) (q (q (w 0x4410480d106b2 0xb406d80b9013a 0x26c0048265007e 0x5600580150042) (w 0x14ca016c00b0031 0x2a3201fc2cf04d6 0x103c101812f04e6 0x116322867110ce)) (q (w 0x19140228bd50ce1 0x2434131882e80ab 0x1d60058b6680e7 0xa6400a801b1719) (w 0x1f740ee4089802a 0x7746ee408f8266 0xd72048c6b506a6 0x85a04fc36101a6)))) (q (q (q (w 0x2f92054c089002a 0xd7c0ea82d10fca 0xe1c10440ab8d86 0x1261518048815b) (w 0x5404c80a900a1 0x2de448740158112 0x271a044c3491ce2 0x27540b58329051e)) (q (w 0x33e400589d30136 0x2c4e989cb1042 0x26cc19489ae8153 0x1c3c00c86871212) (w 0x20844d940bf8016 0x9a400c868702d6 0x27a205fc00b017e 0xc600589fd0062))) (q (q (w 0x3154017c02f09e9 0xa9c05f80310192 0x1bcc15182a1054a 0x226c5948adf0152) (w 0xaa018c0150e1e 0x2fa015c6391976 0x400640bf802a 0x145848bb30796)) (q (w 0x81c3368b5d105e 0x37dc7118a2d1b02 0x226402c8ad91136 0x2c5218a590e1e) (w 0x147c05082e0800b 0x20bc12c80e5039a 0x29444d089e9101a 0x290c0028269010e)))))) (q (q (q (q (q (w 0x199c054842714b2 0x219444c8a7315b2 0x226c17183271146 0xc405f80150e1e) (w 0x1ad404b40058016 0x132c3908479001b 0x2ca4686882f13e2 0x1bbc31d802a817f)) (q (w 0x31613484788057 0x2434064802b017e 0x2ca41718031000a 0x2a4387889b15be) (w 0xb1461a4005802a 0x3a744fe803902d6 0x2662015c00b0546 0x1cc01e889b19f2))) (q (q (w 0x357c265802b004a 0x2a400280210012 0x1600a808d002a 0x1bcc15282a7005d) (w 0x2ca462a80c915be 0x184a012c70f1136 0x356c0de80d10eb2 0x208408381b50142)) (q (w 0xc9c33d8a3d149a 0x1d40648c55004a 0x2ca41718ad910ca 0x226c44c88a315be) (w 0x9403a402b8e1e 0x2fc403a816b0fea 0x206401580210012 0x540548427000a)))) (q (q (q (w 0x287c02b89c4800b 0x5404680050016 0x269406f8dde800b 0x43c3f1868701e6) (w 0x237c0a38077138e 0x2c4e5855313a6 0x51c0438204804b 0xad415c82448057)) (q (w 0x27540a3802b004a 0x24a012c19f0136 0x1d7418782ff003a 0x1400a8025028e) (w 0x1d7400e8c16804b 0xbfc0a38025138a 0x2c0588005800a 0x1c84119800c803b))) (q (q (w 0x2e0c50889ed08f2 0x74486824f0d0a 0x1c3c44d8b2902c2 0xa6400a80050aae) (w 0x303c052400d800a 0x343cb801d853a 0x1ba006c015000a 0x1d7414c8025809e)) (q (w 0x340a3800502c2 0x340028780801b 0x30c0a68054800b 0x123a006c269008a) (w 0x384c3da88350332 0xae37980650ea6 0xac16a84f31b51 0x219433283e507d6))))) (q (q (q (q (w 0x21b442087e515b2 0x11e445888ab116a 0x44c00680110392 0x7ec21380db022a) (w 0x6bc3a0400d8016 0x355c65d8861117a 0x30c26488d30082 0x36c08a811303c2)) (q (w 0xae00582a103f6 0x22c43f282f30139 0xd7c015826908f2 0x3d4150809f021a) (w 0x2c06d81d3001a 0x78469f80c2801b 0x9c175402b822a 0x133c26687e510ee))) (q (q (w 0x11e46d488b10d1a 0xac13480110392 0x3d4150809d01a2 0x44c006812300a6) (w 0x199c21380db016e 0x2cec04e400d8016 0x340108d5f0412 0x3600580db016e)) (q (w 0x2f8c1c3864b1d3d 0x244390402f8412 0x95c45884790e4a 0xc616d883d1082) (w 0x82401887530139 0x36c05b86f30546 0xedc6ee40318016 0xd4c1ac8209070e)))) (q (q (q (w 0x2c06d80d106ba 0x19fc0918031013a 0x454006809903f6 0x2b8c0134039816e) (w 0xb941bf80370936 0x22f407280a10b1a 0xd7c0fa87ef10c2 0x306c1ae84cf099a)) (q (w 0x18d408a811301a2 0x36c150809f03f6 0xe407a809d0016 0xe60068099016e) (w 0x84265804901fd 0x3404c86350072 0x2e40468115016e 0x2c002801501d6))) (q (q (w 0x364012833a801b 0xac26481f6804b 0x2c06d81150186 0x5442748c4a8057) (w 0x18cc45881d7112a 0x36c27a8dbf1082 0x3e423c40398016 0x210410d88b10412)) (q (w 0x27405e80d100ce 0x7ec06c80db0172 0xac01c84c70016 0x9407a82a10602) (w 0x15440bb80b701d6 0x45405c800d01b2 0x2c00a800503f6 0x1400680d90562))))))))) (q (q (q (q (q (q (q (q (w 0x1a2400e8122804b 0x5400680d9004a 0xd14091400d800a 0x1400ec0b700a6) (w 0x174a012c00d028e 0x350c3a0866d01aa 0x30c26485ed191e 0x36c08a811303c2)) (q (w 0x174a015c00b0c6a 0x1a7c330826f00c6 0x39f443f85d10b9e 0x4c0c088b30f82) (w 0x36c00880f708f2 0x2c04c863503f6 0x1b74204866e8073 0x147c01b81df103e))) (q (q (w 0x73464680a1042a 0x218443888bd038e 0x36c089890d00c6 0x1334267809d0c6a) (w 0x9ac01c802f0016 0xa740188d8f05e2 0x2dc04e830b0246 0x7ec0a382db05fe)) (q (w 0x145c21380990c6a 0x2dc075808d0056 0x51c16d81150172 0x26400a81fb001a) (w 0x1440058025000a 0x9600280250132 0x3a2409082770709 0x5bc29f8585092a)))) (q (q (q (w 0x201400381e10096 0xd6439388ab159a 0x4407b81c90412 0x840048d5f0996) (w 0x2dc08980250e72 0x1406d80b9002a 0x2c006814705b6 0x306414a8032800b)) (q (w 0x15c471b804d0ef6 0x36059870e800f 0x17200acdd3195d 0x862012c4bb0346) (w 0x22c43b3870f0036 0x5434289c30e42 0x560058caf13a6 0xae00384c30abd))) (q (q (w 0x22ec4d7800d1365 0x1b0446d82690056 0x1a1c3cb865102d6 0x1400586b50032) (w 0x16bc14d8c18801b 0x1d9c38e4019800e 0x26cc390802b9162 0xb434387970032)) (q (w 0x3600a8005001a 0x2c521823b0c15 0x161c05382b2805f 0x119444a80fd05c2) (w 0xbc516879d0f12 0x171c63c88391b82 0x268400d8a430476 0x239c12c8685141e))))) (q (q (q (q (w 0x2b64539805910ca 0x226c44c88a3102e 0x14c4f48015000a 0x8ea017c00b001a) (w 0x1c3c3428a0f0036 0xbe005800d005e 0x1dc2018c54f1341 0x6ca01cc89b1652)) (q (w 0x226c59487210d6a 0x5aa01ec8a310ca 0x32020c6b50146 0x14ca01cc02f0072) (w 0x75c6e885e90262 0x1162738af51206 0x27fa025c01b0339 0x87c23f8d471b1a))) (q (q (w 0x13631b829d0d42 0x313402680ab0ead 0xddc1bc89ed1322 0x22c459487e50ca6) (w 0x29cc12c88e70ee2 0x23ac6e98ad910f2 0x282c02989d90542 0x1400d84dd008a)) (q (w 0x351c11786d2809b 0x6845d7803308fe 0x57c1a983db077e 0x11402688ab0e46) (w 0x12c26e801b047e 0x14ec002829d1ba6 0x12e38786850016 0x12e41928d390dcd)))) (q (q (q (w 0x1bf4288831f0902 0xcbc23780791bce 0x1374134875b17ba 0xa7409a804d8016) (w 0x1402588bb0a76 0x1c3c017800d002a 0x6c444402f8072 0x291403e81f08073)) (q (w 0x5ac01c800b14b2 0x340178a590352 0x159c026400d8016 0xa340038796805f) (w 0x34c42864007800a 0x106c26081a307ea 0x1a01cc6270c56 0x25c6544007801a))) (q (q (w 0x20ba025c6b502d6 0x73432a82c30e32 0x22ec03e870e809b 0x17c006802d0096) (w 0x3143cb404b800e 0x13e387889b1652 0x13c34389491365 0x1e003804b005a)) (q (w 0x12e35a809702d5 0x13e005801b0161 0x6c03e819d0e1d 0x296c260820080ab) (w 0x114273803f0c4e 0x154167823f0aca 0xa3412e80531ba6 0x1aa022c04f000a)))))) (q (q (q (q (q (w 0x1184642404f839a 0x28b44f489a10196 0x226453980590016 0x14c45d8df70e1e) (w 0x25cc08d40558016 0x2c402bcbdd082a 0x1c022800500aa 0x2b4202ac00b001a)) (q (w 0x36d44eb8ba10492 0x19144fa89f11c96 0x2b64029816b0096 0x1c8445d870f1132) (w 0x1c3c44d8b29121a 0x1c3a02ec0451176 0x15c020807d026a 0x114002829d00ba))) (q (q (w 0x1c006801500aa 0x222400d8006801b 0x319c5294015801a 0x296400381a903e2) (w 0x2c0068015148a 0x77c05a8d5c800f 0x2c2f38a2c801b 0x2264018870e802b)) (q (w 0x27f400a84d11d56 0x24528802104ca 0x3aac0b140158016 0x884268870f1132) (w 0x1a14507883b145a 0x24528802d002a 0x1c04d8021000a 0x251400340158016)))) (q (q (q (w 0xc60048478805b 0x1a1c018802b1365 0x54003809b005a 0x22ec41d81348057) (w 0xc445887670e1e 0xac0168007000a 0x77c0ab4007802a 0xae0038b8c802b)) (q (w 0xb6005800716cd 0xaa018c56505b1 0x39ca015c007023e 0x11602c8ad91766) (w 0xc34280a104a1 0x19b40e780450e32 0x219460581070192 0x1d9c59482e315b2))) (q (q (w 0x1c3c44d88991146 0x28f46fa88bb144e 0xe1c74f404591fe 0x1944f183c5062a) (w 0x1c8202ac8ff0542 0x83402a882f0ca2 0x41c62a80c913ee 0x2e3447f8b29121a)) (q (w 0x16644d81e680ab 0xac4e6804500aa 0x15600284ef000e 0xc47185610079) (w 0x36ba001c5c70a4e 0xa4c082834b06a6 0x136c2b083c5168e 0x23c17480b501e2))))) (q (q (q (q (w 0x2be452383770706 0x8c4379814b0c22 0x23fc0f5880f0f2a 0x219444c8a7313ee) (w 0xf340ff403d9146 0x17637786b70d42 0x17403f803d03cd 0x1f0c43d81ef0452)) (q (w 0x20943e681eb1106 0x3c4868687039e 0x8345c6829d0006 0x3154118805505c6) (w 0x32447f8a3d020e 0x273402285171652 0x1427780070056 0xc6c2068e9e8007))) (q (q (w 0x79a007c315070e 0x3c4f188d514ea 0x27dc37980030cda 0xa642b38b8d121a) (w 0x27340228a3d00aa 0x1427780070056 0x22fc3b381e68007 0x164003802b0006)) (q (w 0xb40158007149a 0xb614481fc8007 0xf618486c70515 0x11626b84490b0d) (w 0x7a2001c67b0005 0x8ac29387d3039a 0x1561508635041a 0x240b581db1335)))) (q (q (q (w 0xc04d867b1496 0xe00580070056 0x1e01e808f1d09 0x1c41428307002d) (w 0x39c41a582370526 0x5e01e808f1b1a 0x23242108d510a19 0x189c57881a30976)) (q (w 0x159401882cf0c56 0x3341ae402b851a 0xf5a018c3590546 0xa1c016403d8d86) (w 0x137400b808f07b6 0x5cc0228256805b 0xf441682e118a2 0x201436086c300c2))) (q (q (w 0x1162e38ad90e82 0x36a02cc00b0da5 0x2c0ec405d8016 0x10614e80408017) (w 0x20142a081730b09 0x634006815680c7 0x3628b84ef00ae 0x125c17086dd0e7d)) (q (w 0x22f401e8d6b189e 0x1b04361890d0062 0x1960b6860e8063 0x35ac33681bd05c2) (w 0x192033c863117e 0x6f402282e110be 0x1b043618d6b0cda 0x183a022c03d0b8e))))))) (q (q (q (q (q (q (w 0x1960408195037a 0x42c105814501e9 0xb846bb860f0326 0x44c2e38065037a) (w 0x2bcc1098bac80d7 0x1543ea406f856a 0x20c03780f50542 0x230c432806b0912)) (q (w 0x19c3f88045117a 0x3154392803d06a6 0x82436086c30c6a 0x171c02e81130062) (w 0x2b6401a804480ab 0x15445888ab0fca 0x197c0188209005a 0x48c33e805d0226))) (q (q (w 0x3d2018c68f0cfe 0x1d040f283771d42 0xd602e890d117a 0x15675086190721) (w 0x1fbc0e8866b1af5 0xf1402a406b921a 0x145c277818d0236 0x135c336803680ab)) (q (w 0x8540fc80550b8e 0x73403580f5062a 0x1f943ea8ab5038e 0x22f44588d6b189e) (w 0xa8c4868d69018e 0x174089820902fe 0x19f406c8635016e 0x27433f8123053a)))) (q (q (q (w 0x3a8425c831080ab 0x91c116406b80de 0x1f3c0e6878505a2 0xafc17080e1031e) (w 0x3d4150817905d2 0x1f943a0837700d6 0x1b7433587ef117a 0x2ae40d688b10db6)) (q (w 0xc7401685c70e42 0x44c347803100aa 0x36431a80b700ba 0x27433f81230cfa) (w 0xb841bf80f48063 0x30bc5f585d1001e 0xf24204400f9ad6 0x2ab40d88b170926))) (q (q (w 0x22f4439887b109e 0x1f4c411800f117e 0x3154115806103d6 0x17408980c9020e) (w 0x3e18e80d90a2e 0x174433281d5009d 0x35ac6178beb0c7e 0x21fc56c884f155a)) (q (w 0x22c445988ab10da 0x15455c831d001e 0xc400880f70026 0x19fc06c81230ace) (w 0x13bc33386350cfa 0x7ec08a80b700ba 0x1a40208122801f 0x174008864504d2))))) (q (q (q (q (w 0x35ec02b80148063 0x48c02980f51226 0x1f9455a889f038e 0x24343f78d691162) (w 0xc05b805d000a 0x215401d8dd0802b 0x1b4091829d1206 0x2dbc034889507b6)) (q (w 0xb63228af5005a 0x172017c02f00ad 0x118c542403b9706 0x75c0e782930276) (w 0x1cf41bb85a7112a 0x30cc14b40418e82 0xf34006404f8b4e 0x199423881c7039a))) (q (q (w 0x13a006c3e7095e 0x10602081cf0b9e 0x15602e8c4d0139 0x154020835f1979) (w 0x1f5456c8179001a 0x22d443687e50fe2 0x44c01d88b11156 0x3606c82a100ba)) (q (w 0x19941af842d0959 0x5e401b81cd05a2 0x218445e886d0fca 0x1b5c26c84d70fde) (w 0x36a40d688b10db2 0x342e387211572 0x3d4150802f01b2 0x174089829d00a6)))) (q (q (q (w 0xb40e480f7016e 0x7ec01880150412 0x140078099022a 0xd4c086400d8006) (w 0x2ec33b82a100f6 0x375c197841501ea 0x1a406c86490c8e 0x3409181d30d12)) (q (w 0x26401880150412 0x2dc02e8005001e 0x3600181fb022a 0x5b400b82110089) (w 0x19b45ab8297027e 0x73c35b831d1ad6 0x1a007c6c10d86 0xa8412b400784ba))) (q (q (w 0x5c2688da9002b 0x1d045ab8377027e 0xc7439088ab15b2 0x17c02980f4805b) (w 0x7ec05b805d03ca 0x126429d808a805f 0xd2c36f86fb0526 0xddc01e83531106)) (q (w 0x19b439e8c550e4a 0x1f8c45e88b50e82 0x160c42b88170fb6 0x112c00f86ab087e) (w 0x1adc025864509a2 0x17408986b50022 0x1344031401f8cce 0x2d5c1bb813f002e)))))) (q (q (q (q (q (w 0x1c844558ad90e82 0x73455a40318d1e 0x149420287e50002 0x19a404e805b1162) (w 0x1d04336873d0496 0x243442488bd1ad6 0x45402e81130546 0x606181e103f6)) (q (w 0x134445580150219 0x3c00b8c5506c2 0x1d045ab8377027e 0x38c0928ac6801f) (w 0x1c04e805b00ca 0x82406181e1022a 0x5608981cf0f4e 0x13440578edf002d))) (q (q (w 0xa8441782d5098e 0xa43c8801501ea 0x205c4328c550462 0x230c3f287f11652) (w 0x197c00788bf117a 0x13bc01686c30d82 0x7ec08a805d0226 0x19f431a80c303c2)) (q (w 0x600082090cfe 0x407b80130f81 0x7840fd805d0132 0xc45c180f68003) (w 0xbc10480b7003e 0x1402e80c30cce 0x302007c1fb03c2 0xb9c3508647043e)))) (q (q (q (w 0x36456382b50c7e 0x74c34480230cca 0x174c091816702e6 0x1427782db00a6) (w 0x3dc10480c3016e 0xf52009c3770392 0xd8435080af0362 0x1994168833f06be)) (q (w 0x1f4c1d181cd004e 0x134c26a878b105a 0x13c15f827f010a 0xa8460487d50866) (w 0x21fc402801301ea 0x22cc455886d0fca 0x1cf436b800f1162 0x44c27787410cda))) (q (q (w 0x7c01881c901ee 0x4333802f0412 0x340f080c3016e 0x1402e811503f6) (w 0x87c130400f8006 0xad409183490d12 0x142778053070e 0x15242148c848027)) (q (w 0x190416a80af07da 0x4c07a82a1105e 0x20743c8804d0cca 0xd4c0308231039e) (w 0x2c064810718aa 0x1f943f18b2910f6 0x3c45f88bd10da 0x7c01880f70392))))) (q (q (q (q (w 0x4333802f0412 0x174089800509de 0x7840fd8115016e 0x6001800d0186) (w 0x3240838c5503d5 0x134402380c2801b 0x440e480491b52 0x401080b70012)) (q (w 0xfa000c00300ba 0xb3c02182d90072 0x260028565051a 0x2db437580250fb9) (w 0x24015400f853a 0x2a5c04e4009800a 0x17448683790fde 0x351c01940138542))) (q (q (w 0x16425d825507b6 0xc0c5d7847f0dd6 0x14c07a80130412 0xa3412e80b7053a) (w 0x400480c3000a 0x8bc04440098006 0x13040198d8d00e2 0x18ac31381a30342)) (q (w 0x2dcc1f040139182 0x14cc0ab85e919b6 0x50c6bd80df03be 0x1374029801b01ea) (w 0x1fbc00280010aca 0xc02e80b7121a 0xa7430e85e8802b 0x16bc52d826c802f)))) (q (q (q (w 0xa4c00b80130a66 0x159426e805309ce 0x4e002823f07b6 0x24343f784c50139) (w 0x5e001805d016e 0x6e0008003044d 0x66091801905d9 0x3d400b80150185)) (q (w 0x2200ac00300a6 0x3c00981c9012a 0x3d415080150412 0x1400c8dd300a6) (w 0x400180b700ba 0xe00d800303f6 0x600189450001 0x67c000830f0125))) (q (q (w 0x2607d831e8007 0x103420883911d41 0x83c18380e6801f 0x46c10986fb025e) (w 0x144007856715c2 0x2741858123028e 0x2b2009c0b70002 0x2200acea1006a)) (q (w 0xc4455e8ae10972 0x54028800f0ace 0xc2c09180130b8e 0x40a38005013a) (w 0x45404c81fb016e 0xc11340098006 0x1f52004c009001f 0x3439280670582)))))))) (q (q (q (w 0x1b0436188ab18aa 0x1c01684d104ae 0xf2003c63505b6 0x73433282d7019a) (w 0x1f943ea84d507d2 0x206c458818b10da 0x1d04468824d0496 0xd642028861117a)) (q (w 0x3631a82a3121a 0x2ca40d582c10015 0x3dc0088eed117a 0x1740068209000e) (w 0x19f431a84ef0226 0x404c8147000a 0x78404e805b016e 0xc0fd81150186))) (q (q (w 0x2d12002c00f0012 0x11d41e0815b18fe 0x26433f8123053a 0x1417f83930006) (w 0xe0078001028e 0xc0a380530409 0x740a340058002 0x280010006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268531 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z937,Z4102,Z937,Z937⟩,Z1754,Z2431⟩,⟨⟨(R u7 Z296 7),Z3809,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1148 71),(R u70 Z1949 70),(R u52 Z2656 52)⟩,⟨⟨(R Z524 u76 76),Z3928,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1377,Z2155,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z720 71),Z4011,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1553,Z2276,Z3384⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,Z4122,Z1009,Z1009⟩,Z1795,Z2474⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3862,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1220 57),(R u71 Z1993 71),(R Z2725 u61 61)⟩,⟨⟨Z596,(R Z3948 u90 90),Z596,Z596⟩,Z1430,(R Z2193 u59 59),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u96 Z775 96),(R Z4030 u76 76),(R u96 Z775 96),(R u96 Z775 96)⟩,Z1576,Z2358,Z3436⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3710,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1051 u69 69),Z4144,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1860,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z411 65),Z3884,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1270,(R u120 Z2051 120),(R u50 Z2770 50)⟩,⟨⟨Z633,Z3968,Z633,Z633⟩,Z1465,Z2226,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z835 65),(R Z4049 u90 90),(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R u96 Z1638 96) u128 128),Z2381,Z3489⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3759,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R Z1903 u69 69),(R u52 (R u50 Z2557 50) 52)⟩,⟨⟨Z477,(R Z3908 u90 90),Z477,Z477⟩,Z1334,(R u121 Z2098 121),(R u120 Z2901 120)⟩,⟨⟨(R u70 Z677 70),Z3986,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,Z2242,Z3327⟩,⟨⟨Z899,Z4069,Z899,Z899⟩,Z1695,Z2410,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3602,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z947,Z4107,Z947,Z947⟩,Z1768,Z2435⟩,⟨⟨(R u71 Z303 71),Z3830,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1163,Z1958,(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨Z533,Z3934,Z533,Z533⟩,Z1385,Z2161,(R u121 Z2978 121)⟩,⟨⟨(R u71 Z727 71),(R Z4015 u76 76),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1562 96),(R (R Z2301 u46 46) u61 61),Z3390⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3665,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1025 u5 5),Z4127,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u52 Z1802 52),Z2483⟩,⟨⟨(R u1 Z370 1),Z3868,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1229 57),(R Z2005 u119 119),Z2745⟩,⟨⟨Z607,Z3952,Z607,Z607⟩,Z1439,Z2201,Z3201⟩,⟨⟨(R u1 Z795 1),Z4034,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1616 96),Z2362,Z3443⟩⟩,⟨⟨⟨Z161,Z3718,Z161,Z161⟩,⟨(R u6 Z1074 6),Z4155,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1875 u5 5),(R u121 Z2529 121)⟩,⟨⟨Z425,Z3896,Z425,Z425⟩,Z1280,(R u57 Z2067 57),(R u120 Z2783 120)⟩,⟨⟨(R u6 Z644 6),Z3974,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1476 u125 125),Z2230,(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128)⟩,⟨⟨Z847,(R Z4054 u90 90),Z847,Z847⟩,(R u1 Z1653 1),Z2387,Z3509⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3775,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1118 7),(R u6 Z1915 6),(R u52 Z2600 52)⟩,⟨⟨Z484,Z3912,Z484,Z484⟩,(R Z1346 u59 59),(R u121 Z2106 121),(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩,⟨⟨(R u7 Z688 7),Z3993,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1510 96),Z2252,Z3335⟩,⟨⟨Z913,Z4075,Z913,Z913⟩,(R u50 Z1707 50),Z2415,Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3610,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z972,Z4112,Z972,Z972⟩,Z1777,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z311 71),Z3839,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 Z1194 96),(R u7 Z1968 7),Z2703⟩,⟨⟨Z550,Z3938,Z550,Z550⟩,Z1395,Z2167,Z3094⟩,⟨⟨Z735,(R Z4020 u76 76),Z735,Z735⟩,(R u96 Z1566 96),Z2311,Z3417⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3689,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1034,Z4132,Z1034,Z1034⟩,Z1832,(R Z2487 u128 128)⟩,⟨⟨(R u1 Z379 1),Z3876,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1235 57),(R Z2034 u56 56),(R Z2751 u125 125)⟩,⟨⟨Z613,Z3958,Z613,Z613⟩,(R Z1450 u61 61),(R Z2217 u123 123),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u1 Z804 1),Z4039,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1624 96),Z2367,Z3469⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3724,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1089 70),Z4160,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1884,(R u52 (R u50 Z2542 50) 52)⟩,⟨⟨Z437,Z3900,Z437,Z437⟩,(R Z1291 u58 58),(R u57 Z2076 57),(R u120 Z2794 120)⟩,⟨⟨(R u70 Z661 70),Z3978,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1480 u125 125),Z2234,Z3317⟩,⟨⟨(R u50 Z858 50),(R Z4060 u90 90),(R u50 Z858 50),(R u50 Z858 50)⟩,(R u65 Z1670 65),Z2392,Z3522⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3786,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1126 7),(R Z1926 u46 46),(R (R (R Z2641 u116 116) u119 119) u123 123)⟩,⟨⟨Z496,Z3918,Z496,Z496⟩,Z1350,Z2121,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z697 7),Z3997,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1522 96),Z2260,Z3353⟩,⟨⟨Z924,Z4080,Z924,Z924⟩,Z1724,Z2420,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1001 u116 116),Z4117,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1784,Z2465⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3858,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u120 Z1202 120),(R u7 Z1977 7),Z2712⟩,⟨⟨Z580,(R Z3944 u76 76),Z580,Z580⟩,Z1410,Z2177,(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R Z760 u32 32),(R Z4024 u76 76),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1571,(R Z2327 u125 125),Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3703,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,Z4138,Z1041,Z1041⟩,(R Z1849 u116 116),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u65 Z399 65),Z3880,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1258 121),(R u120 Z2043 120),(R u50 Z2759 50)⟩,⟨⟨Z622,Z3962,Z622,Z622⟩,Z1456,(R Z2222 u123 123),Z3211⟩,⟨⟨(R u65 Z824 65),Z4045,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1634 96),Z2372,Z3479⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3739,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1097 70),Z4167,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1892,(R u50 Z2548 50)⟩,⟨⟨Z454,(R Z3904 u76 76),Z454,Z454⟩,(R Z1295 u58 58),(R u57 Z2083 57),Z2821⟩,⟨⟨(R u70 Z670 70),Z3982,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,Z2238,Z3321⟩,⟨⟨(R (R Z895 u90 90) u114 114),Z4065,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,(R u65 Z1682 65),Z2399,Z3539⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3801,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1132,(R u70 Z1941 70),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z516,Z3922,Z516,Z516⟩,(R Z1372 u123 123),(R Z2141 u58 58),(R u121 Z2933 121)⟩,⟨⟨(R u7 Z704 7),Z4003,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1547,(R Z2271 u76 76),Z3376⟩,⟨⟨Z929,Z4085,Z929,Z929⟩,(R Z1745 u114 114),Z2425,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z939,Z4103,Z939,Z939⟩,Z1757,Z2432⟩,⟨⟨(R u7 Z297 7),Z3820,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1150 71),(R u70 Z1950 70),(R u52 Z2657 52)⟩,⟨⟨(R Z525 u76 76),Z3929,(R Z525 u76 76),(R Z525 u76 76)⟩,Z1378,Z2156,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4012,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1555 u32 32),(R (R Z2297 u46 46) u61 61),Z3385⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1013,Z4123,Z1013,Z1013⟩,Z1796,Z2476⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3863,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1223 57),(R u71 Z1997 71),(R Z2726 u61 61)⟩,⟨⟨Z599,Z3949,Z599,Z599⟩,Z1431,(R Z2194 u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u96 Z781 96),(R Z4031 u76 76),(R u96 Z781 96),(R u96 Z781 96)⟩,Z1578,Z2359,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3713,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1053 u69 69),Z4145,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1866,(R u57 Z2506 57)⟩,⟨⟨Z417,Z3885,Z417,Z417⟩,Z1274,(R u120 Z2054 120),(R u50 Z2771 50)⟩,⟨⟨(R u6 Z635 6),Z3969,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1466,Z2227,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z837 65),(R Z4051 u90 90),(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R u96 Z1639 96) u128 128),Z2382,Z3500⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3760,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1105,Z1905,(R u50 Z2560 50)⟩,⟨⟨Z478,Z3909,Z478,Z478⟩,Z1336,(R u121 Z2100 121),(R (R u120 (R (R Z2906 u116 116) u119 119) 120) u128 128)⟩,⟨⟨(R u70 Z679 70),Z3987,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1502 u32 32),Z2243,Z3328⟩,⟨⟨Z900,Z4071,Z900,Z900⟩,Z1698,Z2412,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z949,Z4108,Z949,Z949⟩,Z1769,(R (R Z2456 u46 46) u64 64)⟩,⟨⟨(R u71 Z308 71),Z3833,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1164,(R u7 Z1962 7),(R u52 Z2667 52)⟩,⟨⟨Z534,Z3935,Z534,Z534⟩,Z1389,Z2164,(R (R Z2998 u90 90) u114 114)⟩,⟨⟨(R u71 Z729 71),(R (R Z4016 u76 76) u90 90),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1563 96),(R Z2302 u61 61),Z3412⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3666,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1027 u5 5),Z4129,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1812,(R Z2484 u128 128)⟩,⟨⟨(R u1 Z373 1),Z3873,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1231 57),Z2011,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z609,Z3955,Z609,Z609⟩,Z1440,Z2203,Z3202⟩,⟨⟨(R u1 Z798 1),Z4036,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1618 96),Z2363,Z3445⟩⟩,⟨⟨⟨Z164,Z3719,Z164,Z164⟩,⟨(R u6 Z1077 6),Z4156,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1880,(R u121 Z2531 121)⟩,⟨⟨Z431,Z3897,Z431,Z431⟩,Z1283,(R u57 Z2070 57),Z2787⟩,⟨⟨(R u6 Z647 6),Z3975,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1477 u125 125),Z2231,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u50 Z849 50),(R Z4055 u90 90),(R u50 Z849 50),(R u50 Z849 50)⟩,(R u1 Z1656 1),Z2388,Z3512⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3776,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),(R u6 Z1918 6),(R u52 Z2601 52)⟩,⟨⟨Z490,Z3915,Z490,Z490⟩,(R Z1347 u59 59),(R u121 Z2107 121),(R (R u120 (R (R Z2910 u116 116) u119 119) 120) u128 128)⟩,⟨⟨(R u7 Z691 7),Z3994,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1511 96),Z2254,Z3337⟩,⟨⟨Z916,Z4076,Z916,Z916⟩,(R u50 Z1710 50),Z2416,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z994,Z4113,Z994,Z994⟩,Z1778,(R (R Z2461 u46 46) u64 64)⟩,⟨⟨(R u71 Z312 71),Z3840,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u120 Z1196 120),(R u7 Z1971 7),Z2704⟩,⟨⟨Z551,Z3939,Z551,Z551⟩,(R Z1400 u32 32),Z2168,(R (R (R Z3099 u116 116) u123 123) u128 128)⟩,⟨⟨Z739,(R Z4021 u76 76),Z739,Z739⟩,(R u96 Z1567 96),(R Z2323 u125 125),Z3422⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3690,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1035,Z4134,Z1035,Z1035⟩,(R Z1846 u116 116),Z2488⟩,⟨⟨(R u1 Z382 1),Z3877,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1237,Z2038,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z616,Z3959,Z616,Z616⟩,(R Z1451 u61 61),(R Z2219 u123 123),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u1 Z809 1),Z4040,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u96 Z1625 96),Z2368,Z3470⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3733,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1091 70),Z4161,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1886,(R u52 (R u50 Z2544 50) 52)⟩,⟨⟨Z440,Z3901,Z440,Z440⟩,(R Z1292 u58 58),(R u57 Z2078 57),(R Z2804 u114 114)⟩,⟨⟨(R u70 Z664 70),(R Z3979 u76 76),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,Z2235,Z3318⟩,⟨⟨(R u50 Z860 50),(R Z4061 u90 90),(R u50 Z860 50),(R u50 Z860 50)⟩,(R u65 Z1673 65),Z2393,Z3524⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3787,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1127 7),(R u70 Z1935 70),(R (R (R Z2642 u116 116) u119 119) u123 123)⟩,⟨⟨Z500,Z3919,Z500,Z500⟩,Z1353,Z2126,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z700 7),Z3998,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1523 96),Z2261,Z3372⟩,⟨⟨Z925,Z4081,Z925,Z925⟩,Z1730,Z2421,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1002 u116 116),Z4118,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1786,Z2466⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3859,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u120 (R u96 Z1204 96) 120),(R u7 Z1978 7),Z2713⟩,⟨⟨Z583,Z3945,Z583,Z583⟩,(R u96 Z1419 96),Z2185,(R (R (R Z3103 u116 116) u123 123) u128 128)⟩,⟨⟨(R Z763 u32 32),(R Z4026 u76 76),(R Z763 u32 32),(R Z763 u32 32)⟩,Z1572,(R Z2328 u125 125),Z3432⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3706,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1043,Z4139,Z1043,Z1043⟩,(R Z1850 u116 116),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u65 Z405 65),Z3881,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1260 121),(R u120 Z2045 120),(R u50 Z2760 50)⟩,⟨⟨Z625,Z3963,Z625,Z625⟩,Z1457,Z2223,Z3231⟩,⟨⟨(R u65 Z830 65),Z4046,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u96 Z1635 96) u128 128),Z2374,Z3481⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3756,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1099 70),Z1895,(R u50 Z2551 50)⟩,⟨⟨(R (R Z468 u76 76) u90 90),Z3905,(R (R Z468 u76 76) u90 90),(R (R Z468 u76 76) u90 90)⟩,Z1322,Z2086,Z2823⟩,⟨⟨(R u70 Z673 70),(R Z3983 u90 90),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,Z2239,Z3322⟩,⟨⟨(R (R Z896 u90 90) u114 114),Z4066,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,(R u65 Z1685 65),Z2401,Z3540⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3803,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u71 Z1139 71),(R u70 Z1944 70),(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨Z519,Z3923,Z519,Z519⟩,(R Z1373 u123 123),(R (R Z2142 u46 46) u58 58),(R u121 Z2934 121)⟩,⟨⟨(R u7 Z706 7),Z4005,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1549,(R Z2272 u76 76),Z3378⟩,⟨⟨Z931,Z4087,Z931,Z931⟩,Z1746,Z2427,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z942,Z4104,Z942,Z942⟩,Z1760,Z2433⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3823,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),(R u70 Z1951 70),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨Z528,Z3930,Z528,Z528⟩,Z1379,Z2158,(R u121 Z2973 121)⟩,⟨⟨(R u71 Z723 71),Z4013,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1559 u32 32),(R (R Z2299 u46 46) u61 61),Z3386⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3661,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1019,Z4124,Z1019,Z1019⟩,Z1798,Z2479⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3864,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1225 57),(R u71 Z1999 71),Z2733⟩,⟨⟨(R Z601 u5 5),Z3950,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1434,(R Z2195 u59 59),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z787 u76 76),(R Z4032 u90 90),(R Z787 u76 76),(R Z787 u76 76)⟩,Z1579,Z2360,Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3715,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1057,Z4146,Z1057,Z1057⟩,Z1869,(R u121 Z2525 121)⟩,⟨⟨Z421,Z3886,Z421,Z421⟩,Z1275,Z2059,(R u120 Z2781 120)⟩,⟨⟨(R u6 Z638 6),Z3970,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1468,Z2228,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z840,(R Z4052 u90 90),Z840,Z840⟩,Z1640,Z2383,Z3501⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3762,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1110,(R u6 Z1909 6),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z480,Z3910,Z480,Z480⟩,(R Z1344 u59 59),(R u121 Z2102 121),(R (R u120 (R (R Z2907 u116 116) u119 119) 120) u128 128)⟩,⟨⟨Z682,Z3988,Z682,Z682⟩,(R Z1505 u32 32),Z2250,Z3331⟩,⟨⟨Z903,Z4072,Z903,Z903⟩,(R u50 Z1701 50),Z2413,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3606,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z950,Z4110,Z950,Z950⟩,Z1774,(R (R Z2458 u46 46) u64 64)⟩,⟨⟨(R u71 Z309 71),Z3835,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1187 u32 32) u56 56),(R u7 Z1965 7),(R (R u52 Z2672 52) u56 56)⟩,⟨⟨Z537,Z3936,Z537,Z537⟩,Z1390,Z2165,Z3052⟩,⟨⟨(R u71 Z730 71),(R Z4017 u76 76),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1564 96),Z2304,Z3413⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3670,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1028 u5 5),Z4130,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u52 Z1813 52),(R Z2485 u128 128)⟩,⟨⟨(R u1 Z376 1),Z3874,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1232 57),Z2016,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z610,Z3956,Z610,Z610⟩,Z1442,Z2205,Z3204⟩,⟨⟨(R u1 Z800 1),Z4037,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1619 96),Z2365,Z3446⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3721,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1079,Z4157,Z1079,Z1079⟩,Z1881,(R u121 Z2532 121)⟩,⟨⟨Z433,Z3898,Z433,Z433⟩,Z1286,(R u57 Z2072 57),Z2788⟩,⟨⟨(R u6 Z650 6),Z3976,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),Z2232,(R (R (R Z3262 u119 119) u123 123) u128 128)⟩,⟨⟨(R u50 Z854 50),(R Z4057 u90 90),(R u50 Z854 50),(R u50 Z854 50)⟩,(R u1 Z1658 1),Z2389,Z3517⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3778,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1122 7),(R u6 Z1921 6),(R u52 Z2604 52)⟩,⟨⟨Z493,Z3916,Z493,Z493⟩,(R Z1348 u59 59),(R u121 Z2109 121),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u7 Z694 7),Z3995,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1516,Z2255,Z3339⟩,⟨⟨Z919,Z4078,Z919,Z919⟩,Z1715,Z2418,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z999 u116 116),Z4114,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1780,Z2462⟩,⟨⟨(R u71 Z313 71),Z3841,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u120 (R u96 Z1198 96) 120),(R u7 Z1974 7),Z2706⟩,⟨⟨Z552,Z3942,Z552,Z552⟩,(R u96 Z1406 96),Z2169,(R (R (R Z3100 u116 116) u123 123) u128 128)⟩,⟨⟨Z746,(R Z4022 u76 76),Z746,Z746⟩,(R u96 Z1569 96),(R Z2325 u125 125),Z3424⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3691,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1037,Z4135,Z1037,Z1037⟩,Z1847,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u1 Z383 1),Z3878,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1255 121),(R u120 Z2040 120),Z2753⟩,⟨⟨Z618,Z3960,Z618,Z618⟩,(R Z1453 u61 61),(R Z2220 u123 123),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z814,Z4042,Z814,Z814⟩,(R u96 Z1627 96),Z2369,Z3471⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3735,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1093 70),Z4165,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1889,(R u52 (R u50 Z2545 50) 52)⟩,⟨⟨Z442,Z3902,Z442,Z442⟩,(R Z1293 u58 58),(R u57 Z2080 57),Z2817⟩,⟨⟨(R u70 Z667 70),(R Z3980 u76 76),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,Z2236,Z3319⟩,⟨⟨(R u50 Z863 50),(R Z4062 u90 90),(R u50 Z863 50),(R u50 Z863 50)⟩,(R u65 Z1676 65),Z2394,Z3531⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3789,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1129 7),(R u70 Z1938 70),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z512,Z3920,Z512,Z512⟩,(R Z1370 u123 123),(R (R Z2138 u46 46) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z701 7),Z3999,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1532 u90 90),Z2263,Z3373⟩,⟨⟨Z926,Z4082,Z926,Z926⟩,(R Z1742 u114 114),Z2422,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1003 u116 116),Z4120,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1789,Z2470⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3860,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u120 (R u96 Z1207 96) 120),(R u71 Z1988 71),(R Z2721 u61 61)⟩,⟨⟨Z586,Z3946,Z586,Z586⟩,Z1428,(R Z2191 u59 59),(R (R Z3104 u116 116) u128 128)⟩,⟨⟨(R u96 Z768 96),(R Z4027 u76 76),(R u96 Z768 96),(R u96 Z768 96)⟩,Z1573,Z2356,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3707,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1045,Z4141,Z1045,Z1045⟩,(R Z1851 u116 116),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z408 65),Z3882,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1261 121),Z2048,Z2761⟩,⟨⟨(R Z627 u69 69),Z3964,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1459,Z2224,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4047,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R u96 Z1636 96) u128 128),Z2377,Z3483⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3757,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1100 70),(R Z1900 u69 69),(R u52 (R u50 Z2553 50) 52)⟩,⟨⟨(R (R Z473 u76 76) u90 90),Z3906,(R (R Z473 u76 76) u90 90),(R (R Z473 u76 76) u90 90)⟩,Z1328,(R u121 Z2093 121),Z2824⟩,⟨⟨(R u70 Z674 70),(R Z3984 u90 90),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,Z2240,Z3323⟩,⟨⟨(R (R Z897 u90 90) u114 114),Z4067,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1687,Z2404,Z3545⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3805,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1142 71),(R u70 Z1946 70),(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨(R Z521 u76 76),Z3924,(R Z521 u76 76),(R Z521 u76 76)⟩,(R Z1374 u123 123),(R (R Z2143 u46 46) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z714 71),Z4009,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1550,(R Z2273 u76 76),Z3380⟩,⟨⟨Z933,Z4088,Z933,Z933⟩,Z1748,Z2429,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3598,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z945,Z4105,Z945,Z945⟩,Z1763,Z2434⟩,⟨⟨(R u71 Z301 71),Z3824,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1158 u119 119),Z1952,(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨Z531,Z3933,Z531,Z531⟩,Z1383,Z2160,(R u121 Z2975 121)⟩,⟨⟨(R u71 Z726 71),Z4014,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1561 96),(R (R Z2300 u46 46) u61 61),Z3388⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨Z1022,Z4126,Z1022,Z1022⟩,Z1799,(R Z2482 u128 128)⟩,⟨⟨Z368,Z3866,Z368,Z368⟩,(R u57 Z1226 57),(R u71 Z2002 71),Z2736⟩,⟨⟨(R Z602 u5 5),Z3951,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1436,(R Z2196 u59 59),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z792,Z4033,Z792,Z792⟩,(R u96 Z1614 96),Z2361,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3716,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1065 6),Z4153,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1874 u5 5),(R u121 Z2528 121)⟩,⟨⟨Z424,Z3895,Z424,Z424⟩,Z1277,Z2064,(R u120 Z2782 120)⟩,⟨⟨(R u6 Z641 6),Z3973,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1471,Z2229,(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128)⟩,⟨⟨Z845,(R Z4053 u90 90),Z845,Z845⟩,(R u1 Z1647 1),Z2385,Z3503⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3763,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1116 7),(R u6 Z1912 6),Z2594⟩,⟨⟨Z481,Z3911,Z481,Z481⟩,(R Z1345 u59 59),(R u121 Z2104 121),(R u120 (R (R Z2908 u116 116) u119 119) 120)⟩,⟨⟨Z686,Z3991,Z686,Z686⟩,(R u96 Z1509 96),Z2251,Z3333⟩,⟨⟨Z907,Z4074,Z907,Z907⟩,(R u50 Z1705 50),Z2414,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3608,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z4111,Z951,Z951⟩,Z1775,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u71 Z310 71),Z3837,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u120 Z1193 120),(R u7 Z1967 7),Z2700⟩,⟨⟨Z539,Z3937,Z539,Z539⟩,Z1391,Z2166,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),(R Z4018 u76 76),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1565 96),Z2306,Z3415⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3677,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1032,Z4131,Z1032,Z1032⟩,Z1830,(R Z2486 u128 128)⟩,⟨⟨(R u1 Z377 1),Z3875,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1234 57),Z2022,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z612,Z3957,Z612,Z612⟩,Z1445,Z2214,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u1 Z802 1),Z4038,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1621 96),Z2366,Z3454⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3722,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u70 Z1086 70),Z4159,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1883,(R Z2537 u114 114)⟩,⟨⟨Z434,Z3899,Z434,Z434⟩,Z1290,(R u57 Z2074 57),(R u120 Z2793 120)⟩,⟨⟨(R Z656 u46 46),Z3977,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1479 u125 125),Z2233,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨⟨Z856,(R Z4058 u90 90),Z856,Z856⟩,(R u1 Z1659 1),Z2390,Z3519⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3780,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1124 7),(R u6 Z1924 6),(R Z2620 u59 59)⟩,⟨⟨Z495,Z3917,Z495,Z495⟩,Z1349,Z2117,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z695 7),Z3996,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1517,Z2257,Z3341⟩,⟨⟨Z921,Z4079,Z921,Z921⟩,Z1721,Z2419,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1000 u116 116),Z4115,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1783,Z2463⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3854,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u96 Z1200 96),(R u7 Z1976 7),Z2710⟩,⟨⟨Z553,(R Z3943 u76 76),Z553,Z553⟩,(R u96 Z1408 96),Z2170,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨Z752,(R Z4023 u76 76),Z752,Z752⟩,(R u96 Z1570 96),(R Z2326 u125 125),Z3425⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3696,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1039,Z4137,Z1039,Z1039⟩,(R Z1848 u116 116),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u65 Z396 65),Z3879,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1257 121),Z2042,(R u50 Z2758 50)⟩,⟨⟨Z619,Z3961,Z619,Z619⟩,(R Z1454 u61 61),(R Z2221 u123 123),(R Z3210 u128 128)⟩,⟨⟨(R u65 Z821 65),Z4043,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1630 96),Z2371,Z3472⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3737,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1095 70),Z4166,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1890,(R u50 Z2547 50)⟩,⟨⟨Z443,(R Z3903 u76 76),Z443,Z443⟩,(R Z1294 u58 58),(R u57 Z2081 57),Z2820⟩,⟨⟨(R u70 Z668 70),Z3981,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,Z2237,Z3320⟩,⟨⟨Z866,Z4063,Z866,Z866⟩,(R u65 Z1679 65),Z2396,Z3536⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3793,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1130 7),(R u70 Z1940 70),(R (R (R Z2645 u116 116) u119 119) u123 123)⟩,⟨⟨Z513,Z3921,Z513,Z513⟩,(R Z1371 u123 123),(R (R Z2140 u46 46) u58 58),(R u121 Z2932 121)⟩,⟨⟨(R u7 Z703 7),Z4000,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1534,Z2266,Z3375⟩,⟨⟨Z928,Z4084,Z928,Z928⟩,(R Z1744 u114 114),Z2424,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,Z4121,Z1004,Z1004⟩,Z1794,Z2472⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3861,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1216,(R u71 Z1991 71),(R Z2722 u61 61)⟩,⟨⟨Z590,(R Z3947 u90 90),Z590,Z590⟩,Z1429,Z2192,Z3158⟩,⟨⟨Z769,(R Z4029 u76 76),Z769,Z769⟩,Z1575,Z2357,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3708,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1048,Z4142,Z1048,Z1048⟩,Z1852,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z409 65),Z3883,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1263 u90 90),(R u120 Z2049 120),Z2762⟩,⟨⟨(R Z628 u69 69),Z3967,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1460,Z2225,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z834 65),(R Z4048 u90 90),(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R u96 Z1637 96) u128 128),Z2379,Z3486⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3758,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1102 70),(R Z1901 u69 69),(R u52 (R u50 Z2554 50) 52)⟩,⟨⟨Z474,(R Z3907 u90 90),Z474,Z474⟩,Z1330,(R u121 Z2096 121),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z676 70),Z3985,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,Z2241,Z3324⟩,⟨⟨Z898,Z4068,Z898,Z898⟩,Z1693,Z2409,Z3555⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3806,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1144 71),(R u70 Z1947 70),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨(R Z522 u76 76),Z3927,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1375,Z2154,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z717 71),Z4010,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1552,(R Z2275 u76 76),Z3382⟩,⟨⟨Z935,Z4089,Z935,Z935⟩,Z1751,Z2430,Z3591⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
