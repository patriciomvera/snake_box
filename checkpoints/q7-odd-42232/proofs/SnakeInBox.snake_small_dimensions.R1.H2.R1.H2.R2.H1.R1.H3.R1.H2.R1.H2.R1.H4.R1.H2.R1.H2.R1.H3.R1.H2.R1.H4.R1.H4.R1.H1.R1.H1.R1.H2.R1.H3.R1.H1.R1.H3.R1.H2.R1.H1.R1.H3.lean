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
private def s2457215 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119858042454056) (lf 155653) (lf 155653)) (lf 3691405347) (lf 121510599237829) (lf 16711876792)) (node (node (lf 3422724115) (lf 136354877866086) (lf 3422724115) (lf 3422724115)) (lf 855787295844221098) (lf 123709890977997) (lf 3506487)) (node (lf 12684861595) (lf 1613893) (lf 1013431976714764496) (lf 3424633)) (node (lf 127005875364007) (lf 14832738507) (lf 8389500973) (lf 13422362631))) (node (node (node (lf 303109) (lf 138550679928886) (lf 303109) (lf 303109)) (lf 12685090965) (lf 999917878962176150) (lf 210015244501054)) (node (lf 14295408787) (lf 1548445) (lf 9298167940976811278492) (lf 3244363)) (node (lf 10805829787) (lf 98530627489893313900199942) (lf 15504007331) (lf 3408255)) (node (lf 58827831894059) (lf 7449862223) (lf 16040943823) (lf 16912539772))) (node (node (node (lf 630789) (lf 126457259802696) (lf 630789) (lf 630789)) (lf 100617327796375) (lf 66526963769429) (lf 3482023)) (node (lf 963857191810515078) (lf 17114325179) (lf 123710025195735) (lf 3490139)) (node (lf 15100813471) (lf 114912455614661) (lf 131407143297191) (lf 12214255621)) (node (lf 12684992683) (lf 14027448525) (lf 16040960177) (lf 14630469649))) (node (node (node (lf 1302663) (lf 128657222615126) (lf 1302663) (lf 1302663)) (lf 12416639145) (lf 136904298930389) (lf 3162391)) (node (lf 120407194837147) (lf 855787295642878112) (lf 8265145767599913156766) (lf 3359083)) (node (lf 11342749859) (lf 120410282221763) (lf 1621361843396739112) (lf 15704563818)) (node (lf 16040468655) (lf 14430150867) (lf 1859763) (lf 12482723864)))) (node (node (node (node (lf 1335429) (lf 136350717116456) (lf 1335429) (lf 1335429)) (lf 1499315) (lf 9003002018649834406084) (lf 25502392380)) (node (node (lf 10403094675) (lf 138554169589866) (lf 10403094675) (lf 10403094675)) (lf 855786745484361882) (lf 139103053766869) (lf 3391803)) (node (lf 14832378013) (lf 97926090784102505085681668) (lf 1013431976446263456) (lf 3539321)) (node (lf 89462576903014139050622984) (lf 15906513101) (lf 16980484301) (lf 14362001415))) (node (node (node (lf 1351813) (lf 117660227125306) (lf 1351813) (lf 1351813)) (lf 1098981675520901268) (lf 1777753) (lf 17114579134)) (node (lf 30238247673875) (lf 16980091053) (lf 53332690034775) (lf 3342673)) (node (lf 10671579287) (lf 118211393167559) (lf 893027) (lf 57349)) (node (lf 129204361732267) (lf 16040730831) (lf 16040911023) (lf 11274616849))) (node (node (node (lf 1417361) (lf 139651399532616) (lf 1417361) (lf 1417361)) (lf 828762948696850582) (lf 66526426865689) (lf 3195149)) (node (lf 31338296188951) (lf 17114325167) (lf 123710025162959) (lf 3375457)) (node (lf 2886000675) (lf 936859236700815496) (lf 130857387475110) (lf 13422362629)) (node (lf 12684992677) (lf 15101206733) (lf 130857723101360) (lf 15435874321))) (node (node (node (lf 1695903) (lf 123159932829786) (lf 1695903) (lf 1695903)) (lf 2039993) (lf 1117012018962530504) (lf 3244315)) (node (lf 120409073901723) (lf 104465954111648) (lf 1843297) (lf 3285391)) (node (lf 1368103) (lf 129207314768067) (lf 13355938164705535475754) (lf 16912523388)) (node (lf 12819226791) (lf 14698602707) (lf 16712114389) (lf 14630469656)))) (node (node (node (node (lf 1597575) (lf 109963377180726) (lf 1597575) (lf 1597575)) (lf 12550856883) (lf 1761367) (lf 139104597410012)) (node (node (lf 12013723795) (lf 139654889193596) (lf 12013723795) (lf 12013723795)) (lf 1423171021246398492) (lf 123709890928845) (lf 3547567)) (node (lf 1302559) (lf 117111747322053) (lf 876643) (lf 3391869)) (node (lf 6789194545579406164104) (lf 8707854109071898132676) (lf 69826438324327) (lf 15033171975))) (node (node (node (lf 1122439) (lf 128655343566906) (lf 1122439) (lf 1122439)) (lf 1499191) (lf 48934106603545) (lf 3187075)) (node (lf 47832446984211) (lf 69823216705583) (lf 53332690001951) (lf 3473749)) (node (lf 14966579351) (lf 127007486173379) (lf 565285) (lf 139269)) (node (lf 129205167055019) (lf 14966972615) (lf 131407411994831) (lf 12482723857))) (node (node (node (lf 1417373) (lf 126458065109076) (lf 1417373) (lf 1417373)) (lf 31339772715033) (lf 66526426767385) (lf 3326221)) (node (lf 84628054252200188107210760) (lf 140200551866551) (lf 140202833862815) (lf 3514795)) (node (lf 12013854883) (lf 1663051) (lf 843817) (lf 14362001413)) (node (lf 1433647) (lf 6107603027) (lf 811091) (lf 16643981329))) (node (node (node (lf 139273) (lf 138553095848026) (lf 139273) (lf 139273)) (lf 33539064487963) (lf 1558297154224275530) (lf 3457315)) (node (lf 981886983952629915) (lf 5033730115) (lf 12986944728738332016672) (lf 3391859)) (node (lf 100616656707747) (lf 5436448843) (lf 1071986469458690250) (lf 1187975)) (node (lf 11879702697) (lf 14698569875) (lf 2007253) (lf 16643981336)))) (node (node (node (node (lf 873787397950718084) (lf 123157516910646) (lf 873787397950718084) (lf 873787397950718084)) (lf 12550824083) (lf 12617969311018801217558) (lf 1139544861982818492)) (node (lf 46730922074131) (lf 12685107373) (lf 139103322218653) (lf 3342663)) (node (lf 4228112411) (lf 1630279) (lf 6913024067) (lf 3506557)) (node (lf 828759099802173576) (lf 7449747535) (lf 69826438291503) (lf 15704580202))) (node (node (node (lf 756683911430455428) (lf 116561655005256) (lf 756683911430455428) (lf 756683911430455428)) (lf 11437260579666835947542) (lf 66526426882121) (lf 3285391)) (node (lf 118208171532435) (lf 11732412989545260630046) (lf 69825364451407) (lf 3490135)) (node (lf 53328528777241) (lf 8486430125394151096454) (lf 7449927719) (lf 196613)) (node (lf 7315234859) (lf 1712209) (lf 140203773452495) (lf 14227767313))) (node (node (node (lf 9961593105864873607174) (lf 139652204838996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1405189058262794264) (lf 123709622509769) (lf 3260687)) (node (lf 50031738740763) (lf 140200551833759) (lf 140202699612367) (lf 3457381)) (node (lf 1351717) (lf 12175328513094859710530) (lf 991305) (lf 15033171973)) (node (lf 7449600047) (lf 5839151171) (lf 2007267) (lf 17046683665))) (node (node (node (lf 1319057) (lf 136354475212896) (lf 1319057) (lf 1319057)) (lf 11584834534455804051498) (lf 999920078253801626) (lf 3309867)) (node (lf 4093911069) (lf 15235326147) (lf 123710025179345) (lf 3539315)) (node (lf 127005875314855) (lf 7315529805) (lf 1071985919098699946) (lf 12214255623)) (node (lf 1450157) (lf 12544182333624451366932) (lf 16712106200) (lf 102265856147496))))) (node (node (node (node (node (lf 548869) (lf 123156577386536) (lf 548869) (lf 548869)) (lf 3691405331) (lf 121510599237781) (lf 2072701)) (node (node (lf 1812127763) (lf 138553901154406) (lf 1812127763) (lf 1812127763)) (lf 855787295844221082) (lf 139103322218715) (lf 3522871)) (node (lf 14832345243) (lf 5704818755) (lf 8302034753247350751392) (lf 3449251)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 16980484331) (lf 13422878792))) (node (node (node (lf 565253) (lf 139650191573046) (lf 565253) (lf 565253)) (lf 12684927125) (lf 972895731106496662) (lf 1720444884026638398)) (node (lf 14295474325) (lf 2072765) (lf 9298154428528259072156) (lf 3178833)) (node (lf 10805829783) (lf 98531217821735768159698950) (lf 15772442819) (lf 3441023)) (node (lf 58827831861283) (lf 14027448523) (lf 16040943791) (lf 17046683655))) (node (node (node (lf 630813) (lf 128656283091016) (lf 630813) (lf 630813)) (lf 105015642742935) (lf 53332287332377) (lf 3514795)) (node (lf 963870386419851398) (lf 12819292335) (lf 123710025195727) (lf 3162463)) (node (lf 15100813469) (lf 114912455614601) (lf 130857387704518) (lf 12214902838)) (node (lf 15906218155) (lf 14027448521) (lf 16040730801) (lf 14630920282))) (node (node (node (lf 1433735) (lf 136353804124246) (lf 1433735) (lf 1433735)) (lf 16711622839) (lf 136903762026697) (lf 3277079)) (node (lf 120409073885339) (lf 104466222612656) (lf 9371954918371161129118) (lf 3391851)) (node (lf 11611185315) (lf 129207314784459) (lf 1925227) (lf 16643981317)) (node (lf 11745452199) (lf 14698586323) (lf 1728691) (lf 13422362648)))) (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (lf 1532083) (lf 9003002018649834406036) (lf 208915598770236)) (node (node (lf 12013707411) (lf 139653681234026) (lf 12013707411) (lf 12013707411)) (lf 1548349) (lf 121510733455517) (lf 3277117)) (node (lf 12684861589) (lf 112713432342723) (lf 1013430876934635680) (lf 3187075)) (node (lf 97318121824421) (lf 14832738501) (lf 16980484269) (lf 14362402902))) (node (node (node (lf 1613957) (lf 119859250413626) (lf 1613957) (lf 1613957)) (lf 1098979476094877844) (lf 53332287348821) (lf 140203706269886)) (node (lf 30238650343447) (lf 16980091037) (lf 53332690034767) (lf 3375445)) (node (lf 12819095707) (lf 127007486189767) (lf 7315677253) (lf 1105925)) (node (lf 129204227498147) (lf 13893198023) (lf 17114718415) (lf 11275477032))) (node (node (node (lf 1679505) (lf 117661971955796) (lf 1679505) (lf 1679505)) (lf 855785096552431766) (lf 66526963769417) (lf 3244301)) (node (lf 48932092846103) (lf 17114325151) (lf 140202833862871) (lf 3408225)) (node (lf 87650737709102135901454371) (lf 972888033719779464) (lf 1071983720075411622) (lf 13422862408)) (node (lf 15906218149) (lf 15101206729) (lf 130857723101360) (lf 15436226662))) (node (node (node (lf 1695919) (lf 126458467762266) (lf 1695919) (lf 1695919)) (lf 16711622825) (lf 1117015867454570696) (lf 3277083)) (node (lf 120409073868947) (lf 103366442483872) (lf 53332689952801) (lf 3309935)) (node (lf 30239321546787) (lf 981897982156300482) (lf 13355938164155175485482) (lf 17046683653)) (node (lf 16040452263) (lf 14430134467) (lf 2040053) (lf 15033171992)))) (node (node (node (node (lf 1335443) (lf 116560447045686) (lf 1335443) (lf 1335443)) (lf 12282388643) (lf 47834326425623) (lf 139104597409980)) (node (lf 12013756563) (lf 1548475) (lf 139103322218709) (lf 3178821)) (node (lf 2214846487) (lf 918844288368394372) (lf 811075) (lf 3416479)) (node (lf 828759099802173604) (lf 1695823) (lf 69826438324303) (lf 15435874311))) (node (node (node (lf 1237127) (lf 136351925076026) (lf 1237127) (lf 1237127)) (lf 34638307680279) (lf 53332287348809) (lf 3195139)) (node (lf 84022336846697872777953286) (lf 69823216705567) (lf 69825498701903) (lf 3359063)) (node (lf 14966841503) (lf 127008023044291) (lf 1603340847549022244) (lf 1187845)) (node (lf 129205167022243) (lf 16040714439) (lf 131407411994799) (lf 12483436602))) (node (node (node (lf 1679517) (lf 128657088397396) (lf 1679517) (lf 1679517)) (lf 66524279136297) (lf 123709622509781) (lf 3162383)) (node (lf 84628054252200188107194376) (lf 140200551866543) (lf 122610245099727) (lf 3375461)) (node (lf 12013887651) (lf 58829979623499) (lf 8121016393) (lf 14362386518)) (node (lf 7449485359) (lf 5704933443) (lf 811059) (lf 16644186232))) (node (node (node (lf 270353) (lf 139652607492186) (lf 270353) (lf 270353)) (lf 34638576115755) (lf 1558297154224275482) (lf 3522851)) (node (lf 1946378261) (lf 5033746499) (lf 1585320401054597152) (lf 3424627)) (node (lf 127004935774371) (lf 5167996997) (lf 1071986469458690218) (lf 196615)) (node (lf 1450159) (lf 1744981) (lf 2039929) (lf 16912449560)))) (node (node (node (node (lf 1089541) (lf 126456051843126) (lf 1089541) (lf 1089541)) (lf 12685041829) (lf 12617996333166656798742) (lf 2089087)) (node (lf 46731190542357) (lf 12685107357) (lf 139103053717709) (lf 3457353)) (node (lf 4228112407) (lf 56630687899719) (lf 7181459491) (lf 3539325)) (node (lf 828759099802157192) (lf 5302214727) (lf 13503516619794991923246) (lf 16643981319))) (node (node (node (lf 900799099506311300) (lf 117661166649416) (lf 900799099506311300) (lf 900799099506311300)) (lf 11437233557518980268054) (lf 48934106505241) (lf 3350935)) (node (lf 118209782145171) (lf 12819325111) (lf 69825364418639) (lf 3359067)) (node (lf 10625473221738958618640) (lf 8486466157489704943750) (lf 13208364209366475784230) (lf 1089560)) (node (lf 7315365933) (lf 12396576851988690042896) (lf 140203773452463) (lf 14228267092))) (node (node (node (lf 1302673) (lf 119861129461846) (lf 1302673) (lf 1302673)) (lf 1515703) (lf 136904298930391) (lf 3293455)) (node (lf 50031738707987) (lf 9371806279240076607646) (lf 140202699612319) (lf 3359079)) (node (lf 2751766563) (lf 113813212455107) (lf 991273) (lf 15435874309)) (node (lf 11879702699) (lf 5839151123) (lf 2007251) (lf 17046839422))) (node (node (node (lf 1450129) (lf 138553498501216) (lf 1450129) (lf 1450129)) (lf 105016045559979) (lf 990912328639266970) (lf 3359031)) (node (lf 4093878293) (lf 13624729795) (lf 123710025179297) (lf 3252619)) (node (lf 100617059360931) (lf 7315497029) (lf 1941613) (lf 12214919222)) (node (lf 1450153) (lf 1531270608053633044) (lf 16712106168) (lf 109962437656616))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126455112319016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959840803) (lf 119311307415701) (lf 25502392428)) (node (node (lf 3422740499) (lf 139653412798566) (lf 3422740499) (lf 3422740499)) (lf 855787295844155546) (lf 123709890977949) (lf 3211577)) (node (lf 10805813397) (lf 5704851525) (lf 1013431976714764448) (lf 3473785)) (node (lf 8486322024707295297670) (lf 14027432133) (lf 15906726093) (lf 14227767303))) (node (node (node (lf 1122437) (lf 109963645616186) (lf 1122437) (lf 1122437)) (lf 846777896962130068) (lf 999917878962077846) (lf 17114710238)) (node (lf 954848892909928580) (lf 16980091053) (lf 9298167940976408625308) (lf 3244369)) (node (lf 12819112095) (lf 118210990497987) (lf 15772442787) (lf 3473791)) (node (lf 10994736874783114616866) (lf 14027448519) (lf 17114718439) (lf 196625))) (node (node (node (lf 9887797121271134814212) (lf 136352864600136) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 855785096552530086) (lf 66526426865737) (lf 3383707)) (node (lf 18143619768341) (lf 12819292319) (lf 140202833862875) (lf 3318163)) (node (lf 1008894837821505680) (lf 119311039013061) (lf 130857387704486) (lf 12482723845)) (node (lf 11879686309) (lf 15101206735) (lf 15973843152) (lf 15033171985))) (node (node (node (lf 1695879) (lf 138552827412566) (lf 1695879) (lf 1695879)) (lf 136901614297257) (lf 136904298930377) (lf 3490073)) (node (lf 102815008776339) (lf 104466222612640) (lf 9371954918370892693662) (lf 3441003)) (node (lf 11611218085) (lf 120410416439491) (lf 61030076801099) (lf 16644087928)) (node (lf 12819226795) (lf 14295916739) (lf 134155586912434) (lf 14227767320)))) (node (node (node (node (lf 1204359) (lf 139649252048936) (lf 1204359) (lf 1204359)) (lf 1466531) (lf 9002984002601856041108) (lf 139104664527069)) (node (node (lf 14161191059) (lf 138555109113976) (lf 14161191059) (lf 14161191059)) (lf 68723570860077) (lf 139103053766861) (lf 3277119)) (node (lf 14832345237) (lf 117111478853827) (lf 1859683) (lf 3219847)) (node (lf 92919941079177) (lf 15906480325) (lf 1135037413930401964) (lf 14630469639))) (node (node (node (lf 188423) (lf 123157785346106) (lf 188423) (lf 188423)) (lf 1098981675118133396) (lf 48934106603593) (lf 140203706269886)) (node (lf 47830836387863) (lf 1564735) (lf 69825498701915) (lf 3391829)) (node (lf 14966579355) (lf 127008023060679) (lf 892997) (lf 1089543)) (node (lf 129205167038635) (lf 14966972619) (lf 17114718383) (lf 12214255633))) (node (node (node (lf 1417349) (lf 119860995244116) (lf 1417349) (lf 1417349)) (lf 855784546461073558) (lf 53332287234073) (lf 3260685)) (node (lf 31338296188949) (lf 105015911309487) (lf 123710025162911) (lf 3440993)) (node (lf 11476967587) (lf 972891882211819656) (lf 991335) (lf 14227767301)) (node (lf 15906349229) (lf 8265082710607389065360) (lf 15973613744) (lf 15704342545))) (node (node (node (lf 927837191354318982) (lf 128657491050586) (lf 927837191354318982) (lf 927837191354318982)) (lf 1531963) (lf 1117015867454554312) (lf 3178785)) (node (lf 837756402579759250) (lf 1597507) (lf 1585320401457315920) (lf 3482023)) (node (lf 56628540153895) (lf 1053955576194228418) (lf 131407546245323) (lf 17046741118)) (node (lf 16040583343) (lf 14430134419) (lf 16980549845) (lf 15435874328)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 12282388627) (lf 12617996333166656897094) (lf 139104597278908)) (node (lf 7748434236364146507923) (lf 12685107357) (lf 123709890928797) (lf 3162439)) (node (lf 4228128799) (lf 954875284410613892) (lf 811043) (lf 3441021)) (node (lf 792726454291169416) (lf 5436465223) (lf 69826438324271) (lf 15436144742))) (node (node (node (lf 1368199) (lf 138550948364346) (lf 1368199) (lf 1368199)) (lf 34638307581975) (lf 66526963769431) (lf 3219847)) (node (lf 84023517546408279781031942) (lf 69823216672815) (lf 69825498701855) (lf 3408215)) (node (lf 1318945) (lf 127008023109831) (lf 1892455) (lf 1089553)) (node (lf 837765199746654370) (lf 16040845519) (lf 140203773485263) (lf 13422362641))) (node (node (node (lf 1679533) (lf 136353669906516) (lf 1679533) (lf 1679533)) (lf 66524279136281) (lf 119311441764553) (lf 3211535)) (node (lf 1269787) (lf 140200551866527) (lf 140202699612375) (lf 3391845)) (node (lf 15235113123) (lf 58829979607107) (lf 8121016361) (lf 14630469637)) (node (lf 7449468971) (lf 5704933395) (lf 679987) (lf 16912449553))) (node (node (node (lf 663569) (lf 126458870415456) (lf 663569) (lf 663569)) (lf 34638576115739) (lf 999920078253867210) (lf 3195173)) (node (lf 4093878299) (lf 13356277955) (lf 123710025212121) (lf 3473779)) (node (lf 100617059377319) (lf 7315497035) (lf 1071986469458493610) (lf 11274616839)) (node (lf 11879686313) (lf 1531272257522516036) (lf 8120901689) (lf 17046683672)))) (node (node (node (node (lf 73733) (lf 128655075131446) (lf 73733) (lf 73733)) (lf 12013838485) (lf 122609976533143) (lf 210015244632158)) (node (lf 10182728842672787832836) (lf 16980091067) (lf 139103053717661) (lf 3162443)) (node (lf 6375596055) (lf 56630687883331) (lf 15772475619) (lf 3359103)) (node (lf 1400875) (lf 7449731147) (lf 16040943847) (lf 16644104312))) (node (node (node (lf 237585) (lf 119860189937736) (lf 237585) (lf 237585)) (lf 11437260579666835849238) (lf 66526426882073) (lf 3416479)) (node (lf 118209782210711) (lf 12819325103) (lf 69825364418591) (lf 3391835)) (node (lf 10625756950164884652048) (lf 1646665) (lf 131407143526599) (lf 11274616837)) (node (lf 11879686315) (lf 12396644407632502292496) (lf 9372022478413690945710) (lf 14362001425))) (node (node (node (lf 1433745) (lf 123159664394326) (lf 1433745) (lf 1433745)) (lf 12416639145) (lf 136903762043081) (lf 3326223)) (node (lf 10404224882845128286226) (lf 12819341497) (lf 140202699579599) (lf 3424615)) (node (lf 3020234789) (lf 120410416455883) (lf 598057) (lf 15436128358)) (node (lf 11879702695) (lf 6107586627) (lf 2007219) (lf 11274616856))) (node (node (node (lf 1712273) (lf 139653010145376) (lf 1712273) (lf 1712273)) (lf 103916399648923) (lf 999919527894007962) (lf 3408183)) (node (lf 10805813403) (lf 15235342531) (lf 123709890961569) (lf 3375481)) (node (lf 127005338427555) (lf 14027432139) (lf 8389501035) (lf 12482723847)) (node (lf 1466419) (lf 1531272257522401300) (lf 136905573990584) (lf 116559507521576))))) (node (node (node (node (node (lf 1204357) (lf 128654135607336) (lf 1204357) (lf 1204357)) (lf 3959840787) (lf 134705007206597) (lf 208915598770236)) (node (node (lf 10134659219) (lf 136355146301546) (lf 10134659219) (lf 10134659219)) (lf 846779546229620890) (lf 121510733455565) (lf 3309881)) (node (lf 12684894365) (lf 5704884293) (lf 1013431976714698912) (lf 3506553)) (node (lf 1384489) (lf 14832771277) (lf 15906726061) (lf 14228185172))) (node (node (node (lf 1220741) (lf 116560715481146) (lf 1220741) (lf 1220741)) (lf 1098981675520901284) (lf 999917328870719638) (lf 17114710206)) (node (lf 1237015) (lf 16980091037) (lf 1826911) (lf 3260753)) (node (lf 14966595743) (lf 127007083520195) (lf 1053968771877191842) (lf 3506559)) (node (lf 102816082665643) (lf 14966989007) (lf 16040911055) (lf 1187864))) (node (node (node (lf 1286289) (lf 138551887888456) (lf 1286289) (lf 1286289)) (lf 855785096552530070) (lf 48933972287513) (lf 3178765)) (node (lf 31337759301653) (lf 17114325175) (lf 123710025195679) (lf 3342687)) (node (lf 1335331) (lf 972891882211819716) (lf 127008761233574) (lf 12483338298)) (node (lf 15906250925) (lf 14027432137) (lf 15973843120) (lf 15033573472))) (node (node (node (lf 1433759) (lf 139652339056726) (lf 1433759) (lf 1433759)) (lf 1515689) (lf 1117015867454570708) (lf 3195163)) (node (lf 120407194820755) (lf 104466222547104) (lf 9371950412022486253726) (lf 3457387)) (node (lf 774711505958748292) (lf 129207314800843) (lf 13355938164705535475786) (lf 16912449541)) (node (lf 16040452267) (lf 14295916691) (lf 16980582645) (lf 14362001432)))) (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 1466515) (lf 9003002017000365523092) (lf 139104127525053)) (node (node (lf 10403111059) (lf 139654620758136) (lf 10403111059) (lf 10403111059)) (lf 68723570860061) (lf 139103053766813) (lf 3350935)) (node (lf 14832607389) (lf 117111747289283) (lf 843875) (lf 3375485)) (node (lf 101716168335497) (lf 15906611405) (lf 1957999) (lf 14630838362))) (node (node (node (lf 581639) (lf 126456320278586) (lf 581639) (lf 581639)) (lf 1098981675520786580) (lf 66526426882133) (lf 3162371)) (node (lf 47832447000599) (lf 69823216705591) (lf 69825498701911) (lf 3424597)) (node (lf 12819095703) (lf 118211393151171) (lf 892965) (lf 1106053)) (node (lf 102816082649251) (lf 16040714443) (lf 140203773485287) (lf 12215001142))) (node (node (node (lf 1679493) (lf 123159530176596) (lf 1679493) (lf 1679493)) (lf 1515577) (lf 66526963769369) (lf 3293453)) (node (lf 84628054252196339615170568) (lf 105015911309471) (lf 140202833862863) (lf 3490145)) (node (lf 11476983971) (lf 972891882211803272) (lf 843849) (lf 14228168788)) (node (lf 8707709976289488486564) (lf 5839167571) (lf 15839396016) (lf 15704662122))) (node (node (node (lf 1187857) (lf 136354072559706) (lf 1187857) (lf 1187857)) (lf 34638710399027) (lf 1794139) (lf 3277089)) (node (lf 981871590655615122) (lf 4765294659) (lf 1585320401457315872) (lf 3359091)) (node (lf 56628540137507) (lf 1679437) (lf 130307900137643) (lf 1187847)) (node (lf 1450033) (lf 14698569923) (lf 2072821) (lf 15704342552)))) (node (node (node (node (lf 1597603) (lf 119858981978166) (lf 1597603) (lf 1597603)) (lf 12550824099) (lf 12617996333166656897046) (lf 139104060407996)) (node (lf 1220629) (lf 16980091067) (lf 139103322218701) (lf 3227975)) (node (lf 6375612447) (lf 954875284611965060) (lf 7181492323) (lf 3473789)) (node (lf 828755251310133384) (lf 6376005711) (lf 69826438291535) (lf 15704342535))) (node (node (node (lf 1630343) (lf 139650460008506) (lf 1630343) (lf 1630343)) (lf 11437260579666835947558) (lf 53332287348761) (lf 3227907)) (node (lf 100615985488019) (lf 69823216672799) (lf 69825364451415) (lf 3424599)) (node (lf 53328528793625) (lf 7896134315035445444742) (lf 7449927751) (lf 1187973)) (node (lf 1053937981860438178) (lf 8781650092566125297862) (lf 140203773485231) (lf 13422960712))) (node (node (node (lf 918828892453732484) (lf 138552693194836) (lf 918828892453732484) (lf 918828892453732484)) (lf 66524279021593) (lf 136903762043093) (lf 3244303)) (node (lf 50031738724379) (lf 140200551833775) (lf 122610245099679) (lf 3424613)) (node (lf 8338730055520019054755) (lf 12175256455500821782594) (lf 6912811049) (lf 14630821978)) (node (lf 7449468967) (lf 6107619411) (lf 203416228479026) (lf 16912621692))) (node (node (node (lf 1187977) (lf 128657893703776) (lf 1187977) (lf 1187977)) (lf 34638576050203) (lf 999920078253867162) (lf 3457321)) (node (lf 2214830101) (lf 13624713411) (lf 123710025212113) (lf 3506547)) (node (lf 127005338443943) (lf 5436448837) (lf 1062978719843958954) (lf 11275395112)) (node (lf 11879686313) (lf 1531272257522515988) (lf 206716306915384) (lf 100066832859176)))) (node (node (node (node (lf 172037) (lf 136351656640566) (lf 172037) (lf 172037)) (lf 12685090981) (lf 999917878962176198) (lf 210015244632126)) (node (lf 10537312403) (lf 1548461) (lf 8265136760400524181660) (lf 3195211)) (node (lf 6375858207) (lf 56630687948871) (lf 15504007363) (lf 3383707)) (node (lf 58827831877675) (lf 7449731143) (lf 17114718443) (lf 16912449543))) (node (node (node (lf 237573) (lf 123158724870216) (lf 237573) (lf 237573)) (lf 11437260579116744491030) (lf 53332287332425) (lf 3449251)) (node (lf 819742003734659206) (lf 12819325087) (lf 105784551419033653416149022) (lf 3440987)) (node (lf 10805829789) (lf 99135164195684672269221896) (lf 131407143526567) (lf 11275378728)) (node (lf 11611234469) (lf 114912858317001) (lf 16040960209) (lf 14362484822))) (node (node (node (lf 1695889) (lf 126458199326806) (lf 1695889) (lf 1695889)) (lf 16711622839) (lf 123709622493385) (lf 3277077)) (node (lf 87421711769747) (lf 12819341473) (lf 140202699579551) (lf 3178857)) (node (lf 10773096719422698307588) (lf 129206509478091) (lf 8120770601) (lf 15704342533)) (node (lf 12819243183) (lf 6107586579) (lf 1859795) (lf 12214255640))) (node (node (node (lf 1812111379) (lf 128658296356966) (lf 1812111379) (lf 1812111379)) (lf 105015911276699) (lf 123709890978005) (lf 3424567)) (node (lf 10537361557) (lf 8338874188302428700867) (lf 123709890896033) (lf 3408249)) (node (lf 127005875298467) (lf 13758980293) (lf 8389501005) (lf 12483354682)) (node (lf 3959873587) (lf 119311307530389) (lf 136905573990584) (lf 117659019165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2154431842b10f1 0x1104217885c9127 0x212c21a884e912b 0x151a449c893112a) (w 0x225e196889582f2 0x1c5244cc1730a8d 0x195402c489b8c7e 0x18cc3868654913b)) (q (w 0x107a44fc00500b2 0xabc30f48a1865a 0x22562f088949147 0x229610582930505) (w 0x229e1b384d908e9 0x19ea454c58b00ad 0x22b637e88ab8e3e 0x114317870b0c8d))) (q (q (w 0x18bc00248af800a 0x11431a86489163 0x62459c6550c93 0x15a45ac2170432) (w 0x191435548b7891a 0x22ee28e85e49173 0x8e245cc8b90d65 0x3ac23b48bd815e)) (q (w 0x23061f385e4917f 0x189a461c5ab0c49 0x148400c48c585a6 0x23260f6806c918f) (w 0x159a370c71f0dc1 0x15e2465c5110afa 0x169c03648cd8b3a 0x23460d98578919f)))) (q (q (q (w 0x1a4a464c3b31191 0x12349c69d0e16 0x18d631a86330a26 0x17e236dc71f0db5) (w 0xa8c17548d388b6 0x235e2d285cc91ab 0x23661f084550845 0x235246dc3d107f1)) (q (w 0x1bec34b48dd84b6 0x237e19685468d2f 0x1c8a470c2690bf5 0x2362471c6b70e06) (w 0x98c2fe48e5865a 0x85410980188bfb 0x23a626a842691cf 0x1bf4475c71f0e39))) (q (q (w 0x23be38986ac91db 0xfe436c86ed0d61 0x82412e824891e3 0x23d647685f691e7) (w 0x17da47bc2a500ad 0x23e6356863d0dfe 0x17ea47dc54d0eb5 0x7ec0cc48fd84d6)) (q (w 0x24062cc805891ff 0x150403682cb0c55 0x1ccc3958427066a 0x137426f806c9207) (w 0x240e399872b1206 0x2402482c1fb05d5 0x1c74310861f0742 0x1ca42fb86fd0c8a))))) (q (q (q (q (w 0x7ec17449018e62 0x24262aa873c920f 0x91a485c17911e5 0x1082486c20904b6) (w 0x12b4310490f894e 0x244e16088a49223 0x17e248ac5eb11c1 0x7c46d491788ae)) (q (w 0x17ac2fe48db8046 0x24662f485f88bfb 0x24543b1491b8e9a 0x247e3898710923b) (w 0x126c30849218dfe 0x24962d286269247 0xfe2187c30f0811 0x249e011801f079e))) (q (q (w 0x97c494c5eb0bf5 0x6260c4873c9257 0x24b620a839f0c39 0x187a497c20b0505) (w 0x17e2498c6210742 0x17ac2fc49338bce 0x18fe31f8700926b 0x24de46c832d11f5)) (q (w 0x1d2249cc3110811 0x114449bc74d126e 0xcb4212493b8892 0x24fe3688664927b) (w 0x17da4a0c7130da9 0x250e33286430e0e 0x1cf419685510eb5 0x18042ed826b0846)))) (q (q (q (w 0x17a446946018bf2 0x113422387590e9a 0x180621486010e92 0x1b21ccc3990c39) (w 0x23ac364475983d2 0x2516161890c91a7 0xab412382611211 0x251e0bc88fa9213)) (q (w 0x23ce12b873d11e6 0x1d224a4c32d0a85 0xecc2e6494b867e 0x10c448d8762929b) (w 0x188248dc429087a 0xb44141494f895e 0x5e42a242d18422 0x254e44d86ae92a3))) (q (q (w 0x22a24aac2c71219 0x29c30049578b12 0x165c30e46018ea2 0x1d44053893a8b2f) (w 0x1852300c6010ec6 0x163c2e6493b8546 0x191438e89598c3a 0x180648d860092b7)) (q (w 0xff248dc2f50671 0x253a4aec023003e 0x18ec32e495f855a 0x1976363863b80b2) (w 0x109c22a83191295 0x1d543a683e90842 0x129c27584ad07fa 0x13ae011801f003a)))))) (q (q (q (q (q (w 0x1b1e13381fb05c1 0x252e1058293044d 0xb940f782670311 0xabc3a2829305ce) (w 0x8400e82ad046a 0x236c19f893683df 0x240419184bf077a 0x194c34a86c30d4e)) (q (w 0x19b433786310c72 0x18841d084eb027a 0x19dc34d81ef0c3e 0x18f4320871d0d5a) (w 0x1bf437f87050c8a 0x8c00187290bee 0x4d4020803f0e62 0x29c055894301a6))) (q (q (w 0x1d8c12a86010ea2 0xe00e801f122a 0x240a020c2671209 0x7ec17481990592) (w 0x157c01d873d04ce 0x6c3ad88e50e92 0xf8409a87330e56 0x25743a6854d0ea2)) (q (w 0x17dc37f863d0d5a 0x241a055c94301a6 0x2ac3b541ef84ce 0x95400f801d0006) (w 0x29c30089150ec6 0x82448489008007 0x8d61cb83988157 0x4f4330870b0cd9)))) (q (q (q (w 0x34c08e84eb016a 0x1ab434d86650c42 0x18f432086430e3a 0x1bfc38287070c8a) (w 0x439485f70dfa 0xfc398801f003a 0xb1c3b582ad0c02 0x1d040538751121a)) (q (w 0x648a87630006 0x412b89470e79 0x29c104825b0492 0x24543b180030e82) (w 0x74c0bc81888003 0x194c05580590eb6 0x12ec09e866d0c62 0x188430f894f02d2))) (q (q (w 0x243412d82ad0492 0x8400e87290412 0x191438e803f0e62 0x1c1432086770dfa) (w 0x190c33280d30bee 0x7c00e85f70e0e 0xc4aa876a8007 0x1d8c0568601014e)) (q (w 0x40578741122a 0x1964374868c8007 0xa01fc0590572 0x4057874111e6) (w 0x605389150ec6 0x1ada001c71f0d65 0x238c20a40ab8e06 0x2d62ce85c4815b))))) (q (q (q (q (w 0x1c3a069c59f0c49 0x626302813d91d6 0x253a0e9c8ef0dfd 0x16942a242b9855e) (w 0xcfe10588ba8647 0x10921ccc5a70a85 0x66a1dec4c90652 0x10bc49344eb83ea)) (q (w 0x18e60fd82e28c03 0x190e084838f1151 0x1402330c5a9119d 0xcac2a146658992) (w 0x1a3615182288cef 0x173234ac2c70c51 0x173234dc5ab0786 0x22da1d1c3af0746))) (q (q (w 0x15443fd46a7891e 0x157440246c38a9e 0x1a9a361c6c31082 0x1c163088613054a) (w 0x15c394c2a70c29 0x1c142c585890d4e 0x1c162ae87b68d4f 0x1f4395c58d0b9d)) (q (w 0x1422398c0490096 0x1f43df87c708b6 0x16a42e6473d80f2 0x1d261c583148e83) (w 0x150c2a385a90305 0x1b23b5c0170666 0x109c2d485a7017a 0xfac199876b0a86)))) (q (q (q (w 0x15c24c858c9153 0xcd41cc48b7871e 0x18a416588c88733 0x98412248bb8c4a) (w 0x16a40be8544919f 0xa9e15388f682fb 0x98446dc1790331 0x24604880be91e7)) (q (w 0x23de127828b05d5 0x1854309849d12ad 0x162449149018bda 0x240e2f68901054e) (w 0xc52482c3e308ed 0x22ba483c2f706fe 0x35c06d835506a6 0x67c0d1847308e2))) (q (q (w 0x196c36286ea9213 0x12d4491c0590b36 0xe8630f86210742 0xba2493c3490f6d) (w 0x1ec3984937858e 0x24de49b87ae8e63 0x10524a1c57d0c09 0xa2c17349478636)) (q (w 0x22c24b1c2ad12c3 0xc041a446318c62 0x1eda4b2c3191163 0x25a622c89678ab2) (w 0x6644b5c1790f5d 0x1ec03c82e692db 0x25c62bd85ce92df 0x17324b9c07d00f6))))))) (q (q (q (q (q (q (w 0x163c4bac07d00f6 0x25e62f7873092ef 0x25ee03e807b0b9d 0x235a4bec6470089) (w 0x1f2a46bc07d00f6 0xdd41ab497f8a9a 0x1622b5c56b0ad2 0xcb41a448b39166)) (q (w 0x18ca4c0c07d00ee 0x163c2a146338e1a 0x99c0cd49838c3a 0x26160ac807b00ee) (w 0x115c3db83050f75 0x9ac0cd498788ba 0x7f60fe85d69313 0x22ba4c5c1ff0bad))) (q (q (w 0x1ccc03780990136 0x15f4303498d8ede 0x1ecc14e87d7131f 0x25c116828b1316) (w 0x25e421483f903fa 0x1f2a4c8c7cf0a22 0xf3c4c8499391ae 0x118c22e87bb0f7e)) (q (w 0x97c3d7855d0f6e 0xfe404b822a9323 0x7f628883cf03fa 0x7f43dd84630e09) (w 0x7f64bc84290f9e 0x7f43df845d0e09 0x1ab40ac85311322 0x26143d587110de2)))) (q (q (q (w 0x7f42ad87d283fb 0x17da0fec9850f56 0x156c3d5819b049e 0x1bfc0ac807b00ee) (w 0x14c621481fd0c7a 0x8e2382c89b0dad 0x25e42fd489b83fe 0x1f4c13485310fa6)) (q (w 0x23c429945318a62 0x1edc3dd83cf060a 0x23c6214846508c2 0x17ea4c2c4af0c39) (w 0xff24c8c9790442 0x14cc36c86410d62 0x156c0cd87aa8c83 0x88c110807b00ee))) (q (q (w 0x11f2358c9910fa6 0xdb423a46d986da 0x1394193840307fe 0x1edc4c0834908ce) (w 0x15342ac83010f96 0x17c02d804b0a66 0x1f3c288807d00ee 0xffe2f989730a62)) (q (w 0x95c3d788f30f55 0x15342fb87cb04aa 0xffc36a863d0dfe 0xffe214807b00ee) (w 0x1efa36ac403093d 0xd22478c45b11e2 0x1acc4c0c4150632 0x12dc1fb86ab0c8a))))) (q (q (q (q (w 0xc543db84590f7e 0x2941e880150ab2 0x12c02387370f76 0x1f4c214807d00ee) (w 0x23c63ed809711e2 0x100c22984e70a0d 0x17c02d846f11e2 0x1852478c07d00f2)) (q (w 0x23c647887c30906 0xffc3e989870c81 0x2241b6847d09ca 0x1eec0528015011a) (w 0x11c39b86150806 0x10a402f805b0096 0x1ac44b988f1012e 0x25e43e785110a62))) (q (q (w 0x12c02386d487ff 0x1b564b387d28c83 0x1f403b855d124d 0x26460bf8546924f) (w 0x18524cac17f0a95 0x1ac447883ff0c82 0x14c44b989790a22 0x163c30e43ff8f9e)) (q (w 0x179446b85268c83 0x4c00a808d041e 0x1cdc30a8403014a 0x1ac41ff8979008e) (w 0x100e2a6899287ff 0x1dc127825512d9 0x4dc278452780f6 0x1ac61e783f6826f)))) (q (q (q (w 0x12c02483ff0e55 0xffe3d3807d00f6 0x1574395c8fd0f55 0x1f403d895891e3) (w 0x1dc13288da92db 0xf3c1fa499380f6 0x26662c785c8932f 0x105a4cdc30507e9)) (q (w 0xd344b3499d815e 0x268600186fc933f 0xd3a4d1c34f0f6d 0x1eda4d2c07d00ee) (w 0xfd418089a5060a 0x105c35986450d56 0x29c3df83cf085e 0x1f4c2fe80c2934b))) (q (q (w 0x129c02d8771134a 0x95449b45fd8f76 0x24de03d8079049e 0x26744d2c9550f5d) (w 0x17dc37e86450d66 0x16c27287a7126e 0x17f41e784a700be 0x1efc49a87d3085e)) (q (w 0x18243eb45fd8f76 0x96c175828b0546 0x1acc388899d0f5e 0x1bf437f86450c7a) (w 0x10bc1e7807b00f2 0x1eac293897e934f 0x10bc2fb89a984ae 0x129c3d389a70f7e)))))) (q (q (q (q (q (w 0x1eec3df89350fa6 0x147c46349a789ea 0xfd2463c7710e6e 0x1caa4b2c41512ca) (w 0xc541a4472b8aa2 0x1dc402587370676 0xcee03e807700be 0xc1420a88b907e9)) (q (w 0x1bc245cc3cf0636 0x1a024d5c6b50e26 0x119a340c6b90da2 0x17f64d385fd11c2) (w 0x17f44d6c60d12f5 0x129426284a28bfb 0x17f602580470bfa 0x16c2fe89a709c9))) (q (q (w 0x130425145fd80be 0x17f40258047094a 0x1ec03c88dc934f 0x17dc22487a691bb) (w 0x26c612788d4935f 0x26ba4d9c07b00f2 0xa8c17349af8dfa 0x1c7431082ad136b)) (q (w 0x1ec03c89af0c8a 0x269c3ed89b3094e 0x23e41fb49af8f76 0x1b7638186dc91f3) (w 0x1c8c33fc7030cfd 0x26bc49987d29367 0xd3227ac9a709ea 0x1f403b832d08ba)))) (q (q (q (w 0x26be12a87a69267 0x1ab44cd49b78bee 0x26dc4b549b98c7a 0x156c3e587ab0332) (w 0x11042fb824f0a9a 0x14ca4b5c07b00ee 0x25cc2fc81fd130e 0x1f4c2f385110ac6)) (q (w 0x18f436986fd12d6 0x25b438e87210c8a 0x1f4a0fec7cf0fb6 0x160c4bd463d8a9a) (w 0x129c27a87c703fa 0x7f64d385fd0f76 0x7f426584d5093d 0x7f602580470bfa))) (q (q (w 0x12840fe85ed122d 0x11c02584cb09aa 0x13d420187d289eb 0x17f6108828089eb) (w 0x16c244849309c5 0x1b2a322c1fd00be 0x245e2778609123e 0x1f403b85591345)) (q (w 0x25ce09e861c92d7 0x15ec2c789878c0a 0x18224d1c5cf0b9a 0xa2c31089a7827a) (w 0x1e417482eb055a 0x156c3d549bb80f6 0x1f403d89a2937b 0x1f5c3ed84a71347))))) (q (q (q (q (w 0x13d627a86458c8a 0x16c244849309c1 0x7f627a81fd00be 0x1ec2e6859f0e61) (w 0x19140fe84f580fa 0x1eac47987ca83fb 0xb1c13182e88c8b 0x2672398c07b00f2)) (q (w 0x3ac36c49bf87ae 0xcb44bf49c1802a 0x27161f088a09387 0x1eaa367c6d10d9d) (w 0x13ba293c2570a4e 0x1e44da49c791a6 0x26d64a782ad00f6 0x1f403b86b71301))) (q (q (w 0x1c0c39189b49303 0x1efc23583d71302 0x1f1c25685f30852 0x1042af87aa9303) (w 0x11543db80790546 0x1f6a200c4011302 0x100620089818806 0x18942d2854f0f95)) (q (w 0x1eaa4dac4630f6e 0x1eca4e4c9930aba 0x67413b82ad050a 0x11cc2b4862301aa) (w 0x1b4435e86e30e4e 0x267435a86b90e26 0x183c28889c90f5e 0x16742e787cf0af6)))) (q (q (q (w 0x1f403d89750b1e 0x9de25483d70852 0x1c9c4ba86410fb5 0xc6c20a86b90da2) (w 0x1f6c13b84290f96 0x1efc1eb84a9136a 0x1f4c23184570f6e 0x1f1c0fe87a70802)) (q (w 0x11c025849f0942 0x146c2eb42778f86 0x1a74138800506b2 0xb4438587b30c5e) (w 0x267402287af0c8e 0xe6c17980d50106 0xdd414580f50376 0x182423884730f4e))) (q (q (w 0x1bc39987d70c0a 0x1bc435e87110ede 0x105c20a86ff0e26 0x10a437e871f0d66) (w 0x11a2168c7c307ae 0x104403e80770692 0x1acc20a83190be6 0xc0421486fd0e3e)) (q (w 0xb4424987bb07ea 0x17dc37f87130d5a 0x9dc3e183d70852 0xb4449b87a685a3) (w 0x93c4dd87d685a3 0x95446e87ae8737 0xb443ed839b0f4e 0x9d42b285d68737)))))))) (q (q (q (q (q (q (q (w 0x3cc1b980dd06b2 0x1f5a200c6b107ea 0x10043dd84931346 0x195438686670d3e) (w 0x46c179808300b2 0x105420b81d9073e 0x11c4239861d0c42 0x1af437887230d66)) (q (w 0x1c4c381871f0d5a 0x17dc37f87010dfa 0x1bc16887db0736 0x1f0c1eb84290ede) (w 0x195c02c42d184ee 0xb4425b898085e7 0x9a446a42d18f86 0x8e21cdc07b00f2))) (q (q (w 0x1cac3e5439f8d02 0x179c31285a50803 0x1f6c25b896c8acb 0x1aac38f871d0aca) (w 0x128c3db830507ea 0x1f4c23084650f76 0x11c02583d705a2 0x9dc21487c303fa)) (q (w 0x1cf422c86d485a3 0x9dc27482d10f7e 0xf8420f427783fa 0x74e0e983f485a3) (w 0x1512251c58f0c3d 0x16743e7456582e6 0x1ec2bd857d0b92 0x10f43d3460f80fa)))) (q (q (q (w 0x12c28484a08c5f 0x1f413b8079008e 0x16f44ba464183fa 0x173c02e805f0b06) (w 0x17e2323c07d00f6 0x195613b86410bda 0x195e32a897f0fa5 0x1adc20a8319133d)) (q (w 0x1f6c30e87230e06 0x1dc4ba88d70b1e 0xf5c32b827700fa 0x1f1c21a87c30952) (w 0x19543e986410926 0x19062d286248927 0xccc196831312d5 0x195c24987bf05a2))) (q (q (w 0x9dc0fe87370096 0x127a249c6550fa6 0x12c13b84930a12 0x7f403e8079008e) (w 0x244047828284ef 0x124e02d8771017e 0x195639b877111cd 0x16c023809301d9)) (q (w 0x1ecc14b84928127 0x124e15687af055e 0x10a422589c50f6d 0x5404786d88caf) (w 0x9044bc85e48ccf 0x231c4ba85470b3a 0x2ec13b83e912fe 0x18342e746818f7e))))) (q (q (q (q (w 0x231c19986550bca 0x9dc1f4807d00f6 0x100c05d86810c8e 0x16742e546818f7e) (w 0x1ec30689790d3b 0x14f44ba460d80fa 0x1ab430685e48d5b 0x109c4bf83330caa)) (q (w 0x1efc1f481fd0d02 0x54c0da460d84ee 0xdb42c1859d0ae6 0x179445a809308fa) (w 0x12c19986ad135a 0x12439b877100be 0x9dc1f481fd00ba 0x1a0a356c97f0d03))) (q (q (w 0x100c32346838d22 0x158c4e088c68c8f 0x7fc1d0854b0f66 0x8e42c781d702d2) (w 0x1c8c33d861f047a 0x1c0437e87030e3e 0x1bc02f804b0bee 0x191c4d885350ede)) (q (w 0x1ab421380a70926 0x1ec03c860d0f5e 0x100c3ed83e903fa 0x12243dd84410f7e) (w 0xe8613b84830f8e 0x17da201c0a10451 0x25c430244938cae 0x183637f87130e22)))) (q (q (q (w 0x129428484290bee 0x1ec03c80470096 0x191e3eb81fd00fa 0x191c23f84930f8d) (w 0x1c0c380827703fa 0x1f5c30786050e2a 0x191e4d787ae8927 0x124e323849312fd)) (q (w 0x1edc2a9855f0c89 0x1e403b850908b2 0x154e0fe807d00f6 0x1edc323c4551389) (w 0x1f2c47987ab0abe 0x124c2a984a50a9a 0x1dc023804b0742 0xe863df81fd00f6))) (q (q (w 0x1f4a249c5510f55 0x12922a9c3a1126a 0x11c025845708b6 0x154c1d087d30f7e) (w 0x157e340833888af 0x11743b8805f05f6 0x115c1d087d30aa6 0x9f44b746578f7e)) (q (w 0x195c23e809304fe 0x1efc1f481fd0bca 0x1f4c22b85e704ee 0xbf42af40938742) (w 0x115c3b8805f0126 0xe843e9855308ba 0x147433340938f7e 0x9f602f804b118e)))))) (q (q (q (q (q (w 0x117413fc54f0f6d 0x9f43e585538aa6 0xe843e98093084e 0x7f413b87bf07d2) (w 0xe842a987d284fb 0x151c3e545538f7e 0x179404882410aa6 0x179c049842704fa)) (q (w 0xfa41d087d308ae 0x7f402d87710f7e 0x25e4470409384ee 0x9f638186d68483) (w 0x1aba1d0c5af0c49 0x16742e644578e06 0x906120807d00f6 0x9fa2a9c59d0a85))) (q (q (w 0x1f403c850908ca 0x12c2f385e9094a 0x9043e581fd008e 0x11c1208400808f) (w 0x90606286b0808f 0x2cc32c86e90cc5 0x11c31e40b380b2 0x1abc35b896484ff)) (q (w 0x12bc30e87230e06 0x19044ba87db0b1e 0x9fc3e585590f6e 0x1f1c44987bb079e) (w 0x1f403b84830912 0x24c208827703fa 0x26da13fc0470fa6 0x23cc38187af0e02)))) (q (q (q (w 0x1eac30786050e2a 0x100603d80770ab6 0x24c21a87d70fa6 0x9fc02387d30f96) (w 0x1eec21784008abf 0x9dc2af87c708fe 0x1f5c02387d30126 0x1052200c7cb04fe)) (q (w 0x255a2afc5d71356 0xdb232bc0270216 0x1c2c329466385ee 0x262c4d5899c8ca7) (w 0x143c288887e8ccf 0x1a0609784268cf7 0x266a356c79d00d9 0x1732357c43f07a2))) (q (q (w 0x2312359c1f10b5a 0xd43ac46b78b5a 0x1b8e37885d68daf 0x8ac113810b0149) (w 0x1bc621589968217 0x125e24b849900ad 0x126e24e849b00ad 0x13ba24ec5211321)) (q (w 0x1c54366860901f2 0x1c060bc824481f3 0x1732385c54d10a1 0xf5c426471d8796) (w 0x212c21e87e48e7b 0x48407e81448eb3 0x1dc638588548243 0x181a426c325083d))))) (q (q (q (q (w 0x150a45ac7130e22 0x17ac4a548c5864e 0x163c18c8542918f 0x5440a7828091ab) (w 0x235e14b861282a3 0x1732319c6330009 0x10521c4c5c70712 0x239e25b88dd87ae)) (q (w 0x193e02286c50c9d 0xadc49ac4b50c41 0x7640eb823692cb 0x25b6265862892d7) (w 0x1624b7c1c3036d 0x17bc30946538ca6 0x16142c3805692e3 0x184c32186149317))) (q (q (w 0x264609682828c87 0x215245ac8b50dfd 0x1c444a1499b8a9a 0x1c462fb86ff0e26) (w 0x21524cfc8f51309 0xad430f49a38ab2 0x18e613386389357 0x18e245ac8b50bed)) (q (w 0x1bb437349ad8526 0x26be2f588fc8dcf 0x26c61da83a70b99 0x266a4dac57b0c09) (w 0x1dc2494c8511252 0x268a3b8c92904d6 0x20e42a185d911fa 0x19842e683c3074a)))) (q (q (q (w 0xafc036877103f6 0x26b43c387bb057a 0x1dc610887008cc3 0x24a60b08165036d) (w 0x198a483c02b120d 0x1e4090466386fe 0x59e01481668243 0xc4a18bc02b062d)) (q (w 0xac18a43138056 0x61601a8184862b 0x30a0c1c0350305 0xcc06040c38066) (w 0x2fe01980be8183 0x512464c0371191 0xc401d414580f2 0xe601880388077))) (q (q (w 0xf32052c0270149 0xdc19c43cd80fa 0xcde01b83368673 0x1d22048c0330121) (w 0xdc48d402b8056 0x231e13488c68e93 0xeea04ec01f0139 0x8c18443bb80ea)) (q (w 0xc8601783208613 0x4ea0afc02102bd 0x1474466413b80e6 0x5f6290817c919b) (w 0x22ea48dc5ef1275 0x1e432148bb806e 0x1dae008876a8c87 0x1caa454c0111151))))))) (q (q (q (q (q (q (w 0x149446845e78bce 0x1631b80048e57 0x11231bc64d0089 0x1944022464b8c96) (w 0x193632c8058808b 0x52a02cc65b00b1 0x19c40a546518ce6 0x196637a85d68297)) (q (w 0x175a32dc6ef0bad 0x1bdc2eb46718de6 0x175e37c85d68ce7 0x1ae20a5c6ed0295) (w 0x1b4436046b98da2 0x194634886508d83 0x196a348c71f0d75 0x1c4c344465b8e3e))) (q (q (w 0x1aee38986bc8d13 0x19c235ec7130dc5 0x1c3433a46718e06 0x1a7e386869e8ceb) (w 0x18da002c6fb0009 0x1ba432646378dd2 0x16636280588c9b 0x62022c68f0089)) (q (w 0x19400c40338066 0xc6018801880cb 0x6201ac0350031 0x18400c4037806e) (w 0x18e031801880c3 0x62347c78f0031 0x1ddc00c46c58efe 0x1b8e3ca80188da3)))) (q (q (q (w 0x62374c7830031 0x1e7400c46ed8f32 0x1bce3d080188ddf 0x6237ac77b0031) (w 0x1e2c00c46f78f0e 0x36006806c8033 0x1b2007c00f00d9 0x1cbc03640118022)) (q (w 0xee012803a80db 0xc201cc0250071 0x1cdc0364031804a 0x1a3e3ab868e80db) (w 0x1b42362c7470d89 0x1d7437146d18e7e 0x1ba63a586e88dc7 0x1bba376c7610dd9))) (q (q (w 0x1da437946ef8eca 0x1bd63a186f48de7 0x6237bc74f0ded 0x10b445c40198ea6) (w 0x1bee28f876a8df3 0x15e2381c51f1151 0x59a386c5710386 0x72611582290392)) (q (w 0x152a209c4130475 0x1fc2389c037006a 0x1c7e43c8863086e 0x1cbe21a844f0fcd) (w 0x91a0dec1bd0ae5 0x83c46047378176 0x217421e87ea8e97 0x2bc40b472f8e5e))))) (q (q (q (q (w 0x147c2a147538fd2 0x1c7e397871e8eaf 0x21e43f8844d1089 0x20fc22787e2889b) (w 0x112c22887ea8ebb 0x1792225c44d0eba 0x1792226c3e50a46 0x18823aec525041a)) (q (w 0x15f44454761855e 0x30e09880c28ed3 0x1dae01b80330845 0x1dde2bc870d0369) (w 0x15c23bdc06b075a 0x262c2b9477f9316 0x156c40647838366 0x1e2e2be881c8f0f))) (q (q (w 0x94e12a82530fb9 0x94c3fb82570fbd 0x1e3e057841a84a7 0x17c405182a10451) (w 0xd161a285c88f2b 0x15d23ccc54d10bd 0x7fc11b41a98352 0x219c25488728f3b)) (q (w 0x12bc42d47a190fa 0x12dc42e488b895a 0x1e863d0888b10d2 0x1fe2445c3d7082d) (w 0x19b409d48a98ab6 0x22e63c3888e8cdb 0x1ffa460c55b1001 0x154444048d18ab6)))) (q (q (q (w 0x268e18383f49337 0x26b63b086bd0e41 0x26de218842b0fd5 0x15a24ddc4430fcd) (w 0x270634886e11212 0x20124e2c55b10dd 0x3c34748058ab6 0x1a3e3e18011001a)) (q (w 0x13c23e1c55b1065 0x184203ac07500e6 0xac445949c98b06 0xe941e649cb8566) (w 0xece1d98336939b 0x13b24e7c2af0471 0x138a4e8c7070d9e 0x23944a483b50262))) (q (q (w 0x1e4c45949d38c8e 0xf7c00249d58f92 0xf4c1ea863093af 0x276e35183ba93b3) (w 0x22324eec55b0ff9 0x166a4efc80b0ab6 0x3401a459b8dd6 0x49c17346eb8022)) (q (w 0x278e1e7867093c3 0x15ca4f2c3cf082d 0x17da0d5c5250356 0x8d427649e78882) (w 0x27ae288888693d3 0x27b60bf83350dd5 0x219a3fdc5590ff5 0x29c48749ef879e)))))) (q (q (q (q (q (w 0x19f439082390c42 0x27c60a781b4921f 0xf4e1e983d50c65 0x18d24f9c4af13c9) (w 0x12cc4f446358a2a 0x12ec056859693d3 0x24b625d892c815b 0x1e6a4fac11509dd)) (q (w 0x20c20b49f78ab6 0x156c3e8408387b6 0x7400080ce93f3 0x16444404001803e) (w 0x33e0fc85ce803b 0x1b424fdc00f0ddd 0x3dc33649fd801e 0xde445940f78ca6))) (q (q (w 0x181427689e9051a 0x188415882b30c12 0x273e0ff89ce8cdb 0x27fe15982b11139) (w 0xa3430381b904f1 0x1c1c36780748373 0x19343374a018bee 0x6042a2413b8276)) (q (w 0x280e09680948cdf 0x1d5a502c55b1015 0x35c2394a078666 0x282615788bc81af) (w 0x1b22505c3ab06d9 0xf3c20a4a0d8d22 0xf8422a8408941f 0x284e1e883f49423)))) (q (q (q (w 0xbde17b837f0625 0x2ac22b824113c9 0x285614786088483 0x692450c4591141) (w 0x11435441498292 0xbc0168418834b 0x28662ed841e942f 0x286e03c807d0a11)) (q (w 0x142a50ec3e10815 0x286c03c807d03fa 0x286e31a865a83fb 0x227225fc65d097d) (w 0x1a44238465d9436 0x10bc4f24a1b8e1e 0x287e0fc85ca93cb 0x142a510c3d108e5))) (q (q (w 0x10ec4314a238792 0xf143324a2588a2 0x289e2ce85448ccb 0xca514c4b90b2d) (w 0x2842515c00f0022 0x17843bb4a118622 0x28b609480be8eef 0x154a45dc8bb083d)) (q (w 0x177446b45538a3a 0xc261b9830891af 0x24bc14381e512dd 0xa0c0e0828892df) (w 0x28c60818286945f 0x175a519c3cb0a15 0x1442c645d78d06 0x114c50e468380a6))))) (q (q (q (q (w 0x28d61d6847a943b 0x238251bc65b0e1d 0xc0c45748e18bba 0xb043144a39860e) (w 0x28f62d5806c9477 0x22ea51fc1fb0335 0x18c245dc5e30996 0x28f2289c5130a2a)) (q (w 0x28fc39f4a3d8b5a 0x290e224873a9483 0x94014855b1481 0x2400388e10dde) (w 0xa451f4a418016 0xb1c4924a3f804a 0x1af429583f4948b 0x16744a4452b91de))) (q (q (w 0x1d3e521874e948f 0x1812521c55b0da1 0x1bba295c91f0a56 0x1c4708a498ab6) (w 0x1cfa470c00b0012 0x238652088e104ce 0x187a520c1b10ae5 0x92a525c2b512d6)) (q (w 0x1ac2526c1750586 0xf441fb4a4f81f6 0x24d6159893494a3 0x8aa529c2930501) (w 0xa8c116426984d2 0x295647080270052 0x1cea52bc65b0df9 0xb2c314473b84aa)))) (q (q (q (w 0x9c014826894b3 0x18a2134c5eb11c2 0x7ec0ca4a5b89a2 0x1b8c0c285550e7e) (w 0x19c01280290b4a 0x1c51e82690dde 0xa42012c00b0012 0x8ea0cac6370d16)) (q (w 0x12c44fa42919156 0x1a2e01286248963 0x189a39fc5ef14a9 0x24844f349f5804a) (w 0xd5e178835693cf 0x134027858d0b89 0xe9c00485d90ef6 0x8ac16e822c809b))) (q (q (w 0xb24165806d009a 0x1a2c39f89f50582 0x23840138029004a 0x1362f8874e804b) (w 0x8ac027c2671485 0x240038029009a 0x13647080270016 0x1b613c898f0291)) (q (w 0x25f40a4c57f0c09 0x194c33c806d051e 0x8dc4b5811d00b2 0x187c3b089310472) (w 0x1a2447588ab0372 0x17dc37f86fd123e 0x1cd4396801b009a 0x1db439d82af03fe))))))))) (q (q (q (q (q (q (q (q (w 0x1d9200dc743004a 0x6e3a3801b04d2 0x24005873f0de5 0x10bc2fb4025800e) (w 0x6e00d8024809b 0x11cc15680d50505 0x103a012c4ad0c42 0x268420c406d87c6)) (q (w 0x47431041b98bee 0x194a08ec2b70472 0x13c11242698b26 0x2400380290526) (w 0x6c47080270016 0x13c4638764809f 0x152200dc0290036 0x10c44ce404f82ee))) (q (q (w 0xade18183f484f3 0xb7627983970775 0xe5e10183d50d79 0x189a1eaca430ddd) (w 0x45c3104679858e 0xf3c20c4115822a 0xa42f5822a822f 0x105a013c8e1004e)) (q (w 0x91a014c3d70952 0x12dc3104689855a 0x1a2605386888d17 0x105a377c3c50b89) (w 0x164430f46f3896e 0x1bce1eb86f28e5b 0x2400380271491 0x2400386d10016)))) (q (q (q (w 0xf52013ca3f0016 0x24003826304c2 0x1e013801b0016 0x302004c5bf0a0d) (w 0x16cc520400b8252 0x984125401b8a3a 0x98415d8770804f 0x5740ad88ae8497)) (q (w 0x98e1e5834882bb 0x5121eac4af09d9 0x6fc0da46d18212 0x1cee25b861c8e6b) (w 0x1cfe08781030509 0x1a9a02bc00700ad 0x1c15346a7800e 0x1d0e0038902854f))) (q (q (w 0x22da3a3c00712ad 0x1c480474f800e 0x42e003810a8ecb 0x125a3b6c0071315) (w 0x1c24d4497800e 0x190e00386428937 0xda389c0070e25 0x1c3b54037800e)) (q (w 0xd600380348ed7 0xca032c00700c9 0x1c0304033800e 0x1dc6003877e80c3) (w 0x1e0a031c00700c5 0x1c375477f800e 0x1e0e00389ec8dd7 0x42a003c0071455))))) (q (q (q (q (w 0x2412046c22b011a 0x12457c3e3146a 0x89245bc3970402 0x150a112c22f0bba) (w 0x1c4c105877705f6 0x8be107851d041a 0x3c00680110de9 0xb2431346f58f5e)) (q (w 0x5dc2a247778b76 0xf2c22f8500918f 0x37410286bc91c3 0x227433580050c6a) (w 0x3cc0ec864d05e6 0x18841ce811900fe 0x46635d84711442 0x15a31ac3dd13ad))) (q (q (w 0x15a326c38f021e 0x29214dc2990536 0x1754209466b802a 0x17ee13285fa8827) (w 0x1e9a480c1fb0b8d 0x140c3e349038a4e 0x1f403c84a7095e 0x9340bc89bc92af)) (q (w 0x1e9c3c787af0caa 0x106c0538621055a 0x17dc37e88eb0006 0xd3c18c82f51206) (w 0x1f2c03e8077069a 0x259c2a6840112ae 0x5440c1434f8c5e 0x1af433e88bc82a3)))) (q (q (q (w 0x116e22d81fc8803 0x17e2317c2f90625 0xbe418a45f98bb2 0xcec17e834885f3) (w 0x249c4d787aa85fb 0xbf219dc9750a7a 0x1f2c2a787b708ba 0x1dc02582f90676)) (q (w 0x1f2a17ec5f900fa 0x1edc317854f0676 0x17e402582fd08c6 0x6960d283ba85fb) (w 0x124025851d0b19 0x1f4c28e897e8093 0x99c0cc433b85fa 0x1eac02485c90a7e))) (q (q (w 0x1dc2a6855b0f96 0xbf43e9807d00f6 0xbf431e40498c06 0x102419d83fe8bf3) (w 0x1f5c13f85df081e 0x1872024c5d90092 0x1f403d84af1332 0x23ac299857b1302)) (q (w 0x17dc37f86fd1282 0x14c42a687cb0a4e 0x1f1c3df87a70676 0x1434214845f08aa) (w 0x18bc18082fd0fa6 0x260219dc04b0092 0xcec17e87d3069e 0x1efc4e1834c869f)))))) (q (q (q (q (q (w 0x1f4c03e8077069e 0x12c024862f05fa 0x21c08540498676 0x14f42e6433b8456) (w 0x1dc2ac87b70692 0xbf43e9807d00f6 0x1f2c025804905f2 0x25443d540498bf2)) (q (w 0x9de24182768097 0x1444299895b0da5 0x1f403d87cf0a62 0xbe618287db0af6) (w 0x24ec4bd858312f1 0xda423a427784ee 0x1e44b4850285fb 0x24e04987bf00fa))) (q (q (w 0xfd430e83030231 0x1bfc37e88ef11d6 0x1a3c1e885f711f2 0x129c26584c10fb6) (w 0x16c399805f0126 0x1efc3b7806f00ba 0x16e3d389a90892 0x1efc02d845b0fa5)) (q (w 0x17630787ca80b7 0x24b202fc3f1117d 0x1c02049c00311d6 0x1ec306434f84c2) (w 0xab425143ff80fa 0x17dc12782e90e3a 0x1e9c218807b00f2 0x16c20884690fa6)))) (q (q (q (w 0x1f5c1ff83f303fa 0x18221ffc04704ee 0x18fc48f85f711ee 0x1f4c1ff87230e42) (w 0x10c403d8079008e 0x9dc3eb805b0f4e 0x31c45883f887ff 0x1dc3e984690bee)) (q (w 0x10c420883f300fa 0xbe222dc3cf0f4e 0x251c3e585cf0aa6 0xc6422d84650f6e) (w 0x2ac31f8417082a 0x10c403d872308ae 0x129c0fe83cf0f4e 0x1f403c83ff0a0e))) (q (q (w 0x129c4ac805b0c36 0x1ec03c83ff0a0e 0x29c4aa42f980fa 0x10c44ce84170f5e) (w 0x1f6c02d83cf0f4e 0xffe37e800305f2 0x116e05380af1349 0x6ec4c682010a55)) (q (w 0xfdc304860506f6 0xc22d841905de 0x1e9c21883f50dfa 0x1ebc02d83cf11de) (w 0x247c1ff84a70d2a 0x1f5c17c87db0dfe 0x10c44dc427784ee 0x1cc43d743ff879e))))) (q (q (q (q (w 0x129c1ff86b5133a 0x11c23285070f6e 0x1e9c218807d00f2 0x1f6c0fe805b079e) (w 0x24dc2fb404785f2 0x10c413b80470fa6 0xbe43ed87a700b6 0xd442bd8570808f)) (q (w 0x1f608d841680b7 0x117c36a411b8c42 0x11c3dd81fd08c2 0x7f621589f2808f) (w 0x15743e589930f55 0x17fc22e87b70a9e 0x191212fc5eb04be 0x97c3e9855b0a9a))) (q (q (w 0x12a12fc07b00ee 0x1efa025c0490ab6 0x269c30f425f84be 0xba417582ad0516) (w 0x124a13bc07b00f2 0x9ae4bb827704d6 0x9ae13585e70fad 0x5642ae89890f55)) (q (w 0xc141fa85d10a66 0x1f1c03d8077087e 0x90407b4077808e 0x13bc4f484b103b2) (w 0x10ac4a789850d62 0x1edc49987bf095e 0x115c47586cf00ee 0x1c54387871904fa)))) (q (q (q (w 0xe6c3eb860f0c0a 0x1dbc037826b0f96 0x2462037c0470f8e 0x1bc3dd807788c6) (w 0x1edc2f488f080f7 0x1be03787bb00f6 0x1f2a03dc27f1235 0x15642a687b71292)) (q (w 0xae407bc58f0f7e 0x1f4c3d980491146 0x9ae02387c700de 0x1f4c2a6804b0f95) (w 0x261412f404b80de 0x9ac3d7804b0b1e 0x3da025c0470f8e 0x124156861f129e))) (q (q (w 0x1bc3e980470f8e 0x11c36389bc808f 0x1f4c03c804b0526 0x174302404780de) (w 0x11c390891f0a9a 0x1ec3eb806f0fa6 0x11c27a87da808f 0xb04313404780f6)) (q (w 0x912025c59f0093 0xfa4474405d82e2 0x1e60d9857280df 0x1ee2f7829d0c31) (w 0xa207bc14d02cd 0x104c4ce425f886a 0x8e6156823884d7 0x181213bc4b30b2d))))))) (q (q (q (q (q (q (w 0x12b4276427f93ce 0xe6e157879c85f3 0xffe12d82c70489 0x243222dc1ff0475) (w 0x185222ec621055a 0x3c3754461852e 0x119602386d688c7 0x34008800f0e25)) (q (w 0x23c0054483808e 0x124e33b84828017 0x3c00680110dc5 0x23c51644a3808e) (w 0x13d60a687348963 0xc22281c1e313e1 0x984526430985e2 0x14c62f8874a8a4f))) (q (q (w 0x1dea2cbc5a9118d 0x1d6c4ea45e7876a 0x4ee039813a8bf3 0x572120c4310481) (w 0x174c45b40218042 0x174e10a873682bb 0x1082231c04708c5 0x7ac23145ff817a)) (q (w 0x183e09788c88c1b 0xd2c1a683850629 0xd2e1948a18862b 0x18922dbc5b70c4d) (w 0x3400345b58b6a 0x23c0764007808e 0x186602884a4811f 0x11f423a810301d9)))) (q (q (q (w 0x28dc302462f8bb6 0x2862322c3cf0c7b 0xe041b64655865a 0x196c35583f48dab) (w 0x7641ce89228daf 0x1a44310861d08e2 0x7cc2e3439d91d6 0x1bae48f86048dc7)) (q (w 0x250a389c3b108c9 0x1c84311473192e6 0x1cd615787338d7a 0x13ba39bc19d0ad1) (w 0x5d4467474b8482 0x4c409982468edf 0x7fc11f477b8bba 0x7fc1cf47a7855e))) (q (q (w 0x16040d2439f855e 0xf5418380fb063e 0x1ac420a86050c12 0x2ac48f86cf132e) (w 0x1c8c390872708ae 0x12bc37c842b079e 0x2e605c8060834b 0x23a1eac3ab0a85)) (q (w 0x54060408f8252 0x177c0988a028253 0x7940da47ab8bc2 0x1ebe2b885750a4a) (w 0x3c00680110d89 0x79c0da46c5808e 0x251a3d9c5770ae2 0x125402b44338866))))) (q (q (q (q (w 0x60a3dbc0470922 0x17842a3875703d6 0x1efe09989908f77 0x23a05fc087017d) (w 0x183c2a247c78206 0x183e02382490a8e 0x1f2e023801113f9 0x1f3e0e681cb0449)) (q (w 0x103a14dc0470535 0x1ab23e9c38d071e 0x1ab602384d909b6 0x1f5e023801113f5) (w 0x11c245848700ad 0x3c01b85488fb7 0x11c231800d0022 0x22de19585489163))) (q (q (w 0x295c02648bd8b4e 0x6ec0ca48bf879e 0x15e023805691d3 0xea464c0471191) (w 0x11c01c403b808e 0x1a9e02386a68073 0x1d0a153c047054d 0x11c3a34743808e)) (q (w 0x1d3e023874e8e8f 0x1c0a3b2c0470ec9 0x11c32b4703808e 0x1db6023876c8caf) (w 0x126a24bc047092d 0x11c008449b808e 0x36023800c8023 0x1dc2007c047001d)))) (q (q (q (w 0x11c3bf4771808e 0x1e0e02387828eff 0x193245dc0471175 0x15344024047808e) (w 0x187c49889228c9b 0x133c164800e900b 0x23c631286270266 0x3c47bc2cb14b5)) (q (w 0x23c647885ad0b56 0xece2a283b30a8d 0x1db2481c161044d 0x1c342814919892a) (w 0xa8414f80569247 0x24b60bc8248924f 0x9a2499c2cb0c4d 0x5540da42698b2a))) (q (q (w 0x1a320aac5750ae2 0xe9419b468d8bde 0x15140c08492874b 0x2940288166926f) (w 0x147c019410b8216 0xe41a649418a42 0x254608680a4928f 0xbfa4abc2a10289)) (q (w 0xd6e1ad83b7070a 0x25660c08783084d 0x44006800f0031 0xcd400680368033) (w 0x8241a7495b8666 0x25a62d2862a92cf 0x1a4b5c3b90b99 0x256a4b9c5a70b52)))))) (q (q (q (q (q (w 0x1c1244975801e 0x1194104825b0586 0x183c1a74977858a 0x239405d894092f3) (w 0x25fe130897892f7 0xaec141498182f2 0xb1416189749313 0xb141264975866a)) (q (w 0x11143f1424d817a 0xccc01b498b8892 0x22de2dc88b6931b 0x189a4c7c3271129) (w 0x156c3fd49918b5a 0x264e0f481828ff7 0x8924d2c32d0a91 0x8344c649a982ca))) (q (q (w 0x178411549af841e 0x16bc31649b98bb2 0xd241be82fe937b 0x198c23d49c38616) (w 0x9aa457c3e3115e 0x25c2135c6b50cfa 0xbf2154c2a90b16 0x26ec42542fd87de)) (q (w 0x10dc427467d90ba 0x19f633e89b70fca 0x26de43184af10f1 0x217a4ddc5210bc9) (w 0x21ea4eac875095e 0x275e4488865095e 0x89a00ec01d110d 0xf3c41349e78be2)))) (q (q (q (w 0x96c11349ed9052 0x3fc07649f1924e 0x28c0b1805693e7 0x15ca4fac21313e2) (w 0x27ca4fdc1ed03ca 0xbd419b49f38112 0x2ec197803685eb 0xcbe21082d1000e)) (q (w 0x1ce24fec5910c45 0x249c11647398002 0x10e421788389407 0x28ae14d822c9433) (w 0x1a4095866308f9 0xb6e03582da945b 0x8a251ac25b0451 0x10bc3f34a3d924e))) (q (q (w 0x8244f84a3f8892 0x20a405787e093e3 0xb6e03482da9483 0x290e086810f0459) (w 0x1daa524c2df0a11 0x15a3b5c20d041e 0x82c5154a4d890a 0x28b60998a2c9457)) (q (w 0x3b252ac12105cd 0x15744044a57801a 0xabc4104a5b908a 0x110c42a4a5d906a) (w 0x1f8a221c8790fe2 0x27ca21cc7e70872 0x5ec0034a5f825a 0x5ee12382450066))))) (q (q (q (q (w 0x39c02b81ab00c1 0x50451941ab81c2 0x298e1d7866294c3 0xaa532c16513cd) (w 0x1534441402b880e 0x39e0738060880f 0x206a533c54d0945 0x8aa534c82f0ec2)) (q (w 0x21c019422b84ce 0x29b60ff881e94d7 0x198c53184d90c55 0x1d6651f875894df) (w 0x218c42a84310fe1 0x12bc41447598eb2 0xd40134a3f905a 0x27bc42c4a718066))) (q (q (w 0x26de4db888e93df 0x10e4512843d1075 0x289647789968873 0x152a539c1810489) (w 0x172a53ac3b1076a 0x220253bc3a7076a 0x20c253cc8450a9e 0x9841704a7b8afa)) (q (w 0x14444444a7d83f6 0x10b421887e29113 0xa040ed82e2885b 0x10c610485e483b7) (w 0x6da53fc94310fd 0x2a06497828703ca 0x102230cc0550c31 0x12045264a8388d6)))) (q (q (q (w 0x1f5e00687d6949b 0x11d4071836100ad 0x187a542c3ef08ee 0x13644614a878312) (w 0x262610889889513 0x1c92545c4bd0c45 0x164441847258dce 0x25dc1234a8d905e)) (q (w 0x1f942288838951f 0x11fc47048399316 0xf2c22c85009317 0x3de0df80f69523) (w 0xc944bb85d302f5 0x5ee12d82090652 0x1f2a549ca151395 0x113c3d24a95801a))) (q (q (w 0x22741dd8136952f 0x4de02286490d52 0x7dc0d68165039d 0xa3430341cf8532) (w 0x82c1134a998b02 0x2a6e2f8829902ca 0xb8a0e7c587039d 0x7ec1338a9d924e)) (q (w 0x2a4e54c8a92953f 0x172541c5f11505 0x174c538405d8426 0x29c613085d380ba) (w 0x64613381650321 0x6a2550c0130149 0x1b20d4c76d0b46 0x1d1c32b8101115e)))))))) (q (q (q (q (q (q (q (w 0x17b43b289c90c22 0x79414141018912 0x122609989e083cb 0x1daa32bc217050d) (w 0x41c1144765909a 0x6cc0ab4105820a 0x21ec22787f282af 0x113c224884e8ed7)) (q (w 0x135626a8624909b 0x1f2e006855b0f95 0x1b62427c1430a0d 0x1b236cca570022) (w 0x18aa036c90513e6 0xb822d6c5ad0592 0x99c51e48af83ea 0x1c361b3870c920b))) (q (q (w 0x218a4f0c3af06d9 0xb2c3eb49e393c6 0x94411d4a3d8592 0x1f1c23e4aa3815e) (w 0x164442c47c788ea 0x1ae4339459190a6 0x2a9e0ff8810954b 0x612554ca6b0391)) (q (w 0x22c052418583d2 0x7a60fe87fe8117 0x72c3e7808b044d 0xe3c1c385ce8117) (w 0x28de0ff8a368f9f 0x1b5e28783050dad 0x22604480ff0149 0x14c1c080ed08ed)))) (q (q (q (w 0x34008862f13c2 0x18a416580a58bb6 0xee41a340ed9512 0x153441940ff8632) (w 0x27862a688848c5f 0x2aae5448a3d0c51 0xd5a023c1cd008d 0x17cc21c435786e6)) (q (w 0x10e6292877e86e7 0x26520c0c1810f05 0x7d40c8477f8a42 0x6a602881a88323) (w 0x1eea3b2c5e30ec9 0x17c44fa4783802e 0x25be105896e8f77 0x2a02197c3e1065d))) (q (q (w 0xaf40ed49958416 0x2b618f80ac83b7 0x46209bc075026d 0x1d43364119803e) (w 0xaa424b893a80eb 0xf4408c431f8bde 0x125e37386588233 0xf661ec831d0abd)) (q (w 0x1ba22afc00f0ded 0x19b60068011001e 0x157e00680110abd 0x208a374c2c91321) (w 0x16da37bc7f5133a 0x28f44c845b78592 0x264249dc4d90d5a 0x24ec555499185ae))))) (q (q (q (q (w 0x27d62a888089277 0x24ea540c5ef0d4d 0x7fc4d64aab922a 0x247c4d18a92935b) (w 0x14dc20a4aad91de 0x18743108aad0d6a 0x1e6c3e88763034a 0x218c1e780ad10f2)) (q (w 0x1054540888c882b 0x26dc42a88931102 0x2454555888f1066 0x14de28789ac882b) (w 0x18a209cc13909dd 0x6da449c4db05aa 0x80c0024a81945e 0x2ab60ac85329557))) (q (q (w 0xc5a494c92901ed 0x1b5423b4317871a 0x1c1429946d588fa 0x2abe0f881988e0b) (w 0xa1a003c0bd000d 0x5d40cc41e583ca 0xcc213417583e2 0x1f344594199806e)) (q (w 0x18720f8c75f0f2e 0x1644428475f934e 0x1f3601d819a8b23 0x6bc0d38a8500c5) (w 0xf3c13c405f80be 0x22ce28b8568835f 0x150a1eac3af07a9 0x1e0a4d3c5470c1a)))) (q (q (q (w 0x79c2a24783864e 0x3c0cc41e783c6 0xdc2a341998022 0x1c9430f4035806a) (w 0x23242a240378ace 0x1dfa392c9a708ca 0x15ca1d7c3af0756 0x265a542c1ad0b0e)) (q (w 0xed42a1442d885a 0x7742a243b18762 0x2a0414441dd83c2 0x5f60be800e83c3) (w 0x19c030821903c1 0x2a062d288b083c3 0x27b440782790fc1 0x72213cc829104e))) (q (q (w 0xbec4d3410b8216 0x9944bc43d587aa 0x16cc463426582f2 0x231e26d8a588b67) (w 0x19b454085570945 0x1dc37488fd152a 0x1de46385e91512 0x247c055826b0f1d)) (q (w 0x44018426b8e2a 0x147c2f24557801a 0x19b628f83368bd3 0x28ac14c81bf050d) (w 0x14c04741bf8416 0x23e3e3836d0daa 0xdb6443857d1119 0x15223e3c7fb14b5)))))) (q (q (q (q (q (w 0x16ec0bb85450cda 0x136c26c88b10f8e 0x1b22ddc5a500ee 0x1484030406d814a) (w 0x16ec31240a58a3e 0xb2c24145bb8b4a 0x16ec2d284d48907 0x15342ac884089ab)) (q (w 0x1dc53c84d50b77 0xee44cc44d589aa 0x7dc0b2819a8cdb 0x1f1e2a7884483ef) (w 0x6aa1ecc51907b1 0x11dc1b180e10eda 0xbfa070c2fd08ea 0xddc27641ab864e))) (q (q (w 0xc24349835685fb 0xeac17d86d48613 0x19344cd880886ef 0x153454084a28757) (w 0x1dc37485198d5a 0x1fda349c4db09b2 0x1a4c2d646d58ab6 0x231e3498a3a9083)) (q (w 0x22da1bbc37708f9 0x4ac03648b782f2 0x16ac1f184770c52 0x121c52c86d880db) (w 0x18942d5806d0916 0x1a4c1f18841118e 0x1f6c0fc8a5480db 0xb04537847508fa)))) (q (q (q (w 0x135418883e30536 0x17140fc858c8db3 0x298c33183c30d36 0x295c51686288cc7) (w 0x122c3ed81f90d36 0x1b64331847508fa 0xf8c03683110b5a 0x1b634984d50202)) (q (w 0x4064588a670fad 0x299a331c0d10f49 0x1a4e2db859f1162 0x1ab234dc1f90b8d) (w 0x136426d85b70d26 0x16b42dbc07700da 0x229c03b81008d27 0x16dc2cf80e10d26))) (q (q (w 0x1a6a03bc3e300da 0x1dc24587db0eda 0x262a036c06d0b3e 0x1b626a806d098a) (w 0x4ea03bc6670fe1 0x21d2070c113018a 0xe5407041018a9a 0x279450b84ed09de)) (q (w 0x1b3c07c86b1141e 0x1c1c31f88ef0006 0x3861e786ff0dfa 0x1462059c02d0165) (w 0x245437484d909b6 0xe56036870a8227 0x14aa26aca7f1105 0xcb423644d983fe))))) (q (q (q (q (w 0x44c2d644db8842 0xc1618288448a33 0xbc01681170f11 0x1a9c0768624822f) (w 0x3b628c81131476 0x16de2ec85210391 0x28ea349c1130c81 0x28dc26a469b8226)) (q (w 0x153433d881b105e 0x1a6c0768395079e 0x3b634987990d26 0x3b41cac1130d29) (w 0x167c31640ed9276 0x18b608980ed09ab 0x140c2a2469b8582 0x53e0a781828a8b))) (q (q (w 0x26f42d7851d0905 0x1a9e07685190226 0x1a9c31682cb14cd 0x16bc241462d8a32) (w 0x44c2da4483937a 0x15122dac0ed0c5a 0xd9c28e88cd0e1a 0x147428c84828a8b)) (q (w 0x44c03685b5082a 0x16bc2a280ed0d36 0x3b434d85b5082a 0x340cc40ed80da) (w 0x4ac1bb806e8333 0x18a4037c3e9025e 0x3b428c83e90332 0x5cc191412b8226)))) (q (q (q (w 0x66416584d48647 0x4ac1f481130a32 0x11043f540ed81da 0x3b2089c84d0fca) (w 0x1ae420c40ed9512 0x3b648a80ec8257 0x44006800f0dd9 0x224c3498a6686ef)) (q (w 0x206a20aca890a32 0x23dc2af44198a9a 0x6647b80188907 0x155412788ff1529) (w 0x7fc2ab8517117e 0x118c00784a30dea 0xe5424188f70d8a 0x1a4c28c806d01da))) (q (q (w 0x14640768019082a 0x6447b83768033 0x66200cc51901da 0x641f4896d00de) (w 0x2a2428c80ed098a 0x5040f789f48033 0x3b43498881147a 0x2a2400c85190fae)) (q (w 0x161c0de85c68033 0x1314069801880db 0x215200cc91501da 0x9542fb406f860a) (w 0x6660b4854881db 0x14220dec0191055 0x15a182c3a9076a 0xd221bbc9271352))))))) (q (q (q (q (q (q (w 0x2aba1a4c32b077e 0x22bc02b439582ee 0xf3c42d43a9924e 0x26844f2441587a2) (w 0x6460c880568907 0x1392251c38f093d 0x1722262c4e10032 0xf1c1a485a7071a)) (q (w 0x17742ec826489ab 0x138628d86bc84cb 0x139605784370051 0x23a228cca6500ad) (w 0x1814304837501ea 0x7760ee874081eb 0x216a1bac4150e79 0x15f4436451b8ea6))) (q (q (w 0x1da4448454590e2 0x1e74520823c8aab 0x155e3c58820847b 0x641ba84151095) (w 0x21c085437593de 0xcc43ab410b8392 0xcc610689ba8393 0x12a44118019102d)) (q (w 0x2042954415895e 0xdec31b865f013a 0x18141fa81bb01f6 0x247c47783d10c12) (w 0x1f0400c87d88103 0x6ee1338a9a813b 0x269a08cc1190c39 0x24f220ec41d0262)))) (q (q (q (w 0x120c026455f88b2 0x16e02d84708907 0x1c722d7c58f0a91 0x4ec27745b583f6) (w 0x118c47f45c793d2 0x4400782670062 0xbf41fa400d801a 0x1f5c00687ca801f)) (q (w 0x1a440124011922a 0x127c03d402591d6 0x265402880550386 0xc6105829d050e) (w 0x17da03dc38d0811 0x1cec40a41c3887a 0x10d427742fd9046 0x18740ec862088c7))) (q (q (w 0xb6445b801083b3 0xbbc1fc42d785ae 0x18f216cc63307a6 0xd5423842ef87a2) (w 0xfe61008203000a 0x2052316c5a51291 0x1d8231bc82903fe 0x10f44df465f91ea)) (q (w 0x1a6e02780108d27 0x1a9e26e84df065a 0x289a356c51d0ee1 0x248c46646b18a3a) (w 0xe8402583ad14ea 0x22721d0c51d0b4e 0x25fa35cc9ff1516 0x1b160bc85dd0bb2))))) (q (q (q (q (w 0x141c28283cb08d1 0x16a42d380108a0b 0x1bb60bc86b08db3 0x1bd614d82bf05cd) (w 0xf2c386c5591091 0x1cf62ce888f0b9a 0x1d062c283c90b89 0x1ab239ec1fb0e79)) (q (w 0x14c2c285c906fa 0x1754148437d8b3a 0x2bc0e181b90dfa 0x1fd438f886704aa) (w 0x1bb4411888f1292 0xc6435881690e7a 0x1c342ce851d0a86 0x9543fa41b9911e))) (q (q (w 0x167411742919046 0x58401a46ad920a 0x178c1f383e50456 0x1f4c356470d8be2) (w 0x14742f8870d0b66 0x150401d81968d5b 0xe0c11782ff0356 0x65e28e85b30bc6)) (q (w 0xc3402b803b09d5 0x15b42a144eb871a 0x66c01d83270356 0x13ac0cb805703ea) (w 0x28428e8267006a 0x87410685e30146 0x49454e41978d5a 0x18c00841f585d6)))) (q (q (q (w 0x7d41ea406380ca 0x15c0fb803b0356 0xd42f18267124e 0x1a0c107820d0bc2) (w 0x1963a1819703f6 0x6ac207821d0f99 0x7ec0328383071e 0xd42f185f104ce)) (q (w 0x196107820d0bc2 0x1a0c1bb821d09d5 0x65c3a18065071a 0x1784106820f006a) (w 0x249c28c403584ce 0x17a2032c2670f2a 0x65e01a85f107ca 0x65c030c06100c5))) (q (q (w 0x65e4bb896680c7 0x17c405083e7081d 0x5840fd819283eb 0x99c03183d582e6) (w 0x1941c6838f03ea 0x4cc3404035806a 0x7d626d842680c7 0xfbe1f883ef00c1)) (q (w 0x72c02b838f1235 0x83c3468227013e 0xd44a8891a87e3 0xddc084804089b7) (w 0x99c26d891b071e 0xa8c13383f10546 0xafc00843f18bde 0x13ae15f828089b7)))))) (q (q (q (q (q (w 0xa4c15f80e5125d 0x14664c683350022 0x1fc442a84471089 0x1d6419684479072) (w 0x176c2f1808c8a83 0xec61d889a6811b 0xe40c7818d1371 0x1b641d883150a92)) (q (w 0x15b61e889ac831f 0x4c400a8087031d 0x1d64223841f0846 0x110a043c4290a82) (w 0x25041d841138226 0x108c20f8131010e 0x21e3ac85410852 0xc542a381730071))) (q (q (w 0xfb41f580610bbe 0x1d642a08447010e 0x125420540878852 0x2112051c5f10146) (w 0xdcc43187f10876 0x108c20e841e831f 0xdce20f84c9062b 0x181221dc30d068d)) (q (w 0x6cc32b44439436 0x4160828144892b 0x516302895314a1 0x422a0c4ad130d) (w 0x225449644df89be 0xfb41f580608b67 0xfb61568a8687d7 0x422f4c20b050d)))) (q (q (q (w 0xeca2d1c5a10b46 0x17ea1d9c0170a42 0xcac01d426584ca 0x25cc2a488ff032e) (w 0x9744858967025e 0x4ac33945fb82f2 0xcdc1d2894c8257 0x86610c8060866f)) (q (w 0x13121d2c4d10021 0x133c1d244d1876a 0x27e04f8060874b 0x836106820f00c1) (w 0x2672107c1330989 0xe7e0578251073e 0x128e30a84a30c25 0x201a267c3a50d29))) (q (q (w 0x264426746158afa 0x72c3b6858c899f 0xed418a41cb871e 0x1a0615789fc8caf) (w 0x6da019c0b70065 0x40c39f828302a6 0x54e16582e6816f 0x182052c7ab0149)) (q (w 0x13744614095812a 0x7e40e084888d1b 0x1ab616a80108383 0x1c3628f852100c1) (w 0xbac17181250da1 0xd361e1834c8da3 0x105640c84151029 0x1c3239ec6d90a91))))) (q (q (q (q (w 0xb82201c5e10806 0x90c4ac470d8542 0x25d416285470762 0x1d4e19983148e7f) (w 0x1bf407088eb03b1 0xfc44b840e1886a 0x71c02b43f18546 0xe3c17282e30212)) (q (w 0x175422083f68213 0xef622c83bc8eaf 0x13210cc2170431 0x74e21783cf03a6) (w 0x1da61e7842f0125 0x108421384590671 0x14c422680608673 0x41c07e84948843))) (q (q (w 0x41e133870c81fb 0x3ba009c0130181 0x8540304015802a 0x3be1f380608183) (w 0x182075c0eb00c1 0x39403040bb8176 0x37e06f806081cb 0x302030c0a100c1)) (q (w 0xf9407740a18426 0x2864c780a08183 0x2822077c0e503c1 0x83455441e183fe) (w 0x37e06f8094842b 0x141a1b9c45906e5 0x148453543e58282 0x153441743e78a3e)))) (q (q (q (w 0x17742ec89810a63 0x23bc0408a508bbb 0x203c2ee88a88103 0x1c362f888268bbb) (w 0x45625a811509dd 0x17762ee85eb1065 0x247c0e9837b0c09 0x2520e9c04d0dfe)) (q (w 0x26c47c45eb812e 0x247c2c086048ee3 0x74c324804d0dfe 0xf3c21782550ee2) (w 0x20cc3f087450f62 0x8f40eb861e8ee3 0x22ac3b8889d056a 0x1bf425e84bb11d6))) (q (q (w 0x1ec43be804d0906 0x1f8412a84111482 0x1f8211ec8351066 0x7b4006448384aa) (w 0x50c1da848905ce 0x162c3a3874f109e 0xf2c2da85cf0b06 0x984171400d83f6)) (q (w 0x48c4ab4771858e 0xb1c4aa877103de 0x3ec474477183f6 0x12ac0de88368f17) (w 0x156441941bd8966 0x12ce3ae80608957 0x83a3d5c12f0025 0x24543e1420f875a)))))))))) (q (q (q (q (q (w 0x1b1640786c50ff2 0xf2c0ee86d90925 0x24cc24941dd8bb2 0x124e2ec87770b4a) (w 0x245441984830bed 0x20d4070870c8f83 0x124c41b87c1095e 0x20a448a8833086a)) (q (w 0x260a386c6c5105a 0x17b44138a0f0632 0x1bf447580030e1a 0x20b421a84af0f82) (w 0x20a42ec89151066 0x17b624988370d8a 0x258211ec9150479 0x1edc099860903f2))) (q (q (w 0x209c22f8a330a12 0x5042f78835047a 0x1b1441481dd0796 0x247c2f68493106e) (w 0x10f43f041dd8dfe 0x24542418832847b 0x77411e85f68907 0x120c41489151066)) (q (w 0x17641b941dd8d8a 0x57211ec32d0bb6 0x29c047823b05da 0x12b417981f51056) (w 0x187415a84a7037a 0x1bf447588ab0c3e 0x11542fb88270dfe 0xc54088844f04aa)))) (q (q (q (w 0xe6436c87e1106e 0x1ec43be8a470c5a 0x176c48a88330e8a 0x151c0b489490b1e) (w 0x8f42ee882d065a 0x1952047c5d903ba 0x252419685db0cae 0x2454317415d8bb2)) (q (w 0x1a2a047c08f105e 0x245425541bd91da 0x912047c08f104a 0xe2c18941dd8c1e) (w 0x54e0a081528477 0x13dc204834105e9 0xbd62d28048847b 0x1902189c3c30b89))) (q (q (w 0xc562d285c5074e 0xb8c0a181f900ad 0x1fba1a0c92705ca 0x185412883738afa) (w 0x202c12887f28907 0x24ac1b644838906 0x202c3f9849384ae 0x1852255c4830aae)) (q (w 0x155c25583730926 0x82454744838906 0x12ae2be88428927 0x218227bc57d10a5) (w 0x12f408d45478afa 0x176e188840c8237 0x12bc2eec57d10ed 0x15f42c081f08bdb))))) (q (q (q (q (w 0x18b60fd85c883e3 0x18be2ef889907d5 0x80427044238846 0x1b64371801089c3) (w 0xb2e16589688cab 0x195e36c86ef0ca9 0x784362c9b30571 0x1bbe2be887e8dc7)) (q (w 0x1292386c5590955 0x1d160328905021a 0x5d402783430b91 0x4bc00886d903be) (w 0x22f40508701125a 0x15ec130817582f2 0x1c0648a836c83bf 0x185448a855b06d9))) (q (q (w 0x77e255860303be 0x267a3bec55b0c29 0x157430a47c1886a 0x77c2ac836c8c2b) (w 0x99430a436d8c06 0x7c20efc36d03be 0x5e42a4426583b2 0x1324266801086db)) (q (w 0x90c28f854a8c2b 0x2012121c77f0176 0x7c401e857d0f2e 0x24c4310857f096a) (w 0x15fc4b28264807b 0x1f0e07488a484cb 0x3ac290839902f9 0x15a3e5c6d9140e)))) (q (q (q (w 0x69c02f85c9070e 0x17e00884c503e6 0x22f41e1862d02a1 0x17c03585590956) (w 0x229414080e30f96 0x1b640ef820b0526 0x12aa02fc57b0cae 0x54600885590626)) (q (w 0x15ec36c805f057a 0x69e12a837280bf 0x155c2f684350cbe 0xc4e30185550bba) (w 0x13c2e483c30021 0xf22f6c6d903f6 0x1e740e8867f0e46 0x5a42f684830306))) (q (w 0xcb44a485490a42 0xabc2ee86d90a6a 0x151c30185570aaa 0x6402f8a7b0626) (w 0x17e0ef857b0cae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1261056277933662213),(1,3383639),(2,14647012050793696116740),(3,968387181864665239),(4,8818611144054810575008),(5,14362566807),(6,1139534414273282217),(7,871612549930666694057675866189),(8,13825851550),(9,117658684211351),(10,981891931754954907),(12,2089179),(13,1062978720179380399),(14,9150639029325103300719),(16,188186834760201105790816354310),(18,1022595298863129988764430721106),(19,855784545857093782),(20,12618009845614873600022),(21,134705007075522),(24,626468390303973121207106289818),(25,873798943896756375),(26,130307631784105),(27,38387453542908282603651134),(28,1376393),(29,1638537),(30,7748459862921330609647847452688430),(31,193137688850243785514731831302),(32,12617851040),(34,15089778950057228369924),(35,15906611389),(36,17114710203),(37,17114685627),(38,1693419986183954488),(39,1071983718196175017),(43,13691617436),(44,14942214005766452543494),(45,856726446942737808755056664658),(46,855785096552456355),(47,579425761932219928167322689645),(48,117111008805013),(49,968389381894693023),(50,117111680024745),(54,130857656139949),(55,1117009269243183173),(58,4259959620605676836568078430245443832916262916),(59,5030334716937193721213767752572983),(60,8781713157805590405283),(61,73753219744093997557760205),(62,103366625961301253300936735),(64,1032479775053573891340781092868),(65,12617996333166656446483),(67,136354945728601),(68,14228349077),(69,73753219708049805429547164),(70,116562394022052),(71,16443195450),(72,100067571908759),(73,15237582610421116452943),(74,63475763668198435427893396),(78,8456454161),(79,106663500816533),(80,1040442027123564713),(81,1013428677710069917),(82,1040456323458916500),(85,3449175),(86,4685936913868196036687),(89,193134968324319696343904960528),(90,129758144553168),(91,579422738547701204470283468957),(92,968380583385489559),(93,968380584794800279),(95,100066162565269),(96,14295916706),(97,122609909285015),(103,15839396013),(105,17114685662),(107,12765570287405265018909),(111,519993455969881585774551548052),(112,933445177628180499065159213141),(114,873801142920011931),(115,986394981894971547),(117,986394983572717723),(118,1693419986250817561),(119,8633950029289935356063),(122,114852564887210058687053828),(123,11476992165),(124,15495828025202067570717),(126,1058448727709327517),(127,972888033584619591),(128,126458870571104),(130,9003020015453808631966),(131,855780697566347421),(132,1067474620473901240),(133,73752297244739831753621655),(137,136354475966553),(138,14094897809208430493727),(139,1540348726211158023),(140,69293757475222517906150688145845387270),(141,115465033918149040544563231),(142,115463853326510728799469599),(144,15033704603),(148,117660831694999),(149,29621929599373639917387798),(155,32154117735382785988146064872088966711526622806020),(156,12986944728738331598873),(157,23575750731575332442406918),(158,3137917),(162,4612172457220829257748),(164,25502392397),(165,128451984121095870547787811),(167,819750801170038951),(168,589330793957058213674331611245),(169,1148541612655509663),(170,71939794188730202393526444),(171,71032730672951778725888163),(174,1103508916796055753),(175,1315075283132653602),(179,94569275629730),(186,8707903644818099069097),(189,968384434159411358),(190,127007418769566),(192,8523364145387386757278),(193,819750800968704162),(194,1035932929870848162),(196,25703719020),(199,136353804779609),(200,918827243857477768),(202,22971841336687916407193604),(203,127007418933417),(204,130857387474983),(210,7768477352751300588094965812428804),(211,8633639242977260281911),(212,129206173687981),(213,69823804956933137469309123),(215,12617996332616766644249),(220,9372063011360159899774),(221,117110539133097),(222,1697926884614660158),(223,9002929945110193062036),(224,122607157731487),(225,1693419986183716889),(228,130857387548867),(229,1135037413057667228),(231,129205167038633),(233,4612231001816760426552),(236,210015244501039),(237,846779546632339631),(238,8523413676736950714534),(239,1053969318679650413),(240,93696436884974090198638617),(242,846779546229661850),(243,127008761045163),(244,846815670601227509942951673878),(247,12752068768),(248,579393721339162456438645964828),(250,614088083216772623535689056406),(251,101166680973448),(254,12618144956902162472982),(262,1589427),(263,1008928926440448191),(266,9002884907464316436631),(268,13020651699),(274,103366442385556),(277,1098976176956014740),(279,1071985919434055854),(282,210015244394575),(284,11437841544018766741526),(285,121509458256066),(286,40546017965787303161116141781599764679),(288,15532581896262875619353),(289,71939609631215274062962839),(293,127006143865001),(294,968374537145335967),(297,100066833408057),(303,12618117935304666701846),(305,1013420430366113928),(306,63475383197051540354212646686093139996),(308,117572721930475793989894150),(309,943338722939239514189217447961),(315,1720444883556900943),(316,103371053738379729923981370),(318,3449189),(319,4612231013362437890104),(328,1144014369366941753),(333,13691756731),(339,16980213949),(340,2072749),(347,1531272257522516035),(348,14093884482798926389303),(357,140203236507807),(360,999917878962200774),(363,9408879919619531792553),(364,65305221530102373031828195004328755204),(365,1144028117624897718),(366,871611341004851583027524468768),(375,4612172461069321281586),(377,14610172612439680614406),(378,17114652859),(379,13624737989),(380,12987079838376621965392),(382,115461787683056913834795062),(386,1076484020496883872),(388,3320792278522405650501),(391,73752592536779443454714051),(394,140203572125903),(395,130306356609221),(399,2072801),(400,12027664488512367419458),(401,1148544913740472483),(407,549710667370027351063374610590),(408,134155922456739),(411,963880284776317104),(412,569520428339951007454146871446),(413,9002965972258280210583),(415,1099007517198532795),(416,123708749889720),(418,8781713147908308115632),(420,8523328119890110873736),(421,9039904513996642443465),(422,972891332456005768),(423,1040435979809603753),(427,1486237360290619461),(429,589327771199949475862355165379),(438,1071983718196240553),(441,128651249950744),(442,117661972283475),(443,918835490396012692),(446,129208120090800),(452,15973589168),(458,1040432680737775752),(459,1878054926387961875),(460,127008761372879),(461,11437553315291949621286),(462,68623971410890065106101430615932010502),(463,2576098778990725929651257982918681),(464,140203505017039),(465,13893198000),(466,140202833862830),(468,7527127367169109917852),(469,16644882600),(471,1040445327000658083),(472,1040455773703422110),(473,1040449175089889443),(477,1513254010252525640),(478,1013428127551529110),(486,1008921229322191048),(489,14499523693536048365572),(490,127005942423715),(492,3800452665933491101746),(498,1013431976714698911),(499,127008827957397),(501,14430134434),(502,860257356205637740),(503,14698569890),(504,16980435113),(508,65969957269496895192327180553950380036),(511,140200014921894),(512,242662544862056434120058617881),(513,9003051564293049254072),(515,138553901154425),(521,93694961127440391994794022),(522,1008923976489754678),(524,126456051998774),(526,8523413698179575169175),(528,9003069578141802840226),(529,8523368657784113799318),(534,1531333830307913796),(536,134155586912439),(537,103366958043230825345597513),(540,1071985916481134748),(541,7969952820925856006339),(545,4612172458870298001482),(547,136353670561881),(549,136354475868249),(550,1099007515990450354),(555,3449173),(557,11437247068867953737750),(558,1720475673036841054),(560,139104597278907),(561,12987052816779059060768),(562,113262516822174),(577,1135035760232996921),(580,122608164405407),(585,113262047191190),(586,1058449279075770522),(587,199567937781810),(589,139103053717676),(590,127006882062499),(593,76473561110659443088392348),(597,1053952272356974664),(600,12215083159),(601,9003069570994776064149),(607,1947346557762028715567063146561542),(610,1008928926440472734),(615,17114603703),(616,1076483471210889374),(618,8523328119890110709896),(620,126035128777207020807217207),(621,113262516986030),(623,1148540514956066990),(624,1878059873988960291),(626,12618009845614806229017),(629,846779546229620895),(634,102266259726501),(635,1053958869426741332),(641,102266125508775),(642,74961702850860256048349344),(649,1751954682080706564),(652,8523364145387655250082),(653,981902378725490711),(659,100617059377302),(661,15385147555811403907122),(664,126456320434234),(667,4685936917166395187255),(672,4686036005156035502171),(674,1135035763588440154),(681,15772475590),(682,1144052859521712237),(683,1135035761172521014),(687,8523409194030191943830),(690,1071983720075174051),(693,7343049350197241128486661276581930),(694,38387010757991321825665079),(712,9371999958215322099796),(715,127008761045161),(717,14905469169396917846062),(721,16040943774),(726,17114579119),(727,127006881923183),(729,8523287575947384266902),(730,130856984846505),(731,8523418180336242458772),(733,15436677241),(739,520009945263114716914831270363861405073414),(745,7932973754488771240105),(747,170980635459634),(749,73752444949314405293170836),(750,1053965466496508000),(755,8670987650768714547362),(756,103366643761306),(757,63475763668198435427893269),(764,569483248557709473859642834972),(765,15503646889),(766,855787295844262058),(767,8191327264458147291295),(768,1531290399598616581),(774,131405465313438),(775,69823804871354847736512678),(778,123710025162926),(780,1135030266232471725),(791,1040449725584162985),(792,14351864145614343290884),(793,14499438098204019703812),(794,14647124667723489001476),(795,963872587053187123),(796,12752224425),(797,15089787958356128956422),(798,563009333626552370),(799,3449209),(800,17114652894),(801,139104597016737),(802,4612172461069052846130),(803,1040453574143418569),(804,14499483139698522718212),(805,14610163604140780027908),(806,15436415097),(807,14942204997467551956996),(808,130869835760325128897200163),(809,14351918195407746891782),(810,129757875912862),(811,129757876068510),(812,233103042428978),(813,227055728476210),(814,68623058633117540774133881577303752708),(815,38387859308217061452742711),(816,116560783286356),(817,84628054252200187905843208),(818,1013430876934693071),(819,242664660703714292890232872985),(821,116561320050837),(822,129754184147025),(823,1071983720075288751),(824,231453774987314),(825,235302065684530),(826,3219749),(827,1071983720075485385),(828,17114710199),(829,15705358435),(830,123159665344601),(831,3449143),(832,115457101728133599696740407),(833,138554371817629),(836,828762948696006679),(837,1720444882751512638),(838,17114521807),(839,981897980142665818),(840,3383643),(841,103367622112505030739681305),(842,17114579127),(843,3252551),(845,8781690623862655754398),(846,1062978720179552432),(847,3219787),(851,77077802691065819533222057),(854,1148531167496462510),(855,1531277205727518793),(856,15772475558),(857,140201692618921),(859,17114292399),(860,65139919988399491358999267965487153158),(861,3416411),(862,229254751731762),(864,3514715),(865,15436677288),(866,11474446824332170059831),(867,104466222489760),(871,3514721),(872,1008927825183834288),(874,100066833408054),(875,3800425642686123941938),(876,16040911006),(877,3383655),(878,3449191),(880,3383659),(881,38386973832960382882734105),(883,3481963),(884,2089135),(885,27985420396),(886,129208119910569),(887,1053968765031391334),(888,1531277205459083332),(889,12618144953603694714902),(890,918837140133249183),(891,846827760375927985049873080402),(892,463922444504834121),(893,1040449724510290088),(896,138554169557101),(897,1040453574143271080),(898,1715930838233284644),(901,126458065264724),(902,1053952272357073005),(904,563016481056161848),(905,1004412131129745566),(910,130856984846512),(911,136354475982937),(914,1040455772562514078),(916,139104597278877),(917,1071985917487964323),(918,1720444883825385534),(919,123159664599129),(920,572025879535640670),(921,38387453497865138430525490),(922,314470019054511214022663528498),(923,13356212885382383886434),(924,153937533927429),(925,1720444884026613847),(926,127006881923230),(927,8523413693781192990903),(928,130857656131789),(929,2072789),(930,76171329655757434525204649),(931,16980484252),(932,1035941177416278213),(933,1042451902129508015881413369881),(935,1067481769648562348),(937,69823804983961882663174339),(939,12544330959009425547284),(940,136353804877913),(942,134156190892195),(943,572025879535534140),(944,1720444882952609847),(946,999917878962102451),(948,15237582628563058335823),(949,1135030259722166361),(950,15906726044),(951,855784546461147305),(952,140202766426281),(955,17114652847),(957,1103504516601798815),(958,1053934680171028589),(959,1071983718196240547),(961,8523301092793513304232),(963,139649252049017),(965,32946032764349313378811908),(967,103366625961301252495564825),(970,117110337847453),(972,126458199482454),(974,11437260581316170539046),(976,1144037465285902431),(979,11437553315291882373142),(981,117660563300503),(983,71939794188730202729169068),(985,71335294344902343740719266),(987,123709890928812),(989,959378883098206357),(991,1004406083547447455),(992,4686017990756787740728),(993,120409275457695),(995,136352864600167),(999,14832738480),(1021,13423149177),(1026,7748194937405214223364851924860934),(1063,1013431976714698909),(1092,138554169589859),(1093,12617996334815991488534),(1099,8523413693780588945577),(1101,11437260581316170539030),(1102,14462598659850004201478),(1103,1582191371073917402547305542893572),(1104,8523409194030192017609),(1105,1720444884026351671),(1106,12752216218),(1109,3383607),(1110,3088695),(1113,13355938164705535516714),(1114,4612231013361833705528),(1116,139654621102206),(1117,1148541614534877363),(1118,127007486189734),(1119,4464553466435654320178),(1120,119858042708058),(1121,17114579151),(1122,1071983720075436227),(1124,131404995747998),(1125,1630371791967707210),(1127,855784546461098150),(1128,117659019452502),(1129,3137889),(1130,127008760520775),(1131,139104060137651),(1132,968391031363518614),(1133,8523224525002375504008),(1134,12617996334815991488582),(1135,1040455773166575782),(1136,1013431976714739913),(1137,3137879),(1138,1040449725718405270),(1139,12618144953603694714950),(1140,32946032764349313848573956),(1141,3383679),(1143,3416405),(1144,17114603683),(1145,1040432131049070728),(1146,210564597612600),(1147,17114603679),(1148,4464508429339667660820),(1149,15436029957),(1151,101166412513416),(1152,15973843113),(1153,9002857885867223359651),(1154,1098990471211196564),(1155,14228742341),(1156,57491281268285435705404506314727538692),(1157,127005875314838),(1158,12752183446),(1159,8438017250203577189429330403844146),(1160,1720444883154198590),(1161,17114292378),(1162,249),(1163,4612122919274195419168),(1164,1067482319404376277),(1165,2072796),(1166,983045),(1167,3416445),(1168,3121529),(1170,17114652862),(1171,1671357),(1172,128654538793125),(1176,210015244378174),(1177,17114710175),(1178,1720444883153936415),(1179,8781690634857973473438),(1180,73752592536779443454714057),(1183,3514649),(1185,25502392427),(1186,12282355862),(1187,972891882211819688),(1188,1071983720075550921),(1189,134152969453732),(1191,1720444883154165822),(1193,3121493),(1194,17114259606),(1197,8523364145386782736542),(1198,186922882998277),(1199,1720480069539602519),(1201,96767761178685),(1202,1720444883153903647),(1203,127006345191593),(1205,15973351505),(1207,8744810636617775857818),(1208,16980476092),(1210,1040449724778799287),(1211,13825990839),(1212,69823804839829100253487270),(1213,8523418197381021769911),(1214,14315015698961427202052),(1216,1040455771018903721),(1218,1720444884026662999),(1219,572025879535648862),(1220,103366643867802),(1224,17114259631),(1225,860287595661549730),(1226,8633923006041897058458),(1227,1531272257656758340),(1230,103366625961301253300871193),(1233,1531272257522516045),(1234,1071983719337238694),(1235,1040455772562571422),(1237,1720444884026318895),(1238,4685914399168258334775),(1239,127008023044275),(1240,14966972592),(1242,25503309949),(1243,9372063005311704694879),(1244,124806919127188),(1248,4605253625684767295239665535438140985753780228),(1249,68312057364085944201273480),(1250,136354072313897),(1251,1724931989905801248),(1252,139104597401820),(1253,21103076649220553042591711637287256068),(1254,1008921229187940551),(1255,11437553315291949621270),(1256,1697910392141578320),(1257,628943363761993171978040287433),(1258,8486511197879192567903),(1259,9372081019710214209631),(1260,14351949740946371952644),(1261,1747441190875791432),(1262,116559507824724),(1263,138555109474428),(1264,139653412798585),(1265,127248593063336578107744306),(1266,12618117933655130808342),(1267,959370087072415908),(1268,14094897809208430493775),(1269,136355146301539),(1272,134154110296228),(1273,102265185853589),(1275,16643334151),(1276,16643334161),(1277,1062978719843868847),(1279,118479416146543790858043398),(1280,4464548966684518973457),(1281,1098990471211155604),(1282,138549740404857),(1283,130857387614403),(1285,1053954476615459010),(1286,2892123),(1287,12617996333166656921670),(1288,9003002018100078551241),(1289,1531273906991308868),(1290,208915598368797),(1292,954873080286224471),(1294,9003024538847128756372),(1295,130857723101357),(1296,1558297154224300058),(1297,1013430876934611104),(1298,1878049428964286532),(1300,1720444883556851791),(1303,855786745484386458),(1304,8154307660125851435165),(1305,1013430876934578336),(1306,1098981675453792404),(1308,1724175665335251888982071854546948),(1309,17114579131),(1311,8265105217605241397306),(1313,1098999817059991709),(1314,17114652855),(1315,1058472921193439433),(1316,8302034751047790485693),(1317,115463853326510728799469615),(1318,123709890977964),(1319,12544182334724164263965),(1320,1531273906991308820),(1321,104466155454634),(1322,1008910782753538203),(1324,17114579103),(1326,9297996782744386895935),(1327,122608030015637),(1328,1013430876934578335),(1332,115460902113240587350884446),(1333,106663500767381),(1334,1116992771199557683),(1336,968380585264734377),(1337,8523251547150365376687),(1339,129757339050160),(1341,1053944575775580218),(1342,855787295575711904),(1345,614085967448978315448292016324),(1346,1071985919098577069),(1347,572025879535648830),(1350,8634112156673470488634),(1352,1013431976714756297),(1353,63140905975311754404091089074960515076),(1355,66526963769361),(1356,208915598368813),(1359,13691764905),(1360,116559172567189),(1361,93694961001328056549556249),(1362,188572821504050),(1363,900819985864548403),(1365,119988322814695694584037380),(1366,1603372184301748292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457215,get4 s2457215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bf44558a4b0079 0xabc2ee85350bee 0x77c2ab8a7b03fe 0x17c386403d8c06) (w 0x74618a865480bf 0x17da189c44f06e5 0x1b3431f8315834e 0x7cc2e483b905f2)) (q (w 0x17c2a281df0aae 0xc4c30181d10aaa 0x1b642bd86570bba 0x17e2bd86d902a2) (w 0x1b3c07c89e904c9 0x1bf4383863f11d6 0x155c18a8151895a 0x746189860303be))) (q (q (w 0x180c0ef81a70aad 0xf415f87c2834f 0x69c2fb86fd11d6 0x151418984e900be) (w 0x17da01ec60303a2 0x129c24183b913a2 0x155416589010b8a 0x15ec3018313007a)) (q (w 0xf2c386403d80be 0x15ec01e85dd0b8a 0x170c1e486f4807b 0x3ec0f841a78282) (w 0x13dc2a28a510972 0x7e430487b7149a 0x141c28485cf0852 0x29ec25382b5034e)))) (q (q (q (w 0x23ac451861d0c3e 0x1bfc37e88ef123e 0x4442bf857b0c06 0xdca0d3c1410b1e) (w 0x249c17541d188a2 0x12ac0e885f7049e 0x7ec2e783cb0792 0x15ec0a081a70efa)) (q (w 0x155402f81df0aae 0x69e301803d0b4a 0x187c53d82ad0f85 0x54447585451146) (w 0x155c18a86030dfa 0x15542c7805f03be 0x1774301803d0b4a 0x69c2ee8313034e))) (q (q (w 0x17e1d28624807b 0x1bbc301803d0e01 0x7ec1e585ce807b 0xf62a6803c82a3) (w 0x1c020d3c4dd09bd 0x28ea0e8c603007a 0x17fa0efc6b7074a 0xc9421d41f1899a)) (q (w 0xb2e356862884cb 0x4217cc51f0175 0xb241d243138282 0x1022164c6270c4a) (w 0x15c3db8501070a 0x15340dc8884862b 0x2521b9c5f30f0e 0x1484030443b813e))))) (q (q (q (q (w 0x8ec20644518a3e 0x147c03085b68477 0x1ad2255c5e10a42 0x259a25cca0f144a) (w 0xb3400842d785ae 0x1bd2166c281059e 0x1e0c10642cf8282 0x2e406f44dd8412)) (q (w 0x13b407f8a0e81bf 0x3fe378842b0602 0x10ae28a82050cb5 0x137e104825b13cd) (w 0x1e3227bc44d00c1 0x15643da45158032 0x1e6c3b1889e8a8b 0x8f627c823c8a8f))) (q (q (w 0x4227cc8f10181 0x117c51945558066 0x24e22abc151008e 0x223a2e1c0570f6e) (w 0x279a1b9c91506e6 0x177613382930416 0x172a0d6c1ad050d 0x50427f82878b46)) (q (w 0xb7616e84ee89ff 0x1922f6c51d148d 0x82451a45ff841a 0x18b648a88b88c07) (w 0x34232ac91513f1 0xc3420446ad815e 0xffe10483fe8ddf 0xea378c5a7032d)))) (q (q (q (w 0x5e40cb88db117a 0x9543d6854d0f92 0x1ea40fd824f0f4a 0x190c02046f58caa) (w 0xfaa321c5ef0546 0x1c3619d841f02c2 0x27625484af0139 0x5e41a788bd12ed)) (q (w 0x15342ac87c90f6a 0x1f221a7c6550f52 0x15642a687b50142 0xd3e1a786550f52) (w 0x2802331c0a70cc5 0x27604e87638dea 0x1bd403880730d59 0xa9a356c34f0f5a))) (q (q (w 0x360a8800d0b12 0x5040a980470a0d 0x5440fd85ab0022 0xf2c35983a50b6a) (w 0x1694359805e82a7 0x16d43d4405f8796 0x13343de43a58caa 0x1ace214843d0a12)) (q (w 0x129c3de80a70abd 0x24fc30e86ad01a2 0x17dc37e870711d6 0x163c0a087a50d66) (w 0x1bd40388073074a 0x1f2402f87d90796 0x17e32a87a90a9a 0x1f2402f86d90b69)))))) (q (q (q (q (q (w 0x17e32a87a90a9a 0x197a04ec4350139 0x109c3d88113094e 0x2e43ec80ef11ca) (w 0x147c36c85a500c6 0xcb42ef851d0a42 0x2743de88df134a 0x15343e4805f0f8a)) (q (w 0xd3c3d686f50be6 0x1244511405f8a8a 0xf144d8850081a3 0x181c4b1861e81df) (w 0x1bfc37e891f11d6 0x195400687a8869f 0x17da006c5590f6a 0x5041a787a50d66))) (q (q (w 0x1f642c786d90af6 0x7ec0a985b502a2 0x1ea41e5800d0faa 0x15643da86f50caa) (w 0x1d8a006c54d0f92 0x1ef432384a7152e 0x1f2400687c5013a 0xd3e2ac87b50a9a)) (q (w 0x129c49f8663084d 0x11042fb87630e0e 0xfac196834f0f72 0x1c4039809d0f7a) (w 0x5cc2ac87b50dea 0x19543d4854d0f92 0x3600687c500be 0x3600689150fa1)))) (q (q (q (w 0x17e45184150c39 0x160c038c2a312e1 0x20ec222884a80e7 0xf9c114409d9432) (w 0x259c12e890b0c1e 0x197212ec20902f2 0x1da431081d90466 0xc4f280b111d6)) (q (w 0x80455540b1801a 0xd3e21b87728467 0xe9648a854d0f35 0x10d634a8991034d) (w 0x189c31289fb034d 0x12bc28a87a2886f 0xb4017841b0052 0x15643cd4029869e))) (q (q (w 0x9543b9402d922a 0x1e6c2ac8780805f 0x18bc450434f922a 0x24544fb4445865a) (w 0x24da2a2c7750a2b 0x10bc08b455f8db2 0x45e48a879b0f12 0x1e5c4a183f10f3d)) (q (w 0xb408b87810bda 0x1bfc37e891f0006 0x1e4c28a87750f0a 0x22f40cb402d874a) (w 0x1e043bc811782f2 0xb42fb855904aa 0x14543ba83a50f26 0x24543cd87730892))))) (q (q (q (q (w 0x127417c402d8f0a 0xcb413088970b66 0x16ce3a1802c85f3 0x1dca2d6c5ad0021) (w 0x24543cd85f7089e 0x183e24485088be7 0x16d436c81410aae 0xe943c981fb0796)) (q (w 0x155e1a7802d08be 0x14543ba85f30f22 0x15162ab85448a2b 0x145437e80030051) (w 0x1bfa014c5450f22 0x1e7c28a85458dd6 0x17b401e45158b66 0x24543cd83a50f26))) (q (q (w 0xd3c3c485b30f3e 0x5d2014c0290a2a 0x1dcc12b8775006a 0x24543cd83a50f26) (w 0xb4014824f069e 0xb40178778805b 0xa648a879b0052 0x23e2016c3e70b6d)) (q (w 0x23a2017c3d10882 0x342178601149e 0x76407c85c6807b 0x1a342d6434f8052) (w 0xb62f0802c874b 0x145628f85210171 0x20cc4408537103d 0x29a44424537911e)))) (q (q (q (w 0x16b653688328aaf 0x17bc14e8a310945 0xf5c25b839e8b67 0x171e3db8a1c873f) (w 0x17ce12487ab0489 0x242232ac559108d 0x25f232ec029001a 0x343244663801a)) (q (w 0x192e006864a8c93 0x193a022c00d0089 0x3402c464f801a 0x3431d40598052) (w 0xa4329463b8052 0x341794653801a 0x3444e42f38052 0xa431846958052))) (q (q (w 0x1601480048c63 0x1d2319c0290c65 0xa409d40758052 0x3401489ca8277) (w 0xa400689fe8d5b 0x1bd601489d88d67 0x821e9c02907a5 0x18d2010c029001a)) (q (w 0x344e046358052 0x341ce47638052 0x34474439d8052 0x69600681a48ee7) (w 0x9a6014800d04d1 0x2012289c0290a25 0x12fa3bac00d0052 0x4da25fc00d0052))))))) (q (q (q (q (q (q (w 0x340ca41378052 0x340148a92832b 0x2ce00680b28ef3 0x28e207ac00d01e9) (w 0x4623bec029001a 0x1ae208cc029001a 0xfe235cc00d0052 0xa416c43f98052)) (q (w 0xa4006803e85b3 0x1e06006878a807f 0x151a040c00d0101 0xa4058400d801a) (w 0xa601482328163 0x3d2119c6530cc5 0x1c8c23984710ec2 0x66a07ac6bf0e2a))) (q (q (w 0xbca110c2230442 0x1b341a74547800a 0x37608880dc869f 0x26dc254801910dd) (w 0x196a088c87910c6 0xb1c31547838b5a 0x18ae0e88604858f 0x7923c2c5e11189)) (q (w 0x10f442f47878536 0x5842ee47898fda 0x1e3609880908f17 0xe6436c866f0021) (w 0x3040b983b28cdf 0xece34f869482e7 0x185c24d81f90da1 0x147c0d5449b8e8e)))) (q (q (q (w 0x14742d885788357 0x185e030840a8b63 0xd62132c45504c9 0x84c2f943b38766) (w 0x17ce09987128427 0x191c47285a70839 0x283409c441d9292 0xaac114413981ae)) (q (w 0x1312086c5ef021a 0x294a155c06b00ce 0x153443546d18416 0x189c10785708e27) (w 0x1dee3bd84d0841f 0xf141e482cf0021 0x24544e242cf8b96 0xcac1a647919002))) (q (q (w 0x17642ef840a8657 0x2840bc8978869b 0x135c1d840a184c2 0x53a1d8c647065a) (w 0x1b144e7414f83c6 0x8d432989da83c7 0x3960728282846b 0x265c1fb83030231)) (q (w 0x1ad405588ef0e46 0xd2e264834a8233 0x177e25689c70ec1 0x109a362c8e3035d) (w 0x69c16542438486 0x1a2a165c6b70d1a 0x164c43f468d8312 0x25dc1a046b784ee))))) (q (q (q (q (w 0x1e4e12d83c9078a 0x1b3c37e88eb0229 0xd4c23841158e0e 0x1db42d185c486a7) (w 0x50c23281908f2f 0x2a7c4938041024a 0x21ba0c8c3c50792 0xc23cdc9150ab2)) (q (w 0x16cc5218103029a 0x17bc14e820b0946 0x167c10786248063 0x9ec309414d8b06) (w 0x5341d685d90aea 0x16ac16585831186 0x53616a82d30022 0x247c35d805b0c09))) (q (q (w 0x1fca02dc5d10a1a 0x3b6446882101da 0x182403a83790ee5 0x1c8c07c84ed0c0a) (w 0xcfa03ac6cd0e2a 0x834210427b8be2 0x156440842cb8be2 0x240409286d885a7)) (q (w 0x4960fd82e30082 0xdf403287850bfd 0xd3a16ac1fb0b3a 0xfa19fc63f022a) (w 0x1c1c367811513d2 0x3042f88616869f 0x55e10b815686f3 0x1bf404981d30465)))) (q (q (q (w 0x153443742178bee 0x20f2119c86b122a 0x113c3f444a38ab2 0x21a42d5c91510de) (w 0x174607d81948b67 0x29f2210c5f10841 0x9543f446178242 0x1dce48a886f0d9b)) (q (w 0x21ac3b98117102d 0x21bc2ac854d107a 0x245443788c1122a 0x29dc060807a822f) (w 0xb8c113897702c2 0x82403281fb0be2 0x88c060840a844f 0xde23b9c5f102c2))) (q (q (w 0xc3e2f880c1061e 0x140411382df00ba 0x19424887931446 0x48c249405d8412) (w 0x8244bb82e1020a 0x1d4434422784b6 0x45c2fb863f0eaa 0x423aac91510de)) (q (w 0xb243bb88f70b72 0x1e162bf86488b73 0x200226dc2bd09b5 0x15642ad883d0b6a) (w 0x23023cfc91510de 0x21bc3cd883d02a2 0x1b64389479b922a 0x1e7c48a886f0282)))))) (q (q (q (q (q (w 0xb9c0f680108e27 0xc1428480470912 0x17dc21487130a16 0x21bc30287150c7e) (w 0x16fc2e0857b122a 0xc1608b879f0f36 0x7b409983b50021 0x12640a182e70a0e)) (q (w 0x17042c48747054e 0xc1443841338b7e 0x4ce3cf879b0266 0x3042f886ef06f1) (w 0xed60bc8790860b 0x23ac4558a4b0ee9 0x197c2fb84b50dfa 0x2454437813310d2))) (q (q (w 0x12660ff82af022e 0x91612d82090489 0x25dc11983350e79 0x205c1048245049a) (w 0x9341da8816849b 0xcb4251424d8466 0xed648a886f0466 0x17bc23087430061)) (q (w 0x14841f881828063 0x17da1f8c5490a86 0x187c391863f0d9a 0x4cc43485ab0b1e) (w 0x2302230c91510de 0x21bc2a483f102ee 0x11821f8c233122a 0xfc42d28873055e)))) (q (q (q (w 0x8c409980311056 0x4cc2d943f18466 0x128e48f862a88c3 0x1184285c5f70dfe) (w 0x21c448a886f022e 0x9342b183b507e2 0xe9652c83a4849b 0x69e1d286e9034d)) (q (w 0xe9613380350249 0x1cbc43881170e21 0x93448a886f0266 0x21bc12e88c0876b) (w 0x8cc2f782a3122a 0x22ac11c892487e3 0x17dc0f186fd10e6 0x7fc3f4851b04aa))) (q (q (w 0xc441583f1102e 0x216c2b18869076a 0x21bc099824d0e5e 0x21b2018c233122a) (w 0x1e420f1c03100e6 0x8cc018886d0dda 0x60c28c854a8473 0x6c2b981b31202)) (q (w 0x247c4da859d0a3a 0x21bc08b85f70dfe 0x118424c882b122a 0x78c43888730a6a) (w 0xc44368239102e 0x45c3d08754822f 0x21c4230813310e6 0x24cc347411783c6))))) (q (q (q (q (w 0x167408b87770742 0x59a018c03110da 0x82c116822904ce 0xc411941178526) (w 0x12242e088d68063 0x18a431384d10f7e 0x189a099c2970582 0xc8a0a6c59f029a)) (q (w 0x149403c41e38a42 0x8ce48a888e80f3 0x55a11cc9151065 0xc2429941578a4a) (w 0xa5e1bf840e849b 0xc261eb8aa5082d 0xa1203dc38f00f5 0x1eca0a7c14f1326))) (q (q (w 0x87427b42858a46 0xc943c688d88647 0xc21bfc20d0eca 0x26c3be43b58032) (w 0x26e22483f507ee 0x3921f8c91513bd 0xd141e640e58432 0x4442384345870a)) (q (w 0x64018886307ae 0x24543e343cd922a 0xb262cf82c887ef 0x20ca20bc54d07ed) (w 0x245440f886300ee 0x24543c4888080ef 0xe8449984c488c3 0x69c164859f0c82)))) (q (q (q (w 0x182413886bc8743 0x1aec239891f00b6 0x13b40fd896a80b7 0xc402d86cb0c9a) (w 0x69c397859f0032 0x1e6202dc3a10592 0xc4203805b0952 0x16e1d081a70032)) (q (w 0xc402d83d70f31 0x14c41d081a70032 0xb241d081010742 0xe043d7405b8096) (w 0x10dc10742718c4e 0xb242cf85d90c4a 0x9c4153420f8b06 0x83c4e48613054a))) (q (q (w 0xb242cf814d0b06 0x34c1558154829b 0x19cc36083cd06a2 0x167c33c82c90b5a) (w 0xc40d3886307ae 0xe84440850f0032 0x55648a814d00b6 0x34c2ba81c10021)) (q (w 0x21141a883c30352 0x1ad43608433079a 0x55435e8673143e 0x19e443c804b0b5a) (w 0xf5c16481110b3e 0x6401881a710c6 0x16c1d088810a1e 0x18f2025c915029a)))))))) (q (q (q (q (q (q (q (w 0x15ec02489150b5a 0x22041eb850f0096 0x19e40d383a110c6 0x64018805b111a) (w 0x6648a814d0b3e 0x44a024c9150e3d 0x9f4556404b922a 0x34e2a687ec80b7)) (q (w 0x1842f8823b06f1 0x1b0423941138182 0xf5c04280830ce6 0xdc427640839116) (w 0x15fc37584430d96 0x53648a83aa810b 0x1fc20aac9151101 0x245442a41a9922a))) (q (q (w 0x83e48a846c8383 0x218a11dc91508d1 0x24542354271922a 0xaae48a8844854b) (w 0x207a164c9151119 0x24544434371922a 0xe8648a846686f3 0x20221d5c91510f1)) (q (w 0x245422543cd922a 0x112e48a8758886f 0x278a233c9151505 0x24540374469922a) (w 0x111e48a844680df 0x63a043c915010d 0x24540dc418f922a 0x11ae48a85048373)))) (q (q (q (w 0x14da236c91513d5 0x24540064489922a 0x7d648a81f4801b 0x1e0a24cc9150b59) (w 0x245408844c5922a 0x3b648a80ec8223 0x1fb200ec9150039 0x17dc268c41904aa)) (q (w 0x11f401844f78a9a 0x11e623c803088fb 0x6e2282c6011239 0x1d1c0e541b98032) (w 0xd2e22c834a8397 0xdda28cc76b0591 0x169c33b437784ce 0x100e2ec84028a37))) (q (q (w 0x124a084c0470211 0x844166449384b6 0x5ce1f081728423 0x1dba099c1df0265) (w 0x1540df42cd8586 0x8e011877c837f 0x1dc21d4c2670751 0x7c3c04537899e)) (q (w 0xd4e1e88352803f 0x24722a5c45f0b85 0x734045457391f6 0x2de08780b68117) (w 0x274a087c3a70479 0x99c02e423d8762 0xec62f884b280bb 0x492259c1490ef1))))) (q (q (q (q (w 0xf5c08c412584ce 0xfe62ea83f88233 0xc21f1c3e30061 0xfbc01843e987d2) (w 0xd8e1b1803087df 0xc21b4c3690061 0x134c018435d86ba 0xd9e1b3803089a7)) (q (w 0xc223fc47f0061 0x121401844818902 0x13062608030890b 0xc2261c4c30061) (w 0x135c01844c7898e 0x1236246803089af 0xc21b0c3610061 0x38c01840e981d2))) (q (q (w 0x123e247803081c7 0xc2245c48b0061 0xd940184487890e 0x3ae075803086cb) (w 0xc2073c0e70061 0x11d4018447788ee 0xc623d803088eb 0xdaa078c46f01e1)) (q (w 0x11bc00a436b88de 0x11ee237849e802b 0x128224fc46f09c5 0x11bc27344a188de) (w 0x4ce0d3813288df 0x22a271c5e10b6d 0x14405b408b80a2 0x2de22a837e80a3)))) (q (q (q (w 0x462070c4af01c1 0xd2c3864119896e 0x116430a80110652 0x5de0bb873c86ff) (w 0x776290817f03b9 0x12e2011c0990045 0xf3225cc31d0606 0x153c0aa44e78aa2)) (q (w 0x11d452f80308aa3 0x15462a882aa8b07 0xf322c4c4990e69 0x15ec038459f8aba) (w 0x157415545ab8e02 0x184424682a68b5b 0x134c00842a78c26 0x24a427545b389ae))) (q (q (w 0x14b41fd44eb80ce 0x17a40f2892887f7 0x123624680568b6f 0x1d22dfc4a703e9) (w 0x3ac14445c1895a 0x1236247848c8513 0x19ba247c16d1545 0x170e37d870309ae)) (q (w 0x440be81e70511 0xbec505417d8432 0xf14261850683cf 0x11dc1f4846a8513) (w 0xbee07484c70282 0x7ae0f981eb0b95 0x15a300c1410db1 0x1712308c481090a)))))) (q (q (q (q (q (w 0x1c12345c58796 0x14352424794e6 0x189626d82828c27 0x1bf447584ad067d) (w 0x189e2618474867f 0x19b4276462986ce 0x129c23a46418c3a 0x4414d80e48cdb)) (q (w 0xd9c1b4836309b6 0x6c28e80790ae2 0x1e629085648037 0x154c1be89cd0d39) (w 0xda4291857081cb 0x148c21c80ea8a47 0xd8c2bb452381c6 0x178c48180c08acb))) (q (q (w 0x240c03045718be2 0xbaa2bbc5f1041a 0x249c0fc858709fe 0xdaa175c4810c22) (w 0x5c21c872b00a6 0xeb4518850686d7 0x1cac0d980fd052a 0xf1400b82190872)) (q (w 0xc3618681aa81fb 0x16a41e5804f128d 0x8e2027c32d08b2 0x15a21d6c3710b12) (w 0x19c437386bf0cba 0x158c2d5891d0cb2 0x11ca21cc1c107a2 0x84a13ac5d504ea)))) (q (q (q (w 0x47c03e44ff82fe 0x3c6078809480fb 0x84a08fc36100c1 0xf84060821382e2) (w 0x11341d8822c8b0f 0xec61878056845b 0x2172226c559107d 0x189a2c4c9110d16)) (q (w 0x12b443345a986ca 0x189e27685e38952 0x2172337c4510839 0x19ce39d861d095a) (w 0x17921d7c3af0b61 0xbdc01845b188a2 0x3a42d142f7881e 0xd8c01885238a46))) (q (q (w 0x16602c859a8cef 0x166e550808912dd 0x4233cc3e908e9 0xf3c058468b898e) (w 0x1a761f488a08d1f 0x107a0dec1bd0099 0x11da352c3e90982 0xcda360c0e9098e)) (q (w 0xa744b843378a3e 0x141628287508d9b 0xaa648d82a90919 0x22ac4e780a703e9) (w 0x31427846e98dfa 0x156405982d9046a 0x1a5401f8207040a 0x7f450786bd1346))))) (q (q (q (q (w 0x23bc22083cf0236 0xfe47581d90006 0x2ce1ba86f710cd 0xa62ea82b70051) (w 0x76451482f10765 0x1b3c00783f508e2 0x23bc35d88eb073a 0x1bfc37e8707022a)) (q (w 0x16da062c4ad07a2 0x1b343a38a430206 0x246c2f7829d0416 0x29ac0df899483fb) (w 0x125c2b4429d8962 0xb661f3834c856f 0x12dc37986890c45 0xe7618c85ae85e3))) (q (q (w 0x1ba21d9c0b700c9 0x9e224bc65f094e 0x1a4c42e4279947e 0x2c2278c8190fd6) (w 0x2c61e788eb12ca 0x922b4c3e10b61 0x25dc12345af87a2 0x8d4021813a8b63)) (q (w 0x10e4f484ed09de 0xb9a09dc0cd0735 0x1234394423589b6 0xa9e153858b0e8e) (w 0xb9e0a082c505d1 0x20c2246c4b70611 0x1da276c81d0cbe 0x145c21c458b8cfa)))) (q (q (q (w 0x126a21cc155003a 0x11ea151c2a30f2a 0x246c038810d071e 0x82412d82a30552) (w 0x1fc1aa854680e3 0x2884238811509c2 0x1aec1e8802f069e 0x164c0ec89110dfe)) (q (w 0x17dc37e88eb0c3a 0x12bc058402f895a 0xde203fc861103a 0x1cc0fe40b18872) (w 0x12b4288856c821b 0x201c3fb87fd0ff2 0x190c2ad8803101a 0x43403985ef054e))) (q (q (w 0x12a4333411580e2 0x1fe43ff87dd0a22 0x1b542ad8803100e 0x186c0d3872f06ea) (w 0xa9c039810d022a 0x4562f780710c86 0x34010816b0295 0x11cc1aa80db01b2)) (q (w 0xd4c06b865d08e2 0x19642ca85930d7e 0x126411c83ad0ce2 0xa9c08683d1095a) (w 0x1c41b8891d0bde 0x7041d58643079a 0x11b41bc8233022a 0x4442c54021822a))))))) (q (q (q (q (q (q (w 0xed40d3813307a2 0x704038846d0042 0x863a18073022a 0x136c008814105c9) (w 0x8618f802080e3 0x16d4173853d0e79 0x7ec0bc80a104c2 0x2860fd88f280e7)) (q (w 0x184206bc0211409 0x36607482fb145e 0x50c42782890d15 0x1b40f980570c22) (w 0x14741e5871d0e82 0xa5411a406d8b3a 0x436010865481b7 0x1a7208ac5590fc5))) (q (q (w 0x1bb42cf41338982 0x841f8414b8556 0x23ac08d821683fb 0x85e2fb86fd0006) (w 0x148a11ac021080d 0x1fb2071c0e30eda 0x92c41042618892 0x6a14ac021106a)) (q (w 0x18ac2bd801b8b3a 0x17b431542a38c0a 0x275c3478864854f 0x224447589650ece) (w 0x282154c02110f6 0x185c4c440a18076 0x2842cf42fb8576 0xc8429d431f8556)))) (q (q (q (w 0x1c740f98010869f 0x298401c86d90656 0x1674480435388be 0x101e2bd81d107e3) (w 0x36e1e2814301b5 0xd4c1e580cf0f6d 0x239422a82d8819f 0x76402c42d9883a)) (q (w 0x12dc39d80930236 0x16600188eb07ae 0x74208dc4070c09 0x1722072c57b01ca) (w 0xe2c1e184a10d06 0xd3420686d9093e 0x23940ae851507ce 0xf842f6823d0c8e))) (q (q (w 0x17da0aec4550042 0x6c0e8434d8a8a 0x5dc2d943c58af6 0x191c19688e50a2a) (w 0x16944804177883a 0x1b640a0860e87cf 0x1edc0e681c70b9a 0x117c1e58353019e)) (q (w 0x16d453085a2838f 0x114c35241cd88be 0x16cc1b3847c86a7 0x38c14181e509b6) (w 0x121c2c286768507 0x54448c81cc8873 0x11c62c08784839b 0x202a23dc0211069))))) (q (q (q (q (w 0x842c6449b8042 0x129601084a48943 0x211a254c02110c9 0x8444844e18042) (w 0x14f6010887a8a47 0x1fca2a2c02110ad 0x8416445478042 0x15b601088208593)) (q (w 0x1a0a2c5c0210ecd 0x8452e458d8042 0x183e01089d68bdf 0x222230bc0210c31) (w 0x8424146198042 0x186e01087448907 0x1462076c02101d9 0x7ec07240218042))) (q (q (w 0x190e3b689008a33 0x194a0aec15d02ed 0x1cc20bbc2691356 0x1db2134c379003a) (w 0x7ec48085cd01b6 0xaec2fe40db8b3a 0x1ac2d082ce8bfb 0xf340e385ac859f)) (q (w 0x122c24380568cab 0xd9c10c86248cb3 0x866071847d06d2 0x11dc02883810949) (w 0x136c00880e908fa 0x1d2028c39907d2 0x18fc256833f0002 0x142000c707127e)))) (q (q (q (w 0x136c0be806709ae 0x1420bec3990b86 0xba2028c5970b66 0x1422174c28912ee) (w 0x5041e584cd08b2 0xcb42228946867f 0x20a21c0c3cb08b2 0xbf617e873b1146)) (q (w 0x29c2184c0af0611 0xc96192832912ee 0xace25e82b30c41 0xca636086290021) (w 0x204a222c0a70b7d 0x1d3225ec81501c2 0x16cc16844cd92ba 0x115410482cd064a))) (q (q (w 0x127c1d383468a13 0xc4446c82d1017a 0x82403283250a12 0x2168c5bb08aa) (w 0x153443a87ed089e 0xb46168864c874f 0xecc2f884871421 0x127e16885bb0767)) (q (w 0x1fb41d3844f09ed 0x127c2a6888510ea 0xb4611a864d05a2 0xf2c02a82650bfd) (w 0x28c2f885bb0a96 0xb461f082d108a6 0x19942e5860d0325 0x124403d87730282)))))) (q (q (q (q (q (w 0x2a7c31c81ef0792 0x99c22983e10be2 0x1edc1d841ef83f6 0x18520b2c16502c2) (w 0x15403d831503d6 0x28c2f882450682 0x1e4c12d83e108a6 0x12440b189f083d7)) (q (w 0x1324332832f062a 0x7c40f589770586 0xf8422980a30be2 0x7ae168864c82c7) (w 0x1942161c367076d 0x175437a81d503ae 0x1a5425983f50c3e 0x198c296852f0a52))) (q (q (w 0x24d44f481490c92 0x214454c827f142a 0x1c242a6882f10ea 0x23ac37f891f11de) (w 0x17dc38386cf0dfa 0x1c1c49f873903d6 0x7ac02589e10bee 0x1a920ebc23503ab)) (q (w 0xfa422c81f102f6 0x15ec14381d082f7 0x1e4c12d82e703e3 0x10ac04c809a84ff) (w 0x26622483d114a2 0xcfc1bf86150849 0x16ec1668459064a 0x26e12d82090c9a)))) (q (q (q (w 0x12fa0ebc1eb03ae 0x1744528411d823a 0x24c408e42878c12 0x23ac45585571496) (w 0x20bc40d82af03fe 0x9861308850823b 0x47454c80990101 0x1bfc37e88ef123e)) (q (w 0x20bc42882610bee 0x7ac208854d0eb6 0x27840ea84e903ae 0x161435b4081846a) (w 0xacc0ec85c90bf2 0x247c475858f1532 0x1bf431f87c101f2 0x70c43a89d50dfe))) (q (q (w 0xdbc3f684610a96 0x7ec03283c700aa 0x217c1f1864d0b76 0x96c10487950be2) (w 0x70c00088748133 0x1543f684610a96 0x19342dd80650b0e 0x8242f887950132)) (q (w 0x1e5a04cc85f04b6 0xbac283884f0282 0x1654253887f0f26 0x85c0de86210c3e) (w 0x24c54c8a150d5a 0x1bf443a891f11d6 0x38421783cf0dfe 0x264428804d03a6))))) (q (q (q (q (w 0x15343ad888510be 0x13612d80810a62 0xc12049c45f00b9 0x22b40f0409988be) (w 0x217c3f680e18386 0x2042a6882f1036 0x13611a89e1009a 0x2061c8811f081d)) (q (w 0x12141a0828912ed 0x14e12d80530286 0x1cba07cc5050e99 0x29244f3411d834e) (w 0x7bc26588bb0322 0x28c0c7803b02ca 0x10a408e84f902a6 0xa3c305411d84ce))) (q (q (w 0x193408e8710823f 0x13400c854d10fe 0x206c0ff82ee823b 0x14dc2a6882f10a2) (w 0x7441da811d0c9a 0x8d402680190cf6 0x4764bd841c809b 0x146c0b381c5044d)) (q (w 0x17c412e840309be 0x59e104825b03ba 0xf1c2bd80b503a1 0x59c1458927116a) (w 0x280a05ac11d0e5e 0xe2c38a830100b6 0x2dc28681d1081a 0x115433782d9054e)))) (q (q (q (w 0x17c420e85ed07c2 0xc640cc841280b7 0x18744ce878f0b1e 0x1f8451f880f1052) (w 0xae43f34199906e 0x70e3fa87eb0fbe 0x292c32489310d29 0x24d40a48a15055e)) (q (w 0x217440a86371532 0x23ac37f891f10ce 0x1cbc2fb86fd1156 0x13b416a86d4838b) (w 0x28540ec81370b26 0x105454c805f0292 0x247c19e88231032 0x6640e186cf0dfe))) (q (q (w 0x1bf447588ab0006 0x17dc383893f0e72 0x13405a805b0e5e 0x3841b9862a80bf) (w 0x6640e181c500be 0x22ac001893f0e72 0x1bf4383891f11d6 0x16c39785f70dfe)) (q (w 0x124a02fc04d016a 0x146c2af83270066 0x96c0ee851d0aa6 0x4de31580b58412) (w 0x21c2fb86ff123e 0x7561f4849683a7 0x13402585ed0a15 0x12f440c41d780be))))))))) (q (q (q (q (q (q (q (q (w 0xdd426c40e181c2 0x714070882310b2 0x6640e185f70dfe 0xc49f873903ae) (w 0x1bf438388eb1156 0x17c0e9804b0bee 0x640e8405f809a 0x17c0d3872f069a)) (q (w 0x71c01a815080bf 0xe04027861481c3 0x16744da85c4809f 0x16d430080408333) (w 0x504263846a838b 0x441c68348838f 0x16340f981f900ae 0x74e36c86570e3a))) (q (q (w 0x1bfc48f81990c55 0x17c07080870bee 0x19c237405f809a 0x584046406780d6) (w 0x121c1c8406b87de 0x1941ae8311077e 0xb2a046c209032e 0x14742f8875d140e)) (q (w 0x190a0b0c3e90b3a 0x2e40738095013e 0x154c503895b041a 0x167428e859700f2) (w 0xd4480409587d2 0x1fea0ccc59d01cf 0x75e026805f07e2 0x441f5809f01bd)))) (q (q (q (w 0xe6403c8a07045e 0x1db42ce851d0b2e 0x13402f81d70ff6 0x1340cc87fa80f3) (w 0x2741a640df80be 0x1e40eb857b01be 0xe94026407980be 0x22d42e38436813b)) (q (w 0x2740fb828b0442 0x1e40e8805f0076 0x2760fd82670be2 0x63c45a828b0249) (w 0xd403c81d1013a 0x17c3fd804d00be 0x17c223850a813b 0x90a02fc09d00f2))) (q (q (w 0xb140c0407992ea 0x824124890d084e 0xd41f3409d84b6 0xe6439f824681bf) (w 0x2ca0c0c25b0412 0x10c2059c2ad0c42 0x96c04681d78956 0x183a046c3e30be2)) (q (w 0x8432f84a70c8e 0x236291808d0ada 0x10c2067c151019d 0x5d425584ff0182) (w 0x5d62f8825b023a 0x5d42b680210cbd 0x33c29e808d095a 0x17c291847b009a))))) (q (q (q (q (w 0x17c412d81d68043 0x8401a80d6811b 0x272010c05f009a 0x432067c9450b66) (w 0x33a010c05f0042 0xfbc0c082f9005a 0x82412d802d83ba 0x253c3b4803e819f)) (q (w 0x186406784a90c1e 0x148c2c58231016a 0xaa201fc8eb0a7a 0x1b3c01f856d03aa) (w 0x17dc37f86fd0e0e 0xfe2a285230096 0x7fc2b6807303f9 0x4cc30c84a9117e))) (q (q (w 0xfe2a2803f00da 0x144435d82750d79 0x23d406286ff1222 0x14f422084ad0bee) (w 0x1cc06b413387a2 0x13c0de84a880e7 0xfc09980730bde 0x1514291847b009a)) (q (w 0x17c086805f0042 0x43416b81fc8043 0xf5c0d384a8807f 0xfac20f4073876a) (w 0x151a099c32d0d4e 0x78c09984a9087a 0x156c2fb849b0852 0x169403986bd0dfe)))) (q (q (q (w 0x7fc08680190c32 0x134010803f0ada 0xd1a010c05f08f6 0xfe03283c70622) (w 0xb0a026c5f50041 0x184c16e405f8b42 0x268c1fa80cd0606 0x175410382050eae)) (q (w 0xddc5508a6a80e7 0xedc2c6838306ca 0x33602f81fb0b92 0x9cc0d183d30cb5) (w 0x14ec43f88510ad6 0xbb40b486970642 0x174c12282f30d3e 0x187c15682b10d66))) (q (q (w 0x1b6c4758411126a 0x115c4f084cd0dc2 0x40433d862b0e2a 0x4cc387862a8267) (w 0xf0c02f80cd0b1e 0x109c05e80110726 0x93c1f485090b66 0xc9419e8209059a)) (q (w 0xfe22a803e817b 0xab4277813505c9 0x1b3c4f08911095a 0x1db430282a10e32) (w 0x16842e440cd8af6 0x1c24941338786 0x15ec0c480cc800f 0xbbc2c840cd8266)))))) (q (q (q (q (q (w 0x24442a084ad04ea 0x1c3c475869113c2 0x33433d81d10c56 0xc9405e803f0202) (w 0xb3400381fb049e 0x14c401085bb0412 0x95c3f5403f809a 0xfc326404d9006)) (q (w 0x34c12a8418807f 0x206412a87ea817b 0x5d605e8020819b 0xd842c1403f807e) (w 0xc4420785770313 0x17c41048065090e 0x62403041bd8b0e 0x6f4111819302e2))) (q (q (w 0x17c40fd8311081e 0x82403284870b0e 0xa94109830e82e3 0x824032848702e2) (w 0x6f609a84f28313 0x11f42ec877b0af1 0x1294081861b036a 0x6d610482cd0c2e)) (q (w 0x2c2ec85e70925 0x160c01884750c06 0x249c0358213036a 0x84c2aa8492836b) (w 0xd9c0eac209059a 0x6d60c481b506d2 0x11d400584a708b9 0x19020ebc06b0062)))) (q (q (q (w 0x40c250847d094e 0x7ec0eb8617094a 0xb82081c18900d6 0xee41e18977037a) (w 0x40c0f38907068e 0x1c3c38c88eb0d9e 0x1cbc49381b50c56 0x93c0c483a103f6)) (q (w 0x752081c03f0042 0x64a0dac213050a 0x4cc0da41bd8a06 0x6d602a81fb0b0a) (w 0x1b3c4c280ff0b21 0x1c6422b80ab11d6 0x12bc31587150e1e 0x3fc1b181b481ff))) (q (q (w 0x6241d081030f32 0x16ec01f8021049e 0x3fe326810113c2 0x1b3c363813508c5) (w 0x19cc3af87270516 0x4cc4bb85c90b1e 0x1622081c1fb0eda 0x2a34390869104ea)) (q (w 0x18f42a086eb0e1e 0x40c33d81d10c56 0x1e642dd83d7078e 0x1e5401f80ff0bc6) (w 0x8240328021049e 0x31c528870a8207 0x34c22b80ab0de6 0x40c2b980750f32))))) (q (q (q (q (w 0x1cbc01081010bc6 0x19344f0803f01fe 0xdfc1de403f82ea 0x3fe175862881a7) (w 0x4061bb808908ed 0x40e30182df1219 0x14c080835d08e9 0xfc0b1809a8267)) (q (w 0x19943a484088137 0x114c23f83531522 0x4d61f484c10be2 0x5c0a080d10bfd) (w 0x64c16d818508ca 0x114c051816503de 0x1f92051c1fb07c2 0x2a42068c81304aa))) (q (q (w 0x2a1c25382ad0212 0x5440f8858f130e 0x7ec1e585b5067e 0x93c04d82910b76) (w 0x1fd204dc03f0042 0x19320b2c80d04ae 0x5c42dd409b8136 0x25da0c2c021049e)) (q (w 0x14c54f81010986 0x23ac336861c8203 0x1ac14586070e1e 0x25dc26181328313) (w 0x4041c181890c72 0x16d42c7815100d6 0x6241f681088313 0x16ec2da81510b1e)))) (q (q (q (w 0x93c0fd827f030a 0x61601f89e10042 0x153442f84b7130d 0x9fc2dd871d0b1e) (w 0xfc0c289e103f6 0x5c2ff403f8136 0x117c0a8809900f6 0x5e23f83e30be2)) (q (w 0x10416d81ed0625 0x16f203dc927153e 0x1f3c077850100ce 0x16d422f81cd00f6) (w 0x2f2033c1fb0796 0x1a2a01fc021007e 0xc443dd409b8986 0x117c04c84090816))) (q (q (w 0x2f62f8847f07c6 0x11e201fc03f0c99 0x2c0948a6b052e 0x40a009c5f10026) (w 0x441ae847913e6 0xba427d80130a4e 0x58c2f881fb05ce 0x194248805d0b0e)) (q (w 0xfc11a40138412 0x126c12b8546807f 0x284255818080bb 0x3be127811d07c2) (w 0x33a050c2f90141 0x138c3fe8097028a 0x120c1f581810ab6 0x21c19685ed093a))))))) (q (q (q (q (q (q (w 0xfc050824f01de 0xfc05087fb0042 0x3be10485b0819f 0x8405080cf00b9) (w 0x30404640cf807e 0x17ec127808d89fe 0x40e01f80cf0042 0x1bc41b688bd066d)) (q (w 0x5e44c081fb032e 0x7a43fe411d8412 0x124c05580a70ab6 0x47409b832b0e2a) (w 0x1341d080390ff6 0xfc067811d0042 0x33c08e80d70206 0x33c08e8165007e))) (q (q (w 0xd6a067c03f0042 0x42c05d83410bb2 0x1dfc1f5809d00f2 0x3bc2d383350992) (w 0x1e610481630142 0xcc185832704c5 0x1a416284930682 0x1fec019c0b503a6)) (q (w 0x1e408e84ff0072 0xfc010824f019e 0x163404b80f0813b 0x134c50385c9028a) (w 0xfac03485a70786 0x1a6a05dc5ed03a2 0x2944a440cf8db2 0x5144c380970b1e)))) (q (q (q (w 0x74405d80cf09ae 0x29625385ed065a 0x2ee2b682550a8d 0x2961f580a503e9) (w 0x26e4482818d09a9 0x146c45e80bf0bb2 0x2072034c1fb00d2 0x1b9c465808f0f4e)) (q (w 0x1c5c1a8822b0cfe 0x18240d5818d0e2a 0xa2c0b4830b1386 0x237c2c783a90cd6) (w 0x145450381070d8e 0x33c09780b90246 0x7ec05280a700d2 0x2ec12783d507d6))) (q (q (w 0x8406885ed065a 0x23e253898680d3 0x1b9c465854110ed 0x6ac38b835106c2) (w 0xea4145830b0c12 0x7d409181070d8e 0x269c2c78063011e 0x178410689490732)) (q (w 0x5740e8804b00d2 0xfac0fd832d0bda 0xfc148824f07aa 0x1a6010809d0176) (w 0x23e2d383c10b91 0x44c1c38345081d 0xfac50385c900c2 0x1792047c08f0be2))))) (q (q (q (q (w 0x7ec032808f0a7e 0x29601a85f107d6 0x109c03181270d8d 0x86c1cc83330022) (w 0xfac05285e1041a 0x4bc09186c680c7 0x18c052821b0122 0x51409685ea80c7)) (q (w 0x108c2d9833312b6 0x83c21b83eb03ea 0xbbc55388248123 0x107c28685b30ab2) (w 0x1d4a052c3350732 0x2e61f580b90a2a 0x2e421189af0121 0x83c06880a50022))) (q (q (w 0x23fc1ca819b00c6 0x7ec034803b01ca 0xfc12783d507d6 0x1a6010809d0176) (w 0x1b642c681cb07c9 0x17342e786150b3a 0xec0c883950336 0x93c0fd8069009e)) (q (w 0x274129803f0042 0x121c04040698042 0xc442e4858f0a82 0x20606085f1078e) (w 0x74404089270249 0xf540fd803505aa 0x15c09f80408103 0xe540fb832b0022)))) (q (q (q (w 0x2460fd837d124e 0x1724112809f0ed9 0x150c3588343031a 0xdf4493851d07aa) (w 0xc9c2a9409f83f6 0x2052048c091013e 0x144412a80730c8a 0x3e413c807f0386)) (q (w 0x115c05588eb0d9e 0x18ac38a870f0e32 0x344148872f03a2 0x8404e80cd0176) (w 0x1cc2ce809080e7 0x2ec06680810742 0x84127833d0522 0x1ce01f8069013a))) (q (q (w 0x1fe1c3838508cd 0x102a048c13d05f9 0x19402b821d0916 0x121c18740578be2) (w 0x39c2c7854100ae 0x15e0b9819903a2 0x70c04fc2551021 0x2ac47582790ab2)) (q (w 0x8414887150e1e 0x7dc0cd80570236 0xa44066803b054a 0x1a404e8073021a) (w 0x8412783d503f6 0x2440e34073807e 0xe3c2c786d90c0e 0x16d4070828b124e)))))) (q (q (q (q (q (w 0x24620381c502a2 0xe3c0a0823b1445 0x173c36c807b006a 0x24401d81910b9a) (w 0x7ec03982910176 0x1a404e803f0042 0x2741298020807f 0x129c310403f807e)) (q (w 0x11442ed806480d3 0x17c422a80b7047a 0xfa039c32d0c5e 0x37c0ba80918a6e) (w 0xe241bb409d807e 0xf9c2d280970b1a 0x153422b84d114a2 0x640fd862b0e2a))) (q (q (w 0x2ec04e80d10096 0x84048803f076a 0x153c04f87e2813b 0x2442dc815309a2) (w 0x24601f809d0042 0x1c54055825f11a1 0x29c00c84350c56 0x17402683b512aa)) (q (w 0x84048803f04a6 0x2440108253099e 0x82c1414021807e 0x295201fc3e90526) (w 0x7ec14989130582 0xaa44c4856c809b 0x84149803f01c6 0x15ec387860480bb)))) (q (q (q (w 0x82c0dc83f1004a 0x961e880210526 0x149414d85850ac9 0x24607181b3092a) (w 0x1e1a04ec4c10cf1 0xfbc018832906c6 0x184410580e30122 0x82c1f185e48123)) (q (w 0x17c417b409f8be2 0x17c40df865907c6 0x82c21c8064814b 0x45a053c3e30042) (w 0xb8a05bc5f10376 0x262400580270316 0x99c2ee82930576 0x6c436840278042))) (q (q (w 0x1db416740b9857a 0x1040fd80710286 0x229425380b280e3 0x1ac07182191312) (w 0x8422582670526 0x217425b887c8167 0x3dc11640bb89e2 0x10e4071829b0bd2)) (q (w 0x2fe2f8820b07c6 0x16e397805b086d 0x17c41f083310841 0xa4c1d240cf8a3a) (w 0x3ac05240d18042 0x27c2b483310a3e 0x2961f085f10416 0x2fa059c03f0165))))) (q (q (q (q (w 0xdaa053c021014e 0x1edc22f80990656 0x2fe28e859d150a 0xebc0ab821f0421) (w 0x10840d9817f09fe 0x8410580cf0a3a 0x11d4087807e819f 0xd841c882ff061a)) (q (w 0x121c1878577080a 0x1e2c03280b70806 0x17c4105829304ce 0x26d400d407f87c6) (w 0x3dc112401b8042 0x26242fe825b0112 0x26c23b40b78042 0xdaa06bc20b03ca))) (q (q (w 0xafc06c40df81fa 0x1774191811681b3 0x3962f881cf0f16 0x16a426d40e78042) (w 0x35c3c5863901d6 0x35e14983e308fe 0x82c07181ad0121 0xa4c133807081e3)) (q (w 0x3ac2db40718172 0xf542ec851f1296 0xa4c105826700a2 0x24414c80f080a3) (w 0x121c1b084748123 0x278415680688173 0x48400a86c70172 0x1774149899509d6)))) (q (q (q (w 0x9c27b86fd11d6 0x45c03082650e5e 0x152c0268065078e 0x1e540dd878b0182) (w 0x17c42dd820b04ce 0x5632680e70042 0x9e509852d0c09 0x13dc37f88ef123e)) (q (w 0x1c2c149803f05f6 0x8432680710096 0x2432030c235002a 0xa4c15d89890016) (w 0xdec01e40698042 0x247c4cb86090c0a 0x1a427b86ff11de 0x1c402580610f32))) (q (q (w 0x1c2c326802104da 0x13da01ec235002a 0x54025862b1242 0xaec31c4015846a) (w 0x2782030c0210526 0x18e42c782ad150e 0x74403080150e3a 0xa4c11a85bb007a)) (q (w 0x5632681fb0042 0x8400a81530099 0x4200ac5bb0c9a 0x9c048403d81a6) (w 0x1bfc48f88ef0042 0x34400a40278bee 0x247c00d801480c3 0x2cc010401b8dfe)))))))) (q (q (q (q (q (q (q (w 0x8a404485b68167 0x84149820b1296 0x4407488a48113 0x176428d859709b6) (w 0x2ac47580b30112 0xf1430287150e1e 0x8400a826700c2 0x1bf400180ba8167)) (q (w 0x1812000c5f70002 0x3c5288609003e 0x12b4355870f0d92 0x17b400080cd0b5e) (w 0x84105826d0372 0x332001c3d1002a 0x142c38782910b5e 0x71405980030c56))) (q (q (w 0x198414980870416 0x8400a824b00c2 0x17cc17f843a8007 0x1db418b856f0186) (w 0xfc410c88a50bd2 0x82c28e803f01c6 0x23fc1ea824b0526 0x1ac01080150076)) (q (w 0x724392400f84ce 0x3ac36885d90db2 0x26540db808909d6 0x84149820b001e) (w 0x7dc00a839507aa 0x7ec133803b0336 0x36c012844c801f 0xb4a00fc0150042)))) (q (q (q (w 0x7c285811504aa 0x19841258003001e 0x5403080870042 0xe00a802105ea) (w 0x94c05f872f0001 0xe401080cf014e 0x1fec00a85ed0c5a 0x400d401f8006)) (q (w 0x1a412980270bee 0x21c3fd85ed0c5a 0xc00f89dd002a 0x94c02d850a8003) (w 0x8414980e102ce 0x400187fb002a 0x8414980b68037 0x7c129850a803f))) (q (q (w 0x6c00a80870002 0x5401082f50006 0xaa402e80508003 0x21c0e280ed0dfa) (w 0x92c030800f0a8a 0x413681fd052a 0x8400a82f50526 0x3b401780c48007)) (q (w 0x21c27081c50a7a 0x1842ac82550a8a 0x9b40fe82950496 0x148c14985470b16) (w 0x4010801505ea 0xe16480018006 0x5c2007c0011239 0x139c00083f704b6))))) (q (q (q (q (w 0xd3a00ac00102aa 0x18ec17681690d32 0xac436e85d3119e 0x2a1c38a84b5055a) (w 0x16ac00e862b0e62 0xe4c1e1805f06f2 0xc9416685b3000e 0x55428782330822)) (q (w 0xcf412d82090756 0x245a00dc0010006 0x19c4310824104de 0x4441e781a500ea) (w 0x12c0d4801b04e2 0x7040aa850f0466 0x400780030756 0x5411c815507ee))) (q (q (w 0x40aa84e70002 0x5541d983f6802b 0x2bc12c401b8002 0x1a1c0b7839b0f4e) (w 0x2854331864f0c62 0x19fc48f81491532 0x1224391872107b6 0x12408882b907b2)) (q (w 0x5540c3801b04e2 0xdc411c83ab0466 0x3c00080150932 0x40aa84e70006) (w 0x285454c86628037 0xc0a48003001e 0xff418382dc803f 0xe6c3d380c70192)))) (q (q (q (w 0x1c6422b867f0d9e 0x194c354801f0e2a 0x187c2cc85390c76 0x86157893504ee) (w 0xff40b7813b05b9 0x11429686f50d52 0x18140a48a99003e 0x19c448f86cf142a)) (q (w 0x1c8439384570cfe 0x6a402580210e46 0xeac0e0850f067a 0x105c0008003001e) (w 0x541b884990036 0x40aa82330472 0x9f42a7824c802b 0x188401b83930e46))) (q (q (w 0x1b1c25382ad09b6 0x7427581050172 0x10e42bb83790b56 0x1774032822902b2) (w 0x554287823304ce 0x17c41f982930416 0x139c000801507c6 0x22ca00dc00102aa)) (q (w 0xab43738281033a 0x74315872d0e2e 0x82c0aa83790b56 0x9c200fc0010006) (w 0x38c01f88a512be 0x7e0008293003e 0x247c138803f0c55 0x70400f8721034a)))))) (q (q (q (q (q (w 0x5541d580150036 0x3c00080030466 0x4c05e86c2802b 0x2641fb401384b6) (w 0xf8c2f881550eba 0x6e000801508fe 0x425388e10aa1 0xaac00b83cc803f)) (q (w 0x1c8c33f854f091e 0x6c1bc801f0d02 0x8e400983710932 0x6a423f823302aa) (w 0x400a813504e2 0x4c06b84e68027 0x4e000801502aa 0x5e000817b07ed))) (q (q (w 0x19ac01584fd068d 0xddc04588c90082 0x12043088109008e 0x7ec173879300a6) (w 0x6e0a885b504b6 0x1ac04d81330021 0x4612d81fb05ce 0x44293800b0061)) (q (w 0x54400d81010706 0x1ac00b854f0556 0x554273800104b6 0x2e0008013002a) (w 0x11dc1b484b10671 0xfa4260809d01fe 0xaaa008c26705d6 0x168c09585b50636)))) (q (q (q (w 0x6a422581c7015e 0xbac0088271079e 0x70400a81550a1e 0x2c24c83710026) (w 0x1ea008c00104ce 0x13042da8a910902 0x2c00a815507ee 0xd5c29940178002)) (q (w 0x1ae433a869f02be 0x67c0d181a10976 0xadc39985670da6 0xf3c3728723098a) (w 0x7400b827108d2 0x61c00883790b56 0x4c0e081550a1e 0x2c1b882af0932))) (q (q (w 0x139c00082330472 0xdda005c00102aa 0xe8c2cd84750902 0x26c2a782ab02a2) (w 0x76c0a1806b09b6 0x99c0fd80410c72 0x244149820b02aa 0x4c00584e70002)) (q (w 0x2e0008155002a 0xd7c2ba84f50379 0x7ec16680070b42 0x1942c2805504ce) (w 0x234c31340118412 0x1a8c35983bb129e 0x81418e86310c66 0x19c446e80830866))))) (q (q (q (q (w 0xf5c2e080ad0156 0x12b428782710092 0xc00782330756 0x9a411940138002) (w 0x4a00ac0010006 0x824008806506de 0x177a008c0010472 0x8fc12c80c90196)) (q (w 0x1a14318816f0f3a 0x285454c84710cc6 0x19fc48f86eb0292 0xf7c1ee87230e42) (w 0x126424482af0ec2 0x5540c3801106e2 0xeac11984ad002a 0x3c00082390016))) (q (q (w 0x40aa84e70006 0x10fc22b85c08023 0x5e001800f0d5e 0x1c221839306b1) (w 0x1416685810d42 0x81c10283030046 0x4c09c8a511426 0x2140d484570ce2)) (q (w 0x12b4287804b0b82 0xeac0e0820907a2 0x400780030466 0x7041e8848909ce) (w 0x158c0aa82390022 0xeac11984ad002a 0x1702003c0010016 0x139a008c4e50156)))) (q (q (q (w 0xfea009c00101ca 0x18242c0819501f6 0x1aac38786050292 0x4c0e083d10b5e) (w 0x1c136820b0526 0x5541d584ad002a 0x3c000800b0466 0x99c05140078006)) (q (w 0x1c0aa84e702c6 0x24c1fb40138002 0x19c0c740158002 0x554287801500ee) (w 0x9c425b83d7000e 0x400582330026 0xf41fb4013829a 0x99c10482e7059a))) (q (q (w 0xfda00ac00103f6 0x143c1d6858f0b6a 0x1b5a00dc00107a2 0x40e082ab088e) (w 0x2a441c7807a803f 0x129c00f85b502a2 0x8cc00a84990036 0x5600081c107a2)) (q (w 0x182c08f828d0c95 0x1aac38780051346 0x2c43b18207040a 0x163c2d184b906f2) (w 0x9fc17385b50896 0x12dc37c801b0556 0x99c0fd801504e2 0x1c0aa850f0466))))))) (w 0x4c0e083d10472 0x400780030016 0x16000815509ce 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121),(1,124),(2,17047535802),(3,17047535840),(4,8818611144054810575008),(5,17047535706),(6,36270652577777240387076114),(7,5),(8,2576175533993392318350797975003140),(11,572010485097603145),(12,2089195),(14,1053968765165699183),(20,119998431779085568228876292),(22,69823399088021222400082010),(25,69823768022902696590983304),(26,130307631784105),(28,1376393),(29,1638537),(32,12617851040),(33,63477776521376308217142503352813469720),(36,15034138713),(37,15034122329),(38,140202766459049),(39,127008694264009),(43,314456800511481806552292478577281392943201),(44,124826276825642826216439895),(49,314458129780074605579450536303951846088866),(50,117111680024745),(54,1058472921126215770),(55,116561655300165),(56,129207717290153),(57,628943363688165660536836898985),(58,126941897095534071614472196),(59,529894558579910166581388968018),(60,1040455223410622647),(61,76775608102618264587649193),(62,12617969311018801160223),(63,71335146716912605916897370),(64,571992680866160038886880813153),(67,15503884377),(70,8523359649484408021160),(71,39549320095263714941911748960924860578),(74,1058472920454864986),(79,124259109658714),(80,127008022913193),(82,8523364153085109166170),(85,3449175),(90,129208120058039),(108,8301989699106584649818),(110,10404679761800655495186),(111,8781708648705787453531),(117,873801142919979098),(119,1040449725248503991),(122,1039908021006601602217204441092),(136,123159664590943),(140,12655038441751113818197),(142,127007955804329),(148,117660831694999),(155,1711494865484177533),(162,4612172457220829257748),(164,25502392397),(165,1058472919448346744),(167,56826413423918640950165658),(168,129757473218729),(169,140202833682601),(170,15436021862),(176,1058472920455225434),(187,117582129842010983120691230),(190,4746655843865214642852711114276954),(193,819750800968704162),(200,123709085261960),(211,2089175),(212,983064),(215,12617996332616766644249),(221,117110539133097),(224,14228062292),(226,1040455222471131305),(227,8302025742749292290138),(229,130306960302236),(233,8634116681718541041800),(239,17114603707),(251,101166680973448),(266,9002884907464316436631),(281,17046683768),(284,12483231802),(309,943338722939239514189217447961),(312,14362280022),(317,1058472920320983227),(323,63145226128561261661626083693801340932),(334,604185468489896510103296950423),(337,1711494864544178266),(338,123159866687688),(341,13422755912),(348,14093884482798926389303),(355,140203706269879),(375,4612172461069321281586),(376,63477573838431431183321995408470376535),(377,217708537167902),(378,17114652859),(388,242664660814399263680628146201),(399,127007016280184),(408,134155922456739),(413,9002965972258280210583),(421,1103505618193998025),(440,12214796342),(444,15704457322),(458,1040432680737775752),(459,1878054926387961875),(462,127004733988935),(463,314464276287901625217848778777),(466,127007888736425),(469,15033368672),(474,2089050),(478,1013428127551529110),(486,11275272232),(490,127005942423715),(500,14430134362),(507,13422755943),(508,983028967224015223863804059652),(511,17114259622),(512,242662544862056434120058617881),(515,127004935430253),(523,1638503),(534,1531333830307913796),(536,134155586912439),(538,17114521783),(545,4612172458870298001482),(546,69823731192480338929246231),(555,3449173),(557,11437247068867953737750),(566,15704457315),(582,38387010744478873810255894),(588,102266796179507),(593,27986313341),(597,1040456322788032680),(608,123710025162842),(615,17114603703),(621,13825990843),(622,127007083356328),(625,1040456320841744532),(627,11275272295),(639,1040449174016286883),(649,213861655527428),(652,8523404678332849037421),(653,127008761307337),(661,15385147555811403907122),(667,17114259625),(672,4686036005156035502171),(677,73752776990707731796426908),(696,959382731724619945),(719,11275272265),(725,15704457325),(726,13422755881),(730,130856984846505),(732,17114652897),(738,130857723240649),(747,170980635459634),(758,129208120172745),(765,15503646889),(776,123709890592858),(789,25503285373),(794,1787979085415464964),(796,12752224425),(805,1783467236833591300),(808,130869835760325128897200163),(810,1040455223276273784),(817,1747438439814627332),(819,242664660703714292890232872985),(824,231453774987314),(830,123159665344601),(831,3449143),(838,4686036004055382941758),(840,3383643),(855,1531277205727518793),(861,3416411),(866,14130629346660949876761),(871,3514721),(872,12752216234),(876,16040911006),(881,38386973832960382882734105),(883,3481963),(885,27985420396),(893,1040449724510290088),(898,1715930838233284644),(910,130856984846512),(923,13356212885382383886434),(933,1042451902129508015881413369881),(935,1067481769648562348),(944,1720444882952609847),(1101,11437260581316170539030),(1106,12752216218),(1118,127007486189734),(1130,127008760520775),(1138,1040449725718405270),(1139,12618144953603694714950),(1141,3383679),(1143,3416405),(1151,101166412513416),(1152,15973843113),(1159,8438017250203577189429330403844146),(1167,3416445),(1185,25502392427),(1193,3121493),(1194,17114259606),(1202,1720444883153903647),(1218,1720444884026662999),(1238,4685914399168258334775),(1255,11437553315291949621270),(1268,14094897809208430493775),(1289,1531273906991308868),(1290,208915598368797),(1314,17114652855),(1320,1531273906991308820),(1347,572025879535648830),(1352,1013431976714756297),(1356,208915598368813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x6ec2b8854b07ed 0x413382930be2 0x2a440e5833a8027 0x99c0a883bd0696) (w 0x1b1431140158992 0x105c00a8271096e 0x136c1b880130382 0x50c0d482ad0576)) (q (w 0x1c40208639003a 0xa4c105823302aa 0x1c00284e70002 0x1600081550016) (w 0xab437387370501 0x82c3028a870e2e 0x69c00240078006 0x14dc02480768017))) (q (q (w 0x641bc8517009a 0xed413883d702aa 0x40058111000a 0x4e000815509ce) (w 0x8e424c85d708b5 0x9440ef800106e2 0x6a41e680af02da 0x133c1b883f702a6)) (q (w 0x2c13883d70026 0x641bc8517076a 0x160008155000a 0x66c03182a500ad) (w 0xec1ca88ff03ee 0x7ec2fd83d50102 0x141d5823304ce 0x10c2005c0010006)))) (q (q (q (w 0x96c25585f107c2 0x1412d808d000a 0x128c48740138016 0xc1f0837108aa) (w 0x140b085ad0002 0x94411c82af0932 0x40d483cd06e2 0x18d428989ac802b)) (q (w 0x5ac05486630c96 0x226c0a48a99142a 0x1c8433f891f046e 0xabc25687610e46) (w 0x6e001800f04a2 0x6c00a86e304e1 0x4c1b8849904a2 0xeac11c82330352))) (q (q (w 0x2e000800b079a 0x24042e783c900f5 0x140fd85fb006a 0x195400240158016) (w 0x2e00080150016 0xcc4472851f0539 0x9ec2f880a5013e 0x1cc047401587c2)) (q (w 0x82c03281fb006a 0x19c431a81470b1e 0x1c54387869107f2 0x2594179846d0c0a) (w 0x165425686eb0e42 0xdc41d585410b26 0x9ec1bc82330b56 0x4c149801507c2))))) (q (q (q (q (w 0x400780050016 0x674368401b8006 0xf340ad816b0ca2 0xfe433886350036) (w 0x259431082f3055a 0x164c2ca87210d22 0x1bac38a870f0e36 0x5425686050a82)) (q (w 0x9ec1bc85ab08da 0xeac119800507c2 0x2c149801306e2 0x5600780030002) (w 0x2a00dc03500fd 0x7600180050546 0x5a420d839d1309 0x1c3c13580ab11d6))) (q (q (w 0xeac119801d0e2a 0x9c405780490222 0x5400d83cd04a2 0x4c1b880050016) (w 0x12400880010352 0x8cc0d4801504e2 0x3c00983710756 0x12008c0010006)) (q (w 0x141498655074a 0x2e00080110016 0x4c40bf81290429 0x10d44aa83ff04b6) (w 0x142d28537058e 0xc22008c00b0be2 0x6a413881110092 0xed40d3800106e2)))) (q (q (q (w 0xbd424c801908da 0x400880050016 0x2e00580050b72 0x96c104802d0009) (w 0x9c4088874a8023 0x6a402586cf0022 0x1409b87150e32 0x400581c10756)) (q (w 0x4002831f0006 0xe401985ac8023 0x1e408e84ff079a 0x4002825b0022) (w 0xae429587208023 0xf3c1b882390932 0x1582009c0010006 0x1b7c19e8535030e))) (q (q (w 0x1c6436789e902ee 0xdc44b283790096 0x17b4315870f11d6 0x8cc00583ab000a) (w 0xc00083b50022 0x1d8422289ce802b 0x152200dc00b000a 0x14842c780eb029e)) (q (w 0x8e4149817d000e 0xf3437d82510036 0x1c3c33f88eb002a 0x16ac236862b0e2a) (w 0xfa419685ed06f2 0x2c1da83710466 0x400881a9000a 0x2ac03a40078006)))))) (q (q (q (q (q (w 0x1c1388111035e 0xdc411981a90096 0x7041d583b50022 0x4001800f0016) (w 0x11b40ac8704800f 0x146404a819b0c0a 0x1bc002826703f6 0x4003803b0016)) (q (w 0x1c155859f0006 0x115c03a40158002 0x541388111085a 0x1c155806f087e) (w 0x8cc00581c10756 0x4001800f076a 0x1b640a08008800f 0x7dc2e785cd0c22))) (q (q (w 0x130413381fb0322 0x167c002804f0076 0x1c002804f0556 0x1d3c0e340098002) (w 0x16d40a8829f0db2 0x1b4004800b038a 0x100200ac007000a 0x36411c8499055e)) (q (w 0xe426e825103a6 0x1b42368015079a 0xdc41da8233000a 0x9c41e780070022) (w 0x6a400581c10012 0x71c36c40118002 0x6440fb85cd0c22 0x2c002826703f6)))) (q (q (q (w 0x44155803b0b3e 0x1e00080070012 0x142d580b50295 0x138c28d40098002) (w 0x96c00280a101de 0xbc427188d48023 0x44138811d11ce 0x8240438145012e)) (q (w 0x1c54055825b000a 0x704302870f11d6 0x4600180010016 0xeac1e680790239) (w 0x70400286af0aba 0x115c12d80070016 0x291411940158002 0x1c5400a82ab0022))) (q (q (w 0x2400380050c0a 0x12004c0030002 0x1aba008c00b010e 0xa1a00ac60512a6) (w 0x4c02c826d0e1e 0x115c2f682710cfa 0x12b400b80f50556 0xf4400285350756)) (q (w 0xdc400581c1000e 0x8cc2bf85810afa 0x3c00485ab0032 0x167a009c0010006) (w 0x4c2e282ab080e 0x142d5859d0af6 0x32009c0010006 0x164c475835512ca))))) (q (q (q (q (w 0x80c10084430b2a 0xbbc25685410e1e 0xde423682331286 0xf4400285ed034e) (w 0xdc400581c1000e 0x41d580130012 0x54155400d8006 0x2c0e083ab001a)) (q (w 0xc0008013000e 0x64436c85cc801b 0x7ec020803b0282 0x182c145859f000a) (w 0xaac00ac4570e2a 0x13c0378a130026 0x7040038005001a 0xc00080110016))) (q (q (w 0x1b2c3908042801b 0x1bac03e82b5035e 0x8cc34680170232 0xdc40e0800707a2) (w 0xeac00482710026 0x34005867d0222 0xbba00bc0010006 0x6417a846d0932)) (q (w 0x7040038005002e 0x400480130016 0x136c45240178006 0x11cc0c180d5117a) (w 0x1ad411c86bb01be 0x7cc0d481af073e 0x16742da871d079a 0xdc400581c107a2)))) (q (q (q (w 0x12dc00880170012 0x14003800d04e2 0x19a406e40198002 0xa423981d301e6) (w 0x1aec1cb803914a2 0x1ad424681c511de 0x6bc05786670526 0x6423681a900ee)) (q (w 0x2c0e083d1000a 0x4400b800906e2 0x1c0068271096e 0x284a004c001001e) (w 0x24155806f002a 0x4c00581c1000e 0xc0008011002e 0xc2dc82328007))) (w 0x8005002e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  intro h32 h46 h50 h52 h58 h59 h61 h64 h76 h90 h96 h114 h120 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1269 90)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457215 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4039,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1231 57),Z2154,(R (R (R Z3103 u116 116) u123 123) u128 128)⟩,⟨⟨(R u1 Z376 1),Z4155,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1476 u125 125),Z2357,Z3578⟩,⟨(R u70 Z667 70),Z1693,(R Z2482 u128 128),Z3860⟩,⟨Z942,(R u70 Z1940 70),(R u50 Z2771 50),Z3955⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4075,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u90 Z1307 90),(R Z2219 u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u90 Z457 90),(R u96 (R u90 Z1519 90) 96),Z2379,Z3665⟩,⟨(R u71 Z714 71),Z1768,(R u121 Z2529 121),Z3882⟩,⟨Z1019,(R u7 Z1978 7),(R u120 Z2835 120),Z3976⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4107,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1362,Z2235,Z3335⟩,⟨(R Z522 u76 76),(R u96 Z1564 96),Z2409,Z3739⟩,⟨(R u96 Z775 96),Z1826,Z2639,Z3909⟩,⟨(R u70 Z1091 70),(R u120 Z2040 120),(R u120 Z2889 120),Z3997⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4127,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u96 Z1406 96),Z2261,Z3422⟩,⟨Z610,(R u96 Z1634 96),Z2430,Z3801⟩,⟨(R u90 Z873 90),Z1883,(R (R u52 Z2672 52) u56 56),Z3930⟩,⟨(R u71 Z1146 71),(R u121 Z2093 121),(R u121 Z2943 121),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 (R u90 Z1246 90) 121),Z2164,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4160,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1480 u125 125),Z2361,Z3591⟩,⟨(R u70 Z674 70),Z1715,(R Z2486 u128 128),Z3864⟩,⟨Z972,(R u70 Z1947 70),(R u120 Z2793 120),Z3959⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4080,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u90 Z1318 90),Z2223,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z477,(R u90 Z1525 90),Z2383,Z3696⟩,⟨(R u71 Z723 71),Z1777,(R u52 (R u50 Z2542 50) 52),Z3895⟩,⟨Z1034,(R u71 Z1994 71),(R u120 Z2839 120),Z3981⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4112,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1372 u123 123),Z2239,Z3373⟩,⟨Z533,(R u96 Z1569 96),Z2413,Z3758⟩,⟨(R u1 Z804 1),(R Z1848 u116 116),(R (R Z2645 u116 116) u123 123),Z3915⟩,⟨(R u70 Z1100 70),(R u120 Z2051 120),(R u120 (R Z2908 u116 116) 120),Z4003⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4132,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 (R u90 Z1414 90) 96),(R Z2273 u76 76),Z3445⟩,⟨Z622,(R (R u96 Z1638 96) u128 128),Z2435,Z3823⟩,⟨Z898,Z1895,(R Z2722 u61 61),Z3936⟩,⟨(R u71 Z1153 71),(R u121 Z2102 121),(R u121 Z2975 121),(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4065,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1255 121),Z2170,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u65 Z408 65),Z4167,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1502 u26 26) u32 32),Z2366,Z3620⟩,⟨Z686,Z1730,(R u57 (R u50 Z2493 50) 57),Z3874⟩,⟨Z998,Z1952,Z2817,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4085,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1322,Z2227,Z3318⟩,⟨Z490,Z1549,Z2389,Z3712⟩,⟨(R u71 Z730 71),Z1784,(R u52 (R u50 Z2557 50) 52),Z3899⟩,⟨Z1045,(R u71 Z2002 71),Z2844,Z3987⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4117,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1383,Z2243,Z3380⟩,⟨Z552,Z1573,Z2418,Z3763⟩,⟨(R u65 Z832 65),Z1852,(R u52 (R u50 Z2651 50) 52),Z3919⟩,⟨Z1110,(R u57 Z2070 57),(R u57 Z2926 57),Z4009⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4138,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1434,(R (R Z2297 u46 46) u61 61),Z3483⟩,⟨(R Z630 u69 69),(R u1 Z1647 1),(R Z2460 u64 64),Z3835⟩,⟨Z926,(R u6 Z1909 6),(R Z2747 u125 125),Z3942⟩,⟨(R u120 Z1196 120),(R u121 Z2109 121),(R u121 (R u90 Z2982 90) 121),(R Z4029 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1261 121),(R Z2194 u59 59),(R Z3209 u125 125)⟩,⟨Z425,(R u90 Z1512 90),Z2371,Z3651⟩,⟨(R u7 Z700 7),Z1746,(R u57 Z2502 57),Z3878⟩,⟨(R Z1002 u116 116),(R u7 Z1968 7),Z2824,Z3970⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4102,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1345 u59 59),Z2231,Z3324⟩,⟨Z513,(R Z1555 u32 32),Z2396,Z3722⟩,⟨Z752,Z1795,(R u52 Z2601 52),(R Z3903 u76 76)⟩,⟨(R u6 Z1067 6),Z2011,Z2849,Z3993⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4122,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1401 u26 26) u32 32),Z2254,Z3386⟩,⟨Z596,Z1579,Z2422,Z3780⟩,⟨Z845,(R Z1875 u5 5),(R u52 (R u50 Z2661 50) 52),Z3923⟩,⟨(R u7 Z1130 7),(R u57 Z2078 57),(R u121 Z2932 121),Z4013⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4144,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1450 u61 61),(R Z2326 u125 125),Z3524⟩,⟨(R u6 Z647 6),(R u65 Z1676 65),Z2466,Z3841⟩,⟨Z933,(R u6 Z1921 6),(R Z2752 u125 125),Z3949⟩,⟨(R u120 (R u96 Z1204 96) 120),(R Z2141 u58 58),(R (R (R Z3099 u116 116) u123 123) u128 128),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4040,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u57 Z1232 57),Z2156,Z3158⟩,⟨⟨(R u1 Z379 1),Z4156,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1477 u125 125),Z2358,Z3579⟩,⟨(R u70 Z668 70),(R u50 Z1701 50),Z2483,Z3861⟩,⟨Z945,(R u70 Z1941 70),(R u120 Z2781 120),Z3956⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4076,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u90 Z1312 90),(R Z2220 u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u90 Z466 90),(R u96 (R u90 Z1520 90) 96),Z2380,Z3689⟩,⟨(R u71 Z717 71),Z1772,(R u121 Z2531 121),Z3883⟩,⟨Z1022,(R u71 Z1988 71),(R u120 Z2836 120),Z3977⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4108,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1365,Z2236,Z3337⟩,⟨(R Z525 u76 76),(R u96 Z1565 96),Z2410,Z3750⟩,⟨(R u96 Z781 96),Z1832,(R (R Z2641 u116 116) u123 123),Z3910⟩,⟨(R u70 Z1093 70),(R u120 Z2043 120),(R u120 Z2895 120),Z3998⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4129,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 Z1408 96),Z2263,Z3427⟩,⟨Z616,(R (R u96 Z1635 96) u128 128),Z2432,Z3803⟩,⟨(R u90 Z876 90),Z1886,Z2700,Z3933⟩,⟨(R u71 Z1148 71),(R u121 Z2096 121),(R u121 Z2944 121),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4046,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 (R u90 Z1249 90) 121),Z2166,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u65 Z402 65),Z4161,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1481,Z2362,Z3602⟩,⟨(R u70 Z676 70),Z1720,(R Z2487 u128 128),Z3866⟩,⟨Z978,(R u70 Z1949 70),(R u120 Z2794 120),Z3960⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4081,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u90 Z1319 90),Z2224,(R (R Z3262 u123 123) u128 128)⟩,⟨Z480,(R u90 Z1526 90),Z2384,Z3707⟩,⟨(R u71 Z726 71),Z1778,(R u50 Z2547 50),Z3896⟩,⟨Z1037,(R u71 Z1997 71),(R u120 Z2840 120),Z3982⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4113,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1373 u123 123),Z2240,Z3375⟩,⟨Z537,(R u96 Z1570 96),Z2414,Z3759⟩,⟨Z814,(R Z1849 u116 116),(R Z2646 u123 123),Z3916⟩,⟨(R u70 Z1102 70),(R u120 Z2054 120),(R (R u120 Z2909 120) u128 128),Z4004⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4134,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 Z1419 96),(R Z2274 u76 76),Z3446⟩,⟨Z625,(R (R u96 Z1639 96) u128 128),Z2444,Z3824⟩,⟨Z900,(R Z1900 u69 69),(R Z2726 u61 61),Z3937⟩,⟨(R u71 Z1155 71),(R u121 Z2104 121),(R u121 (R u90 Z2976 90) 121),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1257 121),Z2185,(R (R Z3206 u125 125) u128 128)⟩,⟨(R u65 Z411 65),(R u96 (R u90 Z1508 90) 96),Z2367,Z3632⟩,⟨(R u7 Z691 7),(R Z1742 u114 114),(R u57 (R u50 Z2496 50) 57),Z3875⟩,⟨(R Z999 u116 116),Z1958,Z2820,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4087,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1334,Z2228,Z3319⟩,⟨Z495,Z1550,Z2390,Z3716⟩,⟨(R u71 Z732 71),Z1786,(R (R u50 Z2566 50) u58 58),Z3900⟩,⟨Z1048,(R u71 Z2003 71),Z2845,Z3988⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4118,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1384,Z2250,Z3382⟩,⟨Z553,Z1575,Z2419,Z3775⟩,⟨(R u65 Z835 65),Z1860,(R u52 Z2655 52),Z3920⟩,⟨(R u7 Z1120 7),(R u57 Z2072 57),(R u57 Z2927 57),Z4010⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4139,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1439,(R (R Z2299 u46 46) u61 61),Z3486⟩,⟨(R u6 Z638 6),(R u1 Z1653 1),(R (R Z2461 u46 46) u64 64),Z3837⟩,⟨Z928,(R u6 Z1912 6),(R Z2748 u125 125),(R Z3943 u76 76)⟩,⟨(R u120 (R u96 Z1198 96) 120),Z2117,Z3052,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4071,Z35,Z35⟩,(R u90 Z1300 90),(R Z2195 u59 59),Z3211⟩,⟨Z434,(R u90 Z1513 90),Z2372,Z3656⟩,⟨(R u7 Z703 7),Z1754,(R u57 Z2506 57),Z3879⟩,⟨(R Z1003 u116 116),(R u7 Z1971 7),(R Z2829 u56 56),Z3973⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4103,(R Z189 u76 76),(R Z189 u76 76)⟩,(R Z1346 u59 59),Z2232,Z3328⟩,⟨Z516,(R u96 Z1561 96),Z2399,Z3733⟩,⟨(R Z760 u32 32),Z1798,(R Z2620 u59 59),(R Z3904 u76 76)⟩,⟨(R u6 Z1077 6),(R Z2034 u56 56),Z2850,Z3994⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4123,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u96 (R u90 Z1402 90) 96),Z2255,Z3388⟩,⟨Z599,Z1586,Z2424,Z3784⟩,⟨(R u50 Z849 50),Z1879,(R u52 (R u50 Z2662 50) 52),Z3927⟩,⟨(R u71 Z1139 71),(R u57 Z2080 57),(R u121 Z2933 121),Z4014⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4145,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1456,(R Z2327 u125 125),Z3572⟩,⟨(R u6 Z650 6),(R u65 Z1679 65),Z2468,Z3854⟩,⟨Z935,(R u6 Z1924 6),Z2753,Z3950⟩,⟨(R u120 (R u96 Z1207 96) 120),(R (R Z2142 u46 46) u58 58),(R (R (R Z3100 u116 116) u123 123) u128 128),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4042,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1234 57),Z2158,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z382 1),Z4157,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1478 u125 125),Z2359,Z3582⟩,⟨(R u70 Z670 70),(R u50 Z1707 50),(R Z2484 u128 128),Z3862⟩,⟨Z950,(R u70 Z1944 70),(R u120 Z2782 120),Z3957⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4078,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u90 Z1316 90),(R Z2221 u123 123),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R Z469 u76 76),(R u96 Z1522 96),Z2381,Z3691⟩,⟨(R u71 Z720 71),Z1774,(R u121 Z2532 121),Z3884⟩,⟨(R Z1027 u5 5),(R u71 Z1991 71),(R u120 Z2837 120),(R Z3979 u76 76)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4110,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1370 u123 123),Z2237,Z3341⟩,⟨Z528,(R u96 Z1566 96),Z2411,Z3756⟩,⟨(R Z787 u76 76),Z1836,(R (R Z2642 u116 116) u123 123),Z3911⟩,⟨(R u70 Z1095 70),(R u120 Z2045 120),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3999⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4130,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1410,Z2266,Z3437⟩,⟨Z618,(R (R u96 Z1636 96) u128 128),Z2433,Z3805⟩,⟨(R u90 Z882 90),Z1889,Z2712,Z3934⟩,⟨(R u71 Z1150 71),(R u121 Z2098 121),(R (R (R u121 Z2945 121) u123 123) u125 125),(R Z4021 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 (R u90 Z1251 90) 121),Z2167,Z3201⟩,⟨⟨(R u65 Z403 65),Z4165,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1490,Z2363,Z3610⟩,⟨(R u70 Z677 70),Z1721,Z2488,Z3868⟩,⟨Z980,(R u70 Z1950 70),(R Z2804 u114 114),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4082,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u90 Z1320 90),Z2225,(R (R Z3263 u123 123) u125 125)⟩,⟨Z481,Z1534,Z2385,Z3708⟩,⟨(R u71 Z727 71),Z1780,(R u52 (R u50 Z2553 50) 52),Z3897⟩,⟨Z1039,(R u71 Z1999 71),(R u120 Z2841 120),Z3985⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4114,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1374 u123 123),Z2241,Z3376⟩,⟨Z539,Z1571,Z2415,Z3760⟩,⟨(R u65 Z824 65),(R Z1850 u116 116),(R u52 (R u50 Z2649 50) 52),Z3917⟩,⟨(R u70 Z1103 70),Z2059,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4005⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4135,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1428,(R Z2275 u76 76),Z3469⟩,⟨(R Z627 u69 69),Z1640,(R (R Z2456 u46 46) u64 64),Z3830⟩,⟨Z907,(R Z1901 u69 69),Z2729,Z3938⟩,⟨(R u71 Z1156 71),(R u121 Z2106 121),(R u121 Z2978 121),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1258 121),(R Z2191 u59 59),(R (R Z3207 u125 125) u128 128)⟩,⟨Z417,(R u96 Z1510 96),Z2368,Z3642⟩,⟨(R u7 Z694 7),(R Z1744 u114 114),(R u57 (R u50 Z2497 50) 57),Z3876⟩,⟨(R Z1000 u116 116),(R u7 Z1965 7),Z2821,Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1339,Z2229,Z3320⟩,⟨Z500,Z1552,Z2392,Z3718⟩,⟨Z739,Z1789,Z2594,Z3901⟩,⟨(R Z1051 u69 69),(R u71 Z2004 71),Z2846,Z3991⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4120,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1385,Z2251,Z3384⟩,⟨Z580,Z1576,Z2420,Z3776⟩,⟨(R u65 Z837 65),Z1869,(R u52 Z2656 52),Z3921⟩,⟨(R u7 Z1126 7),(R u57 Z2074 57),(R u57 Z2928 57),Z4011⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4141,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1440,(R Z2323 u125 125),Z3489⟩,⟨(R u6 Z641 6),(R u65 Z1670 65),Z2462,Z3839⟩,⟨Z929,(R u6 Z1915 6),(R Z2750 u125 125),Z3945⟩,⟨(R u96 Z1200 96),(R (R Z2138 u46 46) u58 58),(R u52 Z3072 52),(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4072,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u90 Z1303 90),Z2214,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z442 u26 26),(R u90 Z1514 90),Z2374,Z3661⟩,⟨(R u7 Z704 7),Z1760,(R u121 Z2525 121),Z3880⟩,⟨Z1004,(R u7 Z1974 7),(R u120 Z2833 120),Z3974⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4104,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1347 u59 59),Z2233,Z3331⟩,⟨Z519,(R u96 Z1562 96),Z2401,Z3735⟩,⟨(R Z763 u32 32),Z1799,Z2632,Z3905⟩,⟨(R u70 Z1086 70),(R Z2035 u56 56),Z2858,Z3995⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4124,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u90 Z1403 90),Z2257,Z3390⟩,⟨(R Z601 u5 5),(R u96 Z1614 96),Z2425,Z3787⟩,⟨(R u50 Z858 50),Z1880,(R u52 (R u50 Z2663 50) 52),Z3928⟩,⟨(R u71 Z1142 71),(R u57 Z2081 57),(R u121 Z2934 121),(R Z4015 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4146,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1460,(R Z2328 u125 125),Z3574⟩,⟨(R u70 Z661 70),(R u65 Z1682 65),Z2474,Z3858⟩,⟨Z937,(R u70 Z1935 70),(R u50 Z2758 50),Z3951⟩,⟨Z1216,(R (R Z2143 u46 46) u58 58),(R (R Z3101 u123 123) u128 128),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1235 57),Z2160,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4159,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1479 u125 125),Z2360,Z3586⟩,⟨(R u70 Z673 70),(R u50 Z1710 50),(R Z2485 u128 128),Z3863⟩,⟨Z951,(R u70 Z1946 70),(R u120 Z2783 120),Z3958⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4079,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u90 Z1317 90),(R Z2222 u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z474,(R u96 Z1523 96),Z2382,Z3692⟩,⟨(R u71 Z721 71),Z1775,(R Z2537 u114 114),Z3885⟩,⟨Z1032,(R u71 Z1993 71),(R u120 Z2838 120),(R Z3980 u76 76)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4111,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1371 u123 123),Z2238,Z3372⟩,⟨Z530,(R u96 Z1567 96),Z2412,Z3757⟩,⟨Z792,(R Z1846 u116 116),(R (R Z2644 u116 116) u123 123),Z3912⟩,⟨(R u70 Z1099 70),(R u120 Z2049 120),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4000⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4131,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 (R u90 Z1412 90) 96),(R Z2272 u76 76),Z3443⟩,⟨Z619,(R (R u96 Z1637 96) u128 128),Z2434,Z3806⟩,⟨(R Z894 u114 114),Z1892,(R Z2721 u61 61),Z3935⟩,⟨(R u71 Z1152 71),(R u121 Z2100 121),(R u121 Z2973 121),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 (R u90 Z1252 90) 121),Z2168,Z3204⟩,⟨⟨(R u65 Z405 65),Z4166,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1491,Z2365,Z3613⟩,⟨(R u70 Z679 70),Z1724,(R u57 (R u50 Z2490 50) 57),Z3873⟩,⟨Z985,(R u70 Z1951 70),Z2806,Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4084,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u90 Z1321 90),Z2226,Z3317⟩,⟨Z484,Z1547,Z2388,Z3710⟩,⟨(R u71 Z729 71),Z1783,(R u52 (R u50 Z2554 50) 52),Z3898⟩,⟨Z1041,(R u71 Z2000 71),Z2843,Z3986⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4115,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1375,Z2242,Z3378⟩,⟨Z551,Z1572,Z2416,Z3762⟩,⟨(R u65 Z830 65),(R Z1851 u116 116),(R u52 (R u50 Z2650 50) 52),Z3918⟩,⟨Z1105,(R u57 Z2067 57),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4006⟩⟩,⟨⟨⟨Z315,Z4137,Z315,Z315⟩,Z1429,Z2276,Z3472⟩,⟨(R Z628 u69 69),(R u1 Z1644 1),(R (R Z2458 u46 46) u64 64),Z3833⟩,⟨Z913,Z1905,Z2736,Z3940⟩,⟨Z1163,(R u121 Z2107 121),(R u121 (R u90 Z2979 90) 121),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1260 121),(R Z2193 u59 59),(R (R Z3208 u125 125) u128 128)⟩,⟨Z421,(R u96 Z1511 96),Z2369,Z3645⟩,⟨(R u7 Z695 7),(R Z1745 u114 114),(R u57 Z2499 57),Z3877⟩,⟨(R Z1001 u116 116),(R u7 Z1967 7),Z2823,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4089,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1344 u59 59),Z2230,Z3321⟩,⟨Z512,Z1553,Z2394,Z3719⟩,⟨Z746,Z1794,(R u52 Z2600 52),Z3902⟩,⟨(R Z1053 u69 69),Z2005,Z2847,Z3992⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4121,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1395,Z2252,Z3385⟩,⟨Z590,Z1578,Z2421,Z3778⟩,⟨Z840,(R Z1874 u5 5),(R u52 Z2657 52),Z3922⟩,⟨(R u7 Z1129 7),(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4012⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4142,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1442,(R Z2325 u125 125),Z3512⟩,⟨(R u6 Z644 6),(R u65 Z1673 65),Z2463,Z3840⟩,⟨Z931,(R u6 Z1918 6),(R Z2751 u125 125),Z3946⟩,⟨(R u120 Z1202 120),(R (R Z2140 u46 46) u58 58),(R (R (R Z3075 u58 58) u59 59) u64 64),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4074,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u90 Z1306 90),(R Z2217 u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u90 Z453 90),(R u96 (R u90 Z1518 90) 96),Z2377,Z3663⟩,⟨(R u7 Z706 7),Z1763,(R u121 Z2528 121),Z3881⟩,⟨Z1013,(R u7 Z1977 7),(R u120 Z2834 120),Z3975⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4105,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z1348 u59 59),Z2234,Z3333⟩,⟨(R Z521 u76 76),(R u96 Z1563 96),Z2404,Z3737⟩,⟨(R u96 Z768 96),Z1821,Z2633,Z3906⟩,⟨(R u70 Z1089 70),Z2038,(R u120 Z2888 120),Z3996⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4126,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u90 Z1405 90),Z2260,Z3417⟩,⟨Z607,(R u96 Z1616 96),Z2427,Z3793⟩,⟨(R Z866 u26 26),Z1881,(R u52 Z2667 52),Z3929⟩,⟨(R u71 Z1144 71),(R u57 Z2083 57),(R u121 Z2942 121),(R Z4017 u76 76)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4153,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1466,Z2356,Z3575⟩,⟨(R u70 Z664 70),Z1687,Z2476,Z3859⟩,⟨Z939,(R u70 Z1938 70),(R u50 Z2770 50),Z3952⟩,⟨(R u57 Z1229 57),Z2147,(R (R Z3102 u116 116) u123 123),Z4038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
