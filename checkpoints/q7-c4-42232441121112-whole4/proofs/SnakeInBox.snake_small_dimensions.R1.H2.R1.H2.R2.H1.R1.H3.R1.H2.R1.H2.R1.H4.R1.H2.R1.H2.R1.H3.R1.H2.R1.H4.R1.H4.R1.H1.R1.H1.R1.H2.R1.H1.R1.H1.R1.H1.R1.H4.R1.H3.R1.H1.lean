import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2438344 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277149) (lf 286725) (lf 286725)) (lf 58827831894059) (lf 7969930299079227113608) (lf 130307900137643)) (node (node (lf 1450129) (lf 15704563818) (lf 1450129) (lf 1450129)) (lf 11216124826914660876304) (lf 62127843434569) (lf 140203773485263)) (node (node (lf 120407060603027) (lf 139650191573046) (lf 120407060603027) (lf 120407060603027)) (lf 34638576115739) (lf 12765570287955625000986) (lf 141304358756543)) (node (lf 6644129827) (lf 17248542881) (lf 53332690051105) (lf 3178785))) (node (node (node (lf 73733) (lf 3457383) (lf 73733) (lf 73733)) (lf 1053944578930204834) (lf 120410416439491) (lf 7584194605)) (node (node (lf 29139004465171) (lf 15435874311) (lf 29139004465171) (lf 29139004465171)) (lf 3691405347) (lf 132506252353737) (lf 141303419363565)) (node (node (lf 6241624093) (lf 2031828) (lf 6241624093) (lf 6241624093)) (lf 68723570860077) (lf 68725718605901) (lf 17249050865)) (node (lf 810740302977712260) (lf 13624713411) (lf 9445746396616225063072) (lf 3260715))) (node (node (node (lf 40134926082057) (lf 3424627) (lf 40134926082057) (lf 40134926082057)) (lf 15906250925) (lf 15906480331) (lf 1135039063399170220)) (node (node (lf 87421443301523) (lf 16912449553) (lf 87421443301523) (lf 87421443301523)) (lf 34638441930775) (lf 14967054487) (lf 811059)) (node (node (lf 4228128799) (lf 16644964464) (lf 4228128799) (lf 4228128799)) (lf 9298010295745849426076) (lf 139103322218701) (lf 3482023)) (node (lf 127004935774371) (lf 1630279) (lf 1612345298024710182) (lf 3522871))) (node (node (node (lf 385055) (lf 3408255) (lf 385055) (lf 385055)) (lf 11879702699) (lf 6375989319) (lf 69826438291535)) (node (node (lf 101715631349911) (lf 14228553780) (lf 101715631349911) (lf 101715631349911)) (lf 31339638497305) (lf 14564270233) (lf 136904835801273)) (node (lf 14966841503) (lf 12819292319) (lf 123710025195679) (lf 3326223)) (node (lf 10920724715757726105608) (lf 44535120453701) (lf 128108608430249) (lf 3211591)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408225) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609451) (lf 1663051) (lf 129758144315562)) (node (node (lf 5570207763) (lf 16912523388) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 62128917192781) (lf 9372026984762366017742)) (node (node (lf 120409073901723) (lf 131953878499386) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559963) (lf 122610379350219) (lf 140754602934462)) (node (lf 11476983971) (lf 855787295642878112) (lf 12986944728738600452128) (lf 3424547))) (node (node (node (lf 1122437) (lf 3441003) (lf 1122437) (lf 1122437)) (lf 4094009387) (lf 981897982156300482) (lf 8389500973)) (node (node (lf 99516071190675) (lf 2031623) (lf 99516071190675) (lf 99516071190675)) (lf 33538930286629) (lf 8855446076609906933904) (lf 141303419347177)) (node (node (lf 12684861595) (lf 16644784218) (lf 12684861595) (lf 12684861595)) (lf 11658900734477227884572) (lf 12839366271999406604316) (lf 17249018081)) (node (lf 30239321546787) (lf 4899512387) (lf 811043) (lf 3244337))) (node (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709976289488486564) (lf 14832738501) (lf 62129856929871)) (node (node (lf 12282175639) (lf 119856968712216) (lf 12282175639) (lf 12282175639)) (lf 11437233557518980268054) (lf 14899937430) (lf 2040021)) (node (node (lf 4228112407) (lf 17047683198) (lf 4228112407) (lf 4228112407)) (lf 69823216705591) (lf 1826911) (lf 3227913)) (node (lf 100617059360931) (lf 113812943986883) (lf 128108608413863) (lf 3440955))) (node (node (node (lf 1433735) (lf 3539327) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 14027448519) (lf 132507192090855)) (node (node (lf 7969822190145161576584) (lf 16644472884) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416639129) (lf 119311307448473) (lf 208915598770268)) (node (lf 53328528777241) (lf 105015911309487) (lf 140202833862863) (lf 3277077)) (node (lf 97318121824393) (lf 128106595147973) (lf 136904835670185) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (lf 129204227498147) (lf 58829979607107) (lf 68727060930667)) (node (node (lf 5570256915) (lf 12080701492) (lf 5570256915) (lf 5570256915)) (lf 16174686381) (lf 114912858317001) (lf 9372026984762097385646)) (node (node (lf 1286173) (lf 14228717640) (lf 1286173) (lf 1286173)) (lf 104466222637210) (lf 122060556427418) (lf 17249067261)) (node (lf 3557072931) (lf 1153025970560958624) (lf 141302345490593) (lf 3375401))) (node (node (node (lf 73735) (lf 3309935) (lf 73735) (lf 73735)) (lf 7315267629) (lf 5436448837) (lf 139104127639757)) (node (node (lf 117110136316053) (lf 17046757502) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608782356) (lf 121510599237829) (lf 141303419314353)) (node (node (lf 14832378013) (lf 131956831289446) (lf 14832378013) (lf 14832378013)) (lf 16980091067) (lf 123709890977949) (lf 3187075)) (node (lf 56628540153895) (lf 112713432342723) (lf 7315677221) (lf 3424565))) (node (node (node (lf 630829) (lf 3391869) (lf 630829) (lf 630829)) (lf 4228259887) (lf 1695823) (lf 62129856897071)) (node (node (lf 6715326495144419672198) (lf 102265856147496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104465954168982) (lf 15101272277) (lf 1745077)) (node (lf 10805829783) (lf 69823216672799) (lf 69825498701903) (lf 3260685)) (node (lf 6715398561535624495238) (lf 127007486189767) (lf 127558852591782) (lf 3350935))) (node (node (node (lf 1695919) (lf 12080685108) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 14966972619) (lf 140203907735783)) (node (node (lf 50031738724379) (lf 109963377180726) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297241) (lf 136903761928345) (lf 1153060608667254972)) (node (lf 15100813471) (lf 140200551866527) (lf 14967070879) (lf 3408153)) (node (lf 128105521225897) (lf 114912455614601) (lf 1117020816129196200) (lf 3178833)))) (node (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 129206509478091) (lf 68726792478797)) (node (node (lf 10403111059) (lf 13422878792) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 132506252353743) (lf 13577312605488510795824)) (node (node (lf 4093911069) (lf 15034122336) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 1810525) (lf 141304358904033)) (node (lf 95119098552483) (lf 5033730115) (lf 8302034753247350751392) (lf 3522857))) (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (lf 11611234469) (lf 7315628109) (lf 1135039063399416012)) (node (node (lf 1237015) (lf 14630469649) (lf 1237015) (lf 1237015)) (lf 12685090997) (lf 14832803989) (lf 9445818464107209818288)) (node (node (lf 8117414157133615939732) (lf 131957099724906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685058221) (lf 139103053766861) (lf 3326211)) (node (lf 88859811084653856798556166) (lf 918844288368394372) (lf 195720318058532) (lf 3359031))) (node (node (node (lf 1417373) (lf 3506557) (lf 1417373) (lf 1417373)) (lf 7449468971) (lf 7449747535) (lf 61030076833871)) (node (node (lf 10330428900450345598996) (lf 138549740404776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1515577) (lf 15101272265) (lf 16712016089)) (node (lf 12819095707) (lf 12819325103) (lf 12913153249393756454942) (lf 3211535)) (node (lf 1384489) (lf 15503777987) (lf 132506789404873) (lf 3227973))) (node (node (node (lf 401425) (lf 1736709) (lf 401425) (lf 401425)) (lf 62125695688745) (lf 16040845519) (lf 140203907735727)) (node (node (lf 10404368998033204142098) (lf 128655075131446) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622825) (lf 51133398278171) (lf 210015244632126)) (node (lf 8264866511433774596240) (lf 12819341497) (lf 17114587295) (lf 3244315)) (node (lf 8560118005452542083208) (lf 128107668906181) (lf 13355938164705535475786) (lf 3277139))))) (node (node (node (node (node (lf 548871) (lf 3277151) (lf 548871) (lf 548871)) (lf 58827831861283) (lf 8560262138234951729288) (lf 130857723322570)) (node (node (lf 1712273) (lf 16107217008) (lf 1712273) (lf 1712273)) (lf 11879702701) (lf 62128917192783) (lf 140203773485231)) (node (node (lf 120409073885339) (lf 14228602938) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455804051498) (lf 12765570287955624935450) (lf 140203773386943)) (node (lf 87650737709102135901454371) (lf 17248526521) (lf 1585320401457348688) (lf 3277089))) (node (node (node (lf 172037) (lf 3539303) (lf 172037) (lf 172037)) (lf 1417261) (lf 129206509461699) (lf 68727060930637)) (node (node (lf 29139004497941) (lf 15436144742) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 8265082710607389065360) (lf 132507192107217)) (node (node (lf 85837127663781805736280084) (lf 16913170556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860061) (lf 68725718605853) (lf 17249050849)) (node (lf 810742502000967812) (lf 13624729795) (lf 843875) (lf 3309867))) (node (node (node (lf 79790579942186610048679940) (lf 3473779) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12684992677) (lf 14027432133) (lf 1957999)) (node (node (lf 10268893331) (lf 98966247473176) (lf 10268893331) (lf 10268893331)) (lf 34638307581975) (lf 14564253847) (lf 679987)) (node (node (lf 2080595991) (lf 138554572243056) (lf 2080595991) (lf 2080595991)) (lf 1564735) (lf 139103322218653) (lf 3547567)) (node (lf 100617059377319) (lf 56629748359235) (lf 1612349146650951718) (lf 3277113))) (node (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (lf 11879702695) (lf 7449731143) (lf 69826438291503)) (node (node (lf 119307817394313) (lf 126455917625396) (lf 119307817394313) (lf 119307817394313)) (lf 1405154423445192728) (lf 16711884953) (lf 1153058409375531192)) (node (lf 8191210140627843104918) (lf 17114325175) (lf 15101321423) (lf 3473683)) (node (lf 10920724719606218129416) (lf 44535120437257) (lf 136905372803273) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 58829040083011) (lf 130857655943338)) (node (node (lf 1812127763) (lf 17046741118) (lf 1812127763) (lf 1812127763)) (lf 16174686383) (lf 62128917192777) (lf 9372026984762366017710)) (node (node (lf 120409073868947) (lf 16644522042) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 122610379350171) (lf 1153061708313116862)) (node (lf 93469629776035) (lf 1153025970829459632) (lf 1585320401457250336) (lf 3522851))) (node (node (node (lf 1220741) (lf 3457387) (lf 1220741) (lf 1220741)) (lf 7315234859) (lf 1053955576194228418) (lf 139104396091627)) (node (node (lf 117108257235091) (lf 2031751) (lf 117108257235091) (lf 117108257235091)) (lf 33538930286613) (lf 6107586627) (lf 132507057856689)) (node (node (lf 14832345243) (lf 131956428636256) (lf 14832345243) (lf 14832345243)) (lf 12685107381) (lf 123709890978005) (lf 17248952545)) (node (lf 56627600613411) (lf 5167947843) (lf 7181492323) (lf 3309873))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 15906480325) (lf 62129856929839)) (node (node (lf 10671546515) (lf 16644243480) (lf 10671546515) (lf 10671546515)) (lf 11437260579116744491030) (lf 14497136790) (lf 2039989)) (node (node (lf 6375596055) (lf 139654889193596) (lf 6375596055) (lf 6375596055)) (lf 69823216705583) (lf 53332690034767) (lf 3178765)) (node (lf 127005338427555) (lf 13490512067) (lf 131407143297191) (lf 3522875))) (node (node (node (lf 1695879) (lf 1105925) (lf 1695879) (lf 1695879)) (lf 12819226795) (lf 14966989007) (lf 140203907735787)) (node (node (lf 7969822190145161560200) (lf 138550545711156) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622839) (lf 136904298930377) (lf 208915598770236)) (node (lf 10625473221738958618640) (lf 105015911309471) (lf 140202833862815) (lf 3227927)) (node (lf 128104984289447) (lf 110514274869385) (lf 1117024664621465800) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 12175256455500821782594) (lf 62129722712141)) (node (node (lf 82814444134824463330082835) (lf 12214919222) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16174686377) (lf 132505178595533) (lf 1974385)) (node (node (lf 2214830107) (lf 126457259802696) (lf 2214830107) (lf 2214830107)) (lf 855787295844155546) (lf 999920078253801626) (lf 141304358969585)) (node (lf 29140078370853) (lf 1153024871049330848) (lf 123709890896033) (lf 3408169))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (lf 4094009381) (lf 6241787981) (lf 139104127639725)) (node (node (lf 6641530511650192507012) (lf 12482723857) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363446580124630417428) (lf 14832836821) (lf 9445818464107210014928)) (node (node (lf 12684861589) (lf 16644882534) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 121510733455565) (lf 3195139)) (node (lf 56628540137507) (lf 117111478853827) (lf 195720318304324) (lf 3473717))) (node (node (node (lf 9887797121271134814212) (lf 3416479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449485359) (lf 5436465227) (lf 69826572574799)) (node (node (lf 1253401) (lf 14228455464) (lf 1253401) (lf 1253401)) (lf 101167352037526) (lf 14564368585) (lf 138555109834932)) (node (lf 12819112095) (lf 11732412989545260630046) (lf 69825498701855) (lf 3293453)) (node (lf 8486285992611741450374) (lf 15503794375) (lf 1071984270166769830) (lf 3547567))) (node (node (node (lf 927837191354318982) (lf 12214902838) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 16040714443) (lf 132507192058063)) (node (node (lf 50031738740763) (lf 14228570166) (lf 50031738740763) (lf 50031738740763)) (lf 12416622761) (lf 1794139) (lf 2089087)) (node (lf 10805813401) (lf 140200551833775) (lf 140202699612367) (lf 3424537)) (node (lf 6789194545579406164104) (lf 128107668906183) (lf 1117024664621220008) (lf 3211601)))) (node (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 120410282221763) (lf 68726792478765)) (node (node (lf 84672462880915) (lf 1736711) (lf 84672462880915) (lf 84672462880915)) (lf 3557187619) (lf 123709085556937) (lf 1657386792661942320)) (node (node (lf 6241394717) (lf 15436775526) (lf 6241394717) (lf 6241394717)) (lf 33539064504365) (lf 53332555817037) (lf 17249067249)) (node (lf 99517145063587) (lf 5570601027) (lf 9445746397716005191840) (lf 3162411))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (lf 12684992683) (lf 14027432139) (lf 1135039063399415980)) (node (node (lf 30238650343447) (lf 15435874321) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163456660) (lf 14295802005) (lf 9445818464106941382832)) (node (node (lf 1302559) (lf 16644915306) (lf 1302559) (lf 1302559)) (lf 12685058205) (lf 139103053766813) (lf 3350935)) (node (lf 88859811120685952352403462) (lf 954873085387358340) (lf 1892455) (lf 3408183))) (node (node (node (lf 1679517) (lf 3539325) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 5302214727) (lf 61030076833839)) (node (node (lf 10330428900450345598984) (lf 139649252048936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339772813353) (lf 16711950553) (lf 16712016057)) (node (lf 14966579355) (lf 12819325087) (lf 15101321435) (lf 3244303)) (node (lf 26940786663461) (lf 15503843527) (lf 132506789404841) (lf 3293509))) (node (node (node (lf 663569) (lf 1736837) (lf 663569) (lf 663569)) (lf 62125695672361) (lf 8781650092566125297862) (lf 140203773485287)) (node (node (lf 102815008792731) (lf 131953610063926) (lf 102815008792731) (lf 102815008792731)) (lf 16711622809) (lf 52232909905995) (lf 210015244501054)) (node (lf 2617548835) (lf 12819308721) (lf 9371954918371161129118) (lf 3277083)) (node (lf 8560118009301034123400) (lf 128106595131529) (lf 13355938164705535475754) (lf 3342675))))) (node (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (lf 10994520702001000833058) (lf 8560262142083443769480) (lf 130857723322538)) (node (node (lf 1204243) (lf 2031621) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 53331750395977) (lf 140203773452495)) (node (node (lf 102815008776339) (lf 126456320278586) (lf 102815008776339) (lf 102815008776339)) (lf 11584834534455804051482) (lf 12765561280206010400794) (lf 140754603065566)) (node (lf 11208532131) (lf 12685025441) (lf 12986944728738600452128) (lf 3359011))) (node (node (node (lf 303109) (lf 3359083) (lf 303109) (lf 303109)) (lf 3288703019) (lf 129207314800843) (lf 68727060930605)) (node (node (lf 10182728842672787832836) (lf 15704580202) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 33538661834789) (lf 8855378520966094717072) (lf 141303419363561)) (node (node (lf 10805813403) (lf 17047388286) (lf 10805813403) (lf 10805813403)) (lf 68723570810925) (lf 68725987057741) (lf 141303956250849)) (node (lf 810742502202318980) (lf 111063963566275) (lf 876643) (lf 3178801))) (node (node (node (lf 79791760605864921497911300) (lf 3539315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218149) (lf 14832771277) (lf 62129856929895)) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947558) (lf 14966907031) (lf 203416228479026)) (node (node (lf 4228112411) (lf 139654083887216) (lf 4228112411) (lf 4228112411)) (lf 34638576148527) (lf 9298154428528259072156) (lf 3383707)) (node (lf 127005338443943) (lf 56630151028807) (lf 131407277777095) (lf 3359035))) (node (node (node (lf 9961593105864873607174) (lf 3473791) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 7449862223) (lf 110620845065368920025317422)) (node (node (lf 7969822190145161576596) (lf 128654940913716) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416639157) (lf 123709622493385) (lf 2072701)) (node (lf 1318945) (lf 17114325167) (lf 17114603743) (lf 3195157)) (node (lf 97318121824421) (lf 1477224663142154248) (lf 136905372803241) (lf 3408201)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (lf 129204361732267) (lf 58829979623499) (lf 1941613)) (node (node (lf 5570224147) (lf 1105937) (lf 5570224147) (lf 5570224147)) (lf 11879686313) (lf 101553310987325458780586000) (lf 8855513644349823500462)) (node (node (lf 837756402579759250) (lf 138550948364346) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911211163) (lf 122610245001371) (lf 1153061708313116862)) (node (lf 1351717) (lf 1153025970829459616) (lf 1585320401323032608) (lf 3211559))) (node (node (node (lf 1351813) (lf 3162479) (lf 1351813) (lf 1351813)) (lf 3288703013) (lf 1053962173398221003) (lf 132507057873101)) (node (node (lf 99516339658901) (lf 16912449543) (lf 99516339658901) (lf 99516339658901)) (lf 33538661720085) (lf 6107586579) (lf 141303419347153)) (node (node (lf 10805813397) (lf 16644833376) (lf 10805813397) (lf 10805813397)) (lf 12685107373) (lf 123709890977997) (lf 9482770506747171700960)) (node (lf 30239724216359) (lf 5167980613) (lf 6913024067) (lf 3375413))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719403) (lf 15906611405) (lf 69826572574823)) (node (node (lf 12282159251) (lf 138548666662936) (lf 12282159251) (lf 12282159251)) (lf 105015642742935) (lf 122060287819926) (lf 2072789)) (node (lf 6375858207) (lf 69823216705567) (lf 69825498701915) (lf 3195149)) (node (lf 127005875298467) (lf 127007083520195) (lf 130857454854342) (lf 3178813))) (node (node (node (lf 1433759) (lf 1089553) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 16040730831) (lf 132507192090831)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 123709622395033) (lf 208915598639164)) (node (lf 10805829785) (lf 140200551866551) (lf 14967070927) (lf 3277079)) (node (lf 128104984289445) (lf 119311039013063) (lf 1117024664621465768) (lf 3293515)))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (lf 102816082649251) (lf 12175328513094859710530) (lf 8389501035)) (node (node (lf 10134659219) (lf 12482723847) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 123709085573321) (lf 1657386792662171728)) (node (node (lf 1946378261) (lf 16644636744) (lf 1946378261) (lf 1946378261)) (lf 103366643761306) (lf 120960977551514) (lf 141304358969569)) (node (lf 3557105701) (lf 1597507) (lf 123709622460577) (lf 3424553))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (lf 7315234853) (lf 6241755205) (lf 139104396091597)) (node (node (lf 7822230220957683957892) (lf 1736721) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464594523139899412) (lf 14564368581) (lf 9445818464107210014896)) (node (node (lf 14832345237) (lf 138553901154406) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 139103053766869) (lf 3219847)) (node (lf 56628540203047) (lf 117111747289283) (lf 195720318304292) (lf 3506485))) (node (node (node (lf 1286289) (lf 3441021) (lf 1286289) (lf 1286289)) (lf 3154468903) (lf 5436465223) (lf 69826572574767)) (node (node (lf 13745439023113) (lf 128654135607336) (lf 13745439023113) (lf 13745439023113)) (lf 855785096552431766) (lf 16711885013) (lf 17249018089)) (node (lf 14966595743) (lf 11732696719070832476190) (lf 69825364451407) (lf 3326221)) (node (lf 8486322024707362447494) (lf 13893165251) (lf 130857387475110) (lf 3178821))) (node (node (node (lf 139273) (lf 12483338298) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 14966972615) (lf 132507192058031)) (node (node (lf 50031738707987) (lf 119858981978166) (lf 50031738707987) (lf 50031738707987)) (lf 16711622837) (lf 52233044189267) (lf 69826438225983)) (node (lf 15100813469) (lf 140200551833759) (lf 140202699612319) (lf 3490073)) (node (lf 8560118009301034123428) (lf 119310502125705) (lf 1925227) (lf 3162451)))) (node (node (node (node (lf 873787397950718084) (lf 3408231) (lf 873787397950718084) (lf 873787397950718084)) (lf 837765199746654370) (lf 129206375243971) (lf 8389533805)) (node (node (lf 1220629) (lf 1736839) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 132505178579145) (lf 1657386792527724592)) (node (node (lf 4093878293) (lf 15705210986) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 68725987057755) (lf 17249067233)) (node (lf 99517413531813) (lf 5570650179) (lf 9445746397716005126304) (lf 3195179))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (lf 15906218155) (lf 13758980293) (lf 1080994218401956012)) (node (node (lf 10256524826167014998022) (lf 2031633) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1499191) (lf 990910679573102740) (lf 9445818463007429755056)) (node (node (lf 2214846491) (lf 138554169589866) (lf 2214846491) (lf 2214846491)) (lf 16980091053) (lf 123709890928845) (lf 3416479)) (node (lf 96218610196643) (lf 954875284410613892) (lf 1612349146651181126) (lf 3424567))) (node (node (node (lf 1679533) (lf 3359103) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 6375989323) (lf 69826438324303)) (node (node (lf 10330428900450345582600) (lf 100067638165556) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339772813337) (lf 15101272217) (lf 141303956185305)) (node (lf 12819095703) (lf 17114325179) (lf 123710025195727) (lf 3260687)) (node (lf 10920724719606218145828) (lf 8486430125394151096454) (lf 136904835915977) (lf 3342661))) (node (node (node (lf 1187977) (lf 15033171973) (lf 1187977) (lf 1187977)) (lf 11215841098488869093392) (lf 1712209) (lf 131407411994831)) (node (node (lf 120407194837147) (lf 16644489270) (lf 120407194837147) (lf 120407194837147)) (lf 136901614182553) (lf 52232909905947) (lf 1720444884026638398)) (node (lf 2885984291) (lf 12819308705) (lf 1843297) (lf 3490077)) (node (lf 8560118009301034107016) (lf 128107132035209) (lf 13355929156955920744490) (lf 3359067))))) (node (node (node (node (node (lf 548899) (lf 3375457) (lf 548899) (lf 548899)) (lf 10994736874783114616866) (lf 8560262142083443753096) (lf 1071986469458493610)) (node (node (lf 1812111379) (lf 2031749) (lf 1812111379) (lf 1812111379)) (lf 11879702697) (lf 62127843418185) (lf 140203773452463)) (node (node (lf 120407194820755) (lf 128655343566906) (lf 120407194820755) (lf 120407194820755)) (lf 11584825526706189451290) (lf 12765570287405265141786) (lf 140754603065534)) (node (lf 11476967587) (lf 17248526497) (lf 1585320401457348640) (lf 3391779))) (node (node (node (lf 565253) (lf 3391851) (lf 565253) (lf 565253)) (lf 3020251173) (lf 129207314768067) (lf 8389501005)) (node (node (lf 86321931657363) (lf 16107233392) (lf 86321931657363) (lf 86321931657363)) (lf 33538661834773) (lf 8855446076609906966672) (lf 132507192074449)) (node (node (lf 10537361557) (lf 131956025983066) (lf 10537361557) (lf 10537361557)) (lf 68723570810909) (lf 68725987057693) (lf 17249018097)) (node (lf 1368103) (lf 1613893) (lf 811075) (lf 3211569))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 15906513101) (lf 69826572574827)) (node (node (lf 10671562903) (lf 14228324376) (lf 10671562903) (lf 10671562903)) (lf 11437260579666835947542) (lf 14899937478) (lf 2072825)) (node (node (lf 6375596059) (lf 16913465468) (lf 6375596059) (lf 6375596059)) (lf 34638576148511) (lf 9298167940976408625308) (lf 3178761)) (node (lf 127005875314855) (lf 12027628456416746422278) (lf 131407277777063) (lf 3391803))) (node (node (node (lf 1302663) (lf 3506559) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 14027448523) (lf 110621361574202983892762670)) (node (node (lf 7969822186296669536392) (lf 131953475846196) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416639145) (lf 123709622493337) (lf 68726792364093)) (node (lf 53328528793629) (lf 17114325151) (lf 15101321375) (lf 3227925)) (node (lf 101716168335525) (lf 1477224663142137864) (lf 132506789159081) (lf 3424585)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (lf 102815948431523) (lf 58829979639883) (lf 7584194667)) (node (node (lf 3422773267) (lf 11275395112) (lf 3422773267) (lf 3422773267)) (lf 132503030833321) (lf 101553901283135817486237712) (lf 9372026984762365821102)) (node (node (lf 981871590655615122) (lf 139650460008506) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466222637226) (lf 122060556427466) (lf 140203706269886)) (node (lf 29139809902627) (lf 1153025970829394080) (lf 123710025113761) (lf 3227943))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (lf 4094042157) (lf 5167996997) (lf 132507057873069)) (node (node (lf 117108525703317) (lf 16912539772) (lf 117108525703317) (lf 117108525703317)) (lf 11363464596172608782372) (lf 1522266157645053970) (lf 141303419314385)) (node (node (lf 12684894365) (lf 128658296356966) (lf 12684894365) (lf 12684894365)) (lf 12685107357) (lf 139103322218715) (lf 3162371)) (node (lf 56628003282983) (lf 11953832472922519257092) (lf 7181459523) (lf 3391797))) (node (node (node (lf 368669) (lf 3375485) (lf 368669) (lf 368669)) (lf 3288719399) (lf 8707854109071898132676) (lf 62129856897103)) (node (node (lf 12282224791) (lf 98967321215016) (lf 12282224791) (lf 12282224791)) (lf 104465954168998) (lf 14899789974) (lf 2072757)) (node (lf 10805829787) (lf 69823216672815) (lf 53332690034719) (lf 3244301)) (node (lf 127005875364007) (lf 13893181639) (lf 130857454854310) (lf 3277119))) (node (node (node (lf 1695903) (lf 11275378728) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 13893198023) (lf 132507192090799)) (node (node (lf 50029859676187) (lf 102266795671606) (lf 50029859676187) (lf 50029859676187)) (lf 136901614297257) (lf 136904298930329) (lf 1711436585126035516)) (node (lf 123705863954585) (lf 140200551866543) (lf 17114587355) (lf 3375385)) (node (lf 128105521160357) (lf 128107132035271) (lf 1080992019110232232) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (lf 129204361715875) (lf 120410416455883) (lf 7315742765)) (node (node (lf 10403094675) (lf 12483354682) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 132505178595529) (lf 1657386792662171696)) (node (node (lf 6241361947) (lf 14631469146) (lf 6241361947) (lf 6241361947)) (lf 104466155389082) (lf 122060489179290) (lf 17249067257)) (node (lf 3557138469) (lf 4765294659) (lf 9445746397716005191888) (lf 3457321))) (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (lf 11879686315) (lf 7315497029) (lf 139104396091565)) (node (node (lf 7822230220957885309060) (lf 1736849) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464596172608667668) (lf 14832804037) (lf 8892402629997261095088)) (node (node (lf 14832607389) (lf 139653412798566) (lf 14832607389) (lf 14832607389)) (lf 139100906021037) (lf 121510733455517) (lf 3227907)) (node (lf 88858040197222780681601030) (lf 117111747322053) (lf 195719646969892) (lf 3522869))) (node (node (node (lf 1679505) (lf 3473789) (lf 1679505) (lf 1679505)) (lf 4228243499) (lf 6376005711) (lf 69826438324327)) (node (node (lf 31338296188949) (lf 16644374568) (lf 31338296188949) (lf 31338296188949)) (lf 104465886920854) (lf 14564368537) (lf 17249018073)) (node (lf 10671579287) (lf 12819325111) (lf 69825364451359) (lf 3162383)) (node (lf 8486322024707295297670) (lf 127007486173379) (lf 136905372803303) (lf 3195205))) (node (node (node (lf 270353) (lf 13422862408) (lf 270353) (lf 270353)) (lf 1450033) (lf 16040714439) (lf 140203907735759)) (node (node (lf 10404224882845128286226) (lf 123157516910646) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416524441) (lf 52233044189211) (lf 210015244632158)) (node (lf 15100813465) (lf 9371806279240076607646) (lf 17114587343) (lf 3195163)) (node (lf 8560081976655523119240) (lf 128107132035269) (lf 61030076801067) (lf 3227987)))) (node (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (lf 1053937981860438178) (lf 129207314784459) (lf 7584194637)) (node (node (lf 29138736029715) (lf 14630469639) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 132506252353741) (lf 132507192107241)) (node (node (lf 6241361941) (lf 16107864176) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 53332555816989) (lf 17249050873)) (node (lf 774711505958748292) (lf 13356277955) (lf 9445746397715736690848) (lf 3244331))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (lf 12685025453) (lf 14832738507) (lf 1135037413930401964)) (node (node (lf 10256632915856606773254) (lf 2031761) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 34638441930791) (lf 14967054535) (lf 811091)) (node (node (lf 2214846487) (lf 139653681234026) (lf 2214846487) (lf 2214846487)) (lf 16980091037) (lf 123709890928797) (lf 3449251)) (node (lf 100616656707747) (lf 954875284611965060) (lf 1612349146651181094) (lf 3473719))) (node (node (node (lf 918828892453732484) (lf 3383707) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449600047) (lf 7449731147) (lf 69826438324271)) (node (node (lf 88520954929301) (lf 102266661453876) (lf 88520954929301) (lf 88520954929301)) (lf 31339772715033) (lf 16711885001) (lf 141303956185273)) (node (lf 14966579351) (lf 12819292335) (lf 140202833862875) (lf 3293455)) (node (lf 10920688686960707141640) (lf 1646665) (lf 136904835915945) (lf 3162439))) (node (node (node (lf 1319057) (lf 15436128358) (lf 1319057) (lf 1319057)) (lf 11216124826914795126800) (lf 53331750412361) (lf 131407411994799)) (node (node (lf 102814874558611) (lf 138550679928886) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 12765570287955625001034) (lf 141304358887615)) (node (lf 2886000675) (lf 17248542905) (lf 53332690051153) (lf 3522845)) (node (lf 1400875) (lf 8560262142083443769540) (lf 131407546245323) (lf 3391835))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x180a4a6c0c90995 0x1cfc42a494f8742 0x1924a9c6e912a3 0x21343ac49558eb2) (w 0x255e00480650e66 0xe924acc1b3036a 0xf4c263495b8842 0x257e1a486f892bb)) (q (w 0x143a4b0c32b0621 0x259621289638ae6 0x18c6319863100bd 0x1d2a4b3c85f0f71) (w 0x24029872f1096 0x25ae213860892d3 0x16fa397c72f0011 0x1cd43a6496d8c8a))) (q (q (w 0x1d644b8c05312df 0x1a0c340807292e7 0x91c220805e92eb 0x17a4bbc6050c16) (w 0x1d0440a49798a72 0x25ee0858510902b 0x1efc4bec83b1041 0xdc41b780728f7f)) (q (w 0x2606105831292ff 0x1ca4c1c4410a29 0x106c210805f0416 0x1ca4c2c1030212) (w 0x83c10a805f082e 0x42c0848985003a 0x1c4c38249858206 0x26261398072930f)))) (q (q (q (w 0x213c412c85f1049 0x169430a85f89317 0x263e3398072931b 0x26460e085df0ba1) (w 0x264e2d2860f0bf5 0x1ca4cac21b0c15 0x26224cbc68708ee 0x212c3ea498988ee)) (q (w 0x93410249998fd2 0x266e26a84c8849b 0x1cd439985a70011 0x26762d185b48e6b) (w 0xaba4cfc85f1035 0x1e824d0c299063e 0x134c26547a1905e 0x26961e985d09347))) (q (q (w 0x268a4d3c84910c5 0x8c15949a987a6 0x1d143e249ab804a 0x1e3a4d6c3030f8b) (w 0x168c2db478f908e 0x26c61e285bc935f 0x133a4d9c51d0dd9 0x217c42e49b58ade)) (q (w 0x26e640a87b2936f 0x7ea4ddc33d00bd 0x1eda4dec2f90526 0x14ac28847b78e86) (w 0x27062138516937f 0x133a4e1c6430b9d 0xb9416849c58ae2 0x27262a484c8938f))))) (q (q (q (q (w 0x1ee43a2879103c1 0x272e36488788f73 0x21424e6c1c705a5 0x19c438349cf90a6) (w 0x15b4212851693a3 0x1d063a0879693a7 0xc423cbc2930721 0x18744ce49d58662)) (q (w 0x1dde426877693af 0x276603280f90eb2 0x119637d84650df1 0x1dd24d3c9a70df1) (w 0x18dc02f4775901a 0x2776429881093b7 0x1eba4efc55b0991 0x1f3419447af90a6))) (q (q (w 0x1f3622c86f68653 0x1dc24f0c26f00e5 0x8406e82b70f5e 0x201a06ec0250046) (w 0x17323b8c6f7136e 0x1a1438249e387a6 0x173a4f3c57713cb 0xd5c16849e9838e)) (q (w 0x168c32685be93d7 0x27be2d185c093db 0x27c632685a30b79 0x276a4f9c9510f61) (w 0x944d746358c6a 0x203c2db49db804e 0x1bb24fac85d0e8a 0x26dc40749f793e6)))) (q (q (q (w 0x1e56424879493f3 0x1e624fdc6610ded 0x9b418747438e86 0x27f608583168f33) (w 0xc121f3c48b07cd 0x1cec3b049ff863e 0x841f3473b80ca 0x115c3e643e7804e)) (q (w 0x1f364e588848ec3 0x1f3a500c61d0dd5 0xd4c3e7c75d105e 0x267c407435380ca) (w 0x281633589869407 0x1ba4503c9b7109d 0x1d1442e86fc9413 0x173237ec80f0c9a))) (q (q (w 0xf3c2664a0b8ce6 0x283e0de81f8941b 0x284635e82670d65 0x132a509c6430ded) (w 0x19d44c74a1587a6 0x285e26b84ca931f 0x1c3250cc3630e11 0x1aea386c3650cf2)) (q (w 0x25e250dc47308ce 0x5741c749798a76 0xfb4267415182a2 0x11241de4a1d8992) (w 0x282e1ed8a0a943f 0x28860ba85430b35 0x173a511c2e7059d 0x26ea512c6750396)))))) (q (q (q (q (q (w 0x21744af49bb867e 0x289e376884f0e8a 0x28a61d0843d0779 0x20c23f4c84b0fd1) (w 0x194332875f100a 0x16cc4a988128ccb 0x254e30a86e89063 0x14a397c7310e5d)) (q (w 0xd8c38347318e96 0x28ae05182b08e97 0x1cca4b9c97300c9 0x183c2d94733909a) (w 0x1ef2517c5a5145b 0x1baa4d3c2c5134e 0x18543774a318c2a 0x28d61d685b29467))) (q (q (w 0xe4a51bc6430b7d 0x195c2df4a3985ca 0x28f6245869c9477 0x204a51fc48b0d29) (w 0x2906377895192a2 0x28c20edc1db0d2d 0x204c2da4a4392a2 0x16f2522c8550e7e)) (q (w 0x203c2da4a478cae 0x292e42e87451493 0x16d2526c42b0a2d 0x1c8435c4a4f8b4a) (w 0x294e17782d294a3 0x16f252ac6470ded 0x20f43624a578c86 0x2dc04d483d8e8a)))) (q (q (q (w 0x168c0d985be94b3 0x151c2ad854494b7 0x207a02ac05700aa 0x297643180579092) (w 0x218c3dec8490f79 0x22fa530c2c514bf 0x160a02ac0550d8e 0x6c42df4a638916)) (q (w 0x299e30685b294cb 0x1bda534c60d0c05 0x1cfe40f873f10c6 0x285a535c1951339) (w 0xf0452b4a6d8192 0x19142d585bc94af 0x29c64e7880894df 0x1ba4539ca070ded))) (q (q (w 0x29de50386ec94eb 0x217453cc85f1065 0x1b2445f4a7b8d2a 0x2144374405580aa) (w 0x62410f473d8e7a 0x1d1442786e894fb 0xc7c37647459036 0x27de4fb82ae94ff)) (q (w 0x2932540c98b0bf5 0x1ba2526c0190216 0x20344054a838c22 0x1bec52f82c69017) (w 0x5aa52fc349053e 0x1943ae882f0f06 0x20ec41085bc950b 0x1d6e3ad80649043))))) (q (q (q (q (w 0x20e2543c60f149d 0xd0c1674a899076 0x2a360e085ce9517 0x1c12547c3c1098d) (w 0xbdc1c44a918e22 0xf6406884ce9527 0x1c443844a958032 0x2a6630e8694952f)) (q (w 0x1f0254dc71b0e09 0x134c4ae47c18fa6 0x1f9e42487e6953b 0x1d1630e874513e1) (w 0x1c2254fc7170e09 0x20844324aa18e2e 0x2a8e42487729043 0x1ba2552c8491025))) (q (q (w 0x1cf441a4aa7948a 0x19ec54f473d8d2a 0x1efe3df82c49553 0xaba555c36d05ad) (w 0x212c4164aad8532 0x2abe1ae870e905b 0x16f4501ca030b65 0x2ace1d0842a9563)) (q (w 0x1d5a55ac9b9055d 0x16944974ab79096 0x22ac0394ab98b46 0x65455a8a6a9577) (w 0x2af62bc8708956b 0x16fa55fc07312fe 0xa5c4774a039406 0xd943834ac18532)))) (q (q (q (w 0x1c1a562c6791587 0x2782563c67906de 0x1efc2de49e1807a 0xf842c147bf8362) (w 0x20fe41f86c49593 0xb42565c4470945 0x1a52566c361018a 0x2b3e24586450c22)) (q (w 0x15062a0854300bd 0xc122a1c1cd05ad 0x288a568c29f0692 0x71c1674ad3838e) (w 0x18e402e863a95ab 0x1a344bf87988c73 0xc3c09489768c77 0x273c41a4799862e))) (q (q (w 0x2b5e34b897f8dd6 0x1aea56cc5a30b7d 0x247a56dc72b0942 0x57c0394add8c3a) (w 0x1c1c3848adf88f2 0x2b8e21183a495c3 0x1b8a570c71715c1 0xe9c5014ae58bd2)) (q (w 0x248c1d2864d0c3a 0x1c9c38f8471123e 0x137c2d186e3098e 0x27b2501c3d50bd2) (w 0x2b9e48f864d0e7e 0x1c9c5734ae98bca 0x131c2a48ae90dc6 0xe2c097817895cf))))))) (q (q (q (q (q (q (w 0x2ba636e81eb0722 0x68a53cca791035 0xa4c35a81fd0c5e 0x193432b891f123a) (w 0xefa575c87b0c86 0x108428783a50892 0x218c37b854d122e 0x2bac2df881f1092)) (q (w 0x2ba436b86cb0b46 0x2b9c26d84c11232 0x74501804b07aa 0x6fc0678073019a) (w 0x24840e18ae1124a 0xb3c0d381c71236 0x21ec17389eb0192 0x7ca36bc89d116e))) (q (q (w 0x16d434b818d04ee 0x214c42f88111066 0x1002408c81d1036 0x4240b14a0388fa) (w 0x4940bc4ae182e2 0xe5c1d74ae7829e 0x16cc4f886950862 0x20ec409881f1072)) (q (w 0x168c43188651092 0xf045014ae98c9a 0x16cc4f88695074e 0x20ec409881f1072) (w 0x168c43188651092 0x6f44084a038c9a 0xf2c4f88073003a 0x152426383c1079e)))) (q (q (q (w 0x11c0618a030dee 0x280e32685a3018e 0x1f7c1cb8455078d 0x212c2d989f10d2a) (w 0x1f54409881f1072 0x219457488491076 0x1f7e32685a310c6 0x11442f876f01b5)) (q (w 0x1d143a3881b0b02 0x1d5c1e0884b13e2 0x15242a88065098e 0x1be437b8351069e) (w 0x280c46382dd0fbe 0x248c48c864d0c3a 0x1ca4470891f124a 0x1b2c39387170e3e))) (q (q (w 0x21ec2f484df0dc6 0x22d443c889b116e 0x2e41ef81d9113a 0x1d1e2b7870e808b) (w 0x143a3b7c549098d 0x245c1878311130a 0x26160c281a29037 0x1b5c47980451241)) (q (w 0x280e2a486f6808b 0x193430e84c90fbe 0x1c7c492891f1246 0x226c26f87170e4e) (w 0x132a3efc3df10f2 0x86c1874ae98796 0x2bb632b86f695d7 0x11602287df1241))))) (q (q (q (q (w 0x1f7e2f484df0dc5 0xe2c1c8832f02f1 0x15e42b28abf050e 0x2afe383870908f2) (w 0x2482577cae70621 0xd52022c0450fbe 0x193c32880650f9e 0x131c0e28ade86ab)) (q (w 0xf4c26f85d10b9a 0x246c49087cf8bc2 0x2b7e45b889d008a 0xe22578c4df0995) (w 0x2bc44904af38b22 0x11448d83d315be 0x2b7e32185cc808b 0x1c3a57ac61d1245))) (q (q (w 0x281c3754af78cf6 0x2bee28e86e895f3 0x68a57ec189061d 0x2bbc1c64187830e) (w 0x1f5e42687d695df 0x174257fc219061d 0x211c3ec4b01838a 0x14c1d7874f0fb3)) (q (w 0x14c4b787a69607 0x1474541496f84fa 0xebc40287da960b 0x1a5413e84310f56) (w 0x1ccc00447db8d2e 0x1f6e1cb87da8e67 0x27c41e0876f0ded 0x2c1e17c89208edf)))) (q (q (q (w 0x65c13e4045808a 0x1ec441c82b50d3a 0x215442b88491076 0x212c30e87a50dd6) (w 0x1d5c04e8319052e 0x19404d831111c2 0x4ec06581050d96 0x7140e08073003a)) (q (w 0x17342e783db07b2 0x194c245891b0bbe 0x248c48c86550c9a 0x1c7c3948925123e) (w 0x22dc43d87170e4e 0x76444e88b51136 0x11448886d711e6 0xcbc52c47578c86))) (q (q (w 0x704577830b003a 0x138c261879907b2 0x1b2c2e685cf09b6 0x246c48e85df0dc6) (w 0x22dc43d864d0c8e 0x1c1c49282f9113a 0x111c02f4a598c86 0xe2c35d832f065a)) (q (w 0x247c2f282930d6a 0x21ec321875714b2 0x1dba3abc2f9116e 0x212442f881f10ba) (w 0x187434a88371066 0x14742a4881a8edf 0x1ba437b83190a32 0x217c428885d0dd6)))))) (q (q (q (q (q (w 0x1a5441a883310a6 0x227445b887b0c3a 0x247c49189190916 0x1c9c38f8729124a) (w 0x1d5c02289110e2e 0x25fe4bf86949037 0x248c3088a598632 0x1b1c245891d0c76)) (q (w 0x1b8c48c89750bbe 0x138c2b285790aee 0x22dc55f87070e12 0xbe40228911113a) (w 0x18ee349881b0eae 0xe3413b831915ad 0x122c48c81770722 0x246c491876f0c3a))) (q (q (w 0x138c37185df0d8e 0xb0c06c497585f2 0x1be437b82ad0b02 0x16d44f686eb0dd2) (w 0x1dcc40f885110ba 0x2124429885f1026 0x1a5441b88351066 0x122c16e85a30c3a)) (q (w 0x158c54789f0855b 0x7ac0b880731022 0x168c1c5838d050e 0x16cc1f089f083d7) (w 0x21544248813103e 0x1dbc0f583190dd6 0x168c156891909b6 0x177c365891b11c2)))) (q (q (q (w 0x25d402588c70c3a 0x249417c86c71246 0x24443ab881b0c76 0x21ec02286d711e6) (w 0x29620f5c89d116e 0x136c48c8aef0916 0x18744ba81eb0dc6 0x114488863b124a)) (q (w 0x22dc36389230eae 0x7f20f5c2f91036 0x2b9c0258317030e 0x136c27186cb065a) (w 0xa4c371838b0722 0x206c0f5891f0bca 0x11444e88b710f6 0x111c35d404585f2))) (q (q (w 0x165435e41eb8d6a 0xb0e28e8916855b 0x1b4a2cac6110dd5 0x2144500463b8656) (w 0x20143a946d790a6 0x187451e475380a6 0x1dbe08f82b08eaf 0x1dce05183270561)) (q (w 0xd44408c5530df5 0x97c12e82c49037 0xc94292805290bb 0x25d637586e9064e) (w 0x149c52cc3270dd9 0x1160228920957f 0x1c22577c5650e11 0x2adc0324b098abe))))) (q (q (q (q (w 0x2c2e109830e956f 0x2c36316862f00bd 0x14a06cc09f01b1 0x1d344ba861b0c32) (w 0x19740328759109a 0x4941c6461b957e 0x1f3c1e98af08e9b 0x1f3e42988268eb3)) (q (w 0x3aa3d8c8490f61 0x15242cc4827808e 0x20ae41d882a92eb 0x1bac119848b0fb5) (w 0x27c40da86950b66 0x27b42d1861d133a 0x207c42888390c9a 0x2124429883b1026))) (q (q (w 0x1be4431886110ca 0x247c49189190c9a 0x21e4393871f0e52 0x24941a181d9116a) (w 0x1141ab88f306ba 0x109423d47db9236 0x1f6e3ed892095e3 0x1d6644e88b70eb1)) (q (w 0x1be256fc3db15bd 0x24442458adf14f6 0xd0c30e875914f7 0x22dc1ac835b00e6) (w 0x248c3ed85df113a 0x2494393891f0e3e 0x1ca448c804506ba 0x109433e86028eb3)))) (q (q (q (w 0x1d663ac89208fb7 0x1a5256fc6c715e9 0x16cc4f88af587c2 0x20ec409881f1072) (w 0x1be443188651092 0xd74492864d0686 0x204e56f85a3008a 0xbe440987df1221)) (q (w 0x246c48f89210eb2 0x68c0eb81f48fbf 0x1ad448e862f132a 0xd5c43d86430cae) (w 0x286c48d835d124a 0x1141ac835b00e6 0x204e149889d116e 0x207e35a846d0d79))) (q (q (w 0x20e623c846b0d75 0x146428e89170a1e 0x214440f860d0dd2 0x204c37c886110a6) (w 0xd0c2f28a1b0d96 0x22dc1ac835b00e6 0x1f7c1498759113a 0x204e022835d124a)) (q (w 0x248241dc1730725 0x1b1c49048139026 0x2c1c40988519246 0x7ec12289849027) (w 0x13bc275804b03fa 0x1794371881f0d96 0x2464490829305f2 0xd6c039887b1026)))))))) (q (q (q (q (q (q (q (w 0x11444e88b706b2 0x29ea3efc7df0eb2 0x204e48f834309be 0x2b7c40984db1231) (w 0xd6c03985df0dc6 0x249444e88b706b2 0x1f7c3ac804506ba 0xf6c2ea4813923e)) (q (w 0x2c1c4098920930b 0x1aec23485cc9027 0x204c149898f0bb6 0xd6c03987590fbe) (w 0x11444e88b706b2 0x12462488400808b 0x3a23acc4250a1d 0xbc51447df808e))) (q (q (w 0x263e21e8ab29027 0x6824f8c07f15cd 0xb40cf41a1805a 0x68e01681a2833f) (w 0xee21dfc02f077d 0xbc1de43b9805e 0x74e01e81d2877b 0x6920ebc03d03ad)) (q (w 0xac05b41a5805a 0x74601e81d0816f 0x3420eac03d03a9 0xfc4c440d18076) (w 0x5e603f81789313 0x12a126c2250499 0xe4024404b8072 0x20604082948093)))) (q (q (q (w 0x2ca05ac02b0169 0x20c25240b38056 0x129604184a6852b 0x132251c0830945) (w 0xbc1dd404d8072 0xf7601f83dc8777 0x287a253c0830951 0x20c56544a9805e)) (q (w 0x61e11c81869437 0x10a247c07b091d 0x1ec24640218042 0xebe01383ae8087) (w 0x6ea1e3c037078d 0xd40db41bb806a 0x6e601a81b8836f 0x9f205fc033017d))) (q (q (w 0x8c052427d80f2 0x5ae03b816a814b 0x9fa140c0790501 0xcc05e427f80f2) (w 0x2f601f89968067 0x1c32246c7231441 0xba4566470d8e36 0x287e00a8a94932f)) (q (w 0x2ac201ac03512b1 0x187455349598b46 0xd5632683549443 0x2239bc7370011) (w 0x1d4402940098e72 0x1d3e3a780528e73 0x192029c75500a5 0x1d7c03247518eba))))) (q (q (q (q (w 0x24e3b1809280cb 0x48a3aac77d0245 0x1e140c141238efe 0x1d7e3c581828ebb) (w 0x60a3b1c7890305 0x1fdc25741838f0e 0x1dfe3fd84ae8efb 0x12ba3c2c7f5095d)) (q (w 0x210c36244af8ff2 0x1e2642086c48f0f 0x1d52362c8450d89 0x1f4c3e54755901a) (w 0x48e3e981228f17 0x1ff23afc7d30ebd 0x217c3ae47cb90be 0x1f1e42987c68ebb))) (q (q (w 0x60a3e9c8530ffd 0x214c41f418390a6 0x1d8e42487628feb 0x1e6a3c4c8490f11) (w 0x212c3c2479b9096 0x1d9642687648f0b 0x1faa3cec84d0f39 0x211c3a447eb909a)) (q (w 0x1d9e42387668e93 0x1cda3b5c8470ed5 0x211c3be4737908e 0x1ce641787388efb) (w 0x1fb23a8c82f0ea1 0x201403247ed900a 0x263e8800880cb 0x72029c7d100a5)))) (q (q (q (w 0x1ac00e403b8076 0x1f46435801c80d7 0x7201cc0390039 0xfc00e403d807a) (w 0x19e033801c807f 0x72034c0690039 0x225c00e47f7911a 0x1fee447801c8ff3)) (q (w 0x723fec8a30039 0x226400e47ff9122 0x2036452801c900b 0x72417c8b10039) (w 0x22bc00e483f9156 0x210e449801c9083 0x72422c89d0039 0x44039401d914e))) (q (q (w 0x4e00980728023 0x8200ac01500e5 0x12a010c0750062 0xa402440318052) (w 0x12e014804c8093 0x1f42016c02d030d 0xa401c401f803e 0xe643687f68053)) (q (w 0x1fe2026c35713a9 0x21bc3fd407390ea 0x61e43f87fc80eb 0x20123e8c8710ffd) (w 0x220440647f790ee 0x1fee445882e8ff3 0x21023fec887107d 0x21cc42147ff9112)))))) (q (q (q (q (q (w 0x203643d8844900b 0x182a00ec8830039 0xe92417c603047a 0x6544d0483f884e) (w 0x180c41786409083 0xfc01e85d49087 0x211e02d810c908b 0x2104424c9f30dd5)) (q (w 0x12f2425c31f0c3a 0x210a015c02b005e 0x1812017c3a1076a 0x204120884d846e) (w 0x217e06682d090a7 0x235c485884b11d1 0x1f603e804a90d7 0x180a436c3b70801))) (q (q (w 0x1bea437c6a50d52 0x185449c48718692 0x16942d948738c3a 0x16ca43bc7f910eb) (w 0x21fe55c887b8c2a 0x432440c875127d 0x19142fc488382b6 0x23ec52a88f89113)) (q (w 0x185449f488b90e2 0x16ac51d48819102 0xfc01d84ca911b 0x182c417821c911f) (w 0x180a448c07108e2 0x2c343024893961a 0x72c2ea48978436 0x9b4138818a9133)))) (q (q (q (w 0x228e0aa8178913b 0x2296244848312e5 0x1012453c21b0f31 0x52455c46b08ea) (w 0x24a2457c5770af2 0xb12458c92d0a3a 0x16a44ab48f9853e 0x168c48d48fb8b4e)) (q (w 0x5ac39c878293ab 0x1ec03b858a8f07 0x28ee3b3874e9453 0x25ca4b4c0f512d1) (w 0x128a53dc34d0696 0xd241634a9588d2 0x2ac63f48730954f 0x12b425580f312ad))) (q (q (w 0x2b2e0d8888c9567 0x64e18d8193055d 0x15ea18dc0c905a1 0x26a44f1847902be) (w 0x12142c14acd953a 0x2b7e25587f4890b 0x135c573c0c90991 0x1e163c28730960f)) (q (w 0x1a52587c2910d71 0x251a588c48b0c8e 0x25c2589c6cd0d92 0x2c562db8955086e) (w 0x64a58bc4ad0e6d 0x2c4c42841938532 0x2c4e33485cc90a3 0x276258cc471131d))))) (q (q (q (q (w 0x1b2449149d984b2 0x16e258ec6c71637 0x198c58a4b1f832a 0x2c560ca85a314d6) (w 0x2c8630f84890d29 0x1752591c6cd1241 0x21c07c4b2587b2 0x1ddc3ce8207060e)) (q (w 0xac408a8304964f 0x54008803c9653 0x2cb60aa838e9657 0x1812597cb23128d) (w 0x9e44524b318422 0x101a13cc6970d2a 0x12242c448a589be 0xbec17588c49667))) (q (q (w 0x2cd63b08582918b 0x2cde129825d03b9 0x144259ccae711f9 0x6ec0ee4b3b81da) (w 0x2cfe2d2893a967b 0xc6a5a0c6471275 0x232c47e8b438686 0x3242708a14968b)) (q (w 0x292641e8a48942b 0x17241af801303a5 0x132c16882d30ada 0x1b8c4cb80c90992) (w 0x27224cbc2fb09c6 0xb1c37d89c98172 0x8725a3c7bb10c2 0x22c05f4b498312)))) (q (q (q (w 0x1cd62d48734817f 0x278a5a5c3d30ba9 0x154459a4b4d8bb2 0xd04088816a966b) (w 0xe4455b823f0f02 0x160c0b28459071a 0x2d120b5c5870dee 0x210222cc2d905c2)) (q (w 0x2d1642a87818f62 0x178c3714b4f94fe 0x2d4e2718ae696a3 0x64c11589ad0f59) (w 0xc0c3c087c8935b 0x2d5614c831f04b2 0x12ba5abc78110c5 0x25c25acc005000e))) (q (q (w 0x1dec07c4b5b8c52 0x64c1588739010e 0x65459e4b5d8532 0x194c07c827f000a) (w 0x1e9c4aa877b13f6 0x1e364b887390f1a 0x1544103861b0ded 0x1d4c18389550f46)) (q (w 0x64c5ae818f12e2 0xd3414c831f155a 0x29fc2928abf0696 0xc1a59ec8630f92) (w 0x25544b8822b1676 0xa6418f85490aa2 0xc1a59dc34b069a 0xa6430281ff0f1a))))))) (q (q (q (q (q (q (w 0xd2c1a4834d09e6 0x1bdc32187c90c1a 0x186c49d862910c6 0xd2c1a68b3b0dee) (w 0x29fc2928519157e 0x218c3e4831f0dd6 0x13cc59e87b30e82 0x22f43c087cd1152)) (q (w 0x1e242fb83068f1b 0x2c9c0528089010e 0x2cee3a889550ed2 0x226a3c6cb450f19) (w 0x26ac59e8b5f8d92 0x231a59ec8550532 0x231a5b0c8f316a6 0x22dc5b1c8f3132e))) (q (q (w 0x2afc5ad4b658692 0x29fc292831f0dd6 0x2d9e3648b6496b7 0xc1c07c80bf01b1) (w 0x1dec3b689710456 0x16043a8895501ba 0xd241a682990aa2 0xfb425140bf8696)) (q (w 0x1acc30186e30876 0x246c48f85d70b9a 0x190c22889fb0ca6 0xd345ad895481b3) (w 0xbac06c40dd8696 0x37436488f3123a 0xd2c1a4834d0c36 0x1bdc18f86eb0c1a)))) (q (q (q (w 0x1bac55f84f3017e 0x1f3453f8525063e 0x1ed43ba8b6716be 0x1f2442a8863167a) (w 0x1e0c2c540bf89e6 0x154459a87610a4a 0x18642d785f881b3 0x1cdc4b88b270816)) (q (w 0x154437a875b12aa 0xd2c1a68299063e 0x2fe3c080be81bb 0x2fc1f6c6c91169) (w 0x152458340bf8f1a 0x16be23f858a8817 0x2fc22cc34908b1 0x195c499461990a2))) (q (q (w 0x1dd614886bc8edb 0x2cec3b480050149 0x3644aa47b58ea2 0xb845b240d992e2) (w 0x214430c86c9017e 0x12162928484817f 0x161a30cc1970569 0x235a593c8591016)) (q (w 0x2fc59ac8d30d92 0x231c45b8996817f 0x28ee51d80a4932f 0xc124d6c2991359) (w 0x21843d887c716ba 0x25545aa86f910c6 0x1bac29289ad12e2 0x154c14c831f14fe))))) (q (q (q (q (w 0x27c4ec4b3b8aa2 0xac418283030df2 0x213c3d887c5136e 0xa6418f8b3b10aa) (w 0x1dca4ecc5510aa6 0x276459ecabf13e6 0xa645ab86fb132e 0x226c45a887909e6)) (q (w 0x231c2718b46932f 0xa6459d89d9139e 0x226c45a887909e6 0x50c2928b5c96ab) (w 0x1f1c1638a7f060a 0x21843d887bd139e 0xc7c5aa86fb10c6 0x22d443c84f30532))) (q (q (w 0x1ec43e28b2896ab 0x2ca655f8855109e 0xc7c4cb88f316aa 0xb845b149978532) (w 0x22dc490899705b6 0x2cee4548b3a932f 0x162c06d8041091d 0x2cee4428b3a81b7)) (q (w 0x294103861101b5 0x1840318143027a 0x2d743f987670f46 0x1d3c3a9818f010e) (w 0xac4182830312e2 0x1f1c40589ab155a 0x21844338aa30f62 0x22f459d86fb10c6)))) (q (q (q (w 0x29fc3758525135a 0x18e2798299063e 0x1df400188bd13b1 0x29410385f70f12) (w 0x1de43bd87670f42 0x21c12c855301f2 0xc0c37c86fb031e 0x2ab40c982b1060a)) (q (w 0x1ec43e289b71356 0xc7c0318855109e 0x2ca2001c4f30532 0xa031c299063e) (w 0x36e4cb80630d92 0x96647e840b1195 0x4c3fe440b8d92 0x15b41af8aba8bef))) (q (q (w 0x22fc583831b0ae2 0xad404380a48ef3 0x22f43a78767032a 0x149411586c9110a) (w 0xc7c53f8abf0dd6 0xc1418189cf0532 0x218c43087b10f8e 0xb6c170840b0df6)) (q (w 0xa6418f899701b6 0x8ae030820681b7 0x214405f80db1669 0x14a439c8800817f) (w 0x2464364892c81b7 0x2d7205fc0bf0efb 0x1b2449247a1828a 0x24943648948932f)))))) (q (q (q (q (q (w 0x3e205fc0bf1357 0x2d3a045c1430116 0x26b648b81438a3a 0x281e53f8a070df5) (w 0x24a2551c51d0a9a 0x21444d686c90286 0x1b2448c4143817e 0x2cd40a1877c935b)) (q (w 0x2ca62a48b528287 0x22e447a88c902d6 0x226c0b5489f913e 0x202c44f854d116a) (w 0x29fc4278859136e 0xbfc37289210586 0x227e1a5834d0686 0x21644db880b02d5))) (q (q (w 0x22a445e8a7f109e 0xd0c17f86e51162 0x227c205834b069a 0xb6c1708851017e) (w 0x227c364814305b2 0xb6c16c80bf10a2 0x5ae3be814305c2 0x1b2459482c3140d)) (q (w 0x2a8c47a89291192 0xb6c170816b0efa 0x2cd40a180bf10a2 0x10ec25140bf9356) (w 0x117c47d87888287 0x140427f80f50602 0x5ae42a884f0f96 0xc84180c6290dd5)))) (q (q (q (w 0x22e605f88e8913f 0x22e2464c29f154d 0x2fe05f88e10d92 0x22e61a6834b12a9) (w 0x181247dc6c911c1 0xc745154a0783fe 0xc743b74a2b8532 0x1d4440185588edf)) (q (w 0x1dbe14c876e8ab3 0x200e09380970165 0x782553c1c9059d 0x56c28a4b29832a) (w 0x2d4e20a85069677 0x1a525abc0f10a01 0x2d5a309c4870c26 0x1e340014b578a3e))) (q (q (w 0x2d3a001c78d00c6 0x24b446b80031162 0x232c16c87788007 0xc16d88fd05c2) (w 0x2a8a3bccb2f11ae 0x24b43bc89291686 0x23f417088cb05b2 0x235c597800305b6)) (q (w 0x2cec28740039242 0xe7c1f483b88ef3 0x2cbe36480028f1b 0x2a3a59dc8830a29) (w 0x64c4b84b438a92 0x2572515c2e11456 0x1f841e34b5b89be 0x2cbc38f89228fc3))))) (q (q (q (q (w 0x280238fc003017e 0x63c1034a01863e 0x63c06e4b63860e 0x2a2434c40dd813e) (w 0x28ac13d86250f66 0xad234cc8b914f6 0x27ea515c023004a 0x208633083c51042)) (q (w 0x1f1c4d087a116c5 0x1bdc43188610f62 0x29ec3a986530f46 0x226c48f86110c4a) (w 0x149428e8879116a 0xd2c18f8a7f0dd6 0x2d1414c82e1167a 0x2b7437547a185c2))) (q (q (w 0x23cc18d88c6968b 0x1e8446283490686 0x1a6448f47a18692 0x1544292857f10f2) (w 0xa641708b3d0dea 0xac40c980dc8d33 0x20ac3e28a2b1342 0x215442b884f0f62)) (q (w 0x153418f869914fe 0x37614c82e1167a 0x37234cc9f30561 0x15245b088b51136) (w 0x3761a487270f42 0x1d4c5ae87a30455 0x247c0c785250c22 0x29fc37583050606)))) (q (q (q (w 0x1f1c51589a10326 0x218c43087b1139e 0x22d414c8b3d063e 0x226c4ec418f85c2) (w 0xa6459e8aa310f2 0x29fa0c9c2e1116a 0x64c37d422b93e6 0x2d120c7caa3031e)) (q (w 0xc7c37d8861139e 0xb6c0318b548327 0x1524551891716c2 0x374393818f0326) (w 0x1c7c00180bf165e 0x18e36b88608007 0x24640018b2f11a5 0x18c37d4003965e))) (q (q (w 0x122421b869480c7 0x3765938a7e817f 0x26aa0c7ca710b11 0x10f41dc41938006) (w 0x6c447c44378742 0x1b5e0c988e88913 0x9fc11883210dd5 0x18740ed899c8e3f)) (q (w 0x189437541db93da 0x1b5a190c3210f43 0x1bb20c9c19311f6 0x257236bc5270646) (w 0x5fc10348c589b2 0x25760b8838e91f7 0x2766297855b0b35 0x78c0f0824f04fd))))))))) (q (q (q (q (q (q (q (q (w 0x29c632386f893e7 0x2c9e03f80830b3d 0x5c4086809913bd 0x123429789d90a22) (w 0x20c02a85a0891b 0xe3202acb2700fe 0x1be203fc17705d2 0x27661a580838caa)) (q (w 0x2c9e03d80790d35 0x2952597c8150f0d 0x2d565178b3d93f2 0x1bdc52a864d125d) (w 0x2a1e0ca8a8696bb 0x166c2d0846b0529 0x2d8e0bb859a96c3 0x2d9607a80f10149))) (q (q (w 0x13fa5b3c78b10b5 0x212a5b4c84f0f96 0xc7c4a0806308b2 0x1374465445990a2) (w 0x250417f886a96d7 0x255443489d890d7 0x148c18289710f16 0x29fc19084f70a42)) (q (w 0x155c2aa831f0532 0xb6c59c88ca8aab 0x21a62a4886b05c2 0x116443484d11241) (w 0x247a22cc8510326 0xf8c0ef48698d92 0x14413d83af0d3a 0x1e3c05081bb0f6a)))) (q (q (q (w 0x25543ad87d70e6a 0xa6415a8a2b0f2a 0x169c2d48b1f0f62 0x14655281950b6a) (w 0x5ac5b2843516a5 0x255402887650fd6 0x1f2c3e288571512 0xa6415a8a2b109e)) (q (w 0x169c35f8b1f0f62 0x215455281950b6a 0x1ec03c869c80a3 0xc7c30e8b5f00a2) (w 0xb841a58349069a 0x295442b8a891096 0x26dc37b86530c9a 0x18c4348a01109e))) (q (q (w 0x165a028c31f10d2 0x28439a40638e52 0x1d8421888b912e2 0x2c7c51582b50d2a) (w 0x1ec454489b70b6a 0x215c427827b154a 0x18743758ad710aa 0x1bd418f8299032a)) (q (w 0x21a402883ed16be 0x188c08b80da82d7 0x1bac1908555060a 0xa644e787c714fe) (w 0x21c4ab41bb863e 0xc140c085a7028e 0x1f142da82b50606 0x21544278aa50f62))))) (q (q (q (q (w 0x11940ca861d0dd6 0x15f40dd886113b2 0xfb45af831f0532 0x144434816b1396) (w 0x146428819308b2 0x5ae0be8227040d 0x12320c0c0511669 0x25405941bb8ab6)) (q (w 0x9ee24f85a083bf 0x168407584a10095 0x8fc1a081370266 0x12e0bb82e90722) (w 0x1fe47e807f1195 0xc1a190c2e10f01 0x1e6c4b8811711f6 0x78c38f87a50f4e))) (q (q (w 0x654518862903c2 0x221445e89150082 0x216c53f86eb0872 0x1eb43db87410f8a) (w 0xb8418f82990f66 0x4405941e39082 0xedc43684bd08ea 0x1ae4145829100be)) (q (w 0x5d40b886f70c86 0x165c2d0802b0a92 0x29fc37585190c1a 0x1284190885510c6) (w 0x34c3958055063e 0x34c170804903c6 0x1cac02a834b0d26 0x1cac369807f0057)))) (q (q (q (w 0xd241a181810326 0x173a03fc8510dca 0x13940f140b38cd2 0x78e1a582e11242) (w 0x1a4c0c9807f16d6 0x3aa03fc8510302 0x12c465432182ee 0x64c01589208097)) (q (w 0x23f402588510302 0x1cac1a4834300aa 0xbfc42886e500fe 0xea015c1810326) (w 0x78a025c013002a 0x64c0158b6b0d26 0x25b2015c8510302 0x11c20140558b56))) (q (q (w 0x27c14e82b080ff 0xf8e0a6895483c7 0x55c06843ed88c2 0x123638e8aee88b3) (w 0x15562bb86850e1d 0x9444f68a790d2d 0x1c7e326861d04b6 0xfb4090822f12e1)) (q (w 0x1be437486eb0e3e 0x203c40a89b710ae 0x1a5c24383e10b66 0x19342d1861d0d2a) (w 0x25c41f64741806e 0x8cc1d681210e3e 0x276c37486eb0df2 0x273c4db899d0b66)))))) (q (q (q (q (q (w 0x20dc41a8833154a 0xdc32685a30c3a 0x146426d806287db 0x205442b86e9110a) (w 0x11f424589db10fa 0x18741f686950e82 0x131a031c5490c9a 0x22d445e83ed89aa)) (q (w 0x18e1e0854900c6 0x2a945448af50b65 0x18c37b886310ca 0x18e32685a30c3a) (w 0x10d4127812112dd 0x1bac59386970466 0x276c4f681db0dd2 0x273c544899d0b66))) (q (q (w 0x21844328aa500ae 0x19342d1861d10c6 0x11841cb83c683b7 0x10cc2bf8042878f) (w 0x16cc40a88570dd2 0x1cec3f887e3078e 0x18745938695156e 0x1be438f814d0b46)) (q (w 0x1bdc2308063006e 0xeba01bc64d03b6 0xe5c3f084350fae 0x2a944e785b30dd2) (w 0x118401b8837106a 0x1bdc2d1861d00c6 0x22a201bc64d03b6 0x18e55b804396be)))) (q (q (q (w 0x48411987310ec2 0x26743758b270d2a 0x10d44ee89cf106e 0x1d1440e8057004e) (w 0x1c7c01b85bd12b2 0x76c37c86f7029a 0xde30e85a30c9a 0x2a2a0edc3250601)) (q (w 0x1e22180c6f9034e 0x17a1cbc5a90536 0x144428b8137087e 0x10ce59785b2878f) (w 0xaba2bfc42f075d 0x2a943d885b50d82 0x9540bf82048e3f 0xb140a4835482ff))) (q (q (w 0x267c4b385bf0592 0x168c53581b1101e 0x8ec18b4255852e 0x2a942d943558622) (w 0x40c28a473b90aa 0x1d162f184068e83 0x14523b2c197149d 0x20f4427478188e2)) (q (w 0x1ed61ae8aa08f2b 0x16123ebc67b0e0d 0x13bc190458582ca 0x1f8e42a86ea8643) (w 0x1cba424c8490561 0x2d32435c5a70b52 0xd9c55e486d8cd2 0x23ee10c860490fb))))) (q (q (q (q (w 0x25660e1835f05a9 0x25b61ae871d1611 0x7144e5c28704e9 0x27b627084c893b7) (w 0x1c3a408c34d1021 0x99c0404a2b8a92 0x29e6195830e949f 0x2a2e40686c90ff9)) (q (w 0xd9c38e856b0e11 0x2af62ba850e9543 0xb221bec37d0b35 0xe642094af58f82) (w 0x203259cc45f165f 0x134c25e4b538d92 0xd4405d82c696bf 0x1e8619287a096cb))) (q (q (w 0x1ba25b5c08701ed 0x2db63138b1f086a 0xd44163814b0df5 0x2dbe32e8ab68297) (w 0x1b8a5b8c1d10ba9 0x1c9c5a84b7389b6 0x3c5a9888696a3 0x1562005c00d0016)) (q (w 0xc52006c6fb08ca 0xdbc18b400f843e 0x86430545598432 0x6e63c781b8910f) (w 0x16f25bac2690c09 0x86418b4b7788c2 0x2dee0e285d296f3 0xd4a5bec1710b31)))) (q (q (q (w 0x9bc0e94b7f829a 0x2e0e1b6870e9703 0x2e1617480c913d5 0x2e1e38786a50e11) (w 0x2e2628784790c05 0x2e2e212866d0c05 0x16da5c6c36d0e0d 0x1be25c7c3a90b4e)) (q (w 0x1ac43964b918cae 0x2dd2358c38d0712 0x4342884b7584e2 0x2dd65ba81d29727) (w 0xada5cac0370039 0xb5a15bc3270146 0x155c37d4b97819e 0x2e6e1ee84ce9733))) (q (q (w 0x27a25cec5710991 0x1a8c2ce49e98bb6 0x23ee33f88fa973f 0x1b8a115c22b1341) (w 0xb9c16a4ba18bca 0x64414d82b29747 0x20145558072974b 0xf401d82970532)) (q (w 0xd5c56a4aab8016 0x2cdc2df4ad585ce 0x115c1f14ba7835e 0x2ea6094810c87c7) (w 0x2c0a5d5c44b0771 0x1ba455f839b0a4a 0x952581c9cf0fea 0x4ac189425585b6))))))) (q (q (q (q (q (q (w 0x1c6c4e84bad826e 0x18c6005863093a3 0x17a4bbc00b12ed 0x2c4bc405f8016) (w 0x26ee00589ba92f3 0x2c3231ac00b0c69 0x2c3cc4b0d8016 0x150600585408f33)) (q (w 0xfa422c00b1089 0x2c447403f8016 0xf6005803c911f 0xea035c00b00d5) (w 0x2c033403b8016 0x224e005889280cf 0x229a034c00b00d1 0x2c44b48a78016))) (q (q (w 0x2cae0058b2a912f 0xf1a025c00b0095 0x1e04288400b8016 0x9c01285b8878f) (w 0x128439585a08f03 0x1c8414986bc975f 0x2ece3438ac29763 0x25ca5dac3670e11)) (q (w 0x160c2c3847f0232 0x189c51a4119890a 0x2ede0e285ce88ff 0x13942cb4bb98bb6) (w 0x12ac58b4bbb8942 0x113409b805e962f 0xddc037868e977b 0x16c43fa4bbf84e6)))) (q (q (q (w 0x20e12880829783 0x17a5e1c6830e1d 0x1822199c333066a 0x2e041684bc58436) (w 0x183c2fc4b8185a6 0x2f2614986b4978f 0x4940cf81e50711 0xb3c18783110312)) (q (w 0x1641ab82e50576 0x67c0938960833f 0x1b04159419f86ae 0xb8455a4bcb8b6e) (w 0x42c28a4bcd8532 0x2f4602b85bc979f 0x123a5e9c61d1061 0x1c6c35c47f38fe6))) (q (q (w 0x2f5e31386e897ab 0xc525ecc6150b69 0x109c2874bdb8216 0x2f7e33186f897bb) (w 0x19545f0c34f0df1 0x2f961d183dc97c7 0x7f40fd81850345 0x1886310873097cf)) (q (w 0x16ba5f4c1a50315 0x29dc37c45af8aa2 0x22de36488b697d7 0x22fa3dcc7b90591) (w 0x96c56c48b7916e 0x288a45fc6630df2 0x5ec2da4bed86c6 0xa5c164417b8b52))))) (q (q (q (q (w 0x2fc61ae870697df 0x161a5f9c66b0e36 0x187412a45879456 0x28ae00b80b484ab) (w 0x18125fac1bf059d 0x2bd44114bf78436 0xc7c3754823852e 0x2fe62a889fa95eb)) (q (w 0x160a5fdc31f1091 0x23e25fec54d0a3a 0x4c59548f98692 0x278645b89e09657) (w 0x2ffe46b81c71265 0x4400a80131089 0x540c34c01916e 0x300e45b80130022))) (q (q (w 0x2f9222cc09908b1 0x9a45a44be588de 0xe661cc857e9693 0xf8a2bfc2e712b1) (w 0x19d45dc407b80f6 0x25662d58a4687c7 0x2f1a448c4791121 0x1dc5424a478b4a)) (q (w 0xe379800280ef 0x1420c0c2a30301 0x76401540518de6 0x1a24038868a8057) (w 0x185e30b87648d13 0xa345c5f510fd 0x1bcc0c040038546 0x1460ec80508303)))) (q (q (q (w 0x2caa015c2a30055 0x33c2644765916e 0x2a16138876490ff 0x7f2595c04703f5) (w 0x5744c44bb9808e 0x132438284c7178f 0x2bbc45b84db0aca 0x110c1de4aef8e2a)) (q (w 0x1ffa602c403080a 0x22dc00980150022 0x30260bb859e980f 0x15dc605c3cf098d) (w 0x303e139868c981b 0x9cc3408367180d 0x1c1a608c7090e0a 0x1a043824c138d06))) (q (q (w 0x1a0c5614c158aee 0x304e1b98c129587 0x1e6260bc15f1509 0xb3a3ccc8b70432) (w 0x11242a34c198386 0x204c28b850f0256 0x119c21d84a49837 0x4ac2228546983b)) (q (w 0x307660e85170a1e 0xfae1f583f1089d 0x16ca161c2c31231 0x4402543f18b46) (w 0x2f1c3824c1f916e 0x432610c8b70e12 0x1c5c6104c238132 0x309e02c8546984b)))))) (q (q (q (q (q (w 0x145c287812b0219 0x23bc44a82549853 0x242446889051166 0x1e563ca86e8912b) (w 0x2372459c43f0855 0x12a2468c8df053e 0x1243a28405073e 0x2d442cb82fb05f2)) (q (w 0x22dc2f184a109d6 0x21ee2d2887a8e8b 0x13fc12f845f0cc9 0x26dc3e586fb0dee) (w 0x1b2436588e088bf 0x173423a89e08ccb 0x2632477c1610b9e 0x29cc4a94c2b8812))) (q (q (w 0x30be26d84c6985b 0x30c606581070135 0x2f92619c1c103f1 0x23c07b4c3589be) (w 0x3de0e18a22811f 0x163c0ba8b0d0d71 0x584168458f916e 0x1b542cb4a2382be)) (q (w 0xa7c1654c378db2 0x21844af42cb8692 0x50e23381429873 0x19a61dc15d0135) (w 0x179c35e4c3d8196 0x310633b8704987f 0x2daa621c66511d1 0x2dae28284ff028e)))) (q (q (q (w 0x1442622c72b1791 0x179c5954c4782b2 0x312608183149657 0x25542a985570a51) (w 0x8cc39c89711002 0x197c2da847f0242 0x1694518861512a6 0x20060b08c468a53)) (q (w 0x1ab62cd86ad0b31 0x1c3a611c1571845 0x33416b4c478d0e 0x26962f089a49897) (w 0x87a626c5df0b9d 0x10a2627c01b0846 0x2e82628c46f0746 0x1ca5d0c2f90e4e))) (q (q (w 0x22dc0098011002a 0x180c136821c80e7 0x14cc28a421d8c12 0x315652e8ad898a7) (w 0x22dc29e853f00bd 0x47455b832898af 0xacc2318149045e 0xb245d381dd055e)) (q (w 0x1edc56c85c1058a 0x20644cf89670e86 0x168c0ca85b7101e 0x1c3a0a4c2db0362) (w 0xb261b7830f04da 0x143c194c12b1845 0x118e2398517136a 0xb4c2e88bc70b9d))))) (q (q (q (q (w 0x1a845cf4ba7916e 0xcce45b83328d43 0x166c2cf84450529 0x1c1c54282d6973f) (w 0x15cc2ba8aba978f 0x542fb4abb916e 0x90c0d145f7916e 0x2f662d28bd898b3)) (q (w 0x22dc29b853300bd 0x4c01f85d298b7 0x22dc3b28011002a 0x84c081805e8ba7) (w 0x317645b830f0622 0x25da318c8b70c61 0x22dc02f4977916e 0x262645b898880bf))) (q (q (w 0x122018c8b70061 0x22dc05e4049916e 0x25e645b8978817b 0x18d24ddc8b71375) (w 0x22dc5864635916e 0x150645b8540961b 0x52457c8b7115d 0x22dc0084015916e)) (q (w 0x4e45b80128023 0x229a449c8b71125 0x22dc44b48a7916e 0x12e45b804a912f) (w 0x2ef2005c8b70015 0x19bc00848b7916e 0x83c1874bbd8cda 0x28c430a8a8098bf)))) (q (q (q (w 0x10344b94a818b4a 0xcbc196805e98c3 0x1abe357859a98c7 0x4a632c6870e0d) (w 0x14fc5864c67842e 0x195c39f888c98d3 0x21064dc88408e7f 0x143c081841f00bd)) (q (w 0xce402f49b98a22 0x176c5d843398676 0x2dbe32f8b6e9763 0xe34146813100bd) (w 0x202635c2f90716 0x1dc42c44c6d84c6 0x31be45784ce8ee3 0x31c63428687183d))) (q (q (w 0x1662639c9cf15f5 0x4b602d812d052a 0x73400986851309 0xf6c008803e98eb) (w 0x19f460f4c7787b2 0x3342674c798cfe 0x4400a87fa98f7 0x31fe13286b898fb)) (q (w 0x176c5d3cba715a5 0xc42640c1c705ce 0xd8416b4c8386ae 0x2a142e84c85819e) (w 0x2e5e1ba8b96990f 0x312c6388b250075 0x31c25cbcb9705ae 0xf6401f4c71819e)))))))) (q (q (q (q (q (q (q (w 0x322e21386029913 0x31ba646c1c71349 0x7ca637c01507aa 0x70c16a4c8f850e) (w 0x32458382ed115e 0x324e0e182d69923 0x165264ac4d31815 0x2d9c1824c97863e)) (q (w 0x175264cc31f15ea 0x30040358c6f059a 0xdd437f8c7518ee 0x322426746ff86e6) (w 0x1bfc3878c710a86 0x1c3c2e58c4a8dff 0xdd463b4c4b98f6 0x5c63d8c4b06e6))) (q (q (w 0xdd437f8a1886eb 0x2e5c262889886eb 0x1d9237fc1cf05ae 0x15dc60f4b978aee) (w 0x312e54e89a90af2 0x7425cbc579172d 0x3c44b44c6f84de 0xf6c0638c1e92d3)) (q (w 0xaea638c4c70992 0x32c2674c75833a 0x327608485109937 0xe92619c19b1865) (w 0x263c28a4c9f8876 0xba40bc4ca1878e 0xd5c084838b071e 0xcf429d852f009a)))) (q (q (q (w 0x176c0fd404d92f2 0xd7c1c8433d8526 0x9ea652c2871947 0x4c63e427b8e56) (w 0x6bc32d85be98fb 0xd141a389548cb7 0x30263958c08868b 0x329e02d805d0681)) (q (w 0x10ce30785a50865 0x32a60ae8157062d 0x18b458683331891 0x107c4494c498c0a) (w 0x11343014cab80be 0x14ac3958bba995b 0x48411780da995f 0x1a5437586e9090e))) (q (q (w 0x2d5449e422f8d2e 0x143a658c9431296 0x21cc2dc4cb38ada 0x32de4098cb2996b) (w 0x26dc49d8a711291 0x250465a8cb9901e 0x7040c5818d128e 0x16ca65ac5eb0be6)) (q (w 0x32f637d8cbb93f2 0x32fe4a289390b4a 0x21945448b410d2d 0x9dc65c88810df6) (w 0x32e42dc4b418492 0x15241a18b41031a 0x15244398cbf10e6 0xedc02f8cb10686))))) (q (q (q (q (w 0x2f142878549196a 0xc341ae8343074e 0xf1c18486cd0206 0xfe42634309996e) (w 0x105c65ac3b91683 0xc24237850d0036 0x1a2423d4309878e 0xd5c0ea4cb7978a)) (q (w 0x17742b68cb69973 0x204c1dd844307d2 0xc241ae801b077a 0x23ac14b8148996f) (w 0x230449a88d911fe 0x11bc1f64149915a 0xc261848cb70a1e 0x1cfa456ccbb16b9))) (q (q (w 0x15b418448c18362 0x2a94345893a8613 0x251c37d886316bb 0x62c0d286cf1292) (w 0xc342a485731972 0x1c41a185150a1e 0xeec2ec85e7178a 0x204c1d383bd00ba)) (q (w 0xeea65bc01b0612 0xc2400d8cb70bc6 0x1db63b6893a996f 0x251c5c889f90d15) (w 0x32e64a4893b1266 0x17643668343074e 0x143c20b84250772 0xc2465b835d0036)))) (q (q (q (w 0xdfc1bd86b89977 0x24ec43d894686f7 0x1b341d38bc510f7 0xd0c37d8863154a) (w 0x11c41ae89490a92 0x235265bccb71976 0x16dc34588e5032a 0xee421e8cb29977)) (q (w 0xc2400d8cb70bc6 0xfe41f484c68613 0x32fe2d585be996f 0x27fa517ca2f1279) (w 0x21cc2d94cc18532 0x330c51789429987 0x16c08683c6945f 0xc2400d80170772))) (q (q (w 0x64c486430980de 0x49e093810c9987 0x2414662c0371211 0x24166618193121e) (w 0xfe41f4856d098d 0x56428943098612 0x1bec4a44cc382c2 0x1ae2663c80f136e)) (q (w 0x27d437d4cc98e56 0x5c086851493eb 0xef44098cc300b6 0x1f1c4ff4ccb8036) (w 0x14602888e8999b 0x9cc667c26b0c09 0x334e0c9890a99a3 0x6c4407899f00a9)))))) (q (q (q (q (q (w 0x24fc4a289011102 0x15646d894b126e 0x42449bc3590025 0x183c4a149458a26) (w 0x28ba66ac873127a 0x15437d8863154a 0x335e2a48a2f9572 0x204c4a28161126d)) (q (w 0x4a4a2cccb0612 0x62a665c36f06e2 0x15bc2874cd9842a 0x336e6688309131e) (w 0xee402d810d1941 0x3376036801b002e 0x9cc66e83e91131 0x27d64fa894899bb))) (q (q (w 0x17a66fc5491572 0xe9c66f4ce182ea 0x30a466e8cdb0686 0x63400b8309131e) (w 0x1b4137826b0316 0x33761af805499b7 0x33444a286c919b5 0x251618488010026)) (q (w 0x25141848801126d 0xfa41cf83ba8613 0x336e22186b8928b 0x337e1fb8443077d) (w 0xeec1df8019108d 0x339601b894099c7 0x250a439c8730dd5 0x3aa673c93d145a)))) (q (q (q (w 0x132c04c8459024e 0xd7c1bd8ce98702 0x9cc66f89450d72 0x338c1fd83f904ca) (w 0x1e2c362437b80da 0x175465c478b93fe 0x25e04b812699d7 0x25141a183a719d5)) (q (w 0x28ba093c26f04e6 0xd7c09385dd0bd2 0xd0c1d3837b06ca 0x1454671850f0a92) (w 0x2502093c06d1026 0x218c552893b145a 0x2ae41bdc9490df6 0x28be1bf8ce8945b))) (q (q (w 0x1bc462c837903e5 0x17542f68a2f0d9e 0x49c1af8a510d8e 0x145467183f907f6) (w 0x1b4139826f04ca 0x337c4a288130612 0xde60c98902824f 0x5400888470779)) (q (w 0x211e409851487f7 0x330c4238cb307f5 0x10cc48448479026 0x64c35f86c1120e) (w 0x28b21bdc34306f6 0xdee1a1837b0bc2 0x21ea093c127108d 0xd640934433998e))))) (q (q (q (q (w 0x1b6c01d8b80908f 0x2dc243dc5150216 0xfe44474a2d8bbe 0x15b400a4a2f8776) (w 0x14540858a2f16e3 0x143c4238cc30612 0x32d2093c1271026 0x263c21e83a108de)) (q (w 0x2aac4ff48478a1e 0x203c3e286d11886 0x1fe430a85a50b66 0x540088073180e) (w 0x564423857306ca 0xd0c1d38ca101da 0x143a423c1270612 0xfa4ffc071131e))) (q (q (w 0x131c60f80cd07aa 0x10dc2874a2f8992 0xe9c65c85d91557 0x178c5554b818686) (w 0x307c2654aab9702 0x10ca5c0c56d18ee 0x223a659c5490bae 0x32d62b680150022)) (q (w 0x32ce65986c91971 0x1354663c0110bed 0x2aaa674c35f0ada 0x49c1a183a71966) (w 0x1b446694aab908e 0x27d60c689f49967 0x1fe42d286151979 0x325c4744cbd980e)))) (q (q (q (w 0x242c49d89471282 0x1be443089cf192f 0x175436886431292 0x31dc26a85f3038e) (w 0x20041a18a2f153a 0x13542f54ced86be 0x20046768a2f07f2 0x13445174ced86be)) (q (w 0xd7c6748cb499df 0x10ca674cced1002 0x1b242a483a70686 0x2aac674837713fe) (w 0x49c4008309108e 0x1aa219c1270d9a 0x223a423c98f0742 0x5465e49ff89aa))) (q (q (w 0xd742a4856d18fa 0x1b34423850f06b2 0x20042198ca10216 0xc241a183a7024e) (w 0x23a414c8304824f 0xdfc1be44339216 0x252402888d686fb 0x1a3c60040519216)) (q (w 0x131c271845886ff 0xa6464c4aab899e 0x1efe16d87be997b 0x23fc49a8acb11b1) (w 0x11c45e7493d927a 0x211c2874ce98022 0x9cc301484792f6 0x204c1fd851499db))))))) (q (q (q (q (q (q (w 0xfec448850e87f7 0xfee4098cc319da 0x25244a38ce51265 0x33c6668812699cb) (w 0x259400886c90bed 0xc2409383fb1002 0x16410e4cf399e2 0x33d621b8515021a)) (q (w 0x200467a83f91969 0x33d66788309024e 0xb4c173837d0005 0x27840398c1f18fa) (w 0xdf61bb850f084a 0xdf467a88910021 0x33cc36884b51886 0xc2409383fb1002))) (q (q (w 0x1d64008437d99e2 0x1d6600887fc87f7 0x2246139894f00d1 0x33ce2f185dd0d21) (w 0x541dd806b0ffa 0x2244301870308f2 0x204c6618bcf0a1e 0x1c0e1be81270612)) (q (w 0x17da448c35d06f9 0x1814034806b19e6 0x143c10984371122 0xc245ee897b1372) (w 0x330e400837d024e 0x11e400a89ff0eb1 0x200467484370c06 0x17de03585f68eb3)))) (q (q (q (w 0x177400e80371805 0x1fec3ff85f70bc6 0xc243ac83b300d6 0x330c6788ce9024e) (w 0x2244381880106fa 0x432093c7030d9a 0x339a184c12b02b2 0xdf64ee89cf0dd2)) (q (w 0x5842b983650029 0x1c0e00c83090a2e 0x33543accab91061 0x6418485169003) (w 0x20c609388130952 0x9bc139834319d5 0x339c37e89349123 0x337455c88011286))) (q (q (w 0x22442f185e90bba 0x2dc42a485190686 0xe9c381883102c2 0xefc25489451026) (w 0x92237ec1270892 0x9ac1a189bb13ea 0x9bc2ea8ab904ca 0x1c0e4bc854904e6)) (q (w 0xdea400c29114a1 0x5423c88010d9e 0x152429789790e06 0x145c363856f02c2) (w 0xefc00c83090dfa 0x204c4a28cdf0952 0xc260938449074e 0xdee4a38bd31281))))) (q (q (q (q (w 0x1bc0ac898f0a2d 0xdf666a837c8dfb 0xc24381c4b7024d 0x133461185168613) (w 0x20c603883769003 0x2002448c27318fd 0xefc21b85370962 0x11243c68b410892)) (q (w 0x268c1dc4801824e 0x33b400a8c1f077a 0x20040b085090ada 0xc2409384490f1a) (w 0x24cc24488fc8613 0x12263de890b11ae 0x20c2400c4790029 0x1be44a4483180de))) (q (q (w 0x23824fac84f136e 0x27fe48189250302 0x17a528c56d0025 0x29fc47445318a62) (w 0x57460f4b419216 0x330e254812698ff 0x330a66ec56f098d 0x1bf2661c127096e)) (q (w 0x15b460f46fd82c2 0x33b654e89a919d7 0x2482678c5e70771 0x16941bd47038e06) (w 0x584400437b9276 0x33444a7830d0a2e 0x3a400c3a10c12 0x994124400f86d2)))) (q (q (q (w 0x178c1dc4cf384d6 0x112425b83bc99eb 0xfb467584ca99ef 0x145c0078cd699d7) (w 0x25e402f8103026e 0x207449e400f8686 0x335455c875906fa 0x157423d405580aa)) (q (w 0x1523acc01506fb 0x1b1c2a3875906d2 0xd74344800f00b2 0x337c2f185e90bba) (w 0x112428c83a7077e 0xe8400d8703024e 0x330c40086fd073e 0xd64675400f8612))) (q (q (w 0x1c0c093800f0962 0x330c40086fd073e 0x195c49c400f8612 0x191c49740559262) (w 0x2f5202ac0550c9a 0x43400886790512 0x11246298963157a 0xeec2f8805b0886)) (q (w 0x3c4e884370772 0xc26008810c824f 0x19e4258c28b0d71 0x3c38d8b871576) (w 0x12a2093c12707ee 0xd2465c46fd8a6a 0x143a381c90b11fa 0x1d6621b83b90892)))))) (q (q (q (q (q (w 0x1d62400c4d113bd 0xd2447f492f996e 0x1c0c4a44931921a 0xc2464987029273) (w 0x56c65985db0ada 0x252402d8c531846 0xe9c21b83b90776 0x24f661184ca8e07)) (q (w 0xef4409851500b6 0x307c553888e93a3 0x15b42b884cb10be 0x242c1728192954f) (w 0xe9c49c4aa7954e 0xfa42ec85e7154e 0x49c007870307f2 0x27e443a4703925e))) (q (q (w 0x251c47e861510e2 0x1c0a4fcc90b1276 0xeea381c92f0ab6 0x24f2497c7030d9a) (w 0x204c28a805b07d2 0x24bc1fc86cd077a 0x307a381c7030dfa 0xb44167803b0392)) (q (w 0x234656088d08393 0x41c02f8b3100cd 0x264265492f81fa 0x24f628785151106) (w 0x3382553cc670c09 0x2af63958baf161e 0x64a5eac31f060d 0x1b441fb890b157a)))) (q (q (q (w 0x204c21b8cf1096a 0x49c3818603083e 0x17de00985f6957b 0x2af43378bbd0cda) (w 0x5c45d74abd8e06 0x33c41fc8cb31927 0x1de420f8813086e 0x33dc0938703157a)) (q (w 0x12262448862824f 0x1c0e1f483f919b9 0x131a55ec473131d 0x2af42874cb38ab6) (w 0x32dc2f94abd8e1e 0x69444e8898996f 0x308c04c80590076 0x56c36889a919da))) (q (q (w 0x17b44e88ca1196e 0x49c2f983e907f2 0x1a1c0e285d493a3 0x325c5ae8854996f) (w 0x15bc55e4b5d928e 0x204c3688b5c9973 0xe9c3ac850f0bc2 0xfe449e4cc399ee)) (q (w 0xeec409894500b6 0x251667b893d877a 0x2e042e485c51395 0x5c11080170996) (w 0x16c02e8c231106 0x8860ad83b90bd6 0x328411085e116b9 0x33dc4a284b50da2))))) (q (q (q (q (w 0x33dc4e883a71986 0x872110c127001e 0x174304877918ce 0x1f6c25483bd1026) (w 0x17541068b48843b 0x15c460f8c790c0a 0x8743ed84c71352 0x17cc2f683f907d2)) (q (w 0xc224a2c221024e 0x314c02d867f02b6 0x10dc1dc87590c06 0x8762f087db043a) (w 0x49c381c7030bd5 0x27461108945043a 0x18125aec10700cd 0x2a9c034420d841a))) (q (q (w 0x4c5ca8c7c9703 0x2e560088c071806 0x3392601c173104d 0x8844a2821d13a2) (w 0x9a42ea4127824e 0x180c1368608843b 0x49c37e893c8443 0xea093c1270d9a)) (q (w 0x22644224095812a 0xa7c47e46fd9802 0xe3c17b89f09133 0x4a43a6493d8716) (w 0xc1412b82068e9b 0x8c434a4945860e 0x15cc4c742318d36 0xd024e8c5110a2a)))) (q (q (q (w 0xf45d14c07847e 0xa0c1244ba38076 0x2e262128b888507 0x7c635881f1071d) (w 0x53c35286a70b39 0x314e2b08511125e 0x133a484ca551211 0x26401d4cc382ae)) (q (w 0x5d4611851099af 0xfe42ad8599099a 0x241a670c3f707d2 0x1a5a445c88b1212) (w 0x307c16a49078c22 0x156c28742d58eca 0x2c2638a8b089213 0xe2c1c782fb02f1))) (q (q (w 0x1c1c6538575149e 0x17a438b86cb0e12 0xeec02d805d0bc6 0x3c0938b09077a) (w 0x225644a88de9613 0x237e09386c91611 0xeea584c6c7024d 0x33b62ee8ceb8d92)) (q (w 0x257a46fcb0911bd 0x193416f834914c2 0x233c46188dd0362 0x6060c088e711c6) (w 0x19344af82db14c1 0x23ac47f89310362 0x243449a894311b2 0x1b2c09348c391a2)))))))))) (q (q (q (q (w 0x230c0c08894919f 0x12a4484418191a2 0x177446789051026 0x49c1dd85e30bd2) (w 0x73c16748c391be 0x49c36488c2919f 0x1ac0338b949187 0x1b1c46148dd80d2)) (q (w 0x19ac6554127824e 0x237e66c80129187 0x29e2471c71d0b2d 0x1a2a473c013042a) (w 0x15b447348eb9486 0x2f3c3fe850f0ef2 0x1b2c093800f1026 0xc5a254c6d10952))) (q (q (w 0xcb462f48e78436 0x17ea4afc05f126b 0x19c1bf4a438f9e 0x1a32530c06900d6) (w 0x1c243838573113a 0x2c26107818a94f3 0x743fc8b550ff5 0x237c0e5801296ab)) (q (w 0x2d54678c56d19b3 0x143c0d285490ade 0x1742f08bcf0ef2 0xe9c1de83bb1026) (w 0x2d5267bc1270952 0x2d561d388470a92 0x40c2f983b712bd 0x29cc43943b79942)))) (q (q (w 0x11d423c85d492bf 0xc64321895e94e7 0x8540f6830f04ea 0x32c4539801319b2) (w 0x15240e086cd1292 0x2d541db85e10eb2 0x3284084810b1972 0x49c00783a719ee)) (w 0x1740d28cf083db 0x176c5e787fd0772 0x1d6421b87790952 0x7b609381ed0bb2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1008898684031033397),(4,15089733908562725355524),(5,999919526484476058),(6,7748194934382456952470509958856710),(7,1062977619862528191),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,106663500726277),(16,145138219417609),(20,106663500726409),(21,76775939702581303783628841),(22,12080996517),(23,76171182144862936817508547),(24,13423018121),(25,1252017190694215698),(26,2089281327771555914135819929124868),(27,69827377897575),(28,106663500726289),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,7),(34,14228611241),(36,11275534473),(37,927837191354376338),(38,77380587503253490937290928),(40,9372063014105919160488),(41,15089778950057228369924),(42,1080992568865448047),(43,3449191),(47,13691617436),(49,1751943139087859728),(50,14942214005766452543494),(51,106663500832914),(52,106664373272722),(53,113812473921682),(57,927843789497942074),(58,873790697559441448),(59,23575750731575332442406918),(61,14462675240287337824262),(62,13423149193),(63,70125667436420724566597785),(64,1080961229026328744),(65,1720444884227596335),(69,1270064574820999191),(71,10404224894390134603803),(73,128149162370373057381564435),(74,106663500767381),(75,102265185853589),(82,1243008891927830546),(89,1085496718383702182),(90,954862087519248530),(91,954862087519273109),(94,1148549312122773662),(95,13577312605487772573765),(104,819742003801809042),(108,285878490688016073626736040033316445072090396727754756),(109,237712598388855283939478208516),(110,37782510954696407830143008),(123,104465886994601),(140,32154429949899951024864450106951626647544935792644),(145,130869614444426742494085140),(147,8707912661913830965434),(150,4868335444997579851766178946195605),(161,123159329726664),(164,623991299749885082857206480954),(165,115463853326510728799469599),(168,1153024870512320663),(181,1342130966160039973),(188,1008894837821505688),(189,195720317820963),(191,1342104577746755623),(192,5111761500859175565757355905974399),(193,126034132481866612198375459),(195,1035934577795940454),(199,14056855885013754445856),(201,1144037462735388731),(207,846779546565255325),(208,98967322140834),(209,98967590576290),(210,98967590600869),(219,10846928735012546469922),(220,14647174186978827886626),(221,9445872500154771898554),(228,62266837902639098355761298),(232,819750800968704162),(233,1035923583082487970),(234,1035927981531660455),(235,1035927981531652258),(237,208915598319661),(239,810733705035440277),(241,11363464596172608577555),(245,9445818464106941358256),(246,5030621960134914635275300977025218),(248,42540448221153377255048923220192600224),(262,1071986469458272429),(270,1071983718196175019),(272,129758144315567),(277,4612100382032457539620),(279,517290344743213578749265245873864907554820),(280,1657386792661942317),(294,1342104578082299938),(298,2535581006037317224051904484605958),(300,1117009811952025624),(316,4103490942438558604681512558470662736918396932),(317,8892344074404938490016),(318,1369121227842879528),(319,1369155862660497452),(320,1369155862660481064),(321,8707709975739732672676),(330,1080978823360118984),(342,633898146602654643770208157857),(347,93091900048575592447320089),(353,1008926177526521949),(356,1148539963388158127),(357,11437553315291882373142),(362,7600914343464887763102),(384,14094141235259371274279),(388,7600896323567142273179),(397,104465954168985),(400,9187491959788853690504),(404,121508518387863),(409,112162871140533),(412,13691756725),(414,8892371076208338976904),(418,118477608298068373619736582),(425,193137688850243785514731831302),(426,104466155413658),(442,140203236507831),(444,9371954912321699479720),(445,9298276037814301458500),(446,71939388288306286689861830),(447,76775645036653653402173598),(459,231452701007907),(460,178125917454405),(471,1459208065542299714),(476,112163609419970),(477,116561655931074),(478,116561924366530),(479,116561924391109),(483,120960977592474),(494,1035941177416278210),(497,132506654728361),(499,1477242806694649861),(501,71334740848004541286244489),(502,136904097571014),(504,195720318345284),(509,71032583247640517277892755),(517,117104364142616),(537,94909827262577441050689562),(539,13624737989),(556,100065961246871),(559,4605276765550311644441555680910001317462802438),(561,77077839544019370745839802),(562,210015244378174),(575,1603350193397932105),(578,12987070831177568460873),(580,948337031979757441085478518840),(582,17114603710),(583,12396716465226540220488),(584,65289632134584929007206536),(593,1008921229322191048),(594,1080987069898670284),(595,1080987069898670280),(596,8707912661913830965429),(599,1801489334542024722),(600,9445818464107209818287),(660,4237626170915343822404785250656909279457492996),(664,1013431426891743404),(672,139103322218668),(673,1040435979809480854),(682,140203236384958),(684,1148547110146531482),(703,100617059377302),(706,12987232960764153921616),(707,106394881037526130674597920),(711,633898146676455130864331128993),(714,1711436585461702716),(727,12987079838375816536096),(745,8781695141206715383966),(763,9150512908747482054802),(777,13577312605488443662409),(779,195720250826797),(780,11363464594523139973140),(781,4237314471934653280185028529401894961879760900),(784,117269973957713831009583108),(792,139104127639708),(794,139104396091548),(796,138554573168874),(797,1135043459767836859),(813,13208350698567593484329),(818,2039860),(836,1144046262788374758),(837,1603407919570575428),(844,14056689230934203318292),(848,72846599242925462586622112),(854,72846525401904322818277536),(855,596757527166580597898155270304),(856,5152356036069322127097291221696672),(866,237501088940082),(875,1711436584387567645),(894,71939609590682877617750162),(895,77077802691065817855353007),(897,77078171666485188935508165),(902,140203907596463),(911,15532644931812305838116),(919,14351864145614343290884),(920,14315015698961427202052),(921,14499438098204019703812),(922,1769969080590188548),(923,14647012050793696116740),(924,14794631044877875544068),(925,209464213651524),(926,4612194985665668808784),(927,572015983461122086),(928,990912328102273181),(929,3547433),(930,77380440019376194692219081),(931,140203706245310),(932,3252489),(933,140754603065527),(934,1153025970560802971),(935,14610163604140780027908),(936,14794640053176776130566),(937,14942204997467551956996),(938,129660688624812113319378964),(939,13577366650332568428592),(940,999919527222878402),(941,14610172612439680614406),(942,124825206662251983023669283),(943,130869835760325128897200163),(944,210015244394575),(945,127243058301481241373081635),(946,113261375971486),(947,3252501),(949,3252503),(950,1117021365884412015),(951,11363613216609780801565),(952,38387453493361539474391072),(953,93091900048575593386844185),(954,9445818463007429755053),(955,3219739),(956,120960977551519),(958,1835104),(959,1837518131560988690),(960,23891640325),(961,188180185373013794954013704196),(962,1825622385347197452350347825774596),(963,233103042428978),(964,231453774987314),(965,309514631529470910843974991898),(966,128106796474565),(967,3252519),(970,4612172461069388365874),(971,9445818437715440771232),(972,1071985916682657967),(973,3186987),(974,3219755),(976,1711436585461260333),(983,3416373),(984,3449141),(986,140204444467387),(987,3547445),(988,138665908974841367788668502024),(990,3449143),(991,2231320101671041938952978002493481),(992,3547447),(994,3383611),(995,3416379),(997,3383643),(998,5),(999,3416427),(1000,873797294629208116),(1001,3416411),(1003,1153061708111863998),(1004,3252549),(1005,1062978720179642575),(1007,65289410679062857581273238),(1008,1765453939715137602),(1009,230905831325756),(1011,3449161),(1012,3187019),(1013,3219787),(1014,3318091),(1017,14462751801482010001480),(1018,229254751731762),(1019,900826588974825544),(1020,1053948976305422442),(1021,1144020968852832382),(1022,136352462291090),(1023,1135013769598091388),(1024,123709756711062),(1025,98966449619093),(1026,873798394140835894),(1029,3514721),(1030,116561252991122),(1032,1720444883153936415),(1033,14228742341),(1034,3481957),(1037,1720444883153903647),(1039,9445818463007429746864),(1040,4685936919366223913033),(1041,13245014476742717653014),(1042,3383659),(1043,65289410679062857581273236),(1045,3481963),(1046,3187055),(1047,130857655943341),(1048,1144028117624897718),(1052,9445818460807802511536),(1053,9445579743636118282393),(1054,227055728476210),(1055,1058466322244468931),(1056,13171538251021392715817),(1057,9298240007917838893258),(1058,1071983717927633042),(1059,70730351792736861527957666),(1060,37782916629923850497703956),(1061,4612194957624632320041),(1062,1071986469458288813),(1064,124),(1065,8855509141296394911912),(1070,11437481256048577101871),(1071,104465954168979),(1076,16712073328),(1077,1751954682080706564),(1078,132506923622601),(1079,1157557611157856458),(1080,1720444882952609847),(1081,1711499815500619836),(1082,195720318378052),(1083,107603031895715890569510980),(1085,338959955884130913937631179519365517476002),(1086,17181958303),(1087,122060287697055),(1088,13135225823437870047300),(1089,1004404981955256466),(1091,1071985917487964335),(1092,109411956125732189210689610),(1093,115461271264297046370148446),(1094,1612358492768493606),(1095,118760276246674),(1096,9445818463005819003055),(1097,1085498367852232860),(1098,594280738954618922648581677114),(1099,8892402629444485013660),(1100,136351656140851),(1102,131403384914083),(1103,208915598368813),(1105,1008928922883293336),(1106,9187523498183606435976),(1107,1071985916682657955),(1109,8560293671679284551816),(1110,579425456306167770690660057156),(1111,140202699415726),(1112,1117015867520950365),(1113,1053963822665654466),(1115,130306960498860),(1116,118479416146543790858043398),(1119,1720571878760570927),(1120,4685954936513512267817),(1121,9408924974309382127772),(1122,127008694321353),(1124,11437553315291949621270),(1127,1040435979876753583),(1128,102266796671027),(1134,76776087785532469634416786),(1135,7600900822769125843102),(1137,9408852909568586088656),(1139,1058450378587398298),(1141,1035896640953155644),(1143,1071984270166974655),(1148,11437553315291949621286),(1149,1062978720179380399),(1154,628949711139082007739427618984),(1155,13577366650333441122352),(1156,123709823869130),(1175,589330793994154389098380648603),(1176,9297996782744386895935),(1178,104466155413667),(1179,927846539149467806),(1180,628949711434247930615824826436),(1182,77379517452468584166269083),(1186,6369414459848786694579663816376346),(1190,118760544854169),(1191,1071986469458452675),(1192,3121509),(1193,208915598762076),(1194,14462598659850004201478),(1195,1582191371073917402547305542893572),(1196,1612358492768493638),(1197,986402131136774339),(1198,9445746380121671336095),(1200,104466155479194),(1201,1148538865957069002),(1202,1148547112361484495),(1203,3383607),(1204,15121510078609214046209153087049875460),(1205,1062978719374139562),(1206,140202833830075),(1207,188181697009966716149051817988),(1208,14499483139698522718212),(1209,1582216129875072045039775274549252),(1210,8302025743848535490655),(1211,1071985916615409820),(1212,139103053766828),(1213,999920078253678739),(1214,3481959),(1215,4612194985665668710460),(1216,7010609527555657932954),(1217,1067474072664383642),(1218,130857387548838),(1219,1148554810352320734),(1220,131404995747998),(1221,3121515),(1222,1630371791967707210),(1223,128656686538949),(1224,1121523314097201315),(1225,1630365194897940522),(1226,1071985917487964323),(1227,17047691390),(1228,2711877),(1229,136904097570966),(1230,195720318345252),(1231,3383655),(1232,11363757331797856657444),(1233,117111478861974),(1234,127007083274406),(1235,38387453335714659312222246),(1236,127007888842902),(1237,2080894),(1238,16711942240),(1239,195719982514212),(1240,13208364209366475857993),(1241,1711436584387829820),(1242,140202431004822),(1243,3383679),(1244,8670969634721742938284),(1245,16980213949),(1246,9187564043772244574344),(1247,1013431976647631002),(1248,1058467972921188506),(1249,127558852329583),(1250,120409812099222),(1251,104465887043734),(1252,14496292887),(1253,8781505959233624285350),(1254,1040432681274646678),(1255,3416445),(1256,9408893440865653530778),(1257,129207314800794),(1258,15436775523),(1259,1603350194404778020),(1260,1720444884227678255),(1261,8781690615065019236521),(1262,3416421),(1263,123709756735638),(1264,113262516822174),(1265,130857454854345),(1266,1153061707843354831),(1267,140754603008207),(1268,1085498367583641769),(1269,102816686727318),(1270,122059280818326),(1271,196819494158374),(1272,123156108107928),(1273,752757008528485587979675664392),(1274,1716011112648785982),(1275,37782326334113491792052260),(1276,623996741834561761648833183812),(1277,1720444883556876367),(1278,986392784549527699),(1279,9372026969915737407656),(1280,1711436585461309493),(1281,210021687222382),(1282,1148554810352296158),(1283,130857723322411),(1284,210564866211932),(1285,132506722296015),(1286,999917878425231510),(1287,70124486727690471777525896),(1288,9445818463007429755055),(1289,210022760964190),(1290,127007083389081),(1291,117111277166742),(1292,140754602934455),(1293,1067476271016558792),(1294,122059818082454),(1295,8523395668385687912600),(1296,563012082405703716),(1297,122607896027295),(1298,1085495069048692899),(1299,38388006954229444257472567),(1300,193520556818449),(1301,954862087989067925),(1302,616566079247609626062098907298),(1303,8191327246863545155742),(1304,208915598762044),(1305,1711436585058926652),(1306,1603340847549096009),(1307,1612420065151172646),(1308,9445579743086698168480),(1309,188180185188519328770460614660),(1310,13577312604388260913200),(1311,13577312605488510935113),(1312,1607853793696514108),(1313,15385080012813586153514),(1314,209464213651492),(1315,1630365194897940554),(1316,486442641329111076),(1317,210563725279268),(1318,70730351788226115544768659),(1319,1080995314088116392),(1320,1004423125105139870),(1321,1121496923871953046),(1322,1720444884228071518),(1323,1612420071593664610),(1324,1711436584051974173),(1325,1612349146650828835),(1326,3137895),(1327,4685896365526550503446),(1328,76775645036653652596768914),(1329,12987016787982040137801),(1330,13208364209366475661353),(1331,195728975347780),(1332,130857655943277),(1333,1603340847884443689),(1334,117111277412505),(1335,1612350796187099206),(1336,1720444884228071486),(1337,127008559980710),(1338,4686036005156035477596),(1339,210564866080828),(1340,5192928280499046461523265005584547),(1341,21103076649220553042591711637287256068),(1342,1053937981860438183),(1343,1711436584052023349),(1344,563010433741979690),(1345,1711436585461702748),(1346,131405465313438),(1347,1603343596931948585),(1348,3481969),(1349,13020446866),(1350,1071984270166532259),(1351,14899937351),(1352,140204713033950),(1353,7010609521507941220505),(1354,1008921229187940551),(1355,140204712902846),(1356,1657393389933281360),(1357,140203907727582),(1358,127008492921033),(1359,140204444598494),(1360,17114603679),(1361,38388006895682099480059957),(1362,3449189),(1363,8781713157804248031390),(1364,1148554809949610206),(1365,1121518366294982811),(1366,11363464597822077575204),(1367,140203706269883),(1368,12212086874558538317828),(1369,15121652085187000624538223610226065412),(1370,32644797429120939409686569),(1371,14351918195407746891782),(1372,15705358435),(1373,1148554259388391598),(1374,77077655076579184211435710),(1375,1711436584387518493),(1376,102266795630643),(1377,140754603040943),(1378,140754603090095),(1379,1153061708514156719),(1380,106389051217826614434390085),(1381,13208440772759499759657),(1382,76775349875233827682164937),(1383,111225787599529900138831945),(1384,11585127268431583174682),(1385,127006345191593),(1386,127006143865001),(1387,4612194985665668546608),(1388,196819964190758),(1389,8892402627797768020144),(1390,131955623436397),(1391,1878054926790713394),(1392,68010268694084402667577494),(1393,1058459725174702275),(1394,9445854480807251869865),(1395,122060287697049),(1396,118760746279062),(1397,1058450378654703779),(1398,1720444883825385566),(1399,17114800353),(1400,71939757236704607144108230),(1401,77681785949480276899332272),(1402,1711436585125765173),(1403,1148547113099706558),(1404,210564866211900),(1405,1711436585126076507),(1406,855787295844130979),(1407,1058450378654703791),(1408,1044962120431952041),(1409,4649875533023661253661581927060078501000511492),(1410,14020088508102268952667),(1411,122060086370457),(1412,842268249215500451),(1413,1058450378654703789),(1414,132507057873052),(1415,9445818464107209818285),(1416,111225861386506745001287753),(1417,1085496718383702214),(1418,32519827679035182930103067644340899849279394332676),(1419,14647124667723489001476),(1420,128657827389637),(1421,16913473660),(1422,2039932),(1423,1603340845535633449),(1424,1657386792662081613),(1425,2072824),(1426,130857387450534),(1427,202317723713553),(1428,10920724722354997215240),(1429,72845197051658138817970329),(1430,9445737372922416595103),(1431,12175256455500821782597),(1432,1071986469458256035),(1433,106389641527148872808898592),(1434,1376296),(1435,10920972421984172711972),(1436,12175351037690066329669),(1437,67405731997307390244651154),(1438,1607854893543809118),(1439,16644915299),(1440,14020642490993509113948),(1441,14496292935),(1442,1711499814024224828),(1443,125736254805352517990801458),(1444,102266125508775),(1445,130857387499686),(1446,132507124949193),(1447,4612100382032457539625),(1448,1121528812863561912),(1449,136902218104978),(1451,104575662488404121520398365),(1452,219908366032931),(1453,136904701624521),(1454,986394981894971547),(1455,990909029500354708),(1456,633897843965317322347101356192),(1457,9445746397716005191833),(1458,93696436745360302324047897),(1459,3121467),(1460,14056842373115293614154),(1461,7018411948854286449054533474811925),(1462,14021128846211247677481),(1463,117572721930475793989894150),(1464,1004423126514516126),(1465,1153058409375604920),(1466,8707921675158453280930),(1467,13208364209366475989071),(1468,1058450378587496602),(1469,8781695141206178521257),(1470,8302034753247350751391),(1471,235232183842255729255432454150),(1472,589330793994095836804391616658),(1473,1148548761762881719),(1474,12550856857),(1475,1148550411768807614),(1476,1062978719441445071),(1477,1085497268340744399),(1478,1153061708312830135),(1479,195717969240100),(1480,1720444883825385534),(1481,67103500542394934978904210),(1482,628949711139081997844359790750),(1483,140202699243687),(1484,1720444882751307807),(1485,8486502186286791016598),(1486,120411020058774),(1487,633897843965326329546490314912),(1488,136905372663977),(1489,7158192485145163088018),(1490,1387139475112747028),(1491,8560329682882506596518),(1492,851282594758877330),(1493,130305551278274),(1494,995399983804268701),(1495,8892344074404938457248),(1496,9335137998565105336489),(1497,140754603008175),(1498,140754602934431),(1499,1071984270166581417),(1500,70125113957525223174865049),(1501,77380144799411771899814089),(1502,1085498917607686291),(1503,76775645059173299799933110),(1504,1878060973500547109),(1505,1148547112495464623),(1506,1062978718233223331),(1507,77380661222659848177696918),(1508,9445818464107210014889),(1509,107605761446326966176481300),(1510,32644797429122588677054489),(1511,990912328102273171),(1512,1896075923175522374),(1513,563012082405703748),(1514,94905288791508336031121434),(1515,208915598639181),(1516,195721459228708),(1517,986391685037899923),(1518,1058467972988494019),(1519,1720444883556614191),(1520,1720444884026318895),(1521,1720444884227645487),(1522,126457461932231),(1523,70124486750212318741995656),(1524,6641602579141110317219),(1525,4686036005154961473596),(1526,140200014848166),(1527,11437233557519181594646),(1528,140754603065531),(1529,140203907702971),(1530,855785096552456355),(1531,1071986469458370723),(1532,1720444883556900943),(1533,37782916625420250870333460),(1534,12987079853770187432016),(1535,1116993324109840424),(1536,1071983718733037726),(1537,65289410679062857379946644),(1538,70125667485961969869537416),(1539,9298010295745849467036),(1540,8892344075504450142361),(1541,122060287893705),(1542,140202229752009),(1543,8855513644349823500479),(1544,9445881522198507405436),(1545,1153061708111470767),(1546,140754603040975),(1547,1076482920313839767),(1548,855785096552505513),(1549,9298167941526634266821),(1550,76171182081805395611517137),(1551,113261375897751),(1552,1153061707239186583),(1553,102265051635863),(1554,1148554809076932759),(1555,9298167940976408625325),(1556,8191340768108593004690),(1557,1630414673927848043),(1558,4686036005155968368732),(1559,136904298971334),(1560,120407194763411),(1561,70126220762172394527023240),(1562,1121522765616734407),(1563,9187528011130492125392),(1564,1873567271356948535),(1565,860274950338150547),(1566,106663500832919),(1567,77380144848943669944123561),(1568,1153061708514443471),(1569,1474612),(1570,8892402629997261234345),(1571,1148544913472209071),(1572,72846562340426815028764842),(1573,1148544912868319406),(1574,1121527164602491046),(1575,7637866384454172639403),(1576,119860459299015),(1577,40047780603589299160594266091798675615),(1578,210563859537958),(1579,123709890928812),(1580,103915929772194),(1581,121510733455532),(1582,8670956115124821655739),(1583,855787295844180131),(1584,145655974592827369775372087065332959723524),(1585,13691756731),(1586,1153061707843092655),(1587,1058459173606678686),(1588,8892398125847408255189),(1589,77380439929292655125037225),(1590,1080961228892078247),(1591,860287595661549730),(1592,1040453574210207897),(1593,1878069771338784859),(1594,6936804533563641110676),(1595,1040440927007817886),(1596,1076489519061254295),(1597,122059079737491),(1598,1144027566728003710),(1599,113262516879511),(1600,132506654793897),(1601,103366643867802),(1602,12282282143),(1603,8818588629354134683806),(1604,127006948999314),(1605,1071986469458632899),(1606,127007083389097),(1607,6789190041979778793608),(1608,77076880191714403380699289),(1609,8892344074404938457247),(1610,122060086567113),(1611,114857251139427585899315380),(1612,37782916638932699019886618),(1613,122059079540883),(1614,999920078253678751),(1615,941365035351441603),(1617,9445561728687853133984),(1618,9445561728687785975968),(1619,1135019818724311220),(1620,102815747006615),(1621,8892402629446632571036),(1622,1071985918763180234),(1623,8892344075504651509961),(1624,76776087785534663959494724),(1625,123709756735686),(1626,8228234263951788228766),(1627,1148544911861473449),(1629,881484038617951225741583335492),(1630,4612172441275964235802),(1631,1612349146919657510),(1632,11585118262331840045082),(1633,122059079540891),(1634,8855274894738653503546),(1635,136353267695774),(1636,8892402629996791333040),(1637,1148531167496462499),(1638,126035128660099134898192410),(1639,1071986469458403503),(1640,129758144225455),(1641,9372063005309826138280),(1642,138554573144173),(1643,106663500800151),(1644,8523323606392395554974),(1645,77380144857966262630260912),(1646,140202431152326),(1647,128107333427397),(1648,70428231018297646760108218),(1649,7822320315492702863515),(1650,1144052860462170342),(1651,107603696185707707914534980),(1652,67405731997299143102152851),(1653,136902621044930),(1654,1121524415823651010),(1655,68010268667058955740266654),(1657,8707723493685574607012),(1658,9187564044324349452482)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438344,get4 s2438344 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438344 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a1dbc97b0ff9 0x33a4409815f0976 0xedc3fe810b179e 0xede0f6812711f6) (w 0xc5a25dcbcf0ff9 0x86c009895f8212 0x7b43ed88fb076e 0x17a0f6c127001e)) (q (w 0x143c288843d0206 0x211c58c84ba876f 0x23ac4a34b55824e 0x7b43814ca19276) (w 0x2af60078abc8e07 0x2aec33c871b0961 0x7b42f883f7157a 0xa2413a4abd8e06))) (q (q (w 0x4c33c8215037a 0x2af42f3843712c6 0x3c4e881090e06 0xeda381cb55024e) (w 0x15437b4935926a 0x213c55289b71102 0x854528488190aa 0x21cc18c8963861e)) (q (w 0x15241d38cb11102 0x24d458c87790662 0x3c0f68b550e06 0x15b446f4703824e) (w 0x1c0c1878afd005a 0x3c49a8b190ef2 0x1c0e0938b550952 0x49c5aa800f1269)))) (q (q (q (w 0x24fc475894a9103 0x24d618c8ca091d7 0x3c4b181ed074e 0x220458c877916aa) (w 0x1c8437841ed824e 0x49c38183311103 0x6f413a41ed83da 0x3c196830e8e07)) (q (w 0x7b409389b90426 0x42c2ac8ce8927f 0xc2c3044a518aea 0x10f462e4abd8a2a) (w 0x7b4093800f0976 0x32ac5098c7c8977 0x2bac25d48c39186 0x12ee0f68127001e))) (q (q (w 0xc5c109832f00bd 0x2af421e8abd0a1a 0x3c09381ed127e 0x143418841ed8976) (w 0x17402d88c2887b 0x1d642a4877919ea 0x203c4db806b00d2 0x12a43e88195135e)) (q (w 0x1d42eb8187074e 0x178c21b8bcf0bca 0x49c57581ed024e 0x33b446e44bb801e) (w 0x2bac0f6843d179e 0x15bc25d800f024e 0x10f458589b8887b 0x7b4093800f0d8e))))) (q (q (q (q (w 0x12ee3648812887b 0x10f40938abd03da 0x21ec4608804887b 0x1fe43fd818700ea) (w 0x1d62eb85e5179e 0x8ba0c3c5e319d5 0x1fdc42b88351622 0x21dc2ee881513ba)) (q (w 0x1fec323861111ba 0x7c01c87ff003a 0x2f3c1d384f30ff2 0x61c4b1801d9632) (w 0x7e2b78b190ef2 0x7c4238c5f076d 0x7b4093800f0d8e 0x1d400e401f887a))) (q (q (w 0x762b78b190a92 0x339a01cc18703d9 0x218455289cf10e6 0x23ac02a86f710c6) (w 0x15241d380391572 0x7c21e831919da 0x1c4c563403983da 0xeec2f481a480ab)) (q (w 0x1b5453c86c90486 0x15cc009805519da 0x12a4007801d0072 0x10f458c877903da) (w 0x7b43638127003e 0x7425d850e803b 0x88400a401d83da 0x17a00fc7791712)))) (q (q (q (w 0xe6105826d19b6 0x1ae203acc630491 0x24f20c3c46b08f2 0x3c2b680150512) (w 0x7c1d389350be2 0x741d085150ef2 0x11e458741ed8ab6 0x82c1428248845f)) (q (w 0x6c0d0822f002a 0xec42f3805f18c6 0x1de408181ed07ee 0x7b600e83a10a2a) (w 0xa2401c8935061d 0xe9c2f8856d002a 0x61c00a422f801e 0xccc187820b046e))) (q (q (w 0x7b411783b100be 0x1de400f8103001e 0x7b600e83a10a2a 0x540c38237061d) (w 0xa1401c8248830f 0x744539422f830e 0xfde1da86d2876f 0x6c0d0822f00be)) (q (w 0x40c2ed800f18c6 0x741d087790a2a 0x110c258422f83da 0x15b400a8675045e) (w 0x7b400e83a10ef2 0x6c0c3821e83db 0x61c1308038830f 0x3c0f6832b061e)))))) (q (q (q (q (q (w 0x7c28a81030ef2 0x235a01cc01d0742 0x82c5b84187832a 0x17ea117c05f03db) (w 0x185432b880f104a 0x251c49d89330d16 0xc3c0ff8ab9074e 0x9d221ec00f1292)) (q (w 0xfdc63144a98386 0x10f621e83f78656 0x8bc02e821d043d 0xe7c00d800f061e) (w 0xfdc21e86a50206 0x7c3bc85150072 0xa0a01cc01d0742 0x8be196821d8416))) (q (q (w 0xe2a141c72d1279 0x5410e81ef15e6 0x7be14682830aba 0x24ec4a08b3d10e9) (w 0x17cc00781ee843b 0x40c1da805f0766 0xc3a0f7c3b518c6 0x156c14143b58416)) (q (w 0x17c1d885f3050e 0x15b400a800f076a 0xe40f7863b0206 0x741d085150ef2) (w 0xcc444080398ade 0x183c10e41ef8072 0xc3a10ec93b1282 0x3c02f833703da)))) (q (q (q (w 0x145408180390ef2 0x234a0f6c01d0742 0xed64708283832a 0xfde134826d0ba9) (w 0x17ac198830f043e 0x7b402e83b103de 0x7c1cf801b001e 0xe600e83a10072)) (q (w 0xe2417389f91291 0x7be2f8829303db 0x15741c7828b0029 0x2104474443d8e56) (w 0x27e430a82e510ea 0x242c4a3893b11ae 0xb640f785db1292 0xb9449c41ef8d62))) (q (q (w 0x7bc2ec85e719a6 0x7be2a4843d0d62 0x4943bc8ba9074e 0x7c28a80191106) (w 0x3c00e80390742 0x5414381ec887b 0x7c20f6c5490aba 0x17520f6c1ed0e5a)) (q (w 0x1cb41c78a4f18da 0x7b42f685f319c2 0x1645d4839f074e 0x10f400c8883024a) (w 0xe400f8779001e 0x15bc00e83a10a2a 0x7c610e894883db 0x1c441d387210a92))))) (q (q (q (q (w 0x1de400f8ba90de2 0x6401c81ed0a2a 0x166201cc01d0742 0xb9c1c441ed8d5e) (w 0xe4287421d8526 0x145201cc01d0742 0x15400a443d99c6 0x1b2401c40558ae6)) (q (w 0x218c5528cba8963 0x2a1416781490dee 0xa2c36d86b90c86 0x1c9c365856d002a) (w 0xbfc2a4800f074e 0x24942f28cdf1572 0x7c258877900aa 0xe42eb801d0742))) (q (q (w 0x220a02ac0390d8e 0x16c59d41498e9a 0x1542f186c9077e 0x7400c83a10072) (w 0x12ee145838e80ab 0x157618782610715 0x17ce43a8b1f11a9 0x2a942f9887511c9)) (q (w 0x3354491887310aa 0x1b6c365855d0632 0x247a2f9c3a70daa 0x177c4928ab9115a) (w 0x12c45b88cd50be6 0x7c01c800f074e 0xe843bc80550a92 0x1a3a258c56f003a)))) (q (q (q (w 0x15c400a45f388f2 0x1b842d0463b8ada 0x1ca44418149024a 0x10f6036843c8293) (w 0x6466f81490a29 0x24120a4c6c90742 0x17a42ee86a58d96 0x18ec3648149087a)) (q (w 0x741d08039001e 0xefa0a4c4b100aa 0x220c02d843d8d92 0x293c38346af93a2) (w 0x1abc2f48717071e 0x220c5d48059024a 0x12c40a489d10aea 0x7c01c8019001e))) (q (q (w 0x143c02a801d0742 0x741d080390d8e 0x142c1aa8c5a803b 0x3c0938449077a) (w 0x88431d4039803a 0x15601c801d0a12 0x3282093cc630625 0x23a44a3890b063e)) (q (w 0x88625b801c8293 0x15bc2b8831103dd 0xe4285800f074e 0x151c09b813100aa) (w 0x7422482210ab6 0x7bc2b781f083df 0x7be02a8549074e 0x132a19bc3371301))))))) (q (q (q (q (q (q (w 0xe3c1c588a301c2 0xefc1fc87211376 0x14ec110839f0892 0xe431d82850a5e) (w 0x3c00e81ef12f2 0x15241d381f08073 0xe602a856f0072 0x7422485e30879)) (q (w 0x1b7c1c440558072 0x1b2401c40e1871e 0x7422483be83df 0x98407041f183de) (w 0x151c0988137175a 0x38419b897881c3 0x38436386a481c3 0x17a42ee84cb183e))) (q (q (w 0x7bc0f883f907d2 0x156c2b7856d0ae2 0x142c224800f00aa 0x1d2007c039003a) (w 0x84c57581a10522 0xec266403998c6 0x1e342634055807e 0x234c0d888f280eb)) (q (w 0x7be2c9838e81c3 0x7c648c848b1221 0x3c1df83f900e9 0x3e00e84490442) (w 0x7600a81090a2d 0x1d649989591275 0x82c01f83d50039 0x83e28b810b041e)))) (q (q (q (w 0x52110c05d184d 0x1e9413f42858842 0x198c55b427f956e 0xe8619286ec866f) (w 0x2e6a1dfc3590975 0x1e621f4c015183e 0x2f9426743f98cde 0x12c666883f8887b)) (q (w 0x14c225dc4dd1811 0x334457f45098a5a 0x14ee00583108a63 0x1a961968afd1611) (w 0x151a29dc3550a75 0x316c2848137087e 0x25ec1aa83110a2e 0xf0453746af8216))) (q (q (w 0x40c20d805e8d63 0xe9236fc5110a1e 0x282437c46e18796 0x181413886908ef3) (w 0x2f1410d818b084a 0x1e362b98c408d23 0xc3a3e8cc5b0a21 0xc5211ec32d047a)) (q (w 0x180663185150c02 0x22e23fbcc631905 0xa6418147eb8fd6 0xfcc26447f9863e) (w 0x20ac43243f3899e 0x1ffe24f805e8ff7 0x143a402c3cb007d 0x273c4a985191856))))) (q (q (q (q (w 0x6545ec48138f9e 0x211e3308b149083 0x156c58785090b2d 0x21de39584a109b2) (w 0x165a43dc52b1775 0x2cba440c4a109b2 0x8cc090845b1562 0x1a2c518898d086a)) (q (w 0x218c5528c2d17b2 0x1bdc43087cf139e 0x220e22e8b2e88b7 0x228e1d38a67001d) (w 0x1702456c52517ad 0x10e42d948b9951e 0x6bc3318ad89183 0xd642c7838e835f))) (q (q (w 0x123a461c66f0516 0x1b5c53d448f8fe2 0x127429c844e8fe3 0x16f224ec62b083e) (w 0x1b440c9445588aa 0x23566318c5c8a73 0x1b82300c1030c01 0x316c4dc48e5884e)) (q (w 0x125c1e78af091d7 0xd6c66349358cda 0x24f65c5893986b2 0xe249fc6d11241) (w 0x107c63140399272 0x331a4b1cbc515d6 0x24d42cf866f02e2 0x12842ad84d910ee)))) (q (q (q (w 0x4243bc5f10e56 0x274c18b85710432 0x1ff449ac10b0d5e 0x242c49e896311ca) (w 0x3c2f888770326 0x322c3fe4877927e 0x11845bf493d914e 0x218403a865b1722)) (q (w 0x24cc45e88a9103a 0x297403a465b9276 0x22f4442845b0dee 0x116e499893b0cae) (w 0x204c40e8acb0cb5 0x24ec32b85a305fe 0x13cc22d85491266 0x1b4465781928cb7))) (q (q (w 0x248432d890b12c7 0x251c43b845b0a92 0x21de46b85f109e6 0x14bc00180391215) (w 0x1bc45c588e912f2 0x127439089bb0d9e 0xe62f88877001e 0x2b2c16d81b11045)) (q (w 0x1341f988fd0172 0x1bc447489790522 0x152439083310d9e 0x21dc46b89330be2) (w 0x13224ec0391276 0xcc437889790522 0x1cfc0d888fd0e42 0x24ec43b88d7093a)))))) (q (q (q (q (q (w 0x220201cc9330072 0x1c8436781930a5e 0x6ea026c5491216 0x1c84367819309b2) (w 0x17c443b80391216 0x6ee28489b88073 0x180224ec1410b11 0x2c34316892118b6)) (q (w 0x235c32d80390c5e 0x258c490452f928e 0x21c2300c90b0a92 0x23f416c83430912) (w 0xcec51c8393071e 0xc7c5e6433b9216 0x13b4465833b11d2 0x24cc2848175175e))) (q (q (w 0x64a19dc90b11ae 0x2c34300833b127e 0x1aa430685f10c5e 0x242c4a380390d56) (w 0x21ec29c433b8a5e 0xcec22d85491242 0x13cc4a3852f1216 0xcee01c86a90be2)) (q (w 0x152402681030a21 0x18dc4bc86350be2 0x23a2026c33b0072 0x218c5528a6b0d9e) (w 0x24ec32b804d0dee 0xe4306833b0c56 0x145a01cc93311ae 0x12c400e404d8206)))) (q (q (q (w 0x4219dc4271716 0x133a244c6af1876 0x107c5e244b18076 0xbdc0bb83928a5f) (w 0x66410882488a73 0x2ef410683fa8333 0x26fc5ee8c53021a 0x83602c805d0a56)) (q (w 0x109c1d28a571125 0x4c3378aa68423 0x76c39846019716 0x228429489128c57) (w 0x1e0432b865d1176 0x27742a486151026 0x6643fe4529939e 0x1be20ccc21317b6))) (q (q (w 0x1b5c3f88731066e 0x66219bc5510aa6 0x198c4fa4637865a 0x196e3988a7b156e) (w 0x18bc147833b0c6d 0x218231bc54911d6 0x1fc419b80ed199a 0x2d0428c85250a22)) (q (w 0x22f445488850a92 0x1544474890b0532 0xad43d1816a866f 0x1fe4331811500ca) (w 0xc7c1a48a2715a2 0x326c3fe46ab8532 0x70c0df876517ca 0x3b40f9851713a6))))) (q (q (q (q (w 0xb6415a8755031a 0x1dcc05181690062 0x1aac47e8259160e 0x22a444285490cb6) (w 0xc7c2fa8933117a 0x154c2a882230532 0x21543d88859125a 0x196a12cc84f0f8a)) (q (w 0x11fc10882590a4e 0xcdc42a8aa500ae 0x3c49685510aa6 0x164317828f041a) (w 0x22a444285490446 0xe42f38915117a 0x242c47489330b46 0xd0c3068c98841b))) (q (q (w 0xa2410b87030c02 0x40466387fd0cde 0x107c212805f01fa 0x1f445ee850f01da) (w 0x242c14c820d18b6 0x248449f88e90c6e 0x8364a385490072 0x20a43988aa508fd)) (q (w 0x5fc54085fb064e 0x25440ed42178c2a 0x1e8c10b42598c2e 0x96c0a68065156e) (w 0x1d444686f908c2 0xbfc294881d10c2 0x245445e88a9110a 0x96449986570b46)))) (q (q (q (w 0x1fac20942179276 0x1d42fc86f908c2 0x213c02b882b136e 0xeb41d4885510ae) (w 0x85c485814915ea 0x195c49086d111d2 0x168c106893b0c2a 0x22f44998915128e)) (q (w 0xe42f384f31152 0x52644f87f080eb 0x131a106c1911289 0x156c268890917ca) (w 0x14dc28a42178a56 0xcde21382110206 0x15c40c689e111bd 0x16430688eb133a))) (q (q (w 0x265444b8605084a 0x42430045298436 0x85a31bc8e70d3e 0x196e49080390bce) (w 0x2c342138c5b0e81 0x229c49e87fd0c5e 0x190c1a189350d3f 0x248403a86f70df6)) (q (w 0xa3c18c81988d57 0x146462d86ed0c5e 0x42c4e989388333 0x228c19b85290ffa) (w 0x168c4318057154a 0xa3e49086ab1266 0x19bc66381611939 0xcdc0cc828f0cda)))))))) (q (q (q (q (q (q (q (w 0x218c02b8aa51146 0x21844e789330b46 0xe449089470d56 0x1ff431b869e8333) (w 0x228c19b8199126a 0x1aac4318057154a 0x66649089330b46 0x217c3fe84271125)) (q (w 0xd0c47e8b3105ce 0x1bdc37d88710c86 0x1b445a0428f8c5e 0x14dc1478861139e) (w 0xa3e485851918b6 0x27744e7847f0291 0x1d344518210866f 0x1ff4213886f0a2a))) (q (q (w 0x52442a8aa517ea 0xcdc404881d090a 0xd0c47e82e710be 0x22a444286fb10e2) (w 0x24cc2d18821117a 0x52649685e7122a 0x12bc0308007040d 0x1fe43c4809101f2)) (q (w 0x8463bd82991982 0x1e8c10886d111d1 0x227c36b87530e72 0x273c3e3833708fe) (w 0x5244318861154a 0x24842fa84f3051e 0x208445e88a9110a 0x1d44a389330b46)))) (q (q (q (w 0x24b401c85e7122a 0xe60cc890b0cb6 0x1d401c845b128d 0x217c5d1403989e6) (w 0x526173807597ea 0x7ca01ccb230071 0x163a0ccc2f3033a 0x20f2108c28b0cde)) (q (w 0x9ac188428f8532 0x116e0b08b2c866f 0x292294c62d0a5d 0xe44a4452f8112) (w 0x247c01b89228073 0x14b424d85968b1f 0x18de26c84c68937 0x2c0a32dc1bd191d))) (q (q (w 0x1a7e4e786eb054a 0x3392355c82f11d5 0x129420040398072 0x1c0e02b888c8daf) (w 0x1d06134818903ad 0xe23aac21317b5 0x1fb43d540399646 0x93c34b47d1965e)) (q (w 0x25f4544865115b2 0x1fc6061803a8fd7 0x1c6c411c56f0e09 0x7e213801e90df) (w 0x1a61b788a700d1 0x145c43bc3f30879 0x21ee2b7815d02b2 0x227e33c83730e0d))))) (q (q (q (q (w 0x2e1c33c887b07d1 0x22862b788230f1a 0x1e345c3867918fd 0x17f2451c82307e6) (w 0x7fc3f485fb1672 0x484119830f0e62 0x2f6401384350632 0x254c3458a310c2a)) (q (w 0x15bc45188a0804f 0x228601c871b0467 0x331a451c71b1589 0x19e438348bb8f1a) (w 0x24265868b8a91d7 0x22ee1b383651175 0x2152355c4250d55 0x1f3c013491397a2))) (q (q (w 0x145a013c9dd139e 0x4941844939887e 0x496288859d029e 0x16761b886af00cd) (w 0x1c3a49ec28d0711 0x107c656493f82b2 0x54c0ae80e892c7 0x26242318c1e92f3)) (q (w 0x2606139887b07e6 0x33724ddc4251085 0x27462de83c109a6 0x1c3a4c0c9810e11) (w 0x109441749f586c6 0x22262d5888893f3 0x118a504c2210a21 0x1c7450c446388ee)))) (q (q (q (w 0x1bc036868c9427 0x11cc1d2806a944f 0x11cc3464a3988ee 0x10d621a88c08d1b) (w 0x9f2460c7111301 0x1f4622982010fa2 0x331a4c0c4730855 0x26ec527c36506ce)) (q (w 0x331a4b1c70f12c6 0x2594288815906ca 0x228401c870f12c6 0x1f424b1c0391522) (w 0x275c4448993045a 0x215442b8aa51056 0x251c1bd8a830862 0x191430786970d2a))) (q (q (w 0xe221bdc9411276 0xaec04b8367029e 0x16540c682f30632 0x2a9442b89d7192e) (w 0x10244c688291056 0xdec28c85110a1e 0x204c41a869704ee 0x191448581d909e6)) (q (w 0x251c4a0893b0c1e 0x258c54889330577 0xbce45085ed0072 0x168c49089d10071) (w 0x1ba4499885500ae 0x146445089410c3a 0x251c17986430bd6 0x55c43b437b9142)))))) (q (q (q (q (q (w 0x331c1bd85110a1e 0xe417986810d06 0x1a0c6638367152e 0xdee17980390d02) (w 0xbcc2f588c10071 0x17b41bd82bb1142 0xaee49988a10072 0xbce28783290a2d)) (q (w 0x23a2194c463181d 0xca4384437b85b6 0x1c4c11943298e0a 0x195c49242338576) (w 0x2f941794431923a 0x277c2cac4c708c7 0xaec2f185ed89b6 0x223418088f28caf))) (q (q (w 0x204c40e88611596 0x2494218819305ea 0xc06481891d11a6 0xc023e8c6cb0325) (w 0xaec2f282330cae 0xc043e8890c8603 0x195c11982bb0bca 0x118c1f642339236)) (q (w 0xaec2f183019336 0x1b2c1bc42338466 0x8cc50285e507db 0x165426442338576) (w 0xc0432b823288c7 0xaea119c2bb0bc6 0x1c5c50c43018d96 0xd9c34080728b2b)))) (q (q (q (w 0x1c5c384870506ca 0x195e38b8c1080e7 0x1cf23e8ccc5121d 0x14b428748778c3a) (w 0x309426348c1883e 0xfa21f9c4df07e6 0x1c1443d8c1504e6 0x118c36e87090652)) (q (w 0xfc03586d68dbb 0xc04119890480d7 0x243c5a788da8daf 0x60447681811296) (w 0x1134320487b8a32 0x250c326894a920b 0x243e13781d6921b 0x240447682db1095))) (q (q (w 0x2aaa0c0c18111b6 0x236e288850f17ca 0x33c025835f0391 0x302c4ef83cb019a) (w 0x1b5c27582eb0c6e 0x12e15d82330bde 0x1efa0c0c1810fa1 0x23fc498890d0b46)) (q (w 0x247c0c088d91296 0xfbc2cf81770cca 0x12c4688c2f0782 0x17bc36b84eb0e52) (w 0x12e18082330576 0x12c2f486d908c5 0x1b7415d404b8576 0x8cc15d804b07e6))))) (q (q (q (q (w 0x1b2448d82bb0d92 0x12e15d86c70576 0xe4a0c0c4450d79 0x602098c1370262) (w 0x4c42a34181889a 0xa4c1f641318302 0xbe41bc41818262 0x1b2c02581810393)) (q (w 0x18fc35941818e4e 0x307c212847308ce 0x16c02c874d06be 0x2f9426780cf1846) (w 0x137c288850f11b6 0x60402587270dc6 0x24942c786cb0392 0x10fc5c941819236))) (q (q (w 0x54614898100b6 0x1c241b381c98022 0x19e450287130f1a 0x145a119c181130e) (w 0xfa40ac815d087a 0x3b428b847309be 0xd0c38287c51982 0x1994371870906ca)) (q (w 0x2d1215dc7170096 0x8cc18f82bb109e 0xca215dc1810cca 0x1c5c11982bb00e6) (w 0x212c46940738302 0x225415dc8e1123e 0x1cc16c82f505f2 0x1ce0c085950466)))) (q (q (q (w 0x1c5c03986570651 0xab2039c1810466 0x31640d18393048a 0xa4c0fd81fd030a) (w 0x1c943a285ec8303 0xbec371423380e6 0x2492156c72909de 0x1c5461043018b1e)) (q (w 0xca626d84c9185e 0xbe422c887b0a21 0x1b2c37182d905d6 0x13241948729055a) (w 0x1cc025823309b6 0x13bc17e86e280e7 0xbf654281fa8467 0xca635e881f0945))) (q (q (w 0x133a039c6c700e5 0x25121f6c4c9186a 0x193c4aa4087810e 0xfce17b8bb887df) (w 0x2cba21ec247116d 0x1c46274463885e 0x17b621788828b2b 0x32ca2f7c2e71949)) (q (w 0xa645ea463789a2 0x19e6528897a8caf 0x1a20ccc28d0331 0xa645fd40698d06) (w 0x8462c882108daf 0x4b22c8c7270e89 0x1a1c37f412d826a 0x1bfe00a8b948dbb))))))) (q (q (q (q (q (q (w 0x9fa2aec3590ab9 0x1bcc015407980f2 0xa6014806a8057 0x602035c10b0911) (w 0x2c9c13c41818e56 0x466514811884f3 0x182c668844118a1 0x27842ea8c0104d6)) (q (w 0x1f5c4f387050af2 0x67a13fc67b1046 0xdcc36e419f866a 0xdce2b88cb4866b) (w 0x1a7a244c65f0c35 0x111c252461b804a 0x1a7e322891c8cbf 0x4400a80131019))) (q (q (w 0xbec2788b508dbb 0x1aec50d86b489e3 0x178c2508a108e2b 0x6045d047458e4a) (w 0xbe4572418185f2 0x1c6c45d87088f7f 0x2aec52788ea8fa3 0x1e3638d87d10f1a)) (q (w 0x136212804d1211 0x1bdc1a18643114d 0x1a0c3cc47d18df6 0x88448247d786de) (w 0x1a4213860a9047 0x72034c6830432 0x15d42ce887b884e 0x167608488e700da)))) (q (q (q (w 0x1a6034810b0ab1 0x87a441c3710b39 0x24144c1489586aa 0xc0448d48b78c82) (w 0x4c665859c8603 0x864624459d80d2 0x14a419948bb8cde 0x19b40098109062a)) (q (w 0xcce10d88bb1892 0x23ca294c0e10e7d 0x247c49188d304aa 0x22d444d804511c2) (w 0x1bb244dc2ff1236 0x278416946998d32 0x22ee12388b685a7 0x23462638be50a1d))) (q (q (w 0x14c446cc2430349 0x116428b45318d22 0x131c26483a30d23 0x23b61b48c1891d7) (w 0x15b42b8801306e5 0x13043b28a5286e7 0x1442260c56d0ae2 0x1164459c5171166)) (q (w 0x13245f286909203 0xf3c4804691898e 0x240626384c911d6 0xdcc17788ed0981) (w 0x145a1b9c2ef11da 0x185448e44c19556 0x2ba24a1c6eb121b 0x307a4a5c88f01a2))))) (q (q (q (q (w 0x19bc4434963819e 0xc5231dc4270c76 0x70c0fd4337866e 0xb4c18d48878512) (w 0x1af2169c0c905e2 0x1a2439382930bca 0x1124226847b107e 0x40c3638547088a)) (q (w 0x10841ea85170a1e 0x23b45fa87651746 0xd5c42f82cf06e6 0xdce17589eb019e) (w 0x26e42268bc516e9 0x112646a805d083e 0x22e42618a3708f5 0x124c42a80571236))) (q (q (w 0x318c3b28943082e 0xe441c6828b0632 0x27c40d383010e4e 0xb3c2248ab90a76) (w 0xc6c4f580cf1246 0xdcc1ab86c705d6 0xe44393830086e7 0x98c134831713e2)) (q (w 0xc6c1b9856d05aa 0xbac4f580cf059e 0xea16ac3570d8e 0x40c28b83ed084e) (w 0x274c1f443738a8e 0x24d4085835b06b2 0x87c21f8126882f 0x1b40848067003a)))) (q (q (q (w 0xcbc05b444980de 0xdcc46d44938136 0x130e363830086e7 0x18b4260833b007d) (w 0xcda19dc373083e 0x62c55581d50016 0xccc02681a507ba 0x105c19d801b0436)) (q (w 0x42026c8db0442 0x15c42b6893506b2 0x4c1ac83f88667 0x18ec199880d0677) (w 0x130c026856d0ae2 0x136363804505aa 0x25449a835900d5 0x69444e437380aa))) (q (q (w 0x14c43cc823d07f3 0x32a436586ff06b2 0xf3c1e583730436 0x105e26f84c70992) (w 0x237c22588e5111d 0x17420f81a50c12 0x8643cc88d5150a 0xccc36586ff06b2)) (q (w 0x11420b856d0ae2 0x105e02684df0d8e 0x14ec00b835b01a1 0x302c475845906e6) (w 0xcec44743738992 0x15b42b8863b0666 0x137c20b84f106e6 0x13636382d5009a)))))) (q (q (q (q (q (w 0x2072199c03f0961 0x22d448e85bd004e 0xa2c35c86431236 0xf542268445002a) (w 0x40c55585470782 0x1abc224853b0666 0x1c9c46d822109e6 0xb5436389230986)) (q (w 0x2f6a19dc04d1572 0x1302005c10b0016 0x2c199828507aa 0xd6c1ac83e9043e) (w 0x236c110804d0676 0x2562005c6c705aa 0x249448e8027103a 0x2aac1e0891b116a))) (q (q (w 0x1b1c49184f30a76 0x9e0268ab905aa 0x2f9406884e3098d 0x62c186851707da) (w 0x9c1ad835903aa 0x1b2c0d2800b002e 0x11416a88db0442 0x14a448e400b8d8e)) (q (w 0x246a013c9251236 0x1524013433b8862 0x13402282d50016 0x240427883008017) (w 0x137c363804d05aa 0x131424940278016 0x42c0088c05066e 0x1362b8856d0032)))) (q (q (q (w 0x318c19683f903d5 0x8541ac828b061e 0x124026894b0026 0x226c39384f10bc6) (w 0x9c2b685710d96 0x114363800b09be 0x164320400b85aa 0xb744d3402780b6)) (q (w 0x1c5401882fc809b 0x2e8414985e509c6 0x130c1bc872705f2 0x2c03985710ada) (w 0x2e841bc42d58d96 0x1b2c16a84df0986 0xd74384400b8016 0x15bc3da807285ab))) (q (q (w 0x21ea005c00b05fb 0x19a1b9c06d00de 0xdcc08486af11ce 0xfb6429838a86f3) (w 0x68a1fcc5090dbd 0x2be437d4417848a 0x60411980308863 0xde20c0c7250bca)) (q (w 0xa141be42338ac2 0x16621bec4950792 0x16ac2fd43c981be 0x23741be86fe8927) (w 0xb402f86a5045e 0x17429689b886fb 0xdf2294c8d50963 0x42408186890c72))))) (q (q (q (q (w 0x14ec3578529061e 0x57429d437d98c6 0x11a42cf45298212 0xd6434883e902ee) (w 0x318c107830f06ae 0x23445f2852d0a12 0x83e2ad84c90a52 0x126c60f835906f9)) (q (w 0x1ca41078c0b0b22 0x136c61784c90a52 0x1b2c363800b0ab6 0x83c2ad8072841f) (w 0x1742039c2fd0016 0x1732107c5cf08ee 0x173217ec47308de 0x174a1bec5d1150a))) (q (q (w 0x173c0e5818912be 0x126e323891c88ef 0x1bf2294c68f1459 0x19fc0094531990e) (w 0x177c5804561914e 0x1734138868e8ba7 0xfc29845fb8ba2 0xde447d80150026)) (q (w 0x4c19946098d5e 0xde447d863b802a 0xbe40fd46898d5e 0x71414381f48d23) (w 0xf5c4ad46a585f2 0x1cc5308c1b0dbf 0x1bfe36a838a8dfb 0x2f742ff88a70665)))) (q (q (q (w 0x1cc34488230a1e 0x1b642fd46898d5e 0x1abc3448c89098e 0x69241fc0730d8e) (w 0x854187832d008a 0x14ec084837f19b2 0x1b1c3658689107e 0x28e42e6468980e6)) (q (w 0xb3c36c81cd1836 0x133c27180d105d6 0x1a2403783db098e 0x34603986c70d5e) (w 0x2c3442281031381 0x182635786090cd2 0x4241be83a3007d 0x1742344c50f0a22))) (q (q (w 0x1c5201ec03d007e 0x541e6828b0cea 0x1a24110844906fa 0x1cc2eb8609007a) (w 0x112639386c70d5e 0x289400981090a75 0x3442eb8a0b0892 0x1fec37c40d180e6)) (q (w 0x26242e744498bf2 0xcca29dc37d13c2 0x151c668813500d6 0x144421f84271046) (w 0x10fe36380d10a2e 0xccc5ee882312d5 0x34421f810b061a 0xd6c1ac837f0d8e))))))))) (q (q (q (q (q (q (q (q (w 0x24da21fc0d100e6 0x10fe068843f06b6 0x143a304c9391499 0x1cc3ed84251046) (w 0x145c08586fc8ff7 0x1bf621f86c70ff6 0x11cc17e846f1459 0x34403983570dfa)) (q (w 0x2fa2239c43f00e2 0x143c28b8221061a 0x19f44ca42218d96 0x145c1ed8aaa861b) (w 0x11ea37ec07305fa 0x177c11085c90b8e 0x11bc263422180e6 0x307437e86d90442))) (q (q (w 0xd5c3638473087e 0x1094186422181a2 0x10fe1ad853a861b 0x88406880730bae) (w 0x1cc11085d71416 0x42c304897a81a3 0x5433f88428443 0x14ec357803d084e)) (q (w 0x11bc1ad823288df 0x34436380730962 0x1b54277859e88df 0x19c0358153016e) (w 0x1b1c03683730466 0x1ae0dd80590d96 0x8ce42284271085 0x1d54008843d11f5)))) (q (q (q (w 0x1714617437392f6 0xa5403583730466 0x34436384b10376 0x1ae039846f0bba) (w 0x10fc119c3790ac1 0xdce03986c700d6 0x4c66c824511f5 0x1b5436c8b9f02a6)) (q (w 0x177436382330376 0x344039806b06e6 0x318c63581a080d7 0x14ec31c8729045e) (w 0x14b4284801d00da 0x88401f86890746 0x1b1c03985fb0d96 0xc4a119c06b01a2))) (q (q (w 0x1424294820b19e6 0x18e428b85110746 0x177c36581a10d8e 0x4243fb822114c2) (w 0x174117832d06fe 0x8840d08a6107f2 0x8cc31c85df0d96 0x344363806b00e6)) (q (w 0x1b8c1fa80308343 0xab40d282f903f6 0x99c18782430e52 0x1b2c2fd853b08ee) (w 0x4c0e5821519b2 0x85600d88b30212 0x6960d282430ab9 0x8542ef86d50db6))))) (q (q (q (q (w 0x22cc084801319b2 0x34403580730d96 0x1812035c1a10036 0x6ec0d0c2130c5e) (w 0x14ec18741bb8cd2 0x82e2eb806d0416 0x541ad815115c1 0x14b463182910416)) (q (w 0x88401e868907f2 0x1ac0dd87250bae 0x22ca01ec07301a2 0x6c51280130212) (w 0x1ac2eb81bb007a 0x30ba01ec0d100e6 0x126c48f406b87b6 0x1cc035803c82a3))) (q (q (w 0x9b42e7403d81a2 0x98c2e740d184d2 0x225418b41bb84ce 0x85663b837c8417) (w 0xcda117cc8906f9 0x864305850d1176 0x1732119c8fb0cfe 0x27f2131c47508f2)) (q (w 0x27f4117437381a2 0x98c29d837f01a2 0x113a117c073007a 0xfac1dd855b094e) (w 0x18e446c82f903f6 0xc3c285850d18c6 0x6c66c81cb062e 0x6ec1be86cb045e)))) (q (q (q (w 0x98c29d837f01a2 0x49a068c073007a 0xfdc1d2850d0836 0x1b7c00a8c8906b2) (w 0x54437b41278032 0xc644a1884f136e 0x42c2b6837f066e 0x2494491812714c2)) (q (w 0x18e4007803d0a92 0x3362007c07301a2 0x1b6c2b6837f034a 0xf4365800f0daa) (w 0x1b1c03980d10bbe 0x223c1198012801f 0xdf41ec84bf126a 0x1bfa068c2630a76))) (q (q (w 0x22dc1ab82eb0616 0x27e40e8860b10a6 0x29cc23884790fb6 0x49e36382330bbe) (w 0x1b720a8c48b0e79 0x1b1c0688233024e 0x346039803d001e 0x8cc068830d0025)) (q (w 0x3c363803d00e6 0x1bda007c03d0ae2 0xdcc40640d194ee 0xdf41ec853b042a) (w 0x3c2eb803d04c6 0x2894009412780e6 0x175c1318127034b 0x3e039803d001e)))))) (q (q (q (q (q (w 0x3a093c06d0415 0x1732007c03d0ae2 0x311a01ec68507ae 0x1a1c23b41bb86de) (w 0x1ed210ac0131996 0x182a117c00f0ade 0xe8c1be42338cfe 0xbbc5d3430b85fa)) (q (w 0x19fc5db42ef838e 0x1c5c2ba8bb4861b 0xdbe21b860a866f 0x1aaa1b9c64512fd) (w 0x275a1bfc5730d02 0x20d456743bb954a 0xe8c2e643d79026 0x1c3c0ac88b30a2e))) (q (q (w 0x7601e801c87d7 0x10ac459805b1845 0x18544a3403d85e6 0x5444a342f39276) (w 0x54648a892d1282 0x721fac16d1525 0x760dd8759086e 0x311a1fbc6df0029)) (q (w 0xc7c4bf43f986ca 0x242c474848b087f 0x24544968941128e 0x79c124444f99aa) (w 0x251a0f3c28d0712 0xfaa124c9411442 0x56460043eb80de 0x19ec4b2851107f2)))) (q (q (q (w 0xd9c600446f95ee 0x2bdc62d89f907f2 0x11be23784718cf6 0xccc0098685155d) (w 0x6ec4bd8109050a 0xa162b785110a1e 0xf6c26b8459099d 0xd8c04b8c01097a)) (q (w 0x15bc288874702b2 0x171466181c882b3 0xa141fc81590d0a 0x15bc2878511086e) (w 0x546321815082b3 0x30041ed84b3098d 0x15bc1fc874706ce 0x146429a8cd502a2))) (q (q (w 0x1d1a0a8c6c902b2 0x2f401f803d1996 0x2640ab83db07b2 0x15bc40089bf0c6e) (w 0x2662b78aae807f 0x144434481090429 0xfdc05e853082b3 0x4241aa40bd8d0a)) (q (w 0x56462d80bd06e2 0x7404c86850442 0xfc0a8856f0376 0xfac1fc8c00803b) (w 0xf6c2e640998ade 0xfc0a88099017b 0x1b34368844e8133 0x190c00e803f0d92))))) (q (q (q (q (w 0x41c459401d8132 0x74338886e807f 0x742b7846e803b 0xe346038390803b) (w 0x54638d87088133 0x19141eb415986ba 0x1b344a3878d1282 0x245449d892d1266)) (q (w 0x8562b7801d0d92 0x24fa110c2c90d19 0x139c5b14285944e 0x7241b381508593) (w 0x7410b821482a3 0x85630686068393 0x85e34183650e1d 0xfa21aac56f0392))) (q (q (w 0x1b341ae837906fe 0xd542b781c9003a 0xde62458a9886ab 0x14441ee81571369) (w 0xd9c3a343d797ba 0x3f4586892e87d3 0x2f742878511083e 0x1b438e812481fb)) (q (w 0x72410b8cc6824b 0x32f21f5c6c90ade 0x23a41a183f78c3a 0x1b443a3894701da) (w 0x1a0421285350a2e 0x15bc0e483eb12ca 0x1b244a083551216 0x15bc1eb81c887d7)))) (q (q (q (w 0xf5e00e83eb00de 0x5ac1918113060d 0x1e744b8858d053e 0x202c4fa895511fa) (w 0x190c32786510f8a 0x1cf41d6884f10b2 0x18745e982490dd2 0x316c29a8223128e)) (q (w 0x17d42d183d70a32 0x22a4442856f0392 0x24cc1aa890b117a 0x2504496848b003a) (w 0xfac09d86c9122a 0xa5409283ea803b 0xd54460852b12ca 0x762b7801d0392))) (q (q (w 0x4961b286830e15 0x76364878d0039 0x72605584e90979 0x9261cc899908c5) (w 0xc1e2fc898b10e5 0x1024541898b1319 0x42428885170a32 0x2abc3218685198e)) (q (w 0x1b244a389410376 0x20ac124898c8377 0x16945418bd310ae 0xc641108aae8493) (w 0x14642878409060e 0x20d434a84830492 0x6ec49986451026 0x169430786cd128e))))))) (q (q (q (q (q (q (w 0x13cc49d8941125a 0x15bc00e83df0d92 0x88600a80288377 0x16c20d80670219) (w 0xc8e17b87de860f 0xd5600e856f1539 0xd54142809716bd 0x742b785110376)) (q (w 0xdcc229824887af 0xd5449986451112 0x325c18f88571056 0x250447489471216) (w 0x146429a8cd51276 0xf7c36484f307ae 0x325a124c1bb003a 0x169430786cd0e76))) (q (q (w 0x9241d3893b1282 0x6ee36881bb0d92 0x2a8404b424992da 0x26fc27284bd0492) (w 0x6ec2af852b003a 0x263c24a88e2812f 0x157c272850f012e 0x25e00e81bb0a56)) (q (w 0x2e020ddc6d11005 0x1644218641084e 0x70c5f6424980b6 0x167461184c886ab) (w 0x72425e8029015e 0x107c5ee896509d2 0x1444366850f012e 0x200c5af4029803a)))) (q (q (q (w 0x742b785110052 0x1b4034810c8053 0xa6368802880d3 0x882086c217012d) (w 0x741bf859d1106 0x109461441c9812e 0x168c489422180de 0x190c4a389331682)) (q (w 0x239402a801307d2 0x88425283ff0782 0x146400e81c90096 0x12cc08685350a66) (w 0x25c2b7802908e2 0xd9c008404b8d92 0x72604b870f13f2 0x7243408c310021))) (q (q (w 0x316c08684b90096 0x1b4404b856f0052 0x12e1bf82208053 0x14442fb81570991) (w 0x12c25b84b5042e 0xecc04b86c90ade 0x42014c01d0052 0x134c26480cb042e)) (q (w 0xa404b801d192a 0x92403440298ade 0x166a025c06d0d06 0x13942fb814f0e3a) (w 0x25945ee804b0d92 0x26fc00e86cd0a56 0x12e04b80290abe 0x19e408382170611))))) (q (q (q (q (w 0x26fc4b2804b0202 0x25c014855f0a56 0x12e14484a88053 0x2282034c8a30051) (w 0x13a403f40978bb2 0x15bc0ac802880ff 0x40654d80288197 0x404014867702a1)) (q (w 0x32e2b780690196 0x1ff2080c2910d69 0x3f400983fb17ba 0x1a42b780290cd6) (w 0x1a606589650d92 0x316c586871b0201 0x1b2404b80690a6e 0xa4065866b003a))) (q (q (w 0xa60f8891e803b 0xd02034c5e116f5 0x318c19c8247025e 0xc3204bc38b0722) (w 0x15bc1fc40cb8bbe 0x41e00e89208203 0x74083810100e5 0x4360e0820e8203)) (q (w 0x75a097c1b515b1 0x7420a7c3f3030a 0x194409741518312 0x566008863a825f) (w 0x10aa0e4c0c713d9 0x22cc6148011060e 0x279400a80130022 0x8bc03981010ade)))) (q (q (q (w 0x41c38b8107003a 0x247c014873c8203 0xcdc08041f19246 0xaec4814101820e) (w 0x1cc5548100842f 0x76083856f003a 0x1ad2080c36d0e11 0xb1a083c62f109a)) (q (w 0x291a09fc141027e 0x1b5c47441418c8e 0x31c0ac42219216 0x2c5c06d41598992) (w 0xa9419387f50e9e 0x16944a98a31086a 0x2f640c88617139e 0x31d402f424993ba))) (q (q (w 0x5cc22182898672 0x11c41384050806 0x27841c442bb85ee 0x1c4036828703f6) (w 0xe2416681d6860f 0x1bb2166c30703f6 0xa1c0fd43078586 0x24f402f4309838a)) (q (w 0x100c22183378672 0x209c1e680ad080a 0x3040ae816d00ce 0xbdc0238c3309c2) (w 0x11b44f140678bc2 0x19c60f83d1080a 0xbdc02385e10612 0xa34166406789c2)))))) (q (q (q (q (q (w 0x2541d8833900be 0x4c1e78c048183 0x57600d819b141e 0x25406083cb0805) (w 0x2c405680df02ba 0x19c27082f7008e 0xf2c26283328163 0xa1c1f9819b0186)) (q (w 0x307a060c4e10576 0x2c415d80c1079e 0xe2058c0c709c2 0x30346724039803a) (w 0x66c32d8c1f0183 0xcdc1d8809502bb 0xbdc0238827015a 0x19c06385e709c2))) (q (q (w 0x196a04ac0b10bd2 0xa241d8803b0336 0x37c0b980c1183e 0x138417b8047012a) (w 0x19c05885e90bce 0x302a04ac0c70186 0x307c1e7840108d6 0x30601d819b0cb6)) (q (w 0xbdc05680df066d 0x209c0b9828881bf 0x327c27082f701be 0x25406083cb0802) (w 0x30c27082f7008e 0x119c2164095818e 0x30666f83a50876 0x2b617b80ad1805)))) (q (q (q (w 0x6740cc8cf303ad 0x10041d8833900be 0x11c00d83cb0182 0x19c05885e90072) (w 0x138405680c90da2 0x3040ae803a8183 0x179c17b80470c72 0x17a403380c70186)) (q (w 0x30604a84e10162 0x37e1b28c0d183d 0x17c01d83b10921 0xcac18a82130436) (w 0x57660f8377079e 0xec1d8841d0dc1 0x7cc0cc819b00be 0x37c0ae828704de))) (q (q (w 0x43c06482f7008e 0x17a401c84e1015a 0x31c06180670162 0x19e36780950182) (w 0x2560cd865b0025 0x25440280670995 0x11c17b80e70152 0x2b6033832302da)) (q (w 0x17842f4857719c9 0x11c05688ab0bce 0x19c50640ad8d9e 0xf2c02a40b1815a) (w 0x2b40588095099a 0x39c19180a902da 0x15603382f7008e 0xbdc023814f03f5))))) (q (q (q (q (w 0x156270805480cf 0xcf41f981c10345 0x11c02a829305ee 0x79c270897880ab) (w 0x15412282390486 0xcf41f9876502da 0x11c17b83090526 0x7e414681a280ab)) (q (w 0x177c177409583f6 0x2b616189228153 0x2fbc0f080d50565 0x20644b387430f6e) (w 0x255a058c297101e 0x1c7a060c3c3078a 0x188206ac1950c3a 0x153447a40df8c3e))) (q (q (w 0x136c26440e791ee 0x804181414f8ace 0x66638f87e282bb 0x66e39484eb0f7d) (w 0x67620786590bf1 0x98c1be815f0995 0x137c1e985dd098e 0x13140af837c83cf)) (q (w 0x30c0d2803a83f3 0x17944de403b818e 0x540088b528187 0x152443840118026) (w 0xa4c2f38ada8027 0x7ee0088cc6802b 0x170a11cc9c70325 0xa264fd866108c2)))) (q (q (q (w 0x4215dc61d15f5 0x1c5c5618c1510fa 0xbbe34f891e859b 0xc0e245851d0e79) (w 0x1bea184c2f70f2d 0x7ea12fc6f704be 0x213a199c5790aee 0x47451d43378f96)) (q (w 0x6440028ba5055e 0xce64e488c8823b 0x252211bc2370101 0x2412068c94701a2) (w 0x1f6c41789090c62 0x15b4287812b0cfa 0x312a19ec9d3084a 0x7ea1bfc3d3196e))) (q (q (w 0x1b8a1d8c6750ce6 0xe3a1e1c2fb09c6 0x1aca1e2cc6306b6 0x180a1ebc62d093e) (w 0x18b435b83e98876 0x17fc2e643eb8cd2 0x176c14981f487f3 0x100e323894087f7)) (q (w 0xe340f28bbf0b9d 0x20c429d441b8726 0x83c347415382a6 0xe2c14381e50b9e) (w 0x7ea0a9c41b02a6 0x19fc0fd41e586b6 0xd6c187420f8cfa 0x10ae2a689188837)))))))) (q (q (q (q (q (q (q (w 0xfe62208c5107f1 0x7ea1bec26306f9 0x7e426343b7876e 0x131c2b1842d8996) (w 0x159c5be443b87b2 0x319c33f82748887 0xffa0e5c1fb0396 0xf361e682758766)) (q (w 0xd9e1b3836503f5 0x2bea227c5ad15bd 0xc52229c51d16d2 0x318c18843158436) (w 0x8f4095805e88c3 0x153453a412b8622 0x31942bc81fa847b 0x2de2231c9e70e12))) (q (q (w 0xb9c4f5446786d2 0x11be33e898488db 0x11c639983ab12e1 0x115632784550d29) (w 0x11ce336866f03f5 0x20223bc56b03f5 0x2061c6839304ca 0x2864132c56908ed)) (q (w 0x11ee1458ca288ef 0x4ae226843d0255 0xe4a248c3650721 0x17b224ac1770e56) (w 0x1e8c3f680650aae 0x2fc2102c45d040a 0x11e4216445d8e2e 0x137c2ee83d316b6)))) (q (q (q (w 0x26e04d8a8a8937 0x3182215c42b122d 0x2e5c2f9440f881e 0x1a3c0378a1e894b) (w 0x7044d244a5894a 0x1a0434181fa894f 0x12c630883028953 0x2a8a259c5771881)) (q (w 0x159438244b58692 0x75613781d4896f 0x1732137c37103f5 0xc4348437187b2) (w 0x7042e7868f04ce 0x7403985df021a 0x1cc545899107a6 0x17440e384a4821b))) (q (q (w 0x177c64483710ba6 0x1cc086801d0036 0x54e62c8152821b 0x99e17c85df16e5) (w 0xfe00c806f007d 0xfa252c2fd0981 0x98c252403f8ae2 0x5c01f81fb18ee)) (q (w 0x144c28c81f0807f 0xbf42e68aab0c86 0x1b1c66a807307b6 0x177c054803e84c7) (w 0xfe143810d00e6 0xc40fe8a090345 0x2d6c0358c7b1556 0x177c363856d07b6))))) (q (q (q (q (w 0x43400b86cb00e6 0x7f217ec03f05f2 0x66c01880a902a6 0x54e17c85df0e52) (w 0x30c429d81790711 0x31640d18059016e 0x5c36580730bbe 0x15c45ad40b785f2)) (q (w 0x7f4352803103f6 0xfc0a982fd016e 0x177c00e800f05f2 0x43400b86cb00e6) (w 0x172c5558510807f 0x7ec38a80c30ae2 0x137c50581310062 0xbe45d085df09b6))) (q (q (w 0xf8c05482930e4e 0xfe363803f00e6 0x2bd205bc49b13c5 0x222c4308903139e) (w 0x98c1ec803c821b 0x4342a484c70992 0x2a466a80b71246 0x138c49286651742)) (q (w 0x7400786c7055a 0x3e01f80730bbe 0xf627180c71739 0xca2007c6c9001d) (w 0xfe20b81a300ba 0x9342a784ad16ad 0x1e6c55b872f00a6 0x7ea086c7d50fba)))) (q (q (q (w 0xf4007833d0196 0x58429d403d80e6 0x322426285428263 0x2b9c0b082d282a7) (w 0x5e6271894d07b6 0x25340bc885f02a5 0x54e17884e315ce 0x5e614b81951491)) (q (w 0x2ca20d1c0f312e5 0x1e2126c1b105b6 0x7740a581af0512 0x1e4c3dd881d10c2) (w 0x1b2403940798362 0xbc5d58602835f 0x6c628e823c805f 0x2fba017c437005d))) (q (q (w 0x22bc26341dd8172 0x98e0ba8b60847b 0xa2638e8c1308ed 0x43a00bc017021d) (w 0x6405a410f8032 0x2160428a8a8033 0x2a2a05ac10b1515 0x29c54540ab8156)) (q (w 0x3360668a8a814f 0x2a2a082c1051515 0x19ec30140ff81fe 0xb4e33488928217) (w 0x2492093c105024d 0x16ac0ce42fd803a 0x56e0ad8284833b 0x2c2142c5a308a9)))))) (q (q (q (q (q (w 0x137457340b185be 0xcf60af8c7885bf 0x1ccc3ad834502b9 0x1fe20aec29f0e6e) (w 0xd1657a829f96ce 0x105e0a3814d0865 0x16d42d9819108e1 0x5842bd44558e6a)) (q (w 0x1cc2658ae708ea 0x54c27180c90636 0x240a178c6c905e2 0xe4218dc90b0d92) (w 0x308a174c17705d2 0xccc384447182ea 0x1cac184447786ce 0x1cac0a1430982ee))) (q (q (w 0x176c1498bc90d6e 0x2cc0838b488287 0x26c224dc669020f 0x6442db44a58cc2) (w 0x27ec3308b768973 0x37c0cb85b8897f 0xf6c26340df8e62 0x43a274c4d10983)) (q (w 0x5a087ccd702ae 0x2584087c10f02ae 0x67c172835713d6 0xd7c1b081fa82af) (w 0xb962768bae833f 0x1ada284c0c91399 0xf6c01d450b8762 0x1114251403b87b2)))) (q (q (q (w 0x131c063837c8947 0xbb4284450d8996 0x1426364890c85db 0x14a62b8856d03f5) (w 0xbca296c1350a8d 0x7ea284c6e50a12 0x1c12298c5630ace 0x1c64563853584ca)) (q (w 0x151e62b82c88a87 0x29622afcb0f18ad 0x128461f45618a46 0x1fa2b4c72b0526) (w 0x131a03fc3cb0766 0x66c0c043b389ae 0x170412e85bc8ad7 0x15be2b3887e84bb))) (q (q (w 0x7ea13ac3cb04e9 0x7261998c950392 0xb3a137c26f0e11 0x206c244457386ae) (w 0x29fa2bac85510c6 0x9cc63f429f853e 0xc7c187831a84e7 0x19441f745798632)) (q (w 0x64c117831a87df 0x1676132826e8b1b 0x21a1d0c51d0741 0x25ba002c0a5000a) (w 0x1a5434e822d04a6 0x16b62b181fa810f 0x3242b78b070afe 0x6f446f45b789ce))))) (q (q (q (q (w 0x3c16145c180e2 0x199407683f68b87 0x170c06585290a22 0x2a44798349123e) (w 0x8bc18d89250016 0x7ea1fbc5190586 0x19a4505852901fa 0xfdc00785df0196)) (q (w 0x2e161800b0a32 0x135416186cb0b1a 0x273c15d400f89b6 0x3f62458bfd1012) (w 0xbf2161c0af0979 0x1b2448d42fd8d92 0xfdc36482ee87ef 0x265c323886885df))) (q (q (w 0x2a7c5d9833289ab 0x135417786430e2e 0xbbc364891c85df 0x1c1c477870485df) (w 0xef2294c71709ab 0x101c202839f0d92 0xda40fd439f89d6 0x1f21dec30f06d6)) (q (w 0x4cc2d0832107fa 0x329c11f805f026e 0xbec0bb8391071a 0x5c41e24137855a) (w 0xaec1dd8854847f 0x90c099805e8777 0xc7618e89448487 0xff6241854b0b05)))) (q (q (q (w 0x1512203c5db0071 0x2242241c05d00b2 0x5dc24a8391087a 0x2f22275c28b0e56) (w 0x183457a45458bb6 0x11cc56185348a97 0x1e7c4a245359542 0x16364e78a008b07)) (q (w 0x170e45a86c91179 0x231a2e4c5f50a11 0x234c09b8aad05c2 0xc145d08343076a) (w 0xbfc05684f9001e 0xc7c37282990546 0x29fc39387c70f5e 0x245c09bc9cf123e))) (q (q (w 0xa6401b85a30fea 0x29fa2e5c91b0de6 0x17ce37285d3815a 0x126c30583d718a1) (w 0x169448e86691626 0x4dc48f85d70fea 0x1ca414c82ff1402 0x273c2e586f3122e)) (q (w 0xa0e14189a0826f 0x4de4e781370be5 0x231c14182e111a5 0x175c08386048507) (w 0x250c48f86690e4e 0xbfc57a860d1402 0x4dc03989cf063e 0x4de16e8a5e820f))))))) (q (q (q (q (w 0xbf4083c6c9020d 0x1b9457785d285fb 0x41c49282fd139e 0x26cc49341078d92) (w 0xc7c57a861d1256 0x281c3fc42fd939e 0x18343e387070686 0x273c57a85090cd6)) (q (w 0xbf438d801d05fa 0x5f432b42fd803a 0x68a24dc4f9162e 0x1fe4660820101e2) (w 0x221445485c30f8e 0x1c6429a41a3820e 0x41c49d82fd0403 0x22a444289568a6b))) (q (q (w 0xe2c65380968b97 0x2bd42e48534812f 0x1c745614535939e 0x273c29a887305fa) (w 0x14d443945c9863e 0x7ea29ac31f139e 0x1c7460a85d39542 0xbf42e485350be7)) (q (w 0x1c7433d84b685fb 0x1c7409285f28a6b 0x5ac3fc41258aca 0xa6424d8bc08b93) (w 0xc7c3768af50f8e 0x41c4a0449b939e 0x1e8c00245f38b1a 0x76c39c87530ed2)))) (q (w 0x8c2e187c70532 0x1bb408f8af50872 0xc7c15a89cf063e 0x2bd428485f50f5e) (w 0x2c299139e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1008898684031033397),(2,15385147539866337443864),(4,15089733908562725355524),(5,76775977033000536056504413),(6,7748194934382456952470509958856710),(7,1144051209113411677),(8,136903023509662),(9,1720497661725335607),(10,1085498367181136041),(11,981874339568910491),(12,954870335467126933),(14,2089179),(15,1062978719441445059),(16,145138219417609),(19,138554573168797),(20,1080987070099947601),(21,9150157052351189786665),(22,12080996517),(23,76171182144862936817533125),(24,13423018121),(25,1252017190694215698),(26,2089281327771555914135819929124868),(27,69827377897575),(28,136355080093915),(29,8892375605648502759575),(30,1121516717966958745),(31,5192893615759725761635405052289186),(33,7),(34,14228611241),(36,11275534473),(37,72846562137745039782396073),(38,314470017726169984386585640985),(40,9372063014105919160488),(41,15089778950057228369924),(42,72846340961476386118508697),(43,3449191),(47,13691617436),(49,1751943139087859728),(50,14942214005766452543494),(51,574473698879455158262861996185),(52,8781690621113876734121),(53,1121523315909574863),(57,136904634491092),(58,873802793664045225),(59,23575750731575332442406918),(60,566250962322759596926608412179355490615302),(61,14462675240287337824262),(62,13423149193),(63,8560248627435868070041),(64,77380107739269544325480608),(65,1720444884227596335),(66,13020446739),(67,61146779985810572598452726305787084804),(69,1270064574820999191),(71,10404224894390134603803),(73,128149162370373057381564435),(74,70124486750208470048587912),(75,633901471185362899520816840880),(76,633901469451350941093829279900),(77,873787398487720084),(82,1243008891927830546),(83,873787398689071253),(84,136904701305001),(85,959373384130699413),(86,1135030266031145053),(88,107898658781167084682641433),(89,1085496718383702182),(90,986394983572717723),(91,136904768807113),(94,130857454854351),(95,13577312605487772573765),(96,17115291237433247915540746219387142148),(97,1121528809709158536),(101,1121525515335098537),(102,106664910143639),(104,76776087821495289244254268),(106,127244054709397895025958953),(108,285878490688016073626736040033316445072090396727754756),(109,237712598388855283939478208516),(110,37782510954696407830143008),(111,7870456373679777930733653311225860),(112,954863187835805735),(115,8265123229804727623734),(123,104465886994601),(126,4686036006804564697161),(127,873801142919995547),(128,1153061707239088311),(130,873801142920011931),(131,1878137942200246325),(133,1148547663124029642),(134,2121217031292210508619400947748094243642788652831612125188),(135,119857237680279),(140,3925101312243646365339898694696243487249055748),(142,51176819439514443145693861434781466628),(145,130869614444426742494085140),(146,17114685665),(147,8633950029289935356063),(149,130306960507067),(150,594279229125663114352330514581),(151,1612350795918270511),(152,1044962122109927615),(155,38386863026392951834222614),(159,11437233557518980227103),(160,1630372891680661578),(161,72846562344937012799799465),(164,106665380077737),(165,115463853326510728799469599),(167,136904298455190),(168,819750801170038951),(169,136904701304985),(171,119859318284469),(172,999917878357901465),(173,9408920470160737034395),(174,28683162828666156985474082927229408600369316020228),(181,1342130966160039973),(188,3984938117768413618217),(189,195720317820963),(191,1342104577746755623),(192,9187564039926034366633),(193,126034132481866612198375459),(195,136350716567589),(199,14056855885013754445856),(201,1144037462735388731),(204,4612172440176251281444),(205,136904298799273),(206,13355929156956256428111),(207,13825990839),(208,1085498367852109997),(209,69288544846435870681415931224851390508),(210,8892375605648972603550),(215,16711991515),(216,4686036005156035502171),(219,10846928735012546469922),(220,14647174186978827886626),(221,117108391477397),(228,1148535016458141849),(229,71032915225967506482290846),(232,819750800968704162),(233,1035923583082487970),(234,1035932929870856359),(235,1035927981531652258),(237,208915598319661),(238,11437661400033671946278),(239,810733705035440277),(241,11363464596172608577555),(242,113262516986030),(243,16711999689),(245,9445818464106941358256),(246,72846377827951733141864608),(247,77379554485579865845629104),(248,623994323614104754401068286044),(252,1044962122109927575),(253,13825851550),(256,140203907703009),(258,172879228499638258845803380607088704225286),(261,8633932013241286017178),(262,52178243255081260602010120081843200026),(263,131407411994782),(264,8892389113150460780705),(266,1071985917487825005),(267,72543371434133501344981048),(270,8892186430823579590816),(272,74960263815619088436625428),(277,4612100382032457539620),(279,136903896236219),(280,1657386792661942317),(281,1058472919582498986),(283,1080961229026320552),(284,76775054542658520262819899),(286,1148536665524428974),(287,9445746387818185621663),(289,112162870960277),(292,1032479775643905712903782711300),(294,10920936392637800587272),(298,2535581006037317224051904484605958),(300,68726657818669),(302,1612345298024710191),(303,210015244501039),(305,633897843965317322347101356189),(306,140202833862830),(307,1153058409308496041),(311,9445881505703886545070),(313,131405465510039),(314,8560262144832692625603),(316,500914421684394360923036200985188322295812),(317,8892344074404938490016),(318,1369121227842879528),(319,140754603040999),(320,1369155862660481064),(321,93095110286502007973306421),(322,13578415989046484197455),(324,140203504967863),(327,1860040527677186101),(330,1080978823360118984),(335,4612100383681926307882),(342,136904768757913),(347,93091900048575592447320089),(349,1711436585461620827),(353,8117540287062857719961),(356,9445746397716005167257),(357,11437553315291882373142),(358,17114800363),(361,1085496718316355740),(362,140754602934459),(367,123709957791897),(370,8892344074403931488409),(372,9445746380121335791769),(374,127005875314841),(375,136905305702511),(376,1144051209583648921),(377,138555110015085),(382,1878141240735129653),(384,1144052859925217492),(385,37783101322573159217193033),(387,14020534422196785750076),(388,1085491218006483097),(389,1044962120767660190),(390,1058473471284469929),(394,1058449279075770522),(397,1523770),(398,52178243255080958149180773441946755098),(400,9187491959788853690504),(401,7969898756287098986646),(404,633898146602654643219580125360),(409,17114587310),(410,1148544913539260591),(411,3121499),(412,93699720585582987004280887),(413,1144042963649331311),(414,1076489519061786775),(418,4612172441275964235818),(425,193137688850243785514731831302),(426,140200014897321),(435,17114448063),(439,1071985917353828522),(440,130857454854339),(441,37783101313565410609201212),(442,140203236507831),(444,13577366650333441040457),(445,1116991667460038697),(446,1044962122109862046),(447,1148544912868319401),(459,231452701007907),(460,178125917454405),(463,75264192573685146416914568),(464,14020088499305101828141),(471,1459208065542299714),(472,132507192058014),(473,122060086493337),(474,116560313516069),(475,69823694150352510267965598),(476,112163609419970),(477,4612194981816639905828),(478,927844889882189994),(479,9445818436616130519200),(481,140754200363161),(482,9445651802879423676575),(483,120960977592474),(484,557140121178950019934995013781),(486,70126220906305177406480579),(491,77380144857965714686615757),(494,1035941177416278210),(497,132506654728361),(499,1477242806694649861),(500,1071986469458550989),(501,8892389116999288594608),(502,5192891141693441703634822935986344),(503,118478899786350502980222982),(504,195720318345284),(505,8560194570494699405465),(506,7010609521507941212313),(507,16711991398),(508,8744815164409612288203),(509,8892371076208338976932),(510,12987016787981905911887),(513,1117024657506951275),(515,1117025214377189545),(517,117104364142616),(519,17780270328602092265278209970992627716),(523,94909827262577443265282079),(525,103366643761311),(533,1008926177526538335),(534,1044962121640165574),(536,4686036004055584063548),(537,94909827262577441050689562),(538,195719647174733),(539,13624737989),(541,1044962122244227267),(542,15906611389),(543,37783101322573158076080181),(545,1013430876934635679),(548,38387453542908282603651134),(551,1878057675569782834),(553,37782916796577929981739082),(554,65305546098163960627262069445190795268),(556,100065961246871),(557,1153044112771252383),(558,140204444598459),(559,4605276765550311644441555680910001317462802438),(560,112162938249370),(561,140754603008190),(562,210015244378174),(563,1058448729051619482),(566,102816619503766),(567,129208120107174),(568,1013412181545541783),(569,132507192090782),(571,140754602803374),(573,9445818434416838828192),(575,1603350193397932105),(577,1135028616763703469),(578,12987070831177568460873),(580,517250301749835605491336490396707723460612),(582,17114603710),(583,14315177848892333588552),(584,9445881484811152253088),(585,13355938164705535516714),(586,8892344056810604724377),(589,8458747766896228594844368094937092),(590,106389051217826614904086559),(593,1008927826593300680),(594,13208440770560141156425),(595,127007083274403),(596,140203773485214),(599,1801489334542024722),(600,37783101322572609461379145),(601,140754603090127),(602,38388006895682099278700597),(603,140754603065569),(604,1603335347977494563),(605,1085491220154286233),(607,14094924830806597451855),(608,127008492945615),(609,1144051210657775828),(618,1153061708313198823),(628,1040455223880622287),(629,72846082662024456281907353),(632,136905372541081),(644,15704498285),(645,72846488539946319787458718),(646,1044962121640099993),(660,1148554810150944999),(662,9298167940976408625301),(663,1243039128766054421),(664,15101321390),(666,140203505017057),(668,9445746379021354344601),(669,1044962120968954014),(672,139103322218668),(673,1148550412104376507),(674,9445818464107210006697),(675,9445746397715535069337),(677,1711498158917771317),(682,140203236384958),(684,1148547110146531482),(686,1153024871250722991),(687,633898146676459634463824584912),(688,1711436583984865309),(692,1085497267669508265),(693,1121528813467369641),(695,123709555138719),(697,102816686727334),(698,571695480457185759645476436605634275753988),(700,855777396077862965),(703,100617059377302),(705,8032611661429480801512135193804826),(706,12987232960764153921616),(707,106394881037526130674597920),(710,1878069771674017845),(711,1135039061720817767),(712,9187564039927511023817),(714,932356736383549611),(718,9445881507353153986734),(726,123710024827038),(727,12987079838375816536096),(731,1013427026429026457),(736,6899870506421901877406),(737,17),(740,6369414465592881451719680963493925),(741,614041835974208503625103327248),(745,140202833723566),(758,1486240109874995269),(759,1153022121666224288),(761,1878132994397921333),(768,8892393622247377756318),(777,13577312605488443662409),(780,11363464594523139973140),(781,567611759402302399128611075080575586181136),(789,960756323050346804231322861572),(794,139104396091548),(796,138554573168874),(811,11585118260682169860122),(815,1080994217730908366),(818,2039860),(837,1603407919570575428),(844,37782326334113491792052244),(848,72846599242925462586622112),(854,72846525401904322818277536),(856,1612398075589779559),(866,237501088940082),(878,116562058395806),(897,1896085269292834854),(902,140203907596463),(911,15532644931812305838116),(919,14351864145614343290884),(920,14315015698961427202052),(921,14499438098204019703812),(922,1769969080590188548),(923,14647012050793696116740),(924,14794631044877875544068),(926,4612194985665668808784),(927,572015983461122086),(928,126456052408487),(929,3547433),(930,9187564045975026213039),(932,3252489),(933,140754603065527),(934,1153025970560802971),(935,14610163604140780027908),(936,14794640053176776130566),(937,14942204997467551956996),(939,13577366650332568428592),(941,14610172612439680614406),(942,124825206662251983023669283),(943,130869835760325128897200163),(944,210015244394575),(945,127243058301481241373081635),(947,3252501),(949,3252503),(950,1117021365884412015),(951,11363613216609780801565),(952,38387453493361539474391072),(953,93091900048575593386844185),(954,9445818463007429755053),(955,3219739),(956,4686036005156035461182),(958,1835104),(959,1837518131560988690),(960,23891640325),(961,188180185373013794954013704196),(962,1825622385347197452350347825774596),(963,233103042428978),(964,231453774987314),(965,309514631529470910843974991898),(967,3252519),(970,4612172461069388365874),(972,1071985916682657967),(973,3186987),(974,3219755),(976,1711436585461260333),(983,3416373),(984,3449141),(987,3547445),(988,138665908974841367788668502024),(990,3449143),(991,1153058408301666473),(992,3547447),(994,3383611),(995,3416379),(997,3383643),(998,5),(999,3416427),(1000,14094370921041806483550),(1001,3416411),(1003,140203504656559),(1004,3252549),(1005,1062978720179642575),(1008,1765453939715137602),(1011,3449161),(1012,3187019),(1013,1914091971288031279),(1016,106663500783767),(1017,14462751801482010001480),(1018,229254751731762),(1020,11585118262331840045098),(1023,1085491219281576092),(1029,3514721),(1032,1720444883153936415),(1034,3481957),(1037,1720444883153903647),(1039,9445818463007429746864),(1040,4685936919366223913033),(1042,3383659),(1043,65289410679062857581273236),(1045,3481963),(1046,3187055),(1052,9445818460807802511536),(1053,9445579743636118282393),(1054,227055728476210),(1056,1603350194001715241),(1057,9298240007917838893258),(1059,3969705527225974416872624966460180702058037252),(1060,37782916629923850497703956),(1061,4612194957624632320041),(1064,124),(1070,11437481256048577101871),(1076,16712073328),(1077,1751954682080706564),(1078,132506923622601),(1080,1720444882952609847),(1082,195720318378052),(1083,563012083211010128),(1088,9445818456959444811977),(1091,72846340749794557503545480),(1092,13355951675504417628234),(1094,1612358492768493606),(1097,1085498367852232860),(1099,8892402629444485013660),(1100,136351656140851),(1103,1153061708514123951),(1106,9187523498183606435976),(1110,208915598680141),(1112,1117015867520950365),(1119,1720571878760570927),(1121,633898146565729629323939766447),(1122,127008694321353),(1127,1040435979876753583),(1132,103915929796773),(1139,1058450378587398298),(1148,11437553315291949621286),(1149,1062978720179380399),(1154,1135039063399309484),(1155,13577366650333441122352),(1159,1035932929870848162),(1176,9297996782744386895935),(1182,7010609525906256240800),(1186,6369414459848786694579663816376346),(1191,1071986469458452675),(1192,3121509),(1193,208915598762076),(1194,14462598659850004201478),(1196,1612358492768493638),(1198,9445746380121671336095),(1201,113261980008599),(1203,3383607),(1204,15121510078609214046209153087049875460),(1207,188181697009966716149051817988),(1208,14499483139698522718212),(1210,8302025743848535490655),(1211,1071985916615409820),(1214,3481959),(1215,4612194985665668710460),(1222,1630371791967707210),(1224,1121523314097201315),(1226,1071985917487964323),(1227,17047691390),(1230,195720318345252),(1231,3383655),(1233,117111478861974),(1235,38387453335714659312222246),(1236,127007888842902),(1237,2080894),(1238,16711942240),(1239,195719982514212),(1243,3383679),(1247,1013431976647631002),(1248,1058467972921188506),(1249,127558852329583),(1250,120409812099222),(1253,8781505959233624285350),(1255,3416445),(1258,15436775523),(1259,1603350194404778020),(1260,1720444884227678255),(1261,8781690615065019236521),(1262,3416421),(1268,1085498367583641769),(1269,102816686727318),(1271,196819494158374),(1272,123156108107928),(1273,752757008528485587979675664392),(1275,37782326334113491792052260),(1277,1720444883556876367),(1279,9372026969915737407656),(1280,1711436585461309493),(1281,210021687222382),(1285,132506722296015),(1289,140202833854647),(1290,127007083389081),(1291,117111277166742),(1292,140754602934455),(1294,122059818082454),(1296,563012082405703716),(1297,122607896027295),(1301,954862087989067925),(1302,616566079247609626062098907298),(1303,8191327246863545155742),(1304,208915598762044),(1305,1711436585058926652),(1306,1603340847549096009),(1310,13577312604388260913200),(1311,13577312605488510935113),(1312,1607853793696514108),(1313,15385080012813586153514),(1314,209464213651492),(1317,210563725279268),(1322,1720444884228071518),(1325,1612349146650828835),(1329,12987016787982040137801),(1330,13208364209366475661353),(1332,130857655943277),(1333,1603340847884443689),(1334,117111277412505),(1336,1720444884228071486),(1341,21103076649220553042591711637287256068),(1342,1053937981860438183),(1344,563010433741979690),(1346,131405465313438),(1347,1603343596931948585),(1348,3481969),(1350,1071984270166532259),(1354,1008921229187940551),(1356,1657393389933281360),(1358,127008492921033),(1361,38388006895682099480059957),(1362,3449189),(1366,11363464597822077575204),(1369,15121652085187000624538223610226065412),(1370,32644797429120939409686569),(1371,14351918195407746891782),(1372,15705358435),(1375,1711436584387518493),(1376,102266795630643),(1377,140754603040943),(1378,140754603090095),(1379,1153061708514156719),(1380,106389051217826614434390085),(1382,76775349875233827682164937),(1383,111225787599529900138831945),(1384,11585127268431583174682),(1385,127006345191593),(1386,127006143865001),(1387,4612194985665668546608),(1388,196819964190758),(1389,8892402627797768020144),(1390,131955623436397),(1393,1058459725174702275),(1397,1058450378654703779),(1398,1720444883825385566),(1399,17114800353),(1402,1711436585125765173),(1403,1148547113099706558),(1405,1711436585126076507),(1406,855787295844130979),(1407,1058450378654703791),(1410,14020088508102268952667),(1411,122060086370457),(1414,132507057873052),(1415,9445818464107209818285),(1417,1085496718383702214),(1419,14647124667723489001476),(1421,16913473660),(1422,2039932),(1423,1603340845535633449),(1424,1657386792662081613),(1425,2072824),(1426,130857387450534),(1429,72845197051658138817970329),(1433,106389641527148872808898592),(1434,1376296),(1435,10920972421984172711972),(1438,1607854893543809118),(1439,16644915299),(1440,14020642490993509113948),(1441,14496292935),(1443,125736254805352517990801458),(1445,130857387499686),(1446,132507124949193),(1452,219908366032931),(1454,986394981894971547),(1458,93696436745360302324047897),(1460,14056842373115293614154),(1461,7018411948854286449054533474811925),(1462,14021128846211247677481),(1463,117572721930475793989894150),(1473,1148548761762881719),(1474,12550856857),(1478,1153061708312830135),(1479,195717969240100),(1480,1720444883825385534),(1484,1720444882751307807),(1487,633897843965326329546490314912),(1488,136905372663977),(1495,8892344074404938457248),(1496,9335137998565105336489),(1498,140754602934431),(1505,1148547112495464623),(1507,77380661222659848177696918),(1508,9445818464107210014889),(1509,107605761446326966176481300),(1513,563012082405703748),(1516,195721459228708),(1519,1720444883556614191),(1520,1720444884026318895),(1521,1720444884227645487),(1522,126457461932231),(1523,70124486750212318741995656),(1525,4686036005154961473596),(1526,140200014848166),(1527,11437233557519181594646),(1528,140754603065531),(1529,140203907702971),(1530,855785096552456355),(1531,1071986469458370723),(1532,1720444883556900943),(1534,12987079853770187432016),(1535,1116993324109840424),(1540,8892344075504450142361),(1541,122060287893705),(1546,140754603040975),(1547,1076482920313839767),(1563,9187528011130492125392),(1564,1873567271356948535),(1566,106663500832919),(1569,1474612),(1570,8892402629997261234345),(1574,1121527164602491046),(1576,119860459299015),(1578,210563859537958),(1579,123709890928812),(1580,103915929772194),(1585,13691756731),(1587,1058459173606678686),(1588,8892398125847408255189),(1591,860287595661549730),(1592,1040453574210207897),(1593,1878069771338784859),(1595,1040440927007817886),(1596,1076489519061254295),(1600,132506654793897),(1601,103366643867802),(1602,12282282143),(1606,127007083389097),(1608,77076880191714403380699289),(1609,8892344074404938457247),(1610,122060086567113),(1619,1135019818724311220),(1620,102815747006615),(1627,1148544911861473449),(1630,4612172441275964235802),(1631,1612349146919657510),(1636,8892402629996791333040),(1639,1071986469458403503),(1650,1144052860462170342),(1655,68010268667058955740266654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438344 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c454886b0c55 0x41c2e187f5000a 0x47c57a84390046 0xc7c15a89cf0dda) (w 0x1ce2002c7af0532 0x10e42e1876903b6 0x273c18f86ed15ea 0x7ec066857e8bef)) (q (w 0x4ec00f83c70c02 0x3b427c80f91252 0xf1e39c877b0a32 0x13442b784730c09) (w 0x1c3c284f31162 0xf1c32b894503fe 0x235c0ed87530f46 0xb74170892111fa))) (q (q (w 0x1404485f7014a 0x170c3e385090bea 0x17cc0118aad020e 0x47c57a84390c1a) (w 0xc7c15a89cf0dda 0x1a82002c7af0532 0x207c35d8839087a 0xc444340078932)) (q (w 0x25c0b8856903f6 0x8e149819f0722 0x1e0bb80070929 0x1834359866d0a11) (w 0x126439589cf15ea 0xe43ed8508812f 0xa4c46b40398c1a 0x24ec23981950d72)))) (q (q (q (w 0x24a42918a7b0346 0x183421c82350072 0x273c18f8af50dda 0x1bc00280250b86) (w 0x25c08388a908a2 0x61a01cc72b0932 0x6540024097880e 0x25142918a32814b)) (q (w 0x2c5c4b4879f0e9e 0x113c2d187f508fe 0x245449981970322 0x29446b85e70bb6) (w 0xa6445480971252 0x1f1c4e789dd063e 0x1401281070b86 0x1fd425580f8814b))) (q (q (w 0x1d3c2d8877b0e6e 0x4ec31380250e72 0x15a401881f7150a 0x1cac0c6860d1792) (w 0x47e46b82931152 0x1484494855b137d 0x89c08f86ef01da 0x2b441a487f902fa)) (q (w 0x78c49087c711fa 0x2943d788cb0ee6 0x170c08380050072 0x61e4e7831f0532) (w 0x1cdc27c85a70fe9 0x1bbc0c3874f01b6 0x1fe40be8227023e 0x273c47e8ad10692))))) (q (q (q (q (w 0x1401285c30f8e 0x22a405280390afa 0xc7c14c81e30ee6 0x47e08388cb0f5e) (w 0x8e39582e70045 0x8c47e82dd023d 0x1b9415182ff11ae 0x41c46580a50072)) (q (w 0x4da011c005032a 0x24407c808b082e 0x1f1c15182ff15a2 0x170c39c877b020e) (w 0xc7c3768439046a 0x1401289cf15ea 0x251404283c68073 0xbcc0c88a31003e))) (q (q (w 0x23f417381f5037e 0x16c414987f50072 0x1d4c3d1819511ae 0x24b42798097157e) (w 0x1f1c14c88cb1162 0x1834012818d0b86 0x10e428c8005046a 0x8c57a831f0dda)) (q (w 0x25044e781070dca 0x172200fc58d020e 0x24407c8061028a 0x1f1c14c8a31128a) (w 0x1d4c3d187390ef6 0x1bb421c85c3004a 0x273c57a8235063e 0xd0c04c4023800a)))) (q (q (q (w 0xc1416c872b02ee 0x149c08b876f125a 0xa6415182ff0222 0x1f1c3d7831f0dca) (w 0xe6083858d1282 0xb8c158852f0fe9 0xa641a481950b62 0x1f0c3b480d30f5e)) (q (w 0x170c00f80390e72 0xc7c3768439046a 0x1401289cf15ea 0x126c01187f48117) (w 0x41c45482990b62 0x8d401285c30e9e 0xc7c3768439000a 0x1fe40be89cf15ea))) (q (q (w 0xc7c37680390116 0x7c00287c7139e 0x41c17e8949000b 0x7f40c2803e803f) (w 0xa4c2f280c30d96 0x140a011c2f90e4e 0x2adc20a80ef0a9e 0x21c13e87a50fd2)) (q (w 0x11cc6644039845a 0x9f201fc1710b26 0xcf426540878106 0x22e1ec85d5098e) (w 0xdca04bc74d021d 0x3fc02f40998c22 0xa4c17b8b2a814b 0x2b1c33b859c8187)))))) (q (q (q (q (q (w 0x9ea07cc7190a86 0x12640fd40ff8a7a 0x1cac1c786bb02e2 0x45e33884d4820f) (w 0x14a208fc33318e1 0x30f209bc5df0cf6 0x27142b884591382 0x24c402688fe82fb)) (q (w 0x61656088c7060e 0x23c447b80e714c5 0x21643de880b0596 0x2b418d818510aa) (w 0x133c4db8a0281cf 0x39c0c280b9109e 0x23fc02688cc81cf 0x2b04073831f1262))) (q (q (w 0x5f443480450636 0x19f40fd842d09b6 0x17442e681a70c86 0x265c06589911626) (w 0x4dc36480a90cca 0x1362ef80b70d8e 0x1b1c491861d03e1 0x3f448840e78d92)) (q (w 0x21a44918919122e 0x2e7a07ec6c70d92 0x159c0bec4db0e52 0x8a07ec0fd02e2) (w 0x5c40be40238302 0x313432180e682fb 0x30f428881c10a32 0x5f443483d908b2)))) (q (q (q (w 0x265c05480fd0ae2 0x1341ed80cb03f6 0x177c05b80310046 0x39a054c1370d96) (w 0x248c43486c90016 0x14b2005c6c70d92 0x145c288809b083e 0x190c2e781c116ba)) (q (w 0x15c40be80a90016 0xf6c0fd802301fa 0x32c018804d07b2 0x1b2c3638137132e) (w 0x2e2ef80b70d92 0x25dc11d80450681 0x7040f480a707ea 0x4c407386430b9e))) (q (q (w 0x5b426480e901ca 0xf6c05681fb018e 0x21a4286803d07b2 0xf0c15684e30e4e) (w 0x32c2ef80b70016 0xbe436386c90d96 0xf662888428017 0x2c8a026c5e71791)) (q (w 0x107402f40a98d8e 0x86c109810501f6 0xb542ae8332816f 0x227c19940cb8656) (w 0x138428640e79432 0x7ea07dc5e107a6 0x158c27440fd8e1a 0x4de22d859e8263))))) (q (q (q (q (w 0x14c20bec17705c9 0x2ebc2508c0909d6 0x2020c0c4ed02ee 0x8da040c3930482) (w 0x12cc07e418584c2 0x31c07240fd8e36 0x10ac43840e582da 0xffa0c3c8f31206)) (q (w 0x226448541a38bce 0xbcc5208bd883c7 0x1ba20f4c9471276 0x7c64e789230a12) (w 0xd2113cbd91245 0x10c24440358b86 0x170c39842358b86 0x8ee2e18970846f))) (q (q (w 0x14a130c5c30e9d 0x170c3a940538b86 0xa8e2e1873884f7 0x19602185c300c9) (w 0xac602185c30ea1 0x1d6a031c5c300c5 0x255216ac0430b86 0x1cba171c0430b86)) (q (w 0x10c39b42e58086 0x10c2e18ab285fb 0xc1e0218732860b 0x1da004c0430011) (w 0x170c06c40778086 0x170c06d40d98086 0x170c0218a7a81b7 0x170c02188468657)))) (q (q (q (w 0x9e60218278867b 0x9521b9c0430e69 0x1ea12ac0430b86 0x10c08c407b8086) (w 0xf1e0218b168233 0xfd602185c308bd 0xffe02185c316dd 0x25a2203c04310d5)) (q (w 0x186a20bc0430b86 0x170c4b7442d8b86 0x170c02182488873 0x10c2e180c08493) (w 0x4762e1811c8183 0x81602185c30409 0xd4e02185c306a5 0x115203cc04300f1))) (q (q (w 0x103a228c5c30086 0x572207c5c30086 0x4320aec0430b86 0x15d2086c0430b86) (w 0xfba22ac0430b86 0x321f7c0430b86 0x37a006c0430b86 0x170c3c140df8b86)) (q (w 0x116e2e185ca88b3 0xe602185c30071 0xacc130809f05f9 0x27744e787af16da) (w 0x18c11b4043832a 0x1226172823688bf 0xbec0bb85390101 0x6d44d340818e52))))))) (q (q (q (q (q (q (w 0x1bb408c834f10ba 0x273c4058b650742 0x218c43088670f7a 0x23f208cc2dd052e) (w 0x9821bdc8d706f6 0x141c28183c70a3e 0x132e52188348937 0x24ea0f1c1e31079)) (q (w 0x48406d44038806 0x486177840281b7 0x25f434b824f1119 0x241a127c64d1512) (w 0x29c404182570996 0x16ac326824f10ca 0x132409681de849f 0x95e2bb8c94825b))) (q (q (w 0x1b41ee801b03ad 0x19cc0fc41d780de 0x2d3454e89a90bb2 0xb543c781b683f3) (w 0x100e62a86f8836f 0xb52265c6c9122d 0xb8a010c0210e92 0x16a402144d58ca6)) (q (w 0x117a021c2e10d82 0x320a271c5250a4e 0xbac4f58357012e 0x127c11f81fa812f) (w 0x1e211fccc90932 0xabc55a87af0c52 0x13a60ca829705b6 0x32e17a87170195)))) (q (q (q (w 0x2c8434b810d0731 0x43632288890926 0xbd61e884970809 0x2a741e9857106f9) (w 0xf461ea8ae286fb 0xb8a202c129021d 0x9a40a844eb8f3a 0xc1e18387e082a3)) (q (w 0x123a27ccc570979 0x269a247c76100c6 0xc420d6c655035a 0x13ec0a04105820a) (w 0x305a0a0c825107a 0x4042b989eb08f2 0x11e622e871705d6 0x2fe4280814506a5))) (q (q (w 0x26dc3e586fb04be 0xcd419944fb8a9a 0x118e38b8462866b 0x2b1c259833304dd) (w 0x9a453e426f8e26 0xcb4197810f062e 0xd5c04b82d1059e 0x119c0e9432d85d6)) (q (w 0xb3c197810f11ce 0xbac1ab809705a2 0x7ec2258744812f 0x158c2b388a5073e) (w 0x13c40cd85910092 0x1aa0cdc5e30942 0x643f8406b8ac6 0x754135818b0033))))) (q (q (q (q (w 0x12541c888d90266 0x4ce0bb80c90516 0x3160b780c501d1 0x167c24181350ffd) (w 0x16b209ac0eb03da 0x3a409a815f0266 0xbec19082ad02ee 0x1ce277807300fa)) (q (w 0x20ea074c2930a71 0x1943d5413385ee 0x57e43c83c6826b 0x4320b7c13b03f5) (w 0x436444819d0822 0x6da0c5c6c911e5 0x6762d189ef04ba 0x75634286870ba5))) (q (q (w 0x7560ea871d096d 0x4020f6c6690d6d 0x1014187425d8e36 0x1a5c05f843885f7) (w 0x5ec15082c4817f 0x6e60dc82d482f7 0x1baa150c2930929 0xc862da82c58552)) (q (w 0x302a1cfc9f10439 0x189c11d44678a62 0x12ce311845e8907 0xfa20f2c35903c9) (w 0x165405243e9888e 0x84c05b81fb0832 0x24a2052c6030432 0x101418b40b78996)))) (q (q (q (w 0x5a1dec3bd080b 0x2ed407e40178252 0x2b1419940fd8e36 0x2f7a07ec71b01fa) (w 0x2b0c23b44b7869e 0x2b4a23bc711182a 0x132e0e3846f033e 0xbf2277c35d15ed)) (q (w 0x243bf429d853a 0x141e11d87f289e3 0x1036208840d0911 0xc0439380970659) (w 0x1b1c022822f08f2 0x31e42118a68812f 0x1e4c4e781f115f6 0x1ac0f080ad1232))) (q (q (w 0x244436e82e10082 0x79c06780cd118e 0x73458d80b702a6 0x15cc4f588cf034e) (w 0xed404b82eb06ae 0x1b1c365866511a6 0x2102035c22f008a 0x1b240354097967a)) (q (w 0x6242028afc80d7 0x73651685cc82a7 0x7c60a88c6f0625 0x1ac0f28c6f08dd) (w 0x6c2196c6c9008a 0x1016321866915ba 0xfb2208c67b08b9 0x173c36a86db0bae)))))) (q (q (q (q (q (w 0xcb42bc821902a2 0xb6c1da89f70632 0x238414b804511a6 0x265c20280ad0d96) (w 0x2c6c48c891b0822 0x1b2411780b70d8e 0x2182196c06b0316 0x1f4430683ed98e6)) (q (w 0x2dc202832d17ee 0x10444cb842b1232 0x8bc3638b1b1236 0x3144305432d8d92) (w 0x46412f440582a2 0x60c08e83af0412 0x14c3cd82e50fba 0x26bc45684ad046e))) (q (q (w 0x273c3d7844f0fea 0xc9c192807913ba 0x2fcc4cb842b09d2 0xa5c16d8255123e) (w 0x1b2c2d188e1076a 0x114469832d01c2 0x2c6c05688791232 0x1ac0c582ff0d8e)) (q (w 0x1b2411780b70bea 0x267c19e8ad880f3 0x9343dc87910176 0xc9c19280410162) (w 0xa5c16d84e9118e 0x238403983b51222 0x21e40c586cb0336 0x234c03580e10b76)))) (q (q (q (w 0x1b242c78725006e 0x2c743638aef132e 0x10142e740ad80f2 0x1c942eb83d70b9a) (w 0x10c3c940bb8cd2 0x2c40f08b8f0b6a 0x20419388c70082 0x199416d81950332)) (q (w 0x88c1208911034e 0x25dc32085dd0baa 0x9c22083f918a2 0x62c36386050c16) (w 0x2ec48f861d10f2 0x1ac11780ad1236 0x1e458e86c911a6 0x4461e814e8087))) (q (q (w 0xeda040c419083a 0x1b6461b85a102aa 0xfa40408603120a 0x5440e685cf007a) (w 0x10c10d82130432 0x2b448d80bb0d8e 0x1ac364822f00f2 0xc640f2895c807b)) (q (w 0x23841da82db0332 0x18740c581850d96 0x1ac11780bb123e 0x19fc33e801111a6) (w 0x2c74056891b007a 0x106a021c6c900f2 0xed416d81990632 0x247c30e818b11c2))))) (q (q (q (q (w 0x234c035822f0176 0x4403c8b1d0d92 0x19f433f80430d96 0x1b24056891b007a) (w 0x1b2402280790e52 0xf61ae84628023 0x25c2d28141101d 0x1b2c4708297150e)) (q (w 0x8bc05b891f163a 0x1144698011123a 0x1ac0c5803d132e 0x10e3d489f2807b) (w 0x6a4157815f064a 0x206405887430f6e 0x16941da81791082 0x247411780b70a12))) (q (q (w 0x1b1c58d86930022 0x1b2c47082db052e 0xf0c46380410316 0x234c01e87270bae) (w 0x1ac0f38911008a 0x1b24022403d8d92 0x32c12a88e0808b 0x247c180891b11a6)) (q (w 0x62c17f8b1b0d92 0x1b1c022803d00d6 0x1b2c12488e080f3 0x234c0d88a65103a) (w 0x245c43c891d1236 0x2ae40c5822f0676 0x1ac1378997008a 0x1b1c58d8509007a)))) (q (q (q (w 0x46364801100f2 0x140a01ec5511041 0x2da022c49b0a36 0xcd41ba406b803a) (w 0x1ca438b819280f3 0xa040c0110636 0x79c261409785f2 0x1b2c0cd8192815b)) (q (w 0xc6c26f80ad1742 0x85a056c6c90022 0x1efc16c8b1d01fa 0x4436584df0dc6) (w 0x85c58d40b18e2e 0xb6c46940bb8022 0x1b2c36386650176 0x2b405885e30bd2))) (q (q (w 0x9c419940b18d92 0xd8c384874b059e 0x2c40c582eb0197 0x1b2448880ad0e2e) (w 0x18a40af8042815b 0x78455a883d0356 0xed402082e10f5a 0x2e844ea88d30506)) (q (w 0xa6405b80ad123e 0x238400f8793063e 0x231c008831b163a 0x2bbc34983008087) (w 0x10a058cb1d0dca 0x2c448f8ba100e6 0x1ca405683df0d92 0xfdc58e86e509b6)))))))) (q (q (q (q (q (q (q (w 0xbc40184043935a 0xc0400181870046 0x15f405683df132e 0x2c6c00f88610086) (w 0x4418d86c911c2 0x2b3c07e891e8007 0x20d400182cd123a 0xc6c3638b1b003e)) (q (w 0x238448d80ad0022 0xe0d780430d92 0x10e00880970635 0xed446982e113ed) (w 0xc44638023001e 0xc7c14c80ad07be 0x175c37180110636 0x1c9c47089970086))) (q (q (w 0x1b243638b1b0006 0x2cc113891c801f 0x7843d981a7102a 0x7c3c983b50506) (w 0x238417080110636 0x2b42b588d30082 0xc2eb82ad118e 0x8e36486c71636)) (q (w 0x8c08b83c3001d 0x3e00187270bae 0x27fc04080cb0315 0x234c05d82d905b6) (w 0x187434a82ef0016 0x7c41a891f0052 0xc6c36386651636 0xc05683df0022)))) (q (q (q (w 0x27fa005c00f0d92 0x3c394800304ce 0x4400586c915de 0x3c420640038d96) (w 0x2214485893b01ea 0xda4025400b8006 0x294302400f8432 0x8e00189468023)) (q (w 0x5e1878017062d 0x82c10f8059021d 0x2c144a888408053 0x24ec46b892d11d2) (w 0xbea021c003128e 0x24ea014c20b0052 0x12e00189471502 0x2e345e3826d0779))) (q (q (w 0x1b4038836d003a 0x9a41c1830e80b3 0xdb416882d700b2 0xb5c23681d280e7) (w 0x7a2039c07306da 0x22c446b88e9032a 0xae40ad80f90046 0x6fc18b80170632)) (q (w 0x74039818915fa 0xc1b682d105ae 0x19c41998b82802f 0x2060ab804280e7) (w 0x71c00e80b704ca 0xb5c0e780731282 0x25e001801706da 0x250400e8081016d))))) (q (q (q (q (w 0x40438e80818006 0x71c0e78073012e 0x5e1b682d7002e 0x162039c33304b9) (w 0x20202cc0730e36 0x2e0c02c856517da 0x1c41de826904da 0x1ce00e801706da)) (q (w 0x284a040c01d02ad 0x25045f6804304ca 0xa40a98059016e 0x741b6801700e6) (w 0x27ca00bc0030102 0x1c0457f40298082 0xcdc28140598666 0x181c07686ed0812))) (q (q (w 0x16410c85590632 0x7600e80b70666 0x13fc2828147011d 0x15fc1af823880e7) (w 0x7dc17b80308103 0x25e00185f0811f 0x24ca052c0030bd5 0xc46540ad8006)) (q (w 0x2ee00189208163 0x1b4a065c0031229 0xc39640e18006 0x406001894081f3) (w 0x24ea087c00311f9 0xc01541178006 0x4660018bfe8057 0x2d02028c00300a1)))) (q (q (q (w 0xc21941418006 0x5460018ce4829f 0x8820a9c00305e5 0xc06841558006) (w 0x55e0018b3e81a3 0x78a0adc00308b5 0xc1bd415f8006 0xe001876c830f)) (q (w 0x16438800510c1 0x133c2348a1d07b9 0x62e28b80b68313 0x2da0cdc513016d) (w 0xec44f441ab8a1e 0x6fe2698274835f 0x39a0e3c06d0b81 0x176417a40e78e36))) (q (q (w 0x3de1af80f6839b 0x1520e7c53119dd 0x16c13140558bc2 0x1e395800683c3) (w 0x11420f1c37d1599 0xd3c0d641e78f02 0x6000811c835b 0xe208ec03709d1)) (q (w 0x138c39e4025804a 0xf9c24980990452 0x154c5fc88370fce 0x93c41989b70dee) (w 0x1f3c258806b1356 0x19142458695106a 0x107c05b40398c22 0x7a621380b68133)))))) (q (q (q (q (q (w 0x2da0fbc56d016d 0x14ac05b420b884a 0x87e2ad80b6842f 0x2da110c571016d) (w 0x40c05b41098212 0x89e29b80b68207 0x2da114c533016d 0x2d405b422f8842)) (q (w 0x8e628880b6816b 0x10a205bc515016d 0x13cc2bd424d89e6 0x465fb8010849f) (w 0x2039c6c300e5 0x21c14040018536 0x96012869c810f 0xb7a12ac2170355))) (q (q (w 0x253c1e8425d8a62 0x9961e3826084c7 0x2c20a9c0a902a5 0x1c842a2426785c2) (w 0x8840fb81fa84d3 0x1bc433984a284db 0x1c8419882691762 0xc6c00b810e84d3)) (q (w 0x9b411c426f852e 0xa4c04783fa84eb 0x2c416e82c6811f 0x2c205cc4dd0172) (w 0x2e4263428185ba 0x7940f740b9899e 0x7be395881f0d7a 0x8e2141c3d90749)))) (q (q (q (w 0x258c16842ad816a 0x15042d042af919e 0xc1c4f742b98e46 0xb360b683b0858f) (w 0x1c424b850b00cd 0x152167c5e70526 0xa4c13880670ce6 0x62138c0c30bce)) (q (w 0x137426440199456 0xb7609a808685b7 0x1bd434d82310106 0x180a041c5530aa2) (w 0x318c18d42318416 0xb7e1a183490712 0x14e2175c33f0265 0xa52177c28d048e))) (q (q (w 0xd641c442f1888e 0x7c375831b0632 0x4a411c42f3939e 0x1bec1a085490a9a) (w 0x10f4123834303ca 0x4a63be83930722 0xae40f0844700bd 0x2da0f0c5410e46)) (q (w 0xc5409c80a703d2 0x111c15c40a78206 0x4e639182ef0c7a 0xae64ee89cf0641) (w 0x81217ac0fb02a1 0x2a417a42058322 0x4e431c42f7830e 0x13b4092813982ee))))) (q (q (q (q (w 0x2ec56181c885f3 0x10042628bc285f7 0xfc432f8367074e 0x6405682570392) (w 0xc8c023860d01f6 0x12a42c34019904e 0x202c0b2816d0702 0x147417d82bb10b2)) (q (w 0xbee011806b0efa 0x2a9417d84e10031 0x8c01382bb10aa 0xbe43be806b0202) (w 0x11dc16c818705ee 0x2a431c401985ee 0x1f5c19940198032 0x91c1a0835d0e1e))) (q (q (w 0x1612013c639004e 0xbde38783890a92 0x3cc11281e707dd 0xd1407880ad01ea) (w 0xd9418d811f197a 0x9c17b834306ba 0x2a244058a3d04ee 0x215c42c8643154a)) (q (w 0xaec28e830310aa 0x404621860d0916 0x135c366802300d6 0x9c092877c804f) (w 0xb6405d86cd0c72 0x782013c0190196 0x13ac10340f18c66 0x2f8c2328147072e)))) (q (q (q (w 0xd14430843110aa 0x7c18f8a01197a 0xe2416f81e50636 0x88c02e828d048e) (w 0x319c11941e18c1a 0x7ec14184bd0156 0x190422184410896 0x4c417881e1120a)) (q (w 0x3c401181510176 0x5dc26e81390bea 0x31cc40440f18202 0x132409cc26d17fa) (w 0x4a2036c06d018e 0x7ec14382f310c2 0x4a60118c430c1a 0x1c41ed8139098d))) (q (q (w 0x16bc40d802080e3 0x1f94404886107ca 0xc6c0f287988043 0x17541e08021003e) (w 0x92c0e2867f02ca 0x1b403881fb0252 0x8c31c815101f2 0x310c069860d03b2)) (q (w 0x86080877d0916 0x84036c4d70175 0xb6407880a90043 0x32c621810f030e) (w 0x1c601389ab0032 0xc6414381e50711 0x280437581fb0636 0x205428c88570886))))))) (q (q (q (q (q (q (w 0x3c635f85b317a6 0x22c1a181cb0155 0x152414381c50df6 0x110c2cc84bd03f6) (w 0x4a609884dd02ee 0x1bec18d84fd1979 0x24f414682df03ca 0x10f4482844d042e)) (q (w 0xbc407883a70252 0x5dc26e80bb0262 0x54415c88610042 0x61c16c80230c72) (w 0x404621860d021e 0x9c4d580190196 0x6605480710d7e 0x16e2010c5630981))) (q (q (w 0x9e4ee89cf058a 0x1c608782811885 0x2ac37b81c11385 0x7ec26480e50a92) (w 0x282c1f183d90076 0x256405685db0a1a 0x26ac15c881d10c2 0x310c306818705b2)) (q (w 0x1b340118157022e 0x7f2078c0710032 0x11c2f38be7048a 0x18d439082ea8253) (w 0x282c29d41398526 0xae443041cb8bb6 0x55c0e580ad1722 0x5b41a18b0d022e)))) (q (q (q (w 0x18341c9838b0266 0x310c14981390046 0xb640c380710032 0x9b40e387f08267) (w 0x131c50b83a517fa 0x110407883c107c2 0x2c3402f8341031a 0x12f404e80af056a)) (q (w 0x1df41d380cb09ae 0x21543d88247087a 0xc6437588591016 0x26ac30681390046) (w 0xa5c14981290176 0x1c400c810f1886 0x26ac09982d9030e 0x1bdc2f685f88267))) (q (q (w 0x2c3408b8157046a 0x14643f784bd015e 0x2afc57d881b00a6 0x1f3c4db81db0dd2) (w 0x18344048807139e 0xe9c09c80230f9a 0x310c3be80cb075a 0x2ec26b89ab021e)) (q (w 0x1c400c82930252 0x13220e3c2d9030e 0x6aa01dc50d0076 0x2f940788b0d044e) (w 0x153401d83b30782 0x1aa44d5877d0a92 0x4a405d84d70266 0x61c03880190526))))) (q (q (q (q (w 0xfb4113413385b2 0x2bc16f84bd0df6 0x11620e5c05b02e6 0x2b2440d858b0a4e) (w 0xae4078886107c2 0x2c3408b815704b2 0x135c0e381330396 0x1f3430680d31356)) (q (w 0xeb41d381390046 0x4a405d877d0196 0x640878c430526 0x3f416c818700e2) (w 0x17a078c0710032 0xbbc07f843d0586 0x1cac0bb849509ce 0xa4c1d380bb01e2))) (q (q (w 0xb640c380710032 0x12f4135836e81e3 0x1a8c057820106ee 0x17c31f8c6302c2) (w 0x139c07f85470b42 0x2ec21e81770e56 0xc2424a872b05de 0x6414981290272)) (q (w 0x4ce03882d9030e 0x362036c06d00e1 0x2afc37c834f06a2 0x215c22a81db115a) (w 0x205455289b71016 0x45c43a880f102e 0x1f3430680d3021e 0x1df407880231886)))) (q (q (q (w 0x6409c81331356 0x12f206cc18700e2 0x153411381ab086e 0x89c05340f18a92) (w 0xc7c430831b18e6 0x3c421886fb0632 0x2c340b980af05be 0x183408780d90c5a)) (q (w 0x310c16c82930252 0x26ac036877d0046 0x1c400c81390266 0x6407e80bb030e) (w 0x14c40ac401980e2 0x13f41b9878880db 0x51c171800d01ea 0x68404c805e801b))) (q (q (w 0xafc37c40a78c06 0x1bc16740d9997e 0x9f43ab405580aa 0x8ec22c87a700c2) (w 0x194c03b406f890a 0x3c65f1881b0dee 0x1f3406981d900dd 0x202c08080cb0efa)) (q (w 0x219c4e78a890f42 0x34c078886110ca 0x1be3be80230202 0x1de4311862508b1) (w 0x154403b8655069e 0x34c03785810aa6 0x1df401181010f9a 0x1eac043875680df)))))) (q (q (q (q (q (w 0x2f8c065855100ca 0x26203bc101136e 0x180c63184090a06 0x190c0908343071a) (w 0xc6c03b80d10df6 0x26dc3e287cb15a2 0x44c42b884f1512 0xc9c55f81670236)) (q (w 0x7640b2806f009e 0x1be07c877d0046 0x1de55f8527031d 0x1e84374881b0965) (w 0x195432989cf136e 0x16243b88809100e 0x135437b40f180ee 0x1352089cbe31036))) (q (q (w 0x8c40fd411b8caa 0x46c056813b11f6 0x2a6432181210c9a 0x219400f8a890636) (w 0x122c011811310c2 0x44e08080cb0efa 0x2b447d801104e9 0xc6c08b86430c9a)) (q (w 0x26dc1a48a550dee 0x1e84312884f0862 0x1474089823b064a 0x1dc07885190a4a) (w 0x1df424580230f9a 0xc6a078c1010196 0x3b40088625197a 0x149c29282390476)))) (q (q (q (w 0x1182089c7cd0a32 0xa7c18d801103ca 0x82c04c81ff0226 0x1bd408d86030c0a) (w 0x152408086430242 0x58a089c5530a9a 0x26dc04141298212 0x2fac42b884f1512)) (q (w 0x189411d8327157e 0x1f340ec873d0c46 0x44c08080cb0916 0x1c416c806f01e2) (w 0x26ac3be8187021e 0x20e00c8c430046 0x8ec192862512fd 0x1f3404185270a4a))) (q (q (w 0x44c08080cb0916 0x1c416c806f01e2 0x26ac3be8187021e 0x20e00c8c430046) (w 0x2a2408083790195 0x20c1718be310ca 0x3c42a985510226 0x61c16c877d00de)) (q (w 0x43c621801900e2 0x1be4d580230202 0x20e01188770201 0x2ec04e84e709f1) (w 0x8b406f82b5074e 0x9f40278223064a 0x19403186970f56 0xd4455287b11512))))) (q (q (q (q (w 0x1de442a8857069e 0x1204243861d0dd2 0x1c40c381d90106 0x43c62182970f9a) (w 0x26ac01180cb0202 0x139c4ba408380de 0x213c4db80bb0dee 0x4d204ec0230f42)) (q (w 0x2f8c37c808706a2 0x1bac56b884f136e 0x1bdc03d86f881bf 0x14c42cc40f197c6) (w 0x2ec0ab84e711f6 0xc6c07888610572 0x37c193831f0476 0x11f42408487013a))) (q (q (w 0x187428c80cb0f9a 0x24c17e409d8046 0x36c13084f70582 0x1afc2d486f70df2) (w 0xae44db8b8f075a 0x20cc5448aa5004e 0xc941938837106a 0x25fc34a82ab0552)) (q (w 0x7640a8861d013a 0xa5c3e68019030e 0x32c080810f1886 0x5dc2be89ab0046) (w 0x9e041807100de 0x1b2041c4dd00d9 0x2152036c4dd11f6 0x32f44308431001a)))) (q (q (q (w 0xd2400f831f1402 0x1374010806d0636 0x195432980ad0c3a 0x15f401381210c9a) (w 0x6403889ab00de 0x43c62182970f9a 0x932006c0230202 0x47c6538cb70746)) (q (w 0xd0c26b82f70aaa 0x28f41a280bb04ee 0x1df40ff848b0a3a 0x1ac29a810b0c0a) (w 0x32c00f88351012 0xc6c01181010c3a 0x12b40ae40219886 0x105c65e8347051e))) (q (q (w 0x192423f81910752 0x55c5ec887504b2 0xb643218021022e 0x64038810f030e) (w 0xc7c006806b0f9a 0x1f1442a8aa50196 0x40430e8af5109e 0x86621831b0046)) (q (w 0x964101800b1979 0x45c0258343131a 0x5dc38e81250722 0x2b5c18182770efa) (w 0x1ac03882d90042 0x20ac065831f001a 0x40430e8af510ae 0x2e621831b0046))))))))) (q (q (q (q (q (q (q (q (w 0xc140ad83471979 0x57c0c883a9095a 0xa142d1899d07e2 0x2a9400580ad025e) (w 0x187457a8855109e 0x32c08087cd021e 0x20d440e800d00d6 0x8c621831b003e)) (q (w 0x16f40da80c08017 0x1232010ca5b0b7e 0x4f4280402786ba 0x152403183c700ee) (w 0x1c3c3d287a90872 0x192413e83ad0f96 0x213c0c886430c96 0x28841818a3d17a6))) (q (q (w 0x1df4245851d0576 0x96415c8835004e 0x61c0ec811702ae 0x1ac0658c430f9a) (w 0x1874006800b06ba 0x72025c0230202 0x190c5f8870f0a92 0x4043be851d0606)) (q (w 0x49403580230196 0x2c1ae861d0096 0x3401181010032 0xbd40c3400b8152) (w 0x2a4379800b00e2 0x12b40d382c6801b 0x6443ca839b03e6 0x168c1f88285031a)))) (q (q (q (w 0x72405682870776 0x2a9402b8a8901f6 0x187415d885510ae 0x310c14b87cd05b2) (w 0x11c1ef8101021e 0x147403881870016 0x1ac05480230efa 0x124200ec00d1356)) (q (w 0x5dc38e81c9050e 0x1c40c382d9003a 0x2ec00689ab0016 0x218400981888017) (w 0x12d40f4801f0fe2 0x36303830f0636 0x2ea009c01f1871 0xc6c18980b500fe))) (q (q (w 0x54c00181b10026 0x26ac0118c59001a 0x6f4487871b0e42 0x19c1f986b70e82) (w 0x9c4061804d0efa 0xb640c080550bce 0x310c00c8071021e 0x360c3800b0526)) (q (w 0xae440e886101b1 0x45c621810f0b56 0x26ac00180ad02a6 0x159c16d401d90a2) (w 0x311400383b104e6 0x1e2ed82930612 0xca41c980a9194d 0x1c2ed800d0526))))) (q (q (q (q (w 0x1c400c800b003a 0x2a52023c2d9030e 0x50c2e6819b088a 0x190c07685490d6e) (w 0xc7c65e84b50862 0x310c39080230026 0xd243be85db0526 0x151416680468097)) (q (w 0x34087831b0096 0x7400381531356 0x61c03880190016 0x1745f3404785b2) (w 0x173401d8a9501c6 0xee2ed83b10d6e 0x69412780b50621 0xe1c1c0803b08d6))) (q (q (w 0xec42a286b706e2 0x1c2ed829302da 0x31640e283fa8077 0x7940d281fb0712) (w 0x49a025c5db0526 0x2f40f2804b151a 0x11c01d85db06e2 0x64005800d003a)) (q (w 0x12e16c818700e2 0x31c1ad826d0251 0x190c1d886750362 0x9a4011803b0096) (w 0x74003877d008e 0x1c40c382d902a6 0x26ac006800b0032 0xfac54a81ec803b)))) (q (q (q (w 0x176c003803b9626 0x147406840078526 0x1df401185490442 0x14742a680d0808f) (w 0xc6402381630212 0x31c18d81e50712 0x11cc336801302da 0x2a43be80230c86)) (q (w 0x1e2452d8264808f 0x218c02b85a30c4e 0x12e2a681b10dee 0x136456895108fd) (w 0x8240c881b30ec5 0x12c3d183c70cc6 0x1e2425a827b04c2 0x16d2025c2970b46))) (q (q (w 0x2a940258629032e 0x117a025c5a3009a 0x218c1d0881b04be 0x13401e804b10aa) (w 0x822025c54d0b46 0xd40c8875d0f3a 0x12ac40d815b05c6 0x198c3c489b7095a)) (q (w 0x15840688855109e 0x12d4025804f064e 0xa5c3e6851d0a9a 0x12e2d1803d0046) (w 0x29c18d8349053d 0x13e3ce85f502d6 0x2e3c15a80a1095d 0xf417182b1009e)))))) (q (q (q (q (q (w 0x2a9429383270222 0x168c42a87890f62 0x213c4db881b052e 0x213c4db84b7157e) (w 0x6d4201404f957e 0x180a02ac34f0cc6 0x2ac05d405d83d2 0x2fdc3f880b50136)) (q (w 0x1c4430801f0636 0x17405480231886 0x65c52240678032 0xb8c11d81db0c52) (w 0x13c02a80671036 0x168c01e804d0096 0x1f34087877d008e 0x26ac06582931886))) (q (q (w 0x2b405480230bea 0x2c006801d000e 0xb640c380710032 0x75c35381f4808f) (w 0x133425d8ca70486 0x9cc2b3835b01ca 0xa8414984730cda 0x1e2a027c4dd0612)) (q (w 0xb2a033c4ad01ea 0xe543b580350066 0x181c331824d05aa 0x1fe407981ff0042) (w 0x12943dd87cd029e 0x310c18d801f103a 0xb2c3b5803280df 0x7ea019c03505aa)))) (q (q (q (w 0x34c019813b199e 0x198c01040338956 0x1f243c4803300c2 0x1f34069806700de) (w 0x12943dd8343052e 0x310c18d801f103a 0x2e2010c0cb0b46 0x8402e821f07ba)) (q (w 0x318c18d801f0f76 0x13c664849f0932 0xa8418483190686 0x8c00380ad008e) (w 0xb644d5801d0152 0x310c14b801900e2 0x61c0058293021e 0x1e00580fd001a))) (q (q (w 0x40c02e88970169 0x7d42f380308017 0x16c126400d83e6 0x6600d8897132a) (w 0x32a00dc20b0355 0x139c07f401d947e 0x6ec25e402182ee 0x69c39f81188067)) (q (w 0xc405281fc806b 0x2c0848472808f 0x13e04c80b70017 0x98202dc61f1469) (w 0xf1c20b879f063a 0xa6c14e405d8532 0x1a429888c480c3 0x87c263406787a6))))) (q (q (q (q (w 0x6cc104818280d3 0x1c60d381dc80df 0x4c42688a9d0259 0x1fe2f081e280ef) (w 0x6c11c810903f5 0x67c157401b84da 0x5c41b083908127 0x1043d589f28137)) (q (w 0x26c0d7404184f6 0x276395829305ce 0x382050c21f1189 0x87c26440a78152) (w 0x168410885308157 0x2d626c84a11102 0x2e0818b0d0015 0x2de19281970331))) (q (q (w 0x9ba05cc3570635 0x2a1205ec0a90532 0x26c00681c308ce 0xa4c00a872b05ce) (w 0x5dc23d825c802b 0xe7c64140c38e56 0x3465c280b0818f 0x2a62069c19102b5)) (q (w 0x366171811b0ec2 0x36e19281970e3d 0x2f60ab80bd1079 0x2b6c06fc28b03f5) (w 0x324c02483b1039a 0x1262ec84e502fa 0x3864d48c3d0761 0x124250877518ad)))) (q (q (q (w 0x14c2071c72b0bb2 0x20a072c72b1186 0x20e3958177077e 0xf3425380e100cd) (w 0x19e2ed84e50942 0xee306803b0a11 0x31dc2988c3d0991 0x19a4589830d151a)) (q (w 0x41a070c5db0876 0x7fc0f589db18c6 0xa4c4c685fd0c86 0x12f2076c5a50e56) (w 0x127c0ba83b903be 0x165c164859b07b2 0x11940bd81b881e3 0x382079c34911f2))) (q (q (w 0x2345f740e189a2 0xce437d408d834e 0x3d64b389b70692 0x132461e821b1951) (w 0x10ec186853103f6 0x1dc10984f881f7 0x23ec03686050a62 0x110c0fd406d8262)) (q (w 0xbc40f287990256 0x29c098802f00da 0x14c4263402f8152 0x19fc1ac879880db) (w 0x26a40388b4a80ef 0xec40b8813680e3 0x315c12382410d76 0x1764250804901c6))))))) (q (q (q (q (q (q (w 0x157c05a404989ca 0xf1423940e38942 0x18bc14880e3007e 0xfe05a8c570a7a) (w 0x1acc35a849901bd 0x15a206fc72b08e6 0x2d639580b518d2 0x131c29882110bdd)) (q (w 0x8544ce40e389a2 0x345f2818d005a 0xa4c17385b701c6 0x318a006c0a7016a) (w 0x1b2074c0e90042 0x3a2036c4d101ee 0x39435640e98e56 0x2c3429f8175065e))) (q (q (w 0x12ac02e40ff89a2 0x40e105818a80bb 0x13a083c51d09f5 0x2c23082290c5a) (w 0x147420a8502809f 0x644037410b8956 0x98413d83c70f46 0x25a037c2970b46)) (q (w 0x15bc0e780df001e 0x1cac01f80ff09a2 0x13442b7847317ee 0x28c34c400f81fe) (w 0x37e18f82990a4e 0x79a089c6290905 0x215404f8197154a 0x44c37581550332)))) (q (q (q (w 0xc6c18f87cd01be 0x37e05480231886 0x27dc3e281150419 0x2afc293884f0d32) (w 0xc7c14c86290226 0x195c08a852e8233 0x213c0b587890f8a 0x1bac0aa819910aa)) (q (w 0x1d9c3d180df0232 0x204416a806505c6 0x207443084bf117e 0xc6c14c801f063e) (w 0x168c62180230f9a 0x7dc08140658152 0x2e027800b03ca 0xa9c15283991795))) (q (q (w 0x1f4c3d789dd00e6 0xebc25c83c6809f 0x2774027844f0fea 0xb8a027c7d90b46) (w 0x22fc37d8507093a 0x202440e8861097e 0x9842a685a3009e 0x7ea027c2a30ef6)) (q (w 0x3214066847304c6 0x86410e81d305ae 0x320c575830f13e2 0x12c0878357170a) (w 0x1bb40898319009e 0x16ec34987cd157e 0x147417f85f51356 0x189c314860d0efa))))) (q (q (q (q (w 0x13ea027c0a90046 0xb8c40d81450216 0x147402981130fde 0x1bec3e586270c52) (w 0x342039c54d136e 0x206c091810f0146 0xc9c28e816701de 0x2ff2066c0a90046)) (q (w 0x12c0548023091e 0x1cc025c0cd06a6 0x202c25f88bf0df6 0x216442d8057136e) (w 0x189c0278855109e 0x168c34980230f9a 0x26ac2a682ff0bea 0x41a027c0a90efa))) (q (q (w 0x8ec1e382e31036 0x2a401187cd04c2 0x12b40a2815a80e7 0x10bc1d58453008a) (w 0x2bec42787cb0f9a 0x1ca022c0a90046 0x16cc0c880450096 0x1bec55280db0b6a)) (q (w 0x213c42d86610cc6 0x6c4404886110aa 0x15340278c7315f6 0x17d403282ff0016) (w 0x1a4c3be8c430046 0x11605489ab0b46 0x22fc4088191036d 0x21840cc84bf111a)))) (q (q (q (w 0xc7c0098ab5103a 0x4e2d18299003e 0x1cfc430817f1485 0x1c0c414404b95da) (w 0x1024224898d04b6 0x15442a981ab05c6 0x8ec3d1804b0a92 0x254c55f851904f6)) (q (w 0x6c412c85a3115a 0x22fc10286f68097 0x1a2c2da898d0926 0x2a9402b882b136e) (w 0x12c42a8857109e 0x45c00182590026 0x16ec2d1804502a6 0x1df462180230f9a))) (q (q (w 0x18fa001c0a91356 0x2a407c40138152 0x11605481508047 0x5a021c0a90085) (w 0x176c01d40178152 0x69c47c403b8526 0x176c64080b3021e 0xc6c00f87bb0326)) (q (w 0x2b44d58c4310a2 0x412025c0a70006 0x11bc5928c7703ca 0x13e64181f10baa) (w 0x27dc37686c316d1 0x10240ca804f0632 0x23ec0088603166a 0x21b4306803b17ee)))))) (q (q (q (q (q (w 0x1df4428851d0cd2 0xf1c03087888077 0x16cc13081910752 0x186552847f0b6a) (w 0x1f2c1fa81450a01 0xb4c586814280cb 0x1840ca8111166a 0x1bec03286bf0b6a)) (q (w 0x17d434988510f9a 0x2a9406580ad0cd2 0x2154427886101b6 0x153401d8afb18e6) (w 0x21b4025800b0a3a 0x26ac3be8c4310a2 0xee0538003015a 0x243bf84b5021d))) (q (q (w 0x21d4044839b1902 0x64455287890326 0xc7c57a819910aa 0x1f3418d81550532) (w 0x26ac3be8c4310a2 0xab4084830a8013 0x70413682390356 0x176c0fc808f038a)) (q (w 0x12e0c68195166a 0x2e1459a80290161 0x104a014c6931902 0x1bdc4c68551073a) (w 0x43c14b8455107a 0x1d0c0fc80cb0052 0x206455289b7104a 0x1fbc0258bd9101e)))) (q (q (q (w 0x9ec02985190f56 0x22b44a98abf15f6 0x214412c87cd014e 0x23404740299886) (w 0x12e2ed81f909e2 0x12b412f865d02b5 0xe6c025854d0362 0x43c14b814b107a)) (q (w 0x2cd40c681911902 0x26dc4208bd910ea 0x21544278aa50f7a 0x21443e680a70052) (w 0x45c0ab80091886 0xc056803b02a6 0xe4d5877d014e 0x2623680f712c5))) (q (q (w 0x141a18149021d 0x214400f88610df6 0xffc5f080628053 0x20444ec80f28077) (w 0x214401b861d021e 0x48400e40379356 0x2a9401b84cb191a 0x1eec41a8861166a)) (q (w 0x280400f884b10aa 0x2144080861d1356 0xd6410c89ca803b 0x6a01bc1c50cfe) (w 0x6e3748afb0a32 0x28f45f1865305b9 0x2a244db814b147e 0x215c42787bd01b6))))) (q (q (q (q (w 0x32c01b801b10aa 0x18744d5877d00fe 0x43c14b81d910a2 0x28fc216404b95aa) (w 0x292c5528a8910ea 0x1874431886110ca 0xc9c11b405384b2 0x32c245804d12fe)) (q (w 0x15242a88a9d0076 0x964029881b14aa 0x12c08b81570242 0x26ac3e68ad5021e) (w 0xc6c42881010c3a 0xee3be8045003a 0xe3a00dc0770035 0x320c18789f1030a))) (q (q (w 0x32a025c357170a 0x190c11d8071075a 0x2f8c40d827901b2 0x26dc58f804b021e) (w 0x213c55287bd1512 0x1f3400d885510ae 0x1df400e831b0046 0x66419383250632)) (q (w 0x40430e8b35032a 0x9e200dc8511356 0x12c41a810f1036 0x4845438a4b13ba) (w 0xc9c00d811702ae 0x6540cc8319064a 0x7418d803b166a 0x1df462187cd014e)))) (q (q (q (w 0x187401180451356 0xe42880030202 0x64c00dcc81021d 0x26ac6218851000a) (w 0x22b455f823a800b 0x3f4001401d83b6 0xf1c18285828047 0x56a01dc2990f2a)) (q (w 0x12b425587d702de 0x2408782970f2a 0x12e035885104ae 0x122c02d83a90049) (w 0xec025831a804b 0x17d403588510f9a 0x152409f8b328097 0x1c3c087815b04c2))) (q (q (w 0x2425684ab078e 0x2fc18d87950c86 0x12c193831f054a 0x1ef43e6825706ce) (w 0x36c42c880b0f8a 0x940658b350322 0x29ac02b82850bea 0x168c3f589d707e2)) (q (w 0x215c544884f0f96 0x187415d8855154a 0x1df403588510a3a 0x45c01c810c804b) (w 0x275c1f88191004a 0x2a2455287cd0fd6 0x213c3e588571056 0x1ac15d885501b6)))))))) (q (q (q (q (q (w 0x96428861d0efa 0x1e9441683fd0ccd 0x2164405851d04fa 0x187451e8a3f04a6) (w 0xe615d88571512 0xc6c18c805909dd 0x32c01c884b01aa 0x1bcc03c810f00e2)) (q (w 0xaec42a80db0f7a 0x2144080861d00d6 0x2b413f867b0bea 0x8c08080250efa) (w 0xe60538c430006 0x28fc51e864b04f9 0xb943d2837f0196 0x2f6425684ab0322))) (q (q (w 0x45c05e8043150e 0x29c01280ad0072 0x2a24552884f0f9a 0xaec42a80db10ae) (w 0x18743be800300d6 0x214462180230202 0x8e423884c88007 0x85c10f800b0b36)) (q (w 0xb8a005c72b09a2 0x12fc45f832b1732 0x168c00f881d10c2 0x2d9425f80628047) (w 0x1f044be802590c2 0xe636287870fea 0x21844fd8b6505c5 0xe403784f50f76)))) (q (q (q (w 0x47459a80e90162 0x3c087829700aa 0x44c11b80230636 0x17d43e686e70a46) (w 0x187408086270c52 0x8e05685a310a2 0x6443c487c500b9 0xa641158855109e)) (q (w 0x21443e6831b0282 0x207401240439886 0x168c01c806f0f76 0x9611b8055052e) (w 0x151c04b829103dd 0x9405880e90592 0x1584376831901ca 0x2b42fa88510f9a))) (q (q (w 0x43c395803f05fe 0xadc0004039801e 0x18c0ad82370322 0x12fc25684ab0296) (w 0x1ef402b8789136e 0xe442a884f0f62 0x3c087829700aa 0x2b42d180230086)) (q (w 0x18342fa8c430f9a 0x40400586270c52 0x29c00188510c3a 0x155c59b82e28003) (w 0x1bec37c84650226 0xac3c988610a46 0x8e0ca801f0456 0x13c62b83850b35))))) (q (q (q (w 0x440d08531047e 0xc6c008c8fb0032 0x3843348b350046 0x1cac00580010262) (w 0x1f34306861d0202 0xc2688c4310a2 0x10d402e4001814e 0x2a943c487c50076)) (q (w 0x12fc45f81970322 0x21840cc8855109e 0x7c18f8af5103a 0x39200cc5a30532) (w 0x1cac01082c918c6 0x6540708b348047 0xc7c00c8199015a 0x662fa88510f9a))) (q (q (w 0x148c01180250161 0x21443e685190a42 0x34a011c31b0bea 0x26dc2da814b097e) (w 0x12ac55287bd00ae 0x1e5442a884f095a 0xa5c02a80230dd2 0x2b400785a3021e)) (w 0x6418d8851016e 0x1f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1058444877002285112),(1,15033860152),(2,76775681916627151902982203),(3,12215287865),(4,113262248517801),(5,1085496717913792602),(6,3969881134529999128587544117533166864094773351),(7,40047760308797876821290056572352266293),(8,23386713761078899932894837779235372482701928235099),(9,130307833036972),(10,596755108982805379376739549336),(11,140203437547703),(12,40047760296414846478051851516877668405),(13,132506654679094),(14,14500852278520095088644),(15,229256563482677),(16,1085491219550281881),(19,17114603707),(20,7158097878761628721205),(22,12080996517),(23,4868367635368016054308386956075188),(24,13423018121),(25,8117540287062857703576),(26,6752260501941636546600),(27,1058472918575866025),(30,4685936919366425239625),(32,402912933167976015612703778988856554233860),(34,17047617766),(35,594280739471136761712748036248),(36,77380144826435018461618344),(38,563003836001263689),(40,1144046259231162536),(47,13691617436),(48,69953158846806324796224751074602614788),(49,213860246470686),(51,8892371098751280423081),(52,123709555261530),(53,2089050),(54,1013427027435774121),(58,873802793664045225),(60,17114652855),(61,1765463286167887918),(62,13423149193),(64,9371954896378042433595),(65,8892344066706477899929),(66,13020446739),(67,14094681636423095124008),(69,1058472920522186918),(73,127007418941623),(74,70124486750208470048587912),(76,129206375243866),(77,9445746376822800908447),(78,1085494518890291369),(80,127008694149210),(82,131957033582792),(83,1736884),(85,123709554868314),(86,1884262),(88,1245208),(90,8892389113149789905065),(91,563009330807742509),(92,12819292218),(93,212),(96,255037713608641146354984435716),(97,1085491217603944601),(98,68010047175525681025196168),(99,596754805792061239291356192920),(101,1638472),(108,970660456792886996737064288286),(110,37782510954696407830143008),(112,8892389116449130193065),(113,633898146565729623827052683433),(115,17114734775),(116,8892344070554701340825),(118,4036762951688052244808196105245533441843093578),(120,2854823455999654016957494420703834681950765207),(122,15237983452226549907511),(123,12282355881),(125,581901944685075568425774309545),(126,2089201),(127,8892398125847408189627),(128,1966192),(135,1490998),(139,1917034),(144,131957099847791),(146,17114685665),(152,127008694247631),(160,1711470125062791260),(164,106665380077737),(165,115463853326510728799469599),(169,1917037),(171,1917027),(188,3984938117768413618217),(204,4612172440176251281444),(206,886396200846194710691126198302),(207,13825990839),(209,72845750562080487003160745),(213,122060556288090),(214,38387563989156953713926185),(219,23576045938032805247467550),(223,1044952225498603715),(231,8301994200506920353950),(232,819750800968704162),(234,17114652897),(242,13825990843),(251,14966972506),(253,13825851550),(263,131407411994782),(267,123709890928730),(271,15101321306),(276,121510330736730),(279,113813078171738),(283,1747438439814627332),(284,122060555894874),(285,1769956437951479812),(286,1148536665524428974),(292,15385147566257502330884),(295,9371954918370355429467),(298,1013431976244887642),(304,1783467236833591300),(307,83566709350441),(310,14966702170),(317,1823999633479925764),(324,140203504967863),(330,1080978823360118984),(344,220457316237342),(348,15385147566807392395317),(369,215509513912350),(372,9445746380121335791769),(374,127005875314841),(397,1523770),(426,140200014897321),(472,132507192058014),(477,4612194981816639905828),(483,1787979085415464964),(484,557140121178950019934995013781),(515,213861655527428),(517,117104364142616),(519,264946674236686412472698241028),(539,13624737989),(541,1044962122244227267),(542,15906611389),(543,37783101322573158076080181),(569,132507192090782),(573,9445818434416838828192),(586,8892344056810604724377),(613,129208119910569),(664,15101321390),(677,1711498158917771317),(692,1085497267669508265),(695,123709555138719),(697,102816686727334),(777,13577312605488443662409),(780,11363464594523139973140),(856,1612398075589779559),(943,130869835760325128897200163),(955,3219739),(958,1835104),(964,231453774987314),(972,1071985916682657967),(974,3219755),(984,3449141),(990,3449143),(994,3383611),(997,3383643),(998,5),(1032,1720444883153936415),(1034,3481957),(1056,1603350194001715241),(1060,37782916629923850497703956),(1064,124),(1094,1612358492768493606),(1097,1085498367852232860),(1119,1720571878760570927),(1186,6369414459848786694579663816376346),(1193,208915598762076),(1196,1612358492768493638),(1233,117111478861974),(1237,2080894),(1243,3383679),(1271,196819494158374),(1280,1711436585461309493),(1290,127007083389081),(1297,122607896027295),(1303,8191327246863545155742),(1310,13577312604388260913200),(1322,1720444884228071518),(1334,117111277412505),(1336,1720444884228071486),(1348,3481969),(1356,1657393389933281360),(1358,127008492921033),(1361,38388006895682099480059957),(1362,3449189),(1386,127006143865001),(1387,4612194985665668546608),(1397,1058450378654703779),(1398,1720444883825385566),(1402,1711436585125765173),(1411,122060086370457),(1415,9445818464107209818285),(1423,1603340845535633449),(1434,1376296),(1441,14496292935),(1443,125736254805352517990801458),(1452,219908366032931),(1461,7018411948854286449054533474811925),(1474,12550856857),(1522,126457461932231),(1530,855785096552456355),(1569,1474612),(1585,13691756731),(1600,132506654793897),(1606,127007083389097),(1608,77076880191714403380699289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438344 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x4c407086690021 0x6418d80ff001e 0x1344621872b0016 0x2e00080a70006) (w 0xa5425e83c90065 0x2ac11c8099086e 0x85c10f82550142 0x43a007c13109a2)) (q (w 0x2804265884f01ea 0x310c428831b00a2 0xba008c1011356 0x14c42f084c70b8a) (w 0x4c4268803701f6 0x83c3cc4019814e 0x8e268856f039e 0x20641e381a90ebd))) (q (q (w 0xa5c0ca85b502f2 0x171c3cc81d0804b 0x101c042843b0116 0x9843d18209004a) (w 0x1484291827b046e 0xbfc00785f509a2 0x10bc5b540258046 0x1afc06c87770476)) (q (w 0x16d458f82b30296 0x1ef454489b70f96 0x215c4278aa50f62 0x9419386e910aa) (w 0x8c0878297035a 0x6540cc831915d6 0xbfc0f28019166a 0x114098800f0022)))) (q (q (q (w 0x405b800b0202 0x26ac62188510f9a 0x6053800309a2 0x2b44ac8b4315d9) (w 0x924430881d09a2 0x1f342be8851022e 0x3c4055400b9886 0x85c10f80a100d2)) (q (w 0x3e39580a709a2 0x65407a801b1669 0xc7c57a8199109e 0xc2688c4310a2) (w 0x20a40764011814e 0x662ed840f00c2 0x6419380a31091 0xa5c5a3814b069e))) (q (q (w 0x320405880cb021e 0x2dc26880e900ce 0x214412488610f76 0x3c62187cd0afa) (w 0x4c4008831b03ca 0x10200cc0a70006 0x20c4a980b10a42 0x205418c832710ae)) (q (w 0x65442080cb0332 0xc6c00c8b350092 0x2c098800f0022 0x2dc0ab86930e56) (w 0x45c124879302a6 0x1f34001857d10a2 0x662007c0a71886 0x21c11d8195064e))))) (q (q (q (q (w 0x18c06587a50c26 0x534128807b153a 0x1a5c54c854908ae 0x1140908a5514e2) (w 0x20d4430800f0202 0x54c08b80b70492 0x21443e680a70002 0x26ac001857d1886)) (q (w 0x241ea81488003 0x2007c06d06ae 0x2e14063401181fa 0xdac168401986ae) (w 0x33c127401b819e 0x224c19780188047 0x522012c4730846 0xae1e583cf033e))) (q (q (w 0x3245c280810635 0x93a017cb0704da 0x29b423a802f1446 0x9b2017c2d9160e) (w 0xac26984c701ee 0xad40cb89448067 0x304446809f0122 0x1f145ac819d036e)) (q (w 0x215442787b10f12 0xb8c158879d003a 0x207443088bf1022 0xf414c801f063e) (w 0x8a40d5401d8b46 0x5240fb822f18c6 0xc6c1ab80090032 0xaf401980cb003a)))) (q (q (q (w 0x1df43e68851000e 0x4405882e1166a 0xa405c40199886 0x125c011401d8292) (w 0x134c0df89a3098e 0x8da011c5e70056 0x35c3d880630c32 0x21541a5834d02d2)) (q (w 0x2a8c14c831f01ba 0x310c3e6831b0282 0x1534428851d0162 0xd401281168053) (w 0xa400485730036 0x8c065803d009a 0x2cd400c854d003a 0x168c01780b105c2))) (q (q (w 0x4400382d9014e 0x2b44d58c4310a2 0x152c30340098efa 0x7cc40a802d10ae) (w 0x2f944f781a7001a 0x26c23980e30782 0x4a006c72b0526 0x540d1844b048a)) (q (w 0x128405a85690056 0xc4006401389a2 0xc6c00f881d0026 0x1c06180a7001e) (w 0x2144005801105b2 0x2c41708b35014e 0x1c16c80c31886 0x244d580ad0022)))))) (q (q (q (q (q (w 0x4407380068013 0x2e1418d40098012 0xaf4053840b000a 0x2cd462182e10162) (w 0x4400480071902 0x10f424a400581fa 0x12641488b0f0b42 0x2bc1d881fb00be)) (q (w 0x8403e80eb018a 0x29c23d804909ce 0x27439582d902ee 0x440038009000a) (w 0x361338c428017 0x1c04e8b350016 0x1600280090022 0xd8c0a48c91014d))) (q (q (w 0x2e1aa823c8013 0x131a007c289002d 0x24a008c4d90056 0x112009c0a70262) (w 0x1ac408b4015800a 0x159409284d1098e 0x5e428801f103a 0xc00b80270635)) (q (w 0x140808c43014e 0x28f200bc0ad0002 0x754001401984ee 0x2a000c001002e) (w 0xb6403a84d30056 0xe000800706c6 0xc0658019008d 0x400382d90012)))) (q (q (q (w 0x2cd40c6861d014e 0x214405683bb032a 0x310c002810100d6 0x168c30e82b9106a) (w 0x1400081011886 0x1df44288015015a 0x28540068b348007 0x260008007191a)) (q (w 0x1c1768b8500a1 0x2e00180050002 0x132c18d8121087d 0x2c0068b3515aa) (w 0x310c00480cb0916 0xc3be8001000e 0x214400281010c3a 0x1e400340099356))) (q (q (w 0xe00180090002 0x1874174827715ad 0x45c322871d06c6 0xc7c08080ad0512) (w 0x14022800f0636 0x310c00080070006 0x1594008400990a2 0x240068b350006)) (q (w 0x40038005008a 0x13442b78a2e8017 0xc404a81c30aca 0x2cd45fa800b014a) (w 0x1141b18009001a 0x1c16c8005014e 0x4a002c0030002 0x1c002800305b2))))) (w 0x5d86d10002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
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
  intro h32 h42 h44 h50 h52 h58 h59 h61 h64 h96 h107 h114 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438344 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3746,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1019,Z1847,Z2736⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3930,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1189 u32 32),Z2017,Z2846⟩,⟨⟨Z613,Z4076,Z613,Z613⟩,Z1440,(R Z2299 u61 61),Z3247⟩,⟨(R u1 Z811 1),(R u96 Z1623 96),Z2439,Z3469⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3789,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1055 u69 69),Z1889,(R u50 Z2766 50)⟩,⟨⟨Z427,Z3967,Z427,Z427⟩,(R u57 Z1231 57),Z2054,Z2887⟩,⟨⟨(R u6 Z653 6),(R (R Z4120 u42 42) u60 60),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1490,Z2337,(R u96 Z3305 96)⟩,⟨(R Z895 u114 114),(R u65 Z1673 65),Z2487,Z3522⟩⟩,⟨⟨⟨Z161,Z3837,Z161,Z161⟩,(R u70 Z1099 70),(R u70 Z1941 70),(R Z2805 u114 114)⟩,⟨⟨Z501,Z4011,Z501,Z501⟩,Z1328,(R u107 Z2203 107),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z694 7),(R Z4162 u60 60),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1532,Z2369,Z3335⟩,⟨Z928,Z1746,(R (R Z2618 u52 52) u59 59),Z3579⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3882,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1139 71),(R u7 Z1976 7),Z2823⟩,⟨⟨Z559,(R Z4052 u42 42),Z559,Z559⟩,Z1389,(R u107 Z2258 107),Z3098⟩,⟨(R u71 Z732 71),(R u96 Z1566 96),Z2412,Z3390⟩,⟨(R Z975 u52 52),Z1800,Z2683,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3759,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1028 u5 5),Z1852,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3936,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1196,Z2025,Z2853⟩,⟨⟨Z622,Z4086,Z622,Z622⟩,Z1457,Z2304,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z830 65),(R u96 Z1634 96),(R Z2459 u64 64),Z3481⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3805,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1065 6),(R Z1900 u69 69),(R u50 Z2771 50)⟩,⟨⟨Z450,(R Z3973 u60 60),Z450,Z450⟩,Z1280,Z2062,Z2896⟩,⟨⟨(R u70 Z667 70),(R Z4137 u60 60),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1505 u32 32),(R Z2351 u42 42),(R u96 Z3309 96)⟩,⟨Z900,(R u50 Z1696 50),(R u57 (R u50 Z2497 50) 57),Z3547⟩⟩,⟨⟨⟨Z188,Z3861,Z188,Z188⟩,Z1105,(R u70 Z1949 70),Z2809⟩,⟨⟨(R u107 Z510 107),Z4023,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1346 u59 59),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u7 Z703 7),(R Z4166 u60 60),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1547,Z2382,Z3353⟩,⟨Z935,Z1773,Z2630,Z3593⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3886,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1148 71),(R u71 Z1991 71),Z2833⟩,⟨⟨Z578,(R Z4060 u60 60),Z578,Z578⟩,(R u96 Z1407 96),Z2264,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z752,Z1571,Z2416,Z3417⟩,⟨Z983,Z1828,Z2693,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z1869,Z2755⟩,⟨⟨(R u1 Z386 1),Z3948,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u96 Z1204 96),Z2038,Z2857⟩,⟨⟨Z633,(R Z4102 u42 42),Z633,Z633⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),(R u96 Z3294 96)⟩,⟨(R u50 Z854 50),(R u96 Z1638 96),Z2471,Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1073 6),(R u6 Z1918 6),Z2787⟩,⟨⟨Z463,Z3978,Z463,Z463⟩,(R Z1292 u58 58),Z2154,Z2903⟩,⟨⟨(R u70 Z674 70),Z4154,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1511 96),Z2359,Z3318⟩,⟨Z907,Z1720,(R u50 Z2548 50),Z3566⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3874,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1118 7),Z1958,Z2813⟩,⟨⟨Z521,Z4034,Z521,Z521⟩,(R (R Z1371 u89 89) u123 123),(R u107 Z2250 107),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u71 Z717 71),Z1553,Z2390,Z3376⟩,⟨Z945,Z1778,(R (R Z2644 u113 113) u123 123),Z3613⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3908,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),(R u71 Z1999 71),Z2837⟩,⟨⟨Z590,Z4065,Z590,Z590⟩,Z1411,Z2269,(R Z3208 u125 125)⟩,⟨(R u96 Z775 96),Z1576,(R u107 Z2421 107),Z3433⟩,⟨Z995,Z1832,(R Z2697 u114 114),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1045,Z1881,Z2761⟩,⟨⟨(R u65 Z405 65),Z3956,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),Z2045,(R Z2883 u64 64)⟩,⟨⟨(R u6 Z647 6),(R Z4115 u42 42),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,Z2329,Z3298⟩,⟨Z872,(R u1 Z1647 1),Z2483,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1089 70),(R u6 Z1925 6),(R Z2800 u114 114)⟩,⟨⟨Z474,Z3997,Z474,Z474⟩,(R u122 Z1308 122),(R u122 Z2162 122),Z2909⟩,⟨⟨Z682,Z4158,Z682,Z682⟩,(R u96 Z1518 96),Z2363,Z3327⟩,⟨Z921,(R Z1742 u114 114),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3572⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3878,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1126 7),(R u7 Z1968 7),Z2818⟩,⟨⟨(R Z550 u44 44),Z4046,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1375,(R u107 Z2254 107),(R u122 Z3092 122)⟩,⟨(R u71 Z726 71),(R u96 Z1562 96),(R Z2404 u43 43),Z3384⟩,⟨Z951,(R u107 Z1786 107),Z2679,Z3635⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3917 u42 42),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1170,(R u71 Z2004 71),Z2841⟩,⟨⟨(R Z602 u5 5),Z4072,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1419 96),Z2283,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z787,(R u96 Z1614 96),(R u107 Z2427 107),Z3445⟩,⟨Z1001,Z1839,(R Z2721 u61 61),Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3754,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1022,Z1849,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3932,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1191 96),Z2019,Z2847⟩,⟨⟨Z616,(R Z4079 u42 42),Z616,Z616⟩,(R Z1450 u61 61),(R Z2300 u61 61),Z3257⟩,⟨Z814,(R u96 Z1626 96),(R (R Z2456 u44 44) u64 64),Z3472⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3792,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1057,Z1890,Z2767⟩,⟨⟨Z433,Z3968,Z433,Z433⟩,Z1269,Z2059,Z2888⟩,⟨⟨Z656,(R Z4121 u42 42),Z656,Z656⟩,Z1491,Z2339,(R u96 Z3306 96)⟩,⟨(R Z896 u114 114),(R u65 Z1679 65),(R u57 (R u50 Z2490 50) 57),Z3524⟩⟩,⟨⟨⟨Z162,Z3839,Z162,Z162⟩,(R u70 Z1100 70),(R u70 Z1944 70),Z2806⟩,⟨⟨(R u107 Z504 107),Z4016,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1339,(R u107 Z2205 107),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z697 7),Z4163,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1534,Z2371,Z3339⟩,⟨Z929,Z1749,(R (R Z2619 u52 52) u59 59),Z3585⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3883,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1142 71),(R u7 Z1977 7),Z2824⟩,⟨⟨Z571,Z4057,Z571,Z571⟩,(R (R Z1400 u32 32) u60 60),(R u107 Z2259 107),(R Z3103 u123 123)⟩,⟨Z735,(R u96 Z1567 96),(R u107 Z2413 107),Z3407⟩,⟨(R Z977 u52 52),Z1812,Z2690,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1032,Z1858,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3938,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u96 Z1198 96),Z2028,Z2854⟩,⟨⟨Z625,(R Z4087 u60 60),Z625,Z625⟩,Z1462,Z2306,(R Z3261 u125 125)⟩,⟨(R (R Z840 u89 89) u113 113),(R u96 Z1635 96),(R (R Z2460 u44 44) u64 64),Z3486⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3806,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1067 6),(R Z1901 u69 69),Z2781⟩,⟨⟨Z451,(R Z3974 u60 60),Z451,Z451⟩,Z1281,(R u57 Z2081 57),Z2898⟩,⟨⟨(R u70 Z668 70),Z4143,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1508 96),Z2356,(R u96 Z3310 96)⟩,⟨Z902,(R u50 Z1699 50),(R u57 Z2499 57),Z3550⟩⟩,⟨⟨⟨Z189,Z3866,Z189,Z189⟩,Z1110,(R u70 Z1950 70),Z2810⟩,⟨⟨(R u107 Z513 107),(R Z4029 u60 60),(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1348 u59 59),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u7 Z704 7),Z4167,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1549,Z2384,Z3372⟩,⟨Z937,(R u107 Z1774 107),Z2639,Z3596⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3896,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1150 71),(R u71 Z1993 71),Z2834⟩,⟨⟨Z579,Z4061,Z579,Z579⟩,(R u96 Z1408 96),Z2266,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z760 u32 32),Z1572,Z2418,Z3425⟩,⟨Z984,Z1829,(R Z2694 u114 114),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,(R Z1874 u5 5),Z2756⟩,⟨⟨Z391,Z3950,Z391,Z391⟩,(R u96 Z1207 96),Z2040,Z2859⟩,⟨⟨(R u6 Z635 6),Z4107,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1478 u125 125),(R Z2326 u125 125),Z3295⟩,⟨Z856,(R u96 Z1639 96),Z2476,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1074 6),(R u6 Z1920 6),Z2788⟩,⟨⟨Z468,Z3987,Z468,Z468⟩,(R Z1293 u58 58),(R u122 Z2155 122),Z2906⟩,⟨⟨(R u70 Z676 70),(R Z4155 u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,Z2360,Z3319⟩,⟨Z913,Z1721,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3568⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3875,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1120 7),(R u7 Z1962 7),Z2814⟩,⟨⟨Z527,(R Z4037 u42 42),Z527,Z527⟩,(R (R Z1372 u89 89) u123 123),(R u107 Z2251 107),(R u122 (R Z2998 u114 114) 122)⟩,⟨(R u71 Z720 71),(R Z1555 u32 32),Z2392,Z3378⟩,⟨Z947,(R u107 Z1780 107),(R Z2645 u123 123),Z3620⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3910,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1156 71),(R u71 Z2000 71),Z2838⟩,⟨⟨Z596,(R Z4066 u42 42),Z596,Z596⟩,(R u96 Z1412 96),Z2276,Z3211⟩,⟨(R u96 Z777 96),Z1578,Z2422,Z3434⟩,⟨Z998,Z1833,(R Z2699 u114 114),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1048,Z1883,Z2762⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3957 u42 42),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1225 57),Z2048,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z648 6),(R Z4117 u42 42),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1486,Z2331,(R u96 Z3299 96)⟩,⟨Z873,(R u1 Z1649 1),Z2484,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1091 70),(R u70 Z1935 70),(R Z2801 u114 114)⟩,⟨⟨Z480,Z4003,Z480,Z480⟩,(R Z1316 u89 89),(R u122 Z2163 122),Z2910⟩,⟨⟨Z686,(R Z4159 u60 60),Z686,Z686⟩,(R u96 Z1519 96),Z2365,Z3328⟩,⟨Z924,(R Z1743 u114 114),Z2594,Z3574⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3879,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),(R u7 Z1971 7),Z2819⟩,⟨⟨(R Z552 u44 44),Z4047,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1377,(R u107 Z2255 107),(R u122 Z3093 122)⟩,⟨(R u71 Z727 71),(R u96 Z1563 96),(R u107 Z2409 107),Z3385⟩,⟨Z952,(R u107 Z1789 107),Z2680,Z3639⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3918 u42 42),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1176,Z2005,Z2843⟩,⟨⟨Z609,Z4073,Z609,Z609⟩,(R u96 Z1420 96),Z2287,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z795 1),(R u96 Z1618 96),Z2432,Z3446⟩,⟨Z1002,Z1841,(R Z2722 u61 61),Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1025 u5 5),Z1850,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z368,(R Z3933 u60 60),Z368,Z368⟩,Z1193,Z2022,Z2849⟩,⟨⟨Z618,Z4084,Z618,Z618⟩,(R Z1451 u61 61),(R Z2301 u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u65 Z821 65),(R u96 Z1627 96),(R Z2457 u44 44),Z3477⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3801,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1060 6),Z1892,Z2768⟩,⟨⟨(R Z443 u42 42),Z3970,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1274,Z2060,Z2890⟩,⟨⟨(R u70 Z661 70),(R Z4122 u42 42),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1499,Z2343,Z3307⟩,⟨(R Z897 u114 114),(R (R Z1687 u105 105) u113 113),(R u57 (R u50 Z2493 50) 57),Z3545⟩⟩,⟨⟨⟨Z164,Z3841,Z164,Z164⟩,(R u70 Z1102 70),(R u70 Z1946 70),Z2807⟩,⟨⟨Z506,Z4017,Z506,Z506⟩,(R Z1344 u59 59),(R u107 Z2214 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z700 7),Z4164,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1545,Z2380,Z3341⟩,⟨Z931,Z1752,Z2626,Z3589⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3884,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1144 71),(R u7 Z1978 7),Z2829⟩,⟨⟨Z576,Z4058,Z576,Z576⟩,(R u96 Z1402 96),Z2260,Z3158⟩,⟨Z739,(R u96 Z1569 96),(R u107 Z2414 107),Z3413⟩,⟨Z978,(R (R Z1824 u44 44) u52 52),Z2691,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1034,Z1860,Z2753⟩,⟨⟨(R u1 Z383 1),Z3941,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u96 Z1200 96),Z2033,Z2855⟩,⟨⟨(R Z627 u69 69),Z4088,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1468,Z2317,(R Z3262 u123 123)⟩,⟨Z845,(R u96 Z1636 96),(R (R Z2461 u44 44) u64 64),Z3500⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3818,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1069 6),(R Z1902 u69 69),Z2782⟩,⟨⟨Z459,Z3975,Z459,Z459⟩,Z1286,(R u57 Z2083 57),Z2899⟩,⟨⟨(R u70 Z670 70),(R Z4144 u60 60),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1509 96),Z2357,Z3311⟩,⟨Z903,(R u50 Z1705 50),(R u57 Z2502 57),Z3563⟩⟩,⟨⟨⟨Z190,Z3868,Z190,Z190⟩,(R u7 Z1113 7),(R u70 Z1951 70),Z2811⟩,⟨⟨(R u107 Z516 107),Z4030,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1365,(R (R u107 Z2221 107) u123 123),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u7 Z706 7),Z1550,Z2385,Z3373⟩,⟨Z939,Z1775,(R (R Z2641 u113 113) u123 123),Z3598⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3901,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),(R u71 Z1994 71),Z2835⟩,⟨⟨Z580,Z4062,Z580,Z580⟩,Z1409,Z2267,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u96 Z771 96),Z1573,(R u107 Z2419 107),Z3427⟩,⟨Z990,Z1830,(R Z2695 u114 114),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1041,(R Z1875 u5 5),(R u50 Z2758 50)⟩,⟨⟨(R u65 Z396 65),Z3951,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1212,Z2042,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),(R Z4110 u60 60),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),Z3296⟩,⟨(R u50 Z860 50),Z1640,Z2479,Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1076 6),(R u6 Z1923 6),Z2793⟩,⟨⟨Z472,(R Z3993 u42 42),Z472,Z472⟩,(R Z1294 u58 58),(R u122 Z2157 122),Z2907⟩,⟨⟨(R u70 Z677 70),Z4156,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,Z2361,Z3320⟩,⟨Z916,Z1724,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3569⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3876,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1122 7),(R u7 Z1965 7),Z2815⟩,⟨⟨Z529,Z4043,Z529,Z529⟩,(R Z1373 u123 123),(R u107 Z2252 107),(R u122 Z3089 122)⟩,⟨(R u71 Z721 71),(R Z1558 u32 32),Z2396,Z3380⟩,⟨Z949,(R u107 Z1783 107),(R (R Z2646 u113 113) u123 123),Z3632⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3912,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,(R u71 Z2002 71),Z2839⟩,⟨⟨Z599,Z4068,Z599,Z599⟩,(R u96 Z1414 96),Z2277,Z3231⟩,⟨(R u96 Z781 96),Z1579,Z2424,Z3437⟩,⟨Z999,Z1834,Z2700,Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1051 u69 69),Z1884,(R u50 Z2764 50)⟩,⟨⟨Z421,(R Z3958 u42 42),Z421,Z421⟩,(R u57 Z1226 57),Z2049,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z650 6),(R Z4118 u42 42),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,Z2332,(R u96 Z3300 96)⟩,⟨Z882,(R u1 Z1658 1),Z2485,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1093 70),(R u70 Z1938 70),(R Z2802 u114 114)⟩,⟨⟨(R Z496 u43 43),(R Z4009 u60 60),(R Z496 u43 43),(R Z496 u43 43)⟩,Z1322,(R Z2165 u105 105),Z2911⟩,⟨⟨(R u7 Z688 7),Z4160,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1522 96),Z2366,Z3331⟩,⟨Z925,(R Z1744 u114 114),(R (R Z2615 u52 52) u59 59),Z3575⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3880,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),(R u7 Z1973 7),Z2820⟩,⟨⟨(R Z553 u44 44),Z4048,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1378,(R u107 Z2256 107),Z3095⟩,⟨(R u71 Z729 71),(R u96 Z1564 96),Z2410,Z3386⟩,⟨(R Z973 u52 52),Z1795,Z2681,Z3641⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3923,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1184 u32 32),Z2011,Z2844⟩,⟨⟨Z610,(R Z4074 u60 60),Z610,Z610⟩,Z1421,Z2289,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u1 Z798 1),(R u96 Z1619 96),Z2435,Z3456⟩,⟨Z1003,Z1844,(R Z2725 u61 61),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1027 u5 5),Z1851,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z373 1),(R Z3934 u60 60),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1194 96),Z2023,Z2850⟩,⟨⟨Z619,Z4085,Z619,Z619⟩,(R Z1453 u61 61),(R Z2302 u61 61),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u65 Z824 65),(R u96 Z1629 96),(R (R Z2458 u44 44) u64 64),Z3479⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3803,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1063 6),Z1895,(R u50 Z2770 50)⟩,⟨⟨Z448,Z3972,Z448,Z448⟩,Z1275,Z2061,Z2891⟩,⟨⟨(R u70 Z664 70),Z4136,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1500,Z2345,(R u96 Z3308 96)⟩,⟨Z898,Z1693,(R u57 (R u50 Z2496 50) 57),Z3546⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,(R u70 Z1103 70),(R u70 Z1947 70),Z2808⟩,⟨⟨(R u107 Z507 107),(R Z4021 u42 42),(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1345 u59 59),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u7 Z701 7),(R Z4165 u60 60),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1546,Z2381,Z3351⟩,⟨Z933,(R Z1768 u43 43),Z2627,Z3591⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3885,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1146 71),(R u71 Z1988 71),Z2832⟩,⟨⟨Z577,Z4059,Z577,Z577⟩,(R u96 Z1406 96),Z2262,Z3178⟩,⟨Z743,(R u96 Z1570 96),(R u107 Z2415 107),Z3415⟩,⟨Z979,(R (R Z1825 u44 44) u52 52),Z2692,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1035,Z1866,(R u50 Z2754 50)⟩,⟨⟨(R u1 Z385 1),Z3946,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1202,Z2034,Z2856⟩,⟨⟨(R Z628 u69 69),Z4089,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨Z847,(R u96 Z1637 96),Z2470,Z3501⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3823,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1071 6),(R u6 Z1912 6),Z2783⟩,⟨⟨Z460,Z3976,Z460,Z460⟩,(R Z1291 u58 58),(R (R Z2086 u42 42) u43 43),Z2902⟩,⟨⟨(R u70 Z673 70),Z4153,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1510 96),Z2358,Z3317⟩,⟨Z905,(R Z1715 u42 42),(R u57 Z2505 57),Z3564⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3873,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),Z1952,Z2812⟩,⟨⟨(R u107 Z519 107),Z4032,(R u107 Z519 107),(R u107 Z519 107)⟩,(R (R Z1370 u89 89) u123 123),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u71 Z714 71),Z1552,Z2386,Z3375⟩,⟨Z942,(R u107 Z1777 107),(R (R Z2642 u113 113) u123 123),Z3610⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3906,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),(R u71 Z1997 71),Z2836⟩,⟨⟨Z584,Z4063,Z584,Z584⟩,Z1410,Z2268,(R (R Z3183 u58 58) u61 61)⟩,⟨Z772,Z1575,(R u107 Z2420 107),Z3432⟩,⟨Z992,Z1831,(R Z2696 u114 114),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,Z1880,(R u50 Z2760 50)⟩,⟨⟨(R u65 Z399 65),Z3952,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1220 57),Z2043,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z642 6),(R Z4114 u42 42),(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),(R u96 Z3297 96)⟩,⟨(R u50 Z863 50),(R u1 Z1644 1),Z2482,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1086 70),(R u6 Z1924 6),Z2794⟩,⟨⟨Z473,(R Z3994 u42 42),Z473,Z473⟩,(R Z1295 u58 58),(R u122 Z2160 122),Z2908⟩,⟨⟨(R u70 Z679 70),Z4157,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1516,Z2362,Z3321⟩,⟨Z919,Z1730,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3570⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3877,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1124 7),(R u7 Z1967 7),Z2817⟩,⟨⟨Z539,(R Z4045 u60 60),Z539,Z539⟩,(R (R Z1374 u89 89) u123 123),(R u107 Z2253 107),(R u122 Z3090 122)⟩,⟨(R u71 Z723 71),(R u96 Z1561 96),Z2398,Z3382⟩,⟨Z950,Z1784,Z2678,Z3633⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3916,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,(R u71 Z2003 71),Z2840⟩,⟨⟨(R Z601 u5 5),Z4069,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1418 96),Z2280,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u96 Z784 96),Z1586,(R u107 Z2425 107),Z3443⟩,⟨Z1000,Z1837,Z2713,Z3701⟩⟩⟩,⟨⟨⟨⟨Z35,Z3787,Z35,Z35⟩,(R Z1053 u69 69),Z1886,(R u50 Z2765 50)⟩,⟨⟨Z424,Z3961,Z424,Z424⟩,(R u57 Z1229 57),Z2051,Z2886⟩,⟨⟨(R u6 Z651 6),(R Z4119 u42 42),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,Z2333,(R u96 Z3303 96)⟩,⟨(R Z894 u114 114),(R u65 Z1670 65),Z2486,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1097 70),(R u70 Z1940 70),(R Z2804 u114 114)⟩,⟨⟨(R Z500 u43 43),(R Z4010 u60 60),(R Z500 u43 43),(R Z500 u43 43)⟩,Z1327,(R u107 Z2201 107),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z691 7),Z4161,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1523 96),Z2368,Z3333⟩,⟨Z926,(R Z1745 u114 114),(R (R Z2616 u52 52) u59 59),Z3577⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3881,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1130 7),(R u7 Z1974 7),Z2821⟩,⟨⟨Z554,Z4049,Z554,Z554⟩,Z1383,(R u107 Z2257 107),Z3096⟩,⟨(R u71 Z730 71),(R u96 Z1565 96),Z2411,Z3388⟩,⟨(R Z974 u52 52),Z1799,Z2682,Z3642⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3928,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1187 u32 32),Z2016,Z2845⟩,⟨⟨Z612,Z4075,Z612,Z612⟩,Z1428,(R Z2297 u61 61),Z3246⟩,⟨(R u1 Z804 1),(R u96 Z1620 96),Z2437,Z3458⟩,⟨Z1004,Z1846,Z2729,Z3735⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
