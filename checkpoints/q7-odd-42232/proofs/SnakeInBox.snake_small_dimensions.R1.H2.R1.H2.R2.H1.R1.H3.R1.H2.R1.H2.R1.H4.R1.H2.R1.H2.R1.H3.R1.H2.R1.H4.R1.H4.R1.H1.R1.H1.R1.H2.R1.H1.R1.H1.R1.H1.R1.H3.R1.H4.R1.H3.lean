import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2474167 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178773) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 131953475846196) (lf 56628540137507) (lf 56628540137507)) (lf 12819325103) (lf 140202699612319)) (node (node (lf 139273) (lf 3457353) (lf 139273) (lf 139273)) (lf 3288703019) (lf 127007083520195) (lf 136905372803273)) (node (node (lf 88520954929301) (lf 3375485) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 14832771277) (lf 69826438324327)) (node (node (lf 4228112411) (lf 15704342535) (lf 4228112411) (lf 4228112411)) (lf 16711622837) (lf 136354476007624) (lf 16980484317))) (node (node (node (lf 303109) (lf 3178789) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 126456320278586) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1564857) (lf 8302034753247350751392)) (node (node (lf 10134659219) (lf 3408215) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 128107668906183) (lf 13355938164705535475754)) (node (node (lf 50031738724379) (lf 139269) (lf 50031738724379) (lf 50031738724379)) (lf 33538930286613) (lf 7449862223) (lf 131407411994799)) (node (node (lf 53328528793625) (lf 14630469649) (lf 53328528793625) (lf 53328528793625)) (lf 11584834533905444192282) (lf 999920078253801626) (lf 17114833145))) (node (node (node (lf 40134926082057) (lf 3211569) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 128657491050586) (lf 128104984289447) (lf 128104984289447)) (lf 13356277955) (lf 1053968771877191842)) (node (node (lf 3557007381) (lf 3391845) (lf 3557007381) (lf 3557007381)) (lf 16040468655) (lf 58829979623499) (lf 62129722712141)) (node (node (lf 837756402579759250) (lf 14630469637) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 53331750395977) (lf 16175194345)) (node (node (lf 6644129827) (lf 92369177608216) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 8389369933) (lf 1974497))) (node (node (node (lf 1679517) (lf 3522875) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 131957099724906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 630853) (lf 131407277777095)) (node (node (lf 84022336846697872777953286) (lf 3342703) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879702701) (lf 1053955576194228418) (lf 139104127639757)) (node (node (lf 85837127663781805736280084) (lf 139271) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1515577) (lf 6241689621) (lf 16980549813)) (node (node (lf 88253503491431971867082756) (lf 109962437656616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12685058221) (lf 69825498701915) (lf 3211529)))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 102266795671606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819292319) (lf 1144037465621381278)) (node (node (lf 1187977) (lf 3244363) (lf 1187977) (lf 1187977)) (lf 4094042157) (lf 1035941177349128326) (lf 1117024664621465800)) (node (node (lf 88520954912905) (lf 3473789) (lf 88520954912905) (lf 88520954912905)) (lf 12148170899) (lf 15906611405) (lf 69826438291535)) (node (node (lf 10805829787) (lf 2031623) (lf 10805829787) (lf 10805829787)) (lf 12416524441) (lf 1558297154291458122) (lf 2089087))) (node (node (node (lf 1351813) (lf 3211559) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 138550948364346) (lf 26940786663461) (lf 26940786663461)) (lf 12685025441) (lf 811075)) (node (node (lf 10403111059) (lf 3359067) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 128107668906181) (lf 131407546245291)) (node (node (lf 10404224882845128286226) (lf 10200743941) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363446580124630417428) (lf 16040730831) (lf 140203773452463)) (node (node (lf 10805829789) (lf 15435874321) (lf 10805829789) (lf 10805829789)) (lf 103916399583387) (lf 6510321755) (lf 2089209))) (node (node (node (lf 6198790635083801870468) (lf 3424565) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 139652607492186) (lf 128104984289445) (lf 128104984289445)) (lf 14161600707) (lf 195720318304324)) (node (node (lf 99516339626131) (lf 3539301) (lf 99516339626131) (lf 99516339626131)) (lf 12819226791) (lf 12175328519692063703115) (lf 7315742765)) (node (node (lf 981886983952621714) (lf 15435874309) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638307581975) (lf 101553310987325458780586000) (lf 8892402629997261095088)) (node (node (lf 11476983971) (lf 109961363914776) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 123709890977949) (lf 3195139))) (node (node (node (lf 385041) (lf 3162431) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 16644964464) (lf 102815948431523) (lf 102815948431523)) (lf 112163408068740) (lf 131407143297191)) (node (node (lf 100615985488019) (lf 3457393) (lf 100615985488019) (lf 100615985488019)) (lf 132503030833321) (lf 7315497035) (lf 1080994218401956012)) (node (node (lf 14832345243) (lf 11275395112) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 186923151294484) (lf 136905641107641)) (node (node (lf 99517413531813) (lf 128654135607336) (lf 99517413531813) (lf 99517413531813)) (lf 16980091037) (lf 6510338079) (lf 3260685)))) (node (node (node (node (lf 1597575) (lf 3195163) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 126456051843126) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 1585320401457348688)) (node (node (lf 1204243) (lf 3244369) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 1477220814650114056) (lf 1117024664621220008)) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824099) (lf 5436465223) (lf 132507192090831)) (node (node (lf 10671579287) (lf 17046683655) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 121510733439179) (lf 210015244501054))) (node (node (node (lf 188423) (lf 3424553) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 126457259802696) (lf 26940786647049) (lf 26940786647049)) (lf 1450145) (lf 6913024035)) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243499) (lf 119311039013001) (lf 1071986469458690250)) (node (node (lf 120407194837147) (lf 12080021509) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 14966972615) (lf 9372026984762097385646)) (node (node (lf 8264866511433774596240) (lf 16107044881) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844221098) (lf 8389369947) (lf 16980582625))) (node (node (node (lf 368645) (lf 3359031) (lf 368645) (lf 368645)) (node (lf 8560118005452542083208) (lf 16644833376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 195720318058532)) (node (node (lf 810733705035423876) (lf 3457383) (lf 810733705035423876) (lf 810733705035423876)) (lf 1450033) (lf 120410282221763) (lf 7584194637)) (node (node (lf 4093878299) (lf 16107044869) (lf 4093878299) (lf 4093878299)) (lf 11437260579116744491030) (lf 123709085556937) (lf 2007251)) (node (node (lf 1351717) (lf 128653061865496) (lf 1351717) (lf 1351717)) (lf 12685107373) (lf 139103322218653) (lf 3350935))) (node (node (node (lf 1302663) (lf 3391811) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 17047683198) (lf 129204361715875) (lf 129204361715875)) (lf 56629748359235) (lf 1071984270166769830)) (node (node (lf 819742003734659206) (lf 3424627) (lf 819742003734659206) (lf 819742003734659206)) (lf 3691421747) (lf 6241755205) (lf 69826572574827)) (node (node (lf 14832345237) (lf 12482723847) (lf 14832345237) (lf 14832345237)) (lf 136901614297269) (lf 22952001558) (lf 1121530463204868280)) (node (node (lf 810742502000967812) (lf 139649252048936) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216705591) (lf 69825364451407) (lf 3211535)))) (node (node (node (node (lf 873787397950718084) (lf 3178785) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338427555) (lf 138550679928886) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833775) (lf 1585320401323032608)) (node (node (lf 1812127763) (lf 3424597) (lf 1812127763) (lf 1812127763)) (lf 15906218155) (lf 110514274869385) (lf 59930565173291)) (node (node (lf 7969822190145161560200) (lf 3506559) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834789) (lf 6375989323) (lf 140203907735759)) (node (node (lf 14966579351) (lf 12080783412) (lf 14966579351) (lf 14966579351)) (lf 34638576115755) (lf 122610245001371) (lf 17114718399))) (node (node (node (lf 1237127) (lf 3195179) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218129416) (lf 138551887888456) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5033746499) (lf 15504007363)) (node (node (lf 3556941843) (lf 3473761) (lf 3556941843) (lf 3556941843)) (lf 7449600047) (lf 8560262138234951729288) (lf 1071985919098699946)) (node (node (lf 102815008776339) (lf 12482723845) (lf 102815008776339) (lf 102815008776339)) (lf 9002857885867424759956) (lf 1712209) (lf 1657386792662171696)) (node (node (lf 3422855203) (lf 16912449553) (lf 3422855203) (lf 3422855203)) (lf 855786745484361882) (lf 8389402717) (lf 2072801))) (node (node (node (lf 9887797121271134814212) (lf 3522871) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 32438613270563) (lf 131956831289446) (lf 32438613270563) (lf 32438613270563)) (lf 565315) (lf 1612345298024710182)) (node (node (lf 3691192343) (lf 3441003) (lf 3691192343) (lf 3691192343)) (lf 11215841098488869093392) (lf 129206509461699) (lf 8389501005)) (node (node (lf 6241394717) (lf 16912449541) (lf 6241394717) (lf 6241394717)) (lf 855785096552530070) (lf 8855446076609906933904) (lf 1728691)) (node (node (lf 29140078370853) (lf 139648178307096) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 1135030266232406172) (lf 3514795))) (node (node (node (lf 1695903) (lf 3342663) (lf 1695903) (lf 1695903)) (lf 1053937981860438178) (lf 6912794691) (lf 132506789404841)) (node (node (lf 31338296188949) (lf 3252619) (lf 31338296188949) (lf 31338296188949)) (lf 3959873587) (lf 13758980293) (lf 62129856897103)) (node (node (lf 2214846487) (lf 15033171975) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 136904298930377) (lf 208915598639164)) (node (node (lf 30239724216359) (lf 119858847760436) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672799) (lf 123710025195727) (lf 3326223))))) (node (node (node (node (node (lf 548883) (lf 3277077) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 16644472884) (lf 56628540203047) (lf 56628540203047)) (lf 12819325087) (lf 1144037465621479630)) (node (node (lf 270353) (lf 3490121) (lf 270353) (lf 270353)) (lf 3020251173) (lf 127007486189767) (lf 136905372803241)) (node (node (lf 119307280507029) (lf 3391869) (lf 119307280507029) (lf 119307280507029)) (lf 12282405043) (lf 15906513101) (lf 61030076833839)) (node (node (lf 4228112407) (lf 15704580202) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 123159866572952) (lf 16980353213))) (node (node (node (lf 565253) (lf 3195173) (lf 565253) (lf 565253)) (node (lf 8486322024707362447494) (lf 128655343566906) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1564849) (lf 1859683)) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 119310502125705) (lf 13355938164705535279146)) (node (node (lf 32437673615379) (lf 1187845) (lf 32437673615379) (lf 32437673615379)) (lf 31339638464533) (lf 14027448523) (lf 140203773485263)) (node (node (lf 53328528777241) (lf 14630920282) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559979) (lf 990912328639266970) (lf 2089213))) (node (node (node (lf 79790579942186610048679940) (lf 3309873) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160359) (lf 131956025983066) (lf 128105521160359) (lf 128105521160359)) (lf 13624713411) (lf 7315677253)) (node (node (lf 83417800140907063963435012) (lf 3424613) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11745452199) (lf 58829979607107) (lf 62129722712109)) (node (node (lf 981871590655615122) (lf 14630821978) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638441930775) (lf 62127843418185) (lf 16175194321)) (node (node (lf 11208532131) (lf 98966247473176) (lf 11208532131) (lf 11208532131)) (lf 68723570860077) (lf 8389369885) (lf 1144052860462170336))) (node (node (node (lf 1679533) (lf 3178813) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 16644915306) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112713432342723) (lf 131407277777063)) (node (node (lf 87421443301523) (lf 3375473) (lf 87421443301523) (lf 87421443301523)) (lf 11879702697) (lf 1679437) (lf 139104127639725)) (node (node (lf 10805813403) (lf 1187847) (lf 10805813403) (lf 10805813403)) (lf 31339772813353) (lf 22817767492) (lf 138555110105268)) (node (node (lf 95119098552483) (lf 119858042454056) (lf 95119098552483) (lf 95119098552483)) (lf 12685058205) (lf 53332690034719) (lf 3178765)))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1597573) (lf 1597573)) (node (lf 96218610196643) (lf 109963377180726) (lf 96218610196643) (lf 96218610196643)) (lf 17114325175) (lf 1843297)) (node (node (lf 1319057) (lf 3293515) (lf 1319057) (lf 1319057)) (lf 7315267629) (lf 1646665) (lf 1117024664621465768)) (node (node (lf 119307817394325) (lf 3506557) (lf 119307817394325) (lf 119307817394325)) (lf 12550856883) (lf 8707854109071898132676) (lf 69826438291503)) (node (node (lf 10805829783) (lf 2031751) (lf 10805829783) (lf 10805829783)) (lf 16711622825) (lf 1558297154291458074) (lf 69826438225983))) (node (node (node (lf 1613957) (lf 3227943) (lf 1613957) (lf 1613957)) (node (lf 31338833174565) (lf 139650460008506) (lf 31338833174565) (lf 31338833174565)) (lf 1548465) (lf 811043)) (node (node (lf 14161207443) (lf 3391835) (lf 14161207443) (lf 14161207443)) (lf 4228259887) (lf 119310502109321) (lf 130307900137643)) (node (node (lf 10404368998033204142098) (lf 10201636888) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 13893198023) (lf 9372026984762366017742)) (node (node (lf 10805829785) (lf 15436226662) (lf 10805829785) (lf 10805829785)) (lf 105015911276699) (lf 68725987057755) (lf 2089201))) (node (node (node (lf 7379382255801213173892) (lf 3473717) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 126458870415456) (lf 128104447385737) (lf 128104447385737)) (lf 15235342531) (lf 195720318304292)) (node (node (lf 99516339658901) (lf 3359079) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 113813212455107) (lf 68726792478797)) (node (node (lf 1286173) (lf 15436128358) (lf 1286173) (lf 1286173)) (lf 11437260579666835947558) (lf 101553901283135817486237712) (lf 811059)) (node (node (lf 12013854883) (lf 119856968712216) (lf 12013854883) (lf 12013854883)) (lf 11658617006051033448476) (lf 139103053766861) (lf 3219847))) (node (node (node (lf 385055) (lf 3277119) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 138554572243056) (lf 129204227498147) (lf 129204227498147)) (lf 112163609419908) (lf 1071984270166999238)) (node (node (lf 711652314142883974) (lf 3482023) (lf 711652314142883974) (lf 711652314142883974)) (lf 16174686377) (lf 5436448837) (lf 1135039063399170220)) (node (node (lf 10805813397) (lf 12080021511) (lf 10805813397) (lf 10805813397)) (lf 12416639157) (lf 186923151294484) (lf 16712016089)) (node (node (lf 6641602578041397330052) (lf 131952670539816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971885) (lf 69825498701903) (lf 3293453)))) (node (node (node (node (lf 1335443) (lf 3244315) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 128655075131446) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866551) (lf 1585320401457348640)) (node (node (lf 1543675923) (lf 3342673) (lf 1543675923) (lf 1543675923)) (lf 11879686315) (lf 1477224663142137864) (lf 1925227)) (node (node (lf 7969822190145161576596) (lf 3408255) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550824083) (lf 6376005711) (lf 132507192090799)) (node (node (lf 12819095707) (lf 17046757502) (lf 12819095707) (lf 12819095707)) (lf 34638710399027) (lf 121510733439131) (lf 1720444884026638398))) (node (node (node (lf 319495) (lf 3457321) (lf 319495) (lf 319495)) (node (lf 10920724719606218145828) (lf 128656283091016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 855787295642878112) (lf 7181459523)) (node (node (lf 1220629) (lf 3375457) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 8560262142083443769540) (lf 1071986469458690218)) (node (node (lf 102814874558611) (lf 12080685108) (lf 102814874558611) (lf 102814874558611)) (lf 134702322458773) (lf 16040714439) (lf 1974385)) (node (node (lf 1335331) (lf 16107315312) (lf 1335331) (lf 1335331)) (lf 855787295844221082) (lf 68725718605901) (lf 2072825))) (node (node (node (lf 368669) (lf 3408183) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 138553498501216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4899512387) (lf 1892455)) (node (node (lf 1237015) (lf 3506535) (lf 1237015) (lf 1237015)) (lf 62125695688749) (lf 129206375243971) (lf 7584194605)) (node (node (lf 6241361947) (lf 16107217008) (lf 6241361947) (lf 6241361947)) (lf 101717107859607) (lf 132505178579145) (lf 2007219)) (node (node (lf 29139809902627) (lf 131951596797976) (lf 29139809902627) (lf 29139809902627)) (lf 12685107357) (lf 1135030266232520908) (lf 3416479))) (node (node (node (lf 1433735) (lf 3162439) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 139654889193596) (lf 129205167055019) (lf 129205167055019)) (lf 5302198343) (lf 1071983720075411622)) (node (node (lf 1253401) (lf 3473779) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 7315497029) (lf 62129856929871)) (node (node (lf 14832607389) (lf 12483354682) (lf 14832607389) (lf 14832607389)) (lf 12416639145) (lf 22951804950) (lf 2072701)) (node (node (lf 810742502202318980) (lf 100067638165556) (lf 810742502202318980) (lf 810742502202318980)) (lf 69823216705583) (lf 69825364451359) (lf 3244303)))) (node (node (node (node (lf 1089541) (lf 3211553) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 139650191573046) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833759) (lf 15101321437)) (node (node (lf 3422740499) (lf 3473749) (lf 3422740499) (lf 3422740499)) (lf 11879686309) (lf 119311039013063) (lf 61030076801099)) (node (node (lf 1269787) (lf 1105925) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 7449731147) (lf 140203907735727)) (node (node (lf 14966841503) (lf 12214255633) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051498) (lf 120410684874907) (lf 17114587327))) (node (node (node (lf 1368199) (lf 3244331) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 139651399532616) (lf 97318121824421) (lf 97318121824421)) (lf 6644359235) (lf 15504007331)) (node (node (lf 29139004497941) (lf 3490145) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 120407194820755) (lf 12483338298) (lf 120407194820755) (lf 120407194820755)) (lf 9002839869819446395028) (lf 53331750412361) (lf 13577312605488510795824)) (node (node (lf 6644080675) (lf 16912621692) (lf 6644080675) (lf 6644080675)) (lf 1548349) (lf 6510321693) (lf 16712081633))) (node (node (node (lf 1286277) (lf 3359035) (lf 1286277) (lf 1286277)) (node (lf 58827831877675) (lf 16644882534) (lf 58827831877675) (lf 58827831877675)) (lf 5167980613) (lf 1612349146650951718)) (node (node (lf 2080563219) (lf 3457387) (lf 2080563219) (lf 2080563219)) (lf 11216124826914795126800) (lf 129207314800843) (lf 8389500973)) (node (node (lf 4093878293) (lf 16912523388) (lf 4093878293) (lf 4093878293)) (lf 828762948696850582) (lf 14698569923) (lf 134155586912434)) (node (node (lf 3020234789) (lf 98967321215016) (lf 3020234789) (lf 3020234789)) (lf 139100906021045) (lf 1826911) (lf 3547567))) (node (node (node (lf 1695919) (lf 3375433) (lf 1695919) (lf 1695919)) (lf 1053944578930204834) (lf 6912860231) (lf 136904835915977)) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3691405347) (lf 14832738507) (lf 62129856897071)) (node (node (lf 4228128799) (lf 15033491552) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 123709622395033) (lf 1711436585126035516)) (node (node (lf 56628003282983) (lf 123157382692916) (lf 56628003282983) (lf 56628003282983)) (lf 11732412989545260630046) (lf 140202833862875) (lf 3358995))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211543) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 138550545711156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 17114325179) (lf 1008928926708908190)) (node (node (lf 401425) (lf 3162443) (lf 401425) (lf 401425)) (lf 7315234859) (lf 127007486173379) (lf 132506789159081)) (node (node (lf 119307817394327) (lf 3416479) (lf 119307817394327) (lf 119307817394327)) (lf 12550840499) (lf 14832738501) (lf 69826438324303)) (node (node (lf 6375596055) (lf 16107044871) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 136354476007576) (lf 139104664395965))) (node (node (node (lf 1122437) (lf 3227941) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 131953878499386) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1564833) (lf 843875)) (node (node (lf 12013707411) (lf 3473751) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 119311039013061) (lf 13355929156955920744490)) (node (node (lf 50031738740763) (lf 1089553) (lf 50031738740763) (lf 50031738740763)) (lf 11363464596172608782372) (lf 14027448519) (lf 140203773485231)) (node (node (lf 10625473221738958618640) (lf 15033171985) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105016045559963) (lf 999919527894007962) (lf 17114800369))) (node (node (node (lf 79791760533807327459983364) (lf 3375413) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402121) (lf 16644784218) (lf 128104447402121) (lf 128104447402121)) (lf 15235326147) (lf 7315677221)) (node (node (lf 86321931657363) (lf 3457381) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 12175256455500821782594) (lf 8389501035)) (node (node (lf 981886983952629915) (lf 15033171973) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772698647) (lf 62128917192781) (lf 16175177961)) (node (node (lf 11476967587) (lf 100065759117336) (lf 11476967587) (lf 11476967587)) (lf 68723570860061) (lf 123709890977997) (lf 3162371))) (node (node (node (lf 918828892453732484) (lf 3277117) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082665643) (lf 138554169589866) (lf 102816082665643) (lf 102816082665643)) (lf 918844288368394372) (lf 128108608413863)) (node (node (lf 100615582834835) (lf 3408241) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 5436448843) (lf 1135039063399416012)) (node (node (lf 10537361557) (lf 1105937) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 22817767444) (lf 16712114409)) (node (node (lf 99517145063587) (lf 123156577386536) (lf 99517145063587) (lf 99517145063587)) (lf 16980091061) (lf 6510338127) (lf 3195149)))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 1204359) (lf 1204359)) (node (lf 100616656707747) (lf 119858981978166) (lf 100616656707747) (lf 100616656707747)) (lf 17114325167) (lf 53332690051153)) (node (node (lf 1450129) (lf 3342667) (lf 1450129) (lf 1450129)) (lf 4094009381) (lf 44535120453701) (lf 1080992019110232232)) (node (node (lf 119307280490633) (lf 3539325) (lf 119307280490633) (lf 119307280490633)) (lf 12282388643) (lf 1695823) (lf 110620845065368920025317422)) (node (node (lf 12819112095) (lf 16912449543) (lf 12819112095) (lf 12819112095)) (lf 16711622809) (lf 1558296054712582170) (lf 210015244632158))) (node (node (node (lf 1105927) (lf 3375401) (lf 1105927) (lf 1105927)) (node (lf 31339370061863) (lf 119860189937736) (lf 31339370061863) (lf 31339370061863)) (lf 1548449) (lf 7181492323)) (node (node (lf 12013756563) (lf 3440987) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 128106595131529) (lf 131407411765419)) (node (node (lf 10404369013426501156891) (lf 11274616837) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11363464596172608667668) (lf 14966972619) (lf 9372026984762366017710)) (node (node (lf 10805813401) (lf 15704342545) (lf 10805813401) (lf 10805813401)) (lf 105015911211163) (lf 53332555816989) (lf 2089185))) (node (node (node (lf 7379454313395251101828) (lf 3506485) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 128657893703776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161633475) (lf 195719646969892)) (node (node (lf 702645114753925252) (lf 3408231) (lf 702645114753925252) (lf 702645114753925252)) (lf 16040583343) (lf 120410416455883) (lf 68726792478765)) (node (node (lf 2214830107) (lf 15704342533) (lf 2214830107) (lf 2214830107)) (lf 11437260579666835947542) (lf 114912858317001) (lf 24831082546)) (node (node (lf 15235113123) (lf 123155503644696) (lf 15235113123) (lf 15235113123)) (lf 11658900734477227884572) (lf 139103053766813) (lf 3227907))) (node (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 139654083887216) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 1071984270166999206)) (node (node (lf 819738705199775878) (lf 3359091) (lf 819738705199775878) (lf 819738705199775878)) (lf 8855234388183685070992) (lf 6241787981) (lf 1957999)) (node (node (lf 12684894365) (lf 12080701492) (lf 12684894365) (lf 12684894365)) (lf 101717107974313) (lf 22952001606) (lf 16712016057)) (node (node (lf 774711505958748292) (lf 16644374568) (lf 774711505958748292) (lf 774711505958748292)) (lf 139100905971869) (lf 69825498701855) (lf 3326221)))) (node (node (node (node (lf 1597587) (lf 3277083) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 131953610063926) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866543) (lf 12986944728738600452128)) (node (node (lf 1812111379) (lf 3375445) (lf 1812111379) (lf 1812111379)) (lf 11611234469) (lf 119310502125765) (lf 61030211084387)) (node (node (lf 7969822186296669536392) (lf 3441023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 6863008549520194945170) (lf 7449747535) (lf 132507192058063)) (node (node (lf 14966579355) (lf 10201735192) (lf 14966579355) (lf 14966579355)) (lf 34638710399019) (lf 121510733373595) (lf 1720444884026638398))) (node (node (node (lf 581639) (lf 3522857) (lf 581639) (lf 581639)) (node (lf 10920688686960707141640) (lf 131954818023496) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1597507) (lf 7181459491)) (node (node (lf 1677893651) (lf 3408225) (lf 1677893651) (lf 1677893651)) (lf 4228243495) (lf 7969930299079227113608) (lf 1071986469458493610)) (node (node (lf 120407060603027) (lf 12214255621) (lf 120407060603027) (lf 120407060603027)) (lf 6936804533563976614036) (lf 16040845519) (lf 62129856946257)) (node (node (lf 2617548835) (lf 2031633) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 68725718605853) (lf 16980517089))) (node (node (node (lf 630813) (lf 3424567) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 139653010145376) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4899512387) (lf 1612349146651181126)) (node (node (lf 30238650343447) (lf 3359083) (lf 30238650343447) (lf 30238650343447)) (lf 62125695688745) (lf 129207314784459) (lf 68727060930637)) (node (node (lf 2214830101) (lf 2031621) (lf 2214830101) (lf 2214830101)) (lf 105015642742935) (lf 8265082710607389065360) (lf 1859795)) (node (node (lf 2751766563) (lf 16644243480) (lf 2751766563) (lf 2751766563)) (lf 16980091067) (lf 1008927827197264028) (lf 3449251))) (node (node (node (lf 1695879) (lf 3211591) (lf 1695879) (lf 1695879)) (lf 129205167022243) (lf 56630151028807) (lf 136905372803303)) (node (node (lf 18143619768341) (lf 3506547) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 7315628109) (lf 62129856929839)) (node (node (lf 8117414157133615939732) (lf 13422878792) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416639129) (lf 188022797156374) (lf 208915598770268)) (node (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 8523604047) (lf 3260687)))) (node (node (node (node (lf 73733) (lf 3244321) (lf 73733) (lf 73733)) (node (lf 127005875364007) (lf 109963645616186) (lf 127005875364007) (lf 127005875364007)) (lf 9371806279240076607646) (lf 15101321433)) (node (node (lf 3422773267) (lf 3490133) (lf 3422773267) (lf 3422773267)) (lf 12684992677) (lf 128107132035271) (lf 61030076801067)) (node (node (lf 50029859676187) (lf 1089543) (lf 50029859676187) (lf 50029859676187)) (lf 29140480991253) (lf 6375989319) (lf 140203773485287)) (node (node (lf 8191210140627843104918) (lf 12215001142) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455804051482) (lf 999920078253867210) (lf 140203773386943))) (node (node (node (lf 1630343) (lf 3309867) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 123159932829786) (lf 101716168335525) (lf 101716168335525)) (lf 6644392003) (lf 15772442819)) (node (node (lf 1946361877) (lf 3514795) (lf 1946361877) (lf 1946361877)) (lf 11879702695) (lf 8560262142083443753096) (lf 7584194667)) (node (node (lf 120409073901723) (lf 13422362629) (lf 120409073901723) (lf 120409073901723)) (lf 9002857884217955877012) (lf 62127843434569) (lf 1657386792661942320)) (node (node (lf 3422871587) (lf 17046683665) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 68725987057741) (lf 2040049))) (node (node (node (lf 1679493) (lf 3391803) (lf 1679493) (lf 1679493)) (node (lf 58827831894059) (lf 138553901154406) (lf 58827831894059) (lf 58827831894059)) (lf 5167980613) (lf 13208364209366475784230)) (node (node (lf 3691175955) (lf 3285391) (lf 3691175955) (lf 3691175955)) (lf 11216124826914660876304) (lf 129207314768067) (lf 132507057873101)) (node (node (lf 6241361941) (lf 17046683653) (lf 6241361941) (lf 6241361941)) (lf 855785096552431766) (lf 14698569875) (lf 16980582645)) (node (node (lf 3557105701) (lf 100066832859176) (lf 3557105701) (lf 3557105701)) (lf 139100906021037) (lf 6510338139) (lf 3383707))) (node (node (node (lf 927837191354318982) (lf 3408201) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064422562) (lf 98531217785703672605851654) (lf 136904835915945)) (node (node (lf 10330428900450345598984) (lf 3187075) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3691405331) (lf 15906480331) (lf 69826572574799)) (node (node (lf 6375612447) (lf 15435874311) (lf 6375612447) (lf 6375612447)) (lf 12416622761) (lf 136904298930329) (lf 1711436585126035516)) (node (node (lf 56628540153895) (lf 126455917625396) (lf 56628540153895) (lf 56628540153895)) (lf 11732696719070832476190) (lf 123710025195679) (lf 3391763))))) (node (node (node (node (node (lf 1204357) (lf 3227927) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 139650057355316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819292335) (lf 1144037465621479582)) (node (node (lf 663569) (lf 3195211) (lf 663569) (lf 663569)) (lf 3288703013) (lf 927851487757353094) (lf 136904835670185)) (node (node (lf 119307280507017) (lf 3441021) (lf 119307280507017) (lf 119307280507017)) (lf 12148170915) (lf 15906480325) (lf 69826438324271)) (node (node (lf 6375858207) (lf 16107233392) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 1794139) (lf 1139544861982818492))) (node (node (node (lf 1220741) (lf 3162407) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 16644522042) (lf 1384489) (lf 1384489)) (lf 1548473) (lf 876643)) (node (node (lf 14161191059) (lf 3490135) (lf 14161191059) (lf 14161191059)) (lf 3288719403) (lf 128107132035269) (lf 131407546245323)) (node (node (lf 50031738707987) (lf 1187973) (lf 50031738707987) (lf 50031738707987)) (lf 11363464596172608782356) (lf 14966989007) (lf 140203773452495)) (node (node (lf 10625756950164884652048) (lf 15033573472) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 103916399648923) (lf 1810525) (lf 17114800353))) (node (node (node (lf 110512261243017) (lf 3391797) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 138553095848026) (lf 97318121808009) (lf 97318121808009)) (lf 13624729795) (lf 6644342821)) (node (node (lf 99516071190675) (lf 3506533) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 12175328513094859710530) (lf 7315742797)) (node (node (lf 981886983818403986) (lf 15033475168) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307680295) (lf 62128917192777) (lf 16175145137)) (node (node (lf 15235063971) (lf 102264782405656) (lf 15235063971) (lf 15235063971)) (lf 68723570810925) (lf 139103322218715) (lf 3187075))) (node (node (node (lf 253969) (lf 3309885) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 139653681234026) (lf 129204361732267) (lf 129204361732267)) (lf 109964384813188) (lf 127008828350631)) (node (node (lf 100615985504407) (lf 3441009) (lf 100615985504407) (lf 100615985504407)) (lf 11879686313) (lf 5167996997) (lf 1135039063399415980)) (node (node (lf 12684861595) (lf 10201653272) (lf 12684861595) (lf 12684861595)) (lf 31339772715033) (lf 22817570836) (lf 16712114393)) (node (node (lf 99517413499043) (lf 126455112319016) (lf 99517413499043) (lf 99517413499043)) (lf 16980091053) (lf 8523620447) (lf 3244301)))) (node (node (node (node (lf 1335431) (lf 3162395) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 123157516910646) (lf 127004935774371) (lf 127004935774371)) (lf 17114325151) (lf 53332689952801)) (node (node (lf 1712273) (lf 3178833) (lf 1712273) (lf 1712273)) (lf 7315234853) (lf 1477224663142154308) (lf 1117020816129196200)) (node (node (lf 119309428007061) (lf 3359103) (lf 119309428007061) (lf 119309428007061)) (lf 12282388627) (lf 5436465227) (lf 132507192090855)) (node (node (lf 14966595743) (lf 16912539772) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 122610379350219) (lf 210015244632126))) (node (node (node (lf 73735) (lf 3408169) (lf 73735) (lf 73735)) (node (lf 31339370061861) (lf 123158724870216) (lf 31339370061861) (lf 31339370061861)) (lf 1515681) (lf 6913024067)) (node (node (lf 14161240211) (lf 3490139) (lf 14161240211) (lf 14161240211)) (lf 3154468903) (lf 128107668971721) (lf 129207851638955)) (node (node (lf 102815008792731) (lf 11275378728) (lf 102815008792731) (lf 102815008792731)) (lf 99517816152213) (lf 16040714443) (lf 9372026984762365821102)) (node (node (lf 15100813465) (lf 15704662122) (lf 15100813465) (lf 15100813465)) (lf 7010609527555859234970) (lf 6241869901) (lf 16980582641))) (node (node (node (lf 237585) (lf 3522869) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 131956428636256) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8338874188302428700867) (lf 1603340847549022244)) (node (node (lf 810733704834072708) (lf 3424615) (lf 810733704834072708) (lf 810733704834072708)) (lf 8781505959783715651750) (lf 129206509478091) (lf 8389533805)) (node (node (lf 1946378261) (lf 15704563818) (lf 1946378261) (lf 1946378261)) (lf 11437233557518980268054) (lf 132505178595529) (lf 2007267)) (node (node (lf 8338730055520019054755) (lf 126454038577176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685107381) (lf 139103322218701) (lf 3326211))) (node (node (node (lf 9961593105864873607174) (lf 3547567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 16913465468) (lf 102816082649251) (lf 102816082649251)) (lf 4899528771) (lf 1044962122311188646)) (node (node (lf 819742003801809030) (lf 3391859) (lf 819742003801809030) (lf 819742003801809030)) (lf 1466419) (lf 7315529805) (lf 62129856929895)) (node (node (lf 12684861589) (lf 12214919222) (lf 12684861589) (lf 12684861589)) (lf 101717107974297) (lf 188022797156374) (lf 16711884985)) (node (node (lf 810740302977712260) (lf 138549740404776) (lf 810740302977712260) (lf 810740302977712260)) (lf 1564735) (lf 8523604059) (lf 3162383)))) (node (node (node (node (lf 1597603) (lf 3490077) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 16644489270) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866527) (lf 1585320401457250336)) (node (node (lf 3422724115) (lf 3391829) (lf 3422724115) (lf 3422724115)) (lf 12684992683) (lf 128106595147973) (lf 61030211084331)) (node (node (lf 7969822190145161576584) (lf 3473791) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482805) (lf 5302214727) (lf 132507192058031)) (node (node (lf 12819095703) (lf 12080021521) (lf 12819095703) (lf 12819095703)) (lf 33539064487979) (lf 122610245066907) (lf 17114718431))) (node (node (node (lf 1122439) (lf 3162411) (lf 1122439) (lf 1122439)) (node (lf 10920724715757726105608) (lf 16644636744) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5033730115) (lf 15772475619)) (node (node (lf 1946329107) (lf 3440993) (lf 1946329107) (lf 1946329107)) (lf 7449468967) (lf 8560226109437932765320) (lf 1062978719843958954)) (node (node (lf 120409073885339) (lf 12214902838) (lf 120409073885339) (lf 120409073885339)) (lf 9002857885867424759972) (lf 8781650092566125297862) (lf 1657386792662171728)) (node (node (lf 2885984291) (lf 2031761) (lf 2885984291) (lf 2885984291)) (lf 846779546229620890) (lf 6510321741) (lf 2072817))) (node (node (node (lf 630829) (lf 3506487) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 128658296356966) (lf 1400875) (lf 1400875)) (lf 5167947843) (lf 1612349146651181094)) (node (node (lf 2080579607) (lf 3391851) (lf 2080579607) (lf 2080579607)) (lf 62125695672361) (lf 120410416439491) (lf 68727060930605)) (node (node (lf 4093911069) (lf 2031749) (lf 4093911069) (lf 4093911069)) (lf 855785096552530086) (lf 8855446076609906966672) (lf 1859763)) (node (node (lf 3557072931) (lf 138548666662936) (lf 3557072931) (lf 3557072931)) (lf 103916399665325) (lf 1135030266232520860) (lf 3482023))) (node (node (node (lf 1433759) (lf 3227975) (lf 1433759) (lf 1433759)) (lf 837765199746654370) (lf 6912811079) (lf 132506789404873)) (node (node (lf 31338296188951) (lf 3539315) (lf 31338296188951) (lf 31338296188951)) (lf 3557187603) (lf 14027432139) (lf 69826572574823)) (node (node (lf 1302559) (lf 14630838362) (lf 1302559) (lf 1302559)) (lf 16711622839) (lf 188022797156374) (lf 208915598770236)) (node (node (lf 56627600613411) (lf 109963242962996) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672815) (lf 8523603999) (lf 3293455)))) (node (node (node (node (lf 172037) (lf 3277089) (lf 172037) (lf 172037)) (node (lf 6715398561535624495238) (lf 123157785346106) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1564861) (lf 15101305049)) (node (node (lf 10109040946669330530323) (lf 3359063) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 15906218149) (lf 114912455614601) (lf 13355938164705535475786)) (node (node (lf 32437539397651) (lf 1106053) (lf 32437539397651) (lf 32437539397651)) (lf 33538930286629) (lf 7449731143) (lf 131407411994831)) (node (node (lf 1318945) (lf 12482723857) (lf 1318945) (lf 1318945)) (lf 11584825526706189451290) (lf 999920078253867162) (lf 140203706269886))) (node (node (node (lf 1122313) (lf 3178801) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 126458467762266) (lf 128104447402149) (lf 128104447402149)) (lf 11880144576919061954627) (lf 15772442787)) (node (node (lf 3556974613) (lf 3375461) (lf 3556974613) (lf 3556974613)) (lf 12819243183) (lf 1663051) (lf 68727060930667)) (node (node (lf 120409073868947) (lf 13422862408) (lf 120409073868947) (lf 120409073868947)) (lf 9002857885867424645268) (lf 62128917192783) (lf 1657386792527724592)) (node (node (lf 3422904355) (lf 17046839422) (lf 3422904355) (lf 3422904355)) (lf 33539064504349) (lf 68725987057693) (lf 2040033))) (node (node (node (lf 1417373) (lf 3440955) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 139653412798566) (lf 58827831861283) (lf 58827831861283)) (lf 598085) (lf 128108608643239)) (node (node (lf 3691241495) (lf 3309935) (lf 3691241495) (lf 3691241495)) (lf 97318524526761) (lf 981897982156300482) (lf 132507057873069)) (node (node (lf 6241624093) (lf 17046741118) (lf 6241624093) (lf 6241624093)) (lf 855784546461073558) (lf 119860928987282) (lf 16712114357)) (node (node (lf 3557138469) (lf 102265856147496) (lf 3557138469) (lf 3557138469)) (lf 139100906021021) (lf 53332690034767) (lf 3178761))) (node (node (node (lf 1187857) (lf 3424585) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 113812943986883) (lf 128108608430249)) (node (node (lf 10330428900450345582600) (lf 3219847) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3959840803) (lf 14027432133) (lf 69826572574767)) (node (node (lf 2080595991) (lf 15436144742) (lf 2080595991) (lf 2080595991)) (lf 12416622745) (lf 136903761928345) (lf 16980549869)) (node (node (lf 56628003266595) (lf 128654940913716) (lf 56628003266595) (lf 56628003266595)) (lf 12819325111) (lf 140202699612367) (lf 3522835))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ba53ac1e50675 0x110c3584a77842a 0x1f544834a79888a 0x1ba53ec77514f7) (w 0x23fc3f84a7f8fe2 0x2a06002806f0f92 0x113a541c2010406 0x117c5174a8589ae)) (q (w 0x2a261f8878e950f 0xeca53bc75714ed 0x192545c305079e 0x2142546c6e30dc2) (w 0x23f43f148519222 0x14547c0590f8a 0x2a4e05c80c11523 0x2a5631e84dd0d6d))) (q (q (w 0x195a3e2c7c50009 0x1f2c3f24a978dde 0x1fc454dc0591533 0x2a7e16481ce953b) (w 0x1ae415084fd00c9 0x172c0324aa18d66 0x140ef8a8e9547 0x2a963ee8894951f)) (q (w 0x1f2c05c87c90009 0x2aa631b875a954f 0xd32555caa5113d 0x1f5c4624aad81b2) (w 0x167a558c649155f 0x2cc2b24ab3827e 0x2ade47588d0956b 0x2a0e06f80dd1505)))) (q (q (q (w 0x292a55cc4fd0b45 0x9bc1dc4abb8dde 0x2afe166807c957b 0x1a7a46ac91111a9) (w 0x1d6a560c6270d8a 0x1c3c35c4ac38ebe 0x83c33e866e958b 0x189c35e86a0958f)) (q (w 0x2b2e13a86b89593 0x2b36394853300f9 0x98255fc533157d 0x18a40024acf854e) (w 0x192a3e5c7cb0f92 0x117c3264ad18c4a 0x2b5648888ca95a7 0x2b5e17983c10649))) (q (q (w 0x2b66181837106b5 0x1fcc43bc8f910ed 0x2b7647d891495b7 0x2b863ca8adf9146) (w 0x11ec2b685210ca9 0x220e3ec888295c7 0x7c1944ae58922 0x1f7442d4ae78042)) (q (w 0x20ae47c882a95d3 0x6c187830d0031 0x18943264aeb9236 0x2bbe488890e95db) (w 0x1dc2578caaf1095 0x225a579c75f070a 0x2bde43e8af5920a 0x227457cc8bd1099))))) (q (q (q (q (w 0x226a57dc5670652 0x159c57ec8c511d6 0x2c063ec889c95ff 0x2c0e181836d06b5) (w 0x2c1648288470651 0x213a1f3c3e700c9 0x13742d2484f8fb6 0xc0c1b58358960f)) (q (w 0x195c3e988cc9613 0x10145454b0b9182 0x2c3e4168236961b 0x2c46011801f0acd) (w 0x15aa589c9051205 0x1d744ac8b158b72 0x24b258bc023003e 0x24444764b19846e))) (q (q (w 0x20ca58dc74d108a 0xdc41ac48338fae 0x238c39c4b1d8606 0xd6258fc90f0fba) (w 0xf6c1d94b218616 0x17e426d85a09647 0x1f744878790964b 0x2ca637e878c964f)) (q (w 0x2cae2b6851f0f19 0x168a596c3d50765 0x1afc4a0894d09ba 0x1de44a885a70b56) (w 0x1f5448387bd0eee 0x1a0c4a84b2f9092 0x2cce3678ad09663 0x2c6401082151292)))) (q (q (q (w 0x7456b893115b2 0x24e43de89510042 0xc2c5964b3587fe 0x204647f8810965b) (w 0x1e3a59bc3050765 0x2bca59cc7910a42 0x7f44a44b3b8d0e 0x25240fe892c967b)) (q (w 0x203a59fc6750d06 0x22f4406480f91fa 0x230648288c0901b 0x2cfc249854712a1) (w 0x211a59fc023003a 0x1a1c58c4b41920a 0xf3258cc021003a 0x14543c6486390c6))) (q (q (w 0x2d0e552890e8a2b 0x22743bc87d91215 0x2d163ea88b68fb3 0x15ac2a388990c32) (w 0x2d26164807c968f 0x1e345a5caef1165 0x2d3e10a8b02969b 0x1e425a8c8c1105d)) (q (w 0x8543364b538bce 0x2c861ff8b2096ab 0x2d5e31286f70cad 0x1f7445f86cf0ca1) (w 0x25442f38791121e 0x1ecc3de894512b2 0x2d6601180210f7e 0xcdc19d83e30199)))))) (q (q (q (q (q (w 0x2d76312865896b7 0x1a1c4a4893d08ee 0x19525afc1f5042a 0x2d8e37b8b618c4a) (w 0x2c425b2ca7b1131 0x234a3ecc5b90fb2 0x234e5af847715ca 0x2b965ac87a912b9)) (q (w 0xcaa5acca7b1091 0x25144ac83c1165e 0x8400f87bf0f66 0x24e4177875915d6) (w 0x24c41bb8b2106b2 0x34c57283ef163a 0x2b9606c89350236 0x2bb2575c40b1611))) (q (q (w 0x2552597c0230042 0x2bfc5694ae595ca 0x1f7445f864c96bf 0x2d643bc4b67921e) (w 0x2dae57788be96d3 0x1e32418c8fb1061 0x1f6c41a4b6d8e12 0x20d609f83b88fb7)) (q (w 0x124a5a8cb51165d 0x1dd25b7c93d0a8e 0x151c5984b718d9e 0x2cfc11b8493125a) (w 0x20bc0118021003a 0x241445a423790fa 0x16e45a34897912e 0x1ecc3de895912a2)))) (q (q (q (w 0x2522598c023003e 0x2c3c4964b3f965e 0xcdc487823f0fba 0xfbc20f81f50f22) (w 0x745848ad90606 0x1ea44ae83770042 0x2dce3ab86b2968f 0x1bc435d8359129a)) (q (w 0x1ddc1f782570dda 0x241c1ce839f0f1a 0x1f743ea885b121e 0xf0456b88451092) (w 0x1dc242dc02105e6 0x216c498875f168e 0x254459085e71272 0x1ef41bb895912ba))) (q (q (w 0x2dd649a87b30f52 0x20b442288bf1669 0x7d45a9890f0fba 0x24c45848ad907de) (w 0x254449c85e710b6 0x1ef4590895912ba 0x2dd43b787b30f52 0x1efc4a2476f926a)) (q (w 0x162a3b7c76f105b 0x2b943b7485b8bba 0x25223b7c0d901a6 0x2cec33e893d11a6) (w 0x1e32469c023003a 0x2b9637b8b2f16d6 0x1f7445985b90c25 0x25742f38b53121e))))) (q (q (q (q (w 0x1ecc3d4894512b2 0x2cd658e83ef0f7e 0x256449c83c10fb1 0x1efc3d98b21128a) (w 0x1f661b08b351262 0x2d4a59ac3c10739 0x3dc3ec4b7587de 0x36449a80d30ede)) (q (w 0x1bc3e887f881ef 0xdf417584328edf 0xc141e783368fa3 0x8c00f8b148fb3) (w 0x145628985148ff3 0x195258ac6cf0eed 0x2de63168b7788ee 0x21ae3fa88dd10d5))) (q (q (w 0x25525bdc06f07f6 0x2d444a440f781ee 0x2df60cf811696a3 0x23143c787d7122d) (w 0x25245978b7f8dee 0x2d4458c4b818cfa 0x2b5445f4b198cf6 0x1bdc5858b2e96a3)) (q (w 0x2e044a483490c4a 0x230411b4b0b8cfa 0x2cec4a4893d165e 0x2cf458c4b818cfa) (w 0x2d143084b198cf6 0x16e459ec5471132 0x2d162bf893d1622 0x13408b819f1661)))) (q (q (q (w 0x24b458c8b31927a 0x1dc45a389351702 0x25744a885e7168a 0x1ea43de894512b2) (w 0x246c00d87bf0f66 0xe1c3af80d31246 0x227a58cc0f71252 0x2aac2b64b479222)) (q (w 0x2e0e47d88a29703 0x2d4c5c2cadf0ad9 0xe344944b878bce 0x2c1411b4b8981ee) (w 0x8de010801f05e2 0x2d4a582c905105d 0x25225c5c7dd121e 0x29f2572c67b15ca))) (q (q (w 0x22643678b8d8b72 0x211c56b4b17962e 0x2c8443e89390fa6 0x8dc2a389350926) (w 0x2c5c3b88ae5127a 0x179c0118021003a 0x25744a885e7168a 0x1ecc3d487bd12b2)) (q (w 0x24c407b892901a6 0x25544168b891632 0x25442f38b44846f 0x1ea43de895912ba) (w 0x1dc42be89450f66 0x20b63af80f71252 0x252258cc67b167d 0x2cc433d8b1916fe))))))) (q (q (q (q (q (q (w 0x246c00d83431616 0x3dc49480d31246 0x1efc4a2876b06c2 0x1ef44a887a912ba) (w 0x109402681169663 0x2c7456c8ae511a6 0x25744a889350bce 0x1ea43de8b31128a)) (q (w 0x6c416876b0f7e 0x24a406989231236 0x8dc1b0895501ee 0x2bbc480476b9262) (w 0x1dc2469c775105b 0x25442f38b45162e 0x1ef44a2895912ba 0x24a43df87b30f52))) (q (q (w 0x24b207bc36101ee 0x2dba491c3631616 0x1f5c43e88c51632 0xcac423884b0fa6) (w 0x2c8449c82f30782 0x25744a88923126a 0x1ea43de894512b2 0x7407b87bf0f66)) (q (w 0x34c0118021003e 0x8dc4aa876b06c2 0x1f7444f856c81ef 0x1f744878794846f) (w 0x248e31b866a8ed7 0x226c3eb88c50c99 0x23160fa866c8faf 0x45a494c3f116a5)))) (q (q (q (w 0x23ac440492d835e 0x211e58288469103 0xce2572c4830cd5 0xe244964b0587ca) (w 0x1f74476874c925b 0x2a8a58bc9011617 0x14142344aa38b9a 0x2cc61b983569633)) (q (w 0xf9a59fc2190cd9 0x85412943e787d2 0x2a225b7c373168b 0x1de448087dd121e) (w 0x296c3878a6296ff 0xcea5c4c6250c4e 0x11a21a9c1c306a6 0x22125c7c44309f2))) (q (q (w 0x1304548488591fa 0x162409081270986 0x96e12d825f0b16 0x1c343fb88b111bd) (w 0x2bf42b144c180de 0x117c5c8c64915fb 0x2e5653e88c29727 0x2e6622f8b978c92)) (q (w 0x15925cdc0bf064d 0x2e7e4858b9d9602 0x15b25d0c6c50ee9 0x1f1c3e24ba388ee) (w 0x1f1e57f86488f8b 0x15925d2c45f0c91 0x23bc3a64ba7817e 0x1f8e3f180589753))))) (q (q (q (q (w 0x159a5d5c6bd1749 0x2ec1934bad817e 0x2ebe06c834e8177 0x1f2254eca9d00dd) (w 0x1af432447c991fe 0x1d325d9c6271763 0x1b143bb4bb585f2 0x1b1c2308648976f)) (q (w 0x169c3c346c78c4e 0x16e43ba4bb98d76 0x115423784909777 0x11be22e864888ab) (w 0x1cfa248c7010cad 0x151c39b4bbd8a8e 0x29ee53d88c2977f 0x1e325e0c2290e71))) (q (q (w 0x2f163788bc38bce 0x23b25e3c7bd1365 0x23b63a68567154a 0x1dea552ca7b176d) (w 0x16e42b2877b96ca 0x1f54461864a9793 0x1c0432a4bcb920e 0x2f3e45f864a979b)) (q (w 0x2bfa5e8c90f0fba 0x16925e9cba508be 0x189c3254bd589c2 0x1bc45e8878c97af) (w 0x2f6e10d867297b3 0x230a5eec9071775 0x22642b24b8d971a 0x2e7c3ba4bdf8faa)))) (q (q (q (w 0x189c35e8bd8973f 0x2f8e2ae814097c3 0x21125f2c6f10f19 0x71c3ad4be7968e) (w 0x2fae2ee861097d3 0x117c2b14bed8a8e 0x2f9e5f3832697df 0x3643ee889f0ae1)) (q (w 0x3642b84bf1912a 0x2fd60ee832897e7 0x227c3ee88b30c25 0x2e065c08564913f) (w 0x2e761948b9d1099 0x12da5fbc3bb0ef1 0x158a5fcc44b088a 0x117c5fdc56d1556))) (q (q (w 0x24144774bfd88ee 0x5432048ef9142 0x22f442b4bff8026 0x80432b4857914e) (w 0x18dc35842018c4a 0x246458085629803 0xc945788ad29807 0x23ec4674c0583ba)) (q (w 0x2152604c915180f 0x151c308485591f6 0x30360fe86569817 0x1ba607c0bf0651) (w 0x24543c64adb95b6 0x1f5646787d51823 0x12d2467c6f70f19 0x7745684c1388a2)))))) (q (q (q (q (q (w 0x305e5ff875a982b 0x2b2a60cc30b0761 0x18b432a4acb8c7e 0x2c4c45a4c1b8dde) (w 0x307e3098779183b 0x1dd4610c82d0f19 0x309641687789847 0x238a613c7310d61)) (q (w 0x243e4878c299222 0x240c3ba4c2b8e6e 0x24043ba47d38fa6 0x22ca3eec8cb0fba) (w 0x1d5c1d94c2d968e 0x34c2b84c2f8d62 0x30ce1e087789863 0x2f525b4cb690649))) (q (q (w 0x1dd261ac015027e 0x7443264c378d7e 0x22ee45e88ba9873 0x69261dc3030eb5) (w 0x1bc3fa88dd103e 0x23ac4688654987b 0x30fe2b688a511a3 0x1fcc0374c4188ee)) (q (w 0xd34541834a8fe7 0x4c00b855e9887 0x215e42b834c8abf 0x2f5a622cb850f19) (w 0x11dc5b04c478d7a 0x227457c83269893 0x11dc2a3848e95f3 0x313647588e89897)))) (q (q (q (w 0x2f92627c46d0ad9 0xd5a628c6f11856 0x1bb43c74c5387de 0x315e37686b098ab) (w 0x26da62cc20f0cd9 0x1c3c4d74c5b8f7e 0x23435d86c50e92 0x2b7447849af811e)) (q (w 0x1bdc56ec74d0f1a 0xc543ad4c5d8c4a 0x317e55b88a4862b 0x10ca630c0a90765) (w 0x1b3c5d24c638712 0x2b40a04ba58c4a 0x319e35783b898cb 0x2162634c6cf0e6d))) (q (q (w 0x55c309485990de 0x21fe47d887e82af 0x1f7636787dd16c5 0x245a357c6af0b49) (w 0x23ec40548d191a2 0x22f448c878c9017 0x23ec4614c6b914e 0x2f2e5e587749187)) (q (w 0x2392636c30b0eb5 0x2262637c7370fa6 0x31c62b18a7d94fa 0x2262639c6cf08be) (w 0xc2c1af489991f6 0x31de07a856498eb 0x158a63cc1d115a1 0x31ee22f848f15ee))))) (q (q (q (q (w 0x15b263ec54708ee 0x104c1af4c7f98be 0x320e3eb85629903 0x2022642c2f30649) (w 0x1bc07087f511ba 0x1d34477856c990f 0x19545a886489913 0x322e22184e096a3)) (q (w 0x1fba558cab111e5 0x23bc5f947ef91fa 0x189c52b48ef976a 0x262c03e4bb58c4a) (w 0x2ac6558874c991b 0xbc45044c8f88be 0x22f447a4c9185e6 0x158c44ec89d0e9a))) (q (q (w 0x2d2264ac45f1927 0x24145d44b498076 0x325e3128b929753 0x326620480e706b1) (w 0x151c37786bf0e6d 0x109c20f83569937 0x185c288856c993b 0x17440324c9f8bca)) (q (w 0x30ac54445cf8b9e 0xfe42fb87908ba3 0x16fc0ab87789943 0x1ba20abc907116e) (w 0xd7a651c06100be 0xfc41ce4ca58436 0x8541ab4ca785f2 0x21ce47e88729953)))) (q (q (q (w 0x1b9a057c0af182d 0x2a82372c6e500c6 0x1b9e1dc83b102ce 0x1ddc550cb1311c9) (w 0x195a655c739182f 0x30a44654cad8c4a 0x6240b181b09197 0x31861898c609853)) (q (w 0x1e32657c2750761 0x21ac1fe4cb18e02 0xff637c86fb00de 0x2fca37cc71d0f3d) (w 0x16ac3ba486b95be 0x11c2bf81169967 0x32de3af87d8996b 0x32e6376846d0cd5))) (q (q (w 0x72e0e581c90761 0x7c265dc0470221 0x5940674cbd838a 0x228c2b84cbf8146) (w 0x9cc1d848a391f6 0x2dce5b983b09983 0xb6402c8a991081 0x1f263e480049533)) (q (w 0x330e5f2882d186d 0x3ea60bcc170e6d 0x23a463440fb8692 0x22e2662c91711d6) (w 0x2f0a474c8e911d6 0x1dda663c5471856 0x240c58a4cc98d7e 0x17bc2b64903920a)))))))) (q (q (q (q (q (q (q (w 0x16445887ea9997 0x2ef63678bbc8fd7 0xfe4666c5ed0f21 0xf1c2de8058999f) (w 0x33463bb87750792 0x334e2df83c90ef1 0x1ba66ac29904f1 0x9b41d847ef8fde)) (q (w 0x1b7436f806499af 0x33660ca83b28dbf 0x334436686cb00b1 0x1bc3f888ff0fca) (w 0x235a365ccd30e0a 0x23ec42446cd920a 0x1fc635585a28fcb 0x462424c8850989))) (q (q (w 0x23ac46d48d7808e 0x23ae1b28aac91b7 0x136c31b871f0d61 0x336e3a8859c99a3) (w 0x12d266ec5ef0f21 0x136c2ce4cdf8a9a 0x338e023811699c3 0x2e3a672c30b1951)) (q (w 0x13e46454b8f8056 0x32fe0138cbe9917 0x7aa614c08b1851 0xa40f741eb8052) (w 0x7b601481ec83df 0x11aa0f8c02903e1 0xac232446b8056 0x11a6015846888cb)))) (q (q (q (w 0x892110c03b0441 0xa40f942258076 0x34601380d083e7 0x87a078c03901e1) (w 0xec111421f8076 0x3b601c80ec8447 0x3aa077c03901dd 0xf455f40eb8072)) (q (w 0x22e04581b0957f 0x12a0d8c281159d 0xdc024404b806e 0x23604682ec8093) (w 0x332067c027019d 0x23c2ab40cd804e 0xbb604785548503 0x119a026c0370099))) (q (q (w 0xf424344678056 0x122601e8488890f 0x2c62047c08f0ab1 0xe0465b45558056) (w 0x156614a8cbc8aaf 0x152a061c01f0185 0x74021454b810e 0x11600e80448087)) (q (w 0x1522563c63b158d 0xd423e4549810e 0x826019820888fb 0x81a102c0330409) (w 0xc407042078066 0x78601081e081c3 0x69a16cc08505b1 0x20c0d241a78106))))) (q (q (q (q (w 0xb7604282dc834b 0xb6a562c6371589 0xf456642db810a 0x2b3e1828b22959b) (w 0x32d258cc3751931 0xc346524b23871e 0x2de63778b789933 0x30d21a9c30d06a5)) (q (w 0x2b40574c358aba 0x2a0e0188a82815f 0x2f2a5a8c62516a1 0x1bdc1fe4bcb8d9e) (w 0x32963138c8e87fb 0x123e6c7cd0009 0x1fa402c40058f9e 0x1f9e3f380588f9f))) (q (q (w 0x1ba02cc7ed00b1 0x1fdc03747e98fea 0x1fb63fd809e80df 0x27a3fac7ff013d) (w 0x205c0b0409f8ffa 0x10fe438843e82c3 0x1d323fbc8f30e99 0x23d43a647fb91e2)) (q (w 0x1d3647b874c8ffb 0x22ba3ffc8bd114d 0x22f40b04817917a 0x2186437886082c3) (w 0x22a23fac86f0fe9 0x24443f6486f9222 0x2176482885c8fdb 0x27a438c9051155)))) (q (q (q (w 0x241421f409f920a 0x1fee47d87fa887f 0x20da413c8fd104d 0x23f4434483791fa) (w 0x208e47f882290d3 0x221a41cc8ff1071 0x23e4403488791fe 0x209647c8824900f)) (q (w 0x1f3a3e6c8f90f99 0x23743f447cf91ba 0x222e458888a8fd3 0x12037c8b100dd) (w 0x21b402c400590da 0xe601c801880b3 0x6203ac0750031 0xb400c486d9236))) (q (q (w 0xde01b8018805b 0x6201dc03b0031 0x1c400c403d807a 0x1ce039801880e3) (w 0x62453c9650031 0x25cc00c48a992ee 0x22be4b480189157 0x62458c97f0031)) (q (w 0x25b400c48bd92ce 0x23c64ba801891bb 0x62479c9830031 0x262c00c48f59326) (w 0x23e64bd801891ef 0x6247dc98f0031 0x261c00c48fd92de 0x36006807c8033)))))) (q (q (q (q (q (w 0x1f2007c00f00f9 0x247c03e40118022 0x10e017804280fb 0x10a022c02f0089) (w 0x20402240438102 0x12e012804a808b 0x132024c0250091 0xa42ac404d804a)) (q (w 0x21b600d886c8ab3 0xda016c91d0059 0x24944534037804a 0x1f6493807c914f) (w 0x22a247fc3ff1659 0x24ec45548a99286 0x22be49788ae9157 0x22f2458c94b1161))) (q (q (w 0x24cc46e48bd9256 0x23c649f88f091bb 0x23d2479c94f11e5 0x255c47b48f592be) (w 0x23e64a388f891ef 0x23f247dc95b11f5 0x254c00c48fd926e 0x1854474873e8033)) (q (w 0x24160ed8ad091d3 0x1ae20f5c29503d5 0x113a488c6b10532 0x19ec3b8491b89ba) (w 0xce414e81ec923f 0x77456b49278676 0x7ae0e281ea9287 0x285c47b81c906ad)))) (q (q (q (w 0x1ac448886ea929f 0x259e3128ba892cb 0x25a601e803b0ce5 0x1dda4b6c0610281) (w 0x1b3c4a1896f96b2 0x16ac47c49738782 0x25cc50149759152 0x1924bbc9ed144e)) (q (w 0x1324bdc957136e 0xc1c0f640898112 0x29324bfc339067e 0x18e433549839576) (w 0x262e0cc80f0930f 0x1ac24c7c19901d5 0x18224c9c7410e8a 0x180a55dc07500e2))) (q (q (w 0x1d6a301c60700f2 0xcea303c63f060e 0x1822596c029004e 0x14d43988b5980ee) (w 0x32de1f88790996b 0x32f636786c514c1 0x23cc673c6270c91 0x33ae362864899d3)) (q (w 0x339c5334ced976a 0x33c60ca814099df 0x284a679c6ef0d3d 0x33d665b8a1517ca) (w 0x33bc67bc6c514cd 0x29342d58a4099df 0x1246316849099f3 0x33ee4e38cb71389))))) (q (q (q (q (w 0x113a077c19901dd 0x19aa67ec5310a5a 0x244413b4cff8cee 0x1ec2968d018d72) (w 0x341636f86b09a07 0x341e13a86df0d65 0x285c5138cb714e1 0x342e10c86729a13)) (q (w 0x343616382cb039d 0x343e52a85ab1491 0x15d2688c6c51425 0x14fc54e4d1381b2) (w 0x68c0d08d158a8a 0x29a44ea86130c22 0x25545288989136a 0x346613a86e69a2f))) (q (q (w 0x346e29385310975 0x347652885ab1489 0xd2a68fc2670d69 0x17745244d2185f2) (w 0x17bc51e4d2394aa 0x131a691cd230bce 0x22644564d25910e 0x34a640c81a49a4f)) (q (w 0x2e72695c5a90ac9 0x17744fc4b9d817e 0x34be3e688889a5b 0x16dc698c4610ac5) (w 0xef43e287e31a67 0x18a431580c10172 0x2d045d48329190a 0x69269ac2f315ea)))) (q (q (q (w 0x151c60586170b76 0x11f400288789a6f 0x34ee01a85171a73 0x69469ec7cf103d) (w 0x117c05c8d389a7f 0x189401a85630aca 0x244a69cc62b0c52 0x350e65b8d419752)) (q (w 0x34ea6a2c3f3190d 0x1a826a3c6250c56 0x352643788d504b6 0x22a26a5c2f31751) (w 0x268c008800d001e 0x21c04186169347 0x147c56d847c9a9b 0x2b6e01a83f30f1a))) (q (q (w 0xd626a7c1271521 0xbe46a04d5181a6 0xfd41f98a9c9aa7 0x355e16a873c9aab) (w 0x121a6accbf31429 0x244c3c64d5b8a66 0x18b43808adc9abb 0x31063168c4095bb)) (q (w 0x302a6afc0bf1a55 0x2d346054d61985a 0x225c2b14b4d8dee 0x359644287e29ac7) (w 0x359e53085471465 0xc926b4c1fd0921 0x18426b5c3bd03b2 0xfd43c845418a82))))))) (q (q (q (q (q (q (w 0x1af42a38c509adb 0x35be2d48bee98a3 0x15026b8cc0b13a5 0x143c2634d738b6e) (w 0x22340d2861509ca 0x18ac3e480051036 0x49c092843d0c4e 0x35d62c585890242)) (q (w 0x158a6bbc3691739 0xbcc6b54d799132 0x16ec2db8a9a9ad7 0x34d60ee8d349af7) (w 0x19aa6bec6f11511 0x14b46454d7f8e1e 0x360e0ee86509b03 0x361636885450e6d))) (q (q (w 0x4aa6c3c0410925 0x20e4131839f012a 0x3401d4d899022 0x3041934d8b8022) (w 0x15926c6c2f3077e 0x36462dd8d8f8182 0x34526c9c6330ff5 0x365639c873705aa)) (q (w 0x365e6a68d3f0c25 0x1aca6ccc45f0ca1 0x230c6cc4d9b8c6e 0x367e28a86109b3b) (w 0x244a22bc4570ac5 0x26244aa8d359a6a 0xadc1194da1936a 0x46c2cf4da3855a)))) (q (q (q (w 0x369e3138a629b4b 0x82438682d70465 0x2c2c313862b0c4a 0x11f422f85668413) (w 0x21e440380e10172 0x2f3a403c76f0fe6 0x2be42b24bcf9616 0x34d669a8b5295f3)) (q (w 0x9da6a2c3f51a89 0x179c4674da98392 0x36ae6bd8ba6919f 0x36b652786f11499) (w 0x15c26d7cb0b117d 0x36ce0698db18bce 0x15c23e5c62b0f95 0x115c3e44db581ea))) (q (q (w 0x189456944578fc6 0x36e62f389fa9b6f 0x36ee4ff86f11401 0x115e3f7845714fd) (w 0x115c6cfc5eb1b3d 0x74c05c8989136a 0x36346b58ae7064e 0xfd417983c1190a)) (q (w 0x241c3f2889907e6 0x242c45d890115de 0x250a573c5b91866 0x16e461989070fca) (w 0x35340188d44990b 0xcac05c85e70ae2 0x1f941f882f303ba 0x22ec6cf89071706))))) (q (q (q (q (w 0xf044808aef1216 0x32141b485b91866 0x1b6c36c8a90990b 0x17d45c28b6c9b7b) (w 0x2cae2fa8b2a9b7f 0x15926e0cab70fed 0x363c0954dc38172 0x26d453f88111b86)) (q (w 0x30cc48388991312 0xcaa6e2c5870b72 0x2e2c4804dc78182 0xcaa5c5c5b91866) (w 0x7640958dc98172 0x70434e826300a6 0x1fec574839d0736 0xbcc48389010fca))) (q (q (w 0x327e0d28c9e9b97 0x37360c3817b0c25 0x15c26e7c0990ae1 0x1a641314dd18126) (w 0x16f469f86168d33 0x374e2f58d9f0a2a 0x29fc0d2853b0c2d 0x764195453b9036)) (q (w 0x375e3808a5a9bab 0x29fa6ecc1dd0655 0x1dda6e9ca9b1ba6 0x16f42a04ddb94f6) (w 0x242c45d86128a83 0x377e00788f69bbb 0x8e26f0c00f115d 0x7646b5828b108e)))) (q (q (q (w 0x5fc04c812a8473 0x1644b080048133 0x1e42002c4c7111a 0x16ac2f08c33105a) (w 0x1fbc0aa8d288517 0x35346cf8613108f 0x36d66da86129a53 0x131c0d284e50c29)) (q (w 0x1dbc3f4888d103e 0x146c34d843d0242 0x22ec2c4858b0f1a 0x242c3fd886f15de) (w 0x178461989071202 0x291468e8989136a 0x378e1f983f505e6 0x34008800f11b9))) (q (q (w 0x13dc1764de59332 0x379e36d877685db 0x13bc54e4de98786 0x1dd43088d9f0786) (w 0x1e441f983f50ef2 0x37b636d89049bd7 0x37be1fa83f314fd 0x274a6abc6ff1aad)) (q (w 0x1aca6f8c9d70f6e 0x534546839f04ae 0x184c0d2814b077e 0x536179885f116e) (w 0x2e0c6e18d450ae1 0x206431b814d1132 0x1bdc53187ef14b6 0x1edc5348be50dfa)))))) (q (q (q (q (q (w 0x29bc4ab89b71312 0x1e441f983f50682 0x179c4da878d0dda 0x3fc40588b6829b) (w 0x21c04180810c32 0xbcc1df80ba8103 0x22dc44c8daa8177 0x2fc04080f31a2e)) (q (w 0x35da07fc95506d2 0x1bf46f780ff03b2 0x29bc4c487b714d2 0x1e3417980bf0102) (w 0x27b41b4879107e6 0x3422040c14d0bce 0x2061c880810bce 0x2b6a07fcd7b14fd))) (q (q (w 0x15b430b843b0a8e 0x21345a38b0b1176 0x1bdc3c883f5108a 0x1f2c5d4414d8f1a) (w 0x2e46a285711142 0x7640d2814d0656 0x1fa46bd881f077a 0x1edc53486fd14fe)) (q (w 0x29bc4aa8989136a 0xfd465b82f30b76 0x5363c6879107e6 0x212c42288330411) (w 0x20ac46f81d91ad6 0x29fc3f9806f1af6 0x26d43db8a690dfa 0xbcc53789551312)))) (q (q (q (w 0xfcc1fa878d196e 0x27b40a683690f22 0x2912040c0810bce 0x10ec403414d8b52) (w 0x2060408a508413 0x168a403c21d0ce5 0x4842c54833832a 0xc3431f875a9097)) (q (w 0x150c360873691bf 0x2ab61f88aac8d83 0x151c60581590c2d 0x6942a28d3c82b3) (w 0x3426309861102f2 0x24545c1806d193d 0x212a64fc9191176 0xc3c3ad484b8b5a))) (q (q (w 0x327c23e4d178aba 0x27b243ac81b10ea 0x185a64fc0811b42 0x151c044858116fa) (w 0x35ec6844b7d8916 0xcac12c8aa69a7b 0x34f41de81d9073e 0x2df443a88110132)) (q (w 0x15c45d4843b01a6 0x2e0c3f282f30ada 0x22ec489885d122a 0x26244aa89ed1232) (w 0x22646c889d5136a 0x7663298587122a 0x29142d48d751751 0x244c43882f303b2))))) (q (q (q (q (w 0x26244aa89191176 0x296c4b3891283b3 0x179c53481d905e6 0x327c1b083690f6e) (w 0x294404089ed14de 0x27b45738b8a8103 0x2c646c541d994a2 0x179c694856484b3)) (q (w 0x262452883f507e6 0x17b41598dc490eb 0x1e3c1ce839b1672 0xf0417988750f22) (w 0x2bbc57489071132 0x30cc48588bb1202 0xa2a43aca510b72 0xda443a8a451bc6))) (q (q (w 0x2044f68a5103b2 0xddc3d98a188103 0xa2e419859c83b3 0x20ce220849708c9) (w 0xef617983bd1ba9 0xa0243accf10b45 0x18943fd4ae78a4a 0x2ec6b58a9a96fb)) (q (w 0x8e439f40bb86d2 0x239c6058d7b05ae 0x361a11cc547116e 0x1f9443f80bb08b6) (w 0x1e3437e8def0472 0x2ee2a3804106d2 0x2fc1b482f317e9 0x2fd621d847c8473)))) (q (q (q (w 0xd6248fc57f123d 0x327e6c5830f01d2 0x120c10d821d11f6 0x19ec335866d0902) (w 0x15b269ec9bb12b6 0x2e0c3fd85710412 0x2ec69b88b71132 0x18dc40f8d3d1472)) (q (w 0x1bdc53287e914ba 0x28640ec86ed0dfa 0x2f941f783f507e6 0xbcc3c88cb70f1a) (w 0x29ac4ac89b9131a 0x8e205dc5e70f7a 0x19aa0ecc9150fca 0x15c2104c67b189e))) (q (q (w 0x16ec61e823982f2 0x28e42a38c0b0c2e 0x299452e86370412 0x1bf437f86f10dee) (w 0x34de4dc898d0dda 0x1d4c69ecc3106b1 0x2df452e4d75923e 0xfbc1f88a191aea)) (q (w 0x86c12c4b7d9706 0x11b41b1866f1432 0x26e44c6856d1a6a 0x1c7c4dd895912b6) (w 0x7745f08a650e42 0x19ec3a787530412 0x297212cc38d123e 0xbcc5be825912ce))))))))) (q (q (q (q (q (q (q (q (w 0x14ea12cc38d1706 0xb5416b8a9b0472 0x35cc39e86170b76 0x96451c85471816) (w 0x26340ec89d71a6e 0x24545c189591372 0x22ec48b8c4d1226 0x29ac05d85e71232)) (q (w 0x2ee04087b30f7a 0x20405d87b313dd 0x7661e08b148177 0x345211ccb4710f5) (w 0x30743084259810e 0x35142bb453b9866 0x1e441fa8cb715b6 0xb5c36b873892b7))) (q (q (w 0x2b6e117873c92cf 0x404a83bd04c5 0x11d44688b6c8003 0x16e461943bd8e12) (w 0x23461b48b9a88eb 0x1fa441e88151b95 0x2ba41cd82b300de 0x2e2a159c2f31202)) (q (w 0x244a5bec0bb190a 0x18dc10449039206 0x1bdc4f489e113ce 0x1e345f28c0b0dda) (w 0x22ec3de89eb0bce 0x24044858b8315de 0x2df42dc8c33120e 0x362205dc0810176)))) (q (q (q (w 0xfd46f78d550d82 0x1b5c6aa46c187e6 0x1ddc37e85c10b86 0x2bbc486878d1866) (w 0x27861e08845109e 0x279e0ee8dc90f95 0x25144bc8b7d8ff6 0x2bbc3c686fd1bde)) (q (w 0x27840ec89071202 0x26944a2897905e6 0x1ecc52983c113ca 0x35525cdc0bb0102) (w 0x17042e186d70bea 0x25144bc8c330eee 0x35525f0c3c1134a 0x32162e085c312ce))) (q (q (w 0x3456060845b1aa9 0x37bc1e082f316f9 0x1f944bc8945134a 0x2e6c5f089070bea) (w 0x1ecc5278a5313ca 0x1e425bec0810176 0x2e6e1e089039206 0x1b3c00087cb0c95)) (q (w 0x1bc453f883903ba 0xe741cd878f0dfe 0x230c3f28ae915de 0x17dc0ec89071202) (w 0x25e41798b9b0bea 0x61e089a5128a 0x234cc1c10d31 0x294c4f28a4f16fa))))) (q (q (q (q (w 0x1ef405d80810f66 0x18cc3e640018102 0x2ee0008a708103 0x2ea11cc239091d) (w 0x2ee0008a730f66 0x29b2319cddd1865 0x27c453889730f7a 0x1bb4462823496fb)) (q (w 0x1143f3896705ae 0x28ec3f087cd0cf6 0x11844f380c10172 0x188c314862b08be) (w 0x360c325832b14be 0x20c43f28c4d182a 0x1ddc48389091186 0x1ef453681dd0d9e))) (q (q (w 0xf045388b7d06d2 0x26444de89f10176 0x116179800112ba 0x2ee22184f908c9) (w 0x7de31881f70cad 0x15c211ac0451405 0x1ecc11a463181c2 0x1dd2418c045140a)) (q (w 0x36d42b248c5983a 0x279e44c8b831176 0xea5bec9151232 0x8742408483193e) (w 0x19ec336866b0436 0x1bdc4ff89fd0c6e 0x266449986ed0de2 0x16fc3678d949267)))) (q (q (q (w 0x2c4c626896716e2 0x24cc3c68913122e 0xfd41f889f306ee 0x265c4b5893107de) (w 0x266622885629267 0x2b425cdc5b916e1 0x2f065ab86cf1782 0x2e0c44c8c770ae1)) (q (w 0x244c5898b9a97c3 0x24ce4fb89330f22 0xf0c63bc6d70eed 0x55c2a087e2993f) (w 0x16fc6aa4d35916e 0x24c464f8b710b7a 0x34de4b589970dfa 0x355436b82d70e7d))) (q (q (w 0x313445d81590a82 0x24c469b89091216 0x1bf42a3899712d6 0x20c411a8a011266) (w 0x11450389db13f6 0x34dc662878c9a6f 0x8d450089330a8e 0x281c4ed89fb1062)) (q (w 0x16e46054cc5808a 0x246445d89fb1266 0x276c6628a010f22 0x20c40228235140e) (w 0x24ce1e287789063 0x179c41845bf8b7e 0x1ef40228a0713f6 0x1ee45374045846a)))))) (q (q (q (q (q (w 0x1b446c14235808a 0xefc6e3483188c2 0x16444943bf85e6 0x34de378878e998b) (w 0x35ce01a80310ae5 0x1e3a6bac45f1765 0x36861f98d778dfe 0x36d604380850e79)) (q (w 0x2f926e2c0b30acd 0x37265d98dc796d6 0x1e345f286f714ad 0x2bee22f8afa9b97) (w 0x112623c1dd188d 0x8d611a8dd58f7e 0x378e223852b090d 0x36be3138daf188d))) (q (q (w 0x15926f9c8c3188d 0x21844864df58b4e 0x2404437858890c3 0xf041798dd89bef) (w 0x170c2e08d549bb3 0x256a6fccc33193e 0x2e0c3fd85770876 0x1342458df9120e)) (q (w 0x2cc05c81191a8a 0x1e3437b86fd1bb2 0x2642bb404d85e6 0x98c39e839f0a22) (w 0x144617981d3045e 0xcaa318c0b90c61 0x20f431885b10a22 0x1f3c3f588151012)))) (q (q (q (w 0x170c2e086bf0dfa 0x30cc3bb8c9f1bf2 0x2e0c589885d189a 0x13448a8913122e) (w 0xd8c1b083c105e6 0x26d44c489b712aa 0xfd44b9836913aa 0x243458a404d87e6)) (q (w 0x1361e0804d109e 0x7042bb843b0f89 0x49409387fb01c2 0x13448145119706) (w 0x25cc1b489d5035e 0x11411a8a690782 0x18c61c88976809b 0x2e44838d451145))) (q (q (w 0x1e3437e8dd91bf2 0x37e2404c9e107e2 0x2e0c589856d08e6 0x28dc40489151226) (w 0x25cc1b489d50af6 0x20264da898912aa 0xd8c28880990ae1 0x2014407863106d2)) (q (w 0x1b540a98a9b0fc6 0x1ddc64f839b073a 0x2e0c589885d1866 0x20243c889151226) (w 0x29a44aa8989136a 0xf041798045009a 0x1a5c3c7404d846a 0x18c453441538736))))) (q (q (q (q (w 0x188429c8c688a23 0x7041cf46318b4e 0x15a405c8d890256 0x2044179805509d6) (w 0x1a5e6c78d548383 0x15a46c98635154d 0x9fc34b84eb0382 0x18842e485c512f6)) (q (w 0xfd44aa82f30a72 0x37bc522889907e6 0xefa0e0c989136a 0x1b5436b8d5515b6) (w 0x18c458581c10e6e 0x176c1e082f30bea 0x1e2c4da898912aa 0x24246268907035e))) (q (q (w 0x27540ec890115d2 0x1f942f78a6906d2 0x29a428881d9120e 0x2bbc159878e8383) (w 0x17dc2fa81d91202 0x26d44c483c10567 0x7060e085ef14d2 0x26244aa85f51bf1)) (q (w 0x17d436043bf936a 0x36344ea857b146e 0xc9c6b581d311a2 0x1f946268ae915ae) (w 0xefc48389091202 0x26244aa83c105e6 0x15920e9c78b136a 0x259c64285631a2a)))) (q (q (q (w 0x241c4848899189a 0x15ec51b85f51bf2 0x17bc0e9836913aa 0x26d44c489550f16) (w 0x74c2f782b283a7 0x29a44c489b50382 0x8d41e08045009a 0x706367873e809b)) (q (w 0x54e42f891502a5 0x13602287bf0099 0x74e37e84731889 0x98a11ac7bf13d9) (w 0x8d2159c1b70506 0x291a11ac045009a 0x1c3c33643bf8bde 0x11ce0d7811887e7))) (q (q (w 0x144600780110071 0x2a5a318c7571a01 0xde412846978c5a 0x61c53f46c1842a) (w 0x23ca407c51d1013 0x1f6242fc6390c76 0x232c39c48d186fe 0x1b3c15a82ab16ae)) (q (w 0x2a6c40748cb8dee 0xaa40af8a98901f 0x36d439c828d09e2 0x2d5c5e087750eee) (w 0x31345688649165e 0x245c4618c071626 0x189436789151226 0x179c2a449038dee))))))) (q (q (q (q (q (q (w 0x1522486c51d09d6 0x24243ba84ed0c1a 0x223c4868649155e 0x1b3c6da87370fde) (w 0x1e3c46581870c4a 0x1e3428e8477006a 0x203a486c6f71206 0xdc41ab480f806a)) (q (w 0xc644cd899712b7 0x1fec4da82ef068e 0x13c40af828d101e 0x2d5c3ba877703ea) (w 0x2c4c5688649165e 0x239c47288c3180e 0x1e3431286cf121a 0x240c3c788cb07de))) (q (q (w 0x117c2a443478dee 0x16428a860d1126 0x36d439b815f051a 0x2c4c4738ad10eee) (w 0x301c01184f11182 0x19545a887dd119a 0x1bdc481878d068e 0x2ea21a3c6cf0c4a)) (q (w 0x379a3eec62b05ea 0x18dc6bf480f878e 0x240e0fa8c529197 0x2a3a486cb570f1e) (w 0xbd43fd497783ae 0x3447c497b8c56 0xc924cdc9a7001e 0x230c3f2864b0e96)))) (q (q (q (w 0x2a3e46088e493c3 0x2cdc1db82c519a9 0xd2c0c183fc952f 0x2b544288657069e) (w 0x189460a81fd117e 0xa5c1dc43fd85e2 0x2ea44294aa78766 0x2c56220848895b7)) (q (w 0xfae1f583ed00c9 0xfb623c847b1501 0x2cbe2b98c5f0cb1 0x18c25e0c1df17ad) (w 0x2aac5d34bd78e3e 0x2c5c3bc4c5397e6 0x1c33d88b10c4a 0x34a262fc00b0012))) (q (q (w 0x2fcc6508bc30dfe 0x2e0c57788bb0aca 0x241c480890b1132 0x645b885e70b72) (w 0x24743d487bd12be 0x1ecc47d89470b72 0x24dc00380090016 0x33563678018990b)) (q (w 0x340623084591521 0x15fc68ac6870ee1 0xd1c360894a9a53 0x1ef44af8019046a) (w 0x237401280290f52 0x24003800b0606 0x24fa6a2c30b1276 0x1a0c343801918e6))))) (q (q (q (q (w 0x16e40058009000e 0x317e1778c5e9ad7 0x2abc33a8cd51b05 0x158c312889b1296) (w 0x317c49f845f1906 0x35146b588af03ba 0xc2c49d83c10b72 0x1c005830311ba)) (q (w 0x1ecc47d8c850012 0x251c0058009000e 0x23164628c0a98bf 0x23ea642c67b090d) (w 0x225c3094d458f42 0x12e457384bc9ad7 0xae015802500ba 0x23ea02ecd611745))) (q (q (w 0x2f9c5f94ae78f66 0x1efc62f4be7817e 0x35861a388b098bf 0x252a6bfc57d08e5) (w 0x25bc1934d898cf6 0x18a43158a9092df 0x35866b080189b1b 0x1f1257dc1dd15f5)) (q (w 0x9526ecc6290c56 0x176c2b84de785d6 0x6541da4df9968e 0x317c47b4dfb8336) (w 0x317e0058009000e 0x379e01280291bcd 0x158a6fec5c117dd 0x190e57a8ba90c86)))) (q (q (q (w 0x15841944dff8eea 0x38065898dfe8ac3 0xd72701c2730d65 0xb3a702c211080e) (w 0x17d40e94e0785c6 0x57c0ad856483a7 0x13ac27685629c13 0x382e2f3861289db)) (q (w 0x3332706cb53128d 0xf3c1d843f587ea 0x383e3d48956999b 0xec2708c3810675) (w 0x38562028e1387aa 0x317c01380291c21 0x1f3c43283ca9c23 0x386606f85709c2f))) (q (q (w 0x23da21bc4370989 0x2c00480071c22 0x38443af88f69c23 0x38460058009000e) (w 0x251c7088b8b11b9 0xfc40058009000e 0x383c4af893b126e 0x9c01284729717)) (q (w 0x1c3df88f688e7 0x1dd2708c00b0012 0x38445c54e1b8b82 0x11ce1c684729717) (w 0x2b9a708c6251911 0x1c004800b1716 0x2c004800711ee 0xf343e788649717)))))) (q (q (q (q (q (w 0xfbc08d83b2879b 0x21962f087910b16 0xd325d7c851175d 0x31da06ac3f901aa) (w 0xbc46ff4c77878e 0x6143c84dff9626 0x1fba70ec3f9069a 0x87c33947058e0a)) (q (w 0x1c3c10f866c9c3f 0x1bc45644e2184e6 0x77458d83289c47 0x189405f836505e2) (w 0x38963418de69637 0x254c58d892f0716 0x2ebc4224b1b868e 0x16e43df8946975f))) (q (q (w 0x379c00c86cf173e 0x24003838b0cfa 0x2ce2713c0bf0016 0x207c53f81a701f6) (w 0x16e42e087cf1536 0x25bc3ba81f90792 0x247400d8baf101e 0x21344068aef124a)) (q (w 0x214406a87e5120e 0x2fc0ee8329108a 0x1aca06ac2f106ca 0x23cc38786371c42) (w 0x1aec36786c512a6 0x2bec478867b01aa 0x2c6c4a58e27115e 0x383c4af8365017e)))) (q (q (q (w 0x255c2ab88dd05e2 0x1c00580291716 0x362206ac9370012 0x1ef400c802b068e) (w 0x24003857f08e6 0x2e46de402b8016 0x360c31586290182 0xd8c0ee8ad315f6)) (q (w 0xbc4492891d0036 0x15f4239401b88be 0x16e40d3c94701f7 0x24bc712801918e6) (w 0xe34015893f0036 0x257c49b80d51256 0x255c2ab88dd1c1e 0x1c00580291716))) (q (q (w 0x3ec495401b8012 0x252c2dc8e27128e 0x6436783470eea 0x24003838b1c4a) (w 0x16e42b140d58016 0x117c07d894703f3 0x2fc495802b127e 0x22bc1b181dd0652)) (q (w 0x2c04427890901aa 0x6c46388c9155e 0x383c4af893705e2 0x2e2c4ab855711ba) (w 0x24003800b0052 0x35633d8d608037 0x11ce5d385ef17e1 0x1c4ab801b15cd))))) (q (q (q (q (w 0x2fca00dc00b0012 0x11643e6480d8bba 0x213633e8770908b 0x247608c818b01e1) (w 0xee2492c279076d 0x81a49bc273082a 0xb0c359494b9056 0x2c6e2d8856492a7)) (q (w 0x152a59cc5b10ef1 0x2ea25c5c6190a26 0x61c5bd4baf85fa 0x3626110835e97e3) (w 0x10ca6dec1f506bd 0x882710c375035e 0x1dc0754e278592 0x38ae3a0879e9c53))) (q (q (w 0x5ee0bd817d0f21 0x16740bec5350d61 0x102c5a9895e9c5b 0x1b02717c01b07de) (w 0x9401486c18cfa 0xc8c2b340258036 0x1d7459688dd0647 0x2e9422f8ad311f6)) (q (w 0x1a0c3438019127e 0x2bd4460836118be 0x2401288b10c4a 0xcea596c00b000e) (w 0x317c01380290ebe 0x136c38886b0804f 0x2e961b08de68053 0x2e9400c834715cd)))) (q (q (q (w 0x1c6548b2d1162 0xd8462f800b0012 0x24fa596c01b12ae 0x2bd401585b917de) (w 0x24ac57380fb128e 0x237459688af06d2 0x2c1b08957004e 0x22a2015c009000e)) (q (w 0x16c44798947164a 0x30cc5db85a70b72 0x1f43d988fb0782 0x101c204893b0282) (w 0x237400d805b07fe 0x2c1b08957004e 0xae0158009000e 0xac02dc7a912bd))) (q (q (w 0x36c40d3402b92ae 0x6c62f835901a6 0x38bc4a3407d86c2 0xfbc07d8e0c834f) (w 0x244c450895700fa 0x24ae707895f0056 0x64486c6f71219 0x24bc0128e251162)) (q (w 0x257c49588bd06d2 0xac46689131c1e 0x1c4ab802711ba 0x6c62f800b0012) (w 0x24344af402b86c2 0x38943d488b10032 0x22f41b4892f004a 0x24045778c0718be)))))))) (q (q (q (q (q (q (q (w 0x255c01388dd0036 0x2c1b0802b120e 0x16a486c009000e 0x3ec0d3405b80fa) (w 0x2bbc4ab890d00b6 0xac48389011706 0x16e2ee85708057 0x1f606983ef06b1)) (q (w 0x15c207dc67b096d 0x1c043c741a78bde 0x24ae2dc8c72921b 0x77457d874b15a5) (w 0x24ee20480ea925f 0x1f0a49fc35706b6 0x254a573c4330e8e 0x9dc35949538596))) (q (q (w 0x2c963d988f695f7 0x2c004800711f6 0x2e963de8956965b 0x36c24a9c9530441) (w 0x1dd44838c5f9706 0x1efc4a38de78b72 0x25cc4558b2101a6 0x1b3c4ab802711ba)) (q (w 0x1c4578ba50032 0xac00d800b0012 0xd1c00c4027965a 0x947128d608057) (w 0x23dc0058009000e 0x2c0048007004e 0x383c4af4025965a 0x17d45b64025804a)))) (q (q (q (w 0x251e6de8656804f 0x11dc4abc5dd0ad9 0x117c57f892e92bf 0x1c1bb88f6925f) (w 0x9400d800b0012 0x262f78be4800f 0x380a005c19101d5 0x24ba00dc6370e42)) (q (w 0xdcc1ae4025817e 0xca24b9c40b125f 0x3392596c1d705ea 0x1f9a5d2c37307fe) (w 0x382432587cd0522 0xca4196874b05ee 0x159c0ee8b2d08b2 0x2cb60ea8a90865b))) (q (q (w 0x368c32b4ce583b6 0x24145964d6183f6 0x14742b8490595a2 0x11644bb4b2d8ae6) (w 0x179c308497788c2 0x36f62108ace9b47 0xce419e838503d9 0x1bdc4b488b09c07)) (q (w 0x1c743394e098dda 0x144c4044e0d8c6e 0x383e0b880cc9013 0x9da704c0071c11) (w 0x59c0a04e25852a 0x38be2f7878c82cf 0xed21fec36307f9 0x2a32718c17302d2))))) (q (q (q (q (w 0x1c0324a8d800e 0x2a8e0038aa280cb 0x2d6a1f3c00707cd 0x1c36f4b5b800e) (w 0x1b9e00386e68dbf 0x25a22e7c0070b9d 0x1c01e4969800e 0xee003803a807b)) (q (w 0xe203ac00700e9 0x1c0384039800e 0x34160038d0480e3 0x1ca55dc0071575) (w 0x1c68c4073800e 0x341e0038d069a33 0x14426c5c0071b15 0x1c1f54511800e))) (q (q (w 0xfae38e866a800f 0x38ce19d80a716b5 0x24fa71ac6ef13fd 0xbc4708493f8eb2) (w 0x4400688bc9c23 0x263a45ec995001e 0x86c01e498f8156 0x120401e49958902)) (q (w 0x19b44ca866a9c6f 0x8c0108650932b 0xcfc3a983349c73 0x87c33c86ea866b) (w 0x13f4223866b0ce6 0x25a418183050c62 0xcfe1848637060e 0x3c006801111f9)))) (q (q (q (w 0x1204337499d933a 0xfec43487e29c77 0x11ba1fdc3c1078e 0x84c336446f8db2) (w 0x4a417f8ba890d3 0x29fc40a87cd0f96 0x53c15c87e90fe6 0x1e4428d8181012a)) (q (w 0x38f643885890b16 0x19271fc1630285 0x1cba720c50902e6 0x390e166841d00f2) (w 0x2ea2722c8171231 0x4dc0ba4e478c8a 0xf143f14e4987a6 0x392e3ba87790daa))) (q (q (w 0x35da726c67d15e5 0xc4c47e42ab8556 0x2a7c3734d778622 0x2a7e31f86a7053e) (w 0xf5e1eb83d900c9 0x332727c2750d6d 0x389c1ac4e51802a 0x35a45114e2786b6)) (q (w 0x1a7a729ca091456 0xfa45464e558d7a 0x7b411d843287d3 0xec41d981c902c6) (w 0xffc1b5833506ae 0x5945454e5780be 0x12f272bc3ff1cae 0x3c258ac4bb162a)))))) (q (q (q (q (q (w 0x396608c81170142 0x2ca272dc1f50cdd 0x1bfc3c94e5d95de 0x72c10f4e5f87ee) (w 0x398e6a08cdc9cc3 0x2e62732c8c11141 0x2a3c3244e678b72 0x39a62a3845f0e6e)) (q (w 0x16e44728b13186d 0x4fc2d14e6b9936 0x39be3d989ba9cdb 0x30da738c44508d1) (w 0x16c43ba4e738b72 0x31c635f8c709ceb 0x152a73bc6cf172d 0x1b643ba4cc5998a))) (q (q (w 0x39ee362864a9cf3 0xd6273ec13f076d 0x1e1a121c35f0486 0x112c2444e7f883e) (w 0x3a0e0d086129d03 0x3a1619d80a116b5 0x1cda743c4dd0b39 0x2aca289c5130a42)) (q (w 0x2bbc59545218aba 0xdcc6544ab3968e 0x1ddc14487389657 0x17dc2b846d78dae) (w 0xfdc3c740d781ae 0x156c3ad4e898dfe 0x3a360698b1c9d17 0x1de2747c37b0ee1)))) (q (q (q (w 0x1f4c4504e918b86 0x1e440c185709d27 0x3a5e00981409d2b 0x7c274cc5ef1745) (w 0x3a6e12a82530386 0x1f8a451c8a31229 0x70c0f64e9d8da6 0xeec0e883369d3f)) (q (w 0x1b143138bb70c96 0x26cc33a89ae9d43 0xc0c4ad49af8d9e 0x3a8e0f981ce9367) (w 0x179c2dc8e930ad9 0x39bc1a38bc69d4b 0xae45f08846978f 0x15943098d9f1b9a))) (q (q (w 0x22ec2f38b531786 0x2404485889915de 0x26bc2dc8775120e 0x2f1c4d587b31376) (w 0x316c4d3896300fe 0x211e604879280ff 0x26da475c2f111d5 0xad4656407f80fe)) (q (w 0x2eaa15ac70b0f1e 0x1cdc47386271186 0x192a4b1c5470d7a 0x121a4d3c62b036a) (w 0x20fc16c49ab888e 0x39da4d7c207104e 0x2eae22f89bb8b72 0x2d6a3e9c5b90fa5))))) (q (q (q (q (w 0x12f25e3c0130386 0x1b3c1fe4c5b8d0e 0x39be106835687fb 0xcd2753c2750d65) (w 0xf6c3c34ea98166 0x7140f643db8ec2 0x3ab6069805a9d57 0x26da733c6251ccd)) (q (w 0x1fe03f89bf0f52 0x2db24dbc3c10eed 0xd9419345eb8bd6 0xf044b74327817e) (w 0x157e2af875a92df 0x26fe48389e71215 0x2d6c74280131c4d 0x1bec07f49e78606))) (q (q (w 0x3abe56f8b5281ff 0x16ac3084eb18aea 0x2cc19c4eb38bc2 0xfc46904eb58776) (w 0x3ae62f2856c9d6f 0x362a75dcdb114e5 0x1fc5a44d8b801e 0x27b410a8a5a9693)) (q (w 0x4400789689d7b 0x2a75fc07f001a 0x2b9475f400b8152 0x3400888b095cb) (w 0x217a760c07f001e 0x714712485f8c6e 0x36a61618da89c4b 0x3812142c2850d31)))) (q (q (q (w 0x18fc727469986e6 0x342e31d8d0a9c0b 0x2f32404c0871011 0x14d46814bcd8c5a) (w 0x10f621e8d469a07 0x395269dc4391a75 0x20c61e4d478c4e 0x2f9e1b28be68107)) (q (w 0x261ec75f1c05 0xc5c11a40018f12 0xfb601a83ec846b 0x33924bbc02112ed) (w 0x1e240264ce58042 0x2e663128b98809b 0x34221fdc3c907f5 0x1842eb4d099a9a))) (q (q (w 0x1ec39645d38ba6 0x1b245e045d78e56 0x1cae3498cec8d93 0x8d2396c2f117cd) (w 0x89c02642358f12 0x2f0603f8d8a809b 0x11c1294be78596 0x362e023825499db)) (q (w 0x2cca701c4510971 0x65c55f4e4f83a2 0x1aec3588cbc9cab 0x12ec27f84689d87) (w 0x3b1e2448ec58972 0x3c008800d11f5 0x8e45d14ec980fe 0x8e623b845f0a8e))))))) (q (q (q (q (q (q (w 0x11ec23c88591885 0x1b9a42ccc890e9a 0x1fc3a9874f04e6 0x310e10883568dcf) (w 0x17626e0cdc11835 0x16942ce81690a0a 0x13dc1404ecb971e 0x14042ec4ecd8a46)) (q (w 0x16942ce81691d9f 0x9bc1d84ed19d9a 0x126424f850a9da7 0x16e42d88a3c8933) (w 0x280471a89fc9dab 0x3b5e3128e769c6b 0x144603f800d0a21 0x289276cc0a90281))) (q (q (w 0x17c2ec4edb8d9e 0x16740b481409dbb 0x2c5c3ba4edf8b4a 0x3b8e2dc86cf1dc3) (w 0x306c32a8c5713fd 0x1d7c3a789fd0c4a 0x32cc60e8bea9837 0x1d4429c8ed113f2)) (q (w 0x28042dc860b0d9e 0x315e3af875d140a 0x3a94772c7a9140d 0x11b43ae8a050d9e) (w 0x13ec2704ee78ebe 0x281c3d28a009dd3 0x11b42b685e71dce 0x27ca3ffc75f0ffe)))) (q (q (q (w 0x27fa773c9f505f2 0x399c63889fd07d6 0x1d9c25989f708be 0x280462b86cf0eca) (w 0x28142dc874f0f4a 0x3b2c1f5c75f0eba 0x179c2ee8a0713f2 0x1d7c3ae87510c16)) (q (w 0x189c6754c578bb6 0x3bae3dd8a0099d7 0x1302776c37706ad 0x1e342c482b90a36) (w 0x1306577886f0f22 0x3bbe4838b830ad9 0x4fc0328a9f00e5 0x1fc26e84d5026e))) (q (q (w 0x2d463808b50953f 0xb34686829d0761 0x23741388a9f0d66 0x135426e8de500ca) (w 0x4f43a9874f09b6 0x2a7e03f813f026e 0x381e0e18e0703e5 0x1c0471a87a5140d)) (q (w 0x19aa778c9ff0ca6 0x1d3c77889fd0eca 0x1efc4fd4ef18ebe 0x242a77ac5b91de7) (w 0x19ac2dc8ba10ffe 0x1d3c3d3876513f6 0x3bde3af875d140a 0x19ec4fb8bab1de5))))) (q (q (q (q (w 0x1d7c313875d140a 0x1efc75289fa9df3 0x1d3c77c866b08da 0x1d7c3ae8a050d8a) (w 0x3be477b8a069df3 0x2443e24ef78ebe 0x113c0f088dd1042 0x8a425f8257039e)) (q (w 0x6e414181f508da 0x1ce45608ac903a2 0x236c5998cad0caa 0x11644618c07189a) (w 0x3b84483890908a2 0x27ec2dc8ba11cee 0x1d4c3a8874f0f7e 0x1b14313893112d6))) (q (q (w 0x27f434987331c6a 0x3bdc3af875d140a 0x27f41a38ee48373 0x93c3b484b29043) (w 0xb4411489db0d0e 0x7440fa84510a72 0x32b473b87370e72 0x27f460d8b3308da)) (q (w 0x1a4c39986e50d8a 0x230c3138bab13ee 0x12fc6268907180e 0x2e8448488db1582) (w 0x28140dc86ed0b72 0x5823b4c75f0eba 0x2dc42583c50c1e 0x1f240d884c5024e)))) (q (q (q (w 0x96453f8839110e 0x6dc141853f054e 0x192c39b873908b2 0x1b143138e770d8e) (w 0x313448388c31216 0x2b24560890110de 0x16e45d0890911b6 0x1ffc4cc83ea82c3)) (q (w 0x2e8448589071132 0x1d7450289fb0b72 0x2f1450342598ebe 0x2e844808aef04b2) (w 0x1d7450289fb0b72 0x2b0212cc7bf0ebe 0xee44fa42a7897e 0x2b244fc825704b6))) (q (q (w 0x236c4378601032a 0x1ca448489011bca 0x27ec2dc87691742 0x25ac3a9879d0f7e) (w 0x1d7450289971262 0x14d42ed86ed0ebe 0x18221e2c1b904b2 0x183e03b83eb8f7e)) (q (w 0x96429a83c50e5e 0x6e634987330372 0x281212ccc211741 0xf163af875d1dea) (w 0xfc45d489130f29 0x20e610782508ed3 0x1b1431385b9172d 0x1d7c0dc8eea9333)))))) (q (q (q (q (q (w 0x1bb42368ef093b7 0x16e42f382591d4a 0x1a4c50389db13f6 0x1d7c3ae8a050d8a) (w 0x1d7c0dc8a010f4a 0x276e12b86a08373 0x302a002c14f0009 0x184a60dc45f1ac6)) (q (w 0xd1c5004e3597c2 0x281477a8c229dcb 0x1ea4503875f0eba 0x1d7450286ed0d9e) (w 0x20845024eeb8ebe 0x1c2410c75f0eba 0x8244fb4ef181c6 0x1dd44838b8318e6))) (q (q (w 0x1d3c7758821078a 0x1d7c3ae8a050d9e 0xfc417c83508413 0x3bcc3ff8c56878b) (w 0x281436787751216 0x8263af82090eba 0x1ffe1f882f910ad 0x1d745028ef50411)) (q (w 0x244c54442098ebe 0xbb629182ec9043 0x27ea291c38f11ad 0x82450088578f76) (w 0x1b6c6624c578ebe 0x368c230815b08f6 0x15942b687750ef2 0x2e0c58988bb0ac6)))) (q (q (q (w 0x245448989191132 0x33162dc85e717fa 0x1ac44fa8a9f0765 0x1aec1dd839313f2) (w 0x1dd43bc84591c7a 0x2ea454fc5630aca 0x1d4c3a78af51626 0x179c2dc862512d6)) (q (w 0x2f0c3768b5307de 0x24c44cb89fd198a 0x281c62b875d140a 0x27fc1048a010f4a) (w 0x13b2775c75f0372 0x224c2a586d914fa 0x22d46d18dcd0ede 0x2f0c013870b1dd6))) (q (q (w 0x179c5fe8cc516a6 0x25ac4fe8c570b72 0x1e9450389971262 0x1d7450282091402) (w 0x2a7c70040278ebe 0x24c44b587530e9e 0x2c4c57a870f132e 0x1e441f7878d1142)) (q (w 0x11b42b68b83122a 0x281401386751196 0x28043d28a070eba 0x1d7c0dc89ff0412) (w 0x9c2dc8856804f 0x824500875d140a 0x65c05840278ebe 0x13b66bc89068373))))) (q (q (q (q (w 0x281c01387bb1b71 0x1d7c1048a010f4a 0x33b2104ca03004f 0x4dc1db48578d0a) (w 0x25ae21286209263 0x1e7a4cbc1911db1 0x540754a7d8e52 0x2dc08f87f4953f)) (q (w 0x19b208fca9b0f92 0x136413c47f58cfa 0x111c26f4c57802e 0x245c4674d798a56) (w 0xb1413b48cf956e 0x1ac435a863f1b73 0x1ac416382769db3 0x211c5ab4eeb8d6e))) (q (q (w 0x302465648478dee 0x18c0f84ef38f26 0x5400984691deb 0x3be6165821e9def) (w 0x3bee3ab866f130e 0xa240ad87ef10c5 0xc94194851f0306 0xd2c1a78d610466)) (q (w 0x1f6c4278cad0cb2 0x22fc4648ad510a2 0x7f431281dd0c9a 0x66c66c432586c6) (w 0xd3e0b489968697 0xd6c3378e550cd9 0x446f047db80fe 0x13442ce484f80fe)))) (q (q (q (w 0x1fc2ad80651546 0x1fc54686b290c7 0x12cc2bf80489193 0x336603f867b096e) (w 0x25fa6b0c5b91741 0xcd24bfc0cb06fe 0xf5a6f0c2a1053e 0x180464643d780fe)) (q (w 0x377a646c07f0bfe 0x7c26efc07f0022 0x189c73d4e55853a 0x3c01e86709cf7) (w 0x1fc5e0800d0022 0x3bfe24186709dfb 0x192780c6770e2a 0xec41d9826d026e))) (q (q (w 0x29aa781c07f0ea6 0xa4470b4f058f7a 0x2a3603f8a8c9e0f 0x2afa032c07f00c9) (w 0x1fc0254abf80fe 0x12603f80488097 0x2a8a566c07f1599 0x1fc1f34aa380fe)) (q (w 0x1b7e03f86de87cf 0x422e7c07f0b9d 0x1fc006401180fe 0x3e03f800e801b) (w 0x3462682c07f1a09 0x1fc6834d1980fe 0x1e03f80069a0f 0xfa2720c07f1c81)))))))))) (q (q (q (q (q (w 0x534528407f80fe 0x1c44389800c829b 0x3c261d68db887d3 0x19ca785c2690761) (w 0x1d54393879f0a62 0xf7c1ee80649e1b 0xf4c1e880649e1f 0x3c4e206800e9e23)) (q (w 0x1a82138c271001d 0x244c36687fb072e 0x356c3374f15922a 0x79419b4d5b8cda) (w 0x1c043ea84909e2f 0x250e57889428fab 0x1d5c53b8acd16a9 0x102c4b98b3101ce))) (q (q (w 0x1d743ad4973842a 0x117c6b18bea959b 0x83401d4af18b52 0xf7466b4d63927e) (w 0x156c2ae88b099af 0x1ae44888da89e33 0x13540324f1b8eaa 0x3c762cf859d026e)) (q (w 0xf861f183e100c9 0x3c7e3a387450545 0xd6a2c6c5b10b19 0x32c19c4f21842a) (w 0x31063808c409e47 0x1c12792c3751641 0x73413b47058e0e 0xf32793c6b50d62)))) (q (q (q (w 0x16e42dd85b703be 0xf366298c0f0e5a 0x121a2dbc7611609 0xa6c0464b058a4a) (w 0x19b410e8ae49e53 0x3cb65898cb29e57 0x334797c05f03d9 0x18e401c4f3196b6)) (q (w 0xdb46214f338c76 0x13fc2274c438606 0x32a279ac4cb0a6e 0xec279bc30306da) (w 0x13747754f3993b6 0x209641287e69e77 0x3cf638a87170a21 0x3cfe390871f0a21))) (q (q (w 0xdac203851106b5 0x3d062048b490606 0x3d0e006801111e9 0x19e47a2c7db1655) (w 0xeca7a3c21506e6 0xdcc7904f4987fe 0x3d365f3866e9e97 0xd727a7c4dd0d61)) (q (w 0x3bfa7a8c41b01ce 0xb8c1264eff8e4e 0x19fc2408a769ea7 0x106420d801094ef) (w 0x3d561e08cc88837 0x1c27abc37506b9 0x21841ce4f59861a 0x9e27adc3c1136e))))) (q (q (w 0xc2c1dc834b052e 0x2e3c25b4297832a 0x4860908d4e9ebb 0xcea6a7c1e90669) (w 0x20e27afc74f0eae 0xf84791483983ca 0x13dc2274f2380ca 0x94a7b0c463096e)) (w 0x37027b1c2eb0cf2 0x3c7a14dc18c5a 0x7ec38186569e87 0xe07))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1008898684031033397),(2,144292685089085652270550895188233391587332),(3,139101912670389),(4,1720444884228071515),(5,10403119255),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1062978720179380399),(18,328793562680729625),(19,16712114228),(20,8892393622247847977167),(21,72542707243241762295095399),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,1144037462735388731),(36,11275534473),(37,13423018121),(38,8855247873136459685929),(44,15089778950057228369924),(45,188022998654998),(46,4169428084752600760393),(50,13691617436),(55,14942214005766452543494),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,828762948696006679),(63,139104127639741),(64,119989835645858775448993796),(65,23575750731575332442406918),(68,13423149193),(69,1008894837821505688),(70,1080961229026328744),(71,1080987069898670280),(76,1270064574820999191),(79,15384809751750262292499),(87,1099006967375159443),(93,13624737989),(97,10182836931263069331474),(102,85772108734610),(103,98966516703378),(104,98966516727957),(106,5050914272955468375551995766890621),(107,188025011429401),(112,10256632915856673923090),(117,86871620378770),(118,100065759912082),(119,122607761555607),(120,100066162565266),(123,188421),(125,75264155603631956639121544),(127,153826074976034078847328476612522288398340),(143,4828646271991684370489627065632068869174640644),(144,15121510078609214046209153087049875460),(166,136354476015709),(169,1039908020416364322709259640882),(171,1891580569482674205),(172,12987016787982039982109),(176,2535581008154745378435267364438020),(179,851282594758877330),(189,210015244001311),(190,8707921672963121340618),(210,1297054836638056472),(211,188025011920918),(216,1342104578082299938),(220,63475652987732343903125651),(224,1657393389933035568),(229,855787295844130979),(233,69826572312649),(236,1711436585461309493),(240,10773132750418941878306),(245,98967523492005),(246,94569275629730),(247,98967322140834),(248,98967590576290),(249,98967590600869),(251,1612349146650714147),(252,186925366124612),(256,1612349146650828835),(258,10846928735012546469922),(259,10847144907794660253730),(260,16443146292),(271,819750800968704162),(272,1035923583082487970),(273,1035927981531660455),(274,1035927981531652258),(282,1080956278068961333),(283,27716730950),(284,508963389252026441),(289,8597038522895112151190),(300,4686036005155968368732),(301,57491281268285738268900803298793144324),(312,1058459173606678686),(320,1080987069898670284),(322,1342132618984276011),(325,990912328639266975),(331,579423343010606505986220114079),(339,1630414673927848043),(341,1720444884227596335),(345,1342130966160039973),(346,1720571878760570927),(364,1369121227842879528),(365,1369155862660497452),(366,1369155862660481064),(374,123159329726664),(394,604183051228544081255485161618),(401,1531261260526952485),(402,20605123191232748948639371889385537542),(403,11363464595622852968473),(406,484618588932407572634046735295640481349636),(410,846777897163456660),(415,5111756551216446610158013136617644),(419,69827377897575),(421,1004406083547447455),(423,121508518387863),(425,73751227320066710067929236),(478,4685936919366223913033),(479,1135026961388634207),(482,11437553315291882373142),(486,419243994842735199806641454150660470734852),(491,112162871140533),(493,1139540462862295221),(496,13691756725),(499,16980213949),(500,1085498917607686291),(501,1144051209516728478),(502,255037108223340089959562477572),(505,8892389116999288766630),(506,1720444883153936415),(509,20770729053268071102268319071845089284),(510,2535581006037317224051904484605958),(525,1148531167764930743),(539,12175256455500821782597),(542,3652793136153727483908),(543,15385025950923876761667),(554,180324806451208),(555,3791251920622138898109324799368320405936848900),(562,112163609419970),(563,13423386818),(564,13691822274),(565,13691846853),(567,1603350193397932105),(569,4685887375919414681625),(570,1711436584387567669),(574,12027736546106405347394),(579,113263121064130),(580,126457663250626),(584,1612358492768493606),(588,71334740848004541286244489),(608,562167573919715776909369589954830655422470),(630,25569230916),(648,113261375897751),(649,1657386792527847503),(650,210015244394575),(656,999920078253678739),(657,75263602169766953224446100),(669,37782510954696409239478325),(672,12987070831177568460873),(676,12396644407632502292552),(677,12396716465226540220488),(682,14832672962),(683,136901748498596),(684,12080996517),(687,1099002568523530403),(688,93090719515503320600297508),(710,1558314196654440474),(731,1139511872942653588),(735,1711436584387567645),(743,139103322218668),(744,38387564232380472663433271),(745,138553499295962),(747,1144046262788374758),(757,1720444883556900943),(769,139653010940122),(771,1099007515789009059),(775,1144051209516728495),(792,71939757146614470708412578),(793,37782510954696407830143008),(801,229255490011186),(843,1612350796187099174),(844,100617059377302),(855,71032767724088456044175514),(864,9187518980837935972488),(867,23891632205),(868,195720250826797),(869,4237314471934653280185028529401894961879760900),(870,3416427),(875,14021182889409192509485),(879,132507057873052),(882,138554573168874),(883,9039976582034362949807),(892,1148547113099706558),(897,13208350698567593484329),(898,117572721930475793989894150),(917,1603407919570575428),(918,423371354013081625),(934,28991832114),(948,38387453497865136886964274),(949,1860056472475123774),(951,15089787958356128956422),(957,1535796199658586172),(994,14351864145614343290884),(995,59380205125652),(996,14499438098204019703812),(997,1769969080590188548),(998,14647012050793696116740),(999,14794631044877875544068),(1000,8892186430823445373088),(1001,229256563884129),(1002,572015983461122086),(1003,187473309761572),(1004,1098981125765111972),(1005,574474002033287802400930152614),(1006,27984830499),(1009,14315015698961427202052),(1010,3449141),(1011,14610163604140780027908),(1012,14794640053176776130566),(1013,14942204997467551956996),(1014,15237235799160585879571),(1015,14351918195407746891782),(1016,71637525772793750729613466),(1017,14610172612439680614406),(1018,9187550532427431878822),(1019,28454961202),(1020,186925366124549),(1021,28253634610),(1022,28723396658),(1023,12655038424156780027926),(1027,8781690634857772146863),(1028,14462675240287337824262),(1029,3449113),(1030,1540284404982013977),(1031,208915598319661),(1032,3219739),(1035,3514715),(1040,1873567271356948535),(1041,3219749),(1042,10810134324956612395012),(1043,3186983),(1045,3252519),(1046,3137917),(1048,1603343594918682665),(1049,128106796474565),(1050,8080529691030267969683),(1051,3186987),(1052,70126220762172394527023240),(1058,14647025561592578228228),(1059,4685981958111276548134),(1060,14351972256198548873282),(1061,12765583799854018551837),(1062,9187577554024525136041),(1063,7600842277073078861864),(1064,3383607),(1066,3449143),(1067,72845197051658138817970329),(1068,17115798354623417529476642888818409476),(1069,1558298803558899738),(1070,3416379),(1071,127008827916394),(1072,3121467),(1073,9335052420823920246940),(1074,7748737179928536990979777939341403),(1076,8781695141208057569449),(1077,210562785402905),(1078,106663500726277),(1079,3383643),(1080,3416411),(1081,3187015),(1082,552187756521978178479307587730),(1083,3252551),(1087,3449161),(1088,3481929),(1089,3514697),(1090,3187019),(1091,3219787),(1093,3318091),(1099,2892117),(1100,3449173),(1102,22884925490),(1103,1544788004811014176),(1105,25703464982),(1107,106663500726289),(1108,981891382267494490),(1109,873800593164091450),(1111,873790697559441448),(1112,1035934577795940454),(1117,3514721),(1118,927837191354384408),(1120,3416421),(1121,3449189),(1122,37783101313559912447180873),(1124,9335124487216131555484),(1125,1085496718383702214),(1127,1616862092798517345),(1128,1098981125563646105),(1129,210564866211932),(1130,3383659),(1131,65289410679062857581273236),(1133,3481963),(1134,873797294629208116),(1135,1099007515789025443),(1140,279807093454717276362448961568),(1141,1396149973036736537),(1142,53880633573396),(1143,441404444488687641),(1144,900826588974825544),(1145,1053948976305422442),(1146,1144020968852832382),(1147,136352462291090),(1148,1008912980031717472),(1149,1135013769598091388),(1150,873798394140835894),(1151,139100771770522),(1153,828762948696006695),(1154,484580037162635844347011856612615077806084),(1158,1720444883825385534),(1159,3137905),(1160,1071985919098699949),(1165,71032730817084561135534275),(1166,534845714274290528294783828104),(1167,9187577554023518503065),(1169,1071985919501590726),(1170,579412764798963876194101248154),(1171,73751264213560905136619668),(1172,1720444883153936439),(1173,68727060832329),(1174,8302007703607811686536),(1175,855784545857093782),(1176,8080520683831013228701),(1177,1711436584052023325),(1179,9408897926320587399322),(1181,860288144343490706),(1183,7785354762053322211474),(1185,13171538251021392715817),(1187,886422498857074025895694229602),(1189,14647174186978827886626),(1191,614076899398391434074016333878),(1193,71335294362929935181734050),(1195,188022998655046),(1197,9187334333254019203238),(1199,1540287703919845449),(1201,508967238213836873),(1202,76171182144862937689981130),(1203,13577366650333440614441),(1204,8781690634857503539346),(1205,8302034753247350751423),(1206,923340188796805266),(1207,37782916625420250870333460),(1209,9408884439711296594073),(1210,67707889552622769098694749),(1211,20855925909872747059740678),(1213,28253265955),(1215,73751411787510196278108313),(1217,8634112177563251892320),(1219,1071984270166769859),(1221,122607761547410),(1223,122609707712663),(1225,1085496718450770122),(1226,71939646596776409353871506),(1227,102265051635863),(1228,68726658179140),(1229,8265069193209423577184),(1230,927841590474686518),(1233,981897980142665818),(1235,195720317820963),(1237,113263322398919),(1239,30829416388282042290593826),(1241,1121500773102297254),(1243,1711436585125765173),(1245,563012082405744708),(1247,1715924790651093017),(1261,13356212885382383886434),(1264,15532644931812305838116),(1267,604184259195119492702319968408),(1338,73751264213560905203736724),(1339,8523301092793580413097),(1340,1071986469458452675),(1341,3121509),(1342,1148544913472209071),(1343,14462598659850004201478),(1344,1582191371073917402547305542893572),(1345,255039224581488759049312927748),(1346,68312389428000567644946627),(1347,123158724870213),(1348,1720444884026351671),(1349,104466155479194),(1350,139104127639708),(1351,3023205),(1352,1541626551262151142884897198227460),(1353,1541626553982603198922534064013316),(1354,1062978719374139562),(1355,586854307718535750471763902618),(1356,188181697009966716149051817988),(1357,14499483139698522718212),(1358,1582216129875072045039775274549252),(1359,107212988154007),(1360,3121521),(1361,139103053766828),(1362,196271215042620),(1363,855786745484386458),(1364,1099007517198532786),(1365,2810197),(1366,93696436758871651297673241),(1367,3481957),(1368,59380205125682),(1369,27717001295),(1370,22818234460),(1371,3481959),(1372,8744747603266966757530),(1373,9371954918369550155922),(1374,7010605019008228155546),(1375,131404995747998),(1376,1630371791967707210),(1377,1121520566123536562),(1378,1085496718316355754),(1379,1121523314097201315),(1380,1630365194897940522),(1381,1071985917487964323),(1382,1139547610090717362),(1383,1139515171880214682),(1384,195720318345252),(1385,195719647010852),(1386,3383655),(1387,11363757331797856657444),(1388,1121496924677259414),(1389,20871659570),(1390,572015983461122098),(1391,3137879),(1392,1544804498559189054),(1393,1612476690000003151),(1394,71939646596776409353797790),(1395,5152356036069322127097291221696672),(1396,3383611),(1397,140200014946454),(1398,195719982514212),(1399,3383679),(1400,53332421509193),(1401,1121523865061073065),(1402,3416405),(1403,2793801),(1404,3394471156330082484244),(1405,589330793994185904398825521314),(1406,23958618180),(1407,23958421524),(1408,3514709),(1409,824258248953872534),(1410,114912388505794),(1411,8670969634171383210138),(1412,104465887043734),(1413,27716763698),(1414,140200283381914),(1415,15200369340858342080520),(1416,2785285),(1417,3416445),(1418,70126184012814281074090120),(1419,25569280050),(1420,100617260621977),(1421,186925366075412),(1422,1121500773102297238),(1423,1724940787072729136),(1424,102816686727318),(1425,9187383865151929393302),(1426,139101241360530),(1427,227057674731582),(1428,1720444884227965007),(1429,1040435979809603753),(1430,22951878678),(1431,463924642386853910),(1432,855784546461098150),(1433,1603350194404778020),(1434,94905288805022433649508378),(1435,855787295844245658),(1436,208915598630972),(1437,1121515067961417897),(1438,12581188418360430002249),(1439,8781695141208057569443),(1440,3416373),(1441,3137877),(1442,70126220762173494508462216),(1443,3383639),(1444,113262516822174),(1445,3137889),(1446,38387564200849228897681481),(1447,1040432131384615062),(1448,4685959442312766996548),(1449,210015244525630),(1450,8781695141208057634985),(1451,1612358493171146790),(1452,1144037465621381295),(1453,73751264213560904868102290),(1454,196819494158374),(1455,441392900220420116),(1456,196819964190790),(1457,1612358493171146822),(1458,3121493),(1459,210563053944868),(1460,37782326334113491792052260),(1461,3137893),(1462,1720444883556876367),(1463,8560329682332281020552),(1464,208915598811228),(1465,71939794188723605458084010),(1466,210019539738721),(1467,1612349146651181129),(1468,1612350796187099209),(1469,193137688850243785514731831302),(1470,1724931989905834009),(1471,38388006954229444257472567),(1472,51683221094420),(1473,3449175),(1474,25703465030),(1475,69825498497086),(1476,136355617038435),(1477,7140240110045289810226628444880928),(1478,196271215050849),(1479,1663173),(1480,59380205322308),(1481,59380205322313),(1482,196271215050844),(1483,563009333626634308),(1484,563009333962178633),(1485,208915598811233),(1486,3394453140282104119321),(1487,68726725246996),(1488,208915598762076),(1489,188023401332809),(1490,127006143865001),(1491,186923151171609),(1492,27985199154),(1493,563012082405744713),(1494,186921540558873),(1495,229254751510547),(1496,1603343596932317252),(1497,195720653922372),(1498,15705358435),(1499,208915598762044),(1500,1139544858760683613),(1501,208915598770273),(1502,13577366650332568428592),(1503,13577312605488510935113),(1504,113261375971486),(1505,210015244632161),(1506,1720444884228071521),(1507,73751264213560905069519000),(1508,563009333559263252),(1509,563012082405703716),(1510,1612358492768493638),(1511,59380204978212),(1512,210563725279268),(1513,59380205166612),(1514,579423041849166354041907200154),(1515,581901641568073349944506171554),(1516,38387564223372724861124644),(1517,8781690634857772146851),(1518,230905831325793),(1519,28253585428),(1520,1896067126343770137),(1521,8080624266071344644251),(1522,1720444884228071518),(1523,131405465313438),(1524,1098993769746047139),(1525,1585320401323122768),(1526,12987016787981905911881),(1527,22817767497),(1528,235232183842255729255432454150),(1529,188022797033497),(1530,12027736557651680100423),(1531,208919893876828),(1532,8560311681679344820360),(1533,51683221094468),(1534,56631157817417),(1535,128658297348243),(1536,1071986469458731210),(1537,25703448644),(1538,29621376075439943899824169),(1539,3449191),(1540,3137895),(1541,12987016787982040137801),(1542,13208364209366475661353),(1543,11363446580124630417433),(1544,230905965559902),(1545,7969930299079226622021),(1546,1603340847884443689),(1547,4612194985665668710460),(1548,855787295844262058),(1549,508960090515800137),(1550,3121505),(1551,4612122919274463854624),(1552,209465488818270),(1553,4686036005156035477596),(1554,210564866080828),(1555,5152326321881675633144491138433198),(1556,123156108107928),(1557,1724940787072729168),(1558,2892119),(1559,589330793994077820207731531930),(1560,22952468574),(1561,1711436584052023349),(1562,70730351788226115544768659),(1563,1711436585461702748),(1564,195724143509572),(1565,1099002567986700469),(1566,75262569062031781549850772),(1567,495452590437023814),(1568,572015983461122121),(1569,855784546662473897),(1570,69826371108934),(1571,1603343596931948585),(1572,196819964190793),(1573,12101573075742717714500),(1574,3481969),(1575,22952861790),(1576,4685981960310501392457),(1577,423388946199126041),(1578,210022760964158),(1579,7637866384454172639403),(1580,8781695141208057520291),(1581,75263602201309745218134152),(1582,572019281996005426),(1583,231455721267222),(1584,855787295843999891),(1585,7010609521507941220505),(1586,837767947586076827),(1587,71032767638504118662086810),(1588,1657393389933281360),(1589,188574767890526),(1590,1099002567986733239),(1591,4612194985665668808784),(1592,563012083009683524),(1593,68727060791369),(1594,855786745819873430),(1595,1711436585461260333),(1596,195724143591527),(1597,50582904184902),(1598,508963389252010057),(1599,24092852294),(1600,9408681751339450286230),(1601,53882244333604),(1602,9187528014427953094850),(1603,1582161660512826952449269436645382),(1604,53882378567730),(1605,128656686538949),(1606,1148554259388391598),(1607,59380205166642),(1608,102266795630643),(1609,53882244333618),(1610,53882244374578),(1611,59380540866633),(1612,1040435979809480854),(1613,111225787599529900138831945),(1614,103916131205286),(1615,1711436585461309485),(1616,210015244181535),(1617,131957302050973),(1618,59380809146418),(1619,11585127268431583174682),(1620,8523251547150365376681),(1621,4612194985665668546608),(1622,196819964190758),(1623,8670825501939333480611),(1624,1720444883825385566),(1625,1711436585126076507),(1626,9372026984762097533151),(1627,1720444882952609847),(1628,1044962122310475847),(1629,60755311598650549368701076),(1630,131957099831405),(1631,12080865429),(1632,8670825501939333480623),(1633,4686036006805235810396),(1634,948300458099564533266037997572),(1635,4685981961960507056201),(1636,1711436585461702716),(1637,188025011920966),(1638,855786745685754026),(1639,1720444883153903647),(1640,1062978720179642575),(1641,1711436584387518493),(1642,8855310942778535420013),(1643,9335110951675620638893),(1644,75264155603631956639121576),(1645,1103503969262198986),(1646,210015244476478),(1647,65289632134584929007206536),(1648,8670969634721743126735),(1649,65289410679062857581273238),(1650,188186834760201105790816354310),(1651,195720318378052),(1652,107603031895715890569510980),(1653,195721459228740),(1654,70125113957525223174881433),(1655,13135225823437870047300),(1656,1004404981955256466),(1657,109411956125732189210689610),(1658,115461271264294843655635003),(1659,1144042956669296749),(1660,8634085152667758051421),(1661,115459278781731209726378008),(1662,8338932739496235008195),(1663,8892402627248079315142),(1664,170849024859902946555495235588),(1665,8670987650768714547362),(1666,8892402629447102578844),(1667,72846562340430663319314588),(1668,58488323967010291819049217148701564932),(1669,1071983718196175011),(1670,8818561578617231671459),(1671,9371954915616207380573),(1672,1053942376752324662),(1673,1540282754305286169),(1674,9187577545777181294761),(1675,1099002568590680211),(1676,71939757254703061325463715),(1677,8560293671679284551816),(1678,1117015867520950365),(1679,8781713157803979694253),(1680,11437260581316170539046),(1681,139653010899039),(1682,14499618266382263214146),(1683,2842965),(1684,9187577537529703112857),(1685,186923487027220),(1686,981883681323606068),(1687,12212041833064035303428),(1688,22817767501),(1689,22817808461),(1690,8519572712786697987837128723267588),(1691,1720444884228071486),(1692,102762347536944125777977348),(1693,30830375736082308503060484),(1694,12618428731513885835358),(1695,188180185373013794954013704196),(1696,25703497778),(1697,4685914399166714798130),(1698,9408960980562587304060),(1699,1630365194897940554),(1700,4605253625684767295239665572372161529819217924),(1701,229254751543349),(1702,193520556818449),(1703,6936804533563641110676),(1704,855785096552529943),(1705,210563053871159),(1706,21103076649220553042591711637287256068),(1707,13577375657530682105897),(1708,12618653910390977314841),(1709,8560329705973391835302),(1710,228706942304350),(1711,1531277205727256601),(1712,208915598762081),(1713,63777995150135236364533906),(1714,12212086874558538317828),(1715,8855491107651666583633),(1716,13208440772759499759657),(1717,1535780805556273184),(1718,1720444882952609823),(1719,186923487027273),(1720,871582328814331690534245572632),(1721,2801671),(1722,195720653922377),(1723,873801144262352950),(1724,119860459299015),(1725,14499577742229806120964),(1726,14093884491596361588791),(1727,9187491959788853690504),(1728,128657827389637),(1729,1603340845535633449),(1730,1657386792662081613),(1731,12101424440460393652249),(1732,569509848800016688719550759062),(1733,70125113957525223174865049),(1734,245135098992517561557031370756),(1735,186923151171613),(1736,186923486715933),(1737,231454378844210),(1738,4103490942438558604681512558470662736918396932),(1739,58487999441028388103404535769773309956),(1740,195720318099492),(1741,1071986469458731178),(1742,231454446002212),(1743,14094897809208430526543),(1744,1720444884227678255),(1745,1585336894333091920),(1746,999920078253867035),(1747,16644915299),(1748,102266125508775),(1749,973123633151883204821398978564),(1750,8855491120847215517792),(1751,508965585322131497),(1752,188025011970070),(1753,188026622828641),(1754,202317723713553),(1755,195719982555172),(1756,860289794953273506),(1757,8855491096657959706676),(1758,1139513522478555290),(1759,69825901224006),(1760,508965588677738546),(1761,186923151171603),(1762,22818234436),(1763,1607854893543809118),(1764,572019282264440900),(1765,14094366441079263076446),(1766,1585320401322893343),(1767,188022796804115),(1768,188022796754963),(1769,285878490688016073626736040033316445072090396727754756),(1770,1144051206630735931),(1771,1117019159948812395),(1772,1751954682080706564),(1773,196271215050812),(1774,1715924790651093024),(1775,1117005968963780754),(1776,1067454278904684692),(1777,13624737991),(1778,927840490963058740),(1779,572025879401340950),(1780,208915598368813),(1781,34897589212001704645165698500718249831840373325828),(1782,1603350193733214249),(1783,118479416146543790858043398),(1784,83571206127640),(1785,1896077572711030825),(1786,22818824212),(1787,1715923141249425482),(1788,27717787670),(1789,1004406083547381919),(1790,186925365960777),(1791,1878069770264698933),(1792,229256563753010),(1793,8560262138234951237701),(1794,1062978718233223331),(1795,589316889317888796777419940003),(1796,68311466874590560183525487),(1797,1585336894333091872),(1798,1148547113099509926),(1799,121506236637330),(1800,463922443363737653),(1801,1139515171880190122),(1802,1148557005751206058),(1803,188185324230183448801647394820),(1804,188022797033503),(1805,208915598770253),(1806,115463853326510728799469599),(1807,589329282504743889796995547298),(1808,8301890620464873996441),(1809,1630372891680661546),(1810,102266259726501),(1811,69520023853916902279889046),(1812,96217469214866),(1813,1148550411768807614),(1814,584378731273521082861757259978),(1815,210015244632155),(1816,995399983804268701),(1817,73752260351253334273065112),(1818,15533743830464899809305),(1819,1040442028197167250),(1820,23891640325),(1821,8560329705973458952358),(1822,4650225346454036132294450151119633031211565060),(1823,981873240057274514),(1824,130306960498860),(1825,76775645059173299799933110),(1826,3137883),(1827,229255489667109),(1828,8117553783565672751252),(1829,7870515798429806254981881165643780),(1830,1121523315305259177),(1831,1603372185442721895),(1832,107212853936277),(1833,886441843551791801869598670889),(1834,103915929772194),(1835,6936818045462571794589),(1836,65288783480752204265234568),(1837,1044962122311188519),(1838,1860056472676450383),(1839,14093884491595489140783),(1840,57430913249739798144680103),(1841,572011034853228594),(1842,2924887),(1843,563009333962219593),(1844,4169459615997574783049),(1845,4612194984016065863753),(1846,8117553796212875288723),(1847,7010591510958326489251),(1848,15235383493),(1849,1711436585461702753),(1850,208915598770267),(1851,563012082405703748),(1852,208915598639181),(1853,195721459228708),(1854,8080520683831013228691),(1855,1139544861982818495),(1856,126459072594119),(1857,12986944728738600050713),(1858,73751264213560904868102295),(1859,8670969634721743126723),(1860,1720444884227645487),(1861,1099002568590778546),(1862,1121500773102297111),(1863,9187577554574280941721),(1864,208915598376989),(1865,188574633656412),(1866,1720563082667474975),(1867,837759151493054619),(1868,1540300898462031945),(1869,70124486750212318741995656),(1870,117269973957713831009583108),(1871,94569275646117),(1872,940942033257674580739329335403),(1873,559603305986690145413538037923),(1874,572025879401340998),(1875,8781713157805590405283),(1876,846777897163456533),(1877,94569476980901),(1878,188026622582875),(1879,188574767783998),(1880,4685909895567825682454),(1881,12987079853770187432016),(1882,9002839869819445551125),(1883,11437553315291949621286),(1884,188022998556742),(1885,12618716999269472804886),(1886,1116993324109840424),(1887,8781690634858308944030),(1888,1035941175671111782),(1889,8855509136350269907053),(1890,8560262138234951712904),(1891,70126184012813181226860680),(1892,1135020367473262716),(1893,9298167941526634250437),(1894,131956429430987),(1895,1135030266232447132),(1896,76171182081805395611500753),(1897,7010609527555859275939),(1898,123159933067357),(1899,563012082741248068),(1900,71939794188730202729169068),(1901,1080966173539803194),(1902,1135030266232406189),(1903,67103463608383188885553298),(1904,563009333626634290),(1905,563012082405744690),(1906,8855247873140889280564),(1907,837769598329061427),(1908,1053963822665654466),(1909,71335294344902343740719266),(1910,1121500773102272678),(1911,25569247302),(1912,873787398823288983),(1913,4685968447312394436646),(1914,112712022794402),(1915,108313976283283),(1916,1076460377775333538),(1917,574474001000288147571924598946),(1918,8781695141206715383966),(1919,9408884439712907468966),(1920,1085494517682479270),(1921,74055377407511161772409019),(1922,138555176222832),(1923,269893900405549592242462785540),(1924,860282098304696475),(1925,7010609527555859259555),(1926,9408879925118163730598),(1927,139101912670395),(1928,13691756731),(1929,1148531167496265886),(1930,115758705998244549784739899),(1931,73751411801025943633731747),(1932,1035948324979753062),(1933,8781708641010212880551),(1934,71032583247640519694049452),(1935,8892380085606885441700),(1936,8523224525002509721750),(1937,73752002096836302339408025),(1938,102816619372694),(1939,71939794188730202393526444),(1940,1080961229026295973),(1941,71939646596776409353871518),(1942,1878069771338784859),(1943,92370051023005),(1944,4949363559935925738530310989193362),(1945,127008827957394),(1946,589327771199949475862355165379),(1947,1040435979809628329),(1948,7342702750563246543845719276347490),(1949,584378731273516566066379456674),(1950,1085498917339250839),(1951,1076489519061254295),(1952,113262516953269),(1953,1144027566728003710),(1954,574474002033256276653447127206),(1955,8892371099299022782633),(1956,846779546565230746),(1957,1040432131183288470),(1958,72241878051680066983215262),(1959,8781713157805590667459),(1960,9408668240539762811033),(1961,6789190041979778793608),(1962,14020088508102268641333),(1963,855784545655660694),(1964,873798945037607058),(1965,37782916638932699019886618),(1966,8560226110537645736072),(1967,1022418282630906004),(1968,574472490285780533497394913416),(1969,8892371076208338976904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474167,get4 s2474167 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474167 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x684309818501f9 0x6162ad8e8681fb 0x68652e85b1147d 0x3a1e35e86271561) (w 0x3d960c880a901e1 0x3412498c3d71261 0x1ac2682c06509aa 0x217c4584f678a12)) (q (w 0x382670486f70de2 0x14da7b4c3df00c9 0x11a423384ff092e 0x285c47589d49ed7) (w 0x19940e74f6d90a6 0x1d441d287869edf 0x11a27b8c59d0b42 0x31c27b9cf71099a))) (q (q (w 0x37244ec4f758b72 0x2bd45d68df113a2 0x31c45314df19eda 0x29a45288f6d8b72) (w 0x2abc3c88cee9eef 0x3de644a889b15de 0x29ac5398dc914c9 0x3df62dc8a509ef7)) (q (w 0x33143c84f7f8ac6 0xcf41c180cc9f03 0x1d8c3ad4f83866e 0x176c7bb8f7a9f0b) (w 0xffc08c8df09f0f 0x33c10484250842 0x3e1c3b983db0f0e 0x168c2ed85f9074a)))) (q (q (q (w 0x381400983ef0b3a 0x231c5808f7e9f0f 0x3e2465e86509f13 0x73c0e8896b14de) (w 0x3dac1d685d70cc6 0x13fc1888f730b42 0x12b47c387551c0a 0x119c23480610952)) (q (w 0x11442028b8f002e 0xfbc7bc8f7e92d7 0xf543c34f739ef6 0x176c2fc8f731f13) (w 0x12b47c3875112d6 0x119c0308e050952 0x5c2288469171e 0x1bc4663496b880a))) (q (q (w 0x3dce5b58648998f 0x179c5284f878f22 0x38142eb85369f17 0x3e3e0fc8a549f1b) (w 0x3e3a7bbcf7714dd 0xffc1114f919b96 0x3e3a7c9c1cf0447 0xfbc7bccf791f0e)) (q (w 0x3e565da85db197a 0x19247cbcb6b1789 0x29cc5328a530d7a 0x3e543d98f9994d6) (w 0x19ec7c685f9176a 0x119c27f8e05092e 0x5c2288469171e 0x28d24b5c96b080a))))) (q (q (q (q (w 0x29827caca5908ee 0x3e6e5368a590faa 0x294c52e88cf16f1 0x1d6a7ceca7314ca) (w 0x179c5274f9f8c76 0xff450d4fa194da 0x26444f88a5f140e 0x179c5254fa3937a)) (q (w 0x294a7d3c3471f4b 0xc927d4ca730bce 0x2864502832585e2 0x26344dc8a5d13de) (w 0x29847ca8b509f57 0x2d4665e8a6d14b2 0x297c6778a8f1935 0x2a3e52a8a3b14ce))) (q (q (w 0x372a64dc385066d 0x32f45a88a8f1ee6 0x3e745354fad976a 0xe1478b4f9d9472) (w 0xcf446880cc9e2f 0x3ec63958a629f5f 0x3ece3c889151186 0x3eba7dacfab14e2)) (q (w 0x1e1c1ff8fb517d2 0xc441c8801307de 0x29c47d98a6e97d3 0x88c0e781f307b6) (w 0x176c2ff8be90e9e 0x168c2ce83ad074a 0x3814188807b07de 0x17fc38c8f6a8447)))) (q (q (q (w 0x2e3c3a08f6a97d3 0x3e4a7b5c01712d6 0x3ed21d1c3110746 0xe8c3c38faf07fe) (w 0xe4403d801307de 0xeda1d1c5db0622 0xe8c0f981c5079e 0x1d445f48f6b0b2e)) (q (w 0x19dc34282230eaa 0x119c03080631c0a 0x5c2288469171e 0x3dfa111c96b0622) (w 0xe8e3c889151132 0x88c7b5c68108cd 0x298a111c96b002e 0x2dac395496b9bae))) (q (q (w 0x298c52d8a6f121a 0x298c6758a6e9baf 0x27fc0ee89e89eff 0x2ed47c9c64d0e56) (w 0x29c27dac8c31f67 0x34143db8dd79bae 0x16842d185350eaa 0xfbc228867717d2)) (q (w 0x18c0308467171e 0x17fc2d04d0588d2 0x3b6473f8f769f6f 0x168c2fc85350ea2) (w 0x18c2288d050b42 0x5c23480610282 0x88c03c8b8f0026 0x3e6465e8f789a0b)))))) (q (q (q (q (q (w 0x14d476c8bb50f66 0x19ec2d085db0bf2 0x5047db8d050d02 0x2e3c233806100c6) (w 0x4c1f7845108d2 0x88e1118079002e 0xf84682c36b066d 0x3de61f387869cff)) (q (w 0x2cd27dccbb314c9 0x32f43244b3585e6 0x3eec7dc8a6a9f77 0x3eee0228a289f73) (w 0x28927dec1650281 0x3f065108fbf868e 0x3eec7e1c0451456 0x66c0c985a09f77))) (q (q (w 0x3f1e00b84669f8b 0x29cc5338d6114a9 0x2abc57789091b96 0x375a7e4c64d117e) (w 0x1e427e5c7b907de 0x1efc7e54b6796ce 0x1ac47898d0b0c12 0x3c0a082cd0b42)) (q (w 0x2e3c7e280610026 0x125c00b845108d2 0x280a789c2231f8e 0xb143594fc7809a) (w 0x1bdc7d24fcb859a 0x3f363c8878f1f42 0x2e3c03088750b39 0x4c789875508d2)))) (q (q (q (w 0x2b5434b4f13802e 0x286c67781fd117e 0x29cc52f8a6714da 0x10040074fcf93e2) (w 0x3f4e2d0813d1fa3 0x32f453286bd14d5 0x24544618fb89fab 0x2ed47e78fb98f22)) (q (w 0x3f427ecc5db1faf 0x88c5c78fd30336 0x105c00742239e26 0x9bc0e74f13882a) (w 0x2d9e5b38a709fa7 0x298c3c88b6b1cf5 0x11042334fdb94e2 0x13fc2354fdd892e))) (q (q (w 0x544b644a7894e 0x29ca7efc46708d6 0xd1c5344fe199de 0x33dc7338a549fc7) (w 0x3f9651d8a7314be 0x29aa7f3ccbd0eed 0x3e827f4ca651762 0x3fae5da8f991f4e)) (q (w 0x3ee65da8fb91fc9 0x3fb62ad855d00e5 0x1e6c7f7c7c10c11 0x29c27f8c07700f6) (w 0xfbc22886231f0e 0x3ef60518fbc9f0f 0xb347ee8f870ce5 0x11447bd8cbd0592))))) (q (q (q (q (w 0x176c1f784511bae 0x3f5e3438fd69f0f 0x101c7c38ff38cf6 0xfbc2288ff1081a) (w 0x168c7ef859d0bb6 0x1dc5c782231fda 0x298c5d88a689f0f 0x29c43c889151186)) (q (w 0x18227f8cbb51763 0x16747c3840d0f72 0x88c03d80771fda 0x35845284f87971e) (w 0x244c5898a6314de 0x176c2fc8a710f22 0x29543138baa9feb 0x299c51d8a7314da))) (q (q (w 0x29943138f989757 0x3fe61b589269fef 0x44006896d08d1 0x16e457e872a92db) (w 0x17ec4cd88f30ce6 0x2d2476487550f3a 0x168c2d08011001a 0x157403a4ffb9f6e)) (q (w 0x17fc2ce8ffd8ab6 0x11444b68ffa9fff 0xd6a7fdcb8f1ffe 0x157401c803b0842) (w 0x2e3c2d187590ab6 0x1d7c1818926a003 0x19ec3438ff71f86 0x17e47fa83770d02)))) (q (q (q (w 0x3ef44b68ffd0b3a 0x3fec20e90011fbe 0x3f147ee83ef08a2 0x1e6c2d04ffb971e) (w 0x2e3c7e28fff12da 0x288c7438a24a007 0xfbc5d880450e96 0x401618185b69d0f)) (q (w 0xfbc743867f1fe1 0x108480287b31d0f 0x1ee42ce85db0f6e 0x3f7c7de896d1ffa) (w 0x3fec801841d2002 0x3f1411184511f0e 0x1d943ad4f87971e 0x3fc62008f869fbf))) (q (q (w 0x213c76081fd0d2d 0x1a0433d86870032 0x33a445f8ad51bbe 0x3b2423388f30d8a) (w 0x3ffc4ce8011001a 0x2e3c7e284510826 0x16742ad88f68827 0x377a674cb8f0a42)) (q (w 0x33a47fa8ddf801a 0x104c5c78fc507de 0x168c1d58fde99d3 0x1a04233855b088a) (w 0x3e1c7f88ce9171e 0x35447a4ffb8446 0x156c06ac46711f6 0x40065c785210b3a))))))) (q (q (q (q (q (q (w 0x119a801c9130f21 0x3fce2ed84511fe6 0x3ee270fc67d1c3d 0x17e429a8e1f1fae) (w 0xffc7f98011088a 0x33a47fd90010bb6 0x88c1f784510826 0x3e1c5c78fc51fba)) (q (w 0x4fc55d44139fe2 0x157455d4ce98b46 0x16027ebcb8f19d2 0x3d946f881130952) (w 0x1d4410485a3197e 0x10843dc84250f0e 0xfbc22883ff07aa 0x1e6c2ed83db0ee6))) (q (q (w 0x3e1c5c784131ee2 0x3f5c2ad85a28413 0x1ec43b28787074a 0x104c7b8879b0412) (w 0x8261118b8f1f0e 0x289a1d2c3830671 0x25bc5004413808a 0x230c7bf4765944a)) (q (w 0x32fe5388791122a 0x280a5b3c1d116cd 0x298c5378a691eaa 0x179c6e44df1944e) (w 0x3d565118a1f144a 0x29b27b8c3030675 0x1822547ca73151e 0x110c03a4f7f80f6)))) (q (q (q (w 0x2fcc4e34f879916 0x299c35f8a6c9faf 0x27bc0268a049fe3 0x16827f9ca2914e6) (w 0xdac27c8f711f7a 0x36ec5034ffb9cfe 0x29c47e389ec9b77 0x1cbc75f4fc7944e)) (q (w 0x288472989dea003 0x394e1798f5a93bf 0x29b452f8e6b14a9 0x39ae5338a731476) (w 0x286452e8d6913dd 0x15747364f5b94ca 0x401e006852d1cdb 0x3e1e2908f870b39))) (q (q (w 0x347e1668d1f1db1 0x11a43aa80631dd5 0x2e3c4b680110b46 0x39c40318ed8a013) (w 0x3ff42ce8d030a6a 0x2e3c7e28d1f2012 0x29bc7f18a5a9db3 0x88c76c4fe394e2)) (q (w 0x33840064ed98412 0xeb435b4ce18aba 0x402e2ce85a10eaa 0x40361668a7900e5) (w 0x1ad43aa83ad0b45 0x19ec398500f8d62 0x1d447b90118d02 0x1e7429a801108ce))))) (q (q (q (q (w 0x39b4805900d201e 0x8241118b8f1f8a 0x3e8c53642099db2 0x5a40c981408447) (w 0x2c4c3ba8fe89db3 0x10340084fa39182 0x156c2d2819b0bfe 0x2e5a805c0151db2)) (q (w 0x40367ea8b97976a 0x3b64807c55b0b49 0x8245c78555002a 0x66c30d8608a027) (w 0x40347fb501580f6 0x3fd42fc86810cf6 0x404c0cd90150022 0x169c1f784512016))) (q (q (w 0x14142358555171e 0x1c18a500b8412 0x74464143158f0a 0x19cc5da83150546) (w 0x106c5a482c5057e 0x169c3ce85ff0022 0x2a8c2ad8017002a 0x2d9c15143158336)) (q (w 0xafc16283ef07ce 0xb341648673176a 0x30ea15fcaa30bb6 0x10743db8e870ec2) (w 0x176c2e3855b057e 0x16943d983150336 0x542ad8ed92016 0x3f742aa8e7108d6)))) (q (q (q (w 0x8242828451171e 0x29bc73b8a68857f 0x64c64585a4862b 0x3f547d1441b80f2) (w 0x1e7603d841c8f0b 0x11aa5b3c3e10671 0xc0c7fc4c3b8a0a 0x3a1e2f38c229907)) (q (w 0xc5276ccb7114d9 0x427d1ca5b0c4a 0x155473880171a06 0x163c68f819b0a0a) (w 0xafe15f82092026 0x39fa681c5350021 0x3644e34d1f8606 0x3fe61b68f709cff))) (q (q (w 0x29c23cec0790f39 0x402e4808aef0f1e 0x158c31682f31139 0x289c5318a5b1406) (w 0xcdc1b780cca01b 0x1cc6ef5013867a 0x40662e48064a02f 0x1c280dc0451455)) (q (w 0x40763ad86070612 0xcdc19a83090199 0x408668f8fc6a03f 0x163c35885350e61) (w 0x1adc26d8730a047 0x3f2c13690258d66 0x40a62aa8208a04f 0x275a815cbb50629)))))) (q (q (q (q (q (w 0x23ae5028a1911d6 0x106a816c31103dd 0x1c6429b441b8336 0x105420b80110bfe) (w 0x3fd480a80108e33 0x427fac19b07de 0x3fd47e58a790e22 0x1c6410484450336)) (q (w 0x40a42218441094e 0x14dc0084ff5857e 0xeb454a8dd6a02b 0xfbc2288ff50b4a) (w 0x110425387190ab6 0x19dc15f90290886 0x1edc104850508d6 0x3fd613686b68e33))) (q (q (w 0xc525c8cfd51721 0x29a218aca630c4e 0x2ece57e8a631766 0x1c64817c5a708a2) (w 0x66c68147198412 0x3f2c53c83ad0b4a 0x1114221855b0d6e 0xafc81487191a07)) (q (w 0x104418589248e33 0x40b6182902c924b 0x5cc2d289251fb1 0xfbc5518065026e) (w 0x1e144668f5a924b 0x3f3c7ea8bb5172e 0x3f662fc8536972f 0x1ecc5cb50318022)))) (q (q (q (w 0x156c20285a718da 0x40c42088b96a067 0x17c819875d0bb2 0x19ec20285d7124a) (w 0x11ac25386810d0e 0x82428285a708a2 0x110422180170e32 0x340c2ad841b088a)) (q (w 0xce2104c2bf2052 0x1c0453042bf8702 0x1bc452b441194b2 0x502208c4110dee) (w 0x774502441b801a 0x285c1f88dd68e33 0x9ec1674925944e 0x284c6888ce684f7))) (q (q (w 0x33ae6758a22972f 0x299450c87011511 0x2e82681ca2914ba 0x299c5398fe114f6) (w 0x375e3e08eca9a23 0x33ae5cb83f119d5 0x40a651483f11431 0x104a818c92514e1)) (q (w 0x8841ae903386d6 0x654009860900f6 0x168c0308cf1132e 0x40d62aa8469171e) (w 0x1a1481a84512061 0x1eac10484670cee 0x8741af4dd79bae 0x32dc5b58ce6a06b))))) (q (q (q (q (w 0x298c5378a170d8a 0x1f046eb5037944e 0x40e65c7859c9baf 0x40ee3ad865f06bd) (w 0x168c057c0af19e1 0x3ef60ca8fbca07b 0x265c304807b1b11 0x33c40568013032a)) (q (w 0x2e3c2d1846900c2 0xfc442c4d898aaa 0x285c52d8c9106c6 0x26244da8a2713da) (w 0x1d6c3b08a0312aa 0x176c1048d8914e2 0x2b43d58bb50d0a 0x184678867717fe))) (q (q (w 0x119c2348b8f0b46 0x1ed46eb85552072 0x2c2449240ad9bae 0x6243108a710826) (w 0x1ed62d08141132e 0x298c53786c50f8d 0xd641ab83530166 0x2ed455d84132066)) (q (w 0xe410b851086a7 0xd4a42cc35906ae 0x1843da90310f82 0xd5c1b7898e86a7) (w 0xd4a3dac75906be 0x12a433b86850f6e 0x11a423384a7171e 0x1d443ac855d0aaa)))) (q (q (q (w 0x82422887ab015a 0xd4e6488ee6815b 0x3002492c2091c55 0x263e05d868f0e1e) (w 0x32462ce8fbd0b45 0x4ec1af81c900e1 0x1ec7f74d898322 0x1ac435a863f04ee)) (q (w 0x11a45c780630b3a 0x40226ebc0ad0f56 0x375c3898711001e 0xf041cf4dd7815a) (w 0x1ad47bf82769dcf 0x375c5c7828a9f7b 0x179c5074dd78aaa 0x2e3c4c94fef9512))) (q (q (w 0x2b60568dd70eaa 0x2e3c2ce85fb1eed 0x402622885551baf 0x1147aa5033815a) (w 0x410681b8a70a07f 0x176c4cb8c652076 0x1842ce85a30516 0x11442aa8469171e)) (q (w 0x14bc645503b8d16 0x824819903aa087 0x19fc8155033815a 0x11962d3850508ca) (w 0x29c42088f730f19 0x19fc81e859c9ee7 0x11a42338b8f00c2 0x40ee4db89faa057)))))))) (q (q (q (q (q (q (q (w 0x28525b5cb6b19d5 0x11948154ceb868e 0x119605684512066 0x16726ebc4511bad) (w 0x283a815c79f2086 0x32fc2dc83f11612 0x29c47bd8f551766 0x40dc3a99034997f)) (q (w 0x29c465f85f90836 0x168c14589970bb6 0x2e3c3b180610b3a 0x8246eb845108d2) (w 0x40ce056868b08ca 0x32fa81ac5552071 0x1d8c03085a3132e 0x15542288469171e))) (q (q (w 0x40f653d89b6997f 0x402481a85db197d 0x2ec45b5878c997f 0x29c46218bb50822) (w 0x119c3b1896d0cfe 0x322c2d184511ef6 0x176c65f85fd0bf2 0x15548199009206a)) (q (w 0x1196056820908ca 0x5040c486211eed 0x1ed481b496d8b42 0x8645388d0d03e6) (w 0x17e48008fed1a16 0x176c7bb85fb0bfa 0x1d643aa868b12da 0x6240a0496d8aba)))) (q (q (q (w 0x3dca5b5c5a10c42 0x3ddc5b585db0bf6 0x12a44b6867f176a 0x2e3c7ee806100c6) (w 0x15542348467094e 0x11447ea84650aba 0x3baa232c0ad0412 0x18c35b828b04e2)) (q (w 0x33442aa8469171e 0xb0c75f496d8c6e 0x18043cb8e0d0d66 0x32fe37c863719a2) (w 0x1c27acc30f1eb1 0x30cc5004f738276 0x6ac46b5009944a 0x29442dc8fa2a067))) (q (q (w 0x2eb44eb4fa394de 0x11447d15035940a 0x4116232896d015a 0x33c40098cb51f79) (w 0x18403185a30516 0x3ef62aa8469171e 0x3b04007802b1e85 0x235a015c00d1d92)) (q (w 0x32dc5085047835a 0x32dc51250499442 0x412e82486f7142a 0x41362aa85fb2071) (w 0x1192827c2c30ce5 0xb1c35b505192da 0x41447f150538d62 0x41160569045209a))))) (q (q (q (q (w 0x50413885350b41 0x285c1f883a2a09b 0x29c45138a6f1f16 0x1ed46c485a08747) (w 0x1c7433f8fc70746 0xdf419d43a38eb2 0x36262dc8a4a8f6b 0x2daa1d1c3a31f45)) (q (w 0x41341d18b6b8bfa 0x1ac435b8eeb0392 0x2e3c03080630952 0x15542348467094e) (w 0x119482287550aba 0xe8e056820908a2 0x1d8420944658f46 0xf9481f4fa38eb6))) (q (q (w 0x3e8a81fc78714e2 0x168c632903f0e9e 0x119c5c780610cfe 0x1554056845108d2) (w 0x28527d1c4650746 0x296a822ca131b92 0xfc46039045128e 0x10443c68f55122a)) (q (w 0x251e5da8a711762 0x168c63289970f46 0x3e8c2348b8f00c2 0x176c056820908a2) (w 0x3d561d185552072 0xfc45118dc91449 0x2ec65388bb1208a 0x3d561d187b91ea9)))) (q (q (q (w 0x1e8c7de496d92da 0x3e8e2aa8b8f0b3a 0x3e8a828c0a10071 0x3d541d180ad12da) (w 0x3d567eb8a0892db 0x3e8e50d8bf313b1 0x25b64b687b90745 0xa2c64584d508d1)) (q (w 0x25b62aa896d00f2 0x3f5e75f8d0b12d1 0x2ec282ac2f9142d 0x235c6b1867f176a) (w 0x109c216903f019e 0x2b4228846507ca 0x119c25487510f0e 0x1840a085a10bb6))) (q (q (w 0x2e3c2aa855d08d2 0xe8c3dc83a312da 0x1adc8268eea9763 0x1d542aa8bb10d62) (w 0x18c0308b8f0aba 0x251a5d8c96d08d2 0x358c53880ed1f16 0x33c08c903f0cfe)) (q (w 0x1d641f28427085a 0x11443d187510f0e 0x2dac25680ad0412 0x18423384a91762) (w 0x15742538b8f08d2 0x3b61d1855512da 0x104a412c82503c1 0x119439883e50cfe)))))) (q (q (q (q (q (w 0x1dc5b580ed0d62 0x1842548bb100f2 0x11a423384a7171e 0x1d543a8855d0f0e) (w 0x2b41d1855512da 0x3b62ff9016815b 0x3fb21d1cd4d1349 0x3222232c7591a1a)) (q (w 0x1804492494785f2 0x25b60fc89fa924b 0x11dc0fc8af7091d 0xac4131448f8a8e) (w 0x2732158c39f073a 0x168257bc9fb175a 0x322a5b5c79f2086 0x2ec62cf85a30bfe))) (q (q (w 0x322e181836d066d 0x24ba0bec4db02f9 0xa8a80bc0390076 0x40fe13382e185c2) (w 0x2892716c4db1c59 0x412c3c6504397ca 0x41360c885a0a097 0x413282bcf8b14e1)) (q (w 0x16e450f504d8332 0x3e9482450599452 0x288c11a89fea0b7 0x289411a8a00a0bb) (w 0x33d48218a22a0bf 0x410e35f873899eb 0x41865e0851106b9 0x418e53281f91499)))) (q (q (q (w 0x296c5318c41146d 0x3d6c6048d029883 0x3d6e07385109a07 0x29ac5298c4b1471) (w 0xa2c6324c4b94ba 0x332632c7590b46 0x419619e8337070e 0x293a6c4cd8914b9)) (q (w 0x2892833ca6b0b72 0x28a450f8a21091e 0x1ea4056448f943a 0x1d6c0e38926a0d3) (w 0x41ae18183711ee2 0x45a836c67b08cd 0xe042168e59209a 0x414c7168c26a0df))) (q (q (w 0x41c63df80ac984f 0x230c5778dcb1fc1 0x3e6c7f389071202 0x32d41dd86b11fee) (w 0x3a7c7fd83370bb6 0xc0c4ad904d03ea 0x1d7c5c78451163a 0x18944dd4dcb8702)) (q (w 0x297c5368a551377 0x41bc5ad4fe194e6 0x414c35b855d1c4a 0x3fee1c0875f184e) (w 0x2bbc5cb8a8913bd 0x241c48088c3180e 0x3f5468184110eee 0x28524efc3bb1ff6))))) (q (q (q (q (w 0x3fac5588fc905f2 0x3fdc7e08bb51faa 0x7440f681c50d6e 0x1d7c63289df066e) (w 0x2e3c6e583811fc2 0x277e228806300c2 0x16742d18fbd015d 0x1d7c83889df0eaa)) (q (w 0x2e3c2aa90690412 0x12b4254846900c2 0x119c33d86870d02 0x41c47dd40af815a) (w 0x1a04343867b015e 0x2be83480ad08ce 0x339a4efc21d06ad 0x1c40154d039186))) (q (q (w 0x3eb26e5c07300ea 0x2a3c7ce8b511f4e 0x3e7603d8b58951f 0x2ba7d3d04d01d5) (w 0x1cc2056c0ad0f66 0x1d4057c6b120a6 0xf3c7d74fad9c0a 0x18040074faf860a)) (q (w 0x3f5c23290009f7b 0x3f267e9800e9f83 0x9bc5b58fb71f79 0x82c0154fb78752) (w 0x17f42d04fbd9f92 0x1d3c7d74fd3827a 0x7942eb8fd91f7a 0x1a2c3d68dcb1c0a)))) (q (q (q (w 0x3f742538e6d060a 0x3f4c234806107b6 0x3ef63e080ad171e 0x3f8647b8e051eed) (w 0xf6c5c78e6d08a2 0x29ba7f5cfbd015a 0x3df63268afd1efa 0x3c7fdc26f1999)) (q (w 0x23dc1828be9124a 0x2b45c78e6d1fd6 0x33145e149258412 0x29bc5318a510e02) (w 0x3df40108a5b136a 0x38145da873314e2 0xf6c2288e6d11ee 0x2a96552872a97d3))) (q (q (w 0x3ef47f5892517d1 0x23da492c0ad171e 0x2e3c7368be99c0a 0x17e466d4fbd815a) (w 0x72c0e28fc91f5e 0xec47e98e6d0c76 0x9e266dc305079e 0xf3c1d88cdb00e6)) (q (w 0x2e3c73683051f7a 0x18c03080ad0412 0x19ca66dc92508d2 0x4f439783b90392) (w 0x3ebe31d807900ee 0x249433b8cdb1fc1 0x2e3c73683db08a2 0xaa492c467015a))))))) (q (q (q (q (q (q (w 0x38142eb8fd91ff6 0xc143d38fd31b96 0x23e266dce6d07b6 0x22c400c88fb1376) (w 0x4f43008b6a9377 0xec40e2906496d7 0x26ec1e7875f060a 0x2494340867b19b6)) (q (w 0x119c2538fdd00c2 0x39b41ed845108d2 0xf6e0568209171e 0x2496007820b1f91) (w 0x43e19e810f066d 0xee21edc55507b5 0xf447854cdb84ea 0x1d643aa89249f7b))) (q (q (w 0x165c331879e924b 0x1d547db83b9039e 0x3c347e44fb78eb2 0x1d545b58fb70396) (w 0xea42d04b6b8eb2 0x1d543318535039e 0xea47b74f0d8eb2 0x1d643aa85a10a6e)) (q (w 0x1bc45394f0d9e1a 0x2043f94f6f94d6 0x23ec7b680188103 0x32fc3d68b6b11f2) (w 0x1574056820908a2 0x7cc33b8fdd171e 0x11a403184670cfe 0x1c48004b6b87b6)))) (q (q (q (w 0x36ba7b6c07300ea 0x298c4a78daf85e2 0x10bc1d889ed1406 0x3ddc2fc86211e1a) (w 0x29a47b68faf1f82 0x2fa42ae87590eaa 0x2b4104845116d6 0x3f745c784a70aba)) (q (w 0x19fc0f986770952 0x11a403183db08ce 0x10be3a880ad1f12 0x2fa422887ad1eed) (w 0xb3a5b5cb8f0aba 0x2494137820b0492 0x3ddc7e98fd90056 0x2dac6e58fad0bae))) (q (q (w 0x2b410484510d16 0x2e3c253855d0eaa 0x27ba492c42f1fba 0xc6455247198e32) (w 0x2c2c580906312da 0x1c647d988bf118e 0x1f045da8b6b9efa 0xf6c233868508a2)) (q (w 0x24944c9842f124a 0xb3a217cb8f0eaa 0x3e242174925847e 0x3f22217c751015a) (w 0xecc0e585971f1a 0x10ba5f4c7590eaa 0x1efc2174f0d8f52 0x2e5c178896c9f1b))))) (q (q (q (q (w 0x230c44c87fb06b2 0x1ddc08c890701d6 0x1d645f483bb085a 0x308208ccbb50aba) (w 0x3f3c3bb896d8822 0x16841ac83bb0bb6 0x46409e904d0766 0x1d6405682090eda)) (q (w 0x12a47ee8b8f094e 0x7cc03080cf095a 0xf6c23480630d0e 0x15748368dcb1faa) (w 0x1a047868f8d1fee 0x1ecc228842f08ce 0xff41924119885e 0x64457835f133a))) (q (q (w 0x229c03a80711e32 0x237401d8039005a 0x1a1c08c8e0520a6 0x41b42338b8f0d02) (w 0x1d543ac855d085e 0xe441ed820908a2 0xc440764119815a 0xc447b640ed8eb6)) (q (w 0x3f243318fd6864b 0x3b21fec8f70c76 0x17fc1fe87570ea6 0x23cc6e488f481db) (w 0x86400743fd8032 0x72a217c63b1f92 0x14d47bb867307aa 0x10ba256c63b0bf2)))) (q (q (q (w 0xff4256842f8622 0x16740f985db01da 0x18c33f8e6d0516 0x11a42338b8f1fba) (w 0x2b41ed820908a2 0x14d433940ed8232 0x1bc458f43fd8a62 0x19dc23344ad97ca)) (q (w 0x125c24340ed81da 0x23766688209197e 0x2e5e47b8b8f1cd9 0x16745f4c4f908d1) (w 0x2e5c0564cbf8232 0x19dc33c898e972f 0x3c3609e83b8931f 0x2e5c1888275001e))) (q (q (w 0x8240768cd10036 0x4dc03240ed815a 0x2e5e2ce859f09f2 0x176c620cc4114e1) (w 0x3e3673688f69e33 0x4640568f871b02 0x9bc70a8dd69f5b 0x82481585ff001e)) (q (w 0x2ec409e8fad0622 0x2ec63d580ad0232 0xc4470acfbd172d 0x3ece208878c9f5f) (w 0x24044618aef19de 0x17e47bb4cef920e 0xeec1d8826f001e 0x11447bd8cef1fce)))))) (q (q (q (q (q (w 0xa2c1ea85db0622 0x3eb45d88faf1b02 0x2b408c820901da 0x298c1788adc9ef7) (w 0x2cc48228a5b1406 0x176c7bd81cb14e2 0xf6c10484511f5e 0x2b47d683110232)) (q (w 0x3dee076868b1762 0xc4408c82091c29 0x298a70ac0ad1f5a 0x2ed47be8719154a) (w 0x1c6622883bb0f82 0x3f245b5c5f916d5 0xec40e581eb039a 0x2ed410484510e32))) (q (q (w 0x3dec0768fad0622 0x46470a8d810516 0x29ca0f5c3db015a 0x310238cca67154a) (w 0x3b45d881eb0d0a 0x7ae70a85db1ef6 0x7ae0f587b71ef5 0xc4c09f8937200d)) (q (w 0xc4466d4aa58c02 0x168c1d486b69763 0x310618988f68753 0xecc18987c11575) (w 0x8243d58f8d0b32 0x23da66dccbf015a 0xc446574e15827e 0x2b41048cdb195f)))) (q (q (q (w 0xf4c0324cdb83d6 0x166462083b904da 0xf4e1d484f90752 0x3e343ab859918cd) (w 0x2ec21e9c3d31883 0xf4a633ce050b32 0x7ac65f8c670232 0xf4e66d8209015a)) (q (w 0x2fa405787970d61 0x7ac65f81191c5a 0x319c62080ed07a6 0x82405681eb197e) (w 0x372a0f5c7bd01db 0x2ec1d9867b0626 0x39b406a43d38b32 0x32bc07683d301ab))) (q (q (w 0xf4e0f58209015a 0x1e9c46e8aa51375 0x32bc076845107a6 0xf4e0f58209015a) (w 0x2ea3cbc75d0f0d 0x9b45b987a92022 0x167478e807300ea 0x32bc3cb83d30a42)) (q (w 0x3b408c80ad0412 0xea431b8dca8177 0x319c08c8b8f1cda 0x19221d4c209015a) (w 0x23ec31286cf1bb6 0x237455288b10032 0x2ec1dd84510752 0x8240568c6703d6))))) (q (q (q (q (w 0x1ec427c8ce88753 0xf7c1ee80650f42 0x2b41048c670752 0x32fc05d80ed0232) (w 0x3566c080d48177 0x231c5778b011f21 0x1dd48338f93117e 0x2ed43438f9919de)) (q (w 0x17e43398fd5151e 0x73400785310a6a 0xc440e583b104de 0x176c2288f6b01aa) (w 0x6206acd810516 0x23ec47c87a51eea 0x3b4c00741cd91e6 0x1e9c2ff81cd0622))) (q (q (w 0x3604736828b01aa 0xc4478540d588a2 0x1e5c06a8f87172e 0x46405683db0412) (w 0x3fa206ac0bb01da 0x244c4618b131fce 0x1c64208878d122a 0x11440f581cd976a)) (q (w 0x2ec1dd906d0bb6 0x3b43d480ed01aa 0x10444678b768177 0x299c5198a4d14c2) (w 0x1ecc05d40d594ae 0x2ee08c903901da 0x419c50a8c5313a5 0x414c00840ed9402)))) (q (q (q (w 0x4662ad828b1c5a 0x3c7c1328b6b0021 0x1a3c0f7846300ca 0x7ae5da801708a2) (w 0xea613289250545 0x7ae0f586851e31 0x1c0445f88d50d41 0x298c52d872b0d8a)) (q (w 0x95c5da845114de 0x7ac53883050762 0x118c78c41eb8412 0x7ae09b81eb1e22) (w 0x34d435285411091 0x231c46188d51176 0x1b143138d83117e 0x298c51b89ed14a2))) (q (q (w 0x25544da8a0314de 0x994008850d0bf2 0x19413f82a304ae 0x176c21a84510b0e) (w 0x1e320f7c01703de 0xf2457787e30e0a 0x301445f83f9078e 0x189c1b18e7b1fb6)) (q (w 0x27b450b81dd05e2 0x280c5378a63146e 0x31b44aa8989136a 0x7bc271876314e2) (w 0x7be2ed84450ab6 0x11ac031904f04f1 0x8240f783050762 0x4dc2228441002e))))))))) (q (q (q (q (q (q (q (q (w 0x19e433b87470e82 0x11147c241eb83d6 0x110c2ad85a3074e 0xa2c2d181eb079e) (w 0x110c22281190ab6 0x99417041eb8176 0x371c67341ef87a2 0xec2170ca6314d2)) (q (w 0xb8453843d3a05a 0x7ac22885db1faa 0x2ec22184450232 0xf4e1e98f1e83d7) (w 0x7ac6eb87ab03d5 0x110c22281190ab6 0xf6e3db81eb8176 0x298c53486bd05c1))) (q (q (w 0x11441ed82e194e2 0x110c22281190bb6 0x1af466343db8176 0x7ac3d183da87bf) (w 0x10cc1b9904083d7 0x280a1edc68f05d6 0x1b141b58ce71286 0x29bc53189ed206e)) (q (w 0xf6c33c8a71144e 0x40c21edcae706c2 0x19dc342841306d6 0x176c3e08ae707b6) (w 0x58c145816708a2 0x156c2d1801519e2 0x7ac22184450232 0xb820b1c2090176)))) (q (q (q (w 0x4640b185db08a2 0x58e05d8443088a 0x156c6eb41eb8f56 0x110c08c816303d6) (w 0xb820b1c0bb088a 0x1e8c22887b70bb6 0x111422181630232 0x189c53241638176)) (q (w 0x156c0b1859c83d7 0x1eec0b1c0bb0886 0x1c046b08a4a85c3 0x3e4c4638b0120c6) (w 0x3ed448389150f1a 0xc2c77643db976a 0x1ec11083db1f56 0x3f941c885db0c12))) (q (q (w 0x7b410484510aae 0x1a0c00b846b00c6 0x4642ad828b0f4a 0x1a0405d8443088a) (w 0x1ebc17081630cea 0x18443a42e182c6 0x58c170868108d6 0x2ec00a855b0886)) (q (w 0x339c6c189e885c3 0xf6c67389fe87b7 0x1efc0b143db9186 0x285439689d28827) (w 0x3f545da86488a1b 0x11447d989151186 0x5c2288e1f1f9e 0x241a220c4450882))))) (q (q (q (q (w 0xeec7f383db87b6 0x11ac03182790762 0x8847ea8ff70cf6 0x31b41bb83570ebe) (w 0x5c22884410616 0x19f45474675888a 0x4429a86750d0e 0x19d62ed855b08a2)) (q (w 0x294a382c5b91499 0x1c665328a39198e 0x19d23a3c5b9141d 0x4640b182091efe) (w 0x156c14582e1088a 0x1ea420980bb0886 0x17f4008441382c6 0x14d439746758bf2))) (q (q (w 0x28746638a1e8f43 0x406c022905d20be 0x339c83147a59faa 0x1ddc48388c31132) (w 0x1d7c0f690130776 0x1e9403080630606 0x11447fb8fd508d6 0x8844d98fc28f4b)) (q (w 0x5422087a50cf6 0x11062288ff7002e 0x244c1ca86cd1591 0x73424780d51f72) (w 0x2ed42088fb316a2 0x1104343867d1756 0x114433a87a11fee 0x1c6453540d58bb6)))) (q (q (q (w 0x1ec30741cd9faa 0x4640b1820901aa 0xb8405d8443088a 0x3560b187a90826) (w 0xa2c7ef83a702cd 0x3e9a08cc7970b46 0x3542ce416786f6 0x110c22281630232)) (q (w 0x2ee05d80150ab6 0x300c3c640d58aaa 0x18042ed85a714e2 0xfc459388948233) (w 0x58e5138a170ac6 0x414c37681190021 0x163c2288a7902fa 0x35606a84450176))) (q (q (w 0x2ea08ccf110769 0x19dc7d8417d8c36 0x1144537846b15fa 0x2ec28280d50b4e) (w 0x354228817d1eee 0xb86181901282fb 0x40ba0bec7b702f9 0x35605d817d01aa)) (q (w 0x354282868108d5 0x1e14489417d8176 0x19ec6888bb51f66 0x111433a846b20a6) (w 0x14142d384510aaa 0x35405d858f0bb6 0x1db4219439582fa 0x9e47188440874f)))))) (q (q (q (q (q (w 0x19ec02f8cb52046 0x11ac2ec80170d0e 0xe547ce84691ce2 0x2ec2ed85050412) (w 0x3543d9817d01aa 0x5f43d480d482fb 0x5f633d846a81ab 0x404a1cac2652029)) (q (w 0x2bf47d84413800e 0x3fd42d3845114de 0x35476585c900ca 0x39c45c784690ab6) (w 0x2e42220c0bb0a0a 0x2ba247cbb50f82 0x50403c848f1326 0x39c42d384510882))) (q (q (w 0x17245c785a5002a 0x11a42ad80d51d96 0x3b2c3d680bb0a0a 0x1414234855b01aa) (w 0x1efc76544418176 0x1104234855b01aa 0xf4a220c0bb0a0a 0x8243428741072a)) (q (w 0xf7423584a71066 0x11042d2813d1546 0x1414234855b01aa 0xea21cacb8f0176) (w 0x175c29b801105be 0x3fd409e83950d16 0x39c4419820907ba 0x11042d28aa3094e)))) (q (q (q (w 0x1414234855b01aa 0x3c7a1cacb8f0176 0x2bf480680071872 0x5c2288bb504fa) (w 0x39c42d3899308d2 0xe540a080771546 0x11042d280150b9a 0x1414234855b01aa)) (q (w 0x2eca003cb8f0176 0x50403c8007015e 0x39c42d38451072a 0x11042d285cd002a) (w 0x1414234855b01aa 0x11043d18b8f0176 0x241a003c4410f66 0x298c7ea87751a06))) (q (q (w 0x29bc2e480651fea 0x11a433b855b1d96 0x11445c78e7108d6 0x141400380d50b4e) (w 0x19dc5d941418176 0x169c228846b04fb 0xfc480543958a0a 0x1b3c50b8a270eea)) (q (w 0x3f1c5848a7114d2 0x1bb42358a6f0cfe 0x265c1ca8a79131e 0x156c22185a502d2) (w 0x169c1048141015a 0x1c06a80bb0a0a 0x11ac7fa827c8283 0x169c2288b8f1ce2))))) (q (q (q (q (w 0x50455180070a0a 0x415c0b1427d8176 0x1d8414a902114e2 0x11445d98fc7152a) (w 0x9f40568aa30b4e 0x11ac33f86770b8e 0x1c05d81410a0a 0x4409e85a4815b)) (q (w 0x38ac5d941418ab6 0x82422880ad0df2 0x1c06a80bb0b4e 0x2ec282817c815b) (w 0x249a003c007015a 0x2f3453140ad8702 0x4fc54540bb94b6 0xedc162827881ab))) (q (q (w 0x18c76e4163966e 0x82626b801082fb 0x9f63f7883f05b5 0x3d5a16dc3c70ef1) (w 0x171480c439587fe 0xf4e7e58cc08753 0xee21eec30b1aed 0x157403844418eb2)) (q (w 0xdfc79144438ab6 0x129e5898cc8891f 0xea40b984fb0bb1 0x148455383b30b4a) (w 0x12fc2ce43a9827e 0x4dc26880648b1f 0x171e2ad859f0b3a 0x2ba2ebc8d30f1d)))) (q (q (q (w 0x137422786b10a66 0x39f2307c55b015f 0x135c2d2461b8626 0x401c29043ab8756) (w 0x28e42dc8a2e8d03 0x1d061858f488e33 0x1db61e882990761 0x16843ac86ab076d)) (q (w 0x3c443a047859e3a 0xf04179839a8f43 0x1ec60e489528f4b 0x409209ac1350b3d) (w 0x85e4a987b1042e 0xe2317c62f0ca9 0x17043f147b181ca 0x236c48b48338b86))) (q (q (w 0x28945448a149093 0x284c5e28a0e90eb 0x21d620888751512 0x129a458cf4106b1) (w 0x1672253c9131e2a 0x2c4c5d085a7054e 0x77473d42a78d9a 0x27d41ff83b0919f)) (q (w 0x2ea41778319072e 0x2edc1dd86a104ae 0x230458986cd1cf6 0xc041f643198d8a) (w 0xc0c1b58356872f 0x169c3a8858e91bb 0x1b345d08ea11582 0xa9a2c7c8c11626))))))) (q (q (q (q (q (q (w 0x10da153c58f0eb2 0xa340af85171aca 0x1cac5db8ac109e2 0x245446182591cf6) (w 0x1e3448986cd1626 0x163e28c843682bf 0x23ce23086d90c91 0x39e247dc2951d55)) (q (w 0xf2474849258b7a 0x254e26a850a9287 0x19624c7caa31e39 0x192019c0350066) (w 0x1c2c656499784da 0x18f448d41fb83f6 0xec409b89969237 0xf5c18289978766))) (q (q (w 0x24ce2e1893287af 0x35524ddc88f0a95 0x335c7b449e98b7e 0x13bc3244a57932e) (w 0x1fbc447854b08c2 0x29e6309861102f6 0x23ca427c00d109d 0x3852547c6d9171a)) (q (w 0x100c6ef4aa59c0a 0xfbc7c04ac18802 0x29bc4da89550e66 0xa40084ae794a2) (w 0x2a9409e82730c7a 0xf5c54583b109aa 0xc141e7905715ce 0x37b436d8b8c8053)))) (q (q (q (w 0x2a963e0905687af 0x242c46188bb14f1 0x1e4438589e9120e 0x26d44c489550f1a) (w 0x18945288a8f0b72 0x122c3998cc516da 0x29441eb89b512aa 0x1f040148a27154a)) (q (w 0x29bc52d89ed0d1e 0x2b9e18983a88053 0x29fc2a5817b0c29 0x16454d870b1126) (w 0x24546698b6d0f1a 0x346202cc8b7120e 0xfb230ac63f0622 0x370c4bd87910306))) (q (q (w 0x7ec6628db10ada 0x16444c8b83180e 0x29442dc8a8f07ae 0x122c3998aa50f82) (w 0x26d44c489550d1e 0x29bc52d862513da 0x3d3a014c0291406 0x16630a88f70c7a)) (q (w 0x2e8422c85c31209 0x2c4c5d7872b11e6 0x18946b488cd1182 0x14745f8468f8d8a) (w 0x244c05d8703121a 0x296c4da8989119a 0xdac153470394c6 0x18941c887030632))))) (q (q (q (q (w 0x298c3478a170e02 0x26244da8a5b13da 0x243218cc5db12aa 0x233448984911206) (w 0x1c041b58303054e 0x296c531868f142e 0x176c4aa8989136a 0x280c81e8c148d1f)) (q (w 0x296c18c8a270d1e 0x29bc53186c513da 0x1e3460480ba8633 0x1c044da895502be) (w 0xc6405dca5b14c6 0x1edc2c38a6f0052 0x16447fa40298e8a 0x24c4032415f8eaa))) (q (q (w 0x6e40064319860a 0x124a0dcc3130752 0x9ac15143a98086 0xbcc58541e383c6) (w 0x99c3a786b284d7 0x5c31e8f3a84cf 0x1a3e0e88ea88b23 0x1c0e3ba89b720b1)) (q (w 0x1cae4ff83c11445 0x9b430d81e311ed 0x224e6f489e88e8b 0x162481c31d0acd) (w 0x1e4437683ef01aa 0x2e0c5d140598f1a 0x1aec02c80d5922a 0x189422f88c10c92)))) (q (q (q (w 0x2e8a02cc685146e 0x28dc02c89319142 0x1f0452840598d0a 0x26244aa879113d2) (w 0x23cc6f480d5136a 0x28dc1de88c11626 0x24c43128a270d0a 0x29bc3428a3700b2)) (q (w 0x1f34238843e80b3 0x22142648ba905ee 0x250c0eb87e30fce 0x2c4c56988f3101e) (w 0x35622f86251182 0x3544508ba3146d 0x18941de80591406 0x26d452d8a3714de))) (q (q (w 0x1a142c389551312 0xa63498aa50052 0x39ba02ccf11132d 0x2ec53740d5861a) (w 0xa62c38aa50052 0xa205dc5e7145d 0x3e2c5fe40298f6e 0xdf40f4824c887f)) (q (w 0x2216008899a8993 0x1682498c8d5117d 0xeca4cbc59d17c6 0xc441db499b858a) (w 0xa60148a7093d3 0x5ae0b5816d0671 0x358a0b6c5590499 0x3d4a4ffc55b0aba)))))) (q (q (q (q (q (w 0xd1c5274aa58416 0x2c9e0148fe295fb 0x1e1c1d280cb1519 0x78c11243a58ec2) (w 0xb9c264903f1a3e 0x172c551878103d2 0x32ea5a8c3e50ec2 0x32c0d681751eca)) (q (w 0x1e1c1d28a8d0606 0xf943b0804716a2 0x7a480f4b5186fa 0xf943b08aa30b9a) (w 0x1fc418c4b6b86fa 0x137459247f1826e 0x1b8c3f880c91922 0x1d843c386e1151a))) (q (q (w 0xcd41838b7787ca 0x2e361f28761066e 0xa8a5c8c3370eb2 0xc1c11282c30f02) (w 0xb9c2648d1f066e 0x1d842e58aa303d2 0x3eca5cbc37d07ca 0x192c45f8aef20ae)) (q (w 0x1aec52d862503a2 0x244c3668d46976f 0x319443a8bcd897e 0x23446458337144e) (w 0x1e1c5318ca3176e 0xf945a88b970f72 0x1a243458383008e 0x29a437b8b270ec2)))) (q (q (q (w 0x285a43aca5b0052 0x1fc48028a271512 0x1b8c54686e116ee 0x1fc63b083e50f0e) (w 0x1fc42ad855d1649 0x79432588bf15de 0x1e1c35d837d03a2 0x1d845c8876107ca)) (q (w 0x2a223f8c37d07ca 0x289c50b8c65179a 0x2edc3ec8c8b066e 0x1e1c3f88a631946) (w 0xf941be8b6b0f72 0x29a431286f710ea 0xa4345876114b6 0x295c57d47f1964e))) (q (q (w 0x93417184230e62 0x9b4513487583e2 0x14a445a86b51a96 0x14e476682811b46) (w 0x2a8c61f846d096a 0x1bdc52885a70b96 0x23da52bcf8b14d2 0x39b4702874f0c1e)) (q (w 0x352c6ae4afb9f12 0x3b3457d8a2716a3 0x295c61f846d096a 0x3e2c52d8a690dee) (w 0x1d1431e80ae94af 0xf5455182e702be 0x3c0c26d8ac082bf 0x57c4a98f8915f6))))) (q (q (q (q (w 0x12bc5a88a2707aa 0x1bdc023800714ae 0x1ee47c58a5b14d2 0xa43458689164e) (w 0x60448a87928e8b 0x20546d8812d1706 0x25dc3e780dd013e 0x2d444608ad103be)) (q (w 0x27e23082f10c4a 0x23342b88a8316ad 0x285c3e3809f1142 0x4dc72487a10166) (w 0x2d4423c847b144e 0x52c2e681ad187e 0x1d1435d86e1151a 0x1ee452885871f16))) (q (q (w 0x26d44c48955164e 0x1bdc31287f11406 0x1d1652d802914d2 0x254e16181c90449) (w 0xb444618c790499 0x1f54256891503ea 0x415c52bc6bd1f66 0x296c534874514c6)) (q (w 0x1a2c02383890f72 0x1a2659380290d12 0x3b3414085290d61 0x1a0401b88748e8b) (w 0x10845a49027001e 0x1d4c3a78f0307a6 0x3c0c20183e71ef2 0x1d443a78e2d07ce)))) (q (q (q (w 0x2c9a43ac4d51ef2 0x3e2c5a84ac18f72 0x1a2c0af8b6b944e 0x18943f88a03164e) (w 0x296c0148a690dee 0x2bea0afcac1000e 0x2dac57d84dd10ea 0x280c593868b02be)) (q (w 0x29a437b86250fe2 0x1c5608a5b0052 0x2fcc04f88a082bf 0x1d042ed8a170f8e) (w 0x25542c381370f0a 0x1aec31289b51312 0x2e9a04fc0bf0296 0x239444a87370c1a))) (q (q (w 0xbcc5a88d4b1616 0x1bdc312809f144e 0x1b8c2e6807f0d76 0x2b04528815f151a) (w 0x27543f88a03164e 0x296c0148a690d12 0xb646d58840813f 0xaa446188990d92)) (q (w 0x1f5465884ad122a 0x1af44da895520ae 0x222c421415f94a2 0x2b040af460d886e) (w 0x280c4ea809f14c6 0x1fc43448a5b14d2 0xa6014868b044e 0x15c204fc0b912ed)))))))) (q (q (q (q (q (q (w 0xaa439c415f9a12 0x2adc62686fb195a 0xa60148a708d13 0x246a3c2c74f0671) (w 0x92c19a47d58ab6 0x186a3f8c383022a 0x1abe3aa813f0d5e 0x21d620a861500e5)) (q (w 0x106e20d801117a9 0xa248dc70514c9 0x13ec2d249778f56 0x2b9e2ae8ae69583) (w 0x402257dc41700e2 0x2e9c5024b2796e2 0x184284899696d7 0x2e4676d877496ef))) (q (q (w 0x3d9a5cbc2e70865 0x36245b84bb789aa 0xdf45b34bcd94b2 0xdf40f2833496cf) (w 0x340078cd497ab 0x6340cb811697c7 0x39c1818242831b 0x102c3cf4be9a0c2)) (q (w 0x300e26d891097e3 0x1d2602c62d19e5 0x30e6299852f089e 0xa2620c62513f9) (w 0x2e9c4e24c678f46 0x2fa44ff4c7993e6 0x10643cf49ff86da 0x97430682d88833)))) (q (q (q (w 0x14bc270425d8a1e 0x18362dc8ee08a1f 0x183465fc7ad14a1 0xa45f88a1705f2) (w 0x1b3c5138a5b0c4a 0x33064bb8a6914de 0x3302663c2f90c19 0x27a660c0290f46)) (q (w 0xa1c12e409f8182 0x236c5998c051592 0x13ac48389091186 0x1cdc5378315186e) (w 0x298c37786bd0e72 0x3d64121425d94d2 0x195417f83968487 0x242460387fb0d12))) (q (q (w 0x25542d38775120e 0x1bb452d8625136a 0x1c8c3928ddf02ee 0x1b3c5138cc10052) (w 0xc564bb8a6914de 0x78c1dd8b170eed 0x19450b82e705f2 0x135435388f70486)) (q (w 0x167409d81310322 0x1b3c18a81850b3e 0x1a2c5138a6914de 0x103c52d862512ee) (w 0x330439187251bbe 0x27fc50142438052 0x183417c82f3142e 0x90c36787ad14a2))))) (q (q (q (q (w 0x377c20787a314de 0x29a401487230e4a 0x18944bb868b144e 0x972121ccc114b6) (w 0x298c5348c371542 0x16e465f425d94de 0x90c6338a6f04ba 0xa42c3868b044e)) (q (w 0x90e5138a5b12ee 0x9762ce834f0b49 0x29fa18ac3631405 0x11ec1018a83023e) (w 0x116432a86570402 0x1d345588ab708c2 0x47e17c86250fee 0x80651987011475))) (q (q (w 0x24340fa83ef12b5 0xa9c46689130922 0x3a82101c7010606 0x90a153c8c11626) (w 0x18f4828434f8f7a 0xc0c835875b1c4e 0xe5e1b8875f0c0e 0x12461818f4110b1)) (q (w 0xea345ccc5196d 0x7445af47018386 0x117c19c83370166 0x2b4c34785668e9b) (w 0xbbc58588bf112a 0x256a347c45f0e9a 0x2f0c1f786ed1e36 0x26c45278cc51f9a)))) (q (q (q (w 0xc0c3c4834712a2 0xe0458c849109b6 0x12462ad855d0606 0x12444f381c3127d) (w 0xe5c2ae855b1b96 0xe5e1c087890ebe 0x293c7d0868b1429 0x1e241a389511362)) (q (w 0x29821cbc3970923 0x12441b883470406 0x28d47d08bfc8407 0x1a2e3c4834720ce) (w 0x1a1c7df83970405 0x80e1a782430d16 0x15940e880b31ee1 0x230c44c83711666))) (q (q (w 0x1dd417c89071436 0x295436785b90c1a 0x1d36312875f14da 0x90c1a782030f52) (w 0x21643d48a2a90b3 0x399a101c2030486 0x2f2452748598d9e 0x7d456c8a1892b7)) (q (w 0x2d5c606897781a6 0x24545c18c071d76 0x29cc7d486f70f1a 0x1ea43128a5314d6) (w 0xa3c07f49ff93de 0x2b5456986491892 0x17a443e887b1182 0x8e46258c7b0bca)))))) (q (q (q (q (q (w 0x28e422f84770a8e 0x29ac4dc898d12b2 0x27fa07fca530c4a 0x90c10180ff0d0e) (w 0x3efc5154203869e 0x90c3df8202851f 0x21f63df82428407 0x293a4ffc45f1475)) (q (w 0x39ac1a38a351cce 0x2d7e82889269543 0x299a606c82d1775 0x3eea61bc4110dde) (w 0x90c3df8203069e 0x312e6398a3a8407 0x319e07f868b14da 0x275a63dc5090dd5))) (q (q (w 0x1bdc5394b6b96d6 0xb241124cbf94d6 0x39ac55081cc9983 0x216452a4aa19faa) (w 0x3fc38c90670d16 0x1a1c1a787bf18ce 0x90a101c2030486 0x80e10187198f52)) (q (w 0x21661b183691389 0x36c4633c3ef1d19 0x33565258a5f1f9a 0x241c4808b8315de) (w 0x21f466dca5d179a 0x21f61a782030486 0x2f344808aef1f99 0x28441f8834f14ba)))) (q (q (q (w 0x80c5108a5f10fa 0x33a60f28b5a90fb 0x21f612187bf10f9 0x170c677c0b91b19) (w 0x77c6398dfd0ace 0x28c422f8d990c92 0x230c44c82350d0e 0x90c36789b7120e)) (q (w 0x29644d4897d1292 0x80c52e8a21069e 0x21f44fe820314be 0x332101c7190406) (w 0xa7c6f08337014a 0x90c3d98202814b 0x90e2f382388407 0x28821a7cf97188d))) (q (q (w 0x189464a4719808a 0xbbc55a833890fb 0x33c61c78770992b 0x28e05181650199) (w 0x2d6a679c89d174d 0x15742ad893f0e02 0xa74032493f8606 0x80c2bf877096b7)) (q (w 0xa3c3a6868b0ebe 0x13ec5b34d038f7a 0x16441ac905104ba 0x3ecc1f783970c0e) (w 0x25444d88cc51f9a 0xa3c3a683470bce 0x24fc3de817d18f6 0x3426181875f1a06))))) (q (q (q (w 0x372a688cb7d1785 0x181c1ac859f0152 0x3f347d983ef030a 0x26c449f8303198a) (w 0x124468485e712a2 0x1d7c3a68d03068e 0x25da681c7bd051e 0x1fec75d8b5705f2)) (q (w 0x1e3448a8b83180e 0x3ea45358cbf0c4a 0x1ef46818a2914e6 0x3b2c76884bc92ef) (w 0x11c3b884bd8ea2 0x2f844834d038afe 0x28044e990090c66 0x16e414783470bce))) (w 0x319c68b1a06 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1008898684031033397),(2,144292685089085652270550895188233391587332),(3,129758010237125),(4,1720444884228071515),(5,10403119255),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1062978720179380399),(18,328793562680729625),(19,16712114228),(20,1144050660432199899),(21,628949711139081997844359790750),(22,106663500726279),(25,196819494387719),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,1144037462735388731),(36,11275534473),(37,13423018121),(38,8855247873136459685929),(44,8670956115124821647538),(45,188022998654998),(46,4169428084752600760393),(50,13691617436),(55,14942214005766452543494),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,828762948696006679),(63,139104127639741),(64,17780432595306561345418996226648489988),(65,23575750731575332442406918),(68,13423149193),(69,1008894837821505688),(70,1080961229026328744),(71,1080987069898670280),(76,1270064574820999191),(79,2545889393294543290374),(81,10403119253),(82,604186374962882274493014966424),(86,75264635097368036751196308),(87,42207857228854686786719678553407389891),(93,1008916276217372744),(97,10182836931263069331474),(102,85772108734610),(103,98966516703378),(104,98966516727957),(106,855785096552456355),(107,188025011429401),(112,10256632915856673923090),(117,86871620378770),(118,623994323613969635419949498462),(119,122607761555607),(120,100066162565266),(123,188421),(125,75264155603631956639121544),(126,871594416043363449824990142472),(127,76171182108828091611578471),(135,73752481730196617297166489),(140,918838790138970266),(143,18279075697313269410800808776943321092),(144,15121510078609214046209153087049875460),(154,8191345281055679815827),(160,67103463590368790980288686),(166,136354476015709),(169,1039908020416364322709259640882),(171,1891580569482674205),(172,12987016787982039982109),(175,58492968678424516077076338711212523524),(176,2535581008154745378435267364438020),(177,579412764798977389192006615194),(179,616560638564781914630992879762),(181,9002839869819446370461),(182,55617229322867031479206024),(189,210015244001311),(190,138553499295917),(194,1058467972988494019),(198,7969853728537095381128),(208,1135033564565127261),(210,1297054836638056472),(211,188025011920918),(216,1342104578082299938),(220,41875185104438074080731194292605976723),(224,1657393389933035568),(229,855787295844130979),(230,76171182126842490121085052),(233,69826572312649),(236,1711436585461309493),(240,10773132750418941878306),(241,71335294173751263377039523),(245,138554169589859),(246,94569275629730),(247,1062952328142102692),(248,98967590576290),(249,98967590600869),(251,1612349146650714147),(252,186925366124612),(253,1612358492499599401),(256,9371999941715869622344),(257,1049465171914481850),(258,10846928735012546469922),(259,10847144907794660253730),(260,986399931912011934),(267,42207857228854686786719678551595221159),(271,819750800968704162),(272,1035923583082487970),(273,5152326320066331323638861588832314),(274,1035927981531652258),(282,1080956278068961333),(283,27716730950),(284,508963389252026441),(289,572019281996030025),(300,4686036005155968368732),(301,57491281268285738268900803298793144324),(302,8191340772507713486999),(307,9039976582587138564269),(309,227055728287797),(312,1058459173606678686),(317,4827792899038322532088157576675490),(318,277322144661395775843974905862),(320,1080987069898670284),(322,1342132618984276011),(325,990912328639266975),(327,9372026955617991974970),(331,579423343010606505986220114079),(339,126039519534694910909194347),(341,1720444884227596335),(344,6369414459848786694579663816376346),(345,1342130966160039973),(346,1720571878760570927),(351,9187577530382676279444),(364,1369121227842879528),(365,1711436584051974189),(366,1369155862660481064),(368,73751411796522343066730642),(374,123159329726664),(394,1116991667460038697),(396,8080592741425252499626),(401,1531261260526952485),(402,5152326321277065131352594903883922),(403,11363464595622852968473),(406,484618588932407572634046735295640481349636),(410,846777897163456660),(415,5111756551216446610158013136617644),(419,69827377897575),(421,1004406083547447455),(423,4685981960310501056553),(425,102266796671027),(458,842273746773549206),(459,188591534550622707763405916683044868577456756133519419),(465,193529079644177),(466,626468692387718947242868285593),(467,9187527991886756577440),(468,99141657449598617896943640),(469,549711573879897606298606723251),(478,4685936919366223913033),(479,1135026961388634207),(482,11437553315291882373142),(486,419243994842735199806641454150660470734852),(489,71335294344894647226482863),(491,563006584780070953),(493,14057472925446804701252),(494,106665178718262),(495,572019282264465481),(496,13691756725),(499,16980213949),(500,1085498917607686291),(501,1144051209516728478),(502,255037108223340089959562477572),(505,8892389116999288766630),(506,1720444883153936415),(509,20770729053268071102268319071845089284),(510,1040455773703495846),(520,1080992568865448047),(521,5132053806125013006759271049953426),(524,1148548761762848943),(525,38884422113922013366774196199052525724),(535,8523323606392395554974),(539,12175256455500821782597),(542,3652793136153727483908),(543,9150593936702369923145),(544,950363987530563738),(545,120410684539039),(554,180324806451208),(555,3791251920622138898109324799368320405936848900),(562,8818561601159636050084),(563,13423386818),(564,13691822274),(565,13691846853),(567,1603350193397932105),(569,4685887375919414681625),(570,1711436584387567669),(574,12027736546106405347394),(579,113263121064130),(580,126457663250626),(583,9002929941811993870489),(584,72543814137947731920740411),(588,71334740848004541286244489),(595,948299853193923863732617494587),(598,4685981960860928294960),(606,41875651651859089475385234469284290696),(608,562167573919715776909369589954830655422470),(612,6678514083336373452936),(630,25569230916),(646,72542264476329303079354421),(647,1076488967493869762),(648,113261375897751),(649,1657386792527847503),(650,210015244394575),(656,999920078253678739),(657,75263602169766953224446100),(669,37782510954696409239478325),(672,12987070831177568460873),(676,12396644407632502292552),(677,12396716465226540220488),(682,14832672962),(683,136901748498596),(684,12080996517),(687,1099002568523530403),(688,93090719515503320600297508),(710,1558314196654440474),(711,12175278980096028401733),(712,8707921669112951423148),(731,1139511872942653588),(735,1711436584387567645),(739,8191345281054673428652),(743,139103322218668),(744,38387564232380472663433271),(745,138553499295962),(747,4686036005156035461182),(757,1720444883556900943),(769,139653010940122),(771,1099007515789009059),(774,563009333626675250),(775,5152326321881675633144492010799299),(778,1071985916682657955),(781,986391685037899923),(791,1612349146650951747),(792,71939757146614470708412578),(793,12756615668156773979877037022318409480334843439115520403365985),(801,229255490011186),(826,1013432526403297454),(832,8117553783566612283539),(836,1914091971288031279),(837,76171182081793294808883303),(839,9002857885867424104521),(843,1612350796187099174),(844,100617059377302),(855,71032767724088454567911571),(864,9187518980837935972488),(867,23891632205),(868,195720250826797),(869,4237314471934653280185028529401894961879760900),(870,3416427),(875,14021182889409192509485),(879,132507057873052),(882,138554573168874),(883,9039976582034362949807),(892,1148547113099706558),(896,106663836426386),(897,114857251031311500712968245),(898,1053965466496483421),(908,76775276056711442180931686),(917,8633913994991197044797),(918,423371354013081625),(928,103366643867802),(930,72544257098550713670836428),(931,1008906380478488630),(934,5152348606010902540503084128067643),(946,4868238872977289136348878684438548),(948,38387453497865136886964274),(949,1860056472475123774),(950,1067457577842262189),(951,15089787958356128956422),(957,1535796199658586172),(962,8375668587361300005012),(971,1139547610761887932),(974,1144028117624897718),(976,112162736890010),(978,11585118262331840045098),(984,873798943896707223),(986,9002826357370692862100),(994,14351864145614343290884),(995,59380205125652),(996,14499438098204019703812),(997,1769969080590188548),(998,14647012050793696116740),(999,14794631044877875544068),(1000,8892186430823445373088),(1001,229256563884129),(1002,1058466322244468931),(1003,187473309761572),(1004,1098981125765111972),(1005,574474002033287802400930152614),(1006,27984830499),(1009,14315015698961427202052),(1010,3449141),(1011,14610163604140780027908),(1012,14794640053176776130566),(1013,14942204997467551956996),(1014,15237235799160585879571),(1015,14351918195407746891782),(1016,576945347238037414244772921492),(1017,14610172612439680614406),(1018,9187550532427431878822),(1019,28454961202),(1020,186925366124549),(1021,28253634610),(1022,28723396658),(1023,12655038424156780027926),(1027,8781690634857772146863),(1028,14462675240287337824262),(1029,3449113),(1030,1540284404982013977),(1031,208915598319661),(1032,3219739),(1035,3514715),(1040,1873567271356948535),(1041,3219749),(1042,1541591888941272553707278082113540),(1043,3186983),(1045,3252519),(1046,3137917),(1048,1603343594918682665),(1049,14315236402282276978692),(1050,8080529691030267969683),(1051,3186987),(1052,70126220762172394527023240),(1058,14647025561592578228228),(1059,4685981958111276548134),(1060,3137899),(1061,12765583799854018551837),(1062,9187577554024525136041),(1063,927837192025522216),(1064,3383607),(1066,3449143),(1067,72845197051658138817970329),(1068,819738698890780713),(1069,1558298803558899738),(1070,3416379),(1071,127008827916394),(1072,3121467),(1073,9335052420823920246940),(1074,7748737179928536990979777939341403),(1076,8781695141208057569449),(1077,210562785402905),(1078,106663500726277),(1079,3383643),(1080,3416411),(1081,3187015),(1082,77077802709064273244840082),(1083,3252551),(1086,56631023444018),(1087,3449161),(1088,3481929),(1089,3514697),(1090,1008919577906888800),(1091,3219787),(1093,3318091),(1097,517250301749800934404749589343792422502404),(1099,2892117),(1100,3449173),(1102,22884925490),(1103,1544788004811014176),(1105,25703464982),(1107,106663500726289),(1108,981891382267494490),(1109,873800593164091450),(1111,873790697559441448),(1112,7600887321317233541270),(1117,3514721),(1118,927837191354384408),(1120,3416421),(1121,3449189),(1122,37783101313559912447180873),(1124,9335124487216131555484),(1125,1085496718383702214),(1127,1603350194001715241),(1128,1098981125563646105),(1129,210564866211932),(1130,3383659),(1131,65289410679062857581273236),(1133,3481963),(1134,104465887043750),(1135,1099007515789025443),(1140,279807093454717276362448961568),(1141,93701048998901009083236414),(1142,53880633573396),(1143,441404444488687641),(1144,900826588974825544),(1145,195721459155021),(1146,1144020968852832382),(1147,136352462291090),(1148,1008912980031717472),(1149,11476992165),(1150,873798394140835894),(1151,139100771770522),(1153,1531261260258500645),(1154,484580037162635844347011856612615077806084),(1158,1720444883825385534),(1159,3137905),(1160,1071985919098699949),(1165,1135035763991068765),(1166,534845714274290528294783828104),(1167,9187577554023518503065),(1169,1071985919501590726),(1170,208915598680141),(1171,73751264213560905136619668),(1172,1720444883153936439),(1173,68727060832329),(1174,8302007703607811686536),(1175,855784545857093782),(1176,2974053),(1177,208915598368797),(1179,9408897926320587399322),(1181,860288144343490706),(1183,73752555620757353168019608),(1185,208915598319645),(1187,441404445226917943),(1189,14647174186978827886626),(1191,614076899398391434074016333878),(1193,126456052408487),(1195,188022998655046),(1197,72543813881234305682210836),(1199,1540287703919845449),(1201,508967238213836873),(1202,76171182144862937689981130),(1203,13577366650333440614441),(1204,8781690634857503539346),(1205,1117021365884412015),(1206,14057499976735543779422),(1207,37782916625420250870333460),(1209,9408884439711296594073),(1210,67707889552622769098694749),(1211,2832537686216132322624794793909785809333837921),(1213,28253265955),(1215,73751411787510196278108313),(1217,8634112177563251892320),(1219,1071984270166769859),(1221,122607761547410),(1223,76473229060259466683310252),(1225,1085496718450770122),(1226,71939646596776409353871506),(1227,67103500542403732950991004),(1228,68726658179140),(1229,6936818042713390014618),(1230,927841590474686518),(1233,981897980142665818),(1235,195720317820963),(1237,113263322398919),(1239,30829416388282042290593826),(1241,1121500773102297254),(1243,1711436585125765173),(1245,14315177848892333588552),(1247,1715924790651093017),(1261,13356212885382383886434),(1263,8523251547150365376687),(1264,15532644931812305838116),(1267,604184259195119492702319968408),(1268,846779545692692634),(1279,139651399532613),(1323,326709956828387455570597242065455250464862),(1338,73751264213560905203736724),(1339,8523301092793580413097),(1340,285878858572261965938844893277996102732052927873155078),(1341,3121509),(1342,1148544913472209071),(1343,14462598659850004201478),(1344,1582191371073917402547305542893572),(1345,255039224581488759049312927748),(1346,68312389428000567644946627),(1347,123158724870213),(1348,1720444884026351671),(1349,104466155479194),(1350,139104127639708),(1351,68726054199373),(1352,1541626551262151142884897198227460),(1353,1541626553982603198922534064013316),(1354,1062978719374139562),(1355,586854307718535750471763902618),(1356,188181697009966716149051817988),(1357,14499483139698522718212),(1358,1582216129875072045039775274549252),(1359,107212988154007),(1360,628949711139100025439022284903),(1361,139103053766828),(1362,6789190041979644567688),(1363,855786745484386458),(1364,1099007517198532786),(1365,2810197),(1366,93696436758871651297673241),(1367,3481957),(1368,59380205125682),(1369,27717001295),(1370,22818234460),(1371,3481959),(1372,8744747603266966757530),(1373,9371954918369550155922),(1374,7010605019008228155546),(1375,131404995747998),(1376,8191349784655307579546),(1377,1121520566123536562),(1378,1085496718316355754),(1379,1121523314097201315),(1380,1630365194897940522),(1381,1071985917487964323),(1382,1139547610090717362),(1383,1139515171880214682),(1384,195720318345252),(1385,195719647010852),(1386,3383655),(1387,11363757331797856657444),(1388,1121496924677259414),(1389,20871659570),(1390,572015983461122098),(1391,3137879),(1392,1544804498559189054),(1393,1612476690000003151),(1394,71939646596776409353797790),(1395,9298158932676165722259),(1396,3383611),(1397,140200014946454),(1398,195719982514212),(1399,3383679),(1400,53332421509193),(1401,1121523865061073065),(1402,3416405),(1403,12544794875405273923652),(1404,3394471156330082484244),(1405,631425590553520425547173478559),(1406,8855446031524493582432),(1407,23958421524),(1408,3514709),(1409,824258248953872534),(1410,114912388505794),(1411,8670969634171383210138),(1412,104465887043734),(1413,27716763698),(1414,140200283381914),(1415,15200369340858342080520),(1416,2785285),(1417,3416445),(1418,70126184012814281074090120),(1419,25569280050),(1420,100617260621977),(1421,186925366075412),(1422,1121500773102297238),(1423,1724940787072729136),(1424,102816686727318),(1425,9187383865151929393302),(1426,139101241360530),(1427,14020606462196490149980),(1428,1720444884227965007),(1429,1040435979809603753),(1430,22951878678),(1431,463924642386853910),(1432,855784546461098150),(1433,1603350194404778020),(1434,11585118262331840045082),(1435,855787295844245658),(1436,208915598630972),(1437,1121515067961417897),(1438,12581188418360430002249),(1439,8781695141208057569443),(1440,3416373),(1441,3137877),(1442,70126220762173494508462216),(1443,3383639),(1444,113262516822174),(1445,3137889),(1446,38387564200849228897681481),(1447,1040432131384615062),(1448,4685968444563615342645),(1449,210015244525630),(1450,8781695141208057634985),(1451,1612358493171146790),(1452,1144037465621381295),(1453,112162870960284),(1454,196819494158374),(1455,604173378862733952191225413783),(1456,196819964190790),(1457,1612358493171146822),(1458,3121493),(1459,9002929941811993845908),(1460,37782326334113491792052260),(1461,12544920976194840526940),(1462,1720444883556876367),(1463,8560329682332281020552),(1464,208915598811228),(1465,71939794188723605458084010),(1466,210019539738721),(1467,71637046152936537535758494),(1468,1612350796187099209),(1469,193137688850243785514731831302),(1470,1724931989905834009),(1471,38388006954229444257472567),(1472,51683221094420),(1473,3449175),(1474,25703465030),(1475,69825498497086),(1476,136355617038435),(1477,7140240110045289810226628444880928),(1478,626468692387858574774638125220),(1479,1663173),(1480,14020606462192798892090),(1481,59380205322313),(1482,196271215050844),(1483,7010609525906256240800),(1484,563009333962178633),(1485,208915598811233),(1486,3394453140282104119321),(1487,68726725246996),(1488,208915598762076),(1489,188023401332809),(1490,127006143865001),(1491,186923151171609),(1492,27985199154),(1493,76776087785534670671249534),(1494,186921540558873),(1495,229254751510547),(1496,1058450378587398298),(1497,1117024664687444036),(1498,15705358435),(1499,8781708649257825427661),(1500,1139544858760683613),(1501,208915598770273),(1502,13577366650332568428592),(1503,13577312605488510935113),(1504,113261375971486),(1505,210015244632161),(1506,1720444884228071521),(1507,73751264213560905069519000),(1508,563009333559263252),(1509,563012082405703716),(1510,114857251103393290650624102),(1511,59380204978212),(1512,210563725279268),(1513,59380205166612),(1514,846776247090700436),(1515,581901641568073349944506171554),(1516,38387564223372724861124644),(1517,8781690634857772146851),(1518,230905831325793),(1519,28253585428),(1520,1896067126343770137),(1521,72543150109230114643353709),(1522,1720444884228071518),(1523,131405465313438),(1524,4726311526377790443225228191801497),(1525,1585320401323122768),(1526,12987016787981905911881),(1527,22817767497),(1528,140203706269879),(1529,188022797033497),(1530,12027736557651680100423),(1531,208919893876828),(1532,8560311681679344820360),(1533,51683221094468),(1534,56631157817417),(1535,128658297348243),(1536,1071986469458731210),(1537,8781708649257691111597),(1538,13355951675504417628234),(1539,3449191),(1540,3137895),(1541,12987016787982040137801),(1542,210564866211937),(1543,11363446580124630417433),(1544,230905965559902),(1545,7969930299079226622021),(1546,1603340847884443689),(1547,4612194985665668710460),(1548,855787295844262058),(1549,508960090515800137),(1550,3121505),(1551,4612122919274463854624),(1552,209465488818270),(1553,4686036005156035477596),(1554,210564866080828),(1555,42207857228854686786719679103767298250),(1556,123156108107928),(1557,1724940787072729168),(1558,2892119),(1559,589330793994077820207731531930),(1560,22952468574),(1561,1711436584052023349),(1562,70730351788226115544768659),(1563,76775645036653097404719207),(1564,72241656596165144261968018),(1565,14832697541),(1566,75262569062031781549850772),(1567,495452590437023814),(1568,126455917600820),(1569,855784546662473897),(1570,69826371108934),(1571,1603343596931948585),(1572,196819964190793),(1573,9371846778647548403804),(1574,3481969),(1575,22952861790),(1576,4685981960310501392457),(1577,423388946199126041),(1578,210022760964158),(1579,7637866384454172639403),(1580,8781695141208057520291),(1581,75263602201309745218134152),(1582,572019281996005426),(1583,231455721267222),(1584,855787295843999891),(1585,7010609521507941220505),(1586,8117553791813754970268),(1587,1121496924676415511),(1588,1657393389933281360),(1589,188574767890526),(1590,1099002567986733239),(1591,4612194985665668808784),(1592,563012083009683524),(1593,68727060791369),(1594,855786745819873430),(1595,1711436585461260333),(1596,12544605724220924330038),(1597,1135039063399309484),(1598,508963389252010057),(1599,24092852294),(1600,9408681751339450286230),(1601,9002835366219147919508),(1602,9187528014427953094850),(1603,1582161660512826952449269436645382),(1604,53882378567730),(1605,9002857885317668872356),(1606,1148554259388391598),(1607,59380205166642),(1608,8117553796212875280533),(1609,53882244333618),(1610,102767697525129347274080307),(1611,59380540866633),(1612,1040435979809480854),(1613,75264635128894884081377444),(1614,103916131205286),(1615,1711436585461309485),(1616,210015244181535),(1617,131957302050973),(1618,59380809146418),(1619,11585127268431583174682),(1620,8523251547150365376681),(1621,4612194985665668546608),(1622,196819964190758),(1623,1058450378654703779),(1624,1720444883825385566),(1625,1711436585126076507),(1626,9372026984762097533151),(1627,1720444882952609847),(1628,1044962122310475847),(1629,60755311598650549368701076),(1630,131957099831405),(1631,9372081028500267327591),(1632,1035932929870848162),(1633,4686036006805235810396),(1634,948300458099564533266037997572),(1635,4612172461069723721783),(1636,1711436585461702716),(1637,188025011920966),(1638,855786745685754026),(1639,1720444883153903647),(1640,1062978720179642575),(1641,1711436584387518493),(1642,63477574011762986247159073855671541862),(1643,9335110951675620638893),(1644,75264155603631956639121576),(1645,5152356036371811863458269575422054),(1646,210015244476478),(1647,65289632134584929007206536),(1648,71032583247640517277892755),(1649,65289410679062857581273238),(1650,188186834760201105790816354310),(1651,195720318378052),(1652,604170356437490935429011275922),(1653,8855256880340144021558),(1654,70125113957525223174881433),(1655,2008146733667377299257221061853188),(1656,9187577554574280827033),(1657,441403344574365721),(1658,115461271264297046370148446),(1659,1144042956669296749),(1660,8634085152667758051421),(1661,115459278781731209726378008),(1662,8338932739496235008195),(1663,8892402627248079315142),(1664,170849024859902946555495235588),(1665,343046002946027553440292292667659571765401),(1666,9002857885317668946084),(1667,72846562340430663319314588),(1669,1071983718196175011),(1670,8818561578617231671459),(1671,9371954915616207380573),(1672,4685968444013859799065),(1673,1540282754305286169),(1674,9187577545777181294761),(1675,1099002568590680211),(1677,8560293671679284551816),(1678,1117015867520950365),(1679,1098990471546839204),(1680,11437260581316170539046),(1681,139653010899039),(1682,14499618266382263214146),(1683,2842965),(1684,9187577537529703112857),(1685,186923487027220),(1686,981883681323606068),(1687,12212041833064035303428),(1688,22817767501),(1689,22817808461),(1691,1720444884228071486),(1692,102762347536944125777977348),(1693,30830375736082308503060484),(1694,12618428731513885835358),(1695,188180185373013794954013704196),(1696,25703497778),(1697,4685914399166714798130),(1698,9408960980562587304060),(1699,1630365194897940554),(1700,4605253625684767295239665572372161529819217924),(1701,229254751543349),(1702,193520556818449),(1703,6936804533563641110676),(1704,855785096552529943),(1705,210563053871159),(1706,21103076649220553042591711637287256068),(1707,13577375657530682105897),(1708,12618653910390977314841),(1709,8560329705973391835302),(1711,1531277205727256601),(1712,208915598762081),(1715,8855491107651666583633),(1717,1535780805556273184),(1718,1720444882952609823),(1719,186923487027273),(1720,871582328814331690534245572632),(1721,2801671),(1722,195720653922377),(1724,119860459299015),(1725,14499577742229806120964),(1726,14093884491596361588791),(1727,9187491959788853690504),(1729,1603340845535633449),(1730,1657386792662081613),(1731,12101424440460393652249),(1732,1135033564967780445),(1733,70125113957525223174865049),(1735,186923151171613),(1736,186923486715933),(1737,231454378844210),(1738,4103490942438558604681512558470662736918396932),(1739,58487999441028388103404535769773309956),(1740,195720318099492),(1741,1071986469458731178),(1742,231454446002212),(1743,14094897809208430526543),(1744,1720444884227678255),(1745,1585336894333091920),(1746,999920078253867035),(1747,16644915299),(1748,102266125508775),(1750,8855491120847215517792),(1751,508965585456373801),(1752,188025011970070),(1753,188026622828641),(1754,202317723713553),(1755,195719982555172),(1756,860289794953273506),(1757,9372026982009962094644),(1758,1139513522478555290),(1759,69825901224006),(1760,508965588677738546),(1761,186923151171603),(1762,22818234436),(1764,572019282264440900),(1765,76776087785532469634416786),(1766,1585320401322893343),(1767,188022796804115),(1768,188022796754963),(1769,285878490688016073626736040033316445072090396727754756),(1770,1144051206630735931),(1772,1751954682080706564),(1773,196271215050812),(1774,1715924790651093024),(1775,136353267695774),(1776,1067454278904684692),(1777,13624737991),(1778,927840490963058740),(1779,572025879401340950),(1780,208915598368813),(1781,34897589212001704645165698500718249831840373325828),(1783,118479416146543790858043398),(1784,114857251139427585899315380),(1785,1896077572711030825),(1786,22818824212),(1787,1715923141249425482),(1788,27717787670),(1789,1004406083547381919),(1790,186925365960777),(1791,1878069770264698933),(1792,229256563753010),(1793,8560262138234951237701),(1795,589316889317888796777419940003),(1796,7158066364011812626543),(1797,1585336894333091872),(1798,1148547113099509926),(1799,121506236637330),(1800,463922443363737653),(1801,1139515171880190122),(1803,188185324230183448801647394820),(1804,188022797033503),(1805,208915598770253),(1806,115463853326510728799469599),(1807,5050909321196418182810300444950690),(1808,8301890620464873996441),(1809,1630372891680661546),(1810,102266259726501),(1811,69520023853916902279889046),(1812,96217469214866),(1815,210015244632155),(1817,73752260351253334273065112),(1818,15533743830464899809305),(1819,1040442028197167250),(1820,23891640325),(1821,8560329705973458952358),(1822,4650225346454036132294450151119633031211565060),(1823,981873240057274514),(1824,130306960498860),(1825,76775645059173299799933110),(1826,3137883),(1827,229255489667109),(1829,7870515798429806254981881165643780),(1830,1121523315305259177),(1831,1603372185442721895),(1832,107212853936277),(1833,4612172441275964235802),(1834,103915929772194),(1835,6936818045462571794589),(1836,65288783480752204265234568),(1837,1044962122311188519),(1838,1860056472676450383),(1839,14093884491595489140783),(1840,57430913249739798144680103),(1841,572011034853228594),(1842,2924887),(1844,4169459615997574783049),(1846,990912328102273171),(1849,1711436585461702753),(1850,208915598770267),(1851,563012082405703748),(1853,195721459228708),(1855,837753097467387927),(1856,126459072594119),(1857,12986944728738600050713),(1858,73751264213560904868102295),(1859,4686036005156035502172),(1860,1720444884227645487),(1861,1099002568590778546),(1863,9187577554574280941721),(1865,188574633656412),(1866,1720563082667474975),(1867,837759151493054619),(1868,1540300898462031945),(1869,70124486750212318741995656),(1870,117269973957713831009583108),(1871,94569275646117),(1872,940942033257674580739329335403),(1873,559603305986690145413538037923),(1874,572025879401340998),(1875,8781713157805590405283),(1878,188026622582875),(1879,188574767783998),(1880,4685909895567825682454),(1881,12987079853770187432016),(1882,9002839869819445551125),(1883,11437553315291949621286),(1884,188022998556742),(1885,12618716999269472804886),(1886,1116993324109840424),(1887,8781690634858308944030),(1888,1035941175671111782),(1889,8855509136350269907053),(1890,8560262138234951712904),(1891,70126184012813181226860680),(1892,1135020367473262716),(1893,9298167941526634250437),(1894,131956429430987),(1895,1135030266232447132),(1896,76171182081805395611500753),(1898,123159933067357),(1899,563012082741248068),(1900,14020669542274463408220),(1901,1080966173539803194),(1903,67103463608383188885553298),(1904,563009333626634290),(1905,563012082405744690),(1906,8855247873140889280564),(1907,94905288791508336031121434),(1908,1053963822665654466),(1909,71335294344902343740719266),(1911,25569247302),(1912,873787398823288983),(1913,4685968447312394436646),(1914,112712022794402),(1915,108313976283283),(1916,1076460377775333538),(1917,574474001000288147571924598946),(1918,8781695141206715383966),(1919,9408884439712907468966),(1920,1085494517682479270),(1921,74055377407511161772409019),(1922,138555176222832),(1923,269893900405549592242462785540),(1924,860282098304696475),(1926,8080529691030267969695),(1927,139101912670395),(1928,13691756731),(1929,1148531167496462499),(1931,75264635128894884081377443),(1934,71032583247640519694049452),(1936,8523224525002509721750),(1938,102816619372694),(1939,71939794188730202393526444),(1940,1080961229026295973),(1941,71939646596776409353871518),(1942,1878069771338784859),(1943,92370051023005),(1944,4949363559935925738530310989193362),(1945,127008827957394),(1946,589327771199949475862355165379),(1947,1040435979809628329),(1948,7342702750563246543845719276347490),(1950,1085498917339250839),(1951,1076489519061254295),(1952,113262516953269),(1953,1144027566728003710),(1954,574474002033256276653447127206),(1955,8892371099299022782633),(1957,1040432131183288470),(1958,72241878051680066983215262),(1960,9408668240539762811033),(1962,12618410716013783662650),(1965,927842140230459543),(1966,8560226110537645736072),(1967,1022418282630906004),(1968,574472490285780533497394913416),(1969,8892371076208338976904),(1970,12215083159),(1974,628946084140266739667064602770),(1975,9372081028500267327595),(1977,986394981894971547),(1978,563012083009724484),(1979,9298276037814302539844),(1985,604171565363310550058253123730),(1987,579423041886100376784526074018),(1988,1139544861982818491),(1991,12544930007581606256708),(1994,1080990367828803655),(1997,76775645036653097337471014),(1998,139653010940079),(1999,1099005316765728931),(2000,1144046261780742239),(2001,12618716960788445118558),(2002,1035951068121186399),(2004,1144052858850607199),(2005,623991299749885082857206480954),(2009,14094393464882962882654),(2013,628949711139082007739427618984),(2017,628946083992661239888824565885),(2018,990912328102305951),(2019,9372063014105919160488),(2021,1062978719843868847),(2022,115461787800176900076199998),(2024,927846539149467806),(2026,138554573144173),(2027,589329282504779927391449628818),(2031,1121524415488213170),(2033,1144052860462170342),(2035,1711499815500619836),(2038,120410684645538),(2039,115460680734267066616111163),(2040,9372026982006338330733),(2041,76776087785508279439130748),(2042,8707921672961711890605),(2044,9002835366219215044756),(2046,120410684907682),(2047,9408830389920309264546),(2048,628946084140266739667870007454),(2049,228706942173246),(2050,1139511873076895892),(2052,114856808138313647308800092),(2055,999919527357079706),(2056,76775977100566077822804142),(2059,7158192485145163088018),(2061,9371954898027645567102),(2062,73753145984136000673587359),(2065,42207857228854686786719680753169031342),(2068,9297996782744386895935),(2070,102816351060133),(2073,65289410679062857514164372),(2074,12544920976194840526916),(2077,114856217815451453128179771),(2081,13577366650333441122352),(2083,65289410679062857379946644),(2084,115460902113240587350884446),(2085,115461271246282647860666462),(2086,990912328102043799),(2088,106663500767381),(2089,1062978719843958959),(2090,136351656140851),(2091,139654621560927),(2092,1135030263882686522),(2093,115460902284379575905411174),(2095,8855274923878597517424),(2099,1135039062526001245),(2101,75264635227975175596474516),(2102,1121524415823651010)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474167 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3c31282f30c19 0xa3c3198a6d140e 0x1ef44bb8fbb0406 0x29cc7d48b508c67) (w 0x32fc50286251a13 0x1ef44bb86331452 0x297c66a905a8c67 0x15b46cf8d3892ef)) (q (w 0x297c4a48fa50c1a 0x27f451082f319ab 0x2bbc48588bb12ee 0x241c44c8b831202) (w 0x362452c86cf179a 0x18ce31987bd14ba 0x25de1c0838b1f75 0x294c5258afd14a9))) (q (q (w 0x1246248874c95fb 0x25dc3de863315f9 0x92319c7a90f7a 0x14e4259402586d2) (w 0x1efc319497788da 0x2bde0fc8af68c67 0x2f368298e250d6d 0x3a3a68cc0c70671)) (q (w 0x2a245074d358afa 0x148e2bf85229abb 0x358e6198b65174d 0x38d26b2cd89139e) (w 0x16fc0af4d698bce 0x327c2dc85e70ff2 0x3e8468889d28b7f 0x9523fcca4f20ce)))) (q (q (q (w 0x1af47344d118856 0x295463e8a3a9aef 0x33263eca6d14be 0x24fc3ad833917fe) (w 0x1ba25ffc3710606 0x3e846ac4d8189fa 0x3646d84d5993a6 0x36364fd89c313e6)) (q (w 0x32c2319c7b30c65 0x7fc32b4dab8bce 0xe246c541ff8df6 0x16e458b8c329b17) (w 0x1e8c5384b1785e6 0x375e48983f51b8f 0x1f8c53f81ff0f89 0xa8472041ff9536))) (q (q (w 0x6260c48e3e9bdb 0x315a21bc4e7086d 0xdac8024c5780f6 0x11963aa84649c0b) (w 0x341a2c7c4e70b1d 0xc0c72b4d078c7e 0x326e3af8c9a9c2b 0x3c5a5edc63b17b5)) (q (w 0xbcc7734e2b860e 0x30de3298c369c5b 0x21d2264c2e70991 0xbcc4b748758e4a) (w 0x38c62d48bea92df 0x2f8a71fc0171df5 0xc5c0264be38022 0x2a5e1828a96809b))))) (q (q (q (q (w 0xa5a4bfc05f12fd 0x44015429780ee 0x2b63af80ac8057 0xc920b1c30502c5) (w 0x21413e43258eae 0x24fe3a8893e84fb 0x39726dfc47b1b7d 0x15647034e418bea)) (q (w 0x381e3af906a8ab3 0x2fa2209c7610825 0x4fc0dc43838706 0x2fa66da8d948373) (w 0xf32482ce391209 0x2c4419643cd86ca 0x365600f8e3c865b 0x38526a6cd4d1bd5))) (q (q (w 0x1d7c71543d987b2 0x30de3998c369bd7 0xa5a4bfc3e312fd 0xc4c19242978336) (w 0x15662ac81f0864b 0xe0a209c3030825 0x1e247e643839886 0x385664f8e4a9887)) (q (w 0x1b2a253c6bf094d 0x1edc53446cb8e0e 0x1c1e5288b1714de 0x2b426e3cda11b8d) (w 0x29fa715c6d303be 0x244c6eb8ae31b8e 0x2b8e4c489b51142 0x38ac54d8d7b1b1d)))) (q (q (q (w 0x1bdc5a84d8f9a66 0x23346c78ae29b8f 0x22fc44a87071a96 0x255458b8a6f04d6) (w 0x289c5288a5b136a 0x296c31286330e0f 0x1eb47f14ae38c66 0x18cc3dc87c11baf)) (q (w 0x140c1404ae395c6 0x4400788f09c73 0x63c5914e3d801a 0x1a1c68d86090332) (w 0x3422724c57f008e 0x371c52a4e4b997e 0x1ecc7258b17149e 0x392e3d487bd0bb6))) (q (q (w 0x1ecc72bc28f1451 0x1ea43de8e4b1cbb 0x353452e4e4b95c6 0x2c046c887b31b12) (w 0x1ff445a8913120e 0x1ea452f8d4b0ff6 0x292c4a48a2105e6 0x2b8c2ed8e4b12fa)) (q (w 0x7e4246856c9c97 0x241c51888991706 0x359429d8c331c92 0x362452e87a90e32) (w 0x292c51085db062e 0x2b8c72587b30c4a 0x1894383848d8f7e 0x29a229dc48d14b6)))))) (q (q (q (q (q (w 0x29c42ed87c11b8e 0x14ec3128a5b0bf6 0x2b8c2468a5b144e 0x14ee60e8c0a891b) (w 0x2c4c5d48bf71929 0x317c48a45fb95ea 0x1c660fa88468e0f 0x2b8e23c8a830cad)) (q (w 0x22964528ab716ad 0x28142df85b91c69 0x22ec3d98b831132 0x245448989191626) (w 0x1ea450386f70f1a 0x27d44fd87bd1402 0x12422dfc6330bb6 0x15b2248c7a90f7a))) (q (q (w 0x2e0c6038ebb15c6 0x28643c68dbf122a 0x25644dc8a73197e 0x18cc2ed849114a6) (w 0x12463d987a90f7a 0x168c71285090d69 0x2c742852d16ce 0x18f40cc851120a2)) (q (w 0x181c1f7875b163a 0x33142088c43072e 0xd1c4a889b10ff2 0x32d47ce8381127e) (w 0x2bf43a683030c66 0x3f5460646078f66 0x181c72483971f66 0x176c57e874d0d16)))) (q (q (q (w 0x1c621cbc7b30c66 0x34c58e8ad907de 0x1e3448a8b831d76 0x294c5398a6b197e) (w 0x18cc2ed8491072e 0x395c3d987a90f7a 0x16fc3d987a90f7a 0x354c8244397804e)) (q (w 0x336a248ca211422 0x1ea452f84910f7a 0x176c1cb89fd0f66 0x124662083978c66) (w 0x16fe2468625072d 0x36c48248c670f21 0x297c70088a11226 0x292c6c48a5d0f52))) (q (q (w 0x1d2c3d984910b7e 0x123431985db072e 0x94415e8224872f 0x3b8c53442bd84aa) (w 0x1eac248ca6f14a2 0x296c3d182f90c4a 0x15c42f483ec8b7f 0x241c4848b830d12)) (q (w 0x12443ba830105fe 0x255453785b90d9e 0x29a43128a51136a 0x34c0fa8b2f0f46) (w 0x2bac1b587ab06ae 0x16fc50b840b0606 0x280c5138a5b0c4a 0x350a248c397091a))))) (q (q (q (q (w 0x34cc44945bf85f2 0x152a303caf51626 0x181c45a8da3151e 0x1e4438587ef111e) (w 0x10fc662878d07ea 0x26d44aa85b9068e 0x10fe6df8a511312 0x22645688bb90ac9)) (q (w 0x181e3c689151186 0xcdc05986f703a2 0x1edc1f28e0514d2 0xdac21f8a6f0ec2) (w 0x296c2df8a170606 0x289c2468a0320ae 0x18941cb849114e2 0x39621cbc39714b6))) (q (q (w 0x18942df443f8afa 0x12466758a18891b 0x33dc2dc82f11dc1 0x18ce52a8a731436) (w 0x3a2a345c31d0c95 0x22fc53c470b8c7a 0x1fec58583f7116e 0x2ff46df862505e2)) (q (w 0x185238ccb530bce 0x1e443c683ef0dda 0x1fe662f88b68e9b 0x1ae2449c17d18f5) (w 0x9cc43a863d09ba 0x13740a048758e4a 0x29e63438cf0927f 0x24fc57d4ab78afe)))) (q (q (q (w 0x4f45d880770c02 0xc4c09f893695c7 0x105c571487590ea 0x230457a8d8e926f) (w 0x68e0d1861295c7 0x36c3e64afb8b76 0x7ec0fb87e714fe 0x20c46c78d911b62)) (q (w 0x22645c18c071c56 0x30fc23c847b1186 0x36e60885e70c4a 0xd5a317c4790c5d) (w 0x2a9c13c4bb98616 0x26741ee8c80954f 0xf765e080110a22 0x3b2a4cec5950769))) (q (q (w 0x309c05790532046 0x1822057c55b09ba 0x141c0c2828b19fa 0x156c05786eb18f6) (w 0x31ec55c40af89ba 0x38c0584ab98dd6 0xbf43e64bf7818e 0x256e4ad8a6a981b)) (q (w 0x158c17e82fb1089 0x32c2422c8990ff6 0x2d0c2b248a39146 0x16e42f38791184f) (w 0x317e2f38fb29883 0x2bbc48387751fe2 0x16e42b288951132 0x7d44528eba98cf))))))) (q (q (q (q (q (q (w 0xddc5908bb901a6 0xf32452ca7307fe 0xbc45f988a11682 0x1a1c7248d02879b) (w 0xe3406d89ef1903 0x229424883cd13ae 0x29ac65f82391472 0x29cc7d489b9131a)) (q (w 0xe4452e8a0512b2 0xfea06dcafd072e 0x2d4c783817b0572 0x1de41d186131786) (w 0x24540ab8b111776 0x2e0c57a8b13116e 0x16e42f38db11142 0xeec3bd8ba6914b))) (q (q (w 0x405c0728c6113b2 0x318659083ff01aa 0x1df42f483c703fd 0x24242b88d911b86) (w 0x2abc56a8b471602 0x27c460a88bf118e 0x2cbc23c847b18c2 0x26f453686250d9e)) (q (w 0x281c52f895d1322 0x34c0fa84e3114a 0x2c845dc870b00b2 0xd041ff830b06ee) (w 0x1ecc57e85b90722 0x2544662871883ff 0xd1c50089b1130a 0x335238cc5b919d6)))) (q (q (q (w 0x22d448989071132 0x1b3c7008bbb1142 0x27f452c8a1105e2 0x2a7238cc5b90e32) (w 0x11841e483c70d12 0x2be42f285e91136 0xd946298ba70f8e 0x34a43bec9d9017e)) (q (w 0xbc431286cf0716 0x26f45368c7d1436 0x297c111895d1322 0xe440ff8719140e) (w 0x2bf406d85b9072e 0x138c45241ff8f66 0xddc590805901a6 0xe4438c834107fe))) (q (q (w 0x167238cc7b315fa 0x305463d88bf1bf2 0x2bc63089f1042e 0x164069806309aa) (w 0xffc1bb8b211772 0x1ecc57e85b9072e 0x2be53686cf14be 0xe2c1788c810ef9)) (q (w 0x1b3c05782231436 0x26f45368c7d0c4a 0x1c6452f895d1322 0x1d3c3a88753004e) (w 0x2bf406d85b903fe 0x1ea43d983970722 0x317c3458a06815f 0x241c48088c315de))))) (q (q (q (q (w 0x183463385b90eea 0x1ecc7ea8afd01b6 0x2be3d480af176a 0x2c743858caf20a1) (w 0xc141e7833907fe 0x2b8206dc75f0702 0x275c5458bf307de 0xfbc77941ff8146)) (q (w 0x23ec4f783b103fa 0x32fc07f81ff1a52 0x155c5398fa91432 0xe5c18283cf0672) (w 0x2bc3d9875f0702 0x3dc0ab8f0681ff 0x1de43ba85710746 0x1b647d089070b72))) (q (q (w 0x22d44838b330eea 0x2bd444c8b47155e 0x16e42b288951136 0x74418b839101fe) (w 0xf3c19c80b30aae 0x1d7c1c08397060a 0x3de05787b315fa 0x1b3c2b28b651775)) (q (w 0x2bf452c8a5d1b12 0x2a8469488fa81ff 0xffc06d8bff0762 0x155c07f80f707b2) (w 0xf3c19c80b30f66 0x1d7c1c08397060a 0x2be3de87a9015e 0xd6a06dc99d1fe9)))) (q (q (q (w 0x39b207bc0390076 0x7fe3c18f0f09aa 0x2ae210bc50708d5 0x2d2c65842238542) (w 0x1114762446b8c2e 0x3ba42cf468b8972 0xde468a47198b4a 0x12e427f82808efb)) (q (w 0xb241d847838976 0x1b1448d48a58586 0xeda4cec7790eee 0x36dc52e499b9336) (w 0x2b8610882529543 0x13ec08c4b2f85ca 0x4f4038814104f2 0x94a5ffc07900ee))) (q (q (w 0xd946074c15844a 0xbc45028a1913ae 0x1dd2607ca051432 0x17c375496d92da) (w 0x2812630c06118bf 0x27f64fe8a071dca 0x24fe03b8079127d 0x4f45738bb100e1)) (q (w 0x12445084c67927e 0xd1c4e944919436 0xbc419349cf939e 0x31f63df80ae864f) (w 0x10fe1c681af087d 0x9bc13285c700e5 0x11042cf42658a42 0xa7c0f8444184ca)))))) (q (q (q (q (q (w 0x38f40128de49903 0x20d2012c8bd109e 0xbc46a048358626 0x186c1888072909f) (w 0x18b435048bd9336 0x32c64e789d6992b 0x28c265ac2bb0761 0xe3c67642018402)) (q (w 0xec3374cd58d0e 0x14cc3374cdb890e 0x14ac33545338cda 0x2b1c66d4ceb8a5e) (w 0x19aa66dc67d090e 0x35da676c66f17ce 0x6447c88f10de2 0x18e4311885f11ea))) (q (q (w 0x128c129485f8c76 0x189c64448f18ee2 0x3e842868a0091eb 0x2a3413680da8a1b) (w 0x172c7878aa30b9a 0xdc76684b681b7 0x14842ce8f87007a 0x1cbc1bd8e2891f3)) (q (w 0x3c32551cc9906ae 0x33c63398fd70392 0x19ec4ca821b1545 0x7247868efc932b) (w 0x2952551c66d0432 0x120471f4cf79b5a 0xf47668cd89a2b 0x14842ce8f8710be)))) (q (q (q (w 0x18dc31d86390eaa 0x24ac00c4d2998fa 0x3c71e88851d92 0x350e2438fd70e42) (w 0x3a6a9cf4d1fad 0x2d6a6b2c6150e42 0x4dc2cd83b10a16 0x1cbc220826508ca)) (q (w 0x3db4233875b19e2 0x19ba5adcc7d064a 0x1cba6c4c67d0426 0x363e337866b0596) (w 0x354a6d6c0111a85 0x6c008800f007a 0x3ea6dbcae718ce 0x3b2c768803d006e))) (q (q (w 0x1d5431c863b10be 0x61430a8074806f 0x59a07dc5210e3e 0x2f6c64c83570a5e) (w 0x36ec6bb41678436 0x35de4fd8a0113ee 0x1e42ad82090b39 0x36c449420980f6)) (q (w 0x3dd45394dc799a2 0x37e652a8a6d14ce 0x19bc714d0111a85 0xec01e896900e6) (w 0x61478e83d1195e 0x4f43d9852118fa 0x1b940f74e3f8b3e 0xf446c483b1205a))))) (q (q (q (q (w 0x9943d985c7088e 0x29347528a6483df 0x24247f38c0e8b8f 0x236646c88db0fca) (w 0x303e7ea8d470b8d 0x23646078d4714cd 0x1bb4681846d0a1a 0x2cc433e8cdb158e)) (q (w 0x7440f985590716 0x10bc10c80630776 0x3db42708ac30762 0x400413281ef064a) (w 0x167c25f813d1c7e 0x1ecc2908c7d0b3a 0x25a47148d5283df 0x156c63e8fed007a))) (q (q (w 0x31f46338d650433 0x9960f787b30a42 0x28644eb872d1409 0x1d1c63c45599f52) (w 0x363419389cc8e5b 0x2bbc5f2872d0bce 0x240444c87e51706 0x171c2ac8cc9120e)) (q (w 0x23c2438b5a8e5b 0x7bc2ad87510a42 0x23663d982650dca 0x7cc4b4c38b04a5) (w 0xf3c78883d10932 0xb1c22083b10b36 0x19a439782c108ca 0x236433d8d8f1546)))) (q (q (q (w 0x156c1328f6d0dca 0x148463e81ef0eb2 0x19f447c41ef8f66 0x18ec31b8d2910be) (w 0x148463e87550c72 0x3c44730867284cb 0x13342958bdb0cfa 0xf4603d852f19d6)) (q (w 0x142c29485250cd5 0x110629981cb1e22 0x28bc51a8bc51465 0x2bbc24cc45f08cb) (w 0x267442fc90107b6 0x7347ea83bb079e 0x14a4292867291b3 0x9a403285258a16))) (q (q (w 0x19f446c81cb0762 0xc945d584670882 0x3a1a134c7b30dca 0x23e65268a651236) (w 0x28644f78daf1409 0xf6c4ce4b5b94d6 0x37e47ea88f916b6 0x72c22885570776)) (q (w 0x59c56386ed0e02 0x120c57285330882 0x168409b82690cf6 0x3db419286e507a2) (w 0x1e403d80fb0412 0x14843d9826503de 0x19ec6d640fb98fa 0x319c4498db70036)))))))) (q (q (q (q (q (q (q (w 0x3ec63e87b315ce 0x84c171824e82cf 0x117c1ed41ef8716 0x2b0a104c1f103de) (w 0x2bbc2324269860a 0x7345d089010412 0x11b42408bab0b8e 0x1dd2104cfd51b1e)) (q (w 0x19ec5d581cd10be 0x4413482090cfa 0x169c7b68bff0ab6 0x2b9c07d817d1faa) (w 0x8260b38c7d0f66 0x159439680bf13b1 0x15643ba89071132 0x7cc0138cd50a1a))) (q (q (w 0x164c1dd83cf1f3e 0xb1c4ca83b90762 0x19a439782c11a1a 0x363c551846d090e) (w 0x1ecc0be8fd50b4e 0x7ce188801718fa 0x33c41d882c70e5d 0x19ec5d5848711b2)) (q (w 0x5c18881f30cfa 0x1ecc57381670412 0x31f20b3c0fb18fa 0x12145424037806e) (w 0x3ff47b68ecb03e7 0x2eaa104c03718fa 0x120c66c43d191b2 0x3c4428083d107b7)))) (q (q (q (w 0x15543d981cb041e 0x164c7ef41cb802e 0x19f433d83d10766 0x82418881cb0a66) (w 0xdc07d81671b8e 0x3ee63e87b315ce 0x59e01d803d0cdd 0x2b3207dc7bd01f5)) (q (w 0x1e3a0e5c55d0626 0x189c220c69f1092 0x1cba232c6f10d7a 0x2afc336450d859a) (w 0x59a396cced1692 0x350a424c55b0aba 0x3f2c0b881b900e2 0x13ec26e88930bb2))) (q (q (w 0x1ecc07d85a50b3e 0x2a520dccc7d0cf6 0xeb46a181851126 0x3ec0dc813d027e) (w 0x6e663e867b0f66 0x156c2ae80710431 0x1cb480087b30372 0x3ec63e84030802)) (q (w 0x6e42018fd08373 0x2b0461a41b981f6 0x18dc01b8265027e 0x31f43d981b90eaa) (w 0x2b341d58074806f 0x16720dccffd0396 0x72e66884db1126 0x1214227421998fa))))) (q (q (q (q (w 0x169409f820884cb 0xdc7fe81b90432 0x14ac70f41b981f6 0xffc0dc852f19d6) (w 0xdc03d80fb18fa 0x14bc2958bda8373 0x5f41d68ea28413 0xc44134859d0b4a)) (q (w 0xeb638f8aca8757 0x226457784990ac5 0x12663ba89071202 0x1e3c3c885e719ed) (w 0x7343ba890115de 0xf6c295cfd51756 0x33ac107859d0b4e 0x3b2c7688c7d0a66))) (q (q (w 0x1994331853690bf 0xeae63e867d0756 0x246c31386f10881 0xeac25f852b20ce) (w 0x3f5442f867b1756 0xfbc63e8ed10432 0x3ec3d981b9006e 0xeae26d83ac8433)) (q (w 0x245444c8af72069 0x35da1d6cdf90f1e 0x189c378878f109e 0x734833891b0e8e) (w 0x247a220cbab0a56 0x11441d6852b871a 0x2b94376852919b2 0x70c2ab84410906)))) (q (q (q (w 0x1ec03c8533041e 0xeb663e83ab0ea2 0xc642cd85930a49 0x79c0e181c5076e) (w 0x1b941e884410aae 0xeb433e867b20da 0x1ecc1ff82190756 0x31f40dc80170622)) (q (w 0x3ee01b80fb07de 0x176413c81730c35 0x169427d87b302fa 0x18dc03a813f0a42) (w 0x3ec3aa86390c76 0xde63e803700f6 0x281c53386270c65 0xde3de803681f7))) (q (q (w 0x5ce51a86f11465 0x33c201bc7bf006d 0x4c03b84030e5e 0x1fea0dcc311002e) (w 0x866461864f063a 0xc6622f8ba71391 0x28ea18ec2790c35 0x340b343ad9aea)) (q (w 0xf2220c5fd0cea 0x9cc35c883509ba 0x2a9c1dc45258e42 0x137411188bc8b27) (w 0x1c8413986b90b32 0x121c68542238036 0xee439682cd0cf6 0x19aa137c00f04de)))))) (q (q (q (q (q (w 0xfac30dc5310a6a 0x18221f5cc7d006e 0x1d0410f463383e6 0x18247ce88d907fa) (w 0x18cc7b6813f1756 0x19ec33e80370f7e 0x31f41f586e5000e 0x1c1888fde800f)) (q (w 0xf441db400787d6 0x9bc1fe85f90392 0x156c2ae85971eda 0x19f433d80070eb2) (w 0x1ecc01b8c7d07d6 0x17e42928440800f 0x17e43968ced1aca 0x941ca843e84df))) (q (q (w 0x88c0448bc10a22 0x17e4137867d0cf6 0x9663e82690f66 0x3f7a044c61b0c11) (w 0x19f41fe821f0616 0x31ba134c7b30446 0x2f8c00c826f8a8e 0x3471e86ed0b72)) (q (w 0x221475f8ec90022 0x224111867b04d2 0xdc00387b3004a 0xeac007402598fa) (w 0xdc63e8223004a 0x1822012c0070f66 0x15743df8abb0756 0x31f400380250ab6)))) (q (q (q (w 0x12640e64007806e 0xa2c2d38fd501f6 0x17f46c78481088e 0xc943d980791516) (w 0x1dc0cd813d0b26 0xdc003829718fa 0xe9c1498278804b 0x19f433d83d11bf6)) (q (w 0x63c2fe8077004a 0xdc003819b0f66 0x3214551402598fa 0x1cbc00b83110372) (w 0x92044c07700f2 0x31f404485930eb2 0x1c0cd813d00ee 0x2dc45b54025806e))) (q (q (w 0x245448988991626 0x314c4ec40898f1a 0x3b40448a071436 0x3c443d08f030a56) (w 0x176c240844f0a0a 0x1bb42d3813d1516 0xa2c0be8c7b0d62 0x17f463e819b0f66)) (q (w 0x9426e8037000e 0x28ec36788c48113 0x311452a8a6d14e6 0x6e6612878c831f) (w 0x140466c846d1701 0xa2c72485a70aaa 0x2cc0b784d501a2 0xc4c058834b00b2))))) (q (q (q (q (w 0x6642ed808900e2 0x2ec463e8a8b0bfa 0x1c0cd813d004a 0x30ec1454059806e) (w 0x1592044c4dd089e 0x28e45298223967a 0x88c51d426994d6 0x9a40dc8a5514da)) (q (w 0x2cc1dd828b0b4e 0x20d4058834b0d5a 0x1bb404480710626 0x1ecc0cc85db0cd6) (w 0x4f40128bb118fa 0x1c2fe80590336 0x1bb40c74223806e 0x169c0be8c7b0d62))) (q (q (w 0x11b424384470516 0x1e42ed80590446 0x1c01287b30bfa 0x31ec3584059806e) (w 0x224145866102fa 0x3f7c1898abb09ba 0x1ecc2fe80590cf6 0x4f40128bb118fa)) (q (w 0x110c01b80070336 0x4f40cd80251762 0x164a003c037000e 0x9603b80710626) (w 0xc72003c7bd000d 0x164c3d9841f02fa 0x3e7455d813f0d02 0x18ec31c8757006e)))) (q (q (q (w 0x1efc63e80070c6e 0x4f40cd802480b3 0x18e431d863700b2 0x1e63e8037000e) (w 0x1ca40398481130d 0x3c4c3948aa2804b 0xde31d8311001e 0x247a02cc91b1701)) (q (w 0x1ea40034089870e 0x19c431b872e831f 0xf401d807302ce 0xa5e39086b88447) (w 0x33b218ecf31124d 0x28ca192cceb088e 0x3d121cac6f118e6 0x21a21d3c21506f2))) (q (q (w 0xc2456143ab8e42 0x186c67585a487a3 0x31f430d81ca87d7 0x10fe4618b328397) (w 0x261a220cc0b13ed 0x1b145374443888e 0x9bc537449994c6 0x9be51b8a5114d2)) (q (w 0x42292c1ab18c5 0x1e1a0f9c63903e6 0x40ec50f463389fa 0x1ab62068a7c8ceb) (w 0x1e865358d4714c9 0x20d631c863b00e1 0xb9c219823d0545 0x9be7ea826e847b))))))) (q (q (q (q (q (q (w 0x1c62427c40f1d7d 0xa7c3a4413b8276 0x95242fc2e904aa 0xd62174c2e903d2) (w 0x24dc6ef486986de 0x236633f824e917b 0x24de213842d1cb1 0x265631c863b00e5)) (q (w 0x18424cec481089d 0x2cfa275c4f109d6 0x344c4ea44f1932a 0xa545958d8b142e) (w 0x19c423682df059e 0x19fc109866d0eae 0xf0451242cf8e52 0x338a16fca6b1402))) (q (q (w 0x2d8452e49f78712 0x4ee09d841a94fb 0x106e5258ba3145d 0x1d642cb8abd1fd9) (w 0x2a0c63a8a168b2f 0x15c434b80d303ea 0x26d44aa88a1119a 0x18b461f847908f6)) (q (w 0x16641dc46978dde 0x1cc339844f0586 0x2a2c09f8fed132a 0x38da1dccd0b060a) (w 0x33941dc842f0122 0x39ec22c8a0303a2 0x262433f89ed188e 0x2c21dcc451136a)))) (q (q (q (w 0x94189813f1862 0x55451b83b9006e 0x13ac3098c0b0166 0x22645c188bb0aca) (w 0x1dd4483890b1186 0x3ddc53786bf0b72 0x165c5318a6914a2 0x103430085ff0bb6)) (q (w 0xde3d187290f56 0x24c439847d0add 0x11640ed8ce50fc6 0x194c33f89ed1cf6) (w 0x28dc4da898912aa 0xb8c10988d88773 0x13c4012442f86fa 0xb3c13d40258e52))) (q (q (w 0x1ca420682e30426 0x11646728e7a84f7 0x24413d89ed059f 0x5541dc80250026) (w 0x18443098a370a7e 0x22ec2b28c0b09d6 0x242c46188991706 0x1afc2dc8775120e)) (q (w 0x29a45288f7714de 0xdc4c489b514c6 0x963d187ab0bb6 0x29a47398b130d2d) (w 0xde5318a6f14a2 0x296c1cb87a30f56 0x1ea420685db004a 0x285c17c8e00804b))))) (q (q (q (q (w 0x2f7a13dc875144e 0x14fc041815702aa 0x2fcc308861301be 0x9ec45088b50ae2) (w 0x262415285db142e 0x14fc643427b8b72 0x184c049817901ea 0x22ec2b2856f0c22)) (q (w 0x241c48588991706 0xd04403846d16e2 0x29a453785b904f6 0x18dc4c489b514a2) (w 0x1c9415285db0f56 0x21d41cb80250f46 0x19f41d54025804a 0xc464340938c6e))) (q (q (w 0x32343d480248063 0x111c76f40258f52 0x1e0409a427b8ab6 0x157431b86b31192) (w 0xee67668f5c826b 0x331a0e3c1c703e1 0x9435644eb8c4e 0x165e2f48e1889e3)) (q (w 0x236c44684371809 0x17942f489090ede 0xdc7bb8e730d7e 0x29444da898914d2) (w 0x3ae201bca6f14c6 0x21142cb87f307da 0x241c17e82fb1706 0x255424c8d610c1a)))) (q (q (q (w 0x18b42dc89b51312 0x285c2ccca6f14c6 0x105401b871b0832 0x294452d839710ea) (w 0x942c387a309e2 0x13c463e4415854a 0x117c51b4415882a 0x18ec107853289e3)) (q (w 0x17fe62c88488bcb 0x180636182d70e71 0x18b618180e710d1 0xeca34bc29504f1) (w 0x249a356c13d082e 0x3272361c74f0c76 0x4f435685930436 0x18322c9c40b0616))) (q (q (w 0x164c1ee46ad8c4e 0x1e0c13743dd8682 0x161402486630cd2 0xc0c79b862d06ae) (w 0x1c9c376840b06d6 0x288a137c7ab17e2 0x8922c9ca1305f2 0x1ab2316cd8b0386)) (q (w 0x285c5458a0305e2 0x1afc6ef83dd027a 0x1eac3cf8a690e4e 0x29bc5318a51082a) (w 0xf763d18025080a 0x1afc73986891211 0x298c5288a69006e 0xf7452d87ab14de)))))) (q (q (q (q (q (w 0xde3d18587080a 0x29a435f84eb142d 0x3af21eeca6f14c6 0x27541ba8f51188e) (w 0x377c1378a031ac6 0x230c1ee8bf10e4e 0x1eac5348e73120e 0xdc1cb8a270ca6)) (q (w 0x29445318a6f0b72 0xde20a80250f46 0x14840ff86af01b5 0x36e09e8bb100e2) (w 0x263c3c0826d0d69 0x136c5658ffd1ffe 0x18f45db41ff8e46 0x24fc20b80da84df))) (q (q (w 0x23da06dc1ff1bbe 0x4dc09f806504de 0x3ff47ff85a502fa 0x22f439184db1596) (w 0xdc20a802501b6 0x1be438e884e81b7 0x327c4198e1483ff 0xdd60598cba84df)) (q (w 0x300c4c98da90cd9 0xf7626d8637158a 0xe5c31b841503fd 0x7fe01b80db004a) (w 0xf745bb87a30dd5 0x1e426d8cd11806 0xe5c38e863703fe 0x96012803701b6)))) (q (q (q (w 0xde0be8c7b0b21 0x3b82012c7a90049 0x7fe17c80db8c4e 0x386a012c7ad0049) (w 0xb3c67343dd8daa 0x3252167c6bf0d8e 0x1c9420c441584ae 0x2554367811e882f)) (q (w 0x296c53489b51312 0x189c5ec8a70823f 0x10dc0db8d2e8833 0x3724325853f08b2) (w 0x230c35e86270e6e 0x351c48b8c4d122a 0x2f9448986cd1592 0x161c5288baf0de2))) (q (q (w 0x189c50b898912aa 0x29a42ed8be51226 0x1ee4531802514e2 0x1bc46a341b794de) (w 0x289c4b78a02886f 0xaa414389ae89d7 0x40cc7a141b5836a 0x24c0e589ff0166)) (q (w 0x1b3c07d8f8f1792 0xc9c4ec87bd14da 0x30cc48388990fca 0x1d445798a550b72) (w 0x1d4c3a783a71436 0x28ac3ae8a730782 0x31f44268027000e 0x1720e5c7bf0716))))) (q (q (q (q (w 0x15c202ec60b1a46 0x56c54842a9985a 0x8543ed4521812e 0x6ac65d45919952) (w 0x2942356c0e30d13 0x166650b8a5b0b32 0x1abe244801501e1 0x3c40f2820d04a1)) (q (w 0x3f8a363c039041b 0xbac1c4871b8b6e 0x29c44518a5a8e47 0x1cc4691863114c6) (w 0xf4223847f04ba 0xc2418183051316 0x235c391857b0eb2 0x10ac2188bd50a46))) (q (q (w 0x34c1c482eb05c6 0x89403b80f08e47 0x1aba392c3090606 0x1abe112807b00ee) (w 0x844288847f0d8d 0x1c943578b1901ca 0x1c8c1298d8b0386 0x192391c389008e)) (q (w 0x13fc392c3e11a9e 0x235c25d84b9035a 0x10ca393c389008e 0x1dc17182531692) (w 0xd54112472980f6 0xd5639482530866 0x3dc5b38751089d 0x201e1c480e50606)))) (q (q (q (w 0x2ac2db85a50ba5 0x3d9407881750612 0xa0403c8527100e 0x4142bd8389094a) (w 0x2b3c3c08f268503 0x65c39887c31766 0x11a400a80f100f2 0xee414084b708a2)) (q (w 0xd540ba82eb0b4e 0x11c1f080650e52 0x40c082857b0712 0x3d940f281e90afe) (w 0x3b542d48a468503 0x94c1658224894b 0x16dc7f182eb0e92 0x118c28380390612))) (q (q (w 0x154c39181e5096e 0x3942db8fe30d0a 0x15fc1c480470612 0x1c8c25b48078206) (w 0x20ce02386850aa6 0x149412487231ec1 0x38143ac80f1032e 0xe2402383e50b6e)) (q (w 0x79440380390206 0x118c4198fe2909f 0x15fc4038039109e 0x1d22403c1e50206) (w 0x190435686df07d2 0x201c2a98bf90072 0x70c1aa83e107c6 0xbac34288571b16))))))))) (q (q (q (q (q (q (q (q (w 0x4140818389008e 0x19063ab871a87d3 0x149412487230501 0x381418480f1032e) (w 0x201c7f183e10b6e 0x15fc08183e90c82 0xf947f142818712 0x15fc1f48281066a)) (q (w 0x362a140c3890206 0x30e479a43e98856 0xe0c01c875119fa 0x102c0728ff901aa) (w 0x1832320c3891ebe 0x29ba38dc2f90c4a 0x1de2391ca690d9e 0x1c8c38d48079daa))) (q (q (w 0x29bc5138a1714a2 0x1a14250864114b6 0x40c2bd83e90952 0xf3c1f282810afe) (w 0x29ec59c43e987c2 0x29a45228a6f1666 0xfa40e887ab14b6 0x942bf83bb07ca)) (q (w 0x399402d43e98502 0x291452d8a511666 0x34c320ca6f14d2 0x1eac19a81d1004a) (w 0x15ec08183e90f46 0xa0614083890afe 0x38c0388f331c75 0x1e121f4ceff0a22)))) (q (q (q (w 0x103c0788ae50612 0xfa411d84330f32 0x11c41c81050e52 0x19fc4b981030712) (w 0x16c52843e98502 0x201c4838b83148a 0x34c391ca6f0e37 0xfa41dd83e5004a)) (q (w 0x1c8a1f4c57f0af6 0xfa419a83bb07ca 0x15fc0698389004a 0x1c8a1f4c1030af6) (w 0x2e3c1dd80d30b46 0x19ac38a87c28f0b 0x1ca419c85110e9e 0x2ac05485b70f0a))) (q (q (w 0x141401c83090d5a 0x15ec2bf8463092a 0xe240238839020a 0x40c14083e90cfe) (w 0x12562a684b68153 0x8ec33747858906 0x3ccc21984810f33 0x1444071819700e2)) (q (w 0x20e408283350e52 0xa0433f8389008e 0x156c39148078206 0x1c479984811ec2) (w 0x94a419c0d301c6 0x1e12427c21305c6 0xa0433f80470152 0x12dc2a787c28153))))) (q (q (q (q (w 0x5418485b708d2 0x14442418b6f01e2 0x2d9a234c67f109e 0x8ec337874f0eae) (w 0x2a41f08469066a 0x15ec2bf85110906 0x19fc42783e90206 0x2a602383890502)) (q (w 0xeec1f2883307c1 0x20e40548079100e 0x15fc2bd82810cfe 0x192054c389008e) (w 0x13fc140c3e1172e 0x120406584bb0972 0x65c0d5807111ae 0x11c41c80a901c6))) (q (q (w 0x3c21f4c67f0712 0x31c294868b16aa 0x144424187270976 0x11c33f884f07d2) (w 0xd521f4c0a90712 0x118c1f0806505ce 0xb8c5704355a0a2 0x12e423f851101e2)) (q (w 0x404106905106aa 0xe2402380c70196 0x1aba078c3e90152 0x362c12981e50422) (w 0xfa41c4804705c6 0x94a106c0a90e4e 0x4c07282250862 0x834288847f0d8e)))) (q (q (q (w 0x11c07888d70e4e 0x3c61f480a90712 0x12445c0894720b1 0x2ed432087a91a46) (w 0x41341d98bcd0f0e 0x1f442a885010a06 0x11b4740844700ca 0xcbc0f483330662)) (q (w 0xd5415e84b903a2 0x6440cb80d320a2 0x39c0238079162a 0x235c06580b307d2) (w 0x2a41c480f10356 0x83400b8ec6841b 0x2a402380f100f2 0x1d847c140f187d2))) (q (q (w 0x8360f2830707ca 0x154425a85550c41 0x1c6c1e1811e8423 0x1bb45378a27129e) (w 0x9043cf83b3039e 0x5dc7c184330e9e 0x1f0c0f28307002e 0xeec391411f841a)) (q (w 0x2e3c2aa904d023e 0x6640cb8f6501a6 0x38c208fc20d002e 0x5de522805b185a) (w 0x29421aac4a50ac9 0x11a6826817782ee 0x12d429c8ecd0a02 0x34c00b8211023e)))))) (q (q (q (q (q (w 0xa040cc86870d0a 0x13dc234411f832e 0x12d429c85510a02 0x34c08f905108c6) (w 0x47e0cb82810d0e 0x9247c182ef1911 0x2a342198d23176a 0x8461f287610f46)) (q (w 0x2b544838bbb14f9 0x1bb41aa88951132 0x1b9454582770d72 0x142c35d821114a2) (w 0x1dc7b28621209a 0x65c14080630332 0x9de67a8a708423 0x1e8c5778d231dd6))) (q (q (w 0x80c2e98565112a 0x2b3c2e944698b4e 0x50600b84690282 0x14240a085cf1bad) (w 0x122422380170422 0x11b424b849d1d02 0x32c1408063023e 0x6ac0cc88d70166)) (q (w 0x1e403b80e3032e 0xfa40548389008e 0x3c43438f650d0a 0x47e012802881c7) (w 0x5342ee889f00b5 0x67c0d78a51148a 0x11c0718e590283 0x47c05480d30712)))) (q (q (q (w 0x38e1f480f10d0e 0x34c1c4814111ad 0x3c4343811f0152 0x11fc25a414187d2) (w 0x405c1c1828108c6 0x5dc205853901aa 0x34c1c480471fc6 0x1a1c08f86850152)) (q (w 0x38c07283e901e2 0x3560a081010196 0x118c7a0847f19bd 0x7a412480650866) (w 0x1d8410682e120a2 0xfa46eb417787ca 0x5dc06a86870d0a 0x3940a080cb0202))) (q (q (w 0xe2405480f101c6 0x32c82340a9808e 0x118c03240d58712 0x149c11284b50992) (w 0x14043c340e380f6 0x12d4342854d1c72 0x2eca078c4630972 0x304c6c58687029a)) (q (w 0xb0c03d88c91c72 0xa8c02382250596 0x89416182030d0a 0xb9c68f8d8b0cfe) (w 0x13247c188d10eae 0x24b4078806503d2 0x834592876107ca 0x2a408a80c701aa))))) (q (q (q (q (w 0x296a080c0470712 0x1ae45318f9b1b82 0xbbc0fa82cb0586 0x11b43b08f83049a) (w 0x348c240844b088e 0xb8c1f287b30f46 0x27dc0d5847f0022 0x3541068b25125a)) (q (w 0xe240548115018e 0xcbc3ad4141808e 0x112c22487610282 0x31c06a820d164a) (w 0x2a40238389022a 0xa40f482bc8283 0xa601280af10c6 0x1a6401487b70281))) (q (q (w 0x404240847f0022 0x2c944fb81ab125a 0x45406380d5041a 0x40602383890152) (w 0x50630280250c11 0x38c0a0417788fe 0xb9c6c584130cfe 0x5dc078806503d2)) (q (w 0x1d841068b250202 0x31c06a892d07ca 0x6ac0238389022a 0x3a071c0a913ee) (w 0x502078c1e5154a 0x27dc0d58047125a 0x53476b41018152 0x114452d8a6914de)))) (q (q (q (w 0x19fc343811f096a 0x346c29885270d0a 0x2a4023892d0202 0x17746b5410181c6) (w 0x2944522814d06aa 0x70c23f803a82ef 0x153c1298d8b0976 0x80e1c4804705d6)) (q (w 0x454059892d02ed 0x27dc0cf80470712 0x3052108c0e30152 0x1df449b84311bd6) (w 0x11c10880270d0e 0x27dc0d583170712 0x362a108c07b0152 0x194151c1e905ce))) (q (q (w 0x19fc24184bb0a9a 0x3f8a1c1c0d5008e 0x94057811f0406 0x454063892d0422) (w 0x38c02383890152 0x3b3c58a42038706 0x846057811f0b3a 0x16423589471455)) (q (w 0x348c57e849101fe 0x1ad40bb8bb50f52 0x1941d785030aa6 0xcbc5a48be70586) (w 0x94c29c81e90662 0x67c0598b15057a 0x4434c82e308da 0x112422382110312))))))) (q (q (q (q (q (q (w 0x6ac078803d0902 0x35407181010406 0xe2408a80c7125a 0x16605489f7008e) (w 0x16407fc68702ed 0x120422484470422 0x2cc06a892d007a 0x80c07880e3033e)) (q (w 0x31c08089f70356 0x2a40238389022a 0x13fc1748064807b 0x16658a84b90f06) (w 0x4476240ff81fe 0x11c1c4867f109e 0x80c05489f70356 0x47c02c4101807a))) (q (q (w 0xf408080ff015e 0x2cc0cf80e30406 0x45449680d513ee 0xf60548389008e) (w 0x215c25b84630075 0xe2402382eb0aa6 0x167428084b680b3 0xee46e58fed08c6)) (q (w 0x9408f80590056 0x15ec0a0857f008e 0x15fc085872502ee 0xe24078803d0af6) (w 0x16403240d5808e 0x1661c4804705d2 0xf42bd857f02ed 0x1ca41988d8a81c7)))) (q (q (q (w 0x11c1c4811105c6 0x16401580ff8152 0x3540718025023e 0xe24078803d0afe) (w 0x947f1402b808e 0x12da071c17701ab 0x38c2a987490a0e 0x5da078c25317ce)) (q (w 0xb8c0788101823e 0xac063800d0e4a 0x15ec2bf8389008e 0x18b4129402b807a) (w 0x38a078c389008e 0x1024292411585d6 0x362c078833102ef 0x15ec2bf8101022a))) (q (q (w 0x6ac0888077007a 0x62605480470712 0xe2406581ad1975 0x109458442038152) (w 0x32ec080811501e2 0x15ec2bf80a90712 0x624015807b007a 0x1643e142118406)) (q (w 0x3c46c581c315d6 0x11c080811504a6 0x15ec2bf80a90712 0x80c0c4802b00f6) (w 0xae01e8211018e 0x40611d81770449 0x294482b85b91701 0x38c3d5811594de))))) (q (q (q (q (w 0x15ec2bf802b08da 0x15fc08a402b807a 0x3fc07840e38af6 0x29142ee8b8081ff) (w 0x945288a6f0b72 0xf42bf857b01c6 0xd545b28cb281c7 0x29445348a450d9e)) (q (w 0x1a1407f411594de 0x94575811505d6 0xf42bd857f0152 0x1c0207fc02b033e) (w 0x215c02c8d8b002e 0x80c1c482eb0d0a 0x38c23680ff1fc6 0x444063803d0afe))) (q (q (w 0x11c1c4802b033e 0x10a46c5402b8152 0x2a41c48cbb066a 0xe242168cba81c7) (w 0x3fe01580b30152 0xb2c16481410f3d 0x2a457580f100f6 0x166208ac03d0af6)) (q (w 0xb2c2a987490dba 0x2c2407887c3054a 0x8ec08a82030e4a 0x2cc65d81ab01c6) (w 0x15ec05483890056 0x12520bbc03d0afe 0x5dc5a4818988fe 0x1c94023803b08c6)))) (q (q (q (w 0x2cc65d81ab0406 0x5de05483890056 0x62623181890021 0x5dc12982e311ee) (w 0xf42bf80e303ca 0x6ac1018725008e 0xe2401580b31976 0x377465940e38152)) (q (w 0x29bc367814d0bba 0x5de5288a69148a 0x38c108c685023e 0x67c01e857f0af6) (w 0xe2401580b31976 0x67c0bb40e38152 0x15fc2bd80a91976 0xe2401580b3007a))) (q (q (w 0x35601e857f01aa 0x3c2152c13f072d 0xa940a28b21114a 0x3fc19c87510162) (w 0x84406a82eb10ae 0x67c0d580e30612 0xe2401580b31976 0x15fc101857b0152)) (q (w 0x31c592402b807a 0x1404281878681ab 0x622071c76107ca 0x42c38087290202) (w 0xac1f2803d018e 0x7941c4804704a6 0x80c6c581e900ca 0x298c35e841881ff)))))) (q (q (q (q (q (w 0x1e1c27d86b91f36 0x298a080cd230ec2 0x40435d8f9b0832 0x3e7446480291a46) (w 0x45403982cb0586 0x3c43ab83090356 0x3fc70285b71976 0x7440f481e500ca)) (q (w 0x11c1298d8b03ea 0x15ec2bf80a90712 0x1edc1f28203007a 0x62459240298056) (w 0x32ec5ea83090356 0x2a41c480470b6e 0xcbc15e40ff87ca 0x12dc224875b0606))) (q (q (w 0x2c94071846317f2 0x19407f80c7041a 0x11c01482e705c6 0xac3b082030712) (w 0xb8411f8b028053 0x2bbc3c98a708203 0xe942d38565112a 0x107429b81630dda)) (q (w 0xcbc3d186031a46 0x2c9400880b307ca 0x113a08ac3ef018e 0x10ca0a2c7570eb2) (w 0x5140878249022a 0xe2400881430996 0x42c031876107ca 0x43e063820d164a)))) (q (q (q (w 0x29a452d8a5714e1 0x134c793411594c6 0x10cc2018115151a 0x1e439880630492) (w 0x58e08f87a31a46 0x9340a384230339 0x1e8c30181630fb2 0xe240808225021e)) (q (w 0x42c08f876107ca 0x406063820d164a 0x348c08a863d1191 0x10cc16682c5081a) (w 0x834592810105c6 0xf941c480c70216 0x13ec3194101823e 0x2f541848b25028a))) (q (q (w 0xf941c481010b6e 0x322c66041018ec2 0x7a4264820d0502 0x1c9403280c70216) (w 0x12a425784a10202 0xf943b087b70052 0x2a41c480470056 0x80c01e857b0afe)) (q (w 0xa433f82a28053 0x120423184b68057 0x38c07f80c7164a 0x11c33f8839109e) (w 0xac03280290712 0x22641aa40e38406 0x3f544ad873b11ce 0xcdc1688eeb0776))))) (q (q (q (q (w 0x19fc41c8d8b0fb2 0xac0148389008e 0x15fc071857b14a2 0x103c3e140ff807a) (w 0x3fc198823b0866 0x156c4c3866f0dda 0x6244ce81450ea2 0xe24427857f0c72)) (q (w 0x14e42bd83b901c6 0xa433f84b70a06 0x80c0158065008e 0x1a2401e810b0166) (w 0x15fc05488f70312 0x19fc41c884f007a 0x1940148389008e 0x23da07fc2030056))) (q (q (w 0x120447b410188c6 0xf42bf810101fe 0xe24023867f1072 0x80c01580650052) (w 0x186c2ce817681ff 0x38c19c874f0ea2 0x120c1dc83090afe 0x32ec0cf803d0af6)) (q (w 0x343c285050152 0x213c07f80c70d5a 0x11c014867f0712 0x10b4101802b00ca) (w 0xe2407f80c71976 0x141c3a440e38152 0x3fe2a987850e2a 0x31c02c84810e01)))) (q (q (q (w 0x3fc5e081ab0222 0x38c1758f631b16 0x213c41c802b00ca 0x2a410180290cfe) (w 0x7c2014c389008e 0xe247b18d8b041e 0xae023802905d6 0x4ec6918d410f21)) (q (w 0x33fc465862301f6 0x66c1f784b70e86 0x217a02cc01506a6 0x3bdc02c86690936) (w 0x1f0408880cf014e 0x65c201840f0f6e 0xa5414e823d031a 0x3bd4015805f053e))) (q (q (w 0x362c1078bc10356 0xa41758f6316de 0xae0238389109e 0x2bd402cc14d0ac9) (w 0x38e48982768153 0x13842d28d230152 0x12dc33386691192 0x33c00a80a71dee)) (q (w 0x7c4059806300be 0x15ec0888e250f86 0x103c0cd81930afe 0x2f040c681970806) (w 0x10945b782531b16 0xe2442780290846 0x298a054c02b008e 0x11f2067d05711ea)))))))) (q (q (q (q (q (w 0x15c42b68c870006 0x50207fc76f10f2 0x33ac27041018332 0x43e6b78a348217) (w 0x1e441f78c311639 0x45648988a10bba 0x29b402d80d315d5 0x29aa08ac8a1022a)) (q (w 0x2304750813b8f66 0x2c4c181875f06f6 0x19f41d34115822a 0x131a0a6c637028f) (w 0x201444387cb11e6 0x373c28b817f01c2 0x22545a38b810ae2 0x162c2b2889b155e))) (q (q (w 0x10d444a886f0b12 0x2cc06380f70aca 0x17744a88985124e 0x1d7c1bd834101e6) (w 0x29ac2d581150606 0x161c2af40e18f66 0x38431f83030ebe 0x1642070c11514c2)) (q (w 0x2ff452c86370cfa 0x16ac0708ab7146a 0x45453087b314d6 0xdec2ee875f0606) (w 0x3de3d48a6c81c3 0x158c44a8aef19ba 0x16a455b8a3508be 0x58e18d8778822b)))) (q (q (q (w 0x2bd45898ba91636 0x5fe31285711142 0x6263a9874f028d 0x28d406984251645) (w 0x62452c8bfd02fe 0xfbc08a875d14d6 0x16a40708a010bba 0x29ac069817e822b)) (q (w 0x28043a9875d06b2 0xe3c07081150efa 0x17745fe8a350afe 0x11b470141158b52) (w 0x9c1788e111926 0x2adc5fe8a350c4a 0x15fc0238115142a 0x29645fe8a350d0e))) (q (q (w 0x294a08ac5a90bba 0x5fe76a8a470b52 0x269c14382291049 0x1cfa101cad10e72) (w 0x206c54d86d305a6 0x185c0bc8083034a 0x68a0bcc54702b2 0x1b3c4f041a38b5a)) (q (w 0x16a42b1421183ba 0x22643298c7d1492 0xeec1938042847b 0x169c6bd87970fc2) (w 0x1aec3678a730ac6 0x1f9444c89bd12ba 0x159c6998cee8087 0x286c02186491b22))))) (q (q (q (q (w 0x7740ef89f10d82 0x26f44c8895d03a2 0xfe01f88991186 0x1b4c6c88cef0acd) (w 0xfc6cc8ad30da2 0x151c11e849314be 0x22644de899112ba 0x159a01fc8c310fe)) (q (w 0x18ac31481df1526 0x37f436786490ca2 0xfc52a87b914e6 0x26f44c8895d14da) (w 0x122c4ff88991186 0x16e43d78a72807f 0xfc3df8a550ac6 0xfe44c848b13fe))) (q (q (w 0x29c2021c6d11d39 0x14ec659403f807e 0x544783423d8b56 0x9de3ba877909d2) (w 0xa065398cbf0f19 0x1e4214ac68315e5 0x117c51c429d970a 0xa9658d85670547)) (q (w 0x356a15ec7471431 0x156c2ae8167041e 0x14b408041678eaa 0x3c842cf85a30587) (w 0x249c050831c8593 0xb4e6878a72859b 0x20d44ca80751df9 0x178452342e18c76)))) (q (q (w 0xeec0dc42e994e6 0x286c0128a0c863b 0x131a198c5e70bba 0x2542c6858b0a32) (w 0x25c70040038006 0xc6c6ec8ba88707 0x1f3c40183830186 0xa440ad84f30fc6)) (w 0x2bd459c87750ac6 0x944de431b9626 0x3839342 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1008898684031033397),(1,7018530801072249304749169099055123),(2,144292685089085652270550895188233391587332),(3,139654688628923),(4,1720444884228071515),(5,10403119255),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1062978720179380399),(18,2089179),(19,16712114228),(20,110513066680473),(21,72846340961476386118508697),(22,106663500726279),(24,193134968324319696343904960528),(25,196819494387719),(27,623994324019987178770394538170),(28,106663500767378),(29,106663836401810),(30,972888032578707609),(31,1896155089556021301),(33,14315182367881767813124),(34,1144037462735388731),(36,11275534473),(37,13423018121),(38,1080933733517140009),(44,1531360227781984276),(45,188022998654998),(46,76774832834908479210356809),(50,13691617436),(55,14942214005766452543494),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,828762948696006679),(63,139104127639741),(64,17780432595306561345418996226648489988),(65,23575750731575332442406918),(68,9187577554023518478489),(69,1008894837821505688),(70,1080961229026328744),(71,1080987069898670280),(73,1121525515335098537),(76,1270064574820999191),(79,2545889393294543290374),(81,10403119253),(82,604186374962882274493014966424),(84,4706091019217080967890390918381721),(86,9187293798107721253012),(87,136904634532059),(93,1008916276217372744),(97,10182836931263069331474),(102,85772108734610),(103,9372063010809933512754),(104,98966516727957),(106,9334926299141418197141),(107,188025011429401),(109,563009334230614066),(112,616566681865619821280652697691),(113,1030042888625647970794515906654),(117,86871620378770),(118,623994323613969635419949498462),(119,122607761555607),(120,574473698879455158262861996185),(123,136905304817776),(125,76776087758507572530151550),(126,871594416043363449824990142472),(127,465523227511529718847318734285966292418566),(128,123160269275287),(133,70730720777161780380655810),(135,12544866943991743783003),(138,616566683599559721013822103643),(140,918838790138970266),(143,136355080093915),(144,15121510078609214046209153087049875460),(154,626469599635679657752752636051),(157,136905304801392),(160,123160269275294),(162,909835989534924979),(163,9187519004478375608489),(166,9187537021625664159913),(169,1039908020416364322709259640882),(171,1891580569482674205),(172,12987016787982039982109),(175,58492968678424516077076338711212523524),(176,2535581008154745378435267364438020),(177,14020088496553772605461),(179,8560329702125839384745),(181,9002839869819446370461),(182,55617229322867031479206024),(185,8855491107653075984456),(187,9298276037813631402016),(188,33618462743589457152810383390964221369154944417796),(189,210015244001311),(190,138553499295917),(191,138553499271261),(194,1058467972988494019),(196,1121531012893302953),(198,7969853728537095381128),(199,16711901371),(208,1135033564565127261),(209,12986944728738532925465),(210,1297054836638056472),(211,188025011920918),(216,1342104578082299938),(218,459394102711345189),(219,74962256307227312466083964),(220,4686036005155095937084),(224,1657393389933035568),(227,124806650757285),(229,76775977069033184520642686),(230,76171182126842490121085052),(233,69826572312649),(236,1711436585461309493),(240,10773132750418941878306),(241,71335294173751263377039523),(245,138554169589859),(246,94569275629730),(247,9187523510826245103780),(248,98967590576290),(249,69823546702512806597869726),(251,1612349146650714147),(252,186925366124612),(253,1612358492499599401),(255,4612172466017190502455),(256,9371999958214516793416),(257,4103821697397706847359063525757714185425387524),(258,10846928735012546469922),(259,10847144907794660253730),(260,1040445327000658083),(262,9334867745749259747474),(264,127244054709397895025958953),(267,15906439365),(268,15532644952703832072213),(271,819750800968704162),(272,1035923583082487970),(273,628946084066479752377110118546),(274,1035927981531652258),(282,1080956278068961333),(283,27716730950),(284,508963389252026441),(286,37783101313559912447172681),(289,572019281996030025),(300,4686036005155968368732),(301,57491281268285738268900803298793144324),(302,8191340772507713486999),(306,69823804956935886315487427),(307,9039976582587138564269),(308,623994323614050669423024111636),(309,227055728287797),(311,117279824591127128993562628),(312,1058459173606678686),(315,7707625162205517230153575222607876),(317,67103463558839744693780626),(318,33852800861986789043453958),(320,115461787854225586451701854),(322,1342132618984276011),(325,990912328639266975),(327,9372026955617991974970),(330,1121528812863398057),(331,8671010170415783207082),(334,69825297170494),(337,138551887888453),(338,1531362425193586708),(339,126039519534694910909194347),(340,23690199062),(341,1720444884227596335),(344,6369414459848786694579663816376346),(345,1342130966160039973),(346,1720571878760570927),(350,1135030263614251062),(351,9187577530382676279444),(353,123160269250711),(356,38386002182800477526924888859521392794),(358,604170356437490934879188353175),(359,7220847338065918208001973361442822),(361,9372081019710482661469),(364,1369121227842879528),(365,1711436584051974189),(366,1369155862660481064),(367,9298239979326844829757),(368,8781695141208124833938),(372,9372081016405639307359),(374,123159329726664),(394,1116991667460038697),(396,12544686773617027489845),(397,8458074317541219178510551726735364),(398,6973441285741746045020),(401,1531261260526952485),(402,8560329705973593170078),(403,1387141674270367769),(406,59157542594288033768804533117143613446),(408,100062068465718),(410,846777897163456660),(415,5111756551216446610158013136617644),(419,69827377897575),(421,1004406083547447455),(423,4685981960310501056553),(425,102266796671027),(426,12544921000388525301780),(442,60755311598650549368700949),(449,8456454161),(458,70729539717111170277957724),(465,193529079644177),(467,75264192600716638376313001),(468,99141657449598617896943640),(469,8671014676765800259753),(470,13135225804746172276843),(476,72544109475045882166034568),(478,4685936919366223913033),(479,1135026961388634207),(482,11437553315291882373142),(486,240188779518194756784585048068),(488,1121520566123536531),(489,71335294344894647226482863),(491,563006584780070953),(492,102816619602077),(493,75264155603635255375331496),(494,208915598811213),(495,572019282264465481),(496,13691756725),(499,16980213949),(501,70126220951344472349335706),(502,255037108223340089959562477572),(505,8892389116999288766630),(506,1720444883153936415),(509,20770729053268071102268319071845089284),(510,1040455773703495846),(520,1080992568865448047),(522,13356212885382383886439),(523,1148547112495407279),(524,76775939639555651233628196),(525,12618608897490353389662),(535,8523301085096462065828),(539,1630372891680661578),(542,3652793136153727483908),(543,1896084170183860260),(544,871570240589225271613673144372),(545,1071984270166810819),(554,180324806451208),(555,3791251920622138898109324799368320405936848900),(562,572019282264277054),(563,13423386818),(567,1603350193397932105),(569,4685887375919414681625),(570,1711436584387567669),(579,113263121064130),(582,572013783833600055),(583,9002929941811993870489),(584,9372081028507381448758),(588,138555110015085),(595,115759259423086409079865403),(598,4685981960860928294960),(606,41875651651859089475385234469284290696),(608,562167573919715776909369589954830655422470),(629,74960263815619088436625428),(630,25569230916),(632,16644636741),(646,9372026984762365821119),(647,1076488967493869762),(648,113261375897751),(649,1657386792527847503),(650,210015244394575),(656,12629004750034642023317240070635831300),(657,9187383865151929393300),(658,7010609521507941212313),(661,1121530463137636505),(665,1044962122311262374),(672,12987070831177568460873),(676,12396644407632502292552),(677,12396716465226540220488),(683,136901748498596),(684,628949710548570000407070212156),(688,93090719515503320600297508),(711,1486240109874995269),(713,1053944579600760883),(715,188022998360095),(731,1139511872942653588),(735,572011035054530615),(739,76170960720824276844625990),(744,38387564232380472663433271),(747,4686036005156035461182),(754,1044962121035882659),(757,1720444883556900943),(765,126039519534694907352203356),(767,71939646596776410562060457),(768,13577312605488443400233),(769,139653010940122),(771,5132053801287243373167688953397268),(774,563009333626675250),(775,5152326321881675633144492010799299),(778,1071985916682657955),(781,1044962122311393487),(791,196819964190787),(792,71939757146614470708412578),(801,229255490011186),(826,114856217842503288603115616),(832,8117553783566612283539),(839,9002857885867424104521),(843,1053937981793280162),(864,9187518980837935972488),(865,69823841733316148160954516),(868,195720250826797),(869,517250301749835605491336490396707723460612),(870,3416427),(875,14021182889409192509485),(879,132507057873052),(882,138554573168874),(883,9039976582034362949807),(892,1148547113099706558),(897,114857251031311500712968245),(898,1053965466496483421),(899,210565000339478),(901,1099007516393103538),(908,70730351788228314702299290),(914,7527100343922078220436),(916,70124634342178756970676360),(917,8633913994991197044797),(918,8560329705973794463902),(928,103366643867802),(930,72544257098550713670836428),(934,14094370921041806483550),(946,4868238872977289136348878684438548),(948,38387453497865136886964274),(949,1860056472475123774),(950,1067457577842262189),(951,15089787958356128956422),(957,1535796199658586172),(972,70126220951332925262340261),(974,1144028117624897718),(976,109417084915129651676692554),(978,11585118262331840045098),(984,873798943896707223),(986,9002826357370692862100),(994,14351864145614343290884),(995,59380205125652),(996,14499438098204019703812),(997,1769969080590188548),(998,14647012050793696116740),(999,14794631044877875544068),(1001,229256563884129),(1002,1058466322244468931),(1003,187473309761572),(1004,1098981125765111972),(1005,574474002033287802400930152614),(1006,27984830499),(1009,14315015698961427202052),(1010,3449141),(1011,14610163604140780027908),(1012,14794640053176776130566),(1013,14942204997467551956996),(1014,15237235799160585879571),(1015,14351918195407746891782),(1016,576945347238037414244772921492),(1017,14610172612439680614406),(1018,9187550532427431878822),(1019,28454961202),(1020,194072325922838),(1021,28253634610),(1022,28723396658),(1023,12655038424156780027926),(1028,14462675240287337824262),(1029,3449113),(1030,1540284404982013977),(1031,208915598319661),(1032,3219739),(1035,3514715),(1040,1873567271356948535),(1041,3219749),(1042,1541591888941272553707278082113540),(1043,3186983),(1045,3252519),(1046,3137917),(1048,1603343594918682665),(1051,3186987),(1052,70126220762172394527023240),(1058,127254089670637590730031108),(1059,4685981958111276548134),(1060,8560329705974667042978),(1061,12765583799854018551837),(1062,9187577554024525136041),(1063,8560329682881969725576),(1064,3383607),(1066,3449143),(1067,72845197051658138817970329),(1068,819738698890780713),(1069,1558298803558899738),(1070,3416379),(1071,596759038582046463027678879880),(1072,3121467),(1074,7748737179928536990979777939341403),(1077,210562785402905),(1078,106663500726277),(1079,3383643),(1080,3416411),(1081,3187015),(1083,3252551),(1086,56631023444018),(1087,3449161),(1088,3481929),(1089,3514697),(1090,1008919577906888800),(1091,3219787),(1093,3318091),(1097,1135039063399334109),(1099,2892117),(1100,3449173),(1102,22884925490),(1103,1544788004811014176),(1105,572015983461122070),(1107,106663500726289),(1108,981891382267494490),(1109,873800593164091450),(1111,873790697559441448),(1112,7600887321317233541270),(1117,3514721),(1120,3416421),(1121,3449189),(1122,37783101313559912447180873),(1124,9335124487216131555484),(1125,1085496718383702214),(1127,1603350194001715241),(1128,1098981125563646105),(1129,210564866211932),(1130,3383659),(1131,65289410679062857581273236),(1132,69822882502621565881204900),(1133,3481963),(1134,104465887043750),(1135,1099007515789025443),(1140,279807093454717276362448961568),(1141,93701048998901009083236414),(1142,53880633573396),(1143,441404444488687641),(1144,5050924176173551226220632444575910),(1145,195721459155021),(1148,76170960720824276978860138),(1149,11476992165),(1150,873798394140835894),(1151,139100771770522),(1153,1531261260258500645),(1154,59152836567704570843141095777907113990),(1158,1720444883825385534),(1159,3137905),(1160,1071985919098699949),(1165,1135035763991068765),(1166,534845714274290528294783828104),(1167,9187577554023518503065),(1169,1071985919501590726),(1170,208915598680141),(1171,73751264213560905136619668),(1172,1720444883153936439),(1173,68727060832329),(1175,855784545857093782),(1176,2974053),(1177,208915598368797),(1181,860288144343490706),(1185,208915598319645),(1189,14647174186978827886626),(1193,126456052408487),(1195,188022998655046),(1197,76171182081744915021660180),(1199,1540287703919845449),(1201,508967238213836873),(1202,76171182144862937689981130),(1203,13577366650333440614441),(1204,9187523480589272662152),(1205,1117021365884412015),(1206,594281949503504287544094998620),(1207,4612172439626495467540),(1209,9408884439711296594073),(1210,67707889552622769098694749),(1211,8560262138234816569415),(1213,28253265955),(1215,1098977826156290201),(1217,8634112177563251892320),(1219,1071984270166769859),(1226,127008828154002),(1227,67103500542403732950991004),(1228,68726658179140),(1229,846779546229661850),(1230,69823804956933137469309123),(1233,981897980142665818),(1235,195720317820963),(1237,113263322398919),(1241,1121500773102297254),(1243,1711436585125765173),(1245,14315177848892333588552),(1247,1715924790651093017),(1255,8855473066866287550488),(1261,13356212885382383886434),(1263,8523251547150365376687),(1264,15532644931812305838116),(1267,604184259195119492702319968408),(1268,846779545692692634),(1275,7969898756287098986646),(1278,9372081028507381432372),(1279,139651399532613),(1338,73751264213560905203736724),(1339,8523301092793580413097),(1340,9187577545777181171865),(1341,3121509),(1342,13209003790334295916614),(1343,14462598659850004201478),(1344,1582191371073917402547305542893572),(1345,255039224581488759049312927748),(1347,123158724870213),(1348,1720444884026351671),(1349,104466155479194),(1350,139104127639708),(1351,68726054199373),(1355,71637488735172821102379162),(1356,188181697009966716149051817988),(1357,14499483139698522718212),(1358,1582216129875072045039775274549252),(1359,107212988154007),(1360,13135216814039457407012),(1364,1099007517198532786),(1365,2810197),(1366,93696436758871651297673241),(1367,3481957),(1368,59380205125682),(1369,27717001295),(1370,22818234460),(1371,1121530461124108441),(1372,76171182140350540895584410),(1375,131404995747998),(1377,1121520566123536562),(1379,1121523314097201315),(1380,1630365194897940522),(1386,3383655),(1387,11363757331797856657444),(1388,1121496924677259414),(1389,20871659570),(1390,572015983461122098),(1391,3137879),(1393,1032560773895212371332133158916),(1394,71939646596776409353797790),(1396,3383611),(1397,140200014946454),(1398,195719982514212),(1399,3383679),(1400,53332421509193),(1401,1121523865061073065),(1402,3416405),(1404,3394471156330082484244),(1405,1585320401456832537),(1406,9372081028507381792864),(1407,23958421524),(1408,3514709),(1410,114912388505794),(1411,8670969634171383210138),(1412,104465887043734),(1413,27716763698),(1414,140200283381914),(1415,15200369340858342080520),(1416,2785285),(1417,3416445),(1419,563003836001116213),(1420,100617260621977),(1421,186925366075412),(1422,1121500773102297238),(1423,1724940787072729136),(1424,102816686727318),(1426,139101241360530),(1427,14020606462196490149980),(1428,1720444884227965007),(1429,1040435979809603753),(1430,22951878678),(1431,72846340749794557503545480),(1432,855784546461098150),(1433,1603350194404778020),(1434,11585118262331840045082),(1435,855787295844245658),(1436,208915598630972),(1437,1121515067961417897),(1440,3416373),(1441,3137877),(1442,70126220762173494508462216),(1443,3383639),(1444,113262516822174),(1445,3137889),(1446,38387564200849228897681481),(1447,1040432131384615062),(1448,4685968444563615342645),(1449,210015244525630),(1450,8781695141208057634985),(1451,1612358493171146790),(1452,1144037465621381295),(1453,76171181892631118094499947),(1454,196819494158374),(1455,604173378862733952191225413783),(1457,1612358493171146822),(1458,3121493),(1459,9002929941811993845908),(1460,37782326334113491792052260),(1461,12544920976194840526940),(1462,1720444883556876367),(1464,208915598811228),(1465,71939794188723605458084010),(1466,210019539738721),(1468,1612350796187099209),(1469,193137688850243785514731831302),(1470,1724931989905834009),(1471,38388006954229444257472567),(1472,51683221094420),(1473,3449175),(1474,25703465030),(1475,69825498497086),(1476,136355617038435),(1477,7140240110045289810226628444880928),(1478,626468692387858574774638125220),(1480,14020606462192798892090),(1481,59380205322313),(1482,196271215050844),(1483,7010609525906256240800),(1484,563009333962178633),(1485,208915598811233),(1486,3394453140282104119321),(1487,68726725246996),(1488,208915598762076),(1489,188023401332809),(1490,127006143865001),(1491,186923151171609),(1492,27985199154),(1493,76776087785534670671249534),(1494,186921540558873),(1495,229254751510547),(1498,15705358435),(1499,8781708649257825427661),(1500,855786745887121574),(1501,208915598770273),(1502,13577366650332568428592),(1503,13577312605488510935113),(1504,113261375971486),(1505,210015244632161),(1506,1720444884228071521),(1507,73751264213560905069519000),(1508,563009333559263252),(1509,563012082405703716),(1510,8707921672961711882405),(1511,59380204978212),(1512,210563725279268),(1513,59380205166612),(1514,846776247090700436),(1515,581901641568073349944506171554),(1518,230905831325793),(1519,28253585428),(1520,1896067126343770137),(1522,1720444884228071518),(1523,131405465313438),(1524,500914421684394360923036200985188322295812),(1525,1585320401323122768),(1526,12987016787981905911881),(1527,22817767497),(1528,140203706269879),(1529,188022797033497),(1530,12027736557651680100423),(1531,63475284052850869712134291),(1533,51683221094468),(1534,56631157817417),(1536,1071986469458731210),(1539,3449191),(1540,3137895),(1541,12987016787982040137801),(1542,119988322814695694584037380),(1544,230905965559902),(1547,4612194985665668710460),(1548,855787295844262058),(1549,508960090515800137),(1550,3121505),(1551,4612122919274463854624),(1552,209465488818270),(1553,4686036005156035477596),(1555,25703448596),(1556,123156108107928),(1557,1724940787072729168),(1558,2892119),(1559,589330793994077820207731531930),(1560,22952468574),(1561,1711436584052023349),(1563,1144042955796766823),(1564,72241656596165144261968018),(1566,75262569062031781549850772),(1567,495452590437023814),(1568,572025878662856724),(1569,14094393462683536973886),(1570,69826371108934),(1571,1603343596931948585),(1572,196819964190793),(1573,9371846778647548403804),(1574,3481969),(1575,22952861790),(1576,4685981960310501392457),(1577,423388946199126041),(1578,210022760964158),(1579,932356736383549611),(1581,75263602201309745218134152),(1582,572019281996005426),(1583,1135039063399170205),(1584,138554573168797),(1586,8117553791813754970268),(1588,1657393389933281360),(1589,188574767890526),(1590,1099002567986733239),(1591,4612194985665668808784),(1592,563012083009683524),(1593,68727060791369),(1595,1711436585461260333),(1596,12544605724220924330038),(1597,1135039063399309484),(1598,16711991515),(1599,24092852294),(1600,130304208838818),(1601,9002835366219147919508),(1607,59380205166642),(1608,8117553796212875280533),(1609,53882244333618),(1610,13355938164705535516714),(1611,59380540866633),(1612,1040435979809480854),(1613,9187325324955051434148),(1616,210015244181535),(1617,131957302050973),(1618,59380809146418),(1619,11585127268431583174682),(1620,8523251547150365376681),(1621,4612194985665668546608),(1622,196819964190758),(1623,1058450378654703779),(1624,9298240003514221715480),(1625,1711436585126076507),(1626,7010609527555859292335),(1627,1720444882952609847),(1628,1044962122310475847),(1629,60755311598650549368701076),(1630,131957099831405),(1631,9372081028500267327591),(1632,1035932929870848162),(1633,4686036006805235810396),(1634,948300458099564533266037997572),(1637,188025011920966),(1638,855786745685754026),(1639,1720444883153903647),(1640,1062978720179642575),(1641,1711436584387518493),(1643,9335110951675620638893),(1644,75264155603631956639121576),(1646,210015244476478),(1648,71032583247640517277892755),(1651,195720318378052),(1652,604170356437490935429011275922),(1653,1044962122311262411),(1654,8560329705973794521246),(1657,441403344574365721),(1658,115461271264297046370148446),(1659,9372026982012914884704),(1660,8634085152667758051421),(1661,115459278781731209726378008),(1663,8892402627248079315142),(1664,170849024859902946555495235588),(1666,9002857885317668946084),(1667,8892402629444485013660),(1668,628949710548308753142151340085),(1672,8560140531697217470600),(1674,70126220838741285646262440),(1675,1099002568590680211),(1676,73751411801025943633600659),(1678,1117015867520950365),(1680,11437260581316170539046),(1681,139653010899039),(1682,14499618266382263214146),(1683,2842965),(1685,186923487027220),(1686,981883681323606068),(1688,22817767501),(1689,22817808461),(1690,9187577554574884921497),(1691,1720444884228071486),(1692,102762347536944125777977348),(1693,30830375736082308503060484),(1694,12618428731513885835358),(1695,188180185373013794954013704196),(1696,25703497778),(1698,9408960980562587304060),(1699,1630365194897940554),(1700,4605253625684767295239665572372161529819217924),(1701,229254751543349),(1702,4259959620605676836568078430263458231425744900),(1704,855785096552529943),(1706,21103076649220553042591711637287256068),(1707,13577375657530682105897),(1708,103372529604027306975887472),(1709,8560329705973391835302),(1710,115460680734267066616119355),(1711,1531277205727256601),(1715,8855491107651666583633),(1716,15533743846957775552537),(1718,1720444882952609823),(1719,186923487027273),(1720,871582328814331690534245572632),(1721,2801671),(1722,195720653922377),(1724,119860459299015),(1726,14093884491596361588791),(1727,9187491959788853690504),(1728,1080994218401947820),(1729,1603340845535633449),(1730,1657386792662081613),(1731,12101424440460393652249),(1733,8560194570494699405465),(1735,628946084140271246017618886854),(1736,186923486715933),(1737,231454378844210),(1738,567654461237064957555474871962845829005318),(1739,58487999441028388103404535769773309956),(1740,195720318099492),(1741,1071986469458731178),(1742,231454446002212),(1743,14094897809208430526543),(1744,1720444884227678255),(1745,1585336894333091920),(1746,999920078253867035),(1747,16644915299),(1748,102266125508775),(1749,1720444883825385569),(1752,188025011970070),(1753,188026622828641),(1754,202317723713553),(1756,860289794953273506),(1757,9372026982009962094644),(1758,1139513522478555290),(1759,8523669583),(1761,186923151171603),(1762,22818234436),(1764,572019282264440900),(1766,1585320401322893343),(1767,188022796804115),(1768,188022796754963),(1769,285878490688016073626736040033316445072090396727754756),(1770,1144051206630735931),(1772,1751954682080706564),(1773,196271215050812),(1775,136353267695774),(1776,1067454278904684692),(1777,13624737991),(1778,927840490963058740),(1779,572025879401340950),(1780,208915598368813),(1781,1121499673456353443),(1782,15906611389),(1783,118479416146543790858043398),(1784,114857251139427585899315380),(1785,1896077572711030825),(1786,22818824212),(1787,1715923141249425482),(1790,186925365960777),(1791,1878069770264698933),(1792,229256563753010),(1794,139100503318676),(1795,9187424405246566531220),(1796,7158066364011812626543),(1797,1585336894333091872),(1798,1148547113099509926),(1799,121506236637330),(1801,1139515171880190122),(1803,188185324230183448801647394820),(1806,115463853326510728799469599),(1808,8301890620464873996441),(1809,1630372891680661546),(1811,69520023853916902279889046),(1813,1603343596663513133),(1814,11585118260682169860122),(1815,210015244632155),(1816,193520556793936),(1817,73752260351253334273065112),(1818,15533743830464899809305),(1822,927851486079336520),(1824,227057674887247),(1825,76775645059173299799933110),(1826,3137883),(1827,229255489667109),(1828,76775977033006585518301337),(1830,1121523315305259177),(1831,1603372185442721895),(1832,107212853936277),(1833,4612172441275964235802),(1834,103915929772194),(1836,65288783480752204265234568),(1837,1044962122311188519),(1838,9372067517705545900090),(1839,14093884491595489140783),(1841,572011034853228594),(1850,208915598770267),(1851,563012082405703748),(1853,195721459228708),(1855,837753097467387927),(1857,12986944728738600050713),(1858,73751264213560904868102295),(1860,1720444884227645487),(1865,188574633656412),(1866,1720563082667474975),(1867,837759151493054619),(1868,1540300898462031945),(1869,70124486750212318741995656),(1871,94569275646117),(1874,572025879401340998),(1875,8781713157805590405283),(1878,188026622582875),(1879,188574767783998),(1880,4685909895567825682454),(1881,12987079853770187432016),(1882,9002839869819445551125),(1883,11437553315291949621286),(1888,1035941175671111782),(1889,8855509136350269907053),(1893,9298167941526634250437),(1896,76171182081805395611500753),(1900,14020669542274463408220),(1901,1080966173539803194),(1904,563009333626634290),(1909,71335294344902343740719266),(1911,25569247302),(1912,873787398823288983),(1916,1076460377775333538),(1920,1085494517682479270),(1922,138555176222832),(1923,269893900405549592242462785540),(1924,860282098304696475),(1928,13691756731),(1936,8523224525002509721750),(1938,102816619372694),(1940,1080961229026295973),(1941,71939646596776409353871518),(1942,1878069771338784859),(1943,92370051023005),(1945,127008827957394),(1947,1040435979809628329),(1948,7342702750563246543845719276347490),(1950,1085498917339250839),(1951,1076489519061254295),(1952,113262516953269),(1953,1144027566728003710),(1954,574474002033256276653447127206),(1955,8892371099299022782633),(1957,1040432131183288470),(1962,12618410716013783662650),(1965,927842140230459543),(1967,1022418282630906004),(1969,8892371076208338976904),(1970,12215083159),(1974,628946084140266739667064602770),(1975,9372081028500267327595),(1977,986394981894971547),(1988,1139544861982818491),(1991,12544930007581606256708),(1994,1080990367828803655),(1998,139653010940079),(2000,1144046261780742239),(2001,12618716960788445118558),(2002,1035951068121186399),(2004,1144052858850607199),(2005,623991299749885082857206480954),(2017,628946083992661239888824565885),(2018,990912328102305951),(2019,9372063014105919160488),(2021,1062978719843868847),(2026,138554573144173),(2033,1144052860462170342),(2035,1711499815500619836),(2039,115460680734267066616111163),(2040,9372026982006338330733),(2041,76776087785508279439130748),(2042,8707921672961711890605),(2046,120410684907682),(2049,228706942173246),(2052,114856808138313647308800092),(2055,999919527357079706),(2061,9371954898027645567102),(2062,73753145984136000673587359),(2068,9297996782744386895935),(2081,13577366650333441122352),(2085,115461271246282647860666462),(2086,990912328102043799),(2088,106663500767381),(2089,1062978719843958959),(2090,136351656140851),(2091,139654621560927),(2092,1135030263882686522),(2095,8855274923878597517424),(2099,1135039062526001245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474167 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31ca1cbcef90cdd 0x1e321d2ca4702fe 0x86c16643af9b2a 0xe043af89b31612) (w 0x2f42b243e98606 0x103e1518562881b 0x2322209c5b914e5 0x36c2214c05f04da)) (q (w 0x22ec6998d8702f2 0x226443f8b83189a 0x1e3448a89171232 0x3d0c2f38e0903a6) (w 0x117c57888a9004a 0x151c453886d005a 0x3400887bd0032 0x1ea4111402d801e))) (q (q (w 0x1ef401688af0cfa 0xb6007800d0022 0x22dc30889751a89 0x268c2ee895f1706) (w 0x3b042a3860b004a 0x443de8019005a 0x3d0a0bcc00f001a 0xb476081790486)) (q (w 0x3400887bd0032 0xffc1af402d801e 0x352c5d488ab05de 0x2a0c47e8ad91bca) (w 0x2e0c2b886250cae 0x1e346df89151226 0x229c43685111782 0x179c007800d0022)))) (q (q (q (w 0x1e3448a8c070c5e 0x88a0bccf430bce 0x5e476042238cf6 0x1ef40168e3d0446) (w 0x1bdc006800f0022 0x647a182231d82 0x3c00680110f7a 0x363d4802d1c7a)) (q (w 0x3600687bf1109 0x3e0d385ef18d5 0x377a008cc7f0cb5 0x16a45ce400d801a) (w 0xb604186128033 0x2a343c341799b3e 0x1c2428e865a8447 0x1b3c659435f96da))) (q (q (w 0x356c224866e886b 0x118e44b8bee8897 0x11a6577886f10c9 0x2bc2235c04718b5) (w 0xdc419c447d8a8e 0x1e3415c879088ff 0x12266d486b88573 0x125666e8adf034d)) (q (w 0x5c03185071dd5 0xa4c0464445888a 0xfce31b83f2892f 0x3224dc48319fd) (w 0x291224ec7170e2a 0x19e41f944a18b62 0x15ec4fb44a5842a 0x16c42b144a9835e))))) (q (q (q (q (w 0x12d64ff8f8e895f 0xcfa25cc77514e5 0x37845b386eb0e1e 0x1a9c33544c986fa) (w 0x13864358cb68997 0x291450b8a270bde 0x32279ca7113aa 0x2312039c07500e6)) (q (w 0x28ec52a8a7305a6 0x24a203acd2314da 0x1c403944f7922a 0x1ce7a08f3680e3) (w 0x13fe1be867d1a21 0x13ca288c6f114d1 0x3341db80a71922 0x14761f285b70146))) (q (q (w 0x348c0718da71751 0x1d6417783050516 0x213c13c800d0a3a 0x1ecc1be804b1072) (w 0xc247b640e380e6 0x13ca293c757060e 0x7940538a970b46 0x16dc19b80a3019a)) (q (w 0x38c25984810a4e 0x1d841f2837d00e6 0x16143d187810f6e 0x141c03180610f72) (w 0x1ecc370850309fa 0x2847a5851c81c7 0x1e8c1be85b7019a 0x13f403087b30f02)))) (q (q (q (w 0x1ec37085e504f2 0x149a13cc06301c6 0x9e43ab875904ca 0x141c27e86e101c6) (w 0x1ba2071c7b70f46 0xf941be8ca3014a 0x29607187b70ec2 0x1aa410a83b709e5)) (q (w 0x2c94224866b0cde 0xcdc3ad81e51092 0x1e8c3b083e506fa 0x3240b286370f66) (w 0x2f5a064c0a5151a 0x38e31b800d064a 0xc0c1978b8d09e5 0xdf40648759060a))) (q (q (w 0x1ecc05287a30f02 0x5d409884f28193 0xc2459280e30352 0xce45ea8e05060a) (w 0x18dc54683ab0192 0x1d841f2837d014a 0x2963c087a30f66 0x1645228aab1019)) (q (w 0x16652889d5142e 0x3403884dd0515 0x18dc3ad83fd0612 0x2c92064cf9d036e) (w 0x137435586a7026a 0x1dcc064859d1b02 0x1c2064c7810ec2 0x32409ac55d0ab6)))))) (q (q (q (q (q (w 0x32614f81e5047e 0x1d642cf8b8d036d 0x32419a83370146 0x1d841f2877306fa) (w 0x1ee43db87a30f66 0x162052c0a50f02 0xc1427940598166 0xdf405280590672)) (q (w 0x1ecc3dc876107ca 0x28449d40598f46 0x1645a78f371c0a 0x18ec06a85b680b3) (w 0x2912052c7570c72 0x19cc3768a71001e 0x1d6c06984851ffa 0xc0c10a8b4f00e6))) (q (q (w 0x40c0cb8e588193 0x160408b40d586fa 0xa41be824b01aa 0x33e23680ce81ab) (w 0x6345a4410385de 0x16040818673048a 0x1f6419b8e430f3a 0xa41be842501aa)) (q (w 0x32606380710192 0x84c12085250019 0x1cbc067867281ab 0x32406a82ef00ee) (w 0x1ee406580c7041a 0x1ecc1be80a50f46 0x40e1f280590ec2 0x42621981090499)))) (q (q (q (w 0x354081800d05c6 0x32c063820d0192 0xdf405287a30f72 0xf943b087b300b2) (w 0x13c46e440c9865e 0x348c5318a7114d2 0x32403c807b03e6 0x1ecc063820d00e2)) (q (w 0x1ee406582170f46 0x1d843ad80590052 0x32602c837d014a 0x744531841914d1) (w 0x156c06ac3371a46 0x1c435d80c90eb2 0x1ee406580c7041a 0x1ecc02c837d0f46))) (q (q (w 0x363a064c3e50ec2 0xbbc067866b1872 0x85c3b080cf8eb6 0x1d640b380d48207) (w 0x31c10680c90206 0x1d841f286bb0196 0x16405280290f66 0x3263dc87a306fa)) (q (w 0x92c2c0891d0fe1 0x85c3ac8309019e 0xcd419c8bd51c0a 0xf943d187b90192) (w 0x29401487b30ec2 0x442064c37d00b2 0x92412380e30322 0x137414b40cf85c6))))) (q (q (q (q (w 0x3c240c9841d0292 0x1e040ba80cf0866 0xc1418480710f46 0x123c19a8bd51c0a) (w 0x2a3437181ad0196 0x2943db80c90dc2 0xdf41f2876100b2 0x245444c840e80b3)) (q (w 0x5fc691878d0bae 0x12842eb40a580ea 0x33e53780c994e2 0x1bb438e80a50f7e) (w 0xc146328db90d72 0x3206ac3ef0c6e 0x36e416281038806 0x3f1438e80c8822f))) (q (q (w 0x45c35c86ed157e 0x1d44227848514de 0x1c406a8339187a 0xfbc5ea80290c6e) (w 0x2fda064c37d0866 0x3206ac3090326 0x52631b8117052e 0x29a42508c73146d)) (q (w 0x19ac11f867282cb 0x5960b28a6e8353 0x1c7c35c8db90d02 0x1d4406a814900f6) (w 0x3241848339187a 0x2f5401486370866 0x234c81440c986fa 0x5fc69180a50f1a)))) (q (q (q (w 0xed40b28d7f00ea 0x3482681970322 0x1bb438e86a900e6 0x91c33685330222) (w 0x32417182490476 0xa410b86370d76 0x13f419a8de118f6 0xdf402c8c610e4a)) (q (w 0x1f0c0a086f8814b 0x2f5400681490126 0x338461e81768193 0x1214298833f00e2) (w 0x2f54064807b0e3e 0x1c9427e8de118f6 0x67c1be805918c2 0x32605281ab035e))) (q (q (w 0x6a438f87210019 0xcd405281ab0192 0xec2052c63706fa 0x9243cc40c98806) (w 0x5fc5cf826881ab 0xfbc06787bf1a46 0x1c438580d50866 0xdf40f28333065e)) (q (w 0x31c05980290c6e 0x83c0e740cf8356 0xcdc3a8844f00e2 0x1d640a2901c81ab) (w 0xdf406780d50ea6 0x1aa400680c70c6e 0x1bb4353871d0e42 0xa402c82170d76))))))) (q (q (q (q (q (q (w 0x1f540b240cf814a 0x19cc33e820f0076 0x85c31b80cf0cd6 0x294063802900b2) (w 0x5143a88336819f 0x83c01d84d9089e 0x33c38f81a90ce6 0xa410b863706fa)) (q (w 0x59201dc0a5018e 0x259428480cf8516 0x16401486371936 0x84c00684470892) (w 0x18c206ac03b090a 0x5c10980d5060a 0x3206ac03b088e 0x45c08482e3019e))) (q (q (w 0x259435c89110a12 0xa431b80d50fea 0x112400b80a500b2 0xdf401d8485088e) (w 0x2c4c2508774819f 0x29bc538878d1226 0x176c3108d2281ab 0x31ec281828b01aa)) (q (w 0x4341738af30dd6 0x34128824f0356 0x1c7439086610cd2 0xdf435d80cf0dda) (w 0x111c22480a500b2 0x2aa2067c03b090a 0x11240678333065e 0x59201dc03b014a)))) (q (q (q (w 0x9d43a88c7b1922 0x73c19b82990d56 0x37ac107830703ca 0x294063803b00e2) (w 0x164014863706fa 0x2c6c2d8877a8077 0x592052ca6b1486 0xa0c1cf40cf8052)) (q (w 0x170c55c88250236 0x1d2c3da8c730ea2 0x366432481d10376 0x29a45138a3709e2) (w 0x24044618ae9136a 0xc5c1138777120e 0x3560598a6f0d76 0x241c44c84f10acd))) (q (q (w 0x1aec06a8a6f0eee 0x31840678c6512aa 0xa841dd802900b2 0x13f427183cf1bda) (w 0x2b0a067c03b07c2 0x19f431b8c6502ce 0x241c44c84b481ab 0x42669187770372)) (q (w 0x28e4523847d14a5 0x4260bf810914d6 0xa748148eef0eed 0x1bb4335846d00ea) (w 0x3cdc06a8d230212 0x19f43df87a9083e 0x37b41e784fd019e 0x318401d83bb07c2))))) (q (q (q (q (w 0x18dc02c86bb0052 0x1bb40dc8fa28077 0x2e0c2b6846d0cd6 0x2fca03ac777120e) (w 0x294c50c90291d5e 0x348c03a89d714e6 0xeec3df87a902fe 0x19f420f8f37079e)) (q (w 0x1574674884880eb 0x13f403a8c651586 0xf8c1f08ded079e 0x18dc02c837d0d76) (w 0x1d63af867d0076 0xa2c2848e0f0991 0x1d6c03880e309ba 0x164003884907a2))) (q (q (w 0x1ea4049875f0c6e 0x317c06640cf8cfa 0xa7c37540d58612 0xdf426480d5066e) (w 0x1d4049875f00b2 0x29c1e840598076 0x37ac31b8c3d019a 0x160a06ac06300c2)) (q (w 0xc240388109933a 0x16428380d50eb2 0x19f43b887bf0c6e 0x1d46f5837d0ebe) (w 0x35e426540598076 0x16406ac63709fa 0x19f403a8deb019e 0x1224706403b8076)))) (q (q (q (w 0x38ca02cc6370e3a 0x33b203ac7510eb2 0xa7c0f640cf8c36 0x276437889d0821b) (w 0x283c65b8a1e8223 0x16ac6fb8cb28293 0x5de13a89e882cb 0x22a0c8c55b160d)) (q (w 0x2d9458d408b82d6 0xd5420d416b9cea 0x29720dbcb831132 0x5a403241bb8502) (w 0x27320b4c3b30eda 0x1f320e7c9fb18a6 0x1bdc71741f38fba 0x296460d8a30841b))) (q (q (w 0x85e1d28a428427 0x28d451c83471461 0xa9475a8b388477 0x22dc45a88991626) (w 0x38ac3698202847f 0x2b2412d81b08407 0x222426386bd095a 0x27428b87cd1076)) (q (w 0x31342c585891b6a 0x244c48b88710d9a 0x1fec019878d037a 0x301c5ab86f716c6) (w 0x189422c84610046 0x6c62d48a488067 0x137a02ecc7d00ba 0x6f635986b909fa)))))) (q (q (q (q (q (w 0x916359852f0d6d 0x91e17c8adb1a41 0x81a124c305076d 0x936312824b8c56) (w 0x32132cdf70ee9 0x2fb2134c7110e26 0x12a13cccb3183a 0x3947b180730906)) (q (w 0x1f6c79e8f330ce2 0xdb45a78f37032e 0x1d22140c2150cf2 0x2cbc46c849f1902) (w 0x19c4780800d05ca 0x942141c2150cf2 0x2c14025885f03e2 0x18ec33880e50506))) (q (q (w 0x65c3ed8f3d1e66 0x85433c8ca91e42 0x14c40cc800c8507 0xa5e18980708517) (w 0xa6600b844d1dd5 0xce214ec5350281 0xc2403842a18146 0x1c1c5e242a5860e)) (q (w 0xd9c3ff8bf2858b 0x9450342e581b2 0x19aa189cd2d0bce 0x1bc42e8432f872e) (w 0xc2c65a808c8667 0x23414983b0811b 0x5a2046c30b0866 0x163a0b4c5091bda)))) (q (q (q (w 0x20f4445806f0be6 0xe2130c51904c2 0x2c4038403981d2 0x3a618c85628163) (w 0x2762123c3f1048d 0x1d540a342939962 0x312c53941478eb2 0x2654192431994da)) (q (w 0x14bc397850f00ee 0x110c170810a864b 0xe1453a42e1864a 0x18e431d8070864b) (w 0x3e8431385be867f 0x282a1cbca61142a 0xe7e50a8a0f07be 0x287c51283df1439))) (q (q (w 0xed62c9839f05f2 0x1c921cfc39f1425 0xf4602f8063019a 0xf4418483e11935) (w 0xf461c2806303d2 0x3f9c3d086f114c9 0x33d44898b130d9a 0x29545e48a7287bf)) (q (w 0x142c44c8df487fb 0x33d425f89150833 0x3f544ad86e507be 0x241c266841887bf) (w 0x3ea40ce8777001a 0x12ac1fe83df0bb6 0x107c216804b0962 0x1943df84ff03de))))) (q (q (q (q (w 0x2d3c05980a302de 0x326c742833b0776 0xe143af8025000e 0x1ecc3de86e51faa) (w 0xf4463e8e4d0cfa 0x33dc6ae8a1e82df 0x1ddc4808aef0bce 0x23bc50c419d9f52)) (q (w 0x3d547f381eb13ae 0x24544898b831626 0x6767ea819d19ea 0x286c539841303fd) (w 0x7be5338a551456 0x3cdc0cecfd5033a 0x1ef400383bb083e 0x7fe3d9802518fa))) (q (q (w 0x2a247d48bbb19ed 0xcee483891519ea 0xfc469b891b0ac9 0x189c37884a687bf) (w 0x2c4c7ea87750e0a 0x3ea447743fd9226 0xff40f589d70833 0x22645c18d5907be)) (q (w 0x3f5401280070676 0x2d3c05987b30f7a 0xc240ff8c3d0142 0xcee63e83d10026) (w 0x283c378833104b1 0x286415e8a151426 0x2f2a15ec7bd0f66 0x289451490590c4e)))) (q (q (q (w 0x1ecc15e833b1446 0x7443de8025000e 0x30f40508b4f02de 0xf44009830903fe) (w 0x2845a781ef18fa 0x9400381ff187a 0x31f43d987bd1faa 0x1efc184801307a2)) (q (w 0x9426882e08143 0x20e4038859d02df 0x15e430f804b02ce 0x393433e87bd0c3a) (w 0x1c20b3c38518fa 0x1ef43af8527064a 0x1ecc765810883df 0x156c0b3833f1c9a))) (q (q (w 0x31f405080a303de 0x28c0f7816f004a 0x31f43de867d004a 0x3340f741098142) (w 0x94170816f00c2 0x33663e87bd0cfa 0x1684707900f03dd 0x3340128c7d0212)) (q (w 0x20e403840cd8142 0x363c2c184a30902 0xcfc0b380cd0c36 0x1ef472683850142) (w 0x28663e867d004a 0x1cba066c04b12d1 0x94107866d16b2 0x1efc63e867d0bca)))))))) (q (q (q (q (q (q (q (w 0x42663e8071067e 0x19b439782c10199 0x31f433e85e5041e 0x1d4438c40cd804a) (w 0xe2c21988f11852 0x3ac64c819d0776 0x1dc08487bf019a 0x19b439782c10a1a)) (q (w 0x1c42f2820f158e 0x1ecc33e8025000e 0x33ca066cc7d067e 0x4264e389f520b2) (w 0x4241e0860d13f5 0x2812084cfd50c4e 0x4240f58a291a12 0xd4c07d819d11f2))) (q (q (w 0x19bc4c382150dda 0x4240ce40fb9faa 0x624426410986a6 0x171c084816786f2) (w 0x12045d58583039a 0x19f400380fb08da 0x31f419f8fd50142 0x1efc3d98025019a)) (q (w 0x3ee084872a819b 0x28a44eb84191431 0x3ee0ce80fb03d6 0x42633e830f074d) (w 0x9400387b301f6 0x5be06680a118fa 0x5bc3ab8ca901f5 0x1c3d987bf0846)))) (q (q (q (w 0xe2c0508c7d004a 0x7c40be82c882df 0xc3c7a5824f0016 0x1c3d980fb042a) (w 0x28463e867d004a 0xe2c066855d0026 0x7c2050c7bf02de 0x3363608b450536)) (q (w 0x2a22050c7bd0141 0x416437880fb894e 0x171c3138ee120ce 0x363c1da839f08da) (w 0x2eac0e68fd516aa 0x5be03b80790e5e 0x287c52780fb1499 0xed41cf860d19ee))) (q (q (w 0x19bc13d8d5a833b 0x42633e82150212 0x298448d839511f1 0x7347ea819d0c4e) (w 0x1824084419d9756 0x67410a816f0a66 0x19f401287b3000e 0x3947a5410998fa)) (q (w 0x6740848757067e 0x31f43df8025000e 0x3963d980a10f7a 0x11c2bf8e490979) (w 0x943de80e50a56 0x19f405087bf0f66 0xcc450740a198fa 0x19f41bc80cc81cb))))) (q (q (q (q (w 0x4266ed8650819b 0x2e4a0b7c0a10d19 0x66c396419d8b52 0x2bd418d83548337) (w 0x16ac4d8898512a2 0x7be5218a6b149e 0x7c617881dd179d 0x55c65082b90059)) (q (w 0x22645778ab3116a 0xb62f3889515ea 0x15043bc8dcd07f5 0x22d448387910572) (w 0x225457a889915de 0x7fe2f385b903f2 0x12cc0d5852919d9 0x34c23681130cd6))) (q (q (w 0x4022127cdb10ada 0x228458981ef000e 0x19ec295874f049e 0x2cc22f8a350afe) (w 0x419c0fc856508a2 0xe3418b8a6d01e6 0x1ea43df8fa1149e 0x419a003c7b314d6)) (q (w 0x28d422f85630f66 0x1c0138a010112 0x60c04140078f7e 0x2d4c15c8ab30c26) (w 0x36c457781570b72 0x3cc4c2813b168e 0x22d444a889914da 0x3e84527800715ea)))) (q (q (q (w 0x293a003c7a90f7e 0x45600387bf022a 0x293c6d881ef1141 0x1efc7e18b2101a6) (w 0x29ac2c380f314da 0x45418b838d0f66 0x38452741ef800e 0x1ea40f78a010f7e)) (q (w 0x23442df8a2481c3 0x924064814283df 0xfc4731424f879e 0x3464127427b85f2) (w 0x25fc2c381ef11f6 0x9ec1478305079e 0x29ac52786250bc2 0x1c52c87b30f7e))) (q (q (w 0x280401e80e1142a 0x15fc01387a914da 0xd7c13e403d871a 0x244c1198e1d03f6) (w 0x7f44178853119a 0x7745b483c71752 0x189408a89eb06c6 0x1ea453682f1130a)) (q (w 0x1c52c80e1142a 0x1efc52785ab007a 0x290a01ec7b314d6 0xf6003803d18fa) (w 0x1592070c0251485 0x26c44c289510636 0x290c53585b101e6 0x45657a800718fa)))))) (q (q (q (q (q (w 0x255c53687a7149d 0x45445084771d32 0x290c01e8a3514b2 0xf63d9800718fa) (w 0x16631b891100b1 0x182c2ee80e11f41 0x3438f8ae481c3 0x7be1888296822b)) (q (w 0x8ce6d082d5163d 0x452127d02911d5 0x2fc4b7427b8756 0x27644f88a0706d2) (w 0x16e45d3427d9456 0x345c46f8070851f 0xa6e2098a54852f 0x28644f782e513ad))) (q (q (w 0x272a15eca731452 0x27346b889cd0bc2 0xf44e942c19392 0x6ee17481ba8593) (w 0x294a160c2c113b1 0x105a16aca470bba 0x1de03d80770282 0x50a075c01301d5)) (q (w 0x540a140138026 0x2460488070802b 0x1c2055c0ab00e1 0x29c0384143861e) (w 0x4fe09f8070814f 0x1c2063c0c700e1 0x4e403840c5818a 0x1c609980708273)))) (q (q (q (w 0x29dc099c30d0285 0xb8638e8c008287 0x72a183c3070649 0x1ef401d41cb804a) (w 0xc2617c8aac8077 0x16208fc16f023d 0xa945af40598e3a 0xc3e012860e82df)) (q (w 0x148218dc5e71d61 0x5c0714325803e 0x38e5888d38802f 0x80a198c3471989) (w 0x151c535420380ae 0x1bcc040433b94a6 0x20635186a50dea 0xcfe4db88610f49))) (q (q (w 0xd4e31c863b20a1 0xca617b80b90651 0xd7e514875d144d 0x6921c2c5ed1d05) (w 0x2d1c69e417b82f6 0x1d4c5d3889506ee 0x34021cfc5e7004e 0x370c0fc880f02ae)) (q (w 0x2e0c57a8b130fba 0xd640698db11142 0xfbc1cf89c706f6 0x267c4b885e716a6) (w 0x28ac01387531272 0x289c82c8a1f1412 0x289c3d4835f0ee6 0x1ef476d8bba873f))))) (q (q (q (q (w 0x289c1cf89131626 0xd7e3df8a1f06be 0x131a1cfc21b0071 0x1624001812900da) (w 0x76c6cc406d8b16 0xab43f743ab8da6 0x151c5df873f0a26 0xf465778ca0876b)) (q (w 0x28a21efc9070869 0x1ef472e43fb8f66 0x16c44df843487fb 0xff451044138bba) (w 0xcc2b143fd8f52 0x16a410689151132 0x4743b744178bc2 0x177444f895e823b))) (q (q (w 0x106e2fa8b288833 0x53220ec7bf143d 0x1ecc82c44238286 0x3aa20ec41d0c16) (w 0xd5c56c8443832e 0x111e1b883030436 0x368a224cb131721 0xa5a227c90b1176)) (q (w 0x382c51542978c6e 0x376440c87a9034a 0x18342cb8d911b86 0x3cc20e893912e2) (w 0x241c5c1889905e2 0x287c381890b1176 0x1ef476d87bf0ee6 0x31cc51443fb87f6)))) (q (q (q (w 0x1ef4512841d0f66 0x9c044847d943a 0xfee1fe83fb13ea 0x287c6d884491141) (w 0x1ea43df8a291456 0x39fc3de841d0f66 0x12c06643fb87f6 0x108c69a830d0606)) (q (w 0x12e33e8189074e 0x287a066c37b123d 0x11f406689c71ad2 0x241c1fe83fb1412) (w 0x3b6c3ba890b1176 0x1ecc514841d0f7a 0xd7c3df87a91456 0xdcc3ed435f87f6))) (q (q (w 0x1d4c3a782151656 0xe9e323856086f7 0xbac3a487c105d9 0x1f6c1ab42ed8cf2) (w 0x10c0ef865087f7 0x1ef47ea43fd8fc6 0x5fc5fe441d8932 0x11f618188b08893)) (q (w 0x101e20384090019 0x1d22244c5f71d29 0x1ef465e448f893a 0x12862d88b80893f) (w 0x1262255cb831019 0x63c1af4499893e 0x12663b98498893f 0xade32c82b70ca9))))))) (q (q (q (q (q (q (w 0x3b82258c3ff1771 0x12ce2d581650d36 0x241c48a8ccf0d95 0xd7c3c48dd4896b) (w 0x13263c48044897b 0x27ca265c0bf1395 0x133642c89c306ce 0x3292268c5b11d25)) (q (w 0x3cbc72844df85e2 0x2b0c4938075014e 0x16c473b44f38ebe 0x27fc524862509fb) (w 0x280227fca7314be 0x141e52182c91abe 0xb6a284c045093d 0xc0c23f42db8b56))) (q (q (w 0x143e3af808888ff 0x144e1068c0916ad 0x56441f85e90769 0xa1c1568a9905b2) (w 0x313445d87370e7e 0xa1e2a389091216 0xab605983bb08fd 0xc9a1dac45f19cd)) (q (w 0x32fc52e43278782 0x297c33d8baa8a33 0x14763df8a6d186e 0x297453586ef14c9) (w 0x1bbc3d48a5e8a43 0x299a293c67b0822 0x104429385298f52 0x104407b45278cf6)))) (q (q (q (w 0x149e293867b0a5b 0x28ca297cfd5191d 0xa1a298ca310dde 0x10d473b8bcb08ba) (w 0x1e9c4c185ab050f 0x25244d4897d147e 0x11765da853114be 0x1e9c4c18cf9050d)) (q (w 0x26044a689ad1482 0x89c22e86ef186e 0x3f545da868d023e 0x14b429885210822) (w 0x30dc52f411f8a4e 0x11766ba8a6c850f 0x231c58089ff095d 0x149c5248a3b08ba))) (q (q (w 0x2abc4848e7488bb 0x1bc451a8a43076a 0x1ea47ea852708ba 0x1e9c0ce8a5288bb) (w 0x291c0f58a391ede 0x11767ea852708ba 0x1e9c67c82791499 0x16c41ca42799482)) (q (w 0x2904519827914ce 0x3640d3427994c2 0x117413c8a64872b 0x1dd213ccfd50a4e) (w 0x1c140128a67089e 0x149c7ea860b1ace 0x2932227c27914ca 0x113e227845d8f7e))))) (q (q (q (q (w 0x11543bb8de90649 0x2c0444189091bfa 0x2ac44638aaf05fe 0x189c22f87c719ce) (w 0x3f5437889b1130a 0x10413c80251ede 0x28d408f867d13d6 0x113c37882c90a4e)) (q (w 0x2cc18280ac823f 0x47c0c78a24864b 0x147422786f104f2 0x47e3d98279004a) (w 0x67631386bd0339 0x9e652186f11481 0x31ca227c46d1995 0x2f845ee44559236))) (q (q (w 0x179c6d186130e6a 0x2c4c7ea8bba895f 0x299448d84af116a 0x44430586f10f66) (w 0x446378845d0f12 0x15fc2be845502e5 0x44437887b314ca 0x4461c6811082e7)) (q (w 0x19ac2368ea508b9 0x4443b8874f1faa 0x104408f86ed02e6 0x44637887b314ca) (w 0x3a940b9c7bf149d 0x4443b98fd508da 0xfbc620817288ab 0x381c16680b3163a)))) (q (q (q (w 0x19ac3388755042a 0x1044376844708aa 0xc0c3af8111007a 0xe5a0b9c11f06e2) (w 0xe5e3c4835f0f7e 0x63c13c84d1034d 0x3643b98fd5072e 0x4441648173142a)) (q (w 0x22545a381a682e7 0x9e40698b1b072f 0x36ec05f818f1642 0x444164878902e6) (w 0x284052441186ee 0x104482f82df1faa 0x5cc6dd80bf0ee6 0x29608882c90f12))) (q (q (w 0xc9c1f887e502a5 0x1dcc1af82df0eca 0xb241b282f1017e 0x2c6c34a889c82a7) (w 0x54c0c7827902d6 0x29840528a1505e2 0x1e240b98dbb017e 0x4ec052c1110592)) (q (w 0x3de07b81118222 0xa1a09dc4ab120d 0x54e07b81110f52 0x4443d987a91755) (w 0x2e0c69d856c82e7 0x59448382fd05f6 0x9e62ee8cb30966 0x1ecc08887a914e5)))))) (q (q (q (q (q (w 0xb7e3d98a72850f 0x3e8a17ec7a913e1 0x2e0c01387a90a56 0x2eec259890705e2) (w 0x1ea452443278bba 0x11563d48a1a8823 0x104422a83270a51 0xa1c0b981530222)) (q (w 0x1a7405a8080864f 0x15942cb86350d36 0x2e0c46d87fb13b2 0xbe43af80891132) (w 0xd7c80d89071212 0xe0c14d818f0972 0x944ae89910b0e 0xc9c0128a671436))) (q (q (w 0x1dcc0b981530222 0xb3a040c0f7050e 0x348c2c58095029e 0x2264de89910822) (w 0x101c2b781331aa1 0x33641ed846d0902 0xb3e1bb86110a72 0xd5c1ac839f0019)) (q (w 0x1204203813313be 0xc9e1bb8cd907b6 0x9f418184470159 0x18640aa81a501e6) (w 0x1fa440f83270a72 0x2240c782cf0bd2 0x22ec22885650166 0x230c44c8b8310de)))) (q (q (q (w 0x241c480890b18e2 0x26444de829b0972 0x1dcc37a86f30f52 0xa1c17e80810a52) (w 0x44407b815302e6 0x2263d48cf68103 0x2061438cbd0102 0x2cac3388483080d)) (q (w 0x292207bc2150286 0x122c32982790142 0x3fc44ae8a670112 0xa1c04080f71436) (w 0x1bb408f815302e6 0x2063df87a90222 0x1af452a8bbb05bd 0x22653387bf14da))) (q (q (w 0x29cc4ec841314a9 0x2cec3d98ab70af2 0x1d7c52f8b791476 0x3e8c5d2835e81ef) (w 0x15e414d8d2304b6 0x26f44ae8991156e 0xeb4726875f1492 0x3dc16f8a6d0ee6)) (q (w 0x241c6038b831186 0x29b4564890110de 0x299c044890911b6 0x3de0508a490102) (w 0x47e5368bbf14a9 0x3f62bf80fd13b1 0x31f452485e31a91 0x58407e87710cf6))))) (q (q (q (q (w 0x26f44ae89910536 0x295453986270d7a 0x410c51d8231045e 0x155c1af87bf023e) (w 0x29cc73d838103a2 0x3dc4f886bd0f66 0x299c53680810ebe 0x3134483880b1186)) (q (w 0x242c45d89011212 0x37cc48340f78112 0x281c5338a6d0112 0x14e423540fd81ee) (w 0x15fc7c78e3108a2 0x2845248d5f13b2 0x242c45d89071132 0x3dc5038a730112))) (q (q (w 0x3de07e89f114aa 0x20407b811f1475 0x1afc0448909189a 0x1efc5338a6d14e6) (w 0x111c27940898f66 0x1a3207bc3710606 0x17452f40fd8f7a 0x1ecc14d831880bb)) (q (w 0x54e3df811f8f7a 0x389a075c0eb02dd 0xe043af835b178e 0x2a7c07541618606) (w 0xe043af840902c2 0x2c745e382cc81d7 0x3ae18180eb1366 0x24046598c7d1491)))) (q (q (q (w 0x47444641618d9e 0x27446184c7120a 0x162c73b890709ce 0x348c169843502ca) (w 0x11e437d8c7d1492 0x264432c8cad08f6 0x2b5434989f1137a 0x1b3c0b0860d10de)) (q (w 0x2243d98a7314da 0x295452f86250f7a 0x3ab4524409d8f7e 0x7f450d8c7d15b2) (w 0x5845a3809d03ea 0x1ef453687b314e6 0x297c3df8a5513e2 0x47621f8906813b))) (q (q (w 0x5861818d150549 0x340433686ed12cd 0x2d405681b3178e 0x15947c780b3017a) (w 0x241c4848899189a 0x1b3c14d86370eea 0x1ef45398a6d0112 0x27640b087b30702)) (q (w 0x1d7c04e867b0a1e 0x27c44de895d1322 0x292204ec1530f7e 0x222403640ad8826) (w 0x1f345248d231026 0x406c4bd8629031e 0x36446e18565008a 0x226443788310c96))))))))) (q (q (q (q (q (q (q (q (w 0x1dd448389011186 0x29cc14d86930d9e 0x1ef43d98a6d0112 0x1efc52a895d1322) (w 0x27c404e8a0703ba 0x27608e843480db 0x15b205ac1351585 0x158c228861112ee)) (q (w 0x4764168e74817b 0x54e52185e1149d 0x29ac523841714b9 0x3f5457e817f12da) (w 0x5ce63e816f9a46 0x2e0c45d82cf1431 0x245448c80d908a2 0x275c00482c51b92))) (q (q (w 0x29ac5328a4714a6 0x348c0bf8c2302fe 0x5cc2958fd50222 0x1b20d2c75f00da) (w 0xa9c48d41b38f1a 0x3f541c0875f0eea 0x18045f4422f9626 0x294c4eb80d715f6)) (q (w 0x26344f78a6b14ca 0x313445d822f12b2 0x244c48b89191706 0x3f5408881b3122a) (w 0x5f42d0423180da 0x120c19b8e9f0772 0x101c20f80a315b2 0x111c1f48c83059a)))) (q (q (q (w 0x8bc4898a8901ca 0xd7c11885db1f52 0x58402481a5031e 0xe043af81730a56) (w 0x5ce03681110f66 0x63c1af80f71fdd 0x6cc31b806d1a46 0x19b45e384f2834b)) (q (w 0x1dc42bf81a50dda 0x58431b83810ebe 0x2d4691856c834b 0x19ac336846d178e) (w 0xe043af87710afe 0x309a0d9c1610c6e 0x6e415e422f82fe 0x2cc15f83bb079e))) (q (q (w 0x5fc3af806d045e 0x8c620383e88373 0x2d45e38c4f0cdd 0x18dc1c0875f0372) (w 0xc220dcc9151706 0x179c4f289cd06ce 0x348c072818f06be 0x1bb438f82310372)) (q (w 0x245442a8b830366 0x1ecc0368161034a 0x1d7c3b8857f02e6 0x1d3419241618702) (w 0x2bd448a83552096 0x12445f988a11706 0x3ac6918afd00da 0x15fc0b08c7d0526))))) (q (q (q (q (w 0x1d7c1c081730ee2 0x380448940eb8f66 0xba41a38a3e82c3 0x54e57e81530bc2) (w 0x19ec63e87b302dd 0x120b7c06d01d6 0x76c21c8517012e 0x15a42c585891b0a)) (q (w 0x31345768a7d03ee 0x301c3fd803310e2 0x244c48b88c31132 0x14640dd8625122a) (w 0x27bc5358a4714ba 0x2543e5400592b2 0x131a019ce770ad2 0x221c01984e708b2))) (q (q (w 0xae437e818114fe 0x241c44c878d0f22 0x1b3c3ba890115de 0x240443780338b16) (w 0x26a44be877504ca 0xd1c3678a3f1292 0x17ac54e409798fa 0x244c1c281a303f6)) (q (w 0x2a3c2fd88b5119a 0x290c52c83d70c4a 0x25444d889eb0592 0x1a4c0028097130a) (w 0x2bf40bf815302de 0x3ac33d8c7d0f66 0x161c0875f00da 0xd1c36781a10ee9)))) (q (q (q (w 0x163df8004812f 0x3ae36c8b9511e5 0x4447ea825911f1 0x5be2bf80bc8223) (w 0x5ce4ef8f5b06b1 0x68631582ff1615 0x18f426e899d061d 0x8540a18f448347)) (q (w 0x18420d9c67f034b 0x15b20dcc53f0bbe 0x7ca0ddc589087a 0x2ea44b089210c52) (w 0xa1471641f385e6 0x7cc409883b0256 0x1a4033804f10ba 0xbcc5d48b13136e))) (q (q (w 0x2e4322832a809f 0x26dc5a08ba9009e 0xbcc1e085b11626 0x12e31b804a809f) (w 0x13e589804f1865 0x1ef43b990671865 0x19e3df8b1303b2 0x2702034c06b0255)) (q (w 0xc5c26689dd06ca 0x66e30d819a83e7 0x7de4c489551501 0x2c4c4db82f31c8d) (w 0x2cd4034828483f7 0x2ea409581810f4a 0x26dc42e82f30172 0xac42d88b131286)))))) (q (q (q (q (q (w 0x1f3c3f58815107a 0x2174179880f0fba 0x26dc27a801f009e 0x2c4c1e0877902ba) (w 0x1a4c5a083c10656 0xbcc58989b70932 0x393c52f404f83f6 0x2b2034c6371ebe)) (q (w 0x68c80e40ad98fa 0x3e8c08a8d23026a 0x2b4211803b0126 0x1144059830700d2) (w 0x22645c185630aca 0x1b3c3ba89071186 0x1a1c52a8a6d0112 0x1ecc14d8a7313b2))) (q (q (w 0x1ef43af806d0716 0x241c3de8ed88077 0xec503828f1132 0x29cc2bf89d914aa) (w 0xee08f87b30536 0x2cec63e87b309fd 0xec0368a071c9a 0xb7a034c7bd14da)) (q (w 0xfc5248907086a 0x1a1c33e8a3b18fa 0x1ef45368a5500da 0xf7c539403f80d2) (w 0x1dc46af875d1132 0x1b40e5838b1492 0x1ef4536803b14aa 0x72a01fc03f00d2)))) (q (q (q (w 0x2762034cc7d0cfa 0x348c05e403f807e 0x242c44c8b831176 0x29cc21a8319120e) (w 0x29b433e884d0eba 0x29540d88a490f7a 0xfc1c7803b00d2 0x27c5ef408980da)) (q (w 0x10d404e8e77120e 0x29cc0148a070c4a 0x26f402e8a3b0f66 0x29243de8a6d1322) (w 0x295401d80690362 0x22452f806d007e 0x16c43678c968077 0xee3df803a807f))) (q (q (w 0x291a02ecb8b0c25 0xaac16c40699996 0x19cc79f835a80db 0x1ecc4da40898c6e) (w 0x26f42f383a2813b 0x31340e040ad934a 0x1efc4d880ad1172 0x21404387a90f7a)) (q (w 0x21604e89b9136a 0xc0c3b083e51a09 0x1c60388064810f 0x276175838910ad) (w 0x2a72056c7550895 0x76042801d005e 0x2fea017c5c11a61 0x47e0bf82d50546))))) (q (q (q (q (w 0x22dc60584351459 0x22845c18a871626 0x1282095c56d17f6 0x271450680bf0bde) (w 0x9541078e5482bb 0x3a20d1c42b04a6 0xf1c0af40e982fe 0x2a1c06081b18ef2)) (q (w 0x103c079803d0046 0x22ec07485630aca 0x246444c8b831626 0x5fc3c689151226) (w 0x3943c641c19a46 0x10c2e841cb9512 0xcec06e87c514d6 0x2e1c2b88d910876))) (q (q (w 0x34247d48a390fba 0x25644c68a1914a6 0x22645c180672052 0xd7c0e589151226) (w 0x1d7401381c1031e 0x4ac00341c1810a 0x63c0bf811f01d2 0xd7c0339028800f)) (q (w 0x1e440138af5000e 0x1bb4335846d170a 0x62431b867d0382 0x1e3ae87a90076) (w 0x11b400388a10ad9 0x6240e086ed0cd6 0x18dc33e87a90076 0x6441f58486800f)))) (q (q (q (w 0x63c1af8e530236 0x1e2c6918fa10d9e 0x19ac00385db1f52 0x18dc33e81c10dda) (w 0x1d743a887a90076 0x1ef43df8189004e 0xd542c484ca800f 0x24040e7889910de)) (q (w 0x15643bc815d120e 0x348c0bf83b30776 0x45c6d4818f0272 0xec35886b3097e) (w 0x6243af80270ea6 0x1ea4049811500f2 0x120423687bf0eba 0x18dc336820f000e))) (q (q (w 0x3a940e740e98cfa 0xecc1dd855902ba 0x19c127411f8272 0x72c48a891310aa) (w 0x37fc5b5412b86be 0x8ba0aec17f18f2 0x5740d585230166 0x1e3448a89131132)) (q (w 0x5763df803b1a46 0x39247658ed108d5 0xec0ae818f0256 0x3bc44fb412b8f7e) (w 0x1bac074415d8356 0x83c0ae806100be 0x1bb433584810cda 0x1d7c0c487bd0256))))))) (q (q (q (q (q (q (w 0x1ea43a8875d004e 0x24c31b81150ece 0x1762030c0070cfa 0x3bc12e859f09aa) (w 0x2c60c78f730162 0x36a2077cd7912c9 0x35435c8117023e 0x3bc03180e90d76)) (q (w 0x3440588d2302fe 0x1204107815d00c2 0x1bb4335866d08da 0x1e43de87670256) (w 0x62400387bf022a 0x1d4c3ae80270ebe 0x18dc049867d0ea2 0xe5a003c7a90076))) (q (q (w 0x192030cdc301ba 0x9b409c812f09a6 0xc4c4fd40b184ea 0x1f6c1a9833881a3) (w 0x85479b836d169e 0x2d0419640d58606 0x22842d788c115ea 0x3a6042856d1702)) (q (w 0x35ca077c2fb1819 0x1cd46d14115968e 0x26342dc8ea51786 0x22cc3de87b3130a) (w 0xd42b68b83122a 0x1ea44bc89910bce 0xd64c481150f7e 0x2c6408ac49d1e55)))) (q (q (q (w 0x69c1a18cdc822f 0x21bc5f28032823f 0x9943ba890115de 0x21401a85b10d9e) (w 0xe840a880988067 0x55c0bc40998736 0x88a095c0350572 0x4be1f2876112fe)) (q (w 0x125a0aec4990ee9 0x18dc13d41798576 0x123450b41918cfe 0x7065388a2714b6) (w 0xd5a0e5d055144d 0x2e020e7c35b0886 0x30b46e641fb88ee 0x1bb418e42318912))) (q (q (w 0x94e04287e2849f 0x1f9a12cc0851535 0x2143f5425b810a 0xd4042806e84bb) (w 0xd4042876e80df 0x21401a87ee84f3 0xd404287f284f7 0xd40428a7e84fb)) (q (w 0xa6e01a87c4850b 0x1f22153c0350f99 0xd46a642b1806a 0xd404284568577) (w 0x20e01a8082859f 0xb4e01a80851ba5 0xb5604280351aa9 0xb7e01a80851bdd))))) (q (q (q (q (w 0x1f2a17dc03517d1 0x2141f642fd806a 0xc2601a8808860f 0xc3e01a80850981) (w 0xcc2189c0851e0d 0xd46ec4319810a 0xd40428120864b 0xc9e0428e168243)) (q (w 0x27e0428035013d 0x2a62196c0351089 0x2140184331810a 0xd4e04283cc8063) (w 0x2b8a137c08504dd 0x2144124359810a 0x9de042827686b7 0xd9e01a80851a01))) (q (q (w 0x3fe01a808501fd 0xe0e01a8085075d 0x80a021c0850085 0x2141304203810a) (w 0x2140ff4261806a 0xb601a802c83ff 0xe1601a808516f5 0xe5e01a80850969)) (q (w 0x34fa1cfc08507f9 0x2140fb43a3810a 0x3a601a80e8810b 0x94a01ac03501dd) (w 0x32dc13b40ef8536 0x241c48a858b0b12 0x37419241f7915a 0x4ae45b812a84ef)))) (q (q (q (w 0x285a1d6c8bb0179 0x9f218ac9ed062a 0x9452243af9056 0xf3652890570bba) (w 0xf6e040851114c5 0xa121efc6ed1b36 0x1c7c35c43e9910e 0xfa426343eb8c6e)) (q (w 0x73e18681ce87d3 0x81613e882b0409 0x7ba186c3051999 0x243c6d04145828a) (w 0x2dc452143ed9aae 0x2e9c44c89070f7a 0x10263d98a4687fb 0x1ef452143fd87fa))) (q (q (w 0x103a208cc73081f 0x26fc3ba442b868e 0x1ef452184398d9e 0x2cec2bc8a3d1a46) (w 0xff44fc8411145a 0xe921fec4090f52 0x36a1d2c7bf0f66 0x1c5068a4105e2)) (q (w 0x15fc53c8167004e 0xff44e583a5145a 0x36e3d98a470d9e 0xea1d2cc731459) (w 0x28fc1a383fd8f52 0x103c3d98a4701b6 0x36c3df817e81b7 0x32e42b640db8f66)))))) (q (q (q (q (q (w 0x10265778b470f26 0x1de2207c0d30589 0x2eec14782bb0626 0x2bec3d98a4702fe) (w 0x2c4c45b89151a66 0x36c44508b8315ea 0xec3058d231282 0x1425e428f9396)) (q (w 0xec3de8b210823 0xa3c06980db0877 0x291a066c377019a 0x33451f87b30856) (w 0x2e0c1d640cd8076 0x58c1aa428f9132 0x228457a8b131c02 0xddc59080d31b62))) (q (q (w 0x291c0bf804506be 0x3343af80270eba 0x33601d860b01b6 0x1ecc30587bd042d) (w 0x1de2066c0cd145a 0x141d24163855a 0x182c0bf80db1486 0xb40714217948e)) (q (w 0x7c46118c530a3e 0x85c36789f91d4a 0x5fc69187bd1486 0x182c06d89e3148e) (w 0x1ecc01d80cd141a 0x36e37e8284819b 0x33606687bf1479 0x332071c6ff0465)))) (q (q (q (w 0x153c25d42178f52 0x1c4c35942338906 0x692112c22512a6 0xd145ae41a586e6) (w 0xec0128216855b 0xd5652685e70bba 0x2cd417780271551 0x36a41ef42ef873a)) (q (w 0xbba0bec89302fa 0x1e2469185db1b4a 0x2e406080ee85df 0x3860708a4e81df) (w 0x2b201bc0370309 0x2d40f281c3000a 0xdc15283371586 0x63c1c0875f0c6e))) (q (q (w 0x2b605780250f7a 0x189c002868f0175 0xe043af83550142 0x36620c2c0250076) (w 0x7441cec45f15fe 0xafc19b80bb0166 0xdc05682a50cf6 0x1dcc2ed818f030a)) (q (w 0xd1c7d283810ebe 0x2b6012803b01c2 0xd54040862701f5 0x2f4c05d40fb81c2) (w 0x86c49380b3000a 0x34dc18183ef1366 0x129c013838101ca 0x1b3c11a804501f6))))) (q (q (q (q (w 0x2841aa86270102 0xd1c7d287891a46 0x1e24691849f01c2 0x3ee264835e8177) (w 0x3920c2c18f006d 0x1d41388b7f1632 0x33445e686b70dda 0xd7c2d38893176e)) (q (w 0x2d43ad8381031e 0x13541dd80af0c6e 0xec36780ad07c2 0x1d7c0c282a501c2) (w 0x176c3d48d230ee6 0x11f465380e4830b 0x168403c904d0236 0x24045748185132e))) (q (q (w 0xf8c1f0877709aa 0xe0436780ad0776 0x348c0c7835f0076 0x2b607085db0f52) (w 0x2a2417786ed0bfd 0x244c1e0863707e2 0xec0c7835f009e 0x1ea469180af0cfa)) (q (w 0x1c0a38296830b 0x1bb40be866c828f 0x51c0728a89030a 0x76433e890115d2) (w 0x18dc3b9803701f6 0x13c48980e1015e 0x63c1af80ad01a2 0x176c3d4803b1a46)))) (q (q (q (w 0x1ef41fe80bb0f7a 0x5fc1748c0a815b 0xba45a640af94a6 0x29cc52e8c7d02fe) (w 0x396a05dca530f52 0x215405083c50c6e 0xc6c48a8a4708da 0xd7c8148929092a)) (q (w 0x286433e87a914e6 0x145413d89ba81a3 0x63c494835e81c3 0x220457788b9015e) (w 0x294c19d849310f6 0x29cc4f780410f7e 0x1ef453582a30f52 0x1efc05d40e59472))) (q (q (w 0x23b205dc38b109a 0x14ba0beca5d0c4a 0xbc40be800703d6 0x39405d8027017e) (w 0x28e415187bd14d6 0x1dc2072ca1913ae 0x3f63af838701fa 0x28147d58363048d)) (q (w 0xa8c11381fd01fa 0x18940728a731432 0x3ba07ec7a914ba 0x77c0eb8b6308e2) (w 0x22fc3dd8aa114d6 0x2c2c466817f0b5e 0xbc40be8ba910fa 0x29cc1518a3912b2)))))))) (q (q (q (q (q (q (w 0x31f40668a5d0c4a 0x2ec535417d8f52 0x5f45028027052a 0x286451c80fd13de) (w 0x5fc23180ae8177 0x28e42c387bf015f 0x3f63d487bd14d6 0x124c2cb81590039)) (q (w 0x2e0c45d83ab1a66 0x2464461889910fe 0x3ea449483ed122a 0x29ac5398a530676) (w 0x28e40e987bf003b 0x1ef45358a730546 0x291c0c7835f0f52 0x3c1207eca1901fa))) (q (q (w 0x7ac58588bf1aea 0x281400382f114ca 0x27bc1c78e4d109a 0x28e407280bb01fa) (w 0xe7c06140bb9432 0x159c69981591002 0x22fc44a88b3064a 0x3442df840901ba)) (q (w 0x291c0c7835f2052 0xcec0e68af10c6e 0x256433e87bd14d6 0x28641518a3914e6) (w 0x1ea47d48a5301e6 0x1122061c0bb0afa 0x3ea40618a5d18fa 0x2ec51c87a90afa)))) (q (q (q (w 0x2ec3df85828187 0x29aa061c0c301cb 0x28e43de80af815e 0x2ec072857d0f52) (w 0x29ac0e9801c81fb 0x3f40c7835f0f7a 0x30c4f780e50afa 0x1ea45398a190176)) (q (w 0x22200ec2a31472 0xfbc0738b8708da 0x3dc10d835715b2 0x7340a68637016a) (w 0x1ef43d48a7314a6 0x741b8830318fa 0x66c49740898f7e 0x24c01b80170332))) (q (q (w 0x12940a686370096 0x2840a382150cfa 0x142200bc18f18fa 0x1ea400e80170112) (w 0x3744192401d8f7e 0x1ef43df80ae806f 0x763d48a39003a 0x12e3768923050d)) (q (w 0x3a044c1390765 0x11b43768b870692 0x19ec31b866f0cda 0x28645ad8a5d14ca) (w 0x3fcc52984b1082e 0x29cc53581f50f7e 0x743d48005019a 0x1bb46224093871a))))) (q (q (q (q (w 0x1d3c337866d08da 0x29cc00e867b0a56 0x144c52e40a18f52 0xefc06680a1015f) (w 0x24c3d48a6b14e6 0x1ea40578a728143 0xa3c48c40af94d6 0x5cc10f40bb922a)) (q (w 0xfbc30a86e70906 0x1e4437682870096 0x5fc07d80bb1c5e 0x14ac3df875314a6) (w 0x24c05080af0cf6 0xefc066838d0afe 0x743d4800514e6 0x1efc117878c8127))) (q (q (w 0x1ea453983bf0143 0x3a4236867b0096 0x33453983bf06d2 0x24c4eb80bf13de) (w 0x743d48005140a 0x2bc28c80a0815f 0x281404989d7017e 0x29cc1df801d000a)) (q (w 0x103c53240938f52 0x29cc21181431e42 0xe0a050c01d0f52 0x24542b1856508b2) (w 0x2be4508b8315ea 0x12c2bf80bb0f19 0x1a45f9846d13ae 0x29740508a19015e)))) (q (q (q (w 0xe2c529817f082e 0xefc04986870f7e 0x29cc535801d019a 0x5c208404b8f52) (w 0x1c0224069831e 0x342049c50f0a56 0x24c4eb82bd01b2 0x1a450c85bf03d6)) (q (w 0x29cc00e8a531f52 0x63c1af8c7d0f52 0x763de87bf0096 0x28ba025c2e506a5) (w 0x59a049c5b118e6 0xdc13740a18b06 0x2e0c58986490ace 0x245448988c31132))) (q (q (w 0x76c08440378d9e 0xb5400b83c313ca 0x170401b87910292 0x31cc05681d30b86) (w 0x28bc54389450ee6 0xd7c012803b0d9e 0x85a01bca4f031e 0x1ef452780370126)) (q (w 0x19d428789cc806f 0x244c5c18b1317e6 0x1a40a48a0f122a 0x293c3678037015a) (w 0x1dcc012803b031e 0xcc01d40378f7a 0x293c4a280ad0f52 0xde01b82170f7a)))))) (q (q (w 0x1dcc01b87a915f9 0x10d46ac40378f7a 0x24544898b831626 0xc1405182be8127) (w 0x285205dca8b079e 0xd7c67d8cb70826 0x270a061c03b0bc2 0x30c05d80ed0826)) (w 0x1ef4049879107de 0xec3b982170bc2 0x2ee0138ab7006e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1008898684031033397),(1,7018530801072249304749169099055123),(2,9372067517706553172136),(3,1121531013162131625),(4,1720444884228071515),(5,10403119255),(6,13825851550),(7,69826371084310),(8,495452590168391718),(9,981874339568910491),(10,981891931754954907),(11,1135044009993363625),(12,29319808685306892171640857),(13,1062978720179380399),(14,16913473660),(18,2089179),(19,16712114228),(20,110513066680473),(21,72846340961476386118508697),(22,103065612158145145279537176),(23,22818037837),(24,23576045938027306682605586),(25,4686036006804363370500),(26,1787965339641208836),(27,136904231067744),(28,873798943896756375),(29,17047691390),(30,136905305038960),(31,563012082741239881),(33,1747458785141817348),(34,1144037462735388731),(36,11275534473),(37,314466089897847857558575063044),(38,1080933733517140009),(39,229256563482677),(44,9408897950511454011578),(45,188022998654998),(46,871611341558262914637089013792),(48,4685887375919414681619),(50,13691617436),(51,1878137942200246325),(52,628949711471168434314700841087),(54,115463631965613179963539496),(55,222656339492894),(56,7527145383217088184475),(57,1040444775902650537),(58,950360688592978072),(59,1148547112629625007),(62,828762948696006679),(63,139104127639741),(64,136905305702511),(65,2877899259225504448536),(66,74956278805445373977673746),(67,139100503318692),(68,58639912860837070832418975),(69,604182445806381061909565915288),(70,594268649770232272849839915168),(71,1080987069898670280),(72,13020446739),(73,7768791824282360883512921813688411),(75,114857251058350690797592689),(76,777511577262194832877031866391),(78,1085478022457639065),(79,37936708231189),(80,75264155675688999914381464),(81,10403119253),(82,9187559541269309923439),(83,116011497177237),(84,4706091019217080967890390918381721),(85,116011497177239),(86,136904231067743),(87,1544804497485430875),(88,8670884048183659585691),(90,9187496482631813841058),(93,5152348601174977991218464740581428),(94,7140255034239514118719171476570204),(98,873787398689071253),(99,873797844385079445),(100,846779546229620895),(103,8560329705974935371934),(106,73753035326177461187027113),(107,188025011429401),(109,14462819373070820950046),(112,945824577541238800366258470942),(113,4685981960857706684457),(117,68726054158413),(119,22972025781610655768551428),(120,574473698879455158262861996185),(125,9187487457290550050943),(127,6936836652629520279874186728685592),(128,123160269275287),(129,113262516986030),(132,563009331613106212),(133,70730720777161780380655810),(134,130303403532450),(135,12544866943991743783003),(136,5111783786803968328191997549199452),(138,72846340961487381234901150),(139,596757225156504627076310384793),(140,918838790138970266),(142,210564866211931),(143,14094852773211753881655),(144,225328059175747842285173432324),(149,8519557858111722504271619231563800),(151,9335110968167892320409),(153,13020618931),(154,14698569890),(156,873801142920011931),(157,1715924790449463321),(159,986394983572717723),(160,123160269275294),(161,1040442027123564713),(162,909835989534859443),(169,628949711139082007741574668383),(171,1891580569482674205),(172,12987016787982039982109),(174,208922913775708),(175,58492968678424516077076338711212523524),(176,210564866080818),(177,940909694491995385805721534485),(178,4612172460519766843466),(180,1067474620473893042),(181,68726725238804),(182,55617229322867031479206024),(183,58492969240495238185576656055288184924),(185,69823066997088299727077529),(187,1058449279075770522),(188,131953275003048),(189,14094609578827983323160),(196,1121531012893302953),(198,7969853728537095381128),(199,16711901371),(200,1058472919515340958),(206,508965588275257417),(208,27716444195),(209,70126220784692042669564040),(210,8560329705973458854057),(211,188025011920918),(212,8781690634857772032165),(216,4237620762120475479057721726715040895913361412),(217,8523413686082866700457),(218,459394102711345189),(219,1042421683891437113186183790612),(220,12987016787981905911887),(221,7018560503774731604522907744747524),(222,71939757254718455763452074),(224,9372063008608361037918),(227,124806650757285),(229,136351925583923),(231,828762947891519640),(236,1711436585461309493),(240,10773132750418941878306),(241,71335294173751263377039523),(246,94569275629730),(247,13020651699),(248,486442639517196329),(249,819747501359177781),(251,8518926508086080329871886211514372),(252,186925366124612),(253,463922444840280084),(255,314474552489346697445557837828),(256,9371999958214516793416),(257,7464808181607999058473310184767492),(258,23576045938032805247467550),(259,10847144907794660253730),(260,1040445327000658083),(262,1720444884228038747),(264,127244054709397895025958953),(265,72544035579927663953559644),(267,16711893082),(268,15532644952703832072213),(271,819750800968704162),(272,1035923583082487970),(273,9335151508813493272732),(274,596758434229916222437499134114),(280,14093884482799261966367),(281,72846340961481884079562888),(282,1080956278068961333),(283,27716730950),(284,508963389252026441),(285,9298240003517442941000),(286,37783101313559912447172681),(287,7160314585620694014195641525182555),(289,572019281996030025),(290,1062978719843999914),(292,846779546430947482),(293,10847144936932121051175),(294,1324112719359836199),(295,8818394917390116438108),(297,1747438439814627332),(300,1769956437951479812),(301,1783467236833591300),(302,1823999633479925764),(304,2576101250941131395784070798860322),(306,4612172458870365184074),(307,9039976582587138564269),(308,132507192090782),(309,227055728287797),(311,14316384837784073363460),(315,1751954684563873796),(316,224855362748446),(317,213860246470686),(318,217708537167902),(320,8892371075659388567721),(321,596756921559801500884354351273),(322,215509513912350),(325,122608902586519),(329,9372081028507381202968),(332,71335294344907292147138732),(333,1751936541212688388),(334,131406673731742),(336,73751411801025943633617048),(339,1787965338231652356),(340,23690199062),(341,1720444884227596335),(342,13208332666024390746135),(344,1769950939722170372),(345,1342130966160039973),(346,1720571878760570927),(347,1612345298024710191),(348,210015244501039),(349,520014602124716410713876761506769803640836),(352,7140037126569159262526533700124696),(353,123160269250711),(354,572019282264465430),(356,136905304703000),(358,604170356437490934879188353175),(359,56494055995675010951002311697130209284),(361,4259921471596003675859213471909112409831440388),(364,1369121227842879528),(365,14020088499305101828141),(366,1369155862660481064),(367,1765480878152605755),(368,1148547663124029642),(370,4685896365526483279897),(374,72846562344937012799799465),(381,61146779990770796011112817503074746372),(382,216060678782980),(387,31132459499919444575141892),(388,1765463286167887918),(390,104466155479210),(391,8376949636931952490052127688450078),(393,32946032764349315459284996),(394,1116992775226982457),(396,14130777986340582334468),(397,572010483688128534),(398,6973441285741746045020),(401,1531261260526952485),(402,213861655527428),(403,22971841336692315527544836),(404,1387139475112755219),(406,15533946492997752774660),(407,70126220951332925597876386),(408,22971398560786952654913540),(409,38387564223372723652878391),(410,846777897163456660),(415,4612172441275964235818),(419,69827377897575),(421,1004406083547447455),(423,4685981960310501056553),(428,126045016344630416422379524),(429,188182603630526434778720468996),(431,16711630906),(435,2545848859249099292676),(442,60755311598650549368700949),(445,1103509467558240425),(450,2877975834164675854366),(458,1540300897656430617),(459,8518926508086707586727685281718276),(462,59378527141908),(463,960749069052707266935260413956),(465,22971214034791723016847364),(467,93090940984525743198740530),(468,99141657449598617896943640),(469,1603343594650181673),(471,162183199965214),(474,195720318378057),(476,72544109475045882166034568),(478,4685936919366223913033),(482,11437553315291882373142),(486,16644833375),(488,227057674412063),(489,71335294344894647226482863),(491,563006584780070953),(492,102816619602077),(493,131957099847791),(494,208915598811213),(499,16980213949),(500,32039412254177979615526942),(501,1058472919918264490),(505,1085496718383702182),(506,1720444883153936415),(509,70126220951325229083672742),(515,13825990839),(518,186923150975001),(521,563012082338586649),(522,13356212885382383886439),(523,572019281996030043),(524,3800466178931664953376),(525,210015244656719),(526,16913350765),(532,9335124487216131694765),(535,8523301085096462065828),(538,1711436585461620827),(539,1630372891680661578),(540,4612194978517903704089),(541,76775976929402352404070550),(542,3652793136153727483908),(544,871570240589225271613673144372),(546,8670893063630996660410),(547,9187518980838741270680),(551,188029844054107),(562,572019282264277054),(563,13423386818),(564,1022595298863129988764430729307),(567,1603350193397932105),(569,4685887375919414681625),(570,1711436584387567669),(574,927842690590482582),(575,9187577530382810521748),(580,210029673177119),(583,72846488539946319787458718),(584,9372081028507381448758),(586,69825095778326),(588,15704498285),(589,8892402627248079364297),(595,115759259423086409079865403),(596,1013420428419604630),(598,4685981960860928294960),(599,871548175663875464219966799897),(600,102816686727334),(606,1121498573877608575),(623,486447588527497269),(624,572008833682432025),(629,74960263815619088436625428),(630,25569230916),(632,16644636741),(635,1891581668994015287),(638,563012082405695556),(643,102767882226775956623589473),(646,9372026984762365821119),(650,210015244394575),(658,7010609521507941212313),(665,1044962122311262374),(672,12987070831177568460873),(676,12396644407632502292552),(677,12396716465226540220488),(715,188022998360095),(731,1139511872942653588),(735,572011035054530615),(744,38387564232380472663433271),(747,4686036005156035461182),(757,1720444883556900943),(769,139653010940122),(771,5132053801287243373167688953397268),(774,563009333626675250),(801,229255490011186),(843,1053937981793280162),(865,69823841733316148160954516),(868,195720250826797),(870,3416427),(875,14021182889409192509485),(879,132507057873052),(916,70124634342178756970676360),(928,103366643867802),(930,72544257098550713670836428),(934,14094370921041806483550),(948,38387453497865136886964274),(949,1860056472475123774),(984,873798943896707223),(1001,229256563884129),(1003,187473309761572),(1004,1098981125765111972),(1006,27984830499),(1010,3449141),(1014,15237235799160585879571),(1019,28454961202),(1020,194072325922838),(1021,28253634610),(1022,28723396658),(1031,208915598319661),(1032,3219739),(1035,3514715),(1040,1873567271356948535),(1041,3219749),(1043,3186983),(1045,3252519),(1046,3137917),(1051,3186987),(1059,4685981958111276548134),(1061,12765583799854018551837),(1062,9187577554024525136041),(1063,8560329682881969725576),(1064,3383607),(1066,3449143),(1069,1558298803558899738),(1070,3416379),(1074,7748737179928536990979777939341403),(1079,3383643),(1080,3416411),(1081,3187015),(1083,3252551),(1087,3449161),(1091,3219787),(1100,3449173),(1105,572015983461122070),(1117,3514721),(1120,3416421),(1121,3449189),(1124,9335124487216131555484),(1125,1085496718383702214),(1127,1603350194001715241),(1128,1098981125563646105),(1130,3383659),(1131,65289410679062857581273236),(1133,3481963),(1134,104465887043750),(1140,279807093454717276362448961568),(1145,195721459155021),(1149,11476992165),(1151,139100771770522),(1153,1531261260258500645),(1158,1720444883825385534),(1160,1071985919098699949),(1170,208915598680141),(1172,1720444883153936439),(1173,68727060832329),(1175,855784545857093782),(1176,2974053),(1177,208915598368797),(1185,208915598319645),(1189,14647174186978827886626),(1193,126456052408487),(1201,508967238213836873),(1202,76171182144862937689981130),(1205,1117021365884412015),(1207,4612172439626495467540),(1209,9408884439711296594073),(1228,68726658179140),(1229,846779546229661850),(1235,195720317820963),(1237,113263322398919),(1241,1121500773102297254),(1255,8855473066866287550488),(1261,13356212885382383886434),(1263,8523251547150365376687),(1264,15532644931812305838116),(1267,604184259195119492702319968408),(1278,9372081028507381432372),(1341,3121509),(1348,1720444884026351671),(1349,104466155479194),(1350,139104127639708),(1364,1099007517198532786),(1367,3481957),(1368,59380205125682),(1369,27717001295),(1370,22818234460),(1371,1121530461124108441),(1380,1630365194897940522),(1387,11363757331797856657444),(1390,572015983461122098),(1394,71939646596776409353797790),(1396,3383611),(1397,140200014946454),(1399,3383679),(1402,3416405),(1404,3394471156330082484244),(1405,1585320401456832537),(1412,104465887043734),(1413,27716763698),(1414,140200283381914),(1415,15200369340858342080520),(1417,3416445),(1419,563003836001116213),(1421,186925366075412),(1422,1121500773102297238),(1424,102816686727318),(1427,14020606462196490149980),(1429,1040435979809603753),(1430,22951878678),(1432,855784546461098150),(1433,1603350194404778020),(1435,855787295844245658),(1436,208915598630972),(1440,3416373),(1441,3137877),(1443,3383639),(1445,3137889),(1448,4685968444563615342645),(1449,210015244525630),(1451,1612358493171146790),(1454,196819494158374),(1460,37782326334113491792052260),(1464,208915598811228),(1465,71939794188723605458084010),(1466,210019539738721),(1470,1724931989905834009),(1473,3449175),(1475,69825498497086),(1476,136355617038435),(1483,7010609525906256240800),(1484,563009333962178633),(1485,208915598811233),(1488,208915598762076),(1489,188023401332809),(1490,127006143865001),(1491,186923151171609),(1492,27985199154),(1494,186921540558873),(1495,229254751510547),(1500,855786745887121574),(1501,208915598770273),(1502,13577366650332568428592),(1503,13577312605488510935113),(1505,210015244632161),(1506,1720444884228071521),(1510,8707921672961711882405),(1512,210563725279268),(1520,1896067126343770137),(1522,1720444884228071518),(1523,131405465313438),(1525,1585320401323122768),(1527,22817767497),(1528,140203706269879),(1529,188022797033497),(1530,12027736557651680100423),(1534,56631157817417),(1536,1071986469458731210),(1539,3449191),(1541,12987016787982040137801),(1544,230905965559902),(1547,4612194985665668710460),(1548,855787295844262058),(1550,3121505),(1551,4612122919274463854624),(1552,209465488818270),(1553,4686036005156035477596),(1557,1724940787072729168),(1559,589330793994077820207731531930),(1560,22952468574),(1567,495452590437023814),(1569,14094393462683536973886),(1571,1603343596931948585),(1572,196819964190793),(1574,3481969),(1576,4685981960310501392457),(1577,423388946199126041),(1578,210022760964158),(1579,932356736383549611),(1582,572019281996005426),(1584,138554573168797),(1588,1657393389933281360),(1590,1099002567986733239),(1591,4612194985665668808784),(1593,68727060791369),(1595,1711436585461260333),(1596,12544605724220924330038),(1597,1135039063399309484),(1598,16711991515),(1609,53882244333618),(1610,13355938164705535516714),(1616,210015244181535),(1621,4612194985665668546608),(1622,196819964190758),(1623,1058450378654703779),(1625,1711436585126076507),(1627,1720444882952609847),(1629,60755311598650549368701076),(1632,1035932929870848162),(1633,4686036006805235810396),(1637,188025011920966),(1639,1720444883153903647),(1641,1711436584387518493),(1643,9335110951675620638893),(1646,210015244476478),(1653,1044962122311262411),(1657,441403344574365721),(1661,115459278781731209726378008),(1663,8892402627248079315142),(1667,8892402629444485013660),(1678,1117015867520950365),(1682,14499618266382263214146),(1683,2842965),(1685,186923487027220),(1689,22817808461),(1691,1720444884228071486),(1693,30830375736082308503060484),(1696,25703497778),(1699,1630365194897940554),(1708,103372529604027306975887472),(1711,1531277205727256601),(1718,1720444882952609823),(1719,186923487027273),(1722,195720653922377),(1726,14093884491596361588791),(1729,1603340845535633449),(1733,8560194570494699405465),(1736,186923486715933),(1737,231454378844210),(1739,58487999441028388103404535769773309956),(1740,195720318099492),(1742,231454446002212),(1743,14094897809208430526543),(1744,1720444884227678255),(1747,16644915299),(1748,102266125508775),(1749,1720444883825385569),(1752,188025011970070),(1753,188026622828641),(1758,1139513522478555290),(1759,8523669583),(1761,186923151171603),(1762,22818234436),(1764,572019282264440900),(1767,188022796804115),(1768,188022796754963),(1777,13624737991),(1779,572025879401340950),(1780,208915598368813),(1782,15906611389),(1784,114857251139427585899315380),(1792,229256563753010),(1794,139100503318676),(1801,1139515171880190122),(1806,115463853326510728799469599),(1808,8301890620464873996441),(1809,1630372891680661546),(1815,210015244632155),(1818,15533743830464899809305),(1824,227057674887247),(1826,3137883),(1832,107212853936277),(1834,103915929772194),(1836,65288783480752204265234568),(1839,14093884491595489140783),(1850,208915598770267),(1851,563012082405703748),(1860,1720444884227645487),(1867,837759151493054619),(1869,70124486750212318741995656),(1875,8781713157805590405283),(1878,188026622582875),(1881,12987079853770187432016),(1883,11437553315291949621286),(1889,8855509136350269907053),(1904,563009333626634290),(1928,13691756731),(1936,8523224525002509721750),(1938,102816619372694),(1940,1080961229026295973),(1942,1878069771338784859),(1947,1040435979809628329),(1948,7342702750563246543845719276347490),(1955,8892371099299022782633),(1957,1040432131183288470),(1970,12215083159),(1988,1139544861982818491),(1994,1080990367828803655),(2019,9372063014105919160488),(2021,1062978719843868847),(2026,138554573144173),(2033,1144052860462170342),(2035,1711499815500619836),(2042,8707921672961711890605),(2049,228706942173246),(2089,1062978719843958959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474167 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e427084391429 0x33ec17c81608187 0x1ef42dc80c3138a 0x2ec0c7835f015a) (w 0xec01b8027156e 0x32dc0b78c788177 0xc5c34385b9015a 0x19c48988b51142)) (q (w 0xec23a89071132 0x30e1af80370176 0x2bc70088b50179 0x11cc01689cf0afe) (w 0x16e43de849105e2 0x178405d86870ee6 0xec061818f042e 0x1dcc08840bd806e))) (q (q (w 0xeca066c0370b72 0x128c0f781390346 0x1d34376866b0902 0x1dc420180930f1a) (w 0x1c31b8191156e 0x1a1c1c587bd019a 0x85c2f080bb062e 0xdc01d80c3031e)) (q (w 0xc740644007817a 0x724376871f17ce 0xcbc335866f0622 0x10d401e40bb8c6e) (w 0x85c48980931626 0x1ef400280fb031e 0x24e01b803b000e 0x19b40de8273043d)))) (q (q (q (w 0x24c3c6874d0dda 0x63c05d84830902 0x334002863701f6 0xec2dc80ad0f7a) (w 0x24e33d8007006e 0x33cc00c864502d5 0x16e414981f3017e 0x663b9849105e2)) (q (w 0xf41a389490065 0x1dcc00289fd0032 0xec63e82170bc2 0xd626180348033) (w 0x6205dc32d04f9 0x24c01b80070f7a 0x1ef401e8d58800f 0x2e0c58987750d9e))) (q (q (w 0xdc2dc89151226 0xec0568cb68033 0x282c6398a148127 0xdc2dc87bd0126) (w 0x63c1af8019000e 0x204610815c8033 0x2c4c21a810e8127 0x2f648a89131132)) (q (w 0x43c605893d0065 0x241c48588991176 0x2fe01d85e10b72 0x285444a8ccf061d) (w 0x1a4c05f8435021e 0x17842dc80bd0126 0x282a05ec6530076 0x1ef405e40bf97de))))) (q (q (q (q (w 0xdc00c8217000e 0x30e5f78200817b 0x28c431285eb0175 0x178415c8bef127a) (w 0xdc2dc803b199e 0x1aec1dd8c2e8177 0x3263bc84bf0236 0x241c2c4858b0eea)) (q (w 0x16e406180bb115a 0x1e34376879107de 0xdc2f08cb706be 0x3240ae40bb8076) (w 0x241c2c4858b0eea 0x2ec44a889910de 0x32dc1f786ed06be 0x17842dc87910f1a))) (q (q (w 0xf2a05dc0370076 0x219c3fd85bf05e2 0x24f4518825d0c4a 0x13a40a8829117de) (w 0x1dd43bc85890b16 0x244c44c8b1310e2 0x17842dc80bb122a 0xa1205dc0370076)) (q (w 0x1e4415c858b0302 0x1b6c577886f04b2 0x22640ab83bd0db2 0x2fc3128b99112a) (w 0x2ec49a8a0b1422 0x6410b85e1017a 0x1c01b803b0b72 0x2540a78128800f)))) (q (q (q (w 0x17846af84408033 0xec10b85070582 0x8ec5fe82128177 0x36c205ec5b90ee6) (w 0xfbc58e80d3015e 0x1c01d85b91886 0xdc63e8217015a 0x2f455b829316fa)) (q (w 0x2b401b85b90ee6 0x1fe460540bf8076 0x1bdc58e8a3101a6 0x30e621878d07de) (w 0x244c0db8b1302c5 0xdc3b985b9122a 0x32663e80ad000e 0x7d407c81d1161d))) (q (q (w 0x7ec4f38041046e 0x27ac7ca89b30832 0x28d452c803d0592 0x32462180c307de) (w 0x31f410b80bf000a 0x2b401b803b0b72 0x2c7201ec00706e2 0x1e4422383ef059a)) (q (w 0x3aca020c3710606 0x121429b8539047e 0x1ec410b860309b2 0x5cc31b821b016a) (w 0x1bb40528b1d1366 0x1043c8878d07de 0xc0c05680370076 0x1401e800706e2)))))) (q (q (q (q (q (w 0x2ad423f40058ee6 0x226458987790776 0x16e400289151226 0x352002c007006e) (w 0x1479b867d083e 0x1daa002c007007a 0x2c9c31b89010102 0x8541f784070a66)) (q (w 0x3201ecba50cfa 0x2840738107109e 0xd743ab81430a66 0x85433e803d1662) (w 0xf601d8379109a 0x10601d8bb901f5 0x1214046824f0cd5 0x3c940b987b1020a))) (q (q (w 0x160c022835f0616 0xddc020821b0ee2 0x142dc80ad007a 0x23600380370076) (w 0x2b94050c6ed001d 0x1204050866a814b 0x85c06980a50072 0x87404680690876)) (q (w 0xf41bb80410436 0xec00285b9015a 0x1060038773006e 0x2b402086370125) (w 0x10601b85b90076 0x226445d81730175 0x140c483890b0a6e 0x3b0c4b286b11966)))) (q (q (q (w 0x19ec63680ab089a 0x63c30182170616 0x197c331821b1642 0x12f41bb84b10cca) (w 0xec0568005007a 0x1c3b980370b72 0x20400740418082 0xddc59080d30082)) (q (w 0xf425e818f042e 0xec00380ad000a 0x12f2020c0370b72 0x2b4002803d07fe) (w 0xdc2dc803b000e 0x25c283403d8082 0x245448988991626 0x1dcc1f78c430083))) (q (q (w 0xf463e8005006e 0x1dcc02040698076 0x2a020cc7d0076 0x9cc1d98221156e) (w 0x32bc1bb8b210962 0xeec1af8b730616 0x1dd43bc84750d76 0x3fa040c6ed0b72)) (q (w 0x141c6af8489041a 0x240444c8b831566 0x1e3415c8081120e 0x2f4049848b0082) (w 0xd043b985b913fa 0x1a463e82170076 0xdc0568005007a 0x2dc42834005800e))))) (q (q (q (q (w 0x2c4c033835f031e 0x16e448a89131132 0x141c6938864807b 0xd7c0c782171736) (w 0x16e43bc84750776 0x1d7c013803d0ea6 0x1bf41c240418076 0x1e443c682b90302)) (q (w 0x85c28385e10b16 0xd042dc8391031e 0xec3af8027007a 0x240443789071132) (w 0xdc00380050082 0x1bf40418c1e80cf 0x54c10b878d1096 0x1141fa8189002e))) (q (q (w 0x1dcc3af803d1b42 0xf04480886f0076 0x2e9c164806706be 0x1c02089071132) (w 0xdc2dc8005004e 0x6c2002c7a90f7a 0x10f2003c90702ae 0xca00bc56d1b86)) (q (w 0x1efc00240278bde 0xde08e8cdc800b 0x18ec31c80c70d85 0x10667589aa807b) (w 0x210a022c2a71111 0x13bc189406780de 0x18443ba87790576 0x22dc483891502ae)))) (q (q (q (w 0x2d7415b820480d3 0x1400e40818c4a 0x760ad8326800b 0x9ba046c31f0eed) (w 0x11f2049cda104f6 0x101c219808b0316 0x40a045c36b0606 0x315c03840978802)) (q (w 0x9b4058800d099e 0x1d2c1d3407184e6 0x60c0c385708143 0xce41be81ec814b) (w 0x2ae1e78305067a 0xa9a056c2171489 0x11426240b185ee 0x2d631f8ea6808b))) (q (q (w 0x289a01dc03b14e1 0xc2c55440bb86be 0x163d98004817b 0x2f0a05fc1c50d2d) (w 0xf2061c915072e 0x94056403d8eae 0x33611481b48193 0x222068c27911c1)) (q (w 0x34742c4408983de 0x9405683cd14de 0x205c2c44025800a 0x19aa072c4bf0ffa) (w 0x205c2c540418082 0x15c404d8dcf0ffa 0x22d4272861081cf 0x3a636c8f2d02ca))))))) (q (q (q (q (q (q (w 0x1a42076c2b90061 0x1452d40f7800a 0x3ee00289d481f3 0x28da07ec0051405) (w 0x145374103800a 0x41e0028762820b 0x29a2087c0050f85 0x1450b4111800a)) (q (w 0x4e60028a628253 0x25520a3c0050b09 0x145284149800a 0x53e00289ec829b) (w 0x2e220a9c0050b01 0x147e3415b800a 0x5960028df082c7 0x13c20b3c0051fc5))) (q (q (w 0x14275416f800a 0x5fe0028da682fb 0x2120c0c0050381 0x140e54085800a) (w 0x61600283cc8307 0x25aa0c3c0050629 0x1dfc7e54005800a 0x169405641898e9e)) (q (w 0x63e2d080ac8317 0x1c20cdc59d0159 0x13e4222407184ea 0x6d638a849a8363) (w 0x6920dbc36b08f9 0x19dc11941a58cfe 0x86010835a837b 0xaa011c02306cd)))) (q (q (q (w 0x1d5414c402b8cfe 0x7e00f80ee8383 0x45a077c1330505 0x19fc05441178cee) (w 0xe2d880028153 0x80a0d1c4270345 0x179c025405180a2 0x3a62de80e88097)) (q (w 0x2b209ac1350159 0x137405641c589aa 0x72e26d80ac8393 0x2b20e6c5c50159) (w 0x17e405641d38b92 0x7ce2fe80ac83d7 0x2b20fac5cb0159 0x4f405641fb8b36))) (q (q (w 0x4de09b80ac827b 0x2b2098c1310159 0x173405642018b2a 0x81626b80ac8407) (w 0x2b209fc13f0159 0x168c056420d8b3e 0x562c38014815b 0x1752009c5870025)) (q (w 0x1d5c36142138b0e 0x1460298050842f 0x2ba029c06d05b9 0x86c1fd406d8bde) (w 0x37440dd40af8c76 0x2fc41618aea843b 0x1aec3d6871d05c2 0x1eac7ea421f81fa))))) (q (q (q (q (w 0x3c8401e421f843e 0x18e4181836f0f62 0x1e8c10f42218c76 0x4e435e8110843f) (w 0x162c17f81208453 0x1622090c8711752 0x48643881210986 0x1032117c1830ed1)) (q (w 0x1edc11442338b76 0x4f41d94229883a 0x8ee0c28adc846f 0x2fe124899b017d) (w 0x4e00a8013018d 0x1a200ac1f500c9 0x3b42b8423f8bc2 0x80c00a40ed830a))) (q (q (w 0x91e12b830c802b 0x62c10684fb0215 0x93e1b280fa8217 0x7cc1d987590419) (w 0x854497425d827a 0x7340e9806484df 0x2ec08d83b6839b 0x52443881210b16)) (q (w 0x74e09b80ac8243 0x1ec2a7848f01e1 0xaa03dc68505d6 0xbac16580f10e2a) (w 0x66a138c09d0d0a 0x7ac0cd4279838a 0x4d4143c1cb0507 0x72c358428f839a)))) (q (q (q (w 0x10cc78880ba8523 0x330a149c3ef07e2 0x97214ac5ef0b62 0x1dd405d85a71cea) (w 0xa5e07e8b13009e 0x4d406281c90159 0x31609b817702ea 0x68c2a88b970dd5)) (q (w 0x31ea0bac67f0c42 0x6640ba8ded172e 0x15ec2548e59031a 0x18320bac047035e) (w 0x41407e82f10d76 0x21dc5fa85768533 0x2d4c72f827d0686 0x2284489841b199e))) (q (q (w 0x122c35d82990fa6 0x6140888105068e 0xd0c6d84299829a 0xa8e450891316a6) (w 0xa960d682030189 0xbf429f86ff0509 0xb4406e873f0e72 0x313474d8db10b2e)) (q (w 0x245448b867f1706 0x61449481810b7e 0x31405d814d0292 0xade0d680470222) (w 0x1b443881bb1751 0x17842d482a300c2 0x53424582f10292 0x6ec10182b68377)))))) (q (q (q (q (q (w 0xd84546807f0dc6 0xec14c80fd0d76 0x98203fc1870252 0x1a8421b82ab03ae) (w 0x2f94544864b0d92 0x244c45f88db0e72 0x2c2c3fb8ab111ca 0xf6c0bf82f11752)) (q (w 0x4a403f81390377 0xec08880fd0d76 0x1ee40ba816680ff 0x1fe0c3836100fe) (w 0x940c280170c19 0x240444c8b8310de 0x41421a85ab120e 0xbc408881490d76))) (q (q (w 0x324245812901fa 0x1e8c03f87ad029a 0x34c1ba407f80fe 0x5d62d485710aca) (w 0x8f2130c7ad0299 0x40c088814d030a 0xa663d6823d820a 0x1fc35d80c90f46)) (q (w 0x328427183e88547 0x18a425f8aef12ca 0x240437686ff0dfa 0x1dd46118ee104ca) (w 0x17bc34981050222 0x2bbc5a3811e84cb 0xa141fc84948557 0x96400786ff0dfa)))) (q (q (q (w 0x3c13b864a801f 0x203c3bb8253063e 0x16d415588bf1202 0x4440a482650b66) (w 0x3662007c10505e2 0x22fc4808777063e 0x23942a1873e84ef 0xf24460805304b2)) (q (w 0x5bc0848651078e 0x41408181490d76 0x106c13d883f050a 0x1e2c2b842ab8222) (w 0x1fec17e80dd06a2 0x81c02989071956 0xc7c0eb81df0eee 0xa1441f882b0556))) (q (q (w 0x106c744827b04fa 0x2bbc4288b471942 0x1aec082834704ee 0x40c17881110292) (w 0xe740ef825883af 0xbf454680b90296 0x150c0b78ab102fe 0xbc408881490d76)) (q (w 0x1fc081812901fa 0x614154861684ef 0x52c04187b9029a 0x5fc17e8a8d01ba) (w 0x52e07982850292 0x192c39f81df00a5 0x1fec5578c4d122a 0x20fc13b814b0fee))))) (q (q (q (q (w 0x44435d827b050a 0x3f403f81d705e2 0xec0c382270252 0x1ee40a6414b8546) (w 0x245c6268bbf0553 0xaae35d86ff1d12 0x14f437e8c2b0835 0x81c13b8828856f)) (q (w 0xaac35d8c490e6e 0xec11380fd03ae 0x44403f81030546 0xbf215dc1870252) (w 0xa24325832b1ba2 0x20fc39f82d9019a 0x81c414882704ee 0xd444d382bb0dee))) (q (q (w 0x21545c18c07189a 0x245448b88c30fca 0xfe42fb8ca101be 0x1aec15582b70296) (w 0x40c17881110292 0x4a407e807f03ae 0xa8c01d8187044e 0x37c06e808480ff)) (q (w 0x37e1918d98819b 0x230c589808d0ca1 0x3f2046c9151226 0x9520a5c129049e) (w 0x11c3428e9b053e 0x1fc175816f03af 0x81e1b081870296 0x93e0a587c100fd)))) (q (q (q (w 0x16e412ac4ed1775 0xfdc1fc82d284ef 0x41435d82768513 0x81c0a5807f0f6e) (w 0x8203fc24f029a 0x1924328862b051a 0x81e0e280648043 0xae015807900f5)) (q (w 0x11c2bd818d1cb1 0x63610386b080f7 0x93e31b871f0521 0x39041e88e890105) (w 0xb645de427795de 0x9641d1884100d6 0x22cc4718c770a82 0x1ae2f382771202))) (q (q (w 0x5660ac8c1d19a5 0x14c36a85bd11d1 0x1bc142884304b2 0x39041e88c771d12) (w 0x22d44598b1315de 0x5642a3806b0c2e 0x52407982270bce 0x20a035c1110206)) (q (w 0x3a24667878d0dfa 0x333c06d878c82b3 0x1bfc06d42779d12 0x34788808881b7) (w 0x72c0e481c5012e 0x6c31b80b50d62 0x61c035814c8113 0x41409480fd0296)))))))) (q (q (q (q (q (q (q (w 0x5bc084406b8076 0x41436783c703be 0x14c1fc8066816b 0x24045778e890f1e) (w 0x1e3a029c7771956 0x19e744878d0612 0x964033816f0119 0x150c05a80530792)) (q (w 0x1b3c08181490a7a 0x36744734053820a 0x14c60b8737063e 0x3f40c382270d9e) (w 0x41408181110252 0x18dc02040538076 0xcfa020c6370d62 0x1acc05d829304ae))) (q (q (w 0x19cc04481c50482 0x1ac41b08de3001e 0x41431b81110d9e 0xf6c37b80f90082) (w 0x1ac0d780530dda 0x1fc0a581870076 0x3e088812901fa 0x44436782990191)) (q (w 0x3f2007c00f020a 0x8a4081812909be 0x1e8c00740418272 0x1ee4121814c80a7) (w 0x40c08880f900d7 0x236029803b001e 0x1c7c04b82370019 0x3e24044801b0ea6)))) (q (q (q (w 0x2e5c10340b587aa 0x65409881930336 0x44c44c8dc48213 0x6643c88153122a) (w 0x6ac084820d0bb6 0x6b40324113801a 0x99c8298433038a 0x18dc17187210312)) (q (w 0x4c40b781128263 0x44e12787870ea2 0x71428581b108cd 0x93c047811307ce) (w 0x182c05a80bb07e2 0x4e41ed8962811f 0xec08881030227 0x61c1b0808f00a6))) (q (q (w 0x3c03f814b0252 0x23e04680530076 0x116c229851b1a49 0x16245f2878d04ee) (w 0x22644388aef0ac6 0x302c45b88b51166 0x32da098c5e10b52 0x1bb421480bb030a)) (q (w 0x80c03286370c16 0x4a4081813103ea 0x25c100811882a7 0x244a08cc26d1fea) (w 0x1bb454485d10c86 0x4a407e82f11192 0xe6a0c4c1030a8e 0x226442e856b0642))))) (q (q (q (q (w 0x2a220c9c9151226 0x93c08c80bb02a6 0x7d410180650c6e 0x1fc09481030262) (w 0x54c0b7819282a7 0x2ec1f8818904ae 0x1fc31b824f0232 0x7d403285a705e2)) (q (w 0x40c07e81310406 0x4c404781130252 0x23400781030252 0xaa4029803b0222) (w 0x36a4128400f801e 0x14e31b8bcd0d6e 0x12dc236806d0ad9 0x52c0c380470cfe))) (q (q (w 0x3e2046c14d0bc2 0x14142f0808d18ba 0xbc42d381f50a02 0x534088812901fa) (w 0x1e8c01d800f0f72 0x3f41788c5c811b 0x1e8c01d81110252 0x254c0b6408f81f2)) (q (w 0x1d4c70981808227 0x10b421887870226 0x1fc0c38361084a 0x61404741538f46) (w 0x8a40dd408f8f72 0x44407e81290272 0x2d40e2805282db 0x35045f2405380c6)))) (q (q (q (w 0x3f4178813902fe 0x2d0c08f41898252 0x14c2d4806d02ea 0xd8474d84310312) (w 0x53402381110252 0x19fc3d1803b00c6 0x23c03f87b9030a 0x52c007808d030e)) (q (w 0x34c036805a80a7 0x84c0d681711976 0x1492046c5a7029a 0x93c3a2800d0152) (w 0x11c33f884f0c6e 0x18f409f83b6811f 0x91408c40a98eae 0x60408980a98152))) (q (q (w 0x6140c481e3011e 0x1ee4023811106c2 0xf9c0a5807f001e 0x80c03282e70f12) (w 0xd84046818700a6 0x61c0a5800f0f72 0x2363d1803b00a6 0x23e3d1816d0075)) (q (w 0x24540d5889902e9 0x1b407c811f0322 0x44e1b085a9082e 0x2b45c3846d0771) (w 0x6ac05d810907e2 0x11c33f8191016a 0x1e1c3a887b9029a 0x9b41228096815b)))))) (q (q (q (q (q (w 0x6040628065172e 0x61408980ad02a6 0xec04787870e9e 0x14c1f3808d0f46) (w 0x1fc1b087b9029a 0x3c02381110252 0x562029c14b030e 0xc8460f8779105a)) (q (w 0x16e401685651b22 0x3f40a580f30252 0x53402981050222 0x2ec1328088811b) (w 0x2bbc07c8cb70c6e 0x308c48086ed0dee 0x3f4178807f0eea 0x14c08281110252))) (q (q (w 0x14c08281110d9e 0x32dc06280ba811f 0x19414b89130b62 0x1b3c33f81a3172e) (w 0x169c310855102ce 0x39640cb8199011e 0x2340d7857b0952 0x3c023812906c2)) (q (w 0x4443c4814b030e 0x4b2046c053020a 0x1fb41e2832b02a2 0x15a417e824d0c8e) (w 0x226448082f11dc2 0x1dd448388550fca 0xa1413e882b1022 0x235c0698e890166)))) (q (q (q (w 0x6bc2bd84a915de 0x24042f785f50bee 0xd843678775030a 0x52c0948187044e) (w 0x44400780fd0292 0x23e0468053020a 0xfc4336891318a9 0x29c05d820f052e)) (q (w 0x8345cb825d0382 0x235c72c8f650346 0x6bc2bd84a900f6 0x19fc31b81850bde) (w 0x4a41b081670d9e 0x61c007804700fe 0x41408887890296 0x169c04685db00a6))) (q (q (w 0x68c12e408d811e 0x15ec03d81651cb2 0x53448385a7035e 0xa5430687fb1dc2) (w 0x4a407e82f106c2 0x4e40828111008e 0x19fc046817f0452 0x3c029878902ce)) (q (w 0x1a03dc14b030e 0x2bd444c8b47116a 0x22840ba4007912a 0x1de460f8b13033e) (w 0x6140038b1b0642 0x44407e814901e6 0x53406481050b62 0x3c03d803b0f5a))))) (q (q (q (q (w 0x14c1b081870296 0x3e0278820800f 0x14e4928a7b08dd 0x1ee0e4863d0d61) (w 0x5342d58ccf0255 0x1a046c9150bde 0x1b646cb408f8f82 0x3cb445d8cd305b6)) (q (w 0x47c48989191626 0x5240468b830b2e 0x23c0a685ab0bde 0x52c07987ab0076) (w 0x236003812901fa 0x1c04687b70209 0x29e1a2865c811b 0x1ac2056c02d03f1))) (q (q (w 0x18940ad80f905da 0x1c03f818702fe 0x1acc09c40c58c46 0x27407c895315ba) (w 0x314311802b04e2 0xbc403f814b030e 0xec003812901fa 0x23c0c2808d0192)) (q (w 0x301c1568574818b 0xa245a941099706 0x241c48a8157101e 0x11dc0298109116e) (w 0x5240a580f30252 0x6140a6803b01fa 0x1edc0828103018a 0x23c04680c9000e)))) (q (q (q (w 0x3e41768c0080a7 0x1c03f818700a6 0x5243fd80c280a7 0x1edc08282f1029a) (w 0x29c2ba40c381fa 0x11dc6088b83180e 0x14c0618138814f 0x32401d80070252)) (q (w 0x14e062808f011a 0x10438780a701f1 0x4a408180530dda 0x234064803b000e) (w 0x106062808f030a 0x3c4430b819f0e51 0x3c48c80bb1176 0x13c45a400f8f1a))) (q (q (w 0x2dcc0cf80bb0c2e 0x8940e38e55172e 0x154c082800f000a 0x82c66087b70a72) (w 0x3c46c5874912a6 0xac3428271013a 0x4a41b08041008e 0xbac07e807f0296)) (q (w 0x32401d8187000e 0x23c0c2814d011a 0x1bdc04480f8800f 0x3e376811107b6) (w 0x4dc03d8d07027d 0x3409e8b368083 0xf3c127801b012e 0x1cbc163830c8037))))))) (q (q (q (q (q (q (w 0x16c4770404f8a1a 0xdf447d824880a7 0xf3c182833d0672 0x1fe0e5819a80f7) (w 0xbc40a78ba50251 0x2ec46187fb188e 0xf6c5e28b51122a 0x22634981110076)) (q (w 0x2ea046c18518a1 0x73a047c129045e 0x404106409d8436 0x30e628803a814f) (w 0xfaa062c2050505 0x2340a640f18412 0x23608181110272 0x106020813d04d1))) (q (q (w 0x3ea058c2f50161 0x34438640d781ae 0x40609b817681a3 0x32084ca8d0319) (w 0x18dc0d9411383e6 0x4f40f9820c823f 0x8c481864c8257 0x7d413c412d85ee)) (q (w 0x159400c858a8297 0x6fc022401990e2 0x15b464a869f08f2 0x22645c186cd1a66) (w 0x36fc04d89151226 0x61411d88a31b56 0x6204dc14d0292 0x80c032401995ea)))) (q (q (q (w 0x5020a8c14b041a 0x5c2c441418696 0xe145958234802f 0x122466e82b907de) (w 0xc920a9c3410bde 0x3ada05cc39f0172 0x159a026c04d0496 0x1f43ca40b98172)) (q (w 0x192203ec5ef034e 0x25c709415785fa 0x7240e586ab03de 0xf543c3822303a6) (w 0xb9c0f180a882b3 0x7d4546806504da 0x4d2054c3d50406 0xf540ac82230202))) (q (q (w 0x566054877f0203 0x74c0a881cb0281 0x1d441ea805f026e 0x252a02fc1010ea6) (w 0x320a0c27d134e 0x1fe03f820d027a 0xa7402f84290211 0x1d4c1e9807f0696)) (q (w 0x564080874f0ea2 0x7240c5405f8152 0x335c05180aa80ff 0x2a63b083051516) (w 0x335c12484210541 0x80c0fa806504da 0xf543b083050202 0xf5465780a88157))))) (q (q (q (q (w 0xfbc1238ac88153 0x11a2084cd370de2 0x204400c41518b52 0x662d48ccf04ee) (w 0xa9202fc3d500bd 0x464032415987aa 0x18dc05a824f03ea 0x14d40a540b5951a)) (q (w 0x2a34032863d0d62 0x4dc09f8135001a 0x384c1398071027a 0x23fc1858caf19ae) (w 0x9ba032c3d507fe 0x1c63c883ef1862 0x23ec12280f10219 0x277c79440f18c6e))) (q (q (w 0xc0c07884070116 0x101c0b9408b86d6 0x722078c0f1021b 0x18f403186b70426) (w 0x18e47d80c703da 0x184c07080550105 0x22a02acd9f0c22 0x20e1b5830301e2)) (q (w 0x2ea46998d910171 0x2ac2045c8c115ea 0x13dc05d40c782de 0x4c46d8805f1706) (w 0x364070c14d0222 0xec081812901f6 0xea208cc7b90f46 0x2454192887f0fbe)))) (q (q (q (w 0x17c05d89290b7e 0x5bc070813101ba 0x151c0c28149044e 0x3cc0a681110206) (w 0x1ee43d1803b0232 0x67406440e18252 0x40c07081390186 0x1ee40c2814d0222)) (q (w 0x2ec00c805e8187 0x22845c189151252 0x660c2814d0222 0xbf42c48e4504ed) (w 0xf5443240e1887a 0x22b448a80bb028a 0x324c3fd85bf08a2 0x52408885a901c2))) (q (q (w 0xabc04c411988da 0x20a475b8813009a 0xbf442a885d054e 0x2454489862b0c52) (w 0x2ec49483f10b7e 0x1c178811900be 0xa402383b901fa 0x15b406e80fb08da)) (q (w 0x52400c8db117e6 0x4a40c2814d0ca6 0xec061867f0916 0x3ea00cc7b90f46) (w 0x22406c80fd0052 0x5340888789058a 0x1363d1803a808f 0x5fc0948185008e)))))) (q (q (q (q (q (w 0x1ee406180190272 0x228448980708033 0x3f4179808a808f 0x2bd42b380b31c0a) (w 0x524088816f008e 0x2e9405d8185029a 0xdcc08f87a30076 0x34ea023c7b90032)) (q (w 0x10dc350831b04be 0x1b3404883ef01a6 0x18ec31c8b311e96 0x122c0d281431226) (w 0x5fc04683db178a 0x2ec02382290272 0x1e8c10a8ba50076 0x194c3dc814d0032))) (q (q (w 0x8e200cc1490222 0xec3d6814d030a 0x3e4088810300d6 0x53420b809a808f) (w 0x2bec12d406b8f72 0x3ec6998cad00a2 0x301c62688bb054e 0xbfc01488c31132)) (q (w 0x245448b89190602 0x2d443c68c5d01fa 0x30fc02f84790176 0x1ee40a68185082e) (w 0x1bdc3128149008e 0x11e088801901f2 0x11c114806b0271 0x6407c86f70c4a)))) (q (q (q (w 0x663db804d0222 0x54a023c41700c9 0x22cc43881b91226 0x16a40a8806d10b6) (w 0x534088804701f2 0x46c18583d501fa 0x58c032803b11fe 0xd3c09c40478032)) (q (w 0x640a78111008e 0x11e07e803b029a 0x1d840a685e70c0d 0x3e437b80b307ca) (w 0xf943b081110106 0x6404381d11c0a 0x2f12026c03b008e 0x8a409c817f17a2))) (q (q (w 0x11c04381d1009a 0x1e8c0a681110076 0x136695814c808f 0x11a028c62b0c95) (w 0x8a40f840478f6e 0x3f400c814f02fe 0x39202fc0470252 0x1842b6811901c2)) (q (w 0xbc42d4813100da 0x11ec1ac828480c3 0x441fb83f9119a 0x3e40fe884716ae) (w 0x56454680b5001e 0x58c02580fb00c2 0x17c3db8111030a 0x11c09481490076))))) (q (q (q (q (w 0x3f40a68019029e 0x276c090400f8f46 0x244c16b84610d9a 0x2f942568dc9060a) (w 0x11c2d485e1011e 0x640a7800f07ca 0x463db8111029a 0x2f4432589310211)) (q (w 0xcf40518dbc80bf 0x17c0e888d1066e 0x1861f28761060a 0x364c5d781d50089) (w 0x151448a891317a2 0xccc6be84650a7e 0x1840c180bb07e2 0x1edc08883db0022))) (q (q (w 0x4a40a4800f0076 0x53400c814f008e 0x1e8c0bf81390452 0x21c41f790028023) (w 0x46c1bf858b0152 0x16a4182807b0b6e 0x1d843d1803b0bc2 0x16a40a88895156a)) (q (w 0xf943d1803b029a 0x11600783050022 0x23440f380630b6d 0x1e0400a820306fe) (w 0xc1402281010156 0x4400787610032 0x1ce416b82fa808b 0xbf419280db0086)))) (q (q (q (w 0x212c2c58127024a 0x244c48b8871189a 0x16a42f085bf196e 0x4a417280fa8087) (w 0x5540af4061829e 0x542b2861304fe 0x184079812f0b4e 0x246444c8b831176)) (q (w 0xec0218cb7122a 0x640a7814d0222 0x11405d81490252 0x3c00887b70f46) (w 0x3e3dc8185008e 0x86c09981351551 0x19dc67f83f30902 0x33fa008c70f0c6e))) (q (q (w 0x1c3c31b8011089e 0x4dc36f8040802b 0x203c4a1812c8033 0x2bd458987dd1752) (w 0x1f5c5d640419182 0x20422c803103ba 0xbdc18380850ae6 0x18940a482f105ea)) (q (w 0x250c47982528063 0x2c2c48388bf101e 0xad413d80310ff6 0x228446689130912) (w 0x4140a48dbf0082 0x3c01d80f90c4a 0x170c0608af88063 0x170407540438792))))))))) (q (q (q (q (q (q (q (q (w 0xbac1c481d6808b 0x69431c80ee808f 0x44036801480c3 0x22440bd805c8023) (w 0x2c45d38d91103a 0x116423085b91dc2 0x226457788bb0c9e 0x241c480890b1186)) (q (w 0x44114817f02ba 0x5342dc81490e66 0x3c01d848b020a 0x244c1448790802b) (w 0xb47008d33116a 0x16e40a481850096 0xbc401d8105029a 0x10c5b483c7001e))) (q (q (w 0x77400a812905e2 0x3c082814d0b72 0x12e1b98060802b 0xae02580470055) (w 0x5342dc818518a5 0x3ec023c00f020a 0x53c02581290056 0xc43d580fd002a)) (q (w 0x1f0408387ab01fa 0xd040ff4015801e 0x40c08280fd0292 0xae007803b029a) (w 0x5342dc80470159 0xac094800f020a 0xec00a816f01fa 0x36ca00ac7ab0f82)))) (q (q (q (w 0x2ec4838b211706 0x12c008800102ba 0x5342dc80fd020e 0x1f0401d8361020a) (w 0x60078015000e 0x1f04000816f0055 0xe12000c015000e 0x2c5c3c882b90462)) (q (w 0x5240c283191b7e 0x1894082814d0b72 0x1c1a080fd001e 0x3e43e0803b002a) (w 0x4d2000c7ab0002 0x461ff80bd195e 0x4e200ac0db0e71 0x2e94008814f119e))) (q (q (w 0x2e2015c00f020a 0x2d0457a80410142 0x1b3c3ba89431182 0x3f40a48b1307ba) (w 0x3c08280010222 0xf1c315801e8063 0x116404f89e10c96 0x230c44c802f0ac6)) (q (w 0x16c473a816b120e 0x95c46a8e22803f 0x441d888bf0272 0xeec1ff830b0056) (w 0x1b3c0ec87770176 0x862008c00f020a 0x2b5c4b7809f0172 0x1f9444c88c30d9e))))) (q (q (q (q (w 0x842020c5c30b82 0x2e94015814f0776 0xae00788c3020a 0x2b5c020809f0ac5) (w 0x1f9401580bb02fa 0x52400889071132 0x41407e86cf003e 0x1454634401f801e)) (q (w 0x962015c28501b6 0x2782020c80f07ba 0x962023c3c703be 0x241c44c8047005e) (w 0x3a24021802b0082 0x7c09482f11c3a 0x41436780fd0292 0x8a00fc00f0076))) (q (q (w 0x8e0ee8d830652 0x8440be8ba5029d 0x1b3c07e83c90182 0x7a020c00f020a) (w 0xc442988e51226 0x3c08380010222 0x2ec311826a803f 0x7a018cba5034a)) (q (w 0x39d4008404b8f5a 0x4600781050d9e 0x4440828149004d 0x176000800f0076) (w 0x4e4554821b0269 0x58c46784b10616 0xd8407e8105029e 0x37a030c00f000e)))) (q (q (q (w 0x184018810302de 0x2404461889900ba 0x3f40838011120e 0x41400081110d9e) (w 0x46007803b000e 0x8a018c04b0f5a 0x1f9446181dd00a2 0x12e33f89728047)) (q (w 0x12c0a780470045 0x3ec49581030082 0x3f400f80c91abe 0x16e43ba89071132) (w 0x41400081110d9e 0x8e0078031029a 0x524023818502bd 0x242c45d89071706))) (q (q (w 0x1b3c0a685b90eea 0x41409482f10086 0x3246af8023001e 0x241c44c80fd003e) (w 0x44436785b90eea 0xc40a681050002 0x46008801f801e 0x7743258185002d)) (q (w 0x357c07d804b029e 0x7c00380110192 0x230c44c8b8310de 0x1dd408189071202) (w 0xc40a685b91256 0x44436780fd0292 0x1e00781050002 0x3c0828b1b0191)))))) (q (q (q (q (q (w 0x230c44c8b33013e 0x3f473b8775120e 0x16c407c86250d9e 0x44400781050192) (w 0x3c000800702ce 0x122415c80d08003 0x2bbc2f78e2f1566 0x3c0824007968e)) (q (w 0x5e007810e8023 0x31ea00fc00f02cd 0x3c6304023801e 0x9600780248063) (w 0x3062007c00f0479 0x4743c6404187fe 0xcc4033873c8087 0x17dc6b6404784b2))) (q (q (w 0x4ac143800c8097 0x3a2436b804680a3 0x1b542a18c6e808f 0x18618b800080bb) (w 0x2c6a031c5ab047d 0x760308b39003a 0x63a031c06100c5 0x19603c81eb1d2e)) (q (w 0x45a014c0290001 0x19e00083030442 0x4542408039036d 0x2bc31b88cb036a) (w 0x433b830306d6 0x41bd80d480d7 0x6dc00580a680e3 0xeec0388049037a)))) (q (q (q (w 0x169c73a8777026a 0xdac057815d0932 0x19c0a386770606 0x33a024c00100d6) (w 0x66403f40718516 0x86c00681350072 0x6dc46e89df0016 0xdac181824f080e)) (q (w 0x79403a40798002 0x47a03ac001026a 0x43203dc00106da 0xdac1818079049e) (w 0x7cc038407f8002 0x2c244ef800b041a 0xdac18180af026a 0x7ac08940718002))) (q (q (w 0x418182808103 0x1c7c0e589108107 0x8c032828e810f 0x1fc0e580870062) (w 0x32c0d580128047 0x23ec0bc83350866 0x3245868405061a 0x4e000837f079e)) (q (w 0x2018c37f0001 0x794000406586fa 0x22e0f480008113 0x2046c3cf0001) (w 0xcd4000408f860a 0x26603081e08123 0x204dc3030001 0x32c000409f9516))))) (q (q (q (q (w 0x29e1f180008143 0x2054c36b0001 0x2bac00040ab9612 0x2be3ec8000815b) (w 0x2058c3d90001 0x18419340b59e6e 0x2f621780008173 0x2060c2170001)) (q (w 0x2c34000407380e6 0x32e0db80008187 0x7da067c30d0001 0x18403440d180c2) (w 0x356030821e80d3 0x201ec03d0001 0x6c00040db8442 0x2fe05f80008037))) (q (q (w 0x82027c04f0001 0x424000402180c2 0x602f800080c3 0x17e2f983f90f21) (w 0x33e2008273019d 0x32bc0fd83eb012d 0x23409a827502ee 0x734043809681bf)) (q (w 0x37c00d805102d2 0x6e31b80cf011e 0x1e445f08393183d 0x61418c80690ff6) (w 0x189401d802901f6 0x440a685b901f2 0x6145fe40518292 0x2ec07c80510206)))) (q (q (q (w 0x146008814d0b72 0xbfc167823301d9 0xae444c8b830602 0x1a43fd8dbf07ea) (w 0x53c1eb81850632 0xec1a085b900a2 0x2ec0a680f90c4a 0x602028c0110292)) (q (w 0x94a028c051030a 0x440a489331bd2 0x236c20a83b0810f 0x574486890907de) (w 0x3e409c8229000a 0x27a002c011011e 0x234002801916ea 0x53402885b90632))) (q (q (w 0x524008803b01f2 0x2d2c5f540058f82 0x223c16f854b16a6 0xbfc23c829b0562) (w 0x1fec2b680e71746 0x18940318dbf1706 0xec0a685e10b56 0x18a00cc0110292)) (q (w 0x440a48d6f1132 0x1ccc074801880a3 0x4401d814d0bc2 0x6600280f90176) (w 0x2eec49286db0039 0x2340a888951202 0x53400c8391011e 0x440a480050076))))))) (q (q (q (q (q (q (w 0x236c79c40058f82 0x2eec2eb890907de 0x66008808f0b72 0x38d2002c7ab0009) (w 0x242c07d88bb030a 0x140248067120e 0x126008814d0b72 0x3c405080a70121)) (q (w 0x266409c807f0dbe 0x26c00280db1e8e 0x1240b7814d0152 0x1aec12a40638022) (w 0x18c4cc813900f2 0x5342dc804902de 0x1263e08011000a 0x2ec0c181611251))) (q (q (w 0x18e00885b90252 0x24433781c3065d 0x2cc2368063011a 0xb45c185650ada) (w 0xa401e818500d2 0x4a401d80f30062 0x19dc0a685b90192 0xb60a48011000a)) (q (w 0x6145f98b8300d1 0x4a401d802d01f6 0x5342dc80c90092 0x1a2016c0110292) (w 0x5bc0c285631132 0xec0a685b9005a 0x1f0400881490192 0x158c0038894805b)))) (q (q (q (w 0xb42d886530e66 0x5bc06a803b0d8a 0x44002822900d6 0x1ac0b785628063) (w 0x4401685b1000a 0x11b43768cfe807b 0x20c665807d0182 0x1404d816b0166)) (q (w 0x2bbc4838b830152 0x442d887751202 0x230c01883b48093 0xf644c803d0272) (w 0x40c02487ab0075 0x16c43ba8907007a 0xc60088031005a 0x1c1c889010039))) (q (q (w 0x1784068889900c6 0x143298733029a 0x1b14094802d0b62 0x1eac01d86d90db6) (w 0x1f0400881490062 0x22d44898054800b 0x3cb405283f717e6 0xec01b805100da)) (q (w 0x4a401685b10e66 0x6140a68031000a 0x163e087ab0022 0x1400f40078222) (w 0x2e0c75680ac803b 0x1eb40a68435120e 0x1c008801d0192 0x4409d8434803f))))) (q (q (q (q (w 0x3ec130802d800e 0xc609480c90052 0x324018803f0205 0x4407c801f003a) (w 0x4c0c14031800e 0x16ac0168ee101f6 0x1b3c09480c9029a 0x4e0038011000a)) (q (w 0xc400e86250f5a 0x3ea00ec0f9003e 0x3c009802d0052 0x1409480c9029a) (w 0x13f200fc7ad0027 0xb6008800702de 0x42018c6530039 0x24a01ec0070d9e))) (q (q (w 0x52448389151942 0x93201fc0070022 0x1fec1e280d7075e 0x1bf401f88551706) (w 0x1c07d80d90dfe 0x21cc01780868093 0x2c4c596857317ea 0x244c44c8b830ff6)) (q (w 0x60c0248a89122a 0x36424582270176 0x1ec094802901f6 0xbe00e80310022) (w 0xbc00d8de70299 0xf401480fb01b2 0x74008807b0252 0x8c039402f8076)))) (q (q (q (w 0x534002801d0c6e 0x4401781031256 0x17dc0a04049800e 0x2e0c0668571078a) (w 0x18a431588c310aa 0xf411380c7007e 0x1c01886fd0dfe 0x2c4c010877680a3)) (q (w 0x170c48a89131186 0x89c2eb8a890b82 0x14400883f1007a 0x124094818302de) (w 0x86017803b0176 0x44495801b0299 0x40c010801d000e 0x31cc0814021805e))) (q (q (w 0x2d41f78036805f 0xde00e8011007a 0x4a4014839501f5 0x39d44838b83006e) (w 0xec0108011007a 0x26402b80028093 0x18ac411888702ae 0x3664016802b0ad2)) (q (w 0x17c024810302de 0x3134577886f1d12 0x242448088c31132 0x4a42d88e75120e) (w 0x89c3498021006e 0x524008803b007a 0x104c07d4003800e 0x3243d68029029a)))))) (q (q (q (q (q (w 0xbc00380110006 0x1c00180c90b62 0x3d407f40038022 0x15946d884890c26) (w 0x2e0c5778ab31176 0x1a4480890b1132 0x5340c285b91776 0x440a480310d9e)) (q (w 0x72401c4021800e 0x20400681350316 0x32c4ef809d0016 0x840118407021a) (w 0x18dc1a0809b0152 0xc367814f01c6 0x1c002801d0176 0x18c0a6400b8022))) (q (q (w 0x19442308548801b 0xd34116822b0e7e 0x68431480cd078a 0x230c42a87fb189a) (w 0xfc44789091202 0x328420d827b0126 0xc367814f01c6 0x440a4800707e2)) (q (w 0x48c11680148043 0x3741d083c5069a 0x20dc14d825904c6 0xf7404389331bd2) (w 0x217462686290c56 0x245c42a87fb1626 0x182c01089151226 0x4a40c183f1001a)))) (q (q (q (w 0x53c34980e30016 0x2ec01d86cf0006 0x440a480070916 0x524008803b004e) (w 0x434038400b800e 0x26c0548023080e 0x36002801d0c6e 0x3341e2822b0699)) (q (w 0x2154314862b1b32 0xfc401f80c71186 0x40c15b81290306 0xc367814f01c6) (w 0x3400880070176 0x3dc01d8c730b4e 0x40c495814d0006 0x1400380110016))) (q (q (w 0xacc3c583a0801b 0x2dc129883d00ba 0x9ec0378085012a 0x17cc1d58d990ad2) (w 0x230c44c8ae90be2 0x18a4315803301c6 0xb448389010e96 0x5bc00685b11cea)) (q (w 0x1a4c05d800b0206 0xec3678003029e 0xe0a48011000e 0x12bc0aa881902f5) (w 0x15946cf861304f6 0x22ec24482b90f1a 0x61444c8b8315de 0x2eec48389011216))))) (q (q (q (q (w 0x1b3c00d814d0b72 0x1c00880030076 0x9c01d4003803a 0x1c0a480110006) (w 0x2ac14580588007 0x1dc012879b097e 0x2e00e871d17e2 0x614009821d0099)) (q (w 0x22645c1886f0016 0x10d42d589071202 0xc06486cf029a 0x1c00881490916) (w 0x3a005c0030f5a 0x4400180c90d9e 0x2c3d68005000e 0x46c061400b8006))) (q (q (w 0x21bc0a680c910b6 0x2c2d887751202 0x4436780030192 0xe00187ad000e) (w 0xe64350400b8272 0x241c48487fb11b6 0x106c0258d370126 0xf401d83db094e)) (q (w 0x1c00881490016 0x360bf80050006 0x242007c0030176 0x4fc00b8e211ca2) (w 0x1043a0817911f6 0xffc058808d174a 0x2a400784b10436 0x22007c01d000a)))) (q (q (q (w 0x3c73a890115de 0x44003800b0076 0xc0064009807a 0x42c1028096801b) (w 0x1d3c051818b013e 0x2f405780910102 0xa403a867f011a 0x3e00e800300ca)) (q (w 0x314240804f0351 0x2fc0e6813f0c72 0x1d4007808b0112 0x194046808f0052) (w 0x3e00e80050006 0x2bbc48488e5008d 0x22fc55788c10b86 0x40c6ba8c73008a))) (q (q (w 0x5340948227001e 0x241ed817f0032 0x3405d808d0076 0x2c0088149000e) (w 0x3e001803d000a 0x2e847f385c30171 0xc00280110292 0x2bbc03040138016)) (q (w 0x4c484890111b6 0x53c022800103b6 0x2ec0bf803b001e 0xf40058007001a) (w 0x14a000c0030022 0x236c0bf8d47006a 0x17cc13e8e751212 0x4a42d885d707ee)))))))) (q (q (w 0x241ed80430be2 0x2c0a4803b0002 0xc003803d0022 0x160648001800a) (w 0x14000843504c1 0x532003c0070022 0x2ac3d680d300b6 0x7c00080050816)) (w 0xf40008b8302fe 0x389070006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h42 h43 h44 h50 h52 h58 h59 h61 h64 h96 h107 h114 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2474167 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,Z4059,Z913,Z913⟩,(R u96 Z1562 96),Z2424⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3656,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1060 6),Z1775,Z2690⟩,⟨⟨Z554,Z3873,Z554,Z554⟩,(R u57 Z1235 57),(R u70 Z1946 70),Z2817⟩,⟨⟨(R u7 Z700 7),Z3969,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1414 96),(R (R Z2270 u106 106) u107 107),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3488,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z947,Z4084,Z947,Z947⟩,(R u128 (R u96 Z1620 96) 128),Z2483⟩,⟨⟨(R u65 Z396 65),Z3718,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1103 70),Z1833,(R Z2722 u61 61)⟩,⟨⟨Z590,Z3899,Z590,Z590⟩,Z1281,(R u7 Z1978 7),Z2845⟩,⟨⟨Z746,Z3997,Z746,Z746⟩,(R Z1454 u61 61),(R Z2326 u125 125),(R u128 Z3291 128)⟩⟩,⟨⟨⟨Z161,Z3546,Z161,Z161⟩,⟨Z984,Z4135,Z984,Z984⟩,(R u65 Z1670 65),(R Z2537 u114 114)⟩,⟨⟨(R u42 Z440 42),Z3776,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u71 Z1146 71),Z1860,Z2756⟩,⟨⟨(R Z627 u69 69),Z3921,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1322,Z2022,(R u128 Z2890 128)⟩,⟨⟨(R u1 Z811 1),Z4015,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R u42 Z2346 42),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3596,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4158,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u50 (R u42 Z1710 42) 50),Z2626⟩,⟨⟨Z495,Z3825,Z495,Z495⟩,(R u96 Z1191 96),(R Z1901 u69 69),Z2787⟩,⟨⟨Z656,Z3939,Z656,Z656⟩,Z1375,(R u42 Z2135 42),(R u121 Z2979 121)⟩,⟨⟨Z866,Z4036,Z866,Z866⟩,(R u96 Z1518 96),Z2385,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z4063,Z924,Z924⟩,(R u96 Z1566 96),(R Z2433 u107 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3665,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1071 6),(R Z1798 u107 107),(R Z2694 u114 114)⟩,⟨⟨Z564,Z3877,Z564,Z564⟩,(R u121 Z1252 121),(R u70 Z1951 70),Z2823⟩,⟨⟨(R u71 Z714 71),(R Z3973 u60 60),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1418 96),(R (R Z2297 u41 41) u61 61),Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3500,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z4088,Z952,Z952⟩,(R u96 Z1627 96),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u65 Z405 65),Z3733,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),Z1839,Z2730⟩,⟨⟨(R Z601 u5 5),Z3903,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1293 u58 58),(R u71 Z1994 71),Z2850⟩,⟨⟨(R u96 Z768 96),Z4003,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1462,(R u42 Z2330 42),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨⟨Z188,Z3566,Z188,Z188⟩,⟨Z990,Z4139,Z990,Z990⟩,(R u65 Z1681 65),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z453,Z3783,Z453,Z453⟩,(R u71 Z1153 71),(R Z1876 u5 5),(R u50 Z2760 50)⟩,⟨⟨(R Z632 u69 69),Z3927,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1339,Z2033,Z2908⟩,⟨⟨(R u65 Z830 65),Z4020,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2359,Z3319⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3606,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,(R Z4162 u60 60),Z1035,Z1035⟩,(R (R Z1744 u106 106) u114 114),Z2639⟩,⟨⟨Z512,Z3829,Z512,Z512⟩,Z1202,(R u6 Z1915 6),(R Z2802 u114 114)⟩,⟨⟨(R u70 Z668 70),Z3946,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3094⟩,⟨⟨Z882,Z4043,Z882,Z882⟩,(R u96 Z1523 96),(R u43 Z2389 43),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3443,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z4071,Z929,Z929⟩,Z1571,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z368,Z3691,Z368,Z368⟩,(R u6 Z1077 6),(R (R Z1823 u44 44) u52 52),(R Z2699 u114 114)⟩,⟨⟨Z574,Z3881,Z574,Z574⟩,(R u121 Z1260 121),(R u7 Z1965 7),Z2835⟩,⟨⟨(R u71 Z723 71),Z3977,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,Z2307,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3510,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z963,Z4107,Z963,Z963⟩,(R u128 (R u96 Z1633 96) 128),(R u57 Z2503 57)⟩,⟨⟨Z417,Z3756,Z417,Z417⟩,(R u7 Z1124 7),Z1843,(R Z2747 u125 125)⟩,⟨⟨Z610,Z3907,Z610,Z610⟩,Z1312,(R u71 Z2002 71),Z2857⟩,⟨⟨Z787,Z4007,Z787,Z787⟩,(R Z1476 u125 125),(R u42 Z2335 42),(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3572,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1001,(R Z4144 u60 60),Z1001,Z1001⟩,Z1693,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R Z473 u106 106),Z3789,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1163,Z1883,(R u50 Z2765 50)⟩,⟨⟨(R u6 Z641 6),Z3931,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1348 u59 59),Z2048,(R u121 Z2933 121)⟩,⟨⟨Z845,Z4027,Z845,Z845⟩,(R u96 Z1509 96),Z2371,Z3328⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3623,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,(R Z4166 u60 60),Z1043,Z1043⟩,Z1749,(R Z2645 u123 123)⟩,⟨⟨(R Z526 u107 107),Z3837,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u57 Z1220 57),(R u6 Z1923 6),Z2808⟩,⟨⟨(R u70 Z677 70),Z3951,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1405,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R Z3102 u123 123)⟩,⟨⟨(R Z896 u114 114),Z4047,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1547,Z2396,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3469,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z937,Z4075,Z937,Z937⟩,Z1578,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3710,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1093 70),Z1829,Z2707⟩,⟨⟨Z579,Z3885,Z579,Z579⟩,Z1274,(R u7 Z1973 7),Z2840⟩,⟨⟨(R u71 Z730 71),Z3984,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1439,Z2317,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z977 u52 52),Z4111,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1653 1),(R u121 Z2528 121)⟩,⟨⟨(R u42 Z431 42),Z3761,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u7 Z1130 7),Z1849,(R Z2752 u125 125)⟩,⟨⟨Z618,Z3911,Z618,Z618⟩,Z1318,Z2011,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4011,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1480 u125 125),(R u42 Z2341 42),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3579,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1009,Z4154,Z1009,Z1009⟩,(R u50 (R u42 Z1701 42) 50),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u43 Z484 43),Z3805,(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1184 u32 32),Z1890,(R u50 Z2770 50)⟩,⟨⟨(R u6 Z648 6),Z3935,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1371 u123 123),Z2062,(R u121 Z2944 121)⟩,⟨⟨Z856,Z4031,Z856,Z856⟩,Z1513,(R Z2381 u106 106),Z3337⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3651,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1053 u69 69),(R u43 Z1760 43),Z2680⟩,⟨⟨Z539,Z3854,Z539,Z539⟩,(R u57 Z1229 57),(R u70 Z1938 70),Z2812⟩,⟨⟨(R u7 Z691 7),Z3963,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,Z2266,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z903,Z4054,Z903,Z903⟩,Z1553,Z2410,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,(R Z4060 u60 60),Z916,Z916⟩,(R u96 Z1563 96),(R Z2429 u107 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3658,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1063 6),Z1778,Z2691⟩,⟨⟨Z557,Z3874,Z557,Z557⟩,(R u121 Z1246 121),(R u70 Z1947 70),Z2819⟩,⟨⟨(R u7 Z703 7),Z3970,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R (R Z2271 u106 106) u107 107),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3489,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z949,Z4085,Z949,Z949⟩,(R u128 (R u96 Z1622 96) 128),Z2488⟩,⟨⟨(R u65 Z399 65),Z3719,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1105,Z1834,(R Z2724 u61 61)⟩,⟨⟨Z592,Z3900,Z592,Z592⟩,Z1283,(R u71 Z1988 71),Z2846⟩,⟨⟨Z752,Z3998,Z752,Z752⟩,Z1456,(R Z2327 u125 125),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨⟨Z162,Z3550,Z162,Z162⟩,⟨Z986,Z4136,Z986,Z986⟩,(R u65 Z1673 65),(R u50 Z2547 50)⟩,⟨⟨Z442,Z3778,Z442,Z442⟩,(R u71 Z1148 71),Z1869,Z2757⟩,⟨⟨(R Z628 u69 69),Z3922,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1328,Z2023,(R u128 Z2893 128)⟩,⟨⟨(R u65 Z821 65),Z4016,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1490,(R u42 Z2348 42),(R u128 Z3311 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3598,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),(R Z4159 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1720,Z2627⟩,⟨⟨Z501,Z3826,Z501,Z501⟩,(R u96 Z1194 96),Z1905,Z2788⟩,⟨⟨(R u70 Z661 70),Z3940,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1377,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R (R Z2998 u106 106) u114 114)⟩,⟨⟨Z872,Z4039,Z872,Z872⟩,(R u96 Z1519 96),Z2386,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,Z4065,Z925,Z925⟩,(R u96 Z1567 96),Z2435⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3668,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1073 6),Z1799,(R Z2695 u114 114)⟩,⟨⟨Z566,Z3878,Z566,Z566⟩,(R u121 Z1255 121),Z1952,Z2824⟩,⟨⟨(R u71 Z717 71),(R Z3974 u60 60),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1419 96),(R (R Z2299 u41 41) u61 61),Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3501,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z953,Z4089,Z953,Z953⟩,(R u128 (R u96 Z1628 96) 128),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u65 Z409 65),Z3735,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1118 7),Z1840,Z2736⟩,⟨⟨(R Z602 u5 5),Z3904,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1294 u58 58),(R u71 Z1997 71),Z2853⟩,⟨⟨(R u96 Z771 96),Z4004,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1466,Z2332,(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨⟨Z189,Z3568,Z189,Z189⟩,⟨Z993,Z4141,Z993,Z993⟩,(R u65 Z1682 65),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z459,Z3784,Z459,Z459⟩,(R u71 Z1155 71),Z1879,Z2761⟩,⟨⟨Z633,Z3928,Z633,Z633⟩,(R Z1344 u59 59),Z2034,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z832 65),Z4023,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1502 u32 32),Z2363,Z3320⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3610,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z4163,Z1037,Z1037⟩,(R (R Z1745 u106 106) u114 114),(R Z2641 u123 123)⟩,⟨⟨(R Z522 u107 107),Z3830,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u96 Z1207 96),(R u6 Z1918 6),(R Z2805 u114 114)⟩,⟨⟨(R u70 Z670 70),Z3947,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1402 96),(R (R (R u42 Z2143 42) u44 44) u58 58),(R u128 Z3095 128)⟩,⟨⟨Z892,Z4044,Z892,Z892⟩,Z1525,Z2390,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3445,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z4072,Z931,Z931⟩,Z1573,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3696,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1086 70),(R (R Z1825 u44 44) u52 52),Z2700⟩,⟨⟨Z576,Z3882,Z576,Z576⟩,(R u121 Z1261 121),(R u7 Z1967 7),Z2836⟩,⟨⟨(R u71 Z726 71),Z3978,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1429,Z2309,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3512,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u52 52),Z4108,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1634 96),(R u57 Z2505 57)⟩,⟨⟨Z421,Z3758,Z421,Z421⟩,(R u7 Z1126 7),Z1846,(R Z2748 u125 125)⟩,⟨⟨Z612,Z3908,Z612,Z612⟩,Z1315,(R u71 Z2003 71),Z2859⟩,⟨⟨Z792,Z4008,Z792,Z792⟩,(R Z1477 u125 125),Z2337,(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3574,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z4145,Z1002,Z1002⟩,(R u42 Z1695 42),Z2594⟩,⟨⟨Z474,Z3791,Z474,Z474⟩,Z1167,Z1884,(R u50 Z2766 50)⟩,⟨⟨(R u6 Z642 6),Z3932,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1356,Z2049,(R u121 Z2934 121)⟩,⟨⟨Z847,Z4028,Z847,Z847⟩,(R u96 Z1510 96),(R Z2376 u106 106),Z3331⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3642,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z4167,Z1045,Z1045⟩,(R u43 Z1751 43),(R Z2646 u123 123)⟩,⟨⟨Z527,Z3839,Z527,Z527⟩,(R u57 Z1223 57),(R u6 Z1924 6),Z2809⟩,⟨⟨(R u70 Z679 70),Z3952,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1406 96),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3158⟩,⟨⟨(R Z897 u114 114),Z4048,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1549,Z2398,Z3385⟩⟩⟩,⟨⟨⟨⟨Z35,Z3470,Z35,Z35⟩,⟨Z939,Z4076,Z939,Z939⟩,Z1579,(R u128 Z2464 128)⟩,⟨⟨(R u1 Z382 1),Z3712,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1095 70),Z1830,Z2712⟩,⟨⟨Z580,Z3896,Z580,Z580⟩,Z1275,(R u7 Z1974 7),Z2841⟩,⟨⟨(R u71 Z732 71),Z3985,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1450 u61 61),Z2320,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3521,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,Z4112,Z978,Z978⟩,(R u1 Z1656 1),(R u121 Z2529 121)⟩,⟨⟨Z433,Z3762,Z433,Z433⟩,(R u71 Z1139 71),Z1850,Z2753⟩,⟨⟨Z619,Z3912,Z619,Z619⟩,Z1319,Z2016,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z802 1),Z4012,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1481,(R u42 Z2342 42),(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3589,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1013,(R Z4155 u60 60),Z1013,Z1013⟩,(R u42 Z1704 42),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u43 Z487 43),Z3806,(R u43 Z487 43),(R u43 Z487 43)⟩,(R Z1187 u32 32),Z1892,(R u50 Z2771 50)⟩,⟨⟨(R u6 Z650 6),Z3936,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1372 u123 123),(R u121 Z2107 121),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u50 Z858 50),Z4032,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1514,Z2382,Z3339⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3652,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1055 u69 69),(R u43 Z1763 43),Z2681⟩,⟨⟨(R Z550 u44 44),Z3861,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1231 57),(R u70 Z1940 70),Z2813⟩,⟨⟨(R u7 Z694 7),Z3964,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,Z2267,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z905,Z4055,Z905,Z905⟩,(R Z1555 u32 32),Z2411,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3424,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,Z4061,Z919,Z919⟩,(R u96 Z1564 96),(R Z2430 u107 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3661,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1067 6),Z1784,Z2692⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,(R u121 Z1249 121),(R u70 Z1949 70),Z2820⟩,⟨⟨(R u7 Z704 7),Z3971,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,(R (R Z2272 u106 106) u107 107),Z3203⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3491,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z950,Z4086,Z950,Z950⟩,(R u128 (R u96 Z1623 96) 128),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u65 Z402 65),Z3721,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1110,Z1836,(R Z2725 u61 61)⟩,⟨⟨Z596,Z3901,Z596,Z596⟩,(R Z1291 u58 58),(R u71 Z1991 71),Z2847⟩,⟨⟨(R Z760 u32 32),Z3999,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1457,(R Z2328 u125 125),(R u128 Z3295 128)⟩⟩,⟨⟨⟨Z163,Z3563,Z163,Z163⟩,⟨Z987,(R Z4137 u60 60),Z987,Z987⟩,(R u65 Z1676 65),(R u50 Z2548 50)⟩,⟨⟨Z448,Z3780,Z448,Z448⟩,(R u71 Z1150 71),(R Z1874 u5 5),(R u50 Z2758 50)⟩,⟨⟨(R Z630 u69 69),Z3923,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1330,Z2025,(R u128 Z2896 128)⟩,⟨⟨(R u65 Z824 65),Z4017,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1491,Z2357,Z3317⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3602,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1032,Z4160,Z1032,Z1032⟩,(R Z1742 u114 114),Z2630⟩,⟨⟨Z503,Z3827,Z503,Z503⟩,Z1196,(R u6 Z1909 6),(R Z2800 u114 114)⟩,⟨⟨(R u70 Z664 70),Z3941,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1378,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R u128 Z3089 128)⟩,⟨⟨Z873,Z4040,Z873,Z873⟩,(R u96 Z1520 96),(R u43 Z2387 43),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z4068,Z926,Z926⟩,(R u96 Z1569 96),Z2437⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3670,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1074 6),Z1800,(R Z2696 u114 114)⟩,⟨⟨Z568,Z3879,Z568,Z568⟩,(R u121 Z1257 121),Z1958,Z2829⟩,⟨⟨(R u71 Z720 71),Z3975,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1420 96),(R (R Z2301 u41 41) u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z88,Z3508,Z88,Z88⟩,⟨Z956,Z4104,Z956,Z956⟩,(R u128 (R u96 Z1629 96) 128),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z411 65),Z3737,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1120 7),Z1841,Z2742⟩,⟨⟨(R Z604 u5 5),Z3905,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1295 u58 58),(R u71 Z1999 71),Z2854⟩,⟨⟨(R u96 Z777 96),Z4005,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1468,Z2333,(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨⟨Z190,Z3569,Z190,Z190⟩,⟨Z998,Z4142,Z998,Z998⟩,(R u65 Z1684 65),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R Z469 u106 106),Z3786,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u71 Z1156 71),Z1880,Z2762⟩,⟨⟨(R u6 Z635 6),Z3929,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1345 u59 59),Z2038,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z837 65),Z4024,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1505 u32 32),Z2365,Z3321⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3613,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,Z4164,Z1039,Z1039⟩,Z1746,(R Z2642 u123 123)⟩,⟨⟨(R Z524 u107 107),Z3833,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1212,(R u6 Z1920 6),Z2806⟩,⟨⟨(R u70 Z673 70),Z3948,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1403,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R u128 Z3096 128)⟩,⟨⟨(R Z894 u114 114),(R Z4045 u60 60),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1526,Z2392,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z4073,Z933,Z933⟩,Z1575,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z373 1),Z3707,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1089 70),Z1827,Z2701⟩,⟨⟨Z577,Z3883,Z577,Z577⟩,Z1263,(R u7 Z1968 7),Z2838⟩,⟨⟨(R u71 Z727 71),Z3980,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1430,Z2311,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3515,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z974 u52 52),Z4109,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1640,(R u57 Z2506 57)⟩,⟨⟨(R u42 Z425 42),Z3759,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u7 Z1127 7),Z1847,(R Z2750 u125 125)⟩,⟨⟨Z613,Z3909,Z613,Z613⟩,Z1316,(R u71 Z2004 71),Z2862⟩,⟨⟨(R u1 Z795 1),(R Z4009 u60 60),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),Z2339,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3575,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z4146,Z1003,Z1003⟩,(R u50 Z1696 50),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z480,Z3801,Z480,Z480⟩,Z1170,Z1886,Z2767⟩,⟨⟨(R u6 Z644 6),(R Z3933 u60 60),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1365,Z2059,(R u121 Z2942 121)⟩,⟨⟨(R u50 Z849 50),(R Z4029 u60 60),(R u50 Z849 50),(R u50 Z849 50)⟩,(R u96 Z1511 96),(R Z2377 u106 106),Z3333⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3644,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1048,Z1752,Z2678⟩,⟨⟨Z528,Z3840,Z528,Z528⟩,(R u57 Z1225 57),(R u6 Z1925 6),Z2810⟩,⟨⟨Z682,Z3956,Z682,Z682⟩,(R u96 Z1407 96),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z898,Z4049,Z898,Z898⟩,Z1550,(R u43 Z2399 43),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3471,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z942,Z4078,Z942,Z942⟩,Z1586,(R u128 Z2467 128)⟩,⟨⟨(R u1 Z385 1),Z3713,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1100 70),Z1831,Z2713⟩,⟨⟨Z584,Z3897,Z584,Z584⟩,Z1277,(R u7 Z1976 7),Z2843⟩,⟨⟨Z735,Z3986,Z735,Z735⟩,(R Z1451 u61 61),(R Z2323 u125 125),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z4132,Z979,Z979⟩,(R u1 Z1659 1),(R u121 Z2531 121)⟩,⟨⟨(R u42 Z434 42),Z3763,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1142 71),Z1851,(R u50 Z2754 50)⟩,⟨⟨Z622,Z3915,Z622,Z622⟩,Z1320,Z2017,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4013,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,Z2343,(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3591,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1019,Z4156,Z1019,Z1019⟩,(R u50 Z1705 50),(R Z2620 u59 59)⟩,⟨⟨(R u43 Z490 43),Z3823,(R u43 Z490 43),(R u43 Z490 43)⟩,(R Z1189 u32 32),Z1895,Z2782⟩,⟨⟨(R u6 Z651 6),Z3937,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1373 u123 123),(R u121 Z2109 121),(R u121 Z2973 121)⟩,⟨⟨(R u50 Z860 50),Z4033,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1516,(R u43 Z2383 43),Z3341⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3653,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1056 u69 69),Z1769,Z2682⟩,⟨⟨(R Z552 u44 44),Z3866,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1232 57),(R u70 Z1941 70),Z2814⟩,⟨⟨(R u7 Z695 7),Z3967,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1412 96),Z2268,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z907,Z4057,Z907,Z907⟩,(R Z1558 u32 32),Z2412,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3425,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z4062,Z921,Z921⟩,(R u96 Z1565 96),(R Z2431 u107 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3663,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1069 6),(R Z1794 u107 107),Z2693⟩,⟨⟨Z562,Z3876,Z562,Z562⟩,(R u121 Z1251 121),(R u70 Z1950 70),Z2821⟩,⟨⟨(R u7 Z706 7),Z3972,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,Z2276,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3498,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,(R Z4087 u60 60),Z951,Z951⟩,(R u128 (R u96 Z1626 96) 128),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u65 Z403 65),Z3722,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1113 7),Z1837,Z2729⟩,⟨⟨Z599,Z3902,Z599,Z599⟩,(R Z1292 u58 58),(R u71 Z1993 71),Z2849⟩,⟨⟨(R Z763 u32 32),Z4000,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1460,Z2329,(R u128 Z3296 128)⟩⟩,⟨⟨⟨Z187,Z3564,Z187,Z187⟩,⟨Z989,Z4138,Z989,Z989⟩,(R u65 Z1679 65),(R u50 Z2551 50)⟩,⟨⟨Z450,Z3782,Z450,Z450⟩,(R u71 Z1152 71),(R Z1875 u5 5),(R u50 Z2759 50)⟩,⟨⟨(R Z631 u69 69),Z3924,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1333,Z2028,(R u128 Z2903 128)⟩,⟨⟨(R u65 Z828 65),Z4018,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1499,Z2358,Z3318⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3603,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1034,Z4161,Z1034,Z1034⟩,(R (R Z1743 u106 106) u114 114),Z2636⟩,⟨⟨Z506,Z3828,Z506,Z506⟩,(R u96 Z1200 96),(R u6 Z1912 6),(R Z2801 u114 114)⟩,⟨⟨(R u70 Z667 70),Z3944,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1383,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R u128 Z3090 128)⟩,⟨⟨Z876,Z4042,Z876,Z876⟩,(R u96 Z1522 96),(R u43 Z2388 43),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3441,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,Z4069,Z928,Z928⟩,(R u96 Z1570 96),Z2444⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3689,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1076 6),(R (R Z1820 u44 44) u52 52),(R Z2697 u114 114)⟩,⟨⟨Z569,Z3880,Z569,Z569⟩,(R u121 Z1258 121),(R u7 Z1962 7),Z2833⟩,⟨⟨(R u71 Z721 71),Z3976,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,Z2304,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3509,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z962,Z4105,Z962,Z962⟩,(R u128 (R u96 Z1632 96) 128),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z412 65),Z3739,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1122 7),Z1842,Z2745⟩,⟨⟨Z609,Z3906,Z609,Z609⟩,Z1303,(R u71 Z2000 71),Z2856⟩,⟨⟨(R u96 Z784 96),Z4006,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1475,(R u42 Z2334 42),(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3570,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z4143,Z999,Z999⟩,Z1687,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R Z472 u106 106),Z3787,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1158,Z1881,(R u50 Z2764 50)⟩,⟨⟨(R u6 Z638 6),Z3930,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1346 u59 59),Z2043,(R u121 Z2932 121)⟩,⟨⟨Z840,Z4026,Z840,Z840⟩,(R u96 Z1508 96),Z2369,Z3327⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3620,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,(R Z4165 u60 60),Z1041,Z1041⟩,(R u43 Z1748 43),(R Z2644 u123 123)⟩,⟨⟨(R Z525 u107 107),Z3835,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1216,(R u6 Z1921 6),Z2807⟩,⟨⟨(R u70 Z676 70),Z3950,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1404,(R (R u43 (R Z2192 u41 41) 43) u44 44),(R u128 Z3097 128)⟩,⟨⟨(R Z895 u114 114),Z4046,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1534,(R u43 Z2394 43),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3456,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R Z4074 u60 60),Z935,Z935⟩,Z1576,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3708,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1091 70),Z1828,Z2704⟩,⟨⟨Z578,Z3884,Z578,Z578⟩,Z1269,(R u7 Z1971 7),Z2839⟩,⟨⟨(R u71 Z729 71),Z3983,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1433,Z2315,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3517,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u52 52),(R Z4110 u60 60),(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1647 1),(R u121 Z2525 121)⟩,⟨⟨(R u42 Z428 42),Z3760,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u7 Z1129 7),Z1848,(R Z2751 u125 125)⟩,⟨⟨Z616,Z3910,Z616,Z616⟩,Z1317,Z2005,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z798 1),(R Z4010 u60 60),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1479 u125 125),(R u42 Z2340 42),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3578,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z4153,Z1004,Z1004⟩,(R u42 Z1698 42),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u43 Z481 43),Z3803,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1176,Z1889,Z2768⟩,⟨⟨(R u6 Z647 6),(R Z3934 u60 60),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1370 u123 123),Z2061,(R u121 Z2943 121)⟩,⟨⟨(R u50 Z854 50),Z4030,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1512,(R Z2378 u106 106),Z3335⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3645,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1051 u69 69),(R u43 Z1754 43),Z2679⟩,⟨⟨Z533,Z3841,Z533,Z533⟩,(R u57 Z1226 57),(R u70 Z1935 70),Z2811⟩,⟨⟨Z686,Z3962,Z686,Z686⟩,(R u96 Z1408 96),(R (R u43 (R Z2196 u41 41) 43) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z902,Z4051,Z902,Z902⟩,Z1552,(R u43 Z2401 43),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3472,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z945,Z4082,Z945,Z945⟩,(R u128 (R u96 Z1617 96) 128),(R u128 Z2473 128)⟩,⟨⟨(R Z391 u41 41),Z3716,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u70 Z1102 70),Z1832,(R Z2721 u61 61)⟩,⟨⟨Z586,Z3898,Z586,Z586⟩,Z1280,(R u7 Z1977 7),Z2844⟩,⟨⟨Z739,Z3987,Z739,Z739⟩,(R Z1453 u61 61),(R Z2325 u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z141,Z3545,Z141,Z141⟩,⟨Z981,Z4134,Z981,Z981⟩,(R Z1661 u41 41),(R u121 Z2532 121)⟩,⟨⟨(R u42 Z437 42),Z3775,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u71 Z1144 71),Z1852,Z2755⟩,⟨⟨Z625,Z3916,Z625,Z625⟩,Z1321,Z2019,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z809 1),Z4014,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1487,Z2345,(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3593,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4157,Z1022,Z1022⟩,(R u50 (R u42 Z1707 42) 50),Z2624⟩,⟨⟨(R u43 Z493 43),Z3824,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1190,(R Z1900 u69 69),Z2783⟩,⟨⟨(R u6 Z653 6),Z3938,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1374 u123 123),(R (R Z2112 u106 106) u107 107),(R u121 Z2976 121)⟩,⟨⟨(R u50 Z863 50),Z4034,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1517,Z2384,Z3351⟩⟩,⟨⟨⟨Z315,Z3654,Z315,Z315⟩,Z1057,Z1773,Z2683⟩,⟨⟨(R Z553 u44 44),Z3868,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1234 57),(R u70 Z1944 70),Z2815⟩,⟨⟨(R u7 Z697 7),Z3968,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1413 96),Z2269,(R u128 Z3195 128)⟩,⟨⟨Z911,Z4058,Z911,Z911⟩,(R u96 Z1561 96),Z2422,Z3410⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
