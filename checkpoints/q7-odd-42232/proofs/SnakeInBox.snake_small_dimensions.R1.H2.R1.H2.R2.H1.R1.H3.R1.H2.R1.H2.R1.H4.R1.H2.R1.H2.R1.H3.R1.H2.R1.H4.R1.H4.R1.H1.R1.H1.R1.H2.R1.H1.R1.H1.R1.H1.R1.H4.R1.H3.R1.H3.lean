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
private def s2474881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (lf 58827831861283) (lf 128106595131529) (lf 1135039063399416012)) (node (node (lf 1319057) (lf 13422362631) (lf 1319057) (lf 1319057)) (lf 16174686383) (lf 53331750412361) (lf 141303419314353)) (node (node (lf 120409073901723) (lf 128654940913716) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 8389353549) (lf 3260675)) (node (lf 3557072931) (lf 17248542897) (lf 1612349146651181094) (lf 3522869))) (node (node (node (lf 303109) (lf 3391869) (lf 303109) (lf 303109)) (lf 4094009387) (lf 129206509478091) (lf 61030076833839)) (node (node (lf 86321931657363) (lf 17046757502) (lf 86321931657363) (lf 86321931657363)) (lf 33538930286629) (lf 132506252353737) (lf 17249018041)) (node (node (lf 12684894365) (lf 123157785346106) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 15101321435) (lf 3260685)) (node (lf 30239724216359) (lf 97322144410151951708749891) (lf 136904835915945) (lf 3547567))) (node (node (node (lf 79790579942186610048679940) (lf 10201636888) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8707709976289488486564) (lf 663629) (lf 131407411994799)) (node (node (lf 100615985488019) (lf 2031761) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579116744491030) (lf 14564253847) (lf 1720444884026638398)) (node (node (lf 12819112095) (lf 126458467762266) (lf 12819112095) (lf 12819112095)) (lf 16980091037) (lf 9371954918371161129118) (lf 3522841)) (node (lf 127005875298467) (lf 112163609419908) (lf 13355938164705535475754) (lf 3211601))) (node (node (node (lf 385055) (lf 2031749) (lf 385055) (lf 385055)) (lf 11745452199) (lf 6375989323) (lf 13577312605488510795824)) (node (node (lf 7969822190145161576584) (lf 102265856147496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416639129) (lf 136903761928345) (lf 17249067249)) (node (node (lf 15100813469) (lf 139653412798566) (lf 15100813469) (lf 15100813469)) (lf 12819292335) (lf 876643) (lf 3375401)) (node (lf 128104984289447) (lf 8486430125394151096454) (lf 7315742765) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (lf 129204361732267) (lf 8560226109437932765320) (lf 1135039063399170220)) (node (node (lf 1812127763) (lf 15033171975) (lf 1812127763) (lf 1812127763)) (lf 16174686377) (lf 62128917192777) (lf 9445818464107209818288)) (node (node (lf 981886983952629915) (lf 139650057355316) (lf 981886983952629915) (lf 981886983952629915)) (lf 105016045559963) (lf 794653) (lf 3449251)) (node (lf 3557138469) (lf 12685025441) (lf 131407277777063) (lf 3473719))) (node (node (node (lf 1351813) (lf 3539325) (lf 1351813) (lf 1351813)) (lf 7315267629) (lf 120410416439491) (lf 69826438291503)) (node (node (lf 810733704834072708) (lf 12080021521) (lf 810733704834072708) (lf 810733704834072708)) (lf 11363446580124630417428) (lf 8855446076609906933904) (lf 136904835801273)) (node (node (lf 2214846491) (lf 16644522042) (lf 2214846491) (lf 2214846491)) (lf 12685107381) (lf 15101321423) (lf 3211535)) (node (lf 56628540137507) (lf 111063963566275) (lf 132506789159081) (lf 3342663))) (node (node (node (lf 6198790635083801870468) (lf 12214902838) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228259887) (lf 13758980293) (lf 140203773452463)) (node (node (lf 6715326495144419672198) (lf 92369177608216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101167352037526) (lf 14497136790) (lf 140754603065534)) (node (node (lf 14966579355) (lf 138553095848026) (lf 14966579355) (lf 14966579355)) (lf 34638576148511) (lf 6510223393) (lf 3178785)) (node (lf 8486322024707295297670) (lf 12027628456416746422278) (lf 130307900137643) (lf 3424597))) (node (node (node (lf 1302663) (lf 17046741118) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 14027448523) (lf 141303419363565)) (node (node (lf 32437539397651) (lf 126455112319016) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297241) (lf 6107586587) (lf 17249050865)) (node (node (lf 2617548835) (lf 139653681234026) (lf 2617548835) (lf 2617548835)) (lf 17114325151) (lf 6913024067) (lf 3522857)) (node (lf 128104984289445) (lf 1477220814650114056) (lf 68727060930637) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3473779) (lf 1597575) (lf 1597575)) (lf 102816082649251) (lf 1663051) (lf 62129856929871)) (node (node (lf 10403111059) (lf 15704580202) (lf 10403111059) (lf 10403111059)) (lf 3557187619) (lf 123709085573325) (lf 811059)) (node (node (lf 237595) (lf 126456051843126) (lf 237595) (lf 237595)) (lf 104466222637210) (lf 1024029) (lf 3383707)) (node (lf 99517413499043) (lf 1153025970829459632) (lf 130857454854310) (lf 3359035))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (lf 11611234469) (lf 981897982156300482) (lf 132507192090831)) (node (node (lf 30238650343447) (lf 13422362641) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163456660) (lf 6107586627) (lf 17249050861)) (node (node (lf 2080595991) (lf 123158724870216) (lf 2080595991) (lf 2080595991)) (lf 103916399665325) (lf 140202833862815) (lf 3326223)) (node (lf 96218610196643) (lf 5167980613) (lf 1080992019110232232) (lf 3457353))) (node (node (node (lf 9887797121271134814212) (lf 14630821978) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468971) (lf 15906480325) (lf 9372026984762365821102)) (node (node (lf 10330428900450345598984) (lf 123155503644696) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339772813353) (lf 16711950553) (lf 140203706269886)) (node (node (lf 8191210140627843104918) (lf 131956428636256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672815) (lf 123709622460577) (lf 3457315)) (node (lf 10920724719606218145828) (lf 127007083520195) (lf 1071986469458493610) (lf 3277151))) (node (node (node (lf 1695903) (lf 11274616839) (lf 1695903) (lf 1695903)) (lf 62125695688745) (lf 13893198023) (lf 132507192074449)) (node (node (lf 10404368998033204142098) (lf 138549740404776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280873) (lf 14899962010) (lf 17249018081)) (node (node (lf 87650737709102135901454371) (lf 16913465468) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551833775) (lf 7315431461) (lf 3178801)) (node (lf 8560118009301034123428) (lf 110514274869385) (lf 110016824881924623630434348) (lf 3359083)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 837765199746654370) (lf 12175256455500821782594) (lf 69826572574799)) (node (node (lf 3556941843) (lf 2031751) (lf 3556941843) (lf 3556941843)) (lf 3959840787) (lf 132506252353743) (lf 2039989)) (node (node (lf 499741) (lf 138550679928886) (lf 499741) (lf 499741)) (lf 1548349) (lf 69825498701855) (lf 3293449)) (node (lf 810742502202318980) (lf 1153024871049330848) (lf 136905372803303) (lf 3522875))) (node (node (node (lf 1368199) (lf 1089543) (lf 1368199) (lf 1368199)) (lf 15906250925) (lf 5436448843) (lf 140203907735759)) (node (node (lf 10268893331) (lf 15033573472) (lf 10268893331) (lf 10268893331)) (lf 34638307581975) (lf 5570600981) (lf 69826438225983)) (node (node (lf 6375596055) (lf 16644636744) (lf 6375596055) (lf 6375596055)) (lf 12685058221) (lf 140202699612367) (lf 3375385)) (node (lf 127005338443943) (lf 112713432342723) (lf 61030211084331) (lf 3244363))) (node (node (node (lf 1417373) (lf 15704563818) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 5436465223) (lf 62129856946225)) (node (node (lf 119307817394313) (lf 138548666662936) (lf 119307817394313) (lf 119307817394313)) (lf 1405154423445192728) (lf 16711884953) (lf 141304358969585)) (node (node (lf 123705863954589) (lf 128658296356966) (lf 123705863954589) (lf 123705863954589)) (lf 12819325111) (lf 1153045214564843680) (lf 3162407)) (node (lf 10920724719606218129416) (lf 13893165251) (lf 7584194667) (lf 3375461))) (node (node (node (lf 270353) (lf 12214255623) (lf 270353) (lf 270353)) (lf 11216124826914660876304) (lf 16040714439) (lf 132507057856689)) (node (node (lf 120407060603027) (lf 109963242962996) (lf 120407060603027) (lf 120407060603027)) (lf 136901614182553) (lf 794715) (lf 3187075)) (node (lf 93469629776035) (lf 12819341489) (lf 1603340847549022244) (lf 3391797)) (node (lf 8560118009301034107016) (lf 128107668906183) (lf 139104127639757) (lf 3539307))))) (node (node (node (node (node (lf 548899) (lf 3408241) (lf 548899) (lf 548899)) (lf 10994520702001000833058) (lf 128107668971721) (lf 1135039063399415980)) (node (node (lf 1450129) (lf 13422878792) (lf 1450129) (lf 1450129)) (lf 11879686313) (lf 62127843434569) (lf 9445818464107210014928)) (node (node (lf 120409073868947) (lf 131953475846196) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 8389353501) (lf 3326211)) (node (lf 29140078370853) (lf 17248542881) (lf 1612345298024710182) (lf 3359031))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (lf 7315234859) (lf 120410282221763) (lf 69826438324303)) (node (node (lf 99516071190675) (lf 10200743953) (lf 99516071190675) (lf 99516071190675)) (lf 31339638464533) (lf 8265082710607389065360) (lf 16712016089)) (node (node (lf 12684861589) (lf 126456320278586) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 123710025195727) (lf 3293453)) (node (lf 56628003282983) (lf 13356277955) (lf 128108608430249) (lf 3391811))) (node (node (node (lf 79791760533807327459983364) (lf 11274616837) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 630853) (lf 140203773485263)) (node (node (lf 10671546515) (lf 16912449553) (lf 10671546515) (lf 10671546515)) (lf 105015642742935) (lf 14966907031) (lf 1720444884026638398)) (node (node (lf 14966595743) (lf 128657491050586) (lf 14966595743) (lf 14966595743)) (lf 9298010295745849426076) (lf 1843297) (lf 3162395)) (node (lf 127005875364007) (lf 1630279) (lf 13355938164155175485482) (lf 3342673))) (node (node (node (lf 647199) (lf 16912449541) (lf 647199) (lf 647199)) (lf 12819226795) (lf 6375989319) (lf 1657386792661942320)) (node (node (lf 7969822190145161560200) (lf 109962437656616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622839) (lf 1117015867454455960) (lf 17249067233)) (node (node (lf 15100813465) (lf 131957099724906) (lf 15100813465) (lf 15100813465)) (lf 12819292319) (lf 811075) (lf 3408169)) (node (lf 128105521160359) (lf 1646665) (lf 8389533805) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (lf 102815948431523) (lf 8560262138234951729288) (lf 1957999)) (node (node (lf 5570256915) (lf 15033491552) (lf 5570256915) (lf 5570256915)) (lf 8855234388183685070992) (lf 101553310987325458780586000) (lf 9445818464106941382832)) (node (node (lf 1286173) (lf 102266795671606) (lf 1286173) (lf 1286173)) (lf 103916399583387) (lf 8389402701) (lf 3482023)) (node (lf 88253503491431971867082756) (lf 17248526497) (lf 128108608413863) (lf 3522871))) (node (node (node (lf 1613957) (lf 3359103) (lf 1613957) (lf 1613957)) (lf 4094009381) (lf 129206509461699) (lf 110620845065368920025317422)) (node (node (lf 810733705035423876) (lf 12080783412) (lf 810733705035423876) (lf 810733705035423876)) (lf 11363464594523139899412) (lf 745555) (lf 1153058409375531192)) (node (node (lf 2214846487) (lf 138550948364346) (lf 2214846487) (lf 2214846487)) (lf 12685107373) (lf 17114603743) (lf 3244303)) (node (lf 56628540203047) (lf 1613893) (lf 136904835670185) (lf 3375433))) (node (node (node (lf 7379382255801213173892) (lf 12483338298) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449485359) (lf 15906480331) (lf 9372026984762366017742)) (node (node (lf 1253401) (lf 98966247473176) (lf 1253401) (lf 1253401)) (lf 855785096552431766) (lf 122060287819926) (lf 140754602934462)) (node (node (lf 12819095703) (lf 139652607492186) (lf 12819095703) (lf 12819095703)) (lf 69823216705591) (lf 1585320401457250336) (lf 3211553)) (node (lf 1384489) (lf 12027736546106338197510) (lf 131407411765419) (lf 3473749))) (node (node (node (lf 1433735) (lf 1187847) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 14027448519) (lf 132507192107217)) (node (node (lf 50031738724379) (lf 128654135607336) (lf 50031738724379) (lf 50031738724379)) (lf 12416622761) (lf 52232909905947) (lf 17249050849)) (node (node (lf 2885984291) (lf 16644964464) (lf 2885984291) (lf 2885984291)) (lf 105015911309487) (lf 6913024035) (lf 3162411)) (node (lf 128105521160357) (lf 1477224663142154248) (lf 68727060930605) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (lf 129204361715875) (lf 58829979623499) (lf 69826572574823)) (node (node (lf 84672462880915) (lf 16107044871) (lf 84672462880915) (lf 84672462880915)) (lf 3557187603) (lf 132505178595533) (lf 679987)) (node (node (lf 270365) (lf 128655075131446) (lf 270365) (lf 270365)) (lf 855787295844155546) (lf 1826911) (lf 3178761)) (node (lf 99517413531813) (lf 1153025970829459616) (lf 127558852591782) (lf 3391803))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (lf 12684992683) (lf 1053955576194228418) (lf 132507192090799)) (node (node (lf 10256524826167014998022) (lf 14630469649) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1499191) (lf 6107586579) (lf 16980484285)) (node (node (lf 4228112411) (lf 126457259802696) (lf 4228112411) (lf 4228112411)) (lf 103916399665309) (lf 14967070927) (lf 3211543)) (node (lf 100616656707747) (lf 5167980613) (lf 1117020816129196200) (lf 3490121))) (node (node (node (lf 1286277) (lf 15033171973) (lf 1286277) (lf 1286277)) (lf 4228243495) (lf 1062963875027697860) (lf 9372026984762097385646)) (node (node (lf 10330428900450345582600) (lf 128653061865496) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339772813337) (lf 15101272217) (lf 141304359002361)) (node (node (lf 1318945) (lf 16644833376) (lf 1318945) (lf 1318945)) (lf 69823216672799) (lf 1153045214564909264) (lf 3522851)) (node (lf 10920688686960707141640) (lf 13893181639) (lf 129758144315562) (lf 3318163))) (node (node (node (lf 1695919) (lf 11275395112) (lf 1695919) (lf 1695919)) (lf 62125695672361) (lf 14966972619) (lf 132507192074417)) (node (node (lf 102815008792731) (lf 139649252048936) (lf 102815008792731) (lf 102815008792731)) (lf 12416524441) (lf 122060489179290) (lf 17248952545)) (node (node (lf 11208532131) (lf 17047683198) (lf 11208532131) (lf 11208532131)) (lf 140200551833759) (lf 195720318304324) (lf 3211569)) (node (lf 8560081976655523119240) (lf 119311039013063) (lf 139104396091627) (lf 3391851)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 1053937981860438178) (lf 12175328519692063703115) (lf 69826572574767)) (node (node (lf 29139004497941) (lf 16912449543) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 123709085556937) (lf 2072757)) (node (node (lf 10805813403) (lf 139650191573046) (lf 10805813403) (lf 10805813403)) (lf 33539064504365) (lf 69825364451407) (lf 3178765)) (node (lf 1368103) (lf 1597507) (lf 132506789404873) (lf 3178813))) (node (node (node (lf 1630343) (lf 1106053) (lf 1630343) (lf 1630343)) (lf 12684992677) (lf 5167996997) (lf 140203907735727)) (node (node (lf 100615985504407) (lf 16107044881) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947558) (lf 186922480205844) (lf 210015244632158)) (node (node (lf 6375858207) (lf 138551887888456) (lf 6375858207) (lf 6375858207)) (lf 12685058205) (lf 140202699612319) (lf 3408153)) (node (lf 127005875314855) (lf 918844288368394372) (lf 59930565173291) (lf 3293515))) (node (node (node (lf 1679517) (lf 16107044869) (lf 1679517) (lf 1679517)) (lf 11879702695) (lf 6376005711) (lf 1657386792662171728)) (node (node (lf 6789122479188201341064) (lf 139648178307096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416639157) (lf 136904298930377) (lf 141304358969569)) (node (node (lf 10805829785) (lf 131956831289446) (lf 10805829785) (lf 10805829785)) (lf 12819325103) (lf 9445746397715736690848) (lf 3211559)) (node (lf 97318121824421) (lf 127007486173379) (lf 68727060930667) (lf 3391845))) (node (node (node (lf 401425) (lf 12214919222) (lf 401425) (lf 401425)) (lf 11879702701) (lf 16040845519) (lf 141303419347153)) (node (node (lf 120409073885339) (lf 119858847760436) (lf 120409073885339) (lf 120409073885339)) (lf 9150418326558640242840) (lf 8389402715) (lf 3195139)) (node (lf 1351717) (lf 12819341473) (lf 195720318058532) (lf 3424565)) (node (lf 1400875) (lf 119310502125705) (lf 139104127639725) (lf 3178861))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736874783114616866) (lf 128107132035209) (lf 1080994218401956012)) (node (node (lf 1712273) (lf 14630469639) (lf 1712273) (lf 1712273)) (lf 132503030833321) (lf 62127843418185) (lf 9445818464107210014896)) (node (node (lf 837756402579759250) (lf 16644472884) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584825526706189451290) (lf 794701) (lf 3350935)) (node (lf 3020234789) (lf 12685090993) (lf 1612349146650951718) (lf 3408183))) (node (node (node (lf 1122437) (lf 3441021) (lf 1122437) (lf 1122437)) (lf 3288703013) (lf 129206375243971) (lf 69826438324271)) (node (node (lf 99516339658901) (lf 11274616849) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608782372) (lf 8855378520966094717072) (lf 16712016057)) (node (node (lf 846764701413228692) (lf 128655343566906) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723570810909) (lf 140202833862875) (lf 3326221)) (node (lf 56628540153895) (lf 13624713411) (lf 136905372803273) (lf 3162439))) (node (node (node (lf 79791760605864921497911300) (lf 11275378728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719403) (lf 893005) (lf 140203773485231)) (node (node (lf 12282159251) (lf 16912621692) (lf 12282159251) (lf 12282159251)) (lf 104465954168998) (lf 14899937478) (lf 140203773386943)) (node (node (lf 10671579287) (lf 131956025983066) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 6510338129) (lf 3195163)) (node (lf 6715398561535624495238) (lf 56629748359235) (lf 131407546245323) (lf 3375445))) (node (node (node (lf 647215) (lf 16912523388) (lf 647215) (lf 647215)) (lf 16040452267) (lf 7449731143) (lf 1657386792527724592)) (node (node (lf 1269787) (lf 119858042454056) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 1794139) (lf 17249050873)) (node (node (lf 8264866511433774596240) (lf 16644915306) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 17114325175) (lf 811043) (lf 3424553)) (node (lf 128104447402121) (lf 44535120453701) (lf 7584194637) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 129204227498147) (lf 8560262142083443769480) (lf 62129856929895)) (node (node (lf 10134659219) (lf 15435874311) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 101553901350691461298487312) (lf 9445818463007429755056)) (node (node (lf 2214830107) (lf 119858981978166) (lf 2214830107) (lf 2214830107)) (lf 105015911211163) (lf 8389402653) (lf 3514795)) (node (lf 95119098552483) (lf 17248428193) (lf 131407143297191) (lf 3277113))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (lf 7315234853) (lf 129207314800843) (lf 132507192090855)) (node (node (lf 1237015) (lf 12214255633) (lf 1237015) (lf 1237015)) (lf 11363464596172608667668) (lf 680003) (lf 2072701)) (node (node (lf 4228128799) (lf 139650460008506) (lf 4228128799) (lf 4228128799)) (lf 12685107357) (lf 15101321375) (lf 3260687)) (node (lf 88859811084653856798556166) (lf 4899512387) (lf 1117024664621465800) (lf 3408201))) (node (node (node (lf 7379454313395251101828) (lf 13422862408) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3154468903) (lf 14027432133) (lf 9372026984762366017710)) (node (node (lf 10330428900450345598996) (lf 100065759117336) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104465886920854) (lf 14899789974) (lf 1153061708313116862)) (node (node (lf 14966579351) (lf 126458870415456) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 123710025113761) (lf 3277089)) (node (lf 26940786663461) (lf 113812943986883) (lf 130857723322570) (lf 3490133))) (node (node (node (lf 1695879) (lf 10200743943) (lf 1695879) (lf 1695879)) (lf 8781505959783715651750) (lf 14966989007) (lf 132507192107185)) (node (node (lf 50031738740763) (lf 131952670539816) (lf 50031738740763) (lf 50031738740763)) (lf 12416622745) (lf 122610245001371) (lf 141303956250849)) (node (node (lf 2886000675) (lf 138554572243056) (lf 2886000675) (lf 2886000675)) (lf 105015911309471) (lf 7181459523) (lf 3195179)) (node (lf 128105521225897) (lf 1477224663142137864) (lf 8389501005) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 58829979639883) (lf 62129856897103)) (node (node (lf 1220629) (lf 16107233392) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 123709085573321) (lf 203416228479026)) (node (node (lf 4093878293) (lf 131953610063926) (lf 4093878293) (lf 4093878293)) (lf 103366643761306) (lf 69825498701915) (lf 3211529)) (node (lf 810740302977712260) (lf 1153025970829394080) (lf 1071984270166769830) (lf 3440955))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (lf 15906218155) (lf 1053962173398221003) (lf 132507192058063)) (node (node (lf 10256632915856606773254) (lf 14630920282) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 34638441930791) (lf 680005) (lf 140754468831420)) (node (node (lf 6375596059) (lf 128656283091016) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 17114587355) (lf 3227927)) (node (lf 127004935774371) (lf 598085) (lf 1117024664621220008) (lf 3539273))) (node (node (node (lf 1417349) (lf 15033475168) (lf 1417349) (lf 1417349)) (lf 7449468967) (lf 1695823) (lf 9372022478413690945710)) (node (node (lf 88520954929301) (lf 131951596797976) (lf 88520954929301) (lf 88520954929301)) (lf 31339772715033) (lf 16711885001) (lf 141304359002353)) (node (node (lf 10625473221738958618640) (lf 138553498501216) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11732412989545260630046) (lf 1013431976446263456) (lf 3178789)) (node (lf 10920724715757726105608) (lf 127007486189767) (lf 130857655943338) (lf 3490145))) (node (node (node (lf 927837191354318982) (lf 12080021511) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215841098488869093392) (lf 16040714443) (lf 141303419347177)) (node (node (lf 120407194837147) (lf 100067638165556) (lf 120407194837147) (lf 120407194837147)) (lf 16711622825) (lf 14698496154) (lf 9482770506747171700960)) (node (node (lf 11476967587) (lf 139654889193596) (lf 11476967587) (lf 11476967587)) (lf 9371806279240076607646) (lf 195720318304292) (lf 3309873)) (node (lf 8560118005452542083208) (lf 128107132035271) (lf 132507057873101) (lf 3441003)))) (node (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (lf 3288703019) (lf 113813212455107) (lf 69826438324327)) (node (node (lf 3556974613) (lf 16912539772) (lf 3556974613) (lf 3556974613)) (lf 31339638579221) (lf 132505178579145) (lf 16913465524)) (node (node (lf 10537361557) (lf 109963645616186) (lf 10537361557) (lf 10537361557)) (lf 33539064504349) (lf 69825364451359) (lf 3195149)) (node (lf 30239321546787) (lf 4765294659) (lf 132506789404841) (lf 3277119))) (node (node (node (lf 1122313) (lf 1089553) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 630859) (lf 140203773485287)) (node (node (lf 10671562903) (lf 16107315312) (lf 10671562903) (lf 10671562903)) (lf 11437260579666835947542) (lf 14967054535) (lf 210015244632126)) (node (node (lf 10805829787) (lf 139651399532616) (lf 10805829787) (lf 10805829787)) (lf 16980091061) (lf 17114587343) (lf 3424537)) (node (lf 100617059360931) (lf 109964384813188) (lf 61030076801067) (lf 3342667))) (node (node (node (lf 1679533) (lf 16107217008) (lf 1679533) (lf 1679533)) (lf 12819243183) (lf 7449747535) (lf 1657386792662171696)) (node (node (lf 7969822190145161576596) (lf 98967321215016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297269) (lf 123709622395033) (lf 17249067257)) (node (node (lf 15100813471) (lf 16644882534) (lf 15100813471) (lf 15100813471)) (lf 12819325087) (lf 1153045214162190496) (lf 3227943)) (node (lf 101716168335525) (lf 15503777987) (lf 8389501035) (lf 3424613))) (node (node (node (lf 663569) (lf 12482723847) (lf 663569) (lf 663569)) (lf 11879702697) (lf 8781650092566125297862) (lf 132507057660081)) (node (node (lf 102815008776339) (lf 123157382692916) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 745549) (lf 3219847)) (node (lf 29139809902627) (lf 12819308721) (lf 1892455) (lf 3473717)) (node (lf 32438613270563) (lf 128107132035269) (lf 139104396091597) (lf 3285391))))) (node (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 7969930299079227113608) (lf 1135037413930401964)) (node (node (lf 1204243) (lf 14630838362) (lf 1204243) (lf 1204243)) (lf 16174686381) (lf 62128917192781) (lf 8892402629997261095088)) (node (node (lf 981871590655615122) (lf 138550545711156) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834533905444192282) (lf 1024097) (lf 3416479)) (node (lf 3557105701) (lf 12685090977) (lf 131407277777095) (lf 3424567))) (node (node (node (lf 1220741) (lf 3473789) (lf 1220741) (lf 1220741)) (lf 4094042157) (lf 129207314784459) (lf 69826438291535)) (node (node (lf 702645114753925252) (lf 11275477032) (lf 702645114753925252) (lf 702645114753925252)) (lf 11363464596172608782356) (lf 8855446076609906966672) (lf 141303956185305)) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (lf 11658900734477227884572) (lf 123710025195679) (lf 3162383)) (node (lf 56628003266595) (lf 13624729795) (lf 136905372803241) (lf 3211591))) (node (node (node (lf 110512261243017) (lf 12080685108) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 14027432139) (lf 140203773452495)) (node (node (lf 12282224791) (lf 17046683665) (lf 12282224791) (lf 12282224791)) (lf 104465954168982) (lf 14899937430) (lf 140754603065566)) (node (node (lf 12819095707) (lf 16644784218) (lf 12819095707) (lf 12819095707)) (lf 34638576148527) (lf 6510338081) (lf 3277083)) (node (lf 8486285992611741450374) (lf 56630151028807) (lf 131407546245291) (lf 3391829))) (node (node (node (lf 9961593105864873607174) (lf 17046683653) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 7449862223) (lf 132507192107241)) (node (node (lf 32437673631771) (lf 123156577386536) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297257) (lf 6376087579) (lf 141304224686305)) (node (node (lf 1335331) (lf 138554169589866) (lf 1335331) (lf 1335331)) (lf 17114325167) (lf 7181492323) (lf 3457321)) (node (lf 97318121808009) (lf 1477224663142154308) (lf 7584194605) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 8560262142083443753096) (lf 69826572574827)) (node (node (lf 10403094675) (lf 15436144742) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 114912858317001) (lf 811091)) (node (node (lf 4093878299) (lf 123157516910646) (lf 4093878299) (lf 4093878299)) (lf 104466222637226) (lf 1024077) (lf 3547567)) (node (lf 99517145063587) (lf 855787295642878112) (lf 130857454854342) (lf 3309881))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (lf 11879686315) (lf 129207314768067) (lf 140203907735787)) (node (node (lf 30238247673875) (lf 12482723857) (lf 30238247673875) (lf 30238247673875)) (lf 12148056213) (lf 679955) (lf 208915598770236)) (node (node (lf 6375612447) (lf 119860189937736) (lf 6375612447) (lf 6375612447)) (lf 16980091067) (lf 140202833862863) (lf 3293455)) (node (lf 88859811120685952352403462) (lf 565315) (lf 1117024664621465768) (lf 3424585))) (node (node (node (lf 368669) (lf 14630469637) (lf 368669) (lf 368669)) (lf 4228243499) (lf 15906513101) (lf 8855513644349823500462)) (node (node (lf 10330428896601853558792) (lf 119856968712216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1515577) (lf 15101272265) (lf 1153061708313116862)) (node (node (lf 14966841503) (lf 128657893703776) (lf 14966841503) (lf 14966841503)) (lf 69823216705567) (lf 141302345490593) (lf 3359011)) (node (lf 89462576903014139050622984) (lf 13490512067) (lf 130857723322538) (lf 3539285))) (node (node (node (lf 1433759) (lf 10201653272) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 16040730831) (lf 141303419363561)) (node (node (lf 50031738707987) (lf 16644374568) (lf 50031738707987) (lf 50031738707987)) (lf 16711622837) (lf 14899962058) (lf 17249018097)) (node (node (lf 6644129827) (lf 139654083887216) (lf 6644129827) (lf 6644129827)) (lf 140200551866543) (lf 7315677221) (lf 3309867)) (node (lf 6789194545579406164104) (lf 128106595147973) (lf 8389500973) (lf 3539303)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 58829979607107) (lf 62129856897071)) (node (node (lf 29138736029715) (lf 2031623) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 132505178595529) (lf 2072825)) (node (node (lf 237589) (lf 16644489270) (lf 237589) (lf 237589)) (lf 104466155389082) (lf 69825498701903) (lf 3227913)) (node (lf 810742502000967812) (lf 1153025970560958624) (lf 130857387475110) (lf 3473723))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (lf 12685025453) (lf 1679437) (lf 132507192058031)) (node (node (lf 87421443301523) (lf 15033171985) (lf 87421443301523) (lf 87421443301523)) (lf 34638307680295) (lf 679957) (lf 2089087)) (node (node (lf 4228112407) (lf 131954818023496) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 14967070879) (lf 3277079)) (node (lf 100617059377319) (lf 630853) (lf 1925227) (lf 3162443))) (node (node (node (lf 1679493) (lf 15436128358) (lf 1679493) (lf 1679493)) (lf 7449600047) (lf 5436465227) (lf 1974385)) (node (node (lf 119307817394327) (lf 16644243480) (lf 119307817394327) (lf 119307817394327)) (lf 31339638497305) (lf 14564270233) (lf 17249067261)) (node (node (lf 10625756950164884652048) (lf 139653010145376) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11732696719070832476190) (lf 1153045214564909216) (lf 3227941)) (node (lf 10920724719606218145800) (lf 15503794375) (lf 1941613) (lf 3514795))) (node (node (node (lf 139273) (lf 12080701492) (lf 139273) (lf 139273)) (lf 11216124826914795126800) (lf 14966972615) (lf 132507057856721)) (node (node (lf 102814874558611) (lf 102266661453876) (lf 102814874558611) (lf 102814874558611)) (lf 16711622809) (lf 122060489179290) (lf 3162371)) (node (lf 11476983971) (lf 12819341497) (lf 195719646969892) (lf 3375413)) (node (lf 8560118009301034123400) (lf 114912455614601) (lf 132507057873069) (lf 3457387)))) (node (node (node (node (lf 172037) (lf 3375485) (lf 172037) (lf 172037)) (lf 3020251173) (lf 120410416455883) (lf 61030076833871)) (node (node (lf 3557007381) (lf 17046683655) (lf 3557007381) (lf 3557007381)) (lf 33538661834789) (lf 132506252353741) (lf 17249018089)) (node (node (lf 12684861595) (lf 119859250413626) (lf 12684861595) (lf 12684861595)) (lf 68723570860085) (lf 12913153249393756454942) (lf 3244301)) (node (lf 56627600613411) (lf 5033730115) (lf 136904835915977) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 1187973) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 7315497035) (lf 131407411994831)) (node (node (lf 12282175639) (lf 2031633) (lf 12282175639) (lf 12282175639)) (lf 11437233557518980268054) (lf 14967054487) (lf 210015244501054)) (node (node (lf 10805829783) (lf 123159932829786) (lf 10805829783) (lf 10805829783)) (lf 16980091053) (lf 17114587295) (lf 3490073)) (node (lf 127005338427555) (lf 112163408068740) (lf 13355938164705535475786) (lf 3178833))) (node (node (node (lf 918828892453732484) (lf 2031621) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040468655) (lf 5302214727) (lf 13577312605488510795824)) (node (node (lf 7969822186296669536392) (lf 100066832859176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416639145) (lf 136904298930329) (lf 141304358904033)) (node (node (lf 10805813401) (lf 138553901154406) (lf 10805813401) (lf 10805813401)) (lf 17114325179) (lf 843875) (lf 3309863)) (node (lf 128104447402149) (lf 15503843527) (lf 7315742797) (lf 3457381))) (node (node (node (lf 1187977) (lf 12483354682) (lf 1187977) (lf 1187977)) (lf 132503030849705) (lf 1712209) (lf 141303419314385)) (node (node (lf 120407194820755) (lf 126455917625396) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399019) (lf 1024091) (lf 3227907)) (node (lf 2751766563) (lf 17248542905) (lf 1612349146651181126) (lf 3506485)) (node (lf 58827831894059) (lf 128107668906181) (lf 139104396091565) (lf 3309935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17324bbc0bf0991 0x1c244124979874a 0x25f6394806692f7 0x19c37d881d0e51) (w 0x6a40d5897f800a 0x260e21483a89303 0x1af24c2c3d70989 0x14e427749878696)) (q (w 0x17a4c5c42d1313 0x1e0a4c6c5fb0bf2 0x206c38d498f905a 0x144c8c0510dee) (w 0x265604c809f1327 0x124cbc42f0ba5 0x1be404c86f78dee 0x266e30685809333))) (q (q (w 0x14438ec6fd0e39 0x5e24cfc729133b 0x135c26449a184ce 0x8fc225805e9347) (w 0x26424d2c5cf0baa 0x1f124c8c0050312 0x69415d49a78e22 0x26ae38587de9353)) (q (w 0x40c27849ad8ae6 0x26c640487ea935f 0xaec2c089b38f12 0x18e436a86c6936b) (w 0x26e622584f4936f 0x1b1a4ddc60d1299 0x9ac03a49bd8db2 0x1fc641687f0937f)))) (q (q (q (w 0x17742df49c1903e 0x16842c949c38ac2 0x17642e049c5836a 0x85c2ea49c78ac2) (w 0x26fe23c89be9393 0x1bf437d85630009 0x272e25586948dfb 0x15da4e6c55f0ae9)) (q (w 0x20b43f249cf876a 0xaa42c1877713a3 0x274e14682d1034a 0x2756147831f0549) (w 0x20c24ebc3d70b25 0x1c343d949d99032 0x1e424edc3e90f67 0x277618087918e22))) (q (q (w 0x15da3aec8170eb9 0xf1c2bf49df8abe 0x278e416882a93c3 0x1eaa4f2c9ab0ef9) (w 0xfb435e89e793c6 0x1f1a4f4c4890c26 0x1f5c3bf47c79046 0x1f2a4f6c7cd13d7)) (q (w 0x1f7e25d87df1012 0x12ec386c70d0f99 0x27c619f805e93df 0x27ce17a828903ed) (w 0x13da3c0c70f0f01 0xa241cc49f5885e 0x27e629b84cc93ef 0xb1a4fdc4a10ab5))))) (q (q (q (q (w 0x144c26349fd85b6 0x280638387e693ff 0x1e0c388876103a9 0x280e0dd82c88ec3) (w 0x1de4383876303a9 0x281641188208e0f 0x14cc503c42d09ed 0x1ddc416880a9413)) (q (w 0x1c2c3b34a0b8d2a 0x1c44400865c8e17 0x148c50347679056 0x28361448396940f) (w 0x283e388882b0d7d 0x1dda508c32f0621 0x178c4e64a0f941e 0x1d1640e87449427))) (q (q (w 0x1ca603380f10e52 0x285635f84670d79 0x1af23a1c81b0e85 0x276c41a4a1793b2) (w 0x1cfe3eb873e93b7 0x1f6a2ffc5ff00bd 0x28663d687db9046 0x1de250dc521098d)) (q (w 0x1e6c1934a1d9046 0x117622e86ba864f 0x1d23cdc3c30afd 0x287439d4a1f84ce) (w 0x7406982ad1443 0x163a511c021003e 0x191c3634a2587ae 0x28a61ac82c6944f)))) (q (q (q (w 0x28ae2af86130b01 0x184c516c55f0afd 0x28c64bd877a945f 0x1a322ffc5fd0bfd) (w 0x844ef4a338bfa 0x1f642bb4a358046 0x28de35e882b0e22 0x1d9251cc9e30fb1)) (q (w 0x189c35d47659032 0x1c3e38787689477 0xfb23b4c103062d 0x1c243ca45498a92) (w 0x27a251ec77b0606 0xfb24f4c023003a 0x20b43d54a199432 0xc7c1814a3f8fca))) (q (q (w 0x19c38287309483 0x1cc613e838e8e0b 0x11724fbc2eb13ed 0x178c357445d88b6) (w 0x1cb43fe879c9487 0xd5603383550f3b 0x1f62522c9d10fb1 0x208c3b14a47905a)) (q (w 0x292e31789bc9493 0xb22526c9e3103d 0x66c2c84a4f8336 0x294e0cd859694a3) (w 0x132a52ac6350b1d 0x29662948a5787a6 0x7d23d8c8090f61 0x97c3414a5b8362)))))) (q (q (q (q (q (w 0xa241c84a5d8d1a 0x298630586ba94bf 0x1de2531c3d70991 0x1a3c4e747799492) (w 0x29961ea858e9493 0x1b3a533c3650d95 0xe52367c3670c76 0x1332534c13f0296)) (q (w 0x34a1f9c4c707e6 0x1a2a069c2d7007e 0x13444984a6b8c6e 0x18dc0e24a6d89aa) (w 0x5c1ee858f0b26 0x18d4063807494df 0x29bc2c784cd0c6e 0xf7c52a4a6f87ba))) (q (q (w 0x1b2c1b489be94ab 0x5842ab4a718d8e 0x29d616f82c494e7 0x29de31b81bf0b21) (w 0x7da4f8c34113e1 0xc641cc4a798376 0x29ee15482ab059e 0x29f61d28449077d)) (q (w 0xa9a3dbc81b0f6d 0x1be437b4a7f813a 0x1be61da85728def 0x1be238dc71b00a1) (w 0x26c1534a818bb2 0x170421f84188137 0x267c033443f8b86 0x1bee40e86fa933f)))) (q (q (q (w 0x1584541c5d90ae5 0xaec50b8786950b 0x2a1e2ee86ae942f 0x1ce63c1882d0e71) (w 0x15842ef83b70ae5 0x12b425789929513 0x15ca546c5091517 0x182c2c04a8f8766)) (q (w 0x2a4e16d83989523 0x196a54ac61d0b01 0x25ec3ee4a978912 0x2a660e6865c92f7) (w 0x272c25d89a71015 0x25ec54349a78956 0x2a7630e857e9537 0x1f7a54fc7d90ae9))) (q (q (w 0x15d2550c6f9076a 0x7042c94aa38ac2 0x2a9e0e08596954b 0xb22554c6e90d11) (w 0x183c35d4aab85ce 0x2abe0c382a8955b 0x277a558c3c3080d 0x202c34a4ab3830e)) (q (w 0x202e14687118e22 0x2ad62af81a90b01 0x273a55bc0bf01c1 0x2ae60c382a513ca) (w 0x20c455dc8190fd1 0x1e1e40c8786957b 0x2b0615d8abf9062 0x1a542c08a011019))))) (q (q (q (q (w 0x6942c04a01834a 0x2b1604e82a89587 0x1aea563c5d70ae5 0x1c263f487091062) (w 0x27323c1ca470f05 0x182c36447e9830e 0x159c2bf4a478cba 0x194c2e64ac98c1a)) (q (w 0x2b3641688009597 0xe5a415c65b1056 0x27042e04acf85c6 0x1f563eb87d49383) (w 0xa5435f8abf0579 0x182c34447d78696 0x1ff43a6815495a3 0x15fa569c0670e5a))) (q (q (w 0x19a3f5c8090fd6 0x1764551472b8e56 0x1f344f582a695ab 0x201e40488068f9b) (w 0xb124f5c8330cc6 0x6d42c84ad7868a 0x2b6e37888c095b3 0x2b765178abd0d7d)) (q (w 0x1a5435d89d9101d 0x2b7e2af861313b3 0x1b1a570c3c30989 0xed41f34ae38dae) (w 0xbcc1c74ae58912 0x157c2f186f895cf 0xf7406484cc8df3 0x1b5c3654ae9802a)))) (q (q (q (w 0x2bb62f1865a95d7 0x294a3c5c7a10f15 0x20643d74a538c16 0x2bbe36e86c68f5f) (w 0x20ca578c6dd0d95 0x206439e47eb8fd6 0x1f7640c87dc8e7b 0x2bba3e4c8190f91)) (q (w 0x1b4c3634af38c7a 0x2bde0bd89cc95eb 0xa924d9c9b30575 0x29142b94af9851e) (w 0xe942194a458afe 0x2bf64f282a495f7 0x1c9a4d6c9ad1021 0x15844ac47279036))) (q (q (w 0x226403a4aff8abe 0x61c57e87e89603 0x2c0e29f86ca95fb 0x26b61da89ad1395) (w 0x272e147828d1215 0x18ec582c3670d91 0x18ec1b786c8960f 0x287e01c8a1e86df)) (q (w 0x26ce0d289b30afd 0x1a524dac5671369 0x113c251480d901a 0xd8c05d82c69613) (w 0x20ae41589869617 0xc0a586c1c10599 0x29d2587c2950696 0x6ec1624b118376))))))) (q (q (q (q (q (q (w 0x1e9640d87a49627 0x1806300805d0c05 0xc5c187811f1349 0x1abc50288028c07) (w 0x160258bc65d162b 0x12843454b198abe 0x10ac1d44b1b8de6 0x2c7e2d586aa963b)) (q (w 0x152a3f2cacd0fc9 0x46c0b24acd82a6 0xf3c2644b21827a 0x2c9610b830e9647) (w 0x1aaa593c61d0d75 0x2cae2d58b2989aa 0x185c033879d06ad 0x293435743578c2a))) (q (q (w 0x29360bb830e8f3b 0x2a2596c175032d 0xc3a597c08f023a 0x6e42c94b31842a) (w 0x14438e87729667 0x1259ac2750e3b 0x5841ca46fb8df6 0x2ce658a865a966f)) (q (w 0x1a2a15cc2b90199 0x1a3259dc685089e 0x176c35745518aa2 0x2cfe194869c967b) (w 0x208641188211485 0x1c8e02887d30e45 0x1afa5a0c117054d 0x2d161a98b438a32)))) (q (q (q (w 0x95e12b82550575 0x19a5a3c52b0d95 0x83c18747278e4e 0x17d42fb805e9693) (w 0x25e04b80cc9697 0xe4a5a6c49f0ab1 0x208c3f94b4f8236 0x1dee40c877a8fe7)) (q (w 0x1fda5a8c04701c5 0x18fc2e647f79012 0xf9432d4b53885a 0x1a14237868c96ab) (w 0x11ec236868a96af 0x2d6e0af839896b3 0x101a5aec3df0b2d 0x10b42774b5f891e))) (q (q (w 0x2d8e02380e096c3 0x2bea53ec02b14f9 0x9c5974afb8892 0x2c860408b20965f) (w 0x65a0cac0290329 0xac1e041978052 0xeee01583ba8783 0x71a1dfc02b077d)) (q (w 0xe40e441c78072 0x66601481988393 0x712055c0270155 0xdc06441c58072) (w 0x26fe01d89be8193 0x12a0b2c08102c9 0xd4024404b806a 0x20e041828a8093))))) (q (q (q (q (w 0x29a054c0270151 0x21425240a7804e 0x129604284a68517 0x132251c0850945) (w 0xac1de404d806a 0xf8601d83e0877b 0x2c22253c0850951 0x8c459644a9810a)) (q (w 0x11600e80449613 0x102246c07d0919 0x740214041803a 0x122e03e848a8087) (w 0xf221e5c0330795 0xc40d743c98066 0x6b601881ac835f 0x62a05ac02f0169))) (q (q (w 0x1ec13a418b8042 0x55e03c815684eb 0x9e203cc07902a9 0x1ec13b415580f6) (w 0x2ce01780b284ef 0x1b3a13cc6eb14e5 0xb8458546cf8dc2 0x29c601d8a7094e7)) (q (w 0x2602574c01115d1 0x4453749818062 0x29162af8a4494df 0x26b21abc61306ad) (w 0x1bfc0024b0b8ac2 0x1c0638080048dff 0x142002c7030009 0x1c7c02847038e42)))) (q (q (q (w 0x14639280508e3f 0x19a390c72d00cd 0x1d3c0b840678e5e 0x1cb63a981708e4b) (w 0xe820b8c75102e1 0x204434a43a18f46 0x1d3e40786948e5f 0x1a523a8c8130d29)) (q (w 0x20240b84695902a 0x1d063d0874082e3 0x1cb23a9c7a10f31 0x20b4392472d8f42) (w 0x1e4e41187928e4b 0x20321d0c8230741 0x20643a747999046 0x1d6640d87588e9f))) (q (q (w 0x1db23b5c81b0ed5 0x205c38b476d903a 0x1cd640b87348e2f 0x1bfa3abc8170ead) (w 0x1ff438046ff902e 0x1c0e3fe87028e03 0x1c62390c7fd0e41 0x1f4c3dd47198fa6)) (q (w 0x19e3e980668f43 0x142002c79f0009 0xdc00c40518f3e 0x1b60368018806f) (w 0x6201ac0350031 0xec00c40398072 0x1a603480188077 0x62035c06b0031)))))) (q (q (q (q (q (w 0x21fc00c479f910e 0x1eee43980188f47 0x623e9c88f0031 0x21dc00c47fd90de) (w 0x203644180189013 0x62407c8910031 0x226400c48119142 0x205644580189027)) (q (w 0x6240bc89d0031 0x225400c481990f6 0x3600680748033 0x1d2007c00f00e9) (w 0x20ec03a40118022 0x116016804480eb 0x10a020c02d0081 0x1dc0224043805a))) (q (q (w 0x10603b8040808b 0x12a021c0770085 0x94024404b804a 0x136012804c8093) (w 0xd240dc0291611 0x20fc03a4035804a 0x20761ac8a1080eb 0x1e8a3cfc8510f3d)) (q (w 0x21143dd47a39096 0x1f4e42b87d28f77 0x20223fec8410ff9 0x21344064809908e) (w 0x203e42c880e901b 0x204a408c8691021 0x215440a481390c2 0x205e4328816902b)))) (q (q (q (w 0x6240cc8491031 0x6144e6401990ba 0x173411a85d49047 0x20ee0c389d4905b) (w 0x20fe2e6882d0c11 0x214601d80390b2d 0x1aba437c05b0209 0x178c41d88739462)) (q (w 0x8bc2e74877863e 0x8e6041823910f7 0x241243fc0c5058d 0x220e477892910ee) (w 0x1320b8c1710f11 0x26ec4a7404d80fe 0x221e1a586be80ff 0x222e2f185dd12c5))) (q (q (w 0x15ca447c5610ae5 0x25a2448caff0bba 0x5240824895911e 0x227630685be9133) (w 0x221c48a8aad1225 0x22542ee89689143 0x244e27d8942912b 0x13224ddc5671529)) (q (w 0x163a508c03b006e 0x20b410c4a318b36 0x2a5603984730baa 0x173a584cb4b0b99) (w 0x25ca596c2171696 0x2d9648b8929110e 0x5e25b3c1bf0b2d 0x5925b4c26504d2))))) (q (q (q (q (w 0x85c3014b6b8286 0x11b423b840c96db 0x254c27d894696df 0x2dce14a82ba96e3) (w 0x28025bac09d155d 0x141438d4b778abe 0x27c04c831b0dee 0xaa457c85630aca)) (q (w 0x2de61478a1d0f32 0x2dee4438799105d 0x1e625bec7350e55 0x3c3cf4b7f851e) (w 0x22d645a8011001a 0x264a5c0c48907d5 0xd344cf4b8381de 0x11ac2514b85869e))) (q (q (w 0x2e2641786ba970f 0x27662b3861d13b1 0x2dca5c5c34b0579 0xd2c16881a5157e) (w 0x1edc38d4abf910e 0x12c4076897e971b 0x6944dd4b8f8966 0xc6c0c182a49723)) (q (w 0x2e5605f82c69727 0x2e5e0d1819f12fd 0x1a225ccc0bf098d 0xe741e54b9b850e) (w 0x2e7e25986fe973b 0x3725d0c09d1191 0x12e41544ba3817e 0x12bc37b4ba58aee)))) (q (q (q (w 0x13e44a34ba7895a 0xb1a5d5c6971753 0x235c5d6c0bf05c2 0x2ec634b8946975f) (w 0x25225d9c613130d 0x2eae5d58bb589f2 0x2ede34784b90aed 0xa3c5c94bb98552)) (q (w 0x1424282899c9727 0x2de60c38b789777 0x25525dec69712e5 0x163a5dfcbab0d2e) (w 0x2efc4a94bc18c5a 0x1a5c4824bab9756 0x11cc57d4bbf920e 0x1ca612887289787))) (q (q (w 0x196a5e2c1870af5 0x165a243c5e5090e 0xfc1f64bc787ba 0x4400680389793) (w 0x50e0a183949797 0x2d06147831d1681 0x1d3a5e6c20d0b9d 0x103a2b6c4ad0ada)) (q (w 0x4c415e4bcf89aa 0x2f4e1da857a97a3 0xc025eac56d0409 0x1ca63c983030e52) (w 0xaf412b8b7d0165 0x95c394878484af 0xa9c04c8897117e 0xc0a394c28f1682)))))))) (q (q (q (q (q (q (q (w 0x1e4415e82570112 0x22fc3948777131e 0x25f212bc28f112e 0x39418147299776) (w 0x2df635a84f10632 0x1cac0788251060d 0x1c0638086ff0e8e 0x1f743bd8bb916f1)) (q (w 0x217c1478831105e 0x25aa5ebc8bf112e 0x189430d89650be6 0x2eec18c897d0d6a) (w 0x225c42f8b9315f2 0x9444cf4bd9917e 0x1e4418183070636 0x13c40728bd90eee))) (q (q (w 0x217c14785090a0a 0x7425ecc8bf112e 0x245a5edc24b04aa 0x14645ec4bdd9732) (w 0x1afc35e85130a2e 0x2eba5ecc18717ae 0x2ebe14782a9013a 0x1fa45efc1af03a1)) (q (w 0xc1410e81fd0446 0x1ca418d84f101ca 0x1ddc4d5870b0f22 0x19c3af8baf0efa) (w 0x217c14785130a2e 0x87648b88bf112e 0x25925d7cbaf122d 0x9cc0e84be18ac2)))) (q (q (q (w 0x15942af81af0c56 0xc12315c7110ac2 0x12bc07886ff03fa 0x13c18d862b095a) (w 0x1cac42f828f0e52 0x1d1403387ff0ebe 0x1e4445f889712fa 0x2ebc3be87770e16)) (q (w 0x2f5c10e86bb09ca 0x27c435a475f830e 0x25942f985cd084e 0x1d7c30c862312d6) (w 0x2f5c10e86bb0c16 0xd344608861030e 0x2f641a2834f0696 0x2e5210ec69711de))) (q (q (w 0x235c48b875f868a 0x1ebc2a283e6975f 0xf7c5e54bd7876a 0x10b42ea4bd98382) (w 0x1874007817712ca 0x2f645f1c95d038e 0x2f5c41886bd0592 0xf0c4df84d71272)) (q (w 0xd8c05f84cd098e 0x21842898b9506c2 0x135c5314bd79182 0x25741e18a2c94c7) (w 0x2f9626b8a630992 0x1ad404a837b01b5 0x15ec34785d70976 0x13449c83b5139e))))) (q (q (q (q (w 0x1f7405f8bad17ca 0x2f2a5f2cabb0f92 0x2f640e084cd0a66 0x182c1648be317cf) (w 0x2eb45f2836106c6 0x20c44608861017e 0x235c0c38bd70d7e 0xb4416b8baf122e)) (q (w 0x87610e82cf0d2e 0x23ba5ebc0bf14c5 0x2a7a10ec697043a 0x8745de4a9f8e22) (w 0x2e5448c421d9756 0x71a5dec3450696 0x14cc2c58361001e 0x131c26482c70592))) (q (q (w 0x1c022c5ca73017e 0x1af45a2819d0a2e 0x1e444f182bb0d7e 0x1ddc5d24701931e) (w 0x162c48c87010fb2 0x12bc26c86ab177a 0x226c147868f095a 0xbdc46288631186)) (q (w 0x13944788971063a 0x13642c586aa8e03 0x2b44ff4ba585ee 0x1e1441782bd0d7e) (w 0x2e9448c8b7913ff 0xa3c3808bbd09b2 0x231443188c31136 0x1c06478897105ee)))) (q (q (q (w 0x2ef45d289ff1231 0x287417b88c509b2 0x2be25bcc971051e 0x23c40c38b790e02) (w 0x27fc05f89188e03 0x1afc28984d9098e 0x2de63bb8a1d13c6 0xb4448c88c51749)) (q (w 0x1c06478870112e2 0xe4a5f1c1770431 0xb8c28b845d159a 0xd2c1a689190e52) (w 0x230c44d8345069e 0x289449d4acd90c6 0x25b40e78599007e 0x186c125825512be))) (q (q (w 0x145c30587290c52 0x2b3435f86bd0a32 0x1dfc38589e30faa 0xa3c154877d0eee) (w 0xb5c43188c31136 0x61c18d8319013a 0xed42a480d2839f 0x1df43d8809d007e)) (q (w 0x742125c77f0e7e 0x3340a9839704de 0xb14163819b015a 0xd141a5891905c6) (w 0x22405a425585ae 0x2b426a84c6816b 0x151c06980cd1276 0x1c2c12a86bf0a26)))))) (q (q (q (q (q (w 0x1cfc3bb89e30efa 0x25c40e782a70efe 0x33604e828f05ae 0x73e25684af0df5) (w 0x1c0446c81870199 0x2eac10e88f112ea 0x255434b8952819b 0x15940d740cd819a)) (q (w 0x9562b286fc843b 0x28922a4c3d70999 0x157c4e746fd8b36 0x2b365f382c88e03) (w 0x240a5d5c3b507d1 0x1bda5f2c9010c1e 0x3345df4be78532 0xb3c16b8bae819b))) (q (q (w 0x2efe2838952975f 0x73a5f4c77b1075 0x22e45d24beb8302 0x2fbe2d286aa97db) (w 0x55c069893114da 0x17bc4a8899d0e96 0xb8c45b885310ee 0xa3c153877f0e7e)) (q (w 0x1abc2878511063e 0x27415387811052 0xa3c18f8bed11a2 0x157c55c4a6d91ce) (w 0x2fc64d8872e97db 0xb5c5f9cba511a1 0x22e4473890f14da 0xd3c1a58bbf0a0e)))) (q (q (q (w 0x2640784a6d819a 0x2fd61478b41054e 0xaaa5fbc4d91731 0x2fd41814bf9813e) (w 0x209440f877b0f22 0x27743bb4bfb851e 0x2ff65c9822313bb 0x1abc28785110e36)) (q (w 0x1c84393874717f6 0x1c6a5fdc28f063e 0xc0c2878bf50e86 0x1dec3c98b411726) (w 0x28545fac831105e 0x2ffe147831f17f6 0x3c4600c0990555 0x16f4102804f0306))) (q (q (w 0x1e44181830102de 0x209440f877b0e9e 0x2fcc487404f851e 0x2ffc2dec2d105ae) (w 0x22dc429888909ca 0x2fce4a988e71172 0xc045ffcbe90f29 0x300e147831f04a2)) (q (w 0xc7c6018bf50d79 0x16f445b8853051e 0x239c45c84e517e6 0x2ffc1814bf392a6) (w 0x2fd6147831f026a 0x2fd435f8be91061 0x239c4a98bf30b7a 0x33453685071172))))) (q (q (q (q (w 0x29b628389568b7b 0x1d7a2dec0cd0b7a 0x2fc06f475f85c2 0x3c405a809697e7) (w 0x1cdc4ce8223060a 0x1c844be8a230e8e 0xd3c14785170a8e 0x81204bc34d0696)) (q (w 0x12042a540b58b76 0x12063a5897d00f2 0x25722ddc34b175d 0x25ec35747378c3a) (w 0x2ebe1478bfc9447 0x2c025fac00f1025 0x2e5429b853306c2 0x8a43bc81d897fb))) (q (q (w 0x3c20ecc1831726 0x332044c1310112 0x13fc49f41318a0e 0x16f406681310ef3) (w 0x16f62898bf68263 0x20223bcc5070ef1 0x22ac0068011001e 0x2fde22384a29157)) (q (w 0x1aba5ffc50711f9 0x30161908c038bde 0x332603c2951715 0x25f2066c13117fe) (w 0x235a098c34f069a 0x7ec2e7475f8ebe 0xa3c18e809a9813 0x36c1c18b948137)))) (q (q (q (w 0x135c02680bf05c2 0x2fc27884c7165e 0x25aa605c51311ae 0x2eec374897d0c36) (w 0xb444c382570636 0x217c44b89170696 0x22fc28b851912e2 0x198212bc4e51816)) (q (w 0x201c3c8873f012e 0x1df43bb877f04e6 0x1ba418d8b9312d6 0x145c35c81311776) (w 0x141428482d70a8a 0x2e4a04bc89710be 0x25f45dd831b147a 0x1af4374896b0c36))) (q (q (w 0x225c27880e5012e 0x1394147897110be 0xb5c28b85190a26 0x25e4778257117e) (w 0x1afc443875f122d 0x7f40e7862a84af 0x2f7a0fec89710be 0x7f418280f10002)) (q (w 0x1df43bb870b0f22 0xc6c0c182731726 0x1d145dd875d0ffe 0x184c4be872b00ce) (w 0x22fc374896b0c32 0x14244b8885f112e 0x1aec44384e5051e 0xb5c35f834d069e))))))) (q (q (q (q (q (q (w 0x33404b88ef04ae 0x1f4428f40979752 0x2e6448741838e42 0x25c4a941fd8696) (w 0xb45c08880812f 0x2e741f642578066 0x9d228fc03f07d6 0x18ae32d86630452)) (q (w 0x752330c1bd0589 0x7560168031030e 0xfa23afc14909e9 0x44c2a547d1807e) (w 0x2e2c48b41138912 0x1ffe5318bd7015a 0x28f6418877b16e9 0x20c43c3828f0ffd))) (q (q (w 0xd8456647ff91ae 0x245c1708b95017e 0x49c1a7812b057a 0x2eec2a5874b00f2) (w 0xa3c3ff89390912 0x217c41a87d50f0e 0x2e4c45f88c110c2 0x23bc418877b1682)) (q (w 0x25ac1478a3d11ae 0x16023ffc8ef0dd2 0x257405f855f149e 0x28f446b8acd85c2) (w 0x257455f8613122e 0x20c455d828f0ffe 0x1ffe47786e912d6 0xd2c15d81a10e51)))) (q (q (q (w 0x1dec5c98787051e 0x2f625bac5170a32 0x133453982c906c2 0xb844608861172a) (w 0x302c48b4b81817e 0x22fc44b885f16ea 0x25c441887ff147a 0x33404b828f11de)) (q (w 0x2ff45c047ff9752 0x2e065d488d71182 0x184c4188abb1599 0x2e0446b896b12ba) (w 0xb4416b89170dd2 0x23bc4b887ff059e 0x2efc4a98097019a 0xb8c3728918812f))) (q (q (w 0x1d7e3af84ee8fff 0x13d2566c4710865 0x11ac2524b819132 0x26c5c9899c9717) (w 0x13544c24b9d85ae 0x9cc0ec866497bf 0x76624488051776 0x1ebc5ce83b11791)) (q (w 0x4c40ec83b18ef6 0xfc16b86bb0c32 0x9cc5dd41d98912 0xec424488050cc6) (w 0xb5c1478aae8763 0x44c03c4aaf813a 0xf2203cc4890a96 0xb4415e41138f4e))))) (q (q (q (q (w 0xb1a5fec0ad173b 0x70c40b8bcb0182 0x16441e883d50382 0x2314432859f0b1e) (w 0x7645ca88d88183 0x184c4af80c11276 0xd1448c87ff0c16 0x226c35f88870d76)) (q (w 0x1bbc4b688631186 0x1df44d88a2e83b3 0xf5c154895f0fff 0x135426281870786) (w 0x24ec24483b09817 0xa3c35c81311816 0x25b443188c31136 0xb5c28b85130dde))) (q (q (w 0x167c51243b1813a 0x1eb450e8aae9817 0x302c49d84890a3e 0x184c382895f0f52) (w 0xec435e860b0c36 0x1bbc4b688c31136 0x1ca21d8c5170a32 0x261c5bc861b1726)) (q (w 0x16f448c834b05a2 0x146428b83b111b2 0x230c44d828f03b2 0x766377896d10c6) (w 0xec6418877b155d 0x1d2406080791275 0xd3c1a587271232 0x182c461889b068a)))) (q (q (q (w 0x184c4af861b0c32 0x8140b3881680f3 0x3843b7842f0172 0x7ec26c87230baa) (w 0x4a418183070636 0x152c284815315a6 0x13449d84890a0a 0x259c4af80791816)) (q (w 0x186430d860f0c26 0x230c44d828f0c16 0x246203cc8d910c6 0xa3c5eb8a6317fa) (w 0x2b741e189768183 0x3044af8abf1232 0xbdc3c384e1177a 0x2fc5ce89188183))) (q (q (w 0xd3c09584d901c2 0x9cc0a9899d0902 0x198c2a5850904e2 0x13449d84890a0a) (w 0x236417b80790182 0x230c44d828f0762 0x1e4c418878710c6 0x1f544198807105e)) (q (w 0x28bc4af4079906a 0x135426283c307ae 0x34a060c6ef12da 0x2dd2094c09d0a8e) (w 0x23642de891905a2 0x144c060893b0252 0x20c439e8abb00f2 0x218c461889b03b2)))))) (q (q (q (q (q (w 0x1b945da86ef12da 0x23c203cc097019a 0x25c06680790dca 0x30618f8a4280f3) (w 0xaaa094c2d710ed 0x1972095c01f0042 0x28ea0a9c2730bd6 0x76631383c70fd6)) (q (w 0xc6e4468c0b1101 0x2fe21d8c2d714fd 0x12bc0e780f102fa 0x25f43b78747009e) (w 0x1dec09580670e42 0xc041288303104a 0x13e147881f0f22 0x20ba03cc50700f1))) (q (q (w 0x147e18f84819042 0x143c28885eb1709 0x20a435d86af0c32 0xc7c3bb878113c6) (w 0x61c60082548a8f 0x23422dec74f0a97 0xa3c2a383b1172a 0x239c45b88531112)) (q (w 0x3343728955063e 0x25c1a5890f068a 0x13640fe454780f2 0x151c289812911a2) (w 0x239c1a5890f05c6 0x1e4372895112aa 0x1afa094c0cd012e 0x5bc05a41fd8902)))) (q (q (q (w 0x13c25585bc82df 0x1e44181813512fa 0x304412881f0ef6 0x1afc50a86bd0c36) (w 0xa3c4a881290a3e 0x239c45b88531112 0x25c3728955063e 0x25c3778079019a)) (q (w 0x1e64b9804f819a 0x1e204bc7170e3d 0x13c06689750dca 0x21dc377896e80f3) (w 0x74a094c8f312e6 0x54c139860b14a2 0x1bfc2cf80430e3e 0x27c04c893d0e2a))) (q (q (w 0x15941da83b70a96 0x15d415589610ac6 0x1dec40387e9178a 0x209441387dd0eca) (w 0x25bc0c385e30d5e 0x25cc09482d70dde 0x231c4798079063e 0xa3c0278867113e)) (q (w 0x11241dd404f819a 0x8742ba4079874a 0x9cc2f3818503a2 0x15ac0cf85808253) (w 0x8760d28b72830b 0x1af2240c04f1209 0x1b94240454793d6 0x33602780cd120e))))) (q (q (q (q (w 0x9dc11483210d5d 0x178c54c89cc8903 0x17ac35745bd9456 0x332190c3210e2f) (w 0x33602788fd0a0e 0x151e30d82710a8d 0x2612394c6eb12e1 0x27425d4749899e)) (q (w 0x1ca639480cc8fab 0x2ada3f5c5b50b1d 0x20860b182e109a6 0x20d621684270515) (w 0x814074831d0609 0xedc2b28255170a 0x74432c8bc50aea 0x4a41eb85970336))) (q (q (w 0x1ddc4d5870b0f22 0x2740c382a90efa 0x4c4395876d0eba 0x183c309861912ba) (w 0x217c16b828f0c16 0xd341a788bf112e 0x28f435d40e98696 0x3a616b828f01d2)) (q (w 0xb5c0748a3d0d7d 0x17945e240e9851e 0x266438d4129876e 0xa3c5c98b410552) (w 0xa3c18e8bf88ebb 0x199423f855c9333 0x151a139c2730bce 0x6bc1a280650916)))) (q (q (q (w 0x9bc18c81d30726 0x10c04c8a7b0556 0x1c543ad87c10dee 0x2664139899d0e36) (w 0x4a43ae82cf05a2 0x61c2b1855f0aca 0x225c42f828f0a86 0x10e46b8163117e)) (q (w 0xd044d282590471 0x25941708393072e 0x2ab45b283450c16 0x230443086bf0d76) (w 0x74e290855680cb 0x251c25580430e9d 0x1d943bd880703a6 0x19441888330fba))) (q (q (w 0x3a446b816309ba 0xf8c14780cd05fa 0x10e394896b12e2 0x286a032c5670f31) (w 0x13c40ae81050122 0x28ba074c27903a6 0xf5c4ae855f17e2 0x251c25584c50786)) (q (w 0x25ac4b884cf01d2 0x33417e80430a26 0x1d72021c729051e 0x1572139c5630aca) (w 0x1dfa040c081010a 0xf0c15483e90f66 0x1fac16b803f013a 0x184c410895d11ae))))))))) (q (q (q (q (q (q (q (q (w 0xbf435d8b650c16 0x24e4026828f019a 0x235c4108916810b 0x273a38ac2d705a2) (w 0x1f743bd812904e6 0x217c1da80851062 0x24e40c388bf112e 0x216066804d0e2a)) (q (w 0x1af2139c3b51509 0x1fae1a687658c36 0x27ae03e807b0cc5 0x1ad241ac83509dd) (w 0x109c0b089f1131a 0x20d641a84ef0ab2 0x95451ec9ab0e5d 0xaa44ce80990252))) (q (q (w 0x61c1478b931682 0x2f1432c81d094a3 0x29443be89ab0e16 0x25742c8819b12fa) (w 0x182c23386130c36 0x61c45f889710be 0x134c23f855a8cb3 0x4c446b854702c6)) (q (w 0xaa4528809d12fa 0x22fc44b885f051e 0x2d41824547830e 0x2e143b6831d01d6) (w 0x1af42b285e712fa 0x1c440948bc50fd6 0x1ddc4d5879113c6 0x196428d85470efa)))) (q (q (q (w 0x20d44a3851d0956 0x2304430885f0a26 0xed414788bf112e 0xbfc35e40b59272) (w 0x1f643f889e3138e 0x183c2b089cf1572 0x16d40c380b512ca 0x33404289390e2a)) (q (w 0x25ac4b8804d051e 0x2ab2021c0430e52 0x2d654280859472 0x151e29685291795) (w 0x25b2021c04311dd 0x184c4ac46598d2e 0x12ea38ac6bb155a 0xb5c562472993da))) (q (q (w 0x27b60c38ad4906b 0x5841a182331349 0x269611c83970722 0xb8c4af82c50386) (w 0x2464305861312ce 0x221c35d8aad068a 0x219437882fd0d7e 0xb3c3554865918a)) (q (w 0x15944af875d0b3e 0x230c44d855f0ac6 0x2462528c18710c6 0xb4435588d90b16) (w 0x252415482cf05ae 0x1e642bb84ab0972 0x246225cc187118a 0xb5c16888d91042))))) (q (q (q (q (w 0x1594528875d009a 0x1dec09484b90ac6 0x2194418882f0fba 0x230c44d86f1051e) (w 0x134432c818710c6 0x12e602180cd0d2e 0x155c2ae846d0515 0x1bc40b185568b17)) (q (w 0x24ec01f8baa8ebb 0x26c4517895f07ae 0x274154877d0f62 0xf0c3ae88d905ae) (w 0x25b42688187098a 0x2196289828f0d2e 0x12e2528c4690515 0x12e602180cd10ca))) (q (q (w 0x10c25c869711e1 0x12e61708ba28087 0x290a432c7531051 0x21da521c7811052) (w 0xc7c4b581fd0b76 0x134c46b45bb8086 0x1af253dc2d714c7 0x220a54cc3010b72)) (q (w 0x2fea441c96b05fa 0xc0c3f58a15026a 0xc7c147879113c6 0x25f441b87ea955f) (w 0x140c181899d0ea6 0xa3c19084e70a02 0x139e28e851b063e 0xb5c1688bdd11ad)))) (q (q (q (w 0x34a280c5131106 0x235c04e83b11442 0x133c26981571272 0x17a428887030e9a) (w 0xa3c2a186af0642 0xd3c45f885f063e 0x17a61d88a628a37 0x146c441c8250ef6)) (q (w 0x17a228dc31f051e 0xc7c1478aaf0eee 0x146c45f889710be 0xa3c44184e68bd3) (w 0x22fc44b885f063e 0x29ec2f444e78a36 0x16ec4b5850109ce 0x1c72273c043019a))) (q (q (w 0x8a424085110a1e 0x1c2c41481d10d5e 0xc7c41d877d0f02 0x8dc0414481830e) (w 0x58c1cb839304b6 0x66c24082d711aa 0x245417186f1058a 0x216c1a2834b069a)) (q (w 0x2e944a244819176 0x235448a86f109fe 0x20c45f482d705a2 0x140645e84810d7e) (w 0x61c2f1854b0ae9 0x1f741a6834f12fa 0xc7c412877b0256 0x278c35d8619051e)))))) (q (q (q (q (q (w 0x2e921a6c0c1103e 0x221443c886d0de2 0xb5c1a5834d10d6 0xd3628084ff10ee) (w 0x1f403d85e30cc9 0x3044138807069a 0xc7c28081fd0a02 0x1e544188a9883fb)) (q (w 0x4d4128897c869b 0xc0418186bd142a 0x20ec3bb879113c6 0x143c2888baf133a) (w 0x140618f828f0d5e 0x19c37f876f17a9 0x26409a82510e56 0xc0c35e8a1502fa))) (q (q (w 0x27541538b930602 0x207c3bd879113c6 0xc7c1478501104a 0xb5c3ae88d482fb) (w 0x216c449851302fa 0xb5c0be42519176 0x120412884df11aa 0x7f4449885b1176)) (q (w 0x946378855282fb 0x11741da87c10915 0x54c32d8bc5133a 0x178c4cc89eb0252) (w 0x201c4f1812b030e 0x209c40f87dd0ef6 0xa3c2a180c1104a 0x7f435c817d063e)))) (q (q (q (w 0xc6c2a5897c82a7 0x28541da81350c16 0x15d418187eb0d7a 0x1e444f189cd0af6) (w 0x209440f87dd0ef6 0xa3c0c385e30d5e 0x290c095431b863e 0x178c58a86648257)) (q (w 0x4ac18d807d00f6 0x5f40a9831f051e 0x10c06684e703fa 0x15844d288ea8257) (w 0x162447183b50ae6 0x28ac474859f0386 0x1abc41287dd1576 0x1aac162819b0bc6))) (q (q (w 0x23b442288a70d5a 0x23bc26886f105c6 0xbf41a2834b11be 0x87c1024153863e) (w 0x9543a7417d82d6 0x266404c80f10956 0x1d1c3b7817d0556 0x4d4390806712fa)) (q (w 0x1dec3c883010606 0x183c0608825103e 0x1afc3f586bd142a 0x229418f828f0a3e) (w 0x23b40a988711086 0x10e06680430256 0x1572074c52101d1 0xfb44584153893e))))) (q (q (q (q (w 0x164203bc07d00ee 0x58c07141fd8c5a 0x3c0088036843f 0x12062b3899a8637) (w 0x139e0dd82e703e9 0x118c280c13b12f9 0x147e0a280c88a37 0x19722a5c6e3168d)) (q (w 0x94c1248a2b0fca 0x26722c4c6130bc6 0x162428d8119044e 0x278c41386bd0d5e) (w 0xf942b987d91356 0x178c32d865d090a 0x16ee01986130abe 0x162428dc99d0a35))) (q (q (w 0x1af411583b30232 0x27342b98a350d5e 0x20043ee8a0513c6 0x157c2f188051006) (w 0x9421d9c0330c26 0x1224429885f09a2 0xecc32d85bb08fe 0x94628986130bc6)) (q (w 0x27ac40287dd0df1 0x15ca128c61304a2 0x20cc3ee880716aa 0x178c12886bb1062) (w 0x2cd2128c6130abe 0x8ac22182470232 0x16f435789eb0cba 0x27342b98a351456)))) (q (q (q (w 0x1f7455d8a05100e 0x178c418882f1066 0x122a1d9c6130abe 0x1c9c3df84410a8a) (w 0x4ec2f189eb0cb6 0x94401986bd0b12 0x184c1d986bb08c6 0x146e019851a8883)) (q (w 0x22b445482dd0589 0x1d3c45f82b7053e 0x5a41a286fb095e 0x8ac28d81130336) (w 0x1abc1ce84430232 0x27342b98a351456 0x200c3ee8abb140a 0x9442318441100a))) (q (q (w 0x1aec2af85e30066 0x184c1d986bd0b12 0x1f0c1da848a84a3 0x8ac028845d0a8a) (w 0x1abc4f5865b0232 0x1f6c5028805139a 0x1f9c55d80230886 0x1aec128857f148a)) (q (w 0x178c2af86130766 0x1594148879884a3 0xade1918c02853f 0x1af416ec19b15ad) (w 0x6044c8439d9456 0x3c00688148767 0x28f42b944419172 0x15d434882a48917))))))) (q (q (q (q (q (q (w 0x200a28dc7dd0ef6 0x5b410145898fb6 0x4dc1ab45bb849a 0x263c2c082bf0576) (w 0x1fa40d287d913a2 0xc5a1abc28d0abe 0x1e12119c3110466 0x1f3425d45bd8f32)) (q (w 0xfae51f83ea8bd3 0x36a332c1891545 0x9c012815b0176 0x1c7623984f48177) (w 0x1c861db83af1325 0x1f4c3dd8bed1099 0x1c2cc85a70b4a 0x2bc23aec00b0012))) (q (q (w 0x2e2c20747c186be 0xac01280570816 0x15e12887d28057 0x137c10f47c38b42) (w 0x1f0e3e180428f9b 0xa9a3f2c8250d5d 0x15c00c480190e6 0x9c0128bf280af)) (q (w 0x14f41b380749053 0x2acc3dd48438a7e 0x1c2cc85a70fa6 0x1ca242dc00b0012) (w 0xed44e782a90d1e 0x92c1544729830e 0x159437b424b830e 0x11fc568486b8ac6)))) (q (q (q (w 0xfb42c085d704de 0x1ec44d8857303ae 0x1e143c487db0e16 0x75e2af81a516e6) (w 0x1e265d387550315 0x26da439c28903f1 0xa443948838a5e 0x5fc5454873804a)) (q (w 0x12d42b985770bde 0x20e400d850f0a22 0x2c0a25ac68f107a 0x8542e748a786d2) (w 0x22c62e483129153 0x22ee0db83610595 0x294245ec64900e9 0x58c2ab855909ba))) (q (q (w 0x23a613e826c91c7 0x131a4c8c5350f3d 0xd3c5a1499b89ae 0x269612f8082869f) (w 0x275630685671401 0x1c27b84ab0f3d 0xc3a500c00b0012 0x1e8c4238a218652)) (q (w 0x240038295051a 0xf9432f4a3d8016 0x16ac0f7884d04de 0x1f9c17a857f03ea) (w 0x1e642458845100a 0x9401489d50e9e 0xa541f2c5d90ace 0x1b74365835f1096))))) (q (q (q (q (w 0x28041af810493ab 0x218436e89d50d96 0x11ec305884900a6 0x1f4c31c801908ea) (w 0x191c0e4800b000e 0x1d432188590012 0x28f41af87a293ab 0x2c0048007052a)) (q (w 0x28f6197830e9403 0x1b2c51fc6dd1025 0x290e0058009000e 0x2400384ab1321) (w 0x21824c8ca430016 0x1f4c00c884907ca 0x182c00580070012 0x191442c89911402))) (q (q (w 0x9941b3864904d2 0xf9642489d50c76 0x26461b486dd1605 0xda437185310d95) (w 0xf944c8881293ab 0xf960058009000e 0x1c0058a3f0d8d 0x1b224c8c3e50012)) (q (w 0xe7c20c4a018dba 0xf9451f86c8873f 0x210c00380090016 0x1a6440943e59322) (w 0x210e0058009000e 0x21824c8c50710a9 0xb3c16988410f9a 0x87a51fc027004a)))) (q (q (q (w 0x62013c027004a 0x2c00480070f86 0x1aac3ae829b10d2 0x18dc03a421f863e) (w 0x131c52a85910a5a 0x2b40cd81a510ae 0x1ddc4c782bd0576 0x28fc14a86a51076)) (q (w 0x2400382f50f76 0xbd43dd812b0016 0x2c0048007043e 0xa6c434834b052a) (w 0x204c26886f1147e 0x87e0058009000e 0x264410f8843108d 0x87e42583e51092))) (q (q (w 0x205a013c2f7004d 0x2c10f875d8d2e 0x1c40980070012 0x297a10fc00b0012) (w 0x2c415e47c38dd2 0xc8c38b484386a6 0xaf409c86be8e2f 0x188c393413986a6)) (q (w 0x18b40e28590908f 0x12d43884a3f842a 0xa340c382a90eee 0x12d62af809d05a6) (w 0xbd4521c5a710e5 0x94442e84b5108a 0x1e7c2688a1a896b 0x2b428384ff10aa)))))) (q (q (q (q (q (w 0x1c3bb898f057e 0x1aaa528c00b0012 0x298e3788a5f89a2 0xbd42d0850710aa) (w 0x55c15c8a1494f7 0x1c0c4ce874d12fa 0x68419285070a1e 0x6c52882b71002)) (q (w 0x1cfc4f1883d1072 0x210c3bd88250efe 0x61c1548777131e 0x6e14682d3013a) (w 0x203c3168a3f0b9d 0x175c2f185dd10ba 0x1ca4406859f0036 0x12d442b8a7b0f76))) (q (q (w 0xf9443482d3013a 0x218434c8809051a 0x24003800b043e 0x1bbc5f7401b9092) (w 0x9e26f80268343 0x87e420850710aa 0x215a00dc8610036 0x290c00c825114f6)) (q (w 0x2400382f50573 0x27410f44b58016 0x1eec16881870552 0x6c3f18781096a) (w 0xf944348849051a 0x2c43086991012 0x15a00dc009000e 0x2400385a50b3e)))) (q (q (q (w 0x27412540578016 0x218400d875c843f 0x6e0058009000e 0x60a125c265062d) (w 0x17521f2c6bf142a 0x191c45e44b5842a 0x1d36231857e8c8f 0x16523bfc4c3080d)) (q (w 0x122433148398372 0x212622c848c907b 0xa5e14b84af0f31 0xe3a42ec13b06a9) (w 0x71a45ec2e102c6 0x13440b24a1584d2 0x99c0e34a3f81ae 0x1b4433786ca94a3))) (q (q (w 0x4b409786be94f7 0x13bc23d85cc825b 0x2a665ca801a825f 0x21640dd861d0fa5) (w 0x1e7c05f8a090592 0x1d435f86bd0a2a 0xd641b08869020a 0x24003834506ca)) (q (w 0x6c05d80530016 0xa42d084e690b3 0x1d72273c01b004a 0x644268aa38df2) (w 0x1f4c3ed85a70b56 0x2c003800909ce 0xb5c05f8840955f 0x1d429e8af09083))))) (q (q (q (q (w 0xb140db82c7018e 0x173255bc01b059e 0x21ca55fc42d0c62 0x9443ae4873859e) (w 0x2abc3e988730032 0x2c00480071626 0x1d7600d8861059e 0xb1c3ae88410f75)) (q (w 0x218434c88090036 0x24003800b059e 0x2154503879e8ebb 0x2a1c28384ff101e) (w 0x1d434b8817063e 0xd841b1884b020a 0x202400d805306b2 0x1c00588610d32))) (q (q (w 0x1d23aec75d0012 0x6dc36586c908f6 0xb3c1b282c50dba 0x191c50a40758036) (w 0x2ec03a86c90012 0xb3c1b282c50dba 0x53436540bb8036 0x1ff416b884500ea)) (q (w 0xd9436e82c70176 0x202400d875d10d2 0x2c16788610d32 0x211203ac009000e) (w 0x20243fe82d7156e 0x24003800b0d32 0x2fc05dc01b06ca 0x218400d8365058e)))) (q (q (q (w 0xb3c54c4647859e 0x202442c804e8ebb 0x215400480070016 0x13e00d83591096) (w 0xb3c00d84d91051 0x184c1ce482990c2 0x290c3e98019073b 0x1ff416b884509ce)) (q (w 0x20bc32388691052 0x1a6440480750fce 0x2c004800710c2 0x21a203ac2cf0036) (w 0x2ec3e98019073a 0xb5c42284e71486 0x207c4f18abb0ffa 0x218434c88090036))) (q (q (w 0x2c1678075104a 0x13a05dc009000e 0xb3c34c801b06ca 0x218405d875d004e) (w 0x13e03a881f13c6 0x1b7440b825110d1 0x2c00480070dca 0x2ee36a86ca80eb)) (q (w 0x291a1cec61d0d79 0x21a43ed83651006 0x205c2f182510df2 0x6413780750d2e) (w 0x139c52181f90fa6 0x2c00480070052 0xb12012c01b004a 0x21a41ac86c9142a)))))))) (q (q (q (q (q (q (q (w 0x205c43b82510f46 0x6c2be80750d2e 0x1c3dd86991012 0x28fa014c00b0012) (w 0x14c3558397027e 0x14c378899080a7 0x28a416281c30106 0x215c43b87a306b2)) (q (w 0x6c02a80190052 0x202401287bb009e 0x2c34b88170d32 0x205a012c0070012) (w 0x2400586970a0e 0x134442a4029800e 0x9437786ab0052 0x273a012c84d10c2))) (q (q (w 0x1d60c387290d22 0x21142738aa30fa5 0xed442d801900ea 0x1ff434c8809013a) (w 0x2c0038009004e 0x139c23583e08c8f 0x134442284c50aa6 0xaa43cf81870a42)) (q (w 0x1e0425d86930956 0x191c3f087e30e1a 0x1bc43fe83b5013a 0x1a64404884d004e) (w 0x9e00480070016 0x13c013802910a9 0x1a0437a4025804a 0x204a013c393071e)))) (q (q (q (w 0x2c0048007004a 0xa61b2854a804b 0x13c2273c2190b9d 0x1a5c4094647820a) (w 0x2c0048007102e 0x218426a81a08d03 0x13540154729804a 0x70c04180530de2)) (q (w 0x1e8c1ac8a29058a 0x1a6402b880910ee 0x64128885710c2 0x2400387bb0e52) (w 0x13c00d80550016 0x62015c681004a 0x1c15c404f84a2 0xac409800b0012))) (q (q (w 0x1a040058009000e 0x218436e8b2a8057 0x14e0158869004a 0x1b2202ac6dd1651) (w 0x1542cf81c704d2 0x6c1b282c50dba 0x21a402988130012 0x2400380250056)) (q (w 0xb8c40940258016 0x6c0058009000e 0xa3c57e4007804a 0x2e1f084cc8013) (w 0x1d200dc537098d 0x1562012c3b50fbe 0x21241f4402b8cd6 0x1b22029c03f1792))))) (q (q (q (q (w 0x190445440558daa 0xae62d386aa80af 0x921f4c4db0341 0xb7c1654681813a) (w 0x60414882a88e53 0xb7c1ac8b128523 0x1e7e0bf89928ebb 0x20a60d18bdb0b01)) (q (w 0x1e7e4e688230f3d 0xece1db83af0765 0x862280c45b0a01 0x47c08248238462) (w 0xd5e16883569083 0x17a422c0071319 0x1c4f8405f800e 0x17fe00385fe9093))) (q (q (w 0x180a425c0071695 0x1c4284603800e 0xee003803a909b 0xe2428c0071421) (w 0x1c0364039800e 0xde003803680db 0x2c22034c00700d1 0x1c0354855800e)) (q (w 0x215e0038b6c80d7 0x2f2a42cc0071659 0x1c5ec485b800e 0xc6e003831a90c3) (w 0x13c2003c0070a8d 0x294c15d45478e3a 0x157238ec34b130e 0x1a32434c4a10de6)))) (q (q (q (w 0x2c12439c6e90512 0x263636b88a98c92 0x2a3a4c8c3690d95 0x6e42c849938bda) (w 0x412503c59d13e3 0x46c0834a118236 0x28fe2588b9e942b 0x9ac1ba80710ca1)) (q (w 0x291e2b787989487 0x180a124c2490ec9 0x1d962e2823d1342 0xcce198833300bd) (w 0xb1a4d0c2170ba5 0x16fa528c2c914a2 0xd044224a538bb2 0x2a8e14486849533))) (q (q (w 0x1a462bb86910551 0x202557ca4d0389 0xb5c57e408189a2 0xb4457e4ab7851e) (w 0x196c2c4857295a3 0x13d22c4c489076a 0x17742ba4ad38206 0x2b5e081831495ab)) (q (w 0x165c2c781e30b69 0x2bc604e8aa083c7 0x13ba040c0811181 0x119c32d4b03885e) (w 0xd4435e445b88b6 0x412584c61b08cf 0x2b6c0404b138026 0x2b6e1d383e08103)))))) (q (q (q (q (q (w 0x7e40fb8173032d 0x2ca62f3871a962b 0x20604085071171 0x20604086971189) (w 0xafa45ccabd0d81 0x20446047618ec2 0x20143ee8a808103 0x12242b085d90cb6)) (q (w 0x1d643b882749183 0x2c40684759835a 0x1ddc4c78b7281a3 0x2a0614682be918b) (w 0xd5a596c35f0d91 0x4c05443578bc6 0x2d2e0d982c49687 0x101a5aac2170b9d))) (q (q (w 0x279457c479b8f36 0x2be61688187178a 0x28ea5b2c31f0d5d 0xb4c1534b6d8a2e) (w 0xc7c4004b75813a 0xfc3838ac49003 0xf9e3d983e68e0f 0x216a5bcc34b16e5)) (q (w 0x20450f485b801e 0x246434b8916943f 0x44007884c9717 0x29945c9c081001a) (w 0x3400887d294cb 0x147a5cec081001e 0x5d4411451f8122 0x208e2388ada82eb)))) (q (q (q (w 0x5ba56dc26117c5 0xb7c45d416f8446 0x1f603e85008447 0x2a72280c637140d) (w 0x11ec54a48bb8ace 0x294e2b08a52940f 0x10a54ac031172d 0x841d940438536)) (q (w 0x4ae35b812a8767 0x192e32580730c99 0x2242326c5e10cc9 0x1adc02146658b6e) (w 0x87e16b821e8087 0x1c72095c1cb0255 0x20442d471d852a 0x224606384c690b7))) (q (q (w 0x7da54ec26910b5 0x11c0fc4b97808e 0x2e8e0a589be973f 0x14ac26386c7098a) (w 0x1b6c5a3808109a2 0x103422683be8db7 0x3440b4ba58816 0x205e040800f0022)) (q (w 0x13125d7c1630ab5 0x2ef629e8bb587a6 0xe4a5e5c26b0c9d 0xda440b4bd585ee) (w 0x1b2c363826b0c86 0x14f432186c697af 0x2c163228b0497b3 0x180e04082150c05))))) (q (q (q (q (w 0x2b225edc1b70589 0x29f42774bdd97e2 0x11a422384a497c7 0x114a5f7c4ef17d3) (w 0x15ca1f8c3f107ee 0x3418d43f78abe 0x2b944994bf18102 0x2e8c3634bf392b6)) (q (w 0x4125fcc0810d96 0x1b745fc4bfb8122 0x242c43e835697f3 0x249c4708923115e) (w 0x23dc14a88f486af 0x18e41b488aa90fb 0x154a457c26b0d32 0x1aa470c4a109b6))) (q (q (w 0x3ec081805f0eca 0x1d96040842f084e 0x9ac5b4823b061d 0x202410987650b9e) (w 0x109c21788ab00be 0x40c07d8101085a 0x23a40cc47658102 0x302c47c48e982e6)) (q (w 0x1a643fa87dd04e6 0x13fc27788fa9217 0x2ff634c8697120e 0x242c600c9c30822) (w 0x1a6434b89070c1e 0x300e57789089217 0x287a485c6991216 0x53c2c8858f08ee)))) (q (q (q (w 0x13fc29088fa981b 0x1a5c483850711fa 0x242e4858c0f8d32 0x94448486db17fd) (w 0x1a6434b890711fe 0x141c483490b9216 0x241a608c6990d2e 0x1a64609c69717fe)) (q (w 0x305426d8984982b 0x16dc48586570c96 0x306620889c2982f 0x30063ec87f11801) (w 0x241c60b88f904e6 0x242c30586990d2e 0x242e6078c150db6 0x30563cc882f0d85))) (q (q (w 0x70c2c84c178696 0x11fc1f387e09837 0x96c1da8a6b0ae6 0x166437e859111f2) (w 0x1a5c48385dd0ac2 0xf0c34c890b1206 0x29161da8a4487cf 0x291447c84a10aa5)) (q (w 0xf0c1f388ff0c3a 0x241c2ee84d1098a 0x1bb460789090d2e 0xf9e34c890b1206) (w 0x240c3768c0f11c1 0x131260ec6991216 0x29141e18c1f89a2 0x18dc47f8c1d11f2))))))) (q (q (q (q (q (q (w 0x241c2ee83e70c16 0x1a6448589030d2e 0x1a5c4838bff181e 0x3fc04943e78d32) (w 0x6d40fa4c1d8186 0x131c09f85569843 0x303c52a84d11156 0x240c376859907ce)) (q (w 0x304447e86991216 0x30042b94c238d32 0xed461188ff0c3a 0x241c2ee856111f2) (w 0x303c34c89090d2e 0x27ee37689fa9803 0x22ac09f8c1111fa 0x135426384c507a6))) (q (q (w 0x303c34c890b1206 0x1b2a09fcc0107ce 0x4fc36c89bd115e 0x303c34c890b1206) (w 0xf9e0db8a74827f 0x15340b0884b0d11 0x94448148af8102 0x191431988ff1212)) (q (w 0x944601490b8c82 0x1a5c4838c0f11fe 0x2445084c018d32 0x134450d8555028a) (w 0xb02508c4f10516 0x155a601c34b052a 0x22ac09e8c118de2 0x10b428388fd1216)))) (q (q (q (w 0x23ec09f890109e2 0x2ff434b890709fe 0x2842485c699181e 0x23f447d842d084e) (w 0x241c28384ff17fa 0x1a6409f89010d2e 0x1d942784a11981e 0x2ff450888fb0ecb)) (q (w 0x1a5c4838c0b09fe 0x195c607813f1202 0x2ffa508cc010d32 0x1a5c4838bff89a2) (w 0x242e508890b0d32 0x1344262882317f9 0x1a5c483850711fa 0x261a508c699181e))) (q (q (w 0x11a45fb4c01905e 0x302e07a84f097ef 0x2ff2611c1f10199 0x1a6409f89010b96) (w 0x303c5fe45cb981e 0x13fc27888fa984b 0x1a5c4838c27828a 0x30a660784c70d32)) (q (w 0x1a1435086ed1845 0x96447b8c250b92 0x30a4455821504c2 0x240c525881b0b96) (w 0x1a6409f89011216 0xbe45a845cb981e 0x1a844fd80cc8d43 0x1a642788b2f0236))))) (q (q (q (q (w 0x66417381a093f7 0x147c42881bd02f2 0x27ec2fb84c70122 0xf4c1e785f50862) (w 0x173c42585d5098a 0x240452584d50c66 0x303c4858903027e 0x10c427880810d32)) (q (w 0x18cc2ea85cf0bea 0x13141e983cf0b96 0x242c48185a5181e 0x1a6409f890109aa) (w 0x27ec3b288f693f7 0x173c2ea85f50862 0x172c09f89010c66 0x303c26283d3079e))) (q (q (w 0x1a6448589030b4a 0x309c45545cb89aa 0x131c26283d30b96 0x1a5c4838a1109aa) (w 0x2dca2e5c699181e 0x13443c386ab059e 0x3341a588310dda 0x70c47b88f5110e)) (q (w 0x287c45585010c06 0x66c6078a4b1212 0x4fc480862d0b22 0x242c481859914aa) (w 0x276a4fdc5cb0d32 0x23dc46e8887007e 0x23d44288857036a 0x31c061814b1196)))) (q (q (q (w 0x292c48484c7017a 0xf741e18591181e 0x23e41da85991782 0x24042e5862d0dfa) (w 0x1a644858903027e 0x241c5ff808113f6 0x10c247cc6990d2e 0x111c1178adb0eca)) (q (w 0x17342e78685074e 0x11ac3168591181e 0x166409f89011782 0x1a6448589030b96) (w 0x22ac53b88088ecb 0x10c427880f501f2 0x2f042358c0f074e 0x17d442585cb0b32))) (q (q (w 0x4fc480890b1206 0x1d945fe80810d32 0x5642ad4765981e 0x56628a88fd09a2) (w 0x24240ac8c0b11f5 0x212c47c8c0f1496 0x18b42cc87650d06 0x240c09f89010b96)) (q (w 0x56604086991216 0x96c0ac8a551155 0x18b42c887650d16 0x172c2cc813f1202) (w 0x4fe34c890b1206 0x240c09f86ed1825 0x1a209fc6991216 0x16a434640c38186)))))) (q (q (q (q (w 0x172e31c86c682b3 0x1c6a31cc13f1209 0x2a8a3b2c5bb0ed6 0x16a45cb48ab8de6) (w 0x155c33d855491f3 0x242e0a28bfa8cf7 0x275a324c6490da1 0x10ac10d49d78b46)) (q (w 0x1bbc15c442b802e 0x98c10c42b985ea 0x3400887a293b7 0x8623d1c081001e) (w 0x27ee2e985cd04ca 0x22e630988b91455 0x1b04508cabd1631 0x2e5e13481c48d83))) (q (q (w 0x89c08a8727064d 0xa941548465026e 0xaec15f882903a2 0x1c3c3c08b190b06) (w 0x1f643f189d1131e 0x6942af81870aee 0x11d4277411585a2 0x164c5d18590826f)) (q (w 0xaa113c0810592 0x108c277402b8cd2 0x32215dc08100be 0xafe26284cd09ae) (w 0xc9e04088450b9d 0x119611f823d0561 0x2532199c0810665 0x2c02334c90f034a)))) (q (w 0x20a604085390a76 0x2c06040801117e9 0x65a5d1c2e51729 0x158456a4bf58476) (w 0x3c01d859495ab 0x20442d800d0022 0xb2b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,8302039231554921971856),(4,32644797429122588878479401),(5,8486502186286791016598),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,1080970574069645424),(13,120411020058774),(18,3025594821651047194644),(19,5152356036069322127097291221696672),(20,17114603703),(21,8892407134146174632096),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,1080956278068961333),(34,145140367032329),(36,92369178460297),(37,109961364504713),(38,13423149193),(39,72542707243241762295095399),(40,15089778950057228369924),(41,6815701749346197538292087801585689),(42,1148557009375576254),(43,1062978720179380399),(47,112161730035856),(50,1878059875398467634),(51,14942214005766452543494),(52,106663500832914),(53,106664373272722),(54,113812473921682),(58,13134410574043881480212),(59,180333329285137),(60,13624737989),(62,14462675240287337824262),(63,8634112177563251892320),(64,145),(65,1080961229026328744),(66,1607854893543809118),(68,1270064574820999191),(75,9777116656828877504516),(77,11363460092572981239833),(83,85772108734610),(84,98966516703378),(85,98966516727957),(89,1252017190694215698),(90,572019282264440900),(93,1148557009375445182),(96,1711436585461309493),(97,106663500832919),(100,819742003801809042),(102,1144037462735388731),(104,84626873656075871471214600),(105,84627500836372126210662420),(116,9445872500154771898554),(137,1765453939715137602),(138,20605123191232748948639371889385537542),(148,1603343594918682665),(149,8855247873136459685929),(150,210015244001311),(151,1062978719374237898),(152,118479416146543790858043398),(155,131406539481295),(156,115463853326510728799469599),(159,2039860),(161,9445737372922416595103),(169,9445818456959042035872),(170,1369155862660481064),(171,1297089471455674396),(172,77380144848943669944123561),(178,1008894837821505688),(183,1342132618984276011),(184,93997598262078939068661795),(186,102266259726501),(190,1342130966160039973),(193,237713202851774099552966148102),(194,1612349146650714147),(197,10773132750418941878306),(202,98967322140834),(203,98967590576290),(204,98967590600869),(208,1121528812863561912),(214,10847144907794660253730),(215,10847144912193109418018),(226,819750800968704162),(227,1035923583082487970),(228,1035927981531652258),(231,1769960285570908164),(233,1153045214363582624),(234,1333096279584350215),(235,348489188809682956153051139841527734673416),(236,4685936919366223913033),(241,74962256325246107747139769),(254,1085496718383702182),(270,93695551328668561455898665),(271,3578997142212864974873),(273,100617059377302),(275,8560329686730864517286),(281,104466155413658),(284,8855509141296394911912),(292,1720444884227596335),(293,1076464777096978586),(296,69827377897575),(298,1769969080590188548),(299,1477290636524396551),(313,195720653922377),(314,1369121227842879528),(315,1369155862660497452),(316,1139534415682797725),(325,1080978823360118984),(328,1387139475112747028),(331,229254751510547),(335,229253677752355),(347,208915598319661),(348,136905372663977),(349,999919526887129244),(351,8191259701116008644754),(366,101167351193639),(397,7600842271575050961040),(400,1711436585461309485),(403,1139541563380416668),(409,112162871140533),(422,1039908020416364322709259640882),(423,1720444883153936415),(426,193137688850243785514731831302),(427,594280738954618916048625680437),(439,1153061708514156719),(462,1720444883825385534),(463,12175256455500821782597),(464,126034132625999394608021571),(472,11363464594523139940377),(473,20855925909872747059740678),(477,112163609419970),(478,13423386818),(479,13691822274),(480,13691846853),(484,1468216364308684866),(485,1468229558850871362),(496,1035941177416278210),(498,7748194934382456952470509958856710),(499,104465886994601),(500,1121528813467541688),(501,1616836251590639624),(504,8707786551778684231817),(505,122059818082454),(507,195720318345284),(533,7637866384454172639403),(543,7343049350197241128486661276581930),(544,8265069193209423577184),(557,1657386792527847503),(558,210015244394575),(562,1067454278904684692),(563,1720444884026318895),(576,1612350796187099174),(579,1657386792662081613),(581,486442641329258546),(582,12396716473473078771788),(593,1008921229322191048),(594,1080987069898670284),(595,1080987069898670280),(596,1067476271016558792),(602,1071985917487964335),(604,972878135564640404),(627,71939794188721405495181474),(640,132506654728361),(653,15532644931812305838116),(655,100065961246871),(675,14698537114),(676,127008492822678),(677,17114603710),(680,633898146602654643770208157857),(694,231454378844210),(708,4169459615997574783049),(709,77380107905920324871979168),(714,8781695141206715383966),(733,1342104577746755623),(734,170980635459634),(741,1153061708514443471),(756,24785488329540690105483284),(767,1139543212781961360),(768,138554573168874),(769,1071985916682657967),(789,111232391533909935881830440),(796,1474612),(803,8191340759310620917906),(804,1148544913472209071),(805,1144046262788374758),(806,195720250826797),(812,136905304801392),(816,855785096552505507),(818,1603407919570575428),(820,8486511180284925648935),(829,8892398120349648748704),(832,3025594821651047194649),(840,107605761446326966176481300),(842,237501088940082),(848,75263602169766953224446100),(864,4685968447312394436646),(871,140203907596463),(877,17114800353),(891,14351864145614343290884),(892,1603350194404778057),(893,14499438098204019703812),(894,132507124949193),(895,14647012050793696116740),(896,195719982555172),(897,14794631044877875544068),(898,15089787958356128956422),(899,180756172652720199280837820441),(900,197370860912734),(901,3481897),(902,3514709),(903,3547433),(904,227055728476210),(906,14094366441079263076446),(907,1711436585461260333),(908,3318025),(909,14315015698961427202052),(910,945879890288338208386951086135),(911,14610163604140780027908),(912,170849024859902946555495235588),(913,14942204997467551956996),(914,124825206662251983023669283),(915,14351918195407746891782),(916,855784545857093782),(917,14610172612439680614406),(918,130869835760325128897200163),(919,233103042428978),(920,7010609525906390458528),(922,3252503),(923,1117019159948812395),(924,2547993),(926,3449113),(927,3514649),(928,3547417),(929,3186971),(930,3219739),(932,127008694321353),(934,13208364209366475989071),(935,231453774987314),(936,235302065684530),(937,3547451),(939,3252517),(940,30829416388282042290593826),(942,127006143865001),(943,14698496159),(944,138665908974841367788668502024),(946,188184417019269368620473516036),(947,1724940787072729136),(948,986392784549527699),(949,3186987),(950,3219755),(956,15034171517),(957,3449141),(959,67405584373814655582396552),(960,3547445),(961,2924855),(963,3449143),(964,205513764180521758627308027908),(965,3547447),(968,3383611),(969,3416379),(972,229254751731762),(973,7261637491075828389910521844654178),(974,210564866211900),(975,484580037162635844347011856612615077806084),(976,3318091),(977,927843789497942074),(978,3187015),(983,3449161),(984,3481929),(985,3514697),(987,3187019),(989,873790697559441448),(992,140204444467387),(993,9335137973273452019881),(995,3416405),(996,3449173),(998,9187491959788853690504),(1000,12101392913613734617113),(1001,1035934577795940454),(1002,1531268957846544409),(1003,4685896365526550503446),(1005,3416421),(1006,3449189),(1007,196268329041940),(1010,230905831325756),(1012,1603340847884443689),(1013,1720444884227678255),(1016,3383659),(1017,3416427),(1019,3481963),(1022,873787398353469464),(1023,1391682111429992518),(1024,37782916625420250870333460),(1027,3481969),(1028,873797294629208116),(1029,1860040527677153333),(1030,900826588974825544),(1031,1053948976305422442),(1032,1144020968852832382),(1033,136352462291090),(1034,1008912980031717472),(1035,1135020367473262716),(1036,873798394140835894),(1037,12080996517),(1038,139100771770522),(1040,123707340300424),(1041,126457461932231),(1044,1148554259388391598),(1045,38387564232380472663433271),(1046,130857655943341),(1050,11363433067675876884505),(1052,8781695141206178521257),(1053,11363757331797856657449),(1054,13577312605487772540976),(1055,9298240007917838893258),(1056,851282594758877330),(1057,93696436745360302324047897),(1058,1139541013624488080),(1059,963155738054457713162245505030),(1060,139101912670352),(1061,1085497818096042128),(1062,1071983717927633042),(1064,118760276246674),(1066,8892402629445491589264),(1067,8781708629464333967504),(1068,72846562340409221231902864),(1069,113261375971486),(1070,235232183842255729255432454150),(1072,69822808711140571769716880),(1074,3121467),(1076,1085491219751575712),(1077,1751954682080706564),(1079,923340188796805266),(1081,9335137998565172445353),(1083,4612194957624632320041),(1085,1071986469458288813),(1086,837769598329061427),(1087,104465954168979),(1089,1148557009375469775),(1091,1720444882952609847),(1093,131957099831405),(1095,195720318378052),(1096,122060287697055),(1098,13135225823437870047300),(1100,1004404981955256466),(1102,109411956125732189210689610),(1104,115461271264294843655635003),(1107,17181958303),(1108,140754603008175),(1109,8892402629997261234345),(1111,633898146676455130864331128993),(1112,71637525696216612669448346),(1114,981897980142665818),(1116,4685981958111276548134),(1117,1612358492768493638),(1118,8301890620464873996441),(1120,508967238213836873),(1122,11400367093168751435814),(1136,9445854494552758141129),(1137,77380107905923623406887065),(1140,589316889317888796777419940003),(1148,72845197051658138817970329),(1157,102265051635863),(1161,1053962167961600097),(1211,118760544854169),(1212,1071986469458452675),(1213,3121509),(1214,14462598659850004201478),(1215,1582191371073917402547305542893572),(1216,2089281327771555914135819929124868),(1217,986402131136774339),(1218,127008492945609),(1219,1720444884026351671),(1220,140202431078602),(1221,140203504918735),(1222,140204712976559),(1223,3383607),(1224,140754602934431),(1225,1603350193397932105),(1226,1541626553982603198922534064013316),(1227,1062978719374139562),(1228,1387141124380196893),(1229,122059280818326),(1230,14499483139698522718212),(1231,1582216129875072045039775274549252),(1232,1062978718233223331),(1233,110514207400086),(1234,1080995314088116392),(1235,441402795825184788),(1236,93695551328666912121307177),(1237,3481957),(1238,486442641933279282),(1239,122060489056403),(1240,3481959),(1241,2231320101671041938953527892525097),(1242,272379151208766884959312298022),(1243,1148557009375445199),(1244,130306826412186),(1245,1612358492768493606),(1246,1148554810352320734),(1247,1076469725167599760),(1248,14056914439506498437162),(1249,1630371791967707210),(1250,1121523314097201315),(1251,1630365194897940522),(1252,1071985917487964323),(1253,102266795630643),(1254,195720318345252),(1255,195719647010852),(1256,3383655),(1257,255045269358160792482652389396),(1258,17114603679),(1259,127007083274406),(1260,4685954936513512489010),(1261,860289794953273506),(1262,11400367093718708535338),(1263,195719982514212),(1264,13208364209366475857993),(1265,3383679),(1266,2924853),(1267,3137865),(1268,38387564200849227488149509),(1269,202317723713553),(1270,1603343596931948585),(1271,235850747641876),(1272,1071984270166581417),(1273,9187564043772244574344),(1274,1058467972921188506),(1275,9445818436615727816864),(1276,120409812099222),(1277,8707921659766498492578),(1278,104465887043734),(1279,125736254805352517990801458),(1280,140204444598462),(1281,1040432681274646678),(1282,3416445),(1283,1058468521871622306),(1284,129207314800794),(1285,169881123831858),(1286,9445818437715440771232),(1287,169883070087230),(1288,210563859537958),(1289,1603350194404778020),(1290,981873240057274514),(1291,38387453335714659312222246),(1292,1607829052335882248),(1293,123709756735638),(1294,3416373),(1295,113262516822174),(1296,104466155479210),(1297,196271215050812),(1298,130857454854345),(1299,1153061707843354831),(1300,102816686727318),(1301,1612358493171146790),(1302,196819964190790),(1303,1612358493171146822),(1304,1085498367583789254),(1305,77380587593332631719747760),(1306,23891599365),(1307,4685968444561870536740),(1308,3137893),(1309,1720444883556876367),(1310,139100973129898),(1311,14647124667723489001476),(1312,94905288805022433649508378),(1313,76775645059173299799933110),(1314,495455339551465542),(1315,1878060973500547109),(1316,195718640377892),(1317,1148554810352296158),(1318,855787295844130979),(1319,101167351906343),(1320,8486331036854419472534),(1321,1630365194897940554),(1322,132506722296015),(1323,999917878425231510),(1324,1013428677307342998),(1325,70124486727690471777525896),(1326,9445818463007429755055),(1327,1153058409375604920),(1328,210022760964190),(1329,136904768757944),(1330,8781695141206379839646),(1331,140754602934455),(1332,1153024870512320663),(1333,77380144830941916288123055),(1334,139653010145405),(1335,72846340961485181808869520),(1336,1153061707239186576),(1337,12282224793),(1338,104465886945446),(1339,1085495069048692899),(1340,70126220762173494508462216),(1341,1148550411768807614),(1342,1663173),(1343,11363464596172608782361),(1344,11437233557519181594646),(1345,1603343596932317252),(1346,195720653922372),(1347,208915598762044),(1348,23891632205),(1349,205521017735412419855581757444),(1350,240185455636224053166032863236),(1351,1603340847549096009),(1352,1612420065151172646),(1353,9445579743086698168480),(1354,2089281327771039405301756061679620),(1355,13577312605488510935113),(1356,1139541013624758416),(1357,196271215042620),(1358,131405465313438),(1359,486442641329111076),(1360,486442641329299476),(1361,9445818464107210014889),(1362,1044962120432017571),(1363,1071983718196240547),(1364,9335137999664952508592),(1365,1121496923871953046),(1366,1720444884228071518),(1367,57430913249739798144680103),(1368,7969930299079092404295),(1369,1603338096756564009),(1370,1612349146650828835),(1371,32644797429122588677054489),(1372,29621376075439943899824169),(1373,3449191),(1374,3137895),(1375,1085497268340744399),(1376,14130485214428430483494),(1377,13208364209366475661353),(1378,11363446580124630417433),(1379,195728975347780),(1380,1612350796187099206),(1381,628946084214071732560241180846),(1382,1053954476615459010),(1383,9445854466512392683680),(1384,32644797429120389653872681),(1385,120410080764051),(1386,195721459228708),(1387,986391685037899923),(1388,1071984270166532259),(1389,102266125508775),(1390,4685981958111276613694),(1391,4685981958111276711986),(1392,14899937351),(1393,140204713033950),(1394,1477242806694649926),(1395,7010609521507941220505),(1396,8523395668385687912600),(1397,140204712902846),(1398,1657393389933281360),(1399,140204444598494),(1400,3984938117769621577753),(1401,1148554809949610206),(1402,1148557009912447198),(1403,195724143591527),(1404,32643506157037429142757417),(1405,128656686538949),(1406,32644797429120939409686569),(1407,15705358435),(1408,1117005968963780754),(1409,129207516225731),(1410,140754603040943),(1411,140754603090095),(1412,1720444884227645487),(1413,486447589735604274),(1414,1040435979809480854),(1415,11585127268431583174682),(1416,127006345191593),(1417,837759151493054619),(1418,70124486750212318741995656),(1419,4612194985665668546608),(1420,196819964190758),(1421,8892402627797768020144),(1422,1058459725174702275),(1423,9445854480807251869865),(1424,123156108107928),(1425,118760746279062),(1426,1058450378654703779),(1427,1720444883825385566),(1428,117269973957713831009583108),(1429,1153058407294894249),(1430,140754603065531),(1431,12080865429),(1432,1058450378654703791),(1433,1044962120431952041),(1434,188181697009966716149051817988),(1435,9445746380121671336093),(1436,4612194985665668710460),(1437,9445818464106941358256),(1438,1711436585461702716),(1439,138555109646523),(1440,1387141124581662749),(1441,98966986522773),(1442,1720444883153903647),(1443,140754602959038),(1444,1058450378654703789),(1445,855785096552456355),(1446,9445818456959444689056),(1447,9445588753034933149851),(1448,65289410679062857581273236),(1449,1062978720179642575),(1450,1071986469458370723),(1451,9445818463007429746864),(1452,9445818460807802511536),(1453,9445579743636118282393),(1454,130857387548838),(1455,65289632134584929007206536),(1456,129207516225743),(1457,65289410679062857581273238),(1458,1711436585125765173),(1459,1071983718196175011),(1460,131403384914083),(1461,1008928922883293336),(1462,1720444883556900943),(1463,8560293671679284551816),(1464,136354476015741),(1465,11437260581316170539046),(1466,11363464595622852968473),(1467,4058747612061388652585),(1468,11437553315291949621286),(1469,38387010757986372278476850),(1470,6369310517320004581567789424664626),(1471,1878054926186668085),(1472,8228234256256012091538),(1473,123875410563966681466545386598760192196612),(1474,21103076649220553042591711637287256068),(1475,1008921229187940551),(1476,228706942304350),(1477,12214829110),(1478,12212086874558538317828),(1479,15121652085187000624538223610226065412),(1480,13208440772759499759657),(1481,1071983718733037726),(1482,104465954168985),(1483,1076460377775333538),(1484,122060287697049),(1485,9445818464107209818285),(1486,1035941175671111782),(1487,70125113957525223174865049),(1488,756688303839051797),(1489,104465886945433),(1490,8560262138234951712904),(1491,1751945887061426180),(1492,16644784225),(1493,180324806475784),(1494,12752183449),(1495,9445746397715736690841),(1496,16980328538),(1497,14093884491596093153335),(1498,122060287893705),(1499,195718640074773),(1500,107605761513880960587153444),(1501,1769967982823473156),(1502,140202229752009),(1503,16644833405),(1504,1085496718383702214),(1505,128657827389637),(1506,1603340845535633449),(1507,130857387450534),(1508,12101424440460393652249),(1509,8855513644349823500479),(1510,1071986469458256035),(1511,9187523498183606435976),(1512,93694038668630720082337819),(1513,195720318099492),(1514,9445854466512728096921),(1515,9445881522198507405436),(1516,140754603040975),(1517,855785096552505513),(1518,34156102471269691221917746),(1519,136904701624521),(1520,16644915299),(1521,14899962053),(1522,8855491096657959706676),(1523,117570471193480834744107012),(1524,131956429430987),(1525,14499514669844320534532),(1526,31132533349958230368206889),(1527,1080987070771192017),(1528,113261375897751),(1529,99140772681492845214572614),(1530,103915929772194),(1531,123159329726664),(1532,1148554809076932759),(1536,1873567271356948535),(1537,11437553315291882373142),(1538,208915598368813),(1539,11437553315291949621270),(1540,130857723322411),(1541,122060488827037),(1542,1071984270166974655),(1544,1121520017173315744),(1546,38387453497865138430525490),(1547,314470019054511214022663528498),(1548,1630414673927848043),(1549,1071984270166646959),(1550,120407194763411),(1551,136904298971334),(1552,70126220762165797121712264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474881,get4 s2474881 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474881 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4410780fb00bd 0x26025fdc081061e 0x21125fec4ad095e 0x20402f48458102) (w 0x26fe04089be80bf 0x122025c0810095 0x20442440498102 0x29c60408a709093)) (q (w 0x29ba2ffc0810bfd 0x2044254a6f8102 0x4604080109097 0x3a006c0810019) (w 0x20442a400f8102 0x215e040885690ab 0x218242cc08110b1 0x20418d48618102))) (q (q (w 0x1e04080068637 0x254a040c0811531 0xc344ed4a999752 0x2ea6105830e861b) (w 0x158454385dd1381 0xcdc19a805e9383 0xcb4195805e97ff 0x84e109800e981f)) (q (w 0x1c2630e87091375 0x27b4609c9e51075 0x309619a8b489847 0x13bc07d842700bd) (w 0xce402f4c2789e2 0x189442343398676 0x30a612d8082908f 0x107423e844d0751)))) (q (q (q (w 0x70c43084cc883b 0xf7c006803a9857 0x10bc4fd4c2d87ba 0x1d5e3ab871e985f) (w 0xb22618c00f1859 0x287c16d836117e2 0x3142664c3386c6 0x340088810986b)) (q (w 0x30e612e8688986f 0x1ad261dc2271621 0xd641884c3d9092 0xd8c1b08c30987f) (w 0x2a742c94c3187be 0x2f1e5e380369883 0x1732621c3dd0075 0x6ec4eb4c45885e))) (q (q (w 0x312613e81ee988f 0x152625c31f1679 0xb8416540558c76 0x21941814c4d817e) (w 0x165a432c31f16ca 0x14f442d4c4f8586 0x314e05c809298a3 0x1022628c53f18a1)) (q (w 0x3ac5c1440994fa 0x315613085d49707 0x1c4262bc1930561 0x63c61042998532) (w 0x316622383a89843 0x316e144859d03ed 0x2f7262ec361072d 0x1bcc0a94bdd8ace))))) (q (q (q (q (w 0x30de0078c3682a7 0x160262fc52d0a52 0x25f2630c1a30c42 0x2eba1a3c3470692) (w 0x1741a14baf8de6 0x51418b4c6380b6 0x109c42a4c658296 0xcdc02f485580be)) (q (w 0x25d405a896698cf 0x14cc2774c6992da 0x15ca636ca7d18d7 0xa3408a4c6f9472) (w 0x257c4788919120e 0x1c5208ac89b1186 0x694384471598de 0x31c62d283bc98df))) (q (q (w 0x28dc39bc73712c9 0x28e43324a3795fe 0x25944ae8971073a 0x1a2263ac97318e7) (w 0x23aa1bec37f06fa 0x15dc3328901030e 0x239a63ccaff18ef 0x159c2c046698cd2)) (q (w 0x2be618f8af898f7 0x2902542ca8512cd 0x222c2b94c7d851e 0x31fc542896c98ff) (w 0x31fe066892a950b 0x249a640c11d0209 0x24b44918c8384a2 0x13ca63fcc7f019a)))) (q (q (q (w 0x1a22642c14f028e 0x41427a4c878de6 0x29f4642805b0026 0x2412644c017077e) (w 0x98c2e74c8b8256 0x24a2647c26b191b 0x27442404c91819a 0x246c44a81a50fb2)) (q (w 0x25d44b0896912de 0xd6c007448191e6 0x13ce27981011927 0x25b2184c30909e9) (w 0x325644589670bb2 0x1afc41887dd1509 0x324a240caff0902 0x31b453e84f3029e))) (q (q (w 0x8440bc44f39912 0x286601f8a18950b 0xef20c8c1910481 0x1a22636c3ef0746) (w 0x11341e04c89889a 0x544374c9787fa 0x25aa64cc3bd0782 0x29b44ba4c9b84a2)) (q (w 0x327e44586ae993b 0x2a0e4b38a8312d9 0x24428f8c8101c5 0x328e1c184c91943) (w 0x31b4344836106fa 0xffc12e826b192e 0xdf60378c990802 0x290652087530d29)))))) (q (q (q (q (q (w 0x3202652c59718e9 0xeac6524c81811e 0x99c1358c6d068a 0x167c2d58480994b) (w 0xdf41b38361194a 0x13bc28983450756 0x1bc53e84f51932 0x12061bf8ca286fb)) (q (w 0x1ad45fa837703dd 0x165c2d784810d36 0xdf41b08aa90d2e 0x13d464c83ff0802) (w 0x1bc135826704ba 0x325c6368a7d09e6 0x3443783be86ef 0x29f427a437d8022))) (q (q (w 0x1004635837c8803 0xdde1bb8a7d190a 0xdc528440186b6 0x120627a81030d4a) (w 0x2142184c3090d69 0x42437c3bd07fe 0x40c4378a518a66 0x100464284f309ea)) (q (w 0xdde1bb8a7d09de 0x100649388011205 0x14cc008800d10a1 0x31b60068b0090df) (w 0x25c44b58c4b1209 0x1b2625c92912ca 0x1b0a651cafb074a 0xa3c1814ca58c3a)))) (q (q (q (w 0x2422653c929120a 0x322c4774be597ca 0x2e4a645c92912e6 0x2efc4b84ca98ca2) (w 0x131426c851e9957 0xa3c4324cad899a 0x26ce16889b290cb 0x32be006847315a5)) (q (w 0x328e4d78ca309dd 0x13d2658c26b0b99 0x13ba1beca7d06fa 0x3214658837d140e) (w 0x326c4ae437d94fa 0x17a503c97312e2 0xdf41bb4c9b9736 0x2d84006437d89e6))) (q (q (w 0x9ac4bc806a96c3 0x16942cf865292f3 0x441de806d1026 0x25e42e686c508f6) (w 0x29f46428ad309de 0xdde1be837709e6 0x30e21bec07306e9 0x87448b44f384d6)) (q (w 0x1e1c49488ef12ba 0xdf6038837c843b 0x2fc2362c533001d 0x10b432949798296) (w 0x323c10785cf0ba6 0x321629a84c49873 0x32ce131825d0481 0x11f265ac5a50775))))) (q (q (q (q (w 0x18744b14cb78a46 0x183c4ac4cb992b6 0x41265cccb90c26 0xa043444cbb801a) (w 0x32fe0c38906997b 0x24a448b834b18e9 0x330603c84ee98eb 0x330e495834b1231)) (q (w 0x132263acc7512e5 0x28e44474cc59216 0x25c448b85dd110e 0x321a51cc92912ca) (w 0x3202663c6370502 0xfbc6624cc98292 0xefc53e84f500b6 0x2fc2665c3bd07fe))) (q (q (w 0xb1c1628037037a 0x21f64e5887c837b 0x13d25e6cbcd00d1 0x17a664c4ef1992) (w 0x2f3607a80ff179a 0xc12109c2130b9d 0x5744344ccd863e 0x87610e8830999f)) (q (w 0x32161f783ff1909 0x23f2668c47515f5 0x94448a4cd396ca 0x335e29084c499ab) (w 0x33463688cd109dd 0x16b266cc97b16c9 0x3fc0344c85990a 0x337610485ce99b7)))) (q (q (q (w 0x337e03786531799 0x2e74007804f186d 0x2d42027c00d102e 0x221c4884b9d82be) (w 0x221c49349119246 0x24464888613122a 0x174a670c2610b2d 0x2532671c5cd04ca)) (q (w 0x23401b4ce58a0e 0x2e4c5b3884c811b 0x339e14a89169727 0x2c823abc7570315) (w 0x33a61c8839505e6 0x2d3a675c1e1071d 0x93c102411f823e 0x196a182c3050606))) (q (q (w 0x2bea114c6630452 0x2bee27884f50a72 0x1c466f853709e1 0x337e11b8342969f) (w 0x1ca601b80390e51 0x82413dc27b0481 0x4be216812e8413 0x7b601381ed0729)) (q (w 0x1aea676caad124d 0x141c49049119222 0x24401b4cef9256 0x249c021890299e3) (w 0x58448584f099e7 0x14842aa84cb19eb 0xfbe1fe83ef07fe 0x22864508ced1249))))))) (q (q (q (q (q (q (w 0xb2a2edc5db0cb9 0x261a165c85b17e2 0x33944af4ced957a 0x33de283895099cb) (w 0x178c57c4cf992da 0xd5e1ab88f695f3 0x2b2a47bc59f0779 0x261a565cce3025e)) (q (w 0x184c16a834b1582 0x237446588f5034a 0x2376021890311fe 0x184c4c382d11581) (w 0x241c48c8cc3034a 0x24ac4af896d11e2 0x23741ab4ac190fa 0xb1246ec87d1582))) (q (q (w 0x1a40274ac18386 0x194a67dc06b00da 0x215267ec5cd19c6 0x2a140074cff8c5e) (w 0x3c1088a20950b 0x2a6e54d86649a03 0x13bc3af85331a01 0xddc53e8ad31026)) (q (w 0xc5a680c6991996 0xcac5d44d03842e 0x25b430789749a0b 0x1b40348ca89a0f) (w 0x32fc4784d0980d6 0x14e45b4864e997f 0x5e2327c6cb0d92 0x2d4408420b8416)))) (q (q (q (w 0x3a00cc019101e 0x14cc685ca85037e 0x144c29a80191a1b 0x2b4c3af84ef0332) (w 0xef453e805d0b46 0x332c68083ab077e 0x11dc23d85968033 0x2ab430787669a1f)) (q (w 0x1740cc8d0c8ecf 0x167456988130776 0x330403c875f1a02 0x6666580190b36) (w 0x332c4098a7d15a5 0x343656988128777 0x3c688c101062d 0x2d4c02b83bb042e))) (q (q (w 0x6666583770032 0x13c422480fb00bd 0xcbc35a43bb89de 0x328c5e18d0c9a27) (w 0x2a6c4b84d159996 0x646424d1792ca 0x33461bb8cd0990b 0x20a431d86e11979)) (q (w 0x642d983fd19a2 0x9fc13643fd990a 0x3c31d82110362 0xff42d480791312) (w 0xddc57d8101190a 0xeea1fecd151996 0x32e435d48299a0a 0x1f744f188951313))))) (q (q (q (q (w 0x1b1244ac825103e 0xc64362c30f0422 0xeac6348895193e 0x2f0c3af832f0a26) (w 0x6468a83fd1052 0x2a121fecccb06ee 0xc3c526881b0a66 0x20a45e1875f07fa)) (q (w 0x332c68a8d0106ee 0x34541bb882887fb 0x2a6c4ba48299996 0xc6468b489592d2) (w 0xddc36280190756 0x20a45e1875f1a2a 0x1ba435a40199996 0xff454dc32f1053))) (q (q (w 0xc3a00cc0191996 0x309c10783770656 0x174a1fec0191996 0x2fea634c4f50616) (w 0x332c1bb8d0d0892 0x298461b4c858032 0x321242accff10aa 0x646658377164a)) (q (w 0x83c196805e94c3 0x112463484ed062e 0x13b46814c8598d2 0x32141fe4cd19342) (w 0x29841bb8ccb0032 0xff627683108033 0x32d402e805b10a9 0x1ac66085130ebe)))) (q (q (q (w 0x277c3ec89e300da 0xeac6808809030e 0x169c3dd85990fa6 0x332c2d2807915a6) (w 0xddc6658b250032 0x2b4c47b8cfa80f3 0x2c9400c83fd10ab 0x14d403c83771996)) (q (w 0x1e45a48c2680f3 0x6466583770d2e 0x332c53e8c6880f3 0x31bc40c407980f2) (w 0x20443e987bb0902 0x16642d38ad3101e 0x12065e1885487fb 0x2f0c3af8c710d8a))) (q (q (w 0x2ea41dd46c58a6a 0xddc34b86c51946 0xeee03c80191996 0x2f0c28983fd0901) (w 0x31c400c43fd8a6a 0x281464f8a828903 0x1aec418882f0fba 0x120457f88951972)) (q (w 0xc6447b85130756 0x120600c83bb00f2 0x6621b7c6d906dd 0x193c11d83bd0b56) (w 0x3c1b788f70d3e 0xddc1fe84810a72 0x2f0c3af80191a02 0x1a5c66583bb00f2)))))) (q (q (q (q (q (w 0x4200ccbe30032 0x1e63af812f19c6 0x81c1328c8900bd 0x11b423d86888777) (w 0xff4117830e87fb 0xff600b821b0022 0xc3c1fe82590775 0x1d7c1bb869d0652)) (q (w 0xe9403c84f501f6 0x61c47743bb8032 0x12061038a5087fb 0x1fc42e0464f80be) (w 0x19942ee861d0fb2 0xeac4b8896512ba 0x25cc18781fb15fe 0x86a362cb3f06ee))) (q (q (w 0xc3c327805d19c2 0x3ec1d1801706ee 0xeec59f86c50cde 0xe9403c875f09ea) (w 0x81c13d43bb8032 0x1bd4674427b8656 0x25ac042888e8c9f 0x81c187408592ca)) (q (w 0x9f4290864e840f 0x81c02f83b90b6a 0x3ec299801106ee 0x13d43af83bb167e) (w 0x81e29a8019074a 0xeee103832f1052 0x25944b585d90109 0xcd4240830e810b)))) (q (q (q (w 0x81c3af837700be 0x641d284f501f6 0x9841328596866b 0x193e187821b0903) (w 0x1b162b0860f0b11 0xeec2d6832f0c9d 0xddc19a805d0772 0x81c03c83a3002e)) (q (w 0x25ca103c019074a 0xcd61c782df1472 0x421ddc5b30512 0x1bcc29183950502) (w 0x223c60989048c9f 0x23bc51c85dd05b6 0x25cc494897112ca 0x9c16783bb0b3a))) (q (q (w 0x324416d8c748777 0x9c1dd859b0b52 0x21041d585130c9e 0x5444c811b0ebe) (w 0x81c1d2807909ea 0xcd2013c3770032 0x144c291801104fa 0xcd437a81ec866b)) (q (w 0x2694614859683db 0x16d41f786f5072a 0xe8c1d581ed0b5e 0x226408d80591082) (w 0x1d7c1bb8027002a 0xe9427a820700f2 0x25ca013c5350032 0xeac3748513010a))))) (q (q (q (q (w 0x1e442086b50dae 0x81c01384f50ebe 0x9e00c83a5002a 0x21616f8ceb14e9) (w 0x13ba0f6c56112cd 0x9e00c83a5004e 0x42103cc9909e9 0x31da19ac53906de)) (q (w 0x45435d88310fba 0x1a243058a9d058a 0x14cc00882810d4a 0xddc1d586ef0d32) (w 0x325c57f82fd0a26 0x1d7c19a8c9d0b4e 0x166400c83a500f2 0x9c34b8521004e))) (q (q (w 0xdbe08f8898866b 0x16941e0805b1701 0x541d28027066a 0xa041ca43358032) (w 0xc3c12c83908777 0x223c5e288ea87df 0x193c44789008c9f 0x327c327c8250fba)) (q (w 0x203e283894e8fa7 0x259c49d86c512a9 0x2046283890e8d8b 0x325467c87d30d89) (w 0xc6460783b9193a 0x1a7c352869907de 0x1c5467c47d38756 0x1f4c2d08c9d15fe)))) (q (q (q (w 0xddc1d58a51192a 0xcd42898079004e 0x148400c83a50ebe 0x167c02647158a6a) (w 0x255410f88d88fa7 0x42414c93b11e2 0x194242ac5230a4e 0x14dc008489588f6)) (q (w 0x1aa42ae48f78a66 0x1bc444c836f0236 0x81e037820686df 0x5464b836f09e9) (w 0x1b144b6436f874a 0x1a6463f46a9992a 0xdbc10385ab0b3e 0xe94013837711ee))) (q (q (w 0x81e38a83350032 0x2bec44c805b0781 0xe544d286c886df 0x46c1b785ab0dba) (w 0x14ec44c884100b2 0xddc38a820715f6 0xe9403c8027002a 0x241a103c3350032)) (q (w 0x81c27743359052 0x641d280270d2e 0x9e60783128033 0x81e01d80370995) (w 0xc4e008810109ed 0xdbe4ae88bb12c9 0xb4414681a50e0d 0xe96214801086ef)))))))) (q (q (q (q (q (q (q (w 0x1b16393877104ed 0x2a1ddc35b0775 0x180a005c01117e2 0x208c26647078c66) (w 0x1dc664787068e2b 0x2cc2414c4d3175d 0x100c2ab4841991e 0x293410548998ab2)) (q (w 0xb3c162420b8656 0x26961e18ac89203 0x13bc07d842300bd 0xf3c1d44a3989e2) (w 0x173c134865294a3 0x268410b8179085a 0x173423c8cfc94c3 0x31b253ac42f0752))) (q (q (w 0x3a541cc8f029e 0x9b618b826d0202 0x26ba29cc5390b95 0x8d41874ac9995e) (w 0x172418a42358656 0x17a57dcc0f09ea 0xa3c1804b3f886e 0x3e42784b49863e)) (q (w 0x13341fc84c69703 0x201455d88ba87f3 0x1c6a22dc45b08c6 0x16fa45dc5110a1e) (w 0x30cc1634ba98822 0x2f0e1e7803a975f 0x30642774bc5818a 0x2b5260cc7f31827)))) (q (q (q (w 0x14842a94c6f830e 0x31c637984a1099e 0x31d625084cf0aa5 0x46422f8b8d073d) (w 0x2a1c4e184430456 0x20c43ee8ad50cca 0x1aec41787f3140a 0x110e230839e8233)) (q (w 0xede1db85ed0ae5 0x17b61d58ac70031 0x160a563c42708a5 0xc42c14ae195c2) (w 0x17d456345838066 0x17c0b08898971b 0x22642fb8b9a9133 0x2c625cdc4a10de6))) (q (q (w 0x6f20d1c1a30c52 0xf4c1e78c3310fe 0x645c64c3385b6 0xccc5fd4c778bea) (w 0x32264258c9a990b 0x319e5fd8c2518cd 0x2fea648c4590afd 0x3ec57d4c99981e)) (q (w 0x326e2178a5095f7 0x2c020c8c20d0321 0x85c3b883150202 0x2c0c2778813085a) (w 0x2a0a580c333135e 0x31dc6428b010a46 0x33b45614b018942 0x31b40ae8a93122e))))) (q (q (q (q (w 0xa1c30586310c66 0xce437988991736 0x32f244cc4a118ee 0x149c2918c6d0c66) (w 0x2c0437989291132 0xd7463648998942 0x2c0655f8ac386b6 0x16cc2af8899177d)) (q (w 0x22664ae88ef12e2 0x26845928427181d 0x31c663885b2990b 0xc5c29b82150019) (w 0x328e08189af1412 0x2c046428c9b1026 0x16cc63880cd1252 0x204a44cc8990032))) (q (q (w 0x1e7a580c857188a 0x19941db83af0a22 0x2e443f387db052e 0x21723cfc5dd0abe) (w 0xdbc630839d08c6 0x22fc44b87e7105e 0x306442ec96512ba 0x1e7c30e855f05fa)) (q (w 0x22fc4ae88ef12ca 0x3116289885f112e 0x20bc4dd82dd0739 0x187416d8c190fce) (w 0x25744b2879f122e 0x144c42f8897117e 0x241466c87e885bb 0x2574622892905ba)))) (q (q (q (w 0x25c44b285dd11de 0x1aec55e836e85bb 0x187445f885f0232 0x217208cc95d12ca) (w 0xbf460c87e71722 0x25744b2861d0abe 0x1e7e27281190a26 0x226416ec2dd0231)) (q (w 0x2a6c42ec4e512e2 0x1a6c63a80cc9133 0x2af628989290dd2 0x1a6c06684cf01d1) (w 0x217444c89290dd2 0x17d457d485d8b66 0x23bc3cf885d1096 0x144c5cd479f92e2))) (q (q (w 0x221a44cc971177e 0x245c1678345043a 0xcec5498399072a 0xc7c55b421d9252) (w 0x137446b821d120a 0x23bc4ae816110d2 0x17d444c8bbf1252 0x19d42eb85b31096)) (q (w 0x25c442e86670cf2 0x13944b882dd0f3e 0xb7607d84f0843b 0x17fc2d98513157a) (w 0x241219dc21d10ba 0x20c43ee87e90d36 0x259430e833b0d76 0x21742eb821d0be6)))))) (q (q (q (q (q (w 0x90210ec95d11de 0xcc4142820f0326 0xcee24f8b8c8663 0x10bc55f87710625) (w 0x1dc601b84cc8ccf 0x1e7e379815d13ed 0x217617981630731 0x29a44cc04107d9)) (q (w 0x217410482b116c2 0xbac37983390f3e 0x64c142805900ba 0x63410682408f3f) (w 0x13bc4858714831b 0x18cc1094a9389e2 0x2af600b8c2e956f 0x2afc55bcab7001d))) (q (q (w 0x13c25b0cc0b15f7 0x204a5c6c5590236 0xcec02f8b611702 0x2b5c0c688128677) (w 0x17dc1984ad7841e 0xa141958ad68663 0xa166138667043a 0x19d433b8b8d1095)) (q (w 0x141c4a982850ccf 0x2a4a142c9710a26 0x144c10e85a900b2 0x6419d4675850a) (w 0x144c33a833b957a 0x25c4142850712a6 0x144c28389530cce 0x94c4dd428592e2)))) (q (q (q (w 0x4ec3ec818313a2 0x2914639866508c6 0x22fc44b83b50a0e 0x259430e89710bba) (w 0x25ec15b418392ba 0xa140c146758c9a 0x8742d484e51272 0xa1624f8c768307)) (q (w 0xbac37983390721 0x2a4e142897b8512 0xcc45df8521184d 0x1e7c19d433192e2) (w 0x15cc2eb8bbf0a42 0x16a449c83b50fb6 0x2a4c5df433b8abe 0xcec41786bf068a))) (q (q (w 0xe82198c9710662 0x1e6414986ff078a 0x1c7c3db8ba70836 0xadc28881810e36) (w 0x1f6c50289cf076e 0x2c0219dc3b50abe 0xd1465185210cce 0x216a1d0c971177e)) (q (w 0x8ec24c81ef036e 0x58c02f8c890096 0xe5c1c8816102ba 0xa242d482850de6) (w 0x245c5df828585be 0xd141d08929110e 0x20bc35d86bf0c16 0x76419889050676))))) (q (q (q (q (w 0x257449c89710abe 0x139442f8897117e 0x16dc0c1821d0b52 0xd1414289168663) (w 0x1aec35f88870c16 0xcc408c8970850b 0x1f0a08cc4e50306 0x23f20c1c84905be)) (q (w 0x1ca2198c921051e 0x15da19dcb4b10fe 0xe863ed879917d6 0xd141a58183122d) (w 0x109c2f98c3c8307 0x133220dc4ef076f 0x2f3457d88130122 0x109c411841b0cde))) (q (q (w 0x16a458184f109de 0x46428985f3043a 0x464374841a8ccf 0x2fec55f8a828837) (w 0x2c02337c5f317fe 0x2b4c33f86710612 0x643378427158e 0xd045b543098be6)) (q (w 0xb7c35a8397172a 0x245c1a286e90512 0x17cc44386bf050a 0x254a142c3091252) (w 0x1fec2f885210a0a 0xa3c0c0874f174e 0x15cc116889710be 0x24143ee83b5139e)))) (q (q (q (w 0x24a414288310d36 0x24e42af841b0612 0x195c2db866712ba 0x464356821d0b52) (w 0xc262dd843e850b 0x1b9c16e85ff1a25 0x604546879885bb 0xb7408c441b851e)) (q (w 0xcbc1448ce885bb 0x25f22ddc3450dd2 0x26ec2e18bbb049a 0x20bc0c48abb0fe6) (w 0x16ec1ce8a371062 0x13bc208869b120a 0x2bfc28b851909e2 0x187445f889710be))) (q (q (w 0x254c1da896512ba 0x1d942e145bb9272 0x178427784110a12 0x1f743f98a89111e) (w 0x2c9c3848831105e 0xbf416e89530b76 0x187445f885f15fe 0x24e41da896512ba)) (q (w 0x8742d48119050a 0x21fc5a5881285bb 0x16c02e82df0576 0x261c1a28183122e) (w 0x2df215dc61d073a 0xdbc2eb83c70262 0x2aec3c983a1111e 0xaec418882f0fba))))))) (q (q (q (q (q (q (w 0x1b9c34d8905051e 0x257445f889710be 0xaee49c83b512ca 0xb7c278890b058d) (w 0xd140c1891700b6 0x24a430e839d130e 0x1d545f387988743 0x62e20d818b0f12)) (q (w 0x26ec0b485e1078a 0x2a244e7888f06de 0x20c441787dd1576 0x24a415d89530742) (w 0x217c57f81cb05ba 0x25944ae88bf112e 0x4641428939076a 0xc2208cc21d0b52))) (q (q (w 0x142438d876b0f6e 0xaee45f885f05fa 0x254c15d818b1251 0x5a42f083c50a42) (w 0x2a244e7888f06de 0x20bc3ee8abb0fe6 0x2c9c38481d91062 0x13941da81190a26)) (q (w 0x225c42f8aff0396 0x8742d48939117e 0xa144b2895d0c3a 0xbac0c981ee8233) (w 0x28745dc87988317 0xd6c1ca421d8fb6 0x442204285981e 0xb763f887d88577)))) (q (q (q (w 0xd0465d43098b7e 0x13d43af8c6919c6 0x17cc55f83b70d6a 0xa0431988ae86df) (w 0xc2620883088743 0xc421dbc28f0e21 0x8743f3444184c6 0x61c1688b910b77)) (q (w 0x50a2f8c28d0abe 0xa6437b4143829e 0x33a41884299974e 0x25ca333c32f06b6) (w 0x126c2a941198232 0x19fe26784c48cdf 0x1d562a983f50989 0x31223afc81b03dd))) (q (q (w 0x2d2c67d47658362 0xf3c16f878990fe 0x9444a8479f898a 0x1fee08c8a068f87) (w 0x245a457c49b158d 0x1a6c3fd4a37930e 0x184c2f6879a9513 0x13740e945ed8abe)) (q (w 0x1dfa0e9c6eb02c6 0x129427a84f114fa 0x194c63384e68eff 0x65c0f7827d0702) (w 0x332448580de8703 0x21241a0842709ea 0x28243bf44e7865e 0x57c07180e1023a))))) (q (q (q (q (w 0x28da3bfc5f9108a 0x21046478929172a 0x2d3c4d88c6d1066 0x4bc5f484270bda) (w 0x184c17980471596 0x6464d84d712d6 0x16b43fd81d312ba 0x28ba3cdc1190b5e)) (q (w 0x2b2c4e88be91562 0x64273879b0fb2 0x1fec0e982f3008e 0x135c4b5895d0b5e) (w 0x135c3bf81190b5a 0x1fec0e982f3008e 0x139e08c85af0b5a 0x2b4c4d08a751025))) (q (q (w 0x1e6e5bf8b888eff 0x268613081770391 0x9bc3ee8af703dd 0x1c243b388310336) (w 0x17b24c4c5d91312 0x294c3fa87dd1576 0x135c277841117d2 0x139c4b289890a26)) (q (w 0x74c4ae896b0c26 0x16b42d7804705e6 0x2b120e9c7fb0232 0x2ffc07444e78d26) (w 0x1bac45784cf0d6a 0x2b2401a838081d3 0xdfc50f8c39001e 0x212435a8bfb1082)))) (q (q (q (w 0x2fc46478084806b 0x13c41fc8b210a3e 0xd7401a4085825e 0xd6097884917f6) (w 0xd2074c01901d1 0x1bac35a4035884e 0xe06290875486ff 0x1fec08c80e90b59)) (q (w 0x1484267827881d3 0x1fec2d680e9108a 0xd43bf40e98232 0x8240f5838e806b) (w 0x21463682831506 0x109c5a7805f02ca 0x326c2d78acb025e 0x7ae08c85ad0032))) (q (q (w 0x13d41fa84031989 0x7ac4248427158e 0x643fd81190b5a 0x198c22c83c883d7) (w 0x9d455d8807145e 0x90c25688311066 0x144c636879b0d76 0x2143d48775025e)) (q (w 0xd045a780510e46 0x24a40f5805b0216 0x16bc0e58c9b006a 0x74c3fd85ad07c6) (w 0x2a2448288bf10be 0x3a44ae86130abe 0x25ac2f385e50032 0x10bc01a412f8232)))))) (q (q (q (q (q (w 0xecc2b940358efe 0x20c43ee8209939a 0x144c3cd86bb095e 0x42c1a08b4f010a) (w 0x326c09781eb00b6 0x22fc44b81d30b5a 0x25ac309855f120a 0x6401a892912ba)) (q (w 0x16bc3fd8a8901d2 0x2b0c45840358232 0x21607d8a0909ea 0x2dfc40185450cb5) (w 0x59c4bf412f8f36 0x3e463688130486 0x13bc278842d01ea 0x217c28985170a32))) (q (q (w 0x8220e9c8bf112e 0x2c0c0e941eb8abe 0x1f644f186bb0a26 0x4bc25684af03d6) (w 0x22fc44b80851252 0x42c2eb86130abe 0x254c01a88450102 0x2a2448287fb01d2)) (q (w 0xd64ae811912d6 0x196c1298bbb00f9 0x200c3268a2b0d7a 0x1fcc3ee8abb1066) (w 0x104452987f50fee 0x225c42f851309de 0x254c2ec8613117e 0x9d45dd8772810b)))) (q (q (q (w 0x20c412387dd0c9a 0x2143848b270ece 0x254c2ec88bf10be 0x16b42678380810b) (w 0x2143fd86eb0232 0x25ac482803512ca 0x16bc0e58a8912ba 0x15c425d40358232)) (q (w 0x21614882a9174e 0x1c6a074c40301c5 0x25ca042c5e5010a 0x2e401b4035806a) (w 0x4be29a86c68233 0x156203cc42f00f1 0xfe438a41d382c2 0x52c0a384f70413))) (q (q (w 0xdc436442538a6a 0x94c00543818c76 0x4bc29c8a7b0c76 0x18ec4bc44038a6a) (w 0x4bc1fc853914f6 0x15c64078966825f 0x4be29a812f0805 0x1b22201c0350dc2)) (q (w 0xc7c56845ed8c76 0x46c65d4709852a 0xa0c1c7411b827a 0xbac0c782b08eab) (w 0x5040a580e08ecf 0xfe409b8bf08eff 0x1e6e365826b04a6 0x22723fdc42d1059))))) (q (q (q (q (w 0x204e208880f8ace 0x11e423a83a900d9 0x1e6e36b879a905b 0x31b244ec4750865) (w 0x262c278814706ce 0xe3a368c0350da2 0xac46408369027a 0x2cf40bd82eb0632)) (q (w 0x1f744138a131896 0x10444e187f50fee 0x197413784f109de 0x17643068c191006) (w 0x22be4b8896b12ca 0xd43688ae312ba 0x822368c4030b5e 0x31b427884ef028a))) (q (q (w 0xd436886430c8a 0x16b43cd80348413 0x82445784030da2 0x257420180350b5e) (w 0x100e09b8bca8413 0x1b2a2d6c2d11209 0x4ba201c6c70806 0x13ba097c2090db2)) (q (w 0x13442d7c4c51046 0x1e6e10485a50da3 0x10e621c87bf0919 0x31e2246cbc90532) (w 0x4bc53648af876a 0x248424688d09163 0x13640b688e710a6 0x26ec4e185c10a0e)))) (q (q (q (w 0x27443f887b3098a 0xcc1e183c7078a 0x199452287d90fc2 0x12361da85dd0c3a) (w 0xfc1a582d503ad 0x214e34c80cc83af 0x22c432b848d124a 0x169c097879b15fe)) (q (w 0x214c48e448d8412 0x4bc3cd85a5091a 0x24aa246c2090b4e 0x8242d3848d10a6) (w 0x1e6c672879b025e 0x12360668cee825f 0x4bc52585a70d32 0x5cc01c412f8412))) (q (q (w 0x247616b8ab89163 0x822097c79b025d 0x1b74533479b8d32 0xda432187a2924b) (w 0x1b7436586c706ce 0x1e8e36e8bd68c87 0x24f2496cc831259 0x94467b4989876a)) (q (w 0x2fe4262498b993a 0x16c41fcc4d507f2 0x2a504c209025e 0x1b1c1298bd904d6) (w 0x16bc35386cb0806 0x4bc50485ab04a7 0x111c14546a78412 0xfac2bf4a0988d2))))))))) (q (q (q (q (q (q (q (q (w 0x32e4306896887d7 0x1e6c0978c7e9427 0x61c04e89d2946f 0x23b448a88d51206) (w 0x25b4309897494cf 0x1b462d586d094db 0x262e64e898b0d51 0x246c48482d110ed)) (q (w 0x32b246ec8dd11e6 0x29d627884ef1046 0x31c18d83610379 0x2ed450d83cf018a) (w 0x28dc26d82e30cfe 0xc6e104812f0b62 0x24b2533c55f14cd 0x157c4d948dd91ba))) (q (q (w 0x25d448c8cc314da 0x4fc53388dd11e2 0xf0c1fa855b02c6 0x1bc418d887d183e) (w 0x8242d88a3709b6 0x16ba18dc79b025e 0xed449b43f58d46 0xc6c2d583f48ab7)) (q (w 0x94c104431b8412 0x4bc104831b07f2 0xb4416b88cc84a7 0xfd61298ce48637) (w 0x4bc10486d10085 0x94c4b082531246 0x94c3cd88ff07ea 0x4be10486970d4e)))) (q (q (q (w 0x239c4a785f1121d 0x29a104c95711fa 0x1a0a047c08f023a 0x10b423a84690c0e) (w 0x16408f836117e2 0x1334063890b00b6 0x13c42778a751046 0x4bc37786ab09aa)) (q (w 0x13542838334814f 0x94e28f84f0823b 0x21f408e83f5898e 0x20ec1a588c4823b) (w 0x23f4473890f0cd2 0x4744aa892112ae 0xb3c17a82e305ee 0x103a053c699014e))) (q (q (w 0x13840238be317de 0xf3c1b0804e823b 0x13143cf80c707a6 0x16ba1fcc4d5098e) (w 0x16c609784d9023a 0x10b45a78361102d 0x2c0c2778ac70f12 0x16245f18bef0bae)) (q (w 0x25d41fc86a91276 0x2a2a1fcc0a712da 0xa4404d8189090e 0x1dec3a7821d100e) (w 0x261c418882f1066 0x2741fc891905a6 0x157c14785b111b2 0x25d44b68a6d120e))))) (q (q (q (q (w 0x24ac431889b1186 0x29c34c8c7f0a0e 0xbd463f43f999ca 0x1f0c4ab45b185de) (w 0xfe4334c955129a 0x29e05385b1014e 0x13bc44e805b0c8d 0x1b2c1b4800d0022)) (q (w 0x18ec52586d90a72 0x13da1fcc0a7137a 0x2c0a3814b0e2a 0x39427b847509aa) (w 0xd14363879118fa 0x4fc35586cb06ce 0x33e2005c6dd025e 0x2c40f86af0bc6))) (q (q (w 0x29c09f83f9063e 0x2c32184028017 0x2e05386dd07f2 0x178c47e870911cd) (w 0x33e467285071022 0x2c17782f506ae 0x2e053892507f2 0x1b7400587a30805)) (q (w 0x1542005c0a707f2 0x2fd40cb8399047a 0xa240fb81f902e6 0xd5e16b8680814f) (w 0x1bc426f82f70d55 0x1aac171825287f3 0x134426386f107f2 0x174a005c00b025e)))) (q (q (q (w 0x1aaa097cce302ea 0x100e26f817585f2 0x7da29cc4e10d41 0x1d0c0784551953a) (w 0xa9c1db87768c77 0x1a345ab84a28c87 0x826104894c8947 0x2a323c5d90b11)) (q (w 0x2f14262400b8d2e 0x24ca340c4d5098e 0x25344ad89590c8e 0x1dc12b841a8d43) (w 0x20bc3ee87af139e 0xed435e89e91062 0x157c2c485e50bce 0x6ac63d40778c26))) (q (q (w 0x18544be42578c42 0x185c0d385808837 0x18861798b9e834f 0xe7a353c13d1429) (w 0x1cc215439f8876 0x1b462958c5e8857 0x218221dc43b0885 0xa3c66644438386)) (q (w 0x1d0e2be8a128e2b 0xdba0c5c2830315 0xa3c400436f8dd2 0xe862a783a08f13) (w 0x4aa0d3c56b034d 0x1bbc470412b8536 0x13e008804e8a9f 0xfba2b5c1451941)))))) (q (q (q (q (q (w 0x1ec36243ef86b6 0x1b1640d88e880f7 0x29a333c27d0ccd 0x179c04240a78de6) (w 0x1d0e32b8742810b 0x65a3cdc53710dd 0x6244e646c58d8a 0x1274519479f8bce)) (q (w 0x1f0e3fb872e8f47 0x17b2323c60d0c8d 0x6822f6c3670db2 0x1a12270c2f709c2) (w 0x2972254c68b0952 0x1b6637685a50942 0x29e17a80a70571 0x300a400c2f5163d))) (q (q (w 0xa545bd486182da 0x246243ec55f10df 0x10bc2ea489d99aa 0xc4e2178312918b) (w 0x7c2466c2330435 0x26e430448dd84c2 0x28c05b809291c3 0xe44090816491d3)) (q (w 0x287c16448ff872e 0x249622883c09247 0x662496c23f11c1 0x2984420894d8476) (w 0x26ce1b58bda92b3 0x14cc29b800f0f35 0x12fc42d8aaa8f37 0x1a8225fc5330a6e)))) (q (q (q (w 0x2bfc64e898b1972 0x102c22684a48d43 0x73459a44a5881a 0x273c11482470a12) (w 0x121c2af8489107a 0x12fa4c5c9eb146a 0x26cc3cd82e71366 0x32b427b44bf85ce)) (q (w 0x1abc2ee85708f37 0x21440648b229373 0x27a60638bf0937b 0x24ec4f5c69306ad) (w 0x236419a890711e2 0x284e146821e866b 0x10bc47b86330969 0x11062208314896b))) (q (q (w 0x7da380c70112bd 0x2e5213fc27f036e 0x23de05f82e91246 0x216c394842909dd) (w 0xb1425f89b31696 0x28a4063835910fe 0x174613442985c6 0x3a394cc99097f)) (q (w 0x13543408bb50cc2 0x1304548847c8cc3 0x22bc499447d95c2 0x20943ee8abb08fa) (w 0x216c4dc841f0926 0xe4c1408319181e 0x66c35086ef072e 0x1ca457f84f11642))))) (q (q (q (q (w 0x31c3308335058a 0x1a5c1718b951452 0x1a82214c42906b2 0xea41cb83b90dde) (w 0xc5c60784ed1642 0x96c1308603061e 0x130c1658a9d037a 0xb145ca84290a66)) (q (w 0xb8c51480c710fe 0xb2e34c83590d2e 0x157c2c4442994ea 0x3394283896d1276) (w 0x175423ec5d70c16 0x328c67d842f132e 0x19a4027835b042a 0x19861698ac48927))) (q (q (w 0xa34483891911b2 0x94a340c9071232 0x16ac0d084c7023a 0x29d417a82cb09aa) (w 0x11f4668411d8596 0x13c249835b0c06 0x94e29b85330cd2 0x7e450f8ca31161)) (q (w 0x12d426c804b03ee 0x94c15c82890b4e 0x14dc299869705ea 0x1ffc340447d823a) (w 0x141c4af897512da 0x5ec28f84c90786 0xe2c59781f10a72 0x180c1878317153a)))) (q (q (q (w 0x13c1ad827d042a 0x16ac59581a10cd2 0xbd4165847d09aa 0x47429b85330d2e) (w 0x124e5fa830e88fb 0x287c42d82610362 0x136402581f703f2 0x1a8415c82890b4e)) (q (w 0x5cc249453985ea 0x11c31081f71036 0xc5c0cb88dc8927 0x8ce4de81030466) (w 0x8cc10881b104d9 0x13c1ad827d0926 0x13542d581a10c96 0x14cc29b847d0a72))) (q (q (w 0x1a5c17a82cb023a 0x94c214411d8d32 0x284c40441a18d2e 0x203440c88150ffa) (w 0xd6c00641b18f76 0x8ce29b85331946 0x6c642884d90361 0x94e007835b0e0d)) (q (w 0x12d411986990362 0x68453a85330a6e 0x81a0d0c11d0596 0x6645b4426d935e) (w 0xd6c4ac8603046a 0x85c6328699009e 0x131c1e983cf04da 0x214211ac4d5098a))))))) (q (q (q (q (q (q (w 0x174c54284511936 0x2a7402e84270332 0xd6c10a86031932 0x14dc1198699009e) (w 0x1a5c08e82350a66 0x214211ac1a109aa 0x14dc25a823304a6 0x8d427083f50a66)) (q (w 0x68616581a109aa 0x2462119c03b0ee1 0x25d447889670be2 0x1a64104850712be) (w 0x47434b81a1027e 0x164304411d8596 0x27415541a180b6 0x24ec66180768413))) (q (q (w 0x257c4ba892b12da 0x231203bc6690a0e 0xb140de826104d2 0x1a8403b836110fe) (w 0x14dc29985b1009e 0x4fc34b811d0016 0x12a4025855080ef 0xae414485a709b2)) (q (w 0x12340dec6ef05ea 0x2c29b853300ee 0x1de34c8697023a 0x124252869f11fd) (w 0xb1426181b704b6 0x135447b8361058e 0xa5c04281ea836f 0x157c04e82d30136)))) (q (q (q (w 0x230c44d896d11b2 0x1292042c8631256 0x21451780470786 0x1dec55d850712da) (w 0x20c441787dd0f92 0x272c3348911113a 0x141c4ba408598fe 0x16ac6728669010a)) (q (w 0x16c402781b718fe 0x1a6409f86970a26 0xae4246408589aa 0x1a6403b84d5010a) (w 0x2c29985370d2e 0x1f040054077823a 0x1de03b80858a6a 0x26e03780710625))) (q (q (w 0x4044d78d0300d1 0xa345ba409b8136 0x6de11e8196823b 0x12a11ac79d0d7d) (w 0x1bb42d380a70806 0x94e293809a814f 0x12541e683a5196d 0x82c13d8cfb009e)) (q (w 0x100a027c81b00be 0x13a105c6ed0b4e 0x40407d864b0c02 0x13c44d78729061e) (w 0x404278404f981e 0xb2e29085ae84db 0x19bc5f8835b009d 0x1bc41658bb50a9e))))) (q (q (q (q (w 0x148426884c704da 0x13e34c869700ee 0x1dc02785210015 0x11e42c9400b810a) (w 0x11c42c7404f8b22 0x2a742c7408588ea 0x2b9449a42cb8b26 0x5dc68885948627)) (q (w 0x2e4a0bbc591037e 0x190400743a59882 0x168459943cd90ae 0x163c134865087eb) (w 0xec1d244038b26 0x236a1d2c011001e 0x24f448488f306ae 0x4400782328853))) (q (q (w 0x26bc04d805708fb 0x124e17a81f6891b 0xbd40dc827d03e1 0xf6e1ed8982894b) (w 0x8ca25ac69f0721 0x13bc58185c510ae 0x12364d7800b091a 0x310c26286a30805)) (q (w 0x14e600589af091a 0xc4e4a7831312c5 0x209c3d787f71826 0xf0c35489b9104a) (w 0x275c4e2860b193a 0xc6419581990d8a 0x342c10881bf061e 0x14e427881011952)))) (q (q (q (w 0x2c34b8699091a 0x2f8c416858e891b 0xb8c16286a30382 0x131426684d90192) (w 0x26bc246807107be 0xe9c01d40c98016 0x13bc27881010596 0xe401d8592891b)) (q (w 0x2c2cc848c8077 0x9b40074539935e 0x295429c855194ee 0x32600580c90b32) (w 0x194229cc2670b2d 0x26fc2c8459584d6 0x8ca2d7c2cb143e 0x32a427881031606))) (q (q (w 0x324005835d06b6 0x16c41ae8c928b63 0x18fc4e445b18192 0x13dc1ef8cac8c07) (w 0x1312304c00b010a 0x182435184ef08e2 0x16c606483590b62 0x16ba301c42d0c05)) (q (w 0x2c2cc864b86ba 0x166452a85b10192 0x20fa064c00b0b62 0xec21780110c82) (w 0xd7412945b1935e 0x1a5c00584bf0b62 0x10bc41f42538192 0x161c60f45b1909a)))))) (q (q (q (q (q (w 0x1a5c25f89af0b62 0x94e00582530192 0x192c04dc09b0799 0x15a1e6c00b04a6) (w 0x5040078d0b047a 0x309c34f86a30aae 0x2c12983cd0136 0x26bc246409b8192)) (q (w 0x32a21e6c00b04a7 0x342451c827b04da 0x168434c89af032a 0x26c00583cd0c02) (w 0xfec02541958d2e 0x66417a81f70d56 0xc3c11d86f107f2 0x100c2d7817704be))) (q (q (w 0x6fc1088d0b0d32 0x5de2788101001e 0x6660cc823b07dd 0x5dc2d0869f0d4a) (w 0x13c4080800f1a16 0x32404d800b0d32 0x1664129409b832a 0x16642a8800b0136)) (q (w 0x12204dc00b0136 0x1bc426d840d1002 0xf7c60f417787f2 0x324005809b032b) (w 0x23b41ab89368137 0x9942c840c991aa 0x96c2c8421184c2 0x3401d425384be)))) (q (q (q (w 0xc5a01dc52710aa 0x30b41654261919a 0x9b662182ca84cb 0x110213dc5950a71) (w 0x8542ea84ed125a 0x163a1e6c0570c82 0x1da21fdc47708f6 0x1da413644038422)) (q (w 0xfec2d78ca90422 0x114a136c00b0136 0xfc41de8521094e 0x18044a682f503ee) (w 0xc5c18784ed181e 0x9b400b8d0b037e 0x84412982cb0d32 0x26c1fd85af1952))) (q (q (w 0x108c01341bf8016 0xd6c24083a909da 0x9b62408768804f 0x9a1f8c5210135) (w 0x541ed80111886 0x9b613d826c804f 0x278c1898aad0ab5 0x209440f864f0f5e)) (q (w 0x11041e183191372 0x40c2998ca904da 0x327435480271a12 0x168404d851307e2) (w 0x180400c8c950b3e 0x660058699037e 0x14cc65481991a15 0x1a6400c869f0d4a))))) (q (q (q (q (w 0x2c0df85a10136 0xf3400740198d2e 0xf7425e8ca310a2 0x9e1fd85af0596) (w 0xd64171830b0969 0x7142ea823911c2 0x11cc23d8b530ff6 0x1a5c1e685a11a1e)) (q (w 0xaec28388168333 0x148401383cd0332 0x2c04d80190d2e 0x9c301800e804f) (w 0x1a5c04d800b079a 0x8bc10d40198032 0x26c29b8018804f 0x2cec2a682848033))) (q (q (w 0x66631b828114d6 0xfec0cc800f0075 0x99420181b08077 0x6f41ee85af0d32) (w 0x12f435582e307ae 0x26c1fd82cb0076 0x2c00c85990dde 0x66653b800e8077)) (q (w 0x642cc83fb0076 0x98200cc00b0136 0x14dc00c403b80de 0x14d43e040198136) (w 0x19042ea409b8032 0x6ec1738c3a8363 0x6fe32089f0837b 0x71636e853b1321)))) (q (q (q (w 0x8e61b385350d95 0x10cc278805b1215 0x17744b8426589de 0x56c573426d92ca) (w 0xa16669892084f7 0x902185c3670c91 0x776141838f03ba 0x13c2120c3df0b1d)) (q (w 0x337c1cb40ff81fe 0x122457643138726 0x3d44258bcc879b 0x2c0c27784f1084e) (w 0xfc62f1886487b7 0x1b32201c2d1122d 0x249a246c3670c8a 0x12d64b68903063e))) (q (q (w 0x16c21180690209 0x12fe1798b62820b 0xeda276c5a31071 0x4841a145398ac2) (w 0xe5c6078339047e 0x16840df41218722 0x10265f484088687 0x14ee29a836715d5)) (q (w 0xafa185c5350615 0xf0c57242bf879e 0xafe00a82be8a9b 0x2a29dc53b1955) (w 0x24e2185c53b0616 0x6d4027453b876a 0x156e0d58b188aa3 0x161e31081730391)))))))) (q (q (q (q (q (q (q (w 0x22ea2adc6170ab5 0x3423e43218642 0x16560a384f088fb 0x2baa2d8c0bd1335) (w 0x14d41858c6d0b2a 0x180c09b8ae28c07 0x141c4b846038a6a 0x10ca301c9530c06)) (q (w 0x13c4277800d020a 0x14d45138011001e 0x180c04d800b0616 0x180c0e286030dba) (w 0x180c29a800b15e6 0x8e40e2c6e3020b 0x165409b847c8473 0x14940e28b470d8e))) (q (q (w 0x1a12082c239020a 0x294a09bc5f710f6 0x2d9447d41c58c1e 0x8943ac4239923e) (w 0x3272112c169048e 0x1aac37882478d2e 0x2f423e430b85ea 0x2e45e3447d898e)) (q (w 0x14d6255894a8a4b 0x165619c8c5700bd 0x1034205815f089a 0x17de179804716a2) (w 0x9f40fb8a1f071d 0x722301c07300de 0x180c0fb838f0586 0x6e413e81f68c07)))) (q (q (q (w 0xce43aa805e8c8b 0x1034205844d0c93 0x1a45a883d1014a 0x135c05b814b02b6) (w 0x168c17980471842 0x10342378a24816f 0x191405b8bf107aa 0x135c17980470b46)) (q (w 0x17c1418602816f 0x52e04683b90672 0x296c00783d31749 0x102a226c017031e) (w 0x1134046814b079e 0xbcc02380a501aa 0x8ca0a5c0b709ae 0x63c05c83cf0986))) (q (q (w 0x135c2fb827d0c42 0x8cc1e98bf08467 0x2f426b814b0bee 0xd608280348297) (w 0x2fc4119cbbd140d 0x234205c18f0eca 0x2d4405286490772 0x16a426b82f3008e)) (q (w 0x52c2d580b7017a 0x11360c5805e811b 0xee401b818f0ec9 0x57c1198bf10b2a) (w 0xbcc023808d01aa 0x52c2d585a909ae 0x23605e80b9016e 0xf4c203846d1769))))) (q (q (q (q (w 0xdc0c7876517e2 0x29406a86488467 0x57c2ca45f785e6 0x135c17985f716a2) (w 0x8cc1e7840718b2 0x135c1798047011a 0x10d2046c0bd0172 0x325c1d4844708d2)) (q (w 0xbcc0528b9c8467 0x62c65981c8886b 0xee419c805f0326 0x5c1e78233080e) (w 0x52c2d58035008e 0x135c21a80bf016e 0x64c20580368327 0x16a417980470c02))) (q (q (w 0x16ac05b80bd0172 0x64e04684d70296 0x8ce1b38bbd17e1 0x17c01b83b916bd) (w 0xca418a820f042e 0x102e5f8837507a6 0xdc1dc842514a1 0x7bc0c5818f00be)) (q (w 0x8cc205827d04ce 0x41c05f82f3008e 0x16ac01a84d7086a 0x2f405c80b70296) (w 0x23634d808d0326 0x2de0c78765001d 0x2dc5e1808d0991 0x11c17980df0146)))) (q (q (q (w 0x52e04684bf02b6 0x168c2d5853d140d 0x11c0a58b6f0b52 0x23452b414b8d36) (w 0xf3c10341938296 0x52c0c980b70996 0x37c25f80a302b6 0x23604682f3008e)) (q (w 0xbcc023858703ed 0x23626b808c816f 0x316c31081b5032d 0x11c046828905e6) (w 0x77426b877e8297 0x52c11e82310476 0x316c310885b02b6 0x11c17986450512))) (q (q (w 0x64e04284328297 0x287a0dec5a10379 0xb24163852d0a52 0x13e44aa41dd9732) (w 0x81e3bc894903ef 0x8c61e283c712fd 0x23cc10587d511b5 0x273c4a581870956)) (q (w 0x1f742be855f0016 0x1a5c4ba42338f92 0x12ea1dcc5e304cf 0x15942b18189132a) (w 0x178c2b9857b0d1e 0x25bc34b89750a1e 0x1f74463889f10ce 0xf3e1f189890f92)))))) (q (q (q (q (q (w 0xfe40c38a490851 0x2584053859911e6 0x262414d87dd0466 0x8ce12383cf07c6) (w 0x25ca1e7c5e51651 0x94c53542338466 0x102e1da893a84a7 0x10ce4a485dd1285)) (q (w 0x1f9221ac1ff0601 0x136c400451b8a36 0x187c2df45638de2 0x2e5c2c94415882a) (w 0x122450c82728b0f 0x53426445f7876a 0x167c26283fb0596 0x187e26a860387ae))) (q (q (w 0x1886261814d0595 0x2f405c8199006d 0x1641078326806f 0xc9e2d389f28173) (w 0x44006800f10a1 0x3600683a4801f 0x3400584f91169 0x1a8c00784d10576)) (q (w 0x16a458d400d801e 0x34636400f8512 0xaee26b84be8023 0x16121d2c9fd0199) (w 0x118e51d862708c6 0x2f64006c8a70019 0x422c2c6dd160a 0x1bc4355437386e6)))) (q (q (q (w 0x1bec07783048c8b 0xbcc50646498eda 0x16642d080428c97 0xc454088788c9f) (w 0x14f40084669805e 0x66c50b453f8a7e 0x27ea337c60b0b26 0x1a0600b805d08a2)) (q (w 0x28c234fc22f0105 0x10b463546a187aa 0x1bac42483928d4b 0x8e427d82848d7f) (w 0x1c2664239992a 0x18dc31a8010800f 0x1b1627f8946850b 0x1b3617b84d90d55))) (q (q (w 0xa3456289e500e9 0x1c1e04e818705a2 0x242421482d709cd 0xe52273c8f311b6) (w 0x1a0a394cc0f06ba 0x17323acc5f5093e 0x17d43438765888e 0x310c1d447698c5a)) (q (w 0x1b403580108ee3 0xa240f8406980d2 0x183c4b5406b8b3a 0x1dc63b8806880db) (w 0x133426383d709c5 0x76c52185908f3b 0x16ba3d7c3990726 0x19423ddc14106fa))))) (q (q (q (q (w 0x9f40ed8591009e 0x13e3d787bb0722 0x6e40f0827b0021 0x1ebe1ae801084f7) (w 0x1dc2131c9db04c6 0x51c47447718ece 0x98c0d880108f77 0x163c0ef859684c7)) (q (w 0x17541868c5283bf 0x1dc43dd82630c7e 0xc361758767071e 0x164c06d84c101c5) (w 0xc340f481db03ce 0xac4232808d124a 0x1a6c0d085950896 0x149404941db85d6))) (q (q (w 0x1bd408281091886 0xd0c0d882150722 0x98c320827d0372 0xf7c3b382eb0022) (w 0x6842ca844b08ca 0x56c0b182eb0d36 0x1904008409383b6 0x24c0ef81098c7e)) (q (w 0xbac15881db02b6 0x1a40da81788127 0x171c05182af0752 0x24c04689250b8a) (w 0xe6426986f48343 0x443bf815b06d2 0x6e40f081e504f6 0x6842c785970b42)))) (q (q (q (w 0xe20d0c69b05d6 0x18fc2cb81b5163a 0x28c04689250342 0x1b144b840398126) (w 0xe61ee80388343 0x172410b8cc90341 0x1a640da818f02f2 0x24c051803900d2)) (q (w 0x13fc4a240398d36 0xb2a0bcc96d0127 0x183c469418f87f6 0x188426241a191b6) (w 0x131429481b18992 0x420efc3dd03b7 0x74a0f0c36906ce 0x85c18a41d38de6))) (q (q (w 0x79e146866083cb 0x2d720f4c14f0021 0x16f45b942638c7e 0x1e0c4d4427b852a) (w 0xabe168828d0fd2 0xc3630a8c910cb5 0xc5631886330021 0x20a225c5310021)) (q (w 0x20e1c9839904ba 0xdfa12ec52f0895 0x161c2c7444b867a 0x58c26e855c88cb) (w 0xa8e15184ba8983 0x1572292c28118b9 0x1bcc1cc452f89a6 0xda4008453182c6))))))) (q (q (q (q (q (w 0x147421d43698d96 0x80c3b787a100ce 0x1b74596446188c2 0x16f623d81b08b0f) (w 0x13542cf83d717be 0x171e1a58ca48b8b 0x15602a825d0175 0x220c02a838106e5)) (q (w 0x23ec38388ce8b93 0x24342eac92f11ca 0x56c18a8aa88c2b 0x12ac47246218712) (w 0x19864f28ac48c67 0x1d42362c34b04f5 0x314444a4767851e 0x19440388ae88ee3))) (q (q (w 0x6d44eb47718ee2 0x24341bb88e48f07 0x233c4a0892f11f6 0x14f629e85ca86ef) (w 0x24ec483835711e1 0x57429685568b97 0x172e2e588d88f43 0x1b1a3ddc35711cd)) (q (w 0xf742c747c18a56 0x24f42fb88f28fab 0x25a44b7895711b6 0x97c02584928bef) (w 0x15440da85910ca2 0xf5c082800b0b42 0x97e0058069138a 0xfd42c981bb0ee1)))) (q (q (q (w 0x5c2d08c430faa 0x97e005825f020a 0x1e6a027cbf5009d 0x14dc07f4085810a) (w 0x30b41fd808481ff 0x6f400980ff0022 0x9f412f800b0b42 0x3fe65684f0810b)) (q (w 0x2c29983df186a 0x13c0fc43f584be 0x1bc42b1804b037a 0xe3a027c2f50b42) (w 0x2ac60e85af02ca 0x16845fa819700b2 0xbd400986990016 0x4429b8bde80b3))) (q (q (w 0x1640fc84a50096 0xbd4042804f07ea 0x2c2d081050032 0x13e12f80130d32) (w 0xc9c29b858d01fd 0x295402580110952 0xae42d084d109aa 0x14040de82890dde)) (q (w 0x2892027c04f0016 0x28145b240598b8a 0x216450882f19de 0x131c30483dd04c9) (w 0x1aa40428513098a 0xae40de8c9500b2 0xfe426c830b027e 0x168408280190d2e))))) (q (q (q (w 0x992027c04f0016 0x14840ef8a1b032a 0x136405e801a810b 0x65c02e84a28037) (w 0x288c2bd40ab836e 0x65634b8cf881ff 0xd0c00841978a86 0x2c00d804f0d4a)) (q (w 0x310c2618b0c8037 0x63c1618c2a836f 0x97e61883630b26 0xf7c5cc814f11ed) (w 0x6da132c4d912ee 0x2e644bb826510fe 0x28920dbc2e909b2 0x9962cf83d70cde))) (w 0x254200cc0190125 0x65e2d0819707f2 0x25bc679801912d9 0x6634c81970d2e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725355524),(3,8301926641564237709462),(4,32644797429122588878479401),(5,16711991515),(6,1153061709051183278),(7,1085498367181136041),(8,13825851550),(12,9372067517708566208624),(13,136903895883929),(18,3025594821651047194644),(19,1053939631262097570),(20,17114603703),(21,8892407134146174632096),(26,136355080093915),(27,72846340961476385648615575),(28,594282856382804848253833912473),(29,8633932013240480686234),(32,145138219417609),(33,1080956278068961333),(34,145140367032329),(36,11275534473),(37,13423018121),(38,13423149193),(39,136904902926505),(40,15089778950057228369924),(41,6815701749346197538292087801585689),(42,1148557009375469758),(43,1062978720179380399),(44,136904768807113),(47,13691617436),(50,1878059875398467634),(51,14942214005766452543494),(52,13020446866),(53,8892371076208338976932),(54,1117024657506951275),(58,13134410574043881480212),(59,136904634532059),(60,129758144454851),(61,33852800861986789043453958),(62,14462675240287337824262),(63,8634112177563251892320),(64,139104127639741),(65,77380107739269544325480608),(66,616564870284896538131395444922),(68,1270064574820999191),(70,110513066680473),(71,10403119253),(73,131956026089584),(75,9777116656828877504516),(77,16711901371),(83,9187564039926034366633),(84,98966516703378),(85,5192893615759725761635405052289186),(89,1252017190694215698),(90,572019282264440900),(91,574473698879455158262861996185),(92,1139541563380555949),(93,1148557009375445182),(96,1711436585461309493),(97,106663500832919),(100,72542928631195542101835829),(102,1144037462735388731),(104,84626873656075871471214600),(105,84627500836372126210662420),(116,576943232097481940411245297800),(127,563009331613106212),(130,2089179),(132,131407411994782),(137,1765453939715137602),(138,623991299749885082857206480954),(140,106663500783767),(141,927843789497966747),(142,1387141674270367769),(143,1153025970560802971),(144,77380550681814691420242096),(148,1603343594918682665),(149,1080933733517140009),(150,210015244001311),(151,1062978718233215141),(152,118479416146543790858043398),(155,9445818464107142906029),(156,115463853326510728799469599),(159,2039860),(161,1153044112771252383),(165,72846340961476386118508697),(169,1085491219751608480),(170,1369155862660481064),(171,1297089471455674396),(172,77380144848943669944123561),(178,1008894837821505688),(183,1342132618984276011),(184,93997598262078939068661795),(186,9445854489604351402137),(187,9187523507529925075142),(188,138554573013104),(190,1342130966160039973),(193,626472622171467996877031989307),(194,1612349146650714147),(197,815246651652620424),(198,71335294173751263377039523),(199,1044962122109862046),(200,71335294173754012357468323),(201,8634121188616904990914),(202,136905305620592),(204,8892375605648972603550),(208,9371999915327724838936),(209,1612358492499599401),(211,1612350795918204963),(214,10847144907794660253730),(215,10847144912193109418018),(216,1044962121640165574),(219,136904701304985),(222,136904701305001),(223,1058473471284469929),(226,1630372891680661578),(227,1035923583082487970),(228,1035927981531652258),(231,1769960285570908164),(233,1085491220154286237),(234,1333096279584350215),(235,42540184240299690497366575717697265689),(236,4685936919366223913033),(237,1044962122244227270),(238,8302007711856162185366),(239,1044962122244227267),(240,17114448063),(241,74962256325246107747139769),(242,1058449279075770522),(243,1387138925356941337),(244,122609372487854),(245,881445952768588336074682662918),(246,138554169589859),(251,138553498501211),(254,1085496718383702182),(259,16913268954),(260,11363464594523139899417),(261,1121528813467279513),(264,127558852403371),(265,8781713157804248031390),(270,15385025941027131113508),(271,3578997142212864974873),(273,100617059377302),(274,459394102711345189),(275,8560329686730864517286),(276,1657386792661942317),(280,17115291237433247915540746219387142148),(281,1896155089556021301),(282,4686036004055584063548),(284,7707939643711617854788926981963901),(288,130857454854351),(291,139654688669822),(292,1720444884227596335),(293,1076464777096978586),(296,69827377897575),(297,9445818460808339390639),(298,1769969080590188548),(299,1612347497383387183),(302,140202833862830),(303,127558852534455),(304,8633932013241286017178),(305,129208120107174),(306,616563962446365230607137955890),(307,139654687867004),(310,138555110015085),(313,195720653922377),(314,1369121227842879528),(315,1369155862660497452),(316,1139534415682797725),(317,29621708125842119395303462),(319,72846340749794557503545480),(322,132507192058014),(325,1080978823360118984),(328,1387139475112747028),(331,229254751510547),(332,1022656044101540738214270124036),(335,229253677752355),(337,12544155302679160463397),(343,3984960624771434192937),(347,208915598319661),(348,136905372663977),(349,905316444572688534),(351,999909631282561182),(357,1044962120969011358),(366,2974053),(386,6369414459848786694579663816376346),(388,13171889559833364226146),(389,9372067513309513195646),(390,111234383782268798545707087),(393,633901469451350941093829279900),(394,132507192090782),(397,819738698890780713),(400,117279824591127128993562628),(403,1121528809709158536),(408,1008908583192756275),(409,112162871140533),(410,76170591677885552681746556),(412,13691756725),(413,873802793664045225),(417,1121525515335098537),(419,118477608298068373619736582),(422,1039908020416364322709259640882),(423,1720444883153936415),(426,193137688850243785514731831302),(427,369335305175900185),(436,1153061707239243950),(439,139104396075227),(441,1148531167496429742),(443,4665494011150019029622314930749476),(446,1144028117624897718),(447,139104060448956),(448,1153061708514123951),(462,1720444883825385534),(463,1486237360290619461),(464,8892389113150460780705),(466,76775054542658520262819899),(472,11363464594523139940377),(473,20855925909872747059740678),(475,1860040527677186101),(476,1144051203006406765),(477,9445818436616130519200),(478,13423386818),(479,13691822274),(480,13691846853),(484,1468216364308684866),(485,1468229558850871362),(486,13577366650333441040457),(487,14315182367881767813124),(493,8892402629446834282655),(496,1035941177416278210),(498,7748194934382456952470509958856710),(499,104465886994601),(500,1121528813467541688),(501,33249260510078235318992904),(503,1153024871250722991),(504,4612194959274101088282),(505,122059818082454),(507,195720318345284),(508,136904768757913),(509,127558852796623),(510,136350716567589),(512,4868238872977289136348878684438548),(513,1116992766971650089),(516,72544109475045882166034568),(517,138551887888453),(522,109411771653785653128945743),(525,970579147049783329211019296774),(526,8781650092016235233475),(532,76774169053898738519490642),(533,932356736383549611),(537,1135035763588440154),(538,94904624722236330264117295),(540,14315177857138872139851),(541,1486240109874995269),(543,7343049350197241128486661276581930),(544,103366643802266),(545,1040440927611838622),(549,139104060448949),(550,7527086826525925015688),(557,38387564223372725196677199),(558,210015244394575),(560,172879228499638258845803380607088704225286),(561,14094924830806597296166),(562,8560329690579020873890),(563,1720444884026318895),(574,999917878357901465),(576,127006881996971),(579,1657386792662081613),(581,486442641329258546),(582,1153061708111790255),(595,1080987069898670280),(602,9298239979326844829757),(604,972878135564640404),(607,7969898756287098986646),(608,1153045213625262233),(624,136905372541081),(627,762647838368848148076380012580),(630,8781690621113876734121),(633,9445818463005819003055),(640,132506654728361),(653,4612172440176251281444),(655,100065961246871),(658,9445818434416838828192),(663,1153045213624926361),(664,8892344056810604724377),(666,139652607492179),(668,1860045475479511093),(669,16644636741),(670,140754603090127),(671,17114587310),(675,14698537114),(676,127008492822678),(677,17114603710),(678,1477290086768582729),(679,1121528813467713737),(685,1612350795918270511),(689,136904298799273),(693,534846318811117921241675260040),(694,231454378844210),(696,138554170409066),(705,196819494387719),(706,17114800363),(707,140204444598459),(708,4169459615997574783049),(709,77380107905920324871979168),(714,7527100343922078220436),(726,1116991667460038697),(727,1044962120968954014),(728,122059280867481),(733,13245203628476823126052),(734,8818588629355275681990),(739,115457101728133599696740407),(740,9445881522748665897143),(741,76169706144091423932121170),(746,65893836677367075946840119),(749,13577366650333441122352),(756,24785488329540690105483284),(758,140204444623023),(760,4685954936510895005737),(763,628946084140235200174276935806),(767,139104396091548),(768,138554573168874),(769,136904701575369),(778,65893836686380873345597530),(783,16711999689),(784,626470506366955863571967516825),(789,111232391533909935881830440),(793,119858042396712),(796,1474612),(797,14351972229807048187922),(801,242661032893111665791353634836),(802,1121523865665339576),(803,4169446102449913602121),(804,4382523843778236952872167506971780680318500868),(805,9445818437714434064537),(806,195720250826797),(807,9187528014422650347573),(812,136905304801392),(816,13171227499348166475801),(818,1603407919570575428),(819,9445872499602868265129),(820,1396215943801511943),(826,68726657818669),(829,8892398120349648748704),(831,123709957939398),(832,8670893063630996660410),(840,107605761446326966176481300),(842,237501088940082),(847,1080961229026320552),(848,1085498367583838409),(850,15772377295),(851,119857573224594),(863,9335065923376129704096),(864,4685968447312394436646),(866,38387010703930532164984870),(870,140754200363161),(871,140203907596463),(872,123710024827006),(876,9187564045975026213039),(877,17114800353),(891,14351864145614343290884),(892,1603350194404778057),(893,14499438098204019703812),(894,132507124949193),(895,14647012050793696116740),(896,13135216814039457407012),(897,14794631044877875544068),(898,15089787958356128956422),(899,328793012924915737),(900,37782916823580283876319273),(901,3481897),(902,3514709),(903,3547433),(904,227055728476210),(906,11585118260682169860122),(907,1711436585461260333),(908,3318025),(909,14315015698961427202052),(910,945879890288338208386951086135),(911,14610163604140780027908),(912,170849024859902946555495235588),(913,14942204997467551956996),(914,124825206662251983023669283),(915,14351918195407746891782),(916,9445651802879423676575),(917,14610172612439680614406),(918,130869835760325128897200163),(919,233103042428978),(920,7010609525906390458528),(922,3252503),(923,1117021365884412015),(924,2547993),(926,3449113),(927,3514649),(928,3547417),(929,1144042955796766823),(930,3219739),(932,127008694321353),(934,13208364209366475989071),(935,231453774987314),(936,235302065684530),(937,3547451),(938,7010609525906256240800),(939,1541591888941272553707278082113540),(940,77380144857965714686615757),(942,127006143865001),(943,55617229322867031479206024),(944,138665908974841367788668502024),(946,1071986469458550989),(947,1927594522087743541),(948,8892389116999288594608),(949,3186987),(950,3219755),(956,15034171517),(957,3449141),(959,7969853728537095381128),(960,3547445),(961,127007083274403),(963,3449143),(964,4612172439626495467540),(965,3547447),(968,3383611),(969,3416379),(972,229254751731762),(974,9150625515234061910166),(975,1603343596663513133),(976,140752589619359),(977,77380587593332631518388400),(978,3187015),(983,113262516986030),(984,3481929),(985,3514697),(987,3187019),(989,67706044436818649296576537),(992,140754603065569),(993,199567937781810),(995,3416405),(996,3449173),(998,9187491959788853690504),(1000,12101392913613734617113),(1001,1121524415823413385),(1002,130857454854339),(1003,4685896365526550503446),(1005,3416421),(1006,3449189),(1007,196268329041940),(1012,1603340847884443689),(1013,1720444884227678255),(1016,3383659),(1017,3416427),(1019,3481963),(1027,3481969),(1029,1860040527677153333),(1031,13355951675504417628234),(1032,123157517148214),(1033,13356357002219727183975),(1038,139100771770522),(1040,123707340300424),(1041,126457461932231),(1044,1085491220154286233),(1045,38387564232380472663433271),(1050,11363433067675876884505),(1053,11363757331797856657449),(1054,13577312605487772540976),(1056,1062978717293699247),(1057,93696436745360302324047897),(1058,139104127639708),(1059,117572721930475793989894150),(1060,16980213949),(1061,132507057873052),(1065,1144051209583525947),(1068,8892402629444485013660),(1070,9445746379021354344601),(1072,93696436758871100736430102),(1074,4612172441275964235802),(1076,1085491219751575712),(1077,1751954682080706564),(1079,4685914399168258334775),(1081,9335137998565172445353),(1083,4612194957624632320041),(1086,4685936917166395187255),(1091,1720444882952609847),(1093,131957099831405),(1095,195720318378052),(1096,122060287697055),(1100,99141657449598617896943640),(1108,140754603008175),(1109,8892402629997261234345),(1116,4685981958111276548134),(1118,8301890620464873996441),(1120,508967238213836873),(1137,77380107905923623406887065),(1148,72845197051658138817970329),(1152,104465886920761),(1157,102265051635863),(1161,1053962167961600097),(1166,29621376075438294430982169),(1211,118760544854169),(1212,113262516879511),(1213,8892344065607100440745),(1214,14462598659850004201478),(1215,1582191371073917402547305542893572),(1216,2089281327771555914135819929124868),(1218,127008492945609),(1219,1720444884026351671),(1220,139651399532613),(1221,911231467481445197571032686631),(1222,140204712976559),(1223,3383607),(1224,140754602934431),(1225,1603350193397932105),(1228,1387141124380196893),(1230,14499483139698522718212),(1231,1582216129875072045039775274549252),(1232,126456052408487),(1233,110514207400086),(1234,1612398075589779559),(1235,441402795825184788),(1237,3481957),(1238,486442641933279282),(1240,3481959),(1242,272379151208766884959312298022),(1243,1148557009375445199),(1244,14020660531783250452540),(1245,1612358492768493606),(1248,563010433741979690),(1249,1630371791967707210),(1250,1121523314097201315),(1251,1630365194897940522),(1254,195720318345252),(1255,195719647010852),(1256,3383655),(1257,255045269358160792482652389396),(1258,17114603679),(1260,4685954936513512489010),(1262,11400367093718708535338),(1263,195719982514212),(1264,13208364209366475857993),(1265,3383679),(1267,3137865),(1268,113261980008599),(1269,328791913279070233),(1270,1603343596931948585),(1271,235850747641876),(1274,1058467972921188506),(1275,9445818436615727816864),(1276,120409812099222),(1277,8707921659766498492578),(1278,104465887043734),(1279,125736254805352517990801458),(1280,140204444598462),(1281,1040432681274646678),(1282,3416445),(1283,1144052860462170342),(1284,131955422748872),(1285,169881123831858),(1287,169883070087230),(1288,210563859537958),(1291,38387453335714659312222246),(1293,123709756735638),(1294,3416373),(1295,113262516822174),(1296,104466155479210),(1298,130857454854345),(1299,1153061707843354831),(1300,102816686727318),(1301,1612358493171146790),(1302,196819964190790),(1303,1612358493171146822),(1309,1720444883556876367),(1310,139100973129898),(1311,14647124667723489001476),(1312,309514631529470910843974991898),(1314,495455339551465542),(1315,1878060973500547109),(1318,855787295844130979),(1319,101167351906343),(1322,132506722296015),(1324,1013428677307342998),(1327,1153058409375604920),(1329,136904768757944),(1330,8781695141206379839646),(1332,1153024870512320663),(1334,9372081028500267327591),(1335,8892375605650046607528),(1336,140754602934471),(1337,12282224793),(1340,70126220762173494508462216),(1342,1663173),(1343,11363464596172608782361),(1344,11437233557519181594646),(1347,208915598762044),(1351,1603340847549096009),(1354,2089281327771039405301756061679620),(1355,13577312605488510935113),(1356,16644833498),(1357,139104396083387),(1358,131405465313438),(1359,486442641329111076),(1360,486442641329299476),(1361,9445818464107210014889),(1362,1044962120432017571),(1363,1071983718196240547),(1364,9335137999664952508592),(1366,1720444884228071518),(1367,57430913249739798144680103),(1369,1603338096756564009),(1370,1612349146650828835),(1371,8892393622246505341086),(1373,3449191),(1376,1040435979876753583),(1378,11363446580124630417433),(1382,1053954476615459010),(1383,9445854466512392683680),(1386,195721459228708),(1388,1071984270166532259),(1389,102266125508775),(1390,4685981958111276613694),(1391,4685981958111276711986),(1394,1477242806694649926),(1398,1657393389933281360),(1399,140204444598494),(1400,3984938117769621577753),(1402,1148557009912447198),(1404,37783101133395034013868073),(1405,8892393622247377756318),(1406,32644797429120939409686569),(1407,15705358435),(1410,140754603040943),(1411,140754603090095),(1412,1720444884227645487),(1413,486447589735604274),(1415,11585127268431583174682),(1416,127006345191593),(1417,837759151493054619),(1418,70124486750212318741995656),(1419,4612194985665668546608),(1420,196819964190758),(1424,123156108107928),(1426,1058450378654703779),(1429,1153058407294894249),(1431,12080865429),(1432,1058450378654703791),(1434,188181697009966716149051817988),(1435,9445746380121671336093),(1436,4612194985665668710460),(1438,1711436585461702716),(1439,11544002637),(1440,1387141124581662749),(1441,98966986522773),(1442,1720444883153903647),(1444,11585118262331840045098),(1445,855785096552456355),(1446,9445818456959444689056),(1448,65289410679062857581273236),(1449,1062978720179642575),(1450,1071986469458370723),(1451,9445818463007429746864),(1452,9445818460807802511536),(1453,9445579743636118282393),(1458,1711436585125765173),(1459,1071983718196175011),(1462,1720444883556900943),(1464,136354476015741),(1465,11437260581316170539046),(1467,4058747612061388652585),(1468,11437553315291949621286),(1471,1878054926186668085),(1473,15121510078609214046209153087049875460),(1474,21103076649220553042591711637287256068),(1475,1008921229187940551),(1477,12214829110),(1479,15121652085187000624538223610226065412),(1480,13208440772759499759657),(1484,122060287697049),(1486,65289410679062857379946644),(1488,756688303839051797),(1489,104465886945433),(1491,1751945887061426180),(1492,13356357000570459742306),(1493,180324806475784),(1494,12752183449),(1495,927842690590482582),(1496,16980328538),(1497,14093884491596093153335),(1498,122060287893705),(1499,195718640074773),(1501,1769967982823473156),(1504,1085496718383702214),(1508,12101424440460393652249),(1511,9187523498183606435976),(1512,93694038668630720082337819),(1513,195720318099492),(1514,9445854466512728096921),(1516,140754603040975),(1518,4169446102448839639090),(1520,16644915299),(1522,9372026982009962094644),(1524,131956429430987),(1526,31132533349958230368206889),(1529,99140772681492845214572614),(1530,103915929772194),(1531,123159329726664),(1534,255040736181485135105280311300),(1536,1873567271356948535),(1537,11437553315291882373142),(1538,208915598368813),(1539,11437553315291949621270),(1540,130857723322411),(1542,1071984270166974655),(1543,13691756731),(1544,1121520017173315744),(1546,38387453497865138430525490),(1547,314470019054511214022663528498),(1549,1071984270166646959),(1551,136904298971334),(1553,37783101309035419548426281),(1554,1139539911093215405),(1556,1080961228892078247),(1557,8523395661787611512982),(1560,127006949236919),(1561,905332938790838430),(1563,1144027566728003710),(1566,140754468831436),(1567,103366643867802),(1571,127007083389097),(1574,104465886920857),(1575,8781690619464139595927),(1578,1071985917487866023),(1585,1135019818724311220),(1591,1603350194001715241),(1594,1153054010859307209),(1597,1612349146919657510),(1598,11585118262331840045082),(1603,8892402629996791333040),(1605,9372063014105919160488),(1606,1071986469458403503),(1607,129758144225455),(1610,138554573144173),(1614,139654889996414),(1615,1711499815500619836),(1619,94909827262577441050689562),(1624,1062978718233256111),(1628,1080992568865448047),(1631,1135006073419169829),(1635,8892393620048757522607),(1639,1085491219751575711),(1643,123709756735686),(1645,986394981894971547),(1646,1071986469458272429),(1649,129758144315567),(1650,138553901973606),(1651,136351656140851),(1655,138553499009082),(1656,106663500800151),(1657,8855274923878597517424),(1658,8302034752695581286551),(1659,131956428742768),(1660,138554573062256),(1662,76775645045663053291045066),(1667,9372081028500267327595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474881 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x644b686db19ed 0x61c54f40198d2e 0x2540124197851a 0x3b44cf40258f9a) (w 0x68c231807a8587 0x1f9c41781d10272 0x1ee0d287630f0a 0x77209cc0ad1501)) (q (w 0xbdc0ee43f5817e 0x2c0bc41dd817e 0x1e200cc6970032 0x1a410d86a70bf2) (w 0x17c5148b4b0122 0xe4c08f869f045e 0x207419783ef0722 0x2962048c359147a))) (q (q (w 0x18fc532422f899e 0x133c1f044638022 0x1a2249c4c7099a 0x6fc23140f981f2) (w 0x118e0b0858a837f 0x41a251c01911a9 0x5408340138026 0x5600a80a8820f)) (q (w 0x1a2043c08700d1 0x28c03440a98206 0x28605080688147 0x1a2062c0c500d1) (w 0x3dc03440fd81fa 0xee07e803a80d3 0x105207bc1050615 0x1a5c0c141038ace)))) (q (q (q (w 0xc2e2b086468307 0x1b22186c55f0619 0x134c5cc44158da6 0x1cac1a38434894b) (w 0xd1e14a86ff0df6 0x4ee09a813b194d 0x10d634786930439 0xa4e14980990551)) (q (w 0x50c1ca826b0021 0x17fc0e9816108f6 0x12842d4800f0d1a 0xb841cb400f8512) (w 0x10d414f44a982c6 0xf5c66b45518302 0x1bc467a85568b17 0x286c2c6c52109a2))) (q (q (w 0x1a5c49584ff123e 0x33ba2c9c92109a2 0x164e2c985430d2e 0x29922e2c2e30c89) (w 0x12843798253050a 0xf5c2de898484a7 0x14fc36545bd944a 0xb841fa45f983c2)) (q (w 0x58c379864a8c13 0x3e359800e8c8b 0x2a8c34386f317ed 0x2b6a323c59d0512) (w 0x4de31681fd026e 0x1b1c2e6847303c1 0x11ce370862f0d92 0x1822328c62713c1))))) (q (q (q (q (w 0x164c494460989a6 0x89e11382c48cdf 0x189e51d86270e99 0x1c6c1e781890af5) (w 0x1aa61ef84c48d4f 0x41e6788145020d 0x4e08381450025 0xe440b0828700bd)) (q (w 0x41e37983390726 0xa1e1b083630021 0x253a365c4dd10d1 0x2fc50145dd8bba) (w 0xf741ef80368e9b 0x131405e818e806f 0xb943a647718992 0x1a145ab86548e9b))) (q (q (w 0x14dc29980108cab 0x14a429680108f37 0x11dc23884ee8fcb 0x11de24b801088e3) (w 0x10ca12ec25d0d8d 0x166427f84d1010a 0x1ab4136888b05fa 0x10ca042c5070bba)) (q (w 0x164c04d843389fe 0x216356826d010a 0x47224bc09b0b25 0x322eec28d1416) (w 0x562006c5ed0a7a 0x56637982890942 0x10ca006c6ef0019 0x1ab413680850016)))) (q (q (q (w 0x10ce0c38760810b 0x1dca2f6c52d1121 0xd6416247618eda 0x1ff627f89428ff7) (w 0x23d23ffc4ff11c9 0xc6e18d88cb05aa 0x1d9a400c28d1615 0x1d9e2af83b513de)) (q (w 0x164a404c26b12f1 0x203618c831f061e 0x18e220dc6170835 0x2be44b746178086) (w 0x20564ba891b1212 0x173a24bc0cd092d 0x1de209bc1370c5a 0x3941f84817809e))) (q (q (w 0xd0c3cd84f1027e 0x20441a58cf9102e 0x164c64e8077037a 0xfc635687790136) (w 0x29543cd83db0021 0x13c2d083430c5a 0x1de3bc807707e2 0x13443bc8699092e)) (q (w 0x26c429859287e3 0x1e6e1da888e892f 0x257a408c31f0239 0x1a6440a481794da) (w 0x1a5c04d89890b26 0x2056082804f11e6 0x25bc3a189610b3e 0x20842734819820a)))))) (q (q (q (q (q (w 0x27b40c387e30f02 0x13464e8699027e 0x25842d0859f11e6 0x206e4b789690e86) (w 0x257c4b6860d12cd 0x250427d807e9043 0x18344b081050db6 0x20b62cf88211972)) (q (w 0x1b6c03f81051225 0x208465c882d12d2 0xd94500482d8b3e 0x32e44b783658c16) (w 0x240a41cc82d0b3e 0x161c2c987090d32 0x23b44ad8839122a 0x208464a882d12de))) (q (q (w 0x182c2cf85ab1972 0xa5464a89ac8b57 0x159c30585870b26 0x25bc082894512c6) (w 0x256c2d589371972 0x32e44b78365122a 0x258436d8ce4852b 0x1b6c283807e86cb)) (q (w 0x32e41b2874300ff 0x258214ac2951042 0x13fc4a543658e86 0x1c2430780928e13) (w 0x20b616b8c228e87 0x1b7457788a90a7d 0x20b641688fc9073 0x1d0c14a860b1071)))) (q (q (q (w 0x341c36d81f68e87 0x259a0fbc7431292 0x185a0fbc1f70ffa 0x4144b486178d32) (w 0x7dc2d0809b0b26 0xf0c5d54743852a 0x128c01f8521183e 0x168447685ab126e)) (q (w 0x7dc3a1860f052a 0x183c3f087b319f2 0x31bc09f45ab8e86 0x168430788ed0b56) (w 0x7dc08287431a0e 0x206c40c4295852a 0x1a5c0fb8105052a 0xa564c6853e83ef))) (q (q (w 0x105457a83670a7d 0x6600c80c886cf 0x3264a2860f1285 0x23aa20ac0c50991) (w 0x3254027878905ae 0x13fc4a1809b0b26 0x1a5c4b38be5013a 0x1a6430786b70342)) (q (w 0x7dc1fc85708343 0x68630781a10d2e 0x64130814514c9 0x68465c81f70c16) (w 0x12ac35b869917ca 0x2b040e0809b0192 0x1d745148359058a 0x5e200cc2e31972))))) (q (q (q (q (w 0x1ab400c8cf3009e 0xd3200cc1a10d32 0x1004408834b0ef6 0x2743568593096a) (w 0x5e625182d3051a 0x5e404d84ff0191 0x2f944b18019122a 0x19640d086b70d32)) (q (w 0x41404940198342 0x25bc305836712da 0x1fc1b240938032 0x208203fc0930032) (w 0x182c1b2807f06ce 0x29c203fc0930032 0x1b74355858f097a 0x1a5c3058019193a))) (q (q (w 0x7dc53181f700fe 0x242438388f28193 0x1b6c49e88db1236 0x187c17a82ef0032) (w 0x1fc06482f705c6 0x68627d882c82f3 0x1ff40d088771195 0x161c19a85930ffe)) (q (w 0x20542fb86150d2e 0xb3c04980190c16 0xb8c30f82f505de 0x5e403f80c905ee) (w 0x1b2460686c68033 0x8cc484407f8dba 0x10341d183be8127 0x42064c4db081e)))) (q (q (q (w 0x3320bcc36d06d6 0x101402641a18de2 0x17c091855d0f9a 0xe5c1c98c63046e) (w 0x7de1fc82f702c6 0x167c26d8ccf04a5 0x25d400587088467 0x1ca211bc61f0d2e)) (q (w 0x26c384425382ba 0x24c4128b6484c3 0x8dc49e8699027e 0x99c2f182610b26) (w 0x986405891a8127 0x157c4ef87d903ba 0x23cc4c48429030e 0x14d44b084d1046e))) (q (q (w 0x99e34c89090016 0x131c2188c550da1 0x18b40fe87591436 0x15842148969006e) (w 0x76c52a81df0d1e 0x1e041fc84e683b7 0x61c0ed89cf0fc6 0x99c2cc8699027e)) (q (w 0x8dc49e88f309a2 0x24e049896f0dda 0x91a0edc9eb043d 0x48c02f40938126) (w 0xa1c45e41238476 0x23ec095891e843f 0x134c2f6412b91ca 0x2fc16681c30022))))))) (q (q (q (q (q (q (w 0x8de2ce80348387 0x204445281bd1159 0xfe211dc00b05ae 0x61c45282678b42) (w 0xa9c155823b1146 0x8ee005831f051e 0x22b43e687d30b89 0x229441d82cf05a2)) (q (w 0x228c26f8a1d04ce 0x2c11d8095013a 0x13fc45b88b3117e 0x2a8a11dca1d0a0e) (w 0x2c1412e42678b3a 0x30212ec9d5062a 0x16dc04242cd940a 0x61c5db82aa85df))) (q (q (w 0xae219aca1d0fb6 0x251419a863307e2 0x9442af87990956 0xcd635b831f051e) (w 0xcd619a84ff1281 0xec448681bd11c9 0xc7c14788cf1022 0x16640608944869b)) (q (w 0x2874502834d07f2 0x2e8219ac33509fe 0xc7c14782a71076 0xcd619a8778869b) (w 0xb3c17a82f70699 0x128c1d888ec86cb 0x297c1b3c5990b42 0xc7c14783650182)))) (q (q (q (w 0xcd40058a1d140a 0x175c09b43658de2 0x1ab417e8b651372 0x3041b38365063e) (w 0x287419a800b140a 0x30467b828f063e 0x33dc3778a0506ca 0xcd61b28a050182)) (q (w 0x1f5a1b2c06101e1 0xb4c464436785a6 0xc6e14d831b11be 0xf6a1b5c0c112dd) (w 0x2f042388c37097a 0x13c1a185a10c5a 0x3dc1b581050126 0x414049800b0b42))) (q (q (w 0x81a07bc335140a 0xdae07b86ad0db6 0x1c221b6c2f50d55 0x3de07b833506d6) (w 0x178c4a884fb1289 0x2d2219aca0516ca 0x1e4c36483451812 0x2d94042862f0bae)) (q (w 0x1b840828335140a 0x1c5219ac105066a 0xdae2748a3f02d6 0x31f40ff80eb0585) (w 0x225c11d87931692 0x972161c0f710be 0x259419a825d8dbe 0x217c4bf439381ee))))) (q (q (q (q (w 0x318c09043a3912e 0xbbc1c941218722 0x2c12177ca0516ca 0xbbc64f83350dc6) (w 0x327a1c9c31f140a 0xbbe18f8a0505de 0x1b8c5ec89d50021 0xcd41c982ef077f)) (q (w 0x1b8c31e87c085df 0x1b8c24683be866b 0x5f45a443938a56 0xa3c1b58a4682fb) (w 0xdae5028b650f26 0x2d2463e836502dd 0x2643cc80f10266 0x2d943c9828f096e))) (q (q (w 0xc1427f8a050a22 0x1c0c39187470ede 0x1e4c14782b7053e 0x2d94222801f0476) (w 0xaac502831f022e 0x2142db8a1d063e 0x45e1478a0516ca 0x2bec00880c50445)) (q (w 0x251c09380790a8e 0x1d1c07284e901e2 0x12dc08b416f8e06 0x2874147831f0556) (w 0xade37984a8822f 0x2d5c3458b590055 0x12c13f43658932 0x4840ae81590022)))) (q (q (q (w 0x4861448287072e 0x21213fc16306c9 0x2d942eb86830c62 0xd9624c86f3140a) (w 0x175c01a8b530109 0x1a2414488ee806b 0xb0c4b28315030e 0xd44a38503170a)) (q (w 0x2d942eb8445045a 0x45c010823b140a 0x3dc44b845500e2 0xd6379849906ca) (w 0x45a11bc23707f9 0x140c38f42c3830e 0x157c3cc8993147e 0x24e44ae81890302))) (q (q (w 0xb0c47785a90b3a 0xa3c44b8237128e 0x8407b823b0fb6 0xa3c53f42c3822e) (w 0x3dc46b8a1d063e 0x1bcc16f812086cb 0x245c16983648243 0xa6c17e88ef0242)) (q (w 0x235c16180350d5a 0xd608b818701ee 0x3c4044813b06cd 0xa6c17e8b0f0116) (w 0x1c0c3a380f70f26 0xc7c222822d0476 0x45c0108a0516ca 0xc14043816e8243)))))) (q (q (q (q (q (w 0x9b40c08a8700f2 0x245c16f81f10366 0x15bc14487990242 0x1c8c3b7818711de) (w 0x254c27282370a1a 0x1e4c14788d716e2 0x175c010817b0476 0xc7c2228117045a)) (q (w 0x3dc356803516ca 0xb3407b896b140a 0x184099817c806b 0x2a1c182808b01e2) (w 0x1c0c3a38793051e 0x8ec01087230ede 0x2d94116831f088a 0xc4a03cc117140a))) (q (q (w 0xb3c3798163068a 0x4445a089530606 0xa6c17e810b0a1a 0x287418f86ad051e) (w 0x3dc166896b0f26 0xa9c25b8798810f 0xd2c0c3856f05b2 0x1e340658a1d051e)) (q (w 0x8ec01a80870e06 0x2d9418f8445045a 0x22e08b8021140a 0x15bc1b580790f31) (w 0x1c7c07b8897051e 0x45c11680210476 0x5ac5028b65088a 0x1e4c043808b1692)))) (q (q (q (w 0xbbc4b98035022e 0x133c2c5403581ee 0x7e40b980aa80f3 0xa242d383270d32) (w 0x24a043c2f50dde 0xdb4049408b8572 0x236c1dc8af08157 0x24c17882f91212)) (q (w 0xfd41304111927a 0x1be457887d911b6 0x1a5c09f89750bc6 0x1344045896f0222) (w 0x2584005855f0a6a 0x2aa045c93d048e 0x22c2d086f109a2 0x91c2b182470126))) (q (q (w 0xa0c02f408b8126 0x2ae12482748127 0x173434184471879 0x22fa088c62d0be6) (w 0x47c00941178d2e 0x1a6034805e8027 0x56208fc2f311f1 0xa2408f400f801e)) (q (w 0x57424c8010823f 0x48637983950d16 0x230a099c697040d 0x163209dc1170a0e) (w 0x13fc4598a1b0136 0x22dc26881171186 0x11208bc8bf0276 0x7608b801d012e))))) (q (q (q (q (w 0x1fe2d0863d00fd 0x14dc28f89f50185 0x6c4268820713f2 0x27142c7863f0022) (w 0x168434b81bd0686 0x4ee2688c10812f 0x4ce099815d0a5a 0x4ea0acc0a7010d)) (q (w 0x279c572413b82ba 0x24644aa893b130e 0x65434b859300ee 0x6d466d84f082d7) (w 0x4ec0b5860b0b22 0x564099809b0a6e 0xf0c1ee83df0022 0x22c1a1804b012e))) (q (q (w 0x1640de869900fe 0x6c10340598b42 0x1a5c2d0805907f2 0x1fe2cd811080b3) (w 0x157c2b0895d12ca 0x1fa04bc6e90d2e 0x16a4551407f8dd2 0x135c31084b88223)) (q (w 0xec415588d7012a 0x24a414783190be6 0x212424e8697065e 0x1c443bb82a50806) (w 0xcbc494828f0632 0x1a5c1b78bb10956 0x11ca04bc187012e 0x16a443941338be6)))) (q (q (q (w 0x1a5c24e809711de 0xc0a04bc8490be6 0x6245c186490262 0x16042bb83c502d2) (w 0x1f643a986510afe 0x2dfc38886950fce 0x4cc55489730c16 0x157c2db885f112e)) (q (w 0x10dc18c895d076a 0x17cc34d8905051e 0x21241b78bb10956 0x45c34b832f1252) (w 0xdbc24f8a988267 0x2aca09dc6971092 0xa2438888ef0fb2 0x2ec4255813b0266))) (q (q (w 0xcbc494836f051e 0x25742af869b120a 0x17cc35a8697076a 0x4ce34b89390dd2) (w 0x235c5a180bd01b5 0xe241ab82190022 0x1a242558281070a 0xdbc21084471762)) (q (w 0xcbc424833f0682 0x24e4374869b120a 0x13434b88ef0b9e 0x18b42f985cd0c8e) (w 0x1ba42f986b500fe 0x4cc04b86b480ff 0x1ba434d890500fe 0x17a03fc5f30d2e)))))))) (q (q (q (q (q (q (q (w 0x83c07e80f3084a 0x61c4e74097842e 0x16942d3888110e2 0x1a5c44d40db8abe) (w 0x224c43887e90bc6 0x13ec44440db81b6 0x1b6c442889b0267 0x226a09dc1050da6)) (q (w 0x4ec44f82510dca 0x4ec37788928277 0x14a4252413b912e 0x5ae1c0853e82d3) (w 0x2eaa0b7c13f112d 0x19a2019c02d0066 0x22020b9c2cf05ce 0x4ec0b98b2b0066))) (q (q (w 0x1e2c3f687b3112e 0xce0b785830fde 0x75416b86cd10d9 0x5bc019887101b6) (w 0x1f9c3f787db0e1e 0x157c44b813b0b06 0x1bc428388888067 0x5d206dc6e51136)) (q (w 0xb44219413b8b42 0x21d4146813b10e2 0x6dc26c869910f2 0x36c018802d005e) (w 0x1d2016c033111a 0x1d8c3ed802f813a 0x1a6443a82d703aa 0x187c440802d10da)))) (q (q (q (w 0xb64388033111a 0x13c26881331109 0x1a5c02c86ab1136 0x36c01685a105ea) (w 0x1dc2016c033111a 0xc62d183d709ae 0x42016c02d112d 0x58c36540338d9e)) (q (w 0x1b8c295855680eb 0x4ce12c869e81b7 0xce370853d0065 0x4ee0ad80bd01b9) (w 0x245a0b7c5a3037d 0x25cc494895d10fa 0x5d6673892882e7 0x2b540f6840b0aed))) (q (q (w 0x65617b80de82fb 0x2a520d8c1171301 0x45c38d41b3822e 0x75608b899c837f) (w 0x14210cc1170e3d 0x45c3814051822e 0xb408b8066845b 0xb408b870480cf)) (q (w 0x45c0168726846f 0xb408b872a8477 0xb408b897c848f 0x98601686f684b3) (w 0x2e3a153c02d0dfd 0x1bea155c02d022e 0xb400242c3805a 0x45c0168b84800b))))) (q (q (q (q (w 0xb408b8130859b 0x95601682548263 0x2e9a177c1171775 0xb40e742f1805a) (w 0x1f6016807c839f 0xbe601681170765 0x211a181c11717f9 0x21aa182c02d022e)) (q (w 0x45c5c14313805a 0xb40f54343805a 0xb414c41eb822e 0xd5e08b8b348533) (w 0x1d5a190c1170641 0x45c3904365822e 0x45c1184367805a 0x45c1e74231805a))) (q (q (w 0xb408b846086d7 0xb408b835486db 0x1ee016807a86ab 0xd1e0168117068d) (w 0xdbe01681170835 0xb6016811707c9 0xe8a1c0c1170d4d 0x9840df4117822e)) (q (w 0xec631d81be8747 0xece47785ad122d 0x25921dcc1750e21 0xccc220406d80da) (w 0xb7c14387308667 0x6403643bf80e6 0x15fc22f880e80db 0x20c44178abb0fe6)))) (q (q (q (w 0x159c309845b0d76 0xa1460d8010879f 0xdc41b943db94aa 0xf8400b81c886e3) (w 0xdfa038c07100de 0xf6467e41c99092 0x284435e4373874e 0x1a641f180a687b3)) (q (w 0x22c4a48251128a 0x24ba053c2070db6 0x29e10380a70ac6 0xbd437883f10d55) (w 0x1b6c05389410b42 0x29e34b8949040e 0x187c2cc86cd0c29 0x81a17ac6ef014e))) (q (q (w 0x1c721f2cbb10a86 0x186412c43f18a9a 0x100634c88fa87fb 0x1edc10180030831) (w 0x9c422b81bf0ed6 0x176c576843d064a 0x200c4e381c5167a 0x26ac3ed87f1104e)) (q (w 0x183c4f686750fb2 0x22c05388e5109e 0xe5d8894905fa 0x233c16b89eb1589) (w 0x8cc2cc892f07f2 0x9c605388e5030e 0x24340cd82e30ff5 0x9c44a08b911376)))))) (q (q (q (q (q (w 0x1e043ec89d10116 0xc4a28c6f0fc6 0x29c47283e5127e 0x10044a18bb11292) (w 0x27fc3ed8bd28007 0x24fc2688265125e 0xa34128894107ca 0x25142f1890d05a2)) (q (w 0x29c47281870116 0x2ec44a4869911f6 0x1bc40b18bd484cb 0x1a6405386148807) (w 0x84407e8010880b 0x203418883d507a2 0x100c202859f08ca 0x146c1328345164a))) (q (q (w 0x178c0c3890d05a2 0xc04582511282 0x252434c88fb128a 0x24fc05388e51762) (w 0x4c61f40fd87ca 0x4e1718a2906b2 0xf9449f86f101fa 0x1664316868481fb)) (q (w 0x3f437680128423 0x42128c3e5127e 0x321c24c849f04a6 0x74410e876284a7) (w 0xa340c3855f034a 0x2394128890d05a2 0x99634c88fb014e 0x9bc13282f51281)))) (q (q (q (w 0xf9449f86ed04a6 0xbd634c80fd04a2 0x25041ca826f04c9 0xc54316835d02ba) (w 0x24fc07e86ed0006 0xd6c59843d187ca 0xbd600183d105ea 0x19e413281fd1281)) (q (w 0x29c557839504de 0xbd442581610776 0xf9449f86ed0006 0x17520fec25101fa) (w 0x25042cc823307f2 0x175c0fe8345055e 0x3f4128890d05ea 0xf9449f80a711ca))) (q (q (w 0x94a07ec69911f6 0xd741ad8379062a 0xdda0fecc0f0bea 0x574567839705ee) (w 0x84434683150b4a 0x239447d8187190e 0x17d424f86f1014e 0x1bc43398a5e8423)) (q (w 0x28742f7807a84a3 0xa3416882a515fa 0x1fec486407b830e 0x250403d8281038e) (w 0x9443ac88590b32 0x195c0fe8211070a 0x252404580a711ca 0x1a6447d80031762))))) (q (q (q (q (w 0xf9449f86f10632 0xe07e832d181e 0x1fec1ac8c290951 0xb5c16888cf121a) (w 0x25142f1851b059e 0x24fc378832b0006 0x61c5d8894907ca 0x29c472869911f6)) (q (w 0x4aa001c0fd0632 0x29c04586570d32 0x137c0ee40fd8006 0x24bc5f682d7119e) (w 0x1ec48682e307d2 0x25141f2893f0116 0xc7c14780a711ca 0x164c07e8bb11292))) (q (q (w 0xb5c01740038006 0x1df449788cf1356 0x1664138823307f2 0x29c47280031282) (w 0x3f44a283e5127e 0x3600680038802 0x2cf40fd835f1019 0x1fc441389c70472)) (q (w 0xa6c4f687d91356 0x1b6c35680a711ca 0x644a189450006 0xc2c28401001a) (w 0x6434b89488033 0x4f40a280e08033 0x1ee1798b9c805f 0x29e1f084790b99)))) (q (q (q (w 0x27e04c809f0745 0x2f4a07ec76d04b1 0x81a095c3b50fbe 0x44a09ec6db020a) (w 0x28b455a830d0586 0x2a089c7e71006 0xc140df407980f2 0x23c43838906828b)) (q (w 0x7f615c81c78d32 0xa0e3c1c71275 0x257c005855f134e 0x26b40014211827a) (w 0x16402781ed192a 0x4fc04e828d0422 0x4f420581fd038e 0xa3410841c79276))) (q (q (w 0x71c46c41fd813a 0xb4436241c79232 0x69434c8907022a 0x25d448c840b0396) (w 0xc255895f0abe 0x27a08ac13d0016 0x6240c08a2f078a 0x1f64105870112da)) (q (w 0x1c443f3820709fa 0x218c14682110f32 0x157c4ba840b1276 0x2c00184ab12be) (w 0x454478813f027a 0x65208ac1c71232 0xaa46038095015a 0x1f8c04d87810b26))))))) (q (q (q (q (q (q (w 0x10d42bb89490f0a 0x4f44ba868f0956 0x6560c382d1051a 0xa6c0d0864f0d55) (w 0x4f44ba82f70b26 0x4fc0e58115038e 0x134012893a8343 0xb4410382f70396)) (q (w 0x72c026813f032a 0x26c2058919038e 0xae44b640258342 0x12ac38887d904e6) (w 0x259c02781ed0006 0x1a644838059051a 0x24ec08a802511e2 0x1364012c13d1232))) (q (q (w 0x102c0fe813e822b 0x45608a88d91232 0x13a0cac4d10049 0x81c08a804f80b2) (w 0x1c1c09f4059832a 0x246402c88f111b2 0x9601284d91276 0x125c027c04f0015)) (q (w 0x13442e24059827a 0x110c1624115804a 0x17b435284c5050e 0xb8c00586a30a42) (w 0x16602c8115004a 0x1e040db883511b1 0x1644b3817d0fc6 0xa3c02788f1197e)))) (q (q (q (w 0x26c2c98699120e 0x1fea02cc0250016 0x5644b6411585ce 0x24ac08a819b1456) (w 0x27440de895f0ece 0x172c04e84bb0f8a 0x23640258699120e 0x94205893b12ea)) (q (w 0x4f402c80030956 0x81c26f83f4822b 0x9408a82e900b2 0x24ac18c8012804b) (w 0x12ac50e8b7f055a 0xd52009c13d0006 0x68c35d86bd0a3a 0x157c3f3882f0c4e))) (q (q (w 0x4c16b88d880b3 0xebc04f86f103ba 0xa7c4ef879f0252 0x10c2af80590fb6) (w 0x25d4431895f102e 0x1e400184ab09aa 0x241c65f896d11e2 0xacc012813d0d32)) (q (w 0x92009c0250c3e 0x205c5bb40598c3e 0x2464146805912be 0x23c434c89070026) (w 0x9403c80030956 0x14a45da4003827a 0x942b180028027 0x1e600582068007))))) (q (q (q (q (w 0x9426a80030c06 0x24641e189d28007 0x17140bb88f1197e 0x1a6409f809d0572) (w 0x138425084db11b2 0x16944af855f00f2 0x1a5c02c80250006 0x962558af08007)) (q (w 0x16615e8739019d 0x6203cc1050ef1 0x4a6005811589fe 0x234449880870f75) (w 0x1dc02140878096 0x41404d808b0b26 0xb203bc4ab0032 0xb4c1a588430fd6))) (q (q (w 0x243c0de87ba827b 0x3dc3c2882f027a 0x6404d85930662 0x24c404584ff0252) (w 0x1dc4a8829b11a2 0x12ac043407780f2 0x1dc082801900f3 0x1e603c8076827b)) (q (w 0x2240ab87450e95 0x2c3c47380d3021a 0x1ddc0cd8791064e 0x210c603834b16e6) (w 0x164c04e82d3023a 0xa6c006809b0662 0x239c347891c8113 0x22448781bd010e)))) (q (q (q (w 0xc7c07b873b0f0a 0x2c04d85930662 0x4f40458079001a 0x2344498829b00ee) (w 0x214a006c13f0096 0x26c2c981050036 0x3630f8115001a 0x141c006800b0ef1)) (q (w 0x6e62784cc801b 0x1b6203bc09b0229 0x1e6064801108a2 0x1b6c04585630c2d) (w 0x1de03b8593001a 0x14a42968079179d 0x13842b1854f0092 0x3403b85a50942))) (q (q (w 0x134432785c480ef 0x22c3bd834d0636 0x164c005800d0db6 0x4da03cc13f0136) (w 0x175c04286ed0b32 0x22c0608b6519e6 0x2c09f800d0db6 0x2092005c09b0b26)) (q (w 0x2e08a800b00f2 0x2c027c04f0229 0x137c18b81f68017 0x287c2cb40798de2) (w 0x4424080791012 0x38459785290986 0x58c3d087cd0aae 0x1ab402684df0de2)))))) (q (q (q (q (q (w 0x2c0948077009e 0x2e00582f7001a 0x2a006c0150231 0xa9c3dc400b8d32) (w 0x13e144885c802b 0x1cda03bc4d302a5 0xa1c08340798d2e 0x21e16d849f0932)) (q (w 0x1dd2044c2f316b5 0x77c20a406780ce 0x26e1eb859b154a 0x326269816301b5) (w 0x113204dc4cf0135 0x27dc0a08161143e 0x127c379897b0672 0x12ac03240d38932))) (q (q (w 0xe005800280cb 0x1a1a005c2150021 0x26dc1b840db8c5a 0xa2429840bb8176) (w 0x43615086ae81ef 0x8ec19041158aea 0xbac1c841298fd6 0xd6c3d741378512)) (q (w 0x15640b08844827b 0x24a09fc6eb0d6a 0x212435f839102c2 0x113c3b240938dd6) (w 0x108421580688283 0x85410780970022 0x1ad40e985fe80d3 0x127c0e440978de6)))) (q (q (q (w 0x17fc33e8b3682af 0x25e379809702ae 0x17f42ac83890d11 0x1bcc04b8849093e) (w 0x55e03485cc812f 0x301c42180af0361 0x1bcc5a681c882b3 0x53c23d801082ef)) (q (w 0x5841ca855904d6 0x1bcc2fe85ff1092 0x251a0bec66b0cda 0x264401940198032) (w 0x2c1c29f40338dc2 0x462019c6e10066 0x2c142fc4195857e 0x6de36b81a197b2))) (q (q (w 0x6ec13182871621 0x263451383688377 0x5420c41bd8dae 0x7761e98010838f) (w 0xe8a0efc487037d 0x25ca0f6c4170826 0x11bc2aa408b8116 0x3f410141f788f6)) (q (w 0x76628b81d881fb 0x620fec3c307d5 0x18c0784105820a 0x80e05f822280c7) (w 0x8920dec2950379 0x3ac0f641cd839a 0x217c494896501de 0x55c2e741ed8006))))) (q (q (q (q (w 0x81e001897082af 0xc4b889c112c9 0x88c1b083a48417 0x7cc179804a841f) (w 0x84600185b283e7 0x2572112c0030b69 0xc46b42338006 0x94600184e28473)) (q (w 0x1a72129c0031271 0xc37a42658006 0x9c6001896a84d7 0xbea14ac003122d) (w 0xc4b2429f8006 0xab6001885e854b 0x23ba157c00312a5 0xc0f142b98006))) (q (q (w 0xafe0018c8a83c7 0x281a171c003194d 0xc13642e78006 0xba6001853a84db) (w 0x5ca179c00317c1 0xc08b41738006 0xbd6001879c822f 0xee20bac00302e9)) (q (w 0xc1d942f78006 0xe001873685f7 0x2b7218bc1191345 0x22c1198b8b0696) (w 0x1ac4647431b84e2 0xf2422c862a8643 0x12b40e787730f4e 0x184c15681731316)))) (q (q (q (w 0xb220b9c08b0466 0x1f92172c0bf05ca 0x62101c4a50406 0x13bc00c432789ee) (w 0xcb620881c48657 0x1a2198c6d50b91 0x133c0094069842e 0x85e17585948027)) (q (w 0x1a821a6c4490d01 0x1bac00743558c6a 0xda616d8bae801f 0xd921b8c36107cd) (w 0x8c1b340218042 0x52e2d1814a8047 0x118a00fc01f013d 0x1bcc13f409f80b6))) (q (q (w 0x5c1ee846484ff 0xd962138018802f 0x621b3c42f0031 0x14cc00c4377883e) (w 0xe16216801886f3 0x621d1c5210031 0x149c00c43a58a46 0xed629b80188767)) (q (w 0x621dcc4230031 0x3ec00c41018202 0x3d607a801881f7 0x6207cc0f90031) (w 0x336c00c40a98152 0xf4627880188777 0x10c200cc4f50031 0x13942a043d589ca))))))))) (q (q (q (q (q (q (q (q (w 0x55e5aa815687cb 0x5521b9c3dd06e5 0x4c00840ab8156 0x7060e0822682ab) (w 0x3052113c28f0c85 0xa9411980790ace 0x1b540b580ba87cf 0xb0c0d382368177)) (q (w 0x5ae1e487a70f52 0x9c20d3c69b0c71 0x133211bc2a50bb2 0xcc11b42c387a6) (w 0x2c640cd82e48793 0xfa60ba8c1687a7 0x69a1f5c753060d 0x39400c43f5851e))) (q (q (w 0x31c0b243f9860e 0xe5c02d8ba3058e 0xa2437483450306 0x10441fc416585be) (w 0x20bc3c987f30b86 0x60e10081650d86 0x67c0c2872d0fdd 0x8040c081830572)) (q (w 0x14240df41838ac2 0x177c0c1819f85e2 0xab415785e109f2 0xa4c16b823887f3) (w 0x26640cd8023189a 0xae40c389df1632 0x26c41a2818302ca 0x1cbc60a87810fb2)))) (q (q (q (w 0x18e41fc8695076e 0xc27c82330d36 0xf24045823707ea 0xa9415785610bc2) (w 0x6a4396402384da 0x60e2b082010302 0x66c118811f04a5 0x8e40ff86c1145a)) (q (w 0x2c3c08e830101ce 0x60c17881bf063a 0xab431c85f10572 0x305441b85e10bbe) (w 0x20c455d877b0696 0x171c41782970f26 0x8c34d82950ac2 0xfd404582330006))) (q (q (w 0xa9413682370792 0x26641d883068047 0x20c4417877b0f26 0x182c14286c3024e) (w 0x6740b88b728307 0x5c614a82b905f6 0x5c40cec6e904cd 0x60443784ab0306)) (q (w 0x158415680010402 0x631c82950696 0x984180831d037d 0x20bc2b68793052e) (w 0x2f4418341719062 0x1d3c34a87950f16 0x7540df825905e2 0xc744ee89988307))))) (q (q (q (q (w 0xae417d81870306 0x182c3118625033a 0x158415681710d86 0x431c82950696) (w 0x6b405982c082e3 0x2c3c08e82d101ce 0x1e1c3c9831d1682 0x1ccc3ad81bf0ef6)) (q (w 0x73c1788831105e 0x16e460a86c3095e 0x18e4000817103fe 0x175c14a834b0d36) (w 0x17842ef8561055a 0x3052000c57d0116 0x39e15782ad033e 0x22c2f085df0ac2))) (q (q (w 0x74208ec2010b72 0xae40d7827705ae 0xbbc0b2875b0ee6 0x8e4104877d0e16) (w 0x17842ec82af055a 0x61c5d682b30afa 0xbfc1a281650572 0x22c0ff8201023a)) (q (w 0x31c17a411d8002 0x94c2cd83db076a 0xae45d6823903b6 0x5c61a282af02ca) (w 0xaba0c1c2af09f2 0x158460a419f89f2 0x10fa0d7c08b035b 0x8b43de874700c6)))) (q (q (q (w 0x1fcc4cc830700a2 0x20c4417877b0f26 0x12b407386c30302 0x60c0cf81af095e) (w 0x17842ef8561055a 0x18e08e80010116 0xb8405f8a4f0e49 0xbc42bb82390fb2)) (q (w 0x94c17481bf03b6 0xae40c386fd1332 0x283c15782ad033a 0x273c37e825281cf) (w 0xae40c385390fb2 0x175c0c180e7033a 0x182c2f085df0ac2 0x4045811d00c6))) (q (q (w 0xed41bc80108003 0x8c00081a680c7 0x9b411b83c907ea 0x6044cc4001854a) (w 0xab412c811703aa 0xf4c12884c48047 0x95c51682950786 0xae414486550b52)) (q (w 0x12bc01182430346 0x1dec55d874f0ada 0x158404580030466 0x104419340e7854a) (w 0x47618385c301ca 0xd2c14a81650199 0x1ba40738831073a 0x146428982a50466)))))) (q (q (q (q (q (w 0x18e4157808b0a2e 0xd2c0b88294819b 0xb8c07283d081cf 0x7fc12c81d5063a) (w 0x18e417e82a5055a 0x47418e814482cb 0x1e543fa81650602 0x47631c82a5055a)) (q (w 0x1d3c2b684af0045 0x8e3bd85610c4a 0x143fb87bd087d 0x266418081810f2e) (w 0x12b42578561063a 0x3c41f587f8828b 0x8b43de8747087e 0x12bc256814500a2))) (q (q (w 0x9640ff874f0ac2 0x4743bd802305de 0x1a6c31c80cd01ce 0x144c28a85190a2e) (w 0xab42eb83f50002 0x17842ef8561055e 0xf24045823704da 0x4041884001854a)) (q (w 0x19bc2eb8a9a8047 0x611b826d0002 0xabc28a84ab13b1 0x3362f8829480a3) (w 0x1ba414486670ca9 0xe44526802681cf 0xd6418787fb07de 0x3c6208832a804f)))) (q (q (q (w 0x2e6426385b10329 0x3f612780fc823b 0x1aa0a2c06307a1 0xf6a0b2c28903e6) (w 0x5e00b8a6f076a 0x1d3c41885b9130d 0x5c4019808a82e3 0xc6437986b482e3)) (q (w 0x1d4c2eb81710602 0x15404541718d2a 0x5c202ac3450696 0x124a02ac0550956) (w 0x242c08d80970c6e 0xf441bd83b906ee 0xd041d181770656 0xbcc02a86b50392))) (q (q (w 0x19bc14a82a50bae 0x411b86f302ea 0x46e1d38acc80ab 0x2b411c82d30579) (w 0xb4c11c417189a6 0x13340b884c48307 0x15602a826c82e3 0x42eb832f06fd)) (q (w 0x15602a8085040e 0x21626983a30aad 0x65624c83a50ab1 0x68e08083b307a1) (w 0x1a220d7c1950021 0xcaa0e8c28104d2 0x240411341f388ea 0x2124337849f03a2))))) (q (q (q (q (w 0x2743798319065e 0xd8414082b70472 0x12ac35a869b0c72 0xbcc37983a30fca) (w 0x402a85d704da 0x7bc0f98a9c83a3 0x2d2c3b38bf50956 0x94c108804b0466)) (q (w 0x1a34267809d050a 0xe242a98239012e 0x5740b1837b070e 0x5dc3378639093e) (w 0x9b4197833d1092 0x74400086f30bae 0x1ad4136405580aa 0x1542eb80010de6))) (q (q (w 0x1561ee83a88003 0xf1c26284cf04a5 0x27a416341d18786 0x12ac19541f39582) (w 0xb5c225863883ff 0x84600082368413 0x222113c0fb0031 0x21cc2fe85ff1092)) (q (w 0x28ba116c6e90512 0x1bac2ae416b82d6 0x90e0ad8284846f 0x9a405b86350295) (w 0x2de08f85a90512 0x6453e8be9080d 0x38e26b80e3165e 0x542006cb430019)))) (q (q (q (w 0x56c3bf802f076a 0x134c263402f817a 0x1bc03985ae823f 0x13cc0f4817680df) (w 0xcbc2ff849f06fa 0x52e37988490682 0x2aa0f4c3650655 0x198c114824900ce)) (q (w 0x93e28c85170d72 0xa2c23481f70ba1 0xe9419541f78aaa 0xddc1954257870a) (w 0x9a61c285cc84c3 0x2172136c3410111 0xa2a11fc283047e 0x2f415d4277889e))) (q (q (w 0x27c227805e8527 0x134c04fc6eb046e 0xade0b186eb047e 0x49405083670031) (w 0x8da050c0fb03ca 0x1bac11f8605089e 0x1f6c502811483cb 0xb0601882e6822b)) (q (w 0x15ac163c4c307a1 0x28426b82bb01c6 0x8ca050c15f008e 0x12ac28a8adf0062) (w 0x20405082af051a 0x9c431c82cf108a 0xbec14a808b0582 0x9240c0836c8143))))))) (q (q (q (q (q (q (w 0x15d432685c1038a 0x1fdc32e8aad130e 0x122c401882f0fb2 0xa343cc87110e5e) (w 0x60400a839e8493 0x1fcc1fb8575038a 0x8cc1e781130fb6 0xab425784ad0062)) (q (w 0x12ac2eb801587c6 0xa9403682f30492 0x175c14a82fb0142 0x28604582710c72) (w 0x7960b181e50c01 0x22413c827d0fc9 0x9e637588450102 0x28426e81e50582))) (q (q (w 0xe4c0f240a185f6 0x3425f42bb89ba 0x13ec157400d96a2 0x3626b800c85a3) (w 0x28408282bb033d 0x141c15740a185f6 0x81c30083930577 0x2c2c0db82a485a7)) (q (w 0x18e414685d705a6 0x4140508253052a 0x217404082a4836f 0x9bc12286eb138e) (w 0x201c54b865d055e 0x2c2441788330fe6 0x2f4a040c5d70c36 0xa8e3ed87c70546)))) (q (q (q (w 0x13142aa83df04ed 0x81c17384ff0746 0xb4c2fd809e85a7 0x27e0b184d303ca) (w 0x18e42eb82e90545 0x2262151c0a104a6 0x186411d871305d2 0x200c4178a97168a)) (q (w 0x72c04082a30f5a 0xabc24480cb0bae 0xa540db808b013e 0x284129827105f6) (w 0xa8e28382068103 0xbec04f82af0102 0x81a040c1b70142 0x11a413b409f8576))) (q (q (w 0x12ac1d185550656 0x27c26981630142 0x1e94389409f8102 0x2b941f683cb0082) (w 0x184c30c87e10f66 0xba425685890ae6 0x27c15b82af0912 0xbec0e580810d1e)) (q (w 0x94c13880cb0bae 0x2060db808b0142 0x15ea04fc5290d51 0x20bc3ee8a05021a) (w 0x60c31c40a19062 0x8f40fc410d852a 0x60e02385a9162a 0xa242ff86e904d9))))) (q (q (q (q (w 0x1dc401b84c6836f 0xa240c182e8806f 0xb3c17d810d0102 0x12ac2af848a8307) (w 0xdd403783a30466 0x303c0a7867704ba 0x54c33d855d0c0e 0x19140b181b70bae)) (q (w 0xa2429886f3047e 0x18e4146818309a6 0xb3c17d8081052a 0x6dc151406f821a) (w 0xabc17d810d0102 0x8ac010406f80de 0x862b9857b0aca 0x442040c141046d))) (q (q (w 0x1f9423e4141816e 0x13ac12a874e8307 0x4d412c802d01de 0x8ae1b2805e83f3) (w 0x8f663d82b50d79 0x173211fc0310219 0x18fc134425d8456 0x2d141fe86ba84db)) (q (w 0x186c1fe42779612 0x15c1348010856b 0x184c15a8233024e 0x19bc576860b00da) (w 0x20bc4198035100e 0xabc244820704ee 0x512134c27104a6 0x8cc13bc05702ae)))) (q (q (q (w 0x19bc152860b0c26 0x278c1a58aad0d76 0x1c5c2f5881f046a 0x13ec13481d50646) (w 0x81c156850d0a16 0x19ba134c271055e 0x3940ab85eb10ca 0x143428583d103aa)) (q (w 0x1b435c82b5055a 0x145428982710c16 0x4040a842d38a32 0xc8c2f58b3882a3) (w 0xab4286850b03aa 0xb4c13882530912 0x22c157829504d2 0xbbe0378639040e))) (q (q (w 0x201c13883cd04a5 0xbbc12c8b091066 0x9a428c851705a6 0xa5431c806f055e) (w 0x966045820704e2 0xc8c0c482e901fd 0x19a07fc2070bc6 0x2c2435e80ab06a6)) (q (w 0x1abc58b881f13c6 0x1aec03e86bc80cf 0xba4050407d9612 0x19c19281d500fa) (w 0xab4241848501fe 0x19e10385e304a6 0xa8440287dd17a5 0x178c0338b390cb6)))))) (q (q (q (q (q (w 0xa5431c82fb0396 0x22c103825304e2 0x1f6269818280cf 0x28626980570305) (w 0x20bc11a81f91049 0xd418f80c110ca 0x27c050866f0696 0x186411985e309a6)) (q (w 0x19c03686130c36 0x43404582590a86 0x18e414682ad00de 0x19e1038271052a) (w 0x27e0828335033d 0xd241db84b3068d 0x6041d6834310ca 0x223c33a86111326))) (q (q (w 0x27c15282f315aa 0x19c08282ad052a 0x20943ee8253063e 0x178c5b2881f0f22) (w 0x18e4337820704e2 0x8040f68864813f 0x82c1a289c30cea 0x1b8c1c98397054a)) (q (w 0x13ec13782af02c6 0x434167809f162e 0x1fdc18f8067020a 0x9c42f18b65104e) (w 0x27e31c866f040e 0xaac08b834910c9 0xbdc0c083ad0966 0xc342af89cd07ee)))) (q (q (q (w 0x1f7404f82330ab6 0x178c5b28825103e 0x94c13882ad052a 0x200c3f38067020a) (w 0x81c31c866f006a 0x15a41e2857e813f 0x8641b78ab5054e 0x3b407580ef03aa)) (q (w 0x15fc0d582308143 0x152a055cab50b02 0x27c08282d106be 0x432033c20700ce) (w 0x27e082819f0192 0x94c14a88010c71 0x1ad2060c2a50422 0x62075c06700de))) (q (q (w 0x8a407280a106ca 0x2aec3c98807161e 0x20c441788330422 0xabc2448bb31056) (w 0x10dc1388613055a 0x16dc3b082048143 0x8a4108824504ea 0x8da07fc82b0cc6)) (q (w 0xf9a0c1c16309a6 0x9f425583971962 0x155c28987e50746 0x60c223816309a6) (w 0xcbc337834b0142 0xb3c07583191092 0xa34037810d05f6 0x19c12982950c72))))) (q (q (q (q (w 0x286119809f0116 0x43c282855b06ad 0x8a407f83070602 0x1e4c4038ab5107a) (w 0x20c441788331576 0xbec0e5834b1766 0xa5431c828d055a 0x94c24482330c26)) (q (w 0x3fe28c80aa81d7 0x55a087c24f0d79 0xcac1e883850ca6 0xa9442084f900c6) (w 0x3ac337832f0616 0x8cc05086eb055e 0x19c129827100de 0x42050c09f0116))) (q (q (w 0x15c31f813d0046 0x8aa011c32f04ee 0x3d40a3832b0eaa 0x440ad81450292) (w 0xd940af805e80af 0xc8466e8ce3071e 0x9b402b827d0c82 0x114c1a683bc80af)) (q (w 0x15c075c84906ca 0x150c011826d094e 0xa9403688c080af 0x27c045827104a6) (w 0x129c07586b4813f 0x27c011826d00ae 0x1bc08682fb059e 0x13e42a180a100ce)))) (q (q (q (w 0x1bac0b1808480af 0x53406e4085821a 0x338c4fd80111686 0x8dc22384910182) (w 0xcfc1a082cf0aae 0x1bac1bf8849065e 0x134c086806f02c6 0x15c157810d010a)) (q (w 0x126c424405780ce 0x19e375837f0982 0x43417d803100ad 0x2d0c07481f4810b) (w 0x4bc2e989fb1342 0xcbc02e805b008e 0x13e4082409f8d6a 0xabc415808b0143))) (q (q (w 0x84435a832f0cde 0xa9411982710c1a 0xb3c042809f0183 0x19c5f4847f052a) (w 0x15c17d810d00de 0x19c0608294813f 0x338c037810d00ae 0x21404f815b0022)) (q (w 0x19c23f8be9091e 0x216086806f00ae 0x27e15784f906c9 0x2aec26b89a5080d) (w 0xa94108880f0fea 0x11c1388233013e 0xbec086805700ce 0x1bc04284530822)))))))) (q (q (q (q (q (q (w 0xbec08680570062 0x27e11f82fa810b 0x12bc25687db0225 0x844306848b07ee) (w 0x18e414682ad054a 0x15c1f18271052a 0xe245a840c18abe 0x2d0c0fa81ef07fe)) (q (w 0x4bc2e989fb1342 0x112404f82330182 0x11c16780850756 0x16c17d810d00ae) (w 0x1bc35a832f00ba 0x19bc1e1831a810b 0x2cbc06a83110992 0x3064d0875e813f))) (q (q (w 0x201c0d581a902e5 0x20c441988b90fba 0x19bc443834b0636 0xe0c1c680c1147a) (w 0x11c13881cb001a 0x16c03382af0d5a 0x1bc16782330dae 0x43417d8057052a)) (q (w 0x35604286d70116 0xbcc1e1801517b9 0xd9420382a50422 0x135c1958be90892) (w 0x184c06a85130a2a 0xa5431c828d0466 0x19c157804704e2 0xbec086806f00ae)))) (q (q (q (w 0x21604286d70116 0x844179806d0491 0x9c431c8295054a 0xbec018808481ab) (w 0x52042c10d00ae 0x1b406a82710956 0xa54152821105e6 0xbec08680570c72)) (q (w 0x212435a86d70116 0x2c4a00ac06f010a 0x474008807b1082 0x135c0178385165e) (w 0x144c28a832b07a2 0x462017c2af008e 0x27c2e980df06ce 0xa0c1c180c1031a))) (q (q (w 0xc4023805f001a 0x2cbc163400d89ae 0x57c03d84bf01c6 0x3626b8047001a) (w 0x34023c4ab15bd 0xbc13880310466 0x1ad436b808b002a 0x1ab403380851092)) (q (w 0x18e4146806f059e 0x43417d8057052a 0x43416082fa801b 0x5600686b700ae) (w 0xaea017c15b0525 0x81c00a808b0192 0x3002006c10d001a 0x1ba41514015806a))))) (q (q (q (q (w 0x1d405b8111055e 0xbec006806f021a 0x1f9c417823c80af 0x18e414a8567022a) (w 0x8cc0068001054a 0x133203dc08b0006 0xf0c1bc84c501ae 0xe44522813d00a2)) (q (w 0x1ba4197837f0732 0x434167807b040e 0xa5431c828d00de 0x15c12982fb0512) (w 0x22c001800d0002 0x171a028c2a50466 0x1f644f189d101fe 0xba4245888f095e))) (q (q (w 0xa5431c828d055a 0x22c001800104a6 0x3415282330ace 0x191203dc66f055e) (w 0x1ec0b1837f0296 0x1bc08682fb040e 0x1443378015001a 0x15c14a86390006)) (q (w 0x14b408f40518116 0x22ac13f82851012 0x1ee2ce82890c8a 0xc9c28a84ab0359) (w 0xa145fb814f028e 0x99c346864b0c16 0x15c1448639051a 0x1ec157859d054a)))) (q (q (q (w 0x434037800d00a2 0x22c337834b05f6 0x191c1934085852a 0x8d430580e50a26) (w 0x5418f886509f6 0xabc31c86e9040e 0x90c04240158696 0xa54337801504ce)) (q (w 0x1ec000808b00ae 0x434037800d00a2 0x17458a401585f6 0x163c01b8b8701b2) (w 0xde2ce82850d0e 0x6641f280a90621 0xe2c1c1803708da 0xa1413386870faa))) (q (q (w 0x1ec2ce828902b6 0x2fd40dc806a806f 0x4f40cc8011071e 0xea02ec59d0512) (w 0x90409e805d15b2 0x5401b859d0faa 0x1bc006805700a2 0xee16782fb021a)) (q (w 0x2f41ae806302a1 0xec142863709f6 0x5454d8207006e 0xb3c028807b055e) (w 0x34037810d05f6 0x2e1c06d401580ae 0x167403d8bc10ed2 0x6ac1ec40378512)))))) (q (q (q (q (w 0x173201dc3510c52 0x1fc151405186ce 0x17600a82af001a 0x48c038867103e1) (w 0x4ec265882918c6 0x18c4404852d06ba 0x191407b8289062a 0x3bc520406b89a6)) (q (w 0x2cc60140718966 0x91c1cd87350362 0x2ac2e8862907aa 0xb8c5a480ed03f6) (w 0x1f9c3288785055a 0x1ee31c866f006a 0x91c60187350165 0x323400840858362))) (q (q (w 0x12c40658085024e 0x18431480aa810b 0x1ec3ca874f010a 0xa3415680cb00e2) (w 0x1f9c3288785068a 0x157c31c866f006a 0xf840b8406184a6 0x1e1403080510746)) (q (w 0x1264607866f006a 0xd140358c87093e 0x17407b86450632 0x1fc10380370466) (w 0x434167808b002a 0xa5431c828d00de 0x15c17d800d0512 0xc9a006c00d0066)))) (q (q (q (w 0x56c325814f028e 0x14442c80a8802b 0xe14195403581f6 0x15e0b18076806f) (w 0x1a6c10f80cd0c71 0x1ad4297867d0932 0x212402782b902c6 0x19ba027c6e700ae)) (q (w 0x82431c83190012 0x1b9c22586b51536 0x21a2004c00f0572 0x242ff8161099e) (w 0x13c11c85b70422 0xba424540098466 0x15e2db82110ace 0xe8c3f88ba903fd))) (q (w 0xba44d6888f0fb2 0x16dc108856700ae 0x2bc202bc2530c3a 0x159c02b81a70d26) (w 0x13c11c85b70422 0x26119800904a6 0x13e0b481790385 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16175153261),(1,128658296529007),(2,1842008533760098308),(3,8301926641564237709462),(4,9335137995266167136363),(5,1058459174680486046),(6,12215287865),(7,1139543211977023657),(8,13825851550),(9,15101190345),(10,77380144695799839318024282),(11,8892375605648234446938),(12,13557252186),(13,8781690632658748956855),(14,2804229382568962916361),(15,2804202365919269502997),(16,881445951772531728233001189404),(17,9335115480017212498010),(18,3984938122717423902745),(19,9445786911418738999479),(20,17114603703),(21,8892407134146174632096),(22,115457101678586854822494238),(23,110512261292185),(24,127007083274393),(25,2089201),(26,72846562344939210748944474),(27,129207516127322),(28,594282856382804848253833912473),(29,69825901027375),(32,145138219417609),(33,1080956278068961333),(34,145140367032329),(35,4685981958111276785714),(36,11275534473),(37,13423018121),(38,13423149193),(39,1040455221531566233),(40,1071986469458436186),(41,6815701749346197538292087801585689),(42,127007150604483),(44,153521491862228800730728398856),(47,13691617436),(49,14966702170),(50,1878059875398541362),(51,1139540463197954201),(52,1058457525413044379),(54,131957099847791),(58,132506252288153),(60,1139539364021264495),(62,123708883976345),(63,16980517099),(64,76473339799274003034120352),(65,77380107739269544325480608),(67,1085491219281666229),(68,9445579739237602009241),(69,2080894),(70,110513066680473),(71,10403119253),(72,9445872508398961361079),(73,9335065923376129704105),(75,9335137999664214425790),(77,1085494518890438839),(80,2089057),(81,873797844385079445),(83,71335294362916743189946562),(90,572019282264440900),(92,1139541563380555949),(93,140204713058487),(97,106663500832919),(98,106664910143639),(104,84626873656075871471214600),(105,8892344068355275432072),(115,42208120912559237030344876509653065897),(120,14898905163),(122,87421711769690),(123,8892344056810604667033),(124,873787398689087578),(125,102814874558554),(126,23576378033471526839533598),(128,102815008776282),(129,13355929156956256428111),(130,2089050),(131,8892344065607100465333),(132,131407411994782),(135,7748791630851416374204602102972456),(136,9445818464107209760937),(137,69122147965480291470022703284410793988),(139,2877989338365145890834),(141,128656552321223),(144,596759038582123027520885751982),(148,7748821341412801958689319816511492),(149,486433844631994388),(150,210015244001311),(152,1765480878152605755),(153,131953275003048),(155,9445818437715709305001),(156,11437661400033671946278),(158,13825990843),(159,9335110970919423180988),(160,77380144848939820378300569),(161,1153044112771252383),(169,1085491219751608480),(170,123708548432030),(172,3456788386330035060783271328283228950782746628),(178,72846340961473085436117156),(181,59485528957200230670956597034667360260),(183,1058472919515340958),(186,12483739699),(187,9335137998564702797984),(190,1139543212916842721),(194,1612349146650714147),(197,815246651652620424),(199,1044962122109862046),(200,71335294173754012357468323),(201,8634121188616904990914),(202,9445818456958437687386),(203,3984938117768413618217),(206,9335137999664952697001),(207,1835099),(208,17181958379),(209,123707608784986),(215,77380144799385379593764954),(216,255039224581488759049782706180),(217,255039224581425708654999519236),(219,1139543212782067865),(221,129208119910569),(222,17114833127),(223,1747438439814627332),(224,1044962119492493475),(226,1630372891680661578),(227,222852783929093840212819329028),(228,139104060448972),(230,56078381670437),(231,216059605172228),(232,1013431968861904967),(233,1085491220154286237),(235,42540184240299690497366575717697265689),(236,4685936919366425239625),(237,436889299586457625),(238,110514274680990),(239,960752695830319249152429752324),(240,17114448063),(241,8855509139098915356857),(242,72544293987534711169556633),(243,1387138925356941337),(244,129207516110938),(245,13134568225869362593810),(249,1040444776372437175),(251,39881627104113766714143573863541588128),(254,60148118273448660601217032),(255,14899822675),(257,123707340431513),(259,2064508),(263,9371954896378042433595),(264,1917037),(265,8781713157804248031390),(267,918833841128571028),(270,15385025941027131113508),(273,100617059377302),(274,131957033337000),(275,111063225049178),(278,9335137996364538257561),(279,123708951306390),(281,1884262),(283,1139534415280079008),(284,1245208),(285,213860246470686),(292,2576145827362085657844693384749109),(293,1076464777096978586),(296,123159866572952),(297,1638472),(298,216060678782980),(299,129207717453914),(302,8781713157801966272602),(303,127558852534455),(304,122059683897434),(305,129208120107174),(306,2064564),(307,9445818464107210006697),(309,1157564759124345056),(310,1062978720179544154),(312,1966192),(313,195720653922377),(316,76473302905785855614722201),(317,29621708125842119395303462),(322,132507192058014),(323,13825990839),(325,1080978823360118984),(328,1387139475112747028),(330,1490998),(331,229254751510547),(332,124835942883488859645296644),(335,833265998702641304),(338,1917034),(339,1787965338231652356),(342,5),(343,1835104),(346,1765480880501809182),(347,76473413595257496053031065),(348,1376296),(349,1835133),(351,1144046259231162536),(353,122059683864726),(357,1044962120969011358),(358,314460346836157933512206548996),(366,2974053),(370,100616656699545),(371,139654890127590),(372,1638469),(376,213860581916676),(377,1917027),(378,1040454674124308630),(380,310777513829957650),(385,31132902365903947156406276),(386,1751970081485447198),(388,13171889559833364226146),(393,213861655527428),(394,132507192090782),(395,905332389773066393),(403,122059347935322),(405,14899822682),(406,1630414674062090347),(408,1148557009375469751),(409,918837140468916378),(412,13691756725),(413,873802793664045225),(423,1720444883153936415),(426,132506654990537),(434,129206375243866),(435,129206240960602),(436,113261980065942),(437,1747458785141817348),(438,2576101250941131395784070798860322),(440,12282355881),(441,9372026983113165430979),(444,14966972506),(447,139104060448956),(448,960749069052707266935260413956),(450,129206509461594),(457,17114685665),(464,8892389113150460780705),(465,15101321306),(466,123710025097306),(473,123710024704090),(474,14966579290),(475,1860040527677186101),(477,873787398823305306),(479,846777347005030560),(480,13691846853),(487,4685981960860928368719),(488,14899429466),(500,3772978834840964075139390450917431),(504,520005961291140097540557307170299260108855),(505,122059818082454),(509,127558852796623),(516,72544109475045882166034568),(526,8781650092016235233475),(540,14315177857138872139851),(541,1486240109874995269),(544,103366643802266),(545,1040440927611838622),(558,210015244394575),(563,1720444884026318895),(571,1085482422651699358),(581,486442641329258546),(585,8486515705882168803478),(595,1080987069898670280),(596,9445746380121335791769),(630,8781690621113876734121),(640,132506654728361),(655,100065961246871),(658,9445818434416838828192),(676,127008492822678),(677,17114603710),(680,229251932921891),(685,1612350795918270511),(693,534846318811117921241675260040),(708,4169459615997574783049),(733,13245203628476823126052),(734,127558852739273),(739,115457101728133599696740407),(750,3615931166605556752409),(756,24785488329540690105483284),(758,123709555138719),(767,139104396091548),(772,15100993689),(796,1474612),(816,13171227499348166475801),(818,1603407919570575428),(819,9445872499602868265129),(823,1523770),(831,123709957939398),(840,107605761446326966176481300),(842,237501088940082),(894,132507124949193),(902,3514709),(904,227055728476210),(908,3318025),(916,9445651802879423676575),(919,233103042428978),(926,3449113),(927,3514649),(928,3547417),(932,127008694321353),(934,127005875314841),(935,231453774987314),(936,235302065684530),(938,7010609525906256240800),(947,3800398614489746284564),(949,3186987),(957,3449141),(960,3547445),(961,127007083274403),(969,3416379),(972,229254751731762),(973,195720318378057),(975,1603343596663513133),(976,140752589619359),(977,77380587593332631518388400),(984,3481929),(985,3514697),(993,199567937781810),(995,3416405),(996,3449173),(1000,12101392913613734617113),(1002,130857454854339),(1005,3416421),(1006,3449189),(1010,15101321390),(1012,1603340847884443689),(1016,3383659),(1017,3416427),(1027,3481969),(1028,131405465510039),(1031,13355951675504417628234),(1033,13356357002219727183975),(1038,139100771770522),(1041,126457461932231),(1056,1062978717293699247),(1057,93696436745360302324047897),(1058,139104127639708),(1060,16980213949),(1061,132507057873052),(1072,93696436758871100736430102),(1081,9335137998565172445353),(1091,1720444882952609847),(1095,195720318378052),(1120,508967238213836873),(1137,77380107905923623406887065),(1211,118760544854169),(1219,1720444884026351671),(1223,3383607),(1237,3481957),(1238,486442641933279282),(1240,3481959),(1242,272379151208766884959312298022),(1245,1612358492768493606),(1249,1630371791967707210),(1251,1630365194897940522),(1255,195719647010852),(1256,3383655),(1265,3383679),(1268,113261980008599),(1270,1603343596931948585),(1278,104465887043734),(1279,125736254805352517990801458),(1282,3416445),(1284,131955422748872),(1291,38387453335714659312222246),(1294,3416373),(1296,104466155479210),(1301,1612358493171146790),(1302,196819964190790),(1303,1612358493171146822),(1310,139100973129898),(1314,495455339551465542),(1322,132506722296015),(1332,1153024870512320663),(1337,12282224793),(1340,70126220762173494508462216),(1351,1603340847549096009),(1357,139104396083387),(1360,486442641329299476),(1362,1044962120432017571),(1363,1071983718196240547),(1366,1720444884228071518),(1370,1612349146650828835),(1371,8892393622246505341086),(1378,11363446580124630417433),(1386,195721459228708),(1391,4685981958111276711986),(1400,3984938117769621577753),(1407,15705358435),(1413,486447589735604274),(1424,123156108107928),(1435,9445746380121671336093),(1439,11544002637),(1440,1387141124581662749),(1445,855785096552456355),(1459,1071983718196175011),(1462,1720444883556900943),(1467,4058747612061388652585),(1468,11437553315291949621286),(1480,13208440772759499759657),(1484,122060287697049),(1494,12752183449),(1497,14093884491596093153335),(1508,12101424440460393652249),(1513,195720318099492),(1529,99140772681492845214572614),(1531,123159329726664),(1538,208915598368813),(1539,11437553315291949621270),(1546,38387453497865138430525490),(1554,1139539911093215405),(1557,8523395661787611512982),(1560,127006949236919),(1561,905332938790838430),(1571,127007083389097),(1594,1153054010859307209),(1635,8892393620048757522607),(1646,1071986469458272429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474881 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2d9c20683170091 0x166c25087d509da 0x1261eb84cf0c6e 0x15e14a83e90cdd) (w 0xd601a81010629 0xcaa02ec5e5151d 0x1ae20880618746 0x1be3f98065101e)) (q (w 0x42038c84504b9 0x1f943a440778766 0x4203dc3d709da 0xd942294085874a) (w 0x2a61d184c4813f 0x3ec220808507a1 0x2160d185ff0d66 0x15d42b9810b05f1))) (q (q (w 0x6fa055c5d70bfe 0x9411c40b385e2 0x26c129804f016f 0xf442208062809f) (w 0x2e4038833701f6 0xa54146806480e3 0x1f0c2e040658466 0x72407a88448137)) (q (w 0x2e61d981e907a2 0x1ad418880f31089 0x3c205ec32f06ba 0x30655681c50a26) (w 0x16f2064cb371089 0x4fa066c4cf0b46 0xd943a4828b1092 0x35603083a304ae)))) (q (q (q (w 0x2661c080990625 0x238c06bc51f0925 0x95c1e8836506ce 0x36637580610746) (w 0x322005c0bd0015 0x28f435a82df0266 0x1bac19783590122 0x26604c84ba8193)) (q (w 0x2a42a984470235 0x36e37580610746 0x1bac09e800b1479 0x2c24a82368017) (w 0x126c143809281bb 0x1f92049c2df092a 0x24c2a940df86e2 0x552049c0df0dd6))) (q (q (w 0x9e40f240df8bda 0x9542b9406780ce 0x2f4084807081c7 0x42011c0230d62) (w 0x199c05e8227070a 0xea2038c6b1108a 0x4205ec36706e6 0x18c01b83d10202)) (q (w 0xc9a038c0711082 0x5bc28f80c306ce 0x1c2061c7830a92 0x28bc5f94071865e) (w 0x173423d81e881d3 0x3ec008884500be 0x2d2c10d40eb8202 0x2c8451e83bf0eaa))))) (q (q (q (q (w 0xb7c1978359103a 0x85403480ea81db 0xd6440e8c25147a 0x3ae26b897680d3) (w 0x133426b83c301d1 0x2fc4d887b11732 0xbc11181dc81d3 0x28f2017c0bf01d6)) (q (w 0xa1c0f940eb86b2 0x3ce1da818e81df 0x30e06185a307ae 0x2d040c485050165) (w 0x28742a886910976 0xd2c4ff87db0f8e 0x1c417482510cde 0x8e404e84f90186))) (q (q (w 0xa3404582af055a 0x142404c40ff852a 0x1f6c3e387990a0a 0x1eb441783f08133) (w 0xdac2b941018f0a 0x2645a0868f05e2 0x4043ed8a1d0aa2 0xba427c80710cde)) (q (w 0xab407f803104a6 0xa3404582af04e2 0x2660068639052a 0x77a023c515008d) (w 0x201c3cf8b4105e2 0x6a43ee877b0e9e 0x2ecc50b88311066 0x11c038866f0696)))) (q (q (q (w 0xa3415782ad0abe 0x9c404582330c26 0x18e400682950132 0x208c1b980a6808f) (w 0x175c1b88063098a 0x184c12982510b12 0x8cc27c855f04e2 0xabc04580470376)) (q (w 0x2014418810e80e3 0x184c56f874f0a8a 0xd3c0b540998abe 0x29e4f189d116da) (w 0x14145a082910165 0x29c3ec87770f3e 0xf8c04c84af095a 0xab411c809d00e2))) (q (q (w 0x19bc14782710396 0x6ec11984f900d2 0x18e402382af0116 0x2d0416686bc8167) (w 0x179c074877d1066 0x16240ec80630bca 0xbc05f8253041e 0x9c430982ad0166)) (q (w 0x13e4034866f0abe 0x18e415781bb0466 0xa1a059c08b008e 0x2f419d80c50586) (w 0xdc42bb80630756 0x175c17881670302 0x1f6428481eb06d6 0xf8c25784ad014e)))))) (q (q (q (q (q (w 0x72c15680710132 0xa3c2af827105be 0x8cc27c80690cde 0x11c157808b0376) (w 0x1040fe40718c72 0x12240318719099a 0xb64129820f0f1e 0x1c4065802f017e)) (q (w 0x13e4034866f0166 0xacc0e582af0abe 0x11c0dd82330c26 0x8a020c2710116) (w 0x10415f82af09f2 0x157c2dd8a2a8047 0xa340118233034a 0x22c138800d052a))) (q (q (w 0x18e402082b9030e 0xafc27c80688047 0x8e02082af0046 0x20bc10e850905f1) (w 0x33a020caad016a 0x71401e87f50e7a 0x147c19384110812 0x3cc1eb82f5015a)) (q (w 0xf5c11c809d09f2 0xabc13880310b46 0x146408b403d8116 0x12b408980410aa2) (w 0xec1e78249095e 0xa54146803d0466 0x84431c82ad001a 0xabc460825305e6)))) (q (q (q (w 0x22c011806d054a 0x14240f5403b84e2 0x12bc25680a70fb2 0x3b4337828f0132) (w 0xec623802f0466 0x72c1088639055a 0xa9415788c104a6 0x9c4045802300da)) (q (w 0xec0cf81048077 0xaf4056822e8077 0xa34585878504a6 0xa541a281e100ca) (w 0x152c10882a5001a 0x4140de83930052 0x1fc440940298c72 0x9cc58587d900c2))) (q (q (w 0x1061d1867e807b 0x5641b680fd1829 0xebc1108103101e 0x1d3c24585dd0fea) (w 0x210c02084ab0136 0x94c26780670472 0x28ac55a83c3007a 0x1e143f3855b145e)) (q (w 0x3414a828d00de 0x84431c8271055a 0x22c15282f300da 0x11e119803b0052) (w 0xf412984cf0125 0xb7c048866f051e 0x18e41388233008e 0xec15282110dd6))))) (q (q (q (q (w 0x20241258056807b 0x144c3f285290a3e 0x1d2403d84c90956 0x133c01883d70082) (w 0x1843f8832c8083 0x9cc4d680478fb2 0xa54146804104a6 0x1b4108863904e2)) (q (w 0xa404582a505e6 0x11a020c03d0076 0x94c11c8273004a 0x9c40208c470e9a) (w 0xec014808b0c72 0xf417982a50422 0x144c0058056804b 0x12ea01ec67f0026))) (q (q (w 0xba402e83c5003e 0x1e7c1e1803d04a6 0x1c344d58a2f156a 0x1e643a8872f0fce) (w 0xa5406c828d0956 0x22c30980250c72 0x157c138803b0052 0x133c06f401f8466)) (q (w 0x10612b8010807b 0x94c3b384ab0172 0x8e4337809d007a 0xb7c10183710122) (w 0x1bac31c8233003e 0x6fa00fc03b004a 0x2bc32f8313090a 0xc745bc8c07039a)))) (q (q (q (w 0x4e4003403d8312 0x98c1ef819b036a 0x38c15a400780e6 0x19bc603803d015e) (w 0x201c42180070016 0x1f143e5898f1356 0x2742f484bb0256 0x15f413882ad0472)) (q (w 0x26b4174800d0956 0x6ec14a828d01aa 0x94c014808b0c72 0xec012801f019a) (w 0x21240848080800f 0xadc269837f0f42 0xf606686eb02c6 0x26ac3c0856f0d21))) (q (q (w 0x1f143e587cf0e22 0x8e4003809d0976 0xa3406682e9007a 0x6ec255800d052a) (w 0x18e4012801f01aa 0x99a003c69b0076 0x7e374862d0be6 0x66c1a281ff04f5)) (q (w 0x1644090866f0326 0x5f435987290faa 0x5742ac8177093e 0x140452a87e50022) (w 0x7c2ce82890dd2 0x5ec0b24025800e 0x9ec4d5819b0af2 0xa5201dc59d0e5e))))))) (q (q (q (q (q (q (w 0x29e2012c00d004a 0xf616f874d0096 0xf400f82f30049 0x1c144859d001e) (w 0x5dc07a85fe801f 0xf42012c15d07a2 0x140403182f50a3e 0x167401e82af09f2)) (q (w 0x52023c0070512 0xa141a5803b0956 0x2a6c0ce8bf70cde 0xa3402381b7045a) (w 0xba400082f3052a 0x6f437486390116 0xf4006800f003e 0x5600382890b3a))) (q (q (w 0xbe400e80af019d 0x142425d81e70312 0x1c3439f87810a0a 0x27414687510d2a) (w 0x29a40a182f4803b 0x1a2c2768476803f 0x1e8c424801f050a 0x1ba400a803107ae)) (q (w 0x3c003859d0512 0x5603f8006801f 0x54004c0090549 0x22a00fc00f000e) (w 0x7e00f80298052 0x18e41298001016d 0x54007800715fe 0x5b421e81c68077)))) (q (q (q (w 0x1fc44dd85c10b7e 0x12bc25683c713a2 0x223c5788a450fb2 0xa9411c82330006) (w 0x18e412982e90002 0x5401d8aff055a 0xcc045800f000e 0x50c1f9403b800e)) (q (w 0x444439831514d2 0x1ba43d188490be6 0x67a01ec2890b52 0x2d040f54047803e) (w 0x171c41887dd0ef6 0x16405881b10a2e 0x6a41788713008a 0xa3404e834b136a))) (q (q (w 0x89a022c4ad095e 0x39c2ff80ab0612 0x415680450cde 0x7425780030466) (w 0xa540e582af054a 0xf4200ec639001a 0xdc41cc80631642 0x7411c404585be)) (q (w 0xf8c023804515fe 0x16a437487a31092 0x7c01d803d0512 0x22c0038033001e) (w 0x1b0a00ec0070066 0x1c44181851906a6 0x66c1728295051a 0x1f644f189d11376))))) (q (q (q (q (w 0xba4522888f078e 0x50201dc2ad04a6 0xec119402f805e 0x18e400082a5055e) (w 0x6dc0178aff003e 0x7403c80070dd2 0xcc045800f002a 0x92003c69b000e)) (q (w 0x2141bf400f8766 0xb744e34015865e 0x8c03682a513da 0x18e415f80eb03f6) (w 0x22c00382b904e2 0x7615780a10d36 0x207407d85ff1535 0x4c428c86c2803f))) (q (q (w 0x12b40e7845f0366 0x6142c085bf095e 0x27443f88711145a 0xc3f487d913c6) (w 0xa3c15282ad0466 0xed41dd83d0804b 0xf5c1658017154a 0x30aa00bc3550b36)) (q (w 0x2eb4164828706f2 0x8e405f8a7305c2 0x9400b825303b6 0x1c15c801f0cde) (w 0x7403f8001055e 0x22a000c2af09f2 0x18e417980010176 0x634d801d00fe)))) (q (q (q (w 0x1f8c3c084b70551 0x65c0c3828d0aea 0xae4006821105e6 0x18e40008295000e) (w 0x5c03f8022802f 0x8441798196802f 0x414a80070572 0x1b5c25581a10c72)) (q (w 0x2dda000c017020a 0x1a6c00040178c26 0x25c14080768003 0x5840ca8287072a) (w 0x1bac1bf817d0bfe 0x94c03a8238803b 0x1f643bb89cf158a 0x7e0c3828f076e))) (q (q (w 0xa52011c211009d 0x19bc0118025832e 0xae40008009003e 0x7e2558211000e) (w 0xae400083310049 0xa745504023800e 0x8e403a82531616 0x8c045801f05ae)) (q (w 0x1c15c80010956 0x7e15282110c72 0x134c3cd86610471 0x84437e80db04a6) (w 0x1c15c8187054a 0xa1400a866f051e 0x3c082808b0012 0x331c0d740158002)))))) (q (q (q (q (q (w 0x21243598163093e 0x3416b801d0472 0x3c0458009002a 0x18e4179801f020a) (w 0x437580070572 0x3ac337400980fe 0x1f640cb83b7052a 0x3e00382b913da)) (q (w 0x7ec00784ab00c1 0x1b40e289c70822 0x1f643f882110002 0x1c15c82a513da) (w 0x4179802904e2 0x10a007c0090c72 0xe4c0458639000e 0x560048001001e))) (q (q (w 0x78c1fd846b027d 0x1c2fd8083044a 0xcbc35a884502c2 0x76005863f0dd6) (w 0xa7c00e84dd01b9 0x5c0b080830466 0xa5442285fb051a 0x9c437580c90d6a)) (q (w 0x22c31c80070572 0x54337832f0726 0x400780090956 0x157c06a8232802b) (w 0x8e456287770e22 0xa3c00382b9030e 0x412b800b0cde 0x12a412d82c4802f)))) (q (q (q (w 0x175c0e4401d85c2 0x26ac030857506ca 0x5c562868f0efa 0x1bac143801d0472) (w 0x4400382b9030e 0x2c337828f0172 0x362005c00104ae 0x400a800b01aa)) (q (w 0x2600780090c72 0x3416b86090471 0x1c15c86390012 0x1d22000c69b0002) (w 0xd9c02a40078746 0x2e00082648013 0x31d42ae83a10fc9 0xd2006c4cf0942))) (q (q (w 0x81a007c0fb1096 0x413540158002 0x600082e6802f 0x7618284670475) (w 0x31200fc7f10181 0xd9c26680c7156e 0xe8c12b832b1046 0x1fcc07885be8047)) (q (w 0xa60d18040804b 0x2a017c12d01a1 0x30cc05440358536 0xee00584cf0bda) (w 0x134c2ab40238046 0xf61d186f302c6 0xa1a020c08f07a1 0x16c0b08107032a))))) (q (q (q (q (w 0x10e00586f305b6 0x58c17684d301c1 0x1243f240458016 0xc406140478e92) (w 0x3d410980f88063 0xeec008404980a2 0x12402f8cdd041a 0x644051404980a2)) (q (w 0xce402f82170506 0x3d4008404f8016 0x57c052827d024a 0x27c19c804f0112) (w 0x2c0828017094e 0x190402481f68023 0x134c0b183d103d2 0x9b400883a300fa))) (q (q (w 0x58c2b580448023 0x5e00582ed09a6 0x7cc062863f0fa9 0xb6c0e0825f13fa) (w 0x30c400d40458016 0x13341b184428037 0x2c16d82c913fa 0x155450483268093)) (q (w 0x58c1d184d3002e 0x1140dd8224802f 0x2c4f48368808b 0xde1bc8036809f) (w 0x9840058041042d 0x13c3f286090086 0x54c19c404186e2 0x2c269816301ee)))) (q (q (q (w 0x15641d2807680a3 0x21c37981630a4a 0x107408340558016 0x2a9c024801b018a) (w 0x3bc31a83df0a52 0x24008401b8016 0x2c19c83c10072 0xe8c005808d03d2)) (q (w 0xa41b283328013 0x3e005800f0032 0x2a008c2eb0015 0xac400540198652) (w 0x12616d800a8073 0x2a02bc3390015 0x288400540598316 0x176069800a80b7))) (q (q (w 0x82005c1370015 0x85402d4021806a 0x52014c02906b6 0xdc02740358576) (w 0x30140df403786e2 0x13e00a82ad0a22 0x8a02fc5070029 0x10e2011c0431096)) (q (w 0x6144e18bc90532 0x1f844e887f10f66 0x1e6c0e883c50fb2 0xe8c12982e9148a) (w 0x8e42a1855f0076 0x10415c8015055a 0x8c15282110006 0x22c32b804900aa)))))))) (q (q (q (q (q (w 0x8e33780350466 0x95c1e8836701ad 0x4402883a300c2 0x31d201dc023006a) (w 0x2cfa020c3a30de6 0x1643dc841903a6 0x2ad42df819b054e 0x1f644e887f11376)) (q (w 0x19941e383c5095e 0x12c522805d0916 0xe8c020825305d2 0xd4119855f00a2) (w 0x440118175052a 0xec0018211054a 0xee00a82ad0116 0x75a006c6f30019))) (q (q (w 0x8e4006825305d2 0x94a006c6f3007a 0x1f6c11c879b00ea 0x2e444da87e705aa) (w 0x3415282110006 0xae411981a50696 0x8c14a81750076 0x3601a808b0cde)) (q (w 0x643798049004d 0x1ac2df4023801e 0xba433287d90fe2 0x54119855f0026) (w 0x64379800b027a 0x3c0018211054a 0xd1421d86c28017 0x7ec002805b0f7a)))) (q (q (q (w 0x16fc2e0817f075e 0xa5c4198ad50cca 0x1f9c4d887db0fe6 0xa5400582b91722) (w 0xa9410880030046 0x22c01a800d001e 0x5415682330abe 0xe019801509fe)) (q (w 0xd2002c4ff0029 0x2e00180490036 0x1a2c142815d0055 0x1674144805d0d1a) (w 0xf402583a30de6 0x2de2006c003008e 0xc1c017802d049a 0x1e4c4f1898f0e82))) (q (q (w 0x1f443d687ab0f6a 0x39428f84cd0786 0x5d411c803f05aa 0x22c14a866f0696) (w 0xa4007c3d1020a 0x11c12983a30a86 0x3415c8003007a 0x117400e87be8027)) (q (w 0x1ecc0178bc900a6 0x1f643f089e30e7e 0xa94108879b0a1e 0x41404586570026) (w 0xa5416a82e90a86 0x3415c803f0016 0x11c129803d0472 0x13fc00a80350006))))) (q (q (q (q (w 0x2e1388003802a 0x412000c0030001 0x400a800d89fe 0x2c2f180148003) (w 0x462380308027 0x263c43082048033 0x2c409a87d9060e 0x4a4443876b0042)) (q (w 0x13c2888c050d5e 0x1e5441288310a1e 0xd2c00981cb0b6e 0x6e0058015055a) (w 0x2540f480570071 0x15cc0bd868f0976 0x6c3ee87c917a6 0x18641d180090472))) (q (q (w 0xabc17480130c36 0x5400882530a0e 0x2600080030016 0x1f7450280210d5d) (w 0x143c2888831105e 0x5400981cb130e 0xa540ba82e90012 0x64045866f006e)) (q (w 0x141c01482ae8013 0x13fc0048011802a 0x2600a800d002a 0x5400080070575) (w 0x5a006c01509fe 0xae4022800f0006 0xe8c004804d05d2 0x541298507055e)))) (q (q (w 0x13fc00680030002 0x5427f8011002a 0x1f62006c2a50013 0x94139882f003e) (w 0xabc00383a304a6 0x22c03682f300be 0xc009800d0016 0x5427f80090002)) (w 0x5020a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  intro h32 h42 h44 h46 h50 h52 h58 h59 h61 h64 h96 h107 h114 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1022,Z1841,(R Z2800 u114 114)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3955,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1198 96),Z2016,Z2903⟩,⟨⟨Z622,Z4058,Z622,Z622⟩,(R Z1450 u61 61),(R u46 Z2337 46),Z3323⟩,⟨(R u50 Z854 50),(R u96 Z1622 96),(R (R Z2616 u52 52) u59 59),Z3570⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3874,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1065 6),Z1881,Z2819⟩,⟨⟨Z448,Z3978,Z448,Z448⟩,Z1280,Z2054,(R u122 Z3091 122)⟩,⟨⟨(R u70 Z673 70),Z4082,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,(R u107 Z2409 107),Z3376⟩,⟨Z903,Z1661,Z2682,Z3620⟩⟩,⟨⟨⟨Z162,Z3904,Z162,Z162⟩,Z1105,(R u46 (R u6 Z1920 6) 46),Z2845⟩,⟨⟨Z512,(R Z4010 u60 60),Z512,Z512⟩,(R Z1348 u59 59),(R u107 Z2205 107),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4134,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1523 96),Z2432,Z3439⟩,⟨Z939,(R (R Z1745 u106 106) u114 114),(R Z2722 u61 61),Z3690⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3934 u60 60),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1148 71),(R u7 Z1973 7),(R Z2883 u64 64)⟩,⟨⟨Z578,Z4034,Z578,Z578⟩,(R u96 Z1407 96),Z2269,(R u96 Z3299 96)⟩,⟨⟨(R u96 Z781 96),Z4157,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1565 96),(R u57 (R u50 Z2493 50) 57),Z3508⟩,⟨Z984,Z1795,(R u50 Z2760 50),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1034,Z1848,(R Z2805 u114 114)⟩,⟨⟨(R u1 Z379 1),Z3963,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u96 Z1207 96),Z2028,Z2909⟩,⟨⟨(R Z630 u69 69),Z4062,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1457,(R u46 (R u42 Z2342 42) 46),Z3333⟩,⟨(R u50 Z863 50),(R u96 Z1627 96),Z2627,Z3577⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3879,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1073 6),Z1889,Z2824⟩,⟨⟨(R Z472 u106 106),Z3983,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1293 u58 58),Z2062,Z3098⟩,⟨⟨(R u7 Z688 7),(R Z4087 u60 60),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1508 96),(R u107 Z2413 107),Z3384⟩,⟨Z913,(R (R Z1687 u105 105) u113 113),Z2692,Z3651⟩⟩,⟨⟨⟨Z188,Z3910,Z188,Z188⟩,(R u7 Z1118 7),(R u70 Z1938 70),Z2850⟩,⟨⟨Z521,Z4015,Z521,Z521⟩,(R (R Z1372 u89 89) u123 123),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4138,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1546,(R u46 Z2450 46),Z3469⟩,⟨Z950,(R Z1768 u43 43),Z2736,Z3710⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3938,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1155 71),(R u71 Z1988 71),Z2887⟩,⟨⟨Z586,Z4042,Z586,Z586⟩,Z1411,(R u46 Z2283 46),(R u96 Z3305 96)⟩,⟨⟨(R u1 Z795 1),Z4161,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1570 96),(R u57 Z2502 57),Z3515⟩,⟨Z990,(R (R Z1823 u44 44) u52 52),Z2767,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3839,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1041,Z1852,Z2809⟩,⟨⟨(R u65 Z405 65),Z3970,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1225 57),Z2039,(R u57 Z2927 57)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4071,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R (R Z1477 u89 89) u125 125),(R u46 (R u42 Z2348 42) 46),Z3341⟩,⟨Z876,(R u96 Z1635 96),(R (R Z2642 u113 113) u123 123),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1089 70),(R Z1900 u69 69),Z2835⟩,⟨⟨Z480,Z3991,Z480,Z480⟩,(R Z1316 u89 89),(R u57 Z2081 57),(R u122 Z3195 122)⟩,⟨⟨(R u7 Z697 7),Z4105,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1512,Z2418,Z3390⟩,⟨Z925,(R u42 Z1704 42),(R Z2696 u114 114),Z3656⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3922,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1126 7),(R u70 Z1950 70),Z2856⟩,⟨⟨(R Z552 u44 44),Z4024,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1377,(R u107 Z2255 107),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z735,Z4143,Z735,Z735⟩,Z1552,Z2479,Z3483⟩,⟨(R Z973 u52 52),Z1775,(R Z2750 u125 125),Z3754⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3945,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1170,(R u71 Z1997 71),Z2891⟩,⟨⟨(R Z602 u5 5),Z4046,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1416,(R (R (R Z2325 u105 105) u110 110) u125 125),(R u96 Z3309 96)⟩,⟨⟨Z814,(R Z4165 u60 60),Z814,Z814⟩,Z1578,(R u50 Z2560 50),Z3545⟩,⟨Z999,Z1829,Z2777,Z3801⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1051 u69 69),(R Z1874 u5 5),Z2814⟩,⟨⟨(R u42 Z431 42),(R Z3974 u60 60),(R u42 Z431 42),(R u42 Z431 42)⟩,(R u57 Z1235 57),Z2045,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4075,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1481,Z2392,Z3357⟩,⟨(R Z897 u114 114),(R u96 Z1639 96),Z2678,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3897,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1099 70),(R u6 Z1909 6),Z2840⟩,⟨⟨(R u107 Z504 107),Z4000,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1339,(R u42 Z2126 42),Z3231⟩,⟨⟨(R u7 Z704 7),(R Z4110 u60 60),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1518 96),Z2422,Z3432⟩,⟨Z931,Z1720,Z2704,Z3665⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3930,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),(R u7 Z1965 7),Z2863⟩,⟨⟨Z571,Z4030,Z571,Z571⟩,(R (R Z1400 u32 32) u60 60),(R u107 Z2259 107),Z3295⟩,⟨⟨Z769,Z4153,Z769,Z769⟩,(R u96 Z1561 96),(R Z2485 u110 110),Z3498⟩,⟨(R Z977 u52 52),(R u107 Z1783 107),(R u50 Z2754 50),Z3775⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3949,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1189 u32 32),(R u71 Z2003 71),Z2898⟩,⟨⟨Z613,Z4051,Z613,Z613⟩,Z1421,(R u46 (R u42 Z2330 42) 46),Z3318⟩,⟨(R (R Z840 u89 89) u113 113),(R u96 Z1615 96),(R (R u50 Z2566 50) u58 58),Z3564⟩,⟨Z1003,Z1833,Z2787,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3827,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1025 u5 5),Z1842,(R Z2801 u114 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3956,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1200 96),Z2017,Z2906⟩,⟨⟨Z625,Z4059,Z625,Z625⟩,(R Z1451 u61 61),(R u46 Z2339 46),Z3327⟩,⟨Z856,(R u96 Z1623 96),(R (R Z2618 u52 52) u59 59),Z3572⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3875,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1067 6),Z1883,Z2820⟩,⟨⟨Z450,Z3979,Z450,Z450⟩,Z1283,Z2059,(R u122 Z3092 122)⟩,⟨⟨(R u70 Z676 70),Z4084,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,Z2410,Z3378⟩,⟨Z905,(R u65 Z1670 65),Z2683,Z3623⟩⟩,⟨⟨⟨Z163,Z3905,Z163,Z163⟩,Z1110,(R u46 (R u6 Z1923 6) 46),Z2846⟩,⟨⟨(R u107 Z513 107),Z4011,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1365,(R u107 Z2214 107),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z721 71),Z4135,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1532,Z2435,Z3441⟩,⟨Z942,Z1746,(R Z2726 u61 61),Z3696⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3935,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1150 71),(R u7 Z1976 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z579,Z4036,Z579,Z579⟩,(R u96 Z1408 96),(R Z2275 u106 106),(R u96 Z3300 96)⟩,⟨⟨(R u96 Z784 96),Z4158,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1566 96),(R u57 (R u50 Z2496 50) 57),Z3509⟩,⟨Z986,Z1799,(R u50 Z2764 50),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1035,Z1849,Z2806⟩,⟨⟨(R u1 Z386 1),Z3964,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1212,Z2033,Z2910⟩,⟨⟨Z633,Z4063,Z633,Z633⟩,Z1462,(R u46 Z2343 46),Z3335⟩,⟨Z866,(R u96 Z1629 96),Z2630,Z3579⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3880,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1074 6),Z1890,Z2829⟩,⟨⟨(R Z473 u106 106),Z3984,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1294 u58 58),(R u57 (R u42 Z2070 42) 57),(R Z3103 u123 123)⟩,⟨⟨(R u7 Z691 7),Z4088,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1509 96),(R u107 Z2414 107),Z3385⟩,⟨Z916,Z1693,Z2693,Z3652⟩⟩,⟨⟨⟨Z189,Z3912,Z189,Z189⟩,(R u7 Z1120 7),(R u70 Z1941 70),Z2853⟩,⟨⟨Z527,Z4016,Z527,Z527⟩,(R Z1373 u123 123),(R (R u107 Z2221 107) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4139,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1547,(R (R Z2460 u44 44) u64 64),Z3470⟩,⟨Z951,(R Z1772 u43 43),Z2742,Z3712⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3940,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1156 71),(R u71 Z1991 71),Z2888⟩,⟨⟨Z590,Z4043,Z590,Z590⟩,(R u96 Z1412 96),Z2289,(R u96 Z3306 96)⟩,⟨⟨(R u1 Z798 1),(R Z4162 u60 60),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1571,(R u57 Z2503 57),Z3517⟩,⟨Z992,(R (R Z1824 u44 44) u52 52),Z2768,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,Z1860,Z2811⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3971,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1226 57),Z2040,(R u57 Z2928 57)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4072,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1478 u125 125),Z2382,Z3351⟩,⟨Z882,(R u96 Z1636 96),(R (R Z2644 u113 113) u123 123),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1091 70),(R Z1901 u69 69),Z2836⟩,⟨⟨(R Z496 u43 43),Z3997,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1322,(R u57 Z2083 57),(R u122 Z3202 122)⟩,⟨⟨(R u7 Z700 7),Z4107,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1513,(R u107 Z2419 107),Z3424⟩,⟨Z926,(R u50 Z1705 50),(R Z2697 u114 114),Z3658⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3923,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1127 7),(R Z1952 u110 110),Z2857⟩,⟨⟨(R Z553 u44 44),Z4027,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1378,(R u107 Z2256 107),Z3291⟩,⟨⟨Z739,(R Z4144 u60 60),Z739,Z739⟩,Z1553,(R Z2482 u110 110),Z3486⟩,⟨(R Z974 u52 52),(R u107 Z1777 107),(R (R Z2751 u113 113) u125 125),Z3756⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3946,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1176,(R u71 Z1999 71),Z2892⟩,⟨⟨Z609,Z4047,Z609,Z609⟩,(R u96 Z1418 96),(R (R Z2326 u110 110) u125 125),(R u96 Z3310 96)⟩,⟨⟨(R u65 Z821 65),(R Z4166 u60 60),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1579,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3546⟩,⟨Z1000,Z1830,Z2781,Z3803⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,Z35,Z35⟩,(R Z1053 u69 69),(R Z1876 u5 5),Z2815⟩,⟨⟨Z433,Z3975,Z433,Z433⟩,Z1269,Z2048,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u70 Z661 70),Z4076,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1486,Z2396,Z3372⟩,⟨Z898,Z1640,Z2679,Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3898,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1100 70),(R u6 Z1912 6),Z2841⟩,⟨⟨Z506,Z4007,Z506,Z506⟩,(R Z1344 u59 59),(R (R (R u42 Z2141 42) u44 44) u58 58),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4111,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1519 96),Z2424,Z3433⟩,⟨Z933,(R Z1742 u114 114),Z2707,Z3668⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3931,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1142 71),(R u7 Z1967 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z574,Z4031,Z574,Z574⟩,(R u96 Z1402 96),Z2266,Z3296⟩,⟨⟨(R u96 Z771 96),Z4154,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1562 96),Z2486,Z3500⟩,⟨Z978,Z1784,Z2755,Z3776⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3950,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1191 96),(R u71 Z2004 71),Z2899⟩,⟨⟨Z616,Z4054,Z616,Z616⟩,Z1425,(R u46 Z2332 46),Z3319⟩,⟨Z845,(R u96 Z1616 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3566⟩,⟨Z1004,Z1834,Z2788,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3828,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1027 u5 5),Z1844,(R Z2802 u114 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3961,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1202,Z2023,Z2907⟩,⟨⟨(R Z627 u69 69),(R Z4060 u60 60),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u61 61),(R u46 (R u42 Z2340 42) 46),Z3328⟩,⟨(R u50 Z858 50),(R u96 Z1624 96),(R (R Z2619 u52 52) u59 59),Z3574⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3876,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1069 6),Z1884,Z2821⟩,⟨⟨Z459,Z3981,Z459,Z459⟩,(R Z1291 u58 58),Z2060,(R u122 Z3093 122)⟩,⟨⟨(R Z682 u110 110),Z4085,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1500,Z2411,Z3380⟩,⟨Z907,(R u65 Z1673 65),Z2690,Z3642⟩⟩,⟨⟨⟨Z164,Z3906,Z164,Z164⟩,(R u7 Z1113 7),(R u46 (R u6 Z1925 6) 46),Z2847⟩,⟨⟨(R u107 Z516 107),Z4012,(R u107 Z516 107),(R u107 Z516 107)⟩,(R (R Z1370 u89 89) u123 123),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3257⟩,⟨⟨(R u71 Z723 71),Z4136,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,(R u46 Z2437 46),Z3443⟩,⟨Z945,Z1749,Z2729,Z3707⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3936,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1152 71),(R u7 Z1977 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z580,Z4039,Z580,Z580⟩,Z1409,Z2276,(R u96 Z3303 96)⟩,⟨⟨Z787,(R Z4159 u60 60),Z787,Z787⟩,(R u96 Z1567 96),(R u57 (R u50 Z2497 50) 57),Z3510⟩,⟨Z987,Z1800,(R u50 Z2765 50),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z1850,Z2807⟩,⟨⟨(R u65 Z396 65),Z3967,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1220 57),Z2035,Z2911⟩,⟨⟨(R u6 Z635 6),Z4068,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1468,(R u46 Z2345 46),Z3337⟩,⟨Z872,(R u96 Z1633 96),Z2639,Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1076 6),Z1892,Z2833⟩,⟨⟨Z474,Z3985,Z474,Z474⟩,(R Z1295 u58 58),(R u57 (R u42 Z2072 42) 57),Z3158⟩,⟨⟨(R u7 Z694 7),Z4089,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1510 96),(R u107 Z2415 107),Z3386⟩,⟨Z921,(R u50 Z1696 50),(R Z2694 u114 114),Z3653⟩⟩,⟨⟨⟨Z190,Z3916,Z190,Z190⟩,(R u7 Z1122 7),(R u70 Z1944 70),Z2854⟩,⟨⟨(R Z550 u44 44),Z4017,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1374 u89 89) u123 123),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R Z3261 u125 125)⟩,⟨⟨(R u71 Z730 71),Z4141,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1549,Z2470,Z3472⟩,⟨Z952,Z1773,(R (R Z2747 u113 113) u125 125),Z3713⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3943,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1158,(R u71 Z1993 71),Z2889⟩,⟨⟨Z596,Z4044,Z596,Z596⟩,(R u96 Z1413 96),Z2317,Z3307⟩,⟨⟨(R u1 Z804 1),Z4163,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1572,(R u57 Z2505 57),Z3519⟩,⟨Z995,(R (R Z1825 u44 44) u52 52),(R u50 Z2770 50),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1045,Z1866,Z2812⟩,⟨⟨Z421,Z3972,Z421,Z421⟩,(R u57 Z1229 57),Z2042,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z650 6),Z4073,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1479 u89 89) u125 125),Z2385,Z3352⟩,⟨(R Z895 u114 114),(R u96 Z1637 96),(R Z2645 u123 123),Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1093 70),(R Z1902 u69 69),Z2838⟩,⟨⟨(R Z500 u43 43),Z3998,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1327,(R u46 (R u42 Z2122 42) 46),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4108,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1516,(R u107 Z2420 107),Z3425⟩,⟨Z928,(R u50 (R u42 Z1707 42) 50),(R Z2699 u114 114),Z3660⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3924,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1129 7),Z1958,Z2858⟩,⟨⟨Z554,Z4028,Z554,Z554⟩,Z1383,(R u107 Z2257 107),Z3292⟩,⟨⟨(R Z760 u32 32),Z4145,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1555 u32 32),(R Z2483 u110 110),Z3488⟩,⟨(R Z975 u52 52),Z1778,(R (R Z2752 u113 113) u125 125),Z3762⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3947,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1184 u32 32),(R u71 Z2000 71),Z2896⟩,⟨⟨Z610,Z4048,Z610,Z610⟩,(R u96 Z1419 96),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3311⟩,⟨⟨(R u65 Z824 65),Z4167,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1586,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3550⟩,⟨Z1001,Z1831,Z2782,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3868,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1060 6),Z1879,Z2817⟩,⟨⟨(R u42 Z437 42),Z3976,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1272,Z2049,(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨⟨(R u70 Z664 70),Z4078,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1487,Z2398,Z3373⟩,⟨Z900,(R u1 Z1644 1),Z2680,Z3610⟩⟩,⟨⟨⟨Z141,Z3901,Z141,Z141⟩,(R u70 Z1102 70),(R u46 (R u6 Z1914 6) 46),Z2843⟩,⟨⟨(R u107 Z507 107),Z4008,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1345 u59 59),(R u107 Z2201 107),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4112,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1520 96),(R u107 Z2425 107),Z3434⟩,⟨Z935,(R (R Z1743 u106 106) u114 114),Z2713,Z3670⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3932,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1144 71),(R u7 Z1968 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z576,Z4032,Z576,Z576⟩,Z1405,Z2267,(R u96 Z3297 96)⟩,⟨⟨(R u96 Z775 96),(R Z4155 u60 60),(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1563 96),(R Z2487 u110 110),Z3501⟩,⟨Z979,(R u107 Z1786 107),(R u50 Z2758 50),Z3778⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3951,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1194 96),Z2005,Z2901⟩,⟨⟨Z618,Z4055,Z618,Z618⟩,Z1428,(R u46 (R u42 Z2334 42) 46),Z3320⟩,⟨Z847,(R u96 Z1618 96),Z2594,Z3568⟩,⟨Z1009,Z1837,Z2793,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1032,Z1847,(R Z2804 u114 114)⟩,⟨⟨Z368,Z3962,Z368,Z368⟩,(R u96 Z1204 96),Z2025,Z2908⟩,⟨⟨(R Z628 u69 69),Z4061,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1454 u61 61),(R u46 (R u42 Z2341 42) 46),Z3331⟩,⟨(R u50 Z860 50),(R u96 Z1625 96),Z2626,Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3877,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1071 6),Z1886,Z2823⟩,⟨⟨(R Z469 u106 106),Z3982,(R Z469 u106 106),(R Z469 u106 106)⟩,(R Z1292 u58 58),Z2061,Z3095⟩,⟨⟨Z686,Z4086,Z686,Z686⟩,(R Z1505 u32 32),Z2412,Z3382⟩,⟨Z911,(R u65 Z1679 65),Z2691,Z3644⟩⟩,⟨⟨⟨Z187,Z3908,Z187,Z187⟩,(R u7 Z1116 7),(R u70 Z1935 70),Z2849⟩,⟨⟨(R u107 Z519 107),Z4013,(R u107 Z519 107),(R u107 Z519 107)⟩,(R (R Z1371 u89 89) u123 123),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),(R Z4137 u60 60),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1545,(R u46 Z2439 46),Z3446⟩,⟨Z947,Z1752,Z2730,Z3708⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3937,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),(R u7 Z1978 7),Z2886⟩,⟨⟨Z583,Z4040,Z583,Z583⟩,Z1410,(R u46 Z2280 46),Z3304⟩,⟨⟨Z792,Z4160,Z792,Z792⟩,(R u96 Z1569 96),(R u57 Z2499 57),Z3512⟩,⟨Z989,(R (R Z1820 u44 44) u52 52),(R u50 Z2766 50),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,Z1851,Z2808⟩,⟨⟨(R u65 Z399 65),Z3968,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1223 57),Z2038,(R u57 Z2926 57)⟩,⟨⟨(R u6 Z641 6),Z4069,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1476 u89 89) u125 125),(R u46 (R u42 Z2346 42) 46),Z3339⟩,⟨Z873,(R u96 Z1634 96),(R (R Z2641 u113 113) u123 123),Z3586⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1086 70),Z1895,Z2834⟩,⟨⟨Z477,Z3987,Z477,Z477⟩,(R u122 Z1315 122),(R u57 (R u42 Z2074 42) 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4104,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1511 96),Z2416,Z3388⟩,⟨Z924,(R u50 (R u42 Z1701 42) 50),(R Z2695 u114 114),Z3654⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3921,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1124 7),(R u70 Z1947 70),Z2855⟩,⟨⟨(R Z551 u44 44),Z4023,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1375,(R u107 Z2254 107),(R Z3262 u123 123)⟩,⟨⟨(R u71 Z732 71),Z4142,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1550,Z2471,Z3477⟩,⟨Z972,(R u107 Z1774 107),(R (R Z2748 u113 113) u125 125),Z3715⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3944,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1163,(R u71 Z1994 71),Z2890⟩,⟨⟨Z599,(R Z4045 u60 60),Z599,Z599⟩,(R u96 Z1414 96),(R (R (R Z2323 u105 105) u110 110) u125 125),(R u96 Z3308 96)⟩,⟨⟨(R u1 Z811 1),Z4164,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1575,(R u50 Z2548 50),Z3524⟩,⟨Z998,Z1828,(R u50 Z2771 50),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1048,Z1869,Z2813⟩,⟨⟨Z424,(R Z3973 u60 60),Z424,Z424⟩,(R u57 Z1232 57),Z2043,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),(R Z4074 u60 60),(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R (R Z1480 u89 89) u125 125),Z2390,Z3353⟩,⟨(R Z896 u114 114),(R u96 Z1638 96),(R (R Z2646 u113 113) u123 123),Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1097 70),Z1905,Z2839⟩,⟨⟨Z501,Z3999,Z501,Z501⟩,Z1333,(R u46 (R u42 Z2124 42) 46),Z3211⟩,⟨⟨(R u7 Z703 7),Z4109,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,(R u107 Z2421 107),Z3427⟩,⟨Z929,(R u50 (R u42 Z1710 42) 50),Z2700,Z3661⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3928,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1130 7),(R u7 Z1962 7),Z2859⟩,⟨⟨Z560,(R Z4029 u60 60),Z560,Z560⟩,Z1389,(R u107 Z2258 107),(R u96 Z3294 96)⟩,⟨⟨(R Z763 u32 32),Z4146,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1558 u32 32),(R Z2484 u110 110),Z3491⟩,⟨(R Z976 u52 52),(R u107 Z1780 107),Z2753,Z3763⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3948,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1187 u32 32),(R u71 Z2002 71),Z2897⟩,⟨⟨Z612,Z4049,Z612,Z612⟩,(R u96 Z1420 96),(R (R Z2328 u105 105) u125 125),Z3317⟩,⟨(R u65 Z830 65),(R u96 Z1614 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3563⟩,⟨Z1002,Z1832,Z2783,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3873,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1063 6),Z1880,Z2818⟩,⟨⟨(R u42 Z440 42),Z3977,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1274,Z2051,(R u122 Z3089 122)⟩,⟨⟨(R u70 Z667 70),Z4081,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1488,(R Z2404 u43 43),Z3375⟩,⟨Z902,(R u1 Z1647 1),Z2681,Z3613⟩⟩,⟨⟨⟨Z161,Z3902,Z161,Z161⟩,(R u70 Z1103 70),(R u6 Z1915 6),Z2844⟩,⟨⟨(R u107 Z510 107),(R Z4009 u60 60),(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1346 u59 59),(R u107 Z2203 107),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4132,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1522 96),(R u107 Z2427 107),Z3437⟩,⟨Z937,(R (R Z1744 u106 106) u114 114),(R Z2721 u61 61),Z3689⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3933 u60 60),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1146 71),(R u7 Z1971 7),(R Z2882 u52 52)⟩,⟨⟨Z577,Z4033,Z577,Z577⟩,(R u96 Z1406 96),Z2268,Z3298⟩,⟨⟨(R u96 Z777 96),Z4156,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1564 96),(R u57 (R u50 Z2490 50) 57),Z3505⟩,⟨Z981,(R u107 Z1789 107),(R u50 Z2759 50),Z3780⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3952,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1196,Z2011,Z2902⟩,⟨⟨Z619,Z4057,Z619,Z619⟩,Z1430,(R u46 (R u42 Z2335 42) 46),Z3321⟩,⟨(R u50 Z849 50),(R u96 Z1620 96),(R (R Z2615 u52 52) u59 59),Z3569⟩,⟨Z1019,Z1839,Z2794,Z3824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
