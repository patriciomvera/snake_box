import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 1089656) (lf 286727) (lf 286727)) (lf 1384489) (lf 292768064398032928) (lf 7248560164)) (node (node (lf 1695919) (lf 1187960) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 40136872591368) (lf 69826572574799)) (node (node (lf 88520954929289) (lf 131953878499386) (lf 88520954929289) (lf 88520954929289)) (lf 103366442524836) (lf 16040730831) (lf 8523595838)) (node (lf 14966579351) (lf 33539064504365) (lf 52233044189267) (lf 3178813))) (node (node (node (lf 1220741) (lf 12483354682) (lf 1220741) (lf 1220741)) (lf 8560081976655523119240) (lf 9445602264933595480224) (lf 59930565173291)) (node (node (lf 1812127763) (lf 10201530392) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 8560262142083443753096) (lf 131407344681134)) (node (node (lf 10404369013426501156891) (lf 15034024008) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339772813353) (lf 123709085556937) (lf 3178761)) (node (lf 8264866511433774596240) (lf 106115557187757) (lf 51133398294605) (lf 3342663))) (node (node (node (lf 9740205152083120300038) (lf 983047) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129205167055019) (lf 46734143692867) (lf 7584194667)) (node (node (lf 46732801155093) (lf 12080037940) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833321) (lf 981897982156300482) (lf 141303419347177)) (node (node (lf 2214830101) (lf 14630568026) (lf 2214830101) (lf 2214830101)) (lf 94300641436780481776779288) (lf 51132995510293) (lf 3195157)) (node (lf 1351717) (lf 9298023808194401697964) (lf 123710025195727) (lf 3318163))) (node (node (node (lf 253969) (lf 12885426193) (lf 253969) (lf 253969)) (lf 11879686315) (lf 954875284611965060) (lf 132507057873101)) (node (node (lf 1237015) (lf 14227767350) (lf 1237015) (lf 1237015)) (lf 33538930286643) (lf 14027432133) (lf 2072701)) (node (node (lf 4228128799) (lf 1032294) (lf 4228128799) (lf 4228128799)) (lf 279256166205571098) (lf 1827015) (lf 3309861)) (node (lf 810742502000967812) (lf 34638576148511) (lf 9445746397715736690848) (lf 1106053)))) (node (node (node (node (lf 1161964990027153414) (lf 1187847) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 252227970163589156) (lf 106115691323553) (lf 61029808136231)) (node (node (lf 270353) (lf 1187966) (lf 270353) (lf 270353)) (lf 7449600047) (lf 128107132035271) (lf 61030076833839)) (node (node (lf 6789122479188201341064) (lf 109964048269376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 14966972615) (lf 141304224555201)) (node (lf 35736342732825) (lf 68723570860061) (lf 52232909905947) (lf 3162431))) (node (node (node (lf 73735) (lf 13422878792) (lf 73735) (lf 73735)) (lf 1400875) (lf 4765294659) (lf 486447590205374506)) (node (node (lf 5570256915) (lf 11274731560) (lf 5570256915) (lf 5570256915)) (lf 62125695672361) (lf 12175256455500821782594) (lf 62129856716849)) (node (node (lf 120407060603027) (lf 13422755912) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558553) (lf 8265082710607389065360) (lf 3195149)) (node (lf 2885984291) (lf 103916399665309) (lf 68725718605853) (lf 3293515))) (node (node (node (lf 7379454313395251101828) (lf 1032199) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944578930204834) (lf 46734412161093) (lf 7315742797)) (node (node (lf 10182981059645553156114) (lf 116560312827956) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8855234388183685070992) (lf 5167996997) (lf 141303419314385)) (node (node (lf 6241361941) (lf 138553095848026) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 414377900465750036) (lf 3211543)) (node (lf 3557072931) (lf 9298023808193998979228) (lf 14967070927) (lf 3244397))) (node (node (node (lf 647175) (lf 14227767313) (lf 647175) (lf 647175)) (lf 11879686309) (lf 12027628456416746422278) (lf 139104396091597)) (node (node (lf 10268893331) (lf 15704342582) (lf 10268893331) (lf 10268893331)) (lf 29140480991253) (lf 1695823) (lf 8389361724)) (node (node (lf 6375596059) (lf 15704506474) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 122060287819926) (lf 3162411)) (node (lf 30239724216359) (lf 69823216672815) (lf 811075) (lf 11275378728)))) (node (node (node (node (lf 1204359) (lf 10201653272) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 106115557105825) (lf 60480052314150)) (node (node (lf 1319057) (lf 102264782405656) (lf 1319057) (lf 1319057)) (lf 16040468655) (lf 128106595131529) (lf 69826438291503)) (node (node (lf 7969822190145161576584) (lf 12885737536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638307581975) (lf 62127843434569) (lf 141304157438144)) (node (lf 106113677910169) (lf 68723839311917) (lf 414381199000682522) (lf 3195205))) (node (node (node (lf 1122439) (lf 1835015) (lf 1122439) (lf 1122439)) (lf 10994736881380318609451) (lf 5570617411) (lf 130307900137643)) (node (node (lf 10403111059) (lf 119858042454056) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 129206509478091) (lf 62129789599792)) (node (node (lf 120409073901723) (lf 15034122324) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136281) (lf 5704933443) (lf 3326221)) (node (lf 6644097059) (lf 106115557138605) (lf 12839492372788972978204) (lf 3244369))) (node (node (node (lf 368669) (lf 11274616849) (lf 368669) (lf 368669)) (lf 4094009387) (lf 11953868503918762827842) (lf 7584194637)) (node (node (lf 117108525670547) (lf 128654940913716) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 6241787981) (lf 8892402629997261095088)) (node (node (lf 12684861595) (lf 16107962480) (lf 12684861595) (lf 12684861595)) (lf 105565532782744) (lf 118761551593620) (lf 3195163)) (node (lf 3557138469) (lf 35738356244511) (lf 141302345490641) (lf 3211631))) (node (node (node (lf 1302673) (lf 1835153) (lf 1302673) (lf 1302673)) (lf 15906218149) (lf 13893181639) (lf 1080994218401956012)) (node (node (lf 18143619768341) (lf 1032246) (lf 18143619768341) (lf 18143619768341)) (lf 33538661720085) (lf 5302214727) (lf 140754468831420)) (node (node (lf 10805829787) (lf 16912449656) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 15101272265) (lf 3309867)) (node (lf 56628540203047) (lf 106115691405471) (lf 6913024035) (lf 12885991488)))) (node (node (node (node (lf 1597587) (lf 12080701492) (lf 1597587) (lf 1597587)) (lf 128105521160357) (lf 141300197630113) (lf 15638003880)) (node (node (lf 1543675923) (lf 15033630744) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 7969930299079227113608) (lf 132507192090799)) (node (node (lf 50031738740763) (lf 138551351017536) (lf 50031738740763) (lf 50031738740763)) (lf 279253966913847318) (lf 114912858317001) (lf 3195139)) (node (lf 123705863938201) (lf 95507501207548606221221916) (lf 14899962010) (lf 3162439))) (node (node (node (lf 1122313) (lf 15704342535) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 13624713411) (lf 1071986469458493610)) (node (node (lf 46730922074131) (lf 131952670539816) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 120410416439491) (lf 132507192107217)) (node (node (lf 1286173) (lf 14228062292) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 1744981) (lf 3260687)) (node (lf 11208532131) (lf 139101174472861) (lf 69825364451359) (lf 3342685))) (node (node (node (lf 1417373) (lf 442385) (lf 1417373) (lf 1417373)) (lf 7315267629) (lf 117111747322053) (lf 8389501005)) (node (node (lf 117110136316053) (lf 12080627764) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 7315628109) (lf 811091)) (node (node (lf 846764701413228692) (lf 15704342630) (lf 846764701413228692) (lf 846764701413228692)) (lf 34638576115755) (lf 118761551593620) (lf 3277089)) (node (lf 99517413499043) (lf 69823350956087) (lf 1153045214564909264) (lf 3252619))) (node (node (node (lf 1433735) (lf 15704662122) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 44535120453701) (lf 69826572574827)) (node (node (lf 252219172996694024) (lf 119859250413626) (lf 252219172996694024) (lf 252219172996694024)) (lf 270245118056103956) (lf 7449731143) (lf 140754468831420)) (node (lf 10671579287) (lf 35738222026805) (lf 123709622493337) (lf 3309873)) (node (lf 96218610196643) (lf 105015844126878) (lf 7315677221) (lf 1835141))))) (node (node (node (node (node (lf 286739) (lf 16912523388) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 292766964886405152) (lf 6577225764)) (node (node (lf 927837191354318982) (lf 16912449553) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468971) (lf 43985364631560) (lf 69826572574767)) (node (node (lf 119307817394327) (lf 12483231802) (lf 119307817394327) (lf 119307817394327)) (lf 103366442524820) (lf 13893198023) (lf 69826371108926)) (node (lf 14966841503) (lf 33539064504349) (lf 52233044189259) (lf 3195197))) (node (node (node (lf 1351813) (lf 12885426183) (lf 1351813) (lf 1351813)) (lf 8560118005452542083208) (lf 9445602264933327044768) (lf 61030076801067)) (node (node (lf 3422740499) (lf 138548666662936) (lf 3422740499) (lf 3422740499)) (lf 35737416622121) (lf 1663051) (lf 1974385)) (node (node (lf 102815008792731) (lf 13422608456) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 132505178579145) (lf 3211529)) (node (lf 8265006124671624741008) (lf 106115557187741) (lf 68725718605909) (lf 3162443))) (node (node (node (lf 110512261243017) (lf 1106040) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 4899512387) (lf 68727060930667)) (node (node (lf 46732801187861) (lf 102266661453876) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 1053955576194228418) (lf 132507057856721)) (node (node (lf 4093911069) (lf 128657491050586) (lf 4093911069) (lf 4093911069)) (lf 106115288703145) (lf 50583239802948) (lf 3227925)) (node (lf 24741763391523) (lf 9298023808194401697948) (lf 123710025195679) (lf 3342687))) (node (node (node (lf 385041) (lf 12886089792) (lf 385041) (lf 385041)) (lf 11611234469) (lf 1630279) (lf 132507057873069)) (node (node (lf 30238247673875) (lf 14630469686) (lf 30238247673875) (lf 30238247673875)) (lf 31339638579237) (lf 15906513101) (lf 68726792364093)) (node (node (lf 6375612447) (lf 131957099724906) (lf 6375612447) (lf 6375612447)) (lf 270248416591036442) (lf 14966907031) (lf 3227943)) (node (lf 1368103) (lf 69823216705591) (lf 1153045214162190496) (lf 1089553)))) (node (node (node (node (lf 1204357) (lf 1105937) (lf 1204357) (lf 1204357)) (lf 252224121671548936) (lf 141300197744801) (lf 60480052543558)) (node (node (lf 401425) (lf 92369177608216) (lf 401425) (lf 401425)) (lf 11879702699) (lf 128106595147913) (lf 69826438324303)) (node (node (lf 7969714099905612644488) (lf 116561118134336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638441930791) (lf 16040845519) (lf 141303419248833)) (node (lf 10625473221738958618640) (lf 35738221977645) (lf 423388948615282762) (lf 3277119))) (node (node (node (lf 188423) (lf 14227767303) (lf 188423) (lf 188423)) (lf 58827831894059) (lf 5033730115) (lf 495454789460115498)) (node (node (lf 3025491222364862709779) (lf 102265856147496) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62126769446957) (lf 12175328513094859710530) (lf 62129722499121)) (node (node (lf 120409073885339) (lf 138551887888456) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023607) (lf 8855378520966094717072) (lf 3244301)) (node (lf 3422855203) (lf 139100906021045) (lf 68725718556749) (lf 3342667))) (node (node (node (lf 237585) (lf 1106046) (lf 237585) (lf 237585)) (lf 1417261) (lf 5167980613) (lf 7315742765)) (node (node (lf 99516071190675) (lf 119858847760436) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 6241755211) (lf 141303419314353)) (node (node (lf 6241624093) (lf 14630764634) (lf 6241624093) (lf 6241624093)) (lf 105565532881064) (lf 50583239688212) (lf 3227927)) (node (lf 29140078370853) (lf 1564735) (lf 14967070879) (lf 3309933))) (node (node (node (lf 385055) (lf 14228267092) (lf 385055) (lf 385055)) (lf 12685025453) (lf 12027736546106405347334) (lf 139104396091565)) (node (node (lf 10671562903) (lf 16107044918) (lf 10671562903) (lf 10671562903)) (lf 33538930286629) (lf 5436465223) (lf 68726725247036)) (node (node (lf 4228112407) (lf 16107110512) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 15101272277) (lf 3195179)) (node (lf 56628003282983) (lf 69823216672799) (lf 811043) (lf 12080685108)))) (node (node (node (node (lf 1335431) (lf 11274616839) (lf 1335431) (lf 1335431)) (lf 128104984289447) (lf 141300197728433) (lf 132506789159081)) (node (node (lf 1450129) (lf 105563317338136) (lf 1450129) (lf 1450129)) (lf 11745452199) (lf 128107668971721) (lf 110620845065368920025317422)) (node (node (lf 7969822190145161560200) (lf 128655746220096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253966913945638) (lf 62127843418185) (lf 141303352131776)) (node (lf 123705863954585) (lf 68723839311901) (lf 423388398255423514) (lf 3227973))) (node (node (node (lf 1237127) (lf 1835143) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 5570650179) (lf 131407411765419)) (node (node (lf 84672462880915) (lf 15033761832) (lf 84672462880915) (lf 84672462880915)) (lf 91882494649641645491191824) (lf 120410282221763) (lf 62129655382064)) (node (node (lf 120409073868947) (lf 14227914836) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542185) (lf 5704933395) (lf 3162383)) (node (lf 3422904355) (lf 106115557138589) (lf 12839492372788570325020) (lf 3342673))) (node (node (node (lf 630813) (lf 11275477032) (lf 630813) (lf 630813)) (lf 7315234859) (lf 112713432342723) (lf 7584194605)) (node (node (lf 117110136283283) (lf 131953475846196) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 7315529805) (lf 9445818464107209818288)) (node (node (lf 10805813397) (lf 1835128) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 14497259668) (lf 3244315)) (node (lf 10773132750418941878306) (lf 69823350956091) (lf 123710025113761) (lf 3285391))) (node (node (node (lf 1433745) (lf 835601) (lf 1433745) (lf 1433745)) (lf 15906349229) (lf 13893165251) (lf 1135039063399170220)) (node (node (lf 18143619768329) (lf 105565599039546) (lf 18143619768329) (lf 18143619768329)) (lf 270246767524986916) (lf 6375989323) (lf 17181941948)) (node (node (lf 10805829783) (lf 1032312) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 15101272217) (lf 3178801)) (node (lf 88858040197222780681601030) (lf 105565935583406) (lf 7181459523) (lf 13422862408)))) (node (node (node (node (lf 1597603) (lf 442375) (lf 1597603) (lf 1597603)) (lf 128105521225897) (lf 7121298999747529801888) (lf 1925227)) (node (node (lf 1812111379) (lf 10201382936) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 8560226109437932765320) (lf 131957436268750)) (node (node (lf 50031738707987) (lf 12885934144) (lf 50031738707987) (lf 50031738707987)) (lf 279253416822489110) (lf 123709085573321) (lf 3219847)) (node (lf 123708011454621) (lf 95509714830349899919622172) (lf 122060489179290) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 15704580202) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 13624729795) (lf 129758144315562)) (node (node (lf 46732801122323) (lf 11275272232) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 129206509461699) (lf 141303419363561)) (node (node (lf 1946378261) (lf 138552693194836) (lf 1946378261) (lf 1946378261)) (lf 66524816023593) (lf 51132995625029) (lf 3293455)) (node (lf 11476967587) (lf 139100905971885) (lf 1576312102422429726) (lf 3162463))) (node (node (node (lf 1679517) (lf 1187894) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 918844288368394372) (lf 8389500973)) (node (node (lf 117110136348821) (lf 12482723894) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 14027432139) (lf 811059)) (node (node (lf 1302559) (lf 16107044966) (lf 1302559) (lf 1302559)) (lf 2287666513556575436826) (lf 1827033) (lf 3178789)) (node (lf 99517413531813) (lf 69823350956079) (lf 1013431976446263456) (lf 3187075))) (node (node (node (lf 1695879) (lf 16107044881) (lf 1695879) (lf 1695879)) (lf 4228259887) (lf 40136939708425) (lf 69826572574823)) (node (node (lf 252219172996677640) (lf 15033909306) (lf 252219172996677640) (lf 252219172996677640)) (lf 270246767524872212) (lf 7449862223) (lf 69826438225983)) (node (lf 12819095707) (lf 35738222026797) (lf 119311307448473) (lf 3162419)) (node (lf 92370185240710) (lf 1581121) (lf 6644342821) (lf 1089638))))) (node (node (node (node (node (lf 548883) (lf 1089662) (lf 548883) (lf 548883)) (lf 26940786663433) (lf 141300197744829) (lf 7248314404)) (node (node (lf 1187857) (lf 16912621692) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 43985364615176) (lf 69826438324327)) (node (node (lf 88520954912905) (lf 138550948364346) (lf 88520954912905) (lf 88520954912905)) (lf 101167217803412) (lf 14966972619) (lf 141304224686305)) (node (lf 1318945) (lf 68723570860085) (lf 52233044189211) (lf 3277117))) (node (node (node (lf 1613957) (lf 12886007872) (lf 1613957) (lf 1613957)) (lf 8560118009301034123400) (lf 9445602263833815416992) (lf 495455339820105802)) (node (node (lf 5570224147) (lf 10201579544) (lf 5570224147) (lf 5570224147)) (lf 62126769446959) (lf 50033081278531) (lf 62129856946257)) (node (node (lf 120407194837147) (lf 128656283091016) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136309) (lf 132506252353741) (lf 3227913)) (node (lf 1335331) (lf 139101174472891) (lf 51133398294557) (lf 3195211))) (node (node (node (lf 6198790635083801870468) (lf 16912449543) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 837765199746654370) (lf 5167947843) (lf 62129722712109)) (node (node (lf 10182836931263069331474) (lf 105565196386356) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 132504104607913) (lf 1053962173398221003) (lf 132507057856689)) (node (node (lf 6241394717) (lf 131956025983066) (lf 6241394717) (lf 6241394717)) (lf 106115288703129) (lf 50583239802900) (lf 3277077)) (node (lf 29139809902627) (lf 9298023808194401632412) (lf 15101321423) (lf 3178861))) (node (node (node (lf 647185) (lf 13422362641) (lf 647185) (lf 647185)) (lf 12684992683) (lf 56629748359235) (lf 139104127639757)) (node (node (lf 30238650343447) (lf 1835062) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834789) (lf 15906480325) (lf 8389492828)) (node (node (lf 2080595991) (lf 15704457322) (lf 2080595991) (lf 2080595991)) (lf 279255615845777434) (lf 1826967) (lf 3309863)) (node (lf 30239321546787) (lf 69823216705583) (lf 843875) (lf 1187973)))) (node (node (node (node (lf 1335429) (lf 1187975) (lf 1335429) (lf 1335429)) (lf 252227970163589128) (lf 106115557171361) (lf 60480052543526)) (node (node (lf 663569) (lf 98966247473176) (lf 663569) (lf 663569)) (lf 11879702695) (lf 128107132035269) (lf 69826438324271)) (node (node (lf 7969822190145161576596) (lf 119859653066816) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307680295) (lf 8781650092566125297862) (lf 141304157569248)) (node (lf 10625612834976808796176) (lf 35738221977629) (lf 423388948615282714) (lf 3309887))) (node (node (node (lf 319495) (lf 14228185172) (lf 319495) (lf 319495)) (lf 10994520702001000833058) (lf 5570601027) (lf 131407546245323)) (node (node (lf 10134659219) (lf 105564391079976) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 12175328519692063703115) (lf 62129789829200)) (node (node (lf 102815008776339) (lf 13422805064) (lf 102815008776339) (lf 102815008776339)) (lf 31339772715033) (lf 8855446076609906966672) (lf 3260685)) (node (lf 2886000675) (lf 139100906021037) (lf 68725718556701) (lf 3178833))) (node (node (node (lf 368657) (lf 10200743953) (lf 368657) (lf 368657)) (lf 3288703019) (lf 5704851525) (lf 68726792478797)) (node (node (lf 117108257235091) (lf 15033860148) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 7315497035) (lf 9445818464107210014928)) (node (node (lf 10805813403) (lf 1835110) (lf 10805813403) (lf 10805813403)) (lf 105565532881048) (lf 119311307415701) (lf 3277079)) (node (lf 3020234789) (lf 35738356244535) (lf 1008928926708908190) (lf 3342701))) (node (node (node (lf 647199) (lf 14630920282) (lf 647199) (lf 647199)) (lf 15906250925) (lf 12027736546106338197510) (lf 1135039063399416012)) (node (node (lf 711652314142883974) (lf 983094) (lf 711652314142883974) (lf 711652314142883974)) (lf 33538930286613) (lf 6376005711) (lf 141304224653501)) (node (node (lf 6375596055) (lf 138554572243056) (lf 6375596055) (lf 6375596055)) (lf 104466222637226) (lf 14564368585) (lf 3244331)) (node (lf 56628540153895) (lf 96111964126363120197550110) (lf 7181492323) (lf 1089590)))) (node (node (node (node (lf 1597575) (lf 11275395112) (lf 1597575) (lf 1597575)) (lf 128105521160359) (lf 141300197728417) (lf 16108036296)) (node (node (lf 1712273) (lf 116558433779736) (lf 1712273) (lf 1712273)) (lf 12819226795) (lf 128107668906121) (lf 110621361574202983892762670)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 279253966913945622) (lf 12396576851988690042896) (lf 3162371)) (node (lf 123708011454623) (lf 68723570810925) (lf 122610245001371) (lf 3293509))) (node (node (node (lf 1368199) (lf 835591) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 3615931174303144902723) (lf 130857723322570)) (node (node (lf 1220629) (lf 11275124776) (lf 1220629) (lf 1220629)) (lf 91882494649641645356941328) (lf 129206375243971) (lf 132507192107241)) (node (node (lf 837756402579759250) (lf 128657088397396) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023605) (lf 6107586627) (lf 3211535)) (node (lf 6644129827) (lf 139101174472885) (lf 1826911) (lf 3195229))) (node (node (node (lf 630829) (lf 12080021521) (lf 630829) (lf 630829)) (lf 3288703013) (lf 117111478853827) (lf 68727060930637)) (node (node (lf 99516339658901) (lf 12080578612) (lf 99516339658901) (lf 99516339658901)) (lf 3691405347) (lf 6241755205) (lf 9445818464106941382832)) (node (node (lf 12684894365) (lf 16913268860) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 118761551593620) (lf 3277083)) (node (lf 95119098552483) (lf 35738356211759) (lf 141302345490593) (lf 3309935))) (node (node (node (lf 1695889) (lf 1187942) (lf 1695889) (lf 1695889)) (lf 8707709976289488486564) (lf 927851487757353094) (lf 1957999)) (node (node (lf 18143619751945) (lf 109963645616186) (lf 18143619751945) (lf 18143619751945)) (lf 270246767524986900) (lf 7449731147) (lf 140754468831420)) (node (node (lf 12819112095) (lf 16912466044) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 14564270233) (lf 3211569)) (node (lf 88859811084653856798556166) (lf 105565935583390) (lf 7181459491) (lf 14228168788)))) (node (node (node (node (lf 873787397950718084) (lf 1105974) (lf 873787397950718084) (lf 873787397950718084)) (lf 6789194545579406164104) (lf 9445602264933595545776) (lf 61030211084363)) (node (node (lf 3422724115) (lf 128653061865496) (lf 3422724115) (lf 3422724115)) (lf 16040583343) (lf 8560262138234951729288) (lf 131957436268718)) (node (node (lf 10404224882845128286226) (lf 116561655005256) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 132505178595529) (lf 3227907)) (node (lf 123708011454617) (lf 95509714816837451367415836) (lf 14698496154) (lf 3227975))) (node (node (node (lf 9740061028098951421958) (lf 16107044871) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 102816082649251) (lf 111063963566275) (lf 130857655943338)) (node (node (lf 29139004497941) (lf 138549740404776) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607919) (lf 129207314800843) (lf 132507192074449)) (node (node (lf 4093878299) (lf 14228111444) (lf 4093878299) (lf 4093878299)) (lf 66524816023577) (lf 51132995624981) (lf 3326223)) (node (lf 11476983971) (lf 139100905971869) (lf 1576329145188204574) (lf 3211615))) (node (node (node (lf 1679533) (lf 12482723857) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 954873085387358340) (lf 110016824881924623630434348)) (node (node (lf 6641530511650192507012) (lf 12885426230) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 92484965266054652776169490) (lf 13758980293) (lf 679987)) (node (node (lf 2214846491) (lf 983142) (lf 2214846491) (lf 2214846491)) (lf 279256166205636650) (lf 1777863) (lf 3195173)) (node (lf 774711505958748292) (lf 69823350956063) (lf 1153045214564909216) (lf 3219847))) (node (node (node (lf 1433759) (lf 16107315312) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 44535120437257) (lf 62129856897103)) (node (node (lf 88520954929301) (lf 12483084346) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447573) (lf 14027448523) (lf 8523726942)) (node (lf 14966579355) (lf 35738222026781) (lf 123709622395033) (lf 3195187)) (node (lf 95668787273862) (lf 292768064666533936) (lf 7315431461) (lf 15704563818))))) (node (node (node (node (node (lf 548899) (lf 139271) (lf 548899) (lf 548899)) (lf 26940786647049) (lf 141300197744825) (lf 61029808365607)) (node (node (lf 139273) (lf 1032209) (lf 139273) (lf 139273)) (lf 7449468967) (lf 128106595147973) (lf 61030076833871)) (node (node (lf 101715631349909) (lf 12483280954) (lf 101715631349909) (lf 101715631349909)) (lf 103366241058964) (lf 16040714443) (lf 141304224686273)) (node (lf 35736342749209) (lf 68723570860077) (lf 51133398278171) (lf 3309885))) (node (node (node (lf 1105927) (lf 13422362631) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 1597507) (lf 495455339820105770)) (node (node (lf 3422773267) (lf 98967321215016) (lf 3422773267) (lf 3422773267)) (lf 35737416605737) (lf 58829979607107) (lf 62129856946225)) (node (node (lf 102814874558611) (lf 131954818023496) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558569) (lf 132506252353737) (lf 3178765)) (node (lf 2617548835) (lf 103916399665325) (lf 68725718605901) (lf 3244363))) (node (node (node (lf 7379382255801213173892) (lf 16912539772) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053937981860438178) (lf 5704818755) (lf 8389501035)) (node (node (lf 10182981046451145187346) (lf 109963242962996) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7084346957107568115856) (lf 1679437) (lf 141303419347153)) (node (node (lf 4093878293) (lf 14630715482) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 46734747664404) (lf 3162391)) (node (lf 2751766563) (lf 9298010295745849426076) (lf 15101321375) (lf 3195245))) (node (node (node (lf 253959) (lf 13422960712) (lf 253959) (lf 253959)) (lf 15906218155) (lf 56630151028807) (lf 139104127639725)) (node (node (lf 10256524826167014998022) (lf 835638) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33538661834773) (lf 1062963875027697860) (lf 8389492796)) (node (node (lf 4228112411) (lf 138554169589866) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 1630359) (lf 3326247)) (node (lf 56627600613411) (lf 69823216705567) (lf 876643) (lf 10201636888)))) (node (node (node (node (lf 1597573) (lf 10200743943) (lf 1597573) (lf 1597573)) (lf 252227970163572744) (lf 141300197728441) (lf 56631426072614)) (node (node (lf 1187977) (lf 10200989720) (lf 1187977) (lf 1187977)) (lf 12819243183) (lf 128107668906181) (lf 69826438291535)) (node (node (lf 7969822186296669536392) (lf 15033958464) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 30239992635415) (lf 1712209) (lf 141304157569216)) (node (lf 106113677910173) (lf 68723839311925) (lf 423388948615217178) (lf 3350935))) (node (node (node (lf 581639) (lf 14630838362) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 5033746499) (lf 131407546245291)) (node (node (lf 10403094675) (lf 116559507521576) (lf 10403094675) (lf 10403094675)) (lf 91880723694654925561987088) (lf 120410416455883) (lf 62129789829168)) (node (node (lf 120407194820755) (lf 119860995244116) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136297) (lf 6107603027) (lf 3293453)) (node (lf 3422871587) (lf 139100906021021) (lf 12839352759550854397980) (lf 3211601))) (node (node (node (lf 630801) (lf 10201735192) (lf 630801) (lf 630801)) (lf 3020251173) (lf 5704884293) (lf 8389533805)) (node (node (lf 99516339626131) (lf 12080431156) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 5436448837) (lf 9445818464107210014896)) (node (node (lf 10537361557) (lf 15705309290) (lf 10537361557) (lf 10537361557)) (lf 101716906541208) (lf 14497259716) (lf 3162395)) (node (lf 3557105701) (lf 35738356244527) (lf 141302345490649) (lf 3162479))) (node (node (node (lf 9961593105864873607174) (lf 1835025) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992677) (lf 13490512067) (lf 1135039063399415980)) (node (node (lf 1253401) (lf 16912449590) (lf 1253401) (lf 1253401)) (lf 31339638464533) (lf 7449747535) (lf 17181941996)) (node (node (lf 6375858207) (lf 16107159664) (lf 6375858207) (lf 6375858207)) (lf 104466222637210) (lf 14564368537) (lf 3260715)) (node (lf 56628540137507) (lf 106115691405487) (lf 6913024067) (lf 12483338298)))) (node (node (node (node (lf 1335443) (lf 12080021511) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 106115288670369) (lf 16108036264)) (node (node (lf 1204243) (lf 119856968712216) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 8560262142083443769540) (lf 132507192090831)) (node (node (lf 50031738724379) (lf 12885884992) (lf 50031738724379) (lf 50031738724379)) (lf 252231819058266134) (lf 12396716465226540220432) (lf 3187075)) (node (lf 106113677893785) (lf 68723570810909) (lf 14899962058) (lf 3342661))) (node (node (node (lf 1630343) (lf 1106022) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 13356277955) (lf 130857723322538)) (node (node (lf 29138736029715) (lf 128654135607336) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783085) (lf 129207314784459) (lf 141303419363565)) (node (node (lf 981871590655615122) (lf 131955623329876) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119913) (lf 6107586579) (lf 3244303)) (node (lf 3615787041520735256611) (lf 139101174472877) (lf 69825364451407) (lf 3277149))) (node (node (node (lf 1207006484530167824) (lf 12080783412) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 4094042157) (lf 117111747289283) (lf 68727060930605)) (node (node (lf 117108525703317) (lf 138550545711156) (lf 117108525703317) (lf 117108525703317)) (lf 3691405331) (lf 7315497029) (lf 9445818463007429755056)) (node (node (lf 12684861589) (lf 1835134) (lf 12684861589) (lf 12684861589)) (lf 34638710399003) (lf 14295793812) (lf 3211553)) (node (lf 99517145063587) (lf 35738356211743) (lf 123709622460577) (lf 3342703))) (node (node (node (lf 1302663) (lf 15704342545) (lf 1302663) (lf 1302663)) (lf 3288719403) (lf 1646665) (lf 62129856929895)) (node (node (lf 252219172996694036) (lf 116560715481146) (lf 252219172996694036) (lf 252219172996694036)) (lf 252230719546621972) (lf 6375989319) (lf 16980476092)) (node (lf 14966595743) (lf 1548349) (lf 123709622493385) (lf 3244337)) (node (lf 88859811120685952352403462) (lf 105565935485086) (lf 7315677253) (lf 14630821978)))) (node (node (node (node (lf 1122437) (lf 12482723847) (lf 1122437) (lf 1122437)) (lf 8560118009301034123428) (lf 9445602264933595545760) (lf 61030211084331)) (node (node (lf 5570207763) (lf 131951596797976) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715651750) (lf 8560262142083443769480) (lf 131957436039342)) (node (node (lf 10404368998033204142098) (lf 119860189937736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558581) (lf 132506252353743) (lf 3350935)) (node (lf 7084274890716363292816) (lf 106115557187765) (lf 122060489179290) (lf 3293511))) (node (node (node (lf 9740205143287027277830) (lf 16107233392) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 129204361715875) (lf 1613893) (lf 1941613)) (node (node (lf 46731190542357) (lf 11275321384) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 129207314768067) (lf 132507192074417)) (node (node (lf 6241361947) (lf 15034171482) (lf 6241361947) (lf 6241361947)) (lf 66524279021593) (lf 46734814781461) (lf 3178773)) (node (lf 93469629776035) (lf 7084401006900703232156) (lf 15101321435) (lf 3277151))) (node (node (node (lf 918828892453732484) (lf 12483436602) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315365933) (lf 954875284410613892) (lf 139104396091627)) (node (node (lf 7822122132367603810436) (lf 13422362678) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 15906480331) (lf 6577340466)) (node (node (lf 2214846487) (lf 16912449638) (lf 2214846487) (lf 2214846487)) (lf 279256166205636634) (lf 1777815) (lf 3227941)) (node (lf 810740302977712260) (lf 34638576148527) (lf 1153045214564843680) (lf 1089543))) (node (node (node (lf 1695903) (lf 983057) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 43985364631620) (lf 62129856897071)) (node (node (lf 84122774184073) (lf 128655343566906) (lf 84122774184073) (lf 84122774184073)) (lf 103915996881045) (lf 14966989007) (lf 8523726910)) (node (lf 12819095703) (lf 68723839311931) (lf 1794139) (lf 3277113)) (node (lf 95668720124038) (lf 292768064666533920) (lf 7248560196) (lf 16107217008))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25de192832b1189 0x25dc46e83351181 0x25ee19d88a892f3 0xcd446e497d91ba) (w 0x26060eb830492ff 0x1ba4c1c4390c69 0x1f7439a49858e6a 0x261e004806f0e32)) (q (w 0x24824c4c1ef03e2 0xe3c373498b889a 0x1bfa4c7c64f131b 0xe7c1b7499187c6) (w 0x199c332805e9327 0x1ccc3ed87ac932b 0x26660e08600932f 0x15c38a87db0e4d))) (q (q (w 0x30c4cec0091337 0x268625f863a933f 0x2ec38ac7150011 0x19dc30649a38e2e) (w 0x269e38d8728934b 0x26ae39a89a980ae 0x17a4d6c299037d 0x18dc31e827309be)) (q (w 0x26c61d78994935f 0x266e00481d11335 0x24c24d9c7190011 0x7b4189498b9316) (w 0x26de1f8836e936b 0x16624dcc1330b31 0x23324ddc36f0306 0x180a4dec8990182)))) (q (q (q (w 0x137c37749bf887e 0x270e2f3862a9383 0x12e402f82330105 0x271609581310966) (w 0x8f402f84af0105 0x4c44e2801d046e 0x26324e2c12b0266 0x191c31249c78c8e)) (q (w 0x70418349c98bce 0x179c32086269397 0x273e121863c939b 0x224e8c2770459) (w 0x274e38d87190bd2 0x15a4eac52f0dbd 0x18024ebc6550cae 0x113430149d98bca))) (q (q (w 0xb2c19082f693b7 0xb341c282f293bb 0x1d543e9876e93bf 0x27862f686de8edf) (w 0x1d8a3cec7d90f39 0x179430147638fb2 0x2796233860a93c7 0x17a4f3c67b0dfd)) (q (w 0xb1421249e9876e 0x27b62da870093d7 0x167a4f7c4570a9d 0x1ba24f8c5c9097a) (w 0xeac1b749f386fe 0x27de162842293eb 0x1d424fcc64f13b1 0x47c39a87518fba))))) (q (q (q (q (w 0x13ec37f473580de 0x60c1fb49fb8e02 0x1d3e3ed874e93fb 0x17a4ffc4590a9d) (w 0x16d437e4a018cd6 0x281627786fc9407 0x20a503c4630c15 0x19ec3064a098532)) (q (w 0x17943074a0b8bca 0x283e2f2860a941b 0x19a45004a118cf6 0x284e1da83009403) (w 0x1bca50ac68f0df9 0xb2c17b4a17876a 0x286e32786e49433 0xd7a50ec6dd0a8d))) (q (q (w 0x1c7c39e4a1f870a 0xb1420d471f80de 0xe7c180473d8686 0x1eee3ed87ba9443) (w 0x27da4f5c34313d5 0x13b45024a238686 0x289632786e6940b 0x1e2a3c1c7dd0f05)) (q (w 0x1bc1f687390fa6 0x289e1ec87008f17 0x8940dd829303fd 0x1bfa514c36d044e) (w 0x19d437e4a2b87b2 0x28be0fc8222945b 0x276a518c5c50bb1 0xed41814a338db2)))) (q (q (q (w 0x28de2be85e0946b 0x28e61a4819d0221 0x19a402f83b90de5 0x1772335c6ef0cd6) (w 0xee44f44a3b8336 0x19ae383866a93d3 0xf061e180590781 0xf0e21c84dd08bd)) (q (w 0x1f523d1c7db0f45 0x1bc349873b0f82 0x28fe22685fe947b 0x1ba2520c0c105e9) (w 0x191c3724a43871e 0xf2c1bb8420948b 0x1c5638b8714948f 0x1c5238bc3cb06d9))) (q (q (w 0x191c51f4a4985a2 0x293639380569497 0xbca527c641147d 0x294619a82cd06f2) (w 0x28aa529c37907fd 0x13342544a558d0a 0xc5252bc62b0c4e 0x15ac4354a598596)) (q (w 0x26ae4d5806e94b7 0x1c6e38d84471365 0x17fa38cc7dd0e31 0x29762f389b38c82) (w 0xc0252fc3d90625 0x2672530c6e706ee 0x202404280b9017e 0x299632386e694c7)))))) (q (q (q (q (q (w 0x179c324844f0bfd 0x14c4299899c94cf 0x29ae0f6860e94d3 0x1be2536c63f0ded) (w 0x1c1437c4a6f8e0e 0x29ce16d86de94e3 0xc5253ac7050ddd 0x191c3754a77879a)) (q (w 0x29ee2da859694f3 0x183253ec44b0bfd 0xb4c18a4a7f8d0a 0x2a0e342860a9503) (w 0x1bf2542c5e70c01 0x191c3004a878cf2 0xddc37b4a898bce 0x2a362f389da9517))) (q (q (w 0x182a547c3cb0e01 0x11342a14a918cea 0x2a5615686ae9527 0x1802527c5e7149d) (w 0x73c17b4a978c7e 0x2a6e0e789e29533 0x1ba254ec1cf05f5 0xb2c36f4a9f86ee)) (q (w 0x2a8e1bc835e9543 0x2a962f281ef0c19 0x1794553c1ed0c19 0x2aae06082f69553) (w 0x17fa556c67b0df9 0x28b43694aaf8c7e 0x2ace0e789d89563 0xd4255ac43f0aa9)))) (q (q (q (w 0x2ad21a5c34b01b2 0x118c5484ab7816a 0x2ae631f86f09523 0x182a55dc2cb05e5) (w 0x1ba255ec6770bda 0x1a7c31a4abf870a 0x29ae2f28a6a9583 0x1aba561c1ed062d)) (q (w 0x193c2ff4ac58c9e 0x2b260708314958f 0x180a565c43f0bfd 0xf8c3804acd8382) (w 0x2b4634286fc959f 0x1ba2fac5f50dbd 0x190454247378e6e 0x2b561e986fe95a7))) (q (q (w 0x1bfa56bc47d041d 0xf6452c4ad98cea 0x2b76513885a95b7 0xdba56fc5e50dbd) (w 0x2b8e0768ae18162 0x11fa572c3cb0dfd 0x11342a54ae7889a 0x2bae33a863695d3)) (q (w 0x2bb62f2864f147d 0x1ab2577ca470dfd 0xc9418a4af18c9e 0xc1c42b4af38596) (w 0x27760e789dc95eb 0x1aca57bc5e5158d 0xb341794af9855a 0x1f3e3ed87ce95f7))))) (q (q (q (q (w 0x2bf601080250aad 0x2bfe01081571401 0x1cca261c4390985 0xb3436f4b018fb6) (w 0x17942f389589607 0xb3416588da960b 0x840128554960f 0x282601a8a089613)) (q (w 0x2c2e16983cd0625 0x244a586c5e5147d 0x37a587c8ff06fe 0x2c46182830102ae) (w 0xfce1fa807d07e5 0x9cc0a889c100bd 0x19c21fac5990b2e 0x2372589c05b00b2))) (q (q (w 0x264437f8b1587a6 0xb4c1f1835e962f 0x18142f484509633 0x1f6c3cc4b1b8c02) (w 0x19b402e866e8f33 0xdb40a889ae8cdb 0x1794306466f86ea 0x18fc29186d0963b)) (q (w 0xe8449d86e700be 0x106c38383770746 0x2c7e43587f50846 0x2c8638585270da9) (w 0x1b9a591c4bb0879 0xa8410e4b2586ee 0x682593c6af0382 0x872594c171029a)))) (q (q (q (w 0x18340e082a103c6 0x2cae2f286010d5e 0x2cb649e867b0c9e 0x29b4597c67b1655) (w 0x24f4596893b074a 0x26fc24e4b318086 0x7040dc801d08de 0xb143098227044a)) (q (w 0x10c0748b31126e 0x179441687f50aea 0x2cce38489309663 0xdb41b789c50b2d) (w 0x16041bb8565125e 0x286c37386df0dfa 0xc34599893b0c9e 0x1fd433d8a0b0dfe))) (q (q (w 0x23842f2882d10d6 0x105457149c5927a 0x70410f4ae382e6 0x23240f1830d05e6) (w 0xddc1cf860d0dfe 0x238458f841b0cea 0x2b8c58fc613058a 0x225419889c5126e)) (q (w 0x24f42f2882d1662 0x1bd24e2c8e11272 0x11c428c849909ca 0xafc0cb808300be) (w 0xe9420e841f0572 0x15d4416886b0fea 0x6e40f04ae38086 0x89c112839f0742))))))) (q (q (q (q (q (q (w 0x24dc1628613083a 0xa841bb841c966b 0x2cde32786af0dce 0x107c570817301d9) (w 0x19ec59b4ae1874a 0x18fc29386d69673 0xddc1d186e70342 0x184c58f841d02e6)) (q (w 0x24ec59c8937058a 0x2cc444a833115c2 0x179449c893d138a 0x5ce470882d10d6) (w 0x1f643588777055d 0x114424c87930a1e 0x704301843f0852 0x78c0f88463043a))) (q (q (w 0x19443298a0b1422 0x179423b82011656 0x21a449b893d0cf6 0x44420c88e107f6) (w 0x28a24e2c5750086 0x106420a89c50c26 0x15d40218111105a 0x24ec5968b348833)) (q (w 0x4440c8841915c6 0x5cc3fa85750086 0xdbc594841a8833 0x28a62da8568938b) (w 0xdb2570c93d0dfa 0xe945364ae38486 0x15c424a870d1656 0x19ec508846315c2)))) (q (q (q (w 0x12563098937127a 0x24ec1d287091389 0x87c0e086010c9e 0x1bdc49d49c590d6) (w 0x104c357863f0c9e 0x282c0f189c50542 0x1ba4e2c5e50cf6 0x1c2c4984997932e)) (q (w 0x271458fc93715c3 0x10640b98495127a 0x1066594836e82e7 0x12561508ab90d5d) (w 0x2cdc49d83a5083a 0x18fc36b4ab98cf6 0x24ec02f85230dce 0xddc1d283a30742))) (q (q (w 0xb14309841d1657 0x5cc49e8ab9126e 0x265a0b9c86b0fea 0x281428a816f07d2) (w 0x21a441586fd0dfe 0x5cc4994997927a 0x2cb63278b2482e7 0x24d2598c0430211)) (q (w 0xe9437a4b358c82 0x18fc327893b166f 0x1e463ee87909673 0xc4a59dc24106d9) (w 0x265a59ec27b04f2 0x193c3568a1b09a2 0x1f643c949979276 0x15c4d387748f27))))) (q (q (q (q (w 0x2c7a59fc2af134f 0x2d0649e89330cf6 0x2d0458f8b33132d 0x1e524cbc8e108ee) (w 0x133c3bc84510f82 0x74435786ad055e 0x21a459c89d90bfe 0x1064210479587f6)) (q (w 0x1c6638c80088833 0xb143098b211261 0x2d0633a867b126e 0x2caa5a1c93d1266) (w 0x1e52595c86b0fea 0x2ce40f885ff0852 0x24f42f28a111416 0x5cc1a188c9132e))) (q (q (w 0x2d0c10088e108ee 0x179431389348f2b 0x2c8436b863f0c5e 0xdb420c82290a4e) (w 0xb14309886b1656 0xd244cb8795126e 0x5ce4998b4302e6 0x1abc3738395055d)) (q (w 0x1b3c27186d48833 0x1e5636c85fe8c5f 0x1cbe02b87c10e5d 0xe5c1ca8513134d) (w 0x106637386ad0832 0x265e35181730c29 0x24ba4d3c67b1265 0x6744e24b2b8b2e)))) (q (q (q (w 0x1c3449e89970836 0x2cb449986a30dc2 0x1bfc1858a0a932f 0x265c1508ac4938b) (w 0x24ea4cbc93d134e 0xbd24cbc9971666 0xe5c3748ac58292 0x2f41cb82f4965b)) (q (w 0xabc28886b0817b 0x1f74399877500de 0x275c39387290fb6 0xfac20c8657017a) (w 0x269c20cc6ff07d2 0x20ac49887091276 0xc741fd820110d2 0x23841a188c90596))) (q (q (w 0x24744cb8349112a 0xc4a393c93d02e6 0x1ba2394c289050e 0x1c9c58f4997872e) (w 0x275e13382468e4f 0x24ca580cb0100dd 0x2ae649e87271572 0x1ba258fc9a71279)) (q (w 0x17e43064b338292 0x874499867503c6 0xbcc31f81c10da6 0xb2c19285250dce) (w 0x232449d805f008e 0xe941d183a1033a 0x10742118377073e 0x24c455c8937058a)))))) (q (q (q (q (q (w 0x5cc416886b0fea 0x2ae639388e11272 0xdb220cc2cb0831 0x26543784b398476) (w 0x95c12a82f29687 0x1ccc3ed8773055e 0x1ab459e851100de 0x5bc32082cb0d5e)) (q (w 0x21a44158a870dfe 0x66c24a84208a23 0x24c428889351686 0x2c7c20c893b074a) (w 0x21a4415886b0fea 0x24f439383fb0402 0xd0c46488e1063a 0x247455c8349112a))) (q (q (w 0x198c02f441982e6 0x8ec02f44958cc2 0x1254369836d0a4a 0x24cc34289350a23) (w 0x1fd421089310336 0xb1449e872710d6 0x1cce33a8419126e 0x18fc36985251261)) (q (w 0xe8c1d086e700be 0x21ac3fa873306ee 0x106449b82c50e4e 0xe9437947338cea) (w 0x1ccc5a1c93b163f 0x8cc13a47338e4e 0x147c10c805f0106 0x2d1636986cf0a4a)))) (q (q (q (w 0x2d1e34c86970105 0x18942c084a31655 0x16062da85ed13c2 0x119c4c480b701ed) (w 0x183430584310622 0x24d449985ed13c2 0x21a4415886b168e 0x24d2595c2cb105a)) (q (w 0x21ac3fa85110b02 0x2d14499863f0dca 0x6140cd81951656 0x20b443587f50842) (w 0xfac37e82cb0e4e 0xb1439989310dfe 0xd0c4648419126e 0x2ae418e8349112a))) (q (q (w 0x23840b9891d127a 0x144629285de82e7 0xe8c20683a100be 0x1bf42da893102e6) (w 0x24f4393886b0fea 0x1ccc20c89371572 0xdba0b9c7271686 0x18c42ce440d82fa)) (q (w 0x160602181128833 0x24f449b867b15c9 0x8ec31d472782e6 0x1c9e39389328e67) (w 0x1ab255cc4bd0a19 0x140436b4ae589a2 0x13fc36a4b2b8d9e 0x65c2124b438a16))))) (q (q (q (q (w 0x2d1e32f86f0968b 0x2d261d1819b0849 0x1a1436984951269 0x1bfc43587f50cea) (w 0xb1449e83cb1692 0xfbc1f880830a3e 0x2d26416886b02e6 0x110c0b680e31311)) (q (w 0x17fc3808313062a 0x1b4c48e863f0bca 0x21a441586751682 0x1bfc16582c51266) (w 0x2d2e28c84989683 0x1bfa5a6c4bd0b2d 0x2b843934b4f8cf2 0x2d46021811095c3))) (q (q (w 0x1c9c5708b491261 0x1c1c58f4ae19266 0x24c428f8b409693 0xfc404184e90796) (w 0x1c9c416886b07de 0xd2444a8407063a 0x2b841a188c911c2 0xf0a0b9c173127a)) (q (w 0x137426143c3804a 0x1c9e0488b288987 0x7720efc02303bd 0x8c0f041dd8046) (w 0x1186012846083c3 0x117a22dc02508b5 0xd40ff445f804a 0x7ee01a81fa83ff)))) (q (q (q (w 0x3b20fec03503f9 0x2440d040ed8066 0x93612689d08343 0x112023c031008d) (w 0x2440d140458062 0x67e048819e8347 0xb22163c093058d 0x8406f42c98126)) (q (w 0x37601080dc81bf 0x14b2295c0950a55 0x254294452d812a 0x12601880488a53) (w 0x11d222ec02508b9 0x23428b4475806e 0x145604685148a2f 0x11b2235c02f08d5))) (q (q (w 0xbc234446d805e 0x7de01681f688d3 0x7d20f9c02d03e5 0x22c15741f5805a) (w 0x62e044818a855f 0xad20c6c0890319 0x22c15842b58116 0xace04582b28563)) (q (w 0x28ea015c02b01cd 0xb44c440e78e12 0x2638e80089313 0x15a38ec72d00ad) (w 0x1cc402b472b8e56 0x1cb639c806e80af 0xb72037c73b00dd 0x1df416e47318ef6)))))))) (q (q (q (q (q (q (q (w 0x1ce63ed874685bb 0x1e2239dc7db0ed1 0x1f6c39847478fb6 0x1d063ee87408e63) (w 0x1daa3aec7dd0eb9 0x1f743d247698fba 0x1dee3ee87b48ed7 0xb723bec7dd0f8d)) (q (w 0x1f6439242dd8fba 0x1d0e3ec87428e4b 0x1d7a3a5c7d90e95 0x1f64004475f8fb2) (w 0x1c763e9871c8013 0x1e7a396c7d30e59 0x1f043d447898f82 0x1be3e0806e8f3f))) (q (q (w 0x15a3b3c78f0ecd 0xcc00e40578f1e 0x1ee03d801c8067 0x72013c0270039) (w 0xd400e40318062 0xde01b801c806b 0x7203bc0770039 0x202c00e407980f2)) (q (w 0x1e96406801c8f1f 0x723d4c82f0039 0x205400e47b59042 0x1f1e41b801c8f83) (w 0x723e9c8110039 0x20a400e47d99032 0x1f7641d801c8fb7 0x72405c84b0039)))) (q (q (q (w 0x20cc00e480d9086 0x2056423801c9023 0x7240cc81d0039 0x20b400e481d904a) (w 0x7641f801c9043 0x20a008c0110105 0x5404140138026 0x20e3f08082802b)) (q (w 0xf2020c0290081 0xa401f403d8052 0xfe04380408053 0xa201ec0870079) (w 0x7c0234029810e 0x11600f80448083 0x9a023c01f0091 0x7c01840278fbe))) (q (q (w 0x1263f1878e8063 0x20a3c7c7e50f49 0x1fdc3d440838fca 0x1ea63f787b48f4b) (w 0x1f1a3dac7e90f81 0x1f9c3e947c18ff6 0x1f4e3f587d88f8f 0x1f723ecc7f30fb5)) (q (w 0x201440547db8ffa 0x1f86400880c8fbb 0x20523f2c7f91021 0x1fb440c47f79006) (w 0x200e3f8881c8ffb 0x72405c7f51041 0x7344ec401d8ffe 0xf3419389b4901b))))) (q (q (q (q (w 0x99c31e481185a6 0x9bc0ee48158c6a 0x277a40cc3050606 0x2054339481d839e) (w 0x16c09a46738c6a 0x11e04780469043 0x18d2412c4590931 0xc12414c6bb0d82)) (q (w 0x23c2416c0230042 0x20be45f896114d6 0x20ce327864712c5 0x236a41bc5e70bfd) (w 0x17fa41dc8f3144e 0x25a241fcb050c8e 0x5f409a4843906e 0x212e33b8624908f))) (q (q (w 0x2b3c4758a8711d1 0x277e323896893a3 0x2b3c58a48439086 0xf8c46e4ae18e02) (w 0x2b8441d4b1587a6 0x29fe2f68a7e9077 0x2b8628485050879 0x141431e88150489)) (q (w 0x125431a48158102 0x90c24a86369653 0x240c56789729683 0xa6c0df4b5391da) (w 0x5dc0d04b55852e 0xcfc01d820e8343 0x2d6632388e896af 0x222e198832f1115)))) (q (q (q (w 0x222c454833f111d 0x36c1d983029117 0x2d761e6835e96b7 0x127a5afc2430cdd) (w 0xc4a5b0c4ff0a12 0xc944544b6385a6 0x23025b3c8a716cb 0x2d9e5b3832f066e)) (q (w 0x2da645683371189 0x2da419d8335114d 0x2dae3a8898496d3 0x150a5b6c5e51265) (w 0x1d2c39b4b6f889e 0x1bcc1dc899496e3 0x192c4064b738dde 0x2dae5b5811c96eb))) (q (q (w 0x5400880130f49 0x179c36f486d90da 0x2de63a1872a96ef 0x25925bdc11b1339) (w 0x2df6400888116e6 0x2dfe1f383e51355 0x18044c286491351 0x143c33a86cc9703)) (q (w 0x2e161f183149707 0x29fa5c3c2ad0d61 0x72c1794b8983da 0xff25c6c3811717) (w 0x15bc2a74b8f855a 0x2e4e1bc82f49723 0x2e560f581e7130d 0x17cc5cbc5350dbd)))))) (q (q (q (q (q (w 0x180c55b82f68be7 0x1be61bb86f8956f 0x20d44d54b998c7e 0xf4c3804b9b90e6) (w 0x197402b87cc973b 0x2e8627a89aa973f 0x1b7c5d1c5370011 0x14cc38a4ba58be6)) (q (w 0xd4c5a94ba78a62 0x2eae33d89909753 0x14fe36c853f0c05 0xb345c64bad85ee) (w 0x1ac25d7c337171b 0x19ec4a84bb18542 0x19e44c84bb3929a 0x2ede2d08b6e976b))) (q (q (w 0x280a5dcc68d0dfd 0x17a42554bbb8cea 0x2efe28284c2977b 0xfd637983f50ddd) (w 0x2bea39ac2830e69 0x73c3024bc1839e 0x1bcc1bb8bc09787 0x179c3468b80978b)) (q (w 0x179c32486269703 0x2f1619b8bc4978f 0x12125e4cacf11dd 0xec1064bcb8076) (w 0x540088034979b 0x2f4606182f4979f 0x18da5e9c2cd0706 0x1dbc1174bd58472)))) (q (q (q (w 0x19ec488476f823e 0x2f66226860497af 0xaa5edc1150b31 0x2dc618a872916e2) (w 0x2f7629980bb0a89 0x8225efc11506bd 0x150a5f0c27d050e 0x83a519c44d1466)) (q (w 0x151a5f1c0870116 0xcdc4764be5889a 0xf344784be78642 0xf8c4774be99236) (w 0x14c4299871897d7 0x254433c894e97db 0x2fc6342894e97df 0x1c6a4e9c5eb13a5))) (q (q (w 0x274c36f860305b2 0x2fce3b589848e37 0x3ea5fac5e513b5 0x19e44694bf7817e) (w 0x19ec4674bf991a2 0x7245f64bfb91a6 0x188e311822e97fb 0x8ba5ffc3371781)) (q (w 0xf8c47646218c42 0x2572600c81d066e 0x2de40634c038d0a 0x301600987e096f3) (w 0x301e0df807d03f9 0x1ed240ecbe71039 0x1c743db4be78026 0x28408f4c098b5e))))) (q (q (q (q (w 0x19ec49b4c0b82ca 0x16143804c0d9266 0x4c3e94c0f86be 0x304642b8011002a) (w 0xe1c609c65b0dcd 0x2e161698b84982b 0x261260bc65b1019 0xd7260cc3e707ca)) (q (w 0x306e1c386e704a6 0x306260ec1c505ed 0x8ba40dc3e31036 0x26a260fc9850ed2) (w 0xe0c5624c2189b2 0x1cb43df85ba958b 0x2ec0b487349847 0xb3417a835f06ba))) (q (q (w 0x309656788e48e6b 0xf8c5b181ed12bd 0x2b12613c33711de 0x142364ac5859a) (w 0x30ae0f68b629853 0x19ec4a04c2d87c6 0x30c633d895c985f 0x30ce0a780af01b9)) (q (w 0x167261ac72d0eb1 0x30ac4a64c3782fa 0x254c19b88e507c6 0xcdc5b24c399166) (w 0x30ee132863696cb 0x244a61bcc370b2d 0x2fb436f4c3d8c82 0x31061c28a24987f)))) (q (q (q (w 0x310e15486570d5d 0x62a0dac1b50c41 0x15bc2a94621986a 0x31162f28960986b) (w 0x153a623c0990055 0x2d42ab4c498ada 0x31361bc8bc09897 0x255a627c52f0a85)) (q (w 0x1c943954c519872 0x31561c28bfe98a7 0x1e444d481cd1635 0x315e26e845a8f23) (w 0x316e2a78c598872 0x31762f881e70c19 0x317e4608c2b119d 0x236462f83e31181))) (q (q (w 0x23545b38c51114e 0xa1c1064c5198a2 0x110c38c4c5f84fa 0x195e32b86e698c3) (w 0xe243744c63870e 0x319e34186fe98cb 0x2fac37f867b12bd 0x31ae384896d18d3)) (q (w 0x25ac19b8c4d1229 0x24441bc8b8e989b 0x313458a86ff0cf6 0xcdc1998916971f) (w 0x31ac5c7cb8f189b 0x13dc2414c6b98a2 0x16842a14c6d940a 0x14bc4d48c6f8892))))))) (q (q (q (q (q (q (w 0x1cb44c287bf0b76 0x1c041f188ea98e3 0x2df421f8a5c98e7 0x19445e14b7d9892) (w 0x268c5264c75889e 0xb345c68bd305ee 0x145402b87b29347 0x31de2df85dc971b)) (q (w 0x2f241a98bc516a5 0x2a6c4ad4b5398d6 0xaca5e4cc49087e 0x31e6107820b04f2) (w 0x1c6c39187750052 0xbdc060853f0176 0x2ebc5e48937039e 0x20f41fd8477059a))) (q (q (w 0x31a238dc96b066e 0x2ddc4b24bc9978a 0x2df449c852f16e6 0x22044b883f5128e) (w 0x16d438d8bc91002 0x2e3c63582cd16a6 0x17a42f589a28e37 0x24dc51989db0b42)) (q (w 0x20f41fa89450aa6 0x2d43ff887d10f6 0xcdc16681cf05ee 0x227c060893696a7) (w 0xbdc5a985730ad6 0xcdc63985b5039e 0xb344b5896d124e 0x24404a85e296a7)))) (q (q (q (w 0x942ac87f496fb 0x26a440d45598042 0x73c63a8be31037 0x2ebc19b88e117a6) (w 0x14e42ac8b729793 0x2f22634cb7d1792 0x1a044e88c690ad6 0x2ea43808acf0dfa)) (q (w 0x54c2f149d198a2 0x2f260e78be29753 0x1ac25f1c3e518cd 0x1ab2634c08d0116) (w 0x6422d4c738c82 0x153c0ce80dd09c2 0x39c2ee85d90aa6 0x20045b94c7b8ad6))) (q (q (w 0x2a344b24c7d9102 0x31ec49c81cf18fa 0x27442da8bc51252 0x309c4b849d198a2) (w 0x31ac6288b5313a2 0x22a238dcb8f0e36 0x2dcc45b86791322 0x214e38487e910a6)) (q (w 0x22e24e8c7ad0a29 0x1c6c45e8c5110a6 0x7440b48c1e90a7 0x29441ae835f0392) (w 0x27ec33c8379059a 0xf4c3808be30dfe 0x22ec45c8853115a 0x1c6e38d88511026))))) (q (q (q (q (w 0x1bf4543867b12b1 0x29460e78ad290a7 0x17742f184ff0a55 0x2d4e34286fe951b) (w 0x25aa5c7c19d0bb9 0x16a45bf4bc598aa 0x187c37f4c1f8b4e 0x31045e24c2786ba)) (q (w 0x19ec6344bc58e36 0x22c32786b298d7 0x310445c4c7b811a 0x31fe32788b898fb) (w 0x32060d4824f045d 0x1c6e38d8bc518f9 0x1bca4dfc9bf0aa1 0x16fc1fa4c7d8e0a))) (q (q (w 0xf8c63e88ee9907 0x2d44df4c8586ee 0x321e16186d2937f 0x1c6c6288c851781) (w 0x1c1437c4bc1866e 0x25c43358916990b 0x1c6c5e088011102 0x14bc2c64bc187a6)) (q (w 0x322e29285e29913 0x2192646c5b70df9 0x323e0468087090a 0x245c44088010cd5) (w 0x324e29789e09923 0x28c264ac43f0a9d 0x16dc50a4a318a3e 0x32660ce8112992f)))) (q (q (q (w 0x22525e0cc011781 0xca600c57d0aee 0x312264dc013002a 0x17b44d24c9d88b2) (w 0x2dc16882f4934b 0xc541428316993f 0x328e0b789849943 0x5e40764ca589ee)) (q (w 0x32a61a28a20994f 0x282a655c0e51311 0x11e42ff4cad850a 0x19ec2f2864f0d5a) (w 0x32be2b5854e88f3 0x11a2658c9a91949 0x17fc27b8cb38852 0x193c634871f0f42))) (q (q (w 0x1bfc656816f0bca 0x1bf427b8479005e 0xbc65844798cf6 0x19ec23c860a995b) (w 0xb3c36f44798bca 0xe546094cb18bd6 0x266e0e4899a9827 0x21c400980110fc9)) (q (w 0x5de0bb819e996b 0x180465bc6db05e5 0xe442688b8c9973 0x32ee37386e50726) (w 0x1e4628a87910f5d 0x9fe13f81ad0459 0xdd265ec1710bb5 0xdca65fc36f04ca)))))) (q (q (q (q (q (w 0x3042a34cc184ce 0x3316095859c9987 0x17a663c3cb06dd 0x1bbc1d683af09ca) (w 0xeec1de805e9993 0x33361bb83069997 0x2a12667c0d90605 0x15ac2a94cd183a2)) (q (w 0x3356282859c99a7 0x335e22784471339 0x1f0266cc2891355 0x1b642a34cdb88f2) (w 0x337e156820899bb 0x33862f485eb0e29 0x2e9c3adc75b03a5 0x33960bf810899c7))) (q (q (w 0x2a12673c1cf0c01 0x17dc2a14ce9839e 0x150417b4ceb8dbe 0x33be5e181cf19db) (w 0x1b7c678c5fb0a8d 0x33d629d86de99e7 0x202a67bcceb0dc9 0x90431b4afd95fa)) (q (w 0xfa46568a0e99f3 0x19d437f86fd0f82 0x1f8c007800d0016 0xfa439486fe99f7) (w 0x7441c582f299fb 0x3406318837099ff 0x1bca681c3850dcd 0xfac4c24d058e12)))) (q (q (q (w 0x34262a085fe9a0f 0x342e15287290d5d 0x3436200814307f9 0x7c0ce857d0215) (w 0xce45204d0f8042 0x344e18e821c9a23 0x1faa68ac39f06d9 0x345e18e8325105a)) (q (w 0x8401183b5060d 0x346e09885989a33 0x347638e87850731 0x200268fc42b0951) (w 0x7c64c4d21864a 0x1cd46044c998042 0x27ec6078ac509b2 0x2afc60d86ff159e))) (q (q (w 0xb4c3f187df0dce 0x202a691c38507c6 0x34846914d259612 0x309c1174d21900a) (w 0x1ed4373835d03ca 0xc14183834306ee 0x3c006800b0046 0xb4c1f18c1b0042)) (q (w 0x349e2d586e49a47 0x1dc46914d298cb2 0xc4c394816d00de 0x1bfc56789fb062a) (w 0xf8c16987e30fbe 0x34843f588051a2e 0x345e3f788010fda 0x38c4c289d3187d))))) (q (q (q (q (w 0xc4c0d3816d0e52 0x2b3c37f89fb062a 0xb4c3f187df05ee 0x2014060833107c6) (w 0x3400587e10fa6 0x3c3fb8d19001e 0x2c57e800b001a 0x156261fc00f001a)) (q (w 0x3c006880b0af2 0x15bc08745598016 0x30e41a4831501c2 0x8400f880b0ab2) (w 0xc9440283e305a6 0x2c0078d190fa6 0x13643024c39801a 0x1fcc4d1844d1466))) (q (q (w 0x79436f8d0f0bd2 0xc54189853f01c2 0x1f8c3ef81cf05ee 0x30e43fc83e305a6) (w 0x1f8468c87d3064a 0x1fdc61f87e7100a 0x268e005800d001e 0x1fa41a48ac90211)) (q (w 0x1f9c3fc819d1346 0x34643e98c3f064a 0xf8c68b87f70fc2 0x3400587ef05a6) (w 0x2014010801f001e 0x14bc67949a38fda 0x30e638e87849593 0x34143fb4c3f8736)))) (q (q (q (w 0x1fe4005800d001e 0x3400787f7074a 0x8c2687c9a30016 0x7bc0db83130502) (w 0xbc430184430e2a 0x1cec16587df013e 0x32846834d178bca 0x119438a80a5062a)) (q (w 0x11fc3f187df08ce 0x345c17b81c90bfa 0x143c3e085e50dbe 0x29344d48cfb0da6) (w 0xe5c31f86590c8e 0x2c37486e51826 0xb2c3f1800f001a 0x286c00e4cfb864a))) (q (q (w 0x341e007800d0016 0x884590829b03fd 0x1c2c67d87d90c26 0x8c68382c50ff2) (w 0x7c007800d0016 0x268c1a988050fda 0x15c42504cfb9a1e 0x341e012801f0a4e)) (q (w 0x1fe268bc56d0aa1 0x3262683c6131a0e 0x2c66d4c998692 0x341c00e800f001a) (w 0x336e007800d0016 0x341e1f580e50629 0x151a68cc3950cad 0x113452681c9174e))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c2d580c105ee 0x304c6928d218fc6 0x2c64c87c7017a 0xc94165800f001a) (w 0x1f9a64cccdb0fe6 0x1fd42d68d210ae6 0x1fcc1658c130ad6 0x1fb464c832519b6)) (q (w 0x326667d88051a1e 0x1c5407180b70155 0x1f7c36f8cb10bd2 0x32643fc4cdb8596) (w 0x20c0bc810a9933 0x13a4120819d0af2 0x26141b6836f0ff2 0x26418a8ca10796))) (q (q (w 0x13543ed87151352 0x179c2f585e91016 0x1b8c6738cef1786 0x7c007800d0016) (w 0x304c3f187df0042 0xbcc1cb837705ee 0x1f9c19281cf0596 0x15662ac87e68107)) (q (w 0x1fe42ac853f19d5 0xc9416586e505ee 0x33ae04d811c8ab3 0x20e0e780830ab1) (w 0x2f0c2acc4d50dc9 0x5b43804cef8cb2 0x343e1f5831519f7 0x11445ab8b3d0565)))) (q (q (q (w 0x339c301864f085a 0x2dc08e8cdb0db2 0x1e4c68780830182 0x293439587750e9e) (w 0xbcc1cb8cef1352 0xfec3f18c1305ee 0x73c19282cb06a6 0x194453787fe8107)) (q (w 0x97c1cd87870e5e 0x1fdc1fd87e30c7e 0x51c005800d001e 0x1bf427a8592885b) (w 0x1c5405d8afc8f0f 0x10b467385eb0bd2 0xb2c3ef82f705e6 0x3400781cf064a))) (q (q (w 0x11f428a442d8016 0x2d1c00e86b3140a 0x3c006800b0e12 0x2f0c66887db0ff2) (w 0x15412b825f041e 0xbdc17981470736 0x73c19282cb07f6 0x2c006800f0fee)) (q (w 0xe9421687ad0f02 0x3400580830fee 0x2c02041c353001e 0x20c3da442d8d16) (w 0x3c006800b1932 0x20e4d187ed100a 0xc1a3ffc6791399 0x8c04187eb073e))))) (q (q (q (q (w 0x2772041c9a30042 0x20c40049a38182 0x20061c78a408107 0x20c3f883d91009) (w 0xf644f349dd8fda 0x2d1e38c8ca494df 0x340058a4115f9 0x308a57ec2cb001e)) (q (w 0x1f7c64cc70113f6 0xbdc5648cdb8fc6 0x341c66987f50182 0x7440283d91a16) (w 0x1bcc37b87050c7e 0xb2c57e83770042 0x1fc43f6831f0ff2 0x2c007800d0106))) (q (q (w 0x2bf62b585509593 0x200440580250042 0xc7c1658ac90fee 0x3c00680830fe2) (w 0x963f687f90016 0x200618f83cd14a5 0xff2529c38d17a1 0xa741fb4ac9871e)) (q (w 0x342e120863c97a3 0x6c4690c76303e9 0xc4c68786070e6e 0x1f7c36f86ff13f6) (w 0x284400e41b18fc6 0xffc1bb86f10cbe 0x42c2b4818508c6 0x295418a87db01c2)))) (q (q (q (w 0xc7c010801f0f82 0x3c00685730596 0xf6401287e70016 0x20c3f887ed100a) (w 0x118c50887c09a47 0x3c006800b0ad2 0x1c1400e831501c2 0x15cc165831f1a46)) (q (w 0x1f9c005800f001a 0x1fb440283d9004a 0x1fb2691c0830fe2 0x16d404187f1144e) (w 0xffa691c8051a46 0xc54070810b030a 0xc7c010801f07b2 0x1f9c2b987ed0596))) (q (q (w 0x348c3fb838f004a 0x1fc4005800d001e 0x182a012c8050106 0x15bc5844d2389ee) (w 0x34ae2b184989a4b 0x1552012c0250ff1 0x9541fe45558ade 0x34be1c582f31a5b)) (q (w 0x15125c5c38b1715 0x2012698c52f0b46 0x185266dcd3119b6 0x15a42ed87050912) (w 0x2012699c5bf18ee 0x34cc3d2852f0362 0x1fd4007800d0016 0x1fd466d87f71612)))))) (q (q (q (q (q (w 0x80411087f91612 0x42c3e3835101e2 0x6140af82a1167a 0xc1c1bb83ff07fa) (w 0x340058023060a 0x1fc4010801f001e 0x38401287eb0106 0x1fb418a831303c6)) (q (w 0x6c62d186e8803f 0x943f5831d1059 0x7e4ee801f105b 0x840118b25060d) (w 0x2cf632780250fd6 0xc1a66dc4470a85 0x840118d338756 0x2cf659e87f69a6b))) (q (q (w 0x9f40b182591355 0x27ec38083ff07fa 0x1f8c3ef86e70dfe 0x1fc440283d9105a) (w 0x1fd42d585ad0106 0x1ea469a87f71612 0x1fac3f6801f05a6 0x2c006800f004a)) (q (w 0x84011830706ee 0x1fdc37480250fd6 0x7c16987a91a6a 0x1fb4005800d001e) (w 0x84011830706ee 0x28fa00fc0250fd6 0x1212402c44d19ba 0x1fcc22688050d56)))) (q (q (q (w 0x3cc2b585710fea 0x1fa41a387c701e2 0xc541fe83ff055a 0xc1c3f7837705a6) (w 0x840118d35060a 0x7c41680250fd6 0x20c3f889dd0fda 0x1fe4007800d0016)) (q (w 0x3c006800b167a 0x840118ccc81e3 0x22355c0250fd6 0x14fc3958313034e) (w 0x50436e85330a62 0x1f7c226854b0a86 0x1fb435583ff0fc6 0x20c3f8882d13ba))) (q (q (w 0x80469283508a7f 0x1f8c4d487750562 0x1fac18280f10106 0x1fce0108023004a) (w 0x6243fc85790fcd 0x1f9e00f80830fe2 0x1f9e3f382790fe5 0x1ba43f9cd350fed)) (q (w 0x943f58b630f52 0x34005882d13ba 0x202a584c7ed001e 0xffc1fe853f0fce) (w 0x20c3f8882d13ba 0x3400586ab1612 0x3cc18a453f801e 0x1fbc1a382d30f8e))))) (q (q (q (q (w 0x81469a87e9060a 0x134c32c84850fee 0x8c584853f0896 0xffc01287eb0042) (w 0x2c35583fd04b2 0x27743f6800f001a 0x8641680830fe2 0x8e24084eb0a2d)) (q (w 0x81422680f3890a 0x9e43f382b10fea 0x26a43d7877501e2 0xff412c83ff028a) (w 0x20c3f889dd0d56 0x1f8c01084d9105a 0x12042758b008fd3 0x74c10382a3090a))) (q (q (w 0xb5400484430c06 0xc4c0af86db05ae 0x29343af87e90632 0x840a284d90e56) (w 0x943f187df04b2 0x1fb435583ff07fa 0x20c3f8882d13ba 0x1ea437387f28043)) (q (w 0x277401287eb16c6 0x3c006800b105a 0x80c5ec40258fda 0x1dd43f382b10fea) (w 0x1f8c29f81451352 0x9413c83ff01e2 0x277435583fd0042 0xa8e41680830fe2)))) (q (q (q (w 0xff412a89d90ff5 0x20b404187f113ba 0x1dda29fc6ab0042 0x17940fa82b10ec6) (w 0x18142ff81a70406 0x9e429f82a30896 0xff40788021004a 0x20c3f889dd0d56)) (q (w 0x14cc36f4021905a 0x1fe2041c2d7004b 0x843ec801f0ae2 0x2e007800d0016) (w 0xbca006c27907f9 0x32007c1af034e 0x6542ed400d850a 0x8616886de803f))) (q (q (w 0x1c02078c4410a8d 0x18d20fac16102c6 0x18d2151c5970a16 0x26aa29fc4bd0d2e) (w 0x119424046ab87ba 0x1f7e50285168eef 0x180a3f1c2a107f9 0x1b423f3c4430bd2)) (q (w 0x168c2a147e98542 0x1fb609a85988fd7 0x1c023f7c4790039 0x16a437447f18b72) (w 0x1dda3fac3930fe7 0x74417d47778076 0x1ae42ef47f98716 0x196c1c886e68d73))))))) (q (q (q (q (q (q (w 0xec0118bca8ff7 0x72416782f68047 0x27760e3899c905b 0x1c245b94b09839a) (w 0x7ac5f0860c967b 0x82412c89a899bb 0x2772692cb95130a 0x34924eec9d9101a)) (q (w 0x179458489dd19ba 0x2d1e1428b4693bb 0x266e22784471335 0x1e44eb87170dfd) (w 0x2c59e4d258016 0x7044ec87c0967b 0x101c4fa4d359442 0x774183814f0de6))) (q (q (w 0x34d61de8d350686 0x264469bc67b0f81 0x1ff469a87a91a73 0x34dc3ee4d358fba) (w 0x200c515865f003a 0x265432f801d1a6a 0x1f7431f86670f1e 0x2e9269ac7fd0016)) (q (w 0x1c64254824d05b6 0x261439b87ab0ee2 0x10ac140871f00de 0x273435781a9099e) (w 0x281430085ff0c4a 0x2a1c37f816f0d5a 0x18fc01380490bce 0x93600e87db0cf2)))) (q (q (q (w 0x2aea5d2c4ed1945 0x1c1c50b4ca3864a 0x1bdc69a89d69a6f 0x1ff469c87a906da) (w 0x741da8079080e 0x2c50b87dd1a6e 0x349433c87da93af 0x93250bc6f71a6a)) (q (w 0xed450b424d9a6a 0x285e3ee8d37003a 0x9363ee8d370499 0x275e1da89d70601) (w 0x2642692c2630489 0x1f7431b8d358cea 0x34e45da87da9a73 0x1ea412689d71a4a))) (q (q (w 0x7403c87fd142e 0x93600587dd1a6e 0x116a4ebc1510269 0x2c4d84a1789ca) (w 0x265600589949363 0x17a4d7c00b135d 0x2c335405f8016 0x27a600589e88cd7)) (q (w 0x2c42500c00b1401 0x2c24a4b118016 0x19be005866e892b 0xd201bc00b006d) (w 0x2c03d40358016 0xce005803280f7 0x2ca203bc00b00ed 0x2c03c4b298016))))) (q (q (q (q (w 0x2d7e0058b5e80f3 0x2dca5a0c00b1681 0x2c5e74b738016 0xfd600583f4976b) (w 0x326a5e7c00b1905 0x2c6654c838016 0x2e0058cc89937 0x332637b83770805)) (q (w 0xc4a665c2ab1355 0x1f1a69bc2cb063e 0x213c00980150022 0x335666a85989a73) (w 0x2269dc5f9196d 0x178a69ec08305aa 0x261269fc5270e16 0x1bfc4fd81f504fa))) (q (q (w 0x1c1c16286d69a83 0x4400a87fc9a87 0x29326a2c85b0026 0xe141ca83ed0e8e) (w 0x29f632c8a7c8e8f 0x351e29385770bb1 0x35264ca83bd0de5 0x1bcc37783af1401)) (q (w 0x59c09f8b6a9a97 0x1b7a5b5c5930b16 0x274c08e8d4d85b2 0x1cdc4c287550012) (w 0x26c09d82890e5a 0x322438084f502ce 0x53409a4d4f8b16 0x354e0a681369aa3)))) (q (q (q (w 0x26725d1c5351745 0xbd412e81ab05a2 0x1106220854105f6 0x29326aac5f90dbd) (w 0x1b9437486550712 0x319e13d8c669aaf 0x18b413889ad0cdd 0xe9c1d4805e8c5b)) (q (w 0x26b6121863a8753 0x23fa6acc01901bd 0x356e46d89071712 0x189262bc98318ad) (w 0xeac1b64d5d8c82 0x35861dc89949abf 0x154a6b1c2c50d9d 0x1a0c3814d6581b2))) (q (q (w 0xb3c60e470387d2 0x359e099859c983b 0x1b926b4c37705f5 0x4cc42f4d6b8b46) (w 0x35be4f9885e9adb 0xbea118c231036d 0x1b92599c3971666 0x4cc1b94d718b4e)) (q (w 0x35d612c83fc9ae7 0xce452080c11439 0x29061d58a6c943b 0x35de3848add10c5) (w 0x2446bcc5bf0bb5 0x35dc4444d7b812a 0x35f625185969aef 0x2df26bfc2ad0805)))))) (q (q (q (q (q (w 0x25404885df0ab6 0x360e25f85969b03 0x2bd26c2ccf11555 0x181405a80c10382) (w 0x213c31f86ed100a 0xaac6384af5889a 0xffc1fe81630312 0x217c1e98be313f6)) (q (w 0xddc50e88570756 0x2142268af50dee 0x15ac435833d1012 0x15cc427857110ce) (w 0x2546bb85b50bb6 0x1c2443188890122 0x3604382887d1102 0x13b427d86ac90af))) (q (q (w 0x2bd61c883fc90bf 0x1b9a6bbc0df060d 0x2ab44444d8786fe 0x13d466c487590ea) (w 0x1c04224825f02ce 0x1b94644858b0dfa 0x151405f85430362 0x219c43685a30a5e)) (q (w 0x15c42da85bf1112 0x1c403a8b7d0bbe 0x254048808500e6 0x336642b88851012) (w 0x263422485ad0881 0x2141c78a1d1486 0x96c53144419012 0x18142f485eb0b56)))) (q (q (q (w 0x28fc40286e70dca 0x298c2a34d89889a 0x298e36c85e90bd6 0x1b7c099853d1add) (w 0x74c0d281ab0f1e 0x1ecc3b087df1796 0x21405f80570e5e 0x35b23efc857110a)) (q (w 0x6940d4878f06c6 0x14c4299872b0012 0x151c2d686e30dba 0x45425f87df15d2) (w 0x202404285990b2e 0x298c32388790c9e 0x219c22686590cb6 0x24404a85db0ae2))) (q (q (w 0x313a3c7c857110a 0x276c3c7886d0b46 0x1c2c431844114c6 0x193c32c865b10fa) (w 0x219c22688891b12 0x1c403a85db0ae2 0x221404a809100e6 0x353a220ccd910ae)) (q (w 0x15142a186fd088e 0x222443685a30a5e 0x1d422085b50b7e 0x2024042807300e2) (w 0x35aa220c857110a 0x21f4436878f8c9e 0x1d42b88d3f1af6 0x2214048807300e2))))) (q (q (q (q (w 0x2eec36947df90ae 0x193c43e870b0bbe 0x1f7c4338d890c7e 0x221404a80930122) (w 0x110419e886310ae 0x24e440884f1112 0xf6c220c6910dfd 0x195e1c886568fbf)) (q (w 0x1bfa427cd4107fd 0x2b62433c68307d2 0xa9466548798796 0x22061958318854b) (w 0x2442ed85b515b9 0x150a531c889012a 0x1ba2224c5ab0892 0x2eee1c98ad98b5a))) (q (q (w 0x298e049857314c5 0x1b9442b86591109 0x332e42b88850b56 0x1bf438183971741) (w 0x343c3748d190b16 0xc741a28c110596 0x214039807100ea 0x151405a81131012)) (q (w 0x216c2da886d0b46 0x1c2c43e85db1af6 0x1cc038807516fa 0x221404a8091011e) (w 0x218c444809310ae 0x24c2b98ccb14c6 0x21b42b98d78810b 0x1cc03880750a5e)))) (q (q (q (w 0x21404980950122 0x1ce00b813480e3 0x1d6122869f0c6d 0x2162d485a71351) (w 0x15ac2ed85b510e9 0x1c443580950122 0x3604431870b10fa 0x24e62582f4811f)) (q (w 0x2222038c07114b5 0x1c42ed85b515ba 0x1c604780950122 0xe3c047c2cb05e9) (w 0x2560a283fe8123 0x11d2381c65f0ddd 0x6e40f0443b8876 0x1b4a404c227044a))) (q (q (w 0x19e454a48578e22 0x1c6038887090b7 0xc02431c6531499 0x21ae30083770382) (w 0x21c632385e714ca 0xac243ac3dd0e01 0x97c201487d84ae 0x1e542a1488584b2)) (q (w 0x222600c80dc8f2b 0x333a52dc5e50bfd 0xed437b4a63868a 0x1bfc1428b1c95bb) (w 0x69c3004b7d8d22 0xb2c18b4ba18bd6 0x333e00d845e9997 0xac266cc79908d1)))))))) (q (q (q (q (q (q (q (w 0x353e1ff840304f6 0x154a540c3cd1501 0x90c31b4d6d8af6 0x152c05a83089adf) (w 0x12626bdc1c11af3 0x30e41ce4a07940e 0x36061d586f69873 0x12126c4c1bb03b9)) (q (w 0x34da103cbd9040e 0x15bc06e4d8b87b2 0x363e4d48ba49b1b 0x26126c8c01701b9) (w 0xc7c55d477d8efa 0x364e1f18b629577 0x28225dac0131769 0x544014a0980e2))) (q (q (w 0x365603880130022 0x4c00880150f81 0x2c46534d9780e2 0x34960dd8d24994f) (w 0x6d221dc5030875 0xbc65241b584a6 0x140e0468ba484a7 0x2052541c5ed1505)) (q (w 0xccc5c548158a16 0x2e962f38d5c9717 0x1c6a5cac02d1729 0x8045e0471b85be) (w 0x1d1e1cb87469783 0x1e42652c6db1a79 0x20434e4791811a 0x53c02f469b8d36)))) (q (q (q (w 0x192c668469d80e2 0x20fe30d883e99a3 0x2f025e2c2011789 0xe3c3a34bc185be) (w 0x2ed60388bb48e8f 0x10c1124d3d8536 0x366602182269abb 0x127424f84e108bd)) (q (w 0x5400887f69b37 0x165a6cec0710026 0x136c2964d9f8786 0x267a6d0c59709fa) (w 0x24fa4cfc5310392 0x320a6d1c9310b46 0x4d2641c0710022 0x73c4554da58162))) (q (q (w 0x29de18f8a769b4f 0x36a646182d31181 0x162c14484f51479 0x8ba6d5c7010dfa) (w 0x14245044dad8366 0x36c625189c89b5f 0x1b4a6d9c0a70239 0x1c42e9819b092a)) (q (w 0x36de23c88d29b6b 0x36e634c88cf11b2 0x35460bc80b11aa1 0xc6a6ddc1951821) (w 0x2c726dec3e305a6 0x184c36b4dbf83c6 0x162c0b48cea9b83 0x6742f04ceb8b22))))) (q (q (q (q (w 0xe4415583fc9b87 0x371e021821c9b8b 0x23026e4c17b0b31 0x184c6ae4dcb8662) (w 0x373634288d09abb 0x27b26e7c12b06e5 0x16e42d74dd18796 0x1c744d487b7130a)) (q (w 0x180453e814b04b6 0x29943238a450d1a 0x60c6e44dd38bce 0x37560a9819e9b93) (w 0x375e2ee86c70bb5 0x16626d2c1791b49 0x12dc02f8dd9824a 0x12ec1234ddb80e2))) (q (q (w 0x352437744bb8036 0x543d44d4980e2 0x377603880130022 0x18ec31a82970489) (w 0x155c2bb845a9bbf 0x73c3014de18aa6 0x10360c1840c9bc7 0x2f9a076c0ad01d9)) (q (w 0x1ae25f3c071002a 0x265431b46b78d6e 0x1d043ab46b980e2 0x379e1a283029bcb) (w 0x1c41d44de981aa 0x25bc1ec89148753 0x1c400a8c049bd7 0x37b61388306980b)))) (q (q (q (w 0x18e26f7c26f03c1 0x97c1794df18cbe 0x26226f9c1d113b2 0x34726fac5310a66) (w 0x1c44d84df784be 0x265603889949363 0x17a4d7c071135d 0x1c4020405f80e2)) (q (w 0x11603880448083 0x27a2335c0710cd5 0x1c450049e980e2 0x2bfe0388afe9403) (w 0x19ba24ac0710929 0x1c400a466f80e2 0x460388010802b 0x2ca2009c0710025))) (q (q (w 0x1c45af4b2980e2 0x2d060388b4096bf 0xfd25b9c07116e5 0x1c45e743f580e2) (w 0x326e0388c9a979f 0x2cf2005c0710015 0x1c46a54b3d80e2 0x18b6038862c9a97)) (q (w 0x42038c0711ac1 0x297a6b0c6970d32 0x37e619382d503ca 0x35d2696c25b1a59) (w 0x27ec51e4d7584be 0x1c146a54a3d8dfe 0xc041a583069bf7 0x37f61d6805e8697)))))) (q (q (q (q (q (w 0xe8402f4dff875e 0x67c2ed4e018746 0x381636485dc9c07 0x26aa11fc23f0025) (w 0x2146ab4e078b52 0x27ec2dc8b01130a 0x2165f18c630e02 0x318c60f8b011aad)) (q (w 0x1a046464c1f87ce 0x2f8c0428c1f18c7 0xb346078abe810b 0x26a46a04c1f870a) (w 0xff42d385a91aea 0xf4c4f98d8707fe 0x19a464d4d5786fe 0x382e37986ef1c13))) (q (q (w 0x1762706c1d70601 0x23720bbc5e302ee 0x223a707c33d0662 0x384670788930656) (w 0x308259cc3ad1671 0x290c12c8d41028a 0xe3c56483ff131a 0x308625b805e9593)) (q (w 0x384e2cc85970256 0x38561d983b100bd 0x385e36586c104e9 0xc0a70cc5a30b21) (w 0x1a342164e1b81aa 0x99e133836c885b 0xc226edc5c31bb5 0x387e06a8e1d83ba)))) (q (q (q (w 0xb22710c4710ad1 0xec1054e2384d2 0x1640ee420b867e 0x377a588cb1101be) (w 0x1d7c3954e25897e 0x6260c48bf69c4f 0x2fde00880150fb9 0x38263778e0918f9)) (q (w 0x1bd2714c28f0da5 0x12fc31a4e2b93d2 0x38be15c821c9c5b 0x1552718c7791a9d) (w 0x1134470855581b2 0x45c5bd4e33887e 0x384471988c096f7 0xc22719c8dd066a))) (q (q (w 0x15bc6b24e3583b6 0x28de2938a369c6f 0x386e02f8e151c35 0x126c71cc4db0879) (w 0x130c2ce449b88a6 0x267c2a14e3b99aa 0x299c4ed8bdd0a96 0x13842f1499f889a)) (q (w 0x322e3858c8a9c7b 0x17145fbc01317ed 0x1a243064e3f8b8e 0x2c744b0468983d6) (w 0x370e3858dc29c83 0x390e02d805d078d 0x39164af85a31281 0x373a723c29907ed))))) (q (q (q (q (w 0x12dc5944dcf8752 0x384a725c05f1c93 0x3672726c23b0b92 0x2fdc00a8d970fde) (w 0x26542ce81310266 0x12dc7268e4b0c6a 0x8ec120824300b6 0x393e5478bf69c9b)) (q (w 0xb2c4058d111a71 0x55c60885530216 0xc41bb83a902aa 0x393c1b74e518022) (w 0x35140088c051ca2 0x16d42e585650ab6 0x8ec02f812b0b32 0x1a143ed866f1c9a))) (q (q (w 0x159600880150cea 0x1c2c2a98dd50bb5 0x393e6a385770a4e 0x17a728c4d11811) (w 0x297446843af875e 0x29744b34e5391a6 0x84c0df4e5592da 0x26d272bc1d504ea)) (q (w 0x37fc37b4e598596 0x397638088429cb7 0x37a72fc5e70c05 0x39861808307068e) (w 0x704731cb050c05 0x1bbc1d287129ccb 0xf2c72e4e678dee 0x214c4214e5d8b6a)))) (q (q (q (w 0x165c72e8e549cd3 0xd9c37b843f135a 0x33a44694e5d99aa 0x185a735c9631172) (w 0x12bc095805f1cae 0x33541b583671cba 0x25b44d989669caf 0x256c53f89629367)) (q (w 0x339c46c4e5d92de 0x215a736c8bf13be 0x378c45f42c7858e 0x378e736897490af) (w 0x259242bc85711b1 0x2b340df4c039806 0x39b6582808103fa 0x39b2737c84312e9))) (q (q (w 0x12f422d8613087e 0xdac00d8597095e 0x39ba72bce5719aa 0x26b4736c43f1ba2) (w 0xd9c37b8e570a0a 0x73c45b4e5799aa 0x39c6301883f11a2 0x1672739c7011cdd)) (q (w 0x117c02d8e75826a 0x1fc1e180170036 0x27a437b4e779cae 0x287e1668a1e9cf3) (w 0x39ee72a88330bfd 0x6fa73ec48f0aa5 0x4d466a4e7f83ae 0x6c00b845b00b6))))))) (q (q (q (q (q (q (w 0x2412740c07f1cae 0x53c09a4e8398a2 0x3a1e23c89009d0b 0x5c66a8e850aa5) (w 0x39dc740848f00fe 0x5c73a4e579cae 0x60c0bd859a9ceb 0x1b4a73ace750b37)) (q (w 0x16c73a4e778e16 0x39d600d845f0786 0x3a0614e82950c6d 0x3a263808e5f12d1) (w 0x8f42da81bf0382 0x25a452e896e9d17 0x259c320896c9d1b 0x16d47394e8f9066))) (q (q (w 0x4c5048e8a9d23 0xf0c4d685970306 0x39d472b83cb087e 0x3a2e11e81be9ceb) (w 0xf2c7444e938532 0x4d471d4e898382 0x6c00b845b00b6 0x3a1471d4e9580fa)) (q (w 0x5c74a848f0aa6 0x4c740807d1cea 0x3a2273ace571b92 0x130c2cb85b5087e) (w 0x395c6e480131d26 0x76413a4e759cea 0x4c7408e749d13 0x117272bce571b92)))) (q (q (q (w 0xf1273ac487086e 0x1b4a749c05b00ba 0x13842304e9589c2 0x11e44b54461891a) (w 0x3a6641986e69d2f 0x165a74dc0af1d09 0x369274ec3c31cda 0x1c1c3694e9f82a2)) (q (w 0x1bbc20286f69d43 0x101674e83f387e6 0x54008882108bd 0x297448048218b3a) (w 0x10fc7484e9d91fe 0x25de4bb897e9d47 0x25dc476831f122d 0x25fe380895692ef))) (q (q (w 0x165c1b386f71d45 0x10141e183cb0b3a 0x3a8e008801c880b 0x215e4b485e710ad) (w 0x137421c8e7d08b5 0x38ec0bd8e9b0b2e 0x123427085289d4b 0x3aa61a383029d4f)) (q (w 0x259c755c68512bd 0x33a63238ce89d5b 0xf2c21f8e911d49 0xc9446c4405880a) (w 0x37344674e9191e2 0x369e6d388c29b9b 0x1ea1f9c3f30809 0x1852202c4c30872))))) (q (q (q (q (w 0x39b2752c7110da6 0x10142cb83670dee 0xfcc72b8e3b0266 0x244c5a9891087e7) (w 0x2a8e1668aa29cdb 0x2362757ce15060d 0x356c4554bf997f2 0x2e2445e4d5b91fa)) (q (w 0x3ac64b388ef12be 0x3ace00885051acd 0x10164dc84050b2d 0x18d275ac7010fb9) (w 0xf0c4104eb7853a 0x208440a85969043 0x20561e1859b1d6e 0x25cc4b88e9712b9))) (q (q (w 0x236416682f49d2f 0x3a041f94eb9920e 0x316474d8e7c9d77 0x18d275ec5970b32) (w 0x1646ef4c5798ae 0x3afe62c859d026a 0xf2c75f84551d69 0x395c1f988151b92)) (q (w 0x39f462b4ebf8b6a 0x4466a850b1d36 0x20546e48ebd1d7e 0x205675d8e5707e6) (w 0x1e25a6cb4d0021 0x3ad262bc29d1306 0x142c00a8cd58b6a 0x359c2cb8c570c6a)))) (q (q (q (w 0x395c1e583c30b36 0x1f722cdc81507e6 0x384c11d863710f2 0xfcc72b8d831372) (w 0xdac31d4879902a 0x33521b5cc590b3a 0x395c1e5836b08aa 0x21e475d8eb307e6)) (q (w 0xdae2cd8dc9102a 0x17fa1f9c3a9060d 0x2056747859b960a 0xc0a43cc08107f1) (w 0xa747144c579c2a 0x3a3c3728e5499ab 0x38a674083f89b93 0x446cb8af70039))) (q (q (w 0xdfc4624af79b3a 0x4c57b4e57870a 0x3ad60df807895ef 0x26d243cc07f10f1) (w 0x2afc46a4ebb865e 0x8ec13a4ebf9206 0x3b0e0bf8c829d83 0x116a762cca70ad1)) (q (w 0x2b1c4ba4ec78c26 0xa3c13a4ac792de 0x1a144b14ec9852a 0x19e44ac4ecb92b6) (w 0x2c3a765cecb0cf6 0xa7a587c6e9148a 0x1fc2614ecd8d96 0x3b462cb8ebd1d9f)))))) (q (q (q (q (q (w 0x4409a4ed39b3e 0x3b5e15e86d29dab 0x244a76cc1cf11ad 0x2b5276dc8ff07a6) (w 0xf4c48c4edd8d0a 0x31642cb4edf920a 0x165c7678e4e9dc3 0x2d6441b4e4f9aca)) (q (w 0x20fc47f4ecf91d2 0x123c24685d89dc7 0x3b3c1f18ee29dcb 0x2fae5f589049d9f) (w 0x3b3e7378e731d9e 0x3b8e76985b5087e 0x3b3a773cacf11d9 0x3aac37e4ecf8b6a))) (q (q (w 0x246c1698b5c9d57 0xddc41d890711e2 0x167437b866b022a 0x3b8c76985b518b2) (w 0x3ba60be8e9a96bb 0x3b32775ce3b0aa6 0x172476a86ef0d76 0x184c1b581fb02fa)) (q (w 0x16c42380170492 0x117c02e83c30b3a 0x3b4c5ae848f1dd6 0x73c45442499dc6) (w 0x3b361f188e096bb 0x1da583cb071b51 0x1a740578da997aa 0x23f2771c5991d7a)))) (q (q (q (w 0x2ffa6d3cda713c6 0x37746028c111cae 0x377a72bc01117ce 0x16744238ddf802e) (w 0x16c02e8597108f 0x1672776c45f0786 0x1ea2777c5971dd2 0x2f543ee8803173a)) (q (w 0x3bc606d80d300be 0x17c12280d100f1 0x8d472b8d9c848b 0x18dc778823f048a) (w 0x37745ce8d949caf 0x16d472b869917ee 0x3bbc25e84591d7a 0x18642478eed0aa6))) (q (q (w 0x31446d34e578492 0x3bc61e186349b4f 0x16640a78da50ad1 0x30dc1e185530b96) (w 0x1864243848f1cae 0x3bce6d4805e9caf 0xb1a77ac125025e 0x6042e180b31b52)) (q (w 0x12dc03e8ef50b32 0x211c7704da9986e 0x184c02d805d09ba 0x92472b8ef79d8e) (w 0x3be60c080b29caf 0x26d277dc23f0c6d 0x222c6164efd87c6 0x1f846288d650ffa))))) (q (q (q (q (w 0x365c6ee8e770f6a 0x8d4130801117ee 0x3bbc25e8efb048a 0x3bc422c86370aa6) (w 0x1864246848f1cae 0x280c75e4c2d8492 0x1a6434b8bf71042 0x20861248c2d0cea)) (q (w 0x2082616c38506c5 0x3bca410c2491dee 0x170c6d380db01a6 0x10fc77a85990aa6) (w 0x123c25b8ec70786 0x9244108c3718b2 0x17c74480769de7 0x3a2606d80d31c2a))) (q (q (w 0x154a77fc1951a7d 0x18cc77f8da71d12 0x3b1c2478ef30d7e 0x30dc25b83c318b2) (w 0x395c124843f1042 0x23cc1ec88da8d7f 0xefc13286b89043 0x11642a98c9b02ae)) (q (w 0x19ac37b86bb1de2 0x186424786bf0e06 0x9261248ef70492 0x3b4235fc5070985) (w 0x92430b4da79dd6 0x3b4676586fc9caf 0x39a44a84eeb9d1a 0x165c2df85b51caa)))) (q (q (q (w 0x2452734c43f0786 0x244448c8ef188f2 0x3bde23c88ea9de7 0x1852780c1db0601) (w 0x9247348da7091e 0x2c74327895a9b4f 0x2c744af4e698dce 0x84c13a83771cd2)) (q (w 0x1dc0ea81bf03c6 0x1a7405786750c66 0x11642a98ebd1dc6 0x92430a848f1b3e) (w 0x369c2cc85971cae 0x395e11a86368427 0x3bd2734c07d0d3d 0x6fa771c07d0d3e))) (q (q (w 0x1744234f0383aa 0x211e22f83c300b6 0x234c782c32505e9 0x36e446b4f0791d6) (w 0x10840e08e1105ee 0x1e477d829116aa 0x1d600980748523 0x2d403a8b070521)) (q (w 0x36c0ab80d102a6 0x2fda03ac05f01ae 0x36746cb80130fde 0x1fbe6228ac68523) (w 0x18dc563c6750dfa 0xa426dcc5b5046a 0x36e403a42918022 0x10fc2a985c90522)))))))))) (q (q (q (q (w 0x123c423845906d6 0x23f456788e680eb 0x23ac5678900908f 0x1d26dcc8470cf6) (w 0x18541098e970e1a 0x84c2e582491b4e 0xc9419c888e80eb 0x165c75e83c28427)) (q (w 0x18d414b863a9e13 0x18dc11a82449e17 0x2b1c78584b71df6 0x3c2c1e182910aa6) (w 0x18542478291087e 0x1d478485b50b82 0x32f2122c2491b4e 0x3b842cc848f091a))) (q (q (w 0x1d603a82450b86 0x23aa122c3430609 0x3baa563c8e914ba 0x16d41248da7887e) (w 0x2b40194ed39da6 0x1bbc73c87129dd7 0x92430a8eed08b2 0x4d2776ced300ea)) (q (w 0x16c02e859d1bbe 0x377e769845f0786 0x87418e86fd1d71 0x185c35c86751a7a) (w 0x1244135826f04ca 0x12dc62c805f1936 0x154c05a8eef02ae 0xddc2e785b50b82)))) (q (q (q (w 0x377c37b86ef1d7a 0x1d41248ed31dda 0x170c65e85988b9f 0x123c24686ef0e26) (w 0x12dc62c86f713d2 0x173c03f8c370986 0x23b203ac0750492 0x5242a1424985a6)) (q (w 0x389c0e945cf8a8e 0x10841a48726997b 0x26944a64727883a 0xa0411749a5929e) (w 0x22d26efc36306be 0xd6a6bfc9111afe 0x243c47283cd05a6 0x3ad434f435b91f6))) (q (q (w 0x165a713c6371a7a 0x166275ac4bd0b82 0x3af675a85c31dc6 0x3a7e2cc8e9f0ad1) (w 0x9ac1e34ed38b7e 0xf1e5eb891484d7 0x2f5e46c83351235 0x3bf2771c23f037d)) (q (w 0x9d2776c2d3065e 0xa8a77ec235056e 0x35c2a942a3897a 0x1aec35e85de9e13) (w 0x170c2cc8ef502e2 0x1e1b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1787965338231652358),(5,1153060606049755323),(6,292766964886396967),(7,270246767524896803),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,8302034751047790502047),(16,53881573122067),(17,101553901260615070033190937),(18,53881774424083),(19,106663500726279),(20,145140366901257),(21,1252017190694215698),(24,106663500726409),(25,106663500767378),(26,106663836401810),(27,109414427410578),(30,145138219417609),(31,145140367032329),(32,13423018121),(34,11275534473),(35,13423149193),(36,106663500726289),(43,1842014031989407760),(47,13691617436),(55,14942214005766452543494),(56,1139541013624791229),(57,837759151493054619),(58,8707912661913830965434),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,53881774465043),(66,38388006967739693316308998),(71,270246767659229204),(72,4611978783193183985684),(73,7859195713916340969522),(74,3431387165774643134493),(94,4611938249146934468633),(110,810733705035423890),(111,954848893111279762),(115,9335065933273479258269),(118,86871620378773),(120,382851053202726932),(121,12396716462477425541128),(185,954869236425367636),(187,77379554463061318086918296),(196,3136239257294674796552),(197,1297054836638056472),(198,1297071879269629980),(207,864779649745649816),(208,1008928922883293336),(209,1008911880453079192),(216,68725584339004),(218,1342132618984276011),(238,94569275629730),(239,98967322140834),(240,98967590576290),(249,10846928735012546469922),(250,8523096095),(251,10847144912193109418018),(253,11275657378),(254,11678318759),(255,11678310562),(259,32644133436415625268699177),(261,4464440851153048338457),(265,83571004350517),(280,49515893021059882311932294552961187875),(287,1058459173606678686),(290,869294245227561108),(292,8053547059),(294,9334926305739763105938),(297,14462675234789779685392),(307,1067457577909444781),(309,9298010295745849467036),(319,1342104577746755623),(328,9298239990322901139614),(337,129758144454863),(338,2292105426830756147329336514576390),(343,11215908654132681343016),(344,11216124826914795126824),(345,11216124835161333678124),(346,11216124835161333661736),(355,41875570517270123637318566968848384168),(356,1080961229026328744),(366,118779101842672837326028818),(421,7859177769894965215396),(429,8265006138408942518298),(437,1062977619862528191),(468,112162871140533),(471,1139522868595876012),(480,1135012671898730676),(481,14228742341),(483,1080969472208920640),(505,918837140468826260),(506,140754468716763),(514,8634076146023091626146),(518,122608164495519),(524,1067482319001313434),(534,117572721930475793989894150),(541,13624737991),(544,69825901084719),(548,562996688169050185),(557,112163609419970),(558,116561655931074),(559,116561924366530),(560,128107333427397),(564,1468216364308684866),(565,1468229558850879559),(566,1468229558850871362),(570,113263121064130),(572,69827377897575),(586,132507057873052),(589,8560212598639050645640),(605,7637866384454172639403),(609,128656686538949),(641,14462675240287337824262),(648,9445818456959444689056),(650,1513254010252525640),(651,1513271052884099148),(660,1008921229322191048),(661,1080978823360118984),(662,1080987069898670284),(671,1085497268340744399),(682,117111143178393),(684,68726725124165),(690,36391795031464162895557147445024383079),(704,65289410679062857581273236),(717,15704358980),(743,46734747664413),(761,58829979541554),(762,58829375422499),(784,193132549993065123368197554182),(785,90069069184355891866329122),(790,586854610503392973041473765539),(791,9445818464106941358256),(811,68727060570157),(821,16980517057),(822,138554573168874),(823,1071985916682657962),(825,9298240007917838893258),(836,481941791554527273),(845,16108085482),(846,112161730027669),(853,21103076649221157653084487537704173574),(859,8892407134146174632096),(860,1139541563380416668),(863,131407344656581),(892,140754468831293),(897,140754468872427),(906,1751936541212688390),(907,103366643761215),(908,1769950939722170374),(909,1080956278068961333),(910,1805985234970443792),(911,15089787958356128956422),(914,3252489),(915,633893007081312119729128022171),(916,499930348655099951),(917,1783467236833591312),(918,14794640053176776130566),(919,1823999633479925776),(920,117570176023058208151322642),(921,1062978718233223341),(922,10140227016895845920811819837317568344313110331398),(923,14610172612439680614406),(924,3186967),(925,3186987),(926,72844901930781155104465056),(928,3219733),(929,3252501),(931,2535489386385262585726113167949840),(933,3252503),(935,3186971),(936,3219739),(941,14314907612571175788578),(942,3219749),(943,3252517),(945,3252519),(947,3350823),(948,3219755),(949,3219787),(951,17614096474918247351157474233877225490),(955,3800358079344857653273),(957,3219805),(958,13466474479869688414214),(961,3219773),(963,4685896383120481574938),(964,3318087),(965,1582186424452580546205703156662278),(967,68727060783189),(968,267420438916577909089035952156),(969,3252549),(970,59379802611780),(972,3187015),(974,3252551),(975,3318091),(977,3187019),(978,981891382267494490),(980,873800593164091450),(986,873790697559441448),(989,3187039),(992,106663500726374),(995,873787398353469464),(999,3187055),(1001,873797294629208116),(1004,900826588974825544),(1005,1053948976305422442),(1006,106663500726398),(1007,69825901109295),(1008,106663500726392),(1009,797172872333721656),(1010,123158322757778),(1011,4899495972),(1012,8892402629997261094961),(1013,562999986905301060),(1014,8191340759310620917906),(1015,138554572259396),(1016,69825095778335),(1017,68725584134173),(1018,68725584175133),(1019,1135013769598091388),(1020,292764765661798420),(1021,8389140525),(1022,106663500726326),(1023,69826572541994),(1024,292766415063523360),(1025,873803891698974784),(1026,59379332751380),(1028,70124486750212318741995656),(1029,954869784503271508),(1030,59380540481577),(1032,463906499706937385),(1034,138554573144132),(1036,828761848514101396),(1037,314460346836157933512206549008),(1038,68723436593193),(1040,864793391559860282),(1042,65289853509026811628535944),(1044,1157557611157856458),(1046,30789882634260),(1047,11275321414),(1049,131957099831405),(1051,7248633924),(1053,105565599555678),(1055,8389484612),(1057,128651317190724),(1059,102263105044574),(1061,4169450608248899780682),(1063,7951019021048765528026778211319814),(1065,128651384201310),(1067,1053941280126517316),(1069,4685981960860928057385),(1071,62129655504975),(1073,14315182367884989136912),(1075,69826572116015),(1077,828761844487045181),(1078,981897980142665818),(1080,101167217483883),(1082,69825297129503),(1084,13893099706),(1086,11216124833512066236456),(1088,4464404833902042333206),(1090,490928097269751840),(1092,878300893853974677),(1093,92369178271801),(1211,105565196329013),(1212,105565196853305),(1213,756671262214266934),(1214,864783495552507958),(1215,15033155646),(1216,828761848581218452),(1217,1071986469458452675),(1218,14462598659850004201478),(1219,193138595101796557928137883654),(1220,255039224581488759049782706192),(1221,123159531028549),(1222,68726725025845),(1223,68727060570165),(1224,69826370822199),(1225,869299194237984922),(1226,139104127639708),(1227,68725651185693),(1228,11073847394),(1229,210470662604424519479910858758),(1230,188186834870868059434191552518),(1231,2170460491646858796317150567071750),(1232,1062978719374139562),(1233,382836208453361689),(1234,128657893761062),(1235,954832947575119956),(1236,1769956437951479824),(1237,193141617416390630498019442694),(1238,1062978718233223331),(1239,1071985916615409820),(1240,1139541013624758459),(1241,9298240005711365685316),(1242,3800308533151081578537),(1243,869298094726176922),(1244,122060489056403),(1245,986391685037809818),(1246,1008905282778734613),(1247,972894624077348885),(1248,140754468577483),(1249,60480320782378),(1250,4685981961960171184183),(1251,68726657916981),(1252,68726859587658),(1253,103366240927781),(1254,62129789820970),(1255,1071985917487964323),(1256,1747441190875791432),(1257,216060678782982),(1258,53882177364018),(1259,851282594758877330),(1260,7248601124),(1261,53881774612516),(1262,140209296686012104765858015539239839727622),(1263,128651317190765),(1264,58830784970802),(1265,6912770084),(1266,495452590436900937),(1267,69826572509246),(1268,139101912703165),(1269,77380144655277889508679840),(1270,14966317118),(1271,118761551667395),(1272,129207314800794),(1273,68725651284027),(1274,1139515171880214682),(1275,77380144655278989221634208),(1276,68727060881444),(1277,8523472958),(1278,122608432963758),(1279,118761551667401),(1280,139104396091548),(1281,14966317166),(1282,8523489359),(1283,534852968530378137405884260450),(1284,113262516822174),(1285,69826572509222),(1286,6912786470),(1287,7382818886),(1288,69826572509254),(1289,1139516820946329764),(1290,69825901346895),(1291,130305551278274),(1292,252231819259576340),(1293,8389533788),(1294,4464494909193460293657),(1295,562984042241630234),(1296,869297544769216676),(1297,77380144655278989020307616),(1298,8389533756),(1299,69825297129527),(1300,118760544583775),(1301,69826370871351),(1302,16040058974),(1303,70124486727690471777525896),(1304,1153054010859258063),(1305,50583239729188),(1306,1139516820946329748),(1307,77380144799411770624311449),(1308,68010047216050380687458440),(1309,9445746397715736567965),(1310,2576143350272859703850055873200134),(1311,59380205264969),(1312,139100771754093),(1313,68725651284021),(1314,8389484636),(1315,9445602257235134111805),(1316,14351864156061918576646),(1317,563008783870763081),(1318,1747438439814627344),(1319,62129588314185),(1320,62129588052009),(1321,3136239257296285614109),(1322,572015983460884535),(1323,817073675336435017756311044138),(1324,279253966913970198),(1325,7248601156),(1326,7584178244),(1327,4685765759488022167590),(1328,828761848245362796),(1329,959372836119945369),(1330,8389484604),(1331,7181344845),(1332,210474894693374926569259270150),(1333,56629546901545),(1334,16980082797),(1335,572019281995767863),(1336,1139543212715417788),(1337,53881573171219),(1338,139104396083425),(1339,2398342472200383512598),(1340,68726658138172),(1341,14698496095),(1342,68726054035529),(1343,69826169856038),(1344,292766415130648598),(1345,69826169856070),(1346,7248633892),(1347,69826572542046),(1348,8389484580),(1349,16980475965),(1350,77380107905920324871979168),(1351,12818833502),(1352,131404995027042),(1353,50583239802953),(1354,508967238280683561),(1355,15905603620),(1356,252230719546662932),(1357,56629412667433),(1358,270246767524913172),(1359,12684599388),(1360,53881573138485),(1361,292768064599400474),(1362,60480052191267),(1363,495452590436704297),(1364,60480052191273),(1365,3136198723250170396697),(1366,69826572509278),(1367,15905603652),(1368,77380144848943668266000478),(1369,59380540547113),(1370,118761551200325),(1371,65289853013548929068187684),(1372,71939757236704607144108230),(1373,292766964819337252),(1374,62129588461638),(1375,68725651234869),(1376,8855500134099086557358),(1377,3800281511003225923606),(1378,418867204697006109),(1379,131957099364406),(1380,314474551308705530535108280326),(1381,13221331042),(1382,11073765444),(1383,69825297080375),(1384,69826169856094),(1385,7584178212),(1386,69826370871355),(1387,24483441382610166218039332),(1388,68725181480989),(1389,4685765759488022192150),(1390,139104060186805),(1391,6912884786),(1392,122609439637699),(1393,1058450378654703779),(1394,508967238280912973),(1395,46734613487686),(1396,50583239729172),(1397,129758144053359),(1398,563012082741190729),(1399,77378373691270222939275325),(1400,68727060938832),(1401,544969643463712790),(1402,4611978786491785936941),(1403,76171182000725206135717956),(1404,508966136890007593),(1405,270248416993779748),(1406,123709353918612),(1407,1139543212782231701),(1408,14351918195407746891782),(1409,53881573171253),(1410,1917027),(1411,12483723315),(1412,188186834760201105790816354310),(1413,292766415130648614),(1414,59380540809289),(1415,1053947878404235356),(1416,524942193923181557990164701330),(1417,131957302050973),(1418,105561639608379),(1419,105561639993403),(1420,571990141984759834),(1421,11953976594708134690852),(1422,7382818854),(1423,140754468479163),(1424,72846562326919315621159088),(1425,1058459725174702275),(1426,12684599404),(1427,455613017697830243396192403493),(1428,1085498367852232860),(1429,9445818463007429746864),(1430,562980743304069149),(1431,55616823314329231759868007),(1432,60755311598650549368701076),(1433,562980743303954461),(1434,1053958868621434964),(1435,1153060608667033787),(1436,1139539911093215405),(1437,1058450378654703791),(1438,139103993340097),(1439,188186230592479744849797677072),(1440,8892402629444485013660),(1441,9445818460807802511536),(1442,77378373745326615895974041),(1443,1927004719782087703327771707179014),(1444,139104395731131),(1445,65289632134584929007206536),(1446,8670969634168966987923),(1447,69826572542014),(1448,65289410679062857581273238),(1449,69826169856062),(1450,131403384914083),(1451,4464440855001540362265),(1452,128651249950774),(1453,959372835851509917),(1454,92362601046053),(1455,1071985916682657955),(1456,8560293671679284551816),(1457,279255616248537126),(1458,92367097372725),(1459,98967321780281),(1460,864790095776915513),(1461,127961291594075644193300841144209903845382),(1462,14227890260),(1463,50583239802957),(1464,151098332143503642042877495923767377002502),(1465,140754468823233),(1466,58830784667689),(1467,7181320242),(1468,207996897813956156608928170000),(1469,1845887460767726324000140757696518),(1470,8523669551),(1471,2576059161281805791331996049473542),(1472,21103746045494288901794483891742048262),(1473,9445818463007428960337),(1474,571989592027619350),(1475,508967236401635369),(1476,572015983460802601),(1477,292763116193030185),(1478,24483625881584896529629200),(1479,9445746397715736567961),(1480,14295793817),(1481,2398342472750139326484),(1482,255039224581425708654999519248),(1483,53882177216562),(1484,140754467790909),(1485,30830486434547406045691932),(1486,69825297129531),(1487,307042983687591149205452980240),(1488,7248076835),(1489,1787979085415464966),(1490,62129789821002),(1491,1751946989861617670),(1492,9445746394416664518805),(1493,572019281995718711),(1494,3136320322089578283044),(1495,544967994061987881),(1496,97314363261008),(1497,131956428759151),(1498,113261375971486),(1499,50033483989069),(1500,69826169520175),(1501,68725181521949),(1502,12175328524639866028107),(1503,128657827389637),(1504,571991791252185129),(1505,59378191736873),(1506,8855247873136459685929),(1507,60480320806954),(1508,30789882683409),(1509,360328106927792153),(1510,2693476862731758125081),(1511,140754468741339),(1512,131404525985950),(1513,382838407678042141),(1514,1071986469458256035),(1515,864790092958343225),(1516,59379332751396),(1517,14899961883),(1518,50583239565331),(1519,698092031129903154),(1520,499930348118155300),(1521,69826572148783),(1522,46734747705364),(1523,7600842277073078861864),(1524,105561572499515),(1525,1135009369202589759),(1526,1769961388371099654),(1527,1080992568462794863),(1528,1053965466630742119),(1529,12212095882857438904326),(1530,56630553681956),(1531,113261375897726),(1532,1080992565509873716),(1533,1080962875139153972),(1534,14499523693537323687942),(1535,544968544220520489),(1536,1013429226659545112),(1537,128651384258671),(1538,927837191354335352),(1539,765704306636906655),(1540,28110846098317549125206032),(1541,1270064574820999191),(1542,1080980467325198420),(1543,38386826277023841251713074),(1544,927840490963058740),(1545,8389042221),(1546,8389091373),(1547,68726389317673),(1548,118479416146543790858043398),(1549,562984042241605677),(1550,252230718942634004),(1551,4686035994707587719221),(1552,1058466322579816604),(1553,28715308981086772334297094),(1554,123153825906747),(1555,38387416644891793995292722),(1556,1468229558850871315),(1557,3800308534800416170025),(1558,4611951759945816686618),(1559,981854545339342938),(1560,69827042353263),(1561,98966449619093),(1562,14295441556),(1563,14698496159),(1564,307032101584111000490510352400),(1565,1071986469458387117),(1566,1053947873505157184),(1567,307032101694804979030184656912),(1568,68727060521013),(1569,563012083210625065),(1570,1032291),(1571,1252017190694215701),(1572,14295834820),(1573,14295793685),(1574,105556941905961),(1575,50583642480708),(1576,123157383282747),(1577,1193495685648056336),(1578,563016477834649641),(1579,918840439205175444),(1580,13624737989),(1581,118761551651016),(1582,60480052076579),(1583,499930348118155272),(1584,14499469642643938623494),(1585,69826572410959),(1586,68725651234845),(1587,69826572066863),(1588,7584202769),(1589,69826572509201),(1590,572009384780570632),(1591,409874300838453321),(1592,15786306647902897104744663883326816262),(1593,62129789821008),(1594,508953492304863273),(1595,1153045214363582624),(1596,752701396169895883961522225160),(1597,8389533713),(1598,139104395993276),(1599,1080956277935153192),(1600,1342130966160039973),(1601,113261375897751),(1602,1139543212715417661),(1603,77380144857966262831554733),(1604,423388948615307290),(1605,8892344072205176938656),(1606,69826371084367),(1607,13422329873),(1608,139104395132992),(1609,481941791085076530),(1610,14497259589),(1611,69825901322319),(1612,38386715465946211694018566),(1613,139101912670389),(1614,14295867593),(1615,270246767524782099),(1616,252231819058339862),(1617,544968543952085028),(1618,14647097636781285597190),(1619,10403119255),(1620,869297544567750809),(1621,2089281327771555914133071485616144),(1622,235231579674516340720154148880),(1623,15101239492),(1624,5503361059),(1625,1468216364308684869),(1626,1008919579249197214),(1627,445889352217042980),(1628,486421748863377444),(1629,37782916724511538575581200),(1630,188182603630526434778720469008),(1631,104466155413658),(1632,1067456478330593434),(1633,382851052867067929),(1634,120410080764061),(1635,103366643630143),(1636,9335115386546978947104),(1637,252231819259592726),(1638,99516809379901),(1639,116561924366499),(1640,7181082669),(1641,15101239444),(1642,9445818463005819003055),(1643,210470662272369615354256818182),(1644,1751943140833026114),(1645,50583239802947),(1646,3800470662737129971748),(1647,4169256925423215099940),(1648,213861655527430),(1649,210474893807931214330339803142),(1650,57732997009081030029770888),(1651,59380205002793),(1652,68726657818665),(1653,698225990808482368784529850389),(1654,28110661563311823107014692),(1655,68724644552745),(1656,445903097857089556),(1657,382851051658977300),(1658,441403896477818930),(1659,563000536661114930),(1660,1071986469458370735),(1661,69823149367319),(1662,571987942693027887),(1663,292764765661839405),(1664,71637525696216612669448346),(1665,68726724976693),(1666,139103321989308),(1667,4685725226541284319257),(1668,486442642067595285),(1669,1071985917487964335),(1670,292768064398032925),(1671,571987942693027871),(1672,4464494904794943995929),(1673,6494015113553259855929),(1674,869299194237984938),(1675,117111478845588),(1676,68727060471853),(1677,122060489056415),(1678,188186231035255650212670308368),(1679,12175256455500821782597),(1680,14647174186978827886626),(1681,495452590437032015),(1682,102266259726501),(1683,68726725189709),(1684,8389304397),(1685,67405584373814655582396552),(1686,292768064398008357),(1687,2398355983549021437997),(1688,68725584338964),(1689,1139513522209980564),(1690,131400162828343),(1691,292768064330965030),(1692,927837191354384408),(1693,490946789235949621),(1694,131405465313438),(1695,8892344072204908503200),(1696,118479416074478498493890566),(1697,76473450484245892672528553),(1698,113261375897654),(1699,9445818456959444754633),(1700,140754468823221),(1701,140754468872379),(1702,53881573171235),(1703,752701396206807393104721936416),(1704,102265387180183),(1705,981873240057274514),(1706,59928887050277),(1707,314474552267949734816355844102),(1708,954870333856481429),(1709,128655344074810),(1710,72845197051658138817970329),(1711,1139515171880214698),(1712,1085498917607686291),(1713,77380144857966264442167465),(1714,118761551470745),(1715,120410080764051),(1716,851211119455666196),(1717,68726725238869),(1718,117111478493332),(1719,1071986469458370723),(1720,68726725238861),(1721,986391685037899923),(1722,490928097672495149),(1723,64080005230588764028600466),(1724,56826302738948395008434244),(1725,56826302738908812119932965),(1726,14899961931),(1727,58034637956473803808112672),(1728,139104060137653),(1729,129207516225731),(1730,245137820477690364107902099476),(1731,68726725025851),(1732,94569476980901),(1733,571992890495377446),(1734,8006846293677092020370),(1735,1927029481605187991500538247249926),(1736,810737553594581141),(1737,571989592027619366),(1738,927847088032825408),(1739,113261375897702),(1740,70125113957525223174865049),(1741,70125667485961969869537416),(1742,1135020367473262716),(1743,122060489261253),(1744,1080987070771192017),(1745,1008926177526521949),(1746,102265051635863),(1747,131957100421214),(1748,2810221966765890405678003036055538074131882132),(1749,172882053737965714429857608114666477846534),(1750,10994736877532027912235),(1751,1004412131129745566),(1752,111608819728491),(1753,10404224894390134603803),(1754,5192893617573520432040601749684385),(1755,8855247873140889280564),(1756,1080966173674037342),(1757,68009678281174955219755060),(1758,571989591960371222),(1759,11208081511),(1760,77380144848943669944123561),(1761,72846082666532455566549145),(1762,4612194960923569881133),(1763,60755311630180695435149465),(1764,1135039063196926020),(1765,810714457205800985),(1766,1053941277374930996),(1767,8080592741425252483229),(1768,14966841471),(1769,21104030009141026933439762105756680198),(1770,864779649745617045),(1771,8892398120349648748704),(1772,122060488827037),(1773,8670983144969795371167),(1774,927843789497942074),(1775,737844302162181460226912567322),(1776,1013427027838517396),(1777,9298212954429740531810),(1778,2367765),(1779,869298094323474580),(1780,869298094323507353),(1781,1080969471201894455),(1782,1067456477927940244),(1783,103915929772194),(1784,9335137999664885350570),(1785,463901551501918253),(1786,255041340828965974745089818640),(1787,269893900516243570783747801104),(1788,571992890495279139),(1789,139104395993275),(1790,1139522868595875996),(1791,139101912670395),(1792,112163139592379),(1793,557140121031340029752542199960),(1794,72846377827951732873371808),(1795,20771073923561114127005396689777459206),(1796,1153060609002840245),(1797,140754468872373),(1798,846777897163497635),(1799,105561236906009),(1800,105563317805113),(1801,1058467972921122988),(1802,112163139592373),(1803,77682376290325531360313508),(1804,4612095892728226332698),(1805,7527140877968797434009),(1806,56826302738952798155849876),(1807,465521072037501322492722258073),(1808,999917878425231510),(1809,1080961229026295973),(1810,71335294313373298058428578),(1811,4868362683606936435946722249916562),(1812,1062978717495017630),(1813,1153060608667123905),(1814,1071986469458632899),(1815,58337459986447837458366600),(1816,1000289404063883448084546781216),(1817,7084094699996185042998),(1818,6936804533563641110676),(1819,14295670937),(1820,941365035351441603),(1821,128657558904986),(1822,9445746394416463519904),(1823,123710024827006),(1824,8456618022),(1825,1135019818724311220),(1826,1135026959710658645),(1827,105565935427742),(1828,8892402629446632841372),(1829,8892402629446632571036),(1830,8781708645408460726443),(1831,40047740014007966304162925887322890421),(1832,28110846098320297904275472),(1833,1080992565509521460),(1834,1135039063197188164),(1835,1071986469458272429),(1836,3800308533151081603113),(1837,139104060276923),(1838,131957099724838),(1839,7181205540),(1840,64080005230591513344573586),(1841,15704031268),(1842,15704825924),(1843,1139542662959595707),(1844,131957436039327),(1845,8855491096660711178348),(1846,1053947874444312638),(1847,138554169606212),(1848,8633886966796362989636),(1849,1135035755266605118),(1850,128107333345477),(1851,72846562344933714600403120),(1852,139104060276929),(1853,1135039063196975172),(1854,1049455824656179348),(1855,815245002385178787),(1856,129758144225455),(1857,9298167921732807360636),(1858,837756402512601234),(1859,8855274894738653503546),(1860,39216546534038772108407531469484056725),(1861,842269348727128227),(1862,131957099839556),(1863,138554573144173),(1864,98964503207993),(1865,1135019818925662394),(1866,77380144857966262630260912),(1867,16913399928),(1868,131957099831356),(1869,102265185853589),(1870,1080992565912174650),(1871,8191340775805979959482),(1872,76473450493255290950525104),(1873,72543150109230114912059504),(1874,5111756550914141336767708429549744),(1875,1049461872507076805),(1876,846776247090618516),(1877,1134976933408104542),(1878,1135035757481656431),(1879,918840439003709588),(1880,1135035760233144444),(1881,8228234248008869593235),(1882,129207717552335),(1883,1062978718233256111),(1884,6862999512626139430932),(1885,4464575970687882510377),(1886,594282554151322940042749952159),(1887,837768495127003228),(1888,71335294173757310892351652),(1889,113262516879511),(1890,999917877820874904),(1891,8892380094404589273257),(1892,8707723493685574607012),(1893,131957099847791),(1894,954832945628569659),(1895,1135035763924615236),(1896,131957099847774),(1897,8302021240248237269178),(1898,7600896323567142273179),(1899,77380144857966262831554735),(1900,1135006070465699877),(1901,8633941019887630368831),(1902,572015983460884539),(1903,9298023806541174374463),(1904,122060489162949),(1905,8670897547437199876254),(1906,9445782428162425692357),(1907,69827042197563),(1908,122608030015637),(1909,106663500767381),(1910,4686017986905946644521),(1911,120410080755861),(1912,8855301916336417726528),(1913,1135039060378640448),(1914,589330793994154389098380648603),(1915,1080933737946734646),(1916,1004390138414006419),(1917,8781713157804248031390),(1918,71335294196275858717909156),(1919,8892344072204908503199),(1920,846777897163530409),(1921,779216205366214819),(1922,4464382312055480664084),(1923,72542190549741417510879252),(1924,118761551274137),(1925,129758144315567),(1926,4888645093211584370189178985005215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2442787cdb90df9 0x241a788c8fd07a6 0x2c40194be997d2 0x37566ea85dc8163) (w 0x66c789cda50b31 0x123c2df85db0ad2 0xc1a78ac48d090e 0xd0c1804f17816a)) (q (w 0x1a147884f199c2a 0x253278dc7011db6 0x100a78ec94f0d0a 0x15e46b24f1f828a) (w 0x23d41e989089e43 0x3c9656a88c49e47 0x3c9e5ce83c70df9 0x23c2794c5bf0b2d))) (q (q (w 0x22fc48d88119022 0x2b02795c90712c2 0x3a6a560cf0b0546 0x2a9c4604f2d80fe) (w 0x18ec7314f2f914e 0x1ec03b82909e63 0x2a6c47e4f3380f2 0x3c2c34f4f359156)) (q (w 0x32a46bb4f378c6a 0x3a2c0094d77873e 0x3a2c0fc82909d17 0x24d45c488e08523) (w 0x26aa79cc933115e 0x20fc3fb4f3b96fa 0xf0c7944f3d8fb6 0x1ec03b8af69e7f)))) (q (q (q (w 0x26b440a4af780f2 0xf0c6b3843f15ee 0xb1a40ac0751b02 0x1a8603f807d0d42) (w 0x3a2c5aa828d0da5 0x142c6cf4af78026 0x1c4457b8081058e 0x35dc6c089ad0d42)) (q (w 0x26b402e805b1cca 0x10fc6b3845f0fca 0xf0c79f88150c26 0x117603a846108ba) (w 0x17c1b682371e65 0x1a8630a84590752 0xaec1b682fd0439 0x75c009823d03f2))) (q (q (w 0x8dc11d8f3c902b 0x2bde1d4805f06da 0x30dc35085c91029 0x165c22c80410c32) (w 0x36c0698af709ba 0xdac6c08d650aa6 0x1a8603a845d087e 0x1f045fb85650df9)) (q (w 0x16d4350807900f6 0x2bdc26e8c370b2e 0x1d46c0836b087e 0x11742a980d301b6) (w 0x1a8632389128acb 0x205622e856b0ac9 0x2bde33a86fd0fb9 0xc1c6bbc3690c72))))) (q (q (q (q (w 0x1f042f286030382 0x28b47374d9f935a 0xc14122821b1d4a 0x2c1456686190b6a) (w 0x298a10dc5b51b3e 0x205410d4245873e 0x3b842ce8d6709c2 0x123c2a68c5908b6)) (q (w 0x360422e843f0aca 0x90c1ba421b80ea 0x24441ec88e688bb 0x20566f588ea8acb) (w 0x18d2566ced91179 0x1bda57bcd6715ee 0xf644894d9f875a 0x4ac02f4deb91d2))) (q (q (w 0x39962cb859909ba 0x1f72745cf1d0df9 0x359c3e087db15a2 0x1d420285b5177e) (w 0xdb41d68e7a880b 0x2c1421f8e65046e 0x3a962e480129cf7 0xddc76cc36d047a)) (q (w 0x3c7621f8e551d32 0x3c7479ec5bf1ccd 0x101473d8bbf186e 0x180a73dc36b00ea) (w 0x3c765828e71159a 0x184c11b836d075a 0xdac21f8ee11cca 0x39ec03a84050436)))) (q (q (q (w 0x86c21f8f1c9e83 0x3d165168e769e87 0x4c0fc8a2d053d 0xf241628e6f0b92) (w 0x10141b5843f06d2 0x16740958c370b6a 0x86c03a8f41177e 0x39ec7a18ec700ba)) (q (w 0x30dc202836b1db2 0xf2603a8f41177e 0x73c45a8685116d 0x2c1437e8dcd0c06) (w 0x86c2da843f10ae 0x7e414f48579e82 0x19741ee877c9db3 0x253434288391226))) (q (q (w 0x3b64752477d8512 0x2c1b486bb0d96 0x30dc1e488570dee 0xdac7a08bbf0b3a) (w 0x2e73d840500ea 0x1f4c3e08a9b0f69 0x2d7c5aa80128793 0xdb44dc826f0792)) (q (w 0x165c25e836b087e 0x384c11d85990262 0x101610d800b00ea 0x4c44dc826f1c4d) (w 0x1014763836d0476 0x384c26e84bd0476 0x1d41b585970b32 0xda431d44058016)))))) (q (q (q (q (q (w 0x2ab43ee47b58b3a 0x3aca42bc7c1003a 0x17c0ab88571df2 0x16d41ba823b0482) (w 0x215e3da859508ba 0x16d457b859506dd 0x1014005807506d6 0x2c03a836b15c6)) (q (w 0xf246d48eb29537 0x18cc02f83a302ae 0x16541ba823b0482 0x1ed426e8dff0f6a) (w 0x165422e43c9887e 0x12341e4445d935a 0x101422e821b0c32 0x2a6c1b580750016))) (q (q (w 0x359c6bb859c8437 0x2a6c10d8ec709ba 0x2c202845d0b6a 0x215a10dc36b00ea) (w 0x86c54d87b509ba 0x2c03a836b080a 0xa8c78580148017 0x3a5402f4075986e)) (q (w 0x23a210dc233052e 0x1a1414bc913144e 0x39cc37e85650547 0x138470043c99cde) (w 0xdb473783c91e8a 0x10fc30c82bb0436 0x1d42ce812b06d6 0x3c721e4c00b0872)))) (q (q (q (w 0x541e484058c26 0x1d42da843f0b82 0xf260058439186e 0x117627f850b0da5) (w 0x5475382bb1561 0x10fc30c8e6f0b92 0x10e461b80750b6a 0x10fc20283c90016)) (q (w 0xf26005843900ea 0xea473784e11561 0x5415d821b06da 0xdac21f86190b92) (w 0x117400a421b8b6a 0xea41b6823304c2 0xf2410d845300be 0x30dc03a812b06d6))) (q (q (w 0x86e00584390b3a 0x25f4195832f1159 0x16d43858e8a86d7 0xf242df87108793) (w 0x245a1e4c43f1cde 0x86a202c8ed07b2 0x2c21c80750792 0x1d42da8da68437)) (q (w 0x86e10d800b0872 0x1bf438086850ac9 0x1ed637b821a8793 0x244c47483d912fd) (w 0x37ec2da89570792 0x86c03a87b5074a 0x37f21e4c00b0872 0x3cf23dac6f708ae))))) (q (q (q (q (w 0x1bf210dc21b0792 0x1d476743c99e36 0x10fc005821b0872 0x1ba426c86e680eb) (w 0x25f619788e090af 0x167461b89d70ded 0x10e400c821b00ea 0x191c47f40758016)) (q (w 0x275e70285da8437 0x165a54dc5e712cd 0x2e005843900ea 0xdb203ac2a30df9) (w 0x21dc60442a39c02 0x2ac615e84208873 0x2bde1b6828b0839 0x30de41b8bc3116d))) (q (q (w 0x30de61b883711a1 0x359e2e485cb0029 0x35de1618e0104e9 0x380411d8ae303be) (w 0xdc019856883bf 0x234452189129b4f 0x22bc0f688e09b53 0x23cc52a88da9bfb)) (q (w 0x381647f890711fa 0x235258acb1517d1 0x167a713c917071e 0x264a739c0150262) (w 0x2b244b34e7b8266 0x257a745c8771072 0x2d4c43988351592 0x39b437f8dcd1d16)))) (q (q (q (w 0x3a560ce89d69d17 0xa541234ea58ae6 0x3a2a753c36f06e6 0x12e400a4e8b96d2) (w 0xb3c0f381b68973 0x1dcc15941b7838a 0xfbc55841c59602 0x3ace2b98dc29563)) (q (w 0x33e2763ce811675 0x19d45ea4cf98d32 0x3be60088c049d9f 0x177270dc3451c35) (w 0x17a78dc5df0926 0x16642cb812b0966 0x3c76237843c8967 0x3a0674081831df1))) (q (q (w 0x25ca79ec2bd053d 0xe841334405880a 0x3d0676586fe84cf 0x1bf440a867b0ac9) (w 0x18c41b94f438e02 0x3d1e7008f458b3a 0xd727a4c16301f1 0x3d227a5c385059a)) (q (w 0x8a45754f4982da 0x1662575c35d0dfe 0x36c2ab4f4d8252 0x232419288e09e9f) (w 0x231c19288de9ea3 0x340c31f8aea9ea7 0x15c42b44f55870a 0x2c5c7024f578b7e))))))) (q (q (q (q (q (q (w 0x59405089889c0b 0x5961698aa314ee 0x242a792cf251185 0x155a7acc8f715aa) (w 0x11bc01b4f5b81a6 0x36c66d885969ebb 0x3d7e34286fd0b6a 0x3d7c46789c71221)) (q (w 0x3d862a082fa938f 0x36a4738838f039e 0x244c46888b7126a 0x36a65b489c7160a) (w 0x67c24c81050aa1 0x1b040b8814d0016 0x149c2bb8d4713ae 0x2d468b4f638b32))) (q (q (w 0xe3c0e7843f05f6 0x244c46888b71ce2 0x2c1430c8da9138e 0x12a44e149c796d2) (w 0x1da43b5842904fe 0x345e12986030c92 0xf6c6688ce709ee 0x29fc5418acd06a6)) (q (w 0x22f47558ead11ae 0x257c4b38edf1232 0x15fc74589c71106 0x33a446749c7960a) (w 0x308a6d4cf5f116a 0x3a2e27b8e7182de 0x3aae37e860b0dfe 0x149c2b885bf0bb1)))) (q (q (q (w 0x36a44a78f5f8e16 0x5bc5e0878a9b53 0x18627b2cb5309ee 0x2a0a6d4c9c71b52) (w 0x2c740f581ed1eca 0x22f475688d70dfa 0x2114441895f12ce 0x271e4e383fb1b52)) (q (w 0x2f0467381cf1a2d 0x334414284f71792 0x30c41681f29a2f 0xf645338a4d0eca) (w 0x22b44578b0100de 0xb46688d1710a2 0x345e142816f09ee 0x1894315864b04fd))) (q (q (w 0x36a616e80050952 0x1da43b58bed0dbe 0x2e2462e83d314ce 0x229c46288c904a6) (w 0x2c142bf8d1710aa 0x2a0c27b802d16d2 0x2d4c14286850dfa 0x15ec6194d1794fe)) (q (w 0x1b04005854f0aae 0x16d468b83f50b32 0x1a144e386190dfa 0xfb45f68aa09a2f) (w 0x2f4c061878d105a 0xa14656806f130a 0x33445338b5302de 0x3d9654184f714fe))))) (q (q (q (q (w 0x345e4e3866b1a2d 0x3d9e41a88731845 0x3da629385710bb1 0x3dae2da894d0e0a) (w 0x5c47b6c14d033d 0x3dae7b586fc9edf 0x7d41ff8c851299 0x15fc37d8f67190b)) (q (w 0xbea7b3c68b0d1a 0xf745c080c3071a 0x3dac3458f670e02 0x2e06488883510e6) (w 0x155c37b80b51ad1 0xcdc0e78b809ad3 0x24cc33588cf116a 0x18fc325800b1ad2))) (q (q (w 0x233c67381cf066e 0x2c1430c8d17116a 0x2fb40104b81938e 0x13dc0b78253172a) (w 0x182c30686fd0dfe 0x180c2238cdd18ba 0xffa68bc1cf066e 0x2c0439781f5071a)) (q (w 0x35d432e87c50f96 0x37cc16889dc9ecf 0x2c043e2865d00a2 0xf747b349dd866e) (w 0x337468b868f13ba 0x180c2238ce709ae 0xbda4eec1cf066e 0x1cbc0618c1d1492)))) (q (q (q (w 0xcdc32e87c50f96 0x2ebc59b88fe9493 0x277448987071492 0x35a426b8935088e) (w 0xcdc31f800b0c06 0x234445b8ce7039e 0x2e0443b883912b2 0x2c1435189c70dc2)) (q (w 0x1c2c0ce8a36938f 0x2926727854e946f 0x2cde3b587691b51 0xd645ca842f1385) (w 0x10c4234435985b6 0x8b45e34b8189ee 0x1b7a59bcb3700aa 0x1e741f68b8106b2))) (q (q (w 0xb403787370f1a 0x5bc27b81ed03d6 0x2e0459b86de86b3 0xd643b4879d15aa) (w 0xb434282530e6e 0x13dc0f381ed03d6 0x2a0c42c8b5302de 0x15fc58e86fd03da)) (q (w 0x2c1423b868505be 0x13540a58cac86b3 0x2a0c5be8b5304b6 0x2a2441f8a4514ca) (w 0x1e3642888bd07db 0x7cc5c081af0dbd 0x1bc39b87650f3a 0x295427b83db02de)))))) (q (q (q (q (q (w 0x1a1458e8a8316a6 0x1e3433588ad166f 0xd6437e88511026 0x2c1430c84770d0a) (w 0x13cc68f4359938e 0x149c38585d88f1b 0x25344888b818ae2 0x18a4346822d06fe)) (q (w 0x1dc43d5878d1392 0x13540a5872f00ae 0x2914532825b038e 0x16d44398a89107e) (w 0x28046c04bc78c8e 0xf2c78889f50256 0x321461149f58cd6 0x20d4439857f0c7e))) (q (q (w 0x307637f868d13f6 0x4e439b8a011909 0x18042238b090012 0x27ec41a8873106e) (w 0xcec0418c1d14ce 0x312260ec6ff0d1a 0x382c3608c858016 0x239c6fc8c1c99bb)) (q (w 0x19ac48889f51266 0x1c147044c1d960a 0x257c66e8c1c9a2f 0x2f1e582857f178e) (w 0x10b45bf83dd0731 0x293437e87010d16 0x13540a5871d0f0a 0x20fc5228a65039a)))) (q (q (q (w 0x20d443982df1512 0x257c4fa87008f0b 0xd6445a8bc70f0a 0x3aaa1acc9c70c32) (w 0x1e1641c88770df6 0x7b418c816d1845 0x113c32c85fe938f 0x79c234860e978f)) (q (w 0x271c4744c1d800e 0x21dc2bf878513f6 0x23a23c2cb7d1072 0x15a23c2c785065e) (w 0x35a62318cdd81c2 0x36a60f6860f0632 0x22da524c5771491 0xcec4e347858f0a))) (q (q (w 0x382e6ba880c9c13 0xd644ac8b050f09 0x1aae5dd86aa8f0b 0x2f1c3558f5f1225) (w 0x1c0437e8691182e 0x253c43b8839142a 0x3622727c93512ce 0x19ac14b4d8984c6)) (q (w 0x22dc4ac8b051c9e 0x10fc557800a852f 0x393e2bb854e955f 0x1e1414b8aaf129e) (w 0xa5e30c8b0506b2 0x2bd21acc39715b1 0x12dc2734785854e 0x2bd62be8dc295b3))))) (q (q (q (q (w 0x2f22381c7050e05 0x308a5e4c855066e 0x182c0168eab89ee 0x3d9e37d816f163a) (w 0x23027b5c5e516fa 0x3dc67af88dd1592 0x30745d380210011 0x293439584470f36)) (q (w 0x73c1ac86031352 0x862f28bc7182e 0x3d7c5b489c71ee1 0x15fc7b589fb16fa) (w 0xbc016860e9ee3 0x3dc62f28f711ee7 0x24ec4ee8f5f1231 0x1a8c5e48f7111ae))) (q (q (w 0x3dc62f28f730c36 0x156632c855914b5 0x3d9a755ceab0c15 0x23827b3c8690bca) (w 0x3dd62da85711b52 0x2561c980950dd1 0x242c44a8c011b85 0x3d9c7ba833b067e)) (q (w 0x149c2f285b50afe 0x198456c4c0196fa 0x180437185449b87 0x14234860f0406) (w 0x2e9c36f8731013a 0x29341bf879b183a 0x2eec20083ff1352 0x305c2f28f7308ee)))) (q (q (q (w 0x30767af88dc8e63 0x3c6a7afc23b00bd 0x321a7b3c05f0336 0x149c3858f670cc6) (w 0x271c3988c1c9ecf 0x1cc62f28f730afe 0x1cc419d832f11b9 0x19d461181f51ece)) (q (w 0x15fc7b586ff13f6 0x2df42f28f730b6a 0x7b442c47318ab2 0x30760458087041a) (w 0xcfc4308af51099 0x2bd62938c1d0676 0x149c6e187311801 0x300626c85fe8e63))) (q (q (w 0x16d42b88da911dd 0x1a741834da98bca 0x2b8c1b7823b03ba 0xf2c76f83a906da) (w 0x7ac3488b1c9eeb 0x19d455388ee9eef 0xcec6d44f799ece 0x1cc47bc89191eea)) (q (w 0x3dc416f8dc315ea 0x17942da8297155e 0x1ba2398c6190a4e 0x271c4724af58726) (w 0x3dcc2bf8f6b13f6 0x271e4378f770bca 0x271c6d4c32f11c9 0x58c20047318e62)))))))) (q (q (q (q (q (q (q (w 0x27ec3bc89850562 0x1fec7b5872f1352 0x271e5be85591776 0x19d47b8cf6b0dfd) (w 0x271c7bcc8ad1ece 0x1a8c2bf8aaf1b86 0x214440985e50b6a 0xcac4544f7b8a4e)) (q (w 0x15fc5578dc31ef2 0x149c42885e50b6a 0x22f445988af1ef6 0x1cc614b86190e62) (w 0x1b6c7bccbc71351 0x308c3498d0f0fa2 0x1b6c7bc87bc8fa3 0x1f4403587290b76))) (q (q (w 0x239c2b286ff13f6 0x15fc1fd8bbb0ff6 0x20d4439861b0d46 0x2c6e147bd9266) (w 0x6542ef47d18cc2 0x1a5c34c8d971ef3 0x149c3e8870b1ece 0x244419d87bc9ef7)) (q (w 0x8223dec5b51ef6 0x2f8437f827b050a 0x257c3de894c84f7 0xa5c30c8731116a) (w 0x15fc70488e48e63 0x1ef67bb85e51ee6 0x38261e98d8111f5 0x233470489fb0f79)))) (q (q (q (w 0x3dcc370861b13ba 0x19ac48747bd8bca 0x197c35187bd1c13 0x332443047bd8e06) (w 0x1ef4044808b0cd6 0x326c37b47bd8cbe 0x3df6335890a9993 0x1ef638187bd1261)) (q (w 0xcec197866b11b9 0x1ef638188b30f7a 0x25327bfc66b1221 0xa5c39887030f7a) (w 0x1ef62ac86aa8e63 0x3dd67ba89dd11ad 0x186c50a87010f7a 0xfec7bb85e51ee6))) (q (q (w 0x149c3e886a31f03 0x305c7ba8e0a9f07 0x1f4430d86a31f06 0xfec2f28f730a4e) (w 0x4cc4d0880a9c17 0x17c5ea8cbf0476 0x26144d48139092a 0x1c0433a83cb07ba)) (q (w 0x156460b86fd142a 0x1f44705893b11ee 0x3ddc2f28f730a4e 0x4ac7af4e0b973a) (w 0x3e0e1b78f5f86da 0x20ec4628f858752 0x149c3e884770042 0xf2c50a85e51ee6))))) (q (q (q (q (w 0x19d47b389190e02 0x3e1e29387d10dfa 0x3e1c4858a2d1ecd 0x1f443988c1d1c16) (w 0x382e14b86190a4e 0x1c047c08c171ee9 0xfec2f28f730c36 0xfbc6da84209eeb)) (q (w 0x264a7c0c699057a 0x382a7afce151ebe 0x3d9c46e4e0b8b7e 0x149c3e886fd0cea) (w 0x382c19d832f0b7e 0x382e39882970c32 0xb1c369828b0c71 0x198425b8523058f))) (q (q (w 0x1bf47ba867500ba 0x24c41fd87110d46 0x1cc414b861910de 0x16b46324f759c16) (w 0x23ec7c4cb7f1f0f 0x844668f5f1f17 0x17947b98559182e 0x2faa010c7010796)) (q (w 0x384a7c6c3cb1ebe 0x3a0c559863f03be 0xa5c0108f8d11ae 0x1bf434787010796) (w 0x1cc47058f75121e 0x39220efc61908ee 0xa5c0ef8e4980b6 0x77e39886fd0cea)))) (q (q (q (w 0x3a0c59dce011675 0x17242e58d9d1f1a 0x1c041e584770042 0x1a3c48781df1c92) (w 0xa5c30c86fd0cea 0x867ba8e0b0e62 0x77e50a8b7f0e01 0x21bc70580211261)) (q (w 0x1ef438040219c16 0x1bf434786910ff6 0x204e45788511026 0x1bf433a85bf1ecd) (w 0x204c45685270fa2 0x186401088bd1166 0xeba010c731052e 0x230c1d7cf831672))) (q (q (w 0x148c27348139992 0x27744098e0b896e 0x1b8430d86a3173a 0x1c041e585e50cbe) (w 0x27763838e2a9027 0x204a715c65f1c15 0x38242f28f7310de 0x1c041e583ae9027)) (q (w 0x204c7be8b9d11ee 0x13ac30548139c56 0x197c00588129c13 0x445f348138e06) (w 0x1c0c40988b297cf 0x1cc414b86190042 0x204e7b086028043 0x1ba44678d3b039e)))))) (q (q (q (q (q (w 0x3e0c1bb83a90dce 0x2e7447e87010796 0x19d476b4e838676 0x170c2e086fd1b2e) (w 0x3d8638585271ef6 0x1c043738db5148d 0x3d8431f86c50d6a 0x24444a6870b1ef6)) (q (w 0x1b164af89331d06 0x12dc291800b09cd 0x23f2362c6c50cc2 0xf2c4fa8c51075e) (w 0x2c71587030e02 0x8445a86c50cbe 0x8614b86190e62 0x3bec2a880cd006d))) (q (q (w 0x5c40058f63033e 0x1b0435d870b029a 0x351c4eb8eb51b06 0x82362c5770b32) (w 0x1cc600586191892 0x3a124fac3cb1f05 0x360c7ad85571dea 0x22c2004a478b32)) (q (w 0xc3436f4e838112 0x148c22c84e6861b 0x154a7b0c661096e 0x1cc433185990d3a) (w 0x847b085b50ada 0x1862398c619052e 0x23ea7b1c00b1c9e 0xf2c7c2890f173a)))) (q (q (q (w 0x52417d4f758e02 0xe4c46686e9039e 0x25542ac8c171352 0x243c38083dd130a) (w 0x1a3c3488bc91ee6 0x17947ba8b690dfa 0x309447d4bc99166 0x1c041e58f5f184b)) (q (w 0x38047c14f5f9792 0x3dd27bdc8fb1eeb 0xf2c7bd4f7d9ec2 0x31447b08bc90e02) (w 0x3d843988f631ebe 0x3d7e30c82970042 0x3df27bdcf4f00bd 0x211a7bec7010796))) (q (q (w 0x3e3638083cb1f0a 0x24441c78c4b05f5 0x23f40e783371efa 0x257c7c68c51119e) (w 0x2c7b18f5f116a 0x186414b80211ec2 0x54c2a94f5f8e62 0x39f20a9c5770bc6)) (q (w 0x3d1a73ecf4f01b6 0x339c4554f478256 0x3d1c5e44f4f9186 0x314431f85e51e9e) (w 0x24425e4c6191cfa 0x233c47e898d1e8e 0x39f46288bc912be 0x1b04361849502a6))))) (q (q (q (q (w 0x3d843988f5f0c7e 0x54e30c82970042 0x840a9865f1909 0x3c72010c619052e) (w 0x4c46024153897e 0x12f41218cf906e6 0x26e46c185970fc2 0x27cc48142978752)) (q (w 0xd846d6835e8e63 0x26a43b8898502d2 0x1bfc3488c170e5e 0x186c43f884113f6) (w 0x16b42d5837f07a6 0x16d414b89030e62 0x2c70589711272 0xa5c2e08e808e63))) (q (q (w 0xa5e29387d11f0a 0x148c5168711058d 0x2a3c7c2805d096e 0x2e744814297852e) (w 0x22ec48b8731052e 0x19d455388ec852f 0xb1e29387d11ece 0x170477c86991dad)) (q (w 0x149c38582c70b86 0x14742388ab8858f 0xfc477c47118d2e 0xb1c4a9473187de) (w 0x22ec30c85e5052e 0x1864624802112ba 0x2aec47642978016 0xf6c35542c7922e)))) (q (q (q (w 0xb1a5e4cac91573 0x73c4b882c79c4e 0x65478d4c0591aa 0x3d9c34b86991df2) (w 0x149c3e88c050e16 0x32164a985b51176 0x21045e38a151791 0x24e44b885e510fe)) (q (w 0x313648b8c4d182e 0x22ec46a897112ba 0x27d43804dad8042 0x27d629387d11c02) (w 0x1c044fa8bc11205 0x36b446a88bb13eb 0xa5c30c8021190a 0x172c1208010990b))) (q (q (w 0x4cc4dc89f106ea 0x382e0a987e11b5b 0x32160108c8512a5 0x382a163c2c711a9) (w 0xb1c700873115c6 0x1b1462889030e22 0x3d844b8800b0b6a 0x2d7c71687e0858f)) (q (w 0xa5c60288ba8d8b 0xb1c7be47118042 0x22ec46a81cf190a 0x1c4430c8021052e) (w 0x240c4fa8c50980b 0x32141638711180a 0x186414b88d5039e 0x23b214bc0211176))))))) (q (q (q (q (q (q (w 0x259434282c79552 0x23524fac95d0e23 0x27d445d4c059566 0xa5e010829713eb) (w 0x23b420281ed1a6d 0x235445d891712ba 0x18640058e2b1992 0xa5c3358021052e)) (q (w 0x1a1416388ba852f 0x844ae829712ca 0x257476e8964852f 0x32164818c91058f) (w 0x3d12648c5b51c25 0x31344b84e0b8752 0x4ac7058f4711aa 0x31364ae88bb1922))) (q (q (w 0x19846268e7d1809 0x257430c8663092a 0x8414b863f1176 0x245a602c02113ea) (w 0x16d44818f671b0e 0x240a626c97112a6 0x18643308c4d1dce 0x301414b86b50c7e)) (q (w 0x1ad601089f50042 0x1b040108d4b1909 0x8635a82970cbe 0xa5e11d81db04e9) (w 0x200c4058335138d 0x1f4c01380490fee 0xe9c16082968d6b 0x27d62928dc2852f)))) (q (q (q (w 0x1f62602c2971c25 0x35cc0e081d513b6 0x134c2424c4d84ea 0x31340b94c85807a) (w 0x33e40094c919c02 0x6fc33a8dbe9b87 0x1ad4705c1d517aa 0xb044d08c911372)) (q (w 0x804351857f0476 0x384c2f289f50b6a 0x16d40108613180a 0x159437f4c058016) (w 0x2f546bb86751923 0x26844dc87c103aa 0x301470989f50476 0x268600585b50042))) (q (q (w 0x253411d8e0b0fc9 0x17a602cd831372 0x16c7254dcf9b9e 0x14fc67c8e729c4f) (w 0x30147094e2b897e 0x268601085b51342 0x3aaa1bac3cb06e9 0x25437d816f07b6)) (q (w 0xcd452186591812 0x3782602c5e5131a 0x864212819d01ba 0x27d438583a11aee) (w 0xa5c160823b0016 0x374602880281bb 0x9c3e980490fee 0x92c14b8dc30f82))))) (q (q (q (q (w 0x26e4709812b0262 0x38ac2bf85991d6a 0x1f9206ec5390b6a 0x382c2da8e2b1372) (w 0x8662da8e130476 0x1f0409884bd1b85 0x8644dc85990b2e 0x38ac01089a101ba)) (q (w 0x12dc4d640dd8b6a 0x24ac586893a8433 0x198c70949a192be 0x27aa06ec5b501ba) (w 0x2442602c70b032a 0x308a6bbc8fd13e6 0x13ec348836502d2 0x69c0d48b1d0df6))) (q (q (w 0x276c2a186dd19c6 0x24ec48285e5089a 0x2114441895f1256 0xd240ce84249b87) (w 0x38b601e84849c17 0x152c32e80c11909 0x2e9c3ca87c90e42 0x72429985310012)) (q (w 0x179422689db0a86 0x257c495893b11ae 0x344c4e34795908a 0x202c0138049006a) (w 0x80401888030f82 0x1f266b08e56806b 0x166475a812f0022 0x1bfc58e8f10990b)))) (q (q (q (w 0x3c0c33a8d1383c6 0x321401a823917aa 0x360c16086a30afe 0x37a01ac1db0b6a) (w 0x382c77e8309169a 0xd0c3858e15180a 0x76c160805900ba 0xd62da80351c97)) (q (w 0x39ce0ea823904e9 0xf0473986b50f81 0x1dc3f64e7d8402 0x177c0ca80129d03) (w 0x2f5429f86bd0d32 0x15fc73e870b1d02 0x360c16080590d46 0x1f2476a4e7d8b6a))) (q (q (w 0x39f42cc8eb5025e 0x8401a80590b6a 0x3b3c3fb403581ba 0x392c48c8c8515aa) (w 0x1f123e4c9051b06 0x72432e86df174e 0x1e5446b84d9059a 0x17944ed89a10f92)) (q (w 0x257c495893b120a 0x184c10086a3108a 0x8401a824b0c36 0x239201ac0dd0b6a) (w 0x2f5433a88fb1322 0x358472b8b4c8f93 0x1f247408599025e 0x16d401a8d8300b2)))))) (q (q (q (q (q (w 0x3a6c6f0403581ba 0x1742cc8d831e1a 0x3a24689821c825f 0x3b5413a82fd0082) (w 0x1a6431985570aaa 0x17452381db0cea 0x16646c182c100b2 0x6fa13ac597097a)) (q (w 0x1aec1e08423042a 0x5c40ea82391ce6 0x4d47408ef502f6 0x360c160805900ba) (w 0x2bc2ab41358b32 0x184c2cc8275026a 0x37401a800b0042 0x2a4459440358b6a))) (q (q (w 0x1ea209ac4bf087a 0x1d840e981a51e9a 0x180c52d825d0e5e 0x23f422685e50ab2) (w 0x16d447a88f710ba 0x1c2c4f541d58272 0x9d634c8efa842b 0x1cba17ec8031b2a)) (q (w 0x8bc77d87710092 0xd7c33a82830366 0x1fec56a865906c2 0xbf41e98d8706fe) (w 0x4540a8814d042a 0x3ca475a85991bb6 0x17c09c8d830c36 0x3d342da800b13ea)))) (q (q (q (w 0x27d402f8d8303aa 0x2c2da86130402 0x6c71241b385be 0xbf62e7872e83ab) (w 0x196c0e98ce30ec2 0x11340d28a3f13b6 0x20c43f285e50ab2 0x2534490893110de)) (q (w 0x14fc13a80128aab 0x155229fcdd904eb 0x184c16f81d50402 0x165c0948c208f93) (w 0x6cc3e488038b32 0xd406e85b50042 0x56c4fd8b008367 0x2df413a8a4d1ed6))) (q (q (w 0x23f43d48c130ab2 0x15fc461881f10ba 0x3a9450e87c68f93 0x1f6435a844d070a) (w 0x1a8c40587d30f82 0x15fc3e4853f0b6a 0x17c7a681390b6a 0x75400585b513ea)) (q (w 0xb347b58f548d6b 0x15fc4a6886f0aaa 0x1f1e6098a4c8aab 0x1ad447d88030aa9) (w 0x8430982010366 0x37401a81d50b6a 0x12dc34e85568367 0x2e7a2aac5990b2e))))) (q (q (q (q (w 0x370c02f84d90272 0x186c351857f13ea 0x17944ed825d1106 0x255449d892b12be) (w 0x1f1432e46b59342 0x1e5436f8ba709b2 0xb7c3e4c2cd0392 0x276c4d0825d0d6a)) (q (w 0x24ac49d89050bca 0x15540d9884512be 0x8430982010d46 0x2c06e861b0b6a) (w 0x5342cc4035806a 0x2c3449840dd8bbe 0x16d406e8921129a 0x1ad662c85568367))) (q (q (w 0x6cc2cc8597029e 0x18fc2da80210c26 0xd424a86c30d82 0x37dc18e89c6806b) (w 0x152c05a81470612 0x249449a8659089a 0x1ba443b883912b2 0x6ce16f8a450dca)) (q (w 0xe9c0ed89b91cc1 0x152a401c0590b6a 0x23444ed844d05e2 0x29143748925126a) (w 0x21547b58b52969b 0x3ca610c8cf11a2 0x26a439187af007a 0x24d422685ad143a)))) (q (q (q (w 0x19643718877124a 0x21a46044d138c8e 0xb9426a86df0a76 0x1b9c30085ff0296) (w 0x200c5a68c211a26 0x92c58282010afe 0x2d4c1428e8a9007 0x257c4b38a7f1506)) (q (w 0x15fc40188451106 0x35860ed8e609007 0x94c6e1cbed0b9d 0x376614281a7195a) (w 0x24d41a1844d1af1 0x291454f8b0f124a 0x74c16c835c953f 0x276c39d875f1902))) (q (q (w 0x29343958f6b16fa 0x21dc4ac892511fe 0x16b45e386470dc6 0x248c1f68924961f) (w 0x2c3e5878a3f10ca 0x24cc49a886907d9 0x80454f8b0f1af3 0x76c54fc2df160a)) (q (w 0x23f26edc24b0afe 0x23dc40f885d1eca 0x340c37382eb11fe 0x2d34689898d0c02) (w 0x1a8c2bf8ddb1842 0x30861258b050402 0x13dc6568dc31831 0x2d4c6e1c285034e))))))))) (q (q (q (q (q (q (q (q (w 0x11345338a7f1506 0x24ac49d890513b6 0x2114441895f12ce 0x1a8c12588031842) (w 0x7040d94803960a 0x1ba4492837713b6 0x12cc3ed41b3948a 0x1cac3af81d3034a)) (q (w 0x24944ed8a3f04ba 0x2f1c2da89b910ee 0x21941f689229843 0x30846edc647147e) (w 0xd4c2bf81b30b5a 0x21bc1f641b385be 0x35e2610c94d129e 0x304c68941b38366))) (q (q (w 0x376c49288d1147e 0x35e40d98b4d969a 0x299c3258dd88367 0x2a0c5a989db089a) (w 0x24ac49d89a114fe 0x2114441895f12ce 0x184c10086a30366 0x6ce01a8b050042)) (q (w 0x28fc0e0825d153d 0x35e4582892513b6 0x291412d8b0e953f 0x80454f8a8914ca) (w 0x2d3416f8d79160a 0x2c1410086a31af2 0x299c3258dc2953f 0x2a0c5a989db089a)))) (q (q (q (w 0x24ec48289a114fe 0x220c4af89671256 0x200c0d98a9f108a 0x2c1401086130afe) (w 0x374c49141b3806a 0x1a143458873106a 0x1a2e29c85b51b62 0x200e5578caf1841)) (q (w 0x2a7e468838511fd 0x3c02401cb051005 0xd44014b0f874e 0x93c30041b38366) (w 0x7cc1f1827f0c96 0x1dac3b18a57035a 0x11940b787370ed2 0x2d4c14284f704a6))) (q (q (w 0x3ab4401ca7f1506 0x220c4af89671256 0x8042bf81b3108a 0xd458280210c26) (w 0x10d427984ac806b 0x1b7c168871508ca 0x7245268ba70f46 0x6ce22685e506b2)) (q (w 0x17c29f8f4d0fc1 0x39cc3f0453f93ea 0xa5a4fac23b1ae6 0x5d465f42978cc6) (w 0x1aec35e81310bbe 0x254c3f08bd504ea 0x29a25a6ce2b1372 0x29a62a585430186))))) (q (q (q (q (w 0x12525a6cb4d1c25 0x37636086c301ba 0xd42da8953169a 0x2d3633a8ad48d87) (w 0x245c64287e117aa 0x16d44818d831c96 0xd436189530042 0x754005853e9843)) (q (w 0x1b0c4a985b51842 0x16d44a980dd006a 0x15fc0d940dd806a 0x180c43f861b1082) (w 0x11342f286e90b56 0x23546098903070a 0x24a449c86c301ba 0x25c44ae80210c26))) (q (q (w 0xa5c70940dd806a 0x198c09789528367 0x16d406e81b303ab 0x3dea0d9c0350042) (w 0x6cc2cb8ee1096e 0x3742da80210c26 0x10144bb8ac88367 0x38ac4fa83a1122e)) (q (w 0x16d470986630582 0x23544b8887f1082 0x7562da81d48743 0x1f8413a863f1a05) (w 0x12dc02f81250252 0x7542cc8d830b2e 0x6cc46a83a11206 0x25c42da802101ba)))) (q (q (q (w 0x113441f40dd806a 0x25920d9c96512e2 0x3740d989390d16 0x184c01a892912e2) (w 0x389c7c240358042 0x1bf438086750796 0x37601a8021052e 0xd0c1d8870b0839)) (q (w 0x75629287d08367 0xd0c3858e150839 0x24241e583a1858a 0x24840ea8b9d0e02) (w 0xd4010861311ea 0xb040d9453f81ba 0x21743de88f28367 0x3e22345c8f7103e))) (q (q (w 0x242c41188610ab2 0xf2c0d9868b173a 0x285437e87010d22 0x2dfc34541b38496) (w 0x28fc6478f730cb6 0x1a2e2f2844d0ab2 0x1a2c47b8b9d1215 0x1c0434883cb0742)) (q (w 0x17c09c8a150dfa 0x8430981d50366 0x6ce29f80dd006a 0x179451f865b1f15) (w 0x21bc49887010ab2 0x14fc50a81b31ee6 0x6ce06e80350bca 0x253429fc1d50741)))))) (q (q (q (q (q (w 0x6cc38083cb1e22 0x6ce06e80350042 0xf2c76f853f12a9 0x8406e81b30e02) (w 0x3dd448441b3806a 0x21944138c130f7a 0x1a2e48e88c70796 0x1b7c361c2e90a8d)) (q (w 0xd640e48a4d174e 0x147c1208dba8fa3 0x1c2c73b836d0842 0x1f4446282c51c02) (w 0x323c12e863f0f7a 0x179422689db147e 0x38c23f0c3cb0ab2 0xf74604806f028a))) (q (q (w 0xe3c19a881f9486 0x5cc464890b1826 0x3dcc33a87e110d2 0x285437e87010d16) (w 0x15fc0ea855916fa 0x179430982010d46 0x9743e888cc8d17 0x179422689db147e)) (q (w 0x21bc49089310ab2 0x1794309868b1ee6 0x1f2c5d382fc8d17 0x1e5426c865d0f8a) (w 0x11344ed81d10392 0x24ac49d89a111ae 0x179434588451106 0x186c30982010d46)))) (q (q (q (w 0x29f436c844885fb 0x13e42778ae68d17 0x29343e786930f2b 0x1bf438082890d16) (w 0x257c4678c1306b2 0x1f8643989231266 0x156460a835903bd 0x219447a891d118e)) (q (w 0x3e2446141df904e 0x3dcc380865b0fa2 0x276c2ac8a3f191e 0x209e2f28a15089a) (w 0x4fc17c81c91bbd 0x30645bf87690292 0x156455f8c150e02 0x23244fac2cd070a))) (q (q (w 0x209c415886911ee 0x77e30d81df142a 0x235c4ed825d0f91 0x24ac49d89a1120a) (w 0x1f842f281df108a 0x6cc3f082fd0c36 0x8430982010d46 0x245a0d9c61b006a)) (q (w 0xf2c35586c51cf6 0x1bf438086750d22 0x97431f887f1082 0x11344ed8bc70bfe) (w 0x184c49485e5142a 0x14fc4a941df92e2 0x1c045ce83cb122e 0x77e49c81df1206))))) (q (q (q (q (w 0xb4400484650869 0x1e8c5d384ad0dbe 0xd640e48a4d0e56 0x17944ed8bc71826) (w 0x77c46a82fd889a 0x24a44b88939142a 0x6cc420887f12ba 0xd401086130afe)) (q (w 0xe3c40f41b38c36 0x3164662849483bf 0x184c65784ad8016 0x4d229fc1b30042) (w 0x1f4c09ac4bf198a 0x243c19c81de8d57 0x8042bf856f1132 0x1b2439346c58a72))) (q (q (w 0x1674273863906d2 0xb147ba8661096e 0x1aac609854f0d8a 0x17947b98a150ab2) (w 0x21bc5af82890d46 0xf2c6d686fd0cea 0x342c6b346ab8e02 0x1aac3e084bf1b06)) (q (w 0x1c041e58b5f1b5a 0x184c25686fd0cea 0x3740d980350042 0x36b43fb40dd8a7e) (w 0x1c0433a83cb16be 0x179455781350dfa 0x37601a80dd12be 0x4d67948c59195d)))) (q (q (q (w 0x12b60d980210c26 0x291c70a81a10e79 0x36c7778495096e 0x23320d0ce370aae) (w 0x3dcc43788fb13ea 0x6845f58a150bca 0x19d430d85e5155e 0x20ec38083cb0dfa)) (q (w 0xd40d98021108e 0x254a06ec4ad01ba 0x1bf206ec0dd095a 0x136c73b41a19d5a) (w 0x1ef448982c50742 0x2344794863f0cb6 0x24d417e894f147e 0xf2c43b8839124a))) (q (q (w 0x285433a86850d22 0x2c142bf86fd0e02 0x256452589328367 0x68458281b31246) (w 0x180412d86e68343 0x2fc437e41b38cb6 0x68409a894d026a 0x37401a80210c26)) (q (w 0x3765688924806b 0xfd209ac1451a9d 0x35cc40541a18e0a 0xb0411d8e73189a) (w 0x197c7158e13075a 0x12b64378c2285fb 0x2a8c15d8ea1121d 0x3bd447d88cd196a))))))) (q (q (q (q (q (q (w 0x179417e86750df6 0x33242cc81151b06 0x12dc25e85290cbe 0x12b217ec5b50b2e) (w 0x2c740b7828509ee 0x68417e86ff0c16 0x16d42f28f730afe 0xbf40d0894c85fb)) (q (w 0x332461941a18b6a 0x153c2ab84b70ade 0x197c0d085990b2e 0xb3446641a18b6a) (w 0x2c0d042fd91f6 0xff20d0c6130cbe 0x82256c379066a 0x180a0d0c0350342))) (q (q (w 0xbf422686df17fa 0x23ec60c8921119a 0x285443785e51ee6 0x2e747bf45298e02) (w 0x2ce4713453f91fa 0x1c0433a83cb075e 0x332429443af8dfa 0x277448545298cbe)) (q (w 0x197c29488f7173a 0x1c0c37e86751c92 0x17a294c613075e 0x1aec0ab8ad91876) (w 0x1bdc37785570d92 0x14a632f800b0a52 0x8429483af0a7d 0x38b20d0c1a1006a)))) (q (q (q (w 0x37ec49043af8e46 0x21a42268c8e8a53 0x3dcc4a786851006 0x8042bf85291bf6) (w 0x36046c645298c26 0x3164360854f0aae 0x16642cb83f50256 0x6844dc8b050a52)) (q (w 0x14a601a80210c26 0x2b443ed8ed90025 0xda41b384b3095e 0x1b2c37b83ad1bfe) (w 0xfd409886c10d76 0x26e429485990b2e 0xd9e01a80210342 0xd41b38dfb1299))) (q (q (w 0xddc58c88e886cf 0xfd408a86c10dee 0xd9c01a88ff0b32 0x19ac70243698342) (w 0xd9c01a83690d0a 0x2c6447343698342 0x45436086f706ee 0xda447e859907ea)) (q (w 0x248a1b3c03506ce 0x16fc4a740dd81ba 0x1b4a1b4c5b515a2 0x365c6ff82bb0a4a) (w 0x1c142e085c30dea 0x1bf431f8675129a 0x3741b48933147e 0x296a15dcb050b6a))))) (q (q (q (q (w 0xf6c3be898518c2 0x1c0437e8a1507ba 0x24c41687f905a2 0x3dcc48988d1066a) (w 0x3744a6886f15a2 0xddc6ff80b5098e 0x2c6c086f70aae 0x19ac6a58dfb0d82)) (q (w 0x1b8430986a30576 0xf2206ec5b5160a 0xd9c2da80dd0cd6 0x860d080350042) (w 0x25745a9866b0809 0xd40d0802112ca 0xd0c0ed821c8043 0x37600b80de806b))) (q (q (w 0x10820d0cbad0dbd 0x32d215dce0107de 0x15e474a4367802a 0xaf434c8db486d3) (w 0x14a613289ae895f 0xdca14ac29506dd 0x277c372453f8476 0x125413a46ab92ea)) (q (w 0x2b8c1b9817b0256 0x26e46c187dd0486 0x18a434384a88d8b 0x18040d5822d0c4e) (w 0x39bc223853b13c2 0x16ac4b489df0bca 0x28fc496462992ea 0x25d44ef86878c26)))) (q (q (q (w 0x1a2431446c9927a 0x1b244b485e5117e 0x16ac526873b0f46 0x1794443857f127a) (w 0x18a6355897506a6 0x29246048a7d1259 0x25842f288870afe 0x18a44ab85390042)) (q (w 0xe444c688d912c2 0x277c373814b1236 0x1b1401086ab12ea 0x204445f46298042) (w 0x47a355c91b0c26 0x6a41ae836307a2 0x74a364c00305b2 0x11344ed86c90fa2))) (q (q (w 0x1aac30c892d0402 0x2934395874f0ebe 0x221c2bf893d1776 0xdfc4b085e51092) (w 0x241c6c3865b0cb2 0x1aae01089751236 0x255c005812f0aa9 0x361c31f89df0d56)) (q (w 0x25d448d8629120e 0x346c13a412f8042 0x25a46c189b90fba 0x15564ba837714ca) (w 0x25a42aa82731c25 0x15564ba837714ca 0xbfc3ee8dbf037d 0x155c7ad86750c66)))))) (q (q (q (q (q (w 0x360c2cb800b148e 0x1aac1e086e70c7e 0x29944b485551d26 0x25844ba812f06ee) (w 0x76470b412f8042 0x1b0437b43c1846e 0x255a2aac12f0de6 0x18a609780211bf6)) (q (w 0x1b7c16d82d90e29 0x255a16cc4470a76 0x18ce010812f1a2e 0x25a436f853d133d) (w 0x241c1668849110e 0x1aac38189568d57 0x2364309892d127a 0x2d45578df30aae))) (q (q (w 0xb345ff82f5117e 0x25cc31988d917ae 0x1554314890706ee 0x844b085e5025e) (w 0x96c2d68d1c825f 0x2f1c3008a4514ca 0x24f436289df12d2 0xfec4b085e5110e)) (q (w 0xb7c1a9802112ea 0xc022aac12f073e 0x18641a186299332 0x255a319c9610bca) (w 0x1b144ef86331492 0x25d4097839f0aaa 0x1a1c6f145558042 0x862319c97513be)))) (q (q (q (w 0x360c70087dd0cc2 0x291210cc9b90d8a 0x1b9c1cb8a7d1812 0x25842f288870afe) (w 0x18cc309892d19a2 0x8644ef89691bc6 0x25842f2855511b2 0x8660108975025e)) (q (w 0x15565d38a730e29 0x317450684f908d1 0x3da430c463383ce 0x66c10a46878e16) (w 0x7547258e1500be 0x113451f8e6f0c7e 0x179449e8613125a 0x84097868712c2))) (q (q (w 0x24f468888a483ab 0x241c46c82cd070a 0x4bc4b981d51d4a 0x255c010821912ea) (w 0x3d6c3f641d58042 0x66c4b085e5155e 0x3d6a343cc05042a 0x177c0ca87ed1dc2)) (q (w 0x1a1c70a83b30a4a 0x2bf2343c70b1a8e 0xce455782f5016a 0xb341c289610bca) (w 0x1aac1b488a48d57 0x351c30c868711b2 0x25d409789730e16 0x7540108219120e))))) (q (q (q (q (w 0x8662bd8d6483ab 0x75601081d512ad 0x7521b4c3b11e01 0x255a097c12f0cd6) (w 0x86010812f0b7e 0x31a097caaf1c9d 0x2bfc37741d5813e 0x24dc23c893a8763)) (q (w 0x1aae29085d88d0f 0x75c25989b91e65 0x271c48a44b383b6 0x17947b9847910f6) (w 0x3d5c6a885988d8b 0x15c478d85d90912 0x4ac1d48e608d93 0x15c425985990d56))) (q (q (w 0x185c36487279372 0x1b26010870f0c2a 0x246446b8adb11dd 0x25e40708f430d8a) (w 0x15c42ec84891eae 0x3a5c30b82010afe 0x1a1c01086150e1e 0x2442362c6c90042)) (q (w 0x256c4af88cf131e 0x8436486c50ebf 0x3b9472746c58b7e 0x36c24681768d93) (w 0x15dc79085530a9e 0x2b243fd81de891b 0x1bf434786910ab2 0x20f448a88d3066a)))) (q (q (q (w 0x25b20efc47910f6 0x15fc0ef877d955a 0x12343af85390402 0x185c36286c90b6a) (w 0x843878e970c2a 0x1b1623c895083bf 0x77c364c94d12aa 0xf6447741df8042)) (q (w 0x1ef612181be8ebf 0xc640eb890103c6 0x44c4758eeb170a 0xd0c0ce80431472) (w 0x2fc62947c18ae2 0x3d2407b81b3007e 0x11dc10087c1113e 0xa423e0c16d10f6))) (q (q (w 0x3b8a148c9cf097a 0x3a146de89f103c6 0x3bac0eb82911202 0x28e408988eb01d2) (w 0x15c41a1819d0086 0x227c19888ea8523 0x7d43e082910f93 0x54c611815b02da)) (q (w 0x1bec41e887b0afe 0x11e42f286750d1e 0x5b457988ea8523 0x1bec14888d31846) (w 0x2abc5be8f710d1e 0x15fc1f6855912c6 0x77c74b86150c2e 0x11e441e887b0bca)))))))) (q (q (q (q (q (q (w 0x3cca148c0210d0e 0x36e41f6cb5f1b5a 0xf2c3e0c67502a6 0x2abc37e8ed10e02) (w 0x8430a82910bca 0x4be2f2812e8523 0x3c6472784b31e29 0x1f4e22c8e4e8fa3)) (q (w 0x8430a812f0521 0x24142598a20825f 0x19ec1a188ef1322 0x39c2148c5b512da) (w 0x3844778af303e2 0x220c422857f1eae 0x16c63dc85b08967 0x12cc46b47dd80ae))) (q (q (w 0x282c23184f70522 0x3a5c30a86171422 0x84097896d03be 0x12ce0fc8e2e8523) (w 0x8409782910ef9 0x106c1f78e9a825f 0xae40ce80430226 0x3dc36d8d088523)) (q (w 0x226c47383311a1e 0x365c3e889330522 0x56c0b68163096e 0x3ad46118f290b32) (w 0x21cc2bf8ecb0d06 0x217c2b885b5106a 0x193c37383770dca 0xa461a1895f12b6)))) (q (q (q (w 0x95c63384d11b1d 0x52c35786ad0dfe 0x5b457988e68efb 0x1bec1488c23119e) (w 0x1b9c42f877d0d06 0x20d4439857f0dca 0xa464af895b0c9e 0x1f023bec7d30fa1)) (q (w 0x1c041e58f290786 0x256c3be86fd10a6 0xf2c1f647c18b7e 0x1c0447e86751b06) (w 0x256c68186fd10a6 0x16fc3e088cf12be 0x257c4ad864f0522 0x77c09786151d2e))) (q (q (w 0x17a097c0210c2e 0x2ab44af41df9e02 0x8409786c88523 0xfb61748602825f) (w 0x361c2468727120d 0x193c30b891b0e1e 0x16fc097897512de 0x2932246c0210c2a)) (q (w 0x96c2d68d1d05b2 0x24f45e386e70dca 0xb7c24683fb0efa 0x193c42488870c2e) (w 0x25bc4fc85e50fde 0x16fc097897512c2 0x302216cc0210c2a 0xe5c17284d519ea))))) (q (q (q (q (w 0x23640e886e70dca 0x193c443857f05b2 0x844b789f90fde 0x4bc4b085e512ea) (w 0x3d02097c12f12ae 0x3b2c2518ba51bd6 0x12360ed805e85b3 0x199c300869d1395)) (q (w 0x12dc64d8cc90c7e 0x1c9e59b8ad08d93 0x256c48a86c912c6 0x369a364c87b107a) (w 0x1a74094830703ae 0x326c6648667132a 0x16647948153096e 0xb643bec5710b7e))) (q (q (w 0x11dc10083c30d92 0xb662df85991e52 0x121c364cca71ead 0x2c12243cf211c9e) (w 0x121c1e182d90efa 0xb6679485bf0b32 0x24544b18b370df9 0x3b2c43d883d12b6)) (q (w 0x3b2c50183f4890f 0x4bc01087131a92 0x8430a861705b2 0x3544ca42d9825e) (w 0x2b621fac6f71d52 0x6642c047c18a42 0x1f462be834701aa 0x18a637b863f0c51)))) (q (q (q (w 0x1f4e2da8d7d1749 0x106609584191b9d 0x33c77784bf0499 0x19944ca86670832) (w 0x75c51a83b50dee 0x8430b83431426 0x18a220cc12f05b2 0xed41a18419160a)) (q (w 0x4bc010861705b2 0x106656a890285b3 0x2baa314c99111d9 0x1f861e98379059a) (w 0x7245f6884f0959 0xf4c16681a10dbe 0x24dc48085e5066a 0x20f44ad891511a6))) (q (q (w 0xcd446747ed90f6 0x265437b47ef9222 0x20462df8e129007 0x16d45ed481f80b2) (w 0xde41668f2706be 0x200c40f890107a6 0x236a413c91511a6 0x211658b88f31456)) (q (w 0x179433d8aaf140d 0x19ec356850f109f 0x15f430b8043133f 0x5624d0c0210c2a) (w 0xb3417a80b517be 0x3c4447e833506f2 0x207c4d08911119e 0x200c0cc86f70c7e)))))) (w 0xb640978021104e 0x103f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,1787965338231652358),(5,129758010237125),(6,292766964886396967),(7,270246767524896803),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,8302034751047790502047),(16,16175145179),(17,101553901260615070033190937),(18,53881774424083),(19,106663500726279),(20,145140366901257),(21,1252017190694215698),(24,106663500726409),(25,106663500767378),(26,58337349310489194053025928),(27,109414427410578),(30,145138219417609),(31,145140367032329),(32,13423018121),(34,11275534473),(35,13423149193),(36,106663500726289),(43,1842014031989407760),(47,13691617436),(55,14942214005766452543494),(56,1139541013624791229),(57,837759151493054619),(58,1053947874444632158),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,53881774465043),(66,38388006967739693316308998),(71,270246767659229204),(72,4611978783193183985684),(73,7859195713916340969522),(74,562985691710423069),(88,106663500800151),(94,4611938249146934468633),(110,954852741670437013),(111,954848893111279762),(115,9335065933273479258269),(118,86871620378773),(120,382851053202726932),(121,12396716462477425541128),(151,16913342683),(154,6166129846188831387078019269328925),(169,1058466322445795523),(178,17115392637107609211830525555609231376),(185,954869236425367636),(187,77379554463061318086918296),(196,3136239257294674796552),(197,1297054836638056472),(198,1297071879269629980),(207,864779649745649816),(208,3615944675205281366052),(209,1008911880453079192),(216,68725584339004),(217,8389410861),(218,1342132618984276011),(219,3800470661087526985763),(226,2271823013599736708748040867020806),(234,10182981076687983411221),(238,94569275629730),(239,7527118359970660556956),(240,98967590576290),(249,10846928735012546469922),(250,8523096095),(251,10847144912193109418018),(253,11275657378),(254,11678318759),(255,11678310562),(259,32644133436415625268699177),(261,4464440851153048338457),(265,83571004350517),(266,72846082535912671397879968),(268,117111478722713),(269,1053944575775580218),(280,49515893021059882311932294552961187875),(287,1058459173606678686),(290,959372836052836505),(292,8053547059),(294,9334926305739763105938),(297,14462675234789779685392),(307,1067459227311104173),(309,9298010295745849467036),(314,8892393622247377756318),(317,571987942156083236),(319,1342104577746755623),(328,1134976933408153694),(330,846779546028302490),(331,8892389092256921264297),(337,918840439607877802),(338,2292105426830756147329336514576390),(343,11215908654132681343016),(344,11216124826914795126824),(345,11216124835161333678124),(346,11216124835161333661736),(349,77378779596215884910551200),(355,1053912139846656059),(356,1080961229026328744),(364,128107802959999),(366,118779101842672837326028818),(382,123157786034227),(390,441397847687356455),(421,7859177769894965215396),(428,68725181423645),(429,8265006138408942518298),(435,123159128162462),(436,869295895300382889),(437,105564391546937),(442,102815746965567),(464,72846082585455016682102953),(468,112162871140533),(471,14462607681895216250904),(472,1153060609002545301),(480,636374026570346760601007923363),(481,14228742341),(483,1080969472208920640),(484,1053947878404251742),(502,441390150434840597),(505,918837140468826260),(506,9335110950575706284185),(514,12885884991),(518,122608164495519),(524,837739357733240897),(534,117572721930475793989894150),(540,579387978351277524186948796444),(541,13624737991),(544,69825901084719),(548,562996688169050185),(557,112163609419970),(558,9445818463006825767088),(559,116561924366530),(560,128107333427397),(564,1468216364308684866),(565,1468229558850879559),(566,1468229558850871362),(570,113263121064130),(572,69827377897575),(579,594281948101551730794672226344),(582,918833841128644764),(586,132507057873052),(589,8560212598639050645640),(598,4464404833902310891568),(599,633898146565729629324275212449),(601,58337459986447837324140680),(604,986399931912011934),(605,7637866384454172639403),(609,128656686538949),(641,14462675240287337824262),(648,9445818456959444689056),(650,1513254010252525640),(651,1513271052884099148),(660,1071985916615434396),(661,1080978823360118984),(662,1080987069898670284),(671,1058449279075852442),(682,117571651902203390482202630),(684,8389451853),(690,105561639927871),(704,65289410679062857581273236),(717,15704358980),(728,15053101661634119172124),(743,46734747664413),(761,58829979541554),(762,58829375422499),(784,193132549993065123368197554182),(785,90069069184355891866329122),(788,69827042328635),(790,586854610503392973041473765539),(791,9445818464106941358256),(793,12027741046407094935587),(811,68727060570157),(821,16980517057),(822,138554573168874),(823,1071985916682657962),(825,9298240007917838893258),(835,9298239993616939147348),(836,481941791554527273),(837,68725181620297),(845,16108085482),(846,112161730027669),(848,1053947874310463552),(853,9445746397715736666313),(858,117111613096084),(859,8892407134146174632096),(860,1139541563380416668),(863,131407344656581),(865,3136315825087020687397),(866,1080987064395079783),(868,8302021232001899782296),(892,140754468831293),(897,139104396075233),(904,1053912139846967337),(906,1751936541212688390),(907,103366643761215),(908,1769950939722170374),(909,1080956278068961333),(910,1805985234970443792),(911,15089787958356128956422),(914,3252489),(915,2576130969965624956430187629772806),(916,499930348655099951),(917,1783467236833591312),(918,14794640053176776130566),(919,1823999633479925776),(920,927847638929727608),(921,1062978718233223341),(922,10140227016895845920811819837317568344313110331398),(923,14610172612439680614406),(924,3186967),(925,3186987),(926,72844901930781155104465056),(928,3219733),(929,3252501),(931,2535489386385262585726113167949840),(933,3252503),(935,3186971),(936,3219739),(941,14314907612571175788578),(942,3219749),(943,1134976933407760447),(945,3252519),(947,3350823),(948,3219755),(949,3219787),(951,17614096474918247351157474233877225490),(955,3800358079344857653273),(957,3219805),(958,626468692572326010564736622761),(961,3219773),(962,4611978786491785912361),(963,4685896383120481574938),(964,3318087),(965,1582186424452580546205703156662278),(966,12175278980096028401733),(967,68727060783189),(968,267420438916577909089035952156),(969,3252549),(970,61028600242249),(972,3187015),(974,3252551),(975,3318091),(977,3187019),(978,981891382267494490),(980,873800593164091450),(986,76473265913203121821540508),(989,3187039),(990,1058448727910678691),(992,71335294340408091237490884),(995,14315236392937032220688),(996,1080947481573720121),(999,3187055),(1000,8301940156211544694937),(1001,986350448183959647),(1004,900826588974825544),(1005,1053948976305422442),(1006,37480131907816965250711568),(1007,69825901109295),(1008,8707921618526691352629),(1009,797172872333721656),(1010,123158322757778),(1011,4899495972),(1012,8892402629997261094961),(1013,562999986905301060),(1014,4868303249488360243999277912555580),(1015,864790092622643257),(1016,69825095778335),(1017,68725584134173),(1018,68725584175133),(1019,1135013769598091388),(1020,292764765661798420),(1021,8389140525),(1022,106663500726326),(1023,69826572541994),(1024,292766415063523360),(1025,139103993036956),(1026,59379332751380),(1028,70124486750212318741995656),(1029,954869784503271508),(1030,59380540481577),(1032,1058469622188564652),(1033,29622114057795082190757924),(1034,131954281152575),(1036,828761848514101396),(1037,314460346836157933512206549008),(1038,68723436593193),(1039,4766943204926607428857375721775225),(1040,864793391559860282),(1042,65289853509026811628535944),(1044,1157557611157856458),(1046,30789882634260),(1047,11275321414),(1049,131957099831405),(1051,7248633924),(1053,105565599555678),(1055,8389484612),(1057,128651317190724),(1058,105565599555694),(1059,102263105044574),(1061,4169450608248899780682),(1063,4726343720677715215363054389567591),(1065,128651384201310),(1067,8389238844),(1069,4685981960860928057385),(1071,62129655504975),(1073,14315182367884989136912),(1075,69826572116015),(1077,828761844487045181),(1078,981897980142665818),(1080,101167217483883),(1082,69825297129503),(1084,13893099706),(1086,11216124833512066236456),(1088,4464404833902042333206),(1090,490928097269751840),(1092,878300893853974677),(1093,92369178271801),(1211,105565196329013),(1212,105565196853305),(1213,756671262214266934),(1214,954829647093637161),(1215,15033155646),(1216,828761848581218452),(1217,1071986469458452675),(1218,14462598659850004201478),(1219,193138595101796557928137883654),(1220,255039224581488759049782706192),(1221,123159531028549),(1222,68726725025845),(1223,68727060570165),(1224,69826370822199),(1225,869299194237984922),(1226,139104127639708),(1227,68725651185693),(1228,11073847394),(1229,210470662604424519479910858758),(1230,188186834870868059434191552518),(1231,4726343720677456668207097934872679),(1232,576948068464703555848412954727),(1233,382836208453361689),(1234,128657893761062),(1235,954832947575119956),(1236,1769956437951479824),(1237,193141617416390630498019442694),(1238,1062978718233223331),(1239,1071985916615409820),(1240,1139541013624758459),(1241,9298240005711365685316),(1242,3800308533151081578537),(1243,869298094726176922),(1245,986391685037809818),(1246,1008905282778734613),(1247,972894624077348885),(1248,140754468577483),(1249,60480320782378),(1250,4685981961960171184183),(1252,68726859587658),(1253,103366240927781),(1254,62129789820970),(1255,1071985917487964323),(1256,1747441190875791432),(1257,216060678782982),(1258,53882177364018),(1259,8892380105951139266720),(1260,7248601124),(1261,53881774612516),(1263,128651317190765),(1265,6912770084),(1266,495452590436900937),(1267,69826572509246),(1268,139101912703165),(1269,77380144655277889508679840),(1270,14966317118),(1271,118761551667395),(1272,129207314800794),(1273,68725651284027),(1275,77380144655278989221634208),(1276,68727060881444),(1277,8523472958),(1278,122608432963758),(1279,118761551667401),(1280,139104396091548),(1282,8523489359),(1284,113262516822174),(1285,69826572509222),(1286,6912786470),(1287,7382818886),(1288,69826572509254),(1290,69825901346895),(1291,130305551278274),(1292,252231819259576340),(1293,8389533788),(1294,4464494909193460293657),(1295,562984042241630234),(1296,869297544769216676),(1297,77380144655278989020307616),(1298,8389533756),(1299,69825297129527),(1300,118760544583775),(1301,69826370871351),(1302,16040058974),(1303,70124486727690471777525896),(1304,1153054010859258063),(1305,50583239729188),(1306,1139516820946329748),(1307,8892344075503443386521),(1308,68010047216050380687458440),(1309,9445746397715736567965),(1310,2576143350272859703850055873200134),(1311,59380205264969),(1312,139100771754093),(1313,68725651284021),(1314,8389484636),(1318,1747438439814627344),(1319,62129588314185),(1320,62129588052009),(1321,3136239257296285614109),(1322,572015983460884535),(1323,817073675336435017756311044138),(1324,279253966913970198),(1325,7248601156),(1326,7584178244),(1327,4685765759488022167590),(1328,828761848245362796),(1329,959372836119945369),(1330,8389484604),(1331,7181344845),(1332,1866192156314731762236830576148486),(1333,56629546901545),(1334,16980082797),(1335,572019281995767863),(1336,1139543212715417788),(1338,139104396083425),(1339,2398342472200383512598),(1340,68726658138172),(1341,14698496095),(1342,68726054035529),(1343,69826169856038),(1344,292766415130648598),(1345,69826169856070),(1346,7248633892),(1347,69826572542046),(1348,8389484580),(1349,16980475965),(1350,77380107905920324871979168),(1351,12818833502),(1352,131404995027042),(1353,50583239802953),(1354,508967238280683561),(1355,15905603620),(1356,252230719546662932),(1357,138554169589859),(1358,270246767524913172),(1359,8633913994991197044797),(1360,53881573138485),(1361,292768064599400474),(1362,60480052191267),(1363,495452590436704297),(1364,60480052191273),(1365,3136198723250170396697),(1366,69826572509278),(1367,128107803091042),(1368,77380144655277889911382176),(1369,59380540547113),(1370,118761551200325),(1371,65289853013548929068187684),(1372,21104029944759379477345930307319234566),(1373,292766964819337252),(1374,62129588461638),(1375,68725651234869),(1376,1080993668713373898),(1377,3800281511003225923606),(1378,418867204697006109),(1379,131957099364406),(1380,314474551308705530535108280326),(1381,13221331042),(1382,1135006073419169829),(1383,69825297080375),(1384,69826169856094),(1385,7584178212),(1386,69826370871355),(1387,24483441382610166218039332),(1388,8707921669113823994052),(1390,139104060186805),(1391,6912884786),(1392,122609439637699),(1393,1058450378654703779),(1394,508967238280912973),(1395,46734613487686),(1396,50583239729172),(1398,563012082741190729),(1399,77378373691270222939275325),(1400,68727060938832),(1401,544969643463712790),(1402,68725651283997),(1403,77378373754336014912389295),(1404,508966136890007593),(1405,270248416993779748),(1408,14351918195407746891782),(1409,53881573171253),(1410,1917027),(1411,12483723315),(1412,188186834760201105790816354310),(1413,292766415130648614),(1414,59380540809289),(1415,842274297536159913),(1416,524942193923181557990164701330),(1417,131957302050973),(1418,105565599031355),(1419,105561639993403),(1420,571990141984759834),(1421,11953976594708134690852),(1422,7382818854),(1423,140754468479163),(1424,72846562326919315621159088),(1425,1058459725174702275),(1426,12684599404),(1427,455613017697830243396192403493),(1428,1085498367852232860),(1429,9445818463007429746864),(1430,562980743304069149),(1431,55616823314329231759868007),(1432,60755311598650549368701076),(1433,562980743303954461),(1434,1053958868621434964),(1436,1139539911093215405),(1437,8670888555083097137327),(1438,139103993340097),(1439,188186230592479744849797677072),(1440,8892402629444485013660),(1441,9445818460807802511536),(1442,77378373745326615895974041),(1443,1927004719782087703327771707179014),(1444,139104395731131),(1445,65289632134584929007206536),(1446,131400162877499),(1447,69826572542014),(1448,65289410679062857581273238),(1449,69826169856062),(1450,131403384914083),(1451,4464440855001540362265),(1452,128651249950774),(1453,959372835851509917),(1454,92362601046053),(1455,1071985916682657955),(1456,8560293671679284551816),(1457,279255616248537126),(1458,92367097372725),(1459,98967321780281),(1460,864790095776915513),(1461,127961291594075644193300841144209903845382),(1462,14227890260),(1463,50583239802957),(1464,151098332143503642042877495923767377002502),(1465,140754468823233),(1466,58830784667689),(1467,7181320242),(1468,207996897813956156608928170000),(1469,1845887460767726324000140757696518),(1470,8523669551),(1471,2576059161281805791331996049473542),(1472,1085491220154228929),(1473,9445818463007428960337),(1474,571989592027619350),(1475,508967236401635369),(1476,572015983460802601),(1477,292763116193030185),(1478,24483625881584896529629200),(1479,9445746397715736567961),(1480,14295793817),(1481,2398342472750139326484),(1482,255039224581425708654999519248),(1483,53882177216562),(1484,140754467790909),(1485,30830486434547406045691932),(1486,69825297129531),(1487,307042983687591149205452980240),(1488,7248076835),(1489,1787979085415464966),(1490,62129789821002),(1491,1751946989861617670),(1492,9445746394416664518805),(1493,572019281995718711),(1495,544967994061987881),(1496,97314363261008),(1497,131956428759151),(1498,113261375971486),(1499,50033483989069),(1500,69826169520175),(1501,68725181521949),(1502,12175328524639866028107),(1503,128657827389637),(1504,571991791252185129),(1505,59378191736873),(1506,8855247873136459685929),(1507,68726054101069),(1508,172884213307468836678417829557311459426310),(1509,360328106927792153),(1510,2693476862731758125081),(1511,140754468741339),(1512,131404525985950),(1513,382838407678042141),(1514,1071986469458256035),(1515,864790092958343225),(1516,59379332751396),(1518,50583239565331),(1520,499930348118155300),(1521,69826572148783),(1522,46734747705364),(1523,927837192025522216),(1524,105565599547455),(1525,1135009369202589759),(1526,1769961388371099654),(1527,1080992568462794863),(1528,1053965466630742119),(1529,12212095882857438904326),(1530,56630553681956),(1531,113261375897726),(1532,1080992565509873716),(1533,1080962875139153972),(1535,544968544220520489),(1536,53882311516228),(1537,128651384258671),(1539,765704306636906655),(1540,28110846098317549125206032),(1541,1270064574820999191),(1542,1080980467325198420),(1543,38386826277023841251713074),(1544,927840490963058740),(1545,8389042221),(1546,8389091373),(1547,68726389317673),(1549,562984042241605677),(1550,56628607262737),(1551,4686035994707587719221),(1553,28715308981086772334297094),(1554,123157785600094),(1555,38387416644891793995292722),(1556,1468229558850871315),(1557,3800308534800416170025),(1558,4611951759945816686618),(1559,981854545339342938),(1560,69827042353263),(1561,98966449619093),(1562,14295441556),(1563,1053941280126369860),(1564,307032101584111000490510352400),(1566,1053947873505157184),(1567,307032101694804979030184656912),(1568,68727060521013),(1569,563012083210625065),(1570,1032291),(1571,1252017190694215701),(1572,14295834820),(1573,14295793685),(1575,50583642480708),(1576,123157383282747),(1577,1193495685648056336),(1578,563016477834649641),(1579,918840439205175444),(1580,13624737989),(1581,118761551651016),(1582,60480052076579),(1583,499930348118155272),(1585,69826572410959),(1586,68725651234845),(1587,69826572066863),(1588,7584202769),(1589,69826572509201),(1590,572009384780570632),(1591,409874300838453321),(1592,15786306647902897104744663883326816262),(1593,62129789821008),(1594,508953492304863273),(1595,1153045214363582624),(1596,752701396169895883961522225160),(1597,8389533713),(1598,139104395993276),(1599,1080956277935153192),(1600,1342130966160039973),(1601,113261375897751),(1603,77380144857966262831554733),(1604,423388948615307290),(1605,8892344072205176938656),(1606,69826371084367),(1607,13422329873),(1608,105561639993446),(1609,481941791085076530),(1610,14497259589),(1611,69825901322319),(1612,38386715465946211694018566),(1613,139101912670389),(1614,14295867593),(1615,270246767524782099),(1616,252231819058339862),(1617,544968543952085028),(1618,14647097636781285597190),(1619,10403119255),(1620,869297544567750809),(1621,2089281327771555914133071485616144),(1622,235231579674516340720154148880),(1623,15101239492),(1624,5503361059),(1625,1468216364308684869),(1627,445889352217042980),(1628,486421748863377444),(1629,37782916724511538575581200),(1630,188182603630526434778720469008),(1632,1067456478330593434),(1633,382851052867067929),(1635,103366643630143),(1636,139104060276917),(1637,252231819259592726),(1638,99516809379901),(1639,116561924366499),(1640,7181082669),(1641,15101239444),(1642,9445818463005819003055),(1643,210470662272369615354256818182),(1644,1751943140833026114),(1645,50583239802947),(1646,122060287819799),(1647,4169256925423215099940),(1648,213861655527430),(1649,210474893807931214330339803142),(1650,57732997009081030029770888),(1651,59380205002793),(1652,68726657818665),(1653,698225990808482368784529850389),(1654,28110661563311823107014692),(1655,68724644552745),(1656,445903097857089556),(1657,382851051658977300),(1659,563000536661114930),(1660,1085497268340482223),(1661,69823149367319),(1662,571987942693027887),(1663,292764765661839405),(1664,71637525696216612669448346),(1665,68726724976693),(1666,139103321989308),(1667,4685725226541284319257),(1670,292768064398032925),(1671,571987942693027871),(1672,4464494904794943995929),(1674,869299194237984938),(1675,139104395993269),(1676,68727060471853),(1678,188186231035255650212670308368),(1679,12175256455500821782597),(1680,14647174186978827886626),(1681,495452590437032015),(1682,102266259726501),(1683,68726725189709),(1684,8389304397),(1685,67405584373814655582396552),(1686,292768064398008357),(1687,2398355983549021437997),(1688,68725584338964),(1689,1139513522209980564),(1690,131400162828343),(1691,292768064330965030),(1692,927837191354384408),(1693,490946789235949621),(1694,131405465313438),(1695,8892344072204908503200),(1696,118479416074478498493890566),(1697,76473450484245892672528553),(1698,113261375897654),(1699,9445818456959444754633),(1700,140754468823221),(1702,53881573171235),(1705,981873240057274514),(1706,59928887050277),(1707,314474552267949734816355844102),(1708,954870333856481429),(1709,128655344074810),(1710,72845197051658138817970329),(1711,1139515171880214698),(1712,64080005230593712703373458),(1713,77380144857966264442167465),(1714,118761551470745),(1716,122060286779415),(1717,68726725238869),(1718,117111478493332),(1719,1071986469458370723),(1720,68726725238861),(1722,490928097672495149),(1723,864793391425962076),(1725,56826302738908812119932965),(1727,58034637956473803808112672),(1728,139104060137653),(1730,245137820477690364107902099476),(1731,68726725025851),(1732,11476992165),(1733,571992890495377446),(1736,810737553594581141),(1737,571989592027619366),(1738,927847088032825408),(1739,113261375897702),(1740,70125113957525223174865049),(1741,70125667485961969869537416),(1742,1135020367473262716),(1743,139104060137645),(1744,1080987070771192017),(1745,1008926177526521949),(1746,102265051635863),(1747,999917877552496786),(1748,123153422950441),(1749,172882053737965714429857608114666477846534),(1751,1004412131129745566),(1753,10404224894390134603803),(1754,5192893617573520432040601749684385),(1755,8855247873140889280564),(1758,571989591960371222),(1760,77380144848943669944123561),(1762,4612194960923569881133),(1763,60755311630180695435149465),(1764,1135039063196926020),(1765,810714457205800985),(1766,1053941277374930996),(1768,14966841471),(1770,633893310382795275449702482069),(1771,8892398120349648748704),(1774,927843789497942074),(1775,737844302162181460226912567322),(1776,1013427027838517396),(1778,2367765),(1779,869298094323474580),(1780,869298094323507353),(1781,1053947874444656703),(1782,1067456477927940244),(1783,103915929772194),(1784,9335137999664885350570),(1785,463901551501918253),(1786,255041340828965974745089818640),(1787,269893900516243570783747801104),(1788,571992890495279139),(1789,139104395993275),(1790,954855486892179495),(1791,139101912670395),(1792,112163139592379),(1793,557140121031340029752542199960),(1795,20771073923561114127005396689777459206),(1796,495452590436917327),(1797,77379554359467530467483801),(1798,846777897163497635),(1799,105561236906009),(1800,105563317805113),(1801,1058467972921122988),(1802,112163139592373),(1804,4612095892728226332698),(1805,918840439003775129),(1806,56826302738952798155849876),(1807,465521072037501322492722258073),(1808,999917878425231510),(1809,1080961229026295973),(1812,1062978717495017630),(1817,7084094699996185042998),(1818,6936804533563641110676),(1819,14295670937),(1820,941365035351441603),(1821,128657558904986),(1822,9445746394416463519904),(1823,123710024827006),(1824,8456618022),(1825,1135019818724311220),(1826,1135026959710658645),(1827,105565935427742),(1830,8781708645408460726443),(1831,123709353959620),(1832,28110846098320297904275472),(1833,1080992565509521460),(1834,1135039063197188164),(1836,3800308533151081603113),(1837,139104060276923),(1838,131957099724838),(1839,7181205540),(1840,64080005230591513344573586),(1841,15704031268),(1842,999919527021469868),(1843,1139542662959595707),(1844,131957436039327),(1845,8855491096660711178348),(1846,1053947874444312638),(1850,128107333345477),(1851,72846562344933714600403120),(1852,139104060276929),(1855,815245002385178787),(1857,35738289111057),(1859,8855274894738653503546),(1862,131957099839556),(1863,138554573144173),(1864,98964503207993),(1867,16913399928),(1868,131957099831356),(1869,102265185853589),(1870,1080992565912174650),(1871,8191340775805979959482),(1873,72543150109230114912059504),(1875,8633923006041897058458),(1876,846776247090618516),(1878,1135035757481656431),(1879,918840439003709588),(1880,1135035760233144444),(1881,8892344075503913148569),(1883,1062978718233256111),(1884,6862999512626139430932),(1885,4464575970687882510377),(1886,594282554151322940042749952159),(1887,837768495127003228),(1888,71335294173757310892351652),(1889,113262516879511),(1890,999917877820874904),(1891,1062978717293699247),(1892,8707723493685574607012),(1893,131957099847791),(1894,954832945628569659),(1896,131957099847774),(1897,8302021240248237269178),(1901,8633941019887630368831),(1903,9298023806541174374463),(1908,122608030015637),(1909,106663500767381),(1910,4686017986905946644521),(1911,120410080755861),(1912,8855301916336417726528),(1913,1135039060378640448),(1915,1080933737946734646),(1916,113261375897720),(1919,8892344072204908503199),(1920,846777897163530409),(1922,4464382312055480664084),(1923,72542190549741417510879252),(1924,118761551274137),(1925,129758144315567),(1927,131953878622302),(1928,864793391560179775),(1929,999919526283018391),(1931,103366241058837),(1934,111064164892867),(1935,3431387164674863005725),(1936,123709353795737),(1937,7379562422875380580415),(1938,7084387492799728959540),(1939,1080969472208781371),(1941,105565599891582),(1942,113811936993429),(1943,6641584531752889368628),(1944,1062960574142906404),(1945,1135039060513144978),(1946,837761894231523381),(1947,1080993668713267402),(1948,1053958872312569940),(1949,2576121058888712517937281049427974),(1950,72846562151259686955204774),(1951,123709756702917),(1952,131957099847742),(1953,131954281275486),(1956,427872753006354440),(1957,562984042241630250),(1960,954862085169905721),(1961,900818889641361465),(1963,1013430326172106902),(1964,7822284280644410130516),(1966,110514274582674),(1970,172881222909611216828140827796356169072646),(1972,1153054010859307209),(1974,864779649745641624),(1975,105563922063512),(1977,6913015815),(1979,69825900961833),(1980,9445746397715199697055),(1984,5192893616666457123424463413010607),(1985,8670956115124821655739),(1987,68725181472797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234c3f683791201 0x1c4c37947ed922a 0x4bc010881f104f 0x37fc3f08900903f) (w 0x3c9a3f0c9150f82 0x66448085dd0b6a 0x1f8437689951362 0x155c3f646ed8afa)) (q (w 0x1bbc4ca89b102ae 0x179455786ed0e26 0x8430a895b11a6 0x1bb640f82d9025e) (w 0x1f8650884631da5 0x2b5438089fb0e69 0xcd416682f50186 0x233c4998f1111fa))) (q (q (w 0x1cd643988351222 0x1f046ff8e4f0fc2 0xb64097857f0016 0x15f4376881f06ee) (w 0x1cd23f0c0210c2a 0x26544d88f091342 0x15fc2be87e10c7e 0xb6409780210c2a)) (q (w 0x1f86376881f06ee 0x1fb60218575109d 0x26e638986ef025d 0x1fb23f0c0210fc2) (w 0x1fb6021899f0926 0x1cd401086150c2e 0x26544d881571ada 0xddc37687e10c7e)))) (q (q (q (w 0x8430a857f103e 0x4ba376c2d9025e 0x9041b947358dee 0x384c2e085c31df2) (w 0x265433384190256 0x257433d812f0e6a 0x4bc413802112d6 0x1f8601086ed122e)) (q (w 0x2c3e08dff0831 0x18a4481481f8cf6 0x18a633d881f1362 0x1bba20cc67b0831) (w 0x18a438984191362 0x25744b589170fc2 0x4bc01086150dda 0x2c144d084868c53))) (q (q (w 0x185c10084770c52 0x1bb631f80210c2a 0x18943d687a31a3d 0x1bf426784ed0a2a) (w 0x25643f0ca5d0d5a 0x15fc39a863f0dda 0x18a458284871d96 0x185c100861508ee)) (q (w 0x15d44cf46ed8042 0x1bc431f87ec903f 0x121c09786ed0e26 0x185423b8629160a) (w 0x324401086170402 0x1bb601086291d96 0x2b542908dff11fd 0x26843208913109e))))) (q (q (q (q (w 0x121c7658043025e 0x80423b8629160a 0x18542be86ed0c2e 0x19043f046ed8042) (w 0x3b2c2bf86ed12b2 0x11dc3148b05090e 0x8430b82010c2a 0x1f8601089b90ddb)) (q (w 0x10c3f0863f103d 0x11dc3148b05090e 0x8430b82010c2a 0x31da314c6ed129a) (w 0x1bb6384819d0afa 0x146479b47e192a2 0x1c425b800b09ce 0x1f8431447ed93d2))) (q (q (w 0x1f860108615025e 0x16742cc83c31a55 0x18fc4cf481f8a5a 0x185c30a80430e6a) (w 0x18a43f687e10042 0x1cd60108615025e 0x1fb633d8b2713b1 0x18fc37b8ad913d1)) (q (w 0x123c50581e30fda 0xd2402187350926 0x185c30a812f0c52 0x3a7a249c7e10042) (w 0x284442984630b6a 0x18a42ba86f7074a 0x1f840108615025e 0x18fc59744938926)))) (q (q (q (w 0x185402187e10926 0x8430b86290692 0x3bbc6d2810e8927 0x27a41dc84b70b3a) (w 0xd2402186f7074a 0x53c4f8881e8e6b 0x65c089811101ae 0x10c39a8665132a)) (q (w 0x1bb62ba86ed0692 0x2e9454384a314f5 0x2564765895b0e6b 0x4bc31484930dda) (w 0x124e01086170c2a 0xa4e14981bd03fd 0x257433d87d315a1 0x1224364462992ca))) (q (q (w 0x3af42cc8f6d0bb6 0x54c3e085bf0ae2 0x1c4c37741538016 0x1854097849302a6) (w 0x1c245e741538042 0x1bb625b8ac08d93 0x4bc01081531cf2 0x224c393889c82a7)) (q (w 0x242c39389348fa7 0xce47b286fc8e4f 0x21ec41e889f12c6 0x234c39a88d08fc3) (w 0x24dc1fd87e08fdb 0x3d02243cecb090e 0x28742238853168e 0xce40078c9f0e4e)))))) (q (q (q (q (q (w 0x3dcc5088a0b0fa6 0x1c9e2438ecb18d2 0xddc39387090ddd 0x11dc72787ed0dee) (w 0x312424347279d96 0x1cd44a747d388ee 0x1c9c3f687d31d96 0x1cd44ac47279d96)) (q (w 0x2c14765872712b6 0x80430a800b02a6 0xb6409780210c2e 0x13ac5c647278926) (w 0x284422782550e6b 0x180452d86af0d5a 0x12444cf47e18bca 0x1f8446485771c9e))) (q (q (w 0x2fec466885508ee 0x16c45ee449191a6 0x16c6227899b00ae 0x296c72781d1126e) (w 0x21ec41e8aaf13b2 0x1f862f286e10afe 0x28440e884cf0e69 0x276452d8c690d5a)) (q (w 0x11dc3f087358cf6 0x18fc4ca81390922 0x185409782d90e4e 0x844a847e18042) (w 0x4e424887350fc2 0xb64393863f132a 0x8430a8477025e 0x10a466c87ac8923)))) (q (q (q (w 0x13ae27587e18a2a 0x14c52d86ad1422 0x30cc2a947358e6a 0x1f4c71d848f103f) (w 0x1fb42f28477090e 0x3b2c39a44879d96 0x124476587ed090e 0x124c393863f0402)) (q (w 0x185c30a847705b2 0x7442d844878042 0x3612247c6010bfe 0x30424786d90db6) (w 0x16fc2cc448f8672 0x24cc2bb85531866 0x18fc370857f091e 0x233c44d883510e6))) (q (q (w 0x207a247c9950272 0x1bf42da85990ada 0x1c9c247894c8923 0x124c0108615025e) (w 0x140a247c2d9090e 0x28146338d1f0ed6 0x2e9454386ff099e 0x25642ff86ad0d5e)) (q (w 0x256c2478b051d96 0x1c9c31f8487106a 0x245a243c0210afe 0x2cf46ff848f8832) (w 0x185400587c10dee 0x121c4ae802112d6 0x39c24745b1825e 0x199c2df85711c26))))) (q (q (q (q (w 0x4bc30a85b1132a 0x121c4ae802112d6 0x27644cd85fe81cf 0x16c64d886f2891f) (w 0x25ac38989170832 0x16743988d008833 0x123a393c12b13e2 0x2c0c299848f8bca)) (q (w 0x21fc42087271206 0x1c9e09c863f0bca 0x1c9c49c867b0921 0x54c4ca841900e2) (w 0x2354097861501ce 0x844b5849305b2 0x294a073c48712ba 0x39c31441538dba))) (q (q (w 0x39e243802112d6 0x396a16cc79f0ef1 0x62a20cc00b0f82 0x23c44008a7702be) (w 0x123c32889a90eae 0x2f4c6f98eb90176 0x106448382cd06f2 0x24f4424888701de)) (q (w 0x332446c8bd71c9e 0x246c4b0800b0f82 0xde475c448792de 0x229420c80c1120e) (w 0x332446c8bd7090e 0x2c72787c1127a 0x2abc3be400b9236 0x39c4b085e50c2e)))) (q (q (q (w 0x106609780210c2a 0x24f424782d10049 0x106446c8aaf1c9e 0x2c31f89950272) (w 0x2124443812f0c2a 0x25842f2802112e6 0x13ac55e400b81ce 0x19dc52e86ad099e)) (q (w 0x11dc00589690c82 0x2584010896f0c2a 0x2e09786c901ce 0x1aba010c0bb1335) (w 0x9633f8b1d04f2 0x2e073800b12ad 0xe9417a82cd120d 0x3a401940e786ee))) (q (q (w 0x106606a8ea8825f 0xac2243c19b0bbd 0x1b7a247cf490076 0x2182187c60f061e) (w 0xe9c1e044919d06 0x124e21f8c4a8783 0xc0a275c2bf0835 0xd0c62b46298686)) (q (w 0xb6616c82ae8d93 0xf164d782650789 0x212a393c4bd0ce5 0x7e473f47318bda) (w 0x1df62f288ce8e6b 0x1dba3e0c4d51801 0xff41ff827702ba 0x5460a8805e84ef))))))) (q (q (q (q (q (q (w 0x1dbe489832b11d1 0xc023e9cb070dbd 0x30c01047ed9c2a 0xc8619088d48043) (w 0x200649a86851279 0x207e49286851259 0x30aa425cecd11ed 0x20da427c3e3065a)) (q (w 0x3a1c4834873889a 0x24f4226892c9127 0x13f426d852a933f 0x26c60098ea29343) (w 0x19de765867712d1 0x25d24dcc07f1cd1 0x7fa4e3c96d0cf6 0x113449349dd8532))) (q (q (w 0x5924f0c5ff126e 0x190442d4165879a 0x216e3208a94879b 0x27c64538a951189) (w 0x37a4fac64111a1 0x255a06fc0af029e 0x1b164aa894d0d8a 0x68a343c6871279)) (q (w 0x18ea0acc15902ea 0x2b220d1cf0b1a4a 0x137c3384a03863e 0x284e04d8dde940f) (w 0x1832523c67d1309 0x3662524c67f001a 0x5c46a94a4b8692 0x29ce2648d1e82e3)))) (q (q (q (w 0x25da25dc0810975 0x13243c6497785be 0x1e361a98b148993 0x6da53bc2cd1859) (w 0xafc01a41b78be2 0x1a262f68688806b 0x2f12257c5d5095d 0x90c3164a7b85be)) (q (w 0x17562ea8db48c5b 0x712557c3ef15ed 0x22c6a041c58116 0x2b060468cba957b) (w 0x386233bc6a30ced 0xecc6f44ad98a5e 0x194c0e889d88767 0x2bae061854495b7))) (q (q (w 0x64e2be81930bb9 0x1f6257bc4e30a59 0x1f6600880150026 0x25ba449c8931209) (w 0x1cfc0624afd8c9e 0x243c51388e48e7f 0x88c14681fe95ff 0x125473b4223844e)) (q (w 0x211e4238960962b 0x107a593cef711dd 0x280a597c425051e 0x19d45af4a0387b2) (w 0x2cde38086fd0796 0x293401481cb041d 0x4ac7534b478e42 0x24ca5c6c3a900be))))) (q (q (q (q (w 0xb5c00446878d0e 0x16c62d886ee975b 0x2f16474864111d5 0x234a52cc31f14b1) (w 0xc9c4534bcf93ea 0x1384296431f863e 0x1c025edc49f093a 0x24aa03ac0750aca)) (q (w 0x191c4a74bdd93b6 0x23425fec6e717bf 0xa541b94c018c8e 0x2fd65fa895e852b) (w 0x301641c88771355 0x235a400c8011265 0x306646788d91b6e 0x2f9c69c884f1b2d))) (q (q (w 0x213e6ee8d4517ee 0x30864788b2711cd 0xffa615cecb1455 0x3bc44884c2d83ea) (w 0x226c23c889e9877 0x224e44988fc9897 0x37aa0f0c27103c1 0x17b43134c4d8c8e)) (q (w 0x30ae6158c3a98af 0x25ba625cc4b1145 0x207c4914aed95da 0x2fbe5f78956903f) (w 0x20403f84b90b2d 0x31865ec89248973 0xdca5d2c6791749 0x2a246304c69846e)))) (q (q (q (w 0x8ec331863698c3 0x25a4527892c98ef 0x2462642c93d12de 0x2d8c475475f8ebe) (w 0x2c4440c4c919202 0x259432389709623 0x2394585890e996b 0x32fe5b482f49977)) (q (w 0x331646b8ce71179 0x9ae20f826b0845 0xb0616081db044d 0x367a66cc579171d) (w 0x31dc70946678cce 0x332464d8dec99eb 0x3426130841a9a03 0x12625a8c34916a1))) (q (q (w 0x372c4464d0b820a 0x25e446a4d138426 0x283c4af497992ee 0x31fe63f88bc9a37) (w 0x22ca68fca3f124d 0x34964a788cd14a2 0x231265dccbb11f5 0x26a2695c8f31606)) (q (w 0xdec1fe4d4186f6 0xdee74182a51352 0x16624bdc32b12f5 0x11344944d4b9d36) (w 0x70405a8d329a9f 0x11344ed85471aa3 0x2c726a9c9270bce 0x19143574d6783e2)))))) (q (q (q (q (q (w 0x1e243b046458556 0x1e261a383008ec3 0x3aa2123c263048d 0xc944694d6d816a) (w 0x6e40ff4d7391d6 0x19fc6b341b99496 0x47c0d483629acf 0x7a431084009af3)) (q (w 0x2b0457c4621855a 0x349e32a8d269afb 0x5400880130fb5 0x352e6a583028fb7) (w 0x22824d8c0151361 0x353c49c4d838652 0x36160e886009a9f 0x36360b0815f0629))) (q (q (w 0x252a33bc67712c1 0x2e8c6044d8f8a5e 0xb941cb86df0e56 0x179c5228a650f82) (w 0x366654481c919a2 0xce416880b705ed 0x36b629b86de9b3f 0x10c084855f0b01)) (q (w 0x2f6a2afc3490213 0x20414d862f0ace 0x40e021810303fe 0x10540818575021d) (w 0xc0c3648043033a 0xd24182821103ae 0x104408441038abe 0x10c1818103044a)))) (q (q (q (w 0x38d402f41038692 0x282420d41099c2a 0x20403e82b9044a 0x8440ff82248423) (w 0x3854275805e8423 0x17c15f82108823 0x84677584531c2a 0x28bc00984711b35)) (q (w 0x1272275c01b03ae 0x13ac775821108de 0x10c06c80d501fa 0x3ac08185750692) (w 0x75c1da8e608207 0x157e29085da8423 0x12cc64186c50b8a 0x10442298eeb03ae))) (q (q (w 0xd24021858101aa 0x40c07586130aea 0x18be4c080328acf 0x7fc364c03500bd) (w 0x204317801b08a6 0xcc0eb84b28c5f 0x18bc641810908a6 0x10c2b380fd032e)) (q (w 0x159e07580e90692 0x11c424c85190fd9 0xcc0eb84b31906 0x35407e84108c5f) (w 0x65c08444118692 0x15d41a484110b02 0x18bc23784991c72 0x15d41a480430ace))))) (q (q (q (q (w 0x1312208c0eb01d2 0x118421e84db09fa 0x159e0cb8580898b 0x7fa2c0c34901aa) (w 0x17c0ed80351d92 0x131424c84531c2a 0x2c021801b08de 0x15d42c082190206)) (q (w 0x37246d189b28fdb 0x2c1434d850d0b8a 0x39d41e184b31906 0x18bc0eb843f08c2) (w 0x10c33687ed0066 0x3a400586130692 0x15d4081821901d6 0x114c5a544618822))) (q (q (w 0x8ec121805f0066 0xfe4238839f06e6 0x12d478e462f9906 0x75c02f803308a6) (w 0xae414c821d006a 0x4dc1a480430c5e 0x40c00585750b02 0x1184317c0eb01d2)) (q (w 0x131424c44118822 0x17c20d84530c5e 0xc0407e81db042e 0x844019846f146a) (w 0x3a42c08411076a 0x15d4081800b0432 0x1bda019c3490086 0x1264309851915ee)))) (q (q (q (w 0x17a081c453093a 0xed451c81031ac2 0x3642c08211049a 0xd24019810f0196) (w 0x11bc12641038086 0x32c06c85810422 0xcc0218349021e 0x126c24641038206)) (q (w 0x6c2e6800b0446 0x32c51c87e48423 0x10c1a48033021e 0x75c25980128823) (w 0x1604108841088a7 0x2d440c884531472 0x3d7402183490066 0xd2408780cb08a6))) (q (q (w 0xcc5a881910086 0x250423c89448423 0x151c297894b1292 0x2c24c843f0d0e) (w 0x2d8428484ff0c26 0x43c06c80b50422 0x40c01980430692 0x3640198e2081b3)) (q (w 0x15a42378da68207 0x64406c810308a6 0x10c0878b510196 0x892019c0330692) (w 0x3661a480430372 0xca081c4b50c69 0xe3452640338aea 0x32c417d82d10e2a)))))))) (q (q (q (q (q (q (q (w 0xb2c4ea41b98dbe 0x10462e28e208423 0x32f2229cda312a9 0x1abc5d082550406) (w 0x119c4c3446193b2 0x1944431446788ca 0x23941ec8a58891b 0xdba259c8cd121e)) (q (w 0x4f46fb44c59bfe 0x146637286e9099a 0x242a2c0c78d16c5 0x2432317c9190b46) (w 0x24aa34dc8e307b2 0x34c42a387ed889a 0x2524323894290c7 0x261e4ef89749303))) (q (q (w 0x20824d9cb5911dd 0x2f423c6cbe90f1a 0x20861b9836d02f6 0x2b640c80ad1621) (w 0x12aa1bec37d1a81 0x2b6464489df89e6 0x33da517c0050136 0x338436f4ad9813a)) (q (w 0x1d1456c80c505ce 0x51c26b8a4d0e3a 0x6c4372854304be 0xd0c58742e78a5e) (w 0x14dc29a8caa95b3 0xb2c36f8af30626 0x1b7419c82f495ef 0x2c4605f8544961f)))) (q (q (q (w 0x3ac07484eb006d 0x3a62ba8043068e 0x2804275c0db19a5 0x2d4633d8d969697) (w 0x53c39e8d8907e5 0xe7c09b817100b6 0x39347c1414f9326 0x1a144d887db029e)) (q (w 0xdb400886750cf6 0x1ae20a7cd97073e 0x42a0b8c0590476 0x1faa085c0d70332) (w 0x2aaa1f9c52f089a 0x30446a28d390596 0xc741a183490382 0xc45da82250442))) (q (q (w 0x1cf600a80130022 0x1fae16286131641 0x2c862938613093d 0x365c5908aad0039) (w 0x15c42b485b51c7e 0x4401b80311906 0x32b2018c013002a 0x1794508814b0f82)) (q (w 0x30468881d115d2 0x93460882cb1556 0x3be41f483310092 0x3ccc00a80110026) (w 0x15ac6a28d391016 0x1bfc2da8da70ae6 0x540098011155a 0xc43ec867b0d46))))) (q (q (q (q (w 0x3802126cd9717ee 0x1ea42ea84211916 0x2b3c33a87db0796 0x351437e8ad10e02) (w 0x4c00885b50ab6 0x26c438582c5002a 0x32f25accd97049a 0x150c2e782d50b42)) (q (w 0x1b7c4ed821104ba 0x14bc2f28a3f089a 0x351439e800b10da 0x26c416282010092) (w 0xc43ec8d97049a 0x2d646d3856b1016 0x2fdc00980150022 0x93633a86388423))) (q (q (w 0x3652108c21106cd 0xddc3f1473d94de 0x1c1400586f50d9e 0xc3c29b8b708fc7) (w 0x1f8c4368af71a1e 0x19d434786070c12 0xb2c69b8af30dfe 0x26c432f8d171822)) (q (w 0x365c5a987db0e7a 0x124013832b07b2 0x365400a80130022 0x1ff41b38ef90422) (w 0x181e00a80110026 0x4439ec3d90ff9 0x8446ca80150026 0x1f8c5a98d968fc7)))) (q (q (q (w 0x6c412f8c708fc7 0x15ac2dc880b1ad6 0xc42b4886d0fb2 0x1240138c831c26) (w 0x4c00a8011006e 0x27ec3f187db06ce 0x365c34887010b6a 0x351419580950dfe)) (q (w 0x36543038d9d1df2 0x1f8c3ed82970422 0x35141958ac91822 0x12401386071b3a) (w 0x365400a80130022 0x308a018cef90422 0x1ea41698d571a1e 0x9c6a2832b0062))) (q (q (w 0x5400980110092 0x365c34889fb0e02 0x36543038d9d0dfe 0x2b22018cef90422) (w 0x2d4400e4607866a 0x5400886ff0062 0x4c008873d0026 0x2fdc1088d95002a)) (q (w 0xc62978ade803b 0x540088b890ff9 0x745f382118026 0x1bec75d473d97ee) (w 0x1f8e36e86d9154e 0x5400980110ffa 0x3be400e8be717ee 0x8a40db8c1090db)))))) (q (q (q (q (q (w 0x1ea4004866f029e 0xcbc6878acf0e6e 0x19d434883cb1a8a 0x21b437e8a150e02) (w 0x4c0088049004e 0x1cf43ed86dd002a 0x3be45fb801d17ce 0x35141978ac2836f)) (q (w 0x745f38ef9014a 0x7b46a2466f8dba 0x19bc0db84310c1e 0x6de00e8be70db2) (w 0x2e5439b86910c19 0x1b6c16782d10012 0x1a3c27b86108cdf 0x6dc56f4611942a))) (q (q (w 0x53c6e88da6836f 0x2a9c23287d90ada 0x7b45fb86db0c1e 0xb2c608801d17ce) (w 0x35140db82d30f52 0x53e00a80110026 0x1cdc1f580e50631 0x91469c814f0012)) (q (w 0x2a9c60887a90d22 0xb2c16982d705aa 0x7b430881b70db6 0x1240138d45065e) (w 0x2fdc00a80130022 0x53e77c801d17ce 0x1cdc2dc8cf50f49 0x1a442da87db1362)))) (q (q (q (w 0x2d4c4fd86750cf6 0x12401386ff0e02 0x2fdc00a80130022 0xfac3088736836f) (w 0x9c6a281ed07d2 0x5400980110092 0x1cf65fb801d17ce 0xd9c2b48573109d)) (q (w 0x1cf438081b70b6a 0x5400880371906 0x6de00e8bf70026 0x745f38f7717ed) (w 0x26469885ba8e7b 0x1c7c18b80090f86 0x2a9c30886db0bde 0x1cf46a2832f03da))) (q (q (w 0x9c37d816f18ba 0x745f38bf70092 0x440a7880b1df2 0x1cf60db8013002a) (w 0x34c43d288110fc9 0x31dc18b80090132 0x9c36d85f10bde 0x3d5c3d245f19016)) (q (w 0x10bc3ec8b6b0fca 0x320c36f8ca508ca 0x285401b8049004e 0x7b430786fd0d22) (w 0x54008880b0106 0x745f38bf70026 0x8340e181c48f4b 0x11a4015803b0416))))) (q (q (q (q (w 0x1b745f68531062e 0x17c430780830f4a 0x1d2c0a7880b07f6 0x19d41a981b70f3a) (w 0x2b443ed8aad1362 0xfac4c281ed065e 0x4c0088049004e 0x285437e8691002a)) (q (w 0x2fdc00e8be70e7a 0x5400887fd1df2 0x168c2dd41c38026 0x10a438f85430f86) (w 0x1b6c652830f02da 0x7b475d83190fc6 0x27ec3488d45065e 0x9c0e186ff0e02))) (q (q (w 0x745f38bf70092 0x440a7880b1df2 0x53e0db8013002a 0x53c3d48eed0ff9) (w 0x3be400a80130022 0x53e5fb801d17ce 0x2f9c5fb82110fb5 0x2cf41b341b7803a)) (q (w 0x54008814f0fee 0xd9a0a7c1b70026 0x1c6423287d90ae2 0x5b434889850ad2) (w 0x184437f860f0b6a 0x297c36d82d7144e 0x7b41ec8df90632 0xdc02480271906)))) (q (q (q (w 0x2fdc00980150022 0x2f9c0a78d950676 0x4c3fe8ef9003a 0x466cb80150022) (w 0xbcc0a3825f187d 0x1934372401385ee 0xe5437340158b56 0x9e3208924803b)) (q (w 0x1a7201bc0db0aa5 0x1262a7855309ca 0x27da0a7c4e50a9d 0xa2438041b78692) (w 0x51c5bc41c38dfa 0x724001882d05e6 0x3a623780e88417 0x2c82108cba902ed))) (q (q (w 0x17a187c57d0086 0x2aa445c436781b6 0xb221cac95b11d6 0x134457c426184c2) (w 0x156434986e50be3 0x1c7c4d487d70cb2 0x27a420f464d930a 0x29ac453473d8e12)) (q (w 0x168c4a547a59182 0xfc421047a9927a 0x149436647c39c02 0x168c49e47d98cc2) (w 0x16c64d84188fb7 0x1ec03c80108833 0x2d6c70a81de80f3 0x1dc03c407b8686))))))) (q (q (q (q (q (q (w 0x229419888f080ef 0x77e10b842480f3 0xdb210bc3f10021 0x1b9c4a447e387e2) (w 0x1fde13881dc8fcb 0x2e5a00fc5c7003d 0x1c2c24345ef8bde 0x1a441f286fe890f)) (q (w 0x202e12183728ffb 0x1ba45be865b1c0d 0xdba408c5590dce 0x34403b484f9c02) (w 0x21b6658800881a3 0xdcc1b6817b07ed 0x26c6174854882f7 0x249c49584791245))) (q (q (w 0xb8c52481f293ef 0xb8e0d78cbd0596 0x118656d865308c1 0x180c65e82e505c5) (w 0x11843958cd70ec6 0x6bc2f285a10b4a 0x2926619836e85c7 0x18ea52fc1830021)) (q (w 0x26a2283c6370a0e 0x1ab2222c719088a 0x6e2561c67d1c12 0xbdc26b84470dba) (w 0x179455986030ff2 0x335a0dcc333039e 0x20b417d82d1071a 0x42579c7f905ee)))) (q (q (q (w 0x32234cc6970d32 0x32607c80fb0132 0x107c212828f0591 0x33e06780768593) (w 0x2d3a590c7090de9 0x2d4649389251e46 0x2d660ce857d0bc5 0xdc25b5c647116d)) (q (w 0x1ba42c68377022a 0x674385842486e3 0x1bc2dc84c896f3 0x13cc11687710f3e) (w 0xa6c14686ce8f3f 0xc160d18304851b 0x23625cacd8f1279 0x1da5cbc907059a))) (q (q (w 0xf4c47c40b38166 0xec42a94ba9921a 0x212c49e43b18de6 0xdbc0bf85689097) (w 0x2542206c123081a 0x22925dac94f0c82 0x171c2ee4bd19896 0xa640fe4bdb832a)) (q (w 0x9bc17f83be8533 0x2c4c6644be782ae 0xf6446c4be980b6 0x2fc44ab4bf7918a) (w 0x1b43494bf1929a 0x4644d54c1180d6 0x26ae1bb88028233 0x17fa61fc28f1c45))))) (q (q (q (q (w 0x14ee36c86e50a76 0x1bda625c2cb11d5 0xc040e086db152e 0x2a5e62588d3076a) (w 0x176a208c5710821 0x1da625c19d0afa 0x271c37f41298252 0x30fc20f4c7192ea)) (q (w 0x39144994c3f884a 0x2fde5fb88c09907 0x2a323afc75f12e9 0x5344054a8d8336) (w 0x133c2a1414d82aa 0x31ba655c52f0b42 0x6142ed4c6f8a5e 0x225c0d888a299eb))) (q (q (w 0x5c09b4d39912a 0x6600c8136802f 0x1da04bc09700ed 0x4cc03b40af815e) (w 0x32e06580768267 0x1da066c0cd00ed 0x49c03b412d825a 0x1de0698076824f)) (q (w 0x2b0a069c2df197d 0x15423041378bca 0x2b0e1928af688c3 0x1112310c3270c41) (w 0x274c30085ff0392 0x1b6436e81a0888b 0xb4405d82f695ef 0xb9e1738d30997f)))) (q (q (q (w 0x1a0c6a0c3db0dfd 0xe2c0e88cb89aaf 0x156479d4cb98ca6 0x2c462d68b109ac3) (w 0x12aa6c7c56b0bb9 0x162c517811d00da 0x2f62036c52f0b1a 0x2c02517c653039a)) (q (w 0x32c26cac4fb04fa 0x375257bc1c915ee 0x365e295807f09fe 0x6da676c5fb19d9) (w 0x1b9a6cec19d0e16 0x179436f89f905ca 0x21d62dc88749b47 0x2cb26d3c3d90c0d))) (q (q (w 0x27926d8c2cb064a 0xb2c6874db58d1e 0x2c1c7824db7864a 0x36e6461890311b6) (w 0xf20c6c1f50319 0x134c2a584850182 0x2e9c3908a4d09b2 0x28fc0e781d10392)) (q (w 0x134e22686d90c06 0x13442228bc3075d 0x20421d7c05509b2 0x1a3c6914445992e) (w 0x744302468f942a 0x6250aca4d091a 0x5a058c0b102f2 0x2272058c0b102f2)))))) (q (q (q (q (q (w 0xcbc65a489d8c8e 0x36ee45e8d239366 0x24d26dfc6471249 0x35844ac4dc38c8e) (w 0x3726323865b10ee 0x2daa6e5c57d1a7d 0x3012691cdbb1a46 0x17d26ddc6470cb6)) (q (w 0x339420f45f585aa 0x33961a28e1501aa 0x25626e7c5a305cd 0x17240084dd18c8e) (w 0xfcc6e14dd38b96 0x1b844c08bdf0ad6 0x17142e380109bab 0x12ac41c8bf29bb3))) (q (q (w 0x163421984f50c3a 0x16a4374813d0b1e 0x4c41b744338096 0xac4200458f87e2) (w 0x2fce2b985dc8c3b 0x376e0ce88330e16 0x4415e8a2d0d9d 0x2c2e185c1130e)) (q (w 0x20cc385863f0dc2 0x10cc6dd4a2d8b6a 0x32242c5816709ea 0x196437e87010386) (w 0x261c219c52f0b46 0x16d43708a2d1302 0x2a3c0db44f59bb6 0x20cc385819d0b6a)))) (q (q (q (w 0x42a516c6e1130e 0xaf402f80110302 0x186402386cf0586 0x1c2c29285270a3e) (w 0x1bf433a85e30af2 0x15e43708987145a 0x6742da84f51b86 0x336431f88330e16)) (q (w 0x20cc38584f51b86 0xddc4f58c008217 0x16e44d984451586 0x20e443b89591302) (w 0x19d46b186470016 0x18fc38086ff13f6 0x42c44e870b160a 0xf2c41986e1130e))) (q (q (w 0x9740a484388303 0x1ba465182f5184e 0x380410d83e3183e 0x261c32c88330a4a) (w 0xddc1658d110dc2 0x177c10dc10b113a 0x288c18e8c011366 0x1b840c084210846)) (q (w 0x60641982c50e16 0x184c6df8dd50bb1 0x1c2c31f86d70016 0x265a21cc833058a) (w 0xfac4d944f58b52 0x1b844c38dd11022 0x70465189b29073 0xb1431f828d0442))))) (q (q (q (q (w 0x204441c87f0851b 0x20cc146800b1302 0x261c6e8868f1ee6 0x26ca146cb050dc2) (w 0xa341cb8dc91b6e 0x3dcc347864710ee 0xe8402080111802 0x10e429285270a3e)) (q (w 0x42c3858dd1160a 0x65441986e1130e 0x2a7c222428d8302 0x28242dc83ef006a) (w 0x147c4c0805f0022 0x358c73b800b0a4a 0x1c045a9867510ee 0x11dc0208f730dfe))) (q (q (w 0x1c2c6e88b050c7e 0xb1437089870216 0x370201ac3cb1066 0xd46df44398a4e) (w 0x6540cd828d0872 0x1c2c31f82c50302 0x2a9c4d940359066 0x1c2c31f86cf0cea)) (q (w 0x2c143708dd11066 0x143c2fe8bca8303 0x1e2c16d8dac851b 0x36ec02584671846) (w 0x1bf437f860b02de 0x7ac14686cd0cea 0x2d5c10681a703da 0xec30c81810542)))) (q (q (q (w 0xfec32c863f08ee 0x42c44e88330e16 0x37443478f7316d6 0x1b846918b05130e) (w 0x17c2b886aa8303 0x3dcc6e4428d8272 0x1b32222cb051ba2 0x1aae4c086750016)) (q (w 0x18fc0b785b90dfe 0x1bf421986aa9023 0x370c14684451022 0x1a3c385863f1a8e) (w 0x1b8458289871ba2 0xd40c08dbf0a4e 0x31943c5428d9066 0x7ac222804b0b52))) (q (q (w 0x183455389811022 0x19d400586fd0dfe 0xa341618c870dae 0x1a3c0c08dbf0a4e) (w 0x261c01a8b6b1ee6 0x3744582863f0dc2 0xd6419870b07f6 0xa3638582c50871)) (q (w 0x300418e821b1365 0x174c1d084210846 0x1c2c31f8e770a4a 0x1bf433a81811066) (w 0x1b844c387010796 0xb1401a85b51b7e 0x6064198dbf0302 0x4402f85091049))))))))) (q (q (q (q (q (q (q (q (w 0x15dc2f18eff0336 0x2c4c084331b86 0x39dc3668c87057a 0x16d44c386fd0cea) (w 0xa340858045006a 0x1c2c0c085270dc2 0x32d45ef863f1066 0x123c20040358dc2)) (q (w 0x1dd41ee81870e02 0x21dc4d48d6116fa 0x3dcc32c88330d46 0xd4350833d1b6a) (w 0x37443708cb5160a 0x2546ba8c048217 0x36d452a8d0f19fa 0x37445828659189a))) (q (q (w 0x32d44d9832b0dba 0x261c01a86a10dc2 0xf7461641818dc2 0x16a461180748437) (w 0x36ec02583930dd2 0x2c146da8f730cb2 0x1a8437089870fbe 0x42a219cdd1006a)) (q (w 0x37445a9833d012a 0x1a8421983dd0cb6 0x1b844c38cb5006a 0x113437185428217) (w 0x3c843b78dc307fe 0x30045ef810b113a 0xf740fa860716a6 0x2c147b9843300c2)))) (q (q (q (w 0x32d401a86a11ba2 0x42e37089870302 0x1a84370832b1365 0xd46264181806a) (w 0x10e60fa861c8867 0x35d44d48dbb0eea 0x20cc3518e83012a 0xd435087df0cb2)) (q (w 0x2c1434784331ba2 0x6060c082011ba2 0x118c2cb86bf092d 0x19d437e860b0b6a) (w 0x260420182a10da2 0x370c2d481450aee 0x18fc1c98bbb0dd2 0xd43508dd1160a))) (q (q (w 0x36fc4198bdf0a4e 0x6043708d230216 0x100433a87e8828b 0x11141ee81f50dfe) (w 0x60469181450d1e 0x3744582863f0dc2 0x2f7c29380350d42 0x42e0858dbf1066)) (q (w 0x260443a87f50889 0x1b84085800b0d1e 0xd43508dd1160a 0x32d437089870217) (w 0x32542ff41458dc2 0x10ce14e8ec28303 0x111647185a311c1 0x17c2ec84e10a9d))))) (q (q (q (q (w 0x142633f8a46891f 0x18364b687ff12cd 0x193230ecbf70dfd 0x2543c2831901ca) (w 0x18745c486110fbe 0x215440b88d917ee 0x7b444688c5063e 0xc7e45388cf1182)) (q (w 0x3aec4668dfb160d 0x23645fb861d17f6 0x2354467831f11ae 0x284a18fc8c1114e) (w 0x3232308c0c70006 0x187643a8b01085a 0x19fe1da8c3f0601 0x42350c1311375))) (q (q (w 0xa542cc859d0a0a 0x33c05946a18d42 0x1aae2238602819f 0x23944ab8bef1321) (w 0x1dbe4e3895e8d7f 0x1fa64a286791285 0x2582059c0cb0165 0x2d5434f47ff94b6)) (q (w 0x20465ca86de8d3f 0x1ed23e1c1950f85 0x154c2a780d7132a 0x205e2d189f28f6b) (w 0x11e43278e450dc9 0x9bc0ab805e904b 0x50c0a380fa84df 0x242158cea9067)))) (q (q (q (w 0x20e638e872b0eaa 0x2d444ec56d0aa5 0x260648d837905ea 0x1b7a4c3c5eb1a99) (w 0x13dc2c54997988a 0x1282278c46909e2 0x22fa4d9c5750016 0x424ddc8f1065e)) (q (w 0x33ac2a442bb8576 0x26a426684d7138f 0x221c42482e69427 0xb9e49e89750b46) (w 0x1b7c40385e910d9 0x6d453b4807859a 0x201c3a9876d023e 0x340c03180610096))) (q (q (w 0xbe2403c2cd0dbe 0x1b7c40380bb0bf2 0xb341c285a31a06 0xbd41928858900f) (w 0xb34403853d10db 0x201e55f887f070a 0x155c21f856d191d 0x201e40388690aa6)) (q (w 0xb3440380b510d9 0x512403c87f070a 0x1ac08f486d8c36 0x2e8c0d48a76945b) (w 0x45c08c4a478b0e 0x201c7a58a1f0456 0x21b468141179082 0x25140d889368233)))))) (q (q (q (q (q (w 0x21b66408f4a8457 0x340c1668a471aa9 0x6d2523c3850dd2 0x59c7a58a1f145a) (w 0x14f405d86df023e 0xe143748d03059a 0x18446ef85a306b2 0x1cbc3aa87450ee2)) (q (w 0xb346098cb10e3a 0x52468184d9100e 0xe1417c83850dd2 0xb3468181450c36) (w 0x210467087c6836b 0x1b7c0da8339016e 0x340c26c8afb100e 0xe1417c86e90292))) (q (q (w 0x304c38e41b5859a 0x340c26c88070e8a 0x23b23e3c3850dd2 0x1f1c06383390646) (w 0x2bec0da853d013e 0xe1417c86e90292 0x3674109409f859a 0x2d9c19288e511ba)) (q (w 0x2d0c35b41b585be 0xbe628f8b2b0daa 0x18fc36686970289 0x1ade28f870b1a06) (w 0x20ac4978b7f181d 0x34e419c8d11017a 0x136440386e1059a 0x340c12e83850dd2)))) (q (q (q (w 0x3dcc5cd46d5813e 0xf9c5bf83e50bf2 0xce405e8c09181e 0x1ba426c8807059a) (w 0x27c681825d070a 0x16a4523872a87cb 0xf9440788970f8f 0x97400586d50a72)) (q (w 0xe1468186e909b2 0x1b56274809f100e 0x73c36982c51175 0x2dfc08b89650d32) (w 0x97400589470b52 0x340c374863f09b2 0x1fc04f8807070a 0x1adc36a884109d2))) (q (q (w 0x29e208bc70b0a3e 0x1db43958ddf0b52 0x1b7c53e8ba316f6 0x7440e485ef0bca) (w 0x22ec309892912ba 0x21040058947103a 0x27c4038385059a 0x1cac0348a4689d3)) (q (w 0x344405e83e51812 0x136440382cd0672 0x340c12e83850dd2 0x201c3e34069813e) (w 0x9741c286e909b2 0x225a1f2c09f1a06 0x1a440783e50016 0x4646ef406989d2))))) (q (q (q (q (w 0x30241f285870002 0x1cbc3b882f50a7a 0x13642fc86df04ba 0x27c1c286e91a06) (w 0x2b14000c2cd100e 0x4661c286e90426 0x2436f8535023d 0x1c7439585f90eaa)) (q (w 0x88469e815b0cb2 0x18fc6b1828d0082 0xb14420870b0382 0x109c6f044e99176) (w 0x47a213c8410012 0x169c21387531a0e 0x13a437580b5098e 0xf8c7a581a9049e))) (q (q (w 0x30449c88ed1632 0x228405e8c9f05ea 0x27c08b80690232 0x109e1c282cd100e) (w 0x242c385e90dbd 0x1bac213872b1812 0x3d2c0d4824f09d2 0x201c4768b1907c6)) (q (w 0x21040348117013e 0xbd40608c9f017a 0x4644508385059a 0x46445088ed0646) (w 0x254c034c09f039e 0xce405e8c08822f 0x27c12e8807059a 0x340c1c286e909b2)))) (q (q (q (w 0x1d143b886110233 0xbd4562871d0e5e 0x201c16685390426 0x1ba426c809f04ba) (w 0x186c2bf8117070a 0x2252109cd03028a 0x287444c43398232 0x27c10985fd0672)) (q (w 0x45c1c280691a06 0x46444b42138afe 0x1b8437484530a72 0x20c41f24339870a) (w 0x1a408b82130672 0xf94688811880d3 0x1a44b5883d113e 0x1a66208385059a))) (q (q (w 0xb3460481491e0d 0x136404f825d100e 0xb7c68183850dd2 0xbbc78341179882) (w 0xf9408b83590002 0x310416682df107a 0x2e9a08bc385013e 0x161c604811f00ce)) (q (w 0x3d2c50f81a90152 0x1b7c5b381b70796 0x1c2c0ce85f90002 0x45c03482cd05be) (w 0x201c38e8755149a 0xe1437484d904ba 0x21b2033c09f1a06 0x2a408f806b02ce))))))) (q (q (q (q (q (q (w 0x1d541668a651bbe 0x201c39787710e3a 0x9741c286e909b2 0x47a054c09f1a06) (w 0x6a41ae836307ce 0x20c41f280a90006 0x1d5403385f90dbe 0x97440382cd0e3a)) (q (w 0xe1437484d9013e 0xf2c0da40679a06 0x19c09f8ac506be 0xe1416686e9022e) (w 0xf2c135406787f6 0xd7c18e870b033a 0x4e409f8ac512a6 0x1b8416682df06a6))) (q (q (w 0x45e620896b070a 0xbd436f853d03a9 0xf8c0e785f90682 0x1d1407783fb059a) (w 0x19c08b871d0efe 0x136412e880700d2 0x27c68183850dd2 0x291c05486de8233)) (q (w 0x1cac42082cd0bf2 0x136404f825d100e 0x6a468183850dd2 0x1ba408b81191e96) (w 0x19c034809f070a 0x6a42c380a880cf 0x1ba404f8f4b143e 0xc6bc4069870a)))) (q (q (q (w 0xf4c41183e50152 0x1d5436f806907ce 0x201c166871d0bf2 0x1ba426c809f04ba) (w 0x1a60338d03070a 0x1ba403489771589 0x2b12033c38500ce 0xe1416f86e91d22)) (q (w 0x34fa034c06712e6 0x29f44ce40a98aee 0x24b44b085e50bde 0x212400586131296) (w 0x25842338a0c822f 0xf8408cc1e31092 0x24b4020822111e2 0xf2c6ce82c50382))) (q (q (w 0x258455a8a5a823f 0xa342bb863f027f 0x30449e8117023e 0x93c6ce88a5193e) (w 0x29dc1e581a90502 0x25bc04f880706be 0x2d40348c4100ce 0x47e1c282cd05ea)) (q (w 0x30449e8577027d 0x184c31f8a4b114a 0x4fe05a82c5051a 0xc4c07283df0231) (w 0x8840f188f11996 0x24b416280ef0082 0x74408b81c1027e 0xe1417a811f0136))))) (q (q (q (q (w 0x31044b780690392 0xb34403809f00ce 0x78c18988f08233 0xd246ce821f0796) (w 0x72408b8119114a 0xb14034880703a2 0xb3417a811f0136 0x27c0e08c4112de)) (q (w 0xb7c7488067070a 0x255a04fc06712e6 0x2f5c000411780ce 0xb7c0348117013e) (w 0x22fa000c06712e6 0x19c4b9800118aa 0x19e09586a08003 0x17a034c9ff00bd))) (q (q (w 0x1964397409f857e 0x45e37486e50726 0x45c2d485a70e5d 0x4661a18a20822f) (w 0x10fc08fc9cb0c09 0x6de1a28b78827f 0xe241c389871979 0x75637389d90a76)) (q (w 0x84e4ba8ead1a35 0x120a127cc67055d 0x1b92135c087011a 0x11542a742ef828a) (w 0x13c60e8b9a8673 0x18c02680650096 0xcbc42c434180c2 0x28da1a0c87f0682)))) (q (q (q (w 0xd437343638b6a 0x10740ca83770d32 0xb1437f83cb1446 0x2cf443b40358e16) (w 0x31ec35988830c82 0x22e43d808b011a 0x221c1c2c9ed0bbd 0x6dc1e58e150a4a)) (q (w 0x22c162870b1b3a 0x21544268861033a 0x216419283310656 0x22e437834110a2) (w 0x12121c3cc7b10f5 0x1c2458f43df889a 0x304669886887cb 0xd0c07d88551866))) (q (q (w 0xb146ce841d109a 0xd0442880870112 0xf9444183870116 0xdbc42c83d910c2) (w 0xf9463d8882884f 0x2184213870b10f6 0x323a213c85907b2 0x193c2fe887b051a)) (q (w 0x215431f82cb05e6 0x109c1bb839f0dce 0xd0442883e51106 0x21641ec88610116) (w 0x17a213c88710de 0x22c7414127824e 0x21541cf862888cf 0x120c30483130596)))))) (q (q (q (q (q (w 0x2d45cd88870dfe 0x12c046804d01f6 0x18c030804f0112 0xd04428808700ca) (w 0xe1a043c8590116 0x220c043884d1b3a 0x2144233886107ca 0x21e43788650682)) (q (w 0x279c33a87eb10f5 0xd0442886ff10de 0x22c4438491010e 0x194025804f1736) (w 0x109c0308063009a 0x2261a48d5c810f 0x1252046c46710c1 0x171428f8e77090e))) (q (q (w 0x2d4c43b869910de 0x2e6c635887b058a 0x184027804b009a 0xd04428806500c6) (w 0xfc4008846710c2 0x119c430888707de 0x9aa043c0870796 0x22c4c88b630c12)) (q (w 0x2e6c443885907c6 0x134032804b009e 0x21ba045c06100c6 0x21444c886750fd6) (w 0x2164635887b0682 0x13c5cd808b10ca 0x18c02680650096 0x234043885d00c2)))) (q (q (q (w 0x21c42e885907c6 0xb14044404b910e 0x13e57786e6809b 0xfa025c04b10fd) (w 0x2dba030c04b18a6 0x184c6b140638b56 0x21e3838b7280cb 0x17a044c07d02f5)) (q (w 0x8ec0968123096a 0x6c447c408b8486 0x284a046c8f7120a 0x3ee02587510a5e) (w 0x16442158a450955 0x14c0a3813d0a92 0x14bc4c2876b01f6 0x35ac0d8825f0b46))) (q (q (w 0x3ee02585b70b72 0x10ac3b586470955 0x9ae16a8bac825b 0xb6016802f1419) (w 0xbe4d782430789 0x20d20c9c5c70325 0x3624699402d805a 0x6746e543419abe)) (q (w 0x31fc1e2c8b3070f 0xed445e83770dce 0xf1445c44278066 0xcc45a88bf08f2) (w 0x22e456988b6878b 0xecc0e0866b1006 0x109c1e288bd0602 0x19fa1e2c033068a))))) (q (q (q (q (w 0xcc1a287091a7e 0x38545974427833a 0x2d642e285210022 0x6741a285dd0326) (w 0x109413682c88327 0x121e2be8b8e88cf 0x60c6a284ff0bc5 0x30fc164841f1d92)) (q (w 0x14842f1446788ce 0x67401984671c2a 0x121c19783450afa 0x107a233c3c50d46) (w 0x34fc4754487951e 0xcbc2be819d08ce 0x109c6104467878a 0x119c38584918afa))) (q (q (w 0xcbc47283c5065e 0x76406543c5878a 0x109e2be842688cf 0x15f40ce8d3f0921) (w 0xa2c20d449191ca 0x106a274c3ef06da 0x161e1e586fb1762 0xd741b2813d1815)) (q (w 0x24f43c7896e8bfb 0x200a308c94b12ea 0x982314c3b50766 0x2c1430042618516) (w 0xed418081c10517 0x2b741a286290c7e 0x10fc7a08e8c8cff 0x1ade1cf8aae8d43)))) (q (q (q (w 0xd1435b8f0f12ad 0x374c2da867f0e1a 0x1b5633f86c48d6f 0x15a40058101093d) (w 0x8f409941018aea 0x441f7829506da 0x1bae1cf846f08e2 0x387409981050935)) (q (w 0x8cc120823d171a 0xd141f7829506da 0x40211ec39f0066 0x4066e980110a3a) (w 0x8f60c886eb047a 0x15d42b480fd0605 0x12741e18eee81fb 0x38541818575020a))) (q (q (w 0xc0a24dc219068a 0x41427286d7082a 0x126c291849f092e 0x15d41a28101057a) (w 0x406005823d0322 0x158440c80730b31 0x8f40cb8033068a 0xc02039c1910016)) (q (w 0x385420ac05f03b2 0x1b4469a8d5a8937 0x148c4d984e504ea 0x414065882f0936) (w 0x11c400882bd00e6 0x8f4080846308de 0x65c0c886d50016 0x1ce2488033068a)))))))) (q (q (q (q (q (q (w 0x2c641b282510c45 0x29405087710dbe 0x343c27d8b7100de 0x2b3c1f18b8519fa) (w 0x12c01682d31322 0x23f453588aa8203 0x13ec0018b70847b 0x2b3c1f181011a1e)) (q (w 0x20bc11e82d31322 0x3bba11ec04b005a 0x8f4231849709ba 0x148c005857501de) (w 0x369426e859c86cb 0x118c11e449b80b6 0x43424d8497093f 0xcc1a280ef06ca))) (q (q (w 0x2c2ba8491078a 0x399424b43658a46 0x163c27486eb1ba6 0x2c2918365073e) (w 0xd9602e8575068a 0x126e02d8f130ad1 0x13ee065812f0219 0xb241cf849f0935)) (q (w 0x1741b2870d0d6e 0xf14019834501de 0x1cc33f85750922 0x8f42c786ea8593) (w 0xf1401980ef08c6 0x14746d043658922 0x163c2748dd30022 0x356c08089568937)))) (q (q (q (w 0xaf436384248b1f 0x9d6296801104ea 0x147628e85010e4d 0x14b607585cb0ad1) (w 0x126c2c7851d04e9 0x6c0d2845f092e 0xf14019834501de 0xd9429682190922)) (q (w 0x19fc03982c91c2a 0x172425c42758aea 0x38541a28d4a88bf 0x387c02f449b8a5a) (w 0x106c1e5897e8973 0x126c2da86b7057a 0x13ec22f801109d2 0x15d41b2852d04ea))) (q (q (w 0xd1403982c91c2a 0x1c3424340738016 0x1b2c20d427592ae 0xb9c4a542c9883e) (w 0x9d416483cb0e02 0xd1407785b505cf 0x18dc1698d5a88bf 0xdcc1e586bb062a)) (q (w 0x2c430b841b084a 0x354131827104d2 0x38418183011c36 0xcc1a2845f0ad2) (w 0x8642ba8491078a 0x1c3222fc0730cfe 0x106c2128ec90d82 0x4402f82b703b2))))) (q (q (q (q (w 0x44408980eb01aa 0x11bc238848b09f6 0x19fc2ba834508be 0x8cc0fd829e856f) (w 0x11c411e80110782 0x204214fc6bb08c6 0x356a1e0c2d3159e 0x18e458283c106da)) (q (w 0x1734282830104c6 0x1aec14f80fd0b6a 0xd1407786c10816 0x1cc0c884910066) (w 0xa7e16183c50432 0x3f4180827108b9 0xfbc24f43c188e2 0xf042e6801101fa))) (q (q (w 0x3bc161829f083a 0x12441e28033068a 0xcc30b819100e6 0xa7e15b819700be) (w 0x105215bcccf03b9 0x1c321e0c10d01aa 0xfbc20f841b057a 0x8f41e080eb0022)) (q (w 0xf061a280ef09f6 0x17c18184670601 0x11bc23883c1032e 0xf14019834508c6) (w 0x65e33f85750922 0xf0c1fc8eb71cc5 0x127420d8373087e 0x98c13882690162)))) (q (q (q (w 0x386c06a80ff0382 0x15a407583030602 0x8642ba834501fa 0xf060cb8073053e) (w 0x106c205c37310f1 0x16413482630162 0xadc1a2830900e6 0x13fc07f84970612)) (q (w 0xd1407585cd16c2 0xa7c10c85750066 0x2c61e0819700e6 0x60c00c840b0b99) (w 0x98c0ec841b09f6 0x354180805f04d2 0x15d41a280b1021a 0xc0a058c3c100e6))) (q (q (w 0x6442e68b61020a 0xd1414f83c10162 0x15a2058c0730aea 0x3bc07587e3093e) (w 0x198471440d58aea 0x3fc6cd86170592 0x163c11e84630ad2 0x3f20cbc57501de)) (q (w 0xdcc0cb823d08c6 0xd1407780d5002e 0x86424883c50066 0x6c058805b00e6) (w 0xd1418181bb034a 0x644075810c81ab 0x139426e8f3081fb 0x148c13a410d887e)))))) (q (q (q (q (w 0x41624e8497020a 0x185c17385231a15 0x15d4077810d020a 0x3546f385610b6a) (w 0x1cc01983450376 0x70405882190cfe 0x2c402e803303ba 0xc2058c3450602)) (q (w 0x252449d895f05a6 0xddc22986e9011a 0x19fc03980b1073e 0x25d2018c2190922) (w 0x25b4482895f1756 0xb4c1ab8eba80e7 0x25845ca87a90b1a 0x3c3c45f894b120e))) (q (q (w 0x1ea45d58c828163 0x1cc374822b011a 0x2c42da8c4a811b 0x109c0398033011a) (w 0x1ce24882190062 0x2362ba85d10325 0x224c11e8d691709 0x3bc039808d0c22)) (q (w 0x15d424883c50066 0x1ce01884270432 0x1c0400882410e2d 0x16d42e385c51da2) (w 0x12e4684836c811b 0x3b443808b370796 0xe52058c39f068a 0x3ea06ac5870df6)))) (q (q (q (w 0x22e44a2895b1eee 0x1bfc3b78825005a 0x312c28780b101aa 0xcc3088687011a) (w 0xe7c1a9819d0432 0x109c1a2838700e6 0x9841b840b18062 0x252c4ba8b950f52)) (q (w 0x441f7808d0836 0x7c2ed85b50b8a 0x15d401980b10a42 0x1cc1cf819d0432) (w 0xc42138345070e 0x3fc79f849c803f 0x38541b28f570606 0x7c2df800b0abe))) (q (w 0xc40ce85750432 0x924481400b868a 0xc61b38de0803f 0x2a2449d8a9b17b9) (w 0x2361cf87e280e7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389091381),(4,1787965338231652358),(5,905329640121507961),(6,292766964886396967),(7,270246767524896803),(8,13825851550),(9,20605244905499224986651398806052306960),(10,68726658080845),(11,981874339568910491),(12,981891931754954907),(14,68726724927533),(15,12483231795),(16,25692219556204164505796614),(17,101553901260615070033190937),(18,62129655570479),(19,1053952271551668296),(20,145140366901257),(21,1252017190694215698),(22,7),(23,76171108344352201986302108),(24,8301994212053134778540),(25,905329640121639065),(26,40047841426047218558893104221213663342),(27,118761551470749),(30,145138219417609),(31,145140367032329),(32,13423018121),(34,11275534473),(35,13423149193),(36,1067471873238204571),(37,17),(38,8892235973167320187033),(39,633883637278885666319550496876),(43,1842014031989407760),(47,13691617436),(48,2804229382568962916361),(49,68725181661261),(50,77380144857966262361792681),(51,120409141239965),(52,972894630990676124),(54,30146615845181663144001649294737274715635636731925),(55,14942214005766452543494),(56,1139541013624791229),(57,9298212972024073904164),(58,128655746392158),(59,959373385405841557),(60,83571340419129),(61,959378883769442473),(65,53881774465043),(66,38388006967739693316308998),(67,139104396075201),(68,864794495098896543),(69,8670884048183659585691),(70,869297544567799967),(71,270246767659229204),(72,4611978783193183985684),(73,7859195713916340969522),(74,562985691710423069),(75,13020446739),(79,918840438735315100),(84,8892344070555641061536),(86,64079857656638373778096279),(87,106663500800149),(89,7158151941202637955222),(94,4611938249146934468633),(100,683368291194011359987143745544),(101,873797844385079445),(102,959373384130699413),(103,7158151941202839290006),(104,959373384130732181),(105,58034637992479510613082132),(108,70125113998057620156784793),(110,954852741670437013),(111,116558635663509),(115,76471679385087349751193620),(116,574468258713343456373684510871),(118,86871620378773),(120,382851053202726932),(121,12396716462477425541128),(126,7969862735736350122132),(128,4685738737890257813528),(129,1071986469458518211),(132,61662338072320388378099860),(133,1053912140182659181),(139,14942425699690299621392),(140,869297544567791780),(143,846776245680963652),(147,7527145383217088184475),(148,986394981894955163),(150,118781573954090989240541253),(151,106663500783767),(153,986394983572717723),(154,6166129846188831387078019269328925),(155,62129655570511),(159,887312492832915564),(162,15704498285),(166,1058448727709327517),(167,130306625151181),(168,112162871017627),(169,3136320327037581959197),(172,554655173086694864564186710164),(178,2089281327771924939103032911912976),(184,1139541563380555949),(185,954869236425367636),(187,77379554463061318086918296),(189,864794495098929322),(192,118761550872674),(196,3136239257294674796552),(197,1297054836638056472),(198,1297106515966304284),(207,864779649745649816),(208,3615944675205281366052),(209,1062978718233215141),(216,68725584339004),(217,8389410861),(218,8892186393981953187893),(219,72846082535912671397937305),(220,255041340164770590403005120518),(225,8523595823),(226,277322145214811609954594832390),(234,2535568626637920589008027257208848),(238,94569275629730),(239,633895727164397243246023319712),(240,130304208838818),(249,10846928735012546469922),(250,8523096095),(251,10847144912193109418018),(253,11275657378),(254,11678318759),(255,11678310562),(259,32644133436415625268699177),(261,1703910590519628748094148406607888),(264,77379554463061318086885525),(265,138554169589830),(266,72846082535912671397879968),(267,927847638929727662),(268,117111478722713),(269,571992890830946335),(273,8560118005452407849096),(280,49515893021059882311932294552961187875),(287,1058459173606678686),(290,959372836052836505),(291,1053937981793280162),(294,1062978718233084015),(295,91883048272648485057429544),(297,14462675234789779685392),(307,1067459227311104173),(309,1787965339641208838),(311,112162870960277),(315,1182062007975449688065839053446145451065827346),(317,571987942156083236),(319,1342104577746755623),(325,15704358948),(326,8892393616748611903657),(328,1134976933408153694),(329,1400999),(330,103366643802266),(331,8892389092256921264297),(332,12819169447),(337,918840439607877802),(338,2292105426830756147329336514576390),(343,11215908654132681343016),(344,11216124826914795126824),(345,11216124835161333678124),(346,11216124835161333661736),(349,633887567320965733768578203806),(352,72846340749793457857699976),(355,1053912139846656059),(364,12212032834112997130280),(366,118779101842672837326028818),(369,10323081994847210336873698575403429529769075671046),(375,15704498268),(380,77380144830938617686130848),(382,123157786034227),(386,71335294236807156456661140),(390,441397847687356455),(391,8892344063958369771673),(399,864790095777169460),(400,810713907450011689),(412,118761551634627),(416,9334908288042718789780),(421,7859177769894965215396),(428,68725181423645),(429,8265006138408942518298),(433,8892344063958034096223),(436,869295895300382889),(437,105564391546937),(442,102815746965567),(445,534942657727371862119263550773166782775302),(446,14499483151245609754640),(450,9445746390015396536382),(451,1085491218744877209),(464,72846082585455016682102953),(468,112162871140533),(471,15453837377298927631209355643476639750),(472,1153060609002766549),(473,106115020071065),(481,14228742341),(483,1080969472208920640),(484,1053947878404251742),(486,572019282264203305),(495,46734613487624),(498,139103321989307),(502,441390150434840597),(505,68725584339017),(506,9335110950575706284185),(514,12885884991),(518,7969885255935389327517),(520,123708951306390),(524,1139510222869733529),(534,117572721930475793989894150),(537,131405465510039),(540,50513239983164683064630920903896924191),(541,13624737991),(544,69825901084719),(546,981901275388682294),(548,562996688169050185),(557,112163609419970),(560,34156213151704993535066128),(564,1468216364308684866),(565,1468229558850879559),(566,1468229558850871362),(570,113263121064130),(572,69827377897575),(582,1747458785141817360),(583,77379554490087315307069596),(585,14294753301),(586,132507057873052),(598,4464404833902310891568),(599,72846451614928575923609761),(601,1008911881727893526),(605,932356736383549611),(609,128656686538949),(610,1139522868662984858),(612,1486240109874995269),(617,25692736155119017483436038),(629,123709353795741),(632,98530848909374491195924546),(634,68725584076829),(641,14462675240287337824262),(643,129758144356522),(644,118478899786350502980222982),(648,9445818456959444689056),(650,1513254010252525640),(651,1513271052884099148),(652,309512817882496078517710839824),(660,1071985916615434396),(661,1080978823360118984),(669,68726725189715),(671,1058449279075852442),(682,117571651902203390482202630),(684,8389451853),(690,105561639927871),(691,534850852614991881575043637396),(704,864723567806701606),(717,15704358980),(728,140754468823227),(743,46734747664413),(746,596759038692803510105420464289),(759,56630956286002),(760,4169450600550573285417),(761,58829979541554),(762,58829375463459),(766,85232590976020240381853719),(771,314474553374754380887995056134),(774,9298240005711567224874),(782,963155737906811713424965369862),(784,1260098282616694651631033776215909552011476998),(788,1139539911294492825),(790,71637525696214962529476771),(791,9298113881829974696000),(793,12027741046407094935587),(802,508967238213574701),(806,1393947677892929976069089654157880271636135942),(811,68727060570157),(819,139103993028781),(821,16980517057),(822,138554573168874),(823,21103583714413310964529145850689093638),(825,9298240007917838893258),(827,128651317092463),(835,138554572963924),(836,58830784684073),(837,68725181620297),(839,69825901379663),(844,132507192090782),(845,981890280406597695),(846,112161730027669),(847,1080995316034207907),(848,131957100421182),(853,53881774563364),(858,117111613096084),(860,1139541563380416668),(863,131957100642363),(865,3136315825087020687397),(866,16913400032),(868,61662338058802992224895112),(886,1080993668713373901),(892,140754468831293),(897,139104396075233),(904,1053912139846967337),(906,1751936541212688390),(908,1769950939722170374),(909,1080956278068961333),(910,1805985234970443792),(911,15089787958356128956422),(914,3252489),(916,499930348655099951),(917,1783467236833591312),(918,14794640053176776130566),(919,1823999633479925776),(920,508966138702258250),(921,1062978718233223341),(922,815247751231381667),(923,14610172612439680614406),(924,3186967),(925,3186987),(926,76472860044298904206246048),(927,14314907603774008893458),(928,3219733),(929,3252501),(931,2535489386385262585726113167949840),(933,3252503),(935,3186971),(936,3219739),(941,14314907612571175788578),(942,3219749),(943,138551351017535),(944,2679077),(945,3252519),(947,3350823),(948,3219755),(949,3219787),(951,138554572243055),(955,3800358079344857653273),(957,3219805),(958,12080406580),(961,3219773),(962,4611978786491785912361),(963,4685896383120481574938),(964,846776247090708633),(965,1582186424452580546205703156662278),(966,12886425663),(967,68727060783189),(968,267420438916577909089035952156),(969,3252549),(970,61028600242249),(972,3187015),(974,3252551),(975,172879228499638258845803380607088704225286),(977,3187019),(978,810740298816208948),(980,981901275456053341),(986,76473229033234569377570969),(989,3187039),(990,1058448727910678691),(992,6577430605),(993,77379554409009875885883551),(996,1080947481573720121),(999,3187055),(1000,8301940156211544694937),(1001,102266661781586),(1004,77380144857965714686615757),(1005,954832398624464987),(1006,37480131907816965250711568),(1007,69825901109295),(1008,2988723862498156535877),(1009,869298094726267039),(1010,1135026960113287228),(1011,4899495972),(1012,8855491117548680634458),(1013,8892402623947866644649),(1014,1135017065582338117),(1015,864790092622643257),(1016,69825095778335),(1017,68725584134173),(1018,68725584175133),(1019,130303403532450),(1020,292764765661798420),(1021,8389140525),(1022,69825901060143),(1023,8456601668),(1024,128657088438356),(1025,139103993036956),(1026,59379332751380),(1028,70124486750212318741995656),(1029,1058449279075770522),(1030,59380540481577),(1033,29622114057795082190757924),(1034,131954281152575),(1035,562999986905161787),(1037,314460346836157933512206549008),(1039,128656283131976),(1040,1076465876675813546),(1043,1139542662154027196),(1044,1157557611157856458),(1046,30789882634260),(1047,11275321414),(1049,274750365541539848),(1051,7248633924),(1052,8404649210184470338681777376040374102680225841158),(1053,105565599555678),(1055,8389484612),(1057,128651317190724),(1058,105565599555694),(1059,12483084382),(1061,116560715481151),(1063,918840439607877786),(1065,128651384201310),(1067,8389238844),(1069,508967238213574697),(1071,62129655504975),(1073,9298059783108572102676),(1075,69826572116015),(1077,828761844487045181),(1080,101167217483883),(1081,59380809244745),(1082,69825095802911),(1084,13893099706),(1086,11216124833512066236456),(1088,4464404833902042333206),(1090,490928097269751840),(1092,878300893853974677),(1093,92369178271801),(1097,138554572750906),(1102,14295834772),(1212,12886376505),(1213,92367097438265),(1214,954829647093637161),(1216,527423212342124842519923957810),(1217,1071986469458452675),(1218,14462598659850004201478),(1219,5503410211),(1220,255039224581488759049782706192),(1221,123159531028549),(1222,68726725025845),(1223,68727060570165),(1224,69826370822199),(1225,869299194237984922),(1226,139104127639708),(1227,8456388658),(1228,11073847394),(1229,210470662604424519479910858758),(1231,116561655349317),(1232,131955422748872),(1233,382836208453361689),(1234,128657893761062),(1235,954832947575119956),(1236,1769956437951479824),(1237,139103992774717),(1238,1062978718233223331),(1240,27808430166961558038929445),(1242,3800308533151081578537),(1243,869298094726176922),(1244,16108085407),(1245,92367433441337),(1246,1008905282778734613),(1247,972894624077348885),(1248,140754468577483),(1249,60480320782378),(1250,4685981961960171184183),(1251,5719867316703198281584906588340252),(1252,68726859587658),(1254,62129789820970),(1255,1071985917487964323),(1256,1747441190875791432),(1257,216060678782982),(1258,53882177364018),(1259,8892380105951139266720),(1260,7248601124),(1261,53881774612516),(1262,12819161250),(1263,12175328522440708546626),(1264,8855392028460267176034),(1265,6912770084),(1266,495452590436900937),(1267,69826572509246),(1268,139101912703165),(1269,77380144655277889508679840),(1271,118761551667395),(1272,58035080926035603012550708),(1273,68725651284027),(1274,1053941276435390516),(1275,1135039060915511368),(1276,68727060881444),(1277,8523472958),(1278,122608432963758),(1279,118761551667401),(1280,139104396091548),(1281,38388006751547119590572038),(1282,8523489359),(1283,1080994218401947820),(1284,113262516822174),(1285,69826572509222),(1286,6912786470),(1287,7382818886),(1288,69826572509254),(1290,117269973809090646937665552),(1291,130305551278274),(1292,252231819259576340),(1293,8389533788),(1297,77380144655278989020307616),(1298,8389533756),(1299,69825297129527),(1300,118760544583775),(1301,69826370871351),(1303,508953492036362281),(1304,1153054010859258063),(1305,50583239729188),(1306,1139516820946329748),(1307,8892344075503443386521),(1308,68010047216050380687458440),(1309,9445746397715736567965),(1310,2576143350272859703850055873200134),(1311,59380205264969),(1312,139100771754093),(1313,68725651284021),(1316,7010609527555993305237),(1317,70125113998057619821199513),(1318,1747438439814627344),(1319,62129588314185),(1320,62129588052009),(1321,3136239257296285614109),(1322,572015983460884535),(1323,817073675336435017756311044138),(1324,292768064330965014),(1325,7248601156),(1326,7584178244),(1327,122609372487854),(1328,828761848245362796),(1329,959372836119945369),(1330,8389484604),(1331,7181344845),(1332,1866192156314731762236830576148486),(1334,16980082797),(1335,572019281995767863),(1336,1139543212715417788),(1337,1486237360290619461),(1338,139104396083425),(1341,1080933733517140009),(1342,68726054035529),(1343,69826169856038),(1344,292766415130648598),(1345,69826169856070),(1346,7248633892),(1347,69826572542046),(1348,8389484580),(1349,16980475965),(1350,633897843965299301351253614749),(1351,12818833502),(1352,131404995027042),(1353,50583239802953),(1354,508967238280683561),(1355,9335133471322823065651),(1356,252230719546662932),(1357,138554169589859),(1358,270246767524913172),(1359,8633913994991197044797),(1360,53881573138485),(1361,292768064599400474),(1362,60480052191267),(1363,495452590436704297),(1364,60480052191273),(1365,3136198723250170396697),(1366,69826572509278),(1367,9445602263834016809135),(1368,77380144655277889911382176),(1369,59380540547113),(1371,65289853013548929068187684),(1372,21104029944759379477345930307319234566),(1373,292766964819337252),(1374,14462819345029113585670),(1376,4612172451722599923777),(1379,131957099364406),(1380,314474551308705530535108280326),(1381,13221331042),(1382,1135006073419169829),(1383,69825297080375),(1384,69826169856094),(1385,7584178212),(1386,69826370871355),(1387,24483441382610166218039332),(1388,869297544567824553),(1389,62129319616557),(1390,139104060186805),(1391,6912884786),(1392,122609439637699),(1393,1058450378654703779),(1394,508967238280912973),(1395,46734613487686),(1396,50583239729172),(1397,414377900465627165),(1398,8855004677660023103561),(1400,68727060938832),(1401,1724175671682924211298004799455238),(1402,68725651283997),(1403,46733002711075),(1404,508966136890007593),(1406,131949852074093),(1407,123158188253278),(1408,14351918195407746891782),(1409,53881573171253),(1410,1917027),(1411,12483723315),(1412,188186834760201105790816354310),(1413,292766415130648614),(1414,59380540809289),(1415,4464485897595689050132),(1416,562996688168656921),(1417,131957302050973),(1418,596759038692803501859083255964),(1419,105561639993403),(1420,571990141984759834),(1421,11953976594708134690852),(1422,7382818854),(1423,140754468479163),(1424,1139540463197888700),(1425,1058459725174702275),(1426,12684599404),(1427,1135039056016367670),(1428,1085498367852232860),(1430,562980743304069149),(1432,60755311598650549368701076),(1433,562980743303954461),(1434,1053958868621434964),(1436,1139539911093215405),(1437,8670888555083097137327),(1438,139103993340097),(1439,188186230592479744849797677072),(1440,8892402629444485013660),(1442,77378373745326615895974041),(1443,64469099436978589936927293945808093200),(1444,139104395731131),(1445,9335137999114458538165),(1446,131400162877499),(1447,69826572542014),(1448,72544183153929737626181704),(1449,69826169856062),(1451,4464440855001540362265),(1452,9445746390018148540569),(1453,959372835851509917),(1454,92362601046053),(1455,1071985916682657955),(1457,279255616248537126),(1458,92367097372725),(1459,98967321780281),(1460,864790095776915513),(1462,14227890260),(1464,151098332143503642042877495923767377002502),(1465,140754468823233),(1466,58830784667689),(1467,7181320242),(1468,72846082535912671599263897),(1469,1845887460767726324000140757696518),(1470,8523669551),(1472,1085491220154228929),(1473,9445818463007428960337),(1474,571989592027619350),(1475,508967236401635369),(1476,572015983460802601),(1477,292763116193030185),(1479,9445746397715736567961),(1480,14295793817),(1481,2398342472750139326484),(1483,102266662010931),(1484,140754467790909),(1485,30830486434547406045691932),(1486,69825297129531),(1487,307042983687591149205452980240),(1488,7248076835),(1489,1787979085415464966),(1490,69826572542026),(1491,1751946989861617670),(1492,8043645209528924586047),(1493,572019281995718711),(1495,544967994061987881),(1497,131956428759151),(1498,131957100642413),(1499,50033483989069),(1500,69826169520175),(1501,68725181521949),(1502,12175328524639866028107),(1503,128657827389637),(1504,571991791252185129),(1505,59378191736873),(1506,131957099700278),(1507,68726054101069),(1508,172884213307468836678417829557311459426310),(1509,360328106927792153),(1510,2693476862731758125081),(1511,1080992565509857332),(1512,138554572472344),(1513,382838407678042141),(1514,1071986469458256035),(1515,864790092958343225),(1516,59379332751396),(1517,1153045214162067615),(1520,499930348118155300),(1521,69826572148783),(1522,46734747705364),(1523,864795044787560597),(1524,1139542662825025693),(1525,1135009369202589759),(1526,1769961388371099654),(1527,131957100642415),(1528,15705309295),(1529,1153045214564450457),(1530,1134975281523138596),(1531,105565196378164),(1532,1080992565509873716),(1533,1080962875139153972),(1534,128657893859388),(1535,544968544220520489),(1537,128651384258671),(1539,765704306636906655),(1540,28110846098317549125206032),(1542,1080980467325198420),(1544,13503521126143666995231),(1545,8389042221),(1546,8389091373),(1547,68726389317673),(1548,138554572701748),(1549,562984042241605677),(1552,16913399862),(1553,28715308981086772334297094),(1554,123157785600094),(1556,1468229558850871315),(1557,8855491103255029588023),(1559,981854545339342938),(1560,69827042353263),(1561,98966449619093),(1562,14295441556),(1563,1053941280126369860),(1564,307032101584111000490510352400),(1565,1080969472209035328),(1566,1053947873505157184),(1567,633897842784581568847011946656),(1569,563012083210625065),(1571,1252017190694215701),(1572,14295834820),(1573,8302034746649274228889),(1575,50583642480708),(1576,123157383282747),(1578,563016477834649641),(1579,495455339820146730),(1580,13624737989),(1581,118761551651016),(1582,60480052076579),(1583,499930348118155272),(1584,8633977015148269445156),(1585,69826572410959),(1587,69826572066863),(1588,846779545894019226),(1590,572009384780570632),(1591,50033483948105),(1592,1135039055815041086),(1593,62129789821008),(1594,508953492304863273),(1595,1085498367852109997),(1596,752701396169895883961522225160),(1598,139104395993276),(1601,1135026967092707421),(1602,1080992567658086526),(1603,77380144857966262831554733),(1605,8892344072205176938656),(1608,8855274886488088051750),(1609,481941791085076530),(1611,69825901322319),(1612,38386715465946211694018566),(1613,139101912670389),(1614,14295867593),(1616,252231819058339862),(1617,544968543952085028),(1618,14647097636781285597190),(1619,10403119255),(1620,869297544567750809),(1621,50033483980877),(1622,235231579674516340720154148880),(1623,15101239492),(1624,5503361059),(1625,1468216364308684869),(1626,138554169557101),(1627,445889352217042980),(1628,508942495779299373),(1629,1008911882129965094),(1630,188182603630526434778720469008),(1631,382836758209134611),(1632,1067456478330593434),(1633,382851052867067929),(1634,9297969753449839820898),(1635,103366643630143),(1636,139104060276917),(1638,99516809379901),(1640,7181082669),(1641,15101239444),(1642,9445818463005819003055),(1643,210470662272369615354256818182),(1644,9445746397715535241369),(1645,50583239802947),(1646,122060287819799),(1647,4169256925423215099940),(1648,213861655527430),(1649,210474893807931214330339803142),(1650,5192801996408205302106557800194184),(1651,59380205002793),(1652,68726657818665),(1653,698225990808482368784529850389),(1654,29924345512703687286759474),(1655,68724644552745),(1656,445903097857089556),(1657,382851051658977300),(1658,1013431976446263329),(1659,563000536661114930),(1660,1085497268340482223),(1661,69823149367319),(1662,571987942693027887),(1663,292764765661839405),(1664,1139522868058890388),(1666,139103321989308),(1667,4685725226541284319257),(1670,292768064398032925),(1671,571987942693027871),(1672,4464494904794943995929),(1673,98966248038457),(1674,869299194237984938),(1675,139104395993269),(1676,68727060471853),(1677,138546787500102),(1678,188186231035255650212670308368),(1679,8855337936885958590549),(1680,14647174186978827886626),(1682,1053965470187978865),(1683,68727060734029),(1684,8389304397),(1685,7084387492797782573120),(1686,292768064398008357),(1687,2398355983549021437997),(1688,68725584338964),(1689,1139513522209980564),(1691,292768064330965030),(1693,490946789235949621),(1694,131405465313438),(1696,69826370871343),(1697,76473450484245892672528553),(1699,9445818456959444754633),(1700,140754468823221),(1702,53881573171235),(1703,116561655300165),(1704,1139513522208940053),(1705,5132043901395920478018744649162834),(1707,69826572197935),(1708,954870333856481429),(1711,1139515171880214698),(1712,2576175535806301234237103791013894),(1714,118761551470745),(1715,62129319632943),(1717,68726725238869),(1718,846776247090618389),(1719,1071986469458370723),(1720,68726725238861),(1721,1080962874736508985),(1722,490928097672495149),(1723,864793391425962076),(1725,56826302738908812119932965),(1726,37783101313549465610100777),(1727,58034637956473803808112672),(1728,139104060137653),(1729,684613118420525111),(1730,59380205002797),(1731,68726725025851),(1732,11476992165),(1733,571992890495377446),(1734,252231819058225183),(1735,1153045214564884640),(1736,810737553594581141),(1737,571989592027619366),(1738,117572131562575955409108998),(1739,42540164200560491718161754047944786069),(1740,4612167949770561814534),(1742,8892344059559786389657),(1743,544964694386090003),(1745,4612194984565821554741),(1747,314474553374754377039704358918),(1748,123153422950441),(1749,172882053737965714429857608114666477846534),(1751,1004412131129745566),(1752,563016477566214173),(1753,10404224894390134603803),(1754,572013784102199369),(1755,572023676820955167),(1756,837768490764419092),(1758,571989591960371222),(1762,4612194960923569881133),(1763,60755311630180695435149465),(1766,1053941277374930996),(1767,4612095892724333543430),(1771,8892398120349648748704),(1772,15101321390),(1775,737844302162181460226912567322),(1776,1013427027838517396),(1778,2367765),(1781,1053947874444656703),(1783,103915929772194),(1784,9335137999664885350570),(1785,463901551501918253),(1786,255041340828965974745089818640),(1787,269893900516243570783747801104),(1788,571992890495279139),(1789,139104395993275),(1790,954855486892179495),(1791,139101912670395),(1792,112163139592379),(1793,557140121031340029752542199960),(1797,77379554359467530467483801),(1798,846777897163497635),(1799,105561236906009),(1800,105563317805113),(1801,1058467972921122988),(1802,112163139592373),(1817,7084094699996185042998),(1818,6936804533563641110676),(1819,14295670937),(1822,9445746394416463519904),(1824,8456618022),(1825,1135019818724311220),(1827,105565935427742),(1832,28110846098320297904275472),(1833,1080992565509521460),(1834,1135039063197188164),(1836,3800308533151081603113),(1837,139104060276923),(1838,131957099724838),(1839,7181205540),(1843,1139542662959595707),(1845,8855491096660711178348),(1846,1053947874444312638),(1851,72846562344933714600403120),(1862,131957099839556),(1863,138554573144173),(1864,98964503207993),(1867,16913399928),(1868,131957099831356),(1869,102265185853589),(1870,1080992565912174650),(1878,1135035757481656431),(1879,918840439003709588),(1880,1135035760233144444),(1881,8892344075503913148569),(1885,4464575970687882510377),(1887,837768495127003228),(1888,71335294173757310892351652),(1890,999917877820874904),(1891,1062978717293699247),(1893,131957099847791),(1896,131957099847774),(1901,8633941019887630368831),(1903,9298023806541174374463),(1908,122608030015637),(1910,4686017986905946644521),(1913,1135039060378640448),(1920,846777897163530409),(1923,72542190549741417510879252),(1924,118761551274137),(1925,129758144315567),(1928,864793391560179775),(1931,103366241058837),(1935,3431387164674863005725),(1936,123709353795737),(1938,7084387492799728959540),(1941,105565599891582),(1942,113811936993429),(1943,6641584531752889368628),(1946,837761894231523381),(1947,1080993668713267402),(1948,1053958872312569940),(1950,72846562151259686955204774),(1952,131957099847742),(1953,131954281275486),(1956,427872753006354440),(1960,954862085169905721),(1961,900818889641361465),(1964,7822284280644410130516),(1972,1153054010859307209),(1975,105563922063512),(1979,69825900961833),(1980,9445746397715199697055),(1984,5192893616666457123424463413010607),(1987,68725181472797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460513 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2622058c66700bd 0x12c52640d58096 0x3fe02589a881f7 0x15a082c04b0e55) (w 0x12c39740578096 0x646025871c821b 0x1be016804b00dd 0x64e016804b0e59)) (q (w 0x65e016804b0e3d 0x696025802d1601 0x8ae016804b0e6d 0x8f6016804b1309) (w 0x22124c02d0e29 0xb438c4009805a 0xb40258b7084c3 0x9a60258c0884c7))) (q (q (w 0x274a13ac04b1035 0xb45d3429f805a 0xb260168bec856f 0x94a173c04b1959) (w 0xb428142538096 0xb4025899a86af 0xb40258b0886cb 0xdc60168abc86cf)) (q (w 0x32921cac04b0e8d 0xb45d143c1805a 0x102e0258c38878b 0x1056016804b1b55) (w 0x37da213c04b1be9 0xb404244538096 0x12c21640858096 0xb4670442d805a)))) (q (q (q (w 0x12c0168ac888bb 0xb40258b7a88bf 0x12c0168a3c88cf 0x12c0168a68890f) (w 0xb40258ab88917 0x12c0168c228923 0x126e0168ce2892f 0x1276016804b1791)) (q (w 0x7120b2c04b02c9 0x12c68e41c5805a 0x12e602587dc893f 0x86025802d0041) (w 0xa92274c02d0aa9 0x280a152c02d0096 0x2d1a27dc04b005a 0x12c5cf44ff8096))) (q (q (w 0x14760258b3e8a07 0x148e025802d0c41 0x32f21bdc02d06f5 0x12c009452d8096) (w 0x12c0168d988027 0x146602585188aab 0x157e016804b19ad 0x1586025802d0c0d)) (q (w 0x15d6025802d0cdd 0x161e016804b0c99 0x163e025802d15e5 0x6e6016804b0371) (w 0x1232105c04b0415 0x12c171448d8096 0x12c1be42e3805a 0x1186025846086fb))))) (q (q (q (q (w 0x1736016804b0f3d 0x1746025802d1ac1 0x181e016804b0f15 0x1846025802d1b29) (w 0x1426016804b0a11 0x185e016804b0c39 0x1876016804b1931 0x373a310c04b1429)) (q (w 0x3942311c02d0096 0x12c1d7464d8096 0x12c6d343af805a 0x12c2694667805a) (w 0x12c41c44d3805a 0x12c08b466f805a 0x12e02581d4822f 0x17a016c02d04d5))) (q (q (w 0x69407d41d5829e 0x17fc12e852c84d7 0x3ea33fc44d13b6 0x2b3c28c46b78492) (w 0x8aa28cc58d0b16 0x2eec07d46bb8012 0xc8447646c18ff6 0x2d72190cb671176)) (q (w 0x192400946c78596 0x234419288e88c93 0x52c13446cb92ca 0x1b4236ac25b0da3) (w 0xea414a46d789aa 0x1c560eb81188dd7 0x19ec38bcc670d5d 0x1abc13c8a7e8e33)))) (q (q (q (w 0x132c07f42798cf6 0x1b9c372814b04a2 0x8f433d873118ae 0x2a1c13c89e702de) (w 0x19ec42f86fc84a3 0x15ac4aa425184a2 0x132e0d289d084f3 0x341238ec76b0479)) (q (w 0x3c244ca471f876a 0x1cae03b85528e4f 0x36ba396c3471c69 0x6c0ff41838306) (w 0x1fe03f807d08ea 0x2c8223acb4b14e1 0x184407d472f93d2 0x1cde19689b48e63))) (q (q (w 0x1d1e115876303e5 0x423bfc6810479 0x39dc28f85250f86 0x1e7e30884008f17) (w 0x1b0402a80150b0d 0x252c37e81c3034a 0x1f7c4a040159776 0x564a58015092e)) (q (w 0xb5c2a280f90189 0xc6418a82b7040a 0x238c19d84011bf2 0x34a40c8874501f6) (w 0x117c380816d03ea 0xcec1ee87851776 0x1b6c3004205928e 0x238c18c83150406)))))) (q (q (q (q (q (w 0x10041ff86e302da 0xf740fa82050e02 0x544a589470676 0xbec65b89be802b) (w 0xf1436f4203871e 0x1de222fc105040b 0xd242b346c1821a 0xcde19b8a988acf)) (q (w 0x31422b3c0d70acd 0x32744f44745967a 0x159e3a285671006 0x87a239c4731645) (w 0x18ec0d181bd0c2a 0x27a422b84dd019a 0x1bdc2a785530826 0x36e20d1c34916e6))) (q (q (w 0xddc05a81a318a2 0x2cf437b85531cce 0x2cf447d41a38e4e 0x2cf4733856f0ace) (w 0x15bc0d1856f0e4e 0x6f659e89568347 0x22ca2b3c66b0345 0x3ea3a2c94d1566)) (q (w 0x248428981a515b6 0x1c6455686ad0b72 0x1c66631894d0cf6 0xedc209840f1011) (w 0x1c6409c8802881f 0x159c0208745081e 0x2dcc0de88cd0c2a 0x1bb2209c66b167a)))) (q (q (q (w 0x1c603889e90cd6 0x1abc56d85130a39 0x2ecc490894d0d5a 0x23344a88be314f6) (w 0x1bdc09c863f11f6 0x19ac1fd80711006 0x1bda038c1bd167a 0x1854209863f081e)) (q (w 0x24fc47d8c510082 0x2dcc335856700e2 0x19ac59e8951167a 0x19e033880280e3) (w 0x18fc49f841312a1 0x1c41d280671cce 0xd02033c66b167a 0x2d6c06d807b080e))) (q (q (w 0x399c5b989950cca 0x19a038cb3d0cd6 0x36c75741bd95ba 0x6c03d87f68683) (w 0x36c1a0855708b6 0x19c0de89950cca 0x245419588ea80cf 0x2b9c3528a3e837b)) (q (w 0x101e32789508683 0x103e05d80c30d6d 0x180a209c7690479 0x1174301445b88a2) (w 0x21d40e1823c8a3b 0x1ade004876c8acf 0x84610884e11b2d 0x1eb2376c889142d))))) (q (q (q (q (w 0x4ec08e471989d2 0x12ac67547458136 0xa6414d8b5e8edb 0x3aca0fdc1fb03fa) (w 0x7f6008851f0b8a 0xc5214cc24106e9 0x325c0d240998132 0x34b44ec431590ea)) (q (w 0x79408043759aea 0xb1470547859b26 0x1f1e1a48b448f87 0x14723eec2cb1941) (w 0x1ee42d98cbf0a82 0x524268805701f6 0x1ee45368af88f73 0xcdc55d895f06ee))) (q (q (w 0x25745c581cf131e 0x1ee6165833312b6 0x5040fb87630209 0x1fde6bf82fb001e) (w 0x194c66f8be11516 0x1ac457c863f09b2 0x73c199820107f6 0x343fb46b1855a)) (q (w 0x193c358895e8fef 0x1ee44ad82ad0d66 0x18fc545895e8d63 0x1fde1fd87f6900f) (w 0x337c3fb898f100d 0xccc0e784d11972 0x33b422848078402 0x2f0c36d85e908fa)))) (q (q (q (w 0x15c3cb880719ce 0x337c10787f70296 0x1ee435884d11972 0xccc100895b055a) (w 0x197c37b4451839e 0xe3c4af8ce7160a 0x32dc67346b186ee 0x114435881cf0666)) (q (w 0x110c2b689228d63 0x41449985510012 0x2d40a4855f087e 0xbec16782d10c06) (w 0xe3c32d82f3196e 0x1e5e26c8333039e 0x32dc17d84930c05 0x204a249c6f706ee))) (q (q (w 0x1c1437a8377196e 0x257c2498933129a 0x11440e783330f2e 0x1872199c6b10c7e) (w 0xcc41f182d31a0e 0x2f32228c89711f2 0xe4407d4493867e 0x1a9427786e7034a)) (q (w 0x1a9414384928d4b 0x3c2352c2ad0316 0x1b7416b83c1018a 0x1d0c35281871b1a) (w 0x35f407f81050eae 0xe3c2008d0d1b8a 0x2a5457c84ef09a2 0xcec15683fd0dc6))))))) (q (q (q (q (q (q (w 0x164c253869481e3 0xc6436e802d03da 0x57c0b1815d1b1a 0x1d5c352806b03ea) (w 0x3ec07f81050f9e 0x13bc078892f1afa 0x1b8c54a8af909a2 0xff46e28d0d0802)) (q (w 0x320a078c33b055a 0x3ea0aec6e10cfa 0xa240ae81a50cae 0xa2632a85f082bb) (w 0xa240ae83dd0f51 0xb5e1c98f1e82bb 0xb5c0ae86fd0f51 0x14521e0c33b055a))) (q (q (w 0xd5c27682850926 0x5840c583c10f5e 0x3fc37187570806 0x5746218b87152a) (w 0xcec15682d70512 0x574078844482bb 0x5760f6888081e3 0x1b220b0c74b0055)) (q (w 0x27ac0ba819b1412 0x149438583a11c2a 0x17e437342858a3e 0x16ac07f42898dbe) (w 0x169c07f42d7925e 0x110c2ff42d785ae 0x1164068805e8783 0x312068c54f0aa6)))) (q (q (q (w 0x225a062c5470b9e 0x3c405c890d068a 0x232c29683670612 0x2d417885eb0bd2) (w 0xddc12d85430b9e 0x1b9c2268805147e 0x14ec0e085390892 0x1b7a078c64f128e)) (q (w 0xbc622385fb005a 0xff40fa827d092d 0x2b545ce89fb07fe 0xfec4a58ba9088b) (w 0xde41a98947066a 0x11660a3849e8893 0x129e5d082d50625 0x8f2268cd210455))) (q (q (w 0x11e44a544ef87ae 0x17ee1628b788be3 0x238a32bc00111f1 0x1b9a34ac947064a) (w 0x232a352c60105d6 0x1a3c2e846958d2a 0xcc447146b18bca 0xcc44b46c9912e)) (q (w 0x251c1958331121a 0x22c419788e28e97 0x3c45ec4797928e 0x8544a280f18c9e) (w 0x243448f819d073e 0x251c471832b0e96 0x1b2434a893f0f2e 0x19d401a474b928e))))) (q (q (q (q (w 0x1a2c0258940806b 0x1fac369891f0c7e 0x1a5416f831d006a 0x24fc385874b11f2) (w 0x12e4a588b1058a 0x243400580f1123d 0xcc444b86950656 0x12a078c94711c6)) (q (w 0x251410a8e150a4a 0x225c458819d01e2 0xcac198832f121a 0x24fc34a894711c6) (w 0x3c679088968097 0x298a3a5c947067a 0x6742bc8c8b1c2a 0x1ea617f85528f2f))) (q (q (w 0x1b223dcc9ef0e55 0x1d2c48689470f2e 0x1a5449f804b125e 0x1f3c32789448f9f) (w 0x251c2bc86c88f9f 0x1b2649f804b125e 0x1ee418e81d714c1 0x1d2c486807b0d92)) (q (w 0x1f3c49f804b125e 0xcfc07846c98d2a 0x12c49786c91162 0x12e4a38695127e) (w 0x7542a784dd0c75 0xb4c67e40f180ba 0x75647c894708a2 0xd5a228c71f1291)))) (q (q (q (w 0x10ac25482810ed6 0x2d3c5438a05099e 0x31cc52e8ba50c4e 0x12a632085e70cf2) (w 0x133e4a085f108a1 0x1e2c2f8c19b0929 0x7b445882c5042a 0x1bfc33a870b1282)) (q (w 0x2e1447c839f0632 0x1c04040816d0096 0x1144267894507d6 0x1b2651f86d4842b) (w 0x1b564a18b531281 0x441f782411e79 0x23e40f186d5042a 0x56c0258b850632))) (q (q (w 0x1c040b686ff0cea 0x1144267894507d6 0x12c4238850c842b 0x2e2402f80111286) (w 0x17844a0819b032a 0x1c2c2938dd90ae2 0xb1445882bd0586 0x3fa286c4cf128a)) (q (w 0x6142ef46d58cb2 0x7a430e831101f2 0x3acc44b803b0926 0x114402582150e16) (w 0xb1445882a1128e 0xaf46ec850d123e 0x26da0f4c4cf128a 0x65467281d50246)))))) (q (q (q (q (q (w 0x14940088e1500be 0x1144025870b0a3e 0x143402382bd0586 0x7a42678945058a) (w 0x149431f8e768247 0x7a61bb8e150dce 0x2502161c25716ad 0x3c5c055431193b2)) (q (w 0x1d3c124812101c6 0x1b6436d85eb0bd2 0x127c1cc87c10f02 0xb7c18881c104b6) (w 0x2e244a141218296 0x48437343119282 0xfec73b863f0dca 0x6dc0ea8353112e))) (q (q (w 0x12c267894503d2 0x96c161412188a2 0x1b9c26a814b093e 0x337407c42c38dca) (w 0x2ac40c285d70ba6 0x118c161863f0f16 0x22c401d8bcb0906 0x149c48f8041050a)) (q (w 0x7541a981210a1e 0x48c0f481b7112e 0x12c4a382df07f6 0x133c4a2870b08a2) (w 0x31b424b40f9842a 0x1a6418841218076 0x6162b885e08247 0x247c2938123032a)))) (q (q (q (w 0x16d410a870b0242 0x19d437f83e90dfa 0x486267894501f2 0x107a01ac3430069) (w 0x4840ca8897068a 0x1c2c01a88b10246 0x133c4a286ff0796 0x264447c839f08a2)) (q (w 0x107201ac0f90cea 0x238a07cc2c50686 0x1b245444035806a 0x250c0a282ef14ca) (w 0x252a090c5e714fa 0xfbc10b4035806a 0x26545a789428247 0x18720dbc05b0dea))) (q (q (w 0x238c1658d0f0e52 0xf2c01a88cb0dfe 0x343c30e41e99296 0xd434a81e8842b) (w 0x10740cd809e83d3 0x27e38489e90e7a 0x1c5c07f83570d59 0x30bc37e86ff15ca)) (q (w 0x12ec09342178dca 0x8ec04580110962 0x193c10b408b8482 0x85e1cb8a24824f) (w 0x252c10b8d19024d 0x238a093c0351196 0x75618e834903aa 0x85e0938b3d1291))))) (q (q (q (q (w 0x10fc0108093125d 0x190452e82f50c02 0x6da049c9430bce 0xe041c184ed04ea) (w 0x24c63986fd06ee 0x27c263894b0fd2 0x252438486a303d2 0xb3410b8943024e)) (q (w 0x75401a88cb11f2 0x294445840939296 0x250c01a88cb0126 0xd434a4093842e) (w 0x49c4a483e50126 0xb145ff88b08127 0x23e429286690da6 0x232c1bb83a513d2))) (q (q (w 0x25143858947006a 0x339c458409f8126 0x66c2f38421058a 0x18fc32f8a011286) (w 0x7a401a88cb0dea 0x27c04989450e16 0x180c2a08268813f 0x304c69d82fb1666)) (q (w 0x380437384c7039e 0x22c43748c5511f2 0xd446586d3058a 0x2524025870b128e) (w 0xddc0498945013e 0x18fc04f87e4824f 0x195a093c377024e 0x232c09385251c02)))) (q (q (q (w 0x25240498945006a 0x17c473b4127813e 0x6de38582bd1562 0x321c02f84b11651) (w 0x66c0ca84950022 0x24c4a285270e16 0x25040f688e283ab 0x75421082a10412)) (q (w 0x33a447c8943036e 0x1fac45881cf0002 0x7a401a88cb0a4e 0x27c4a4804b0e16) (w 0x12e0938093128a 0x73c6778bd90da1 0x66c21082c51162 0x18fc24a86e70dca))) (q (q (w 0x247c0938c130e16 0x251404f89490096 0xd446581e90126 0x18d4045836e8127) (w 0x49c049836d15c6 0x25240f4800111f2 0xd601a88cb013e 0x247c01a81211285)) (q (w 0xd604f89490096 0x2d4c568816f0c0d 0x1a242f6868f1712 0x22e1658cfc8097) (w 0x17945be868f092d 0x1bf44a086ff02de 0xd601a86751296 0x24e38585110e5d)))))))) (q (q (q (q (q (q (q (w 0x4dc01282d914e5 0x190452e86250d5e 0x232a04fcadb14a2 0x1ed406641219a2e) (w 0x6de0a28d86824f 0x20da0eac3390e55 0x42c1778a650dae 0x24343fd89471286)) (q (w 0x10fc52d410b806a 0x34619c80d083d3 0x23e210bc69b13cd 0xb0e01a890d13e6) (w 0x42c63b823b1041 0xb0c37482d986ee 0xd416c4311806a 0x25442b826885b3))) (q (q (w 0x24341ec832b0673 0xc441258947006a 0xdfc16c88f88497 0x92e01a890d0496) (w 0xb4c1bf8c1b0671 0xf6419588f90586 0xb0e4a38035121a 0x1ba419c8d750dcd)) (q (w 0xd448683d90656 0x36c08f42d9928e 0x1b4426384d500be 0xe441bb892f0dc6) (w 0x139a08fc035121a 0x149403b84b51306 0x334c06d805f1682 0x47c372863f0216)))) (q (q (q (w 0x232c37f867505b2 0x92c16183d90ac2 0x24344a3892f128a 0x1124090410b806a) (w 0x42c4a48dfb11f2 0x42e01a890d128a 0x24340858a6f1281 0x9f430e410b806a)) (q (w 0xf4c222411f82c6 0x73c56b8af88243 0x238a0b1c2ad1786 0xa22085c94b0216) (w 0x290c0488abb0a7a 0xb2c4a3832b0216 0x24601a890d071e 0x23e40488dfb1291))) (q (q (w 0xd448689450892 0x35d416b83708123 0xffc37383fd0dd2 0x16ec03584388497) (w 0x3ec07f87bb0eea 0x27ec51380151a52 0xf645dd824b0722 0x42c29c832b1296)) (q (w 0x5601a890d128e 0x232c00a8d171291 0x5647189450122 0xfd2035c3ed0a8d) (w 0x39407b40919936 0x2904300410b830e 0x7d420041878382 0x2ec1d784b88497))))) (q (q (q (q (w 0x134c66185470a86 0x85c4a040bb889a 0x564a58035002a 0xd619a8cb90175) (w 0x294c06186dd17c9 0xd0c0ee40bb866a 0x7761cf83070606 0x24fa10bc3e90881)) (q (w 0x64c3df4015802a 0xb0e16880088513 0x11b216bc6d919e1 0xc13142d98bd2) (w 0xe4fd82d30202 0x69462382870631 0x27404c42878e72 0x6b40038a568133))) (q (q (w 0x135c281430783e6 0xbcc0a3848c8623 0xc660e78ce7066e 0x5ea19cc33519fd) (w 0x49c2a943819d8e 0xebe5288912824f 0x176a1f6c9830a9d 0x22b220ec50b0a02)) (q (w 0xb408243af875e 0x8b6209822c8843 0x91a0efc1df187d 0x9c49341bb8376) (w 0x8463878210804f 0x10fc17a89ab1d19 0x30d42a780b501ae 0x22944ba82cb0ade)))) (q (q (q (w 0x255a123c8d90d46 0x3a4412344139e42 0x22944b988f10826 0x104e61a88a4848f) (w 0x35c17a8a011515 0x23641658413016a 0x22944b9832b1c6e 0x91c4b7866b1236)) (q (w 0x246a123c8f112ea 0x2fc2af44139de6 0x229221cc5430a8a 0x65c3eb4441867a) (w 0x22dc67388d0888b 0x2972224cb050c4e 0x259c4b6893b0fda 0x24a4586893888a3))) (q (q (w 0x120e00f8ade88db 0x38444768d83122d 0x14dc124875a8927 0x12c636f85ef136a) (w 0x164225dc0cb1661 0x5a46d944cf8956 0x153a26ac58b0b22 0x283447e41e983d2)) (q (w 0xa46148896c89cf 0x5213bc1ad04ed 0x167c00a45019c26 0x14362cb80148a17) (w 0x25ca288cbd712e5 0x3d4449c45379d22 0x162e7a989288a7b 0x25aa2cbc7ef12b9)))))) (q (q (q (q (q (w 0xd0c08441bd837a 0x2263f180888213 0x4b20dac3350369 0xca4085412d89ae) (w 0x1a62bb80688217 0xec2194ce3311d9 0xcd465c43b18e0a 0x16ee02d8a8c8b3f)) (q (w 0x22a2e9cf0712d5 0x1c319408b864a 0x1b62d1806c8baf 0x5225bc4b70029) (w 0x172400a44bf897e 0x12f625e80148b93 0x522dfc5bf0029 0x170c00a45c18b82))) (q (q (w 0x172e2e580148b87 0x52098c1310029 0x49400a412b8256 0x16562ca8014824b) (w 0x52094c1290029 0x166400a41338266 0x562ce80148b33 0x62260c57f0981)) (q (w 0x15fc00b40198afe 0x9463218250802f 0x218a2bfc05d1a01 0x1b6c676459d8a5e) (w 0x135636e84d48be3 0x1ca105c2cf0415 0x14423040738c36 0x93e12782b488c3)))) (q (q (q (w 0x1bba15ac5790761 0x176a319c1991402 0x32ac24b46438332 0xc9c45d44ed89da) (w 0xc82193c97b11da 0x12c232bcd131b3a 0xc4e18981ef1a5a 0x25aa258cb35126d)) (q (w 0x2452344c9650c82 0xf140824695987a 0x15ee2bd89fe8d37 0x23544768979011d) (w 0x130c7968598811f 0x3ba400a46c9977e 0x2d4c4ae46d78a1a 0x2a9424d471792ca))) (q (q (w 0x172c2e480108937 0x1cbe08a85988b93 0x270c52b842f1505 0x1ce611e876b0bce) (w 0x1cf603e81bb0111 0x6ee1b982950375 0x8b2248c49116a5 0x8a468a422d8502)) (q (w 0x1d3e0f78dbc8e97 0x18fc65a8a750d11 0xc8c450468992a6 0x38542928eb28647) (w 0x1ed61d28b208eb7 0x18ac13f81ad0d6d 0x14cc298850d0946 0x17042ef41ad8db2))))) (q (q (q (q (w 0x170c2cc44a38a3e 0xcb4106462b8262 0x3534274432d8076 0x1eee1b689028d6f) (w 0x1ec23dfc1330b31 0x4ac00a47b18012 0x28044f487c68f9f 0x1c1c1628d430cd2)) (q (w 0xc3c0c1804c8cd3 0xc844bc8657146e 0x1c242f047d79a26 0x14dc1128489164e) (w 0x158c0088a090572 0x28e40bf88e708e2 0x15f418e8979033a 0x77a238c3210086))) (q (q (w 0x8741378b270e12 0x14dc50481df844a 0x148428d80110572 0x12261908979063a) (w 0xae43848e3d03bd 0x17146ec8b271412 0x122424c8c4b0a6e 0x28e40bf88e708e2)) (q (w 0x10c4bc819d0226 0x77e2be831d0642 0x108e2118709164d 0x2c9c238c7090bc5) (w 0x14dc473857d033a 0x122668987d712f2 0x239c00882b90845 0x28e40ce831d01d6)))) (q (q (q (w 0xc8402189790afa 0x122428d87d703be 0x236a0efc8f111da 0xa6c06c42b98002) (w 0xa6e0268613058a 0x23b468981df11c9 0x108e51288ee83bf 0xae21efc3df0a79)) (q (w 0x67438582f90246 0x344c47788e5036a 0x25e416288ed1182 0x2e441ef42b98642) (w 0x143c27088090072 0xae433489e9076e 0x25e4190831d058a 0x77c2c588ed1a26))) (q (q (w 0x14dc2da8aac8073 0x25e40ce85730bba 0x25e438488ed1a26 0x35cc21188e711ca) (w 0xe61bb88ed0072 0xe40ef86a30c29 0x335452f80928573 0xe94500852510f2)) (q (w 0x24e38589e90772 0x2a3c2da857313ad 0x23940da8537033a 0x25e401c82b911d6) (w 0xe647688c11a26 0x17240dac4b70a19 0xb145bc88e48573 0xc7401c89790642))))))) (q (q (q (q (q (q (w 0x308417cc8ed1a26 0x1acc2878384876f 0x382c15086f50c7e 0xe419083b70e12) (w 0x67417c8d730a6e 0x23b4689897911ca 0x1b64055845c870b 0x180407d816702d6)) (q (w 0xbac1708397072a 0x144c21181c305da 0x2ae477864f0d66 0x304c05586fb0d5d) (w 0x1c2415088ef0c9e 0xe141e5841f0836 0x35cc29b88e5033a 0x25e418e803905f2))) (q (q (w 0x162c47688c11a26 0x107431c403983be 0x2ae2ed852b09fa 0x59e25e85c10a19) (w 0x1f1a0b5c12b0b31 0x9cc70541c38772 0x138c29541df857e 0x16ec271805e8543)) (q (w 0x2fe2170c70908e2 0x15cc17042eb967a 0xb860ce870903be 0xc944bc8b3d1199) (w 0x282c46742ed8072 0xc9446c8b4f0616 0x138c23842f98072 0x77e38481df0ce2)))) (q (q (q (w 0x35cc17682f90d95 0xbb601c83251832 0x77c33642f992a6 0x2cf474b41df833a) (w 0x25e417c857d03be 0xaba0efc32105da 0xbb474b42af8d06 0xbe4170895285f3)) (q (w 0xbb40ef89790642 0xb866a785fe83bf 0xe4689832311a9 0x2024138822685db) (w 0x70a113c0430c26 0x70e1628a010e0e 0x89c6a7843f1721 0xbb40ef8979058a))) (q (q (w 0x2572113c31d0642 0x240a17cc63f14b6 0x89c17c430b8002 0x17ac12d852c844f) (w 0x2de217cc5ff0c0a 0xc9446b88cd164a 0x77c16281c3044e 0xc844bc831d0c7e)) (q (w 0x9aa0e1c2ed0072 0x1bfc4fd81690506 0x1c0458c835d1836 0x128c0918b071186) (w 0x6c437484d90b5a 0xf2c04988d70dce 0x25e432b870b033a 0xe419288d905da))))) (q (q (q (q (w 0x1cbc58c40938a7a 0xc9404988cc83bf 0x2de446640938072 0xc741628093044f) (w 0xe419282ed12f2 0x1b8460c80938642 0x107a135c039064a 0x26441e588c3074a)) (q (w 0x24c17542838dfe 0xe4192826b11ae 0x674384828312f2 0x23641768979063a) (w 0xe4192826b11ae 0xa0c0e18e668507 0x236404989911186 0xe4192826b11ae))) (q (q (w 0xc9404988d917f6 0xc9446640938072 0x2bc46b9426b8072 0xf2c2ed86570a1e) (w 0x235c37e86ff0b6a 0x70c4c888c30f6a 0x67401c832511b2 0xbb4135857912f2)) (q (w 0x2fec46c426b8126 0xa0e1358039064a 0x322c784852900bd 0x19d418e819d16f2) (w 0xa0c6e68979058a 0xc8401c832511b2 0x24c176856f04d6 0x24e01c8325119a)))) (q (q (q (w 0x18d463b84b700bd 0x25e4162822684d7 0x24c1bb831d05da 0x24e1908039064a) (w 0x24c6b98bfb1389 0xe419288d9119e 0x89e341877e8127 0x1bfa141cd1912e1)) (q (w 0x3fc43386fd06ae 0x144c14186e7072e 0x1ab44b8864f1252 0x25ac01c88d50c9e) (w 0x30c429b809312e2 0xa0e049896b0a6e 0xa0a175c30b11a9 0x25aa185c1c30de2))) (q (q (w 0xc2c1d289031756 0x14dc141803912f2 0xe2185c09312ba 0xe6049895d1756) (w 0x240a191c4bd0245 0xc2c38480391cce 0x24c4b581c312f2 0x27a201cc5370506)) (q (w 0x1c245908b590a42 0xbb40e1803912a6 0x24c74b89790126 0xa0e25b8f368073) (w 0x25c46f780010f75 0xa4c0fc89dd0e0e 0x13403280d91496 0x70c17686130536)))))) (q (q (q (q (q (w 0xe4162809311aa 0x1a92032c32112f2 0x1a2436588d50bda 0x25c206cc09312ba) (w 0xe44bc80d91692 0x19ac4b840d98126 0x4049803912f2 0x24c46a80d91206)) (q (w 0x7e632d8d8481b3 0x254a14dc4bf0c69 0x1af410f430b8126 0x3acc721826f00fe) (w 0x171c1f880fd0ad2 0xb1434c86970866 0x1fe2b98d9d0bf6 0x35411581611b79))) (q (q (w 0x149470082ea81fb 0xc2c2fd807f1cee 0xc7406c808712e2 0xb1404981c305da) (w 0x19419089790072 0xa6c5a081328073 0x12dc31d40658256 0x21e706807680ff)) (q (w 0x87410f86130081 0x66c2048b1481b3 0x53428285de8267 0x53628f8b41139e) (w 0x259449488731271 0x12f428641618d12 0x16644e081508387 0x1bbc37982730a1a)))) (q (q (q (w 0x8760c887b682a3 0x1f3c28281230989 0x1bdc40186650256 0x154c0ab86f6843f) (w 0x9ce338826f80be 0x2792175c3d509dd 0x322a176c5e50cfa 0x124a185c19d0af2)) (q (w 0xeec39643219c6e 0xd5e5008712864b 0x10721c2c6991be1 0x18d434f89b9033e) (w 0x15ac2a787b918b2 0x1ee402f419f97ce 0x36c2b58356872b 0x25321abc5570a9e))) (q (q (w 0xd5c1cbc43f14b6 0xd5e37986f70c7e 0x1f42da82a11c05 0x8840ff8ed10102) (w 0x9c4136834b0c2a 0x53c50b82730036 0x36c23a80410dee 0x38dc2b5854f19a6)) (q (w 0x11d42a7843f1d1a 0x200a03ec3570ad6 0x352432f871309d6 0x239203ec07d0dee) (w 0x255c4878bf11456 0x9b636e85908443 0xa8636b86c90a9d 0xd5e4138a010ded))))) (q (q (q (q (w 0x143465384110985 0x15b42df82a118d2 0xede6248c9d00be 0x8dc6348089002d) (w 0x8de3c68f40802f 0x1f4624843f1d1a 0x7541db801708ea 0x1f464e805f0ada)) (q (w 0x36c1ab401781b6 0x227403e4017802e 0x86403e4017802e 0x4fc2ab4017802e) (w 0x200c06d86f70c7e 0x1a842a74017802e 0x5c1d5878d0ad6 0xa842a9407d9a2e))) (q (q (w 0x1f603e8220827f 0xef41d5819f19a5 0x1f43818c9b0cca 0xef41dd8069002e) (w 0x8a41ad419f802e 0x540be8115070a 0xeac1bb84b70a1a 0x352438980171936)) (q (w 0x35208ac19f00fa 0x121c05080d58bde 0x345c282d31632 0x243c47288fb0b72) (w 0x1e3441d89fb1976 0xddc190811512ae 0x1a8c30d80170756 0x1f46a4819f0e26)))) (q (q (q (w 0x25bc1e98900801b 0x1c0408f86fe802f 0x1f61fe83ff12ae 0x23ea050c1ab0a59) (w 0x3208ac95707a6 0x8b44e6400d9c6e 0x5f661986b4823f 0x2b1a0cfcb130dd9)) (q (w 0x1bdc1bb82f50596 0x153c0cf843f1ca6 0xe4669856b016a 0x2e4c483419f801a) (w 0x15a420680ec845b 0x3d0c38d85b51e6a 0x25bc0b188be81db 0xc7c076891b125a))) (q (q (w 0x10dc0f086150446 0x1bdc31f8a170036 0x1041a680391006 0x3b6006854f087e) (w 0xc7c06986c705f5 0x36446f786150446 0xe4076837702ae 0x2d4020800d069a)) (q (w 0x34e0cf8cd30ad6 0x185472c82231175 0x285c00d81e112ba 0x235447680410072) (w 0x1bdc1bb808e8037 0x2d4006834d0036 0x1014669856b0a9e 0x15ac1d8401b81a6))))))))) (q (q (q (q (q (q (q (q (w 0x164068401b8036 0x342047c8031016 0x23c0ab83ad1b22 0x3462a9808f9866) (w 0x37fc1398cc10ded 0x10fc64e8e8d046e 0x29bc48040d39892 0xbd41bc88db11fa)) (q (w 0xe44228bfb078e 0x8b448d40ed960e 0x23c58380ed11b2 0x334c05a8c3301a6) (w 0x6c2bb800d0072 0x178c0aa8c7c811f 0x23c382852702ee 0x3c200dc01b0aee))) (q (q (w 0x37fc2bc81270486 0x316c286408f9006 0x2052076c5bf01a7 0x91c7a08deb14ba) (w 0x2e4421f80ef0dc2 0x316431d40f18036 0x23c1df826502ab 0x35c0788803132a)) (q (w 0x6c0068c351722 0x23c15a801a811f 0x15ec3938e5a811f 0x16644dc8e9a82af) (w 0x18dc28384c10b7e 0x55c4ca82390c76 0x35c64e805f0af2 0x30d46248455019a)))) (q (q (q (w 0x336047801b01e2 0x1c1429386330bc5 0x6c2bc808f019a 0x19409886988037) (w 0x23e25b801500cb 0x5f2066c115121d 0x34c2cc850d0ade 0x34c2da807481a7)) (q (w 0x12dc72d4075801a 0x90438983850cbe 0x172c2e480750b62 0x255c00d800d01a6) (w 0x6c11040758036 0x362c06a848681af 0x38c16583d90116 0x233448784b311ca))) (q (q (w 0x1d42db85b91132 0x16c438986a30c36 0x2bfc006801b01ae 0x7241e2408b8036) (w 0x85c55b86df0456 0x23944a682cb0bca 0x15bc2db85b9119a 0x19d46b7812681ab)) (q (w 0x22c2b780d50dfa 0x197c03a800d12f2 0x35c00d85b10e26 0x22e00d895280eb) (w 0x6c4ab407580ea 0x16d441d407580ea 0x3403a80d301ab 0xdc414f8b0281a7))))) (q (q (q (q (w 0x12b41ff811b0b12 0x2334066837906be 0x25e417e890f11f6 0x6c03a80d31076) (w 0x6c4ab808b001a 0x5c4044869880eb 0x1c4c32f826f0476 0x37fc2b682210b62)) (q (w 0x22600d8075193a 0x6fc0f18b1709cd 0x1ae45f384630cea 0x5e411c83570ad2) (w 0x3a6c057869d024a 0x4fc64e801b0b32 0x11542b685530112 0x352045c0751892))) (q (q (w 0x2a8a045c08b0112 0x25342f286df0b12 0x243c47d88cd019a 0x224045883b05fa) (w 0x241a00dc00d0036 0x2e5c28888d91302 0x1d4044801b001a 0x6e1c6848c801b)) (q (w 0xb0a03ac2890b79 0x38c07b4089859e 0x3743df408b816e 0x13f428640af9ab2) (w 0x41c2ed84e30a56 0xeac37b800d015e 0x5bc08f40af97d2 0x2a1c5a7867910be)))) (q (q (q (w 0x249451f8934816f 0x7440e489e1016e 0xba45f240cd8c02 0x33436f802713b6) (w 0x18044ed8026819b 0x360431f8872804f 0x54c25c40d3924e 0x2bdc533848b019a)) (q (w 0x258c22685e719a2 0x234c4bc8927126e 0x24541a986e101a6 0x34e006893712c6) (w 0x34c2978d5312c5 0x33206ac00d126e 0x234c49b89630bce 0x24dc069852f01aa))) (q (q (w 0x3361a9800d12de 0x37c1808573015d 0x137c338857f04e2 0x16fc6c0850d0b32) (w 0x2382057c3ab001a 0x19e4006890b1456 0x242451588de81a7 0x33433c80d3149e)) (q (w 0x2da069c00d190a 0x179c30081d10392 0x2e1a06acb351192 0x7045ec40d78a2a) (w 0x2d46c08d330c7e 0x2494057852f17ca 0x2be00680d3126a 0x318c07f8d570479)))))) (q (q (q (q (q (w 0x167c01a8c6f10ea 0x1b8405788d10176 0x334492891312d2 0xd600680d3126a) (w 0x582057c5bf0a19 0x2fe201ac035001a 0x3a6c5518361199a 0x18742cc815b02d2)) (q (w 0x3ea066cad50b6a 0x33429786170b9e 0x2b54325861f0d1a 0x397c0e089e114ce) (w 0x5c380844d0bce 0x24544938901126e 0x33601a800d12de 0x2d4433c8a4f1eb1))) (q (q (w 0xd400680cd190a 0x25a476d8f40819b 0x1a4a01ac035019a 0x1f0433f40cd888a) (w 0x34e36d82cb05aa 0x347c3e08d2d0a05 0x187206ec92713b6 0x296c1ba865d18de)) (q (w 0x113403780cd0f96 0x1b7406e8a9281e3 0x9f43948d0d0db6 0x4ac05840dd924e) (w 0x16fc0578599096e 0x256a083c8750163 0x1b8408380f10d22 0x45649387950c36)))) (q (q (q (w 0x227c46983ab07e9 0xcec19e83351172 0x24dc08a86fe8237 0x205400680350236) (w 0x3740b680f0822b 0x1c040de88eb170a 0x249c49b89fb15aa 0x186c08a8901002e)) (q (w 0x376370800d006a 0x17c3df812b1015 0x143425b84bf1bfe 0xb6451f40f18b7e) (w 0x12346968bd8822b 0x14bc63785cf01fe 0x46e491844d0c3a 0x14bc2408c290189))) (q (q (w 0xf446f83290c3a 0xcec19e83350656 0x1d040d2867b0236 0x8ac3ce8725044e) (w 0x1aca062c6810d06 0x2eda08dc515054a 0x123408d411f8a5e 0x16940a08544824f)) (q (w 0x47c1be837b07fe 0x2e414f413f8a5e 0x121451f8805007a 0x113435486a7055a) (w 0x2b9a0a9c7210496 0x45635486a7022a 0x4543cd879902a5 0x7d4340867b0802))))) (q (q (q (q (w 0xc9c0488038822b 0x2e1446f40918926 0x5b4048811511ea 0x21d405784b71076) (w 0x344d380c5020e 0x1662048c0dd006a 0x1bfa062c0110262 0x4a42cc40918122)) (q (w 0x4a62e18010822b 0x694152848d0d5d 0x47c37e85cf0b6e 0x2ef451f41318a5e) (w 0x173c3a2848d0b26 0x3c4297811f17ca 0xf2c30d844d1672 0xf6c1ee81a507a6))) (q (q (w 0x1bec46f876b0ea2 0xf64340822711c2 0xd406e809107ba 0xf4c33d88fd001a) (w 0x2382078c0dd0122 0x17946da4153801a 0x4c437e8565092e 0xf6c1ee88df089a)) (q (w 0x3c41ec815307b2 0x1bfa048c09101ba 0xbb42b240dd878e 0x9545ec40f1892e) (w 0x69407d848d0d5e 0x47c29785b70b9e 0xfac1e386fd01e2 0x245422688dd07d2)))) (q (q (q (w 0x242406e800d1216 0x34dc20540918122 0xd041fe8d0d0c12 0x17941ba86510d4e) (w 0x23c419589610ffe 0x24f41a9891b0dc2 0x24b4006899f001a 0x2ec6c088d881bb)) (q (w 0x3fc17588f081e3 0x18fc329865101e2 0x246c3ca80dd0ffe 0x344cf893d125a) (w 0x103c69988d881bb 0x69c15b8be5016a 0x119407880fb0382 0x18fc329865113b6))) (q (q (w 0x1ffc2f28a0f163a 0x3744b7892d12c2 0x267c49e896f1236 0x332206ec00d0122) (w 0x1232078c0af096e 0x4c629785cf0d6e 0x12b423288d901e2 0x18fc2f286a70682)) (q (w 0x236405d848c82a7 0x4c431f80f109d2 0x283c58e8465034e 0x1ffc2f289db02a6) (w 0x24b448d803512c2 0x344cf893d12de 0x4c604880dd120e 0x173c46c852f01e1))))))) (q (q (q (q (q (q (w 0x18fc0d2848d0176 0xf3c4b087ff05da 0x374483813107a2 0x24b448d8035133e) (w 0x34048893d12de 0x144c26c86b2806b 0x1b7c36189da8123 0x21d42688d8a8177)) (q (w 0x25ca06ec9fb1aae 0x3c64ae896b13ce 0xd601a8405006a 0x24d2093c7ad024d) (w 0x6ac05b40d581aa 0x2da098cad316ee 0x23aa0a9ccb119a2 0x24540abcecb1456))) (q (q (w 0x8a462b856482c3 0x58e5a783cb1abe 0x284409b844f0fc1 0x24d44ac85ff0d5a) (w 0x2c1423b800d02c6 0x58601a8ecb02c2 0x58434a8a2b1789 0x2bdc05b41619d96)) (q (w 0x1abc1d782ab02c7 0xbda0b4c67913e2 0x111c36d85eb081e 0x167c67381cf18ea) (w 0x244c46888b7186e 0x5a65b480d502d2 0x245c4b283cd1175 0x163a0b4ce6b02d2)))) (q (q (q (w 0x32fc301855f0186 0x192c2f381cf15ee 0x17320b8c9631172 0x334431386250fbe) (w 0x25e437e8af714b6 0x258c49b88d312b6 0xd4c7658b05122a 0x281422784ca82ef)) (q (w 0xf740bcc6ad14ba 0x5f676586ff1aae 0x231404f852f02a5 0x2c14765817d1222) (w 0x7cc3b387a0813f 0x4dc537844708d2 0x72401285ff1422 0x25644688601163a))) (q (q (w 0x2c1406a809f1226 0x960b482011d96 0x5da04fc2cf0e8d 0x5841a98477004a) (w 0x1d1a012c00d006a 0x1f7c100868f07ba 0x397451586ff15ee 0x3b2c582895b02e2)) (q (w 0x256453788e881ab 0x2f3c4bc80d50c82 0x58401286950962 0x1d846594025801a) (w 0x216c305813703a6 0x3a3472081a708c2 0x25a42f386410c02 0x3564b0896f0cee))))) (q (q (q (q (w 0x1f820b0c32b11e1 0x2584356860b026e 0x179c746844f0cee 0x25a449e896f0c82) (w 0xd423b800d004a 0x2be415581d2804b 0x11dc06a41698d66 0xbd206ac91b05be)) (q (w 0xde474686010042 0x3545cb88d90a22 0x25bc48386410bce 0x8dc48d8969127a) (w 0x960068035004a 0x16843028d510a91 0x3562978127089e 0x1d1c5d0801b001d))) (q (q (w 0x7ca007c1a50632 0x160c4d8401b835e 0x22422384350c06 0x296a0b8c52f0dbe) (w 0x69407f848d089e 0x17ac0b44177847a 0x113c27686050bfe 0x6943d6848d0236)) (q (w 0x6c02980d68237 0x124c3e8832681af 0x5dc02a812682d3 0x109c36f4127834a) (w 0xe7469b82cb02fb 0x1de415883fd1a1a 0xdd411e806f0f06 0x8044ad86910bca)))) (q (q (q (w 0x67e475881506a6 0x28347a184631451 0x69e0ae81ed01c2 0x6fe200887d07fd) (w 0x256c0d3819f1171 0x15c401286e1020e 0x20540068937006a 0x205437f410791d6)) (q (w 0x20543804107820e 0x9405881070b6e 0xb4c687817c820f 0x5f648088eb1922) (w 0x3449b895b0bca 0x25bc083801713f6 0x226a00bc1bd122a 0x16940c485451ada))) (q (q (w 0x14bc11e875d0236 0x1c94100803f05be 0x318c6ab88750456 0x123406a41078cf6) (w 0x41c45a82ad1a1a 0x318c43a81a50756 0x35637d867b1aae 0x37414f80e30a45)) (q (w 0x5c45298a591b16 0x35446782cb15ee 0x303437d846b11ce 0x8ac3ce823d0cf6) (w 0x3566318d5710ea 0x14bc09380d70dbd 0x159447085e51416 0x1d8c06a86ff07b2)))))) (q (q (q (q (q (w 0x21d40d287ad0456 0x347a18d5718c6 0x2c401a801708ee 0x4ec2a440d5804a) (w 0x9842d284470b1a 0x14bc2848075024e 0x42c45240758cfa 0x34cc18080b5068e)) (q (w 0x100206bc3ab030e 0x22fc156815d02be 0x236403a83d701ae 0x1b7c04182cb05aa) (w 0x11dc6b385e50a5e 0x2584478893d0162 0xd4012800d002e 0x61c3c4407581aa))) (q (q (w 0x10e446c88a50756 0x1b7c04182cb05c6 0x22fc23085e50a5e 0x1d47208aa7154a) (w 0x3449e801711e2 0x25842f280250162 0x4fc113407581aa 0x239c1698d0f0c3a)) (q (w 0x27ec6ab88fd181a 0x5c3c6884513ce 0x17a06ac075001a 0x3a6c4528419064a) (w 0x56c07288d9096e 0x5942df80af0b32 0x1b7c298852f084e 0x179433e890705a6)))) (q (q (q (w 0x24f400b89611e56 0x241c4788b0b1502 0x94006807501aa 0x15a44ea85be81af) (w 0x25842f28a0f08c6 0xb4c54080e101ae 0x24f401a857111e2 0x1d406a8907001a)) (q (w 0x1d41e3891a80eb 0x17941868a0a81ab 0x2c429786ff1222 0x237406a899111e6) (w 0x344858025002e 0x211203ac0751236 0x239c33d80b19b02 0x23c40498169132a))) (q (q (w 0xcac0128017006a 0xf1c058401780ea 0x124c1b587d1132a 0x1d400b891b12f2) (w 0x3c200bc035004a 0x1d1a00bc017080a 0x9643a8c971aae 0x5a01acd17002d)) (q (w 0x179c49a40759bf6 0x21d467e84868127 0x3566ec8f688163 0x173c41b825901f5) (w 0x241be844707fa 0x1b7c115823d05b6 0x1bfc2f3868d085a 0x21d408f898713f6))))) (q (q (q (q (w 0x16d40a840d78a5e 0x1d400b87050792 0x14bc2d28aea81bb 0x47c66880fa81cb) (w 0x41e30b80f181ca 0x3c4083842d1a81 0x35c47e40f190ea 0x20047ac40d79e22)) (q (w 0x25642cb80d6820f 0x1a140788f2481af 0x234416688fe81e3 0x2c1436f80d701e2) (w 0x3401a81070a5e 0x34aa01ac07501ba 0xd4485852f1a2e 0x3458280dd00ea))) (q (q (w 0x157c0354035802e 0xadc07d406b85a2 0x2bdc5338cd117a6 0x14445cb88d90dbe) (w 0x1d468b89070bce 0xd449e801712d2 0x5e00b8703001a 0xbd201ac6ab0ae9)) (q (w 0x58c4a740758df2 0x19145d080b681af 0x2b544a78bb5134a 0x5c4ab81571d96) (w 0x1c4c6a48017121e 0x30c0dc40dd802e 0xf6424b8177004a 0x1a3c37e8adb07ba)))) (q (q (q (w 0x2bdc2f28b1d13ce 0x25345d988cd1aae 0x3744bc893112a2 0x243c006801712ae) (w 0x5c4a940c3802e 0x3c600b822081bb 0x1802083c4270619 0x42e2f3864b039a)) (q (w 0x360208dc1611235 0x336c01641278cbe 0x6d4664402d8dba 0x175c0e389da827f) (w 0x197c2da813e82a3 0x49c41d80c301e2 0x187209fc0c301e2 0x23341ec87df1b6e))) (q (q (w 0x5c09f88e5129a 0x276209fc017121e 0x255a0abc52d0a06 0x166209fc017027e) (w 0x4fc06e415f80ca 0x30c09380f081bb 0x2c2093c01711f6 0x4fe1ec86df0bca)) (q (w 0x2394466852f0596 0x186c351890f1262 0x4fa0b0c9570072 0x14bc48788e505a6) (w 0x4fe30d86a31262 0x58e487832b11c9 0xb4c4cb413f827e 0x4fc49e88f10a5e)))))))) (q (q (q (q (q (q (w 0x340b0812712a6 0x37406180f1002e 0x5e3a6802a801b 0x133a061c0830abd) (w 0xb43a987a70e8a 0x151408f86df05a6 0x3762978543088e 0x3c620782d705ed)) (q (w 0x8c2093c06b0dbd 0xac3ee413f83de 0x32015c749047a 0x264447441618e3e) (w 0x3a743ff8a5d1d96 0x296c5cc85d282cb 0x10fc66980b512b6 0x2c7c583856b0a9e))) (q (q (w 0x27d20b4c00d0e12 0x5a40b2863f00ea 0x2cf40b08039160e 0x2d40068709163e) (w 0x15ac2a7843f19a6 0x14341338a0680eb 0x2a1c5a785b50796 0x5a61f1861c82cb)) (q (w 0x54a0b8cbe31a1e 0xf9400641538c82 0x24d44258b4e830f 0x293c43381788313) (w 0x23fc46d86790c82 0x1abc12a813082f3 0x23445fc8bcf15a6 0x18841788cbe8263)))) (q (q (q (w 0x8f40d2822b053e 0xe0c2e9419f8dbe 0x103c07d85bf035a 0x14c453382491cba) (w 0x20c57b81d10a5e 0x234c16581a116ee 0x23ac4b181610072 0x3b2c5828075126e)) (q (w 0x54c55088e8834f 0x69c0b083530262 0x58458287d3160a 0x5c425488e88263) (w 0x61c0c4852f02f2 0x1b744298f4102de 0x69c0b080390262 0x39c682413180ea))) (q (q (w 0x23647468a850042 0x24f400681610072 0x25bc4b4864100ea 0x860068b3d0262) (w 0x23a445b8aa712b1 0x39e010895080eb 0x399c00c8165129d 0x1cf40ee807716b6)) (q (w 0x2b6408c87150376 0x660068343076a 0x64098c6bf11f5 0x155a00cc0e70042) (w 0x18fc41b843f1492 0xf2c00683a51cce 0x4c4010894f169e 0x19c010801901ce))))) (q (q (q (q (w 0x15b40684019801a 0x87c0b5880281a3 0x312431f839682a7 0x32744f480210dee) (w 0x54a00cc019001a 0x3b120a9c00d074a 0x58628685990876 0x2544472817111f5)) (q (w 0xb2c6798aaa82cb 0x239444c88cd137a 0x3120b5c52f0072 0x5ac0a940c58386) (w 0x64010800d02e6 0x5940b5893082e3 0x6401c8171160e 0x334406b41658042))) (q (q (w 0x25444a78bb5119a 0xe4006835302e6 0x4c40b280190042 0x253206bc02102ca) (w 0xf2c4a8816593ce 0x6451a80df1326 0x3406b83430042 0x23ec5d5894c8033)) (q (w 0x8400c80d791ca 0x19a00cc02112a2 0x19e006807101a2 0x264c59c80df03b9) (w 0x268c4594071801a 0x23944988899119a 0x346010801900ce 0x341d28ae300e1)))) (q (q (q (w 0x1c41e5816480e3 0x8403380d112a2 0x640108d2500cf 0x2a5c0e7864880e3) (w 0x258c45c88d31cd6 0xfec370834f00e2 0xd4c00c888b001a 0x2c1403a407180ce)) (q (w 0x1d2c4e640759d96 0x1d45a786790796 0x1c4033800d0032 0x22e45c4895a80e3) (w 0x19c03888eb12c6 0x8406b80678032 0xf8c75d895a80e3 0x23ac45c890105a6))) (q (q (w 0x66033801900e2 0x67a033c0210261 0x16dc08f80e50a5e 0x54c6db82cb10ce) (w 0x340b98bb30dfa 0x233400681a30042 0x641fa80190042 0x312038c00d074a)) (q (w 0x1c447240758b92 0xfd401c40718042 0x341d2801900e2 0x2f0c23e84fe80e3) (w 0x123402a820f0d66 0x51c3c0839b04ae 0x73c19b81a51946 0xfec37082cb1b6e)))))) (q (q (q (q (q (w 0x32068c867001a 0x194400940d78c52 0x3443408a050d5a 0x35c46682cb039e) (w 0xfec37088e51166 0x3461a980ef001a 0x362468a85070245 0x341d98ca9132a)) (q (w 0x6401080d081cb 0x39401c40d180e2 0x1c600c807101a2 0x273454281a9016d) (w 0x2fbc5da88cd19a2 0x1c41a98021129e 0x34636c8be4816f 0x2d45698925004e))) (q (q (w 0x91451a81c102e6 0xd2405b800b1952 0x9e0388019001a 0x249449a80d113b5) (w 0x28d40e080b515a6 0x2c1a28ca9048a 0x8400680271a4a 0x9e07380710032)) (q (w 0x2642038c1c9156d 0x23ec68783e30006 0x8401c8b0711ca 0x35c013801901de) (w 0x9c03340038032 0x14c407e40038006 0x17943fe86df0106 0xf1424b401985a6)))) (q (q (q (w 0x844ab40278456 0x844a940038006 0xe006866b0006 0x107a006c1c70411) (w 0x860918011032a 0x2c4416782d10abd 0xadc2a385f10dbe 0x19e07d80c1105a)) (q (w 0x2de28684bf0f7d 0x1472068c2f90dcd 0x33bc65f80fb0abe 0x73c57b8c1306b2) (w 0x16b412d82e681af 0x1b9c37f86fd0c16 0x5146e682ef13b2 0x235c5be85590efa))) (q (q (w 0x282072c003119e 0x2863018a5b04ba 0x18fc36982bd01a9 0x19d424c843f14b6) (w 0x1e94797870b08c6 0x233c3be831f008a 0x13a022c5710a4e 0x125433a8699031e)) (q (w 0xa3416287eb0c7e 0x3d242e8404f8e16 0x289c3fd8bbb00c2 0x114100804f118a) (w 0x230423b888d01ca 0xe4467868f0ab2 0x116001877d11ae 0x19d4687826b160d))))) (q (q (q (q (w 0x2fdc24a86ff0c3a 0x23642df8a370c86 0x230401c85710a4e 0x23141b1851880c3) (w 0x3ea06ac00311ae 0x3545dd80e7862a 0x14bc0d88d6b04be 0x11407280610b46)) (q (w 0x235c46082170ab2 0x11600188d9119e 0x18643858b831795 0x1df418f88a71e5e) (w 0x35644688c7119e 0x2a4c36f8b1101a5 0x16b405f8ae881fb 0x3f436e8d070ba2))) (q (q (w 0xe446080d50402 0x18fc4ed825d111a 0x235c6da844d14b6 0xc46788c70efa) (w 0x35bc14d812e81ab 0x118c33a88c30ad2 0x229c3d28f2f0f0a 0x4be460803901de)) (q (w 0x343a098c70b171d 0x2fdc5dd861d0142 0x4bc1008131118a 0x188c2df80391182) (w 0x2df406a80ef0ae6 0x39452d863f0cb2 0x233c02288c7089a 0xc46b88d90efa)))) (w 0x8b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8389091381),(1,253),(4,218257487577106),(5,905329640121507961),(6,252227970163589155),(7,1349348908425576101511832735243608181470191646),(8,13825851550),(9,2515288684753323362628344580816932),(10,13557252186),(11,1801456345233416210),(12,314467902954639472266469163032),(13,10846928737761728200743),(14,68726724927533),(15,12483231795),(16,633893309792395880102490472622),(17,101553901260615070033190937),(18,2576145825245838095045209780183074),(19,3505255215657927327774),(20,145140366901257),(21,970568566919503684163866918930),(22,1787979635305668659),(23,76171108344352201986302108),(24,8301994212053134778540),(25,905329640121639065),(26,21103583763936655855933742718262738974),(27,118761551470749),(28,1474617),(30,145138219417609),(31,145140367032329),(32,13423018121),(34,1085491217334706228),(35,13423149193),(36,1067471873238204571),(37,4685954936511499026473),(38,8892235973167320187033),(39,596758131629395814774006079613),(43,224855228514332),(47,13691617436),(48,4888642614308010456073064071725102),(49,68725181661261),(50,8892393622245230207066),(51,2535531482996243707865330606112793),(52,1013427027637010588),(53,242661940399106091659307532316),(54,3680006817038777239257711377067613293386104853),(55,222656339492894),(56,65289853013548929068187683),(57,1135023667752558628),(58,129205167046746),(59,959373385405841557),(60,83571340419129),(61,959378883769442473),(62,8264546704726631612472),(63,1062978718434410586),(65,53881774465043),(66,572025879736836155),(67,64382458077957500022628501),(68,218257487732787),(69,2066283063374180982803),(70,869297544567799967),(71,8892393622246438428762),(72,508957890351538224),(73,128657088340052),(74,562985691710423069),(75,13020446739),(76,279253966913708051),(79,193134968582668701063782391838),(80,255045269579580267613238132764),(84,8892344070555641061536),(85,39881627104113766714143573863541588128),(86,64079857656638373778096279),(87,15101149274),(88,21103766325435267763936399976200331314),(89,7158151941202637955222),(91,1058467970773434458),(93,3615944689500274851893),(94,4611938249146934468633),(97,29621818837829559215472668),(98,1058467970773532762),(100,683368291194011359987143745544),(101,873797844385079445),(102,33854018603831621241389086),(103,7158151941202839290006),(104,37782916701988041538207772),(105,28110661581325671726383132),(107,562996686424023081),(108,72844569826326987182211224),(110,262472910405691960556521971742),(111,116558635663509),(115,314467903175991397249660059676),(116,574468258713343456373684510871),(118,1013428677709987930),(120,2008169023540219681743914255351842),(121,12396716462477425541128),(124,77380144655278989490167977),(125,213310356422684),(126,309514631640241454975495241753),(127,216059135492124),(128,4685738737890257813528),(129,1071986469458518211),(130,217708402933788),(131,255045269911666702983866146846),(132,7527140876318724554900),(133,7181017129),(134,222656205258780),(138,999905780777066586),(139,1824026574669226028),(140,869297544567791780),(141,105561572974649),(143,6107603021),(144,4685878354426844373048),(145,113262651236539),(146,87421711769690),(147,29621818896375254859661340),(148,1013432525530710106),(149,102814874558554),(150,14499703851817747701829),(153,596759038692803501859083378849),(154,6166129846188831387078019269328925),(155,62129655570511),(159,405634195730033641538934247168167706394659),(162,15704498285),(166,633898146676455130863257477283),(167,130306625151181),(168,12027741060702021165091),(170,1062978718099087530),(171,20605305827016225989591497082767949852),(172,554655173086694864564186710164),(174,36573806365389781033361430),(175,8892393622247579279450),(176,999917877955067994),(177,123158188204089),(179,129207717453914),(180,4685878351127973838878),(185,954869236425367636),(187,279805581854648817421729906716),(189,864794495098929322),(190,39880612716204379099719544120547983416),(192,118761550872674),(193,122608902725799),(194,9445746397715199762592),(197,1297054836638056472),(198,1297106515966304284),(200,220457182003228),(201,220457316237342),(203,224855362748446),(208,3615944675205281366052),(210,213860246470686),(216,68725584339004),(217,8389410861),(218,129207516110938),(219,128651249590331),(223,752701396206816400304110895136),(226,33852800929542432855785502),(234,972894630990749858),(238,7121285485099551572116),(239,8190926375361767235639),(244,118761550872679),(249,10846928735012546469922),(250,8523096095),(251,10847144912193109418018),(252,68726053838893),(253,129205166997671),(254,8892344059558712557721),(255,11678310562),(257,65289853135151067010867236),(258,1787982934243164194),(259,32644133436415625268699177),(261,25390246369237135664635928),(264,5111761499349125176957632762806421),(265,138554169589830),(266,38386715465951710930157614),(267,69825901027375),(268,117111478722713),(269,571992890830946335),(270,191869879681052),(272,15705309376),(275,1765480880501809182),(277,217708537167902),(286,215509513912350),(287,1058459173606678686),(290,959372836052836505),(292,213859441066002),(294,1062978718233084015),(295,11216192389155744219176),(296,572025879736967271),(297,1765463285496799278),(304,216058464321554),(305,2251540603391880423469506143387666),(308,3431499767861028945948),(309,72846562344939210748952666),(310,414381198463623194),(314,38386272807148185243189276),(315,1182062007975449688065839053446148199844896786),(316,138553029468284),(317,571987942156083236),(319,1342104577746755623),(321,8855500134099086581850),(322,72846082607973014214877320),(323,7890132182085562280318734962982933),(325,15704358948),(326,8892393616748611903657),(328,1135039056016539742),(329,1400999),(330,103366643802266),(331,8892389092256921264297),(332,1058448728514576447),(333,1071986469458436186),(337,918840439607877802),(343,752705931449748067019622023208),(344,11216124826914795126824),(345,11216124835161333678124),(347,213860716535842),(348,129206375006298),(349,633887567320965733768578203806),(352,72846340749793457857699976),(355,1053912139846656059),(356,216059739791394),(363,54431530131476),(366,118779101842672837326028818),(368,954873080219271266),(371,28714792440736857998065692),(373,1765453939245310007),(375,15704498268),(376,14647097645578318176293),(380,32643801340972504824741916),(386,71335294236807156456661140),(387,449221575695813872622077860534568731607079),(389,8892344070555909496985),(391,8892344063958369771673),(392,37480832969676653485981724),(393,17115798347196684209494507446642032677),(394,14352138903129663479854),(399,864790095777169460),(401,8670884051483536875610),(406,2693472359132130754585),(409,459418293644992553),(411,544964695325745172),(412,544971292596912173),(421,7859177769894965215396),(428,68725181423645),(434,3136257270044453732370),(435,2804202359321729925138),(436,869295895300382889),(437,105564391546937),(442,463906499908272173),(448,8707921654269074694314),(451,1085491218744877209),(458,7969952806080502579356),(464,72846082585455016682102953),(468,112162871140533),(480,59380205166659),(481,14228742341),(482,218259165700130),(502,8781713157804919529667),(505,68725584339017),(514,12885884991),(515,131956428742765),(519,25692477869176789232009237),(520,123708951306390),(521,138554572800064),(522,2576143350272859847990536810676254),(528,2804202367019250974748),(534,1751970081485447198),(540,27808430166948362624114706),(541,13624737991),(544,684616420713570361),(548,8633886966795356438570),(552,9298240005717272100988),(553,32946032777861764011687964),(556,22971952030670855738851349),(557,97926607328967565196673060),(558,26106159122),(559,29622040230280892342616092),(563,27505866598602031528951835),(564,1468216364308684866),(566,954873080219271271),(569,129206509404355),(572,69827377897575),(577,102262635290706),(579,38387527320874626991898654),(581,27808430139939960274649122),(583,77379554490087315307069596),(584,2576175537016149575729394666184748),(585,12886147129),(586,132507057873052),(587,427891447858315294),(589,2231320097742512609024502369943589),(590,2576175530366135190105703913529388),(591,22971952030670855738851356),(595,486422848375021603),(598,4464404833902310891568),(599,72846451614928575923609761),(603,129206375243866),(604,4575211414528438140956),(605,4077244706686494667585091468992662),(606,129206509461594),(607,129206240960602),(612,1486240109874995269),(617,382851602958426140),(618,85232664893609171287957532),(632,98530848909374491195924546),(634,68725584076829),(637,572025876515315765),(640,1058467970773516378),(641,37480832969676653955743772),(645,122059347935322),(646,14899822682),(650,1513254010252525640),(651,1513271052884099148),(652,2576175533086734860636024220344372),(662,22971509232241996432949276),(669,68726725189715),(671,1058449279075852442),(682,68726658072629),(684,8389451853),(688,4686036011200463487029),(690,105561639927871),(691,14462819362624118571073),(698,314467902696331008740203765790),(704,864723567806701606),(707,20771439044072180629806066366402510876),(714,122609170866266),(716,14899429466),(717,15704358980),(718,1135017063367745556),(735,15101321306),(736,123710025097306),(742,2576101250941131395784070798860322),(743,46734747664413),(744,38388006922696549210505244),(746,596759038692803510105420464289),(759,56630956286002),(761,58829979541554),(762,58829375463459),(765,72846082535912671599206553),(766,85232590976020240381853719),(771,23576414949485369715179550),(774,9298240005711567224874),(776,1751961284318208030),(779,14352138905328686735406),(782,572006634860429342),(785,68725584338968),(789,123707608784986),(790,71637525696214962529476771),(791,9298113881829974696000),(801,8302034751047790207129),(806,3431499767861364490268),(819,4686036011200463429685),(823,125239032658703183214094897747641415933970),(825,9298240007917838893258),(831,242661940177835235316827701276),(835,138554572963924),(836,15704457325),(837,68725181620297),(839,69825901379663),(844,132507192090782),(845,3357681261968605069340),(856,4686036001303449288732),(859,14352008288844261113915),(861,2877989338365145890834),(864,167680623869980),(866,16913400032),(872,3431499767861029085228),(874,1769983380348567580),(875,111063157874778),(885,918837140468916378),(904,1053912139846967337),(906,869297544567791779),(907,128651384258622),(908,12433546905177393946658),(910,181974409265182),(916,499930348655099951),(917,972894630520987810),(920,33551196717980477080977436),(921,1062978718233223341),(922,815247751231381667),(923,3800308532600990146585),(924,2576138398814971036839143815856158),(925,3186987),(927,14314907603774008893458),(929,3252501),(935,4685936897923129565206),(936,3219739),(941,72846082666519809907663001),(943,138551351017535),(948,3219755),(949,3219787),(950,3680006813881576788103724478474304666730725397),(951,138554572243055),(955,3800358079344857653273),(957,3219805),(958,12080406580),(961,3219773),(962,4685738737890257870872),(963,4685896383120481574938),(965,5192893617573557325512256091717806),(966,12886425663),(967,68727060783189),(968,267420438916577909089035952156),(969,3252549),(971,8892344070555104092313),(974,3252551),(975,963150901760694301900329451550),(977,3187019),(980,972894630185443493),(984,185272138743826),(988,972894631259185314),(990,1058448727910678691),(992,6577430605),(993,77380144799395826833367193),(996,1080947481573720121),(1000,8301940156211544694937),(1004,77380144857965714686615757),(1005,954832398624464987),(1007,69825901109295),(1011,4899495972),(1013,8892402623947866644649),(1014,1135017065582338117),(1016,69825095778335),(1017,68725584134173),(1018,68725584175133),(1020,292764765661798420),(1021,8389140525),(1022,69825901060143),(1024,128657088438356),(1026,59379332751380),(1029,1058449279075770522),(1030,59380540481577),(1035,562999986905161787),(1039,128656283131976),(1040,1076465876675813546),(1044,1157557611157856458),(1046,30789882634260),(1047,11275321414),(1049,274750365541539848),(1053,105565599555678),(1055,8389484612),(1057,128651317190724),(1058,105565599555694),(1059,12483084382),(1061,116560715481151),(1063,918840439607877786),(1075,69826572116015),(1077,828761844487045181),(1080,101167217483883),(1082,69825095802911),(1084,13893099706),(1090,490928097269751840),(1093,92369178271801),(1097,138554572750906),(1212,12886376505),(1214,954829647093637161),(1219,5503410211),(1221,123159531028549),(1222,68726725025845),(1223,68727060570165),(1224,69826370822199),(1228,11073847394),(1231,116561655349317),(1232,131955422748872),(1238,1062978718233223331),(1242,3800308533151081578537),(1245,92367433441337),(1249,60480320782378),(1251,5719867316703198281584906588340252),(1252,68726859587658),(1260,7248601124),(1261,53881774612516),(1263,12175328522440708546626),(1265,6912770084),(1267,69826572509246),(1269,77380144655277889508679840),(1273,68725651284027),(1275,1135039060915511368),(1276,68727060881444),(1277,8523472958),(1278,122608432963758),(1282,8523489359),(1284,113262516822174),(1285,69826572509222),(1286,6912786470),(1287,7382818886),(1292,252231819259576340),(1293,8389533788),(1297,77380144655278989020307616),(1299,69825297129527),(1301,69826370871351),(1303,508953492036362281),(1304,1153054010859258063),(1305,50583239729188),(1307,8892344075503443386521),(1309,9445746397715736567965),(1313,68725651284021),(1322,572015983460884535),(1325,7248601156),(1330,8389484604),(1331,7181344845),(1341,1080933733517140009),(1342,68726054035529),(1343,69826169856038),(1345,69826169856070),(1347,69826572542046),(1348,8389484580),(1352,131404995027042),(1353,50583239802953),(1357,138554169589859),(1358,270246767524913172),(1359,8633913994991197044797),(1362,60480052191267),(1363,495452590436704297),(1364,60480052191273),(1367,9445602263834016809135),(1368,77380144655277889911382176),(1369,59380540547113),(1376,4612172451722599923777),(1381,13221331042),(1382,1135006073419169829),(1383,69825297080375),(1384,69826169856094),(1386,69826370871355),(1388,869297544567824553),(1389,62129319616557),(1391,6912884786),(1392,122609439637699),(1398,8855004677660023103561),(1400,68727060938832),(1402,68725651283997),(1403,46733002711075),(1404,508966136890007593),(1406,131949852074093),(1409,53881573171253),(1410,1917027),(1415,4464485897595689050132),(1416,562996688168656921),(1420,571990141984759834),(1421,11953976594708134690852),(1422,7382818854),(1430,562980743304069149),(1437,8670888555083097137327),(1440,8892402629444485013660),(1446,131400162877499),(1447,69826572542014),(1449,69826169856062),(1451,4464440855001540362265),(1453,959372835851509917),(1455,1071985916682657955),(1457,279255616248537126),(1458,92367097372725),(1462,14227890260),(1466,58830784667689),(1470,8523669551),(1472,1085491220154228929),(1474,571989592027619350),(1476,572015983460802601),(1477,292763116193030185),(1485,30830486434547406045691932),(1486,69825297129531),(1490,69826572542026),(1495,544967994061987881),(1500,69826169520175),(1501,68725181521949),(1504,571991791252185129),(1507,68726054101069),(1512,138554572472344),(1513,382838407678042141),(1514,1071986469458256035),(1516,59379332751396),(1517,1153045214162067615),(1522,46734747705364),(1525,1135009369202589759),(1529,1153045214564450457),(1530,1134975281523138596),(1531,105565196378164),(1534,128657893859388),(1535,544968544220520489),(1537,128651384258671),(1539,765704306636906655),(1544,13503521126143666995231),(1545,8389042221),(1546,8389091373),(1547,68726389317673),(1548,138554572701748),(1552,16913399862),(1554,123157785600094),(1557,8855491103255029588023),(1561,98966449619093),(1565,1080969472209035328),(1575,50583642480708),(1580,13624737989),(1582,60480052076579),(1583,499930348118155272),(1584,8633977015148269445156),(1585,69826572410959),(1592,1135039055815041086),(1595,1085498367852109997),(1596,752701396169895883961522225160),(1605,8892344072205176938656),(1609,481941791085076530),(1611,69825901322319),(1617,544968543952085028),(1623,15101239492),(1624,5503361059),(1634,9297969753449839820898),(1635,103366643630143),(1641,15101239444),(1644,9445746397715535241369),(1651,59380205002793),(1653,698225990808482368784529850389),(1655,68724644552745),(1658,1013431976446263329),(1659,563000536661114930),(1660,1085497268340482223),(1661,69823149367319),(1662,571987942693027887),(1671,571987942693027871),(1672,4464494904794943995929),(1674,869299194237984938),(1676,68727060471853),(1677,138546787500102),(1683,68727060734029),(1687,2398355983549021437997),(1688,68725584338964),(1693,490946789235949621),(1694,131405465313438),(1696,69826370871343),(1699,9445818456959444754633),(1703,116561655300165),(1707,69826572197935),(1714,118761551470745),(1717,68726725238869),(1719,1071986469458370723),(1720,68726725238861),(1723,864793391425962076),(1725,56826302738908812119932965),(1731,68726725025851),(1732,11476992165),(1735,1153045214564884640),(1737,571989592027619366),(1742,8892344059559786389657),(1743,544964694386090003),(1745,4612194984565821554741),(1748,123153422950441),(1752,563016477566214173),(1755,572023676820955167),(1763,60755311630180695435149465),(1766,1053941277374930996),(1771,8892398120349648748704),(1772,15101321390),(1775,737844302162181460226912567322),(1776,1013427027838517396),(1778,2367765),(1785,463901551501918253),(1790,954855486892179495),(1792,112163139592379),(1799,105561236906009),(1802,112163139592373),(1819,14295670937),(1824,8456618022),(1827,105565935427742),(1834,1135039063197188164),(1846,1053947874444312638),(1851,72846562344933714600403120),(1863,138554573144173),(1867,16913399928),(1868,131957099831356),(1869,102265185853589),(1878,1135035757481656431),(1880,1135035760233144444),(1885,4464575970687882510377),(1887,837768495127003228),(1888,71335294173757310892351652),(1891,1062978717293699247),(1903,9298023806541174374463),(1910,4686017986905946644521),(1913,1135039060378640448),(1920,846777897163530409),(1925,129758144315567),(1936,123709353795737),(1941,105565599891582),(1943,6641584531752889368628),(1948,1053958872312569940),(1972,1153054010859307209),(1975,105563922063512),(1979,69825900961833),(1980,9445746397715199697055),(1984,5192893616666457123424463413010607),(1987,68725181472797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2460513 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f1c07d82b7024d 0x226a06acc1306b2 0x17940318cf700ce 0x2bdc06a86d90db6) (w 0x3762033cc1306b2 0x149c7b485e3095e 0x1f042a540e58ae2 0xfc419810506ca)) (q (w 0x73c0e880090e42 0x20c2988b0f056e 0xb2c36f81a115ee 0x257c47780c10bca) (w 0x11dc03380031146 0xd201fc0450072 0xc2f288bd159a 0x19e57b80d4806b))) (q (q (w 0xc3c02681831b39 0x1364bc8b65146e 0xc060c2cb11dd 0x23bc6db802a824f) (w 0x49c36f85330592 0x1340778af70d1e 0x25d44af80030bca 0xe1c488402b8006)) (q (w 0x22a2093c8e70cce 0x7cc5068463061e 0x4342e887651b6e 0x17942ac8b7d0d1e) (w 0x304c1ac80d7024e 0x23c206bc04d15ee 0x4be36f81278596 0x304c1ac80fb056e)))) (q (q (q (w 0x39da098caf7178e 0x179409841538cea 0xac02680d712c2 0xf2015c045007e) (w 0x122c079814b1a22 0xadc02987210f5a 0x74405d86dd09a6 0xf64ed81cf0392)) (q (w 0x24ac3f6895f0bca 0x103a01fc0030d46 0x17a45f2868b1826 0x113401e86d90bd6) (w 0xe457b403d9246 0xfc01e85e501aa 0xae35180450056 0x176c2cc870b1edd))) (q (q (w 0x16fc2b885271ed2 0x4ac24a8064807b 0x11fa022c599007f 0x92428b844308ca) (w 0x13602b80fb0f66 0x1254032c5bf02bd 0x238205dc13909ea 0x304c05d85d11b6e)) (q (w 0x23dc2aa89350d1e 0x232449d89330002 0xac5b6893d0006 0x304c1ac806a8057) (w 0x23b2035caf70dbe 0x2206ac8d50596 0x14cc298810515ee 0x2f1c46a835915be))))) (q (q (q (q (w 0x304c00189710bca 0x35400188d512e2 0xe4015893912ba 0x17a403180f08057) (w 0x255206ac6d90bd6 0x1b7403540d78006 0x354033406b8db6 0x35c033cc1300d6)) (q (w 0x24c2035c02b119a 0xae01c806b0056 0x1ae0b9800111ed 0x356001802b1831) (w 0x5dc0838bd30c0d 0x2b6c5be816f09ee 0x1bfc68d86fd0bca 0x25b44ba895f163a))) (q (q (w 0x19c078c0030ede 0xac06a803907f6 0x94100803480cf 0xf641ee8497001e) (w 0x1bfc2f287df0d1e 0x257c07886fd163a 0x2bdc3b7896d12ea 0x960018c1912f2)) (q (w 0x15642f2868f0939 0x304c48a896f12b6 0xd44c78412806b 0xc60c8979004a) (w 0x164a012c02b00ce 0xcdc255809b0b72 0x339c03588ae806b 0x263c327890b16da)))) (q (q (q (w 0x94464893b126e 0x2bc2012c0030056 0x19e11e8227140a 0xc01580251d2d) (w 0x1d0c0c680c8804b 0xae07f81050eae 0x9a2035c2bd0021 0x52c30087c104b6)) (q (w 0x83c23e87908193 0x96c15486050d66 0x355c43a81a481ab 0x169c06a849f01f6) (w 0x1b9c0a58c63010a 0xaa06aca1b0c9e 0x17f45c2402b8076 0x154117839907c6))) (q (q (w 0x1da43c1877b0b5e 0x17ac68780670ea2 0x193c06486db0bce 0x8742d940558296) (w 0x5240a582fa80cf 0x17ac5ab845a81e3 0x8240fb80070416 0x3ce0e7827b0566)) (q (w 0x8f41e285b70829 0x328c6db81e50dc6 0x191c0e780f30412 0x4143c9876501fe) (w 0x196408687790566 0x19a095c65b09ea 0x350430b406781e2 0x21d428180fb085a)))))) (q (q (q (q (q (w 0xf6c2db86ba8263 0x9b41ff858d0856 0x4ec0a086dd059e 0x2a741798603013a) (w 0x19c098838d1a76 0x16dc3c3406790ea 0x36dc50c823d0136 0x3cc13d86d908ba)) (q (w 0x3fc4c681cf19ce 0x4343bc876501f6 0x169c60981050f26 0x376204dc6e50b52) (w 0x31a079c70b1f02 0x100c168818b1bca 0x72c1538b8b05f6 0xec419405180a2))) (q (q (w 0x4c60788268818f 0x18443b98d2f0561 0x2e74256821b04fa 0x3b7c166837915aa) (w 0x4ee0018919120a 0xaba0a0c3db1771 0x2c6c57886b3039e 0x1de43d787930a2a)) (q (w 0x169c08680ff020a 0x318c4c7864f1436 0x6920afcd1909ea 0x1b6436d845d006a) (w 0x73c673827b0fce 0x19546b840358f46 0x13240b7871c82cb 0x2a1c5a7828109e6)))) (q (q (q (w 0x259c72a860d174a 0x2ffa0b5c0030d46 0x19c24b41718706 0x19040b78bc10c0e) (w 0x1bf437f8aa716ea 0x1a3c5be8ead12ce 0x278c26b85e512ea 0x140a033c00312be)) (q (w 0x4a0b8c171175e 0x1a8c0b883fb0182 0x2b344f184d70c36 0xc46b88bd12be) (w 0x14407a820e8027 0xe2c15388850ff2 0x1460cb87cd0cba 0x2464028887500c9))) (q (q (w 0x1a8c0b889050026 0x2df431f88d70a72 0x278c26b85e50d1e 0x186c4af88bd159a) (w 0x3c30340138006 0x1bf4214816f0aea 0x283c4f38a0b154e 0x4c4b68a7b0ede)) (q (w 0x278c5be868f00ce 0x235c0128539198a 0x17944ba8acd117a 0x1732009c00312be) (w 0x1b9c4e486ff06aa 0x7ac0f38a5b101a 0x373458e86fd0892 0x236446788d1114e))))) (q (q (q (q (w 0x155445b4051828a 0x1440a28b0519ce 0x14600980250a72 0x2302032c70b01c9) (w 0x236446788a71dda 0x1704257801080cf 0x1c2c3158d470152 0x31dc51d848e8153)) (q (w 0x19d43ec8e0101e6 0x1c2c07286191e5e 0x942b588cf0efa 0x1842dc858681eb) (w 0xc7c7978a27012a 0x305c30d88c117ee 0x23643478b7d114e 0x1fd407d4061918a))) (q (q (w 0x1840768171862a 0x230c2b580f5118a 0x156460b8b7d00ce 0x23643be88cf114e) (w 0x14400980251832 0x4ac04d40618006 0x73c072827b01da 0xfec3518539116a)) (q (w 0x1aa033c56b0e16 0x1a6436686cf0a3e 0x15ac5ed406b8e16 0x724172845e8137) (w 0x2764373813904d2 0x1ac31f84950dca 0x156404d80650c32 0x14e438580670bca)))) (q (q (q (w 0xccc52140679826 0x237204dc911116a 0x2ec35880f59b6e 0x40e7820311e6) (w 0x1ac2095c56b1826 0x22b405d838f0436 0x19c04d812b1156 0x19e6098001004a)) (q (w 0x3ec631803502bd 0x73c67780f104d2 0x256c45a864f1436 0x36dc61040359826) (w 0x304c27a86b10137 0x12dc15140bb8006 0x1d4286824107de 0x224c05dc0bb0b7e))) (q (q (w 0x18403380350002 0x14e400980510c36 0x4c2078c003004a 0x3c461d8a4302e2) (w 0x2df42ac88b9039e 0x14e4033803508f2 0x304c028861b004a 0x1aa01ac01300c2)) (q (w 0x2a431580678c32 0x24b423d882e8153 0x3fc3ba80e518f2 0xfec38580a909ea) (w 0x33bc00089071826 0x25bc559863f13c6 0x258445f81cf13f2 0x246c2b582028153))))))) (q (q (q (q (q (q (w 0xd445f81cf0152 0x1840288013004a 0xb2c55282048027 0x5bc115849711de) (w 0x3ab437e86ff006b 0xc4af89750d1e 0x1866f9865c80a3 0x197436f83c10111)) (q (w 0x65c11587cd078a 0x7440e4895f0bca 0x36dc47740a98006 0x13342ff40f18006) (w 0x1f0436f8b0309aa 0x1d541e280530896 0x3c40c9822b0152 0x186c4af85e50392))) (q (q (w 0x182029c0030d46 0x65c11587cd0112 0x180c3f384d701e2 0x1a3c5be805313b2) (w 0x1a8c30d895f0bca 0x19449580ed0006 0x1bf2029c0030ad6 0x25b43b789e7006a)) (q (w 0x2df4028868f00a6 0xc4af85e512ea 0x180c0a38310806b 0x20b419c82f313b2) (w 0x14e2f282cf0392 0x8ac1e280c10dbd 0x1a3c5be88d710ea 0x18600189190bca)))) (q (q (q (w 0x1842df80450275 0x186c46b86a300a6 0x3a029c0031232 0x1bf40b783d9013e) (w 0x25b43b789e71416 0x14401a891900a6 0x8040128b7d0d1e 0x17944ba88d70026)) (q (w 0x582007c00312be 0x15ac2df8cd91a8e 0x233c2aa8958806b 0x14600780250a72) (w 0x14e46c855512d1 0x2b443808cc7153d 0x14c1bb86b10b72 0x52c2a887c31866))) (q (q (w 0x10fc12d86d106ee 0x296c4ec87c10dce 0x14e42b580510dca 0x2c143858013004a) (w 0x3802028c00f028a 0x14e38587c30616 0xf12030c2cb11cd 0x18436f807180e2)) (q (w 0xe8c0798dd680c3 0x27e2b584950336 0x18653e80610209 0x17e407d8d9f08b9) (w 0x22c47340a98cb2 0x3ec3ac845d031a 0x2a437285a70322 0x13c491856b00c2))))) (q (q (q (q (w 0x226c27a8c1307f6 0x9400088fd00a6 0x258446780510026 0x12dc15d4061801e) (w 0x166400a85d50b82 0x23f4315803f0d32 0x3c467800100c2 0x14400982c50e16)) (q (w 0x174413a87f080c3 0x30542f2868f0ab2 0x2a61c487f28117 0xfac46040c18116) (w 0x123a076c5b90e02 0x3842b4843b0e66 0x51c0a180f301ee 0x4e42d486e906ee))) (q (q (w 0x3c604f856b0e16 0x223407880ed0ba1 0x1a3c02788c300a6 0x2cea027c0c10bca) (w 0x27c73b878b0a4a 0x1a6438083cb11b6 0x17440ad85b91b6e 0x1c2c060804f09ea)) (q (w 0x17940d9868f058a 0x1c2c0078025006a 0x13e03080510026 0x10d2038c6dd00e1) (w 0x1342218465094a 0x32c436f82d10112 0x1794351810500e2 0x229409380bc809b)))) (q (q (q (w 0x1c40fc804c80e3 0x15ac032892d14fa 0x1794000890700a6 0x144009800f004a) (w 0xd402788d900c2 0x164a026c0250e16 0x304408e8567094a 0xb4404485b70dfa)) (q (w 0x86c1ed86df1736 0x80c0e48561078a 0xe3c69d8a650002 0x45c3ea810501fe) (w 0x196427a81910eaa 0x942b58c13131a 0x13e46789110d46 0x18ac09c869904d5))) (q (q (w 0x18fc32c804f04d2 0x263452188fd12b2 0x14e40008a651826 0x233c488838f004a) (w 0x13e026800f12c2 0x231427a80f50ba1 0x2df42ac81b302e2 0x1ba2028c5e50d1e)) (q (w 0x1bc1c98779026a 0x17943478b7d0d62 0x25436081be80a7 0x6cc02981f507ba) (w 0x1865be85590bca 0x170438082990021 0x18ac01f85990b6a 0x42aa88f31226)))))) (q (q (q (q (q (w 0x14e40288061118a 0x4ba028c6a30402 0x15ac10181c9078a 0x17940d984f5020a) (w 0x23c2038c98d0cb2 0x196403882691b62 0x236448d898d1486 0x13c2f281b300a2)) (q (w 0x4c0128539009a 0x26c113404d801e 0x3fc3bc824f0d5e 0x304c1008165021a) (w 0x1b9c0a58961131e 0xc4ad8a1b0c9e 0x48c5af8096809f 0x1dcc25f84bd08ba))) (q (q (w 0x1acc33a824f0ce6 0x32432684c715e2 0x1b9c0a5804f04d2 0x263c3278a1b1876) (w 0x8044ad896112b2 0x155400088931826 0x258a027c0030a72 0x444984790176)) (q (w 0xc02785390aaa 0x52c34d86d080a3 0x27e437387c10392 0x304c3278a1b1b46) (w 0x14461d40718bca 0x13c038896f00c2 0x804007804d1832 0xc01285390026)))) (q (q (q (w 0x4e0018955001f 0x2332026c00f1299 0xb2c472404f801e 0x1ac46db88e480a3) (w 0x17940d98051165a 0x1c6330808e80a3 0x142044c03f109e 0x7c47204051801e)) (q (w 0x1444ab408f8e52 0x3c009804d009e 0x4e00188ee801f 0xf143b881c9027d) (w 0xb2c2f28105021a 0xd63858034809b 0xfc04483230029 0x14632d86d4809f))) (q (q (w 0x22f2044c0031209 0xc49540978006 0x2ee00189748137 0x25b205ec00312bd) (w 0xc49d40ed8006 0x3d600188a281e3 0x25c2086c0031231 0xc38641178006)) (q (w 0x49e0018966823b 0x2faa095c0030e1d 0xc747412f8006 0x4d60018e548263) (w 0x3a5a09dc0031d61 0xc756413f8006 0x57e00186c48287 0x30820b0c0030d0d))))) (q (q (q (q (w 0xc5fa41658006 0x5e60018a9a82ef 0x16720c1c0030fd9 0xc31741878006) (w 0x63600189f68313 0x1d7a0c7c0031de5 0xc638419f8006 0x68e0018bd08343)) (q (w 0x1ca0d2c0030edd 0xc10940738006 0x6a60018278834f 0x842017c003005d) (w 0xc20941ad8006 0x6ee00184508373 0xa420dec0031125 0x3c4a940038006))) (q (q (w 0x13602686de837f 0x447682cb042e 0x196432d861b0b52 0x70e4ae85e5022e) (w 0x1320e4cebf022d 0x13610b82cb0bca 0x257430d811709ea 0x70c0e488ed06a6)) (q (w 0xd432c865b11aa 0x3c08b864f12d6 0x45a0e1c025037e 0x16a402640018002) (w 0x1b9430d81170b4e 0x45c00e895d11da 0x3c46a80350002 0x4fc0e18025037e)))) (q (q (q (w 0x2592000c00f12e6 0x14e446a81170aaa 0x60008025001e 0x7604086970f15) (w 0x25cc08b84fb11d9 0x3c46a8001122e 0x3e2da8cf48003 0x1c2c29385c70309)) (q (w 0x1c2c6c74025832a 0x271a026c5c7032a 0x8f426b84cd0ea2 0x59c008408182e2) (w 0x277c03641678c56 0x6161f387f080db 0x377a0dfc5bf0a01 0x16a407d84670e76))) (q (q (w 0xe400041c38b4e 0x18201cc2df0003 0x6f447e89070d46 0x253404589568393) (w 0x253a0e5c6e90b52 0x20e7c00110e2 0x156c02441d19c6e 0xae40da80151e16)) (q (w 0x73c03d805d096e 0x2532024c0010686 0x1244ab805d8182 0x1f2024c8fb121e) (w 0x72c1bf83fb0f1a 0x80402481c906fe 0x22cc77688e48093 0x12447d8957129a)))))))) (q (q (q (q (q (q (q (w 0xd4479404981ae 0x1f602481bd0392 0x316403d803d1875 0x3c842df850d036a) (w 0x72e000856b0a9e 0x4820e9c1450b35 0x10fc0e981cb06fe 0x3162090c56b0a9e)) (q (w 0x193c286896f007a 0x16fc090896114b6 0x15ac2a7843f1e42 0x804024807d0002) (w 0xa4c1268b1c807b 0xa3406c8c5903c6 0x180c31f81450382 0xd0c2f2843f14b6))) (q (q (w 0x1e5c2a78001058a 0x1a8c03088f300fb 0x8040de88fd120e 0xda424741218002) (w 0x256c1a1870b0b6a 0x15ac01b8911108e 0x299405841cb8002 0x72c16983e306fe)) (q (w 0xf404280c111ce 0x2c6024856b0242 0x7a203ec07d0001 0x2a240e141cb8c9e) (w 0xc4c0f7837f13e6 0x1f43c685811236 0x17bc0d981cb12de 0x258447882d30bca)))) (q (q (q (w 0x15ac090803d0162 0x244201ec0390092 0x34f406c407d8182 0x1ea40ca8a311cee) (w 0x3e45118525029e 0x1e5c1a1856b0742 0xe52058c001058a 0x48600081db03ae)) (q (w 0x343c36f81ef004d 0x4c1698acf1b26 0x179404487fd0d1e 0x9e01e80bd0176) (w 0x125403580e50c31 0x22ac385804b11fe 0x15ac01b81bd11fa 0x5c201ec00107f6))) (q (q (w 0x1564025cb7d182e 0x53e47e88ab11e6 0x3a6c0ec8239180d 0x12fc2cc803103aa) (w 0x74c28681b518b2 0x16fc2a9854f087e 0x23d20b8c0010ad6 0x9444881c5065a)) (q (w 0x325c0f68c1702b6 0x236c351879716fa 0x6f447e88ab007a 0xf6000817107f6) (w 0x38c11e85f304c1 0x16dc67e80cd03ca 0xb4c4c88d93170a 0x22d447388470f0a))))) (q (q (q (q (w 0xf404281850182 0xf6013804902e2 0x75401781d90695 0x6d462c84bf0062) (w 0x153c21f81d30a1a 0x20ec2da856b006e 0xbe00088450cea 0x35dc1bf85851631)) (q (w 0x53c060807d11ce 0x12401e883b005e 0x34004402f804e 0x10c405281c50456) (w 0x2a9c36f83e109f2 0x305c4da808f062e 0xfec16985e503da 0x241c45f882f0396))) (q (q (w 0xbc4b08f2b11e2 0x3601380490ad6 0x4c09782d31d75 0x2f404480bb012e) (w 0x1ada006c027001a 0x1b4422380fb0a76 0x1b943738a5b0712 0x1b4a013c5e50366)) (q (w 0xbe31f81450d32 0x2f1c37285a3004d 0x2e421c403d8bca 0x14bc2d18d31130e) (w 0x86c39883fc8093 0x16ac60a8b9d15aa 0x1f61bf89f3012a 0x343c24b40859266)))) (q (q (q (w 0x239461282d3011f 0x2df434788fb00ba 0x1764ab894d0bca 0x2fca052c0650289) (w 0x3362df870b033a 0x71c3bb87b10045 0xa140a9849a81c7 0x38c45580fd058a)) (q (w 0x276c06688910082 0x179405288f5089a 0x3f600080390c7e 0xe40d884591a61) (w 0x1b9c2d6849e829f 0x20c0a780fd0dca 0x340de88f711b6 0x17940d9805d07f6))) (q (q (w 0xb4c10a40fd8072 0x364a0a9c8e11096 0x406447810103de 0xb141428f79005d) (w 0x8a0b8c0010e16 0x22a40e387770e32 0x179446f844d13b6 0x1864035815b02d2)) (q (w 0x334020810102e2 0x16fc5be8479014a 0x30401381450c7e 0xf8c0b240238ab2) (w 0x3040a9802302fa 0x15645be868f01fa 0x17400685e508f2 0x33f44fd808e8047)))))) (q (q (q (q (q (w 0xf8c1698847004f 0x188a047c8fd11ce 0x24cc0478c150092 0x8e006802311fa) (w 0x276c0b880e3117d 0x24b44cf88a50082 0x14bc2df80a5019a 0x19644b780830dbe)) (q (w 0x179401e82d30c9e 0x258449e890711e2 0x8e02e800d0046 0xf8c1698027159d) (w 0xb4c36f852f004f 0x2ec07880130bca 0xf600680bd0112 0x57404a8cfb0d61))) (q (q (w 0x23cc46d81c9182e 0x2372024c78d11fa 0x3040a9802700fa 0x1243c6800d16fa) (w 0x2442013c03d0046 0x340248027010a 0x9e01e80230f1a 0xd741af827716c5)) (q (w 0x25404181b314ca 0x17941bf82d30362 0x24f4483891b11e2 0x1e34006802712c2) (w 0x3da2006c03d0046 0x1b5c18240238b7e 0x752013c001096e 0x1da01ec0010aee)))) (q (q (q (w 0xc46f0866317aa 0x428684bf096e 0x126065810e8063 0x8fc11a811500bd) (w 0x12dc25e815b0022 0xa6c31b8635092e 0x20ec4fd86750d22 0x127a02ec5bf108a)) (q (w 0x21601c807d8366 0x3c2044c6231129 0x188c49b408f9926 0x29610c8000812b) (w 0x32ba060cf210001 0x73424f40cb887e 0x49425b810881c7 0x42cc850d01be))) (q (q (w 0x156433805481bf 0x23da07ec5a31261 0x153a080c8f507e6 0x15ac71b8cd3035a) (w 0x1ec00041098002 0x1ba422c854a821f 0x125401341158072 0x73c0008b5b00f6)) (q (w 0xc6a013c00d063a 0x19fc1f1816d03de 0x15647c380190142 0x239461285e50d1e) (w 0x24c44c589571242 0x23ec077800b129a 0x401c80270402 0x239419888988033))))) (q (q (q (q (w 0x188c0e88930804f 0x3401380ef0032 0x646d488b28033 0x1d6c2fd4019801a) (w 0x1c2c01140278002 0x20044ed881e8047 0x36409981c1160a 0xfe437f8a09053a)) (q (w 0x3e40ca83cb10f2 0xc7437383770bbe 0xa14162870b001a 0x1e400080190082) (w 0xd4011804102e2 0x3418e85bf004e 0x322c70a40278032 0x15cc0ce85fb024b))) (q (q (w 0x322c03d41338002 0x36443c8a09032a 0x15ac01b81210162 0x409982c50e16) (w 0x1bf42da8f6880f7 0x2c638587eb0cea 0xcc4054808b11cd 0x1ec05881010112)) (q (w 0xc74013813300f2 0x1092013c019001a 0x3ac0fe82bd024a 0x15cc0ce80470222) (w 0xc74013888b0016 0x400c870b001a 0x9e2e081288033 0x35a03cc00b0001)))) (q (q (q (w 0x4c19780970266 0x22e00c800d063a 0x22c07a83310025 0x25a00cc019001a) (w 0x246a045c10d0676 0x58c00640a98882 0x43419580128163 0x17631f805c81d7)) (q (w 0x188c36f853b1cda 0x242c46e85e505a6 0x30470788f31222 0x34058849301d6) (w 0x361c02e81b68203 0x236c47388e10c46 0x30470781010656 0x34058849301d6))) (q (q (w 0x6402ec78d0236 0x188c4984019801a 0x25c19780128163 0x33e06780008203) (w 0x44600087b9021d 0x68208dc01902bd 0x68a092c0bd025e 0x304094c1650662)) (q (w 0x30608d8019001a 0x19fa08dc18d1259 0x17942ac816d0e9e 0xf8c7c387fd0c3a) (w 0x4be01c83f3159e 0x349c226864f01a1 0x2bb2068c03912b6 0x3467c380d1025e))))))) (q (q (q (q (q (q (w 0x46c06881250175 0x59409481610066 0x80400c800d037a 0x222a060c0010182) (w 0x496060800d03a2 0x5940c6832f01a1 0x58400589bb0202 0x30400c800d037a)) (q (w 0x344458001024a 0x25f445740198182 0x22bc19f88948183 0x3400c805c81a3) (w 0x63c19e81a2801b 0x21ac37340198152 0x13c006405d8002 0x1f040a5807c8153))) (q (q (w 0x5141778b050dce 0x1f601c800d06a6 0x179c0d98a7d093d 0x2ff4490814b129e) (w 0x2a2080c03905de 0x341a981010162 0xfc40fe40a987f6 0x6743858ab1083e)) (q (w 0x3bc03c80a9024b 0x341228345073e 0x49406b40798002 0x341a2839f00f2) (w 0x113408a40798002 0x97c00683530cb2 0x57a054c6e90dca 0x3c040df411580f2)))) (q (q (q (w 0x4960008345073e 0x3182094c00d022a 0x16b42d5849f04b6 0x4a40a282ef1d32) (w 0x9140b983fb06a6 0xe403c8033001a 0x1e3c04a41298002 0x9140b980ef0252)) (q (w 0x4a60008079001a 0x2d418481c102ed 0x4d406b8125030e 0x60c03c8345073e) (w 0x5cc01981290136 0xce000800d048a 0x193c373803900a9 0x30449b88e11436))) (q (q (w 0x11941b34055927a 0x17944f18a0d0106 0x23ac4ad844d03da 0xbe2092c68b1172) (w 0x193c3738bd901c6 0xfec0068353024a 0x16b401c868b089a 0x15408d83fb0152)) (q (w 0x34005824507f6 0x15600080790066 0x22bc49e80c101a9 0x15404a878f0072) (w 0xcc006824501de 0x5aa02ac00100f2 0xe7c08e8aaf00ea 0x15405d80ed068a))))) (q (q (q (q (w 0x2a6000800d00f2 0x194428982070121 0x6d412080aa8123 0x18fc0b385730b7e) (w 0x24425c8149100a 0x3b40788a2f001a 0x35ec51940918136 0x6ec04d81830122)) (q (w 0xe7c054819d0016 0x1540788097068a 0x3412280790066 0x15cc08940798002) (w 0x11c04d8be5016a 0x14bc08a819d0016 0xcc02a80f100f2 0x40068245068a))) (q (q (w 0xea40388bfc8017 0xce000800d06ee 0x238419580611265 0x2c10c82011216) (w 0x12fc25d40478002 0xfdc0ba850b02fe 0xcc14a836f13fa 0x3401f800b068e)) (q (w 0x198403f40558002 0x1e6121880b0752 0x4006803f00aa 0x129c2968a8880ab) (w 0x243c3fd832b07b2 0x16b42d588e5129e 0x11c02a814505de 0xe400582010d46)))) (q (q (q (w 0x18c4067826a808f 0x11c4ab4055897e 0x5fc33a8054808f 0x27f41fb86ff0a16) (w 0xdcc14a836f0796 0xce006803f0066 0x156000803f00f1 0x14b203cc00d0066)) (q (w 0x129c2f38a890f82 0x23944a7832b07b2 0x40417783930722 0x51400683530dce) (w 0x11c4ab80790072 0x6fa023c2010016 0x184c1a380430582 0x2b2c250407f8002))) (q (q (w 0x184c021857d0a4e 0x11c03f8145160a 0x12dc375407f801a 0x401f801502ce) (w 0x24604980c8802b 0x96c46f84210dbd 0x1134223854105ae 0x52c17c853b18c2)) (q (w 0x24401c85ab0dce 0x3c8410086e705de 0x40068015028a 0x50a023c04700fe) (w 0x289c37f85b5008a 0x434006819f0026 0x2a0a022c0bb0016 0x2ec18780bd08c6)))))) (q (q (q (q (q (w 0x116023804480ff 0x2c2023c6231279 0x114048c1d101de 0x1fec19580528127) (w 0x242c470893310ea 0x1a8c00580ef0c46 0x11c0008f210402 0x11407780931e42)) (q (w 0x24e06b80538002 0x13944d680e90091 0x17c21b81270786 0xc3c03f82c10942) (w 0x184c2be85270fa2 0x3c8402983470086 0x10e000800d0126 0x27ec04c80d304c5))) (q (q (w 0x3ac0cf80130dfe 0x2a4c2e7854710ea 0x14bc021809b0306 0x2ec0498f2101e2) (w 0x8040228053021a 0x10e000800b01de 0x2c022c0790441 0x14e1c986b08093)) (q (w 0x1264ab80910091 0x1242022c04512ad 0xbc447388e90d1e 0x6cc2d6849f020a) (w 0x1f0437386010bfe 0x5145828f390a76 0xe40068353002a 0x1e400a82ee80f3)))) (q (q (q (w 0x1fe0528079801a 0x179c08585f50185 0x5144b488430a76 0x23c45dd80150123) (w 0x1fc45f891b127a 0x10c005800d014a 0x12c499407f8092 0x168c0c485a7115e)) (q (w 0x1242be8d648127 0x4b411e40a58002 0x4f42dc85490b22 0x85c64b8519028e) (w 0x244446e849f0a5e 0x97c00683531216 0x317c37f40a98072 0x159445a84870052))) (q (q (w 0xe4c02886b10e46 0x3bc32c80a910ea 0x2c1b586e904be 0x24c37281450c36) (w 0x11c23b86a30016 0x10c077807f014a 0x479080488053 0x1bfc0c5879e808f)) (q (w 0x3ec1ec8a270eb2 0x23843fd88750322 0x168c2d481890b4e 0x14a03fc00b01de) (w 0x242c029c93310ea 0x97c00580ef0c46 0x1e403f86e90dca 0x2c021836b0092))))) (q (q (q (q (w 0x188c00a4079808e 0x1e44cf893d1086 0x340248029008e 0x11e06b802981de) (w 0xfc14d80e10165 0x4ec0ae8055092a 0x2c086800d017a 0x1260008013012e)) (q (w 0x19d4293857d0c86 0x1e638085b50dfe 0x5740c98083002d 0x21d405e87df0bca) (w 0x67c00989fb00f2 0x2ec08680ef008e 0x3c40058043012e 0x6fa00bc02903a2))) (q (q (w 0x3409d804900b2 0x1cfa023c6ff0cea 0x61c2e78099050e 0x1bfc02388750a5e) (w 0x35c0cf801313f6 0x74407880170306 0xa4086808b0176 0xe400580ef0086)) (q (w 0x159464b8080802f 0x168c006835307b6 0x35ac0d8825f0a5e 0x2014cbbb10ea) (w 0xd0c0004043868e 0x1260ed8000808f 0x202cc1d90001 0xe7c000407985fe)))) (q (q (q (w 0x2061d3800080ff 0x2045c3030001 0x27ac000409981b6 0x2a65ad8000814b) (w 0x2055c03905b9 0xe422940b18752 0x2d670a80008167 0x2060c34b0001)) (q (w 0xe429640c3852e 0x2b605680008193 0x2067cad90001 0x1dc0004037806e) (w 0x236046800080ef 0x2069c1190001 0x1c5400040db9a2a 0x38e3cb800081c3))) (q (q (w 0x2074c1dd0001 0x75400040eb8e56 0x3e607c800081f7 0x2080c7b90001) (w 0x21c00041138e6a 0x21e01c82f88003 0x282015c0390055 0xe40ab40a18072)) (q (w 0xe601c80d4822b 0xe0206ac01702bd 0x4c40df823b0102 0x1246e341198c7e) (w 0x1643de40438086 0x22fa08dc0b700b3 0x10c08d8c2b0122 0x8cc1b68e47051e))))))))) (q (q (q (q (q (q (q (w 0x13f4058805f0022 0x17640cc89a109b6 0x16b4057862b0bba 0x4ac2df800d0ae6) (w 0x5940e881610016 0x464372801701aa 0x34005801701aa 0x3bc32780948087)) (q (w 0x2460e88043002e 0x3fc06482eb094d 0xcac30081b3026e 0x24dc4708b6d1266) (w 0x168c2d385a90312 0x1b9404ac0170016 0x24402181d10402 0x83423e8ac081ab))) (q (q (w 0x2be42ff8dfd026e 0x24dc5b68933055a 0x1b942d18189012a 0x5c04880d506d6) (w 0x10e02181d10016 0x24d2048c1ab0191 0x256499893d04a2 0x2ec0cf89e70179)) (q (w 0x2c00b80d581da 0xa5403a400b8086 0x5e038803f0162 0x17c1b7809902b1) (w 0x1c401f80b1021e 0x3400580150186 0x31422b8ae08087 0x3a400082831d8e)))) (q (q (q (w 0x11c070810f019e 0x18448a407180fe 0x256c57e80710032 0x804005800d0086) (w 0x89200cc1450c7e 0x48c02080f91052 0x10f40ff847308de 0x467c8457096a)) (q (w 0xb14070810f01d2 0x30c005807f008e 0xfac3804001801a 0x2a4421e40418b72) (w 0x1dc22b84b50206 0x334c00683810486 0x17c3748377121e 0x1042e881390b52))) (q (q (w 0x237464b865b0bca 0x10e0a2863f1236 0x17c04c8cd312ad 0x153c62c89ac80e3) (w 0x255c2b580690202 0x1c402d81450c7e 0x30c100804300c2 0x3aa021c00d028a)) (q (w 0x19d42b58d6f07da 0x25841ec86ff129a 0x4021891111ce 0x51400680190c7e) (w 0x2c00084928033 0x660a2863f0032 0x2a44a8856b0241 0x18448a804701a6))))) (q (q (q (q (w 0x2c100800d0f92 0x16e19e80608087 0x644ad804315f9 0x10e06780e88033) (w 0x200cc64f0031 0xa2c000c10f0cc2 0x6400680d30382 0x2534030895680e3)) (q (w 0x10fc2a7856b121e 0x1b942d485a7010e 0x3400b84930dce 0x1a8c00c82010016) (w 0x15ac110406180e2 0x1c40308b050302 0x157421e40618032 0x1dc080854d096a))) (q (q (w 0x10e070810f0086 0x18f40898595016d 0x1d414a82411042 0x1c63738377001a) (w 0x169c0af80cb010d 0x10c0a5820100e2 0x6403086e50dce 0x26640694043801a)) (q (w 0x10c5828019001a 0x15ac615895680e3 0x2c14038818102ca 0x6600c80610086) (w 0x1fc02482bf1d81 0x13c0df84068087 0x10e006863f0086 0x150c12f84d7029d)))) (q (q (q (w 0x168c00683530dd2 0xfec02180498a5e 0x10e006801902e6 0x1861f7824101b5) (w 0x35ac038c00d00ea 0x3400c81730086 0x66c24a801c8087 0x7605282c50042)) (q (w 0x16b42d580850dcd 0x51400683530dca 0x640b98043160a 0x1b92010c3fb001a) (w 0x255a021c5a30092 0x8400a80550066 0x16c4994033801a 0x2c44a890b127a))) (q (q (w 0x13c430788e68093 0x111c0d7879d05aa 0x4145498cf70bee 0x2eec05c84d70872) (w 0x188c0218d31189e 0x14bc0d886e504be 0x1a8c01980490b46 0xce01080190402)) (q (w 0x9042df8113016d 0xcc006807502be 0x27ec003876c80ab 0xa433787ab0eaa) (w 0x2bf426b80570322 0x313c58880b90722 0x34c402181b10dca 0x58402a85a30a5e)))))) (q (q (q (q (q (w 0x341a980330346 0x186c01080190016 0x180404886de800f 0x52c29d80630366) (w 0x80437286e70092 0x2c140a280210032 0x14ec36f4029800e 0xe442d580c90356)) (q (w 0x3a6437286010726 0xa435180950372 0x840038145160a 0x1b2003c0190402) (w 0x1eac3aa8ceb0856 0x1b9426b80570322 0x150c1c983911a62 0x341a980430dd2))) (q (q (w 0x55200cc52f0b46 0x40407d805f0476 0x90c04686988043 0x26424a80211682) (w 0xa6006854f0aa6 0xce026806500cd 0x2534015cc170055 0x248445989571132)) (q (w 0x16a4014856d0ad6 0x222c1fd85390b4e 0x10e006804f0016 0x2cc44c80c71241) (w 0x341a986e50cb2 0x126005888b1166 0xcc024856d0051 0x10c37286e90c7e)))) (q (q (q (w 0xca014c00707f6 0x36240604033813e 0x18fc1bb8ec702f6 0x1c00686e50dd2) (w 0x22cc02589568087 0x10c2d3890f129a 0x3400b8029000e 0x33e403c817a8087)) (q (w 0x153c01087bd0486 0xdc24a81fb19a6 0x3400380430ad6 0xac48e40298052) (w 0x24cc457870b01ca 0x16a444a80d1127a 0x2c2d180fd0b4e 0xae006804f07f6))) (q (q (w 0x1742021c0191261 0x56c64b803b1066 0x24f449988af123a 0x64044806b01a2) (w 0xa4021800b0c32 0x2b201dc0070c36 0x17840a68411082e 0x15c434c8011005e)) (q (w 0x97c01d80250a4e 0x2c37286e90c7e 0x3cc385802b00c2 0x186c014804f0086) (w 0x46006807f000e 0x20429f4025808a 0x3401f8025037e 0xae04987da804b))))) (q (q (q (q (w 0x6448580531279 0xac37286e904be 0x186c0038011004a 0x18b405b40118052) (w 0x8ec1c08075015e 0x57c0df85bf0102 0x96008800d00e2 0x4f429a842f0b21)) (q (w 0x283419686e908d2 0x71402881ed0b52 0x11e40c081b31172 0x65c3d0823d0bca) (w 0xa60208c97042e 0xa44ad80391169 0x15ac0b285390346 0x1c005888b02be))) (q (q (w 0xa6008802507f6 0xa44b081cb12dd 0xa6008815f0ad6 0x42401e805900d1) (w 0x57c2b5803703f6 0x440038029001a 0xa400c81608053 0x4630d8011004a)) (q (w 0x6600883fb00f9 0x64005835100b9 0x445828145000e 0x3401980d6800f) (w 0x82000c0070002 0x1bfc24a86751ade 0x15ac0cf854f006e 0x406b800d0176)))) (q (q (q (w 0x1c06b4001800e 0x2a40d481208023 0x4ec006804701a6 0x6600380010176) (w 0x2ec0a18a2b0025 0x400c8007021a 0x25c55380128003 0x9607081108033)) (q (w 0x340d281a90032 0x1c05e85e50002 0x6003800101aa 0x39405087770135) (w 0x37413085a5088e 0x325c10b8041047a 0x3d408f80830c36 0x179436f82d50016))) (q (q (w 0x4c07880150a5e 0x1c000800d0e16 0x1fc023801c8033 0x4200ec70b00c2) (w 0x6600380bb0032 0x282c5be81070c0d 0x684305816f09ee 0xd4c0768003034a)) (q (w 0x2ec00080f1001a 0xe00380bd0bca 0x1cc4ec863f0519 0x11c16280d90382) (w 0x2c58e813b03c6 0x2ec0a180110002 0x2f40018019024e 0x452001c3fb000e))))))) (q (q (q (q (q (w 0xb5401683750b4a 0x47c19e8013033e 0x80400580f5021a 0x3400a86a30c36) (w 0x15c4293800e8027 0x12ac0c380f70b26 0x1404e80a3014e 0x197452d40058a5e)) (q (w 0x241ec844706ea 0x25c0a880050156 0x1f143d087ab0026 0x65c115823d0dbe) (w 0x17945be868f062a 0x1a8c30d833d06a6 0x47c29780bb10ea 0x434008800d002a))) (q (q (w 0x3c400580f50006 0x1c05e80070002 0x16003800301aa 0x50c00d808f060d) (w 0x94c3b58a5514fe 0x5bc0378765034e 0x49c0a08ad116a6 0x5e405d80bd0d1e)) (q (w 0x4001810d000a 0x160c2a24009800e 0xb2405f87391386 0x42c62e82e704fe) (w 0x94c0b787690012 0x29fc3478ad116a6 0xd4c05e81a70286 0x5045338179001a)))) (q (q (q (w 0x2c07a8005024e 0xc086800101e2 0x45c000c0070176 0x165a989648007) (w 0xd4003c00112a5 0x3a6c05a808a8013 0x16fc2cc81b501be 0x2400380470266)) (q (w 0x179401182e08017 0x1a24004800712ba 0x2282005c0010016 0x41f180cd0e6e) (w 0x2c45d800112ba 0x25cc48188ed003e 0x20fa005c001000e 0x40018b811a9e))) (q (q (w 0x1c2c0238aaf004e 0x400a896500fe 0x345c488ba801b 0x2c00a896511da) (w 0x25744b980070012 0x11c03d40098002 0x2c39b88ba8017 0x25cc476801f07c6)) (q (w 0x38c450890312ba 0x120a005c001000e 0x24a2006c0010a5e 0x3e00089391526) (w 0x2574000800d1271 0x2e00080090016 0x2e02006c56b0049 0x423640118b8a))))) (q (q (q (q (w 0x1a24091800d0022 0x1c2c4ae801d01f2 0x1c42006c00100fe 0x44ae88bb0066) (w 0x1c005800d12e6 0x19438840118002 0x4e000895d1176 0x24e429785a3001d)) (q (w 0x25cc00980010006 0x44003800b001a 0x25ca004c0010012 0xc2005c001058e) (w 0x25cc5ce85b5169a 0x245c481800b000e 0x25ca005c0010012 0x142006c0011076))) (q (q (w 0x16e42db823d0fe6 0x23b410b800d1b0e 0x240c4b9837f12ba 0xc0058009122e) (w 0x205c481400b8002 0xc0008939122e 0x25cc1bf81de801b 0x16fc47689171206)) (q (w 0x3400380010006 0x142005c0090016 0x8f46b580031776 0x438b8972801b) (w 0x240058405002e 0x26b4010400f8002 0x153c24a805f09ba 0xa008c56b006e)))) (q (q (q (w 0x34001401395ea 0x289c2dc85b7042e 0x245c4b9893911da 0x30c008400d8002) (w 0x25cc0068405000a 0x1c005800912ba 0x42002c001001e 0x2aa433a8c0318ee)) (q (w 0x22ec003800b11da 0x44b9895d000a 0x305c00980e6800f 0x17942d18bc71eee) (w 0x22ec00389390006 0x25744b9800f000a 0xe0008009122e 0x18001027d))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h2 h43 h44 h48 h50 h52 h58 h59 h61 h64 h107 h110 h114 h123 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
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
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3934 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,Z951,(R (R Z1612 u64 64) u160 160),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z313 71),(R Z4010 u124 124),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2814⟩,⟨⟨Z558,Z4086,Z558,Z558⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1994 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z730 71),Z1486,Z2277,Z3598⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3952,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1000,Z1637,Z2707⟩,⟨⟨(R u1 Z379 1),(R Z4029 u124 124),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,Z1851,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R Z604 u5 5),(R Z4105 u48 48),(R Z604 u5 5),(R Z604 u5 5)⟩,Z1377,Z2048,Z3351⟩,⟨Z787,Z1509,Z2334,Z3651⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z3973 u124 124),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1045,Z1695,(R u50 Z2754 50)⟩,⟨⟨Z437,(R Z4048 u91 91),Z437,Z437⟩,Z1202,(R Z1900 u69 69),Z2896⟩,⟨⟨(R u6 Z644 6),(R Z4134 u115 115),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1400,Z2135,Z3413⟩,⟨Z845,Z1529,Z2410,Z3756⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3989,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1086 70),(R Z1745 u114 114),Z2782⟩,⟨⟨Z474,(R Z4066 u91 91),Z474,Z474⟩,Z1270,(R u70 Z1944 70),Z3158⟩,⟨⟨(R u7 Z694 7),(R (R Z4157 u115 115) u127 127),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1452 u61 61) u157 157),(R u123 (R u107 Z2213 107) 123),Z3495⟩,⟨(R Z896 u114 114),Z1546,Z2486,Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3940,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R (R Z973 u52 52) u148 148),Z1621,Z2613⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4014 u127 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1130 7),Z1831,Z2819⟩,⟨⟨Z574,Z4090,Z574,Z574⟩,(R Z1321 u122 122),(R u71 Z2002 71),Z3306⟩,⟨Z751,Z1491,Z2289,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3956,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,(R u1 Z1644 1),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u1 Z386 1),(R Z4033 u91 91),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1176,(R Z1874 u5 5),Z2869⟩,⟨⟨Z613,(R Z4110 u124 124),Z613,Z613⟩,Z1381,Z2059,Z3373⟩,⟨(R u1 Z798 1),Z1513,Z2339,Z3668⟩⟩,⟨⟨⟨Z190,(R Z3977 u127 127),Z190,Z190⟩,(R Z1055 u69 69),Z1704,(R u50 Z2759 50)⟩,⟨⟨(R Z446 u2 2),Z4052,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1212,(R u6 Z1912 6),Z2902⟩,⟨⟨(R u6 Z651 6),Z4138,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1418,(R (R Z2142 u58 58) u170 170),Z3424⟩,⟨(R u50 Z854 50),Z1533,(R u107 Z2419 107),Z3813⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3993,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1095 70),(R Z1768 u43 43),Z2793⟩,⟨⟨(R u107 Z504 107),(R Z4072 u91 91),(R u107 Z504 107),(R u107 Z504 107)⟩,Z1277,Z1958,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u7 Z701 7),(R Z4161 u127 127),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,(R u107 (R Z2218 u105 105) 107),Z3517⟩,⟨Z903,Z1552,(R u57 (R u50 Z2496 50) 57),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z978,Z1627,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4018,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1146 71),Z1841,Z2824⟩,⟨⟨Z578,(R Z4096 u115 115),Z578,Z578⟩,Z1339,Z2017,(R (R Z3313 u124 124) u127 127)⟩,⟨Z771,Z1496,(R (R Z2301 u61 61) u173 173),Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3963 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1028 u5 5),(R u1 Z1655 1),Z2736⟩,⟨⟨(R u65 Z405 65),Z4039,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1186,Z1881,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z622,(R Z4115 u48 48),Z622,Z622⟩,Z1385,(R u57 Z2072 57),Z3380⟩,⟨(R u1 Z808 1),Z1518,(R Z2353 u48 48),Z3691⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3981,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1065 6),(R Z1715 u2 2),(R u50 Z2765 50)⟩,⟨⟨Z454,Z4058,Z454,Z454⟩,(R u57 Z1226 57),(R u6 Z1920 6),Z2908⟩,⟨⟨(R u70 Z667 70),(R Z4143 u48 48),(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1426 u91 91) u124 124),(R (R Z2165 u105 105) u110 110),Z3443⟩,⟨(R u50 Z863 50),Z1537,Z2469,Z3820⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4000 u48 48),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1102 70),(R u107 Z1777 107),(R Z2802 u114 114)⟩,⟨⟨Z528,(R (R Z4076 u91 91) u127 127),Z528,Z528⟩,Z1286,(R u7 Z1971 7),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z714 71),(R Z4165 u124 124),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),(R u107 Z2254 107),Z3524⟩,⟨Z916,Z1563,(R u57 Z2503 57),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3948,(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,Z1633,(R (R (R Z2697 u114 114) u115 115) u124 124)⟩,⟨⟨(R u1 Z370 1),(R Z4024 u48 48),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1153 71),Z1847,Z2836⟩,⟨⟨Z596,Z4100,Z596,Z596⟩,(R (R Z1347 u59 59) u155 155),Z2038,Z3319⟩,⟨Z778,Z1502,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3642⟩⟩,⟨⟨⟨Z141,Z3969,Z141,Z141⟩,Z1037,(R u65 Z1673 65),(R Z2750 u125 125)⟩,⟨⟨Z425,Z4044,Z425,Z425⟩,Z1194,Z1889,Z2888⟩,⟨⟨Z633,(R Z4120 u124 124),Z633,Z633⟩,Z1391,Z2117,Z3386⟩,⟨(R u65 Z821 65),Z1523,Z2398,Z3749⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3985 u91 91),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1073 6),Z1730,(R u50 Z2770 50)⟩,⟨⟨Z463,(R Z4062 u127 127),Z463,Z463⟩,(R u57 Z1234 57),(R u6 Z1925 6),(R u57 Z2926 57)⟩,⟨⟨(R Z682 u110 110),(R Z4153 u115 115),(R Z682 u110 110),(R Z682 u110 110)⟩,Z1439,(R (R Z2169 u110 110) u122 122),Z3472⟩,⟨Z876,Z1541,(R Z2482 u110 110),Z3854⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4006,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1116 7),Z1800,Z2808⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4081,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1977 7),(R (R Z3210 u110 110) u122 122)⟩,⟨(R u71 Z723 71),Z1482,Z2262,Z3550⟩,⟨Z925,(R (R Z1586 u91 91) u127 127),(R u50 Z2548 50),(R Z3924 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3936,(R u1 Z15 1),(R u1 Z15 1)⟩,Z952,(R (R Z1613 u64 64) u160 160),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4011,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1126 7),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2815⟩,⟨⟨Z560,(R Z4087 u124 124),Z560,Z560⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1997 71),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z732 71),Z1487,Z2278,Z3599⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3953,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1001,Z1638,Z2713⟩,⟨⟨(R u1 Z382 1),Z4030,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1168,Z1852,Z2859⟩,⟨⟨Z609,(R Z4107 u115 115),Z609,Z609⟩,Z1378,Z2049,Z3352⟩,⟨Z790,Z1510,Z2335,Z3661⟩⟩,⟨⟨⟨Z187,(R Z3974 u124 124),Z187,Z187⟩,Z1048,(R u50 Z1696 50),Z2755⟩,⟨⟨Z440,Z4049,Z440,Z440⟩,Z1204,(R Z1901 u69 69),Z2897⟩,⟨⟨(R u6 Z647 6),Z4135,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1412,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3415⟩,⟨Z846,Z1530,Z2412,Z3757⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3990,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1089 70),Z1746,Z2783⟩,⟨⟨Z477,(R Z4068 u91 91),Z477,Z477⟩,Z1271,(R u70 Z1947 70),Z3178⟩,⟨⟨(R u7 Z695 7),Z4158,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1453 u61 61) u157 157),(R u107 Z2214 107),Z3501⟩,⟨Z898,Z1547,(R Z2487 u110 110),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z975 u52 52) u148 148),Z1623,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4015,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1139 71),Z1835,Z2820⟩,⟨⟨Z575,Z4091,Z575,Z575⟩,Z1327,(R u71 Z2004 71),Z3310⟩,⟨(R Z761 u48 48),Z1492,(R (R Z2297 u61 61) u173 173),Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3957,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,(R u1 Z1647 1),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z391 u137 137),Z4034,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1178,(R Z1875 u5 5),Z2875⟩,⟨⟨Z616,Z4111,Z616,Z616⟩,Z1382,Z2060,Z3375⟩,⟨(R u1 Z800 1),Z1514,Z2346,Z3670⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3978 u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1057,(R u50 Z1705 50),(R u50 Z2760 50)⟩,⟨⟨Z450,Z4054,Z450,Z450⟩,(R u57 Z1220 57),(R u6 Z1914 6),Z2903⟩,⟨⟨(R u6 Z653 6),(R Z4139 u127 127),(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1423 u91 91) u124 124),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3425⟩,⟨Z856,Z1534,(R u107 Z2421 107),Z3816⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3994,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),(R Z1771 u43 43),Z2794⟩,⟨⟨(R u107 Z507 107),(R Z4073 u91 91),(R u107 Z507 107),(R u107 Z507 107)⟩,Z1280,(R u7 Z1965 7),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨⟨(R u7 Z703 7),(R Z4162 u124 124),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,(R u107 Z2250 107),Z3519⟩,⟨Z905,Z1553,(R u57 (R u50 Z2497 50) 57),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,Z984,Z1628,Z2692⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4019,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1148 71),Z1842,Z2829⟩,⟨⟨Z579,Z4097,Z579,Z579⟩,(R (R Z1344 u59 59) u155 155),Z2023,(R (R Z3315 u124 124) u127 127)⟩,⟨Z772,Z1497,(R (R Z2302 u61 61) u173 173),Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3964 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,(R u1 Z1658 1),Z2742⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4040 u48 48),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1187,Z1883,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z625,(R Z4117 u115 115),Z625,Z625⟩,Z1386,(R u57 Z2074 57),Z3382⟩,⟨(R u1 Z809 1),Z1519,(R Z2355 u48 48),Z3696⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3982,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1067 6),Z1720,(R u50 Z2766 50)⟩,⟨⟨Z457,Z4059,Z457,Z457⟩,(R u57 Z1229 57),(R u6 Z1921 6),Z2909⟩,⟨⟨(R u70 Z670 70),(R (R Z4144 u48 48) u124 124),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3445⟩,⟨(R Z866 u2 2),Z1538,Z2470,Z3823⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4003 u115 115),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1103 70),(R u107 Z1783 107),(R Z2805 u114 114)⟩,⟨⟨Z532,Z4077,Z532,Z532⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1973 7),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),(R (R Z4166 u124 124) u127 127),(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1479 u89 89) u125 125),(R u107 Z2256 107),Z3545⟩,⟨Z919,(R (R Z1582 u91 91) u127 127),(R u57 Z2505 57),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3949 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,Z995,Z1634,Z2700⟩,⟨⟨(R u1 Z373 1),(R Z4026 u115 115),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1155 71),Z1848,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z599,(R Z4101 u127 127),Z599,Z599⟩,(R (R Z1348 u59 59) u155 155),Z2042,Z3320⟩,⟨Z781,Z1505,(R (R Z2326 u110 110) u125 125),Z3644⟩⟩,⟨⟨⟨Z161,Z3970,Z161,Z161⟩,Z1039,(R u65 Z1679 65),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z431,(R Z4045 u124 124),Z431,Z431⟩,Z1196,Z1890,Z2890⟩,⟨⟨(R u6 Z638 6),Z4121,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1393,Z2122,Z3388⟩,⟨(R u65 Z824 65),Z1525,(R (R Z2404 u43 43) u48 48),Z3750⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3986 u91 91),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),(R Z1742 u114 114),(R u50 Z2771 50)⟩,⟨⟨Z466,(R Z4063 u91 91),Z466,Z466⟩,(R u57 Z1235 57),(R u70 Z1935 70),(R u57 Z2927 57)⟩,⟨⟨Z686,(R Z4154 u115 115),Z686,Z686⟩,(R Z1449 u157 157),(R u123 (R u107 Z2202 107) 123),Z3488⟩,⟨Z882,Z1543,(R Z2483 u110 110),Z3866⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4007,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1118 7),Z1803,Z2811⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R Z4082 u48 48),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1978 7),Z3231⟩,⟨(R u71 Z726 71),Z1483,Z2264,Z3553⟩,⟨(R (R Z948 u91 91) u115 115),Z1587,(R u50 Z2551 50),(R Z3928 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3938 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,Z957,Z1617,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z315,Z4012,Z315,Z315⟩,(R u7 Z1127 7),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2817⟩,⟨⟨Z564,Z4088,Z564,Z564⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1999 71),Z3304⟩,⟨Z739,Z1488,Z2280,Z3602⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3954,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1002,Z1639,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u1 Z383 1),(R Z4031 u127 127),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1172,Z1863,Z2862⟩,⟨⟨Z610,Z4108,Z610,Z610⟩,Z1379,Z2051,Z3353⟩,⟨Z792,Z1511,Z2336,Z3663⟩⟩,⟨⟨⟨Z188,Z3975,Z188,Z188⟩,(R Z1051 u69 69),(R u50 Z1699 50),Z2757⟩,⟨⟨(R Z442 u2 2),Z4050,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1207,(R Z1902 u69 69),Z2898⟩,⟨⟨(R u6 Z648 6),Z4136,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1413,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3417⟩,⟨Z847,Z1531,(R u107 Z2413 107),Z3810⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3991,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1091 70),Z1749,Z2787⟩,⟨⟨Z480,(R (R Z4069 u48 48) u91 91),Z480,Z480⟩,Z1274,(R u70 Z1950 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u7 Z697 7),(R Z4159 u124 124),(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1454 u61 61) u157 157),(R u123 (R u107 Z2215 107) 123),Z3505⟩,⟨Z900,Z1549,(R u57 (R u50 Z2490 50) 57),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z976 u52 52) u148 148),Z1625,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4016,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1142 71),Z1837,Z2821⟩,⟨⟨Z576,Z4093,Z576,Z576⟩,Z1333,Z2005,(R (R Z3311 u124 124) u127 127)⟩,⟨(R Z763 u48 48),Z1493,(R (R Z2299 u61 61) u173 173),Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3958,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1025 u5 5),(R u1 Z1649 1),Z2729⟩,⟨⟨(R u65 Z396 65),Z4035,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1181,(R Z1876 u5 5),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z618,(R Z4112 u127 127),Z618,Z618⟩,Z1383,Z2061,Z3376⟩,⟨(R u1 Z804 1),Z1516,Z2348,Z3689⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3979,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1060 6),(R u50 Z1707 50),Z2761⟩,⟨⟨Z451,(R Z4055 u48 48),Z451,Z451⟩,(R u57 Z1223 57),(R u6 Z1915 6),Z2906⟩,⟨⟨(R u70 Z661 70),(R (R Z4141 u48 48) u115 115),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1424 u91 91) u124 124),Z2158,Z3427⟩,⟨(R u50 Z858 50),Z1535,(R Z2432 u127 127),Z3817⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3998,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1099 70),(R Z1772 u43 43),(R Z2800 u114 114)⟩,⟨⟨(R Z521 u91 91),(R (R Z4074 u91 91) u124 124),(R Z521 u91 91),(R Z521 u91 91)⟩,Z1281,(R u7 Z1967 7),Z3199⟩,⟨⟨(R u7 Z704 7),Z4163,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1476 u89 89) u125 125),(R u107 Z2251 107),Z3521⟩,⟨Z907,Z1555,(R u57 Z2499 57),(R Z3910 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3946,(R u65 Z27 65),(R u65 Z27 65)⟩,Z986,Z1629,(R (R (R Z2694 u114 114) u115 115) u124 124)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4021,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1150 71),Z1845,Z2832⟩,⟨⟨Z580,Z4098,Z580,Z580⟩,(R (R Z1345 u59 59) u155 155),(R Z2033 u48 48),Z3317⟩,⟨Z775,Z1499,Z2317,Z3639⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3967 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1034,(R Z1661 u161 161),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z421,(R Z4042 u115 115),Z421,Z421⟩,Z1189,Z1884,Z2886⟩,⟨⟨(R Z627 u69 69),Z4118,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1388,(R u57 Z2081 57),Z3384⟩,⟨(R u1 Z811 1),Z1520,Z2382,Z3743⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3983,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1069 6),Z1721,Z2767⟩,⟨⟨Z459,(R Z4060 u124 124),Z459,Z459⟩,(R u57 Z1231 57),(R u6 Z1923 6),Z2910⟩,⟨⟨(R u70 Z673 70),(R Z4145 u48 48),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,(R (R Z2167 u105 105) u122 122),Z3446⟩,⟨Z872,Z1539,Z2471,Z3824⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4004 u115 115),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1105,(R Z1795 u115 115),Z2806⟩,⟨⟨Z538,Z4078,Z538,Z538⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1974 7),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u71 Z720 71),(R Z4167 u127 127),(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1480 u89 89) u125 125),(R u107 Z2258 107),Z3546⟩,⟨Z921,(R (R Z1583 u91 91) u127 127),(R u57 Z2506 57),Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3950 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z998,Z1635,Z2703⟩,⟨⟨(R u1 Z376 1),Z4027,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1156 71),Z1849,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R Z601 u5 5),Z4102,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,Z2043,Z3321⟩,⟨Z784,Z1506,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3645⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3971,(R Z162 u2 2),(R Z162 u2 2)⟩,Z1041,(R (R Z1687 u105 105) u113 113),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z433,Z4046,Z433,Z433⟩,Z1198,Z1892,Z2891⟩,⟨⟨(R u6 Z641 6),(R Z4122 u127 127),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1394,Z2124,Z3390⟩,⟨(R u65 Z830 65),Z1526,(R (R Z2407 u43 43) u48 48),Z3752⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3987,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),(R Z1743 u114 114),Z2777⟩,⟨⟨Z468,(R Z4064 u91 91),Z468,Z468⟩,Z1237,(R u70 Z1938 70),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z688 7),(R (R Z4155 u115 115) u124 124),(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1450 u61 61) u157 157),(R u123 (R u107 Z2204 107) 123),Z3489⟩,⟨(R Z894 u114 114),Z1544,(R Z2484 u110 110),Z3868⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4008,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),Z1812,Z2812⟩,⟨⟨Z554,(R Z4084 u115 115),Z554,Z554⟩,Z1307,(R u71 Z1988 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z727 71),Z1484,Z2267,Z3555⟩,⟨(R (R Z949 u91 91) u115 115),(R (R Z1609 u64 64) u160 160),(R u50 Z2560 50),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3939,(R u1 Z17 1),(R u1 Z17 1)⟩,Z963,Z1620,Z2607⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4013 u127 127),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1129 7),Z1828,Z2818⟩,⟨⟨Z565,(R Z4089 u127 127),Z565,Z565⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2000 71),Z3305⟩,⟨Z745,Z1490,Z2283,Z3603⟩⟩,⟨⟨⟨Z88,Z3955,Z88,Z88⟩,Z1003,Z1640,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z385 1),Z4032,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1174,Z1869,Z2863⟩,⟨⟨Z612,Z4109,Z612,Z612⟩,Z1380,Z2054,Z3372⟩,⟨(R u1 Z795 1),Z1512,Z2337,Z3665⟩⟩,⟨⟨⟨Z189,Z3976,Z189,Z189⟩,(R Z1053 u69 69),(R u50 Z1701 50),(R u50 Z2758 50)⟩,⟨⟨(R Z443 u2 2),Z4051,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1210,Z1905,Z2899⟩,⟨⟨(R u6 Z650 6),(R Z4137 u124 124),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3422⟩,⟨(R u50 Z849 50),Z1532,(R u107 Z2415 107),Z3811⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3992,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1093 70),Z1752,Z2788⟩,⟨⟨(R Z496 u43 43),(R (R Z4071 u91 91) u115 115),(R Z496 u43 43),(R Z496 u43 43)⟩,Z1275,(R Z1952 u110 110),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u7 Z700 7),Z4160,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R u123 (R u107 Z2216 107) 123),Z3506⟩,⟨Z902,Z1550,(R u57 (R u50 Z2493 50) 57),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z977 u52 52) u148 148),Z1626,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4017 u91 91),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1144 71),Z1839,Z2823⟩,⟨⟨Z577,(R Z4094 u48 48),Z577,Z577⟩,Z1336,Z2011,(R (R Z3312 u124 124) u127 127)⟩,⟨Z768,Z1494,(R (R Z2300 u61 61) u173 173),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3962,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1027 u5 5),(R u1 Z1653 1),Z2730⟩,⟨⟨(R u65 Z399 65),Z4037,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1184,Z1880,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z619,Z4114,Z619,Z619⟩,Z1384,(R u57 Z2070 57),Z3378⟩,⟨(R u1 Z806 1),Z1517,(R Z2351 u48 48),Z3690⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3980,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1063 6),(R u50 Z1710 50),(R u50 Z2764 50)⟩,⟨⟨Z453,(R Z4057 u115 115),Z453,Z453⟩,(R u57 Z1225 57),(R u6 Z1918 6),Z2907⟩,⟨⟨(R u70 Z664 70),(R Z4142 u48 48),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1425 u91 91) u124 124),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3441⟩,⟨(R u50 Z860 50),Z1536,Z2467,Z3818⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3999 u48 48),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1100 70),(R u107 Z1774 107),(R Z2801 u114 114)⟩,⟨⟨Z527,(R Z4075 u91 91),Z527,Z527⟩,Z1283,(R u7 Z1968 7),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u7 Z706 7),(R Z4164 u127 127),(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1477 u89 89) u125 125),(R u107 Z2253 107),Z3522⟩,⟨Z913,Z1562,(R u57 Z2502 57),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,Z990,Z1630,(R (R (R Z2695 u114 114) u115 115) u124 124)⟩,⟨⟨Z368,Z4023,Z368,Z368⟩,(R u71 Z1152 71),Z1846,Z2835⟩,⟨⟨Z590,(R Z4099 u124 124),Z590,Z590⟩,(R (R Z1346 u59 59) u155 155),(R Z2035 u48 48),Z3318⟩,⟨Z777,Z1500,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3968 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1035,(R u65 Z1670 65),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z424,Z4043,Z424,Z424⟩,Z1191,Z1886,Z2887⟩,⟨⟨(R Z628 u69 69),Z4119,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1390,(R u57 Z2083 57),Z3385⟩,⟨(R Z814 u145 145),Z1522,Z2396,Z3746⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3984,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u6 Z1071 6),Z1724,Z2768⟩,⟨⟨Z460,Z4061,Z460,Z460⟩,(R u57 Z1232 57),(R u6 Z1924 6),Z2911⟩,⟨⟨(R u70 Z676 70),(R (R Z4146 u48 48) u127 127),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1431,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3470⟩,⟨Z873,Z1540,Z2479,Z3825⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4005,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1113 7),Z1799,Z2807⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4079,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1976 7),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z721 71),Z1481,Z2260,Z3547⟩,⟨Z924,(R (R Z1585 u91 91) u127 127),(R u50 Z2547 50),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3951,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z999,Z1636,Z2704⟩,⟨⟨(R u1 Z377 1),Z4028,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1158,Z1850,(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R Z602 u5 5),Z4104,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1376,Z2045,Z3328⟩,⟨Z786,Z1508,(R (R Z2328 u105 105) u125 125),Z3649⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3972,(R Z163 u2 2),(R Z163 u2 2)⟩,Z1043,Z1693,Z2753⟩,⟨⟨Z434,(R Z4047 u127 127),Z434,Z434⟩,Z1200,Z1895,Z2892⟩,⟨⟨(R u6 Z642 6),(R Z4132 u48 48),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1395,Z2126,Z3412⟩,⟨(R (R Z840 u89 89) u113 113),Z1528,(R u107 Z2409 107),Z3754⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3988,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1077 6),(R Z1744 u114 114),Z2781⟩,⟨⟨Z469,(R Z4065 u91 91),Z469,Z469⟩,Z1269,(R u70 Z1941 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R u7 Z691 7),(R Z4156 u115 115),(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1451 u61 61) u157 157),(R u123 (R u107 Z2206 107) 123),Z3491⟩,⟨(R Z895 u114 114),Z1545,(R Z2485 u110 110),Z3897⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4009 u124 124),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2813⟩,⟨⟨Z555,Z4085,Z555,Z555⟩,Z1312,(R u71 Z1993 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z729 71),Z1485,Z2276,Z3585⟩,⟨(R (R Z950 u91 91) u115 115),(R (R Z1610 u64 64) u160 160),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3932⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
