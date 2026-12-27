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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138549740404776) (lf 155655) (lf 155655)) (lf 97318121824421) (lf 9445602264933327044768) (lf 8389501005)) (node (node (lf 1695879) (lf 14630764634) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 120410416455883) (lf 3293443)) (node (lf 252215324504653832) (lf 31339772813337) (lf 51132995624981) (lf 3244363)) (node (lf 12819095703) (lf 106115557187741) (lf 14967070927) (lf 1106022))) (node (node (node (lf 1122437) (lf 13422362678) (lf 1122437) (lf 1122437)) (lf 10994736881380318609451) (lf 5704818755) (lf 132507192090799)) (node (lf 1812111379) (lf 106114751783081) (lf 5436448837) (lf 3260687)) (node (lf 50031738740763) (lf 106115288703145) (lf 1827015) (lf 3244397)) (node (lf 1335331) (lf 9298023808194401697948) (lf 7181492323) (lf 12080783412))) (node (node (node (lf 9740205143287027277830) (lf 12483231802) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 4094009387) (lf 56630151028807) (lf 9445818464106941382832)) (node (lf 46731190509587) (lf 3959840803) (lf 6376005711) (lf 3211553)) (node (lf 6241361947) (lf 279255615845777434) (lf 423388398255423514) (lf 12885991488)) (node (lf 29140078370853) (lf 69823216672815) (lf 56631426072614) (lf 16107315312))) (node (node (node (lf 1417373) (lf 131954818023496) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 128106595147973) (lf 16980476092)) (node (lf 117108525703317) (lf 103915996881045) (lf 62127843418185) (lf 3195187)) (node (lf 2214846487) (lf 68723570860085) (lf 8389369941) (lf 11275395112)) (node (lf 56628540137507) (lf 292768064666533920) (lf 1071986469458493610) (lf 128653061865496)))) (node (node (node (node (lf 548899) (lf 105565196386356) (lf 548899) (lf 548899)) (lf 6789194545579406164104) (lf 5033730115) (lf 132507057873101)) (node (node (lf 927837191354318982) (lf 16912449638) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 129207314784459) (lf 3211529)) (node (lf 84122774184073) (lf 66524816023607) (lf 50583239802900) (lf 3211601)) (node (lf 35736342749209) (lf 139100906021045) (lf 6376103969) (lf 16107233392))) (node (node (node (lf 1105927) (lf 15704342582) (lf 1105927) (lf 1105927)) (lf 129204227498147) (lf 5704884293) (lf 7584186448)) (node (lf 3422740499) (lf 132503030833321) (lf 7315497029) (lf 3227925)) (node (lf 120407194837147) (lf 105565532881064) (lf 122060287819926) (lf 3252619)) (node (lf 2886000675) (lf 35738356244511) (lf 7181459491) (lf 12483436602))) (node (node (node (lf 7379382255801213173892) (lf 116561118134336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315267629) (lf 13490512067) (lf 679987)) (node (lf 46732801155093) (lf 33538661834789) (lf 14027448523) (lf 3227941)) (node (lf 6241361941) (lf 104466222637226) (lf 122060489179290) (lf 1089638)) (node (lf 10773132750418941878306) (lf 96114251522628260181950494) (lf 16108036264) (lf 16912621692))) (node (node (node (lf 253969) (lf 119860995244116) (lf 253969) (lf 253969)) (lf 3288719399) (lf 128107668971721) (lf 8523595838)) (node (lf 7822122132367603810436) (lf 103366241058964) (lf 114912858317001) (lf 3277119)) (node (lf 4228112411) (lf 35738221977629) (lf 68725718556749) (lf 1105974)) (node (lf 96218610196643) (lf 106115691389105) (lf 7584194667) (lf 10201579544)))) (node (node (node (node (lf 1597573) (lf 12080431156) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 5570617411) (lf 139104396091597)) (node (node (lf 401425) (lf 138554169589866) (lf 401425) (lf 401425)) (lf 35737416605737) (lf 129207314768067) (lf 3195149)) (node (lf 119307817394325) (lf 35737953542169) (lf 14497259716) (lf 3342675)) (node (lf 2214830105) (lf 106115557138589) (lf 6308986912) (lf 16912539772))) (node (node (node (lf 581639) (lf 1032246) (lf 581639) (lf 581639)) (lf 129205167055019) (lf 117111747289283) (lf 141303419363561)) (node (lf 10134659219) (lf 8855234388183685070992) (lf 15906480331) (lf 3211543)) (node (lf 102815008776339) (lf 1531963) (lf 119311307448473) (lf 1106053)) (node (lf 11208532131) (lf 69823350956087) (lf 7315431461) (lf 14227767313))) (node (node (node (lf 368669) (lf 131954281152576) (lf 368669) (lf 368669)) (lf 3984766962290204688420) (lf 1646665) (lf 8389492828)) (node (lf 10182981059645553156114) (lf 31339638464533) (lf 14966972619) (lf 3195179)) (node (lf 10537361557) (lf 104466155389082) (lf 6241869901) (lf 16912523388)) (node (lf 99517413531813) (lf 105565935583390) (lf 59380809351242) (lf 98966247473176))) (node (node (node (lf 385055) (lf 14228062292) (lf 385055) (lf 385055)) (lf 4228243495) (lf 8560226109437932765320) (lf 17249042624)) (node (lf 30238650343447) (lf 279253966913945638) (lf 6107603027) (lf 3227973)) (node (lf 6375858207) (lf 68723570810925) (lf 6376087631) (lf 12886007872)) (node (lf 1384489) (lf 106115557105825) (lf 7315742797) (lf 105564391079976)))) (node (node (node (node (lf 1335443) (lf 138550545711156) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 111063963566275) (lf 1080994218401956012)) (node (node (lf 1450129) (lf 16107159664) (lf 1450129) (lf 1450129)) (lf 91880723694654925561987088) (lf 1679437) (lf 3326221)) (node (lf 7969822190145161576584) (lf 66524279119897) (lf 14295793812) (lf 3277151)) (node (lf 106113677910169) (lf 139100905971885) (lf 843875) (lf 10201735192))) (node (node (node (lf 1630343) (lf 119859250413626) (lf 1630343) (lf 1630343)) (lf 1053944578930204834) (lf 954875284410613892) (lf 141303419314385)) (node (lf 1220629) (lf 3557187603) (lf 1062963875027697860) (lf 3195163)) (node (lf 837756402579759250) (lf 34638576050203) (lf 51133398278171) (lf 11275378728)) (node (lf 1351717) (lf 34638576148511) (lf 7248314404) (lf 835601))) (node (node (node (lf 1417361) (lf 116561655005256) (lf 1417361) (lf 1417361)) (lf 15906218155) (lf 43985364631620) (lf 17181941996)) (node (lf 99516339626131) (lf 252230719546621972) (lf 1712209) (lf 3178801)) (node (lf 12684861589) (lf 35738222026781) (lf 68725718605909) (lf 1105937)) (node (lf 56627600613411) (lf 35738356162593) (lf 130307900137643) (lf 109961363914776))) (node (node (node (lf 1433745) (lf 128657491050586) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 1663051) (lf 3195139)) (node (lf 10671562903) (lf 279253416822489110) (lf 6107586579) (lf 3227975)) (node (lf 14966595743) (lf 95509714816837451367415836) (lf 8523603999) (lf 14228185172)) (node (lf 252227970163589156) (lf 7121298999747529801888) (lf 7584194637) (lf 11275124776))))) (node (node (node (node (node (lf 286727) (lf 11275321384) (lf 286727) (lf 286727)) (lf 128104984289447) (lf 9445602263833815416992) (lf 8389500973)) (node (node (lf 1433759) (lf 15704342630) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 129206509478091) (lf 3326211)) (node (lf 252219172996694024) (lf 66524279136309) (lf 46734814781461) (lf 3293515)) (node (lf 14966579351) (lf 139101174472891) (lf 14967070879) (lf 15704342535))) (node (node (node (lf 1220741) (lf 14227767350) (lf 1220741) (lf 1220741)) (lf 102816082665643) (lf 46734412161093) (lf 131957436039342)) (node (lf 3422724115) (lf 132503030849705) (lf 6241787981) (lf 3293455)) (node (lf 10404224882845128286226) (lf 106115288703129) (lf 14966907031) (lf 3309933)) (node (lf 2617548835) (lf 9298023808194401632412) (lf 6913024067) (lf 442385))) (node (node (node (lf 9740205152083120300038) (lf 138550948364346) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315234859) (lf 56630151012419) (lf 9445818463007429755056)) (node (lf 46732801122323) (lf 3959840787) (lf 5302214727) (lf 3277089)) (node (lf 4093911069) (lf 105016045559963) (lf 122610245001371) (lf 13422862408)) (node (lf 3020234789) (lf 69823216672799) (lf 6912786470) (lf 983057))) (node (node (node (lf 1679517) (lf 13422755912) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 128106595147913) (lf 140754468831420)) (node (lf 117110136316053) (lf 103366442524836) (lf 7583965261) (lf 3178813)) (node (lf 4228128799) (lf 68723570860077) (lf 6241820701) (lf 12080021511)) (node (lf 56628540203047) (lf 292768064398032928) (lf 129758144315562) (lf 131951596797976)))) (node (node (node (node (lf 1161964990027153414) (lf 109963242962996) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 8560118009301034123428) (lf 5570601027) (lf 132507057873069)) (node (node (lf 1187857) (lf 1032294) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 120410416439491) (lf 3227913)) (node (lf 88520954929289) (lf 66524279136297) (lf 46734747664404) (lf 3342673)) (node (lf 2214846489) (lf 139100906021037) (lf 6376005665) (lf 983047))) (node (node (node (lf 73735) (lf 16107044918) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 11953868503918762827842) (lf 7584186416)) (node (lf 5570224147) (lf 132504104607917) (lf 7315628109) (lf 3277077)) (node (lf 102814874558611) (lf 105565532881048) (lf 14564368585) (lf 3187075)) (node (lf 3422871587) (lf 69823350956091) (lf 7315677253) (lf 12885426193))) (node (node (node (lf 237585) (lf 119859653066816) (lf 237585) (lf 237585)) (lf 4094009381) (lf 13893181639) (lf 6577340466)) (node (lf 46732801187861) (lf 33538661834773) (lf 14966989007) (lf 3227943)) (node (lf 6241624093) (lf 104466222637210) (lf 14698496154) (lf 15704563818)) (node (lf 95119098552483) (lf 106115691405487) (lf 15638003880) (lf 1032209))) (node (node (node (lf 385041) (lf 14227914836) (lf 385041) (lf 385041)) (lf 4228259887) (lf 128107668906121) (lf 8523595838)) (node (lf 7822230220957683957892) (lf 846777897163456660) (lf 132505178595529) (lf 3309887)) (node (lf 6375596059) (lf 68723839311925) (lf 68725718556701) (lf 12482723847)) (node (lf 92370185240710) (lf 141300197744825) (lf 68727060930667) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 128654940913716) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 3615931174303144902723) (lf 139104396091565)) (node (node (lf 663569) (lf 15704506474) (lf 663569) (lf 663569)) (lf 62125695672361) (lf 981897982156300482) (lf 3244301)) (node (lf 6789122479188201341064) (lf 66524816023605) (lf 118761551593620) (lf 3178845)) (node (lf 4362346525) (lf 139101174472885) (lf 51683221176352) (lf 1032199))) (node (node (node (lf 1122439) (lf 105565599039546) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 117111747322053) (lf 132507192074417)) (node (lf 10403094675) (lf 3691421747) (lf 14027432133) (lf 3227927)) (node (lf 120407194820755) (lf 33539064487979) (lf 119311240331416) (lf 1089553)) (node (lf 11476967587) (lf 69823350956079) (lf 7248560196) (lf 14228267092))) (node (node (node (lf 630813) (lf 12885884992) (lf 630813) (lf 630813)) (lf 11879686315) (lf 44535120453701) (lf 8389492796)) (node (lf 86321931657363) (lf 33538661720085) (lf 16040714443) (lf 3244331)) (node (lf 12684861595) (lf 1548349) (lf 8389369947) (lf 1089662)) (node (lf 774711505958748292) (lf 105565935485086) (lf 59380809351210) (lf 10200989720))) (node (node (node (lf 647199) (lf 138552693194836) (lf 647199) (lf 647199)) (lf 279249568330498086) (lf 8560262138234951729288) (lf 17248944320)) (node (lf 10256524826167014998022) (lf 279253966913945622) (lf 5704933443) (lf 3342661)) (node (lf 10805829787) (lf 68723570810909) (lf 8523604059) (lf 13422362631)) (node (lf 26940786663461) (lf 141300197728433) (lf 7315742765) (lf 109962437656616)))) (node (node (node (node (lf 1597587) (lf 12080627764) (lf 1597587) (lf 1597587)) (lf 58827831861283) (lf 1613893) (lf 1135037413930401964)) (node (node (lf 1712273) (lf 16912449656) (lf 1712273) (lf 1712273)) (lf 91882494582086001678942224) (lf 5167996997) (lf 3162383)) (node (lf 7969822190145161560200) (lf 66524816023593) (lf 1827033) (lf 3318163)) (node (lf 106113677893785) (lf 139100905971869) (lf 876643) (lf 11274616849))) (node (node (node (lf 1122313) (lf 12483084346) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 954875284611965060) (lf 141303419314353)) (node (lf 29138736029715) (lf 3959873587) (lf 1695823) (lf 3244315)) (node (lf 981871590655615122) (lf 279256166205636650) (lf 423388948615282762) (lf 12080685108)) (node (lf 29139809902627) (lf 69823216705591) (lf 56631493189671) (lf 1187942))) (node (node (node (lf 1679505) (lf 119860189937736) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 40136872591368) (lf 140754468831420)) (node (lf 117108525670547) (lf 270245118056103956) (lf 5436465225) (lf 3211569)) (node (lf 846764701413228692) (lf 68723839311931) (lf 68725718605901) (lf 1187975)) (node (lf 56628003282983) (lf 35738222010401) (lf 131407411765419) (lf 116558433779736))) (node (node (node (lf 1695889) (lf 131956025983066) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 58829979639883) (lf 3219847)) (node (lf 711652314142883974) (lf 1515577) (lf 12470404363979179180050) (lf 3342663)) (node (lf 10671579287) (lf 95509714830349899516968988) (lf 69825364451407) (lf 14630469639)) (node (lf 252224121671548936) (lf 9445602264933595545776) (lf 7584194605) (lf 128654135607336))))) (node (node (node (node (node (lf 286739) (lf 12080037940) (lf 286739) (lf 286739)) (lf 128105521160359) (lf 1597507) (lf 110016824881924623630434348)) (node (node (lf 1695903) (lf 16107044966) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 120410282221763) (lf 3350935)) (node (lf 252219172996677640) (lf 35737953558569) (lf 51132995510293) (lf 3342667)) (node (lf 14966841503) (lf 103916399665325) (lf 122610177917086) (lf 15704580202))) (node (node (node (lf 1351813) (lf 14630469686) (lf 1351813) (lf 1351813)) (lf 129204361732267) (lf 5167980613) (lf 131407344681134)) (node (lf 5570207763) (lf 132504104607919) (lf 7315529805) (lf 3326223)) (node (lf 10404368998033204142098) (lf 101716973658265) (lf 1826967) (lf 3342701)) (node (lf 2885984291) (lf 1564735) (lf 6913024035) (lf 1187894))) (node (node (node (lf 110512261243017) (lf 12483280954) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 12027628456416746422278) (lf 811091)) (node (lf 29139004497941) (lf 92484965266054652776169490) (lf 6375989323) (lf 3178789)) (node (lf 6241394717) (lf 103916399583387) (lf 14899962058) (lf 14228168788)) (node (lf 3557105701) (lf 96111964126363120197550110) (lf 132506789159081) (lf 1187960))) (node (node (node (lf 1679533) (lf 138551887888456) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 128107132035269) (lf 1040478)) (node (lf 117110136348821) (lf 103366442524820) (lf 7583965257) (lf 3277117)) (node (lf 6375612447) (lf 68723570860061) (lf 8389369933) (lf 12080701492)) (node (lf 88858040197222780681601030) (lf 292766964886405152) (lf 130857655943338) (lf 10201530392)))) (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 6644342851) (lf 139104127639757)) (node (node (lf 139273) (lf 131957099724906) (lf 139273) (lf 139273)) (lf 62125695688745) (lf 129206509461699) (lf 3326217)) (node (lf 119307817394327) (lf 66524279136281) (lf 50583239688212) (lf 3227987)) (node (lf 4362346527) (lf 139100906021021) (lf 6241787937) (lf 1106040))) (node (node (node (lf 188423) (lf 983094) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 112713432342723) (lf 7583957040)) (node (lf 5570256915) (lf 132504104607913) (lf 14027432139) (lf 3326229)) (node (lf 120407060603027) (lf 101716906541208) (lf 14564368537) (lf 3219847)) (node (lf 6644129827) (lf 35738356211759) (lf 7315677221) (lf 12886089792))) (node (node (node (lf 368657) (lf 12885737536) (lf 368657) (lf 368657)) (lf 7315234853) (lf 13893165251) (lf 2072701)) (node (lf 10182836931263069331474) (lf 29140480991253) (lf 16040730831) (lf 3309863)) (node (lf 3394471143134332141588) (lf 855787295844155546) (lf 122060489179290) (lf 16107217008)) (node (lf 99517145063587) (lf 106115691405471) (lf 1925227) (lf 1187966))) (node (node (node (lf 647185) (lf 128657088397396) (lf 647185) (lf 647185)) (lf 3154468903) (lf 8560262142083443769540) (lf 141304224686273)) (node (lf 1237015) (lf 34638441930791) (lf 132505178579145) (lf 3350935)) (node (lf 4228112407) (lf 68723839311917) (lf 105181121517887267174711324) (lf 12483354682)) (node (lf 95668787273862) (lf 141300197744801) (lf 62129722712109) (lf 11274731560)))) (node (node (node (node (lf 1335431) (lf 131953475846196) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 13624713411) (lf 1135039063399416012)) (node (node (lf 1187977) (lf 16107110512) (lf 1187977) (lf 1187977)) (lf 62126769446957) (lf 1053955576194228418) (lf 3260685)) (node (lf 7969822190145161576596) (lf 31339638497305) (lf 14497259668) (lf 3277149)) (node (lf 4362346521) (lf 139101174472877) (lf 6308888608) (lf 1106046))) (node (node (node (lf 1237127) (lf 109963645616186) (lf 1237127) (lf 1237127)) (lf 837765199746654370) (lf 918844288368394372) (lf 141303419347177)) (node (lf 10403111059) (lf 3959857203) (lf 15906513101) (lf 3277079)) (node (lf 120409073901723) (lf 34638576115755) (lf 1794139) (lf 1187973)) (node (lf 11476983971) (lf 69823350956063) (lf 7248560164) (lf 14630469649))) (node (node (node (lf 630829) (lf 138551351017536) (lf 630829) (lf 630829)) (lf 11611234469) (lf 44535120453641) (lf 8389361724)) (node (lf 99516071190675) (lf 270246767524986916) (lf 14966972615) (lf 3260715)) (node (lf 10805813397) (lf 35738222026805) (lf 6241869853) (lf 139271)) (node (lf 810742502000967812) (lf 105015844126878) (lf 486447590205374506) (lf 102264782405656))) (node (node (node (lf 9961593105864873607174) (lf 14228111444) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 8560262142083443769480) (lf 3162371)) (node (lf 10256632915856606773254) (lf 252231819058266134) (lf 5704933395) (lf 3162439)) (node (lf 10805829783) (lf 95507501207548606221221916) (lf 6376087583) (lf 13422878792)) (node (lf 26940786663433) (lf 141300197728417) (lf 68726792478797) (lf 116559507521576)))) (node (node (node (node (lf 1597603) (lf 12482723894) (lf 1597603) (lf 1597603)) (lf 10994520702001000833058) (lf 4899512387) (lf 1135039063399170220)) (node (node (lf 1204243) (lf 1032312) (lf 1204243) (lf 1204243)) (lf 91882494649641645491191824) (lf 6241755211) (lf 3211535)) (node (lf 1269787) (lf 66524816023577) (lf 1777863) (lf 3178861)) (node (lf 725166411895472272) (lf 7084401006900703232156) (lf 811075) (lf 11275477032))) (node (node (node (lf 40134926082057) (lf 128655343566906) (lf 40134926082057) (lf 40134926082057)) (lf 3288703019) (lf 1630279) (lf 9445818464107210014896)) (node (lf 46730922074131) (lf 3691405347) (lf 5436465227) (lf 3277083)) (node (lf 1286173) (lf 279256166205636634) (lf 423388948615282714) (lf 1089590)) (node (lf 2751766563) (lf 69823216705583) (lf 6913015878) (lf 15704342545))) (node (node (node (lf 1286277) (lf 13422608456) (lf 1286277) (lf 1286277)) (lf 12684992677) (lf 43985364631560) (lf 17181941948)) (node (lf 117110136283283) (lf 270246767524872212) (lf 7583965263) (lf 3244337)) (node (lf 1302559) (lf 33539064504365) (lf 68725718605853) (lf 10201653272)) (node (lf 56628540153895) (lf 35738221944865) (lf 130857723322570) (lf 119856968712216))) (node (node (node (lf 1302663) (lf 14630715482) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 12175256455500821782594) (lf 3227907)) (node (lf 1253401) (lf 35737953558581) (lf 1744981) (lf 3162443)) (node (lf 12819095707) (lf 106115557187765) (lf 69825364451359) (lf 14630838362)) (node (lf 252227970163589128) (lf 9445602264933595545760) (lf 68727060930637) (lf 131952670539816))))) (node (node (node (node (node (lf 548883) (lf 102266661453876) (lf 548883) (lf 548883)) (lf 128104984289445) (lf 4765294659) (lf 139104396091627)) (node (node (lf 1695919) (lf 983142) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 129206375243971) (lf 3178761)) (node (lf 88520954929301) (lf 35737953558553) (lf 50583239802948) (lf 3178833)) (node (lf 1318945) (lf 103916399665309) (lf 6376104017) (lf 16107044871))) (node (node (node (lf 1613957) (lf 835638) (lf 1613957) (lf 1613957)) (lf 102815948431523) (lf 5704851525) (lf 1974385)) (node (lf 1812127763) (lf 106114751766697) (lf 6241755205) (lf 3195157)) (node (lf 102815008792731) (lf 106115288604825) (lf 1630359) (lf 3285391)) (node (lf 3422855203) (lf 35738356244535) (lf 7181459523) (lf 12482723857))) (node (node (node (lf 6198790635083801870468) (lf 109964048269376) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094042157) (lf 12027736546106338197510) (lf 811059)) (node (lf 46731190542357) (lf 1482805) (lf 6375989319) (lf 3195173)) (node (lf 4093878293) (lf 105015911211163) (lf 14899962010) (lf 14630821978)) (node (lf 3557138469) (lf 96114251527134608856825886) (lf 16108036296) (lf 16912449553))) (node (node (node (lf 918828892453732484) (lf 13422805064) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719403) (lf 128107668906181) (lf 1040446)) (node (lf 6641530511650192507012) (lf 101167217803412) (lf 101553901283135817486237712) (lf 3309885)) (node (lf 2080595991) (lf 35738221977645) (lf 8389369885) (lf 442375)) (node (lf 88859811120685952352403462) (lf 141300197744829) (lf 1941613) (lf 138548666662936)))) (node (node (node (node (lf 1335429) (lf 119858847760436) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 5033746499) (lf 139104127639725)) (node (node (lf 270353) (lf 15704457322) (lf 270353) (lf 270353)) (lf 62126769446959) (lf 129207314800843) (lf 3178765)) (node (lf 88520954912905) (lf 35737953542185) (lf 119311307415701) (lf 3277139)) (node (lf 35736342732825) (lf 106115557138605) (lf 6308986960) (lf 16912449543))) (node (node (node (lf 319495) (lf 16912449590) (lf 319495) (lf 319495)) (lf 129204361715875) (lf 117111478853827) (lf 62129655382064)) (node (lf 3025491222364862709779) (lf 7084346957107568115856) (lf 13758980293) (lf 3162391)) (node (lf 120409073885339) (lf 105565532782744) (lf 14564270233) (lf 1089543)) (node (lf 3615787041520735256611) (lf 35738356211743) (lf 6644342821) (lf 13422362641))) (node (node (node (lf 630801) (lf 128655746220096) (lf 630801) (lf 630801)) (lf 7315365933) (lf 927851487757353094) (lf 68726792364093)) (node (lf 10182981046451145187346) (lf 33538930286629) (lf 13893198023) (lf 3162411)) (node (lf 10805813403) (lf 103366643761306) (lf 6241869909) (lf 1089656)) (node (lf 99517413499043) (lf 105565935583406) (lf 59930565173291) (lf 92369177608216))) (node (node (node (lf 253959) (lf 131955623329876) (lf 253959) (lf 253959)) (lf 4228243499) (lf 7969930299079227113608) (lf 17249042672)) (node (lf 30238247673875) (lf 34638307680295) (lf 1080978823360118928) (lf 3178821)) (node (lf 6375596055) (lf 68723839311901) (lf 1826911) (lf 12885426183)) (node (lf 95668720124038) (lf 141300197728441) (lf 8389501035) (lf 102265856147496)))) (node (node (node (node (lf 1597575) (lf 12080578612) (lf 1597575) (lf 1597575)) (lf 58827831877675) (lf 13624729795) (lf 1135039063399415980)) (node (node (lf 1319057) (lf 138554572243056) (lf 1319057) (lf 1319057)) (lf 62126769446953) (lf 1053962173398221003) (lf 3293453)) (node (lf 7969822186296669536392) (lf 66524279119913) (lf 118761551593620) (lf 3162463)) (node (lf 87045020344130017658339344) (lf 139101174472861) (lf 6174670880) (lf 10200743953))) (node (node (node (lf 1368199) (lf 116560715481146) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 954873085387358340) (lf 141303419347153)) (node (lf 84672462880915) (lf 3557187619) (lf 15906480325) (lf 3162395)) (node (lf 120409073868947) (lf 34638576115739) (lf 52233044189267) (lf 10201636888)) (node (lf 93469629776035) (lf 34638576148527) (lf 6577225764) (lf 14630920282))) (node (node (node (lf 1207006484530167824) (lf 12885934144) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 12684992683) (lf 44535120437257) (lf 68726725247036)) (node (lf 117108257235091) (lf 270246767524986900) (lf 16040845519) (lf 3309867)) (node (lf 12684894365) (lf 35738222026797) (lf 51133398294605) (lf 1187847)) (node (lf 1368103) (lf 1581121) (lf 58830449360938) (lf 105563317338136))) (node (node (node (lf 1302673) (lf 14630568026) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 8560262142083443753096) (lf 3187075)) (node (lf 10268893331) (lf 279253966913847318) (lf 6107586627) (lf 3211591)) (node (lf 12819112095) (lf 95509714830349899919622172) (lf 8523604047) (lf 14227767303)) (node (lf 26940786647049) (lf 141300197630113) (lf 8389533805) (lf 119858042454056)))) (node (node (node (node (lf 873787397950718084) (lf 12885426230) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 46734412128323) (lf 132507192090831)) (node (node (lf 1543675923) (lf 16912466044) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 7315497035) (lf 3244303)) (node (lf 50031738724379) (lf 66524279021593) (lf 1777815) (lf 3195245)) (node (lf 864779649745617040) (lf 9298023808194401697964) (lf 811043) (lf 12080021521))) (node (node (node (lf 9740061028098951421958) (lf 131953878499386) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 3020251173) (lf 56629748359235) (lf 9445818464107209818288)) (node (lf 29139004465171) (lf 3691405331) (lf 5436465223) (lf 3178785)) (node (lf 2214830107) (lf 270248416591036442) (lf 414381199000682522) (lf 12483338298)) (node (lf 3557072931) (lf 69823216705567) (lf 6913015846) (lf 16107044881))) (node (node (node (lf 1417349) (lf 128656283091016) (lf 1417349) (lf 1417349)) (lf 15906218149) (lf 43985364615176) (lf 140754468831420)) (node (lf 99516339658901) (lf 103916265447573) (lf 5436448841) (lf 3309873)) (node (lf 2214846491) (lf 33539064504349) (lf 6241820749) (lf 11274616839)) (node (lf 56628003266595) (lf 292768064666533936) (lf 130857723322538) (lf 10201382936))) (node (node (node (lf 1433735) (lf 138553095848026) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 12175328513094859710530) (lf 3260675)) (node (lf 252219172996694036) (lf 31339772813353) (lf 51132995625029) (lf 3195211)) (node (lf 14966579355) (lf 106115557187757) (lf 12913288357382577569822) (lf 835591)) (node (lf 252227970163572744) (lf 9445602264933595480224) (lf 68727060930605) (lf 11275272232))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228618183091011 0x228440f83131009 0x2296189881e9147 0xb9a453c0e30a2d) (w 0x10542ee48a9839a 0x22b634e80749157 0x1cb434e48af8cf6 0x22c600580750cf2)) (q (w 0x194a459c1e103c6 0x22de2fb88b586d6 0xd2a45cc3bb0ccd 0x183403348bb86fa) (w 0x1cac38348bd8c1e 0x6e42da48bf8d36 0x19d4395868e9183 0x231600588c380ae))) (q (q (w 0x12442f148c78196 0x19d633a800a9193 0x15c465c67b0d21 0x19a467c69d119b) (w 0x177c2f282610962 0x234e1c688bc91a3 0x230e00581c71185 0x151a46ac1dd05e1)) (q (w 0x6142a348d7826e 0x106c2db48d98696 0x2376258865891b7 0x237e258825900cd) (w 0x222470c59b0bad 0x121424580670446 0x222471c12f026a 0x89c11680670902)))) (q (q (q (w 0x4dc09a88e3003e 0x17bc2e848e3825e 0x17a42e948e58b36 0x1cac37748e78b36) (w 0x99c10e48e98dfa 0x19e42ce800a91d7 0x17fc02b467b8cf6 0x16642da48ed8bfa)) (q (w 0x23c621385b691df 0x23ce15982ff05b1 0x23d615a836105a9 0x1b5635e87270da9) (w 0x1be247bc3930cb5 0x23e634f86f98e52 0x16da365c7290d95 0x11042de48fb8b32))) (q (q (w 0x23fe2a9865491fb 0x842480c39500cd 0x15cc3344903855a 0x241e2b78668920b) (w 0x1532484c4310a21 0x1952485c581091e 0xe241a5490d86b6 0x24462fb88ee921f)) (q (w 0xf4a35cc72d0d71 0x1cac35b4913830a 0x245621985108d6f 0x199248bc61300cd) (w 0x15dc33249198ade 0x247621e85bc9237 0x16fa48fc2810111 0x16642e049218b32))))) (q (q (q (q (w 0x24962cc85bc9247 0xb8a48bc611122d 0x15dc33549278726 0x24ae1c9865c9253) (w 0x1942496c2b305b1 0x1924285492f8bee 0x24ce27285949263 0x1a9249ac3610679)) (q (w 0xfe2342c0750d0a 0xb8a352c321055a 0x1cac38b493786fa 0x24e626086648e2f) (w 0x1ba249dc5f70ca5 0x1d41e286a10e4e 0x24f61d886688dd3 0x8440d9827b03dd))) (q (q (w 0x199a49fc3490426 0x7a410749418762 0x251615683fa9287 0xb924a3c64511e1) (w 0xf408249498726 0x19c1cb865c9297 0x184e32c86130c22 0x184a480c3971201)) (q (w 0x1841cf46138cda 0x12bc21c439f8742 0x1cac37e43a1882a 0x253621385b28dfb) (w 0xb5a4a7c5eb0ca1 0xdac32a49518192 0x25562f7865092a7 0xd2233ac6770ce9)))) (q (q (q (w 0xae433a4677874a 0x22be457869092af 0x14224acc5610ca1 0x1a3c02b495b8192) (w 0x257e2f4894c92bb 0xc4c15a835505a9 0x258e06282d692c3 0x175c2e9849f08f9)) (q (w 0x25962728628893f 0x259e125824507c9 0x19e2467c8cf00e9 0x31407f46798e5a) (w 0x17a42d94969831e 0xbc24b6c59b12d7 0xd4c171496f8762 0x17bc32949718ca6))) (q (q (w 0x17c421485b292e7 0x13d446249758b36 0x25e62b1897789e6 0x19824bdc1dd0b81) (w 0x106c28c497d8bce 0x2606336866292ff 0x192a4c1c5ef12b1 0xe9c17949858586)) (q (w 0x26262b78544930f 0x18ba4c5c4250b65 0xaec179498d89ca 0x26462cd85b4931f) (w 0x16d24c9c18b0b29 0x19824cac59b0bde 0xe94334499786a6 0x266e21385069333)))))) (q (q (q (q (q (w 0x16d24afc59b12bd 0x6542c8499d8bce 0x26860e282d8933f 0x23ea4d1c43d08dd) (w 0xacc32549a5838a 0x26a61aa833c934f 0x26ae2cc81e10b7d 0x163a4d6c1c505a9)) (q (w 0x7742df49af89ca 0xb624d9c5991363 0x179c2d949b58192 0x26e60e288ee936f) (w 0xcba4ddc41b0a2d 0x26ea194c32901c6 0x179c32d49bb8172 0x26fe15982d4937b))) (q (q (w 0x19524e0c5a10b79 0x38c08d49c386c2 0xc343d087990a5a 0x25c04a82fb0606) (w 0xe941a983f8938b 0x272631185dc938f 0x16ca4bdc59912f5 0x3b417949cb8bee)) (q (w 0x273e0dc85b6939b 0x192a4e8c3bb0cd1 0x1a7c03a45a98b52 0x274e2f489908d3f) (w 0x266a4eac3ab0ccd 0x27143d249d789e2 0x27662cc864a938b 0xd2a4edc1950b2d)))) (q (q (q (w 0x277e07d89dd816a 0xbca22cc42708b1 0x16424f0c2b30606 0xe944e649e38286) (w 0x23ce0e288f2939b 0x16d24f2c5991395 0xad416a49e78bf6 0x8c013851893d3)) (q (w 0x8c0ac891693d7 0x27be20a849493db 0x192a4f8c72b0d35 0x166c44149f3856a) (w 0xacc40e49f58b32 0xdc48f49f7856a 0xaec1d382f0923f 0x27ee2cc894c93f3))) (q (q (w 0x278e2b389e30ca9 0xf3e1e88083079d 0x9840a988dd00cd 0x18621e8c5470a8a) (w 0x207a4fec06300c2 0x22e433389ff8756 0xaec1dd833c9403 0x16e42ce842a9407)) (q (w 0x1cac37a4a058b6a 0x1d44f886d88deb 0x19430b4a078532 0xdf41fc46158c2a) (w 0xd240a988d08c2f 0x4ac1a548d186a2 0x1234033801f0702 0x123420c4a098906))))) (q (q (q (q (w 0x283610a88e69417 0x53e0b9814f0339 0x6e414481d70411 0x16642da862b0b7e) (w 0x283a508c5f7141f 0x21cc509c38312fa 0x11ca50ac0451422 0x6c400f844911b6)) (q (w 0x171410982110372 0x3dc50a886f055a 0x1de43a2852f008a 0x151c43448db8b32) (w 0x5ec0c186650ae6 0xe0c3bc89dd01f6 0xd2c4718544942b 0xd4c29288690692))) (q (q (w 0x194c32586650a6e 0x285443985f7125e 0x1d14490866705de 0x208c2cc87790f66) (w 0xfd44ef452590ea 0x6e410549df82ea 0x20340eb82ef05aa 0xd4c1be85bf0cce)) (q (w 0x1714156882307f2 0x149443789df142b 0x1de446d87db061a 0x208c43888750b32) (w 0x11bc25b865e8a4b 0x224033844b09d2 0xff415082a70336 0x1ecc3a2838307f6)))) (q (q (q (w 0x277e022852f0ef2 0xdf41bf81b103a9 0x17141fd82130422 0xfea50bc86f055a) (w 0x18ac329828906a6 0x5d407d4a198bee 0x27761c183fd13ba 0xfec0ba83810339)) (q (w 0x286443782ad142a 0x1f6c18689dd10e6 0x21c443a852511b6 0x208c3bc87b30b32) (w 0x18b436e829882eb 0x11bc37884d90e52 0x16dc20d84070856 0x78c21e82090372))) (q (q (w 0x17ec490892503ae 0x11440f88a0f0bf2 0xf5c3d8886f0b32 0x11408c83f71046) (w 0x171449f45258a5e 0x1de41fb83f50a4a 0xfde29780450232 0x277c4398a11142d)) (q (w 0x11408c819907ee 0xfde0ba87450a5e 0x14961a5814f07f1 0x21d4332856f0a51) (w 0x24fe119834891b7 0x19ba4eec5730cc9 0x10f446d846b1426 0x11ae2e2886f124a))))))) (q (q (q (q (q (q (w 0x17dc43983830a49 0x1ecc10581b90b6a 0x17dc330887291b7 0xa241f9862b0bce) (w 0x166449081d711b6 0x139c45f807491b7 0x24642448544917f 0x19c2a9886d10d2)) (q (w 0xe041bf865512e6 0x1ecc3a2852506a6 0xab4437866d10e6 0x11ac43a88db10de) (w 0x18aa0bac3f702ea 0xe0c1fd8289137a 0x190a1fbca1910e6 0x19c27686530bce))) (q (q (w 0xe0c1c0837f10e6 0xab42e283fb06a6 0x1d140ba83f710de 0x19420bac86b0f66) (w 0x11408943f78aa6 0x236e0d981d488d7 0x277e059815101d5 0xb5a508c3830cbd)) (q (w 0xd22509c3530172 0x9a41784a158462 0x238c2a34a1784d6 0x1d141a489190a8a) (w 0x277443487790f66 0x1bc639486f09433 0x286e02b842b0d26 0x16f432584110889)))) (q (q (q (w 0x232c36d4a1d8b32 0x2872465c29900ae 0x15e42bb807511f2 0x16642df81e30cca) (w 0x1ec43bb886b10ea 0xc8440682b308a2 0x2a0bac1751046 0x10442de46798cf2)) (q (w 0x287e2b2865091f3 0x18f631e84b50c81 0x194a320c55310d1 0x19142d94a218bd6) (w 0x15c38d86969447 0x189c326866e8d2f 0x21cc1c18a18944b 0xb5a50cc875144a))) (q (q (w 0xf044674a258292 0x22be45788ec944f 0x1cb42ea86ff08f9 0x7c34e859b080a) (w 0x8c4116807510da 0x19a404483c10786 0x8542a2856f0b02 0xd240cc88e3026e)) (q (w 0x154c43485251176 0x1ecc3a286510aca 0xdf43bc87b10eee 0x22450485dc91c7) (w 0x8ac11982310332 0x17bc43683490a4a 0x1a9448d88e30bce 0x1de43d9874506fa))))) (q (q (q (q (w 0x19a2292c2ad1046 0x28261e188ed8af2 0xdcc1b8856500ad 0x1952514c6530ca2) (w 0x15a515c56706e6 0x21b2516c6010c06 0x238c2f780890c3e 0x22ec1a4827f02e6)) (q (w 0x1ecc1be86a50a4a 0x149615688230ef2 0x193c02b824d05a9 0x61c2cb48e38aca) (w 0x15c1a984a507f2 0x28a4471865506e2 0x203415983031456 0x1a7439686910a4a))) (q (q (w 0x19941e0857700ea 0xab43d887770cce 0x21d433688731412 0x208c4388a1910de) (w 0xf042bb80748a4b 0x1cac34d86670cca 0x1ec43bb8a290d1e 0x1a44516468f9412)) (q (w 0x15dc03a869d0e5a 0x1ddc33386650782 0x1a3c5158a090f62 0x1494190880d0d1f) (w 0x21bc336887510e6 0x8da292c8231432 0xa24316469184b2 0x14941be83fb0d37)))) (q (q (q (w 0x282451588ae8d3b 0x61c43985950aee 0x285c1fd84010706 0xc0c314862d0512) (w 0x139434e880d0566 0x21d429287b10eee 0x208c438817510b2 0x1a764f8807482eb)) (q (w 0x22be333891b144d 0x12641268a091456 0xacc18182d50ca6 0xdfc406887300ce) (w 0xd4c1be83830702 0x5d443782ad07f6 0x1ec43bb87b30e8a 0x21c443a85251046))) (q (q (w 0x238e115834882eb 0xb524f8c8bd0cb5 0x19a50cc247048a 0x1972513c6090c16) (w 0x28b64398a298706 0x21d2517c0bb01fd 0xc8440688230d1e 0x5d62928a2d02ea)) (q (w 0x152a292c17f0695 0x11408d468f8bb2 0x28c60cd8402945b 0x1512519c4e908dd) (w 0xe943334a35891e 0x5d60ba8875146f 0x28a251cc0450231 0xc441f04a298cda)))))) (q (q (q (q (q (w 0x9c1d04a3b832a 0x27be25789ee8743 0x53a4efc02313bd 0x940e9414f812e) (w 0x75601281d483a7 0x10d221dc0270875 0x9c21c4435804e 0x7be01b81ee8873)) (q (w 0x7b20f5c03703d5 0xd407d41ed806e 0x67604b819c81f7 0x122475c23d11d5) (w 0xcc02340498066 0x67e04b819e808f 0xac2157c099055d 0x8c07542b18132))) (q (q (w 0x3a601180e881d7 0x13ba073c02301cd 0x9c21b409b8136 0x10de01c844e804f) (w 0x139a227c25511b5 0xc422344e78126 0x11160188444888f 0x7920f3c02f03cd)) (q (w 0xb407a41e5805e 0xa66048829881eb 0xa6a0cbc08f032d 0x24414e429b8122) (w 0x3ce01680f2853b 0x22ca277c31112d1 0x19f400548b3805e 0x19fe33f800a8cfb)))) (q (q (q (w 0x2a340c6810015 0x1a5402b400b8d06 0x1a4e34980568d07 0x1d202bc69900ad) (w 0x1a8c03a46958d42 0xb1637082c480eb 0x13ea34cc70d09f5 0x1c3c27d46a18e22)) (q (w 0x1a8e39586ae89f7 0x1a9a357c72b0d9d 0x1cb436346a78e5a 0x1b3e39686d08d8f) (w 0x1c7a368c72d0dfd 0x1cb416246e18e5a 0x1a2e394868a858b 0x1aca354c7290d51))) (q (q (w 0x1ca436446b38e52 0x19f6394867c8d93 0x19fa34cc7290d31 0x1c9c341467f8e4e) (w 0x1a5639386948d07 0x1a0237fc71b0e05 0x1c6c03a46818e36 0x1ab637686ac80eb)) (q (w 0x2a346c6ed0d19 0x1bb402b400b8dda 0xd601a801e80af 0x7a040c081003d) (w 0xcc00f40298052 0xde01b801e8067 0x7a01cc039003d 0x1fc00f407d80fa))))) (q (q (q (q (w 0x1bb63ac801e80ff 0x7a381c75b003d 0x1db400f470d8efa 0x1c463b0801e8e1f) (w 0x7a38dc781003d 0x1d9400f471f8eba 0x1ca63ba801e8e4f 0x7a395c785003d)) (q (w 0x1e3400f472d8f2a 0x1d6e3c8801e8eb3 0x7a3aec769003d 0x1de400f47618ee2) (w 0x7e3c4801e8ecb 0x222009c0130111 0x5c0444015802a 0x2263988088802f))) (q (q (w 0xfa021c02b0085 0xac020403f8056 0x10e04680428083 0x10201fc08d007d) (w 0x840244041811a 0x11e01080468093 0xa2227c025089d 0x8401940298e5e)) (q (w 0x1bb639986ec8067 0x222381c7350e05 0x1d1c38640898e6a 0x1c3e39f870e8e1b) (w 0x1c6a388c7390e21 0x1cdc38f471b8e92 0x1c9e39d87268e3f 0x1caa394c7430e51)))) (q (q (q (w 0x1d4c396472b8e96 0x1cc63a787588e5b 0x1d7239ac7510eb5 0x1d043b047378e7a) (w 0x1d263a287648e87 0x23ba00fc74d003d 0xc1446a474b8386 0x1792182c2bb074e)) (q (w 0x26b23a8c5dd04b2 0x74a187c2b5061e 0x1d6617382e504ba 0x18723adc1c511e9) (w 0x4e230ec5dd0ea2 0x10cc237475d80c6 0x18c431a85dc8ec3 0x222c4bd88308ecb))) (q (q (w 0x17bc44647699006 0x166c2d9476d8bee 0x20cc49e881c8ee3 0x27d42f785b28eeb) (w 0x1df63b888928ef3 0x224a3c0c17f0271 0x17bc44947858ba2 0x27fa3bec77d0f13)) (q (w 0x207a3c6c66913a2 0x1dd23c8c3ab0776 0x16842df47758f1a 0x135426884188f1b) (w 0x17943a882348f2b 0x177246dc08709a2 0x289c2ef4969944e 0x274444e49ad8466)))))))) (q (q (q (q (q (q (q (w 0x6da4ffc82d1082 0x67251ec27f0506 0xf40ff417982f2 0x17bc4144a3f863e) (w 0xc3418587ce9483 0x1fb418f87d29487 0xe441724a439486 0xe9c19e4a4581ca)) (q (w 0x138c26e88ce948f 0x163c0c8818b1493 0x1f0c44a87e50b22 0x8cc4684a4b8f16) (w 0x132c26a847491a3 0x293e15d82f0949b 0x1fb2187c355061d 0x294e3f58a518606))) (q (q (w 0x294c18583171009 0x1fc418b880894a7 0xc6c18987ea94ab 0x157c4674a5594aa) (w 0x22c252bc5911236 0x167c2c780a1097a 0x142429e853b0b3a 0xef425ec54f0c96)) (q (w 0x1d7c3cd8669077e 0x1ae635c88ac94b3 0x141a52dc59910d5 0x297e2af8a5d8852) (w 0x30c1ae867512ba 0x27a42ce859f0196 0x298615a864b05b2 0x298e0cb86830d85)))) (q (q (q (w 0x22f2532c5e70cb1 0x299e32c865d072e 0x942534c5f30e95 0x1ae409142518be6) (w 0x71418b8a608d73 0x1ed43fb887d14d7 0x543864a6d8ef6 0x29be3db80170026)) (q (w 0x1652538c59b0c95 0x1172539c093011e 0x299c42b445d89ca 0x29d63a987cd1126) (w 0x27a404f8315019d 0x15444ae835d05b6 0x94253bc2b50aaa 0x70c1ab8291042e))) (q (q (w 0x1f14533888e842f 0xef446742518e9e 0x153c2844291877e 0x2234272885e94f3) (w 0x29f60ee878c94f7 0x233408181c114ed 0x163635385550b1a 0x1a9e1ae81c105a9)) (q (w 0x163a128c25110a5 0x29fe2a88a7789be 0x22c2540c52d0a21 0x165a541c1db03b2) (w 0x13dc3254a85832e 0x16d2544c5a7150f 0x29d41a9859b137a 0x71418b830f05aa))))) (q (q (q (q (w 0xb624dec2b51006 0x22724ddc5b71376 0x206c44f89bd937a 0x179c1a9866294eb) (w 0x166c0e285b505aa 0x233a331c317056a 0x21f2545c7b90efe 0x2a3e3328a8d8ae6)) (q (w 0x277443f46638cc6 0x1fb2331ca750cc6 0x198c3fb857313a2 0xeac334466394ea) (w 0x15cc53387f11523 0x1e7439c87f70ff6 0x1ce63318a751002 0x94644d830f04a1))) (q (q (w 0x2a4e30280570e49 0xb5454ac3530cb9 0x145254bc1c5062e 0x163254cc2d90172) (w 0x1644456869d09be 0xffc0c3891b0b2a 0x219401e8a3f0512 0x13f4296852b0fce)) (q (w 0xc5c15a82d506a6 0x215454c87c70f1e 0xefc1de8a9710fe 0xad41878669074a) (w 0x212a144c1c5062e 0x1edc43f887914ce 0xc3c14485730e8e 0x29d4331873904a2)))) (q (q (q (w 0xa2627c867c84a3 0x203a2c6ca911011 0x29d4128866393ba 0x15cc2788a5884a3) (w 0x1ce615a87f50fee 0x1d1e278854f1335 0x19d23dbc55f14ed 0x27fa52cc4f309ea)) (q (w 0x10f44924a758662 0x2a365468a74952f 0x2a6632285030b6d 0x7145368a9b85b2) (w 0x1a9a536c317056a 0x2a7618b86a7856a 0x2a7e2b1855f1199 0x19942b98a6d10d1))) (q (q (w 0x1ce61288739151a 0x22042788a6b1139 0x1e4c3e5880310ea 0x297239cc2510e72) (w 0x169445845578aae 0xcdc25e48b18b46 0x14f43348121077a 0x203c2a784f10ae6)) (q (w 0x206c40687630f3e 0x1e02090c2510e72 0x13444f742518166 0x19741e88658866f) (w 0x33c354869e87a3 0xf84050813f0516 0xb5c19e83df1476 0xa2e48c83d0827f)))))) (q (q (q (q (q (w 0x146225ec9eb0f3a 0x237425b854b04a2 0x27a2128c3971202 0x7142dc4739838a) (w 0x19741a9873891bb 0x1f141454a6b897a 0x27ac25e8a6b062e 0xeac1aa813e897b)) (q (w 0x1ecc145413f856a 0x17c42e9428b8e8a 0x138c31447458b36 0x12f41454a6b8bf2) (w 0xf422f428b937a 0x26f650e8888897b 0xda50ec8b9105d 0x227a536c0170026))) (q (q (w 0xa2e090828b143a 0xd7c546c0cb05ad 0x8a42ef4aa1856a 0x18a41468a489547) (w 0x1b5410f428d8c56 0x4742a346d5824a 0x1fc2552c353067a 0x24e42c74aa793aa)) (q (w 0x1b0434e8a9f1553 0x107c2834aab8d7e 0x30c284441f89e6 0x2a6c5304aad89ea) (w 0x2abe15a81c514c3 0x2a7c20f8aad0cf9 0x1a7434f88ad12ba 0x15e42bb83bd1563)))) (q (q (q (w 0x2ace55086650cce 0x2aca552caa50cbd 0x1d7c3cd81c7037e 0xad43cd875f14c2) (w 0x1036206864a94c3 0x251e21389470a0d 0x7fa559c59b111d 0x7ea55ac08d0122)) (q (w 0x2ad4557802b005e 0x2aac0cb8a56956f 0x29840e28ab694af 0x2aae213850a94c3) (w 0x298417f83171059 0x2adc52987fe956f 0xc5c5574a6194c2 0x20c255bc7cb0f26))) (q (q (w 0x227255cc857074e 0xa2c5308803156e 0x29861dd882e8517 0xc5406482b505b1) (w 0x29c07a4ab7838a 0x13cc27a86789577 0x2afe54f895b157b 0x22b233dc59f0cf5)) (q (w 0x1084262847d0da2 0x25b44ba85d10cca 0x179c40a88130b36 0x14d432c861314ce) (w 0x1e8439d879f0ec6 0x257420f86789583 0x142220fc0c7017a 0x22b454f841f157a))))) (q (q (q (q (w 0x2b04404441f8d3a 0x20641df83bd0756 0x2b0e55e85069583 0x10844ae80c10cf1) (w 0x2af428485070852 0x30634e88ad153e 0x412560cac10ccd 0x166c4094ac5818e)) (q (w 0x2b26524858e958f 0x196432e825107a1 0x20341e8856f0b1a 0x1cec3d088191582) (w 0xcc4090828b1036 0x9462bb8aa88243 0x1ce2145c1bf1579 0x65c2ca458d862e))) (q (q (w 0x2aa636088ad1272 0x2b06002800909f5 0x233445685771551 0xeac1de83bf0d4e) (w 0x49455d8a2e9553 0x1ad44668243067e 0x162434a88ad0d7a 0xeec1df82b50aee)) (q (w 0x173c10f46b5877a 0x159453185948b9f 0x28be2bb82511272 0x165255dc3bb1059) (w 0xc5c55d4acb89b6 0x33a55dc1210eb6 0x28bc4564acd800a 0x15941268a2f919a)))) (q (q (q (w 0x270c515865313d2 0x2b3e3af879b06c2 0x194c2b286b50cc9 0xd8456789c31456) (w 0x1e6c1d583bd077e 0xeec3f646b58ebe 0x29de2b28a76959f 0x1cc255dcabb159d)) (q (w 0x543884acf802a 0x2aee55d866695a3 0x2aec090875b1005 0x2b4c17f883095a7) (w 0x270a55dcabb1006 0x1902569c7f70aa6 0x180446646418ac2 0x2a1256ac3bd115a))) (q (q (w 0x1a7451786bf094a 0x543934ad784a2 0x2b663d08013002e 0x194a56dc19507c1) (w 0x2b7e1b18add8c06 0x1d8c56a4ae1919a 0x199c2bb85790f3e 0x1954328836306ca)) (q (w 0xef457088ac95ab 0x159c333879f0ec6 0x15e42bb8ad50aca 0xd8c25288ce95ab) (w 0x1954328858f04a2 0x2b8633483bd077e 0x206c56a89d11009 0x1d2a090cabb0242))))))) (q (q (q (q (q (q (w 0xef44564abb8c06 0x29245424ad5877e 0x2b9618b8aa095c7 0x2b9e049808f0b2d) (w 0x2332574c0b91341 0x19b4360878709c6 0x163c3c7876f032e 0x2a745728a570b22)) (q (w 0x19a41d583bd077e 0xb401581008edf 0x2a7416c81bb083e 0x295e0648315056a) (w 0x258e15a835f12c5 0x295e573825114ad 0x292a575c1bb05b1 0x214c33686a701fa))) (q (q (w 0xef41df8a571136 0x1a9e18a86690756 0x19b443789631591 0x1ddc4388849153a) (w 0xc5435388730f62 0x19a41d583bd077e 0x1afc2718a84862b 0x19b434e8aa91056)) (q (w 0xeac3c8882f0ece 0x15dc2bc83bb077a 0x1a9e5728667062e 0x1a9c525c8b91059) (w 0x22e441146a795ce 0x295a353c6a714af 0x1fb2353c6a7156e 0x1a9e3538a859172)))) (q (q (q (w 0x208c3d183150edd 0x1a9c4e889ff0fda 0x2b5218ac1210662 0x199c353c3bb0ece) (w 0x292c2bb8a9d153e 0x293c0ee87b88edf 0x1f0c3d183170776 0x23323b7ca570ede)) (q (w 0x2aa656a86290956 0x28923b7c76f1509 0x1dbc3324a2586be 0x24044be4315862a) (w 0x27bc2d3807b0ba2 0x146433c85cd095e 0x6ec05c80bf043e 0xd7c4f482d7067e))) (q (q (w 0xad4336882b15c6 0x207c367847913d6 0xef456a86950d86 0x199c2bb85790776) (w 0x15dc2bc84fd027e 0x1d9a05fc317153a 0xb6016802f05ea 0x2a1415a8317017e)) (q (w 0x15bc2a38545023a 0x77444440bf95ce 0xc5c41783bb149e 0x209205fc0bf1002) (w 0x48405f813f9172 0xad451240bf8ae6 0x20ac33687908377 0x199c55485a78776))))) (q (q (q (q (w 0x6ec54e85870aee 0xad418b802d062e 0x21445e8494805b 0x35c1a981390cc2) (w 0x280c20a84af01c2 0x14b43f685110a2a 0x27ac198879d0f9e 0x15bc2a3811d0a8a)) (q (w 0x1dbe57485148ecf 0xc5c01687970a5a 0x1dba016c2b50ece 0x1fdc3ee852d062e) (w 0x15cc15a8121005a 0xb618a8a1d017e 0xd4c24a88bd0cc1 0x12bc16b808500ee))) (q (q (w 0x5440598139082a 0x14542a385450172 0x293a05fc9eb0a22 0x1e5e1dd876783ba) (w 0x211e423866d10c1 0xc4015845d0ee5 0x12a425e88208057 0x2b54524828d119a)) (q (w 0x15e429585a70056 0xae1de83bb0aee 0x2ec38986a301e9 0x2b9c08281030ada) (w 0xc64047804f011a 0xcc401580be81eb 0xc644b1856f056a 0x2334535887a8057)))) (q (q (q (w 0x1dec4258ad50cda 0xeec1d580f50056 0x15e42b984fd0242 0x2a7418c89630aee) (w 0xae01683150cce 0x18a431682490531 0x19b43fe80f589ca 0xeac03a87f10dbe)) (q (w 0x1e6c2bb8579077a 0x14ac3f986670ebe 0xcc401587f7017e 0x15bc18a82b50242) (w 0xae01683190ae6 0x1a7c37c82b51379 0x15e42bb878f077a 0x71451f40bf8f8e))) (q (q (w 0x1d436f829d017e 0x1e3c2bb8579077a 0x200454e89d50f8e 0xac33786270cce) (w 0xae5258121005a 0xb60a880b301cd 0x2fe2ca84a30b21 0x4860cb86950d85)) (q (w 0x152a015c02b0cc9 0x47c29e428d82fe 0xd4c4be411f8aaa 0x106c18b873911ba) (w 0x1abc10f43158a32 0x12f63ad802a88bb 0x2b4c29a86b50ccd 0x294225ec02b097a)))))) (q (q (q (q (q (w 0x12f625e85a7862e 0x20b2351c75b0ffd 0xac3ff86a305fe 0x1aa4067402b897a) (w 0xa361468544897b 0x1112351c5e9109d 0x24c52446b58dee 0x6b60d685ce8d87)) (q (w 0x222a2e7c52d0a29 0x14ac28847398b32 0xb6405c83148fe7 0x227c18b82b5038a) (w 0xc560158803113a 0x16424dec0b90a31 0x141a501c1930292 0x12a43144a2589e2))) (q (q (w 0x2abc43a4a4989c6 0x1e4c44e8317062a 0xc5601588030f96 0x1632528c68b0d25) (w 0x200c18a889d06c2 0x12bc21a402b8056 0x1444542c415062b 0x16940ec85be953b)) (q (w 0x20143b388109553 0x1d9c1dd88048ecf 0x294c01587eb1036 0xa723b3c02b102e) (w 0x7f60fe81fb048a 0xd8c557c5ff0ca5 0x278c53b895c956f 0x159c1b2865494ef)))) (q (q (q (w 0x15942fe86509593 0x17f655b8ac912ba 0x2372569c41b12d9 0x1c2a571c4290bf2) (w 0x9a414e4ae580ae 0x223a0fdc1ff03f6 0x23343534ae794e2 0x2ad60e28ab48d4f)) (q (w 0x18b2574c3bd0ccd 0x18a2576c0930122 0x30c33d4aef8bd2 0x2bce0e289d295e3) (w 0x19f257ac0f305e5 0x8fc10f4af78186 0x13c429e4af9834a 0x15ee2bd866495f7))) (q (q (w 0x24c046845f0f5d 0x2bf620d8510811b 0x2bfe00a80170069 0xb5a580c4330fe5) (w 0x2c1605d8b038572 0x2c1e179827105e9 0x131c584c1711159 0x3ee0bd80fa9617)) (q (w 0x22ca586c323126d 0xbc42d180ef01e2 0x2482587c64b05e6 0x114c2d94b1184e2) (w 0x114e2cc85f70c52 0x1112589c8cd1615 0x1bec2d984c7080e 0x16642fb8aed0d0a))))) (q (q (q (q (w 0xc43338b1102e2 0x114e33284c708a6 0x16f2589c0311625 0x192a229c59908a6) (w 0x2b7258ac59f056e 0x6fc4614add86e2 0x2c5e24d842a9187 0x16d458cc64705a9)) (q (w 0x2c1c1d7869c9637 0x9f43484b1d85e6 0x87258fc34b069e 0x142a590c26d0352) (w 0x12dc0334b238192 0x2c9632c838b071a 0xe661cc839b00cd 0x2642593c0e305c9))) (q (q (w 0xdb432b4b29838e 0x13442a54b2b8c06 0x2cbe2b08654965b 0x2cc621484211189) (w 0x2cce2ce859f0ce9 0x2cd652c86c50391 0x264259bc1c50b69 0x6442cb4991838a)) (q (w 0x143259dc4e71673 0x141a59ec2d90b62 0xb6259fc64b0b56 0x16bc2854b418a0a) (w 0x2d1659f86509687 0x15844f5c9eb0e91 0x2d1e008800f001a 0x199a5a4c2310bbd)))) (q (q (q (w 0x2d364568b4b8782 0xd9c16a4b4f919a 0x17641a64b51838e 0x2d4e27285968bb3) (w 0xf7a5aac3610ca5 0x25425abc3e30286 0xefc4764b598632 0x2d761be834896b7)) (q (w 0xdd25afc1350a8d 0x24ba5b0c6830dca 0x102423e4b638ac2 0x1cfc45c873c96cb) (w 0x160451a473f8ea6 0x9d409d82370112 0xd2c1a4820902f6 0xbcc17a83a503ae))) (q (q (w 0x3c006802501da 0xacc02f805d0042 0x1cfc1c1873d0606 0x19b44a2405d864e) (w 0x8241e581ee80bf 0x3c01282ad00be 0x22639f83830042 0xe941a4827b03dd)) (q (w 0x9410481d705e2 0x1cfc1c1873d0042 0x3c0f74945801e 0x83c29785c696cf) (w 0x45c4a282a116ce 0x8c010802500ba 0x22439e83030566 0x1a0c3724021864e))))))))) (q (q (q (q (q (q (q (q (w 0x129c044c37700bb 0x1ccc4ad850b0296 0x285c13949458192 0x1a740d181a50782) (w 0x9ce399872f14b2 0x165c08284e50085 0x2d9c0c8837696cf 0x94413986870dc6)) (q (w 0x222139ca090496 0x251413985630abe 0x3244a882d90496 0x9ce18182b30e66) (w 0x14f41d2811d0695 0x27aa4a2c5730cd2 0x4419883d704e6 0x1972139c00d001e))) (q (q (w 0x1c7c139874d0cda 0x3439a83830042 0x1cfc3a98011001e 0x7a010c1f10e7a) (w 0x18045a74273925e 0x28ac504825106e2 0x1ccc39786550ca2 0x2d3e01087530e7a)) (q (w 0xbca5b3c52b0a25 0x2aba5b4c3c301e2 0x2ec0574aaf86e2 0x2c542ce867501de) (w 0x2be159872f0c96 0x860108b47169d 0x19d404f8b07145d 0x23742cf859d094e)))) (q (q (q (w 0x1ccc397864f166e 0xdcc16c8add07ae 0xc0c0e282b305aa 0x2cfe54c8b3e968f) (w 0x33c04f8b0715ad 0xb641eb872f167e 0x194430086930d52 0xacc16a83730e66)) (q (w 0x48a56bc30315ba 0x2d1c56b4b3f8142 0x129c3284ad7838a 0x2d3e30088dd168f) (w 0xbcc5b5c16f0cd1 0x285c14e4b6d8786 0x17dc205842b147e 0x2bc3228b370b6e))) (q (q (w 0x2b5c06480bb0246 0x1b6c35b86f116da 0x2d3c466895d0d26 0x2b7416c82d506e6) (w 0xacc19883d70e66 0x1d32057c1c50606 0x1b9c34b85f91302 0x1ccc2f3824f06ee)) (q (w 0x3c008873507ae 0x27aa399c147001a 0x167c2ce86750186 0xb6416a8733166e) (w 0x71418182b30e5e 0x1cbe006800f0022 0x1a1c02080c90855 0x15cc2b647338dde))))) (q (q (q (q (w 0x115c0cb85970b2a 0x2db43998a3f084e 0x7fc59b88dd0b3a 0xddc02a8247049e) (w 0xf5c16c82d5028e 0x1afc0e283030566 0xe0c39787130dc6 0x3c00680af0e6a)) (q (w 0x8438883310022 0x1d4c008800f001a 0xba2006c73f0e7a 0x94006873b06fa) (w 0x23ca006c73f0046 0x343a7400f8192 0x4633c8b0a801b 0xf4a010c3691519))) (q (q (w 0x131c2de4023850a 0x2be291846e804b 0x1d0439e89410ea5 0x15844a9400d801a) (w 0x1c4e29685168d7f 0x1cbe1b4819307c1 0xf940a48b530535 0x1cce028836905ae)) (q (w 0xf7a39dc1bf05a9 0xd9c16a873d848a 0x1d06272862c8e7f 0x1d3627885590a11) (w 0x141a3a7c5590ca9 0xe2417447538842 0x165c26084e691e7 0x27ae27a864a9303)))) (q (q (q (w 0x9a41ef4a3f857e 0x6ac0d182d4951b 0x2a361388a8c95af 0x19a25a7c2b90c95) (w 0x17725a9c16302ca 0x17725b7c54509ae 0x116a5b8c48f0c3e 0x2dce33a803f087e)) (q (w 0x7a5bac1390a8d 0x15f43344b7788a6 0x2dee2ae865496f3 0x71c16e4b7d86de) (w 0xdb43294b7f86ce 0xb625c1c6031703 0x23125c2c1bf056e 0x2e1e0e188c5837a))) (q (q (w 0x23325c4c1db0b7d 0x2a0c45681f90492 0x23bc3a588c49717 0x23145c48b8a918b) (w 0x230a462c599170e 0x199a461c4290842 0x3403f86910cee 0x6e4477871a8cef)) (q (w 0xfac4874691926e 0x74c17481510cba 0x1a461cd86910642 0x1a445c5c8b90e1d) (w 0x1d0a348c72d0e6e 0x1c0c45e86911282 0x3439685e70c1e 0x130458446918e6e)))))) (q (q (q (q (q (w 0x26fe18189be8e07 0x24aa584c57313a1 0x1a4433b492b8cda 0x19de39683930cc2) (w 0x2e2a348c2550469 0x19de39687370cee 0x2b6a5c6c1530271 0x12bc2494adb863a)) (q (w 0x2e3e29880e68927 0x146224ac4b10929 0x12dc21a4b91886a 0x15942b08a1a9727) (w 0x192c3288a2b0816 0x2afc34480429437 0x6545c28b7f020a 0x344694abf8192))) (q (q (w 0x22f600688bc91a7 0x237a033c00d00cd 0x3430948df801a 0x240600689008c27) (w 0x289a48bc00d122d 0x3401c4a27801a 0xde00680368073 0xd2040c00d0101)) (q (w 0x3403e4035801a 0x25a6006896880fb 0x234203fc00d00fd 0x344d648d1801a) (w 0x299e0068a66935b 0xf42536c00d14d9 0x344f843d1801a 0x2bfe0068afe93e3)))) (q (q (q (w 0x2c921ccc00d0731 0xd4c1f2400d801a 0xa544674b258cc2 0x64c2b1859096ff) (w 0xacc17e82f0972b 0x5c009871e972f 0x151a38fc799002a 0xaf433e4b2d965a)) (q (w 0x16241f04b99947e 0x19b415686429737 0x4c00b8736973b 0x262a5cfc7a5002a) (w 0xe6c32e498b8c02 0xe3448b4ba1917a 0x1ae25d1c65d0cb2 0x150429d81690282))) (q (q (w 0xa2627b82888a83 0x199a35cc5ad0c95 0xe1c0334ba584d6 0x2e9e1718387870a) (w 0x20f25d4c2330bc5 0xc525d5c81d14fa 0x17a42e843159156 0x2ebe1c48348975b)) (q (w 0x20725d8c3971179 0x25c30b4bb386b6 0x38c28a46178132 0x2ede1e0866a976b) (w 0x1e92575c2b715d5 0x4dc2a54bb98566 0x2ef61a982dc9777 0x139a5dfc5590ca1))))) (q (q (q (q (w 0x2b942734bc18e12 0xadc11081ae95cb 0x1a4c4ae867d0d5e 0x19f25e1c7570116) (w 0x1a4c3ab8bc303b2 0x18043284bc38116 0x2f1e35480cc978b 0xf7a5e4c137069d)) (q (w 0x62c2c84bcb8492 0x25440648930979b 0xe244be49318632 0x2f3e23c854492a3) (w 0x18a25e8c4910a89 0x3a41744bd38982 0x2f5e1ad865297ab 0x2dfa5ecc3b30ccd))) (q (q (w 0xc2417b4b7f851e 0x15a4211850685ef 0x194c12483e48847 0x15ac32a4bdb86da) (w 0x4e25efc36f17bb 0x26f416b4be18032 0xb5c07187a0937b 0x5141f047a18172)) (q (w 0x2f964a087a497c7 0x10da5f3c6070cb1 0x15cc49e4417882e 0x8440d881d4886f) (w 0x19c431f4be98426 0x2fb62fd895c97d7 0x16d41a981b905c5 0x17bc2cd897317df)))) (q (q (q (w 0x2fce1da866897e3 0x15dc5654bf58af2 0x2fde123829a9597 0x2fe625584a50b2d) (w 0x16ca511ca230a0d 0xc8c5934bfb8b32 0x2ffe1c9866097fb 0x185a600c9b30f75)) (q (w 0x1e741d287a90642 0x1eb460086671172 0xbca30bc7a517ca 0x46c07687a1138e) (w 0x26404b80950232 0xc9c3b7879c8f43 0x27143d282b30f42 0x2b643e28be50f5a))) (q (q (w 0x1ec03c80770c2e 0xfe44e681128edf 0x26fc16c83530172 0xacc04c8097012a) (w 0x1dbe296876e8f43 0x3b41fc8a130225 0x75c17882f5074a 0x6e40e2879d0412)) (q (w 0x26404b80950f42 0xc0c5f287ad1772 0x1e403b861715b2 0x22b23d0c7c500f6) (w 0x1ac40798b071236 0x30c54c864b0cf6 0xc9c3ce81c505b2 0x1e941818a090f42))))))) (q (q (q (q (q (q (w 0x3f43e287570116 0x2b643b78bb90f66 0x1ec03c80770c2e 0x2e423b7cbe50f5a) (w 0x2e43d985150a56 0x75416c89b5003a 0xbc40eb82090372 0x16402d83f9074a)) (q (w 0xacc04c8097012a 0x1dc56c83830f4a 0x197202cc07b00f2 0x16e5f287ad07d6) (w 0x281a04ac4dd0c51 0x28643ab808b142e 0x1f044be80950c56 0x16402d83ff0cda))) (q (q (w 0xe0c3d282b316d2 0x2f943d68099012e 0x1f143b787990632 0x1e403b861715b2) (w 0x2d3202cc1f100f6 0x1e9402dc2b316d2 0x22c3288565119a 0x25e51583190eae)) (q (w 0xc643ab808b00b5 0x266588866680b7 0x1804466805b0f49 0x2b74515808b012e) (w 0x1dbc3cc80590f92 0x1e403b861715b2 0x1ea448d87c500f6 0x1f2202cc7a51172)))) (q (q (q (w 0x2ec5e1897d0bde 0xb641a9824f018a 0xac324840b05aa 0x1e6418c85991712) (w 0x1f1447d84a90ede 0x1643ce89b9038a 0x1e403b861715b2 0x101c2de405b80f6)) (q (w 0x192c4ae82b90cea 0x22c5158add162a 0x23ec25485990eae 0x1643ce89b9038a) (w 0x1e403b861715b2 0x198202dc05b00f6 0x16c3e4808b8706 0x2f943d689b90bce))) (q (q (w 0x16401587a90f3a 0x1e403b861715b2 0x16d2015c7bb00f6 0x10e202cc59f0346) (w 0xac3e6405b803a 0x1b1437a84448057 0x9ac14d40778392 0x263a03cc3e107ca)) (q (w 0x64075407b874e 0x143405c82ea812f 0xa6e47884270372 0xde230bc91d08dd) (w 0xe24330405d80ba 0x1b160d981d286f3 0xb9a3abc52d01cd 0x2e4286476f864a))))) (q (q (q (q (w 0x1e7600a8a6c8f33 0x1d0a3d0c02b123d 0xac00a8013002e 0x4c00b871a8f4b) (w 0x3ea3d4c02b002a 0x6cc34840fb816a 0x105e26784168d23 0x2c5a0d6c2430359)) (q (w 0xc458542438812 0x1c0e0498702899f 0x2eb23d6c4d711b5 0x23c09047b38b36) (w 0x1eee0178a828243 0x2e623e0c1f10ecd 0x54403347c58c8e 0x17cc59447c98056))) (q (q (w 0x1de62e687788f9b 0x1e723e0c2c70f81 0x236e141879d8056 0x84a48fc0450421) (w 0x6e4488497d808a 0x11d42598438931f 0x4c39a49c588e6 0x271e0158015002e)) (q (w 0x26a4e6c3a10a89 0x1514503c4c9095a 0x13cc0df88c69427 0xac0098afe918f) (w 0x29b605a81389433 0x261a541c1c50fdd 0xaec402498785fa 0x11e44724aff900e)))) (q (q (q (w 0x2c4622988149617 0xbe61dd82bb05f1 0x2cfa58bc1d71241 0x5ae29f853b02d6) (w 0x257454681a908b9 0xcec25581410bd6 0x2f5c55b8a4f067a 0x5061ad82bb121a)) (q (w 0x11760ee81e10391 0x2012486c17d0a8d 0x171448f4b29861a 0x2cfe097834e923f) (w 0x2432483c3a5120d 0x5ec536490d830a 0x2d36094854694db 0x2e4600e848d046d))) (q (q (w 0x2e660158ba10cb1 0x5400980170e1d 0x9fc11a4ba18056 0x16da5d6c5e30bba) (w 0x6142924bb9838a 0xac00b8ad08a4b 0x19c242854495a3 0x22f42ef4bc38056)) (q (w 0xe9c0a04be58056 0x300619182e48283 0xac1c34c0381be 0xac00b8ace870f) (w 0x301612e81d4959f 0xb52603c6070bc1 0x30260e388ef049e 0x302e27984f51165)))))) (q (q (q (q (q (w 0x234a606c24f16c1 0xac45e48d38056 0x19e0158066917b 0x11a024c02b0091) (w 0xac46f40478056 0x184e015861291bf 0x245a480c02b1201 0xac4f649178056)) (q (w 0x289e0158a2693db 0x4a00bc02b002d 0xac00a40138056 0x25a60158968802b) (w 0x26b2468c02b11a1 0xac53349ad8056 0xf4601583d094cf 0xe624f8c02b13e1))) (q (q (w 0xac00643998056 0x2e8e0158ba2801b 0x2ec25d3c02b174d 0x1884009402b8056) (w 0x92c39e4bb18c3e 0x2f2e1278bca8e7b 0xca6171832905d1 0x303e1c6838b00cd)) (q (w 0xe061c0837f00cd 0xb8a117c22f0029 0xc3440f4c11839a 0xc243e94c13863a) (w 0x238a60acc130fae 0x12240334c178716 0x151c2a2812f1833 0x30762788a789837)))) (q (q (q (w 0x307e1c8838f00cd 0x308631d863504c5 0x245a29fc5590a7d 0xe241bc82e501be) (w 0x309606f82e49847 0xbaa12cc2590691 0x30a606f8c2783a6 0x2eb2615c44b0a51)) (q (w 0x1b243494c2d8922 0x232e1b288ca985f 0x1cb20c7c18f1589 0x822562c013002e) (w 0x22dc03c4c318542 0x1e2619c19506d6 0x4d43d44c358dbe 0x1c4e0718712986f))) (q (q (w 0xfa1e4c6eb0791 0x7441754c398d12 0x30f62968bb49877 0x30960338c1f1849) (w 0x11c461fc4ad0831 0x27bc2a54c41885a 0x231c2834c43965a 0x231e4788aad0a1a)) (q (w 0x16d2622c42712ea 0x545624c478bee 0x16440b78102958b 0xc841754c498316) (w 0xedc1dc88ac9897 0x3136490888a876f 0x289c59fc387167d 0x233a627c5df0c12))))) (q (q (q (q (w 0x22c2628c601049e 0x22c6587864b0782 0x204a587c38d00cd 0x2242629c81512da) (w 0x6da62ac89712da 0x315e0e582630406 0x141a62ccc0f0cc1 0x2bcc3fa4c5b8ac2)) (q (w 0x317e334877c98bb 0x3186436896d10dd 0x3a2631c59b0b6d 0x319617182e9064a) (w 0x6e4633c9f50b6d 0x19641c1867298d3 0xe9462f4c6b8cc2 0x2ea42a28c550ade))) (q (q (w 0x2cb41a186610836 0x1ff44c8881498bf 0x315c2e44991911a 0x317c240812f00ce) (w 0x315e59683470686 0x25ae44b896b1121 0x200a157c2af17d5 0x21d25dcc81b1772)) (q (w 0x6da5f5c89f18b6 0x27d404381ed139e 0x273e3be889e83db 0x10d42e2841b03d9) (w 0x742a28481091e 0x7b662b8b2d068e 0xfa61f583e90c7d 0x315e20d8907139d)))) (q (q (q (w 0x19840f684d11752 0x1fea0f6cb2d0686 0x16dc3bc8813038a 0x31b633489ce98bf) (w 0x18c637c1390a95 0xe8400c801d0872 0x1982638c1ed010a 0xad449a4c739202)) (q (w 0x31543b685b2926b 0x31de233851498eb 0x2cb263cc1cd036d 0x6421a80630272) (w 0x31ee04281ed003a 0x4e263ec7671085 0x114c41f4c7f82a2 0x2cb463f85149903))) (q (q (w 0x31ec23380850032 0x31ba0f6c1ed18e2 0x5f42a44c6f8032 0x31be6378549830a) (w 0x227c43a89831125 0xe840318c6e98e3 0x177a637c01d0872 0x224a63dc28504fa)) (q (w 0x6e4641c66918c6 0x3216116856f036e 0x321e449896d1131 0x1db444885e9112d) (w 0x322e2b78c6c9913 0x61400a87a11909 0x106c1d08ba90a8a 0x31be63781ed074a)))))))) (q (q (q (q (q (q (q (w 0xa04642c22d036d 0x6e41d28c82991b 0x18c09c8c429907 0x20c00e8019086a) (w 0x145463f8c42991f 0x31bc00c8c8f08ce 0x18aa637cc7b0106 0x31bc00a4c8f8bd6)) (q (w 0x320a637c1ed121a 0x27bc2a2856f0836 0x7b44868015191a 0x73c1314c6f98de) (w 0x5463d8c6e9907 0xe8a0f6c1ed121a 0x10ea1d1c06300ca 0x225221dc4650966))) (q (q (w 0x1db4329446588a6 0x3ec63f811a98df 0x2cc63f4c8d816a 0xe8462b85449923) (w 0x32560a98a6c9927 0xf3c32c83e70cc1 0x10e21f3cc93079f 0x152c00b80130eba)) (q (w 0x324e20d8c8a8ebb 0x214a450c8a11149 0xbf6450882d05fa 0x15141a186611925) (w 0xf9c1d083a50a96 0x224c2cd8bb887cf 0x105463b84349143 0x5f46488545095e)))) (q (q (q (w 0xe9420d8c8b1886 0xc0c40d43e787ce 0x2a0c40348a59062 0xf3e1e783e69917) (w 0xf9e4f784150101 0x15141a1866118ad 0x7b4621813707ce 0xad44d443cf879e)) (q (w 0x205c15a833c9353 0x307c1744c579082 0x20ec5d587ee9927 0x4c2688bba9757) (w 0x235c1f38544992f 0x3266334872c87cf 0x1d7264dc2850bb9 0x1eb42a2475d8742))) (q (q (w 0xe842a48c9b0eba 0x226c23288868f5b 0xad416b4465913a 0xf3a64ec8451036) (w 0x324463b4c9f98f6 0x32862a28547150a 0x2eb218ac3150bb9 0x2a142a5813900c2)) (q (w 0x328c2178c989947 0xf3c3d6890d074a 0xc52651c56f03da 0x2cb426b8c9118ee) (w 0x24346508ca30026 0x327c0f683cf0f5a 0x1eb651a8012862b 0x28d614288ab00fd))))) (q (q (q (q (w 0x5c63bc56f1931 0x151451a85dd09ae 0xe941d085491776 0x152618a83cf03da) (w 0x2f4446b8a370e59 0x28d618a83cf03da 0x2a142a583470bc5 0xd1c2178c76868f)) (q (w 0x325c1e781ed074a 0x243418a8a35193e 0x19444b541ed8a92 0x32244fa85b2862b) (w 0xc566448314868f 0xb921e7c08707a9 0x194462a4549983e 0x31ec1ea490d9912))) (q (q (w 0x1ea44f2801e946b 0x202200fc9c70026 0x7a4f2c36106b6 0x6dc03f401f802a) (w 0xf3e04283ce98ef 0x2352644c7671089 0x3ec2944c998616 0x327e2e2843481f7)) (q (w 0x272e44c89cb113d 0x328e13e827904c5 0x27ba652c63b050d 0x329e2a28ca1010a) (w 0x4c09c4ca9939a 0x32b60e288189957 0x32be42183ab10a9 0x1dc2658ca850a89)))) (q (q (q (w 0x20f2659c8291482 0x32ce65983bb0ef2 0x32cc530ca611085 0x15bc20d89cf18da) (w 0x27444164c6d9952 0x215c15d8a469967 0xd4c3ba88451062 0x152c3308613023a)) (q (w 0x31b4654856f150a 0x32d60bf8c90948f 0x329265bcc430a2a 0x160465586590c62) (w 0x17140f681eb02fe 0x18c3c080190472 0x10e403283a10a96 0x32a45238467196e))) (q (q (w 0x27dc57f417f98da 0x27de551807c8473 0x151c65087c90166 0x322c47d883a948f) (w 0x2b644f2858c95ff 0x4c5688ba1159e 0x1e0400c8bac93cb 0x1942a287818a96)) (q (w 0x2eb621c83a100c6 0x31b62a28cb50a95 0x1cb43a18a910e1d 0x39406e80671546) (w 0x8d406d807e8e87 0x27944e340db80ce 0x1d0c11780db044a 0x2a443d242358bbe)))))) (q (q (q (q (q (w 0x8d43108ac51742 0x123c2198ca10ade 0x119c5d6851518da 0x2bfa11ac17f0b96) (w 0xe842ee47438ece 0x544536852893cb 0xe8428a85830a8e 0x11842338235051a)) (q (w 0x27dc03342358b96 0x27de094813308c3 0x19425787811961 0x1e0664f85c500c6) (w 0x2da11ac17f046a 0x8bc2ef40b78306 0x1cdc52187968307 0x1c443988767176a))) (q (q (w 0x4c56287a91742 0x123c0c180db044a 0x10cc2ef851518da 0x5fc2e5846713ca) (w 0x1d7448c8ca081b7 0x36c310861f158a 0xd8419f40db82fe 0x5fc3c080da845f)) (q (w 0x39406e846081b7 0xe8420d85150e86 0x2a142338489193e 0x11860bf80db051a) (w 0x307c0338c8300f9 0x1454398c0e501ba 0x118431985db0e86 0xe845428c9f08ce)))) (q (q (q (w 0x106c06d828d0912 0x207206dc23502fe 0x2f9211ac8330762 0xe640ac839d04ae) (w 0x18c44f284330a2a 0x36c5f386130cc2 0x1e040bf85cb08ce 0x32dc65340db82fe)) (q (w 0x95e06d85c882ff 0xc52230c665190d 0x318462a89f50ac2 0x114c42843158836) (w 0x1d7642688550e87 0xb8a3c0c4531055 0x119c2e3479783a2 0x5fe06d831502fe))) (q (q (w 0x194c49085f71109 0xc544908888862b 0x75c101826306a6 0x176c03e81cb036e) (w 0x328452387c90166 0x119c4e684330a2a 0x151412b80db0b8e 0x177a0bfc17f0a8e)) (q (w 0x20c3114203844a 0x95e18182d6844b 0x1ea400a8b771589 0x1ce44e54315938e) (w 0x27962b786651397 0x279218ac0130629 0x274441349e58836 0x27940bf4a479076))))) (q (q (q (q (w 0xc643e9417f81b6 0x9fc2f149e58606 0x106c230427f8bba 0x1186654856f01b6) (w 0x19ca058c0b10069 0x2eb4219865918e6 0x11840bf80db0b8e 0x142c0a4850681b7)) (q (w 0x118661781c882ff 0x2a462db85b30bf6 0x544e38c5b0e91 0xcf4137821e9547) (w 0x924314421f867e 0x5a40924aff8c5a 0x236c63b862296ef 0x325429448db8bbe))) (q (q (w 0xc4c42b4ba18a8e 0x123c5b74bad9036 0x2f96070851496df 0x30be41d83ab1099) (w 0x316e4218561106d 0xd255ccab91089 0x29b42a340b5816a 0x31de19082e298c3)) (q (w 0x15844444c8b983e 0x32862b08896992b 0x2722652c3051061 0x32424e4c27f16de) (w 0x178c6334ca7810a 0x20403e83149953 0x31b428a4cb780fe 0x177413f86229973)))) (q (q (q (w 0xdf45868bd48c47 0x3216642801497ab 0x1cd265dc099119d 0x7a65ec72b0ef2) (w 0x7e03f808100fa 0x106c00f8ba9068d 0x36c1bc83a11776 0x14340a38654803f)) (q (w 0x16dc27984f5170e 0x1f42cc85611546 0xa437687350102 0x1d24388871b00fe) (w 0x20c31282ae868f 0x9dc31f4625810a 0x2a8e00a8c85147a 0x21c15784d71399))) (q (q (w 0x2ea431286711546 0x18c6348bd506f2 0x12641a38ba900ca 0xde420d8bbb0872) (w 0x9c1d0801f0b8a 0x21b200fc0db0876 0x89c65b40278ac2 0x10cc1c380670692)) (q (w 0xb7c10442af8b8e 0x8b40f482a30692 0x32f21a3c1cd002a 0x19c1a482270456) (w 0x16041a34625870e 0x1242e5828d055e 0x189425785450866 0x2ed428a80e501ba))))))) (q (q (q (q (q (q (w 0x7c20d81ed06f2 0x199456242af81b6 0x15bc157807f0102 0x1894257828d0a8a) (w 0x36c1bc81ed0836 0x7c28a80dd01ca 0xabe2f7884e803f 0x2ea41a3c6650e59)) (q (w 0x19c633289ce8c4b 0x18962b786250ade 0x18924e6c37d17f9 0x119c5428cb11776) (w 0x36c1bc841b003e 0x18961198350803f 0x209a551cca110dd 0x20025eac84d0762))) (q (q (w 0x2bcc3f64c69995a 0x32865dd8346990b 0x213a656c38b0cc1 0x19a65bc8290762) (w 0x15142a384af025e 0x15bc19b8ca0997b 0x31d21f3c0db07ce 0x32f411383490716)) (q (w 0x5263ac9f50836 0xd241168cbf8b02 0x106c62a8c6f06a6 0x31d419b828d18d6) (w 0x31d60f680db07ce 0x27d462f8c690b6d 0x171411383490716 0x7b420d8cb1197a)))) (q (q (q (w 0x31d406d83e7003e 0x15bc20d86709963 0x2282660ccb10ce3 0x7c2b7841b0cca) (w 0x7a41434cc39962 0x18c431d8cbf198b 0x330c330800d068a 0xcdc2a5828d1982)) (q (w 0xf9c06d81ed1962 0x2694388400d98ea 0x521f3c7270e36 0x9741f388d1147a) (w 0x7b420d834911ae 0x151c09a8545091e 0x3406d8c1b0456 0x97446d401f803e))) (q (q (w 0xd24115813511ae 0x123c115801f193e 0x15142a38c1b095e 0x7e00680db03da) (w 0xf9e2a583450bc5 0x5641a380b7192d 0xd44115823100ce 0xf9c2a186250ade)) (q (w 0x32842a1834a816f 0x7c06d81ed0ade 0x3406d81ed127e 0xf9c25780b6868f) (w 0x36c0f6801f068e 0x238c60d400d801a 0x2dbc13f8016803f 0x135c31f40b7851a))))) (q (q (q (q (w 0x2dc33840db8996 0x16da0f6c00d082a 0x193c2864347837e 0x20b41d8885287cf) (w 0x7b4656806689af 0x3420a854b025e 0x193e33081ec8c7f 0xacc3498af705ad)) (q (w 0x20c45ca87cd037e 0x21d440d88570b6e 0x19943e587931126 0x19c64fa856f1146) (w 0xe0c33886651139 0x1264218864f06a6 0x15bc202841b0c7e 0x10540f68379016e))) (q (q (w 0x7143fa463f801a 0x2e34330464f901a 0x18fc0f6854b051a 0x7b600684150036) (w 0x1512146c59b1121 0x36006841503da 0x7b61a4827507f5 0x14a231fc5611045)) (q (w 0x1702338c039006a 0x254c42747118b42 0x250440e48db9026 0x2ae2471c8451066) (w 0x238c19e87918f22 0x5c09a854c934b 0xd3c13e8236947b 0x122c00b4af78696)))) (q (q (q (w 0xadc0ec81ae8917 0x285663d8a1496df 0x2b3a5a4c6211691 0xc8c6124acf8026) (w 0x14645c78510971b 0x4bc2428066971f 0x1062612c5470a8a 0x158442c4c758892)) (q (w 0x135e26b889c98f7 0x144212cc37f04b1 0xc2c40e437f8a36 0xad419d4c978fde) (w 0xc0c4114c9f86c2 0xc0c4104ca1901a 0x14c44534cad9016 0x238e50088e2914f))) (q (q (w 0x32c641f88b91055 0x32fe41b89d51091 0x1f3a660c0dd0a31 0xe23e7c31b063a) (w 0x2c2c2a240398892 0x1994661c56f1617 0x71428282dc998f 0x21b446d8c5f06d6)) (q (w 0x27d442788130ff6 0x2d9a46dca55198e 0x71420d82dd0172 0x204c3fd8c5f06d6) (w 0x172c46d8cc7109e 0x238246dca5513ea 0x1b442038b2108fa 0x133c2db85f10d9e)))))) (q (q (q (q (q (w 0x1f3459b84c71993 0x270463483310766 0x200433288190f1a 0x22244488caf10aa) (w 0x14d433388db0f8e 0x26c441448db93ea 0x31a63fd89f51106 0x1b5c33e822116dd)) (q (w 0x28ac55686970d26 0x8865c484210ac2 0x180c3008c5f0eb6 0x21b418b8b37038a) (w 0x1e0c44188130ff6 0x1d6e4fa8cc70f7a 0x131c0b887c10dd1 0x1b45b24b6f8cce))) (q (q (w 0x1bbc37986fd00ae 0x129c125814b0486 0x26544aa897311ca 0x27d4228853518be) (w 0x172c3ad8c6909fa 0x7745b789c08dfb 0x2064332892103b6 0x1f1c44488911002)) (q (w 0x236c1eb86fd0f1e 0x2cdc0e28cc88dfb 0x9c42638ab50f82 0x2e140f2475b8f9a) (w 0x25d44ae86cd0196 0x1fd434e80750762 0x1f343ad879b0fe2 0x9c40b884c7005e)))) (q (q (q (w 0x175c2f98b208eb7 0xb14003847d0ba2 0x1b4455e864b058b 0x2aa41d589750d9e) (w 0x202440684cf14fa 0x14d43ad879f0fd6 0x131c0178a5513ea 0x199c13886651382)) (q (w 0x14c4016475b8f1a 0x18d400685110a32 0x15bc3ad83d10a8e 0x1d6e37e85cb0cca) (w 0x2e141e28abd134d 0x22b455080cb0dd6 0x5c41388b1300ea 0x1e343e689750cce))) (q (q (w 0x1d6a46dc9c1098e 0x823adc6fd0c26 0x1ee454580c1056e 0x5c41d985770efe) (w 0x295642686650cce 0x2ad6065836905b9 0x146433080b91779 0x1fe418b8a5496df)) (q (w 0x2dbc43586131022 0x179c2f985f1001a 0x204459b81c5062e 0x1bf44fa875b0ff2) (w 0x1eec55e8b4e8eb7 0x199c2638171099e 0x2aa42de85bf0cca 0x7142db84211712))))) (q (q (q (q (w 0x2bac4ab82d894ab 0x1c7439186970196 0x21b2391c3170c0a 0x179c0068b6f14aa) (w 0x1fec59b81c5062e 0x1ef43c188831026 0x1bf64fa86fd0eb6 0xb1636886cf0589)) (q (w 0xcd43dd840f11c1 0x1044222475b8586 0x8743a247bb898e 0x192a162c2c500aa) (w 0x1be41e287bb0eb6 0xbc03a869f0dd6 0x5c426381dd03b6 0x1eec162864a878b))) (q (q (w 0xf1436786f913aa 0x76c01784cf0d3e 0x5c426381d903ba 0x7744e087a30cce) (w 0xb1c29a89210cca 0x2c4a162c9f508a2 0x199c12584a70296 0x25544b989c10132)) (q (w 0x20041e2c9950ef2 0x6ac32547458f36 0x1b3437c81e50f76 0xecc0b880750d3e) (w 0x27043338941098e 0x184c3f8875b9242 0x19943cd875f0e8a 0x27d42e58451058a)))) (q (q (q (w 0x13145b242c58dfa 0x15c38288e50e8b 0x25cc12584a70296 0x1ee44ca877912aa) (w 0x4bc48b83788ef3 0x184c1d28c2f121e 0x3062bc80c092af 0x1de444489570ccd)) (q (w 0x1bf416286650a6a 0x10a430085b2858b 0x76422285c08dfb 0x2f2c3a541d98012) (w 0xb161628c688ef3 0x32362c2550d89 0x2f124dbc41b136e 0x1be40ec4a558aca))) (q (q (w 0x2ef61b98bdc96df 0x17025e2c4890971 0x2fea5eec031005e 0x19525a3c601168e) (w 0x19a5f1c36f17c6 0x12ac2d94c5f8456 0x76e0ed8920995f 0x331e2b3836f0ca9)) (q (w 0x15dc2bc88ad119a 0x332e2b085969993 0x3336049808f0f62 0x15e40608b6f0d3d) (w 0x76c2cc8bdd0aee 0x165a5b7c4510183 0x159c27386550286 0x22b434e88cd0e0e)))))))))) (q (q (q (w 0x2f7422885770af2 0x2aec5a381db0b32 0x7744174ccd999a 0x1d2c0e1824903f2) (w 0x33343e388730182 0x165a060c4510c4e 0x1c1c0a18ccd89ce 0x1a745178655199f)) (q (w 0x33462bb85790ac2 0x2d1c2cc8bdd08a2 0x24c0478cca99a7 0x20bc0ed8abb19a6) (w 0xc6c185831f1046 0x3062e586270182 0x334446687071675 0x180c456869d1992))) (q (q (w 0x15845a389590132 0x1fd440085770af2 0x189c060875f0f36 0x2a2a060c5cb08a2) (w 0x1dfc3dc869d199e 0x141c0a389768ebf 0x1e6e0de85b10a1a 0x199c135827103f1)) (q (w 0x2cec18588269677 0x1804301875f0f36 0x25642bb85790caa 0x1fe44358889192a) (w 0x189c06087b90efe 0x60c5cb08a2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,1842008533760098310),(6,129758010237125),(7,382836208453361689),(8,1927004719782087734852969098772486),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,8670969634170040975547),(16,3136239257296285614109),(17,131404525985950),(18,56631426277455),(19,1053958869426716765),(20,106663500726279),(21,1139541013624791229),(22,98966449619093),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,110514274582674),(31,145138219417609),(32,145140366901257),(33,145140367032329),(35,11275534473),(36,13423018121),(43,1842014031989407760),(44,7248076835),(45,116561924366499),(46,307032101584111000490510352400),(47,76473450290568017609162921),(51,13691617436),(58,14942214005766452543494),(59,1582206233911355890416241149780002),(60,752701396206807393104721936416),(61,292766415130648598),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,307032101694804979030184656912),(69,139104060186811),(70,13422329873),(74,7584186447),(75,954862087989067925),(76,8523669551),(77,131955422773452),(87,67405584373814655582396552),(88,106663500767381),(90,106663500800151),(91,1062978719374196931),(95,6308864032),(96,623994626177601033794088804447),(109,9445818463006825767088),(115,810733705035423890),(116,954848893111279762),(117,954862087519248530),(121,1252017190694215698),(122,11216129343709770006568),(125,999917877820874904),(143,423388398255300637),(144,193137990638882247014594314246),(159,119855290990651),(160,37783101119884235198881808),(167,10805797016),(181,698225990808482368784529850389),(186,954869236425367636),(188,122606352302232),(191,46734747664413),(193,8781713157804248031390),(199,3136239257294674796552),(203,10625612834976808796184),(206,88521290514584),(207,105563922088088),(214,1342132618984276011),(221,418867204697006109),(233,94569275629730),(234,98967590576290),(236,98531254769267111174152227),(237,6912598057),(242,10846928735012546469922),(243,10847144912193109418018),(245,11275657378),(246,77378373754336014912389295),(247,11678310562),(253,752701396169895883961522225160),(254,752701396169895885061033869320),(257,1071986469458272429),(267,481920898216337449),(271,737844302162181460226912567322),(272,93545788386146886533618117570491470395601578910416902),(274,131957436039327),(279,4611951759945816686618),(282,864793391559860282),(284,12483723315),(289,1459212463790161989),(296,8523579471),(299,4464382312055480664084),(300,1067459227311104173),(313,8855310942778535419996),(319,129758144315567),(324,1787979085415464966),(325,14499523693537323687942),(326,138554169589859),(328,2576059161281805791331996049473542),(332,11215908654132681343016),(333,56826302738912111124717641),(334,11216124835161333678124),(343,1053947874310463552),(344,1080961229026328744),(354,72846414757467024822100089),(379,4464404833902042333206),(380,571989591960371222),(382,105565196329013),(386,463906499706937385),(391,35738087759913),(394,9298239990322901139614),(404,7859177769894965215396),(411,128657827389637),(419,53880633597987),(444,139104060137653),(447,14967021764),(448,112163139592379),(451,112162871140533),(460,139101912670389),(463,1135012671898730676),(464,14228742341),(465,1135019818925662394),(475,118477608298068373619736582),(482,4686036003506432499728),(484,122106156644342787438133278),(487,13893099706),(488,140754468716763),(499,4612176957520579371028),(500,72846562344924367744917689),(507,8389492827),(518,45084607799346),(523,13624737991),(527,1724197948860790897544004255219718),(529,562996688169050185),(538,112163609419970),(539,69825095802935),(540,116561924366530),(541,128107333427397),(546,1468216364308684866),(547,1468229558850871362),(551,12080996517),(553,69827377897575),(556,46734613487686),(558,88255385108873683681992741),(560,188182603630526434778720469008),(562,16913399928),(565,60755311598650549368701076),(581,986399931912011934),(585,981897982089142466),(586,1067481768373346498),(591,99740328162840927497895978),(606,14647093112288856678418),(615,14462675234789779685392),(619,12885884991),(627,12396716465226540220488),(631,292763114783580182),(637,14757800629119163580434),(658,122608164495519),(671,4612095892728226332698),(672,127961291594075644193300841144209903845382),(676,918840439205175444),(683,50033483989069),(701,8523571279),(710,544968544220520489),(723,92367097372725),(724,58829375422499),(743,14295441556),(748,71637525696216612669448346),(766,1747465382480273424),(777,16980517057),(778,138554573168874),(779,65289669010055924976246882),(782,9298240007917838893258),(785,1080993668713267402),(786,1058450378587398298),(798,9445818464106941358256),(799,116556621914166),(800,119860995530845),(807,954862088324022309),(817,119858848063540),(824,999917877552496786),(826,1751936541212688390),(827,9334926305739763105938),(828,1769950939722170374),(829,216060678782982),(830,1787965338231652358),(831,1805979736741134342),(832,1823994135250616326),(833,1805985234970443792),(834,15089787958356128956422),(837,3252489),(838,3350793),(839,1067482319001313434),(840,102266259726501),(841,1783467236833591312),(842,14794640053176776130566),(843,1823999633479925776),(844,14647120164676906270738),(845,11879194704),(846,14351918195407746891782),(847,14610172612439680614406),(848,15052948534298516406290),(849,1053947873505157184),(850,72844901930781155104465056),(851,314460346836157933512206549008),(852,3252501),(854,3350805),(855,3186987),(857,3252503),(858,1765453939715137602),(859,3186971),(860,59928887050277),(863,68725181521973),(865,34155142983842989261160454),(866,11476992165),(867,3219749),(868,3252517),(869,3252519),(871,3219755),(872,3219787),(874,17614096474918247351157474233877225490),(880,3219821),(884,1582186424452580546205703156662278),(886,106663500726289),(888,3252549),(890,3187015),(892,3252551),(894,68726054101069),(895,3318091),(897,14462675240287337824262),(902,981891382267494490),(903,873800593164091450),(904,58830784872486),(905,117111143178393),(907,3187039),(909,106663500726374),(911,927837191354384408),(913,92798869805986791267922020275389958755375458898018310),(915,873797294629208116),(916,900826588974825544),(917,1053948976305422442),(918,106663500726398),(919,292768064398073885),(920,39216546534038772108407531469484056725),(921,50512144616677001766439734071362060317),(922,1135013769598091388),(923,106663500726326),(924,1032291),(925,270246767524986915),(926,292768064398008357),(927,2398355983549021437997),(928,7583899696),(929,8855301916336417726528),(930,12175278980096028401733),(931,6107603017),(932,954869784503271508),(933,59380540481577),(934,68725584338964),(935,68725584339004),(936,130857655943341),(937,50583239802947),(939,8006846293677092020370),(940,828761848514101396),(941,21103664905958400491657863396635836422),(942,1135039060378640448),(944,65289853509026811628535944),(946,1157557611157856458),(947,12080971835),(948,11275321414),(950,131957099831405),(951,815244452293714068),(952,7248633924),(954,105565599555678),(956,3800322047248565641257),(958,128651317190724),(960,1080933737946734646),(962,1053911589285806154),(964,128651317190765),(966,7181492262),(968,105565599031355),(970,122609439637699),(971,846777897163530409),(972,81919790981188),(973,18112597634725793241781656949249671174),(974,113261375971486),(976,113262516822174),(978,927847088032825408),(980,113261375897702),(982,8670969634168966987923),(985,7584178250),(987,51682751389769),(989,1468225710895726663),(992,3959857193),(994,14647097636781285597190),(996,112161730027669),(998,7181082669),(999,756688308402659385),(1017,14295834820),(1059,9482765974551113826368),(1104,1053941280126517316),(1105,105565196853305),(1106,98964503207993),(1107,959377234703327385),(1108,828761848581218452),(1109,1071986469458452675),(1110,14462598659850004201478),(1111,314459741598399290764905545734),(1112,1416237530068035119544846523000344142340554758),(1113,255039224581488759049782706192),(1114,68726725025845),(1115,68727060570165),(1116,8523309111),(1117,869299194237984922),(1118,139104127639708),(1119,2271830445472209030955562512285702),(1120,11073847394),(1121,210470662604424519479910858758),(1122,140209296686012104765858015539239839727622),(1123,16284909140521534359368872998989856774),(1124,1062978719374139562),(1125,20770729055743951365288505961169092624),(1126,1769956437951479824),(1127,193141617416390630498019442694),(1128,1071985916682657955),(1129,1139541013624758459),(1130,3800308533151081578537),(1131,122060489056403),(1132,986391685037809818),(1133,172881222909611216828140827796356169072646),(1134,59378191736873),(1135,130305752391836),(1136,7181254698),(1137,12886425727),(1138,8389484618),(1139,7584178218),(1140,2711877),(1141,1342104578082299938),(1142,8523333663),(1143,7248601124),(1144,53881774612516),(1145,1139513522209980564),(1146,562982392772861988),(1147,1153060608667033781),(1148,56631426179139),(1149,6912770084),(1150,56631426146377),(1151,8389353532),(1152,139101912703165),(1153,72846340790327503503016072),(1154,8523571262),(1155,14966841471),(1156,118761551667395),(1157,129207314800794),(1158,1135039063196926020),(1159,1139515171880214682),(1160,68727060881444),(1161,122608432963758),(1162,118761551667401),(1163,139104396091548),(1164,1826943),(1165,1040463),(1166,13355507810),(1167,72845197051658138817970329),(1168,843814),(1169,6912786470),(1170,843846),(1171,1139516820946329764),(1172,8523472958),(1173,139104395731125),(1174,252231819259576340),(1175,8389533788),(1176,4464494909193460293657),(1177,62128715800608),(1178,562984042241630234),(1179,869297544769216676),(1180,8523489359),(1181,8389533756),(1182,69825297129527),(1183,1058450378654703779),(1184,8523358263),(1185,70124486727690471777525896),(1186,6936818014670272815186),(1187,50583239729188),(1188,1139516820946329748),(1189,2693476858882863341588),(1190,59380205264969),(1191,68727060914268),(1192,139100771754093),(1193,68725651284021),(1194,8389484636),(1195,76473450407656656024158271),(1196,8389492821),(1197,414377900465627161),(1198,1747438439814627344),(1199,62129588314185),(1200,544971292999589924),(1201,265743167897444377),(1202,7584186441),(1203,292764765124861984),(1204,1085498367852232860),(1205,9298240005711365685316),(1206,7584178244),(1207,4685765759488022167590),(1208,828761848245362796),(1209,8389484604),(1210,7181344845),(1211,210474894693374926569259270150),(1212,230282540043249356000202981382),(1213,56629546901545),(1214,70125113957525223174865049),(1215,14295400517),(1216,101553901346193908850819104),(1217,8389484629),(1218,53881573171219),(1219,2398342472200383512598),(1220,14698496095),(1221,68726054035529),(1222,62129655324720),(1223,90718098825319),(1224,8855491096660711178348),(1225,51682415468569),(1226,8389484580),(1227,16980475965),(1228,12818833502),(1229,50583239802953),(1230,15905603620),(1231,51683221053465),(1232,252230719546662932),(1233,7969930299079092404295),(1234,864793387063459866),(1235,53881573138485),(1236,292768064599400474),(1237,6912663587),(1238,8892402629444485013660),(1239,62128715956297),(1240,56631425949737),(1241,6912663593),(1242,3136198723250170396697),(1243,128107803091042),(1244,59380540547113),(1245,65289853013548929068187684),(1246,7859195713916340969522),(1247,544968543952085028),(1248,7181492294),(1249,68725651234869),(1250,70125667485961969869537416),(1251,1135020367473262716),(1252,1080993668713373898),(1253,138554572259396),(1254,959372836052836505),(1255,138554169606212),(1256,69825297080375),(1257,7584178212),(1258,8523358267),(1259,50583642480713),(1260,6912884786),(1261,50582904119321),(1262,1040475),(1263,116560313409685),(1264,544969643463712790),(1265,8389378077),(1266,83571004350517),(1267,62128984006692),(1268,270248416993779748),(1269,53881774424083),(1270,1139543212782231701),(1271,128656686538949),(1272,1153060608599883932),(1273,53881573171253),(1274,1917027),(1275,589330793994154389098380648603),(1276,292766415130648614),(1277,59380540809289),(1278,131957302050973),(1279,12483231838),(1280,12885942331),(1281,51681408819221),(1282,11953976594708134690852),(1283,16107839691),(1284,8523276319),(1285,1058459725174702275),(1286,11476541547),(1287,6789163002236515483751),(1288,1153060608667033787),(1289,131956295295185),(1290,1062978717293699247),(1291,252231819058356271),(1292,113261375897751),(1293,2535568625126283667615328279822352),(1294,138546988941371),(1295,8389492813),(1296,68727060914236),(1297,59379802611780),(1298,50583642480708),(1299,132507057873052),(1300,139104395731131),(1301,8389042205),(1302,65289410679062857581273236),(1303,172884213124892478856734277625938861752326),(1304,77378373745326615895974041),(1305,65289632134584929007206536),(1306,1062978717495017630),(1307,1564799),(1308,65289410679062857581273238),(1309,292768064666509337),(1310,67103463590368790980288686),(1311,53881774465043),(1312,128651249950774),(1313,92369178271801),(1314,959372835851509917),(1315,102263105044574),(1316,7583932485),(1317,8523808827),(1318,8560293671679284551816),(1319,279255616248537126),(1320,1193495685648056336),(1321,98967321780281),(1322,1024077),(1323,116556756058171),(1324,1751946989861617670),(1325,14227890260),(1326,50583239802957),(1327,5704925261),(1328,1135009369202589759),(1329,188186230407953749620159610896),(1330,17181941869),(1331,140754468823233),(1332,58830784667689),(1333,925773),(1334,102265051635863),(1335,981897980142665818),(1336,7181320242),(1337,770065),(1338,8053833787),(1339,14315236402833979179024),(1340,50033483989012),(1341,1080992566852010065),(1342,58830784749609),(1343,51683154042953),(1344,14295793817),(1345,837761893560393765),(1346,13624737989),(1347,53882177216562),(1348,58829979541554),(1349,30830486434547406045691932),(1350,292766964886396967),(1351,14630772856),(1352,2292154944432438256521071579856912),(1353,307042983687591149205452980240),(1354,17181941821),(1355,1630311),(1356,46734814511125),(1357,3136320322089578283044),(1358,118761551651016),(1359,1769965786551910416),(1360,382838407678042141),(1361,1135039061720694877),(1362,633901773380068448352520855602),(1363,864783495955177512),(1364,6912548899),(1365,46734747705364),(1366,50583239565331),(1367,68727060471853),(1368,14124629614399364414538512644219994118),(1369,15704457315),(1370,3136239257296285499421),(1371,68727060521005),(1372,105565599547455),(1373,68726389317673),(1374,1769961388371099654),(1375,1724183099323159923581853553000454),(1376,1801489334609272867),(1377,14499555219835233517574),(1378,113261375897726),(1379,128654940856372),(1380,8389091357),(1381,69824290562080),(1382,10182981050299704344597),(1383,113261375897720),(1384,7600842277073078861864),(1385,13221372011),(1386,118479416146543790858043398),(1387,270246767524896803),(1388,927840490963058740),(1389,544971293200973849),(1390,8389042221),(1391,8389091373),(1392,314474552378751796446673108998),(1393,508953492304863273),(1394,277323052425806766473933455376),(1395,128650914185266),(1396,8523309103),(1397,252230718942634004),(1398,925713),(1399,7584178256),(1400,14499586745031618371590),(1401,62129588052009),(1402,688313402259158521320900329490),(1403,8633923006041897058458),(1404,1342130966160039973),(1405,423388948615307290),(1406,14497259589),(1407,7583957037),(1408,14295867593),(1409,270246767524741139),(1410,270246767524782099),(1411,252231819058339862),(1412,69825095753783),(1413,122060488548459),(1414,869297544567750809),(1415,1139522868595876012),(1416,8855247873140889280564),(1417,235231579674516340720154148880),(1418,5503361059),(1419,1368167),(1420,445889352217042980),(1421,486421748863377444),(1422,7890050474113739166037813344993286),(1423,8744810636617775857818),(1424,1342104577746755623),(1425,382851052867067929),(1426,9335115386546978947104),(1427,959370087072440473),(1428,810714457205800985),(1429,68725651284013),(1430,14698537114),(1431,8389304380),(1432,210470662272369615354256818182),(1433,213861655527430),(1434,210474893807931214330339803142),(1435,59380205002793),(1436,50582903824409),(1437,571987942156083236),(1438,32946623168244965777489940),(1439,8080592741425252483229),(1440,28110661563311823107014692),(1441,445903097857089556),(1442,563000536661114930),(1443,8389451853),(1444,1085497268340482223),(1445,8523276335),(1446,122060488827037),(1447,53881573122067),(1448,292764765661839405),(1449,8523096095),(1450,68726724976693),(1451,292768064398032925),(1452,4464494904794943995929),(1453,8523309087),(1454,869299194237984938),(1455,122060489056415),(1456,188186231035255650212670308368),(1457,8389533781),(1458,12175256455500821782597),(1459,117111478845588),(1460,4685725226541284319257),(1461,69823149367319),(1462,571987942693027871),(1463,497690282987952802866709995536),(1464,1085497268340744399),(1465,64639066106214611858873200695031513094),(1466,8191340759310620917906),(1467,10404369016175146000402),(1468,69825095778335),(1469,68725584134173),(1470,68725584175133),(1471,2292105426830756147329336514576390),(1472,68726725025837),(1473,8389140525),(1474,30789882634260),(1475,188186834760201105790816354310),(1476,56631425884201),(1477,7158174459200237723703),(1478,918840439003775129),(1479,7859218306689590853778),(1480,7637866384454172639403),(1481,130305551278274),(1482,51682751291421),(1483,292768064330965030),(1484,140754468823221),(1485,3505300244508449407032),(1486,76473450484245892672528553),(1487,113261375897654),(1488,8191340775805979959482),(1489,140754468872379),(1490,8523227183),(1491,918837140670292132),(1492,1062978718233223331),(1493,128655344074810),(1494,864790092958343225),(1495,1139515171880214698),(1496,1085498917607686291),(1497,837738254530224182),(1498,118761551470745),(1499,69825297047599),(1500,810740300359942212),(1501,120410080764051),(1502,68725181423645),(1503,68726725238869),(1504,14462751801482010001480),(1505,999919526887129244),(1506,8707921669113823994052),(1507,14646948997100780822546),(1508,986391685037899923),(1509,490928097672495149),(1510,51683220774937),(1511,14899961931),(1512,129207516225731),(1513,62129655504975),(1514,105561639927871),(1515,68726725025851),(1516,8523358255),(1517,562985691307679776),(1518,6913015815),(1519,68725181521949),(1520,837759151493054619),(1521,562985691710423069),(1522,118761551274137),(1523,140754468872427),(1524,70124486750212318741995656),(1525,1135023662786297924),(1526,14315182367884989136912),(1527,828761844487045181),(1528,101167217483883),(1529,69825297129503),(1530,8523358239),(1531,11216124833512066236456),(1532,7315496992),(1533,7248601156),(1534,959372836119945369),(1535,139104060186805),(1536,869298094323474580),(1537,869298094323507353),(1538,103915929772194),(1539,9335137999664885350570),(1540,463901551501918253),(1541,255041340828965974745089818640),(1542,269893900516243570783747801104),(1543,139101912670395),(1544,846777897163497635),(1545,105561236906009),(1546,105563317805113),(1547,1139539911093215405),(1548,1058466322579816604),(1549,1058467972921122988),(1550,6107602964),(1551,112163139592373),(1552,77682376290325531360313508),(1553,9335137971623916118169),(1554,999919526887252140),(1555,56826302738952798155849876),(1556,465521072037501322492722258073),(1557,999917878425231510),(1558,71335294313373298058428578),(1559,864793391560179775),(1560,58337459986447837458366600),(1561,752705325215703124601762807833),(1562,1000289404063883448084546781216),(1563,8080601748624037339238),(1564,215506963595273),(1565,6936804533563641110676),(1566,14295670937),(1567,941365035351441603),(1568,8560212598639050645640),(1569,128657558904986),(1570,2170460491646858796317150567071750),(1571,68727060840484),(1572,414361954124242952),(1573,7121289988698977632404),(1574,1032230),(1575,72846562340426815028764842),(1576,2535571094961327208337673304539142),(1577,1080992565509521460),(1578,1135039063197188164),(1579,6862999509327738798106),(1580,139104060276923),(1581,1135023666812919866),(1582,7822176154119836434485),(1583,1058458075168858268),(1584,999919526283018391),(1585,7181205540),(1586,64080005230591513344573586),(1587,15704031268),(1588,15704850538),(1589,139104328974523),(1590,120410080755861),(1591,131957099831356),(1592,138554170310782),(1593,139104060276929),(1594,111064164892867),(1595,869298094323605668),(1596,815245002385178787),(1597,954873080554692680),(1598,1135009372759720060),(1599,837756402512601234),(1600,8855274894738653503546),(1601,71333560148283137287602339),(1602,756666866986303541),(1603,131957099839556),(1604,102266662355070),(1605,918840439003750564),(1606,534846318811018840950361481352),(1607,68727060914224),(1608,102265185853589),(1609,918840439003709588),(1610,138545310965845),(1611,837761897788293177),(1612,4464575970687882510377),(1613,1062978718233256111),(1614,6862999512626139430932),(1615,562984042241630250),(1616,954862085169905721),(1617,8707723493685574607012),(1618,567510182260072489),(1619,113811936993429),(1620,1062960574142906404),(1621,7600896323567142273179),(1622,900818889641361465),(1623,53882311516228),(1624,131953878622320),(1625,69827042197563),(1626,122608030015637),(1627,1053947874444656703),(1628,986407079945781434),(1629,2576121058888712517937281049427974),(1630,999919527021469868),(1631,954868686602100820),(1632,117111143178387),(1633,120404912726111),(1634,71938096822548198619160739),(1635,8389140509),(1636,2576175533388375902615939944939526),(1638,101553901332675413387313184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162432580a901fd 0x1a1c02080bd0a12 0x15e4462869d09ea 0x23ec0ff84210aee) (w 0x1543a581c30492 0x2f742288b6f00a2 0x1eaa054c1db0b32 0x23c0488613164a)) (q (w 0x2fea054c6070152 0x6545fc85970942 0x16261cc86608493 0xeac41b8c171835) (w 0x1d2e2b78667074a 0x2a43a586131091 0xc2c309881e8153 0x2b42054c0a90636))) (q (q (w 0x2dc450a834f026a 0x306c115838b1792 0x184c553474b8c0e 0x15bc054874b0fde) (w 0x285461b834e8153 0x306c115838b16e2 0x184c426474b8c0e 0x2a43a5883b13aa)) (q (w 0xb142e5856f0182 0xd240978c5e8153 0x2a433240c18696 0xa4656482908153) (w 0x1d7e0608c17161d 0x181c24484ed0971 0x2a9e25f85bc91f7 0x2a2568c01315a1)))) (q (q (q (w 0x2c3e00685cb0fe6 0x330428c89f718fd 0x3322592c54717a2 0x2dbe5a38b830132) (w 0x12e260bc2ef0c95 0x182424484ed0866 0x151c3e48514986f 0x15bc2958b0f0c16)) (q (w 0x172c16280a9186e 0xb1651588ce8153 0x7fa060c3810181 0x2a43324b0f8082) (w 0x317e4ea88408153 0x22b4273818d0b25 0xf2c1e68ace8b27 0x22b456488cc98ff))) (q (q (w 0x22b427389929997 0x264e02b88cd0e16 0xd442c182310025 0x333e09b88d71216) (w 0x1ffc44389b31059 0x1c242c940a98152 0x2e542c788cd097e 0x164e6598840897f)) (q (w 0xaa411581d104c5 0x23c43944cb3870a 0x98c5e481b90396 0xfc252845e99a3) (w 0x33565a4801499a7 0x72c58bcb17036d 0x33665ea866699af 0x28f259fcb3f00cd))))) (q (q (q (q (w 0x28f62488b711692 0x32ea66dc5610e91 0x15e45a38cdd9456 0x1bb439a8cdf8aee) (w 0x28f446b87270052 0x15bc60d8cb30476 0x15bc60d822b19ae 0x4d42478cd48e4f)) (q (w 0x235c2a385450e36 0x15bc51e80a90e4e 0x33562448ba88e4f 0x222443289fb10e5) (w 0x1c9c3058c1a99af 0x12443a847278ade 0x338601f845e8ea3 0x143430280c919a5))) (q (q (w 0x296451187210d0e 0x6fc27a84f30cfa 0x166421388f10a0e 0x222443288731032) (w 0x248461747218f1e 0x98a669c1d70cce 0x2dd2671c1cb0452 0x22e431f4b7580fa)) (q (w 0x338c1a9865518b6 0x80c3d64ce58552 0x2dd42a381331762 0x2a45e8806119ca) (w 0x80e50e88428267 0x4ce393856f0266 0x1dac3d38cdd1075 0x1d8c65d47ad900e)))) (q (q (q (w 0x270c1b288110f3e 0x18042bb85790f5a 0x8223b1c6550ca2 0xb7c024873119a6) (w 0x14643898cab04c6 0x2c940e886210bb6 0x2f44154806100ca 0x1cc62a2848f0a8e)) (q (w 0xe7c2008205036d 0x72c1148ce30c62 0x2dd44fb817d02e6 0xaa403080650272) (w 0x146209cc54717a2 0x1cc409c81cb8166 0x3405485c50a8e 0x4ce2b787270266))) (q (q (w 0x816248891d0831 0x30320c1c6210305 0x2dbc2868401828e 0x1dac3d3883b084e) (w 0x1cc63008835106e 0x1c6c01486ed1975 0x1dae0e68c648e37 0x19523d6c01d1859)) (q (w 0x316c41d89fb0e62 0x52398c835106e 0x2d340c1cb710306 0x93c300871b0ed6) (w 0x2b2432a865106a6 0x307c352471b8f5a 0x21240be81730912 0x60c5b785470a8a)))))) (q (q (q (q (q (w 0x336c43587770f62 0x15dc2bc871b0ac2 0xb1c39887ad0ade 0x4b460c41738b8a) (w 0x5cc096c5470a8a 0x4cc393856f0152 0x1944127876282e7 0x2b744ae471b8caa)) (q (w 0x203404c869d0ec7 0x159443587770f62 0x5742bb8ac90ac2 0x316c0968cdb0306) (w 0x1eb42b781730e36 0x1462096c7270266 0x151c2a284890f92 0x2cd40d1892082e7))) (q (q (w 0x297c0bf8a928e37 0x1e3c2e686270e36 0x335c12684270f8e 0x2194444859911e2) (w 0x1c74302471b90e6 0x1c843258a590956 0x1c6c16382b5037e 0x16644788cd7049a)) (q (w 0x222443288731086 0x189c0b9812d0f1e 0x15bc05485c503e2 0x4cc00687270b9a) (w 0x1ddc3d88cba825b 0x15e42b0856510d6 0x194c32883630aee 0x316a099c71b0e62)))) (q (q (q (w 0x4cc66b865116aa 0x2a1428c4133827a 0x151c2a281510e37 0x2a42e281f10266) (w 0x289c2f387270ade 0xb4c286412d825a 0x21b440988f1084e 0x4ce4aa865510be)) (q (w 0x5fa390c1d118c9 0x2c4c2678727957a 0xf123b5c2710346 0xf16435886d0f62) (w 0x131c589872715a9 0xf9a393c2710346 0x19545b784270802 0x1ef43c1888310be))) (q (q (w 0xb1c4c1856112b2 0xf9e1e286fd0662 0xf9c099c5610265 0x17cc3b543e7878a) (w 0x199c478842712ea 0x21cc66b878d1382 0x1f1c444889110ca 0x2a42e283e70f1e)) (q (w 0x32ea1f3c12d13ea 0x1ef43c188830c06 0x15e4564898312b2 0x1bf416387310aee) (w 0xf1409989f5078a 0x17cc393413393ea 0x199c478842712ea 0x210c66b878d1382))))) (q (q (q (q (w 0x2224448886510e6 0xf9c099878f0f8e 0x4b44fa80a90b8a 0xf1665b86668267) (w 0xf142f78bcf0ba9 0x7441318c8b042a 0x98e032856f070a 0xb162bb85790589)) (q (w 0x1e0c4418cdf1025 0x98c1f3c23b0f7a 0xf12131ccc30552 0x38c02482090642) (w 0xb12200c1cd0a32 0x7a4200881315ba 0x19c24080150546 0x309409781350e56))) (q (q (w 0x98c2a388d70a8a 0x1e0c4418b470132 0x98e2b78cc30f7a 0x2642bb85791995) (w 0x1e0c441883d168e 0x8ec66182a38f7a 0x20f456f82a2858b 0x26dc2e282631986)) (q (w 0xc8466183c484c7 0xa8e03282c5174e 0x6e41518cc307cd 0x1512151c5e70b6a) (w 0x98c151861b0962 0x1e5a131c9f50ade 0x98c05442a3870a 0x16d2099c133025a)))) (q (q (q (w 0xeec59085f3047e 0x1b2c24f81a903ca 0x5c434f86cf0da2 0x9c426384cf087e) (w 0x98e3c689c10cce 0x1f1c444889110ca 0x7c429a81330f1e 0x4b44fa80a90b8a)) (q (w 0x4ce3058cb2825b 0x143428380cb12ed 0xf9e21388c6858b 0x1992200c4d70ccd) (w 0x2b7c148412d825a 0x192c166850a8523 0x2ef40df895d14b2 0x262c32284228c37))) (q (q (w 0x1c9e21f84128847 0x180c2da824b0ca5 0x5160a280788e63 0x338c6688bc90e91) (w 0x306c1c582a90456 0x211a154c607147a 0x151c08e8aa51352 0x1bec3dd476b856a)) (q (w 0x1dac1de85bd0d0a 0x162440582b50c96 0x15dc2bc85450912 0x181c31387af106a) (w 0x15bc2cc82a917ba 0x1eb652b88368ed7 0x22b455e8a9f0a0d 0x253404681a3049a))))))) (q (q (q (q (q (q (w 0x1eb4263842711e2 0x16f4490817104e2 0xaa45ee876b0cce 0x2b0a154c56f0b32) (w 0x2b544088a9f037e 0x2534126866712ae 0x20ec3bf87b911e2 0x15dc213856f0e96)) (q (w 0x1bdc57888108e97 0x116424484470b12 0x142c28385870a8a 0x15dc3a586450b3a) (w 0x1dfc42e886b084e 0xaa62b786070552 0x122429685890059 0x151c2a285110a32))) (q (q (w 0x342b786070552 0x4b405485c50c0e 0x192c14585b68553 0xaa615486648517) (w 0x16245cc86391789 0x5fa223c607001a 0x5fe22287bb0842 0x1a1434e895d0df6)) (q (w 0x15dc2bc897504e2 0x216433389c10f1a 0x338222cc7af10be 0xa2c3a5c4df0d12) (w 0x143440983e70192 0x19244798263084e 0x143428381b90172 0x2f7421388f1011a)))) (q (q (q (w 0x21b43d882628ed7 0x1dae5ee84590ed6 0x11e42e885f308b1 0x11663b9885f0a8a) (w 0x1dac2b1855f1525 0x21b4478894d049a 0x2323b5c64d0f7a 0x1dac13187b1084e)) (q (w 0x189c29a845917ba 0x1d5a131c5c503e2 0x18d4288851906f2 0x15141e8812f150a) (w 0x27d413184598a8e 0x2a42e282a911ae 0xfa131c665025a 0x117c3448a591646))) (q (q (w 0x158c2c38a9f12ba 0xde440881bf07ce 0x25d44a685e70be6 0x1ee4435842711e2) (w 0x217446b84590efe 0x7c413188830cca 0x171409682a913ea 0x184c47140a98152)) (q (w 0x192a054c0a9025a 0xad40df83e712f2 0x2a648c80a8825b 0x2e8c31a800d06fd) (w 0xc840e8820884c7 0x116600c80e88553 0x14623abca9b0c95 0x245c4f681531886))))) (q (q (q (q (w 0x17420a9cbe70cb2 0x9f41a5476b88f2 0x4bc513818284fb 0x8cc49f834f02fa) (w 0x1dce46b8bd10e5a 0x224a3d7c21d0ba5 0x2a4423c89f1616 0x200a463c0a90ee6)) (q (w 0x247642b85c5194a 0xcec19f83a90249 0x255e00282c1034a 0x23c44ab861b0391) (w 0x172c43381f1084e 0x1a4c35b86c9123a 0x14d443a8bdf12ba 0x222c2cc87930f96))) (q (q (w 0x2f5c301860106b6 0x2a444f8857108a 0x1f24641872c8c37 0x18cc2ed85191982) (w 0x151c5e8800d164a 0x87a319c5450912 0xad416b8c33159a 0x18cc40d8bad0b1a)) (q (w 0x233435786a90db6 0x474564895d0d26 0x180c30d84fd0a8e 0x25cc2f387890c02) (w 0x231c422835b17ae 0x227c42b889d0f96 0x2d7c0c148c78152 0x224c5e888d70e5a)))) (q (q (q (w 0x247644f835312e6 0x224c48e82611835 0x247644f835312e6 0x176c1708b170e59) (w 0x3459285191982 0x194c2f38bd10a8a 0x24741d1861b073e 0x231c1a989731126)) (q (w 0xe7e054888b113e 0x89e11381cf1841 0xe8e2de84c7097d 0x257437a81d90ce9) (w 0x10841d18ab50b32 0x200c45081c51712 0x2ab462288670b8a 0xde431a8ba283b3))) (q (q (w 0x1f2c31381d8897f 0x206c3e685990f26 0x19f20ecc89312ea 0x141457582d90572) (w 0x200c45081c50842 0x1c9a2edc81b0f26 0x30c2a2867508f2 0x23c40df8a590a16)) (q (w 0x176c2e28867084e 0x7642b1895d0d26 0x1e4c3e5887512ea 0x206c44987cd0b32) (w 0x197431a86608c37 0x22fa393c39f0deb 0x1d2c16248a18752 0x230c0df88670516)))))) (q (q (q (q (q (w 0x258455085c516b2 0xd5415a8aad061e 0x1f2c40d8bad1912 0x21d442288570f26) (w 0x1c240c68ccc8517 0x1d2e4ae88cd0d3a 0xd642cb88a107c1 0x2e241d1874b0326)) (q (w 0x11442e288030636 0xe8e3c987cb0c4e 0xe245d6861b10ad 0x235c3968cd5113a) (w 0x18441c6838b1786 0x3314562461b981e 0x172c24086310c76 0xf441a28343026a))) (q (q (w 0xe242a38b8f0a8a 0x1cb46078611001a 0xe2c5e180a911ae 0x186c1cf8727071a) (w 0x1c9c1cf80a91116 0xb0c16086748687 0xe2e21084ff0c96 0x110c1f083a91159)) (q (w 0x2e1c0668413032a 0x2964285864b0586 0x1aa41c585b7037a 0x158c54f895d0d26) (w 0xc6c10b8b890746 0x1e4c3e585c51006 0x269210bc8750b32 0x1dbc05c850b0c92)))) (q (q (q (w 0x2e842a38533023a 0x105c21388f10372 0x21d410b85cb10ce 0x21141a98857113a) (w 0x12642238893058e 0x196431c84b908f2 0x16641a18611001a 0xe7c1cc80a91116)) (q (w 0x2ae41f0438b8e4e 0x38c3f4831d032a 0x1844006838b0a32 0xd4c42b889d0732) (w 0x2a41cf87270686 0xa2c2af812c8717 0x219c3c987cb10ea 0x215c40d89610b8a))) (q (q (w 0x26dc6048519108a 0x163416b88030172 0xe2c40d8bad056a 0xd0c4228353113a) (w 0x2a444585990e4e 0xa2e14d8866825b 0x88214dc8c105c5 0x17144018bb9038a)) (q (w 0x1f2c56e83e710ce 0x166437e881b0f26 0x182466a422192aa 0x2f441c0872d0687) (w 0x1fa21c5c8d70ee6 0xe2c423439f8632 0x19d21c5c0a9025a 0x2aa41d1ca59130a))))) (q (q (q (q (w 0x200c3cd85b70842 0xd8c4ae86510f26 0x222c2cc86fd0f96 0xa2a1d4c8751592) (w 0xd4c1d485c50642 0x15844e186551036 0x4b4445859910ea 0x2a41c58845113e)) (q (w 0xf9e2988bb48517 0x192a209ca270c65 0x10ac2ea840b0666 0x159434986f10486) (w 0x224c4e786530ca2 0x227c56487cb0f12 0x30dc60f84128667 0x2aec28c80e50666))) (q (q (w 0x200c3b38451136e 0x4b444585990b96 0x13f41c58845113e 0x5ca199c0a90516) (w 0x2fc44498413071e 0x4b4190851901ca 0x26dc145838b113e 0x2a444585990666)) (q (w 0x4e40e58546871f 0x2d542f3878902e6 0xccc4db838f1036 0x227c1c588450516) (w 0x4e6054888b0b32 0x197c201819b122d 0x184c09c41738cda 0x2a9c273412d825a)))) (q (q (q (w 0x163c09cc8cd0e12 0x21d437e8561172a 0x72e2b785990f96 0x15942b381390b29) (w 0x144a09cc99f032a 0xdac0e282dd0172 0x1fa445385311036 0x26dc55d81cb0272)) (q (w 0x1f2c31388570636 0x15bc4458599113a 0x2a4401889f025a 0x2b1209cc5cb08a2) (w 0x14941a583cb0b02 0x60c39641cb86fa 0x4dc513828b840a 0xdf429281cb025e))) (q (q (w 0x26dc4aa88930442 0x222c2cc88750ac2 0x72e198812d0152 0x1664110c9b70fe5) (w 0x227c09c81cb1116 0x195209cc5cb0152 0x211443a85610752 0x16642e581390442)) (q (w 0x4e6054889f1116 0x143435484f50199 0x267c595869317d6 0x15845ca842712a6) (w 0xdfc44f87cb10ea 0x219c44f85991316 0x26dc2e288570ade 0x4b409c888b0b32)))))))) (q (q (q (q (q (q (q (w 0x81439641cb8152 0x33042c1828a8667 0xb4c625881a8517 0x14340dc83530172) (w 0x158421388f10caa 0x734199889286ff 0xc8449b8bf11982 0x234439643338b32)) (q (w 0x8161028621199e 0x29dc0df86af0f5d 0x1e244498add0b6a 0x2b1413283cb040a) (w 0x15bc3e585810b06 0xcc4433889f0b32 0xdfc43a83331036 0x222c2cc889f10ce))) (q (q (w 0x394513828a840b 0x1e84352428b8a32 0x194c0dc83530412 0x5e414587890b6a) (w 0x16042c1804901ca 0x166419087130a32 0x2ddc64f4179855a 0x6fc57c80a5043e)) (q (w 0xad41b088f505ae 0x160c5628265114a 0x1abc40d85350b02 0x25cc3258a770d6e) (w 0x206c1b082b515ba 0x81442289e302f2 0x26dc0e5837f10ea 0x227c09c85c510ce)))) (q (q (q (w 0x222c2cc889d0f96 0x4e6096856f0152 0x23ec3af4179897e 0x1f342ed86928397) (w 0xc6c3e5889303b2 0x206c59b8bb90952 0x76644e88030b32 0x72c39183a50ef1)) (q (w 0x12a421081d90b9a 0x206c5dc81c5166e 0x1e4c3e5862702f2 0x222c2cc89b70c9a) (w 0xc6c2b78875172a 0x4b409c85cb1006 0x72e0548857113a 0x184427684790971))) (q (q (w 0xd4c1cc8975042e 0xc3c22386f51126 0x21d40e588451912 0x215c09c85cb136e) (w 0x222c2cc889d1006 0x16644db87f30152 0x184c05485cb1116 0xd4c37a41cb8272)) (q (w 0x5e40e4884512ae 0x1adc0f88535058e 0x2e5434986c912ba 0x23c412687cb10ae) (w 0x4e44a6856f0f6e 0x17144338875025a 0x2a444585990396 0x30c0648b7283b3))))) (q (q (q (q (w 0x206c0df8a590a16 0x2574349868b03b2 0x25345ca87b7049a 0x1f2c43a842711e2) (w 0x15bc44585990f26 0x171443381f1025a 0x76605488570396 0x121456281e9006d)) (q (w 0x16042c180490412 0x162407182df18da 0x2a40bc82e11982 0x18ec0e585c5025a) (w 0x54c31a800d0a32 0xde09c81d90dea 0x26f415a82631089 0x3401b881b175a))) (q (q (w 0x1bd41a981530c6a 0x4e4096889d03b2 0xde09c86130152 0x2a6437845310e5) (w 0x4b60aa815705c9 0x22244358c95125d 0xec44174139910a 0x55642a866702a7)) (q (w 0x17dc32885870c51 0xc3441541579112 0x113c10441798fc6 0x7660f48c308397) (w 0x26dc4928a131345 0x4e42cc852f0ade 0x2ce2102c04507ce 0x1c1c4ae84e70ace)))) (q (q (q (w 0x2d1c39880990d3a 0x1f8c2cc85770af2 0x1efc3c38897110a 0x2a442108444842f) (w 0x107c34f80510df2 0x98e2cc89ab03c6 0x20bc13187f310e5 0x26dc53589251242)) (q (w 0x1f1c3f385770af2 0x7c42cc84530f1e 0x85c0ab82c708a2 0x19a0abc451040a) (w 0x55c33242058f2e 0x2d1c56e8cdc82af 0x1e1c3df85770af2 0x98e181882a842f))) (q (q (w 0x221444b82170cc9 0x2d2c5454217902a 0x15942b38add0517 0x209c2bb8579125e) (w 0x192a16fc4531022 0x1be4187c9250f76 0xacc49081e30d3e 0x20bc2cc85770af2)) (q (w 0x1e3c3e388891032 0x85c332845105be 0xdc2e485c702ae 0x85e16685b682af) (w 0x26dc389895910e9 0x22642fb888b0b32 0xb7e0ab889f006e 0x1a2c2bf80431891)))))) (q (q (q (q (q (w 0x25743498bd30e2e 0x15845ef86fd133e 0x21d2199c31d0bee 0x14d4199837f8fe6) (w 0x2e042cc87cb08a2 0xb7c3f489b70bee 0x11942e385c903e2 0x226444f888b0b32)) (q (w 0x206a16fc157006e 0x17dc42b82df116a 0x55c01b8899113e 0x311c0dc897085bf) (w 0x17dc44585990642 0x286a199c899113e 0x24440e386530592 0x17dc3e584511396))) (q (q (w 0x171c16f83331036 0x227c44585990b92 0x55e0ab80371132 0x199216fc1d100cd) (w 0x214444683338eb6 0xe2e3df8787110a 0xdc339891907a1 0x179c14d438f82ae)) (q (w 0x1a3c59f429b8cc2 0x124433b43a9825e 0x183c1d480d918da 0xe4c330860d117a) (w 0xc8449381cd1292 0x55c1c780370b92 0xe4c190829a81b3 0x3644fa829a8753)))) (q (q (q (w 0x17241c783930642 0x20fa06cc157006e 0x198214dc85113aa 0x26dc30b438f917a) (w 0x18a426c84138b32 0x111e339865c8887 0xa6a240c157006e 0xdc339865911a6)) (q (w 0x20ea14dc48102ae 0x104a25fc84d13aa 0x55a209c0450a5e 0x144e01b86730cb2) (w 0x11422184690825 0xdc2e385c90827 0x144c2f388d3097e 0xa6e0ab84810536))) (q (q (w 0x110a234c6490a11 0x179c20944438a5e 0xe2c0ab86730cb6 0x171c228829b13ea) (w 0x336401b85c903e2 0x120629885108827 0x11428985e70885 0x114414d89f50716)) (q (w 0xdc2e481f10b8e 0x162c5ea83e08887 0xc4c2f486290cca 0x110c42688111106) (w 0x7c41c5841306a6 0x3642e384510b92 0x100401b829b13ea 0x11bc485809a8537))))) (q (q (q (q (w 0x5444db85bd087a 0x183445e819b0236 0x166419380450cc2 0x13a431144138a5e) (w 0xac244800d0972 0x236a209c4131202 0x1efc2cc866504c6 0x26dc28842638f0e)) (q (w 0x16641eb826310de 0xa6c209888d102a 0x17242e3815701b2 0xdc2e3852f006e) (w 0x151c1d080ae84c7 0x2e82057c09b0a96 0x2494332843d0ade 0xa6c29786610706))) (q (q (w 0x104e01b85c702ae 0x98c20985e7141d 0xa6c19385c7008a 0x45a131c0370b92) (w 0x12242a58c6d14da 0x19841c18901072e 0x2ba209c327008a 0x46407081511216)) (q (w 0x183445e819b0236 0xc9c0228413015f 0x11e44c444438a5e 0x221425cc7b30cca) (w 0x98c22184bf9106 0x17242e381570536 0x104c14d4263806e 0x171c29785c902ae)))) (q (q (q (w 0x11429780af006e 0x171c0ab829b064e 0x7ba057c0370b92 0x223a13dc27b036a) (w 0x2254057829b8972 0x1432057c03704c6 0x19f446186930abe 0x13d40df81c706be)) (q (w 0x192c3ab82d709e6 0x20fc18c80c9056a 0x1e1c40a87e310de 0x12244e442638f7e) (w 0xdc2898c730827 0x92c558444382ae 0x258c48d8b59136a 0xc6415a8b5b15d2))) (q (q (w 0x1f5c19987e08a27 0x199437b87ba8a4b 0x3244ad8b85157a 0xccc436458b8632) (w 0x2494292858b1092 0xcce1c58aed17ba 0x223418c88db0cc9 0x14963df87870fc6)) (q (w 0x164210826d0021 0x239c3328667155a 0x162c3f085e912da 0x2bb45ee89251242) (w 0x205425c88128023 0x21bc1eb852484db 0x11443f9838b8716 0x9c457f841e8a4b))))))) (q (q (q (q (q (q (w 0x199c48d85870af2 0x3245c28aed0cca 0x1f8443683190022 0x162e25c892117ba) (w 0x146401689190a8d 0x114413685250b16 0x3422189f5097e 0xdc2e481f10b8e)) (q (w 0x133a25fc0af01b2 0x246c5b28ba50da2 0x18ac49286650cce 0x203451189750f66) (w 0x162e40a879f1026 0x2b5452489631199 0x20dc4b680950cce 0x1ec443681750632))) (q (q (w 0xccc00887db0eee 0x460f8858b0716 0x2484122805908c1 0x1e7c2da862b14d6) (w 0xdda199c599102a 0x1974373867307ae 0xcc44698697160a 0x21bc13184291186)) (q (w 0x1efc45e813d0c9a 0x16d40e383190f0e 0x2fec3f985e70fc6 0x4f41998599136e) (w 0x2bc25f85e7117a 0x17240f8815701b2 0x1112131c0370b8e 0x137402b84070df6)))) (q (q (q (w 0x18a45248925038e 0x162e4778bfb15da 0x22f409e833304c6 0x36425f85e703e2) (w 0x17242e3845102ae 0xb428a4263806e 0x149462184670667 0x9b42cc84510716)) (q (w 0x442c386648717 0x16642c580510c52 0x10c34686f28023 0x31420381050856) (w 0x2fec49283190322 0x162c25c80530fc2 0x9b41c5801109fa 0x179c0f8853504c6))) (q (q (w 0x114406c80af097e 0x4601b85c90b8e 0x2d644da824b083d 0x209c1598bb716d2) (w 0x144c41d8c1b0ade 0x1dfc3dc80c9170a 0xcca131c60f0632 0x19942b785470a56)) (q (w 0x254131886b04db 0x171c0ab84bf0bce 0x2bc3ef8037110a 0x25606c80111022) (w 0x2e945b286d10e05 0x199433384a11272 0x16cc314862b0f66 0x221404a89f51106))))) (q (q (q (q (w 0x12fc2f380110efe 0x16ca008c0370a6a 0x197204ac8ef1186 0x214c62f826391a6) (w 0x31fc2ec43338ce6 0xe2e097890b0a96 0x13d404ac5990129 0x1e2c1c5884113e6)) (q (w 0x4f42f385990f86 0xe2c13688708717 0x110c45e83330056 0x36440b81570b8e) (w 0x444438037015e 0x3663248020815f 0xdc44a80af0535 0x1bfc36f40118022))) (q (q (w 0xd7412289e8815f 0x12c4636851884db 0x19641c48399096e 0xae44f5429b8cba) (w 0x17e41624333812a 0xe6606188c28717 0x2e41cc851910e9 0x4f44228355193a)) (q (w 0x22f413185b517f6 0x2eb44db86590bce 0x1e4c3e58b991036 0x107e42b888b0b32) (w 0xa5426e81a300ed 0x18a44e0878d0842 0x21d44e98c870c56 0x224c2f482c70536)))) (q (q (q (w 0x14bc23740779132 0x7c455f87e9008a 0xdfc3c987cb08a2 0x106c26c89c1087a) (w 0x206c5d6896d0c52 0x107c44985e900ee 0x17240f888570ce6 0x22740ab85c708a2)) (q (w 0x4444580371132 0xdc1d485c880ef 0x44445859902ae 0x16c428543a980ee) (w 0x25745c282d914b2 0x9a4315441f8bf2 0x166419944679242 0xccc11088748667))) (q (q (w 0x110c2f388bd027a 0x55c2e383a91036 0x166401b87930f96 0x722110c0111116) (w 0x19d43638a9f155a 0xa640d186d90db6 0x18ac3c68421048a 0x1f2c4e98467190e)) (q (w 0x226444985e90f26 0x2e41cf8c9c8667 0x144428c83530a62 0x171c006866118d6) (w 0x8841998875113a 0x7c4445807707ae 0x206c0ab80370b92 0x321a006c0110752)))))) (q (q (q (q (q (w 0x55e29885110836 0x2cb42a5801b0929 0x106c28c802d01ce 0x344fe815712da) (w 0x224c19988750752 0x171c03b83d70442 0x226444585c903e2 0xd2006c0370022)) (q (w 0x124405b401181ee 0x1de0138890806f 0xfe205bc385044d 0xc842a440e7854e) (w 0x2be057829882af 0x1742110c48f0c39 0x7a463c42278b42 0xe162cc88108667))) (q (q (w 0x1b521cfc4a7195d 0xf7c1f0826702be 0x99e4e9885082bf 0xe621d4cc1f05c5) (w 0xbfc40b43998196 0x110e640884485ff 0x125643a842710cd 0x7ba112c0850449)) (q (w 0x17a440944a78502 0x2cc0a880e88973 0x2a6054887481d3 0x5460ad8177033d) (w 0x67e13f86910bc5 0x49225fc1b905d5 0x17a44b245138d6e 0x152625886188a4b)))) (q (q (q (w 0x1e322c3c0a1043d 0xecc335458b83c6 0x172e54685be8b1b 0x16420efc1df0b7d) (w 0xc9c4be45d9831a 0x105620a84928bb7 0x2e42249c49b16c9 0xb1c17e460f810e)) (q (w 0x126e24d874485fb 0x8ba30bc3310f21 0xa9c154422f856a 0x186615989868553) (w 0x77a30dc5a11711 0x5c18a41df8b4a 0x16960bd8c8c862b 0x264a0f6c3cb03d9))) (q (q (w 0x64c399461d94e6 0xc461888abe8c67 0x2b8220fc5fb083d 0x13c429f463994e6) (w 0xe461c88c028a7f 0x197e2fd81c711dd 0x233454f80cb0a11 0x1422346ca5f0cbe)) (q (w 0x26a347c0cb0ac6 0x5439444b5896a 0x210a348c013002e 0x17dc44c44438886) (w 0x83c13b81ee8d6f 0x291c44542778426 0x1b563c0882e8d93 0x18b237ac39905a9))))) (q (q (q (q (w 0xf662ca866b07b2 0x7fa389c1910b21 0x1a1c4ae80410382 0x1c5e5dd872c8383) (w 0xe1c033812f15ed 0x2a6054886a8e47 0x1c9e3108231189d 0x4d41a78343070d)) (q (w 0x1c9c627861f002a 0xafc33e43438466 0x98e1318658857f 0x1c9e41485e91055) (w 0x26a25cc4b91029 0x1ca623a84730966 0x1da396c8f110c9 0x1cce32a86530bde))) (q (q (w 0xd3a3a2c5ef1025 0xc044da427d84fa 0x1e0c3de88ce8e97 0x206c58888188eb7) (w 0x1b54413475f9022 0x1d0c42646d59062 0x1f7c22987e28e87 0x12c625880668edf)) (q (w 0x227a221c4431075 0x16842e947738ca2 0x1de64a087428eef 0x15123b7c76f0fcd) (w 0x21604380850916 0x122e115860b0bbd 0x20aa0a9c15310a9 0x2fea305c83f149e)))) (q (q (q (w 0x17bc44d47818bce 0x2ddc19f4787911e 0x2574220869c8f1f 0x248453585bd04d2) (w 0x139457f87410b32 0x172402384708e83 0x90c4748492808f 0x1e461938a3888e3)) (q (w 0x11ba3cbc14f07f1 0x2ca43e8479b821e 0x228c40b479f93ca 0x249444442fd85fa) (w 0x83c153832a8f5f 0xa5c587420d841a 0xcae1ab88cc852f 0x20d21abcc910a8d))) (q (q (w 0x109c43147b792be 0x175610e85d48f73 0x24823dbc7b71079 0x17b431547d183c6) (w 0x95411b4295852a 0x20ac18188148bdb 0x176c0d881ee908f 0x1bd637a85069143)) (q (w 0x20fc4218c5b125d 0x21cc497886e9147 0x1fc418f87d6914f 0x4c00a872a8faf) (w 0xd5c172472b802e 0x1fc6092821e86af 0x21c245fc3070fc9 0x124c2ea47b98f72))))))))) (q (q (q (q (q (q (q (q (w 0x58c0b082f28bab 0x58e2f38c7282c3 0x2202463c8c30a15 0x2ec16c48cf89e2) (w 0x28b2469c3190572 0x44e02281130a3e 0x149c394451f864e 0x7bc04382830c7a)) (q (w 0x45a086c045021a 0x1141fa810d0a5e 0x8040e682e502ae 0x43628f832705ce) (w 0x43410883f10225 0x436193804505ca 0x80660f8c3b00cd 0xa8410887a107f1))) (q (q (w 0x842141c0870106 0x19a141c28303de 0xa0a1f8cc1f01ce 0x10b460f8067054e) (w 0x112c4e242838162 0x740e68943002a 0xa0c22484728a3f 0x37c083851f0162)) (q (w 0x14bc193804501c6 0x3192086c0f9021a 0x17f2141c1cd0726 0x1dec3da887b0746) (w 0x191427884f310fe 0xff41be850b1146 0x2c40d080a90cde 0x2e406f83f1085a)))) (q (q (q (w 0x17142978327145a 0xf9c086841b001a 0x68645480348163 0x10b40f782a900cd) (w 0x68604381a1003a 0x10b401a81cd03b1 0x66c0d08a190402 0xc9c02280b1020e)) (q (w 0xea2058c0f901ee 0x2864225846f09d2 0x68601a81cd03b2 0xc9c06f810707e1) (w 0x28b40cd82008747 0x30fc29783270746 0x2c40d0844908de 0x3dc2978327008a))) (q (q (w 0x132424b40b181f2 0x80621d8419095a 0x37c1d1c19b1459 0x328c0f743a9864e) (w 0x307c03381d10552 0x1124100846f085a 0x4340068045003a 0xfc629783a907ce)) (q (w 0x27d4486864112d5 0x18541f881a10836 0x342e28327008a 0x4341f380f901ee) (w 0x28ca0d0c0b10a5e 0x8cc0338035085a 0x112c1be834f0456 0x31d21f8ca1907aa))))) (q (q (q (q (w 0x19c01a842d090e 0xa0410482a9039a 0xc9c02283f10542 0x3429783a90276) (w 0x82607c80f7021a 0x11ba058c0b10342 0xfe421682090402 0x41c0e8820700ce)) (q (w 0xd4224894905c6 0xea405883930506 0x43400683e701ee 0xd619380450a5e) (w 0x13a4058c4b50cc1 0x10b4239846f0b8a 0x3dc390806681ef 0xea414186770726))) (q (q (w 0xd408b80d501c6 0x19da07bc045064e 0x38c1d482830892 0x114193811701aa) (w 0xb7a07bc0f7006a 0x161400682771882 0x1714139410d803a 0x1d2439a8561138a)) (q (w 0xd408b80d501c6 0x68607b8045064e 0x7460e681d90029 0x7441d4810d0341) (w 0xc9c01a87910332 0x3540e88039008a 0x6640228327022e 0x21ea01cc0350f22)))) (q (q (q (w 0x220443f887708a6 0x106c054850b09e2 0x132c2e2800d08de 0x2e401c8a4d09aa) (w 0x114193811701c6 0x30aa01cc0f7006a 0x19c207bc039006a 0x3dc0e885290892)) (q (w 0x1e4406a81990072 0xd41938045022e 0x1144508210806b 0x17dc1fb4039864e) (w 0xd6297803481ef 0x84410782a703a9 0x21fc2a78872821b 0x7cc23041a18c82))) (q (q (w 0x23bc3158059048a 0x7562aa871283a3 0xd2a0ecc5f917d9 0x15cc41241f3981e) (w 0x81e30b8a4e8403 0x82642a85591091 0x83e41283b11095 0x227a139c42710c9)) (q (w 0x290441742778f12 0x2ae430b82348503 0xd240be8022846b 0x2ecc4174023869e) (w 0x18fc4174283903e 0xa9e1ac832a8543 0x11fa154c9dd1061 0x14fc57d82df898a)))))) (q (q (q (q (q (w 0x2d12050c0070142 0x2ccc325432b8146 0x1aac19580cd0596 0x51c254895d0d06) (w 0x1d3c3288507049e 0xdc38b42cb89e2 0xa8e19082a2806f 0x227a195c0c70a11)) (q (w 0x31421d4c8750ac2 0x278c4ac865504a2 0x336c3348a090782 0x5c37680290e92) (w 0x1e921f8c013002a 0xbec1908b9f12de 0x19d456c81a305d6 0x2a644ae81b905a6))) (q (q (w 0x13cc27a80b9028e 0x143412783530c92 0x108c4ac86550a0e 0xa43a48cdb084e) (w 0x4c00a80170dda 0x10ee4ee8ac48847 0xcc3ce800d0219 0x1c7c193843b0e1a)) (q (w 0x43600a80170026 0x3411b82550419 0x173433383a50692 0x1c3407e80330f3a) (w 0x10ec5cf88b90e1e 0x5c0098015158a 0x15bc00f420d821a 0x199c5628665074a)))) (q (q (q (w 0x1c34106872b158a 0x10ec5cf88b90e1e 0x5c0098015158a 0x28ac12688ae803f) (w 0x271c24c82d50ca6 0x7c1c1838106a6 0x4345b488b90e1e 0x1bb40148b9f0566)) (q (w 0x2b1400b80150026 0xc0c39b401f95b2 0x540098ad9003e 0x108a00fcacf002e) (w 0x19dc4e38ac5139a 0x1a440098017002a 0x2e7c5c5801f006a 0x2b140098017002a))) (q (q (w 0x2b1445c8b9e8053 0x344818314821b 0xcc3ce85730e1a 0x7c56286770642) (w 0xce00b80150026 0x6741fe86a50cdd 0x19a41f883a5148a 0x19dc4e38b9f0642)) (q (w 0x1c3c1be8029158a 0x54009801f021a 0x2e7a00fc033002e 0x2b1400f87a51282) (w 0xa627889d8803f 0x1cdc019c6451361 0x2b4400b80150026 0x131c2e14013803e))))) (q (q (q (q (w 0x4c4ec40158cca 0x4c32389b08027 0x1ea400f8ad1173e 0x51c12780888027) (w 0x194200bc2d905aa 0x17a442f401f8bea 0x4361c4865c8113 0x144428a84b70f91)) (q (w 0x8de12982b0841b 0x94e402897b0fd5 0x21d218ac14b083d 0x1fc00943f18ab2) (w 0x307c102407f8102 0x1fa040c321148a 0xc34418407d80fa 0xf34009407f8fd2))) (q (q (w 0x107e1e68348840b 0x2262211c57310cd 0x97c0e9443b9962 0x12b62d18a86892f) (w 0x67225ac233069d 0xacc3a5412d825a 0x13561c0834a833b 0x196a28fcb150cf9)) (q (w 0x5f41e9452793fa 0x7420bec34f0692 0x4820e8c65f0bf6 0x2a9c31441218286) (w 0xb740a58b308a7f 0xc645c285b111a6 0x192418a42dd8192 0x17ec16e850b1262)))) (q (q (q (w 0x4a16ec0c90632 0x34218ac61f0c42 0x3460818105013e 0xff420182790561) (w 0x9e61cd85268207 0x126a158c5ef0ff5 0x1b5c37f80750afa 0xb9a1cdc4c5043a)) (q (w 0x233c43a42e7833e 0x211415a881a8a4f 0x1fdc27887f48b47 0x17f63b787e88beb) (w 0x56412e82e10739 0x20241d8881a82b3 0xb860c9859484bb 0x23ac2ba84f9023d))) (q (q (w 0x1abc34e867500ae 0xe3a08fc6ef0de6 0x13fc2d9439d86a6 0x20aa27fc6450ca2) (w 0x267433046158566 0xe4c17181b90c8e 0x227a30ac615102a 0x15cc3ee46178cce)) (q (w 0x18f62b987f68c43 0x227a12ec25d1009 0x259442d415382a6 0x153c2ec467190f6) (w 0x6600c813a8bb3 0x3aa09dc01b0275 0x27403e401b8036 0x2ce059807c813b))))))) (q (q (q (q (q (q (w 0x1f2075c13700f9 0x35c03e40d581aa 0x34e069807c81af 0x1f2098c13100f9) (w 0x37403e412b8256 0x3762b0865680fb 0x74209bc5990a7d 0x19243ab41d180aa)) (q (w 0x30c16c453f8c8a 0xb2c3a646578572 0x19de2bc8bcc8597 0x1a462bc8b530b21) (w 0x2c6a0cbcb53032d 0x17ee2fd8367038e 0xcaa376cb471975 0x1cc23f46ef8ad6))) (q (q (w 0x14f429d80a10246 0x14fc58a40a189e2 0x16ec17a4123837e 0x2f4285447f8c8e) (w 0x16ee2d78b408a7b 0x325c40380350fa9 0x20cc4208303061a 0x2fca37fc8410612)) (q (w 0xacc5b6470d8afa 0x8e412b470f8606 0x95e4038841103a 0x143422f80c9007d) (w 0x1a1c4ae84ab094a 0x7140e381bf14b2 0x109c32285b7129a 0x1c5e01286648e27)))) (q (q (q (w 0x25740ec81c70b71 0x2d40bd813a8e3f 0x2d40bd8018816b 0x1c862f787e0816b) (w 0x1ca6140830b0f0d 0x17bc42f472b9002 0x1cde2f7886c8e6b 0x180c3de86ed1105)) (q (w 0x1ca415847498bde 0x180c3ad42b18e56 0xaf42d447298bde 0x1cae2ac82ca8b53) (w 0x4a3a5c5ef1105 0x20f23b7c5830b02 0x18043c187bd0522 0x4d41a5477b8bde))) (q (q (w 0x2b942ca43cd879a 0x1c1c666478393c6 0x15e4376869d0ace 0x1e0e04c891b0f06) (w 0x1bb42b381430ca9 0x180c3de878316a6 0x18043b686270bde 0x9dc3a5891b08a2)) (q (w 0x1d2c4fa8bdd0c9a 0x1d2c4fa88fc8edb 0x1ba418681048f13 0x2f742de866708aa) (w 0x2b2432a8597028e 0x15e43a485670322 0x1ef44fa8bdd07ae 0x9dc04c85ef0f12))))) (q (q (q (q (w 0x1d2c3b6864d0e6a 0x1e2632682770cca 0x1d243268a090501 0x278c13b89f517ba) (w 0x27d447e874b0c9a 0xa063a5876d0e6a 0x11744e688f10e6d 0x133c37487450d8e)) (q (w 0x1dec3de8a2b1592 0x199c2f786030e52 0x110413b80990af2 0xf5c30085bf0b7a) (w 0x1db4326873517ba 0x1e2439089f50e96 0xa0632687870502 0x246c5fa8cc70e51))) (q (q (w 0xa041578bd90c02 0x16ca140c64d04ee 0x257c41142af95fa 0x225c47388908883) (w 0x33c002858688bb 0x17be09a88d88b0f 0x151c2a584d10025 0x16da2f7c5ef04fa)) (q (w 0x26c446547218842 0x1f441cf862b0ca6 0x24bc55b85f70b32 0x22e444f888b0282) (w 0x110c36a843b15da 0xa4c2ff898c8283 0x10ee20d87708527 0x259444c45ff8a22)))) (q (q (q (w 0x1cd65fd888a8e53 0x21ea39bc5270c95 0x51c08247458ae6 0xa5c1bb47498286) (w 0x1a5c34986e70d16 0x91c59981c0852f 0x71418b829713ce 0x141458188c2852f)) (q (w 0x10243d945058ac6 0x219a3a5c6930cfa 0xb42b785311266 0x14641e885110a96) (w 0x1d2c2aa81931102 0x141443a89bd0572 0x16d44b681c7037e 0x126425b881b175a))) (q (q (w 0x303c1c4859b0a92 0x224c2f3826106a6 0x1e4c13186590cba 0x215c44e88990f96) (w 0xd4410a85d284c3 0xf840a683a5023a 0xf462cd85e90326 0xb241e88a490e95)) (q (w 0x6fc0e382b9059a 0xf9414786328593 0xda401081930856 0x1b7c3798a490e96) (w 0x71c59b86810016 0x102c2f485b5037e 0xc4c4b6859b0c96 0x29454a82d687a3)))))) (q (q (q (q (q (w 0x1f2c3c9864b07a2 0x16d416483130b36 0x1f2c3c9831312da 0x206a164c59b0bd2) (w 0x215c44c82c9021a 0x4363398261113a 0x19cc08682631125 0x9861c58a22821b)) (q (w 0x25745998a650b65 0x6fc46182610abe 0x22643e587930bf6 0x211444e8aa112c2) (w 0xd5416b80c310ae 0x2592164c84510ae 0x226432c838b8bce 0x14521e8c8670ce6))) (q (q (w 0xb5c05c84998a56 0xf44282c85706aa 0x2eb42d182c910ea 0x2114339889d1036) (w 0xaec41842c9821a 0x140c340ca710c67 0x158c14a8b308a07 0xb0616082c308d2)) (q (w 0x17a429a84930f09 0xb0e449859b1132 0xb0a234c4dd15dd 0x10843c9800b0e0a) (w 0x1e3444542c389ea 0x29c423482c30346 0x16d464385030582 0x224c43a85e90b36)))) (q (q (q (w 0x1f2c3c98b990536 0x211442b86731132 0x192a0d1c2c9021a 0x2204278829b8e72) (w 0x131c29d42c18346 0x1762161c4450986 0x18cc16045038aea 0x47a086c10d108a)) (q (w 0x18ac204824300b2 0x119c53588e7052a 0x1e4c44587850f1a 0x166c44c85e90f96) (w 0x220422884691126 0x2e6464388931132 0xb2442b8673021a 0x2594433410d8346))) (q (q (w 0x4341e8411f9132 0x227c2fb8728821b 0x227a0d1c10d1132 0x219a121c10d0d6e) (w 0x24bc1d4841b0fe6 0x68c121889f0e6a 0x302086c899021a 0x3061e5827f0912)) (q (w 0x17dc2958739055d 0x17dc08f8899113e 0x1dca08fc899113e 0x227c2fb811f0752) (w 0x1f14418411f9132 0xedc19d41a38f26 0x137449b8831108a 0x69440186290642))))) (q (q (q (q (w 0x192c27a8a59170e 0x2334373837b0346 0x1e4c4ae86930d2e 0x6e432683d70f96) (w 0x21d4210881b0b6a 0x31dc40141a38b66 0x16d40dc81a30386 0x206c08683931132)) (q (w 0x3941c741a3823e 0x916122862a8487 0x1a4c37889650855 0x91627e87cb048a) (w 0xa5617183210ed1 0xe4c0d18245080e 0x16cc08f810d1036 0x68e44c85b50372))) (q (q (w 0x62c36184671115 0x62e18c8793020a 0x2e40c584810fd1 0x1394433841b16ce) (w 0x14bc00684768317 0xabe18c8104848b 0x21d44618a59169d 0x139434580430316)) (q (w 0x71c314895d0d26 0x1e4c0d181c5037e 0x22642d985b50f96 0x3bc17a418b913a) (w 0x2264535818a8347 0xb0631488988317 0x219c20d856306fd 0xdfa164c89909ca)))) (q (q (q (w 0xaba1bdc8670836 0x11412241918322 0x1a2402181910fd2 0x142455686790a4e) (w 0xdec27e84210732 0x1e4c0e281bf1006 0x219c20d889d0f96 0xabe19182e28323)) (q (w 0x11a14ac43d0529 0xabc14a82e30642 0x206c086811f0726 0x139443382c90322) (w 0x106c0c582c109b2 0x22642da85b30372 0x13742b8858e808f 0x1f2c3c982ca8317))) (q (q (w 0x64643a889f0ab2 0x2ccc3a4824712b9 0x16e42da84251632 0xabe205840c852b) (w 0x192c3aa859d0a3d 0x6b411742c1856a 0xb0435d86d3024a 0x2d5403580690096)) (q (w 0xb6a160c2b50c96 0x192c16080c30b5a 0xad41b0855916aa 0xb5c18187a28583) (w 0xad416085010593 0xb064e187c306c2 0x146420d852b0119 0x23616087b10a2a)))))))) (q (q (q (q (q (q (w 0xad404680b90591 0x492046c7c306c2 0x69411742c180e2 0x327a117c5390512) (w 0x8bc35c42c995f2 0xd8432a8b55056a 0x24d416081ac845f 0x192c0928169193e)) (q (w 0x2d5415a85010186 0x15645de83610caa 0x1aac36b8587043e 0x2c5434186970d7a) (w 0x12ac04682b515ba 0xd8432a814916aa 0xa042e6836105b6 0x1d8a0d6c2b516aa))) (q (q (w 0xc6405d878b1666 0x27a4046864b035a 0x19540a48b550956 0x2ee15a836105b6) (w 0x2343558add0d05 0xd8432a8b550956 0xc64180882c835b 0x140405281ad019e)) (q (w 0x19540a489e90176 0x2ee15a836105b6 0x2342ae822f0d25 0x9341b086550956) (w 0x1fc20d6c0bb16aa 0x1bc00188ff12e6 0x5a416440018002 0x87c056812500e2)))) (q (q (q (w 0x1a0c35e82b512e6 0x12ac04686970dae 0x2d5412683610caa 0xefc09240038176) (w 0x140d2833b067e 0x192c00081ad0006 0x1a5c35e86d70b5a 0x93404682b50d06)) (q (w 0xd8432a84ab0176 0xd8432a856716aa 0x69429c80028003 0x195405d8c9f126a) (w 0x22940dd406f86c2 0x22741b082c70caa 0x6943c740018002 0x192c0378003000a))) (q (q (w 0x12ac34185ad0d7a 0x23fc5aa8655049a 0x2ec0468361056a 0x2ea401b40018002) (w 0xde09785ee8007 0x123c1c083cd0025 0xe06080030912 0x4a037c321126d)) (q (w 0x1642038c48f1692 0x2e9414c408d9302 0x2ee1408650815b 0x1442060c2810ca5) (w 0x109c22f4169885e 0x1f1c472875a834b 0x18b43df861300e2 0x13c0258093009a))))) (q (q (q (q (w 0x244036806b00d2 0x15142a3813508f2 0x12c12c84b08097 0x1ed42a3812f0a8a) (w 0x1eac2ca856f0ae6 0x1e8c04780930762 0x4ac033404b8f96 0x13e33387ca809b)) (q (w 0xc9c48f404b8096 0x12c1d2804e80d3 0x1e9c45c87a28097 0x1a2025c7cb0096) (w 0x2944021404f855a 0x15a452e40438096 0x1ae3368a6680d3 0x19a036c08302f9))) (q (q (w 0x8ac0988127090e 0x1d3c41c40718466 0xafa047c8371086 0xc44914091857a) (w 0x23ca017c77f005e 0x145a018cbaf0d8a 0x38c5fe8c1f0866 0x2cbc3fa40938a62)) (q (w 0xd41c9880106a6 0x17d453c40e38126 0x2562095c7f50fee 0x1ff430988010562) (w 0x4ac46487fb13a6 0xb8c0dc86c5092e 0x38c04987f50646 0xb9406a80b9006a)))) (q (q (q (w 0x1fda095c0e30646 0x12c01787f50e56 0x1fbc1b286ec835b 0xa040c1834302ba) (w 0x1954328824f0bce 0x12c40184530ffa 0x200c38b8561005e 0x3f43fc8599035a)) (q (w 0x4ac04980350fea 0x1ff44e987fa8127 0xe440dc8613071e 0x38c049880105c6) (w 0xff2049c0350646 0xa8432a40e39332 0xc2c1c9882f06a6 0x352095c3e70126))) (q (q (w 0xe3c41441ad839e 0xb8c06f81b913a6 0x24ba0ddc3231292 0x20ac0dd882f0542) (w 0x2d4c090421f97fa 0x114441381db0f06 0x12c017824f0c4e 0x2e428684a90243)) (q (w 0x256432a825105ca 0x208c07e882f0542 0x87c309830b1062 0xc8c1eb812b17fa) (w 0x20aa049c0930616 0x4ae1c981bb0c26 0x195412886010241 0x208c07e883112b2)))))) (q (q (q (q (w 0xf5c5fe82a1043e 0x4ac41780350fda 0x4ac417865506a6 0x4841f382a08243) (w 0x9d41fc41218256 0xe3a095c3cb0692 0x8da0ddc3930722 0x27d42da421f84ea)) (q (w 0x179c1c982e30372 0x8be5ff83230376 0x47a11bc37d03d9 0x9362b7822f0cca) (w 0x506049822f0281 0x14a4006810b08e9 0x8dc009410b8a5e 0x284c085844b0282))) (q (q (w 0x8bc191866f049a 0x8b407541418332 0x4c1e5827d0692 0x8de1be84490896) (w 0x309c075810f1881 0x88c118822d0e46 0xc8c1e5827d0692 0x42a116c37d006a)) (q (w 0x42e3b7801309d6 0x8b60cc8237045a 0x14bc294810705c9 0x11cc1d08c6c820f) (w 0x307c172852f021e 0xb9214cc3e70646 0x43c25b864307ea 0xa64276847508da)))) (q (q (w 0x14bc191810b054a 0x42e006822d0332 0x14843ac8be10a8d 0x8b40cd80350646) (w 0xb8a14cc199001a 0x307c158c067039e 0x60c45c8baa857f 0xafc2768245096e)) (w 0xa6408780d50ed2 0x8b4085843d0892 0x66c0cc8141001a 0x42e09080350646))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389091381),(1,8707921669112817213566),(5,1842008533760098310),(6,1908955),(7,382836208453361689),(8,106663500783767),(9,13825851550),(10,69825901223974),(11,20605244905499224986651398806052306960),(12,981874339568910491),(13,954870335467126933),(15,68726658138189),(16,3136239257296285614109),(17,1076465876675813546),(18,56631426277455),(19,1053958869426716765),(20,56630956433458),(21,1139541013624791229),(22,98966449619093),(23,7),(24,9334908288042718789780),(25,56630419316777),(26,905329640121639065),(27,120409141239965),(28,70125113998057620156784793),(31,145138219417609),(32,145140366901257),(33,2804229382568962916361),(35,131949851934818),(36,13423018121),(37,17),(38,7527145383217088184475),(39,8892235973167320187033),(43,1842014031989407760),(44,7248076835),(45,116561924366499),(46,307032101584111000490510352400),(47,76473450290568017609162921),(51,13691617436),(52,68725181661261),(53,139104396075201),(54,864794495098896543),(55,869297544567791780),(56,8670884048183659585691),(58,14942214005766452543494),(59,1135035763185762397),(60,752701396206807393104721936416),(61,292766415130648598),(62,959373385405841557),(63,83571340419129),(64,959378883769442473),(66,122060489220291),(68,1053952271551668296),(69,139104060186811),(70,12396716471273719922720),(71,9298140914429096067130),(72,1787965339641208838),(73,7416460411875393216569),(74,267426181461682414784704806918),(75,954862087989067925),(76,8523669551),(77,131955422773452),(78,13020446739),(80,30146615845181663144001649294737274715635636731925),(84,138554572963924),(86,11216192389155744219176),(87,12212032834112997130280),(88,1139542661147508924),(89,106663500800149),(90,119857237680279),(91,77682376290324982141395107),(93,15704498268),(95,6308864032),(96,15704498236),(104,683368291194011359987143745544),(105,873787398689071253),(106,873797844385079445),(107,959373384130699413),(108,3136320327037581959197),(109,9445818463006825767088),(110,68726725189692),(113,77378373745326614821986398),(115,58337681405931763935813792),(116,116558635663509),(117,986394983572717723),(121,1252017190694215698),(122,11216129343709770006568),(123,8389533787),(125,999917877820874904),(129,633897842784581568847280406688),(131,549706133270901908257386012825),(133,66196105084312823245512825),(134,16107700350),(137,7416419872882147139732),(143,16913399934),(144,905329640121507894),(145,46733002711075),(149,7121289991998519238816),(150,828761848044306584),(152,873801142920011931),(153,8892389092256921264297),(155,62129655570511),(156,138554572963942),(157,981891931754954907),(159,119855290990651),(162,6166129846188831387078019269328925),(167,10805797016),(168,58035486844501409379057812),(169,138551351017535),(170,138551351042172),(171,918840439003750548),(172,864795044787560597),(175,1182062007975449688065839053446145451065827346),(176,252231819058225183),(177,139101912703085),(180,118761551634627),(181,698225990808482368784529850389),(185,76473450290566917829034137),(186,954869236425367636),(188,1080947481573720121),(190,864794495098929322),(191,98530959562815136665755677),(193,8892393622247377756318),(197,62128581730383),(199,3136239257294674796552),(200,1135023662786371608),(203,10625896578795964694552),(206,382836208453320729),(207,1062978718233215141),(208,138553096568925),(209,2066283061725316194323),(210,46734613487624),(214,7158151947250690105493),(221,1139539911294492825),(224,64469099436978589936927293945808093200),(229,55617229322867031479206024),(232,4169428056161606926352),(233,94569275629730),(234,51683153649689),(236,1747458785141817360),(237,6912598057),(239,6912598051),(242,10846928735012546469922),(243,10847144912193109418018),(245,11275657378),(246,9445602263834016809135),(247,11678310562),(249,1139522868662984858),(253,752701396169895883961522225160),(254,752701396169895885061033869320),(256,119855291031606),(257,138550948388988),(258,927847638929727662),(259,864723567806701606),(260,9298113881829974696000),(262,1067471873238204571),(263,981890280406597695),(267,441390150434840597),(271,131953275003048),(272,76171182144862937220243660),(274,16108085407),(275,59380809392202),(279,139101174407321),(282,12886425663),(283,66196105111341019824562334),(284,12483723315),(289,9335110964320071491733),(292,463921344321953817),(294,1080986519068909721),(296,8523579471),(297,810740298816208948),(299,837768490764419092),(300,1067459227311104173),(302,105565196378164),(304,2292140091872049930596487083982854),(305,140754468823227),(307,1080969470866358308),(310,265743167897608237),(313,1135017065582338117),(315,138554169606253),(316,9445872508402115453085),(317,1400999),(318,103366643802266),(319,129758144315567),(320,15704498285),(321,1135012671696379958),(324,1787979085415464966),(325,314467600464921142178225569820),(326,138554169589859),(328,314474551788383930695033159686),(329,563012080727597097),(330,147014112851253127832845440152536145264646),(331,92798869817092240945047963482829686530801754714537990),(333,8456388658),(334,11216124835161333678124),(336,138552692940854),(337,869297544567824553),(339,14499483151245609754640),(340,745526),(343,4631060530),(344,7527118359970660507804),(353,98530848909374491195924546),(354,1866192156314731762236830576148486),(366,2454451369437390678971206657507334),(367,12175328522440708546626),(368,51682415747101),(371,71335294236807156456661140),(379,4464404833902042333206),(380,571989591960371222),(382,12886376505),(383,810713907450011689),(386,463906499706937385),(391,12027741060702692507698),(392,210471569741583152412398583814),(394,132507192090782),(404,7859177769894965215396),(405,414377900465430553),(409,815247751231381667),(411,128657827389637),(419,53880633597987),(427,67103463509295200856350878),(444,139104060137653),(448,112163139592379),(450,12080406580),(451,112162871140533),(453,15905726537),(455,139103993036956),(461,172879228499638258845803380607088704225286),(462,139103992774717),(463,6577430605),(464,14228742341),(465,534850852614991881575043637396),(468,138552693211229),(482,128655746392170),(484,122106156644342787438133278),(486,986394433884217503),(487,13893099706),(492,572019281391910977),(499,117111478722713),(500,72846562344924367744917689),(504,954832398624464987),(507,8389492827),(512,12885942392),(521,1080993668713373901),(522,119860593516741),(523,13624737991),(527,869298094726267039),(529,109957538865224),(538,112163609419970),(539,69825095802935),(540,116561924366530),(541,13221331051),(544,954825250590761014),(545,138554572750906),(546,1468216364308684866),(547,139104328614076),(551,12080996517),(556,954852741670437013),(558,1135039063197188138),(560,188182603630526434778720469008),(562,16913399928),(563,62129655570479),(564,7584178255),(565,60755311598650549368701076),(568,3320792278522405650501),(575,3800475174583698645014),(581,1085498367852109997),(585,1486237360290619461),(586,116561655349317),(587,130303403532450),(588,14295834772),(589,1486240109874995269),(591,99740328162840927497895978),(595,12819161250),(598,56630956286002),(602,1058449279075770522),(604,1080992565509857332),(606,14647093112288856678418),(607,846777897163325477),(615,14462675234789779685392),(618,918840439607877786),(619,12885884991),(627,12396716465226540220488),(631,292763114783580182),(637,14757800629119163580434),(639,68726725189715),(641,50033483849759),(642,527423212342124842519923957810),(649,14351972229807048187922),(658,7584178249),(670,382851052866838547),(671,382851601817575460),(672,127961291594075644193300841144209903845382),(676,1080994218401947820),(683,50033483989069),(701,8523571279),(708,139104060276917),(709,58830784749615),(710,69825297129519),(713,102263105192030),(721,102266662010931),(722,65288857276735698156839048),(723,92367097372725),(724,58829375463459),(733,29924345512703687286759474),(741,3800470667685804834863),(743,14295441556),(746,3680028592285670980589248279334514784429506594),(749,70125113998057619821199513),(758,1053937981793280162),(765,508942495779299373),(766,138554572472344),(767,118761550872683),(773,8855274886488088051750),(775,932356736383549611),(777,16980517057),(778,9335133471322823065651),(779,16912449598),(780,292766415063523350),(781,58830784684073),(782,18611098680633183853303487112298045446),(784,981868290174083096),(785,1080993668713267402),(786,1058450378587398298),(796,38388006882171850152181766),(798,981877086267105320),(799,116556621914166),(800,119860995530845),(807,954862088324022309),(811,382836758209134611),(815,62129319616557),(817,119858848063540),(824,1080983770759004250),(826,1751936541212688390),(827,69825162633241),(828,1769950939722170374),(829,216060678782982),(830,1787965338231652358),(831,1805979736741134342),(832,69276413870139),(833,1805985234970443792),(834,15089787958356128956422),(837,3252489),(838,118781131205215471140249616),(839,46734747541533),(840,8523579423),(841,1783467236833591312),(842,14794640053176776130566),(843,1823999633479925776),(844,14647120164676906270738),(845,11879194704),(846,14351918195407746891782),(847,14610172612439680614406),(848,15052948534298516406290),(849,1053947873505157184),(850,72844901930781155104465056),(851,314460346836157933512206549008),(852,3252501),(854,3350805),(855,3186987),(857,3252503),(858,1765453939715137602),(859,131949852074093),(863,68725181521973),(865,34155142983842989261160454),(866,11476992165),(867,3219749),(868,12483084382),(869,3252519),(871,3219755),(872,3219787),(874,16913399862),(880,3219821),(884,1582186424452580546205703156662278),(886,2576175535806301234237103791013894),(887,562996688168656921),(888,3252549),(890,15287846159383145326750455755580768262),(892,3252551),(894,68726054101069),(895,905325783575633975),(897,14462675240287337824262),(902,69825095802911),(903,572023676820955167),(904,58830784872486),(905,25692736155119017483436038),(907,69825901379663),(909,117111613096084),(911,117269973809090646937665552),(912,53881774563364),(915,131957099700278),(917,4612095892724333543430),(918,9298059801251386400804),(919,292768064398073885),(920,8389410861),(921,1135035763185918012),(922,8456601668),(923,981901275455832114),(925,270246767524986915),(926,292768064398008357),(927,2398355983549021437997),(928,34155954762171725704724486),(929,1080969472209035328),(930,1080983765860089951),(931,6107603017),(932,274750365541539848),(934,68725584338964),(935,68725584339004),(936,1071985918628880557),(937,50583239802947),(939,3615944675205281366052),(942,1135039060378640448),(943,138554572701748),(944,65289853509026811628535944),(946,1157557611157856458),(947,12080971835),(948,11275321414),(949,111607678853218),(951,14967070894),(952,7248633924),(953,138546921701468),(954,105565599555678),(955,59380809392170),(956,1080969472209035319),(958,128651317190724),(960,15905644612),(963,138554169557101),(966,7181492262),(968,65289410719595254227607702),(970,122609439637699),(971,58337681405931764137025688),(972,81919790981188),(973,534852968530387177593910796437),(975,98966248038457),(982,116560715833428),(983,16912449606),(985,7584178250),(987,8633977048683709636666),(988,116561655300165),(989,1468225710895726663),(992,3959857193),(996,112161730027669),(998,7181082669),(999,756688308402659385),(1000,6912663599),(1003,7084306412612870471737),(1017,14295834820),(1059,1080962874736508985),(1106,98964503207993),(1107,1135039061720531028),(1109,1071986469458452675),(1110,14462598659850004201478),(1112,1416237530068035119544846523000344142340554758),(1113,255039224581488759049782706192),(1114,68726725025845),(1115,68727060570165),(1116,8523309111),(1117,869299194237984922),(1118,139104127639708),(1119,684613118420525111),(1120,11073847394),(1121,210470662604424519479910858758),(1122,140209296686012104765858015539239839727622),(1123,1724207854496467083467676778102790),(1126,1769956437951479824),(1128,1071985916682657955),(1129,544964694386090003),(1130,3800308533151081578537),(1134,59378191736873),(1135,130305752391836),(1136,7181254698),(1137,12886425727),(1139,7584178218),(1142,8523333663),(1143,7248601124),(1144,53881774612516),(1146,562982392772861988),(1147,1153060608667033781),(1148,56631426179139),(1150,56631426146377),(1151,8389353532),(1152,139101912703165),(1154,8523571262),(1155,14966841471),(1156,118761551667395),(1159,1139515171880214682),(1160,68727060881444),(1161,122608432963758),(1162,118761551667401),(1163,139104396091548),(1164,1826943),(1165,1040463),(1168,843814),(1169,6912786470),(1170,843846),(1172,8523472958),(1173,139104395731125),(1174,252231819259576340),(1175,8389533788),(1177,62128715800608),(1179,869297544769216676),(1180,8523489359),(1181,8389533756),(1182,69825297129527),(1183,1058450378654703779),(1184,8523358263),(1186,6936818014670272815186),(1187,50583239729188),(1188,1139516820946329748),(1189,2693476858882863341588),(1190,59380205264969),(1191,68727060914268),(1192,139100771754093),(1193,68725651284021),(1196,8389492821),(1197,414377900465627161),(1198,1747438439814627344),(1200,544971292999589924),(1201,265743167897444377),(1202,7584186441),(1203,292764765124861984),(1204,1085498367852232860),(1206,7584178244),(1209,8389484604),(1210,7181344845),(1213,56629546901545),(1215,14295400517),(1221,68726054035529),(1223,90718098825319),(1224,8855491096660711178348),(1226,8389484580),(1227,16980475965),(1229,50583239802953),(1231,51683221053465),(1232,252230719546662932),(1235,53881573138485),(1237,6912663587),(1238,8892402629444485013660),(1239,62128715956297),(1240,56631425949737),(1241,6912663593),(1244,59380540547113),(1245,65289853013548929068187684),(1247,544968543952085028),(1248,7181492294),(1250,70125667485961969869537416),(1254,959372836052836505),(1256,69825297080375),(1257,7584178212),(1258,8523358267),(1259,50583642480713),(1260,6912884786),(1261,50582904119321),(1262,1040475),(1263,116560313409685),(1264,544969643463712790),(1265,8389378077),(1268,270248416993779748),(1271,128656686538949),(1272,1153060608599883932),(1273,53881573171253),(1274,1917027),(1276,292766415130648614),(1277,59380540809289),(1278,131957302050973),(1279,12483231838),(1280,12885942331),(1281,51681408819221),(1282,11953976594708134690852),(1283,16107839691),(1284,8523276319),(1285,1058459725174702275),(1286,11476541547),(1288,1153060608667033787),(1289,131956295295185),(1290,1062978717293699247),(1291,252231819058356271),(1295,8389492813),(1296,68727060914236),(1298,50583642480708),(1299,132507057873052),(1300,139104395731131),(1301,8389042205),(1303,172884213124892478856734277625938861752326),(1304,77378373745326615895974041),(1306,1062978717495017630),(1307,1564799),(1309,292768064666509337),(1311,53881774465043),(1313,92369178271801),(1314,959372835851509917),(1315,102263105044574),(1317,8523808827),(1318,8560293671679284551816),(1319,279255616248537126),(1321,98967321780281),(1322,1024077),(1324,1751946989861617670),(1325,14227890260),(1327,5704925261),(1328,1135009369202589759),(1329,188186230407953749620159610896),(1331,140754468823233),(1332,58830784667689),(1333,925773),(1334,102265051635863),(1335,981897980142665818),(1336,7181320242),(1338,8053833787),(1341,1080992566852010065),(1342,58830784749609),(1343,51683154042953),(1344,14295793817),(1345,837761893560393765),(1346,13624737989),(1348,58829979541554),(1349,30830486434547406045691932),(1351,14630772856),(1353,307042983687591149205452980240),(1355,1630311),(1356,46734814511125),(1358,118761551651016),(1359,1769965786551910416),(1360,382838407678042141),(1361,1135039061720694877),(1364,6912548899),(1365,46734747705364),(1366,50583239565331),(1367,68727060471853),(1368,14124629614399364414538512644219994118),(1369,15704457315),(1373,68726389317673),(1374,1769961388371099654),(1376,1801489334609272867),(1379,128654940856372),(1380,8389091357),(1381,69824290562080),(1385,13221372011),(1386,118479416146543790858043398),(1387,270246767524896803),(1389,544971293200973849),(1390,8389042221),(1391,8389091373),(1393,508953492304863273),(1395,128650914185266),(1396,8523309103),(1399,7584178256),(1401,62129588052009),(1402,688313402259158521320900329490),(1407,7583957037),(1408,14295867593),(1411,252231819058339862),(1412,69825095753783),(1414,869297544567750809),(1417,235231579674516340720154148880),(1422,7890050474113739166037813344993286),(1423,8744810636617775857818),(1424,1342104577746755623),(1425,382851052867067929),(1427,959370087072440473),(1429,68725651284013),(1431,8389304380),(1432,210470662272369615354256818182),(1433,213861655527430),(1434,210474893807931214330339803142),(1435,59380205002793),(1437,571987942156083236),(1438,32946623168244965777489940),(1441,445903097857089556),(1442,563000536661114930),(1443,8389451853),(1444,1085497268340482223),(1445,8523276335),(1448,292764765661839405),(1449,8523096095),(1451,292768064398032925),(1453,8523309087),(1454,869299194237984938),(1456,188186231035255650212670308368),(1457,8389533781),(1460,4685725226541284319257),(1461,69823149367319),(1462,571987942693027871),(1468,69825095778335),(1469,68725584134173),(1470,68725584175133),(1471,2292105426830756147329336514576390),(1473,8389140525),(1474,30789882634260),(1475,188186834760201105790816354310),(1478,918840439003775129),(1481,130305551278274),(1482,51682751291421),(1483,292768064330965030),(1484,140754468823221),(1485,3505300244508449407032),(1486,76473450484245892672528553),(1490,8523227183),(1493,128655344074810),(1494,864790092958343225),(1495,1139515171880214698),(1502,68725181423645),(1503,68726725238869),(1504,14462751801482010001480),(1507,14646948997100780822546),(1509,490928097672495149),(1513,62129655504975),(1514,105561639927871),(1516,8523358255),(1517,562985691307679776),(1519,68725181521949),(1521,562985691710423069),(1522,118761551274137),(1524,70124486750212318741995656),(1527,828761844487045181),(1528,101167217483883),(1530,8523358239),(1531,11216124833512066236456),(1532,7315496992),(1533,7248601156),(1534,959372836119945369),(1535,139104060186805),(1536,869298094323474580),(1538,103915929772194),(1539,9335137999664885350570),(1540,463901551501918253),(1541,255041340828965974745089818640),(1542,269893900516243570783747801104),(1543,139101912670395),(1544,846777897163497635),(1545,105561236906009),(1546,105563317805113),(1547,441397847687356455),(1550,6107602964),(1551,112163139592373),(1553,9335137971623916118169),(1556,465521072037501322492722258073),(1559,864793391560179775),(1562,1000289404063883448084546781216),(1564,215506963595273),(1566,14295670937),(1574,1032230),(1577,1080992565509521460),(1578,1135039063197188164),(1579,6862999509327738798106),(1580,139104060276923),(1581,1135023666812919866),(1582,7822176154119836434485),(1583,102263105192001),(1584,999919526283018391),(1585,7181205540),(1587,15704031268),(1588,15704850538),(1589,139104328974523),(1590,120410080755861),(1591,131957099831356),(1592,138554170310782),(1593,139104060276929),(1597,954873080554692680),(1598,1135009372759720060),(1602,756666866986303541),(1603,131957099839556),(1604,102266662355070),(1607,68727060914224),(1608,102265185853589),(1609,918840439003709588),(1612,4464575970687882510377),(1613,1062978718233256111),(1616,954862085169905721),(1617,8707723493685574607012),(1619,113811936993429),(1620,1062960574142906404),(1622,900818889641361465),(1624,131953878622320),(1626,122608030015637),(1627,1053947874444656703),(1628,986407079945781434),(1630,999919527021469868),(1631,954868686602100820),(1635,8389140509),(1636,2576175533388375902615939944939526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e441d897b0fdd 0x12bc63641418ed2 0x14bc0a0843d08da 0x152a116c4ed001a) (w 0x9160318a6d095e 0x11b414cc43d0281 0xc8c1168115048a 0x342978121006a)) (q (w 0x32f4236422d89da 0xf3409582370ede 0x34276822d06fa 0x8b6032852f0646) (w 0x9160318c610a51 0xafe06a80110229 0x40c1be82990489 0x194116866f049a))) (q (q (w 0x14bc09080350646 0x8da081c10b045e 0xd421e8141079a 0x13ac509422d8242) (w 0xf34095876f0026 0x2eac45c8c70846f 0xa9431b8402848b 0x26e04d80130306)) (q (w 0x60e27584cd0441 0x88607c85830a51 0x8dc12281830135 0xc8c00e843908da) (w 0x8841f38121006a 0x42c0818c1f045a 0x21204dc52f045e 0xc8c1ab40858b02)))) (q (q (q (w 0x31c20c1c221183e 0x19a11bc7510cd2 0xe9414282371852 0x15bc12682a507f2) (w 0x4ac1f380350306 0x26c15f80850026 0x14bc117822d0442 0xc8c0858103183e)) (q (w 0x19bc0714085801a 0x18ec1fc409b823e 0x64444040e387fa 0x26c07183a50cd2) (w 0xc8c07e856f0207 0x177c15d8baa8217 0xd3c1d2863105e6 0x2d42e483f90806))) (q (q (w 0x37c12a825f04b6 0x3b417282e3171a 0xd4191810b0a52 0xf9c29781210126) (w 0x19ba049c085045e 0xfe42018ca30c6a 0x4c033829f039e 0x46408d80f901be)) (q (w 0x11242258463057e 0x8bc29783230126 0x88c0f582868127 0x112c0a08013016e) (w 0x1cda05bc631087a 0x2eaa085c2bb13a2 0x17844fa810b0692 0x161426882e304aa))))) (q (q (q (q (w 0x18c405b81070ade 0xd4191863507da 0xf9c04281990242 0x97c06d40b78556) (w 0x36e225810705c6 0x4c08383cb0531 0x2dc1fd80db0b0a 0x48401a83230556)) (q (w 0xd42e48199010a 0x24e049819b00ce 0xac202dc05b03a5 0x19ba05bc11501be) (w 0xf2c1fe83f9054a 0x50405b80f90026 0xb8a05bc323057e 0x66c03382e5035a))) (q (q (w 0x10f4224844b016e 0x14bc09080350646 0x326c63340b7845e 0xd3c20d83a107aa) (w 0x96c05a847307f2 0x4240dc825504be 0xb941718b8d01be 0xc8c083852901f2)) (q (w 0x21404983e70a5e 0xd3c1e740db816e 0x95405a83f90217 0xbac042806104b6) (w 0x11b4175805b0646 0x161452684cb0212 0x14bc01a832301f2 0x2dc042809307ce)))) (q (q (q (w 0x42c2c2405b81b6 0xfe415f81850276 0x19c12d8255039e 0x16c08a80df05c6) (w 0x36c042852f0646 0x293408782e480b7 0x36c02d81990b0a 0x21429783230126)) (q (w 0x107c14c852880b7 0x28d2030c52f01f2 0x27142e480e30c12 0x50421e85290212) (w 0x41a049c52f048a 0xd3c0498141087a 0xd419180610032 0x18c04283e70242))) (q (q (w 0x6cc117801d00b6 0x32a2030c32305ca 0x18e20d84b7095e 0x11b408784ed0135) (w 0x13b43cd409388e6 0x18c04985c90206 0x14842b7852f01fa 0xc8c0d980611802)) (q (w 0xf9c1178085006a 0xd40e981b900b6 0xc8c171805b00ca 0x222415d802880b7) (w 0x1954047887f10e6 0x16c1be83530342 0xf9c090822f010a 0x80445c883880b7)))))) (q (q (q (q (q (w 0x11a030c66513ba 0x1cb2023c88b0b32 0x18e4ca8873051a 0x22ca042c37d083d) (w 0x12c4ae408f8096 0x26e02588cc8127 0x15a05ac04b0d25 0x12c34b40578096)) (q (w 0x36e0258682816f 0x1d6017804b00e9 0x37e017804b0d29 0x38e017804b0d09) (w 0x3e6025802f0d39 0x40e017804b0d3d 0x41e017804b1159 0x19f2084c02f0ce9))) (q (q (w 0xbc33c410b805e 0x456017867e821f 0x18e2005c02f0015 0xbc3614119805e) (w 0xbc0258a2e8243 0x4ee02586a68257 0x506017804b15a9 0x60e017804b1561)) (q (w 0x2a7a0c2c02f0cf5 0xbc52c41918096 0x6b60178abc8333 0x133a0e7c04b1625) (w 0xbc58e41eb8096 0xbc38142018096 0x12c01788c48443 0xbc02588c28447)))) (q (q (q (w 0xbc0258b86845b 0x8de0178288845f 0x916017804b0a81 0x302a02ec04b00b9) (w 0x12c606424d8096 0xbc02588b084ab 0xa160178b3284b7 0xa1e025802f0589)) (q (w 0xa26025802f1991 0x2cd214cc02f0c39 0x12c188429f805e 0x12c5b042a5805e) (w 0x12c01780948557 0x12c0178290812b 0xbc0258b7e8523 0x70602581c08563))) (q (q (w 0x1a3215fc04b1525 0xbc37a42c18096 0x12c23042c58096 0x12c01787408593) (w 0x5e02580168597 0xb6e025802f118d 0xc46017804b1661 0xb720ecc04b03b1)) (q (w 0xa9a16ec02f0096 0x12c0e842a78096 0xbc025839a83a3 0x12c01786ec867f) (w 0xbc02586e88687 0xd86025871e86af 0xdee017804b0e55 0xdfe017804b0e25))))) (q (q (q (q (w 0xa5e025802f052d 0x986025802f04c1 0xa521c8c04b14c5 0x242025c04b005e) (w 0x3e4049402f805e 0xa5608480928123 0x24a1ccc18d01e5 0xe6e0c9818d0a26)) (q (w 0x294c3ff82ff1059 0x5e2f8801685ff 0x223c40983031051 0xf360e6806e876f) (w 0x1e321e7cba50c55 0x26a134c62b04d2 0x19440a58241093a 0x41c11387770ca6))) (q (q (w 0x1994134866702e2 0x9065e98664844f 0x2ebc41c4227844e 0x1b440834269901e) (w 0x15cc2a2887c87a3 0x2f9445e43d58ade 0xfd603e851487db 0x100e08186cb03c9)) (q (w 0xe8a206c0b70dbd 0xc5c4d043a3864e 0xe3c2448900862f 0xe8a229cbe51972) (w 0x2c04480446181c2 0x118e3b38461071e 0x82a226c44d1415 0x178c0cf81b50b8e)))) (q (q (q (w 0x240421884af01ae 0x1984288851507e6 0x95a06bc32714ce 0xd4c05c80d70ece) (w 0xfb4330851518d6 0x20e44ee884481af 0x31ac296846308a6 0x14b406b852d07da)) (q (w 0x26bc2ba82ca81af 0x1fa418c884512c6 0x184c445888101ae 0x6d644e88671036) (w 0x13e408583530e75 0x179c32580b50cc2 0x222c02385991812 0xc644b181b50aa2))) (q (q (w 0x222c25680d70fd2 0x220442285a31036 0x35a0dac613113a 0x2fa4644420b8c26) (w 0xc1ca83f307de 0x3402385e70cc2 0x11a001ca670c26 0x6d4045800d8bce)) (q (w 0x12430988990006 0x26e431e40038416 0x12a045c5350cca 0x71401e862f11a6) (w 0x22c42e87f909ca 0x259442e404b8632 0x3e432f80928117 0x18a42be842309c2))))))) (q (q (q (q (q (q (w 0x15ec04583cf0cca 0x14d431086648117 0x95e4b2880a836b 0x2fa2165c573148d) (w 0xfb61ca83f307de 0xfb4045813d071d 0x82c02481b50096 0x299c00182570b8e)) (q (w 0x184c209404b8c26 0x2b2045c02b1202 0x3e457f862d0db2 0x199c2bc8577077a) (w 0x20e427287c10cca 0x2b20dac85b101e 0x3e436c862b04da 0x1f045748b5b1236))) (q (q (w 0xc644b287d884db 0x1094049426d84da 0x2ba45fd8c0901f2 0x22145ad891b0632) (w 0xad413688610fc6 0x20d44b2883e84db 0x9b412b881487db 0x2594431425787da)) (q (w 0x179c12b826d912a 0x22c1c78661027a 0xc105861307ae 0xf5c4ee81b48117) (w 0x4ea0dac0030116 0x75453f82b51812 0x21ec482891b0632 0x1f8c4428745107e)))) (q (q (q (w 0x22c54781b510c2 0x198c309820b0006 0xe3a045c0030116 0x1d143324037806e) (w 0x31ac2f386710096 0xc0458383006e 0xe0c01b8a8f0c26 0xc2001c0030116)) (q (w 0x2914072808107d6 0x31ac53388bd0c1a 0x2ffc00140318c26 0x12e0728c92806f) (w 0x10d400e8081092d 0x1834072804b0a32 0x760018037117a 0xde06180cb0529))) (q (q (w 0x275a025c6cf020d 0x42045c8730342 0x42c380401b8036 0x1c342bd80f8836b) (w 0x7e2b2801e8417 0x23ba12bc1930b21 0x23da14acbcb0e7a 0xc9c51843ed8cda)) (q (w 0xfce03a86de87df 0x24f2209c2b3160d 0x109618483b11736 0x28ec05a809f0979) (w 0xacc16b873f13c2 0x77417b409f8612 0x10d635980f285ef 0xbc2229c5bb0a15))))) (q (q (q (q (w 0x1f5a231c1e3075a 0x129412a446d8f9e 0x163c32886550232 0x10742d9411993c6) (w 0xf2603a83c888e7 0x13f421386410a0d 0xa1223ac5f709fe 0xaec32585af0a7a)) (q (w 0x1bbc03480930556 0x13fc163805b0fba 0x21f423a885b0bee 0x28fa23ac84b0496) (w 0xacc28482db08a6 0x11d4407837305a6 0xaaa169c5f709fe 0xaf417842db828e))) (q (q (w 0xebc083405980b2 0x114e07880f8875f 0x11d643e83031049 0x11de2da82cf0ca5) (w 0xd0a23ac475101d 0x1f72240c5990e2e 0x21f4412830d187a 0x12fc54c449788ea)) (q (w 0x1276283850d0172 0xd43ee830d1049 0xd4c24e842710b6 0x68423a82fb0caa) (w 0x125c434887d0c9a 0x1c2c04644ab9096 0xf6c24e8057084e 0x195417d835306de)))) (q (q (q (w 0x2cac32885f70c02 0x19340d084750956 0x20921edc49710d2 0x21f41ed87f70616) (w 0xf6e48483f48617 0x11f413786d10441 0x199449c84a10812 0x25b43d985d30cce)) (q (w 0x11f62f4859b15de 0x52c12384a30555 0x28844a78c8f0c52 0x26a24bc8790bd6) (w 0xc841fd449d8c02 0xf2c10243fb855a 0x120c307804c840b 0x8c411580710026))) (q (q (w 0x119c0578492809b 0x25b42e8862b026e 0x1c632f8af30bd2 0x42a057c16907e9) (w 0x49432586bb09e6 0x2b5c19e80c302ce 0x8430c89f905ae 0x861d383550566)) (q (w 0x3fa092c2170a15 0x16d209bc18901e2 0xd0a0b3c1b912a2 0x62648d816995be) (w 0x20e210bcac916b6 0x4fe4408233027e 0x1894112838d0031 0x1f7200cc8d1127e)))))) (q (q (q (q (q (w 0xd4c288852d15b6 0x177c33084d3082a 0x181c425820f0bc6 0x20e2112c87d0c26) (w 0x209411288b90032 0x199200cc13f1102 0x28ac1a1813f8af2 0x199a112c91b15ba)) (q (w 0x8cc5ae820f841e 0x2b241a1438d9102 0xe3441c8adf16b6 0x220448d8225101e) (w 0x6643b801910fe 0x22020b4cac902d1 0x6600c83a50cce 0x22042e688b9092d))) (q (q (w 0x209416383d710fe 0x2834134438d90f6 0x220433388b9074a 0xe3443d8825058e) (w 0x22e415542699256 0x25cc4ca85670496 0x220400f85cd0176 0x21fc41282c707ae)) (q (w 0x59c49b401f84d2 0x220443b859900c2 0x26cc3fb40618642 0x186412887700c2) (w 0x59e28684270119 0x21dc030816910fd 0x29bc093896882d3 0x2d7445d8231009a)))) (q (q (q (w 0x7c43c8205127e 0xc840e9412786fa 0x74e1be82e905ca 0x17dc48882d301b9) (w 0x246c0b440dd8616 0x209441c88811412 0x51c0a1816682d3 0x1b8c383837500a6)) (q (w 0x256432a8167849e 0x68643f88690342 0x1f445d83e905c9 0x177c264848d009a) (w 0x74a026c37d0bba 0x122c0268a2701ca 0x21e400c8169024e 0x7740d1404d803e))) (q (q (w 0x10143fb810f005e 0x22ec0a781310d4a 0x187c18a89ab040a 0x644e687dd009a) (w 0x3e408381030342 0x2204504891b1696 0x7c43c82c707ae 0x18443f830b104a)) (q (w 0x5a41be833110ee 0x37443440198c4e 0x18443f882507ae 0x7e00c887b10ee) (w 0x18443f898f00dd 0x6443d816910ee 0x11fc077825a8033 0x26c42e180330c8e))))) (q (q (q (q (w 0x7744408a091236 0x27343ee80190fee 0x209443b8169003e 0x66030887f0616) (w 0x2b741a18a091049 0x203c4408a2b1236 0x37c38c401f8032 0x6423a40338afe)) (q (w 0x1862cc8070809b 0xef41df85770805 0x199449081bf0776 0x14ac02689bb0cce) (w 0x20e415a88810f82 0x216c2cc8019101e 0x1bec22285bc809b 0x2d6c48d84f301c6))) (q (q (w 0x203c44089f315d2 0x21a42cc88390032 0x64461c404d809a 0x6fc130845f05ba) (w 0x23c45fd81c5038e 0x376213859909ca 0xdc2b1837f0a15 0x116c252843f050e)) (q (w 0x71c4a6842708be 0x49e2cc88f1037e 0xc64591896306fd 0x7142138127007e) (w 0x141a01fc59911e2 0x1a1c34481990322 0x23c40e381bf007e 0x166441c8019101e)))) (q (q (q (w 0xfe026842710fa 0x21e4309852510f5 0x114401f88690006 0x7c43f8019009a) (w 0x21e41eb80608007 0x7c43f861310f6 0xc3a01fc019101e 0xf0408186f90b32)) (q (w 0x5c42bb88250566 0x6440786670cca 0xfc00e84511102 0x41a01fc01f10fe) (w 0x16fc0f1824d0582 0x22042bc85770b32 0x2094440887b0cca 0xc00c880f1452))) (q (q (w 0x7c43f803f10d2 0xe442ca400390ee 0xae408540198242 0x2e00586a0803f) (w 0x23402083dd03fd 0x19145a1403f928e 0xce2608032809b 0xf7c11e80a70735)) (q (w 0x1ec19d833d07c2 0x83a030c2bb074e 0x287a001c8810006 0x24a053c28917f2) (w 0x3e405389e3017e 0x6a4004849e814f 0x101c492412183ca 0x71c15c85b7021e)))))))) (q (q (q (q (q (q (q (w 0x49e2cc83131812 0x2f02098cbc70169 0xe7c04941698136 0x7620d0c58f05c2) (w 0x2cdc18b82d5028e 0xda416b41a3838a 0x2fc2c880930292 0x83e1898b508293)) (q (w 0xb5c0ca8193019d 0x211442b835500f2 0x1b7408a86ab13ba 0x13c411b84f709f2) (w 0x222c617890480f3 0x71403c864b0b32 0x1e631381c7037e 0x872067c6d71641))) (q (q (w 0x444096404b8096 0x4560d985ec8223 0x321a044c08910c1 0x38420d82d7073a) (w 0x14b42e785110172 0x189c3f4889f0566 0x2734086412d9036 0x6cc452812c8367)) (q (w 0x1fa444e86271062 0x6ce2e787e8825b 0x38416b8917132d 0x206c15981b30172) (w 0x1fa444e8309187a 0x4b444c861310ae 0x215a096c831113e 0x31c18841b38eba)))) (q (q (q (w 0x1fa211ec5070a12 0x22fc429425b863a 0x2e4a130cc15105a 0x9a628a85190a56) (w 0x16f2143c0d508d5 0x248c41d42d388aa 0xc2e072826885c3 0xa0afc1a902bd)) (q (w 0x1514001430f8a9a 0xdd65d6889c86d3 0x21c21c6c8a51139 0x32b443143919942) (w 0xe7629884608737 0x4da036c41f00d9 0xc7c4a54137860e 0xc4e18985fa860f))) (q (q (w 0xa42045c5350115 0x1934399429194aa 0xb1616282d6874f 0xa050c5590141) (w 0x124400143bd8912 0xf762c08002877f 0xa1efc48f0005 0x121400143e98b06)) (q (w 0x4d609a800287eb 0xa097c12f0005 0x150c00141298252 0x3ae0758002880f) (w 0xa20ac5470005 0x17ac11340038a96 0x95e2b38256844f 0x742031c5cd00c5))))) (q (q (q (q (w 0x1294316405180a2 0x168447e41d18c56 0x43c0ef80e2883f 0x43e22286f70df6) (w 0x77e44785e91129 0x24222dc6a310a1 0x205a22fc193031a 0x118642984d71476)) (q (w 0x144454283d50cc9 0x119e44e852d1602 0x1f92235c5311229 0xde4607846108ce) (w 0x1052230c66106a6 0x119e19b89ef194e 0x11d61b48cb50005 0x179c429846118bd))) (q (q (w 0x184c3c38871113a 0xcaa230c1df0f0e 0x2754429432b8ac6 0x205c1f6c3ed113a) (w 0x19b432c447f856a 0xeae1d588530907 0xf761f483dd0025 0x175c08e8479061d)) (q (w 0x47420a43418682 0x41c04d835f18ae 0x205c198888f0432 0xfb41d5888f0682) (w 0x15bc2b985790aee 0x166c2f3847f14ea 0x77c3c385f30be2 0x284208ec88f113a)))) (q (q (q (w 0x103c4e042198cda 0x1b442cd88e1093e 0x9343c64341820e 0x221c447892911da) (w 0x20b42308ae7113a 0xd7c24184d686bf 0xd7e3c381df0bce 0x246c07c868f0125)) (q (w 0x214c32483b50766 0xeac1bc88168757 0x1b21d5c841113a 0x452036c083022a) (w 0x2272041c34f04fa 0x4741af83ab0cce 0x17c42f9878708c2 0x210410c85e7111e))) (q (q (w 0x179c3c381df023a 0x77e2b98118823b 0x12a041c0e90105 0x8545ae404b84de) (w 0xd7e2b784148433 0x2102180c3010fc9 0x3ac20a43ab8692 0x1186097800287db)) (q (w 0x184448b890107dd 0x11e633682ad173a 0x249223fc6651061 0x13cc1c68251021e) (w 0x59408d80b90a12 0x5963cf82fb030e 0x143420d8a9708dd 0x108422289248907)))))) (q (q (q (q (q (w 0xb4402b85b70df6 0x130427184830196 0x11fc0b2859709b2 0x1144402865f155a) (w 0x1e7c29782ff008a 0x129c02f41658b32 0xab42e282130362 0x207202fc04f008a)) (q (w 0x129c41783490002 0xab42e282130362 0x113c02f804f008a 0x84c0d88805180a) (w 0x17140278045055a 0xbfc416879f05f6 0x281c237405f85fa 0x46c4ef80030742))) (q (q (w 0x249421e81b18a5e 0x11417d88270552 0xbf417f839d00be 0x42154c82d0f3e) (w 0x46219842d012e 0x440338a3701cd 0xbf43c882a9071a 0xbfc022852f0236)) (q (w 0x4617d882d0f3e 0x443f980970035 0xbec29787910236 0x1e7c17f804505fa) (w 0xda2008c2a9105a 0x11bc1d089dd07ba 0xbfc02284e90ec2 0x112c043879f0a5e)))) (q (q (q (w 0x101435a85bc8037 0xe4421c81650322 0x8ec25d859908a2 0x17c423801b00ce) (w 0x440cd838d104e 0x4617e882d0f3e 0x6e06b872717f5 0x209c36a841b0022)) (q (w 0x17c416879f05fa 0x132c4ee83688023 0x112c008846f140e 0xbfc1c6852f008a) (w 0x4602f882d0f3e 0x764043c1990a15 0x2fec2b182d1037e 0x166440281650b6e))) (q (q (w 0x20b4413805f108e 0x25c00d8822812f 0x1e7c17e88270daa 0x11ba00dc05f105a) (w 0x106c2de843d0162 0x1b542cc80110036 0xbfc022852f104e 0x46416805f0f3e)) (q (w 0x13d42638579021d 0x16f4325866509e6 0x6c58088228037 0x1b5448083830472) (w 0xe3417e84510b32 0x46413801100be 0xe4202fc93b105d 0xc542f04097834a))))) (q (q (q (q (w 0xef40018135068a 0x20742a985e70702 0xedc00086550ca6 0xd4c40282fd12e6) (w 0x2a0404b40b1905e 0x13642598be90076 0x2c423c8901072a 0xbf417f82fb055a)) (q (w 0x441cd882d0f3e 0x2a0456983b68077 0xbf406e8823003a 0xe6c416879f100a) (w 0x211c02f88270022 0xee1a9882d0076 0xec00886270b8d 0x2c430982fc8077))) (q (q (w 0x209a01dc03b1056 0xda202fc5790686 0x2c61ee8097877a 0x65c565805f0cc9) (w 0x295456e809b0d82 0x20bc18c8a2b07ae 0xbfc156880502e6 0x1e7c17d803b05fa)) (q (w 0x20c441680110736 0x2e941f980ac80bf 0x15e42bb862d15fe 0x61c34d83f8815b) (w 0x13941eb80ad1266 0x43e333838c81cf 0x43c073c3a501cd 0xbfc0f882fd05f6)))) (q (q (q (w 0xe3401d80110736 0x46416805f108e 0xfba01dc12f0829 0x14bc3c8405f872e) (w 0x34c1df8002821f 0x34e09784b502b6 0x204208dc8b90021 0x206c33382ed1242)) (q (w 0x28120adc0110606 0x28ac02b82cf0de6 0x2b74329895914aa 0x226c22888170bce) (w 0x5ce0cd80d282cb 0x6c42d285230829 0x114069852f021e 0x221a069c39d0336))) (q (q (w 0x34c15984f113b2 0x22f4015839d0722 0x56c0b2881705f6 0xae17e82ff0022) (w 0x1ecc0df81b50925 0x221c1208bfb0b6a 0x17fa069c4f509e6 0x179c06988710a62)) (q (w 0xedc55989a713ba 0x225440b80110056 0x2252015c38d02b6 0x56c01588630716) (w 0x1e7c18088168057 0x97c109410f8022 0x59602285c517d2 0xab448b866d00bd))))))) (q (q (q (q (q (q (w 0x1ee420d8a8080bf 0xac17e82ad02ca 0x65e17d82ff021e 0x66e2f38bfb110d) (w 0x66a0d2c0011081 0x92c1644197832e 0x66e2d985b90b3e 0x16a20d8c0e10a31)) (q (w 0xb2405a80050d32 0x289c1db89950496 0x66c20d841d0362 0x29544ac85670722) (w 0x7c44ee86510ca6 0xab40b2839b0bce 0xac02f881905f6 0xc0c40d82fd021e))) (q (q (w 0x160cb82ff0022 0x282430185670685 0x59a015c6530caa 0x15bc1b4405f86ca) (w 0x65e515809a82cb 0x199a0cdcaaf1135 0x6c65a586650442 0x66c32983730136)) (q (w 0x226c2fb886309c2 0x4440b85f70c52 0xe340ad889b112a 0x226c0d288168337) (w 0x6d61ef8204834b 0x1408d8c6b1081 0x46e1c6819b02b6 0x72a0cdc8b91081)))) (q (q (q (w 0x31ac4ff41cb84f6 0x2702109c15b000a 0xef423783b7087a 0x14bc1b48a07095e) (w 0x221c109856f0ae6 0xbfc087811b008a 0xbf4639838d02b6 0x160ad8465000a)) (q (w 0x11da087c3bd0c45 0x4741db88170b42 0x226a08dc15b110e 0x1417e811b1452) (w 0x184c44d411b82b6 0x40ad800505fa 0x56c40b811b1082 0xefc45584188237))) (q (q (w 0x10f421f8109013a 0x1772109c9251356 0x2b7404d423b877e 0x28ac5a58a09020e) (w 0x205c008891b14aa 0x46c035889b071a 0x160ad82fd000a 0x23c081843505f1)) (q (w 0x8ec4d680ea8023 0xef42f140eb825e 0x56e608807c8237 0x1c5211dc3df06d1) (w 0x7ca120c56d01b6 0x4bc23084d1040a 0x7ce330838f0c1a 0x97e00188df0699))))) (q (q (q (q (w 0xeba13dc45b0b65 0x22d444f42a9875a 0xc6c40142cf84ee 0x245c33942d190ae) (w 0xbe618a8c0685db 0xbb217fc4011139 0x1182176c51901ca 0x24140b2430193ba)) (q (w 0x1cd418082350cca 0xbb448b841b150a 0x197433086730bce 0xbb611a890482cb) (w 0x3bc22a808f1245 0x6544ed80ff020a 0x215c3f488311116 0x15cc2ba85710846))) (q (q (w 0x11d4233851081ff 0x111c48b8660820b 0x1052181c0e50603 0x59218cc003066e) (w 0x8d20b2c3030932 0x1452181c3a5175e 0x2b6c3f44105820a 0xd4c11a866710ae)) (q (w 0x59617f81650712 0xc6e0ca89d50fa9 0xf8418d81950fd1 0x136c2b885948637) (w 0x59661e8164866f 0x1c6a025c04b11cd 0xb418c4345805a 0xd2654e83688633)))) (q (q (q (w 0xc521b9ca850bc5 0xc075c0eb026a 0x14b41a24381877a 0xd161a4841506d2) (w 0x9021a4c1651232 0x3162120c591017e 0x19cc17c8607077a 0xf2217cc2630462)) (q (w 0x52c0b682d70566 0x136c50184ef0e5e 0x6543e685950482 0xdd40968867133e) (w 0xd24449881b10ae 0xfa41ee826505f2 0x13f432683450ade 0x15cc0b6c33102ca))) (q (q (w 0x285c07c42f98cca 0x73c388438b87c6 0x118c04780c5172e 0xcdc07e888b01fe) (w 0x20c415987cd032a 0x215c4ed84df0aea 0x13e4544853710ce 0x166c41882b30c96)) (q (w 0xaa4078838a811f 0x29fc0a4809b0402 0x20c4159808f03aa 0x1f3442b8195066e) (w 0x1544124408f90ce 0x206c1ba808e81e3 0x1934096816d02ca 0x11cc07f408f85f2)))))) (q (q (q (q (q (w 0x26c30280c50aaa 0x3f42ba81070dc2 0x524229820081ff 0x166423180f101fe) (w 0x20c4159820f1116 0x65419b810d0c4e 0x23c44e886710ae 0xbe440d8375025a)) (q (w 0x23e0b2864d02da 0x11d2078c56f0ee9 0x3fe2e78a81150a 0x4b604782ed0691) (w 0x15bc0ca80c50481 0x193407f83450fd2 0x83c03c881b09fa 0x4341aa82d712c2))) (q (q (w 0x215c1ba85a3108a 0x23c096881b113a 0xe04607407982ca 0x98c33986070cc2) (w 0x303c0708300811f 0x316298846b0a2a 0x14ac3f983190a29 0x1e40b2808f018a)) (q (w 0x1c2078244811f 0x23e4ee808e800f 0x198420d85e70e69 0x1e45808c0f0fe6) (w 0x2804170408f811e 0x56421e81b703ae 0x5ec11483010a52 0x324405987c90252)))) (q (q (q (w 0x23c0828b01082a 0x1fcc217852b0a2a 0x23c07840b380f2 0x2ce04782ed0166) (w 0xdd440d85051089 0x23c05981650b46 0xadc00f407980f2 0x11640748b1e803f)) (q (w 0x20ac2208828811f 0x5c402540b39042 0x12e332866717a6 0x2262da88f10111) (w 0x155a062c9411045 0x4d420a40e189e2 0x76431540138026 0x20aa078c0f90562))) (q (q (w 0x48c02540ff9282 0x4a618488308097 0x172096c1ab03c9 0xa3c2e58b5703a2) (w 0x10a45fd41358766 0x41c07c809b03b2 0x566126864a8293 0x5961f18bf707c1)) (q (w 0x182c15d8b6d02b1 0x22142cc883f1056 0x5b63e6809282b3 0x245c2d9813d0621) (w 0xc44092417b8bce 0x66404941258572 0x7461c4865a836f 0x41c0c181ad0d1d))))) (q (q (q (q (w 0x2f645fa891b0246 0x124c3d941d58626 0x41c0d68a7083af 0x2ba433383350436) (w 0x20cc23488e716b6 0x25b20f2c84f10a2 0x41c36881d783ae 0xf145fa8bd91236)) (q (w 0x3fe08680ff13ba 0xcc40d4823f067d 0x1ecc13383cf0b7e 0x9ec0f2866511ce) (w 0x213c428845b109a 0x43403c80ff1092 0x6442cb40ff93ea 0x1374078419188be))) (q (q (w 0xf645ca83b50766 0x2e6407f40f18cd6 0x297c0e741a98ce6 0x7ac0d681270d1e) (w 0x16f4091866717b2 0x205433281278b32 0x5fa0e7c86f110a 0x38c0c886fb09ca)) (q (w 0x14409a8149020e 0x20441c28921124a 0x15e42bb8a6b13aa 0x31453580f103aa) (w 0x4340d482fd039e 0x1a3a078c64d00f2 0xad41ab40d981b2 0x199c00d82ef04e2)))) (q (q (q (w 0x24842cc85790aee 0x202433280dd81ba 0x2124428884d1732 0x19cc086807901e2) (w 0x19cc4f840f181fe 0x25c01d8c0f01fe 0x15bc2b989d51082 0x3c442980ff021a)) (q (w 0x482078c10d0cca 0x1b443668b2114d2 0x7ac03a83410d9e 0x4864ba816c81ff) (w 0x2f5418182150681 0x15e43338cb70766 0x33c1a041358aee 0x199c1d987cd00ea))) (q (q (w 0x32fc40689210662 0x972067c86d10d6 0x33c3338bd5024e 0x4d417e85770af2) (w 0x93460b40cf80f2 0x86c0d6864a824f 0x49c1ab8341066a 0x1e34333827103d6)) (q (w 0x2124427884d0b7a 0x15dc2bc89f5019e 0x16d2067c57300f2 0x33c33241358386) (w 0x334356870a819f 0x308a066c47b09ce 0x17cc09a416d864a 0x5ec1bc41358b36))))))))) (q (q (q (q (q (q (q (q (w 0x17cc4b388ee82f7 0x166c0ca817b02ff 0x200c534817a8323 0x21140c887e902da) (w 0x20c451f85a90576 0x224c2cd864b1116 0x2dc61a417b90ea 0x4dc019405d80ba)) (q (w 0x6542b180c70b2e 0x32640f587688067 0xcc02e809b03e2 0x5fc4ba88310b16) (w 0x21d4326888b032a 0x6ba019c331058e 0xc0c0d68215037a 0x131c64c81dd0552))) (q (q (w 0x20c40b687691006 0x3c431380330fd2 0x166c03c887510ae 0x1b6a019c6491116) (w 0x162c0308165054e 0x211442b8831046a 0x21d44ba862703e2 0x654078817b0066)) (q (w 0x33c42b88931116 0x2aa40cc413780f2 0x6bc0d641918126 0x7d40fb82210672) (w 0x165c1f283e1029a 0x158c1ac818f018e 0x4dc401861b0322 0x25d42cd819502fe)))) (q (q (q (w 0x211432488751116 0x3c442b817b0066 0x31e067889300f2 0x5bc07982a70d61) (w 0x31c418807b00c2 0x5ec27a8033108a 0x21d44ba885701e2 0x4a4067889300f2)) (q (w 0x318a019c0cf10ae 0xae4188850b059a 0x484030c1990c96 0x206c09180d90f9a) (w 0x166c42b803305fa 0x33c03c88751126 0x1744d888308067 0x2e542cd864d02fe))) (q (q (w 0xcc443a8975058e 0x87426188e080bb 0x3e43578aa90b7a 0x200c534861b0126) (w 0x6340ca87e902da 0x2e542cd862700ba 0x176198887512ea 0x81c14a81e1036d)) (q (w 0x21143408831046a 0x3c4445897500ba 0x215c0198b951126 0x17603c80cf10ea) (w 0x17403dc12910ad 0x48c030405d819e 0x18609087cd0b36 0x2e5402e82fd1036))))) (q (q (q (q (w 0x21d444988570066 0x16d2019c079019e 0x165c0b485f312ce 0x9ac07c405d8b36) (w 0x2341f283e10e0e 0x44a063c193028e 0x61c0ca87e9064a 0x31c111805d1006)) (q (w 0x222c09480b910ce 0x28c42b86270ae2 0x14ec066858e80bb 0xb1c02e8b95133e) (w 0x140c2a784f10c4e 0x18202ec0a310ae 0x17417e881b01b2 0x192c28385090842))) (q (q (w 0x13c42a7874701c2 0x166c42b80f10066 0x1e406788751126 0x10dc411403385fe) (w 0x2c2441b405d9092 0x181c1bc40a39046 0x19243a9802e818f 0x15bc04b8588805f)) (q (w 0x1dd407880330c0e 0x3360788033018e 0x33e411835f1279 0x192c0e38721003d) (w 0x166409181ad0306 0x246c081810701b2 0x199c5ea83b304ba 0x33417e8bf5019e)))) (q (q (q (w 0x3c430380eb00f2 0x6b4083401f8066 0x246c091864b019f 0xf041e180e18b32) (w 0x202442682b30cce 0xbf400f8849103e 0x7e4718079019a 0x2fe435882a50731)) (q (w 0x2540d6837f057e 0x3642cc8a3f0c96 0x78446a82f31812 0x33618482b305e2) (w 0x129415480250341 0x2540d68199057e 0x28fc091864b019a 0x206c15980d91812))) (q (q (w 0x1734313864d018e 0x1812012c5990612 0x1c7447785b70852 0x2562cc8199053e) (w 0x33616482bf11dd 0x3660c9835907c1 0x8404a8a5f0199 0x81c18281e101b2)) (q (w 0x9411a8845052a 0x20c4184888b0b32 0x193400f885710ea 0x1734078862700f2) (w 0x15bc04b401f8066 0x181c07584148043 0xcc078856f18be 0x19a400f889d10a6)))))) (q (q (q (q (q (w 0x7e00f889d09ae 0x9607880c70065 0x9411a89051089 0xa142da4025803e) (w 0xd9c21482bf0126 0x30c1628507045a 0x30742a782b30196 0x21d4418881b09e2)) (q (w 0x173431389dd10ae 0xaec14d4095800a 0x277443a883109e2 0x1e43268095004a) (w 0x7e00f80f10066 0x9601b804d05b1 0x104a019c1250c95 0x136358810701e6))) (q (q (w 0x1e62ba81610b21 0xe941b482590a91 0x25633286670ade 0x21b4406817518b9) (w 0xb5c1258376818f 0xf5c32680c30cae 0x30c14240cd803e 0x3662138aab06c2)) (q (w 0x199c3328171024d 0x204440283850b7e 0x201445c880681e3 0x45413a879681e7) (w 0x20fc0378b5d121e 0x20ac33383a50776 0x44e00f83210726 0x15cc056847d14f5)))) (q (q (q (w 0x7c400f83d70cca 0x15cc1a240ad8226 0x2b4089c6650ade 0xe3a056c01f003a) (w 0x20201dc1f30076 0xd7a08ac01f1602 0x14ac28a8665005a 0x2b64ee80ad022a)) (q (w 0xee00f83830075 0xda420a841701f5 0x20d207dc5331232 0x3ea090c837129a) (w 0x1eda07dc9dd015a 0x20c4a441299172 0x20e00f8393126e 0xea009c23b0025))) (q (q (w 0x37441d413793ba 0x7c1eb883f100e 0x37445c8826829b 0x15dc00f83d701e2) (w 0x2d2c07040f1829a 0x144158815110a 0x15e43d680f102c3 0x2b409b82390cca)) (q (w 0xf5c06e888281e3 0x1f3402540dd803e 0x199406e804b8bd2 0x3c4198801f02ea) (w 0x6c20b6c0ad000a 0x201457781d70da2 0x15dc4ee816d1026 0x33a0b6c0f10cca))))) (q (q (q (q (w 0x3243258b4b170a 0x20543f1859b0566 0x33e002882b111a 0x19942bc857702da) (w 0x3c4056801f02ea 0x374038882682db 0xf5c4fa814d1172 0x33c3328573003e)) (q (w 0x3cc2bc85770f5a 0x2b4078816d0cca 0xe94482803a80e3 0x20c4a480e91176) (w 0x7c0388321015a 0x934195814880e3 0x20ec3e8892100a2 0x6a067c81d0faa))) (q (q (w 0x209c2cc8921025a 0x2ba408186cb1172 0x15dc2bc87ad019e 0x1994056845103e2) (w 0x56200dc0fb00e2 0x20fc1dd830d0aee 0x6c415886f0fc6 0x6e03880ad0cca)) (q (w 0x25fa038c1850345 0x1fec40988dd005a 0x11f42f389fd04be 0x7c1c189dd0cc2) (w 0x6c09b8667074a 0x1fec00787e0805b 0x6f419f400f8096 0x17442da85d3026a)))) (q (q (q (w 0x314c3f58ac71696 0x199400784b91026 0x290c00f802d018e 0x3e00d81370662) (w 0xb64148c851009 0x3e00d8137001e 0x264430a81c5002d 0x3c44687fd102a)) (q (w 0x7c1eb864d065a 0x4dc198801b1486 0x15cc4b28470801f 0x1ecc4b685e91236) (w 0x239a00bc7fb0cca 0x2b633383a50432 0x376278854f1289 0x7c00d80ad18d1))) (q (q (w 0x2212007c00f026e 0x20ac44687fd14fa 0x6c09b800f015b 0x3e40388106801f) (w 0x2da4469891b1696 0x20743f787d51506 0x290c11c8767100e 0xda41df830a80e3)) (q (w 0x15bc2b98661071e 0x1c400f83930cca 0x33a038c01b001e 0x15e42bb87ad1172) (w 0x33e00780710cca 0x1440d6832b0275 0x199c4908aa914d6 0x41c3e987ed104e))))))) (q (q (q (q (q (q (w 0x208c48d8b5b15d2 0x3c067881d00e2 0x326444240518036 0x1ff441f82bb0776) (w 0x3c00d80511056 0x1c140eb8c6880a3 0x15cc48d8b4b01c6 0x14400d86650af2)) (q (w 0x75c368814080e3 0x1c4414881d0cce 0x144332891b0ae6 0x6c02880ad001e) (w 0x6e06b801e801f 0x702028c3dd0025 0x7fc31788dd08ae 0xddc12381d900aa))) (q (q (w 0x3e44df81470dc6 0xacc38781c5062e 0x2d2c00f83d70c9a 0x1c60dd801e80ab) (w 0x1a3c32580cd0309 0x2b61598123035a 0x33600f838302e5 0x277406688bd18d5)) (q (w 0x96410640cd801e 0x27f412f885f0a62 0x198423e83a501ce 0xc9c0f883830cce) (w 0x75c40940cf803e 0x41c3718705015a 0x2d2c50480f901c6 0x33c0ba80d79236)))) (q (q (q (w 0x3c6198801f13ba 0x3c4414804b1009 0x144ee80cf02ea 0x33400f8331001e) (w 0x33e3228aaa8097 0x2e44e9885f0112 0x27344a481b902ea 0xc9c025805b161a)) (q (w 0x12e066800f003e 0x20a4409891b00a9 0x13f400b89dd08fa 0xb200bc0050662) (w 0x5c06389dd01ae 0x5e198801f000a 0x217c43680cf11e1 0x25240dc80b913a6))) (q (q (w 0x16c1918b0d139a 0x3f400f804b002e 0x2a0200bc0cd001e 0x223433085e70876) (w 0x21bc5048160805b 0x3c40a82b3005a 0x4dc415801f0706 0x23c4437402d802e)) (q (w 0x2c344e688610372 0x22342cd802d00b6 0x3c00f8017026e 0xb600d800e802f) (w 0x22e440380ad106d 0x2db407c81070dc6 0xb4025c91b1696 0x15600b80050472))))) (q (q (q (q (w 0x22632580d9052d 0x60c1ae81c713d1 0x2ba45ad891b0246 0x207440288231542) (w 0x5c002802d00aa 0x1562968104805b 0x20a440e8aa100c1 0x1543d680f30096)) (q (w 0x8e401686650ae6 0xb600b800f000a 0x152025c00f00e2 0x3c00b86650ae6) (w 0x4a43d640558096 0x16c02580550166 0x5c007801f005a 0x28fc2798010801f))) (q (q (w 0xaec2cc8ae90c96 0x5c0078cb08023 0x7c1c98242801f 0xb65608402802f) (w 0x11a025c01d003d 0x7c0258b0102c6 0xb7459e404b801e 0x12c43a80470192)) (q (w 0x206c41882b3000a 0x12e00787e91132 0x3f402682c11115 0x153c06180790316) (w 0x6c43a84f1183a 0x206c41882b3000a 0x362026c00f1132 0x1561bf864b14be)))) (q (q (q (w 0x10541dc856f0031 0xe8c0768a6d13c2 0xc9c07e83d7022e 0x16c40434019808a) (w 0x62030c92d170a 0x17e40ec80610172 0x222c0238c090fa2 0x2a8415988990a5e)) (q (w 0x2a8402a8867108a 0x1400f803b108a 0x226440d88310566 0x12c00d8875009a) (w 0x32c0444019801e 0x2b8c16a86570a7e 0x200c3b381c5062e 0x3f400d88750032))) (q (q (w 0xacc002864d0096 0x3c44c881b1062 0x224c2f480468033 0x6600788990032) (w 0x641c9800d0cc1 0x1e02006c00f003e 0x24043f986610836 0x74007c01f1602)) (q (w 0x66006801f110e 0xacc014803b0335 0x20b4006889d110e 0x3400c8871102e) (w 0x221c00781128033 0x269a007c00d113a 0xacc443802901a6 0x2acc08e8817105a)))))) (q (q (q (q (q (w 0x64447800f10e2 0x3e0068895113a 0x6e44e8a4b1081 0x3444e89dd0076) (w 0xd4041801a803b 0xc8444a896510c6 0x7400f800f023a 0x341364029801a)) (q (w 0x47401481150097 0x3e007800d003a 0x8b402180ef0201 0x158c285819d038e) (w 0x76064895b0abe 0x3e00f8613001d 0x34014c613003d 0x1ffc57988948087))) (q (q (w 0x205c0078029111e 0x1ac00c400f8086 0x742007c01f001e 0x243c1f58279011e) (w 0x2c3417182e901d2 0x7c1c985b50372 0x3c44e80290336 0x10c559811d105a)) (q (w 0x227406e88708033 0x3c021801f0726 0x10c00d80190076 0xee4ee889c8033) (w 0x14ac08240438086 0x47444e804b012a 0x10c014800d0cc2 0x3c00c801f0726)))) (q (q (q (w 0x227401885928053 0x7c0148613001a 0x9a2018c00f0032 0xf5400b8589077e) (w 0x227401885730042 0x640148613001a 0xfb2006c01f001e 0xca007c369077e)) (q (w 0x2ef437e80930332 0x20ba00bc12315ba 0x7e00680198566 0x3aa010c2b31061) (w 0x1054014c12f144e 0x42421583468063 0xce02b80930de6 0x492021c1750b4d))) (q (q (w 0x48c3258add177a 0x13d4188850c8097 0x18040918036809b 0x3e402f40378c06) (w 0x189c40880990686 0x94432a86030d22 0x3440c85611036 0x17e1a1881080ab)) (q (w 0x1954128805506de 0x25642b086910c06 0x15600688191036 0x167c2ce80690049) (w 0x158c04940258c8a 0x2d4c3488199017e 0x3843258c090af2 0x16640918099003e))))) (q (q (q (q (w 0x7e006889f1112 0x12e32386490095 0x2b740258025002d 0x15400fc01f002f) (w 0xd0c2bc8298804b 0xabc15981e71236 0xa142db80330012 0xa7402081f911a6)) (q (w 0x1fd43278b3b03f6 0x441b83d702ea 0x2d4365868b0126 0x295456e809b0db6) (w 0x34439880d1456 0xce06288488013 0x114431388750012 0x17a004c005004a))) (q (q (w 0x19542868251028e 0x256421386910c06 0x206440d880b0ac2 0x14004801f001a) (w 0xf409f812a803f 0x1fd432781fb1676 0x441b83d702ea 0x28ac52a809b0db6)) (q (w 0x34439880d15ba 0x216431388750066 0xbf2004c01f0012 0x441b80090086) (w 0x3400f880d10e6 0x2ef418885068013 0x1d5c32482b70572 0x16642b08abb038a)))) (q (q (q (w 0x2ef45c2804c803f 0x226c2b0865506e2 0x32400e8025801a 0x301447a83aa803b) (w 0x72c0f484a70372 0x13c19380390bb6 0x20b400e87e5008a 0x7c3ff85c5055a)) (q (w 0x221c228889b102e 0x760048871001a 0x266c27980370049 0x158440b888713f6) (w 0x21c400e88631136 0x21c200ec00d0012 0x214c44d88170d7e 0x1400e800d0012))) (q (q (w 0x49c55083568013 0x2640b884c70292 0x1ebc33285990cbe 0x227c44489210cce) (w 0x205200ec00d112e 0x7e006881916c6 0x75400e4017802e 0x140068897023e)) (q (w 0x5a00ec009003e 0x2a4004801d000a 0x24232800d0012 0x15cc4f14009801a) (w 0x126c0b883d0802f 0x1994333826f098a 0x224462a845d0f66 0x24a00ec00d0c4e)))))))) (q (q (q (q (q (q (w 0x1b5200fc20b16fa 0x192a012c4810e1e 0x4ec5bc40198032 0x166438b8b470686) (w 0xd945bd403395be 0x1952019c033006f 0x1d41b786df028a 0x166438b80990902)) (q (w 0x2f8c20681648073 0x1cc401c8b53076a 0xe604c8b470b32 0x3444485990031) (w 0x10600682028033 0x22443d78411093d 0x10444924043801a 0xddc16b80a50016))) (q (q (w 0x1b94604860500a6 0x38c39280df1582 0x1c5c04c864916da 0xf74187400b8b32) (w 0xd3404e8231077e 0x27841a983a5096a 0x13ec05280ab05ae 0xa40058bfb0816)) (q (w 0x1b5c10e80430b9a 0x38c03a8ac10e0a 0x27744178b6d01be 0x192460480410662) (w 0x166438b80990032 0x13f440c8889113e 0x341eb86270012 0x2a2c5a588268017)))) (q (q (q (w 0x2b7409f86650aee 0x222c4088a551456 0x282440240438016 0x206c2cc87310902) (w 0xf741ef830e808b 0xa41a5827d040a 0x2ec32a8353128a 0x1145648567100e)) (q (w 0x12e40d80430016 0xbd420880ab09f5 0x19243f5825303ba 0x15bc187404d900a) (w 0x13ec04e8119077e 0x7c40e485b70816 0x37c02686c71582 0x12d44028b6d020e))) (q (q (w 0x19541a980170052 0x2b242b388070176 0x2640258649008a 0x2427e881b0e2e) (w 0x10c2cc873107ae 0x18241c040458016 0x13601484d50097 0x27451383bf08c1)) (q (w 0x111411b81090426 0x23442de89ab0822 0x16640ae8073062a 0x8dc026404f8df2) (w 0x13c1e382f103c2 0x23e4085404f87ae 0xbc44f081e10156 0x2114418804f074a))))) (q (q (q (q (w 0x1752027c5990c96 0x102c21581bf083e 0x224c3be85b507ee 0x427e804f04ee) (w 0x1b5c05a86f10126 0x15c38280b70dd6 0x192c3988a2b14aa 0x3132027c00d0b32)) (q (w 0x84027883103c6 0x2c0218045044a 0x2fd440f400b8012 0x166439884810e1e) (w 0x3441740219456 0x3401081548087 0x2fd466384808043 0x8440c88090e62))) (q (q (w 0x27a010c00d0b32 0x8c44188351074a 0x227c000884506d6 0xa420a83dd001a) (w 0x254c16788450aa6 0x215c0008a2b14aa 0x13f4010889f1036 0x86006800b0012)) (q (w 0xdac32a8425104d 0x222c0068889109a 0x2e00580211022 0x47c56e8a2b0049) (w 0xeec0164021801a 0x31f422181f10032 0x37c4ee85bf0cce 0x1d7c01086650af2)))) (q (q (q (w 0x1c5c04c800909fa 0x34005811f0b32 0x192c07a87ba8013 0xcc41ab82b31362) (w 0x38c36c86fb0012 0x199c3d7857901f2 0xf5c01088970cca 0x2642cc87170ebe)) (q (w 0x26006800b023e 0x55456e8a2b0685 0x1c5c004875d17ea 0x2c3af811f0b32) (w 0x1c3c4134009801a 0x220c02882651516 0x3dc48d844308fa 0x29540008add1456))) (q (q (w 0x1d7c0048889110a 0x6006800b023e 0xa402681b50005 0x2e301849c8013) (w 0x2200cc00d0349 0xda2010c0190076 0x1664332856f0ed6 0x8408e888f07ee)) (q (w 0x86006889d1136 0x2002012c00d1085 0x34432402d801a 0x116006889e8077) (w 0x225a026c00d1111 0x34439404f801a 0x15600687e680a7 0x226a02fc00d10a9)))))) (q (q (q (q (w 0x343374061801a 0x1c6006889080d7 0x316a039c00d14c1 0x342324075801a) (w 0x20e0068aa280f3 0x1da043c00d0271 0x340544077801a 0x23e00686d48113)) (q (w 0xa3204ac00d114d 0x34150409b801a 0x27e00683a8813b 0x9ca052c00d0505) (w 0x3410440a9801a 0x2b600687728157 0x54a059c00d0eb9 0x3430b40bf801a))) (q (q (w 0x31600685fc8187 0x1eba031c00d00c5 0x3408f40c7801a 0x22e006808a8193) (w 0x110a065c00d0365 0x84443400d801a 0x2d2c07c40218002 0x40108078819b)) (q (w 0x2b7452a81968043 0x2fd448d858d020e 0x15bc2b98030819f 0x214c44e8061019e) (w 0x47445a4031902e 0x214c40b80190062 0x66010800100c2 0x18440b88b71129)))) (q (q (q (w 0x4010801910a6 0x2b245ad84808003 0x8616f80a08033 0xb1c000c0050001) (w 0x20cc10b8856800b 0x189c01c4031909a 0x286006883b108a 0x220c44987310031)) (q (w 0x77a067c00117e2 0xef40cf40d38aa6 0x419082e30102 0x2ec1a98a27002e) (w 0xd0c09e85670caa 0x166439887171412 0x20cc41d881d108a 0x30f40004017801a))) (q (w 0x33e4fa80ce81af 0xc13f851b0419 0x1941de80b1012e 0x419080cf0102) (w 0x7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,180),(1,7859182263045473386555),(2,53),(3,1906771832616264273028881444192302),(4,1085496715766095962),(5,216062424358940),(6,16107651130),(7,1058467970773434458),(8,314467902954639472266469163032),(9,1058467970773532762),(10,69825901223974),(11,7859150737848081580090),(12,572025879065485356),(13,1523832),(14,1053912140115484762),(15,38388006868652255579848748),(16,3680006817038777231828257420580012773830000661),(17,1076465876675813546),(18,12483264570),(19,1053958869426716765),(20,1085496715363180634),(21,4686036001305731235895),(22,11275305000),(23,1787979635305668659),(24,105565599539264),(25,572025879065747515),(26,905329640121639065),(27,68725584125981),(28,38388006963242691161686056),(29,13422788680),(31,3746884550143671331940554835161479307038326808),(32,12483289212),(33,1015862),(34,1032316),(35,16107159660),(36,13423018121),(37,1085496716571402330),(38,1015910),(39,16107143280),(40,129205167046746),(41,14228095060),(42,10201563160),(43,224855228514332),(44,486422848375021603),(45,905329640121507961),(46,954868682642382932),(47,12885917760),(48,1015928),(49,116561655193636),(51,13691617436),(52,68725181661261),(53,2105584),(54,1053945679448416415),(55,869297544567791780),(56,15704490090),(57,102263105224767),(58,116560715554874),(59,128657088397405),(60,1966200),(61,105561572974649),(62,959373385405841557),(63,83571340419129),(64,959378883769442473),(65,131955623329885),(66,869297544567799967),(67,16107864166),(68,16107864148),(69,116556554788937),(70,12396716471273719922720),(71,1966134),(72,2878034374362090684444),(73,213310356422684),(74,131955623166036),(76,8523669551),(77,15704490083),(78,14227841078),(79,14228111453),(80,6862751781111395188776),(81,954865384107499604),(82,105565599014966),(83,314474551788334381752276746270),(84,109959484973125),(85,954868680360681536),(86,8456601692),(87,972894630990749858),(89,131954281275456),(90,217708402933788),(91,222656205258780),(93,15704498268),(95,12885917759),(96,15704498236),(97,1015870),(98,16107372568),(99,1015878),(100,1966206),(101,16107700288),(102,1751970079270428702),(103,128655209504827),(104,683368291194011359987143745544),(105,572025878260219956),(106,873797844385079445),(107,1745049),(109,220457182003228),(115,477901681466652512087370620968),(124,213860246470686),(127,9774940821434611833646759397451469536220997279774),(129,217708537167902),(134,16107700350),(135,8855500134099086581850),(136,8006715689837989707925),(141,1062978718434410586),(144,7822320309440153927738),(147,255045269911666702983866146846),(152,22971509232235398490660882),(153,8892389092256921264297),(157,38386272807148185243189276),(167,10805797016),(168,58035486844501409379057812),(171,918840439003750548),(173,64382458077957500022628501),(175,1182062007975449688065839053446148199844896786),(178,752701396206816400304110895136),(179,7869852257732271217922475263737908),(180,33852911673072115048087580),(181,698225990808482368784529850389),(186,954869236425367636),(188,1080947481573720121),(190,864794495098929322),(196,4686036001304455921692),(200,31132976175409785339191324),(204,213860716535842),(233,7121285485099551572116),(237,6912598057),(246,9445602263834016809135),(247,11678310562),(254,752701396169895885061033869320),(258,113262651236539),(267,69827377815611),(271,131953275003048),(275,572025879736967271),(279,2804202359321729925138),(282,12886425663),(283,218259165700130),(286,27808430166948362624114706),(292,463921344321953817),(296,8523579471),(298,32946032777861764011687964),(299,68725785501725),(301,684616420713570361),(304,12886147129),(318,103366643802266),(320,15704498285),(323,4077244706686494667585091468992662),(324,38388006886666654089330732),(325,314467600464921142178225569820),(328,572025877387796539),(329,563012080727597097),(337,869297544567824553),(341,22971952030670855738851356),(353,98530848909374491195924546),(356,22971509232241996432949276),(357,102263105044571),(360,864783495888576569),(361,463924643125338121),(365,22971952030670855738851349),(371,71335294236807156456661140),(379,36573806365389781033361430),(383,1572984),(387,4464440851152645595156),(391,122059347935322),(394,132507192090782),(397,6862873378301602660408),(404,7859177769894965215396),(409,815247751231381667),(417,38388006922696549210505244),(427,23576414949485369715179550),(436,14899822682),(441,1062978718099087530),(445,68725584338968),(451,112162871140533),(463,6577430605),(467,128657088553020),(478,129206375243866),(479,129206240960602),(486,869297544567791779),(493,972894631259185314),(499,117111478722713),(504,954832398624464987),(506,112713566543962),(507,8389492827),(509,77380144655278989490167977),(515,122609170866266),(539,69825095802935),(546,1468216364308684866),(550,129206509404355),(561,3800322043949963690031),(566,864783497633407033),(570,111063157874778),(576,4686036001303449288732),(586,116561655349317),(602,1058449279075770522),(639,68726725189715),(799,116556621914166),(827,69825162633241),(840,8523579423),(850,72844901930781155104465056),(852,3252501),(859,131949852074093),(866,11476992165),(868,12483084382),(892,3252551),(894,68726054101069),(895,905325783575633975),(902,69825095802911),(907,69825901379663),(920,8389410861),(929,1080969472209035328),(932,274750365541539848),(934,68725584338964),(935,68725584339004),(946,1157557611157856458),(948,11275321414),(952,7248633924),(956,1080969472209035319),(970,122609439637699),(972,81919790981188),(1116,8523309111),(1117,869299194237984922),(1120,11073847394),(1150,56631426146377),(1151,8389353532),(1154,8523571262),(1155,14966841471),(1161,122608432963758),(1164,1826943),(1165,1040463),(1168,843814),(1169,6912786470),(1175,8389533788),(1184,8523358263),(1196,8389492821),(1209,8389484604),(1210,7181344845),(1221,68726054035529),(1226,8389484580),(1229,50583239802953),(1231,51683221053465),(1237,6912663587),(1238,8892402629444485013660),(1241,6912663593),(1254,959372836052836505),(1258,8523358267),(1262,1040475),(1274,1917027),(1284,8523276319),(1290,1062978717293699247),(1298,50583642480708),(1299,132507057873052),(1307,1564799),(1311,53881774465043),(1313,92369178271801),(1314,959372835851509917),(1319,279255616248537126),(1322,1024077),(1325,14227890260),(1342,58830784749609),(1364,6912548899),(1365,46734747705364),(1373,68726389317673),(1376,1801489334609272867),(1380,8389091357),(1391,8389091373),(1402,688313402259158521320900329490),(1427,959370087072440473),(1429,68725651284013),(1431,8389304380),(1442,563000536661114930),(1444,1085497268340482223),(1445,8523276335),(1453,8523309087),(1454,869299194237984938),(1461,69823149367319),(1473,8389140525),(1503,68726725238869),(1516,8523358255),(1517,562985691307679776),(1519,68725181521949),(1521,562985691710423069),(1527,828761844487045181),(1530,8523358239),(1534,959372836119945369),(1545,105561236906009),(1566,14295670937),(1591,131957099831356),(1597,954873080554692680),(1631,954868686602100820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460513 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x8da019c0330595 0x295432580b51356 0x222c41885990576 0x23fc1b183650066) (w 0xe00b80310006 0xf5c11a8c3d0635 0xc050800106b6 0x104022400383e2)) (q (w 0x1f54183808c802f 0x50c0a3883317fa 0x1c1c32a835306de 0x246c1a180f90ace) (w 0x2d2c55d8a551412 0x207442287ef0c4e 0xc6000800d1076 0x2d6c5a585770121))) (q (q (w 0x209c3648a551592 0x200a019cadf042e 0xcc44588311366 0xe00b80030062) (w 0x7e04c8abb003d 0x19540b3869101f1 0x189c04c89591236 0x3441d883700ea)) (q (w 0x16643988019000a 0x94414540198006 0x15845648a0914aa 0x20ec413886b15be) (w 0x66200cc0030032 0x1cc4049864b1356 0x16645648a550576 0x222c43a88451062)))) (q (q (q (w 0x661eb80030032 0x143a782db0e99 0x2f8c5b584808063 0x20740508abb05ee) (w 0xce11a883b1066 0x10600b8019042e 0xcc02089d51099 0x293a019c0170032)) (q (w 0x25cc19d833d02be 0x1d3c5f18a3f0e62 0x20c42cc835b0576 0x222c43a884510ae) (w 0x6411a80030066 0x11d41734003802e 0x34a00bc001077a 0x1cc41554019800a))) (q (q (w 0x2020c0050067 0x17dc041406587ce 0x24604080008107 0x1432a82db0a19) (w 0x1d445c809c812f 0x4ec33340a18caa 0x48407c81668163 0x35c504883700ea)) (q (w 0x166448d8b4b0056 0x207418686ff0faa 0x189c001883b108a 0x2c2015c00507ae) (w 0x194c04f856506c6 0x1d61408ac90176 0x29140408a27002d 0x15dc14840178002))))) (q (q (q (q (w 0xbec00b80ce8103 0x4c200bc02b0006 0x1cc451f850d0dfa 0x20c424a88750b32) (w 0x2c6002888b013e 0xef41df80d502ad 0x282067c3690002 0x33c0e682e306a6)) (q (w 0x19942b7800305f6 0x3f402d8ac90162 0x1d4000802b002e 0x2b2405886650aee) (w 0x16c07e80170056 0x6243ef40178002 0x209a03acb5b1592 0x2d6c03a830d0312))) (q (q (w 0x2c203ac07f1592 0xdc1bd80d70146 0x1d407e805b002e 0x5e000802b0006) (w 0x2c433280810ccd 0x35c07e802b1592 0x5c0018a4300b6 0x16c00040178002)) (q (w 0x35c00880528057 0x11448d86690af2 0x134021807301fa 0x9600b8045004a) (w 0x9402a830d0085 0x215a00bc0170006 0x35c130402584b6 0x15dc00840378006)))) (q (q (q (w 0x207c2b086690d22 0xc6098833109a 0x29404e865480e7 0xc65f80730612) (w 0x17c184804280e7 0x1d401b807280eb 0x5c11a807b0006 0xc7c02a40178006)) (q (w 0x440434037805a 0x15dc2bc80d70112 0x3404783bb0cd2 0x3600b80fd0192) (w 0x34047830d0189 0x312001c0170006 0x3601280b3063a 0x460008bef0ca5))) (q (q (w 0x256200bc0090005 0xdec00b40258502 0x1ce0018175004a 0x24c17585630f31) (w 0x18c2f980cd0372 0x1c448d877112ea 0x2a40458a090012 0x1cc02280430076)) (q (w 0xdf407e803502ea 0x400189cd0646 0xe7c0a5803280e7 0xa0405d89f50ca6) (w 0xce00280030662 0x166c398898b0555 0xe9c63d814b004e 0x21d2013c0050176)))))) (q (q (q (q (q (w 0x5c1bd80758032 0xf5c0018331004e 0xc4e680fd0056 0x158c117407f8002) (w 0x2aac28684f309ea 0x25d40dc82eb0172 0x22c00b807100c6 0xec029800306fa)) (q (w 0x14c01580a90002 0xc8c039807f005a 0x5e0008003139a 0xcc43008427012d) (w 0x1954328824f0006 0xcc406681668057 0x142b082510006 0x195404785f700c7))) (q (q (w 0x5d42b089590d22 0xf5c4e680170192 0x30a039c0010006 0x7c4191837d01ce) (w 0xc01a803b009e 0x1cc00b8001008a 0x159c1558652806b 0x21bc14985f714aa)) (q (w 0xcc43fa8859012a 0x24ba01dc0050006 0xaa039c86118f6 0xec03983d70ac2) (w 0xc4e683d700b6 0xae0008017006a 0x1ac0f680510039 0x114027832306fa)))) (q (q (q (w 0x400180170056 0x764ee8044802f 0xe9a00bc0170056 0xc1a983870096) (w 0xe4435402b8002 0x7c442488230612 0xd6000801707ce 0xc3c0c083bf050d)) (q (w 0xd2c48983d302ee 0xf9c192802b04fa 0x40018029002e 0xe1c304811a8077) (w 0xa401d8233096a 0xd401280010006 0x13d457a403b8c4e 0x2345a283a5031a))) (q (q (w 0x1ac4384802f0696 0x2c05a83530052 0x2cac32a80bb0c02 0x215c03d80ad17be) (w 0xec04f883110ea 0x189c07e845107ce 0xee0008003002e 0xd0c027c28904ad)) (q (w 0x295447e8bf50132 0x216452d886b1706 0x12c060405b9092 0xc5938353070e) (w 0xd2a039c001064a 0xc014802b146e 0x26541cf82c88057 0xc241d880590b36))))) (q (q (q (q (w 0xdbc1b6863f00ee 0xcc432980270176 0xac00282810006 0x2cbc1b780b0804f) (w 0x1cc013887510ae 0x7c400b80fd0076 0xee05f8666804f 0x9c02cc045002e)) (q (w 0x3f41bd8034804f 0xdec43a40358c4e 0x9c07e83e7006a 0xdec02d40358002) (w 0x9c06b801701fa 0x2c9c43a4035806a 0x154c32a837b06a6 0x9c19280fd006a))) (q (q (w 0x2fc48240358002 0x114013801700e7 0x13c2404027806a 0x2fd40ed8abb14aa) (w 0xd642487f510d6 0x9601a802b0049 0xd600b802700ca 0x172027c36f0901)) (q (w 0x35c00b80fd06f6 0x6642834035806a 0x1c2401f85b1037a 0x2f7c00580930d12) (w 0x21d40568b2b0caa 0x19401fca55013e 0xd4401885705a2 0x9c00b862701fa)))) (q (q (q (w 0x215c168803e806b 0x9400b80fd1006 0x9c00b862701ae 0xdec02d8874804f) (w 0x3f401a802701ae 0x7c4354027802e 0x1564055855b0fea 0x21ac386804e803f)) (q (w 0xfe0398044806b 0x16201dc03b0089 0xc840004027804e 0x16e1be8000809f) (w 0x202ec2e50001 0x39400040659176 0x1de352800080e7 0x95203dc3870001))) (q (q (w 0xca4000407f800a 0x21e09980008103 0x2045c0050591 0x1406840938546) (w 0x1f603e8000800b 0x2042c0850001 0x2d74000406f80de 0x25e1e68000812b)) (q (w 0x204ec1d30001 0xfec00040a1815e 0x2961ed80008147 0x2054c1110001) (w 0x56c00040ab8666 0x1d0c4a0808e8003 0x5e0138017021a 0x21b2013c1a70115))))))) (q (q (q (q (q (q (w 0x2b64358875044e 0x14200bc01700b1 0x12c014807b04fa 0xd2c039815080b3) (w 0xa403d809100ce 0xc00b80870096 0x4c2188794815f 0x274000810f142a)) (q (w 0x13c04b80910126 0xe4428401380b6 0x221435b8013001a 0x7c400b8003015e) (w 0x842006c2810bce 0x81402480a30eca 0x10640f7844d0892 0x45a48431090e))) (q (q (w 0xab404b8091013a 0x21c00b805b009e 0xf0c33440138006 0x6442b40498afa) (w 0x2341698596810f 0x1aa43848195000a 0x19541b7800b016a 0x180c30085990aa6)) (q (w 0x5c04380390fd2 0x222a002c4fd03e2 0x144268827086e 0xa0400685e70026) (w 0x5c0098260800b 0x1614085e7000a 0x7c40bc80390031 0xc7401c400b802e)))) (q (q (q (w 0x221400586b68073 0x272002c00d000a 0x17dc002400b8126 0x2443048012800b) (w 0xc1fb8058801b 0x69c3254013800a 0xe7c04580db1582 0x194c0a585b50e62)) (q (w 0x1427e81f10ca2 0x1400983f713ea 0x121c28e84188027 0x2c03e80a50a1e) (w 0x3a005c0970122 0x8c2f280ab080e 0xc028827d0462 0x2c2a9865306a6))) (q (q (w 0x2e00180050ca2 0x1400188c100dd 0x11a005c00b13ea 0x4c005808f0ef2) (w 0x18c32a4005800a 0x20c49780830cee 0x2435b80c5011e 0x140ba83d7002e)) (q (w 0x12a4018400b8006 0xcc432a8507049e 0x3e27885590006 0x140ba83d70016) (w 0x8c404a400b8006 0x4e00180510796 0x140ba800b177e 0x104329400b8006))))) (q (q (q (q (w 0xcc4328856b0ad2 0x2c4fa82810006 0xf5c001800502ea 0x156400786508017) (w 0x118c1d28164801f 0xd4c01786df0696 0x19540ca80b5016e 0x2cac2cc86fd17be)) (q (w 0x1fa442b809f1062 0x98401588751116 0x140f880170052 0x8e31380030016) (w 0x212443a803910d5 0x209a015c0170fb6 0x1be415e82c30b82 0x2d142d584210356))) (q (q (w 0x12a411e80b51336 0x1d345128bdf017a 0x1944127837b001e 0xac2ac84f10e9e) (w 0x140f886270046 0x1de435b40238016 0x140448959011e 0x192a011c00b0046)) (q (w 0x1a439885b5004e 0x194c015814b09fe 0x2c00281f10ca2 0x9e01189f50502) (w 0x22c0d384ff0c95 0x16d41b7836d0ad2 0x2b40658c6f0ca2 0xa044fa80270c4e)))) (q (q (q (w 0x140f8800b0046 0x5ac2048020800b 0x15c06d87050d7a 0xdb43a686510952) (w 0x3c32a850706de 0x13c42ac80030662 0x19c11583728017 0xc52007c0a50142)) (q (w 0x3c4d68233010a 0x144428a8073144e 0x154c004400f8006 0x11543a440218006) (w 0x165c3b487e910ce 0x180403f81430032 0x290c00183310ca2 0x14ac0074023802e))) (q (q (w 0x2401086550046 0x3e002800307ae 0x5f4010c6c50101 0x19542f38353142a) (w 0x154c00280030ca2 0x3e0018059001e 0xa403d8021069d 0x2c03a40218096)) (q (w 0x173400783d70012 0x1401240238006 0x13040b44025801e 0x2f7c0c885971336) (w 0x2cac4cf81950492 0x222c3f48857013e 0x189c01288751006 0x8c0028017001e)))))) (q (q (q (q (w 0x7e00f83f0804b 0x2c424803510e9 0x7c3288655049e 0x17340028023004a) (w 0x2f64053400b801e 0x6545fa8bdb1236 0x32c00b80c5021a 0x2c002801308da)) (q (w 0x2774064400f802e 0xca005c00b001e 0x42007c00b07ae 0x140078017065e) (w 0x1600589f50502 0x2400180af0041 0x8dc003400b8006 0x15cc4828aa9088a))) (q (q (w 0x1be436c81fd007a 0x54024810301f2 0x1541988b4b1246 0xf5c00580450c4e) (w 0x10c0ee8017006e 0x34016804d0006 0xfc0054007800a 0xda2003c005000e)) (q (w 0x17403e83f51232 0x11402780970122 0x2e001805b000a 0xb449081dd0085) (w 0x2e002804d0016 0x1c5c333817101fd 0x19944908099018e 0x114005805f1282)))) (q (q (q (w 0x26c03880030662 0x1e002804d000e 0x1e00380050039 0xffc1fe804f043d) (w 0xe9404a8065029e 0x16c00b806b0186 0xec00280070006 0x49c1ab4007800a)) (q (w 0x5c426389210132 0xcc433280c30b7a 0x11400380530006 0xf5c002804d0b32) (w 0xda2001c0050076 0xc030400587ea 0x2e001801a800f 0x2a4002890700ed))) (q (q (w 0x12c052800100da 0x25c037809100ba 0x2c02d889d009e 0x29f444740018006) (w 0x20b400087ff00b2 0x6001800b110e 0x158400480bb000d 0x1c005800110e2)) (q (w 0x6444e40018006 0x41eb8003000e 0x1e2000c00305fe 0x10006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  intro h2 h43 h44 h48 h50 h52 h55 h58 h59 h61 h64 h107 h110 h114 h123 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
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
  have u112 := (R u48 Z2435 48)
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
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4046,(R u1 Z9 1),(R u1 Z9 1)⟩,Z978,Z1638,(R u50 Z2770 50)⟩,⟨⟨(R u71 Z310 71),(R Z4139 u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),Z1880,Z3325⟩,⟨(R (R Z551 u44 44) u140 140),Z1378,Z2124,Z3665⟩,⟨(R u71 Z729 71),Z1510,(R u107 Z2419 107),(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4065 u91 91),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1028 u5 5),(R u50 Z1701 50),Z2836⟩,⟨(R u1 Z373 1),Z1194,(R u6 Z1918 6),Z3386⟩,⟨Z596,Z1412,(R u123 (R u107 Z2213 107) 123),Z3813⟩,⟨Z792,Z1530,(R u57 Z2499 57),Z3984⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z4087 u124 124),(R Z163 u2 2),(R Z163 u2 2)⟩,(R u6 Z1065 6),Z1752,Z2910⟩,⟨Z428,(R u57 Z1234 57),(R u7 Z1967 7),Z3470⟩,⟨(R u6 Z642 6),(R (R Z1454 u61 61) u157 157),(R (R Z2302 u61 61) u173 173),Z3914⟩,⟨Z856,Z1552,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4008⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4109,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),Z1828,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z460,Z1312,Z2023,Z3555⟩,⟨(R u7 Z691 7),Z1488,(R u48 Z2341 48),Z3946⟩,⟨Z913,(R (R Z1610 u64 64) u160 160),(R Z2750 u125 125),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4050,(R u1 Z17 1),(R u1 Z17 1)⟩,Z998,(R u1 Z1647 1),Z2782⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4156 u115 115),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1163,Z1886,Z3352⟩,⟨Z555,Z1382,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3690⟩,⟨Z745,Z1514,(R u48 Z2439 48),Z3972⟩⟩,⟨⟨⟨Z88,(R Z4072 u91 91),Z88,Z88⟩,Z1037,(R u50 Z1710 50),(R (R (R (R Z2880 u52 52) u55 55) u64 64) u184 184)⟩,⟨(R u1 Z382 1),Z1202,(R u6 Z1924 6),Z3415⟩,⟨Z610,(R (R Z1423 u91 91) u124 124),(R u107 (R Z2218 u105 105) 107),Z3854⟩,⟨(R u1 Z804 1),Z1537,(R u57 Z2506 57),Z3988⟩⟩,⟨⟨⟨Z189,Z4091,Z189,Z189⟩,(R u6 Z1073 6),(R u107 Z1774 107),(R u57 Z2928 57)⟩,⟨Z437,Z1274,(R u71 Z1988 71),Z3491⟩,⟨(R u6 Z651 6),(R (R Z1476 u89 89) u125 125),(R (R Z2326 u110 110) u125 125),(R Z3928 u115 115)⟩,⟨(R Z866 u2 2),Z1560,(R (R (R Z2695 u114 114) u115 115) u124 124),Z4012⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4114,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1116 7),Z1842,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z469,(R (R Z1320 u89 89) u122 122),Z2038,Z3610⟩,⟨(R u7 Z700 7),Z1493,Z2346,(R Z3950 u91 91)⟩,⟨Z925,Z1618,(R u50 Z2754 50),(R Z4031 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4057 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,(R u1 Z1655 1),Z2793⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4160,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1174,Z1895,Z3373⟩,⟨Z566,Z1387,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3706⟩,⟨(R u48 Z752 48),Z1519,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4076 u91 91) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1045,Z1724,Z2890⟩,⟨(R u65 Z396 65),Z1212,(R u70 Z1941 70),Z3424⟩,⟨Z618,Z1428,Z2264,Z3898⟩,⟨(R u65 Z821 65),Z1541,(R u50 Z2560 50),Z3993⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4098,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1079 u150 150),Z1799,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z446 u2 2),Z1283,(R u71 Z1999 71),Z3519⟩,⟨(R u70 Z664 70),(R (R Z1480 u89 89) u125 125),(R u48 Z2331 48),Z3936⟩,⟨Z882,(R (R Z1583 u91 91) u127 127),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4016⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4120 u124 124),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1127 7),Z1848,(R (R (R Z3313 u112 112) u124 124) u127 127)⟩,⟨Z480,(R (R Z1344 u59 59) u155 155),(R u57 Z2070 57),Z3635⟩,⟨(R u7 Z706 7),Z1499,(R u48 Z2384 48),Z3954⟩,⟨Z951,Z1627,(R u50 Z2759 50),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4061,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1019,(R (R Z1687 u105 105) u113 113),(R Z2802 u114 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4164 u127 127),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1184,Z1905,Z3380⟩,⟨Z578,Z1391,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3754⟩,⟨Z771,Z1525,(R u57 (R u50 Z2490 50) 57),Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4081,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1055 u69 69),(R Z1744 u114 114),Z2902⟩,⟨Z421,(R u57 Z1226 57),(R Z1952 u110 110),Z3443⟩,⟨(R Z627 u69 69),Z1442,Z2283,Z3906⟩,⟨Z845,Z1546,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4102,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1093 70),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z453,(R (R Z1293 u58 58) u154 154),Z2011,Z3545⟩,⟨(R u70 Z676 70),Z1484,Z2335,Z3941⟩,⟨Z902,Z1595,Z2736,Z4020⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4135,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),Z1852,Z3319⟩,⟨(R u107 Z507 107),(R (R Z1348 u59 59) u155 155),(R u57 Z2083 57),Z3645⟩,⟨(R u71 Z721 71),Z1506,(R u48 Z2392 48),Z3958⟩,⟨(R (R Z973 u52 52) u148 148),Z1634,(R u50 Z2765 50),(R Z4042 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4047 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,Z984,Z1639,(R u50 Z2771 50)⟩,⟨⟨(R u71 Z311 71),(R Z4153 u115 115),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),Z1881,Z3327⟩,⟨(R (R Z552 u44 44) u140 140),Z1379,Z2126,Z3668⟩,⟨(R u71 Z730 71),Z1511,(R u107 Z2421 107),Z3969⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4066 u91 91),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1032,Z1704,(R (R Z2857 u115 115) u127 127)⟩,⟨(R u1 Z376 1),Z1196,(R u6 Z1920 6),Z3388⟩,⟨(R Z601 u5 5),Z1413,(R u107 Z2214 107),Z3816⟩,⟨(R u1 Z795 1),Z1531,(R u57 Z2502 57),(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4088,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u6 Z1067 6),Z1758,Z2911⟩,⟨Z431,(R u57 Z1235 57),(R u7 Z1971 7),Z3472⟩,⟨(R u6 Z647 6),Z1457,Z2317,Z3916⟩,⟨(R u50 Z858 50),Z1553,(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),(R Z4009 u124 124)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4110 u124 124),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,Z1835,(R (R Z3210 u110 110) u122 122)⟩,⟨Z463,(R (R Z1317 u89 89) u122 122),(R u48 Z2025 48),Z3598⟩,⟨(R u7 Z694 7),Z1490,(R u48 Z2342 48),Z3947⟩,⟨Z916,(R (R Z1612 u64 64) u160 160),(R (R Z2751 u113 113) u125 125),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4051,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z999,(R u1 Z1649 1),Z2783⟩,⟨⟨Z315,(R (R Z4157 u115 115) u127 127),Z315,Z315⟩,Z1168,Z1889,Z3353⟩,⟨Z558,Z1384,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3696⟩,⟨(R u48 Z746 48),Z1516,(R u48 Z2444 48),(R Z3973 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4073 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1039,(R Z1715 u2 2),(R (R (R (R Z2881 u52 52) u55 55) u64 64) u184 184)⟩,⟨(R u1 Z383 1),Z1204,(R u6 Z1925 6),Z3417⟩,⟨Z612,(R (R Z1424 u91 91) u124 124),(R u107 Z2251 107),Z3866⟩,⟨(R u1 Z806 1),Z1538,(R u50 Z2547 50),Z3989⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4093,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1074 6),(R u107 Z1777 107),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z440,Z1275,(R u71 Z1993 71),Z3501⟩,⟨(R u6 Z653 6),(R (R Z1477 u89 89) u125 125),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3930⟩,⟨Z872,Z1562,(R (R (R Z2697 u114 114) u115 115) u124 124),(R Z4013 u127 127)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4117 u115 115),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1118 7),Z1845,(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191)⟩,⟨Z472,(R Z1321 u122 122),Z2043,Z3611⟩,⟨(R u7 Z701 7),Z1494,Z2348,Z3951⟩,⟨(R (R Z948 u91 91) u115 115),Z1620,Z2755,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1003,(R Z1661 u161 161),Z2794⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4161 u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1176,(R Z1900 u69 69),Z3375⟩,⟨Z574,Z1388,(R (R Z2165 u105 105) u110 110),Z3742⟩,⟨(R u48 Z755 48),Z1520,(R (R (R u48 Z2459 48) u64 64) u176 176),(R Z3977 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4077,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1048,Z1730,Z2892⟩,⟨(R u65 Z399 65),(R u57 Z1220 57),(R u70 Z1944 70),Z3425⟩,⟨Z619,Z1433,(R (R Z2275 u112 112) u124 124),Z3901⟩,⟨(R u65 Z824 65),Z1543,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3994⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4099 u124 124),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1086 70),Z1800,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z448,Z1286,(R u71 Z2000 71),Z3521⟩,⟨(R u70 Z667 70),Z1481,(R u48 Z2332 48),(R Z3938 u127 127)⟩,⟨(R Z894 u114 114),(R (R Z1585 u91 91) u127 127),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4121,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1132 u55 55) u151 151),Z1849,(R (R (R Z3315 u112 112) u124 124) u127 127)⟩,⟨(R Z496 u43 43),(R (R Z1345 u59 59) u155 155),(R u57 Z2072 57),Z3641⟩,⟨(R u71 Z714 71),Z1500,(R u48 Z2385 48),Z3955⟩,⟨Z952,Z1628,(R u50 Z2760 50),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4062 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,Z1693,(R Z2804 u114 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4165 u124 124),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1186,(R u6 Z1912 6),Z3382⟩,⟨Z579,Z1393,(R u123 (R u107 Z2202 107) 123),Z3756⟩,⟨Z777,Z1526,(R u57 (R u50 Z2493 50) 57),Z3981⟩⟩,⟨⟨⟨Z141,(R Z4084 u115 115),Z141,Z141⟩,Z1057,(R Z1745 u114 114),Z2903⟩,⟨Z424,(R u57 Z1229 57),Z1958,Z3445⟩,⟨(R Z628 u69 69),(R (R Z1450 u61 61) u157 157),(R (R Z2297 u61 61) u173 173),Z3908⟩,⟨Z847,Z1547,Z2610,(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4104,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z3206 u122 122) u125 125)⟩,⟨Z454,(R (R Z1294 u58 58) u154 154),(R u48 Z2016 48),Z3546⟩,⟨(R Z682 u110 110),Z1485,Z2337,Z3942⟩,⟨Z905,Z1599,Z2742,Z4021⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4136,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1148 71),Z1866,Z3320⟩,⟨(R Z521 u91 91),Z1375,(R Z2086 u43 43),Z3651⟩,⟨(R u71 Z723 71),Z1507,Z2396,Z3961⟩,⟨(R (R Z975 u52 52) u148 148),Z1635,(R u50 Z2766 50),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4048 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,Z986,Z1640,Z2777⟩,⟨⟨(R u71 Z312 71),(R Z4154 u115 115),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),Z1883,Z3328⟩,⟨(R (R Z553 u44 44) u140 140),Z1380,Z2135,Z3670⟩,⟨(R u71 Z732 71),Z1512,(R (R Z2432 u112 112) u127 127),Z3970⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4068 u91 91),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1034,(R u50 Z1705 50),(R (R Z2858 u115 115) u127 127)⟩,⟨(R u1 Z377 1),Z1198,(R u6 Z1921 6),Z3390⟩,⟨(R Z602 u5 5),Z1415,(R u123 (R u107 Z2215 107) 123),Z3817⟩,⟨(R u1 Z798 1),Z1534,(R u57 Z2503 57),(R Z3986 u91 91)⟩⟩,⟨⟨⟨Z187,(R Z4089 u127 127),Z187,Z187⟩,(R u6 Z1069 6),(R Z1768 u43 43),(R u57 Z2926 57)⟩,⟨Z433,Z1237,(R u7 Z1973 7),Z3488⟩,⟨(R u6 Z648 6),Z1462,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3918⟩,⟨(R u50 Z860 50),Z1555,Z2692,(R Z4010 u124 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4111,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,Z1837,(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191)⟩,⟨Z466,(R (R Z1318 u89 89) u122 122),(R u48 Z2028 48),Z3602⟩,⟨(R u7 Z695 7),Z1491,(R u48 Z2343 48),Z3948⟩,⟨Z919,(R (R Z1613 u64 64) u160 160),(R (R Z2752 u113 113) u125 125),(R Z4029 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1000,(R u1 Z1650 1),Z2787⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4158,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1170,Z1890,Z3359⟩,⟨Z560,Z1385,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3701⟩,⟨(R u48 Z749 48),Z1517,(R u48 Z2450 48),(R Z3974 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4074 u91 91) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1041,Z1720,(R (R (R (R Z2884 u52 52) u55 55) u64 64) u184 184)⟩,⟨(R u1 Z386 1),Z1207,(R u70 Z1935 70),Z3420⟩,⟨Z613,(R (R Z1425 u91 91) u124 124),(R u107 Z2253 107),Z3868⟩,⟨(R u1 Z811 1),Z1539,(R u50 Z2548 50),Z3990⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4096 u115 115),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1076 6),(R u107 Z1783 107),Z3158⟩,⟨(R Z442 u2 2),Z1277,(R u71 Z1994 71),Z3505⟩,⟨(R Z656 u142 142),(R Z1478 u125 125),(R (R Z2328 u105 105) u125 125),Z3932⟩,⟨Z873,Z1563,Z2700,(R Z4014 u127 127)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4118,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1122 7),Z1846,Z3305⟩,⟨Z474,Z1327,Z2049,Z3613⟩,⟨(R u7 Z703 7),Z1496,Z2354,Z3952⟩,⟨(R (R Z949 u91 91) u115 115),Z1623,Z2757,(R Z4033 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1004,(R u65 Z1673 65),(R Z2800 u114 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4162 u124 124),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1178,(R Z1901 u69 69),Z3376⟩,⟨Z576,Z1389,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3746⟩,⟨(R u48 Z758 48),Z1522,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),(R Z3978 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4078,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1051 u69 69),(R Z1742 u114 114),Z2896⟩,⟨(R u65 Z405 65),(R u57 Z1223 57),(R u70 Z1947 70),Z3427⟩,⟨Z622,Z1439,Z2276,Z3902⟩,⟨(R u65 Z830 65),Z1544,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3997⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4100,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),Z1806,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z450,(R (R Z1291 u58 58) u154 154),(R u71 Z2002 71),Z3522⟩,⟨(R u70 Z670 70),Z1482,(R u48 Z2333 48),Z3939⟩,⟨(R Z896 u114 114),(R (R Z1586 u91 91) u127 127),(R (R Z2725 u61 61) u181 181),Z4018⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4122 u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),Z1850,Z3317⟩,⟨(R Z500 u43 43),(R (R Z1346 u59 59) u155 155),(R u57 Z2074 57),Z3642⟩,⟨(R u71 Z717 71),Z1502,(R u48 Z2386 48),Z3956⟩,⟨Z957,Z1629,Z2761,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4063 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1025 u5 5),(R u50 Z1696 50),(R Z2805 u114 114)⟩,⟨⟨Z368,(R (R Z4166 u124 124) u127 127),Z368,Z368⟩,Z1187,(R u6 Z1914 6),Z3384⟩,⟨Z580,Z1394,(R u123 (R u107 Z2204 107) 123),Z3810⟩,⟨(R Z787 u112 112),Z1528,(R u57 (R u50 Z2496 50) 57),Z3982⟩⟩,⟨⟨⟨Z161,Z4085,Z161,Z161⟩,(R u6 Z1060 6),Z1746,Z2907⟩,⟨Z425,(R u57 Z1231 57),(R u7 Z1962 7),Z3446⟩,⟨Z633,(R (R Z1451 u61 61) u157 157),(R (R Z2299 u61 61) u173 173),(R Z3910 u91 91)⟩,⟨(R u50 Z849 50),Z1549,(R (R (R (R Z2615 u52 52) u55 55) u59 59) u179 179),Z4005⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4107 u115 115),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1100 70),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z457,(R (R Z1295 u58 58) u154 154),(R u48 Z2019 48),Z3547⟩,⟨Z686,Z1486,Z2339,Z3944⟩,⟨Z907,Z1601,(R (R Z2747 u113 113) u125 125),Z4023⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4137 u124 124),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),(R Z1874 u5 5),Z3321⟩,⟨Z527,Z1376,Z2117,Z3661⟩,⟨(R u71 Z726 71),Z1508,Z2398,Z3962⟩,⟨(R (R Z976 u52 52) u148 148),Z1636,Z2767,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4049,(R u1 Z16 1),(R u1 Z16 1)⟩,Z990,(R u1 Z1644 1),Z2781⟩,⟨⟨(R u71 Z313 71),(R (R Z4155 u115 115) u124 124),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,Z1884,Z3351⟩,⟨Z554,Z1381,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3689⟩,⟨Z739,Z1513,(R u48 Z2437 48),Z3971⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4071 u91 91) u115 115),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1035,(R u50 Z1707 50),Z2859⟩,⟨(R u1 Z379 1),Z1200,(R u6 Z1923 6),Z3413⟩,⟨Z609,Z1418,(R u123 (R u107 Z2216 107) 123),Z3823⟩,⟨(R u1 Z800 1),Z1535,(R u57 Z2505 57),Z3987⟩⟩,⟨⟨⟨Z188,Z4090,Z188,Z188⟩,(R u6 Z1071 6),(R Z1772 u43 43),(R u57 Z2927 57)⟩,⟨Z434,Z1269,(R u7 Z1976 7),Z3489⟩,⟨(R u6 Z650 6),Z1468,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3922⟩,⟨(R u50 Z863 50),Z1558,(R (R (R Z2694 u114 114) u115 115) u124 124),Z4011⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4112 u127 127),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1113 7),Z1839,(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191)⟩,⟨Z468,(R (R Z1319 u89 89) u122 122),Z2034,Z3603⟩,⟨(R u7 Z697 7),Z1492,(R u48 Z2345 48),(R Z3949 u91 91)⟩,⟨Z924,Z1617,Z2753,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4054,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,(R u1 Z1653 1),Z2788⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4159 u124 124),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1172,Z1892,Z3372⟩,⟨Z564,Z1386,Z2158,Z3703⟩,⟨Z751,Z1518,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4075 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1043,Z1721,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z391 u137 137),Z1210,(R u70 Z1938 70),Z3422⟩,⟨Z616,(R (R Z1426 u91 91) u124 124),(R u107 Z2258 107),Z3897⟩,⟨(R Z814 u145 145),Z1540,(R u50 Z2551 50),Z3991⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4097,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1077 6),(R Z1795 u115 115),Z3178⟩,⟨(R Z443 u2 2),Z1280,(R u71 Z1997 71),Z3517⟩,⟨(R u70 Z661 70),(R (R Z1479 u89 89) u125 125),(R u48 Z2330 48),(R Z3934 u124 124)⟩,⟨Z876,(R (R Z1582 u91 91) u127 127),Z2707,Z4015⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4119,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1124 7),Z1847,(R (R (R Z3311 u112 112) u124 124) u127 127)⟩,⟨Z477,Z1333,(R Z2061 u112 112),Z3632⟩,⟨(R u7 Z704 7),Z1497,Z2382,Z3953⟩,⟨(R (R Z950 u91 91) u115 115),Z1626,(R u50 Z2758 50),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4060 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1013,(R u65 Z1679 65),(R Z2801 u114 114)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4163,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1181,(R Z1902 u69 69),Z3378⟩,⟨Z577,Z1390,(R (R Z2167 u105 105) u122 122),Z3750⟩,⟨Z760,Z1523,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4079,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1053 u69 69),(R Z1743 u114 114),Z2899⟩,⟨(R (R Z417 u89 89) u105 105),(R u57 Z1225 57),(R u70 Z1950 70),Z3441⟩,⟨Z625,Z1440,Z2277,Z3904⟩,⟨(R (R Z840 u89 89) u113 113),Z1545,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3998⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),(R Z4101 u127 127),(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u70 Z1091 70),Z1812,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z451,(R (R Z1292 u58 58) u154 154),(R u71 Z2004 71),Z3524⟩,⟨(R u70 Z673 70),Z1483,Z2334,Z3940⟩,⟨Z898,Z1587,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4019⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4134 u115 115),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),Z1851,Z3318⟩,⟨(R u107 Z504 107),(R (R Z1347 u59 59) u155 155),(R u57 Z2081 57),Z3644⟩,⟨(R u71 Z720 71),Z1505,(R u48 Z2390 48),Z3957⟩,⟨Z963,Z1633,(R u50 Z2764 50),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4064 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1027 u5 5),Z1698,Z2835⟩,⟨⟨(R u1 Z370 1),(R Z4167 u127 127),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1191,(R u6 Z1915 6),Z3385⟩,⟨Z590,Z1395,(R u123 (R u107 Z2206 107) 123),Z3811⟩,⟨(R Z790 u112 112),Z1529,(R u57 (R u50 Z2497 50) 57),Z3983⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4086,(R Z162 u2 2),(R Z162 u2 2)⟩,(R u6 Z1063 6),Z1749,Z2909⟩,⟨Z427,(R u57 Z1232 57),(R u7 Z1965 7),Z3469⟩,⟨(R u6 Z635 6),(R (R Z1453 u61 61) u157 157),(R (R Z2301 u61 61) u173 173),Z3912⟩,⟨(R u50 Z854 50),Z1550,(R (R (R (R Z2616 u52 52) u55 55) u59 59) u179 179),Z4007⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4108,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1102 70),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z3208 u110 110) u125 125)⟩,⟨Z459,Z1307,(R u48 Z2022 48),Z3550⟩,⟨(R u7 Z688 7),Z1487,(R u48 Z2340 48),Z3945⟩,⟨Z911,(R (R Z1609 u64 64) u160 160),(R (R Z2748 u113 113) u125 125),(R Z4026 u115 115)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4138,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1152 71),(R Z1875 u5 5),Z3323⟩,⟨(R (R Z550 u44 44) u140 140),Z1377,Z2122,Z3663⟩,⟨(R u71 Z727 71),Z1509,(R Z2408 u43 43),(R Z3967 u115 115)⟩,⟨(R (R Z977 u52 52) u148 148),Z1637,Z2768,(R Z4045 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
