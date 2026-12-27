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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10201579544) (lf 155655) (lf 155655)) (lf 95668787273862) (lf 141300197728417) (lf 132507057873069)) (node (node (lf 1695889) (lf 119860995244116) (lf 1695889) (lf 1695889)) (lf 401455) (lf 1663051) (lf 3162371)) (node (lf 18143619768329) (lf 279253966913847318) (lf 12470404363979179180050) (lf 3227973)) (node (lf 12819112095) (lf 95507501207548606221221916) (lf 69825364451359) (lf 12482723847))) (node (node (node (lf 873787397950718084) (lf 105565196386356) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521225897) (lf 3615931174303144902723) (lf 7584145455)) (node (node (lf 1712273) (lf 16912449638) (lf 1712273) (lf 1712273)) (lf 62126769446959) (lf 5167996997) (lf 3293453)) (node (lf 7969822190145161560200) (lf 31339638497305) (lf 1827033) (lf 3178845)) (node (lf 4362346521) (lf 139101174472877) (lf 811043) (lf 983047))) (node (node (node (lf 9740061028098951421958) (lf 15704342582) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 102816082649251) (lf 117111747289283) (lf 62129655382064)) (node (lf 29138736029715) (lf 7084346957107568115856) (lf 5436465223) (lf 3277079)) (node (lf 1286173) (lf 34638576115739) (lf 423388948615282714) (lf 3187075)) (node (lf 11476967587) (lf 69823350956063) (lf 132506789159081) (lf 12885426193))) (node (node (node (lf 1286277) (lf 116561118134336) (lf 1286277) (lf 1286277)) (lf 7315234853) (lf 44535120453701) (lf 8389492828)) (node (lf 117110136283283) (lf 270246767524986916) (lf 5436465225) (lf 3244331)) (node (lf 12684894365) (lf 35738222026805) (lf 68725718605901) (lf 15704563818)) (node (lf 99517413531813) (lf 105015844126878) (lf 7584194667) (lf 16912449553)))) (node (node (node (node (lf 548883) (lf 105564391079976) (lf 548883) (lf 548883)) (lf 26940786663433) (lf 9445602264933595545776) (lf 139104396091565)) (node (node (lf 1433759) (lf 14228062292) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 120410416455883) (lf 3227907)) (node (lf 252219172996694024) (lf 31339772813353) (lf 46734814781461) (lf 3227975)) (node (lf 14966579355) (lf 106115557187765) (lf 122610177917086) (lf 13422362631))) (node (node (node (lf 1613957) (lf 12080431156) (lf 1613957) (lf 1613957)) (lf 8560118009301034123400) (lf 1613893) (lf 7181492303)) (node (node (lf 3422724115) (lf 138554169589866) (lf 3422724115) (lf 3422724115)) (lf 62126769446953) (lf 6241755205) (lf 3244303)) (node (lf 10404368998033204142098) (lf 66524816023593) (lf 1826967) (lf 3318163)) (node (lf 725166411895472272) (lf 9298023808194401697964) (lf 7181459523) (lf 1032199))) (node (node (node (lf 6198790635083801870468) (lf 1032246) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 837765199746654370) (lf 954875284410613892) (lf 141303419314353)) (node (lf 29139004497941) (lf 3557187619) (lf 6375989323) (lf 3277083)) (node (lf 6241361947) (lf 279256166205571098) (lf 122610245001371) (lf 1089553)) (node (lf 24741763391523) (lf 69823216705583) (lf 1925227) (lf 14227767313))) (node (node (node (lf 1679533) (lf 131954281152576) (lf 1679533) (lf 1679533)) (lf 11611234469) (lf 40136872591368) (lf 17181941996)) (node (lf 117110136348821) (lf 270246767524872212) (lf 7583965257) (lf 3211569)) (node (lf 2214846491) (lf 33539064504365) (lf 6241820701) (lf 1089662)) (node (lf 1368103) (lf 35738221944865) (lf 68726792478797) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 11275124776) (lf 1335429) (lf 1335429)) (lf 252224121671548936) (lf 9445602263833815416992) (lf 1135037413930401964)) (node (node (lf 1187857) (lf 128657491050586) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 129207314784459) (lf 3350935)) (node (lf 88520954929289) (lf 35737953558553) (lf 46734747664404) (lf 3260747)) (node (lf 1318945) (lf 103916399665325) (lf 6308986960) (lf 14630469639))) (node (node (node (lf 319495) (lf 138550545711156) (lf 319495) (lf 319495)) (lf 10994520702001000833058) (lf 5704818755) (lf 8523669583)) (node (node (lf 5570224147) (lf 16107159664) (lf 5570224147) (lf 5570224147)) (lf 106114751783085) (lf 13758980293) (lf 3178773)) (node (lf 120407060603027) (lf 106115288703129) (lf 14564368537) (lf 3309933)) (node (lf 2885984291) (lf 1564735) (lf 6644342821) (lf 11274616849))) (node (node (node (lf 630801) (lf 119859250413626) (lf 630801) (lf 630801)) (lf 3288703019) (lf 56630151012419) (lf 1153054011328954544)) (node (lf 10182836931263069331474) (lf 3691405331) (lf 778319) (lf 3178789)) (node (lf 4093878293) (lf 103916399583387) (lf 14698496154) (lf 12080685108)) (node (lf 29140078370853) (lf 96111964126363120197550110) (lf 486447590205374506) (lf 835601))) (node (node (node (lf 647185) (lf 116561655005256) (lf 647185) (lf 647185)) (lf 12684992677) (lf 128107132035269) (lf 16980476092)) (node (lf 30238247673875) (lf 103366442524820) (lf 132505178579145) (lf 3277117)) (node (lf 2080595991) (lf 68723570860061) (lf 68725718556701) (lf 1187975)) (node (lf 56628540153895) (lf 292766964886405152) (lf 7584194605) (lf 105563317338136)))) (node (node (node (node (lf 1597575) (lf 138549740404776) (lf 1597575) (lf 1597575)) (lf 128104447402149) (lf 5570601027) (lf 7584178255)) (node (node (lf 663569) (lf 14630764634) (lf 663569) (lf 663569)) (lf 12819226791) (lf 129207314768067) (lf 3178765)) (node (lf 7969714099905612644488) (lf 66524279136281) (lf 118761551593620) (lf 3342673)) (node (lf 4362346527) (lf 139100906021021) (lf 6174670880) (lf 15704342535))) (node (node (node (lf 1368199) (lf 13422362678) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 5704884293) (lf 13503584173789402480686)) (node (lf 10403094675) (lf 106114751766697) (lf 15906480325) (lf 3326229)) (node (lf 120409073901723) (lf 105565532881048) (lf 1794139) (lf 3285391)) (node (lf 3422904355) (lf 35738356211759) (lf 6577225764) (lf 442385))) (node (node (node (lf 1207006484530167824) (lf 12483231802) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 3288703013) (lf 13893181639) (lf 679987)) (node (lf 99516071190675) (lf 33538661834789) (lf 14966972619) (lf 3211559)) (node (lf 10805813403) (lf 855787295844155546) (lf 8389369947) (lf 13422862408)) (node (lf 10773132750418941878306) (lf 106115691405471) (lf 129758144315562) (lf 16107044881))) (node (node (node (lf 647199) (lf 131954818023496) (lf 647199) (lf 647199)) (lf 1433647) (lf 8560226109437932765320) (lf 141304224686273)) (node (lf 10671562903) (lf 30239992635415) (lf 5704933443) (lf 3309887)) (node (lf 6375596055) (lf 68723839311917) (lf 8523604059) (lf 12080021511)) (node (lf 88859811084653856798556166) (lf 141300197744801) (lf 8389500973) (lf 128653061865496))))) (node (node (node (node (node (lf 286727) (lf 98967321215016) (lf 286727) (lf 286727)) (lf 95668720124038) (lf 141300197695665) (lf 139104127639757)) (node (node (lf 1302663) (lf 14227914836) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 58829979639883) (lf 3187075)) (node (lf 18143619751945) (lf 279253416822489110) (lf 1744981) (lf 3342661)) (node (lf 14966595743) (lf 95509714830349899919622172) (lf 12913288357382577569822) (lf 12483354682))) (node (node (node (lf 1122437) (lf 109963242962996) (lf 1122437) (lf 1122437)) (lf 6789194545579406164104) (lf 13624713411) (lf 8523751503)) (node (node (lf 1204243) (lf 1032294) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 5436448837) (lf 3326221)) (node (lf 1269787) (lf 66524279119913) (lf 1777815) (lf 3277149)) (node (lf 87045020344130017658339344) (lf 139101174472861) (lf 7181492323) (lf 1106040))) (node (node (node (lf 9740205143287027277830) (lf 16107044918) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 129204361715875) (lf 117111747322053) (lf 141303419347177)) (node (lf 46730922074131) (lf 8855234388183685070992) (lf 6376005711) (lf 3162395)) (node (lf 2214830107) (lf 34638576050203) (lf 423388948615217178) (lf 3219847)) (node (lf 11476983971) (lf 34638576148527) (lf 16108036296) (lf 12886089792))) (node (node (node (lf 1417349) (lf 119859653066816) (lf 1417349) (lf 1417349)) (lf 7315365933) (lf 44535120453641) (lf 8389492796)) (node (lf 99516339658901) (lf 270246767524986900) (lf 7583965263) (lf 3260715)) (node (lf 12684861589) (lf 35738222026797) (lf 68725718605853) (lf 16107217008)) (node (lf 774711505958748292) (lf 1581121) (lf 8389501035) (lf 16912621692)))) (node (node (node (node (lf 548899) (lf 109962437656616) (lf 548899) (lf 548899)) (lf 26940786647049) (lf 9445602264933595545760) (lf 1135039063399416012)) (node (node (lf 1695903) (lf 138552693194836) (lf 1695903) (lf 1695903)) (lf 385063) (lf 129206509478091) (lf 3260675)) (node (lf 252219172996677640) (lf 31339772813337) (lf 51132995510293) (lf 3342663)) (node (lf 12819095703) (lf 106115557187757) (lf 6376104017) (lf 13422878792))) (node (node (node (lf 1105927) (lf 128654940913716) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 4899512387) (lf 7181492271)) (node (node (lf 5570207763) (lf 15704506474) (lf 5570207763) (lf 5570207763)) (lf 91880723694654925561987088) (lf 7315497029) (lf 3260687)) (node (lf 102815008792731) (lf 66524816023577) (lf 1630359) (lf 3178861)) (node (lf 864779649745617040) (lf 9298023808194401697948) (lf 7181459491) (lf 1106046))) (node (node (node (lf 7379382255801213173892) (lf 105565599039546) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053937981860438178) (lf 954875284611965060) (lf 1153054011597586608)) (node (lf 46731190542357) (lf 3557187603) (lf 647243) (lf 3178785)) (node (lf 2214830101) (lf 270248416591036442) (lf 14899962058) (lf 1187973)) (node (lf 29139809902627) (lf 69823216705567) (lf 59930565173291) (lf 14228267092))) (node (node (node (lf 918828892453732484) (lf 12885884992) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992683) (lf 43985364631560) (lf 140754468831420)) (node (lf 6641530511650192507012) (lf 103916265447573) (lf 101553901283135817486237712) (lf 3244337)) (node (lf 2214846487) (lf 33539064504349) (lf 8389369933) (lf 139271)) (node (lf 30239321546787) (lf 292768064666533936) (lf 68726792478765) (lf 98966247473176)))) (node (node (node (node (lf 1597573) (lf 128654135607336) (lf 1597573) (lf 1597573)) (lf 252227970163589128) (lf 1597507) (lf 1135039063399170220)) (node (node (lf 139273) (lf 131956025983066) (lf 139273) (lf 139273)) (lf 12819243183) (lf 120410416439491) (lf 3178761)) (node (lf 119307817394327) (lf 66524816023607) (lf 50583239688212) (lf 3342667)) (node (lf 2214846493) (lf 103916399665309) (lf 6308986912) (lf 14630838362))) (node (node (node (lf 581639) (lf 12080627764) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 46734412161093) (lf 8523669551)) (node (node (lf 5570256915) (lf 16912449656) (lf 5570256915) (lf 5570256915)) (lf 106114751783081) (lf 15906480331) (lf 3195157)) (node (lf 120409073885339) (lf 101716973658265) (lf 14564270233) (lf 3342701)) (node (lf 3422855203) (lf 35738356244535) (lf 7315431461) (lf 11275477032))) (node (node (node (lf 368669) (lf 12483084346) (lf 368669) (lf 368669)) (lf 3020251173) (lf 12027628456416746422278) (lf 9445818463007429755056)) (node (lf 10182981046451145187346) (lf 3959840803) (lf 14027448523) (lf 3195173)) (node (lf 6241361941) (lf 105015911211163) (lf 122060489179290) (lf 1089590)) (node (lf 3020234789) (lf 96114251527134608856825886) (lf 130307900137643) (lf 1187942))) (node (node (node (lf 253959) (lf 119860189937736) (lf 253959) (lf 253959)) (lf 15906218149) (lf 128107668906181) (lf 140754468831420)) (node (lf 30238650343447) (lf 101167217803412) (lf 941365585509941392) (lf 3309885)) (node (lf 4228112411) (lf 35738221977645) (lf 105181121517887267174711324) (lf 10201653272)) (node (lf 56628540137507) (lf 141300197744829) (lf 68727060930637) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 11275321384) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 6644342851) (lf 7584178223)) (node (node (lf 1187977) (lf 15704342630) (lf 1187977) (lf 1187977)) (lf 855780697969082534) (lf 1053955576194228418) (lf 3195149)) (node (lf 7969822190145161576596) (lf 35737953542185) (lf 14497259668) (lf 3195219)) (node (lf 35736342732825) (lf 106115557138605) (lf 843875) (lf 15704580202))) (node (node (node (lf 1630343) (lf 14227767350) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 11953868503918762827842) (lf 1974385)) (node (lf 10403111059) (lf 132503030833321) (lf 1062963875027697860) (lf 3162391)) (node (lf 120409073868947) (lf 105565532782744) (lf 52233044189267) (lf 3309935)) (node (lf 6644129827) (lf 35738356211743) (lf 7248314404) (lf 1187894))) (node (node (node (lf 1286289) (lf 138550948364346) (lf 1286289) (lf 1286289)) (lf 4094042157) (lf 13893165251) (lf 6577340466)) (node (lf 117108257235091) (lf 33538661834773) (lf 14966972615) (lf 3227943)) (node (lf 10537361557) (lf 103366643761306) (lf 6241869853) (lf 14228168788)) (node (lf 95119098552483) (lf 105565935583406) (lf 129758144315562) (lf 16107315312))) (node (node (node (lf 9961593105864873607174) (lf 13422755912) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719403) (lf 8560262138234951729288) (lf 17249042672)) (node (lf 711652314142883974) (lf 279253966913945638) (lf 5704933395) (lf 3350935)) (node (lf 6375858207) (lf 68723839311901) (lf 6376087583) (lf 12080701492)) (node (lf 88859811120685952352403462) (lf 141300197728441) (lf 110016824881924623630434348) (lf 131951596797976))))) (node (node (node (node (node (lf 548871) (lf 11274731560) (lf 548871) (lf 548871)) (lf 1384489) (lf 141300197630113) (lf 139104127639725)) (node (node (lf 1433735) (lf 128657088397396) (lf 1433735) (lf 1433735)) (lf 4228243499) (lf 12175256455500821782594) (lf 3195139)) (node (lf 252219172996694036) (lf 1515577) (lf 51132995625029) (lf 3162439)) (node (lf 10671579287) (lf 95509714816837451367415836) (lf 14967070927) (lf 12885426183))) (node (node (node (lf 1220741) (lf 116560312827956) (lf 1220741) (lf 1220741)) (lf 8560081976655523119240) (lf 13624729795) (lf 8523751471)) (node (node (lf 1543675923) (lf 131957099724906) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 6241787981) (lf 3162383)) (node (lf 50031738740763) (lf 66524279119897) (lf 1827015) (lf 3162463)) (node (lf 106113677910169) (lf 139100905971885) (lf 6913024067) (lf 16912449543))) (node (node (node (lf 9740205152083120300038) (lf 983094) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129205167055019) (lf 918844288368394372) (lf 141303419347153)) (node (lf 46731190509587) (lf 3691421747) (lf 663631) (lf 3195163)) (node (lf 1946378261) (lf 279256166205636650) (lf 414381199000682522) (lf 1089543)) (node (lf 93469629776035) (lf 34638576148511) (lf 16108036264) (lf 13422362641))) (node (node (node (lf 1417373) (lf 12885737536) (lf 1417373) (lf 1417373)) (lf 3984766962290204688420) (lf 44535120437257) (lf 8389361724)) (node (lf 117108525703317) (lf 252230719546621972) (lf 5436448841) (lf 3309867)) (node (lf 846764701413228692) (lf 35738222026781) (lf 6241820749) (lf 1089656)) (node (lf 810740302977712260) (lf 35738222010417) (lf 7315742797) (lf 1032209)))) (node (node (node (node (lf 1161964990027153414) (lf 116559507521576) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 2066251531580122365960) (lf 9445602264933595480224) (lf 1135039063399415980)) (node (node (lf 1695919) (lf 14228111444) (lf 1695919) (lf 1695919)) (lf 516143) (lf 120410282221763) (lf 3293443)) (node (lf 88520954929301) (lf 66524279136309) (lf 50583239802948) (lf 3162443)) (node (lf 14966579351) (lf 106115557187741) (lf 6376103969) (lf 14227767303))) (node (node (node (lf 73735) (lf 131953475846196) (lf 73735) (lf 73735)) (lf 1400875) (lf 46734412128323) (lf 8523702351)) (node (node (lf 1812127763) (lf 16107110512) (lf 1812127763) (lf 1812127763)) (lf 91882494582086001678942224) (lf 7315628109) (lf 3293455)) (node (lf 120407194837147) (lf 66524279021593) (lf 122060287819926) (lf 3195245)) (node (lf 1335331) (lf 9298023808194401632412) (lf 7315677253) (lf 10200743953))) (node (node (node (lf 237585) (lf 109963645616186) (lf 237585) (lf 237585)) (lf 1053944578930204834) (lf 1630279) (lf 1085497268139327664)) (node (lf 46732801155093) (lf 3959873587) (lf 6375989319) (lf 3211553)) (node (lf 4093911069) (lf 279255615845777434) (lf 14899962010) (lf 10201636888)) (node (lf 2751766563) (lf 69823216672815) (lf 7181459531) (lf 14630469649))) (node (node (node (lf 253969) (lf 138551351017536) (lf 253969) (lf 253969)) (lf 15906218155) (lf 43985364615176) (lf 17181941948)) (node (lf 7822122132367603810436) (lf 103915996881045) (lf 114912858317001) (lf 3309873)) (node (lf 4228128799) (lf 68723570860085) (lf 8389369885) (lf 1187847)) (node (lf 56627600613411) (lf 292768064666533920) (lf 8389533805) (lf 10200989720)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (lf 252227970163572744) (lf 4765294659) (lf 7584178279)) (node (node (lf 270353) (lf 14630715482) (lf 270353) (lf 270353)) (lf 11745452199) (lf 129206509461699) (lf 3211529)) (node (lf 88520954912905) (lf 31339772715033) (lf 119311307415701) (lf 3178833)) (node (lf 35736342749209) (lf 139100906021045) (lf 51683221176352) (lf 835591))) (node (node (node (lf 1122439) (lf 12482723894) (lf 1122439) (lf 1122439)) (lf 10994736881380318609451) (lf 5167980613) (lf 13503521123394619293742)) (node (node (lf 3025491222364862709779) (lf 1032312) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030849705) (lf 14027432133) (lf 3227925)) (node (lf 102815008776339) (lf 106115288604825) (lf 119311307448473) (lf 3162479)) (node (lf 2886000675) (lf 35738356244511) (lf 7248560196) (lf 12080021521))) (node (node (node (lf 630813) (lf 128655343566906) (lf 630813) (lf 630813)) (lf 4094009387) (lf 12027736546106338197510) (lf 811091)) (node (lf 10182981059645553156114) (lf 3959840787) (lf 14966989007) (lf 3227941)) (node (lf 6241624093) (lf 104466222637226) (lf 6241869909) (lf 12483338298)) (node (lf 3557105701) (lf 96114251522628260181950494) (lf 15839617226) (lf 15704342545))) (node (node (node (lf 647175) (lf 13422608456) (lf 647175) (lf 647175)) (lf 15906349229) (lf 8560262142083443769540) (lf 8523604031)) (node (lf 10256524826167014998022) (lf 103366241058964) (lf 1080978823360118928) (lf 3211583)) (node (lf 6375596059) (lf 35738221977629) (lf 1826911) (lf 11274616839)) (node (lf 56628540203047) (lf 106115691389105) (lf 68727060930605) (lf 119856968712216)))) (node (node (node (node (lf 1597587) (lf 12080037940) (lf 1597587) (lf 1597587)) (lf 128105521160359) (lf 5033746499) (lf 8523751527)) (node (node (lf 1319057) (lf 16107044966) (lf 1319057) (lf 1319057)) (lf 1450033) (lf 1053962173398221003) (lf 3244301)) (node (lf 7969822186296669536392) (lf 35737953542169) (lf 118761551593620) (lf 3227987)) (node (lf 2214830105) (lf 106115557138589) (lf 876643) (lf 16107044871))) (node (node (node (lf 1122313) (lf 14630469686) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 112713432342723) (lf 7584194641)) (node (lf 84672462880915) (lf 132504104607917) (lf 1695823) (lf 3211543)) (node (lf 837756402579759250) (lf 1531963) (lf 51133398278171) (lf 3342703)) (node (lf 3615787041520735256611) (lf 69823350956087) (lf 6912794663) (lf 12482723857))) (node (node (node (lf 1417361) (lf 12483280954) (lf 1417361) (lf 1417361)) (lf 7315267629) (lf 927851487757353094) (lf 2072701)) (node (lf 99516339626131) (lf 29140480991253) (lf 999913480378728646) (lf 3162411)) (node (lf 12684861595) (lf 104466155389082) (lf 51133398294605) (lf 14630821978)) (node (lf 99517145063587) (lf 105565935583390) (lf 15772237994) (lf 983057))) (node (node (node (lf 1302673) (lf 138551887888456) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 8560262142083443769480) (lf 17249042624)) (node (lf 1253401) (lf 279253966913945622) (lf 6107586627) (lf 3178821)) (node (lf 10805829787) (lf 68723570810925) (lf 8523604047) (lf 442375)) (node (lf 96218610196643) (lf 106115557105825) (lf 139104396091627) (lf 10201530392))))) (node (node (node (node (node (lf 286739) (lf 102265856147496) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 7121298999747529801888) (lf 139104396091597)) (node (node (lf 1695879) (lf 131955623329876) (lf 1695879) (lf 1695879)) (lf 385067) (lf 12175328513094859710530) (lf 3219847)) (node (lf 252215324504653832) (lf 35737953558581) (lf 51132995624981) (lf 3211591)) (node (lf 12819095707) (lf 95509714830349899516968988) (lf 14967070879) (lf 12886007872))) (node (node (node (lf 1351813) (lf 119858847760436) (lf 1351813) (lf 1351813)) (lf 8560118005452542083208) (lf 111063963566275) (lf 8523702375)) (node (node (lf 1812111379) (lf 15704457322) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 7315529805) (lf 3211535)) (node (lf 10404224882845128286226) (lf 35737953443865) (lf 14966907031) (lf 3277151)) (node (lf 106113677893785) (lf 139100905971869) (lf 6913024035) (lf 16912539772))) (node (node (node (lf 110512261243017) (lf 16912449590) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 954873085387358340) (lf 141303419314385)) (node (lf 46732801122323) (lf 3959857203) (lf 5302214727) (lf 3244315)) (node (lf 4093878299) (lf 279256166205636634) (lf 423388398255423514) (lf 1106053)) (node (lf 1351717) (lf 69823216705591) (lf 15638003880) (lf 13422960712))) (node (node (node (lf 1679517) (lf 128655746220096) (lf 1679517) (lf 1679517)) (lf 11879686315) (lf 43985364631620) (lf 68726725247036)) (node (lf 117110136316053) (lf 270245118056103956) (lf 7583965261) (lf 3178801)) (node (lf 1302559) (lf 68723839311931) (lf 8389369941) (lf 16912523388)) (node (lf 810742502000967812) (lf 35738222010401) (lf 7315742765) (lf 1187966)))) (node (node (node (node (lf 1204357) (lf 119858042454056) (lf 1204357) (lf 1204357)) (lf 252227970163589156) (lf 9445602264933327044768) (lf 1080994218401956012)) (node (node (lf 927837191354318982) (lf 14630568026) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 129206375243971) (lf 3326211)) (node (lf 84122774184073) (lf 35737953558569) (lf 50583239802900) (lf 3195211)) (node (lf 14966841503) (lf 139101174472891) (lf 6241787937) (lf 14228185172))) (node (node (node (lf 188423) (lf 12080578612) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 5167947843) (lf 8523702319)) (node (node (lf 3422740499) (lf 138554572243056) (lf 3422740499) (lf 3422740499)) (lf 91882494649641645491191824) (lf 14027432139) (lf 3326223)) (node (lf 102814874558611) (lf 106115288703145) (lf 14564368585) (lf 3244397)) (node (lf 2617548835) (lf 9298023808193998979228) (lf 7315677221) (lf 10201735192))) (node (node (node (lf 368657) (lf 116560715481146) (lf 368657) (lf 368657)) (lf 1417261) (lf 56629748359235) (lf 1153054011597390000)) (node (lf 46732801187861) (lf 3691405347) (lf 647239) (lf 3277089)) (node (lf 6241394717) (lf 105016045559963) (lf 122060489179290) (lf 11275378728)) (node (lf 3557072931) (lf 69823216672799) (lf 7181459499) (lf 14630920282))) (node (node (node (lf 385041) (lf 12885934144) (lf 385041) (lf 385041)) (lf 11879686309) (lf 128106595147913) (lf 140754468831420)) (node (lf 1237015) (lf 103366442524836) (lf 132505178595529) (lf 3178813)) (node (lf 6375612447) (lf 68723570860077) (lf 68725718556749) (lf 1105937)) (node (lf 56628003282983) (lf 292768064398032928) (lf 7584194637) (lf 102264782405656)))) (node (node (node (node (lf 1335431) (lf 11275272232) (lf 1335431) (lf 1335431)) (lf 97318121824421) (lf 5033730115) (lf 8523751531)) (node (node (lf 401425) (lf 138553095848026) (lf 401425) (lf 401425)) (lf 12819226795) (lf 129207314800843) (lf 3227913)) (node (lf 6789122479188201341064) (lf 66524279136297) (lf 14497259716) (lf 3211601)) (node (lf 2214846489) (lf 139100906021037) (lf 6308888608) (lf 1106022))) (node (node (node (lf 1237127) (lf 12885426230) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 5704851525) (lf 13503584177088205799470)) (node (node (lf 10134659219) (lf 16912466044) (lf 10134659219) (lf 10134659219)) (lf 132504104607919) (lf 15906513101) (lf 3277077)) (node (lf 120407194820755) (lf 105565532881064) (lf 119311240331416) (lf 3211631)) (node (lf 3422871587) (lf 69823350956091) (lf 7248560164) (lf 12080783412))) (node (node (node (lf 630829) (lf 131953878499386) (lf 630829) (lf 630829)) (lf 7315234859) (lf 13490512067) (lf 811059)) (node (lf 86321931657363) (lf 1482805) (lf 13893198023) (lf 3326245)) (node (lf 3394471143134332141588) (lf 104466222637210) (lf 6241869901) (lf 12885991488)) (node (lf 3557138469) (lf 106115691405487) (lf 15839617194) (lf 15704662122))) (node (node (node (lf 385055) (lf 128656283091016) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 7969930299079227113608) (lf 8523595838)) (node (lf 10268893331) (lf 846777897163456660) (lf 6107603027) (lf 3277119)) (node (lf 4228112407) (lf 68723839311925) (lf 6376087631) (lf 11275395112)) (node (lf 88858040197222780681601030) (lf 141300197744825) (lf 8389501005) (lf 10201382936)))) (node (node (node (node (lf 1597603) (lf 102266661453876) (lf 1597603) (lf 1597603)) (lf 128104984289445) (lf 5570617411) (lf 7584145487)) (node (node (lf 1450129) (lf 983142) (lf 1450129) (lf 1450129)) (lf 35737416622121) (lf 1679437) (lf 3260685)) (node (lf 7969822190145161576584) (lf 66524816023605) (lf 14295793812) (lf 3277139)) (node (lf 4362346525) (lf 139101174472885) (lf 811075) (lf 16107233392))) (node (node (node (lf 40134926082057) (lf 835638) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 117111478853827) (lf 7583965233)) (node (lf 1220629) (lf 132504104607913) (lf 5436465227) (lf 3227927)) (node (lf 981871590655615122) (lf 33539064487979) (lf 423388948615282762) (lf 3252619)) (node (lf 11208532131) (lf 69823350956079) (lf 56631426072614) (lf 12483436602))) (node (node (node (lf 1679505) (lf 109964048269376) (lf 1679505) (lf 1679505)) (lf 4094009381) (lf 1646665) (lf 68726792364093)) (node (lf 117108525670547) (lf 33538661720085) (lf 1712209) (lf 3195179)) (node (lf 10805813397) (lf 1548349) (lf 68725718605909) (lf 1089638)) (node (lf 99517413499043) (lf 105565935485086) (lf 1941613) (lf 1187960))) (node (node (node (lf 1433745) (lf 13422805064) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 8560262142083443753096) (lf 17248944320)) (node (lf 18143619768341) (lf 252231819058266134) (lf 6107586579) (lf 3195205)) (node (lf 10805829783) (lf 68723570810909) (lf 8523603999) (lf 1105974)) (node (lf 92370185240710) (lf 141300197728433) (lf 132507057873101) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e618683131041 0x22e441b831f1039 0x22f618f88369177 0xbca45fc0e70a39) (w 0x108c2ea48c183ba 0x2316353807a9187 0x1d0c35348c78d0e 0x2326006807b0d0a)) (q (w 0x198a465c1f303ea 0x233e2f688cd86ee 0x1aa468c38906ad 0x1c52469c6050c06) (w 0x16da46ac6a50e82 0x1d0434c48d7838e 0x3446cc0590d02 0x176a46ec0cf11b7))) (q (q (w 0x1a0400648df8932 0x2386343869a8d03 0x239635388e380b2 0x177413a84b300d5) (w 0xe6446948e78bae 0x340eb88d891d3 0x23ae342800c91b3 0x1532476c1f105f5)) (q (w 0x63c2a648ef8276 0x10a42dc48f186ae 0x23d6259866891e7 0x124c0358237011d) (w 0x23de0998139091a 0x9040358489011d 0x4e447b80210476 0x3247bc1330276)))) (q (q (q (w 0x23e634386850b3e 0x23ee2f985f500b1 0x16e247ec59b0b6d 0xdb417048ff886e) (w 0x1ce43714901858e 0x1cfc38446e38d92 0x1b6e39f86da8e13 0x1992481c59b0b71)) (q (w 0xe8403549058ab2 0x242615f8228920f 0x19da485c5790ced 0x110428b490d8aea) (w 0x161424b8552921f 0x244e1b386649223 0x23f248ac39506ad 0x1d0c36249178bda))) (q (q (w 0x1ec09486a70d8b 0x246e26886769233 0x1b0a48ec18f07bd 0x110c28b46c38e82) (w 0x2486304806a923f 0x248e2be84c50b2d 0x16fa492c299011d 0x181c49049278b36)) (q (w 0x24a61cf82ee9243 0xb92495c39f0cd9 0x17b4330492d858a 0x24c632c8510925f) (w 0xd1a499c4e90b2d 0x1a44357493586da 0xafc203469180f6 0xe2417746af865e))))) (q (q (q (q (w 0x1c963a08724926f 0x1bda49cc5ed0cc5 0x1ec1e886ab0e72 0x24ee1de86768def) (w 0x8a40e082950405 0x89a49ec3550456 0xafc204493f83fa 0x250e2ba893a9283)) (q (w 0xbc24a2c65511fd 0xfc0854947873e 0x1ac1d1866c9293 0x252e33486090c0e) (w 0x252a483c3a3120d 0x1941d4494b8cf2 0x12c422443a98756 0x1d0438643ab8846))) (q (q (w 0x1ab4394873a8e1b 0x16d24a6c07b0c6a 0x334171494f886e 0x254e1bb866492a3) (w 0x1a024aac5e30cc1 0x1a0e16586818d06 0x1982463c8c70d35 0x33428749578ace)) (q (w 0x256e34c805892b3 0xb824aec3550f7d 0x257e18f82c706c2 0x24407880f31195) (w 0x189c3f349618eda 0x259606482e292c7 0xbf24b1c9630fad 0x9641f84967858a)))) (q (q (q (w 0x258c3e9496984be 0x2396472807a92c7 0x1a1e343843111d5 0x412342c7430d09) (w 0x16d2475c19b0192 0x25b62ce896b8bc2 0xbba4b7c3bd05f5 0x198a4b8c66306be)) (q (w 0x10e42da49738bc6 0x236a4bac59d0bca 0x15a44bbc4f909f6 0x25ee0f885be92f3) (w 0x19ca4bec5df0ce1 0x178c4ab497f8cf2 0x260e16a865a9303 0x16d24c2c3b305f9))) (q (q (w 0x13a43204987886a 0x262e16682fc9313 0x165a4c6c59d0b6d 0x178c2db498f832e) (w 0xd7c33849918b3a 0x26561d886769327 0x16da4cbc4370a19 0x6842c949998bbe)) (q (w 0x26760ea82e49337 0x19924cfc1d51205 0xd841a349a186be 0x269648a87be9347) (w 0x269e30b85d50fad 0x16424d4c1d505c1 0x33417249ab89d2 0x26be2ef85b4935b)))))) (q (q (q (q (q (w 0xcea4d8c1d511f9 0x19aa19bc33701ce 0xb1417049b38bbe 0x26de1b68664936b) (w 0x1ebc29880e70241 0xc1418683190f6e 0x101a4dcc09d0136 0x1efa4ddc3b106be)) (q (w 0x166c4bd49bd91a2 0x26fe0f882fe92f7 0x16d24d0c9a1080d 0x3bc17e49c18bda) (w 0x271621485b49387 0x19da4e3c1c70b71 0x16ac32d49c9878e 0x1aa6354807a8b57))) (q (q (w 0x265a4e5c5e11319 0x26e43dd49cd89ee 0x273e2cd865a9373 0xd5a4e8c1a10b31) (w 0x119a07dc0fb0176 0x10dc28949d3886e 0xb1418682fc93ab 0x27660a6859293af)) (q (w 0x27024e1c3b11385 0x17c42db49db8b36 0x277e16382e093bb 0x147a39ac7410e69) (w 0x24824f0c0250052 0x126a4f1c02502c6 0x1d0435249e58846 0x27a6163865a93cf)))) (q (q (q (w 0x27ae2cd859d1135 0x27b616382c51069 0x27be01280290a39 0xbea492c0391249) (w 0x253a4f8c2cd0766 0x276433249f38b36 0x2241ed49d98ada 0x23d403543db87ba)) (q (w 0x15342a5827502ba 0x27d61db883687bb 0x27de16683c7068d 0x1b9a382c7410e09) (w 0x27e6155807b13ce 0x182e30580690c19 0xd741aa815d11cd 0xe3409783568c1b))) (q (q (w 0x122c24a806b0042 0x27ee278864c91cf 0x222c331806b0bbe 0x19e41af838d0716) (w 0x1f2c3ad840f080e 0x27fe24a842693fb 0x28060be81590351 0x11ea501c61d1119)) (q (w 0x6fc010845711e6 0x17041158229038e 0x3dc5018887057e 0x1e3c3ad8533008e) (w 0x100407d48f38b36 0xafc4fe40fb82fe 0x221c07d8a058b82 0x3ee3c788f31406))))) (q (q (q (q (w 0xe241c581bf03cd 0x1704204822b0452 0x6a2503c887057e 0x2814204817f071a) (w 0x23cc30e8887057e 0x3ee3e5888d01f6 0x24f20bfca03110d 0x1014200817f0b82)) (q (w 0x14cc023811f0f1e 0x10145018a06880b 0x3ee07d875b008e 0x10161ab8a01080d) (w 0x5fa479c24706a9 0x235403d493d8b82 0x10044fe48d589d6 0xafc44387cb080a))) (q (q (w 0x24f4446861d110e 0x177c32940fb81f6 0x222c03584f10cc6 0xd7c1c7838d0716) (w 0x221c15f85c10812 0x1d6c07d888d0c3a 0x198207dc8830f96 0x11c08b493d8ab2)) (q (w 0x280e0e081e693fb 0x222c502c38f0cdd 0x1bfe3a186fe940f 0x28261af80bf05c5) (w 0xbea505c24506a9 0x1c02506c27f04fa 0x10ec34e87018e7e 0x15ac20c8a0f80b2)))) (q (q (q (w 0x19842da837f06fa 0x5044724a118cc6 0x8fc047806b02ce 0x13c42778355048a) (w 0x177c2fb85f90c9a 0x189c32d88851422 0x1d6c2cd86310c66 0x1e3c3e4878d0f96)) (q (w 0x23843744a1388be 0x222a470c2ab00b2 0x221c2e086791426 0xfec20182c50c3a) (w 0x3ec41d832f104a 0x32201c88d1106 0x284432d46858d0a 0x177c2fe888b0b36))) (q (q (w 0x221c15f85c10c96 0x1f24313861d110a 0x2234162888308be 0x3ec19788250806) (w 0x15ac33040fb9076 0x192c25b86508807 0x28462ac88808c97 0x1a82509c6550b69)) (q (w 0x1832350c0590e52 0x22042a5854d11ee 0x1d6c2cb85750af2 0x220a50ac78f0f96) (w 0xb8a50bc88d0c3a 0x231c47d4a1982a6 0x17443878484918f 0x1a9c2ce84130e86))))))) (q (q (q (q (q (q (w 0x90403d88850042 0x23c1e683cf048a 0x152c2ba85850cee 0x69447b813b045a) (w 0x220420288d106aa 0x1d6c330856b0ab2 0x1e3c3e4878d0f96 0x239c2ea48f78712)) (q (w 0x91c12281a5011e 0x22141aa8405047e 0x248c47b85df0bc6 0x1d6c1c486af0322) (w 0xafc41d878f0f96 0x239e2bf8676880b 0xa2c17d48f7879e 0x15ac02c48fb851a))) (q (q (w 0x198c330837f06fa 0x28761bf86649437 0x17e402c4a1f8ada 0x1a6c50d8a218bee) (w 0x248c03d86a70e86 0x23ec47b87c90f1a 0x288e50f82c5061a 0x68c267810308d5)) (q (w 0x1ce435286cf00f6 0x16434c869f0e82 0xb842b5858f04c2 0xd7c331866505c6) (w 0x287c5118191080e 0x2094162830d11f6 0xf8c3e4878d080a 0x3ec43888f7057e)))) (q (q (q (w 0x221c44686791116 0x101641d8889142e 0x23ec03d86311105 0x1a9416288f70f1a) (w 0x1f2450d86990e82 0x1d0c34d8a208d33 0x1f243c6807b0d4e 0x1a9616288fb143e)) (q (w 0x11ac32f810305c5 0x15f426284cf0b22 0xb1447b8a230d4a 0x1fcc41286998d32) (w 0x10141828335065e 0x221c33c888d1116 0x222407d8871142e 0x122c2ea44059076))) (q (q (w 0x564442808f00d6 0x234430b85df02fa 0xa7415982b90c82 0x1d6c1c484090816) (w 0x2234202878f0f96 0x103c0c88a148d4b 0x23dc50f88c6942b 0xa7432085df140e)) (q (w 0x188c30b8885142a 0x10143e4878d0c4a 0x13a43528825111a 0x1a9641d80fb10e2) (w 0x222a463c9e700f5 0xe3c0c888251446 0xafc204840f0712 0x101441d86a5110e))))) (q (q (q (q (w 0xd52207c889111a 0x180403546a5847e 0xe3c33649e78bfe 0x223250ac88b140f) (w 0x209441d83050d32 0x103c19a87f3065e 0x285444480fb10e2 0x6241ab40fb880a)) (q (w 0x17ac2f48058880b 0x1a9c3a1869b1436 0x103e50f862d00f6 0x4822f5c5d30aa1) (w 0x125c26e4699808e 0x24441a985dc89bb 0x19dc2bc8881092e 0x69c208469b8762))) (q (q (w 0x19ae2fe866a8d4f 0x152a50ac4ed08ed 0x1a6c4424a17892e 0xf5c1ec808f0c4e) (w 0x3ec446878f0f96 0x1a6e023811e81f7 0xfb207dc0fb1105 0xeaa50dc1a1063a)) (q (w 0x12c44f243ab8052 0x280604e8a0093cb 0x78a0f2c02703c9 0x9c0f341e3804e) (w 0x112e014844a83cf 0x1122222c0290889 0xe410144498052 0x7fe01c81fe8407)))) (q (q (q (w 0x6a2100c0390401 0xd402541a9813a 0x12601a80488097 0xb020d5c09d0355) (w 0x27c16142c1813e 0x3b601280ec8587 0x13d2075c02501d5 0x28427944f58142)) (q (w 0xa6014844689e7 0x280a223c03b08b9 0x264275445d84d2 0x1156019845489d7) (w 0x7ea229c03308a5 0xc40fb41fb8062 0x7e601881f883ef 0x68a155c0970555))) (q (q (w 0x25c15641a3812a 0xabe04b82ae855b 0x23aa07ac02f01e9 0xc446548eb863a) (w 0x1a26344800c9197 0x32345c68b0019 0x1a3c006468d8d1a 0x1a3e34f8058801b)) (q (w 0x16234ec69d00b1 0x1aac03d40598d46 0x1ee356807a8d3f 0x1402351c71d0a01) (w 0x1c7c28046ab8e36 0x1ab63a086ba8a03 0x1aca35dc7410db9 0x1d0c36946b38e86)))))) (q (q (q (q (q (w 0x1b763a186de8da7 0x1cb236fc7430e1d 0x1d0c355470f8e86 0x1a5e39f86968d57) (w 0x1afa35ac73f0d69 0x1cfc36a46bf8e7e 0x1a2639f86888dab 0x1c42351c73f0d45)) (q (w 0x1ce434547118e72 0x1a3e39c868e8d17 0x1a3234fc7390d3d 0x1ca403d468d8e52) (w 0x1ae637d86b880f7 0x3236bc6fb0dad 0x1bec02c400d8df6 0xde01b802080b3))) (q (q (w 0x82043c0870041 0xd4010402b8056 0xe601c8020806b 0x8201dc03b0041) (w 0x21401040838106 0x1bee3b78020810b 0x8238dc7710041 0x1e0c010471d8f26)) (q (w 0x1ca63bb80208e3f 0x82396c7970041 0x1dec01047398ee6 0x1d063c580208e7f) (w 0x823a1c79b0041 0x1e8c010476f8f56 0x1dce3d380208ee3 0x823bbc77f0041)))) (q (q (q (w 0x1e3c010477b8f0e 0x863cf80208eff 0x23a00ac015011d 0x640474017802e) (w 0x23e3a3808e8033 0x102022c02d0089 0xb40214041805a 0x11604980448087)) (q (w 0x10a020c0930081 0x8c02540438126 0x12601180488097 0xaa22ec02708b9) (w 0x8c01a402b8e8a 0x1bee3a486fa806b 0x23a38dc74b0e35 0x1d7438e408f8e96))) (q (q (w 0x1c7e3aa871e8e3b 0x1cb2394c74f0e51 0x1d3439c472d8ebe 0x1cfe3a8873e8e73) (w 0x1d0a3a0c7590e81 0x1da43b747438ec2 0x1d2e3b287708e8f 0x1dda3acc7670ee5)) (q (w 0x1d5c3bd47618ea6 0x1dbe3ad877e8ecf 0x23f2010c7630041 0xc3c476477183a6) (w 0xfc23b9c2cd0766 0x17723bbc1a1064e 0x26a23bdc5d504da 0x78a3bfc2c70636))))) (q (q (q (q (w 0x1e0e17982f104e2 0x184a3c3c1d51201 0x1752309c5d50ef6 0x94179478b8c86) (w 0x25ec424478f804e 0x22923c9c81b1146 0x16d23cbc5ed0bc6 0x24ec41a479b8b3a)) (q (w 0x178c2da479f9096 0x1e6c45547a393d6 0x1eae0c4813c8f4f 0x22ac45886151145) (w 0x210c30b88409353 0x178c4554a039392 0x27d23d3c7a71443 0x20da4fac6771392))) (q (q (w 0x1e7a511c3b7078e 0x279c2ea479f93ea 0x91c4f385d693eb 0x21644e488b4944b) (w 0x60c0d44a27908a 0xcb401f82148307 0x28ae2f188409453 0x28b618c83170fd1)) (q (w 0x28b4402832d0fd9 0x3a41ce82f0945b 0x28c61d98346945f 0x28ce27384e311c9) (w 0x164c2c8819d032e 0x1e843ee88ad0ffa 0x28de123860c946b 0x28e626a84db08f9)))) (q (q (q (w 0x1dfa51dc2cd05f5 0xc34402477f86c2 0x207251fc803147b 0x28fe51f83170646) (w 0x290640483231041 0x2904194831f1005 0x248c2b288e49483 0x12fc4644a438b26)) (q (w 0x167c2d08591014e 0x196c28785410a7e 0xf2c1e484bf8aaa 0x29163ba87b10cee) (w 0x1502523c6c51189 0x1a7c36781a30286 0x15542c88593098a 0x1b2c0d14a4989ee))) (q (q (w 0x293621c850c9497 0x1a044ad8a4f8aca 0x168406780c706d2 0x196c17289df0b3e) (w 0x1c443674a51858e 0x1b3a388c1a3090e 0x19a2529c1a30d1e 0x1afc3544a558bbe)) (q (w 0x19b41d188d294af 0x179c3b84a598cd2 0x9962f3826494b7 0x2942523ca47024d) (w 0x225452ec1d50646 0x297e3c887cd101e 0x6400a80170e39 0x167432d4a618f9e)))))))) (q (q (q (q (q (q (q (w 0x26404a859694c7 0x299e274846a94cb 0x1f9c4558a5910dd 0xc840694a698ed2) (w 0xda417389df014a 0xb1c2ad855712b6 0x29b635a869c94d7 0x992537c6171029)) (q (w 0x74c1b182a3045e 0x1f7c52c88a6845f 0xf2447242658eca 0x179c1b58a718796) (w 0x29ce33b862d0bca 0x16dc46285e511c5 0x29de154898894eb 0x239253cc3c705f9))) (q (q (w 0x15542874a7b853e 0x4240e88a6a94fb 0x1acc2ad858f11c6 0x29fe0e882e094d7) (w 0x9944354a8186d2 0x2a1627285909507 0x14c428b4a878aae 0x7bc0f688c89513)) (q (w 0x23260d1859883df 0x16a4545c4fd0cb5 0x16744d985b6951b 0x1dfc1708a6906be) (w 0xb1c40d81d50646 0x20cc45b89b3916a 0x177c1af867294d3 0x16740ea85b705c2)))) (q (q (q (w 0x22b2339c323058e 0x1d943ef886b1296 0x19ce33986170efe 0x2a3e3e8879511c9) (w 0x277a548c5791129 0x167419185b714e6 0x1e944598a7383aa 0x19cc44b85790fc2)) (q (w 0x2724402467394d2 0x29a4339880f0af2 0x2a4e1db86768ce7 0x204c2bc8a591012) (w 0x20643d9874f101e 0x2a0a54ac67314d2 0x1cca541c8b30efe 0x19b254bc5fb00b2))) (q (q (w 0xc8c1708a9986be 0x2fc28d4a9b83aa 0x13945354a9d85ca 0x165c2c988c5118e) (w 0xa7420681911246 0x1ffc43e803f1452 0xd7c28185310a5e 0x1e9419182c705c2)) (q (w 0x12ac4714a6b8fc2 0x2a7254fc5b9118a 0x2a6c44b886d14d6 0x19dc1d883cb0792) (w 0x75419182c70efe 0x224452c886294d7 0x15e43ae87cf112e 0x2a54541877f14d6))))) (q (q (q (q (w 0x1a22339ca690ce6 0x252c416475d89fe 0x20843db87510c2e 0x20823e7c5791526) (w 0x20ac52c8a6b9526 0x20c441385790f9e 0x29a433987510f6e 0x15e427b8a448ce7)) (q (w 0x1f3e163880d101e 0x291627b8555132d 0x1a02534c5651509 0x2562541c4f909f6) (w 0x289a54ac55509ee 0x2212548ca91067a 0x1f2c5398a9b94b2 0x21843c687c90eb6))) (q (q (w 0x155c4714a73876e 0x222c5398676953b 0x33c3884a738f9e 0x1403a85cd0942) (w 0x14fc286850f0b26 0x155454a8a490cb6 0xf2c53282c709ee 0x1633b83b70792)) (q (w 0x1d632a85090b71 0x75452f850985ca 0x142e6c323058e 0x2a02002c7cf14e6) (w 0x297e1918711858e 0x29ce2b4856511c5 0x142bc85cd1101 0x1633987cf1522)))) (q (q (q (w 0x226427b8a5d1169 0x1ea43f2881b111a 0x2932002c673000a 0xd0425f455d8aba) (w 0x150433b81250792 0x209c2aa84f70af2 0x20cc41287790f6a 0x1eaa002c673000a)) (q (w 0x13644f241258172 0x221c30b8a9a8683 0x1f2c3bf88611296 0xf7433444bf8eb6) (w 0x1ad435443dd8cda 0x29c0a1829f01a6 0xd1c1f58a1b07da 0xa1c48c414385c6))) (q (q (w 0x252c53788128b9b 0xedc404867394b2 0x1ecc1ee85750cee 0x49428f47cf93c2) (w 0x241c47a84b90aa2 0x7544ef41258746 0x29760ea85ba9233 0x2462537c6171159)) (q (w 0x2a063e7866d06be 0x21ac132894b14dd 0x2a04191831b0fbe 0x50a132c9e10f9e) (w 0x50e16383b706c2 0x29d225fc4bf1019 0x2a7a3e7c59d0c5e 0x7542cd89b10c66)))))) (q (q (q (q (q (w 0x26cc13284be94df 0x12fe4e4884684cb 0x24641b58a6f1141 0xc8c52f87e10f4a) (w 0x15f42bf88191166 0x29d6355865a9367 0xe225fc9b3097d 0x22da4d9c019002a)) (q (w 0x9960028265097e 0xdac25fc0cf05c5 0x6641f64a81858e 0x1ecc3394a9186c2) (w 0x8f42eb46738e9e 0x4a437182329537 0x2a7e21b85ba8dc7 0xd7c1a381230a99))) (q (q (w 0x118623085969543 0xd1c1a280c70b99 0x15fc2be8a8105c6 0xedc1b08aa38cee) (w 0x14e43d887751012 0x13142c84aa5858e 0x1b344638a73154f 0x295c07a4aa98d96)) (q (w 0x1f7452bc2fd11f6 0xb1c17180c70f42 0x277c0ea8aa49557 0x10b42864aad86c2) (w 0x31c287442d89f2 0x14245284aaf89f6 0x1e14528c2c703aa 0x2a965528aad0f82)))) (q (q (q (w 0x29cc2168aaf0d11 0x231c35488c512b6 0x29cc21c8512955b 0x2ac646388c512b6) (w 0x196a550caa10cdd 0xa1c472441b8836 0xa04145820e9567 0x10dc4a2850c956b)) (q (w 0x24c04b8214928b 0xb40188210956f 0x83255ccab714a2 0x139c0da8043055e) (w 0x4a42cc834d09ca 0x256c3628a730346 0x231434986cb0dce 0x15f455a8aad118e))) (q (q (w 0x1c4454086770afe 0xb1c17280cd018e 0x2aa40d18a42841b 0x19cc0ea8ab89487) (w 0x10dc2884673954a 0x29cc2f88634954b 0x25142dd859d0b36 0x2112554c43711fe)) (q (w 0x19cc55cc3090646 0x2af651f88169577 0x2942339c6731576 0x2aee3f287a90646) (w 0x2afe43783b31091 0x2aee40d8abb1169 0x2aea560c3611435 0x19ce13280050ce6))))) (q (q (q (q (w 0x83455dc3c7108d 0x1f841f187a503aa 0x2b160ea895e9587 0x20644598ac310da) (w 0xc244234ac38a72 0xb92561c8191586 0x75419080cd058e 0x13e427d8684958f)) (q (w 0x2b2e53989591593 0x9943398ac3116d 0x168447c4265800a 0x16e416986868ce7) (w 0x20aa343c6730cb6 0x296441688f98c2e 0x2b0e3db87511296 0x30c4ad842d0d09))) (q (q (w 0x2b24287442d8196 0x231c4628a73085a 0xedc5618820885b 0x18cc4144acd9062) (w 0x2b0e5618830959f 0x84441481f11039 0x1a1a568c0fd0086 0xd8c55880c300ea)) (q (w 0x1fac0d083ed06ca 0x1a4c39d8aa915a2 0x2ad446388c500f6 0x1a12343c7b50ef2) (w 0x10e4218895b018a 0x29cc564850f0a1a 0x2b3c062c8c7118a 0x290434381cd03a6)))) (q (q (q (w 0x13442bf8ac31042 0x1de44018acd0cee 0x32c08546878f6a 0x20b430e88289553) (w 0x2b3651985909587 0xf72343c687105d 0x29ac334866d024a 0x1a1c41283dd0aea)) (q (w 0x20cc3a887b71062 0x1619e800504ca 0x26da092c57d154d 0x73c56442658ace) (w 0x29ae2e782328d0f 0x165a553c3231231 0x1b3446284c50346 0x1c005850095a3))) (q (q (w 0x2b56364812895a7 0x238c462857d15a1 0xedc1e483cb0e22 0x172e2e5823295a3) (w 0x13142b58a530b2d 0x211256bc57d024a 0x13842cb4ad9878e 0x1e1c1918ad895b7)) (q (w 0x189c44f4add800a 0x2b8600380d295bf 0x2b5e4718ad71189 0x198c4ef856b04c2) (w 0x1ec41b689b7143e 0x73c1194ae38eea 0x1aec20781290696 0x304347895b0d92))))))) (q (q (q (q (q (q (w 0x277c171856b04c2 0x2b8c4db8a1f0cc6 0xf241e582c706da 0x2b8e3ba87b1076e) (w 0x2a12572c3c71009 0x2b745724a858ad6 0x29b653680d295bb 0x34a573c0170e95)) (q (w 0x2ae43c34ae9814e 0xd141308ab29573 0x198c2b582c713be 0x1ec4559c36d136e) (w 0x15f42bf8a1f0eea 0x5c3944aeb8cee 0x2ae455e8aea95db 0x206a55cc00515ba))) (q (q (w 0x2af655c80050f0e 0x2b760b880ad0251 0x206c55e83091091 0x18744434ab99572) (w 0x26da575c883157b 0x52c5254aef8ab2 0x29940928593118e 0x2bbe577880e9497)) (q (w 0x2322508c5671421 0x231c56b86cb094e 0x2b3c4624af1824a 0x1cfa579c5f711c6) (w 0x1edc00a8019002e 0x2bde0d083ec95eb 0x12bc2794af986ce 0x2bf62fc866295f7)))) (q (q (q (w 0x2c064718aff86de 0x19841b7837115e5 0x15fc3da87790cca 0x2c044624af38afa) (w 0x2c063da87790792 0xd141a482d50251 0xdbc33182571607 0x2b3c46286c511c6)) (q (w 0x2bcc2b5856d1602 0x1ed43bc857f0afa 0x129c4724acf8a72 0x19842c8812506de) (w 0x19dc1e483cb0cca 0x2b3c4e4881c95e7 0x2b3e55c80051066 0x1dc253cc2cd14f1))) (q (q (w 0xf244624b018bf2 0x95c1a24b058796 0x2bca583c36f0cc6 0x1ed43bc866506e2) (w 0x2b3c41385790ab2 0x160028ab91066 0x2ae651986cb1191 0x2b42567ca331191)) (q (w 0xc8c5404b098646 0xc8c0ea820c9617 0x26404a8598841b 0x2c3e05f899c961b) (w 0x1b343ce84e711c5 0x1e943c281a30cf2 0x2c2c52185930b22 0xedc1e483cb14be))))) (q (q (q (q (w 0x8b42eb4b118cee 0xbc01681069627 0x297c17281cb085a 0x2c560668321058e) (w 0x2592589cb130689 0x2c524b2c2c706d6 0xb9258acb0d024a 0x3f451a4b178396)) (q (w 0x22cc43586790e22 0xedc1e483cb162a 0x2b32388c3210cee 0x297c33c888712ca) (w 0x1f243c6888910c2 0xf2c19087111116 0x1c4633b83b70792 0x210c36584e71191))) (q (q (w 0x1df433c88c715a2 0xf241db8a23108e 0xc8c2be857f078e 0x836562820c89cf) (w 0xbc01883030ef9 0x2c2c27388c9841a 0x231c55c44e7858e 0x21ac33c88ad0c4a)) (q (w 0x2aac1b0836b06d2 0x1e8442283c70612 0x15fc29c84e71166 0x2672273cb0d0afa) (w 0xf1c52b82fd014a 0x222441d8323146b 0xb1c27387c90f1a 0xd32273c57d0afe)))) (q (q (q (w 0x1b7430b81290466 0x7ac46288870d8a 0x28ec47d867901e2 0x50c430896505fa) (w 0x222441d8a5f078e 0x2b1c44587c90f1a 0x14e416384e70642 0x2b22273c57d0afe)) (q (w 0x256446282e5035e 0x295c51d88fb019a 0x201451f83c7155e 0x1ec43ba8817101a) (w 0xb1c2bf857d09ce 0x1ee43888b1089cf 0x272451388051076 0x139e002833d09ce))) (q (q (w 0x1c461e3877d1609 0xb1c52f8a731192 0x189445648c98afa 0x21ac5398679118a) (w 0xc24555836106d2 0x22cc3d08845078e 0x23262be857f1192 0xf1c51d81f10fa1)) (q (w 0x23243ee87b90646 0x1b7411948c98a72 0xd3430b81eb118a 0x20ec1e38a3b11f6) (w 0x21840918679110e 0xc8c52f81430a9a 0x222c3e4878d1112 0x15fc2ba82c71192)))))) (q (q (q (q (q (w 0x12b447148c98afa 0x72c0dd85b89557 0x1b7447182330952 0xd3430b8625118a) (w 0x259433c88870cea 0x50c2a688610246 0x1f243c6888914be 0x23241908ac71116)) (q (w 0x15f42bf8575058e 0xa1c53988c49193 0x2ae61a6834704aa 0x1ec42be857f15ca) (w 0x20342a681230eea 0x232616385751192 0x297c532877d1485 0xedc1e483cb1392))) (q (q (w 0x27242b488450cee 0x68c51985969487 0x28661b58a18958b 0x1a7c3678a5f158a) (w 0xc8c33c88870c46 0x1f243c6888910c2 0xf2c1638a431116 0x290e33b83b70792)) (q (w 0x238c25684a914b9 0x188c4b288c5159b 0x218452f8679110e 0x222c3e4878d1112) (w 0xf2c5218321158e 0x290e33b83b70792 0x19e440a861d1021 0xedc52188191012)))) (q (q (q (w 0x1427388c90cee 0x224c519859889cf 0x29cc36786790346 0xedc582869f10c6) (w 0x297c585820d0792 0x225c4408895158e 0x15f43c887cd101e 0x2c42106c5790afe)) (q (w 0x1f7452448c994ca 0xf2c46488950f42 0x232633b83b70792 0x1e443e68b091129) (w 0x23242aa85690aca 0xdac17148c98cee 0xedc1638ac51496 0xf2c311869f0d9e))) (q (q (w 0x1f24521c6770792 0x156c54e4a4b8f1a 0x188c5828a5f1496 0x21841918679110e) (w 0x1f243c688891102 0x19dc1db88c91116 0x28cc2ab85909193 0x188c4b28b0511c6)) (q (w 0x218433c8a5f110e 0x1f243c688891102 0x23241908ac71116 0x19dc1db83c90796) (w 0x15544ac8a488643 0x1dd4407880d09ee 0xf241db83210f62 0x139c10686770796))))) (q (q (q (q (w 0x5d42e6420d800a 0xb8c1a38345018e 0x7c444e4321858e 0x1f3a273c8431476) (w 0x19e42fe886703aa 0x1b3c56784e70b9b 0xdac14386710d3e 0x19d41a3834d06be)) (q (w 0x15fc28182c70286 0x23261918a5f0afa 0xbc01882ff0ef9 0xb1c19188c91493) (w 0x182456788149193 0xda403586cf0ce2 0x1a7c1af836106d6 0x23ec4fb80e50962))) (q (q (w 0x14c4402851b0a2e 0x1ecc3ba8a3f0fd2 0x15f42bf82c71192 0x15342a5812313c2) (w 0x2282304cb0d0aea 0x211c1e38a3b03e2 0x182630488190646 0x203c1918a351079)) (q (w 0x1458686090f22 0x15f42bf8579058e 0x23261638a188c13 0x286642186791445) (w 0x1c0e580d305c9 0x173427386170466 0x19c446286b30dba 0xd1c1a6835f050e)))) (q (q (q (w 0x140c16381430cea 0x1534091857d0afe 0xc8c4648a5f0aea 0x139e16383231492) (w 0x19c404588d30935 0x39406d835f027a 0x146c4fb84230962 0x1fa429888050a2e)) (q (w 0x152c4f0833d0f66 0x28d62ba854d0246 0x14c4524cb0f0a35 0x28d419184e70f5a) (w 0xc8c52444e7858e 0x139c40787f50a62 0x18242bc82c7000a 0xd342e7863489cf))) (q (q (w 0x2b40f8873b0cb6 0xbf417d807b0162 0x211c1e388fb14ae 0x206433d83230c76) (w 0x1427387a50fc2 0x15f42bf820d058e 0x126c469867089cf 0xb8c045807d06be)) (q (w 0x2e409e84230962 0x15342a580bf02b6 0x126e4f085170a36 0xf1c2e7c1f11475) (w 0x217c33c88788c13 0xb45338788946b 0x7c422a4a4b8066 0x11b44218213082a))))))))) (q (q (q (q (q (q (q (q (w 0x1bb427282af08d6 0x1ec2e688e30e12 0x15f42bf88c50d52 0x1e1222ac03f064a) (w 0x28d422a879d0cf2 0x2c0dd8a7488ab 0x231436e8233000e 0x14bc22a86171496)) (q (w 0x15f42bf85790a06 0xb7c55b4455850e 0x115404a80930216 0xd1c1af83610ce2) (w 0x126c2a68123069a 0x25942ba82c7067a 0x18744474455864a 0x19e43c2c8930b9b))) (q (q (w 0x1e443e6814310c6 0x1452f867508aa 0x15fc2bc820d0a06 0x50e27383250afa) (w 0x139415586411029 0x238c37685df0cf2 0x231403d86711012 0x954143835f06c2)) (q (w 0x202c33a834d068e 0x126c2a6852f0246 0x50c3d88775101e 0x8341638005067a) (w 0x15f42bf85790aea 0x50e273832512ca 0x1e942be857f14dd 0x297c45088190fc2)))) (q (q (q (w 0xc944b281431032 0x14c424d414389ce 0x15d442287fd0612 0x227a22ac579112a) (w 0x19e424dc8ad0c3a 0x2b6422a8ac110d6 0xcf40a188171166 0x50e10682c7000a)) (q (w 0x1a7c46486cf1589 0xedc1e483cb1486 0x3aa106c6230cee 0x19da22ac15b0172) (w 0x1642273c9c91432 0xf2c5198b05159a 0x8321e4ca650792 0xc8c3be8a5f14ca))) (q (q (w 0x754108420d9392 0x188c1e4802d0062 0xc8c4b28a5f0cee 0x12942c943c989ce) (w 0x1a7c36744a58b2e 0x50c273477d8346 0x141e4820d000a 0x6242a840058286)) (q (w 0x27240028804841b 0x50c4e488470286 0x1619e8143144e 0x246452e835f12f9) (w 0x50e28f84290646 0x2aca1e4c7870009 0x19dc48d857f143e 0x1dd43d8853915c6))))) (q (q (q (q (w 0xf2600283c915de 0xf24273c3231479 0x1e1e3c388168793 0x205c3c383091089) (w 0x175a002c3c9000a 0x1ad4069426b84d6 0x836106854a8793 0x28ca3c3cac90cb5)) (q (w 0x6ec2e5480b8132 0x172e0bb80b48377 0x228a48cc5310a35 0x29407a4a198b36) (w 0x28f62978516944f 0x75417280bf0285 0x22d445b8323058e 0x147a0a1c0051036))) (q (q (w 0x54c2c94a43817e 0x16a43444a4b833e 0x299e27b850c8b53 0xc8c0a18a511119) (w 0x206c3f287a9116a 0x6840694143800a 0x29d634b869c94a3 0x50c45a836d154d)) (q (w 0x2bda0a1c0051036 0x115428f4a9d876e 0x12c42224ab38a9a 0x145c562c4231583) (w 0x20742e78828958f 0x173c1e3881c8b9f 0x28fc0a188031066 0x143a2e7c143105e)))) (q (q (q (w 0x13ec05280ad1572 0x2ae616682fd14ae 0xc9e19381a107dd 0x84c1088259055d) (w 0x2b3e2158684959b 0xdbc568c5f50cc5 0x2764542895a95b3 0x2b961b8866495c7)) (q (w 0x17cc3304aef8ada 0x2b64577895b0ad6 0xc8c18d886a8be7 0x2c2e214896c9613) (w 0x2c3e21c85ef14b9 0xaba588c0590e31 0x2c5610a821104fa 0x2ada388c8e30e21))) (q (q (w 0x187444d4ab783aa 0x7544e54b198c2e 0x2c7607a82fc9637 0x8ca58fc0c70d11) (w 0xd14129c1b104a6 0x2c8e157820e9643 0x1f12592c4f70a81 0x2c9e04c809308da)) (q (w 0xda594c4290a2d 0x28f2595c0170032 0xb2c1714b2d8886 0xbfa598c0c1165f) (w 0x2312144c2fd0512 0x2cce266817b82f6 0x2cca59ac331126d 0x196a59bc03311c6)))))) (q (q (q (q (q (w 0x2bf259cc5a10592 0x73c46c4afd86fa 0x2cee250843a91b3 0x16dc59ec65705c1) (w 0xa241dd88c6967f 0x9b41ad4b4185fa 0x2d0e099855084db 0xe5c1cc84b900d5)) (q (w 0xe9c0354b458cd2 0xd7c17a43a5874a 0x2d2607382f0968f 0x199a5a5c1d71319) (w 0x15425a6c5f906f2 0x159c3324b4f89b2 0x10e421888da96a3 0x167c2d0868096a7))) (q (q (w 0x2a0c36881d896ab 0x2d5e0ea85b68da3 0x16624c6c1d51319 0x2d6e2758b59833a) (w 0x2d7617285b30a25 0x2d7e32d85ad0a19 0x19822d8c5b10a21 0x27843b74b6196be)) (q (w 0x44007856713c3 0x9142eb4b638026 0x2d9e47d88c496cb 0xdcc1704b6991c6) (w 0x13a42cc4b6b83ae 0x2dbe1b6866296db 0x2dc61f7814d07d5 0x239a5b9c32512a1)))) (q (q (q (w 0xed454848e78796 0x2dd61c483549523 0x94013839f05e9 0x2de609c854c96ef) (w 0x2dee34786f10701 0x27825bec567125d 0x4c008800f04ca 0x2dfe20b848484cb)) (q (w 0x15ac4ad8283118d 0xd1447b891b05f6 0xd7c3328aef160e 0x9c17982f5060a) (w 0xb343a48745004a 0x1da43aa8753078e 0xa0c132873e8507 0x1d540098011001e))) (q (q (w 0x2314339878684cb 0x6bc0bc88fb01e2 0x272448d82fd05f6 0xb343a4874505ca) (w 0x1da40668319078e 0x44007874b0e7e 0x4c3ac8b770026 0x3c4f0800f0022)) (q (w 0x472141c0130022 0xcd417e80ef0a62 0x94011876f000a 0xc343b483c7059a) (w 0x3c0098b770e7e 0x246c55c47878022 0xf1c3a4874511ce 0xa0c186874d0f0e))))) (q (q (q (q (w 0x1d643a58b770e7e 0x44007875504ca 0x9963a987690026 0x92c0478585142d) (w 0x88c0c2828f027e 0xec40f4835706aa 0x9c07782fd05fe 0x1840118011001e)) (q (w 0x1d4c18682c500c6 0x18619a8265071e 0x80a031c6791281 0xafc031822307ae) (w 0xe3c0118011004e 0xa54101408f84ca 0x7a417d83b106aa 0x1d4c01180270446))) (q (q (w 0xa0e0088265071e 0x170a3c3c0110405 0xacc3c382270a66 0x9c030811d0506) (w 0xc3416280250046 0x18619a808f0ea6 0xe0c047c68f0de1 0x1d1447d88c68507)) (q (w 0x13a402247878e92 0xe0a4a0c5990216 0x1a4c3778941033a 0x23dc12f81250f0e) (w 0x15a42b282828f0f 0x2544172825f0f0e 0xc341628749019a 0xec409183568507)))) (q (q (q (w 0x1e1e2bc86770a82 0xcf41f1828313c1 0xa0e00780110026 0xa0c3b186790cd9) (w 0x1d641c780610e72 0x1da40098011001e 0x186102875304ca 0x2da2141c92f0041)) (q (w 0x4941be8ab98bee 0x19943308a1f11ee 0xc3416287490e8a 0x2dde03087690ea6) (w 0xbf25c0c52f0a31 0x2b425c1c3cf01e6 0x30405a4ad186fa 0x2ce42cf868101e2))) (q (q (w 0x2d616287450cb6 0x1860308b6316ed 0x1a04052828915ad 0x29742d0859f0952) (w 0x1d243a2865f16ae 0xdfc1728afd07c6 0xc340ea82c505c2 0x2d7e03a8b5e96c7)) (q (w 0x34c052828915e1 0xb941f1874516be 0x19842fb869d0d6a 0xb14170837f0e92) (w 0x49a578c30d15fa 0x2d8c5784b5f814e 0x12a43304af183aa 0x2dde2fb8a5d16c7))))))) (q (q (q (q (q (q (w 0xbf45c2c1790ced 0x28341574b87879e 0x17b420c843b1452 0x2d432a8b570b72) (w 0x2bc406680c1024e 0x1ba43618701170e 0x2ddc471895b0d3a 0x2bf417282e106fe)) (q (w 0xb1419e83e30e92 0x278205ac1d5061a 0x25fc3b14af1819a 0xe0c37986a10bde) (w 0xf8c3a485df04c6 0x3c00880130eb2 0x31c4f0476382a2 0x2d5c2d0859f0d02))) (q (q (w 0x1d1417282e10ec6 0x4c0ea830d058a 0x10ea3b1c00f0022 0x1bf43498043019a) (w 0x165c2bc85728dfb 0x10dc23281a30b32 0x167c5c386fd1452 0x98c10a8b5714ba)) (q (w 0x5441c1805704b6 0xb141f182e505c2 0x1bbc36581d5061a 0x1d641c787630e42) (w 0x4c008800f016a 0x18b446340b5867a 0x18405a87288d97 0x1da40098011001e)))) (q (q (q (w 0xbd2030c2650ea6 0x9c03087510712 0x1863b28265004a 0x1843ab83bd0ed1) (w 0x2bc408540b58ea6 0xa7411187290412 0x2d417d83ef03d2 0xc1c01180270342)) (q (w 0x3f419c82c50eae 0x3c3a982d700c2 0x12fa132c0130022 0xddc1f5433986ea) (w 0x1bf612285dc897f 0x11da390c53113dd 0x246c52b45278a4e 0x1d243a28aaf11ee))) (q (q (w 0xdcc5394763858a 0x163447d83ed118a 0x1d8c47b86771236 0xb1418387490e8a) (w 0x1d4c3b483bd04ca 0x254a3b1c0610eae 0x1c843b747658ace 0x4c008800f0ec6)) (q (w 0x1472132c2650e9a 0x67c1f647638a62 0xab24f0c37512ff 0xb8c1f8815316da) (w 0xb82578c05306ea 0x9641f54b6d839e 0x2e2e1b982e11713 0x143a53fc37314fd))))) (q (q (q (q (w 0x1ce25c6c4f70abe 0x64408c8b8f8342 0x9c17a835f07da 0x8c0098011001e) (w 0x1d440308757004a 0x1d4c17e80ef04ca 0x2e4e2af86649723 0x9943a883050f1d)) (q (w 0x2e4605a8b910f1f 0xbd25cac4310a19 0x940138b97872a 0x9401382f49733) (w 0x23925cdc2650ea2 0xfac140816f04ba 0x198c48d867707da 0xef43c787490e8a))) (q (q (w 0x15c403087570ed2 0x1d644f7875b0ade 0x2e44166871f1732 0x4c13287510ea6) (w 0xbd41af800f0022 0x9943a88025004e 0x1c7c5cc87590cca 0x440098b91059a)) (q (w 0xbd41af8753001e 0x9943a88025004e 0x3bc0f483008ed3 0x1d3419981170446) (w 0xaa40c881a10e9e 0xd7c1f583ed053a 0x9401180271736 0x1d4c3c782650ea2)))) (q (q (q (w 0x8e0308757016a 0xa762cc84c309d5 0x1d440128027168d 0x6bc344474d84ca) (w 0x13e403a869d05f6 0x14340a5865909f6 0x1d243a284370a26 0x2d43a9874d07da)) (q (w 0x52e03087570f1e 0xab410287210675 0x1843a488e30dd2 0x9943a882f30046) (w 0x1d5a390c025004e 0x1c824f7c061033e 0x1d62390c9ef04fa 0x1c7c33289ef9732))) (q (q (w 0x2d413287511476 0x4c008800f0f1e 0x1c843b74b478ea6 0x2d41f683eb0296) (w 0x2d1c03087570f1e 0x4c008800f0e9a 0x1ce408082fc8297 0xbcc3aa8333059a)) (q (w 0x1d641048b990e9e 0x10d425385f708da 0x940138b470296 0x9741f682650ea2) (w 0x44007874d07d6 0x1d5c05a87530026 0x11b2012c78f00c2 0x1d6c10484370b1e)))))) (q (q (q (q (q (w 0x8c13e8721055a 0xfb40a788e30dd2 0x2d43a683eb04ba 0x12b43c780610eae) (w 0x231a013c749004a 0xa7c23684690982 0x10ac2dc81d90416 0x195c16882cf0d12)) (q (w 0x9c18082fb02d6 0x12b434e895b0daa 0x1d1412e8025029e 0xfb41f582650e92) (w 0x1e3c05a87530e9a 0x27ba012c0610eae 0x1d4451d871f0cc6 0x3c3c780b504ca))) (q (q (w 0x9e3a980130022 0xab43ad8207153d 0x53c47186e90e42 0xfb401187490296) (w 0xfac012802704fa 0x1843ab80b50e9a 0x23f43af41018f1e 0x1d5c05a83eb04b2)) (q (w 0x1d34012878f00c2 0xab436d86ea8297 0x6bc103859b03f2 0x40421a85bb0b6a) (w 0x94013827d0296 0x2d43a683eb0046 0x8e3c780610eae 0xb44012c4fb0cb5)))) (q (q (q (w 0x3c2998b8e804f 0x1843ab80130022 0xfb401187410ed2 0x1e3c03087570e9a) (w 0x4c008800f016a 0x6dc0d782e0801f 0x4e165865a8023 0x8e0b6816f0ced)) (q (w 0x2392030c4970ba9 0x113c23440b58782 0x16e2080c6810082 0x15320a5c42b0b3e) (w 0x18740104265827a 0x11a62c0867684fb 0xdec260c5630cc9 0xdcc0eb82e88b1f))) (q (q (w 0x1d161bc86628e43 0xb2417247498bf2 0x73446d474d839e 0x4123a8c1d30e9f) (w 0x974471475382de 0x7be0f788c5041e 0x1d3e47e87710e9d 0x1d443a78ab503dd)) (q (w 0x10e421888d883df 0x1d560da81f88e9f 0x1d1c3abc61d0e59 0x130c0bd475b8042) (w 0x1d7e18689b482f7 0x24aa3b4c5791391 0x1d5c010478f8cf2 0x9223abc7470f1e))))) (q (q (q (q (w 0x57409e48d984d2 0x27be1958af69257 0x147a54fc53501d5 0x12e42224af7888a) (w 0x15ac2b38a0e968f 0x196c3308a1f0832 0x2b2c34a8044941f 0x6843a687210216)) (q (w 0x3c4744acb819a 0x234e00788d291d3 0x252a035c00f00d5 0x3c483494b801e) (w 0x24860078920920f 0x18324f3c00f13cd 0x3c01d460d801e 0xe600780388077))) (q (q (w 0xda043c00f010d 0x3c0414037801e 0x27d600789f48107 0x28da042c00f0109) (w 0x3c5124a37801e 0x29660078a58944b 0xf724d9c00f1365 0x3c59543dd801e)) (q (w 0xe9600783a49657 0xfc2007c00f1689 0x164a5a2c67106be 0xbea5c7c19f0ad2) (w 0x1ce25c8c2c5060e 0x1ebc00b8019002a 0x2d3e5a7854c8e73 0x2e6601382cf0d11)))) (q (q (q (w 0x246c01182811189 0x2e762c683ec9737 0xafc3294b9f8cca 0x643b04ba18cf2) (w 0x2e8e3dd8017002a 0x164c270814d11c9 0x261a542ca850b22 0xe9c33649878bee)) (q (w 0xe6449043a791a6 0x291a5d2c66d0cd2 0x151c29f81730292 0x5cc14688d48a8f) (w 0x2c9433b81250b22 0x15e42868439086e 0x5660ac813e948f 0x196a3aec4fd0eb9))) (q (q (w 0x15e42a14ba78b5e 0x1a4439e4ba98ab2 0xe441c9806a9757 0x176a5d6c2ef0727) (w 0x189c42a4baf848e 0x2b025d9c85d1763 0xe541aa48c39186 0x2ed61d188d29583)) (q (w 0x146a5dbc3671069 0xb2458b4bb981ce 0x2eee16287ba962f 0xba25dec13b0aa1) (w 0x157c3304bbf86be 0x2f0e38b84ea9783 0x6f2588cb1109d5 0x1a2435d82c9046a)))))))) (q (q (q (q (q (q (q (w 0x1db4048869d12b6 0x2f140f68688978b 0x2f16048869d0eda 0x3425e3c5f70cc1) (w 0x4ec1ad4bc98d6a 0x2f3612e83ea9797 0x24c25e7c1970b25 0x24c61928951019a)) (q (w 0x152a4a8c4810a95 0x3b417a4bd18932 0x2f561b3866297a7 0xc025ebcb9b07d9) (w 0x10cc2864bd98626 0x9741f844338ade 0x19925edc3790cc6 0x2f7e1bd8bdd8ae2))) (q (q (w 0x27c33085df0c9d 0x6c09e4be18142 0x2f9612485d697c7 0xab25f3ca4305c5) (w 0x39c3db4be99292 0xfb25f5c0bf05c6 0x18743e94bed829e 0x2fc62fe866897df)) (q (w 0x194432685fd0cf9 0x111a328c0a1013e 0x15e449d4425884a 0x1c6c09d8248888f) (w 0x4f238dc07f00ba 0x16c38d801b048e 0x250c2a6471b80fa 0x250e2eb84990e36)))) (q (q (q (w 0x111c53085fd0baa 0x1f403f80810f76 0xde41bd895a97e7 0x23dc49d88c7173e) (w 0x1f1c5f987e3130e 0x189c3eb86510b82 0x1f4c2cd86310c66 0xef41f1876d0122)) (q (w 0x1eec5f787db0626 0x8a40df81e68ca3 0x19443ef47c78456 0xde453d83ee8ca3) (w 0x246c0aa856b0b1a 0x198433188f71276 0xef43b680910bbe 0x1eec32887b3061e))) (q (q (w 0x19f43274a7b8fc6 0xf8c050809f17e7 0x250c4d340a194f6 0x298453d80a10fb6) (w 0x1fc04087bb088e 0x189c3e940a180fa 0x1eda050c0a10fae 0x1c6c5c88a3b134a)) (q (w 0x17f42ea85d70932 0x189c0f887db0fae 0xef41f183df0c3a 0x28432887b3061e) (w 0x2043dd844714c2 0x2863e9807d00fe 0x2552328c5f112b5 0x71c17747b78ab2))))) (q (q (q (q (w 0x25cc4a1c5b706be 0x1c6a4d2c5e30b3a 0xf0433b471b8932 0x2b6a53dc57f134f) (w 0x96c1564adb8afa 0x12b4253859897eb 0x97413183f097ef 0x298438d854c97f3)) (q (w 0x1f404085750af2 0x284c2864bfb80fe 0x2ff62cd87d29427 0x1f6a5ffc59b0b69) (w 0x2843e1878f17de 0x30061988b4897df 0x2ae2601c39f0ce1 0x2443308aef160e))) (q (q (w 0xf1c16685670eda 0x2ae418289a09573 0x1f44e483e10afa 0x1f0c04f809d00fe) (w 0x1efc47385670142 0x26865f787e30f76 0x25542ef85d70fad 0x29842a683530cc2)) (q (w 0xec433b85750af2 0x2ae603f807d0102 0x12045d4871b14c1 0x48c03f807d0102) (w 0xd5446885d50e37 0x25542ef87d71753 0x26841c48ab90cc2 0x1f8c2b380a10f86)))) (q (q (q (w 0x99453049a197de 0x15d42bc80e11572 0x101c1d8867705e2 0x1fc03e805b0102) (w 0x2fbc3f1809f013a 0x2843e189a10f96 0x2bbc1668b6880b7 0x2ae647b876d0122)) (q (w 0x1eec55c8ba90f7d 0x49402d830507ee 0xd7c3eb87db17c2 0x177c2f685f70bf2) (w 0x1f8c330866512aa 0x16e05087c317de 0x19dc4e483b11379 0x17542eb871b17f6))) (q (q (w 0x18cc12f88e48e37 0x24448d87d311fa 0xf1c4ae47d78eda 0x15ac2e987d70762) (w 0xd7c47b805b0ada 0x2fbc3f185df0cc6 0x145c5fe89c48faf 0x177c3eb854b0a42)) (q (w 0x16c2ac8a610e36 0x1fc0408bef0fc6 0x1f0c4d087cb00fa 0x16e3dd89630142) (w 0x3bc5f589bb05f9 0x27404d811f0242 0x29243d9471b813e 0x1eec162871b066a)))))) (q (q (q (q (q (w 0x1f7c05087c31372 0x1fc03e805b15ea 0x270c08b471b8102 0xb941af80bf080e) (w 0x27c04e809b0ebe 0x14c438d47d7858a 0x101c50481168e37 0xbec17f83b101de)) (q (w 0x7543d9822303d2 0x27404d87d7038e 0x2843e18bbb013e 0x1f402d8af5061a) (w 0x1f5e3ef808100fe 0x68c14489231189 0x19cc35e86cd01ea 0x33c06380750cb6))) (q (q (w 0xcd43d981d505ca 0x1eec18688f70fae 0x3f43ef876d0122 0x2bd438d8bbb0f96) (w 0x20403f807d00b6 0x2bda38dc0a10f86 0x2fc3e5851b0a5e 0x79c17289ad003e)) (q (w 0xbec0f48223038e 0x17402f84070762 0xb1404f809d0136 0x1f457a838f0f76) (w 0x19b202ec08100fe 0x17e05087c307ee 0x1db40488a0d13f1 0x55434b89408137)))) (q (q (q (w 0x23ec51986a9029a 0x25f4311809b0c82 0x24417282e303ae 0xc945c180a10eda) (w 0xb143ef871b0f5e 0x1fc03e805b15ea 0x19cc4e2409b8102 0x24447d88c50a3e)) (q (w 0x1ebc1928b830eda 0x2bd416287df0e36 0x20403f807d00b6 0x3043e5897d0c46) (w 0x1f6c04d80bf019a 0x17402f840d0cf2 0x27c04e838f0f76 0x1ebc19280a10f86))) (q (q (w 0x16c57a87df0e36 0x814040807f00fa 0xb145c18b6680bb 0x15ac47187bb00bf) (w 0xc943b680910cc2 0x24402f409b943e 0x238c3dd83250eda 0x287c048809b0bee)) (q (w 0x1ebc02e87e315fa 0x1f402d8af50e36 0x1763ef808100fe 0x17402fc6310fa5) (w 0x94c1a6405d8f7e 0x1b1436e85b915ba 0x189c4b088c50832 0xbf451d857911f6))))) (q (q (q (q (w 0x1db404883c71392 0x1ebc192896511ce 0x166c32d805f0e36 0x16c57a82c70fa6) (w 0x174040807f00fa 0x1f8a02ec7bb0fbe 0x3045e2897d0bc6 0xb941af82630192)) (q (w 0x50c32c841905c2 0x1ebc192859b156a 0x1f7c48184ab0e36 0x1743d989b103aa) (w 0x1fc03e805b15ea 0x15fc2cb405f8102 0x18c453784eb032e 0xb2c34087190296))) (q (q (w 0x2ce432d895b00b2 0x24450f8afd0c3a 0x166c38d87af0eda 0x26c40ea89030956) (w 0x16c57a805d0f66 0x17c040807f00fa 0x2461c7867080bf 0x26c42ef805f0fc6)) (q (w 0x1efc3d980a10f86 0x16c57a805d0286 0x1f4c040807f00fa 0x1765d5863880b7) (w 0x17e2d081af0b6d 0x1f9a03ec01f0891 0x9fc156405b80b6 0x262a03fc3ed07e2)))) (q (q (q (w 0x14d428d40818766 0x27612385d68137 0x71c28980bf05ed 0xe1204fc8ff086e) (w 0xe54338408f811e 0x50e0e081e28143 0x3aa0d7c3bd1721 0xccc17941e98a62)) (q (w 0x3ae00d80ea8e37 0x144a3b6c70f1189 0xc1c4da47af817e 0x1eee1e38a3a8f67) (w 0x24923dfc0171365 0x643b347c380b6 0x1d9e02d8017002a 0x5c00a80190e59))) (q (q (w 0x70446c47cb80b6 0x109626b84248fa7 0x2cea0ddc2570375 0xcc5994257882e) (w 0x5ee04c817a89af 0x1df218dc31b14fd 0xb5c2e7477d812a 0x1f6e10285ce8faf)) (q (w 0x1aa3efc6571731 0x2d2a3f1c05b02b6 0x17243d147e78bce 0x1616b80048f47) (w 0x1efa3edc2d70fb5 0x11c11447bf80b6 0x2496023822a91b3 0x11ec23e84b50891))))))) (q (q (q (q (q (q (w 0x6400a87589283 0x152a4aec05b002e 0x12bc27a49618756 0x23724b1c54b09a6) (w 0x2caa46ec4f9039e 0x2be24bec05b002a 0x4f24c5c3110766 0x75440349a18176)) (q (w 0x261618389849367 0x26d640f82cd1039 0x14fc14684cb1299 0x1aec11849b98cee) (w 0x6e411949bb92b6 0x26f630e882c8373 0xc0e1e382cd0605 0x2d7a4e1c4d315f5))) (q (q (w 0x27162a2853f02ea 0x27e60f881f303b1 0x2072504c1870a99 0x170446c4a338632) (w 0x2926313882a91b3 0x243253fc13306b5 0x15fc4624ab98762 0x261c0aa825f11c6)) (q (w 0x178c4aa862f0b6e 0x282257bc59d12e6 0x6144d04a09831e 0x13dc30e8a469343) (w 0x4b42a64a478aaa 0x7c24a824a95f3 0x16c1d3866895f7 0x5400c871e874f)))) (q (q (q (w 0x16e2595c05b002e 0x63c2024b3383aa 0x16c00c8aec880b 0x1ac246854a95db) (w 0x234c2eb4b3b80b6 0xcc41784b4b80b6 0xe4a5b3c0e316bf 0xef4434439380b6)) (q (w 0x645734b699162 0x9c40f34ae780b6 0x2e662fe85d884e3 0x75c47e826305c1) (w 0x13e427d88ca9753 0x2eee1318b7a9757 0x234a474c05b11d1 0x16c03548d380b6))) (q (q (w 0x12e02d804a80d7 0x252a024c05b0091 0x16c483494b80b6 0x248602d8920920f) (w 0x279a4f1c05b13c5 0x16c30649e780b6 0x6602d80188c1b 0x5a00ac05b0029)) (q (w 0x16c4fa401780b6 0x28de02d8a3693eb 0x2962512c05b1449 0x16c1ee4a5980b6) (w 0xe9602d83a487bb 0x2e92007c05b001d 0x16c5d64ba580b6 0x16e02d8bb4975b))))) (q (q (q (q (w 0xc3c16781eb12dd 0x2e2612f8b88861f 0x25325dac2631799 0xcdc17a494d9236) (w 0xe5c035433785de 0x1aa5e6c399178b 0x5a1c5c38d0716 0x181c1d242438486)) (q (w 0xbba5f0c66d0cd2 0xcac4334beb83ba 0xc6441b4bef8ff2 0xc4c3f64bfb8656) (w 0x1a925fecbfb0fe2 0x53c55546a5872e 0x23344a9825d1736 0x12fe1bb84bf07da))) (q (q (w 0x4cc555c49100d5 0x29f2602c54d0a96 0xe6c0354c0789ee 0x190c13b439b873a) (w 0x157c2a24c098c92 0xbc407189208a8b 0xbc2605c3950142 0x18bc3654c0d81c6)) (q (w 0x303e0f182f68d97 0x11642964c1181c6 0xcb401f82109827 0xcb401f81068423) (w 0x305e24c85d4982b 0x2aa260cc6d50d39 0x643a3419b8336 0x241c3374aa9802a)))) (q (q (q (w 0x307615982229837 0x6841bb88cf00fd 0x307e376807e919f 0xf523b1c0e70ec5) (w 0x1a540204c218df2 0x30960f082f69847 0x3032613c5311771 0x109a606c06b0736)) (q (w 0x10f423c8c29895e 0x2d3c4f285509857 0x144c46e850c985b 0x25d446ec8ff155e) (w 0x17b42db4c2f886e 0x2aa600b8aa89863 0x65c2c981790211 0x30d619782f69867))) (q (q (w 0xf0e1e183c51189 0x279c53fc39314fd 0x27d261bc5d70bfe 0x30ee0358c398922) (w 0x30f611f85851809 0x2aa400c827d0f95 0x30ec2a881390276 0x91c0338491187a)) (q (w 0x2aa261ec23f048a 0x98c4724c3f932a 0x2dcc39c4c418bee 0x146c08c82c50ede) (w 0xe4c0b0816315ea 0x46600a803506be 0x2b9c08c8c3f06ad 0x14a42908ba3002a)))))) (q (q (q (q (w 0x4cc2a685750b0e 0x183461e823f00d6 0x5400c86270e86 0x5861cc806a8233) (w 0x14a6457896d1151 0x76c13b821b0389 0x30fe16288ec8437 0x1432621cbcd0ce1)) (q (w 0x19dc3d34c458ace 0x22144b68886988f 0x312e2ce85b89893 0xbbc17a833301d9) (w 0x313e4f585b8989b 0xe3c33f4c51838e 0x311a629c6710cd2 0x152c29485750762))) (q (q (w 0xd3c3388429175e 0x86c2e24c47969e 0x311c244813300d6 0x86e5a78353069e) (w 0x25ae457896b1151 0x206c5108b571065 0xb061608bf2988f 0x22da599cb331035)) (q (w 0x2ccc4194bf3988e 0x22dc622888c9667 0x315656f88a6988f 0x23410089c70389) (w 0x1e9c45b420193d6 0x806214820098af 0x80262cc5e316ad 0x122424b84450b82)))) (q (w 0x2d3c1a9801f0a96 0xfd432742018436 0x2ae462b421b87ee 0x13645d783f58852) (w 0x2d3c1a786710402 0x20ac0ea88128403 0x62dc5b90f46 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,92367500042293),(6,1842008533760098310),(7,1153060606049755323),(8,270246767524896803),(9,53881573122067),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,1080970574069645424),(17,8523096095),(18,53881774424083),(19,53881774465043),(20,116561655931074),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,145140366901257),(34,145140367032329),(36,11275534473),(37,13423018121),(44,1842014031989407760),(45,1139541013624791229),(46,311992930197622714046173282310),(47,7248076835),(48,129758144454863),(49,76473450290568017609162921),(53,13691617436),(58,46734814511125),(61,14942214005766452543494),(62,116561924366499),(63,752701396206807393104721936416),(64,292766415130648598),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,307032101584111000490510352400),(72,139104060186811),(77,117111478493332),(78,129758144192675),(79,56826302738912111124717641),(80,139104060137653),(90,21103076649221157653084487537704173574),(98,210473382429295763860352008198),(117,810737553594581141),(118,954848893111279762),(122,1252017190694215698),(125,954869236425367636),(128,64639066106214611858873200695031513094),(140,4442357791926777697211565850222695),(146,8523579471),(161,94569476980901),(165,4899495972),(172,981873240057274514),(176,1139522868595876012),(189,14462675240287337824262),(191,131955623256148),(193,122606352302232),(205,3136239257294674796552),(209,10625612834976808796184),(212,88521290514584),(213,105563922088088),(215,571992890495377446),(220,10994736877532027912235),(221,1342132618984276011),(241,94569275629730),(242,98967322140834),(243,98967590576290),(244,8006846293677092020370),(247,140209296686012104765858015539239839727622),(251,10846928735012546469922),(252,10847144907794660253730),(253,10847144912193109418018),(255,11275657378),(256,584378126552298299624177229987),(257,11678310562),(262,14698496159),(264,4464440851153048338457),(269,8892393607402226180281),(279,481920898216337449),(289,1058459173606678686),(297,1342130966160039973),(299,1459212463790161989),(306,8191340759310620917906),(309,129758144209069),(310,1067456478330593434),(312,103915929772194),(318,8855310942778535436391),(321,8855310942778535419996),(324,252231819058339862),(334,101553901346193908850819104),(341,11215908654132681343016),(342,11216124826914795126824),(343,11216124835161333678124),(352,623994626288263497035130699944),(353,1080961229026328744),(385,571989591960371222),(391,571992890495279139),(397,292763116193030185),(400,1059407912706925773756310348354895450078314502),(403,292768063861104665),(411,7859177769894965215396),(412,3136239257296285614109),(416,128657827389637),(453,112163139592379),(457,112162871140533),(461,112163139592373),(466,139101912670389),(467,140754468823221),(468,1135012671898730676),(469,14228742341),(481,118477608298068373619736582),(484,14647093112288856678418),(493,12886466746),(494,140754468716763),(506,1135035763924705471),(513,8389492813),(514,122608164495519),(519,314474552858191494830962638854),(525,45084607799346),(530,13624737991),(534,1724197948860790897544004255219718),(537,562996688169050185),(546,112163609419970),(547,69825095802935),(548,116561924366530),(549,116561924391109),(553,1468216364308684866),(554,98966449619093),(558,12080996517),(560,423378501912535072),(564,69825095778335),(589,16107167864),(594,6308864032),(607,314474551308705530535108280326),(608,68725584134173),(619,14462675234789779685392),(622,8670969634171249090758),(627,92367097372725),(629,12396716465226540220488),(633,114912791199944),(634,131955422773452),(640,14757800629119163580434),(644,3136320322089578283044),(659,67405584373814655582396552),(660,1135039063197188164),(674,4612095892728226332698),(675,127961291594075644193300841144209903845382),(686,50033483989069),(711,68725584175133),(724,14647196734113620049926),(725,58829375422499),(728,445903097857089556),(741,24785303817050211028729875),(742,119855291179098),(743,12080971835),(757,1067482319001313434),(761,1747465382480273424),(772,4685936897923196837929),(773,138554573168874),(774,129205368479914),(777,1135039063264952522),(805,1153054011328929968),(808,14315182367884989136912),(821,1153060609002922172),(825,216060678782982),(832,1751936541212688390),(833,14351864156061918576646),(834,1769950939722170374),(835,14499523693537323687942),(836,1787965338231652358),(837,1805979736741134342),(838,1823994135250616326),(839,1805985234970443792),(840,15089787958356128956422),(843,3252489),(844,65289410679062857581273236),(845,65289410679062857581273238),(846,1783467236833591312),(847,14794640053176776130566),(848,1823999633479925776),(849,14647120164676906270738),(850,1139539911093215405),(851,77378373745326615895974041),(852,14610172612439680614406),(853,14499546212087229857810),(854,3186967),(855,72844901930781155104465056),(857,3219733),(858,3252501),(860,3350805),(861,3186987),(863,3252503),(865,3186971),(866,3219739),(869,14352138905324592693254),(872,210474893807931214330339803142),(873,3219749),(874,3252517),(875,3350821),(877,3252519),(878,3219755),(879,3219787),(881,17614096474918247351157474233877225490),(891,1582186424452580546205703156662278),(893,106663500726289),(894,129206173786287),(895,3219781),(896,3252549),(898,3187015),(900,3252551),(902,3187019),(903,3219821),(904,314460346836157933512206549008),(909,815244452293714068),(910,981891382267494490),(911,873800593164091450),(912,292764765661798420),(914,3187039),(916,873790697559441448),(918,106663500726374),(922,3187055),(924,927837191354384408),(927,873797294629208116),(928,900826588974825544),(929,1053948976305422442),(930,68726725025837),(931,106663500726398),(932,8389140525),(933,106663500726392),(934,30789882634260),(935,210470662604424519479910858758),(936,188186834760201105790816354310),(937,3505133592628055687188),(938,10847144907794861588519),(939,9334926305739763105938),(940,1135013769598091388),(941,131954415779986),(942,1787979085415464966),(943,544968543952085028),(944,106663500726326),(945,117111143178393),(946,68725181521973),(947,927847088032825408),(948,69825095753783),(950,13466474479869688414214),(951,954869784503271508),(952,59380540481577),(953,463906499706937385),(955,292766964349476889),(957,15772237997),(958,193137990638882247014594314246),(959,35738087759913),(961,828761848514101396),(962,131956026105946),(963,6936818014670272815186),(965,1157557611157856458),(967,139104395731125),(969,11275321414),(971,131957099831405),(973,7248633924),(975,105565599555678),(977,8389484612),(979,128651317190724),(981,1004404981955256466),(983,81919790981188),(985,292766964819337252),(987,8389484635),(989,571989592027619366),(991,113261375971486),(993,113262516822174),(995,70124486750212318741995656),(997,113261375897702),(999,2576130962407846173329965812154374),(1001,102266259726501),(1003,11274772533),(1005,3959857193),(1007,14647097636781285597190),(1009,112161730027669),(1011,7181082669),(1029,34155142983842989261160454),(1116,864790092622274615),(1117,105565196853305),(1118,864757652734263349),(1119,972894630655205529),(1120,828761848581218452),(1121,1062978718300438725),(1122,14462598659850004201478),(1123,14351918195407746891782),(1124,418867204697006109),(1125,255039224581488759049782706192),(1126,68726725025845),(1127,752705325215703124601762807833),(1128,869299194237984922),(1129,139104127639708),(1130,2271830445472209030955562512285702),(1131,11073847394),(1132,72845197051658138817970329),(1133,188186834870868059434191552518),(1134,16284909140521534359368872998989856774),(1135,1062978719374139562),(1136,188186230592479744849797677072),(1137,1769956437951479824),(1138,193141617416390630498019442694),(1139,8523309087),(1140,1139541013624758459),(1141,292763114783580182),(1142,3800308533151081578537),(1143,122060489056403),(1144,986391685037809818),(1145,1058450378654703779),(1146,140754468577483),(1147,8523276319),(1148,1053941277374947380),(1149,30790016974895),(1150,7248601124),(1151,53881774612516),(1152,562982392772861988),(1153,6912770084),(1154,8389353532),(1155,139101912703165),(1156,72846340790327503503016072),(1157,8523571262),(1158,14966317118),(1159,118761551667395),(1160,129207314800794),(1161,68725651284027),(1162,1139515171880214682),(1163,68727060881444),(1164,14295441556),(1165,8523472958),(1166,122608432963758),(1167,118761551667401),(1168,139104396091548),(1169,8523472928),(1170,70125113957525223174865049),(1171,6912786470),(1172,1139516820946329764),(1173,851282594758877330),(1174,252231819259576340),(1175,8389533788),(1176,4464494909193460293657),(1177,62128715800608),(1178,4611965274043435073562),(1179,869297544769216676),(1180,8389533756),(1181,69825297129527),(1182,8389492827),(1183,70124486727690471777525896),(1184,70125667485961969869537416),(1185,828761844487045181),(1186,50583239729188),(1187,1139516820946329748),(1188,2693476858882863341588),(1189,16980517057),(1190,2576143350272859703850055873200134),(1191,59380205264969),(1192,14899961931),(1193,68725651284021),(1194,8389484636),(1195,8389492821),(1196,414377900465627161),(1197,1747438439814627344),(1198,1135020367473262716),(1199,544971292999589924),(1200,122060489261253),(1201,131956295295185),(1202,265743167897444377),(1203,279253966913970198),(1204,292764765124861984),(1205,9298240005711365685316),(1206,7584178244),(1207,4685765759488022167590),(1208,828761848245362796),(1209,8389484604),(1210,7181344845),(1211,210474894693374926569259270150),(1212,230282540043249356000202981382),(1213,56629546901545),(1214,113261375897751),(1215,292768064666533917),(1216,8389484629),(1217,53881573171219),(1218,2398342472200383512598),(1219,68726054035529),(1220,62129655324720),(1221,562985691509088281),(1222,59380808982569),(1223,51682415468569),(1224,8389484580),(1225,16980475965),(1226,12818833502),(1227,50583239802953),(1228,15905603620),(1229,51683221053465),(1230,252230719546662932),(1231,56629412667433),(1232,102265051635863),(1233,2398355985198288879642),(1234,101167217483883),(1235,69825297129503),(1236,16108044414),(1237,62128715956297),(1238,3136198723250170396697),(1239,15905603652),(1240,59380540547113),(1241,837761893560393765),(1242,102266661404723),(1243,68725651234869),(1244,172882053737965714429857608114666477846534),(1245,188184417093060850714365100048),(1246,1080962875139088436),(1247,3800281511003225923606),(1248,68727060840516),(1249,14027415752),(1250,698225990808482368784529850389),(1251,11073765444),(1252,69825297080375),(1253,7584178212),(1254,50583642480713),(1255,6912884786),(1256,50582904119321),(1257,46734613487686),(1258,50583239729172),(1259,544969643463712790),(1260,8389378077),(1261,68727060881476),(1262,62128984006692),(1263,270248416993779748),(1264,292768064398073885),(1265,1139543212782231701),(1266,128656686538949),(1267,132507057873052),(1268,53881573171253),(1269,1917027),(1270,12482682931),(1271,544971293200973849),(1272,292766415130648614),(1273,59380540809289),(1274,132506923384988),(1275,571990141984759834),(1276,88255385108873683681992741),(1277,8892393620597171101872),(1278,60755311598650549368701076),(1279,1058459725174702275),(1280,10805797016),(1281,1080992561952964667),(1282,1153060608667033787),(1283,140754468479163),(1284,14698406047),(1285,1058450378654703791),(1286,252231819058356271),(1287,2535568625126283667615328279822352),(1288,119860995530845),(1289,59379802611780),(1290,65289632134584929007206536),(1291,129207516225743),(1292,1032291),(1293,292768064666509337),(1294,68725651185693),(1295,8389042205),(1296,128651317190765),(1297,105561639608379),(1298,1085496715363246236),(1299,1252017190694215701),(1300,4464440855001540362265),(1301,128651249950774),(1302,92369178271801),(1303,959372835851509917),(1304,2398346977999168356378),(1305,810714457205800985),(1306,9482765974551113826368),(1307,129205368479907),(1308,8560293671679284551816),(1309,279255616248537126),(1310,14295834820),(1311,98967321780281),(1312,864790095776915513),(1313,14295793685),(1314,6107603017),(1315,4685936915517328719878),(1316,1053941277374865460),(1317,51681408819221),(1318,50583239802957),(1319,5704925261),(1320,83418980899165915859558418),(1321,188186230407953749620159610896),(1322,17181941869),(1323,12961230606964265139170224062291116038),(1324,140754468823233),(1325,58830784667689),(1326,59378191736873),(1327,544967994061987881),(1328,981897980142665818),(1329,7181320242),(1330,770065),(1331,50583642480708),(1332,51682751389769),(1333,10994705349585723023394),(1334,207996897813956156608928170000),(1335,21103583714409381623528962935377494022),(1336,2576059161281805791331996049473542),(1337,1769965786551910416),(1338,1193495685648056336),(1339,508966136420245545),(1340,571989592027619350),(1341,8523358239),(1342,50033483989012),(1343,8080592741425252483229),(1344,382838407678042141),(1345,1751946989861617670),(1346,20771094208445086146569740689072062470),(1347,51683154042953),(1348,14295793817),(1349,53882177216562),(1350,58829979541554),(1351,30830486434547406045691932),(1352,292766415130632223),(1353,69825297129531),(1354,50033483751449),(1355,307042983687591149205452980240),(1356,17181941821),(1357,129758144077987),(1358,4685765761687313907737),(1359,65592084932391524614971538),(1360,633901773380068448352520855602),(1361,172878397934947658754292103845225150152710),(1362,46734747705364),(1363,544968544220520489),(1364,113261375897726),(1365,1058466322579816604),(1366,14124629614399364414538512644219994118),(1367,50583239565331),(1368,1724197948860790879528505898565638),(1369,8191340774156578226328),(1370,30789480030244),(1371,30789882683409),(1372,14966841471),(1373,1134976933407744059),(1374,1080980467325132884),(1375,105561572499515),(1376,1139515171880214698),(1377,131953475969076),(1378,13624737989),(1379,118761551651016),(1380,1769961388371099654),(1381,1724183099323159923581853553000454),(1382,752701396169895885061033869320),(1383,14499469642643938623494),(1384,68727060471853),(1385,1801489334609272867),(1386,14757800599428658323474),(1387,172884213124892478856734277625938861752326),(1388,68727060521005),(1389,69824290562080),(1390,1270064574820999191),(1391,8523808875),(1392,10182981050299704344597),(1393,14315236402833979179024),(1394,68725651234845),(1395,927837191354335352),(1396,10182981046451346538517),(1397,131955623452756),(1398,7600842277073078861864),(1399,8389091357),(1400,50512144616677001766439734071362060317),(1401,314474552378751796446673108998),(1402,927840490963058740),(1403,314474552858380663610383925254),(1404,122060488827037),(1405,7637866384454172639403),(1406,8389042221),(1407,8389091373),(1408,68726389317673),(1409,698225385275562317755575418908),(1410,118479416146543790858043398),(1411,562984042241605677),(1412,105556941905961),(1413,13221372011),(1414,753681),(1415,508953492304863273),(1416,277323052425806766473933455376),(1417,8707921582792227905586),(1418,752701396169895883961522225160),(1419,252230718942634004),(1420,15704514673),(1421,62129588052009),(1422,688313402259158521320900329490),(1423,119989023840511190959824902),(1424,737844302235972945069583220773),(1425,6166129837423787090421638926483492),(1426,423388948615307290),(1427,13422329873),(1428,14497259589),(1429,927843789497942074),(1430,14295867593),(1431,270246767524741139),(1432,270246767524782099),(1433,810740300359942212),(1434,869297544567750809),(1435,235231579674516340720154148880),(1436,5503361059),(1437,999919526887129244),(1438,445889352217042980),(1439,486421748863377444),(1440,7890050474113739166037813344993286),(1441,120410080764061),(1442,9335115386546978947104),(1443,130305551278274),(1444,959370087072440473),(1445,139103992889500),(1446,68725651284013),(1447,14698537114),(1448,8389304380),(1449,210470662272369615354256818182),(1450,213861655527430),(1451,59380205002793),(1452,50582903824409),(1453,831929559717276986468869578777),(1454,32946623168244965777489940),(1455,869298094323474580),(1456,563000536661114930),(1457,68726725124165),(1458,129758144192687),(1459,869298094323507353),(1460,1080969471201894455),(1461,292764765661839405),(1462,270246767524986915),(1463,68726724976693),(1464,292768064398032925),(1465,4464494904794943995929),(1466,869299194237984938),(1467,68724644552745),(1468,122060489056415),(1469,188186231035255650212670308368),(1470,8389533781),(1471,12175256455500821782597),(1472,117111478845588),(1473,4685725226541284319257),(1474,69823149367319),(1475,571987942693027871),(1476,292768064398008357),(1477,2398355983549021437997),(1478,68725584338964),(1479,51682751291421),(1480,292768064330965030),(1481,68725584339004),(1482,50583239802947),(1483,1139513522209980564),(1484,1139543212648120490),(1485,118479416074478498493890566),(1486,3505300244508449407032),(1487,4612113896130277244984),(1488,76473450484245892672528553),(1489,113261375897654),(1490,140754468872379),(1491,59928887050277),(1492,463901551501918253),(1493,255041340828965974745089818640),(1494,918837140670292132),(1495,1062978718233223331),(1496,1053944575909748794),(1497,128655343542330),(1498,490928097672495149),(1499,837738254530224182),(1500,118761551470745),(1501,269893900516243570783747801104),(1502,120410080764051),(1503,851211119455666196),(1504,68726725238869),(1505,14462751801482010001480),(1506,1139522868595875996),(1507,8389361741),(1508,14646948997100780822546),(1509,986391685037899923),(1510,139101912670395),(1511,51683220774937),(1512,129207516225731),(1513,64080005230588764028600466),(1514,68726725025851),(1515,7951019021048765528026778211319814),(1516,4464404833902042333206),(1517,562985691307679776),(1518,68725181480989),(1519,68725181521949),(1520,140754468872373),(1521,837759151493054619),(1522,8707921650969600164002),(1523,7859195713916340969522),(1524,50512935650458584662560384324313751572),(1525,846777897163497635),(1526,3431387165774643134493),(1527,8633941001195530043449),(1528,140754468872427),(1529,9298212954429740531810),(1530,11216124833512066236456),(1531,7315496992),(1532,490928097269751840),(1533,105561236906009),(1534,105563317805113),(1535,7248601156),(1536,959372836119945369),(1537,139104060186805),(1538,1058467972921122988),(1539,6107602964),(1540,77682376290325531360313508),(1541,9335137971623916118169),(1542,7527140877968797434009),(1543,56826302738952798155849876),(1544,465521072037501322492722258073),(1545,999917878425231510),(1546,4464440851152175808532),(1547,129758144454851),(1548,1319596475214430224),(1549,1153060608667123905),(1550,58337459986447837458366600),(1551,1000289404063883448084546781216),(1552,122106156644342787438133278),(1553,215506963595273),(1554,6936804533563641110676),(1555,14295670937),(1556,941365035351441603),(1557,8560212598639050645640),(1558,128657558904986),(1559,2170460491646858796317150567071750),(1560,68727060840484),(1561,414361954124242952),(1562,7121289988698977632404),(1563,8892389109849510027434),(1564,1085496717511073948),(1565,1085496717510803612),(1566,1058466322714157227),(1567,3800308533151081603113),(1568,2535571094961327208337673304539142),(1569,139104060276923),(1570,68725181661252),(1571,1135023662786297924),(1572,1080992567657136196),(1573,7181205540),(1574,64080005230591513344573586),(1575,15704031268),(1576,15704825924),(1577,139104328974523),(1578,15704514680),(1579,138554169606212),(1580,563008783870500905),(1581,8633886966796362989636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154262ec67718ad 0x11240338c5f827a 0x22c1d5801b003e 0x241c3384c618402) (w 0x24d6163893498c7 0x319629487970b69 0x712633c4730a35 0x4f45a74c6983ba)) (q (w 0x7c00d844500ce 0x216a635c08b0402 0x56c09e4c6d8b9e 0x31c630e885698df) (w 0x6c5a78c6f0a35 0x318463584730116 0x6c62f42018402 0x63c0c3854e98bf))) (q (q (w 0x2604455454f98be 0x153a62fc8b7111a 0x7c22483ab00ce 0x318614b85d68a9f) (w 0x31ae33b8c4b1155 0x9042ba81c5038e 0x22ac4b688b098e7 0x22a42f088ae98eb)) (q (w 0x15d462e4c778f2e 0x5c3e18c7298f3 0xeac5d7854b031e 0x153c10083b10852) (w 0x71612081c48a9f 0xec46354c738532 0x4f46164c6b838e 0x7c00d844500ce)))) (q (q (q (w 0x31bc6164c7b8112 0x6c63d84730a36 0x5c63080890a9e 0x31aa2a7c2011412) (w 0x27942a585750852 0x804504801718e6 0x282400b8c610a9e 0x1a41d642018402)) (q (w 0x12d432743ad80ce 0x11c425a844a8a9f 0x22b630e88ac8897 0x31ba635c7970cc5) (w 0xfd42a54c738172 0x5744d04c7b8756 0x31fe33c864e98fb 0xf6c33483f30ce1))) (q (q (w 0x31e263dcc7b07e7 0x259c4244c818852 0x22e445e4c838cee 0x2114183886a9173) (w 0x29428848b99172 0x73c4ad8a830d02 0x21bc2dc87e7171e 0x19dc017888d1156)) (q (w 0x3202017c9eb164e 0x15442a5834f0ce2 0x22f663d83ab0762 0x2cca63dc0150041) (w 0x1112640c8ab0b3a 0x152c258842318ce 0x3216616818718e6 0x321e23884b509e5))))) (q (q (q (q (w 0x2282644c33305e1 0x32364548c8b8c4e 0x32124c6c5e31319 0x22f41d8842918f2) (w 0x21241868832917b 0x2926524882898f3 0x22f2642c9b3103d 0x108c04343f387e6)) (q (w 0x193c2e148bd93ca 0x19c41fa4c8f8cfa 0x4ec45e854b069e 0xfce1f98201185a) (w 0xfd6433862710c9 0xbd24d1c2c71345 0x2ecc4294c918736 0x5426c8bbc9767))) (q (q (w 0x23bc45e854a9927 0x325633b8746917b 0x22d264bc3ab0ba9 0xb1c1714c998936) (w 0xfca64dc85d1066 0x31cc6334c9d98c2 0x327e2a5854d158a 0x3252461c8c30ba9)) (q (w 0x325c1d888c3087e 0x32862ba820107e6 0x2d3c6398c671185 0x282464f8ca1002a) (w 0x230e64e83f3192e 0x325250bca170029 0x325c1f94c958aea 0x301411f85d69943)))) (q (q (q (w 0x329646183f31947 0x2b142a883530bb5 0x329c21f8c94994f 0x324c1f982010762) (w 0x28244618ca5193a 0xe4c17a42019942 0x230e330896a87e7 0x282663b89eb0b69)) (q (w 0xf82461cc771185 0xe6c1784c95811a 0x31dc3308528993b 0x328663083e098ef) (w 0x543e589db0041 0x3252010c01712ba 0x1f5c41249db8116 0x173c42e4c95909e))) (q (q (w 0x329e18b88ec994b 0x226c4098c3f1081 0x32a62e08444987f 0x270645889c1116d) (w 0x32ae14b829304ed 0x2c6444e86271149 0x32be5a88884995b 0x2792658c6490535)) (q (w 0x32ce2a58c9f0116 0x5409e4cb592c2 0x32e60ea8830996f 0x32ee42a83b710cd) (w 0x32f642d83b710d9 0x1e6a65fcac50a95 0x2152660c8411456 0x330666083c70f46)))))) (q (q (q (q (q (w 0x330455dcabb10b5 0x10a4660cc5718ba 0x2112661ccb50aea 0x15d46604cc59392) (w 0x322e3d18c8a9983 0x212443782cd1461 0x48c1af879f10ba 0x2b142a886711296)) (q (w 0x28c66618cb50aea 0x146c663c18918e5 0x32c43344cc9985a 0x7fc0c48585196e) (w 0x6c12685c10402 0xeac2a880670f56 0x11cc664844900d2 0x6266618cb51462))) (q (q (w 0x26d2126c3c71075 0x2a6c04147ab93da 0x327c3f180b9136b 0x240c42949ed8a9a) (w 0x331c2a84a31990a 0x37c0424c9f8a96 0x28c2658c06b0492 0x26d40354a318b9e)) (q (w 0x32de0968137196b 0x63405e89b50581 0x12440448cb70a9a 0x12c42ea49b5841a) (w 0x2f2665cca91987 0x90c2eb418d831a 0x1d8451686088487 0x1ca43a585cf1772)))) (q (q (q (w 0x5455487cb1656 0x125c1218cb10472 0x110c2eb851b193e 0x6242e38473192e) (w 0x32c61b6834a8c13 0x18260c48ccb0c11 0x28c407480e11969 0x32a41d584290a36)) (q (w 0x83456284730922 0x20d20c4c1890c12 0x32ca304c84b077a 0x32b463a4a319992) (w 0x27ac2b388c29967 0x230e2148c490a52 0x3126432861d10d1 0xbba65ac61d1085))) (q (q (w 0x11cc2e14cc983c2 0x230e0c488c31462 0x258422189ed0a35 0x230c0c485c308e6) (w 0x8e611c85d692c3 0x2f924f6c2430109 0x1ac06f89ed002e 0x5c13e8aa893db)) (q (w 0x28644e04a318f96 0x28c600a8a309383 0x1614518823913d9 0x11cc64b84430a36) (w 0x214c4e4883e93db 0x210c4e4885697cb 0x2582665cbe50c3a 0x62446185c313da))))) (q (q (q (q (w 0x1fb2461c9610b0e 0xbca4b0c30d064a 0x10a465949ed865e 0xda666c1891967) (w 0x318c33f40b7816e 0x170c64b84430cd2 0x62666688c30312 0x1432461c2cd1089)) (q (w 0x76264bc51102a6 0xcd45004c199832 0x2112206c409081a 0x31143b74a018ee6) (w 0x8ca666c01712ba 0xa161a58347050a 0x14b2667c1730251 0x21ba63ec54d18fa))) (q (q (w 0x146a668c833063e 0x185c42b4cd381ca 0x214c1db886499ab 0x216c2b3884e99af) (w 0x2afe55f885c99b3 0x20aa05dc0bb006d 0x153266dc8550fae 0x335442a4cdd9342)) (q (w 0xcbc1774a039406 0x335a66fc39b19ab 0x32ee33b8cbb0c4e 0x220a657ccaf1151) (w 0x32bc31388a116a2 0x21341db885e995f 0x338e5498c4899c3 0x22ba672c5671141)))) (q (q (q (w 0x1dcc4244ce78ace 0x33ae0458c7299d3 0x2f4a676c5db189d 0x5a5e9c389166a) (w 0x18cc47241c5838a 0x1d0c3d1875899df 0x21c041802099e3 0x2ebc5044021810a)) (q (w 0xeac5de84290042 0x1992010c1890142 0x13ec3a8851302a2 0x159c66685b909f2) (w 0x1d6404380830b36 0x1cb4042802b0df6 0xb02504c76f0e52 0xa443274ccd8112))) (q (q (w 0xb020e2c017038a 0x333433e81c5011a 0x19c6288bd30142 0x127c5048baf00d2) (w 0x2842148bbd0892 0xa41d580210b82 0x2212010c1890896 0x14842a540298ace)) (q (w 0xd5411d875a838b 0x170c221839300d6 0xd5417582229413 0x5c12081fd056a) (w 0x8fc6784bd383ba 0xe4c03583550476 0x28242c28bd298a3 0x110c02585c7041a))))))) (q (q (q (q (q (q (w 0x38462884b10a96 0x2845dc851b01d2 0x62401084290402 0x1cb408c8aa89413) (w 0x8345048085010e 0x8042148c510962 0x38407481890142 0x219a08cc0210a36)) (q (w 0xd442ec4a098bc6 0x16e40e382f517a7 0x31465d7872d0b36 0xbcc4f68221191d) (w 0x31444f589c70b8e 0x271e1c48c008443 0x15445de84b50441 0x11cc28a8ac5088a))) (q (q (w 0x28401084290232 0x91c1ae40218312 0x88667388868233 0x11ce43283bd107d) (w 0x1aa228acb691085 0x32e440c45a98b52 0x86610c829a93db 0x204c42081d50ebd)) (q (w 0x19c25b4c8a71056 0xef44334c51872e 0x4cc0354c8f9082 0x32e62a5854d0962) (w 0x1cb43a186270e8d 0x62445e8341177a 0xd541cb8c64917b 0x27ac2148cb90476)))) (q (q (q (w 0x9042c2801698cb 0x31ac1af8ccd86aa 0x83462984290a52 0x62445e8c650682) (w 0x27b42dc45298402 0xe5c62dc9eb18b6 0x32e42e0823b06aa 0x841008429197e)) (q (w 0x31962948189117a 0x32fe010842918b5 0x5c673c1fd0535 0xebc15f8cf18b0a) (w 0x83445e820106a2 0x31941a085510266 0x32a403480210312 0x8046668529197e))) (q (q (w 0x31941a0820d117a 0x189c40943af8312 0x16e40ea8cbf9022 0x10a464089eb1492) (w 0x67c03f4ccd8042 0xf044638a8f0dce 0x33ce3ca8865063e 0x219c2fd83c10ed9)) (q (w 0xa3467986270f32 0x1924678476d9492 0x3334338800f06a2 0xd042a8820d075e) (w 0x22f40c4820118ca 0x267c394400f8a52 0x6221d7c73f0e5a 0x1542294c00f1946))))) (q (q (q (q (w 0x63464948bd97a6 0x91403581630eb6 0x152408c835d047e 0x15241ab418d917a) (w 0x3c0c482010baa 0x26d4649499f8a52 0x1ac1c68163075e 0x15241ae823f048a)) (q (w 0x22f42588bcd117a 0x152408c438d8852 0x11c41c64119975e 0x14a408c80210b8e) (w 0x267c1008189001e 0x32a425888bc8043 0x624007899f0042 0x22f4258818c8043))) (q (q (w 0x8042948021133e 0x1aa007c00f0312 0x2102010c2370a9e 0x46631388671276) (w 0x62662b8c5d08e6 0x193a0c6c5c118b5 0xad4327438d89aa 0x171c2c28019190e)) (q (w 0x6340078423041a 0x3c21185d50852 0xd542a78392831b 0x161400c82b50042) (w 0x62010c2010b8e 0xd5411b8267071a 0x8421e806b0726 0x8340998201031a)))) (q (q (q (w 0x8600784230aa2 0x620c6c1cf0b71 0x30241d7c2370b0a 0x171c0f2843d00d6) (w 0x86413b4471803e 0x197c2894219846e 0x16d416f8c8d0a53 0x32bc4f58a490b72)) (q (w 0x315c2a7c67d01f6 0x6410c806b0882 0x80421484710b0a 0xebc03542198c92) (w 0x22a42b38592875f 0x3ec35781911916 0x11042e3867d0aea 0xd5421483af087a))) (q (q (w 0x804214821918ae 0x6262ba81888403 0x10f4220854f0b8d 0x10a462b81890716) (w 0x6241c4867c8313 0x21aa0c4c1330402 0x82100c845077a 0x175410685510312)) (q (w 0x32ca010c00f0846 0x8400784230baa 0x84628806a8043 0x3c21185510266) (w 0x19dc31384728313 0xebe33880208433 0x21041de802f1905 0x22ec10c882b10ce)))))) (q (q (q (q (q (w 0x1a7458f82e2805f 0x2e3c3f381cf058a 0x20cc43785b91092 0x1f943d488ab111a) (w 0x27ac2ba88bb005e 0x229c56f88b4805f 0xd7c1c7802f0433 0x127c21e8441075e)) (q (w 0x175420984290312 0x3c21180210142 0x19c42208bc48043 0x20940ea880c805f) (w 0x101c10e829a8313 0x1754660421d8566 0x10a400780210846 0x8344958670875f))) (q (q (w 0x7401083af0aa2 0x2152010c00f0846 0x1674454420d8bc6 0x108c010854a875f) (w 0xa3c204400f801e 0x159c41d402186aa 0x16142c380188827 0x20fc47b8a8e8847)) (q (w 0xaf41c5827688e3 0xe2c11f88f303ca 0xec01b852c83cb 0x168e2d185be8a9f) (w 0xd1c45eca23157d 0xddc417492b9766 0x4e42a9499f90d6 0xa5c12549b58032)))) (q (q (q (w 0x62511c35706b6 0x7b40de44938926 0x72e0e58adf8592 0x2c7e46386e7055d) (w 0x282a5e2c37d0cc9 0x545734c5198c2 0x30361988c0c98b7 0x2a7e28f8a9f0a2d)) (q (w 0x152c099848d00d5 0x115c2134c5d8a9a 0x1d0c313872c98c3 0x320e2b3887098cb) (w 0x80445a4c8790fa 0x322e29085168403 0x19dc28a861d08e5 0x15442e9835a8a2b))) (q (q (w 0x20d2651c38b1927 0xd12654c807062e 0x147a657c36d058e 0xc3441d4cb381d2) (w 0xc3441c4cc1904a 0x14d445f4ccd9046 0x33c6070851e917f 0x1fa25d8cbb110a5)) (q (w 0xea67ac3290656 0x31644144cf788ae 0x18c45374c599022 0x30fc1bf83cf14df) (w 0x1e643ea8b691082 0x27ac5ab85f91136 0x2da6409882b0646 0x1b94344823515bd))))) (q (q (q (q (w 0x287c55786a10d3a 0x2b7e55a84310ace 0x2da44f5862718b1 0xb2419c4b69991a) (w 0x1e543e88a8f018a 0x30fe316862f0afe 0x3166067837505d1 0x30fc33b83c10f9e)) (q (w 0x21943ca87d10c5a 0x19c405f8bbe8f9f 0x7543e74bbf8a3e 0x252c41488110646) (w 0x17940078bbf1106 0x75419185df0bce 0x189c408882916ae 0xfb22f2cb6913d6))) (q (q (w 0x231c350802306ea 0x2ed42fd872b0e62 0x2ea416581ee8f9f 0x231c39585fb00a6) (w 0xf043e74c3f8646 0x12ac55a8631187e 0xc8c2dc843116ae 0x1a0c17247cf83aa)) (q (w 0x1cc435080cf162e 0x1a0e19185fb0e56 0x1a0c52f8a0510a9 0x10c43e788670cf2) (w 0x16e45df84ab110a 0x75419185df001e 0x226c415881316ae 0x19742f287d50f32)))) (q (q (q (w 0x17964f5863b16d2 0x5544ad857f0d95 0x25544b9825f0952 0x1e543e889910f46) (w 0x4cc49080a0940b 0x252c1d88cd7122a 0x297e2bf80c4922b 0x246c3ca87d10bce)) (q (w 0x15fc3544b698c5e 0x1f443cd84310d12 0x9c5b4891b0f2a 0x3c51e4b698c5e) (w 0x30fe5f08643177f 0x220c41f830f16d1 0x27ac4a58865122a 0x281650288a1187e))) (q (q (w 0x1b2c53883c10701 0x1bc44ad86770c5a 0x12a40aa8b698d1e 0x1e8c4aa897303a6) (w 0x1e543e882d71322 0x228448a867699f3 0x189c4088a0519f2 0x312502c5e50b8e)) (q (w 0x7c4187830102f2 0x10e42fb85b499f3 0x7b422985be99f7 0x33e44204cfd8016) (w 0x1e643ea86751236 0x33e644286331602 0x7340f686ed1645 0x246c2bf8a5f00f6)))))))) (q (q (q (q (q (q (q (w 0x1f5431d8cf90cea 0x22143198b010f32 0x33e618b88409647 0x3bc2964b239646) (w 0x7c42df8301089a 0x19d4409852f1082 0x204c5918cf90aea 0x2ed43b84b239152)) (q (w 0x1c2467e80c519f3 0x15f433a86330d52 0x30fc44283290afe 0x117c591894b10ce) (w 0x1f542f289eb0b8e 0x2814409889b0f32 0x2c8e5ef80b4818b 0x27645798bbb0cc9))) (q (q (w 0x50a61fc9570ace 0x67c2ca414384d2 0x33fe47184eb0ada 0x26be21489af001d) (w 0x231427580230b2d 0x340602c88e30e32 0x34045e3c56b178d 0x1f5422f8b0113b2)) (q (w 0x226c31986310f32 0x28442a4d039152 0x2f8443386431526 0x204c0628d031296) (w 0x171c31d85e5140a 0x17963848cfc818b 0x12ea502c37f17b9 0xc8c55b4bdd8922)))) (q (q (q (w 0x4c3444ab78f6a 0x10c43838cfd1506 0x16e4471895b0d3a 0x33ec58081d5140a) (w 0xc42df47078b36 0x2d8c5ff4be18066 0x2fb43324b638bee 0x8fc0354bed86f6)) (q (w 0x84c0f887b89a07 0x16d2682c0970126 0x1f8c17a4d07895a 0x23cc1ab823f03c6) (w 0xec465e839306aa 0x15b41bd8664997b 0x15fc46288e31a13 0x159c2cc4d0b8afa))) (q (q (w 0x26404a87c91a1b 0x297c2f286a89a1f 0x166c5f0857d0afe 0x344622f85e58c66) (w 0x13ac332814d0b31 0x231c47187150ada 0x117c2be857f118a 0x2d8c319859b17c2)) (q (w 0x211a687cd0f1602 0x74c12e820f03e2 0x1f8444585e50ee2 0x179622f863b1a1e) (w 0x534687c4eb0b31 0x2b5c3328d138e2a 0x15f42bf8567118e 0x166c5f0845f1a2b))))) (q (q (q (q (w 0x2546864d1796c6 0x18cc5808d170132 0xc5c196883b108e 0x171c31d85e50652) (w 0x201618988048bcb 0x3454471871516b5 0x17e446288c71a16 0x159c5b189570c66)) (q (w 0x203440c857d0afe 0x18ec2f287750f62 0x2a3a2f2c5c708be 0x1e543e888c71a26) (w 0x14340a8897696b7 0x34360e685b30a26 0x343455a8317107d 0x19942fb85f916b6))) (q (q (w 0x33944ab857d0afe 0x1e5440888831142 0x117c31d85e50fa2 0x2bc08245e58b8e) (w 0x30c287858d0cb6 0x231c27d86930086 0x10c42be857f03de 0x74c12e8903042a)) (q (w 0x344402980570ee2 0x18cc2cd8be108be 0x252c5a287c0815f 0x17f40578095012e) (w 0x19d410383ee815f 0x67c21d84150b7e 0x17ec4718bff11fa 0x15f4462870f0dfe)))) (q (q (q (w 0x15fc319859b17c2 0x16642518bfe84bb 0x19c237fc1a117ee 0x29bc4128b45874a) (w 0x15fc3e4859b17c2 0x30125adc055093e 0xedc4278d118d4a 0x2d6c12e4d138762)) (q (w 0x117c31d8d1319f2 0x17f432e85750b92 0x252c430425d8f92 0x2be057825d16b7) (w 0xca418b894b106d 0x2dc2057c0af04bb 0x231c47186e7055a 0x201a689c633118a))) (q (q (w 0x345e1d883b71a22 0x31441ad813915d9 0x8fc1cb8bcb00c2 0x2ac268cc5fd180a) (w 0x15400386ff01a2 0x1acc6898a5f14e6 0x297e2bf857d118a 0x297c5c48bb50b6d)) (q (w 0x345c31988050b36 0x201c002894b1012 0x1dd43d8880d1a32 0x2be2ba863b015e) (w 0x1a545418a4d11c5 0x84c2c680430d26 0x2dc41f78327039a 0x253414f8ab50516)))))) (q (q (q (q (q (w 0x344466b429f8afe 0x74c55a48058762 0xf8c402829f129a 0x1e543e885750b92) (w 0x252c432429f8afe 0x220c12e829f100b 0x18ec2f280af1022 0x2be06285c708be)) (q (w 0x20c212ecb631645 0x97414fccbd0f9e 0x2f842e486310cee 0x17961f186330b36) (w 0x297e1aa81331a05 0x2dc61c98ab186ae 0x19dc2f28b01053d 0xf8c2cd8be10b92))) (q (q (w 0xe6c52f88d0853f 0x193c14785d88bcb 0x124427882c18582 0x18ec14f80690bfe) (w 0x33fa14fc3e30cfa 0xf0446288c70e2a 0x1d245b186310cee 0x18cc532829f1116)) (q (w 0x171c22f863b17c2 0xa7e2cd80af018a 0x193e5b18707187d 0x166c5f0863110da) (w 0x297e2b88ae48e0f 0x2f843274ae594e2 0x179455d464f8b36 0x7946024d038762)))) (q (q (q (w 0x20c463689b10bbe 0xec4062864f1a06 0xa7c38386310cee 0x7962e3845f015e) (w 0x79461cc0671871 0xe2c50541e5818a 0x161c4ae8d0318da 0xec422f864f0b0a)) (q (w 0x1c1c0f28c390cee 0x3142e3845f0c62 0x29c20f2c29f015e 0x29c433b429f95de) (w 0x18c4680464f8c62 0x276458087078c66 0x7943c6888b16c6 0x2bc2e3845f0c76))) (q (q (w 0x34020f2c0af14ca 0x255c31986310bf2 0x203440c89d916c6 0x18ec0f287750f62) (w 0x79605785c708be 0x58655886a502c1 0x12ea505cb45103e 0x282c681c49109e2)) (q (w 0x172431d8a930f9e 0xec42cd85fd0cba 0x129c2da47cf8cee 0x231c38a84eb0872) (w 0x282e2c985910046 0x344652082e91041 0x344460dc6791835 0x74c13189030a16))))) (q (q (q (q (w 0x15a45a28d010ee2 0x17f431d8a0b0aca 0x340a688c6310b36 0x29943e74d178bfa) (w 0x34423e7c59b17c2 0x29942cd863317c2 0x1f3e68b845f0f9e 0x213c33b83b102c1)) (q (w 0x345c3e78b5b1526 0xdd42558a968f9f 0xca4170831b1206 0x1f3a18dc59b16ae) (w 0x19c23e7c5fd001e 0x93c403806b0732 0x15a45a28d010b9e 0x18c43198a0b0aca))) (q (q (w 0x2d6e3d887750b36 0x2032576c01515d9 0x117c31d87cf16b6 0x7942fe800f1a2e) (w 0x79605780c50b8e 0x17dc2fc828d1a01 0x27644ab8677024a 0x1f4422f863b19ca)) (q (w 0x1f3e45088830f2a 0x24542e7816110a5 0x3c68b86770762 0x2bc0f287cf0bfa) (w 0x28f4057c0c50b8e 0x31ba0f2c00f0b8e 0x2f44678851f196e 0x25c1f747cf8a9a)))) (q (q (q (w 0x18cc6854b5b812a 0x34465b1874918df 0x124427884430975 0x1f8c28d4d198bfe) (w 0x14bc0f286010a9a 0x3140578d190aea 0x1d2468041e58b8e 0x15b42b586310c66)) (q (w 0x1ef43f78d1b9336 0xa7c4254d1d9526 0x2d8c5808d1d0f82 0x19dc1d88cbd16e2) (w 0x22fc2cd8be10c62 0x2c0467f4cbd88be 0x1ddc0694cff96c6 0xd7c02982a30e42))) (q (q (w 0x12ac1658ab10bf6 0x27b45ab89030636 0x1c5467f885b1062 0x231446386b30e1e) (w 0xec42cd85c90782 0x2bf4680431b8cee 0x20844368a1f16ee 0x18cc55b8be10636)) (q (w 0x32f42e78a410c62 0xc6e2cd850308be 0x1d243bbca1f11c9 0x18cc25f8b630782) (w 0x290440189ed8c62 0x202468d87e9117e 0xc6c3ba87b11032 0x2764680431b88be))))))) (q (q (q (q (q (q (w 0x1fa65808b630c62 0xec42f28abb14ca 0x166c5f086330cee 0x1796007831b08be) (w 0x3464520c38b1561 0x32f6021821496ef 0x18cc2cd8be10fd1 0x19dc1d88b7718da)) (q (w 0x346418d845f156e 0x79400785e50c76 0x171c06280af1a32 0x32cc03545e58c76) (w 0x18cc3188d01049e 0x1dd422f89d916c6 0xec45bb47758f62 0x173c40387e98cee))) (q (q (w 0xc6c2f288190eea 0x2bc68c81e5001e 0x179631d85c7018a 0x19dc1d88b7117c9) (w 0xddc52182e88eeb 0x75419187e910ca 0x1dd42e7882910a6 0x3c2f288111142)) (q (w 0x171c06280af1a32 0x3a463345e583ca 0x4cc65147759966 0x207c5ab88069487) (w 0x290c4d7831a956f 0x173c2ef859b156e 0x219218dc5c70eea 0x20a442988cd1486)))) (q (q (q (w 0x1dd42e7831b1142 0x7942f285df13ce 0x3140578d190c76 0x17f45df41e58b8e) (w 0x171c06280af03ca 0x31624c8c60815f 0x2d941ad813915cd 0x152c3a58497048e)) (q (w 0x7961c988ef17a2 0xd1a18dc91310b1 0x23140ba83490372 0x2c0435088e30dca) (w 0x1f743d0891b0c66 0x15bc1b383b70b92 0x79442c831b0ae2 0x5d645988890aea))) (q (q (w 0x6e65d7813b0e95 0x5d60078d0302e9 0x1244278867d0581 0x7964ca8b7100d2) (w 0x5d40f28a9310b1 0x13720bac81710d6 0x316a0f2c4ef08b2 0x184160c3d707b2)) (q (w 0x91403080188637 0xd5424881b90272 0xe2418d8b7111a2 0x231457788e28373) (w 0x15f42bf831b8c66 0x33ec3ee87a10693 0x5d458081b910b2 0x22cc44485c70b36))))) (q (q (q (q (w 0x1376057889f102e 0x1f743d0829f0ced 0x18c4580859b19f6 0x5d40dc885909ba) (w 0x227c40b85c71112 0x263a0bac0af1166 0x238c38c88c509d6 0x28f40ba41b980b2)) (q (w 0x21120bac00f0b8e 0x2c8a26ec86b0f66 0x13722f2c4bf077e 0x75445984dd933e) (w 0x2c242f2467d905e 0x20bc3ee87a110d6 0x23cc248838a8f67 0xb04477874b175e))) (q (q (w 0x216406281e50f66 0x173c67d8b010afa 0x3c2cd88170aea 0x17923d9c8891166) (w 0x1f743d08cfb0c62 0x2c0444488b30b36 0x16522f2c86b1612 0x1c6446284eb0046)) (q (w 0x18c402c88e30c66 0x91400a4595943e 0x23bc488835d0b0e 0x3143a5898f8276) (w 0x33ec58085948e97 0x18ec44487b30ace 0x1f743d085c708be 0x22cc44f859b102e)))) (q (q (q (w 0x16560578175105e 0x1d2a26ec4dd105d 0x13741c582c111e6 0x15d42e7885903ca) (w 0x79668c88b3001e 0x2bc0ba867d102d 0x16540f287e88583 0x5d440b882f03aa)) (q (w 0x79616085c7015e 0x5d40f285cf10b1 0x189c4534175815e 0xb064d8882e83cb) (w 0x5d6057817518a9 0x211410081f11721 0x20bc40b886b113e 0x171c0078d17168a))) (q (q (w 0x5d44a580af02ea 0x5d6057889f03ca 0x22ca26ec3931925 0x1374521882f0bca) (w 0x165644f88170266 0x17fc2ca87750581 0x205c44f85c713ce 0x315405781750bbe)) (q (w 0x2c0418d42c1815e 0x22242be857f19f6 0x22cc2cd87dd0f42 0x1dd42e7431b90b2) (w 0xc6e42c88170636 0x279c18d8cc510b1 0xb040ba889f0b8e 0xb060578c55015e)))))) (q (q (q (q (q (w 0x5d42fe80af18a9 0x78413b40af8582 0x5d61c882bb047e 0x71c0ed88ff0e81) (w 0x11b2160c2771796 0x5a18dc041094e 0x29fc035459596ca 0x19f60338c3a8bcb)) (q (w 0x12640308b651369 0x1dd62b3876e8e97 0x2d8c3d9ca1f19dd 0x1d643f4c57d0afe) (w 0x23bc39f802b0df6 0x30140ba824f0e96 0x15d46028a9b0aea 0x4e424b8594933f))) (q (q (w 0x23bc2a6854b0e5a 0x15d43a580af133e 0x267e2488bae8b2b 0x228443e89f31115) (w 0x16543008c04936b 0x12643bd45958aea 0x290e020846c8ef7 0x144c2fd80cd0635)) (q (w 0x2a0c509872f0d26 0x73c27d84f90d12 0x166c21b88ff0a1a 0x228443e888b1062) (w 0x8f413b431b8f4a 0x20c13241db83b6 0x4dc11c8a1684cb 0x19454d82650a9a)))) (q (q (q (w 0x4de2ca857517a2 0x1e043de87b310a5 0x1de46774239903e 0x26dc1b888290f6a) (w 0x17dc2be857f0472 0x4f2132c6650cc2 0x2f440328069196e 0x2e428f413d8a9a)) (q (w 0x27d209ec54d027a 0x5445dd472f8932 0x10dc68885130ef3 0x213c3c087bd10a6) (w 0x33ba3c0c5f7109a 0x285e396802b0df6 0x199253fc1dd1899 0x336442989f30f02))) (q (q (w 0x1a823c0c84d109e 0x1841214a9b992e 0x285c53f8af90487 0x19841af82630bee) (w 0x285e60b8aef0cca 0x5f4248839b0d5d 0x15342a58861030e 0x1e343e482431a22)) (q (w 0x285c2b387751106 0x305c2ba857d0afe 0x285e2e082d70f02 0x15342a581311555) (w 0x15d40578a170263 0x99250bc1370b2a 0x996332866104c6 0x231c53fcafd12b5))))) (q (q (q (q (w 0x1e343e488250c66 0x2bbc2b3856b1106 0x1dd412181670afa 0x285c1328cd90262) (w 0x165409b8c170aea 0x12443f1851e8263 0x2b52132c54d0a96 0xd341a2869f028e)) (q (w 0x1b440d886750c66 0x2a5a50bc65909f6 0x15fc50b8a4f192e 0x172431d85390afa) (w 0x10dc42d87e10f4a 0x166c47f89b504c2 0x285e445887d1142 0x2a0c256872b0bf5))) (q (q (w 0xb1c0e7831b0cb6 0x98450b82d71557 0x216c2cd88ff136a 0x1e94450887d1116) (w 0x81431d82650262 0x17242ba80af0b82 0x4c609b800f0b2a 0x220c3c687c919dd)) (q (w 0x15f42bf85670ad6 0x1e04331866106de 0x2dbc66c4137942e 0x50409b89b50cc2) (w 0x285e562851e826f 0x4dc2a6854b02b6 0x15d405785c1040a 0x4c44f385df0b2a)))) (q (q (q (w 0x10dc16f85128263 0x21dc442882b11fe 0x313209bc9550cca 0x189c442459583c2) (w 0x14a256ac883156f 0x199468884370ef2 0x1f543cc889b10ee 0xb5c4c0856712ae)) (q (w 0x14a656a8cfb067a 0x14a409bc567026d 0x2bc2e08c8d15aa 0x33ba294c13113d6) (w 0x1f543cc889b0bf2 0x15fc577898112ae 0x33ec16b87810afa 0x2b5409b89eb15aa))) (q (q (w 0x17042948c8d13d6 0x1d4a09bc131015e 0x2d8c48d8d1302f2 0x226c64788670ff2) (w 0x1742294c7d50f32 0x8b429485e312a2 0x337c05f80e7060a 0x7841f98bad04ee)) (q (w 0x93c2ba82050722 0x15fc3bb427780d2 0x1fa441547538afa 0x93c3ea87991136) (w 0x1e5457b88748eef 0x1de6313862d0fa2 0x18ec15d82770eed 0x1d2429442778ef2))))))))) (q (q (q (q (q (q (q (q (w 0x88c182832f10ce 0x147c05f80e70096 0x1d4a3c0c20503ba 0x7f43c0882b15fa) (w 0x1ac2448017056a 0x317409981390e86 0x9dc2a688ef0a96 0x1e6444d8b630c66)) (q (w 0x15d431d87790faa 0x21545b1834884ef 0xd263ea87991136 0x14a2127c24f0ef2) (w 0x2bfc1a4452997de 0x9dc2e0877910aa 0x14a213bc9af0b82 0x2fc073832f0ef2))) (q (q (w 0x81412783f3175a 0x1de43bb424f80d2 0x97c0e3863b049e 0x93e2ef86630b6e) (w 0x93c30884b30a95 0x27ac2ba85c104ee 0x9de1c88cc8849f 0x4dc098824f015d)) (q (w 0x5d209bc131191a 0x33c4bb41758c02 0x2372127c5130a1a 0x1de44534349886e) (w 0x170409b88b30262 0x321c5054131815e 0xec433e8b70826f 0x4c405781750cee)))) (q (q (q (w 0x244c67d8c3e8a53 0x21c43e28789190e 0x4c405785c1109a 0x18462cd852905ae) (w 0x253c2fc825d187d 0x1d4e33b8b630b36 0x213c3bbcaff053d 0x2f8433b8a650ea6)) (q (w 0x18443188b630c66 0x14a416b81310b36 0x339454286648c23 0x2bfc33b828d0796) (w 0x1e5443a888310a6 0x2bc2e086110fa2 0x17ea308c5290262 0x19dc582870f14d2))) (q (q (w 0x166c31888ff04c2 0x21f444589b510b6 0x18443d287e11142 0x2bc2e0863b0a52) (w 0x1442308c5c90262 0x256c541865b05ba 0x21c23a9ca05039e 0x1d4c61f4137826e)) (q (w 0x23fc4a7826104ba 0x18c45b1859b086e 0x2bf405a47798cee 0x3ec412886113b2) (w 0x19dc53281370ef2 0x2d8c3198be10c62 0x4de2cd85c10c76 0x1cac3988a831535))))) (q (q (q (q (w 0x73c18d84ad0bf6 0x20c421b88ff03ae 0x1f8443e888b136a 0x18ec2cd81370f4a) (w 0x4de2e485c1040a 0xc6e4c386550865 0x18d426784c513a5 0xa3418d895b0e6a)) (q (w 0x20a457e8a050cee 0x1f4443a88831142 0x2bfc502864e8637 0x2134438882316c6) (w 0x207a219c7890f8a 0x19dc2fc875315ca 0x2d8c4a78b2717c2 0x166c318843711fe))) (q (q (w 0xb9c0e782848c9f 0x29c436e81530292 0x26dc57f8677160a 0x2094163836d16c6) (w 0x193c3c687c9109e 0x5262e484330c62 0x20c447f82611555 0x21f444589b510b6)) (q (w 0xc6c2cd81490f4a 0x184418d81370b92 0x2bc2e082050c76 0x108209bc5c90262) (w 0x13740074149889e 0x179403583531966 0x71428b431b96e2 0xc6c2ff8491001e)))) (q (q (q (w 0x1e2438341c582ea 0x2d8c57e8a1f0f8a 0x4c431d81c51046 0x170443e8875026e) (w 0x15ac57941c5815e 0x18c433b8aef053e 0x21d43e2878915fe 0x21f40e285c1109a)) (q (w 0x71609880af0b82 0x3c5628b4313cd 0x12645a1872e853f 0x20da1a9c73f0637) (w 0x2b8c46383cf0782 0xd44323840c8867 0x12442a884bb0bb2 0x10cc15f8a410bfe))) (q (q (w 0x2f84318835315fa 0x299451b828d0b36 0xd4e33b83b1131e 0x12645e886fd0845) (w 0x28dc4c783530e5a 0x170414f86770762 0x14a40e28131015e 0x28dc4c78758838b)) (q (w 0x71418d86770762 0x60c35741c58262 0x279c24887cf0736 0x309c28f80e9193e) (w 0x8e41e78834853f 0x2d8c3bb881f15fa 0x166c5f08a650cee 0x26bc14f8abb0c62)))))) (q (q (q (q (q (w 0x1e7c33b83b10b36 0x4c409b80af17ca 0x97c3314137838a 0x21020e2c5f90b6e) (w 0x71457188c7079e 0x18cc3ea879910ee 0x27ac33b86310c4e 0x12142e84239991a)) (q (w 0x73c35d870d0462 0x10ac571862f0c5a 0x1e8c0e2897316d2 0x178c2db89d9130e) (w 0x1f443ca88751136 0xcf44f585390472 0x4c405785c1191a 0x189c43b4239826e))) (q (q (w 0xd4e0a7807e853f 0x189c5d883c71081 0x4c409b82390cee 0x2dbc1b88b68881b) (w 0x178c4c381c512e6 0x1e5443a889b10a6 0x8e44f5840d0fa2 0x2bc2e08131026e)) (q (w 0x1dba098c137191a 0x8fc0ed82c11796 0x1d2c60283970576 0x12ac2fd41378bfa) (w 0x268c51a41db8b72 0xb1c2a681231542 0x12445a288230cea 0x17f431d884d0a96)))) (q (q (q (w 0x8e62ba859b026e 0x73c236810301a1 0x2b2402a84e517ee 0x143428985fb09f6) (w 0x2f8421b88ff129e 0x98453981038b36 0xaee2cd88ff129e 0x268c550867910c1)) (q (w 0x48c4278825058e 0x1ccc08142c18a9a 0x1a444628a730d6e 0x253c59382610d3e) (w 0x15fc160843711fe 0x18ec33a84d10c66 0x4dc5f085c90cba 0x17f45a282390b36))) (q (q (w 0x40e2ba854b0922 0x124424b8cb70f95 0x9e45e8854d0a96 0x15d42e48675129a) (w 0x17f431d87950fa2 0x1152081c1030afe 0x147c2488531168a 0x40c2a6854b0a2e)) (q (w 0x17f400785750bfa 0xc7c1f541038b82 0x40c057413786c2 0x1a1c2dc41038262) (w 0x2e3c05a42398cb6 0x2994427884b14d2 0x23fc15a826118fe 0x2d64268b2b129e))))) (q (q (q (q (w 0x1acc38782bb1071 0x18ec05a89c9160a 0x29942cd8be10cba 0x13cc33b86330c62) (w 0x214c5498804816b 0x584352867c856b 0x31fa160c6770762 0xaec670840d857e)) (q (w 0x59c46286b30e1e 0x197431d80b509e6 0x18c433b859b17c2 0x1724030863314ca) (w 0x306c43040618bfa 0x17f4030884f1526 0x1862e082c11872 0x58c5ee826b00d5))) (q (q (w 0x19c4334851f0c8e 0x1862fe800f00c2 0x2bc03082c10569 0x2f72030c1030262) (w 0x3c5a283a70c8e 0x1a5452140b58bfa 0x33411c810389ca 0x10dc289882b0692)) (q (w 0x2fc32c8b970c4e 0x2c9c289850d038e 0x2adc5f0843711fe 0x159454b426b853e) (w 0x253c130826b0ad2 0x19743ea888511fe 0x81431d829f0c4e 0x2840f4426b8b82)))) (q (q (q (w 0x2b1432185170a3e 0x15342a583dd0266 0x18447789eb04d6 0x7a609880af0b82) (w 0xd2439885690d41 0x137c206426b8bf6 0x8c1e0859710ca 0x1f2a15ac569151e)) (q (w 0x31742448c6519ce 0xe5c5e68351069e 0x4e432186490ce2 0x7a42a6854b07ba) (w 0x2bc098806111de 0xd7c4fb884083d3 0xf7409186430ce2 0x7a409888550a9a))) (q (q (w 0x196a15dc62700c2 0xb1c0e7834912f2 0xd7c4fb883e8583 0xf7409186430ce2) (w 0x7a415d88530a9a 0xa7c43a41e98262 0x29a4135882a853f 0x253c2ef82610142)) (q (w 0x2f843ea888511fe 0x15d414f865d0c4e 0x20a415a834884d7 0x179c48a862f0c5a) (w 0x25d44a786770bbe 0x1f443ca889b1106 0x15d431d829f04d6 0x2b3c5ff426b93d6))))))) (q (q (q (q (q (q (w 0xf041df876d118a 0x1c8416586770c62 0x20ac18f8be70e9a 0x29943138be110ce) (w 0xefc3168cf2856b 0x20a443287e70cee 0xa7c53282b51136 0xd7c5e680bf093e)) (q (w 0x3c05086710a3e 0x9ac4a58ba50c86 0x19742e082050c76 0x32ea135c57513d6) (w 0x7a42ba826b1296 0x31540308131015e 0x3c645406180c2 0x88a057cba50c86))) (q (q (w 0x196a098c32f03c2 0x30b428f41e98a12 0x19a449089e302ba 0xa5c1ab426b97e2) (w 0x22dc5108660852f 0x4cc4f38242853f 0x91c479835b030e 0xad64778bd10e8e)) (q (w 0x8c42e886290909 0x18ac0d889ba8577 0x12042e885b70ad6 0x228c2cd87e50a96) (w 0x21bc1bc88ab067a 0x22dc510866302aa 0x18415a8061053e 0x1704674881a853f)))) (q (q (q (w 0xed4094440d90de 0xb4c0d883450696 0x1d4c0ec4423800e 0x81421b88ff0846) (w 0x1b5420685c710fe 0x2f7c4ad869d0d86 0x1ea43f28539111a 0x17dc1b388a30b36)) (q (w 0x21bc42e8bd50bf2 0x1f3a206c061116e 0x152c2488433801e 0x233c570828489bb) (w 0x334455382c705c6 0x1ad437484dd1066 0x256c34e88e30d76 0x140c2a6812315de))) (q (q (w 0x28842fb85f9081a 0xd9c5ea89730bbe 0x22d43f2829f10ba 0xa7e03088b710de) (w 0x23bc3a38b790485 0xd7c4b988ab17a2 0x9d460244f3916e 0xd7c4b988ab09e6)) (q (w 0x177c21944f3916e 0xeb420683a90cc6 0xd7c4b988ab09e6 0xa7e03088b7053e) (w 0x8ee11d81df1811 0x256c3828cfd0d01 0x10c43148c590b36 0x170440d8c8103aa))))) (q (q (q (q (w 0xea65578c2f10fe 0xeb605086431749 0x166c3d487e50751 0x22ac4ba88330fce) (w 0xb9416586888753 0x754218850b162e 0x20cc3d4881b1902 0x1a042408148881b)) (q (w 0x2a0c28880c70a96 0x21fc21b88ff039e 0x256c34e840d0b82 0x22344ba83a90ad2) (w 0x1f9c2cd87a90fca 0x19c20a4c8331156 0xa7c219c66d0c86 0x14261da88d489e7))) (q (q (w 0x21fc11c8103049d 0x17045b9874f039e 0x2abc3bf895f1502 0x33446528361058e) (w 0x21bc3d487e51066 0x343a081c88d10ba 0x238c46387170332 0x14241f6423992b6)) (q (w 0x8e40cf83650b32 0x206c194862b0c52 0x1f9431d845f0b82 0x52443742398f52) (w 0x267c45a839519a2 0xe5c59d88ef0e8e 0x5265e686070732 0x12243248ce71551)))) (q (q (q (w 0xd441a781390b8e 0x153454f854b07ba 0x2f34303800f072a 0x2cec03088ef0e8e) (w 0xa7c2798399072e 0xa7c03088a30292 0xb4c340414989e6 0x10c4282865b05aa)) (q (w 0xfb41da88c485a7 0x34421081a108a2 0x144432d82d50ea2 0xb4c2dc81cd1506) (w 0x29cc4ad869d0d6a 0x8bc31582390ad2 0x1f942e0881b0652 0x8be446859b0f52))) (q (q (w 0x2fc28886591255 0x153429b81230e36 0x10dc47f81c718fa 0x8bc2e3887f084a) (w 0xd7c43788b5111a 0x2d445582d710ba 0x191c25d8481093e 0x524303800f0cd2)) (q (w 0xe9403088a30b36 0xfb211cc4f3053e 0x200419581a1157e 0x3c11c851f01ce) (w 0x21bc45a83a50c0e 0xa7c279814906be 0x1594160423980c2 0x1ea43f2888d0206)))))) (q (q (q (q (q (w 0x20cc4af85c110fe 0x2ea428f885d10de 0xb8c40d80bf135e 0x20cc66882c7154e) (w 0x21741af88b50472 0x228c2cd84f30292 0x27c43f410380c2 0x52646b82ee813f)) (q (w 0x2554254856d16f5 0x198c2db825f18ae 0xe2415a8a211156 0x228c2cd87e505ae) (w 0x18445b810307c6 0x75456f4239867a 0x21fc2e0881b1666 0x1ea43f28afd0692))) (q (q (w 0x25542cd8cfb1066 0x1d1c2ff899e853f 0x23bc15a8bd10716 0x174431589ba856b) (w 0x10d42db81cf143e 0xcf42cd87e518ae 0x22dc45587e71442 0x17042a5848110fe)) (q (w 0x8e441982b517e6 0x18408188a30b36 0x2a0c4c186808473 0x249c2678452856b) (w 0x10c415a81ed83da 0x206c22f8d0d0b72 0x1c1433087a90b8e 0x33ec3f2836f12b6)))) (q (q (q (w 0x223457788a30b36 0x1704197809e8583 0x1994419835f0582 0x166c4468567136e) (w 0x217445b81031146 0x2ee204fc0610472 0x279c26e42d38a6a 0x106419f865a85ab)) (q (w 0x1c0412b843b0ba2 0x198c330856b0d3a 0x1f9451088ab18ae 0x3a416a88b715de) (w 0x117c4d78b010a3e 0x166c2e3881b0b9e 0x8e442e88b71146 0x95e030809f0a06))) (q (q (w 0x3a44d282d51155 0x22dc081832f0a3e 0x95c4d7809f0472 0x95e03088a30b36) (w 0x177c510813d04c9 0x26bc12b883316de 0x22dc11c885d013e 0x27e03088a30b36)) (q (w 0x19bc20881a71241 0x252c04f413d8cf2 0x1314275409f8206 0x1644081c8e30e2e) (w 0x223467d8567171e 0x8e62ba859b0fca 0x15ac2b681030b2d 0x1462081c99b0342))))) (q (q (q (q (w 0xddc0ea82e9017e 0x200445f85351066 0x26bc58082390206 0x1f9431d886f0652) (w 0x15d4451859b116a 0x18440d88b7013e 0x2aa2081c5c708be 0x10141ab83d70b0a)) (q (w 0x90c3a342398712 0x4ec4f382578e5e 0xe2420282390266 0x20cc191829e8473) (w 0x159c4aa88ab0472 0x18445188b5111a 0x28f211cc33d013e 0x228c2cd8265935e))) (q (q (w 0x206c45b81030472 0x1992081c5c700c2 0x217444685670582 0x166c2e3810304ca) (w 0x40e03088b71146 0x1ad411cc4fb01a1 0x2d3434e8c470a26 0x2e3c21b89531336)) (q (w 0x22dc3f2888d0ace 0x22dc2cd89871916 0x1704437857510fe 0x40c451859b135e) (w 0x1d1a14fc061013e 0x3a412b42c18e5e 0x95e28f8cf10b0e 0x20ca16ac0ab01a5)))) (q (q (q (w 0xd7c05f82df186a 0x23fc3328513038e 0x22aa16fc567086e 0x33c451781dd0582) (w 0xb061978937134a 0xc6c4c78a370e8d 0x1aec38682ba8637 0x16dc2158ae3039e)) (q (w 0x28844558c5715fa 0x2aa413c83d70636 0x1f9429c85850b0e 0x22dc2cd89870aea) (w 0xb04419833d10fe 0x22dc43f82df111a 0x95a15dc8a30b36 0x95e28f80e913ce))) (q (q (w 0xd7c11187c30d5d 0x28842db8663038e 0x12c074818304ae 0x1d8c28f85850b0e) (w 0x60e15f859b065e 0x2ac1428ccf195d 0x240417181cf04a6 0x9e463c82c706da)) (q (w 0x14e42c285871552 0x2b8c36186bb1066 0xb1c57e89730cb6 0x27640c1883306da) (w 0xb7c44682bb10ba 0x170443f89af053e 0x22d43f288b70206 0x15d403088a30b36)))))))) (q (q (q (q (q (q (w 0x60e1d68103813e 0x1a7212bcd1702c1 0x22ac1d487e7081a 0x2ccc25583290fca) (w 0x206c2cd883316ae 0xec467c429f916a 0xa7c2e482570d06 0x7545ab84ab0862)) (q (w 0x18ec0c188331666 0x26bc32e87a90fca 0x22345c788a30b36 0x171c40d83290aea) (w 0x21bc45a809f0206 0x120425d425780c2 0x25d4117860709e2 0x10cc455835f074a))) (q (q (w 0x2174652877f016a 0x171c4d7888d04ae 0x22d440d886f0206 0x28f403088a30b36) (w 0x171c451859b135e 0x2d6081894b00c2 0x2174211835f0865 0x14e416b818303b2)) (q (w 0x1b544ad86c3040a 0x1f944378b8f0d3a 0x15d453488ff04c2 0x223404f8103129e) (w 0x166c05a85c110fe 0x402117c0611146 0x2a0c28880c7019a 0x1a5c1178833039e)))) (q (q (q (w 0x29a4130895b0d3a 0x10dc47f894f171e 0x166c3d487e5111a 0x81404f85751146) (w 0x21bc05a85c110fe 0x7f401c410180c2 0x12c111848d1552 0xbac64f85850b0e)) (q (w 0xbb46788b4501ce 0x170404f80610306 0x3c28f8649016a 0x404219826b0c86) (w 0x2bc42e40398206 0x20cc6688be7058e 0x9ac321800f0072 0x22d4080843306be))) (q (q (w 0x252c0308103013e 0x71412e400f8206 0x187431987d9115e 0x18c42cd86771892) (w 0x1f643ce88691a22 0x339449740398c3a 0x18644e88a11106 0xe404fc61d115d)) (q (w 0xe60078061157a 0x346c4d788bf0ff5 0x1f642cd845f1a22 0x27b2057c61d0f3a) (w 0x21a4057882d063e 0x2be30e87d90f3a 0x27a05ac3bd108d 0x1894685409f815e))))) (q (q (q (q (w 0x17b43a486610ad6 0x2be45087950fa2 0x15b431283c1151d 0x198431186770ad6) (w 0x219405785ed0e92 0xe404f889d1142 0xe60078c990b86 0x27e3fd83191085)) (q (w 0x2be51b898f0eb5 0x3072080c45d0445 0x71468a410383fa 0x2d8c4d78763157a) (w 0x22bc3ce87d901fa 0x2274319889d0b36 0xb4c030845f0c3a 0x15b45ac418387c6))) (q (q (w 0x231c38a895b09d6 0x15fc5b181c50c66 0x22743fd859b0afa 0x8be3ec879d115e) (w 0x198c140825b151d 0x162c2b5856d0c82 0x17b42be857f125e 0x60c117861d1142)) (q (w 0x1d8c443418388be 0xb5c5b189af187e 0x22742cd879d0fb2 0x18c40dc422f87c6) (w 0x2d8c4ec81c50c66 0x22742cd822f0ff6 0x117c3ec879d115e 0x8bc30e8060845f)))) (q (q (q (w 0x976664806a84af 0x198c074844306be 0x14bc2f6851b0a2e 0xa7e30e88a084d7) (w 0x60c117825704d6 0x2bf43d94183865e 0x1f642be857f16c6 0x2bc42b422f8f3a)) (q (w 0x18c453880c50762 0x2bf450f8cad0cee 0x1e743ec8b63135e 0x8bc44e859b115e) (w 0x2be416889d115e 0x11c2062c2dd0b71 0x287c57e86250ad6 0x17b441486230cc2))) (q (q (w 0x60c057829f0c3a 0x3c01c85c30b8a 0x1d8c4ab888c8073 0x17b4451859b135e) (w 0xe445b800f1162 0x160c0228c32815f 0x1a7426887250d2e 0x2f7c67d899b12b6)) (q (w 0x22320c1c32b0ace 0x14e40c1822f947a 0x1d142cd87e508be 0x2bc40089af0bda) (w 0x32642e185c5040a 0x22c445b88a30b36 0x20ca057c039001e 0x17b443780af119a)))))) (w 0xe400788b1116e 0x30c40e38970815f 0x17b4451859b065e 0xc1c8b1116e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,92367500042293),(6,1842008533760098310),(7,16175145179),(8,270246767524896803),(9,53881573122067),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,77378373754336014912389295),(17,8523096095),(18,53881774424083),(19,53881774465043),(20,1053958869426716765),(21,106663500726279),(23,76473265913203121821540508),(26,106663500726409),(27,106663500767378),(28,138554103259263),(29,109414427410578),(32,145138219417609),(33,145140366901257),(34,145140367032329),(36,11275534473),(37,13423018121),(44,1842014031989407760),(45,1139541013624791229),(46,311992930197622714046173282310),(47,7248076835),(48,138554572963942),(49,76473450290568017609162921),(53,13691617436),(58,46734814511125),(61,14942214005766452543494),(62,116561924366499),(63,752701396206807393104721936416),(64,292766415130648598),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,307032101584111000490510352400),(72,139104060186811),(77,117111478493332),(78,129758144192675),(79,1080947481573720121),(80,139104060137653),(87,138554103259328),(90,1134976933407760447),(91,106663500767381),(93,106663500800151),(98,441390150434840597),(117,810737553594581141),(118,954848893111279762),(122,1252017190694215698),(125,954869236425367636),(128,55617229322867031479206024),(129,58337459986447837324140680),(140,1053947874444632158),(146,8523579471),(152,58337349310489194053025928),(155,4464404833902310891568),(158,76473450290566917829034137),(161,11476992165),(164,846777897162997858),(165,4899495972),(172,981873240057274514),(176,9335110967619680190651),(186,8892389092256921264297),(189,14462675240287337824262),(191,131955623256148),(193,9298239983175203102846),(196,954862088324022309),(198,53880633597987),(205,3136239257294674796552),(209,10625612834976808796184),(212,88521290514584),(213,105563922088088),(215,571992890495377446),(220,152462120391747042126262166423945588375558),(221,1342132618984276011),(226,8389410861),(229,3800470661087526985763),(237,901257829432726516781994573860),(241,94569275629730),(242,128651384258663),(243,98967590576290),(244,3615944675205281366052),(246,12027741046407094935587),(247,140209296686012104765858015539239839727622),(251,10846928735012546469922),(252,10847144907794660253730),(253,10847144912193109418018),(255,11275657378),(256,12885884991),(257,11678310562),(262,1053944575775580218),(264,4464440851153048338457),(268,1917048),(269,8892393607402226180281),(270,576938395988393134918924050592),(272,1135039061720694877),(279,110514072961108),(284,83419017873729301931819029),(285,636374026570346760601007923363),(289,1062978719373877406),(294,954832945628569659),(295,1866192156314731762236830576148486),(297,1342130966160039973),(302,7527118359970660556956),(306,1049459123996401762),(310,1067456478330593434),(312,103915929772194),(315,842274297536159913),(318,8855310942778535436391),(321,8855310942778535419996),(322,737844302162181460226912567322),(324,252231819058339862),(331,846779546028302490),(334,101553901346193908850819104),(335,138546988941425),(341,11215908654132681343016),(342,11216124826914795126824),(343,11216124835161333678124),(346,117571651902203390482202630),(353,1080961229026328744),(361,117111478722713),(362,10182981076687983411221),(385,571989591960371222),(391,571992890495279139),(400,1059407912706925773756310348354895450078314502),(403,292768063861104665),(411,7859177769894965215396),(412,3136239257296285614109),(416,128657827389637),(425,6166129846188831387078019269328925),(453,112163139592379),(454,9445818463006825767088),(457,112162871140533),(461,112163139592373),(466,139101912670389),(467,140754468823221),(469,14228742341),(471,138554169589859),(481,118477608298068373619736582),(484,14647093112288856678418),(493,12886466746),(494,140754468716763),(505,918837140468826260),(506,128655746392128),(513,8389492813),(519,314474552858191494830962638854),(521,116556621914166),(525,45084607799346),(534,1724197948860790897544004255219718),(546,112163609419970),(547,69825095802935),(548,116561924366530),(549,128107333427397),(553,1468216364308684866),(554,98966449619093),(558,12080996517),(560,423378501912535072),(564,69825095778335),(569,105561639927871),(585,986399931912011934),(589,16107167864),(594,6308864032),(607,314474551308705530535108280326),(608,68725584134173),(619,14462675234789779685392),(627,92367097372725),(629,12396716465226540220488),(634,131955422773452),(640,14757800629119163580434),(650,131954281275486),(659,67405584373814655582396552),(674,4612095892728226332698),(675,127961291594075644193300841144209903845382),(679,999917877552496786),(686,50033483989069),(711,68725584175133),(714,64080005230593712703373458),(721,58830784872486),(724,2170462963294257976735717312823302),(725,58829375422499),(728,445903097857089556),(741,24785303817050211028729875),(742,119855291179098),(743,12080971835),(754,8080592741425252499626),(757,1067482319001313434),(761,1747465382480273424),(772,864793391559860282),(773,138554573168874),(774,129205368479914),(777,1135039063264952522),(805,1153054011328929968),(808,14315182367884989136912),(821,1153060609002922172),(825,216060678782982),(832,1751936541212688390),(834,1769950939722170374),(836,1787965338231652358),(837,1805979736741134342),(838,1823994135250616326),(839,1805985234970443792),(840,15089787958356128956422),(843,3252489),(844,65289410679062857581273236),(845,65289410679062857581273238),(846,1783467236833591312),(847,14794640053176776130566),(848,1823999633479925776),(849,14647120164676906270738),(850,1139539911093215405),(851,77378373745326615895974041),(852,14610172612439680614406),(853,14499546212087229857810),(854,3186967),(855,72844901930781155104465056),(857,3219733),(858,3252501),(860,3350805),(861,3186987),(863,3252503),(865,3186971),(866,3219739),(869,14352138905324592693254),(872,210474893807931214330339803142),(873,3219749),(874,3252517),(875,3350821),(877,3252519),(878,3219755),(879,3219787),(881,17614096474918247351157474233877225490),(891,1582186424452580546205703156662278),(893,106663500726289),(895,463921344321953817),(896,3252549),(898,3187015),(900,3252551),(902,3187019),(903,3219821),(904,314460346836157933512206549008),(910,981891382267494490),(911,873800593164091450),(912,292764765661798420),(916,873790697559441448),(922,3187055),(924,927837191354384408),(928,900826588974825544),(929,1053948976305422442),(931,106663500726398),(932,8389140525),(934,30789882634260),(935,210470662604424519479910858758),(936,188186834760201105790816354310),(938,10847144907794861588519),(939,9334926305739763105938),(940,1135013769598091388),(942,1787979085415464966),(943,544968543952085028),(944,106663500726326),(945,117111143178393),(946,68725181521973),(947,927847088032825408),(948,69825095753783),(951,954869784503271508),(952,59380540481577),(953,463906499706937385),(954,7822293274650800529501),(957,129207314702509),(958,193137990638882247014594314246),(961,828761848514101396),(962,131956026105946),(963,6936818014670272815186),(965,1157557611157856458),(967,139104395731125),(969,11275321414),(971,131957099831405),(973,7248633924),(975,105565599555678),(977,8389484612),(979,128651317190724),(981,12483723315),(983,81919790981188),(987,8389484635),(989,571989592027619366),(991,113261375971486),(993,113262516822174),(995,70124486750212318741995656),(997,113261375897702),(1001,102266259726501),(1003,11274772533),(1005,3959857193),(1007,14647097636781285597190),(1009,112161730027669),(1011,7181082669),(1029,34155142983842989261160454),(1110,131949919141991),(1116,105565196329013),(1117,105565196853305),(1118,105565599031355),(1120,828761848581218452),(1121,8053547059),(1122,14462598659850004201478),(1123,14351918195407746891782),(1124,418867204697006109),(1125,255039224581488759049782706192),(1126,68726725025845),(1128,869299194237984922),(1129,139104127639708),(1132,72845197051658138817970329),(1133,188186834870868059434191552518),(1135,1062978719374139562),(1136,188186230592479744849797677072),(1137,1769956437951479824),(1138,193141617416390630498019442694),(1139,8523309087),(1140,1139541013624758459),(1141,292763114783580182),(1142,3800308533151081578537),(1143,122060489056403),(1144,986391685037809818),(1145,1058450378654703779),(1146,140754468577483),(1147,8523276319),(1148,1053941277374947380),(1149,30790016974895),(1150,7248601124),(1151,53881774612516),(1152,562982392772861988),(1153,6912770084),(1154,8389353532),(1155,139101912703165),(1156,72846340790327503503016072),(1157,8523571262),(1158,14966317118),(1159,118761551667395),(1160,129207314800794),(1161,68725651284027),(1163,68727060881444),(1164,14295441556),(1165,8523472958),(1166,122608432963758),(1167,118761551667401),(1168,139104396091548),(1169,8523472928),(1170,70125113957525223174865049),(1171,6912786470),(1172,1139516820946329764),(1174,252231819259576340),(1175,8389533788),(1176,4464494909193460293657),(1177,62128715800608),(1178,562984042241630234),(1179,869297544769216676),(1180,8389533756),(1181,69825297129527),(1182,8389492827),(1183,70124486727690471777525896),(1184,70125667485961969869537416),(1185,828761844487045181),(1186,50583239729188),(1187,1139516820946329748),(1188,2693476858882863341588),(1189,16980517057),(1190,2576143350272859703850055873200134),(1191,59380205264969),(1193,68725651284021),(1194,8389484636),(1195,8389492821),(1196,414377900465627161),(1197,1747438439814627344),(1198,1135020367473262716),(1199,544971292999589924),(1200,83571004350517),(1201,131956295295185),(1202,265743167897444377),(1203,279253966913970198),(1204,292764765124861984),(1205,9298240005711365685316),(1206,7584178244),(1207,4685765759488022167590),(1209,8389484604),(1210,7181344845),(1213,56629546901545),(1214,113261375897751),(1215,292768064666533917),(1216,8389484629),(1218,2398342472200383512598),(1219,68726054035529),(1220,62129655324720),(1221,562985691509088281),(1222,68726657818665),(1224,8389484580),(1225,16980475965),(1226,12818833502),(1227,50583239802953),(1228,15905603620),(1229,51683221053465),(1230,252230719546662932),(1232,102265051635863),(1233,292768064599400474),(1234,101167217483883),(1235,69825297129503),(1236,16108044414),(1237,62128715956297),(1238,3136198723250170396697),(1239,128107803091042),(1240,59380540547113),(1241,837761893560393765),(1243,68725651234869),(1244,172882053737965714429857608114666477846534),(1246,1080962875139088436),(1247,3800281511003225923606),(1248,138554572259396),(1249,14027415752),(1250,698225990808482368784529850389),(1251,959372836052836505),(1252,69825297080375),(1253,7584178212),(1254,50583642480713),(1255,6912884786),(1256,50582904119321),(1258,50583239729172),(1259,544969643463712790),(1260,8389378077),(1261,13893099706),(1262,62128984006692),(1263,270248416993779748),(1264,292768064398073885),(1266,128656686538949),(1267,132507057873052),(1268,53881573171253),(1269,1917027),(1271,544971293200973849),(1272,292766415130648614),(1273,59380540809289),(1274,132506923384988),(1275,571990141984759834),(1276,88255385108873683681992741),(1277,8892393620597171101872),(1278,60755311598650549368701076),(1279,1058459725174702275),(1280,540488584495849513),(1281,1080992565912658014),(1282,68725181423645),(1283,140754468479163),(1284,1053947874310463552),(1286,252231819058356271),(1287,2535568625126283667615328279822352),(1288,119860995530845),(1289,59379802611780),(1290,65289632134584929007206536),(1291,117111613096084),(1292,1032291),(1293,292768064666509337),(1294,68725651185693),(1295,8389042205),(1296,128651317190765),(1297,8633923006041897058458),(1298,1085496715363246236),(1299,1252017190694215701),(1300,4464440855001540362265),(1301,128651249950774),(1302,92369178271801),(1303,959372835851509917),(1304,1080977173287125150),(1305,810714457205800985),(1307,129205368479907),(1308,8560293671679284551816),(1309,279255616248537126),(1310,14295834820),(1311,98967321780281),(1312,8670956115125022998715),(1314,6107603017),(1315,4685936915517328719878),(1316,128654941085748),(1317,51681408819221),(1318,50583239802957),(1319,5704925261),(1320,83418980899165915859558418),(1321,188186230407953749620159610896),(1322,17181941869),(1323,12961230606964265139170224062291116038),(1324,140754468823233),(1325,58830784667689),(1326,59378191736873),(1327,68725181472797),(1328,981897980142665818),(1329,7181320242),(1330,770065),(1331,50583642480708),(1333,10994705349585723023394),(1334,207996897813956156608928170000),(1335,2576121051331745540214332414099462),(1337,1769965786551910416),(1338,1193495685648056336),(1339,508966136420245545),(1340,571989592027619350),(1341,8523358239),(1342,50033483989012),(1343,14315236392937032220688),(1344,382838407678042141),(1345,1751946989861617670),(1346,20771094208445086146569740689072062470),(1347,51683154042953),(1348,14295793817),(1349,53882177216562),(1350,58829979541554),(1351,30830486434547406045691932),(1352,292766415130632223),(1353,69825297129531),(1354,50033483751449),(1355,307042983687591149205452980240),(1356,17181941821),(1358,4685765761687313907737),(1361,172878397934947658754292103845225150152710),(1362,46734747705364),(1364,113261375897726),(1366,14124629614399364414538512644219994118),(1367,50583239565331),(1368,8670956115124821655739),(1369,8191340774156578226328),(1370,30789480030244),(1372,14966841471),(1373,1135009369202589759),(1375,105565599547455),(1376,1139515171880214698),(1377,131953475969076),(1378,13624737989),(1379,118761551651016),(1380,1769961388371099654),(1381,1724183099323159923581853553000454),(1382,752701396169895885061033869320),(1384,68727060471853),(1385,1801489334609272867),(1387,172884213124892478856734277625938861752326),(1388,68727060521005),(1389,69824290562080),(1390,1270064574820999191),(1396,10182981046451346538517),(1397,131955623452756),(1398,927837192025522216),(1399,8389091357),(1400,50512144616677001766439734071362060317),(1401,314474552378751796446673108998),(1402,927840490963058740),(1405,7637866384454172639403),(1406,8389042221),(1407,8389091373),(1408,68726389317673),(1409,698225385275562317755575418908),(1410,118479416146543790858043398),(1411,562984042241605677),(1413,13221372011),(1414,753681),(1415,508953492304863273),(1416,277323052425806766473933455376),(1417,8707921582792227905586),(1418,752701396169895883961522225160),(1420,15704514673),(1421,62129588052009),(1422,688313402259158521320900329490),(1423,2271823013599736708748040867020806),(1424,737844302235972945069583220773),(1426,423388948615307290),(1427,13422329873),(1428,14497259589),(1430,14295867593),(1431,270246767524741139),(1432,270246767524782099),(1434,869297544567750809),(1435,235231579674516340720154148880),(1436,5503361059),(1438,445889352217042980),(1439,486421748863377444),(1440,7890050474113739166037813344993286),(1442,139104060276917),(1443,130305551278274),(1444,959370087072440473),(1445,139103992889500),(1446,68725651284013),(1447,14698537114),(1448,8389304380),(1449,210470662272369615354256818182),(1450,213861655527430),(1451,59380205002793),(1453,35738289111057),(1454,32946623168244965777489940),(1455,869298094323474580),(1456,563000536661114930),(1457,8389451853),(1458,129758144192687),(1459,869298094323507353),(1461,292764765661839405),(1462,270246767524986915),(1463,68726724976693),(1465,4464494904794943995929),(1466,869299194237984938),(1469,188186231035255650212670308368),(1470,8389533781),(1471,12175256455500821782597),(1472,117111478845588),(1473,4685725226541284319257),(1474,69823149367319),(1475,571987942693027871),(1476,292768064398008357),(1477,2398355983549021437997),(1478,68725584338964),(1479,51682751291421),(1480,292768064330965030),(1481,68725584339004),(1482,50583239802947),(1483,1139513522209980564),(1484,1139543212648120490),(1485,118479416074478498493890566),(1486,3505300244508449407032),(1487,4612113896130277244984),(1488,76473450484245892672528553),(1489,113261375897654),(1491,59928887050277),(1492,463901551501918253),(1493,255041340828965974745089818640),(1495,1062978718233223331),(1496,128655343738938),(1497,15704997946),(1498,490928097672495149),(1499,837738254530224182),(1501,269893900516243570783747801104),(1502,120410080764051),(1504,68726725238869),(1505,14462751801482010001480),(1506,68725651185709),(1507,1024077),(1508,14646948997100780822546),(1510,139101912670395),(1511,51683220774937),(1512,129207516225731),(1513,8707921659766699942043),(1514,68726725025851),(1515,7951019021048765528026778211319814),(1516,4464404833902042333206),(1517,562985691307679776),(1519,68725181521949),(1520,6913015815),(1521,837759151493054619),(1522,102263105044574),(1523,7859195713916340969522),(1524,50512935650458584662560384324313751572),(1525,846777897163497635),(1526,562985691710423069),(1530,11216124833512066236456),(1531,7315496992),(1532,490928097269751840),(1533,105561236906009),(1534,105563317805113),(1535,7248601156),(1536,959372836119945369),(1537,139104060186805),(1538,1058467972921122988),(1539,6107602964),(1541,9335137971623916118169),(1542,918840439003775129),(1543,56826302738952798155849876),(1544,465521072037501322492722258073),(1545,999917878425231510),(1546,4464440851152175808532),(1547,129758144454851),(1548,188182603630526434778720469008),(1551,1000289404063883448084546781216),(1552,122106156644342787438133278),(1553,215506963595273),(1554,6936804533563641110676),(1555,14295670937),(1556,941365035351441603),(1557,8560212598639050645640),(1560,68727060840484),(1563,8892389109849510027434),(1566,1058466322714157227),(1568,2535571094961327208337673304539142),(1569,139104060276923),(1570,68725181661252),(1572,131954281275456),(1573,7181205540),(1574,64080005230591513344573586),(1575,15704031268),(1576,1062978717293699247),(1577,139104328974523),(1578,15704514680),(1581,113261375897720),(1583,138554170310782),(1584,111064164892867),(1585,139104060276929),(1588,815245002385178787),(1589,131957099831356),(1591,2576175535806928567670040518852614),(1592,1080966173673971770),(1593,102265185853589),(1594,131957099839556),(1595,1135039063196926020),(1596,98964503207993),(1597,72543150109230114912059504),(1601,954873080554692680),(1602,837768498012176421),(1604,846776247090618516),(1606,138554169614460),(1608,918840439003709588),(1610,954865387664900180),(1612,1966200),(1613,6862999512626139430932),(1614,918840439205175444),(1615,120410080755861),(1616,1062978717495017630),(1618,102266662355070),(1619,4464575970687882510377),(1620,837761897788293177),(1621,8707723493685574607012),(1622,16108044415),(1623,562984042241630250),(1624,4611951759945816686618),(1626,131949919002678),(1628,999919527021469868),(1629,1053947878404251742),(1630,79791760677940109869613080),(1631,128654135779368),(1632,954862085169905721),(1633,129758144340165),(1635,122608030015637),(1637,131953878622302),(1638,900818889641361465),(1639,10404369016175146000402),(1640,864790092958343225),(1641,118761551274137),(1642,869298094323605668),(1643,864793391560179775),(1644,1135023666812919866),(1645,1053944579467051114),(1646,999919526283018391),(1649,1080969472208781371),(1653,113811936993429),(1654,1062960574142906404),(1655,2576121058888712517937281049427974),(1658,756688308402659385),(1659,110514274582674),(1661,68726054101069),(1666,56628607262737),(1667,53882311516228),(1668,8389140509),(1669,2576175533388375902615939944939526),(1671,101553901332675413387313184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95e33182d9141d 0x117c4e0891703ae 0x60c41985ed0fca 0x166c2e285c3015e) (w 0x3c45888b71146 0x78403540398072 0x19fc1d38cac815f 0x5220c1c039001e)) (q (w 0x17920a4c6710bbe 0x1d5a135c1330bd6 0x9ac06e8c9f0932 0x19c430188d30c0a) (w 0x24a40ee8947073e 0x60c00785c5065e 0xcbc0a4426b8072 0x27ac0a442bb873e))) (q (q (w 0x60c1cf832f04d6 0x52601c800f0b8a 0x73c5648bd7026d 0xedc16381e90cb6) (w 0x221c42b859b063e 0x1e7444e8869105a 0x234c33841378fb2 0x4dc1b088568307)) (q (w 0x19b209bc869105a 0xe4007826b8cfe 0x58c28f81368583 0x19fc33488d311d2) (w 0x3c44e859b135e 0x4de16081490072 0x214c18f82c71545 0x2194414888319ae)))) (q (q (q (w 0xe216fc7d10f2a 0xbae007867f0cd2 0x58c04d861d05bd 0x4dc17588d311d2) (w 0x170c29c82c106be 0x126c0a48039001e 0x1964287409b801e 0xb0629a8516826f)) (q (w 0x26e007809b1959 0x16c16fc4910ba9 0xeac293405b920e 0xbb627a85510a9a) (w 0x154464f89a10239 0xe3c48383a30922 0xc6e19a80470ce2 0x3940ad891105d9))) (q (q (w 0x234c0d38121023e 0xcd4023831b0c06 0xe404d8cad0a66 0x26e00785c50b86) (w 0x70e14a81c30405 0x1d3c34e85650a25 0x73c0eb836b0d12 0x7a417184f909f6)) (q (w 0xc9406682c70cb6 0x20b43fd888710ae 0x318a14ac7d90f3a 0xb7e01c82eb05be) (w 0xe0a175c00f195a 0x19b4379867f07c6 0xcf447486a11662 0x221c14a84390e9e))))) (q (q (q (q (w 0x1f6446981410cba 0x16dc0eb83250f3a 0x2ffc51e85df0ff6 0x177c561859b135e) (w 0xe40a4809b05d6 0x32b430e800f0b86 0x97c2164295801e 0x18945c18b73135a)) (q (w 0x3343a6883f058a 0xc9444e87950fa2 0x1f2c1d8821c85db 0x161c2e9867f0cee) (w 0x2d3c2a8866d0aea 0x11540b1815f0a9a 0x220c469852f0a36 0x1fdc44e862305da))) (q (q (w 0x170c0a4809b1052 0xa5400782eb0b8a 0x26e0078cad0072 0x52647e874f0b69) (w 0x5220afc8e90cd9 0x3c45641498b36 0xce204dc09b113e 0x9644ef421d8cb2)) (q (w 0xb2c012429586d2 0x17bc12740258292 0xbae063874e849f 0x2fc175851f1119) (w 0x50442e83611936 0x234c0af85b717fe 0x33444d786690bbe 0x1ea43f283a71066)))) (q (q (q (w 0xbb643788a30b36 0xbb418dc6151155 0x22c445a80390cfe 0xbb604d88a3001e) (w 0xe400782bb0b89 0xbb404d88a30b36 0x2a0c2d985108577 0x17bc4ad874d05ca)) (q (w 0x962cd802485db 0x50401282651119 0x20cc16f85df11a6 0x1f9401c85c30576) (w 0x228c2cd800f0f52 0xc6c45840258136 0x26c00788a3004a 0x9607b8036801f))) (q (q (w 0x196a01cc0291151 0x1f0204dc5bf05f2 0xe4411d426596b6 0xaee500889e8477) (w 0x327216fc2b9080d 0x125c30942f9865e 0xd260fe8c68867f 0x1b8a1a7c4a91a0d)) (q (w 0xfac1f6827b02d2 0x5760ae806a82d3 0x9ee43383131081 0xbba1a8c1a10ff1) (w 0x33c175436b8736 0xc26184882e85d7 0xe4644286271119 0x213a1ccca491065)))))) (q (q (q (q (q (w 0x31c442e424d849a 0x223421b887e8753 0xed600b8c7a875b 0x22da18dccad0635) (w 0x80a202c8af0c3a 0x2c6c403440d8532 0x56c076442199b6 0x6040d540ed8172)) (q (w 0x71c17b41ab82ca 0x109636181288847 0xa12216c4b30c1d 0x6642c94433814e) (w 0x11c619a892488a3 0x2dfa0acc17d02b1 0x23457d417d8942 0x122616b88b88903))) (q (q (w 0x32c2246c33d1179 0x169c0e544b3858e 0x4c615c81308397 0x28c225dc2c51309) (w 0xf5c01044c58032 0x137604b8b1e8043 0x2a1204bc0971735 0x29940dc44f394ca)) (q (w 0xc8626883208373 0x2b2a284c19f15e1 0x17c4176431d863a 0x14665328af285db) (w 0x151218dc63b0635 0xe745b3452789ee 0x103e317840e8a53 0x14de2f881d711f9)))) (q (q (q (w 0x238c53980cf0a1d 0x143a29bca4f0a6e 0x13d22a2c0cf0ad2 0x5c3a044b7896e) (w 0x22c22c5c0150032 0xa4410145e58bda 0x228a148c22b044e 0xbac17045eb97ca)) (q (w 0x19dc1d88a368c0b 0x184e0ce85928c23 0x256c02181d10429 0x2ef43a341d18d26) (w 0x1ac0998a228c2b 0x5fc44146478726 0x193e1238c3682ff 0x24ea337c2d10d11))) (q (q (w 0x57c334467d98de 0xc1e183896682bf 0x11f423d84b509e9 0x46423986768d07) (w 0x1a1e47f887c8233 0x199433185e30071 0x1bf62f1882a8dc7 0x26b214bc29706b5)) (q (w 0x1f5447247078616 0xe44441471b8f32 0x20a44de88328723 0x212465a883e8e4b) (w 0x1cbe01183ec8e5b 0x1cfe3fb861d0ff5 0x22da1d4c3a910a5 0x124c2a547418cc2))))) (q (q (q (q (w 0x175a045c08d0116 0x21b2249c23f0c02 0x28ec42140b5816a 0x178c459460190ae) (w 0x333c1a54745914e 0x1d2e46385f28e8f 0x11e23a9c4931809 0x1642024c5c50092)) (q (w 0x1a6a23cc4a90946 0x45423b469b866a 0x258451987ea8eb7 0x122445d882e8edb) (w 0x22144b9888a8913 0xaa61548cbc8eef 0x15323bcc36311c5 0x27e417d477f98e6))) (q (q (w 0x1e2621b887a8f03 0x14440e380bf172d 0x17423c6c43711fe 0x9a412547998462) (w 0x210c186882c8497 0x11c40df82028f3b 0x183411f8c048f4b 0x1816302850c8f67)) (q (w 0x215c42d8cd9125d 0x222c49788868f9f 0x202419687f08fd3 0x5400b87428fd7) (w 0x1dfc17847438032 0x201637282308eff 0xed2404c1290509 0xc443fe43b58032)))) (q (q (q (w 0x22b630b88a890ab 0x228a3c4c7891111 0x22e6656831b8636 0x22e645c8cad1161) (w 0xbf20bec17d0f31 0x318a0b5c16d02d6 0x13dc44c416d8bbe 0x2a40a888da8f33)) (q (w 0xb2c06082e49177 0x148c34c48bd864a 0xcd4291c047022e 0x192c2958682917f) (w 0x11c0898203011a 0x44c299811c8227 0xbc417c80470802 0xcd4179821703ba))) (q (q (w 0xff42914113917e 0x11c17881130452 0x30940354113866a 0x1f0c20342178736) (w 0x23404482b30452 0x22410182288113 0xe6c16f806a8113 0x1ac15c808885bf)) (q (w 0x22605b843d0736 0x24fc00b84591281 0x11ea179c01f03ba 0x2dc04483fd88ae) (w 0x39c071810d05e6 0x44c2998335008e 0xe7c626408981f2 0xad42f9411383ba))))))) (q (q (q (q (q (q (w 0x225c3c887cd1126 0x1f3c32a84f709f2 0x19ec20583890a22 0x10f405b81ad02fe) (w 0x1a6405f80e305be 0x3c2e08533066a 0x2de16980890852 0x1aa15ac8c1006d)) (q (w 0x7c21e82030262 0x40a046c08d056a 0x85c21e803703ba 0x4340d3808d12fa) (w 0x3dc19a8047016e 0x13b41b5408d81f2 0x40c4be845908ee 0xb7a05bc03703ba))) (q (q (w 0xad619a80e3021a 0xad434c81a7042d 0x11dc6148533066a 0x11c04680b708ae) (w 0x3e407b8533066a 0x12bc269849c811b 0x1a6210bc44b084e 0xcd407182b5834e)) (q (w 0x4c4655820285bf 0x10f41cd806b03c2 0x7c22b821708ee 0xb4c044800f008e) (w 0x25aa179c53305be 0x10a44f58c771422 0x11c30582f3016e 0x3dc00785c1066a)))) (q (q (q (w 0x14cc04482d301f2 0x10f450a40b7811a 0x8fc123806b006e 0xf8422c838906b6) (w 0x123c63042f392fa 0x7740358037087a 0xacc14c82230262 0x4fc19a804705e6)) (q (w 0x224007853305be 0x2dc098c0f901ee 0x85c23b408d811a 0x1ac203843d0262) (w 0xbbc08681e1043e 0x44c01b8457128e 0x3dc16f808d073e 0x14cc044800f05a6))) (q (q (w 0x19c201bc335008e 0x11dc2e084ed096e 0x1aa044c43d08f6 0x1d5c1cf80890b2a) (w 0x36407382df0226 0x11c19a8037023a 0x44c22b87568113 0x47406c80e705be)) (q (w 0x22401b8047066a 0xa4461580ae8113 0x23600f8589001e 0x159c4a085c10505) (w 0x364073876f0eb2 0x11c19a8037023a 0x40c00b40898112 0x23404440af83ba))))) (q (q (q (q (w 0x1a6c0d280af05be 0x33dc0238335006e 0xcd408e80d9015e 0xdc34d81a5008e) (w 0x23630e88928113 0x13dc05bc7851131 0x11dc214817f0a22 0x136c26a85c1001e)) (q (w 0x39c05f80891472 0xdc0238335023a 0x22401b8c128113 0x14b422b854e81ef) (w 0x69404480f7015e 0x11c08e869b01b2 0x8a201bc037066a 0x22619a80470f4a))) (q (q (w 0x1752057c5ed1279 0x14cc01b40f7891e 0x89c15c81e6806f 0x155444541038452) (w 0x184a089ca11112e 0x17bc32841318ab6 0x79e5e6835683c3 0x28ea10bc5791079)) (q (w 0x157c430421f891a 0xef4431422390da 0x10dc43e4227907a 0x225c2f188908507) (w 0xa6651088b68523 0x1822159ca2b108d 0x211a15ccabf091a 0x211a16fc837176e)))) (q (q (q (w 0xd4443342f38826 0xdae1b2877886a3 0xf8641f861d1091 0x2c9421ec4c9090d) (w 0x112e00480a70a4e 0x196a23bc0a916c1 0x11dc06882db16aa 0x12ac4ad868f0d6e)) (q (w 0x1984286826302a2 0x185216dc4f71726 0xcbc13b4477982e 0x39c287888c84ef) (w 0x32c287448d817e 0x22342b388b6893b 0x12de30e87ca895f 0x255c33281251881))) (q (q (w 0x19dc47b83cd13b2 0x1bec015876f0eea 0x132600a80170032 0x2bd438f82771809) (w 0x15e450f8aef0e3a 0x13cc3b388e30aea 0x1f2c319867d118a 0x4943a182630bee)) (q (w 0xac4aa86610cca 0x6400a87290df6 0x1f2a13bc8f7002e 0x18cc3e544db8c62) (w 0x26244c8863489db 0x198c12f825b11fa 0x1ec471873b0bf2 0x9dc2b5856d118a)))))) (q (q (q (q (q (w 0x136c37d802b11ee 0x5c00c801509da 0x1abc0a183f284ef 0x4fc0ac806702b6) (w 0x2ac21f9c8d10712 0xed43a183f3187a 0xd5400a861d0c4e 0x19aa1f9c7cb0712)) (q (w 0x15645e244ed8cf2 0x256c4a5895d09e7 0x187454388c7076a 0x14bc3e5858b0c62) (w 0x2a54098876f0a5a 0xec37d802b12fa 0xa3400b8019002a 0xb145c3890b0af2))) (q (q (w 0x4943be85928a4f 0x15e42ac8a1f0a57 0x4fc0ad81168b2b 0x1d641c7835702b2) (w 0x149c39c83350b2a 0xb145c389c90e3e 0x16241d8828d1746 0x25f429c85791216)) (q (w 0x5c00a80350056 0x45e55483e30032 0x40a0acc4db1551 0x1c7401a87bf001e) (w 0x1ce419a8af5022e 0x40e00b8019002a 0x256a25bc4b71551 0x71c170837d16c6)))) (q (q (q (w 0x18c41128a1f118e 0x252c3e5800f12ba 0x1efc25b83b5057e 0x2e0c37d80350056) (w 0x5400b81170e3a 0x2e8c16288fb0032 0x40e57a81031552 0x2bd4081830d0ec1)) (q (w 0x316c00c8017002a 0xdc13b858a8207 0x1d5c4ae8ba3040a 0x5400c80170206) (w 0x24241da41179552 0x231c38e85f3001e 0xf1c47d81591216 0xd401587bf059a))) (q (q (w 0xc6447b832f0df6 0x25745d181170e72 0x6400b81030eae 0x56662d8aa9002a) (w 0x1c7400789090989 0xcbc01a87bf0af2 0x5c00a81031552 0x1abc33d42778032)) (q (w 0xec451781a90816 0x2e8c19786770992 0x45c554875712ba 0x40c0ac871f0712) (w 0x9dc00c8017002a 0x5449d87608207 0x1d9c08bc019002e 0xd9c3d9871e82b3))))) (q (q (q (q (w 0xc4c3138b9f0e86 0x1c745d183df0f96 0x5642ba85790cea 0x6400b801512ba) (w 0x8920accc5b0ece 0x58412487d304ce 0x17f42ea85d70922 0x189c30e8743076a)) (q (w 0x1c7400783df0f96 0x5401a87bf0af2 0x40c0ac8019002e 0xd60818767022e) (w 0x2aa2081c31f097d 0x13dc4e74035806a 0x5663138aa8822f 0x58632c8675194d))) (q (q (w 0x6400b80150ec2 0x316c01a8aed1552 0x8b40e58af48353 0x1c7c344860d07e6) (w 0xc5c5c389c90d52 0x19dc31983b11746 0x1bec01581a90c62 0x196400c8017002a)) (q (w 0xd457681590e86 0x26fa0accc5b1552 0x316c0588ba3062e 0x6a632c803515da) (w 0x107c2df81f11745 0x2bb432a81a902b2 0x153a0acc9cf006a 0x162c29783f31572)))) (q (q (q (w 0x2aa432b85bf089e 0x2bd401a8aed03e2 0x564166871f058a 0x6400a80171746) (w 0xf3c07983008353 0x1ce40d486890d52 0x2bd438f8633138e 0xb1416682d1059e)) (q (w 0xc5c0f8863102b2 0x5437d802b1746 0x2bb45548019002e 0x1c720accc5b006a) (w 0xed435485810ea6 0x187431985750e86 0xac33b86271236 0x6400b80150df6))) (q (q (w 0x18c435441a99552 0xac5d183cd079e 0x6400b80150df6 0x239c35442259552) (w 0x246c0d486330e3e 0x5437d802b044a 0x6a655480170032 0x1a2405287750a1d)) (q (w 0x195c2d385a505fe 0x8963b7802b0caa 0x1f7c20a87750a19 0x7c42df802b0cb6) (w 0x5c00c80150ede 0x1372124c03515da 0xfc10882130392 0x13e417f845301ea)))))))) (q (q (q (q (q (q (q (w 0x9c12486591592 0x1dbc1f182250b7e 0x6a438486bf02b2 0x23140f883170c3a) (w 0x5437d802b079e 0x18c43198019002e 0x316c554803515da 0x5c00c80150ec2)) (q (w 0x26c20a8c448393 0xc040b086570fbe 0x2e8c18b81f1194e 0x2aa401581c90cee) (w 0x1dbc62d803515da 0x5c00c801502b2 0x1455441598352 0x5643ac875715ea))) (q (q (w 0xd400a8019002e 0x2aa43138742800b 0x2aa4276827c82c3 0x1d64002871f071e) (w 0x5c00c801502b2 0xa8c539400582c2 0x14bc3b7850d064e 0x113c20a80f50b16)) (q (w 0x1a7c29686850d82 0x15d40bc8633118a 0xb4449d86310b7e 0xc044b786570cb2) (w 0x25f40f883bd061e 0x5401d86fb0056 0xca455480170032 0xd457680050ece)))) (q (q (q (w 0x5400b876118b6 0x11e428640058032 0x1600287ca802b 0x19b200bc5e90cc1) (w 0x12e43f14019872a 0x19da015c5170a36 0x5445364035851a 0x73c003874d05c2)) (q (w 0x20744bd88028077 0x5860aa82ec82b3 0x120d4c55f1119 0x972042c087010a) (w 0x21e1978a2f0736 0x2122041c0830109 0x12042c8010632 0xf641aa41c987b2))) (q (q (w 0x84e2bc887e8423 0x2a2a112c27303c5 0x91c1ad42498b4a 0x2f44477808284bb) (w 0x9de2bf874a84cf 0xd5a13ec2c50e0d 0x37c041428d8716 0xa8e59c868881bf)) (q (w 0xd6c1aa818707bd 0xbb60a6877c830f 0x22f4174815516a5 0x334192874d0b66) (w 0x24c432c816085d3 0xc942f882e90a22 0x29406a4161819a 0xb0a06ac1090216))))) (q (q (q (q (w 0x42620584110526 0x204a06ec0dd0105 0x1e6444642938bc6 0x217416388328587) (w 0x2f605e808285d3 0xc3e43183b710a1 0x2032126c24d1119 0x2002193c80f09ee)) (q (w 0xef441943b58e7e 0x67c2cb43f39042 0x1dc03c8634896f 0x13161af8182897f) (w 0x195433085050b69 0x136e2bc888e8993 0x137643681a10ffd 0x22da1f9c3f31039))) (q (q (w 0x155422840b5816a 0x6e00d813e88a3 0x20a00ec01d027d 0x2e404140a38146) (w 0x4ee09d80828173 0x20a06cc0d90105 0x35c04140db81b6 0x4d609a808281af)) (q (w 0x20a097c12f0105 0x2a04190408381c2 0x186c30c85a881c3 0x19640f4413f8ba2) (w 0x31c17243218caa 0xb6c5c645058596 0x149e0a8851285b7 0x164a2a7c57f179d)))) (q (q (q (w 0x68a2c5c57f0046 0x75c59f45958046 0x33ba2d2c5f106e6 0x1e424345a796c6) (w 0x150429f844b024e 0xa04463444b89ee 0x13a432085a989a2 0x73c1908b388bd3)) (q (w 0x207c01b87ee8be3 0x216418683191952 0x17ce42c83131096 0x40a304c581134d) (w 0xb145c34103877a 0x334020460b861a 0x12b4253851308da 0x73c541869312b6))) (q (q (w 0x16e44a781d503ae 0x172a020c4370caa 0x19dc01a88c702e6 0x7840eb85ba8b97) (w 0x61400e460d92b6 0x61400d40bb8176 0x178c3fc40bb8176 0xacc18b8744830b)) (q (w 0x21da30ac8190c27 0x178c44246198bc6 0x1f542d3889a8c97 0xa4a328c5e30bf2) (w 0x1c6a309c6150c26 0x16aa30ac5e30bf2 0x157c16d45ab859e 0x19f62f1889a8cd7)))))) (q (q (q (q (q (w 0x1a0e2c385850009 0x17dc47b80350c29 0xf6409c83568d27 0x1a662b18a1c87b3) (w 0x1a6e4ec8b110b2d 0x231c2b687151a1d 0x18c434d857f0b4e 0x534332469b8c66)) (q (w 0x1a6c01185a70ada 0x18ec2f185f90faa 0x18c422f85f70f2e 0x2f8432e82990cfa) (w 0xa62357c67d13d6 0x1b0633e865d0c62 0xafc14986131291 0x16640a884df0c9a))) (q (q (w 0x3c2b6819d0cca 0x15e42bf82910ca2 0x27ac5f087970bbe 0x197430c82990d82) (w 0xaca148c67d0d5e 0xa6414889d90d26 0xaca148c65d0d82 0x2f84328865d11ee)) (q (w 0x19744ec829913d6 0x197414c86310cfa 0x275432542938cfa 0x1bf41068151138e) (w 0x15b450f8aef0cca 0xa64319857f0c2a 0x1abc32e86190bee 0x134414881850cfa)))) (q (q (q (w 0xf0439741858526 0xa4614585be841b 0x18c453d8d090c29 0x61450486330bee) (w 0x61632e82990cfa 0x10ca149cb290b69 0x2382159c0d3000e 0x10ce32082590502)) (q (w 0x1230ac13911e1 0xa5c2a6855109b2 0x37405e46158c2a 0x37621885b8817b) (w 0x1a741e186d50f01 0x1ea43f2834f11c6 0x187448b861f0b36 0x188c13b4619859a))) (q (q (w 0x1f443ca88a317ca 0x198c5b783710c32 0x23ec4978ad90bda 0x10144504277859a) (w 0xea413b872c8c33 0x185c44842778c32 0xa942fa89888c3f 0x17d6214879a854b)) (q (w 0x196a325cbff1145 0x24cc45846518586 0x394469802e8cfb 0x224a017c51b0a2e) (w 0x54408546938af2 0xaa41c146af829a 0x1a8434e86f30d2e 0x96c5aa81d08553))))) (q (q (q (q (w 0x75419182a913ba 0x142c597874e8553 0x186c118450b8ad2 0x1a2420b86c18ba2) (w 0x1674350869d0dca 0x14d4499887e8dab 0x145c2a884550aea 0x67c44c851f07ba)) (q (w 0x2f9c16586d50ab6 0x75c0e7850b111a 0x20cc66885b712da 0x1674216849f0972) (w 0x9d41af8bcd072a 0x19a433688ab0bbe 0x22c43f287a902be 0xf7619e886f116a))) (q (q (w 0x1be409f84cb00f5 0x5cc1ae83d5045a 0x55c1d882a10246 0xcf40cf83ed07e2) (w 0x20142e8413f8bc2 0x10bc250861b0d1a 0xb7416c813f0daa 0x178419e82c50596)) (q (w 0x4fe0e781d70b3a 0x142216cc4a10d81 0x67c21d83f10542 0xb6436a83750672) (w 0x3437286ed0e06 0x73c0eb8b570d1a 0x196c20c85e10b6e 0x3618f896d0b3a)))) (q (q (q (w 0x340558a9905c5 0xcf43f287a90cb6 0x16dc09f831f0b3a 0x1f943d4831f12da) (w 0x20ca006c59d0bc2 0x21bc458800d0032 0x3633f83dd116a 0x19fc006815f1155)) (q (w 0x661278a12801b 0x256c5aa8a550b69 0x73c3a780190aca 0x22c43f287a90b4a) (w 0x217445a8a8112be 0xd8417180c710de 0x2f9a09fc85d10de 0xd84458896d0852))) (q (q (w 0x4fc446885d10de 0x20cc45a8cd105d2 0x93e455800d0cfe 0x262415084cf00b9) (w 0x119c33485df17fe 0x1ea428f84e90852 0xb8c05f8a910fca 0x22c412785c906c2)) (q (w 0x4fc446885d10de 0x20cc45a8cd105d2 0x17643f867f001a 0x2fc127c52f0a35) (w 0xb66437836105c6 0xba409f888d00ba 0x19fc45a883319a2 0x2122006c00d10ba))))))) (q (q (q (q (q (q (w 0x26a202eca63059a 0x36006867f074e 0x14fa09fca190cb5 0xf5622984c7099a) (w 0x1cf21eec57b08a1 0x18e446681d90dae 0x2ffc2dd84cf0b42 0x17b44b684670b6a)) (q (w 0x5e40828800885b 0x147c2f48763017e 0x5541f4895b0cfa 0x198c497883307ca) (w 0x10a43f287a9119a 0xa9c21683ad086a 0x17b453b89890542 0x22dc22f886f09d2))) (q (q (w 0x22da150c00d1162 0x21fa153c00d0bca 0x24bc2578429147a 0xa8415388b70c96) (w 0x2902006c8b1001a 0xa861eb85d50922 0xa9e1bf856d0ccd 0x17b42978a190525)) (q (w 0x1d42149c8b1116e 0x305408580f1033a 0x2fc40d88490416 0x24dc17a8305065e) (w 0x71c3f287a90712 0x2384196827686ff 0x20041bf885d15de 0x964214842b0ec6)))) (q (q (q (w 0x1f9461885b5130e 0x22c445b85ed07c6 0x21fc4c48a190502 0x17b400688b50526) (w 0x24ca12cc8b71162 0x22f403c84d10346 0x2d5436781d50c72 0x256c34788e10e6a)) (q (w 0x16744978ad10ad6 0x17b44c482810b36 0x2d5c4c384328347 0x20cc15381a31862) (w 0xa4c43f84e904b2 0x22d41f187e50f52 0x22c400688b70bda 0x68c25787408347))) (q (q (w 0x68e45888b70bda 0x9663d487df1091 0x212442e83c30689 0x10cc19784e3126e) (w 0x2a0c3a881b11036 0xe1c12c865b09f6 0x1a7435088e30de6 0xf8c3f287a912b6)) (q (w 0x20cc2db81c70cba 0x9662da888d0862 0x9640e98cd51035 0xe7c45885b7038e) (w 0x9660d18833001a 0xc6c17b80e90305 0x71c0e9881b065e 0x3c460a4277873e))))) (q (q (q (q (w 0x10ec27484330ea2 0x9dc400869d0e02 0x1ea417b80bf01ce 0x212428183e30fca) (w 0x262213bc1c7073e 0x1c0417f843b040e 0x1d4434e82d101e2 0xcc440d880103a6)) (q (w 0x1ea413b8305065e 0x74e42485030fca 0x9de177832f0f25 0xe7c12c81d3082a) (w 0x16d40d1800d1066 0x22c445a85b7038e 0x202c31088a283a7 0xc943d4810b032e))) (q (q (w 0x964160880084b3 0x21fc2148b81017e 0x3c23f425989d2 0xc9408542938a66) (w 0x1d3c5418012854f 0x1a5c0228259111a 0x10cc4ad869d09d2 0x74c0ea81cf03ae)) (q (w 0x341f187e50f52 0x22d445885b50b6e 0xb4407882fe8027 0xcb410386891092) (w 0x1ec37682ab039a 0x5bc140877d0d52 0x11e42cc864109a2 0x15c254842f0946)))) (q (q (q (w 0xf8c3f287a90026 0x22d42db85b5001a 0x2b2444640139162 0xcc417b80e7091a) (w 0x2d5c0e68833073e 0x1ec46286ed0556 0x6740c984d11002 0x1f943d485990b22)) (q (w 0x14c2db81c707c6 0x22e20b7c6410502 0x2aca0c9c39f0306 0x15d428b81930a62) (w 0x15a42cb8899111a 0x10a40b7814f0ab6 0x53e0a088b10b6a 0x21fc2148569045d))) (q (q (w 0x8ba0b7c8b109d2 0xa9a0c9c87f0852 0x11c149419d833a 0x1a54022819d1002) (w 0x143c55786850586 0x64c281843105d6 0x1ea40ea81cf1036 0x21fc21488b50fca)) (q (w 0x67619882ee8327 0x1220e9c44d04ed 0x6740e982ef065e 0x20cc00681a3073e) (w 0x13a443f816f0326 0x10a4009814f09be 0x342db85b5038e 0x1642009c8b10346)))))) (q (q (q (q (q (w 0x206a024c4e30aee 0xb6a0a7c849062e 0x22dc2af87e50f52 0x96c4ad416f911a) (w 0x10d459e8b550d5e 0x106a0c9c5bb0b6e 0x167c151419d8832 0x74e163865b0ed6)) (q (w 0x1b8409481bb0965 0x1b402681d30d8e 0xb1c32d8b6f00de 0x31c2d782e683a7) (w 0x157c5b7865b03a6 0x1ee20e9c2c706da 0x8be1718207861a 0xdb416381d30a0e))) (q (q (w 0x2c9a0e9c9b70fba 0x146c28f84290a5e 0x8ba0e9c1d30f92 0xdb416381d3017e) (w 0x1dc09441d38fba 0x1d740d884b2845f 0x94c65742598a7a 0xb1c12c8ba684ef)) (q (w 0x9661b6866516de 0x32bc49a822f0375 0x31c32d812902e6 0x19945b782c70a0e) (w 0xa142af8a0506da 0x1b2435b86e50566 0x2bf459c868f0d42 0x2dbc25681d3058e)))) (q (q (q (w 0xb9c1b6866502a6 0x2dbc0c285c906da 0x2d5453f41bb858e 0x6ec19280c10f42) (w 0x12b44ef81d30cb6 0xb9c332815316de 0x1a3a060c2c706da 0x12b40e986b715fa)) (q (w 0x6ee1b6866516de 0x34c192830b1089 0x30428380ab0376 0xb9c332815313be) (w 0x1a72060c2c706da 0x12b40e9856304b2 0x2dbc130836d0cca 0x25cc40441bb8182))) (q (q (w 0x40398003120a 0x1dc0b982768003 0x25cc14280b30252 0x1b9434786c9058e) (w 0x199425681d30d42 0x3045b7826106da 0xd2c1e581288007 0xc00381b1068a)) (q (w 0x16bc32d80010376 0x1a3c35086c90dca 0x30413081d3058e 0x2dbc1b68665095a) (w 0x61b686650ada 0x24d40d8853d0005 0xdb433280c1195e 0x199463c88c880e7))))) (q (q (q (q (w 0x445a836d05ae 0x1c0d887468003 0x1b2432d80730006 0x984256868f0b5e) (w 0xb1c4828b6f0cca 0x406081d306da 0xe5d784768003 0x1203bc1330c29)) (q (w 0x124424b838b07b2 0x24da001c2a10006 0xa742c940b3865e 0x6c631282aa8183) (w 0x24e049809908d5 0x198a0ddc1850cc1 0x10fc28b41d3830a 0x1446828a8e845f))) (q (q (w 0x1bc0278071009a 0xc5c3dc425980da 0x1f2212cc7dd04b2 0x166421485670ec6) (w 0x9de04a8099164e 0x9dc3f0839f0279 0x1ec401b82bf060a 0xc643dc427784b2)) (q (w 0x1ed213bc2770f5a 0x1f42103c277040e 0x9de3ec87e50c3a 0xc4c3dc4207840e) (w 0x11b2103c2070f82 0x19d42cb4285886e 0x2563f280950132 0x2d6a04cc12f00d5)))) (q (q (q (w 0x1d4c3ec412f840e 0x189c30e87cd0faa 0x2c3454787e50ab2 0x1340278a650aea) (w 0x1c4037806d00a2 0x281c33c8276853b 0x81c132829d0fc2 0xcd446c4095812a)) (q (w 0x9de09787c084cb 0x24a14ec94b0fc1 0xf1c1038a3b0b7a 0x14454787e50f72) (w 0x1bc0278071009a 0x17fc4fd409380da 0x189c3da87d5010e 0x252c32d87e100e6))) (q (q (w 0x166c09787c1057e 0x1f642e082cd009a 0x1ec43dc83c70c3a 0x159c14e407384b2) (w 0x1f2430e87d9161a 0x2a3c04987c500e6 0x13c038804d00a2 0x2543de806d00de)) (q (w 0x1ef43dc83c704ee 0x992026c7e5012a 0x1343ee404f857e 0x13401688e4809b) (w 0x13453a8044805b 0x1462b78a4c808b 0x1aa036c67914b1 0x8fc09a812b091e))))))))) (q (q (q (q (q (q (q (q (w 0x2e4c428406f848e 0x19ba038c84f10b6 0xcc4934073859e 0x2e5a018c7950062) (w 0x1472019cac10286 0x39c600839b0886 0x2d4440640938a6a 0xdc1cf881906be)) (q (w 0xc9c53e40958126 0x255a097c80d101e 0x20544a588190c26 0x4bc46f88131396) (w 0xbbc0e38143044a 0x254049880d0662 0xbc406c80bf006e 0x203a097c0950662))) (q (q (w 0x134018880d0cd6 0x201c1b885a6826b 0x614121864f02ce 0x199433082630bbe) (w 0x13440d861d102a 0x206c31885670062 0x203407e8811026a 0x24e0978093006e)) (q (w 0x60c40a89cb1025 0xbbc29481c71296 0xcc404a80931032 0x26542054093806e) (w 0xd7c1798664812b 0x24c18b839f108e 0x77c06c412f85a6 0x272c0c18840826b)))) (q (q (q (w 0x251c17780e3038e 0xbcc49741678662 0x30044218167108e 0x1a6c01182ec840f) (w 0x18ec22f883f0c66 0x966026803104c6 0xbc405f85130956 0xbcc4ab8665024a)) (q (w 0x212441d80fd108e 0x3004103894b062e 0xc5c19883e3025e 0x252c42140938126) (w 0x962097c39f02ce 0x255c33281250bee 0x81c41d80fd1092 0x211c1f18c0105e6))) (q (q (w 0x211c332835f025e 0xb4c1794167825e 0x101a097c12f02ce 0x59e1eb8355051e) (w 0xd141a6814715b9 0xd44ec852a828f 0x14a40c142078062 0x27ac2db4259873e)) (q (w 0x177c1cf82ef038e 0x996601833104b2 0x68a13bc3890041 0x19ec19882771996) (w 0xa3e341857504ca 0x2fdc5778b0715ad 0xb341e3861912ae 0x332c0bf83a90afe))))) (q (q (q (q (w 0x9e402680310346 0x3f41f18459000a 0x694097819105a6 0x44423e429d84ca) (w 0x446299852d001e 0x116414e82770009 0x19ec14789630222 0x9de0d282650662)) (q (w 0xa5c1aa82410275 0x115c22c800507ae 0x454615429d8712 0x9043238c0f0276) (w 0xa5c1aa8237048a 0xe2401b833107ae 0x1427781108483 0xa7412081118d06))) (q (q (w 0x4341784241834a 0x327a086c5330a5a 0x14cc08a847b0756 0xb4c198839b05e2) (w 0x194c20082f08543 0x11f423a81150972 0x44415b82a109e2 0x9040d285330662)) (q (w 0x2f8c2a64111801e 0xdc19885250f06 0x6940078241034e 0x1ac0ef82ee8483) (w 0x1932151c39b0543 0xa8c27882930972 0xadc120811501b2 0x44422b8459000a)))) (q (q (q (w 0x69c0d28277001e 0x95453541118662 0x1b9432d89f7069a 0x295c03d80b1015a) (w 0x29e447d8b8709a2 0xc416689c9078e 0x25ec4034241809a 0x1c52b425590a6)) (q (w 0xf1c1208b8709a2 0x1e4c12a82cd1392 0x327a12ac04d0062 0x95422684750962) (w 0x13c4007853301fa 0x2684258855084ef 0x113412a429380ce 0x46c14984750547))) (q (q (w 0xdc19880fd04ee 0x3c299812f0126 0x32e423a427789e2 0xf640b3829d0d06) (w 0x3c27882770712 0x9de03485330662 0xa4e0338cdd0a59 0x9606c80250235)) (q (w 0x4241c482a30525 0x1a413b867b051e 0x24c01b833101fa 0x4441328533025e) (w 0x9541ec829c8213 0x24c01b80fd089a 0x13bc4b14277825e 0xf640b38683000a)))))) (q (q (q (q (q (w 0x2ecc1208c5e8527 0xadc3228410853b 0x90e27a80050486 0x14b2153c4ef067d) (w 0x90a155c0f90b0e 0x11d4149829d054e 0x3f400f81ad0892 0xb4c09780930662)) (q (w 0x4241cd82770556 0x90e29982650222 0x1dfa045c5850115 0xa4e155839b0662) (w 0xa9e3bd867718bd 0xec41538c1100d5 0x15d414782b7080e 0x59c16980370526))) (q (q (w 0x90c012808b000a 0x14cc13282770556 0xcc408881090736 0x19ec04a408b801e) (w 0x192420340958346 0x5bc44c41098816 0x25408483b10cee 0xcc407e85750223)) (q (w 0x175c1668bb282cf 0x101c1ad83b105fa 0x9a4139826f0176 0xbc41778c0d01c6) (w 0xcc40b3852d01de 0xb4c299812f0126 0x19ea0b3c08b04ca 0x101c2088cab0c86)))) (q (q (q (w 0x1403582b103be 0x47c09080f901c6 0x115c22c846f004a 0x994299833102ce) (w 0x8dc0ff829a823f 0x116412a80050476 0x27243284121889a 0xd545d94167859a)) (q (w 0x9a42ec89eb02ce 0x15d42c484d905de 0x190c1fc8121021a 0x4bc01b833101fa) (w 0x24c169808b034a 0x9cc1c64121857a 0x59e22c810d05de 0x1408683d70545))) (q (q (w 0x48420481670b12 0xdc19880fd057a 0x694045812f0126 0x69c03580370b8a) (w 0x1f40f1411f823e 0x46c07182a080fb 0x101c15b867a8243 0x3e400283d70816)) (q (w 0x3f401282550242 0x4d417741218662 0x4840d3806b05e2 0xcc4226845708b2) (w 0x14cc0978093006e 0x1754627412184ca 0x9cc23d84290756 0xbbc606810f038e))))) (q (q (q (q (w 0x14cc198852d05e2 0x4d6090811f05a6 0x101c0b3c35b13b5 0x19413782690176) (w 0x1f419882f70116 0x1354087847505ee 0xcc407c85891472 0x47c1698533006e)) (q (w 0x1f609a81210116 0x63c00e81670b11 0x9a40ef8407004a 0x38c177806b04de) (w 0x14cc198807d0236 0xbc200ec1350116 0x6942c48a39022a 0xcc408f8135003a))) (q (q (w 0x14b200ec08b0a66 0x3f407c82110546 0x17fc650407d8a66 0x43c4a085c50212) (w 0xa7412a844d0a5a 0x43205dc53301fa 0xd6c05d8255089a 0xcc407e807d0036)) (q (w 0xb4c0978093006e 0x7c00e80670116 0xbc40e08265035a 0x12c4676401b8662) (w 0x252033c4290972 0x11ec23a811509e2 0x444278875a80fb 0x3f4033807d0b8a)))) (q (q (q (w 0x2d7c29285750a66 0xdc19881c10036 0x7416982650116 0x1a401b81e3038e) (w 0x6e19882ef003a 0x222c45082cd022d 0x44c3328071112e 0x22c00d838906be)) (q (w 0x6e169812f04ca 0x4e451859b0025 0x1a1a00ec8c310b1 0x19e4c8888b075e) (w 0x103a038c04d1195 0x256a03ec04d0062 0x134471408b809a 0x256026869c8127))) (q (q (w 0x1a8202cc04d00b1 0x13434740bb809a 0xc4026807a81c7 0xc4026869e80f7) (w 0xc4026869081f3 0x13401888c68213 0xc402686a8821b 0xc402688c4821f)) (q (w 0x45601886808223 0x1a1208bc0310d11 0xc4345411b8062 0xc40268a56823f) (w 0x4be01885188243 0x2b5a09ac0311015 0x1c420b3c031009a 0x134582416f809a))))))) (q (q (q (q (q (q (w 0x134556418f8062 0xc453741a58062 0xc407041df809a 0xc433940e1809a) (w 0x8460268a7283ff 0x2b2211bc0311505 0x13459b423b8062 0x95602684d68487)) (q (w 0x99602680311681 0x7ba0bdc03102f5 0x1d3a0f7c04d0062 0x1d42134c031009a) (w 0x25a137c031009a 0xc43ae40978062 0xc4026854684ef 0x1340188a46851f))) (q (q (w 0x23e026808e8527 0xa6e018804d1371 0x2eea14ec04d1755 0x13436542a1809a) (w 0xc45aa42a38062 0x13401883c2854f 0x134018894c8557 0x1340188d0a8563)) (q (w 0x6e601881b88567 0xc7215bc0310da1 0x95a160c031009a 0x1345bd4257809a) (w 0x13401881488587 0x74602681d08293 0x238216dc04d152d 0x13429b42e7809a)))) (q (q (q (w 0x134018860485d7 0xc6e0268c1885db 0xc76018804d16a5 0xc9e018804d1175) (w 0x78201dc04d0075 0x1340b041e1809a 0x1341b541618062 0x13401885a6867f)) (q (w 0xc402686f68697 0x13401885a886d7 0xdfe026860c86db 0x172a1c3c04d0865) (w 0x19aa1c6c04d0062 0x40a1cdc031009a 0x102081c031009a 0xaa2020c031009a))) (q (q (w 0x62154c04d0062 0x294a00cc04d0062 0xc40c943ab809a 0xc4039404d809a) (w 0x1ce086808a8063 0x3d20c9c1150115 0x109404543af8332 0x21121e1c19f0332)) (q (w 0xc2651f88170612 0x229c415830d1081 0xf660ee80b28797 0xf961f7825b011d) (w 0x4421fcc0e502c9 0x334c46944018dbe 0x103e041851a8817 0x22a200c401090d))))) (q (q (q (q (w 0xc54476441586da 0x106e3118110862b 0xad2212c0bb0dd9 0xc8c4ce42b5866a) (w 0x10b622d89fe8647 0x19c428b8cc3120d 0x1874429440b8816 0x102e298840a885f)) (q (w 0x432219c61d09b5 0x15ec00981e10c42 0x21744b289ab0092 0x22642058801064a) (w 0x21fc419894b1146 0xd7c5b64449916a 0x25433884ff022e 0x166c5d485df0cb6))) (q (q (w 0x11242ab88a30026 0x102c400832512ca 0xba441988a30492 0x252c45a889910ba) (w 0xfec3e38ca48493 0x19c400183a107fe 0x252c00780130bbe 0x177c009400394b2)) (q (w 0xc1248091001f 0x102c025894b1162 0x190445e804c8007 0x204427481d5007e) (w 0x136192861d10ea 0xe1c12d875f06d5 0x24cc54382e7032e 0x15e448586410c4a)))) (q (q (q (w 0x1874311887509d2 0x1fda048c04d040a 0x15e45f241978c3a 0x1f1a173c61d0493) (w 0xe1e1d083ff07f6 0xf8c048833d05cd 0x2440a081828123 0x12c0cb804d070e)) (q (w 0xc56185c30816 0x6c2026c94b14b2 0x13a443a4091852a 0x1b9c04886410c3a) (w 0x18944738623021a 0xc940cb40918fb6 0x10d404540918122 0x18cc5ff8ba9021a))) (q (q (w 0x22744738631064a 0xb1c04888790ff6 0x65e21788568123 0x126c0cb80911585) (w 0x60c33881410bbe 0x102c4a583e300b6 0xe1c338405b8006 0x12c2e1804d0bbe)) (q (w 0x126c2e6842f0b9e 0xc4a5840b00b6 0x2ea40b7409194b2 0xc940988a87058e) (w 0x215c449890b0c62 0x21e43fd889d0d26 0xc02d849b0122 0x252c561894b0816)))))) (q (q (q (q (q (w 0x1dc0c1405b8006 0x9dc165838c80ef 0x22c04a80bf022a 0x10ac0e781d70a3e) (w 0x18c45ff88fd0852 0x21e444e8693150e 0x177c0a080b7009a 0x2b0c03b8c530306)) (q (w 0x252c001805b071e 0xe4a580030936 0x3a404383f70065 0x29644698603145e) (w 0x1a4a019c94b18a6 0x300c001404d8866 0x1de0748c9080b7 0x111400f80870449))) (q (q (w 0x180c07480770a3e 0xe001805b11a6 0x7e06380cf0325 0x22a02dc43b0b71) (w 0x44c4e640778546 0xd408840919116 0x111c42f40b78c12 0x51409341939072)) (q (w 0x5cc1b540a7814e 0x19dc01a86310a82 0x29417e41458af2 0x1824318810c8363) (w 0x5e2b58016844b 0x23f214ac19f0b25 0x1a9a173cbb51712 0x193c1334387866a)))) (q (q (q (w 0xa26162828884cf 0xc4c1de8b9d1275 0x25405283c8871b 0xb8c5c589d71436) (w 0x2f62052c313058a 0x1afc07a43c983e2 0x329c08782d107ef 0xef448d86330792)) (q (w 0x7d41dc82fa85a3 0xfee67a87ea83eb 0x199409784a70541 0x4be4ec85910cc2) (w 0x30821ffc42b0b69 0x162c103443380f6 0x162c092836a840f 0x110c06f806a86d7))) (q (q (w 0x311206fc5170a36 0x98404585b3046e 0xab637382ac84c3 0x268c0cf81a115d1) (w 0xdb435882e301c2 0x2a4c1f683eb0046 0xc7c1f18899061e 0xd84163833d112a)) (q (w 0x10d60a882c2861f 0x17e02f82cf05f5 0x4321ddc3bb0221 0xc3441e444581e6) (w 0xd2a224c827112a 0x309c3fa444d8c62 0x225441e831908a3 0x108c03a44598892))))) (q (q (q (q (w 0x1d62868513017e 0xdc3fa83191079 0xd7c03a843710e6 0x44c22483050cca) (w 0x116444088950cba 0x1c64060442390c6 0xf9c03a8059086e 0x1994182835f06f6)) (q (w 0x2d3433085ed0bee 0x197408984490846 0x20f203ac4591102 0x225403a880f062e) (w 0xc5e487840e80eb 0x10221f3c5f70125 0x722204c2bf065e 0x7fc32d41c987ae))) (q (q (w 0x122c24080988847 0x91411f806f000a 0x26616288fa80df 0x29e45c180f100e1) (w 0xbe01780da8893 0x37a06dc22f081d 0x13e408b40df845e 0x5c4094865b0d8e)) (q (w 0xb8c0088347018e 0xb1419c84bb13e2 0x1442008c3b306c2 0x3cc08240c5818a) (w 0x2bfc1a54129832a 0x239c0cac63102e3 0xb3410b422f95de 0xd7c1db83451526)))) (q (q (q (w 0xe9c33f85fd0ce2 0x22641f1830f104e 0x218c4a5808c842f 0x8b41238851042e) (w 0x175a10bc899111e 0x2264447808d0bfa 0x2bbc1a5408d842e 0x28dc4288aff11ce)) (q (w 0x23444b88990c62 0x2bbc0b84217911e 0x19dc2bf857d02e3 0x1344a583da8673) (w 0x214419c88970cee 0x223c10b83b11132 0xd2c12f88fc809b 0x175c0a085df0cc6))) (q (q (w 0x184448d857f144a 0x23444b861d1126 0x223c44c804d048e 0x13b2026c2170762) (w 0x172430f408d873e 0x85e3c788931132 0x26442b6825f00ed 0x5c2e481bb12e6)) (q (w 0x225c41e889911ee 0x2343c24017842e 0x23644c80171122 0x85e28984370181) (w 0x223c0468171112d 0x298409589f482e3 0x2dd4468824500de 0x5c44881c911e6)))))))) (q (q (q (q (q (q (w 0xcbc0f1412b8712 0x78e1c482f505e2 0x226447b863102e1 0x5c6447883d10a2) (w 0x1540a8814d042d 0x98c37787150702 0x44c4ab8665042f 0xbc217ac8971102)) (q (w 0x1bc04188d10436 0x17542eb84d3092a 0x3a40f1406f8712 0x4ac249806f13ce) (w 0x5c448804d02e2 0x18c4319810d05ea 0xb5c1f1889911ee 0xcf4447808d107a))) (q (q (w 0x226200bc63b02e2 0x5c026c8930c3a 0x270c3264017911e 0x23dc41e406f8baa) (w 0x287c3188afd0696 0x5e00b88271132 0x2362c180f90e4d 0x5c44b894b0099)) (q (w 0x5841088c22802f 0x75c0e7801908da 0x13a447f8bff03aa 0x223a00cc4370b36) (w 0x1d540a34017802e 0x4d41d58596809b 0x45e16581168257 0x852073c0e71911)))) (q (q (q (w 0x2514060804307d2 0x4d40e68260826b 0x1c6404a869700ea 0xde41bd85f700b2) (w 0x143a03ac01710c6 0x17dc11b8b61064e 0xff401241718cc2 0x6440b881ad0a66)) (q (w 0x21cc06080470b82 0x224c21484370862 0x17dc02c87190116 0x203c199837906f6) (w 0x5c431866100ea 0x9641380fd125e 0x9428682390a25 0x19842fb80950d6a))) (q (q (w 0x218c508837906f6 0x9607e8881002e 0x16c203ac233028d 0x130c04641718caa) (w 0x94405683c2811b 0xd141a383ed07d6 0x2b616683b30102 0x6b61db8b9d1525)) (q (w 0x12b42548bff111d 0x16341f7836d0116 0xd941b183b70afe 0x19dc00b8863035a) (w 0x5c4318899076e 0x22c37f888e835b 0xfbc1b1836506da 0x2a4c1db81a1153a))))) (q (q (q (q (w 0x162c228801710c6 0x218c18788271132 0x48210dc1ad002e 0x246c1668241000e) (w 0x6b42c5883d0473 0x226400b8863076e 0x10e45fb8a128483 0xd8c1b2836d0116)) (q (w 0x9040d08a9d07de 0x6b42c58881076e 0x5c431821b1526 0x94458141ad9132) (w 0x25c1f486c50126 0xc4c41e4097876e 0x225400b8863035a 0x44c0128664835b))) (q (q (w 0x9616b8c27112e 0x4dc089c4fb0241 0x196408941378a1e 0x289c14583008227) (w 0x6c210dc6ad021a 0x5444bf41b18152 0x86c35881b101a2 0x15941f2838c8363)) (q (w 0x6c428785690b1a 0x44e49d891b0226 0x6b444c888114f6 0x225400b88630626) (w 0x29ec168888e8437 0xe5410d80e7101e 0x20f411380250cba 0x225400b886301fa)))) (q (q (q (w 0x6b442882d71132 0x18fc5f484ea804b 0x1540a881550b32 0x1b9c3778715070a) (w 0xfb4140836d04b6 0xcac16b865d07de 0x5c43181a1112a 0xacc5fb840281cf)) (q (w 0xde41f782810437 0x22541958899173e 0x90600b88630342 0x246c12080e7112d) (w 0x943fa81ad0cee 0x5c431889914f6 0x5c1138898804b 0x2264113802481cf))) (q (q (w 0x12940454025802e 0x6b6086821b13b2 0x86e18f867505cd 0x26c090c0b10241) (w 0x7dc37f82c5060e 0x22c2de81df069e 0xc7c10d80e713c2 0x18c408786db021a)) (q (w 0x944138a7b0c66 0x223c2cd801710c6 0x1aaa04dc899112a 0x1c0058b390be2) (w 0x18c4088831f0136 0x944138a7b0c66 0x223c00b88631132 0x39c33b409b912a)))))) (q (q (q (q (q (w 0x20f204dc8990136 0x94413809b035e 0x5e44c801710c6 0x2f0a012cbc90129) (w 0xd3c045409b8126 0x782073c591096e 0x2d5c19182e102a2 0xdd417141af83aa)) (q (w 0x12942c9808b02a6 0x77e18f8b6a82a7 0x212a017c02f0a35 0x335c31880b7031e) (w 0x34a0c7c5791216 0x1fc17181a1033e 0x63c42e886f06c2 0x1bac08d811f0d6e))) (q (q (w 0x13dc13b84fd09fe 0x228c66b890a81a7 0x754069865b0b36 0x34e31d81d7039e) (w 0x31d208dc1c10495 0x39421482e3098a 0x14c448c8517017e 0x18ec40088b7058a)) (q (w 0x271c006411f9066 0x63c63c811e831f 0x200445a863b1092 0x63e48c8800823f) (w 0x39417189211325 0x20cc162818f017e 0x200445a8313184e 0x47c458894b10de)))) (q (q (q (w 0x21ba08fc849116e 0x32c18e418f9892 0x20020e0c50d0a1e 0x2154435421b8656) (w 0x150a113cbfd108a 0x14bc5a34127824e 0x27f2120c51b0a3e 0x133c31b424b81b2)) (q (w 0xa42130c1f3124e 0xd4086428188c6 0x24ec422428b94f6 0x99c42c4291916a) (w 0x159c4a98913105e 0x5c2ba88b31112 0x99e14888b50af2 0x902148c3190fed))) (q (q (w 0xa7c45742d181d2 0x5a60da8168853f 0x5a0dac553002d 0x334445a42f18a96) (w 0xc0663c88b485eb 0x21ea183ccc11111 0x9ec453430f999a 0x4a6188812884f7)) (q (w 0x1692188c32d1291 0x14e4048431f863e 0xc9e32e86e28123 0xb8a04cc30d0131) (w 0x2c0f642ed85da 0xce62af844a83db 0x5a1b1c491002d 0x161400b43818932))))) (q (q (q (q (w 0xeae24b8016870b 0x5a1d9c587002d 0x4cc00b41398272 0x4b609680168267) (w 0x5a1dbc549002d 0x153400b413b8276 0x5e2a880168787 0xea14ac56d0529)) (q (w 0x1724033403b8592 0x67c0cc807280cf 0xf9629a891e87b7 0xd044f28ceb0785) (w 0xbc4663801687d3 0x100e2b4849c87fb 0xe161d983850009 0x442091c1230785))) (q (q (w 0x46a1d9ca7b1236 0x4ba08dc35b052e 0x3b408d440f8af2 0x112e2ba83c28237) (w 0x2162185c30b0ff9 0x4ec1e1445186aa 0x116e099801688b3 0x181c4908907070d)) (q (w 0x119e33c82bf1742 0x8ac0df840d00c5 0x13c02382bf0b82 0xd54000883480c7) (w 0x8ac0df840d108e 0x13c02382bf0b82 0x2074138845d00c6 0x11c15f822b037e)))) (q (q (q (w 0x1db418285c1009e 0x18e2448309108a 0x20fa0dfc2370a21 0x1e74180845d8c3a) (w 0x18e422806308d7 0xc1a236c939108d 0x2f4c00b4285850a 0x15642ef838b06c6)) (q (w 0x43328663106a 0x207424489730796 0xa121c5c84706be 0x12d43e3803d1512) (w 0x119c48383a109be 0xc2418282bf0716 0xc3c422876d0912 0x2c2c1e5403d80c6))) (q (w 0x6441d80031512 0x21143b6881d0912 0x11b441f8063061e 0xd7c422803d0f3a) (w 0x33 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389091381),(1,1139539912636825793),(2,13825851550),(6,16107700350),(7,16108068990),(8,242663451667115121982413660213),(9,16107159660),(10,423388948212629581),(11,13557252186),(12,1044939029478842422),(13,905329640121507961),(14,12483231795),(15,25692477869176789232009237),(16,9445602263834016809135),(17,8523096095),(18,22971509232235398490660882),(19,53881774465043),(20,1053958869426716765),(21,1067471873238204571),(22,23576857594774246886965257),(23,76473229033234568840495257),(24,218257487749171),(25,9335110964320407085237),(26,8523595823),(27,905329640121639065),(28,1135035763185762397),(29,25390246369237135664635928),(32,382851602958426140),(33,145140366901257),(34,2804229382568962916361),(36,62128581730383),(37,13423018121),(38,400218920854903678837517294263458528026647),(39,8892235973167320187033),(40,68725181661261),(44,224855228514332),(45,97926607328967565196673060),(46,69276413870139),(47,486422848375021603),(48,138554572963942),(49,110512998654006),(51,1135023667752558628),(53,13691617436),(54,139104396075201),(55,8892393622248250474672),(56,31132717844420014532444178),(57,2878034374362090684444),(58,405663438806768332667537969678156092948503),(59,4685954921666749644828),(61,222656339492894),(62,572025879333871646),(63,752701396206807393104721936416),(64,292766415130648598),(65,959373385405841557),(66,83571340419129),(67,959378883769442473),(68,70125113998057620156784793),(69,213310356422684),(70,4649007398022866649118),(71,37479504587904174864564252),(72,1135023662652153929),(73,216059135492124),(74,217708402933788),(75,2576088871842822427437637581389852),(76,66524144902191),(77,33852911673072115048087580),(78,129758144192675),(79,1080947481573720121),(80,139104060137653),(81,13020446739),(82,2454379558940440993847502956830748),(83,1270046982769172501),(86,27203635139195325370531895),(87,8389533787),(89,869297544567791780),(90,138551351017535),(91,14462819362624118571073),(92,106663500800149),(93,222656205258780),(94,7158151941202839290006),(96,12396716471273719922720),(98,3615944689499939184691),(105,596745134237493448477690445861),(106,683368291194011359987143745544),(107,873787398689071253),(108,873797844385079445),(109,972894630990749858),(110,53881774563364),(111,972894630990676130),(112,235235811431389330084093952053),(113,220457182003228),(115,14315114805644510109740),(117,810737553594581141),(118,116558635663509),(122,1252017190694215698),(123,129758144340163),(124,220457316237342),(125,954869236425367636),(128,55617229322867031479206024),(129,4686036011200463429685),(132,224855362748446),(134,213860246470686),(135,217708537167902),(136,215509513912350),(137,1416266120266984956979504511152581274356662296),(138,213859441066002),(139,1787965339506991138),(140,128655746392158),(141,70729982713722604927254677),(143,959369533423845400),(144,1683633134489633651598983107379223),(145,14898905115),(146,8523579471),(147,5719872268765808202900952330764306),(148,292764214429425684),(149,2292145040911976372506883701047320),(150,87421711769690),(151,4686035996358868467764),(152,51683153649689),(153,102814874558554),(154,3746884550143671331940554835161479307038326808),(155,1866192156918973324632106576576532),(156,102815008776282),(157,873801142919979098),(158,76473450290566917829034137),(159,8456388658),(161,11476992165),(162,314467903212952448738546630710),(163,85232590976020240381853719),(164,3984960637415683489810),(165,4899495972),(167,92367433441337),(169,960669882640544997409114390560),(172,810740298816208948),(174,112162871017627),(175,140754468823227),(176,36574175498446683272290329),(179,2576175527645535452019188964753432),(180,1182062007975449688065839053446148199844896786),(181,252231819058225183),(182,139101912703085),(183,38386272807148185243189276),(184,54431530131476),(186,8892389092256921264297),(189,1765463286167887918),(190,3680028592285670980589248279334514784429506594),(191,16107864148),(193,139103993036956),(194,15704498285),(195,864794495098929322),(196,954862088324022309),(198,53880633597987),(199,16107700288),(201,900825487113936968),(202,4686036001304455921692),(203,131953878622266),(205,3136239257294674796552),(206,4631060530),(209,16913399934),(210,210473382687559193589367160860),(212,954832398624464987),(213,58035486844501409379057812),(214,314474551788334381752276746270),(215,960678044660903980065978990633),(216,1582188900030353879593198985347093),(218,122059347935322),(220,2271862631913230450842710829137945),(221,15704498268),(223,1751946988854984724),(224,27808430166948362624114706),(225,1400999),(226,8389410861),(228,113262651236539),(229,463899901496205347),(232,7869763114865550529410070061744152),(233,15704498236),(237,901257829432726516781994573860),(239,544971292596912173),(240,213312839983132),(241,7121285485099551572116),(242,128651384258663),(243,1139522868662984858),(244,3615944675205281366052),(246,1468230108203786275),(247,2089281330794276368109256260681746),(250,3800322043949963690031),(251,10846928735012546469922),(252,10847144907794660253730),(253,10847144912193109418018),(255,26374594578),(256,12885884991),(257,11678310562),(259,4686035996358868467736),(262,571992890830946335),(264,216060276678700),(265,109957538865224),(267,7869852257732271217922475263737908),(268,1917048),(269,684616420713570361),(270,3136320327037581959197),(271,864723567806701606),(272,1135039061720694877),(273,9298113881829974696000),(274,14352138903129663479854),(275,12886147129),(279,69827377815611),(283,213860716535842),(284,38385682434772784312991768),(285,216059739791394),(288,130306423668884),(289,28714792440736857998065692),(292,102263105044571),(293,4077244706686494667585091468992662),(294,116560715481151),(295,14295834772),(297,1342130966160039973),(298,1765463285496799278),(299,309517654434360799269449203749),(300,1139539911294492825),(302,1058449279075770522),(304,906210194052764332745143205923),(306,117570913942362951726284822),(307,9298244509866654629953),(308,3136257270044453732370),(309,139104328614076),(310,1067456478330593434),(311,2804202359321729925138),(312,103915929772194),(315,218259165700130),(317,128655746220089),(318,382836208453320729),(320,3800470676482770198537),(321,1135017065582338117),(324,252231819259666454),(325,1751970080344358977),(326,918840439607877786),(327,1906771832616264286537480967405586),(328,684613670659366967),(329,69825901322325),(330,68725785501725),(331,103366643802266),(332,138554169606253),(333,2576143350272859847990536810676254),(334,31132976175410885589000222),(335,138554572267644),(336,32946032777861764011687964),(337,213863535304734),(338,563012080727597097),(339,26106159122),(340,1382810917751375450865148953837598659557130258),(341,1765453939111059511),(342,14315177831297999798312),(343,11216124835161333678124),(344,38387527320874626991898654),(345,38388006886666654089330732),(346,65289410719595254026281108),(347,25692736060538478311809058),(348,12886425663),(349,65975060226089),(352,3136270787441479450649),(353,22971952030670855738851356),(360,1067470222695768221),(361,117111478722713),(362,10182981076687983411221),(364,527423212342124842519923957810),(365,37480832969676653955743772),(367,1135012671696379958),(371,463906499908272173),(372,102266662010931),(373,14499649805324154191925),(374,27808430166957160193761330),(376,14899822682),(377,138552692940854),(378,105565196894265),(380,918840439003750548),(384,12080627769),(385,571989591960371222),(387,116560312827961),(388,12080971833),(389,684613117883637813),(391,109963242963001),(392,4464440851152645595156),(394,3800308532600990146585),(395,972894631259185314),(397,22971509232241996432949276),(398,3136257265096450080786),(399,544997681681309741),(400,382851601817575460),(401,544964695325745172),(403,128657088553020),(411,7859177769894965215396),(412,3680006817038777239257711377067613293386104853),(415,1769956439361036347),(416,128657827389637),(420,815247751231381667),(421,38388006922696549210505244),(423,6577430605),(424,1053947876122378273),(425,6166129846188831387078019269328925),(433,129206375243866),(437,38386789261939053515161646),(438,213861387345950),(447,14315182349742510612508),(448,129206240960602),(450,14966702170),(451,77378373745322217379700889),(453,1135011022026252342),(454,4686017981408791199799),(456,15705210964),(457,112162871140533),(460,15704948788),(461,68725584338968),(466,139101912670389),(467,140754468823221),(468,16107651130),(469,129206509461594),(470,116561655349317),(471,10256682457101842440210),(473,1765480877280182318),(474,16107372568),(475,122609170866266),(477,14462598670297579577390),(481,14899429466),(484,36573806365389781033361430),(485,128654940913721),(490,98530848909374491195924546),(492,869297544567791779),(493,2878034384807585480737),(494,50033483849759),(496,925750),(498,117111747322009),(499,1769983380348567580),(500,8633990565534805172314),(505,105565196378164),(506,128655746392128),(507,1787945546351304722),(508,7859159740101682217113),(509,864783497633407033),(510,111063157874778),(511,59380205166659),(512,32039412254177979615526942),(513,46734747344921),(514,138554572243047),(516,77380144655278989490167977),(517,1139539912636768409),(518,12819161250),(519,4686035995259289731124),(521,116556621914166),(522,3505223674517482881052),(525,1765480880501276702),(528,70729023446991526160711733),(529,216059538194450),(530,167680623869980),(534,129206509404355),(535,102263105134650),(537,38084041293694983679098910),(538,22971952030670855738851349),(542,12175328522440708546626),(546,14351918200356623032343),(547,69825095802935),(548,21103583714413311185912600431264325657),(549,10335543386),(550,4686036001303449288732),(552,855787294702895162),(553,1468216364308684866),(554,98966449619093),(556,999905782454829146),(557,111063225049178),(558,8523751478),(560,423378501912535072),(564,69825095778335),(565,1080962874736058422),(568,70125113998057619821199513),(569,105561639927871),(580,12886376505),(585,132506923262125),(589,16107167864),(594,6308864032),(599,138552693211229),(607,1648379043383132191),(608,68725584134173),(612,68726725189715),(622,1135012669415194657),(627,92367097372725),(629,12396716465226540220488),(633,68725584076845),(640,14757800629119163580434),(642,382836758209134611),(650,131954281275486),(657,7416419872882147139732),(659,414377899526168605),(660,106115020071065),(674,46734747541533),(679,69825162633241),(686,50033483989069),(709,8523579423),(711,68725584175133),(714,10625896578795964694552),(721,58830784872486),(725,58829375463459),(743,12080971835),(754,131949852074093),(757,12483084382),(760,46733002711075),(761,905325783575633975),(762,13221331051),(768,8855274886488088051750),(772,69825095802911),(773,572023676820955167),(776,1058448727709048926),(780,16913399932),(805,8456601668),(843,3252489),(844,68725584076829),(849,14647120164676906270738),(850,1139539911093215405),(855,274750365541539848),(857,3219733),(858,3252501),(860,3350805),(861,3186987),(865,3186971),(866,3219739),(873,3219749),(877,3252519),(878,3219755),(895,463921344321953817),(896,3252549),(898,3187015),(900,3252551),(902,3187019),(903,3219821),(912,292764765661798420),(914,16107601972),(918,1966134),(928,138546921701468),(932,8389140525),(934,30789882634260),(943,544968543952085028),(946,68725181521973),(948,69825095753783),(950,98966248038457),(952,59380540481577),(953,463906499706937385),(955,1135035763185582140),(963,6936818014670272815186),(964,116561655300165),(965,1157557611157856458),(966,76471457988114277001216073),(969,11275321414),(973,7248633924),(975,105565599555678),(977,8389484612),(979,128651317190724),(981,12483723315),(983,81919790981188),(987,8389484635),(989,571989592027619366),(995,70124486750212318741995656),(1003,11274772533),(1009,112161730027669),(1011,7181082669),(1012,1135039061720531028),(1110,1135035757481656433),(1118,544964694386090003),(1126,68726725025845),(1128,869299194237984922),(1129,139104127639708),(1139,8523309087),(1141,292763114783580182),(1142,3800308533151081578537),(1146,140754468577483),(1147,8523276319),(1148,1053941277374947380),(1149,30790016974895),(1150,7248601124),(1151,53881774612516),(1152,562982392772861988),(1153,6912770084),(1154,8389353532),(1155,139101912703165),(1157,8523571262),(1158,14966317118),(1161,68725651284027),(1164,14295441556),(1165,8523472958),(1166,122608432963758),(1168,139104396091548),(1169,8523472928),(1171,6912786470),(1174,252231819259576340),(1175,8389533788),(1179,869297544769216676),(1181,69825297129527),(1182,8389492827),(1185,828761844487045181),(1187,1139516820946329748),(1189,16980517057),(1191,59380205264969),(1193,68725651284021),(1195,8389492821),(1196,414377900465627161),(1199,544971292999589924),(1204,292764765124861984),(1207,4685765759488022167590),(1209,8389484604),(1210,7181344845),(1216,8389484629),(1219,68726054035529),(1221,562985691509088281),(1222,68726657818665),(1224,8389484580),(1226,12818833502),(1227,50583239802953),(1228,15905603620),(1229,51683221053465),(1232,102265051635863),(1234,101167217483883),(1240,59380540547113),(1241,837761893560393765),(1250,698225990808482368784529850389),(1251,959372836052836505),(1252,69825297080375),(1256,50582904119321),(1259,544969643463712790),(1260,8389378077),(1263,270248416993779748),(1264,292768064398073885),(1267,132507057873052),(1268,53881573171253),(1269,1917027),(1271,544971293200973849),(1273,59380540809289),(1281,1080992565912658014),(1282,68725181423645),(1286,252231819058356271),(1291,117111613096084),(1295,8389042205),(1298,1085496715363246236),(1300,4464440855001540362265),(1302,92369178271801),(1303,959372835851509917),(1309,279255616248537126),(1310,14295834820),(1314,6107603017),(1317,51681408819221),(1319,5704925261),(1320,83418980899165915859558418),(1325,58830784667689),(1326,59378191736873),(1327,68725181472797),(1331,50583642480708),(1340,571989592027619350),(1341,8523358239),(1344,382838407678042141),(1347,51683154042953),(1348,14295793817),(1350,58829979541554),(1351,30830486434547406045691932),(1353,69825297129531),(1358,4685765761687313907737),(1362,46734747705364),(1370,30789480030244),(1373,1135009369202589759),(1376,1139515171880214698),(1377,131953475969076),(1378,13624737989),(1379,118761551651016),(1382,752701396169895885061033869320),(1385,1801489334609272867),(1389,69824290562080),(1397,131955623452756),(1399,8389091357),(1406,8389042221),(1407,8389091373),(1408,68726389317673),(1415,508953492304863273),(1417,8707921582792227905586),(1418,752701396169895883961522225160),(1420,15704514673),(1422,688313402259158521320900329490),(1424,737844302235972945069583220773),(1426,423388948615307290),(1430,14295867593),(1434,869297544567750809),(1439,486421748863377444),(1442,139104060276917),(1444,959370087072440473),(1445,139103992889500),(1446,68725651284013),(1448,8389304380),(1451,59380205002793),(1454,32946623168244965777489940),(1456,563000536661114930),(1457,8389451853),(1458,129758144192687),(1463,68726724976693),(1466,869299194237984938),(1470,8389533781),(1473,4685725226541284319257),(1474,69823149367319),(1475,571987942693027871),(1476,292768064398008357),(1478,68725584338964),(1479,51682751291421),(1480,292768064330965030),(1481,68725584339004),(1482,50583239802947),(1484,1139543212648120490),(1492,463901551501918253),(1496,128655343738938),(1504,68726725238869),(1507,1024077),(1510,139101912670395),(1514,68726725025851),(1517,562985691307679776),(1519,68725181521949),(1523,7859195713916340969522),(1525,846777897163497635),(1526,562985691710423069),(1530,11216124833512066236456),(1531,7315496992),(1532,490928097269751840),(1533,105561236906009),(1535,7248601156),(1536,959372836119945369),(1539,6107602964),(1541,9335137971623916118169),(1551,1000289404063883448084546781216),(1555,14295670937),(1569,139104060276923),(1572,131954281275456),(1573,7181205540),(1576,1062978717293699247),(1577,139104328974523),(1578,15704514680),(1589,131957099831356),(1593,102265185853589),(1601,954873080554692680),(1602,837768498012176421),(1606,138554169614460),(1610,954865387664900180),(1612,1966200),(1619,4464575970687882510377),(1622,16108044415),(1629,1053947878404251742),(1631,128654135779368),(1637,131953878622302),(1644,1135023666812919866),(1649,1080969472208781371),(1661,68726054101069),(1668,8389140509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460513 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64031863b0b85 0xe2c4a584888033 0x20fa00cc0191086 0x2bf450f803d8696) (w 0x19e4423891b0b16 0x207420384110762 0x642448309057e 0x15fc01e4285860a)) (q (w 0xe2e1b182f0807b 0x8fc122806b070a 0x20fc31383cb06aa 0x4f44238001106a) (w 0x122418482bf103a 0x21143b683050032 0xd5401e899486ab 0x24c366859515b6))) (q (q (w 0x287c1f18bc715fa 0x207409e8847064a 0x642448309057e 0x18c187876d060a) (w 0x1564103403d908a 0x69c01e40638af2 0xafc09e884700c6 0x1db418280190612)) (q (w 0xf8c422881d064a 0x4cc1fc43558912 0xd541428413007a 0x211c000883500c6) (w 0x207419283e3027a 0x642448309057e 0x2124422876d060a 0xf0a00cc84508d6)))) (q (q (q (w 0xe8c1c3403d8266 0x35c1c08016827b 0x35e099825d02ca 0x59600c830d0e49) (w 0x326206bc1a701ad 0xc2c41741a782ca 0x8aa142c0190eda 0x11c2e087c704e6)) (q (w 0x248433c813c8457 0x10a4544413d857e 0x122415f822b0f12 0xc141848285034e) (w 0x177c5ff889e84e7 0xc9600088588617 0xc6a139c2730615 0x16d42dd85a104be))) (q (q (w 0xd56072851e8617 0x25400386a30b55 0xf2c4c8825f0636 0x10a4215835513ce) (w 0x255c2b683070616 0x18c3308663178e 0x177c07e820507c6 0xc1415f822b061e)) (q (w 0xa140d3813d1062 0x6418688330912 0xd2a003c2730612 0x199447b85f90ada) (w 0x252c418813d8cc6 0x12240b288290c62 0x59600c830d1066 0x1754249836300d5))))) (q (q (q (q (w 0x5041b8881f0457 0x59a139c5f90116 0x198447e856d04be 0x18c447b810d04e6) (w 0x20c40318b630c66 0x1c07e83e31296 0x20cc0b282850912 0x85a003c019061a)) (q (w 0x1c1cc416586e2 0x2b0c00c830d1052 0x1e00c830d1066 0x106a139c57505e1) (w 0x106a142c62511ee 0xc9441743078c4a 0xeac0e443099166 0x4060e181008617))) (q (q (w 0x8620e1c3630ba9 0xd4039430d800e 0x2f1c31884f311ee 0xc3e45986990af2) (w 0x24a192c3810ba9 0x18cc47b811115fa 0x643188bc7143e 0x1b44598301105e)) (q (w 0x12240d3830d113e 0xfdc1814007800e 0x4ea00cc071021e 0x1b60998325144a) (w 0x20a09dc3630bb5 0x18b4242408397d6 0xeac17841a78ba2 0xf0c47a815c8603)))) (q (q (q (w 0x19a4336827505e2 0x1c8a0aec67f121a 0x90213ac57301c6 0x32b40c1838102b6) (w 0x15d433883c305e2 0x7240f3415b9216 0x180c099845b09b2 0x19da0f3c6710306)) (q (w 0xd8c656415b82b6 0x241c33b857505e2 0x56e485815d02b6 0x1ac28d81630ce1) (w 0xee41dd415d8c1e 0xc0e2bd81108483 0xc3614c88cd116d 0x206a1aacc27044d))) (q (q (w 0x19fa1c3c86f0652 0x242c40043a19242 0x21641af8a9c8747 0xd543fe80a10ce2) (w 0x22d410c85fd10d6 0x19fc1d343b9984e 0xe821dcc3b90432 0x4621d0c51f01d2)) (q (w 0x9ca1ddc45b0af2 0xeec15c8cbb1216 0x24842148ac50c96 0x19c433f85df0742) (w 0xae448542738cda 0xe9c2fe867e8743 0x249a139c2730ce2 0x42c078846300e2)))))) (q (q (q (q (q (w 0x228c0d089d1020a 0x84c43788011092 0x4162bc857b0aee 0x42e1fe83e90a2d) (w 0x84e13589210ce1 0xd041e1426b81d2 0x93c1394341802e 0x2b0415c424f84d6)) (q (w 0x42c28d426b8762 0xfb40cf80968217 0xfd42bf8bb107d6 0x27bc40042738232) (w 0xae413983bb90de 0xe541d2849f06be 0x9ce1aa83b9049e 0xe8c48589ef10dd))) (q (q (w 0xae41af83b904e6 0xeea139c24f072a 0xd8c17885750cee 0xe5415c835f0772) (w 0x9ce139824f074a 0xee413983a10775 0x93c1ca82b906be 0x67c04b87ee849f)) (q (w 0x200204bc0230342 0xfac1f680970342 0x13842bb8596812f 0x93e613824e84e7) (w 0xd021aac455142d 0x19406f434188aa 0x37a032c18304ba 0x1940b1839701d6)))) (q (q (q (w 0x37e28d806588aa 0x2f340ae826d0ce1 0x57656382f081d7 0x3aa0b1cac50bb5) (w 0x145c221806508aa 0xd8c036801680cb 0xbc4298835481d7 0x4620aec15d0786)) (q (w 0x9b6127815d0aea 0x9d62c984a504e9 0x2e642fe83631885 0xd560af82450cfe) (w 0x93c0ae838504da 0xb8c162843284db 0x23ac4f0815502ee 0x165c13a84e11496))) (q (q (w 0x21fc4cd81a10fce 0x20cc43782f5023e 0x9e41aa826d1156 0x19740ae8575070a) (w 0x5de19e824f0a06 0xd5608c826d8af2 0xe561f78a0d0219 0x21ac1cbc4471089)) (q (w 0x75c5fc85b68747 0xa2c05b808b03fe 0x2de09881a115b6 0x22c16d82a70b69) (w 0x1d7c5f381d70852 0x4c405b8837058a 0x1fc422387ec816f 0x19dc1f98193016e))))) (q (q (q (q (w 0x127c07b80a30912 0x1844338835f179a 0x17240bb865d04da 0x57c33f85fd0c76) (w 0xba05bc24f06aa 0x17f405b8531013a 0xe8c1aa815f0cfe 0x90c2d1402f82ee)) (q (w 0x7d403880c91722 0x9cc07e88a3020a 0x212416287e70342 0x21bc4e884e50af6) (w 0x13fc546853b10fe 0x167442482c50cb6 0x904079839480e3 0x2a1c0a9809304ca))) (q (q (w 0x212416280710262 0x1f9c43781a104e6 0x155c37f407190fe 0x20cc17a8070816f) (w 0x197408f8177049e 0xffc0824071805e 0x24c2fd80c90ab6 0x3f42bd81110e1e)) (q (w 0x54c222826481e7 0x166c0fa80b701e6 0x212416281df1146 0x684139800d0c76) (w 0x1c445a887f10de 0xbc41982f5023e 0xbe127865d02ee 0x574038c5750f3d)))) (q (q (q (w 0xff205bc24f005e 0x3ce48c8a89158a 0x2de01783a1016d 0x15d40d080c904e9) (w 0x1974079815d1002 0x77c06988330a06 0x341b082e312be 0x21bc17a82e910ba)) (q (w 0xbc05b8833116a 0x3ac5e6402f849e 0x57c33f85fd0ce2 0x2f340728212816f) (w 0x32629a83e50a36 0x14bc51e83410a35 0xbc12780b70192 0x2420e828e816f))) (q (q (w 0x46406480de8013 0x15e4017852f049e 0x26c2cb40b7816e 0x10a42ef864a8193) (w 0x2cb45e68a3d0ce2 0x2d2a05bc0b7005e 0x2e43f1812d047a 0x42c59683c318e6)) (q (w 0x10fc297851b016e 0x1c205cc02f147a 0x2dc1d080b9016e 0x20cc16c885c80e3) (w 0x1c412782e905ea 0x45a017c02f016e 0x13dc2ae40718592 0x1409c83c2816f))))))) (q (q (q (q (q (q (w 0x2e61898848800b 0x196a069c1b703ed 0x2fd41f640e5853a 0x2e1c07240f387de) (w 0x215c4218601059a 0x2212072c89d0b36 0x23ec15840f78b3a 0x45e3f3808a820b)) (q (w 0x24842da81410639 0xc74062411f8bbe 0x8dc04540c58596 0xd84590895e825b) (w 0x8ec2a24131858e 0x188c2f88111034a 0x4e618f862514f6 0x16620a9ccad0019))) (q (q (w 0x54a0aec3db0422 0x6920bbc67f074e 0x19d42f889e105ce 0x64e31986310afe) (w 0x64c671815f10ad 0x54c244867f113a 0x34561802f15d6 0x2bac561813902ee)) (q (w 0xbc00681770912 0x54e10e85448273 0x126c00681391891 0x2e242db4139801a) (w 0x10dc293415f8bce 0x5741ed84eb07da 0x25d40af82110116 0x25d408b415d8e2a)))) (q (q (q (w 0x444189815c822f 0x189c31782a3107e 0x57633a857f0afa 0x1bfc06085fb13e5) (w 0x1ec39887f906a2 0x15f42bf81090e32 0x6c409b415f85ce 0xb9c108815f01fa)) (q (w 0x210444d86330222 0x15fc2be815d04f6 0x18ec16b89eb0cea 0xbc1c8865d0272) (w 0x5740c9889a82bf 0x12241c889eb0732 0xbc09c863b02be 0x2c9208cc11907ea))) (q (q (w 0x1c62053c50f014e 0x120c27580d10d72 0x5761998c0a81a3 0x23f208fc11f0141) (w 0x47c0afc5e712d2 0x47a0bbc59d0342 0x20040ae881b14b6 0x16ac166885d02ee)) (q (w 0x196c4518849004e 0x47e44688ab0b3a 0x23e04780bb183d 0x32c2cc81290119) (w 0x1e4a046c1a10ad2 0x24c1028ca704aa 0x2124315808d011e 0x228c0d0815f12ea))))) (q (q (q (q (w 0xcf416b888d0cba 0x8b40e681bc811b 0x7c4120826b0476 0x1e4c40d84cd194e) (w 0x234400884902ba 0x223443781390c76 0x1964451859d005e 0x3cc19f86e8811b)) (q (w 0x212415c862b015a 0x18ec102885d10de 0x47c046888d12ea 0x22ac45181a10272) (w 0x4a6017811910de 0x1c1411b88ff03d9 0x13ec27c808b04de 0xd0c0de823a82ef))) (q (q (w 0x55c104820b02f6 0x32c2cc83f107da 0x5dc2b483650336 0x57c094881b0c56) (w 0x228c4ba859d0342 0x23442e8659111a 0xbc09c886f023e 0x1af2065c1191156)) (q (w 0x2b40bc80f5067e 0x217406588490102 0x4e408f84fb011a 0xbc446897510de) (w 0x21bc05c81191156 0xb7462540818232 0x196c165831d0a22 0x1f9c08b808d846e)))) (q (q (q (w 0x122441985f102a6 0x22ac2ce886f0102 0x20608c802f111a 0x165c0af86290135) (w 0x2b64468975171e 0x18ac04586290219 0x20040ae881b14b6 0x18ec05681990342)) (q (w 0x2b64468975171e 0x5dc047862b07b5 0x18a44a7878d0bce 0x18ec32e833d015a) (w 0x25d416b8b8f0b3a 0x7cc096408f911a 0x212415c821f05ce 0x25d4047885d00ba))) (q (q (w 0x2e3c45581391146 0x464446886f0102 0x2e4437405d805e 0x17608c805d011f) (w 0x1f9c2ce85f10119 0x1224419808d822e 0x21bc0408b8f00ba 0xbc08c888d1156)) (q (w 0x179c4b485b680bb 0x2062ce85990136 0xfb438a827f0219 0x67c0a880c107e2) (w 0x20041998522815b 0x20440d81910342 0x2fc43f80ad03de 0x18ec2bb88a30172)))))) (q (q (q (q (q (w 0x1642040c0a910de 0x2e3c4cd853f01a2 0x13dc31d82d70102 0x2a443783dd0aaa) (w 0x20cc0a9808c8103 0x143c21880810912 0x291405b865b0a1a 0x4e402e84f70aaa)) (q (w 0x2234455859d10de 0x17610c802f0232 0x2060d086e701e5 0x2a643084471075) (w 0x2b641d8769109d 0x1b14053c4f7014d 0x562b28014816f 0x202050c5fd0141))) (q (q (w 0x239c2688239021a 0x213c4e487730c66 0x20ec44183bd0626 0x15fc082408190c2) (w 0x214c18982cd1392 0x2e5401840b9907e 0xa744b740318cb2 0x43c10880310cb6)) (q (w 0x15f42bf83b305ce 0xc4c2cd86330cee 0xe2c5a240cb906a 0x7b40e688fe81a3) (w 0x3462ba80d0820b 0x1e7c09c805d0bfa 0x45e09c805d0142 0x46641d844b1275)))) (q (q (q (w 0x15d4192809d08b1 0x1c204ec5fd0cee 0x69432d81d701ba 0x54c2cd85f10476) (w 0xfcc318810f0222 0x46404e8473077e 0xbc08b848914f6 0x17409c85fd00da)) (q (w 0x196c11d811081bb 0x4662cd86310be2 0xb1404e83cd079e 0x218441b882110ca) (w 0x122402e813901ba 0xbea04ec02f022e 0x4c432d881d053a 0x44406586dd0b36))) (q (q (w 0x29ec48d80b90c66 0xa7205cc4890f56 0xbec4f488e70c62 0x208442588650b36) (w 0x1eac04080b9106e 0x45c244809d0572 0x172409c863b005e 0xb041d7409d80ba)) (q (w 0x10416d8bf70d7a 0x9c32d81490476 0xbf45d481530b36 0xb1417d81f311da) (w 0x134407340b98626 0x8dc16d84a70482 0x196c05c81490476 0x54c5d480270be2))))) (q (q (q (q (w 0x19740508833058a 0x166c18985c90c76 0x16e421c85fa8173 0x8dc15b872b11fa) (w 0xb6c47e40cb8b36 0xd941f640dd8636 0x293c06e40e7833e 0x7cc07380110196)) (q (w 0x2174173821f0ee6 0x228c2cd80b90572 0x21bc44688490626 0x18ec017865d013a) (w 0x4602e85c90272 0x4e42fe80d10ced 0x4445a820100ba 0x17f403683c2813b))) (q (q (w 0x9441b682ac8173 0xd841a283eb050e 0x15fc05c88590576 0x17409c863b0aea) (w 0x1c10088b510d6 0x211404e882f058a 0x22d410086770022 0x28402e40118022)) (q (w 0x242c42e409d8272 0x276008809d0572 0xa4c2aa858b0535 0x18ec2bc80a909ee) (w 0xa9c2db40a18b92 0xdcc21c82db0116 0x31c176850d04d2 0x301c2aa82c5019e)))) (q (q (q (w 0x2234424883309ee 0x172431d80a110de 0xb3409f40a9800e 0x284446884909ee) (w 0xbc32e80a9013a 0x46008813900ba 0xd431884170801 0xa6c00a850d0a7e)) (q (w 0x562bc84f70b16 0x15dc181402f8aaa 0x7c0b882e480bb 0x286062865a813b) (w 0x1af408880f50511 0x15ec0b585928153 0x32e3eb84208173 0xe0a068c6171109))) (q (q (w 0x31c28282e304be 0x37600883e30cba 0x2a941bf80c7054d 0xf1c0ad40e7886e) (w 0x32b208bc84310ae 0x37a08fc0110006 0xf40c140df8a5e 0x19428d403d83ce)) (q (w 0x2662032c11f0a5e 0x2cc0e38c5313d6 0x19600880650066 0x194059c5791995) (w 0x4459680868253 0x332c22a844a825b 0x47c096852f0a36 0xf2032c12900ca)))))))) (q (q (q (q (q (q (q (w 0x213201ec011071e 0x251a08fc84f129e 0x441cf89370236 0x29c36283068237) (w 0x15542bc858b002a 0x161808004802b 0xcf407d80150079 0x29e2e480650022)) (q (w 0x17c411941299996 0x19d4070834d06d2 0x1894561807b0dca 0x1eac0cb857d0afe) (w 0x26408c40e1800e 0x1c421882d113a 0x4b409180e0825b 0x4a42ba857f15d6))) (q (q (w 0x29c3d580b30b92 0x221a053ccad00ca 0x242c01e40b381a2 0x251c07688d10762) (w 0x29c19780650236 0x38666580a78022 0x29e416683c70099 0x1174026c61d0f76)) (q (w 0x43c07c86db0d92 0x15f42bf842f0c4a 0x117430e82908237 0x3842bc82050236) (w 0x15f4072411b814e 0x1fec42b83c70632 0x38408d8843110e 0xa032c0a700ca)))) (q (q (q (w 0xce008803301be 0x434053c1ff035d 0xa141e782c5117a 0x209440687f30312) (w 0xd433b80151076 0x78a06fca2d0c46 0x4446886a501da 0x5406f888681c3)) (q (w 0x184433b83b101c2 0x19401985c9067a 0x15e401e4015807a 0x44200accad002a) (w 0x188c312810d014e 0x1fbc4d98b83117a 0x173c40f8835100e 0xb42019ca2d0f56))) (q (q (w 0x19c40c182f10702 0xe7c66585750af2 0x19400a80330022 0x23dc05b82848067) (w 0x8ec21140a78aaa 0x44440881eb01e2 0x29e416683c70472 0x10bc312861d0f76)) (q (w 0x332c2bf857d15d6 0x19400a8033145a 0x329c44e403388ba 0x205442b82cd078e) (w 0x5403280331086 0x102c0084015995a 0x1962bc80a68067 0x3ea002c3850009))))) (q (q (q (q (w 0x5400880650066 0x29e1f0803d067a 0x190452e846503a1 0x96c0f08057042a) (w 0x1d7c0a886ef0706 0x182c0ea8323021a 0x441f1865d058a 0x96400840578c4a)) (q (w 0x203402b8824816f 0x3f431180650066 0x3740ff4057867a 0x17c411d85450cb6) (w 0xe3c06b40dd858a 0x234c62940d78022 0x29c02b80d781ae 0x50c2eb4057802a))) (q (q (w 0x442948b3511a6 0x20ec2aa836a81bf 0x15e448580350816 0x15c06b801107c6) (w 0x29c19e801501be 0x15c06f800680af 0x15e6568015014e 0x44205802f110d)) (q (w 0x15c00a803d0b92 0x177c2fa8a88814f 0x4b206bc8a50ce2 0xb1406b888711ee) (w 0x441c78015105a 0x35e02b80a71086 0x21e40e388ff110d 0x35c00d8b35138e)))) (q (q (q (w 0x15c05388a50b3a 0x5202bc0150022 0x19412640a78066 0x35e2bc890b1392) (w 0x13440f80dd109d 0x43c37786c50db6 0x18945c3810d0222 0x35c102804d8c46)) (q (w 0x15c00387ab014e 0x196c07382a881af 0x1414527854501bb 0x201c40f875f0642) (w 0x35c2e78c85192a 0x15c00387ab0cba 0x35e053801501fa 0x6941b481d713bd))) (q (q (w 0x189447386230be2 0x20d440e883b1502 0x15c00380a701ae 0x35e298810a814f) (w 0x210441a8a810119 0x23e40658205009a 0x280c2bc80d70166 0x5400387ab014e)) (q (w 0x2c6400a80b700ae 0x9c27c8018809b 0xb342cd86330cb6 0x45c443889d0033) (w 0xf1c33b857f0afa 0x15c026884310ae 0x4200ac01501fa 0x5b400940038006)))))) (q (q (q (q (q (w 0x540088003165a 0x3340b08b5c8007 0x1c001888d0026 0x22c44198849058a) (w 0x228a001c0151002 0x12407e80a905d6 0x301c2aa80c70172 0x1c019888d09ee)) (q (w 0x22c44198849058a 0x293c0734049802a 0x4aa020c0410cb6 0x275c1e183c50aea) (w 0x47415a80ef1342 0x11c19a80fd07c6 0x1d342d981be809b 0x2fc0264057925a))) (q (q (w 0x18842f781e100ae 0x14cc45180131752 0x217454082c51162 0x2174540804110fe) (w 0xb140038011007a 0x12445888331092 0x540018033111a 0xc8406780dc807b)) (q (w 0xc8c58782e10a0a 0xf440d85cf03aa 0xc07e8033111a 0x212416280070cba) (w 0xe00a88b11066 0xc45585e10025 0x19c2001c0151162 0x44001839f001e)))) (q (q (q (w 0x41a001cc99002a 0x75c134804501e2 0x15942b4851104fa 0xa007c0cd12b2) (w 0x1162001c0111296 0x2182008c2f10702 0x2dbc1bb884f01f6 0x3dc5ab880d0eee)) (q (w 0x56001888b030a 0x33ec04582370141 0xce2f88afd140a 0xc01ec2c5108d) (w 0x11616288488083 0x12609989e700d9 0x10ec0c6404d8786 0x1640458703022a))) (q (q (w 0x1b607d84e680af 0x196c57e8a050189 0xc74289408d8be2 0x17c400f40a189f6) (w 0x59200fc5f90bee 0x20a4319834b021a 0x19942fc858b0c76 0x20c42b38833024a)) (q (w 0xd2c41440a78006 0x494053837b0153 0x159c2c585f90cca 0xc418883312ae) (w 0x167c028809c814f 0x22a04ec6550b42 0x162c11b84a50ad2 0x196c5d4857f0046))))) (q (q (q (q (w 0x17c431980410232 0xc45b88a10b36 0x195c32c808c8083 0x23404e8032811b) (w 0x106020803395fa 0x15fc0dc408d814e 0xb140fd86310696 0x16e402b800b033a)) (q (w 0x10c10788bd054e 0x62455a8b15055e 0x213c1f180fb101a 0x1b6c34b808b0002) (w 0x2bf404986e9012a 0x222c4128a1f178e 0x40c41d40438006 0x2234021805790c2))) (q (q (w 0x222c412845f0c76 0x10e0038003011a 0x144c09281510151 0x10dc2c585f90cca) (w 0x20cc411856712ae 0x10c02080031062 0x197c4d84041800e 0x1c425f858b05c2)) (q (w 0x2ad40a5803f02ce 0x3ec4068189162a 0x254000884f07c6 0x2f1c04987370dd2) (w 0x222c4128afd143e 0x172444680570006 0x10c438863b002a 0xc02088251116)))) (q (q (q (w 0x540368488802b 0x20944458001109e 0x143200ac0030082 0xb241658a05063a) (w 0x2c040ea81e90cb2 0x282020c59b0ace 0x19941be8a050e9a 0x10e00188b30ace)) (q (w 0x1142007c0cd001e 0x10340e382711202 0x224238810103fa 0x1ff4023804f066a) (w 0x170415f8845001e 0x22cc4178041102e 0x2224001889f08be 0x7c021400f802a))) (q (q (w 0x227c4f9899709f2 0x21ec4598567105e 0xc00a8889001e 0x20bc3b28888801f) (w 0xc00a886b1166 0x1862007c007001e 0x2df441640158006 0x7e01980031062)) (q (w 0x7a019c00f0029 0x5fc0078033000e 0x15e44ec400f801e 0x1684514805a803f) (w 0x83c0fd800b0076 0x2e0ea8ab5055e 0x22a019c0031159 0x1cb201dc2250b1e))))))) (q (q (q (q (q (q (w 0x196a020c44d0c16 0x76c47e403d807a 0x196c5d48277039e 0x424087873300e2) (w 0xb1441f40438b36 0xd2c0b78468808f 0x13e57f863116c6 0x13c02bc3710981)) (q (w 0x1bb41a98664809f 0x18cc226807b06f6 0x1094079405b8c62 0x16c01183c117da) (w 0x18cc5b1859b038a 0x22842cd803c80b7 0x13f4021406d8006 0x242c0f980748087))) (q (q (w 0x2aec3dd8a790c4e 0x1ec36486e5108e 0x18c442d88e701f2 0x1b432c8ba90c66) (w 0x211a03ac0031142 0x18c4313804311ee 0x22da021c0030c66 0x275a044c003191a)) (q (w 0x2fdc2c880ff0cea 0x129c1c182e305aa 0x2ea42fd8055069e 0x1ccc07c86f10d6e) (w 0x18cc32c8b870212 0x6d2046c59b0c62 0x28c1228381070a 0xd7c1d8825d06b2)))) (q (q (q (w 0x2ac05882e313ae 0x2345ff84190a02 0x3e404485c90092 0xcf40218847170e) (w 0x18cc036865900ea 0x20c445088b70c62 0xf8c31d800f0a06 0x12fc14d40438006)) (q (w 0x1b62bc87b70ab2 0x17740da82450709 0x1d630880a30702 0x2a3c046c099107d) (w 0x12425f80750afa 0x196c4f5859d054e 0x22c39b806d008e 0x287c57e88530126))) (q (q (w 0x20a431d8001178e 0xb432f8124808f 0x2d5c3af8ab5097e 0x7544c6800b162a) (w 0x12fc093400b8caa 0x156401a86350996 0xb62bc87b709fe 0x16d407f865f05c5)) (q (w 0x14040ce81251246 0xf4417f80b101ea 0x195403e82b1151e 0x7e437a86bd0cb2) (w 0x1ba404a87010016 0x1b0c0168ad30db2 0x404987370116 0x2bf45e38a1f01c6))))) (q (q (q (q (w 0x69c1ff82568017 0x12fc2f187a31322 0x1aec32a82310016 0x1b0c0168ad30e1a) (w 0x404987370116 0x2bf45e38a1f01c6 0x20a41f1863b011a 0x228c023800f0a06)) (q (w 0x23dc40e400b8086 0x20cc2cd81c5089a 0xe141d581b4805b 0x1241ab82970392) (w 0x6ec332835f0f0e 0xb4577856d103e 0xd6419800b0086 0xbfc20f80b10a01))) (q (q (w 0x1964401815903e2 0x15d40da4047903a 0x1404051812f0702 0x8140ec85b90832) (w 0x3e402386d315a6 0x97440e8b870222 0x19941af801f0092 0x2bbc2b6881f0376)) (q (w 0x18cc01a8659005a 0x3c28188330c62 0x2c2cd81c507c6 0x106408a402d8086) (w 0x7540e58903117a 0x11e2ac8144806b 0x1b60c28b57197d 0xa3403ac5ff01d5)))) (q (q (q (w 0x1eac036807d8092 0x322036c6770762 0x8140698927089e 0x196c038804700da) (w 0x25436d83e30c76 0x11342bf802311ee 0x2d8c3188633143e 0x11e2cd81c50002)) (q (w 0x1964191803505a9 0x19dc1d8807c806b 0x1564243854280db 0x1184229407189fa) (w 0x6144938bff083e 0x1c4569806d03ee 0x5cc0238035106a 0x1c4c33b8627046a))) (q (q (w 0x1ad436d87090dca 0x22c2bf802311ee 0x25405d805901c6 0x18c43198a1f089a) (w 0x714007850316c6 0x18da011c0010b36 0xd62e4863b00f2 0xbec0f9827700f9)) (q (w 0xd61f1803507a6 0xd40e484bd0c6d 0x217431d85c91092 0x5f201ac59b0cb6) (w 0x16dc49e81cf0c52 0xd414c88ab0f4e 0x1be437280950002 0x16438980bb0e76)))))) (q (q (q (q (q (w 0x166c0e28a1f178e 0x23ec42440358006 0xb40118045006a 0x20da005c0430016) (w 0x714226860b14f6 0xf2011ca1f0b36 0xc423402d8006 0xef409089d6806b)) (q (w 0x18c40168659006a 0x24c1a786ff0b36 0x166c3188a7b0222 0x29445fc402d8c66) (w 0x2ea43908b3f0596 0x140c016837303ae 0x18c453d81110d66 0x189c2fd402d8c66))) (q (q (w 0xdd40cf807f1362 0x444387805300aa 0x18c453d810d0dce 0x8c436802d0c66) (w 0x1132011c0030c76 0x714016ca7b1a12 0x166c01188311042 0xec405240238006)) (q (w 0xddc122884906ba 0xc45b800110ba 0x156402483c3070a 0x2f1c4a9830d10ba) (w 0x20cc4378001143e 0x3c2818023116e 0x20fa007c0030016 0x21941bb8665071a)))) (q (q (q (w 0x20a445180031142 0x102005c00b001e 0xc0d18afd143e 0xc0058725080a) (w 0x2bf450f834a801f 0x2a3c305883e8047 0x185c44d800504f2 0x287c05786230752)) (q (w 0x22745e3800115fa 0x68c392800f1142 0x5a000c0030016 0x2e024807d0616) (w 0xc22007c5f907cd 0xc3c422403d8006 0xf40058003116a 0xf645a8c55105e))) (q (q (w 0x2062020c00310b5 0xc43e40438006 0x11e00188b6808b 0x22ba029c0031141) (w 0xc44540558006 0x1c600187fe80db 0x22ca03cc00310d9 0xc33d407d8006)) (q (w 0x23600188a880ff 0x336204cc0031575 0xc646409d8006 0x28e00182208143) (w 0xe2030c00300c1 0xc3f440398006 0x29e00182f2814b 0xb7a054c003095d))))) (q (q (q (q (w 0xc14140ab8006 0x2c60018222815f 0x2d2059c0030e81 0xc26e40b58006) (w 0x19e0018066816f 0x24205cc0030345 0xc13340918006 0xe001829e818b)) (q (w 0x3264000803d113d 0x18c4011403d8002 0x21ac45a807d14f6 0xf4000889f105e) (w 0x2bbc473844c8003 0xf621e83388047 0xb5c000c0070001 0x212c117886e800f))) (q (q (w 0x18ec02d40c790ca 0x3261d4885310ba 0x226c45581c50045 0x103a065c001134a) (w 0x70c04340cd8ab2 0x279c00f80cf8002 0xd2c0a0856d0376 0x166c0e2863111ee)) (q (w 0x212c429883510ba 0x309c000401f8752 0x35e47d8a8e81a7 0xaa065c9eb0195) (w 0xe2c00b85d50a42 0x32c043806906c6 0x92200bc001065e 0x1cec130402b809e)))) (q (q (q (w 0x196c04a80bb04ee 0x18ec5e387b711f6 0x212405c859b059a 0xdbc1b8802b1146) (w 0x7c0638017120a 0x2f542568096802f 0xf8c15c8913184e 0xd9c482800106ce)) (q (w 0x5e10280170192 0x6740a382530b71 0x8e422486e50d92 0x1eec53c807b01f2) (w 0x242c48d862711ce 0x2642cd82cd0c66 0x14c0208047006a 0x1fbc18880c0803f))) (q (q (w 0x5340a8884b1802 0x1c54332835f06f6 0x18c41a5810d0ada 0x18cc5808bc711ee) (w 0x20d442e88070c76 0xae00083a910a6 0xb3447d857d00e5 0x17ac5e38aef11ce)) (q (w 0x13e57f822f107e 0x23b404984cf0555 0xb345e38aef1602 0x228c424881b0f26) (w 0x7c00b802b009e 0x18cc580803a802f 0x85c2c5810c8057 0x18cc4ab86310cca))))))))) (q (q (q (q (q (q (q (w 0x214c427809d0c76 0xfaa01dc0070752 0x2bfc549820d082a 0xd9c4898bed0ade) (w 0x8c01d404f9106 0x8e00b859b038a 0x2f1c09282cd01ad 0x2bfc2b38aef11ee)) (q (w 0x8c429883f1106 0x98411b4023802e 0x22c47d865b0e7a 0x2f1c16681c500b2) (w 0x166c4c0863b15de 0x223405c885d1092 0xf8c00b80231146 0x2e4c21a8b8c8047))) (q (q (w 0x2e14226403b800e 0x32458083c917da 0xae4429884b106a 0x7c011822f00d3) (w 0x1cc027886480e7 0x8c15c801700d2 0x5a451d404f803e 0x7144b98345068e)) (q (w 0xb345c98bed004e 0x21bc424859b06ce 0x13c451888d10ba 0x7c01182b9002e) (w 0x7e00380cc802f 0x1c011c1c50585 0x1a62f680a2809f 0x144a039c0870001)))) (q (q (q (w 0x1ee0038665086a 0x29c1e382cd1625 0x85a049c665013a 0x213c04e811f021a) (w 0x18cc09e80d311ee 0x17cc3f7859b0c62 0x214c42e88350632 0x1c1f1863b002e)) (q (w 0xdbc4738076812f 0x198c05480290ad6 0x1de0c28aef0376 0x28bc04389e70385) (w 0xc1406580878002 0x29a04ec097002e 0x92051c2071392 0x714013851319f6))) (q (q (w 0x21241d6888d0b36 0x9600388a30152 0xd8c1c080d905f1 0x24a013c2f10002) (w 0xbbc1af839d13ce 0x5c182802703ba 0x2bbc01280a30aea 0x25c04e80fd0036)) (q (w 0x25c03b800107c6 0x6543fb4027813a 0x20fa049c8e715de 0x239c0498319032a) (w 0x92042c08515de 0x15c1cd80d3015a 0x21407e801b004e 0x9e0008097002e))))) (q (q (q (q (w 0x1ac4f382bd00dd 0x1dc178852906c6 0x2bbc01280a30aea 0x34c07e809707c6) (w 0x5c516801b0b8e 0x53c0318001004e 0x5c0138a2d01fa 0x6c000402787c6)) (q (w 0x34c00c806c80af 0x11c31886770afe 0x14c01a809901fa 0x10601380470082) (w 0x10403883190069 0x10a013c027002e 0x21ba020c0790652 0x34c11340638436))) (q (q (w 0x15f400c406f802e 0x20dc2b386770b16 0x5c5fd884b10ca 0x2ac053866480ef) (w 0x5c04080770626 0x1e4189803480ef 0x18ec03780768103 0xae404780170102)) (q (w 0x1c2013c017004e 0x2037c043065a 0x640304077817a 0x15f42bf80d302fe) (w 0xea439683c70cee 0x6601380fd0172 0xed2001c01f0005 0x5c00c872d0632)))) (q (q (q (w 0xcac1da4017804e 0x198a00cc0631892 0x5a013c0011286 0x6144ab40618016) (w 0x18c1cd806080c7 0x1eba040c01701f6 0x71c04582f70ad2 0x25d403385e70546)) (q (w 0x23dc005808d0f36 0xd402280af0122 0xdc07d8081008e 0x271c198838901fa) (w 0x8a01bc001002e 0x27ac331834f02aa 0x5c19e81850376 0x261c1614023800e))) (q (q (w 0x554014859d038a 0x1c0dd83271906 0x20600f888c8053 0xcf401480610736) (w 0x3f402b83e3002e 0x2160008017138e 0x13e427d856904dd 0xbdc05f8aa50a26)) (q (w 0x2340338975038e 0x5c1c4809100c2 0x2bc000804500da 0x214021806d00ae) (w 0x5c4e38331006e 0x10dc03d40378002 0x98c00b833d0bee 0x432022c6650cc2)))))) (q (q (q (q (q (w 0xcf444e82170c66 0x1c2b38125002e 0x162c33285ed00af 0x2e407d856712ae) (w 0x5c1f189c7006e 0xdc00a40678002 0xb0c331406780ce 0xa942f68bc70ada)) (q (w 0x203443880a5110e 0x1ee0038017067a 0x21643c8c83125d 0x2141f185670089) (w 0x271c1f1801b00f6 0x401b8067002e 0x8400280328037 0x154198838900fe))) (q (q (w 0x5c01b801b008e 0x19401a40218002 0x271c0368055067a 0x5c01b801b008e) (w 0xc9a00dc0010042 0x5c1af839300ea 0x16c44140218002 0x814430883b0626)) (q (w 0xce000801b05a6 0x6d40c583810495 0xd5c48e83df0302 0xb4c1998021052e) (w 0x400b80490036 0xe4c2ff813a806f 0xdc022c24704ba 0x18c00080170092)))) (q (q (q (w 0x8aa019c63b0066 0xde1c085d300ee 0xec40cc84fb1639 0xc41ab80c116c2) (w 0xd7c02486bd0e2e 0x6ec2fb800f012a 0x2cc5ef8b4d0cca 0x2124446886f011e)) (q (w 0x117c16980330152 0x5c00d863b01fa 0xacc14a40318002 0x220c3a4802c8067) (w 0x1d40e9402d90c2 0x5c5a4835f0726 0xda02ac0010666 0x24741ef81b50316))) (q (q (w 0x841ad829706ae 0x112010c0170092 0x8601080010092 0xd3c18d4037802e) (w 0xef402f859d1322 0xde420980390626 0x198c01481bb06f6 0x1c0c28017067a)) (q (w 0xdec0124029806e 0xa4446886f16a2 0x6c07e803100aa 0x1340504025840a) (w 0x5c01a893b0aea 0x94023801b00f2 0x3f41cd802c804b 0xa601280d30036))))) (q (q (q (q (w 0xe6c1af8b491119 0x3f401485590cca 0xa600080250666 0x6c018c0b51215) (w 0x960148047004a 0x2c045e380330899 0x20344418a7b0c66 0xdc031402990c2)) (q (w 0xdec22640298052 0x73411b850c8067 0x1a5438b81350b66 0x19945ef800f0116) (w 0x2a444680b3169a 0x206c4378387178e 0x34c014801b01fa 0xde012801b0c76))) (q (q (w 0x34c1cd802d1119 0xb600d80fd006e 0x1584406802b1105 0xca015c55f0162) (w 0x11a019c8830c12 0x44c01a40318062 0x5c19e8a7b016a 0x104023807901fa)) (q (w 0x34c036801b004a 0x2012c007005a 0xe24000402d865e 0xe60748000806f) (w 0xa82020c3930001 0xcdc0004045800e 0x1560ba8000809b 0x35202fc0070635)))) (q (q (q (w 0x2dd40004063800e 0x19e1ec800080cb 0x203bc1e30001 0x1024000407b81b6) (w 0x21618b800080ff 0x2003c0070361 0x20c000408d8692 0xef400381368003)) (q (w 0x49439680fd0626 0x5fc62485670b16 0x34c012801b001a 0x22742fc834a800f) (w 0x20e0d9805e8037 0x52047c0d11119 0x12003c007004a 0x1d40248041052e))) (q (q (w 0xd5c01c81aa804b 0x124020807300d6 0x5c003805500ea 0x6402d88688123) (w 0x24444e85e5019e 0x6142ef8205000e 0x1fc3c582288033 0x10b422b81c90096)) (q (w 0x110424784270406 0x1cc03b800116ca 0xdc01682bf00ce 0x600b8055000e) (w 0xde2c083cf0ced 0x172025c01f10dd 0x18c06085990502 0x1ad438b81a11336))))))) (q (q (q (q (q (q (w 0x19941bd800f012a 0x17e42fb859b0ab2 0x1c025805b1002 0x228a007c503040a) (w 0x3c432883f088e 0x61400c85df0002 0x1c0008226801f 0x3e0c285df001e)) (q (w 0x81404f805b003d 0xcac02d404b800e 0x227402585e480ab 0x3e2f68019001e) (w 0x603985ff0001 0x3c00b893d0049 0x2b4c0d9865a8033 0x7141a7805f01c6))) (q (q (w 0x198433181550b6e 0x27ac0078503040a 0x660078019127a 0x177404683b70021) (w 0x5c0028297048a 0x19842ac866306be 0x32b40094011801e 0x3e00780190022)) (q (w 0x1a42a780570cc9 0x17941da8069125e 0x3ec1f180070016 0xea008c017001e) (w 0x199428682630956 0x13dc2af8017067a 0x3ec1f180110027 0x192008c017001e)))) (q (q (q (w 0x5c00283d7048a 0x3ec0088bc1000b 0x198a008c017001e 0x19842b8856f009e) (w 0x27ac0c28017067a 0x5c00780fb0022 0x4c330401187c6 0x3c01040138abe)) (q (w 0x220a00cc0170022 0x1fcc430888d00aa 0x16fc41f4021800e 0x6dc38482cf07aa) (w 0x265c5b085ad0862 0x30c25581c1012a 0x4c5c68a6717be 0x2e4c33082630736))) (q (q (w 0x64010855f09ee 0x4400782050c76 0x6c31e85988033 0x2f7c2bf857d0342) (w 0x1794624851500d2 0x255c00383b502fe 0x4400c800f02fe 0x16dc041865a8033)) (q (w 0x5542648051038a 0x81433086630042 0x27ac0c28011001e 0x132432d401b8032) (w 0xde42b7805f0366 0x31ac33085b706f6 0x6c31d808f031e 0x4400c818513d6))))) (q (q (q (q (w 0xf2007c00f040a 0x1c4c36489c5082e 0x1984255805901c6 0x14341bd8379171a) (w 0x5c19e80130cca 0x58a008c4f70abe 0x21403d806b047e 0x146c01c89e7144a)) (q (w 0x2a009c0170a2e 0x1aba00cc0170ab2 0x1e4c400887f08c6 0x1140a6801f0b32) (w 0x5c19e86610bee 0x4a00dc007145a 0x64332801b0a5e 0x3c00b83e30016))) (q (q (w 0x660a1804c8027 0x177c1af8c51030e 0x3c00b86610cca 0x5c01280130ab2) (w 0x10400c835a8027 0x20200cc0750092 0x4c1f1800b0022 0xa200dc0170b92)) (q (w 0x26a010c013001e 0x5dc2cc89970986 0x266c0d086ff17be 0x21bc0548b4d0b36) (w 0x223440d88a31002 0x1c009863b0042 0x6a2010c01b001e 0xcc44640298056)))) (q (q (q (w 0x1994131801110c2 0x6c01080290cc2 0x4600985c9001e 0x6b431986251139) (w 0x68453d8bdb1246 0x63c00383b5001a 0x3c002800d87f6 0x2e2002c0070022)) (q (w 0x441f180050006 0x440078007001a 0xc1f180228007 0x1c19d8026800b) (w 0x27ac0c2800f000a 0x24400c40038006 0x1600b800b002e 0x7b422982770011))) (q (q (w 0x2b3401f85791216 0x43c08687090dce 0x18cc4938631006e 0x11c31d8071067a) (w 0x1c03783e3000a 0x14c00b803503e2 0x600180010086 0xc00080310009)) (q (w 0xc00a80030112 0x1b401780608003 0x172400180470002 0xc00a40058c76) (w 0x2400280888013 0x2d407940058006 0x1dc2004c079040a 0x100c527808b17f2)))))) (q (q (q (w 0x2402181050476 0x42408886e70e16 0xcac2cd8633021a 0x1e405b892314f6) (w 0x1b40038071000a 0x14c00180470002 0xc00a863b0006 0x21a001c07d0003)) (q (w 0x22d444f81e5005a 0xf1c18a40058002 0x1c06987fc800f 0x22d444f8005102e) (w 0x400e884510b2 0x297c57f808a800b 0x239c318810d0006 0xc2cd8cfb0c66))) (q (q (w 0x22d442c80051112 0x792002c001113e 0x1445a889f004a 0x7c45a40058002) (w 0x141f180010006 0x21644c58844800b 0x400187fd10d6 0x410c400381a6)) (q (w 0x1c00180c4800f 0xe000800510d6 0xe5c0018025000d 0x4002886b116a) (w 0xc0008c988007 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u119 := (R u55 Z2806 55)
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
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4031 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z949 u91 91) u115 115),Z1629,Z2783⟩,⟨⟨(R u71 Z303 71),Z4114,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u55 (R u7 Z1120 7) 55),Z1852,Z3317⟩,⟨Z532,(R (R Z1347 u59 59) u155 155),(R Z2086 u43 43),Z3635⟩,⟨(R u71 Z720 71),Z1502,Z2398,Z3951⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4050,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,(R Z1661 u161 161),(R u55 Z2813 55)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4156 u115 115),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1172,(R u6 Z1912 6),Z3378⟩,⟨Z579,Z1389,(R u123 (R u107 Z2202 107) 123),Z3742⟩,⟨(R u48 Z758 48),Z1522,(R u57 (R u50 Z2497 50) 57),(R Z3973 u124 124)⟩⟩,⟨⟨⟨(R Z162 u2 2),(R Z4072 u91 91),(R Z162 u2 2),(R Z162 u2 2)⟩,Z1041,Z1724,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z424,Z1210,(R u7 Z1965 7),Z3427⟩,⟨Z633,Z1440,(R (R Z2299 u61 61) u173 173),Z3866⟩,⟨(R u65 Z824 65),Z1544,Z2692,Z3989⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4091,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1076 6),Z1800,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z457,(R (R Z1291 u58 58) u154 154),(R u48 Z2016 48),Z3521⟩,⟨(R u70 Z673 70),Z1482,Z2337,Z3930⟩,⟨Z882,(R (R Z1586 u91 91) u127 127),(R u50 Z2754 50),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4035,(R u1 Z16 1),(R u1 Z16 1)⟩,Z957,Z1635,Z2794⟩,⟨⟨(R u71 Z311 71),(R Z4120 u124 124),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1127 7),Z1880,Z3321⟩,⟨(R (R Z552 u44 44) u140 140),Z1377,Z2126,Z3645⟩,⟨(R u71 Z727 71),Z1508,(R (R Z2432 u112 112) u127 127),Z3955⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4057 u115 115),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1002,Z1693,(R u55 Z2818 55)⟩,⟨⟨(R u1 Z376 1),Z4160,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1181,(R u6 Z1923 6),Z3385⟩,⟨(R Z602 u5 5),Z1393,(R u123 (R u107 Z2215 107) 123),Z3756⟩,⟨(R Z787 u112 112),Z1529,(R u57 Z2505 57),(R Z3977 u127 127)⟩⟩,⟨⟨⟨Z188,(R (R Z4076 u91 91) u127 127),Z188,Z188⟩,(R Z1051 u69 69),(R Z1744 u114 114),Z2903⟩,⟨Z433,(R u57 Z1225 57),(R u7 Z1973 7),Z3446⟩,⟨(R u6 Z642 6),(R (R Z1452 u61 61) u157 157),Z2317,Z3901⟩,⟨Z846,Z1549,Z2700,Z3993⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4098,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1089 70),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z466,(R (R Z1295 u58 58) u154 154),(R u48 Z2028 48),Z3546⟩,⟨(R u7 Z688 7),Z1486,(R u48 Z2342 48),(R Z3938 u127 127)⟩,⟨Z898,Z1601,Z2761,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z975 u52 52) u148 148),Z1639,(R Z2804 u114 114)⟩,⟨⟨Z315,Z4135,Z315,Z315⟩,(R u71 Z1142 71),Z1886,Z3328⟩,⟨Z558,Z1381,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3666⟩,⟨Z739,Z1512,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4061,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1025 u5 5),(R u50 Z1701 50),(R u55 Z2823 55)⟩,⟨⟨(R u1 Z383 1),(R Z4164 u127 127),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1191,(R u70 Z1938 70),Z3412⟩,⟨Z613,Z1413,(R u107 Z2253 107),Z3816⟩,⟨(R u1 Z798 1),Z1534,(R u50 Z2551 50),Z3981⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4081,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1060 6),Z1758,(R Z2910 u119 119)⟩,⟨(R Z442 u2 2),(R u57 Z1232 57),(R u55 (R u7 Z1978 7) 55),Z3488⟩,⟨(R u6 Z650 6),Z1462,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3908⟩,⟨Z856,Z1555,(R (R Z2725 u61 61) u181 181),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4102,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1100 70),Z1837,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z477,(R (R Z1318 u89 89) u122 122),Z2049,Z3602⟩,⟨(R u7 Z697 7),Z1491,Z2348,Z3942⟩,⟨Z907,(R (R Z1613 u64 64) u160 160),(R u50 Z2766 50),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4046,(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,(R u1 Z1649 1),(R u55 Z2809 55)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4139 u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1153 71),Z1895,Z3372⟩,⟨Z575,Z1385,(R (R Z2165 u105 105) u110 110),Z3696⟩,⟨(R u48 Z749 48),Z1517,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4065 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1034,(R u50 Z1710 50),(R u55 Z2832 55)⟩,⟨(R u65 Z399 65),Z1200,(R u70 Z1950 70),Z3420⟩,⟨Z622,(R (R Z1424 u91 91) u124 124),Z2276,Z3823⟩,⟨(R u1 Z809 1),Z1539,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),(R Z4087 u124 124),(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u6 Z1069 6),(R u107 Z1777 107),(R u57 Z2928 57)⟩,⟨Z450,Z1274,(R u71 Z1999 71),Z3500⟩,⟨(R u70 Z661 70),(R Z1478 u125 125),(R u48 Z2332 48),Z3916⟩,⟨(R Z866 u2 2),Z1563,(R (R Z2750 u119 119) u125 125),Z4007⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4109,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,Z1848,Z3305⟩,⟨(R u107 Z507 107),Z1336,(R u57 Z2072 57),Z3611⟩,⟨(R u7 Z704 7),Z1496,(R u48 Z2385 48),Z3947⟩,⟨Z921,Z1623,(R u50 Z2771 50),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4032,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z950 u91 91) u115 115),Z1631,Z2787⟩,⟨⟨(R u71 Z308 71),(R Z4117 u115 115),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1122 7),Z1866,Z3318⟩,⟨Z538,(R (R Z1348 u59 59) u155 155),Z2117,Z3641⟩,⟨(R u71 Z721 71),Z1505,(R Z2408 u43 43),Z3952⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4051,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z998,(R u65 Z1673 65),(R u55 Z2814 55)⟩,⟨⟨Z368,(R (R Z4157 u115 115) u127 127),Z368,Z368⟩,Z1174,(R u6 Z1918 6),Z3380⟩,⟨Z580,Z1390,(R u123 (R u107 Z2206 107) 123),Z3746⟩,⟨Z760,Z1523,(R u57 Z2499 57),(R Z3974 u124 124)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z4073 u91 91),(R Z163 u2 2),(R Z163 u2 2)⟩,Z1043,Z1730,Z2896⟩,⟨Z425,Z1212,(R u7 Z1967 7),Z3441⟩,⟨(R u6 Z635 6),Z1442,(R (R Z2300 u61 61) u173 173),Z3868⟩,⟨(R u65 Z830 65),Z1545,(R (R (R Z2694 u114 114) u115 115) u124 124),Z3990⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4093,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1077 6),Z1806,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z459,(R (R Z1292 u58 58) u154 154),(R u48 Z2019 48),Z3522⟩,⟨(R u70 Z676 70),Z1483,Z2339,Z3932⟩,⟨(R Z894 u114 114),Z1587,(R u50 Z2758 50),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4036,(R u1 Z17 1),(R u1 Z17 1)⟩,Z963,Z1636,(R Z2800 u114 114)⟩,⟨⟨(R u71 Z312 71),Z4121,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u55 (R u7 Z1129 7) 55),Z1881,Z3323⟩,⟨(R (R Z553 u44 44) u140 140),Z1378,Z2135,Z3651⟩,⟨(R u71 Z729 71),Z1509,(R u48 Z2437 48),Z3956⟩⟩,⟨⟨⟨Z88,Z4058,Z88,Z88⟩,Z1003,(R u50 Z1696 50),(R u55 Z2819 55)⟩,⟨⟨(R u1 Z377 1),(R Z4161 u127 127),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1184,(R u6 Z1924 6),Z3386⟩,⟨Z609,Z1394,(R u123 (R u107 Z2216 107) 123),Z3810⟩,⟨(R Z790 u112 112),Z1530,(R u57 Z2506 57),(R Z3978 u127 127)⟩⟩,⟨⟨⟨Z189,Z4077,Z189,Z189⟩,(R Z1053 u69 69),(R Z1745 u114 114),(R Z2907 u119 119)⟩,⟨Z434,(R u57 Z1226 57),(R u55 (R u7 Z1974 7) 55),Z3469⟩,⟨(R u6 Z644 6),(R (R Z1453 u61 61) u157 157),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3902⟩,⟨Z847,Z1550,Z2707,Z3994⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4099 u124 124),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1091 70),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z3206 u122 122) u125 125)⟩,⟨Z468,Z1307,Z2034,Z3547⟩,⟨(R u7 Z691 7),Z1487,(R u48 Z2343 48),Z3939⟩,⟨Z900,(R (R Z1609 u64 64) u160 160),Z2762,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4043,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z976 u52 52) u148 148),Z1640,(R Z2805 u114 114)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4136,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1144 71),Z1889,Z3351⟩,⟨Z560,Z1382,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3670⟩,⟨(R u48 Z743 48),Z1513,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4062 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1027 u5 5),Z1704,(R u55 Z2824 55)⟩,⟨⟨(R u1 Z386 1),(R Z4165 u124 124),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1194,(R u70 Z1941 70),Z3413⟩,⟨Z616,Z1415,(R u107 Z2258 107),Z3817⟩,⟨(R u1 Z800 1),Z1535,(R u50 Z2560 50),Z3982⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4084 u115 115),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1063 6),(R Z1768 u43 43),Z2911⟩,⟨(R Z443 u2 2),(R u57 Z1234 57),(R u71 Z1988 71),Z3489⟩,⟨(R u6 Z651 6),Z1468,(R (R Z2328 u105 105) u125 125),(R Z3910 u91 91)⟩,⟨(R u50 Z858 50),Z1558,Z2736,(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4104,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1102 70),Z1839,(R (R Z3210 u110 110) u122 122)⟩,⟨Z480,(R (R Z1319 u89 89) u122 122),(R Z2059 u112 112),Z3603⟩,⟨(R u7 Z700 7),Z1492,Z2354,Z3944⟩,⟨Z913,Z1617,Z2767,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4047 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z984,(R u1 Z1650 1),(R u55 Z2810 55)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4153 u115 115),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1158 u119 119),(R Z1901 u69 69),Z3373⟩,⟨Z576,Z1386,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3699⟩,⟨Z751,Z1518,(R u57 (R u50 Z2490 50) 57),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4066 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1035,(R Z1715 u2 2),Z2859⟩,⟨(R u65 Z405 65),Z1202,(R Z1952 u110 110),Z3422⟩,⟨Z625,(R (R Z1426 u91 91) u124 124),Z2277,Z3824⟩,⟨(R u1 Z811 1),Z1540,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z3986 u91 91)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4088,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1071 6),(R u107 Z1783 107),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z451,Z1275,(R u71 Z2002 71),Z3501⟩,⟨(R u70 Z664 70),(R (R Z1479 u89 89) u125 125),(R u48 Z2333 48),Z3918⟩,⟨Z872,(R (R Z1582 u91 91) u127 127),(R (R Z2751 u113 113) u125 125),Z4008⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4110 u124 124),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1113 7),Z1849,(R (R (R Z3311 u112 112) u124 124) u127 127)⟩,⟨(R Z521 u91 91),(R (R Z1344 u59 59) u155 155),(R u57 Z2074 57),Z3613⟩,⟨(R u7 Z706 7),Z1497,(R u48 Z2386 48),Z3948⟩,⟨Z924,Z1626,Z2777,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4033 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,Z951,Z1633,Z2788⟩,⟨⟨(R u71 Z309 71),Z4118,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1124 7),(R Z1874 u5 5),Z3319⟩,⟨(R (R Z550 u44 44) u140 140),Z1375,Z2122,Z3642⟩,⟨(R u71 Z723 71),Z1506,(R u107 Z2419 107),Z3953⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4052,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1000,(R u65 Z1679 65),(R u55 Z2815 55)⟩,⟨⟨(R u1 Z370 1),Z4158,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1176,(R u6 Z1920 6),Z3382⟩,⟨Z596,Z1391,(R u123 (R u107 Z2213 107) 123),Z3750⟩,⟨Z771,Z1525,(R u57 Z2502 57),Z3975⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z4074 u91 91) u124 124),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1045,(R Z1742 u114 114),Z2899⟩,⟨Z428,(R u57 Z1220 57),(R u55 (R u7 Z1968 7) 55),Z3443⟩,⟨(R u6 Z638 6),(R (R Z1450 u61 61) u157 157),(R (R Z2301 u61 61) u173 173),Z3897⟩,⟨(R (R Z840 u89 89) u113 113),Z1546,(R (R (R Z2695 u114 114) u115 115) u124 124),Z3991⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4096 u115 115),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1079 u150 150),Z1812,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z460,(R (R Z1293 u58 58) u154 154),(R u48 Z2022 48),Z3524⟩,⟨(R Z682 u110 110),Z1484,(R u48 Z2340 48),(R Z3934 u124 124)⟩,⟨(R Z895 u114 114),Z1598,(R u50 Z2759 50),(R Z4013 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4037,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R Z972 u148 148),Z1637,(R Z2801 u114 114)⟩,⟨⟨(R u71 Z313 71),(R Z4122 u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u55 (R u7 Z1130 7) 55),Z1883,Z3325⟩,⟨Z554,Z1379,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3661⟩,⟨(R u71 Z730 71),Z1510,(R u48 Z2439 48),Z3957⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4059,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,Z1698,(R u55 Z2820 55)⟩,⟨⟨(R u1 Z379 1),(R Z4162 u124 124),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1186,(R u6 Z1925 6),Z3388⟩,⟨Z610,Z1395,(R u107 (R Z2218 u105 105) 107),Z3811⟩,⟨Z792,Z1531,(R u50 Z2547 50),Z3979⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4078,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1055 u69 69),Z1746,(R Z2908 u119 119)⟩,⟨Z437,(R u57 Z1229 57),(R u7 Z1976 7),Z3470⟩,⟨(R u6 Z647 6),(R (R Z1454 u61 61) u157 157),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3904⟩,⟨(R u50 Z849 50),Z1552,(R u55 Z2712 55),Z3997⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4100,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1093 70),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z469,Z1312,Z2038,Z3550⟩,⟨(R u7 Z694 7),Z1488,(R u48 Z2345 48),Z3940⟩,⟨Z902,(R (R Z1610 u64 64) u160 160),(R u50 Z2764 50),(R Z4017 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z977 u52 52) u148 148),(R u1 Z1644 1),(R u55 Z2807 55)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4137 u124 124),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1148 71),Z1890,Z3352⟩,⟨Z564,Z1383,Z2158,Z3689⟩,⟨Z745,Z1514,(R (R (R u48 Z2459 48) u64 64) u176 176),(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4063 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1028 u5 5),(R u50 Z1705 50),(R u55 Z2829 55)⟩,⟨⟨(R Z391 u137 137),(R (R Z4166 u124 124) u127 127),(R Z391 u137 137),(R Z391 u137 137)⟩,Z1196,(R u70 Z1944 70),Z3415⟩,⟨Z618,Z1418,Z2264,Z3818⟩,⟨(R u1 Z804 1),Z1537,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3983⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4085,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1065 6),(R Z1772 u43 43),(R u57 Z2926 57)⟩,⟨(R Z446 u2 2),(R u57 Z1235 57),(R u71 Z1993 71),Z3491⟩,⟨(R u6 Z653 6),(R (R Z1476 u89 89) u125 125),(R u48 Z2330 48),Z3912⟩,⟨(R u50 Z860 50),Z1560,(R (R (R Z2747 u113 113) u119 119) u125 125),Z4005⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z4107 u115 115),(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1103 70),Z1846,(R u55 Z3231 55)⟩,⟨(R Z496 u43 43),(R (R Z1320 u89 89) u122 122),(R Z2061 u112 112),Z3608⟩,⟨(R u7 Z701 7),Z1493,Z2382,Z3945⟩,⟨Z916,Z1618,Z2768,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4048 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,Z986,(R u1 Z1653 1),(R u55 Z2811 55)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4154 u115 115),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1163,(R Z1902 u69 69),Z3375⟩,⟨Z577,Z1387,(R (R Z2167 u105 105) u122 122),Z3701⟩,⟨(R u48 Z752 48),Z1519,(R u57 (R u50 Z2493 50) 57),Z3971⟩⟩,⟨⟨⟨Z141,(R Z4068 u91 91),Z141,Z141⟩,Z1037,Z1720,(R u55 Z2862 55)⟩,⟨(R (R Z417 u89 89) u105 105),Z1204,Z1958,Z3424⟩,⟨(R Z627 u69 69),Z1428,Z2283,Z3825⟩,⟨(R Z814 u145 145),Z1541,(R u55 Z2613 55),Z3987⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4089 u127 127),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1073 6),(R Z1795 u115 115),Z3158⟩,⟨Z453,Z1277,(R Z2005 u119 119),Z3517⟩,⟨(R u70 Z667 70),(R (R Z1480 u89 89) u125 125),Z2334,Z3922⟩,⟨Z873,(R (R Z1583 u91 91) u127 127),(R (R (R Z2752 u113 113) u119 119) u125 125),(R Z4009 u124 124)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4111,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1116 7),Z1850,(R (R (R Z3313 u112 112) u124 124) u127 127)⟩,⟨Z527,(R (R Z1345 u59 59) u155 155),(R u57 Z2081 57),Z3632⟩,⟨(R u71 Z714 71),Z1499,(R u48 Z2390 48),(R Z3949 u91 91)⟩,⟨Z925,Z1627,Z2781,(R Z4029 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4034,(R u1 Z15 1),(R u1 Z15 1)⟩,Z952,Z1634,Z2793⟩,⟨⟨(R u71 Z310 71),Z4119,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u55 (R u7 Z1126 7) 55),(R Z1875 u5 5),Z3320⟩,⟨(R (R Z551 u44 44) u140 140),Z1376,Z2124,Z3644⟩,⟨(R u71 Z726 71),Z1507,(R u107 Z2421 107),Z3954⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4054,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1001,(R (R Z1687 u105 105) u113 113),(R u55 Z2817 55)⟩,⟨⟨(R u1 Z373 1),(R Z4159 u124 124),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1178,(R u6 Z1921 6),Z3384⟩,⟨(R Z601 u5 5),Z1392,(R u107 Z2214 107),Z3754⟩,⟨Z777,Z1526,(R u57 Z2503 57),Z3976⟩⟩,⟨⟨⟨Z187,(R Z4075 u91 91),Z187,Z187⟩,Z1048,(R Z1743 u114 114),Z2902⟩,⟨Z431,(R u57 Z1223 57),(R u7 Z1971 7),Z3445⟩,⟨(R u6 Z641 6),(R (R Z1451 u61 61) u157 157),(R (R Z2302 u61 61) u173 173),Z3898⟩,⟨Z845,Z1547,(R (R (R Z2697 u114 114) u115 115) u124 124),Z3992⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4097,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1086 70),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z463,(R (R Z1294 u58 58) u154 154),(R u48 Z2025 48),Z3545⟩,⟨Z686,Z1485,(R u48 Z2341 48),Z3936⟩,⟨(R Z896 u114 114),Z1599,(R u50 Z2760 50),(R Z4014 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z973 u52 52) u148 148),Z1638,(R Z2802 u114 114)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4134 u115 115),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),Z1884,Z3327⟩,⟨Z555,Z1380,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3663⟩,⟨(R u71 Z732 71),Z1511,(R u48 Z2450 48),Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4060 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1013,(R u50 Z1699 50),(R u55 Z2821 55)⟩,⟨⟨(R u1 Z382 1),Z4163,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1187,(R u70 Z1935 70),Z3390⟩,⟨Z612,Z1412,(R u107 Z2251 107),Z3813⟩,⟨(R u1 Z795 1),Z1533,(R u50 Z2548 50),Z3980⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4079,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1057,Z1749,(R Z2909 u119 119)⟩,⟨Z440,(R u57 Z1231 57),(R u55 (R u7 Z1977 7) 55),Z3472⟩,⟨(R u6 Z648 6),Z1457,(R (R Z2326 u110 110) u125 125),Z3906⟩,⟨(R u50 Z854 50),Z1553,(R u55 Z2713 55),Z3998⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4101 u127 127),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1095 70),Z1835,(R (R Z3208 u110 110) u125 125)⟩,⟨Z474,(R (R Z1317 u89 89) u122 122),Z2043,Z3598⟩,⟨(R u7 Z695 7),Z1490,Z2346,Z3941⟩,⟨Z905,(R (R Z1612 u64 64) u160 160),(R u50 Z2765 50),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4045 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z978,(R u1 Z1647 1),(R u55 Z2808 55)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4138,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1150 71),Z1892,Z3353⟩,⟨Z574,Z1384,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3690⟩,⟨(R u48 Z746 48),Z1516,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4064 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,(R u50 Z1707 50),(R u55 Z2830 55)⟩,⟨⟨(R u65 Z396 65),(R Z4167 u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1198,(R u70 Z1947 70),Z3417⟩,⟨Z619,(R (R Z1423 u91 91) u124 124),(R (R Z2275 u112 112) u124 124),Z3820⟩,⟨(R u1 Z806 1),Z1538,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3984⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4086,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1067 6),(R u107 Z1774 107),(R u57 Z2927 57)⟩,⟨Z448,Z1269,(R u71 Z1997 71),Z3496⟩,⟨(R Z656 u142 142),(R (R Z1477 u89 89) u125 125),(R u48 Z2331 48),Z3914⟩,⟨(R u50 Z863 50),Z1562,(R (R (R Z2748 u113 113) u119 119) u125 125),Z4006⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4108,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1105,Z1847,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u107 Z504 107),(R Z1321 u122 122),(R u57 Z2070 57),Z3610⟩,⟨(R u7 Z703 7),Z1494,(R u48 Z2384 48),Z3946⟩,⟨Z919,Z1620,(R u50 Z2770 50),(R Z4026 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4049,(R u65 Z33 65),(R u65 Z33 65)⟩,Z990,(R u1 Z1655 1),(R u55 Z2812 55)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z4155 u115 115) u124 124),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1168,Z1905,Z3376⟩,⟨Z578,Z1388,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3703⟩,⟨(R u48 Z755 48),Z1520,(R u57 (R u50 Z2496 50) 57),Z3972⟩⟩,⟨⟨⟨Z161,(R (R Z4071 u91 91) u115 115),Z161,Z161⟩,Z1039,Z1721,(R u55 Z2869 55)⟩,⟨Z421,Z1207,(R u7 Z1962 7),Z3425⟩,⟨(R Z628 u69 69),Z1433,(R (R Z2297 u61 61) u173 173),Z3854⟩,⟨(R u65 Z821 65),Z1543,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3988⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4090,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1074 6),Z1799,Z3178⟩,⟨Z454,Z1286,Z2011,Z3519⟩,⟨(R u70 Z670 70),Z1481,Z2335,(R Z3928 u115 115)⟩,⟨Z876,(R (R Z1585 u91 91) u127 127),Z2753,(R Z4010 u124 124)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4112 u127 127),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1118 7),Z1851,(R (R (R Z3315 u112 112) u124 124) u127 127)⟩,⟨Z528,(R (R Z1346 u59 59) u155 155),(R u57 Z2083 57),Z3633⟩,⟨(R u71 Z717 71),Z1500,(R u48 Z2392 48),(R Z3950 u91 91)⟩,⟨(R (R Z948 u91 91) u115 115),Z1628,Z2782,Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
