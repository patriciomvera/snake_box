import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2450026 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16107217008) (lf 286725) (lf 286725)) (lf 92919941079177) (lf 127007486189767) (lf 1925227)) (node (node (lf 270353) (lf 136349643374616) (lf 270353) (lf 270353)) (lf 16040452263) (lf 7449731147) (lf 9372026984762366017710)) (node (node (lf 119307280507029) (lf 15436677192) (lf 119307280507029) (lf 119307280507029)) (lf 66524816023577) (lf 14295793812) (lf 140203773386943)) (node (lf 53328528777241) (lf 140200686117039) (lf 123710025195727) (lf 3244331))) (node (node (node (lf 172037) (lf 12885426183) (lf 172037) (lf 172037)) (lf 10994520702001000833058) (lf 128107132035269) (lf 8389501035)) (node (node (lf 3025491222364862709779) (lf 139649252048936) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030849705) (lf 53331750412361) (lf 132507057856689)) (node (node (lf 10404368998033204142098) (lf 131956025983066) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9150449853405433594008) (lf 1794139) (lf 9482770506747171700960)) (node (lf 8265006124671624773776) (lf 292768064398032928) (lf 53332488618016) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 16912539772) (lf 40134926082057) (lf 40134926082057)) (lf 3020251173) (lf 129206509478091) (lf 139104127639757)) (node (node (lf 86321931657363) (lf 14228570196) (lf 86321931657363) (lf 86321931657363)) (lf 11289668610479358230546) (lf 132505178579145) (lf 2040039)) (node (node (lf 6241361947) (lf 136355146301546) (lf 6241361947) (lf 6241361947)) (lf 35738222026805) (lf 53332555816989) (lf 3195149)) (node (lf 3557072931) (lf 5570601027) (lf 811075) (lf 3318163))) (node (node (node (lf 918828892453732484) (lf 15704342545) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719399) (lf 6241755205) (lf 69826438324271)) (node (node (lf 10256524826167014998022) (lf 136351925076026) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 101167217803412) (lf 6107586579) (lf 17181941996)) (node (lf 6375596059) (lf 95509714830349899919622172) (lf 105181121531399715324264476) (lf 3195163)) (node (lf 100617059377319) (lf 5704884293) (lf 131407143297191) (lf 1490949)))) (node (node (node (node (lf 548883) (lf 16912523388) (lf 548883) (lf 548883)) (lf 128104984289445) (lf 1035941177349128326) (lf 495455339819909162)) (node (node (lf 1319057) (lf 12215189544) (lf 1319057) (lf 1319057)) (lf 35737416622121) (lf 14027448523) (lf 62129789829200)) (node (node (lf 101715094446217) (lf 138551887888456) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719541) (lf 5503500310) (lf 141304359002305)) (node (lf 87046200935750735069642768) (lf 140200551866551) (lf 140202833862815) (lf 3309873))) (node (node (node (lf 1220741) (lf 14228185172) (lf 1220741) (lf 1220741)) (lf 102815948431523) (lf 8560262142083443769540) (lf 68726792478765)) (node (node (lf 84672462880915) (lf 109963242962996) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607917) (lf 62128917192781) (lf 141303419314353)) (node (node (lf 102814874558611) (lf 15436873824) (lf 102814874558611) (lf 102814874558611)) (lf 34638710399019) (lf 423388948615282762) (lf 3162371)) (node (lf 2885984291) (lf 106115691323553) (lf 123710025113761) (lf 3227975))) (node (node (node (lf 110512261243017) (lf 11274616849) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 120410416439491) (lf 1135039063399416012)) (node (node (lf 117108525670547) (lf 15704965226) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834773) (lf 8855378520966094717072) (lf 1892535)) (node (node (lf 4093878293) (lf 138554572243056) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 68725718605901) (lf 3326221)) (node (lf 3557138469) (lf 13356277955) (lf 7315677221) (lf 3309935))) (node (node (node (lf 385055) (lf 17046683665) (lf 385055) (lf 385055)) (lf 7449468971) (lf 13758980293) (lf 140203907735787)) (node (node (lf 711652314142883974) (lf 116561118134336) (lf 711652314142883974) (lf 711652314142883974)) (lf 105015642742935) (lf 46734814781461) (lf 2072812)) (node (lf 12819112095) (lf 69823350956091) (lf 6510338127) (lf 3211553)) (node (lf 127005875298467) (lf 117111747289283) (lf 132506789404873) (lf 12885426181)))) (node (node (node (node (lf 1335431) (lf 1105937) (lf 1335431) (lf 1335431)) (lf 8560118009301034123428) (lf 40136872591368) (lf 131407411765419)) (node (node (lf 1543675923) (lf 116559507521576) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 13893198023) (lf 132507192107241)) (node (node (lf 7969822190145161576596) (lf 15436775508) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719513) (lf 123709622493337) (lf 141304224751841)) (node (lf 123705863954585) (lf 9371810785588483047582) (lf 1144037465621479582) (lf 3211577))) (node (node (node (lf 188423) (lf 1884295) (lf 188423) (lf 188423)) (lf 129204361715875) (lf 8560262142083443769480) (lf 68727060930637)) (node (node (lf 46731190509587) (lf 128654940913716) (lf 46731190509587) (lf 46731190509587)) (lf 8855301943827497320592) (lf 101553901350691461298487312) (lf 9445818464107209818288)) (node (node (lf 120407194820755) (lf 138553498501216) (lf 120407194820755) (lf 120407194820755)) (lf 270248416591036442) (lf 122610245001371) (lf 3227907)) (node (lf 6644129827) (lf 1153027620231119024) (lf 141302345441441) (lf 3342667))) (node (node (node (lf 237585) (lf 12885426193) (lf 237585) (lf 237585)) (lf 11879686315) (lf 981897982156300482) (lf 1135039063399170220)) (node (node (lf 117110136316053) (lf 17047142526) (lf 117110136316053) (lf 117110136316053)) (lf 33538661720085) (lf 696403) (lf 16712016089)) (node (node (lf 10537361557) (lf 139654889193596) (lf 10537361557) (lf 10537361557)) (lf 35738221977645) (lf 53332555767837) (lf 3260687)) (node (lf 99517413499043) (lf 1613893) (lf 7248560164) (lf 3219847))) (node (node (node (lf 1302663) (lf 102264782405656) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 15906480325) (lf 132507192058031)) (node (node (lf 1253401) (lf 128655746220096) (lf 1253401) (lf 1253401)) (lf 35737953542185) (lf 46734747664404) (lf 8523726910)) (node (lf 14966579355) (lf 69823216705567) (lf 69825498701855) (lf 3195173)) (node (lf 1384489) (lf 954875284410613892) (lf 136905372803273) (lf 14228168788)))) (node (node (node (node (lf 1597603) (lf 12080701492) (lf 1597603) (lf 1597603)) (lf 8560118009301034107016) (lf 128106595147973) (lf 130857655943338)) (node (node (lf 1812127763) (lf 128654135607336) (lf 1812127763) (lf 1812127763)) (lf 91882494649641645491191824) (lf 16040714439) (lf 132507192074417)) (node (node (lf 1269787) (lf 138552693194836) (lf 1269787) (lf 1269787)) (lf 136902151184565) (lf 1117015867454554312) (lf 141304224555201)) (node (lf 123708011454621) (lf 35738356260897) (lf 53332690051105) (lf 3162431))) (node (node (node (lf 1237127) (lf 16107233392) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 12175256455500821782594) (lf 110016824881924623630434348)) (node (node (lf 46732801155093) (lf 139650057355316) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 123709085573321) (lf 811059)) (node (node (lf 981871590655615122) (lf 16644882552) (lf 981871590655615122) (lf 981871590655615122)) (lf 12752216218) (lf 14698496154) (lf 3178761)) (node (lf 93469629776035) (lf 1153027619828400288) (lf 1153045214564843680) (lf 3178845))) (node (node (node (lf 9887797121271134814212) (lf 14630469649) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906250925) (lf 6241755211) (lf 62129856929839)) (node (node (lf 7822230220957683957892) (lf 123157785346106) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 270245118056103956) (lf 745555) (lf 8389492828)) (node (lf 2214846487) (lf 68723839311901) (lf 68725718556701) (lf 3277077)) (node (lf 1324083581831888902) (lf 5704818755) (lf 15638257863) (lf 11274616837))) (node (node (node (lf 1695903) (lf 123155503644696) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 5436465223) (lf 131407411994799)) (node (node (lf 252215324504653832) (lf 139650862661696) (lf 252215324504653832) (lf 252215324504653832)) (lf 66524279119913) (lf 14497259716) (lf 17249067231)) (node (lf 8191210140627843104918) (lf 106115691405471) (lf 69825364451407) (lf 3227943)) (node (lf 252227970163589128) (lf 5302198343) (lf 1117024664621465800) (lf 1884293))))) (node (node (node (node (node (lf 155655) (lf 16643981317) (lf 155655) (lf 155655)) (lf 128104447402149) (lf 127007486173379) (lf 59930565173291)) (node (node (lf 401425) (lf 138548666662936) (lf 401425) (lf 401425)) (lf 16040583343) (lf 6375989319) (lf 9372026984762097385646)) (node (node (lf 88520954912905) (lf 128656283091016) (lf 88520954912905) (lf 88520954912905)) (lf 66524279021593) (lf 6375923735) (lf 1153061708313116862)) (node (lf 53330676293661) (lf 140200686117023) (lf 140202833862875) (lf 3309867))) (node (node (node (lf 303109) (lf 12886007872) (lf 303109) (lf 303109)) (lf 10994736874783114616866) (lf 128107668906181) (lf 7315742797)) (node (node (lf 10134659219) (lf 12215287860) (lf 10134659219) (lf 10134659219)) (lf 132504104607919) (lf 62128917192783) (lf 141303419347153)) (node (node (lf 87421711769747) (lf 136354072559706) (lf 87421711769747) (lf 87421711769747)) (lf 9150418326558640242840) (lf 52233044189259) (lf 9482770506747171700928)) (node (lf 8265006124671624741008) (lf 292766964886405152) (lf 141302345490649) (lf 3342661))) (node (node (node (lf 79790579942186610048679940) (lf 17046683655) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234859) (lf 120410282221763) (lf 139104127639725)) (node (node (lf 99516071190675) (lf 14631223386) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 132506252353741) (lf 2039991)) (node (node (lf 2214830101) (lf 138554169589866) (lf 2214830101) (lf 2214830101)) (lf 35738222026797) (lf 51133398294605) (lf 3244301)) (node (lf 29140078370853) (lf 6644342851) (lf 811043) (lf 3342701))) (node (node (node (lf 253969) (lf 16107044881) (lf 253969) (lf 253969)) (lf 4228259887) (lf 7315497029) (lf 13503521126143666798638)) (node (node (lf 87421443301523) (lf 138550948364346) (lf 87421443301523) (lf 87421443301523)) (lf 12148048020) (lf 1744981) (lf 17181941996)) (node (lf 4228112407) (lf 1564735) (lf 1826911) (lf 3244315)) (node (lf 127005338443943) (lf 97926090784102505085681668) (lf 15503777959) (lf 1491077)))) (node (node (node (node (lf 548899) (lf 17046683653) (lf 548899) (lf 548899)) (lf 128105521160357) (lf 1646665) (lf 486447590205374506)) (node (node (lf 1450129) (lf 102265856147496) (lf 1450129) (lf 1450129)) (lf 62125695688745) (lf 14027448519) (lf 62129789829168)) (node (node (lf 119309428007061) (lf 139651399532616) (lf 119309428007061) (lf 119309428007061)) (lf 101717107974313) (lf 6308806678) (lf 141304358904033)) (node (lf 87046201075363972919820304) (lf 140200551866543) (lf 140202699612367) (lf 3162419))) (node (node (node (lf 1351813) (lf 15033171975) (lf 1351813) (lf 1351813)) (lf 129204227498147) (lf 7969930299079227113608) (lf 8389533805)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 62128917192777) (lf 9445818464107210014928)) (node (node (lf 120407060603027) (lf 128657893703776) (lf 120407060603027) (lf 120407060603027)) (lf 33539064487963) (lf 423388948615282714) (lf 3187075)) (node (lf 3422855203) (lf 141300197744801) (lf 141302345490593) (lf 3342663))) (node (node (node (lf 6198790635083801870468) (lf 12080783412) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094009381) (lf 129206509461699) (lf 1135039063399415980)) (node (node (lf 117110136283283) (lf 16107618416) (lf 117110136283283) (lf 117110136283283)) (lf 29140480991253) (lf 8855446076609906966672) (lf 139654621610166)) (node (node (lf 6241361941) (lf 139654083887216) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 68725718605853) (lf 3162383)) (node (lf 88253503491431971867082756) (lf 13624713411) (lf 6644342821) (lf 3342703))) (node (node (node (lf 647199) (lf 92369177608216) (lf 647199) (lf 647199)) (lf 4228243495) (lf 15906480331) (lf 132507192090831)) (node (node (lf 819738705199775878) (lf 119859653066816) (lf 819738705199775878) (lf 819738705199775878)) (lf 12819292327) (lf 51132995510293) (lf 2089087)) (node (lf 14966595743) (lf 69823350956079) (lf 8523620447) (lf 3277089)) (node (lf 6715398561535624495238) (lf 117111747322053) (lf 132506789404841) (lf 12885991488)))) (node (node (node (node (lf 1597575) (lf 10200743943) (lf 1597575) (lf 1597575)) (lf 8560081976655523119240) (lf 43985364631560) (lf 130857723322570)) (node (node (lf 1812111379) (lf 119858042454056) (lf 1812111379) (lf 1812111379)) (lf 62126769446953) (lf 14966972619) (lf 141303419363565)) (node (node (lf 7969822186296669536392) (lf 128657088397396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 119311307448473) (lf 141304224751809)) (node (lf 123708011454623) (lf 9371806279240076607646) (lf 1144037465621381278) (lf 3277113))) (node (node (node (lf 319495) (lf 15704342535) (lf 319495) (lf 319495)) (lf 129205167055019) (lf 8560262142083443753096) (lf 68727060930605)) (node (node (lf 46732801122323) (lf 131953475846196) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827497287824) (lf 114912858317001) (lf 9445818464106941382832)) (node (node (lf 120409073901723) (lf 139653010145376) (lf 120409073901723) (lf 120409073901723)) (lf 279255615845777434) (lf 14899962058) (lf 3260675)) (node (lf 11208532131) (lf 1153027620231119008) (lf 1153045214564909264) (lf 3178833))) (node (node (node (lf 368657) (lf 13422362641) (lf 368657) (lf 368657)) (lf 11611234469) (lf 1053955576194228418) (lf 1957999)) (node (node (lf 117110136348821) (lf 105565599039546) (lf 117110136348821) (lf 117110136348821)) (lf 270246767524986916) (lf 6107603027) (lf 16712016057)) (node (lf 10805813397) (lf 35738221977629) (lf 68725987057741) (lf 3293455)) (node (lf 99517413531813) (lf 4899512387) (lf 6577225764) (lf 1105925))) (node (node (node (lf 1433735) (lf 105563317338136) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 1062963875027697860) (lf 140203907735727)) (node (node (lf 18143619768341) (lf 131954281152576) (lf 18143619768341) (lf 18143619768341)) (lf 35737953542169) (lf 414377900465750036) (lf 8523595838)) (node (lf 12819095703) (lf 11732417495893935505438) (lf 6376087631) (lf 3227941)) (node (lf 26940786647049) (lf 954875284611965060) (lf 136905372803241) (lf 15033171973)))) (node (node (node (node (lf 873787397950718084) (lf 1490951) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400875) (lf 110514274869385) (lf 1941613)) (node (node (lf 3422740499) (lf 131952670539816) (lf 3422740499) (lf 3422740499)) (lf 91882494649641645356941328) (lf 16040845519) (lf 141303419363537)) (node (node (lf 50031738724379) (lf 139652204838996) (lf 50031738724379) (lf 50031738724379)) (lf 101716973658265) (lf 1117015867454554264) (lf 141303956250817)) (node (lf 123708011454617) (lf 35738221944865) (lf 53332622934096) (lf 3277119))) (node (node (node (lf 1368199) (lf 16643981319) (lf 1368199) (lf 1368199)) (lf 1053944578930204834) (lf 12175328513094859710530) (lf 139104396091627)) (node (node (lf 46732801187861) (lf 12483739706) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 132505178595529) (lf 679987)) (node (node (lf 981886983952621714) (lf 16913318012) (lf 981886983952621714) (lf 981886983952621714)) (lf 104466155389082) (lf 122060489179290) (lf 3211529)) (node (lf 1351717) (lf 1597507) (lf 9445746397715736690848) (lf 3195229))) (node (node (node (lf 1417373) (lf 15033171985) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 5436448837) (lf 69826572574799)) (node (node (lf 1237015) (lf 15436562490) (lf 1237015) (lf 1237015)) (lf 270246767524872212) (lf 680003) (lf 8389492796)) (node (lf 4228128799) (lf 68723570810925) (lf 105180088500219139439820828) (lf 3162391)) (node (lf 96218610196643) (lf 46734412161093) (lf 15638257831) (lf 11275378728))) (node (node (node (lf 1695919) (lf 15436283928) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 6376005711) (lf 140203773485263)) (node (node (lf 252219172996694024) (lf 116561655005256) (lf 252219172996694024) (lf 252219172996694024)) (lf 66524279119897) (lf 118761551593620) (lf 141304358756543)) (node (lf 1318945) (lf 140200686117051) (lf 69825364451359) (lf 3309863)) (node (lf 252227970163572744) (lf 12027628456416746422278) (lf 1117024664621465768) (lf 15704342533))))) (node (node (node (node (node (lf 286727) (lf 16644087928) (lf 286727) (lf 286727)) (lf 128104984289447) (lf 927851487757353094) (lf 495455339820105802)) (node (node (lf 663569) (lf 139648178307096) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 7449731143) (lf 1974385)) (node (node (lf 101715631349909) (lf 131954818023496) (lf 101715631349909) (lf 101715631349909)) (lf 11511056563710483300376) (lf 6308905030) (lf 141304359002353)) (node (lf 53330676293657) (lf 105015911309487) (lf 123710025195679) (lf 3178801))) (node (node (node (lf 565253) (lf 13422878792) (lf 565253) (lf 565253)) (lf 102816082665643) (lf 128106595131529) (lf 7315742765)) (node (node (lf 10403094675) (lf 102266661453876) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 53331750395977) (lf 141303419347121)) (node (node (lf 102815008792731) (lf 138553095848026) (lf 102815008792731) (lf 102815008792731)) (lf 9150449853405433495704) (lf 52233044189211) (lf 9482770506747171569856)) (node (lf 1335331) (lf 106115691389105) (lf 123710025179297) (lf 3162439))) (node (node (node (lf 79791760533807327459983364) (lf 17046757502) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703013) (lf 129206375243971) (lf 139104396091597)) (node (node (lf 117108257235091) (lf 15033876576) (lf 117108257235091) (lf 117108257235091)) (lf 33538930286643) (lf 132506252353737) (lf 2089191)) (node (node (lf 4093911069) (lf 139653681234026) (lf 4093911069) (lf 4093911069)) (lf 68723839311931) (lf 68725718605909) (lf 3260685)) (node (lf 3020234789) (lf 5033746499) (lf 7181459523) (lf 3162479))) (node (node (node (lf 385041) (lf 16643981329) (lf 385041) (lf 385041)) (lf 7449485359) (lf 7315628109) (lf 13503584176538449985582)) (node (node (lf 100615582834835) (lf 139650460008506) (lf 100615582834835) (lf 100615582834835)) (lf 101167217803412) (lf 51132995625029) (lf 2097405)) (node (lf 6375858207) (lf 35738356244527) (lf 6510338139) (lf 3277083)) (node (lf 127005875314855) (lf 112713432342723) (lf 1071984270166769830) (lf 12482723845)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046741118) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521225897) (lf 44535120437257) (lf 131407546245291)) (node (node (lf 1712273) (lf 105564391079976) (lf 1712273) (lf 1712273)) (lf 62126769446959) (lf 14966989007) (lf 62129789599792)) (node (node (lf 6789122479188201341064) (lf 119860995244116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974297) (lf 123709622493385) (lf 141304358904001)) (node (lf 106113677910173) (lf 9371810785588751548590) (lf 140202699612319) (lf 3277107))) (node (node (node (lf 1613957) (lf 15033491552) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 8560226109437932765320) (lf 7584194637)) (node (node (lf 29138736029715) (lf 123157382692916) (lf 29138736029715) (lf 29138736029715)) (lf 7084346957107568115856) (lf 101553310987325458780586000) (lf 9445818464107210014896)) (node (node (lf 120409073885339) (lf 131956428636256) (lf 120409073885339) (lf 120409073885339)) (lf 279256166205636650) (lf 414381199000682522) (lf 3195139)) (node (lf 3422871587) (lf 141300197695649) (lf 141302345441489) (lf 3162443))) (node (node (node (lf 7379382255801213173892) (lf 1490961) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315234853) (lf 129207314800843) (lf 1080994218401956012)) (node (node (lf 99516339658901) (lf 16644489336) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286629) (lf 8855446076609906933904) (lf 2039929)) (node (node (lf 6241624093) (lf 138555109113976) (lf 6241624093) (lf 6241624093)) (lf 68723570860077) (lf 53332555767885) (lf 3211535)) (node (lf 95119098552483) (lf 13624729795) (lf 7315431461) (lf 3252619))) (node (node (node (lf 9961593105864873607174) (lf 98966247473176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 14027432133) (lf 132507192090799)) (node (node (lf 819742003801809030) (lf 123158187999296) (lf 819742003801809030) (lf 819742003801809030)) (lf 855785096552431766) (lf 50583239802948) (lf 69826438225983)) (node (lf 10671579287) (lf 69823350956063) (lf 6510338079) (lf 3293473)) (node (lf 8486285992611741450374) (lf 918844288368394372) (lf 136904835915977) (lf 13422862408)))) (node (node (node (node (lf 1335443) (lf 11274616839) (lf 1335443) (lf 1335443)) (lf 8560118005452542083208) (lf 43985364615176) (lf 130857723322538)) (node (node (lf 3422724115) (lf 123156577386536) (lf 3422724115) (lf 3422724115)) (lf 91880723694654925561987088) (lf 16040714443) (lf 132507192107217)) (node (node (lf 7969822190145161576584) (lf 131955623329876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288703145) (lf 123709622395033) (lf 141304224686305)) (node (lf 106113677893785) (lf 1581121) (lf 1843297) (lf 3309881))) (node (node (node (lf 581639) (lf 15704580202) (lf 581639) (lf 581639)) (lf 129205167022243) (lf 1663051) (lf 8389501005)) (node (node (lf 29139004497941) (lf 136351522422836) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827363070096) (lf 123709085573325) (lf 9445818463007429755056)) (node (node (lf 120409073868947) (lf 15705358442) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 14899962010) (lf 3293443)) (node (lf 11476967587) (lf 1153027620231053472) (lf 1013431976446263456) (lf 3211601))) (node (node (node (lf 630813) (lf 14227767313) (lf 630813) (lf 630813)) (lf 15906218155) (lf 1679437) (lf 69826572574827)) (node (node (lf 6641530511650192507012) (lf 109963645616186) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 270246767524986900) (lf 5704933443) (lf 2072701)) (node (lf 87971467575444) (lf 68723839311925) (lf 68725987057693) (lf 3326223)) (node (lf 774711505958748292) (lf 46734412128323) (lf 7248314404) (lf 139269))) (node (node (node (lf 1695879) (lf 116558433779736) (lf 1695879) (lf 1695879)) (lf 12819243183) (lf 1695823) (lf 140203773485287)) (node (node (lf 18143619768329) (lf 136352327729216) (lf 18143619768329) (lf 18143619768329)) (lf 66524816023605) (lf 50583239688212) (lf 69826371108926)) (node (lf 14966579351) (lf 106115691405495) (lf 8523604059) (lf 3326245)) (node (lf 252227970163589156) (lf 1630279) (lf 132506789159081) (lf 15033475168)))) (node (node (node (node (lf 1089541) (lf 1491079) (lf 1089541) (lf 1089541)) (lf 58827831877675) (lf 119311039013063) (lf 7584194667)) (node (node (lf 5570224147) (lf 136350717116456) (lf 5570224147) (lf 5570224147)) (lf 106114751783085) (lf 8781650092566125297862) (lf 141303419347177)) (node (node (lf 50031738740763) (lf 123159932829786) (lf 50031738740763) (lf 50031738740763)) (lf 106115288604825) (lf 1117012018828214424) (lf 141303956119745)) (node (lf 7084274890716363292816) (lf 292768064666533936) (lf 53332622934048) (lf 3350935))) (node (node (node (lf 1630343) (lf 16644104312) (lf 1630343) (lf 1630343)) (lf 1053944579064422562) (lf 113813212455107) (lf 132507057873101)) (node (node (lf 83417800140907063963435012) (lf 12886392896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959840803) (lf 132506252353743) (lf 6577340466)) (node (node (lf 1286173) (lf 17047535742) (lf 1286173) (lf 1286173)) (lf 12550750362) (lf 53332555817045) (lf 3227913)) (node (lf 29139809902627) (lf 4765294659) (lf 1153045214162190496) (lf 3277149))) (node (node (node (lf 1679517) (lf 1884177) (lf 1679517) (lf 1679517)) (lf 1062946280693907620) (lf 6241787981) (lf 69826572574767)) (node (node (lf 1677910035) (lf 128655343566906) (lf 1677910035) (lf 1677910035)) (lf 12349513892) (lf 679955) (lf 8389361724)) (node (lf 6375612447) (lf 68723570810909) (lf 105181121531399715726917660) (lf 3277079)) (node (lf 100616656707747) (lf 5167980613) (lf 16040911047) (lf 12080021509))) (node (node (node (lf 927837191354318982) (lf 128653061865496) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 7449747535) (lf 140203773485231)) (node (node (lf 252219172996677640) (lf 119860189937736) (lf 252219172996677640) (lf 252219172996677640)) (lf 35737953443865) (lf 14497259668) (lf 17114718399)) (node (lf 53328528793625) (lf 106115691372719) (lf 8523604047) (lf 3162411)) (node (lf 97318121824421) (lf 113812943986883) (lf 1117020816129196200) (lf 15704563818))))) (node (node (node (node (node (lf 286739) (lf 16912449541) (lf 286739) (lf 286739)) (lf 128105521160359) (lf 1035941177416278150) (lf 495455339820105770)) (node (node (lf 1187977) (lf 98967321215016) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 7449862223) (lf 62129856946257)) (node (node (lf 119307817394325) (lf 136352864600136) (lf 119307817394325) (lf 119307817394325)) (lf 11511308769138242289688) (lf 6308904982) (lf 141304359002337)) (node (lf 87045020344130017658339344) (lf 105015911309471) (lf 140202833862863) (lf 3211569))) (node (node (node (lf 1122437) (lf 14227767303) (lf 1122437) (lf 1122437)) (lf 129204361732267) (lf 128107668971721) (lf 68726792478797)) (node (node (lf 10403111059) (lf 105565196386356) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 62127843418185) (lf 141303419314385)) (node (node (lf 120407194837147) (lf 139652607492186) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 51133398278171) (lf 9482770504547611443392)) (node (lf 2617548835) (lf 141300197744825) (lf 141302345490641) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 10200743953) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094042157) (lf 129207314784459) (lf 139104396091565)) (node (node (lf 99516339626131) (lf 1884342) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834789) (lf 8265082710607389065360) (lf 2089143)) (node (node (lf 6241394717) (lf 136355548954736) (lf 6241394717) (lf 6241394717)) (lf 33539064504365) (lf 51133398294557) (lf 3293453)) (node (lf 3557105701) (lf 6644359235) (lf 7315677253) (lf 3285391))) (node (node (node (lf 253959) (lf 16912449553) (lf 253959) (lf 253959)) (lf 4228243499) (lf 14027432139) (lf 132507192090855)) (node (node (lf 100615985504407) (lf 109964048269376) (lf 100615985504407) (lf 100615985504407)) (lf 12819308727) (lf 51132995624981) (lf 17181941996)) (node (lf 10805829787) (lf 35738356244511) (lf 69825498701915) (lf 3178785)) (node (lf 127005338427555) (lf 117111478853827) (lf 136905372803303) (lf 12483338298)))) (node (node (node (node (lf 1204359) (lf 139271) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 43985364631620) (lf 130307900137643)) (node (node (lf 1204243) (lf 109962437656616) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 16040730831) (lf 62129655382064)) (node (node (lf 7969714099905612644488) (lf 123159530176596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719529) (lf 136904298930389) (lf 141304358772929)) (node (lf 106113677910169) (lf 9371810785588751548574) (lf 1144037465621479630) (lf 3309875))) (node (node (node (lf 73735) (lf 1884167) (lf 73735) (lf 73735)) (lf 102816082649251) (lf 8560262138234951729288) (lf 7584194605)) (node (node (lf 46730922074131) (lf 15436513332) (lf 46730922074131) (lf 46730922074131)) (lf 8855234388183685070992) (lf 101553901283135817486237712) (lf 8892402629997261095088)) (node (node (lf 102815008776339) (lf 136354475212896) (lf 102815008776339) (lf 102815008776339)) (lf 279256166205636634) (lf 423388398255423514) (lf 3219847)) (node (lf 6644097059) (lf 869299194036617376) (lf 123709622460577) (lf 3195211))) (node (node (node (lf 7379454313395251101828) (lf 1491089) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315365933) (lf 129207314768067) (lf 1135037413930401964)) (node (node (lf 117108525703317) (lf 16912924796) (lf 117108525703317) (lf 117108525703317)) (lf 33538930286613) (lf 8855446076609772716176) (lf 17249018089)) (node (node (lf 10805813403) (lf 139654620758136) (lf 10805813403) (lf 10805813403)) (lf 68723570860061) (lf 68725987057749) (lf 3244303)) (node (lf 99517145063587) (lf 111063963566275) (lf 7248560196) (lf 3187075))) (node (node (node (lf 1302673) (lf 12215058456) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 15906513101) (lf 132507192058063)) (node (node (lf 819742003734659206) (lf 15436611648) (lf 819742003734659206) (lf 819742003734659206)) (lf 1515577) (lf 50583239802900) (lf 8523726942)) (node (lf 12819095707) (lf 69823216705583) (lf 69825498701903) (lf 3178789)) (node (lf 8486322024707295297670) (lf 954873085387358340) (lf 128108608430249) (lf 14227767301)))) (node (node (node (node (lf 1597587) (lf 11275395112) (lf 1597587) (lf 1597587)) (lf 8560118009301034123400) (lf 119310502125765) (lf 129758144315562)) (node (node (lf 5570207763) (lf 15436415016) (lf 5570207763) (lf 5570207763)) (lf 91882494582086001678942224) (lf 14966972615) (lf 141303419363561)) (node (node (lf 7969822190145161560200) (lf 136353669906516) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288703129) (lf 136903761928345) (lf 141304224686273)) (node (lf 123705863938201) (lf 35738356260913) (lf 53332690051153) (lf 3277117))) (node (node (node (lf 1122439) (lf 16107044871) (lf 1122439) (lf 1122439)) (lf 837765199746654370) (lf 50033081278531) (lf 8389500973)) (node (node (lf 46731190542357) (lf 138550545711156) (lf 46731190542357) (lf 46731190542357)) (lf 3959857203) (lf 132505178595533) (lf 811091)) (node (node (lf 837756402579759250) (lf 16108011632) (lf 837756402579759250) (lf 837756402579759250)) (lf 12752216234) (lf 122060489179290) (lf 3350935)) (node (lf 11476983971) (lf 9445602264933327044768) (lf 1153045214564909216) (lf 3342673))) (node (node (node (lf 630829) (lf 14228267092) (lf 630829) (lf 630829)) (lf 11879686309) (lf 5167996997) (lf 62129856929871)) (node (node (lf 7822122132367603810436) (lf 116560715481146) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 252230719546621972) (lf 5704933395) (lf 68726792364093)) (node (lf 1302559) (lf 68723839311917) (lf 68725718556749) (lf 3227925)) (node (lf 810742502000967812) (lf 5167947843) (lf 16040927463) (lf 1089553))) (node (node (node (lf 1433759) (lf 119856968712216) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 5436465227) (lf 131407411994831)) (node (node (lf 18143619751945) (lf 138551351017536) (lf 18143619751945) (lf 18143619751945)) (lf 31339638497305) (lf 119311307415701) (lf 69826371108926)) (node (lf 14966841503) (lf 106115691405487) (lf 6376087583) (lf 3211559)) (node (lf 252224121671548936) (lf 4899528771) (lf 136904835670185) (lf 1884165)))) (node (node (node (node (lf 73733) (lf 12483354682) (lf 73733) (lf 73733)) (lf 58827831894059) (lf 128107668906183) (lf 68727060930667)) (node (node (lf 5570256915) (lf 138549740404776) (lf 5570256915) (lf 5570256915)) (lf 106114751783081) (lf 1712209) (lf 132507057856721)) (node (node (lf 10404224882845128286226) (lf 15436824666) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9150449853405433594024) (lf 1117015867454455960) (lf 141303419248833)) (node (lf 8264866511433774596240) (lf 292768064666533920) (lf 53332622835744) (lf 3195205))) (node (node (node (lf 1122313) (lf 16912449543) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 83418980732527781374738436) (lf 13423263816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840787) (lf 123709085556937) (lf 2089209)) (node (node (lf 1946378261) (lf 131957099724906) (lf 1946378261) (lf 1946378261)) (lf 104466155389082) (lf 68725987057755) (lf 3178765)) (node (lf 2751766563) (lf 5033730115) (lf 876643) (lf 3342685))) (node (node (node (lf 1679533) (lf 1884305) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 7315529805) (lf 69826438324303)) (node (node (lf 2080579607) (lf 131953878499386) (lf 2080579607) (lf 2080579607)) (lf 12349513876) (lf 6107586627) (lf 68726725247036)) (node (lf 4228112411) (lf 95507501207548606221221916) (lf 105181121517887267174711324) (lf 3162395)) (node (lf 127004935774371) (lf 5704851525) (lf 16040911015) (lf 12080685108))) (node (node (node (lf 139273) (lf 131951596797976) (lf 139273) (lf 139273)) (lf 12819226791) (lf 6375989323) (lf 9372026984762366017742)) (node (node (lf 88520954929301) (lf 123158724870216) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023593) (lf 118761551593620) (lf 17114587327)) (node (lf 53330676293663) (lf 106115691372703) (lf 8523603999) (lf 3195179)) (node (lf 101716168335525) (lf 127007083520195) (lf 1117024664621220008) (lf 16107044869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x254e45e82f51145 0x255645e82ff1111 0x13fa4abc2f51179 0xc4c08a495981a2) (w 0x25761e5861292b7 0x1d324afc74d00d9 0x34036872d0fa2 0x258e22483ce92c3)) (q (w 0x1b6a4b2c3df11fd 0x25a6315896786aa 0x11344b5c58b0a65 0x190c320806092db) (w 0x1ca43e7873e92df 0x25ce006897180b2 0x1d02394c7290019 0x25de02c89758e5e))) (q (q (w 0x7244b849798e9a 0x1cb40064971801a 0x25964b2890e92f7 0x14d24bec3d90b9d) (w 0x5dc29a497f826a 0xf442e949818672 0x11ac12a80609307 0x16fc3108604930b)) (q (w 0x26260dd82e2930f 0x181a4c5c6670c31 0x18624c6c5bf0c3a 0x1704006498f846a) (w 0x174a4c8c72f0e5a 0xd2c169499387be 0x134c2784995856e 0x1ea63e687a8932f)))) (q (q (q (w 0x8416b49998e9e 0x267615b899b8046 0x1b723bcc7cd0ef1 0xaac1dc499f8a7e) (w 0x268e2b386f29343 0x1bca4d2c37b0671 0x844cb49a78ac6 0xfa427c4997804a)) (q (w 0x26ae1a286dc9353 0x844d6c4d109e1 0xaac1db49af804a 0x26ce32d86ee9363) (w 0x26d628284850ddd 0x1bca21ec43d079d 0x1f443b049b78ad6 0x1b4090874d0ec3))) (q (q (w 0x1bcc24386f09373 0x26f60bb83909377 0x13e23afc7cf0ebd 0x191c03049bf87d6) (w 0x270e2b186ee9383 0x167c4e2c47d0ddd 0x9fc03e49c78ade 0x272e4d787ee9393)) (q (w 0x1fda322c6451381 0x18ac36c49c18d92 0x273e35d84f0939b 0xcba4e8c4ab0b3d) (w 0xd8c4db49d38696 0x1b439b875493ab 0xc5415583ae8e6f 0x275e14f83ae8eab))))) (q (q (q (q (w 0x27124d0c3151341 0x18ac36d49c588f6 0x1e6a4edc34513b3 0x1b41b987510f8e) (w 0x27064e087e093bb 0x1fda4efc29303f5 0x1aba4f0c8030d82 0x194c37749e38bd6)) (q (w 0x279e15583b093cb 0x16ea4f4c6b71325 0x66c08a45bb8a2a 0x10407e49eb863a) (w 0x27be33886b293db 0x1b924f8c1990b6d 0x11a41f849f38e2e 0x1f3c3d649f58796))) (q (q (w 0x71c17b82d68f5b 0x1f043e449f78172 0x27e603686630ea6 0xb524fdc3df0b9d) (w 0xd5436e49fd8172 0x280631086d893ff 0x1ca2501c3630769 0x9a411047298e56)) (q (w 0x28162a786d88e57 0x281e26880b909dd 0x27ea39fc73f00b1 0xd041694a098c3a) (w 0x26b2505c2f5056e 0x2d416a4a0d8172 0x28462558688941f 0x25ea4bcc97900d9)))) (q (q (q (w 0x1cb2397c72f07b2 0x1b24427472d8fa2 0x18742e7485f90be 0x1b6a509c5bf12f7) (w 0xf842e74a158c42 0x1ba250bc5bf0c46 0x1c543704a198c36 0x28762b185329437)) (q (w 0x173a50fc4db0e51 0x3441714a2187ba 0x2896255868e9447 0x1954513c56b0ddd) (w 0x28ae2df85d09453 0x13ba382c7050dc1 0x19543774a2d89a2 0x28c626886bc945f))) (q (q (w 0x17420bec17d0b3d 0x1bca519c5bf0c42 0x15942cd4a3586c6 0x28e626884ec946f) (w 0x13b251dc6530d5d 0xa4c3454a3d87be 0x28262df8a08947f 0x36c520c4d10a0d)) (q (w 0x29160e382d69487 0xcba523c1c705b5 0x71c1694a498682 0x2936255859a9497) (w 0x1b2527c0b905ad 0x186c2e749999332 0x27964f286b094a3 0xc9227fc3d109fd)))))) (q (q (q (q (q (w 0x167218fc31f01a2 0x2ac27f43998732 0x294e1a586dc89ff 0x141a52ac61b0db1) (w 0xf442e74a5781b6 0x296e0dd85d294b3 0x297626c85650a0d 0x28aa3a7c74f00d9)) (q (w 0xda43784a5f8c3a 0x298e2698a3c94c3 0x1bc2532c40d03f5 0x194c3094a678ca6) (w 0x29ae1ef840e94d3 0x1bc2536c31d075d 0x18ac3444a6f9406 0x29ce0a2859c94e3))) (q (q (w 0x1a3a53ac5030825 0x18bc2e84a778526 0x29ee15b82d294f3 0x3843a887c70eb9) (w 0x1f3c3e2475d80da 0xa401685008f8b 0x29fe1e5845294fb 0x1af23a5c7cf0e95)) (q (w 0x16fc49a4a81856e 0x2a1615b88ba9507 0x23f24e4c03b1391 0x11bc26348fd87be) (w 0x23741a288f0950f 0x2a2e23c85049513 0x1b72546c57f0de5 0xe32539c55514e6)))) (q (q (q (w 0x19321c6c38f00ee 0x22f21c7c05d00b6 0x2a463788a8f86d2 0x17442ea85c107c5) (w 0x1e963e787a49527 0x1926324805f0c95 0x1aca325c0db05d9 0x243254ac71f098a)) (q (w 0x18ac48a4a9789b2 0xf4424f842a9533 0x2a7636489109537 0x67a54fc21b1319) (w 0xcda550c167029e 0x159c3774aa3846a 0x2a9e29f86d8954b 0x2302554c96f0dd1))) (q (q (w 0x5ec1d74a9d953a 0x2ab6024810c9557 0x1792557c1b503ad 0x362558c50b07ea) (w 0x2ac2559c0a502a2 0x244a558c6530dda 0x1f443cf4ab58c3a 0x2ade11983368f3f)) (q (w 0x1e1a3d0c7cd0f41 0x25d614a805912ea 0x1b62396c72d0019 0x14fc4864ab98aa6) (w 0x2af636285f89577 0x141255fc6b70b9d 0x2b0e2ba8ac189b2 0x1d1e02c87c10e8d))))) (q (q (q (q (w 0x2aaa562c14b05a9 0x2b1436e4aab850e 0xd7416a4ac786ba 0x15c43794ac9816a) (w 0xd6c2a980589597 0x2b3636d86d906ba 0x1554567c35d0db9 0x2b4e24f859e95a3)) (q (w 0x184a56ac2550471 0x1d2c0364ad78882 0x2b660a586dc8e97 0x1b8a56dc22d066d) (w 0x186c3454add92de 0x18f431f806095bf 0x2b8e0b8833895c3 0x2b34314862700b1))) (q (q (w 0x1b43a687d10e82 0x14e23a0cad10cbe 0x12408b474d8c1e 0x2b96226849c959b) (w 0x184a573c0490861 0x1ad2574c44d0cee 0x1aca247c6ad091e 0x184a575c49b091a)) (q (w 0x18ec3714aed889a 0x16cc0cd851c8dc7 0x11342994aef8b72 0x2bce32a86f095e3) (w 0xe7a57ac0490229 0x8e257bc18505e6 0x27d257cc1cf03a6 0x11a453f49f5805a)))) (q (q (q (w 0x2ace0148ab294ff 0x752550c0891541 0xac0eb41d58056 0xfce01683f283af) (w 0xfc21f6c02d07d9 0xec0f643f1805a 0x7be01d81ee83db 0xac20d0c0890341)) (q (w 0xe407742b18116 0x7ae01d81ea81df 0x3b2075c03901d5 0xe407440ed8072) (w 0x67e044819e81d3 0x12a026c0370099 0x2240d1404b806e 0x226044819c8347))) (q (q (w 0xaca0cec08b0569 0x22c15642b38116 0x22e04582ae855b 0x35a06cc02901b1) (w 0xa406a40d78052 0x35604684c88053 0x131a157c08d0995 0x23426742b5811a)) (q (w 0xde01b804e898f 0x101a016c02d07dd 0xf4202404f807a 0x101601e840887df) (w 0x2a1a203c08d0999 0xc6416e408d811a 0x13261298aae8813 0x11a05ec0210179))))))) (q (q (q (q (q (q (w 0x2142574047803e 0x12c604284b0895f 0x112021c01f0085 0x2142564045803e) (w 0xf8e01283e2895b 0x7621fdc03507f5 0xc407041d98066 0x72e01181ca81c3)) (q (w 0x2fa14ac0830529 0x2040c440bf8042 0x62e040818a8313 0xa6a0c3c081030d) (w 0x20c14b429b8106 0xa660418298852f 0x32265c71913e1 0x1ccc00644cd8e62))) (q (q (w 0x3639a800c899f 0x162398c74500b1 0x1d2402c47338e86 0x1cd63a8806c80b3) (w 0xb02036c75300d9 0x1e2c16047438f1e 0xb063c682c08e8b 0x1df23a4c7cf0eb5)) (q (w 0x1f3c3cc47518f9e 0x1d163e787448ea7 0x1dfa3adc7d10ee1 0x1f443d747718fa2) (w 0x1dfe3e887ba8efb 0x1d5a39ec7cd0e79 0x1f343b947578f9a 0x13363e684cc8ee7)))) (q (q (q (w 0x1cc2267c7c7099d 0x1f1c39a47318f8e 0x1db63e0876c8e6b 0x1b2006c7c10019) (w 0x1e743ba406d8f82 0x1663ce80588eeb 0x6a01cc0390035 0x1f4c00d407580ea)) (q (w 0xee01d801a8f17 0x6a01ec03d0035 0x1cc00d407180e2 0x1e36408801a80e7) (w 0x6a3c7c81f0035 0x20c400d4799902e 0x1ebe40c801a8f3b 0x6a3ddc8250035))) (q (q (w 0x211400d47c1906a 0x1f3641e801a8f8f 0x6a3e7c82d0035 0x207400d47d19082) (w 0x2046411801a8fa7 0x6a40bc8290035 0x3c03e401b9072 0x46008807c801f)) (q (w 0x11a009c01300f9 0xbc0214047805e 0x11601780448087 0x10a023c07f008d) (w 0x1fc022404380fe 0x136013804c808b 0xda025c0270095 0xac2644027804e))))) (q (q (q (q (w 0x7600e878a8057 0xce201bc7d70f19 0x1f9c3c7407d86ea 0x1e2e3ed87988993) (w 0x1eba3c6c7f90f39 0x1fb43dd478f8fbe 0x1e763fe87c08f33 0x1f323d7c80d0f8d)) (q (w 0x1fd43e747bb900a 0x1f1e40487d08f83 0x20423e6c7e30fa5 0x1fc440b47cf8fd6) (w 0x6e400801a8fa3 0x1f4e0c282fd0745 0x1f5e30982550c31 0x1f6e15b82f11495))) (q (q (w 0x26523efc0cb05bd 0x1f5c32847e7838e 0x17409b47eb8c26 0xf2c1f487ea8fdb) (w 0x1ff612886148feb 0x9a400c08b04b2 0x5d40744027810e 0x1d40388592810f)) (q (w 0x164403c858e900b 0x164603b85928b1f 0x24fa404c49b0d06 0x173a406c62b0c42) (w 0x205e3ce88118b7e 0x206654186210b9d 0x4da40ec8111289 0x28bc464481f82e2)))) (q (q (q (w 0x18844a248239196 0x2a3c379481d903a 0x5d407648259176 0x125c24983ce9053) (w 0x18643eb8236905b 0x184a3ebc07b0926 0x2b8430a483195c2 0xa040dc4835846a)) (q (w 0x5ac0cf483984fa 0xc0c02081fa833f 0x210631088c8907b 0x2116444830310dd) (w 0x25e24cac0d305bd 0xe72525c4a90946 0x125c2184a87868a 0x14fc4914aaf891a))) (q (q (w 0x15944934afb925e 0x15d448e49279266 0x1f6a493c9270ad6 0xbe445147db8682) (w 0xbe44534afd9112 0xbd44434aff911a 0x257a443caff05fe 0x1d9c0c34aff8ec2)) (q (w 0x2c0e05c8a449603 0x13b2582c6c5115d 0x2c262a68b0787c2 0x2cc1a387290e7e) (w 0x29ec2e085c30176 0x2c2e15b86bd05ae 0x1daa586c6c31185 0x24a2587c1870e62)))))) (q (q (q (q (q (w 0x1b0444b4b118d82 0x2c561b7875c9627 0x47a58bc3d907f5 0x16fc35e4aff95fe) (w 0x214040859e9633 0x2c76360893a9637 0x26da58fc7570e65 0x1f6c4754b2186d2)) (q (w 0x2c9626c86bc9647 0x2c9e1b8836f12f1 0x17444af862312ed 0xa2e145868c9653) (w 0xe72595c2931449 0x240a596c29305e2 0x762597c93f0956 0x2cc60fd81f9034e))) (q (q (w 0x70e1a381c305a5 0x251a599c2930739 0x166a59ac89d165a 0x137c35e44a5894a) (w 0x13fc16b4b378b8a 0x20bc4bc44ff8ba6 0xdc43794b3990ba 0x2cf61b486f29677)) (q (w 0x18e631c80590f85 0x229a270c4e10999 0x135c39447c3967a 0x13a42e94b3f89aa) (w 0x2d0616b84e98d6e 0xbe40e1c2b70385 0x15442a689769687 0x2d1e2498a7e968b)))) (q (q (q (w 0x29ea4dcc2691371 0x71c2ea4b49838e 0x16fc3308b289697 0x233c364893a9653) (w 0x2d3e0208414969b 0xea5a8c04103f1 0x2d325a9c013001e 0x2ec16a4b558dca)) (q (w 0x2d6615b834916af 0xd040bfc17f073d 0x2d76115861496b7 0x2d7e478865511e5) (w 0x23ba5b0c3df0ba9 0x15ac37983690d82 0x2d964e2859a96c7 0xf5626a83d509d9))) (q (q (w 0x2d9e26b80b309dd 0xadc0e38b411615 0xf545b384cc9617 0x1d3c4af873f168a) (w 0xf8427a4b698e96 0x1d2c4af873f168a 0x2dae08c832e968b 0x1d3c09082690665)) (q (w 0x2db626784cd0eca 0x25e21e1c3c30d79 0x9b40fa4b6f84d2 0x27a42764b7184ca) (w 0x1cf402249e987be 0x2dd61ef84f096e7 0x23e25bbc6c91271 0xd0457b4b798fb6))))) (q (q (q (q (w 0x2df658e894c96f7 0x8da58ac3711629 0x135c3964b7f836e 0x19544954b8189aa) (w 0x17045b64b83925a 0x13442bf86bd0b86 0x11842784b6d890e 0x15ac5204b85945a)) (q (w 0x2e262e181d8970f 0x1cba4c8c5c31321 0x264435e85d3057a 0x1cfc1ea872c8e5f) (w 0x22c432a88b287ab 0x2e362df88b09717 0xf563a583d512bd 0x294a5b2c56f16c9))) (q (q (w 0x12142824b8f8a9e 0x26d62be89b49723 0x16725c9c2f91691 0x61c2cf4b9582b6) (w 0x2e5e3b4895f138a 0x2e5a5ccc63712ed 0x70c4bb895f0ade 0x137404c85069737)) (q (w 0x2e760e189768133 0x2e7e01a80310a15 0xda41b783711735 0x1b0c36088c69737) (w 0x180e30182229743 0x27142a98b0f0b3d 0x2e625d1c56f16ca 0x2e5c52986db0aa6)))) (q (q (q (w 0xdbc1b8834b14e6 0x219441d880306d2 0x2e9617c82f70ad6 0x257a5d3cb550fce) (w 0x141a5d1c9771746 0x2e9a5d4c09109ba 0x9345d14ba79742 0x2b4436d8a7b0aa6)) (q (w 0x1f64424834b14a6 0x7041114bab902a 0x1d443a081210662 0x1cc439f86ef0eca) (w 0x154c12680ad0ad6 0x2b4436d8a7b05aa 0xadc1a58bab14a6 0x21241b4836f06e2))) (q (q (w 0x3823a0c8150fb2 0x2762858505013a 0x1f644248b99172d 0x154c568856b102a) (w 0xdc41a58a530db6 0xbec1b480e186de 0x12925cbc5210e82 0x1b0c44e44a58aa6)) (q (w 0x2d545d38889172e 0x2c7e58f80be972f 0x2dba3ddc0110f75 0x29ec19686f1049a) (w 0x294c36d8553056e 0x443c54b6f8696 0x2e5e5cb89b69733 0x2e9e2ad87310f79)))))))) (q (q (q (q (q (q (q (w 0xbe45d5c6c3125d 0x23125d6c8c50fce 0x2eb444a4bab9756 0x257a5cbcb55172e) (w 0x3ea5d6c1650ad2 0x104a5d7c16302b6 0x22825d8c4a107f2 0x2ece5cb8b550fce)) (q (w 0x253a5dac7e716a9 0xbe45dbc8d10d86 0x2e5e5cb88a11766 0x2c025d9c53f14a5) (w 0x2d942ce874b0286 0x14943794b019636 0x2ecc4494525865e 0x2ed45dcc8951127))) (q (q (w 0x294a5dacb9716aa 0x153c55d4bbb95f6 0x2d545cb8bba9577 0x2c325ddcbb505f2) (w 0x2e5c5aa8bbb1766 0x2ee45da82f91756 0x1e3a586cb9716aa 0x212c00780130022)) (q (w 0x2e5e23382b49097 0xd345d5c6370db5 0xd3422f89789767 0x1b7436c859b16ca) (w 0x2ed6379836f06e2 0x228c5dcc6c9115d 0x104a586cb0d1777 0x257a5dec9c5090a)))) (q (q (q (w 0xa2a5dfc37106de 0x2042d0428b8cba 0x1b2444b4bc1810a 0xadc1a48a0e9787) (w 0x2f161118332941f 0x1a245e3c46512ed 0x23325e4c6ed177e 0x292c2cf4b7796ee)) (q (w 0xd245624bcb830e 0x11942308b4a958b 0x1b244444bcd92ee 0xd2416a4bcf912e) (w 0xda415b8bcb1602 0x1bbc32d87350ed6 0x2f46379836f06e2 0x142427683db07f5))) (q (q (w 0x25dc00587a909a2 0x2efc58a83d50e9e 0x25da1eac36f06e2 0x2c565df8bc908ba) (w 0xcb405981611371 0x26e615b82d5065e 0x23145e4c6c91251 0x2b1615b8ac497a7)) (q (w 0x1e40378aa908a5 0x29409b83cb08d2 0x13f429a853302a2 0x232a037ca7d09f2) (w 0x208253ec8bd0e2e 0x2f2a554c8370e2e 0x2f4439a8ac50ed6 0x2b1458082d49797))))) (q (q (q (q (w 0xdbc1b882b70692 0x2f2a580c6f306d2 0x1bcc1b4836f06e2 0xa25e5c6ef0cb6) (w 0x198a5e8c151014a 0x1b43e481c71652 0x142c0798a449653 0xadc5948485138e)) (q (w 0x2d0c1b783710dde 0x2c6c17c8a0f133a 0x166a5eacaa90de6 0xdc45258bbf179a) (w 0x2f2a5e6cb1b06de 0x2e7c4ce8b431636 0x71c0fb4b9f85f2 0x2f34017c02f0066))) (q (q (w 0x2d0c37786f30cb6 0xce17c8a0f133a 0x2ef25e5c4610b35 0xcc5ea4bbd8082) (w 0x272019c6f306d2 0x271c0c387670e92 0x16723b3c6ef090a 0x61c5e6c59f08ba)) (q (w 0x2e6c3b387350ed6 0xdc44ce8b011636 0xda455482f906de 0x1cd43b547678de6) (w 0xcc3b34aa9830e 0xcc5cf8b0d0ad6 0x14e2019c56b161a 0xcc5e7476782e2)))) (q (q (q (w 0x14ba019cb77169a 0x2d2a580c52b08b2 0x2e6e28083d11432 0x167a019c03317a5) (w 0x2e7e2558a4d028e 0x2dba5eac7e70065 0x1bcc4dd857115a2 0x1f6442485210e82)) (q (w 0xcc5ea8893102a 0xbec07086f28e83 0x1c941ca82f90ad6 0x1d0458680330daa) (w 0x3845c9889481c3 0x2272070c0330696 0x2e9437947418fce 0x22743a0892f0ad6))) (q (q (w 0x14ca019c0e10066 0x124422940e18ece 0x1d9e36488ee8e83 0x1bca199c0930665) (w 0x187447847e7924e 0x2cb61a08b2c9127 0x2dbe17b8a0f1739 0x1bcc41283690ecd)) (q (w 0xda45964b9d864e 0x2e762b58b9c965b 0x2e725d2c3c707f5 0x13442824b9d8e26) (w 0x2d325ebc3f517ab 0x2e760198b0d173a 0x27625ecc6c31195 0x2f665ec8bdb8696)))))) (q (q (q (q (q (w 0x1b2442e471b8e36 0x292e0428a4a97bb 0xcc586871b1739 0x2e7626d85048e37) (w 0x1c6e019871b16c5 0x180a5b1c2950d1d 0x2c4401941b18362 0x1e841f140338e36)) (q (w 0x2ac5cd46038b82 0xbe415b81c705ae 0xcc450894f12a2 0x2c4605585008e37) (w 0x2e6e0c1814b0b39 0x2d225efc3f71739 0x134c2764be18682 0x1c6c585891a97c7))) (q (q (w 0x202c499894f05f2 0xcc45088691086 0x210e39e87328e37 0x1c6c450871316f1) (w 0x1c6e0198b0d12a2 0x2edc585c34b1725 0x1c6e01988a10e36 0x1e7c4bb81c51525)) (q (w 0x2de623483ec961b 0x2f9e27c8be58796 0xe8238dc71b1775 0x7e25f4c2fd030a) (w 0x1b6a5f5c26504da 0x2fbe1a68bed8c66 0x2fc653984a50e7d 0x15545f9c34f0db9)))) (q (q (q (w 0x154c31886d897eb 0x2fe632e86f097ef 0xb5c2e880ad1321 0x2dbc5fdc1c70c5a) (w 0x219c41f82b717fb 0xeba5ffc2f9100e 0x66c1888b31050e 0x1de45ff8883008a)) (q (w 0x196c5df874f0e7a 0x25344a488cf05f2 0x102c38c883f10ce 0x1bbc1b7837106c6) (w 0x17445c481f697ff 0x2c9c5fd862d008a 0x2d0c0e38b490692 0x2efc3a7873d0ef2))) (q (q (w 0x1fa442888210cb6 0x2ffc47a888711e6 0xdc420582b70dde 0x2cd25c4c36906de) (w 0x1bca59ac8f50682 0x1b244674b899712 0x2c545b383d497f7 0x257a1eac57d16b2)) (q (w 0x6bc5e24bfd97fa 0xb4405981f70242 0x1af44bb8b85056e 0xadc2688b591372) (w 0x1dc43b08b4305f2 0x1c645a641af92be 0xbe45f088f285a3 0x14340374b4d928e))))) (q (q (q (q (w 0x281c5e2c8e9170b 0x15f42ba8b1511d6 0x21443f48563064e 0x2d0c50783691042) (w 0x281e17b836911ea 0x2e1458187db11d1 0xbdc15b83271646 0x2c0e1a08b328fb7)) (q (w 0x2c0c428882117f9 0x1bc432e87db0af6 0x158c15b899b1376 0x1f6e5a68a0705ee) (w 0x15d41ea8bc511d5 0x21443f48563064e 0xbe45a183691042 0x6ba503c36911ea))) (q (q (w 0x2084474874f16e6 0x266c59a8b0310a2 0x19745918b85056e 0x158c20583270caa) (w 0x15fc5a687db140e 0x281c37885750afa 0x23d20d7cb4d0fb6 0x6bc3edc2f905e2)) (q (w 0x1c6c5c482d10e46 0x281e2318b4e835f 0x1bb459384a70d12 0x129c53a80fa962b) (w 0x257c3b58b6f0316 0x2c54378865d0e6a 0x1040e1857f0afa 0x120c20940fb941e)))) (q (q (q (w 0x2cf4479418b938a 0x1dae1b48b028907 0x120c3b587671049 0x482241c7db064e) (w 0x1e0c3b28223166e 0x1b439a895f0e5a 0x584049813f04d2 0xcb44dd86f1037a)) (q (w 0x70c50582d5065e 0x218c47983690682 0xadc4a388370ffe 0x62c58a41bd8fb6) (w 0x214441088e70082 0x3ec473418b86d2 0x62c58188511042 0x16540e1899b141e))) (q (q (w 0x3ee0de87db056e 0x23a4037c51100dd 0xc9c2ba83d511d6 0x214415b899b0ac6) (w 0x62e1b488731042 0xf6c27880b316d9 0x23a42688b5912ee 0x15d44af88eb00de)) (q (w 0x266c2b183270afe 0x1be4108851056e 0xf561ed854309d9 0x239c439865d00dd) (w 0x62c58189bb0de2 0x120c0de80fb0386 0x6bc16887230fb6 0x1643db406f8e36))))))) (q (q (q (q (q (q (w 0x98414c40fb895a 0x2c9a0c5c1fb03ee 0xc428441af88b6 0x1b2449b4035806a) (w 0xc441d941bd9196 0xdbc5fc41c38336 0x214041868c85a3 0x1dae30e86888907)) (q (w 0x12b2037c06f16a9 0x1bc5e747db8f66 0x23ae517893480df 0x297a53ac71d0dc9) (w 0x29d458e4b03838e 0xf3424883ee94eb 0x252459688f68923 0x2c7605c8b74962b))) (q (q (w 0x352388c7110dc9 0x1c4458a4b238912 0x1c46037871b14ea 0x16da53ac4d11121) (w 0x1c445894b158336 0x2c2c4a3406f80de 0x15242a58b268e23 0x2cb625386889627)) (q (w 0x2f640378bdb0e21 0x2f6c44d471180de 0x6a412082229667 0x1bc3888b328483) (w 0x2ac4c184fa80df 0xbe40e384fe9307 0x1b8e38a86e289ff 0x1adc27f89191226)))) (q (q (q (w 0x1bbc32f84850a0a 0x2cce26d86bc89ff 0x2ca259ac7150dc9 0xdc434282b709fe) (w 0x1bbc1a3834906de 0x76414c81f489ff 0x170c3bb87871653 0x2d3659a883e966f)) (q (w 0x2d3427f82f91335 0xaa435844ff856e 0x220c38f81c2969b 0x2d225aac8cf11ee) (w 0xbe4037871b09fe 0x219c4f9885089ff 0x13fe1b4806f09fe 0xadc16b80ab09f9))) (q (q (w 0x24625b6c2f9038e 0x23a426586451436 0x2db448c88570fe2 0x1bc38d84ff0ac6) (w 0x27cc47a44cb86d2 0xda403784cb129a 0x13fe269852a8997 0x13a43978b370d79)) (q (w 0x266c16b802f0166 0xbe17c82b7038e 0xda41b78685068e 0x45a274c2f91692) (w 0x2202397c19b0622 0x233438a81c313ee 0x132c274894d11ea 0xd8c03782b70e36))))) (q (q (q (q (w 0x27140d741c386d2 0x2cc20d7c4130822 0x1b43bc87890532 0x1040d783f90e9e) (w 0xdbc1b8850d1212 0x201c433883f06d2 0x6bc0178918835f 0x2d5417c8b43141e)) (q (w 0xd8c3428b35129a 0x1bba017c36906de 0x105442941af8af2 0x70a03fc08500fe) (w 0xbe037871b005e 0xba0e1c3d109f1 0x4c01c402f9742 0x2c2c5bb44138022))) (q (q (w 0xaec16a402f805e 0x5944af44cb815a 0x1fc618b82dc89d3 0x20fe2e182b90d79) (w 0x25c2429c35b1755 0x5ac04448578382 0x220635c82d290cf 0x117407d49718ba2)) (q (w 0x1b6c36c835906ae 0x12b458687b481f7 0xcf413d8ad493ef 0x59c2da4a1b8672) (w 0x2c3612a833c95ab 0x10c259bc3c90809 0x2e42784b43898a 0x2d5609685389693)))) (q (q (q (w 0x193a5b6c3630671 0xb7a5b7c05d00b6 0x7245154b7381a2 0x18dc1ab86de970b) (w 0x2e2624985388dbf 0x25ca5d5c54f0db9 0x2ec5e2c3e107b2 0x2f6635b84f0979f)) (q (w 0x1ca25f0c29303e9 0x17425fec5c10b86 0x71c5154bff838e 0x1af42e384ec9803) (w 0x13ae27582d69807 0x1af4602c5cb09e1 0x300e60186d8980f 0xb4a604c2330c29))) (q (q (w 0xbb2605c1c906a2 0x1b6a606c1e106fa 0x1c643724c0f8696 0x16e428a8b229823) (w 0xa12591c19b0b6e 0x26ca609c1e3053e 0x15bc37749b38afa 0x28b260bc65b182b)) (q (w 0x28b260cc14d0292 0x30641cf81470286 0x116c22e8a389837 0xe840a2839c983b) (w 0x196c2be86f4983f 0x308e17d89fc9843 0x2d6a565c3711595 0x16342994b5b86ce)))))) (q (q (q (q (q (w 0x1cc43cb835e984b 0x30a62a789cc984f 0x10e22b6c56d1729 0x155c36c4b95877e) (w 0x1e32616c6351857 0x1c5c4f34c2f8d82 0xd84398879693cf 0xd8c08c83389863)) (q (w 0x30ce2b386f30a56 0x2fb25b1c45d16c5 0x144427d4bed86b6 0x30de049811e986b) (w 0x18d45a584610db1 0x30ee32f874a9873 0x1412383c7070dc9 0x2d5a61ec57d07f2))) (q (q (w 0x8e419e4b5786a6 0x31061aa839c987f 0x1852621c2830721 0x8cc19f4c4584f2) (w 0x3126122839c988f 0x312e269854509dd 0x27ea626c5450db9 0x12ba5ecc3df17b2)) (q (w 0x12c2627c5a108f6 0x9841ce44b188f2 0x6b40d382d284c3 0x9861358260835b) (w 0x5760ad815d0de5 0x3146299849b0c25 0x184a284c4d10a11 0x28e2629c44d0cd6)))) (q (q (q (w 0x1b243fc4c558a9e 0x315e2ba86f28ff3 0x1aaa62cc36d12f1 0x15d42834c5b897a) (w 0x317e24f842c98bb 0x31861e985c10ba5 0x71c52286b91325 0x317626c8c5c98c7)) (q (w 0xecc1d786a90e41 0x319e2a284ec98cb 0x14d2622c2811889 0x31140f64c69826e) (w 0xd7405a82da988b 0x31b62bd86f298d7 0xd64637c54b0db9 0x31ce15f832c98e3))) (q (q (w 0x31d626c85650a09 0xb6a569cad30855 0x16e263bc3510392 0x15d451746958d2a) (w 0x31ee0b680e898f3 0x31f631b83570db5 0x1045a784b10821 0x12c62ba8b3c8823)) (q (w 0x30223f1c7f90fc5 0x2e463147f98cf2 0x318e18782ec9813 0x31fe0e082b905ad) (w 0x25ce0e281bf12e5 0x320626285e90859 0x215a641c6670bc9 0x166a42bc3e107b2))))) (q (q (q (q (w 0xdb437a4c858ad6 0x275417646f58afe 0x1e32643c7cd0612 0x13a2644c7cd0d92) (w 0x15d437744e988f6 0x323612982369917 0x1c643d78c870f81 0xec01c86e50e12)) (q (w 0x11c41f64c878fc6 0x25be3f1896e991f 0x2612030c7e300c1 0x1f8c32249858fc6) (w 0x2b863f18ae08c8b 0xea01ec7e30079 0x1f8c03a403b8fc6 0xe63f1803880eb))) (q (q (w 0x20c2038c7e300e1 0x1f8c40248318fc6 0x1ce3f18072900b 0x2d4a41ac7e31069) (w 0x1f8c56e4b538fc6 0x104e3f1841295bb 0x25e23f1c3bd1739 0x15442ce4c918522)) (q (w 0x15346424c938306 0x2e2429a44a98952 0x32162e488809713 0x325601280230ba9) (w 0x325e262871f0b79 0x26ec0ae826512bd 0x16641cf4c998de2 0x3c00987cc9937)))) (q (q (q (w 0x25e2427c84f0022 0x166c2ce84a1028a 0x1d4c39f44a1894a 0x32761a5835b06e6) (w 0x16ca510c6351441 0x2bfa64fc4c50a1a 0x14bc294815f0282 0x328615e86bc95ff)) (q (w 0x1af226fc4df09c1 0xd3c39f44e18b92 0x328e36c86dd0c62 0xfea652c26317f1) (w 0x15ac3778505090a 0x32a611a8616994f 0x2de2655c01701ad 0x18743024b7992ba))) (q (q (w 0x32be15586ac995b 0x10ca658c3451175 0xb5a59bc431166e 0x13f2659c5d30d72) (w 0x1b240774cb581a2 0x45405180ee996f 0x133c1604cb9822e 0x133e09a85388583)) (q (w 0xb6a65dc5450db1 0x1b6256cc35d15b2 0x18d436c4cbd8a92 0x33063ab80bc997f) (w 0xbec4fe80b9139d 0x27f614983a2939f 0x293a661c44f0a65 0x121c3444cc5980a))))))))) (q (q (q (q (q (q (q (q (w 0x35c1714cc788f6 0x332e1a286da9993 0x32ea5f1c54517c5 0xbf44ef4cbb8c56) (w 0x121c5c842fd8082 0x1b6c123868a93bf 0x15fc2834b918c66 0x91c3474ccd81be)) (q (w 0x299e1b18a66999f 0x452648c28d1921 0xf6c2764a5794ae 0x9241d143db8aae) (w 0x1b72668c3570db6 0x33561ac8cd38ab2 0x1bcc66bc1630a0d 0x336e00a813699b3))) (q (q (w 0x33762a5854912ed 0xe7a588cb1105a9 0x6cc0eb4cdf828e 0x28fa670c219042e) (w 0x18bc39f4ce38caa 0x17440dd82dc99cb 0x33a631085bf19cf 0x15c4675c36d0de5)) (q (w 0x119422f85a099db 0x2afe55f84ec99df 0xeba678c31716e5 0x196c34449d593aa) (w 0x69c2e844a38946 0x6cc16e41a78b86 0xe8c131829699e7 0x3445664297873e)))) (q (q (q (w 0x18521d1c31b0a26 0x6d40ea4cf5846a 0x33e618d82e099ef 0x4da67dc97709d1) (w 0x540144cfd802e 0x159c29f859a99ff 0x24645c389509a03 0x2d4e0088b529a07)) (q (w 0x31ea4e4c85f1391 0x19d430a4c7b814e 0x3c00987ce8ceb 0x1e32682c85f0022) (w 0x217c008800f0026 0x10bc24584329a0f 0x32360da8c8c9a13 0x6c25bfc27916fd))) (q (q (w 0xc3c60641b18486 0x13a604284e88487 0x32b23ebc49b0fad 0x1fdc59c4c0d8b7e) (w 0x2aa60408aa89673 0x1ba019c6eb0065 0x8c42b406f8586 0x25ce011897290af)) (q (w 0xba388c6eb0e21 0xd7464e402f83e2 0x27de04289f6993b 0x19fe33f807b0d01) (w 0x1a0642f815100c1 0x20625c2c6251709 0xb0c01948198c02 0x1be375806e8067))))) (q (q (q (q (w 0xba388c1f10e21 0xd5464e402f8586 0x2d4e42f8b52993b 0x12410b4cad8502) (w 0x343602482189a17 0x10bc218846d07e1 0x1f1a202c4051a1f 0x217c0088013001e)) (q (w 0x344e4fa85329a23 0x34562448467055d 0x2aec48785451239 0x217c0078412923b) (w 0x2aee05381368827 0x222a68bc62b11bd 0x12044fc4d19838e 0x1bcc377852904de))) (q (q (w 0x347624b89c89a37 0x261a68fc54f1401 0x77c10a4d21886a 0x66457086b09a47) (w 0xab22d4c85f0b52 0x38c0384d2584a2 0x2e5e2448b969a4f 0x30da35ac5f50d69)) (q (w 0x586296852902c2 0x14d261bc71f195d 0x17d46854d2982de 0x34ae096833c9a17) (w 0x156a696c363134d 0x1ef44af85710af6 0x534125873112ee 0x280433085d11442)))) (q (q (q (w 0x34be2df8a150c42 0x222694c1771a51 0x1a8c2da4d3182a6 0x5b455d4d338b6e) (w 0x34d609385349577 0x112e00c844b0471 0x8da69bc7130dc9 0x4c2644d3984f6)) (q (w 0x34ee42f8011001e 0x185c309827d046d 0x3c0098c889a7b 0x14341f64d3f90be) (w 0x75a6a0c4fd0a02 0x5c00a83f100be 0x2b8e0bb8ae29a87 0x2e6642f80131731))) (q (q (w 0x14ca34ac6930d29 0x351642f80610886 0x351e42f896f0c29 0x3526066831705bd) (w 0x1eea6a5c25b05c9 0x132a3ddc85f0026 0xf42f242f385e6 0x2d4c00780130022)) (q (w 0x10042f24d4d90be 0x309a6a7c5e90cde 0x217c4b74d51849e 0x18642f806092df) (w 0x12a026c85f0099 0x217c4c2404b90be 0x191642f8644930b 0x4a570c85f15c1)))))) (q (q (q (q (q (w 0x217c007401390be 0x4642f8010801f 0x20d2418c85f1061 0x217c56e483590be) (w 0x19ac336800e90bf 0x354e114833695bb 0x27e2624c24b1891 0xb8a4fcc6f11376)) (q (w 0x4e26aac2dd063e 0x16da6abc33d02de 0x8c400846a78d4e 0x257c66e8ca28463) (w 0x1bcc4dd857b0e96 0x328a66ec2d117de 0xdc45f78b130e96 0x356632d81ae9627))) (q (q (w 0x2c4e1688cdd1626 0x28da66ec1cf05b9 0x219c2d94a378a7a 0xc0445e48678b7a) (w 0x2f1a6aec86f1ab7 0x27fc1248c99028e 0xd54620839f12ce 0x31062238060978f)) (q (w 0x326629a8533025a 0x357e354869d04b9 0x357c159864904b9 0x1e40308139089a) (w 0x15142964d5f80f6 0x1b741cc89b68a5b 0xb7a1ccc56b0a9e 0x198461d4d61819a)))) (q (q (q (w 0x358e12a83369877 0xb926b2c2a10d5d 0x144427e4d6783aa 0x122e24583ee9ad3) (w 0x7da6b5c2570115 0x7520fbc3030082 0x35b616e80d700b6 0x34f21ddc3bb0875)) (q (w 0x1dcc3994d6f889e 0x3c00987ae8ee7 0x35ce14f820e9ae3 0xa5a6bac5a309f1) (w 0x35de0c2835512d2 0x47a6bcc789052d 0x4cc6834d7b8ebe 0x35fe4fa842c9afb))) (q (q (w 0x16ea6c0c1d305c9 0x73c69145bb898a 0x360e6b080609a47 0xf942168467079d) (w 0x2e2453f85389b0b 0xaac2f582169b0f 0x362e1be83b69b13 0x18ac2e84d8d853e)) (q (w 0x35c60088d709b1f 0x3ba0f4c1e91279 0x20c2053c16d014e 0x341a6c8c061088e) (w 0x11745d34d938d8a 0x5341238ba69b2b 0x1a2436d86d9094e 0x74290862b0d16))))) (q (q (q (q (w 0x194c2718595006e 0x25245098942803b 0x365e2a788ec806f 0x73412e82050371) (w 0xcd40968061040b 0x17e46898b8907d6 0x36662c586c50bf6 0x36626cdc54f09d9)) (q (w 0x1bcc40e4d998d7e 0x244c50989149b3b 0x36862ed81b89b3f 0x35a6d1c5bf0ba5) (w 0x369616e82e30636 0x6ec6d3ca830ba5 0x36860e88da09b53 0x36726d5c1bb0ba9))) (q (q (w 0x20726d6c56306c6 0x36b401b4daf91d6 0x36641e88ca90a66 0x36ac0dc4dad8dd2) (w 0x227a2edc80d0bb6 0x25244a188b71606 0x176e2f78da10bb6 0xf442ed82050bf5)) (q (w 0x4b4030844d0dd2 0x36b400c843f07da 0x12722edcb89066a 0x246a33fcca90cfe) (w 0x1bcc6d0c93318aa 0x158c1b186e91276 0x25ec4a14dad8b02 0x36b433f497b9292)))) (q (q (q (w 0xb423684190bda 0x641e883f113ea 0xa233fc5db1b32 0xea41ba84091972) (w 0x1e412e82b3074a 0x15ac49442b380f6 0x24c21d4c93d074b 0x24f2204c9510ad6)) (q (w 0x2c8c1d4893711d6 0xa436186cf0722 0x17dc27e82b303a2 0xfb40308423084a) (w 0x54299843f089a 0x366403d80790032 0x1b045c4812d066a 0x24da014c5db0cfe))) (q (q (w 0xea649d82b39b5e 0xa42b184931952 0x1b043748d9907a2 0xbac36540298bb6) (w 0x1c9435842eb8372 0xdd436545db855a 0x126c03d86e90bb6 0x17d429985810b16)) (q (w 0xb402f846d0bd2 0xa400c83f113ea 0x19fc2f8802c8cff 0xb7233fc0290032) (w 0xc7c65c8bd103a2 0x1841bd81a109fa 0x1c2c2d941a18712 0x10942fa81a1063f))))))) (q (q (q (q (q (q (w 0x10fc24483ed0846 0x1e400c858b12d6 0x25420d0cb89025a 0xe943794389903a) (w 0x1ba41b18389084b 0x18845ff470b87a2 0x1c7c6d48d5e9647 0x17a42fa870b0b66)) (q (w 0x113424483ed0846 0x541e88533087e 0x68409683350032 0xa433f8b890dd2) (w 0x68469683888e17 0x124c65483d10052 0x68633f86e90e16 0x206445881c71131))) (q (q (w 0xe2233fca830ba6 0x20644a8470b8de6 0x14cc2b186f3128a 0xfb42348ca912d6) (w 0xf440d085f10bce 0x1ba4014801906c6 0x68609b85388053 0x5400c83f100ba)) (q (w 0x34b6014807913ea 0xb726afc4d111ad 0x134448a4d998612 0x274e15b89d29b53) (w 0x36b601b880d0b9d 0x6e26d8c42309f9 0x4dc5c44db3839e 0x6400a83ed00ba)))) (q (q (q (w 0x4da6dac0790052 0x7440304db782a2 0x236a6dccd9901a6 0x2c8c46e4dbb8e36) (w 0x36f601988e31116 0x545c48db709f9 0x34b46da842300f2 0x540d040298052)) (q (w 0x5dc0b785368343 0x24ca0d0c1a11a5b 0x254448d89451a3e 0x27d402e81a09b6b) (w 0x18520d0c01907e2 0x24d26dfc28304f6 0x25126e0c9371426 0x6ec6e1c6f31b46))) (q (q (w 0x371611785630372 0x371e4a28a131295 0x18744a44dc98de6 0x1c2a6e5c80d1286) (w 0xe2c6e24dcd8ac6 0x14cc0bb80111392 0xd8c1e889f51952 0x6e20d0c1a10052)) (q (w 0x373e13f8dc5845e 0x370a6e8c6ff0a65 0x361a6e1c1bb06c6 0x541f6805d026e) (w 0x361a6e9c0770032 0x374c21184fd1b6e 0x36fc03b81a1002a 0x6860148d290022))))) (q (q (q (q (w 0x14cc2b183d11b85 0x446e7838b14fe 0x6860d080291a52 0x17c4358846d07d9) (w 0x370e0e8825c8717 0x34a40088dbf0341 0x11b41f940298052 0x203436d41a18842)) (q (w 0xd8c37d8dcc901b 0xa0c0d083d10d62 0x2946db4dcf84ea 0xf441b18dc89ba7) (w 0x14cc6e786ff0ac6 0x1bec3704dcf93ea 0x1ac438a85928df7 0x6841b183d11b92))) (q (q (w 0x158c13a828300f6 0x27d46e785330df6 0x1fb41f846fb80ee 0x1fb629c8013001e) (w 0x23326e4cdcd0a65 0x188440b495792ae 0x3c6888dcf8f3a 0x34b41e8896b0026)) (q (w 0x284c00d4dd593ea 0xf446e44dd78f3a 0x1bec6ea89f506c6 0xfb237dc6e90052) (w 0x14cc23483cb1b62 0x37266c3816f1ba6 0xc6c16f4dd58df6 0x375637f8dd49bb3)))) (q (q (q (w 0x2294600c6211801 0x1c6c46e88e31116 0x361c6e984fc9bb7 0x377e32a8a889bbb) (w 0xd8c1e88dcd1b91 0x229237dcdd50df6 0x1ba437d4d199a32 0x29fc1e580748df7)) (q (w 0x1c9435885f89b93 0xf446e88dcc9bab 0x372429986e906c6 0x1bec0148d87026a) (w 0x26764ce87e48df7 0x252a524c2b71491 0x2a26e6c9450c3e 0x1c4445b4dd1818e))) (q (q (w 0x37864718951113e 0x236a5c5cb8b1171 0x133a6f1c8af00de 0x14ca6f2c00f0926) (w 0x1eba6e4c97f1b92 0xa0c3094de78de6 0x1fb64fa87ec9bd3 0x37a43f687d70a65)) (q (w 0xb523ebc9f51a5a 0x37a647288b9056e 0x36c26f5cdbf0df5 0x14cc29a8be51ba6) (w 0x2de65bc86129bdb 0x1f5c69486ff1bd9 0x34f237fc0290df6 0x2f9429c813700b6)))))) (q (q (q (q (q (w 0x37bc1f38de69bdf 0x1f5c69486ff06c6 0x1bfe2b180290df6 0x126c6e98db116f1) (w 0x37b437f800f1712 0xa437d87d71a52 0x2bc400746ff9bd6 0xa0c4ae80728faf)) (q (w 0x2bc62b18de692bb 0x184c380849b0026 0x34b4267853312ba 0x1bec014836313ea) (w 0x1bf430a47018dfe 0x1bec37f8c99045a 0x185453387ae8dfb 0x25fc64c822d0dfa))) (q (q (w 0x1bfc37d80291986 0x37ac2c58d928dfb 0x185a4aecd290dfa 0x2de65f28539066a) (w 0xd8c5bc83e715e1 0x37ac6f286fb0052 0x1c0469486ff0dfa 0x1b644bd402992ba)) (q (w 0x1bf654185ce8df7 0x1bea37fcdcb0db1 0x1b1454146fb9b96 0x440078dce8e03) (w 0x25ee688895d8026 0x229a578c07b0725 0xb825bcc34b068a 0x1e45784d2d8616)))) (q (q (q (w 0xb7418680d695e3 0x1bc4554d9385c6 0x24626e7c8d71236 0x1c6c4724de589a2) (w 0x162c33d8ae49bcf 0x2b962fa83ec8cf7 0x30fa6f5ca391b3d 0x9d412e4c3f870a)) (q (w 0x195449a4def84f6 0x28045444df1926e 0x1be43584df38dba 0x4dc00786730542) (w 0x14e44b58c250a66 0xfb42fe805d08da 0x24aa612c6c517ca 0x206454489131756))) (q (q (w 0x37b403c8a7e9757 0x37de6898df58a66 0x377449d83d11755 0x2eae3628df70b1a) (w 0x4da18fc583063d 0x16344bd4137801e 0xa8c358497b8b16 0x37dc4bd86731bf3)) (q (w 0xc7c1e88bab0e1a 0x1c1461284230842 0x19ce0e388b6863f 0x1c1646e836911e1) (w 0x25ee471836911ed 0x20425d5cbe50a65 0x16ca6fdc8c91082 0x233a6fec4230842))))) (q (q (q (q (w 0x206449a4dff9bf6 0x37ec49d4e019276 0x1c1440c893a9c07 0x37fc36485fc9c0b) (w 0x381c2f58e009c0f 0xc246ed4e0787a2 0x126c0f685db05da 0x5c400a859300f6)) (q (w 0x17402f881f1576 0x7b61f889f50a72 0x3812704c3d10711 0x382e38588af0612) (w 0xb84069881f1b0d 0x201404382ed0366 0x382a043cddb0fbe 0x376a3efca831b7a))) (q (q (w 0x38243ef8087196a 0x380c2b183d103da 0x108c21085e90bea 0xc7c01483d11c0e) (w 0x1bbc49e40879bee 0x8ec14281ed8ca6 0x4dc00a82a103c2 0x1b242fe8539103e)) (q (w 0x160453f85850ac6 0xfb402e805f1bfe 0x37dc043802907a2 0x381438547df863e) (w 0x1c7c15189e49b7b 0x1742b181371b7a 0xe2453f83f10a72 0x37741e885850b02)))) (q (q (q (w 0x108c21085e90b0a 0xc7c6fb80870fbe 0x34b410182ec810f 0x80e36485fd0616) (w 0x21a18fc82511a1 0x5c46e940878dd2 0x27966c384fd0fbf 0x1c2542ca851145)) (q (w 0x1a040528dbd96ba 0x34926edc5351bda 0x376c37c86b104e2 0x185422389f509fa) (w 0x108c04386690c26 0x1be661285f50842 0xa8c30a8011046d 0x1c0c5a686b10b1a))) (q (q (w 0x309421086f90e1a 0x21c334802912da 0x212c5bc8b928df3 0x3c5cc8d3b0f76) (w 0x207c00a8d3c8e07 0x17c29987bb8a72 0x207e1f889f500ba 0x2f942fe86670c25)) (q (w 0x14cc3ef85389097 0x1f3c59e84c892db 0x32c0308b5d0f5e 0x32403944c981a6) (w 0x34423e7c061046e 0x8c43e782270e06 0x3412381c6150992 0x19b46b88d3b167a)))))))) (q (q (q (q (q (q (q (w 0xfac6f685630e06 0x207c27e896d089a 0x21c42584230df2 0x16142648dba8e07) (w 0x7a2264cddb0ac6 0x289c47641e994c2 0x7a446d4b9391f2 0x7a60e881b91726)) (q (w 0x1c6c46c8a2711c9 0x1a04052807103d2 0x2e661f585351bfa 0x7a606981e900c1) (w 0x309638d86ef11c9 0x309406581e91009 0x1a5c5cc85630b0a 0x1c0c26486530c22))) (q (q (w 0x207c1f584fd12da 0x21c42585e90846 0x27d430941e98df2 0x17a40f486ca8993) (w 0x7a637c80871096 0x4c4381cdbd00c1 0x1eec5d5481f824e 0x17d402e805f08d2)) (q (w 0x21c0f48b9995ca 0x3096118861483d3 0x30943e782271a0d 0x185427e896d089a) (w 0x17a421184c907d6 0x37b2264c0871096 0x19ac6b887ed1386 0x21c26486530cda)))) (q (q (q (w 0xd2c19844c98df2 0x21c5cc84c88fdb 0x34c06587028993 0x14d427e85851b76) (w 0x2b944fa86f9103e 0x2f942f48423088e 0x1c0e04384c901c2 0x32c0308dc300e1)) (q (w 0x64c64b4b9981a6 0x36ec5cc84fc9a0b 0x1c0c34c86111a0a 0x2f9457284230bd2) (w 0x1324070844713ea 0x21e0f486f9010e 0x21a0f4c71b1175 0x16346e940878dd2))) (q (q (w 0x13266fa8d8709fa 0xf4434cc6c91bfd 0x37d2381c5fb0df3 0x21c38149e593ca) (w 0xb42f786fc8e07 0x2af2572cdcb07a2 0x132657284c90846 0x24b255ecdf10ddd)) (q (w 0x2a0c37d854f1b5e 0x1bee2b18d9f006e 0x1c8c433831305d9 0x4dc365824303c2) (w 0x38455d86fb0b02 0x108c2f785330a72 0xb40d089f500ba 0x68626483d107e2))))) (q (q (q (q (w 0xb72264cdfb006d 0x1b2426446fb83a6 0x6844f284230bf2 0x21c014870307a2) (w 0x244c6cd892a8343 0xdc2e788110d6e 0xf444fa85330b06 0x8c469e40379b96)) (q (w 0x27d402f861701c2 0x376a264cae907e2 0x13241f584fd0bae 0x21c2ff85fb0846) (w 0x345c2ea47038342 0x27966f0871b1a32 0x175c4028b5d00c1 0x279427e80cb01a6))) (q (q (w 0xfac1e887030d8a 0x17fc2fd84230992 0x4da381c1a1010e 0x14e402e867902e2) (w 0x2f941f68bab0c26 0x24da09bc5ef15d2 0x81403849e58c56 0x376c34080a50c22)) (q (w 0x344c1f584fd1bda 0x4dc04385f90846 0x68429a85330e06 0x18460988070840b) (w 0x19f455dc2270c29 0x2e6603b868295cb 0x113427e8ded1bb6 0x7340dc4d118a66)))) (q (q (q (w 0x17402f87ba9a27 0x1ca3ddc3f113ea 0x324683867d184a 0x1845728d068cfb) (w 0x1eec1f584fd0cfa 0x108433d82050b1a 0x4dc2fc84230832 0x106604381a10e06)) (q (w 0x10644048aed0b25 0x6843818137040a 0x345c4b3458d810e 0x24f44778b3d114a) (w 0x34c3658c630cf7 0x1845bf893b09fa 0xfac2b18b5d0c2a 0x1dc11b86148cfb))) (q (q (w 0x13f4065867a95cb 0x158c30a8251076a 0x2014572893b0e42 0x5d40b586830cfa) (w 0x1eec2c6807900ee 0x17e421182050832 0x21c0148703026e 0x59c6f6416b8342)) (q (w 0x108c21089f50b6a 0x160c5d585330a6a 0x106617d886e840b 0x16362998ded13e9) (w 0x185411387cf09f9 0x1f3233dc679184a 0x3e00780110d92 0x17fc21183eb0cf6)))))) (q (q (q (q (q (w 0x160404384c9026e 0x4de0d0816b0b1a 0x9f6309827d0c2d 0x309430a82270f9d) (w 0x13f40f6827d088e 0x341c13e89f51a0e 0x160409b85f90846 0x5ac102858d0ac6)) (q (w 0x2b52043c0870342 0x2eac29a84230842 0x21e0b580870b0a 0x232a09bc54f1251) (w 0x371a0b5c8c91426 0xc9416f41a19046 0x816362859283db 0x21a113c0a30071))) (q (q (w 0x52c27640878dd2 0x1dcc0e544c989e2 0xed418e8aa08b1b 0x2c6c42d467b8762) (w 0x1c0e4cd87dc8cfb 0x88a3b9c35511a5 0x1eee198832f04ce 0x1f3e47789fd112d)) (q (w 0x266e34682490d11 0x29fa4fec15f0241 0x2b5629a85390b16 0x2b9622685810a65) (w 0x23e2576c30b05b9 0x236269dc8b905ea 0x11346284d9b8ad6 0x367e0678d6898a3)))) (q (q (q (w 0x2e4c5308a2711b1 0x36be268891a9727 0x332a6dec16d0a6d 0x23944a888f91b9a) (w 0x36f60ba8dbc9b87 0x373646d836911dd 0x238c46c854f11ad 0x237c03788b29bb7)) (q (w 0x378618a82dc9bbb 0x244a6f6cdcd0de5 0x37d64a1892b18aa 0x239a6fbc5111969) (w 0x22926ffc8d506d2 0x12823b9cb790ee6 0x4dc49d4b798ada 0x25242a7892c826f))) (q (q (w 0x381609b89109c07 0x21a703c62b1695 0x25b41714e098d7e 0x374e03c8dd29c17) (w 0x361e4b68d8714fe 0x7540da86171b4d 0x27d402f8e0b0376 0x17b42fb83f107a2)) (q (w 0x24f26d3c087005a 0x17c47048de39bc6 0x21c01685ed0bee 0x1b3c4334da79b4e) (w 0x13f40698cb50842 0x382e0438da70a1e 0x1c741d8825705b9 0x34c0308e0b0632))))) (q (q (q (q (w 0x21c28784fd0052 0x17dc6f18da707d6 0x25b218cc0871c12 0x13f418c871d97ca) (w 0xc660438da70a1e 0x13f418c85f10e39 0xc660438da70a1e 0x13f418c85ed0e39)) (q (w 0xc660438da70a1e 0x3444402880916b9 0x18406583191c12 0xfac21184fd01a6) (w 0x369c27e8d871b4e 0x382418c8dbb0846 0x13f218cc0870bee 0xaca38ec6d112da))) (q (q (w 0xace1c4893b074a 0xc6438ecbe50e39 0x164218cc0871b4e 0x17c438e459180f6) (w 0xc660438da70632 0xc6238ecdbd01d1 0x3642043c0870d82 0x1fc466443198cd2)) (q (w 0x20266e280108cd3 0x14ca664c0ab09e1 0x161429b4d118b06 0x32a43c64d878266) (w 0x1e7440c87c69b4f 0x133c6d38e009b77 0xf4404389f50dd2 0x20e413986b09b8b)))) (q (q (q (w 0x184a41cc0111012 0x38264fa8de38bae 0x79c11785d70509 0x16046eb8e0b8022) (w 0xf440ce87231bfa 0x19a20cec5ef0bd2 0x19a619b84cf036a 0xcdc33480730471)) (q (w 0x361c7048037033a 0x1ba401489f5099e 0xfc402f805d010e 0xde0168dc50bd2) (w 0x6c3e38c290f81 0x16fc6fa419d8fa2 0x67465486699b5a 0xf446e285e9006e))) (q (q (w 0x21c4fa84cf0dd2 0x32a46e04037805a 0x244a0cec4cf0f1a 0x17b40ce47d18a9e) (w 0xf4401680370be2 0x20e2016c08713ea 0xb7201bc5810b46 0x1e320cec2e30216)) (q (w 0xfac03083370452 0x17b22f8c5f90bdb 0x13f441cc0cb01a6 0x44117833693eb) (w 0x3842c0878d1b0f 0x27d46d6cbe51756 0x375a4fac4fd0196 0x18419b822d0452))))))) (q (q (q (q (q (q (w 0x32c06983d107d6 0x77c4044dc189fa 0x184c3ce4dc5839e 0x1f1c00d801d1426) (w 0x3842c08dc50f32 0x37045f285ff1756 0x27d427e80cb07a2 0xa4043802d0dd2)) (q (w 0x1aa41518866803b 0x1f342c08e0b0022 0x2eac070846d0d92 0x742f48be507da) (w 0x32d4043802913ea 0xb427e80cb01a6 0x8a41168dba803b 0x3752354c061066e))) (q (q (w 0x126c3aa82dd041a 0x17c40e78d8712d6 0xfac2fe80e108da 0x11a429985391542) (w 0x34c065801d0d52 0xa43748cb509fa 0x836043802d07a2 0x20643ce83191009)) (q (w 0x11a4299820d0f8e 0xf442f886a900be 0x34c04386e90052 0x7401684fd0196) (w 0x1f1c03a895c841b 0x8a411682250266 0xfac03083370672 0x32a40b5422587a2)))) (q (q (q (w 0x1d410243198d92 0x2f9407083d10632 0x83406582251756 0x7401480870dd2) (w 0x7601684fd01a6 0x742f5884b0d31 0x34c065820d044a 0xb401483d109fa)) (q (w 0x1b2a00ec0870dd2 0x133c38e82031a22 0x108c27b8df717ca 0xa40168087003a) (w 0x1bbc534879c841b 0x371400d87af1426 0x368c4a142258bfe 0xde01b81bb1bf6))) (q (q (w 0x212c01b81d505c5 0x8342c182250bd6 0x37dc38e85810406 0x133c374802907a2) (w 0x11b402f8be501c2 0x13dc5d5856307da 0xb400e8423010e 0x194c37787ae806f)) (q (w 0x17f467c851e8407 0x8366d38a8314b6 0x8160708ae90409 0x33e2112c5db0bfd) (w 0x1ec6788225039e 0x1b1428f85d70b26 0xcda112c0e10dd2 0x81411280730472))))) (q (q (q (q (w 0x17c2368037041a 0x2f941f68bab099e 0xf4400e842309ee 0x76043802d0052) (w 0xa404385ed1b59 0x143c27e80cb01a6 0x74360802d003a 0xe2c1d982ac806f)) (q (w 0x126c2f986cf0da6 0x17c070859300f6 0xea4069819f07da 0x158c5f286bf1952) (w 0xa427e88391756 0xb43748037196a 0x201400e83d1010e 0xa441c8bab0d7e))) (q (q (w 0x32c01b8087003a 0x74360802d09fa 0xcfa00ec01d0da2 0x380c48a402d846a) (w 0x1ce38f8aee806f 0x1f1c00d8e070f15 0x19cc44f42058f1e 0x8965818888841b)) (q (w 0xc6640481e70021 0x5ae1e886c902d5 0x368c40886210419 0x17ac1e886c91192) (w 0x5ae374816b003a 0x80e26782030c25 0xce2102c97f0409 0x158c101838b8a62)))) (q (q (q (w 0x7401483d1040a 0x80e0b586c5010e 0x80c2f78be51bc5 0x212a101c6e902d6) (w 0xcfa102c5e90bd6 0x80c11a80110266 0x5ac57487f9040a 0x1820b5c0870052)) (q (w 0x14cc29a8469025a 0x816267878c8407 0x5ac0438dc9168e 0x80e6a98202867f) (w 0x361a1d4ca1310f9 0xcfc01482030b16 0x143e0438ad50266 0x19a22c1c0290405))) (q (q (w 0x18400883eb0b02 0xf4419b8229045e 0x14e4070812d0dd2 0xcfc0148203168e) (w 0x162e0b585f9010e 0xcfa2ebc67f1275 0x175a2c1c0870b06 0x176e00e816b07a2)) (q (w 0x1b6c2f6c6211269 0x240c5bc892a8be3 0x18dc36b80231066 0x173c2e9881904de) (w 0x17c4541807f0dde 0x16041c4870b1276 0x17d419b822f0022 0xcfc01483d10bb6)))))) (q (q (q (q (q (w 0x158c2c5816b0a1e 0x21c2c18b4701c2 0x1e140c18296867f 0xbd41b6874b1672) (w 0x60e417892911de 0xcda19fc6e9067d 0x21c64c822d0052 0x14c40164389867e)) (q (w 0xe2c1c4450f9952 0x143c1028029010e 0xa4043833f0712 0x133c617416b82d6) (w 0x21c551816b0716 0x2b6c64c42058052 0x21c0148205067f 0x17cc2f385d6840b))) (q (q (w 0x187c40b438987a2 0xf443ce87c70036 0xaca00dcb47099e 0x8bc00885810d82) (w 0xf441c4801b066e 0x6e35f8b4701c2 0x1ba400d82031b91 0x5ac043801d0052)) (q (w 0x9f4009401b840a 0xcda00ec0e118a2 0x9c419b402984a2 0x5ae0e085d2810f) (w 0x3802101c1c71139 0xf2c00e86f907a2 0x28c200dc6e90036 0x16d2102c729057e)))) (q (q (q (w 0x16fc4a1422f8d4e 0xe264d689108567 0x22621c5c2a30769 0x22c21e5c8111696) (w 0x24aa1e5c3cb1022 0x153c46044cf8fa2 0x1614009450f918a 0xd1447245838b02)) (q (w 0x175e54788d08b17 0x2ce22edca391221 0x2d3403045e7936a 0xcf413d82388be3) (w 0x34428f45f38672 0xe2a2ffc4f90a02 0x36fc55b461f86ee 0x19ce18b8d828cd3))) (q (q (w 0x19fe2dc84270b6d 0x1a6647d854f11fd 0xcf2353cdf10de1 0x1b3e29c86a98c1e) (w 0x21b2368c57f0ded 0xcb2369c2f90606 0x14d237bc34b056e 0x34c28046f98256)) (q (w 0xe607280388e17 0x1cfa072c51312b1 0x236a38ec5590aae 0x2984474478b9522) (w 0x32c280478f91ae 0xbfc180886a8f33 0x1ebe26180608f3b 0x13ea3e3cd210a65))))) (q (q (q (q (w 0x6c044842b0206 0x8bc34e8167029e 0x14d4262850d193e 0x1f461ba83368f9b) (w 0x2a0c44b8b23115d 0x222402c93b126a 0xe92404c167029e 0x28645ff4817966a)) (q (w 0x20145418897115e 0x1c7c0cd85ba900b 0x20e623f8b948b77 0x20e44c3857f1875) (w 0x53402c873f0f62 0x280450a824b08c2 0x20bc42e8a331032 0x1914374484b8fee))) (q (q (w 0x373419c812d10db 0x24ea4acc9f306c6 0x205e290884b102e 0x30ec593836d06bd) (w 0x1cfc37786f30cbe 0x5341afc7310f2e 0x280450a81c508c2 0x21741618a331032)) (q (w 0x1bca40cc7f7105e 0x206449d884b92b2 0x20164028897102e 0x205e1f086350b9d) (w 0x20662ac8c190db9 0x25662bf895f12ee 0x3162402c8051269 0x94c67b495d99aa)))) (q (q (q (w 0xf44528801a92d7 0x26b628684f892ff 0x257c257815d0b3d 0x27d602c89770f6e) (w 0x334a528c553197d 0x111c2394a5b86ba 0xd6466f86dc94d3 0x29a631e8a68951f)) (q (w 0x19fa56ac22d00c1 0x2d32577c0610332 0x131438f8aef0c7e 0x2c0e23285ce95df) (w 0x25dc2aa83590db9 0x2c8e2b7857112be 0x176a5bcc56b11d9 0x176e48883e10aae))) (q (q (w 0x3d42788b170a11 0x9b40fc80f781ee 0xdac1d086f10312 0x25643b487a70512) (w 0x15fc26885db12ee 0x1fdc417885d0afa 0x102c63e891119aa 0x6c5344b178b2a)) (q (w 0x64c2dc4bab8c7a 0x2bbc335866d1a0e 0x2bbe2628bab0e3e 0x2bbc47782ff162d) (w 0x9ac0fa4b178ac6 0x98e5b886f104c6 0x225c49d8b170749 0x28e258bc8050bfa)))))))))) (q (q (q (q (q (q (w 0x27cc5bc4c2f88ca 0x2c1c4bb4b7985fe 0x11439c873b167e 0x2fa40df81f90b32) (w 0x2dc41368c1f0742 0x15c44fc86f10512 0xd8c19f8dcc83f3 0x19a46be833c84db)) (q (w 0x166664c822d18a6 0x7145b84be98c76 0x9b453081f913f2 0x21742b18601072a) (w 0x7e62b887f7105e 0x236c0fc89f311dd 0x24444948b7917d2 0x158c58b86e3112e))) (q (q (w 0x20142fe840b0d0a 0xcdc0968ad483f3 0x2b842f8426d8672 0x1b8e2ac8bf28be3) (w 0x2c9a56ac7b3095d 0xd8c1364b1797ea 0x2dc659e88db0de6 0x1bbc68386531bf1)) (q (w 0x131457785850b02 0x16a45014b798e3e 0x2de435086910de6 0x27d2348c71f15de) (w 0x2d9431a863704de 0x29cc50286ef0de6 0x23bc3488929026e 0x2174205868516e2)))) (q (q (q (w 0x24ec48887f7105e 0x130400d84728d23 0x212c348863d088e 0x7e640285fd03f2) (w 0x309427d80c50079 0x59c00d87cd0112 0x1a7434b871f029e 0x327c1178ae51986)) (q (w 0x36da044c50d0a6a 0x330c3cc8501103e 0x20c1d041678a6a 0xfac23940818102) (w 0x20e31e84470982 0x7e42b180890749 0x17f2044c5fd100a 0x9b2117c01b135a))) (q (q (w 0x1a4637983630106 0x31944ca819f02cd 0x9b44638dcd0612 0x1bbc32986f306c6) (w 0x236a0b3c01b01ca 0x8bc0b3871b0d22 0x17f440281f90106 0x54c27e40838112)) (q (w 0x36c2044c50d0b7a 0x1b3a0b3c70b01a6 0x59c38d88db025a 0x1a7434f8ae10112) (w 0x17f440281f90106 0x22631d86e88107 0x5f2041c8050106 0x25dc3db895f095e))))) (q (q (q (q (w 0x20c49c416780b2 0x5f61b5895c8107 0x74c12e41f9978e 0x12be153822d045f) (w 0x182348c4c314d1 0x1746c846979a56 0x16662b185988f33 0x158c2cc863f1931)) (q (w 0x1c7c0c989a08b33 0x236c4d588ee8f9b 0xc740cd83b8900b 0x212e0218414903f) (w 0x25760e6822b04b9 0x25724fac07118d1 0x2aec3eb495d854e 0x27d429a813115ba))) (q (q (w 0x20c661805b12ba 0x22ba098c5990ac6 0x26823ebc8db14a6 0x19b4612495d8e3e) (w 0x29a60e78da493eb 0x4255dc0191add 0x27d669a8c5313ea 0x2b7655d878d14d2)) (q (w 0x2b72572c54f1221 0x4ac6204add8ac6 0x20c56e85350a66 0x2b7609885990ac6) (w 0x1be42b189f50f19 0x6c2b1869100c2 0x214c39f46919576 0x27d657289288df3)))) (q (q (q (w 0x4c456e86910fae 0x1a0428045998b32 0x1a4629a8533088e 0x158c34885991275) (w 0x14d2098c1310036 0x1b622ccc5b9029e 0x166449d869193ea 0x2f9428045998ac6)) (q (w 0x14cc4fac1510faf 0x20c2fa85990a6a 0x1a7c34e861b0ac6 0x3692098c13115c2) (w 0x27ec480459983a6 0x1a7e54189110bda 0x347c49a4abb9276 0x17d455d4add9252))) (q (q (w 0x240255dc1310106 0x197c42e882f1a5e 0x158c31087c7192a 0x20c2fa893509c6) (w 0x4c649d8abb0262 0x9b2257c63f095d 0x1bcc32983630f32 0x4c404184af0dde)) (q (w 0x1f1e2618baa8f33 0xc5455dc71f0761 0x2ecc58b4aef8556 0x24a425086dc962f) (w 0x37341b88aef026e 0x1bbc379836304de 0x240448888db1766 0x17d442e882f0fee)))))) (w 0x24ec3cc81310106 0x2dc616584f08f33 0x2e9c03681471af1 0x5bcc9ff06da)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,14942159955973048942596),(7,1040444776640790686),(8,113261375938718),(9,113262785314974),(13,129758010237125),(14,1062978719374196931),(19,13423149193),(20,104466155446445),(21,12080996517),(22,1058450378587398298),(23,76775939702581303783628841),(25,1008898684031033397),(26,671751),(27,9298240000219713241181),(28,873798943896707223),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,145140366901257),(35,145140367032329),(37,11275534473),(38,13423018121),(39,126457663258823),(44,15089778950057228369924),(48,13691617436),(54,14942214005766452543494),(55,1080956278068961333),(56,106663500832914),(57,614091105568215146606508966081),(58,113812473921682),(62,106115422937242),(63,13422329873),(64,35738289111057),(65,628948502250169395357303505023),(67,104466155446447),(68,16980517099),(69,1080961229026328744),(70,1067476271016558792),(76,6308454419),(78,1252052378153369624),(83,12215083159),(94,10182836931263069331474),(95,10182981046451145187346),(106,1080978823360118984),(107,954848893111279762),(108,954862087519248530),(112,14698496159),(114,959377234703327385),(116,86871620378770),(117,100065759912082),(118,100066162573463),(119,100066162565266),(123,807162598313352098548126261257),(125,2535568624522152839744183477600260),(152,5152356036069617315556859533320287),(155,1135033564967706709),(174,8523096095),(176,698225990808482368784529850389),(179,10231593175417580639521330650794281237140205518852),(181,53880633597987),(190,172884213307468836678417861077559169564676),(191,3578961118364319547423),(193,1410063531835835866289780286089424676793048799643848474640),(195,10625612834976808796184),(196,10625756950164884652056),(197,752701396169895883961522225160),(206,119309159661721),(207,1008928922883293336),(208,9372026982010096173124),(209,1008911880453079192),(211,7248076835),(214,270246767524896803),(215,69826371084367),(216,1342132618984276011),(222,1966192),(225,14497259589),(229,10773132750418941878306),(234,94569275629730),(235,98967590576290),(236,161631296610338),(244,9371954898027779883176),(245,819750800968704162),(246,74960485185585962558881940),(247,1035927981531652258),(251,4464440851153048338457),(252,1416267475414784710069598859733495475620331524),(257,1116985074618114085),(258,963146972382850174830203944964),(262,1135006073419169829),(274,819747498742341685),(275,106663500767381),(279,8707678451092096893097),(280,1058459173606678686),(288,1342130966160039973),(289,869295345141883030),(304,292766964886396967),(305,571987942156083236),(310,1058466322647072955),(318,129758144315567),(325,572019280452116521),(330,11215908654132681343016),(331,752701396206807393104721936416),(332,11216124835161333678124),(333,11216124835161333661736),(342,864788446912544936),(343,1080987069898670284),(344,1080969475564880044),(345,138554169589859),(346,1008921229322191048),(352,163425616528745694349412581380),(360,69826572148783),(373,76775940166522441596960931),(377,292766964684890131),(382,4169292959168036372505),(396,8523323606392395554974),(399,1144019870952112222),(409,2287662005008608698387),(415,1058467972921147579),(431,172881222727015050756460195328134337314820),(452,126458064830484),(453,9445818439365110915232),(454,1144019871287689398),(455,131957302050973),(460,572025878663045185),(465,7859218298442515480729),(466,126458870620255),(468,1053925883272265752),(477,12175729348854992699467),(481,45084607799346),(485,1053941280126369860),(490,409874300838453321),(493,562996688169050185),(497,11953868503918762827842),(502,112163609419970),(503,113263121064130),(504,116561924366530),(505,116561924391109),(509,1468216364308684866),(514,574473699432992604957456220296),(515,1080987069898670280),(516,1144052858850607199),(520,831929559864841930209755471897),(521,113261375897751),(524,819738703185780789),(530,126458870620222),(542,932357836096700611),(549,7637866384454172639403),(577,7584202769),(581,114912388505794),(583,9445818463007429746864),(584,13624737991),(592,1393928620086824383383787193400215114419847172),(593,572019282331574351),(594,563003286044123209),(596,572019281593278541),(598,12396644407632502292552),(599,8892389092256921264297),(600,69825095802939),(611,1080987069898653896),(612,46734747664413),(613,270246767524782099),(614,14647012050793696116740),(615,8634085149369223168093),(623,14647124667723489001476),(624,59928887050277),(628,14462675240287337824262),(629,28110661563311823107014692),(639,423388948615307290),(644,5704826902),(647,1008922876978372701),(658,38386826277023841251713074),(662,4612095892728226332698),(694,53332488478751),(705,1013432526403297454),(709,9371783728252764823613),(710,1541591888941272553707278082113540),(711,139653010940122),(712,139653010940079),(716,7822234733904502423698),(724,5192893617573520432040601749684385),(733,8892344075503443386521),(747,1144019870682701883),(749,126458065297485),(755,569490804491656017881661161500),(758,128658296512621),(760,633898146676455121517207363740),(761,1053945128685944986),(767,9150593983987880329397),(769,14647160697073082892357),(776,986394981894971547),(783,9445818439364909588640),(796,2515296122368746694291070814126084),(802,139104396091548),(804,138554573168874),(805,855785096552431639),(820,129758144192687),(825,918840439003775129),(826,1148547663124029610),(829,77379517465980482560008347),(830,15033155601),(831,9445782428162425692320),(832,112161730027669),(840,1035951073825628268),(842,8892407134146174632096),(843,986400481130938538),(844,8265096218102433816648),(847,1053968770870607997),(851,1080992568865447998),(852,1067482317927702682),(858,77380144848943669944123561),(871,1067482319001444506),(872,69826370846751),(873,810731503931039785),(879,68725651284013),(881,68725181472797),(890,69826370871327),(891,562984042241630250),(892,117270416530940167951876100),(893,101167217877161),(894,128658296373316),(895,1135039063197196380),(896,17114677347),(897,98959805005829),(898,8633941019887630368831),(899,17114833121),(901,117111143178397),(904,8855247873136459685929),(909,1144037462735388731),(910,117270416607518954876960772),(916,14351864145614343290884),(917,10994759399378321236002),(918,14499438098204019703812),(919,68010047216058077268836488),(920,14794631044877875544068),(921,14610163604140780027908),(922,14794640053176776130566),(923,15089787958356128956422),(926,3252489),(927,14315015698961427202052),(928,1053954476615459010),(929,14905230448926430347282),(930,14351828126715143798802),(931,14942204997467551956996),(932,3186967),(933,14351918195407746891782),(934,1067482319001313434),(935,14610172612439680614406),(936,3186987),(937,3187007),(938,8892199942721839112352),(939,3252501),(941,3219749),(942,193132549882357634578994298886),(943,3186971),(944,3219739),(947,12886401088),(949,62129789821008),(950,3318049),(952,3219755),(953,864793395117137981),(954,3350821),(956,3252519),(958,3219787),(959,3219805),(965,8486367067301645115502),(966,126456857641106),(967,7822284280644410130516),(972,345768760504175043566324010550632742559871),(974,756688308402659385),(975,3219781),(976,3252549),(978,3187015),(980,3252551),(982,3187019),(983,1085491219281576092),(989,737844302162181460226912567322),(992,1008912980031717472),(993,7084360442062691590196),(994,3187055),(995,8892389117548641870029),(998,8892344059559182409887),(999,69520318934232345845628960),(1000,106115422937258),(1001,3578961117264002490393),(1003,117111613096084),(1005,14315105791298295660616),(1007,122608030015637),(1009,6308798531),(1011,1144037465285189694),(1013,9298240007917838893258),(1014,4611951759945816686618),(1016,106115020128409),(1018,76171182144862936817508547),(1020,1062978720179380399),(1022,1071986469458288813),(1024,8855509141296394911912),(1026,1035933479894753372),(1028,105563922063512),(1030,131957099831356),(1032,7248633924),(1035,68726054101069),(1036,8389304349),(1038,1144042956669296708),(1039,9445746381770133414041),(1041,1080992565644222558),(1042,864793395251372126),(1044,122607761555607),(1046,122609439637699),(1048,1085498367852232860),(1050,8892402629444485013660),(1052,12175278980096028401733),(1054,4464440855001540362265),(1055,5503361059),(1056,128655075287149),(1057,9777116656828877504516),(1058,819747501359702073),(1061,9740241199025571037208),(1063,113261912899742),(1065,8389042221),(1067,210470662604424519479910858758),(1071,140754468823196),(1075,77379554463061318086918296),(1078,16980517020),(1088,445889352217042980),(1091,864790095776915513),(1097,1053947873505157184),(1141,1053968765165641822),(1150,981894675970039877),(1166,1008926177526521949),(1171,139653010899039),(1193,864791196093849657),(1194,864791195288543289),(1195,1116998272918429749),(1196,172884213510310264480353222256622802354180),(1197,65288746528717261354745992),(1198,8892344059559182409888),(1199,14462598659850004201478),(1200,1582191371073917402547305542893572),(1201,986402131136774339),(1202,1008922878186094661),(1203,68726725025845),(1204,68727060570165),(1205,11476992165),(1206,120410080755861),(1207,139104127639708),(1208,486421748863377444),(1209,188186834760201105790816354310),(1210,1541621601013594069809542570573828),(1211,14499483139698522718212),(1212,1582216129875072045039775274549252),(1213,9298023806541174374463),(1214,59380205264963),(1215,128107803091042),(1216,120409073901722),(1217,972894624077348885),(1218,130305752391836),(1219,68726859587658),(1220,12147916837),(1221,1085496718316355754),(1222,62129789820970),(1223,1071985917487964323),(1224,1769969080590188548),(1225,53881774612516),(1226,117110337872029),(1227,6107602949),(1228,12064521930267762491398),(1229,62129789599789),(1230,102258339913733),(1231,68725987041340),(1232,9445818439364506886304),(1233,69825498669118),(1234,140200686084250),(1235,14966317118),(1236,118761551667395),(1237,68725651284027),(1238,123709353959620),(1239,696325),(1240,77380144655278989221634208),(1241,8523751503),(1242,8523497551),(1243,8523620414),(1244,10140227016895845920811819837317568344313110331398),(1245,8523472958),(1246,9371950397727291392174),(1247,118761551667401),(1248,5),(1249,14966317166),(1250,8523489359),(1251,69825498570784),(1252,113262516822174),(1253,1736709),(1254,8389533788),(1255,4464494909193460293657),(1256,508960090515644448),(1257,562984042241630234),(1258,7121271971551084798049),(1259,7121298997547902509216),(1260,8389533756),(1261,68727060570171),(1262,193137991266184144307630505990),(1263,7449755727),(1264,983045),(1265,72846562344937013135147177),(1266,131956831395949),(1267,9335137974922853679273),(1268,50583239729188),(1269,68010047216050380687458440),(1270,2693476858882863341588),(1271,77380144830941916288123055),(1272,9445746397715736567965),(1273,16980517057),(1274,959378334483194011),(1275,17946525262416725070387565329289281540),(1276,314470623812424791535372075014),(1277,59380205264969),(1278,10404369016175146000402),(1279,68725651284021),(1280,8389484636),(1281,1153027619291398207),(1282,68726725288021),(1283,4021750538374968844313),(1284,62129588314185),(1285,544971292999589924),(1286,46733808017433),(1287,265743167897444377),(1288,508967238280945737),(1289,7584178244),(1290,8389484604),(1291,7181344845),(1292,2072685),(1293,1067481767097942170),(1294,14698496095),(1295,14351940706808008589316),(1296,68726054035529),(1297,117110136406169),(1298,508966138030923824),(1299,8523726945),(1300,69826572542049),(1301,7248633892),(1302,6174711828),(1303,69826572542046),(1304,6577365042),(1305,8389484580),(1306,12818833502),(1307,53332421550160),(1308,6174711876),(1309,8892393620597372223599),(1310,50583239802953),(1311,508967238280683561),(1312,6308929558),(1313,10134208597),(1314,252230719546662932),(1315,270246767524913172),(1316,292768064599400474),(1317,2292152470062705267505270049783812),(1318,508960090515800137),(1319,3136198723250170396697),(1320,8389402701),(1321,68725651234869),(1322,15905824860),(1323,65288783381669162695508050),(1324,13221331042),(1325,68725181423645),(1326,6510305302),(1327,7584178212),(1328,69826370871355),(1329,50583642480713),(1330,24483441382610166218039332),(1331,16040583295),(1332,7822234731705076514962),(1333,46734613487686),(1334,7121298993149453271193),(1335,9445602257235134636142),(1336,68727060938832),(1337,68725987065885),(1338,116559507513384),(1339,508966136890007593),(1340,62128984006692),(1341,270248416993779748),(1342,1157564204669861952),(1343,128656686538949),(1344,53881573171253),(1345,15705358435),(1346,102266796671027),(1347,4611978786491987329072),(1348,8633941019887496151101),(1349,51682550095951),(1350,8523333663),(1351,562985691710423069),(1352,864791192536989755),(1353,97926976263849039387459588),(1354,72846562326919315621159088),(1355,119860995194963),(1356,1080980467190964308),(1357,7969898772228406386757),(1358,1736788),(1359,94015828377707),(1360,123156108107928),(1361,129205368479907),(1362,69826371133531),(1363,68726725288027),(1364,193137990638882247014594314246),(1365,869299194035576865),(1366,60755311598650549368701076),(1367,8560293671679284551816),(1368,70126220681077910527270934),(1369,116560313409685),(1370,1053958868621434964),(1371,129205368479919),(1372,68726725288013),(1373,8892344059559786512560),(1374,1080992568865448030),(1375,59379802611780),(1376,6308978758),(1377,8523571270),(1378,418867204697006109),(1379,562980743304069149),(1380,4611938249146934468633),(1381,69825498406943),(1382,65289410679062857581273236),(1383,68725651185693),(1384,68725986730013),(1385,534850852799513347361698725920),(1386,14315177848892333588552),(1387,1071986469458534605),(1388,562980743303954461),(1389,129205368479917),(1390,1053968771675299925),(1391,130299712094256),(1392,132507057873052),(1393,14966808735),(1394,1035944470917161053),(1395,70125667467947571359850649),(1396,1062978720179642575),(1397,9445818460807802511536),(1398,100617462030500),(1399,8892344059559786487977),(1400,1144028117624897718),(1401,69826572542014),(1402,65289410679062857581273238),(1403,3578961118364319522841),(1404,8633891473697612832933),(1405,9150593986731625611357),(1406,819754099503210553),(1407,127961291594075644193300841144209903845382),(1408,423388398255448090),(1409,53882311516228),(1410,17114234932),(1411,50583239802957),(1412,53332018872397),(1413,563016477834649641),(1414,130304678666394),(1415,1541621599501957116888347532460036),(1416,7859195713916340969522),(1417,314474553079723567647203311620),(1418,9445746397715736567961),(1419,21104029974469940420186047504741089284),(1420,7181320242),(1421,6510329873),(1422,382851053202612249),(1423,1703910586891928834940339568640004),(1424,69825498456123),(1425,172884213550899841883573532533079089922052),(1426,6577414194),(1427,21103076649220553042591711637287256068),(1428,50516627145568190440730850457066700834),(1429,4169450602749328105513),(1430,508967238280781897),(1431,8855491107651666583633),(1432,10846937743311715508232),(1433,6577217586),(1434,16980517089),(1435,70126184012814281074090120),(1436,69516112662215539636289564),(1437,69825297080351),(1438,69825297129531),(1439,14351949740946371952644),(1440,3136320322089578283044),(1441,72846340934460285912662152),(1442,132043682994921191422674445203847115751428),(1443,128657827389637),(1444,382851052867067929),(1445,59378191736873),(1446,77380144857966262831554733),(1447,360328106927792153),(1448,2693476862731758125081),(1449,113261375971486),(1450,120410080764061),(1451,3136239257296285614109),(1452,382838407678042141),(1453,3578961116714783645727),(1454,1071986469458256035),(1455,8855491103255029473344),(1456,59379332751396),(1457,6166132326603414875627148053676072),(1458,69825498677327),(1459,50583239565331),(1460,1081701851094536381957766235719026983231864836),(1461,698092031129903154),(1462,12550619199),(1463,138554371817629),(1464,3136315825087020687397),(1465,117110337872025),(1466,46734747705364),(1467,2031736),(1468,3506508439415229603651451901119541880748487333355250643396938470646661124),(1469,3578961118364252413977),(1470,16912449656),(1471,102266125508775),(1472,14499523693536048365572),(1473,8855491120847215517792),(1474,7181082669),(1475,69825498619926),(1476,14698537114),(1477,9372026982009962094644),(1478,128654940856372),(1479,563003285439995957),(1480,68727060938797),(1481,9371954901326582767726),(1482,12175256455500821782597),(1483,123159329726664),(1484,9372026984762097385631),(1485,436900845263757333),(1486,6308806723),(1487,508960090515644445),(1488,249),(1489,11602063174931137406660293283271579478954893950980),(1490,1468227909583437895),(1491,1947341606001797778061369811271684),(1492,6308405267),(1494,118478309418460561077829638),(1495,283757564930498568),(1496,53331616145416),(1497,8389091373),(1498,21104029974474776713742284939205853188),(1499,17046683768),(1500,12282396724),(1501,1474612),(1502,4685972937716472815641),(1503,118479416146543790858043398),(1504,6510313489),(1505,12282298408),(1506,1724175665335251888982071854546948),(1507,2576175524320915706143607032430596),(1508,15033884768),(1509,436900846270783557),(1510,53332622811168),(1511,14124447072712326717601454937149063172),(1512,98966449619093),(1513,1835104),(1514,6308929606),(1515,13355434069),(1516,59379332751380),(1517,68727060521013),(1518,1499153),(1519,6308831299),(1520,4169256925423215099940),(1521,68725584339012),(1522,13624737989),(1523,118761551651016),(1525,499930348118155272),(1526,68727060471853),(1527,68727060521005),(1528,960679252996409779283183140868),(1530,68725986779165),(1531,68727060832333),(1532,69826572173359),(1533,16913326204),(1534,1751954682080706564),(1535,59380205002793),(1536,68726657818665),(1537,563000536661114930),(1538,445903097857089556),(1539,382851051658977300),(1540,3136275286093304504345),(1541,292764765661839405),(1542,62129789821002),(1543,68726724976693),(1544,16980385985),(1545,71939609532131683140452521),(1546,69826371133519),(1547,69826572460111),(1548,5704753181),(1549,382841706615603229),(1550,5704917069),(1552,69826572312638),(1553,4464494904794943995929),(1554,8781713157804248031390),(1555,1541621604640814286542195166150660),(1556,68727060832341),(1557,68726725189709),(1558,8389304397),(1559,59929088598084),(1560,2515206977083842388215272709423108),(1561,6899654294052537065554),(1562,1013427027301310612),(1563,72846562344937564031951017),(1564,68724644552745),(1565,117572721930475793989894150),(1566,69824491937865),(1567,70729207945965710945304730),(1569,9372022455321329320094),(1570,8707921675158453280930),(1571,1058450378587496602),(1572,292768064398008357),(1573,68725584338964),(1574,68725584339004),(1575,831929559901820997195992203296),(1578,68725986992196),(1579,8523571262),(1581,77380144857966264442429647),(1582,8523571222),(1583,8560194582591139020881),(1584,4899495972),(1585,7121298996997744017558),(1586,5152356036069322127098940623356064),(1587,562999986905301060),(1589,4611938249145994944537),(1590,69825095778335),(1591,68725584134173),(1592,68725584175133),(1593,279256166205571091),(1594,6510305350),(1595,292764765661798420),(1596,69826572542043),(1597,10403119255),(1598,8389140525),(1599,30789882634260),(1600,72846304040963891955007624),(1601,8892389116999288537254),(1602,490946789235949621),(1603,9334926305739763105938),(1604,13020446866),(1605,8523726939),(1606,102266259726501),(1607,130305551278274),(1608,18776927656597554358921924727409786884),(1609,436900846606229533),(1610,884741),(1611,8892344072204908503200),(1612,1058467972921122988),(1613,29319956425899265936031800),(1614,2535489386385262581218664176025604),(1615,9445818456959444754633),(1616,53881573171235),(1617,960679253586696574746052657156),(1618,69826572066863),(1619,12027849146543121170498),(1621,954870333856481429),(1622,131405465313438),(1623,77380144857966264442167465),(1624,837769594638180413),(1625,306275564543836180),(1626,118761551470745),(1627,127004197445778),(1628,65288783480752204265234568),(1629,68727060783189),(1630,68726725238861),(1632,14646948997100780822546),(1633,129207516225731),(1634,245137820477690364107902099476),(1635,62129655504975),(1636,81919321194564),(1637,68726725025851),(1638,69824491544601),(1639,508966136889974829),(1640,562985691307679776),(1642,68725181521949),(1643,51682549948447),(1644,69825297268767),(1645,837759151493054619),(1646,101167217844387),(1648,70124486750212318741995656),(1649,4685981960860928057385),(1650,117269973957713831009583108),(1651,101167217344610),(1652,101167217483883),(1653,69825297129503),(1654,69825498456095),(1655,59929893904416),(1656,117110941851801),(1657,101167217828003),(1658,1071986469458370723),(1661,15786225513309700026372409321471393796),(1662,878304192523108507),(1663,810737553594581141),(1664,572025878663094352),(1665,9372081013107104423958),(1666,8892344072204908503199),(1667,126457663045790),(1668,8560262141533687939208),(1669,72845197051658138817970329),(1670,70125113957525223174865049),(1671,70125667485961969869537416),(1673,779216205366214819),(1674,131956429430987),(1675,1080966173539803194),(1676,837768498012176421),(1677,21103766325432849949307763448952782854),(1678,1004412131129745566),(1679,68726658179157),(1681,70126220762172394527023240),(1682,864788446912536744),(1683,873787398823288983),(1684,14698406047),(1686,824258248953856148),(1688,864779649745617045),(1689,8892398120349648748704),(1691,16980582593),(1692,860289794953273506),(1693,9371810779537410564153),(1694,8707921659766498492578),(1695,113261375930526),(1696,1013427027838517396),(1697,954871434978828435),(1698,999919526887129244),(1699,1139541563380416668),(1700,106115020071065),(1701,1067454278904684692),(1702,8781695141206715383966),(1703,1085494517682479270),(1704,2210970833029067331860461986643972),(1706,74961259993873605262114980),(1707,8043640706481939251346),(1708,69826572410959),(1709,864791192133902361),(1710,864791194214801465),(1711,116560715472954),(1712,101167217746073),(1713,130304880107693),(1714,72846562344937562890952873),(1715,6789217065226944659604),(1716,123709353566356),(1717,1080961229026295973),(1718,524942193923181557990164701330),(1720,1144027566728003710),(1721,58337459986447837458366600),(1722,1157548814259364036),(1723,6166162033838778608563748044341273),(1725,14351828114618972332050),(1727,70125519893996081396629640),(1728,828761848849703060),(1730,8560212598639050645640),(1732,72846303896839356083912840),(1733,77378373727311667630825632),(1734,77378373727311667563667616),(1735,68727060840484),(1737,7822243745501468131474),(1738,1947341606001797800579367948124164),(1739,8265006104876052815936),(1740,106115154485412),(1741,1008908579635978298),(1742,9371999900483042443326),(1743,123709353599129),(1744,9371954912317672497220),(1745,7181205540),(1746,7822234731705143623826),(1748,131955623329875),(1749,11073847364),(1751,139652204838995),(1753,815245002385178787),(1754,9372081025208444158078),(1756,64382827035356422594650261),(1758,120410080534679),(1761,76776087785534668523651198),(1763,1144046262451945540),(1765,138554573144173),(1766,1035933479894769727),(1767,76775644937549720843518036),(1768,815237854552834195),(1769,113811936993429),(1772,99517144965268),(1773,9298167936026860560442),(1774,8855274923878597517424),(1775,579413973687660292152866234429),(1776,106115020169380),(1778,138552693194835),(1779,9371954898027645567102),(1780,76773652545041578733273108),(1781,1080992567657201732),(1782,1035933479894769758),(1783,1062954527165358244),(1784,1080992568865448047),(1785,1053947878404235356),(1787,123709353795737),(1791,7379562422875380580415),(1794,1135033564968681565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2450026,get4 s2450026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2450026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6e51086b707b5 0x198c242847d14d5 0x9bc1ed873f0f8a 0x214c52d86ef0de6) (w 0x2404488893b115e 0x1a143cc885d0fee 0x180409880830bea 0xc3c1558aba88fb)) (q (w 0x1c2c367801a8f33 0x9b434b8061066a 0x1b3e1aa8b78866b 0xed42d781990be1) (w 0x24022d7c2ab0e3e 0xcd22f8c0830bea 0x2d545704335895e 0x26d2385c01b17ca))) (q (q (w 0x2e9c3678ac90d76 0xbec4ff896708ca 0x22bc43d88ef10a6 0x16bc42e882f0fee) (w 0xd8c13784f90a22 0x148437786f30ca6 0x165427181f10d0a 0x24ec2fa870b0f8e)) (q (w 0x4c404187c7066a 0x1c2c2ff433588fa 0x16be23e80830bea 0xc741d781070a01) (w 0x17d415584f90a3e 0x12146bb809c8d9f 0x25dc3a481830f0e 0x2fc41aa82f506da)))) (q (q (q (w 0x23bc42984a514e6 0x1b3c3fb88af1252 0xd8c137867d0e16 0x7c434286ef0de6) (w 0x11f409880830bea 0x24ec19a85af0be2 0x60e3e188a4813b 0xd8c46387991b99)) (q (w 0x27409886f30106 0x271c07a850a866b 0x2ce45d184851762 0x2b2c5fa8bb3094a) (w 0x24ec46d8929167a 0xcd433e882f0fee 0x4c437786f304de 0x27649c809d0be2))) (q (q (w 0x18dc2e8824b0db5 0x1ca426e86bc866b 0xd7c39f81c1058e 0x280450a8bdf029a) (w 0x18842e88a21066a 0x20bc3fb8901126a 0x27449d8a8310ba 0x20e04185f50262)) (q (w 0x27646c82b71159 0x212a098c1191491 0x1a74374435f8e76 0x20e041847d8dca) (w 0x129618a81d3041d 0x1af22d7c01501ad 0xddc1da45f19682 0x1a7626888c08cfb))))) (q (q (q (q (w 0x16a2367c25b05b9 0xce2385c2a30cda 0x9c4358474984f6 0x20e041893c8f33) (w 0x19123e1c5131969 0x1c5c37383b9032a 0x212e04b80be8f8f 0x1bca524c15305bd)) (q (w 0x1a3c32e839712b2 0x31f436d80fb0d12 0x20bc42e84d1136a 0x155c31589110fee) (w 0x24ec48888ef139a 0x20c2fc840b126e 0x25a447743978b2a 0x24dc49d88af14d7))) (q (q (w 0x34c21088669577 0x14346fb84fd09f2 0x1c8c2fc83971576 0x4dc4e643978106) (w 0x4de49b893b1222 0x154c344865d1645 0x18ac63e86d90b2e 0x24ec3fb882f10ba)) (q (w 0xdb459c44219252 0x1bcc2a985550cba 0x31f436c86ef182e 0x23bc49484210c56) (w 0x20c1cb89371276 0x108611a81b8872f 0x1643dfc7bf0ab9 0x2aee0ed8d7290cf)))) (q (q (q (w 0x91c652845d19f5 0x53434586890de2 0x25642568cce9683 0x1d2c3d989110bb6) (w 0x1b6436d8b410cba 0x20bc2bf87f70c56 0x2d8a4acc57d10ba 0x2564271855b00ae)) (q (w 0x19743a587850f72 0x1b6436d814d1682 0x18ac3fb882f10ba 0x7c4290857f0afa) (w 0x24dc2ca83950816 0x290c08a455b9276 0x66c28a80491222 0xcd23dcc3151bee))) (q (q (w 0x37459c895f1322 0x24442ed8a4102c6 0x176e3fb882f10ba 0x6c1f586fb0ca1) (w 0x1ee443d85db135a 0x1bcc0a6865d0cb6 0x156c36c86db0dde 0x17e449d89370c56)) (q (w 0x20c2fd8397062a 0xa7c2c18cc28f73 0x45c08a83af044e 0xc740cd85150092) (w 0x2e9c22a826c822f 0x45c43d85db09c6 0x197432d83631546 0x23ac379814d11b6)))))) (q (q (q (q (q (w 0x1b6c4298c0f0dde 0x21742ca85210db2 0x24ec49b862b0fee 0x17ec2ad87b9115e) (w 0x45e1cb80830bf2 0x1b6c13282471671 0x154c2aa868f0d12 0x15bc2b889cd0b2e)) (q (w 0x156e49d89290c56 0x174a2c1c6fb00c1 0x1f0c09b45db8596 0x236c5508338826f) (w 0xd8c2a98b1718ca 0x156c3798c170db2 0x217441787f71252 0x24dc49d862b026e))) (q (q (w 0xe5c18a85f9022e 0xfea09bc0830bf6 0x58c283850b09b6 0x154c39f8b390f4a) (w 0x1b6456888530cba 0xe9437786f3182e 0x21743fb8929115e 0x24dc09b893b0c56)) (q (w 0x45c04185f90816 0x3344b74117927a 0xe5e37481379bb2 0xc6c06681971599) (w 0x25bc374455b8a2a 0x1ba430d8ce68f4b 0x16042c28d3e8f73 0x1a5c64c827b046a)))) (q (q (q (w 0x23ae02e805b04da 0x322429b860f0371 0xb8c10380c702a2 0x158c66186e905ba) (w 0x3222103caed063e 0x330c29a812b8256 0x73c6e686f30ac6 0x45c3d288eb040e)) (q (w 0x286a103c0830bf6 0x1e2c6d28015026a 0xe3c2e881bb15da 0x37c454186e90c36) (w 0x45c04185fb040e 0x1e94541897e840f 0x143427e89ad01a6 0x45c04185f9040e))) (q (q (w 0x1e2e39386e4840f 0x81e08b8083040e 0x1a5e096874d0d2d 0x31c4b6844f190d) (w 0x19044b786430d2e 0xb740e782df0dd2 0x19744cc4697862a 0x20c34b85fa8e9b)) (q (w 0x1ee234bc117040e 0x81c18a86971506 0x81e08b80830bf6 0x22ba34bca6111b5) (w 0x22ea3dcc8ef05ea 0xe1413648eb9522 0x9b608a8cb90826 0x16141368313118d))))) (q (q (q (q (w 0x14540248c990b02 0x9b60cb805b00ba 0xb540558b6b02a9 0x236c17a8341056e) (w 0x256647788af1b9a 0x17ec3d2819704da 0x81c08b80830bf2 0x24e408b80830f16)) (q (w 0x290e0ee820e84db 0x18143d987ad1729 0x1bbc22d847b095a 0x13ba548ca130d12) (w 0xe943774b178d76 0x24d430e8a909683 0x24dc6f885210b2a 0x17e4205826d1506))) (q (q (w 0x9b46f88b410106 0x3634209426d8106 0x19fc2c085851972 0x1c640cd851513d6) (w 0x2b4a33fc31d0092 0x141408a83f502f6 0x244452084d101b6 0x65452b4a9189f2)) (q (w 0x6c4bf896f0d6e 0xc7402483a51522 0x1d3200dc67f1252 0x10943778ca702c6) (w 0x2ac27883d9182e 0x1ba44b78195155a 0xe94268850701b6 0x102c00d85131222)))) (q (q (q (w 0x24dc417885d063a 0x287200dc67f1252 0x19fe6068a2f086a 0x24da3a6c3630d4d) (w 0x6c49a8df10cfe 0x17ec2fc811704da 0xbec438401b8106 0x92c5b4426d914a)) (q (w 0x283c60b8c23149e 0xbec15b8acb05a2 0x287637481168cff 0x215c02c87bf16cd) (w 0x17442e781c907c2 0x1adc35c8cc48f7f 0x1efe17d80b90f7e 0x183c0dd82eb0059))) (q (q (w 0x14e44ac85d50f1a 0x54c06483d107ce 0x13f44d68c1117a2 0x16543df89110a1a) (w 0x217430d86d50a42 0x22bc43d87f7105e 0x231a016c96f027a 0x4b4372872700fa)) (q (w 0x2e463f867f11b6 0x24dc3fb882f10ba 0xbae494896f05f6 0x55c5258bcb1671) (w 0x2f4429a8b890b26 0x173c0e48501074a 0x1fdc41785d112fe 0x19fe45789290946))))))) (q (q (q (q (q (q (w 0x17046538ccd1331 0x217432e867f0d6e 0x24444b7813d105e 0x186c49484a305d6) (w 0x22bc43d8937005a 0x17e420582070036 0x2d0408b8083143a 0x17e408b8a1d005a)) (q (w 0x6e103801b0106 0x32945ca877d09d1 0x28bc378845b138a 0x173c344868b181a) (w 0x6c5418df1126a 0x287430d882f126e 0x6e49c80830a42 0xb61a3824514f5))) (q (q (w 0x20e47283411bd1 0xb5c59f85cd09e1 0x45e316873f18fe 0x81e27c83d11b8d) (w 0x376200dc01b1279 0x113c00e4245819a 0xbae0cc85b8803b 0x332c4748d1f11d9)) (q (w 0x37cc6ed84cf0c42 0x19fe26789428947 0x1e3646f8ccb11e5 0xb7a3dfc2a5075d) (w 0xd14479485d862a 0x1b6436e8d170c56 0x5a40b9811492b3 0x266636388c692ff)))) (q (q (q (w 0x74c57649ad8036 0x76e0ed8db2943b 0x1b9252bc4611605 0x297c4794a918e12) (w 0x2c0e1ef881095a7 0xea5aac6c3118d 0xf7c4854b638366 0x1e45cc4b6b9236)) (q (w 0x2e6613f81ee96f3 0x24125d5cddd1295 0x2ec62e7891507be 0x4325e5c61d1161) (w 0x54406b4be99566 0xbdc60440d7814a 0xbde35f893c82a3 0x68e0aa81690345))) (q (q (w 0x1afe13e8c8d0c2d 0x23ca50fc4dd143d 0x19325f8c8df14c2 0xfd462f4bf388d6) (w 0x307e54186bc9813 0x5fa620c0930f75 0xc74686417f86ce 0x2e5622b8b9486cf)) (q (w 0xb7a225c07b0895 0x115c41c4c518612 0x20e61878d8c88af 0x12923f6c2b70fd9) (w 0x16ac38544a5854a 0x1c4616187108e17 0xba2d4c5ab0b51 0x3254549402f8dd6))))) (q (q (q (q (w 0x1bae3758b928b57 0x27da042c08501f5 0x2c6c25040fb992a 0x59e58d81668943) (w 0x45a4dcc4871371 0x2c6c5da41178c5e 0x14b6269852c93ef 0x13ba549cbef1945)) (q (w 0x2d5449c4b938176 0x14542628ae6976b 0x314e23782ae95cf 0x236359808d0d59) (w 0x1b6262cc62b1295 0x22e262fcccb1b2e 0x9cc0f741838306 0x2a8a139c219042a))) (q (q (w 0x26da632c6f306c6 0xa34345456d8ada 0x6060c0859c98d3 0x15ac55e4c998aa2) (w 0x24447028a2c9947 0x2be657c896a9953 0x22ca1f9c47107e5 0x11b41574bcb9796)) (q (w 0x242265fc431085e 0xa8410b4cc39326 0x1b6c310867e998b 0x1d2419e4ccd8dba) (w 0x333e0f082168e93 0x21844bc4cd38542 0x1942419c7fb1066 0xe7a430c05d00b6)))) (q (q (q (w 0x96c0eb439f82ba 0x227c0a8888299bf 0x54648c8909116e 0x24ca673c6d912a1) (w 0x19544894b839706 0x33e65b0890299ef 0x30324b1c40312c5 0x8a419e4cfb8caa)) (q (w 0x241432a89029a1b 0x22c450488a89a23 0x33e2454c8b31156 0x18fc30a4cf99466) (w 0x71c4474d17845a 0x33de67b89149a3f 0x242a690c1d10d01 0x246c4a589451412))) (q (q (w 0x34be34e85049a57 0xb7a69ac6790c31 0x2f9430c4d3f9ada 0x35b60f185e49aa7) (w 0x25364a086211299 0xeba536c18f14d9 0x258c009429d853a 0x2524606894292c7)) (q (w 0x20344c38a88981b 0x221c16a4c0d981a 0xebc0ff825c910f 0x2ffc44f425d854a) (w 0x1b144cc4d6f916e 0x86412d86ae9333 0x26143744d73854e 0x28ee24f8a3a9aef)))))) (q (q (q (q (q (w 0x35e615381d30431 0xcc26bec6c5118d 0x287c35e49fd93fa 0x323664682e29b07) (w 0x13ea6c3c1f11aa9 0xffc1e74d8d8a26 0x118422d859a9b23 0x2bd618e8af49b2f)) (q (w 0x22d26d2c4191145 0x334a4a9c95712a6 0x84a4abc3130092 0xec2669c1e30092) (w 0x18521dac3b5020a 0x35b26d3c6a504e2 0x16fc5404d6d8bde 0x5640798aa89503))) (q (q (w 0x36c666588d69b5b 0x166c2ce84791b59 0x28b45ea8a41006a 0xd62a784d114e6) (w 0xe72018c0310eb9 0x20464889770686 0xd0e68a8d7e8103 0x11e60dd80ab05c5)) (q (w 0x28fe30e8659147d 0x1a2c3448c1d1921 0x8e2241c483135e 0x484198423984a6) (w 0x1cfc3b1821d068e 0x7ba10ec729099a 0x7aa6bfc3670366 0x1c7454941b7836e)))) (q (q (q (w 0x6a4198471d97de 0x273448a4a938242 0x21453b4dad9232 0x36ce36a86fe810b) (w 0x1a22615c6311855 0x21ca545ccc71516 0x22ea6dbc88d0606 0x30ba6ddc8bd13b6)) (q (w 0x4843dd4c2f88c6 0x18fc3fe86ac9b7f 0x370641189448ffb 0x208c6e2c99911a1) (w 0x11dc3024dc98ac6 0x37564cc893c88ef 0x375e45d8c0f1145 0x1a4e37286930dd1))) (q (q (w 0x18242bc85709e1 0xb7c16e80d304b6 0x166c1e88c089bbb 0x2e9a604ca3918ea) (w 0xd7435e873309be 0x280450a8a57058e 0x28cc0e08b850b7e 0xaec05682d6858f)) (q (w 0x247437f4de385f6 0x37a618e82de8dff 0x37d60e781dd0429 0x297c4654df981de) (w 0x36066c080609bf7 0x10c4217819508da 0x37f618e8049159a 0xa7c10b89c9075d))))) (q (q (q (q (w 0x7ba700c07b00ee 0x380410b83af05d2 0x247429e892485d3 0x4060808de89c07) (w 0x249429e85651811 0x10b2604c9191262 0x381e2008e058966 0x38260f1829f042d)) (q (w 0x11b43dfc7bf00c1 0xffc0668431085e 0x5cc0c78071159a 0x124691810101c6) (w 0x32da705c5ef063a 0x104c2008dfd0186 0x1242f78e091c16 0xba265bc101063a))) (q (q (w 0x89c1f28061054a 0x3bc14f8cce85d3 0xba421783fd0826 0x33407f8df9044e) (w 0x40418e80490186 0x3022667cde9196e 0xce435f86e90dfe 0x1d5425f846f1b7a)) (q (w 0x10bc0e983cd00c2 0x5cc11382e904e6 0x12403c8b3702da 0x3341d18cb701ce) (w 0xc74667818f159a 0x64202416d8202 0x1e40c783a302da 0x32dc0808049199e)))) (q (q (q (w 0x24c448e89cc82db 0x380c27742e9925a 0x297448643a389a2 0x1ba417483a3080b) (w 0x12fc23784671b7a 0x29a411383e50856 0x1efc05585f501b6 0x1424488422782e6)) (q (w 0x89c604c3f50dff 0x38c0c78acd019a 0x40406d831d0092 0x2902071c16d196e) (w 0x1682113c911124e 0x249448e8c551536 0xba42848a5d07ea 0xb7a202c2e9080a))) (q (q (w 0x1240718cb901fe 0x38e3e18101063a 0x1b1c11345a198a2 0x5b42fb89ad01b6) (w 0x5b607187c3196e 0x32dc06d8c090855 0x40602481010f86 0x12fc209837d0f7d)) (q (w 0xf441c442278972 0x3fc0b682270202 0x1f0c2d080ab019a 0x32dc18e80e301ce) (w 0x3fe252806081c7 0x334080c1951599 0x314c374416d863a 0x10bc21585f50966)))))))) (q (q (q (q (q (q (q (w 0x1664030422787ca 0x321c4f58227844e 0x30c068816d14d2 0x12418e80e30226) (w 0x1c2438986ca8713 0x90c14f83ff076a 0x321c0c783fd0026 0x30c068816d14d2)) (q (w 0x2bd4024831d0226 0x37ec6e043b581c6 0x83c42f81bb0827 0xe044e483ab124e) (w 0x90c14f89eb076a 0x2bd40c783fd0026 0x3440b68a69190e 0x12418e81130186))) (q (q (w 0x74c13943ab81c6 0x26645aa8d450036 0x342c13f89e68037 0xa7c121801b0756) (w 0xe241ff83fd0026 0x29a46438af5031e 0x44c06180d102da 0x6e024831d01c6)) (q (w 0xff41c4c9990b25 0x29a4643801b044e 0x30c068816d13d6 0x63c024831d0226) (w 0x4200dc0e315ea 0xe22008c1cf1576 0x2bd40c7804913d6 0x247448c422781c6)))) (q (q (q (w 0xba41d5c3a30b3a 0x17d42f785f7135a 0x27ac2b18227155e 0xc7408980d10156) (w 0x38c57a817b0092 0x140c63a42278036 0xba41d583a3121a 0xe8e2fa82e9880a)) (q (w 0x10c40d983fd0075 0xaac25d821706ce 0xe8c174831d0092 0x30c06880ab13d6) (w 0x5ec024831d0226 0xeae00d80e315ea 0xed60e982a506cd 0x100421884b300c2))) (q (q (w 0x10160b680490bde 0x74c1fe8d8500c1 0x85c1b381b30076 0x2d544d680c302da) (w 0x38c024831d0226 0x10fc2994405880a 0xeac20282a500c2 0xba21d5c22702da)) (q (w 0x9cc0e980610982 0x90c0bd80ab166e 0xffc1e685330026 0xeac0c78011007a) (w 0x5b4068801b044e 0xc7408980c313d6 0xe8c0718af50092 0x27ac01e83cd0a66))))) (q (q (q (q (w 0x6c0bd80d10156 0x2bd40c783ab0022 0xc7408980c3044e 0x182008c0e30092) (w 0x10bc65f846d1af2 0x89e1d1803d966e 0x17bc70480131a1d 0x12418e811301a2)) (q (w 0xeac0718af5031e 0x26b401e42738022 0x44139822716aa 0x3440bd801b0756) (w 0x27ac0b68af50156 0x38c18e80490226 0x10b41f2803a8023 0x12415584c11a16))) (q (q (w 0x1246bc8061063a 0x35fc10b401b863a 0x29b201dc31d0092 0x1454654403d86fe) (w 0x2ab20b6c0110a26 0x38c18e80cd032a 0x7f401e81ee844f 0x4c1fe8e04807b)) (q (w 0x18ac55341ef87ca 0x5b40558de884e7 0xc7415587c682db 0x380401e81ee85d3) (w 0x44061810716c6 0x73c18e8049042e 0x89c1b381d300c2 0xeca01ec31d05be)))) (q (q (q (w 0xbb21d1c7090706 0xe8c36583ab86fe 0x321c0f7819d03fa 0x37a4061810714d2) (w 0xf4152829f00c2 0x145c071831d0092 0x5b411380110a26 0xdfc21e8012807b)) (q (w 0x7be6c98209075e 0x1c241c983970be5 0xebc18e82090772 0xc7409c819d0412) (w 0x30c534810700be 0xa9622286128413 0x1a0c0dd841312de 0x26b41d1892700f2))) (q (q (w 0xc740f7820905ba 0x29a46438107135a 0x351c20941ef8186 0xe0410789270376) (w 0xebc13f828304f6 0x41c0f7829f0486 0xc7416f89ad063a 0x1efc5768b9883df)) (q (w 0x41c0e984a514d2 0x7bc6c080610186 0xba401e8423083e 0x38c18e804902da) (w 0x4428985150a2e 0x17bc1da403d844e 0xd0c6c84107807a 0xf42f785130a2a)))))) (q (q (q (q (q (w 0x35c20b6c0110092 0x35344cc8653144e 0x5b4038c7c100e2 0x382400885151c0e) (w 0xc7402485ef1a46 0x89c0838061007a 0xf9403a807082db 0xffc03840758bde)) (q (w 0x145403a8e0702da 0x17bc6918e090022 0x18401e831d0092 0x37a2008c227020e) (w 0x1aba008c0110186 0x1304703866f08e2 0x6c1ff8b6280e3 0x2d4c0c7810d0186))) (q (q (w 0xaac6c4836700e2 0x348c08380610022 0x89c01e85ef1c12 0x4618e804901c6) (w 0x36241b381df03ad 0x12400882ab063a 0x34a43f38db48037 0x10b434d83630c2a)) (q (w 0x178420e8d72807b 0x43406c8d43007a 0xe0c38b871f0a26 0x9741dc897f02e6) (w 0x6c02d825b04a6 0x36241b38b53031e 0xc7470480110556 0x36bc278401b8092)))) (q (q (q (w 0x241fd403d9236 0x134452085050eba 0xe22038c7370f56 0x14f448c407582ea) (w 0x36648e89251262 0x3392071c5410301 0x48c6e841078c5a 0x23dc2a288e88247)) (q (w 0x60626c88c282db 0x24220ebc4d1152d 0x312c27881ef87be 0x83e42088ce8413) (w 0xcdc113c5d71175 0x5bc621424386c6 0x233a129c33d066e 0x36ba12ec8bd1962))) (q (q (w 0x162c47c427f9332 0xe0e28788ce8687 0x28e16f80a31a7d 0x10ea1c9c56b1b89) (w 0x14b427f839788fe 0x300a1d1c0090126 0x2ff435e43b5812a 0x1d641da80bd0592)) (q (w 0x524231873f0e62 0x313436c84ed049e 0x266443442c989a6 0xff618a86fa876b) (w 0x254205bc0b709dd 0x1af2202c91b0a9e 0x351a209c4db0b8a 0x319a20ec05b045a))))) (q (q (q (q (w 0x320a211c4d307be 0x4c007442f8bd6 0x17d454a400f9a0e 0x17d421840138556) (w 0x2aa42ce443d898a 0x944109446d96ca 0x14141e2843a894b 0x140e26c857515fe)) (q (w 0x2d0a158c2590561 0x93c61845178a1a 0x14b616b82d30292 0x15062ab86270db1) (w 0xcda2c5c61d1205 0x34c27e45939aae 0x13f423886808b33 0x11c427c45a189f2))) (q (q (w 0x178636488c08baf 0x23422fbc07b0721 0xc744d846839916 0x1bbc13786f28d37) (w 0x2e041de84f08e27 0x266447c475d8e5a 0xb4c0a48b1e8f57 0x1efe0e0800718fe)) (q (w 0x10f20f5c1b303d5 0x18221ec5150092 0x94404547c181a6 0x2efc368895e84a3) (w 0x16dc262851c8da3 0x19bc00747e78b72 0x145457a46718ce2 0x45e0a6811690bf)))) (q (q (q (w 0x1aaa42fc19b10bd 0x234248ec63d0986 0x2dac5f149258d92 0x119c309497f9236) (w 0x119e333863d0d5e 0x160a4d8cb6b1b41 0x147a54bc315132a 0x230a3e6c6c10f9a)) (q (w 0x6042824a9b98ae 0x322c49041818dda 0x234454d81810d16 0x178c0708217050e) (w 0x1b141fa861b0d92 0x3824201800f0f9a 0x364427c83cf009a 0x11c418a8b7308d6))) (q (q (w 0x32241e785d9152e 0xb7c16e80cb039e 0x2a5c238846b062a 0x17ac15582108303) (w 0x176632a89468807 0x13bc461853d1189 0x32222f1c1d71182 0x184227800f0246)) (q (w 0x2fcc2c884931052 0x178c29c853508d6 0x2ac06b825b039e 0xc5436482df05ba) (w 0x1c6438b87090302 0x6844118b6a8247 0x48e09186e48343 0x6864b689270341))))))) (q (q (q (q (q (q (w 0x164c09c807715f1 0x16446e485328b23 0x96c5f981a11436 0x30c53486c905ba) (w 0x48c0088181019a 0x1b9438c8709062a 0xba409b831505be 0x2d8448c41238246)) (q (w 0xde400741379212 0x9ee69c827b0343 0xba633b8679001d 0x6e22c8c379066d) (w 0x73c644459383be 0x11ac1e745e385ba 0x96c0e786511912 0x48c1f9831505ba))) (q (q (w 0x217406181810022 0x13c462588fc8e13 0x6ec09b81d7153a 0x25b41198962826f) (w 0x177430c813701c2 0xfcc30d83cd1bc2 0x2ac0c080110246 0x30c2f1870910ba)) (q (w 0x752070c31510ba 0x19e4142413784b6 0x75e00781e70462 0xa161ff83e70851) (w 0xfce0e684a51a25 0xcf2175c71f05d5 0x3246444429846a 0x129641f84cc8193)))) (q (q (q (w 0xcf419b816f0721 0x178e61f833882df 0x23e2384c385188d 0xf5c4bb47179996) (w 0x1e42fb43d78e5a 0xb6c0a68bc48bef 0xbec63f85cd1bc6 0x1aec08b47cd8172)) (q (w 0x18bc3e684f1139e 0x2f1208bc0b905f6 0x31fc16d82bb06a6 0x3a1a9cc7705ae) (w 0x3a336c66b0cda 0x9d404545898b12 0xe223e6c3b30772 0x161c2c4485d8936))) (q (q (w 0x31e0638c888b0f 0xb7a2c4c567145d 0x22e247ec0cd061a 0x2bca490c56b1332) (w 0x258e48289031bfe 0x22a4b6c2a31b15 0xa61d78029010e 0x2262043cbc315f9)) (q (w 0x1c7c1dc408b8c42 0x1afc1704a698336 0x239415b88b885c3 0x2a60548c888d7f) (w 0x2e342df803311b9 0x21ae58e886a9537 0x2abe495861d1259 0x1ba255dc65d1335))))) (q (q (q (q (w 0xe4c4624af9871e 0x2c7633885e48727 0x2c7e034806b0cc5 0x25e25a1c0db18b9) (w 0x323c309411d823a 0x232a4bccbe50fea 0x5342ce4b538d92 0x1c4c01a4b55828a)) (q (w 0x2d8e13a8d6a806b 0x1adc36c84e50b9d 0x66c28a85b489cb 0x2f0e26889b4971b) (w 0x24ca57ac0db15e9 0x317c4744405880a 0xeca5f1cddb1996 0x10a25b1c3b916c6))) (q (q (w 0x1244ad4c09829e 0xf5626983d492b7 0x21d443b8c4d1105 0x227c0fb89089863) (w 0x24dc17e88ee83ef 0xbf644b887b1202 0x3a2077c01501dd 0x5409c40e9802a)) (q (w 0x3ae00b80ea802b 0x4e209dc0170275 0x23c6444017802e 0x2960528c88811f) (w 0x322209ac1351911 0x31464440c38186 0x3060608c88818b 0x3222097c12f1911)))) (q (q (q (w 0x32c64441298252 0x4e613b8da68197 0x128a13bc2c3110d 0x1b545f144a38daa) (w 0x26e65ac89b8910f 0x17442e781c107ad 0x1aec2f84be39322 0x2cc16b45f18d6e)) (q (w 0xb246254c3f8576 0x310e0ae81868593 0x311e32e836b0de1 0x25c2546c36d1519) (w 0xd4631783510392 0x1cfc0be8c3b0de1 0x2da629ccd50a82 0x1ac21d40b78ab2))) (q (q (w 0x14ac29483a3023e 0x9943a5406b89a6 0xc441db4265890e 0x17c441f43a38336) (w 0x1b0446d44878382 0x13b45b38bce8a53 0x172c2754b67945a 0x66c38f869a89d7)) (q (w 0x2f3e2bd8cea8b97 0x32bc357871f172d 0x10a62ac5eb0556 0x117c27a84150172) (w 0x2cfc39c873f08ca 0x27ec0e381c90382 0x1ce61ef86b70ba6 0x11745f18b4b06bd)))))) (q (q (q (q (q (w 0x17521afc05708ca 0x317e39f81070392 0x319e2f484bb0d55 0xec40cc82a900c1) (w 0x83a641c71f0766 0x220c181894d0d86 0x188443e4c87913e 0x2104361894c8c43)) (q (w 0x321c04586210606 0xdf41bf800e8117 0x21062bf8cd88c43 0x1aba643c515192d) (w 0x73c2014c898ce2 0x3c15186ac9953 0x1c7c3388c5b0ce2 0xb262a282c898b7))) (q (q (w 0x32c633889c90bc9 0x7962f581e50bc9 0x83a65bc1c704c5 0xce2667c6d50d92) (w 0x17b21bcc3790266 0x152c56745ed999e 0xaac26286b4959f 0xcac6bd46b58e3e)) (q (w 0x14ac0ac809b0e7e 0x2d542ce8bc10d7a 0x1b7412784d90a0e 0x44a195c5650a7e) (w 0xc345b94565818a 0xe7e1b6839e96ab 0xf2406180390225 0x131428a8ae70866)))) (q (q (q (w 0x141a573c0491bea 0x15de26c857701be 0x173a5b9ca271189 0x64c0074bc18386) (w 0x2fc0038c4099b3 0x1eae2b587aa9883 0x2f3c3a58c3b035d 0x33965b182dc835f)) (q (w 0x3a4c0c1331301 0x1d2429a85390926 0x31c05449819302 0x341e333861499d7) (w 0xbde3608df105ed 0x1b0614786331449 0x37e06f80dd12c1 0x25864a58a111265))) (q (q (w 0x3a687c749001d 0x344e19b8387070a 0x1e92694c7b70959 0x3f269cc4fd019e) (w 0x24f20a2c1450292 0x170c6504d3f8d92 0x72c3ba87ca9943 0x12142e1866512ce)) (q (w 0x284c20785cf0baa 0x17fc45c440f8c56 0x103c5b583d112ce 0x2cac512828d0522) (w 0x23e4255862b12c2 0x1e2c4a589510816 0x31644a8440f9266 0x25a445c46658f16))))) (q (q (q (q (w 0x361a4b0c8f90eeb 0x10142a9858d0d92 0x1b6c4e6814d0496 0xb0c2e1893d0376) (w 0x202c4b085cf0baa 0x25864a8893310d2 0xf8c53b85970fc5 0x1ccc39e87a1008e)) (q (w 0x6140558c7d01fa 0x39444285010602 0xf4448588691016 0x1dd42a985550a9e) (w 0x23e44a88933080a 0x25444a78961139a 0x252c3c5840f0cca 0x3f6492893c81cb))) (q (q (w 0x3a207c5eb1359 0x19f400746658ff2 0x514123873e8cfb 0x17441ee888117fa) (w 0xf041e147758baa 0x1f542e084a48783 0xf0e15b86bd101e 0x1e0409081b10fd9)) (q (w 0x18c02883c30ec6 0xadc35e8c0f00ca 0x2cc2e482d880a3 0x151460786bd00a2) (w 0x294c26882b70696 0x18e2b58b1a80a3 0x18c42d850d00fd 0xed427e850107a2)))) (q (q (q (w 0x32ba031c05110aa 0x2f7442640658bd6 0x3140ee821080ff 0x1eea1dac01d081e) (w 0x216429384df0f02 0x218c35e82ab076a 0x186c2f6862b0b92 0x1f5460786dd142a)) (q (w 0x1b340288855101e 0x6ec1778b0b1092 0x213402982d90382 0xbec42382f510a2) (w 0xadc03180ab05aa 0x1b0c42640518696 0x360a028c05110ca 0x14e2e4862b106e))) (q (q (w 0x482031c6010bd9 0x6a43f643b580d2 0x4721e1c52709be 0x1bdc4e9821f0236) (w 0x2e84401883b00a2 0x4765d088cc8237 0x1bda031c063181d 0xf0c27044a58482)) (q (w 0xd2c36e8c0f056e 0x274c1da81b08787 0x1af4090815f0dee 0x303c15b84e70166) (w 0x151452d834b0dba 0x1d643c18c410f76 0x20fc39887470eca 0x8402882b710a6))))))))) (q (q (q (q (q (q (q (q (w 0x1b740a58c0f08ca 0x18041a582d90696 0x6c615b8c0f0bda 0x2b441d8bfd0df1) (w 0x14435e81b105f6 0x11940108a7b1742 0xb6436e814b181e 0x1cc20d8c2b70696)) (q (w 0x1194028875910a6 0xed61a586dd181e 0x55c29a8b890711 0x2e9c09089230b2a) (w 0x1cc43b281190a4e 0x2fc17d8b7689c3 0x6c42738097076a 0x52c0108a7b1742))) (q (q (w 0xadc1a582d90dba 0xb6638f83a28363 0x172c20c43a38556 0xbe404388c5117a) (w 0x2bac34a43b58586 0x123e25e848f0d66 0x1a5615586210761 0x17b2247c19b091d)) (q (w 0x303c30d86ab0cd6 0x17b2335c4bd0e3e 0x1b0e30d89ad15d2 0x209c4868b270a49) (w 0x30c417d8c231592 0x8c02886d5056e 0x9341a586dd08ca 0x2ce2366c1b1181e)))) (q (q (q (w 0x2c9c1b788150bd6 0x2e9c2928371005e 0x14415b82fb1592 0x1b7423280231742) (w 0x6c4607824d0696 0x152c1e18732805f 0xbc409887706df 0x93436186cd09c6)) (q (w 0xd2c60786dd08ca 0x6c40118ba100a2 0xaac44e402f88ea 0x250433681c70d62) (w 0x248c2a58b270236 0x186c232824d0d86 0x1441a58c0f0dba 0x11d403c81b10046))) (q (q (w 0x16540178ba11076 0xbe38f84bd0cd6 0xdba08dc40f0405 0x1b74232802300a2) (w 0x6c4607824d0696 0x1403187ba8407 0x139c5d382030a4e 0x1d1c3c1859505aa)) (q (w 0x11942e486bd049a 0x8c1a586dd181e 0x18e15b80510362 0xbbc20c8695010d) (w 0x18a1b7c71f0586 0x1b74585836f158a 0x1af21b7c02f0696 0xc3c34a43c38b82))))) (q (q (q (q (w 0xbc44e88cd0e3e 0x6c40e38ba106de 0x1eec04784e0805f 0x25340e08a15003a) (w 0x2334187821103ba 0x22742e482ab0d7a 0x2b443a38783038e 0x2bec497811b171e)) (q (w 0x8c0dd8051056e 0x11940d8824d0c36 0xbc607834b0dba 0x48208dcba10daa) (w 0x1e0c0e087bb1596 0x1cc43a38ba70eca 0x14415b82fb1592 0x11940d8824d0046))) (q (q (w 0xdbe607834b0dba 0x17243998b330999 0x204c43c8ad10382 0x8440ee808f06de) (w 0x6ec02882b7061e 0x11940d8824d0046 0xcc20785210556 0x17b400e86010236)) (q (w 0x303c30d834b0dba 0x762718ba1005e 0x1af4620809706dd 0x1d1c2e487590f06) (w 0x106416a8ac50e62 0x14415b84e3003a 0x11940d8824d0046 0x148408d834b0dba)))) (q (q (q (w 0x7660785ed0c02 0x21d417d84cb06dd 0x273c43c40338696 0x742e680330a9e) (w 0x303c0d885ed0c02 0x46c1a5802f0dba 0x28541b7401d8a42 0x21dc17d80338996)) (q (w 0x1b5436e80d909c6 0x20ac10140978696 0x46c00e8097133e 0xca00ec34b005e) (w 0x21fc10182fb1846 0xadc00e8947106e 0x765ed8ba10696 0x2b4439f81c100a5))) (q (q (w 0x9340118051056e 0xd2c36e84650362 0x136c006402f981e 0x1eec35e878309ba) (w 0x9340118a150b92 0x5043f681a9001b 0x8c02882b7174e 0x1b7423281b1049a)) (q (w 0x2f6c41b8c0f0696 0x17246d486bc8067 0x80c017803309c6 0x6c45ed82b7106e) (w 0x19c59f402f981e 0x27c2938ba70242 0xd8c37b89d30352 0x18c35e80870d36)))))) (q (q (q (q (q (w 0x1c7c0cd8b0b0b92 0x7415b82c30b2a 0x1cc43b2873f005e 0x1b74232824d00a2) (w 0x6c40118c0f0696 0x267c50a8dbe8067 0xc03380051056 0x1a40af84a48007)) (q (w 0x28543dd809f0242 0x1e0c3988765056e 0x119402880230e8e 0x303c126834b0dba) (w 0xdc409040058362 0x1c0d4832d0662 0x1af40018203000a 0x1d943c180330b92))) (q (q (w 0x14415b87310e8e 0x11940d8824d0046 0xe607834b0dba 0xed416c882b0019) (w 0x21c1b181a90556 0x2b14585832f0fda 0xbc00185550282 0xadc1618c0f0dba)) (q (w 0x741ca81b10696 0x66c1b183b28007 0x24bc19782ef0e3e 0xadc2aa8141158a) (w 0x2e845ed89470696 0x1af4273884a805f 0x71c2e4830705aa 0x1d640788395056e)))) (q (q (q (w 0xc01787310f26 0x11941268051003a 0x8c607834b0dba 0x149c00240038362) (w 0x5042e486bd003b 0xda437b89d30352 0x1b740d882b711ea 0x2e840018c0f0696)) (q (w 0x274c0d4801c805f 0xd2c36e81b10dee 0x140038a92803b 0xdc41b488210406) (w 0x17243b286bd003a 0x8c02882b70e62 0x1b7423281b1049a 0xce0018c0f0696))) (q (q (w 0xbd40d488210019 0xcc0a08ac50fda 0x1b7460781b1056e 0xe017834b0006) (w 0x23441b183a31109 0x24cc19782fb1a76 0x1b745fa8141158a 0x253c1a582b70586)) (q (w 0x2f6c001894b1742 0x143464b400d9332 0xce2f5893c805f 0x13410c830f11a1) (w 0x3414338893c80a7 0x221405c891b0a1a 0xaac2fa801306ce 0xaac078805280cf))))) (q (q (q (q (w 0xb5401981bb00ce 0xc5ed894b0696 0x14e15b89990362 0x172c247862111a1) (w 0xaac0198053110a 0xc5ed894b0e3e 0xcc24740539332 0x234444283a30c42)) (q (w 0x253c38f805305f6 0xc4a582ab1742 0x27f2019c99917b6 0x7400280070352) (w 0x1cc42e487650d7a 0x303c36e824d08ca 0xd2c15b8933133e 0xc0d8802300a2))) (q (q (w 0x18a002c00d1332 0x3400280331a76 0x2e84001894f0586 0x2c2c45040059332) (w 0x2664001894f000a 0x4b44c040039742 0x1e4df8060800b 0x1d1a006c50d137d)) (q (w 0x1b7436c83590c6a 0x152c2a48746803b 0x26242ea401d803a 0xc5c534403387a2) (w 0x14e627859c80a3 0xa52031c5df0371 0x17b436c4067994a 0x25e1f384f880d3)))) (q (q (q (w 0x142204fc5671579 0x269c2dc411b87ea 0x50612a85a08243 0x342a0d8c12900c1) (w 0x11a101c2ab063a 0x7e03f801f1086 0x34ba023c557160d 0x17d465742118726)) (q (w 0x1e4689816e85b3 0x1114030430780ee 0x8d4116812f024a 0xcbe49088ac865b) (w 0x206a198c2cf0db9 0xb8a1a5c82f0d92 0x321a1b3c33712d6 0x44444436f8336))) (q (q (w 0x1c6464b8ce48747 0xed60cd8011062e 0x103e1dc82590f99 0xeca20cca331191) (w 0xc5c0cd85870702 0x66c38785b70e1e 0x145458a43818a2a 0x213c24685bc88eb)) (q (w 0x1f341d98def02ee 0x66c008840f16c6 0x1a1423a83170a2a 0x103c64b88ca881f) (w 0x1c2207c5150336 0x1a745e187131082 0x11d603f834b1182 0x3c420585631bee))))))) (q (q (q (q (q (q (w 0x11d2247c38111a2 0xe0446880f10816 0xe042ba88d088eb 0xddc19f44a588ea) (w 0xde4579800f1192 0x1e6c38e88bb06e6 0x12e414587350e96 0x15f42bf8b8d093e)) (q (w 0x230423a84a51186 0xe0446887e1072a 0x232c28a83b5119e 0x123c1d1840f0e3e) (w 0xa2e678834b00fe 0x6ec52f87a51191 0xc5c16f82dd019a 0x233c1c189cc867f))) (q (q (w 0xcfe67888cb067e 0xb7c055869d09dd 0xcfc4f988c10706 0xa2e145831719e2) (w 0x11b219fcdf71181 0xde61a5871314e6 0x9421c0cd490f49 0x2a0c2e8425184e2)) (q (w 0xed63e08d408747 0x28cc48c82b31985 0x103e66786d88567 0x1b62160c34b0581) (w 0x1eac476446d910e 0x123e03f873e88eb 0x1cca252c07f12ed 0x1fc02c44e180fe)))) (q (q (q (w 0x139e03f874680b3 0x1b2292c07f0e61 0x1cda036c34b00fe 0x1d2a293c34b00fe) (w 0x1d3a2c3c07f0696 0x257a2dbc34b00fe 0x1ca22e4c34b00fe 0xd2c26645df8696)) (q (w 0x19ae1a5872c899b 0x1a561a5807f1759 0x292a34dc34b13ed 0xd2c55446c38696) (w 0xd2c03f8ba28d9b 0x1be603f8ba68def 0x1ca603f834b164d 0x1cb61a5807f177d))) (q (q (w 0x1cc603f834b1689 0x1cce1a5807f16d1 0x1cd603f834b1371 0x2cfa39bc34b1321) (w 0xd2c5c0473f8696 0x13a61a584e88e8f 0x1d2e1a5807f12e5 0x3272250c34b0941)) (q (w 0xd2c26f474f80fe 0xd2c03f8afe89bf 0xd2c03f8d1a8eb3 0x1e0603f8d508ec7) (w 0x1e2e03f834b1625 0x1e4e1a5807f1875 0x2f1a3cdc34b17f9 0x27e23d5c07f0696))))) (q (q (q (q (w 0x2c8a3ddc07f0696 0x5f23e0c07f0696 0x59a0bec34b00fe 0x1fc0fc41678696) (w 0x1fc61341f98696 0x1f5603f88668f9b 0x3242102c34b0409 0x18e23f6c34b00fe)) (q (w 0x1fc4ba463980fe 0x203e1a58a1e9007 0x1c72018c07f0061 0xd2c241471d80fe) (w 0x2061a580808907 0x8722c6c07f0b19 0x14b210ec07f0696 0xd2c163452d80fe))) (q (q (w 0xd2c42b42c780fe 0x1fc5e2481380fe 0x1fc03848158696 0xd2c28140718696) (w 0xd2c1a9450380fe 0xd2c368435380fe 0x1fc3df46d180fe 0x1fc1a583d68f7f)) (q (w 0x41e03f810687af 0x45e1a5807f022d 0x314a3aec34b0eb9 0x277240dc34b00fe) (w 0x992410c34b00fe 0x2f8a132c07f0696 0x2d9a413c07f0696 0x6ba415c07f0696)))) (q (q (q (w 0x317a0d7c34b00fe 0x1fc06f482f80fe 0x1fc16440df8696 0x1fc6ca42c98696) (w 0xd2c03f835e906f 0xd2c03f873886bf 0x20ee03f8b0e8e73 0xd2e03f834b0ee9)) (q (w 0x123a00ec07f0039 0x177c247407f8b0e 0x210e26685b68eeb 0x2332423c22b00c1) (w 0x189c247484995fa 0x30c16f46278c52 0x2502426c1d1061a 0x53437c45d98bb2))) (q (q (w 0x21460e78de0909f 0x1ec187862113ad 0xbde17b85d890ab 0x13822ecc5870fb5) (w 0x32c27e48578eae 0x216e0e78d2c90b3 0x3472431c7ad091d 0x1ea42db417782ee)) (q (w 0x158c29b892690cb 0x996132848e8a6f 0x43e0c88d27021d 0xe22057c0af0e95) (w 0x232433c07b00ee 0x196c2e4408d84ea 0x21a62fa8ae684eb 0x10ca43bc3131599)))))) (q (q (q (q (q (w 0x85a259c3eb0966 0x159210ac21504ae 0xf9c10a81dd0072 0xc4c25980611a12) (w 0x39c4ad40398092 0x78410a80068967 0x1241898039001e 0xb6c44089828073)) (q (w 0x12ec218421586aa 0xc7408043138802 0x1596509892c8203 0x1ba2443c2f91489) (w 0x33c08041238246 0x2436548893c8203 0x1bbc32e815d0d99 0x29344e881471366))) (q (q (w 0xe544948901074a 0x24dc49e80f11822 0xd2a490ca9113e6 0x71c020868f1bc6) (w 0x24a448088970956 0x2aaa1a5c2fb192a 0x1a3c4e88363061e 0x12ac2b389a3118e)) (q (w 0x21ec480834b1252 0x304448688af1242 0xb601680668697 0xb434784ab1201) (w 0x2b2c60b85870f0a 0xb6388892905a2 0xb4388c2fb10f5 0x24e446d88af126e)))) (q (q (q (w 0x27cc1ca86e90c36 0x24344908d371822 0x1600287a4805b 0x186c48f834b126d) (w 0x27cc01680050dd2 0xd9a002cd371272 0x26540698a97074e 0x1ba4372896f0c82)) (q (w 0xd2e06982e2805b 0xfb400c8a97026d 0x1904069834b0a02 0x1600286e912de) (w 0x1dd21a5c62b1259 0x17221b3c0b30176 0x9e40db47758ee2 0x9e61f185d2836f))) (q (q (w 0x174a486c58715a9 0x271448649218f36 0x246406c8a62921b 0x7760ee842081b3) (w 0x248e5e787130b91 0x28e2493cba90f35 0xce2497c3e10a86 0x21ac447412f825e)) (q (w 0x24c09f811e90d7 0x24e60bd8110827f 0x4560c880e70229 0x253630a8d250d61) (w 0x253e45880b910f9 0xeca4adc853091d 0x207a352c3af0d4a 0x1884641495f8556))))) (q (q (q (q (w 0x258618484c3097a 0x2ca436382631279 0x174c1f1800b118e 0x1e6c3bb87870f46) (w 0x378c2528059091e 0x214c61c821518d6 0x102c27182fb0fee 0x1e224b9c50d038e)) (q (w 0xc457497580da 0x1de4270497791b6 0xb6c0d6814303b2 0x29da0a1c7f70f9e) (w 0x9840a141ad9432 0x18ac0d6893a8287 0x6b649b82930d1e 0x186c130c6e91275))) (q (q (w 0x50e1ca81428ef3 0xf8a3bcc9690ef1 0x1ae42e0840d09d6 0x1e8c3bc8bff1696) (w 0x7ec0a1814d00b2 0x6b422e835117c2 0x7c43fb89370526 0x2a0a0a1c1c705e2)) (q (w 0xd5449d8bff0112 0xbc44408bfe835b 0x6b60a181ad038e 0x1f4c28282890d29) (w 0x24044b9892915ee 0x133405f83d3077a 0xf5c27089110eae 0xaec2e9814b102a)))) (q (q (q (w 0x220416d86bb0572 0x1fdc1aa863705a6 0x98423282f1038e 0x6b430d81430d0a) (w 0x1c7c0144143976a 0x66c18683750766 0x6b61818b508053 0x9862c38357091d)) (q (w 0x107c03084410939 0x2b8433686ab169a 0x6644e480fe85e3 0x1c7c57789a102d2) (w 0xb6a07fc4bd0986 0x1e746db43d79026 0x1a6c22f8780883f 0x29cc2cd86d90dba))) (q (q (w 0x32bc0b486708987 0x141615583b11342 0x1a561558467152d 0x20821bcc56d06f1) (w 0x43a34dc56d16ca 0x334c0ef800f018a 0x1823bcc0490426 0x13e427e83eb0192)) (q (w 0x1f3e33386ae8f3b 0x18545bc84951959 0x30b403f47d38c2e 0x132405e4813936a) (w 0x59452040bd89e2 0x26064ef8a8a92e7 0x1f3248fc6c9123d 0xaac53441498292)))))))) (q (q (q (q (q (q (q (w 0x230e48f88c29307 0x247e2e882cd0db5 0xe4259c18f0965 0x1b6a01cc5130202) (w 0x21042c34989869a 0xb4438e84e51786 0x161c38e49918c56 0x26a442c471d85a2)) (q (w 0x99c3be84e8933f 0x271422d83bf0872 0x33ec3038af3145e 0x16fc32a876b1426) (w 0x71451944e98c3a 0x18d425249a98f9a 0xaac18a83b0935b 0x6861bb81a09373))) (q (q (w 0x116423f88630871 0x116630386090b8a 0x3c220844b0361 0x6c6119822d065a) (w 0x99c22c422d8c26 0x1ab42d386ae865b 0xce406b82e28883 0x25c42c444b861a)) (q (w 0x25e04b879c88ff 0x29da2d3c5111a71 0xa4c5a581c714ca 0x117e22f8a068527) (w 0x123c26682bb16ad 0x31dc278846107b2 0x176c27845c5945a 0x2ec2e683528bb7)))) (q (q (q (w 0x58c4b943538992 0x16dc15f84cc8c13 0x2cc1af87d48f3b 0x1ce45a484f109da) (w 0xd7e17a835107be 0x2d5c05d86bb16e9 0x1e6c6c7473985ea 0x214c0e3848f1bc6)) (q (w 0x87e10f845890b3 0x2622196c26f0659 0x24433544598c52 0xb7c18a81d48123) (w 0x20ec2cf462985c6 0x2c7c377466b8d86 0xaec26646c38ae2 0x13840e084cc90c7))) (q (q (w 0x26266cb83e292e7 0x7ea4e4c0d11bb1 0x27a402980450736 0x20543ab80bc80a7) (w 0x1adc60240bd89c2 0xda464d8b3c8737 0x160e47e8582939f 0x1f044e9ccef1571)) (q (w 0x29cc5e6848e93af 0x31a24ebc58713ae 0xbd460546598cb2 0x5bc24a8d1293bb) (w 0x125633486170c2a 0x19a649e8dcd1345 0x1b2411389a311a1 0x14a447046698cd2))))) (q (q (q (q (w 0x24a45c389108a53 0x27a656b806091c3 0x1b6c456835511d9 0x127400749f7954e) (w 0x27e66328abc893b 0x8824fec60d04a5 0x6d411c42218eea 0x8e62c58904836b)) (q (w 0x2e142658a0f12e5 0x149c3e5458b92e2 0x8b611686148eeb 0x22c23e5c4bf0859) (w 0x2a0c303889917fe 0x281e2f689f692e7 0x12f42d982eb05e1 0x2e846ae88cc943f))) (q (q (w 0x12428a8b36919b 0x30c5564a258bea 0x9451c87ee948b 0x33b438985869497) (w 0x84c18e804c94a7 0x17f65d085fc8427 0x17e22fdcba10bf5 0x2e8436545f99742)) (q (w 0x22d65d088b48d97 0x147248bcba1122d 0x2e8428f451d9742 0x241e5d089068a3f) (w 0x1c82392cba10e49 0x2e844a347219742 0xc8e5d08322928f 0x2502190cba10641)))) (q (q (q (w 0x2e8428d49419742 0x1c9e5d087268a37 0x227247acba111e9 0x2e84391489d9742) (w 0xc965d083248e47 0x355228ccba10a31 0x2e840394a639742 0x17fe5d085fe80e7)) (q (w 0x3923f3cba10fcd 0x2e840f640e59742 0x21265d0884883db 0x18a24a9cba112a5) (w 0x230a063c061018e 0x1b243dc453b8a76 0x14cc4614a6592a6 0x1c4c0ae86f68a67))) (q (q (w 0x27442aa855317da 0x21c44e415d949a 0x227669d8bb6810f 0x2ed2136c26d0a51) (w 0x266449247b98f72 0x6c611a81b0924b 0x255a11ac3770539 0xc546c0429d8bea)) (q (w 0x2a2e1858df492af 0xc4a548c66f18cd 0x144c08043138bd2 0x160e18685828203) (w 0x20522c6c0230b19 0x17bc00d4815804a 0x21a618688688037 0xc1a06fc9c101bd)))))) (q (q (q (q (q (w 0x841b343078b22 0x164618189ec86cf 0xd42003c50d000d 0x7dc5be435185ea) (w 0x36629080d883ef 0x333234ac5f50d29 0x325441349ed8daa 0x141618a8504904f)) (q (w 0x872000c0010f7d 0x1514035421d856e 0x111e22388c280d7 0x230a227c44f1185) (w 0x1134461443f887e 0x16062c088c2889b 0x230a2c2c5851185 0x4cc46144438886))) (q (q (w 0x4b609688c28267 0x230a093c1271185 0x112446145318a62 0x4ae09588c28893) (w 0x230a09ac1351185 0x14d446146118c22 0x14e629c88c28a6b 0x11422c7c5210b1d)) (q (w 0x148409d44518a42 0x5e29080168277 0x8b200ac5210029 0x134c104422d99ea) (w 0x13ae35c84ea8413 0x141201ac56b0069 0xae400045058bd6 0xace30082b28003)))) (q (q (q (w 0x1b82033c0670535 0x19c214dc1970c8a 0x73435780c5021e 0xa14153877904b6) (w 0x10f42008049098a 0x14860d58b24839b 0x220a370cbd51231 0x2ad448a41f783ee)) (q (w 0x1efe44988f28ef3 0x47242dc5af10b5 0x230e5da88938d92 0x26fa549c6c91769) (w 0x374c29a49bf8a26 0x14e253fcb4714fe 0x25aa3efc5330fbe 0x35c16f82e30616))) (q (q (w 0x3052554c3370672 0x1d240da4aab8cbe 0x159c26141b5867a 0x294e4da8a528987) (w 0xb7c16e80d70369 0x2b1609a80a89573 0x100a110c2670441 0x1d02109c2ab0426)) (q (w 0x16042da4267879a 0x100e0998338879b 0x1d0625e85810b71 0x2b2609985850a69) (w 0x2cda566c1930ce1 0x6ba24cc4310932 0x4d429a41af8e26 0x2b5e0d0833895ab))))) (q (q (q (q (w 0xbe616182f9010d 0x210465389df10c9 0x219626c8c8b0e26 0x165406d83931481) (w 0x2acc51b853a95cf 0xa7c67084270226 0x3c1c4805f0092 0x299417782af080e)) (q (w 0x345457388491b4a 0x44e460849f0b2a 0x167c0bd8be90a75 0x28dc4cc88d10ad6) (w 0x12414fc8c105de 0x345457388491b4a 0x1234460849f0b2a 0x24e44e842af8226))) (q (q (w 0x14ec4688ab30ad6 0x146445f8a371332 0x2b9c089848d055e 0x23044658da505de) (w 0x44e2ca8d15093e 0x36c0538a5d0a75 0x14e214fcda5053e 0x12414f8171146e)) (q (w 0x34540898079080e 0x21246d28595093e 0x2aec36641139182 0x26cc52081591076) (w 0x12ac5cf89d11396 0x14e20acc4a90ad6 0x5cc65c429f825a 0x1244a9819b13d6)))) (q (q (q (w 0xabe28a82ef1092 0x29c06d8c5d0a69 0x27ac0cd8cb902ea 0x254c17780490a2a) (w 0x1c3c1d944079092 0x66c157840711a2 0x19c2157c95305de 0xee416c8b99031e)) (q (w 0x1a141ca8a7d13ce 0xaac2fa82190366 0xea16cc2030092 0xaac03d84bb1912) (w 0xc45d43b98bea 0x6c5cc88cf066e 0x8640d98d730976 0x80c02482ab0bea))) (q (q (w 0x19bc00d42d985b2 0x17d415582810076 0x337c16c403b8406 0x6cc4518ce10056) (w 0x80c02482ab0432 0x369401d82ef0bea 0xae4a98849023a 0x36c1e88cc91559)) (q (w 0x1a740898b87085a 0x17bc02482ef1182 0x212401588c511a2 0x35f408e8da5055e) (w 0x32e403c8cbe8077 0x124177803b0a26 0x21242f7802b055e 0x2bd201dc11d1b4a))))))) (q (q (q (q (q (w 0xfd4108850b0a26 0x21241c989530076 0x231c08e8da5055e 0x10c428983828077) (w 0x382400784010f4a 0x232424f88c70bde 0xbbc514859d0b3e 0x35f446888490092)) (q (w 0x5ec01588cb118a 0x254c01d8195031e 0x4746d282af0726 0xee4ec88ce8057) (w 0x208a089c4470a65 0x275446241b38ac6 0x254c42482ab14d2 0x84608e8da505de))) (q (q (w 0x231a140c9e3118d 0xabe2b1853318aa 0xabc2cf849f0501 0x214c25287691886) (w 0x2b441ca8a510fc2 0x228c3e388cf05f6 0x21241558a69118a 0xac6d282ef12a6)) (q (w 0xcb41b94281823a 0x1bbc464820f02ca 0xe54329866d0de2 0x2b4424787530006) (w 0x29443f088a310a6 0x23143e388cf0a7e 0x254c42482ab14d2 0x83e08e8da505de)))) (q (q (q (w 0x1b6c46482cd1465 0xa04451861b15c2 0x212415587c7119e 0x4746d282ef12a6) (w 0x159c29f83788503 0x19b41078068855f 0xabc0c781950502 0x29a446287c7119e)) (q (w 0x369417788490556 0xe5408e88a305f6 0x83e6e2821112a6 0x3294108c97500cd) (w 0x15bc376868d1336 0x197433542818ae2 0x1a3c346862f0c5a 0x51c0ad83af050e))) (q (q (w 0xa0452689d102f6 0x1bca0adc4ab072a 0x35f4468817b8726 0x56e1b1815a855f) (w 0x254c17788c5055e 0xbec3f0884903e2 0x234401588bf1146 0x47410788cb1afa)) (q (w 0x12941ae86da855f 0x18ac033868f094e 0x26ec2c387850b92 0x254c1ca86f10cba) (w 0x214c3f0884903e2 0x228c01588bf119e 0x83c4658d7d11a2 0x1bcc6be88d10afe))))) (q (q (q (q (w 0x48216ccd7d11a2 0x1b9c30d868f093e 0xb6438c881f050e 0x232c6be88d11092) (w 0x254c157819b041e 0x1e6a090c11d1b4a 0x57c0b186b70142 0xd743a785d1091e)) (q (w 0x1c4c16782cd058a 0x1f8434784a70076 0x1a2a01dc8cf0c56 0x18ac429803b0dda) (w 0xebc38c8287119e 0x66c09083630766 0x232c6be88d1055e 0x36944a982ef041e))) (q (q (w 0xac45f811d1146 0xee2c085328057 0x4b429a4121889a 0x83e21f853282bf) (w 0x352157c44d0c25 0x49c29a42c588de 0x200c12386da859b 0x19744e685550aa6)) (q (w 0xb3e2558a110d1e 0x554060844f0a71 0xa52060c12d0852 0x8c469a42958cba) (w 0x96c10c4231801e 0xb6602485f519c2 0x17542e1824b0b19 0x28ec2cd432d8b9e)))) (q (q (w 0x111c03043738dde 0x101e3098d1706f3 0x6e00d80790771 0xaba1bcc3790c25) (w 0x197413a42af8cee 0x684097800e84eb 0x33d4309844d089e 0x1614299412f8ff2)) (w 0x18213ec27d001e 0x66c13e84470182 0x4fb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25390246369237135664635928),(1,8389091381),(2,9335110973667598205121),(3,1013427027637010588),(6,123709353992393),(7,13825851550),(8,905329640121639065),(9,8892402623947866644649),(10,734173611150237787),(11,878288799226093659),(13,596758434082211647316687134873),(14,14942425699690299621380),(15,2804229382568962916361),(19,13423149193),(20,68009198638809090744451225),(21,12215287865),(22,9335110964320407085237),(23,8892344070555641061536),(24,2877899257575834312722),(25,108314043252844),(26,572025878663045184),(27,9298240000219713241181),(28,70125556755953532657803417),(29,123708951314522),(30,1144030862040924180),(33,145138219417609),(34,145140366901257),(35,68725181661261),(37,11275534473),(38,13423018121),(39,126457663258823),(40,8892344059559182467225),(41,30694478234777786460753544253025833594314308223000),(44,1842014031989407748),(48,13691617436),(49,1076487315944407203),(50,77380144857966264375058601),(51,11216192389155744219176),(52,15704498268),(53,3680006817038777239257711377067613293386104853),(54,222656339492894),(55,1080956278068961333),(56,28412893058756672670122008),(57,72846082666530256543350977),(58,123160269275287),(62,106115422937242),(63,23576857594774246886965252),(64,534942657727371862119263550773166782775300),(65,628929761648980615731752640532),(66,2535581007549876554713031279714308),(67,98967321255976),(68,16980517099),(69,9298212947831596884025),(70,5192893617573409747063214486053039),(71,13020446739),(72,14499438098204355371012),(75,972894630990676130),(76,6308454419),(78,1008908583192756275),(79,8855491124145750286427),(81,64079857656638373778096279),(82,106663500800149),(83,12215083159),(84,873787398487720084),(87,210472778704242210344397905941),(91,562996688168656921),(94,14124710800984834217077121922566864900),(95,10182981046451145187346),(96,8670811975745275109466),(97,873797844385079445),(98,959373384130699413),(99,7527145386516227129506),(100,959373384130732181),(101,959373385405841557),(106,1080978823360118984),(107,116558635663509),(108,9298167936022699794505),(111,2877989338365145849879),(112,594282856382804851002612981913),(113,436900847008587801),(114,1144046261781397630),(116,89620802109591),(117,107214598766743),(118,100066162573463),(119,100066498166935),(123,807162598313352098548126261257),(125,2190737947072354134568794595860508),(126,2080894),(127,72846082607973014214877320),(128,7859218305039585222809),(131,1747458785141817348),(135,557138306830746684840423358600),(137,129207516110938),(138,68010047175525681025196168),(139,299615645683275229366602375172),(141,13355360278),(142,1491064),(144,129207717453914),(145,1139537712271237289),(147,87421711769690),(148,873801142919995547),(149,873787398689087578),(150,102814874558554),(151,71939794188746145781997658),(152,698093680531562549),(153,102815008776282),(154,873801142919979098),(155,130303403532450),(156,1157557611157397679),(157,878304192523100251),(159,1270046982769172501),(160,1067471873238196379),(161,1035879045948416041),(162,274750365541539848),(164,188186231035255650212670251012),(168,76170148956027783652507772),(172,524924964221175057589882847256),(173,32071357676149093053050202431814828036),(174,21104030014089764739089211191172726788),(175,122058341326938),(176,698225990808482368784529850389),(179,152462619176768968098183432978306431131652),(181,53880633597987),(182,9298113881829974696000),(183,9371810783389459792042),(187,122608902725799),(189,123157517164606),(190,2576175530366135190105704383217668),(191,3578961117264740810783),(192,8744797139563191902377),(193,9371810782839569104948),(195,10625612834976808796184),(196,10625756950164884652056),(197,752701396169895883961522225160),(206,119309159661721),(207,1008928922883293336),(208,113262651236539),(209,67706930308417389077921940),(211,7248076835),(214,4464440855001540378649),(215,14352138905328888275009),(216,1058457525413044379),(217,1080992568396136575),(218,128655411159194),(219,100067035119783),(222,1966192),(225,14497259589),(229,10773132750418941878306),(230,40047699464044946055917370423402373273),(234,94569275629730),(235,71032915225967506482290846),(236,161631296610338),(237,815247751231381667),(238,8670811988390464225443),(242,8892402627246200119465),(244,9371954898027779883176),(245,819750800968704165),(246,7084369478953727099028),(247,1135017065582338117),(251,76169706090039430430900260),(252,21104029944759379477345926459632746500),(257,8892235973167320187033),(258,117571651902203390482202628),(259,9372026982012378849406),(260,1135017063367745556),(262,1135006073419169829),(263,122059683897434),(264,314460346393373018201568641054),(265,596757225156387529087012618404),(266,65289853135151067010867236),(270,145655808398740798462218469552978154110980),(271,149742188193609084597207971991494041239556),(272,23576378033471526839533598),(274,819747498742341685),(275,1144019870952112191),(278,1071986469458370715),(279,8707678451092096893097),(280,8671010159420666831006),(282,7121285486749020430496),(284,1080992566852034632),(288,1342130966160039973),(289,1144019870683578431),(290,99517144998041),(296,131953275003048),(297,9372022455321060884650),(302,1135012671697371197),(304,2535494342074576246468695285792772),(305,571987942156083236),(306,274851403513696068247367155716),(307,128656552321223),(310,837768496938434617),(313,68727060832347),(314,1765480880501809182),(315,58034637992479510613082132),(316,97926607328967565196673060),(317,7600927858111322349730),(318,4787230566289936629959557268054106),(319,14228111443),(320,314470925711986939347576807464),(322,70126220906305177406480579),(325,905329640188846233),(329,34156139229631706133078057),(330,752705931449748067019622023208),(331,752701396206807393104721936416),(332,11216124835161333678124),(333,9445872508951267123353),(334,8892235967670164725913),(335,111063225049178),(338,1071986469458518211),(342,864788446912544936),(343,1062978720179544154),(344,1080994215583162542),(345,1135023667752558628),(346,1008921229322191048),(352,19949416080169152142262276),(354,1080994216724250824),(355,4612167956369712259076),(356,562999986904825860),(358,122056462278746),(359,2576175538829722826632521467625476),(360,69826572148783),(364,596758735206785338210514182297),(368,71335294236807156456661140),(372,131407411994782),(373,8892344075503913148573),(376,348489191487329975004652575651413496152220),(377,292766964684890131),(379,1080992561953177711),(380,92367097372725),(382,72544035579977146742013988),(387,139650527477919),(393,8892371093803075444872),(396,8523323606392395554974),(399,1144019870952112222),(400,864792845495992472),(401,833265998702641304),(402,864792845495894168),(405,37782953694571326295605252),(406,32643801340972504824741916),(407,123157382684724),(408,563000534781829141),(409,2287662005008608698387),(410,8389410861),(415,1013409983864447060),(417,9371810782835945480253),(421,1080987064260730976),(424,544997681681309741),(425,269896621263438503651999719428),(431,168800160858371721634560242906961337876484),(435,25692477869176789232009237),(439,1085491218744877209),(441,596758434118992509183833391196),(444,8781713157801966272602),(448,1139539911294492825),(449,1135030265628246109),(452,123160269275294),(453,9445818439365110915232),(454,1144019871287689398),(455,131957302050973),(457,15033876575),(459,12175328522440708546626),(460,572025878663045185),(461,54431530131476),(463,571992890830946335),(465,128658296373284),(466,126458870620255),(468,1053925883272265752),(469,7121271975399778410646),(474,8301994212053134778540),(477,12175729348854992699467),(480,4631060530),(481,5503475762),(485,1053941280126369860),(486,8302007725051912388698),(490,50033483948105),(491,210474591871678266194148884498),(493,68725181620297),(497,11953868503918762827842),(502,112163609419970),(503,113263121064130),(504,116561924366530),(505,8560068465856640999560),(509,1468216364308684866),(510,106115020202153),(513,104466155298906),(514,9372081019710080008285),(515,72846562344939210748952666),(516,1144052858850607199),(519,128658363621468),(520,831929559864841930209755471897),(521,7181197362),(524,128655075287076),(526,1139541563380555949),(527,864783497633407033),(528,1058448727910678691),(529,68725584339017),(530,126458870620222),(532,129205166956698),(535,8892389116447317893286),(542,8892344063958369771673),(543,113813212455002),(544,72846562344937564032196784),(545,112713566543962),(547,129206375243866),(548,113813078171738),(549,64080079044598203315298468),(550,129206509461594),(551,129206240960602),(552,927853687049044059),(555,1486240109874995269),(556,68726657867821),(559,490934695480336409),(563,8892389116999288594608),(566,8265096213708481208428),(570,123158187991104),(571,4058770143806306787407),(572,12147007509),(574,16980517097),(575,972894630990749858),(577,279807698323414913204411940892),(579,46733002711075),(581,114912388505794),(583,1747438439814627332),(584,13624737991),(586,9372008968162014355626),(588,72241878047170969931948168),(590,71939277558298949392384158),(592,20771155060631400099155115982893334532),(593,8634085149373720117373),(594,1769956437951479812),(598,12396644407632502292552),(599,8892389092256921264297),(600,69825095802939),(601,65289410719602951413031065),(609,314474552489432278483532677124),(611,1080987069898653896),(612,46734747664413),(613,270246767524782099),(614,1787965338231652356),(615,8634085149369223168093),(623,1787979085415464964),(624,1783467236833591300),(626,68726725189715),(627,1823999633479925764),(628,69826572542042),(629,3652874208093711826997),(639,423388948615307290),(641,54833230954618237788357117338695614482),(642,77380144848956313791013033),(644,5704826902),(647,1008922876978372701),(651,72846340934458636645220488),(652,123159866671304),(653,123159866671256),(654,119311240331416),(655,123159866572952),(656,53882176970787),(658,1805985234970443780),(659,224855362748446),(660,12483231802),(662,20605244905499224986651398806052306948),(664,122609170866266),(665,14899822682),(666,14899429466),(667,1144037464211669087),(668,13557252186),(669,122059347935322),(672,68726658080845),(685,8301940156211544694937),(690,1080987063052664900),(694,69825498677279),(699,6107160601),(704,123710025097306),(705,918834941445611673),(706,123710024704090),(707,213860246470686),(708,572019282264465499),(709,17946748349110790474213232848765394948),(710,22971509232241996432949276),(711,139653010939995),(712,4464440851152645595156),(713,1040424983753687203),(716,118761551470749),(720,1067471873238204571),(723,1139539913442238617),(724,596759038692803510105420464289),(725,11953976594708134690852),(727,954852741670437013),(731,217708537167902),(733,8892344075503443386521),(738,65970809076227259097121623831558127620),(740,215509513912350),(741,8892344059559786389657),(747,130306625151181),(748,29017208394613598349279262),(749,3615944689499939184691),(751,1751936541212688388),(752,15503884372),(753,8633918500243246432410),(755,569490804491656017881661161500),(758,15704498285),(760,382851601817575460),(761,1053945128685944986),(763,1144028117692047542),(764,131957033582792),(765,131957033582760),(766,128108541313192),(767,1008923427942727861),(769,14647160697073082892357),(772,5704769567),(776,873787398823305306),(783,9445818439364909588640),(784,113262651236535),(787,14315236411082597957636),(788,869294245428871316),(796,307042983687591149205452980228),(802,139104396091548),(804,138554573168874),(805,855785096552431639),(812,508966138701946927),(818,8707921675710759395486),(820,1144019870951415899),(822,132507192090782),(824,132507192058014),(825,918840439003775129),(826,1148547663124029610),(829,77379517465980482560008347),(830,77378853383192179748634782),(831,9298212978621948969053),(832,112161730027669),(833,139650191442011),(840,1035951073825628268),(841,16980517103),(842,596758131850810791253706711209),(843,1035930177400324161),(844,8265096218102433816648),(845,38386973855481130268442670),(846,14228570195),(847,1053968770870607997),(850,8892398102755314958496),(851,1080992568865447998),(852,1067482317927702682),(858,8892393616748611903657),(863,1144016572014116915),(864,4612194978516494032937),(865,13503588680687833325599),(869,17047535798),(871,130304477405357),(872,14462819371419339022382),(873,810731503931039785),(879,68725651284013),(880,1135023662652178502),(881,68725181472797),(885,1008911882130546798),(890,69826370871327),(891,172884213550852796534602243949049405440004),(892,237712598388891330329757057028),(893,101167217877161),(894,128658296373316),(895,126458064846870),(896,17114677347),(897,98959805005829),(898,8633941019887630368831),(899,17114833121),(900,1058448729051619482),(901,72846451614928575923609761),(904,1035911485299564597),(905,8523595823),(907,9371810749850529398843),(909,1144037462735388731),(910,314474553079696556497685430276),(912,1157564759124345056),(913,1157564759124345024),(914,1157564759124213952),(915,1157564758318907584),(916,314460346836157933512206548996),(917,10994759399378321236002),(918,1765480878152605755),(919,68010047216058077268836488),(920,1967604204936641326884544569311236),(921,16118613646843081443872544701680943108),(922,2251582701816766806388228986699829),(923,216060678782980),(924,4464494911942574907421),(926,3252489),(927,1751946989861617668),(928,9445818456958437687386),(929,14905230448926430347282),(930,14351828126715143798802),(931,1769961388371099652),(932,12550791322),(933,2804202359321729925138),(934,1080992568865972351),(935,309507981736482248683918966788),(936,3186987),(938,8892199942721839112352),(939,3252501),(940,1906771832616264286537480967405586),(941,3219749),(942,118780098043404113621958660),(943,3186971),(944,3219739),(945,314470623812568932016309551134),(947,12886401088),(949,62129789821008),(950,3318049),(952,3219755),(953,864793395117137981),(954,201765618565150),(956,1080992567657341012),(958,3219787),(959,3219805),(960,269893900516243570783747801092),(965,4686036006804161781764),(966,8855301948772010819692),(967,7822284280644410130516),(969,1751970081485447198),(972,77380144857966262831407275),(973,213861655527428),(974,193138595581488473835418402820),(975,3219781),(976,3252549),(978,16980467868),(980,3252551),(981,38388006751550968082898948),(982,3187019),(983,1085491219281576092),(988,126456723570745),(989,4685977456158769004574),(991,1080992566315163712),(992,2576175533993539838248096891240452),(993,117111478722713),(994,3187055),(997,70125999495830099249889416),(998,188186231035255650212670308356),(999,72846488553457669969150128),(1000,106115422937258),(1001,76775645045663053290750119),(1002,307038147393944822736010575876),(1003,117111613096084),(1005,14315105791298295660616),(1007,111063157874778),(1009,6308798531),(1011,77380144799411771362508952),(1013,9298240007917838893258),(1014,279798025736176287515788148740),(1016,106115020128409),(1018,76171182144862936817508547),(1020,1062978720179380399),(1022,9445818464107142906029),(1024,8855509141296394911912),(1025,188186230592479744849797677060),(1026,1035933479894753372),(1028,105563922063512),(1030,131957099831356),(1031,213860581916676),(1032,7248633924),(1033,2576175530366282628938758151700484),(1034,3136257265096450080786),(1035,68726054101069),(1036,8389304349),(1037,2576175537015485461410394757382148),(1038,1144042956669296708),(1040,2877980340513350729758),(1041,1080992565644222558),(1042,864793395251372126),(1043,14499627259835474739218),(1044,122607761555607),(1045,27808430166953311097602052),(1046,122609439637699),(1047,117269973809090646937665540),(1048,1085498367852232860),(1049,579387977797812130688010534940),(1050,8892402629444485013660),(1051,237712598388891333078536126468),(1052,9445602261084432310432),(1054,4464440855001540362265),(1055,5503361059),(1056,8523497503),(1057,23576488659887275137712132),(1058,819747501359702073),(1059,1058458074095050908),(1061,10182981076687983411221),(1062,7158160958848528326809),(1063,237712598388891330330898038788),(1064,106115020169379),(1065,8389042221),(1066,869295345141883040),(1067,1247538881176502276),(1068,2535600816100924412945732154368004),(1069,64079820763150776181948568),(1070,131406673731742),(1071,8301940162808614428822),(1072,138554573168797),(1073,14647012061241271402500),(1074,4685909895569235050562),(1075,15034212527),(1076,72846082571938719637774489),(1077,60452489771334103252508712),(1078,16980517020),(1083,65289410674559257953902740),(1088,445889352217042980),(1091,544964695325745172),(1097,1892472),(1102,1144019870549000249),(1108,8855491114255045263412),(1114,12080578612),(1121,120),(1126,105565331324985),(1136,1035951073825644566),(1141,864793395251372142),(1146,12885884992),(1150,100617461932185),(1155,13422755912),(1158,38387527208270343327563806),(1163,14228062292),(1166,77380144857965714686615757),(1167,563009333626347573),(1168,1751937640858533892),(1169,14462819362624118571073),(1170,1892478),(1171,1751954687181103108),(1175,6107603021),(1184,15704457322),(1187,16107110512),(1190,5192893617573557370556499038159016),(1191,8633886957998994792469),(1194,864791195288543289),(1195,7527140876318724554900),(1196,1080969476168458332),(1197,14315236392937032220676),(1198,8892344059559182409888),(1199,9445818456957498237081),(1200,8892344068356080853173),(1201,72544183153929737626181704),(1202,1008922878186094661),(1203,68726725025845),(1204,68727060570165),(1205,11476992165),(1206,77380144655275690619691168),(1207,139104127639708),(1208,486421748863377444),(1209,70730646760470012400336938),(1210,167680758104094),(1211,126456320917629),(1212,76171182144862936817533125),(1213,9298023806541174374463),(1214,59380205264963),(1215,9371900862525074284635),(1216,62129655398479),(1217,8892344059559383736473),(1218,130305752391836),(1219,68726859587658),(1220,97926570480519812097810498),(1221,1085496718316355754),(1222,62129789820970),(1223,1071985917487964323),(1224,4686036006803759128580),(1225,53881774612516),(1226,117110337872029),(1227,6107602949),(1228,255),(1230,102258339913733),(1231,972894631259185314),(1232,9445818439364506886304),(1233,69825498669118),(1234,140200686084250),(1235,14966317118),(1236,20771357840153132278112997885236969476),(1237,68725651284027),(1238,14499703851815465615364),(1239,696325),(1240,9371954912322638561405),(1241,8523751503),(1242,8523497551),(1243,8523620414),(1244,9445818439365110964393),(1245,8523472958),(1246,9371950397727291392174),(1247,117111747322009),(1248,5),(1249,14966317166),(1250,8523489359),(1251,69825498570784),(1252,117110136447129),(1253,1736709),(1254,8389533788),(1255,38386973859985279450308664),(1257,68725986926624),(1259,21104029974469940014281108444202385412),(1261,68727060570171),(1262,544971292596912173),(1263,7449755727),(1264,983045),(1266,131956831395949),(1268,8781713157804315213980),(1270,1053965472335110204),(1271,77380144830941916288123055),(1272,9445746397715736567965),(1273,16980517057),(1274,959378334483194011),(1275,8265006135114770251867),(1276,8855473086110156972126),(1277,59380205264969),(1278,76775608156678502949019830),(1279,68725651284021),(1280,8389484636),(1281,1153027619291398207),(1282,68726725288021),(1283,8634085138377798033499),(1284,62129588314185),(1285,544971292999589924),(1286,46733808017433),(1287,265743167897444377),(1288,508967238280945737),(1289,7584178244),(1290,8389484604),(1291,7181344845),(1292,2072685),(1293,1067481767097942170),(1294,100617462063273),(1295,5192893616666457118928561239498910),(1296,68726054035529),(1297,117110136406169),(1298,596756620472152828833902698649),(1299,8523726945),(1301,7248633892),(1302,6174711828),(1303,69826572542046),(1304,6577365042),(1305,8389484580),(1306,12818833502),(1308,6174711876),(1310,50583239802953),(1311,508965586127413289),(1312,6308929558),(1313,55617340003330373889319048),(1314,4077244706686494667585091468992662),(1315,270246767524913172),(1316,101167217778845),(1317,14227832837),(1319,3136198723250170396697),(1320,8389402701),(1321,14352138899831330062401),(1322,15905824860),(1323,6577430605),(1324,13221331042),(1325,68725181423645),(1326,6510305302),(1327,7584178212),(1328,69826370871355),(1329,7859177766596430332068),(1330,105565196853305),(1331,16040583295),(1333,1035933475801014325),(1334,7121298993149453263001),(1335,9445602257235134636142),(1336,68727060938832),(1337,68725987065885),(1338,116559507513384),(1339,508966136890007593),(1340,62128984006692),(1341,270248416993779748),(1343,8633990565534805172314),(1344,58829375496245),(1345,15705358435),(1346,102266796671027),(1347,4611978786491987329072),(1348,8633941019887496151101),(1349,8560113508450185797768),(1350,8523358239),(1351,562985691710423069),(1352,9445818463007362638025),(1353,1499256),(1354,72846562326919315621159088),(1355,959378883769442473),(1356,1080980467190964308),(1357,70730425426569326612176995),(1358,1736788),(1359,94015828377707),(1360,123156108107928),(1361,129205368479907),(1362,69826371133531),(1363,68726725288027),(1364,7822275273998669881496),(1365,69826169806927),(1367,1080992568462647392),(1368,70126220681077910527270934),(1370,1053958868621434964),(1371,129205368479919),(1372,8634031092433759412376),(1374,1080992568865448030),(1375,59379802611780),(1376,6308978758),(1377,8523571270),(1378,7158178962800133701722),(1379,562980743304069149),(1380,123707608784986),(1381,69825498406943),(1382,8892407130847639511201),(1383,68725584076829),(1384,68725986730013),(1385,1080969470866358308),(1386,999905782454829146),(1387,113262651203738),(1388,562980743303954461),(1389,129205368479917),(1390,1053968771675299925),(1391,130299712094256),(1392,132507057873052),(1393,14966808735),(1394,1035944470917161053),(1398,100617462030500),(1399,8892344059559786487977),(1400,1144028117624897718),(1401,69826572542014),(1404,139104328958109),(1408,423388398255448090),(1409,59380809244745),(1410,17114234932),(1412,53332018872397),(1413,563016477834649641),(1414,130304678666394),(1416,7859195713916340969522),(1419,50583239548948),(1420,7181320242),(1422,8892375605648435757214),(1423,1648379043718709279),(1424,69825498456123),(1430,508967238280781897),(1431,8855491107651666583633),(1432,10846937743311715508232),(1434,16980517089),(1436,69516112662215539636289564),(1437,69825297080351),(1438,69825297129531),(1440,126458870620270),(1441,10134478939),(1443,128657827389637),(1445,59378191736873),(1447,360328106927792153),(1449,16108019824),(1450,117110270763161),(1451,3136239257296285614109),(1452,382838407678042141),(1453,3578961116714783645727),(1454,1071986469458256035),(1455,8855491103255029473344),(1456,59379332751396),(1461,1144030867007455301),(1462,12550619199),(1463,138554371817629),(1464,3136315825087020687397),(1465,123157517164654),(1466,46734747705364),(1469,3578961118364252413977),(1470,16912449656),(1471,102266125508775),(1473,9372026982012914884704),(1474,7181082669),(1475,69825498619926),(1477,9372026982009962094644),(1480,68727060938797),(1481,414377900465627165),(1482,1486237360290619461),(1483,123159329726664),(1485,436900845263757333),(1486,6308806723),(1490,1468227909583437895),(1492,6308405267),(1493,9372026955621683495024),(1495,283757564930498568),(1496,8855392028460267176034),(1497,8389091373),(1498,1884280),(1499,17046683768),(1500,12282396724),(1501,1474612),(1502,4685972937716472815641),(1504,118761550872674),(1505,8523522127),(1508,15033884768),(1509,1080992565509857332),(1510,53332622811168),(1511,69825095802911),(1512,98966449619093),(1513,1835104),(1514,6308929606),(1515,13355434069),(1516,59379332751380),(1519,6308831299),(1522,13624737989),(1523,118761551651016),(1525,499930348118155272),(1526,68727060471853),(1527,68727060521005),(1528,8855301948772145037422),(1529,1080994218401947820),(1530,68725986779165),(1531,68727060832333),(1532,69826572173359),(1533,16913326204),(1535,59380205002793),(1536,68726657818665),(1537,563000536661114930),(1539,382851051658977300),(1540,1058448727709327517),(1542,76171182126824896995377226),(1544,16980385985),(1545,71939609532131683140452521),(1547,69826572460111),(1548,5704753181),(1549,382841706615603229),(1550,5704917069),(1551,128658296160306),(1552,69826572312638),(1553,4464494904794943995929),(1554,8781713157804248031390),(1556,68727060832341),(1557,68727060734029),(1558,8389304397),(1559,7315562573),(1561,6899654294052537065554),(1562,1013427027301310612),(1563,72846562344937564031951017),(1564,68724644552745),(1566,69824491937865),(1567,382836758209134611),(1570,8707921675158453280930),(1571,69826572197935),(1572,292768064398008357),(1573,68725584338964),(1574,68725584339004),(1576,106115154485396),(1578,596759038729724008855957414057),(1579,8523571262),(1580,1144046255204180077),(1581,72846488539946320928448670),(1582,8523571222),(1584,4899495972),(1585,7121298996997744017558),(1590,69825095778335),(1591,68725584134173),(1592,68725584175133),(1593,279256166205571091),(1594,6510305350),(1596,69826572542043),(1597,10403119255),(1598,8389140525),(1599,30789882634260),(1600,72846304040963891955007624),(1601,8892344065607301841080),(1602,490946789235949621),(1605,8523726939),(1606,837769048171569300),(1607,130305551278274),(1609,436900846606229533),(1610,884741),(1612,436900846605934617),(1615,9445818456959444754633),(1616,5503410211),(1617,1080992568865448033),(1618,69826572066863),(1619,12027849146543121170498),(1620,596756921522908011636685324451),(1621,954870333856481429),(1624,72846340961476385917362334),(1625,306275564543836180),(1626,118761551470745),(1627,571987942558785577),(1629,68727060783189),(1630,68726725238861),(1632,14646948997100780822546),(1634,72846340749790159054356616),(1635,62129655504975),(1637,68726725025851),(1640,562985691307679776),(1642,68725181521949),(1643,51682549948447),(1644,1013423178809458849),(1645,837759151493054619),(1646,101167217844387),(1647,130304208838818),(1649,4685981960860928057385),(1651,1144052852273807452),(1652,101167217483883),(1653,7158151941202839290006),(1654,69825498456095),(1656,117110941851801),(1657,101167217828003),(1658,1071986469458370723),(1659,8855491114250145751124),(1660,8633977015148269445156),(1661,69826572542026),(1662,878304192523108507),(1663,810737553594581141),(1664,572025878663094352),(1665,9372081013107104423958),(1666,8892344072204908503199),(1667,1085497268340842666),(1670,102815948365978),(1671,113262248312986),(1672,8855491107653075984456),(1673,113262248517802),(1675,1085498367852109997),(1676,837768498012176421),(1679,900812289283104805),(1680,7527086824326700425365),(1681,70126220762172394527023240),(1682,864788446912536744),(1684,15052975554246677725256),(1685,9372026982012110307454),(1688,864779649745617045),(1689,8892398120349648748704),(1692,1139539912838258841),(1694,8707921659766498492578),(1695,17047150718),(1696,1013427027838517396),(1700,106115020071065),(1701,1067454278904684692),(1703,1085494517682479270),(1705,1071985917353828522),(1708,69826572410959),(1709,864791192133902361),(1711,116560715472954),(1712,101167217746073),(1713,130304880107693),(1714,72846562344937562890952873),(1715,6789217065226944659604),(1716,123709353566356),(1718,8781690621113876734121),(1719,9297969753449839820898),(1722,1157548814259364036),(1723,139101845414044),(1724,72846340749793457857699976),(1726,2089142),(1732,72846303896839356083912840),(1734,959377234703098004),(1736,1040442578087477443),(1740,106115154485412),(1741,1008908579635978298),(1742,9371999900483042443326),(1743,123709353599129),(1745,7181205540),(1748,131955623329875),(1749,11073847364),(1750,1135039061720531028),(1752,7822257225510265978945),(1753,131957099831388),(1756,64382827035356422594650261),(1757,864793395251355761),(1761,76776087785534668523651198),(1763,1144046262451945540),(1765,138554573144173),(1766,1035933479894769727),(1767,76775644937549720843518036),(1770,1884286),(1771,837769598329659500),(1772,99517144965268),(1774,1067470223366881461),(1775,579413973687660292152866234429),(1776,106115020169380),(1777,544964694386090003),(1778,138552693194835),(1779,9371954898027645567102),(1781,1080992567657201732),(1782,1035933479894769758),(1784,1080992568865448047),(1785,1053947878404235356),(1787,123709353795737),(1795,70126220865768382243831944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2450026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15341b085250f2d 0x11340d043618aa2 0x14cc0b882308773 0xabc2238d3d0a72) (w 0x153c19884ee8463 0x113c309433189a2 0x123662a8612884f 0x4b421388350269)) (q (w 0x684201800e8953 0xce2201c2af0ff2 0x111c30b44ab845a 0x166e66e80ca8a9b) (w 0x182c303865f0871 0x263c02e84508873 0x16e2228c019106a 0x20d44c78c090926))) (q (q (w 0x113429944bd897a 0x157c29287bc8c0f 0x185e4fa87a48abf 0x4b414f849315ad) (w 0x261419d44938f4a 0xf9c6c8466b8a72 0x1b3642088208d1b 0x24aa373c64d0dd1)) (q (w 0xea443f45658aca 0x168c23485328753 0x35d2387c4fd0a02 0x2f4429c853508d2) (w 0x59466b44698e1e 0x1c6635f8b188e1f 0x32a3a9c22702f5 0x17e410c47978886)))) (q (q (q (w 0x1c9c3724219809a 0x1f1e06986448f7b 0x228240fc3eb1b19 0x13f241ac8f905fe) (w 0x1914393483b8a3e 0x672424c6e90dca 0x323c00c824503aa 0x6760688cb50a02)) (q (w 0xb8c16f81cf0649 0x315a43fc7a501a6 0x267c030493986c6 0x263e54f833692a7) (w 0x2bb2294ca610a51 0x34440f499b839e 0x20ec323819c903f 0x1b94393864501a6))) (q (q (w 0x15d4411419d8dd2 0x191e57988c88c8b 0x14cc4c282431196 0x234441185630c8a) (w 0x6743748b3515f2 0xee224803a833b 0x95429985a30b41 0x286c01d8d131aee)) (q (w 0x2cd457c86e50032 0x1b243a644498dd2 0x35d42998985066e 0x2be43728449191e) (w 0x1c12224c6e9166a 0x2a0c6f886a70c0a 0x33f2302c4350d92 0x1814299853902e2))))) (q (q (q (q (w 0x336c03c84528c0b 0x1f7c065853508d6 0x181464785011aea 0x2be430d86e50892) (w 0x322a224c6e9166a 0x2cd436484539be2 0x1c1463c88de8c0b 0x1d362ba8c57167a)) (q (w 0x11260ce86050891 0x18164788c7911e5 0x11260ce84491a7d 0x112441d87c70e4d) (w 0x1ba4372819d16aa 0x11263a68604833b 0x26041e986590f39 0x371c30e8b191942))) (q (q (w 0x15dc26c894b128a 0x221448588f911ca 0x17fa302c4491382 0x1c1c30d870114b2) (w 0x17920cec19d0dd2 0x7b40ff820b13fa 0x1a0a105cddd05c6 0x1dc11b8d530ca6)) (q (w 0x82c36547018276 0xf240aa85330e02 0x35042d885a317ca 0x17443f84fd0a02) (w 0x37dc3d280d300b6 0x1ba4372863b0e4e 0x1b2417e420b833a 0xb8c16f81bb0616)))) (q (q (q (w 0x1b943938df70416 0x1ba431d87a501a6 0x7b20cec999033a 0x231a0f6c2e303a6) (w 0xc1c0b7807b0632 0x1c0e882290417 0x674286847f01a6 0x5425c83cc85fb)) (q (w 0x34341838d131012 0x34c17e80070452 0xbf60ce850d08fe 0xf363ef8a7f09f1) (w 0x74412a8593118d 0x11fc0e88a630dd2 0x34c003819d0a1a 0x116c3ed4593833a))) (q (q (w 0x260451f8a770b0e 0x228430e857709b2 0x25146e388851296 0x2cd44cd844911f2) (w 0x11fc17e83cd0b26 0x67420585950a1a 0x5217ec0d31092 0x561148d0d060e)) (q (w 0x14d2114c50d09f9 0x1ef22c9c539168e 0x179436542298452 0xb8c16f832503fe) (w 0x7fe27e8501082e 0xb8c0dd86c90745 0x1a4c23e861b03fe 0x67417e82290dd2)))))) (q (q (q (q (q (w 0x7fc3e1819c83ff 0xcc280419d9332 0x1e9406986e90c36 0xf3427e4033833a) (w 0x7fe62b894a833b 0x242c1fc85731581 0x315c44242299ab2 0x252c1b488de85fb)) (q (w 0xf3606e85028747 0x23621fcc563063d 0x232a20bc93306d2 0x90c46488d115e6) (w 0x90e234864d04aa 0x1ba2110c2211319 0x90e01986e50486 0x11a629a85931ae9))) (q (q (w 0x2f9423ecd750a69 0x14ca281c29f025a 0x20942b185350c2e 0x1b943d2850311a2) (w 0x2f443eb42438486 0x191446845738a66 0x315a326c2430c77 0x1c065e8869396da)) (q (w 0x9d4580877f0ac1 0x322c2ba88410a56 0x16c40aa811909b2 0x138c38088cb09fa) (w 0x315c113813d0b2a 0x1b543d286e511a2 0x90e019864d0486 0x2282295c22718ad)))) (q (q (q (w 0x2cd412142938526 0x13f45e885928487 0xcc31d856189f2 0xc7a31dc2430a1a) (w 0x158c2c2800f0e92 0x2f4429c8535089a 0x90c286803309fa 0x16c04b431f8c76)) (q (w 0x25e5e887a50852 0x90c286852b09fa 0x2344019831f0c76 0x1b9c58686e88487) (w 0x90e59a8242863f 0x13e45f281b30a65 0x81c12185110c8a 0x14ca103c2430a22))) (q (q (w 0x169c121452b97ce 0x312103cb35040e 0x1ba412d82550416 0x26fc27c86e707ce) (w 0x81c12185111ad2 0x18ee224819c8417 0x169c12185110416 0x16f2105c8d10486)) (q (w 0x82c38a84c50536 0x35f41218511040e 0x350400b803a840f 0xcf4689830717a2) (w 0x178a00bc06104aa 0x11c42808bd119fe 0x81c019801700be 0x31e44594017871e))))) (q (q (q (q (w 0xea201dc8b91162 0x277c1fb883f01be 0x2b0c26c87131a22 0x371c2ba8c8b18ba) (w 0x5e00b86e88417 0x1b942d1857308d1 0x5e00b86050066 0x158401d81c30415)) (q (w 0x1e9200bc033002e 0x242a01dc6e50a06 0x86462b88f90526 0xbf40ff82e705f6) (w 0xce41588cdf06c6 0x1b2445787090852 0x8cc24e41c38c36 0x299c19b420b8c1a))) (q (q (w 0x168c24e42199aa6 0x168430682330b5a 0x2f941e4893d0432 0x2f4409285011a82) (w 0x190c4b786410386 0x1b24019803b0dca 0x5e201dc017040e 0xec3744125870e)) (q (w 0x14cc2d184fc8077 0x185c23e41c38fbe 0x86637281c317ca 0x1b24121c5751bd9) (w 0x23e444e80828527 0x81c14980839172 0x5c01d82190066 0x1a2c25387ec8537)))) (q (q (q (w 0x252c48582290d12 0x354c3298c8b11f2 0x4ec03b8157046e 0x35042d8801902aa) (w 0xa6c055850109fa 0x4f402d861b192a 0x1b943d286e900ba 0x5e00b803b0432)) (q (w 0xee37481411a25 0x2f9429585390b02 0x5c28884f9040e 0x34e4229893c80b7) (w 0x1444103805b0d92 0x11246e3405b802e 0x2f9402d87df0f4a 0x35a427c80cf07a2))) (q (q (w 0x81a00bc0170a22 0xc7a00bc0171526 0x13e41f5809717a2 0x10c452185fa80b7) (w 0x16d413381050206 0x96425c85810a66 0x1b9c01d801504b6 0x33c06286c9063e)) (q (w 0x13f4374805b1a72 0x143427c83e707d6 0x1b242b18dec802b 0xcc5e882070a6a) (w 0xee103829309fa 0x54055863b0105 0x143427e82070066 0xec06787a5002e))))))) (q (q (q (q (q (q (w 0x143427e80ab0106 0xcc1038017002a 0x15d40c14015966a 0x81c3638014802f) (w 0x147a01dc7bd002b 0x164c28084f9019e 0x77c2f2405b825a 0x2122041c5eb00ef)) (q (w 0xcc380801500b6 0x16c067884880b7 0x2864408405b802a 0x1b2437e40979192) (w 0x25c37483d10c36 0x3f402d850107a2 0x12a4099866c80b7 0x3162238539012f))) (q (q (w 0x16e01d808900b5 0x37b4081c6c91049 0x33e067886c8277 0x1c6c54d8d190ba5) (w 0x37b4412849703ca 0x5c42b1838910ba 0xf445f285930a66 0xec01980cf0a02)) (q (w 0x5402d819d0a3e 0xee044803a819f 0x188c2b18b9b0439 0x282c2e785330382) (w 0x104c1e88be509ba 0x5fc58886bd05aa 0x251449983410b7e 0x23e444e86bf11ca)))) (q (q (q (w 0x33c45c8bb71016 0x16c00a80330076 0x90c2ba81028077 0x37a067c05b0076) (w 0x23b20a0cbdf107e 0x1b2446d4171882e 0x33c334893282ff 0xee00a805b0076)) (q (w 0x16e2ce8bcd0abd 0x2122067cbe50fbd 0x60e2b18535025a 0x28d4424812d0671) (w 0x1d620c1c0150306 0x329c0cec009078a 0x1c3c4da85b70f52 0x9bc37684d91586))) (q (q (w 0x322c5e9832703cb 0x5401d840b18ae 0x4c20c1c0fd0306 0x11d46cd853506d2) (w 0xcc09d8563065e 0x113c3464131802a 0x4c60c181308277 0x277c0cec19d10c9)) (q (w 0x1bb459e8c7509b2 0x1ea45d2420784de 0x13644ef86bd0b6e 0x234c15b837118ea) (w 0x322c0b8826f040e 0x102c098801718ae 0xcc00a81830076 0xd942b48974802f))))) (q (q (q (q (w 0x2dec507805b052e 0x13f42898885030a 0xd0440584e30daa 0x7c4499866916b6) (w 0x277407286851bce 0x5416a80ab176e 0x22e447288f90682 0x5c01986bf113a)) (q (w 0x564cc803b0306 0x218a00bc0ab110d 0x42c28e40338572 0x32ac2d78ad48077) (w 0x354244853280b7 0x16c08285b508de 0x6cc57c86e9002a 0x191416e82e30076))) (q (q (w 0x173c2e88b6b0376 0xee00a86e90c36 0xee01d85bf1191 0x16e2d780d71435) (w 0x2452098c6c90075 0x245a0b8c91318f2 0x250448389471412 0x331c0b282208307)) (q (w 0x5965178af30caa 0x59448189fb1225 0x17440e481c11762 0x81e1a987d48367) (w 0x9346f584d108ca 0x1de44c983df0046 0x8660d987bf0472 0x24fc489873906bd)))) (q (q (q (w 0x16fc38188f11206 0x22a453282190d72 0x264c1658b748433 0x6ce0d986bd0472) (w 0x248c4ee8b570949 0x24bc2ba8bc311e2 0x134c0d986b90b7e 0x34ac10c8171132e)) (q (w 0x5c60c188a914ca 0x60e2e889930471 0x2be401d830d00b5 0x6ec16e82e30dd2) (w 0x4c454189110306 0x165400a86d502e2 0x7040b2403b864e 0x22ac2df85d10392))) (q (q (w 0x13243ea4131956a 0x1ffc2248da91bd6 0x285c3128171922a 0x24541ef85bf1762) (w 0x5436a894b120a 0x1e3a0d9c03b0b2a 0x34ac4b186551412 0x6ce01d80150366)) (q (w 0x86635c83330e6d 0x8765b089fb0482 0x17242c381070f06 0x2a3426484f100da) (w 0xf7c4dd8c4709a2 0x1c1447887fb00db 0x240c49f88dd1226 0x5401d81b3128a)))))) (q (q (q (q (q (w 0x6ce3ba86628077 0x18456a812d0851 0x8862998447089e 0x3c1198385066d) (w 0x107411085850b02 0x9064b783788473 0x882121c73713f5 0x194c62b841d134e)) (q (w 0x272c03688ba849b 0x54300824d117e 0x93662b823880db 0x31242538a770395) (w 0x27ec5b0855d0b86 0x1dfc3ad8a3d06be 0x13c410c85ce84b3 0x20402b83e10446))) (q (q (w 0x41c12c88d51942 0x272c2688c571836 0x240202bc7710b0e 0x315c2ae40818d92) (w 0x2f6455f87370162 0x1a1c2538c9513f6 0x10c04083df082a 0x93402b82ff0602)) (q (w 0x9d42db877f0e7a 0x194c30085950daa 0x1b400a865d0cb6 0x6f400a8a9d151a) (w 0x1fb434740438076 0x1b60838057895a 0x20600781330a69 0x882058c6790cee)))) (q (q (q (w 0x1bc210cc0b1083a 0x41c12140438086 0xf7c5ba84c91752 0x22fc3f0869d0447) (w 0x4a41dd852e8487 0x18044b783390232 0x14bc09f8b74849b 0xf541268613086a)) (q (w 0x2902126c4d31546 0x9664978071079a 0xd8c3008239049a 0x23546af8222849b) (w 0x2a74121824d0fca 0x9d42c387610efa 0x88e329865b0dda 0x2a72121c585001d))) (q (q (w 0x41c241424d802a 0x26cc264858704cf 0x1fb4083868a8527 0x1bbc26485790b0e) (w 0xa6e2698997125e 0xf7c14d89c30441 0x1c2400742b195b6 0x22fc645823885ab)) (q (w 0x134414942398562 0x8643fb829387be 0xf7c14d86ef0ac6 0x19dc12180b08537) (w 0x1e92158c6790163 0xc1e55482fd91fa 0xa6c64582b11201 0xa4c46a42398472))))) (q (q (q (q (w 0x88c12682390fca 0xda41b68363002a 0x10c0de803b06d6 0x41c10e88d28087) (w 0x158c2c387710432 0x2104477865d04ea 0x2dd426486f10de6 0x180426889b318ae)) (q (w 0x23a41ef88f30fd2 0x86447741bd802a 0x87637785631916 0x196c32e86091041) (w 0xc9c479801511d2 0x242111c1bd043a 0x2f7c5208b751942 0x1bb413a809189a2))) (q (q (w 0x23cc00a88e90fd2 0x41c596423986e2 0x13242c3877f0aba 0x26cc51c8c8b0da2) (w 0x8e416883df09a2 0x6f411188d306e2 0x23cc3f485950daa 0x10c473801511d2)) (q (w 0x4b4687403b8076 0x86412085850b02 0x3f2021c2b1083a 0x2ed4449803b8076) (w 0x2dc44c9403b8076 0xf943e541bd8d7a 0x96c061868107fe 0x12416e8d23036a)))) (q (q (q (w 0x8662f7831b1bb2 0x191409a84711b21 0x6d40e7806117e6 0x86402d82e303da) (w 0x6d61c780150d92 0x191a036c7b300d9 0x1bc20f6cb530d92 0x338c444421996be)) (q (w 0xb7422588cb1192 0x7b41b1833712d6 0x5430d803b036a 0x7b61b1898e836b) (w 0x2d7c47888f30432 0x158c5eb41b5836a 0x29dc24f85b50856 0x4241e8831b1142))) (q (q (w 0x204402d81050216 0x297c0dd82e305ba 0x23e44a2891b1296 0xe3c30d803b036a) (w 0x176202dc6e9002a 0x1bd46108c1d051a 0x165448886890d16 0x263448941059be2)) (q (w 0x42e4c085d88213 0x115408484d10d12 0xcdc10d825500c2 0x4141b1836d06d6) (w 0x37c41c7861b0b2a 0x54477840b126e 0x16c49e805b0076 0x2cc413405b8dd2)))))))) (q (q (q (q (q (q (q (w 0x16dc2c385c50176 0x196c2438a8d04ea 0x2ee1a884d10cba 0x272c67b8b8b14ca) (w 0x4260988912820b 0x1bd41468c1d0215 0x424268868b0d12 0x2d4c2058105820a)) (q (w 0xae40e481648213 0x229c2688b1915a6 0x2d4c08488e911e2 0x16dc3048c1a8213) (w 0xf6415d8033102a 0x7240e086591632 0x16fc6e385d11302 0x252c13f88b9113a))) (q (q (w 0x202c47c89451236 0x42619388930212 0x24f449b810511dd 0xc9c2058109176a) (w 0x4262ba81ae820b 0x20ac1a9848f0faa 0x24fc3128623107e 0x20ca085c9af09a2)) (q (w 0xd4c5e18c47151a 0x134430e862f0c5a 0x1de43df810b135e 0x4144618bcb14ca) (w 0x1b5400a85950076 0x18744a5410b80b6 0x16c082810b128a 0x16e01d8595002a)))) (q (q (q (w 0x210a082c48702c9 0x2984085c3d90cc2 0x15f415e82bf0b9e 0x16fc37986bd0afe) (w 0x24546d488df0746 0x5447987ff127e 0x1eb422b413180b6 0x12b43d98cfb0892)) (q (w 0x284c344847b08b6 0x23aa0d7c6550dde 0x86632a81b58d92 0x864111c6c91191) (w 0x5c2098c05b0262 0xaf415f8a610216 0x1bcc35e857f0afa 0x16fc46f87ff09a2))) (q (q (w 0xe8c3128623127e 0x16c2ca86d5127e 0x4c400a87790f7e 0x42c30e82228217) (w 0xbdc294410b8262 0x18740d7413191ea 0x2fc4205859502e3 0x298446e42199be2)) (q (w 0x42c4778df10432 0x72a085c05b0076 0x72e3478a770522 0x72c256865708ed) (w 0xf64102876f0f66 0x2c6415e8dc7142e 0x239430e85bf14be 0x251448d894b04fe))))) (q (q (q (q (w 0xb0c085880b11f2 0xec2058595002a 0x2a0446f410b80b6 0x81649f8da91166) (w 0x5c6102840b02e1 0x1bcc2ba873514c1 0x23743828a650682 0x5c60b889131162)) (q (w 0x5c447887bf035d 0x4c6098840b040a 0x4c44a2827f0e31 0xec2ca80150216) (w 0xdac0ff405b80b6 0x24dc30080430366 0x3a085c9df151a 0x8843a48ae30b02))) (q (q (w 0x1ba43d28643025a 0x322c02189368263 0x16c00a8da90216 0xd8c18388c08217) (w 0x16c098801518ae 0x175423c84f282e3 0x325403683e10a86 0x196c5e7858709a6)) (q (w 0x186c4b7813d0cba 0xec20585950dd2 0x42c0b8805b0262 0x315c2ba825880db) (w 0x2f3c13a877d179e 0xc9c300840b0086 0x41a0b8c65d0cb6 0x2ec2c381af86a6)))) (q (q (q (w 0x22bc3dc84d1151a 0x197432d81710fee 0x16c01d806d049a 0x10c488406d8216) (w 0x1b402d80151916 0xd8c183868282e3 0x16c00a81310de2 0xcc457413180da)) (q (w 0xf6434485c70d7a 0x99c02a84c9095a 0x311c2c385b70f66 0x15637a84d11786) (w 0x7fe25f844708e5 0x272c645804300a9 0xec2058595002a 0x5c4036810b00b6))) (q (q (w 0x1b3462b40558262 0x23bc32d865d0086 0x23a447984d1064e 0x16c02a821d002a) (w 0x542f040439186 0x173c2e181ca80ab 0x15c1f08c1d0baa 0x15e2c387b3020e)) (q (w 0x1e92036c6c90055 0x165402a8057027a 0x197432d89cb0816 0x16c5a982750eb6) (w 0x42e54680150076 0x178426881af0175 0x161c08582c314ca 0x2a345a9865b0cba)))))) (q (q (q (q (q (w 0x15a085c0151396 0x1bb460d81070176 0x1d6c2be865d0b0e 0xf440ff413184ea) (w 0x4f4264858312de 0x15c44b887b118e 0xbd43dc82ff0602 0x197413a875b0262)) (q (w 0x37b42ba857d126e 0x272c2058595151a 0x42c00a891109a2 0xee021805b0076) (w 0x23bc02bc6c91179 0x6d434b403b8076 0x16c3b388ea80b7 0x3f446180430076))) (q (q (w 0x202429a403b966a 0x244a02dc5b90087 0x17ac4a6410b8b7e 0x5c625888d68263) (w 0x2e4a0d7c3df0821 0x123a0dac4d30a8e 0x20542ed41cb970a 0xbcc1eb41ff8576)) (q (w 0x294c24742058172 0x22b210cc56b0c4a 0x33ea10ec8b10b12 0x2312110ca13172a) (w 0x25f211cc6c90076 0x32cc3ee4241974a 0x93601280210046 0xe4a12cc03b0f79)))) (q (q (q (w 0xec494803b0d92 0x285c0e542678ad6 0xa3636488c48397 0x27ec0c2890d0b3d) (w 0x2c2404d82190062 0x1a745c382198d7a 0x1bbc3898ced0cbe 0x232464989af0b7e)) (q (w 0xa4612c8685002a 0xa4214dc1c50ba1 0x99c11c80550d92 0x3cc2cf4055917a) (w 0x244018875d121a 0x172441082bf057a 0x2e1c5ea86bd1612 0x3ce38984d11082))) (q (q (w 0x86202ac6c900a9 0x1c4c64988e109a2 0x1bbc32f87f719da 0x167c0c280308433) (w 0x33b435e890d0136 0x24a410c89348063 0x9643428a831222 0xec1338055002a)) (q (w 0x13fa00ac05511de 0x234201dc4ef027e 0xa6a02ac6c9002a 0x24f210cc5bf0c4a) (w 0x368a00ac01500aa 0xaec40a84f10596 0x16fc243873f0d7a 0xea02ac1cb170a))))) (q (q (q (q (w 0x22400a403b89a6 0x15b43b1401584b2 0x52044c56709a6 0xc9455c40159332) (w 0xd9c1cd82d68397 0x277441f85c10473 0x1af212cc6b9125e 0x96441f826783fe)) (q (w 0x304400a41b5836a 0xa46408893e84b3 0xd8c2998d6317e5 0xa6e5178af30ac6) (w 0x13c441780b30f35 0x6b613581ac8563 0x2cba043c6d3010d 0x26dc2b3828109d2))) (q (q (w 0x541ca8823118a 0x9ae46581f104b2 0x5413581230009 0x54249852a8503) (w 0x3ac0bc820a857b 0x2f940a984c70792 0x1e942eb8c8f0676 0x1ba42d084f909fa)) (q (w 0x163c3298363083a 0x147c15e8c8b18ae 0x33c27e40eb84b2 0x29720a9c4f9019f) (w 0x21bc45f84d90282 0x9bc37688c51146 0x54c6458c570452 0x96428f80eb1196)))) (q (q (q (w 0x50639b85ce81d7 0x3ae135828101d5 0xce40d8868d0251 0x1b2c55187a5066e) (w 0x54e0758c5706c6 0x57e249815f0f49 0x2e0a0a9c01502a6 0x102c6458c5703ca)) (q (w 0x23220bcc259064e 0x5e437488cb0536 0x21920a9c0eb02a6 0x1bb446284d90786) (w 0x9645428c8b18ae 0x54e0a980eb0816 0x48e00a8123118d 0x20a4054415382a6))) (q (q (w 0x5e609580c90a6a 0x2ac41fa8b9d01bd 0x5e40d281df00ee 0x194c3d2813b10de) (w 0x1c4c3798c170bde 0x232c46288c70dde 0x3ac12c839304b2 0xe4c411407782a6)) (q (w 0x1dc0a9c25901d7 0x57e0af801480ef 0x21bc45f80b917b1 0x286446081799146) (w 0x27ec46a420b80ee 0x48c105422991ae 0x9ae6038a4e8417 0xec377876104e9))))))) (q (q (q (q (q (q (w 0x14f42b3856d0112 0x181c040403b918a 0x2a7401d815e8103 0x180403b8259064e) (w 0x28343f18ca68077 0x2304451886f0d3a 0x305c2db87a90ad6 0x232c45d82d11596)) (q (w 0x82c205803b118a 0x41201dc07704b2 0x3aa03bc61d170a 0xee09182590076) (w 0x1c4c43785771041 0xc9c1ca8d590de6 0x2260af88cb002a 0xce456d80d70c51))) (q (q (w 0x15d40af4105802a 0x45c5ff40898112 0x228a08bcb170d72 0x7b2091c8c9044a) (w 0x30ca0f6caf30caa 0x2322105c4d30a7a 0x226465808903da 0x37406f87e30281)) (q (w 0x136452e81071942 0x37405040e381c6 0x1adc35c8ba90143 0x5542e781410232) (w 0xb7c28083ad07a2 0x1ba43d2861b01a6 0x540f486e50726 0xb442e4886f0fc2)))) (q (q (q (w 0x22445d8c171596 0xee12c88c50076 0x24465381070481 0xe4c5ea869d1932) (w 0x17243d4803b1182 0x2b2c60b85870b6e 0x22ec462886f05a2 0x232c12c80890fc2)) (q (w 0x297201dc25901d6 0x268c389882102c6 0x356446280898ace 0x57c00a8327072a) (w 0xe0400a40dd84b2 0x2266ac80888233 0x263451581a902c9 0x2e0c55788ad170a))) (q (q (w 0x56c0f241659256 0x7c40788aa51346 0x7960b2824d063a 0x240c2898d630b41) (w 0xd8c0ad838f0cd6 0x3c44db86e909d2 0x89600a831d03e2 0x2a7446480771145)) (q (w 0x9340b281e5044a 0xc9c01d82590056 0x2dd20f2c0dd002a 0x240c0c182258d6e) (w 0x6ec54e80ab14be 0xa2c3f88cf105be 0xec00a831d03ca 0x8944c9418381ba))))) (q (q (q (q (w 0x2ac52f89031226 0x1fc467882df0376 0x60c091828b062e 0x232c06e803b002a) (w 0x1e9408088be81bb 0x9340f8831d02b6 0x54078802b136e 0x37401d88c503d2)) (q (w 0x72453d412384b2 0x305c2438733068e 0x23045ac82d11596 0x231409188bb1146) (w 0x96406e802b049a 0x48e5ac805481bb 0xec08c80dd02a5 0x4a201dc8cb02a6))) (q (q (w 0x1e94280800507ce 0x1f41ba8aa30d92 0x2e0c4c640dd802a 0x2b7c37441199256) (w 0xebc6f88129850e 0x541ba830f0d92 0x37c450c897282a7 0xdd419b821b0d92)) (q (w 0x2a840a9803b002a 0x5403e8bd101ba 0x2f2206ec2590076 0x56e01d815384b2) (w 0x161c2b380e310f5 0x38e1688c171596 0x113c0c1c7df0a01 0x26405041c987ce)))) (q (q (q (w 0x173c0a086b7015a 0x2641e089888133 0x22bc15b8a0f020e 0x2d043cf824d0dda) (w 0x305c56585870e5a 0x102c0bf887b05a2 0xec00a86c9000a 0x9644db80dd09c6)) (q (w 0x1b2401d409982b6 0x2b638888ae8143 0x2bca04cc0990142 0xf0422d858b0652) (w 0x27417d85650ed6 0x2abc46c88ad0232 0x1fcc49588791706 0x2740508ca2813b))) (q (q (w 0x26612c80dd0132 0x2760af820b1539 0x2e4243874704d5 0x5fc396887b056e) (w 0x1b2437988af1222 0xd1c39840dd982e 0xadc5ac80b91846 0x2444457887b020f)) (q (w 0x3742b888db05a2 0x305c04e86c90fee 0x96401d80991792 0x27601d86c9015a) (w 0x229452780b9022d 0x34646e7888b10e2 0x126c08940ad810e 0x3c4b780610c26)))))) (q (q (q (q (q (w 0x48a06ec133025a 0x22b4487816505f6 0x44e3f9892b10f2 0x244c67b8aa50441) (w 0x22c410e8220822f 0x41c02a887c8233 0x1df4126811716b2 0x2b2c60b82d10b92)) (q (w 0x2a8409483ae80ab 0x54187837500fa 0x1543be8118820f 0x1a9c60b88db0e5a) (w 0x44c3648df1020e 0x96404c809d0076 0x88417d887c80ab 0x9b4396877d0232))) (q (q (w 0x41c60b86a700aa 0xec3648df1013e 0x96404c809d0226 0x2c5c53c836080ab) (w 0x221c52381c70d72 0x1b5403b894f1132 0x21c1268015072a 0x2e2c4c688b080ef)) (q (w 0x2a7419b821b00ee 0x1c6c12680ad06ea 0x2740898055010e 0x96404c803b002a) (w 0x8cc0d880dc80ab 0xdd403e8adb066e 0xe541938089002a 0x56c01d817f002a)))) (q (q (q (w 0x1408087a480ef 0x5403b871b0d92 0x22612c803b00aa 0x24442b5815900e1) (w 0xe541688acb182e 0x22403b86c901e2 0x15401d801502b6 0x37c4513815a80ab)) (q (w 0x15601d86c900aa 0x541ba802d0209 0x36640e786c911b6 0x1f4400a402d802a) (w 0x1dc05088da80ef 0x1546cc802d12d6 0x24a2016c03b002a 0x7242cd407784b2))) (q (q (w 0x329a002c015000a 0x2445ea84f1077a 0x14d42b1891109a2 0x1ea4071800501ae) (w 0x2b2c60b85b70b92 0x1b240a987f705a2 0x15462880ab0612 0xb419380150076)) (q (w 0x22606987a4800b 0x4dc05187d305d9 0x5d429a409192d6 0x24467982ed01d2) (w 0xd8c071808901ae 0x2b2c60b84250b92 0x1b2403b87f705a2 0x314412c802d000a))))) (q (q (q (q (w 0x5402a83091b32 0xbf401d40058076 0x24d2002c055000a 0x140dd86c914be) (w 0xec00a80551b32 0x140508936800b 0x1469f88d1000b 0x143421940059332)) (q (w 0x64c1bf83b6805b 0x1b24002811c8077 0x52002c005176a 0x1bba002c00513e6) (w 0x71c2f840158cbe 0x215c425405594ea 0x29ec16b83dd0692 0x71c2df82190ba6))) (q (q (w 0x3c0c983b280ef 0xaec40a40898342 0x24635e80b70572 0x21044da82630b0d) (w 0x214c02381c7091e 0x21c4e0805510d6 0x21e002815114b6 0x2665468bc31035)) (q (w 0xd54102409d98fa 0x28600288ce813f 0x1cfc27884eb0121 0x21bc048c0b918fe) (w 0xd740348557091e 0xac36d87e106b6 0x228c46080a10bda 0x2b636488a28147)))) (q (q (q (w 0x66417587410485 0x24743fe82a300c2 0x199c2f484c5152a 0x186c0bc40b78e3e) (w 0x312c05b808700ca 0x27a032c71f0cce 0x19452d88bd0d3a 0xac050886f0172)) (q (w 0x234405686c90146 0x47436488c10d92 0x24424740658d92 0x14cc2278ad4810f) (w 0x19636280648123 0x15a04fc00517f5 0x1b6a02bc6db06aa 0x7e445e40a3865a))) (q (q (w 0x222205ccc2d1786 0x210440940dd996e 0x214c02a80dd01c7 0x2e438f895f14b6) (w 0x1943f088d110a6 0x1b2404f80ad00da 0x123c40a892080ab 0x214c52d8c39187e)) (q (w 0x1782032c1c7090e 0x1bca02ac6c500aa 0x63453740b9975e 0x4c57086530cda) (w 0x37638f86b50556 0x24ea074c055115d 0x1cfc1334101800a 0x214c52d8817091e))))))))) (q (q (q (q (q (q (q (q (w 0x300c043887a820b 0x41435b86b9008e 0x1c444298a5b090e 0x3a402a81010fee) (w 0x1402a893a810f 0x7e400988ee820f 0x1246168bc30932 0x145426288970bea)) (q (w 0x1963fb885300ca 0x24f2082c4870209 0x5dc2e5406580ca 0xbe42dd843d0406) (w 0x194083411394ca 0x3a4043811300aa 0x6f43cd895a80cb 0x28f45ba85570166))) (q (q (w 0x240426883df14b6 0x194043c1010fee 0x25a032c05501d2 0x19204bc12d15c2) (w 0x292c16440659332 0xf8c0b540b38a8a 0x16424787a30bbe 0x2442074c4db09ba)) (q (w 0x7fa032c06500aa 0x121c35e885314b6 0xaac18e82d8820f 0x1540328bb48227) (w 0x2c1401a88b880ab 0xe64032c005116e 0x2c1445b88ad1172 0x2f0c0794117800a)))) (q (q (q (w 0x254420489310de6 0x26bc35d86b9020e 0xe5408b8685000a 0x11c11c40f380aa) (w 0x37c03841198b82 0x1af45e18841078e 0x340c3708713107e 0x24c44a884091bca)) (q (w 0x45c2058071800a 0x4ba08ec0f300aa 0x170c08c41238cce 0x214c51881198d6e) (w 0x15408b80f3023a 0x1aec08340f38d8a 0x464082411d8d72 0x214c08e8703020b))) (q (q (w 0x3cc094c1010233 0xc2079c055022e 0x102468187131786 0x2c24002893112a2) (w 0x102c34286b90d76 0x23dc03880051262 0x15407981170816 0x4740824031800a)) (q (w 0x45c0188853135e 0xc654e899900aa 0x29941ca80651159 0x1b24198892880cb) (w 0xc402a80650056 0xc401586c90202 0x46404f4031953a 0x4a4032cbbb00ab))))) (q (q (q (q (w 0x1b2404340719776 0x1c4018802b1772 0x44c00d4031953a 0xc4461401b8d92) (w 0x19603680648063 0x10ac25c8855001d 0x1bfc27883f507a2 0x21dc06d80ab09a2)) (q (w 0x66c259885f0092 0xbe417d887b0a2a 0x4a40328bbb0056 0x2eea038c0651776) (w 0x1960388065010e 0x37940da82071055 0x18b40028487100e 0x23dc4a483510b2a))) (q (q (w 0x14018806514ca 0x149c60e8d2880e3 0x2f0c54682930d12 0x1462388070176) (w 0x252447b859500e2 0x14018806514ca 0x1c600280ad12a2 0x2b40388a650231)) (q (w 0x24da038c99900ca 0x1c4457810114d6 0x14ba032c03100ca 0x221c21d80930af6) (w 0x1960328a9c80e3 0x22dc4568c291165 0x19402a8087800a 0x46404340558062)))) (q (q (q (w 0x178403680548127 0x2ee002893b00ab 0xbd4494803501f9 0x21c05d80931332) (w 0x2444018805500ca 0x13ac158405580aa 0x1b6452d84e5020e 0x22d44f08c2b0c56)) (q (w 0x2df40188947122e 0x29c2018c00500aa 0x1962e48275138a 0x1545da806d0061) (w 0x13142f486aa8063 0x30f413781b280ab 0x136462b8c8b1082 0x2a54151800e810f))) (q (q (w 0x341402586710626 0x24e2f4850d06de 0x174452b824b0df1 0x45400740bb829a) (w 0x66c288896d0e82 0x322a079c71f0622 0x41e04381058f26 0x3ea089c21b1a25)) (q (w 0x175434781fb081a 0x161a07dc24b051e 0x1f342478c47179e 0x1e2c139854901f6) (w 0x18ac36d814d1ab2 0x2b3400940fb939a 0x367c0304115805e 0x1240e6843307d6)))))) (q (q (q (q (q (w 0x45e28684c50bd6 0x4660a5814d05b5 0xb62f484c50059 0xcc29680770d79) (w 0xb44848c610082 0x174c0c583d1007e 0x139c27085bf0f12 0x144a484e30c72)) (q (w 0x220c288872e807f 0x1de00280ab016a 0x2d64d187130d35 0x42e1883d04f1) (w 0xa640fa81d90016 0x1dec08ec1c704c6 0x139c3c484e10f42 0x18dc56786350253))) (q (q (w 0x24c043888e8283 0x50444441519136 0xe54364824d0142 0x54e056803109c6) (w 0x1e243bd811d1119 0x2b3c27087a109ce 0x14ba0acc6370c6a 0x291c169813f0d76)) (q (w 0x1364297413f838e 0xa5c0c484cb023e 0x15e43778481027e 0x2f3c1b5853f0b92) (w 0x5641aa87ab13fe 0x123c3c487690ebe 0x2b3c12684e7094a 0x27c31a86370006)))) (q (q (q (w 0x2b401884e302a6 0x2ac2808030827f 0x175435c83d1110e 0x2b444f820d1ade) (w 0x4720a9c005027e 0x139c3c4877b12ce 0x152442984e10f42 0x47636c854b192a)) (q (w 0x47444a81511119 0x14fc64a8967058e 0x4fc0a984e30db2 0x58209fc0ad0062) (w 0x221c16984df0dae 0x318402080330002 0x1d942708b0b038e 0x30e44298acf0a4a))) (q (q (w 0x24cc3cd832a8003 0x242c02280931bc6 0x138c1ca818b0002 0x139c3c4848f038e) (w 0x202c56784a50e76 0x184c21a8c3910a6 0x25144a586670c36 0x144a888a11802)) (q (w 0xf4c286890a8003 0x14fc2e980331266 0x8544ff8c8505a6 0x71c00088f906aa) (w 0x202c61c8acf09c2 0x144a888a110a6 0x22140558c348003 0xf444998041110e))))) (q (q (q (q (w 0x2a9c2d5818b0d72 0x44b38bff0baa 0x139c27087890f42 0x71c56788531872) (w 0x4fc4a8880b1142 0x14056803109c6 0x41c3878c568003 0x199c61b404589b2)) (q (w 0x4fe2f5861b0bda 0x26d442087130365 0x54626c85751916 0x138c1268153858e) (w 0xdca0acc5950062 0x54c553853f0c36 0x9346458c570dda 0xaac2f5803109c6))) (q (q (w 0x27c056800116a6 0x56e16388f082a7 0x184a0afcd011189 0x127c0af4165972e) (w 0x186c36486670d56 0x56439289f7140e 0x2b40a98b530bd6 0x6002809f0002)) (q (w 0x24920a9c595058d 0x1040a240018002 0x3cc03b8883148e 0x1de00288cf000a) (w 0x20f4124845f007d 0x1407988ce807f 0xf7412384e081e7 0x69c5a58971099a)))) (q (q (q (w 0x7dc41e8de3007e 0x318403b80f31106 0xe5444f820d1212 0x141268093004e) (w 0x4bc37c8a54807f 0x71c61c866715b2 0xb1c447890311aa 0x5a03bc8530006)) (q (w 0x222c3648501150a 0x199c309812f17ca 0x5e018861b0bda 0x187c03e83230111) (w 0x66409687410182 0x222c3338d1700c2 0x11541ee8c390796 0x165403b86db109e))) (q (q (w 0x214c001824d0e3e 0xfc00180170db2 0x5e01884e30126 0xfe09787f90161) (w 0x186c36c81190df1 0x214c61c893f007e 0x2eac44d81c7058e 0x2b427189490ffe)) (q (w 0x1401880010b2a 0x5e00080ad002e 0x197c29686bb0d99 0x186c09789430c46) (w 0x194c4718807072a 0x26d40d94077800a 0x35bc35b85bf1082 0x1bbc38986f300ee))))))) (q (q (q (q (q (q (w 0x4056820d0812 0x1de00280170e36 0x222c4ce8a730251 0x199c09788d91b36) (w 0x138c30d85ed0c6a 0x22642983950062 0x15ac3d087e31311 0x534230884f09c2)) (q (w 0x2104137874e8163 0x1adc52889b7144e 0x2c45a585cf112a 0x93436d86d910a6) (w 0x203c420874e8183 0x289c4db826f0382 0x174449382d681e7 0x15ac5ef803301e6))) (q (q (w 0x214c427848f09c2 0x3ce36d86d9029a 0x4a65288c391129 0x3ca0acc0410ded) (w 0x224060824d0252 0x2b401884e300ee 0x1de00b871b0002 0x16aa044cd1f0b55)) (q (w 0x194c097861b02b2 0x62c2c3856f0dde 0x1f143c487a10d86 0x24fc24784e709c2) (w 0x214c0948ad104c6 0x226c49681c71802 0x1dc4a487ff1756 0x2b401884e3002e)))) (q (q (q (w 0x5e00283950002 0x1de30d81230bd9 0x21044da88210f75 0x23242b180808247) (w 0x78c09187131bae 0x11842ea81bb0426 0xb1c05d884f0d6e 0xc64a88530db6)) (q (w 0x16541ca84e30db2 0x1b2409f81150bd6 0x186208ac09f0062 0x4545a94123889e) (w 0x1b2403b88ba822b 0x4be08a828c80ef 0x1bcc3898baf0e9d 0x6c00f839310de))) (q (q (w 0x1b243f081f10816 0xc03b86db06ba 0x6c07988be8037 0x214c03b812f14a2) (w 0xc427187e10006 0x27c5a986c9022a 0x5e00b8001015a 0x1fe467a824315a9)) (q (w 0x6e33382af084e 0x15435781391a49 0x199c30a85e9098a 0x2b1c01086f8803f) (w 0x1b2454286dd04ee 0x18dc31a801b0ee6 0x1654271861b0bda 0x30e442740218062))))) (q (q (q (q (w 0x259c42986db111a 0x8403bc6d9192a 0x2b401884e3013e 0x9c415640218b2a) (w 0x45630a87fd0d5a 0x17a45cb87991299 0x199c30a8613022a 0x1bda08ac61b0bda)) (q (w 0x1f143cd86c31bc6 0x71c600826317fe 0xd6c64a888d091e 0x1b6c2a9855506aa) (w 0x27c08a80770db2 0x2b427180210e4a 0x1400b80310002 0xcc3e087e28043))) (q (q (w 0x98c37c84e10ba6 0x18d408c888105a6 0xd544b386dd0c6e 0x1ffc44d88f3038e) (w 0xc427180211292 0x1400b8001015a 0x10e02185b48043 0x13143648227134e)) (q (w 0x2c42097c1170a1a 0x2a144d3853317ca 0x1dcc09786c9044e 0x35d2097c031015a) (w 0x1b2419082170836 0x78c1508d6d13de 0x13140218581001e 0x19c42f581170a1a)))) (q (q (q (w 0x56a08bc0311592 0x17b436d87e106aa 0x4e62ca803109c6 0x12440078cb1156d) (w 0x6c570829f089a 0x2b2408b86c90272 0x6e2f580ad025e 0x2042081cd9b0205)) (q (w 0x259c3f488f10162 0x214c2f680690db6 0x32403a80a88163 0x101c1168cf50a6a) (w 0x2a609d86671522 0x2b8414f812d0d51 0xc08180b10152 0x15a054c4e30816))) (q (q (w 0x59435540578bda 0x231452880f28163 0x2c430d87e1117e 0x2a402b86c90cce) (w 0x17ac04f801b0e4a 0x4056803109c6 0x60028021002e 0x2d4a00bc2af0cc9)) (q (w 0xa52000c9250002 0x16ac538868f038e 0x1e243da87a1095a 0x152427384a509c2) (w 0x25a431589cd192a 0x6e5f68acf1ab2 0x315c38787131041 0x161a010c4d90aea)))))) (q (q (q (q (q (w 0x1adc35c879b00e2 0x71c5ff826318c2 0x8202bc7ad192a 0x1c600180219ab2) (w 0x1c2054c6311979 0x4056807192d2 0x67463a40c9813e 0x40e4d1856709b2)) (q (w 0x325442784610795 0x138c6e5880d00d2 0x145f686850062 0x11340d08d62822f) (w 0x194c01f87eb0ca2 0x117461c86891116 0x1dc36d884f08aa 0x1bc31589cd192a))) (q (q (w 0x142ca8bed0d0a 0x2b42718595022e 0x27c01880c90002 0x138c20580c0807f) (w 0x15c40ae406f8062 0xb3c508885904ea 0x12943d0806f0112 0x1b6c427835d09c2)) (q (w 0x18ac4e68129192a 0x32401884e312d2 0x2b4000809f17da 0xb1c111403f807e) (w 0x143428dcb192a 0x4056803109c6 0x375a037c595013e 0xc640eb877306fa)))) (q (q (q (w 0x1e6c0ab808f001e 0x1e14227844d0b0e 0xa1c03381bb0fd6 0x1754329865d0cb6) (w 0x11542308a710d1e 0x2ec1ae884f106e 0x273464a8bed0db6 0xc427189690c56)) (q (w 0x27c0008685015a 0x1bc2ca803f03e2 0x842037c0050192 0x1a3c4d988410cba) (w 0x2ec41b86b714e2 0x203c28340778c56 0x165c13a86f302c6 0x16ac347868b0382))) (q (q (w 0x123c3c487a100ce 0x294427384e1094a 0x7c4271840b00ee 0x1b6c1ae8bed12d2) (w 0x1b2445f40778c56 0x325403b828d059e 0x7c44b4862b139a 0x32404f803f00de)) (q (w 0x3f401880ad0002 0x1449d80018d8a 0x1be00088ae807f 0x2ffc3ec82c71131) (w 0x138c03785ed1506 0xfc00085950062 0x1604385800e80ef 0x1c7c5648c9f005e))))) (q (q (q (q (w 0x2260a0811c805f 0x221c047883d017d 0xcc67a84270532 0x138430d87870eae) (w 0x318456c80f3094a 0x2b24017866d1202 0x71c61c82630112 0xc271889711b6)) (q (w 0x1fdc1ca868510a6 0x225c0a189fe805f 0x4018802f11de 0x356402b801a805f) (w 0x30e408c86f9091e 0x225c31589cd038e 0x1fdc0178853126e 0xfc03b860100de))) (q (q (w 0xc427180010b2a 0x24d200dc001127a 0x1fdc457802f82a6 0xfc000803109c6) (w 0x374043890080af 0x15c00d86010d0a 0x19f2037c001127a 0x19b429a85a90b02)) (q (w 0x1bc46d8ac9012e 0xfc00088af0006 0x15c00d82ab0e3e 0x1be1a78c6e80af) (w 0x47c49184370a5d 0xaec01986ef163e 0xc2ba84d90d7a 0x12941aa8c85142a)))) (q (q (q (w 0x1d9400e87c909c2 0x259c31a8acf0a4a 0x23bc3fb868510a6 0x101a00ec001115e) (w 0x1be4564813d0cda 0x24d430d8635003a 0x214c4b389ff11b6 0xc42718003142a)) (q (w 0x23bc1aa87f70b2a 0x449e8001115e 0x24f200ec057007e 0x23a019c93700e2) (w 0x11343cd81a11546 0x19c3f58785089e 0x1154538868f0ca6 0xcc37c80bb106e))) (q (q (w 0x273447786db029a 0x24f449a89690c56 0x236c42981f1126e 0x16543fb82c70006) (w 0x74457800509c6 0x4018801b007e 0x21042f3401b9332 0x1b0c36b84a0803b)) (q (w 0x1c4c07480f31466 0x136435b84e70f92 0x123c40781c105a6 0x1aec539885314a2) (w 0x29444298713003a 0x1fdc49483a514e6 0xfe226853a8067 0xce202bc63d0189)))))))) (q (q (q (q (q (q (w 0xcc49e4067812e 0x138c342893b115e 0x1400d80010062 0x7435b80e88067) (w 0x9cc1d2871301e6 0x29444298ad10c56 0x22bc3fb893b126e 0x138c01980fd1252)) (q (w 0x1400d80010062 0x25c03e40019332 0x19c1dc85388037 0x18dc4d64033812e) (w 0x1c600288e280cf 0x192203bc005113d 0x143284089800a 0x2b6002864e811f))) (q (q (w 0x254205fc0051211 0x1449840c1800a 0x3260028918818b 0x1c8206ec0050e49) (w 0x144a140e9800a 0x45e002872281e7 0x1fd208cc0050fd5 0x145b7411d800a)) (q (w 0x4a6002897a823f 0x372a096c0051b85 0x1401b412f800a 0x4e60028408806f) (w 0x303209fc0050cfd 0x146d64141800a 0x54e00283828287 0x7ba0acc00504b9)))) (q (q (q (w 0x14104415b800a 0x58e002816c82bb 0x25e20b2c00519cd 0x14202416b800a) (w 0x22e002808a82db 0x21820bac0050565 0x1406c4177800a 0x36600088c2800b)) (q (w 0x184c0588b970261 0x2ada058c6670ff2 0x2b24090800f0342 0x25c09082d48263) (w 0x345c4f441799592 0x159c29f80b482ff 0x235c01a8070816b 0x14ec2268ad680e3))) (q (q (w 0x32f42474189812e 0x18841db418b8c4e 0x28920cec71f0e82 0x39c09241a7898a) (w 0x1c2400785850322 0x6460f18cc4824b 0x243a0d8c0450315 0x17d401c41b58a7e)) (q (w 0x2404043801a8073 0x1804342800311b6 0x17b4541891e8037 0x6e49e81010036) (w 0xc400d803910f5 0xbe417d8a650056 0x26645da88af01b2 0xe2200dc0d900da))))) (q (q (q (q (w 0x4741e78533092e 0x1f40998135089e 0x289c55e89f90ca6 0xc05a88db0ad6) (w 0xe5401889290202 0x1b1c457801b01fa 0xc01580008007 0xe62bf8b3a8007)) (q (w 0x3a00dc01b126d 0xba05acac90242 0x9f2017c4e30fee 0x48438482350b42) (w 0x14440cd802f016a 0xc44bb83270042 0x21ec177801b072a 0x401588af05f6))) (q (q (w 0x1b1c49e40038006 0x404000802b0006 0x3564054807e8007 0x17245fb84a48037) (w 0xd44604021982e 0xc0368000805f 0x1b642a2890e8007 0xe5c0354031954e)) (q (w 0x1b642308b4e80d7 0x20f2036c631094e 0x18cc14786db0496 0x2a62bf80b880ff) (w 0x17243788ca50359 0x1b405484a504ea 0x1642054c9b30082 0x51436e81470296)))) (q (q (q (w 0x10603f80410152 0x2ed203fc37118d9 0x36401586c90006 0xc53280008007) (w 0x311c0714001976a 0x2054ccd50007 0x606c802b0d92 0x14fc261402b8586)) (q (w 0x74c0e789528173 0x2b9440240d98002 0x19b435841459252 0xc2401d861b0bda) (w 0x51e00089610e3e 0x29841cf82650739 0x2a3c2ab8bb3167a 0x312a0a5c3451356))) (q (q (w 0x6b60158c4d0292 0x422387df05c1 0x26545708c83037b 0x409086210612) (w 0xbb454b8c448383 0x2b840d280db037a 0x121449b880f0a16 0x2ce41b18021003a)) (q (w 0x29444db8713091e 0x24a41d28a2717ea 0xe45d989950fee 0x41848ce9126a) (w 0x36642308daa803b 0x273431586db109e 0x742ca81c1126e 0xc246748bb3126a)))))) (w 0x7600084e30fee 0x1e2c06dcce902a1 0x7400087f70612 0x3b))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,180),(1,2576175538828874208846737028907012),(2,1008922873085780041),(3,1013427027637010588),(6,123709353992393),(7,13825851550),(8,905329640121639065),(9,8892402623947866644649),(10,69826169782351),(11,8707921675709484089434),(13,2576175538829095407634489146572804),(14,569516800492450388053565874235),(15,596758434229920725488645963944),(16,2576175538829316768563373661192196),(19,13423149193),(20,68009198638809090744451225),(21,53),(22,72846304040970489226100872),(23,7822239212212409081920),(24,1008922873153028187),(25,1085496715766095962),(26,572025878663045184),(27,1080987070099226717),(28,8523309087),(29,77379554359465331914047647),(30,1144030862040924180),(31,1058467972115546202),(32,2576175541247758825206778463199236),(33,68010268680583499725602906),(34,1751970081552425033),(35,68725181661261),(37,11275534473),(38,13423018121),(39,126457663258823),(40,8892344059559182467225),(41,30694478234777786460753544253025833594314308223000),(42,77380144857966264375320777),(43,1085496716571402330),(44,1842014031989407748),(45,77379554490082915851108442),(48,13691617436),(49,1076487315944407203),(50,14462819379668024934430),(51,1769983380348436484),(52,15704498268),(53,3680006817038777231828257420580012773830000661),(54,4612194967521377722393),(55,68725584125981),(56,7822257226609039245370),(57,72846082666530256543350977),(58,123160269275287),(59,11275305000),(62,106115422937242),(63,69825095753759),(64,1058467970773532762),(65,8892402627246200004771),(66,2535581007549876554713031279714308),(67,572018732441493577),(68,16108069098),(69,1053934681982869561),(70,5192893617573409747063214486053039),(71,131957301805228),(72,1058467970773434458),(73,72846304040970489226076328),(75,1085496715363180634),(76,38388006940714797420085252),(78,4686036003505224294404),(79,1892476),(80,1491068),(81,37782916701988041538207772),(82,106663500800149),(83,12215083159),(84,314474553079696558697111453700),(86,130307833036972),(87,210472778704242210344397905941),(88,5192893616969057549255435152261307),(89,954831846586884120),(90,1058469620040974426),(91,72846451641951273736478810),(92,38388006895682099614220292),(93,267424670710416444194231394308),(94,14124710800984834217077121922566864900),(95,13422788680),(96,17046683772),(97,873797844385079445),(98,15033401440),(99,7527145386516227129506),(100,14228095060),(101,959373385405841557),(103,7969952816527540961370),(106,1080978823360118984),(107,116558635663509),(108,972894628843135132),(109,6789217040485046943835),(110,141304291655872),(111,2877989338365145849879),(112,594282856382804851002612981913),(113,314474552046665359977875734532),(114,1144046261781397630),(116,141304291786976),(117,1080992568463245439),(118,100066162573463),(119,100066498166935),(121,15704490090),(123,807162598313352098548126261257),(125,2576175538829095578777873532919812),(126,2080894),(127,72846082607973014214877320),(128,1884284),(129,38386973850985227826446382),(130,1751970081216880670),(131,14352138908077465870366),(132,1751970081216880705),(133,128657088340052),(135,557138306830746684840423358600),(137,113262248517675),(138,633898146418151156090863067245),(139,141304291786944),(140,1080994768224878794),(141,13355360278),(142,8855509141298811019459),(143,15906717853),(144,129207717453914),(145,1071985917018062938),(146,581899828142382884207969116250),(147,87421711769690),(148,864793391560359999),(149,873787398689087578),(150,9372026982010768015486),(151,16108044397),(152,1058469620443734106),(153,102815008776282),(154,873801142919979098),(155,130303403532450),(156,139653010128991),(157,8671010163268890681434),(159,1053965472334954589),(160,8855491103258988888138),(161,131955623166036),(162,8486511196784043704445),(163,72846082535909922282905709),(164,188186231035255650212670251012),(165,314474552046588807581310320644),(168,69826505424987),(169,123159530881117),(172,105565600006205),(173,109959484973125),(174,109957270380564),(175,8264961069981438271568),(176,698225990808482368784529850389),(177,954868680360681536),(178,139646433329244),(179,152462619176768968098183432978306431131652),(181,8855509141298811044037),(182,1144037464882528349),(183,9371810783389459792042),(184,7822257226608636756033),(186,116561655193636),(187,16108069021),(188,8892389113148044927066),(189,123157517164606),(190,2576175530366135190105704383217668),(191,72846562344939212091383964),(192,8744797139563191902377),(193,959377784459182170),(195,10625612834976808796184),(196,8892389111499180171354),(197,117270416670572648195129348),(200,72846340961464289745772680),(206,596755108134178590792904605786),(207,1008928922883293336),(208,113262651236539),(209,67706930308417389077921940),(211,72846267147478493516079257),(214,309512516020030102829074317316),(215,831929559864882464256004792345),(216,2576175538527454451219117648347140),(217,4132570630348928827422),(218,8265096176868600275028),(219,100067035119783),(224,596758131629449857970675834970),(225,9482639880914413764698),(229,579420018538389541501541875864),(234,94569275629730),(235,71032915225967506482290846),(237,815247751231381667),(238,8670811988390464225443),(245,819750800968704165),(246,102812860948587),(263,122059683897434),(268,7181017129),(271,149742188193609084597207971991494041239556),(275,1144019870952112191),(276,7822320309440153927738),(278,1071986469458370715),(279,8707678451092096893097),(280,71335294367421991145013338),(289,1013432525530710106),(290,99517144998041),(296,131953275003048),(297,9372022455321060884650),(304,2535494342074576246468695285792772),(317,7600927858111322349730),(319,14228111443),(322,70126220906305177406480579),(325,905329640188846233),(328,1080992560946446404),(332,11216124835161333678124),(334,8892235967670164725913),(338,1071986469458518211),(343,1062978720179544154),(346,1008921229322191048),(352,19949416080169152142262276),(354,1080994216724250824),(356,562999986904825860),(358,122056462278746),(360,69826572148783),(372,131407411994782),(373,8892344075503913148573),(376,348489191487329975004652575651413496152220),(393,8892371093803075444872),(396,8523323606392395554974),(402,864792845495894168),(406,32643801340972504824741916),(410,8389410861),(415,1013409983864447060),(417,9371810782835945480253),(421,1080987064260730976),(452,123160269275294),(453,9445818439365110915232),(454,1144019871287689398),(457,15033876575),(460,572025878663045185),(465,9372026955617119248447),(469,7121271975399778410646),(474,8301994212053134778540),(480,4631060530),(493,68725181620297),(497,11953868503918762827842),(502,112163609419970),(503,113263121064130),(504,116561924366530),(505,8560068465856640999560),(508,1144036913785028790),(509,1468216364308684866),(510,106115020202153),(513,8707921675709886980186),(515,72846562344939210748952666),(519,128658363621468),(520,831929559864841930209755471897),(524,128655075287076),(527,864783497633407033),(528,1058448727910678691),(529,68725584339017),(531,1071986469458436186),(532,129205166956698),(535,8892389116447317893286),(540,6693509638619974900721425469423658),(542,8892344063958369771673),(543,113813212455002),(544,72846562344937564032196784),(545,112713566543962),(547,129206375243866),(550,129206509461594),(551,129206240960602),(552,72846562340419668203036763),(555,1486240109874995269),(556,68726657867821),(563,8892389116999288594608),(566,8265096213708481208428),(570,123158187991104),(575,972894630990749858),(581,114912388505794),(582,596759038729742038647629684905),(583,1747438439814627332),(584,13624737991),(586,9372008968162014355626),(593,8634085149373720117373),(594,1769956437951479812),(597,1071986469458395323),(598,12396644407632502292552),(599,8892389092256921264297),(606,633898146676455130863257477283),(615,8634085149369223168093),(624,1783467236833591300),(626,68726725189715),(627,1823999633479925764),(642,77380144848956313791013033),(644,5704826902),(647,1008922876978372701),(651,72846340934458636645220488),(652,123159866671304),(653,123159866671256),(654,119311240331416),(655,123159866572952),(656,53882176970787),(658,1805985234970443780),(661,999917878827876442),(664,122609170866266),(665,14899822682),(666,14899429466),(667,1144037464211669087),(668,13557252186),(669,122059347935322),(672,68726658080845),(678,1062978718434410586),(685,8301940156211544694937),(704,123710025097306),(706,123710024704090),(710,22971509232241996432949276),(716,118761551470749),(717,7859186774895196709013),(727,954852741670437013),(758,15704498285),(761,1053945128685944986),(763,1144028117692047542),(764,131957033582792),(766,128108541313192),(767,1008923427942727861),(769,14647160697073082892357),(771,129207516127322),(776,873787398823305306),(784,113262651236535),(788,869294245428871316),(805,855785096552431639),(822,132507192090782),(824,132507192058014),(825,918840439003775129),(826,1148547663124029610),(829,77379517465980482560008347),(840,1035951073825628268),(841,102814673002587),(842,596758131850810791253706711209),(844,8265096218102433816648),(847,1053968770870607997),(850,8892398102755314958496),(851,1080992568865447998),(858,8892393616748611903657),(864,4612194978516494032937),(869,17047535798),(871,130304477405357),(879,68725651284013),(881,68725181472797),(885,1008911882130546798),(892,237712598388891330329757057028),(893,101167217877161),(900,1058448729051619482),(905,8523595823),(907,9371810749850529398843),(910,314474553079696556497685430276),(916,314460346836157933512206548996),(917,10994759399378321236002),(927,1751946989861617668),(928,9445818456958437687386),(929,14905230448926430347282),(930,14351828126715143798802),(932,12550791322),(933,2804202359321729925138),(936,3186987),(937,9371954901326583218303),(938,8892199942721839112352),(950,3318049),(960,269893900516243570783747801092),(965,4686036006804161781764),(966,8855301948772010819692),(969,1751970081485447198),(971,64382863973879465500647514),(976,3252549),(980,3252551),(982,3187019),(983,1085491219281576092),(992,2576175533993539838248096891240452),(993,117111478722713),(998,188186231035255650212670308356),(999,72846488553457669969150128),(1000,106115422937258),(1007,111063157874778),(1011,77380144799411771362508952),(1020,1062978720179380399),(1024,8855509141296394911912),(1025,188186230592479744849797677060),(1028,105563922063512),(1030,131957099831356),(1032,7248633924),(1033,2576175530366282628938758151700484),(1036,8389304349),(1037,2576175537015485461410394757382148),(1038,1144042956669296708),(1039,959379434062127257),(1042,864793395251372126),(1046,122609439637699),(1048,1085498367852232860),(1050,9371810772940340797497),(1051,237712598388891333078536126468),(1052,9445602261084432310432),(1053,1008923427942367380),(1056,8523497503),(1058,819747501359702073),(1059,1058458074095050908),(1062,7158160958848528326809),(1063,237712598388891330330898038788),(1064,106115020169379),(1069,64079820763150776181948568),(1070,131406673731742),(1075,15034212527),(1076,72846082571938719637774489),(1121,120),(1126,105565331324985),(1141,864793395251372142),(1150,100617461932185),(1170,1892478),(1180,12818833499),(1194,864791195288543289),(1195,7527140876318724554900),(1196,1080969476168458332),(1198,8892344059559182409888),(1200,8892344068356080853173),(1201,72544183153929737626181704),(1202,1008922878186094661),(1205,11476992165),(1206,77380144655275690619691168),(1215,9371900862525074284635),(1217,8892344059559383736473),(1219,68726859587658),(1221,1085496718316355754),(1224,4686036006803759128580),(1226,117110337872029),(1227,6107602949),(1228,255),(1231,972894631259185314),(1232,9445818439364506886304),(1234,140200686084250),(1236,20771357840153132278112997885236969476),(1237,68725651284027),(1240,9371954912322638561405),(1241,8523751503),(1242,8523497551),(1244,9445818439365110964393),(1246,9371950397727291392174),(1248,5),(1250,8523489359),(1251,69825498570784),(1252,117110136447129),(1253,1736709),(1254,8389533788),(1255,38386973859985279450308664),(1257,68725986926624),(1259,21104029974469940014281108444202385412),(1261,68727060570171),(1266,131956831395949),(1270,1053965472335110204),(1272,9445746397715736567965),(1277,59380205264969),(1280,8389484636),(1281,1153027619291398207),(1282,68726725288021),(1288,508967238280945737),(1289,7584178244),(1291,7181344845),(1294,100617462063273),(1295,5192893616666457118928561239498910),(1296,68726054035529),(1297,117110136406169),(1302,6174711828),(1303,69826572542046),(1305,8389484580),(1312,6308929558),(1314,4077244706686494667585091468992662),(1316,101167217778845),(1320,8389402701),(1323,6577430605),(1324,13221331042),(1328,69826370871355),(1329,7859177766596430332068),(1331,16040583295),(1334,7121298993149453263001),(1336,68727060938832),(1345,15705358435),(1347,4611978786491987329072),(1348,8633941019887496151101),(1349,8560113508450185797768),(1350,8523358239),(1351,562985691710423069),(1354,72846562326919315621159088),(1355,959378883769442473),(1356,1080980467190964308),(1358,1736788),(1360,123156108107928),(1361,129205368479907),(1363,68726725288027),(1365,69826169806927),(1371,129205368479919),(1374,1080992568865448030),(1378,7158178962800133701722),(1380,123707608784986),(1381,69825498406943),(1382,8892407130847639511201),(1389,129205368479917),(1390,1053968771675299925),(1392,132507057873052),(1393,14966808735),(1399,8892344059559786487977),(1400,1144028117624897718),(1409,59380809244745),(1420,7181320242),(1422,8892375605648435757214),(1424,69825498456123),(1432,10846937743311715508232),(1436,69516112662215539636289564),(1441,10134478939),(1450,117110270763161),(1454,1071986469458256035),(1456,59379332751396),(1461,1144030867007455301),(1465,123157517164654),(1466,46734747705364),(1471,102266125508775),(1480,68727060938797),(1482,1486237360290619461),(1497,8389091373),(1502,4685972937716472815641),(1504,118761550872674),(1505,8523522127),(1511,69825095802911),(1516,59379332751380),(1522,13624737989),(1525,499930348118155272),(1527,68727060521005),(1530,68725986779165),(1532,69826572173359),(1537,563000536661114930),(1545,71939609532131683140452521),(1548,5704753181),(1551,128658296160306),(1554,8781713157804248031390),(1557,68727060734029),(1558,8389304397),(1559,7315562573),(1571,69826572197935),(1573,68725584338964),(1578,596759038729724008855957414057),(1579,8523571262),(1580,1144046255204180077),(1581,72846488539946320928448670),(1585,7121298996997744017558),(1592,68725584175133),(1593,279256166205571091),(1597,10403119255),(1598,8389140525),(1600,72846304040963891955007624),(1601,8892344065607301841080),(1605,8523726939),(1606,837769048171569300),(1607,130305551278274),(1610,884741),(1616,5503410211),(1620,596756921522908011636685324451),(1626,118761551470745),(1629,68727060783189),(1632,14646948997100780822546),(1637,68726725025851),(1640,562985691307679776),(1642,68725181521949),(1644,1013423178809458849),(1645,837759151493054619),(1652,101167217483883),(1653,7158151941202839290006),(1654,69825498456095),(1656,117110941851801),(1658,1071986469458370723),(1660,8633977015148269445156),(1662,878304192523108507),(1667,1085497268340842666),(1675,1085498367852109997),(1680,7527086824326700425365),(1681,70126220762172394527023240),(1685,9372026982012110307454),(1688,864779649745617045),(1689,8892398120349648748704),(1694,8707921659766498492578),(1696,1013427027838517396),(1700,106115020071065),(1701,1067454278904684692),(1703,1085494517682479270),(1705,1071985917353828522),(1709,864791192133902361),(1711,116560715472954),(1712,101167217746073),(1714,72846562344937562890952873),(1715,6789217065226944659604),(1724,72846340749793457857699976),(1732,72846303896839356083912840),(1740,106115154485412),(1742,9371999900483042443326),(1749,11073847364),(1752,7822257225510265978945),(1753,131957099831388),(1756,64382827035356422594650261),(1757,864793395251355761),(1766,1035933479894769727),(1770,1884286),(1772,99517144965268),(1774,1067470223366881461),(1775,579413973687660292152866234429),(1776,106115020169380),(1784,1080992568865448047),(1785,1053947878404235356),(1787,123709353795737),(1795,70126220865768382243831944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2450026 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac0c982f1001d 0x25842d985b900e6 0x24dc2b189350e3e 0x1bcc378825f0cc2) (w 0xe439480e30e3a 0x24a44da8bb30dc6 0x2444616803509a2 0x236c3fb893d003a)) (q (w 0x763658001072a 0x6f6000850d08fd 0x2a3a00ec01d0201 0x18d437c41c786d2) (w 0x273c5d98ccb18ae 0xd144d5814b038e 0x1fdc46d88ef1b9a 0x32a00ec93d003a))) (q (q (w 0xed46a0863f16ba 0x4299844f088e 0x7600e8100838f 0x14d205cc02b0171) (w 0x1e2c46541c981ae 0x1e5c28041cd8fc2 0x1d0431041d988e6 0xc2402e81991906)) (q (w 0x23220f2c0010e3e 0x7a6378872908b2 0x7be46287e10171 0x1e42c08cdb0a75) (w 0x7de40485b883eb 0xac0fcc3350f99 0x764cc801c83f7 0x7fe46b8b0311a9)))) (q (q (q (w 0x2372101cdf70001 0xb22102c00119d2 0xb2448a4207932e 0x1b2400e42098ffe) (w 0x3d459888888417 0x232428582990d2a 0x271c24287770f0e 0x1c4c0b384a50cbe)) (q (w 0x2ecc5b98a5117ea 0x102c46888c50726 0x22ec43783950d0a 0x74364828b1382) (w 0xbc46240f58002 0x3d4364816791a2 0x332a07ac01d072a 0x209423a820d822a))) (q (q (w 0x83447c4211803a 0x22ec06e801d0422 0x89c0bd8924841b 0x3d607a820b003a) (w 0xa1c4128a8708e9 0x128c33386ad124a 0x22ec11380dd003a 0x3d20bdc46d0c36)) (q (w 0x60435a40f59332 0x2302049c0010126 0x186c36c82118a8a 0x24c33380b700aa) (w 0x2b344ae40558e3e 0x1f32009c0010026 0x30b44d440b7838a 0xac46b88dd1116))))) (q (q (q (q (w 0x64c2c287e68427 0x11c470341938e3e 0xa8c1548061001e 0x19c462d8a95023e) (w 0x41448d42158bd2 0x15142a48913091e 0xd3410a81570326 0x534009804b0426)) (q (w 0xe542f680690db6 0xa2c04980551382 0x400e80f50416 0x246a02ac01d0d8a) (w 0x55e0b1854502e2 0x276469809d11ad 0x204c3898661043d 0xd34474803909a2))) (q (q (w 0x5344e5809d1996 0x8ac1da409d8db6 0x77c0e7800d0372 0xa140b8c1bd0002) (w 0x84e26285e90a1a 0x6e415382550881 0x36400381df0ce2 0x10c2cc81bd0b0a)) (q (w 0x13142f4850d1bee 0x359400740438002 0x1c5c47241b98ce2 0xfca10bc5ed11d6) (w 0x3427c83b50836 0xa140de81df0106 0x426285e90a1a 0x82c10982170ca6)))) (q (q (q (w 0x84e00e80f500aa 0x14342cc8ae1003d 0x95c53142178002 0x143414283b48437) (w 0x86c00084c50bd2 0x1774357421b8002 0xb428b83eb0436 0x13142f482030096)) (q (w 0x3d402a820b0426 0x207c030421b803a 0x96c511421d8002 0x2b210ec001043a) (w 0xc9401683eb0d9e 0x86c08f821d0096 0x3d400e8213042e 0xb6000820b00aa))) (q (q (w 0x6e422382cd00c1 0xa9c33382af0c26 0x20942b181510f9e 0x17a43428601124a) (w 0x15407a84c5003a 0x30c087411f8416 0x348c18983ff0372 0x145418d8049087a)) (q (w 0x43e00084c50bd2 0xb4105809d11a1 0x15146d841b980aa 0x2a246f981b902c6) (w 0x15408f85ed0db6 0x56436d411f805a 0x186c02a81598416 0x11c4056411f823e)))))) (q (q (q (q (q (w 0xc6c0248d790866 0x6e600084c50a2a 0x2a2436c809d0685 0x55c36c409d8db6) (w 0x55c2f6809c82af 0x47c00f802d0bda 0xb600e80f500aa 0x2762b181c905bd)) (q (w 0x154016861b02b1 0x8c2016c01d0d8a 0x84462405580be 0x27045f782d10072) (w 0x1b6436d814d1176 0x8607e88cb0c56 0x8ac0e880630c29 0x8428683b508fe))) (q (q (w 0x74016813b00aa 0x31a031c0010416 0x1c7446040f583a6 0x47e01c88cb1366) (w 0x82c0abc8bb11a2 0x18c0acc02d1382 0x23440e688ba80c7 0x82c0e8c02d039b)) (q (w 0x2322031c06303a7 0x13e41e882911426 0xb410580210a1a 0x55a031c0630bda) (w 0x18c0ac42139382 0x7cc06f80f880c7 0xb4405d85d50b82 0x26cc43788890d1e)))) (q (q (q (w 0x325436c88bb1196 0x20dc46880df8db6 0x69411f80ab07a2 0x1c6a0814d09f2) (w 0x1b6c2ca850d037a 0xa2c010800d192a 0x22409d86d90d92 0x74271818102ee)) (q (w 0x4031861b005a 0x1b1410581d102b2 0x5444a5400d803a 0x18ac01b40638c56) (w 0xb40b88020806f 0x22600e813b0416 0xb7c2238d210149 0x158c299853514c6))) (q (q (w 0x1f0c19288d1104a 0x82c006813b0112 0x5640e98001003a 0x23ac6ef88ca8113) (w 0x82c044812d101a 0x74362802d001a 0xb6362801c801b 0xb9406180cd108d)) (q (w 0x1232044c001062e 0x30e00086670302 0xb8c06988470195 0x15430a842712d6) (w 0x9ec1c540f98002 0x6646a98019046e 0x484280871f1a82 0x18fc0698d491076))))) (q (q (q (q (w 0x30c07c863d15c2 0x123209dc0010cce 0x91400041598cce 0x262c22780c682e3) (w 0x1346c48d2316fe 0x564570863f02e2 0xc542f582ab08ce 0x5c6000800d003a)) (q (w 0x21bc1b88bbd0365 0x1bbc38988bf1112 0x66600688bb0de6 0x14d201ecb6b0079) (w 0x35c01e81990ac6 0x25ac04482e30156 0x185421386c9088e 0x1a144cc86010c26))) (q (q (w 0x7409d81710cce 0x3ba01ec001001a 0x4343528d6702e6 0x418b8195019a) (w 0x59c38f89f08113 0xe5434281990ac6 0x224468800d0a3a 0xf4570863f0d92)) (q (w 0x7409d8171004e 0xf64cc8601001a 0x10bc06581e31919 0x185421384910106) (w 0x22600086670c26 0x354c1e48b7f085d 0x18fc0698501191e 0x4333808915c2)))) (q (q (q (w 0x3c30885348113 0x1244041842f03c6 0x199c1578613084e 0x53c28e8d328107) (w 0x20c5708535048a 0x2240bd88250ac6 0x3436485eb124a 0x401e801d1332)) (q (w 0x8341fc81c68113 0x7433389990d92 0x11b2077c03d0112 0x4ee4cc80dd022a) (w 0x109c0938c250255 0x8ac05282e2829f 0x111c30a814f00c2 0x29600084270c26))) (q (q (w 0x266401e820b07f1 0x18544b580a50a6a 0x740448667055e 0x10441868872814b) (w 0x2ac0dd87b705ca 0xf6c5ec8b6100b2 0x239c474888d07be 0x53e0008345069a)) (q (w 0x2d842e080af10e1 0x222c47e83db17b2 0x53c46a88d70452 0x1792057c001027a) (w 0x4ac0f381d70d42 0x49c007866707de 0x4dc171412795c2 0x3340aa81270032))))))) (q (q (q (q (q (q (w 0x45708121032e 0xc9404e81988033 0xe34300801911a2 0x186c57086db015e) (w 0x4ec2ca89cb014a 0x1a1404480ef003a 0x401e8999001a 0xf602a8a968033)) (q (w 0x3f2044c001003a 0x53437c859516e6 0x2e4464a86db08ba 0x232c4e6862b14e2) (w 0x138c04480f90ca6 0x7436489990032 0x6400e86c90426 0xf7c19640899332))) (q (q (w 0x237c46a88d71856 0xac36c86db029a 0x2dac615832c813b 0x27408f894b1236) (w 0x740f881810d92 0x1b6436d814d192a 0x6400680890c36 0x276000802b1332)) (q (w 0x2ac06581a501bd 0x5ac08c8501089e 0x20dc46586890ca6 0x213c2308455029a) (w 0x138c64a88bb069a 0x7436480210b2a 0x1b6404e86db19e2 0x6400680890c36)))) (q (q (q (w 0x2212052c0011332 0x252c48588a100da 0x22ec1a6884f014a 0x33c436480210b2a) (w 0x1b6464a801d09c6 0x34044861b0db6 0x404e89990032 0x8436481568043)) (q (w 0x74044861b192a 0xfb2010c9990032 0x1bac2ff8653023a 0x16a036c00101fa) (w 0x37dc46888250ac6 0x45c02a80d500da 0x1b2400082af1332 0x23cc1d1814a80ab))) (q (q (w 0x38a02dc62b122a 0xb440a688e909ca 0x1e3436d8ccb17de 0x16e4e5895900b6) (w 0x16c47c89db1295 0x357c63e80a880b7 0x239446988df11ae 0x7402a89cb00b6)) (q (w 0x644cc800d0042 0x144416281f680ab 0x14ac30385350bfe 0x2094329856302d6) (w 0x45c36488d111d6 0xa036c0011332 0x234c46b8d5f18fa 0x534036805b11ca))))) (q (q (q (q (w 0x186c3c68c950db6 0x64010895900aa 0xe006801d1332 0x24ca00cc5450369) (w 0x2342010c8ff010e 0x1a14001860102a2 0x156105801d0d8a 0x16e47d80871235)) (q (w 0x732036c62b1929 0x1b1402a80030416 0x108c46b4003803a 0x295c0fd405591aa) (w 0x1b6c0a688dd0b7e 0x21e2f68c9500d2 0x226247879303d1 0x2ec52b8acb1556))) (q (q (w 0x23241a6814d0b7e 0x27600185ed192a 0x29600185ed0db2 0x1b6c04386c911a2) (w 0x17b42718395003a 0x41446440a98006 0x1b2424788d100fe 0x325404386db069a)) (q (w 0x7436c854b0a92 0x2a41ca80030bda 0x2be5b5881c8153 0x43403980cd0f5d) (w 0xecc00781730b0a 0x66c15182a90e82 0x438f831700a2 0x15045e1808880a3)))) (q (q (q (w 0x1b244648039014a 0xd341a78c95003a 0xe5404385ed0db6 0x2a40068003015e) (w 0x23ec083848e80e7 0x1cc2a2854900fe 0x1b6c1a7834d015e 0x742078c95010e)) (q (w 0x1a1400185ed001a 0x1f02039c0a9072a 0x209463e85530cc2 0x239446988d911d6) (w 0x332c04e88f880ff 0xc2f686db0db2 0x165405d408980e6 0x1b24044807f0b7e))) (q (q (w 0x1b6464a86db1512 0x138c03980030bda 0x16542ff407f803a 0x16fc40880bb07a2) (w 0x62a044c00109c6 0x2394469810906ae 0x239c0d888f8813b 0x2a2404e8ccb069a)) (q (w 0x1b642a58c950db6 0x1a1400185ed001a 0x23a203fc07f00e6 0x7fc1a288e71606) (w 0x2762f686db1512 0xc006807300fe 0x1fe54b800080e7 0x325400e86c9023d)))))) (q (q (q (q (q (w 0x34ac1ca80870bda 0x1cc00180a9001a 0x1a242918836810f 0x138c0a08b911422) (w 0x1e344b18655145e 0x21c0968a89013a 0x203436c814d192a 0xc2f6800d00e6)) (q (w 0x52427a4003805a 0x2342006c02b0dba 0x38a016c3630de6 0x2f3c00d407389a2) (w 0x21e09c86f28037 0xe001809f0039 0x32408680ab02b9 0x760008cf10336))) (q (q (w 0x1292052cb550001 0x2fd40c389d31766 0x1fdc05280711596 0xc143c887950eda) (w 0x7c41ca800301e2 0x110c3ef40718056 0x2a5c1f585010b36 0x33c2ff40a98002)) (q (w 0x2a600080a90a3e 0x33600087df05bd 0x33e2f68a051221 0x287452485af018d) (w 0x113431082df075e 0x31e00080cd089e 0x18f4223885b1a79 0x33c063805d00be)))) (q (q (q (w 0xc17780710152 0x24a449e80010556 0xb7442686728153 0x31e00080cd089e) (w 0x19b45bf80e70755 0x18f422388310a9a 0x33c063805d00be 0x24a4052800305de)) (q (w 0x21ec1818896818f 0x2a400180c7019b 0x24a405c893c8153 0x231c1ca80a90fee) (w 0x40e489568153 0xec2063c1e5041e 0x2212067c6b314ce 0x67206ac8a10606))) (q (q (w 0x236a06fc2ab0336 0x1b6436d884f069a 0x138c54b84550fee 0x415581470b2a) (w 0x18842c080c681c7 0x406f871f1372 0x2a400182ef01c6 0x1c7c49c89b8818f)) (q (w 0x2a4063893d0002 0x37e379893c818f 0x2574578828319b1 0x231a071c00115de) (w 0x160412140c7818e 0x66c4b685b901cf 0x3be00089610e3e 0x13e427e83eb1b71))))) (q (q (q (q (w 0x3e6000850d037a 0x328418182bf0179 0x81444b83350d7a 0x18840738a1f1506) (w 0xec4272855706fa 0x1b6436d814d1222 0xc17781470076 0xac07c87f70e3e)) (q (w 0x7d406b8d668077 0x64c007843f0a76 0xa8c15480e700c2 0x41600080ef03ca) (w 0xbbc05480f90076 0x1b6a01dc003018e 0x22c54180690176 0xbbc07785950382))) (q (q (w 0x22e00187f709c6 0x258438f85fd019d 0xec04581050002 0xc17780ef01aa) (w 0x14201dc0c70152 0x9c028c00119e2 0xc01d88450516 0xee00080c70152)) (q (w 0x33c4045c0b31221 0x2a6000803b01e2 0xec34282ef01b5 0x2a4063800301aa) (w 0x33c4000403b8002 0xee01d81008153 0x22144388b2110f1 0xc05288ef0602)))) (q (q (q (w 0xec0a240c78076 0x4a404340c7818e 0x21e01d80c70182 0x31e43d830111dd) (w 0xc01d80871bee 0x9a463940cf8002 0x2a3459c8ca1017a 0xf6c2688bc31032)) (q (w 0x37341a28a611766 0x24f4480891111de 0x21a401589cb11b6 0x33c043803b01e2) (w 0xec00180c70002 0xbfc47740878202 0xec0438003112e 0x21e3a988d08077))) (q (q (w 0x1b2401dc03b118d 0xb2405c890e817b 0x1145d9818a819f 0x1bc16488fb00b6) (w 0x11634280551396 0x32a200ecb430039 0x204202ac00103be 0x1aba037c94516d6)) (q (w 0x76206ac66f096e 0x426083eb154e 0x60434a85ed152e 0x206dc00100aa) (w 0x1a8c68340ef99d6 0x1a8c21940f98862 0x3e41ff861507e2 0x3c030818d1342)))))))) (q (q (q (q (q (q (q (w 0x6446bc831316fe 0xaac2f584671b12 0x3d416e40f98002 0x17ac23380550002) (w 0x80416e40f58556 0x3e407a83ff0bca 0x1a207ac0010bd6 0x231405088c10a9e)) (q (w 0x199c07a40f9817a 0x231406d851b01f2 0xc177828b0142 0x36e000803b017a) (w 0x40ac824515c1 0x654117806081eb 0x1ec578823d0eaa 0x415586af056a))) (q (q (w 0x1ec37d80ac80f7 0xbbc07a80550bd6 0xec05e80db0006 0x14dc379407b8002) (w 0x2c741b1848b19fa 0x17ac00781e31826 0x17b401887de815b 0x11429d40f98142)) (q (w 0x3e408880a700ea 0x28407880ad031e 0x3d402f823b00ba 0x15405e80a90a32) (w 0x36c62a800305de 0xec2f586af01aa 0x202ec07b0556 0x17423580f91bb2)))) (q (q (q (w 0x3d405085ed00de 0xec06d80a9017a 0xd8c536405d80f6 0x17432986710de2) (w 0x2a407a85ed00de 0xec06d80a10556 0x267c03f405d817a 0x56203ac00100df)) (q (w 0x153c03486d90c36 0x231428f80751182 0x2f406d80a100ba 0xec00182ef00aa) (w 0x3fc07186b280bb 0x1c7c4c18013009a 0xbbc2f582ab00ba 0x405e803b0006))) (q (q (w 0x2a40b380a08027 0x2f40018845072a 0x114028405d8026 0x9c46880a101e2) (w 0x2114145805d19e2 0x405e80030026 0x17605e80870027 0x156c0878ae10371)) (q (w 0x2b8203ac0010bd6 0x158c04e80831ac2 0x356c17780450de6 0x2334050820300ea) (w 0x89c468805d12aa 0xc00980bd0076 0x1c408040138002 0xee46380fd1252))))) (q (q (q (q (w 0x60a022c0b90201 0x244454b83eb088e 0x15ac55e8101006a 0xe5449487f7008a) (w 0x116000801301fa 0x40401a806f1221 0x24a42fc8a8b0a3e 0x4c02680fd072a)) (q (w 0x231c000803b008a 0xf2022c6c90077 0x7bc07580010302 0xec00980fd072a) (w 0x231401780450142 0x11407e83950142 0xe438e8936805f 0x272c49e81011786))) (q (q (w 0x46fb80399222 0x39c2d288388077 0x2a5c22385330386 0x1e2c0a8403d8002) (w 0x2ea01ec601007a 0x4bc6d9880d1916 0x165401e8df11506 0x2a2c4cf87f709c6)) (q (w 0x17e446d803b009a 0xbbc4ca805f000e 0x4c54b802f0006 0xe4080893d0002) (w 0x1e463801311b6 0x30ac1ef862b0145 0x236a01dc02b126e 0x1a01cc0130072)))) (q (q (q (w 0x115454b40078d92 0xd3464a878b0df2 0x18ac4e686db069e 0x234405088bb1196) (w 0xbc2ca801309c6 0x22fa01ec001000e 0x15642ab832d07be 0x18ac4e680458db6)) (q (w 0xac46588c10142 0x1ed432d84ac809b 0x200c252868b0d1e 0x155c1a68c9505a2) (w 0x273420586db0ab2 0x22ec465804d0c56 0xf446880a11182 0x7c40178595000e))) (q (q (w 0x231a003c3950026 0x1b24080402f814a 0x332026c0a1007b 0xc05488450d92) (w 0xd40804007800e 0x17607e89291222 0x17e36480070071 0x23043f089911195)) (q (w 0x17c45d88d10142 0x14ea003c013000e 0x21d202fc581087e 0xe2037c8910606) (w 0x232a01cc6c9014a 0xe405080131b76 0x1b240634013800e 0xc0038013119a)))))) (q (q (q (q (q (w 0x9416440039332 0x25c56e400789da 0x1b2408080b300fa 0xc5c4c18a9d01e2) (w 0x4e000800319e2 0xd8c37985630311 0xc04b83391362 0x155c4b2832c8073)) (q (w 0x17b40348a050ab2 0xe2038c02b13da 0x2a740f88071040e 0xdec386867a80e3) (w 0x28203dc2ab134a 0x260c009807b00e2 0x33c418b80f10022 0x7e2009c0010006))) (q (q (w 0x2a0c36d8a57029a 0xc19385ed00d2 0xb72038c02b0fee 0x1c456d8aa303aa) (w 0xe5414583750d92 0x40018013062e 0xcd451087cc80f7 0x1a640a684cf0b7e)) (q (w 0x17b403489ed192a 0x33c48d40838056 0x265c3f740878592 0xc9c0418039010e) (w 0x25fa01cc3950006 0xecc1b1805118ae 0x9c01c819b0e3e 0x33c418b80f100f6)))) (q (q (q (w 0xe600080131332 0x1ee000803d0515 0xc04b807d0141 0x135c2a8874a810f) (w 0x2ac5ba84f509aa 0x5d450b81bb05ca 0x314002808701e6 0x1600080bf0192)) (q (w 0x56c002801d00a1 0x1dc064807b004e 0x4c4cc80390182 0x160008cf1062e) (w 0xc9c31a83df0019 0x1b7436c824f0006 0x40708402801b 0x240440c803a8027))) (q (q (w 0x33c454e81f10026 0x400880050006 0x1f341258cf88027 0x203464a85590aae) (w 0xc9c00985ed00d2 0xc6788a9d072a 0x401580050022 0x4e65d82088023)) (q (w 0x33c454e80f10022 0x460268001000a 0xdd41d882510fa1 0x1b6a00ec001062e) (w 0x18ac52885550f9a 0x243c0a189150d82 0xc9c3f7889111f6 0x2732013c02b0006))))) (q (q (q (q (w 0x3201cc9050d32 0xee49487f70a9e 0x5343e681c51129 0x325450286d916c2) (w 0xec201861b0db6 0xe54001832707b6 0x9c01c80130056 0x3a400e828b0106)) (q (w 0x33c41ca80f1064e 0x400280110006 0x1b6c05b8b608027 0x226c49b84030c36) (w 0xf6c1ca8003064e 0x2dc19640278056 0x18ac36d8b610073 0xe540018327004e))) (q (q (w 0x9e01583db07be 0x17b4406803919f1 0xc9c0068559004e 0xf6c1ef83950006) (w 0x1b43ff400d8056 0x9c00688be804f 0xa41458cf11182 0x1400880030026)) (q (w 0x32ec460400d8002 0x4c014800d0412 0x440018cf101e2 0x282006c001000a) (w 0x266400680e9003a 0x1600180050022 0x3400280290141 0x400180111332)))) (q (q (q (w 0x3c2b1803e800b 0xce41b183870de6 0x2b74006c003012e 0x138404a8cc0801f) (w 0x18dc6018a2d008e 0x5b413f81651032 0xac07887f7001e 0x1f0c364829d1222)) (q (w 0x1f0c460400f8002 0x113c52240118002 0xe440b4853b02e6 0xc6c3a48339137a) (w 0xc04b8005001e 0xc04b84290002 0x7628780688027 0x400787c30026))) (q (q (w 0x183c0778406801f 0x1c240064013889e 0xa6001800d812e 0xe600081cf03b9) (w 0xee0348ce9027d 0x2944d880290002 0x3e000800f0636 0x4a01fc9c90001)) (q (w 0x1bc429d81730ca6 0xce41b189bd0722 0xc04b833d0e92 0x14604b84288027) (w 0x74036c0030026 0x3c01f80fd00ef 0x484092400f800a 0x1b2434f407b812e))))))) (q (q (q (q (q (q (w 0x3c6fb886900f6 0x69a03dc0010006 0x18403a809700be 0xc6c0248d790ab6) (w 0x10ca02fc0010bea 0x12428a84c514b2 0x17b403a8a830bea 0x126001800f00be)) (q (w 0x17e04b87490169 0x1d664a810b0175 0x1a403a802b0089 0x37dc2ca81f10db6) (w 0x4001805f0bda 0x134007807b0092 0x3c4364808a801f 0x400787c3008b))) (q (q (w 0x1e26980068093 0x1f0c00c80f10022 0x4600780490002 0x64024c0071221) (w 0x1ee07886c9014a 0x14fc4624083801e 0x2560588910810f 0xc400e80070c36)) (q (w 0x1406e80f10006 0x3c041803f0032 0x3c404540118022 0x46fb8044803b) (w 0x20e19f8000808b 0x440788045040e 0x2007c04d001e 0xd447640118f86)))) (q (q (q (w 0xee014803a806b 0x116000830d0022 0x22e488806d15b9 0x22c08a850f0db1) (w 0x3740078011008a 0x3c40244045800a 0x271408188c48093 0x315c645815f04de)) (q (w 0x1ec2058003064e 0x1cfc2764045808a 0x1ed402985cd037e 0x3354033848f0e76) (w 0x246c0b286df0dba 0x24cc528880b02da 0x23e441a801100a7 0x1a1407880451142))) (q (q (w 0x2322022c00f000a 0x1ee64a80678112 0x14e436d86d9012e 0x17fc3658be5022a) (w 0x11400280dd014a 0x2260008003001e 0x228447c883500a5 0xea029c00501e2)) (q (w 0x3c0448053061a 0x14c03b80010d0a 0x3c00286850112 0x94c2fb808c8077) (w 0x288c4b5833702de 0x1405280dd0006 0x400780450bfa 0x1a430d80b080a7))))) (q (q (q (q (w 0x29402980870db2 0x11400280dd0006 0x2542f640538076 0x6401880070c36) (w 0x374022803b00a6 0x6600280f10006 0x1b6430d801f0bd9 0x2f0c1fd8508803f)) (q (w 0x6ac3d482c10136 0xcd460f83d909c2 0xc9c2e884e50b9e 0x17b454187f70006) (w 0x53403a85570056 0xc0bc85ed0db6 0x3403440318b2a 0xc60018031001b))) (q (q (w 0x102c00c86c9127a 0x17c034403b8022 0x14e04c88c8808b 0x1d400288bd18fa) (w 0x17c2f686db0bda 0x1de4e585950006 0x1400888c7003e 0x64007803b11a2)) (q (w 0x2262a289108077 0xec36480a50039 0x6428a8cb4803b 0x84400f408d8002) (w 0x740468005118e 0x3e00c800f0076 0x17b454189fb1221 0xa00ec00302f2)))) (q (q (q (w 0x74018400d801a 0x2f0c420881a803b 0x1f340558bd91206 0x33e40dd824b05ca) (w 0xac001832709ca 0x53403a85570002 0x340bc85ed0db6 0x364e585950006)) (q (w 0x2940068179015d 0xc3400780190006 0x1b24044400d8002 0x280402d401f814a) (w 0x294078801f000e 0x1e0078685001a 0x360008df70031 0x7e00180770089))) (q (q (w 0x124333822d0d25 0x84436c80690c36 0x1c00c8003003e 0xb2402f4007801a) (w 0x202c5b5891b103a 0x64007800d000e 0x266402680f10006 0x361858000800f)) (q (w 0x2007c3150001 0xb7c0004019839e 0xc61718000803f 0x201dc2dd0001) (w 0x34c000404581a2 0x1363aa80008093 0x1d1202dc9950001 0xac3a140778056)))))) (q (q (q (q (q (w 0x23601587808113 0x204acd4b0001 0x17fc000409994c6 0x28e2578000813b) (w 0x1f32052cce90001 0xac2c640a78056 0x2ae6ee80008153 0x2056c3fd0001)) (q (w 0x32c00040b18302 0x2de6cc80008167 0x205ecde10001 0x214400040bf943a) (w 0x31628280008183 0x2063c6290001 0x267c00040c98d2a 0x33651180008197))) (q (q (w 0x2067c1db0001 0xac19640d18b36 0x60e5800081a7 0x23ba015c02b01f5) (w 0xbc48889290732 0x2664003800501ca 0x4ba06dc6c9005f 0x14ca00bc61b002e)) (q (w 0x25ac5f2816f10ce 0x266402280cd0a02 0x36c01f80030022 0x19d40b74011800a) (w 0x4bc3fc80cd12d6 0xbc06d803f0c36 0xbe0018005000e 0x36c01780870db1)))) (q (q (q (w 0xe6401a40118022 0x440038143000a 0x394008834b006e 0xbe00380051332) (w 0x1b6400880db0a1d 0x1c4f24011805e 0xd60038936805f 0x210462383571025)) (q (w 0x1b6c60c84d111de 0x2a201bc02f000a 0xdc6ea403f8356 0x21e6238260806f) (w 0xd448889cb006d 0xf446d580cc806b 0x1444022802f09f6 0xbe36480350022))) (q (q (w 0x18ac003c0071196 0xbc0418010806b 0x21c00288bc806f 0x2f0c60c8c2b1082) (w 0x23444e584d10db6 0x266401a8007006e 0x1601780110406 0xf2003c02b1121)) (q (w 0x1600280a1000a 0x18419c80490345 0x28c02b809700fe 0x46001800500be) (w 0x132017c5ed126e 0x54449e40359542 0xbc2f68601006f 0xf605680c6805f))))) (q (q (q (q (w 0xbe3158999005d 0xebc55085b101b1 0x31ec63181fd0762 0x2f4002837500fa) (w 0x116001800f00b6 0x11602289990d95 0x180434280370021 0xe240de804e809b)) (q (w 0xfa4222882d079e 0x1240688ae300c2 0xe405f801f0122 0x15e00186cb001a) (w 0x20b425a8d310b71 0x11141e7804f00f2 0x124068806107d2 0xe405f801f037a))) (q (q (w 0x231c0028003001a 0x1b6402b853f1252 0x114017804d022e 0x2c20583e2808b) (w 0x1384054851f0f42 0xcd406985d11782 0x1b6c0a684e3000a 0x24a42a9804d8db2)) (q (w 0x13e3fb86d91506 0x13c2ca84d90175 0x174405481ab0d7a 0x1b6c0a68a57066a) (w 0x2a0c27186d90fee 0xbe01781f1008a 0x174419a85210151 0x11636c854b0a92)))) (q (q (q (w 0x6b2017c999005d 0x13b4127802508c6 0x151400183270dba 0xddc55b404f89a6) (w 0x1fdc0fd86da80af 0xc9c36c85590aae 0x16e54185ed0006 0x1f419c85630059)) (q (w 0xb600180970312 0x13e2a2804f0db1 0xe5402780b500b9 0xc02b802f153a) (w 0xbc1ca8a9d00b6 0x176014893c80b7 0x14402e80131279 0x18040018685006e))) (q (q (w 0x784325401380b6 0x158c05a8a41070a 0x342a780911252 0x24da006c0030072) (w 0x26d40be807317f2 0x3164617808d049e 0xc19386d90dba 0x244440c84d10fee)) (q (w 0x151400688c68073 0xbc00989110072 0x174401f86bc801b 0x139402383350027) (w 0x1b6436d8911029a 0x2a0c2f6802f03e2 0x9fc009400d801a 0x5841df806a8027))))))))) (q (q (q (q (q (q (q (w 0x16429287b10eca 0x9462586d908c6 0x1b74276835906ae 0x15140018327009e) (w 0x2664006402589a6 0xbe2f68044801b 0xe63e8896b016d 0xfe45080b91129)) (q (w 0xc022c0390d95 0xb9c01d4047801a 0xcf419c896b0132 0x11c01b803b812e) (w 0x1a140018601001a 0xdc014808a806f 0x158c1b180de8053 0xc04b81890672))) (q (q (w 0x11c014893c808f 0x2442014c00300be 0x180401b8029004a 0x275c62389368053) (w 0x6146768cd1138e 0x1443d892901ca 0x104042403791de 0x24dc44b862b1366)) (q (w 0x107c01b859511de 0x114002887b0fee 0x24f40148003001a 0x2404483c0801b) (w 0x13420581bf07c6 0x139c2ca809d0f42 0x295c05d83d109c2 0x1c41ab85cf0ba2)))) (q (q (q (w 0x1b6436d814d0fee 0x2a0c2f6832709c6 0x1a42004c003001a 0x231a014c00d0bda) (w 0x24f40048029003a 0x7608489348013 0xd5c011848f127a 0x1b6c2e885490a96)) (q (w 0x2a0c2f680710db2 0x24fa004c009001a 0xdb41b5898700ca 0x2af4353801d08ae) (w 0x123c3d6893d1be2 0x173c52b84a5014e 0x1b640a687f7066a 0x17b45418009101a))) (q (q (w 0x26640018327001a 0x360128a988013 0x5fa00ec0c90185 0x33d40d080c70092) (w 0x82011cd170956 0x2a9c6a783a7097a 0xcc0f58aa308a2 0x2ac0248031018e)) (q (w 0x8c30d863d15c2 0x15c68b801d0072 0x1a1400486010cce 0xd419c401d8006) (w 0x35406281a10e3e 0x17ac03f82ab0162 0x29a010c003000a 0xfc49580238432))))) (q (q (q (q (w 0x4d2014caa70a92 0x353c58e831907fe 0x6dc03381330bd2 0x1b6c19c833712d6) (w 0xe403485ed192a 0xce00180090042 0x7ac21684f70061 0x353c18984bb0802)) (q (w 0x158c6ce40318bd2 0x147c04e852b07a2 0xd8c0d083770062 0x12c00180390066) (w 0x740048021000a 0x3254034814d0052 0xe5400183270db6 0x2400e80210bda))) (q (q (w 0x29c12584188043 0x1a40a685490053 0x1b6c0018327192a 0x1b24034807b0bda) (w 0x17b401080930db6 0x761ca8009003a 0x7454e80250059 0x35c00f40218c02)) (q (w 0x155c053823f0be6 0xc9c0078a9d00aa 0x53464a8003072a 0x242f686db00d2) (w 0x1b24287401f800a 0x84004802d80d2 0x85467c4031803a 0x1d42ab80a70496)))) (q (q (q (w 0xc9c01885951592 0x53464a83950006 0x242f686db00d2 0x74010801f0096) (w 0x8c4484031800a 0xc402785491226 0x1b6c64a814d003e 0x7401085ed00d2)) (q (w 0x760018327072a 0x4600180110075 0x180434281511249 0x4600e80110012) (w 0x2449286c900d9 0x7c01288c0803f 0x44300801d0d92 0x7445e40118012))) (q (q (w 0x16fc230804c803f 0x325446486d91022 0x4400486c90bda 0x1ec36c402183e2) (w 0x8402186c90db6 0x2400885ed003a 0x234408481508043 0x152445e8357091e)) (q (w 0x325403486c90a96 0x1a1400480210db6 0x8600885ed003a 0x1b2419280a51191) (w 0x4400e80050042 0x8c47840218012 0x6a421c4023911a 0x123c05487ad0016)))))) (q (q (q (q (q (w 0x28cc2df824b14ae 0x17b464a813f02da 0xd5c029400b829a 0xc62f686db192a) (w 0xc44a285bf0025 0x534364801f06ae 0x2c2ca80750aae 0x1a42f686db03e2)) (q (w 0x4e00880090042 0x4400480210059 0x22640d78902803f 0x6a4395402d90fa) (w 0xb42df860b130e 0x14001832719f2 0xe8407b8bea8067 0x2f0c1b582890de2))) (q (q (w 0x1443e889900e6 0x10e42008112806b 0xf441ec80531902 0x139401a85bf1022) (w 0x1e9c002804b0006 0xd5c24787ad094a 0x3254004840b0db6 0x1b6c0348557029a)) (q (w 0x26c08d40358bda 0xf440d580771902 0x207413f8b191466 0x107c0258035128a) (w 0x4c0118357091e 0x5340018327003a 0x7c2ca80750aae 0x8464a80690db6)))) (q (q (q (w 0x442f680050012 0x2e5422b8014806b 0x1401680331022 0x1d443d68035015e) (w 0xd5c252848f0f6a 0x165403a85570046 0xc1938013003e 0x53464a801d0d0a)) (q (w 0x17b401086db00d2 0x42424740138022 0x15141ab891b1226 0x534009854902c6) (w 0x8436d8c9500d2 0x4600e80110bda 0x4cc04089bd0671 0x186c00b84030ff2))) (q (q (w 0x2c420140138d92 0x34c301804c802b 0x231200ec4e309c2 0x1b640a6801d14a2) (w 0xba200ec6db06ae 0x147c0b5852b15c6 0x22f400e840b013a 0x7c40088013004e)) (q (w 0x1b240028003002a 0x2cc56240138012 0x3b411980cf0246 0x4c56480b505d2) (w 0x243648003000a 0x1bcc4008a028027 0x158c571885d033e 0x15c201808102ee))))) (q (q (q (q (w 0x2aa00ac003000a 0x94c24a8619088e 0x14192809912d6 0x5407e401d8006) (w 0x4c00e813101d2 0xc00480110d92 0x5600880628027 0x111415285dd079d)) (q (w 0xf406580d109ee 0x3c060807f0162 0x6e623801a801f 0x232c45e835711a2) (w 0x1b642a580270db6 0x4400a800f0d92 0x3e00980090c02 0x14422802b1111))) (q (q (w 0x234400880271196 0x24009800f0d92 0x1b24004400f89c6 0x23240f688ca8027) (w 0x4400980fd0006 0x2d40a9400f801e 0x15c201861b0db2 0x155c01440158006)) (q (w 0x544068069029a 0xe5454e86c9009e 0x3c0138003064e 0x108200ec0110012) (w 0x24200cc01903be 0x64008801715c6 0x186200fc0030012 0x2d411987490a62)))) (q (q (q (w 0x8657182e902a6 0x1b2400f86d90122 0xc0048019001e 0xd5c00d891a8033) (w 0x22f401286db18e2 0x180400c800d1196 0x4400786c9004e 0x22f2006c01d0012)) (q (w 0x165403a88d10062 0x1b242f681f10016 0x344068069003a 0x2e004800f0022) (w 0x2c01785450215 0x3c0f8800d00d2 0x3c36480148017 0x10a4048400d8012))) (q (q (w 0xc00b813315c6 0x23a00ac0110012 0x35c3fc8447012a 0x1429a80810a66) (w 0x1b6400180210006 0x340098325002a 0x14004800f0022 0x1c48a400d8016)) (q (w 0x34012806f1236 0x1400780270c02 0x2003c00b0022 0x2c00186c9003a) (w 0x14004800f000e 0x436280088003 0x404f81010003 0x1186))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  intro h27 h43 h44 h50 h51 h52 h58 h59 h61 h64 h94 h110 h114 h123 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2450026 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3932,(R u1 Z6 1),(R u1 Z6 1)⟩,Z980,Z1778,Z2700⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4029,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R u7 Z1974 7),Z2854⟩,⟨⟨Z557,(R Z4107 u51 51),Z557,Z557⟩,Z1394,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3257⟩,⟨Z752,Z1569,Z2410,Z3521⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3953,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1025 u5 5),Z1837,(R u50 Z2758 50)⟩,⟨⟨(R Z391 u137 137),Z4047,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1196,Z2016,Z2898⟩,⟨⟨(R Z602 u5 5),Z4136,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1424,Z2276,Z3311⟩,⟨Z789,(R (R Z1612 u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨Z161,Z3976,Z161,Z161⟩,(R u6 Z1063 6),Z1881,Z2787⟩,⟨⟨Z448,(R Z4066 u27 27),Z448,Z448⟩,(R Z1237 u27 27),Z2049,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u6 Z642 6),Z4159,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1482,Z2333,Z3373⟩,⟨(R u50 Z854 50),(R u1 Z1649 1),(R u57 (R u50 Z2496 50) 57),Z3756⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4005,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1116 7),(R u6 Z1923 6),Z2821⟩,⟨⟨(R Z495 u27 27),Z4087,(R Z495 u27 27),(R Z495 u27 27)⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2083 57),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u7 Z701 7),Z1505,Z2355,Z3443⟩,⟨Z929,(R u50 Z1710 50),Z2639,(R Z3909 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3936,(R u1 Z16 1),(R u1 Z16 1)⟩,Z990,(R Z1798 u107 107),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4033 u27 27),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1168,(R u71 Z1988 71),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z567,Z4111,Z567,Z567⟩,Z1402,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3294⟩,⟨Z761,Z1573,Z2418,Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3958,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1035,Z1846,Z2762⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4051,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1204,Z2025,Z2903⟩,⟨⟨Z612,(R Z4141 u51 51),Z612,Z612⟩,Z1430,(R (R Z2297 u61 61) u173 173),Z3317⟩,⟨(R u1 Z798 1),Z1621,Z2470,Z3645⟩⟩,⟨⟨⟨Z187,Z3981,Z187,Z187⟩,(R u6 Z1073 6),Z1889,(R Z2800 u114 114)⟩,⟨⟨Z454,(R Z4072 u27 27),Z454,Z454⟩,Z1275,Z2060,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u6 Z650 6),Z4163,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,Z2337,Z3380⟩,⟨(R u50 Z863 50),(R u65 Z1670 65),(R u50 Z2548 50),Z3824⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4013,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1126 7),(R u70 Z1938 70),Z2834⟩,⟨⟨(R Z522 u107 107),Z4091,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1365,Z2126,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125)⟩,⟨(R u71 Z720 71),Z1538,(R u43 Z2387 43),Z3470⟩,⟨Z939,Z1724,Z2679,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3941,(R u65 Z26 65),(R u65 Z26 65)⟩,Z999,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2742⟩,⟨⟨(R u1 Z370 1),Z4037,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1178,(R u71 Z1997 71),Z2886⟩,⟨⟨Z576,(R Z4117 u51 51),Z576,Z576⟩,Z1407,Z2262,Z3302⟩,⟨Z772,Z1585,(R Z2431 u107 107),Z3582⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3968 u51 51),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1043,Z1850,Z2767⟩,⟨⟨Z428,Z4058,Z428,Z428⟩,Z1213,Z2035,Z2909⟩,⟨⟨Z619,Z4145,Z619,Z619⟩,(R (R Z1453 u61 61) u157 157),Z2317,Z3321⟩,⟨(R u1 Z811 1),(R Z1635 u94 94),Z2480,Z3670⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3989,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1086 70),(R Z1900 u69 69),(R Z2805 u114 114)⟩,⟨⟨Z463,(R Z4076 u27 27),Z463,Z463⟩,Z1286,(R u57 (R u43 Z2067 43) 57),(R u123 Z3086 123)⟩,⟨⟨(R u70 Z664 70),Z4167,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1492,Z2342,Z3386⟩,⟨Z876,Z1693,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4018,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),(R u70 Z1950 70),Z2839⟩,⟨⟨Z527,Z4097,Z527,Z527⟩,Z1386,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z727 71),Z1550,Z2392,Z3489⟩,⟨Z951,(R Z1744 u114 114),Z2690,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3948,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1003,Z1828,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z379 1),Z4043,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1187,(R u71 Z2003 71),Z2892⟩,⟨⟨Z580,Z4121,Z580,Z580⟩,Z1414,(R Z2270 u107 107),Z3306⟩,⟨Z781,Z1590,Z2439,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3972,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1053 u69 69),(R Z1874 u5 5),Z2777⟩,⟨⟨Z437,Z4062,Z437,Z437⟩,(R u57 Z1225 57),Z2042,(R u57 Z2927 57)⟩,⟨⟨(R Z628 u69 69),(R Z4155 u51 51),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3351⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1639 u94 94),(R Z2485 u110 110),Z3742⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3997,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1099 70),(R u6 Z1914 6),Z2810⟩,⟨⟨Z472,Z4082,Z472,Z472⟩,(R (R Z1294 u58 58) u154 154),(R u57 (R u43 Z2076 43) 57),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z691 7),Z1497,Z2348,Z3417⟩,⟨(R (R Z924 u27 27) u51 51),(R u50 Z1701 50),(R u123 Z2628 123),Z3905⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4024,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),(R u7 Z1965 7),Z2845⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4101,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1390,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u123 Z3243 123)⟩,⟨Z735,Z1563,Z2396,Z3501⟩,⟨(R (R Z976 u52 52) u148 148),(R u43 Z1751 43),(R Z2694 u114 114),(R Z3928 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3933,(R u1 Z9 1),(R u1 Z9 1)⟩,Z981,Z1784,Z2707⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4030,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R u7 Z1976 7),Z2857⟩,⟨⟨Z564,Z4108,Z564,Z564⟩,Z1395,(R u43 Z2188 43),(R Z3261 u125 125)⟩,⟨Z755,Z1570,Z2411,Z3524⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3954,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1027 u5 5),Z1839,(R u50 Z2759 50)⟩,⟨⟨(R u65 Z396 65),(R Z4048 u27 27),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1198,Z2019,Z2899⟩,⟨⟨Z607,Z4137,Z607,Z607⟩,Z1425,Z2278,Z3312⟩,⟨Z790,(R (R Z1613 u64 64) u160 160),Z2467,Z3641⟩⟩,⟨⟨⟨Z162,Z3977,Z162,Z162⟩,(R u6 Z1067 6),Z1883,Z2788⟩,⟨⟨Z450,(R Z4068 u27 27),Z450,Z450⟩,Z1269,Z2051,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u6 Z644 6),Z4160,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1483,Z2334,Z3375⟩,⟨Z856,(R u1 Z1650 1),(R u57 (R u50 Z2497 50) 57),Z3817⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4007,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1118 7),(R u6 Z1924 6),(R Z2829 u51 51)⟩,⟨⟨Z501,Z4088,Z501,Z501⟩,(R (R (R Z1320 u89 89) u94 94) u122 122),Z2117,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z703 7),Z1534,Z2382,Z3445⟩,⟨Z931,Z1715,(R u123 Z2640 123),(R Z3910 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3937,(R u1 Z17 1),(R u1 Z17 1)⟩,Z992,Z1799,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4034,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1170,(R u71 Z1991 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z569,Z4112,Z569,Z569⟩,Z1403,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3298⟩,⟨Z763,Z1575,Z2422,Z3553⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3963,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1037,Z1847,(R u50 Z2764 50)⟩,⟨⟨Z421,Z4052,Z421,Z421⟩,Z1207,Z2028,Z2906⟩,⟨⟨Z613,Z4142,Z613,Z613⟩,Z1434,(R (R Z2299 u61 61) u173 173),Z3318⟩,⟨(R u1 Z800 1),Z1623,Z2471,Z3651⟩⟩,⟨⟨⟨Z188,Z3984,Z188,Z188⟩,(R u6 Z1074 6),Z1890,(R Z2801 u114 114)⟩,⟨⟨Z457,(R Z4073 u27 27),Z457,Z457⟩,Z1277,Z2061,(R u123 (R Z3050 u107 107) 123)⟩,⟨⟨(R u6 Z651 6),Z4164,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,Z2339,Z3382⟩,⟨Z866,(R u65 Z1673 65),(R u50 Z2551 50),Z3825⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4015,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1127 7),(R u70 Z1941 70),Z2835⟩,⟨⟨(R Z524 u107 107),Z4093,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u123 Z1366 123),Z2135,Z3211⟩,⟨(R u71 Z721 71),Z1543,(R u43 Z2388 43),Z3472⟩,⟨Z945,Z1730,Z2680,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3943,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1000,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z373 1),Z4039,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1181,(R u71 Z1999 71),Z2887⟩,⟨⟨Z577,Z4118,Z577,Z577⟩,Z1409,Z2264,Z3303⟩,⟨Z775,Z1586,(R Z2433 u107 107),Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3969,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1045,Z1851,Z2768⟩,⟨⟨Z431,Z4059,Z431,Z431⟩,Z1214,Z2038,Z2910⟩,⟨⟨Z622,Z4146,Z622,Z622⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3323⟩,⟨(R u65 Z821 65),(R Z1636 u94 94),(R Z2482 u110 110),Z3689⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3991,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1089 70),(R Z1901 u69 69),Z2806⟩,⟨⟨Z466,Z4077,Z466,Z466⟩,(R (R Z1291 u58 58) u154 154),(R u57 Z2070 57),(R u123 Z3087 123)⟩,⟨(R u70 Z670 70),Z1493,Z2343,Z3388⟩,⟨Z882,(R u50 Z1696 50),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4019,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),(R Z1952 u110 110),Z2841⟩,⟨⟨Z528,Z4098,Z528,Z528⟩,Z1387,(R (R Z2142 u58 58) u170 170),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z729 71),(R Z1555 u27 27),(R u43 Z2393 43),Z3491⟩,⟨Z963,(R Z1745 u114 114),Z2691,Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3949 u27 27),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1004,Z1829,Z2753⟩,⟨⟨(R u1 Z382 1),Z4044,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1189,(R u71 Z2004 71),Z2893⟩,⟨⟨Z590,Z4122,Z590,Z590⟩,Z1415,(R Z2272 u107 107),Z3308⟩,⟨Z784,Z1601,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3973,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1055 u69 69),(R Z1875 u5 5),Z2781⟩,⟨⟨Z440,(R Z4063 u27 27),Z440,Z440⟩,(R u57 Z1226 57),Z2043,(R u57 Z2928 57)⟩,⟨⟨(R Z632 u69 69),(R Z4156 u51 51),(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1478 u94 94) u125 125),(R (R Z2328 u105 105) u125 125),Z3352⟩,⟨Z845,Z1640,Z2486,Z3743⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3999,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),(R u6 Z1918 6),Z2814⟩,⟨⟨Z474,(R Z4084 u51 51),Z474,Z474⟩,(R (R Z1295 u58 58) u154 154),(R u57 (R u43 Z2078 43) 57),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z694 7),Z1499,Z2351,Z3422⟩,⟨Z925,Z1704,(R u123 Z2629 123),Z3906⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4026 u51 51),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),(R u7 Z1967 7),Z2846⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4102,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1391,(R (R Z2165 u105 105) u110 110),Z3247⟩,⟨Z739,Z1564,Z2398,Z3505⟩,⟨(R (R Z977 u52 52) u148 148),(R Z1769 u51 51),(R Z2695 u114 114),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3934,(R u1 Z10 1),(R u1 Z10 1)⟩,Z984,(R Z1794 u107 107),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4031,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R u7 Z1977 7),Z2859⟩,⟨⟨Z565,Z4109,Z565,Z565⟩,(R Z1396 u27 27),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3292⟩,⟨Z758,Z1571,Z2412,Z3545⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3956,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1032,Z1841,(R u50 Z2760 50)⟩,⟨⟨(R u65 Z399 65),Z4049,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1200,Z2022,Z2900⟩,⟨⟨Z609,Z4138,Z609,Z609⟩,Z1426,Z2280,Z3313⟩,⟨Z792,Z1618,Z2468,Z3642⟩⟩,⟨⟨⟨Z163,Z3978,Z163,Z163⟩,(R u6 Z1069 6),Z1884,Z2793⟩,⟨⟨Z451,(R Z4069 u27 27),Z451,Z451⟩,Z1270,Z2054,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u6 Z647 6),Z4161,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1485,Z2335,Z3376⟩,⟨(R u50 Z858 50),(R u1 Z1653 1),(R u57 Z2505 57),Z3818⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4009,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1120 7),(R u6 Z1925 6),(R Z2832 u51 51)⟩,⟨⟨Z503,Z4089,Z503,Z503⟩,(R (R Z1321 u94 94) u122 122),Z2122,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125)⟩,⟨(R u7 Z706 7),Z1536,(R u43 Z2383 43),Z3446⟩,⟨Z933,Z1720,(R Z2643 u113 113),Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3938,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z995,Z1812,Z2730⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4035,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1172,(R u71 Z1993 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z574,Z4114,Z574,Z574⟩,Z1404,Z2260,Z3299⟩,⟨Z768,Z1582,Z2424,Z3559⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3964,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1039,Z1848,(R u50 Z2765 50)⟩,⟨⟨Z424,Z4055,Z424,Z424⟩,Z1210,Z2033,Z2907⟩,⟨⟨Z616,Z4143,Z616,Z616⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2301 u61 61) u173 173),Z3319⟩,⟨(R u1 Z806 1),Z1632,Z2478,Z3661⟩⟩,⟨⟨⟨Z189,(R Z3985 u27 27),Z189,Z189⟩,(R u6 Z1076 6),Z1892,(R Z2802 u114 114)⟩,⟨⟨Z459,(R Z4074 u27 27),Z459,Z459⟩,Z1280,Z2062,Z3052⟩,⟨⟨(R u6 Z653 6),Z4165,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1490,Z2340,Z3384⟩,⟨Z872,(R u65 Z1679 65),(R u50 Z2560 50),Z3854⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4016,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),(R u70 Z1944 70),Z2836⟩,⟨⟨(R Z525 u107 107),Z4094,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1369 u89 89),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3231⟩,⟨(R u71 Z723 71),Z1544,(R u43 Z2389 43),Z3473⟩,⟨Z947,(R Z1742 u114 114),Z2681,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3945,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1001,(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z376 1),Z4040,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1184,(R u71 Z2000 71),Z2888⟩,⟨⟨Z578,Z4119,Z578,Z578⟩,Z1412,Z2267,Z3304⟩,⟨Z777,Z1587,Z2435,Z3586⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3970,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1048,Z1852,(R u50 Z2770 50)⟩,⟨⟨Z433,Z4060,Z433,Z433⟩,Z1215,Z2039,Z2911⟩,⟨⟨Z625,(R Z4153 u51 51),Z625,Z625⟩,Z1468,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3325⟩,⟨(R u65 Z824 65),(R Z1637 u94 94),(R Z2483 u110 110),Z3690⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3993,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1093 70),Z1905,Z2808⟩,⟨⟨Z468,Z4078,Z468,Z468⟩,(R (R Z1292 u58 58) u154 154),(R u57 Z2072 57),Z3158⟩,⟨(R (R Z682 u94 94) u110 110),Z1494,Z2345,Z3390⟩,⟨(R Z894 u114 114),Z1698,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3899⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4021,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1144 71),Z1958,Z2843⟩,⟨⟨Z532,Z4099,Z532,Z532⟩,Z1388,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z730 71),Z1561,(R u43 Z2394 43),Z3496⟩,⟨(R (R Z973 u52 52) u148 148),Z1746,Z2692,Z3924⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3950 u27 27),Z35,Z35⟩,Z1013,Z1830,(R u50 Z2754 50)⟩,⟨⟨(R u1 Z383 1),Z4045,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1191,Z2005,Z2896⟩,⟨⟨Z596,Z4132,Z596,Z596⟩,Z1418,(R Z2273 u107 107),Z3309⟩,⟨Z786,(R (R Z1609 u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3974,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1056 u69 69),Z1879,Z2782⟩,⟨⟨Z442,(R Z4064 u27 27),Z442,Z442⟩,(R u57 Z1234 57),Z2045,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z633,(R Z4157 u51 51),Z633,Z633⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2330,Z3353⟩,⟨Z847,(R u1 Z1644 1),(R Z2487 u110 110),Z3746⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4003 u51 51),(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1105 u94 94),(R u6 Z1920 6),Z2815⟩,⟨⟨(R u43 Z478 43),Z4085,(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R (R Z1317 u89 89) u94 94) u122 122),(R u57 (R u43 Z2080 43) 57),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z695 7),Z1500,Z2353,Z3427⟩,⟨Z926,(R u50 Z1705 50),(R u123 Z2637 123),Z3907⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4027,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),(R u7 Z1968 7),Z2847⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4104,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1392,(R (R (R Z2166 u105 105) u110 110) u122 122),(R u123 Z3255 123)⟩,⟨Z746,Z1565,(R u43 Z2399 43),Z3517⟩,⟨Z978,Z1773,(R Z2697 u114 114),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3935,(R u1 Z15 1),(R u1 Z15 1)⟩,Z986,(R Z1797 u107 107),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4032,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,(R u7 Z1978 7),Z2862⟩,⟨⟨Z566,Z4110,Z566,Z566⟩,(R Z1400 u27 27),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3293⟩,⟨Z760,Z1572,Z2416,Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3957,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1034,Z1842,Z2761⟩,⟨⟨(R u65 Z405 65),Z4050,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1202,Z2023,Z2902⟩,⟨⟨Z610,Z4139,Z610,Z610⟩,Z1428,Z2283,Z3315⟩,⟨(R u1 Z795 1),Z1620,Z2469,Z3644⟩⟩,⟨⟨⟨Z164,Z3979,Z164,Z164⟩,(R u6 Z1071 6),Z1886,Z2794⟩,⟨⟨Z453,(R (R Z4071 u27 27) u51 51),Z453,Z453⟩,Z1274,Z2059,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u6 Z648 6),Z4162,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1486,Z2336,Z3378⟩,⟨(R u50 Z860 50),(R u1 Z1656 1),(R u50 Z2547 50),Z3823⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4011,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1124 7),(R u70 Z1935 70),Z2833⟩,⟨⟨Z506,Z4090,Z506,Z506⟩,(R u123 Z1355 123),Z2124,(R (R (R Z3208 u94 94) u110 110) u125 125)⟩,⟨(R u71 Z714 71),Z1537,Z2385,Z3469⟩,⟨Z937,Z1721,Z2678,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,Z998,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2736⟩,⟨⟨Z368,Z4036,Z368,Z368⟩,Z1176,(R u71 Z1994 71),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z575,Z4115,Z575,Z575⟩,Z1406,Z2261,Z3300⟩,⟨Z771,Z1583,(R Z2429 u107 107),Z3560⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3967 u51 51),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1041,Z1849,(R u50 Z2766 50)⟩,⟨⟨Z425,(R Z4057 u51 51),Z425,Z425⟩,Z1212,Z2034,Z2908⟩,⟨⟨Z618,Z4144,Z618,Z618⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2302 u61 61) u173 173),Z3320⟩,⟨(R u1 Z808 1),(R Z1634 u94 94),Z2479,Z3663⟩⟩,⟨⟨⟨Z190,(R Z3986 u27 27),Z190,Z190⟩,(R u6 Z1077 6),Z1895,(R Z2804 u114 114)⟩,⟨⟨Z460,(R Z4075 u27 27),Z460,Z460⟩,Z1281,Z2063,(R u123 Z3083 123)⟩,⟨⟨(R u70 Z661 70),Z4166,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1491,Z2341,Z3385⟩,⟨Z873,(R (R Z1687 u105 105) u113 113),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4017 u27 27),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1130 7),(R u70 Z1947 70),Z2838⟩,⟨⟨(R Z526 u107 107),(R Z4096 u51 51),(R Z526 u107 107),(R Z526 u107 107)⟩,Z1375,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z726 71),Z1549,Z2390,Z3488⟩,⟨Z950,(R Z1743 u114 114),Z2683,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3946,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1002,Z1827,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z377 1),(R Z4042 u51 51),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1186,(R u71 Z2002 71),Z2890⟩,⟨⟨Z579,Z4120,Z579,Z579⟩,Z1413,Z2269,Z3305⟩,⟨Z778,Z1589,Z2437,Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3971,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1051 u69 69),Z1863,(R u50 Z2771 50)⟩,⟨⟨Z434,Z4061,Z434,Z434⟩,(R u57 Z1223 57),Z2040,(R u57 Z2926 57)⟩,⟨⟨(R Z627 u69 69),(R Z4154 u51 51),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R (R Z2326 u110 110) u125 125),Z3328⟩,⟨(R u65 Z830 65),Z1638,(R Z2484 u110 110),Z3696⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3994,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1095 70),(R u6 Z1912 6),Z2809⟩,⟨⟨Z469,Z4079,Z469,Z469⟩,(R (R Z1293 u58 58) u154 154),(R u57 Z2074 57),Z3178⟩,⟨Z686,Z1496,Z2346,Z3415⟩,⟨(R Z896 u114 114),(R u50 Z1699 50),(R u123 Z2625 123),Z3901⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4023,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),(R u7 Z1962 7),Z2844⟩,⟨⟨Z538,Z4100,Z538,Z538⟩,Z1389,Z2158,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u71 Z732 71),Z1562,(R u43 Z2395 43),Z3500⟩,⟨(R (R Z975 u52 52) u148 148),(R u43 Z1748 43),Z2693,(R Z3927 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3952,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1019,Z1833,Z2755⟩,⟨⟨(R u1 Z386 1),Z4046,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1194,Z2011,Z2897⟩,⟨⟨(R Z601 u5 5),(R Z4134 u51 51),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1423,(R Z2274 u107 107),Z3310⟩,⟨Z787,(R (R Z1610 u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3633⟩⟩,⟨⟨⟨Z141,Z3975,Z141,Z141⟩,Z1057,Z1880,Z2783⟩,⟨⟨Z443,(R Z4065 u27 27),Z443,Z443⟩,(R u57 Z1235 57),Z2048,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u6 Z638 6),Z4158,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1480 u89 89) u125 125),Z2332,Z3372⟩,⟨(R u50 Z849 50),(R u1 Z1647 1),(R u57 (R u50 Z2493 50) 57),Z3749⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4004 u51 51),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,(R u6 Z1921 6),Z2820⟩,⟨⟨(R u43 Z481 43),Z4086,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R u57 Z2081 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z700 7),Z1502,Z2354,Z3441⟩,⟨Z928,(R u50 Z1707 50),(R u123 Z2638 123),Z3908⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4028,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u7 Z1973 7),Z2853⟩,⟨⟨Z554,Z4105,Z554,Z554⟩,Z1393,(R (R Z2167 u105 105) u122 122),(R u123 Z3256 123)⟩,⟨Z749,Z1566,(R u43 Z2401 43),Z3519⟩,⟨Z979,Z1775,(R Z2699 u114 114),Z3931⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
