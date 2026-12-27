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
private def s2450026 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 116559507521576) (lf 155655) (lf 155655)) (lf 129204361732267) (lf 14027432139) (lf 131407411994799)) (node (node (lf 1187977) (lf 15436775508) (lf 1187977) (lf 1187977)) (lf 3959857203) (lf 50583239802900) (lf 141304358904001)) (node (lf 50031738724379) (lf 16980074653) (lf 69825498701903) (lf 3277113)) (node (lf 123708011454621) (lf 5704851525) (lf 136904835670185) (lf 12080701492))) (node (node (node (lf 1122437) (lf 15436513332) (lf 1122437) (lf 1122437)) (lf 7315234853) (lf 7449862223) (lf 132507057856721)) (node (node (lf 84672462880915) (lf 138553498501216) (lf 84672462880915) (lf 84672462880915)) (lf 12282290327) (lf 123709622493337) (lf 3187075)) (node (lf 981886983818403986) (lf 35738356244511) (lf 1144037465621479630) (lf 3178833)) (node (lf 3020234789) (lf 127007083520195) (lf 129758144315562) (lf 16107233392))) (node (node (node (lf 6198790635083801870468) (lf 16912924796) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468967) (lf 62127843418185) (lf 2039991)) (node (node (lf 117108525703317) (lf 139654889193596) (lf 117108525703317) (lf 117108525703317)) (lf 101717107974313) (lf 122610245001371) (lf 3326221)) (node (lf 2214846487) (lf 35738356162593) (lf 141302345441441) (lf 11274616837)) (node (lf 127005338443943) (lf 128107668971721) (lf 8389501005) (lf 14227767313))) (node (node (node (lf 253959) (lf 123158187999296) (lf 253959) (lf 253959)) (lf 62126769446959) (lf 8855446076609906933904) (lf 69826438225983)) (node (lf 18143619768341) (lf 34088820293674) (lf 68725987057749) (lf 3178785)) (node (lf 14966841503) (lf 5570601027) (lf 7248560164) (lf 1884293)) (node (lf 97318121824393) (lf 120410282221763) (lf 62129856929839) (lf 102264782405656)))) (node (node (node (node (lf 9518817198302440767492) (lf 128654135607336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 15906513101) (lf 1974385)) (node (node (lf 1204243) (lf 138552693194836) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 14497259716) (lf 141304224751809)) (node (lf 10404368998033204142098) (lf 16980123821) (lf 6376087583) (lf 3350935)) (node (lf 8265006124671490523280) (lf 117111478853827) (lf 1117024664621220008) (lf 12483354682))) (node (node (node (lf 73735) (lf 138550545711156) (lf 73735) (lf 73735)) (lf 15906218155) (lf 16040730831) (lf 9445818464107210014928)) (node (node (lf 46732801122323) (lf 16644882552) (lf 46732801122323) (lf 46732801122323)) (lf 35737953542169) (lf 123709622395033) (lf 3260675)) (node (lf 6241361947) (lf 69823216705583) (lf 1843297) (lf 3342685)) (node (lf 95119098552483) (lf 1035941177349128326) (lf 68727060930667) (lf 17046683655))) (node (node (node (lf 368657) (lf 116560715481146) (lf 368657) (lf 368657)) (lf 11879702695) (lf 101553901283135817486237712) (lf 139654621610166)) (node (lf 7822122132367603810436) (lf 136902151184567) (lf 14698496154) (lf 3260687)) (node (lf 4228112411) (lf 35737886392352) (lf 1153045214564843680) (lf 1490949)) (node (lf 127005875298467) (lf 8560262138234951729288) (lf 132507057873101) (lf 15033171985))) (node (node (node (lf 9961593105864873607174) (lf 136352327729216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91882494649641645491191824) (lf 5704933395) (lf 69826371108926)) (node (lf 119307817394327) (lf 12819325083) (lf 68725718556749) (lf 3178789)) (node (lf 53328528793625) (lf 6644392003) (lf 15638257831) (lf 16107217008)) (node (lf 128104984289417) (lf 129207314800843) (lf 69826438324271) (lf 119856968712216)))) (node (node (node (node (lf 1335443) (lf 139649252048936) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 5436465227) (lf 62129789829168)) (node (node (lf 1812127763) (lf 128657491050586) (lf 1812127763) (lf 1812127763)) (lf 30789882757156) (lf 14295793812) (lf 141303956250817)) (node (lf 120407060603027) (lf 864793395117523100) (lf 8523603999) (lf 3162439)) (node (lf 6644129827) (lf 954873085387358340) (lf 495455339820105802) (lf 14228185172))) (node (node (node (lf 1122439) (lf 13423263816) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 14966972615) (lf 9445818464106941382832)) (node (node (lf 46732801187861) (lf 136355146301546) (lf 46732801187861) (lf 46732801187861)) (lf 66524279119897) (lf 1117015867454455960) (lf 3178761)) (node (lf 414348759850500116) (lf 106115691372719) (lf 53332622934048) (lf 3162479)) (node (lf 774711505958748292) (lf 43985364615176) (lf 7315742765) (lf 11275477032))) (node (node (node (lf 9887797121271134814212) (lf 128655343566906) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 132506252353743) (lf 1153058409375531192)) (node (lf 2080579607) (lf 136901614182553) (lf 68725987057755) (lf 3195157)) (node (lf 10805829787) (lf 17248559289) (lf 811075) (lf 12885426181)) (node (lf 1384489) (lf 58829979623499) (lf 139104396091597) (lf 15704342545))) (node (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 132504104607919) (lf 6107586627) (lf 141304358756543)) (node (lf 119309428072601) (lf 12953542837) (lf 105181121517887267174711324) (lf 3162411)) (node (lf 53330676293657) (lf 111063963566275) (lf 136905372803303) (lf 16912523388)) (node (lf 8560118005452542083208) (lf 1679437) (lf 140203907735787) (lf 131951596797976)))) (node (node (node (node (lf 73733) (lf 109963242962996) (lf 73733) (lf 73733)) (lf 3020251173) (lf 5302214727) (lf 132507192107217)) (node (node (lf 3025491222364862709779) (lf 15436873824) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 30789882642452) (lf 5503500310) (lf 9482770506747171700928)) (node (lf 120409073901723) (lf 1135009372759752860) (lf 140202833862863) (lf 3162443)) (node (lf 93469629776035) (lf 4899528771) (lf 131407411765419) (lf 1884295))) (node (node (node (lf 1122313) (lf 1884342) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 1712209) (lf 679987)) (node (node (lf 117108257235091) (lf 138554572243056) (lf 117108257235091) (lf 117108257235091)) (lf 66524279021593) (lf 423388948615282762) (lf 3195149)) (node (lf 10805813397) (lf 140200551866543) (lf 123710025179297) (lf 3252619)) (node (lf 96218610196643) (lf 119311039013061) (lf 7584194637) (lf 1491089))) (node (node (node (lf 1679533) (lf 139650460008506) (lf 1679533) (lf 1679533)) (lf 16040583343) (lf 132506252353737) (lf 1024092)) (node (lf 100615985504407) (lf 9150449853405299277976) (lf 51133398294557) (lf 3277079)) (node (lf 12819095707) (lf 9445602264933327044768) (lf 7315677221) (lf 14630821978)) (node (lf 252227970163572744) (lf 12175328513094859710530) (lf 1135039063399170220) (lf 17046683665))) (node (node (node (lf 139273) (lf 136352864600136) (lf 139273) (lf 139273)) (lf 132504104607913) (lf 51132995624981) (lf 1153061708313116862)) (node (lf 7969822186296669536392) (lf 12550840493) (lf 53332690034719) (lf 3178801)) (node (lf 123705863954585) (lf 5167947843) (lf 128108608430249) (lf 10200743943)) (node (lf 58827831877675) (lf 7315529805) (lf 132507192058063) (lf 98967321215016))))) (node (node (node (node (node (lf 286727) (lf 119858042454056) (lf 286727) (lf 286727)) (lf 102815948431523) (lf 13758980293) (lf 9372026984762366017742)) (node (node (lf 1319057) (lf 128657088397396) (lf 1319057) (lf 1319057)) (lf 3557187619) (lf 46734747664404) (lf 141304358772929)) (node (lf 50031738740763) (lf 12953493677) (lf 69825498701855) (lf 3309881)) (node (lf 123708011454617) (lf 5704884293) (lf 1117024664621465800) (lf 1490951))) (node (node (node (lf 1220741) (lf 128654940913716) (lf 1220741) (lf 1220741)) (lf 11879686315) (lf 14027448523) (lf 141303419347121)) (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (lf 855785096552431766) (lf 136903762026697) (lf 3195139)) (node (lf 1286173) (lf 69823350956091) (lf 1144037465621479582) (lf 3342673)) (node (lf 3557105701) (lf 127007486189767) (lf 130857655943338) (lf 16643981319))) (node (node (node (lf 7379382255801213173892) (lf 17047142526) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449600047) (lf 62128917192781) (lf 2089191)) (node (lf 117110136316053) (lf 101717107974297) (lf 14899962058) (lf 3162383)) (node (lf 4228128799) (lf 35738289111088) (lf 1153045214564909264) (lf 11275378728)) (node (lf 127005875314855) (lf 8560262142083443769540) (lf 8389500973) (lf 14228267092))) (node (node (node (lf 647175) (lf 15436611648) (lf 647175) (lf 647175)) (lf 62126769446957) (lf 696403) (lf 8523726942)) (node (lf 18143619768329) (lf 34088820293658) (lf 53332555767837) (lf 3211553)) (node (lf 8191210140627843104918) (lf 6644342851) (lf 6577225764) (lf 15704342533)) (node (lf 128104984289447) (lf 129206375243971) (lf 69826572574799) (lf 105563317338136)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (lf 129204361715875) (lf 15906480325) (lf 62129856946257)) (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 118761551593620) (lf 141304224686305)) (node (lf 102815008792731) (lf 16980123805) (lf 69825364451407) (lf 3178821)) (node (lf 2617548835) (lf 117111747289283) (lf 1925227) (lf 12885426183))) (node (node (node (lf 188423) (lf 139650057355316) (lf 188423) (lf 188423)) (lf 11879686309) (lf 13893198023) (lf 9445818464107210014896)) (node (node (lf 29139004497941) (lf 16913318012) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023605) (lf 136903761928345) (lf 3293443)) (node (lf 2214830101) (lf 69823216705567) (lf 53332690051105) (lf 3318163)) (node (lf 99517145063587) (lf 1646665) (lf 62129722712109) (lf 17046757502))) (node (node (node (lf 368669) (lf 119859250413626) (lf 368669) (lf 368669)) (lf 12819243183) (lf 114912858317001) (lf 2039929)) (node (lf 7822230220957683957892) (lf 101717107875993) (lf 122060489179290) (lf 3293455)) (node (lf 6375596059) (lf 12953575601) (lf 9445746397715736690848) (lf 1491077)) (node (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 132507057873069) (lf 15033573472))) (node (node (node (lf 1302663) (lf 138551351017536) (lf 1302663) (lf 1302663)) (lf 132503030849709) (lf 745555) (lf 69826371108926)) (node (lf 88520954912905) (lf 12550758555) (lf 68725718556701) (lf 3195173)) (node (lf 53330676293663) (lf 13356277955) (lf 16040911015) (lf 16643981317)) (node (lf 6789194545579406164104) (lf 129207314768067) (lf 13503521126143666798638) (lf 123155503644696)))) (node (node (node (node (lf 1597587) (lf 12215287860) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 5436465223) (lf 62129789599792)) (node (node (lf 3422740499) (lf 136354072559706) (lf 3422740499) (lf 3422740499)) (lf 30789882757140) (lf 6375923735) (lf 141303956119745)) (node (lf 120409073885339) (lf 1135012671697354924) (lf 123710025195727) (lf 3211591)) (node (lf 11208532131) (lf 954875284410613892) (lf 495455339820105770) (lf 15033171975))) (node (node (node (lf 1237127) (lf 14228570196) (lf 1237127) (lf 1237127)) (lf 1941677) (lf 16040714439) (lf 9445818463007429755056)) (node (node (lf 83417800140907063963435012) (lf 138554169589866) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737953443865) (lf 1794139) (lf 3211529)) (node (lf 10805813403) (lf 106115691372703) (lf 53332622835744) (lf 3285391)) (node (lf 810742502000967812) (lf 110514274869385) (lf 68726792478797) (lf 12080021521))) (node (node (node (lf 1286289) (lf 131953878499386) (lf 1286289) (lf 1286289)) (lf 16040452267) (lf 123709085556937) (lf 2072701)) (node (lf 10256524826167014998022) (lf 9150449853405433594024) (lf 53332555816989) (lf 3227925)) (node (lf 10805829783) (lf 12953460897) (lf 811043) (lf 12885991488)) (node (lf 252227970163589156) (lf 50033081278531) (lf 139104396091565) (lf 16107044881))) (node (node (node (lf 1695903) (lf 15436677192) (lf 1695903) (lf 1695903)) (lf 106114751766697) (lf 6107586579) (lf 17114718399)) (node (lf 6789122479188201341064) (lf 12953542829) (lf 1826911) (lf 3195179)) (node (lf 87045020344130017658339344) (lf 1613893) (lf 132506789404873) (lf 17046683653)) (node (lf 8560118009301034123400) (lf 5167996997) (lf 132507192090831) (lf 136349643374616)))) (node (node (node (node (lf 172037) (lf 116560312827956) (lf 172037) (lf 172037)) (lf 7315234859) (lf 6375989323) (lf 141303419363561)) (node (node (lf 10134659219) (lf 128657893703776) (lf 10134659219) (lf 10134659219)) (lf 12416622741) (lf 6308806678) (lf 9482770506747171569856)) (node (lf 120409073868947) (lf 1135012671294636188) (lf 140202833862815) (lf 3195211)) (node (lf 1351717) (lf 5302198343) (lf 130857723322570) (lf 15704342535))) (node (node (node (lf 40134926082057) (lf 15704965226) (lf 40134926082057) (lf 40134926082057)) (lf 4228243499) (lf 53331750412361) (lf 6577340466)) (node (node (lf 117108525670547) (lf 139654083887216) (lf 117108525670547) (lf 117108525670547)) (lf 11511056563710483300376) (lf 423388948615282714) (lf 3244301)) (node (lf 1319069) (lf 9371810785588751483038) (lf 123710025113761) (lf 3187075)) (node (lf 100616656707747) (lf 128107132035269) (lf 7584194605) (lf 12482723857))) (node (node (node (lf 918828892453732484) (lf 109964048269376) (lf 918828892453732484) (lf 918828892453732484)) (lf 8781505959783715651750) (lf 8265082710607389065360) (lf 17249050861)) (node (lf 711652314142883974) (lf 1531963) (lf 68725718605901) (lf 3195163)) (node (lf 14966579355) (lf 1597507) (lf 6644342821) (lf 15033171973)) (node (lf 97318121824421) (lf 113813212455107) (lf 1957999) (lf 17046839422))) (node (node (node (lf 270353) (lf 139651399532616) (lf 270353) (lf 270353)) (lf 7084346957107568115856) (lf 46734814781461) (lf 141304359002353)) (node (lf 7969822190145161576584) (lf 12550840477) (lf 6510338127) (lf 3211569)) (node (lf 123708011454623) (lf 5704818755) (lf 136905372803273) (lf 11274616839)) (node (lf 58827831894059) (lf 6241755205) (lf 132507192058031) (lf 12215189544))))) (node (node (node (node (node (lf 286739) (lf 123156577386536) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 15906480331) (lf 9372026984762366017710)) (node (node (lf 1450129) (lf 131955623329876) (lf 1450129) (lf 1450129)) (lf 3557187603) (lf 50583239688212) (lf 141304224751857)) (node (lf 50031738707987) (lf 12953493661) (lf 6376087631) (lf 3277119)) (node (lf 7084274890716363292816) (lf 97926090784102505085681668) (lf 1117024664621465768) (lf 1491079))) (node (node (node (lf 1351813) (lf 131953475846196) (lf 1351813) (lf 1351813)) (lf 11611234469) (lf 14027448519) (lf 141303419314385)) (node (node (lf 29138736029715) (lf 15705358442) (lf 29138736029715) (lf 29138736029715)) (lf 1515577) (lf 119311307448473) (lf 3219847)) (node (lf 2214830107) (lf 69823350956079) (lf 1144037465621381278) (lf 3195229)) (node (lf 3557138469) (lf 927851487757353094) (lf 1941613) (lf 16644104312))) (node (node (node (lf 7379454313395251101828) (lf 105565599039546) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4058562945784431853606) (lf 62128917192777) (lf 2089143)) (node (lf 117110136348821) (lf 106115288719529) (lf 14899962010) (lf 3211535)) (node (lf 6375612447) (lf 35738289111072) (lf 1013431976446263456) (lf 12080021509)) (node (lf 100617059360931) (lf 7969930299079227113608) (lf 110016824881924623630434348) (lf 14630469649))) (node (node (node (lf 385055) (lf 128655746220096) (lf 385055) (lf 385055)) (lf 62126769446953) (lf 6107603027) (lf 8523726910)) (node (lf 18143619751945) (lf 32438948806682) (lf 68725987057741) (lf 3277089)) (node (lf 1318945) (lf 5033746499) (lf 7248314404) (lf 15704563818)) (node (lf 128105521160359) (lf 129207314784459) (lf 69826572574767) (lf 109961363914776)))) (node (node (node (node (lf 1335431) (lf 136350717116456) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 1062963875027697860) (lf 62129856946225)) (node (node (lf 1812111379) (lf 123159932829786) (lf 1812111379) (lf 1812111379)) (lf 29140480991253) (lf 14497259668) (lf 141304224686273)) (node (lf 120407194837147) (lf 16980025517) (lf 69825364451359) (lf 3195205)) (node (lf 2885984291) (lf 117111747322053) (lf 61030211084363) (lf 12886007872))) (node (node (node (lf 319495) (lf 12483739706) (lf 319495) (lf 319495)) (lf 1450157) (lf 14966972619) (lf 8892402629997261095088)) (node (node (lf 46731190542357) (lf 17047535742) (lf 46731190542357) (lf 46731190542357)) (lf 31339638497305) (lf 1117015867454554312) (lf 3326211)) (node (lf 6241394717) (lf 11732417495893935505438) (lf 53332689952801) (lf 3309933)) (node (lf 99517413499043) (lf 43985364631620) (lf 8389501035) (lf 10200743953))) (node (node (node (lf 630813) (lf 123157785346106) (lf 630813) (lf 630813)) (lf 16040468655) (lf 123709085573321) (lf 17249018089)) (node (lf 1237015) (lf 101716973658265) (lf 53332555817045) (lf 3326223)) (node (lf 4228112407) (lf 12953575585) (lf 1153045214162190496) (lf 12482723845)) (node (lf 8486322024707362447494) (lf 8560262142083443753096) (lf 139104127639757) (lf 1884177))) (node (node (node (lf 1433735) (lf 139650862661696) (lf 1433735) (lf 1433735)) (lf 106114751783081) (lf 680003) (lf 17249067247)) (node (lf 119307280490633) (lf 105015911211163) (lf 105180088500219139439820828) (lf 3211559)) (node (lf 35736342732825) (lf 13624713411) (lf 15503777959) (lf 16644087928)) (node (lf 8560118009301034123428) (lf 1053955576194228418) (lf 13503584176538449985582) (lf 15436283928)))) (node (node (node (node (lf 1597603) (lf 102266661453876) (lf 1597603) (lf 1597603)) (lf 1053944579064430763) (lf 6376005711) (lf 62129655382064)) (node (node (lf 5570224147) (lf 138553095848026) (lf 5570224147) (lf 5570224147)) (lf 252230719546621972) (lf 6308905030) (lf 141303419248833)) (node (lf 102815008776339) (lf 1135012671697354908) (lf 140202833862875) (lf 3227975)) (node (lf 11476967587) (lf 954875284611965060) (lf 495455339819909162) (lf 15033491552))) (node (node (node (lf 1368199) (lf 14631223386) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 16040845519) (lf 811091)) (node (node (lf 83418980732527781374738436) (lf 139653681234026) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 66524816023593) (lf 52233044189211) (lf 3227913)) (node (lf 10537361557) (lf 105015911309487) (lf 53332488618016) (lf 3309935)) (node (lf 810742502202318980) (lf 128107668906183) (lf 68726792478765) (lf 12080783412))) (node (node (node (lf 1417373) (lf 136351925076026) (lf 1417373) (lf 1417373)) (lf 12819226791) (lf 132505178579145) (lf 8389492828)) (node (lf 87421443301523) (lf 9150449853405433594008) (lf 51133398294605) (lf 3277077)) (node (lf 14966595743) (lf 17248559281) (lf 7181459523) (lf 14227767301)) (node (lf 252224121671548936) (lf 58829979607107) (lf 1080994218401956012) (lf 16643981329))) (node (node (node (lf 1695919) (lf 128656283091016) (lf 1695919) (lf 1695919)) (lf 132503030833321) (lf 1744981) (lf 17114587327)) (node (lf 7969714099905612644488) (lf 12953542813) (lf 6510338139) (lf 3244331)) (node (lf 87046200935750735069642768) (lf 4899512387) (lf 132506789404841) (lf 17046741118)) (node (lf 8560118009301034107016) (lf 5436448837) (lf 132507192090799) (lf 138548666662936)))) (node (node (node (node (lf 303109) (lf 119858847760436) (lf 303109) (lf 303109)) (lf 3288703013) (lf 7449731147) (lf 132507192074449)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 12148056213) (lf 123709622493385) (lf 9482770504547611443392)) (node (lf 837756402579759250) (lf 1564735) (lf 140202699612367) (lf 3244363)) (node (lf 3557072931) (lf 12027628456416746422278) (lf 130857723322538) (lf 15704580202))) (node (node (node (lf 79790579942186610048679940) (lf 16107618416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449468971) (lf 62128917192783) (lf 2089209)) (node (node (lf 117110136283283) (lf 138555109113976) (lf 117110136283283) (lf 117110136283283)) (lf 11511308769138242289688) (lf 423388948615217178) (lf 3260685)) (node (lf 1286293) (lf 9371806279240076607646) (lf 141302345490593) (lf 3219847)) (node (lf 127004935774371) (lf 128107668906181) (lf 68727060930637) (lf 12885426193))) (node (node (node (lf 253969) (lf 116561118134336) (lf 253969) (lf 253969)) (lf 1450033) (lf 8855378520966094717072) (lf 17181941996)) (node (lf 819742003734659206) (lf 34638576115739) (lf 68725718605853) (lf 3244315)) (node (lf 12819095703) (lf 4765294659) (lf 7315431461) (lf 15033475168)) (node (lf 92919941079177) (lf 120410416455883) (lf 69826572574827) (lf 92369177608216))) (node (node (node (lf 401425) (lf 119860995244116) (lf 401425) (lf 401425)) (lf 8855301943827497320592) (lf 51132995510293) (lf 141304359002305)) (node (lf 7969822190145161560200) (lf 16980074677) (lf 8523620447) (lf 3309873)) (node (lf 106113677893785) (lf 46734412161093) (lf 136905372803241) (lf 11275395112)) (node (lf 10994520702001000833058) (lf 7315497029) (lf 140203907735727) (lf 102265856147496))))) (node (node (node (node (node (lf 548883) (lf 15436415016) (lf 548883) (lf 548883)) (lf 129205167038635) (lf 14027432133) (lf 9372026984762097385646)) (node (node (lf 1712273) (lf 136353669906516) (lf 1712273) (lf 1712273)) (lf 3959840803) (lf 119311307415701) (lf 141304224751841)) (node (lf 10404224882845128286226) (lf 16980123829) (lf 8523604059) (lf 3309887)) (node (lf 8265006124671624773776) (lf 112713432342723) (lf 1117020816129196200) (lf 12482723847))) (node (node (node (lf 1613957) (lf 136351522422836) (lf 1613957) (lf 1613957)) (lf 1417387) (lf 14966989007) (lf 141303419314353)) (node (node (lf 46731190509587) (lf 16108011632) (lf 46731190509587) (lf 46731190509587)) (lf 35737953542185) (lf 136904298930377) (lf 3227907)) (node (lf 1946378261) (lf 69823350956063) (lf 1144036915530023070) (lf 3277149)) (node (lf 88253503491431971867082756) (lf 1035937878814244998) (lf 7584194667) (lf 16912539772))) (node (node (node (lf 237585) (lf 109963645616186) (lf 237585) (lf 237585)) (lf 11879702699) (lf 101553310987325458780586000) (lf 1892535)) (node (lf 6641530511650192507012) (lf 106115288719513) (lf 122060489179290) (lf 3244303)) (node (lf 2080595991) (lf 292768064398032928) (lf 1153045214564909216) (lf 12080685108)) (node (lf 127005338427555) (lf 8560226109437932765320) (lf 139104396091627) (lf 14630920282))) (node (node (node (lf 647199) (lf 131954281152576) (lf 647199) (lf 647199)) (lf 91882494582086001678942224) (lf 5704933443) (lf 8523595838)) (node (lf 119307280507029) (lf 279255615845777434) (lf 68725987057693) (lf 3293473)) (node (lf 35736342749209) (lf 6644359235) (lf 16040927463) (lf 16107044869)) (node (lf 128104984289445) (lf 129206509461699) (lf 69826438324303) (lf 116558433779736)))) (node (node (node (node (lf 1597575) (lf 138549740404776) (lf 1597575) (lf 1597575)) (lf 129205167022243) (lf 1695823) (lf 62129789829200)) (node (node (lf 5570207763) (lf 15436824666) (lf 5570207763) (lf 5570207763)) (lf 31339638464533) (lf 118761551593620) (lf 141304224555201)) (node (lf 102814874558611) (lf 16980025501) (lf 8523604047) (lf 3342661)) (node (lf 3422855203) (lf 918844288368394372) (lf 59930565173291) (lf 14227767303))) (node (node (node (lf 581639) (lf 12886392896) (lf 581639) (lf 581639)) (lf 1417381) (lf 16040714443) (lf 9445818464107209818288)) (node (node (lf 46732801155093) (lf 131957099724906) (lf 46732801155093) (lf 46732801155093)) (lf 66524279119913) (lf 1117012018828214424) (lf 3350935)) (node (lf 6241361941) (lf 11732696719070832476190) (lf 53332622934096) (lf 3342701)) (node (lf 99517413531813) (lf 43985364631560) (lf 7315742797) (lf 11274616849))) (node (node (node (lf 630829) (lf 15436562490) (lf 630829) (lf 630829)) (lf 11745452199) (lf 132505178595529) (lf 16712016089)) (node (lf 1677910035) (lf 106115288604825) (lf 53332555817037) (lf 3178773)) (node (lf 6375858207) (lf 17248559295) (lf 876643) (lf 12483338298)) (node (lf 8486322024707295297670) (lf 1663051) (lf 139104127639725) (lf 1884305))) (node (node (node (lf 1695879) (lf 116561655005256) (lf 1695879) (lf 1695879)) (lf 132503030849705) (lf 679955) (lf 17249067231)) (node (lf 119309428007061) (lf 104466155389082) (lf 105181121531399715726917660) (lf 3309863)) (node (lf 53330676293661) (lf 13624729795) (lf 1071984270166769830) (lf 16912449541)) (node (lf 8560081976655523119240) (lf 1053962173398212802) (lf 132507192090855) (lf 128653061865496)))) (node (node (node (node (lf 873787397950718084) (lf 105565196386356) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944578930204834) (lf 7449747535) (lf 141303419363565)) (node (node (lf 5570256915) (lf 139652607492186) (lf 5570256915) (lf 5570256915)) (lf 29140413874196) (lf 6308904982) (lf 9482770506747171700960)) (node (lf 120407194820755) (lf 1135012671697289372) (lf 123710025195679) (lf 3342663)) (node (lf 11476983971) (lf 1630279) (lf 486447590205374506) (lf 1884167))) (node (node (node (lf 1630343) (lf 15033876576) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 8781650092566125297862) (lf 811059)) (node (node (lf 99516071190675) (lf 136355548954736) (lf 99516071190675) (lf 99516071190675)) (lf 66524816023577) (lf 51133398278171) (lf 3178765)) (node (lf 1286299) (lf 105015911309471) (lf 141302345490649) (lf 3342703)) (node (lf 1324083581831888902) (lf 119310502125705) (lf 8389533805) (lf 1490961))) (node (node (node (lf 1679517) (lf 138550948364346) (lf 1679517) (lf 1679517)) (lf 16040452263) (lf 132506252353741) (lf 1024108)) (node (lf 100615582834835) (lf 9150449853405433495704) (lf 68725718605909) (lf 3162391)) (node (lf 10671579287) (lf 17248559265) (lf 7315677253) (lf 14228168788)) (node (lf 252227970163589128) (lf 12175256455500821782594) (lf 1135037413930401964) (lf 16644186232))) (node (node (node (lf 927837191354318982) (lf 131954818023496) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607917) (lf 51132995625029) (lf 140203773386943)) (node (lf 7969822190145161576596) (lf 16980123835) (lf 69825498701915) (lf 3309867)) (node (lf 106113677910169) (lf 46734412128323) (lf 136904835915977) (lf 139271)) (node (lf 1400875) (lf 6241787981) (lf 140203907735783) (lf 139648178307096)))) (node (node (node (node (lf 565253) (lf 123157382692916) (lf 565253) (lf 565253)) (lf 7315267629) (lf 7449731143) (lf 141303419347177)) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (lf 101167217803412) (lf 136904298930389) (lf 3162371)) (node (lf 981886983952629915) (lf 35738356244527) (lf 140202699612319) (lf 3342667)) (node (lf 29140078370853) (lf 113812943986883) (lf 1071986469458493610) (lf 16107044871))) (node (node (node (lf 110512261243017) (lf 16644489336) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 53331750395977) (lf 2040039)) (node (node (lf 99516339658901) (lf 139654620758136) (lf 99516339658901) (lf 99516339658901)) (lf 106115288719541) (lf 423388398255423514) (lf 3293453)) (node (lf 1302559) (lf 1581121) (lf 141302345441489) (lf 139269)) (node (lf 100617059377319) (lf 128106595131529) (lf 68727060930605) (lf 13422362641))) (node (node (node (lf 385041) (lf 119859653066816) (lf 385041) (lf 385041)) (lf 35737416622121) (lf 8855446076609906966672) (lf 2089087)) (node (lf 1253401) (lf 34638576050203) (lf 53332555767885) (lf 3277083)) (node (lf 14966579351) (lf 5033730115) (lf 7248560196) (lf 1884165)) (node (lf 128104447402149) (lf 129206509478091) (lf 62129856929871) (lf 12215058456))) (node (node (node (lf 663569) (lf 123159530176596) (lf 663569) (lf 663569)) (lf 8855301943827363070096) (lf 50583239802948) (lf 141304358904033)) (node (lf 1269787) (lf 16980074669) (lf 6510338079) (lf 3211577)) (node (lf 123705863938201) (lf 5167980613) (lf 132506789159081) (lf 12080021511)) (node (lf 10994736874783114616866) (lf 7315628109) (lf 131407411994831) (lf 105564391079976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x230e41782ab1025 0x231641782b50ff5 0x3ea463c2ab105d 0xdb42cd48c98596) (w 0x233636280689197 0x1a4351873d0d89 0xe0443848cf8012 0x234e2db865691a3)) (q (w 0xfa446ac51d0985 0x173c2e6805a91af 0x1a7c39d86b68b9f 0x236e00488d980a2) (w 0x1ae234fc69f0011 0x1b1446ec0510d4a 0x8cc202805a91bf 0x173a470c59d0b46))) (q (q (w 0x69446c48e38602 0x234443f48d98012 0x23961bd855e91a3 0x1972473c11b0989) (w 0x169c2c948e9880a 0x154400448eb8a9e 0x158a352c6a50d46 0xa0414848ed8702)) (q (w 0x23c6232848291df 0x1b1c38ac7390e29 0x7400d829491e7 0x196247bc28111eb) (w 0xc2402d48f989a2 0x23f627b866691f7 0x23c247fc4f30ccd 0x1222478c01f0036)))) (q (q (q (w 0x118c24149018716 0x241600f801b1207 0x198a483c27906b1 0x107c33149098bc6) (w 0x13f4333490b892a 0x1b6e39e86da921b 0x243e03481090d8a 0x244633384210cc9)) (q (w 0x16a489c38d0911 0x13cc33149158ba6 0x246620b8662922f 0x1da48dc5010a66) (w 0x24143aa491d84aa 0x24562e889148eab 0x195248fc6470ebd 0x18e424149218b6e))) (q (q (w 0x249622285329247 0x1abe03486af0d99 0x1c12366c4151231 0x1a419686c90e66) (w 0x1c1648f8748865b 0x24663b5863f0ebd 0x198a48fc4f50a61 0x12a42a549278bb6)) (q (w 0xb3c0c180fa8a97 0x1744185805a9253 0x18c2495c65d0ba6 0xc2c47d492d8bf6) (w 0x24ae346892a91f7 0xc4e18a80550625 0xc561b684030725 0x1cd238cc73b0e31))))) (q (q (q (q (w 0x1a42f586cb0e56 0x24c61c0855e925f 0x1a7a499c0af0525 0x138432a469f8d42) (w 0x24d605784808d43 0x24c235bc6b700a1 0xaac47749378b4e 0x24ee05789029273)) (q (w 0x183a055c0ab0525 0x237c034493d888a 0x1a8a49fc16f11bf 0x191c3dc46a38e7a) (w 0x169c2af47cf8f9e 0x19724a1c54f1283 0x16b432b46858d0a 0x16bc1c1855e928b))) (q (q (w 0x11a446d49478a9e 0x1a2c32e494988ce 0x130a4a6c5a51297 0x11b434f494f89e6) (w 0x254e1bf855e92a3 0x198a4aac4450c29 0x25662ee895789fa 0x19724adc54f0ac1)) (q (w 0x118c240495d8cf6 0x258619188fc92bf 0x18ea4b1c5dd0cc5 0x5a4299496588c6) (w 0xb2616487b882d3 0x14ba4b3c31d0ccd 0x118c23f496989ea 0x25b61c0847e92d7)))) (q (q (q (w 0x24da4b7c2650c21 0x118c24b49378a9e 0x25ce0d1829492e3 0x14ba4bac1a30521) (w 0x2bc14a4977888a 0x23ce479806892f3 0x18ba4bdc5a50abd 0x30c07e4927924e)) (q (w 0x25fe303859a92fb 0x158a4c0c0cd092d 0x13d424b49838336 0x11ac24b498588d6) (w 0x1b1e3638068930f 0x19924c4c5a712b5 0x11944b6498b8646 0x263e2ed8664931b))) (q (q (w 0xd624c8c5db0b35 0x214041831d0592 0x11140b885348593 0x26561c083ac9327) (w 0x99430a4997888a 0x1b2439986d89333 0x1cc236cc06901a6 0x9c24847318e76)) (q (w 0x4f448a499b8046 0xdb41f6499d8046 0x1b0e39d86c287db 0x13224cfc2810c75) (w 0x153c45249a1826e 0x2696140882c9347 0x212a4d3c22d0621 0x26364248847131a)))))) (q (q (q (q (q (w 0xcea48ec0351239 0x16418849a982c2 0x104c24a49ab80ae 0x26be2888666935b) (w 0x16a4d8c4e70cb1 0x130c119813711d2 0x1542ea49b3898a 0xc8c41749b580ae)) (q (w 0x1c424dcc665136f 0x4dc47047118e76 0x116431849bb85de 0x10e41e249bd8d2a) (w 0x191c44049bf86e6 0x270e27b86629383 0x19524e2c4530a89 0x270441949c789a2))) (q (q (w 0x272e01f80f29393 0x32a4e6c1950365 0x220a4e7c09d026a 0x12ac32849d18b4e) (w 0x1cf438646518b02 0x1a8e35180088e1b 0x18c24e9c4e50ca9 0x21f24eac62b0812)) (q (w 0x190c2c149d789a2 0x276e31a855e93b3 0x141c4eec46b0929 0x14439586be93bf) (w 0x278609782928d7f 0x140c33349e38cb2 0x279e21c853293cb 0x1962361c6c300d1)))) (q (q (q (w 0x172c02d49e9825e 0x16cc02849eb8b92 0x1cf435c86570b6a 0x26c42f380690d8a) (w 0x1b1601f80fc8d73 0x166a4f6c03f0795 0x18ca4f7c3e90bfe 0x18c24f8c62b0852)) (q (w 0x12ba4f9c435084e 0x12be2a485430306 0x19924fac3e90985 0xfc07d49f78bba) (w 0x5c4154834493f3 0xc56013831493f7 0x273a1f6c40307d9 0x940d849cf8046))) (q (q (w 0x6ce01281b28363 0xe3a1cac0270729 0x9c1c9438f804e 0x72e01a81ca8727) (w 0x61a0e7c035039d 0x940da41878106 0x9f6042827c836b 0x73206ec03301b9)) (q (w 0xcc06d41cd806a 0x10e018804281b7 0x1020c4c0830311 0x20c0c240418062) (w 0x9fe042827e830b 0x32a042c08504f5 0x8c06440cb8046 0x8e01180c68193))))) (q (q (q (q (w 0x117a063c08708b9 0x21c22d427b810e 0xc6018804488b7 0xe9a013c0270721) (w 0xdc1d24045806e 0xe9601b83a88723 0x27321d3c08708c1 0x6c05943a9844a)) (q (w 0x112603f84488167 0x111a00cc0190079 0x7c1c2403d80fe 0xe76017839c870b) (w 0x34a0dbc02d036d 0x740d340d38056 0x2d600d80b4834f 0x5ca0bac07b02e9))) (q (q (w 0x1f4133417380f6 0x9a603e826884cf 0x22223c2d10ca1 0x1aa4004445d8d4e) (w 0x1186355800888bf 0x142004c6ad0011 0x1aec02846518d7a 0x14636080508d4f)) (q (w 0x1a2354c6c900d1 0x1cec36b40698d96 0x1ab639d86f08d57 0x1baa35dc73d0da1) (w 0x1cf437946bd8e7a 0x1b2639e871a8d83 0x1ad2365c73d0e49 0x1ce436946b58e72)))) (q (q (q (w 0x117639c845c8da3 0x194222fc73308bd 0x1ccc35446518e66 0x1b4e39586e68d53) (w 0x1a2230c72b08c1 0x1c2400440698e56 0x14638480508013 0x5a019c033002d)) (q (w 0xd400b406f80de 0xde01b8016806b 0x5a035c06b002d 0x1e2400b406d80da) (w 0x1b9e3be80168daf 0x5a375c799002d 0x1e7400b46f18f02 0x1c263d580168de7))) (q (q (w 0x5a38dc7a5002d 0x1e9c00b47258f2a 0x1cce3c280168e57 0x5a39cc78d002d) (w 0x1e8400b473b8f22 0x2e0058076802f 0x1da006c00d00ed 0xa400c400f801e)) (q (w 0x84021401980f2 0x10601080408087 0xea2010c0210061 0x1d3c36b4025804a) (w 0x1de3a186e68063 0x1bc21d4c7610dd5 0x1d9437946d78e8e 0x1bae3ba87088dcf))))))) (q (q (q (q (q (q (w 0x1c92378c76d0e35 0x1dc439546f38eba 0x1c6e3a587328e13 0x1cea392c7530e71) (w 0x1da400b472b8eae 0x166c11485a2802f 0xa0415389748453 0xa7c11781b08e67)) (q (w 0x23ba39dc0bd0e73 0x8a42ec473d8346 0x15c08e45d98b36 0x1cee008873a8e9f) (w 0x17661b6838b0bb1 0x1f7a3a9c2230b39 0x82159c7fb0566 0x57c06d40218102))) (q (q (w 0x1bc03585248103 0x148c03985208ecb 0x148e03885248a43 0x22ba3b4c4350c0e) (w 0x157a3b8c5b70b5a 0x1e06373877d8a9e 0x1e164d185ad0abd 0x4723c4c77d1169)) (q (w 0x258c41d478d82b6 0x16b445a4791907a 0x26dc33347898f12 0x8a41084795905a) (w 0x1e6603a842d0b46 0x16723cec9eb0b35 0x6623d0c20f13d6 0x7623d2c25304ae)))) (q (q (q (w 0x20ea01dc2b90076 0xae43ef47a78b5a 0x251437347ab8ff6 0xee41de862c939b) (w 0x110c21e88de8773 0x27fe10789ba93fb 0x280621384310795 0x280e44f84d11125)) (q (w 0x281645184f5112d 0x281427e85071119 0x281e157873c940b 0x28263fd82af1025) (w 0x282e3ff82af102d 0x282c15a82ab0ff1 0x233435d80b29417 0x107c095808d01c2))) (q (q (w 0x120429884bb092e 0x20742668465092a 0x206c40f877f0f66 0x22c2a988ce8d77) (w 0x107c23f848106be 0x133425c84970c76 0x1dec401846b092a 0x1cf440288010f5e)) (q (w 0xca435d828111ee 0x283633386630656 0x199c08183290d75 0x133423289c30976) (w 0xabc40d881f103a 0x23420888ce8d77 0x12e42a885530a5e 0x133431d84810976))))) (q (q (q (q (w 0x1ebc333832b0652 0xa04235877b0e82 0x201440087f91006 0x233235dca0d0d76) (w 0x104412187f98db6 0x4ac0468147020e 0x125c333852f0a62 0x270c24084bb0972)) (q (w 0x1eec42584cd08ca 0x1aec42688490f0e 0x5cc09284ba8d77 0x14c436686a90dca) (w 0xab423284cd0a5e 0x199c195832911de 0x5ca092c7330346 0x49441347bb8dc2))) (q (q (w 0x1e8c3ea889310aa 0x1aec443889f101a 0x2164503882a824b 0x49235dc8bf1022) (w 0x25d2092c6bb140a 0x190c40346bb855e 0x190c4104975940e 0x190c427497592ea)) (q (w 0x22a24bac12512ea 0x49609289750c86 0x137c4bac38308fd 0x283e3208834941b) (w 0x10641ce80090e2d 0x2a424a8419805e 0x12e42a885530702 0x18ec478847f12be)))) (q (q (q (w 0x284626684650502 0x284e0b986510dc9 0x226250ac5a50cb9 0x28145088a178c7e) (w 0x286631f88069423 0x173a508ca11141d 0x220c50dc65d0616 0x1f0c31d854f143b)) (q (w 0x217443e846b0eae 0x284440088890e66 0x19044094a118502 0x28862a98418943f) (w 0x288431d82870831 0xe041bd8105092a 0x119423f84bb0972 0x207c3a2881d099a))) (q (q (w 0x10665028a111036 0x1b72508c37b0739 0x18ec083828308ba 0x125424b8a21028e) (w 0x1fe63fc8106828f 0xdec05880a9028d 0x257c25d84b90756 0x1334232898d08fe)) (q (w 0x1d343c388151096 0x281420c884d1092 0x18ea092c1250c7a 0x286c44d81478a9e) (w 0x1ccc140841990c2 0x1d743e58805103e 0x1ec29947879142 0x1ee450d484b80fe)))))) (q (q (q (q (q (w 0xab447747b98e96 0x1ee441d498d82e6 0x21b23dcc641136e 0x1dd43ed88b51436) (w 0x153c39987b91447 0x289631f88aa8f73 0xab405a47b98f72 0x134c14b88ef0116)) (q (w 0x4044c64a278502 0x1b9451384bb0a62 0x198c20f86a90daa 0x534425802f0652) (w 0x11ac3dc863a931b 0x1ccc51147b98502 0x18ec2a7890d1447 0x2302513c28108d6))) (q (q (w 0x1ee63dc8a27121a 0x2862513c9631015 0x41446d47b98f72 0x28a6191890c820b) (w 0x153c4118a1b102e 0x287a515c7b50e8e 0x283c23587870f72 0x1ccc23584188f0f)) (q (w 0x1d743e58805111a 0x263424b44198502 0x11d43dcc667092a 0x263639981a30c6a) (w 0x1db43eb8a1b1161 0x68c39987b8943f 0x286c51487fe8f73 0x26343d887431012)))) (q (q (q (w 0x288c408498d8a9e 0x286c399885e9447 0x1d6440187c71122 0x28142a78a23131a) (w 0x11ac31d44198832 0x237a3e3c2810eb3 0x224a448c32b0652 0x10643e388030d76)) (q (w 0xd9422e44198502 0xca416e86c7097e 0x125c333841f029a 0x18ec1438289092a) (w 0x20742358a2b1386 0x207c3a2877f0f66 0xb7650284191056 0x158446685af11b9))) (q (q (w 0x230423587b88833 0x22544508829101e 0x11d4502878705ba 0x2552092c2db024a) (w 0xa9c1a142dd84ca 0x133424046bb84ca 0x1c2e388870a8f0f 0x7640eb818b036d)) (q (w 0x67e0cf82908317 0x14ba0ecc2650685 0x10fe2678265887e 0x1c463e6879711bd) (w 0x199a3dcc32b0ccd 0x144397481d8646 0x11cc22e472f8b8a 0x263640e881688e7))))) (q (q (q (q (w 0x270e23384690d3d 0x24d626684651269 0xa5431a847b0ac5 0x67e140819e9447) (w 0x137c46e4a2b855e 0xdb44d04a2d89c6 0x128c205838f00b6 0x8cc4cd848d0922)) (q (w 0x268604e878c8947 0x4f402d88e90992 0x8cc4cd89b30946 0xb2448644a38cba) (w 0x8cc16d80530622 0x10b41f640538cba 0xb6c02984a2945f 0x22144b18a1c80a7))) (q (q (w 0x1f0c399885d1256 0x26cc32e4a1d8eae 0x28c627e8a1c9367 0x2002487c23d121d) (w 0x222a029c0531462 0xb6c02987db0946 0x2022029c125144a 0x1ffc50d892b144e)) (q (w 0x26cc27986670646 0x1242251c99b0f62 0x23a420584c91342 0x15924d0c30b11f6) (w 0x258c45b4a278346 0x28ce39e84a29463 0x26cc49584f31461 0xa9c3eb8869143e)))) (q (q (q (w 0x266c2518a33055e 0x287427989b28947 0x1d5e40087570f86 0x10662a785e90831) (w 0x1f0e2dc84430c1d 0x22fa251c4a30ead 0x128e2518811140e 0x21043abc6471155)) (q (w 0x3c00580349337 0x14c251899a943b 0x2c41494053824a 0x202250fc2810947) (w 0x5ac1a24a319436 0x202c2ee8a309467 0x28c63a187b11256 0x1d2a51ac2050b39))) (q (q (w 0x17744334a378c82 0xe042b24a3990ca 0xc8c31f88629477 0x28fe27e8a3d8cce) (w 0x1e42520ca371255 0x28dc50d4a438c82 0x29065208a43148b 0x13f452082c90ccd)) (q (w 0x190441d4a41947e 0x15842a78a370b9e 0x68c32e85a50616 0xb84054890e946f) (w 0x140450f829305c6 0xc8c33286670a06 0x12cc3d7877b0ffe 0x1b342974a478502)))))))) (q (q (q (q (q (q (q (w 0x23bc0d18a469493 0x119c1bb847e948f 0x11a4054848086ef 0x28b41bb845d1497) (w 0x1b0c36388cd0d6e 0x140c280832906ef 0x28c450f86630cca 0x1d043d781a5033a)) (q (w 0x18ea516c8ef0ef6 0x8f446f436386c6 0x8e412081d2949b 0x291c39e8a2c949f) (w 0x291e1c08482945b 0x22c2528c6471151 0x197445b85cf0bba 0x1f5c3b6830b1256))) (q (q (w 0xa9c43484fd0cc6 0x1db65168a41055e 0xb7c296813113f9 0x198c23b847b034a) (w 0x250c2b088eb0c1e 0x173c404854f0c76 0x24ac32e880b0b4a 0x1ebc140830b1462)) (q (w 0x1ec43a1877b0e82 0x282c48683290656 0x2904516876d101a 0x173c0a388b485bf) (w 0x1f6c3ba830b0cba 0x1ccc436452d88c6 0xb7c40882810a5a 0x22f2029c053024a)))) (q (q (q (w 0x1cf440742df944a 0x14b415782de8a5b 0x65c108452d901e 0x119c23486a2832f) (w 0x11a619189fa88cf 0x226a029c0530a59 0x226a296c89d0bba 0x197450d85a512b6)) (q (w 0x1d0e3e5875d0346 0x20143a1873310c1 0x25c2029c0531142 0x154c352474389fa) (w 0xf5c36488cc8d4b 0x16444b1837b0836 0x153c2ee8943128e 0x286c2d288251046))) (q (q (w 0x1dfc259865d1256 0x205c3da87470f66 0x20a419583290646 0x20923aec81f121a) (w 0x208a3b6c8230bba 0x26844d947758a9e 0x26cc279898d0cba 0x1ed4414875d1036)) (q (w 0x494029882b0e8e 0x1404524405385b6 0x1d1e2708658824b 0x242a3aec41f0929) (w 0x50c298477f8a1e 0x1b340b985328f63 0x23723d9c6e3119a 0x14043d947cb8b86))))) (q (q (q (q (w 0x67e0cf88dd119a 0x2462378091092d 0x1f5e017802b0935 0xc8c194832b033d) (w 0x190431f8838833f 0x163e2c781fe8fb7 0x1b342728a130a65 0x1f2a485c501024a)) (q (w 0x1ecc32c865709ca 0xc8c194832b1362 0x13f43ea87a30ed6 0x28b621d85329343) (w 0xab615782ad1341 0x23324d0c0530e7a 0x125a485c8dd1216 0x2682518c08b08de))) (q (q (w 0x88448549a18fb6 0x26c432b88ef09ca 0x1dec3a087af0cb2 0xb940ce81fe9483) (w 0x1b7c35686b90212 0x13f432886b70cc6 0xa4c2728221014a 0x19644d8865711de)) (q (w 0xca419582811482 0x1dec3a087af0646 0x125404a80d28d5b 0x1f2c3d940958936) (w 0x13f43bd87410f5e 0x196432b84e51362 0xc8c069c3290656 0x1ae625986ad0562)))) (q (q (q (w 0x2032132c4e504c9 0x26843fd86b90c82 0x3437846b980a6 0x19941108a4c8de3) (w 0x139414088ef05c2 0x1da3d9c6590cae 0x1ae448647cb801a 0x13b432887268d73)) (q (w 0x2686320889e89db 0x290641b873d055e 0x20124d0c9a1106d 0xeba35cc6b91482) (w 0x20421d7c43b0736 0x22fa21dc6b90e7a 0xabc520c8430c82 0x10ee35c88110876))) (q (q (w 0x14c4361812b0f75 0x199a35cc84b024a 0x200a25ac2e3096a 0x200e40287bb91f2) (w 0x292621d80530e7a 0x275a526ca030cb1 0x10ec52649d789c2 0x293652482af00a6)) (q (w 0x14c52688f9141d 0x292415789a10876 0x14e21d80531006 0x2c007800d0dad) (w 0x5c41a2443b8f6a 0x200e200845a8f6b 0x2082507c5c30cad 0x29364098a498c8e)))))) (q (q (q (q (q (w 0xca4466405380a6 0x191c4034a538656 0x295e14080aa94ab 0x20fa52cc3ff11b9) (w 0x27f42994a5194a2 0xfec5134a5b82e6 0x1fea52ec8dd07fe 0xa4a52fc8070c8e)) (q (w 0xc8c14086b98d72 0x298633383290656 0xb84054814b121d 0x52e140829305c6) (w 0x20dc487c6471131 0x278614089e094c7 0x299624680a30525 0x299e3cf868d0f15))) (q (q (w 0x1aa44f086e514b5 0x278435c4a5b94c2 0xc8c194832b0502 0xcac52d46b98cce) (w 0x178c33383230652 0x2740114a5b8cc6 0x10642f54a61826a 0x29a603487350346)) (q (w 0x246c24d80e112e5 0x198c1408a69083e 0x23dc51583290656 0x199c42582af14ae) (w 0x29742974a6994ce 0xca419589fd14a6 0x212c52d4a5d9096 0xabc3eb88f71456)))) (q (q (q (w 0xb40d181d48faf 0x199c2f18a5d0052 0x295c47b8a2b0cc6 0xfec2974029855e) (w 0xc8c0148a68805b 0x1aac04a40298cce 0x107c48d81730dc2 0xfdc29841d58cc6)) (q (w 0x1b940b986e18a66 0x212c0cf81d50d52 0xca419588f70d72 0x199c1918a67055e) (w 0x5cc35486e4833f 0x13f4014819e83ab 0x14c01487d700a6 0x56c264402989fa))) (q (q (w 0x266c0148a5e833f 0x134c08084ba8053 0x298c0148a508d53 0x25dc09685328053) (w 0x110c29746b9888a 0x138c058895e8dcb 0x140c4d887b28faf 0x12cc35686671222)) (q (w 0x1eec3bd87410f5e 0x199a356c0290e7a 0xabc27e82b101a6 0xa4329869b067e) (w 0x2012069c6ad00a6 0x2032069c0d3140e 0xab433346ad8e7a 0x2034356889f09fa))))) (q (q (q (q (w 0x130a014c0d30052 0x191c43140d3833e 0xab604682e6833f 0x67a173c5a710c9) (w 0xb6c33387950646 0x1aee19186ba8d5b 0xe72356c4fd0d59 0x1ccc433473d86ce)) (q (w 0x1ab634486ac8e83 0x266a3d9c4630929 0x1ab601480530d5a 0x1eee46986411079) (w 0x191c3e648f78d22 0x27f603f89fc9337 0xa402988f70d59 0x1ab6236849480a7))) (q (q (w 0x14e0148053147d 0xa20c8c1910b1d 0x1242014c053142e 0x4bc29840538146) (w 0xe64356458f82de 0x285e2aa845c91ef 0xff622183fd0c1d 0xa44088a071481)) (q (w 0x28fe53084909457 0x100c1c74a5b898a 0x1224533c36d14bb 0x28ae5158a4c94d3) (w 0x1ada2dfc5bf0cad 0x1992535c9b104ca 0x191c4204a6d8bca 0x29c650388b694df)))) (q (q (q (w 0x2992539c19f0f29 0xac24c4a658942 0x191c453402f805e 0x281c5284a75907a) (w 0x20c043854894ef 0x21e1948a6c8107 0x29e603f807d0c25 0xf253dc5a70c1d)) (q (w 0x29dc52f4a7d8e42 0x29fe4b188a494bf 0x1a4c33382c91489 0x297c5158a251486) (w 0xdbc21583908593 0x22e435d886a8857 0x297c1648a3c9487 0x13cc0418a368593))) (q (q (w 0xc42041ca250d26 0x197409d86938466 0x1aec42f4a258a8e 0xb6c51246bb8a0e) (w 0x31a42fc68709e6 0x4ec26385490846 0x26ac1198311026e 0x217c25386bb0cba)) (q (w 0x13cc16d86870e82 0x28ac16480831486 0x118c400408394be 0x129e0c185468593) (w 0x20e52f80831431 0x1a1e26d84dd1121 0x29c235dc4410c1d 0x20c3dd808311a6))))))) (q (q (q (q (q (q (w 0x1eee469880a8e83 0x217e0c6821903fd 0x20e04187410f75 0x18ba3ddc46d0c75) (w 0x26c011427784ee 0x12ee23284ba9433 0x51a512c4570a99 0x142c3314a3788d6)) (q (w 0x1e41d887be947b 0xdcc244407980fe 0x3400780328f7f 0x291614282929487) (w 0x53c4664a5f814a 0x154c141863a94e3 0x23660ce88d89503 0xa42541c1550309))) (q (q (w 0x2a1e2b08a858c6e 0xbba544c1510a89 0x89c18d4a8b844e 0xdac1d24a8d85de) (w 0x2a460578482951f 0x16a549c1130991 0x197417f83010816 0x2a5e205865c952b)) (q (w 0x2a66186830f00b5 0x61a54dc1a512b5 0x10b4264415582aa 0xe0c1bd88da953b) (w 0x166a54fc0b111b7 0x18d42414aa18b8e 0x15442a9869e9547 0x2a9e0d18560954b)))) (q (q (q (w 0x256a554c18306b1 0x155c23f495b8346 0x11f414a4aab8c76 0x2abe2ad8482955b) (w 0x1672555caab0ca9 0x6941484ab1841a 0x6fc19882a29567 0x2ade2228534956b)) (q (w 0x198a484c50f1211 0x257a55cc5e30a02 0x4ae1a2812d0256 0x2aee1fa83f712d5) (w 0x279255ec2b11265 0xc8451949e58656 0x2afe28f84c29467 0x1ec2560c4e11241))) (q (q (w 0xd7c1eb44ff89fe 0x2b0e27486548f63 0xfec32a4ac58b82 0x1b0a563c5c1144e) (w 0xe6c24a4ac98bce 0x8341774acb8a1e 0x2b3e0b78344959b 0xd240978ab704cd)) (q (w 0xd0a025c04b0526 0x135c32c421d843a 0xe045518930956f 0x8fc11a83429547) (w 0x50c0a28666846b 0x130c21a859a8287 0x12662318498828b 0x2b461f485f30b35))))) (q (q (q (q (w 0x1d82569c4e112d5 0x141c33347618c8e 0x2b5e19388de95ab 0x158a56cc507092d) (w 0x23b256dc3750aa2 0x2b760d189730c6e 0x131256cc46b15b1 0x137432c4adf823a)) (q (w 0x2b8e14482e095c3 0x2b9623584f50929 0xa624f3c9e70789 0x18642a44ae7834a) (w 0x2ba628389628c33 0x1d2a575c5071039 0x1804558474b8ec2 0x2b760578adc8ec3))) (q (q (w 0x2bb60ce82830529 0x15ba577c68f1435 0xdec46c4af18bde 0x13f429748d98706) (w 0x1444193866895e7 0x2bbe3a58aee95eb 0x2bde38d86470751 0x198a538c41514e1)) (q (w 0x8941084af98a0e 0x2bf609b811c95f7 0x9f23dac2b70f69 0x129407a4aff845a) (w 0x238e3a588e29603 0x23822e7c74b0b9d 0x1d2c02d48e18e96 0x24ae3a5892a80b7)))) (q (q (q (w 0x245247dc74b11f5 0x1d2c4f549158e96 0x26ee3a589ba93d7 0xd201bc74b006d) (w 0x1d2c03740358e96 0xce3a5803280df 0x1e72035c74b00d5 0x1d2c3b2479d8e96)) (q (w 0x1b63a5806c8ecb 0x1e824ffc74b13fd 0x1d2c50d47a18e96 0x28763a58a1c9437) (w 0x290a4d9c74b1365 0x1d2c54c4a438e96 0x1d2e3a58a949533 0x237a356c35d0d59))) (q (q (w 0x4f40114a9584c6 0x5bc27185309607 0x110c26f8af2960b 0x2a7654e84c48887) (w 0x1592579c5591509 0x1532583c01f003a 0x2332584c4590d2a 0x199448881430472)) (q (w 0x14ae29583449617 0x150a4a9c5c112a5 0x173a586c459093a 0xc0448a4b0f861e) (w 0x4a43fc4b118cba 0x1fe625f84b90292 0x11ca589c2870c75 0x156431d447188e2)))))) (q (q (q (q (q (w 0x29b611b8a6c88e7 0x198c24a841f0739 0x1abc39b4b1589fa 0xbe417d805a962f) (w 0xbee10785a085f3 0x164252ec8cb14b9 0x9e43154b198b4e 0xf2c54783cc9637)) (q (w 0x158c31b8294951f 0x2c7e061848c963b 0x3f407d809b01b9 0x2c8e08d84c89643) (w 0x19524f4c9e90531 0x170432a4b2589b6 0x18363068342964f 0x248a594c21f0685))) (q (q (w 0x248e1588933015e 0x130a499c3cf0985 0x2abc4bc4b2b87d6 0x1054210860e965b) (w 0x1d76210875c965f 0x2cc60688511092d 0x2a524c7c31d131d 0x260407d4a9584c2)) (q (w 0x13a41be847e9303 0x2cce275865886fb 0x199c59ac14d092d 0x2ce62d28656966f) (w 0x2cee26e84db11b9 0x25f259ec0530525 0x4b41a2497d8942 0x2d062e3865c967f)))) (q (q (q (w 0x7d40f981930365 0x2d162dd86b69687 0x140c5a3c3270ccd 0x28b62808a2c9693) (w 0x2d2e1ff83f90a69 0x8a4edc9db08fd 0x178c3074b4d8026 0x2c5c2f64b4f887a)) (q (w 0xd2411b82668bdb 0x30c3624267868a 0x123258bc2cd094a 0x83c2ce4b51894a) (w 0x6c60ca81b096a7 0x30c5aac2cd053d 0x8e008802296af 0x230249fc16b127d))) (q (q (w 0x28725acc8890e86 0x1f3c48e4a1d801a 0x2c0078724923b 0xea25adc7cf001a) (w 0x1f3c006800b001e 0xf2421283cc96bb 0x6560ca8afa884b 0x6420cbc24f032d)) (q (w 0xb1455a41918436 0x1fe03f8a708437 0x2882127c4350f31 0x153c58c436986d2) (w 0x1c463af87108f33 0xa20eac07b03a9 0xa2c04140298cbe 0x236600e88d88107))))) (q (q (q (q (w 0x18123a0c65f0e81 0x16a301c60300ea 0x2a6a302c7cf026a 0x162c3c24a218b62) (w 0xa614580288f0b 0x1d02041c65f0105 0x1f3c50e474183a2 0x7ca538c257143b)) (q (w 0xfc0fa4a9b807e 0xf2c2038392956b 0x2c661d28afb8792 0x34007800b0e11) (w 0xc542614b5f8f9e 0x108c200827a96c3 0x21fc26b888c96c7 0x2c521488d93ae))) (q (q (w 0x27c08e49d78f9e 0x2d962db88529487 0x24ba5b3c1a30ff9 0x198c25c8243083a) (w 0x10c448e4b698cce 0x2db60de81f096d7 0x14ec0c089eb0c5d 0x88c042453b8f9e)) (q (w 0x2dbe06a806a8447 0x1b12211c4231005 0x15fc31942d185a2 0x2dc60ac84c49007) (w 0x2dc254dc57f1535 0x4e40c24b7182c2 0x290e0ab8a4296e7 0x84a5bac10d0989)))) (q (q (q (w 0x286a1f3c01507ce 0x1972344c7cf0d12 0x842587c7cf161e 0x3c0184b7784a2) (w 0x2de63e7800d0016 0x16842cd82530421 0x124424e838e96f7 0x3c3e54b7d891a)) (q (w 0x185c30c47cb8f9e 0x1f3c2e7859c8c2f 0xbe63e782f88c33 0x1bc63e7800f0de1) (w 0x6ca154c2a914bd 0xdc2b74b7f845e 0x2874005800f001a 0x1f3c4714b818f9e))) (q (q (w 0x173e3e785ce91c7 0x16a470c7cf11c1 0x1f3c021405b8f9e 0x1063e780408087) (w 0x23ea495c7cf1255 0x1f3c48a48fb8f9e 0x26763e7899c922b 0x26ea4f5c7cf13d5)) (q (w 0x1f3c00749bb8f9e 0x2e3e7800a801f 0x1e72006c7cf0019 0x1f3c4ff479d8f9e) (w 0x1e863e787a093ff 0x26ca50dc7cf1435 0x1f3c54c49b38f9e 0x1d2e3e7874a9533))))))))) (q (q (q (q (q (q (q (q (w 0x2c42577c7cf15dd 0x17d400547cf8f9e 0x24444974b118be6 0x1a2c3e7492f8cca) (w 0x2e1633d87ce9707 0xc045c3c2ff00b5 0xbd4179805a9713 0x1896312854685eb)) (q (w 0x1962105c20b0019 0x244428688cd1676 0x2cee04385bf0cce 0x1a1e2df86870cb1) (w 0x1a1c5c5c5e31479 0x174454c46879676 0x89c10a4b3b8cba 0x25a62668968842b))) (q (q (w 0x2a0e2a68a830a85 0x2e363f782b710c9 0x2e3e3ef82b7105d 0x87c585812d14b1) (w 0xd0c1a286570cb2 0x44c1f2805a94b3 0x1e1a585c4c50986 0xc0c02d478788ca)) (q (w 0x17a45644b91860a 0x2e4e137862c9593 0x6125cac4a10919 0xfac5bd4b978276) (w 0x2c00786ea9733 0x2e760b888a29737 0x12225cfc26d03d5 0x6fc1514ba18a6e)))) (q (q (q (w 0x5c446982669747 0x2e9e37e8266974b 0xf1a33dc67b1675 0xad40ec4ba9862a) (w 0x41608081049757 0x2db22a5c4590a95 0x10041b84b6d8356 0x13225d6c387078e)) (q (w 0x7ca5d7ca9d07da 0xd625d8c2790aea 0x2ed61368bb38662 0x2e6a512c6951449) (w 0x7244564b9b801a 0x15c02c83188393 0x55c04f80dc976f 0x16c1f2879c813f))) (q (q (w 0x2eee3218b5c9773 0x2ef641289431045 0x2efe45c89431165 0x22125e0c4e108fd) (w 0x6625e1c8831286 0x153c2b145698ad2 0x2f1e4d18562978b 0x26244594bc98336)) (q (w 0x197417b869c9797 0x2f3e53f8788979b 0x250645c89411165 0x2f4632081cd0331) (w 0x22645e9c9591149 0x22ec27e889c97ab 0x2f6627e889897af 0x2f6e46084fd1141))))) (q (q (q (q (w 0x29fe4538a7f1159 0x2f764558bcf114d 0x2f7e042869b0c5d 0x230233fc67f0a85) (w 0x2f6433347898f12 0x2f8e2d68aa697c3 0x1e1441181a31011 0x1e225f2c9a30ac6)) (q (w 0xba454e4be78cce 0x2fae18a84c897d3 0x15c5f6c11d0991 0xc5400880150726) (w 0x21225f7cbe900e6 0x24ec3f84bf188c6 0x22125f9c885104a 0x19140e64bf588c6))) (q (q (w 0xa0417141cd8332 0x2efc3b8855e97ef 0x2fee1de848c97f3 0xe3c02b811d1539) (w 0x1cc5f480150022 0x2ffe09a811c97fb 0x2142600ca2b109d 0xa442b87fd17c6)) (q (w 0x2a745ff848c9807 0x2ff41de80730022 0x2fb25f4cbe917de 0x5642634bed8022) (w 0x15c5f68bef82c2 0x2fb600a8393062a 0x94612c82510b39 0x2ff645389431149)))) (q (q (q (w 0x30163338bc51169 0x82427981990336 0x22d44a188ba980f 0x22e2605c6671813) (w 0x30363b888b30b4e 0x301a607c4f317cd 0x584006891d0672 0xdcc18a82fb0986)) (q (w 0x2fb65f68be9063a 0x954603c2090331 0x66c18e8c0484ab 0x15c08e8bae980b) (w 0x1c400a8011071e 0x12345ff8bae9823 0x2fb40088c11077a 0x2dc4006825100e2))) (q (q (w 0xdcc6024bed97d2 0xce41f684c309e6 0x2fa45b8800d04aa 0x101c1c7425597da) (w 0x95219cc57b0c5e 0x2fa45b8800d04a2 0x15c02c831684ab 0xeec203839497d3)) (q (w 0x1dc63b88656872b 0x18bc18e8671181d 0x92c12c839506e6 0x2ffe04e8bfe97db) (w 0xdcc602c31d1815 0x130c5f6867509e6 0x19c432e4bed862a 0x18bc34585249823)))))) (q (q (q (q (q (w 0xe5418e83731816 0x13cc125825900ea 0xc545f684c31822 0x1a34317424b80e2) (w 0x2c3a7839297db 0x302e264874f801e 0x304e18a8c1191aa 0xdcc6098c0f0985)) (q (w 0x304e18a8bef063a 0x304618a8bef1821 0x10d4602834b17d9 0x2fac3a784c309e6) (w 0x92c6098c110676 0xc545f7839506e6 0xd2e463883e8497 0x1d3e37385ad0f01))) (q (q (w 0x231e3738943002d 0x92c18a82e90991 0xdb45fd838e8497 0x5645ff84c30806) (w 0x2fb61258beb975e 0x30161dd840708b5 0x256a5f6c67517d9 0x215c3fe88150b5a)) (q (w 0x12324adca2b10a2 0x1492608cbaf17fe 0x303c5f54c1380ea 0x2fb4125831d06e6) (w 0x2d9e5b3881497d7 0x19c429b8c130675 0x12341de8a670986 0x2ebc32e8bff069e)))) (q (q (q (w 0x92e1258b7117d6 0x19c61f6836d00dd 0x2fae34d862f0b05 0x92e12582e9175d) (w 0x230440787411051 0x1db4415474190ae 0x2084041884e8edb 0x2c2168b228107)) (q (w 0x239c33884c2885b 0x2fb633386ea8ce3 0x302a607c2590b35 0x93c2614c0b862a) (w 0xc545f78c0f1816 0x20ac1408292849f 0x9441254c0f90b2 0x299c5ff8bfa84a3))) (q (q (w 0x166a609c4c3098a 0x19d46094a5d94ba 0x954125824f16e2 0x47402a8b7a8ceb) (w 0x2fb260aca670992 0x19d418e8c150712 0x954125824f16e2 0x2fec52e467589e6)) (q (w 0x2c54e843517fe 0x93c5b88c130cea 0x93e12882550496 0x1b233ac9f50015) (w 0x181a4fac2591196 0x2fb252ec57b0aee 0x10d40078bed89e6 0x130c4fa859b0cee))))) (q (q (q (q (w 0xc7418a8bef1646 0x19de127824b04aa 0x2c2c10386730b39 0x1baa339c24b049e) (w 0x81c339859d131e 0x95459588e71616 0x2eea339c24f0496 0x2dc433982510a3a)) (q (w 0x132417685a0931f 0xe245f642ed94ce 0x92c12a831d05da 0x93c3398251085a) (w 0x92e4c7867716e2 0x157a127c6551281 0x303432a42519346 0x93e606824e84ab))) (q (q (w 0x3c006800b0e9d 0xacc43442ed96be 0x28403542b39416 0xa7a339c15d02b2) (w 0x66403646778586 0x2506160829e8e9f 0x21624c7c4631111 0x15fc1c749f59456)) (q (w 0x2eee4b58bc296bf 0xe3a5f6c9431105 0x17744524bef8af6 0x68c5e24bfb914e) (w 0x9bc337862e982b 0x130c08e800b0bfa 0x101c26488d5157e 0x299c1c7858700ae)))) (q (q (q (w 0x1d1c44d4c178c86 0xfb260cc7851106 0x306e2618c1300e6 0xdcc60c4b6196c2) (w 0x2d8428f8c111156 0x145433f4c198c86 0x3076005811c8cff 0xbb628e851f05d9)) (q (w 0x306260fc2710c5d 0x305c1de83bb0cfe 0xc8c432467f92ba 0xc8c4354c1990a2) (w 0x299c2614c2190ae 0x20ec3d3877c9847 0xef41dd8542984b 0x30a66128840984f))) (q (q (w 0x30ae45587851149 0x22aa616cc251155 0x161a617cc190f0a 0x30aa618cc290c8e) (w 0x30c61b98c310aea 0x2f7c15182bf12b5 0x149403a84350396 0x1e34521815b0022)) (q (w 0xc54264805700b2 0xdcc3c44c338726 0x208415f8c2e986b 0x1e345d74c3797ce) (w 0xa8c0c9829f018a 0x256c39d87650102 0x268c6018c368103 0x20458f895a8e77))))))) (q (q (q (q (q (q (w 0xdcc6198c350e76 0x15cc2bf8c2d09e6 0xdcc61883bd0776 0x2065b0867f0496) (w 0x1cee2ed86631159 0x9bc0df821704b6 0x13243c68c1d0022 0x145c27986470b0e)) (q (w 0x164614851307da 0x92c1b9838f00ae 0x85e33f8b610102 0x249a4adcc2f17cd) (w 0x30744ad869504e2 0xe4c264805709e6 0x145c289878907da 0x15cc28b8c1106e6))) (q (q (w 0x20410b83bd0776 0xa8a040c67f16c2 0x161c160894103be 0x1e5442141df8c8e) (w 0x26ac04e81df042f 0x15c495878d1486 0x92c533838f0992 0x2045b084f30cfe)) (q (w 0x68458288908f13 0x201c427889910c6 0x1f343cb875f1102 0x199c4958c19178a) (w 0x13240ad8525081e 0xdcc1c9831507e2 0x56c5ff41a189e6 0x256e5d7848d124f)))) (q (q (q (w 0x15fc4ad81a11159 0x1e241de85730cfe 0x2044a5808116c2 0x226c60c890c8103) (w 0x19fe4d288128343 0x2743c4ca3500d5 0x26962628c130c0a 0x19bc31782470445)) (q (w 0xf9418a848d134a 0x2042f8859b0b3a 0x305c2bf83bb077a 0x1674006821097cf) (w 0x9dc317851f04e2 0xeec5f386810cf2 0x17c412588d7182e 0x281c21d46798102))) (q (q (w 0x2c3e58b790de2 0x1bc60088b7a8877 0x130c3c6c4c90f1a 0xe4c18a805700b2) (w 0x161c2f7859a8f97 0x249c26448d794ce 0x20740184be78986 0x16c51a86eb0e4a)) (q (w 0x1b2018c0c5017a 0x1c9602d82110176 0x82c39282010875 0x2d6a601c59d0062) (w 0x17d45cd8b79103a 0xe3460984f31806 0x1f2c2468be707d2 0x20446b83bd0cf2))))) (q (q (q (q (w 0x145c0188c0096b7 0x722018c9a509e6 0x255c43041c99316 0x213a601c86d16f3) (w 0x6b40cc8c030392 0x21344ab8858835b 0x27403581ad1456 0xe342628c270c0a)) (q (w 0x3140d6805a8393 0x28ac3318858835b 0x2f40d687649823 0x72427985171822) (w 0xc42ed85990c36 0xe342468be716b6 0x235c2b983bd0f96 0x166a018c6790102))) (q (q (w 0xc432441ad862a 0x19e404088d70ae6 0x45c3c4805a8063 0x1e3461141c9821a) (w 0x15fc02b80590806 0x204018859996be 0x1e260af80a08063 0x2d723c6c20b0b39)) (q (w 0xfa43c687250402 0xe342ce848d17ce 0x235c2b983bd035a 0x245c60941ad8102) (w 0x17d42f98b9b1816 0x19e404081ad0bb6 0x2c220d6c0810b32 0x2e44600459982f6)))) (q (q (q (w 0x2d7c1de85730b32 0x6b406983e514ce 0xc601886790102 0x2ffa040ca2b1059) (w 0x306c5d7848d0a3e 0x19e63238c28835b 0x302e2c28b5b86e6 0x306a608c42f07d9)) (q (w 0xc4605495b92b6 0x9c2bc82509817 0x2762128cc0d06e6 0x6b612881ad077a) (w 0x3024128cbfb0cc5 0x13845e7889c93b3 0x2f0c5df89a3049e 0xb2c151424f89e6))) (q (q (w 0x86c0df86991506 0x93c2898c1d0c92 0x130c26480d31486 0xc5402b83bd0af2) (w 0xdcc1c98027072a 0x30945df41ad835a 0x256c1de85830c8e 0x92c6058373035a)) (q (w 0x2f0444d41ad8062 0x157c3be86351106 0xc542618515177e 0x2dea127cc0d06e6) (w 0x1642d080d30416 0xe564f78393062a 0xe3424685671349 0x16242c283bd072a)))))) (q (q (q (q (q (w 0x15924adc1ad0062 0x1d045158b6716ca 0x1d9451a805a8e83 0x123405e80c50ace) (w 0xdcc4ad86430e82 0x16141de8395071a 0x1d060d680310b12 0x15c300815b1839)) (q (w 0xe3c611859b0992 0x256e2bc89ef14ce 0x2d9632b85b7114d 0x256c0188bc19156) (w 0x1aa3a0c1ad0e82 0x8042ce4bc3822e 0x302e0388606979f 0xfa42468c13134a))) (q (q (w 0xb3c0c34c178986 0x662580cb0101f2 0x5446094c1b8352 0xef41dd83150a8a) (w 0x145461184c3098a 0x30be15887de9853 0x30c62618c130629 0x167410087250919)) (q (w 0x1c6a619c6010f1a 0x30d6005800d0c8e 0x16241de838d1866 0x144c018839512b6) (w 0x30de0d687411862 0x94e2cd82530b41 0x1e342ce82010e49 0x123439d825307ca)))) (q (q (q (w 0x2d74129831516ba 0x144c61b8583077a 0x1d046148c3109e6 0x2a220d6c031035a) (w 0x308c26283bd0776 0x6b63a081ad0a2e 0x20f2100c4e11131 0x3022392c83b1286)) (q (w 0x190c323873b8f22 0x2d84279803106e6 0x2764337865c8e83 0x13cc01883730e82) (w 0x2e8a3a0c1ad16c2 0x190c29249d98582 0x27bc1ca8c1316c3 0x26c01943958e82))) (q (q (w 0x23ec337869c9747 0x1f2c1c6865d1826 0x6b401883950b06 0x1bc408e43958e82) (w 0xc5402b80590992 0x10ea378c7410726 0x2a64289895b1866 0x14dc2468be707ca)) (q (w 0x1d041ca8c130cba 0x303a21dc1ad0de2 0x29c40f582a50cc6 0x10ec2c286190bb6) (w 0xefc116822f044e 0xf94533805b1532 0x12340518be7027a 0x304c29b84f30a26))))) (q (q (q (q (w 0xe5461486f10cba 0xe560d680310e82 0xf9428f866d1349 0x123432e807307da) (w 0x34c18a8a67077a 0x131221dc1ad072a 0x10ec34e85171512 0x23ec1de83bb0cba)) (q (w 0x34c1f683e514ce 0x6b4018839500e6 0x120c097847e8063 0xe5642587c8835b) (w 0x1d12169c2d301e5 0x17c40e4443b91ea 0x2afc262840307da 0x7fa28fc51f00e6))) (q (q (w 0x19b617282e30476 0x1bc6309821f0c1d 0xfb23a0c1490211 0x1f2e26284c90a3a) (w 0x1674538874f0c0d 0xfa428984c28e9f 0x256e116831891eb 0x269641582ab10d9)) (q (w 0x1d3a544c4fd1099 0xfa40a2474f8416 0x2afe0608b94828b 0x1522609c0c10919) (w 0x7240a8861b0c3a 0x2132614c517098a 0x300e601898b12ae 0x131a618c4631115)))) (q (q (q (w 0x218a0abc15f02ae 0x199c619c84f0646 0x226c5698882986f 0x128458f4c399166) (w 0x211c191885a9877 0x80610088aa987b 0x1ccc4104c3f9102 0x289a399c80710c6)) (q (w 0x18f40184c418b6e 0x94c0a2897e9887 0x31160398bfe92ff 0x311e5f38baf07da) (w 0x3034624c6571155 0x15ec621831512fe 0x25fe01880270aee 0x2a0a041c0831159))) (q (q (w 0x2c7c1dd8c0d8c9a 0x25fc24f848d018a 0x25fc1c68b910062 0xc462185810106) (w 0x312e5338be68107 0x25fc24f848d0106 0x15ec62540838062 0x25fc24f848d0106)) (q (w 0x15dc62540838062 0x25fc24f848d0106 0x1da451a40838062 0x20c6218c170eca) (w 0x1234062805b017a 0x311c4bf838d077a 0x30041de897f091a 0xc42c08c430106)))))))) (q (q (q (q (q (q (q (w 0x193c5f3848c8107 0x25fc041876994ce 0x1d429140838062 0x20c2bd87688a47) (w 0x36a041c03112fe 0x18fc04140db82ae 0x193432e40838062 0xc601880830ed3)) (q (w 0x20e2cd82530c0d 0x322f8c5f11771 0x28c2414607980e 0x300628a84c292ff) (w 0x301e08c8517098d 0x30ac60bc2fb0751 0xc418a82fd1646 0x7143034c4386e6))) (q (q (w 0x9243174c47801a 0x312e00686070f4a 0xc54626c5670b35 0x8242b3825a989f) (w 0x231c628c00d038e 0x9fc34c8c270a26 0xbc42bc857306e6 0x2c8c6038c4f049e)) (q (w 0xc417e824b062a 0x310c2b9839300b2 0x2b04379424f804e 0x9fe39580170e12) (w 0xe4e5fc854f1871 0x15cc127827f05f6 0x2c8c17e83731886 0x93e0138031062a)))) (q (q (q (w 0x2c8c1d482fb17f9 0x9c127857b0aee 0x9e018831506e6 0x93e28985371895) (w 0x160c13fc38d05f1 0x9bc14d81ea8aef 0x15ee0d5800d0372 0x308c06985130752)) (q (w 0x9fc53385870086 0x123405e8b1f0aee 0x6ac0de86068e57 0x1c244698016918f) (w 0x308c0698513118e 0x2f413f8a670b12 0x9c17e872b091a 0x9c45414bfd8062))) (q (q (w 0x144c628800d0c4e 0x34c20386470e36 0x15cc533838f1846 0xc4125872b17fa) (w 0x123405e80c5163e 0x1e9c32b471b804e 0x2fac0f182a30e57 0x22ac2c382f10536)) (q (w 0xbec46a843501b6 0x34c20385770af6 0x130c1c680430b0e 0x2f438d82f90806) (w 0x92c17e8b1f091a 0x1d920f1c031004e 0x1c243c286e70be2 0x16420184c303c6))))) (q (q (q (q (w 0xbf41b9857705f2 0x123405e80c50062 0x1c920f1c71b004e 0x2d822bbc64705f6) (w 0x34c1b9857700de 0x2f413f8c2314ce 0x123438d803103c6 0x235c33c4577804e)) (q (w 0x78c13f85770aea 0xc417e802706e6 0x77c600864883c7 0x30ec5338b2301b6) (w 0xc40f183bd090e 0x1b9a2bbc24b004e 0x1bac4a186631322 0x15ee2c488c7002e))) (q (q (w 0x66c6128bc51165 0xbc416b424f849e 0x15d446b824f0e72 0x77c2bb85150af6) (w 0xdcc61d80db0a26 0x34c59182fd0496 0x13cc1c7840714ce 0xef401884871846)) (q (w 0x1baa06dc02703c6 0x12c20efc5db0cc6 0x268c4c1858716aa 0x27bc5b0424f982e) (w 0x2f7c2c442d781a6 0x15dc0d58b548aef 0x159c292807505e2 0x34c17e86430962)))) (q (q (q (w 0x15dc4e687088aef 0x101c06d824f05ae 0xe3c6118b2300b2 0x78c1de848714ce) (w 0xc417e802706e6 0x101c1788c0c81b7 0x30ec018827f071e 0x36c24f848d018a)) (q (w 0xbc404240c5804e 0x10d42be864d0672 0x164069852500ea 0x18f417d8bdd071e) (w 0x9fc61184f314ce 0xc401382fd018a 0x18f43b280db06e6 0xc406d827f1846))) (q (q (w 0x9c24680bd018a 0x36c32780db0c7e 0x31610782ee804f 0x1b1a06dc695095d) (w 0x310403b41e3942e 0x93e36b8709002e 0x1b9a0f3c1e704b5 0x1de36b8077182a)) (q (w 0x9fe30381c70019 0xb5e1b986470e49 0x15a203bc37300ed 0x1640da807705d6) (w 0x299c1c78baf1646 0x9c16b85730aea 0x77c2cd40778062 0x239c12741df9646)))))) (q (q (q (q (q (w 0xb5e09e848c849f 0x100c18a820700b6 0x13cc2b381df0b3a 0xdcc2c483bd049e) (w 0x1dc3218031004e 0x15e45338c4c83bf 0x16a0efc07703be 0xbfc2cd83010806)) (q (w 0x1dc01881df0ace 0x15cc2ba88d683bf 0x3408c82ee849f 0x1d8412781df041e) (w 0xc4125807713de 0x100c089805a80ef 0x7320efc4c3098a 0x77c1f6820300ea))) (q (q (w 0x301462541cd8986 0x73428e85150cde 0xea20e6c0310a3e 0xc43388a2f1646) (w 0xbfc5fc420380ee 0x93e4d1837303be 0xce64d1837317f1 0x248c24fc9430fdd)) (q (w 0x3d441f8bf317da 0x1914257c09f177a 0x16c0c3838d0196 0x145419c82ff05ee) (w 0x160c1de83bf049e 0x4403b802706e6 0x1f2c08981190406 0x8bc0e643398062)))) (q (q (q (w 0x307a0e6c03103be 0x30b21dfc5fd0d02 0xc6c135825b038a 0xbb42fe8209077e) (w 0x25743e5811306e6 0x92c2c383bb039a 0xc41018077004e 0x9bc12d41c58672)) (q (w 0x342fe82090372 0x7142bf8a6711aa 0x92c3e581190672 0x2efa0e2c2030062) (w 0x311a0e6c3730ee2 0x3432481b903ce 0x16141758bcd0a26 0x34c26481cd0c06))) (q (q (w 0x80c0e2824f145e 0x736125803100ee 0x15fc17f8be51155 0x9c1b98c2303be) (w 0x79e0e680770062 0x195c104c5ad1149 0x1dc135c8ab049f 0x158c0d1880685db)) (q (w 0x9c1b989a31042 0x6e412d433980ee 0x1be40b782668777 0xaac19386c30e22) (w 0xefe3cb889910c6 0x88433188210486 0x199c03c85630abe 0x145645688a91346))))) (q (q (q (q (w 0x189c1dd800d081e 0x1d2c1758b830c36 0x15fc5af83f11256 0x34c176833903a2) (w 0x79c2798a2f0992 0xc4013824b06e6 0x182403b81c50406 0x1e9400641c5839a)) (q (w 0x239c11783a913fe 0x130c1f480770496 0xc458584c50232 0xbac2d041cd838a) (w 0x10b2101c4c903cf 0x16c09e83a90f12 0x3141778207041a 0x80c20182030982))) (q (q (w 0x1dc018824b039a 0x15c41d44077838a 0x297453340c59646 0x123409e8a8c838b) (w 0xc5453382f5077a 0xc401384030982 0x1da401882030496 0x7142ce41cd80ee)) (q (w 0x1d3a036c3e900da 0xfa4018806d04fe 0x8bc31e840317de 0x1314585811905d6) (w 0xc40e688e70986 0x16a43c0406d80ee 0xdcc3738709002e 0x28bc0628a2f1646)))) (q (q (q (w 0x3163488c4a802f 0x6d4062807517a1 0x2fbc02c84070636 0x44c069857d0ae2) (w 0x5c51784c905d6 0x1b4018802700ee 0x18fc279837317ba 0x1dc31e807700da)) (q (w 0x2f4200bc0770ed2 0x8bc03a8c230b02 0x77c1f682eb0c7e 0x5c26184c50ce2) (w 0x5e03b803100da 0x34c0a28253001d 0xc60d1880c804f 0x9c5ad83731855))) (q (q (w 0x2e1c036c01706da 0x5c1b684c90226 0x103c289851480ef 0x2e0c29240c589e6) (w 0x161c0e882f7018a 0xdcc03b83f1070e 0x1b417e802701a6 0x316304801706da)) (q (w 0x20020a2c38b170d 0x1f720dac81b0346 0x6d440981a31246 0x2b743f941b5978a) (w 0x21e4443880d104e 0x20ec07a82b3036a 0x32c2568647013e 0xbdc0aa80210026))))))) (q (q (q (q (q (q (w 0x3142ba8b830226 0x51417e802706e6 0xdb4264811300da 0x31600b8077070e) (w 0x159c12d81e9095d 0x197432385370a7a 0x160c2c481c105fa 0x32c0698513001e)) (q (w 0xdcc0a282fd0026 0x44c1c380c505d6 0xdb401380770992 0x2f34036824b002e) (w 0x2e1a03bc06d018a 0x190c5c28583070e 0x1324089806d00ee 0x2bf2036c01706da))) (q (q (w 0xdb406984c90026 0x2592036c01700da 0x151203bc69f0512 0x1b426140c58c4a) (w 0x2202036c01706da 0x15c461640cb9206 0x1b4320802706e6 0x1b4342801706da)) (q (w 0x18fc1b98bdc81a7 0x1b431e80d309e6 0x34e00b836d004e 0x55641b84e11065) (w 0x1b43b480d30985 0xb4a00bc01706da 0x26dc421406d8042 0x6d64b5888081a7)))) (q (q (q (w 0x71600781190995 0x16a0e6c77f0e21 0x30c25841df84ee 0x2ac20f4c4890922) (w 0xf042a342038bea 0xf8402d424b8a92 0x9fe26284c30226 0x19aa159cbfb0cc9)) (q (w 0xa0417042d38a22 0xc6e08884c485db 0x1ada19cc0d70065 0x20ba1b6c4eb09d2) (w 0x10b641e87fb1756 0x12be424898b10b9 0x130615a82b70fb9 0x122a28ac47d0531))) (q (q (w 0x5c0c283c501d6 0x31430f81510266 0x131422c849d161a 0x201c5f1882081d7) (w 0x147645588a51346 0x147e0a881330309 0x159e3318b8317b1 0x10622b4c1430689)) (q (w 0x1f3433085690256 0x15c62f3875f0f2e 0xc9c20c80b10531 0x159c2f385710cce) (w 0x218c3af87970f9a 0x124405182988acf 0x1ccc2b3884e8ae3 0x208440382af0346))))) (q (q (q (q (w 0x5c2b888811256 0x68c15785a50b62 0x268c4038821154e 0x152a28ec8a50a3a) (w 0x1ec22a5c6950306 0xbf4619441b8836 0x1a2c59d45679256 0x25144558bd90aef)) (q (w 0x22ac2b386668af7 0x147628e857b128a 0x15ee1c185c10abd 0x14444668b3311b9) (w 0x147628e88a48afb 0x6c22c4cb3315ad 0x25ec00b41b1844a 0x1274244422586e6))) (q (q (w 0x11240a185328b53 0x14446e8723119a 0x13962728b268be3 0x2d022fec3e50819) (w 0x2cfc32c46038d16 0x18962e485fc8c0f 0x193602d81810495 0x1a5432685cb04ed)) (q (w 0x26c446e427788b2 0x19362808503119a 0x6d2327c4fd10c1 0x6d6440838309d2) (w 0x38c2418a110931 0x5d412081d701ca 0x97c19283470cca 0x23742be86e30e26)))) (q (q (q (w 0x143c2888463036a 0x2ccc3af87970f9a 0x14a41d58a0f1102 0x172400b862481cb) (w 0x2d740bd854882eb 0x1a5413b85f30bea 0x3920dac45902ea 0x13cc0da8863056a)) (q (w 0x8dc11f81d281cb 0x2f620ebca4f0cca 0x161c40388ab01ca 0xbfc58540e58a3a) (w 0xad4495864e846f 0x9065948560847f 0x140c497825f0685 0x97c11b8c3284bf))) (q (q (w 0x1f34279858b067e 0x24ac43142378f2e 0x226411f823704bf 0x18240728603100e) (w 0x27ac0ef40e58a3a 0x8de390844883bf 0x171c1f284550819 0x9de28a8562847f)) (q (w 0x19644108af30346 0x207442782f90cae 0x176c60f4503856a 0x145c289866316ba) (w 0x2ce434a8459036a 0x170c12185f0836b 0x198c33381250b82 0x226410089b10d42)))))) (q (q (q (q (q (w 0x18242818863036a 0x1d7c3cb87cd0756 0x10320dac8ab1102 0x17241f28455002e) (w 0x2e2442741b5836a 0x199c2b38a2b0403 0x171c00b823f0c06 0x161c0728807036a)) (q (w 0x2e401b40e58a3a 0x3ac0c2878d0916 0x1a540998151002e 0x23d4595861f0c36) (w 0x12742628b0d018a 0x1ec03e8346818b 0x11541c6840c80f7 0x3ae2e483e500fb))) (q (q (w 0x39427980c517b1 0x30ca062c5870a3a 0x61633382f91722 0x20840d182af0ae1) (w 0x3ac00b8807030a 0x3142c3851d01ca 0x3142d28c48818b 0x72c1518080818b)) (q (w 0x149429182ff16e2 0x2a7402d80110136 0x4f416c8b03098a 0x124434584a514c2) (w 0x2d0400b8a990912 0x3ac062892b0b8e 0x26e2c3851d01ca 0x1c8c466844902d1)))) (q (q (q (w 0x22a2062c05111ba 0xc942c4409b8136 0x115c31240e594b2 0x5a6101800c81d7) (w 0x7120c2c0571771 0x6d61f58ad10406 0xea408c83e902d1 0x6d447384c50986)) (q (w 0x172c585416989e6 0xec20b4c4f302d2 0x2c445e741b58032 0x23d408b800b038b) (w 0x30cc332400b898a 0x2c1d48a350bb6 0x2e42005c4f31656 0x2b7a005c00b00b2))) (q (q (w 0x5ec00641cb80d6 0x2b4430e85f50a92 0xc4c34a81cb146a 0x80e2798b2b00aa) (w 0x23d408b81c51839 0x1542798203098a 0x306a005c1690016 0x81432c81550376)) (q (w 0x2c445e78674838b 0x7140e584c5022e 0x2f6c04d8b2b00aa 0x2e0b484f30016) (w 0x2cac6148bff16f9 0x66208bc059098a 0x186c189835903ca 0x5640a881a9040a))))) (q (q (q (q (w 0x16408e81cb0392 0x1314595827500aa 0x47404e8490823b 0x26c2bf84c503d2) (w 0x5a40058117002e 0x17d43c6400b89e6 0x45e00a8b98813b 0x2dd4568809d0019)) (q (w 0x4762708880813b 0xea20acc8990cb2 0x16c18d84f3013a 0x45c00b84f301d6) (w 0x3ae50786b6813b 0x56208bc11d1131 0x2760b4800b013a 0x130c1f286050921))) (q (q (w 0x274455411d898a 0x2c00b84f3023a 0x152409984c48017 0x22ac08b8654813b) (w 0x124204ec4f3013a 0x130c09a811794ce 0x26c2bf809d098a 0x188430f85a509e6)) (q (w 0x22ac127800b13d6 0x11fc05889488017 0x115c0ba409d890a 0x4ce1468482823b) (w 0x13b4034812d174d 0xdf209ac659064e 0x26520b4c9530c6a 0x1cc42f5841f082e)))) (q (q (q (w 0x199c12181690d6e 0x22ac5078b330cc6 0x1f343af88731102 0x2c04d857f0c12) (w 0x6fc50e41758b16 0x10c117845103d6 0x5ec0c1805b03be 0x47434a83590302)) (q (w 0x71616282790afe 0x72604d857f10e5 0x5c5338a9313d5 0x2ac31c877e8397) (w 0x195c1ff84ed026a 0x218c50782b10cb2 0x1e5c3af88210fda 0x122425082f50f9a))) (q (q (w 0x12cc33186670486 0x14a423a81d10c12 0x22ac2bf81cb023a 0x2c04d811d05f2) (w 0x72c0f4411d82ea 0x4d60ba809b0afe 0xf9426482eb0b3d 0x2520bac2f50b92)) (q (w 0xefc37d841f174a 0xaac19388dd0d56 0x283c13289b114d6 0x1d7c410889910c6) (w 0x176c121839502ea 0x74430486630cce 0x4d40e4800b0136 0x205204ac8ab023a)))))))))) (q (q (q (w 0x714619411d931a 0x176c04d831d1072 0x25400586670cc6 0x246c071849a826b) (w 0x1c44485841f075e 0x27944d88a0f04ca 0x22ac4278899103a 0x4d41ca87970ebe)) (q (w 0x2c33186670486 0x9ac45480950392 0x2134140881e8017 0x4d63018bd8812b) (w 0x2a0bac0ff17ed 0x5c40594135826a 0x213c40e825e838b 0x2e2417f81848393))) (q (q (w 0x2c0e486630bb6 0x1acc0da4135826a 0xea41dd8b5c830b 0xbac174827f07ba) (w 0x186c31382ff1712 0x131426189b30232 0x6d604d800b11ce 0x1a2c0e5cbd9186d)) (w 0x2c0da892b1366 0x36b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,628949711434279457465436954751),(6,113261375938718),(7,113262785314974),(11,129758010237125),(12,145138219417609),(16,13423149193),(17,810737553594581141),(18,12080996517),(19,1062978719374196931),(20,1008898684031033397),(22,436900846270783557),(23,671751),(24,1116985074618114085),(25,106663500767378),(26,106663836401810),(27,109414427410578),(29,4464440855001540362265),(30,12396644407632502292552),(32,11275534473),(33,13423018121),(34,126457260597442),(37,413799476546086913875018576363416753274909),(40,15089778950057228369924),(41,14295793685),(45,13691617436),(52,14942214005766452543494),(53,106663500832914),(54,41210124826677110246065858751696650388),(55,113812473921682),(59,963146972382850174830203944964),(60,13422329873),(61,35738289111057),(62,8892393610151810646217),(63,14462675240287337824262),(64,9371954898027779883176),(65,76775645045663053291045066),(66,864788446912544936),(67,69826572148783),(72,6308454419),(74,1008908583192756275),(77,628948502250169395357303505023),(78,15287846144530282596244116079808397316),(79,12215083159),(85,252230719546564633),(89,10182836931263069331474),(90,10182981046451145187346),(98,10231593175417580639521330650794281237140205518852),(99,1080978823360118984),(100,954848893111279762),(101,126458064830484),(105,1144019870682701883),(109,614091105568215146606508966081),(110,100066162565266),(114,172884213307468836678417829552361777971204),(117,14315236392935354400772),(130,15121510078609214046209153087049875460),(139,117111613096084),(142,7084387492799728828468),(146,69825498677327),(149,382841706615603229),(153,3136315825087020687397),(154,628948502250178404206564302975),(161,8523096095),(162,9335011876332646129820),(163,7181320242),(165,1237820680773418691505349064328054132283932678),(170,1008922876978372701),(171,120410080534679),(172,126458871316605),(180,68725181620297),(185,10625612834976808796184),(186,85216312385589),(194,14462607681895216250904),(195,1008911880453079196),(196,1008911880453062808),(197,10846937743311715508232),(200,1342132618984276011),(202,102266259726501),(203,102266125508775),(207,12886401088),(208,8634085138378200703082),(211,10773132750418941878306),(214,46734747664413),(216,11476992165),(217,98967590576290),(218,628948502250169395357505249407),(219,161631296610338),(226,683372220534966501408489250834),(228,9335137995263549890654),(229,1035951072483950719),(230,569490804491656017881661161500),(231,1035927981531652258),(234,193137990638882247014594314246),(235,571987942156083236),(236,508942496181977129),(241,17780432595306561345418996226648489988),(243,1062978718233223323),(244,9150593983987880329397),(256,139103657623610),(260,128658296512621),(261,1058459173606678686),(266,128655344124075),(267,1144019870952112222),(269,869295345141883030),(270,292768064398008357),(273,864788446912536744),(274,128107803091042),(276,130857655943341),(282,35737886384167),(283,14315177848892333588552),(288,3615854606511470125092),(293,9445782428162425692320),(295,15705358461),(296,1080992568865448030),(297,129758144315567),(298,1135039063197196380),(307,91882494654149093275009056),(308,11216124835161333678124),(315,3615980719945420283940),(317,1080987069898670284),(318,1080969475564880044),(340,35737684877331),(342,2287662005008608698387),(345,1080992568865447998),(356,116559507513384),(360,75263602169766953224446100),(361,69826370846751),(363,14497259677),(366,4169450602749328105513),(367,16912449656),(371,1053947873505157184),(374,34088820318250),(378,13691789499),(380,13691740341),(381,1062978718233223331),(394,14228742341),(406,193137991266184144307630505990),(412,873798943896707223),(421,1116998272918429749),(433,45084607799346),(436,3652793136153727483908),(438,117270416607518954876960772),(443,1081701851094536381957766235719026983231864836),(450,11953868503918762827842),(455,112163609419970),(456,113263121064130),(457,9298240005718077505604),(458,15033155601),(462,1468216364308684866),(466,126457663250626),(467,1080987069898670280),(476,72846562344929316084162736),(479,172126895976054182896701695079275473209809918983733264),(499,7637866384454172639403),(502,128656686538949),(510,508967237542584389),(524,172881887604689214683500412041150859362308),(525,12175278980096028401733),(529,123159329726664),(530,8560262141533687939208),(533,13624737991),(534,8855301946575873318974),(541,98959805005829),(543,436900847008981065),(545,572019281593278541),(547,1153058407294771353),(557,1008921229322191048),(558,14647012050793696116740),(559,14794586003383372529668),(560,14942159955973048942596),(563,14499523693536048365572),(564,4685909879624168808473),(568,14647124667723489001476),(569,59928887050277),(588,5704826902),(591,1053925883272265752),(593,382836758209249309),(595,9445746397715736567961),(599,7822284280644410130516),(602,4685891879519511863346),(605,423388948615307290),(608,756688308402659385),(626,8389402701),(630,1947341606001797778061369811271684),(639,53332488478751),(655,105563922063512),(656,139653010940122),(661,3579096243395906486328),(662,8855491120847215517792),(669,5192893617573520432040601749684385),(677,8892344075503443386521),(692,571992890965164063),(699,139104395993269),(701,68726054101069),(711,436900845263757333),(716,8892344072204908503199),(724,123709353959620),(735,8389533741),(743,139104127639708),(748,76171182144862936817508547),(758,311994441502471184922318077958),(766,8707921669113823994052),(769,139104396075233),(770,112161730027669),(771,562985691710423069),(774,4169464120144743088184),(779,8892407134146174632096),(780,1139541563380416668),(806,21104029974475078354842840238731083780),(808,14794631044877875544068),(822,90068884536773368699174938),(825,873803341943267476),(827,824258248618221716),(829,140204713058485),(831,102266796671027),(835,314474553079723567647203311620),(836,139104932946113),(841,1067458677286797468),(847,14351864145614343290884),(848,68726725288021),(849,14499438098204019703812),(850,1769969080590188548),(851,14610163604140780027908),(852,3579091738697908314141),(854,6308798531),(855,15089787958356128956422),(858,3252489),(859,14315015698961427202052),(860,508960090515644445),(861,508967238280781897),(862,3219749),(863,14942204997467551956996),(864,3219755),(865,14351918195407746891782),(866,65289410679062857581273236),(867,14610172612439680614406),(868,3219787),(869,3219805),(870,8523489359),(872,3252501),(873,3318049),(876,193132549882357634578994298886),(877,3219739),(880,53332622811168),(882,508960090515800141),(888,62129789599789),(889,1008912980031717472),(898,5),(901,2679109),(902,3219781),(904,69516112662215539636289564),(906,3252551),(908,3187019),(914,131957100298308),(917,15704965245),(919,2515296122368746694291070814126084),(924,828761848514101396),(925,9372026982010096173124),(926,1468227909583437895),(928,10404369016175146000402),(929,69825498619926),(931,8389402709),(933,140754468511931),(937,1071986469458288813),(938,1736709),(939,16912932988),(940,6577414194),(942,7449755727),(944,1062978720179380399),(950,9372026982009962094644),(952,16108044413),(954,128654940856372),(958,7248633924),(959,8523497551),(963,53332421550100),(966,8781713157804248031390),(968,1080992565644222558),(970,864793395251372126),(972,62129789821002),(974,1085498367852232860),(976,8892402629444485013660),(979,128655075287149),(981,819747501359702073),(984,12175256455500821782597),(985,6308929606),(986,544988885588361241),(988,69825297080351),(989,6577217586),(991,14497259589),(993,62129789739085),(995,53882177151029),(999,140754468872379),(1003,53332018634781),(1005,249),(1020,127961291594075644193300841144209903845382),(1025,77380144848943669944123561),(1038,69825297129531),(1061,6510329873),(1071,1342130966160039973),(1094,1008926177526521949),(1096,21103076649220553042591711637287256068),(1121,864791196093849657),(1122,864791195288543289),(1124,65288746528717261354745992),(1125,1071986469458452675),(1126,14462598659850004201478),(1127,1582191371073917402547305542893572),(1128,1008922878186094661),(1129,1024113),(1132,210470662604424519479910858758),(1133,1724175665335251888982071854546948),(1134,14499483139698522718212),(1135,1582216129875072045039775274549252),(1136,130857655681180),(1137,139104127639739),(1138,59380205264963),(1140,140754468577483),(1141,62129789820970),(1142,53881774612516),(1143,32439351549988),(1144,6107602949),(1145,12064521930267762491398),(1147,6308831299),(1148,8389402715),(1149,16980213953),(1150,69825498669118),(1151,14966317118),(1152,118761551667395),(1154,696325),(1155,77380144655278989221634208),(1156,8523751503),(1158,8523620414),(1159,15033884768),(1160,8523472958),(1161,118761551667401),(1162,139104396091548),(1163,14966317166),(1164,983045),(1165,69825498570784),(1166,113262516822174),(1167,53332488708128),(1168,8389533788),(1169,544982288719847449),(1170,508960090515644448),(1171,122608030015637),(1172,68010047216050380687458440),(1173,16980517057),(1174,77380144830941916288123055),(1176,59380205264969),(1177,14899961931),(1178,436899197338689561),(1179,62129588314185),(1180,544971292999589924),(1181,46733808017433),(1182,508967238280945737),(1183,16118471665027722502496899308154044420),(1184,824258248953856148),(1185,7584178244),(1186,1024107),(1187,7181344845),(1189,139104396083425),(1190,139104395993197),(1191,14698496095),(1192,14351940706808008589316),(1194,508966138030923824),(1195,8523726945),(1196,69826572542049),(1197,1135009372759793820),(1199,6174711828),(1200,572010485097439291),(1201,69826572542046),(1202,6577365042),(1203,12818833502),(1204,53332421550160),(1205,6174711876),(1206,50583239802953),(1207,508967238280683561),(1208,6308929558),(1209,252230719546662932),(1210,50583239802957),(1211,508960090515800137),(1212,3136198723250170396697),(1214,68009936495060139323367560),(1215,81919321194564),(1216,65288783381669162695508050),(1218,6510305302),(1219,6308978710),(1220,7584178212),(1221,69826370871355),(1223,138552693194835),(1224,129758144315503),(1225,4169401060404647960601),(1227,508960089911664710),(1228,508966136890007593),(1229,1499153),(1230,139104396091541),(1231,53881573171253),(1232,15033368672),(1233,15705358435),(1234,9371810779537410564153),(1235,864793395117564060),(1236,9371950397727291424942),(1237,112712828272820),(1238,51682550095951),(1239,8523333663),(1240,8389402653),(1241,140754468716763),(1242,131957302050973),(1244,864791192536989755),(1245,1071985916682657962),(1246,72846562326919315621159088),(1247,7969898772228406386757),(1248,14228578388),(1249,14351949740946371952644),(1250,8302034751047589240992),(1251,68726725288027),(1252,1736788),(1253,60755311598650549368701076),(1255,116560313409685),(1256,1053958868621434964),(1257,68726725288013),(1258,9445818464106941358256),(1259,113261375897751),(1260,7010587006258986164374),(1261,59379802611780),(1262,6308978758),(1263,8523571270),(1264,418867204697006109),(1265,562980743304069149),(1266,69825498406943),(1267,534850852799513347361698725920),(1268,562980743303954461),(1269,132507057873052),(1270,70125667467947571359850649),(1271,1062978720179642575),(1272,9445818463007429746864),(1273,9445818460807802511536),(1274,9371954898027645567102),(1275,69826572542014),(1276,65289410679062857581273238),(1277,436884902144024601),(1278,2292152470062705267505270049783812),(1279,1071985916682657955),(1280,8560293671679284551816),(1281,9150593986731625611357),(1282,139653010899039),(1283,66524413337641),(1284,819754099503210553),(1285,864790095776915513),(1286,53332018872397),(1287,1024045),(1289,1541621599501957116888347532460036),(1290,17181941869),(1292,810733705035440277),(1293,140754468823233),(1294,113261375971486),(1295,382838407678042141),(1296,7181082669),(1297,3136320322089578283044),(1298,8892344072205176938656),(1299,59378191736873),(1300,69825498456123),(1301,1144037462735388731),(1302,572010484292198432),(1303,128657827389637),(1304,6308405267),(1305,436884901942722591),(1307,7181393970),(1308,8855491103255029473344),(1309,59379332751396),(1310,69826371084367),(1311,959374484850303128),(1312,17046683768),(1313,102265051635863),(1314,30789882511379),(1315,46734747705364),(1316,12282396724),(1317,50583239565331),(1318,1474612),(1320,2031736),(1321,118479416146543790858043398),(1322,12282298408),(1323,265743167897444377),(1325,8191340774156578226328),(1327,30789882552339),(1328,98966449619093),(1329,1835104),(1330,8301994184006326198322),(1331,13624737989),(1332,118761551651016),(1334,69826572066863),(1335,16913326204),(1336,131405465313438),(1337,864793391560114240),(1338,1966192),(1339,136343401701417),(1340,7584202769),(1341,62129789821008),(1342,14315105791298295660616),(1343,1144046262452797534),(1344,5503361059),(1345,77379554463061318086918296),(1346,54429584105508),(1347,59377386430500),(1348,1008908579635978298),(1349,104466155413658),(1351,70126184012814281074090120),(1352,382851052867067929),(1354,18776927656597554358921924727409786884),(1355,140754468577477),(1356,16980213941),(1357,72845197051658138817970329),(1358,14698537114),(1359,14124447072712326717601454937149063172),(1360,1139543212849717450),(1361,59379332751380),(1362,1751954682080706564),(1363,59380205002793),(1364,77379554359468630516039833),(1365,563000536661114930),(1366,28110661563311823107014692),(1367,445903097857089556),(1369,30789882757165),(1370,70125113957525223174865049),(1371,8389353557),(1372,69826572460111),(1373,5704917069),(1374,544982287713189913),(1375,123709353599129),(1376,68727060832341),(1377,68726725189709),(1378,8389304397),(1379,68724644552745),(1380,117572721930475793989894150),(1381,69824491937865),(1382,1058450378587496602),(1383,436884902144049181),(1385,68725986992196),(1386,8523571262),(1388,8523571222),(1389,4899495972),(1392,8389353501),(1393,34088820228115),(1394,6510305350),(1395,30789882716180),(1396,69826572542043),(1397,69825095802939),(1398,30789882634260),(1399,139103993340097),(1400,8892389116999288537254),(1401,59930027950133),(1402,69826370871327),(1403,13020446866),(1404,8523726939),(1405,70125667485961969869537416),(1407,131954281685166),(1408,304928894237698004548296326711805285138568),(1410,436900846606229533),(1411,884741),(1412,8892344072204908503200),(1414,9445818456959444754633),(1415,140754468823221),(1417,53881573171235),(1418,12027849146543121170498),(1419,7859218298442515480729),(1420,574473699432992604957456220296),(1421,77380144857966264442167465),(1422,306275564543836180),(1423,118761551470745),(1424,65288783480752204265234568),(1426,68726725238861),(1430,245137820477690364107902099476),(1431,62129655504975),(1432,69824491544601),(1433,8389304349),(1434,51682549948447),(1435,69825297268767),(1436,1941629),(1438,959374476527968306),(1440,140754468872427),(1441,70124486750212318741995656),(1442,117269973957713831009583108),(1443,69825297129503),(1444,69825498456095),(1445,59929893904416),(1446,878300893853974677),(1447,572019282331574351),(1448,117111478493332),(1449,1071986469458370723),(1451,959366237774971033),(1452,9372081013107104423958),(1454,126457663045790),(1457,131956429430987),(1458,16108011645),(1459,837768498012176421),(1460,21103766325432849949307763448952782854),(1461,1004412131129745566),(1462,70126220762172394527023240),(1463,873787398823288983),(1465,864779649745617045),(1467,860289794953273506),(1468,1008911878170984512),(1469,8707921659766498492578),(1470,1013427027838517396),(1471,12080947362),(1472,8781695141206715383966),(1473,139104395993275),(1476,16980213947),(1477,69826572410959),(1478,8633941001195530043449),(1479,864791194214801465),(1480,13691789493),(1481,72846562344937562890952873),(1482,123709353566356),(1483,105563922088088),(1485,1144027566728003710),(1486,9371954865034578108441),(1487,58337459986447837458366600),(1488,1157548814259364036),(1489,106663500767381),(1492,70125519893996081396629640),(1494,8560212598639050645640),(1496,72846303896839356083912840),(1497,77378373727311667630825632),(1498,77378373727311667563667616),(1499,138552223940788),(1501,1080992567657201732),(1504,16913400038),(1505,986394981894971547),(1506,7181205540),(1507,128658296045604),(1508,128658296840260),(1509,1135035757280239652),(1513,1053968765165641825),(1514,1053968771675316337),(1515,1144046261780742239),(1516,126458870620255),(1517,1144052858850607199),(1520,126458870620222),(1523,120410080755861),(1524,138552223989946),(1528,116560715472954),(1530,131955623329875),(1531,34088820318234),(1533,1080992568865448047),(1535,102265185853589),(1537,9371954901326582767726),(1540,1144046262451945540),(1541,9372026984762097385631),(1543,9371783757939645808660),(1544,131407344656581),(1545,118761551274137),(1548,8633941019887630368831),(1552,9298023806541174374463),(1559,819738703185780789),(1560,139652204838995),(1561,1035933479894769727),(1562,1040444776640790686),(1563,1035933479894769758),(1565,123709353795737),(1566,7379562422875380580415),(1567,1135033564968681565),(1570,113811936993429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2450026,get4 s2450026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2450026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c19285e7077d 0x20844318a210cce 0x2e241f88395114a 0x18244958b8305fa) (w 0x13cc0e484f303a2 0x4d4005809b036a 0x44064400b9152 0x26e511863a8023)) (q (w 0x14ea064c4631065 0x18ba09ac2710bea 0xc8446641b5848e 0x2e00588ac8393) (w 0x2d20efc4a5163d 0x267432e41e5811e 0x8fe0058bc08407 0x14412fc72909dd))) (q (q (w 0x6e60dc8b9e84cb 0x17f2135c28d0ac5 0x2a6432d827f88a6 0x5fc36242d9961e) (w 0x5fe25482cd017e 0xb662e7801705b1 0xb62088c11115ed 0x2c2c1823f061e)) (q (w 0x13cc499879885b3 0xbf43328c371832 0x2c16c8bfb114e 0x2f5445342d9847e) (w 0x2c16c869d161e 0x179447942d9847e 0x8fc18382d885d3 0xc4e4c5884e85b3)))) (q (q (q (w 0xc6e43182ab1041 0x52a190c9b91059 0x2c44c586671222 0x213c15582810526) (w 0x218c41088811866 0x16a41a3c7cd0f2e 0x12cc00b827f1712 0x2c2c182d9047e)) (q (w 0x238c609834686fb 0x12cc254837d0b9e 0xb6411f800b0b06 0x8bc11681ea86fb) (w 0x1a7432e823e872b 0xd1a1bec00b06fa 0x173c471813d16a2 0x2c2c184b306fa))) (q (q (w 0xd1e45482d9047e 0x164439087190f61 0x198c1fa8415007a 0x12021bec9430c1e) (w 0x2f6433143a98c72 0x22942d3837c875f 0x229c5fd84b30a52 0x160c1d583471346)) (q (w 0x1294244437d8016 0x2fec1be83ae8777 0x275a1a3c00b068e 0x144c28b8b21176a) (w 0x60c25489290496 0x92e167803f0d1e 0x279a1bec44b0105 0x125407d839702ca))))) (q (q (q (q (w 0x22044b88463019a 0x5f44c043bf8912 0x5c11285cf0c6a 0xb3c01f8bd9077e) (w 0x23ea1dfc24b1132 0x53417444498bfa 0x2ae45f08663162a 0x272c051848306f6)) (q (w 0x33422485cf02fa 0x22045ec8463092e 0xefc1e084a5077a 0x1e5c3e682cf0756) (w 0x92e1258899114e 0x1e644b183cf129d 0xba64528bfb114e 0x160c11f83470496))) (q (q (w 0x17f2125c00b0b0a 0x8021a3c3e506fa 0x80644c886308d2 0x25e21bec2811579) (w 0x213c140899f0ab6 0x220449d84631712 0x80213fc27f0b52 0xac413f834711f6)) (q (w 0x2c2c188210fda 0x5c12582d9047e 0x292a00bc00b05d2 0xe0c46c805104be) (w 0x1462b0855f034a 0x14431a86371659 0xb5a028c2b1015e 0x14a40288881093a)))) (q (q (q (w 0x1f342d286530966 0x20843f6875f0f2e 0x213a028c5cf0246 0x1c42100c37d11c6) (w 0x149409f89fd005a 0x2f6453084c5153a 0x8942af81a50922 0x2d3c3af87970ac2)) (q (w 0x23ca016c8211132 0x18d42a88b151662 0x1e5c3e685e5005a 0x80444085cf0246) (w 0x1442d28899169e 0x92c41087ed114e 0x5c2c183ab05b2 0x1441d7823f0016))) (q (q (w 0x2c2c1823f002e 0x1fa016c2d90496 0x1b3453687b10d92 0x1e644b1866507ea) (w 0x22942af860f0c22 0x229c01689a317f6 0x12cc00b85a50f2e 0x1242005c8a90016)) (q (w 0x2a64205840517ce 0x27200bc65d05fa 0x2a446c402d8b72 0x12241b98c0880a3) (w 0x2e00588ac813b 0x1522013c3eb004d 0xdcc02942018302 0x8965e588b880a7)))))) (q (q (q (q (q (w 0x8fe4708227062d 0x2c125c6451071 0x97e33e8a1a8017 0x219a13fc13700b5) (w 0x2c402842d79312 0xb6622b8b9080a3 0xd2174c6411071 0xe0443d43178326)) (q (w 0x1cc60543479116 0x22141c08876877b 0x169c41143bf8abe 0x140e4e780f28893) (w 0x168228ac63d1159 0xb420cac253032a 0x11bc4a842d18956 0x18cc4f8845a8a3b))) (q (q (w 0x214c4c5886688b7 0x101620285d48a47 0x14c229dc08d0cd9 0xb3c55a456782d6) (w 0x15f61f987b08ae3 0xe421f3c07507cd 0xfcc20d45858862 0x16261628bb48837)) (q (w 0x4d22cfc28105c9 0x197c60141358a7a 0x16a62528b008a7b 0x31220cc5e70831) (w 0x10840a540c59096 0x12e0b7804a8297 0x12022d4c03f0b51 0x138c24045d58162)))) (q (q (q (w 0xba445445f18162 0x12a422c89ec8bfb 0x47608e882a8c3b 0x71658281c50a61) (w 0x7d40f88249039d 0xc742ed89fe8493 0x243230fc6670cc6 0x98430844ff89fe)) (q (w 0x19a41a086128c43 0x2a2c10943418a66 0x189627e82508427 0x18f64408c3f12bd) (w 0x20f2327c8e30cb9 0x2092335c83b0b4e 0x10345c444498892 0x21c449b889a8cdf))) (q (q (w 0x101c13d4671913a 0x7ca33ac3cb0792 0x19f61378679837e 0x1d8c3cd87d111bd) (w 0x8b611680848d03 0x22b2342c20d1375 0x14b445142b38566 0x1a462ee88828a5b)) (q (w 0x21c443b895910e9 0x1ace2ee87988d57 0x76643681d91021 0x1b5e43b85dd10e9) (w 0x206c41189371031 0x172c2ce46e3904a 0x25bc40846e7840e 0x1a4444246eb9176))))) (q (q (q (q (w 0x22d449b887a8d23 0xbba37cc88b1176 0x32424a42138426 0x1c4e30085a28e13) (w 0x15ba2d1ca670b45 0x16b445e471b8382 0x282c14947299162 0x92e321824a8e63)) (q (w 0xd62349c9b50d25 0x5ac54a473392b6 0x9d40d781f48e9f 0x1da632188388ecb) (w 0xb92253c4a1094d 0x147431d47418e82 0x1e16252848a8f03 0x14ba3c4c3a106e1))) (q (q (w 0x296a3cdc3fb07ea 0xb3c4fc43bb8776 0x1ec661788128f4b 0xd2e1a588c3104d) (w 0x1f2e0e0803f03dd 0x188e31182470b39 0x1972338c67110fd 0x15e438d46938d26)) (q (w 0x1f362a7899e8e37 0xe6c4aa874f0a65 0x267c40b474f888a 0x3840ea47d1908a) (w 0x4ec18c47f38282 0xd6417a8b910466 0x14c420987f29003 0x1ecc4b8802f0a5e)))) (q (q (q (w 0x138423189b112be 0xae01586d8805f 0x1ee03d8a950685 0x29ea209cb631751) (w 0x2aec54a47f38bbe 0x29e448286110c1e 0x98c2d5861090e3 0x7e408482e48b57)) (q (w 0x1a7c22e86b70dba 0x956270825483f3 0xdb62df836d0cb1 0x16fe084818d05c9) (w 0x183a2dec5bd1585 0x1f8a459cb2f135a 0x7f23f1c7ff0572 0x42433647ff8dee))) (q (q (w 0x172c3a9862a917b 0x1c961b987248b97 0x16423a9c24b1085 0x92c45645918822) (w 0x231e1d08bac9187 0x235606a81771395 0x7ca46bc3730725 0xcc18b89cb06a6)) (q (w 0x1922473c2cf007e 0x3cc06b88f38496 0xfc1aa8353088e 0xa8447948f5859e) (w 0xb3c01f82d101e6 0xe9400980dc9207 0x1d412b89d50cea 0xf2a0e7c2a1039e))))))) (q (q (q (q (q (q (w 0x7042b68a1d0896 0x73e01f80e9039e 0x27542258725078d 0x15ac2b68a1d11c2) (w 0xbc40cb86470382 0x5dc1ab83050606 0xb3c5c8829f03b6 0x18cc1c94257807e)) (q (w 0xdcc18a840b16f6 0x220412a82248727 0x10cc47089d51132 0x28742258393078e) (w 0x6fc4794225832e 0x73c2d48257044a 0x60c0bb8357088e 0xbc45c88307007e))) (q (q (w 0x6ac0cd83050606 0x73e167829f03b6 0x1a5c1e3840b0771 0xcf450e83590896) (w 0x15b45d688e711aa 0x240c32181c10ad6 0x3cc36282a10952 0xfc0ed81cf05a2)) (q (w 0x6ac1788b91060e 0x235a0e7c2cf053e 0x112c2b783c70bfe 0x231c01941db8746) (w 0xc1c0ed89d701aa 0x9e414f81ab1722 0x12a40798b1704da 0x73c0f983530d8a)))) (q (q (q (w 0x23ca0edc2cf007e 0x23d406e422581b2 0x111c0ed82250c8a 0x7cc1a980f306aa) (w 0x95601f82cf039e 0x35c019839f1759 0x8944eb82550c92 0xd4c22380f303b6)) (q (w 0x73c0f9826d06aa 0xfc14f8b910356 0x6ec0f84033859e 0x73e06e80d78356) (w 0xf2c1e484071721 0x2252112c03f03b7 0x22b212ac88d099a 0x33444088990e86))) (q (q (w 0xca12bc4a50952 0x223432c40e781ce 0x22844c288948543 0x92c12b42a18542) (w 0x95c2bc80e684af 0xe8c22583c681cf 0x70413681f284af 0x1ac1d081da85a3)) (q (w 0xfc5b680e701aa 0x89206ac579059e 0xb4406a89d70746 0x39c167803f0af2) (w 0x2e8c1c38b9081ab 0x374136867883b7 0x76c1e4839f13ae 0xfc05b81cf1746))))) (q (q (q (q (w 0x37601980e7059e 0x36401f829d0491 0x3740bb86c501aa 0x2c620e7c0e7059e) (w 0x5dc58b81cf002a 0x39c01f80dd00e6 0x223449040dd81aa 0xa820e7c89d1142)) (q (w 0xc1c066831502ae 0x118c12a848083b7 0x9564c2887c844b 0x2d8c0ab81cf044a) (w 0xc1c4e281db078a 0x2e440af857f019a 0x126444041578146 0x55c150c39703b7))) (q (q (w 0xb3c01f81770d8a 0x37406a80e7019a 0x2204502897082af 0x2b4c4df853485e3) (w 0x26141cb8895111a 0x73c12a81cf0932 0x5940c1830704ab 0xfc0ab8b21062b)) (q (w 0x15fc07380cd059e 0x35406e85810016 0xc54362415783be 0x39c06682cf007e) (w 0x3742c0800b0afe 0xbc218ac1df01aa 0x160400580cd0c8a 0x55c0ef80d501ba)))) (q (q (q (w 0x33415083c481bb 0xfc07381df01aa 0x55e2298b9081cf 0x55c07383730195) (w 0x77c18a80a301ba 0x5f436240cb81aa 0x37616780bf01ab 0x32073c24b0a49)) (q (w 0x39a006c1ab0372 0x1e940bb803f1252 0x223444441578196 0x73c0dcc2250a62) (w 0x15fc2bc85810016 0x24a427981571402 0xb3c07c80c30146 0x32c3d28165007e))) (q (q (w 0x124c5724157860e 0x73c0dc822510fa 0x8962bf81b984aa 0xf2c0c9839f0069) (w 0x9e422781f30ae2 0x8940dc82cf007e 0x2dc06180a31252 0x59401f82cf01f2)) (q (w 0x95618380cb0f4a 0xa860d782730ae1 0xe8c1e5844b00b6 0xbc606e803f0af2) (w 0x6bc1cf8bad00b5 0x7cc2b88193006a 0xba400580b701ba 0x32c01f82cf01f2)))))) (q (q (q (q (q (w 0xf7426142f185e2 0x954178827300b6 0x6e212ac15701ba 0x9240d7805b08aa) (w 0x86c0b280a3151e 0xe841b784c3001e 0x9540bb800d006e 0x374061830702ae)) (q (w 0xb3c07c80b71252 0x89406587a5007e 0x24a401b836f0986 0xc1c0b280c30146) (w 0x1e940bb8255001a 0xb3c07c80b702ae 0x16a006c0cb007e 0xf2433a84070eca))) (q (q (w 0x55e1128037951e 0x15e4168800f15f5 0xfc16780f90186 0x95406587a502ee) (w 0x2c01b41b9801a 0x340dc815705d2 0x30c0b2830704aa 0x24a406e87a50146)) (q (w 0x32c167803f01f2 0xf1c1c38034801b 0xfc13c84551536 0xfc3b2805b059e) (w 0x12a431e4035859e 0x272a01bc00d094a 0x32c16780bf02fa 0x14c427a888e817f)))) (q (q (q (w 0x133448f40dd911a 0x73c06e8889112a 0x594019857f0016 0xb3c01b80a31396) (w 0x12ac25284a90196 0xccc1514037801a 0x55e1f1859a81bb 0xa8201bc307006d)) (q (w 0x1e220dcc0370af2 0x15e425284a90826 0x73e006803f006e 0x92c2ed89571735) (w 0x1ae379806b1702 0x342548257039e 0xfc2bc8b6d05a2 0x6e402d8037059e))) (q (q (w 0x1bc03541cf817e 0x1aa037c579070e 0x1bc12b81cf0742 0x2db4168800d0952) (w 0xdc167803f0af2 0x3605f81b900b6 0x15e400680b70065 0x102c316400d806e)) (q (w 0xce22a82570bf2 0x2dc01a83a1062d 0xcc50e817701e6 0x3413c8bb10ae2) (w 0xb445b681b900b6 0x32c05f80370af2 0xe72006c2cf007e 0x25c424a86d9000e))))) (q (q (q (q (w 0xce357871708c6 0x222201ac15f01cd 0x223444a88a1099a 0x1ae2dc8b44806f) (w 0x1f7c41784691059 0x61a037c8371026 0x210205fc13b02a2 0x34c41640cb8f4e)) (q (w 0x5461258c3081a7 0x21020c3c46310fd 0x13f43a9415582aa 0x73e12587d88373) (w 0x18ea056c0ad0901 0x186210dc46d0aaa 0x2bc202ac055040e 0x3c61a42258aea))) (q (q (w 0x15fc4de400f96ba 0x15fc1e5424984f2 0x754298425588b2 0xd941ec4257824a) (w 0x11ac28387f9092a 0xba62d388748543 0x25da178c9371075 0x102c3024315899a)) (q (w 0x122218bc489091a 0x191c419436f8816 0xe4e57c8842870f 0x199a1cfc2cf120d) (w 0x120a1d2c6630486 0xd76351846706ba 0xa421e4c24b10d9 0xfc12a4413833a)))) (q (q (q (w 0xb4c46642558952 0x17e400742d394a6 0x12a43d244478bf6 0x2d5c3fb44698306) (w 0x172422b86288927 0x12663238842892b 0x172431684010b35 0x102c24844ab8bde)) (q (w 0x169432b88408a4b 0x7b22aac6470a6b 0x22da2b5c57504f2 0xc1c2aa456d8bba) (w 0x16060de81988aab 0x15122d4c15f1641 0x180412d415382a6 0x71e00781c70416))) (q (q (w 0x96e1d083890785 0x2bda100c6950401 0x264c45d40bb8176 0x11721e1c8a310da) (w 0x191c3f645fb9502 0x1cc03a833a8c0b 0x18f619a8acc8677 0x19e6351837911b9)) (q (w 0x1bac40884171331 0x157414c44178c12 0x17cc2fa800e8d2f 0x146e28d800e8beb) (w 0x146a36cc43501cd 0x92c41545198a32 0x30f44fb451b89fa 0x1532375c87710ea)))))))) (q (q (q (q (q (q (q (w 0x2eca379c1830952 0x2954504472584e2 0x22562d68808911b 0x20aa463c195053d) (w 0x210a46ac8590502 0x28457b406f80de 0x153c01488508143 0x80c24647758eea)) (q (w 0x3a607482a28407 0x235e44d85a71139 0x1bc218ac4f70629 0xa7418846f18bca) (w 0x21ea473c13d045e 0x21b4451881105ba 0x6e60dc883685bb 0x19e03280670bd5))) (q (q (w 0x237a479c0cd15b1 0x30c33b41038206 0x237e323883c8cef 0x2f5a017c3a5005d) (w 0x11dc2af48f58496 0x1dfa23bc6350caa 0x3343d2490388c6 0x232601f88c88f4b)) (q (w 0x1fd22b3c4cd0acd 0x241e3f387e9156e 0x2bda009c0130241 0x46c57b40898112) (w 0x2de05b8af68237 0x2bda05cc0b915ed 0x43c57b4115822a 0x2f605e8af6821f)))) (q (q (q (w 0x188a090c5ef0f39 0xa2c398424d849a 0x52e50f814a8c47 0x78a379c6830de5) (w 0x16542cb85e10bbe 0x157c0ce867883c7 0x26a2cac6a50ac2 0xa5204dc6350c72)) (q (w 0x199233cc2850152 0x26ba398c5e5064a 0x694543490b864e 0x13ac056491f8b76) (w 0x13ae1f18088815b 0x2cbc490c2390d85 0x24be222893d0c2a 0xd62210c4211241))) (q (q (w 0x2a02163c183058e 0x1aa490c19d0136 0x1d3c2f2816b0d86 0x24243d983410a66) (w 0x213a499c44509fa 0x292c54f49498c7e 0x2ab24a7c95f08fe 0x1a541cf455b8ab6)) (q (w 0x14345a349518306 0x18b434a84228a1b 0x254e2ba82791636 0x12141d880af0031) (w 0x1ac435b83ff07f2 0x68c0d2819d1386 0xe0431a85631262 0x16545138184890b))))) (q (q (q (q (w 0x61602783ff07ee 0x1adc03581a50ac9 0x14c41fc893e87ef 0x113c31443f98a5e) (w 0x190406546b18ae6 0x203c3fa82b90e52 0x16b62d687ee8feb 0xae43d386410e51)) (q (w 0x16b63fa88950b5a 0xcc61988333001d 0x2cda3abc7570195 0x12a458447a78a22) (w 0x191c10487568fdf 0x6ac2b547578196 0x111c48e856e8ad7 0x15d40e1856e8feb))) (q (q (w 0x22560d181d68387 0x82432986470195 0x9e422c88028197 0x2e407c42098d2a) (w 0x15a619385689007 0xdac05b833901f1 0x1164254861d079a 0x125a1b5c03f01ae)) (q (w 0x1426235850901a2 0x1ba30ec957106d 0x14ea037c2db0496 0xf2229dc0b5000a) (w 0x2b2451e43c989fa 0xe5248ec50d0d86 0x21ea1cac00f037e 0x2fec28a43c38786)))) (q (q (q (w 0x33c46745158c7e 0x1c8c01e40d181a2 0x228c49288ba8c7f 0x122406081448e47) (w 0x291446c48cf891a 0x7f223ec4e308fa 0x1e6449fc5970bc2 0x1a9c37b845d06be)) (q (w 0x21ea3ccc54f0d7e 0x298427984a5124a 0x12444d984890992 0x1e64269816f112e) (w 0x11f44458b3d050a 0x15844a181a5033a 0xfc4205882b134a 0x2e2417e854f080a))) (q (q (w 0x197445a85a50466 0x1f643b987a90c9e 0xb6c43688bf1176 0x164c20e806888fb) (w 0xcbc0fb870703c6 0x98407f814905de 0xd141a48131063a 0x153c2d382db02de)) (q (w 0x11843ff85968263 0xff41bc83f30bc2 0xa1414681310f32 0x6942a785a705b6) (w 0xfcc49f4131833a 0x98402541e387fa 0x128c0b783850692 0x1bf438781e30f32)))))) (q (q (q (q (q (w 0x2a9c23080090dee 0x169c2b0819d034a 0x250c2a7863b06c2 0x23c149404b8556) (w 0x1dcc3d4863b0096 0xaac2a782db0fb2 0xaac4a185610262 0x169c3ec87730f52)) (q (w 0xbf4415404b8a9e 0x22fc43688bb0096 0x12e451869d08fa 0x1a74025864f1169) (w 0xb601689da8097 0x1adc5528a150abd 0x67446c802d09be 0x1f643b987a9123e))) (q (q (w 0x22fc50f89391176 0x912016c86d10b2 0x8d418f85e103f6 0x2a4016413184c2) (w 0x14c149402d8526 0xb444588bb1286 0x20ac45f89a511aa 0x22d402588a30d3a)) (q (w 0x98420f85ec83c7 0x19742d28955127a 0x12442228373075a 0x28c51987d90f52) (w 0x22ec0f1858b0526 0xb4445885910da 0x20ac45f89a511aa 0x21ec34e88a30096)))) (q (q (q (w 0x7de32388ac83c7 0x28c0f18b5100de 0x2354016888b0526 0x22fc451882b134a) (w 0xb602588590d3a 0x76409884170391 0x210c35182a50582 0x51c1438289053e)) (q (w 0x1dcc3d480a308f6 0x15840cd886d0fb2 0x1be1bd85a70a9e 0x16ac2cb85df0af9) (w 0x138c38f88db0432 0xa1c14483a90012 0xdec2d3854f0ac2 0x4c621e87f28013))) (q (q (w 0x1bc0048151028d 0x5c45a888b1812 0x1dcc3d484b3161e 0x1a7445d88a30fb2) (w 0xb4025885910da 0x1be2a98b128013 0x2b9451883690971 0x225c4518773140a)) (q (w 0x119424083ab0c76 0x244518897099a 0x76627c85668393 0x1dc36784f50389) (w 0x1bc0e486370512 0x119423f837b0902 0x228c3b987a9099a 0x225c016828b10da))))) (q (q (q (q (w 0x12e02588590012 0x1ab41ce870b0709 0x4c45028ae50f36 0x22ec44b83ab1146) (w 0x12c5878c09116a 0x26004802d0d3a 0x134c27c892f0d6d 0x1ea40b883c30e46)) (q (w 0x255413187d90ee6 0x21b445d887b1146 0xdfc16e819b0926 0x22d460485a71312) (w 0xb400b8b0f112e 0x2443d88bb0d3a 0xd1c5878c08802f 0x1a740168009002e))) (q (q (w 0x22ec46988c08013 0x126445640098012 0xb62ba800a802f 0x17ea025c36106c5) (w 0x18ec3bb873f0aa2 0x6442cf41318502 0x4c436e86f50212 0x195c02f805d008e)) (q (w 0xa5a023c2810c76 0x18ec02380a90ab2 0x118c14084d70cae 0x13f442540478cb2) (w 0x1f2424e807880bb 0x1234248837300ba 0x17602387c1039e 0x1eda02fc5751635)))) (q (q (q (w 0x6ec0f640799336 0x4c6013802d0172 0x12dc23886f50cd9 0x18ec13c81310f8a) (w 0x32c2db85590fa6 0x195c32c89450b4a 0x11c3e087770e7e 0xa9450387af0c96)) (q (w 0x12414b819d0336 0x1eb415587bd0f6e 0x17405182930562 0x19043db40478502) (w 0x1e02023c0470faa 0x1262ac85b70f3e 0x167a02ec0650211 0x4c625b8471031a))) (q (q (w 0x2fdc0fd81010205 0x1dac3d1804705da 0x1f6c41f41018fb6 0x7165db88008207) (w 0x11ca0e4c85f05d9 0x196432b82810262 0x2fdc02e81908263 0x18ec084814905da)) (q (w 0x195c14084790152 0x19b426b8b330cb2 0x1b7c36a86f70a76 0x283c54086510d7e) (w 0xffc00d80470502 0xa5c32c812f0cae 0xa0432b80cb0b16 0x1e8c55280ea80bb))))))) (q (q (q (q (q (q (w 0x18ec02e82b1014a 0x6c47787db008e 0x1964097865707fe 0x194202ec281052e) (w 0xffc02386d5141e 0x39a075c6590cae 0x14a409f84c5153a 0x12dc27681091126)) (q (w 0x3fe32886df01fe 0x3ac05a82b114a1 0x1f6c02e8479011e 0x1964097801b11de) (w 0xb1a02ec281052e 0x4fe13c80eb8d2a 0x20dc4178951185d 0x64614582af111a))) (q (q (w 0x27c431889f30c2d 0x10c33e41cf88a2 0x7140bd8209001e 0x71613c833106b2) (w 0x32a0f1c183039d 0x195c2d286290be6 0x32a0fdc4510d2a 0x2e2d2800b13de)) (q (w 0x1e3c43e88910969 0x241c1588abd0156 0x7402386530502 0x195c110865907fe) (w 0x15d4388421980ba 0x29dc44883290ef6 0x2ac27684b50656 0x1f6c02382810562)))) (q (q (q (w 0x88432c83ff003a 0x1a9a11ac05d0cae 0x1fa4122c4dd0262 0x86423a82350ef2) (w 0x19641ff82210016 0x743ed80470cae 0x203210cc40f00ba 0x17d40d1862f04f2)) (q (w 0x137444881011162 0xffc110800b1126 0x11c32b86590b4a 0x103c039805d003a) (w 0x14a410c87db0f46 0x2e34a845103f6 0x172018c02d0061 0x15d445441018346))) (q (q (w 0x4063ed8101101a 0x13b435380630261 0xac455e80ab046a 0xffc00e80470502) (w 0x17432b82210cb2 0x74023824480c7 0x195c110865907fe 0xb43f4413180ba)) (q (w 0x18c3bc87dd0262 0x14a40808a070fb6 0xc4a2866c80c7 0x11e42768131096e) (w 0x1afc37b85290526 0xffc2ac863b0442 0x17400e86590cae 0x2232080c281008e))))) (q (q (q (q (w 0xa2c1528c2f038a 0x278408041fb8d2a 0xb6c32c8a0703f6 0x7ee031800b0ca6) (w 0x71210cc5510c75 0x203441f8695058a 0x2c329828b05b6 0x68c3ed81fb00c6)) (q (w 0x22407f400b80ba 0x6744a280270cda 0xb140f681bb0e52 0x156413c863b107e) (w 0x1afc37b81a3101a 0x227c01887471362 0x66c02382811406 0x17411085a5003a))) (q (q (w 0x2c32b865907fe 0x422018c7db0ca6 0x1bdc0ce866d13ca 0x194435f84ed0dbe) (w 0x11c14082b10156 0xffc02e8221003a 0x1172031c6570cb2 0x6742ac86a70f76)) (q (w 0x18c3bc87eb1362 0xb140f681bb0112 0x740cd80470502 0x9e41ff805d0442) (w 0xc4014802d0966 0x196406580270b16 0x1f6c00586570b4a 0x23c031402788ea)))) (q (q (q (w 0x1b5437b863b0a76 0x278432886bf0ab2 0x11d40138c2f0526 0x88400e80470502) (w 0xc432c83ff00ba 0x195c065858b0966 0xac452f8062804f 0x248c3f540298fce)) (q (w 0x9c2ae802909c2 0x195c02e80cb0b16 0x12cc018800b0cb2 0x297c4a28062804f) (w 0x11d43f482b10053 0xb63298659006e 0xb447c87930261 0x2e0058031004e))) (q (q (w 0x4c41588abd0051 0x2c45b879f0fe2 0x2e46987db0502 0x26c435b819d0091) (w 0x88400e80470502 0x195c32c83ff00ba 0x11bc2368460804f 0x1564336863b0dee)) (q (w 0xa6110801d128a 0x13b4094859f031a 0x88400e80470502 0x195c32c83ff00ba) (w 0x18ea016c8d30f3e 0xb423a855917ea 0xa043cf8131004e 0x9e32b805d11a6)))))) (q (q (q (q (q (w 0x13b408480611385 0x2fdc0c68097096e 0x22341cf831d05da 0x281c2ac81010c76) (w 0xa2c29486950306 0x1adc013800b0502 0x88402386510dbe 0x7432b865907fe)) (q (w 0x251445e402d80ba 0x184001879311f2 0x5240e440018002 0x19b404b810900ca) (w 0x194436f8281128a 0x11c00e86bf0dee 0x195c110865907fe 0xcac084400380ba))) (q (q (w 0x140c682e105ca 0x18ec00081310006 0x1b7c37b802d0ab2 0x11c14086510d7e) (w 0xffc02e8221003a 0xa2000c6570cb2 0x9e40c880eb0f26 0x167c446831d031a)) (q (w 0x4a44f08a0705c6 0x1964013800109ce 0x174140828b0cae 0x1cca000c00b067e) (w 0xa9434a8183063a 0x4a44f0889f05c6 0xa2c16d812309ce 0x234c45b86530502)))) (q (q (q (w 0x11e40f240278fb6 0x156415e82930c76 0x37c19f82810346 0x9c32887010daa) (w 0x884023800b0002 0x7432b865907fe 0x12dc001400180ba 0x4a42ac863b0017)) (q (w 0xc8c1768bf7031a 0x196402e828110d2 0x9e3ed80010cae 0xbb45fb818d0015) (w 0x16fa005c65900ba 0x1e2c0988003000a 0x18ec005832b0646 0xa0432885590dbe))) (q (q (w 0x174110801d008e 0x432b865907fe 0x6343c58028805b 0x4a44f0859f0556) (w 0x195c02e8281005a 0x601380010cb2 0x210c18e813f0fed 0x228c17182b1134a)) (q (w 0x19644d8812913c2 0x1f6c45f82810516 0x92c46980011176 0xa624e8b08804f) (w 0x210a016c5751159 0xc602181f5058a 0x12742cc84471159 0x15c43fb80af1116))))) (q (q (q (q (w 0xde13c857f0492 0xdc13c80df0061 0x22ec149802d0336 0x92c02e800111a6) (w 0xcc442140318502 0xc43fb895103c6 0x22ec34a8279005a 0xc6125800111a6)) (q (w 0x4fc198802d03c5 0xc415888430fee 0x9e43ed88bf0d2a 0x92c46980011176) (w 0x140c68740805b 0x1b7c31d800b0006 0x8841ff86510ab2 0x228c47c86570cb2))) (q (q (w 0x17400e80470502 0xe013824b0002 0xc01689a50201 0x445f828b004e) (w 0x2042001c24b0fb6 0x445f8003140e 0x16a000c7db0496 0x136c35f40039226)) (q (w 0x1952002c65909ba 0x32c32b400b8196 0xb61c48488804f 0xec2018c8ff0a91) (w 0x43c02d40378702 0x9e41678a9a808f 0x17627489748093 0x2dfa030c1b90e11)))) (q (q (q (w 0x18e0f981f5037a 0xf8c02d406586aa 0x83c10381150216 0x25e28d881e811f) (w 0x2ae3cb86470f05 0x30c5c8838d091d 0x60c3f740eb894a 0x2e4422986f281ff)) (q (w 0xe943d380328203 0x2ac41980c91206 0xeac2798c3b00f2 0x406080884301be) (w 0x12a40c189c51721 0x55432c41018202 0x77c18388410202 0xe944d882568203))) (q (q (w 0x256444241098156 0x43e1e488608217 0x237208ac0790d6d 0x1e4353412980f2) (w 0x4fe03c86be8263 0x1a20a4c0790ca1 0x1aba034c0ab00f2 0x1b0a0aac0ab00f2)) (q (w 0x1b1a0c6c0790156 0x23320c8c0ab00f2 0x1a7a0e2c0ab00f2 0x2ac22e41c98156) (w 0x79605586a283c7 0x7520fdc0ab08bd 0x1e427641d58156 0x2ac03c8a52846b))))))))) (q (q (q (q (q (q (q (q (w 0x2ac03c8376848b 0x1e4055814a84af 0xa5e05586a48297 0xa7e03c80ab0831) (w 0x119a15ec0ab1385 0x2ac03f42c78156 0xb76055847080ff 0xb8605580790ff1)) (q (w 0xb8e055807916d1 0xb9603c80ab0d0d 0xbb605580791591 0x412177c0ab1549) (w 0x1932082c0ab00f2 0x312194c0790156 0x1e407240c58156 0x1e413240e58156))) (q (q (w 0x1e4055805084cb 0x1de055807680a3 0xcbe05580791529 0x1472198c0790e5d) (w 0x1e401543478156 0xd2603c836c8057 0x1d3a1b0c0ab10e1 0x1ea1b1c0790156)) (q (w 0x2ac0fc407b8156 0x1e446d41f980f2 0x1e401943698156 0x2ac15040338156) (w 0x2ac16942a180f2 0x1e403542d380f2 0xd76055835c80d7 0xcb605580790659)))) (q (q (q (w 0xdb603c80ab0841 0xdde03c80ab0b29 0xde603c80ab1265 0xdfe03c80ab129d) (w 0xe7605580791239 0xea6055807907f1 0x3421d6c07907ed 0x612068c0ab00f2)) (q (w 0x12120c2c0ab00f2 0x284a055c0ab00f2 0x1e400243c380f2 0x1e61b7805a800b) (w 0x4521e4c18d0229 0x7ec36f43e38392 0xa7414d81f483f7 0xfce0f181908537))) (q (q (w 0x4c21fbca09107d 0x12fc25e82dd09a6 0x16d42d9811485bb 0xff62b688b087f3) (w 0x105e00783370425 0x29f21fec51507f9 0x174403e4419831a 0x107660985ce80fb)) (q (w 0x2502210c0bd0919 0x5845b5445d8356 0x118638a819088bf 0x119e27984c71409) (w 0x3d21b6c36d0229 0x39a07ac17916de 0x7120bcc07500e2 0x15fc1b5446d8bc6))))) (q (q (q (q (w 0x11c616586c486d7 0x112e1c6844b0799 0x8ae0f8822b03e5 0x8ac0dd83391005) (w 0x112c02d84250712 0x2322212c03f0596 0x8ac001444b81b2 0xb2c212800f037e)) (q (w 0x113c1e5422b807e 0xb3c06a42cb8746 0xb3e4a1889c81ab 0x352212c2af12e5) (w 0x50c0ea40d58182 0x4b448486630bca 0x21cc5ec8977124a 0x37c577833f1132))) (q (q (w 0x97c49588a7115a 0xd541a88b42825b 0xac43f641438612 0x10c2c18142889f) (w 0x24ac096884f1456 0x2bbc50d825f0d12 0xf8a096c30705ee 0x71212fc0a90162)) (q (w 0x63411b44738d82 0x11e61778562846f 0x71211bc6cd046d 0x25aa23dc50d074a) (w 0x62223ec38309aa 0x49c08341398272 0x59407b4127811a 0x1674111862e81ef)))) (q (q (q (w 0x123e0f1871c890b 0x2292249ca0f0229 0x1a437e44b58bce 0x213c0008820896f) (w 0xa640298562898f 0x2a1413b4053950a 0x68c15380531102 0x9de26087e280a7)) (q (w 0x2e42153c6431085 0x422260c2790956 0x494196410989fe 0x2e407a412589fe) (w 0x7bc3e581bd001e 0x2ec02d41ef807e 0x1356244848d071a 0x18b20a9c15f02a5))) (q (q (w 0x10bc53844db8bde 0xef62d0859d077a 0xeee27983bb1409 0x10be3bf8ac50791) (w 0x2ce24181ad0165 0x22ca26ec14f12e1 0x191c44744e38eba 0x5dc22544e7906a)) (q (w 0x129406a822b0897 0x240c3d3818c81ab 0x16dc043834908ee 0x21c0c683488457) (w 0x12845128b908693 0x240421044ed8306 0x122420185a08843 0x1fa03cc05900f2)))))) (q (q (q (q (q (w 0xd7c1eb823b0d92 0x27dc4b186cd07ea 0x29ec4a186b30b26 0x1fe2d3854f0bba) (w 0x3c1ef83e7008d 0x166c1068207011e 0x23e46780b8808f 0xe3a016c02d09a9)) (q (w 0x1284060848b119e 0xa14251420780ae 0xfec1bd811503c6 0xd7e4af8ae70906) (w 0x1a5a135c26b0905 0x13721ebc1ad0162 0xa240f1414d829a 0x61413243e78322))) (q (q (w 0x2a44241847f0152 0xaac48f83810156 0x2c431c8a468157 0x7920c2c2ab0946) (w 0xa140f1408b8116 0x4c40ce81e287f7 0xe163cd83848917 0x4c41b486d10165)) (q (w 0x135631a8aae8167 0x1376191852b1039 0xa7a27ccb4b13a5 0x2884576819d0b1e) (w 0x79615588f703ca 0x1a214fc5e10c41 0x1cb41938325145a 0xcc42e28acf02de)))) (q (q (q (w 0x14561558ab28663 0x23f2047c08f0919 0x210a28ec8ad1866 0x147432380d311fa) (w 0xf541e883e28a57 0xf564a4885487a3 0xf8e00d801d0531 0x14ee44c87431101)) (q (w 0x105e0398071082d 0x9422acc437001d 0x10a42a2455d8c3e 0x13344304429886a) (w 0x11cc0fe443590ba 0xb7426784bc83fb 0xba6174887685bb 0x122a082c10505b9))) (q (q (w 0x2a1c5108a5f14ae 0x11ce0aa873685bb 0x20fa023c0470b39 0xe3a245c7db171e) (w 0x63225ec49103be 0x161a267cb49074a 0x1f6c2c145678fb6 0x15c63ed86488adb)) (q (w 0x221a2bec7db104d 0x1f6c25845838fb6 0x161e3ed88788963 0x22da2c9c7db0d35) (w 0x1f6c16a45958fb6 0x165e3ed88b085ab 0x21a22cfc7db0d39 0x1f6c40645b38fb6))))) (q (q (q (q (w 0x16fe3ed86988b6b 0x36a256c7db0959 0x1f6c0f440db8fb6 0x1b63ed806c83d3) (w 0xfda004c7db0011 0x1f6c1a543f78fb6 0x132e26584e68697 0x17161a586470635)) (q (w 0x16d2261c4c309cd 0x2e342cb45b5911a 0x17b64d28a408bc3 0x126218dc31b0bf9) (w 0xb0406b44998496 0xb062fc86b081af 0xda2165c5730595 0xb0c1b54369803e))) (q (q (w 0x34638280d086d7 0xa12fc01b04bd 0x10b40814003893a 0x80e3458202885b) (w 0xe522f9c2ab123d 0x15fc26042c5858a 0xdde5838376872b 0x7e2032c35100c9)) (q (w 0xf9427341f98502 0xf961f584e686a3 0x139a1eec3dd09cd 0x144c27343e987d2) (w 0x144e28b84e687d7 0x139a1f0c3e109cd 0x44c27341198232 0x43608684e68227)))) (q (q (q (w 0x139a088c11109cd 0x2f0c273411b8236 0x131626284e68a2f 0x1482264c4c909cd) (w 0x12cc08f44e78966 0xfbe25983ee823f 0x149a009c4b30025 0x2d4c02344b38966)) (q (w 0x148631b855a808f 0x104a017c4fd005d 0x128410145278506 0x2e407a84468407) (w 0x7bc11881a90c5a 0xfc22c825b04ea 0x1ec20d4c2550746 0x3a0f7c2a51552))) (q (q (w 0x25441fb423196de 0x1ecc444425b8f62 0x156e4e888848747 0x1aa447b83d10209) (w 0x11ac31d806f0512 0x219a082c4f50a9e 0x4422e42e785ce 0xf4632381028023)) (q (w 0x5ac1e4445d8bfa 0x5e4262416b82de 0x191c2fe416f8426 0x17e625289128793) (w 0x2a641dc8137134d 0x100c5338c11098a 0x311426243b9945e 0x13221f6ca2f07da))))))) (q (q (q (q (q (q (w 0x26822fdc4c3124e 0x16cc1ea8323121a 0x133e3bf84ce8c2f 0x15220fec23b03f9) (w 0x131211dc45107d6 0x2a3a228c1190a26 0xe721e5c3cb0866 0x3c4074439d874a)) (q (w 0x3a62a48543172e 0x16d2078c11b0989 0x1182157c28b055e 0xe943d38b150eba) (w 0x25c2219c46b15f2 0x118629480cd0372 0x3e44e789690995 0xfc1368b430782))) (q (q (w 0xe9c00780e700b2 0x1ec42e282a504f6 0x14a45b1846107ee 0x132a07cc8330872) (w 0x13f429981650a06 0xa944b4824b1086 0x1ec401f81659066 0x14a45b1846107ee)) (q (w 0x3e421388330872 0x13f407b892484f7 0x92c2658843139e 0x9ec256883112d2) (w 0xa9423080f9084e 0x10e4419883d0f62 0x132a07bc52916c6 0x594066809f130a)))) (q (q (q (w 0x25a426440f98f62 0xe9c01f80f902b6 0x10e45b180f700e6 0x20cc1fb87b10a52) (w 0xf0c37881d481ef 0x1d5448489710282 0x13f422286b9124a 0x44c26440f98886)) (q (w 0x24a40ae8b208283 0xfdc01f834b0306 0x2c820aec4a9054a 0xfc0c1892902a6) (w 0xfdc1a582a50952 0x2b6426241538f62 0x2c840af809f019a 0xfc25489290306))) (q (q (w 0x57e1fb834b054a 0x9cc09e82f50631 0x57c421868303de 0x3f40ae845311f6) (w 0xa940c184a902a6 0xfdc01f81030696 0x7d40c98b7e81fb 0x15fc024803f04f2)) (q (w 0xfdc08187b1054a 0x25fc4e541538696 0x1d0c1e380cd06e6 0xa9441980c901ee) (w 0x20dc4218579007e 0x1ec407e83f702a6 0x19d207bc7690206 0x3dc2528b2100e6))))) (q (q (q (q (w 0x54c07e803f054a 0x40c3d883f70af2 0x126c25287a481ef 0xd2c07b839700c2) (w 0x1ec407e83f70372 0xd4c03140618206 0xfc41c857900c2 0x1ec41fb834b054a)) (q (w 0x234c42040618206 0x3ec2d4854681ef 0x2a414b824481f7 0x291c31d86671212) (w 0x1d2427985191086 0x3f603088311026 0x141c39d89910c25 0x100420488430986))) (q (q (w 0x3f42a486430872 0x128441980c90702 0x20c43d882a501f6 0x20b433f88fb00c2) (w 0x40c41e80f705ee 0x176c30c40fb8696 0x185433580fd8c26 0x84407d8837088a)) (q (w 0xbdc18580611062 0x3ee1a5883d01ee 0x11144c480fd1075 0x3f641e80611062) (w 0xd2c4c48aef1075 0x9407e883702a7 0x3ec0de81f10336 0xd4c41e80f70616)))) (q (q (q (w 0x18c12e827904e6 0xd2c15282d100ca 0x2bbc10a402587ee 0x6f40a9819b0332) (w 0xd2c17b883d07ee 0x19ac2ee861080c7 0x7b412e8aef1076 0x210c41e83f7054a)) (q (w 0x130a032c34b0c86 0x2b540b0883b06a2 0x210c18e833d13ee 0x7bc0f0806481f7) (w 0x190c03181b301f6 0xfdc47d830905ee 0x40c1a5883d004a 0x20ca031c83d01ee))) (q (q (w 0x15242538439006e 0x9e40e7800f02c2 0xfdc1a5806304b6 0x18441881030f62) (w 0x20f201bc0250072 0x1a54420806391a6 0xde1a580370d1e 0xd3c42081c70e55)) (q (w 0x9b403880750d1e 0x15ba032c34b07ee 0x3ee03a82590722 0x5407d806503dd) (w 0x9b40e081ed16fe 0xfdc1a582a5006e 0xbd201bc0610206 0x2514416883b0956)))))) (q (q (q (q (q (w 0x204c34688410002 0x1222032c34b06aa 0xe04419849101da 0x20f422283b106e6) (w 0xe43d8806501f7 0x19603088310206 0x40c01c80fb0f61 0x210a01cc0611062)) (q (w 0x27542ed85f70cca 0x3ee1fb834b04f2 0x3ec22d88fb0a69 0xfdc1a5827900c2) (w 0x19401c839f063a 0xfdc1a58037106e 0xde01281030f62 0x17c4ea89151001))) (q (q (w 0xd4c41b8039088e 0x5dc0be8357069a 0xa9401280370306 0x40c3d883f70696) (w 0xa3c0a940259072 0x20c441980c9148e 0x1e4201bc81300c2 0x2bbc253803989e6)) (q (w 0x1a3c3218843006e 0x40c3d8834b01ee 0x9403086090ada 0x279404381d4806f) (w 0x249435c82a71572 0xac41a5833f0372 0x1844188813106e 0x3dc17b882d0206)))) (q (q (q (w 0xd2c304856d006e 0x20e201bc02500c2 0x9401b883d0aea 0x1344084402587ee) (w 0x6e4333403789ee 0xfa41f584c280c3 0x3de1f4859a80cb 0x1c4a07dc10d0989)) (q (w 0x16a07ec00f0416 0x166c373810986a2 0x426084859a82a7 0x11b207bc5ff01ed) (w 0xd4417a415d8bca 0x130a0b0c59b02bf 0x57c129800f0a26 0x130c0ad80fc82cb))) (q (q (w 0x3dc1a88b7b0992 0x5de1f2859a81fb 0x46a0bec9530b35 0x64e08981770f42) (w 0x10a0d9c3510b41 0x71e0f581ed0afe 0x130c26288e904fd 0x1c9a0e7c65d0466)) (q (w 0x1e220f0c4f10292 0x1e9c19641ed8712 0x173c17b80fc83df 0x226a105c05900ae) (w 0x127c3f84253859e 0x167c304833084b3 0x219432f87631136 0x100c261425b90ea))))) (q (q (q (q (w 0x97624684910a6e 0x132426284031741 0xcba136c25d14c2 0x53c59a416d82da) (w 0x9ee46a814684e7 0x7a432e840b1531 0x9fe61d81df0b3e 0x197c147c0d300c1)) (q (w 0x1d4c2458c3b05fa 0xb3e1f080bc854f 0xb46248838d1531 0xbd647482fd0bf5) (w 0x7d2184c3c9054d 0xa9a185c0430ada 0x6fc57f43198c0a 0x10c2b6830b03e2))) (q (q (w 0x9dc00185770c8e 0x16415282a70612 0x17820dfca9900ae 0x100c20582d7032a) (w 0x239c18c8491056e 0x2a6418481bf0336 0x6fe61d82fd0aee 0xdcc2cf8b0f178d)) (q (w 0x66c32384910c8a 0xa9c33b80c3037e 0xc2e1c6878483e3 0xc6643682b51021) (w 0xad44028a290ff9 0x2f140ca88648663 0xdcc20183190662 0x7c433d85d10922)))) (q (q (q (w 0xa9c33b819b05fa 0x2a640618309037e 0x47c07384c283e3 0xa8c32286730676) (w 0x28405f80f303ba 0x1244201838b0672 0x30c17e81f10356 0x15c15382a50cee)) (q (w 0x123208fca99037e 0x19720f8c2d10962 0x7ac323856d0c4e 0xdbc0dd81ab01ae) (w 0x7ae02184b10842 0x1fda168c10f130d 0xb4415b87e115d6 0x1fac48687f685a3))) (q (q (w 0x43c333886c8673 0x131219cc339056e 0xb442fd83dd006a 0xb4602b80cd1486) (w 0x4c2738163001d 0x4e02b83e107b6 0x9f41da83b70535 0x2f4009807d06e2)) (q (w 0xb4415189d90376 0x62402c8339063a 0x7ac1c6848900ae 0x9dc0df8a9903e2) (w 0xa941538309023e 0x4e153864505fa 0xa03ec3510bf5 0xf5208fc30d061e)))))))) (q (q (q (q (q (q (q (w 0x299c0ca41899316 0x30c18541958922 0x7ae2838790837f 0x191c0f8cbfb15f1) (w 0x3064574885284fb 0xa6e2838ad5103a 0xa6c4328ae910cd 0xdd414f83e68537)) (q (w 0x169c0a3806f09c6 0x11ac45d88b51812 0x21ec43688590a12 0xa9e14d87050fee) (w 0xb4640e8a390cc5 0xc26426852d1315 0x1222185cad51085 0x131219cc5fb07da))) (q (q (w 0x85219dc4c9145e 0x2f45ff858100e2 0xbd429b83e1098a 0xbf447383390bf6) (w 0x97454b42159532 0x85421642f58922 0xbf406982a705ea 0xbf406982b31532)) (q (w 0x123208fc11f0aee 0x1ed43fb42158672 0x20dc486833990da 0xbf4069845d023e) (w 0xd442fd82f4823f 0xc2a17aca9905fa 0x47c17a82fd01a6 0x20dc3338338867b)))) (q (q (q (w 0x11741a884c309e6 0x47c54c82fd01a6 0x23f441b411f867a 0xce4451434b81a6) (w 0x34c22e811f0696 0x47e125833d05fa 0xace17a86470565 0x277217acad51175)) (q (w 0x2e2c43d839b0a0a 0x59e0b3816c8673 0xd120b6cad50fed 0x21b20b3c34302ce) (w 0xce40b3c16715aa 0x1c1415982f502da 0x2a6408f83f10026 0x22b4191884e8567))) (q (q (w 0xcf617e864710c6 0xd2e45d832310a5 0xaca1a6c0cf0541 0xc2bb811f067a) (w 0x1232159c30f061a 0x1fda03ec21500fa 0x72e1a281cb173a 0x230c1918a89186d)) (q (w 0x4c32388630396 0x1914159811f05fa 0x72e61d811f823e 0x130c159c4f3042d) (w 0x1f424885d10772 0x47c06182fd04fe 0xbf4069830b1532 0x56c2fa859a861b))))) (q (q (q (q (w 0x17341a884c30992 0xc34587859f0616 0x2a640e582fd01a6 0xa8c0ee80208617) (w 0x290c0bc89a901e6 0xee419d84c3017e 0x9fc03e84910ba2 0x6fc061830f05fa)) (q (w 0xb0c33b81cb1532 0x902079c11f0616 0x22d445181050a9e 0x2b543b9885910f6) (w 0x228c191884c820b 0x774323851c83bb 0xfc417e80f3020a 0x72c18586770336))) (q (q (w 0x4c54c811f037e 0x4c2e681948027 0x30c17e830b0cee 0x4e54c811f037e) (w 0x21b40e5810f14e5 0x4e12582fd0026 0x1312079c1fd11d5 0x28fc264410594c2)) (q (w 0x2e2413688e90e96 0x131419d8ba0823f 0x130c5308116832b 0x1e5427984c5022f) (w 0x66e009811f1086 0x6fe0cd81eb1085 0x1b2415084eb0b35 0x176c121815d0c3e)))) (q (q (q (w 0x11ac57c85070f4e 0xce41f882db0b16 0x2e244718ad5107a 0x7f60698ad48397) (w 0x6fc0cd88430396 0x13cc56a81ce8337 0x2e0c06988430cce 0xcea0cdc19b0d16)) (q (w 0x6fe244848d14c2 0x1314279811f042d 0x1274009848d14c2 0x8c01641cb8336) (w 0x7f4246813d05fe 0x4c0e5819b093a 0x4ec2a6402d9086 0x130a09dc4591506))) (q (q (w 0x7ac2448a670072 0x128404e802d0942 0xbec05c4039805a 0x66e1a8825d013b) (w 0x1284047820f00f1 0x130a03cc2071712 0x13cc56a808f94d2 0x128403c80d30f2a)) (q (w 0xe64218039005a 0x89c03cca670b41 0xb20e5c5cf0622 0x2e2201cc0390406) (w 0xa6c10a41fd8bf2 0x83e0098812840f 0x83c0fe867f14c9 0xe40168013004a)))))) (q (q (q (q (q (w 0x59c0b6402d8ed2 0xc742e2803985ea 0x12cc03a840f0426 0x8c20b8b730a92) (w 0xfc4204849114c2 0x47c32d8b890e96 0x59e4da802d0026 0x20ac4118ae91049)) (q (w 0x1694583816682db 0x84c18e803882cf 0x19bc1f78075081e 0x29842438b4d0046) (w 0x2e241f883010026 0x2a0406882588073 0xe9436b875d0732 0x2be456c89df08d6))) (q (q (w 0xe20fecc090a0e 0x7c1b984910b8a 0x14fc08f816d03fa 0xe600981670cba) (w 0x1a4c29b81170329 0xe601c82a70026 0x6fc0b687bf03f9 0x238c01cc0130072)) (q (w 0x3c19b8162822f 0x286431e866f07be 0xc045c48a61090e 0x5b653381e682cf) (w 0xbec0b688f30141 0xc04248814514ce 0x47c3238117115a 0x47e009802d0072)))) (q (q (q (w 0x150429f853702cd 0x1cc04141678c9e 0x3c214859a80e7 0x1224533807316e6) (w 0x47c530863d02ce 0xe40168647022e 0x14dc24640738026 0x1322041c5fb0986)) (q (w 0x4f409b849114ce 0x12445d08104822f 0x173c113865d00f2 0x41600981170622) (w 0x2b5461986470059 0x47e0398039020a 0x20ac2f688d51679 0x47e0398013023e))) (q (q (w 0x191c0b3c507186d 0x6562f68c0e82db 0x4f45a6838f023d 0x47e00980731356) (w 0x1c406384b301d1 0x2ddc108865b00ea 0x168c4658229032e 0x4c2038c01514ce)) (q (w 0x78c0e4806b0d76 0x1454154819d14ae 0x1fdc46a88590522 0x21b42f688bb10f6) (w 0x176c57c882b0ee6 0x12445be835b00e2 0xb408289ab023e 0xe603980390026))))) (q (q (q (q (w 0xe2c323819b14fd 0x23c2798b890cb6 0x1284244874b005a 0x7c445640718072) (w 0x1074467809c80e7 0xb4038864700e6 0x12842448a67172a 0xa6c60440718072)) (q (w 0x299c03885fb0396 0x2e5424480c106e6 0xe601c84a10026 0xe601c83c90059) (w 0x1274244838d1711 0x191c2798c3680e3 0x4c530802d098a 0x1ce016816d091a))) (q (q (w 0x1c405182070329 0xe424e848d0026 0x239c1de819880eb 0x1d432385cf040a) (w 0x1cc06080b90006 0xe2424680a3032a 0xe4038849d0912 0x252a01cc013005a)) (q (w 0x1c601c8491133a 0x252c09b85d30621 0x1ce5c180130992 0x1df203ac5070239) (w 0x141c3338c19129a 0x23e01c8b830c06 0x23c46a8a371169 0x1c41b98a6700e6)))) (q (q (q (w 0x4c01c8b830c06 0x1a2c24e813a80e3 0xe4101803900e2 0x29fa016c02d0c8a) (w 0x73c27987910c8e 0xb42cf864f0012 0xe413e81ea8073 0xb42cf864f0012)) (q (w 0x1c600986928073 0x199c0698647186d 0x124453384670012 0x19742e7813d026e) (w 0xe4016859f00e2 0x122406084b08073 0x1c6089833b0922 0x12c4530833b0911))) (q (q (w 0x23e015849680e7 0x18e4142882f064e 0xe942f388130526 0x27641d86670cc6) (w 0x272060c1bd0add 0x37c05185c50372 0x229414281e481d3 0x21cc41081c5167a)) (q (w 0x198c1d284b51216 0x22645ec875f10c6 0x1cc2e280e90c8e 0x4162e2809c81d3) (w 0x18e414287a7011d 0x17141d288210526 0x103c0828647011f 0x4642798179001e))))))) (q (q (q (q (w 0x3a4533833b0986 0x4c051807301be 0x15d40604073805a 0x27c03688390183) (w 0x27e0dd819880db 0x3a611685670c59 0x191c0748bc9013d 0x16140bc86d900da)) (q (w 0x2fc17581190236 0xcec0a284070986 0x1244258837314ce 0x24545c48073091a) (w 0x4c016803900e2 0x45426983a880db 0x20c421f85e70efa 0x20dc41d8ae7073a))) (q (q (w 0x19841218813105e 0x17143828ad515f2 0x163431c82e080e3 0x157c0d2825b0526) (w 0x268c41084b50ac6 0xe2c01180890c8e 0x1c45c4830107e2 0x194c258848906e6)) (q (w 0x90c01c87cf05b6 0x1b456a8af90cc2 0x28c01680130b8a 0x191c25a808e80e3) (w 0x28c03880df013a 0x1b456a8af90cc2 0x1d62038c0130b8a 0x158c04e8073851a)))) (q (q (w 0x1984409883b0a9e 0x4c2e28ad515f2 0x23c0398562813b 0x191c4d18821096a) (w 0x12c41b980df013a 0x1984038848d0922 0xb40368af915aa 0x1b622e80170026)) (q (w 0x1c60c981190be9 0x1562039c3510992 0x168c090820d008a 0x12240b18a67080e) (w 0x4e45308b4d1432 0x23e4ff80b90962 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389091381),(1,1013427027637010588),(2,1824026574669053956),(4,1144046261781397630),(5,15704498268),(6,905329640121639065),(7,13825851550),(8,64079820763150776181948568),(9,139102516674741),(11,2080894),(12,145138219417609),(16,13423149193),(17,810737553594581141),(18,12215287865),(19,1917053),(20,8892344070555641061536),(21,2877899257575834312722),(22,139103322153152),(23,572025878663045184),(24,9445746390015396536382),(25,28412893058756672670122008),(26,123160269275287),(27,4686035998008068800536),(28,9372085532105868116160),(29,4464440855001540362265),(30,12396644407632502292552),(32,11275534473),(33,13423018121),(34,126457260597442),(35,1071986469458370715),(36,8892235973167320187033),(37,4631060530),(40,382843905034723349),(41,1035879045948416041),(42,1139541563380555949),(45,13691617436),(46,68725181661261),(47,77380144857966264375058601),(48,123157517164606),(49,16107618429),(50,129207717453914),(51,1648379043718709279),(52,222656339492894),(53,1747458785141817348),(54,76776124651989673843359931),(55,5503410211),(56,8892393622245230207066),(57,8892393622246438428762),(58,76773873933021752322646068),(59,117571651902203390482202628),(60,1062978718099087530),(61,2292105426830756205890425455869956),(62,972894631259226202),(63,69826572542042),(64,9371954898027779883176),(65,9482639880914413764698),(66,864788446912544936),(67,69826572148783),(68,13020446739),(69,14499438098204355371012),(71,1477503815606538737929455882870678854245012276887487217813),(72,6308454419),(74,1008908583192756275),(75,123157382684724),(77,382851601817575460),(80,873787398487720084),(85,168800160858371721634560242906961337876484),(86,562996688168656921),(89,14124710800984834217077121922566864900),(90,10182981046451145187346),(91,873797844385079445),(93,959373384130732181),(94,959373385405841557),(96,8892402627246200004771),(98,152462619176768968098183432978306431131652),(99,1080978823360118984),(100,14228570195),(101,15704498285),(104,2877989338365145849879),(105,1144019870952112191),(106,70125556755953532657803417),(107,8560113508450185797768),(109,72846082666530256543350977),(110,7121271975399778410646),(114,2576175530366135190105703913455620),(115,123160269275294),(117,959377234502000793),(120,999905782454829146),(121,2292184664362925192092011630706718),(122,557138306830746684840423358600),(123,1062978720179544154),(124,524924964221175057589882847256),(125,122056462278746),(126,71335294367421991145013338),(127,1085491218744877209),(128,905329640188846233),(129,1491064),(132,8781713157801966272602),(133,8855391988327757127764),(134,87421711769690),(135,123158187991104),(136,873787398689087578),(137,102814874558554),(138,1747438439814627332),(139,117111411417178),(140,102815008776282),(141,873801142919979098),(144,1085496718316355740),(146,38386973855481130268442670),(147,1270046982769172501),(148,1769956437951479812),(149,382841706615603229),(150,1139539913777676481),(152,1783467236833591300),(153,3136315825087020687397),(154,72846451614928575923609761),(159,1823999633479925764),(160,111063225049178),(161,77682819007682450011005064),(163,7181320242),(164,1805985234970443780),(165,274851404030367041795370975285),(166,5704769567),(168,14228111443),(169,72846562344939210748952666),(170,224855362748446),(171,1071986469458518211),(172,126458871316605),(174,1765480880501809182),(175,1058457525815828570),(176,8781713157803375812698),(178,71335294340400943606489178),(179,1035933479894769755),(180,68725181620297),(181,240183944479044117070688296964),(183,70730425444587573009924186),(185,10625612834976808796184),(186,85216312385589),(187,1071986469458436186),(190,596759038729742038647629684905),(191,8301940156211544694937),(194,4464494911942574907421),(195,123159530176595),(196,837739357733240897),(197,10846937743311715508232),(198,213860246470686),(200,217708537167902),(203,102266125508775),(207,12886401088),(208,8634085138378200703082),(211,10773132750418941878306),(212,40047699464044946055917370423402373273),(214,46734747664413),(216,11476992165),(217,1062978718434410586),(218,77380144857966262831407275),(219,161631296610338),(220,15033876575),(225,8892402627246200119465),(226,215509513912350),(227,72844569826326987182211224),(230,569490804491656017881661161500),(231,140754468716634),(234,23576414872910430543773720),(235,571987942156083236),(236,436899197338787871),(237,126458064846870),(238,9371954898022007578687),(239,117111478722713),(240,307037240588872625724108013572),(241,1787965338231652356),(244,1008923427942727861),(246,1040448625468580035),(247,38386420390108524198707246),(251,17047150718),(252,145655808398740798462218469552978154110980),(253,1274554980711415812),(256,8892344075503913148573),(260,8892393616748611903657),(261,9335110974216817090650),(266,1053961074356207706),(268,5503475762),(269,7181197362),(270,292768064398008357),(273,864788446912536744),(274,8892389116447317893286),(277,4686036006803759128580),(280,7600932352364429648023),(282,237712598388891330329757057028),(283,38387527208270343327563806),(285,9445818456958437687386),(287,9298230999066430881948),(290,1765480878152605755),(292,8892402623947866644649),(293,255),(294,1157557611157397679),(295,15705358461),(296,1080992568865448030),(297,1080992568462540868),(298,8892344063958369771673),(299,16118613646843081443872544701680943108),(303,25692477869176789232009237),(306,307038147393944822736010575876),(307,91882494654149093275009056),(308,11216124835161333678124),(309,3615944689499939184691),(313,5503442975),(315,864783497633407033),(317,9371783757939646226514),(327,9371954901326583218303),(331,216060678782980),(333,8855491103258989027419),(335,508966138701946927),(342,2287662005008608698387),(343,92367097372725),(345,1144036913785028790),(350,1751946989861617668),(352,9445818463007362638025),(354,62266800977619705291587720),(355,1769961388371099652),(356,116559507513384),(357,8892371093803075444872),(359,64382863973879465500647514),(360,8855491103255029334075),(361,14462819371419339022382),(362,864792845495992472),(363,1080969470866358308),(364,1085491219281748149),(366,2190765179334813285803983429115908),(367,16912449656),(368,1906771832616264286537480967405586),(369,314470623812568932016309551134),(370,4686036006804161781764),(371,1080992566315163712),(372,1080992566852034632),(374,1751970081485447198),(375,213861655527428),(376,1053942375946821705),(378,1144046254264377406),(380,13691740341),(388,628946084140235192474943619137),(393,1035930177400324161),(394,4685981954812540526665),(395,1067471873238204571),(396,9371810772940340797497),(397,126456723570745),(400,864793395251372142),(404,314474552489445781034869555204),(406,2877980340513350729758),(407,279798025736176287515788148740),(408,67706708843889218244059193),(412,1144024264098930767),(413,128656082157658),(416,38387564232374426289176641),(419,213860581916676),(420,314474553079696556497685430276),(421,9372026955617119248447),(422,449193827980232603962221505238594473893911),(424,129206375243866),(430,118780098043404113621958660),(431,8053077279812897798470057282666500),(432,279807698323414913204411940892),(433,18777536180887911267530679159309434884),(436,3136257265096450080786),(437,72846082571938719637774489),(438,274851403513696068247367155716),(443,14499627259835474739218),(444,2576145823432228054244424442675204),(446,544982288115867673),(447,27808430166953311097602052),(450,97926570480519812097810498),(451,15503884372),(455,112163609419970),(457,139650191442011),(458,72846451641938079059976361),(462,14352138905328888275009),(465,1135023662652178502),(466,8523595823),(470,117269973809090646937665540),(471,126458870620270),(477,76775054646251209176285279),(479,8855392028460267176034),(485,72241878047170969931948168),(488,1892472),(490,12483231802),(491,4021773059120744013853),(496,112713566543962),(497,3758530565),(498,129206240960602),(500,129206509461594),(501,123710025097306),(505,23576488659887275137712132),(508,14315236411082597957636),(509,14647012061241271402500),(510,1080992561953177711),(514,1080994218401947820),(521,30789882757155),(524,29017208394613598349279262),(525,1486240109874995269),(528,972894631259185314),(529,123159329726664),(530,544964695325745172),(533,13624737991),(535,2576175530366282628938758151700484),(537,4685909895569235050562),(538,8265096213702239805504),(541,98959805005829),(547,132507192058014),(548,1080992565509857332),(549,65289410719602951413031065),(551,1035911485299564597),(552,123707608784986),(558,120),(559,122608902725799),(564,8301940162808614428822),(568,65289410674559257953902740),(569,201765618565150),(571,68726725189715),(572,1751937640858533892),(573,14462819362624118571073),(574,6107603021),(578,5192893617573557370556499038159016),(581,105565331324985),(583,1490727762825199620),(585,1747465379996991492),(586,77380144857965714686615757),(588,1892478),(593,382836758209249309),(599,7822284280644410130516),(600,123159866572952),(603,167680758104094),(605,423388948615307290),(606,7859231816389028421780),(608,72846451646458171361763497),(609,14899822682),(610,14899429466),(611,126456320917629),(612,13557252186),(615,14352138899831330062401),(618,54431530131476),(621,72846488553457669969150128),(622,4685909895017734299704),(625,62129655398479),(626,8389402701),(627,139653010939995),(630,8892344070555104092313),(636,68725986926624),(639,69825498677279),(646,69825095802911),(649,123710024704090),(650,544971292596912173),(651,873787398823305306),(653,98962556837940),(655,105563922063512),(656,3652874208093711826997),(657,8855301948772145037422),(658,130306423758996),(659,3758530595),(661,1144019870951415899),(662,9372026982012914884704),(669,1035951073825644566),(670,1008911882130546798),(677,8892344075503443386521),(682,130307631620277),(685,1080992567657341012),(686,8855473086110156972126),(692,69823350898719),(693,596756921522908011636685324451),(694,131957033582792),(696,17047535798),(699,139104395993269),(701,68726054101069),(702,12080578612),(705,14228062292),(707,13422755912),(708,9445602261084432310432),(711,436900845263757333),(712,4058770143806306787407),(713,1157564759124213952),(714,16107110512),(715,15704457322),(716,8892344072204908503199),(719,1157564758318907584),(721,1071985917353828522),(725,508967238213574701),(726,9298212947831596884025),(729,12885884992),(734,68727060734029),(735,1157564759124345024),(738,105565196853305),(741,9445818464107142906029),(743,139104127639708),(746,414377900465627165),(748,76171182144862936817508547),(758,1144019870549000249),(760,436895898602479645),(761,544997681681309741),(762,132507192090782),(764,117111747322009),(765,111063157874778),(766,1884280),(769,139104396075233),(771,562985691710423069),(774,4169464120144743088184),(779,1008911882130546808),(782,123157517164654),(785,7084306395565876723732),(786,1080992568865448033),(798,1058448729051619482),(799,15052975554246677725256),(807,140754468823227),(821,131957100298349),(824,8855491120852920500320),(827,959367338091905177),(828,382836758209134611),(831,102266796671027),(832,579387977797812130688010534940),(834,1071985916682657967),(840,8855491114250145751124),(848,68726725288021),(852,3579091738697908314141),(853,8855491120852114595912),(854,6308798531),(857,69826572542026),(858,3252489),(861,508967238280781897),(862,3219749),(864,3219755),(868,3219787),(869,3219805),(872,3252501),(873,3318049),(876,131406673731742),(877,3219739),(880,53332622811168),(881,8855491114255045263412),(882,508960090515800141),(885,72544183153929737626181704),(892,9372026982012110307454),(898,5),(902,3219781),(904,69516112662215539636289564),(906,3252551),(908,3187019),(909,8781690621113876734121),(914,77380144655275690619691168),(920,69826572197935),(924,828761848514101396),(926,1468227909583437895),(929,69825498619926),(931,8389402709),(938,1736709),(939,16913350765),(942,7449755727),(944,1062978720179380399),(946,72846340749793457857699976),(950,9372026982009962094644),(952,16108044413),(954,70730425426569326612176995),(958,7248633924),(959,8523497551),(963,53332421550100),(966,8781713157804248031390),(968,1080992565644222558),(970,864793395251372126),(974,1085498367852232860),(979,8523497503),(981,819747501359702073),(985,6308929606),(988,69825297080351),(993,62129789739085),(995,53882177151029),(998,58829375496245),(1000,7084387492797782573120),(1003,53332018634781),(1018,72846340961476385917362334),(1038,69825297129531),(1071,1342130966160039973),(1098,571987942558785577),(1122,864791195288543289),(1123,71335294236807156456661140),(1128,1008922878186094661),(1129,1024113),(1130,1144016572014116915),(1131,1080992568462647392),(1135,16108019824),(1136,130857655681180),(1137,139104127639739),(1138,59380205264963),(1142,53881774612516),(1144,6107602949),(1146,131956428636255),(1147,6308831299),(1148,8389402715),(1149,16980213953),(1150,69825498669118),(1151,14966317118),(1153,8523522127),(1154,696325),(1156,8523751503),(1157,8523358239),(1158,8523620414),(1159,15033884768),(1160,8523472958),(1163,14966317166),(1164,983045),(1165,69825498570784),(1168,46733002711075),(1170,508960090515644448),(1173,16980517057),(1174,77380144830941916288123055),(1176,59380205264969),(1178,436899197338689561),(1179,62129588314185),(1180,544971292999589924),(1181,46733808017433),(1185,7584178244),(1186,1024107),(1187,7181344845),(1192,8892344059559786389657),(1195,8523726945),(1196,69826572542049),(1200,572010485097439291),(1201,69826572542046),(1202,6577365042),(1203,12818833502),(1205,6174711876),(1206,50583239802953),(1208,6308929558),(1214,68009936495060139323367560),(1218,6510305302),(1220,7584178212),(1221,69826370871355),(1223,138552693194835),(1227,508960089911664710),(1228,508966136890007593),(1231,53881573171253),(1232,15033368672),(1233,15705358435),(1235,864793395117564060),(1240,8389402653),(1245,1071985916682657962),(1246,72846562326919315621159088),(1248,14228578388),(1251,68726725288027),(1252,1736788),(1256,1053958868621434964),(1261,59379802611780),(1263,8523571270),(1265,562980743304069149),(1266,69825498406943),(1268,562980743303954461),(1269,132507057873052),(1274,9371954898027645567102),(1275,69826572542014),(1277,436884902144024601),(1279,1071985916682657955),(1286,53332018872397),(1287,1024045),(1293,140754468823233),(1295,382838407678042141),(1296,7181082669),(1300,69825498456123),(1301,1144037462735388731),(1304,6308405267),(1305,436884901942722591),(1308,8855491103255029473344),(1309,59379332751396),(1312,17046683768),(1315,46734747705364),(1316,12282396724),(1317,50583239565331),(1318,1474612),(1323,265743167897444377),(1328,98966449619093),(1329,1835104),(1331,13624737989),(1335,16913326204),(1338,1966192),(1341,62129789821008),(1344,5503361059),(1346,54429584105508),(1348,1008908579635978298),(1352,382851052867067929),(1356,16980213941),(1360,1139543212849717450),(1361,59379332751380),(1363,59380205002793),(1365,563000536661114930),(1371,8389353557),(1372,69826572460111),(1373,5704917069),(1375,123709353599129),(1376,68727060832341),(1378,8389304397),(1379,68724644552745),(1381,69824491937865),(1386,8523571262),(1389,4899495972),(1392,8389353501),(1393,34088820228115),(1394,6510305350),(1396,69826572542043),(1398,30789882634260),(1399,139103993340097),(1401,59930027950133),(1402,69826370871327),(1404,8523726939),(1410,436900846606229533),(1411,884741),(1414,9445818456959444754633),(1415,140754468823221),(1418,12027849146543121170498),(1422,306275564543836180),(1426,68726725238861),(1431,62129655504975),(1433,8389304349),(1436,1941629),(1438,959374476527968306),(1440,140754468872427),(1444,69825498456095),(1449,1071986469458370723),(1452,9372081013107104423958),(1458,16108011645),(1459,837768498012176421),(1462,70126220762172394527023240),(1468,1008911878170984512),(1469,8707921659766498492578),(1473,139104395993275),(1476,16980213947),(1477,69826572410959),(1480,13691789493),(1481,72846562344937562890952873),(1488,1157548814259364036),(1501,1080992567657201732),(1513,1053968765165641825),(1516,126458870620255),(1517,1144052858850607199),(1524,138552223989946),(1528,116560715472954),(1530,131955623329875),(1533,1080992568865448047),(1540,1144046262451945540),(1548,8633941019887630368831),(1552,9298023806541174374463),(1561,1035933479894769727),(1563,1035933479894769758),(1565,123709353795737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2450026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11405084370461 0x168c090820d05d6 0x12442588a67080e 0x27fc0ab808f091a) (w 0x2b5457c831d0bb6 0x1cc273801700e6 0x1b42e38b890602 0x11601c802d0026)) (q (w 0x25c54482811679 0x23e323879480db 0x121c036809d986e 0x4c01685c5042a) (w 0x1dd45b3856280db 0x1e5421881c31456 0x13cc07386d9186e 0x299c19d84c302b6))) (q (q (w 0x4c036849106e6 0x185c01680450072 0xa62036c045005a 0x2d9c1ea88150b8a) (w 0x238430d81f51456 0x28c25880ed01de 0x8bc03c84910912 0x45c18889a7044e)) (q (w 0xb40098b410b8e 0x7e201cc0450072 0x6742d784f30b1e 0x11bc49c855f0986) (w 0xa4c10d837314ce 0x153c5198b3d0c76 0x235442c88b51146 0x29043b9886d0bda)))) (q (q (q (w 0x4c01c806d1056 0x23a01cc045005a 0x11401c81670a0e 0x23dc54080d080db) (w 0x27e0ee886080f3 0x228a05cc647109d 0x11401c806d0a56 0x1b840f04039805a)) (q (w 0x299c2fd40458a62 0x2e241c683ba80db 0x1cc5c440bf8026 0x193c2cf80738b8e) (w 0x2984011816e81d3 0xc041c685f90922 0x259c07480131712 0x8e0168039017e))) (q (q (w 0x2fe003836505c1 0x1dfc0c88715162a 0x198423589df04e6 0x2be453182db0486) (w 0xb401c83ab15aa 0x5d2011c0170046 0x43c54484c50646 0x4c04e84f3012e)) (q (w 0xf940f6409d805a 0x276011809c81d3 0x11ac3ae80bf0865 0x90c330881d15ca) (w 0x64438a873c817f 0x2b94235875d0c76 0x2fc42282810656 0x2b5457c809f0486))))) (q (q (q (q (w 0xe41d5809d00ea 0x1d6009802d0046 0x99c18f84fb096d 0x5c44fd8a57008a) (w 0x194c24684a50fee 0x14ac519877308ea 0x18244fa81d11146 0x28c52085150012)) (q (w 0x2164436802d0526 0x4c46a85ed1056 0x92c01c802300ea 0x8e14183fa8027) (w 0xb64418ae91109 0x161c2ca89370b05 0x53c07940398b2e 0x258c4fb85dd165e))) (q (q (w 0x21d44988882808b 0x6940ce83bf008a 0xf5c13240758ac2 0x2eec23183ff013b) (w 0x23b41c0801d0442 0x2fe03a82e90ab6 0x22bc44181850155 0x153c21d886510ea)) (q (w 0x1b8c2e280bf0c6e 0x23b41468a46817f 0x1d603a863b05d2 0x11ec28a84a30251) (w 0x11f4283890310ca 0x119403a86370a9e 0x1be405f802d11e2 0xbf401c86e30b8a)))) (q (q (q (w 0xb6c29480130ca6 0x22bc2a78074805b 0x6740224039910a 0x206c2a78561034a) (w 0x6b4132407593a2 0x1d9c14d8bf51776 0x251c2d880bf910a 0x22141c0854f077e)) (q (w 0x4c32988bb10ee 0x12ba076c02d0a52 0x1be437585dd126e 0x3b6016801301da) (w 0x3be31b82ad052d 0x3ce51d893110be 0x7140c6806b0dee 0x242c0d6848300d2))) (q (q (w 0xe04488873108c6 0x3064432876300d3 0x21d445788511106 0x4c01680ed116a) (w 0x3b623985ea805b 0x130c082c3511711 0x83419a89ba821f 0x43c28983eb001e)) (q (w 0x4262e78108823b 0x43a08fc2971261 0x20b2090cad511fe 0x484418875500d2) (w 0x472034c0130b16 0x26640d3412195aa 0x13bc2a9821d0882 0x25b405589311476)))))) (q (q (q (q (q (w 0x157a055c6cb0d7a 0xe0c0ff848301de 0x211c037807b009e 0x2b54095806b0156) (w 0x1b040c6875508c6 0x2ae323887280f7 0xa5c0538ad509dd 0x2c1c4988aa313b6)) (q (w 0xe041d8860b0882 0xad415b80190156 0x1b2c35a812100f6 0x14a4329815d0322) (w 0x17942f185db0b16 0x272448580690026 0x660168a750026 0x1a601e832f0c29))) (q (q (w 0x17fc00781190989 0x64332407b8c02 0x28c4035811e8033 0x29e1c08a47035a) (w 0x2ae41887490192 0xf3c25f8127148d 0x3be23288e30b36 0x11f4019834d12e1)) (q (w 0x162c08e80ef023f 0x211c5f880a681df 0x272405580ef0e9a 0x5740c686db0d92) (w 0x29e2ed85e30cc2 0x2722055c513001d 0x1ac1b040ef8026 0x24240d6818d0243)))) (q (q (q (w 0xcbc0358610826f 0x6b42858139831a 0x1194478847d0cc6 0x4ec48b810e8277) (w 0x2be408e413b8702 0x4da08ec13b1062 0x1ea09bc38108c6 0x1ee30085ff0156)) (q (w 0x47409d8af910e6 0x1d3409b8846823b 0x4c05380ef023a 0xb41928323064e) (w 0x211200cc01914ea 0x1b04087806b01e6 0x17940ae84f3031a 0x6b433286670f4e))) (q (q (w 0x118c4848ad5148e 0xe0443387510b16 0x43a053c01310ba 0x3ce33184f315f2) (w 0x178c2f2814d0659 0xb6c433801310ba 0x22a087c0a701e6 0x23dc4b88a4700de)) (q (w 0x19840ae808b88c6 0x219c009885d0ea2 0x1ac35d411d8656 0x6b40c686cb09de) (w 0x24244b58af905a6 0x474043838108c6 0x29c08788450656 0x219c3a885290ca6))))) (q (q (q (q (w 0x6442d801310ba 0xc040844019805a 0x5a016c07b00aa 0x17f41e880198032) (w 0x4cc47640198032 0x138c20c40558c76 0x2c4054837680f7 0x5740c8818d06be)) (q (w 0x17942f189211216 0x1714053c5f308c6 0x2c63aa86910eda 0x11203ac0751105) (w 0x43e4c48147031e 0x2bd41308abb00f5 0x1d423186110c1e 0x237c1d580758162))) (q (q (w 0xa0c0d2804480f7 0x205c231814705ae 0x237c03d885d10ca 0x6440a6812a80f7) (w 0xdec142802306d2 0x6940ce829f028e 0x153c604856109c6 0x22ec0a8882b0bda)) (q (w 0x1dcc43688b51116 0x2884022407b80f6 0x1ec1e840459502 0x1d4431407b85b6) (w 0x1ec2fe88ad114e 0xe7203ac2db0756 0xf5c08a82650a0e 0x16c42d78a8106fe)))) (q (q (q (w 0x1ee4828463115e 0x240c398890b0d01 0x16ec2dc83d70163 0xb9c03d84630b4e) (w 0x117422485c50ab6 0x4c294801900ea 0x22ea03dc2fd0ca6 0x1d403d88b50b4e)) (q (w 0x64294801305fa 0xdec2f483f280f7 0xa242af898b023b 0x18ec288850f050e) (w 0x214c1a5854f0cce 0x1d9c457888517ea 0x4ce03d801310ce 0x1acc14d87190835))) (q (q (w 0x10541fa803d0e42 0x177433189430c1e 0x51632383208277 0x191c41d414d8bba) (w 0x1ec099814d029f 0x262c08e80be8267 0x144428782870512 0x1d9c23186670c76)) (q (w 0x16bc457854f10a6 0x194c457834b0b62 0x156c173807b0a52 0x53a05fc1330026) (w 0x2fe09980bf0b4e 0x4762d983fd0311 0x14a4099c5a70275 0x5365fd85230756))))))) (q (q (q (q (q (q (w 0x2fec0a6898b10a1 0x1ec00c80bf10c6 0x266413181a6817f 0x177c2c8414d8c2a) (w 0x1ba4390814d007a 0x30244a3837b00ee 0x153c4c48147050e 0x22ec0a888590b4e)) (q (w 0x1dcc43688b51116 0x14a4009828b017e 0x1de03d80190756 0x2fd441287cd10a5) (w 0xeac09940bf915e 0x52c4c54133817e 0x30642e286670a0e 0x4cc441882310a2))) (q (q (w 0x2194173813a8267 0x4741d580bf0266 0x22d40a8827a817f 0x14a40098077017e) (w 0xbd203bc07b0032 0x162c01680ed064a 0x1ee3ae890b114e 0x1ec57c802d114d)) (q (w 0x1ee03b801317ea 0x143456a8507023d 0x143405fc15d0d92 0xb6c2c583ab005a) (w 0x1aa08ec5e50bc6 0x29c0c6811f87ae 0x208418d84631216 0x17942f1811d0ebe)))) (q (q (q (w 0x1dc00c82fd01de 0xb444040ef80f6 0x3bc03b801315f2 0x18ec0118820823b) (w 0xf41bd860f0aae 0x1c84090804d035a 0x240c398818d0322 0x103201ecaf508c6)) (q (w 0xf2026c45306a2 0x4c3aa8af9005a 0x1dc00c83ab0a52 0xbf408e80ef00f6) (w 0xb40f78ad4807b 0xb6c43185e30bca 0x4c42e886708c6 0x117403b803d01e6))) (q (q (w 0xf60098386805b 0x15942af85530299 0x1a603483831576 0x1d54069812b0c1a) (w 0x1c840ae86bd0026 0x191c2f285e3031a 0x242c00c83ab0a52 0x2a6203dc8df007a)) (q (w 0x1a2077c10900b2 0x1a60c6872100d6 0x3bc079c6470049 0xf403d80690246) (w 0x1d542ed83ab0a52 0x57435e85e50bc6 0x4c00c807711be 0x47c053407b9216))))) (q (q (q (q (w 0xa2c2e2838708c6 0x178c2f2818d00f6 0x4c3aa890b11be 0x21242f180be80f7) (w 0x2b5440e83a50696 0xeac009807b0a0e 0x242c03b858b0032 0x29c034407b805a)) (q (w 0x634330812b00d6 0x57435e850f0bca 0x173c1b9804c817f 0x1a409181ad1532) (w 0x1af405f82ab0636 0x143c45385e502ba 0x14a44858c370a0e 0x220423187550756))) (q (q (w 0x1dc00c807b0026 0x191c4174019805a 0xc4a00cc01910c6 0x67c190404d828a) (w 0x11740168019009a 0xb62bb8019802e 0x73a026cb830031 0x1e5428384f30d16)) (q (w 0x1a6421804d0032 0x152403bc51f0989 0x3b411c834280f7 0x244441780251216) (w 0x191c03440bf8642 0x1df410f811480d3 0x78c1bd8343035a 0xbb431d81910512)))) (q (q (q (w 0x2444332854f0bd2 0x1194286847d00de 0x30dc27981ce81df 0x13403480190d16) (w 0x119426c85d48213 0x30cc077884e823b 0x2204452831b0ebe 0x4240348013005a)) (q (w 0x15dc3e8402d809a 0x134016885d08ca 0x4c03489a30212 0xda4135402d8032) (w 0xaf408a4069850a 0x24844a38a21143e 0x17b446a882b0c76 0x15dc42c854f0ee6))) (q (q (w 0x222c00c88b5009a 0x643018013005a 0x220c085887e8033 0xb600c80090026) (w 0x1f5c4cb84fd06c5 0x19c43558039141a 0x256441d403988c6 0x1d2401c807511be)) (q (w 0x2416d8813105e 0x1db404b86628073 0xe63238038809b 0x1d60048a3916f1) (w 0x13f42d884cf0229 0x22bc2f980b0812f 0x235c23187d7012e 0x2402683e30072)))))) (q (q (q (q (q (w 0x2e241f885c500ea 0xb400c801305fa 0x95c16385f0805b 0x2d2455c8921038a) (w 0x214a01cc5f30e62 0x6844ac88f505a2 0xb403a80090612 0x16ac087402d8032)) (q (w 0x262c44d818711ae 0xb44538bfb17a6 0x218c00980190012 0x25642cb402d805a) (w 0x644d085950012 0x137c372402d805a 0x20da026cb05022a 0x239203ac6470032))) (q (q (w 0x5ac29940b18e7a 0x146a077c5b90c16 0x2c458a41098072 0x13c23187b306f2) (w 0x6340aa804d0e2e 0x17942f18667064e 0x1364828109160a 0x42402685bb01dd)) (q (w 0x2c3c48285e50bc6 0x7458e8744809b 0x13200ec01f0036 0x167c0048b0f0b8a) (w 0xf446f802d0032 0x10f41a0401f80ea 0x2414084404d8a02 0xc9c1928138809f)))) (q (q (q (w 0x24140278669160a 0x2c3c2e2804d0f86 0xb400c859f0012 0x7c03a803d11be) (w 0x2c3a00fc647105e 0xb601680190b3e 0x208401c801f114d 0x171444c875f1102)) (q (w 0x64004801f005a 0x117400f88630026 0x6432381b88013 0x7e27e80191132) (w 0x24c40b882370a65 0x283404980970056 0x3243a1802d8c76 0x198c1d28b490bce))) (q (q (w 0x20ec58289050a9e 0x191c00486090026 0x20bc00f8075007a 0x8dc07085328073) (w 0xa1c045802b06ba 0x28340e2832d0512 0x1e9c3a187b30c76 0xe201ec3a508c6)) (q (w 0x118c01640398c8e 0x2d241d28b050a76 0xb633185e70ebe 0x24c29981710055) (w 0x1365a4863b046e 0x220444c802d1149 0x4c00486091346 0x218c00c801f0072))))) (q (q (q (q (w 0x49c25d401f8072 0x7c421402d8902 0x7e00f88ad0c8e 0xb201cc4f51145) (w 0xd4454c402d88ca 0x2400f85ef1542 0xbf43ca801917b2 0x17bc082859a809f)) (q (w 0x1d600f80090b8e 0x182403a80d3017d 0x13c004801f0b16 0x2072027c0171072) (w 0x64323884f17b2 0x2400f804f00e6 0x13c0cf804f03ee 0x1ce27b8836809f))) (q (q (w 0x133403ac4ff05c5 0x1cc419883708ca 0x4c421858b0c12 0x13c004801f0032) (w 0x13dc26682e280e7 0x258417e88488117 0x27c56a409390fe 0x22c027801905fa)) (q (w 0x4c286809308ca 0x7c2c586090032 0x1d2045c04f0012 0x133403ac4f708ca) (w 0x218421a80748127 0x64009808b10ba 0x2400f858b0c12 0x2342474075809e)))) (q (q (q (w 0x12ec297841107b2 0x216403784f50972 0x162c506837b05fa 0x11fc3c38773003e) (w 0x6445184cd08ca 0x13c00980751116 0x22e4b083d480eb 0x162c304890301d9)) (q (w 0x14342838663074a 0x2702046c87f10c2 0x234304858b0126 0x1cc0278009003e) (w 0xb2004c0130032 0x11fc1bd8a8103f6 0x24e401c801f88ca 0x21b40ec877300a2))) (q (q (w 0x133423f87870152 0x222c451882b08ca 0x6402780130012 0x292c00f400980ea) (w 0xb6c26684f70a1a 0x15f44d089190116 0x242d985831482 0x4c00c804f00ea)) (q (w 0x135414a40098496 0x2a042a8801384be 0x6631b847d0a2a 0x2a0400fc0690c75) (w 0x149200cc11d0032 0x8cc20288fb0bf6 0x1a3c17b8aef0cba 0x17741c9402d8012)))))))) (q (q (q (q (q (q (q (w 0xc1c00440399086 0x20942a787c6809f 0x20ea028c8af10a6 0x2bbc02780510072) (w 0x191c016800905ee 0x20843e3884e8073 0xbdc02780391346 0xb6016800915de)) (q (w 0x204c2a7899f0089 0x210c41d80c90cd6 0xe641e804f005a 0xe601c8aef0011) (w 0xe2022c5a70089 0x118c44140398c8e 0xbdc428405180fe 0x116004899f008a))) (q (q (w 0x2fec0228af900a1 0x13c53a88211346 0xe44568039005a 0xbba016c00915de) (w 0xe624183ad0152 0x1232022c2f70011 0x1b6244805180da 0x20c423580791309)) (q (w 0x198441b88130fbe 0x2be456a83390486 0x12c4022883d00da 0xa5c2af406d805a) (w 0x1b6027806c80e7 0x20dc23582190865 0x19fc57c8ad50cc2 0x11403683ab005a)))) (q (q (q (w 0x82c47d406d809e 0x2403cc83900eb 0x6e43c8406d80da 0x1b4045c02d00ff) (w 0x24d44688a9080db 0xc5440c408d88ca 0x1f92049c81f104a 0x2343f887eb062a)) (q (w 0x22046c8330126 0xb4036808d00ea 0x240a18a1a80eb 0x13c02180750ada) (w 0x20f417886aa80eb 0xb403680751392 0x24ec3568b1480eb 0x20cc40987df0192))) (q (q (w 0x2ae40c8871509fa 0x20f4416808713ca 0x1d41d58045106e 0x1b6027806d005a) (w 0x20203ac0cf0131 0x1b40228009060e 0x754492406d805a 0x18ec35487150e7a)) (q (w 0x279423589df0322 0x19fc27b83a5105a 0xcfc06f80791572 0x11403688370012) (w 0x20f4027808b005a 0x13c016890e809f 0x1e62fd849080db 0x18d4052809100e9))))) (q (q (q (q (w 0xe12039c55f00e6 0x295c03580730096 0x7433088210502 0x63412283af0e1a) (w 0x1fb40438ab913ca 0x191c09683ab0172 0x11423a804f0012 0x76036802d121a)) (q (w 0x2082035c647009d 0x7600e806b089e 0x29ec02583f505b9 0x207c04a82b104a6) (w 0x1fac29688d7109a 0x1892025c75b1136 0x11400e804b00d6 0xdf43f6401d805a))) (q (q (w 0x191c42788811042 0x76027801d008a 0xb602780450171 0x261421980070055) (w 0x1f447d400789ee 0x4b41d584a5000e 0xb404389e50c8e 0x11406f80091572)) (q (w 0x1e027801d00da 0x220427e80f90065 0xcfc04389e51572 0x1c016864701be) (w 0x74027800900da 0x2fec4ab806c800f 0xc1c0278647000e 0x1ac45340078012)))) (q (q (q (w 0x7dc4218007800e 0xd62003c24b000e 0x40a00ec17b0666 0x1c2fe8647000e) (w 0x1c4958008800f 0xb240d1809a800f 0xa0c14283688013 0x2102015c63b015a)) (q (w 0x1484015402d800e 0x2bc57682bd0906 0x11632388128057 0x604100823b0155) (w 0x12542e5827100b6 0x17bc2b98459137a 0xac08a404b8d2a 0x13e0038a6e8057))) (q (q (w 0x394417406b804e 0x1fea036cac51206 0x1e9c2174073912a 0x283c004807300eb) (w 0x2ce402f40099666 0x283c03686950012 0x1ac2f787491086 0x191c027804501e6)) (q (w 0x4541b484788013 0x283c5998ac70cf2 0xe1a02fc1a31242 0x822004c6430012) (w 0x24410406b9672 0x1ce00388aa80db 0x15ec08a82bd003d 0x1fb200fca0f1666)))))) (q (q (q (q (q (w 0x18dc02e8aab0056 0x2ccc490801f0c6a 0x1cc3af844f141e 0x22aa015c06d0012) (w 0x218a03ec0070012 0x240c1e580e50492 0x201c2bf803f158a 0x283c02f84a908b2)) (q (w 0x248400f405f8ebe 0x17e02f88ac803f 0x954024845f12a1 0x1262e282af0a96) (w 0x124004805f00f9 0x124a015c06d0056 0x13a4054805505de 0xe04599896d148e))) (q (q (w 0x1cc3af887308c6 0x24036802b0093 0x44c4f580708057 0xae125802a80ab) (w 0xae01580091101 0x18ec5078b3300d1 0xac2fe405f9242 0x1d1c40f40098012)) (q (w 0xf2015c0071052 0x2f6c45086671206 0x18e431b805f1182 0xac3048007120a) (w 0x4a01ec009067e 0xca009c55100ba 0x240c3d3836701a2 0xe8c1d28a810c76)))) (q (q (q (w 0x23045ed898f16b2 0xeac019c0071142 0x17601e80090056 0x4a034c5ef02c1) (w 0x2594009c6350aa6 0xac01e805d141e 0x17a01ec6430012 0x7a02ec6370c72)) (q (w 0x17421d80138026 0x1b6039801f941e 0xf6004802b007a 0x2d641d289030099) (w 0x1c45088c117b6 0x182431b8639141a 0xcc00388a10756 0xf401583ab10d6))) (q (q (w 0x4a019c0070012 0xcc507890500ba 0x272412580090056 0x191c3a388988027) (w 0x1cc0098009004a 0x272400980250c8e 0x4e00f804e8013 0x2934036802b949a)) (q (w 0x292432380488067 0x27240198009004a 0xae079802a8013 0x114c162813d00b5) (w 0xe5c1b983c5089a 0x28c23181db0906 0x11a401f8471019a 0x1fb425481830896))))) (q (q (q (q (w 0x293401282af0562 0xac526806d0056 0xac0248a4c8067 0x2741bf402b8066) (w 0x24843b7898f0032 0x17cc29485b9000e 0xac2e2886b1172 0x18fa00cc0070012)) (q (w 0x4dc30781551576 0x1dbc05389031216 0x14a400c80070e62 0xac2e288b910d6) (w 0x11446080070012 0x171400f4019800e 0x92c01580450032 0x645b280728033))) (q (q (w 0x209200cc9c90012 0x1c414881f1582 0x2400c80130057 0x7e00f802a8027) (w 0x4e1c380f30025 0x5a019c0071156 0x92c1558899005e 0x640158033003e)) (q (w 0x4c44080090026 0x17c29080388027 0x16dc32a8b3308ee 0x160c2be89190b7a) (w 0x4c16f80090b2a 0x4c2fe80f3000e 0x11642b986288013 0x2b2c12180ec8027)))) (q (q (q (w 0x11ac56a8af90f4e 0x26f4138800e8033 0x166402084470596 0x7e2b9849d01fe) (w 0xae00c82ed15f1 0xf341c68abf00b5 0x11642ba803f0352 0x4bc14c4033893a)) (q (w 0x23f41d281248073 0x74c29381b6807b 0x1bbc0d181d704d2 0x2b842e0813f0dfa) (w 0x9cc56a40418b86 0x3b2015c46b0056 0x2be43bf87a7074a 0x2514024c46b0a0e))) (q (q (w 0x166a02ec04f009b 0x17424c405f8846 0x169403480ca80bb 0x432b8647105a) (w 0x174022804f11be 0x2d4c05580f080d3 0x17bc07b81770ec2 0x18b4126822280db)) (q (w 0x16742b984590026 0x6c11a40718bde 0x19fc32c862313c6 0x170c2e0806d0c8e) (w 0x14a423a85a50196 0x11402786570012 0x18ac12380848037 0x121203ec59d0b96))))))) (q (q (q (q (q (q (w 0x1f42b98423036a 0x32c2f7859d0b36 0x164c02786570b4a 0x1c034805d0036) (w 0x8c19486ac8037 0x75c11a81310ac6 0x170401c8a850522 0x68c32b86590b86)) (q (w 0x6c45c87671016 0x174022800908ea 0x1dc2a2401b800e 0x191c06988ff0073) (w 0x1de019849d08b2 0x23fc2618a671679 0x1dc32380d30cfe 0x2e8203bc009008a))) (q (q (w 0x191c16a81f30766 0x704137871b125a 0x116401c83eb001e 0x111c2ba8033093a) (w 0x1a12019c00908a2 0xfa4215800f0fea 0x9c03689eb0282 0x1dc22884470066)) (q (w 0x2a2404740338aea 0x2ec01a80a08073 0x54c0238b53098a 0x2ce407485ef0582) (w 0xd60008039004e 0x17bc59c805f0c51 0xcc2c98035004e 0x1140048575009e)))) (q (q (q (w 0x1c00d806900ba 0xcb200dc49911be 0x141c56a8273074a 0x6a019cb8b08d6) (w 0x6e321804f11a6 0x208201ac0071156 0x251440440398036 0xe406589a3154e)) (q (w 0x3a022c0350036 0x2c3401483eb026a 0x195a014c69508a2 0xec05a40418082) (w 0x5dc13484250112 0x1bec368802316a6 0x195c09481310b4a 0x17d44398adb13d2))) (q (q (w 0x75c02084510052 0x201c42781a3158e 0x1824507800108ea 0x1962014c75f067e) (w 0xa4431880700a6 0xe45b2801b0012 0x22b400d8035008a 0x6c12740298036)) (q (w 0x644394039806a 0xa42c5860900d6 0xd400d88ad0072 0xee0af84c88053) (w 0xa4427804180aa 0xd400d88210002 0xf4c25f40298072 0x198c033810708f6))))) (q (q (q (q (w 0x11ac31d82850046 0x2bcc4a280010a0e 0x1439a81310252 0x170457081490dbe) (w 0x1d7c3048a0f0cae 0x1600d882110c6 0x114409185f502a5 0x16942e08005046a)) (q (w 0x195c32c884f114a 0x11d40008945141e 0x20843af85290012 0xd400d88ad0036) (w 0x6c01a8b650052 0x1e9c0e640058496 0x45420983468047 0x18e44d88a0f09ca))) (q (q (w 0x139450783a50046 0x1d7c44c8bd91362 0x6c4558821115a 0x161258007000a) (w 0x203a00dc00710ad 0x1c2eb4023800e 0xd600388c08053 0x16fa01cc00710d5)) (q (w 0x1c2ec4045800e 0x14e0038be8808f 0x2f6a02ec0071841 0x1c11f405f800e) (w 0x1a600385ac80cf 0x1172003c0070ead 0x134401e406b800a 0xbc00d403d89ee)))) (q (q (q (w 0x2c9408a401b9092 0x15fc06a406d87f2 0x21cc00c804080ef 0x162c3048001109e) (w 0x1064568073004e 0x2402080770fd9 0xabc15885c5004a 0x92c2fe882100d6)) (q (w 0x39a020c06b01e6 0x11c1b884c30862 0xec08c811b07ca 0x255c128855d0bb6) (w 0x401e884f09fa 0xcfc004889900e6 0x19144108041002e 0x401280048003))) (q (q (w 0xee28887b88003 0x3a01ec041114d 0x592020c45100ca 0x19431e82f3062e) (w 0xcc250824f0082 0xcfc00484c705b6 0x208415887ed007a 0x60008005004a)) (q (w 0x9400086451159 0x12000c073000a 0x191c2fe800101e6 0x12000c06b004a) (w 0x62fe80010b8a 0x16599873100e9 0x1ac01286470001 0x18ba004c28b0003)))))) (q (q (q (q (q (w 0x742d280cb0bea 0x416c8695057e 0x15a41b68342803b 0x13a4507881d1316) (w 0x231a012c6590c0e 0x2e4400083510bf6 0x415f830513d6 0x25144528b650067)) (q (w 0x1d7c172804c807b 0x15c442788ad007a 0xc8c303403d80e6 0x2b542e082348083) (w 0x10426e8a0f0cae 0x218c6198659004a 0x22b401e875f109e 0xb9441e403d80e6))) (q (q (w 0xb3c24840418e92 0x23e441b4065881a 0xf6125803c80d7 0xf203acc3b0001) (w 0x62c3fd40778c8e 0x126c134839501c6 0x107c37686fb1076 0x31409485e71236)) (q (w 0x187427289b1074a 0x210c41b81b9141e 0x1f7c19f86090756 0xf432381010e0a) (w 0x18424c407d8002 0x1f403b803d01a6 0x155410440618496 0x20ca00fc001003e)))) (q (q (q (w 0x4c2d2865509ae 0x1a5400f85ef0096 0xf40308077004e 0x111c5c9800e8027) (w 0xd4407d805a803f 0x17bc07b859b003e 0x13cc02484db04ea 0x18242c584990f2a)) (q (w 0x18422c803d0ae6 0x3d2025c0770026 0xb2c1d0801f016e 0xb3401f825516da) (w 0x422c85730952 0x2ce40258026803f 0xf3420580288097 0x12a4166803f0eca))) (q (q (w 0x9a014c00108b2 0x184009804b00e2 0x3f2009cb39007a 0x4c031403f80b2) (w 0x104416401380ee 0xb9444e40419086 0x12e00b88f9109a 0x5f2030c64700c5)) (q (w 0x1c600085ef0aaa 0x403ec03f1721 0x2162e48b908103 0x1302040c0010102) (w 0xd445c840878aea 0x401e85ef0b36 0x1312042c001010a 0x8940e0800f0a2e))))) (q (q (q (q (w 0x166c0bb842b0182 0x3e59c85ef01ee 0x5dc086878d0221 0x1dc159406780ce) (w 0x19c262824b010a 0xf404285ef01ee 0x1f401e40679672 0xe3a042cb390002)) (q (w 0x14f40f485db008e 0x1ea023c001002e 0x30ec421879509e6 0x11401f80c7008e) (w 0x191c00080f70496 0x219c1a58024807f 0x1d5432b85b7110a 0x9446988ba804b))) (q (q (w 0x2fc45078004804b 0x216442288531092 0xf401f8755004a 0x19c1258013010a) (w 0x12442140059672 0x190c30480050b16 0x222a009c077007a 0x10200cc86f0032)) (q (w 0x190c009800500ee 0x2002c027007a 0xdc3ad40139722 0x199a012c0170096) (w 0x13c01e403780be 0x299c5bd4005800a 0x195c0f485a50196 0x3433b83030356)))) (q (q (q (w 0x283c094400d8002 0x27944d8817309f2 0x1b4c3af800d0036 0x37c15d86ff0e06) (w 0x240e8833f000a 0x2f41f085fa801b 0x124414e81c70376 0x45c88279071a)) (q (w 0x12c402881e88037 0x220200dc0010036 0x2dea01ec0cb0d42 0x1642e483510022) (w 0x6c01e801300ae 0x400282a5001a 0x1a008c899115a 0x6c432b85a50366))) (q (q (w 0x1e00086771722 0x17d40cb80d901b9 0x17241a8879d0366 0xf4009805700b2) (w 0x440038005054a 0xae4403401b9132 0x1400d803d8fda 0x23e444c40118022)) (q (w 0x4641c80110037 0xfe40882b90fed 0x4413c801d0cad 0xfac055401d9072) (w 0x60c39285490083 0x11600082d90d2a 0x11401980690cad 0x740088005054a))))))))) (q (q (q (q (q (w 0x10416c80da8067 0x11600084ed04e2 0x2e4418e84570061 0x60c018c04506b2) (w 0xcc3d588430202 0x4434a8005054a 0x2202019c001003a 0x4401984ed156e)) (q (w 0x182402640118002 0x74002803f0066 0x3ac00040118022 0x460088072803b) (w 0x14c0d7811700b5 0xce00081df0cee 0x1fdc3f08a290fd5 0x140198863056e))) (q (q (w 0xfe00d81590022 0xfc01a805d006d 0x5425e40358022 0x14c06182a50e72) (w 0x56000800504ee 0xcc4430802f10b9 0xd418c8015000a 0x8a00ac0050022)) (q (w 0xd400a8039056a 0x218a00ac011000a 0x30ec011c7ed056e 0x40028011002a) (w 0x2cc11e8ae2806b 0x2ccc485871100de 0x283c0b484631206 0x22044318c331316)))) (q (q (q (w 0x1d5442788ad10e6 0x4406f836b0012 0x8c0008035002a 0x260398011000a) (w 0x5640382b510c5 0x260088009000a 0x20e2008c28f1085 0xd632380098012)) (q (w 0x640158a0f00d9 0x1d545708ab710de 0x6f42b540198c12 0x271c032402b8002) (w 0x2e440008455071a 0xac2aa83950196 0x21c000402b8002 0x20cc270800a806f))) (q (q (w 0xdc01a8837005a 0xa9401688370056 0x2e0048035000a 0x2c0168071004d) (w 0x4a005c0350012 0x155431940138842 0x9e4005869505b2 0x2e00080090aea)) (q (w 0x20dc47c8081004d 0xae01a802d0012 0xb415280190061 0x13b40c186951086) (w 0x2c3d581010056 0x2e0008035000a 0xa2008c0350022 0x15d40bf801f13d6))))) (q (q (q (q (w 0x3c013401f8002 0x7c00c866709e6 0x2314245802d00ea 0x2406988430022) (w 0x26002800b006a 0x5c44c800d00e5 0x23e4039400b9072 0xe341a88078801b)) (q (w 0x1cc01788811722 0x226400684fd04a2 0x40048017067e 0xbc0098880801b) (w 0x15b406b84b100e6 0x10c00b833f1132 0x4005800d0012 0x36323800b9072))) (q (q (w 0x1fc000855500f9 0x2c004801700d6 0x229a005c00d005a 0x1cc481803b0692) (w 0x364408755115a 0x1622007c0011876 0x130c04180410a72 0x460008b9106a2)) (q (w 0x162c00882e50091 0x35c210875f0ee2 0x15b4427800f0086 0x2c18280590006) (w 0x22b400080091722 0x24427800d00e6 0x3442740039072 0x191c001400b8012)))) (q (q (q (w 0x24031802c8007 0x20e2001c003001b 0xcfc0018025000e 0x2403080df0012) (w 0xb43238072800f 0x60c4be4007800e 0x7401080070002 0x1e0018005054a)) (q (w 0x1c3d586470079 0x2c001c003000a 0x8ac41e40078c8e 0x210c01688330e92) (w 0x240018007105a 0x1cc00d80328007 0x2c00080031876 0x8a003c00d0c8e))) (q (q (w 0xc003848b0c8e 0x191c4624007800a 0x140018007002a 0xd4417c40038496) (w 0xc00080550992 0xe06588a70003 0x32c2c580491159 0x195c2db824b0006)) (q (w 0x182402484988007 0x9c00080030b16 0x6001864700c6 0x1174000804f00e6) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1481 94)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2450026 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4037,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1034,(R u70 Z1935 70),Z2845⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4117 u51 51),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1223 57),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3299⟩,⟨Z590,(R u94 Z1517 94),Z2390,Z3585⟩,⟨Z781,(R u50 Z1707 50),Z2693,Z3948⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4057 u51 51),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1076 6),(R u7 Z1978 7),Z2897⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4145,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u123 Z1368 123),Z2262,Z3318⟩,⟨(R Z631 u69 69),Z1537,(R Z2429 u107 107),Z3689⟩,⟨(R u50 Z858 50),Z1775,(R (R Z2751 u113 113) u125 125),Z3972⟩⟩,⟨⟨⟨Z188,(R Z4075 u27 27),Z188,Z188⟩,(R u7 Z1129 7),Z2023,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z460,Z4167,Z460,Z460⟩,Z1403,Z2317,Z3380⟩,⟨(R u7 Z691 7),Z1595,Z2480,Z3905⟩,⟨Z931,Z1842,(R u50 Z2770 50),Z3993⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4094,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1172,Z2062,Z3231⟩,⟨Z528,(R (R (R Z1450 u30 30) u61 61) u157 157),Z2341,Z3469⟩,⟨(R u71 Z732 71),(R u1 Z1649 1),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R Z3928 u51 51)⟩,⟨Z983,Z1883,Z2810,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1041,(R u70 Z1947 70),Z2859⟩,⟨⟨Z368,Z4121,Z368,Z368⟩,(R u57 Z1235 57),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3303⟩,⟨(R Z602 u5 5),(R u94 Z1522 94),(R u43 Z2395 43),Z3613⟩,⟨Z791,Z1721,(R Z2699 u114 114),Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4061,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1093 70),(R u71 Z1994 71),Z2906⟩,⟨⟨Z431,(R Z4155 u51 51),Z431,Z431⟩,Z1387,Z2267,Z3323⟩,⟨(R u6 Z642 6),Z1549,Z2435,Z3749⟩,⟨Z872,(R Z1798 u107 107),Z2755,Z3977⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4079,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1142 71),Z2034,(R u123 (R Z3050 u107 107) 123)⟩,⟨Z469,Z1408,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3386⟩,⟨(R u7 Z700 7),(R (R (R Z1613 u30 30) u64 64) u160 160),(R Z2485 u110 110),(R Z3909 u27 27)⟩,⟨Z939,Z1849,Z2782,Z3999⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4099,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1187,(R u57 Z2074 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z560,(R u94 Z1457 94),Z2346,Z3488⟩,⟨Z746,(R u1 Z1659 1),(R u123 Z2629 123),Z3932⟩,⟨Z996,Z1892,Z2821,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4047,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1051 u69 69),(R u7 Z1962 7),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z379 1),Z4135,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R (R Z1291 u30 30) u58 58) u154 154),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3308⟩,⟨Z613,(R u94 Z1528 94),(R u43 Z2401 43),Z3642⟩,⟨(R u1 Z811 1),(R Z1743 u114 114),(R (R Z2721 u61 61) u181 181),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4065 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1102 70),(R u71 Z2002 71),Z2910⟩,⟨⟨Z440,Z4159,Z440,Z440⟩,Z1391,(R Z2274 u107 107),Z3351⟩,⟨(R (R Z656 u30 30) u142 142),Z1565,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3818⟩,⟨(R Z894 u114 114),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u50 Z2760 50),Z3982⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4085,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),Z2045,(R Z3104 u122 122)⟩,⟨(R u43 Z481 43),Z1421,Z2332,Z3413⟩,⟨(R u71 Z714 71),(R u94 Z1626 94),(R u57 (R u50 Z2496 50) 57),Z3913⟩,⟨Z951,Z1860,Z2793,Z4005⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4105,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1198,(R u57 Z2081 57),Z3247⟩,⟨Z572,(R u94 Z1508 94),Z2354,Z3517⟩,⟨Z758,(R (R Z1687 u105 105) u113 113),Z2678,Z3936⟩,⟨Z1001,Z1905,Z2834,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4051,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1063 6),(R u7 Z1971 7),Z2888⟩,⟨⟨(R Z391 u137 137),(R Z4141 u51 51),(R Z391 u137 137),(R Z391 u137 137)⟩,(R (R (R Z1295 u30 30) u58 58) u154 154),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3312⟩,⟨Z622,(R u94 Z1532 94),Z2416,Z3661⟩,⟨(R (R Z840 u89 89) u113 113),(R u43 Z1748 43),Z2742,(R Z3968 u51 51)⟩⟩,⟨⟨⟨Z141,(R (R Z4071 u27 27) u51 51),Z141,Z141⟩,(R u7 Z1120 7),Z2011,(R u57 Z2928 57)⟩,⟨⟨Z451,Z4163,Z451,Z451⟩,Z1395,(R (R Z2297 u61 61) u173 173),Z3373⟩,⟨(R u70 Z670 70),Z1575,Z2468,Z3854⟩,⟨Z925,Z1836,(R u50 Z2765 50),(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4089,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1156 71),Z2054,(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z506,Z1427,Z2336,Z3427⟩,⟨(R u71 Z726 71),Z1638,(R u50 Z2548 50),Z3922⟩,⟨(R (R Z977 u52 52) u148 148),(R Z1875 u5 5),(R Z2805 u114 114),Z4013⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4110,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1207,Z2124,(R Z3261 u125 125)⟩,⟨Z577,(R u94 Z1512 94),Z2386,Z3545⟩,⟨Z772,(R u50 Z1699 50),Z2683,Z3943⟩,⟨Z1013,(R u6 Z1921 6),Z2838,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4039,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1035,(R u70 Z1938 70),Z2853⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4118,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1225 57),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3300⟩,⟨Z596,(R u94 Z1518 94),Z2392,Z3586⟩,⟨Z784,(R u50 Z1710 50),(R Z2694 u114 114),(R Z3949 u27 27)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4058,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1086 70),(R u71 Z1988 71),Z2900⟩,⟨⟨Z421,Z4146,Z421,Z421⟩,(R Z1369 u89 89),Z2263,Z3319⟩,⟨Z633,Z1538,(R Z2431 u107 107),Z3696⟩,⟨(R u50 Z860 50),Z1778,(R (R Z2752 u113 113) u125 125),Z3973⟩⟩,⟨⟨⟨Z189,(R Z4076 u27 27),Z189,Z189⟩,(R u7 Z1130 7),Z2025,(R u123 (R u121 Z3036 121) 123)⟩,⟨Z463,Z1404,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3382⟩,⟨(R u7 Z694 7),(R (R (R Z1609 u30 30) u64 64) u160 160),(R Z2482 u110 110),Z3906⟩,⟨Z933,Z1846,(R u50 Z2771 50),Z3994⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z4096 u51 51),(R u7 Z294 7),(R u7 Z294 7)⟩,Z1178,(R u57 (R u43 Z2067 43) 57),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z532,(R (R (R Z1451 u30 30) u61 61) u157 157),Z2342,Z3470⟩,⟨Z735,(R u1 Z1650 1),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3929⟩,⟨Z984,Z1884,Z2814,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,(R u70 Z1950 70),Z2862⟩,⟨⟨(R u1 Z370 1),Z4122,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1269,(R (R Z2165 u105 105) u110 110),Z3304⟩,⟨Z609,(R u94 Z1523 94),Z2396,Z3632⟩,⟨(R u1 Z795 1),Z1724,Z2700,Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4062,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1095 70),(R u71 Z1997 71),Z2907⟩,⟨⟨Z433,(R Z4156 u51 51),Z433,Z433⟩,Z1388,Z2269,Z3325⟩,⟨(R u6 Z644 6),Z1550,Z2439,Z3756⟩,⟨Z873,Z1799,Z2757,Z3978⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4081,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),Z2038,Z3052⟩,⟨Z472,Z1409,(R (R Z2328 u105 105) u125 125),Z3388⟩,⟨(R u7 Z701 7),(R u94 Z1615 94),Z2486,(R Z3910 u27 27)⟩,⟨Z947,Z1850,Z2783,Z4000⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4100,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1193,(R u57 (R u43 Z2076 43) 57),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨Z564,(R u94 Z1462 94),Z2348,Z3489⟩,⟨Z749,(R u65 Z1670 65),(R u123 Z2638 123),Z3933⟩,⟨Z998,Z1895,(R Z2829 u51 51),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4048 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1053 u69 69),(R u7 Z1965 7),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z382 1),Z4137,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R (R Z1292 u30 30) u58 58) u154 154),(R u43 Z2188 43),Z3309⟩,⟨Z616,(R u94 Z1529 94),Z2410,Z3644⟩,⟨(R u65 Z821 65),(R Z1744 u114 114),(R (R Z2722 u61 61) u181 181),Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4066 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u94 (R u70 Z1103 70) 94),(R u71 Z2003 71),Z2911⟩,⟨⟨Z442,Z4160,Z442,Z442⟩,Z1392,Z2276,Z3352⟩,⟨(R u70 Z661 70),Z1566,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨(R Z896 u114 114),Z1829,Z2761,Z3983⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4086,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1152 71),Z2048,Z3158⟩,⟨(R Z495 u27 27),Z1423,Z2333,Z3415⟩,⟨(R u71 Z717 71),(R u94 Z1627 94),(R u57 (R u50 Z2497 50) 57),Z3914⟩,⟨(R (R Z973 u52 52) u148 148),Z1863,Z2794,Z4007⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4107 u51 51),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1200,(R u57 Z2083 57),(R u123 Z3255 123)⟩,⟨Z574,(R u94 Z1509 94),Z2382,Z3519⟩,⟨Z760,Z1693,Z2679,Z3937⟩,⟨Z1002,(R u6 Z1912 6),Z2835,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4052,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1067 6),(R u7 Z1973 7),Z2890⟩,⟨⟨(R u65 Z396 65),Z4142,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u94 Z1307 94),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3313⟩,⟨Z625,(R u94 Z1533 94),Z2418,Z3663⟩,⟨Z845,(R u43 Z1751 43),(R (R Z2747 u113 113) u125 125),Z3969⟩⟩,⟨⟨⟨Z161,(R Z4072 u27 27),Z161,Z161⟩,(R u7 Z1124 7),Z2016,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z454,Z4164,Z454,Z454⟩,(R Z1396 u27 27),(R (R Z2299 u61 61) u173 173),Z3375⟩,⟨(R u94 (R u70 Z673 70) 94),Z1584,Z2470,Z3866⟩,⟨Z926,Z1837,(R u50 Z2766 50),Z3987⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4090,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1158,Z2059,(R u94 Z3199 94)⟩,⟨(R Z522 u107 107),Z1428,Z2337,Z3443⟩,⟨(R u71 Z727 71),Z1640,(R u50 Z2551 50),Z3923⟩,⟨Z978,Z1879,Z2806,Z4014⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4112,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1210,Z2126,Z3292⟩,⟨Z578,(R u94 Z1513 94),(R u43 Z2387 43),Z3546⟩,⟨Z775,(R u50 Z1701 50),Z2690,Z3945⟩,⟨Z1019,(R u6 Z1923 6),Z2839,(R Z4033 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4040,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1037,(R u70 Z1941 70),Z2854⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4119,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1226 57),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3301⟩,⟨Z599,(R u94 Z1519 94),(R u43 Z2393 43),Z3610⟩,⟨Z786,Z1715,(R Z2695 u114 114),(R Z3950 u27 27)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4059,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1089 70),(R u71 Z1991 71),Z2902⟩,⟨⟨Z424,(R Z4153 u51 51),Z424,Z424⟩,Z1375,Z2264,Z3320⟩,⟨(R u6 Z635 6),Z1543,(R Z2433 u107 107),Z3743⟩,⟨(R u50 Z863 50),(R Z1794 u107 107),Z2753,Z3974⟩⟩,⟨⟨⟨Z190,Z4077,Z190,Z190⟩,(R Z1132 u151 151),Z2028,(R u123 (R u121 Z3038 121) 123)⟩,⟨Z466,Z1406,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3384⟩,⟨(R u7 Z695 7),(R (R (R Z1610 u30 30) u64 64) u160 160),(R Z2483 u110 110),Z3907⟩,⟨Z935,Z1847,Z2777,Z3997⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4097,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1181,(R u57 Z2070 57),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z538,(R (R (R Z1453 u30 30) u61 61) u157 157),Z2343,Z3472⟩,⟨Z739,(R u1 Z1653 1),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3930⟩,⟨Z986,Z1886,Z2815,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4045,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1045,(R Z1952 u110 110),Z2863⟩,⟨⟨(R u1 Z373 1),Z4132,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1277,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3305⟩,⟨Z610,(R u94 Z1525 94),Z2398,Z3633⟩,⟨(R u1 Z798 1),Z1730,Z2703,Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4063 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u94 (R u70 Z1097 70) 94),(R u71 Z1999 71),Z2908⟩,⟨⟨Z434,(R Z4157 u51 51),Z434,Z434⟩,Z1389,(R Z2270 u107 107),Z3327⟩,⟨(R u6 Z648 6),(R Z1555 u27 27),Z2444,Z3816⟩,⟨Z876,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u50 Z2758 50),Z3979⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4082,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1146 71),Z2042,(R u123 Z3083 123)⟩,⟨Z474,Z1415,Z2330,Z3390⟩,⟨(R u7 Z703 7),(R u94 Z1616 94),(R Z2487 u110 110),Z3911⟩,⟨Z949,Z1851,Z2787,(R Z4003 u51 51)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4101,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1194,(R u57 (R u43 Z2078 43) 57),(R u123 Z3242 123)⟩,⟨Z568,Z1468,Z2351,Z3500⟩,⟨Z751,(R u65 Z1673 65),(R u123 Z2640 123),Z3934⟩,⟨Z999,(R Z1901 u69 69),(R Z2832 u51 51),(R Z4026 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4049,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1054 u69 69),(R u7 Z1967 7),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z383 1),Z4138,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1293 u58 58) u154 154),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3310⟩,⟨Z618,(R u94 Z1530 94),Z2411,Z3645⟩,⟨(R u65 Z824 65),(R Z1745 u114 114),(R (R Z2724 u61 61) u181 181),Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4068 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1116 7),(R u71 Z2004 71),(R u57 Z2926 57)⟩,⟨⟨Z443,Z4161,Z443,Z443⟩,Z1393,Z2280,Z3353⟩,⟨(R u70 Z664 70),Z1571,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨(R Z897 u114 114),Z1833,Z2762,Z3984⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4087,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1153 71),Z2049,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z501,Z1424,Z2334,Z3417⟩,⟨(R u71 Z721 71),(R u94 Z1628 94),(R u57 Z2505 57),Z3917⟩,⟨(R (R Z975 u52 52) u148 148),Z1869,(R Z2802 u114 114),Z4009⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4108,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1202,Z2117,(R u123 Z3256 123)⟩,⟨Z575,(R u94 Z1510 94),(R u43 Z2383 43),Z3521⟩,⟨Z761,(R u50 Z1696 50),Z2680,Z3938⟩,⟨Z1003,(R u6 Z1918 6),Z2836,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4054,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1069 6),(R u7 Z1974 7),Z2891⟩,⟨⟨(R u65 Z399 65),Z4143,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u94 Z1312 94),Z2260,Z3315⟩,⟨(R Z627 u69 69),Z1534,Z2422,Z3665⟩,⟨(R u50 Z854 50),(R Z1769 u51 51),(R (R Z2748 u113 113) u125 125),Z3970⟩⟩,⟨⟨⟨Z162,(R Z4073 u27 27),Z162,Z162⟩,(R u7 Z1126 7),Z2019,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z457,Z4165,Z457,Z457⟩,(R Z1400 u27 27),(R (R Z2300 u61 61) u173 173),Z3376⟩,⟨(R u94 (R u70 Z676 70) 94),Z1586,Z2471,Z3868⟩,⟨Z928,Z1839,Z2767,Z3989⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4091,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1163,Z2060,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R Z526 u107 107),Z1440,Z2339,Z3445⟩,⟨(R u71 Z729 71),(R u1 Z1644 1),(R u50 Z2560 50),Z3924⟩,⟨Z980,Z1880,Z2808,Z4015⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4114,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1213,Z2135,Z3294⟩,⟨Z579,(R u94 Z1514 94),(R u43 Z2388 43),Z3550⟩,⟨Z777,Z1704,Z2691,Z3946⟩,⟨(R Z1025 u5 5),(R u6 Z1924 6),Z2841,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4042 u51 51),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1039,(R u70 Z1944 70),Z2857⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4120,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1234 57),Z2158,Z3302⟩,⟨(R Z601 u5 5),(R u94 Z1520 94),(R u43 Z2394 43),Z3611⟩,⟨Z789,Z1720,(R Z2697 u114 114),Z3951⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4060,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u94 (R u70 Z1091 70) 94),(R u71 Z1993 71),Z2903⟩,⟨⟨Z428,(R Z4154 u51 51),Z428,Z428⟩,Z1386,Z2266,Z3321⟩,⟨(R u6 Z638 6),Z1544,(R Z2434 u107 107),Z3746⟩,⟨Z866,(R Z1796 u107 107),(R u50 Z2754 50),Z3976⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4078,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1139 71),Z2033,(R u123 (R u121 Z3040 121) 123)⟩,⟨Z468,Z1407,(R (R Z2326 u110 110) u125 125),Z3385⟩,⟨(R u7 Z697 7),(R (R Z1612 u64 64) u160 160),(R Z2484 u110 110),Z3908⟩,⟨Z937,Z1848,Z2781,Z3998⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4098,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1186,(R u57 Z2072 57),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z557,(R (R Z1454 u61 61) u157 157),Z2345,Z3473⟩,⟨Z745,(R u1 Z1656 1),(R u123 Z2625 123),Z3931⟩,⟨Z990,Z1890,Z2820,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4046,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1048,Z1958,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z377 1),(R Z4134 u51 51),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1283,(R (R Z2167 u105 105) u122 122),Z3306⟩,⟨Z612,(R u94 Z1526 94),(R u43 Z2399 43),Z3641⟩,⟨(R u1 Z800 1),(R Z1742 u114 114),Z2707,Z3957⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4064 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u94 (R u70 Z1100 70) 94),(R u71 Z2000 71),Z2909⟩,⟨⟨Z437,Z4158,Z437,Z437⟩,Z1390,(R Z2273 u107 107),Z3328⟩,⟨(R u6 Z651 6),(R Z1560 u27 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3817⟩,⟨Z882,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u50 Z2759 50),Z3981⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4084 u51 51),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1148 71),Z2043,(R u123 Z3086 123)⟩,⟨(R u43 Z478 43),Z1418,Z2331,Z3412⟩,⟨(R u7 Z706 7),(R u94 Z1617 94),(R u57 (R u50 Z2493 50) 57),Z3912⟩,⟨Z950,Z1852,Z2788,(R Z4004 u51 51)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4102,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1196,(R u57 (R u43 Z2080 43) 57),(R u123 Z3243 123)⟩,⟨Z569,(R (R Z1480 u89 89) u125 125),Z2353,Z3505⟩,⟨Z755,(R u65 Z1679 65),(R Z2643 u113 113),Z3935⟩,⟨Z1000,(R Z1904 u69 69),Z2833,Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4050,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1055 u69 69),(R u7 Z1968 7),Z2887⟩,⟨⟨(R u1 Z386 1),Z4139,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R (R Z1294 u30 30) u58 58) u154 154),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3311⟩,⟨Z619,(R u94 Z1531 94),Z2412,Z3651⟩,⟨(R u65 Z830 65),Z1746,(R (R Z2725 u61 61) u181 181),(R Z3967 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4069 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1118 7),Z2005,(R u57 Z2927 57)⟩,⟨⟨Z450,Z4162,Z450,Z450⟩,Z1394,Z2283,Z3372⟩,⟨(R u94 (R u70 Z667 70) 94),Z1572,Z2467,Z3825⟩,⟨(R (R Z924 u27 27) u51 51),Z1834,(R u50 Z2764 50),(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4088,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1155 71),Z2051,(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z503,Z1426,Z2335,Z3422⟩,⟨(R u71 Z723 71),(R u94 Z1629 94),(R u50 Z2547 50),Z3918⟩,⟨(R (R Z976 u52 52) u148 148),(R Z1874 u5 5),(R Z2804 u114 114),Z4010⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4109,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1204,Z2122,Z3257⟩,⟨Z576,(R u94 Z1511 94),Z2385,Z3524⟩,⟨Z771,Z1698,Z2681,Z3939⟩,⟨Z1004,(R u6 Z1920 6),Z2837,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4055,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1073 6),(R u7 Z1977 7),Z2896⟩,⟨⟨(R u65 Z405 65),Z4144,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1319 u89 89) u122 122),Z2261,Z3317⟩,⟨(R Z630 u69 69),Z1536,Z2424,Z3670⟩,⟨Z856,Z1773,(R Z2750 u125 125),Z3971⟩⟩,⟨⟨⟨Z187,(R Z4074 u27 27),Z187,Z187⟩,(R u7 Z1127 7),Z2022,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z459,Z4166,Z459,Z459⟩,Z1402,(R (R Z2302 u61 61) u173 173),Z3378⟩,⟨Z686,Z1587,Z2478,Z3899⟩,⟨Z929,Z1841,Z2768,Z3991⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4093,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1168,Z2061,Z3211⟩,⟨Z527,Z1442,Z2340,Z3446⟩,⟨(R u71 Z730 71),(R u1 Z1647 1),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R Z3927 u51 51)⟩,⟨Z981,Z1881,Z2809,(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4115,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1215,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3298⟩,⟨Z580,(R u94 Z1516 94),(R u43 Z2389 43),Z3582⟩,⟨Z778,(R u50 Z1705 50),Z2692,Z3947⟩,⟨(R Z1027 u5 5),(R u6 Z1925 6),Z2844,Z4035⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
