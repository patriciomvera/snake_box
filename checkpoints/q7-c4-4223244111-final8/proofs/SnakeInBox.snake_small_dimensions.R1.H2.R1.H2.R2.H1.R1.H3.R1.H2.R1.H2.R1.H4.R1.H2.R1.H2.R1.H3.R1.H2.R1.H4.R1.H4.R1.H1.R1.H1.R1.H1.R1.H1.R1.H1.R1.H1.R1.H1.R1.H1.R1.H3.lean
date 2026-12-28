import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2304538 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (lf 58827831861283) (lf 4765294659) (lf 61029808365607)) (node (node (lf 1677910035) (lf 3441009) (lf 1677910035) (lf 1677910035)) (lf 106114751783085) (lf 128107668906181) (lf 68726792478765)) (node (node (lf 10805813403) (lf 105565330604086) (lf 10805813403) (lf 10805813403)) (lf 8120639529) (lf 114912858317001) (lf 206716307046456)) (node (node (lf 8338730055520019054755) (lf 138553498501216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022429847708) (lf 120410684874907) (lf 3277077))) (node (node (node (lf 368669) (lf 3457359) (lf 368669) (lf 368669)) (lf 3020251173) (lf 1613893) (lf 66528037642343)) (node (node (lf 13745439023113) (lf 3473785) (lf 13745439023113) (lf 13745439023113)) (lf 417827) (lf 129206509478091) (lf 1135039063399170220)) (node (node (lf 10805829783) (lf 1523770) (lf 10805829783) (lf 10805829783)) (lf 864792845495894168) (lf 5704933443) (lf 16980476092)) (node (node (lf 56628540153895) (lf 139653681234026) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705567) (lf 6510256157) (lf 3211553))) (node (node (node (lf 1812111379) (lf 3178845) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 56630151028807) (lf 136905372803273)) (node (node (lf 119309428007061) (lf 3473791) (lf 119309428007061) (lf 119309428007061)) (lf 1387141674337337364) (lf 893005) (lf 69826438291503)) (node (node (lf 10625612834976808796184) (lf 138551351017536) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 102816351084699) (lf 1531270608053633044) (lf 3195139)) (node (lf 819750800968704162) (lf 140200551866543) (lf 1144037465621479582) (lf 3260715))) (node (node (node (lf 1220629) (lf 3408231) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 40136939708425) (lf 13355938164705535475754)) (node (node (lf 102814874558611) (lf 138548666662936) (lf 102814874558611) (lf 102814874558611)) (lf 855784546461073558) (lf 14966989007) (lf 132506990739664)) (node (node (lf 1335331) (lf 128657088397396) (lf 1335331) (lf 1335331)) (lf 4362575901) (lf 123709622493337) (lf 3178765)) (node (lf 101716168335497) (lf 106115691421873) (lf 1859683) (lf 3506487)))) (node (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 5570617411) (lf 13208337187768711561254)) (node (node (lf 3691175955) (lf 3539313) (lf 3691175955) (lf 3691175955)) (lf 132504104607919) (lf 8560226109437932765320) (lf 13429788191944845393964)) (node (node (lf 12684894365) (lf 123157516910646) (lf 12684894365) (lf 12684894365)) (lf 66524816023577) (lf 132506252353743) (lf 136904835801273)) (node (node (lf 3020234789) (lf 1966192) (lf 3020234789) (lf 3020234789)) (lf 35738356244527) (lf 120410617757850) (lf 3277079))) (node (node (node (lf 1679533) (lf 3342673) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 1459212463857246274) (lf 66527500754985)) (node (node (lf 10330428900450345598996) (lf 3219847) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3691405331) (lf 120410416439491) (lf 62129856929839)) (node (node (lf 12819095707) (lf 136351925076026) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 679955) (lf 210015244632126)) (node (node (lf 10847144907794660253730) (lf 138555109113976) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115691405495) (lf 8389304349) (lf 3195173))) (node (node (node (lf 5570224147) (lf 3318163) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 6912860231) (lf 1117024664621465800)) (node (node (lf 7969822186296669536392) (lf 100065759117336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 30239992635415) (lf 14027432133) (lf 62129856946281)) (node (node (lf 106113677910169) (lf 123158724870216) (lf 106113677910169) (lf 106113677910169)) (lf 846779546229620890) (lf 118761551708308) (lf 3293443)) (node (lf 26940786663461) (lf 7084410014100092207262) (lf 6510223393) (lf 3211569))) (node (node (node (lf 5704458261) (lf 3539303) (lf 5704458261) (lf 5704458261)) (lf 35737416622121) (lf 12101532526851584983048) (lf 130307900137643)) (node (node (lf 120407194820755) (lf 109962437656616) (lf 120407194820755) (lf 120407194820755)) (lf 3825655833) (lf 999913480378728646) (lf 132506722107568)) (node (node (lf 2886000675) (lf 139652204838996) (lf 2886000675) (lf 2886000675)) (lf 8389107757) (lf 136904298930377) (lf 3293453)) (node (lf 128105521160357) (lf 106115691323553) (lf 7181459523) (lf 3440955)))) (node (node (node (node (lf 40134926082057) (lf 3375433) (lf 40134926082057) (lf 40134926082057)) (lf 129204361715875) (lf 14161584323) (lf 128108608413863)) (node (node (lf 100615985504407) (lf 3473779) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607913) (lf 1663051) (lf 139104127639757)) (node (node (lf 2214846491) (lf 131953610063926) (lf 2214846491) (lf 2214846491)) (lf 136902151184567) (lf 132506252353737) (lf 136904768684216)) (node (node (lf 11275640994) (lf 128658296356966) (lf 11275640994) (lf 11275640994)) (lf 35738356211743) (lf 8389402715) (lf 3490073))) (node (node (node (lf 647215) (lf 3490133) (lf 647215) (lf 647215)) (lf 11879686315) (lf 117111747322053) (lf 62129453998121)) (node (node (lf 88520954929301) (lf 3441021) (lf 88520954929301) (lf 88520954929301)) (lf 12282388627) (lf 981897982156300482) (lf 69826572574799)) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (lf 105016045559979) (lf 14295916739) (lf 210015244632126)) (node (lf 127004935774371) (lf 106115691372719) (lf 140202833862875) (lf 3227943))) (node (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 127007486189767) (lf 1117024664621220008)) (node (node (lf 50031738724379) (lf 116558433779736) (lf 50031738724379) (lf 50031738724379)) (lf 11437233557518980268054) (lf 1695823) (lf 13577312605488510992464)) (node (node (lf 123705863938201) (lf 131954818023496) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026797) (lf 5570617367) (lf 3449251)) (node (lf 89462576903014139050622984) (lf 1581121) (lf 123710025113761) (lf 3424565))) (node (node (node (lf 117108525670547) (lf 3195245) (lf 117108525670547) (lf 117108525670547)) (lf 62125695672361) (lf 128106595147973) (lf 129758144315562)) (node (node (lf 981871590655615122) (lf 1376296) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023607) (lf 62128917192783) (lf 679987)) (node (node (lf 11476967587) (lf 131956025983066) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 1117015867454554312) (lf 3244303)) (node (lf 8560118009301034123428) (lf 106115288670369) (lf 15504007363) (lf 3277119)))) (node (node (node (node (lf 110512261243017) (lf 3490121) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 15235342531) (lf 1044962122311188646)) (node (node (lf 100066162573463) (lf 3375481) (lf 100066162573463) (lf 100066162573463)) (lf 1080969475564880040) (lf 58829979607107) (lf 1135039063399416012)) (node (node (lf 4228112411) (lf 105565599039546) (lf 4228112411) (lf 4228112411)) (lf 106115288604825) (lf 1080987069898653896) (lf 8389500989)) (node (node (lf 30239321546787) (lf 139653412798566) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148527) (lf 8389353549) (lf 3244315))) (node (node (node (lf 1695919) (lf 3473751) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 116561924391109) (lf 132506789404841)) (node (node (lf 88520954912905) (lf 3359103) (lf 88520954912905) (lf 88520954912905)) (lf 1387141674337452068) (lf 5436448837) (lf 61030076833839)) (node (node (lf 53328528793625) (lf 126456722931776) (lf 53328528793625) (lf 53328528793625)) (lf 103916399583387) (lf 981901281160872082) (lf 17114579134)) (node (lf 100617059360931) (lf 140200686117023) (lf 140202699612367) (lf 3457321))) (node (node (node (lf 14161207443) (lf 3260771) (lf 14161207443) (lf 14161207443)) (lf 11879702699) (lf 126457663258823) (lf 59930565173291)) (node (node (lf 10404368998033204142098) (lf 126454038577176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552530086) (lf 7449731143) (lf 13577312604388730732592)) (node (node (lf 1008894837821505688) (lf 119860995244116) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 8389107771) (lf 22951804950) (lf 3383707)) (node (lf 89464347826477860678565896) (lf 11806208975238779568160) (lf 123709958062240) (lf 3359031))) (node (node (node (lf 116558702747794) (lf 3309935) (lf 116558702747794) (lf 116558702747794)) (lf 11216124826914795126824) (lf 128107668906183) (lf 68727060930667)) (node (node (lf 2214830101) (lf 136350717116456) (lf 2214830101) (lf 2214830101)) (lf 4362543145) (lf 62128917192777) (lf 1728691)) (node (node (lf 12013854883) (lf 126458870415456) (lf 12013854883) (lf 12013854883)) (lf 139101174472861) (lf 6107586587) (lf 3490067)) (node (lf 8560118009301034107016) (lf 869299194305052832) (lf 1053968771877191842) (lf 3408193))))) (node (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (lf 10994736874783114616866) (lf 5033730115) (lf 56631493189671)) (node (node (lf 30238650343447) (lf 3457393) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 128106595131529) (lf 68727060930637)) (node (node (lf 10537361557) (lf 109963377180726) (lf 10537361557) (lf 10537361557)) (lf 8120639513) (lf 123709085573325) (lf 25233924152)) (node (node (lf 1351717) (lf 139653010145376) (lf 1351717) (lf 1351717)) (lf 1135012671898615964) (lf 122060489244874) (lf 3162391))) (node (node (node (lf 147339658756124) (lf 3539279) (lf 147339658756124) (lf 147339658756124)) (lf 7315234859) (lf 46734143692867) (lf 62129454243913)) (node (node (lf 18143619768329) (lf 3506553) (lf 18143619768329) (lf 18143619768329)) (lf 417811) (lf 120410282221763) (lf 62129856929895)) (node (node (lf 12819112095) (lf 126456320278586) (lf 12819112095) (lf 12819112095)) (lf 1116998273120780456) (lf 5704933395) (lf 16980476092)) (node (node (lf 56628003266595) (lf 136355548954736) (lf 56628003266595) (lf 56628003266595)) (lf 69823216672815) (lf 8389402701) (lf 3244321))) (node (node (node (lf 5570207763) (lf 3195229) (lf 5570207763) (lf 5570207763)) (lf 15906349229) (lf 6912811079) (lf 136905372803241)) (node (node (lf 101715631349897) (lf 3506559) (lf 101715631349897) (lf 101715631349897)) (lf 1499191) (lf 14027432139) (lf 110620845065368920025317422)) (node (node (lf 10625756950164884652056) (lf 139650862661696) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 855787295844221098) (lf 119311307415701) (lf 3219847)) (node (lf 1035923583082487970) (lf 140200551866527) (lf 1144037465621381278) (lf 3309867))) (node (node (node (lf 1677893651) (lf 3424615) (lf 1677893651) (lf 1677893651)) (lf 12819226791) (lf 57729796874311) (lf 13355938164705535279146)) (node (node (lf 120407060603027) (lf 139648178307096) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 13893198023) (lf 132506990739632)) (node (node (lf 2617548835) (lf 131955623329876) (lf 2617548835) (lf 2617548835)) (lf 8389140541) (lf 136903762026697) (lf 3195149)) (node (lf 128105521160359) (lf 106115691421857) (lf 7181492323) (lf 3522871)))) (node (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 6644359235) (lf 13208364209916567142438)) (node (node (lf 3691241495) (lf 3359091) (lf 3691241495) (lf 3691241495)) (lf 106114751766697) (lf 8560262138234951729288) (lf 139104396091627)) (node (node (lf 12684861589) (lf 1490998) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 123709085556937) (lf 16712007896)) (node (node (lf 1315075283132653602) (lf 2031736) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 35738356244511) (lf 999919527894007962) (lf 3375385))) (node (node (node (lf 13691617436) (lf 3375445) (lf 13691617436) (lf 13691617436)) (lf 7315234853) (lf 112713432342723) (lf 57731273269289)) (node (node (lf 10330428896601853558792) (lf 3375485) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3959840803) (lf 129206509461699) (lf 69826572574823)) (node (node (lf 14966579355) (lf 138550948364346) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 6107586627) (lf 25636626494)) (node (node (lf 10847144912193109418018) (lf 139654620758136) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 106115691405487) (lf 12839366270349736509468) (lf 3227941))) (node (node (node (lf 5570256915) (lf 3375457) (lf 5570256915) (lf 5570256915)) (lf 4228259887) (lf 12027736546106405347394) (lf 1117024664621465768)) (node (node (lf 7969822190145161576584) (lf 102264782405656) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638307581975) (lf 15906513101) (lf 62129856946225)) (node (node (lf 123705863954585) (lf 1638472) (lf 123705863954585) (lf 123705863954585)) (lf 855786745484361882) (lf 972894631594852500) (lf 3326211)) (node (lf 22542605918217) (lf 9371810785588751483038) (lf 193520556703776) (lf 3309873))) (node (node (node (lf 5704491029) (lf 3359083) (lf 5704491029) (lf 5704491029)) (lf 62125695688745) (lf 12101532530700077023240) (lf 129207851638955)) (node (node (lf 120409073901723) (lf 116559507521576) (lf 120409073901723) (lf 120409073901723)) (lf 8120639543) (lf 1712209) (lf 1085497268139327664)) (node (node (lf 3422871587) (lf 123159932829786) (lf 3422871587) (lf 3422871587)) (lf 8389107741) (lf 123709622395033) (lf 3326221)) (node (lf 101716705222793) (lf 106115557171377) (lf 7181459491) (lf 3506491)))) (node (node (node (node (lf 145138219417609) (lf 3408201) (lf 145138219417609) (lf 145138219417609)) (lf 129205167055019) (lf 15235326147) (lf 127558852821190)) (node (node (lf 100615985488019) (lf 3506547) (lf 100615985488019) (lf 100615985488019)) (lf 864788446912544936) (lf 58829979623499) (lf 139104127639725)) (node (node (lf 2214846487) (lf 136351656640566) (lf 2214846487) (lf 2214846487)) (lf 101717107875993) (lf 1008921229322191048) (lf 136904768684216)) (node (node (lf 11544076450) (lf 131956831289446) (lf 11544076450) (lf 11544076450)) (lf 69823350956087) (lf 6510305309) (lf 3522841))) (node (node (node (lf 148439304618014) (lf 3359063) (lf 148439304618014) (lf 148439304618014)) (lf 11611234469) (lf 112163609419970) (lf 66527500509225)) (node (node (lf 101715094462613) (lf 3473789) (lf 101715094462613) (lf 101715094462613)) (lf 12550824099) (lf 1053955576194228418) (lf 69826572574767)) (node (node (lf 8191210140627843104918) (lf 119859653066816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 14295916691) (lf 2089182)) (node (lf 100617059377319) (lf 106115691372703) (lf 123710025195679) (lf 3309863))) (node (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (lf 4228243495) (lf 127007486173379) (lf 1925227)) (node (node (lf 50031738740763) (lf 119856968712216) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579116744491030) (lf 5436465223) (lf 13577312605488510992432)) (node (node (lf 123708011454621) (lf 136352864600136) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311931) (lf 22951903302) (lf 3482023)) (node (lf 89464347826477860678582308) (lf 35738356260913) (lf 123709622460577) (lf 3473717))) (node (node (node (lf 117108525703317) (lf 3309933) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 110514274869385) (lf 1062978719843958954)) (node (node (lf 1286173) (lf 126455112319016) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 53331750395977) (lf 203416228479026)) (node (node (lf 12013838499) (lf 136354072559706) (lf 12013838499) (lf 12013838499)) (lf 139100906021037) (lf 1008925627771322520) (lf 3260687)) (node (lf 8560081976655523119240) (lf 7121298999747529801888) (lf 15504007331) (lf 3309887)))) (node (node (node (node (lf 11275534473) (lf 3162443) (lf 11275534473) (lf 11275534473)) (lf 1053944579064430763) (lf 14161633475) (lf 127558852591782)) (node (node (lf 100066162565266) (lf 3408249) (lf 100066162565266) (lf 100066162565266)) (lf 1466419) (lf 12175256455500821782594) (lf 1135039063399415980)) (node (node (lf 4228112407) (lf 109963645616186) (lf 4228112407) (lf 4228112407)) (lf 136902151184553) (lf 1728595) (lf 208915598770236)) (node (node (lf 56627600613411) (lf 131957099724906) (lf 56627600613411) (lf 56627600613411)) (lf 34638576148511) (lf 8389353501) (lf 3277083))) (node (node (node (lf 13825851550) (lf 3490135) (lf 13825851550) (lf 13825851550)) (lf 12685025453) (lf 1630279) (lf 136904835915977)) (node (node (lf 101715631349909) (lf 3383707) (lf 101715631349909) (lf 101715631349909)) (lf 1387141674337452052) (lf 663629) (lf 69826438324303)) (node (node (lf 53330676293663) (lf 128655746220096) (lf 53330676293663) (lf 53330676293663)) (lf 105015911276715) (lf 1744981) (lf 17114579134)) (node (lf 127005338427555) (lf 105015911309487) (lf 140202699612319) (lf 3162411))) (node (node (node (lf 12013756563) (lf 3309923) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 126457663250626) (lf 61030076801099)) (node (node (lf 87421711769747) (lf 128653061865496) (lf 87421711769747) (lf 87421711769747)) (lf 855785096552530070) (lf 12322920481182758551622) (lf 132507057856721)) (node (node (lf 1008911880453079196) (lf 123159530176596) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570860077) (lf 188021991850006) (lf 3178761)) (node (lf 101716168335525) (lf 11806208975238511067168) (lf 123709957996704) (lf 3408183))) (node (node (node (lf 116558702772373) (lf 3342703) (lf 116558702772373) (lf 116558702772373)) (lf 11216124835161333678124) (lf 119311039013061) (lf 62129722712141)) (node (node (lf 270365) (lf 138549740404776) (lf 270365) (lf 270365)) (lf 4362543129) (lf 12396644407632502292552) (lf 15168323762)) (node (node (lf 15235080355) (lf 128657893703776) (lf 15235080355) (lf 15235080355)) (lf 864795044787617948) (lf 1558295504352788506) (lf 3178773)) (node (lf 1400875) (lf 869299194036617376) (lf 1892455) (lf 3440961))))) (node (node (node (node (node (lf 141841429446674) (lf 3178821) (lf 141841429446674) (lf 141841429446674)) (lf 102816082665643) (lf 6644342851) (lf 13208364209916567371846)) (node (node (lf 2080579607) (lf 3482023) (lf 2080579607) (lf 2080579607)) (lf 106114751783081) (lf 128107668971721) (lf 68727060930605)) (node (node (lf 12684861595) (lf 116560447045686) (lf 12684861595) (lf 12684861595)) (lf 35737953443865) (lf 123709085573321) (lf 206716307046456)) (node (node (lf 2751766563) (lf 1884262) (lf 2751766563) (lf 2751766563)) (lf 1564735) (lf 122060489244826) (lf 3211543))) (node (node (node (lf 1417373) (lf 3178833) (lf 1417373) (lf 1417373)) (lf 3288703013) (lf 46734412161093) (lf 62129454243881)) (node (node (lf 31337759301641) (lf 3539321) (lf 31337759301641) (lf 31337759301641)) (lf 3959873587) (lf 129206375243971) (lf 69826572574827)) (node (node (lf 14966595743) (lf 128655343566906) (lf 14966595743) (lf 14966595743)) (lf 1116998273120780440) (lf 745555) (lf 2089087)) (node (node (lf 56628540137507) (lf 138554572243056) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672799) (lf 8389402653) (lf 3277089))) (node (node (node (lf 1812127763) (lf 3277149) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486564) (lf 5302181955) (lf 132506789159081)) (node (node (lf 6789122479188201341064) (lf 3539327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772698647) (lf 13758980293) (lf 110621361574202983892762670)) (node (node (lf 10625756967207516225564) (lf 116561655005256) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 855787295844221082) (lf 118761551708356) (lf 3227907)) (node (lf 1035927981128999074) (lf 140200551833775) (lf 1144036915530023070) (lf 3522861))) (node (node (node (lf 5704425491) (lf 3457383) (lf 5704425491) (lf 5704425491)) (lf 855780697969082534) (lf 44535120453641) (lf 13355938164155175485482)) (node (node (lf 120409073885339) (lf 100066832859176) (lf 120409073885339) (lf 120409073885339)) (lf 4362543159) (lf 14966972619) (lf 1085497268139327664)) (node (node (lf 2885984291) (lf 136353669906516) (lf 2885984291) (lf 2885984291)) (lf 68723839311917) (lf 119311307448473) (lf 3244301)) (node (lf 101716705222821) (lf 106115691389105) (lf 6913024067) (lf 3359035)))) (node (node (node (node (lf 13020446866) (lf 3227975) (lf 13020446866) (lf 13020446866)) (lf 129205167038635) (lf 13356277955) (lf 13208364209366475784230)) (node (node (lf 10256632915856673923090) (lf 3391859) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 132503030833321) (lf 8560262142083443769480) (lf 132507057873101)) (node (node (lf 846764701413228692) (lf 126456051843126) (lf 846764701413228692) (lf 846764701413228692)) (lf 106115288719529) (lf 132505178579145) (lf 16712007864)) (node (node (lf 95119098552483) (lf 2064508) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 6510305365) (lf 3408153))) (node (node (node (lf 385055) (lf 3391829) (lf 385055) (lf 385055)) (lf 7315365933) (lf 117111478853827) (lf 66528037642313)) (node (node (lf 10330428900450345598984) (lf 3391869) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550856883) (lf 129207314800843) (lf 62129856897103)) (node (node (lf 12819095703) (lf 139650460008506) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 6107586579) (lf 210015244632126)) (node (node (lf 96218610196643) (lf 139654889193596) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 12839492374438240419868) (lf 3309861))) (node (node (node (lf 82814444134824463330082835) (lf 3440993) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 113812943986883) (lf 1080992019110232232)) (node (node (lf 7969822190145161560200) (lf 105563317338136) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437260579666835947558) (lf 15906480325) (lf 62129722695761)) (node (node (lf 123708011454623) (lf 126457259802696) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 117112082825364) (lf 3350935)) (node (lf 26940786647049) (lf 9371810785588483047582) (lf 123710025179345) (lf 3375413))) (node (node (node (lf 10182981046451145187346) (lf 3391851) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62126769446959) (lf 12101532530700077006856) (lf 129758144512202)) (node (node (lf 120409073868947) (lf 119858042454056) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558569) (lf 53331750412361) (lf 811091)) (node (node (lf 6644129827) (lf 1785946) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 136904298930329) (lf 3162383)) (node (lf 128105521225897) (lf 106115557171361) (lf 13060772241828601151522) (lf 3522875)))) (node (node (node (node (lf 145140366901257) (lf 3424585) (lf 145140366901257) (lf 145140366901257)) (lf 129205167022243) (lf 13624729795) (lf 127558852821158)) (node (node (lf 86871620378770) (lf 3539315) (lf 86871620378770) (lf 86871620378770)) (lf 1080961229026328744) (lf 50033081278531) (lf 139104396091597)) (node (node (lf 4228128799) (lf 138550679928886) (lf 4228128799) (lf 4228128799)) (lf 136901614297257) (lf 1080978823360118984) (lf 136904768684216)) (node (node (lf 11544101029) (lf 136354877866086) (lf 11544101029) (lf 11544101029)) (lf 69823350956079) (lf 6107603021) (lf 3162395))) (node (node (node (lf 1433759) (lf 3408215) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 116561655931074) (lf 136905372803303)) (node (node (lf 119307280507029) (lf 3506557) (lf 119307280507029) (lf 119307280507029)) (lf 12550824083) (lf 1679437) (lf 69826438324327)) (node (node (lf 1318945) (lf 123158187999296) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 14698569923) (lf 2089150)) (node (lf 127005338443943) (lf 140200686117047) (lf 140202833862863) (lf 3408169))) (node (node (node (lf 10403111059) (lf 3539297) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 113263121064130) (lf 61030211084387)) (node (node (lf 50031738707987) (lf 123155503644696) (lf 50031738707987) (lf 50031738707987)) (lf 105015777091763) (lf 7449747535) (lf 13577312605488510795824)) (node (node (lf 123708011454617) (lf 138551887888456) (lf 123708011454617) (lf 123708011454617)) (lf 4094124077) (lf 22951903254) (lf 3514795)) (node (lf 89464347826474012186542088) (lf 96716463925156082222497824) (lf 123709958062288) (lf 3506485))) (node (node (node (lf 85772108734610) (lf 3342701) (lf 85772108734610) (lf 85772108734610)) (lf 62126769446953) (lf 119311039013063) (lf 129207784521898)) (node (node (lf 1946378261) (lf 128654135607336) (lf 1946378261) (lf 1946378261)) (lf 66524279136297) (lf 62127843418185) (lf 1859795)) (node (node (lf 15235063971) (lf 139652607492186) (lf 15235063971) (lf 15235063971)) (lf 139100906021021) (lf 1117015867454455960) (lf 3293455)) (node (lf 8560118005452542083208) (lf 869299194305118384) (lf 15772442819) (lf 3350935)))) (node (node (node (node (lf 13423018121) (lf 3195211) (lf 13423018121) (lf 13423018121)) (lf 1053944578930204834) (lf 15235375299) (lf 127008761233574)) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (lf 450611) (lf 12175328513094859710530) (lf 1080994218401956012)) (node (node (lf 10551816850933027127318) (lf 116560715481146) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 136902151184537) (lf 696403) (lf 2072812)) (node (node (lf 30239724216359) (lf 136355146301546) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705591) (lf 6510256205) (lf 3408159))) (node (node (node (lf 1204243) (lf 3539287) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 4899528771) (lf 136904835915945)) (node (node (lf 119307817394325) (lf 3408255) (lf 119307817394325) (lf 119307817394325)) (lf 1387139474911428628) (lf 7315529805) (lf 69826438324271)) (node (node (lf 53330676293661) (lf 131954281152576) (lf 53330676293661) (lf 53330676293661)) (lf 105015911276699) (lf 5704933397) (lf 3162371)) (node (lf 127005875298467) (lf 105015911309471) (lf 1144037465621479630) (lf 3195179))) (node (node (node (lf 14161240211) (lf 3342691) (lf 14161240211) (lf 14161240211)) (lf 12819243183) (lf 1646665) (lf 61030076801067)) (node (node (lf 102815008792731) (lf 131951596797976) (lf 102815008792731) (lf 102815008792731)) (lf 828762948696850582) (lf 14027448523) (lf 132507057856689)) (node (node (lf 1008911880453079192) (lf 1736788) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723570860061) (lf 123709622493385) (lf 3211529)) (node (lf 128104447402149) (lf 11806208974138999439392) (lf 1013431976446263456) (lf 3424567))) (node (node (node (lf 1237015) (lf 3375473) (lf 1237015) (lf 1237015)) (lf 11216124835161333661736) (lf 128107132035269) (lf 62129722712109)) (node (node (lf 237589) (lf 139649252048936) (lf 237589) (lf 237589)) (lf 8120705081) (lf 12396716465226540220488) (lf 2039929)) (node (node (lf 12013887651) (lf 131956428636256) (lf 12013887651) (lf 12013887651)) (lf 1135012671898730668) (lf 122610245066907) (lf 3195157)) (node (lf 58827831877675) (lf 869298094524989600) (lf 61029942616163) (lf 3473729))))) (node (node (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 5033746499) (lf 13208364209916567371814)) (node (node (lf 3691192343) (lf 3506545) (lf 3691192343) (lf 3691192343)) (lf 132503030849705) (lf 7969930299079227113608) (lf 13429734148749316948012)) (node (node (lf 10805813397) (lf 119858981978166) (lf 10805813397) (lf 10805813397)) (lf 66524816023593) (lf 132505178595529) (lf 206716307046456)) (node (node (lf 3020202019) (lf 1917034) (lf 3020202019) (lf 3020202019)) (lf 35738356244535) (lf 122060489179290) (lf 3227927))) (node (node (node (lf 1679517) (lf 3211601) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 1459208065542299714) (lf 66527500755017)) (node (node (lf 18143619751945) (lf 3187075) (lf 18143619751945) (lf 18143619751945)) (lf 3691405347) (lf 129207314784459) (lf 62129856929871)) (node (node (lf 10671579287) (lf 131953878499386) (lf 10671579287) (lf 10671579287)) (lf 1116998273120665752) (lf 680003) (lf 25636626542)) (node (node (lf 56628540203047) (lf 139654083887216) (lf 56628540203047) (lf 56628540203047)) (lf 96111964126363120197550110) (lf 8389304397) (lf 3178789))) (node (node (node (lf 3422740499) (lf 3342685) (lf 3422740499) (lf 3422740499)) (lf 1433647) (lf 6912794691) (lf 136904835670185)) (node (node (lf 7969714099905612644488) (lf 92369177608216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307680279) (lf 15906480331) (lf 1974385)) (node (node (lf 88521357631641) (lf 119860189937736) (lf 88521357631641) (lf 88521357631641)) (lf 855787295844155546) (lf 972894631594852500) (lf 3260675)) (node (lf 1384489) (lf 140200551833759) (lf 1843297) (lf 3178801))) (node (node (node (lf 1946361877) (lf 3506535) (lf 1946361877) (lf 1946361877)) (lf 1450033) (lf 12101532530700077023300) (lf 130307900334283)) (node (node (lf 102815008776339) (lf 105564391079976) (lf 102815008776339) (lf 102815008776339)) (lf 3825655849) (lf 14966972615) (lf 132506990543024)) (node (node (lf 6644080675) (lf 138552693194836) (lf 6644080675) (lf 6644080675)) (lf 68723839311901) (lf 136903762026649) (lf 3260685)) (node (lf 128104984289445) (lf 106115691389089) (lf 6913024035) (lf 3391803)))) (node (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 13624713411) (lf 128108608643239)) (node (node (lf 100615582834835) (lf 3424627) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607917) (lf 8560262142083443753096) (lf 132507057873069)) (node (node (lf 1302559) (lf 128655075131446) (lf 1302559) (lf 1302559)) (lf 106115288719513) (lf 132506252353741) (lf 16711876792)) (node (node (lf 94569275629730) (lf 2080894) (lf 94569275629730) (lf 94569275629730)) (lf 35738356211759) (lf 6510305357) (lf 3424537))) (node (node (node (lf 647199) (lf 3424597) (lf 647199) (lf 647199)) (lf 90673421238059478307651620) (lf 117111747289283) (lf 66528037642281)) (node (node (lf 10330428900450345582600) (lf 3416479) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12282388643) (lf 129207314768067) (lf 62129856897071)) (node (node (lf 14966579351) (lf 109964048269376) (lf 14966579351) (lf 14966579351)) (lf 11584825526706189451290) (lf 14698586323) (lf 210015244632126)) (node (lf 100616656707747) (lf 140200686117051) (lf 123710025195727) (lf 3211559))) (node (node (node (lf 10134659219) (lf 3473761) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 127007083520195) (lf 1117020816129196200)) (node (node (lf 1269787) (lf 109961363914776) (lf 1269787) (lf 1269787)) (lf 11437260579666835947542) (lf 1062963875027697860) (lf 62129722499121)) (node (node (lf 106113677893785) (lf 128656283091016) (lf 106113677893785) (lf 106113677893785)) (lf 4362575931) (lf 118761551593620) (lf 3416479)) (node (lf 57727649128485) (lf 9371806279240076607646) (lf 123710025179297) (lf 3391797))) (node (node (node (lf 117108257235091) (lf 3457387) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605737) (lf 119310502125765) (lf 129758144512170)) (node (node (lf 837756402579759250) (lf 123156577386536) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558553) (lf 62127843434569) (lf 811059)) (node (node (lf 11208532131) (lf 126458467762266) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 136903761928345) (lf 3211535)) (node (lf 6789194545579406164104) (lf 106115557105825) (lf 15772475619) (lf 3244351)))) (node (node (node (node (lf 145140367032329) (lf 3457353) (lf 145140367032329) (lf 145140367032329)) (lf 837765199746654370) (lf 14161600707) (lf 1044962122311188646)) (node (node (lf 100065759912082) (lf 3252619) (lf 100065759912082) (lf 100065759912082)) (lf 1080969475564880044) (lf 58829979639883) (lf 139104396091565)) (node (node (lf 2080595991) (lf 139650191573046) (lf 2080595991) (lf 2080595991)) (lf 136901614297241) (lf 1080987069898670284) (lf 2072701)) (node (node (lf 1368103) (lf 138553901154406) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 8389353557) (lf 3195163))) (node (node (node (lf 1695903) (lf 3424599) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 116561924366530) (lf 132506789404873)) (node (node (lf 119307280507017) (lf 3539325) (lf 119307280507017) (lf 119307280507017)) (lf 837769598262853778) (lf 5167996997) (lf 61030076833871)) (node (node (lf 35736342749209) (lf 1572928) (lf 35736342749209) (lf 35736342749209)) (lf 103916399648923) (lf 14698569875) (lf 17114579134)) (node (lf 127005875314855) (lf 140200686117039) (lf 140202833862815) (lf 3424553))) (node (node (node (lf 12013723795) (lf 3195235) (lf 12013723795) (lf 12013723795)) (lf 7449600047) (lf 126457260597442) (lf 61030211084331)) (node (node (lf 10404224882845128286226) (lf 1245208) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091751) (lf 5302214727) (lf 13577312605488242360368)) (node (node (lf 864779649745649816) (lf 139651399532616) (lf 864779649745649816) (lf 864779649745649816)) (lf 4094124061) (lf 188021991850006) (lf 3547567)) (node (lf 89464347826477860678582280) (lf 11806208975238779568176) (lf 1013431976446263456) (lf 3522869))) (node (node (node (lf 116558434312338) (lf 3285391) (lf 116558434312338) (lf 116558434312338)) (lf 11215908654132681343016) (lf 114912455614601) (lf 1941613)) (node (node (lf 237595) (lf 131952670539816) (lf 237595) (lf 237595)) (lf 66524279136281) (lf 62128917192781) (lf 1859763)) (node (node (lf 11476983971) (lf 1835104) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 1794139) (lf 3326223)) (node (lf 8560118009301034123400) (lf 869299194305118368) (lf 15772442787) (lf 3375425)))) (node (node (node (node (lf 13423149193) (lf 3342667) (lf 13423149193) (lf 13423149193)) (lf 1417261) (lf 8338874188302428700867) (lf 1908841)) (node (node (lf 18143619768341) (lf 3449251) (lf 18143619768341) (lf 18143619768341)) (lf 483379) (lf 120410416455883) (lf 1135037413930401964)) (node (node (lf 10805829787) (lf 123157785346106) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 6107603027) (lf 2072764)) (node (node (lf 56628003282983) (lf 138554169589866) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 8389402709) (lf 3178785))) (node (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 5302198343) (lf 128108608430249)) (node (node (lf 101715094446217) (lf 3441023) (lf 101715094446217) (lf 101715094446217)) (lf 1387141673934684180) (lf 630853) (lf 69826438291535)) (node (node (lf 53330676293657) (lf 136352327729216) (lf 53330676293657) (lf 53330676293657)) (lf 105015911211163) (lf 5704818709) (lf 3187075)) (node (lf 127005875364007) (lf 140200551866551) (lf 1008928926708908190) (lf 3244331))) (node (node (node (lf 7748434236364146507923) (lf 3359079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745452199) (lf 57729259987013) (lf 13355938164705535475786)) (node (node (lf 120407194837147) (lf 136349643374616) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 14027448519) (lf 132506789224625)) (node (node (lf 1008911880453062808) (lf 126458065109076) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 4362575917) (lf 136904298930389) (lf 3227913)) (node (lf 101716705222823) (lf 106115691421881) (lf 123709555343520) (lf 3473719))) (node (node (node (lf 30238247673875) (lf 3408241) (lf 30238247673875) (lf 30238247673875)) (lf 97318524526761) (lf 114912455598217) (lf 68726792478797)) (node (node (lf 499741) (lf 102266795671606) (lf 499741) (lf 499741)) (lf 3825541145) (lf 12396716473473078771788) (lf 25233924200)) (node (node (lf 15235113123) (lf 136354475212896) (lf 15235113123) (lf 15235113123)) (lf 1135012671898730652) (lf 122610245001371) (lf 3227925)) (node (lf 58827831894059) (lf 1597507) (lf 61029808365639) (lf 3506497))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26224d7c1030055 0x26c64c589850c42 0x26ce17582fd1201 0x18624dac6210dfd) (w 0x188438049b7836e 0x26ee18980ca9373 0x26f6209840f0cd9 0x26fe44588bb1131)) (q (w 0xca4e0c7511161 0x22a43b749c38ede 0x271600280330e82 0x107a4e3c1a5034e) (w 0xd8c38d49c98952 0x27361ce87289397 0x160a4dbc6f7136d 0xaa4e7c4ad0b72))) (q (q (w 0x1bfa4e8c6930d22 0x27563ac89d39132 0x22644ebc8bb0fb1 0x276e453873c93b3) (w 0x8c39e88a70ec1 0x277e03589dd800a 0x19ca4f0c5f70019 0x124f1c5f5095e)) (q (w 0x1cfc03289e58e7a 0x27a6351860693cf 0x8c3a1c7430ec5 0xaa4f6c76f13d7) (w 0x3944e849ef894e 0x90c263802a93e3 0x324f9c66f0cea 0x27de15989f5856a)))) (q (q (q (w 0x27e61ba83730055 0x324fdc37513a1 0x27fe29b89fd8a6a 0x1d644154a018b12) (w 0x280e2f786fa9057 0x28163a787cf0575 0x16ec503c5b90075 0x282e22189489413)) (q (w 0xb3a506c1a10599 0x3b42c24a0f810e 0x219644288649423 0x2244e34a138fbe) (w 0x22bc44d4a158116 0xf0c1e0803a942f 0x286e075803a9433 0x287637c83370b09))) (q (q (w 0x162250fc4c70e39 0x8dc0154a21898e 0x8540064a23898e 0x21aa513c4af144b) (w 0x1862435c8ab1176 0x19d2514c1b10c7a 0x229c4024a2b842a 0x12dc24d84271036)) (q (w 0x27c167481b8806 0x1fdc3ee82bb07b2 0x22fc3ac87510f9a 0x217a516c29d1172) (w 0xd6415c4a2f9176 0x21dc3e04a31853e 0x285e50b87ce8f83 0x28ce29284490aa5))))) (q (q (q (q (w 0x22fa406c8971019 0x28de41b8a35913e 0x1c3a40cc7551031 0x1d643f24a398622) (w 0x1c3251dc32b0fcb 0x225c3d84a3d8622 0x205c44288a08f63 0x227444f8880947f)) (q (w 0x181451788989483 0x291645d88b89487 0x29144084a479132 0x20b6457882c9493) (w 0x20c2525c8530fa9 0x291c38147558eaa 0x293e1bb802a949b 0x1d3c528c89b0e05))) (q (q (w 0xc6c14881f694a7 0x1f5e3ab87d694ab 0x1612529ca530f9d 0x1d3c4304a578a5e) (w 0x296645788ac8e9f 0xc6c3864a5b9136 0x222a52fc63d14bb 0x298637987cd1176)) (q (w 0x15023a9c7530f71 0x142437347b98a3a 0x299615682da94c7 0x1caa533c29107f5) (w 0x1c9a534c7591172 0x13643934a6b8d62 0xdc41a24a6d8aa6 0x22a43cb4a6f855a)))) (q (q (q (w 0x227444f87fa8f2f 0x1e56453879494e3 0x1fda539c7511139 0x151253ac7d91176) (w 0x1ad43064a778862 0x29e6320870a8c1b 0x1ca253dc6ab0e51 0x214c3c84a35946a)) (q (w 0x29f634b802a8f23 0x1c9a53fc8af0f9d 0x2a0e2e58a8189aa 0x1c2a542ca7f0ff1) (w 0x20ac45c4a878c6a 0x1d463a8884c9057 0x1e32544c2630075 0x2914425478d94fe))) (q (q (w 0x6dc30a4a8b8e4e 0x29961d48a64951b 0x29f24e0c9c10fa1 0x227c3db4a7d8d2a) (w 0x2a3e35f87268f6f 0x1502548c0ed0695 0x22ec4084a938de2 0x13e42e54a9590be)) (q (w 0x2a661ac832c952f 0x1d36019874d0eed 0x1dde3c188a70f3d 0x188454dc4430c09) (w 0x140c2674a9d8bc6 0x1dcc43b87f08a07 0x20ca3f8c033074e 0x227c41b4a9f9176)))))) (q (q (q (q (q (w 0x28de51b85529543 0x2a962218aa38e56 0x1ed2553c3930e55 0x291445547b5915e) (w 0x1d6441985529553 0x20ce0cb82dc8eb3 0x1852555c5ef0c25 0x1ca2556c5e1032e)) (q (w 0x20b444d4aaf8726 0x2ace1ce872a9563 0x205a55ac1970599 0x29cc37f4817910a) (w 0xbc43814ab7917e 0x2aee14386e89573 0x185255ec2fd0e05 0x1ed43e74abf8c6e))) (q (q (w 0x1f3e22886128f6b 0x1cda560c56b0bb9 0x141c3744ac3876a 0x2b1e26e86e8958b) (w 0xbfc564c011015d 0x2b361bc871e9597 0x1c7434b86950056 0x252c31888f0959f)) (q (w 0xc3416c4ad19312 0x2b560dd861495a7 0x7da527c379149d 0x2b661868ad7836e) (w 0xdf61bf802506f9 0xdfe20784c5086d 0x21e2396c38d0e59 0xcc36187751092)))) (q (q (q (w 0x2b6e03482ba90f3 0x279256ec4430aa5 0xc0c381473f8e7e 0x1d863b0802293cb) (w 0xae256fc63f0c25 0x2b8617e829f069e 0x217a571c34f07b1 0x1a43dc49d593aa)) (q (w 0x2b9603382ba8f73 0xb42573c29d059d 0x8941ee4ae9810e 0x21c2ab4aeb8452) (w 0x27b64f6803295db 0x2aa3a0c8a90e81 0x1f72230c55708c2 0xe4c51ac2cd146a))) (q (q (w 0x2bc615286f295df 0x1e2e3ec88bb0f15 0x27723ecc6350e19 0xb3a579c5210a46) (w 0x2bde0438af5870e 0x1c1a57cc5270e7d 0x1ad43034afb8616 0x2bfe27c86d895fb)) (q (w 0xb3a580c4f90da1 0x1ad43024b03854a 0x1d5e3ab8800960b 0xb02400c5f90df5) (w 0x4fc54b4b0794a6 0x2c2e0de86189613 0x1c12586c1bd0c39 0x172a4dfc6f3137e))))) (q (q (q (q (w 0xc5416e4b0f8272 0x2c4e29b80ee9623 0x1f3258ac6a50e4d 0x5d437d4b17953e) (w 0x2c6613a86d282eb 0x155258bcb170575 0x1740784b1b810e 0x2c7e3198704963b)) (q (w 0x2272590ca9f1131 0x22bc44647518ea2 0x242fc489d906a 0x214c3f04b23800e) (w 0xc243814b259076 0x2ca62f7866c964f 0x22fc431c89f10c5 0x1f7644f87dc9657))) (q (q (w 0x2a9c1668b2d917e 0x1d3c4464b2f8726 0x1d3e0d086f30c0e 0xaf2598c1a10c0d) (w 0x2c8c37d4b3380d2 0x2cde1c28734966b 0x181259cc29d0571 0x2cf63518b3b8bc6)) (q (w 0x22e443ec8bb10f9 0x1e7a59fc6d11173 0x212a4edc00513b6 0x149458d484b953e) (w 0x214642988509683 0xca521ca430dfd 0x285416647718ee2 0xb2c3054b43859e)))) (q (q (q (w 0x1c00585388597 0xe4c59282ce8a73 0x2d1604382ef1636 0x110c5a3ca370e4d) (w 0x226c3824b498d56 0x20c452582ba9697 0x292e44288829063 0x1c025a6c43b0aa5)) (q (w 0x149456e4b4f948e 0x296e52d870096a3 0x1c9a5a9c1b10c29 0xadc37d4b559656) (w 0x2d3e5a7872a96af 0x1bfc5acca470e4d 0x2d76432883896b7 0x110c5afc5530c0a))) (q (q (w 0x2d8e4fb86fa96c3 0xd2a5b2c05b01dd 0x200c3f14b678cd6 0x22c43ee82ce8fc7) (w 0x205644f881496d3 0x1c9a3c7c89f0f1d 0x2dae41d88531186 0x20ba5b6c2ad0df5)) (q (w 0xab4170482f913e 0x2dc613a86d896df 0x26a5b9ca130599 0x2dd606580cd009e) (w 0xae25bbc3bf05c1 0x21dc3c44b79853e 0x2dee019808d0ee6 0x2df6379889d0aa5))))))) (q (q (q (q (q (q (w 0x251a5bfc10b14f9 0x12ca5c0c9730ac6 0x229c3b64b83881e 0x2bc444e8b1a8edb) (w 0x2bc60828588913b 0x16142c3841b0965 0x240058b568837 0x2e1e1db803a970b)) (q (w 0x2e2614f829d11fd 0x186a5c5c3c10e69 0x22343794b8d9512 0xa941c382cc911b) (w 0x132c2894b8f85da 0xecc04882da9723 0x9c014837a9727 0x2e5e2698552972b))) (q (q (w 0x137c3724b998b96 0xef458e4b9b88aa 0xab437d83430692 0x2c2e2f98b0a963b) (w 0x15625cec3a50e55 0x2e863818b9f9642 0x189c2218b9f0dfd 0x41450f802a973f)) (q (w 0x295c5d1c5830486 0x1a725d2c52f0e3e 0xb825d3c027004a 0xe344804ba9837a) (w 0xa941ce832c9757 0x2ebe0db82d8975b 0x2ec6019876d0f8d 0x1a6a02ec05d1669)))) (q (q (q (w 0x27ca34cc6990052 0x1a6e1a58343020a 0x1b4c38d8a5910fd 0x2cd6346866c93e7) (w 0x155a5d9c5110dd1 0x14944ac4bb58dda 0xfd40848158976f 0x21f442f4bb987f6)) (q (w 0x2ed4302485f8da2 0x534075813290fb 0x47c0808158976b 0x2ef60b781929777) (w 0xd0a5dfc34d07e9 0x1ad43934bc1842a 0x56609281589787 0x22b645788ad0e35))) (q (q (w 0x32a5e2c08711a1 0x1b4a5e3c0190ade 0x5dc1a14bc99172 0x5c40c94bcb82f2) (w 0x156421d8616979b 0x14408180788c2f 0x227c41b8554979f 0x2f462b78714906f)) (q (w 0x1bc458d4bd38c8e 0x201e44b880697ab 0x9dc01187430f91 0x1d063a080048e87) (w 0x1c7a5ebc1b10325 0x296441a4bd986e2 0xb44592855897b7 0x2f7614e808705d2))))) (q (q (q (q (w 0x213a5efc12507f5 0x1c9a441c883110a 0x1ba259fc4f9167e 0x1baa5f0c6e30996) (w 0x19e438d4be38ba6 0x39e073800c97cb 0x154a5f3c6f90689 0x21243b44be98a4a)) (q (w 0x39c1a247698046 0x3f415d4beb93ee 0x19c1b582ba97db 0x95c12a82cc97df) (w 0xda42d1802284ab 0x10a25f8c71b06d6 0x2fce235846d0802 0x2cea5fac22b0571))) (q (q (w 0x110c43e4b3b8886 0x2fde11b821890fb 0xd0a3b6c76d0065 0x89415c4bf9841a) (w 0x1a34347802a97f7 0x2ffe095834497fb 0x8a456c8ad1135 0x1d8c5f886810cfe)) (q (w 0x1aec019876f1152 0x4041fb47638b4a 0x21b6457886c8edf 0x2c523e8c89f0fa1) (w 0x1c9a5f8c899148a 0x640664c01949a 0x301653987029807 0x21ba603c8ad0e05)))) (q (q (q (w 0xba4507486f910a 0x302e2568b289813 0x2ef2606c4e10dd1 0x2ef60fc81f70482) (w 0xe0a607c0190195 0xbec1ec4c118052 0xab45d74c13827e 0x305e1188296982b)) (q (w 0x62c39e88a70f4d 0x17942f3873d800a 0x2e0e2628b829833 0x28a25e6c2331799) (w 0x17bc33a4a298be6 0x30762f98ad49837 0x2f1a5c9c30f1725 0xabc5d44bc7863e))) (q (q (w 0x2f4e18f8bd29753 0x2a72306c5e30c19 0x16c02e4a9d8d46 0x28b61748a2c80bb) (w 0x12515c5f71455 0x1d1c00247458e8a 0x1d263a480048e8f 0x8a002c74b0009)) (q (w 0x1d94011474b8ece 0x8e3b580228ecb 0xca3b3c7730065 0x1de402640338eea) (w 0x4763ce811c809b 0x136a117c7c5045d 0x208c26d476b9042 0x1dce42d85ec89b7)))))) (q (q (q (q (q (w 0x17b23bac8590bd9 0x215c2f6477990ba 0x1e7644886f28bdb 0x1bca3e2c88b0de5) (w 0x224c3794821911e 0x1bce44a86f29047 0x20ea3b5c8850ed5 0x214c026483b90a6)) (q (w 0x1e4e4018792809b 0x8ba3f6c8030fd9 0x22ec3e2422f9006 0x1f9e45787e68f8b) (w 0x2232401c8af107d 0x227c410483f915e 0x1e0e45387829043 0x1df23ddc8a70f75))) (q (q (w 0x22a43d4477d9152 0x1ef645487bc8f53 0x210a40ec8a91039 0x22a443848439152) (w 0x17b645485ec90a7 0x1dfa3afc8970ebd 0x225c3c3477f912e 0x1eae44b87aa8f0f)) (q (w 0x1d1a3a2c8970e89 0x21dc3a5474790ee 0x1d9e43b87668e97 0x1d223bac8770ee9) (w 0x212401947499092 0x163fa80048067 0x305a011c7f50045 0xea453747f584b2)))) (q (q (q (w 0x215e53a83d69093 0xe1c17681a1059a 0xac40064859854a 0x63e119818e90b7) (w 0x8ce09f830507b9 0x217633682370ce9 0xf5a438c4af083d 0x1c42176c38705da)) (q (w 0x22162b188778c76 0x12bc25384330a89 0x44c3b6488b8a5e 0x242c18b88d6911b) (w 0x22463178700911f 0x1a820b8c171031d 0xb420c7c66d10ba 0x20fc30485518aa2))) (q (q (w 0x225601380ee9127 0x185430e84790ca1 0x103c217818e912f 0x229e118866e913f) (w 0x25b2454c3590e35 0x22ee4bb88af8b22 0x262a537c679130d 0x17c43094c178c5e)) (q (w 0x3086097809a983f 0x252611c431090d 0x17d437d4c25825e 0xdc2de4c278a62) (w 0xd42e145bd8b82 0x29be53789888b83 0x30a648c8aa711fd 0x17cc615c5f10019))))) (q (q (q (q (w 0x30be09580ee985b 0x2eaa618c6a30cbd 0x24025d5c72b1566 0x30a2619c38d073a) (w 0x178c57e4c299756 0x30d6273845a95fb 0x30de46e8b71118d 0x30e627384e5083d)) (q (w 0x85a61dc6370c25 0xe4272867510ba 0x30fe5fe866c987b 0x310610a8bfd0cdd) (w 0x762621c1bb0c39 0x1562622c30b0022 0x13c44f64c47810e 0x85434d44f789ee))) (q (q (w 0xe1c1a983d69893 0x1384273848c9897 0x313e1038670989b 0x2392628c2a50599) (w 0x24da629c30105d6 0x315e3958c55871a 0x316617e830111cd 0x316e541859d13d9)) (q (w 0x25b262ec5250aa9 0x31864bb8c5f8b1a 0xc044784c6392ba 0x319e3cb89c298cb) (w 0x135c2258005101d 0x5043a587a489af 0x5043bb808c98d3 0x1dde08980d101aa)))) (q (q (q (w 0x22f2635c6770e39 0x31be5598c6d907e 0x1dc2638c2af0385 0xe7c5bd4c738f0e) (w 0x1c7c1bc89d098eb 0xc5c3864c778e3a 0x319e63380d698f3 0x1c3a63dc58d12ed)) (q (w 0xa7c41f4c7d863a 0x109c002880898ff 0x216613a88589903 0x15ea641c63b0e15) (w 0xbfc0364c85808a 0xd5415f8b79007e 0xa7c2c9858f0ec2 0x13643b3876d0f02))) (q (q (w 0x321e08d839f0e4e 0x23da644c56718f9 0x3544ee4c8b962a 0x323e18b870e991b) (w 0xc5c4664c918ace 0x1c0a649c70f0622 0x1bdc16d4c958602 0xe841cf89ec992f)) (q (w 0x1d1432d8c849933 0x321c63b8185130e 0xe7c1c68771126e 0x1c9c26c840b0236) (w 0x29142a985550e56 0x29fc401883f153e 0x14ec64a889b1132 0x149414f897711e2)))))))) (q (q (q (q (q (q (q (w 0x262431a89848cb7 0x1c344c38b150d6a 0x242c49b831118ee 0x1cac5598727071a) (w 0x321e13586d6990b 0x26243b886a509f2 0x252c30f8635087e 0xc443a288850e1a)) (q (w 0x15544858081010a 0x322446b8b1b0aa6 0x178c2f485eb130a 0x1c3a442cc77130e) (w 0x7242b382cd111e 0x304c5bc83d711ae 0x24dc1c682f9069e 0x20845258757110a))) (q (q (w 0x23143e887dd1542 0x262c64288bf1182 0x25b414f85250cb6 0x26344788977131e) (w 0x17a4101465b98c6 0x2442442c7bb0e7e 0x22f43934c859636 0x178c35a883f1937)) (q (w 0x327e1ce82ce993b 0xf5a38ac31d0e29 0x3142650c27505f2 0xe7417381a1165a) (w 0x1d5c4624ca39566 0x329e3958c13194b 0x24e2654c51d1691 0x2acc1c6890d147a)))) (q (q (q (w 0x1d6444c4cab8e56 0x266c27c894e8eb3 0x32be0d08afc995b 0x6aa658c2750465) (w 0x32ce0ec81d702c6 0xd5465ac1890571 0x32e613a83d6996f 0x32ee57081cf07ad)) (q (w 0x271265ecb590e01 0x20fa65fc19f0336 0x330e2f48cc18a56 0x252a662cacf126d) (w 0xc1c5a74cc78c66 0x14b43a24cc9871a 0x24dc18e88d68a5b 0x148c39f4ccb8e1e))) (q (q (w 0x6245794ccd8a42 0xa7c65b4af3830a 0x27aa667c301196f 0x2312668c5a10b3a) (w 0x103c5784cd38fda 0x158c26684330056 0x90c29785490a9a 0x33560288c2e95e3)) (q (w 0x42c0158a1f0b12 0x90c2978ba515e2 0x2e0a578c71f0e3a 0xca45784ba589ca) (w 0x1c745d1858499af 0x335c4ae4ba38e3e 0x23d266bc65b131a 0x239c63b8acf1916))))) (q (q (q (q (w 0x1532645c72b071a 0x287c266858919aa 0x316466ac379149e 0x2e8c64588bf180a) (w 0x1c74297832911f2 0x30144c54c8b8e3e 0x262266dc8bf19b3 0x2b3c66ec987162a)) (q (w 0x1cac1c6893718ee 0xc044c54cdb99b6 0x25746458cdb19bf 0x442364c8b931e) (w 0xcbc02080d899b7 0x33863cb87bd0406 0x196c66b8c8b1319 0x335e3d5818a9917))) (q (q (w 0xd5c671c06b0575 0x14744104ce5853e 0xd3c09d83d899cf 0x33ae28e855499d3) (w 0x82e2fb820b0cdd 0x1a46098a850575 0x14842f4882099db 0x1f04101874519df)) (q (w 0x19406c87990f36 0x9a413781850f83 0x2de415d832d0656 0xa7c1c6834f07ae) (w 0x13da678c7d119ca 0x262436986d104d6 0x2304525867714fa 0x33d62b78c8299e7)))) (q (q (q (w 0x3643cd859d0e95 0xd3415d832d00ca 0x1f44672829f0e3e 0x1c9c45f88bd0fce) (w 0x73c36a4cf78aee 0x33c449b41cf8da2 0x22f43f388c50eae 0x15dc3938cf1917e)) (q (w 0x1c7c1bc8cf299f3 0x1c744858a3d0c3e 0x33dc1ce8cf90e4e 0x1c9c45f87d119ca) (w 0x33a449b4cf391e2 0x208267bc8c50eae 0x167429e8761110a 0xd3415d832b00ca))) (q (q (w 0x22f43f381850e3e 0x1f4465b8ce5053e 0xe84393802d117e 0x33e61a6871e910b) (w 0x32dc679888516f2 0x23c439388bf0fa2 0x24ec352893c910b 0x33c62bb8cf099e7)) (q (w 0x262467dc6a5130d 0x2b3456789d119fb 0xe8467b4cff8e3a 0x24e2678ccff19e2) (w 0x33c462b4cf78d56 0x27446794cf199fe 0x33c44784cf394fa 0x13e44a54885910a)))))) (q (q (q (q (q (w 0x235c4c4856f0da2 0x28f4649861f159e 0x230452586771216 0xbe417f871d0e4e) (w 0x24dc4788cff05ce 0x2216478888505f2 0xaec13481650f81 0xf5c196832b16f2)) (q (w 0x1f9c1c6834f19d2 0xa7c4628757117a 0x22fc3e88cb719ca 0x1f04381893e8f83) (w 0x1e823e0c8bf14e6 0x1f0462b4cf199a2 0x1c0c4c547c18aee 0x23c262bc7d7114a))) (q (q (w 0x270a3e0c8850f82 0x29a444c4cff99a2 0x1dca681c7031a03 0x1da441f8541080a) (w 0x2a3c35d859d15e6 0x33c40a0806919fe 0x340c1d0839f18b6 0x29144288ce51802)) (q (w 0x2264451882d14fe 0x6244c587031136 0x2bce1e8829f030a 0xe7c678814118b5) (w 0xaf40348d030742 0x29144288ce5196e 0x226c44c88a314fe 0x23c4579898b0e06)))) (q (q (q (w 0x221414f87c107a2 0x1f044428cde8f83 0xabc42d47c191e2 0x1db4137876090b7) (w 0x250c1c38916910b 0x316e1a78cec95e7 0x1c723e0c7c1131d 0x540ea4ced93a2)) (q (w 0x1f0432d4cf18336 0xec401d465b9916 0x31d61d08c748f83 0x1d02645c177042d) (w 0x2632290c5210a46 0x2e8a291c9770cb6 0x1c7438f852f19aa 0x364101832e8cb7))) (q (q (w 0x1f143ca87bb0bd2 0x14f43b087650e8a 0xaec260818500ca 0x1c6c6678b7919ca) (w 0x226452c8a7f0fce 0xc0414f83591136 0x28de51b8a8e99ab 0x1e72681c4d90aa5)) (q (w 0x167c4bb4d0590ca 0x62a684c5231a0f 0x29a44554d0b82ca 0x88c51d87cc94d3) (w 0x5042e54a3b996e 0x1d9c3cf8d0d9502 0x22fc426879b0f2a 0x1e8468689c29a1f))))) (q (q (q (q (w 0x362686c8bf109a 0xaec3a580410f36 0x1a1a688c29f196e 0x1142aa4d138d62) (w 0x6144ee4d158a52 0x34665bc8cb71a2f 0x1f0c10187630e4d 0x34440c28769065e)) (q (w 0xa7c1ac8b79196e 0x168c2d2839f0742 0x315c68dc8bf0fd2 0x80a62bccd90aee) (w 0x33644584d1d8d76 0x22c468d4c5798ae 0x17f430081d29a37 0x400187c50bda))) (q (q (w 0x89c19780d90096 0x27ac3b181890446 0x16941cf83a1053e 0x17b62d183590e36) (w 0xe846878d0d0e4e 0x22fc3f4838d073e 0x1d4c3e688b10b4a 0x17f62bb8d1b0fa6)) (q (w 0x1c4c26184750a25 0x18d430986e10cda 0x1ac44af89630bde 0x17b2686c4d1151e) (w 0xe843b389c30f36 0xc4468645ed873e 0x3436482893112c2 0x343e3b488730d0d)))) (q (q (q (w 0xb8465586f70c29 0x7440ec81970c3e 0x89c2ac807d0146 0x7461c28d0f0312) (w 0x1b842b184a70a25 0x17bc31a8a870cda 0x7444878911121a 0x136435885cb1a1a)) (q (w 0x17b42688a81151e 0xe741d085770ec6 0x168c2d2838d073e 0x2a7c1ac871b0cee) (w 0x1f343a985fd0e4e 0x22c445f8d1b0fa6 0x7462bb87e9109a 0x2a0a2f6c6590405))) (q (q (w 0x1fac3f68851118a 0x1db441085ed065e 0x1e040a0806d0086 0x27ac3a587bb0f42) (w 0x1c6c2d18d110ec2 0xe341cf83a10b4a 0x61414f82bb196e 0x17f61ac87d116f2)) (q (w 0x32dc4e185a313d5 0x31a42e547eb8fa2 0x1fac655ca810b46 0x32dc1c6839f0742) (w 0x21444558a450fa2 0x15dc2d285fd116a 0x17b429388208bfb 0x168c3b087bb030a))))))) (q (q (q (q (q (q (w 0x344a3f5c7d117de 0x1fb446287270ec6 0x1db443987eb065e 0x34443b087691a32) (w 0xe7c1d0871b0b46 0x18c5f78cb716f2 0xd6414f87d10576 0x1eec68e876c8fd7)) (q (w 0x168c6888761065e 0x22ac3f28a450e4e 0x32dc1cf83a10fd6 0x1f445f78b79030a) (w 0x7442fe8359053e 0xafa0e8cc570aee 0x337c0e845fd8312 0x270a3f5c5231a12))) (q (q (w 0x155262bc9eb1956 0x235a655c03f0a52 0x324e1c68c930ace 0x324c6198c891191) (w 0x1fac4ae839d05fe 0x746684852303a2 0x15642a980490119 0x23dc31a88f28fd7)) (q (w 0x7460e888f09927 0x1d1251dc29f1475 0x6142ac85550812 0x1b406c82bf022e) (w 0x4427e44099a2a 0x80c33c85cb015a 0xbc08b811100da 0x209c3dd8781005a)))) (q (q (q (w 0x1d2c0c280411a22 0xcb419589eb0ec2 0x1f9c4288b790576 0x22f4461878f0fa2) (w 0x168c51d872b117e 0x169414f83590e36 0x1022017c57714d2 0x1d943a5877f0f36)) (q (w 0x169438d85a30446 0x29642bb829f06b2 0x2a843f3832d0656 0x1cac45f88bd0fa2) (w 0xa7c1ac802f05fe 0x2b666b8764805f 0xcac11081650b46 0x22f43e887e716f2))) (q (q (w 0xd642d2872b117e 0x62c15f4409853e 0xafa51dc0010082 0x88c51d806d1a16) (w 0x159c3874a3b8606 0x110c27c8c9294d3 0x45c08885590b96 0x158c4748d1501b2)) (q (w 0x239c4728a3d0e1e 0x29a446382fb05d2 0x1eac3cd8a3b11f2 0x88c3b2874b0efe) (w 0x1c6c196832b0b46 0x29643f388510b4a 0x22f446187d11542 0x1024171872b117e))))) (q (q (q (q (w 0xd640e8802f11d6 0x34242bb829f0a46 0x18a43ba87c4805f 0x1c0400080030096) (w 0x1f5c19788a501b2 0x32dc11186810f9a 0x211c42287950046 0xa7c1ac85ab1082)) (q (w 0x1ed40ec41118982 0x7460c48cb7044e 0x10262d5874b1089 0x3f45f7878d015d) (w 0x13040e8840901f6 0x2be14f83590e36 0x17b2017c02f12ed 0x10c197883f04a2))) (q (q (w 0x46468841d18082 0xbe017898e8eeb 0x11608b804501b1 0x45e0a0876d0f3d) (w 0x25623c6c59f12b9 0x148a3dac5910b3e 0x742017c02f115e 0xbc4bb41d18fce)) (q (w 0xd4c09f83d8805f 0x210626185128a47 0x43251dc0e90019 0xa9464f4c9380e2) (w 0x2a0426c846a993f 0x13b421f846a9a13 0xe841cf89c29a17 0x321e3598c869a1b)))) (q (q (q (w 0xd6c38d82230655 0x3456273803a9a27 0x19ba68dc4150019 0xa7c62d4d1d83f6) (w 0xa7c1ab8ae49a3f 0x34860c282bc95cb 0x348e4e187bd0405 0xd5e14f835717d9)) (q (w 0x3142692c9d10e45 0x18a40d0870113b2 0x349e3f387f893b3 0x34a6081805100e9) (w 0x34ae4c28aab130d 0x2aa696c40b0aa5 0x6fc30e4d2f80fa 0x34ce257800c9a63))) (q (q (w 0x342631980111a11 0x162269ac4bb0b95 0x4ac02f4d378256 0x34ee00884689a73) (w 0x3269ec42d0019 0x17dc37d4d3f837a 0x346a1c2af1a83 0x13d433d86d09a8b)) (q (w 0x351e1ce8a0e89eb 0x172a6a4c06f1859 0x32ea6a5c4f901f6 0xd3c6094cbb869e) (w 0x2fca6a7c38d1a9b 0x80a6a8c765100e 0xac437d4d538f76 0x17843034d558a6e)))))) (q (q (q (q (q (w 0x34de69b85829aaf 0x17f26acc4e30965 0x16222fec29f06aa 0x14cc0064d5b985e) (w 0x163c09c89ec9abb 0x353c49b4d5f8b96 0x358e1c6872a9ac3 0xe34650c34f1941)) (q (w 0x359e205844a9acb 0x154a43bc56f10ed 0xbec68f4d698a3a 0x35ae35589849a3f) (w 0x6141014d6d9312 0x2a7c4084d6f865e 0x35ce3b487c29ae3 0x154a6bac6851931))) (q (q (w 0x1dd46b74d778a4e 0x270415d47759462 0x35be17f8ada9383 0x35d26bcc51d1699) (w 0x1c6c35885a70b52 0x1f5c52288b70e4e 0x1dd26bac3590f9a 0x1da43e18359053e)) (q (w 0x35ee3e882ba8eeb 0x15222f6c16d0bd9 0x92c0eb4d7d8a5e 0x360621e8d769aff) (w 0x119a6c1c75f0ec9 0x10f42a94d858886 0x362626284329b0f 0x66c3034d8b881e)))) (q (q (q (w 0xecc3e0419b8bce 0x1b0c340871a8767 0x1d3464c887b06b6 0x1c6a361c39f0742) (w 0x1f0613d822706b6 0x32ca6c6c22b0e35 0x1dc43e387b10f82 0x1a1438d47c18eda)) (q (w 0x1d823e3c35b0d0b 0x1b626c7c5a50b46 0x201c3b24d9184e2 0x1f1c6c744298852) (w 0x181437685529b27 0x24f26cbc4431b2b 0x32ee3ab89a31976 0x262a6ccc34f1971))) (q (q (w 0xbe449f4d9b9122 0x129c28a4d9d8602 0x3686652872a9b3f 0x261a6ccc38d1b32) (w 0x22645228b1518ee 0x8ba6d1c3011122 0x62413881fd0cfa 0x16544ee422f86aa)) (q (w 0x13ec011882884e3 0x26346d1898a86ab 0x178c41f4da39312 0x754124827a9b4b) (w 0x1d6c00a41d583b2 0x1d6e3528728802b 0xa7c03280d50099 0x1f4465d4da78a3e))))) (q (q (q (q (w 0x332439588bf118a 0x32ee6ce893d071a 0x367465d8d99126d 0x268c6cc893e9977) (w 0x32ee6d18d9d1976 0xfda6cec42508cd 0x1ca26d1c155061e 0x36ae1cf8da98d66)) (q (w 0x1c3a65dccbb11e1 0x1aac4c84dad8abe 0x242a6d7c727162a 0x320c51c89851946) (w 0x2c544c34ca38ad2 0xb3c0438cca9b63 0xa7c485839d05ce 0x1d12665ca3907a2))) (q (q (w 0x33ac41080810bd6 0x1d946778aa10a3a 0x257427a82ff15ca 0x1a94117894b11ae) (w 0x332c2b6855f130e 0x23143e887dd1496 0x31dc6d888bf1182 0x263414f8ca315a2)) (q (w 0x8be65d802f1312 0x3662651caa11b2d 0x262449b8cbb85f2 0x105427184549997) (w 0x10140408d1699df 0xaf45728cb7084a 0x1f4441085410156 0xbfc14f882f0f1e)))) (q (q (q (w 0x1016008851d00d2 0xdea117c22f1995 0xb8c38744258486 0x1c2c23e8514905f) (w 0x177c2ec84e10992 0xbec56d4ccb8a9e 0x36660aa85d895b7 0x1b0a117c22f11e1)) (q (w 0x3f42cc8443087e 0x2a7c52285530e4e 0x1c0444d889914b2 0x1b0e29283010c66) (w 0x36ce06a80d100d9 0x36d63eb88a51b35 0x1d623f6c7ed116d 0x166c64c4db78a3a))) (q (q (w 0x169c64c4db98b32 0x17f62fe8dbb8b52 0x32626dec7c71b75 0x296438d83570d06) (w 0x32dc1ac88911136 0x337c6cd4dbf8d62 0x366e39588bf14e6 0xe8464a859719a9)) (q (w 0x36fc3934cd5873e 0x262c4488899148a 0x26246cd8cdf1b6a 0x31d441b4891845e) (w 0x17f46de80651162 0x14741ce87270d62 0x10fc6de45fd9aea 0x22f45508a590aa6))))))))) (q (q (q (q (q (q (q (q (w 0x20de28e85fd117e 0x1ca263ac04519d5 0xa5266fc32b0cae 0x5a40e94d9b8476) (w 0x1b2c3648d23030a 0x291419787270d62 0x1f4c3e687530fca 0xe8414f835701ee)) (q (w 0x334c3934d23873e 0x36ec6ba86b10eea 0x19e46918683073e 0x334e1ac871b0f8e) (w 0x1b3c0eb80a10aad 0x17943b581ab0d9a 0x14ac24a88210816 0x7442cb874500da))) (q (q (w 0x28c415d8775030a 0x1edc3e88aa10fce 0x1c9c45f88bd1182 0x1ac43c087b10f86) (w 0x32643a587650ed2 0xe741cf829f1a46 0x1c6c33c86830f8e 0x166467041ab86b2)) (q (w 0x80c19780f513d6 0x61435889c30f7a 0xaec65b8727162a 0x1f443f28a451462) (w 0xa7c0d588b11156 0x20bc1cf83a106b2 0x4427d41ab9312 0x1c2c30f86d703ae)))) (q (q (q (w 0x93c68885971b66 0xb401886b304d6 0x1e043e188270406 0x171c3a5876913d6) (w 0x28c40c280f70f6e 0x1f4414f83590576 0xcb43418679105e 0x292c38d87c70656)) (q (w 0x22f44608a590fce 0x26240d5872b117e 0x1f02018c359053e 0xe342ff84d908be) (w 0x154c2a083a1073e 0x1d543958ab30e4e 0x22c445f8753153e 0x1f4c3e687d50f8a))) (q (q (w 0x1a428e84050022 0x258c4a882ff1ade 0x6ae1ac829f11ba 0x13bc3938a4917e5) (w 0x18c400888070d62 0x23444a287651932 0x93e3c9883c83a3 0x348c0e8859719a5)) (q (w 0x1c6c33c86830f8e 0x35bc2fe41d186b2 0x22ac3e88a4512ba 0xa7c1ac81d11162) (w 0x234441b88ce83a3 0x25120e8c1d105fe 0x1d142cb85791b0e 0x104101802d1a22))))) (q (q (q (q (w 0x1d9451882bb030a 0xd6407b87690f86 0x165c63a426b853e 0x1e6c13582ff11a2) (w 0x1a0c33c80f70e96 0x1c6c3e3832b065a 0x1f445508a590fce 0x74439588bf117a)) (q (w 0x15b42af85690356 0xc61ac829f0062 0x6ae3f488bf19bd 0x10220e8c0651a31) (w 0xc4448426b81ee 0x62a018c22f005e 0x10fc5a3422f82ce 0x88410144058d62))) (q (q (w 0x285c15d445f82ca 0x17f603489e5092b 0x1b9a366c03111e1 0x33144c646cf851e) (w 0x235a3b5c38d0d9a 0x1dd649b890b1b46 0x7a3c9c50f0bbd 0x42c2ef80cd0a22)) (q (w 0xc3c1fd823b0702 0x9ec65947bd82aa 0x1f4e2af8a388f83 0x1c9c0578d091b71) (w 0x226452c8817148a 0x2ba417c89b1142 0x20de17f897314b6 0x30fc4c28c9d130d)))) (q (q (q (w 0x309400684e51752 0x1bd428d85330b8a 0x35f42a78549085a 0xa7c15d890b00c2) (w 0x171617f809d06b2 0x187c448c7011315 0x229438d86770dc2 0x5342e287d7116e)) (q (w 0xd642ea85df02a6 0x33622e2c51105fe 0x1b0c41b48b785fe 0x18431980111afa) (w 0x171c15d898b1296 0xd6417f895d053e 0x285e58f894a906f 0xbfc3eb88a51316))) (q (q (w 0x25742e288371493 0x1dac1ce83850d8e 0xe143ba802f0d9a 0x1716017838d073a) (w 0x20de0158d151845 0x5343738289051e 0x19dc2ea85df02a6 0x144445b88b10e36)) (q (w 0x18cc41748b786b2 0x262c4a58a170022 0x6c45b8a49196e 0x20be2e3809d05fe) (w 0x17161c685c5126d 0x226c52c86c3015d 0x252c64a80110c66 0x157452482bb1316)))))) (q (q (q (q (q (w 0xa7c2e382ff12ba 0x15844ae40af86b2 0xbc2e280af11ae 0x17163b586cd0d8e) (w 0xa7c17f85fd1315 0xbc3ba88b786b2 0x1dac1c6839d070a 0x20bc4ae45c58b8a)) (q (w 0xdf4366802f116e 0xca43b587170b8a 0x20bc3de88d6905f 0xdf41ce83851216) (w 0xca43b587170b8a 0x23422e2c6cd005e 0x4423dec56b0aba 0x171c46781118d86))) (q (q (w 0xa7c15d87e70742 0x1c6c53f830106ae 0x325444d8a5906b2 0x4444a246c38f7a) (w 0x171c3de86c30ac2 0xaec38d87e70742 0x29641ab829f06b2 0x325444d8a7f0602)) (q (w 0x17144c58cd5015e 0x1dac36686c7005e 0x4462f189e8815f 0x171603182a30575) (w 0x1b0e0db831503e9 0x1dae167825305a1 0x332a3dec2a1107d 0x55a417c1090216)))) (q (q (q (w 0x177c1f688b7824a 0x20bc01584cb0baa 0x20be38e871f0486 0x272a4f4c6ef0571) (w 0x285e1c9829d16d2 0x292613a862f0dad 0x1c0252dc11f0bad 0x21625a3c6d11482)) (q (w 0x8d41a54b6986a6 0x28143ed4c75868a 0x331611b8348940b 0x177a665c08711c5) (w 0x103422d4cd38a22 0x3366288848c99ab 0x147403488310a81 0x337e07285889063))) (q (q (w 0xdcc1ba84cd0055 0x344638f8ce18e3a 0x133438e4d1595e2 0x35d63f186f29a47) (w 0x361e22384491389 0x443048a9508d5 0x182254ac4430c56 0x36d62ab8da396ba)) (q (w 0x36e601380250d3d 0x179416880890e89 0x4940ad4dbb8342 0x36fe27285889b7b) (w 0x56c08f8dbd0b09 0x191c3884dc18df2 0x371631d84549b87 0x56a6e3c6150c3a))))) (q (q (q (q (w 0x48606680c90242 0x2c6a6e4cc35090d 0x2c5e28e8069162e 0x2bb26e5c4431679) (w 0x9d41764dcd9076 0x1f3454f8adc9b9f 0x93c0554dd18a3a 0x74e13a81d2849f)) (q (w 0x1cca6e9c31f0e1d 0x4ac1a34dd58b6a 0xe4c1664dd78262 0x376e109866e9bb3) (w 0x37761d182550e51 0x1cda6efc359180d 0xc0c2fe4de18b62 0x37961d0872a9bc7))) (q (q (w 0x1d3a674c38b19d1 0xd0a3a7c6a30bc6 0x1f1444c4de786e2 0x37ae2db87369bd3) (w 0x1f826f6c08b0aa9 0x1f8c1684dcd9b9a 0x100e201849a9bdf 0x185a24dc52f0a99)) (q (w 0x155a30bc2d1032e 0x20c1674df19642 0xda43424083874a 0x37ce35d876c8d0b) (w 0x18526fac1c10c39 0x270438d4df78382 0x37e632087129383 0x11826fdc6430641)))) (q (q (q (w 0x1f343ea8a9f0f22 0x147403488310576 0x37f631e871088c3 0x2b8e172838715c5) (w 0x154a6ffcb2115b9 0x29c41ec4e01887e 0xd846714a718e06 0x345e0c48d1699c7)) (q (w 0xb941c8808b059d 0x8641a44391853a 0x38161b183d69c07 0x1d5c15c82cd0392) (w 0x22fc46287d10fba 0xd8c1c9829d05ca 0x84c1e0834a8393 0x360e6c180129c0f))) (q (q (w 0x1852704c2130695 0x8941eb4e0b8bc2 0x38361af82b9044b 0x1b5a65ac35f1969) (w 0x2772707c27509f2 0x9241eb49dd807e 0x5ac0b182b88493 0x926129824882d7)) (q (w 0xb82708c3b50e69 0x5541f94e13832e 0x29643fc4e15861e 0x9d41b189f29c2f) (w 0x386e12e82969c33 0x1cea70ec1150e55 0x179c3a24e1f8b72 0x18f43614e218bca))))))) (q (q (q (q (q (q (w 0x388e1cb89ec8d87 0x13fa712c3bf0e69 0x14243704e279502 0x20ce03e88329c53) (w 0x1ca2715c2670dc9 0x18e45464e2d8d6a 0x38c609380949c5f 0x1c4a6edc5ef1bb5)) (q (w 0x2ac42a04e338c86 0x38d62b48c829563 0x190471bc5690e15 0x2a604380a89c73) (w 0x305271dc30d05bd 0x1cba60ac30d0752 0x17bc30e4e3d872e 0x390608383f89c7f))) (q (q (w 0x1bfa721c10501dd 0x159403a4e459bd2 0x392626684329c8f 0x27b26bbc4011aed) (w 0x1c240f74e4b84e6 0x1cdc61282e09c9b 0x394608580749c9f 0x394e14e82e50599)) (q (w 0x295a72ac0591849 0x34fa6dfc52f1b7e 0x34fe30a8613089e 0x1cda72bc3b70e69) (w 0x6d430a4e598772 0x14442ae85d49cb7 0x1c741ba8a7c9cbb 0x3dc6334e5f8e3e)))) (q (q (q (w 0x14b2633c57b0232 0x6c244452b8a56 0x432730c5730a5b 0x3652731c36f01ca) (w 0x36a26caca2f153e 0x13642254da98496 0x21ea732c7270aa6 0x854339487b8e9a)) (q (w 0x39a6693832a9ccf 0xbb61c382a505da 0x15426c4c9bd1b11 0xc5438645518de2) (w 0x1b8a736c6431cd7 0x33542474e6f8522 0x29145354cd5891a 0x34861508d209ce3))) (q (q (w 0x15e02c80570df5 0x1caa739cbcb0381 0x39d62928c6d98da 0x20fc73bc7db141d) (w 0x39ee2098e489cf3 0x162273ec4130865 0x104c21b4e7f81da 0x3a0e28e8b609d03)) (q (w 0x1bfa742c06f0ae9 0xc3416d4dff9bfe 0x3f41604e878dee 0xd22744ca7f06d6) (w 0x275454e4e8b81da 0xb840f182da93ab 0x1c8c1a683d6953b 0xf5a746c6770d96))))) (q (q (q (q (w 0x106422d4e8f844e 0x17f40348a929d23 0x78c32845fd8606 0x2d820f1c61d0c26) (w 0xf72549c6230bc6 0x18b437f4e9384ea 0x3a5e25785829d2b 0x1c6a74cc393141d)) (q (w 0x14dc5084e9b86a6 0x2a7c5228a6c9423 0x3a761868bae94db 0xb0274fc0850aa9) (w 0xe8c3944ea180d2 0x281474c4ea38d66 0xbbc0348363053a 0x3a9e29a86fa9d4b))) (q (q (w 0x3aa61e681770695 0xb7a755c07d018d 0x392a638c2db18e2 0xc5c3884e4b84da) (w 0x3abe08d85549d5b 0x3f42044eb18e56 0x3ad607d83d89d67 0x2a9a75bc6b30dad)) (q (w 0x3aee5508eb9917e 0x60275ec68b0e39 0x8b41ee4ebf832a 0x2403a4ec1844e) (w 0x3b1664480749d87 0x10ca604c29d1811 0x3b1e2a785490a62 0x1b12764c00b08a9)))) (q (q (q (w 0xa7416846c590f6 0x3b2e1d7873490f7 0xf641ee824b04f1 0x1db42248c468497) (w 0x2c0e1c38b0284f3 0x19ba766c1af05b1 0x15942a44ecf842a 0x21a66f788689da3)) (q (w 0x702769c5511635 0xba415d4ed582f2 0xd644e04ed780d2 0x3b6e00480ee9db3) (w 0x31a76ec00700e9 0x36a475b4edf8e12 0x3b86151806c9d6f 0x2ce61b182e51671))) (q (q (w 0xea718c0551c61 0x137c24747cf8f9e 0x97c6454ee38916 0x17b611185ec9917) (w 0x310a733c5f71ccd 0x188c6e54c438be6 0x2c162f18b049dcb 0x135a622c6331889)) (q (w 0xbe465a44d7880e 0x227e209889e996b 0x285a58bc2e9162d 0x189c4ea4a1785ca) (w 0x2a4e3518a9293ab 0xc2773c725005d 0x71c05740318e4a 0x2c5e14e8b16815f)))))) (q (q (q (q (q (w 0x1b3274cc2ef1d31 0x71c01846cd8e4a 0x1d3e312874e8063 0x7e2774c01903ed) (w 0x19b45374eeb8032 0x132421b4eed8cee 0x283a245c48b091a 0xf1439a4a05940a)) (q (w 0x111c3f18b429ddf 0x14745be86f30892 0xd2c0bb81c29de3 0xe0a779c3150387) (w 0x6cc16c4ef58216 0x2cf66828b3c9def 0x145a77cc37f0b05 0xd0a28bc4dd0986))) (q (q (w 0x11dc2674efb841e 0x165c4b5447388e6 0x148a3dac7b512b6 0x3ba291c2ef070e) (w 0xbe44724efd80aa 0xb9457a4eff85ca 0x14442b485d495eb 0x3c0e25784549e03)) (q (w 0x2aa46b14f05895a 0x16bc01d4f079d36 0x3c2e2738a889e13 0x20fc786c8bd0e61) (w 0x3c460df86149e1f 0x3c4e3968aa91d35 0xb4a78ac2310525 0x2102169c39d054a)))) (q (q (q (w 0xc7c6014f1789ba 0x7ae0f5801a9e33 0x2e1a78dc1bb0075 0x19143754f1d8772) (w 0x9240b48d528dd7 0x130407b86790ec2 0x1f1c628832d0656 0x29641a982a51d36)) (q (w 0x22644eb889b0fce 0xf5a6a9c8a50eae 0x1b421b2c36504e6 0x19147744f1f89e2) (w 0x3c8612e86e49dd3 0x3277ec1271df9 0x18f430a4f238566 0xac06f85849e4b))) (q (q (w 0x12ac10c4f27894e 0x10542584f298016 0x4bc69c4f2b89c6 0x156269cc6f70dea) (w 0x2d762218ee516ba 0x1822719c31b1c65 0x1c9a796c1a10c56 0x21944608f2f8d56)) (q (w 0x17dc13082169e63 0x30fc33887351e67 0xe1c1788b429e6b 0x19b479986709e6f) (w 0x1104276846a9e67 0x2ffe0988bfe8883 0xccc01584a70b0d 0x19ba79cc37506e6))))) (q (q (q (q (w 0xe1c6a94f3b93a2 0xe1439d4f3d9572 0x3d0670b8e9a9e7f 0x3d0e4d383931279) (w 0x3d1637a84cd0a99 0x17127a3c5bb0075 0x8fc0c94f4985f6 0xbf46f489b89e97)) (q (w 0x11445444f4d853e 0x186a55fcabf0c26 0x3d4631b8f4f88a2 0x8347a9c0e50055) (w 0x1c0a7aac343068a 0x26126f4c51d1bd2 0x3b427abc8f10c52 0x8241a14f5980de))) (q (q (w 0x89611482249eb7 0x2df2114c22d1d1d 0x139c30e422d8886 0x90c26386a09d1f) (w 0x1bd4515866f13f6 0xdbc1b6802a9ebb 0x3d7e2f18f4c86df 0x1cd409885b5170d)) (q (w 0x84401d4f618e66 0x3d8e00d84868423 0x2bf26f5c3b91bd5 0x1cea57ec6b516aa) (w 0x1bdc5464f65878a 0x2b4e0db83b515a6 0x5ac07e84c113b9 0xb3c4e58e0d0576)))) (q (q (q (w 0x1f7452c8757059a 0x22fc45e88c50fa2 0xd8c172829d0e52 0x3d9e2b18a7893bb) (w 0x22de2ef88b70ba9 0xc2618482f71201 0xc2446682f11191 0x158c18a87108613)) (q (w 0xdcc5fc4f698c8e 0xf5c54282b897f3 0x3dae29b800c950b 0x1f7441085e51685) (w 0xf6409a85d89edb 0x1caa7b7c3630ff6 0x17944ee4f71917e 0x27ba300c3930c02))) (q (q (w 0x295c4eec58301ca 0x27742c249ef8a5e 0x3dce0db82dc93bb 0x37c628e8df10dfd) (w 0x29927bac3b90e69 0x12ec6ce4f77861e 0x37ce35e8df29b3b 0x7ca7bcc51d16f9)) (q (w 0x1b927bdc17902e6 0x16cc7934f7d850e 0x3dfe1df873a9e4f 0x3e0600f85710191) (w 0x11527c1c5610a91 0xffc24e4f8589be 0x3e1e13a89f287ff 0x1d927c4c4af0cd9)))))))) (q (q (q (q (q (q (q (w 0x8f41494f8b8f56 0x1b9a7c6c6e90dc2 0x14542ef4f8f84ba 0x3e4e1d483449f23) (w 0xea7cac30d1ee5 0xf627cbc3bb077a 0x113c4db4f9986c6 0x2d42a249b78c7e)) (q (w 0x6cc16f40b58a9a 0x3e761e3803a9f37 0x92a7cfc1b305c1 0x3d5c383424b8f96) (w 0x3e8e3f6832c9f43 0x23c27d2c3591152 0x8d410c4cc7998e 0x4ac156834b17fe))) (q (q (w 0x3ea604783269f4f 0x323265cc3071971 0x4fc6c14c8d81a2 0x14445604d83827a) (w 0x18452982ba9583 0x2e0c2c44a538a9a 0x3b4a7d5c52f1b7e 0x7da769c8350fb6)) (q (w 0x2cf27d6c2910c72 0x13242ef4b3d8bc6 0x67c35c86069f5f 0xe641cd89c29f63) (w 0x3a5e29a8e968733 0xe027d9c2b50695 0x26a7dac0270052 0xf327dbc12700aa)))) (q (q (q (w 0x49c1a54fb984c6 0x12ec2044fbb825a 0x3efe1ba802a9f7b 0x10d4264847109d1) (w 0x3f062c1852f086e 0x272c498859f1269 0x25727e1ca6f14b2 0x3f1e4c68fc59a0e)) (q (w 0x263a7e4c5b90e65 0x17cc37d4fcb8e56 0x3f3e55b872a9f9b 0x3f4e4c78fd19316) (w 0x3f5e1c28fd58c3e 0x167c4bf4fd99f92 0x167c4b44fdb92ca 0x29143958fdd9306))) (q (q (w 0x3f7e7ed86ff1132 0x26a44cf8bf10dfd 0x3f7e7ef89a5135a 0x262445e8daf1fb9) (w 0x242a7e1c3a91f86 0x261c4c288f1195e 0x3f8639588bf10c6 0x3f0e1c28fc31fba)) (q (w 0x16241998723131a 0x26127f1c5af1cce 0x26127f2c9870bc6 0x263c57ec98715fa) (w 0xcc40c081971fcf 0x3f0c4c68723032a 0x13a42d78fe30dea 0x399c238863b0c8e))))) (q (q (q (q (w 0xdfc21a80290992 0xacc005861f086e 0x2542198cfd91f92 0x1d27e1c9930886) (w 0xf941f483a916ea 0xe401b82450532 0x191c2a4817582ea 0x10cc01584810906)) (q (w 0x2c0038583093e 0x36fc19980e5067e 0xacc7ec83310a5e 0x2614772894a8533) (w 0x36bc45f8863130e 0xaa6d7c989131e 0x191c218854902ea 0x399c6d784810906))) (q (q (w 0x3f24003829909ca 0x36fc19980e5067e 0x3f64198852f1f9a 0xa4c37341758566) (w 0x29cc37f898a8533 0xe147e94331917e 0x3f062dc8fc09fb3 0x3f627f1c3310e51)) (q (w 0x2c30f837f1f82 0x3fa637f89949fb3 0x1c1a7eecfdd1359 0x190421a4feb98b2) (w 0x3f660ba800b1fb2 0x15241918b751a51 0x17541df83af02b6 0x10cc24084830c8a)))) (q (q (q (w 0x16e47e0849f09ba 0x39429780370016 0x1ad44c24fed9b7e 0x263c7f18fef930e) (w 0x3fc662987009fc7 0xe1430f8fed1fa5 0x2c127eccfd902ea 0x26144a58fed8886)) (q (w 0x3fd64318ff3930e 0x3fe63958ff7917e 0xe1430f8ffb931e 0x3f0473386350c82) (w 0x3f643208433098a 0x3f720bac1750016 0x161c2d78acf1fa2 0xe1430f8fc10796))) (q (q (w 0x3f061bf8039006e 0x3f7a7e8c5b90b0d 0x161c2d78f330e3a 0xa41c2861f1f82) (w 0x10dc01380ef1fa2 0xdc1bf80070016 0xf3c1e58a3902ea 0x9c24080ef1fa2)) (q (w 0x1c21b837f086a 0x5d401c80370016 0x3f4628e891c9f83 0x3f664b085e312bd) (w 0x1bfa7efc51d12c5 0x5e437d4ab19562 0xa7c54c4ffd8c3a 0x3ffe24085489533)))))) (q (q (q (q (q (w 0x3fe60178ff91259 0x10cc01380ef1b7d 0x5d47e0800b000e 0x40c0775001806e) (w 0x40160178920a007 0x1c6df90030a91 0x400424080370a5e 0x6020bac1751f82)) (q (w 0x3bc13085890df2 0x3f06003803b1512 0x400609881290b0d 0x2c21a4fc19f82) (w 0x16c438e8fc6a00f 0x402600380ef0b0e 0xe14805c61f1fc5 0x40343238194a01b))) (q (q (w 0xec33690091886 0x40040138fc10052 0x11c4005843706fe 0x19ba7e0c175200e) (w 0x356c2c1500784c2 0x1bd421b837f004e 0x3f0600580071f82 0x191c804cfe1131d)) (q (w 0xeec621900b201b 0x161c075803b0782 0x402e73383850c3e 0x3f5e01d83c11fad) (w 0xeec621900d0262 0x402c098803b0782 0xdfc21a8e6708e2 0x5d400583850c3e)))) (q (q (q (w 0xf0c01d4fc19f82 0x403e1078180a017 0x10ca808c2b304c6 0x400c01390139ffe) (w 0x2c0038fab01de 0x405601a8fc10a5e 0x405480bc5f7200d 0x40661ac8920a02b)) (q (w 0x4076537901b8e36 0x1cac45e8a59131a 0x4086537898ca03f 0x24da811c1530055) (w 0x4a452b502584ea 0x21c5ae50278262 0x409c80a803a96bb 0x3fc280ac1751f82))) (q (q (w 0x1cac4c588bf14e6 0x40a61598fcc9fe3 0x3f5a815c363180d 0x40547e08175204e) (w 0x40b61b189369faf 0x22f452c902f8e36 0x263c819c72b2063 0x190c81ac98d14de)) (q (w 0x3f5c7e6861f2012 0xacc1dd83ab070a 0x3eac19987230a5e 0x3f04813803b0782) (w 0xec80b901502ea 0x5d60ba8fc1204e 0x3f06238840d0869 0x10e27ebc4c90dcd))))) (q (q (q (q (w 0x2252804c47d0992 0x225621a84390012 0x1b9a80aca6f0e35 0x26a280bc25d2012) (w 0x16c47e34fdb9fb6 0x3420986faa06f 0x40dc1c29034a073 0x40ee1bf89ff0b06)) (q (w 0xe1430f8ff1131d 0x1448014ff18762 0x225431f8ff0a007 0xe1430f8fe3006a) (w 0x3fc431d900c9fe3 0x405c81b903b0762 0x22542c183850c3e 0xdfc0ba89ff0b12))) (q (q (w 0x177a7f8c71d006a 0x110c7bc43e387c6 0x405e4ff8582a01b 0xdfc01d90378b72) (w 0x40f61bf8a00a077 0x3f4c81fc6472009 0xec4ff85830b5e 0x187c81d903d112a)) (q (w 0x3fc41bf9001070a 0x29cc4484ff182ea 0x263c3958891917e 0x244c172893ea077) (w 0xcf481c503d9366 0x5d44ff858901da 0x3fc67f8904186fe 0x32821c1a10221)))) (q (q (q (w 0x27fc2c4904581da 0x37d631e8df4a08f 0x160c262840f2025 0x3eac09490030a5e) (w 0x132428950139fe2 0x29bc7d2504988fa 0x33c5c48921131a 0x26145ae88d69f4b)) (q (w 0x26244a5890b130e 0xf143738fa496bb 0x412401d838504ba 0x4a480985b90b62) (w 0x1b9a7d2cff11f56 0x3fcc4c75013a092 0x1bfc45088652097 0x15404a504d9316))) (q (q (w 0x41462068454a09f 0xe4829cb830b05 0x1b9a82acff10a5e 0x400c6be50578b9a) (w 0xe42e190571f56 0x3e941e5825d20aa 0x414282ccff1204e 0x416481a505b88e2)) (q (w 0x160a81acfa5070a 0x28e47ea50599b16 0x190c31a8ff89fab 0x187c7ea84811fa6) (w 0x3f5681a8fa5070a 0x327fcc2eb1215 0x170c82a505d809e 0x409c7ea83cf0072))))))) (q (q (q (q (q (q (w 0xea7eacfa51fe2 0x397482c50558a12 0x3c247f88fd50a5e 0x40d47f890270762) (w 0x416c30e4fd59faa 0x417e1758916a06b 0x132473e90351ff5 0x98c12e86e708fa)) (q (w 0x187c7ea83cf0072 0x3e947f89027070a 0x3fee31e8dae9fab 0x3e947ea901f131d) (w 0x327d2c71d070a 0x14bc81c4fd5881e 0x5d47d580ed067a 0xf227d2cff11f4a))) (q (q (w 0xd3c6f14ff18072 0xa7c1a7832ca03f 0x24e4772893ca06b 0x19e44d35039925e) (w 0x91401546799342 0xcb2830c07106fa 0x23ba831c929053e 0x25e44bd89092086)) (q (w 0x1aac493506592fa 0xc447c50679246 0x13a2834c9291356 0x19e445445198a32) (w 0x1cac33cc92d135a 0x226c44c8a59148a 0x39fe29b8e7ea0d7 0x160a836c03b09ca)))) (q (q (q (w 0x38b27eaca111faa 0x313c7994b2b9656 0x3cce0148f32989f 0x27fc2c18c3d1d02) (w 0xdfc8008c4f0076 0x242c6a989889d03 0x1bfc490898d126e 0x644323898b0612)) (q (w 0xedc38e86e720c2 0x9841c2861f078a 0x354e2978f5904ba 0xb7483081e9064d) (w 0x97413082630762 0xbdc46b5061809e 0x29cc380906f9216 0x41c445f8fcaa0e3))) (q (q (w 0xe1430f90611316 0x418629785490e3a 0x64412283e3116d 0x354c2e190610c8e) (w 0x400c0388a570056 0x120423e8f590a92 0x362437b84a7001a 0x9748038c4f137a)) (q (w 0x409c297803904c2 0xf8e0ba8fa51d02 0x16146c590031ffd 0x10ca627c52f0b06) (w 0x19b26a9cd891e66 0x162407780271cfa 0x409c2978d3d1b16 0x36260ba8fa51d02))))) (q (q (q (q (w 0x36fc8018fff1aa5 0x14bc6c480090076 0x5d47d28e81204e 0x14dc2c243e387c6) (w 0x326a9c129001a 0xcfc2c44d89937a 0x3a0633686710dea 0x1c02799d04107c5)) (q (w 0x28440064fff85e2 0x5d4830ce972083 0x170a838c3e31f4a 0x3d642a48071116e) (w 0x3a046c5848108fa 0xe41d583c11b12 0x14bc1f18fa502ea 0x36268388f33204e))) (q (q (w 0x5d469e8d8b1d01 0x41c46c4906d1f4a 0x5d6799902707c6 0xf8e2ee83e70e1d) (w 0x34f62f0861d1fc9 0x265c4d2885911f5 0x362649589151282 0x32740c1b70c39)) (q (w 0x276447d4f3380be 0x24ac48a89971352 0x36261a78d8893b3 0x4a400682b100bd) (w 0xf9c2ee4fa5825a 0x25246c2897887cf 0x265c77289a4a04f 0x232a838c99f12aa)))) (q (q (q (w 0x1b344b45073810e 0x35bc4715075923a 0x17dc799507791fa 0xacc0c850798dee) (w 0x41f63228432a0f7 0x380a83fc4e10e65 0x912701c3bb055a 0x10ca840c26104ba)) (q (w 0x30c44c250838c82 0x22cc43789871312 0x16bc274486f9fca 0x264c35a899a9167) (w 0x1aac35289909863 0xe1c49b4c319862 0x421e490890b210b 0xb82844c1750e69))) (q (q (w 0xdc5c1508b90b6 0x2762846c583189e 0x24544a082f5070e 0x276649589a911f6) (w 0x24ea847c2890dcd 0x3fca848c925071a 0x424e37f88a110ca 0x2eb262acc551241)) (q (w 0x42563f3890b06b2 0x4014240847d0ba9 0x425e84490590c8a 0x4266485839d1241) (w 0x426e495839d1229 0x1c9a84ed0992075 0x2264522909f9fde 0x262c851c6ff2143)))))) (q (q (q (q (q (w 0x291484c872aa14b 0x315439550a79132 0x42ae44c8a452153 0x42be4c590ad8dfe) (w 0x263c80286392149 0x191480250a58c3e 0x429684490a4a163 0xec859c1bf05c1)) (q (w 0x42d62c48efd16ca 0x3bf45b28f9f0075 0x16cc85a864f0b12 0x427285ac5af1706) (w 0x1bfa84ec98b18a6 0x429e4c7898b214e 0x187c2198027216a 0x422484b90a502ea))) (q (q (w 0x42de62a903aa16b 0x42da85cc2890075 0x263c01d908f18b2 0x19144c585b30b5e) (w 0x425c85290b508fa 0xb8284bd0890c3e 0x154a852c6fb0c1e 0x4ac80150b5888e)) (q (w 0x42f65d6890aa177 0x401285fc39d1209 0x161c077811f0bae 0x340dc803aa183) (w 0x42e437350c385b2 0x16bc86182e3216e 0x42de4c790050b66 0x42dc4c790991fc5)))) (q (q (q (w 0x18dc32280272182 0x10d4804837f0902 0x1be42978537086e 0x5d430f9089212e) (w 0x1c419390c29fc7 0x9c21b854900e6 0x42de103803aa12f 0x1524860c0710019)) (q (w 0x32862c027086e 0x82c00650c780a6 0x16144d780510417 0x19c464582e0a193) (w 0x16240958b651dfa 0xdfc01380290b06 0x2ca432750cb886e 0x42ec2c44b299b16))) (q (q (w 0x82c01550cd8b06 0x4346860802aa19f 0x42de3378211216e 0xa0c05880bb18e1) (w 0xac12285df116e 0x17dc33590970322 0x313c2e190b706fa 0x4334256843108fa)) (q (w 0x216c0ba90cb0a92 0x2ca424090890c6e 0x16cc80240b19fc6 0x15240589097a192) (w 0x12040ba90cb0862 0x2c68448fe31652 0x22f441090951fa1 0x263c5c48c29117e))))) (q (q (q (q (w 0x162433680cf0bc2 0x99284ac9d906fe 0xec0e2802b0506 0x42dc2fb866b218a) (w 0x10c42a490cd095a 0x2c42408175212a 0x3f8c59486372112 0x10dc01482988163)) (q (w 0x425c2a44299806a 0x120484482990862 0x2c47f18b2908fa 0xb647d4800c8163) (w 0x3a4867429985c2 0x415c80940e981be 0x85c2a48039050e 0x433461780070ce2))) (q (q (w 0x131421a90590b12 0x41f432280270052 0x85a058cfe30162 0x19b433885f7211e) (w 0x3ea621b837f0052 0x404e2fb82110cdd 0x170c66986cf2045 0x313c2a490cd095a)) (q (w 0x2c48448fa90862 0x3f8c594847d0902 0x3ea61ac832e9653 0x1543368e87214d) (w 0x131482c8589185e 0x2ca483e8645004e 0x42247f181750c3e 0x5346694b298162)))) (q (q (q (w 0x41f424090051d0f 0x2ca469b84a71b16 0x2c605890891fc6 0x1bd4297837f0cd9) (w 0x2c67f180b11653 0x408e48c839311fd 0x2c67f18ebd0161 0x3f8e81d9099131d)) (q (w 0x1c9a784c5b31e11 0x42744c743318662 0x34dc77e8b65214a 0x10dc1bf80270b12) (w 0x152282bc64b0c3e 0x41f68468fab2176 0x1944240908920ae 0xcc282bc0b102ea))) (q (q (w 0x30ba198c98f1862 0x18fc2c1858900ba 0x10dc21a837f004e 0x1bfc84c906aa12b) (w 0x42944c7861f1316 0x19240138efd16ca 0x41f409584810866 0x1cd484a908d1f56)) (q (w 0x415e058817520ae 0x413a835c1b50c39 0x6cc16c82e10626 0x296480d898ca09f) (w 0x423681086ff1136 0x3bc08f85d71f8d 0x310c4ff50958b0e 0x3f1c2d985af0076)))))))))) (q (q (q (q (q (w 0x14dc297864b212a 0x175c08f80eea12b 0x16c419850978b0e 0x425431f8fc7212e) (w 0xdfc7e080270902 0x14dc21b84352012 0x2c430f90570a5e 0x5d439a9004a0af)) (q (w 0x17bc6c5866ca12b 0x43242a450978c7e 0x429e3558b5aa14b 0x3be421884812149) (w 0x415c84a90970c92 0x1ee44704ef98162 0x404c00650a592ce 0x242c17582baa16f))) (q (q (w 0x19c401c8216a177 0x30bc00385c3218b 0x9c01485891a6e 0x263a864c43706fe) (w 0x226452290cb8e4e 0x248c559890ca1a7 0x24445598926a1ab 0x29144c790d50d56)) (q (w 0x1522869c89921a6 0x170c25690d5a19a 0x120477c90892192 0x415c84a90970c92) (w 0x42a44c750d78162 0x436637f8899148a 0x17dc337817d0df5 0x1c483c866e82fb)))) (q (q (q (w 0x41e601a802b042e 0x8d411883f921b1 0x434a11ac98b0cde 0x8d437b86ff153a) (w 0x4ac0be800d20f2 0x10c486b812f024a 0x3be4844898b2192 0x187c84a90970c92)) (q (w 0x5f682b80b102ea 0xdfc2eb811f189d 0x160c2c2848108fa 0x242a11ac5b120b2) (w 0x263c4e6c921139a 0x160c627837e953b 0x41e612f861c9df3 0x416c01d85ef0cde))) (q (q (w 0x415c0be8ef90b5e 0x19bc10390d0a0b7 0x152433684a72026 0x4256336837f0076) (w 0x413c84bd0d30dfd 0x425a864c37f0b12 0xac13f82650366 0x152486680710cd6)) (q (w 0x17dc00690c90862 0xec24090950dee 0x416c324864b1316 0x5d430f8ef90b5e) (w 0x2c482b817d046a 0x120423e8a5a8163 0x2c42d990590b0a 0x1c7482b8b2902fa))))) (q (q (q (q (w 0x5f624a87008163 0x8d601d8c430019 0x23c224ac2a5107d 0x2ca63698a5ba04a) (w 0xfd41fc83191775 0x24fc5b489129777 0x24a447c89951346 0x3be60348ab091f3)) (q (w 0xb82720c10b1c81 0x2432812c6f90372 0x24326c2c9031b0a 0x3cb282bc90315ba) (w 0xc8c062505b8886 0x1dbe082876ea12b 0x240c48484f91b09 0x425e1b189189b0b))) (q (q (w 0xcbc19682510405 0x23ac6588930a193 0x89c36850d391a2 0x3a4c49a42278dae) (w 0x32749c8ef12fa 0x2362812c03b204a 0x46406c50d79636 0x16e45c150d98656)) (q (w 0x2d9286dc5850b12 0x33dc49e50dd820a 0xa06140824499ef 0xfe286fc4ad0cd9) (w 0x176a0f6c3f703da 0x43862d98587023e 0x161a871c51d12d1 0x24e2872c12f024e)))) (q (q (w 0x24b2873c923071a 0x1bfc8344af395e6 0x15602a800ca1d3 0x249a875c6cd1249) (w 0x14dc81250ed8d9a 0x28fe51f8cdaa1df 0x1cac84886b521cd 0x25ec2cf896099b7)) (q (w 0x167c4bc499f933e 0x267c35a899712be 0x267e44c8a450e4e 0x259435a85e31d05) (w 0x3fa437f899d12a6 0x2cc170499f933e 0xb385b2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(10,213310087823369),(17,224855228514332),(23,139653010489403),(24,131949918642217),(25,222656339492894),(34,1270064574820999191),(38,129660319644891343849947155),(42,106663500800151),(43,15167840403),(46,128658296758419),(65,93696436745360302324047897),(84,10330428913095199105044),(86,2804103279580172009500),(87,9372062951975256809513),(88,74962108728768922662748346),(89,7010587004609114611861),(90,959382182505422999),(115,873801142920011931),(116,71335294313378246397517979),(136,13208377722364784074790),(139,23576414872910430543773720),(142,15347970310097510547478),(144,554662426678488025538321612936),(172,1008928922883293336),(181,1387141674337361955),(184,11476992165),(186,1062977619862528191),(190,4464580473188065361940),(199,9298240006267967471818),(205,13208364209916566904867),(213,1039908020416364322709259640882),(225,569509848947590641309227212954),(228,14130777986338031853609),(231,111225344864161880439332901),(232,51177002030722406960059082515440435221),(233,732894659248564768110910160932),(234,50516667710399487297460785818942865416),(241,74962256293718161576476857),(245,101716705083529),(246,8597052037542956048544),(261,1062978717696237714),(264,1058459173606678686),(274,11806208975238511042597),(275,13577312605488242360365),(276,11806407135271785529389),(278,463924643192447026),(279,1315105519970877477),(281,96717644530287597978984473),(282,8523323612441722732690),(292,11806208974138999431207),(293,8194885795352738790836591013462048),(295,12654718649889257062408),(298,11437481256048577101871),(309,3542180232303286255643),(312,27506198639987111292534802),(316,117580653994370105849659417),(320,71333744647248522018898084),(332,5030517960476306921192388813963426),(357,886398317425758355710418542615),(361,11437553315291882373142),(374,19647258443769187041361961),(388,864791194214801465),(408,9372063014109140795496),(426,29017208394613598349262876),(427,169328750559261),(434,96718677764131257546375213),(439,112163139592379),(446,138551351550138),(447,14228742341),(456,170428664832031),(460,1765453939111059511),(473,113262651236535),(497,75263934305761713915961535),(499,68010268680583499793031353),(511,12175729348854992699467),(513,12175256455500821782597),(514,572019280586596425),(516,3542180232303286255644),(525,8634076146023695745178),(530,1067458677488173212),(532,3099395315892465532956),(544,99135754595091017147949064),(559,1342130966160039973),(560,25692367161692398880497686),(569,8707786551778684231817),(581,70125667485961969869537416),(586,1878054926186668087),(589,120410819035284),(619,3763473600595984924690),(621,15938482319629830668358),(634,111225344864161332294426697),(635,34155733437280435375947804),(641,8707876626520279171268),(651,131956429430987),(652,594278926894167677199013445830),(656,216059739791394),(657,96718677692073663307112473),(661,218259165700130),(662,70125372288515545213763736),(668,119860996235427),(680,11437355163505415086118),(734,139653010940122),(736,1144037465621381295),(738,1387141674337247251),(758,1342132618984276011),(766,12544330952411215003673),(768,38388006922708095492087847),(774,13208440772759499882534),(779,6937351677399449172015249145348118),(813,1139531116543746234),(828,114857324944418279247003774),(834,208915598811181),(844,138554573168874),(845,8670987632625430446250),(865,9187518980837935972488),(866,38085258972482823352860702),(870,131952670662715),(871,1085497266528592045),(885,8892393607402762928297),(889,237501088940082),(906,1121523865061171353),(918,1720444884026400827),(926,2435168398105980977170),(927,213859441066002),(928,216058464321554),(929,22971951976621062603735068),(930,218257487577106),(931,220456510832658),(932,222655534088210),(933,220457182003228),(934,224855362748446),(935,34156102471260893316792361),(936,3088737),(937,3481897),(938,3514709),(939,3547457),(940,25300713542),(941,1720444884228071486),(943,3252489),(944,213310356422684),(945,940872817863847750216039383070),(946,217708402933788),(947,220457316237342),(948,222656205258780),(949,11437233557518980341782),(950,213860246470686),(951,869299194036461723),(952,217708537167902),(953,14905446649199556313122),(954,8301890620456887042072),(955,225324432140012057319794999319),(956,15053020601789232726050),(958,3219733),(959,3252501),(961,3186967),(963,3252503),(965,2547993),(966,14228103265),(967,3449113),(968,3514649),(969,1085491219751608480),(970,3186971),(971,3219739),(974,233103042428978),(980,3219749),(981,3252517),(984,3252519),(986,123159933780093),(987,3449129),(988,186922681532441),(989,3186987),(990,229254751731747),(992,27771832019767212778682738855730255026156363653128),(994,227055728476210),(995,1711436585461309485),(999,8560329705973458780318),(1000,3449141),(1001,1121520016569147575),(1003,3547445),(1004,136905372786872),(1006,3449143),(1009,3547447),(1010,3383611),(1011,3416379),(1013,12618824985600273399832),(1014,3121467),(1016,23576414949485369715179550),(1018,131954281685163),(1024,8634112169872106864802),(1025,3416411),(1027,3252549),(1030,3252551),(1034,3449161),(1035,3481929),(1036,3514697),(1037,405366852450582597),(1038,3219787),(1040,231453774987314),(1041,235302065684530),(1045,3137877),(1046,3416405),(1047,626472924366124013823376957592),(1048,3136252770294392307737),(1049,828762948695810071),(1051,37056611910404247012571990770710708360),(1053,3514711),(1055,229254751731762),(1056,1008921229322182856),(1057,3219805),(1060,1139516821147672730),(1061,2892119),(1064,3514721),(1065,3219821),(1067,11474167581912007639088),(1068,34155954726159423440871465),(1069,13020618931),(1070,129207784521901),(1071,13245271212161739063376),(1073,3449191),(1074,3481959),(1076,13245014476742516326422),(1077,3121515),(1078,3416427),(1079,14057499976735543623754),(1080,71032730817084561135534275),(1083,1121523314298650777),(1084,33854018603831621241389086),(1085,1396146674501730326),(1086,108211478923908868997718038),(1089,3023201),(1090,193141618117389432094084808732),(1093,8670956121723435049160),(1094,1751943139087884311),(1095,136901613240344),(1096,210573120569400),(1097,69293271150481107401839129666739650598),(1098,7822320315492702863515),(1099,74962256293718162717081766),(1102,441397847418920985),(1103,9298240006267094999235),(1107,1062978719843754157),(1108,208915598770235),(1110,207266331328572),(1111,14630756449),(1113,8302021235850794844358),(1115,8302007725050905723032),(1116,3137905),(1117,15034171517),(1148,5030631862444790263005949436338296),(1231,5111781309110353454103648590094440),(1239,112161730027669),(1240,136355549855849),(1241,105565331071033),(1242,206716307120231),(1243,8523301092793580413097),(1244,1693419987928932408),(1245,65288746528717261354745992),(1246,129758144274627),(1247,4464580494080531169330),(1248,4612172440176251256852),(1249,215509513912350),(1250,2877989338365145890834),(1251,31132717844420014532444178),(1252,68312389428000567644946627),(1253,208915598770241),(1254,1720477324451766382),(1255,1148547112294301903),(1256,139104127639708),(1257,27649843304),(1258,544997684500291657),(1259,3383607),(1260,623996741687014832859635843196),(1261,158883859677202),(1262,8670969634171383144620),(1263,25692477869171840758489106),(1264,129207851565202),(1265,1062978719374139562),(1266,25233924121),(1267,1751946988720766997),(1268,1387163115082678308),(1269,216059135492124),(1270,2878034374362090684444),(1271,8670969634171584471212),(1272,9335119983616034562203),(1273,37783101322573159686701104),(1274,106665178718370),(1275,13020651699),(1276,139101912670395),(1277,1139541013624758459),(1278,120410684539026),(1279,14698569890),(1280,120410080559258),(1281,129208120131762),(1282,18740564065547416412299284),(1283,1148540515224240286),(1284,140202699612334),(1285,1008916274606768199),(1286,93695551328666912121307177),(1287,11437260579666835947545),(1288,122060489056403),(1289,2941239),(1290,3800380596242677555223),(1291,4686036004053637849110),(1292,140201558532283),(1293,986401580642582683),(1294,999919526484598963),(1295,16980222155),(1296,1067473522304589978),(1297,130305752391836),(1298,1058452577610719378),(1299,8670956114574864375954),(1300,1121523314097201315),(1301,129206173786275),(1302,14130498728526183063577),(1303,3383655),(1304,1387177408666730532),(1305,188023401308239),(1306,38387453335714659312222246),(1307,572013783028457542),(1308,136903694753975),(1309,986394981894971547),(1310,136904768495799),(1311,113945095781774238230585369),(1312,3088753),(1313,4464607518978239905862),(1314,3383679),(1315,3137913),(1316,111225640025578958186094633),(1317,3481969),(1318,25703686200),(1319,139101912703165),(1320,27918278712),(1321,64383048409762013009870898),(1322,75264524646595421894131848),(1323,122060489269402),(1324,3416445),(1325,105564391481393),(1326,136904768495785),(1327,136904701386921),(1328,169881123831858),(1329,1085497267669557424),(1330,869297544769233046),(1331,8892199942722040438944),(1332,136903493353625),(1333,210015244656719),(1334,227057674633295),(1335,131957099831405),(1336,4464404833902378024992),(1337,3449209),(1338,2629943),(1339,972894631594926281),(1340,136905372664009),(1341,1720444884228038718),(1342,139104396091548),(1343,3416373),(1344,210015244394575),(1345,14094897809208430420000),(1346,19647332235249631397019684),(1347,136905372786904),(1348,113262516822174),(1349,23690469486),(1350,1044962122311065769),(1351,210015244574799),(1352,8080529691030267969683),(1353,508965588677836873),(1354,31133455777243253436629017),(1355,1585329197751541792),(1356,1414199006632304666),(1357,13208364209916567371849),(1358,1720514708115996782),(1359,3383639),(1360,3449175),(1361,69824491864126),(1362,572013783028408382),(1363,210015244263479),(1364,3137917),(1365,129208187412678),(1366,127558851780647),(1367,1720444884026400823),(1368,4464580486933705687060),(1369,210015244214327),(1370,11437733460926311882802),(1371,25703686248),(1372,206716306726967),(1373,1085495067505189033),(1374,25233924161),(1375,72846340961487381234966686),(1376,8892344075503443116185),(1377,140202632290487),(1378,1085495067438293168),(1379,1085495067438309552),(1380,84627500849882925092773908),(1381,10330505466592283009044),(1382,16980123805),(1383,16980517057),(1384,131954818482281),(1385,9408884439711967797417),(1386,1044962122311000227),(1387,70126220762173494508462216),(1388,70126220802705891154796680),(1389,11363577191111565131801),(1390,188023401234505),(1391,1040455772227027113),(1392,1387175210046152740),(1393,1441187618846335008),(1394,1387141124581466137),(1395,1396149973103861782),(1396,11437233557518980268057),(1397,11806208971939237896224),(1398,1540276157235519513),(1399,38387453349225458194333734),(1400,1139547609620979898),(1401,9371810782839703584831),(1402,11437274092114985500694),(1403,93694149362606511313272857),(1404,213860581916690),(1405,1693419987324444697),(1406,1053968765165568038),(1407,111225344855152483302449200),(1408,111225344864161882050404425),(1409,11437274092115052650518),(1410,13208440772759567261766),(1411,544968544019054612),(1412,12987016787980630630425),(1413,1044962120432017571),(1414,1040455772025577635),(1415,1585320400517324825),(1416,9187302805307043135638),(1417,8080624266071344644251),(1418,210015244656747),(1419,46733271162905),(1420,111225344864161882050142249),(1421,188021991727129),(1422,68312352435422232300568732),(1423,1693419985244192809),(1424,3088727),(1425,128658297348243),(1426,2810167),(1427,206716306726937),(1428,111228259710937055728861288),(1429,1616862092395864126),(1430,3137847),(1431,4685765759488022167590),(1432,108202919607636519910039593),(1433,11363577186163091603481),(1434,1085496717980836042),(1435,2089023),(1436,1387177409069375524),(1437,13208364211565901963337),(1438,34156102475776039628357682),(1439,38387564232380474274357321),(1440,188022595706905),(1441,767553957074780194301421215794),(1442,4685842325629489791001),(1443,36574175502958530512158776),(1444,572019281995907145),(1445,228706539601976),(1446,22952861778),(1447,572023680109363256),(1448,188023401308233),(1449,1044962122310951075),(1450,24093122670),(1451,8338874179505261658258),(1452,25301082222),(1453,69827109437544),(1454,8855491124150649929880),(1455,4058752127208774058054),(1456,4058752127208774058057),(1457,124258908389563),(1458,837767947586076827),(1459,71032767638504118662086810),(1460,37783101291024319775170601),(1461,23019380846),(1462,124258908332215),(1463,855786745819873430),(1464,111225344855152482161532969),(1465,13245041498890372005926),(1466,65288783480752204265234568),(1467,9408681751339450286230),(1468,1387141674538827812),(1469,23576045938027306682605586),(1470,53881573261362),(1471,1139543212782231701),(1472,8043757814362546061384),(1473,128656686538949),(1474,1017928977594400950),(1475,1148531167630712990),(1476,12483739699),(1477,17114292399),(1478,8560329694978141315230),(1479,11437274092114985426982),(1480,1067476271016558792),(1481,869295345343127705),(1482,112712828297402),(1483,188021991940175),(1484,12988048112295902568480),(1485,72846488539929276753395888),(1486,210015244181535),(1487,66527366291478),(1488,66525151559702),(1489,139103120875730),(1490,128657827389637),(1491,131957302050973),(1492,1040435979809480854),(1493,1720480622986649659),(1494,11585127268431583174682),(1495,8523251547150365376681),(1496,167680758104094),(1497,1085495068646252720),(1498,557140121141952939102823506070),(1499,119860995194963),(1500,67706967197416781753073816),(1501,67706967197418980776419483),(1502,8744801627218759721096),(1503,869299194036617277),(1504,8670825501939333480611),(1505,210015244607591),(1506,954846689523851287),(1507,9187383865151929393302),(1508,14130714927699797540912),(1509,855787295844130979),(1510,1400997),(1511,14228349077),(1512,1121523864054464665),(1513,136902687924377),(1514,188020179755033),(1515,1040426083265339557),(1516,16980123835),(1517,3121495),(1518,38486598271001),(1519,8228117156068496638111),(1520,132506722082992),(1521,72846488539943021856555169),(1522,1711436585461702716),(1523,950363987597811866),(1524,22951977030),(1525,7158192487895150117023),(1526,1387141674337452061),(1527,11363757330148186365977),(1528,207266465587307),(1529,812186592599899358982828531720),(1530,11363685274753574518829),(1531,1067481766225600674),(1532,9335110951675620638893),(1533,11363464596172407447597),(1534,132507057873052),(1535,1004406083547447455),(1536,69827109437496),(1537,65289410679062857581273236),(1538,28253823032),(1539,563016481123041336),(1540,170428463505433),(1541,1062978720179642575),(1542,1085495068512084144),(1543,65289410679062857581273238),(1544,1135019818925662364),(1545,11806353092076257116185),(1546,1040437629345521833),(1547,136347026006057),(1548,3800475159739217780754),(1549,129208120066218),(1550,127558852403363),(1551,127558852591811),(1552,122607761547410),(1553,65289853509026811628535944),(1554,122605748281490),(1555,129206912049330),(1556,1720480623255535743),(1557,127008828047506),(1558,15504007314),(1559,1004404981955256466),(1560,1080992568865448047),(1561,864791192536604731),(1562,126458804101314),(1563,7464520996143164419003312824131608),(1564,8338932739496235008195),(1565,1085494518957547718),(1566,8670987650768714547362),(1567,1085496717980811420),(1568,8892389113697800577180),(1569,127006881996963),(1570,89464975092337560468619289),(1571,188021186420761),(1572,8670987632625430446243),(1573,96718677547955176495046704),(1574,8560293671679284551816),(1575,70428120333326306072019102),(1576,11437260581316170539046),(1577,100066833408057),(1578,105565599555647),(1579,4259921471596003675859214136000913959345684504),(1580,105564391546937),(1581,240186059693386569398882811929),(1582,22951976982),(1583,14630527061),(1584,15034171477),(1585,15034171604),(1586,11275280441),(1587,7017939052736485233372188291481618),(1588,22971951954095916701679640),(1589,2072685),(1590,572011034249248818),(1591,4685914392569645031474),(1592,69520245219352135603650710),(1593,153387106943006),(1594,855786745484386458),(1595,16980467905),(1596,136904768413849),(1597,15033131093),(1598,136903694753945),(1599,229254751731771),(1600,2804229396314603143186),(1601,136904701575369),(1602,12618653910390977216537),(1603,111225861386504544165683241),(1604,136903493427353),(1605,102266125508775),(1606,27505866598602031528951835),(1607,136903694672025),(1608,136903493345433),(1609,7859159740101682217107),(1610,25233924137),(1611,1022421581367271574),(1612,38386272807148185243189276),(1613,27918327918),(1614,572015983461023794),(1615,11437553315291949621270),(1616,11806425149670295035945),(1617,15533770859210160791625),(1618,3137857),(1619,4685909879624370192409),(1620,572019281995931721),(1621,22951403539),(1622,8855491107651666583633),(1623,108203546810446375008264233),(1624,96718234970215894344867865),(1625,49187399129987718734583328971937882120),(1626,1387144422713827369),(1627,1387141124581597225),(1628,96718530190178667869995049),(1629,572019279445581865),(1630,572023680512360504),(1631,31132717844412317951049746),(1632,1878054926790713394),(1633,1878059874593038386),(1634,8744603470484557111450),(1635,109962438058089),(1636,4686017987456105144361),(1637,1143997876691984407),(1638,213860716535842),(1639,1387175209643384873),(1640,216060545114156),(1641,1085491219751575712),(1642,70126184012814281074090120),(1643,1787953244006555682),(1644,72846340934460285912662152),(1645,115461049885357062149365871),(1646,210022828949631),(1647,986403780672577693),(1648,139101442908347),(1649,11363577191111296696349),(1650,1387155418434175005),(1651,231453775011890),(1652,11806353092076055756831),(1653,22951927830),(1654,16980467868),(1655,13624737991),(1656,49186790657699912006230327920691535896),(1657,76473302712093132513468480),(1658,136904701452441),(1659,8855473088856519991360),(1660,2072637),(1661,128651384201327),(1662,131957099847791),(1663,3579051199152020357150),(1664,25301082174),(1665,188023938105423),(1666,197368914526258),(1667,15033409621),(1668,7748692595648568696181492071866393),(1669,12101532540046328537096),(1670,1765480878152605755),(1671,4132561623149539852316),(1672,16980156603),(1673,114859537981652103437107245),(1674,1139547609620979909),(1675,2804202359321729925138),(1676,6247170344760175767050931683950610),(1677,111613786210450),(1678,129758144512043),(1679,3579051192006268641305),(1680,1387139474307440660),(1681,16980222149),(1682,139103993036956),(1683,2629947),(1684,10403119253),(1685,127556637245542),(1686,188023132799043),(1687,10330856755609085313032),(1688,1040455772025577647),(1689,1058466322579734674),(1690,193520556679200),(1691,120410617757855),(1692,1022439721631121555),(1693,99135754459968184181399577),(1694,128656149364835),(1695,8560329705973458854034),(1696,129206710583459),(1697,129206710624419),(1698,1058461374173601938),(1699,93696436758871651297673241),(1700,1040456322787778709),(1701,1585329197751541789),(1702,11806353092076257107993),(1703,11806488217657465593881),(1704,6652887866916313291424590444331016),(1705,8191340763710882070687),(1706,124259512279187),(1707,13208891134371571752998),(1708,1053954476615459010),(1709,67405695063286846179213458),(1710,117112149917858),(1711,7139648368359023579593432790958105),(1712,11806780968128066576409),(1713,210015244263483),(1714,11806488226453558616105),(1715,12027736557651680100423),(1716,22951927878),(1717,126452360945775),(1718,131956831412335),(1719,11363577188362114899993),(1720,2810185),(1721,164382088986652),(1722,170980635459634),(1723,22951796803),(1724,22952861781),(1725,1896048432230318100),(1726,120411020501140),(1727,732891937652797083806635180040),(1728,22951829571),(1729,29319255323512129057988617),(1730,6653199870123044589747131191427126),(1731,3800349060048760324114),(1732,41875550215040179770996641312555933755),(1733,13624737989),(1734,1711436581904424997),(1735,213313645191212),(1736,111225344855152482161369129),(1737,14316384837784073674811),(1738,1860047126223708230),(1739,13209409048328719360073),(1740,1013431976446140569),(1741,1080967826297438376),(1742,12101532533449124552774),(1743,72544220132995625156960456),(1744,21542985790),(1745,12654934865557425012774),(1746,1878059875398467634),(1747,15827716289542089785363),(1748,1720444884227596335),(1749,1720444884227678255),(1750,136904298897592),(1751,1144046262452797640),(1752,210022425419889),(1753,83419239239165634297397269),(1754,31435871780657390866972694),(1755,25300738118),(1756,138554371817629),(1757,8052884166607562656712611015761954),(1758,1008928924963709084),(1759,120410819125402),(1760,8265127738905403334812),(1761,1121515067961442473),(1762,9187528014427953094850),(1763,9187519004479919243430),(1764,569519823655648741109179891848),(1765,13208377722364784074825),(1766,1400664568787034137),(1767,96718234826097957422948393),(1768,169881459400777),(1769,136903694557337),(1770,17114603727),(1771,1004406083547381919),(1772,93696436785893249061896230),(1773,1062978720179380399),(1774,115463853326510728799469615),(1775,563016481123033144),(1776,140202833830078),(1777,544982288182951961),(1778,210015244214303),(1779,9334921800491271078058),(1780,544989436686303282),(1781,140202833617055),(1782,188021991727135),(1783,15975132599651529965590),(1784,544992735221301270),(1785,1751970081485447198),(1786,616564568016525613482655465634),(1787,70126220951324128967983266),(1788,1121528812863561912),(1789,75264524651098472839561368),(1790,1121523315305283753),(1791,544992736429359177),(1792,188021991923785),(1793,579413671530262612657850040474),(1794,11806479192865823457328),(1795,9408897926320587399322),(1796,8670825501388973662362),(1797,127558852329571),(1798,96725429056287803458338861),(1799,911158025127196119508502192169),(1800,17114341559),(1801,855784546460942375),(1802,68009198652322638539915417),(1803,3121473),(1804,37783101322573159686742057),(1805,1080969476504428716),(1806,210015244001311),(1807,140202431078590),(1808,218259971137554),(1809,314460346836166942910618894364),(1810,17114292407),(1811,115464812557233350773448780),(1812,1085497268139466959),(1813,1085497268139327537),(1814,1720444883825385534),(1815,1085494518957400233),(1816,10403119255),(1817,1121528812863496361),(1818,136904701649097),(1819,136904768757961),(1820,136905372737737),(1821,7121298996997744017558),(1822,1720444884026400799),(1823,129208120033446),(1824,869299193499590805),(1825,851282594758877330),(1826,544992736093814834),(1827,8006846305221964112018),(1828,130305551278274),(1829,34155032438498081972142108),(1830,616564567499791583493427069064),(1831,77076031587437219002122386),(1832,103914050592914),(1833,1396151622773956646),(1834,122609707712663),(1835,17114341551),(1836,140202632290463),(1837,1044962122311000233),(1838,1085491220154327241),(1839,16980517051),(1840,4706073690776835459157389982630040),(1841,8080543201827942015124),(1842,945889565199456730109268525122),(1843,1062978718233223331),(1844,11843088951487737774122),(1845,136904768413865),(1846,136905372393641),(1847,1085497268139204777),(1848,227057674887247),(1849,57430913249739798144680103),(1850,572011034853228594),(1851,15347970323293260890137),(1852,29621708125840470060711961),(1853,130307363242181),(1854,124808261599429),(1855,120410080764051),(1856,1040455772025577641),(1858,74961665934850261261656211),(1859,8892344072204908503199),(1860,1878069767848624157),(1861,8080520683831013228691),(1862,792358093870198121375482757176),(1863,1040455773703495846),(1864,126459072594119),(1865,6490965352094321722996128225886240),(1866,206716307120201),(1867,129207516225731),(1868,11437553318590417354777),(1869,1711436585125814331),(1870,8523265061247782371497),(1871,188021991530521),(1872,11363577188362517512217),(1873,1720444884227645487),(1874,4686035991409254129689),(1875,124259512377522),(1876,42206883551859567470766568871793246362),(1877,7969714099905478328343),(1878,1121523865061089433),(1879,188021991792671),(1880,1720563082667376671),(1881,3542180232303286255637),(1882,11806208975238779568157),(1883,115465993148854618477428783),(1884,230905965191223),(1885,188574767521847),(1886,16980517099),(1887,68310876623829394643009699),(1888,11806407135271382786080),(1889,107212853936277),(1890,9187437921541328904338),(1891,972894631192232084),(1892,113263121064099),(1893,17114341563),(1894,7010591510958326489251),(1895,1062978719843836067),(1896,959382182840967316),(1897,15348010855689907126297),(1898,819753550150434983),(1899,11363577188362450518041),(1900,4612172439626495442964),(1901,878304192523108507),(1902,89620667891861),(1903,616564566319127896384810942600),(1904,10182981059095797366805),(1905,8560262141533687939208),(1906,1612350796187099209),(1907,123156577640507),(1908,72845197051658138817970329),(1909,70125113957525223174865049),(1910,1080988168939872365),(1911,17114259631),(1912,31133455799755205266300978),(1913,41376886793488085464959554867162308762),(1914,1135012671898615957),(1915,7010591510958326538409),(1916,4464580486933705687065),(1917,7010609527555859275939),(1918,102265051635863),(1919,100066832949305),(1920,1121528813467713737),(1921,8670956116225205797063),(1922,1058466322580046023),(1923,572025879401078843),(1924,123710025195694),(1925,1004412131129745566),(1926,228706942304318),(1927,4685968444562810060850),(1928,1044962122311065775),(1929,4686036005156035239995),(1930,864788446912536744),(1931,123159329726664),(1932,75263602169766953224446100),(1933,1040444774828761246),(1934,140201558548671),(1935,111225344864161882050404431),(1936,8892393620597372346543),(1937,106665178718354),(1938,1121523315976249510),(1939,71032693923596414051778719),(1940,7637866384454172639403),(1941,119860459299015),(1942,108202661326181395658629161),(1943,210015244656743),(1944,197370860937319),(1945,63475763668198435427893396),(1946,631422266524097381372827893916),(1947,6287846589754242737875686919692338),(1948,76473229060259465408258235),(1949,1139539913508995228),(1950,37783396483965495401709623),(1951,17114579007),(1952,1445724207110955067),(1953,9372026958915654115383),(1954,1067477920552427668),(1955,1148540515224502446),(1956,1387144423384752147),(1957,12684927138),(1958,36574175471427834085908539),(1959,1044962121036144806),(1960,1085494517682479270),(1961,986400481130938523),(1962,71032472495102539003814066),(1963,126455112474729),(1964,959382182840967315),(1965,7010609527555859259555),(1966,72544220096955831746379939),(1967,36574175489444981374459963),(1968,17114603713),(1969,65289669010057028514939032),(1970,140202632208559),(1971,136905372639433),(1972,1121513418693992617),(1973,120410684801186),(1974,1042376645943762611114231652402),(1975,1039937643268399968776733835320),(1976,28186763326),(1977,8523224525002509721750),(1978,17114341535),(1979,869297544701878422),(1980,53881774587954),(1981,8560095491302897246344),(1982,8892393620597372215465),(1983,140202632241335),(1984,5030592242923662081461603888447636),(1985,1013427028240834708),(1986,114912388505794),(1987,309519166034519324153791086633),(1988,1062978719844098243),(1989,161083554103324),(1990,8892375593003649450152),(1991,1085497266528575663),(1992,72543851184601702682132640),(1993,7121289991998452154522),(1994,8523265057399156056214),(1995,113262516986039),(1996,11806479192865823457312),(1997,7010591510958125162646),(1998,1148531167496429742),(1999,7010587004609718722710),(2000,1693479915003781176),(2001,14056698240332883968026),(2002,63475763726756775992746132),(2003,579423343010606505986220114079),(2004,11585118260681968533530),(2005,1053962723623739546),(2006,72846303896839356083912840),(2007,1013428677173092512),(2008,108202808927172077652664361),(2009,855786744947359891),(2010,138552223965370),(2011,12215083159),(2012,9371810785588482990238),(2013,842270998262964375),(2014,3542180232303621799964),(2015,1139522868595876012),(2016,128107333345477),(2017,1080990367828803655),(2018,15034122365),(2019,16913268948),(2020,17114554575),(2021,25637666878),(2022,127007687327907),(2023,69827109388350),(2024,116560715472954),(2025,139654620577854),(2026,8191340772507377950882),(2027,1085497266327298224),(2028,1053968770869780564),(2029,1135043460573331576),(2030,1144052858851328126),(2031,131955623329875),(2032,70730646769477212795895870),(2033,9372062984418836152376),(2034,15705358435),(2035,1144042963648446502),(2037,1693459024282853480),(2038,13208440772759567261769),(2039,128658296529007),(2040,7637816842660053696670),(2041,13208922725546103660648),(2042,15533212478833507164264),(2043,14131259929231581241448),(2044,12214804537),(2045,76775977105070229017919657),(2046,1040455772831006883),(2047,1693419987324641335),(2048,120410080796831),(2049,102265185853589),(2050,139653010636968),(2051,1062978719843868847),(2052,128107333427397),(2053,1148531167496462510),(2054,463924643393773618),(2055,68311208692247067823997091),(2056,8338788611661627687075),(2057,1062978718501462174),(2058,1711499815500619836),(2059,122060489179298),(2060,12483272765),(2061,208919692550252),(2062,1711499815501119613),(2063,4464494907544125718553),(2064,138554573144173),(2065,7084387493899240202298),(2066,522472963416333114554352582802),(2067,812158187270879423639772069956),(2068,127007687401635),(2069,563016481123082296),(2070,12885925949),(2071,208920095203436),(2072,210569362645100),(2073,864760955832991806),(2074,1414166021283471386),(2075,1148538315395907746),(2076,108207716328602570064748608),(2077,1144050651773780024),(2078,136352328237113),(2079,9372067513859806142650),(2080,999919526820143266),(2081,108203030301612311140818985),(2082,986394983572717723),(2083,986399382089195682),(2084,1049461872507076805),(2085,13209012799739688190056),(2086,9372063010810337230952),(2087,57430728741762815776506011),(2088,113263121064133),(2089,8634076146023964197061),(2090,1085491219281592478),(2091,12618608884295005782070),(2092,999919527893991621),(2093,13208332681418627276841),(2094,106663500767381),(2095,1144014369366941753),(2096,1058467972921122978),(2097,94909827262544455701856282),(2098,7261696920056801952941164018335840),(2099,8855473085557985108026),(2100,9372063014105919062136),(2101,1040455772025512105),(2102,8228234248008869593235),(2103,100065759666233),(2104,108208159095515029616263292),(2105,837753097467387927),(2106,9372026969915737309268),(2107,762647837188130403475161317426),(2108,1040455772025512107),(2109,102816351060133),(2110,579426366395197319718595240122),(2111,17114472655),(2112,8707723493685574607012),(2113,9187564044324349452482),(2114,105557344608311),(2115,105565600006207),(2116,1148547662989713605),(2117,873802793596797078),(2118,9298240005715526623336),(2119,1085497266528592047),(2120,8633941019887630368831),(2121,8634112164370051965032),(2122,5030513005693023470298936527454344),(2123,864793391425626170),(2124,102266796236863),(2125,9297996782744386895935),(2126,76775939968359110055813224),(2127,210022426263679),(2128,207273647194239),(2129,1053968765165707368),(2130,12544920993787026571332),(2131,572023680713687143),(2132,210019607330943),(2133,207270828261503),(2134,864793391560335464),(2135,1116998273187438696),(2136,9372031485062787178682),(2137,8523251546600273993878),(2138,188023401234499),(2139,8707921661966058504338),(2140,1085480772847411358),(2141,11364014071061745647636),(2142,11585375003244795224090),(2143,7822239212209657339963),(2144,959373384130732181),(2145,510089936098419493731738828946),(2146,71335294259333950820679842),(2147,106664641708181),(2148,6369414459848786694579663816376346),(2149,25637666926),(2150,986403780672569493),(2151,8707921660866546860178),(2152,7859231816388424515733),(2153,6490896017779829669019916712968252),(2154,8080646798916378509498),(2155,12618608857901358006327),(2156,52177918696913520918137652931048202258),(2157,9408893440315293737114),(2158,851282596168188059),(2159,1062978719844098255),(2160,1013430326641901727),(2161,139652204838995),(2162,120410080534679),(2163,8486367067297953923135),(2164,113648399106789248341442664),(2165,8855491099959246184554),(2166,1080966176425631856),(2167,542281515644913593256714158230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2304538,get4 s2304538 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2304538 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfea741c5af0ba9 0x33dc39346df8dbe 0x6845c74cf79ac6 0x162469b8b64971f) (w 0x36244a04fe98df2 0x24dc5b4890a9b13 0xc5c45b4b6991e2 0x2e0c01b9002a1e3)) (q (w 0x43ce29790cd1f56 0x263c87ac6cd1241 0x191c320908921ef 0x43da87cc0b1086a) (w 0x43ee84480b10c8e 0x43ec87ecd8b2199 0x43e42af8d7d0a5e 0x190487e50fb8162))) (q (q (w 0x157c6be852f21f6 0xb6287dc0b121f2 0x40fc05850ff837e 0x435281fd0fb2112) (w 0x431402e50d58a5e 0x34dc61785c3000e 0xa429785830b12 0x40fc6c58433004e)) (q (w 0x40fe87d90f92112 0x2522e0c0390b81 0x18f480250c5a1ca 0x422405890fb207e) (w 0x40fe733800c8163 0xea87cc3071979 0x1a8c7c3500fa01e 0x403c0d6803a9f0f)))) (q (q (q (w 0x3ac2d98586a1f7 0x440e2be834aa203 0xec807825b0dcd 0x24dc7f790f8a20b) (w 0xea87cc98b11e2 0x5dc30e51079bb6 0x44262f980eb0696 0x24da885c5bb0e75)) (q (w 0x30b45b1510d8726 0x24dc1c98fe0a21f 0x8541a54fe19216 0x1be437a90faa223) (w 0x444e1b18be4a1f7 0x445649c83931219 0x3f1a7a1cf431221 0x442411a852f1d06))) (q (q (w 0x5d429b86f9001a 0x12047e090090162 0x442638e852f086a 0x20fc88bc29d1215) (w 0x446e380889b2233 0x83c0d681e704c9 0x4404459803b21f6 0x5d4325800d1f8e)) (q (w 0xdfc80485370162 0x79e884852f1f82 0x1be437a8e832209 0x40247b58fc72202) (w 0x19140ca848106fe 0x14bc21b8029086a 0x9920f3c0b103ce 0x1c740f341dd83ba))))) (q (q (q (q (w 0x3a0e31d843483cf 0x2f2c2be84e9201d 0x3dae37c86f5068a 0x28e445891171041) (w 0x43ee1a683830e36 0x43ec1a280eb1ed5 0x5d4810800d131a 0x14dc37c851b0162)) (q (w 0x9c7e0837f2012 0x191c0ca86410902 0x3f9421b8029086a 0x79e29781e71d06) (w 0x79a7b5cfe1131d 0x14dc1bf903f0e3a 0x8d20f3c0b10a5e 0x3c6c807503f8b72))) (q (q (w 0x44347e94f1b8be6 0x2f2c1b8898f1216 0x16bc7e3861d161a 0xacc78d4fd38be6) (w 0x40fc0068fd31e37 0x39fc69b8583032a 0xdfc7e080290c7e 0x5d430f8437086a)) (q (w 0x2f227e0c1e70162 0x443a5e4cb150d4a 0x2c47e08fab01da 0xda44f64fc183ce) (w 0x40fe15a86fa9fa7 0x17bc0f390fb801a 0xd2a882cfc10162 0x443e01d910981d6)))) (q (q (q (w 0x376c88282b3042a 0x2c40ba8fc11816 0x16142628f529817 0x267c7ee4f538b06) (w 0x2e94823499f8b5e 0x2c40f38fd51f83 0x263443790149fbb 0x22b4380486fa042)) (q (w 0x7bc1719021131a 0x120c30f86fb02f6 0x262c325818d0c92 0xd0c1a683730476) (w 0x120e1598f530412 0x263c456cc310e4d 0x44764558a45220b 0x10c488fc5af1f8d))) (q (q (w 0x83c015803b2243 0x40541a683430412 0x1c74159898d223a 0x162407286491a6e) (w 0x3f748448483174a 0x2c40f381751816 0xd0c11d86e68907 0x41647a9847d0412)) (q (w 0x3f7415981e702ea 0x1b9a324c4830162 0x10c47e3879307de 0x1624072836d0056) (w 0xfbe4c790f9174a 0x5fc80791210055 0xd0c5e581710412 0x193c240847d07de)))))) (q (q (q (q (q (w 0x3f7415981750c3e 0x39469b84831816 0x79c3248ba50b12 0x41320b8d0890162) (w 0x19148448c0b0c3e 0x1c8a0b8c48302e2 0x5c6058817119c2 0x83450889e10cdd)) (q (w 0x79c05883ef93ba 0x381c836448382e2 0x19262dd82b501da 0x44423c9c12f00bd) (w 0xce433949e18566 0x1e4c83646738b12 0x84c015810b001a 0x27844fa834b041a))) (q (q (w 0xd123c9c6730afe 0x2f024fac57f13ea 0x15fc5b34bc18566 0x302e8238b678dee) (w 0x3f76733857f13c1 0x5d4058848313ea 0x120c7ee904702e2 0x27d60ba80b102e2)) (q (w 0x302c33984c50f25 0x5d42418fdd13ea 0x5c60b881e70162 0x3f740f38b6721f5) (w 0x3f7482381750162 0x2c41f781750162 0x22fc84f43ef83ce 0x19ce4c784839fea)))) (q (q (q (w 0x1e4e30f86410c6a 0x18746d784311f8d 0xac01d84e70b5e 0xd0c104820f02fe) (w 0x1e4c7e082b31796 0x2e942c480e51a6e 0xacc77d803a93eb 0x34dc4fa85b9001a)) (q (w 0x3d6a4facba51cfe 0x27d47ea8f530566 0x79c05881750e46 0x5c24fac3ef02e2) (w 0x26323c9c3ef0f26 0x1c9c45e8a59202a 0x1e4c605c98f1862 0xcdc1a68fc11f9a))) (q (q (w 0x27d41f78ba50b12 0x23c23c9c0b103ce 0x1e4a598c90b1662 0x1c9a3c9c1750e6a) (w 0x3fca77dcc311fee 0x3d6e4c4898f1e62 0x21ba3c9c71d0f25 0x13147e683732106)) (q (w 0x3f547a98a1d0922 0x27d41a687930b06 0x5c40f380b107de 0x5c67eb802a8163) (w 0xcdc1a081dd048a 0x5c20f3c64f050e 0x2a9c4874171840a 0x1ad452283ef9276))))) (q (q (q (q (w 0x40ec65e8899222a 0x263c4c5903d0e02 0xa1c0d98264898b 0x1b9c264836e8f27) (w 0x5c41a18793098a 0x187c327828703ce 0x14d42c480e502ea 0x2c420784130cda)) (q (w 0x9141b790f883cf 0x6444c782050506 0x79c21586450056 0x2c30f85af0076) (w 0x34dc209866d01ca 0x2c420785350b12 0x131627086e683cf 0x1314217828d0055))) (q (q (w 0x187c32785c3133e 0x34dc209866d01ca 0x2c420785350b12 0x1b3c87c41e783ce) (w 0x10ac322802b131e 0x39430f81e708fa 0x14d42c484130cda 0x3a3a0f3c0b1081e)) (q (w 0x8c41a182ad1daa 0x912437c03b098a 0x104c437828302e2 0xec0e08e8e82e3) (w 0x96c30e486f8016 0x21bc4fac6e7133f 0x5c401584c916da 0x2c0c88413081a)))) (q (q (q (w 0x21be19b86fa82e3 0x104c31c817502e2 0x103c69b858901ca 0x5c60f380b10a6a) (w 0x79e01d82930989 0x77610281dd0489 0x26447a9c51d15b9 0x2a9c4854fc192c2)) (q (w 0x29147eec9371faf 0x187c198503b9132 0x2c420784130cda 0x814140433182e2) (w 0xfbc58a8f428503 0xdb4140504d8e56 0xa040f483f4a107 0xa2c5dd85af0076))) (q (q (w 0x41340db8e8e83d3 0x427e37f8899148a 0x6d4102827f04c9 0x263c4c5909f0076) (w 0x104c0ba861f03d2 0x10bc015842d0ca2 0x3a04826509f81ca 0x1c6c4c788ab148a)) (q (w 0x103484f834d06de 0x10bc4c690210826 0xd0a84fc42d0ca2 0x81487cc28120f6) (w 0x2e747e941e983d2 0x1c6c28e80ff14da 0x226c44c8a59148a 0x262c4c690210dfe))))))) (q (q (q (q (q (q (w 0x194460a898f1216 0x7a401584b50856 0xec123895d02ea 0x187c072909f223e) (w 0x7a6209853510de 0x2db4826903d1121 0x5c419881e9131e 0x14d42c48d370c3e)) (q (w 0x2c420784130cda 0x41ac3284171a112 0xcc67e0894e83d3 0x2db44c5903b0dfd) (w 0x1c8c1b8898f0a6a 0x2c40b884130c3e 0x1c9a0b8c1750e6a 0x2fc4875489199b6))) (q (q (w 0x3f8a66dd0e921da 0xa441f982e3061a 0xfe27e0c61f0c9e 0x40127e9c5af2172) (w 0x3f4c8588fc10c72 0x262c55b88909f83 0x42727e9c61f131e 0x3f8e2d7803b1a62)) (q (w 0x79c01c904913e9 0x3f4c31c898f1fc6 0x3f04012840d0c3e 0x247218c2f0202) (w 0x34dc209866d0b12 0x2c40b88535081e 0x336c4c741e782ea 0x404721861f03da)))) (q (q (q (w 0x263a0f6c009185e 0x79c0f6861f215e 0x104c3368d3702ea 0x103c29a858902e2) (w 0x421449041718162 0x241457488d083cf 0x5d439a817083db 0x2c420785350b06)) (q (w 0x1c9c35a83ee82e3 0x225644a858893eb 0x2ba62dc8b8b0075 0x34dc574861f0ce5) (w 0x103c209866d0a6a 0x5c431a86410162 0x3f063b78c2e99b7 0x3f4e86a87090b12))) (q (q (w 0x3f4c21c80271ab5 0x22fc4484d5b8c82 0x187c39a898f1fea 0x336c6ad86350c82) (w 0x103c0b884130cda 0x5d405880090a6a 0x356e14483f899b7 0x242af8ec50a91)) (q (w 0xa06140802a9d8b 0xd341404fd386de 0xa063268c0b0856 0x235c58a882b0f71) (w 0x5544c3895d1312 0x10ae21c84211f5e 0x10ac38485cf07ed 0xa0431d86fb066e))))) (q (q (q (q (w 0x3b14209800b0322 0x2efc6054281931e 0xa0431e831b050a 0x41ec4cf82448503) (w 0x81432686fb066e 0x7741a68c0a8857 0xac215863d04fe 0x104c206842d085e)) (q (w 0x261c889893683bb 0x29644c6842b9312 0x41344c7482b917a 0x2db4605c82b177f) (w 0x14d46f084131d8b 0x16240728cdb0502 0x19b40ba81711bc2 0x34dc2d7803b0826))) (q (q (w 0xa060588535081e 0x258c4888b1711b9 0x2db46fa8dae9fc7 0x2c0ba842d03ba) (w 0x104c3368171081a 0x14d42c480e519b6 0x26220eec0b1081e 0x7747e350498d4a)) (q (w 0x7760ba87350502 0xea140d0391275 0x3fec80250398b66 0x3f1c784842d1ff7) (w 0x157c83e506b9e12 0x3fee2168ffb0a6a 0x3f0408087090bbd 0xd444a4fc1985e)))) (q (q (q (w 0x263c41588ac912b 0x225431d85891f82 0x103c29a80092012 0xd42e18ffb20d6) (w 0x5c40ba906b0072 0x2c420784130cda 0x5d439a81dd19b6 0x1bec19b8e4282e3)) (q (w 0x5d639185891a6e 0x160a0eec55f0bb1 0x103c209817502e2 0x2c605880090a6a) (w 0x10e20b8c36f068d 0x142445941758c82 0x23ac0d089049057 0x336e00f9094912b))) (q (q (w 0x24fa619cc3315e5 0x3ac2c54fc186c6 0xe0a7fdc5350076 0x1b3c015506b847e) (w 0x4226254803aa10b 0x356a5afc6b516bd 0x1be41a54d5b8756 0x176c24285d8a12b)) (q (w 0x394251802a890b 0x427629a85850b06 0x286a745c2b51d15 0x286e159834b04ca) (w 0x427e19e84a90b15 0x32836d06d1421 0x3941c150af883e 0x3e4e1568f92a163)))))) (q (q (q (q (q (w 0xdb61b682370685 0x1c9c7a186ab2229 0x19a41a450e98e56 0x27742c386f921d7) (w 0x14d45128348a1f7 0x289673f85890df2 0xd24791ce8b1e45 0xdbc5128669095e)) (q (w 0x44461b78f92944b 0x11a423584b909fd 0x13fe0cf8d7e8973 0x35fe1ac829f0655) (w 0x12e63a688290971 0xb2e22182cb10f9 0x32302c5e50c09 0x169c3b0487d811e))) (q (q (w 0x16cc20d511d8b52 0x32b43685121806e 0x32f2368c99b12f6 0x261435a88f10602) (w 0x2e8a656c61f130e 0xa7441f51238a5e 0x47c0808156a24b 0x2b060aa8ac0a24f)) (q (w 0xe9a711c5a91c45 0xcc6c387f30556 0x46c0238553058e 0xb1e6758de90a3a) (w 0x1fce297855d0a89 0x3ad2894ce1d0b95 0xd9e452875706ce 0x3ad634684a7099d)))) (q (q (q (w 0x1212895c9e30019 0x1b3a242c02b02a6 0x44b628884850d1e 0x3ad2438c5f510e1) (w 0x421275ac68d0162 0x42e41fd508597fa 0x44b40a985b30b5e 0x3ad43958385210a)) (q (w 0x50a842c2e30a22 0x62476082c100d2 0xd3438d85a70d0e 0x1db4429879f1eaa) (w 0xe141cb82ad1386 0x1d5c2d4872b1fba 0x1b0452c8a7f148a 0x226c44c88a50d7e))) (q (q (w 0x33243808cbd1242 0x332632983d1060e 0x147416385ff0aa5 0x2a3c39590850d82) (w 0x24dc5228a9f0e4e 0x144475a8cc913a6 0x23c4363861f0b8e 0x193c4ae898d1f8a)) (q (w 0x2fe47df42c7995a 0x33261568bf99eaa 0x1a2c253850d099d 0x3f746648c549f7f) (w 0x29143958acf070a 0x2c47df86ff1132 0x193c30f82c70d16 0x32163c985195a))))) (q (q (q (q (w 0x10c42674cc980de 0x3efe34684a70a1a 0x421605887f30c9d 0x1bdc15a8d330cd9) (w 0x3efc1b78f551782 0x2892896c72b070a 0x8cc7704a2581ca 0x6241378cb50582)) (q (w 0x1df442985a30d0e 0xe5c4e189cb06c6 0x2a3c39586c1126e 0x1d5c2d28cbd225a) (w 0x229452c8a7f148a 0x2484380889b1132 0x42144bb802f0602 0x193c363861f131a))) (q (q (w 0xb1c29d8cad0ca6 0x32b475e88f1130a 0x24dc51289209dc3 0x226c52c89cb1152) (w 0x2ff44c683010e02 0x23c477086770d16 0x187c65682c71f7e 0xeb401d42c78c9e)) (q (w 0x13f45874a258756 0x8c4f588291386 0x32b61ca8e22961f 0x399c5e084a706dd) (w 0x17dc1598c489c47 0x3b862fa8f889893 0x262a7c4cc49001a 0x3942c542c7858e)))) (q (q (q (w 0x44b637a866ea10b 0x176a897c4a71ccd 0x39487d91318212 0xc640aa83fca267) (w 0x17dc86f9012a26b 0x3ad62878eb4a26f 0x102401980fb0495 0x2a7c7a9424b872e)) (q (w 0x257489cc6ff1132 0x191430f89851296 0x151289dc98b058e 0xd8c125513d8a5e) (w 0x3d561b78f548497 0x2c46c58cdf17f9 0x19c419c8bbaa27f 0x2eee34684a70b12))) (q (q (w 0x92e49a82fd0495 0x1db48a0c11b173d 0x126a125c24b1b1e 0xc641b783f3017a) (w 0xa445dd913d0aea 0xaf205ec52f0c8a 0x58c3f580a1014a 0x18243a28789142a)) (q (w 0x1bc429487670ee2 0x1b0408d84b90dda 0x1cac5478add1b02 0x21945228a9f1b2a) (w 0x228444c8a7f102e 0x110c5cf86ff1136 0x2964a589850b8e 0xd8c17e8bf51395)))))))) (q (q (q (q (q (q (q (w 0x2b7449b824b0de2 0x71c2bb913f017a 0x2a7c53f852f0a76 0x168c54788a50eae) (w 0x1c9c360889b14b2 0x29143958385130a 0x2944bb86ff1132 0x19144a586c72276)) (q (w 0x2f64c6861f058e 0x2e7c37880451f51 0xd6c38d822315ba 0x24846868c990f2e) (w 0x1cac54785a3017a 0x1f9c5228a9f0b4a 0x1bfc44d889914b2 0x252c4c680a512ee))) (q (q (w 0x1b1c30f8577130a 0x337a052c2c70c8a 0x3e240068bfd095e 0x3b3205ecc490a5e) (w 0x2944c54163855e 0x191430f8482814b 0x247a052c0a5058e 0x3af4052424b853e)) (q (w 0x191430f9092814b 0x2964c580a5058e 0xfe2163cb23207d 0x24121adc36f0756) (w 0x5547b144838a3a 0x3eac24d47898b9e 0x29f45bf81050f2f 0x2eee38f8ebd0e3a)))) (q (q (q (w 0x2c4e2c18b130b0d 0x1f125fac49f09d1 0x9841a24cdf853e 0x1b6c8988a7c9d9b) (w 0x3e2612c86e69ec7 0x44da898c2b30691 0xe2c06c513b97fa 0xaac0b2832b065e)) (q (w 0x210433842ab8002 0x2944c748418dce 0x44fe28585d4814b 0x429e4c490a71309) (w 0x16b28a1c2150301 0x429a2d6c023108e 0x296052898b0c3e 0x263a423c85d13dd))) (q (q (w 0xbf449c40a5814a 0x3b462978ed090bb 0x1512853c1af03dd 0x31fc64d51458aca) (w 0x451e6948faa9937 0x1c7a8a4c51d1935 0x3cbc4c4514b93f6 0x24dc17e8cbc9e5f)) (q (w 0x453e866849aa29b 0x3b428a8c1130285 0x16c43994ed180e6 0x3cd28aac0a522a7) (w 0x3d1c39b4f35894e 0x3f2401d4e1f9c3e 0x455e5c587350786 0x276279acf350055))))) (q (q (q (q (w 0x2e1c39a49d99f8a 0x21c28accf75170f 0x3f248ac48718a6a 0x442e1dc910aa2b3) (w 0x12b450c8b670e6d 0x294106866f0ce2 0x457650c8734a2b7 0xd2a8afd1570149)) (q (w 0x45728b0c66f0dee 0xf144ec51638b72 0x1cd42dd85b10076 0x457c0528fc90e66) (w 0x276605291590e3a 0x144c10380271e69 0xec14386e71082 0x455439985b90b76))) (q (q (w 0x2948af89d90c8a 0x9c0148f3493b3 0x273c2dd90b6a2ab 0x456c4ee86491dc2) (w 0x456e4ec852f014a 0x5728afd0030935 0x1c42a3810d0aca 0x1ccc052516581c6)) (q (w 0x45a6143803aa2cf 0x45ae32785130dce 0x42061be90810e69 0x3484091651e69) (w 0x6441be8ee10a5e 0x45ac322803b226e 0x16c42dc91550162 0x2944ec91670b76)))) (q (q (q (w 0x3cd64ec8bbb22b6 0x276429789cf170d 0x27660528f352216 0x226c52c89cb1231) (w 0x3cd644d8a591152 0xea840c6ff131a 0x187c840510b9dde 0x27664ec868b0cee)) (q (w 0xf048aacc490019 0x2948ab89d8a2b7 0x459618c83fa93b3 0x176a8b5d1590149) (w 0x45ac4ec516d82a6 0x45ae09f80a893b3 0x23c449b8b8f1215 0x1adc35c89c2a2df))) (q (q (w 0x16946cb868113d6 0x25dc4c382fd19d2 0x252c4c289371242 0x219454f87570982) (w 0x228444c88a51e6a 0x32ac57c46b98dfe 0xaec0c28761107e 0x2b842d285a3053e)) (q (w 0x24844bb8ccf069e 0x29fc54f88f1126e 0x3fac62c889b1132 0x3f9430f86b90c8a) (w 0x2948a9898d13b2 0x246c7e88adc8d73 0x147466f51719246 0x3d4c4ae5173928a)))))) (q (q (q (q (q (w 0x45c48b99175930a 0x226454f89d91fca 0x1ae45dd861f0dfe 0xa7c6f4895ca2e3) (w 0x2eec7f28c591242 0x1ae44ec91710c8a 0x242c8b588d68d73 0x1f128b5c93712ee)) (q (w 0x12ca164c6090592 0x271c30451718012 0x45d68ba894a938f 0x2948b391630d71) (w 0x45de4ec89868d73 0xa9c154808b1b0d 0x18242a88da50aaa 0x2e7c6c08a148553))) (q (q (w 0x149c50a8b9e8aa3 0x242a8bcc2a5107e 0x18248bc917b9c22 0x45e659d84430d6e) (w 0xbd40d082a51125 0x275c45088651136 0x1914478917b1132 0x219444d91791296)) (q (w 0x224e30f86ff1142 0x182470885511215 0x219459d84430d6e 0x1bfc44c8a9f1142) (w 0xbd40d082a88aa3 0x389448542a99f62 0x252c32288f10552 0x2a7c44989210aa2)))) (q (q (q (w 0x228444c886513ae 0x261430f86ff1136 0x1ae44ec8fe522ee 0x19dc68e42a9814a) (w 0x29643f38e9b0656 0x2ff486f455186a6 0xaa6154898a8d6f 0x2f235cc4ad108d)) (q (w 0x2f650483c10c92 0x33fa324d15f14ad 0xc1e1838ccf19d2 0x1ce2423c11f2005) (w 0x9c5894893876e 0x1926627864893b3 0x3cda59dc1290e75 0x178c66f4c4f854a))) (q (q (w 0x3c9e79385829e6f 0x249c48d89d51249 0xd3c49e49d59246 0x1efe66b87bea007) (w 0x3fc266bc2fd126d 0x2e9c3914ff1806e 0x337c28e895ca1bf 0x1bfc44c8fe51242)) (q (w 0x45de50788daa2bf 0x23da8bcc0270965 0x45ee49e8911171e 0x264c7ef8f371335) (w 0x3a6c1c38fa29e6f 0x1bca7d1c2a506a6 0x45f614f8ca10eae 0x263a8bfcd051e59))))) (q (q (q (q (w 0x1ad44ab51819fde 0x42fc48e5183929e 0x7744238548a17f 0x7762978a570abe) (w 0x211e0aa856d0bb1 0x17745ba812d0dbd 0xc740aa856d0196 0x17763208643003e)) (q (w 0x323a36fc83b1045 0x37446b751858ada 0x33942f281d09ba3 0x1f4441085a70576) (w 0x24dc62a82f91ee2 0xd646e888d7108e 0x2484478851d053e 0x3f14321894b12ba))) (q (q (w 0x40120e8d1670c82 0x7440ee87330c86 0x1ccc4c7898d22ce 0xb1430541d1930a) (w 0x2a844318f6d0aae 0x14bc2af854483bb 0x30c435189a0858b 0x37462b1870e908f)) (q (w 0x263a5b4cb691241 0x1aac4c74f6d8d9a 0x46260e890f6a30f 0x26b28c3d1871311) (w 0x263a8c5c9a50d56 0x26244ae894b1952 0x459c32381d1231b 0x22fc20281dca31f)))) (q (q (q (w 0xe74221890b139a 0x242c4c791870a3a 0x776490895d1296 0x1016399918f2311) (w 0x26226c4cd891255 0x328c45f518996d2 0x461c651c7271e62 0x187c4c4894b131e)) (q (w 0x2c42a241d183a2 0x74639981d09e63 0x176c52b811f0c91 0x401223ec7f308fa) (w 0x191c202847d0e66 0x2a6a0e8d16703a2 0x215c72944059a0a 0xb9c17f88c888fb))) (q (q (w 0x7460e889848c93 0x1c723f9c51d1549 0x1934802871f1ec6 0x19044c4485783a2) (w 0x262242bd16710ae 0x215e8b388570c86 0x43da647c56f191d 0x2a92682c8570d8e)) (q (w 0x3d6c63b851d18aa 0x26144a5898f12ba 0x215c36381d10c3e 0x215e8b38d050c8e) (w 0x347a552cca51a9d 0x25744bb88d7071a 0x341649b8921131e 0x2574485839d0fe5))))))) (q (q (q (q (q (q (w 0x3d6e490894b131e 0x287c26590e11625 0x3d8e38f8acd149e 0x106c2c384dd0bb5) (w 0x15ca8c7c1050212 0x215a8c8c70f018a 0x459c0e88af10e66 0x215e31588f083a3)) (q (w 0x1c328b3cbcf0189 0x361c2a9519383a2 0x465e18f8710a32b 0x358c63fcc7f1179) (w 0x35ec7b851998a3a 0x466e17d80691af7 0x24828a4d1491359 0x46244c2519d853e))) (q (q (w 0x344c135832ca313 0xb9417488cc84d7 0xff41208be2a33f 0x7e40b78f4b0326) (w 0x17525f1c29103ee 0x373450751a18a22 0x15b44a588d70886 0x46844a54dcd8ad2)) (q (w 0x1f8441d85570886 0x373446b8087141e 0x263a8d0c2e30a3a 0x1f747b891a38e66) (w 0x468418f88f1171e 0x24dc4858387054a 0x26147e3919312ba 0x31548cd51a19242)))) (q (q (q (w 0x223c14f8733131e 0xd64161895d126e 0x468649091932342 0x252c043835908c1) (w 0x2e24490890b11ae 0x46841888f01063a 0x3f1c8c982e312ba 0x464e18a90f688c3)) (q (w 0x2bde15282ef15ed 0x46861a9829f2335 0x469623087332319 0x235c50787dd1edd) (w 0x2da415281e7063e 0xb8c49b89211216 0xe143e88f6e96d3 0x23c46f0829f1ade))) (q (q (w 0xb0c18a9193111e 0x74438982e316d2 0x11844c489851f8e 0x2da6490893706a6) (w 0x26145b485692349 0xea5b4cfc712ba 0x39641db83e70a0a 0xf9e2b487131bc2)) (q (w 0x1b326f0c56d0e29 0x1c4c4c78e598636 0x7721f3c56907ce 0x248448582a50e66) (w 0x28f44a589890c46 0x2da44c2892107ce 0x26342308fc703a2 0xf9e53a8af683bb))))) (q (q (q (q (w 0x118646683871191 0x353a5b4cff10e75 0x23446d0c38d1b42 0x464e18f870c9edf) (w 0x46965b882731b05 0xf744e1827319a1 0x2a7c42887f91732 0xe243e687d514fe)) (q (w 0xbec68f8adb0716 0xd3c14f851d027e 0x347e1c691a09733 0x1b8a756c56d1d59) (w 0x3a6c13391a18cee 0xd4c3fd88b107ae 0x15b48cb51a7871a 0x2acc5968c08a353))) (q (q (w 0x25a448290bf11a2 0x3c662b78f18a17f 0x281603482e91409 0x2be22d6c4bf0b59) (w 0x18944774af98a52 0x254431288e8a357 0x18ac31188f6a35b 0xd3c50251ada35a)) (q (w 0x23225e2cbc511ae 0x316e482890918b6 0x316c5e28d75059d 0x24046ba8c08978b) (w 0x30225e2cbc5119a 0x22fa62dcd4d14ea 0x7ac24451af99ce 0x15cc56384e309ba)))) (q (q (q (w 0x1c2c21b85870836 0x1a5429a81050e1a 0x1c745d1871f14fa 0x3e320f5c1dd03a2) (w 0x106c18f803909ba 0x1a54082870d0b0e 0x2b3c38e871f14fa 0x7ae0ee81d103d6)) (q (w 0x4142ed85090835 0x1c745ca8a7d0212 0x77456781eb0e3e 0x13762b7870a83d7) (w 0x7ae0ee8ebd03d5 0x2e5418e831b1cc1 0x132c589803708b6 0x2e9c34e8a1f099a))) (q (q (w 0x1c7c121853503d6 0x2e8c385870d0e3a 0xdea22dc1dd03a2 0x90c7b18b95231e) (w 0x116c563c71f0e3a 0x131c34e445b83ba 0xa946ba8af69627 0x238c4a190e3122e)) (q (w 0x2bdc482492d925a 0x24325d1c93111a2 0x321446e4e61a1ae 0x3f9441f4c859fbe) (w 0x2f4618f8bd09fbf 0x77422d8c771a09 0x2f4480250d78e66 0x2f4639981d121ae)))))) (q (q (q (q (q (w 0x26144ae8ca91295 0x7ac8d18bd11312 0x15a4256851497a3 0x42438585870bb6) (w 0x1c745ca89d1020a 0x116c5e88c770e3e 0x7760e881dd03d6 0x1cba0f5c0412191)) (q (w 0x270a22dc3950d82 0x68c3034bd18d5a 0x4ec8ca41a38d5e 0xe2c09d8a70a193) (w 0x1d8485a873e94e3 0x3bae18c8eeaa16b 0x1d844e181a30e7d 0xcdc86e41a393d6))) (q (q (w 0x100e25b8402866f 0x115225bc0391e51 0xf448cf4f2989ce 0x30ce1948c32a1af) (w 0x3482620c5f71881 0x14bc2c44d218602 0x463e2f98b0ca1bb 0x3ea27acc5331eb1)) (q (w 0x17ec4234fa9853e 0x2bd614e8af4908f 0x2afa76cc29f1db1 0x178c7d84abf8c6e) (w 0x403e159900e9f63 0x354a877c53521dd 0xd47d34d538262 0x3d7610a8f5c9f4f)))) (q (q (q (w 0x413a7fec5f31ff9 0x17746f0504f806a 0x1e262e887888bbb 0x20ba51bc449146d) (w 0x1c94057482f8abe 0x3cf61788f3c815f 0x44ca878c31121e1 0xb9423e5133804a)) (q (w 0x4136392904c88fb 0x3caa83ed07d0a89 0x98433a9007098e 0x4c4544861d0076) (w 0x16c42f785b50e6a 0x1b1c4234f2b8e66 0x410e3129042908f 0x3b9a7d3c1311f4d))) (q (q (w 0xa7450251958b8e 0x43c638490f0940b 0x41f2165c6270595 0x1c94802507d8a5e) (w 0x36ee2f38dbaa347 0x466a3b1c6bd0ec5 0x1aac64d519b86c6 0x46ce0a483faa363)) (q (w 0xaec15f82f90315 0x1d9439f87ab00ca 0x3d8c38e47ab8ec2 0x7760ee898a9ec7) (w 0x46d6293844716f9 0x2df28dbc6430dc5 0xa7c28e859f1416 0x137632084dc9417))))) (q (q (q (q (w 0x2f128c9c6432325 0x337c3e68adb08c2 0xb8c736834f053e 0x337c3e644618e1a) (w 0x118447888d71ade 0xa7c320834f0a3a 0x20d453f8ada88c3 0xd3c230917511ae)) (q (w 0x22744804461853e 0x233428e8735078a 0x16ec2dc84610076 0x72c220876c88c3) (w 0x182467487610492 0x1d5c15c8cb51b3a 0xbe453f881710ca 0x20e441e84430c56))) (q (q (w 0x252c47885a1106a 0xa7c1a7897722ea 0x72c116892e8397 0x464c14f895d0a3a) (w 0x7744ae846109ba 0x24b48d78c288397 0x110614f802f1cda 0x11864a091991359)) (q (w 0x72c01791930881 0x39aa0e5c92112ba 0x15cc38744418c8e 0x235a26ec3150882) (w 0x24b64c489771732 0x24da58bccf9162d 0x32d427b492d925a 0x72c496895c978b)))) (q (q (q (w 0x16747068d829b3b 0x1d5c426846b0b96 0x110c27c8a7f102e 0x20d441c883d1542) (w 0xe1c17291751296 0x187c4bb829f1216 0x71c18f8bd30e1a 0xd3c42c88f0a333)) (q (w 0x46664c491991216 0x1f441f883519d5 0xec1e281b305be 0x469457f51af8a3a) (w 0x1c7423585cb0cee 0x292c22184f90b3a 0x2a844268839102e 0x46bc32651a59ea6))) (q (q (w 0x466418b8c8f18f2 0x16ec6ce8937053e 0x7740e5895d0b72 0x31fe63f8cf69b3b) (w 0x170c0978125178d 0x15bc00c8647189a 0x31fe63f898e978f 0x72c4ae8d9d0a3a)) (q (w 0x16ec5c341cb9242 0x39b40174d9d8b72 0x2c6c48b50bfa17e 0x167c4c6519991c6) (w 0x367485f91af92ee 0x4c48d950bf959e 0xa443218c0d0b86 0x46ce18e8d9d005e))))))))) (q (q (q (q (q (q (q (q (w 0x37e618e856f1bf1 0xa7c505900d12a9 0x24848d990be9417 0x42fe8c59148a01b) (w 0x167c4be91b11305 0x31c24c1c51d217e 0x466285fc31109ba 0x42fc64288471936)) (q (w 0x260c63b883f106a 0x282a423c29f0a3a 0x3d6a4c1c02f178e 0xa547f48bc71726) (w 0x2b341fd823d1626 0xc744c18c770e3a 0x4c40978125108e 0x25746ce85c1201a))) (q (q (w 0xf3c26e90f6852b 0x20d4675807d108e 0xf3e14f851d107e 0xbc4568bc712ad) (w 0x20fc45f88351ea6 0xf3c4c18c771042 0x1704806829f052a 0x24844ae851d1b3a)) (q (w 0x358a0e5c1dd0396 0x72c4c24295917a 0xf3e75e8fe48397 0x13763748b910dc5) (w 0x211e4ae83cf235d 0x1c344a5861f2349 0x2164478831f17a6 0xd3c4c48eef1216)))) (q (q (q (w 0x25dc496803b126e 0x25744238fc71242 0x3f92496c5bb0b72 0x2e1c496498398ee) (w 0x4632496c5b90b76 0x211c0178d05178e 0x2f7a423c921125a 0xa4460685c30262)) (q (w 0x260c7e3492d8636 0x7740e58985108e 0x29643f3826a8397 0x3c1c6b184c1117a) (w 0x25a44b3834f071a 0x46da135c29f1262 0x2b6c46b4847850e 0x358c4ab4a0b926e))) (q (q (w 0x14443704acd925e 0x31fc5c8c641170f 0x3d4c4548677159a 0x20fc41d88ab117a) (w 0xa7c23088230f8a 0x2b6c47144618a3a 0x11841354acd9286 0x38ca230c5c70aee)) (q (w 0x190c5c9c31b17c6 0xa241d88e40978f 0x32c047803b00f2 0x190c00f8b75019a) (w 0x55418e856d1bf2 0x6c66a40799bc2 0x3362b485111c66 0x1474411883b22e9))))) (q (q (q (q (w 0x19044a54bdf819a 0x20ec7a98bdf17c7 0xa7c03c851d1046 0x41da5efc46112ba) (w 0xa7c36690e314c2 0x46c44ab4a6186b2 0x14745be84431f86 0x2a240fb4c7f853e)) (q (w 0x7401d828507f6 0xc6c38985cf0ad2 0x31fa642cde114c2 0x3db2530ca610c8e) (w 0x32145308c7f17a6 0x16c4230895d17be 0x332530c5b30b5e 0x426a5efc0790c82))) (q (q (w 0x2f7c8c587311472 0x22f47a989550ad2 0x1474411883f1076 0x11844ae8a61135a) (w 0x72c2d885af0b66 0x334a230c29f03ba 0x460c3964a618ad2 0x22f47a9892f12ae)) (q (w 0x1474411883f1076 0xa7c345895d14c2 0x1c74121837b0212 0x11045d14c858e3e) (w 0x188c54d4ba39e32 0x35944758ba3128a 0x23143ee88630eae 0xe343558731117e)))) (q (q (q (w 0x2e8e498896912c6 0x2b346198a7b1fc5 0x326e14f8f190882 0x23f48c28b8f122d) (w 0x2b3614f8943159a 0x45ea78cc29f1415 0x3c648c28c3314f6 0x1f8c45e8c9b159a)) (q (w 0x1f14379883f0f9a 0x2e8c28e8ba3053e 0x42c6428ba318fe 0x90c1a6837b0212) (w 0x1c3a53dc71d0e3e 0x15a42ef83ed87da 0x20ec7a9894a959b 0x2574566851d1046))) (q (q (w 0x1c7c53d8a4f0996 0x16c414f84610e3a 0x118649081dd0396 0x261253dc643232d) (w 0x18046ec446188c2 0x469c44787dd0c03 0x1bbc4c689371a3e 0x1904389898f05c6)) (q (w 0x169c3d54acd8ad2 0x24dc1ac85a91a26 0x1794377898d18aa 0x1f4452c87e70bce) (w 0x263c67b88bf117a 0x171c2d8826b159a 0x1fcc4a547ab8aee 0x9ac3d5898f18aa)))))) (q (q (q (q (q (w 0x1eae2bb85c70b62 0x35fc3b487c30bd9 0x22f452c87e71a26 0x3c1c39585a70b52) (w 0x24e44cb824721ce 0x9ac3d5803b1332 0x16bc2d985c70aee 0x282a135c6ef0b62)) (q (w 0x22fc36687d117a6 0x29848c389370e5a 0x2d244a547ab931e 0x1eac3f9c6ed1312) (w 0x1eae377898f12ba 0x23642b68bd31f21 0x1b3445f87d115b6 0x257c4cc893919ee))) (q (q (w 0xdec08483cf0f56 0x1c741a68243172a 0x16c42d7826b0e3e 0xc6c6e1426b8dde) (w 0x15a45ef86cd0f57 0x35bc5e388f094c3 0xd647a9883514fe 0x744c6894b11ae)) (q (w 0x263c53087f300f2 0x26144c186ef12ba 0x16c42d785b304d6 0x7740e584611242) (w 0x3e6a0eec98b0397 0x6946c3426b8626 0x2a7c1c88e530aa6 0xac404a446193ae)))) (q (q (q (w 0x2c6c5928af68fe7 0x442a530c8d71216 0x1f6a566c5b90b76 0x24dc0f38b8f0aa2) (w 0x3f944c6890b11e2 0x3cb22a8c6ef0bc2 0x1e2c0544b8f90c2 0x2a609f82ef15ee)) (q (w 0xbbe48582a518dd 0x1cda3c5c56d16e9 0x2e8e7a38b8b2016 0x2f1e37e915703b9) (w 0x1ada5efc0eb0b09 0x3a9a35bc4ad210a 0xe4c6364c6f8bea 0xe146244c6d853a))) (q (q (w 0x3bcc1704c7f8e56 0x17a642c2ad05b6 0xad45ff8c751dea 0x77472f8fc697ff) (w 0x28ac81b4c9b8dfa 0x12bc33a4ef3895a 0x84c8ad85f51e0f 0x3d6e2578ffa9e8f)) (q (w 0x41027b6c647232d 0x278401a85bb1eb6 0x3b47034f9181d6 0xec703cf47056a) (w 0x3e4650c8f911e8f 0x9b43694ef39de6 0x3f8e5918d549f87 0xab41df8c8f1c9e))))) (q (q (q (q (w 0x2c5c46b4c8f832e 0x11045e9890b162f 0x3b94311885e9c9f 0x2cc242fc6a309f2) (w 0x22044318607191e 0x393c47886251632 0x2624351885f1296 0x26144ae893712ee)) (q (w 0x19dc8a58fe5130e 0x326c37e81dd0e3a 0xb945a14c8f9f8e 0x41b2727c29d0726) (w 0x1d5c1ed4ffb8366 0x3a7c462859d1c96 0x235c39782fb027e 0x1c4416d856f070a))) (q (q (w 0x393c48582ad062a 0x191c03e8449088e 0x2a848ba8ceb0aa6 0x168428e89850fba) (w 0x348728ffa87b7 0x31bc16d82d9094e 0xab418a8bf902c6 0x1cbc4c3890b070a)) (q (w 0xf6c45f8b15155e 0x1a241518c9c87b7 0x1da43b088730e7e 0xe5415190c88d13) (w 0x1a241148ec1196a 0x292c3ab86d30b3a 0x111c39388c1118a 0x2a8443185530336)))) (q (q (q (w 0xbe42d0851d0fa2 0x411a344c2750c4a 0x2fe463784a7225e 0x261c4858385055a) (w 0x2c54557872f0cee 0x1a2444088bf0da6 0xf6c478862504ea 0x24dc4bb91871312)) (q (w 0x7744ae898f130a 0x323c7e387170dfa 0xa746ec43db9936 0x23ac17c8905112a) (w 0x16ec1e187368d13 0xb943008c6c912b 0x65c6ab4601853a 0x18162238604955f))) (q (q (w 0xb625fcce4b0dad 0x13e45fc4c8f855a 0x326e63a821897f3 0x3f82510ca210d41) (w 0x26244c788f10c4a 0x42740064c9d930a 0x261c3128f869aaf 0x261449b88f1131a)) (q (w 0x3e1e18e85729c9f 0x12b45004ffb8e16 0x1bf45ec81dca017 0x1c9a1edcfc707b6) (w 0x4036522898f230e 0x1c7252ec64314b9 0x90c5105037a296 0x42161218382a0ef))))))) (q (q (q (q (q (q (w 0x65284dc6470e15 0x8fc0ca50bf8482 0x1ee085807aa193 0x27e2573c2e515cd) (w 0x2c12872c723099e 0xeec77b4b2b9656 0x22e47074ef7855a 0x261c4a588f1162a)) (q (w 0x24dc56889771312 0x23cc318894c9c1f 0x370a873d1ad1326 0xd3c56d512f862a) (w 0x247c4ad893511aa 0x8c404842695b7 0x27d488a872aa293 0x35061598d4093eb))) (q (q (w 0xb82766cecd0691 0x6cc0fb51158dee 0xba4599514b850e 0x45d66a0800ca2b7) (w 0x45ee01380250d41 0xec614483b11771 0x26225dcc069057d 0x55a727d0211c9e)) (q (w 0x176c2ea91010ada 0xdd44fc84cb143e 0x462e38f871d17b2 0x289c89080270705) (w 0x28441a28091218a 0xef4642834b18ea 0x43160758035055a 0x463601a80371eb5)))) (q (q (q (w 0x3ac50889e10019 0x367c2eb5199a31a 0x367e09180372002 0x38c27aecf5d0691) (w 0x1be48619025062e 0x31bc6a09040a003 0x40c43945025855a 0x3b5e14e8ed6a063)) (q (w 0xec861c4ad1455 0x252c6548988a34b 0x32a64ae898f130a 0x1c2a8d3ca0511c5) (w 0x46b62b68dd30c9a 0xfec647825b0075 0x28e41d483110b9e 0xc740aa878aa363))) (q (q (w 0x395672a90ee8f17 0x284410782051aad 0x16140848be6840b 0x2f9e2ed912702ae) (w 0x1b826abc25d0dd1 0x174c8709121098e 0x466404b81330e16 0x190c8d48e6d1422)) (q (w 0x281447051b381d6 0x466c46c51b792ce 0x257414e8dcd1272 0x245a6e6c90b236e) (w 0x37366e68969234e 0x1bd437c8a270301 0x3c9c50891011aa6 0x1b8c14681e503be))))) (q (q (q (q (w 0xf6c65486430e1a 0xf6c65491b3231a 0x1c341718dcc83bf 0x176487d851b069a) (w 0x397c0ef868f1e4e 0x3ac32191a91cda 0x32a48d98123070a 0x190c38541df87b6)) (q (w 0x176c28791209e4f 0x3ac8d9812303be 0x2f9a0efcca907b6 0xf348c6c03b0a12) (w 0x190c8d48e6d03be 0x16120efc3db1952 0x233284ac205212a 0x466e6ec82d1010e))) (q (q (w 0x3f9428e883f0fb6 0x65c4ae890b131e 0x8141a182650536 0x3944238bfd210a) (w 0x397c38682e3212a 0xf6c32191a91cda 0x469e65481df050e 0x146c1a68dcd0e15)) (q (w 0x1a7c07289dd21f6 0x7dc12082e30056 0x3ee44238be103e6 0x39b472f91a7070a) (w 0xf6c32191a9003a 0x32a40ef8287006a 0x211e120819283bf 0x373638585cd0dd1)))) (q (q (q (w 0x1c2a7dcc2870c86 0x3ee401d50fb8b9a 0xf6c0ef85af0b66 0x8ec1a141df9952) (w 0x1c2a7dcc2930462 0x46ce1ed91a78ada 0x431401d85091f19 0x32a41ed8e5f03be)) (q (w 0x46e4190870ca373 0x46328d9c1df2366 0xf6c72f9185218a 0x46e628e8404a31b) (w 0xf6c2b6814b0bb1 0x1b9c2639120a377 0x4cc38785d321c2 0x46648dd8321012e))) (q (q (w 0x3c248c68a1101d6 0x46360ef8ca907b6 0x20aa899d13317f9 0x2c01d882b88ae) (w 0x1752511cbf71446 0x3c245f3cbe70ada 0x41561ed905507b6 0xa4c11d8231068d)) (q (w 0x41540ef80eb231a 0x55c2ed50559952 0x46148998db9231b 0x46ee2848e5f218a) (w 0x1b9c14980252319 0x431401d85092376 0x46361ed8e5f230a 0x44b28ddd1331fc1)))))) (q (q (q (q (q (w 0x44048908585144e 0x31b2513c0eb1422 0x289a636c9370a3a 0x41541e6850f0db6) (w 0xf6c78491b3231a 0x48c2ed81df1952 0x77c784918d079a 0x48e82a83db1952)) (q (w 0x1b8c513c0e52109 0x97c12d83430696 0xeec508809505c2 0xd472f82ad230a) (w 0x1ba412e8be6a0ab 0x21c40065101806a 0x2f2c0e251219892 0xa0c3718265210a))) (q (q (w 0x81484a80e50056 0x440428790551cbe 0x17dc80741c587b6 0x21c4347800d032a) (w 0x31b2807c0350072 0x14dc4ee50959fca 0x2572807c68f201e 0x1b8c485900f212a)) (q (w 0x10e40e2825d04c6 0x41544c791010a1e 0x11640ef8ca907b6 0x2f9a0e2c1230072) (w 0x10742c14be7806a 0xb845b681b90bf2 0xab48c2809521de 0x284409180350072)))) (q (q (q (w 0x40248908f6b07b6 0x77c1ed8a1117ce 0x187c091803908b2 0x46ec7c74be7838a) (w 0x41027b5c3bb131e 0x116401a901310e2 0x402436d8fe10072 0x2f9c1dd898f1ed6)) (q (w 0x32a41ed81c50c3e 0x44820e2c12303be 0x2ff421c80e51f66 0xacc85744398d1a) (w 0xd0c74586f70df2 0x1a7c84284c7099a 0x96414184391b72 0x44825f3c6e90dc2))) (q (q (w 0x10e40ba916101da 0x1b9a0bac2131d6a 0x96c1a1834b144e 0xb1c61282e104be) (w 0x397c15691851caa 0x27d221cc0350072 0x10e44fac98f1fee 0x397c5f3861f02ea)) (q (w 0xe422c8ca907b6 0x238a21cc1c50246 0x26644ab88fd152a 0x3094170819715fa) (w 0xab48c28e55058e 0xd401c81df07b6 0x5d44fa8fe50246 0x13ac2e6870b0c3e))))) (q (q (q (q (w 0x116465483db0872 0xb1e0e281230072 0x10e63958aa90e35 0x40ba2e6cdcd07b5) (w 0x1a2449849f58cee 0x1784636468992be 0x242c3448ff50cde 0x22f43ee8a5913ea)) (q (w 0x173430f872b117e 0x974130898d131e 0x71416383850776 0x48c0ef8ca91cbe) (w 0x71642b89848247 0x190c5c991a90039 0x142489986e083bf 0xb1e78491990076))) (q (q (w 0x173684e849f1055 0x1ba4370828f0d3e 0x25c5da803b0a12 0x28f47848a11058e) (w 0xb1e1ed8e5f1bc2 0x299416c8e310385 0x70e1568311230a 0x3c2435b91990075)) (q (w 0x3ad47aa86f70df2 0x17742d9878a8d13 0x54c5fa802a8bbb 0x1b3c84e85db08ae) (w 0xa42e6469f8a12 0x26148c091b88b9b 0xa6c4ae8fe51296 0x288c2e6836f0686)))) (q (q (q (w 0x2ed401d869f1b72 0x17747848a11012e 0xb1c30f81c30d12 0x397c09181df003e) (w 0x1c320e1cca907b6 0x1012163c5db07e2 0x242c4c2851d053a 0x1c2a2e6c94b1fca)) (q (w 0x2f84374835b0ba6 0x284404a45d38512 0x177618891b114ca 0x1a2610783391401) (w 0x17364c78fef0b99 0x11642e9861f02ea 0xd403c85dd12ba 0x48c0e183db0072))) (q (q (w 0x7144a540799952 0x1a7a0e1c5cd02eb 0x257428481c32266 0xeac0ef803b1e12) (w 0xf6c03c83ad0752 0x1bf40e581231952 0x48e15a8a9080f3 0x46620e1c4b30d11)) (q (w 0x1ec76641c58b66 0x17362d990c480f7 0x462a2e9c5050bad 0x449c2eb45dd9e12) (w 0x14145088095190a 0x17742e6803b0b5e 0x393a2e6c569230a 0x142c45b4689869a)))))))) (q (q (q (q (q (q (q (w 0x15a438f837513f2 0x3b480091748d3f 0xab41098c6f0696 0xd0a35bc0350072) (w 0xab4170825f0d12 0x1adc1ed8569225e 0x1a247f180948d13 0xd48c2869f0d6e)) (q (w 0x17361ed80790b9a 0x46da344c5691ed9 0x327235bc9410726 0x173403c903717a6) (w 0x215e74b91549057 0x1f7449b86011309 0x242c4c690e9117e 0x27d64ae898f0a3a))) (q (q (w 0x2812415c5cd1056 0x242c4ae88d7221a 0x20ac34f89f49403 0x173603c83db0b9a) (w 0x40942568a2b13fd 0x30c4818898c9057 0x46141ed4a23a042 0xeec415803a944f)) (q (w 0x288c4c7482b877a 0xec2d7882b1523 0xef41dd8a270d3e 0x17341c283db00f2) (w 0x20b42d690a49057 0x30241b0835f0fb6 0x250448a88e10d6e 0x3c8c766435f935a)))) (q (q (q (w 0x238c1b18a048b5b 0x1ade4b48943122e 0xa74513c1a11469 0x1adc8168a00946b) (w 0x171c2bb869f06be 0x17341c2807907b6 0x40dc4fa435f9056 0x40444ff469f9056)) (q (w 0x131c0ca85890dea 0x17741b989f90666 0x1a7c548871f0e3a 0x17341c2835f0d12) (w 0x133a1afc07907b6 0x2c622e6c50b0946 0x355c1e645dd8c4a 0x15a453c835e8d13))) (q (q (w 0x321afc3db00f2 0x44fc1b78bc11d2e 0x1e41af85691422 0x388c895469f87b6) (w 0x13346e446b78246 0x20ae7aa8c6f0a16 0x1bdc1598f070019 0x1c3c18e801b1056)) (q (w 0xec10986b70246 0x1eac0e2869f0b5e 0xd7c1ed80790ad2 0xec10290f8838b) (w 0x25c5da85d50a0a 0x1c2c3878485063a 0x28440e286991472 0x44fc1b787ab17b2))))) (q (q (q (q (w 0xd7c1ed80790ad2 0xd6c12c8342840b 0x1e24243850b06de 0x30d47488ea6890b) (w 0x398a242c5af090a 0x342e68fd302a6 0xacc15a907b00ee 0x2c418e801b090a)) (q (w 0x71434c870b0e1e 0x1eac5ec85af0076 0x16cc1af80790ad2 0xf8a03bc3db040a) (w 0xeac01d85af0a0a 0x1e42b48077075a 0x3c0203bc3db06be 0x37e432080cd0b5e))) (q (q (w 0xf6c03c835f00ee 0x42c203bc6fd0396 0x286c1a1834b0476 0xa44ee40798566) (w 0x71618a8ef6819b 0x72e45e8a590855 0x2532102c6432351 0x71401d435fa306)) (q (w 0xf8e03488d6838b 0x184a03bcbc700ed 0x28a4006442b89c6 0x1054309448588aa) (w 0x17366b4895c890f 0x235a34fc6930e45 0x14744c7890b168a 0x263a35bc95d126e)))) (q (q (q (w 0x44223c4c9872092 0x20ae30e823502ee 0x5dc88749dd801a 0x344fac6150376) (w 0x286e5088c2c9403 0x27dc4ee4a2980ee 0x6d430c49dd80ee 0x3b7c8c84a798c7a)) (q (w 0x29e400f8c1f0d6e 0x3ac7db8bcf0076 0x1614012829b1b82 0x14d484e8b6d0df6) (w 0x1ade508807713ba 0x115420a85350b05 0x27dc50046b78d6e 0x1adc31d8613089e))) (q (q (w 0x28446168a1100ee 0x284442b46b780ee 0x2776707898e90af 0x127c27484cb0e39) (w 0x3430e8bcb13f2 0x280635b8a1100ee 0x1c7c1b983391d7d 0x242c14e8b2e94f3)) (q (w 0x263c5d38e0f19e6 0x6c40de870d05c6 0x29e2548c615032e 0x161c548863d0c22) (w 0x28047c284e321ca 0x28444fb800d086a 0x184603b86b710ae 0xdc29a90890b05)))))) (q (q (q (q (q (w 0x18447e348578072 0x2cba308c6b710ae 0x11f242bc93705ca 0xa7442b4a0184ea) (w 0x435c57748579216 0x184431d87ce94f3 0x1adc01c803700ee 0x184a308c0771436)) (q (w 0x2f2c1b784cf09be 0x2c544a746b78c2a 0x2f647e34a9192a2 0x114c4e446118c22) (w 0x2a5631a86129393 0x2aa62c18d1b0c25 0x1dc31a800d0a6a 0xacc4fa4aef9422))) (q (q (w 0x1dc31a8aef15fb 0x2d1614484dc95df 0x250448a8ebb0aa5 0x1bec28d898f1f8a) (w 0xfac3864b938876 0x6f45e58b930dd2 0x114c26f800d0566 0x30b457786150c26)) (q (w 0x397c50880770c6a 0x121c2c546118c22 0x3429a86fb067a 0x2e4e29b903e95df) (w 0x10546fa82630c39 0x2db419e858b001a 0x27f45c98aef0df6 0x27c41a44aef9726)))) (q (q (q (w 0xacc79c82150e46 0x245c50088fc93e3 0xd3442b89a71286 0x65c0d881770692) (w 0x2bbc1598f97070a 0xeb407580770c22 0x184403b86151512 0x27e450f85869403)) (q (w 0x187407581770692 0x280431d8455046a 0x2e4c577800b0566 0x2806514861100ee) (w 0x3f1a514ca890c29 0x445c1664a019402 0x3c6c85f8dda95df 0x2ed603b8bdf0076))) (q (q (w 0x325e3c0eb1eb9 0x27fc5c986fb213e 0xd225e7c6111402 0x138c8c74be78412) (w 0x27763c489dc97eb 0x6f430a863d0c76 0x280401c8037079a 0x18445e7807713e2)) (q (w 0x3f3403b49f197b2 0x27c47e34a018566 0x28a24f8c0771436 0x184403b863517be) (w 0x114c8224bcf93e2 0x31b621586130b16 0x27c431a89ff179e 0x7243944bcf80ee))))) (q (q (q (q (w 0x154c5928e528393 0x263c21c89151282 0xeb45da834d0a36 0x65c0d886770692) (w 0x19bc0728a291f2e 0x310486186150876 0x18441c28aab042a 0x27c472f80770c6a)) (q (w 0x30425dacbcf0566 0x106e20d8c11804e 0x106c1a481770c29 0x28a41d680eb176a) (w 0x397c15980770c6a 0x106e5e7861113e2 0x1c4c1a491670ae5 0x1ba41f483e507c2))) (q (q (w 0x3e1400f83cd0136 0x184c0d881bd02ee 0x106c01b86150f9e 0x1c00582b3183a) (w 0x27c431a8611179e 0x26e03b8a1b00ee 0x284400684af031d 0x27fc04d918b019a)) (q (w 0x28a21f0ca01019b 0x8541598c49178e 0x242c50288d687d3 0x15b46cf441b92ba) (w 0x23c220dc3850836 0x24dc4c7890b0392 0x3341f483e08393 0xd3420d43e180ee)))) (q (q (q (w 0x85415980eb0692 0xf8431d8c491f2e 0x8d403b809b019a 0x2c1f0863b08aa) (w 0x33603b80cd000e 0x7247a18a5b13e5 0x27fc5088aa887c3 0x1bea20dc07707d3)) (q (w 0x10544cf4611943a 0xec84e8583048a 0x1bec2c280eb0682 0x18f40c886990c22) (w 0x334508800d0836 0x27fc04d918b00ee 0x18460d88f248837 0xe144c687890391))) (q (q (w 0x18444fa8d3f0393 0x184c22a82b3000e 0x106c066918b0016 0x1872308c0770136) (w 0x463c0e4499f82de 0x18f415980071056 0x1154066809b2316 0x2c03b86110c76)) (q (w 0x15a422a40cd8836 0x20aa0e4c6130e16 0xacc0058007075a 0x18444cf8f1a8c23) (w 0x3340e4863b08aa 0x26c03b841b0016 0x834347866e819b 0x33431a83e88393))))))) (q (q (w 0xf7c19043e980ee 0x2c2c0bb83490696 0x15b424284550c32 0x3ac386870b0ad2) (w 0x2c1598c1d0076 0x33431a83e9000e 0x405a066c09b00ee 0x282a1f4d0c3095a)) (w 0x20dc95d222e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(10,213310087823369),(17,224855228514332),(23,139653010489403),(24,131949918642217),(25,222656339492894),(34,1270064574820999191),(38,129660319644891343849947155),(42,106663500800151),(43,15167840403),(46,128658296758419),(59,136904634491092),(60,5111709500124192059059565053132963),(61,64079968323595864907120789),(65,93696436745360302324047897),(77,76775977033006036970799291),(82,1144050660432199899),(84,3578961116714716307476),(86,2804103279580172009500),(87,1116962530804588585),(88,129758010237125),(89,7010587004609114611861),(90,959382182505422999),(94,77077913389544660568547515),(102,628948803928172431159626154171),(115,873801142920011931),(116,71335294313378246397517979),(136,13208377722364784074790),(139,23576414872910430543773720),(142,15347970310097510547478),(144,554662426678488025538321612936),(145,986392784549527699),(172,1008928922883293336),(177,855785096552456355),(181,1387141674337361955),(184,7527140881267734954138),(186,126457260343401),(190,4464580473188065361940),(199,9298240006267967471818),(205,13208364209916566904867),(209,3991987215448883082573286043549154338991734802),(213,1039908020416364322709259640882),(225,4746626127258904731301782721257643),(226,9187406393047214530718),(228,1085496717980688557),(229,1725010614383280253),(231,111225344864161880439332901),(232,1049465171914481850),(233,732894659248564768110910160932),(234,50516667710399487297460785818942865416),(238,1035948325047058552),(239,9187564039926034473129),(241,74962256293718161576476857),(243,105565599031351),(244,614090803631948688221258956975),(245,52178243255081260601996605983754985491),(246,767586904140674781940600422438),(258,1121528813467279513),(261,1062978717696237714),(264,1058459173606678686),(274,11806208975238511042597),(275,13577312605488242360365),(276,11806407135271785529389),(278,463924643192447026),(279,1315105519970877477),(281,96717644530287597978984473),(282,8523323612441722732690),(292,11806208974138999431207),(293,123157785346099),(295,12654718649889257062408),(298,11437481256048577101871),(309,7010587002960048496790),(312,27506198639987111292534802),(316,117580653994370105849659417),(320,108207716346633461786214464),(330,228706941935675),(332,5030517960476306921192388813963426),(340,1117025214377279707),(341,6369374840932010755901634401034268),(354,1121520016971964612),(355,75264192573692843266678961),(356,8377521562812139998024433421180951),(357,886468435750516846048680861751),(361,11437553315291882373142),(374,19647258443769187041361961),(375,819724957747134523),(387,53175367113165368725128348487330938921),(388,864791194214801465),(408,12618626915188203913322),(411,103915862605979),(426,29017208394613598349262876),(427,169328750559261),(429,7527140879617729355936),(431,9371999958214516793416),(434,96718677764131257546375213),(435,13909408017268712341533),(438,8744625990132565426349),(439,112163139592379),(446,138551351550138),(447,14228742341),(456,170428664832031),(460,1765453939111059511),(472,596754805902723687135543804056),(473,113262651236535),(487,139104396034147),(493,1121522766086627540),(496,42207857119899942774645131893141209148),(497,10201243669),(499,1445691218473705497),(500,1058467972921286843),(502,1121515067424612513),(503,14094366420192233250922),(511,12175729348854992699467),(513,1486237360290619461),(514,33249297426094277083602994),(516,3542180232303286255644),(525,11364149218091417665596),(530,1067458677488173212),(532,3099395315892465532956),(533,1044962122311262411),(540,572025879401054268),(544,136902688039081),(557,1720444883556638767),(559,1342130966160039973),(560,1022569605315137979920622665746),(569,8707786551778684231817),(574,2398355985748178894886),(577,116560447037494),(578,75264155594624207359910034),(579,1044962122311229635),(581,70125667485961969869537416),(586,1878054926186668087),(589,120410819035284),(603,932356736383549611),(604,54500619714577705045194296600331272200),(610,1085497267535339696),(619,3763473600595984924690),(621,15938482319629830668358),(622,8892375601800682209456),(634,111225344864161332294426697),(635,34155733437280435375947804),(639,732891939128568139848995905544),(641,8707876626520279171268),(651,131956429430987),(652,594278926894167677199013445830),(656,216059739791394),(657,96718677692073663307112473),(661,218259165700130),(662,70125372288515545213763736),(668,119860996235427),(680,5111736730573594571806279331504187),(726,66195846807381092649484442),(734,139653010940122),(736,139653010940079),(738,1387141674337247251),(742,22952968262),(745,8302034751047723458720),(750,111225344864161881983033385),(758,1342132618984276011),(766,12544330952411215003673),(768,93696437056135067039440951),(770,1612349146718330947),(774,13208440772759499882534),(779,6937351677399449172015249145348118),(804,100065759141929),(813,1139531116543746234),(825,1144042963649233000),(828,114857324944418279247003774),(834,208915598811181),(836,628946386297831065546191716510),(844,138554573168874),(845,8670987632625430446250),(847,139103993036973),(859,321265106671039901980397232110887811637411),(860,71032730830600308826693819),(865,9187518980837935972488),(866,38085258972482823352860702),(870,131952670662715),(871,1085497266528592045),(872,7464521016093097188125774514569320),(879,188572821504050),(885,8892393607402762928297),(889,237501088940082),(906,1121523865061171353),(918,1720444884026400827),(926,2435168398105980977170),(927,213859441066002),(928,216058464321554),(929,22971951976621062603735068),(930,218257487577106),(931,220456510832658),(932,222655534088210),(933,220457182003228),(934,224855362748446),(935,34156102471260893316792361),(936,3088737),(937,3481897),(938,3514709),(939,3547457),(940,25300713542),(941,1720444884228071486),(943,3252489),(944,213310356422684),(945,114852638899395477321293854),(946,217708402933788),(947,220457316237342),(948,222656205258780),(949,11437233557518980341782),(950,213860246470686),(951,869299194036461723),(952,217708537167902),(953,14905446649199556313122),(954,8301890620456887042072),(955,225324432140012057319794999319),(956,15053020601789232726050),(958,3219733),(959,3252501),(961,3186967),(963,3252503),(964,139654084771951),(965,75263934175138629668774024),(966,14228103265),(967,3449113),(968,3514649),(969,8892186428074263658665),(970,3186971),(971,1053962723623387284),(974,233103042428978),(980,3219749),(981,1121515067961516201),(984,3252519),(986,123159933780093),(987,3449129),(988,186922681532441),(989,3186987),(990,229254751731747),(991,1346600480524247074),(992,27771832019767212778682738855730255026156363653128),(994,227055728476210),(995,1711436585461309485),(999,8560329705973458780318),(1000,3449141),(1001,1121520016569147575),(1003,3547445),(1004,136905372786872),(1006,3449143),(1009,3547447),(1010,3383611),(1011,3416379),(1013,12618824985600273399832),(1014,3121467),(1016,23576414949485369715179550),(1017,824257148703932567),(1018,131954281685163),(1024,8634112169872106864802),(1025,3416411),(1027,3252549),(1030,3252551),(1034,3449161),(1035,3481929),(1036,3514697),(1037,405366852450582597),(1038,3219787),(1040,231453774987314),(1041,235302065684530),(1045,314458462168185858458455332745602156224658),(1046,3416405),(1047,76473745650161622579617944),(1048,3136252770294392307737),(1049,828762948695810071),(1051,37056611910404247012571990770710708360),(1053,3514711),(1055,229254751731762),(1056,596758434229889189845826666666),(1057,3219805),(1059,15906152610),(1060,1139516821147672730),(1061,2892119),(1064,3514721),(1065,3219821),(1067,105565331120166),(1068,34155954726159423440871465),(1069,13020618931),(1070,1035933475532488761),(1071,4169450608248899772489),(1073,3449191),(1074,3481959),(1076,13245014476742516326422),(1077,3121515),(1078,3416427),(1079,1017928977191755931),(1080,1058466322244468931),(1083,1121523314298650777),(1084,33854018603831621241389086),(1085,1396146674501730326),(1086,873798943896707223),(1089,3023201),(1090,193141618117389432094084808732),(1093,8670956121723435049160),(1094,1751943139087884311),(1095,136901613240344),(1096,14094366441083625750655),(1097,140202632290479),(1098,140202430914719),(1099,74962256293718162717081766),(1102,441397847418920985),(1103,9298240006267094999235),(1107,1062978719843754157),(1108,208915598770235),(1110,1720507014756221055),(1111,14630756449),(1113,8302021235850794844358),(1115,8302007725050905723032),(1116,3137905),(1117,15034171517),(1148,5030631862444790263005949436338296),(1174,628948804481619792116703568041),(1217,139103657533539),(1239,112161730027669),(1240,136355549855849),(1241,105565331071033),(1242,206716307120231),(1243,8523301092793580413097),(1244,1693419987928932408),(1245,65288746528717261354745992),(1246,129758144274627),(1247,4464580494080531169330),(1248,4612172440176251256852),(1249,215509513912350),(1250,2877989338365145890834),(1251,59485062437019034739545715265859993618),(1252,69823804997469932564807875),(1253,208915598770241),(1254,1720477324451766382),(1255,1148547112294301903),(1256,139104127639708),(1257,27649843304),(1258,72544183289042124493758522),(1259,3383607),(1260,8191340769758934417566),(1261,158883859677202),(1262,76775645036649804708970664),(1263,25692477869171840758489106),(1264,1058450378587398298),(1265,1062978719374139562),(1266,25233924121),(1267,1751946988720766997),(1268,1387163115082678308),(1269,216059135492124),(1270,2878034374362090684444),(1271,8670969634171584471212),(1274,4706091024657726794019588242030755),(1275,13020651699),(1276,139101912670395),(1277,1139541013624758459),(1278,120410684539026),(1279,14698569890),(1280,9187464953588077781155),(1281,129208120131762),(1282,382840057213935641),(1283,1148540515224240286),(1284,140202699612334),(1285,11364059124102127386674),(1286,93695551328666912121307177),(1287,11437260579666835947545),(1289,2941239),(1290,3800380596242677555223),(1291,4686036004053637849110),(1292,140201558532283),(1293,1040456323392299195),(1295,16980222155),(1296,76171182140350540895584410),(1297,76171182126845788119097406),(1298,113262651236539),(1299,314470019238834525277763551273),(1300,8560329705973794463902),(1301,129206173786275),(1302,14130498728526183063577),(1303,3383655),(1304,1387177408666730532),(1305,188023401308239),(1306,38387453520365542636445737),(1307,69825901248591),(1308,136903694753975),(1309,986394981894971547),(1310,136904768495799),(1311,113945095781774238230585369),(1312,3088753),(1313,4464607518978239905862),(1314,3383679),(1315,3137913),(1316,111225640025578958186094633),(1317,3481969),(1318,25703686200),(1319,139101912703165),(1320,27918278712),(1321,64383048409762013009870898),(1322,75264524646595421894131848),(1323,122060489269402),(1324,3416445),(1325,105564391481393),(1326,136905372475561),(1327,136904701386921),(1328,819738700568600635),(1329,1085497267669557424),(1330,869297544769233046),(1331,8892199942722040438944),(1332,136903493353625),(1333,210015244656719),(1334,227057674633295),(1335,131957099831405),(1336,36573585004459797275672607),(1337,3449209),(1338,2629943),(1339,972894631594926281),(1340,45943867113782327694999590),(1341,1121528812863299737),(1342,139104396091548),(1343,3416373),(1344,210015244394575),(1345,14094897809208430420000),(1346,19647332235249631397019684),(1347,136905372786904),(1348,113262516822174),(1349,23690469486),(1350,1044962122311065769),(1351,210015244574799),(1352,14094393464880949616712),(1353,508965588677836873),(1354,1121528813870399686),(1355,1585329197751541792),(1356,1414199006632304666),(1357,13208364209916567371849),(1358,1720514708115996782),(1359,3383639),(1360,3449175),(1361,69824491864126),(1362,14130777970944869097497),(1363,210015244263479),(1365,129208187412678),(1366,127558851780647),(1367,13208891165708055806055),(1368,4464580486933705687060),(1369,210015244214327),(1370,11437733460926311882802),(1371,25703686248),(1372,206716306726967),(1373,1085495067505189033),(1374,25233924161),(1375,8892371099300230848670),(1376,8892344075503443386521),(1377,140202632290487),(1378,1085495067438293168),(1379,9335106467319795900602),(1380,84627500849882925092773908),(1381,10330505466592283009044),(1382,140202699612343),(1383,16980517057),(1384,131954818482281),(1385,9408884439711967797417),(1386,1044962122311000227),(1387,70126220762173494508462216),(1388,70126220802705891154796680),(1389,762638771867976949217731805234),(1390,188023401234505),(1391,1040455772227027113),(1392,1387175210046152740),(1393,1441187618846335008),(1394,1387141124581466137),(1395,1396151622773956630),(1396,1148540515224346782),(1397,11806208971939237896224),(1398,1540276157235519513),(1399,11437801014920722440230),(1400,1139547609620979898),(1401,9371810782839703584831),(1402,1396151622572630038),(1403,1396151622572630041),(1404,26106028066),(1405,1693419987324444697),(1406,574474002033413915285594267811),(1407,111225344855152483302449200),(1408,111225344864161882050404425),(1409,11437274092115052650518),(1410,13208440772759567261766),(1411,544968544019054612),(1412,12987016787980630630425),(1413,1044962120432017571),(1414,1040455772025577635),(1415,58488303684595851873930635012559044633),(1416,9187302805307043135638),(1417,1080994218401947820),(1418,210015244656747),(1419,139098422157367),(1420,111225344864161882050142249),(1421,188021991727129),(1422,68312352435422232300568732),(1423,1693419985244192809),(1424,3088727),(1425,128658297348243),(1426,2810167),(1427,206716306726937),(1428,111228259710937055728861288),(1429,4685954937063872184382),(1430,3137847),(1431,4685765759488022167590),(1432,108205576227017358930927714),(1433,11363577186163091603481),(1434,1085496717980836042),(1435,2089023),(1436,1387177409069375524),(1437,140202632011931),(1438,34156102475776039628357682),(1439,38387564232380474274357321),(1440,188022595706905),(1441,767553957074780194301421215794),(1442,72846340929951188660002991),(1443,36574175502958530512158776),(1444,572019281995907145),(1445,228706539601976),(1446,22952861778),(1447,572023680109363256),(1448,188023401308233),(1449,1044962122310951075),(1450,24093122670),(1451,8338874179505261658258),(1452,25301082222),(1453,69827109437544),(1454,8855491124150649929880),(1455,38387342844427242813669446),(1456,4058752127208774058057),(1457,124258908389563),(1458,837767947586076827),(1459,71032767728592055201939643),(1460,9408839390521487474870),(1461,23019380846),(1462,124258908332215),(1463,855786745819873430),(1464,111225344855152482161532969),(1465,13245041498890372005926),(1466,65288783480752204265234568),(1467,9408681751339450286230),(1468,1387141674538827812),(1469,23576045938027306682605586),(1470,53881573261362),(1471,1139543212782231701),(1472,8043757814362546061384),(1473,128656686538949),(1474,1017928977594400950),(1475,1085497268139466953),(1476,12483739699),(1477,17114292399),(1478,8560329694978141315230),(1479,125732085710593518691868713),(1480,1121528814205935817),(1481,124259512311955),(1482,112712828297402),(1483,188021991940175),(1484,4169401056555820343321),(1485,72846488539929276753395888),(1486,210015244181535),(1487,66527366291478),(1488,66525151559702),(1489,1148538315328676014),(1490,128657827389637),(1491,131957302050973),(1492,1040435979809480854),(1493,1720480622986649659),(1494,11585127268431583174682),(1495,8523251547150365376681),(1496,167680758104094),(1497,1085495068646252720),(1499,119860995194963),(1500,11363577188362114859033),(1501,139104395944149),(1502,8744801627218759721096),(1503,14094456518576549920950),(1504,1058450378654703779),(1505,210015244607591),(1506,51177569990189324513067382286535868444),(1508,4685981960860928376880),(1509,855787295844130979),(1510,1400997),(1512,14462756321575989264414),(1513,136902687924377),(1514,188020179755033),(1515,1040426083265339557),(1516,16980123835),(1517,3121495),(1518,38486598271001),(1519,999919527893885087),(1520,132506722082992),(1521,136905372803144),(1522,1711436585461702716),(1523,6936818042713255731354),(1524,22951977030),(1525,7158192487895150117023),(1526,1387141674337452061),(1527,11363757330148186365977),(1528,207266465587307),(1529,812186592599899358982828531720),(1530,1040445327000658083),(1531,1067481766225600674),(1532,500914421684384457403976454189630320001052),(1533,11363464596172407447597),(1534,132507057873052),(1535,41875205364559316268780688855344005267),(1536,69827109437496),(1537,65289410679062857581273236),(1538,28253823032),(1539,563016481123041336),(1540,170428463505433),(1541,9372081028507649966262),(1542,1085495068512084144),(1543,65289410679062857581273238),(1544,138552223989949),(1545,11806353092076257116185),(1546,1040437629345521833),(1547,136347026006057),(1548,3800475159739217780754),(1549,129208120066218),(1550,127558852403363),(1551,127558852591811),(1552,122607761547410),(1553,65289853509026811628535944),(1554,122605748281490),(1555,129206912049330),(1556,1720480623255535743),(1557,127008828047506),(1558,15504007314),(1559,1004404981955256466),(1560,1080992568865448047),(1561,1144019870682701883),(1562,126458804101314),(1563,7464520996143164419003312824131608),(1564,8338932739496235008195),(1565,1085494518957547718),(1566,8670987650768714547362),(1567,1085496717980811420),(1568,1085496715363246236),(1569,127006881996963),(1570,89464975092337560468619289),(1571,188021186420761),(1572,129205368479907),(1573,96718677547955176495046704),(1574,8560293671679284551816),(1575,767559398163359709213340688439),(1576,11437260581316170539046),(1577,100066833408057),(1578,105565599555647),(1579,4259921471596003675859214136000913959345684504),(1580,105564391546937),(1581,3578961118364252430361),(1582,22951976982),(1583,14630527061),(1584,15034171477),(1585,15034171604),(1586,11275280441),(1587,7017939052736485233372188291481618),(1588,22971951954095916701679640),(1589,2072685),(1590,4706091024657837533041822113685666),(1591,129207314702514),(1592,69520245219352135603650710),(1593,153387106943006),(1594,855786745484386458),(1595,16980467905),(1596,136904768413849),(1597,15033131093),(1598,136903694753945),(1599,1720504262822486143),(1600,2804229396314603143186),(1601,136904701575369),(1603,111225861386504544165683241),(1604,136903493427353),(1605,102266125508775),(1606,27505866598602031528951835),(1607,855786745887121574),(1608,136903493345433),(1609,7859159740101682217107),(1610,25233924137),(1611,1022421581367271574),(1612,38386272807148185243189276),(1613,579413369261873683508621492378),(1615,11437553315291949621270),(1616,11806425149670295035945),(1617,4685981961960238669897),(1618,3137857),(1619,4685909879624370192409),(1621,22951403539),(1622,314474552046647362073450242092),(1623,108203546810446375008264233),(1624,96718234970215894344867865),(1625,49187399129987718734583328971937882120),(1626,1387144422713827369),(1627,1387141124581597225),(1628,96718530190178667869995049),(1629,572019279445581865),(1630,572023680512360504),(1631,31132717844412317951049746),(1632,1878054926790713394),(1633,1878059874593038386),(1634,8744603470484557111450),(1635,109962438058089),(1636,959373384130699413),(1637,1143997876691984407),(1638,213860716535842),(1639,1387175209643384873),(1640,216060545114156),(1641,1085491219751575712),(1642,70126184012814281074090120),(1643,12885893177),(1644,72846340934460285912662152),(1645,5030532815756483130286617228656788),(1646,210022828949631),(1647,227055728476219),(1648,139101442908347),(1649,11363577191111296696349),(1650,1387155418434175005),(1651,231453775011890),(1652,11806353092076055756831),(1653,22951927830),(1654,16980467868),(1655,13624737991),(1656,49186790657699912006230327920691535896),(1658,136904701452441),(1659,14094393462681389490235),(1660,2072637),(1661,128651384201327),(1662,131957099847791),(1663,3579051199152020357150),(1664,25301082174),(1665,188023938105423),(1666,9371954912322102182040),(1667,15033409621),(1668,7748692595648568696181492071866393),(1669,12101532540046328537096),(1670,1765480878152605755),(1671,4132561623149539852316),(1672,16980156603),(1673,114859537981652103437107245),(1674,1139547609620979909),(1675,2804202359321729925138),(1676,6247170344760175767050931683950610),(1678,129758144512043),(1679,4686035991409254162457),(1680,1387175208435343380),(1681,16980222149),(1682,139103993036956),(1683,2629947),(1684,10403119253),(1685,127556637245542),(1686,188023132799043),(1687,10330856755609085313032),(1688,1040455772025577647),(1689,1058466322579734674),(1690,193520556679200),(1691,120410617757855),(1692,1022439721631121555),(1693,99135754459968184181399577),(1694,128656149364835),(1695,8560329705973458854034),(1696,129206710657187),(1697,129206710624419),(1698,1058461374173601938),(1699,93696436758871651297673241),(1700,1040456322787778709),(1701,1585329197751541789),(1702,11806353092076257107993),(1703,11806488217657465593881),(1704,6652887866916313291424590444331016),(1705,986394983841153183),(1706,124259512279187),(1707,1085495067505320111),(1708,1053954476615459010),(1709,8892199941622730186912),(1710,117112149917858),(1711,7139648368359023579593432790958105),(1712,11806780968128066576409),(1713,210015244263483),(1714,11806488226453558616105),(1715,12027736557651680100423),(1716,22951927878),(1717,126452360945775),(1718,131956831412335),(1719,11363577188362114899993),(1720,2810185),(1721,164382088986652),(1722,170980635459634),(1723,22951796803),(1724,22952861781),(1725,4685752250888230420500),(1726,120411020501140),(1727,1414199006632304682),(1728,22951829571),(1729,29319255323512129057988617),(1730,6653199870123044589747131191427126),(1731,3800349060048760324114),(1732,623994323835375603601286430844),(1733,13624737989),(1734,1711436581904424997),(1735,213313645191212),(1736,111225344855152482161369129),(1737,14316384837784073674811),(1738,1860047126223708230),(1739,13209409048328719360073),(1740,1013431976446140569),(1741,1080967826297438376),(1742,140202699612353),(1744,572010483352559641),(1745,12654934865557425012774),(1746,1878059875398467634),(1747,15827716289542089785363),(1748,1720444884227596335),(1749,1720444884227678255),(1750,136904298897592),(1751,1144046262452797640),(1752,210022425419889),(1753,83419239239165634297397269),(1754,31435871780657390866972694),(1755,25300738118),(1756,138554371817629),(1757,983018086744087238368238649385),(1758,1008928924963709084),(1759,120410819125402),(1761,1121515067961442473),(1762,9187528014427953094850),(1763,9187519004479919243430),(1765,13208377722364784074825),(1766,9187564043776003137712),(1767,96718234826097957422948393),(1768,136903493492920),(1769,136903694557337),(1770,17114603727),(1771,1004406083547381919),(1772,93696436785893249061896230),(1773,1062978720179380399),(1774,115463853326510728799469615),(1775,563016481123033144),(1776,1121523865665151129),(1777,544982288182951961),(1778,210015244214303),(1779,9334921800491271078058),(1780,544989436686303282),(1781,140202833617055),(1782,188021991727135),(1783,15975132599651529965590),(1784,544992735221301270),(1785,1751970081485447198),(1786,616564568016525613482655465634),(1787,70126220951324128967983266),(1788,1121528811856863385),(1789,75264524651098472839561368),(1790,1121523315305283753),(1791,544992736429359177),(1792,188021991923785),(1793,579413671530262612657850040474),(1794,11806479192865823457328),(1795,1148547112294113455),(1796,8670825501388973662362),(1797,127558852329571),(1798,96725429056287803458338861),(1800,17114341559),(1801,855784546460942375),(1802,68009198652322638539915417),(1803,3121473),(1804,37783101322573159686742057),(1805,1080969476504428716),(1806,210015244001311),(1807,140202430939310),(1808,218259971137554),(1810,17114292407),(1811,115464812557233350773448780),(1812,1085497268139466959),(1813,1085497268139327537),(1814,1720444883825385534),(1815,1085494518957400233),(1816,10403119255),(1817,1121528812863496361),(1818,136904701649097),(1819,136904768757961),(1820,136905372737737),(1821,7121298996997744017558),(1822,1720444884026400799),(1823,129208120033446),(1824,869299193499590805),(1825,851282594758877330),(1826,544992736093814834),(1827,8006846305221964112018),(1828,130305551278274),(1829,34155032438498081972142108),(1830,616564567499791583493427069064),(1831,76171182126845788119433276),(1832,103914050592914),(1833,1396151622773956646),(1834,552187453995357348646880526488),(1835,17114341551),(1836,9187559518733213884475),(1837,1044962122311000233),(1838,1085491220154327241),(1839,16980517051),(1840,12618608874397388030034),(1842,945889565199456730109268525122),(1843,1062978718233223331),(1844,11843088951487737774122),(1845,136904768413865),(1846,136905372393641),(1847,1085497268139204777),(1848,227057674887247),(1849,57430913249739798144680103),(1850,572011034853228594),(1851,15347970323293260890137),(1852,29621708125840470060711961),(1853,130307363242181),(1854,124808261599429),(1855,120410080764051),(1856,1040455772025577641),(1857,9187528014428355731650),(1858,74961665934850261261656211),(1859,8892344072204908503199),(1860,1878069767848624157),(1861,986391685037899923),(1862,792358093870198121375482757176),(1863,1040455773703495846),(1865,6490965352094321722996128225886240),(1866,206716307120201),(1867,129207516225731),(1868,11437553318590417354777),(1869,1711436585125814331),(1870,8523265061247782371497),(1871,188021991530521),(1872,11363577188362517512217),(1873,1720444884227645487),(1874,4686035991409254129689),(1876,42206883551859567470766568871793246362),(1877,7969714099905478328343),(1878,1121523865665069209),(1879,188021991792671),(1880,1720563082667376671),(1881,3542180232303286255637),(1883,115465993148854618477428783),(1884,230905965191223),(1886,16980517099),(1887,68310876623829394643009699),(1888,11806407135271382786080),(1889,107212853936277),(1890,628949711139100023239059439803),(1891,972894631192232084),(1892,113263121064099),(1893,17114341563),(1894,846779546229661850),(1895,1062978719843836067),(1896,986405429872664729),(1897,15348010855689907126297),(1898,819753550150434983),(1899,1387155418501275673),(1900,563009331009093652),(1901,878304192523108507),(1902,89620667891861),(1904,129758144454851),(1905,8560262141533687939208),(1906,1612350796187099209),(1907,123156577640507),(1908,72845197051658138817970329),(1909,70125113998057619821199513),(1910,1080988168939872365),(1911,17114259631),(1912,31133455799755205266300978),(1913,140203504918715),(1914,1135012671898615957),(1915,842274297670394025),(1916,4464580486933705687065),(1917,8855491124150649479272),(1918,102265051635863),(1919,100066832949305),(1921,8670956116225205797063),(1922,1058466322580046023),(1924,123710025195694),(1925,1004412131129745566),(1926,228706942304318),(1927,4685968444562810060850),(1928,1044962122311065775),(1929,4686036005156035239995),(1930,864788446912536744),(1931,123159329726664),(1932,11364059124102127386683),(1933,8523323606392395554974),(1934,140201558548671),(1935,111225344864161882050404431),(1936,8892393620597372346543),(1938,1121523315976249510),(1939,136905372663977),(1940,122608969900226),(1941,140203505017057),(1942,108202661326181395658629161),(1943,210022828073063),(1944,8707912661915106189522),(1945,63475763668198435427893396),(1946,1697962625118216300),(1947,124830446366334613743075387),(1949,1139539913508995228),(1950,4612231016109069262903),(1951,17114579007),(1952,1445724207110955067),(1954,1067477920552427668),(1955,9408897943914652590238),(1956,1387144423384752147),(1957,12684927138),(1958,36574175471427834085908539),(1959,1044962121036144806),(1960,1085494517682479270),(1961,188023401259081),(1963,126455112474729),(1964,117111478493331),(1965,71032583243129772234465454),(1967,36574175489444981374459963),(1968,17114603713),(1969,9335065933273680584890),(1970,140202632208559),(1971,136905372639433),(1972,1121513418693992617),(1974,1121515067961319577),(1975,64078676821784238590795835),(1976,28186763326),(1977,8523224525002509721750),(1978,17114341535),(1979,869297544701878422),(1980,53881774587954),(1981,8560095491302897246344),(1982,8892393620597372215465),(1983,140202632241335),(1984,5030592242923662081461603888447636),(1985,1013427028240834708),(1986,114912388505794),(1987,75263897389753368799879353),(1988,1085497266528444587),(1989,161083554103324),(1990,8892375593003649450152),(1991,1085497266528575663),(1992,1148547112294269115),(1993,869298094726373530),(1994,8523265057399156056214),(1995,113262516986039),(1996,11806479192865823457312),(1997,7010591510958125162646),(1998,1148531167496429742),(1999,7010587004609718722710),(2000,1693479915003781176),(2001,4612172442925231693850),(2002,63475763726756775992746132),(2003,8634080632029593223327),(2004,1414199006430838810),(2005,1053962723623739546),(2006,72846303896839356083912840),(2007,1013428677173092512),(2008,13208350699117684842537),(2010,138552223965370),(2011,12215083159),(2012,58035449946521208748359848),(2013,842270998262964375),(2014,3542180232303621799964),(2015,8892389109851255054537),(2016,1116998269093740605),(2017,111225344864161882050142255),(2018,15034122365),(2019,16913268948),(2020,17114554575),(2021,25637666878),(2022,127007687327907),(2023,69827109388350),(2024,116560715472954),(2026,8191340772507377950882),(2027,210018935758913),(2028,1053968770869780564),(2029,1135043460573331576),(2030,210019607298175),(2031,1878129702909657138),(2032,70730646814520908402647144),(2033,1053968771340230803),(2034,15705358435),(2035,1144042963648446502),(2036,986399381552259228),(2037,1693459024282853480),(2038,13208440772759567261769),(2039,128658296529007),(2040,932350688801276086),(2041,13208922725546103660648),(2044,12214804537),(2045,75264192569183745544298681),(2046,127007687491747),(2047,1693419987324641335),(2049,1080969471201878075),(2050,139653010636968),(2051,1062978719843868847),(2053,1058466322848170138),(2054,227066198753383),(2057,1062978718501462174),(2058,1711499815500619836),(2060,12483272765),(2061,208919692550252),(2062,1711499815501119613),(2063,4464494907544125718553),(2064,138554573144173),(2065,7084387493899240202298),(2067,812158187270879423639772069956),(2068,127007687401635),(2069,563016481123082296),(2070,12885925949),(2073,864760955832991806),(2074,1414166021283471386),(2075,16980467899),(2076,1013432526403387566),(2077,207270828228735),(2078,136352328237113),(2081,13208377722364716572713),(2082,986394983572717723),(2083,986399382089195682),(2085,13209012799739688190056),(2086,14094393464880413196415),(2087,7010587004609718722715),(2088,113263121064133),(2089,8634076146023964197061),(2091,12618608884295005782070),(2092,999919527893991621),(2093,13208332681418627276841),(2094,106663500767381),(2095,1144014369366941753),(2096,1058467972921122978),(2097,94909827262544455701856282),(2098,7261696920056801952941164018335840),(2099,8855473085557985108026),(2100,9372063014105919062136),(2101,1135012671898558620),(2102,986391134409572499),(2103,100065759666233),(2104,108208159095515029616263292),(2105,837753097467387927),(2106,9372026969915737309268),(2107,76171182140350540895723674),(2108,1040455772025512107),(2110,8634125685620267983034),(2111,17114472655),(2112,9298023806540771590248),(2113,8707732500335073534116),(2114,1135037411111706780),(2115,105565600006207),(2117,873802793596797078),(2118,9298240005715526623336),(2119,1085497266528592047),(2120,8633941019887630368831),(2121,8634112164370051965032),(2123,864793391425626170),(2124,102266796236863),(2125,136903694819497),(2128,207273647194239),(2129,1053968765165707368),(2131,55617340003330373889319048),(2132,210019607330943),(2133,207270828261503),(2134,864793391560335464),(2137,8523251546600273993878),(2138,846782119736663510583834017810),(2139,8707921661966058504338),(2140,1085480772847411358),(2141,11364014071061745647636),(2142,11585375003244795224090),(2144,959373384130732181),(2145,1058466322848374947),(2147,106664641708181),(2148,12684951717),(2149,25637666926),(2150,986403780672569493),(2151,8707921660866546860178),(2152,7859231816388424515733),(2153,6490896017779829669019916712968252),(2154,986407079945781434),(2156,52177918696913520918137652931048202258),(2157,9408893440315293737114),(2158,120410819084442),(2159,1139542662825083037),(2160,1013430326641901727),(2161,139652204838995),(2163,1080990367829262441),(2165,71637525696215513090637978),(2166,1080966176425631856),(2168,75264229467173292560801948),(2169,8634062631925674623125),(2170,131953878958207),(2171,139654084378792),(2173,1121523865665396945),(2174,8080619770170916159637),(2175,8523251547150365376687),(2177,67405695067783848804106410),(2178,1720514711740301542),(2179,8707921675710759395486),(2181,140201558466718),(2182,105561639608375),(2184,918840439406518426),(2185,1711436585461702721),(2186,1022421581300023446),(2187,1490995),(2188,229260389007442),(2189,6715159835566370603064),(2190,213313645092908),(2191,1135029716342440143),(2193,139103120875733),(2194,229254751731767),(2195,105563922063512),(2196,14094897809208430428191),(2199,1121515067961434281),(2200,846779545692692634),(2202,8301904131263286288537),(2203,1062978719373877406),(2204,544992736429383753),(2205,8892389109847899226268),(2206,120411020501188),(2208,544992184660123679),(2209,71032730672951778725888163),(2210,959382182841319577),(2211,8634062631925674344597),(2212,2804229396314603225116),(2213,72846340749794557503545480),(2214,864760955564572776),(2215,8080633286467692036282),(2216,10625756950164750401559),(2217,17114603739),(2219,17114554555),(2220,17114554561),(2221,11363577185613335789593),(2222,17114448059),(2223,8634112170971081154664),(2225,140202699612347),(2226,7121298993149453271193),(2228,1085480771773603998),(2229,84633072379160258322825236),(2230,1013431975909269661),(2231,11437846116895210397755),(2232,1053955576194228371),(2233,15237965477962832216123),(2235,767593552125670840301001302066),(2236,1053955576127045789),(2237,138554573168797),(2238,34155770335282628991082537),(2239,255045269800963724391762772009),(2240,139653682085999),(2242,136904298651801),(2243,139654083764327),(2244,72544035543945052127821949),(2245,9335174021314206458043),(2247,127006882062499),(2249,136905372278937),(2250,92367500353595),(2251,1121523865060974745),(2253,767580858404659458988239634470),(2254,1523763),(2255,105563317280823),(2256,132506721845357),(2257,123157785935999),(2258,8670956105777898872990),(2259,136904768757913),(2260,1121523865664954521),(2261,8264898011888731611232),(2262,9187559539076863951001),(2263,16913268821),(2264,616562149869648404303962366110),(2266,56631426048050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2304538 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184a308cb6d0381 0x27fc636499f88a6 0x2d8a4f8c077019a 0x27c434c80b11392) (w 0x27fc04d83e92316 0x28044e4c077019a 0x175c061801a93e3 0x114428287110916)) (q (w 0x1e241f040c38ad2 0x2b441a69021131a 0xf345e580c307c3 0x462c30a81b1037a) (w 0x3341f48039006e 0x272400580770136 0x6c61f08bca8187 0x3942c085030055))) (q (q (w 0xacc1a183450412 0x161c271861c87c3 0xf8486481810672 0x18f415983cd0362) (w 0x1a640058e830c76 0x27c48c583e90186 0x33401b80391392 0x43c20d8c0770136)) (q (w 0x6f4647918f09be 0x72e0e587288673 0x269c4a18e1911f9 0x1e244c690210396) (w 0x161c0728339070a 0xfa48c581b117ea 0x2724061863d0c3e 0x30e03b809b019a)))) (q (q (q (w 0x1ada0d8c49f0a05 0x6c401541cb8856 0xf94122834901ca 0x10d434c81cb07be) (w 0x1c2c0b781770ad2 0x2c03b86150e1a 0xdbc1f0416f8566 0x302447141b18362)) (q (w 0x302446b41cb922e 0xf7e3ee83399216 0x263c67d8729117e 0xe141d4878b1312) (w 0x3a0c34c801f0362 0x30c52f816f0c76 0x462c4e4800b13e2 0x26c06683e9006e))) (q (q (w 0xb1c89340c380ee 0x176c2ea85870ada 0x18d4284842b0dd2 0x26c03b80cd0186) (w 0x3aa204dc0771436 0x1be44ff857d037a 0x3b52061c039006e 0x18f406186fb16da)) (q (w 0xe474784e70c26 0x1852061c09b00ee 0x29145df40cd84be 0x96c30a416f9156) (w 0xb1e64d834a8363 0x4c45ff43e193ee 0x12bc69b43e9825e 0x3ac1f4800d0857))))) (q (q (q (q (w 0x26340b7871a886b 0x12bc83b85ac82df 0x376c10986750afe 0x26c76290390917) (w 0x26a281c0770186 0x302a2c0c0c30b86 0x140c04d85811f4e 0x122c21a803a8a07)) (q (w 0x1dc061809b0a06 0x27fc21ac0772052 0x160622a8c428a07 0x83c1a58a290c76) (w 0x5dc6e345ad8076 0x140c2d681310696 0x10d437c85350afa 0x10d6061809b00ee))) (q (q (w 0x27e419b84a30b11 0x2e4c37d800d0e3e 0x1ade20a8d368a07 0x1dc5c9800d0c26) (w 0x37d247ec4350a06 0xd400688fd0d6e 0x10d45c98b6d0a06 0x10d65c989fd00ee)) (q (w 0x4c44fa8dc51055 0xacc7e6857d0b5a 0x30c5c984350016 0x184a061c09b00ee) (w 0x6c46e6443589ce 0x18d421a803b0b86 0x1dc54a80c28a07 0x3ac1f4800d0d6e)))) (q (q (q (w 0x27fc72f809b0a06 0x24521f4c0770186 0x154a281c9410726 0x4c44fa46b7906a) (w 0xfa41598c1d0076 0x1dc0618635086a 0x21bc2c440c38136 0xfe42e7870a87d3)) (q (w 0x342e1841507d2 0x48c0d886130186 0x10d4514803b019a 0x12121f4c0770136) (w 0x432418d81f708e6 0xd0c2bf836f0d32 0xacc78d81bb0696 0x184c06183e90016))) (q (q (w 0xec06681230362 0x1dc04d84351452 0x6ec37c91028377 0x10d401d8a29019a) (w 0x5c20ddc09b00ee 0x41e420f857f0946 0x2f244c743e98756 0xfe44c48267130e)) (q (w 0x133c2e886fb066e 0x10542c480e50056 0x2c4810861f07d2 0xec1d581bb0d32) (w 0x30c03b809b0b5e 0x115483c8122866f 0xeac8418337001a 0x30c04d85af0076)))))) (q (q (q (q (q (w 0x18f40c886990c76 0x40a47e380770376 0x447c2d6419180ee 0x14d429b857d001a) (w 0x26c03b81910df2 0xea0c8c0c317b2 0x3a3a0ddc4350916 0x31dc245863d0c22)) (q (w 0x31dc0dd848b0076 0x1dc04d80c30322 0x26c03b848b234a 0x6ee061819118ee) (w 0x1dc2d785ad13fd 0xcde2be85350df2 0xcdc00690c30b85 0x6440dd85350a6e))) (q (q (w 0x16cc7e341918136 0x26c0c880c317b2 0x2f842e8835a8323 0x40e40ddc2890dd2) (w 0x26c21a85c3086a 0x30c03b81910c6a 0xeae60e803a866f 0x113c5438f870e19)) (q (w 0x18d400581c10c32 0xf8601a83e087d3 0x2db41f4843515fa 0x3ac0988635125a) (w 0xcdc01a809b0b66 0xfa603b80c30322 0x2db41f489e11bed 0x24b409880eb006a)))) (q (q (q (w 0x1dc0c886350186 0x30e04d83370b66 0x30c37c89f513fd 0x18d421a83370262) (w 0x30e04d80770322 0x186c006825f0245 0x11540c8cb8d0076 0x17c404d85af1c6e)) (q (w 0xcde03b80c30be6 0xe41f4d06d0019 0x30c2f985f10322 0x139c2e1419180ee) (w 0x64604d83370322 0x27e4239ca1f1cfd 0x1214810816e890b 0x1dc06185ef069a))) (q (q (w 0x30b4076803b1d9a 0x16bc03b80c30dee 0x70c091416f8136 0xec24283bb1822) (w 0x30b4076803b1d9a 0x1bdc04d85af02de 0x1dc06185ef0be2 0x70e1e682c682df)) (q (w 0x30c31e85ef13b9 0x6440b780770c76 0xec03d805e82df 0x1e2c04c8c2d01da) (w 0x297c19b863b003e 0x1bd404d85af2362 0x5bc03b80c30dee 0xdc45fb8e8a80bf))))) (q (q (q (q (w 0x17040068fc70e3a 0x17bc2f985f10136 0x1dc02f816f0186 0x1dc61680c280bf) (w 0x48c12c86e880f7 0x16bc344807b0076 0x26c02f863521f6 0x6ec784407b80ee)) (q (w 0x17c31a809b00f6 0x17040e1407b80ee 0x1bdc04d8c2d01da 0x1dc06185ef0be6) (w 0x7047a8412380f6 0xc742e185c10ae6 0x48c52e870d0e16 0x30c2f9809b00f6))) (q (q (w 0x1ee03b805f0c6a 0x1154091c1bf0c35 0x26c2d78e371e12 0x17c31a80c30be2) (w 0xfa202fc07b00ee 0x17cc2f8809b0b82 0x17e02f80770186 0x17c075813107c1)) (q (w 0x30c2f885f30bde 0x1cea02fc0770136 0x1ccc02f407b8782 0x30e2278c1e8137) (w 0x2ba404d416f801a 0x160401d409b80be 0x225404d41918016 0x1154309409b80be)))) (q (q (q (w 0x21c4348f2c8377 0x70e22181a105e6 0x70c22186ed15d9 0xfa634c80b0866f) (w 0x121629790db0935 0x1532245c5632135 0x14bc38f8d151ca2 0x15f668a913c899f)) (q (w 0x1c2c38786470641 0x45645ae85630b5b 0x43cc2a245c1878a 0xf042e085671afa) (w 0x414a2e0c52f0e6a 0x173e29782c50b62 0x45e2308ce7b0161 0x15348668075083a))) (q (q (w 0x184459186898a5e 0x239c0e189008f17 0x20ae49c88cd125e 0x144c2a684c32199) (w 0x137429786e70162 0x242c054892090d3 0x1d2437c97711ae 0x36e45b2848500a6)) (q (w 0x14bc3c586fb10d2 0x1cd412e84dd006a 0x17045dd8f671716 0x159c83e40758b9e) (w 0x1cd412e84dd00ea 0x173c2e08f671716 0x1cd42dd83c880eb 0x1d48ac84858e66))))))) (q (q (q (q (q (q (w 0xb3c53a8f988b83 0x1d45d185c08b9f 0x3e7456687368b83 0x374a03ac0750b82) (w 0x3f2403a45c18ace 0x362c73d867480eb 0x24642a8882a8f17 0x159c5c4886f1272)) (q (w 0x1e2c2a2854d00c2 0x1214130825d1082 0x3f245dd91590a5e 0x1ccc2d88f670e6a) (w 0x455c3998acd00ea 0x190c8b484dc890b 0x1ccc2dd85b1090a 0x19c2242cfc91ece))) (q (q (w 0x36222a8cd8b0f16 0x45642428af12312 0x281a242c0751de6 0x387c7778733078e) (w 0x1216242882b9dde 0x3dec0b98e4d0a89 0x17dc80986fb0f16 0x1e2c2a241738a5e)) (q (w 0x2106297888b0ce2 0x21a62a6806110dd 0x90401489e30866 0x14bc38481f30326) (w 0x222e00e848500ea 0x64c12080b110d1 0x14bc445870d03de 0x16c4420801d090a)))) (q (q (q (w 0x98412e801d02e6 0xf242428ff11512 0x24dc03a91590b76 0x316c4704173a2b2) (w 0x24ac4a08981122a 0x121424581729083 0x1ccc39a84850b82 0x21a642585ca82e7)) (q (w 0x74203acef300e9 0x3bbc18a870d1412 0x1d6242807502e6 0x311a0b9c3e70a45) (w 0x22c452c8aa11da6 0x15146c590d483a3 0x12162dc8f9087cf 0x1ae42c585f52089))) (q (q (w 0x393a291c5b9095a 0x14bc291458ba05a 0x169457c87608a47 0x183c16e46b99b4a) (w 0x22561578fcc9117 0x1c3247ec3c52165 0x159c2a249178c7a 0x17c4794492d8a5e)) (q (w 0xba476c49c98c36 0x21bc48c8901119a 0xe14420854d00c2 0x14bc57887352042) (w 0x455c6d6882b22b2 0x17c422a4841925a 0x1d43ec8840925b 0x21be43789369083))))) (q (q (q (q (w 0x278e2a689dd80c2 0x3f524f8c13f11ad 0x210403a902922c6 0x2bc41f449f38a5e) (w 0x1d43ec89f30e1a 0x18f438543e99082 0x98c4e48a289083 0x1ccc39a85bb0792)) (q (w 0x456438489c99f92 0x455c1f4882b00ea 0x27d60da861a93e7 0x27ce29789f30a89) (w 0x184a4fec6351391 0x3f2473f9051185a 0x27cc6c583e90e12 0x2c430943e980ea))) (q (q (w 0x281e61586129403 0x28460588d150d31 0x16e48288e7f140d 0x14bc03a90291b16) (w 0x14bc82c89f31422 0x1d41f48a8713e6 0x1d48ac89c887d3 0x27cc50883e91056)) (q (w 0x2c2f88b569393 0x27f44e449f38012 0x20ac03a915907d2 0x27262dc81ba87d3) (w 0x148c0068a091eb5 0x280c6a08e07056a 0x34ca291c0750a5e 0x6442a690cd00a6)))) (q (q (q (w 0x14bc50185b90b76 0x27f61f4852300ea 0x184c7fe82631be9 0x2da474b84551c7e) (w 0x19ba503c5ef0e76 0xec82890790f16 0x281c2dc85bb13fa 0x20ac1f485ef0a46)) (q (w 0xfa603a91590a5e 0xfa42b18c8300e9 0xfa61b1817c80eb 0x148e4c6902d2175) (w 0x26cc381889b14fe 0x17c437d829b1316 0x1842ba806f001a 0x1e2e297849b0a8a))) (q (q (w 0x1512415c5f1133d 0x10548a7499f9d0a 0x7a42978f29081a 0x126a4fed15700ea) (w 0x41f40068a079d0a 0x1d44fe85f10c22 0x16ec0c885b122ae 0x16e42dd803b0b72)) (q (w 0x121c206914e8c23 0x455c29789c90c26 0x2a2439a49c98c22 0x17c422a861b13fb) (w 0x18442dc85bb1392 0x24b6496861a8c23 0x336a4e4c1b50c2a 0x151c07785750202)))))) (q (q (q (q (q (w 0x187420a90cd0b12 0x3bbc39a8c2104c6 0x16ec8ab852f1cae 0x18442f880090c72) (w 0x3ba30ec0750b62 0x18740588fab1b72 0x2eec2dd91570012 0x281c83e461d8c22)) (q (w 0x3403a85b122ae 0x16e42dd81910c3a 0x281c72480b0940f 0x31230eca090c3a) (w 0x3edc19185750202 0x10340df854701de 0x307c30a90cd0b12 0x14bc00485f1090e))) (q (q (w 0x132437240c5803e 0x6fc3c584331c92 0x31422a861b04b6 0x2eec4e4819122ae) (w 0xec72b80750b62 0x18442dd85b90c3a 0x252c5808976818b 0x1cca243c98904b7)) (q (w 0x76c12240c5818a 0x1c0a0edc28b07e6 0x184653982459ff2 0x1c0a30ec62d1295) (w 0x7a430943098612 0x19d4130873483d3 0x27f471f478b8bde 0x28243c584af08aa)))) (q (q (q (w 0x1ccc06285b90b76 0x226c52c901a818b 0x2632122c98d048a 0x26523c5cc53180e) (w 0x26744bf89a310be 0x3b944c349fd92a6 0x21944c289891296 0x40844fe86ff1142)) (q (w 0xd3c17e8a5293fb 0x21941408a07853e 0x262c37f89d51142 0x1d4297865b1362) (w 0x41c2508d163018a 0x228452c88651152 0x262c37f89d51136 0x3144d88a112042))) (q (q (w 0x30ba508d16300ea 0x17602e8e4321be 0x10924fec9b113f9 0x1744fe4425974e) (w 0x31403a8a111f56 0x1768b185b10b76 0x265a4fec359132d 0xd0a508c9391e7a)) (q (w 0xacc01d820f1432 0x253c82d88f49437 0x9043724a1d9322 0x274a0fcc28d03f2) (w 0x1a044c349d39b2a 0x27403687810e96 0x3f402185470aea 0x20fc260852300c2))))) (q (q (q (q (w 0x1c0c44d8f3514fe 0x3f9429d8b891366 0xa7c17e83e88a47 0x252c49b89210c4e) (w 0x1e0c6c74a75930a 0x377c538808d0d02 0x40b45cf82fd007e 0x252c4bb89371242)) (q (w 0x15d404e8987130a 0xb0c53a80610a8e 0xcba291c98d0a46 0x3a6c56e86570de2) (w 0x29643f38a9f1b2a 0xd4c37f889b1132 0x24dc49084430c4e 0x26344c2894b130e))) (q (q (w 0x14bc2918fab019e 0x2eec03a85b1018a 0xea291d16300ba 0x16e42918657968a) (w 0x1d415485b10b76 0x1d44c5805d018a 0x148e09d8e4a80bb 0x252a02ec05d0e65)) (q (w 0x281c49547838c4e 0x349c6094a079282 0x189c4a84a75a0c6 0x15846cc4a958c42) (w 0x2ba66c289109553 0x22c37684d5138d 0x2b742338d950092 0x205c2218b9f1b02)))) (q (q (q (w 0x226454f88a110ca 0x2ba426ac6270dfe 0x189c37f88a1102e 0x1cc4e890ce938f) (w 0x362c24d4afd80de 0x2744082810b0b12 0x174297871d0e3e 0x2844777890c9647)) (q (w 0x28464c989230076 0x82a5aec52f229d 0x1cc79a802b0cee 0x14bc24d8a0700de) (w 0x189c37f845910e2 0x12145088b5d094e 0x3142dc85bb1646 0x3bbc481420b80ba))) (q (q (w 0x24bc48d803b1e7a 0x15124a8c95112aa 0x2544297820b0aea 0x1742dc85bb090a) (w 0x82e03a8b230b62 0x2544210910b138d 0x16e42dd84851422 0x2c8c2d880c500ba)) (q (w 0x129c57e420b8416 0x44f443890cd0aea 0x2dea4a8c52f0936 0x44c09f8609142a) (w 0x1ab42e586ed0a52 0x213c56e8d810ab2 0x205c5178a9f1b2a 0x13e431184431022)))))))) (q (q (q (q (q (q (q (w 0x1f1c70b8364938f 0x173c043801286cb 0xd944f58d830eba 0x26a481e85a30b4a) (w 0x244c152893f070e 0x26a477788f9038e 0x11ac233842112a2 0x188c27c8929138e)) (q (w 0x268c1238e070886 0x28244bf8995127e 0x116402e820b12a6 0x1d42d880c50b72) (w 0x14bc4cf849a8027 0x19dc89b820b801a 0x21c42978a071e6a 0x26143c186ff08b2))) (q (q (w 0x1d45dd85bb1e8e 0x16e42d88013018a 0x3cd455e45cf80ba 0x420247cc939132e) (w 0x3b8433b88f90f06 0x1e54155873e92a3 0x168c01e822b0ec2 0x2a7c0068ae11b02)) (q (w 0x169489b8a7f0fce 0x2af433b889b1132 0x265c49189fd11f2 0x15dc49c894d12f2) (w 0x13b40508b7a8557 0xfc40b846708d2 0xa7c0be88a114e2 0x91c55e82fd069e)))) (q (q (q (w 0x13543138443173e 0x25544a0803b1256 0x8ac20440a19302 0x2b8417e84bb06ae) (w 0x226c53f891f204e 0x11a637f88a1102e 0x17241338c5907b9 0x13ac3728f7d0e32)) (q (w 0x228440b844308ce 0x189c37f88a50eae 0x1bfc79a84690cee 0xac470944698c4e) (w 0x1bb44808609078a 0x2e7c56e84d500fa 0x44dc00684690886 0x3cd44328a9f0cee))) (q (q (w 0x189c37f88a11132 0x3647d444698aee 0x1d2c3e1879b08be 0x168c1158cab0ed2) (w 0x1f9c54f8ae10576 0x3cd453885a514fe 0xd3c14f889b1132 0x252448d8abd05fa)) (q (w 0x15dc1238469125e 0xaac050803b0ca6 0x16ec29d848512a2 0x31403a82a91776) (w 0x1742dc85b10026 0x2612009c5cf0842 0x4c4c540a1818a 0x28c08b401380ea))))) (q (q (q (q (w 0x11ac051c5cb0226 0x2e7c6a584f90d5a 0x25544d28d970886 0x228443288171302) (w 0x228c4288899153e 0x44c0d142ab8dfe 0x1bb429485cb0d0a 0x36046a584f90d5a)) (q (w 0x110c5cf8d9515ba 0x296448f89270b46 0x2a7c45088651136 0x1bfc45188511132) (w 0x19dc809820a8347 0x226c52c85bb1152 0x196c12382ab0346 0x4c24286ff07a2))) (q (q (w 0x21c42d880750142 0x17406285b908b2 0x18240cb908a8347 0x135403e86ed15d2) (w 0x21942218b9f15ba 0x228440b8899153e 0x68c210889f0dfe 0x121432d80c5076e)) (q (w 0x16c400980a100ba 0x16ec2dc803b1296 0x195a050c0a1152a 0x16ec2dc80a10552) (w 0x4c03a85b1018a 0x68e2f291b48143 0x28a105c7c70851 0x365442885590d5a)))) (q (q (q (w 0x22c445588b51542 0x110c233846b0416 0x13e42d285a30c46 0x172a051c29f0346) (w 0x364c2ac86ad111a 0x296454f8d95109e 0x28c4098811102e 0x31dc4d483d10a76)) (q (w 0x24a422182470026 0x188c02e8a091c0e 0x25fc27c80c5132a 0x1d405089530b62) (w 0x268c1548b4480bb 0x1d40508a0900ba 0x4c2d885b9018a 0x34a424d40138e66))) (q (q (w 0x9e202ec52f0b0a 0x28604382f70ed6 0x129c06f8bfd01d1 0x28e74b85830b0a) (w 0x126a062c63f03e1 0x3a629785451c8e 0x1be03785650a8d 0x68e013843101d1)) (q (w 0x14b2105cd3116ad 0x3bbc15b42798c96 0x1a24259800b0df6 0x151424d8565219a) (w 0x4c0d191630a5e 0x26c484642ab8b72 0x11bc5d38ffd0e46 0x342a48c2f1c86)))))) (q (q (q (q (q (w 0xaac21690f31f56 0x16ec00980750a5e 0x2e5439142aba2c6 0x3cd418442f78cb6) (w 0x4072214ca071dde 0x26348378a5114b2 0x10a41db90b308b3 0x131c17b88012042)) (q (w 0x4334029804f0966 0x1c2dc852f0936 0xbde0098f590012 0x10a648581e70671) (w 0x11a644c846793ae 0x413c19344d58612 0x196c26a83c505b6 0x1bea276ce3100ea))) (q (q (w 0x48c22c452d8bc2 0x11bc276908d1362 0x3eac2a4805b0902 0xaac7ac82f721e6) (w 0x458c00980750a5e 0xaae227841e80b7 0x5bc17bc5f30c29 0x30d222cc63f036a)) (q (w 0x5fc37d44ed882a 0x16e402d803a82ff 0x30b456a405b8b76 0x1d402d898a8a8f) (w 0x21ac80a405b8e66 0x7ec33145c98cbe 0x195e18c8c0e8b9f 0xec11a84790a8d)))) (q (q (q (w 0x11e65018053001a 0x228c3c889b322d5 0x199c38e465b8dfe 0x197e6a190c70df6) (w 0x24fc48980a911bd 0x197c32d897f1252 0x11e40308c771362 0x159424290cd095e)) (q (w 0x1d4297913d0936 0x16ec2dc805b0026 0x16e47a3805a8153 0x5e444b44798b76) (w 0x14c257800d08b2 0x151424d8a03219a 0x17bc00980750a5e 0x2884809417980b6))) (q (q (w 0x5e222cc00d004a 0x3a20bcca0908f2 0x159424d8d2908b2 0x294a22cc52f0a8a) (w 0x9940ed834d20de 0x9fc5c4865b076e 0x9961e28f9e83b7 0x199c13281db1315)) (q (w 0x56401586fb040e 0x11640388053009e 0x16ec2dc89b104f2 0x15142b280750152) (w 0x129c25780610026 0x126c86684ed0a2e 0x16c0bc84790a5e 0x12bc85b40a99412))))) (q (q (q (q (w 0x9c012818f0d42 0x2861cd80a082b3 0x3be01a8e0701dd 0x151a054c0a90e65) (w 0x8d4504800d08e2 0x33b20bcc5bb0b72 0x76e009805b1da2 0x262c103c4690dfd)) (q (w 0x12140ed8d451362 0x10b40bc852f18ee 0x1d4009805b0152 0x19dc122898a82f3) (w 0x14bc00690131a86 0x5e424285bb0b72 0x16c0548013085a 0x184a0bcc73300ea))) (q (q (w 0x14c6be846f0902 0x4c29785ef1406 0x24fc1c38c5a83b7 0x25fc49488df1226) (w 0x24da103c9b1040e 0x235c4788a5b0466 0x8ce1a6898912ee 0x3d640ed8acd040d)) (q (w 0x2a4009807518ee 0x5e42dd803b1c0e 0x5e2103c05b0b72 0x364a11ac0131eb2) (w 0x263448583390142 0x2e244c4897711ae 0x248444c8a9f13ae 0x1bfc44d8a59130a)))) (q (q (q (w 0x8d40ed89b11316 0xec703820700ea 0x16c2dc81790b76 0x16ec01d8eef0152) (w 0x6466a40a18b72 0x28605087328153 0x3bc00685f702b1 0x47c2ec40ef806a)) (q (w 0x16c4009855d14ae 0x3a5c077803b0142 0x295c891852f139e 0x16e02d80a10b62) (w 0x157402d80511af9 0x2842d8801314ae 0x406c38c817c80b7 0x31647f5889b14b2))) (q (q (w 0x1bec14d87931eae 0x262c503886f078a 0xa241db8e408143 0x2e2c10e820b0142) (w 0x12cc005841d082a 0x9403081030b12 0x3a40d1849b0aca 0x4c03a852f0a8a)) (q (w 0x282402d85b91776 0xc8c23f8b748143 0xa0c0dc81ad0dca 0xe0c6de80790162) (w 0x286c072820f210a 0x16e45dd80750782 0x4c2b2805b0b76 0x345d2856521aa))))))) (q (q (q (q (q (q (w 0x2847d58013085a 0x445c26086b881d3 0x261c3c5898512ee 0x262c4c683091136) (w 0x3c6c10f81b9035a 0xd34835838300f2 0xf0450d80e5041e 0x16c2dd85b91776)) (q (w 0x1e67d5807502c2 0xf140dc82af05c1 0x3bc26a898a81df 0x1d40748c2500f2) (w 0x284009842d001a 0x304203cca091cae 0x12cc28684c7211e 0x39fc15a83c1068a))) (q (q (w 0x16c5dd801301da 0x23f47f140a18012 0x184027805310de 0x16e42dd803b0936) (w 0x14bc009807900de 0x1e42dd803b0142 0x16ec01d8e570b72 0x3164381404f8b72)) (q (w 0x11ec24086e880a7 0xa0c0508ba521aa 0x10c47d580e30056 0x1e401d8013009e) (w 0x13e02d85b90b76 0x7ca037c6370551 0x235a03cc1b50032 0x29d446f40a193ca)))) (q (q (q (w 0x3d3a074c93f1f82 0x13c39940ed836e 0x3a6074897e809f 0x2f602d80bd009d) (w 0x4512038c0710a99 0x324a081c0130a5e 0x3bbc4f140e381c6 0x282405e852f0206)) (q (w 0x3b4489d800c8207 0x84433a411f9eb2 0xac14186e282b3 0x2774086417997fa) (w 0x17dc10886750afe 0x16e40ae80e3001a 0xdf4081842d0b76 0x5e47778bbb017a))) (q (q (w 0x4c7df807500de 0x5e4768805b009e 0x1d4037804f1f7e 0x3674504805b0026) (w 0xd408f84d4817b 0x3a5c7b288931c0e 0x4c02d80bd009e 0xe1c08f80e881c7)) (q (w 0x24a44d4893f1226 0xd40098bbb00ea 0x16c7b288931c0e 0x1614067804f1d2e) (w 0x1d6071852f017a 0x2f402d80a30075 0x14bc02789cf00ea 0x13c2d88e5c809f))))) (q (q (q (q (w 0x2522009c01300b6 0x13e4bc895b1ea6 0x258c4a28dcb12bd 0x2534316899280b7) (w 0x8dc10e4075952a 0x1c7c212871c8147 0x1152071cb8b017b 0x1bdc15b81e90012)) (q (w 0x37a44b340e98322 0x3a42968fdb1bbe 0x40f45c490211242 0x2e2c00980e31dde) (w 0x16e42dd819113fe 0x25342f1917281c7 0x23647558cea81d3 0x11b47af8135001e))) (q (q (w 0x18429f853d0b96 0x3a40be8de309f2 0xbf41a7829f00b6 0x21441408331009e) (w 0x205c4328a9f1e6e 0x1bfc45088991146 0x38c0ee807513aa 0x3e00985711716)) (q (w 0x27d2027cd790c35 0x1a9c524405b8c7e 0x33a465b830709ee 0x248449b88f10b42) (w 0x292c44d8a7f18b2 0x1d645287571142 0x1d431f81b5009d 0x1bfc44c8a9f048e)))) (q (q (q (w 0x26244ae8977130e 0x22647058cde809f 0x23c455e851d036a 0x18bc4ae8921126e) (w 0x4c02789890c3e 0x3e4c58b8b001e 0x28540cb8b6f1215 0x444224844700fa)) (q (w 0x25744c28d6919d6 0x226454f88a110ca 0xf044c489870dfe 0x3c00989b122be) (w 0x4c4ae400f9316 0x2bfc29185ca809f 0x272203ac4f9087e 0xe1c8be40e38c7a))) (q (q (w 0x147449088f11216 0x197452581ce81d3 0xbb454287fd0cb2 0x3bfc27c83871b9e) (w 0x23c452d890b069e 0x2e2449080e912ee 0x38c777894b126e 0x11045c48f7881c7)) (q (w 0x16c792843b0bc2 0x2ad430d40e9836a 0x2df4379843b0fc6 0x11f2081c38705ca) (w 0x185452d8197069e 0xe1c28e81030bc2 0x3bbc5c489371216 0x38c31d892101d2)))))) (q (q (q (q (q (w 0x1dc2dc809b009e 0x26244c3800f0026 0x38e31c89c8801f 0x3e042c491711841) (w 0x56c0808107004e 0x15c42dd85b916ea 0x235a074c01f0026 0x3a44c58937203e)) (q (w 0x25744908b890646 0x38c5c58eef0026 0x16ec2dc819113fe 0x90437140e3801e) (w 0x28c37240e98326 0xc9423b83c50f26 0x3a403c81f3018a 0x307414381b500b6))) (q (q (w 0x1cd42f08abe80f3 0x24dc485851d0206 0x28e4ae8b891242 0x6fc1e282b10531) (w 0x245c580790146 0x38c0378c1d02de 0x1be00785bb0026 0x3f7a03cc7831309)) (q (w 0x28e44d8923053e 0x14742f18cdf1241 0x257428e88990146 0x28e009806f1716) (w 0x33ac1c3808908c1 0x24ec4c88925121e 0x1c0c44c80a3153e 0x257428e8eef1366)))) (q (q (q (w 0x4c5c581dd048e 0x11d4374406f80de 0x974543861b09ba 0x1dc39a863504c6) (w 0x16e4009800f00de 0x4241c0400f9cae 0xfd41fd836f0486 0x98c6bc8e3e80df)) (q (w 0x226454f800f0e6a 0x396c02940a3809e 0x17bc05186ff0c3e 0x37a2029c98b001e) (w 0x22c6c385e7054e 0x154c2aa82f10112 0x3f4448c892311fe 0x38e6db86fe8147))) (q (q (w 0x4c0078e0703ba 0x111c627890a8207 0x28c4eb89850892 0x77437f8899153e) (w 0x4c123800f1c0e 0x2482051c9370206 0x2dea081c00f1c0e 0x9ac6558e930226)) (q (w 0xd3c56d817d1bc6 0x25e4125844905fa 0x1d5c44d8a7f048e 0x33ac03e82c3114a) (w 0x44637f8899153e 0x23cc27884d91491 0x2364655826b16f6 0xa7c5cc8ce902fa))))) (q (q (q (q (w 0x91c4c9885d069e 0x22943ab88a11496 0x2a7c675807d0586 0x21c208fc6ff1132) (w 0x32ac0068ab10842 0x1bfc44c8a9f007a 0xd441ee415b8a3a 0x4fc2ce8cd11c96)) (q (w 0x91c67489c316f6 0x31620b7c5a10586 0x2dea0bcc2e31f36 0x400c14f8ce91bc6) (w 0x11240ad817902de 0x1f40778111023e 0x2a7c703824719d6 0x1bfc45287571132))) (q (q (w 0x10ec1e282c30026 0x4c70381dd01c6 0x33c2071c00f0146 0x27ac85a875d030a) (w 0x233413588e7199e 0x29fc08980851a6a 0x228c42888a10ea6 0x226c2d08f530a3a)) (q (w 0x226454f8ceb00fa 0x61c66841118dfe 0x270c5bd8d871666 0x3bc0bc815b0222) (w 0x112414f843b00fa 0x24d449c8d6919d6 0xb0c1e2810301c6 0x226453f8a9f0146)))) (q (q (q (w 0x77412386ff1136 0x3c703801300a6 0x3af402989b1009e 0x46bc0274053801e) (w 0x3c0a027ce5700a6 0x28a471f86750c76 0x16ec2dc826304c2 0x1cd400980770bde)) (q (w 0x3e504800f009e 0x1cca009c4f517f1 0xbc449b400f801e 0x14e30e898a809f) (w 0x305c47840a39312 0x2d4a077c98901c7 0x2242aa41038be6 0x1aa44f641118e7e))) (q (q (w 0x7fc7348ca0823f 0x56e1a7829f0712 0x1b4a0b7c29d1bd1 0x20fa0bcc2730cfa) (w 0x36419741878a36 0x44608887608323 0x1cda0b7c2eb02dd 0x5dc0e041a39e3a)) (q (w 0x6e63e3911c835b 0x155a0e7c7e72069 0x5248b241db9076 0x3e8a9800e83bb) (w 0x7a641f8aad0599 0x1d92103cdd50075 0x1b8a105c67f0d02 0x3012107c68f114e))))))))) (q (q (q (q (q (q (q (q (w 0x263a108c8bf05e2 0x184445f421d801e 0x3c4c78987162a 0x3dc211ac98b1312) (w 0x9161c98e990fba 0x154a131c6f71d01 0x1d040198527088a 0xce0d487af0f66)) (q (w 0x35720d4c2410055 0x132c2ef42658a62 0x18c15e426b8e3a 0x2632139c3030546) (w 0xa140fb42798f6a 0x3c05241b5836a 0xa065908cea814b 0x170a0a7c14f1805))) (q (q (w 0x107a141c5bf001e 0x3baa14cc6f70df2 0xa4418c8fad17ae 0x8fc1fe42a98032) (w 0x3bac01d81490552 0x6418c81b50522 0x7d41458192847f 0x4bc141428b83ee)) (q (w 0x23fc5ee88ca8553 0xad63c48a9c8563 0x17bc15bc63d1519 0xc1e1b18d7a85db) (w 0x1a1c184c5eb107d 0x159c66543238542 0xcc61598be6864b 0x24d4484839315cd)))) (q (q (q (w 0x31d477a834486a3 0x3b6484b89c086fb 0xe6e0d886e88703 0xff64a085971261) (w 0x408a20ec51d176d 0x186a212caf31866 0xe47c644458382 0x107222cc4551f0a)) (q (w 0x3a62230d0e3001e 0x22fc3ee8aa117aa 0x24544d68469954e 0xcaa236c8e11282) (w 0x2d0446b41ff83fe 0x11d6007896c88df 0xa41494479931e 0x157c6be447b8a26))) (q (q (w 0x11fe5aa8a9a88fb 0x1aac240c6231945 0x13b62b487aa890b 0x13c63558b591369) (w 0x1847d285f30301 0x60c19582bb03f6 0xe14570834f053e 0xb5c16a87e714fe)) (q (w 0x13de7a08c4a85ab 0x3e32286c67d1b21 0x20fa23dc4dd08f6 0x1c0a28bc7450bce) (w 0x17a441f42818502 0x83479d45238a4e 0x142c611453f804a 0x1c7c121871c8a8f))))) (q (q (q (q (w 0x1cc0a880c68ae3 0x15fe3208cd8818f 0xe4c172829d060d 0x15fe2b4857e860f) (w 0xcdc2d0cb2510f5 0x684173829d010e 0x16c63218a54866f 0x2d222dcc29d0dbd)) (q (w 0x2dac62e45bb8a4a 0x171402687d48b7f 0x149406a808100c6 0x73c08e404d853e) (w 0x34c09b838b010a 0xa443228bb2823b 0x1444322848c826f 0x154c203849c839f))) (q (q (w 0x13fa24ec52518ce 0x2246c3873f002a 0x2a7c3a982cb010e 0x46c2f2860b0336) (w 0x181c37782d1059a 0xbd445088650c52 0x5644c89d70342 0x12e20cdc55d19b1)) (q (w 0x13344d742cb8022 0x255a27fc5450a92 0x269c4d0899910be 0x182e01c83cc8b87) (w 0x2482308cff10e69 0x257230ec93714c2 0x1012314c34f1416 0xc6453344058a4a)))) (q (q (q (w 0x18d431e86cc8cb7 0x1c9c12b872a8cbb 0xf1c076803a8cbf 0x10042a040ed878a) (w 0x73a200c7410a42 0x2aca0e7c56b0032 0xf1c39a4521949a 0x199e77786638076)) (q (w 0x1de2344caa10aa5 0x1d1456e876503fa 0x3dc0b68c81000a 0x1625f832d0656) (w 0x30ea0b6c5ef0c29 0x165c4b941fd88a2 0x15b4543468f92ca 0x6dc31c816c8d73))) (q (q (w 0x5542b586568ebb 0x1a3428786e08caf 0x37e06f85888ef3 0x1a3437284c30cd9) (w 0xa440f844c38bde 0x149455141f18c72 0x1e4e35289a28f17 0xd0a3d5c0a30dfd)) (q (w 0x165c4b647b3875a 0x1b5644186d48f6b 0x1f1e47185bf11a5 0x1a9647186a511b5) (w 0x44c23fec5e51981 0x93c6754801842a 0x204614e915a849f 0xf32427d1870e61)))))) (q (q (q (q (q (w 0xf361a483430252 0x382242ec0730a91 0xd8c750485f8776 0x19d426384b090d7) (w 0x29644e5486f8cde 0x35d46284871917a 0xdc3054883854a 0x22360038d3e8c17)) (q (w 0x31423b88470dc9 0x3d4401d82872296 0x3160db86390c36 0x740fc819303e9) (w 0x186c04780c51f0a 0x4b430a8c2d0be6 0x6dc31c8baf1ee6 0xb8c0c382d4811f))) (q (q (w 0x76c41140c5853e 0x76e7c286e8830f 0x2d020fcc5b70075 0x1a0c64642d5964a) (w 0x7e62da81f8908f 0xea100c2011919 0x2740a148938b6a 0x5542b585de912f)) (q (w 0x2b0c6f58892914f 0x3a543a88a969127 0x224e7778892916b 0x38b21d8c0350761) (w 0x24c00648e7873a 0xec09887348127 0x23e67778733158a 0x1cca47ecc0d0e65)))) (q (q (q (w 0x4c439949158506 0x24a648a89198e6a 0x24a24a8c41d0c39 0x7e439b49298c22) (w 0x7e487d8aba8e6f 0x39f45c249578e66 0x240a4b3c54d1c92 0x24a2116c90d045a)) (q (w 0x29f438f837912ae 0x243672f8e6d0e3a 0x45dc17b88e71cc1 0x1f8c41d81970396) (w 0x1bcc4118883117e 0x3f9411689211042 0x14c4299800d0206 0x2e245bf869512ce))) (q (q (w 0x1a2c38682e32326 0x397c736890d084a 0x1c7453e871f06f2 0x40e38591930ae6) (w 0x8b623387cd0835 0x1c2c1a681030ac6 0xde472f8e6d2326 0x40e38e8a7d0e3e)) (q (w 0xd34081855f0459 0x397c736870b2326 0x1c7453e871f06f2 0x43ec55d803a8207) (w 0x107456385b30b5e 0x397c38e868b0abe 0x12ca116c1030e16 0x16242c284e513e6))))) (q (q (q (q (w 0x34e461643db87b6 0x146c1ed89508a67 0x40c3458695020a 0xde47369193045a) (w 0x397c38e8a7d0e3e 0x8b42458966845b 0x397c34a81030a36 0x39b438e871f16fe)) (q (w 0x23d47f688e88207 0x24846b0888e845b 0xb0c462875712ee 0x11ea1edc72b0642) (w 0x263c777829311fa 0xc842af85630d2e 0x1c7c1bc870b0ace 0x40c386871d14fa))) (q (q (w 0x11ec62a83da88f7 0xde472f855f0ace 0x40c38e8a7d0e3e 0x12ca1edc70b0e1a) (w 0x39541cd85890be2 0x1dc78490fb0b5e 0x1a543458ac70b66 0x29f438f81051cbe)) (q (w 0x11ee63c83db0e3a 0x1c7c1bc8e5f18a9 0x355a259c71d14fa 0x2b1c23d8f0921f6) (w 0xde41908e5f0d16 0x1c3438e8a7d0e3e 0xf6c38585730206 0x2a7c0028cde88f7)))) (q (q (q (w 0x20c43e684230fca 0x24dc14f804d0c52 0x2574490888f1296 0xb0c23d841d12da) (w 0x29f41bc8e5f0642 0xd34081871d07b6 0x12cc38682e30e3e 0x142b69004800b)) (q (w 0x40c392870b1cbe 0x1366ea8666800b 0x11ee1908573131e 0x15b418b8929131d) (w 0xde472f800508f6 0x40c38e8a7d0e3e 0x161ed870b0e1a 0x263c777829311f1))) (q (q (w 0x142b783210d2e 0x29f438f83790e16 0x468c081870d0e3a 0x397c08180051c72) (w 0x40e292896c800b 0x2eec03b43798c3a 0x2d421edc0050c6a 0x26148b787e11076)) (q (w 0x18d4321892112da 0x252c72f83db000a 0x2b3c23dc0050c82 0x187629289068967) (w 0x234c48381c312dd 0x1bb4292894711da 0xf6c08146678de2 0x24dc14f86288d2b))))))) (q (q (q (q (q (q (w 0x2b7441a8a7f1242 0x4012314c9850a76 0x1a543218629230a 0x397c002863508f6) (w 0x18a600286411296 0x12320c3871105 0x46745be46ed97c6 0xf3a379c9850886)) (q (w 0x18d437980050c6a 0xf3e3768695000a 0x18a41e78e2508f5 0x368c56e43cf959e) (w 0x46045b0447b8886 0x1bb430f8ebd1fca 0x18a600286350d2a 0x2212331cdd50cc5))) (q (q (w 0x11ac1ea84f304d2 0xbfc08e813f0b26 0x23c449b89770022 0x20f440b875711ae) (w 0x1cd41c28add1072 0x198c48c891509a2 0x18a4777871f069a 0x12cc648861f0886)) (q (w 0x1432186950dda 0x25b40028635130a 0x24841e7895d07b6 0x1c3a002cacf1cbe) (w 0xf3e002855f105e 0x184461e84e7231d 0x1cd439981310506 0x1d3c48243db8bde)))) (q (q (q (w 0x258c475896112be 0x1c2c6fd870e8967 0x18a637a82b689e7 0x46b2331c6b3044d) (w 0x212c58d469597a6 0xc7c48b46ed8b96 0x27e423984ce8de7 0x26c2be871f0ace)) (q (w 0x4012267caf108e7 0x90c38f474f80be 0x1c7400284c70d3a 0x3c02f80bc8fcb) (w 0x2762411c005099e 0xac2417c037086a 0xec21d90e1005e 0x6040cb882f0c26))) (q (q (w 0x432451e8c1d0436 0x293c265837714be 0x1bec29a800d0e3e 0x208c38e8ba71fd2) (w 0x30b43f2800f00be 0x60600284cf00ee 0x3d8c78485af0b01 0x18ec80286fb0a6a)) (q (w 0x1bec29a800d0302 0x1c7452f8ba71fd2 0x17c3f28c2d1046 0x142678077001e) (w 0x20843f490bc8303 0x2eb41ef87e88437 0x86e10d8483073a 0x183c10d831105b9))))) (q (q (q (q (w 0x28f410d42b18bc2 0x28f210dc5e10562 0x2482158c3111116 0x263c1588b890436) (w 0x3fa40678efd0df6 0xd345278a1f0b12 0x17c38e8ba70e3e 0x142678077001e)) (q (w 0x60641181810a6e 0x1d3a10dc3151bf9 0x1dc379800f099e 0x2f2158c4cf0302) (w 0xac42b6870f063a 0x133c007805f0302 0xe42224181800a 0xdde52f80768563))) (q (q (w 0x24dc3c48f131241 0x17c4c683df931e 0xddc0c09021001e 0x34142b48a8686ef) (w 0xddc03b800f00be 0x235c752890a888b 0x9144824483926e 0x2634241893111a2)) (q (w 0x64a122c98f1712 0x2b5c17b81938472 0x91418a81b70d86 0x17c0c08445003a) (w 0x17e03b863d001e 0x64e361819315ad 0x17e1bb8a5d00bd 0x17c18f891700ed)))) (q (q (q (w 0x159c18f8dfc80bf 0xdde8a382c4848b 0x21c3938b2d10f5 0xa7453c88cd088b) (w 0x120e485800f131e 0x467c46482fb1201 0x21ec6ec83248a6b 0x2a9c4c74325853a)) (q (w 0x3c19287dd117e 0x1f7445f8b9c864b 0x21c0e8887b0ec6 0x250c49d88cd126a) (w 0x14d4241890b064a 0x3c0c0855f08da 0x17c1228197036e 0xc540c941d19082))) (q (q (w 0x18424d41938c7a 0x39f41e68b890702 0x9fc11d86150dee 0x3c23685350052) (w 0x6c2014c7f52042 0xa414b8039125a 0x8ee01c892c8053 0x1bdc11d83cd07bd)) (q (w 0x7cc5e68f4b0c2a 0xbdc00e90210052 0x3a2014c00f08da 0x3e1437040e983ca) (w 0x79630a85f10c36 0x131c7a28d2921b9 0x1c20f2c1e50c2a 0xac30a8c2d1cfa)))))) (q (q (q (q (q (w 0x7cc146852f03ca 0xa40748029003a 0x74417b8193122e 0x158c00e863d0302) (w 0xa602f82451082 0x1c9a038c2f70515 0x168c3a140e98ec6 0x242c174844483a3)) (q (w 0x263c00788d70f12 0x1c40cb8a5d001e 0x91400e80290636 0x18f402f88410ac6) (w 0xa418d8071036e 0x21042b1801d0c7a 0x40ca014c05f048a 0x285c10e4071a21a))) (q (q (w 0x2624242898483cb 0x9fe0078dae8477 0xa413f85630e25 0x79449b427f80be) (w 0xc6c810846d010e 0xc54485831f11ae 0x7960c0800f04fe 0x252c23f8b3f1325)) (q (w 0x40847f285c31862 0x3c0c082c512ee 0x79430f86470162 0xa402f81810d32) (w 0x9fe09e85ca83cb 0x15247d58431135d 0x1932146c52f0a8a 0x4c4514429783ca)))) (q (q (q (w 0x227c724866c85ef 0x16d428a43259b16 0x2e3a1c0c5d90bbe 0x110c29285e31b4a) (w 0x95612a877087bf 0x29b2213c4270a81 0x1d6438144458a3a 0x396c3e7446d8a3a)) (q (w 0x131e6aa8d448907 0x1cd41e183c1040d 0x3bbc1e382068783 0x2b7404388ce840f) (w 0x145673090570aaa 0x24d202bc057012d 0x24ba04bc8ef1c32 0x26b229bcb011632))) (q (q (w 0x40440045038a06 0x33dc83341018212 0x188c6cb45418e4e 0x16d600c89ba8b03) (w 0x23344638ca11195 0xff449945c391ba 0x74e18281d287fb 0x3c204ac0070129)) (q (w 0x240784007800e 0xf601e800c8013 0x3202cc0590019 0x36c006405180a2) (w 0x36070800c81b7 0x216a070cc770301 0xab442f40f1936e 0x183e4ff8fd4860b))))) (q (q (q (q (w 0x21aa1f0c0e707c1 0xa946a3474f85f6 0xa5e14b80a48eb3 0x2ba3f2c12b1675) (w 0x1bf43d547f58dfa 0x162e38b858a8f57 0x36ea411c5e316bd 0x194c2e4482f8dde)) (q (w 0x260427c89a48b93 0x210613286fa9063 0x7fa425c5251139 0x1d143a087710732) (w 0x1fb46bf41ff854a 0x17cc82e43999152 0x19415e47ed8be2 0xe54394485f8546))) (q (q (w 0xe5c395486b8d66 0xed418683f4910b 0x6dc07882e087eb 0x22765228b9c9117) (w 0xfea465c1f90e65 0x289a473c155061e 0x23e617c829d0726 0x23f6377860305a1)) (q (w 0x31f2486c5670e21 0x21425c456f8ade 0x204c41a85571466 0x1832042c4430a4a) (w 0x2a8443185591066 0x1c5225ccbc3117e 0x1aac47c460d8ace 0x204e7d880848e2b)))) (q (q (q (w 0x2dc2419c5631905 0x159c76146318c62 0x256096809491f3 0x131a496c55f0e15) (w 0x157c54344c78bde 0x1cd41da83da928f 0x21de18b887687b7 0x2fb24a8c1550cb5)) (q (w 0x255e14e82eb06d6 0x2602a81270011 0x260048127000d 0x49e31b85070dc1) (w 0x23c24b3d07f0dc1 0x11fa4b7c8d705fe 0x1ed24c9c98f2302 0x267e4ae899580ee))) (q (q (w 0x262c17189a194d2 0x26344b788f10602 0x4084180898b0fb2 0x334a4b7c8f105c6) (w 0x45b401549a78ad6 0x22cc2d786cf093e 0x1a044f6449f8a12 0x23c24d7c9871167)) (q (w 0x30543d887c90f82 0x2484340820b13d6 0x118c4c38937130a 0x242c2ac8b9f08ca) (w 0x22141d2811b0b96 0x1b1c4d78de51c3a 0x2a7c450875314de 0x197c39588a310a2)))))))) (q (q (q (q (q (q (w 0x118e3818899148a 0x118c232c6bb130d 0x226452287270b4a 0x118e4bb87030982) (w 0x1b8a153c2a70611 0x6aa184c03b0512 0x263c4f58a6d1a1a 0x3c3e687d10b52)) (q (w 0xd6414f896d1ade 0x261c33f86810b2e 0x1ed20d5c8f10a3a 0x1f0649087b18136) (w 0x11740ef87c98356 0x252a4d9c95d14de 0x24b446b89b31c6a 0x94439449b39bc2))) (q (q (w 0x100c3778df30cca 0x378c2fe8eb1135e 0x291454f8445103e 0x1c642cb882d10da) (w 0x226c44c80230ec2 0x19fc34089e50b52 0x3b2c4c7851d130e 0x17f671483088807)) (q (w 0x100c332c1ab1241 0x148c4f382ba8807 0x207e53f8359053e 0x380414e8ddd135d) (w 0xeb41b7898f0eea 0xc8c40f89211d96 0xf44363851d0806 0x1d8444d850f021e)))) (q (q (q (w 0x226454f89d7148a 0x25bc47886330e0a 0x29bc288894b0e2e 0x19fc079876910e6) (w 0x2aa2191c9870d02 0x15840638403825e 0x25745f9801111ae 0x82c40b88070646)) (q (w 0xac38280f31142 0x23c400f828f0c66 0x19fc73786e312de 0x252c28784eb130e) (w 0x17f44d9898b0a22 0xc8e38b867714de 0x263c3bacdf30e4d 0x164409c896d001e))) (q (q (w 0x11e209cc9870b96 0x13f42698a8117d2 0x8c3b088290272 0x1a0453786c70b4a) (w 0x1b82269c9870cfe 0x29bc33b813909d6 0x228c4288899148a 0x1c0c4bb85a50ec2)) (q (w 0x4e64c3867f0d02 0x24dc183888f0e21 0x152405880610c1a 0x3f1429785670a8a) (w 0x3c4c788d70cee 0x26c02f900489d7 0x26844c5405f801e 0x15b42b38fc489fb))))) (q (q (q (q (w 0x207e29d8994900f 0x257453483172231 0x5d2414cfe5103e 0x2184304861f232e) (w 0x26147f284431052 0x394a414c94b100e 0x5d45989181166e 0xc7c18b888f126e)) (q (w 0x26147f2809d063a 0x262c27e88610fb6 0x1dc20e8828936b 0x40a414c98b14d2) (w 0x36944c78103801e 0xc5c0ba91171fc2 0x26d4414831d063e 0xc7e4c58985130e))) (q (q (w 0x25b4414c59712b9 0x263c0078f67136b 0x68418e831f10ae 0x2614537890b09fa) (w 0x268218fc8f11316 0x29ec18f44fd862e 0x1bf4537880709fa 0xcdc5c8894a863f)) (q (w 0x242c46b89850cee 0x157c71988f10fa6 0x13f64cf831f14de 0x29bc27e86351365) (w 0xf842f8861489fb 0xd453786350382 0x2c2f981ba900f 0x18d401b83ad100e)))) (q (q (q (w 0x39cc30d41bb94de 0xe426f83e507d6 0x6ec18486e10dc6 0x6ee53786350cee) (w 0xc82403cb2d1565 0x3dd448a4857813a 0x19dc31a802f12ce 0x1f6442b84fd122b)) (q (w 0x186c2998a8889fb 0x116439987350c22 0x2a1c67a802f0182 0x17c419486350fb2) (w 0xb0c48a84fd11ae 0xf1c270803a89fb 0x3bbc39987350dc2 0x242c01785338c6a))) (q (q (w 0x235a27ec67709fa 0x251c35c895d0356 0x2a9444841ab89fa 0x243452e88d7126e) (w 0x29bc3218329062a 0x25742c8896d0052 0x302427544fd8b3e 0xe7455988bf0fba)) (q (w 0x16444b684fd1216 0x3c45744eb8b8e 0x13f4275898e89fb 0x167e007802e89d7) (w 0x13ae45784eb0b8e 0x25b242bc31f11ad 0x11dc372459f8b3e 0xec12e914b00b6)))))) (q (q (q (q (w 0x18dc5d78f73025a 0x16e0db8f5101e2 0x18dc01d82870dc5 0x2482143c1b71ea2) (w 0xb8444d83bd018a 0x17cc2f880930e06 0x3c40db8e2f0bc2 0x24dc18a898b05c6)) (q (w 0x29bc143805b061a 0x49c01d405b8cee 0x18dc33b861b037e 0x307c04940c594de) (w 0x29bc31b8b0b018a 0xa1e03e8ba0818b 0xeae04883ab10f9 0x24844578a570135))) (q (q (w 0x2e444bb82a909d6 0xeac71882871316 0x31421d8451089e 0x25bc53786370cee) (w 0x1b82062c71700b6 0x29bc28886370cee 0x29bc7b3878c850f 0x214426943ab92ee)) (q (w 0x22644518a45153e 0x25dc1d5898b0e06 0x16c4b788d7050e 0x3482143c94b0e2e) (w 0x1e143be874100da 0x12408d808d0a4e 0x11b42d285590aa6 0x25b4007898f0e56)))) (q (q (w 0x29fc5228a9f17d2 0x262c381889b1132 0x21dc4bb809d0586 0x1c5c02d896f11e2) (w 0x52c09885d68093 0x234790803a811b 0x15ac28886370cee 0x2e1c024408d94de)) (q (w 0x18dc33b843b050e 0x186a024c94b14de 0xf8401d428785ae 0x216c14382e1037e) (w 0xb6a143c6371616 0xa1e42d82871f2e 0x2345c683c72009 0x23602d8a6f0c6e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16980582641),(3,981874339568910491),(4,119857237680279),(6,873801142919995547),(7,2089179),(9,500914421684391887160533336078880988184604),(10,13909390027611965939753),(17,224855228514332),(20,1121524965579645097),(23,139653010489403),(24,131949918642217),(25,846781816176880901284088234002),(30,13020446739),(34,1270064574820999191),(36,70730683739534800083329096),(38,17114603703),(39,105561236906039),(40,106663500800149),(41,136352864542825),(42,106663500800151),(43,124257028997271),(44,116011497177239),(45,70730683748542002290991213),(46,999919528095285400),(47,1121524965109883092),(55,76171071311253015941808304),(56,864760955832991799),(58,500954132431615666213269910339999563784220),(59,136904634491092),(60,126457259958377),(61,140202632241327),(65,93696436745360302324047897),(66,69122127668213895931484352960574726152),(70,318542681075050781344461125119091323936877),(71,72846303901342956650905769),(73,873798943896756375),(74,105014300442775),(75,4543735170972556379789836558336096),(77,136903896236219),(80,25234178169),(81,136355549610089),(82,136355080093915),(84,574473699432974590558946533529),(86,2804103279580172009500),(87,1116962530804588585),(88,129758010237125),(89,7010587004609114611861),(90,959382182505422999),(94,1139542662825115834),(97,127558852616387),(98,70730683748542001083031661),(99,68010047306115776165101704),(102,1044962122311000235),(109,873787398823321755),(111,986403780672348317),(112,139104932815041),(113,136350717059177),(115,873801142920011931),(116,115466435870718984777900062),(118,77077581330124838779936937),(119,136355549347945),(120,1040442027123564713),(128,1058448727709327517),(129,2089043),(136,846775772654704574947863576604),(139,23576414872910430543773720),(142,409863304178294809),(143,279808000517944802415974006812),(144,554662426678488025538321612936),(145,1044962120432017583),(147,1085497268072210633),(155,1085491218744877225),(156,579426064347799978647992336409),(167,534850852614991881575043637396),(172,8670987641422529978526),(173,4169446081556575019049),(177,855785096552456355),(181,1387141674337361955),(182,129208187412646),(183,66527030845495),(184,7527140881267734954138),(185,4612122903329330618393),(186,126457260343401),(188,111225344864161332294328365),(190,4464580473188065361940),(191,115460667695267),(192,139104932937947),(195,441397848157077526),(199,9298240006267967471818),(200,52177918696913520918137652931182428178),(201,9187518980837935956104),(205,72846340934458636645220488),(209,140202632396993),(212,130305819451548),(213,5050916749138885354482710260588603),(214,819750801170038951),(216,1044962122311016623),(218,70126220802706440843501704),(220,14316384837784073576507),(221,338960122057863271195624277355751984308333),(225,31133455745708161044389913),(226,9187406393047214530718),(228,1085496717980688557),(229,11438125340071033815102),(231,8892344063958369771673),(232,309514328633874666590551998492),(233,732894659248564759864371609625),(234,50516667710399487297460785818942865416),(237,8892375588606072864944),(238,7121298993149453263001),(239,9187564039926034473129),(241,74962256293718161576476857),(242,1121528264315855017),(243,105565599031351),(244,8458532397673323805296245252481074),(245,52178243255081260601996605983754985491),(246,767586904140674781940600422438),(248,72846303896839356083912868),(252,140202833862830),(254,1085494518957596873),(255,52174369245524134358627785199549923346),(256,264946674273669980859941609499),(258,1121528813467279513),(259,140202833600695),(261,1783494179231195164),(263,1085496718383661229),(264,210564597424183),(269,1121523315305275561),(270,1794174),(274,11806208975238511042597),(275,13577312605488242360365),(276,11806407135271785529389),(278,886435797668234036681680674856),(279,1315105519970877477),(281,96722921015237596893479064),(282,1117024664688484534),(285,131956831412297),(287,596757225156414555084433989785),(290,1121523315103834265),(292,11806208974138999431207),(293,123157785346099),(295,3136198707855128428552),(298,980542206960569807405618446366),(301,111229440446672961216020584),(305,1040440377856123049),(306,14295916706),(309,1139534415280054432),(312,27506198639987111292534802),(313,1387175208099717139),(316,138553499271380),(319,1585320400517603357),(320,66526158192662),(321,123160269275294),(323,40047740028858410408145168776276926614),(325,70124818809616195329998984),(326,8634062633576015929516),(330,228706941935675),(331,8855491125801930940616),(332,909835989534924979),(339,1878059873988960291),(340,123160269275287),(341,69823804956933137469309123),(344,70126220865764532677836962),(346,14094456518576549871798),(347,1121523315976364201),(354,1121520016971964612),(355,70729171052474814881349786),(356,8377521562812139998024433421180951),(357,446469076701820559730231677749914520240153),(361,11437553315291882373142),(362,170980165476377),(374,1121525515335164073),(375,819724957747134523),(379,8560329705974935437503),(386,1058448729051619482),(387,572025876515315732),(388,8892393620597238145182),(399,9187532517474267275373),(401,579426064606504804026812440685),(402,76171182131347190133096645),(408,846779545894019226),(411,463910897484898329),(412,170436517363774),(424,93700016026269975455727638),(426,29017208394613598349262876),(427,169328750559261),(429,7527140879617729355936),(431,9371999958214516793416),(434,37783101119885884667658285),(435,13909408017268712341533),(438,8744625990132565426349),(439,112163139592379),(443,75264266360667489172652181),(444,981890284366774424),(446,76169411041232687958540437),(447,14228742341),(448,77077876451016667578302624),(456,170428664832031),(460,563009331210444842),(461,8892375605650315149487),(472,72846045642422325089788056),(473,113262651236535),(480,17114603707),(486,628931575333132726761755623594),(487,1139547610023633048),(493,9408897950512930308279),(495,32342566113838216547549225),(496,8633950029289935356063),(497,10201243669),(499,8080646798916378493114),(500,37783396443433098553999380),(502,1121515067424612513),(503,14094366420192233250922),(506,9408708775686329204905),(510,1135026967093444672),(511,12175729348854992699467),(512,118789505945952442181124114),(513,8301994206003471786135),(514,33249297426094277687582770),(516,3542180232303286255644),(525,11364149218091417665596),(526,14631469139),(530,1144019870952112191),(531,841897152841763201380898062356),(532,1396221450084860056),(533,1058466323049767071),(538,1044962122311393487),(540,572025879401054268),(544,136902688039081),(546,227057674657871),(556,72846340821860948909752488),(557,1720444883556638767),(559,1342130966160039973),(560,14228111443),(561,579423642917492399089990049848),(562,128651384184911),(563,1860092211704021144),(564,69823350890521),(566,66526158307384),(567,188026689642551),(569,139104932815035),(570,2089050),(572,1032282),(573,3837386691974779183142),(574,1121520016971964564),(575,4685968447862754525257),(576,572019282465841225),(577,8560329705973458739358),(578,69826572509257),(579,111230030850617539734372456),(581,136903493492905),(586,1878054926186668087),(589,120410819035284),(590,471007627008856278586197265574788331847698),(591,72846488508414525259169985),(601,4868357730335843326791920290250802),(603,932356736383549611),(604,55617340012314479574179910),(609,8892389116999288594608),(610,1085497267535339696),(611,8671010166568029536439),(615,139104932815061),(618,864793395251576953),(619,3763473600595984924690),(621,15938482319629830668358),(622,8892375601800682209456),(629,9187532459746953797691),(630,1121520015763841193),(632,69827109462119),(633,9187564034977695187096),(634,111225344864161332294426697),(635,37782916652443498103365680),(638,17113784417),(639,8744729585569922121883),(641,9372081002115880681535),(646,111225344850648882533998633),(650,12618608884295006355538),(651,126045163873535462872596498),(652,594278926894167677199013445830),(656,572023677089415223),(657,229255355588658),(661,218259165700130),(662,14094319715),(665,9408961006406077309111),(666,105565331324985),(667,7464421968192137669240746486276137),(668,119860996235427),(671,1139539913509134509),(672,14094393462681389973631),(675,68010047306142167665787016),(680,129206039650474),(695,136902688120985),(696,2072749),(702,1139547609621004501),(703,9187564039926101622920),(704,13209409049978389454921),(709,8855491124150112944253),(719,123156577337403),(720,1544765462204956694),(726,9187451436740673716376),(728,9187564022331767832712),(730,65289410674559257953902742),(732,188572821504055),(733,572019281995980873),(734,139653010940122),(735,69826371084310),(736,136903493230745),(737,792354167776207739890258395160),(738,1387141674337247251),(740,594249001847615632919595925564),(742,22952968262),(743,13356212885382383886410),(745,8302034751047723458720),(750,111225344864161881983033385),(758,1342132618984276011),(766,8892393620598513213598),(768,93696437056135067039440951),(770,1612349146718330947),(773,1144028117692047542),(774,1121523864859844761),(775,999919527021469858),(776,1148531717319377078),(779,6937351677399449172015249145348118),(782,119858981920822),(788,1121523314969731241),(792,111225344855139287552237609),(800,29621708139352918277414950),(804,100065759141929),(811,8301940162808614428822),(813,8892199942721033732249),(814,1121524415823077435),(815,25636626479),(817,111225861386504544165683245),(818,70729023392924690864054297),(819,69521278309077307217870931),(825,1144042963649233000),(828,114857324944418279247003774),(834,208915598811181),(836,28253503558),(839,1117012568583413880),(842,9187559539076863697049),(844,138554573168874),(845,8670987632625430446250),(847,139103993036973),(850,9371999915327724838936),(859,27917959238),(860,1121528813870391449),(865,9187518980837935972488),(866,38085258972482823352860702),(870,131952670662715),(871,1085497266528592045),(872,7464521016093097188125774514569320),(874,13023910283277224247344),(879,188572821504050),(885,8892393607402762928297),(886,3579037689453253754905),(889,136904701190297),(906,4685981958109330333737),(918,1720444884026400827),(923,140202833592494),(926,2435168398105980977170),(927,213859441066002),(928,216058464321554),(929,22971951976621062603735068),(930,218257487577106),(931,220456510832658),(932,222655534088210),(933,220457182003228),(934,224855362748446),(935,11363757346092111659033),(936,3088737),(937,3481897),(938,3514709),(939,3547457),(940,11437553315291949621273),(941,1720444884228071486),(942,1085496718316200105),(943,3252489),(944,213310356422684),(945,114852638899395477321293854),(946,217708402933788),(947,220457316237342),(948,222656205258780),(949,11437233557518980341782),(950,213860246470686),(951,869299194036461723),(952,217708537167902),(953,14905446649199556313122),(954,1752110270291730462),(955,225324432140012057319794999319),(956,1085496718383653069),(959,3252501),(961,109959283810407),(963,3252503),(964,139654084771951),(965,69825095843902),(967,3449113),(968,3514649),(969,9150665994297548857451),(970,3186971),(971,1053962723623387284),(974,233103042428978),(980,3219749),(981,206724293787769),(984,1121512867998179413),(985,7121289991998116544671),(986,14630756437),(987,3449129),(988,186922681532441),(989,3186987),(990,229254751731747),(991,1346600480524247074),(992,1121512863837102138),(994,227055728476210),(995,9371927857733484871702),(996,616564869546742993423524601881),(999,8560329705973458780318),(1000,3449141),(1001,1121520016569147575),(1003,3547445),(1004,136905372786872),(1006,3449143),(1009,3547447),(1010,17114063003),(1011,3416379),(1013,12618824985600273399832),(1014,127008827957397),(1016,23576414949485369715179550),(1017,824257148703932567),(1018,572023677357875241),(1022,1878057675569782834),(1024,1058449279075770522),(1025,3416411),(1027,170982581428279),(1030,3252551),(1032,1387155418165575705),(1033,4639042304255162813658183455936266418652389384),(1034,3449161),(1035,3481929),(1036,3514697),(1037,405366852450582597),(1038,3219787),(1039,136904633720917),(1040,231453774987314),(1041,4685954937063872282694),(1044,14228103259),(1045,127558852665539),(1046,3416405),(1047,119997325042002836714872873),(1048,9298240000213807407177),(1049,136904701550793),(1051,37056611910404247012571990770710708360),(1053,3514711),(1055,229254751731762),(1056,124259109585058),(1057,3219805),(1059,2535581007851923488125607714504731),(1060,1139516821147672730),(1061,441402795221245977),(1063,14094456518569368543294),(1064,3514721),(1065,3219821),(1067,9187532517472388096024),(1068,34155954726159423440871465),(1069,13020618931),(1070,972894631594533017),(1071,1387155418232684563),(1073,3449191),(1074,3481959),(1076,188572754378784),(1077,1720444884227727407),(1078,3416427),(1079,8670987648019868434602),(1080,210564866211905),(1083,1121523314298642585),(1084,33854018603831621241389086),(1085,1396146674501730326),(1086,873798943896707223),(1089,29621708125842119395303462),(1090,210015244263455),(1093,8523301090044801261718),(1094,8560329705973458854051),(1095,136901613240344),(1097,140202833617079),(1098,127007687368867),(1099,10626013689978462388252),(1102,227057674412063),(1103,9298240006267094999235),(1107,1013424278858113177),(1108,208915598770235),(1110,1720507014756221055),(1111,14630756449),(1113,309517956997884121699099852828),(1114,544997683828957216),(1115,8302007725050905723032),(1116,3137905),(1117,15034171517),(1125,17114603694),(1139,8301904132363267735705),(1148,9187455946937571967125),(1150,93695551495308344738373654),(1158,1121523864859771033),(1163,136904701313193),(1164,2089119),(1172,1148541063168213174),(1174,136904768757973),(1187,1121528813870391509),(1192,8892344059559786389657),(1195,1387177412827471901),(1207,1135035760232996921),(1217,139103657533539),(1225,76775423657640544476872777),(1226,1121522765280550997),(1235,1085491218744606873),(1239,579393721339162456438645964828),(1240,136355549855849),(1242,14631469181),(1244,1693419987928932408),(1246,129758144274627),(1247,4464580494080531169330),(1249,215509513912350),(1250,2877989338365145890834),(1253,208915598770241),(1254,1720477324451766382),(1256,139104127639708),(1257,544996035031523398),(1259,3383607),(1261,158883859677202),(1263,25692477869171840758489106),(1264,1058450378587398298),(1266,25233924121),(1268,1387163115082678308),(1269,216059135492124),(1270,2878034374362090684444),(1271,8670969634171584471212),(1272,83569393803297),(1275,13020651699),(1276,139101912670395),(1277,1139541013624758459),(1279,14698569890),(1280,8707903658564343349445),(1281,129208120131762),(1282,382840057213935641),(1285,11364059124102127386674),(1286,93695551328666912121307177),(1287,11437260579666835947545),(1289,2941239),(1292,140201558532283),(1294,886435798775182818832452173879),(1297,76171182126845788119097406),(1298,113262651236539),(1301,129206173786275),(1302,14130498728526183063577),(1304,1387177408666730532),(1305,188023401308239),(1306,38387453520365542636445737),(1307,69825901248591),(1308,136903694753975),(1309,986394981894971547),(1310,136904768495799),(1311,113945095781774238230585369),(1312,3088753),(1313,4464607518978239905862),(1314,3383679),(1315,3137913),(1316,111225640025578958186094633),(1317,3481969),(1318,25703686200),(1319,139101912703165),(1320,27918278712),(1323,122060489269402),(1324,3416445),(1325,105564391481393),(1326,136905372475561),(1327,136904701386921),(1329,1085497267669557424),(1330,869297544769233046),(1332,136903493353625),(1333,210015244656719),(1334,227057674633295),(1335,131957099831405),(1337,3449209),(1339,972894631594926281),(1342,139104396091548),(1343,3416373),(1344,210015244394575),(1345,14094897809208430420000),(1346,19647332235249631397019684),(1347,136905372786904),(1348,113262516822174),(1349,23690469486),(1350,1044962122311065769),(1351,210015244574799),(1352,14094393464880949616712),(1353,508965588677836873),(1354,1080973869852729447),(1355,1585329197751541792),(1356,1414199006632304666),(1357,13208364209916567371849),(1359,3383639),(1360,3449175),(1363,210015244263479),(1364,1013431976244813977),(1365,129208187412678),(1367,13208891165708055806055),(1368,4464580486933705687060),(1369,210015244214327),(1371,25703686248),(1372,206716306726967),(1373,1085495067505189033),(1374,25233924161),(1376,8892344075503443386521),(1377,140202632290487),(1380,84627500849882925092773908),(1381,10330505466592283009044),(1383,16980517057),(1384,131954818482281),(1385,9408884439711967797417),(1387,70126220762173494508462216),(1388,70126220802705891154796680),(1390,188023401234505),(1391,1040455772227027113),(1392,1387175210046152740),(1393,1441187618846335008),(1394,1387141124581466137),(1395,1396151622773956630),(1397,11806208971939237896224),(1398,1540276157235519513),(1399,11437801014920722440230),(1402,1396151622572630038),(1403,1396151622572630041),(1404,26106028066),(1405,1693419987324444697),(1407,111225344855152483302449200),(1408,111225344864161882050404425),(1409,11437274092115052650518),(1410,13208440772759567261766),(1411,544968544019054612),(1412,12987016787980630630425),(1413,1044962120432017571),(1414,1040455772025577635),(1415,58488303684595851873930635012559044633),(1416,9187302805307043135638),(1417,1080994218401947820),(1418,210015244656747),(1419,139098422157367),(1420,111225344864161882050142249),(1422,68312352435422232300568732),(1423,1693419985244192809),(1424,3088727),(1426,2810167),(1427,206716306726937),(1428,111228259710937055728861288),(1429,4685954937063872184382),(1431,4685765759488022167590),(1434,1085496717980836042),(1435,2089023),(1436,1387177409069375524),(1438,34156102475776039628357682),(1440,188022595706905),(1441,767553957074780194301421215794),(1443,36574175502958530512158776),(1445,228706539601976),(1446,22952861778),(1447,572023680109363256),(1448,188023401308233),(1452,25301082222),(1453,69827109437544),(1457,124258908389563),(1459,71032767728592055201939643),(1462,124258908332215),(1465,13245041498890372005926),(1466,65288783480752204265234568),(1467,9408681751339450286230),(1468,1387141674538827812),(1469,23576045938027306682605586),(1470,53881573261362),(1471,1139543212782231701),(1472,8043757814362546061384),(1473,128656686538949),(1475,1085497268139466953),(1476,12483739699),(1477,17114292399),(1482,112712828297402),(1483,188021991940175),(1485,72846488539929276753395888),(1486,210015244181535),(1490,128657827389637),(1491,131957302050973),(1492,1040435979809480854),(1493,1720480622986649659),(1494,11585127268431583174682),(1495,8523251547150365376681),(1496,167680758104094),(1497,1085495068646252720),(1500,11363577188362114859033),(1502,8744801627218759721096),(1503,14094456518576549920950),(1504,1058450378654703779),(1505,210015244607591),(1506,51177569990189324513067382286535868444),(1508,4685981960860928376880),(1509,855787295844130979),(1512,14462756321575989264414),(1513,136902687924377),(1516,16980123835),(1517,3121495),(1518,38486598271001),(1519,999919527893885087),(1522,1711436585461702716),(1524,22951977030),(1525,7158192487895150117023),(1527,11363757330148186365977),(1528,207266465587307),(1529,812186592599899358982828531720),(1530,1040445327000658083),(1532,500914421684384457403976454189630320001052),(1533,11363464596172407447597),(1534,132507057873052),(1536,69827109437496),(1539,563016481123041336),(1540,170428463505433),(1544,138552223989949),(1545,11806353092076257116185),(1546,1040437629345521833),(1548,3800475159739217780754),(1549,129208120066218),(1551,127558852591811),(1555,129206912049330),(1556,1720480623255535743),(1560,1080992568865448047),(1563,7464520996143164419003312824131608),(1564,8338932739496235008195),(1565,1085494518957547718),(1567,1085496717980811420),(1568,1085496715363246236),(1570,89464975092337560468619289),(1571,188021186420761),(1572,129205368479907),(1573,96718677547955176495046704),(1574,8560293671679284551816),(1576,11437260581316170539046),(1578,105565599555647),(1579,4259921471596003675859214136000913959345684504),(1580,105564391546937),(1582,22951976982),(1583,14630527061),(1584,15034171477),(1585,15034171604),(1586,11275280441),(1587,7017939052736485233372188291481618),(1588,22971951954095916701679640),(1589,2072685),(1591,129207314702514),(1592,69520245219352135603650710),(1593,153387106943006),(1594,855786745484386458),(1595,16980467905),(1597,15033131093),(1599,1720504262822486143),(1600,2804229396314603143186),(1603,111225861386504544165683241),(1604,136903493427353),(1605,102266125508775),(1606,27505866598602031528951835),(1607,855786745887121574),(1608,136903493345433),(1610,25233924137),(1611,1022421581367271574),(1612,38386272807148185243189276),(1615,11437553315291949621270),(1616,11806425149670295035945),(1618,3137857),(1619,4685909879624370192409),(1621,22951403539),(1622,314474552046647362073450242092),(1623,108203546810446375008264233),(1624,96718234970215894344867865),(1625,49187399129987718734583328971937882120),(1626,1387144422713827369),(1627,1387141124581597225),(1628,96718530190178667869995049),(1629,572019279445581865),(1630,572023680512360504),(1631,31132717844412317951049746),(1633,1878059874593038386),(1634,8744603470484557111450),(1635,109962438058089),(1636,959373384130699413),(1638,213860716535842),(1639,1387175209643384873),(1641,1085491219751575712),(1643,12885893177),(1646,210022828949631),(1647,227055728476219),(1648,139101442908347),(1649,11363577191111296696349),(1650,1387155418434175005),(1651,231453775011890),(1652,11806353092076055756831),(1653,22951927830),(1655,13624737991),(1659,14094393462681389490235),(1660,2072637),(1662,131957099847791),(1663,3579051199152020357150),(1664,25301082174),(1665,188023938105423),(1667,15033409621),(1668,7748692595648568696181492071866393),(1669,12101532540046328537096),(1670,1765480878152605755),(1671,4132561623149539852316),(1672,16980156603),(1673,114859537981652103437107245),(1675,2804202359321729925138),(1676,6247170344760175767050931683950610),(1678,129758144512043),(1679,4686035991409254162457),(1680,1387175208435343380),(1681,16980222149),(1682,139103993036956),(1684,10403119253),(1685,127556637245542),(1686,188023132799043),(1687,10330856755609085313032),(1688,1040455772025577647),(1690,193520556679200),(1691,120410617757855),(1693,99135754459968184181399577),(1694,128656149364835),(1696,129206710657187),(1697,129206710624419),(1700,1040456322787778709),(1701,1585329197751541789),(1702,11806353092076257107993),(1703,11806488217657465593881),(1704,6652887866916313291424590444331016),(1705,986394983841153183),(1708,1053954476615459010),(1709,8892199941622730186912),(1711,7139648368359023579593432790958105),(1713,210015244263483),(1714,11806488226453558616105),(1715,12027736557651680100423),(1716,22951927878),(1717,126452360945775),(1718,131956831412335),(1719,11363577188362114899993),(1720,2810185),(1721,164382088986652),(1722,170980635459634),(1723,22951796803),(1725,4685752250888230420500),(1726,120411020501140),(1727,1414199006632304682),(1728,22951829571),(1731,3800349060048760324114),(1733,13624737989),(1734,1711436581904424997),(1737,14316384837784073674811),(1738,1860047126223708230),(1741,1080967826297438376),(1744,572010483352559641),(1745,12654934865557425012774),(1746,1878059875398467634),(1747,15827716289542089785363),(1748,1720444884227596335),(1749,1720444884227678255),(1750,136904298897592),(1752,210022425419889),(1753,83419239239165634297397269),(1754,31435871780657390866972694),(1756,138554371817629),(1758,1008928924963709084),(1759,120410819125402),(1761,1121515067961442473),(1768,136903493492920),(1769,136903694557337),(1770,17114603727),(1771,1004406083547381919),(1773,1062978720179380399),(1774,115463853326510728799469615),(1775,563016481123033144),(1776,1121523865665151129),(1778,210015244214303),(1779,9334921800491271078058),(1782,188021991727135),(1783,15975132599651529965590),(1784,544992735221301270),(1785,1751970081485447198),(1786,616564568016525613482655465634),(1788,1121528811856863385),(1791,544992736429359177),(1792,188021991923785),(1793,579413671530262612657850040474),(1794,11806479192865823457328),(1798,96725429056287803458338861),(1800,17114341559),(1802,68009198652322638539915417),(1805,1080969476504428716),(1806,210015244001311),(1808,218259971137554),(1810,17114292407),(1811,115464812557233350773448780),(1812,1085497268139466959),(1813,1085497268139327537),(1815,1085494518957400233),(1816,10403119255),(1817,1121528812863496361),(1818,136904701649097),(1820,136905372737737),(1821,7121298996997744017558),(1822,1720444884026400799),(1823,129208120033446),(1824,869299193499590805),(1826,544992736093814834),(1828,130305551278274),(1833,1396151622773956646),(1835,17114341551),(1836,9187559518733213884475),(1838,1085491220154327241),(1839,16980517051),(1842,945889565199456730109268525122),(1843,1062978718233223331),(1845,136904768413865),(1846,136905372393641),(1847,1085497268139204777),(1848,227057674887247),(1849,57430913249739798144680103),(1850,572011034853228594),(1851,15347970323293260890137),(1852,29621708125840470060711961),(1853,130307363242181),(1854,124808261599429),(1859,8892344072204908503199),(1860,1878069767848624157),(1862,792358093870198121375482757176),(1863,1040455773703495846),(1866,206716307120201),(1870,8523265061247782371497),(1871,188021991530521),(1873,1720444884227645487),(1878,1121523865665069209),(1879,188021991792671),(1880,1720563082667376671),(1881,3542180232303286255637),(1883,115465993148854618477428783),(1884,230905965191223),(1886,16980517099),(1887,68310876623829394643009699),(1888,11806407135271382786080),(1889,107212853936277),(1891,972894631192232084),(1892,113263121064099),(1893,17114341563),(1895,1062978719843836067),(1897,15348010855689907126297),(1898,819753550150434983),(1899,1387155418501275673),(1901,878304192523108507),(1902,89620667891861),(1904,129758144454851),(1905,8560262141533687939208),(1907,123156577640507),(1908,72845197051658138817970329),(1910,1080988168939872365),(1912,31133455799755205266300978),(1915,842274297670394025),(1916,4464580486933705687065),(1917,8855491124150649479272),(1922,1058466322580046023),(1925,1004412131129745566),(1926,228706942304318),(1927,4685968444562810060850),(1928,1044962122311065775),(1930,864788446912536744),(1931,123159329726664),(1932,11364059124102127386683),(1935,111225344864161882050404431),(1939,136905372663977),(1940,122608969900226),(1941,140203505017057),(1942,108202661326181395658629161),(1943,210022828073063),(1944,8707912661915106189522),(1945,63475763668198435427893396),(1949,1139539913508995228),(1950,4612231016109069262903),(1951,17114579007),(1956,1387144423384752147),(1958,36574175471427834085908539),(1959,1044962121036144806),(1963,126455112474729),(1968,17114603713),(1971,136905372639433),(1972,1121513418693992617),(1974,1121515067961319577),(1975,64078676821784238590795835),(1976,28186763326),(1977,8523224525002509721750),(1979,869297544701878422),(1980,53881774587954),(1983,140202632241335),(1985,1013427028240834708),(1986,114912388505794),(1988,1085497266528444587),(1989,161083554103324),(1991,1085497266528575663),(1993,869298094726373530),(1994,8523265057399156056214),(1995,113262516986039),(2000,1693479915003781176),(2001,4612172442925231693850),(2003,8634080632029593223327),(2004,1414199006430838810),(2007,1013428677173092512),(2010,138552223965370),(2012,58035449946521208748359848),(2013,842270998262964375),(2014,3542180232303621799964),(2017,111225344864161882050142255),(2018,15034122365),(2019,16913268948),(2021,25637666878),(2023,69827109388350),(2027,210018935758913),(2028,1053968770869780564),(2030,210019607298175),(2034,15705358435),(2035,1144042963648446502),(2037,1693459024282853480),(2039,128658296529007),(2040,932350688801276086),(2041,13208922725546103660648),(2044,12214804537),(2045,75264192569183745544298681),(2046,127007687491747),(2047,1693419987324641335),(2050,139653010636968),(2051,1062978719843868847),(2053,1058466322848170138),(2054,227066198753383),(2058,1711499815500619836),(2060,12483272765),(2064,138554573144173),(2068,127007687401635),(2069,563016481123082296),(2070,12885925949),(2074,1414166021283471386),(2075,16980467899),(2077,207270828228735),(2078,136352328237113),(2081,13208377722364716572713),(2082,986394983572717723),(2083,986399382089195682),(2085,13209012799739688190056),(2086,14094393464880413196415),(2094,106663500767381),(2095,1144014369366941753),(2096,1058467972921122978),(2098,7261696920056801952941164018335840),(2100,9372063014105919062136),(2103,100065759666233),(2105,837753097467387927),(2106,9372026969915737309268),(2114,1135037411111706780),(2115,105565600006207),(2119,1085497266528592047),(2120,8633941019887630368831),(2121,8634112164370051965032),(2124,102266796236863),(2128,207273647194239),(2129,1053968765165707368),(2131,55617340003330373889319048),(2132,210019607330943),(2133,207270828261503),(2134,864793391560335464),(2140,1085480772847411358),(2144,959373384130732181),(2148,12684951717),(2149,25637666926),(2152,7859231816388424515733),(2153,6490896017779829669019916712968252),(2156,52177918696913520918137652931048202258),(2163,1080990367829262441),(2165,71637525696215513090637978),(2166,1080966176425631856),(2170,131953878958207),(2171,139654084378792),(2173,1121523865665396945),(2174,8080619770170916159637),(2175,8523251547150365376687),(2178,1720514711740301542),(2179,8707921675710759395486),(2182,105561639608375),(2184,918840439406518426),(2185,1711436585461702721),(2186,1022421581300023446),(2187,1490995),(2189,6715159835566370603064),(2194,229254751731767),(2196,14094897809208430428191),(2199,1121515067961434281),(2202,8301904131263286288537),(2204,544992736429383753),(2208,544992184660123679),(2209,71032730672951778725888163),(2212,2804229396314603225116),(2214,864760955564572776),(2216,10625756950164750401559),(2222,17114448059),(2230,1013431975909269661),(2231,11437846116895210397755),(2237,138554573168797),(2239,255045269800963724391762772009),(2240,139653682085999),(2242,136904298651801),(2243,139654083764327),(2247,127006882062499),(2250,92367500353595),(2253,767580858404659458988239634470),(2255,105563317280823),(2256,132506721845357),(2257,123157785935999),(2259,136904768757913),(2260,1121523865664954521),(2261,8264898011888731611232),(2262,9187559539076863951001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2304538 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33241328a3b1e65 0x25dc2c88fc512da 0x165c132895c8757 0x16cc095896d1e66) (w 0x52c24680bf0bae 0xec1d585110ad6 0x23416d82e1037e 0xa1c31b8b0b10b6)) (q (w 0x26ba046ca6f018a 0xf8205fc3d704d2 0x18dc58580c5877a 0x13ac4bb412b94de) (w 0x9a6537857f1242 0x25bc53786370271 0x257209cc71700b6 0x262c09c819b0cca))) (q (q (w 0x29bc31b812b04d2 0x16c046801b11ae 0x16c091803a80b7 0x29bc4a586370092) (w 0x252c53786370186 0x16e1c2872a8093 0x49c024408d9f72 0x12653786771296)) (q (w 0x6dc17083851c09 0x48e2c2896c8187 0x30c03e805518ba 0x1bd40db861b09ce) (w 0x1562f885f30dee 0x1bdc02a808d2155 0x2a7c52282670072 0x1c0c45287571132)))) (q (q (q (w 0x15649b898b05fa 0x114c855885b0119 0x291402a8e2f0c26 0xe44c787031132) (w 0x24dc4c582fd14de 0x25743e488d680ab 0xc5c0a580ca811b 0x7c04680910ada)) (q (w 0xc5448b408d88ba 0x6fc88a8d308187 0x4ae23289ae824f 0x4e631c81b70c35) (w 0xd9c38c84c1017d 0x2fe4528757126e 0x1554089871907b1 0x22644528a9f0eae))) (q (q (w 0x23c44b78b1f017e 0x2fe49b85250e2e 0x4e40a5c4e70e65 0x1344299898b017e) (w 0xed41e383c50076 0x3c4b68735070a 0x2fe0248a6f0cee 0x115402a8315011d)) (q (w 0x4e437b85f11736 0x29bc33b86391c5e 0x15605f804908ba 0x12422e845308b1) (w 0x66e537863500aa 0x9a604d90451b7d 0x25b42c88e2912ed 0x307c0d5892104d2))))) (q (q (q (q (w 0x19dc0cd918f0c26 0x66e537863500aa 0x6fc49080c50075 0x463c309861b0356) (w 0x2db2062c63508aa 0x3142f88c1f082e 0x18d4024845d00aa 0x2320d5c19b14de)) (q (w 0x6ac490802f128e 0x3142f88f110076 0x117453786350336 0x23602a80bf0092) (w 0x31627384e30b05 0x14942cd8a6d135d 0x7345f9419b8982 0x3a2407d8e2707ba))) (q (q (w 0x26bc40288250b52 0x205c53786c70eda 0x22943ab8899148a 0x130431988a106c6) (w 0x3aca0d5cb1f1136 0x380437883e9196a 0xe540cd81ab088a 0x171c31984c11a02)) (q (w 0x2a7c44d8a7f08c6 0x2c7c44c8a45110a 0x6ae33f89868337 0x25bc046819b1315) (w 0x12449b805511e2 0x15638b80bf131e 0xa4409c85f11735 0x197a046c6391c5e)))) (q (q (q (w 0x66e58f8899148a 0x15453786351479 0x7340cd898a839b 0x25bc47880bf131e) (w 0x12422e8055011a 0x66e38b867714de 0x19e03380fb1595 0x26bc21f8a8108d5)) (q (w 0x18cc0d5801100ce 0x226452288a1102e 0x19e58f88a30f22 0x2bc1d387870fdd) (w 0x1bf421f872b0fd6 0xd5c3f8872a84d3 0x2a7c0338269135e 0x226c44c8a7f148a))) (q (q (w 0x263c16181ab163e 0x25bc47883d1017e 0x12422e8055011a 0x66c38b867714de) (w 0x49c3f6849a80cf 0x2c424f803b1a62 0x15644ae896d0876 0xe1408d851d0a4a)) (q (w 0x2a7c2fe872b1d62 0x19c44c810f148a 0x7344c58b1f08c6 0x15404688f112de) (w 0x12422e80bf131e 0x12653786770e2e 0x1c0444d8a7f12ad 0x24940aa835a80ab)))))) (q (q (q (q (q (w 0x32f468486bb11ae 0x228440b82891566 0x29bc3808899148a 0x423c2878055135e) (w 0x6ac33b8463173a 0x252c47880491216 0x226452282470c6e 0x18e44b7861f0e02)) (q (w 0x25da02ac71714de 0x22c0ff40678b22 0x261c490803f087e 0xaec6c085530aaa) (w 0x1f9c54f89e902ce 0x226c44c883f14fe 0x14941a687051712 0x25b403385d107f2))) (q (q (w 0x3c39c8ecb211e 0x187c024890b0cee 0x252c38b863912de 0x23653782890c6e) (w 0x1560468055131d 0xe141db8b4f131d 0x18e44b7861f00aa 0x2d3a02ac71714de)) (q (w 0xd74196408d870a 0x6740cc88b3191a 0x1f9c66189d718a2 0x1a04152889b1132) (w 0x34c38c832c817f 0x1c0444d80bf0fce 0xee44b6803b09a2 0x6ac046898f001e)))) (q (q (q (w 0x242c49082a5070a 0x25bc02a8049130e 0x29bc31c88f10e2e 0x3b2c7e5408d8c3e) (w 0x22645228385011a 0x18e438b896f0e02 0x26ba046c61f14de 0x197c39583a50b36)) (q (w 0x242c0d58737131e 0x1c0444c8a450092 0x187c31c896f00aa 0x134438b896d011a) (w 0x261a05fc8bb14de 0x49e1d187290d7a 0x197c65e859b0255 0x1c0444c8a450356))) (q (q (w 0x187c537863912de 0xec087871712da 0x19a05fc055017e 0x25b405f898f0e6e) (w 0x27b202ac08d00aa 0x261c34086bb12ae 0x6ac65e872b074a 0x263c093889b14fe)) (q (w 0x22645228055001e 0x29bc31c896f0e02 0x1c5c024890b0c3e 0x22743b1898680ab) (w 0x1c0c44d889914b2 0xbac4c789771802 0x1c942e380491216 0x2fe27e898e811b))))) (q (q (q (q (w 0xc8c370408d811a 0x29bc33b808d12ee 0x1247ee805580aa 0x24dc024890b0422) (w 0x2ae4485412780aa 0x312c8ae89208257 0x1b8c37082670a12 0x45420cdca6f0cee)) (q (w 0x1c6458183d9010e 0x187c380889913ae 0x8a44f587a10336 0xf0449082f10356) (w 0x25dc007896d0b36 0x15e40f4419b926e 0x1f9c7ff832d0c3e 0x1fec3fc87dd14e6))) (q (q (w 0x3c4b682f10336 0xd4c024890b054a 0x49c4c783c11242 0x15449b808d12ee) (w 0x263c1e08921070e 0x24dc0468977024e 0x156024890b00aa 0x3c4b689471051)) (q (w 0x23653780551316 0x49e39984e122b9 0x25dc09384eb1241 0x18d433b86e1011a) (w 0x23653780551316 0x49e02a84eb1315 0x25740248a051215 0x262c5378359128e)))) (q (q (q (w 0x1ae446b419b80aa 0xe7409389770336 0x124485808d131e 0x23653780551316) (w 0x251c093c7b112b9 0x262c046892114de 0x6ec3ec419b80aa 0x29bc02a898b0092)) (q (w 0x17e02f82788377 0x1c5c02a898b1066 0x7a619087d8839b 0x16444b680290376) (w 0x262c0248a6f039a 0x2a1a024c97700aa 0x12402f81bb8ace 0x262c04689210336))) (q (q (w 0x12638b8a6f00aa 0x423c288864f0dc5 0x17e29289be80ab 0x263c02480792125) (w 0x29bc56087b5001e 0x16cc2d78308811b 0x1bf40248677014a 0x23604687b514de)) (q (w 0x66e30f8e6f1ead 0x22fc53982eb0e01 0xe141d9872b1216 0x66c148865b098a) (w 0x19dc537804902aa 0x4bc063419b931e 0xa3c144802b0076 0x1424327801f0dc6))))))) (q (q (q (q (q (q (w 0x177c2b0850f0a22 0x25742b086fd0336 0x29bc0248155011a 0x196c02a401f8cee) (w 0x7c0fc8289076e 0x29bc37e80490cee 0x2344ae8aa902aa 0x1c1c1ce8d00803f)) (q (w 0x14441b7892100f2 0x263c0248a6f0a1e 0xa4433b86e680ab 0x1244c2408d94de) (w 0x261c35a8a9a818f 0x1e438388a110ca 0x3f9404685111296 0x29bc4c780c70092))) (q (q (w 0x23600f88d70606 0x29ba0cdc5110dd5 0x43c4f641cda342 0x1424015803b01e6) (w 0x67c370822b0a1e 0xa3c1448c4503ae 0x4432781cd04ce 0x1bf40d5867708ba)) (q (w 0x23c400f88d714de 0x22645228a8f0ea6 0x1c04450898f018e 0x1247ab871712de) (w 0x25b405286e0839b 0x19dc72e895d0b2e 0x252c28880490dfa 0x236537808d039a)))) (q (q (q (w 0x20a20cdc2910335 0x3c4b68a6f1cba 0x224c48541ff811a 0x25bc00881d70342) (w 0x234133829111e2 0x1bfc450875314de 0x1c5c00f88d71296 0x75e06381ff0f06)) (q (w 0x2340eb8a630345 0x25b2046ca6f0cee 0x31c00781a396a2 0xc3402a890a83af) (w 0x17441fc83fb05c6 0x73453786770dce 0x29144c7872b070a 0x1bfc44c8a9f03ae))) (q (q (w 0x2344a580c70f06 0x2a7c0eb81cd0522 0x252c3c186ff1132 0x20da02ac0c714de) (w 0x15742ef8e8702a6 0x2944b6859712ba 0x1b9c37086cf0512 0x7c00d808d0dfa)) (q (w 0x12402a85110336 0x25da00fc67714de 0x7e00f805589fa 0x29bc046c6771cdd) (w 0x428c0248f570c3e 0x7e00f898f0092 0xc7a052ccc90191 0x1244ca40c98092))))) (q (q (q (q (w 0x66e4ae801f1316 0x262c0cd8f6714dd 0xcdc42b41cd803e 0x7344a580c70092) (w 0x28e44858e3311e2 0x75e00f898b14de 0x2f7447881970b61 0x7446b8a6f066e)) (q (w 0x66c0eb84430ace 0x7344a5801f1316 0x368c2ac41ff818e 0x5d4647807d032e) (w 0x39b41d483b118e2 0x24840ff890b0622 0x159c4bb844309d6 0x7344a581d70abe))) (q (q (w 0x29bc00f898b0336 0x7e06380491fca 0xae415d80fd1a2d 0x11ec6c086f10a52) (w 0x7c49b83630356 0x219c41d886114fe 0x31c2218fe50c12 0x5d438b896f11e2)) (q (w 0x264a0cdc04908ba 0x3f942c8896d001e 0xb2a0e6c0c70092 0xe5c40c88c1151e) (w 0x2c14595886710ca 0x7e47bf41d78886 0x20fc14f89211716 0x3c4b68525010a)))) (q (q (q (w 0x7344bb81d7131e 0x32446b8011130e 0x23c40ba819b033e 0x1247f28a6f0d8e) (w 0x31c22e801f126e 0x2bb2042ca6f1cda 0x29bc10288d70b72 0x31c22180491fca)) (q (w 0x25dc29280851216 0x449443040c98b22 0x149406488f11e5a 0x31c22180491fca) (w 0x215a064c0851216 0x25b4007898f08d2 0x124042890b0192 0x22da042c01f126e))) (q (q (w 0x2a6a064c0270a1e 0x25b4432800f2302 0x3f9437f85251142 0x2144c58079018e) (w 0x31a0cdc45d0092 0x2144c580791bfe 0x2160cd845d0092 0x7c0cdcabd126d)) (q (w 0x7364b78fa0833f 0x22645228bc3130d 0x25b20cfc0c7033e 0x67c4c7800f0b36) (w 0x191433b8b8683af 0x7fe53780851296 0x19a102c19f017d 0x263c007896d03fe)))))) (q (q (q (q (q (w 0x99c37341ff833e 0xd8c2ef813507ba 0x19dc10289770a22 0x25bc042894b14de) (w 0x7fc0e688a50eae 0x1c5c024801f126e 0x235c2cb895d0aca 0x3c4b680851296)) (q (w 0x3a7a00fc19f131e 0x91c51989af0a4a 0x14442ae85d503f2 0x6ac537820512ee) (w 0x25b4042894b018e 0x75c0cf898f001e 0x7fc0e68899153e 0x20a400f87170092))) (q (q (w 0x67c4c7800f12da 0x262c024881e803f 0x3d9c4a540c7803e 0x7c4c58a6f010a) (w 0x11fa00fc0c712ba 0x218440940858d6a 0x2e743b140c78022 0x1c9a0cfc8b1117e)) (q (w 0x2ea20d5cb191172 0x2fd47cb803b1f76 0x376c1328e67042a 0x7362f782ad16da) (w 0x240a0ebc1a10c81 0x3d8449b41ff892a 0x2bb441e87e315ee 0x261448588d70886)))) (q (q (q (w 0x11842b4856d1296 0xf0449087250abe 0x184a102c735040e 0x1f8441d85570876) (w 0x1c942308087141e 0x8a64858b89070a 0x8a2123c56d11ad 0x157c12382e30e12)) (q (w 0x8a61e082050e6a 0x369c134c5951a2d 0x25744788ae51022 0x1f6c3f085e914fe) (w 0x21c4c38a0f1cf2 0x91c485828785d2 0x3c114891712da 0xe14392855f08c2))) (q (q (w 0x81479589210e6a 0x25b2114c3c11712 0x467c73c4287850e 0x2e24490828714be) (w 0x8a42f082471216 0x157c230856d001e 0x3cac39a83850e4a 0x1cd410383c1040a)) (q (w 0x22c42928820840b 0x12642498200840f 0x1a8c2e483991f46 0xd944c3801f1fca) (w 0x8064c282e51312 0x3e410186831ae5 0x2b8c19589cb0576 0x1fe43f488b10f9a))))) (q (q (q (q (w 0x20843e281a7034a 0xb941b28883107e 0x40d442389ca81f3 0x3062114c7e91162) (w 0xaec15c8af5007e 0x179c11487d10fba 0x194c08180f90bca 0x445c4c288590402)) (q (w 0xb941b2800f12da 0x26241e089211216 0x18f48d48428807f 0x13dc4588a5b0fba) (w 0xfc7958049202a 0x40b41e08921210e 0x262449b890b05ca 0x1261e7841a807f))) (q (q (w 0x45bc4c28f2b0179 0x24841a780491ba6 0xfc4c68937040a 0x3e61e087dd0fa2) (w 0x1f3447886950091 0xb9488b87c503ae 0xd3c01f898d0206 0x1264858985126e)) (q (w 0x3cac007869506f1 0xc8444b83d48207 0x1d043d0810314b6 0x261402485e50bce) (w 0x242c17285c71e56 0x1fec102870f1312 0x35406980d1069e 0x3e43f49087206a)))) (q (q (q (w 0x2484007896d126e 0xf0401f898d017a 0x12605d826a807f 0x40d40b285991919) (w 0x1ff459c8cb51afe 0x45bc3ed8a7f0fce 0x2a1c321898511e2 0x3c4b682050e16)) (q (w 0x263449b890b222e 0x421c490803f000a 0x232a01fc04d0782 0xfe39a803f076e) (w 0x1d92068c6af17a1 0x125c26d40d38b36 0x35627786a7087e 0x263a07cc10b068d))) (q (q (w 0x19744904103807e 0x8065098a0c83af 0x81609f84f90dd9 0x3360668f150dc9) (w 0x274a114c443188d 0x32f2123c6230886 0x18fc546426b8d62 0x1b400081ea850f)) (q (w 0xa3e694837c83d7 0x2b5a165c63315f5 0x1be42a243098c7e 0xc8654a8dfe863f) (w 0xc8e1b48d8d13d1 0x2d9a1a3c3591dad 0x16246df803b1aa6 0x350c8309045060a)))))))) (q (q (q (q (q (q (q (w 0xab4637852f16da 0xd6e007878886a7 0x26244c286a3130d 0xd9601f806686bb) (w 0xe563c4836792da 0x26321cccd4b1abd 0x2f21adc35b072a 0xd6c39a83bf076a)) (q (w 0x2c9450743958f12 0xa7473c43a79682 0xce21d5c52505d2 0x25b446b890b05aa) (w 0xec639a83850302 0xede1ad8789072a 0x32245258631126d 0x3ff416685390fbe))) (q (q (w 0x195469e8df5032e 0x23c44c384f90bc2 0x163c4f643c78c7a 0x21442868ded1a96) (w 0x1f7c3f08a4b1076 0x2df21eac52509f2 0x6644e18741087a 0xb3c16683910112)) (q (w 0xb9c292893707aa 0xb3c6448c62859f 0x445c35482e7078e 0x139c1c2898711e2) (w 0x13440c08977076e 0x18f401f82830072 0x1cd448c8733072a 0x242c30f835b0f12)))) (q (q (q (w 0xd6c0c0896d072a 0xd7431d894b1312 0x153c02489f8859f 0x1c3c688871f079e) (w 0x19c4c640498abe 0x38441d8896d06b7 0x183467e898f001e 0x3fec38643b1859e)) (q (w 0x386a1d8c2cf0762 0x2b5c37b82d90472 0x1b0c15b81b7062a 0xf1e18b890c876f) (w 0xec16b84e70c35 0x1cd41e281310e1a 0xf163c482d78e66 0x15cc37b80b71621))) (q (q (w 0x86c15b81b7076e 0x25ac1d588d4816f 0x33e4609421b9212 0x1d5c3f18c091202) (w 0x24045848902856f 0xadc42a883d1682 0xa746ba8e52856f 0x241a1dbc8cd1192)) (q (w 0xadc5c08933040a 0x81610d8573076e 0x2e044698b091265 0xb343f088510a4a) (w 0x86c10286f10c3a 0x65c0e086f30ae6 0x10d430d85e10be6 0xa0c171803909ce))))) (q (q (q (q (w 0x1cd41c281310e1a 0x3c37e87330e16 0x25dc27e8788840b 0x1e241ca8205131a) (w 0xec4167898906ba 0x1ccc17b8734840b 0x12246918436856f 0x13842f981c103c2)) (q (w 0x139c21a8f4f1056 0x4c438682830072 0x1ccc38587350ac6 0xd74102898d0f12) (w 0xd7416783c5059e 0xd4141807a83c3 0x22bc0f0407b8072 0x7864bb8789001e))) (q (q (w 0x3b418a80f1175d 0x33f408181e081db 0x8167cb83428207 0x43d2166c57d00ed) (w 0x4a400342cf9c72 0x2db476782648253 0xe56664854885ef 0x295a1d8c5f70cdd)) (q (w 0x3cca1dbc0eb0b66 0x27fc08580df095e 0x1bfc52086d881bf 0x34dc1418582878b) (w 0x183c5d28588879f 0x3b0c2a543d593fe 0x2b9468c43d9885a 0xfa617f83590b8a)))) (q (q (q (w 0xafc17c81650159 0x291439642f98576 0x328422f87f70d66 0xca40e390ed2226) (w 0x105e0b2818b071a 0x36401685ed107d 0xbec03685970a7a 0x1dfc3ca841716f2)) (q (w 0x1d943b087ad0f86 0xd6417c80410ed2 0x35fc14f8d1314fe 0x2a6407b89cb0982) (w 0xbe652c87e7071a 0x20fc2e385790b55 0x272c260829f1dce 0x1f9c1c68a9901ee))) (q (q (w 0x194c00f441794b2 0x106e3b488730d0e 0x272c260829f1a26 0x1f9c1c68a9901ee) (w 0xbe617c86c714b2 0xf8c15d4435926e 0xd6414f82e3063a 0x60c36188f087c7)) (q (w 0x2ee46b7801d1216 0x1c4c46b8569068e 0x19741ac829f1bc2 0x26d403b8a7f07c6) (w 0x60e7e2895d086a 0x197430688070671 0x3b84263890b073a 0x16444b690150a5e)))))) (q (q (q (q (q (w 0x22a433b818312ee 0x80a1a3ca5906b2 0x1f7416981a5034e 0xe7445f80451afe) (w 0xca448589cd175a 0x12144a5404586b2 0x1e543dd80451ed2 0x2f943428d931dce)) (q (w 0x1f9c4c28989230e 0x1c942d285910306 0x25dc1a38a5906b2 0x362022c2f9126e) (w 0x2c451e41a5805a 0xe74030890b0936 0x343c1158d13057e 0x7c329893712da))) (q (q (w 0xbe43f38a7f053e 0x164402286c70306 0x22a426086770b4a 0x12e2022ca5906b2) (w 0x1144bb41a78886 0x239417488c6808b 0x59439e42038c92 0x18c3fe8d7f0442)) (q (w 0x231c47988ed073a 0xaec51887e711ca 0x29fc1ac829f0406 0x3d42cc8d1685a7) (w 0x322410182bb0082 0x29fc3e9855f1c66 0xd1e3fe898481eb 0xd1c48580f51759)))) (q (q (q (w 0x1846be82d312da 0x32241018a310576 0xd6414f87d31c66 0x251c2af87e714fe) (w 0xbe449b80450306 0x157c72c870e81eb 0x11421a818301ea 0x87207ac98f008b)) (q (w 0x13943384183808a 0x1c5c01f82788407 0x165c4b4421d8306 0x60c022821d12ea) (w 0x8ac7c5822e843b 0x3d40c1836685a7 0x60e646832e81eb 0x15e429581651f51))) (q (q (w 0x330c32c818285f3 0x3d8402a41838fce 0x178468e8d7e868f 0xa7c489883f070e) (w 0x7021b3c0f50fce 0x142428881b11d92 0x1b8437186150c26 0xf8e2b088d68363)) (q (w 0x1d9221ac52512e5 0x8ac21ec40905f2 0x29fc17e8ae106ae 0x296445484c10fce) (w 0x171c00780f5086a 0x10f221ac53b00aa 0xaec1ab822b0a7a 0x10d434782fd15c2))))) (q (q (q (q (w 0x3d43f38a7f053e 0x130402a85c7001e 0x10d652c83591152 0x3c21a85251265) (w 0x401c32c893a886b 0x178433b83851afe 0x17ac3408182887b 0x7e421e87348307)) (q (w 0x29644548435107e 0x10f614f87e700aa 0x7ec21e8f3f0655 0x17840c1893b0cde) (w 0x1f9c14f8933107e 0x22a42608677001e 0x10f621a8a5906b2 0x20fc1ab83230835))) (q (q (w 0x1b1c53f829f05fa 0x10d452c88a90982 0x1341b3441b887a 0x2964454867700aa) (w 0x7c20d843d086a 0x20fa1b3ca591152 0xd6414f818305f2 0xd9a0c1c4c10fce)) (q (w 0x60c1054367868e 0x60e52c88a90b36 0x20fa105c0f51315 0x34b468c441b85a6) (w 0x20fc44c822f153e 0x1da43d685250e06 0x130414f8a310456 0x335c2e283571152)))) (q (q (q (w 0x29fc52c83470416 0x29c659443586b2 0x9d465083dd0712 0x1ebc2f289371e7a) (w 0x1d5c450875313d6 0x8bc3178703114a 0x14ec5f281eb0f5a 0x1e043b487c30576)) (q (w 0x1f9c14f84c10e96 0x22a4518822b06ae 0x29641a3820b19ae 0x8bc1f4835914fe) (w 0x10243d68579107e 0x14ec5f281eb0b8e 0x1e043b487c30576 0x1f9c14f84c10e96))) (q (q (w 0x28c4115835906ae 0x29fc02a820b19ae 0xfa652c83471152 0xcb47d4825108bd) (w 0xfa4128c359053e 0x1da43e187e717ca 0x22a42608a310456 0x29fc1058cd706ae)) (q (w 0xfa652c8359068e 0x10241f481830d0d 0x8c43a85c70a76 0x22a42608a310456) (w 0xd1c1058cd706ae 0x60e53f8a5900aa 0xfa64b8859712c5 0xb41c5845f1afd))))))) (q (q (q (q (q (q (w 0x165c21a8db2805b 0x944020802d01b2 0x60c1fe83e917ca 0x1da43cd87810f86) (w 0xaec1ab822b0e96 0x13041058cd71462 0x3c1b383471152 0x29641ac8717053e)) (q (w 0x106a016c7e714fe 0x13043f3829f05f2 0x60e52c859b1152 0x2de415f830303d5) (w 0x1e043e180310306 0x25a43a587690eca 0x15dc2cb859b0d1e 0x2f943f38a7f053e))) (q (q (w 0x1b1c45484c10d0a 0x29641ac80f5005a 0x2a640d285ec85f3 0x17b40c841a59afe) (w 0x26620c8c39f0742 0x3b8442d8baf1c42 0x64433c897520be 0x19441f81a5070a)) (q (w 0x1e043e181eb0a7a 0x1d2c3b487650f36 0xc0418180fd11e2 0xca45bc82bf05c6) (w 0x2f943f38a7f053e 0x22a426086770d0a 0xd6401687170d8e 0x4640d2434794b2)))) (q (q (q (w 0x14f4032883f01b2 0x16a445487e7053e 0x59486c411994b2 0xc040c58001034b) (w 0x1eb412881190576 0x6e43b487950f76 0x1f9c53f829f0b52 0xd64260868517ca)) (q (w 0xd9e1a38a591152 0x62c128804b0349 0x1e6c3d687c3107e 0xa7c3a5876905a6) (w 0x13043428be50fce 0x12e52c88a906b2 0x3ea412881650f7d 0xc40d2c04b01ee))) (q (q (w 0x1f9c1a3836712d2 0x1b1c342835917ca 0xd9e17c8a59005a 0x46441f81910659) (w 0x12c15f853d00ca 0x1f9c53f829f0062 0x26ac17c83591152 0x6e43dd87950b52)) (q (w 0xd9c01686c712ca 0x692025ca5901ea 0xd643428be50fce 0x466105834714b2) (w 0xbc1ab85c70811 0x82c08c81c70602 0x22a4260868514fe 0x12c29d8a59005a))))) (q (q (q (q (w 0x8bc018898e8233 0x15e43d6829f107e 0x166c3b487c304a2 0x2f9434288a90982) (w 0x29641ac802d0d8e 0x262a018c1190fce 0x1f0c0f581a58606 0xafc3a587690f02)) (q (w 0x4642cd803116f2 0x1a14260804b0a76 0xd6414f88a917ca 0x3d43f38a7f14b2) (w 0x1b2025c9890063 0x1e043e181910b2e 0x17943a387490f36 0xcbc4c280410bce))) (q (q (w 0x88c68988f10eba 0x263c68783011ff2 0xb407a87e71316 0x13040258b790062) (w 0x29fc1ac82bf01fa 0x2964454801f0ca6 0x3d40d2829f107e 0x10653f835916f2)) (q (w 0xcbc1d0857901b1 0x1d2c1118d13131e 0xa7c3bd87810f2a 0x22a4260802d0fce) (w 0x1b208cca5906b2 0x14f40218119034a 0x3f45bc80f50082 0x29fc14f8359057e)))) (q (q (q (w 0x24044a8906e8083 0xc0447882eb1212 0x2bc32c8d7e8087 0x3d43f3829f107e) (w 0x1022057ca591152 0x60c06941198af2 0x2964454822b0982 0x14f408c40d38082)) (q (w 0xaec1ab8d0f015e 0xa7c3fa83011532 0x130401887e714fe 0x2964454822b06b2) (w 0x34c20440af8082 0x171c53f82bb0a7a 0x1304169883f0456 0x10452c83591152))) (q (q (w 0x343a08cc357053e 0x29fc14f830317de 0x1304020822b0062 0x82c46b8a591152) (w 0x2964454801f0ca6 0x15e466684088307 0xe146bf8a9902ca 0xb4c41f88f10cb6)) (q (w 0xa7c2e38155015e 0x1d8402581830fce 0x296445484c10456 0x130405641918082) (w 0x10452c88a90456 0xcbc1d080d8815b 0x2b400081650656 0x3b9c0e3800181a6)))))) (q (q (q (q (q (w 0xa7c3a5879b0322 0x1304020822b0fce 0x34e52c88a906b2 0xa4402188e712ed) (w 0x2bc19688f1070a 0x34c2d280f706ae 0x29fc1ac829f0096 0x82c0c183d10fce)) (q (w 0x8ac32c86868087 0x2b40e384168097 0x2114025883f199a 0x1da43a5876110e6) (w 0x35fc54c816501ee 0x1f9c14f893f071a 0x1304020822b0062 0x296407a80431152))) (q (q (w 0x1d2c3cd80008097 0x10411587e7053e 0x296445483590982 0x3dc62a832c8003) (w 0xa7c19481c70002 0x61ac80430fce 0x316477380af0231 0x12c0218a7f232a)) (q (w 0x157466940018002 0xb4000898e8083 0xb651f82ca8003 0x2d2a021ca770055) (w 0x3cca025c0010602 0x36a413b40ad90fa 0x34e3b78008815f 0xc7a06cc42d0a89)))) (q (q (q (w 0x13fa07bc85b085a 0x340154119846e 0x60e18c8ee882cb 0x55432b840316e9) (w 0x60a0c8c0190632 0x29744be41838522 0x52c15b41a5926a 0xfc4bb414b8c26)) (q (w 0x7ae2f7814a8373 0xd401b82050799 0x374252802a8417 0x37610a820d01ce) (w 0x39e46b8aed1215 0x88e03b855f0599 0x151442e8ce106f5 0x8be2b085710e3e))) (q (q (w 0x269a128c62d1601 0x203c225427782aa 0x1bf40778704856f 0x18fc2f78482857f) (w 0x19d4272886e8597 0x15140648432859b 0xb7404a82d88193 0x2644311894e812b)) (q (w 0xbcc47842d98da2 0x23dc2dd88e885f3 0x37ba180c8ed11e6 0x2bb46da883d0dde) (w 0x110c0d0808705e6 0x21c2f1818685e7 0x61e22188c711ea 0xcdc8bf85e311b5))))) (q (q (q (q (w 0x61e3338443030e 0x261449b871511e1 0x2624002898c868f 0x251431582f286af) (w 0x1802179c8eb11a2 0xd5a1accf710fba 0x164446a43678e2e 0x11a449b438b8ace)) (q (w 0x21941648556873f 0xb2644c8a9f1142 0xbd400a882f04a9 0x56377889913ae) (w 0x27e4085836f0705 0x34dc2a68dd70946 0x2c01a852f0432 0x278406f802a8433))) (q (q (w 0x3ac1a28c75094e 0x9563c9899c81bf 0x3ac1a5817f07c1 0x14bc4fb8bdf0262) (w 0x4bc06f8d3682ff 0x5fc4fb852f0262 0x10aa06fc0eb14ae 0xfca097c0df0a5e)) (q (w 0x941188ec30182 0x151410c836f02e2 0x34dc1ea84a30a9a 0x2c075852f024a) (w 0x295c09783ad01be 0x1d8c49a417181d6 0x301c44d836314b2 0x40f439383ef0e06)))) (q (q (q (w 0x5fc815894282ff 0x5fe4c5903d149a 0x8c63958a471579 0xbd62818941135a) (w 0x262c17a801f02fd 0x3c1db8171021e 0xab41de82c682e3 0x2c075803502e2)) (q (w 0x295a0b8c12f01be 0x94761417f81d6 0x14bc5c1854d0432 0x34dc09780df006e) (w 0x5fc0b8852f0ace 0x5c41ea854482e3 0x37c00580eb0a5e 0x1a5c3914171825e))) (q (q (w 0x3e9c11a821913f2 0x34dc52b83d50946 0x3ac29781710302 0x37e09780df0016) (w 0x1022097cc311979 0x40c12a417181fe 0x86682283d482ff 0x8d658a8621156d)) (q (w 0x25e212ac0730219 0xaaa17ac9490c56 0x4fc37642ab8be2 0x170a1c1c977126e) (w 0xe86490838d1a9e 0xd421dbc6d50b95 0xd4646a8909010e 0xf364b6846f1215))))))))) (q (q (q (q (q (q (q (q (w 0x235c1e680870b41 0x64c7b4801c87ab 0x1bec76a86148327 0x13e41c143e18072) (w 0x9942a6438392ee 0xfbe059854e87d3 0x4e09e813b0025 0x263a100c2012085)) (q (w 0xabc04a43f38e6a 0xabe0988f0a812b 0x233c4a48173125d 0x110c41143fd9206) (w 0xe401a82828807 0x102614c89f68073 0x160220bc86915b9 0x64a20dc8631542))) (q (q (w 0x3afa0c9c629112a 0x210434981bd042a 0x10ae15685ef039a 0x3e4a21ac6b11385) (w 0xc4453283a901a6 0x10f66df828281a7 0xaa414181250195 0x140424740cb989a)) (q (w 0x8e40fb44538862 0x21f405241f583ea 0x3b8c21681f5035e 0x6418984530056) (w 0x8e604885b4814b 0x97409080f70165 0xec0d981f7050a 0x48600c8313014a)))) (q (q (q (w 0x6ce22885070919 0x7de189887d05b9 0x15220a7c319029d 0xe1405942858dea) (w 0xf041bd40b3837a 0x99476e810b114e 0xac26584cd0a8a 0x53a1bdc10b0486)) (q (w 0x1aac123414f80e6 0x14dc58088e8848f 0x1ff44eb8b4288a3 0x772229c89b1132) (w 0x1944ef41dd8772 0x21fc228809680cb 0x366c1fb40318062 0x6b612f81ac812f))) (q (q (w 0x327a12fc5631b85 0x30c03b43b9900e 0x221432f89c28187 0x11562b485ac87ef) (w 0x261488b82011215 0x38d42b4870f05c6 0x15a4385864711e2 0x23d451a890e88b3)) (q (w 0x2614081898f08b2 0x1c3c171845518ee 0x15a401f870b0c8e 0x2dca22cc0051c6a) (w 0x244465781a1053a 0x263c22c899b11ee 0x115463b89850c3e 0x1c2c323870f05c6))))) (q (q (q (q (w 0x1471a8569007e 0x11645ec909888b3 0x115601f898f08aa 0x1c7433b8a5b1791) (w 0x191c30f803f131e 0x11662b48a390e16 0xfc4c79037059d 0xb3e2b4870b0c8e)) (q (w 0xb3c22a8459130d 0xb3e4c680051312 0xc744c48347111d 0x1c3c32382cf013a) (w 0x1471a85690e16 0xb3e01f898f131a 0x1c744c386771791 0x75c01f898f206e))) (q (q (w 0x26244c791ad14b6 0x148d3861f1ba6 0x15b4387831d007e 0x10fc2ca8c9883af) (w 0xc7614f8f791e1e 0x154c2f584011a19 0x337c3aa80d50e62 0x1f543eb8a45153e)) (q (w 0x17a413440d58f9a 0xaf465b8ce5063a 0xbfc127808101aa 0x261452f88f10022) (w 0x257414f80690806 0x235c1ab894b130e 0x31dc081898f03ae 0xfc070896d000a)))) (q (q (q (w 0x263451e861f059e 0x35649089370fa6 0x242c17482d50eb1 0x75c4c780d511ae) (w 0x24dc01f80e112da 0x14944c682cf1242 0x263449b80e112da 0x93e5ec893681ab)) (q (w 0x34e239837101a5 0x3564c6824f01a9 0x1430f8e6b15a1 0x245c2dd8984849f) (w 0x6ac4784269862a 0x3544c7835704d2 0x19dc81b80050206 0x25b4167824f0e3a))) (q (q (w 0x252c01f898d08e6 0x1fc13841ab859e 0x338c41f85eb11ae 0x257414e8cc30a3e) (w 0x1d5c3e88e0d117a 0x1f74573829d118a 0x1ca44c38393117e 0x6ac48585350726)) (q (w 0x11cc024810312da 0xfc4c78005206e 0xf444c682cf03ae 0x9a44b6407f81aa) (w 0x263c0028181056a 0x93e1348fdc8357 0x25b411182ed0851 0x359447881ab049e)))))) (q (q (q (q (q (w 0x29fc52289d70ff2 0x252c4ae8a0b0f9a 0xd3c14f83d103ae 0x6ae01f898f1242) (w 0xde465d831511e1 0x1c3c4c7892107a2 0xd5c0d584cf0abe 0xfc4c682cf03ae)) (q (w 0x57a03fc0d500fe 0x3b0c72440d5820e 0x19341ed80bc8357 0x88e7ee898e83af) (w 0x93e4588aa10799 0xd22134c9f1126d 0x2f0410a81298252 0xad629d87b084e3))) (q (q (w 0xfc15a84ed21ed 0x347c49b42bd9a0e 0x235c683803f131e 0xaf449090f71eda) (w 0x341c01f8569056a 0x30a215acd071c72 0x263c490821d117a 0x49c683853b007e)) (q (w 0x3c1460d41278a76 0x5b4555820f1916 0xfc42ed421d8bde 0x76e7948f8503b6) (w 0xe6c76d90fb0b0d 0x2c20a81c1006a 0x18540d88db903b6 0x18d410e87d90c26)))) (q (q (q (w 0x76e00f88a88363 0x22c40d885e119cd 0x24845c4821d03b6 0x1c5c03b809b0c6a) (w 0x14ec683812703be 0x1f020d8c7b5056a 0xfc4c781db8d9a 0x6c60d88d070a76)) (q (w 0x14ec0d88a5f1329 0x46146834127824e 0x30c3da41b1824e 0x14ec0ed81270a76) (w 0x30e683803f131e 0x22a445887d11e31 0x28f410e9019003e 0x1dc04d86351242))) (q (q (w 0x49c0d882b50a76 0x1b9a061c7b50186 0x2572093c66f1e2a 0x146c2a441b18186) (w 0xe4c183835900c2 0x77e0ba8ff283b7 0x218c0ef8e390b15 0x263c00f89cb1162)) (q (w 0xfc88241df807e 0x22ac52281df1e4e 0x6c42af801f1396 0x263c2af81da83bf) (w 0xd4c87e421d807e 0xad6162847d0a5e 0x24842a080f51179 0xbdc3558aae857b))))) (q (q (q (q (w 0x1f433b89891622 0x218c52c855b0e36 0x110c45f88bd1542 0x3cbc156896d0a4a) (w 0x1c4430f82b5057a 0x252c10e890b062a 0xfc4c781df06c6 0xaf60d8855f1e4e)) (q (w 0x235c1c98a2d109d 0xaf48978bd31216 0xd8c0d8855f1e4e 0xa1215ec03f131e) (w 0x19dc10142cf80a2 0xac21c803b041a 0xdf42188385077a 0xc142a485452182))) (q (q (w 0xd8c2af8717059e 0xab4613803f131e 0x174a101cb6d1a82 0xdf41de803b02ae) (w 0xc142a48cc92182 0x34ea0abc2ad0e2e 0x15142108be91ae2 0x110c75688d70602)) (q (w 0x5d44a5864d12da 0x2db4167815714ae 0x77c1568c271a82 0x263c15e86cd1242) (w 0x55e01f81b10abe 0x25b41be83850f15 0x252c15a85490886 0x2db416781570406)))) (q (q (q (w 0x309c38b855f1a82 0xaf43668921055a 0x6c40ef803f131e 0x45ec8428b1c82af) (w 0x14bc13282f7042a 0x6c438b81570dea 0x263c15e86cd1242 0x242a0abc1df007e)) (q (w 0x6c42af815703b6 0x242a0abc03f131e 0xa520edc1b1043a 0x157c06440f581ea) (w 0x3261568c27230a 0x1b6c16681010bb5 0x99417b821517fa 0xab461380c90dea))) (q (q (w 0x76c15a80f51242 0x263c0ab8e390e16 0x77c0d8855f007e 0xec2064c937130a) (w 0xa4489a40f5842a 0x55e14e876a8203 0x9c08385671d8d 0x9e0928dbd02ba)) (q (w 0x4961788a4d154d 0xf720aec14307b9 0x3440edc3d7022a 0xc8a440d18d96) (w 0x340c35489c283bf 0x152421890d08407 0x72a10ec2650a8a 0x22ac3ee8a450e56))))))) (q (q (q (q (q (q (w 0x30c4c641cb9162 0xace1599142856b 0x226453685a713d9 0x2e5c5a342bd8e06) (w 0xb3e44c8a9f1a06 0x1bfa16ac01f1395 0x52411c42e98c4e 0x4862b2814f0242)) (q (w 0x1c120a4c50b114d 0x12dc0b242398592 0x83406e803b0942 0x3ac43ba40dd8426) (w 0xb2614e8ddc82cb 0x87217bc529107d 0x62a06cc26501b2 0x1cfc1ee87a704ea))) (q (q (w 0xa8c558842301f6 0x1ac58386f10542 0x29fc010836119c6 0x1c0445287571136) (w 0x3a3c154421d85fa 0x94e12987f08553 0x226452c8a4501d1 0xa8c3a240e99136)) (q (w 0xc1e5268d628603 0xbde6c382a305ed 0x2264522888501d1 0x3c7a074c2fd0e06) (w 0xaea18ec6210d5a 0x34d43b080fd06c2 0xd1e3548fc281fb 0x3b7476185f91081)))) (q (q (q (w 0xd8614e8e7486b3 0x263c8868fe5131e 0x2b4437983388737 0x20cc886898904b6) (w 0x23043ee8a4b0736 0x263c1618727117e 0x158c568425b8206 0x187c386870b062a)) (q (w 0x292c22889768737 0x64c7f943dd9182 0x22fc431898f07ba 0xd642a743f18206) (w 0x2622200c5631066 0x40c4c7872f07e2 0xd640b183e88807 0x1c9a1acc193062a))) (q (q (w 0xe144c4835907ba 0x32441cd84010806 0x2e9c12d890b055a 0x1c7468881030cee) (w 0x1c5c03f8bd9206e 0x432a12dc98f000a 0xbb421543598206 0x100e20d88be87d3)) (q (w 0x35ac4a584811309 0x1ccc4c783e906ce 0x10041f883668843 0x1c746888677174e) (w 0x22b41cd8c91055a 0x3894002898f01a6 0x15321b3c71700fe 0x2104209854511f2))))) (q (q (q (q (w 0xd0a1cdc00b0a62 0x3da447a41298252 0x266c4c885dd05b2 0x4a40fd86611276) (w 0x1c5c03f87230cee 0x140818181055a 0x30c03f8c608253 0x1c5c03f8c6283f7)) (q (w 0xfc60d8898c85b3 0xb661f8809b05b1 0x2572200cc7b12b9 0x21c439344138b1a) (w 0x99484282708857 0x5fc0e68a0322f6 0xb6415686fd0856 0x7a0bfc6c70e2e))) (q (q (w 0x73616c8677039a 0x9c616c87d30191 0x262449b81cd02fd 0xb643e98271128e) (w 0xf741ac417f931e 0xab450141cd83c2 0x1c6c1b1893483c3 0x5fc03342718b22)) (q (w 0x1894478417f92da 0x3f9c1abc357130a 0x15ec248867486b3 0x27ec4018801019e) (w 0xd6463f866f117a 0x5dc0d786fb0a36 0xab40cb81bd02f6 0x5fc4c6896d131e)))) (q (q (q (w 0x1c8c5d3812886b3 0x3f9416c80d3000a 0xd8e1b382d88253 0xaca1b3c17f131a) (w 0xd9c2fb88012192 0x31fc456436786b2 0xccc00482e087bb 0xaca004c2ad06ea)) (q (w 0x4a434985f7032a 0x292c45e886d0e46 0x17dc15941299182 0x4a400483668567) (w 0x26344c7800507ba 0x652004c35902fe 0x4a615990c90d3e 0x187c43184212095))) (q (q (w 0x2541ee83c7117e 0x247b483150b7a 0x2634002807f131e 0x261ac82d902fe) (w 0x242f9863b1119 0x2b4463581cc8667 0x18a41998989000a 0x1fc00483e92052)) (q (w 0x5fc4c680d3000a 0x40dc1b1400985b2 0x64a0e6c17f131a 0x159c1ca4193848a) (w 0x34442a6433384ca 0x8ca1acc2d904ca 0x1c9c462875700fe 0x40c4c780d30666)))))) (q (q (q (q (q (w 0x21042f8800507d2 0x7340c98009055a 0x34e0bf898d05b2 0xd241a282371c05) (w 0xd6469480d30e46 0x7341f485f10666 0x5fc4c680091082 0x2671282d9055a)) (q (w 0x34e321863d052d 0x261a0bfce311b7d 0x3dcc4a58985034e 0x37c0e283c702fe) (w 0x34c007898f055a 0xb647b483150012 0x34c0ba867281a7 0xb1a069c009001e))) (q (q (w 0xea0bac2ad21fe 0x5d40bfc3bb1b7e 0x34c2f985f1208a 0xb6429786fb01be) (w 0xb646e88009055a 0x41140bf8c7481a7 0x941ec82ad01be 0x158c004852f051a)) (q (w 0x5d6069831705b2 0xab429782850df5 0xa3401281751dba 0x34c16c83170ac6) (w 0x1b8451141758012 0x10cc73d8b0b0992 0x126c0628709208a 0x39469485490736)))) (q (q (q (w 0xe141dd803b1b7e 0x1bec007898f01be 0xc4415682d90a5e 0x240c08175062e) (w 0xe6c822417581a6 0x39471882e102f6 0x1bec069831702ea 0x2415682d90a5e)) (q (w 0xc5c0ba828f0f2e 0xab40c080d30622 0x241a9800905b2 0x37c141400985b2) (w 0x12bc5b185ef0192 0x243058a570b12 0x14bc81b898d001e 0x34c8058a2481a7))) (q (q (w 0x175a069c52f1a82 0xeac46b41758abe 0x5ee4b683851992 0x5ec7998c890131) (w 0x9944fb8b630bc2 0x2448580d3075a 0x12ac19d86748133 0x2645128c270bea)) (q (w 0x5ee064898c8133 0xccc4b685910435 0x34c1c2898d02f6 0x9945b185ef0bc2) (w 0x5ee81b80990012 0x72c13886770cdd 0x244c6855f0ace 0x103c2558a19063e))))) (q (q (q (q (w 0x264069896d070a 0x5ec613833b0bea 0x309c19d85f50cea 0x263a04cd03702f6) (w 0x1cca0bdc98d0872 0x34c1c2817b059a 0xd3410a85f70016 0x26440089fb0cee)) (q (w 0x26604c82150762 0x21bc16687330c15 0xcf461385f70012 0x26419f8d410a5e) (w 0x200c45e8c7e81a7 0x33c51584910af6 0x263c04c896d0a36 0x350406983af0a5e))) (q (q (w 0x15342b1855081a7 0x144420828502f7 0x34c132833d184e 0x152204cc099067e) (w 0x264624826502f6 0x3b0c69480f881a7 0x19d420785450ace 0x312413286f713ee)) (q (w 0xd2a07cc0d30132 0x34c07c8c2700a2 0x31ba069c0991892 0x13946df90470682) (w 0x83406f89ef0076 0x16e428a40f98426 0xccc14285630a4a 0x178407c896d1216)))) (q (q (q (w 0x24613805101a6 0x26462488410bde 0x149436f855480a3 0x24485829d02f7) (w 0x21c1c5417f92da 0x242c0bf81a78abe 0x25b442080090bc2 0x26462480d301f2)) (q (w 0xea0bfd037131a 0x57c0e2c4e90266 0x12439a8c770b7a 0x14433580f90426) (w 0x43042a28e7d0992 0x115c132854920ba 0x34c106817f01b2 0x21042f78c270666))) (q (q (w 0x16f20afc0991892 0x3b2c1f681c51f5e 0x417422b815f1822 0x152406c8e7d0992) (w 0x1441a2817f0a8a 0x309c42085ef0cd6 0x3e4109820d04ca 0x14604c8c4901a6)) (q (w 0x227c4de86dd1c81 0x32242a285491d86 0x22ec63b855f125a 0x3e41328c77131a) (w 0x1444fb80991892 0x2f6c138415f81a6 0x139c26f817517d2 0x150c27941758876)))))))) (q (q (q (q (q (w 0x1cc08381750532 0x19dc37b896d187e 0x1c44c74175931a 0x5d444f8c390e76) (w 0x994004890b131a 0x1bdc04c8c4901f2 0x19dc0af805113ee 0x1c681b80d30cd2)) (q (w 0x1439a85bd0a31 0xd420bac98d00fe 0x1f742b3817f8b22 0x9c436d88b10e16) (w 0x25b433b85bd09d2 0x3e0c27941c5931e 0x1cd40e241cb8abe 0x5d438b83250396))) (q (q (w 0x2414c842d085e 0x26462480f904ca 0x57c02889f70dee 0x5d603880d30cd2) (w 0x9940ba840d0a99 0x1444fb80991892 0x1f740bf407180e2 0x1cec4c782711162)) (q (w 0x157c2a1810d004e 0x952013c96d09e6 0x26341928027028e 0x10b4217802b206e) (w 0x3e410680090532 0x27dc37b80991892 0x57c0288341066a 0x1c401d86690cee)))) (q (q (q (w 0x16f2013c0d30426 0x15c06a81330e6a 0x15342a2855f0ace 0x312407c82650012) (w 0x57c1a086f70132 0x34c10980710076 0x1444fb8027081a 0x4cc083854c804f)) (q (w 0x159c02b87350b7a 0xac01d85450abe 0x19b44de84a50956 0x8341328009004e) (w 0x26462480f90426 0x1441a089f70dee 0x69c2df402781a6 0x24c42c6893480a3))) (q (q (w 0x40dc01383f080af 0x60412d896c804f 0x17840a54071804e 0x25b446b808702f6) (w 0xa7431e80270302 0xb6412280091216 0x9c2038c2d900e2 0x26344b6801f049e)) (q (w 0x91403880270012 0x266013802905b2 0x466a014c0270051 0x242c30a8197053a) (w 0x1f7412285350c7a 0x251c0818727117e 0xfc4c7802705b2 0xd82069c0090132))))) (q (q (q (w 0xa14694837d070a 0x242c06985e10dee 0x25b42af8071048a 0xfc4c782d90052) (w 0xa652f80090132 0x25b400480511215 0x146013898d0206 0x1a642f8840d1401)) (q (w 0x14bc16290290432 0xb644a38049004e 0x1c621589368093 0x22fc550846f12d9) (w 0x322403840998e4e 0xb644a3898f0206 0x264013803f00fe 0xfc4c780091216))) (w 0x9c16c89470206 0x498092 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,27985420347),(2,16980582641),(3,981874339568910491),(4,16711639223),(6,873801142919995547),(7,2089179),(9,61146779990770494038151042001816526881),(10,933443363427695248238396645406),(15,15704498285),(17,224855228514332),(19,16712032443),(20,136904701337769),(22,36573843326437971049390105),(23,139653010489403),(24,37222440839318129357596212790377119803),(25,846781816176880901284088234002),(28,15034212527),(30,13020446739),(31,17114800353),(32,1085491219550249120),(33,7969952822025367421084),(34,1878137942335004731),(36,1121523315909288044),(37,563016480854597673),(38,17114603703),(39,105561236906039),(40,623997044287521728625942945919),(41,136352864542825),(42,17114595453),(43,1008922877649182784),(44,116011497177239),(45,25637150847),(46,999919528095285400),(47,4464580494081135149106),(50,3136288802389140717589),(51,15033409627),(55,76171071311253015941808304),(58,500954132431615666213269910339999563784220),(59,136904634491092),(60,126457259958377),(61,140202766459055),(63,16711950460),(65,93696436745360302324047897),(66,4685954937063872413769),(70,1085495066498506861),(71,72846303901342956650905769),(73,873798943896756375),(74,828762947891519640),(75,594269556538370445468782362784),(76,981868290174206007),(77,136903896236219),(80,25234178169),(81,136355549610089),(82,4706053882527096574484179785580697),(84,574473699432974590558946533529),(86,519993456154421085754751131796),(87,945878073062303178507988336680),(88,129758010237125),(89,69822218392806166673662015),(90,959382182505422999),(91,41377089721584384904628152586498138281),(94,1139542662825115834),(95,8456740961),(97,16711131221),(98,120410617798855),(99,69122127675641838656928483194750443545),(100,1121522766153515133),(101,574471886302535611694217109640),(102,4888645092304816222999463773692072),(104,7951496880412847521809884244312120),(108,972894630990676130),(109,873787398823321755),(110,8670884048183659610267),(111,120410818961567),(112,139104932815041),(113,136350717059177),(115,1540331138320056390),(116,4686036011203282346049),(118,77078208523943437877567657),(119,136355549347945),(120,1040442027123564713),(122,129758144192675),(123,972894630990766259),(126,7870446529095372103646574048280608),(128,8892344059559652171929),(129,136905305702511),(136,846775772654704574947863576604),(139,23576414872910430543773720),(140,8744729585569922113691),(142,409863304178294809),(143,279808000517944802415974006812),(144,574471885933533171827502031001),(145,122059884806234),(146,69827109068855),(147,596758434229898198144056148136),(148,9335110950025078030499),(149,206720400826433),(151,72544183289001987957129272),(155,1085491218744877225),(156,1085494517078352041),(164,1013422629590671513),(167,65289853477495015019356313),(171,1396146674501804054),(172,8670987641422529978526),(173,4169446081556575019049),(174,53174961403066621398457646538876485656),(177,855785096552456355),(178,14353287452428698738770),(181,1387141674337361955),(182,129208187412646),(183,66527030845495),(184,3542180232303286394924),(185,4612122903329330618393),(188,111225344864161332294328365),(190,4464580473188065361940),(192,139104932937947),(193,8892235973167320187033),(195,318542515164937742757166504617745502887986),(199,9298240006267967471818),(200,557138307531898618720497770649),(201,1121523315103948969),(205,25234505849),(207,126941897095541769068355639),(209,188031118925897),(210,9187487447940137222208),(212,130305819451548),(213,8744657519176167129237),(214,100067035119783),(216,16711843965),(217,72846340961481884079562888),(218,70126220802706440843501704),(220,17114800224),(221,1121528813870293145),(225,31133455745708161044389913),(228,1085496717980688557),(231,8892344063958369771673),(232,309514328633874666590551998492),(233,732894659248564759864371609625),(234,50516667710399487297460785818942865416),(235,42374274409555564372443363314970845352),(237,11806208974138999439391),(238,9408708769088319774873),(239,2804229396313126699027),(240,1058472920119468215),(241,74962256293718161576476857),(242,1121528264315855017),(243,105565599031351),(244,75264524642091273383379096),(245,140203505025255),(246,767586904140674781940600422438),(248,72846303896839356083912868),(250,8560118007651766681736),(251,58639654561374146215035033),(252,140202833862830),(253,16711893077),(254,1085494518957596873),(255,126037896212163589038473275),(256,279806791444479166608707043369),(257,118487348404147864424038430),(258,7600905337914900496554),(259,209463542505522),(261,76773873942032803291283615),(263,1085496718383661229),(264,210564597424183),(268,8634062623129380282530),(270,36574175475924286283718685),(273,210023768129718),(274,11806208975238511042597),(275,13577312605488242360365),(276,1540287702308937753),(278,886435797668234036681680674856),(279,9335065928325274271897),(280,69827109068862),(282,572023680713711719),(284,299612925378842683916455182391),(285,131956831412297),(287,596757225156414555084433989785),(291,572023680713678921),(292,11806208974138999431207),(293,123157785346099),(296,111225640025578960065405001),(297,23576414949485369715122206),(303,1121513418694000809),(305,1040440377856123049),(306,14295916706),(308,105563317608481),(309,4686017992406524878904),(312,14020534407897295978587),(313,1387175208099717139),(315,1085491218744877209),(316,138553499271380),(319,1585320400517603357),(320,66526158192662),(321,123160269275294),(322,124809067012244),(323,1040455772226904233),(325,70124818809616195329998984),(330,228706941935675),(339,1878059873988960291),(340,8523413698729867526295),(341,8523341629039725543619),(343,122608902725799),(344,70126220865764532677836962),(345,1058448727910678691),(346,16913473621),(347,15053002574194771812418),(350,21104030033893178147398022843131478044),(351,1693485412561920056),(355,70729171052474814881349786),(356,14094708658021329199151),(357,1058472919515340958),(359,933443363796670676404697423928),(361,4021836106215918444572),(362,208922913775681),(363,1148554809748283575),(364,16711844027),(372,206716307038281),(374,1121525515335164073),(375,819724957747134523),(377,524947029146772580556220284983),(378,8486511190181134729257),(379,126034317165496074863132702),(380,92362802389017),(384,218257487716386),(386,1058448729051619482),(387,572023677492092984),(388,69822882502625414641688712),(398,111225640025577860218232911),(400,8855337941833425240137),(401,14020912673430610313261),(408,846779545894019226),(409,1121513418224058521),(411,463910897484898329),(412,170436517363774),(419,111225344855154133039587375),(426,29017208394613598349262876),(427,1121522762327752809),(429,16913268827),(430,131957100691567),(431,9371999958214516793416),(434,140204443672667),(438,8744625990132565426349),(439,112163139592379),(443,75264266360667489172652181),(444,981890284366774424),(445,631421057192363834777443737749),(446,76169411041232687958540437),(447,14228742341),(448,77077876451016667578302624),(449,67706929957095381020368921),(456,170428664832031),(460,58488323967009384682115795535610085401),(461,1121513418291298460),(463,105561639542809),(464,6490965342422693805181001135824961),(467,3357586675382052339737),(473,113262651236535),(475,34156213174251581725868064),(476,571989592027619350),(480,17114603707),(482,4464621031976212234288),(486,188031119573144),(487,1008926727148781770),(490,8043600154836188192806),(493,9408897950512930308279),(494,14094393462681054240895),(495,32342566113838216547549225),(496,70126220951339524345479336),(497,123709622493208),(499,8080646798916378493114),(503,534854479503158219200580075673),(504,16913473748),(505,1556606),(506,9408708775686329204905),(507,1765621069173604417),(510,554657590975200557621465120827),(511,12175729348854992699467),(512,15034122331),(513,1724940787072688201),(514,33249297426094277687582770),(516,909835989534859443),(521,14227873883),(523,3800466173433368616992),(525,1896077572912767049),(526,14631469139),(530,1144019870952112191),(531,841897152841763201380898062356),(532,1396221450084860056),(538,14462819373070820950046),(542,8265145768149601468570),(544,136902688039081),(546,227057674657871),(552,7464421968194166824600753199186017),(553,933437922818690540249880649778),(557,1720444883556638767),(560,14228111443),(563,1860092211704021144),(566,66526158307384),(567,188026689642551),(570,2089050),(572,1032282),(579,111230030850617539734372456),(581,136903493492905),(590,471007627008856278586197265574788331847698),(601,4868357730335843326791920290250802),(609,8892389116999288594608),(610,1085497267535339696),(618,864793395251576953),(619,3763473600595984924690),(622,8892375601800682209456),(632,69827109462119),(634,111225344864161332294426697),(638,17113784417),(650,12618608884295006355538),(651,126045163873535462872596498),(656,572023677089415223),(657,229255355588658),(662,14094319715),(671,1139539913509134509),(672,14094393462681389973631),(675,68010047306142167665787016),(680,129206039650474),(695,136902688120985),(696,2072749),(719,123156577337403),(736,136903493230745),(742,22952968262),(743,13356212885382383886410),(766,8892393620598513213598),(770,1612349146718330947),(774,1121523864859844761),(776,1148531717319377078),(779,6937351677399449172015249145348118),(804,100065759141929),(811,8301940162808614428822),(815,25636626479),(817,111225861386504544165683245),(819,69521278309077307217870931),(834,208915598811181),(836,28253503558),(844,138554573168874),(845,8670987632625430446250),(850,9371999915327724838936),(859,27917959238),(866,38085258972482823352860702),(870,131952670662715),(923,140202833592494),(927,213859441066002),(928,216058464321554),(929,22971951976621062603735068),(930,218257487577106),(932,222655534088210),(933,220457182003228),(934,224855362748446),(935,11363757346092111659033),(936,3088737),(937,3481897),(939,3547457),(941,1720444884228071486),(942,1085496718316200105),(943,3252489),(944,213310356422684),(946,217708402933788),(947,220457316237342),(948,222656205258780),(950,213860246470686),(952,217708537167902),(953,14905446649199556313122),(954,1752110270291730462),(955,225324432140012057319794999319),(956,1085496718383653069),(961,109959283810407),(964,139654084771951),(965,69825095843902),(967,3449113),(968,3514649),(974,233103042428978),(980,3219749),(981,206724293787769),(985,7121289991998116544671),(987,3449129),(988,186922681532441),(990,229254751731747),(995,9371927857733484871702),(999,8560329705973458780318),(1000,3449141),(1001,1121520016569147575),(1004,136905372786872),(1006,3449143),(1010,17114063003),(1011,3416379),(1013,12618824985600273399832),(1014,127008827957397),(1016,23576414949485369715179550),(1017,824257148703932567),(1022,1878057675569782834),(1024,1058449279075770522),(1025,3416411),(1030,3252551),(1034,3449161),(1035,3481929),(1037,405366852450582597),(1038,3219787),(1040,231453774987314),(1044,14228103259),(1046,3416405),(1047,119997325042002836714872873),(1048,9298240000213807407177),(1049,136904701550793),(1055,229254751731762),(1057,3219805),(1060,1139516821147672730),(1061,441402795221245977),(1064,3514721),(1065,3219821),(1069,13020618931),(1071,1387155418232684563),(1073,3449191),(1074,3481959),(1077,1720444884227727407),(1078,3416427),(1079,8670987648019868434602),(1080,210564866211905),(1083,1121523314298642585),(1084,33854018603831621241389086),(1085,1396146674501730326),(1090,210015244263455),(1093,8523301090044801261718),(1102,227057674412063),(1103,9298240006267094999235),(1107,1013424278858113177),(1110,1720507014756221055),(1111,14630756449),(1114,544997683828957216),(1117,15034171517),(1150,93695551495308344738373654),(1164,2089119),(1172,1148541063168213174),(1174,136904768757973),(1187,1121528813870391509),(1192,8892344059559786389657),(1217,139103657533539),(1240,136355549855849),(1244,1693419987928932408),(1247,4464580494080531169330),(1249,215509513912350),(1250,2877989338365145890834),(1253,208915598770241),(1254,1720477324451766382),(1256,139104127639708),(1259,3383607),(1261,158883859677202),(1266,25233924121),(1269,216059135492124),(1270,2878034374362090684444),(1275,13020651699),(1276,139101912670395),(1277,1139541013624758459),(1279,14698569890),(1281,129208120131762),(1292,140201558532283),(1294,886435798775182818832452173879),(1298,113262651236539),(1301,129206173786275),(1305,188023401308239),(1307,69825901248591),(1308,136903694753975),(1310,136904768495799),(1312,3088753),(1313,4464607518978239905862),(1314,3383679),(1316,111225640025578958186094633),(1317,3481969),(1318,25703686200),(1319,139101912703165),(1320,27918278712),(1324,3416445),(1325,105564391481393),(1326,136905372475561),(1327,136904701386921),(1332,136903493353625),(1333,210015244656719),(1334,227057674633295),(1337,3449209),(1339,972894631594926281),(1342,139104396091548),(1343,3416373),(1345,14094897809208430420000),(1346,19647332235249631397019684),(1348,113262516822174),(1349,23690469486),(1350,1044962122311065769),(1351,210015244574799),(1352,14094393464880949616712),(1353,508965588677836873),(1355,1585329197751541792),(1359,3383639),(1360,3449175),(1364,1013431976244813977),(1369,210015244214327),(1373,1085495067505189033),(1374,25233924161),(1376,8892344075503443386521),(1377,140202632290487),(1380,84627500849882925092773908),(1383,16980517057),(1384,131954818482281),(1385,9408884439711967797417),(1388,70126220802705891154796680),(1390,188023401234505),(1391,1040455772227027113),(1392,1387175210046152740),(1397,11806208971939237896224),(1399,11437801014920722440230),(1404,26106028066),(1407,111225344855152483302449200),(1408,111225344864161882050404425),(1414,1040455772025577635),(1415,58488303684595851873930635012559044633),(1417,1080994218401947820),(1418,210015244656747),(1419,139098422157367),(1423,1693419985244192809),(1424,3088727),(1427,206716306726937),(1428,111228259710937055728861288),(1431,4685765759488022167590),(1434,1085496717980836042),(1435,2089023),(1438,34156102475776039628357682),(1440,188022595706905),(1443,36574175502958530512158776),(1445,228706539601976),(1446,22952861778),(1448,188023401308233),(1452,25301082222),(1453,69827109437544),(1462,124258908332215),(1467,9408681751339450286230),(1469,23576045938027306682605586),(1471,1139543212782231701),(1476,12483739699),(1482,112712828297402),(1486,210015244181535),(1491,131957302050973),(1492,1040435979809480854),(1493,1720480622986649659),(1495,8523251547150365376681),(1496,167680758104094),(1497,1085495068646252720),(1502,8744801627218759721096),(1503,14094456518576549920950),(1504,1058450378654703779),(1505,210015244607591),(1506,51177569990189324513067382286535868444),(1509,855787295844130979),(1513,136902687924377),(1516,16980123835),(1518,38486598271001),(1524,22951977030),(1525,7158192487895150117023),(1528,207266465587307),(1532,500914421684384457403976454189630320001052),(1533,11363464596172407447597),(1534,132507057873052),(1536,69827109437496),(1539,563016481123041336),(1546,1040437629345521833),(1548,3800475159739217780754),(1560,1080992568865448047),(1563,7464520996143164419003312824131608),(1565,1085494518957547718),(1568,1085496715363246236),(1570,89464975092337560468619289),(1571,188021186420761),(1572,129205368479907),(1574,8560293671679284551816),(1576,11437260581316170539046),(1578,105565599555647),(1579,4259921471596003675859214136000913959345684504),(1580,105564391546937),(1582,22951976982),(1583,14630527061),(1585,15034171604),(1586,11275280441),(1587,7017939052736485233372188291481618),(1588,22971951954095916701679640),(1589,2072685),(1593,153387106943006),(1595,16980467905),(1599,1720504262822486143),(1600,2804229396314603143186),(1603,111225861386504544165683241),(1604,136903493427353),(1608,136903493345433),(1610,25233924137),(1611,1022421581367271574),(1616,11806425149670295035945),(1618,3137857),(1619,4685909879624370192409),(1621,22951403539),(1622,314474552046647362073450242092),(1623,108203546810446375008264233),(1624,96718234970215894344867865),(1627,1387141124581597225),(1628,96718530190178667869995049),(1630,572023680512360504),(1631,31132717844412317951049746),(1633,1878059874593038386),(1634,8744603470484557111450),(1635,109962438058089),(1636,959373384130699413),(1639,1387175209643384873),(1643,12885893177),(1646,210022828949631),(1647,227055728476219),(1648,139101442908347),(1649,11363577191111296696349),(1652,11806353092076055756831),(1653,22951927830),(1655,13624737991),(1659,14094393462681389490235),(1663,3579051199152020357150),(1669,12101532540046328537096),(1671,4132561623149539852316),(1672,16980156603),(1675,2804202359321729925138),(1680,1387175208435343380),(1682,139103993036956),(1684,10403119253),(1685,127556637245542),(1687,10330856755609085313032),(1688,1040455772025577647),(1690,193520556679200),(1700,1040456322787778709),(1701,1585329197751541789),(1702,11806353092076257107993),(1704,6652887866916313291424590444331016),(1708,1053954476615459010),(1709,8892199941622730186912),(1713,210015244263483),(1715,12027736557651680100423),(1716,22951927878),(1718,131956831412335),(1723,22951796803),(1725,4685752250888230420500),(1726,120411020501140),(1728,22951829571),(1731,3800349060048760324114),(1733,13624737989),(1738,1860047126223708230),(1744,572010483352559641),(1746,1878059875398467634),(1749,1720444884227678255),(1750,136904298897592),(1752,210022425419889),(1753,83419239239165634297397269),(1770,17114603727),(1773,1062978720179380399),(1775,563016481123033144),(1778,210015244214303),(1779,9334921800491271078058),(1782,188021991727135),(1784,544992735221301270),(1785,1751970081485447198),(1788,1121528811856863385),(1792,188021991923785),(1798,96725429056287803458338861),(1800,17114341559),(1802,68009198652322638539915417),(1805,1080969476504428716),(1806,210015244001311),(1810,17114292407),(1813,1085497268139327537),(1818,136904701649097),(1820,136905372737737),(1821,7121298996997744017558),(1822,1720444884026400799),(1823,129208120033446),(1826,544992736093814834),(1828,130305551278274),(1835,17114341551),(1839,16980517051),(1842,945889565199456730109268525122),(1843,1062978718233223331),(1846,136905372393641),(1848,227057674887247),(1849,57430913249739798144680103),(1851,15347970323293260890137),(1854,124808261599429),(1859,8892344072204908503199),(1862,792358093870198121375482757176),(1863,1040455773703495846),(1866,206716307120201),(1870,8523265061247782371497),(1871,188021991530521),(1873,1720444884227645487),(1879,188021991792671),(1880,1720563082667376671),(1883,115465993148854618477428783),(1884,230905965191223),(1886,16980517099),(1888,11806407135271382786080),(1893,17114341563),(1897,15348010855689907126297),(1901,878304192523108507),(1902,89620667891861),(1910,1080988168939872365),(1912,31133455799755205266300978),(1915,842274297670394025),(1916,4464580486933705687065),(1917,8855491124150649479272),(1926,228706942304318),(1928,1044962122311065775),(1931,123159329726664),(1941,140203505017057),(1944,8707912661915106189522),(1949,1139539913508995228),(1956,1387144423384752147),(1958,36574175471427834085908539),(1963,126455112474729),(1968,17114603713),(1971,136905372639433),(1972,1121513418693992617),(1975,64078676821784238590795835),(1976,28186763326),(1979,869297544701878422),(1988,1085497266528444587),(1991,1085497266528575663),(1994,8523265057399156056214),(2010,138552223965370),(2014,3542180232303621799964),(2019,16913268948),(2023,69827109388350),(2027,210018935758913),(2028,1053968770869780564),(2030,210019607298175),(2034,15705358435),(2037,1693459024282853480),(2039,128658296529007),(2040,932350688801276086),(2041,13208922725546103660648),(2044,12214804537),(2050,139653010636968),(2054,227066198753383),(2058,1711499815500619836),(2064,138554573144173),(2068,127007687401635),(2070,12885925949),(2075,16980467899),(2077,207270828228735),(2082,986394983572717723),(2086,14094393464880413196415),(2098,7261696920056801952941164018335840),(2100,9372063014105919062136),(2105,837753097467387927),(2106,9372026969915737309268),(2120,8633941019887630368831),(2128,207273647194239),(2131,55617340003330373889319048),(2132,210019607330943),(2133,207270828261503),(2134,864793391560335464),(2140,1085480772847411358),(2153,6490896017779829669019916712968252),(2163,1080990367829262441),(2165,71637525696215513090637978),(2171,139654084378792),(2175,8523251547150365376687),(2179,8707921675710759395486),(2184,918840439406518426),(2187,1490995),(2189,6715159835566370603064),(2196,14094897809208430428191),(2202,8301904131263286288537),(2204,544992736429383753),(2208,544992184660123679),(2214,864760955564572776),(2230,1013431975909269661),(2237,138554573168797),(2240,139653682085999),(2243,139654083764327),(2247,127006882062499),(2257,123157785935999),(2261,8264898011888731611232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2304538 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25dc56884511311 0x159c798860c80e3 0xf841e740d38a5e 0x8646c580b10be2) (w 0x174694843c8163 0x40a406980b10a9a 0x9c004852f01be 0x1c445d802905b2)) (q (w 0x263c39388c11496 0x263401386990206 0x12402a80290092 0x17616c8833131a) (w 0xf5a038cad1090d 0x1dc40a0826d071e 0xb8c0b087450f46 0xe6c1e68a690666))) (q (q (w 0xdd41b98b130812 0x22421d843f069a 0x172c38f871d1a22 0x36042aa85531bda) (w 0x21443ab85931682 0x220444388891542 0x1c4292898909f2 0x25b441989771296)) (q (w 0x242c081805d0302 0xa416c80270012 0x12445d405d8092 0x15dc02e8005131a) (w 0xec062861a80e3 0xa241f283eb1ce6 0x14bc31a80290012 0x2c616c87d901be)))) (q (q (q (w 0x1ba426e84df0561 0xa40048f670162 0xb6429790290c6a 0x2c40dd81e88163) (w 0xb64014805d0092 0xa6038896d0012 0x12600f8c6b1319 0x256a014c0270052)) (q (w 0x141f8405d8b22 0x9c8c0872880e3 0xe4c43887250052 0x7a058c0091216) (w 0x261a058c0b1004e 0x22f4292829d1b4a 0x6044b683930e56 0x242c01380b1131a))) (q (q (w 0xa44c240b18012 0xb9477840b18162 0x1cd41c28fe5222e 0x24485898512ba) (w 0x2c44c78029004e 0x252c1c188d6818b 0x804478848b0b82 0x261c88b852505ca)) (q (w 0x242c39a83851312 0x25b41e880270012 0x2c44c7803f001e 0x141ad40c5818a) (w 0xfc007896d018a 0xa44c280b1131e 0x26c02e89588163 0x2c449b405d8186))))) (q (q (q (q (w 0x324644895c818b 0x35603f80c30052 0x257c1798e390965 0xa74013809b083a) (w 0x30c01480091216 0x8b206fc0d500fe 0x22b47b38a1d195e 0x20843ce88bf10ca)) (q (w 0x242c14e80271fca 0x187c01f898f0012 0x149401480df125a 0x3e6014898512da) (w 0x157c07c83771af9 0x35606a802701be 0x3544ae831b1b59 0xa403f80c90186))) (q (q (w 0x24dc18d870e81ab 0x149454940df8162 0x24ec49c893d125e 0x140c0896d17b2) (w 0x158c0588029004e 0x79402840f981be 0x24dc52e8ecb131e 0x2c401380df01f2)) (q (w 0x25745ec82b480a3 0x146058893700a2 0x1d12058cbd90189 0x21c3b282d10332) (w 0xb9c294852711ae 0x1a64478882101a6 0x24485829d1fca 0x17445f87dd00a2)))) (q (q (q (w 0x22b445e8a590d0a 0x3540628ecb131e 0x2c44c680270052 0x16942d1859112da) (w 0x419202ec0b1131a 0x262402e89792356 0x263c45688bf10c6 0xa400480271d96)) (q (w 0x17606a80c500a2 0x32244a481c311a9 0x256c47785e31ece 0xa4013897912f6) (w 0x354004890b053a 0x2c44c680c300a2 0x1c9a069c0c500ba 0x199c007898f06be))) (q (q (w 0x253c3ee8da5117e 0x2f7419b82d11da6 0xa740148027010e 0x242c0d082e700a2) (w 0x1746448f670012 0x2144c740d5818a 0x178c3158187001e 0x322406a88db119e)) (q (w 0xa7401480271ece 0x17402880091216 0x37e40f64085818a 0x20fc1ef87db128a) (w 0x10744b689611fb2 0x9c0d080850136 0x30c062829d0052 0xb9c02e80b1131a)))))) (q (q (q (q (q (w 0x1c9a042c0091216 0x271204dc8bf033e 0x21ec04181570332 0x10fc3ee82e7053a) (w 0x2ac6238d8100c6 0x263c04d878f1542 0x4404388af001e 0x3d9c644894d11b2)) (q (w 0xb9c042899112be 0xa400480271216 0x174058898d0186 0x26a031c0d3018a) (w 0x8a4007898f1542 0x322447488c7030e 0x23cc47a88eb1ece 0xa74014802700c6))) (q (q (w 0x30c02880091216 0x31402e80b1131a 0xfc494800981a6 0xa6064807e804f) (w 0x14601f800921ed 0x109439580451179 0x2449080290326 0x14401f898f00fe)) (q (w 0xa44a380c88053 0x6c403f402980fe 0x19dc61b40298052 0x105c525813f0e3a) (w 0x14945a884f91072 0x3c4b6894b0d8e 0x2632022c6c721ce 0x25b402280518b22)))) (q (q (q (w 0x140284045801e 0x3c4b680451312 0x435b4045930a 0x244908005131a) (w 0x176007896d0a4a 0x4012031c02912ed 0x445e40838012 0x2c62e08412810b)) (q (w 0x31635584030a81 0x32649c817311b1 0x18c49b8c910089 0x3d9c3858643004e) (w 0x11449b40d380e2 0x110c02e404580c6 0x39b448583fd0192 0x3d9c0698567008a))) (q (q (w 0x18c01480091242 0x1160388005131a 0x24dc02ec0010529 0x263c4c680091242) (w 0x24840428baa8193 0x11406440858012 0x2144c64045800a 0x1140c9898f000a)) (q (w 0x11402e8930808b 0x263406180091242 0xa4017898f000a 0x18a022c0091242) (w 0x114002898d09fa 0x26248108030808b 0x244908029131a 0x240eb80450206))))) (q (q (q (q (w 0xf6c30f80450052 0x20cc16b80290012 0x2484014802e8063 0xc6018805d8012) (w 0x20468b8cbf03a5 0xd5c69a84470aaa 0x21444c28a3317d2 0x1ffc3db8aa10002)) (q (w 0x4742c987fb0ff2 0x24841a7813f1962 0x262403185250012 0x114007896d11ae) (w 0x32941d040858062 0x24490898f19ee 0x23c2064c04500c6 0x24dc01880c9010a))) (q (q (w 0x64c4c240319922 0x368449740858062 0x11403180c5119e 0x3da40048921131e) (w 0x31604280310326 0x149427c8269082d 0x314007896d1296 0x2140188f6900c6)) (q (w 0x329a018c0310b82 0xc44c44085871a 0x1f445e24031808a 0x9d43fd83b702b6) (w 0x434c08189610cee 0x3b40f5871d11d6 0x4fc08e8085131e 0x164c4b188d1069e)))) (q (q (q (w 0x21dc2c6827900ae 0xc402280630052 0x18ec0048921053e 0x3dbc49840578aee) (w 0x604176805c810b 0x263c04280c3131a 0x21dc02b896d001e 0xc403180091242)) (q (w 0x18c0078c5e80af 0x17431e80b6810b 0xa402b8045010a 0xa6018895d0062) (w 0x1dc4b6858d00c5 0xc44ae80310052 0x9e02e80270053 0x252c01986ab0835))) (q (q (w 0xcac124816917a6 0x22455087e70eae 0x22fc45e88c50116 0x2acc1dc8b2f11ae) (w 0x71c5c48989073e 0x24841a78387004e 0x242c02282e50012 0x2c401340318052)) (q (w 0x263c031800f12da 0x1fec6a688d70062 0x2484014890b070e 0x1862019c00900c6) (w 0x18f441085e1169a 0x149455080271712 0xc44c7800f12da 0xcc3ee8c51032e))))))) (q (q (q (q (q (q (w 0xa4485838705ca 0x252a013c0091242 0x180c4c2404584be 0x14945c486891042) (w 0xc44c7800f12da 0xb9401987dd18a2 0x2484014890b070e 0x9e49b80270012)) (q (w 0x112014c0011069 0xee2018c0270636 0x263c46b808705f2 0x263427e80091242) (w 0xe9c46b40339216 0x242c0048921054a 0xe741f9404592da 0x1c3c1718045070a))) (q (q (w 0x252c2b1803301c2 0x9c00489210062 0x322401340319216 0x158c51c40318062) (w 0xc6018894b004e 0x1c3c004831b21ed 0x6e40138f670ac6 0xb8c0008e768067)) (q (w 0x1c3c4678b89073a 0x32242af898f1216 0x252401f807f0fa6 0x2449080310066) (w 0x1fc0174031804e 0x2417789208067 0x260c03b841d131e 0xba022c02707e2)))) (q (q (q (w 0x244908e3514be 0x1160188045004e 0x24841f887170065 0xc402284410012) (w 0x15bc58b895c8067 0xc6018802707e2 0x242c022ce11004d 0xc64a580330062)) (q (w 0x2634000883515b9 0x24844bc8c770a4a 0x25b401880270012 0x441a81a28067) (w 0xc4004892100fe 0x32243e9851480af 0x20d4292805712be 0x9c00489210002))) (q (q (w 0x7ec4b6803108ba 0xce019805780fe 0xbd431181a511dd 0xc422e802707a2) (w 0x4063405d92f2 0x69400288ef131a 0xf44004892112fa 0x17459e8031004e)) (q (w 0x3224292844311aa 0x256c4bc824b12f6 0x7ec01880270012 0xce02b896d0066) (w 0x15e4c6896d0b22 0x11740028c771df5 0x15c51e861f0062 0x40c04c4057804e))))) (q (q (q (q (w 0x9c0028c771912 0x25b402880571216 0xa428a40338066 0x117400489210a4a) (w 0x26340138c890062 0xcc4c7804512da 0x248442588d88053 0x3f94644896d0012)) (q (w 0xa463b8e111216 0x146019898f004e 0x262402886230809 0x38440818fe51712) (w 0x263c014800518ee 0xc401380090066 0xa60fd895d12da 0x3c4c7823b0061))) (q (q (w 0x241f340338052 0x1dc297803108ba 0x157c01740518052 0x297400780091242) (w 0x9c01480770066 0x342c1cc402980a2 0x205c426819d044e 0x20e455083d51496)) (q (w 0x242c27c83cd0022 0x28e44bb896d11ae 0x263403f80e11912 0x11e2019c031004e) (w 0xcc36690f706ca 0x2449086530206 0xce018845d15a2 0x3c6448a390799)))) (q (q (q (w 0x263400090f7106a 0x2484019898718ee 0xce47880270012 0x13e42c9858f1aa1) (w 0xc45808881102a 0x2c0444087d1196e 0x235c008871d0cee 0x3844b6853b0062)) (q (w 0x25dc0048921004e 0x157c018845d15a2 0x40c01988f10ace 0x263a028c02718ee) (w 0x1444c691a300aa 0xce00480330abe 0x244c691a3017d 0x15e0818a8a80a3))) (q (q (w 0x1f1a02ec09707f5 0xbfc1a6832d0eee 0x2c0433b8721053e 0x22f446087e71496) (w 0xf4400489210e5e 0x172c08186490586 0x3844b6898f00ae 0x9c64484f918ee)) (q (w 0x1fcc16f40638062 0x17401a81bf21fe 0x172c09a8063070a 0x1924022898f00ae) (w 0x14463b8c8911e2 0x2b44014802709f2 0xcc171803108ba 0xbfc64488d48063)))))) (q (q (q (q (q (w 0xcc013803111de 0x262401982e31b5a 0x441a83cc8063 0x28f40dd80091242) (w 0x263401480270c6a 0x167c2bb8031000a 0x244908031128e 0xa40138a5f0052)) (q (w 0x318a018c071000b 0x20a019c005001e 0x9c014803314be 0xa452f90748067) (w 0x30c01f8031004e 0x24019807f000a 0x19bc06e866c800b 0x9e002898a8013))) (q (q (w 0x32a014c01f04e1 0x13c01340318032 0x110c11c40339216 0x246c0ff8b4a806b) (w 0x2a7c5194035806a 0x1bbc37f889908a6 0x149401a403f8f06 0x262c4858783007e)) (q (w 0x14007896d0066 0xd632280a88067 0x5440fc8bfd1f1d 0x14442b585df0baa) (w 0xfc0078378807f 0xe146ea8a190066 0x21ba019c04d1ec2 0x98471f8675082a)))) (q (q (q (w 0x1ccc09881f91512 0x3fc44c2800f0bde 0xf040198f61009a 0x13f44c6400f8e6a) (w 0x3e75e800f12ee 0xce0f983190039 0x192a01fc0051361 0x143284045800a)) (q (w 0x14600288de809f 0x254a02bc0050ae9 0x144d4405d800a 0x1c600289a280c7) (w 0x24fa03bc0051225 0x144bf407f800a 0x21600283268107 0x41a204bc00503c5))) (q (q (w 0x140714099800a 0x14e00280528153 0x3ba051c0050145 0xbf44a04005800a) (w 0x1bdc047406380c6 0x18e409c8a8d0832 0x7d470d8bae811f 0x2c60db80f10612)) (q (w 0x1fac35f86c118e5 0x110c44c8a9f1b2a 0x25b205bc62705d2 0x387462b40bf8b0e) (w 0x291442886850cbe 0x228c2d285a314b2 0x3a5445a889b1132 0x6431f80b08187))))) (q (q (q (q (w 0x3167fc80268163 0x151a063c21501b9 0xab410240c98aba 0x34e31b81b28197) (w 0x8fa06ac565029d 0x17bc3e740dd8c7e 0x3863d9820a81bf 0x7da016c6330059)) (q (w 0xc2c56440e390b6 0x10e2ae804281db 0xc82052c5650149 0x15940c840ef88ba) (w 0x40e1bd871e81f3 0x25b2083c2eb0591 0x27fc4b6410d8a5e 0x4c6253896c823b))) (q (q (w 0x25b209ac4af12d9 0x16bc4b64141895a 0x52e2d9896c828f 0x25b2075c0eb12d9) (w 0x12a44b640e581ca 0x546822896c829f 0x25b20abc58312d9 0x15dc258415b8b12)) (q (w 0x1e2bb800682bf 0x872004c0f50011 0x40c38e41698c5a 0x2be057827c8207) (w 0x5ce36984bd0dad 0x5d62f981bd0c29 0xc0c490800111c1 0x3be29280ee82f7)))) (q (q (q (w 0x2fe436282571d19 0x1c945f4843f00ea 0x226454f88a11496 0x11d42c788a50eae) (w 0x2a5c09d84f904fe 0x18b438388a310a2 0x4f408f80128277 0x57a009c67d0cf6)) (q (w 0x19d4005869109ca 0x47e0d681c10cde 0x16604a805905b9 0xe616380390245) (w 0x1da09ec56514ed 0x1de14e89211c4a 0xce148803303e1 0x35620bfc11d02ad))) (q (q (w 0x1be40914181882a 0x61e075814b068a 0x64628481470bb5 0x48a0c9c1b71c75) (w 0x198c08b419982a2 0x39c4675811318d2 0x228444c8a4b153e 0x18b427c8d4b116a)) (q (w 0x56a0cec59d1d2a 0x141c372419f81ca 0x45a0d0c6450522 0x68e5358de51b56) (w 0x5040d2c14702ad 0x6b634189ea834f 0x9420d8c1410cd9 0x56a0d9ce951482)))))))) (q (q (q (q (q (q (q (w 0x19145de41b9826a 0xe9462b41bb8032 0x2e744e141bf8746 0xaa0e0ca45088a) (w 0x68406e41c38262 0x6860e1866c81bb 0x1c9a0d8c5ef0361 0x70e7518b9d086a)) (q (w 0x2faa0e2c6b30869 0x4c4512803b06de 0x3d43368141026a 0x28920e5cddb0bde) (w 0x142c52741cd8282 0x19b20e9c721114e 0x78e09a81d78bea 0x3940f18c4102a1))) (q (q (w 0x7a621682aa83cb 0x1c8a0f5c0a31f9d 0x1a7401585490216 0x4b412e83ca83db) (w 0x6bc0b182dd03de 0x2560d78094825b 0x39220b1c13102b5 0x6920d7c54f0822)) (q (w 0x2c54493414f829e 0x6963958d632122 0x69449d8b151279 0x7be52690a8834b) (w 0x7c64a58b511309 0x82419880e1000d 0x6ae5d381aa81c3 0x1c0c44c8a450445)))) (q (q (q (w 0x7de01381f3818a 0x3494400802501b1 0xdcc76e80d8804b 0x9669480250216) (w 0x27dc0f68cc50e45 0xf0405e41f993f2 0x158423341fb83ee 0x42438083811132)) (q (w 0x27444fd8691007e 0x1c7c06281fb1e56 0x7ee01381f70e3a 0x4242ec85b702b1) (w 0x1844015869d02be 0xa14005843119c2 0x157406c81030a9e 0x15c438f847503f6))) (q (q (w 0x135206cc1f70e3a 0x8ba081c0d91cbe 0x56638e8561035e 0x2dfc0ac8103004d) (w 0x10438e871f01b2 0x1c7406c8a7d0212 0x1e2439340418e3e 0x1bfc44c8a45131e)) (q (w 0x56a06cd0370146 0x42c082854d1b16 0x36405190ac8207 0x463c2a040d9931e) (w 0x4164c78be90876 0x32e39181190195 0x1caa084cd4916d9 0x9a059c8ad0166))))) (q (q (q (q (w 0xe141f740d981b2 0x9469481f88233 0x962a2842d0862 0x2e424690a70089) (w 0x55c2eb81810176 0x90411e8505028e 0x7e40f680cb01c2 0x40dc0398cc90212)) (q (w 0x3dc4fc8723004a 0x151421684310a92 0x335c38040258aba 0x150445f8a73008b) (w 0x2ee50180b9807e 0x69445f8a730335 0xfc02240bb8176 0x9405d898e808b))) (q (q (w 0x3642ae804101ee 0x14417d8d7a8177 0x634096405180c2 0x332400c83130086) (w 0xd3c1c6805100e6 0x26403f898f053e 0x10b401280bb1242 0x157407b85490a8a)) (q (w 0x212012c04101b2 0x1bd40de8059050e 0x25462c40438016 0xfc097405185c6) (w 0x291463f80510086 0x263c02887031132 0x10406c855d01ee 0x1852021c02504ca)))) (q (q (q (w 0x2cc2a7918f08e2 0x5d202cc1bd01ee 0xb8c05840738c3e 0x29cc03987011fd6) (w 0x453202cc059117e 0x16602c803f1862 0xc4c05840958aba 0x1140de81290133)) (q (w 0x25463f88bf14e6 0x263c13286f50082 0x10e01280d90086 0x22645228a9f0209) (w 0x43402080510e06 0x116021802504ca 0x185439584710231 0x3fac44c8a451c7e))) (q (q (w 0x3dc0de80730132 0x263c2ae80590172 0x3640208043008a 0x9c01282650dea) (w 0x10e66b81ee804b 0x29140128e5f2151 0x335c4c787031132 0x96020804d004e)) (q (w 0x6ac4e8810b0e3d 0x15c2a485450e3a 0x325c5b64041804a 0x263c3958385209a) (w 0x1042a280c1016a 0x2914688854d206e 0x9c66b87031132 0x150469882168083)))))) (q (q (q (q (q (w 0x22642128a450aa2 0x263c66b87031f9e 0x163c03a40458146 0x23044618a4b10a2) (w 0x20c1c68d630f16 0x1fc02e80711242 0x39f4005840d008a 0x40c085854d0866)) (q (w 0x90c33b89d101e6 0x2f438f871d172a 0x1040518025131e 0x40ec381400b9cbe) (w 0x7940ad404199ae 0x2c02140458262 0x7c2005c98f004e 0x2fa421d8041231e))) (q (q (w 0x335c3818899153e 0x9c0058265021a 0x3b7401c400b931e 0x10c409e854d1a52) (w 0x40dc38f89f906ea 0x291402082ad00b6 0x2c66b87031132 0x101c6334039804a)) (q (w 0x17ec7f740038006 0x1dc440680031cca 0x14945f48eaf14da 0x95c54f8a451006) (w 0x1c0c44c889b0652 0x29143958727206e 0x2c22e87031132 0x263c013803919ae)))) (q (q (q (w 0x112c2ff883e8073 0xc3a0880d008e 0x2fa462e89c30ee2 0x197c39587271d62) (w 0x200c5228a9f14da 0x335c381889b1132 0x43413281610a36 0xca4005845d004e)) (q (w 0x7a2005c98f0072 0x2c8554039826a 0x263c0138cd70e06 0x1d408980128017) (w 0x163c54b813b087e 0x228452580ef08ea 0x226454f8c5d17d2 0x1c0445188510b26))) (q (q (w 0x25dc4a5898908ea 0x335c0058e5f0146 0x4e0138937004a 0x27dc0f484ab1431) (w 0x47a020ca030e76 0x7842f78e3f15be 0x10603d84750082 0xf406784d70af5)) (q (w 0xefc5d485f1058e 0x17ec23a82ad16da 0x15ec3cc80d6807b 0xa9c66184d70e8a) (w 0x242c88b83910112 0x1ef2023c5251006 0x11c156803d0a5a 0x10449b89870b26))))) (q (q (q (q (w 0x117419485fb00f6 0x1f44eb889b1006 0x10ec009897718ba 0x2c23a85250aa6) (w 0x335c3818899153e 0x65c5bb403d804a 0x20fc303829b222e 0x261401f8fe506ba)) (q (w 0x226c72f803d206e 0x1f429288a110ca 0x1c0c44c8a9f18ba 0x9c0058cd708ea) (w 0x261c2c98046807b 0xca42fd8b0d126e 0x31744eb889b08ba 0x2a7c23a8be90876))) (q (q (w 0x10666b87031132 0xd2c1ba87e5000d 0xefc17081771796 0x445c6d2400788ea) (w 0x1040038985130e 0x226c00986f90dea 0x9944bb8c5d00fa 0x2a7c00584750a36)) (q (w 0x9466b87031132 0x15ea003c027007a 0xdd42488801019e 0x85423a8f3b1456) (w 0x335c381889b1006 0x99428d86f50016 0x1e0138007007a 0x1b409f8aeb01f9)))) (q (q (q (w 0x59c655873f0ef6 0xd3c66f85230576 0x164c292829f15c2 0x24dc4bb8921130e) (w 0x228c4288899153e 0x226c53f88a50eae 0x2c23a853b0e06 0x4e003802519ae)) (q (w 0x32ac20587490ee5 0x2b8415d816717d2 0x226453f883f153e 0xd3c38185251136) (w 0x194c49b8921053e 0x2c23a85fb0026 0x3d3201eccd7000e 0xe2465040418a4a))) (q (q (w 0x2fa46558c191b0e 0x11e570847502ce 0xcbc3b387811b65 0x8841c4813f063a) (w 0x11c1128aeb0456 0x1d5c5708ce90082 0x29fc3f38a4b153e 0x226c4508899114a)) (q (w 0xfc4c4870102fa 0xa7c1a78013001e 0x24dc4bb8921130a 0x9429d8cd7007a) (w 0x9c003800b08ea 0x2e1508300800f 0xd3c14f8e2b1509 0x1f6c2144013871a))))))) (q (q (q (q (q (q (w 0xf608e8198804b 0x21ac0b4817913d9 0x1e2427a8885088a 0x261c4a5898912ba) (w 0x29144508a4b126e 0x28c37f898f1132 0x442020c007004e 0xa741538cc31c1a)) (q (w 0x226454f889b14fe 0x11e38188a50eae 0x5fa028c00712b9 0x39440040579456) (w 0x4d44fc802b007a 0x1a6a02bc0570262 0x51c01d82130776 0x14fc15680570296))) (q (q (w 0x1664e881a080af 0x13a02dc08b0501 0x194c6958e3f036e 0xd5436b404f930a) (w 0x1f404b82da80bb 0x15c5f48c5d0876 0x24144af82ad0bde 0xffc2bd4071923a)) (q (w 0x27ec1a280cf001a 0x13a006c65313a2 0x1654006866d19de 0x15c28f82ad1892) (w 0x17bc4c2400d870a 0x15c006892080af 0x71440e80711216 0x200c1c286ab0d62)))) (q (q (q (w 0x1eac44c8a9f1136 0x15e0a5803a801b 0x1c3d5800d16b1 0x7ac1c9838d072e) (w 0x263c49b80411312 0x1a4697400d804e 0x26446b888b002e 0x2ca200bc45d038e)) (q (w 0xe143af8017000a 0x2efc3ad886b0ee2 0x291422287911c7a 0x228444c88a31496) (w 0x25743c48cd70e06 0x263c49b8989130e 0xf4c0b54017804e 0x290c3038cd705ee))) (q (q (w 0x26141a38e3d0eb6 0x29143698937130e 0x226453f8a4b10ca 0x262437f889b1142) (w 0x263c618803f1fca 0x62a00bc017004e 0xb0415084fb1492 0x338c03587a9104a)) (q (w 0x27b44e1876d01fe 0x19ec71e844510d6 0x29fc4c387890cfa 0x29144508a4b1136) (w 0x262401387031132 0x335c4ae893708ba 0x171c0068017004e 0x242a00bc98f000e))))) (q (q (q (q (w 0x10617888d70132 0xada035d037002d 0x94a001c74d0006 0x14743948eb102de) (w 0x1760b9805c80e3 0x1417882871215 0x22fc53986ff0e06 0x461c4c285ef2152)) (q (w 0x1ac00b800d126e 0xfc0208004802f 0x29cc37f8b270e06 0x24dc62a8729117e) (w 0x36035800d002e 0x9a00bc5ef050d 0x11a006c98f001a 0x29fc14e8ce30b2a))) (q (q (w 0xa020c7031136 0x1114442872b10d6 0x22642368803148a 0x147c38184f11136) (w 0x11e25d83548007 0x1ae075814b0245 0x360068e5f0085 0x263a021d1810e4d)) (q (w 0x3372006c027001a 0x1d63818899148a 0x300203dc98f19ae 0x1ec013407f8f12) (w 0x20e006897680f7 0x22e30f8a8d0009 0x1c8204acfd7131d 0xdd4072819f21d6)))) (q (q (q (w 0x1174001811d00b2 0x463c027853f055a 0x17346b1843b1242 0x1bfc44c8a9f0bf6) (w 0x25466b85ef0116 0x262403d898f000e 0x5c002400380a2 0x29cc3d586ff0256)) (q (w 0x24dc03d8003117e 0x32f44c78d6d0007 0xc01f898f19ae 0x4e40424003804e) (w 0x35a403e843b05b6 0x16644c8a9f19d6 0x1ee7ee82111215 0x217c478818919fd))) (q (q (w 0x27421d8b7b0272 0xb0c02c85cd19d6 0xab454f889b14fe 0x22645228d631242) (w 0x22141c286bb19ae 0x291439587270cbe 0x1ec00180071132 0x66c0418051130e)) (q (w 0x24dc55e90a1126e 0x67a02cc027131e 0x83401d802b0282 0xd141a4811d077a) (w 0xc1415689f91002 0x114733811c80f7 0x1a2c0f2807b0262 0x1ec62a823080f7)))))) (q (q (q (q (q (w 0x263c001805903e6 0x342008027126e 0x1044854003800e 0x11d428f8cd7130e) (w 0x3cac39a8385126e 0x446a006c00300a2 0x1067f28cd7007e 0xd439b80370791)) (q (w 0x1e42b585111576 0x94382861f1eae 0xf045c4883f1136 0x1c9400384610082) (w 0x347f2800319ae 0x79c5198452804b 0x226454f890b130a 0x40dc5c4803f0e0a))) (q (q (w 0x335c23a8025001e 0xc026800d0006 0x1c200400d804e 0xe006800308ea) (w 0xa12003c7fd0a2d 0x3dc1438f950fda 0x962928e44801b 0x2ac0a2808113b5)) (q (w 0xa008c01101da 0x31403a403798ee 0x263c020c00318ee 0x291463b8cdc809b) (w 0x14600187031132 0x640e981f50d39 0x1eac001863f0292 0x22fc0db88d714e6)))) (q (q (q (w 0xdc66e8c650606 0x263c026805105c6 0x22645228042809b 0x13401f86ff0087) (w 0x1360018c77131e 0x14644c8a451b61 0x185a01cc10d0071 0x2a7c4eb852120e6)) (q (w 0x1c1a02cc7031132 0x36c203ac98717e2 0x279444c8a45006e 0x27440eb407b91ae) (w 0x379c06380e502a2 0xea442482ad1782 0x3172040c00306e2 0x1fc454f80838236))) (q (q (w 0x1acc3588fcf1132 0xca40408b5b0dfe 0x206161800307a2 0x216c131840d0169) (w 0xc74e81930df2 0xfc60a8004812b 0x20602080030102 0x5c04a838503d5)) (q (w 0x67204ac4f1130a 0x5c4a587ab0ea2 0x25e4ae8977013a 0x25c04cc4f11309) (w 0x204490802f012a 0x10403d804d07a2 0x1344bb40818006 0x22d407d81a2812b))))) (q (q (q (q (w 0xe1474e80f11522 0x1bfc44c8a4507a2 0x1bfc44c8a450e56 0x1437f4097813a) (w 0x22fc4c28a73182a 0xa2a055cb1509e2 0x187c051801900e6 0x26418781b7012e)) (q (w 0x261c0558921005e 0xc03d8081012a 0x263c4c48041009a 0x1360ef8c808083) (w 0x242c54f846f08e9 0x31402087031132 0x2e241a68bfa80e7 0x9345ec871f0e86))) (q (q (w 0x6cc2c783c50b26 0x29fc00183d109f2 0x252c06287031136 0x1c7433b84750146) (w 0x1594018407b8082 0x1cc18c807b0c7e 0x71c7b0873312ee 0x11d2018c0410006)) (q (w 0xfc062805f80be 0xc45ec8b891fca 0xc6020800318ee 0xc23a8f610801) (w 0xa018c0310082 0xc44c440739ec2 0xc470880028063 0x3a3c01d40318082)))) (q (q (q (w 0x11d42f78919023e 0x1ee00187331cae 0x202c10181b31acd 0x37b441f80890e82) (w 0xa9c1678be918ba 0x319448589871986 0x445c44d8899153e 0x144c489770a4a)) (q (w 0x1ec6358c65057e 0x10401884750bf6 0x2f645c4802480f7 0xc4002800308ea) (w 0x1ec01b8fe50082 0xc708804100e6 0xa012c0270082 0x242a001c025159e))) (q (q (w 0x37cc2e740258a42 0xd0c3dc8e9f1036 0x29b43b082ad0752 0x2484416886d153e) (w 0x22642cb834d06d2 0x301c2d48ddf1136 0x235c2d38c950a3a 0x1174024898d11e2)) (q (w 0x31944c38003026e 0xc64c7895d026e 0xde148863915b1 0x147474f814501d9) (w 0x235c4a587a100d2 0xda42d389eb11e2 0x2a7c6328c0706d6 0x1bfc45187911132))))))))) (q (q (q (q (q (q (q (q (w 0x26344ae8cc7003e 0x171c018801d006e 0x263200ec00307a2 0x52c41480318006) (w 0x36c049814d0266 0x113c0de80df17fa 0x5b478886e10766 0x18dc28881fd1876)) (q (w 0x108c00840378bde 0x1ee428e8eb11a42 0x23c446b894b00d2 0x226c53f882d0b52) (w 0x1e4444c8a9f148a 0x263466386ff1146 0x2574008c00318ca 0x743ae8037131e))) (q (q (w 0x23a00ec3d10b8e 0x740134037861a 0x24dc16a898c803b 0x226c52c80418006) (w 0x3dc2024ccd70e06 0x216c04982db070a 0x3c4422781bd01be 0x17bc31b8c3b02da)) (q (w 0x169c0c48d0e80d3 0x23c446b89cb0e9e 0x29cc36380690022 0xc42d480850ca6) (w 0x226c52c8a7f0eba 0x1244c78cd70e06 0x171c00e802712ba 0x242c04382808023)))) (q (q (q (w 0x444ae80c511ae 0x45b40c880568023 0x83c144802b02a6 0x18dc2888bb30ef2) (w 0x44013401d8bde 0x6540de82b28023 0x11d42cb80308057 0x46008895d0093)) (q (w 0x1a6062803718c9 0x291454f81650ec1 0x301c44c836906d6 0x263c28e85a70e06) (w 0x1ce018801f130e 0x1cc03dc06919ad 0x216c08e8a0280e7 0x30ec0b6844f037a))) (q (q (w 0x10da040c5ef0c6e 0x202042c37f166a 0x113c04240818b2e 0x17bc00c81cf091e) (w 0x1444008856b0c6e 0x7475c89368023 0x242c64a859714e6 0x204008898f11e2)) (q (w 0x472008c03100e6 0x7840e485970056 0x1c1444d80011242 0x1cc2f7875d198e) (w 0x46008803100f6 0x2a7c5228eb10579 0x27b200ec7031132 0x11142d48323020e))))) (q (q (q (q (w 0x296453f8a4513ae 0x16c381889b1132 0x263c48585a702de 0x257403d80310022) (w 0x46013895d0092 0x73c0c182af12a1 0xae66b8c651582 0x169c024cd771901)) (q (w 0x1bfc44c8a9f1df2 0x263472282a30542 0x37c202dc0030a3a 0x1bfc44d82f716f6) (w 0x391415182a102de 0x1c430340738a3a 0x16c039845b0d82 0x226c0008985146e))) (q (q (w 0x291475888a110ca 0x263437f8899153e 0x13202dc0030a3a 0x3be42d3804d8646) (w 0x29642d4851d0606 0x1c637f889b14fe 0x8c0328809084d 0x235c01585a70646)) (q (w 0x16c2f285e700e2 0x226c4168a5914fe 0x261428e86ff0b52 0x8e001845d131a) (w 0x20fc15082a30091 0x20b43dc851d0b4e 0x126001898d11ae 0x1242f285e70099)))) (q (q (q (w 0x296453f8a9f0f72 0x226c44c85a7105a 0x235c05083030b52 0x2482024c003131a) (w 0x10405f84cd03ca 0x10dc52c80010b2e 0x3134226889b026e 0xd4381848f09c6)) (q (w 0x15ac0158019039e 0x11744c689850092 0x8c7ab861f0a22 0x8e0018011131e) (w 0x1e44a591391309 0x3945fe81e48057 0x44011802a806b 0xa7c71289208023))) (q (q (w 0x165c4c64023a22e 0x46001801108ea 0x2572015d1411f9d 0xc640dd40118022) (w 0xa7c03b40498522 0x3f1c0088026809b 0x12406e40118006 0x23743528f0c8093)) (q (w 0x38c1c288e302f6 0x5c2f985f11d3a 0x305414380f1036e 0xc0628c650606) (w 0x11c643801c802f 0x292c44c851d088a 0x23c400287031142 0x16a43428921182a)))))) (q (q (q (q (q (w 0x1c0c44d8a590002 0x26244c6845d0b8e 0x27ac0e040058006 0x291434285a71d46) (w 0x263444d889914b2 0x242c2d487030006 0x26344c4898f000a 0x160018011002e)) (q (w 0x147475881c50e4d 0x27ac44c8a9f148a 0x226c52c86850b4e 0x252c2d489891d2a) (w 0x14001898d0022 0x2644c74005931e 0x3d8400880051312 0x169c5358cac800b))) (q (q (w 0x29645228f710d0a 0x263444d889914e6 0x1c0c00189371312 0x742cb8478803b) (w 0x1466b8003131a 0xc7e3895d0022 0x468068898800b 0x9a00ec63f15a5)) (q (w 0x18dc3704005800a 0x95c43c40478a22 0x1cac3938eb11c02 0x16e54f8a450a4a) (w 0x6c06990b91765 0x18dc2ae82771d0e 0x144431b80cc8037 0x29143ba805a80cb)))) (q (q (q (w 0x6c02d894a80e3 0x7c32989890bf6 0x22640338003131a 0x1ce001898d0e02) (w 0x362c2a780a707c5 0x1941be81d90582 0xab4760818904de 0xe1448589771a1e)) (q (w 0x3dc475c85910b32 0x19b40398937205a 0x1d5c004859b0cde 0x29cc4908a7f0ea6) (w 0x12c44d88a1114a 0x19dc47880050e02 0x263400f85ef0ca6 0xd6a032c0031312))) (q (q (w 0x166c68740738006 0x4c6ed892080ef 0x23c410f81890526 0x1da009c6e5126e) (w 0x6c28880130982 0x19430f8cc700e6 0x1433b801f0ca6 0x4e0018989131a)) (q (w 0x29142928eb100e1 0xda44a58761153e 0x29644bb871b0036 0x22642c885990b36) (w 0x26342fd87011136 0x19a032c0031312 0x26340328cc70036 0x301a032c0031312))))) (q (q (q (q (w 0x263c0098065205a 0x4e0018005131a 0xea032c6390119 0x3e40da8091014a) (w 0xc6406a86570032 0x4042374071800a 0x301c44c834d153e 0x19401b890b0e06)) (q (w 0x26240398003131a 0x1d747ee40778026 0x226452c8a450082 0x2624381807b9136) (w 0x4e009898f00ee 0x1de33b81cb003d 0x2aa40c88d5b00ad 0x12fc01688d702aa))) (q (q (w 0xda41b581711f7a 0x296403b871b069a 0x2c7c025889b1242 0x171c00d894b198e) (w 0xc478898d0a76 0x3ac453689ec8037 0x2c3a016ca9f148a 0x7540538a83188a)) (q (w 0x14a40c28d2100da 0x197c13d802d15f2 0x1d4c44d8a7f12ee 0x214444c8a451142) (w 0x1f2c3b087011146 0xda43a587810ed2 0x168c2d28a590e36 0xf4429d87011136)))) (q (q (q (w 0xc4c6807712ee 0x136404f85588103 0x34840368b0f1506 0x1d2c57c85290f02) (w 0x197c2d1802d0ec2 0x29fc5228a9f10a2 0x2264451836906d6 0x30043818c071136)) (q (w 0x18cc0018977131a 0xbc49080770102 0x26344c488f10036 0xc00280130a76) (w 0x144c02480588037 0x6c43728b8911fe 0x7c03b85ef0986 0xdc14886390cee))) (q (q (w 0x54c0d48032805f 0x61c1fc81970bfa 0x21c1c284b505a2 0x44d446b833902e2) (w 0xd341b4892113ae 0x1c0c6038ddf1132 0x242c14886390a76 0x1942e38037222e)) (q (w 0xc0028137131a 0x6fc26c8c468067 0x1cac08388790b46 0x214404d85a506d2) (w 0x29144eb8a9f113a 0x22644518a73180e 0x946008703005e 0x242c4c683d10bf6))))))) (q (q (q (q (q (q (w 0x26240198977006e 0x6e009801b0006 0x376c07a80570079 0xa4a012c1b103c6) (w 0x19bc10786e304b2 0x3c5c7c48126805f 0x19bc336802f0c6e 0xbe33b801f0bde)) (q (w 0x94663804b1241 0x7c33b88f1008e 0x26340178003131a 0x26248168c070006) (w 0xc00d8013131a 0x960d891068027 0x1ec55e402f80d6 0x6c0098989126e))) (q (q (w 0x12848884013931e 0xec4858eed0012 0x321c3b6810f173a 0x1d844f5882709f6) (w 0x1b1c33b86831bb6 0x20c39540098bde 0x209c27d8b47038a 0x144004859913d6)) (q (w 0x292c135845d0b8e 0x226454f8a451142 0x226c52c86850b36 0x27b2004c9210e02) (w 0x40b40ed859910d6 0x23c40048a5b126e 0x1d5c018859b0d0a 0x22644528a59148a)))) (q (q (q (w 0x1b34380826b1136 0x2600986c70152 0x2d0200dc6c700fd 0xa1c48587031642) (w 0x1c446b801b0bde 0x2600980090c7e 0x1c6c53581ad07ed 0x2964522859b0d0a)) (q (w 0x4c381889b1132 0xc4004902d126e 0x149432f802c8013 0x1a142cd8899148a) (w 0x1664380889b14b2 0x1b1c00480a30062 0x2d1a004c0730026 0x40541b58fbd0f12))) (q (q (w 0x1b1c002853b2042 0x1c0444d8a590d0a 0xdb2016c0030152 0x63c3508141144a) (w 0x1c6c49b8171096a 0x27dc01286771396 0x1b1c366892100d6 0x1c0444d8a590d0a)) (q (w 0xc2f785c70152 0x45ec1098eda8067 0x52c01d866d0cea 0x4d40a7815702b6) (w 0x171c01685ef0066 0x43400986c70a76 0xc01880050012 0xce27c9128805b))))) (q (q (q (q (w 0xde00980a900e9 0xf64f6810f0049 0xd3438d85a30cee 0x31fc1c28151068a) (w 0xe44fb865f0e56 0x2264522889b14b2 0xf201cc9770e02 0x27b201ec6770d06)) (q (w 0x13e464385a30066 0x169453580391296 0xdc47889771242 0x29144288685005a) (w 0x22644518a591496 0x1b34380889b1142 0x4c36380050152 0x2ec2016c0310012))) (q (q (w 0x1acc35880af173a 0x29346d880128067 0x2d1c01986d8806f 0xdac60a8fbd1216) (w 0x19dc4e5871b126e 0x1a14490806b004a 0x29640008a4b148a 0x1c0444d88a11132)) (q (w 0xc408680130a76 0x242e3802d038e 0x2732012c037000a 0x1ca40178c55001a) (w 0x157408686770d92 0x377c018400d80a6 0x43403582ca805f 0x22f40064033800a)))) (q (q (q (w 0xcc4908001005e 0x1401b802500a6 0xb401880090026 0x272c0e88afe801b) (w 0x252c27c8eb7007a 0x16944908a6b0072 0x45258a450d0a 0x226c450889914b2)) (q (w 0x70a012c9770e02 0x1a1448585a313d6 0x296452285a50116 0x94381889b1132) (w 0x3400d85ef12ee 0x24018802d038e 0x263c00986c7000a 0xb2c1e187348013))) (q (q (w 0x29647b08040801b 0x32e2009c00914a2 0x1c044528757166e 0x3c4c480a911e2) (w 0x2bbc485401b926e 0x38fc0278385032e 0x3bb40068cef0e6a 0x44eb871b1242)) (q (w 0x17ec44d889914b2 0x3d8481685ef001e 0x6c3818003131a 0x240098f61205a) (w 0x26340338003131a 0x26001800908ea 0x112006c1632221 0xd488840138d1a)))))) (q (q (q (q (q (w 0x10c4c7401b8026 0xd140dc89f6804b 0x4e009803506de 0x31fc1c282650b22) (w 0x452289210e56 0x300444d88991fde 0x263c00480050e06 0xb60018977131a)) (q (w 0x27dc13480610159 0xb0407a81e3006a 0x1d5c490890b1d82 0x19dc687822b14fe) (w 0x942d18307024a 0x301c2d2889b114a 0x140868abd01d2 0x25dc4c786c70012))) (q (q (w 0x2634016902d126e 0x26344bb85910006 0x7340ad40258006 0x4e08680350026) (w 0x248400991811979 0x263c380889b0002 0x1e0a009c003131a 0x4c016cf57026e)) (q (w 0x940048985000a 0xb0c75887f08027 0x5441f402f87a2 0xbc4859117173a) (w 0x2d444a5813711e2 0x1b045228a9f0e56 0x1c0465e88990d7e 0x263c0128009130a)))) (q (q (q (w 0x263400080130a4a 0xb4380889b0006 0x4e0128009130a 0x16ac0a182730939) (w 0x1a1c0108ec10456 0x207442188530f3e 0x221422d89c30eda 0x2a7c3ab8f71151e)) (q (w 0x22644528a73148a 0x1304000880314fe 0x14ec3818a591396 0x1b1c0048985000a) (w 0x942e3898d131e 0xc3298013126e 0x29145e1401594a2 0x544c380411156))) (q (q (w 0x244c2898f0026 0x1cc016805e8027 0x3f940118475130a 0x56009800f0012) (w 0x5449b82071395 0x3c0118fe5003e 0x244c6801308ea 0x444dc40138006)) (q (w 0x244c280131312 0xc4c680550023 0x23f407c80e6802b 0x2d4404488f11296) (w 0x445c4df8007105e 0x2a7c4eb80051216 0x16642cd87651132 0x149452c8685007e))))) (q (q (q (q (w 0x26244dc889b002a 0x263400489850026 0x3894001801108ea 0x26e444d80011242) (w 0x244c280131312 0x7e0018011131a 0x3d2413a81db02b9 0x26fc15c800705a6)) (q (w 0x34429286050016 0x7c49b902d1396 0x27ac3d280150b8e 0x16642cd87650e96) (w 0x1d5c342801108ea 0x229452c8a7f10ca 0xfc4dc889b1142 0x26344c280131312))) (q (q (w 0x24aa003c0030012 0xc47d400b8006 0x4e00189548023 0x265a00ac0031301) (w 0xc4d240218006 0x9600188e08047 0x3ed2016c003113d 0xc037402f8006)) (q (w 0xd600188308067 0x6a001c00300c5 0x1c013401b821a 0x466678010806f) (w 0x2da01cc6450241 0xf648d802b8056 0x6c2c88b511291 0x226454f82c3007a)))) (q (q (q (w 0x16c00d403d8dfe 0x401e8923129a 0x1bfc44c889b0d8e 0xac009401b8ca6) (w 0x6c7f940218042 0x219418182c30042 0x263c03c86ff1142 0x6c01c88d68037)) (q (w 0xc0c66b80c5000a 0x6e013803718ca 0x142400285610bbd 0x3144a881550766) (w 0x319466b88d7006e 0x9c00d80370606 0x77426282828037 0xcc46b82911586))) (q (q (w 0x319414883f5005e 0xed471282e30606 0x9c00d8037018a 0xa402682068043) (w 0x3f940108cd70006 0x6c0078475006e 0xc7b0801a8007 0x3e66b80268007)) (q (w 0xdc03480370006 0xe01b800f004e 0x107c0ab84e70505 0x5442fa8135005a) (w 0x22b41ee800d01d6 0x42c88921021a 0x226c44c8a450062 0x144bb803f0dfe)))))))) (q (q (q (q (w 0x2482006c003131e 0x3e37f889b0002 0x38940188003007e 0x314003400d801a) (w 0xc4c4400d801a 0x1ac0d3803a8037 0x6c310800e8043 0x43477b80208053)) (q (w 0x8d40068005130e 0xa4632801b05c6 0x8623c8007018a 0x1741b782671c29) (w 0x156c21d84490192 0x64342859b00fa 0x2a8452c8a4b0cae 0x22fc45e88c11296))) (q (q (w 0x235c3938525048e 0xea400685c7000a 0x8401486ab018a 0x18840038c650606) (w 0x38944c740058036 0x1c0628029000a 0x246a002c031130a 0x226c00d80010186)) (q (w 0xc00b898f07a2 0x3146328c150606 0x5c3d58005003e 0x3600f80050006) (w 0x2524000889b1d29 0x3054006897d123e 0xc002801718ca 0x22000c01f018a)))) (q (q (q (w 0xaa4399400d818a 0x6dc74e81930dee 0x41da801f18ca 0x6002800d000a) (w 0x7c00b801d18c9 0x45a00cc0050006 0x352c3958a97022a 0xf444c78a6b1d6e)) (q (w 0x292c3168035013a 0x214444c8a451142 0x640098e951146 0x400a80030046) (w 0x2c0c980108037 0x1f40898c691eee 0x317454b858f1a96 0x214400d8475076a))) (w 0x22644518a7f153e 0x640098e951136 0x8c00a83d1013a 0x2e00280030002)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,123158255345785),(1,241),(2,15436619897),(3,991288),(4,15503138872),(5,1008912431685247097),(6,15503638649),(7,102262970982504),(11,76775645023126360972795961),(15,12953002040),(18,10201563160),(19,120),(24,124),(81,16107765865),(98,1491001),(1546,1040437629345521833),(1586,11275280441),(1643,12885893177),(1968,17114603713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2304538 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (w 0x2c01283030011 0x140068001000a 0xc051800e8003 0x1400b8c65182a) (w 0xc400f80c50006 0x601380011ec2 0x9c0008cd7000d 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h44 h46 h47 h50 h58 h59 h61 h64 h90 h107 h114 h119 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u26 := (R (R (R Z4056 u50 50) u90 90) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have good : Claims4 f s2304538 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1022,(R u1 Z1644 1),Z2607⟩,⟨⟨(R u43 Z478 43),Z3828,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1191,Z1839,Z2762⟩,⟨⟨(R u70 Z661 70),Z4064,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u26 Z1390 26),Z2038,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z840,Z4145,Z840,Z840⟩,(R Z1532 u90 90),Z2320,Z3417⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3684,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1063 6),Z1693,Z2652⟩,⟨⟨Z529,Z3862,Z529,Z529⟩,(R u57 (R u26 Z1225 26) 57),Z1881,(R Z2805 u114 114)⟩,⟨⟨(R u71 Z717 71),(R (R Z4083 u50 50) u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1422 u90 90),(R u57 Z2072 57),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨⟨Z907,Z4161,Z907,Z907⟩,Z1550,(R u46 Z2342 46),Z3470⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3742,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1102 70),Z1752,Z2690⟩,⟨⟨Z569,Z3884,Z569,Z569⟩,(R (R u26 Z1295 26) u58 58),(R u46 (R u6 Z1925 6) 46),Z2824⟩,⟨⟨(R Z760 u8 8),Z4100,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1471,(R (R Z2141 u44 44) u58 58),Z3319⟩,⟨(R Z945 u67 67),Z1575,(R Z2431 u107 107),Z3522⟩⟩,⟨⟨⟨Z421,Z3786,Z421,Z421⟩,(R u71 Z1150 71),Z1803,(R Z2722 u61 61)⟩,⟨⟨Z612,Z4030,Z612,Z612⟩,(R Z1374 u123 123),(R u71 Z1993 71),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z792,Z4118,Z792,Z792⟩,(R u26 Z1493 26),Z2262,Z3372⟩,⟨Z985,Z1615,Z2488,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1035,(R u1 Z1655 1),(R Z2618 u59 59)⟩,⟨⟨(R u43 Z490 43),Z3832,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1198,Z1848,(R Z2778 u50 50)⟩,⟨⟨(R u70 Z673 70),Z4069,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1394,Z2045,Z3098⟩,⟨⟨(R u26 Z856 26),(R (R Z4149 u50 50) u114 114),(R u26 Z856 26),(R u26 Z856 26)⟩,Z1536,(R (R Z2327 u110 110) u125 125),Z3427⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3696,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),(R (R Z1718 u2 2) u50 50),Z2656⟩,⟨⟨(R Z550 u44 44),Z3868,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1232 57),Z1889,Z2810⟩,⟨⟨(R u71 Z726 71),Z4087,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,(R u57 (R u43 Z2080 43) 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z921 u3 3),Z4165,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1561,(R u46 Z2348 46),Z3489⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3756,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),(R u43 Z1763 43),(R Z2694 u114 114)⟩,⟨⟨Z577,Z4017,Z577,Z577⟩,Z1336,(R u70 Z1944 70),Z2860⟩,⟨⟨Z771,Z4105,Z771,Z771⟩,(R Z1479 u125 125),(R (R Z2166 u110 110) u122 122),Z3325⟩,⟨Z952,Z1581,(R u46 Z2450 46),Z3546⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3792,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1168,(R Z1823 u44 44),Z2736⟩,⟨⟨Z619,Z4036,Z619,Z619⟩,(R u26 Z1378 26),(R Z2005 u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z804 1),Z4122,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1499 26),Z2266,Z3378⟩,⟨Z992,Z1621,(R u57 Z2505 57),Z3593⟩⟩⟩,⟨⟨⟨⟨Z161,Z3652,Z161,Z161⟩,Z1043,(R u65 Z1675 65),Z2630⟩,⟨⟨Z506,Z3839,Z506,Z506⟩,Z1207,Z1852,Z2787⟩,⟨⟨(R u7 Z688 7),Z4073,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1408,Z2054,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z4153,(R (R (R Z895 u66 66) u90 90) u114 114),(R (R (R Z895 u66 66) u90 90) u114 114)⟩,Z1540,(R u46 Z2332 46),Z3437⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3713,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1086 70),Z1730,Z2666⟩,⟨⟨Z554,Z3876,Z554,Z554⟩,(R u121 Z1258 121),(R Z1900 u69 69),Z2814⟩,⟨⟨(R u71 Z732 71),Z4091,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1456,(R u121 Z2098 121),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨Z928,Z1565,Z2411,Z3501⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3762,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1124 7),Z1778,(R Z2699 u114 114)⟩,⟨⟨Z590,Z4021,Z590,Z590⟩,(R Z1346 u59 59),Z1958,(R Z2880 u64 64)⟩,⟨⟨Z778,Z4109,Z778,Z778⟩,Z1483,(R u43 Z2185 43),Z3333⟩,⟨Z972,Z1587,Z2470,Z3566⟩⟩,⟨⟨⟨Z454,Z3811,Z454,Z454⟩,Z1176,Z1828,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z628 u69 69),(R (R Z4041 u50 50) u114 114),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1382,Z2019,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z824 65),Z4136,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,(R Z2270 u107 107),Z3385⟩,⟨Z999,Z1630,(R u121 Z2528 121),Z3610⟩⟩⟩,⟨⟨⟨⟨Z187,Z3658,Z187,Z187⟩,(R Z1053 u69 69),(R u65 Z1682 65),(R Z2644 u123 123)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3858,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R Z1214 u72 72),Z1869,(R Z2800 u114 114)⟩,⟨⟨(R u7 Z700 7),Z4077,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1418,(R Z2063 u72 72),(R u46 Z3178 46)⟩,⟨⟨Z900,Z4157,Z900,Z900⟩,Z1545,(R u46 Z2337 46),Z3445⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3721,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),(R (R Z1745 u66 66) u114 114),Z2680⟩,⟨⟨Z564,Z3880,Z564,Z564⟩,(R (R u26 Z1291 26) u58 58),(R u6 Z1918 6),Z2819⟩,⟨⟨Z746,Z4096,Z746,Z746⟩,Z1462,(R Z2112 u107 107),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨Z935,Z1570,Z2422,Z3512⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3771,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1139 71),(R (R Z1797 u67 67) u107 107),Z2707⟩,⟨⟨(R Z602 u5 5),Z4026,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1370 u123 123),(R u7 Z1977 7),(R Z2885 u64 64)⟩,⟨⟨(R Z787 u72 72),Z4114,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u26 Z1488 26),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3341⟩,⟨Z977,(R Z1610 u64 64),(R (R Z2484 u110 110) u128 128),Z3572⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3824,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R Z1186 u8 8),Z1833,Z2755⟩,⟨⟨(R u6 Z644 6),Z4045,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u26 Z1386 26),Z2028,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z832 65),Z4141,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1523,(R u46 Z2283 46),Z3408⟩,⟨Z1003,(R Z1637 u128 128),(R Z2537 u114 114),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1027 u5 5),(R u1 Z1647 1),Z2610⟩,⟨⟨Z480,Z3829,Z480,Z480⟩,Z1193,Z1841,Z2767⟩,⟨⟨(R u70 Z664 70),Z4065,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1391 26),Z2039,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z845,Z4146,Z845,Z845⟩,(R Z1533 u90 90),(R (R Z2323 u110 110) u125 125),Z3422⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3688,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1067 6),Z1695,Z2653⟩,⟨⟨Z532,Z3863,Z532,Z532⟩,(R u57 (R u26 Z1226 26) 57),Z1883,Z2807⟩,⟨⟨(R u71 Z720 71),Z4084,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1423 u90 90),(R u57 Z2074 57),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z911,Z4162,Z911,Z911⟩,Z1552,(R u46 Z2343 46),Z3471⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3743,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1103 70),(R u43 Z1754 43),Z2691⟩,⟨⟨Z570,Z3885,Z570,Z570⟩,Z1322,(R u70 Z1935 70),Z2829⟩,⟨⟨(R Z761 u8 8),Z4101,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1476 u125 125),Z2158,Z3320⟩,⟨(R Z947 u67 67),Z1576,(R Z2433 u107 107),Z3524⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3787,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1153 71),Z1805,(R Z2724 u61 61)⟩,⟨⟨Z613,Z4031,Z613,Z613⟩,Z1375,(R u71 Z1997 71),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z795 1),Z4119,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u26 Z1494 26),Z2263,Z3373⟩,⟨Z986,Z1616,(R u57 Z2499 57),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1037,(R u1 Z1656 1),(R Z2619 u59 59)⟩,⟨⟨(R u43 Z493 43),Z3833,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1200,Z1849,Z2781⟩,⟨⟨(R u70 Z676 70),(R (R Z4070 u50 50) u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,Z2048,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z868 u2 2) u50 50),(R (R Z4150 u50 50) u114 114),(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1537,(R Z2328 u125 125),Z3432⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3707,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1076 6),Z1720,Z2657⟩,⟨⟨(R Z551 u44 44),Z3873,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1234 57),Z1890,Z2811⟩,⟨⟨(R u71 Z727 71),Z4088,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),(R u57 Z2081 57),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R Z924 u3 3),Z4166,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1562,(R u46 Z2351 46),Z3491⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3758,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1118 7),(R Z1769 u3 3),(R Z2695 u114 114)⟩,⟨⟨Z578,Z4018,Z578,Z578⟩,Z1339,(R u70 Z1947 70),Z2863⟩,⟨⟨Z772,(R (R Z4106 u50 50) u114 114),Z772,Z772⟩,(R Z1480 u125 125),(R Z2167 u122 122),Z3327⟩,⟨Z954,Z1584,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3550⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3801,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1170,(R Z1824 u44 44),Z2745⟩,⟨⟨Z622,Z4037,Z622,Z622⟩,(R u26 Z1379 26),Z2011,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z806 1),Z4132,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u26 Z1500 26),Z2267,Z3380⟩,⟨Z994,Z1624,(R u57 Z2506 57),Z3595⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3653,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1045,(R u65 Z1676 65),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z512,Z3840,Z512,Z512⟩,(R Z1210 u72 72),Z1860,Z2788⟩,⟨⟨(R u7 Z691 7),Z4074,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1409,(R Z2059 u72 72),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z4154,(R (R (R Z896 u66 66) u90 90) u114 114),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,Z1541,(R u46 Z2333 46),Z3439⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3716,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1089 70),(R (R Z1742 u66 66) u114 114),Z2667⟩,⟨⟨Z556,Z3877,Z556,Z556⟩,(R u121 Z1260 121),(R Z1901 u69 69),Z2815⟩,⟨⟨Z735,Z4093,Z735,Z735⟩,Z1457,(R u121 Z2100 121),(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128)⟩,⟨Z929,Z1566,Z2412,Z3505⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3763,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1127 7),Z1784,Z2700⟩,⟨⟨Z596,Z4023,Z596,Z596⟩,(R Z1348 u59 59),(R u7 Z1965 7),(R Z2881 u64 64)⟩,⟨⟨Z781,Z4110,Z781,Z781⟩,Z1485,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3335⟩,⟨Z973,Z1589,Z2479,Z3568⟩⟩,⟨⟨⟨Z460,Z3816,Z460,Z460⟩,Z1178,Z1829,(R Z2751 u125 125)⟩,⟨⟨Z633,Z4042,Z633,Z633⟩,Z1383,Z2022,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z826 65),Z4137,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1516,(R Z2271 u107 107),Z3386⟩,⟨Z1000,Z1634,(R u121 Z2529 121),Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3661,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1054 u69 69),(R u65 Z1684 65),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3859,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1216,(R Z1874 u5 5),(R Z2801 u114 114)⟩,⟨⟨(R u7 Z703 7),Z4078,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1419,Z2064,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z902,Z4158,Z902,Z902⟩,Z1546,(R u46 Z2339 46),Z3446⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3722,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1097 70),Z1746,Z2681⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,(R (R u26 Z1292 26) u58 58),(R u46 (R u6 Z1920 6) 46),Z2820⟩,⟨⟨Z749,Z4097,Z749,Z749⟩,Z1465,Z2117,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨Z937,Z1571,Z2424,Z3517⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3773,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1142 71),(R (R Z1798 u67 67) u107 107),Z2712⟩,⟨⟨Z607,Z4027,Z607,Z607⟩,(R Z1371 u123 123),(R Z1979 u47 47),Z2897⟩,⟨⟨(R Z789 u72 72),Z4115,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1490,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3351⟩,⟨Z979,(R Z1612 u64 64),(R (R Z2485 u110 110) u128 128),Z3574⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z3825,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R Z1187 u8 8),Z1836,Z2756⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4046,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R u26 Z1387 26),(R Z2033 u8 8),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4142,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1528 u90 90),(R (R Z2302 u47 47) u61 61),Z3412⟩,⟨Z1004,(R Z1638 u128 128),Z2594,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3632,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1032,(R u1 Z1650 1),(R Z2615 u59 59)⟩,⟨⟨(R u43 Z481 43),Z3830,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1194,Z1842,Z2768⟩,⟨⟨(R u70 Z667 70),Z4066,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1392,Z2042,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u26 Z847 26),(R (R Z4147 u50 50) u114 114),(R u26 Z847 26),(R u26 Z847 26)⟩,Z1534,(R (R Z2325 u110 110) u125 125),Z3424⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3689,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1069 6),Z1704,Z2654⟩,⟨⟨Z535,Z3864,Z535,Z535⟩,(R u57 Z1229 57),Z1884,Z2808⟩,⟨⟨(R u71 Z721 71),Z4085,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1424 u90 90),(R u57 (R u43 Z2076 43) 57),Z3211⟩,⟨⟨Z913,Z4163,Z913,Z913⟩,Z1553,(R u46 Z2345 46),Z3472⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3746,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1105,(R u43 Z1757 43),Z2692⟩,⟨⟨Z574,Z3886,Z574,Z574⟩,Z1330,(R u70 Z1938 70),Z2832⟩,⟨⟨(R Z763 u8 8),Z4102,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1477 u125 125),(R (R Z2164 u110 110) u122 122),Z3321⟩,⟨(R Z948 u67 67),Z1578,(R Z2434 u107 107),Z3534⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3789,(R u26 Z431 26),(R u26 Z431 26)⟩,(R Z1158 u119 119),Z1806,(R Z2726 u61 61)⟩,⟨⟨Z616,Z4033,Z616,Z616⟩,(R u26 Z1376 26),(R u71 Z1999 71),(R Z2908 u119 119)⟩,⟨⟨(R u1 Z798 1),Z4120,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1496,Z2264,Z3375⟩,⟨Z988,Z1618,(R u57 Z2502 57),Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3645,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1039,(R u65 Z1670 65),(R Z2620 u59 59)⟩,⟨⟨(R Z495 u3 3),Z3835,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1202,Z1850,Z2782⟩,⟨⟨(R Z682 u110 110),Z4071,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1406,Z2049,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z872,(R (R Z4151 u50 50) u114 114),Z872,Z872⟩,Z1538,(R u46 Z2330 46),Z3433⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3708,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1077 6),Z1721,Z2664⟩,⟨⟨(R Z552 u44 44),Z3874,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1255 121),Z1892,Z2812⟩,⟨⟨(R u71 Z729 71),Z4089,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),(R u57 Z2083 57),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z925,Z4167,Z925,Z925⟩,Z1563,(R u46 Z2353 46),Z3495⟩⟩,⟨⟨⟨Z391,Z3760,Z391,Z391⟩,(R u7 Z1120 7),Z1773,(R Z2696 u114 114)⟩,⟨⟨Z579,Z4019,Z579,Z579⟩,(R Z1344 u59 59),(R u70 Z1950 70),Z2871⟩,⟨⟨Z775,Z4107,Z775,Z775⟩,Z1481,(R (R Z2168 u110 110) u122 122),Z3328⟩,⟨Z963,Z1585,Z2466,Z3563⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3803,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1172,(R Z1825 u44 44),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z625,Z4039,Z625,Z625⟩,Z1380,Z2016,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z811 1),(R (R Z4133 u50 50) u114 114),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,Z2268,Z3382⟩,⟨Z995,Z1625,(R Z2511 u50 50),Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3654,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1048,(R u65 Z1679 65),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3841,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R Z1212 u72 72),Z1863,Z2793⟩,⟨⟨(R u7 Z694 7),Z4075,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1410,(R Z2060 u72 72),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z4155,(R (R (R Z897 u66 66) u90 90) u114 114),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,Z1543,(R u46 Z2334 46),Z3441⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3718,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),(R (R Z1743 u66 66) u114 114),Z2678⟩,⟨⟨Z557,Z3878,Z557,Z557⟩,(R u121 Z1261 121),Z1905,Z2817⟩,⟨⟨Z739,Z4094,Z739,Z739⟩,Z1459,(R u121 Z2107 121),(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128)⟩,⟨Z931,Z1567,Z2416,Z3509⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3764,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1129 7),(R (R Z1794 u67 67) u107 107),Z2701⟩,⟨⟨Z599,Z4024,Z599,Z599⟩,Z1349,(R u7 Z1968 7),(R Z2883 u64 64)⟩,⟨⟨Z784,Z4111,Z784,Z784⟩,(R u26 Z1486 26),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3337⟩,⟨Z975,Z1608,(R (R Z2482 u110 110) u128 128),Z3569⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3817,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,Z1181,Z1830,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u6 Z638 6),Z4043,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1384,Z2023,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z828 65),Z4139,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1517,(R Z2274 u107 107),Z3388⟩,⟨Z1001,(R Z1635 u128 128),(R u121 Z2531 121),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3663,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1055 u69 69),(R u65 Z1685 65),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z527,Z3860,Z527,Z527⟩,(R u57 (R u26 Z1220 26) 57),(R Z1875 u5 5),(R Z2802 u114 114)⟩,⟨⟨(R Z709 u47 47),Z4079,(R Z709 u47 47),(R Z709 u47 47)⟩,Z1420,(R u57 (R u43 Z2067 43) 57),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨Z903,Z4159,Z903,Z903⟩,Z1547,(R u46 Z2340 46),Z3462⟩⟩,⟨⟨⟨Z368,Z3724,Z368,Z368⟩,(R u70 Z1099 70),(R u43 Z1748 43),Z2682⟩,⟨⟨Z566,Z3882,Z566,Z566⟩,(R (R u26 Z1293 26) u58 58),(R u6 Z1921 6),Z2821⟩,⟨⟨Z755,Z4098,Z755,Z755⟩,Z1466,(R u46 Z2124 46),Z3317⟩,⟨Z939,Z1572,(R Z2429 u107 107),Z3519⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3774,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1144 71),Z1799,Z2713⟩,⟨⟨Z609,Z4028,Z609,Z609⟩,(R Z1372 u123 123),(R u71 Z1988 71),Z2898⟩,⟨⟨(R Z790 u72 72),(R (R Z4116 u50 50) u114 114),(R Z790 u72 72),(R Z790 u72 72)⟩,Z1491,Z2260,Z3352⟩,⟨Z981,(R Z1613 u64 64),(R Z2486 u128 128),Z3575⟩⟩,⟨⟨⟨Z474,Z3826,Z474,Z474⟩,(R Z1189 u8 8),Z1837,Z2757⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4047,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u26 Z1388 26),(R Z2034 u8 8),Z3052⟩,⟨⟨(R u65 Z835 65),Z4143,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1529 u90 90),Z2315,Z3413⟩,⟨Z1013,(R Z1639 u128 128),Z2595,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,(R u1 Z1653 1),(R Z2616 u59 59)⟩,⟨⟨(R u43 Z484 43),Z3831,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1196,Z1847,(R Z2776 u50 50)⟩,⟨⟨(R u70 Z670 70),Z4068,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1393,Z2043,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u26 Z850 26),(R (R Z4148 u50 50) u114 114),(R u26 Z850 26),(R u26 Z850 26)⟩,Z1535,(R (R Z2326 u110 110) u125 125),Z3425⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3690,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),(R (R Z1716 u2 2) u50 50),Z2655⟩,⟨⟨Z538,Z3866,Z538,Z538⟩,(R u57 Z1231 57),Z1886,Z2809⟩,⟨⟨(R u71 Z723 71),Z4086,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1427 u90 90),(R u57 (R u43 Z2078 43) 57),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨Z916,Z4164,Z916,Z916⟩,Z1555,(R u46 Z2346 46),Z3488⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3749,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1110,(R u43 Z1760 43),Z2693⟩,⟨⟨Z575,Z4015,Z575,Z575⟩,Z1334,(R u70 Z1941 70),Z2859⟩,⟨⟨Z766,Z4104,Z766,Z766⟩,(R Z1478 u125 125),(R Z2165 u110 110),Z3323⟩,⟨Z951,Z1579,Z2435,Z3545⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3791,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1163,(R Z1820 u44 44),Z2732⟩,⟨⟨Z618,Z4035,Z618,Z618⟩,(R u26 Z1377 26),(R u71 Z2002 71),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z802 1),Z4121,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1497,Z2265,Z3376⟩,⟨Z990,Z1619,(R u57 Z2503 57),Z3591⟩⟩⟩,⟨⟨⟨⟨Z141,Z3651,Z141,Z141⟩,Z1041,(R u65 Z1673 65),Z2624⟩,⟨⟨Z503,Z3837,Z503,Z503⟩,Z1204,Z1851,Z2783⟩,⟨⟨Z686,Z4072,Z686,Z686⟩,Z1407,Z2051,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z892 u66 66) u90 90),(R (R Z4152 u50 50) u114 114),(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,Z1539,(R u46 Z2331 46),Z3434⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3710,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1079,Z1724,Z2665⟩,⟨⟨(R Z553 u44 44),Z3875,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1257 121),Z1895,Z2813⟩,⟨⟨(R u71 Z730 71),Z4090,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1453 u61 61),(R u121 Z2096 121),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨Z926,Z1564,Z2410,Z3500⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3761,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),Z1775,(R Z2697 u114 114)⟩,⟨⟨Z580,Z4020,Z580,Z580⟩,(R Z1345 u59 59),(R Z1952 u110 110),Z2875⟩,⟨⟨Z777,Z4108,Z777,Z777⟩,(R u26 Z1482 26),(R (R Z2169 u110 110) u122 122),Z3331⟩,⟨Z964,Z1586,Z2468,Z3564⟩⟩,⟨⟨⟨Z451,Z3806,Z451,Z451⟩,Z1174,Z1827,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R Z627 u69 69),Z4040,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1381,Z2017,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z821 65),Z4134,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,Z2269,Z3384⟩,⟨Z998,Z1627,(R u121 Z2525 121),Z3609⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3656,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R Z1051 u69 69),(R u65 Z1681 65),(R Z2643 u119 119)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3854,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R Z1213 u72 72),Z1866,Z2794⟩,⟨⟨(R u7 Z697 7),Z4076,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1411,(R Z2061 u72 72),Z3158⟩,⟨⟨Z898,Z4156,Z898,Z898⟩,Z1544,(R u46 Z2335 46),Z3443⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3719,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),(R (R Z1744 u66 66) u114 114),Z2679⟩,⟨⟨Z562,Z3879,Z562,Z562⟩,(R Z1263 u90 90),(R u6 Z1912 6),Z2818⟩,⟨⟨Z745,(R (R Z4095 u50 50) u114 114),Z745,Z745⟩,Z1460,(R u121 Z2109 121),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z933,Z1569,Z2418,Z3510⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3767,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1130 7),(R (R Z1796 u67 67) u107 107),Z2704⟩,⟨⟨(R Z601 u5 5),(R (R Z4025 u50 50) u114 114),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1353,(R u7 Z1971 7),(R Z2884 u64 64)⟩,⟨⟨(R Z786 u72 72),Z4112,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u26 Z1487 26),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3339⟩,⟨Z976,(R Z1609 u64 64),(R Z2483 u110 110),Z3570⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),Z3823,(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,(R Z1184 u8 8),Z1832,Z2753⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4044,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1385,Z2025,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z830 65),(R (R Z4140 u50 50) u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,Z2276,Z3390⟩,⟨Z1002,(R Z1636 u128 128),(R u121 Z2532 121),Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3670,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1057,Z1687,Z2647⟩,⟨⟨Z528,Z3861,Z528,Z528⟩,(R u57 (R u26 Z1223 26) 57),Z1880,(R Z2804 u114 114)⟩,⟨⟨(R u71 Z714 71),Z4082,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R u57 Z2070 57),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨Z905,Z4160,Z905,Z905⟩,Z1549,(R u46 Z2341 46),Z3469⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3735,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1100 70),(R u43 Z1751 43),Z2683⟩,⟨⟨Z567,Z3883,Z567,Z567⟩,(R (R u26 Z1294 26) u58 58),(R u46 (R u6 Z1923 6) 46),Z2823⟩,⟨⟨Z758,Z4099,Z758,Z758⟩,Z1468,(R u46 Z2135 46),Z3318⟩,⟨Z942,Z1573,(R Z2430 u107 107),Z3521⟩⟩,⟨⟨⟨Z417,Z3784,Z417,Z417⟩,(R u71 Z1148 71),Z1802,(R Z2721 u61 61)⟩,⟨⟨Z610,Z4029,Z610,Z610⟩,(R Z1373 u123 123),(R u71 Z1991 71),Z2904⟩,⟨⟨(R Z791 u72 72),Z4117,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u26 Z1492 26),Z2261,Z3353⟩,⟨Z982,Z1614,(R (R Z2487 u110 110) u128 128),Z3577⟩⟩,⟨⟨⟨Z477,Z3827,Z477,Z477⟩,Z1190,Z1838,Z2761⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4063,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u26 Z1389 26),(R Z2035 u8 8),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z837 65),Z4144,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1530 u90 90),Z2317,Z3415⟩,⟨Z1019,Z1640,Z2606,Z3618⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
