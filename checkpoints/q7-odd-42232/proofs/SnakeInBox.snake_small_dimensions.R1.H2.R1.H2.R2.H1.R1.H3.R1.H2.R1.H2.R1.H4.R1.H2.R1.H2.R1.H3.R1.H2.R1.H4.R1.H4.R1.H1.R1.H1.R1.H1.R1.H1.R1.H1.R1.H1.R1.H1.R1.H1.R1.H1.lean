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
private def s2266840 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (lf 7449468967) (lf 12101532530700077023240) (lf 136355080093896)) (node (node (lf 10256632915856673923090) (lf 126454038577176) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 466999) (lf 14027448523) (lf 13577312605488510795824)) (node (node (lf 14832378013) (lf 126458870415456) (lf 14832378013) (lf 14832378013)) (lf 106115557187757) (lf 188021991850006) (lf 3293443)) (node (lf 1409189) (lf 106115557171361) (lf 1843297) (lf 3522869))) (node (node (node (lf 385055) (lf 3309933) (lf 385055) (lf 385055)) (lf 7583834161) (lf 8560262138234951729288) (lf 129207851638955)) (node (node (lf 88520954929301) (lf 136351656640566) (lf 88520954929301) (lf 88520954929301)) (lf 8120705081) (lf 12396716465226540220488) (lf 203416228479026)) (node (node (lf 10671579287) (lf 131957099724906) (lf 10671579287) (lf 10671579287)) (lf 69823350956091) (lf 190221619183690) (lf 3326221)) (node (lf 126455515504802) (lf 13356277955) (lf 1013431976446263456) (lf 3375425))) (node (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 129206509461699) (lf 139104396091627)) (node (node (lf 50029725442067) (lf 119859653066816) (lf 50029725442067) (lf 50029725442067)) (lf 11584834534455804051482) (lf 6107603027) (lf 136904768684216)) (node (lf 10625756967207516225564) (lf 106115691405471) (lf 990912328639266970) (lf 3375385)) (node (lf 102816082665643) (lf 112713432342723) (lf 61029808365639) (lf 3457353))) (node (node (node (lf 10182981046451145187346) (lf 3539325) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 31339772698647) (lf 15906480331) (lf 69826572574823)) (node (node (lf 837756402579759250) (lf 138551887888456) (lf 837756402579759250) (lf 837756402579759250)) (lf 846779546229620890) (lf 186922681647124) (lf 25636626542)) (node (lf 2617548835) (lf 9371810785588483047582) (lf 139103053717709) (lf 3457321)) (node (lf 7315234853) (lf 12027736546106405347394) (lf 62129454243913) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 119311039013063) (lf 61030211084363)) (node (node (lf 86871620378770) (lf 138548666662936) (lf 86871620378770) (lf 86871620378770)) (lf 35737953558553) (lf 14966972619) (lf 132507057856689)) (node (node (lf 8117414157133615939732) (lf 138553498501216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 123709622493337) (lf 3449251)) (node (lf 3691372583) (lf 869299194305118368) (lf 193520556703776) (lf 3473719))) (node (node (node (lf 1433759) (lf 3309935) (lf 1433759) (lf 1433759)) (lf 132504104607919) (lf 50032947060803) (lf 1062978719843958954)) (node (node (lf 119309428007063) (lf 109963645616186) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184567) (lf 132505178595529) (lf 15168323762)) (node (node (lf 14966579351) (lf 136355548954736) (lf 14966579351) (lf 14966579351)) (lf 69823350956079) (lf 122610379350227) (lf 3260687)) (node (lf 2617548809) (lf 13624729795) (lf 6913024067) (lf 3506497))) (node (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (lf 12282388627) (lf 1053955576194228418) (lf 139104127639725)) (node (node (lf 50031738707987) (lf 128655746220096) (lf 50031738707987) (lf 50031738707987)) (lf 105016045559979) (lf 680003) (lf 208915598770236)) (node (lf 123705863954585) (lf 140200686117047) (lf 139103322218715) (lf 3162395)) (node (lf 129205167038635) (lf 954875284611965122) (lf 13208337187768711561254) (lf 3260747))) (node (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579666835947558) (lf 14832738501) (lf 69826572574767)) (node (node (lf 2214830107) (lf 1736788) (lf 2214830107) (lf 2214830107)) (lf 68723839311931) (lf 119311307415701) (lf 210015244632126)) (node (lf 11208532131) (lf 35738356162593) (lf 9298167940976408625308) (lf 3260715)) (node (lf 12684992683) (lf 113263121064130) (lf 7047274569) (lf 3490135)))) (node (node (node (node (lf 145140366901257) (lf 3506535) (lf 145140366901257) (lf 145140366901257)) (lf 12819226791) (lf 128107132035269) (lf 61030076801099)) (node (node (lf 1253401) (lf 109963377180726) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 53331750412361) (lf 132506990739632)) (node (node (lf 4228128799) (lf 2031736) (lf 4228128799) (lf 4228128799)) (lf 1135012671898730668) (lf 136904298930377) (lf 3383707)) (node (lf 56628540137507) (lf 1597507) (lf 123710025113761) (lf 3391803))) (node (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (lf 131954281685166) (lf 12175256455500821782594) (lf 62129722712141)) (node (node (lf 101715631349897) (lf 126456320278586) (lf 101715631349897) (lf 101715631349897)) (lf 136352328261814) (lf 132506252353741) (lf 25233924152)) (node (node (lf 35736342749209) (lf 139654620758136) (lf 35736342749209) (lf 35736342749209)) (lf 69823216705591) (lf 121510733439131) (lf 3195157)) (node (lf 10920940896786848186376) (lf 15235375299) (lf 13060772241828601151522) (lf 3227973))) (node (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 4094058517) (lf 7315497035) (lf 1135039063399415980)) (node (node (lf 120407194837147) (lf 139650862661696) (lf 120407194837147) (lf 120407194837147)) (lf 103916399583387) (lf 14698586323) (lf 139104127525053)) (node (lf 123708011454621) (lf 105015911309471) (lf 121510733455517) (lf 3408159)) (node (lf 129205167022243) (lf 116561924391109) (lf 128108608413863) (lf 3178833))) (node (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 1695823) (lf 69826438324271)) (node (node (lf 4093911069) (lf 136353669906516) (lf 4093911069) (lf 4093911069)) (lf 68723570860077) (lf 990910679573217428) (lf 17114579134)) (node (lf 12013854883) (lf 11806208974138999439392) (lf 140202833862863) (lf 3178801)) (node (lf 12684992677) (lf 1646665) (lf 8121032777) (lf 3440987)))) (node (node (node (node (lf 1417373) (lf 3391851) (lf 1417373) (lf 1417373)) (lf 7583703087) (lf 128107668971721) (lf 13355938164705535475754)) (node (node (lf 18143619751945) (lf 1490998) (lf 18143619751945) (lf 18143619751945)) (lf 466969) (lf 62127843418185) (lf 1085497268139327664)) (node (node (lf 10551816850933027127318) (lf 131956831289446) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 1564735) (lf 1117015867454554312) (lf 3195149)) (node (lf 127005338427555) (lf 5033746499) (lf 1013431976714764496) (lf 3244351))) (node (node (node (lf 1812127763) (lf 3424627) (lf 1812127763) (lf 1812127763)) (lf 417827) (lf 120410282221763) (lf 68727060930637)) (node (node (lf 7969822186296669536392) (lf 138550948364346) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064487963) (lf 1080987069898670284) (lf 16712007896)) (node (lf 53330676293661) (lf 69823216672799) (lf 120410684874907) (lf 3211543)) (node (lf 58827831894059) (lf 46734412128323) (lf 15772442819) (lf 3227975))) (node (node (node (lf 1946361877) (lf 3416479) (lf 1946361877) (lf 1946361877)) (lf 1387141673934684180) (lf 12249124497688531386436) (lf 62129856929895)) (node (node (lf 102815008776339) (lf 126457259802696) (lf 102815008776339) (lf 102815008776339)) (lf 102816351084699) (lf 14698569875) (lf 139104060407996)) (node (lf 1008911880453079196) (lf 140200551833775) (lf 139103322218709) (lf 3227943)) (node (lf 1417261) (lf 56630151028807) (lf 127558852591782) (lf 3391829))) (node (node (node (lf 3691192343) (lf 116558433779736) (lf 3691192343) (lf 3691192343)) (lf 855785096552431766) (lf 5302214727) (lf 1974385)) (node (node (lf 12684861595) (lf 126458467762266) (lf 12684861595) (lf 12684861595)) (lf 8389140541) (lf 5570617367) (lf 3187075)) (node (lf 8338730055520019054755) (lf 106115691389105) (lf 1144037465621479630) (lf 3391797)) (node (lf 1433647) (lf 57729796874311) (lf 136904835915977) (lf 3408225))))) (node (node (node (node (node (lf 548883) (lf 3539297) (lf 548883) (lf 548883)) (lf 7449600047) (lf 12101532530700077006856) (lf 136355549880520)) (node (node (lf 100615582834835) (lf 128653061865496) (lf 100615582834835) (lf 100615582834835)) (lf 3825655833) (lf 14027448519) (lf 13577312605488242360368)) (node (node (lf 12684861589) (lf 128657893703776) (lf 12684861589) (lf 12684861589)) (lf 106115557187741) (lf 22951804950) (lf 3326211)) (node (lf 1368103) (lf 106115288670369) (lf 23623114832) (lf 3359031))) (node (node (node (lf 647199) (lf 3342701) (lf 647199) (lf 647199)) (lf 11216124835161333678124) (lf 8560262142083443769480) (lf 129758144512202)) (node (node (lf 101715094462613) (lf 138550679928886) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023577) (lf 12396716473473078771788) (lf 1859795)) (node (node (lf 12819095707) (lf 136355146301546) (lf 12819095707) (lf 12819095707)) (lf 35738356211759) (lf 190221619183642) (lf 3162383)) (node (lf 126456052375714) (lf 13624713411) (lf 1013430876934635680) (lf 3408193))) (node (node (node (lf 12013707411) (lf 3375481) (lf 12013707411) (lf 12013707411)) (lf 3959840803) (lf 129207314800843) (lf 132507057873101)) (node (node (lf 50031738724379) (lf 123158187999296) (lf 50031738724379) (lf 50031738724379)) (lf 11584825526706189451290) (lf 5704933443) (lf 136904768684216)) (node (lf 88521357631641) (lf 140200686117051) (lf 999919527894007962) (lf 3424537)) (node (lf 129204361732267) (lf 117111478853827) (lf 61029808365607) (lf 3490121))) (node (node (node (lf 86321931657363) (lf 3359103) (lf 86321931657363) (lf 86321931657363)) (lf 34638307680279) (lf 14027432133) (lf 62129856897103)) (node (node (lf 981871590655615122) (lf 139651399532616) (lf 981871590655615122) (lf 981871590655615122)) (lf 855786745484361882) (lf 1531270608053633044) (lf 210015244632126)) (node (lf 2885984291) (lf 9371806279240076607646) (lf 139103053717661) (lf 3162411)) (node (lf 7315365933) (lf 127007083520195) (lf 7584161895) (lf 3408215)))) (node (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 114912455614601) (lf 61030211084331)) (node (node (lf 100065759912082) (lf 139648178307096) (lf 100065759912082) (lf 100065759912082)) (lf 66524816023607) (lf 14966972615) (lf 132507057660081)) (node (node (lf 1302559) (lf 1884262) (lf 1302559) (lf 1302559)) (lf 139101174472877) (lf 136903762026697) (lf 3482023)) (node (lf 6912598055) (lf 869299194305052832) (lf 193520556703776) (lf 3506487))) (node (node (node (lf 1695903) (lf 3375473) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 58829979623499) (lf 129207784521898)) (node (node (lf 88520954912905) (lf 116560715481146) (lf 88520954912905) (lf 88520954912905)) (lf 136901614297241) (lf 132506252353743) (lf 2039929)) (node (node (lf 14966841503) (lf 138554572243056) (lf 14966841503) (lf 14966841503)) (lf 69823350956063) (lf 122610379350219) (lf 3293455)) (node (lf 7046832165) (lf 14161600707) (lf 6913024035) (lf 3522881))) (node (node (node (lf 12013756563) (lf 3473785) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 1679437) (lf 139104396091597)) (node (node (lf 10404224882845128286226) (lf 131954281152576) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105016045559963) (lf 679955) (lf 25502392380)) (node (lf 123708011454623) (lf 140200686117039) (lf 123709890977949) (lf 3195163)) (node (lf 102816082649251) (lf 112163609419970) (lf 13208364209916567142438) (lf 3342667))) (node (node (node (lf 85772108734610) (lf 3473791) (lf 85772108734610) (lf 85772108734610)) (lf 11437260579666835947542) (lf 15906480325) (lf 69826438324327)) (node (node (lf 1946378261) (lf 126458065109076) (lf 1946378261) (lf 1946378261)) (lf 4094124077) (lf 121510330671253) (lf 210015244632126)) (node (lf 12013838499) (lf 96716463925156082222497824) (lf 123710025195727) (lf 3440941)) (node (lf 15906218155) (lf 126457260597442) (lf 66528037642313) (lf 3539287)))) (node (node (node (node (lf 1245321) (lf 3539303) (lf 1245321) (lf 1245321)) (lf 855780697969082534) (lf 114912455598217) (lf 61030076801067)) (node (node (lf 18143619768341) (lf 116560447045686) (lf 18143619768341) (lf 18143619768341)) (lf 532537) (lf 62127843434569) (lf 1085497268139327664)) (node (node (lf 2080595991) (lf 2064508) (lf 2080595991) (lf 2080595991)) (lf 1135012671898730652) (lf 123709622395033) (lf 3178761)) (node (lf 56628540203047) (lf 4765294659) (lf 123709890961617) (lf 3440955))) (node (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 12175328513094859710530) (lf 62129722712109)) (node (node (lf 6789122479188201341064) (lf 128655343566906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136352328261784) (lf 132506252353737) (lf 206716307046456)) (node (node (lf 53328528793625) (lf 139654889193596) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705583) (lf 121510733373595) (lf 3227925)) (node (lf 1400875) (lf 8338874188302428700867) (lf 15772475619) (lf 3342661))) (node (node (node (lf 1677893651) (lf 3219847) (lf 1677893651) (lf 1677893651)) (lf 1387141674337452068) (lf 5436448837) (lf 1080994218401956012)) (node (node (lf 102814874558611) (lf 116561655005256) (lf 102814874558611) (lf 102814874558611)) (lf 105015911276715) (lf 14295916739) (lf 16980476124)) (node (lf 123708011454617) (lf 140200551866551) (lf 139103053766861) (lf 3178785)) (node (lf 837765199746654370) (lf 1630279) (lf 127558852821190) (lf 3211601))) (node (node (node (lf 1677910035) (lf 102264782405656) (lf 1677910035) (lf 1677910035)) (lf 855785096552530086) (lf 5436465227) (lf 69826438291535)) (node (node (lf 4093878293) (lf 138552693194836) (lf 4093878293) (lf 4093878293)) (lf 68723570860061) (lf 972894631594852500) (lf 17114579134)) (node (lf 15235080355) (lf 106115691421881) (lf 140202833862815) (lf 3211569)) (node (lf 15906218149) (lf 44535120453701) (lf 13282196226605860044872) (lf 3490139)))) (node (node (node (node (lf 1679517) (lf 3457387) (lf 1679517) (lf 1679517)) (lf 4362477613) (lf 8560262142083443769540) (lf 130307900334283)) (node (node (lf 10330428900450345598996) (lf 126456051843126) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 991289) (lf 62128917192781) (lf 811091)) (node (node (lf 10805829787) (lf 136354877866086) (lf 10805829787) (lf 10805829787)) (lf 35738356244535) (lf 1008925627771322520) (lf 3244301)) (node (lf 127005875298467) (lf 6644359235) (lf 8302034753247350751392) (lf 3277119))) (node (node (node (lf 3422740499) (lf 3473779) (lf 3422740499) (lf 3422740499)) (lf 417811) (lf 129206375243971) (lf 68727060930605)) (node (node (lf 7969822190145161576584) (lf 139650460008506) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638576115739) (lf 1080987069898653896) (lf 16712007864)) (node (lf 53330676293657) (lf 96111964126363120197550110) (lf 999920078253867210) (lf 3227927)) (node (lf 58827831861283) (lf 46734412161093) (lf 15772442787) (lf 3342663))) (node (node (node (lf 46731190542357) (lf 3441021) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674337337364) (lf 14027432139) (lf 69826572574827)) (node (node (lf 120407194820755) (lf 128656283091016) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844221098) (lf 981901281160872082) (lf 139104060407996)) (node (lf 1008911880453079192) (lf 140200551833759) (lf 123709890928797) (lf 3309863)) (node (lf 3020251173) (lf 6912811079) (lf 127008761233574) (lf 3424597))) (node (node (node (lf 30238650327059) (lf 119856968712216) (lf 30238650327059) (lf 30238650327059)) (lf 855784546461073558) (lf 7449731147) (lf 62129856946257)) (node (node (lf 14832345243) (lf 128657491050586) (lf 14832345243) (lf 14832345243)) (lf 68723839311901) (lf 22951903302) (lf 3195139)) (node (lf 303139) (lf 106115691389089) (lf 1008928926708908190) (lf 3424565)) (node (lf 3288719399) (lf 44535120453641) (lf 136905372803273) (lf 3440993))))) (node (node (node (node (node (lf 141841429446674) (lf 3195235) (lf 141841429446674) (lf 141841429446674)) (lf 91277957943850287122169894) (lf 119310502125765) (lf 1925227)) (node (node (lf 100615985504407) (lf 131951596797976) (lf 100615985504407) (lf 100615985504407)) (lf 8120639543) (lf 14966989007) (lf 13577312604388730732592)) (node (node (lf 14832345237) (lf 131956428636256) (lf 14832345237) (lf 14832345237)) (lf 139101174472891) (lf 123709622493385) (lf 3350935)) (node (lf 3691307043) (lf 7121298999747529801888) (lf 23623114784) (lf 3408183))) (node (node (node (lf 647215) (lf 3162479) (lf 647215) (lf 647215)) (lf 106114751783085) (lf 8560262142083443753096) (lf 129758144512170)) (node (node (lf 119307280507029) (lf 139650191573046) (lf 119307280507029) (lf 119307280507029)) (lf 8120639513) (lf 123709085573325) (lf 1859763)) (node (node (lf 14966579355) (lf 138554169589866) (lf 14966579355) (lf 14966579355)) (lf 35738356211743) (lf 190221619118106) (lf 3211535)) (node (lf 126456052433063) (lf 14161584323) (lf 1859683) (lf 3440961))) (node (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 129207314768067) (lf 132507057873069)) (node (node (lf 50029859659795) (lf 1572928) (lf 50029859659795) (lf 50029859659795)) (lf 11584834533905444192282) (lf 5704933395) (lf 2072701)) (node (lf 106113677910173) (lf 106115691372719) (lf 123709890978005) (lf 3490073)) (node (lf 102815948431523) (lf 117111747289283) (lf 13208364209916567371846) (lf 3162443))) (node (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (lf 30239992635415) (lf 14832771277) (lf 62129856897071)) (node (node (lf 981886983818403986) (lf 119860995244116) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 1531270608053633044) (lf 25636626494)) (node (lf 6644080675) (lf 1581121) (lf 8265136760400524181660) (lf 3195179)) (node (lf 90673421238059478307651620) (lf 127007486189767) (lf 66527500755017) (lf 3424599)))) (node (node (node (node (lf 13020446866) (lf 3424615) (lf 13020446866) (lf 13020446866)) (lf 11745452199) (lf 128107668906183) (lf 59930565173291)) (node (node (lf 100066162573463) (lf 102266795671606) (lf 100066162573463) (lf 100066162573463)) (lf 3825655833) (lf 999913480378728646) (lf 132506789224625)) (node (node (lf 2214846491) (lf 1917034) (lf 2214846491) (lf 2214846491)) (lf 139101174472861) (lf 119311307448473) (lf 3514795)) (node (lf 6912663591) (lf 869299194036617376) (lf 123710025179345) (lf 3522871))) (node (node (node (lf 1695919) (lf 3408241) (lf 1695919) (lf 1695919)) (lf 105564995961004) (lf 58829979639883) (lf 1941613)) (node (node (lf 101715631349909) (lf 123157785346106) (lf 101715631349909) (lf 101715631349909)) (lf 136902151184537) (lf 123709085556937) (lf 25233924200)) (node (node (lf 8191210140627843104918) (lf 139654083887216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576148527) (lf 122610379350171) (lf 3326223)) (node (lf 10920940896786177097736) (lf 15235342531) (lf 7181459523) (lf 3547567))) (node (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 5436448843) (lf 139104396091565)) (node (node (lf 10404368998033204142098) (lf 136352327729216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399648939) (lf 6107586627) (lf 208915598770236)) (node (lf 106113677893785) (lf 140200686117023) (lf 121510733455565) (lf 3244315)) (node (lf 129204361715875) (lf 116561655931074) (lf 13208364209366475784230) (lf 3375437))) (node (node (node (lf 116558702747794) (lf 3506559) (lf 116558702747794) (lf 116558702747794)) (lf 11437233557518980268054) (lf 15906611405) (lf 61030076833839)) (node (node (lf 4093878299) (lf 128657088397396) (lf 4093878299) (lf 4093878299)) (lf 4094124061) (lf 990910679573217476) (lf 2089182)) (node (lf 15235063971) (lf 11806208975238779568176) (lf 140202833862875) (lf 3522861)) (node (lf 12685025453) (lf 126457663258823) (lf 8121098345) (lf 3359067)))) (node (node (node (node (lf 1638537) (lf 3309929) (lf 1638537) (lf 1638537)) (lf 1450033) (lf 128107668906181) (lf 58830516477995)) (node (node (lf 13745439023113) (lf 119858981978166) (lf 13745439023113) (lf 13745439023113)) (lf 4362543129) (lf 62128917192783) (lf 132506990543024)) (node (node (lf 4228112411) (lf 2080894) (lf 4228112411) (lf 4228112411)) (lf 1135011022429847708) (lf 136904298930329) (lf 3227913)) (node (lf 10847144912193109418018) (lf 5033730115) (lf 123709890961569) (lf 3522875))) (node (node (node (lf 1812111379) (lf 3359091) (lf 1812111379) (lf 1812111379)) (lf 450611) (lf 120410416455883) (lf 68726792478797)) (node (node (lf 7969714099905612644488) (lf 131953878499386) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 1008921229322191048) (lf 206716307046456)) (node (lf 53330676293663) (lf 69823216705567) (lf 122610245066907) (lf 3277077)) (node (lf 58827831877675) (lf 1613893) (lf 15504007363) (lf 3162439))) (node (node (node (lf 46730922074131) (lf 3375485) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674337452052) (lf 7315529805) (lf 1135037413930401964)) (node (node (lf 120407060603027) (lf 119860189937736) (lf 120407060603027) (lf 120407060603027)) (lf 105015911276699) (lf 14295916691) (lf 16980476092)) (node (lf 864779649745649816) (lf 140200551866543) (lf 139103053766813) (lf 3211553)) (node (lf 1053937981860438178) (lf 4899528771) (lf 127558852821158) (lf 3342673))) (node (node (node (lf 30238650343447) (lf 105563317338136) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552530070) (lf 5436465223) (lf 69826438291503)) (node (node (lf 10805813403) (lf 139652204838996) (lf 10805813403) (lf 10805813403)) (lf 4362575917) (lf 990909030104334484) (lf 17114579134)) (node (lf 12013887651) (lf 106115691421873) (lf 140202699612367) (lf 3309873)) (node (lf 15906349229) (lf 57729259987013) (lf 136905372803303) (lf 3318163)))) (node (node (node (node (lf 1679533) (lf 3178861) (lf 1679533) (lf 1679533)) (lf 7583703085) (lf 7969930299079227113608) (lf 130307900334251)) (node (node (lf 10330428896601853558792) (lf 128655075131446) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8120639513) (lf 62128917192777) (lf 811059)) (node (node (lf 12819112095) (lf 138553901154406) (lf 12819112095) (lf 12819112095)) (lf 35738356244527) (lf 1117015867454455960) (lf 3260685)) (node (lf 127005875364007) (lf 5570650179) (lf 1013431976714764448) (lf 3309887))) (node (node (node (lf 5570224147) (lf 3506547) (lf 5570224147) (lf 5570224147)) (lf 3959873587) (lf 129207314784459) (lf 13429734148749316948012)) (node (node (lf 7969822190145161560200) (lf 109964048269376) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638576050203) (lf 1728595) (lf 16711876792)) (node (lf 10625612834976808796184) (lf 106115691405495) (lf 999920078253867162) (lf 3277079)) (node (lf 10994736874783114616866) (lf 1459208065542299714) (lf 1053968771877191842) (lf 3375433))) (node (node (node (lf 5704458261) (lf 3473789) (lf 5704458261) (lf 5704458261)) (lf 1499191) (lf 13758980293) (lf 62129856929871)) (node (node (lf 120409073901723) (lf 131954818023496) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844221082) (lf 1744981) (lf 139104060407996)) (node (lf 1008911880453062808) (lf 7084410014100092207262) (lf 139103322218701) (lf 3408169)) (node (lf 3288703013) (lf 6912794691) (lf 1908841) (lf 3490133))) (node (node (node (lf 3691175955) (lf 123155503644696) (lf 3691175955) (lf 3691175955)) (lf 1515577) (lf 7449731143) (lf 13577312605488510992464)) (node (node (lf 10805813397) (lf 131956025983066) (lf 10805813397) (lf 10805813397)) (lf 8389107757) (lf 188021991850006) (lf 3219847)) (node (lf 368677) (lf 106115691323553) (lf 1144037465621479582) (lf 3473717)) (node (lf 4228259887) (lf 12101532530700077023300) (lf 136355549880550) (lf 3473761))))) (node (node (node (node (node (lf 1335443) (lf 3309923) (lf 1335443) (lf 1335443)) (lf 11879702699) (lf 128106595147973) (lf 61030211084387)) (node (node (lf 100615985488019) (lf 136349643374616) (lf 100615985488019) (lf 100615985488019)) (lf 4362543159) (lf 13893198023) (lf 132507057856721)) (node (node (lf 14832607389) (lf 136354475212896) (lf 14832607389) (lf 14832607389)) (lf 139100906021037) (lf 136904298930389) (lf 3416479)) (node (lf 6912532515) (lf 869299194305118384) (lf 193520556703776) (lf 3424567))) (node (node (node (lf 148439304618014) (lf 3285391) (lf 148439304618014) (lf 148439304618014)) (lf 132503030849709) (lf 1663051) (lf 129758144315562)) (node (node (lf 119307817394327) (lf 105565599039546) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719513) (lf 123709085573321) (lf 1728691)) (node (node (lf 12819095703) (lf 139653681234026) (lf 12819095703) (lf 12819095703)) (lf 69823350956087) (lf 1558295504352788506) (lf 3244303)) (node (lf 3288653861) (lf 15235326147) (lf 7181492323) (lf 3473729))) (node (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (lf 12282388643) (lf 981897982156300482) (lf 139104127639757)) (node (node (lf 50031738740763) (lf 126456722931776) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559987) (lf 745555) (lf 25502392428)) (node (lf 106113677910169) (lf 106115691372703) (lf 123709890977997) (lf 3522841)) (node (lf 129204227498147) (lf 117111747322053) (lf 13208364209916567371814) (lf 3195211))) (node (node (node (lf 117108525670547) (lf 3408255) (lf 117108525670547) (lf 117108525670547)) (lf 34638307581975) (lf 15906513101) (lf 69826572574799)) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (lf 4362575931) (lf 121510599237829) (lf 210015244632126)) (node (lf 6644097059) (lf 35738356228129) (lf 9298167940976811278492) (lf 3244331)) (node (lf 11879686315) (lf 127007486173379) (lf 8121032807) (lf 3473751)))) (node (node (node (node (lf 4899151881) (lf 3457383) (lf 4899151881) (lf 4899151881)) (lf 12819226795) (lf 119311039013061) (lf 59930564976683)) (node (node (lf 100066162565266) (lf 105565330604086) (lf 100066162565266) (lf 100066162565266)) (lf 8120639543) (lf 1712209) (lf 132506990739664)) (node (node (lf 2214846487) (lf 1966192) (lf 2214846487) (lf 2214846487)) (lf 864795044787617948) (lf 136903762026649) (lf 3547567)) (node (lf 56628003266595) (lf 869298094524989600) (lf 123710025179297) (lf 3359035))) (node (node (node (lf 13825851550) (lf 3441009) (lf 13825851550) (lf 13825851550)) (lf 131953275027628) (lf 58829979607107) (lf 68727060930667)) (node (node (lf 119309428007061) (lf 1523770) (lf 119309428007061) (lf 119309428007061)) (lf 105565532897432) (lf 132505178579145) (lf 206716307046456)) (node (node (lf 1318945) (lf 138555109113976) (lf 1318945) (lf 1318945)) (lf 34638576148511) (lf 121510733439179) (lf 3178773)) (node (lf 10920940896786848202760) (lf 14161633475) (lf 7181459491) (lf 3178821))) (node (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 837769598262853778) (lf 5167996997) (lf 1135039063399416012)) (node (node (lf 102815008792731) (lf 138551351017536) (lf 102815008792731) (lf 102815008792731)) (lf 103916399648923) (lf 6107586579) (lf 208915598770236)) (node (lf 123705863938201) (lf 105015911309487) (lf 139103053766869) (lf 3277083)) (node (lf 129205167055019) (lf 116561924366530) (lf 128108608643239) (lf 3539279))) (node (node (node (lf 116558702772373) (lf 3539327) (lf 116558702772373) (lf 116558702772373)) (lf 105015777091751) (lf 8707854109071898132676) (lf 69826438324303)) (node (node (lf 2214830101) (lf 131955623329876) (lf 2214830101) (lf 2214830101)) (lf 8389107771) (lf 8117540287063797563540) (lf 2089150)) (node (lf 11476983971) (lf 11806208975238779568160) (lf 123710025195679) (lf 3522863)) (node (lf 15906250925) (lf 126457663250626) (lf 7584161865) (lf 3391835)))) (node (node (node (node (lf 147339658756124) (lf 3359083) (lf 147339658756124) (lf 147339658756124)) (lf 4362477615) (lf 128106595131529) (lf 13355938164705535475786)) (node (node (lf 18143619768329) (lf 123157516910646) (lf 18143619768329) (lf 18143619768329)) (lf 8120705081) (lf 53331750395977) (lf 132506722107568)) (node (node (lf 4228112407) (lf 128658296356966) (lf 4228112407) (lf 4228112407)) (lf 1135012671898615964) (lf 136903761928345) (lf 3178765)) (node (lf 100617059360931) (lf 6644342851) (lf 123709622460577) (lf 3162431))) (node (node (node (lf 5570207763) (lf 3391859) (lf 5570207763) (lf 5570207763)) (lf 483379) (lf 129206509478091) (lf 68726792478765)) (node (node (lf 7969822190145161576596) (lf 136351925076026) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638710399003) (lf 1080978823360118984) (lf 136904835801273)) (node (lf 53328528777241) (lf 69823216672815) (lf 122610245001371) (lf 3162391)) (node (lf 32438747488291) (lf 46734143692867) (lf 15504007331) (lf 3211591))) (node (node (node (lf 5704425491) (lf 3391869) (lf 5704425491) (lf 5704425491)) (lf 1387139474911428628) (lf 7315497029) (lf 1135039063399170220)) (node (node (lf 120409073885339) (lf 1638472) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 14698569923) (lf 16980345020)) (node (lf 1008894837821505688) (lf 140200551866527) (lf 123709890928845) (lf 3277089)) (node (lf 1053944579064430763) (lf 5302198343) (lf 1044962122311188646) (lf 3375445))) (node (node (node (lf 2080579607) (lf 109961363914776) (lf 2080579607) (lf 2080579607)) (lf 828762948696850582) (lf 7449747535) (lf 110620845065368920025317422)) (node (node (lf 10537361557) (lf 1785946) (lf 10537361557) (lf 10537361557)) (lf 4362575901) (lf 990910679573102740) (lf 3162371)) (node (lf 15235113123) (lf 106115691421857) (lf 140202699612319) (lf 3375413)) (node (lf 8707709976289488486564) (lf 40136939708425) (lf 132506789404873) (lf 3375457)))) (node (node (node (node (lf 13691617436) (lf 3195245) (lf 13691617436) (lf 13691617436)) (lf 62126769446957) (lf 8560226109437932765320) (lf 130307900137643)) (node (node (lf 10330428900450345598984) (lf 131953610063926) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4362543129) (lf 12396644407632502292552) (lf 679987)) (node (node (lf 14966595743) (lf 139653412798566) (lf 14966595743) (lf 14966595743)) (lf 35738356244511) (lf 1794139) (lf 3293453)) (node (lf 100067236438178) (lf 6644392003) (lf 1013431976714698912) (lf 3350935))) (node (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 120410416439491) (lf 13429788191944845393964)) (node (node (lf 1269787) (lf 116561118134336) (lf 1269787) (lf 1269787)) (lf 11584834534455804051498) (lf 696403) (lf 136904768684216)) (node (lf 10625756950164884652056) (lf 106115691405487) (lf 999920078253801626) (lf 3326231)) (node (lf 96218878664867) (lf 1459212463857246274) (lf 1892455) (lf 3408201))) (node (node (node (lf 5704491029) (lf 3506557) (lf 5704491029) (lf 5704491029)) (lf 34638441930775) (lf 14832738507) (lf 62129856929839)) (node (node (lf 120409073868947) (lf 136352864600136) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844155546) (lf 186922681647172) (lf 2089087)) (node (lf 1335331) (lf 9371810785588751483038) (lf 139103322218653) (lf 3424553)) (node (lf 7315267629) (lf 6912860231) (lf 66528037642343) (lf 3539285))) (node (node (node (lf 3691241495) (lf 1245208) (lf 3691241495) (lf 3691241495)) (lf 4362543159) (lf 12322920481182758551622) (lf 13577312605488510992432)) (node (node (lf 12684894365) (lf 1835104) (lf 12684894365) (lf 12684894365)) (lf 8389107741) (lf 22951903254) (lf 3227907)) (node (lf 1351842) (lf 106115557171377) (lf 1144037465621381278) (lf 3506485)) (node (lf 4228243495) (lf 12101532526851584983048) (lf 131957033582792) (lf 3490145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x243a49ac0f7003d 0x24de488890b0bbe 0x24e61428297111d 0x1aba49dc5df0d59) (w 0xe8c311493d8bbe 0x2194421493f874e 0x1c2442d4941906a 0x9a4a2c6c71287)) (q (w 0x214c39249478e4a 0x252600280270df6 0xeca4a5c1910326 0xbe4364494d887e) (w 0x254619886e2929f 0x254e22185750a75 0x25563248647003d 0x1c444abc8430d59))) (q (q (w 0x256e432878292b3 0x257e134895d9086 0x5c37b88510e2d 0x16ec0064961800a) (w 0x16e4222862892c7 0x1bde37b800492cb 0x171a4b3c6f900ae 0x1bf438c49698cb2)) (q (w 0x25ae39286fd802e 0x25524b6c43d003d 0x118400f496f81ae 0x25c6312862b03ea) (w 0x92c4b9c24d0019 0x7a4bbc2e112eb 0x25524bcc309060e 0x154c00f497b8612)))) (q (q (q (w 0x25fe26b800c92fb 0x260e2a0898189b2 0x1aa24c2c7110fad 0x1de412a49878b66) (w 0x15d401749898e0e 0x1f824c6c5771317 0x634134498f930a 0x264e03c826a9323)) (q (w 0x203a4cac0df0a79 0x265e3c4880f9066 0x266603f807d1295 0xba4cdc8591089) (w 0xba4cec35706aa 0xb3c29e499f81ba 0x118436949a18d4e 0x269623085409347))) (q (q (w 0x269e23081eb003d 0x11144d4c1d10019 0x215443288169357 0x26b60e8862a902f) (w 0xef43e288510f5d 0x10c61ca844f0862 0x1af24d1c45f1345 0x219440449af8a2a)) (q (w 0x8dc17782529363 0x1da641387689367 0x13ea4cdc99b0ef1 0x1ee24dac4c707be) (w 0x26de39387b99082 0x1f944dcc84910d1 0x1f0e38687c29377 0x1e3a4dec2a90d79))))) (q (q (q (q (w 0xaa435d478f8e22 0x1d664208758937f 0x27064238849105d 0x210c4e1c86510c5) (w 0x271e42c87d8938b 0x20043bf49c98f7e 0x95c4e6c7dd1397 0x1c3638687dc939f)) (q (w 0x7a4e8c9c50d61 0x211435849d38616 0x1f644ebc70713ab 0x1e06387878093b3) (w 0x1de24edc5450a79 0x13444ed49d793ae 0x1c1e383880a93b7 0x211442bc85910ad))) (q (q (w 0x1b4a4efc6cb13bb 0x1c2c3b049e18ac2 0x1d8617486ca8e17 0x9d24f1c4ab0d29) (w 0x218c37249e5848a 0x199c37049e78e22 0x13ec23e86e093d3 0x91418282dc93d7)) (q (w 0x1d2e429874a93db 0x27be42388490f49 0x211a3a4c8510e91 0x21943d049f18e12) (w 0xf1c27647a18f06 0x27d62fd86b893e7 0x1b8a4fbc6610dc5 0x20043a249b99372)))) (q (q (q (w 0x27e6326801e8e8b 0x1b823bcc8590ef1 0x1de43d149fb88ee 0x27fe33786ea93fb) (w 0x218a500c5f50d71 0x1c243fd4985930a 0x280e108802e8e13 0xb72502c9c30fed)) (q (w 0x2792503c24506a6 0x250c3ed49e5867a 0x250e4a1877a9413 0x1d7a505c64b13f1) (w 0x19cc370475f9092 0x283606f82e28ce7 0x1f663ec88590ff1 0x148a507c6a50c49))) (q (q (w 0x21943de4a11898e 0x12742c44a139012 0x9c382872c942b 0x1cb61ed85c48e0b) (w 0x11ba50bc5a70bbe 0x209c3cd44a5894a 0x1e6e013833b0e52 0x13ea50cc8650fc1)) (q (w 0x21243f24a1b931e 0x287e4dd84fa943b 0x288e1ed8a218dca 0x2152512c3270dc9) (w 0x1f8427d4a279386 0x16cc2e94a298e22 0x16940c185d49457 0x28be19386e2945b)))))) (q (q (q (q (q (w 0x1b92518c9c71089 0x60c1344a338662 0x1f0641987c0946b 0x28de43489f10d59) (w 0x1ac251cc28b0d61 0x11b44fc4a3b852e 0x17dc2ea49f98202 0x28fe1f285d2947b)) (q (w 0x1bc2520c5130b41 0x12a434b4a438692 0x25f62aa897c948b 0x291e36986d50616) (w 0x7c524c30d0dad 0x291c326864b12fa 0x243c2f788d69497 0x293e23483ce949b))) (q (q (w 0x19521e4c4690791 0x2946236801f0abe 0x1752529c9a3088d 0xc344e94a558332) (w 0x1b542b18a0a93a7 0x192c4f04a578dae 0x14f252cca5713a6 0x641884a5b89a2)) (q (w 0x11741e743118626 0x21443e243138746 0x1b9e19086e68f8b 0x324217842b12c1) (w 0x148c29080c314bb 0x20a20ddc1b50376 0x9c33b872b0fea 0x297e02e82549053)))) (q (q (q (w 0x1382530c2f90d95 0x13ea531c84d0e1a 0x1be437b4a6587b6 0x1be618c82da8def) (w 0x12fc533c05d09c1 0x25164a2884694d3 0x5a535c29d0d61 0xb9c12947178e2e)) (q (w 0x2022536c297046e 0x16412a495992b2 0x29c611a826a94df 0x1402539c07904d9) (w 0x25ac0134a7580f2 0x1bee42986fa92d7 0xfde28083f70139 0x26e613489b90f0d))) (q (q (w 0x1d0253bc23d0d41 0x1aea3a0c78310ca 0xc6c13547838bea 0x19ac2e34a7980f2) (w 0x29f624e868494f7 0x1b3253fc49d0cf9 0x2a0625f84e11412 0x1eaa541c66b0b89)) (q (w 0x16f4354470f8e1e 0x2a1622485428f57 0x1b5a50ac13b1429 0x66c2eb4a878a92) (w 0x2a2e0cd85da9513 0x250635089410d65 0x107a546c4bf09c1 0x13640704a8f87a6))))) (q (q (q (q (w 0x2a4e32d86e09523 0x137a54ac16d0d51 0x88433f4a97897e 0x2a6e03c84fe9533) (w 0x1aca54ec04d01c5 0x28644214a9f8be2 0x2a8e09d85849543 0x1f8438887f70b09)) (q (w 0x1f8650d8a8c8e23 0x1614384c709108d 0xa8c09d88478d62 0x1f8c42c88369437) (w 0x1c00485bc954b 0x2bc054804e954f 0x1fa4400878a9553 0x2ab62d986229557))) (q (q (w 0x298e02e8a630d65 0x20324ecc9d909c1 0x2abe434880d9092 0x21a43c3c8490f0d) (w 0xc9c51282691563 0x171c38388369567 0x160a383c18d0d42 0x6342e34ab5893a)) (q (w 0x2ae638486ac956f 0x1aa24dbc9b7004d 0xc643774abb954e 0x2afe11a8252957b) (w 0x2ad2560c31904d1 0x171255cc5eb1572 0x1fe2561c6590b4e 0x16143658ac590ae)))) (q (q (q (w 0x2b264a286ae958f 0x1b1c565ca270dc1 0x2b3e51386ca959b 0x218c415c8651055) (w 0x1fda568c67d10c7 0x1a9416e4ad39432 0xbbc3654ad58c46 0x2b662638a9a95af)) (q (w 0x11144b282d90a85 0x27743674adb8d4e 0x205e40b86188d9f 0x2a1600480df1509) (w 0x1ffa56ec62f0d8d 0x1c2435a47ff9002 0x281650285848e13 0x9a4a2c9450d59))) (q (q (w 0x266413447278e4e 0x99c2e54adf84d6 0x1c00584da84cf 0x2b86555826a89b7) (w 0x1e41448a9b064e 0x2b9650f86e095c7 0x1aca573c66107b6 0x272c12a4ae9908a)) (q (w 0x28c426f47dd8fba 0x20c2575c6ad1397 0xf4c27d4aed9066 0x2bc64e286ae95df) (w 0x1b82579c4c714c9 0x93c3544af5955e 0x2bc657886e495ef 0x1ab457cc9c50dc1))))))) (q (q (q (q (q (q (w 0x2bf640787e695f7 0x2bfe1ed84fb0b8a 0x382580c9750d51 0x18841714b038096) (w 0x1e363d6878c960b 0x2c1e42d878704d5 0x2c1a584c16d0b79 0x2c1e11a8a6104fe)) (q (w 0x1b823a1c8490e85 0x2c2e3f4880110da 0x1f6a586c2450d51 0x282426f47db9092) (w 0x1a12588c6c7161f 0x24c54646858442 0x2c564cb82689627 0x2ec05e803f011d))) (q (q (w 0x2c661a9827a962f 0x1cf258dc23704a5 0x9c0408729104e 0x20964288824963b) (w 0x2c7e3508aa509f5 0x1122590c1031415 0x21443914b238746 0x29dc5528a9a8e47)) (q (w 0x2a9607c854094ef 0x14f429f83af0891 0x2c9e2328694964b 0x2232594c34b005d) (w 0xba595c237046a 0xd543774b2d86b2 0x2cc650185d8965f 0x1a82599c3f30b05)))) (q (q (q (w 0xc6c1344837906e 0x2cde1438b35847a 0x19f259cc4670969 0x127432c85e10c5e) (w 0x6c00e830e9677 0x2cfe23a84fa967b 0x2d062ae855f003d 0x2d0e2b18561003d)) (q (w 0xb6c17083511539 0x2a2254ec2450d52 0xce43724a898b6e 0x2d1e0788584968b) (w 0x2d2642d87fb0d96 0x1ac45a5caa10a05 0xf6c5a586ac969b 0x268c00f4b4b8bca))) (q (q (w 0x2d3e29d81f501f2 0x13442a786d714b6 0x6c00c865296a3 0x2d560cd827a96a7) (w 0xb025abc321111d 0x1ed25acc23d0662 0x13455d47b590a2 0x193c00e8650809b)) (q (w 0xb6c07c89708c9f 0x215c416465185c6 0x2d6e33f86c91577 0x14025aec4b30d2d) (w 0x131c4724b5f8d36 0x2d8e094802e96c3 0xe341c380ff02ad 0x19f4415880896cb))))) (q (q (q (q (w 0x20ae5af85c49013 0x2d7e0a580dd0259 0x2d9e08d80f502ad 0x1b825b4c1d105b5) (w 0x47c0ab4b6b8cd6 0x2dbe431867e96db 0x2dc60b8816f05b5 0x2dce02080f700d9)) (q (w 0x1f9642487e509fd 0x1b525bac5170d85 0x1a7c54d4b77860a 0x1ec642087b096f3) (w 0x12507ca0f05b5 0x289c56e46fb8df6 0x2df642b87e296f7 0x2aac2814b7f8d96))) (q (q (w 0x8d403c828304da 0x20c441987fc9703 0x127456886e09063 0x1a44233869695a3) (w 0x2e1631786c89707 0xb7206cc0d90019 0x131c27d4b878d4e 0x5c3fa871e9713)) (q (w 0x25d406c82dc8e3f 0x16417f82549717 0x80c100826880b3 0x2e3617f86ca8403) (w 0x10042018393077d 0x20ae1ed882a877f 0x9a5c7c1eb03a9 0x72416d47238e46)))) (q (q (q (w 0x190c322801e9723 0x1b544fc86d69727 0x2e5609282dc93f3 0x5a5cbc0fb05b9) (w 0x1c6436386370c6a 0x19bc013872510a6 0x3d41c44719971a 0x206642c88188e4b)) (q (w 0x2a4a3bdc8490ef5 0x1b825ccc8431386 0x27c43584b9b93a2 0x1ac25cfc85b173b) (w 0x20cc40d4ba18d9e 0x20ce14189929037 0x2ab25d1c4430919 0x121434b4ba58886))) (q (q (w 0x2ea632086d4974f 0x18a24fcc9f9071d 0x7418b4bab8886 0x2ebe0838569175b) (w 0x2ec609d829506dd 0x18aa591c45d1645 0x16dc52a4bb38b66 0x2d561238b54976b)) (q (w 0x2a1250bc659142d 0xa745314a8589b2 0x136025804c94c7 0x124d6c5bb1359) (w 0x1c0400246ff8dfe 0x1638180048e03 0x5a381c71d002d 0x1c8400b471b8e36)))))) (q (q (q (q (q (w 0x1c763948026802f 0x462013c72b004d 0x1dac0f241198ea2 0x7963b681e48e43) (w 0x1162102c76f0409 0x1f3c23f44598f9a 0x1ca640385b088ff 0x1a822d8c8050b61)) (q (w 0x20d4350472b9076 0x1dae41c86a08ea3 0x1a823b6c83d0d41 0x20043f446a1907e) (w 0x1f3640087f28edf 0x1e523a3c7ad0e8d 0x1eb40f247958f5a 0x8163d6820483cb))) (q (q (w 0x1d423d6c8650fd9 0x21643c8475190ca 0x1f3e42c87ee8f23 0x1daa3f4c859106d) (w 0x214439b476b9092 0x1d8e42887628e6f 0x1cc23cbc8510f2d 0x214c3b2473190a6)) (q (w 0x1f1e42987c68ecb 0x16c23f6c853103d 0x210438a45b190a6 0x1cce42087328e2b) (w 0x1bfa39dc8410e75 0x209c3e446ff9082 0x1c0e41387028f93 0x1c0238ec8270e39)))) (q (q (q (w 0x1fd401347018fea 0x1cfe3cf873e804f 0x5a002c79f0009 0xcf44f640178f3e) (w 0x1fbe3d0836c8f3f 0xc6c143818d04d2 0x92400647f3847a 0x4ec14f83708feb)) (q (w 0x188c0f5862a9003 0x201e22283b2900b 0x207e18d828706d9 0x142c413c5f90d7d) (w 0x1544402801e906b 0xaac43f48378a56 0x17b435748399132 0x188c40286569077))) (q (q (w 0x20fe27c826c907b 0x382420c7e90b92 0x103430148498036 0x20f2428c5d50bb6) (w 0x1892429c3a3078a 0xbbc364485983ce 0x20de2a6883690cb 0x27b6279810509d9)) (q (w 0x2ede4f6856709d9 0x21c25dcc62f1219 0x244214fc29f050e 0x16d42e94bbb8bda) (w 0x2efe094808e977b 0x2225e0c3c70839 0x16e43544bc38252 0xac2bc4bc589a6))))) (q (q (q (q (w 0xa42bf45798afa 0x2ee65dc890e8afb 0x2f1e4538a251119 0x16dc5e4c5b50019) (w 0x2f3609280e09797 0x2d5a30bc6590c2d 0x223a5abc6e51466 0x2f1a5e7c3210662)) (q (w 0x169c53d4b5796ae 0x2f1e24583ee94f7 0x325e8c1290119 0x12241d94bd38b6e) (w 0x17dc2e94bd58916 0x18ac40281d297af 0x188a5ecc02d0912 0x2e4c3124bdb9726))) (q (q (w 0x6642ed4bdd83a2 0xa9400781b097bf 0xa3c152887097c3 0x2f8e03c8502854b) (w 0x2f9624d849512d5 0x74432841338266 0xc6c174836c97cf 0x2fae0e1862697d3)) (q (w 0x23125f6c23d04d1 0x2fc63728bef8642 0x10ca5f9c4c709fd 0x11345fac9470f8e) (w 0x11f42c1839f0c22 0x131c27d87e90a42 0x1f3c11b88ff11ee 0x21343ff8a19108a)))) (q (q (q (w 0x1b9419983350dc2 0xa6c35888431386 0x2fe63a5894697ef 0x1fc25fbcbf7115d) (w 0x3bc29184e10fb6 0x1c743ab813d01d2 0x13042c1858513f6 0x2ff63a9813c97f7)) (q (w 0x1bc448a8bf71221 0xf8400287ba97ef 0x1f243ab4bff88f2 0x1d5a600c13d0866) (w 0x301609e8c038e06 0x219a603c62d0da5 0x91c0d04c098fd2 0x17740c181ae9817))) (q (q (w 0x25c35d8279042a 0x2fec154838d0532 0xccc1908899118a 0x28cc038812f021e) (w 0x219c27f85850dca 0x131c3ae87e30ff2 0x1d761998b1c812f 0x1fdc4e186e51466)) (q (w 0x13fc23c83f30b06 0xc845fd4c0d89f6 0x21b43fb86e50666 0xf825fdc76f1432) (w 0x1ebc3da86f70b56 0x304623c8c0f877a 0x113c5fd84fb181a 0xe5c02e8057018e)))))))) (q (q (q (q (q (q (q (w 0x137c54685230a42 0x25c4e387cf0fd2 0x23fc48a88f7098e 0xc344aa4097846e) (w 0x23a25fdc6d30dae 0xaac35d4097812e 0xe407480ca981b 0x1bfc3a64c13821e)) (q (w 0x1bc404b88ae982b 0x15c608409797ee 0x14842c1844f07e6 0x137c54684fb0736) (w 0x28743b587cf0ffe 0x21a4433886d0fb6 0x23fc48a82370dca 0x1af25fbc8f7097e))) (q (q (w 0x2fdc4744c11855a 0x305e11b87e897ef 0x303a5fbcbf7115d 0x137c02b83f308a6) (w 0x303e1cd847509c2 0x30661de80050f65 0x160a3f9c2210fe5 0x306e3ff84fb181e)) (q (w 0x25c18c86ed17ed 0x25544e986d4812f 0x2fde5fd85630ac2 0x1b8423e89b707c1) (w 0x17e435c4c1d8666 0x308601c8526983f 0xadc09e82991635 0x1d5c29185850186)))) (q (q (q (w 0xccc370847d0e3a 0x143c6084c23822e 0x309e0648960984b 0x143c614c2ab0d79) (w 0xaa415588749857 0xa6c3584c2d8d7a 0x30c63528274985f 0x30ce19a833312d5)) (q (w 0x243437f86111841 0x23146118bf702f6 0x45c19983210e4e 0x1b94370847d0736) (w 0x270c3ff84fb09fe 0x1de43e787e91432 0x30bc4228843109a 0x3086263823711fe))) (q (q (w 0x19ac48785f51215 0x2fdc35d890d1526 0xc8444c88c50552 0x308e3728a330dc2) (w 0x127410cc2190d05 0xf5c48787270cb6 0x1aec46b85dd0bea 0x1dc15486ff106a)) (q (w 0x13ec27f889900e6 0x242c612887f1536 0x24342d385ad0b5e 0x20e435e483597ee) (w 0x21fc0d3850f04d2 0xb9c5d88b1b06da 0x20d446283210526 0x28743b58aed0e1e))))) (q (q (q (q (w 0x21ac437877b0f0e 0x30844888c2310d2 0x245447b8237098e 0xad404b891311fe) (w 0x120c25a40978af2 0x308654d889e906b 0x19ac3f488670dc1 0xcc41354c238b4e)) (q (w 0x1b0e15686c2986b 0x30de110829306d9 0x25aa61ccab117d9 0x63461c4c3b8922) (w 0x30e651983310502 0x2ec461ec70f10dd 0x12fc5734c3f8dca 0x2b4e5698ab49883))) (q (q (w 0xafa621c1070ac9 0x6ee3c987f10376 0x2134622c7ff0b05 0x28a65148842988f) (w 0x1f6c50e8c1b0ed5 0x306e25f886910da 0x312621987c50e2d 0x133c26680c71291)) (q (w 0x31360c68a7a9897 0x1eba627c2211001 0x5840ca47b58f6a 0x94a0b0c1b1035e) (w 0x314617581b182fa 0xdb2629c22106d9 0x160a62aca6d0356 0x2be43574c57892e)))) (q (q (q (w 0x316e26687e898b3 0x29644624c5d8b5a 0x31862f888d698bf 0x1b5436b856312a9) (w 0xc841508af098c7 0x133e26786fe98cb 0x319e46282ad10fd 0x1af2634cab51109)) (q (w 0x273c5334c6798ce 0x8dc62849cf80ba 0x2a92635c29b18a3 0x11ac1e5801f0746) (w 0x153c27884f50a16 0x2f32552c1f509a2 0x268c2a08c6d8082 0x2d445528103003e))) (q (q (w 0x1b5c36981f509a2 0x12245914aa58a9e 0x31be15a8aa496a3 0x14f2638c9550da9) (w 0x2d3e36b86d3169e 0x25c4898c6f11d1 0x150463684f498df 0xc344e989a308d6)) (q (w 0x31ce5ce891098db 0x2a4c4874c7590d2 0x2fdc5258c77921a 0x31d43728321118a) (w 0x31e614d891098eb 0x31d648a88e918ea 0x332201c00f0805 0x1d940de82c3006a)))))) (q (q (q (q (q (w 0x31d44894c7b8e96 0x952637c09718de 0x8dc1768c7580be 0x31fe25f876a98fb) (w 0x3206173813506dd 0x1892641c4bf09fd 0x1daa642c5bb038e 0x1bfc643c4c30b5a)) (q (w 0x1d343a78769037a 0x86c0bd8057019a 0x95416082bf042e 0xc84173836d1636) (w 0x1da63bd8c7d046e 0x307a644cc050b09 0x1ffc2c24c8b8a2e 0x19f40d58680991b))) (q (q (w 0x1c3c3b488c48357 0x21a4433879110de 0x1c3c64088c48d03 0x306c370476990de) (w 0x15545244c8f846e 0xab415488709923 0x232432d88ca9927 0x1a0628f8680992b)) (q (w 0x243c64bc65b1219 0x324452589551933 0xcd43b44c9b948e 0x231a340cc9b0d02) (w 0x1a045f847698cc2 0x255464a46819936 0x1a046474bf19416 0x19f424e88d68d03)))) (q (q (q (w 0x292c43f890f0a2e 0x22644df8c2d0bba 0x1b844358aed0c5a 0xa041498299148e) (w 0x1a0414988c51936 0x32564fd8582991f 0x137a64dc7530e46 0x27621dcc4c30772)) (q (w 0x1bfc64ec4c500ae 0x1c8c39387170772 0x1ac44f388428773 0x21144e383b8993f) (w 0x4f42c243b98d62 0x323c63c4c9b9936 0x91c3fa46818d02 0x323e3ee8a8c8feb))) (q (q (w 0x86e391821b0e2d 0x3286468831b1149 0x291a340c6811229 0x25a651cc9112aa) (w 0xba04bcc6f0d02 0xcd43ae4681868a 0x31be0b781d28ebb 0x130e26184c50df5)) (q (w 0x25e47f80971225 0x1b5c2688c6d169d 0x4f2636c54f0da6 0x7b43a9831501ce) (w 0x11dc1c4838d0e46 0x16143708583025e 0x329e42b8ad6994b 0x303c3a84ca9908a))))) (q (q (q (q (w 0x8dc25f858309f6 0x1ffc42d8a1d0fb6 0x32ae56b885510be 0x13ea50fca1f0ce5) (w 0x203c3954cad88fa 0x25c65588fe995f 0x131402b84e09957 0x32ce4f388549963)) (q (w 0x31aa65ac7490e2d 0x1d3c0664cb793ae 0x314412a8703006a 0xe427f4703846e) (w 0x5ec4b04cb98996 0x32f658d8c511977 0x6562f98195035d 0x6f22f9c66b0446))) (q (q (w 0x31cc42d4cbf8cde 0x216c56b4c7395ae 0x1c7c410863c9983 0x88c00881949987) (w 0x1dac5f284970b4e 0x18409e80370b16 0x205438a86fd18f6 0x1cd43ab875b0eea)) (q (w 0x1c740138727128e 0x8dc12a8c510ebe 0xbbc3bd8b1b02f6 0xccc1988335192a) (w 0x21544e1878f0642 0xde56b885f0ffe 0x1ffc01b80ef0b09 0x1aac28f8ad710be)))) (q (q (q (w 0x1dec177823704aa 0x20542f98c7a806f 0x2f9424b875b0eea 0x160c01389470132) (w 0x8dc1778c950b0a 0xc841998331066a 0x32fc39140998dc2 0x1c0c38b82c30ec6)) (q (w 0x270c3ff86e10132 0x2b5c42a885f0f1e 0x1d7c3558333066a 0x16458d817b18a2) (w 0xbbc11b877b04aa 0x147c66080370133 0x32ac63c803798e6 0x8ac34c4195812e))) (q (q (w 0xcc26584fe8be7 0x30b4287887e8e07 0x309443847158642 0xcc414c8715179e) (w 0x25c01b819511d2 0xf404040379956 0x217a0cac50309f6 0x250c02c4735991a)) (q (w 0x32cc56b4059971a 0x1d7e65388668eb7 0x1d6a3b1c50f0d79 0x245447f8097006e) (w 0x4f43918752806f 0x31242268587102b 0x1dac23d8611073e 0x23dc26086e10a42))))))) (q (q (q (q (q (q (w 0x31f4628825500ba 0x1dec3d689c30ffe 0x2b5c42d885510be 0xccc19a823705de) (w 0x30b63ad88e90642 0x1bec22684cd0a41 0x32542c189470dfa 0x30ac04c887a9893)) (q (w 0x26619888951982 0x161439180ef17f9 0x1ffc42a89c3192a 0x3122077cad710be) (w 0x1ffc077805900a6 0x215442f87ad1386 0x9540bd809915ae 0x8dc1778b1b18a2))) (q (q (w 0x31cc1908333066a 0x218456b4059985a 0x1d6c02c80998f02 0x16647f8037012e) (w 0x24e2c2809317e5 0x3002077cca51181 0x137c2c2858308a6 0x11ec308839f0186)) (q (w 0x13043b585210a46 0x2c6e3ed8335046e 0x1b8458d8ca5117d 0x1eb44e187ff01de) (w 0x2b5c42d885510be 0xcd418c82b50d8a 0x1ffc65240ef8666 0x2b5c42a885f1386)))) (q (q (q (w 0xc6415a86c5119a 0xa6404b8333066a 0x16413e82930536 0x1c546528bce9637) (w 0xcd418c86c5056a 0x1ffc42a89c30666 0x3bc58d8ad710be 0xa4c13e8037012e)) (q (w 0x1d6c47f80590532 0x10a42904037812e 0xde01b891480b3 0x25e174813b06dd) (w 0x1aba077c45b0969 0x10a62f3818d12be 0x3254178845512d5 0xcd436586c70b06))) (q (q (w 0x42238ac6e50666 0x8f461a495f80ce 0x27ec23e84009637 0xcd4199894697fb) (w 0x86633482189803 0x32da616c48b005d 0xea40064c358536 0x1ac44cd8c7c9893)) (q (w 0x6cc3124c738536 0x8dc1768a6e994b 0x29be0bd825685db 0x2fb2655c9550db5) (w 0x179c0c686af12ba 0x32de3c887a292bb 0x32fe07b804100d5 0x33064858a2b1219))))) (q (q (q (q (w 0x13243f4839b09f5 0x176a662c0730df6 0x11140064cc7833a 0x17c40078bfc9993) (w 0x332e092854097fb 0xffa666c125009d 0xf0c0064ccf801e 0x334e0cd800c99a3)) (q (w 0x1aa266ac0c30a45 0x33661238cd78b76 0x18c433e4cdb801a 0xcc44c94cdd8932) (w 0x33860328bca99bf 0x2ec262ac2e718a9 0x33961908ce385ce 0x43c09e849b1805))) (q (q (w 0x1aa2601c5850b06 0x14ea673c4d90492 0x121c2244ccb9996 0xe8420383ca99d3) (w 0x33b65e6854099d7 0x2312677c4d50019 0xc843724cf199ca 0x30de1738c3699e7)) (q (w 0x314437e4cf58642 0x1fda67bc29905da 0xe6c1f04cf98f5a 0x209e28b882699f7) (w 0x242a67ec4bf09f5 0x235a67fc90f0cc2 0x28643de4d01956a 0x2b5c56285829a07)))) (q (q (q (w 0x341e26484fa9a0b 0x297a684c94304a9 0x215c3c24d0b8532 0x2bbe25f8aee9a1b) (w 0x13c2687c77b04a9 0x6ba688c4d10a9e 0xf540ca41fd83fa 0x341a689c7370dee)) (q (w 0x1ffc2c34d1587aa 0x345e39a8ad68b0f 0xe8c68cc45d0795 0x16ac0c385c69a37) (w 0xd1e1a386809a3b 0x88c0ef82f10d91 0x1c9c3b8875902c2 0x2b1436346818e46))) (q (q (w 0x1f6c5898c828ee3 0x18ec3644b13943a 0x1c5a690c2f11a3f 0x348e3fd8b4918ae) (w 0x1b1a692c2f30d95 0x349438b8d278c72 0x1a6c27d4d219a42 0xa6c41d4d258b8a)) (q (w 0x232a694c92f1256 0x3156387892918aa 0x2332629c2e718a5 0x6b2695c29b0526) (w 0x13e40bd87e902ce 0x126404f8401198a 0x3c1768cf70282 0x1de42f6829b046e)))))) (q (q (q (q (q (w 0x50630185d2813f 0x6b62d9819507a6 0xcd438e873d124a 0x1d5c04f891d0666) (w 0x1984333871d128e 0x1b8454983350666 0xd942c086e51466 0x2114470892b125e)) (q (w 0x286442587c10e16 0x21343a288431386 0x10f425b44f99a52 0x23742f88c6499ef) (w 0x27a694c9291196 0x199c600871d0eae 0x1b9437083350666 0x1f0450c89c30e8a))) (q (q (w 0x210c42688bd0e16 0x20ec63288451096 0x30f4372409f8bda 0x6b23abc32118a6) (w 0x2324463871d0e7a 0xcd419986610cce 0x1b9451986e11526 0x27c4218a191386)) (q (w 0x34a43ab88cd1076 0x243204fcd2b0b02 0xe6c60e41ad97ee 0xcd425f87e909f6) (w 0x19840d688e90dca 0x28644e186e11526 0xa6c41d88451086 0x79238ec3f1046e)))) (q (q (q (w 0x5f410e81b50c66 0x5c3ea41b585d6 0x1c7448841e5893e 0x1fa210ec90f1226) (w 0x114c619471d8b4e 0x4638980108e7b 0x2d02389c5590dad 0x2fec6388c1d8616)) (q (w 0x21bc3bd8c549867 0xc8463286e510d2 0x231261ecd2b1196 0x30f66958c3d0eae) (w 0x30f449487571199 0x330210ec21d1a56 0x23a425f84fb07a6 0x1b843308a931432))) (q (q (w 0xa6c41d88431386 0x270c54981ad0c06 0x6b614d883b1086 0x244261ec3bb07f9) (w 0xa9c1c441ad835a 0x6b427c4c5382a6 0x27c10e8037121e 0x30ca04fc037043a)) (q (w 0x127a0d6cbfb0abe 0x141c35e421d8fa2 0x2a4c330891689f3 0x30e444c4bfb8dc2) (w 0x144460f89bd1216 0x30e6549890c9867 0xa04135807918cd 0xd9411b88990662))))) (q (q (q (q (w 0x16bc37f4c55937a 0x12fc641876b00e6 0xbb438d8c87143a 0x21fc4748cdd0532) (w 0x243432d81b511ae 0x2bb462a85150a0e 0x21ac437877b0f0e 0x29340d68c3910d2)) (q (w 0x243c48982371866 0x1d5a04fc09f006e 0x243c46281b58526 0xea424383e88eaf) (w 0xe5c0398cba9867 0x95c1768c510776 0x1dec3b584e3013a 0xa6411b87db0e86))) (q (q (w 0x315600784bf00ba 0x13c204fc09f0ead 0xc3a3abc4d10a8a 0x9f435e4c6783ea) (w 0x1ae420884b69a53 0x168c2ce848508c6 0x297a695c55909ee 0x54c2ce4a5f852a)) (q (w 0x34be386876c9a5b 0x28a23cac79510c1 0x1eb42904d31897e 0x16c269ac8551a67) (w 0x1f6c3b584e5072e 0x9640bd8ad710b6 0x96660082ef046e 0x30ba1cbcca91075)))) (q (q (q (w 0xe5c48844e59952 0xe5e04f890f18f2 0x15c42d875d0fc9 0x1984333825915ae) (w 0x12fc19886e11526 0x312c02c42598132 0xd437e8c7b0df6 0x1d940de82c301d6)) (q (w 0x2a4c0bd8667128e 0x26cc12a8c510dc2 0x1dec3c787ad1386 0x8dc56b885b10aa) (w 0x34a4199833505de 0x1a0202cc75b121e 0xc842e0847d07ea 0x13ec27183350666))) (q (q (w 0x1c343728a330dc2 0x216c434870b1432 0x1df43bb877f0ea2 0x17425f8c55001e) (w 0x23bc46e82991a16 0xfd61778237110a 0x9622d8c7470fd5 0x1dec4e188e91a16)) (q (w 0xbbc56b885b10aa 0x14441fa875b046e 0x16602c85150a0e 0x224a12cc0571979) (w 0x22521fac8bf137a 0xe5a340c8c1137a 0x16604f803700b2 0x27e33383d715c9))))))))) (q (q (q (q (q (q (q (q (w 0x29ac1cbc99b04a9 0x11f4600475b80ba 0x131c27f84fb198a 0x1d9611586948ebb) (w 0xc8402c8c5f1225 0x1304291477d91d2 0x1b5c2a488f70fcb 0x30bc15b88450f9e)) (q (w 0x20ee115838a856f 0x244a4cdca0b0da9 0x314c43f42b7856e 0x1d6c535c8c51132) (w 0xcc418c8237056e 0x168a15bc29b0642 0x274c0a98b410962 0xc84462887f0616))) (q (q (w 0x8dc14d82e50eb6 0x2f4259801495cb 0xc5408381030b46 0x54c153838d03da) (w 0x2b9445188cf1112 0xa6c15b82e50eb6 0xcc418c8237056a 0xdc3be89110642)) (q (w 0x8ac5a042b780b2 0x1b5c18ac5950716 0x1df619088c50632 0x10041ff89fb0e79) (w 0x58611181608e7b 0x1c9c01387590eea 0x3c39e83db07ae 0xcd428288e10be2)))) (q (q (q (w 0x88e19083330662 0x1b82199c77d1225 0x31b443f88f70eba 0xad446288e90a12) (w 0x210c4e18a190642 0x21143bc825302f6 0xb9414d8237185e 0x235c68987168e7b)) (q (w 0x21fc4e985130896 0x31cc02e8057118a 0x94c12a817b0e7a 0x211442187791432) (w 0x8dc14d8c2f186a 0xb941908331066a 0xbb4111473d9222 0x30d414d85091112))) (q (q (w 0x1f0438588450ef2 0x30bc42189c31096 0x2cc0388c828447 0x144c0a982a7002a) (w 0x88c479875b1112 0x1de450c825500a2 0xa6c61788451086 0x1cf445188cf125e)) (q (w 0xdc15b833305ca 0xcc402c8679046e 0x1c4c1fa42238642 0x131c61188ea856f) (w 0x6b447285f511da 0x224c45f8a4b137e 0x308a15bc2b70a0e 0x6b4340889d0982))))) (q (q (q (q (w 0x8dc4de889b1496 0x231450083210662 0xaa444c42ed8642 0x282c0a883890667) (w 0xfd418a86dc87eb 0xadc17688c50632 0xade1908331046e 0xc2c5a08a0b0da5)) (q (w 0xc8415b88c5061a 0xbb628389bc856f 0xdc11182b71225 0x1abc488422380b2) (w 0x7c6168bc0856f 0x88c2728910862b 0xfd62d389688447 0x139613581ff04d9))) (q (q (w 0xbbc12a89cd09c1 0x1b7611c87e88d03 0x1cf607f81031a55 0xe043aec11f02a9) (w 0x7c23385990b46 0x1b4c36b81f50e7a 0x1a74129473d8ab2 0x8842f686828eeb)) (q (w 0x239608d859a8efb 0x25a633e89c10d5d 0xb8a4e6c2e90fe5 0x1e12572c2dd03d2) (w 0x7ac17049899312 0x30b625985a29783 0x108a1f7c3a107dd 0x1f742714c358966)))) (q (q (q (w 0x1502625c4bf00ba 0x13045334c5381ae 0xc24235801e98ab 0x153c36b86d3060e) (w 0x11ac3694c5f954a 0x1a82639cb43003e 0xc246394c798f1a 0xf7c4a44c73860e)) (q (w 0x17ec2124c7b87ba 0x172450984009953 0x284e1ed85e9001e 0x140465ecafd0b91) (w 0x6c00c8654998b 0x9b403e86fe9a27 0x562694c18d0b52 0x12242a04d2b823e))) (q (q (w 0x46c695853c9a6f 0x299a69cc6a702b2 0x34f654d8d3b931e 0x1d4442a4d3f897e) (w 0x350e3b88ab49a83 0x176c6a2c5f907d1 0x1f642c24d478baa 0x12fc5698a649a93)) (q (w 0x35365e3841c9a97 0x207a6a7c3db1585 0x28645324d518442 0x2726a9c4bf0eee) (w 0x15c437645b18b62 0x4ac09282de9aab 0x356619382689aaf 0x1ac46adc9dd14c1)))))) (q (q (q (q (q (w 0x357e0e786249abb 0x80619b82010dc5 0x1bc26b0c2ef1741 0x3cc5464d638ada) (w 0x359e2298a969acb 0x1b923adc29d0eb5 0xc7c6404335866a 0x19642d387069903)) (q (w 0x35a618282da8e0f 0x1bc26b5c7511085 0x1fc27f4d6d8ae6 0x26be15689ae9adf) (w 0x9b2570cae11535 0x134427a4d718f1a 0xce403a826a9ae7 0x347e17e8d1e80eb))) (q (q (w 0x176a6bac2e50d95 0x67c2ea4d77833e 0x35ee68486c89af3 0x34f26bec5fb0d81) (w 0x1f745344d3d8982 0x1d141fb47dd80ba 0x9543bb877f1432 0xfde25f805d1896)) (q (w 0x2992625c85b14c1 0xf5c27d4aa19542 0x1ac44f7836e9aff 0x27be17b8c7486df) (w 0x9aa63ac17d1975 0x8d413f832500fe 0x32ee0ea82e0864b 0x29826c0c2f906d9)))) (q (q (q (w 0x69c6c04d839966 0x1c3c12982691b0b 0x21a4437877b0f0e 0xbe4193823504fe) (w 0x73c1aa82e29b0f 0x362e10686249b13 0x1e8c6c6c85714c1 0x36460e782e29b1f)) (q (w 0xdb20edc1db12c1 0x77617a825303ba 0x1a0a0d8c2f50361 0x138217ac221093a) (w 0xedc4b04d938982 0x90426287e89b2b 0x7fc0fd836c898b 0x7fe1a486ee83f7))) (q (q (w 0x2d6a6cbc8570f45 0x6826ccc22105f2 0x4443724d9b8422 0x36762ba86f48223) (w 0x26a6cfc3530ddd 0x12ac3474da18276 0x369610a86929b47 0x6826d3c66b0dc5)) (q (w 0x4840444d8b9b16 0x357e2d98d5e9b53 0x35f204cc0991365 0x28c427149b38a22) (w 0x36ae2888c1e9463 0x17ec6d6c5110d71 0x26e03c809a9b5f 0x36c625985f7083d))))) (q (q (q (q (w 0x176a6d9c32b0dd1 0x3f41c54db58b66 0x36e62ac86d29b6f 0x111a6ddc0f901c1) (w 0x35ac3564dbd88ba 0x3706286806a9b7f 0xb7a6e1c46b0795 0x341a6e2c10701f6)) (q (w 0x10541e44d078726 0x1bc45e1827a8793 0x3726081806a9b8f 0x160a6e5c1390b09) (w 0x9fc134449b8936 0x1245e14dcd846a 0x10cc3e4874e9b9f 0x372c3ec8a8c8e9f))) (q (q (w 0x34dc52d47c980be 0x8fc37f4d3789a2 0xf8c66944c5898a 0x1bba669c5d50ba6) (w 0xd343784dd18696 0x1244078896a9ba7 0x3c662b85830b0a 0xbf419d87970e2d)) (q (w 0x8ac1c3479785de 0xe240a2801e9bab 0x14142cc4dd59baa 0x13044a04dd78966) (w 0x1b4c1848a0a9bb3 0xc1c36a4ddb8dae 0x376c2af8b411416 0x133626684ce8abf)))) (q (q (q (w 0x133e2368107003d 0x107a649ca691925 0x28646924ddd8026 0x11f41f04d259362) (w 0x18a26efc6e109f6 0x32dc15f4de183a2 0x207e18d823d103e 0x366e13b8d9b04e9)) (q (w 0x20fa68cc93f1a31 0xfbc212483f8d3e 0x8e453743ef8846 0x12402386a8884b) (w 0x378e5b8819e94df 0x131c604cc090dc9 0x1fa43c289929bcb 0x37a61d38dc29bcf))) (q (q (w 0x15026f5c3a70795 0xe9c1e74ded81be 0x37c625f8afe9bdf 0x952588c62f1621) (w 0x19428e4df385f2 0x2a8655086ac9beb 0x285a6fbc0df05c1 0x77c1b6495992b2)) (q (w 0x37e61108370942f 0x14ea6fdc5eb0d59 0xc9c4c94dfd888a 0x380617486c89bff) (w 0x27aa4cac4d91329 0x1b8a4f5ca191386 0x1aa2701c669066e 0x5bc1714e0589ae))))))) (q (q (q (q (q (q (w 0x18b43114e0786c2 0x382629086c7084e 0x9e613a8c0b04f1 0x137a605c2ab0d7d) (w 0x12fc5754e0b8776 0x383e08b84fe9c1b 0x21a45124e118dca 0x19043694e13943a)) (q (w 0x21a450e8c829c2b 0x38660c081789c2f 0x77e0ef81e306e1 0x13ec1b8cb7d0d8d) (w 0x2b3c3714e1b897e 0x387e004806a9c3b 0xf2a419c2351065 0x388627b84f109a6))) (q (q (w 0x9b2711c00b07d1 0xd0c3774e25846a 0x1c8c1ef8be29c4f 0x38ae0e886249c53) (w 0x204a716c50d09e1 0x20fc54d48139ae2 0x38c60b8819e9c5f 0x3542719c3271b99)) (q (w 0xbbc6bd4e3585d2 0x38e600480e09c6f 0x2b063c68ac10ddd 0x2d271dc00700d5) (w 0x9fc55f4e3d8d6e 0xcc45f64abf85f2 0x390618286d69c7f 0x36a2721c065009d)))) (q (q (q (w 0x28fc0174da9808a 0x31be1068c6e947f 0x2f7a6f0c5bb1bc1 0x17846a74bdf8b6e) (w 0x2a0e2d38a829a9f 0x2ffa5f0c5f117c1 0xa4c0d84bff8732 0x214e1d388528363)) (q (w 0x1a024acc5e512b1 0x1b7c02c4681846e 0x1e5e17f879680b3 0x1482262c69d0989) (w 0xa246ff4e458982 0x1a0626086809bff 0x1e5a383c5e30e0d 0x1a6c607479785f2))) (q (q (w 0x2cb61ad8b2c981f 0x391e31686231771 0x10842118463079d 0x26264c489928843) (w 0x12fc03c828315c1 0xd643774ae1846a 0xf743c68ade9c93 0x12fc58f86a107be)) (q (w 0xb8c0b781a09c97 0x393e08183169c9b 0x368602e82951b41 0x352609d8d4914cd) (w 0x15a2561ccaf1585 0x150c29d80fb08d2 0x116c25c4e518626 0x72c16d445b8902))))) (q (q (q (q (w 0xa2418d80969ca7 0x395602280e0812f 0xd7272bc0190ad1 0x35043634e59824e) (w 0x397622f84489cb7 0x32a421183a1149d 0x35f42cc82ad0026 0x32a62fd84b30a22)) (q (w 0x110c72fc44507d1 0x398e15482729cc3 0x1484101847b1051 0x270c3d686e50dc2) (w 0x39965138cf29053 0x1baa733c56b005d 0x1752734c7e910ce 0x79c1164e6b833a))) (q (q (w 0x39be24080ee9cdb 0x123c31687710b05 0xba3b8c6970d22 0x49c0274e718332) (w 0x39d6115838e9ce7 0x1d8273bc34d1651 0x168273cc84510ae 0x82c3494e7b82a6)) (q (w 0x39560908e549cfb 0x3273fc0090111 0x11040ea4e818496 0xea42234e838016) (w 0x4a46664e85890e 0x140a666c6a50d46 0x2bf61ed8d4f15fa 0x3a1e0c685e90b91)))) (q (q (q (w 0x21ac744c6610dc1 0x83c0e94e8b901e 0xa2c56f4e8d8b76 0x3a343134e8f8636) (w 0x15342a04e8d8c46 0x155c2ad801e9d23 0xf6424884009d27 0x2e560958b9487b3)) (q (w 0x14fa33ecabb0cf9 0xb2c00f897d087a 0x189255dc309060e 0x39e451c4e9592aa) (w 0x106c28b80129d2f 0x380220fc5f9083e 0x119425b4e999b2e 0x240274dc59d0b42))) (q (q (w 0x232a74ec897031a 0x13d274fc92d064e 0x3a86351846b08da 0x1bec37e82390361) (w 0x3a962bb802e9d47 0x8dc14b8d6b1279 0x15442a6801e9d4f 0x3aae32086269d53)) (q (w 0x28f42e983e51405 0x17dc1f285d89d5b 0x3ac606b801e9d5f 0x3ace16d82dd0392) (w 0x35ae25f8d6b0d61 0x38b275ac5e71215 0x71416d4eb780ca 0x7c09183071d73)))))) (q (q (q (q (q (w 0x78c50b4ebb81c6 0x3af61ed8b1e942f 0x176a75fc33d04e5 0xc1c5a14ec18916) (w 0x7d423086569d87 0x1a8c4d6862512f6 0xc0c180801e9d8b 0x4ac2b88b289d8f)) (q (w 0xba764c6ed0dde 0xd346b641cd839a 0x19ac57a8a7a9adb 0x3b2e2fc86ba94f7) (w 0x219a766c3590de9 0x27d2767c6e31b1a 0x1d742cc4ed18a16 0xa44447475d8b46))) (q (q (w 0xa2c43842a38546 0x2e42151c2a310ea 0xaac0094b91860e 0xdb44fe82529da7) (w 0x3b564028c6e93fb 0x1e1c3b585a915bd 0x3b6643486e49daf 0x170e19385c31d9d)) (q (w 0x25b629d80d712d9 0x14f2767c4d114b6 0xd34377496d92da 0x30f66b38c3c9db7) (w 0x189c311817703a5 0x8bc32081d49dbb 0x371416e82070496 0x11b40f7801f01f6)))) (q (q (q (w 0x9342a480e29dbf 0xb7c16d8b670236 0x404156801f03d6 0x11b476f838b070e) (w 0x3b8625f8b1e9dbf 0x2e2771c3530de9 0x9ca05cc0150a32 0x13c2772c19d06b2)) (q (w 0xfa2773c5091d26 0x215c3634ee98906 0xe461c884329dd7 0x188a5adc22116b5) (w 0x7bc1164eed888a 0x1a52777c6970d1e 0x2db41c54ef18416 0xcf416e4b6d8456))) (q (q (w 0xd3c1a8802e9de7 0x229c34088ce9deb 0x2942764ef780ba 0x27b403540a589ea) (w 0xd6c0174ef989e6 0x3bf63a480ca9df7 0x21943cac7950581 0x7a40ea4eff85de)) (q (w 0x49412282e3172a 0x3c0e04182b29e03 0x309a782c211033d 0x12cc5204c278186) (w 0x1444eb82549483 0x2c8c2a049d789ea 0x38ba783c4d11a6e 0x55a717c7e30f0a))))) (q (q (q (q (w 0x3741c3838b054e 0x15542a4879f067a 0xe320abc97d0616 0x169c5614f09868a) (w 0x118c23485a29587 0x62c33685c69e17 0xcb419789468cdb 0x37f626b8dfc865b)) (q (w 0x23a786c24d05c5 0xb8a787c121008a 0x2f6a788c1270242 0x375a789c01f087a) (w 0xc2400f4f158a8a 0x118c203848c9e2f 0x14ec26883cf079a 0x3c6e5dc8eea9e33))) (q (q (w 0x2432214c2350851 0x244c48788e91622 0x3c7e2ba86ec9e3b 0x270c790c6e51229) (w 0x196c5684f238fae 0x3c9e2db86a89e4b 0x2444794ca370dc9 0x1774796c9151e57)) (q (w 0x3c7c798c3191e5f 0x248c58888f09e67 0x3cde54b88f49e6b 0x3cda79acf351251) (w 0x243c4338f2317f6 0x226278dc3191e36 0x2034486890b189a 0x244a791c6e510d2)))) (q (q (q (w 0x150416586db1e36 0x169c4854f379bc2 0x29ec4854f39921a 0x3cee48a8a7b921a) (w 0x60416481790306 0x1a8c78d89130db6 0x746f085f91e6e 0x17741e78313079a)) (q (w 0x3c7c125800b076a 0x6940bc4f1b9e66 0x24641ed88dc834b 0x24747458d4e9e67) (w 0x1aa79bc933124a 0xde41be833d162e 0xb401581f70462 0x105c2788a95952a))) (q (q (w 0x10d41e5801f082a 0xb5c00580070a76 0x134469b82cb01ae 0x235a79ec24b1e36) (w 0x2034486890b1a9e 0x243c48a8bfb10d2 0x238479b892a97f7 0x13c454a801e9e6f)) (q (w 0x2fec20a8417078e 0x1c79e84891bc2 0xb2c06b82d71e3e 0x3c6c2688f271a6e) (w 0x8b434a4a958496 0x3cf635689109e37 0x3cb279fc86913e2 0x15d478c4f418632)))))))) (q (q (q (q (q (q (q (w 0x3cfe79f86e29e33 0x17741898f191e81 0x2bac47a4f418016 0xa6c35a4f439262) (w 0x3d042fd83cc9e8b 0x32fa7a0ca950016 0x56427882b1162e 0x105c2cc83530686)) (q (w 0x10d424083cb082a 0xac00585751e32 0x3d1e69b80d709a2 0x3d26486866b1215) (w 0x3d243714f3f9e7e 0x3cfe79f89149e97 0xc642ee8f471e59 0xf6c5414f419e82))) (q (q (w 0x3d1e486890b11ae 0x3d3e4348f4d901a 0x3d4e48a8f518dca 0x17d42fd83190bba) (w 0xf2c22e8f191bc2 0x2a540058f410bf6 0x12f47958f42952b 0xed42ee8f190a82)) (q (w 0x14fa78cc3130632 0x38478c4f2b8aea 0x1c00583cf0036 0xd7c4de8a950056) (w 0x10540708f2b06c6 0xf3c18983cd0036 0xb4015800b000e 0x12fc4554f19952a)))) (q (q (q (w 0x23b42d388ea9e57 0x3d0e25f88ee9e83 0x1aa2518ca310d59 0x13c27aac5db02e2) (w 0x3d4445d4f57882a 0x38469b4f51806e 0x2c00383cb0036 0x3d660158a951e32)) (q (w 0x22ba07bc0f701c1 0x3dc2784f5b806e 0xac26880071a6e 0x2a5478c8f59082a) (w 0x4ac091853e952b 0x3d6600583cc9e33 0x1a5425e86d31e39 0x384017820b0a82))) (q (q (w 0x177479f4f1d800e 0x188c78e4f5d8632 0xf3c1898f190036 0x3d64208800b076a) (w 0x83c3124f1d952a 0x6c676853a9eb3 0x3c7435183cf0626 0x245278ec00b000e)) (q (w 0xd3c5ef8f5f9e46 0x3747b0c02f06aa 0x378418c85dd0a7e 0x3d9615186ae9ec7) (w 0x101c7b1812b1ec1 0x177418983cd1bc2 0x3c7454a800b0632 0x3d861ab802e9e3b))))) (q (q (q (q (w 0x8447b1c1cb02f1 0x3d5c1e54f678496 0x38407b801b1ed3 0x134400580071e0e) (w 0x3d627b5c0291e3a 0x3dae7b58f6d8b76 0x1b247b7c2ef115d 0x244c7b9cbb91ee3)) (q (w 0x3dd6372886710ae 0x7a7bbcbb91225 0x8844624f7982a2 0x4ac0918a5a9ef7) (w 0x2bf603c8afc9efb 0x3c747be8f6b005d 0x92c7934f6b952a 0x3e0617c8ba09eff))) (q (q (w 0x1b247c1c2f91189 0x3e1e43388571f0b 0x2ee448a8f898dca 0x17747af4f8b9226) (w 0xd3c18c8f271f1b 0xbc1aa84d10496 0x3dac54a8f1d1efa 0x3c747be802f1eda)) (q (w 0xe841e64a95952a 0x118c34a4f1d880e 0x104423183d09ed7 0xf4400488489edb) (w 0x2ee43644849879a 0x244c5dc86c69f1f 0x1b944338f9190ae 0x3db434a4f93922a)))) (q (q (q (w 0x12fc79a4f958416 0x2112478c8f1125e 0x23c479ac6ad1f22 0x23a27cbc3b50bba) (w 0x9f444c890b1c96 0x3e6635486bd0466 0x1347cc83a70019 0xd647cb85f91e72)) (q (w 0x212420a89810632 0xe9c3544f978052 0xc647c54f9b801a 0xc4c4c085411f2e) (w 0x3de02080f69f3b 0xd1479885f91ebd 0x17747ca8f971f3a 0x26042a088490632))) (q (q (w 0x1b4c0148313152a 0xdde1bb85a29093 0x14ea770c3db1dc1 0xbc7cac5751302) (w 0x15ac7ad4f978626 0x3e5c01789810a76 0x2a5442483131e32 0x21a44f882b69093)) (q (w 0x233215bc9150dca 0x3e5e49c88a104fe 0x150406f82d51f35 0x3e761898a951302) (w 0x6341fa48499092 0x3e7e06f800c87eb 0x7da7d0c9810a82 0xe8c7b44fa382fe)))))) (q (q (q (q (q (w 0x3dc268853b08ba 0x3da64248f070246 0x3e9620884630969 0x22bc4898bb91dfd) (w 0x21fa77fc0bf1656 0x2264486890b15fa 0x3bfa57ec90f11ae 0xc6410583590d2a)) (q (w 0x15d42b68fa5005e 0x212478381231ed2 0x203c7a389149dff 0x3da648886ad1096) (w 0x14ea7d3c3a107d1 0x2124268802d1646 0x3eae2c686949f53 0x3eac78380f70ead))) (q (q (w 0x82c7d4802d0afe 0x21247be8eff06be 0x3eb62038fa69f57 0x3bfc18c8fab1f15) (w 0x3eae68d853a9f17 0x3d42797c9bd1e5d 0x3cbc20a8f2d0bea 0x3e2c77f83190bba)) (q (w 0x3d4614288989e5f 0x3ea27d7c03f0019 0x3cbc1b1802d0afe 0x3cbe77f88491efa) (w 0x3eaa7d4c4ab005d 0x212479784d11bae 0x21247be83451cce 0x176a797cf2f1f16)))) (q (q (q (w 0x118c6f58f531f5a 0x84410586950822 0x17747978363005a 0x3bfc4248f7d0632) (w 0x3cbc7ba89149e5f 0x3bfe36983191dfe 0x3e6a797c3a30019 0x3c1c06f82d509a2)) (q (w 0x21264248eff152a 0x1d6a77fc02d06b9 0xb9c1604f5385ce 0x353c4654f75846e) (w 0x21ca7c5c8bd118e 0x7a7d5cf2b1536 0x3ec6033831103ee 0x3ece45b82370581))) (q (q (w 0x3ed645886611169 0x24c645b80591261 0x24727dbc4bb0919 0x3ee649288a3189a) (w 0x12246f6c4d91bd9 0x3cbc29d4fbb805e 0x2abc6d34fbd932a 0x3efe5f58e8c955f)) (q (w 0x37bc7e0c01d1d19 0xbc4c0853b17b2 0x3f0e1898f191f7e 0x22bc4898e791189) (w 0x3f164888e798d5a 0xd2c369817f1f61 0x1d727d8c20b041e 0x15fc0bf81f706ee))))) (q (q (q (q (w 0x19c52d801f1f62 0x104475b84f101ee 0x346421e800d082a 0x83c1058fbf127e) (w 0x3f0c7be84d1005a 0x3d5a1bbca951092 0x14ec29e8d1b01ee 0x3f041e54fb189a2)) (q (w 0x37ac3114d199a32 0x346c2a080e10036 0x3f0c7be84d119a2 0x34627e0ca951092) (w 0xbc69b80f71eae 0x3df42688fc10012 0xddc54a88491f86 0x34665ec802e86ef))) (q (q (w 0x48c00684d90a79 0x3f0649f800c9eaf 0x189c35182d70a81 0x3e741bb4fc38c46) (w 0x37f44ca800c9f3b 0xddc4248a951f8f 0x19c3ae857e9f93 0x10542088eb709e2)) (q (w 0xd547e08fc31a36 0x212454a802d067e 0x3e747be84d106ee 0x346c7e14fc19f92) (w 0x3eec4248a9519a2 0x3df41bb8fc91f82 0x48c07043779f3a 0x1b1c489484981f6)))) (q (q (q (w 0x33464228857152b 0x3e647bb88f11eca 0x40479c8695016a 0x82c1a5808f020a) (w 0xbc59685690bb6 0x4ac2ba856d1406 0x135c18c85dd0a86 0x2452478c0091092)) (q (w 0x1b1c42a89c31e96 0x24ba7b2cf771e97 0x1af27bec8f31c1a 0x150a7ccc5a106f6) (w 0xc4c0048f9d9092 0x244a7e0ca4f09ae 0x3cb42fd85f91eca 0xc641da85dd11e2))) (q (q (w 0x293c7b68f1d0626 0xf4420b84151bde 0x2442478c37708d2 0x2bda706c8e91c1a) (w 0x2c0048575165a 0x3cb67988b2d89ae 0xb41af89bd06c5 0x4ac5968f2d0afe)) (q (w 0x212447885490a86 0xf4400484d7082a 0x11a41898a4f1bde 0x2c8c2a1435f86ee) (w 0x24421b1c02b0246 0x176c79c48499e6a 0x1a5442448f18b4a 0x15d4095802f0416))))))) (q (q (q (q (q (q (w 0x3cb605a82ae965b 0x11c7964f35811e 0x243a796c6a91e6a 0x22bc44c88c51c6a) (w 0x24aa79acf910f46 0x228c467891d0fe6 0xb9479a8f659172 0x3cb42de816d03ee)) (q (w 0x5b61e584170bf2 0x2400583a715ed 0xd2c34a815902da 0x1af4107820b06b2) (w 0x15d47d28b2d005e 0x11a42ee86ed0256 0x13ac2a8854509a2 0xd7c2a78ea909ce))) (q (q (w 0x3d2c79b416d86ee 0x2cb6027800c95ef 0xd7c796c5451eb5 0x176a0b6c16d06ee) (w 0xd7e67585f71bd6 0x231279acfbf005d 0x24ba79bc8af0ec2 0x22e4451891d12ba)) (q (w 0xa6c14f88cc92bb 0x3d961738f64853f 0x71c01785bb1755 0x215c56b88ae9757) (w 0x1bb47ad4fc3908a 0xddc7e085451f93 0x37bc0058d189f83 0x262a68cc469149e)))) (q (q (q (w 0x34642a28f5b0256 0x3f042958fbf0256 0x16820b6c16d06ee 0x353c495437b86f6) (w 0x249649288e1123a 0x3466455805911e9 0x22ea7dfc54b003d 0x11147ce4fc1806e)) (q (w 0x22da7cec4d70012 0x14ac3114fcb95ae 0xf2627383c89f9b 0xb1e16982c703ed) (w 0xdda7e7c1c90c49 0x10a44854fd1949e 0x1e458344299132 0x10a445088cd110e))) (q (q (w 0x244c15880bd053e 0x15d45d1429f8bee 0xa7c4248429805e 0xd0c1aa83190bba) (w 0x105c208835306ae 0xf242348ceb0796 0xd5c0ac854f09d6 0x15140b683430aa2)) (q (w 0x189a14fc3771fa2 0x3cfc0e4802f0886 0x2cb21e4c31906a2 0x5fa20bc6a50b76) (w 0x105c7e74ba38496 0x49c06e812b06c6 0x177477883c906c2 0x3aa427584d102da))))) (q (q (q (q (w 0x17dc208829f1fa2 0xf261bb84690796 0x3d7c0e48bab1f45 0xd0419e83010456) (w 0xf2c2fb83c9067e 0x5b423483190bba 0xddc7e8829f1d52 0xb47d28ef0853f)) (q (w 0x21242d98b008793 0xa7c26885dd0bfa 0xddc0b68fd10a9e 0xd8e0958362853f) (w 0x12325d5cf4b1225 0xd5c7e8c02f0aea 0x3db47988fd386aa 0x5b414f83a30742))) (q (q (w 0x3f560e486289e63 0x1bb27ebca611189 0x3f4c0178fd9890a 0xf241b04fd386aa) (w 0xcfc0cf835e8793 0x2c2348b0d0792 0x135c1b18fd3074e 0xa7c1d183a10a8a)) (q (w 0xd7e1bb8f3102da 0x135c1b18fd31eb9 0xd7c0b683a30742 0xb54354435f853e) (w 0x3f541af43c98a86 0x5b41bb8f311d52 0xd7e14f83a70746 0x3f427aec3551315)))) (q (q (q (w 0x17747064fd186aa 0x3e4a7edc3b51fa7 0x153c1e184bb1fa2 0xc641af8f310a8a) (w 0xe841d1837708d2 0xa7c26b893f06c6 0x91465d429f82da 0x82c0fb435f869e)) (q (w 0x17ec1e54cbb841e 0x15d416585429e63 0x16f40e2899d03ee 0x1aa27c9c2c70d52) (w 0x8c47c98ba31612 0x2eaa584c3550686 0x242a5d5cf770632 0x206c486890f0c2e))) (q (q (w 0x1b1c7c9cf3910ba 0x2eac5848913084e 0x153c75485f91eee 0x5b41e783cb09a2) (w 0xddc234829f1e62 0xd541ab84289613 0x2eae56786e48853 0xb841728913122a)) (q (w 0x3f3c35286270a66 0x3aa420881c90852 0x33ac1e783cb0a9e 0xddc234816d0632) (w 0x3d741e444299612 0xd7c7af43c989ae 0xc6400f80d7020e 0x32ec5d186a89613)))))) (q (q (q (q (q (w 0x2c345bb830706c2 0x3e444058fb89ebf 0x3d2e48a8f771e96 0x3d2a7dcc56b0919) (w 0x2c2418c8b0d1ebe 0x177400584d70792 0x11a41e885fb0bf2 0xe9c1d1829f06ee)) (q (w 0x10a449f84d706c6 0x3d74376429f82da 0x1aa45d182c69613 0xb1c7cd4f4b8416) (w 0xd84115800b0012 0x24fc1b18b091e96 0x10a426b83a7161a 0xddc14f8ea902da))) (q (q (w 0xb1e214800b02fe 0x8442ed83191f19 0x2c346bb4b09961a 0x3ddc1e48b0915ee) (w 0xa7c2a783c3058e 0xe8c00583770632 0x135c1b183a70742 0x5b60b68429127e)) (q (w 0xa7e48c866b1241 0xa7c330865b122d 0xb1e18d88c4853f 0x1bba1b1c8af1132) (w 0xac591437782da 0x25721e4c53b1f62 0x228c467828f0636 0x293a214c8b9125e)))) (q (q (q (w 0x8a434a495d8a8a 0x2c262a78a4e95ef 0x3d2e45983211191 0x1ab4425880f1e8d) (w 0xf2c234853a9ebf 0x2fbc4574f8d9a36 0x22641778b5897df 0x10442cc4f9b8f22)) (q (w 0x3e347ad895d082a 0xcc44574fcf86ee 0x3f7615b8fd19132 0x270c7efcf490dc1) (w 0x1b927f0c6ad1086 0x3f8e42189c31fa2 0x270c7f2cbef0dc9 0x3fa63568fe79086))) (q (q (w 0x9ea7f5c3771eb5 0x2c0c0178fed833a 0x15bc30085411caa 0x3f727f7c56b1646) (w 0x1ab27eec9110536 0x3fbc48a89111fc6 0x5b42ee83cb0036 0xddc7e78feb12ba)) (q (w 0xade5f782b69fc7 0xada7f7c229005d 0x24540178af70536 0x1044488856f0ad6) (w 0x17747e78feb1fc6 0xf7427d4fcf86ee 0x3fc609280f69fc7 0x224a7f9cb591131))))) (q (q (q (q (w 0x166c7ad4ff58662 0x3fde29f80e10236 0x9cc0068197005d 0xadc7f786949ff3) (w 0x15bc2b58ff904fa 0x3cfa15bc9151eb6 0x3fdc15b89151fa2 0xc4c20a85f70036)) (q (w 0x293c1e783cd1eda 0x3f3c35384d109b2 0xade0b685dd06ee 0x1a403382b31ff1) (w 0x3cfe00d83cf09e2 0x327e7c1c3005d 0xf3c278806780ce 0x10c0064ff78036))) (q (q (w 0x3ff6642800c9ff7 0x3ffe29e89350082 0x39543138c6f04f5 0x14ec2a081251606) (w 0xf3c189801b003a 0x346c5568600a003 0x14ec7f88540a007 0x3ff67fe801ea00b)) (q (w 0x3f3c803c067003d 0x9e27e7c625039a 0x1d7411380a1015a 0x5fc00f81f70b46) (w 0xc442dd86211e7e 0x10447d8857f1f9e 0x13c48028443078e 0x17dc3fa816d2002)))) (q (q (q (w 0xadc801841506ee 0x3ffc2b78f5a8143 0xf1c27880a11e7f 0x400c20a816d2002) (w 0x3caa050c377056e 0x21a4433876b1f36 0x169448a8b2b16ae 0xc4c2a08623017e)) (q (w 0x89c1094f9b8852 0x3fdc01781a3003e 0x110c7e785bb0c42 0x3e6c1e384f1200a) (w 0xddc050841502da 0x28615b90030bee 0xa41e7801d1e35 0xf1c79f84f09e37))) (q (q (w 0x104420a83771e36 0x28605082b72006 0x9ec1398f030019 0x34406d8ffc9e07) (w 0x16ec0e386289e37 0x3cfe4ae8f5a838f 0x74a050c3770142 0x188c31385bb15ee)) (q (w 0x3e6e1e78313003a 0x3f3e2dd81cd0c49 0x15fc61687651ef1 0x3ec427890050886) (w 0x2841bb8f9b078e 0xadc8018411082a 0x3e6e0a58c2c9ef3 0x332c68d84151eb6)))))))))) (q (q (q (q (q (q (w 0x3cfc05083771ef2 0xc4c31140a186ee 0x28479fc6a309a2 0xc9c44640a1856e) (w 0x2c2470a4f79914e 0x399a050c2b70142 0x3fc427842b78ade 0x21221e4c3c91e0e)) (q (w 0x244a733c0a10bba 0x1ab442288571ee2 0x13447e94ff19eee 0x3fde56b88b49fa7) (w 0x2bea7e1cfc30d59 0x3f3c0064fff8cc2 0x22641428254a003 0x40263708914a007))) (q (q (w 0x254645789511131 0x257429d8fb10625 0x8342ed4fb19fd6 0xbc2d986252017) (w 0x3fac7d8856b1f5a 0x28605085fd1cce 0x14f420a841111c9 0x2574050856f1f1a)) (q (w 0x2867338f3f1fd6 0x2860508b090da5 0x2a6a472cfab1119 0xe5c3574b09897e) (w 0xbc5ef800c872f 0x3cfe11e87e89ccf 0x36da7d5cf7b0cfd 0x65c13d4db78206)))) (q (q (q (w 0x299444d4fad8d4e 0xf6c7434fb19122 0x403e15880b2a01b 0x22fa392c0f90e49) (w 0x230a808c879189e 0x326fcc9051bf2 0x220a7d6c02f1f5a 0x2a6c44050139536)) (q (w 0x405e07c8b02a02b 0x7da3b4c7691195 0x110c3114225844a 0x14fc08d859ea033) (w 0x12fc47a501b8ade 0x4a4090853ea03b 0x22c419088c6a03f 0x328665088baa043))) (q (q (w 0x32811c6ad1261 0x1644594045808a 0x409e02c88b4a04b 0x4082814c4d91f59) (w 0x40863728f4b0cd6 0x40ae13980a304f5 0x1b82816c68d0719 0xba817ccf30ed2)) (q (w 0x63459b5031810a 0x39967328760966f 0x1a9c2a08ccb1605 0x3d967b288ce9607) (w 0x273646289cd1131 0x3da819c2ab0eb9 0x40147838b230056 0x164457503589a2))))) (q (q (q (q (w 0xddc81cc915206f 0x2841e685fb2077 0x40fe68d9004a07b 0x2574268903b0bf6) (w 0x28481e85070eae 0x40ee0ce82728143 0x13c2050c0a11fd5 0x15f27f5c4d1200a)) (q (w 0x407c044457d805a 0x40f66f0800ca03f 0xba820c2a118b1 0x19645ad4f639ec6) (w 0x3742b7853ea087 0x23147a49040a08b 0x357c01750479222 0x412e0e2800ca093))) (q (q (w 0x2c02826c3271189 0x413444c504f9796 0x23141938f22a0a3 0x7441714f239132) (w 0x415617c8b84a0a7 0x415e46383271135 0x3f4a74fce9f113d 0x8d444c4fd3876a)) (q (w 0xf3282dc7e920b3 0x205c5c2505d8bf2 0x12347b148178c5e 0x1a8c16e8b710a6a) (w 0x8d43834b858d4e 0x216c82c876aa0bf 0xb9418b86c9137a 0xb7406e8b84a0c3)))) (q (q (q (w 0x3ddc006891320c2 0x1a9c25e80a102da 0x3c741898f6d09b2 0x6042fd84150036) (w 0x3ce41e7801d079a 0x2e162688fd320ba 0x2e1278ecf231229 0x1364189903d0da6)) (q (w 0x5e25c2c0a109a2 0x39c47b14fd3838a 0x2dba738c24b0b6e 0x413a5b7ca930cb6) (w 0x2847ed8f0701be 0x934354503d970a 0x2e14830c00d209f 0x418e81e80a10b66))) (q (q (w 0xbc832c0dd05c5 0x418c12581d120cf 0x5b481e8ba51abe 0xc9c464503d8142) (w 0x11747585063913a 0x3e82758c53b0a7a 0x2e147de906996a2 0x3e4c7c7506b8142)) (q (w 0x1b827c9cf771226 0x270c48a906d853e 0xf1c706506f90aa 0xb6c0e29071803e) (w 0x41d681e85fca0e7 0x71416d81ed0d29 0x5b47c68eb10822 0x284835824b170a)))))) (q (w 0xc048385075a0ea 0x2d442a080d7076a 0x18048398915208e 0x92c0b683b50bba) (w 0x150406b903d20d6 0x2845c2907516a2 0x103d86ee 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(8,213310087823369),(11,224855228514332),(19,222656339492894),(27,17047486523),(34,106663500800151),(38,128658296758419),(44,16107167803),(51,959373384130732181),(58,93696436745360302324047897),(73,12988048112296506105877),(75,96718677692073663307112473),(76,68723436617764),(77,10330428913095199105044),(79,572019280586596425),(80,8707912661913830965434),(82,8117526774614708134039),(92,614085967153767343927411785876),(108,873801142920011931),(119,1008921229322182856),(120,106389051123233978017218590),(123,102265185853589),(136,210015244001311),(140,15347970310097510547478),(153,279803768318201326599965736985),(160,9150666051479267770566),(171,76472712537900308739055792),(176,3390116213350489841147795270474884646747602952),(182,1062977619862528191),(202,12618824985600273399832),(210,569520729095499732234838245539),(213,13577312605488510795813),(214,139103993340097),(216,169329153163309),(218,69826572197947),(221,1039901975123070872919157989426),(227,1062978718233108643),(230,1058459173606678686),(237,22972025736570811204206610),(238,96725429056287803458338861),(239,11806407135271382786080),(242,29017208394613598349262876),(253,11806208974138999431207),(254,89464347858007456519340040),(255,17114341559),(256,115463853326510728799469615),(258,130870278536229392593797158),(268,13577375657532292988975),(269,23576857680345389659832348),(270,14315105791298295660616),(273,1144050653317292091),(274,71333744647248522018898084),(300,6247192630703418818366587221016597),(307,886398317425758355710418542615),(316,8486358059002946240662),(335,1080992568865448047),(337,864791194214801465),(338,100065759666233),(347,123710025195694),(355,105557344608311),(374,1121520016569147575),(378,111225344864159682557190209),(392,138551351550138),(393,14228742341),(394,37056611910404247012571990770710708360),(402,170428664832031),(406,1765453939111059511),(409,136902151184438),(410,210015244214303),(419,113262651236535),(431,579413671530262612657850040474),(433,105565600006207),(439,4464404833902378024992),(440,23019364460),(443,1148547662989713605),(445,68010268680583499793031353),(456,12175729348854992699467),(459,4464580473188065361940),(476,2454382035424650360955649030078492),(479,812186592599899358982828531720),(484,4746660793811798592015280780124346),(492,99135754595091017147949064),(503,70126184012814281074090120),(506,13208377722364784074807),(507,25692367161692398880497686),(513,12101532530700077006873),(523,71032767670031512862113940),(527,9187518994583979081924),(528,70125667485961969869537416),(530,169328549060628),(532,76171477256715677839310972),(536,405366852450582597),(556,15200603549482059644996),(557,131956429430987),(575,15938482319629830668358),(589,193521630584909),(594,71334925383002021839847620),(609,216059739791394),(610,15386372533259505950771),(614,218259165700130),(615,130306960498860),(621,119860996235427),(626,11437233557518980341782),(636,136904298897592),(687,139104395993275),(700,139653010940122),(702,139653010940079),(707,235851754373152),(728,12654718649889257062408),(737,38388006922708095492087847),(761,8892393620597372362925),(779,109411956125732189210689610),(807,138554573168874),(808,8670987632625430446250),(822,13208350699117685260335),(825,210015244574799),(830,14056927951404959334480),(832,4612095892726682681364),(834,13577312604388730732609),(848,237501088940082),(865,1121523865061171353),(871,207266331328572),(878,229254751731747),(883,1720444884026400827),(891,213859441066002),(892,846779546229620799),(893,216058464321554),(894,216059135492124),(895,218257487577106),(896,222655534088210),(897,22951403539),(898,224855362748446),(899,4169446102448839516210),(900,194071923327032),(901,3481897),(902,3514709),(903,3547457),(904,23019135008),(905,139103322153148),(906,945901050953973773564715163676),(907,213310356422684),(908,114852638899395477320876062),(909,217708402933788),(910,1878059875398467634),(911,222656205258780),(912,126941195826498353548836900),(913,213860246470686),(914,869299194036461723),(915,217708537167902),(916,14905446649199556313122),(917,233103042428978),(918,13208364209916567371849),(920,3219733),(921,3252501),(922,25569271840),(923,3186967),(925,3252503),(926,626472924366124013823376957592),(927,3350807),(928,2547993),(929,3449113),(930,3514649),(931,3547417),(932,3186971),(933,3219739),(935,10441334570166161858626),(936,227055728476210),(939,1013430327178862740),(940,3252519),(941,544982288182951961),(942,68010194893607204887429272),(943,25703718971),(944,208915598417979),(945,136903493353625),(946,1085497266528592045),(948,8855473088856519991360),(949,231453774987314),(950,235302065684530),(951,3514711),(952,1085495065357295713),(954,1387163115082678308),(956,3416373),(957,3449141),(958,13577348635934931419201),(960,3547445),(961,136905372786872),(963,3449143),(966,3547447),(967,3383611),(968,3416379),(970,14056698240332883968026),(971,37781736051816680814657566),(973,23576414949485369715179550),(975,1139516821147672730),(976,2629943),(981,8634112169872106864802),(982,3383643),(984,3252549),(986,2679109),(988,3252551),(992,3481929),(993,3514697),(994,3187019),(995,3219787),(996,53332018733085),(998,3514715),(999,3416411),(1004,2892117),(1005,3449173),(1006,382838957433831449),(1008,46734747680788),(1010,190221619208218),(1012,229254751731762),(1014,3219821),(1015,11474167581912007639088),(1017,4169428067158132744247),(1018,13020618931),(1023,3514721),(1024,11806353092076122800153),(1026,129207784521901),(1027,71032730817084561135534275),(1028,13245271212161739063376),(1030,3449191),(1031,3481959),(1033,13245014476742516326422),(1034,23576414872910430543773720),(1035,37783101322572609528234026),(1036,3416427),(1037,3481963),(1039,2398346977999168340010),(1042,3187055),(1043,1121523314298650777),(1044,1022576859977044981695614959646),(1045,108211478923908868997718038),(1048,3023201),(1049,170428463505433),(1050,1008921229187940551),(1051,8670987650769654341845),(1052,136901613240344),(1053,8892199942722308907168),(1054,9298240006267967471818),(1055,11437355163505415086118),(1056,69293271150481107401839129666739650598),(1059,66526963499040),(1060,1135043461647253608),(1064,9150666051479267909798),(1065,9298240006267094999235),(1067,3416445),(1068,1062978719843754157),(1073,3137905),(1074,208915598770235),(1138,12618527811805132292154),(1144,128656149364835),(1170,108208159095515029616263292),(1176,1144050660901601400),(1178,112161730027669),(1179,136355549855849),(1180,105565331071033),(1181,206716307120231),(1182,1693419987928932408),(1183,129758144274627),(1184,4464580494080531169330),(1185,3121461),(1186,68727597793384),(1187,215509513912350),(1188,2877989338365145890834),(1189,31132717844420014532444178),(1190,68312389428000567644946627),(1191,208915598770241),(1192,1720477324451766382),(1193,9408897944465281007823),(1194,139104127639708),(1195,27649843304),(1196,544997684500291657),(1197,3383607),(1198,1013431426891686082),(1199,66498779238544706291056787),(1200,2804202360970796040210),(1201,129207851565202),(1202,1062978719374139562),(1203,1751946988720766997),(1204,36574175502958530512158776),(1205,2878034374362090684444),(1206,71032583247640519694049452),(1207,9335119983616034562203),(1208,1058470169930973340),(1209,106665178718370),(1210,13020651699),(1211,873801694353637530),(1212,139101912670395),(1213,1139541013624758459),(1214,139103053766828),(1215,120410684539026),(1216,14698569890),(1217,990912328102068378),(1218,3137877),(1219,129208120131762),(1220,18740564065547416412299284),(1221,1148540515224240286),(1222,140202699612334),(1223,2810197),(1224,11437445230550160171058),(1225,11437260579666835947545),(1226,999920078253678739),(1227,2941239),(1228,3800380596242677555223),(1229,139104395690140),(1230,140201558532283),(1231,986401580642582683),(1232,8191345281054270775475),(1233,16980222155),(1234,8744747603266966757530),(1235,130305752391836),(1236,1058452577610719378),(1237,8670956114574864375954),(1238,129206173786275),(1239,136904298733721),(1240,3383655),(1241,1121528813467541688),(1242,188023401308239),(1243,179775386009630),(1244,38387453335714659312222246),(1245,3137879),(1246,136903694753975),(1247,136904768495799),(1248,3088753),(1249,3383679),(1250,3137913),(1251,3416405),(1252,2793801),(1253,207263646761028),(1254,7084369448163710132283),(1255,3136315818489749471257),(1256,25703686200),(1257,139101912703165),(1258,27918278712),(1259,544758000333977082968624529458),(1260,544982289659396116),(1261,1013431976647631002),(1262,3121529),(1263,25301065788),(1264,139104060350669),(1265,1085497267669557424),(1266,869297544769233046),(1267,27717001278),(1268,210015244656719),(1269,227057674633295),(1270,972894631594852509),(1271,11363577191111296696349),(1272,3449209),(1273,8117540287063797637321),(1274,136905372664009),(1275,1720444884228038718),(1276,9335137974922719461552),(1277,210015244394575),(1278,19647332235249631397019684),(1279,1720444883825188926),(1280,136905372786904),(1281,113262516822174),(1282,25703489568),(1283,1148521271623344282),(1284,3121493),(1285,139104396091548),(1286,8080529691030267969683),(1287,8707921653169563066538),(1288,23220412442),(1289,3800470675933014310937),(1290,12987016787980630630425),(1291,11806407135271785529389),(1292,3383639),(1293,66526963572761),(1294,3449175),(1295,572013783028457542),(1296,69824491864126),(1297,572013783028408382),(1298,210015244263479),(1299,3137917),(1300,25300713542),(1301,129208187412678),(1302,127558851780647),(1303,1720444884026400823),(1304,4464580486933705687060),(1305,210015244214327),(1306,11437733460926311882802),(1307,25703686248),(1308,206716306726967),(1309,25233924161),(1310,1085494518957547686),(1311,8560329705973458780318),(1312,8892344075503443116185),(1313,140202632290487),(1314,1085495067438293168),(1315,139104060399809),(1316,139102986444957),(1317,139104395944129),(1318,16107765865),(1319,121510263562434),(1320,1067481769648562348),(1321,1139530566318252226),(1322,1044962122311000227),(1323,139104395894972),(1324,139104395894977),(1325,999920078253891738),(1326,264946674236744959268122492955),(1327,11363577191111565131801),(1328,25502392385),(1329,544992735221399577),(1330,188023401234505),(1331,186922681647129),(1332,22817710105),(1333,8301890620456887042072),(1334,1387175210046152740),(1335,15167840403),(1336,1396149973103861782),(1337,11437233557518980268057),(1338,1540276157235519513),(1339,441397847418920985),(1340,93694149362606511313272857),(1341,1053968765165568038),(1342,111225344855152483302449200),(1343,111225344864161882050404425),(1344,563009332753956884),(1345,13208440772759567261766),(1346,70730351788226115544768659),(1347,139103322202300),(1348,1044962120432017571),(1349,1040455772025577635),(1350,22817710100),(1351,8560226109437798056007),(1352,8080624266071344644251),(1353,210015244656747),(1354,25503432812),(1355,22817710148),(1356,13577312605488510992449),(1357,188021991727129),(1358,68312352435422232300568732),(1359,206716306792504),(1360,544992736429359177),(1361,193520556580889),(1362,1139547609620979898),(1363,128658297348243),(1364,65591974179868388673921171),(1365,2810167),(1366,129758144553162),(1367,1616862092395864126),(1368,3137847),(1369,4685765759488022167590),(1370,193521630584905),(1371,13208364209916567371831),(1372,66528037576777),(1373,76473229060259465408258235),(1374,2089023),(1375,1387177409069375524),(1376,15976028816527468150822),(1377,34156102475776039628357682),(1378,3121505),(1379,68725986787360),(1380,563016481123401784),(1381,25569517678),(1382,69827377873004),(1383,25703718972),(1384,38387564232380474274357321),(1385,188573828259913),(1386,71335294236809355748401306),(1387,25502392379),(1388,188022595706905),(1389,71335294326897291684176051),(1390,208915598811243),(1391,767553957074780194301421215794),(1392,46733405380633),(1393,4685842325629489791001),(1394,855786745484386458),(1395,572019281995907145),(1396,228706539601976),(1397,544992735221399620),(1398,3481969),(1399,22952861781),(1400,572023680109363256),(1401,188023401308233),(1402,24093122670),(1403,1085497266528592047),(1404,25301082222),(1405,69827109437544),(1406,8855491124150649929880),(1407,4058752127208774058057),(1408,124258908389563),(1409,8117553791813754970268),(1410,71032767638504118662086810),(1411,562985691710414870),(1412,188022193053721),(1413,23019380846),(1414,124258908332215),(1415,209462670016580),(1416,4612194984014857781316),(1417,231452902170649),(1418,13245041498890372005926),(1419,65288783480752204265234568),(1420,9408681751339450286230),(1421,11437553315291949621270),(1422,23576045938027306682605586),(1423,53881573261362),(1424,1139543212782231701),(1425,128656686538949),(1426,70730351792736862132076698),(1427,1085497267401105584),(1428,1148531167630712990),(1429,12483739699),(1430,63475763668198435427893396),(1431,17114292399),(1432,8560329694978141315230),(1433,1585320400047890501),(1434,11437274092115052650534),(1435,1396172513696243767),(1436,1067476271016558792),(1437,111225787599529900138831945),(1438,112712828297402),(1439,188021991940175),(1440,139103322218668),(1441,139103053717676),(1442,210015244181535),(1443,193520556548125),(1444,230905831235613),(1445,66527366291478),(1446,66525151559702),(1447,1139532766281162962),(1448,128657827389637),(1449,131957302050973),(1450,1040435979809480854),(1451,1720480623255535743),(1452,11585127268431583174682),(1453,37783101322573159686742076),(1454,1085495068646252720),(1455,557140121141952939102823506070),(1456,119860995194963),(1457,122609372348567),(1458,67706967197416781753073816),(1459,123156108107928),(1460,8670825501939333480611),(1461,210015244607591),(1462,4888615379022388165049765648892056),(1463,4685981960860928376880),(1464,855787295844130979),(1465,14228349077),(1466,1121523864054464665),(1467,139104060186811),(1468,188020179755033),(1469,210564866252907),(1470,3121495),(1471,23019364412),(1472,38486598271001),(1473,132506722082992),(1474,71335220530913798665052354),(1475,950363987597811866),(1476,22951977030),(1477,7158192487895150117023),(1478,25502392349),(1479,1067481766225600674),(1480,9335110951675620638893),(1481,132507057873052),(1482,1004406083547447455),(1483,8154316667875466035357),(1484,207266465587307),(1485,69827109437496),(1486,28253823032),(1487,25569468472),(1488,563016481123041336),(1489,12550824101),(1490,1062978720179642575),(1491,1085495068512084144),(1492,139104396075196),(1493,69827377479740),(1494,1135019818925662364),(1495,9298167940976408527037),(1496,11806353092076257116185),(1497,129208120066218),(1498,127558852403363),(1499,623989487689483388551901577412),(1500,131957099831405),(1501,16643924073),(1502,127558852591811),(1503,122607761547410),(1504,8744603470484557111450),(1505,122605748281490),(1506,129206912049330),(1507,126458804101314),(1508,127008828047506),(1509,15504007314),(1510,1004404981955256466),(1511,864791192536604731),(1512,122607761555607),(1513,127008828309650),(1514,8338932739496235008195),(1515,1085494518957547718),(1516,8670987650768714547362),(1517,1085496717980811420),(1518,8892389113697800577180),(1519,127006881996963),(1520,10921017467326362320921),(1521,188021186420761),(1522,34155733437280435375947804),(1523,8670987632625430446243),(1524,96718677547955176495046704),(1525,1062978718233125037),(1526,11437260581316170539046),(1527,105565599555647),(1528,76473302712093132513468480),(1529,22951976982),(1530,32039412254177979615526942),(1531,139103993241793),(1532,155586130198558),(1533,1144046262452797640),(1534,945885326617256920920592293913),(1535,3763473600595984924690),(1536,1765480878152605755),(1537,871543943390268431670108684311),(1538,22971951954095916701679640),(1539,16980344941),(1540,572011034249248818),(1541,1121523865061089433),(1542,136904768413849),(1543,1531278304836460615),(1544,136903694753945),(1545,1270046982970499095),(1546,155585324793874),(1547,229254751731771),(1548,2804229396314603143186),(1549,210562986975282),(1550,1139534415615500477),(1551,136904701575369),(1552,12618653910390977216537),(1553,572015983461023794),(1554,136903493427353),(1555,27505866598602031528951835),(1556,136903694672025),(1557,136903493345433),(1558,8892344074404938457248),(1559,3080313),(1560,1022421581367271574),(1561,13624737991),(1562,72846340934460285912662152),(1563,1441214007528112187),(1564,210022425419889),(1565,240184851173444856839588266012),(1566,102770796199776928974577734),(1567,4685909879624370192409),(1568,572019281995931721),(1569,8265136760400524181693),(1570,28790497360),(1571,25300836432),(1572,111613786210450),(1573,28186746945),(1574,13208440772759567261751),(1575,11806425167262682415129),(1576,169328750559277),(1577,8117553796212875288733),(1578,186923084324889),(1579,193520556679241),(1580,572023680512360504),(1581,1878054926790713394),(1582,1878059874593038386),(1583,1139547609620979909),(1584,13422764137),(1585,139103993241788),(1586,572023680109387835),(1587,1067458677488173212),(1588,12987588775371487125528),(1589,169332911333421),(1590,1139531116543746234),(1591,102266125508775),(1592,139103993036956),(1593,1139527816935088315),(1594,342309858047131666),(1595,210022828949631),(1596,170980635459634),(1597,3800349060048760324114),(1598,1387155418434175005),(1599,231453775011890),(1600,11806353092076055756831),(1601,22951927830),(1602,129758144077987),(1603,1896074272699867186),(1604,871539106912226722057742942232),(1605,136904701452441),(1606,28790497312),(1607,382838957433831444),(1608,139102919336093),(1609,12544907472544998268982),(1610,1720568580225638479),(1611,128651384201327),(1612,131957099847791),(1613,7748752016769568739031821857292312),(1614,66526158192659),(1615,69827109044280),(1616,9371810782839703584831),(1617,139103993290945),(1618,129758144512043),(1619,27985420347),(1620,75264524615086170307109057),(1621,1139539913106489500),(1622,188023938105423),(1623,197368914526258),(1624,22817710099),(1625,25569517630),(1626,155585995964444),(1627,2629947),(1628,22951452691),(1629,8707723493685574607012),(1630,12654934865557425012774),(1631,10403119253),(1632,127556637245542),(1633,4132561623149539852316),(1634,31435871780657390866972694),(1635,1040455772025577647),(1636,1058466322579734674),(1637,990912328639266975),(1638,1022439721631121555),(1639,12101532526851584983065),(1640,25302106220),(1641,8560329705973458854034),(1642,1558295504352665629),(1643,129206710583459),(1644,129206710624419),(1645,1058461374173601938),(1646,111225344864161332294426697),(1647,93696436758871651297673241),(1648,1040456322787778709),(1649,11806353092076257107993),(1650,11806488217657465593881),(1651,124259512279187),(1652,1053954476615459010),(1653,128106796474565),(1654,552187756521978178479307587730),(1655,117112149917858),(1656,11806780968128066576409),(1657,210015244263483),(1658,1441221707330756667),(1659,72544220132995625156960456),(1660,2892123),(1661,12027736557651680100423),(1662,22951927878),(1663,131956831412335),(1664,193527469187169),(1665,2810185),(1666,68725986951227),(1667,22951796803),(1668,1715904447135498260),(1669,1387155418501234713),(1670,3121463),(1671,1896048432230318100),(1672,1139531116745236628),(1673,138554371817629),(1674,22951829571),(1675,68725986779168),(1676,1144046260976042068),(1677,13624737989),(1678,1612349146718330915),(1679,208915598811181),(1680,1747605571018563643),(1681,15497012487297430003756),(1682,1860047126223708230),(1683,208915598811213),(1684,983018086744087238368238649378),(1685,1008928924963709084),(1686,8302034753247350628505),(1687,187473309876274),(1688,25300738118),(1689,227055258714186),(1690,209463072669770),(1691,990912328840634522),(1692,67707963452205549510467740),(1693,188571949088793),(1694,50033483767833),(1695,5704704025),(1696,209463542431794),(1697,563012083076833353),(1698,9187528014427953094850),(1699,9187519004479919243430),(1700,436895898602577945),(1701,508963389251952713),(1702,569519823655648741109179891848),(1703,1612350796187099209),(1704,11806425149670160818231),(1705,169881459400777),(1706,17114603727),(1707,1004406083547381919),(1708,93696436785893249061896230),(1709,25301065793),(1710,68727597441080),(1711,1062978720179380399),(1712,563016481123033144),(1713,140202833830078),(1714,186922681475101),(1715,186922681638989),(1716,9334921800491271078058),(1717,544989436686303282),(1718,140202833617055),(1719,188021991727135),(1720,15975132599651529965590),(1721,990912328840544404),(1722,25502916733),(1723,8523413684433464967330),(1724,8560329705972183711906),(1725,4612172440176251256852),(1726,1121528812863561912),(1727,188021991923785),(1728,11806479192865823457328),(1729,69827377504318),(1730,96718677547956825762357285),(1731,1724948484660404279),(1732,9408897926320587399322),(1733,8707921675162345595042),(1734,27985420353),(1735,21542969409),(1736,8670825501388973662362),(1737,186923084324884),(1738,210472778962622732014591377426),(1739,3121473),(1740,4612194985665668907073),(1741,8486331036855090561174),(1742,140202431078590),(1743,17114292407),(1744,10330613577174810304534),(1745,1085497268139466959),(1746,1085497268139327537),(1747,1720444883825385534),(1748,10403119255),(1749,136904701649097),(1750,136904768757961),(1751,136905372737737),(1752,72846304040963891955007624),(1753,1720444884026400799),(1754,129208120033446),(1755,869299193499590805),(1756,139104060448981),(1757,851282594758877330),(1758,981897982089142466),(1759,544992736093814834),(1760,8006846305221964112018),(1761,130305551278274),(1762,995399983804268701),(1763,77076031587437219002122386),(1764,103914050592914),(1765,193520556580893),(1766,1396151622773956646),(1767,122609707712663),(1768,17114341551),(1769,140202632290463),(1770,72845307772662675578224799),(1771,8892344075504718618825),(1772,36573843407512661087682610),(1773,139104395952315),(1774,8560226109437932765336),(1775,945889565199456730109268525122),(1776,1062978718233223331),(1777,7010609527556127703207),(1778,572011034853228594),(1779,29621708125840470060711961),(1780,130307363242181),(1781,124808261599429),(1782,990912328102273171),(1783,124808798503109),(1784,4058752127208774082633),(1785,11363757335096391516180),(1786,74961665934850261261656211),(1787,8080520683831013228691),(1788,792354168956826342616841256992),(1789,206716307120201),(1790,1058467972988494019),(1791,11437553318590417354777),(1792,1711436585125814331),(1793,1720444884227645487),(1794,124259512377522),(1795,42206883551859567470766568871793246362),(1796,114860719068758944242163794),(1797,1531270608053706825),(1798,136353669775428),(1799,188021991792671),(1800,1720563082667376671),(1801,188574767521847),(1802,139104396075228),(1803,25703391254),(1804,8338730056619799134371),(1805,68726725189702),(1806,572025879535271996),(1807,107212853936277),(1808,8117540287063394943124),(1809,113263121064099),(1810,1396146674501730326),(1811,17114341563),(1812,117580653994370105849659417),(1813,1062978719843836067),(1814,8117526774615043678356),(1815,15348010855689907126297),(1816,100067572039847),(1817,1396185707835744294),(1818,11806479219254303875127),(1819,4612172439626495442964),(1820,878304192523108507),(1821,89620667891861),(1822,616564566319127896384810942600),(1823,11437553315291949621286),(1824,139102986444987),(1825,64383048328715367900954771),(1826,190221619208266),(1827,1080988168939872365),(1828,17114259631),(1829,31133455799755205266300978),(1830,69520245232860185706684570),(1831,1135012671898615957),(1832,76170591776986187913904325),(1833,7010609527555859275939),(1834,102265051635863),(1835,9298167940976408625325),(1836,7084410014100092207255),(1837,563009333626552370),(1838,1053963822665654466),(1839,8670956116225205797063),(1840,1058466322580046023),(1841,9187347847901326229670),(1842,69827377504315),(1843,8523323612441722732690),(1844,4685968444562810060850),(1845,1044962122311065775),(1846,105564995961003),(1847,123159329726664),(1848,8523323606392395554974),(1849,63475652987732343903125651),(1850,8892199941622528843936),(1851,140201558548671),(1852,1135012671696871528),(1853,8302034751047790502041),(1854,8892393620597372346543),(1855,107212988154007),(1856,106665178718354),(1857,7637866384454172639403),(1858,119860459299015),(1859,13208332681418627399735),(1860,210015244656743),(1861,197370860937319),(1862,8707921659766834151596),(1863,6287846589754242737875686919692338),(1864,8080633286467893411994),(1865,123709890928812),(1866,1139539913508995228),(1867,563016478237351991),(1868,1445724207110955067),(1869,72543851211628798138712224),(1870,1035951071812124711),(1871,9372026958920352137279),(1872,1067477920552427668),(1873,118788325313796581424857106),(1874,1148540515224502446),(1875,36574175471427834085908539),(1876,121510733455532),(1877,1139543212648120490),(1878,72846340961487381234966686),(1879,1085494517682479270),(1880,67103500542408131735937196),(1881,71032472495102539003814066),(1882,15436030057),(1883,8117526774615043678355),(1884,7010609527555859259555),(1885,5131989433243117727418520215707794),(1886,463924643192447026),(1887,7121285486749557342374),(1888,1040455773703495846),(1889,1139532216055341243),(1890,72544220096955831746379939),(1891,112163139592379),(1892,17114603713),(1893,136904701452472),(1894,140202632208559),(1895,71032583247640519895376044),(1896,136905372639433),(1897,136901614297225),(1898,8670987639222433046695),(1899,1042376645943762611114231652402),(1900,28186763326),(1901,17114341535),(1902,8707921659766498508972),(1903,626472924255425522336682967227),(1904,463924643393773618),(1905,140202632241335),(1906,9408879910273146044591),(1907,8301994215350193037460),(1908,114912388505794),(1909,27985420396),(1910,1062978719844098243),(1911,1085495067505328302),(1912,1085497266528575663),(1913,7121289991998452154522),(1914,113262516986039),(1915,623979815101771830469128028185),(1916,7969952822025031712914),(1917,1148531167496429742),(1918,14351828114618972332050),(1919,7637816842660053696670),(1920,579423343010606505986220114079),(1921,614076899472205434715867758754),(1922,105015575634082),(1923,8634067138824910708890),(1924,7121271975400449630368),(1925,1013428677173092512),(1926,855786744947359891),(1927,12215083159),(1928,842270998262964375),(1929,8892389113699948134556),(1930,8892344075504651509961),(1931,1139522868595876012),(1932,990912328102305951),(1933,71335294313378246397517979),(1934,9371999958213980504168),(1935,17114554575),(1936,25637666878),(1937,8634112159975696490600),(1938,38387564223372725263802441),(1939,127007687327907),(1940,69827109388350),(1941,116560715472954),(1942,1144035816085561530),(1943,111613651992722),(1944,9187564044324349452482),(1945,1080990367828803655),(1946,71335294254830351528968350),(1947,208920095703165),(1948,15705358435),(1949,1144042963648446502),(1950,25234964584),(1951,1878054926186668087),(1952,1053968770869780564),(1953,131955623329875),(1954,25233924200),(1955,13208922725546103660648),(1956,128658296529007),(1957,8633941019887630368831),(1958,15533212478833507164264),(1959,14131259929231581241448),(1960,12214804537),(1961,4464494907544125718553),(1962,1040455772831006883),(1963,67103500542399335240056991),(1964,1062978719843868847),(1965,17047486650),(1966,9408843900718117511326),(1967,8634112164370051965032),(1968,1148531167496462510),(1969,559611164336586053228418064542),(1970,623994323835375603601286070331),(1971,8338788611661627687075),(1972,9372063010810337230952),(1973,1085497266327298224),(1974,128107333427397),(1975,12483272765),(1976,208919692550252),(1977,1711499815501119613),(1978,1414166021283471386),(1979,138554573144173),(1980,7084387493899240202298),(1981,12885827633),(1982,9298276022413756792900),(1983,127007687401635),(1984,563016481123082296),(1985,12885925949),(1986,208920095203436),(1987,210569362645100),(1988,864760955832991806),(1989,108207716328602570064748608),(1990,8191340772507579359426),(1991,1711499815500619836),(1992,229265087791338),(1993,9298240005718479028284),(1994,9408830389920309264546),(1995,136352328237113),(1996,75263934305761713915961535),(1997,72846082657525255842046111),(1998,71032583252144118314819770),(1999,986394983572717723),(2000,8117553791814291906722),(2001,8707709976289488486562),(2002,1049461872507076805),(2003,113263121064133),(2004,1085491219281592478),(2005,13577668391508474953832),(2006,522472963416333114554352582802),(2007,106663500767381),(2008,12618608884295005782070),(2009,94909827262544455701856282),(2010,8855473085557985108026),(2011,594278926894167677199013445830),(2012,8302021235850794844358),(2013,67405731997299143102152851),(2014,67103500542408131735937186),(2015,1013431426891743404),(2016,139653010636926),(2017,102262970982504),(2018,1135043458425634920),(2019,8670969634721742938274),(2020,15034204346),(2021,1711504210325905528),(2022,8707921672963121455323),(2023,1062978718501462174),(2024,102266796236863),(2025,68311208692245968312369315),(2026,8707921672961711890605),(2027,25502941309),(2028,17114472655),(2029,136355079946437),(2030,9372062984418836340840),(2031,210022426263679),(2032,1053968765165707368),(2033,188023401234499),(2034,210019607330943),(2035,207270828261503),(2036,864793391560335464),(2037,8117553799512148492474),(2038,8523251546600273993878),(2039,1085480772847411358),(2040,9298240005715526623336),(2041,11585375003244795224090),(2042,7822239212209657339963),(2043,1711499812279394416),(2044,510089936098419493731738828946),(2045,106664641708181),(2046,8707921660866546860178),(2047,572023680713687143),(2048,8707921661966058504338),(2049,11364014071061745647636),(2050,8117553796212875280533),(2051,7859231816388424515733),(2052,25637666926),(2053,1040455772025512107),(2054,1612345298024734775),(2055,614076294640225621443714646152),(2056,792345705295317284858444283964),(2057,12618626872300135923767),(2058,12618608857901358006327),(2059,851282596168188059),(2060,1062978719844098255),(2061,8302025745497803276447),(2062,139652204838995),(2063,8117553791811473039506),(2064,115461049885357062149365871),(2065,13873095594090484416616),(2066,1080992565912658026),(2067,131953878622320),(2068,542281515644913593256714158230),(2069,7010587004609114611861),(2070,72846377755878194171805856),(2071,14094393462681389490235),(2072,927842140230459543),(2073,5050877130825834365785305337225372),(2074,70730278001253668527489173),(2075,16107651199),(2076,17047617722),(2077,8523251547150365376687),(2078,614089594743031565641498271938),(2079,66499000698574775524999317),(2080,572023680512360513),(2081,309519165960727844261875687484),(2082,8302025745497400500383),(2083,9150639029329465434216),(2084,8707921675710759395486),(2085,873801143658307730),(2086,105561639608375),(2087,124258908332179),(2088,105565331120191),(2089,8670825501388973564058),(2090,1711436585461702721),(2091,8486367065098930667583),(2092,1490995),(2093,229260389007442),(2094,9187528014428355731650),(2095,508965588677836855),(2096,1017928977527300258),(2097,8633941017688607113279),(2098,8080529691030267969695),(2099,66196289538246061134823594),(2100,579423344117555273294792843426),(2102,1720507014756221055),(2103,1716011112112931046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2266840,get4 s2266840 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2266840 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1892835d0471229 0x25b40e4899512c6 0x40f45c280a112c7 0x37c6c48fbaa0e3) (w 0x13a839c577049a 0x92c82950758252 0x15041688628a0a7 0x3483a8fbaa0ef)) (q (w 0x7240e7801f0206 0x14dc829897305c6 0x25cc16e5075a0ee 0x92c5b450798a6e) (w 0x1a9429b8b0496d3 0x414a83dcfa1160b 0x41e483ecde10a6e 0x40f40b680a120e2))) (q (q (w 0x40f4838907d1f42 0x41d283cc16d0142 0x41e483d907708ba 0x2840b6907120fa) (w 0x418281ed03d170a 0x28483e8b85160a 0x28483e8fa102da 0x2e14050896302da)) (q (w 0x3d344348fde92c7 0x17ec2fa8fdf922a 0x41bc36350718bba 0x176c837cf771226) (w 0x72c0bb802f0916 0x41a41258b7105b6 0x41d65a88ccb20e2 0x341258e53005d)))) (q (q (q (w 0x37b466590750aea 0x92c75c4e5396a2 0x1b6c7298fbd1d62 0x40f45c280a102da) (w 0x2c340d24e5392c6 0x258c838903c834b 0x215c7c789129d73 0x245414f86e110ce)) (q (w 0xb948348f271d72 0x258c5a88541059e 0x3ae60508b851ca6 0x3ae255bcab71131) (w 0x3d1a75cc16d0dde 0x3a2e48789151d16 0x3e4a75cc6d31d71 0x117479383071e62))) (q (q (w 0x3ef475889a1084e 0x394c1728eb90a76 0x40f45c280a112c6 0x7047b5801e88bb) (w 0x2324512889c92c7 0x2e1624286949343 0x7c48a8765208d 0x177430084110782)) (q (w 0x15041d3862301ae 0xf0622e83a309ae 0xb6c1228e311d81 0x10460178b8503ce) (w 0x1044113896303ed 0x67c7604411874e 0x2c729c02f12c7 0x3ae610485da9d63))))) (q (q (q (q (w 0x2c347588f6b8d2a 0xe84208801f08c6 0x1046005817f074e 0x5b420882cf0d51) (w 0x332c2a080d7074e 0xf0422e84d70746 0xbc1168b848783 0x3ac625f8a648823)) (q (w 0x23147c7ca251131 0x40f642189c31f27 0x3a7a112c1c10449 0x411e37289a11526) (w 0x180a834c3010449 0x17741da8e0d0786 0xf061bb845d0782 0x1ab2706c3070db5))) (q (q (w 0x40843705071a07a 0x409c5cc9024a043 0x3fbc1c55023a046 0x408283acf5b0ad6) (w 0x177448a8911146e 0xbc6638fdc946f 0x3e947b54fdd8ad6 0x24547ee8411005a)) (q (w 0x641d085dd146e 0x36ec5e680f520ea 0xe9c31185410012 0xf0426b83a31996) (w 0x2452208c16d08ba 0x188c20885dd2046 0x11741d183c1074e 0xb1e16388ae8783)))) (q (q (q (w 0x10464498a7310f1 0xf060b686ef0781 0x14ea51bc2b304e9 0x11741d184d70782) (w 0x1b8433589a08783 0x23a4770890a94e7 0x2cbc0174ee191ae 0x17747ef4f6b8aea)) (q (w 0x188c26b8ccb1ed6 0x17ec22e83a3074e 0x2f327eec3c10bea 0x3fac35b85410e4a) (w 0xf4400d8ceca047 0x4082676c5fb2046 0x1bbc48a8f4d10d2 0x33b42fa85fb0bba))) (q (q (w 0xf041d386231fba 0x117400484d70746 0x8a41c543c182da 0xb6c103838699db) (w 0x2e8c75c81f69fbb 0x7042ff86a9059e 0x243482a88c49747 0x215c4899021921e)) (q (w 0x411c48a502390ce 0x2c34811d02320eb 0x2c346bb8bfaa0ef 0x41e632d890e97f7) (w 0x244c486865b1599 0x41ee7bb8915121e 0xe8c1e083a70c46 0xf060b686ef08ba)))))) (q (q (q (q (q (w 0xe8400583c317f5 0x3e2c4644bfb874e 0x41f62b7802e9f17 0x409c4548f251159) (w 0x3ddc7e08037204a 0x1aa41678dba9e4b 0x3f0636d85411996 0x3c92812c5070b39)) (q (w 0xf0429d50278bba 0x135c1d183a71f82 0xb8a1e0c45d0012 0x2b9222ec24b038a) (w 0x3aa47e0c45d12e6 0x28423483cf0a5a 0x2ad283fc3c102da 0x24fc83f50818ffe))) (q (q (w 0xb7c0f38b84a107 0xf040b6852d1d52 0x42140f68b84a10b 0xf042a28ea90afe) (w 0xa46bb8600a10b 0xe9c1d0800b210a 0x3aa457282450786 0x41fc0b683c10a5a)) (q (w 0x1ab44ef8912a0ff 0x70416f82e51222 0x153c2ee907f131a 0x5b41e0852d1d52) (w 0x153c84185dd1092 0x3cdc489507f8782 0x2bdc7e2508590ae 0x3d6c2ba898d1f4a)))) (q (q (q (w 0x153c83f85450bba 0x17742a788490782 0x3e967ed90830782 0x3cc6234893f1e61) (w 0x2db27e2c3c11f4a 0x24547918ec7184a 0x17747e28f5b161a 0x37ac2fa852902da)) (q (w 0xf442a28ea90aa2 0xf047d284690bf6 0x2825b6c16d0dde 0x17e48374fc59f82) (w 0x15141d383d10c46 0xf04295846912ba 0x2824aecb6d1f4a 0x14ac49f86270392))) (q (q (w 0x5b47e2507f8782 0x242a7e2c3c10a5a 0x41fc7544e8b9d16 0x2fec792507f8782) (w 0x3aa47e283c320fe 0xf045b685290bba 0x3d6a294c95d0afa 0x647e681d51b8a)) (q (w 0xf3c6f785690016 0x5b44ae857d0a52 0x3c72294c3c108d2 0x1774572824516ee) (w 0xf442fc8fcd1eb6 0x15242a78fc5074e 0x11a40b6852912fa 0x14a67d283c10a5a))))) (q (q (q (q (w 0x235c47f8ab5121d 0x14a61bb852892bb 0xf425b6cec705bd 0x17e41e84bfb8bf6) (w 0x18a42998fc09e4b 0x37c82546299d52 0x3b1c4ba82dd05b6 0x3aa4234816d0142)) (q (w 0xf0c3004fa58782 0x3e7c5724fa59f4a 0x72431486a50b76 0x93479746299d52) (w 0x3f062a1845d15ca 0x1774050862920d5 0x3e967d283c102da 0x3e941e1893f1ed1))) (q (q (w 0x3cda1bbc3770bba 0x3cc41e04f6990ae 0xab45b34f3186ee 0x8ac763838b070e) (w 0x3cc47ad8b0d1e3a 0x13440b685dd0a86 0x37ac68d85451d52 0x14a41e084690bf6)) (q (w 0x7244b2437786ee 0x5b48378ea90c52 0x18a61e083770a9e 0xe9c1e186231d15) (w 0x177431480a10746 0x14a40b686f106ee 0xdde2558fb88143 0x2b92314c18d1125)))) (q (q (q (w 0x7a745c6a70a62 0x20ee2a585951076 0x3282798c015201d 0xbe44664bcf979e) (w 0x3f160508fda9f4b 0x84c10a867f121d 0x202c41685c70306 0x24547c8829f1216)) (q (w 0xbc0e08f771e72 0x37400f8fd5091a 0x177472885430a96 0xc4c675852902da) (w 0xf3c26b8f6d1bde 0xf042348fc517f6 0x46c2d0482d8142 0x39442a1854b01c2))) (q (q (w 0x10547b683130a52 0xf441e784d70012 0x20b405083c108d2 0x20b46b18e50905b) (w 0xf3c26b852902da 0x20b61e084690142 0x17747ea8b0d1e39 0x291c189897d1bde)) (q (w 0x11a41e784d7105a 0x15247ad80a10782 0x5b4378882d0782 0x3ddc4a240a18a52) (w 0x152c00f8fd51222 0x17dc26b8e511efa 0xc4c6f783d1079e 0x28429483b50bba))))))) (q (q (q (q (q (q (w 0x2892189c3c108d2 0x233445083cf9b0e 0x23fa416d071125e 0x1ab442687ff0b16) (w 0x123c1c5812f1222 0x8ac112802f091a 0x2c340bf882d1d8e 0x24547c68deb0016)) (q (w 0x5b475485dd0bee 0xf042348ceb0a8a 0x14a42a180dd0142 0x2122112c31309a2) (w 0x2f4a2c5c5dd1faa 0x37c112858b074e 0x14a41e08ea90a86 0x89618984d10142))) (q (q (w 0x3aa411285331f81 0x14a40b6831309a2 0x3cb47ed42258782 0x3f6a112c3c1044a) (w 0x8961e082250a9e 0x135c01780dd0a85 0x14a437882248627 0x2e8c6bb422582da)) (q (w 0x3aa467585f5161a 0x14a42a183cb0016 0x13442fc8deb1a36 0x8941e084691e4a) (w 0x17e4813458b8142 0x15142a7893f0bea 0x11a4792858b0796 0x28411285f90782)))) (q (q (q (w 0x286294816d0de2 0x395a0b6c765003d 0x10fc0174225803a 0x14a65728ea88783) (w 0x13b22c5c2fd0d95 0xcfc676482d8a8a 0x25162a38fbe9093 0xb8a5d1c9c30dc5)) (q (w 0x10642ce4ceb8d4e 0x2dc47e944198b3e 0x251420c4ced8602 0x41c22f85688833) (w 0xb742a18ea9128a 0x37be06f899515ca 0x14ec06b8439003d 0x37da728c4d70a7a))) (q (q (w 0x84c4cf4df7849a 0x35624cfc24b05c6 0x6346268235132e 0xb5421f85429caf) (w 0x3c967dd8994887f 0x2982796c3b30019 0x35c18b4f7d96fa 0x3eee7548a5a9f23)) (q (w 0x1b8a779c2451de5 0x198482b4fbf853e 0x3f0637286e11d3e 0x1a9c7e2c61f05c1) (w 0xb827edc96d0a7e 0x150435384d71352 0x37dc74049a99bda 0x187c22282e11d03))))) (q (q (q (q (w 0x3bca4d4cec71352 0x114c251500f9d8e 0x7f2251c3ff0802 0x8dc15f41fd8316) (w 0x1f54251502785de 0x99c41544a38e0a 0x20c006426787b6 0x2d6e1748b5a9057)) (q (w 0x412e015856f1649 0x2d3a835c5dd1fc1 0x552838c4d10a9e 0x290283fc11b01ea) (w 0x90c19d4a4182a6 0x98c0138c7b0f3a 0x12fc08b803b09f6 0x20b2013cc831ad6))) (q (q (w 0x16223cec4d10a0a 0x1f544a384a10222 0x1b1a416c0170dfa 0x152470a508388ae) (w 0x10f42a3846ea10f 0x259400650898c86 0x7c0a88418a117 0x106432287648833)) (q (w 0x16e440344198966 0x190c0509088900f 0x5b65c9816ca113 0x15bc2b58fef0719) (w 0xc640b6841902a2 0x9f425990890dca 0x9146ba8eb282db 0x270c3728f930632)))) (q (q (q (w 0x22bc422884310ae 0xd941508c650d5e 0x9c2e084fa8833 0x1b940b68675097e) (w 0x270c50c86e10ce6 0x422420c8957118a 0x20b2013c5dd0966 0x160c0f1867508aa)) (q (w 0x1b1c36586e10ce6 0x2d2442b89c30ffe 0x2114421884d13e2 0x244c01388ff0d5a) (w 0xfc433c85dd11d2 0x3c5a013d06b0c02 0x9140b6ceb31722 0x20b601b88ac8833))) (q (q (w 0x10f4257855308dd 0x10645f749578c82 0x1b9452583191f26 0x25e432086da8833) (w 0x210c4e1841898cb 0x190405089570d5a 0x41ac30085dd004e 0x19400640279216)) (q (w 0xf1c2a6846e8833 0x255e321843d095e 0x1e76050879d0c01 0x1a941268cc90c45) (w 0x255c7638eb316d2 0x26a278bc6e50632 0x3aa476749a981ae 0x270c78b8fd69d9f)))))) (q (q (q (q (q (w 0x1abc422884310ae 0x1e7401b829b115e 0x41ac30085dd1226 0x31947ad479d804e) (w 0x255c3ce854f210e 0x1e76300906b004e 0x219446289a9115d 0x1abc4228857129e)) (q (w 0x2e4c4898ea90536 0x1e7431686410c8a 0x1774835802712ae 0xd0401740278c02) (w 0x9346f7479d867e 0x2da421e8ec69353 0x92c5f34c659bc2 0x16e47764be78b76))) (q (q (w 0x3c5e5f3800d1ddb 0x150a013c0271221 0x39cc017506b81ae 0x18926f7c24d1bde) (w 0x10f46f04e738d46 0x423607f859ea10f 0x3f6e06b89451fb6 0x423e45487611179)) (q (w 0x42462dc84451009 0x424e2dd90191f9d 0x13b2844c4b12111 0x3b1c759509589a2) (w 0x425e122833d1d67 0x2e4c2228ea918a5 0x134478b800d0c8a 0x8dc4564c5397ce)))) (q (q (q (w 0x4266553904e9e2f 0x426e763833f0715 0x1b6284ecb9317d5 0x224a84fc64d0616) (w 0x3c1c6b950a1897e 0x282c59080f92147 0x153c52b8e150da6 0x429e3c28268a14b)) (q (w 0x2a4629d8a910a7d 0x1d42854c4350919 0x83c16e50ab846e 0x1a1c8468a0aa15b) (w 0x42be1038694a11b 0x424a858c24b05c1 0xc7c06650b39726 0x90c0b182bf0586))) (q (q (w 0x92c7e940cd8002 0x1a5407786268487 0x9e013891481df 0x3f4e2a384ad0b31) (w 0x21cc43a87611111 0x243c7ff890aa16b 0x42de0e881789fff 0x9c48885dd1ffd)) (q (w 0x3ffe4028ece804f 0x231a013c0271229 0x134471650b9852e 0x42ee28684ec9c5b) (w 0x42f62a989790da9 0x3c1a85fc1c91bed 0x25ec36b50c1997e 0x43164aa85552187))))) (q (q (q (q (w 0x35ca820d0411189 0x300c64150c7a00a 0x38b60348e2c9807 0x22b2864c56d0dd9) (w 0x1bc2865c8c30ec2 0xba866cd9d1d4a 0x2382867c3571e3e 0x433c377508fa11e)) (q (w 0x3da442250cf965e 0x10a4869c6af21a3 0x2ca659486ee8853 0x135c40350d59db6) (w 0x435678f90d4900f 0x1bc286bc5b90019 0x189c221899d160a 0x436601381c90c4a))) (q (q (w 0x1bbc2bb8cbb005d 0x5fc1888f1f0dda 0x436e01390d9190a 0x15dc79a852b0da5) (w 0x436c78f86ed0dde 0x1bba79ac02721b2 0x433c01350d9933a 0x189435282e2a1b7)) (q (w 0x437e2ba90d8a1bb 0x15dc01783590851 0x9c78f86ed0dde 0x10a62ee90db0536) (w 0x3cd4214897d0da5 0x2262214c02721aa 0x1bb40134f3584d6 0x215c4a788a6a1b7)))) (q (q (q (w 0x211442b8865108a 0x438e356891321c3 0x438a872ce49005d 0x10a4320862d0bba) (w 0x439e5f3800c8853 0x433c21450e986aa 0x43540134429804e 0x43b60a8859ea1d7)) (q (w 0x26a214d0eb0851 0x2cdc44c50eb8276 0x434435650ef918a 0x43ce48985dd21e3) (w 0x43d64858eb111d1 0x22bc11b8d6b11d1 0x10a48528f390536 0x43ac43f50f3a1e6))) (q (q (w 0x43ae46288ff1132 0x9962e482650ea1 0x172287bc0090891 0x14b4294494b9296) (w 0x43e687a88d68a53 0x9c86d90df21e5 0x43ee214890ca1e7 0x8fc120807f18f5)) (q (w 0x172441f871d09fe 0x43f60ff8898907f 0xa3c0c6823d1081 0x256c425880f108a) (w 0x177435690fd1086 0xa3c0c6883e9083 0x367c44c483f8cda 0x286442088af107e)))))))) (q (q (q (q (q (q (q (w 0x212c421880f12b6 0x242c2ee86ad108a 0x43cc2148f3921f6 0x18b46524429804e) (w 0x215c3c88e01057e 0x2e4c80c483f85d2 0x10a621489109083 0x83c755852b1c29)) (q (w 0x3ffe2218ffe994b 0x41cc80cc24d0a51 0x314e4c6835518a6 0x320463e817b0771) (w 0x41ce1508a6d18d6 0x3da879c45f0a85 0x13644d440f78236 0x43ee1ab800d1353))) (q (q (w 0xf6c59b89971d0d 0x43fe1a586f2a1fb 0x440600d846d1521 0x2ea881c1230de9) (w 0x2312882c11d024e 0x3a3a883c8af05d2 0x110c4024e8f847a 0x185e2d38616900b)) (q (w 0x22d445489591165 0xb9c46549599162 0x442e65d835ca213 0x21c2886c2971189) (w 0x3bfa887c89314ce 0x2d4c36d4eff8056 0x232c6d08884a223 0x1122889c90511de)))) (q (q (q (w 0x2cdc44f51158036 0x368443951179196 0x368645688ab114e 0xba4700831b0f29) (w 0x19240e34795847a 0x1a820e3c97d0a5e 0x14be11b8c370e1e 0x228a88cccaf1d0d)) (q (w 0x22e447088cf21fa 0x446e7a48914a1fb 0x447646d866b11c5 0x13c27facff51155) (w 0x276c283902501ee 0x1c5207bc4d10a8a 0x215c3fd88691692 0x23fc87a87e3143a))) (q (q (w 0x436c2fd88d7115e 0x409673288c48e2b 0x20c88fc54b00d9 0x145405d80bd0b3a) (w 0xaa42fd801502a6 0x2c5c093902ca243 0x54c28a80bb0b42 0x16862fd8015055a)) (q (w 0x30a2816c76f0ed9 0x354c68551238a2a 0x448689085a09aa7 0x95463e85a904b1) (w 0x1f6c3bd876b1c16 0x23145f782931db2 0xbbc6a9887f2242 0x23a445784bf046e))))) (q (q (q (q (w 0x436c2fd871511ae 0x96407b8fc884b3 0x1bb448a891321b6 0x2dec54940f79216) (w 0x1b1a12cc90f121a 0x9842e5467d8cfa 0x28744068ed70a02 0x1c56046804e84c3)) (q (w 0x13442a2850709d9 0x448628586bc96f7 0x24524e6c9cd115d 0x198448a512580b2) (w 0x3de07b9038a24f 0x44a647787dd1109 0x243a895c46d0cad 0x27c1305127a24e))) (q (q (w 0xf6c44c895110d2 0x245489384bf0662 0x22bc47488d71132 0x3de37680f6813f) (w 0x243a130cf651171 0x32bc3964951939a 0x3a6c0158b16939b 0x32be28a8153055a)) (q (w 0x21c23f7c7ef1b99 0x288a438c2810532 0x42343694e9b897e 0x17fc7ad8a870a92) (w 0x17ec48740f781ee 0x137a07bd0db01ee 0x145c6144f659a5e 0x3dc33c9038a11b)))) (q (q (q (w 0x119c80d8a9081ef 0x152464889d31346 0x1c3c8084a91950e 0x1af4059851a9923) (w 0xa4c11b9128a023 0x436e45a88cb2212 0x2ca07bc6ed01ed 0x119434c510996e6)) (q (w 0x44a607b86ba8d33 0x13ea34cc46d0d31 0x305c433512d98f6 0x44c625f8cf3225f) (w 0x174687cd0f1db1 0x8dc4575133852a 0x25464a8890aa26b 0x1e1c76c86ed1229))) (q (q (w 0x231444c831b166e 0x44ca89bc8af1216 0x8dc376891517de 0x97447488c51072) (w 0x22bc894913705de 0x1e417783f6a26f 0x22bc44c887f11ae 0xaa465482ad1656)) (q (w 0x44a413e88e9226e 0x123c20d43f79f92 0xa2453c441b87a6 0x8dc8994a79847a) (w 0xd40ed512985d2 0xba418d8795057e 0x76e70088550f1e 0xba3cac7871895)))))) (q (q (q (q (q (w 0x374c1a5837b094e 0xdee28886c11ac6 0x4492361c5150d85 0x1bb404f437b86f6) (w 0x17844578899047a 0xdec4df88d7121e 0x3dc89b890b115e 0x27e48983f71f92)) (q (w 0x4b21bdc7a114f1 0x3bfc37a43f78202 0x2c3e5878f369897 0x8dc02e8295191d) (w 0xc84894429585ce 0x358e28a8c0a991f 0x8546e9c62d0d21 0x1e9442d836d1c02))) (q (q (w 0x26227e4c32105d2 0x29a24c4c05d0506 0x1e8441951299412 0x7b434847a199c6) (w 0x25f450586d52267 0x120477751378aaa 0x3e429f8b25005a 0x1b4c36b8a0b0c96)) (q (w 0x27c07b91371496 0x292e89b8e148903 0x120289bc5170d71 0x40e404f80f71496) (w 0x405444d409f8dda 0x3d0c610888481ef 0x292e79c87e88903 0x1ba2610cd411e6d)))) (q (q (q (w 0x171a7a1c3290cea 0x16120c7c665031e 0x4d48964665826a 0xc7c09a836ea02b) (w 0x8dc6a08ad686df 0x133e0fa84ce9a83 0x405a6dec3a31b79 0xb474142cf859e)) (q (w 0x405e24583e89d07 0x2f3a84ac54f2129 0x16ec5ee4bcf856a 0x109614d842497bb) (w 0x390a748c4d11d21 0x16dc5454e4389aa 0x135626a8eb6a25b 0x37f275bc12b1eb9))) (q (q (w 0x19343b24f5d9f3a 0x427600c909c9f3b 0x38da716c5511c59 0x17dc7564e37846e) (w 0x19b62d3866c9d5b 0x40a27b1c24b1ec5 0x1a8c20b502989ae 0x3d5e0958f56882f)) (q (w 0x63a81ac4eb2069 0x1b4476f418f8b56 0x3b7e0148f008da3 0x3d52762c1d11d89) (w 0x151c41d4f018b6e 0x33b61258cec9077 0x395a7aac33f1fb9 0x16843614e578526))))) (q (q (q (q (w 0x287e1ef8a1e8b43 0x88a39ec5070e79 0x3aec07242238dbe 0x3aee154903281cb) (w 0x1fba7edc0191fb5 0x37c6f747ef84fe 0x3f7636f90469bdf 0x6921e4c3c909d9)) (q (w 0x8f40ed41a59e4e 0x3d642308e8483b7 0x176c017820f0c56 0x15c4377812b1406) (w 0x3a16376856d0b66 0xfd220bc5b9082d 0x1b445bb43f58bc6 0x3b7e0958ede8da3))) (q (q (w 0x3924c4c2351311 0x1adc75d40e5800e 0x99e2f282669d77 0x3d6a1e4c4d10791) (w 0x16ac69450338dbe 0x69612581a49a53 0x138238cc6710e31 0xa4c12a504780be)) (q (w 0x44e638b86f700ae 0x2442548ca91148d 0x12fc6a0409f813e 0x24005824ea277) (w 0x44de2fd9136a27b 0x21fc68590ab0eed 0x342e11b82e7097e 0x1bbc1ac8a77111d)))) (q (q (q (w 0x342c0178875097e 0x1c8a685c5770aea 0x1c5c0fd81a907b2 0x6c461e85c91902) (w 0x1f04407870f04a6 0x17a414989c70ef2 0x1f8c3f387eb07b6 0x23fc87c88d70f92)) (q (w 0x22f20d4c23705ce 0x23a425f81a91d7a 0x23a46859137046e 0x44c449941a9813e) (w 0x6a401b41fb919e 0xa5443f41a9915e 0x1fca1ecc8e9118a 0x342e487889905ce))) (q (q (w 0x3af684685ff1819 0x6a41ec88c51a16 0x2454897902e8353 0x6a60d488ae87b3) (w 0x342e2ba85771651 0x44be4458a9b1149 0xda898ca691115 0x145c6be513f9a16)) (q (w 0x22ba8a0c2ad1afb 0x242c04f81a9227e 0x38543208fcc8353 0x76a7e6c5a51e72) (w 0x2c3c6bd809908a6 0x9fc682862d0f92 0x3ce446288991eb2 0x16a434e869b0b4a))))))) (q (q (q (q (q (q (w 0x1a420edc2ef0b56 0x23fa587c6971672 0x1bbc1ac891303b6 0x15d47e688af005e) (w 0x22620edc8e90aee 0xb9c4878e490fe6 0x76c457802f118a 0x3ce20edc5770aea)) (q (w 0x2ca40ed4b399946 0x76e7ad85750aee 0x242a594c2ef16fd 0x6a604f81a903b6) (w 0x22fc47a8e6511e5 0x231452f887e83b7 0x22f467988e29af7 0x44fe259868e9f9b))) (q (q (w 0x3f341ec91438bf6 0x219c75888650c5a 0x1d443f4876f10aa 0x12fc11b81fb0eda) (w 0x234452f888a83f7 0x7ee0fd81da87b3 0x1b411483451b6d 0x2f405d8083005e)) (q (w 0x14548a08015162e 0xfba036c153055a 0x2f628884b30026 0x12fc3b6876f21f1) (w 0x17ec46b43ef817a 0x1dbc75883ef14bf 0x8dc03684bf0eda 0x15b489281fb11d2)))) (q (q (q (w 0x2f20fdc56f0ad6 0x6a21f7c06d0bf6 0x30b20fdc09f03f6 0x44743734fcd8a22) (w 0x219c75888bd11c6 0x12fc3b687e90ede 0x8dc32088e91f9a 0x1b4c0fa830f01fe)) (q (w 0x33d2373c5490dae 0x1984375886f0e1e 0x22fc47a88ef0642 0x448c59b88a499eb) (w 0xf6611b88d107b2 0x445a892c2371af5 0x44948918bcf13ee 0x1ddc3c6886707b2))) (q (q (w 0x8dc3a886a10fd2 0x1b9c67a84bf19ea 0xf662a486d705ca 0x168c1c0c3810d79) (w 0x3ac446b46e78a22 0x1b9c25f876d0ede 0xf644e9846711d2 0x7ec2a486d30dae)) (q (w 0x27c0d4856d046e 0x35620fdc90b115e 0x20e43c383d98b86 0x244c4628c8f1f92) (w 0x1b0448a827d0d3a 0x244a2e1c5110bf6 0x40bc433885715ae 0x15b40ed85c3122a))))) (q (q (q (q (w 0x2fbc74d88d68b87 0x15b40ed85c3122a 0x231c732891c83b7 0x76e2b681db123e) (w 0x170e48a8fcd00b1 0x235a373ce151e71 0x27de34d890f15ce 0x247a2e1c9150b86)) (q (w 0x3fc37385c300b2 0x2a1c36981f5061e 0x76e2b681db0a92 0x354a1f7c3ef00b1) (w 0x244c46b887f05de 0x24541f789f700da 0x242c59c869d11d2 0x15b42b5856f03b6))) (q (q (w 0x27c0d481fb115e 0x6a665286ee813f 0x31ea0edc09f1221 0xc946e684fb0322) (w 0x1cd20c8c95b1432 0x15dc87241fb8276 0x20fc3c243ef8aea 0x226446282c7166e)) (q (w 0x1a742d28f391226 0x8cc7318b2a8b87 0x1cd628b887e8dcf 0x26a41fc80b1d0d) (w 0x4ec1448a790e82 0xa2628a8b168137 0x3a945978f610de1 0x1aac86781da8e83)))) (q (q (q (w 0x224c1e788f493ef 0x7521e7c8bf11e6 0x37bc4d584490016 0x8942b482e1020a) (w 0x14f42a1845f175e 0x2102479c02901ba 0x3812420c44320d6 0xc9c6044ae78b72)) (q (w 0xc645f34b39846a 0x145c20d4c098dca 0x13ec2c183b50bf6 0x28743ff8a9721f2) (w 0x21fc42d885f0fb6 0x231447f8d4914c2 0x323e48988e9097e 0x32961228e4d04f5))) (q (q (w 0x2e545728e4f009d 0x25e44cd4cf5849a 0x266e6ed85530aaa 0x323e35581db191e) (w 0x185a6a9c2252255 0x24345dc8b3b0862 0x2b2c5304431921e 0x245448588c5224e)) (q (w 0x13ec3818c7a8c2f 0x44ac16b86269677 0x26047ca8543044a 0x15d46ce8443135a) (w 0x398e222862a9c0b 0x3a6e0e790e90b72 0x43ec752c4450625 0x2cea7b0c0290aee)))))) (q (q (q (q (q (w 0x10c43b580250472 0x9650e890b1e72 0x10c606e90531ec1 0x3a6c12680df1b11) (w 0x10c46c4c02f1677 0x19940124e9b933a 0x217c576881b0ffe 0x243c486905510ba)) (q (w 0x206e7028e9a804b 0x2c4442d80251501 0x206c5dc890d129e 0x23fc48784bf05f2) (w 0x76c28f88e9118a 0x10c2012cc8f0d56 0x244a540c02f06ae 0x185c4894025804a))) (q (q (w 0x1b4a012cc8f004a 0x2a9c6734617a17a 0xd4c8468dc7154f 0x21fa588c183048a) (w 0x371e44c8ce79a7e 0x12746a785e11011 0x2c4455b48098cb2 0x2a64417880d0b8e)) (q (w 0x196440488d70bc6 0x242c46288ff121e 0x18b48628f39121a 0x323c35581db0c2e) (w 0xda43414b11804a 0x20bc3fd85890dd2 0x4dc2c2436990d2 0x18fc11d8c22826f)))) (q (q (q (w 0x1c7c38b88210dee 0xca411d90148c7f 0x18fc50b81df0362 0x1ffc387867f0936) (w 0x21ac436886f15da 0x13ec68e83dd0dc2 0x12fc3bd8a1d101a 0x8842f182930f92)) (q (w 0x10f48438fa083bf 0x9140b6897d15ce 0x2f9444c831903b2 0x28bc374862d121a) (w 0x19fc5498db31e86 0x77c417886906d2 0x243c3e485e30442 0x242c46288ff224e))) (q (q (w 0x1aac0ed88e9122a 0x323c58880250d8a 0x5b642b894e804b 0x224c31482351ab1) (w 0xd5c37841df8526 0xf6459c43698aee 0x9ca1ecc23504fe 0x2b940ea4629848a)) (q (w 0x3674218802e8c7f 0xedc75144319676 0x285e11c8c18905f 0x404a588c53305bd) (w 0x44ac4d24c2387ea 0x12fc3f049a58cae 0x24542f18f228fc3 0x43e2647c90b121e))))) (q (q (q (q (w 0x1ba46cec869143a 0x3816728800c8dd3 0x244c48685e32085 0x2daa751c90b118a) (w 0xab428d4e179c2e 0x260a7b0c6b91e87 0x80c3cb4f958886 0x161437086e50222)) (q (w 0x215c3fd88690d96 0x245464187e3143a 0x279475980710896 0x97419e82450552) (w 0x8d460d444b91fe 0x226448786610dc2 0x76c22589151216 0x23fc47489130d56))) (q (q (w 0x328c40d80251946 0x112e01286ab03b6 0xc640978a051f7d 0x1e5e1828387071e) (w 0x20346498c230901 0x3efc43487db143a 0x3da240c2ad097e 0x3efc2408869143a)) (q (w 0x1e5c15686d10632 0x112c48a84bf1c82 0x291c4be81ef02ae 0x9435581db1c82) (w 0x112c83788ff11d2 0x9435581db1c4e 0x245489386e082af 0x146a240c9c30897)))) (q (q (q (w 0x2b9c2fd800d0106 0xaa413a89bf137a 0xcf47598643210e 0x1aac0ed8025048a) (w 0x1fac3c68d288f2f 0x1c9c8a090f91dc2 0x1b845a2887f0cea 0xa0450f8c1b1a7e)) (q (w 0x12fc44c8915046a 0x55c3cb80250ceb 0x1e5e48588e911fe 0x1e5c4868e171229) (w 0xcf4154827500e2 0x1aac0ed8245004a 0x19d447f479791d2 0x940ab879711d2))) (q (q (w 0x1aac0ed90cf1216 0x55e6978a66804b 0x3f5233acd090d95 0x431430b47979622) (w 0x28160fa89a49037 0x602588c1f5062d 0x7c40c041f383e6 0x324e081806e9847)) (q (w 0x25e2538c27f14e1 0x2a0a684c6db08de 0x218c17a4aaf955e 0x243c48688d71526) (w 0x34be4628a4d11fe 0x14ec24685530975 0x150c72e853c8977 0x3976082806e9c2f))))))))) (q (q (q (q (q (q (q (q (w 0x1b927dfca611145 0x335a539ca7320ae 0x42b41704cd78496 0x3f36352827a9f93) (w 0x3280ac6d11c81 0x6432b504399ae 0xd145b250558036 0x3a8c48743458452)) (q (w 0x14540aa4b659eee 0x268c2cf8599208a 0x3904184897908ce 0x185e2a48a870c2e) (w 0x26ac825801b062d 0xb740428945203e 0x32941718ae51352 0x374014824506a2))) (q (q (w 0xa40158ea49d47 0x26a4829800ca03f 0x19d2835d01f01ba 0x166a837c23504fe) (w 0x4740158f1919ee 0x3b1676282e099ef 0x3fe47d682ab1b51 0x110c77a4f198d4e)) (q (w 0x3406f89a90a86 0x3eb61228ae719ae 0x25b27c3cf870dc5 0x110c4d64ff9928a) (w 0x243a856c02f210f 0x245448588d71882 0x17fc35c4c4191d2 0x82401750bd8a2a)))) (q (q (q (w 0xaa42c7838d0c52 0xa222c7c9bd067a 0x40a2144c2ad02a6 0x7047024dcf9b9e) (w 0x2e1a702c9950396 0x41fc0aa853d01fe 0x82c34b4b878b3e 0x3814675853ca053)) (q (w 0x43164a28e5099d7 0x439635c858d0d2d 0xb6a874c58d0d71 0x43ee11681e703da) (w 0x9488bc5150d71 0x45162558eeea257 0x942af8ea3005e 0xabc35d51479882))) (q (q (w 0x2dc2895d12b228e 0x2e1c34a81a1099e 0xbc04484ab04f6 0x9148918ea321f6) (w 0x43ee012855f1352 0x19ac8a3c4bf1399 0x452679c905720c6 0x3e0c8a48f491c39)) (q (w 0x16744a28ae50466 0x244c2ee85150292 0x942af906b01ba 0x1a54230904a8293) (w 0x1af42cb85952036 0x524157808b025a 0x41ac48a88d711d2 0x43ec4d4912b01ba))))) (q (q (q (q (w 0x3104012855f056e 0x16567ed8b928293 0xbc7edc3eb06ed 0x269e5c789a70016) (w 0x418c4628e571131 0x3e0c70e4e57a0ae 0x166272bce571e92 0x395a5c3cb870a2a)) (q (w 0x9415b86950b2a 0x3ea60128fa91226 0x8b40f681e705bd 0x395a0a4c0dd0292) (w 0x7bc0f681e7141e 0x24540a48fa9045a 0x44ac2ee90fb1226 0x94620855f056e))) (q (q (w 0x2c341d683ea8293 0x167c299853106ee 0x2c441bbc15505c2 0x9142ca8d13134e) (w 0x12ac2af8ea32246 0x640f38376875b 0xeb434a822d03da 0x448c751802f0956)) (q (w 0xdde012855f048a 0x1a541d6c5951e45 0x395e48a85dd004a 0x412c29e89ab1ce5) (w 0x26ae06e8995208a 0x3ea646284bf1671 0x22647d4906f117d 0x105c170805105ca)))) (q (q (q (w 0x72431285a50d4a 0x26ac4a28f231226 0x3742ee84b10d0e 0x24540a48361024e) (w 0x157c15b912b06ee 0x3c8a20bcc41004a 0x79c17086a50c4a 0x395c4a281ef03da)) (q (w 0x37408e84170b3e 0x17741bb8361122a 0x9462082b72256 0x37bc00641498292) (w 0x105e06b8b1086ef 0x82416d82e30d22 0x26a4044827b041a 0x157c1229123069e))) (q (q (w 0x25145c349ab8052 0xa434b820b044e 0x2f9c403800c9bdf 0x2c445b881a29caf) (w 0x7c11386910426 0x33ae7028ceb01ae 0x33ac702c5930d71 0x37bc25889ab0abe)) (q (w 0x16ec7b14ceb804a 0x201c322800d0302 0x3ea27b1c029005a 0x13644b650459e72) (w 0x2e4c3228f630a96 0x3d8c82288e89ec7 0x82c10886911132 0x37bc25883d119d6)))))) (q (q (q (q (q (w 0x310401289ab122a 0x26ae0a4802d07da 0x2dc416d82450345 0x89c34a8213099e) (w 0xa45c389450382 0x1b2c7a6885a8347 0x83416d82e5122a 0x448c489808904f6)) (q (w 0x26a40a48029048a 0x3c7462080250abe 0x26a40d18f6d1cae 0xfb462080250abe) (w 0x26ac2ee8149005a 0x24541d68ef08347 0x1e540ef43ad869e 0x16947d488eb117e))) (q (q (w 0x1a1c44c8f230c4a 0x83c4898915075a 0x26ac2ee81a3069e 0x52462080250abe) (w 0x35c7868e568347 0xeb63218b9307a2 0x1a94353824b1e59 0x118423582db1bee)) (q (w 0xeb468986551622 0x1a5c3478207044e 0x437406f8e5687a3 0x73c84483ad17f6) (w 0xb8c20b8694875b 0x9ec106820905b6 0x448c6e790991786 0xa4016855f048a)))) (q (q (q (w 0x24547a78a72882f 0x17741d684170f2b 0x3104012855f07a2 0x68c0a4802d07da) (w 0x238c509888a87a3 0x9ec0c18a7b123e 0x448c6e790991786 0xa40168025048a)) (q (w 0xeb43ca8f390292 0x123c2c686b90bba 0xfb4620802507a2 0xf460d18149005a) (w 0x105e3728a270d91 0x3e122c6d0e50049 0x77c45f47958c5a 0x16947d441df91d6))) (q (q (w 0x22640ef8f4d0c4a 0x219c3c388570f2a 0x16342ee86e510d2 0x82c1078913122a) (w 0x68c1e88319069e 0x52462080250abe 0x68e2f4890a8293 0xbc25585950d1d)) (q (w 0x3f6a0efc2b720d6 0x19541e8ce51086a 0x1a5c347822b128a 0x22c5af802f0956) (w 0x26fc15b89a903be 0x77e012855f0d86 0x27941398da91c99 0x163612282a92246))))) (q (q (q (q (w 0xadc420906b005d 0x422475986a50d4e 0x16842b782888cab 0x544854801e8b43) (w 0x2514728859f07d6 0xf423cac4ab0eca 0x451a1e8c01d0a8e 0x3ce446b890b2236)) (q (w 0x3b1c16d823311d2 0x1e5468989a707a2 0x26a40458b5f005e 0x163432a85a1056e) (w 0x52400a81df0bba 0x77e62080250abe 0x25142cf83830d75 0x403444c43d18456))) (q (q (w 0x20342c6c8d71216 0x12fc11a89cc8b43 0x235c79c88991216 0x426c2cb86b88cab) (w 0x165e1148b830d2e 0x163c4f289a90111 0xb444c148418552 0x3d2432a49838396)) (q (w 0x17741d68655922a 0x210447483ed0b2e 0xb4014806d0abe 0x31040a481df004a) (w 0x68e0d188d680db 0x8ac1be89450b3d 0x77e255856b0d2e 0x1e521d6c1a30ca9)))) (q (q (q (w 0x23a425583ad0b2a 0xcf419f802f056e 0x3104012806d0682 0x1b6355809f0292) (w 0x260a0a4c24d1419 0x41aa1d6c9450892 0x324c7e445958ade 0x19562b78ea28b2f)) (q (w 0x185a3cac4a70b35 0x3a2c0d24841856e 0x5bc18b859b02e6 0x41fc0d08b7102d2) (w 0x224652827b01ae 0xbc2b584a71352 0x91489188410caa 0xb945b241a58a22))) (q (q (w 0x25e4256875c8cab 0x14442a486d70612 0x37c78c90429307 0x9140e78ae705c6) (w 0xb6a4d3c029005a 0x91413d820d0caa 0x2a9c0444655934e 0x448c4c189a70caa)) (q (w 0x9403681a50052 0x69440d8c8e834b 0x269e6fe90e68cab 0x1e1c46283d91215) (w 0x22644898fc110d2 0x26ae4748915097e 0x26020d2c1a50caa 0x19567d68443135a))))))) (q (q (q (q (q (q (w 0x3ddc14f8f871225 0x284e8918024941b 0xd441a78655005d 0x283650689148cab) (w 0x260c017856b0caa 0x1b41a8834f1426 0x19560d28319004a 0x26e24c1ce811f91)) (q (w 0x289e11a8a13831a 0x195632a881b1355 0x15043518f671301 0x25e416584610302) (w 0x1b5c3698841060e 0xc6432a8a0d0a92 0x2a620d2c025034a 0x40a41b046558bc6))) (q (q (w 0x14444fa81a49083 0x1b1a0d2c02500da 0x23a4489887f2252 0x2b6c156862d1357) (w 0x3acc5b4800d0d7a 0x40544d48fd31d8e 0x9403681a50a22 0x524632908a93eb)) (q (w 0x12b42358d4c941b 0x32256ceb315ce 0x12b4352824b1cc6 0x52435e82ad0026) (w 0x15ac01781cf141a 0x144480a859513ea 0x12b60d2802500da 0x3ddc35e82ad1355)))) (q (q (q (w 0x1b42889015095a 0x3e62256c1a5004a 0xcfc017856b094e 0x1b428884ad0682) (w 0x32a2256c025034a 0x45042fd80bd0ad6 0x9403681a5095a 0x3e42012c6ab013e)) (q (w 0x267c16d82e303da 0x151c4b6406d8496 0x215c810409f803a 0x447446c40bd90ce) (w 0x138402e887e834b 0x964fb8024895b 0x174a2a3c4870ba5 0x33f447445958752))) (q (q (w 0x245460d8a2e92db 0x231444c88e911fe 0x26ae32486da933f 0x1aa429d859512e9) (w 0x2264571887e93eb 0x7243cb49f7922a 0x25e44be855512aa 0x12fc4fb47978aa6)) (q (w 0x24524fbc8e9118a 0x4192506c90d20f2 0x28be2ed8e6702de 0x135c1f48a7b801a) (w 0x944ca8b4f0d4e 0x6640b7906695b7 0x2d3e0068ae38baa 0x17e44fa86a709ae))))) (q (q (q (q (w 0x27d6012899515b6 0x8cc5868a0d133d 0x1e5c4be8e8b0d52 0x26545e5499f93ea) (w 0x2a145e549f5804a 0x2b6e2d989f50aa6 0x399a4cfc025133e 0x25d453d4b5f87d2)) (q (w 0x38f48084a7b804a 0x2dcc00a8bbd13ee 0x641198d391e1e 0x394458686a90a7a) (w 0x26a40128a7b09ae 0x135c29d49f7933e 0x27de4fb83e90752 0x174c1f18975169d))) (q (q (w 0x26a401289f70bf2 0x41ac82449f7933e 0x354c83d802514f7 0x26a45e5899f13ee) (w 0x269a4cfc025133e 0x34bc48a49a7932a 0x123423386d293ef 0x176c5b88979086a)) (q (w 0x267c4ca8025001a 0xc1c1688e18969f 0x8d45594b738dae 0x2d4c6978bf11132) (w 0x66c35d827d122a 0x2dca5c3c5d50306 0x342429f8b870ba2 0xf345a78ee9090e)))) (q (q (q (w 0x269c4ca8975001a 0x14ea5a7c025133e 0xb401584d70782 0x2d3c4d3907a96e7) (w 0x354a5a7c99f16e6 0x12ea3cbcba50f2e 0x1aa44ba83e70782 0xb4015897d1d16)) (q (w 0x2d3c3cb907b004a 0x41ea1e0c99f004a 0x9fc55944bb8f2e 0x8843f74797918a) (w 0x226411a8796969f 0x23fc60d8f928f2f 0x17e451f4b7391d2 0xb401580250782))) (q (q (w 0x2b944be43c1933e 0x3406f89a9132a 0xf0435285b50b6e 0x120c2e943c1804a) (w 0x17545b88ec708de 0x269c720907a88df 0x354c53d499f8782 0x267c01283c1202a)) (q (w 0x29ee80a907a934f 0x924d3c9a70782 0xf9c4a64b879796 0x2e961f2841e929b) (w 0x2e1c4cf84bb134d 0x941e090151352 0x12ee2fa85d28783 0x31242e9499f804a)))))) (q (q (q (q (q (w 0x82434c49a78a76 0x150c06b85d50ad2 0x269c4cf83a90626 0x942fa800d09ae) (w 0x2b8a34cc99b1352 0x17d434c899f8496 0x8a45874699804a 0x228c70984fa97e3)) (q (w 0x28744b64bfb919e 0x24545fd86cb10b6 0xb941e986a9097a 0x1a5c1bf86ba97f7) (w 0x92c0cd8b7117f6 0x174c1f38483001a 0x17d45e586990baa 0xf044cd89a9004a))) (q (q (w 0x1a6626c904e8783 0xea46bb82110bb5 0x2c3416a8543001a 0x1a644bf86990d52) (w 0x1b6c4b782e097f7 0x92c55d81c703a2 0x23445a788a4838f 0xb841728797125a)) (q (w 0x3bd418c818302de 0x941e08bfb0496 0x1754501834101ba 0x14fa4b7c3c1004a) (w 0xb844bc85531346 0x399c2ed80dd02de 0x92c4b785f907d2 0x9434c8bfb0016)))) (q (q (q (w 0x2aee0128adb0782 0xdda56dca030ba9 0x354c2b48f59020a 0x150c29e845f088a) (w 0x25921bbcabb0782 0xb5c0068dfd1aa6 0x2aec1e0837701be 0xdde55d907b1302)) (q (w 0x357a4b2cfbf111d 0x23cc0178e7103e6 0x3b120f9c24b004a 0x7cc5af8b4f81ba) (w 0x2c0038abb03a2 0x25bc2fc83770496 0x1e7455d907b004a 0x43cc54243778782))) (q (q (w 0x2e1c4fa80df12df 0x941bb86a30b66 0x1aa421f800c86ef 0xf041bb89810d32) (w 0x27d60e282e0887f 0x92c2a9897d12f2 0x2aee243912c950b 0x17e44fbca0d13ed)) (q (w 0xd840cd85d516bf 0x71c1bb802d0056 0x10fc012824b0d52 0x14c454241c78782) (w 0x92c35481c71c82 0x3c9c01241c7887e 0x421c83d4b878496 0x71e1bb843f038e))))) (q (q (q (q (w 0x138464c8ba30fad 0x245447484bf11d2 0x1764138804f00a2 0xd845af843f8632) (w 0x25e46fb8b8f16ee 0x1a94016802b0782 0x121c4ca845f0b66 0x16d400680df0a86)) (q (w 0x71c35180250b6e 0x41c6fb4b5f86ee 0x8942b4c56903aa 0x26542a1845f16be) (w 0x16dc2d9800d01be 0xb40e386a30b6a 0x24520e3c02506ee 0x23cc119837796e6))) (q (q (w 0x17d456d834106a2 0x71c4cd83c1004a 0x150c1f38f9e91e7 0x23cc5afc5470ba6) (w 0x940e385f51302 0x2dce6c386e291e7 0x233c27d8aab1b99 0x12f448a84171146)) (q (w 0xb841a081f305ca 0x2b6c77a81830c5a 0x17541e9862501ae 0x28ac0e88bdd210e) (w 0x942fa83c10632 0x23cc12581c71336 0x2e8e00d8bac83e7 0x1752592cbaf164a)))) (q (q (q (w 0x7cc59282e102de 0x17d456d834101ba 0x71c4cd824b004a 0x146a0f9c8f30782) (w 0xdd436082e12212 0x23c34b837d06f2 0x5bc774801506c2 0x175451f85d30336)) (q (w 0x92c5da81f30056 0xf0447980070016 0x23e01281c70bea 0x7ce06f896f1329) (w 0x89401684350ad1 0x37c4ca81f30a86 0x1a8c2db85b31796 0x940e3899b011e))) (q (q (w 0x71e80f9060811f 0xdf600684451079 0x42fc01784cf1abd 0x3fe40e3837d132a) (w 0x940478617013e 0x71e5c3809f9302 0x92c5f38b4f15b5 0x262443f437d83a2)) (q (w 0x2d21e0c8e91132 0xf0428a8cf7223e 0x4740938319002a 0x24545b988988783) (w 0xdf40e34569918a 0xf020e3c025013e 0x1c06e82e105ca 0x2f9c77a81d10496)))))))) (q (q (q (q (q (q (q (w 0x23c04f81c70bf2 0x17e41f48e67004a 0x27c003800b038e 0xb3c354409f804a) (w 0x824327817f03ee 0x94a0e3c1c10052 0xdf6365885b0ef6 0x150c0e385d50049)) (q (w 0x269c1d489450626 0x26042e981f3001a 0x27c0478617004a 0x15a47d58e9e838f) (w 0x1b2c42e8aed141a 0x1aa412283c19226 0x27c7bb85dd05ca 0xb7a360c08f0c2e))) (q (q (w 0x25146bb81c11976 0x193c2a1853d0752 0x7cc006817f0c2e 0x7dc1d48eb891e7) (w 0x19fa4b7ce510a76 0x1b1c42e8aed141a 0x227c1438d80964b 0x1c3c5928e9f1196)) (q (w 0x1b1c0fb8861042a 0xb64017896f128a 0x91448988f301ba 0x3ddc2ee86c10d52) (w 0x340e3817f0c9e 0x185c012809f03e6 0x403c47941c7811e 0x41a4180802f01ba)))) (q (q (q (w 0x340e390c5003a 0x9432781f302fe 0x26040478617013e 0x244c5068568838f) (w 0x2b8c66982878632 0x174c1f4824b000e 0x71c04f86170016 0x176a2b4c025011e)) (q (w 0x44b414346c182d2 0x185c1258007145e 0x17e41f4809f011e 0x71c00580250ad2) (w 0x1ae428883e8813f 0x28ba2b4c5d3050f 0x92c00580070682 0x23cc3608e7091e7))) (q (q (w 0x27c2b485f907d2 0x23c01281c70016 0x7243228624813f 0x71c8628286838f) (w 0x27a143c5f51456 0x1a5a2b4c0250976 0x1b062fa82271c0a 0x1b0418983a90ad1)) (q (w 0x7cc00690c5134e 0x27c2fa82871302 0xaba143c08f004a 0x5bc17082e306e6) (w 0x14541f485d71512 0x37435d86b90a22 0x2c1258bb5005e 0x9404f85f5050e))))) (q (q (q (q (w 0x251429d409f811e 0x421c22188051302 0x15a689888f4850f 0x174a360cb0d033d) (w 0x26045af48f387ce 0x2c0247ac025013e 0x23d432780a1129a 0x260404782870c2e)) (q (w 0x2e9247ac025013e 0x2e1c47a494d894e 0x166c058801292df 0xf9425386bf0842) (w 0x3ddc1e040b18a22 0x2c41e0ca4d05ca 0xd841718b710a62 0x185c2ea819b02de))) (q (q (w 0x27c143802d0056 0x92c0058025011e 0x90a058c96f11ea 0xb841b081f10336) (w 0x251429881c51d16 0xf045b841f18496 0x14e4252801e8487 0xb6c16e81c501ae)) (q (w 0x121c2ed43c18496 0x308c0bc82d10a7e 0x92c1b082430782 0x193c005905d0bf2) (w 0x7c430b82870162 0xac01688f512de 0x90e012808f013e 0x18a489684831d75)))) (q (q (q (w 0x2f437144218336 0x24b46cc88d0817b 0x28344898f77017a 0x35c2108319017b) (w 0x185c1218abb0a7e 0x7c405885dd050e 0xac01688f512de 0x2c6012808f013e)) (q (w 0x11ba0f8c4350949 0x5a42a38ced128a 0x7c400f42438baa 0x7dc170894501ae) (w 0x193c121837306f2 0x5a40b78511079a 0x942ea86bb0d72 0x25120b4c24b0016))) (q (q (w 0x3b1c1e042439d16 0x222a0f8c24303e2 0x21fa121c8a51066 0x1e1c1b9c8991066) (w 0x1b8c1e6c8690783 0xa244878915192e 0x540f88319067a 0x5a42fc905d0c9e)) (q (w 0x23d4005896f0162 0x27c143802b0c2e 0x41fa058c025011e 0x166429f851507a2) (w 0x1a3c0f789450b3e 0x17d425585470d2e 0x23c012809f0162 0x176413786ba813f)))))) (q (q (q (q (q (w 0x2c42ee80bc8163 0x150c18c8361090e 0xb400680df1352 0x16dc2da86a30056) (w 0x185c012809f0b66 0x7cc5e540b1811e 0x16cc35180b1017b 0x1c52058c025013e)) (q (w 0x253400a8caf00de 0x265419e854b149e 0xac00680df1352 0x2c405e8617004a) (w 0x16dc2da86a50d46 0x23c012809f0b66 0x17d401691448163 0x2f62d986a3017a))) (q (q (w 0x5a600681df1351 0x2f40b481f30019 0x16dc2d980b10bea 0x185c04f86a30b6a) (w 0x381a047c025011e 0x1a9c4c085350336 0x38c204fc02d0056 0x3b0404f86a9161a)) (q (w 0x27e0478025005a 0x2154058c9c320e9 0x5a610485d4817b 0x73c31581491991) (w 0x7ce31f82e283e3 0x4ac67a428792ea 0x354c31143d18252 0x3422284219996)))) (q (q (q (w 0x1b22237c0dd07a2 0x260a05ec913017a 0x18ac29b8445140a 0x41f4252cd5f039e) (w 0x9404f808f20ee 0x27c2bf808e8a63 0x14e476f90228a73 0xba29cc531011e)) (q (w 0x14c429c84a508de 0x3dfc012809f011e 0x14c64c0846f804a 0x17e429cc3e917bd) (w 0xbc0e582e315b6 0xb8c0b78d468a8f 0x14d429885470256 0x9423786a709ae))) (q (q (w 0x1502237c09f011e 0x2a1c4bc82cf0872 0x1aa4006857f0a92 0xdda167c08f0d32) (w 0x2c3411982cf0ade 0x11bc04f808f0d52 0x28ba167c69912fe 0x151c0958ae31a8a)) (q (w 0x2c1258f270a6a 0x9404f8699059e 0x122c2e9409f811e 0x15fc0b490e4859f) (w 0xdde2fa82cf005e 0x27a237ce33119d 0x355a298c0250976 0x332c1128baf03aa))))) (q (q (q (q (w 0xf4400685310752 0xddc014856f01ba 0x27c4c0899b011e 0x7c40174377804a) (w 0x428427d41f195b6 0x14c470d846e8a63 0x233a2a5c7850fc6 0x215c4b286c7144a)) (q (w 0x1b1c237454b8a96 0x1e1c50e88570a62 0x11be2a5886910ce 0x14c646783271145) (w 0x253a1e7c46f079d 0x234449984fb16fa 0x2e5412283cf203a 0x332c3118baf0c5a))) (q (q (w 0x15bc1e8800d088a 0x3c4c0c180d703e2 0x28ac0e385d507a6 0xb3c4cd898106ee) (w 0x94047809f0bea 0xbc0958ae283e3 0xb3c0f8824b176a 0x23c012809f0bea)) (q (w 0xbc5428962813f 0x390419e833f0a5a 0x23c012907b202a 0x1b0476041f1813e) (w 0x12940178ca3094a 0x23c04f81f11946 0x9425290ad004a 0x27c0f88ca3011e)))) (q (q (q (w 0x15ac2a38980867f 0x14d426b86a7004a 0x34843857e86ef 0xcfc26b84d906ee) (w 0x27a0f8c08f03e2 0x23c0f8812b14f6 0xdde0f381d4867f 0x27c09590150841)) (q (w 0x111404781f10ade 0x2b3c37043cf867e 0x10f44d2862287a3 0x341268eb315ca) (w 0xcfc8299015079e 0x7c404f812b01ba 0x1f6455a43cf811e 0x414c4c083ce8843))) (q (q (w 0x7c406e812b067e 0x164484d41f1811e 0xcfe11486971706 0xb3c2bf82cf20fa) (w 0x940f885f5011e 0x2ed401743cf813e 0x28047a186ba88df 0x2c0cf85d707c6)) (q (w 0xa414344a58bea 0x1294167899f050f 0x37409585f5161a 0xf3c014808f0ade) (w 0x27e012809f03e2 0x2c3404f90531af1 0x17d409580dd0052 0x23c1e7802503e2))))))) (q (q (q (w 0x1a9c5718980813f 0xb3c1e7812b013e 0x23c01281f10bea 0x341068148813f) (w 0x7c6598802f0bb2 0x23c2b58dad07d2 0x9404f85b70b6a 0x7cc21f8360879f)) (q (w 0x7c4016800d01be 0x16dc2da86a50d46 0x7c6012809f0b66 0xf3c0f8848b0afd) (w 0x268c6f641f1811e 0x12962a48979087f 0xb942528f770179 0x3f24012809f0b66))) (w 0x1a945e580df005e 0x23c2b58025013e 0x17b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(8,213310087823369),(11,224855228514332),(18,136904634491092),(19,1144050660432199899),(27,17047486523),(34,106663500800151),(38,128658296758419),(44,16107167803),(51,959373384130732181),(54,5111709500124192059059565053132963),(58,93696436745360302324047897),(71,9372067507812156735675),(73,12988048112296506105877),(75,96718677692073663307112473),(76,68723436617764),(77,3578961116714716307476),(79,9372067510011179991227),(80,129758010237125),(82,8117526774614708134039),(88,15238154651146542121142),(92,614085967153767343927411785876),(94,42208039780441617245596064843581276318),(102,6369374840932010755901634401034268),(108,873801142920011931),(114,76472601789873624123146395),(119,596758434229889189845826666666),(120,106389051123233978017218590),(123,12618608874397388030034),(136,210015244001311),(140,15347970310097510547478),(153,279803768318201326599965736985),(155,193520556285977),(160,9150666051479267770566),(164,986392784549527699),(171,441399498229825561),(176,3390116213350489841147795270474884646747602952),(180,1044962122311016623),(182,229256563884097),(199,13208377720715449065507),(200,1022569605315137979920622665746),(202,12618824985600273399832),(209,15436677225),(210,9371999958214516793416),(212,77078356138430624700260527),(213,13577312605488510795813),(214,139103993340097),(216,169329153163309),(218,69826572197947),(221,1039901975123070872919157989426),(227,1085496717980688557),(230,1058459173606678686),(237,1035948325047058552),(238,96725429056287803458338861),(239,72846340934461935582716095),(242,29017208394613598349262876),(248,5152348606011197859592332817948830),(249,70729171052474814881349786),(253,209463475183641),(254,89464348038155290508910600),(255,17114341559),(256,115463853326510728799469615),(258,130870278536229392593797158),(268,13577375657532292988975),(269,23576857680345389659832348),(270,14315105791298295660616),(273,136347965186107),(274,1135030266232471725),(289,11438125340071033815102),(300,131957099847805),(304,76171182108810498486485116),(306,8377521562812139998024433421180951),(307,886468435750516846048680861751),(316,8486358059002946240662),(323,70729318639943150436868250),(324,75263934175138629668774024),(330,46733606739993),(335,1080992568865448047),(337,864791194214801465),(338,100065759666233),(347,123710025195694),(355,105565599031351),(359,1044962122311393487),(374,1121520016569147575),(378,111225344864159682557190209),(392,138551351550138),(393,67103463590368790980288686),(394,37056611910404247012571990770710708360),(402,170428664832031),(406,1765453939111059511),(409,136902151184438),(410,210015244214303),(415,72846340934464133666398383),(418,596754805902723687135543804056),(419,113262651236535),(431,579413671530262612657850040474),(433,105565600006207),(436,140202430914719),(439,36573585004459797275672607),(440,23019364460),(441,170436517363774),(443,1053939631262097570),(445,1445691218473705497),(446,562982942528651300),(448,1121515067424612513),(456,12175729348854992699467),(459,4464580473188065361940),(470,318541684417737648718920439977244773154987),(476,2454382035424650360955649030078492),(479,812186592599899358982828531720),(480,231459412705342),(484,70730757621106484413374650),(486,210568691777598),(487,628948804149546870843022729374),(488,69827377872956),(492,93696437056135067039440951),(503,140202699612343),(506,1612350796187099191),(507,67103537305263849730162838),(513,12101532530700077006873),(520,767586904140674781940600422438),(523,572025879401054268),(524,959373384130699413),(525,8560262138234816569415),(527,9187518994583979081924),(528,187474316632137),(530,169332911136788),(532,1117025214377279707),(536,9408974513905283350715),(543,9335043413625336717459),(549,210023768522855),(556,15200603549482059644996),(557,131956429430987),(558,855786745148760218),(567,1044962120968724638),(575,15938482319629830668358),(576,227066198753383),(589,193521630584909),(593,54500619714577705045194296600331272200),(594,9335065931622399828115),(598,186927177965650),(605,1121528813870399686),(609,216059739791394),(610,15386372533259505950771),(614,218259165700130),(615,15906611389),(618,990909029500002451),(621,119860996235427),(626,11437233557518980341782),(636,136904298897592),(660,67405768890801585246396594),(663,4169405558506180296763),(664,9298023804342151118911),(668,8523323613541234499747),(687,139104395993275),(692,1531363525511020670),(700,139653010940122),(702,139653010940079),(707,235851754373152),(709,25502392365),(710,1612415123859095650),(711,616562149869648404303962366110),(714,1044962122311229635),(715,64079968323595864907120789),(720,1896141900383436898),(728,12654718649889257062408),(737,623991300118846993624334098491),(761,8892393620597372362925),(788,855786745887121574),(807,138554573168874),(808,8670987632625430446250),(810,13577312605488510984257),(818,193520556580895),(822,1612347497450889263),(825,210015244574799),(826,562982942528651284),(830,4612194985665668907088),(832,4612095892726682681364),(834,13577312604388730732609),(848,237501088940082),(865,1121523865665151129),(871,207266331328572),(872,9335174019113236807867),(878,229254751731747),(883,9187347847901527457843),(884,8486457146987082793022),(891,213859441066002),(892,846779546229620799),(893,216058464321554),(894,216059135492124),(895,218257487577106),(896,222655534088210),(897,22951403539),(898,224855362748446),(899,4169446102448839516210),(900,194071923327032),(901,3481897),(902,3514709),(903,3547457),(904,23019135008),(905,139103322153148),(907,213310356422684),(908,14020097521898861977630),(909,217708402933788),(910,1878059875398467634),(911,222656205258780),(912,126941195826498353548836900),(913,213860246470686),(914,869299194036461723),(915,217708537167902),(916,14905446649199556313122),(917,233103042428978),(918,13208364209916567371849),(920,3219733),(921,3252501),(922,136903761928216),(923,3186967),(925,3252503),(926,76473745650161622579617944),(927,3350807),(928,1148538315328676014),(929,3449113),(930,3514649),(931,3547417),(932,3186971),(933,3219739),(935,10441334570166161858626),(936,227055728476210),(939,1013430327178862740),(940,3252519),(941,544982288182951961),(942,68010194893607204887429272),(943,25703718971),(944,208915598417979),(945,136903493353625),(946,1085497266528592045),(948,8855473088856519991360),(949,231453774987314),(950,235302065684530),(951,3514711),(952,1085495065357295713),(954,1387163115082678308),(956,3416373),(957,3449141),(958,13577348635934931419201),(960,3547445),(961,136905372786872),(963,3449143),(966,3547447),(967,3383611),(968,3416379),(970,68010268698602297288630432),(971,105565331120166),(973,23576414949485369715179550),(974,113262651236539),(975,1139516821147672730),(976,3578961118364252430361),(981,8634112169872106864802),(982,3383643),(984,3252549),(986,2679109),(988,3252551),(992,3481929),(993,3514697),(994,3187019),(995,3219787),(996,53332018733085),(998,3514715),(999,3416411),(1004,2892117),(1005,3449173),(1006,382838957433831449),(1008,5704826900),(1010,190221619208218),(1012,229254751731762),(1014,3219821),(1015,2398355985748178894886),(1017,4169428067158132744247),(1018,13020618931),(1023,3514721),(1024,11806353092076122800153),(1026,1058470171944542381),(1027,1058466322244468931),(1028,4169450608248899772489),(1030,3449191),(1031,3481959),(1033,13245014476742516326422),(1034,23576414872910430543773720),(1035,37783101322572609528234026),(1036,3416427),(1037,139103993290939),(1039,2398346977999168340010),(1042,3187055),(1043,1121523314298650777),(1044,1022576859977044981695614959646),(1045,873798943896707223),(1046,139653010636896),(1047,7971749570991784171571391741788178),(1048,3023201),(1049,170428463505433),(1050,1008921229187940551),(1051,8670987650769654341845),(1052,136901613240344),(1053,596755109167353903600436232380),(1054,9298240006267967471818),(1055,15348154993968935387191),(1056,628946386297831065546191716510),(1059,66526963499040),(1060,8892199941622730186912),(1064,9150666051479267909798),(1065,9298240006267094999235),(1067,3416445),(1068,1062978719843754157),(1073,3137905),(1074,208915598770235),(1080,12215058489),(1138,12618527811805132292154),(1144,128656149364835),(1145,1044962122311262403),(1170,108208159095515029616263292),(1176,1144050660901601400),(1178,112161730027669),(1179,136355549855849),(1180,105565331071033),(1181,206716307120231),(1182,1693419987928932408),(1183,129758144274627),(1184,4464580494080531169330),(1185,3121461),(1186,123709890977964),(1187,215509513912350),(1188,2877989338365145890834),(1189,59485062437019034739545715265859993618),(1191,208915598770241),(1192,8855473088860479996029),(1193,9408897944465281007823),(1194,139104127639708),(1195,8892389109851255054537),(1196,72544183289042124493758522),(1197,3383607),(1198,193530154451144),(1199,66498779238544706291056787),(1200,2804202360970796040210),(1203,1751946988720766997),(1204,36574175502958530512158776),(1205,2878034374362090684444),(1206,22952968262),(1208,1058470169930973340),(1209,106665178718370),(1210,13020651699),(1211,873801694353637530),(1212,139101912670395),(1213,1139541013624758459),(1214,139103053766828),(1216,14698569890),(1217,66195846807381092649484442),(1218,3137877),(1219,129208120131762),(1220,382840057213935641),(1221,1148540515224240286),(1222,140202699612334),(1223,2810197),(1224,11437445230550160171058),(1225,11437260579666835947545),(1227,2941239),(1228,3800380596242677555223),(1229,139104395944123),(1230,140201558532283),(1232,14094366420192233250922),(1233,16980222155),(1237,1139539913106489517),(1238,129206173786275),(1239,136904298733721),(1240,3383655),(1241,1121528813467541688),(1242,188023401308239),(1243,179775386009630),(1244,38387453335714659312222246),(1245,3137879),(1246,136903694753975),(1247,136904768495799),(1248,3088753),(1249,3383679),(1250,3137913),(1251,3416405),(1252,2793801),(1253,207263646761028),(1254,33249297426094277083602994),(1255,3136315818489749471257),(1256,25703686200),(1257,139101912703165),(1258,27918278712),(1259,544758000333977082968624529458),(1260,544982289659396116),(1261,1013431976647631002),(1262,3121529),(1263,25301065788),(1264,139104060350669),(1265,1085497267669557424),(1266,869297544769233046),(1267,27717001278),(1268,210015244656719),(1269,227057674633295),(1270,972894631594852509),(1271,11363577191111296696349),(1272,3449209),(1273,8117540287063797637321),(1274,6936818042713255731354),(1275,9372026982012915613888),(1276,9335137974922719461552),(1277,210015244394575),(1278,19647332235249631397019684),(1279,1720444883825188926),(1280,136905372786904),(1281,113262516822174),(1283,1148521271623344282),(1284,3121493),(1285,139104396091548),(1286,139654084771951),(1287,8707921653169563066538),(1288,23220412442),(1289,38387453520365542636445746),(1290,12987016787980630630425),(1291,2804229396314603282450),(1292,3383639),(1293,66526963572761),(1294,3449175),(1295,69825901248591),(1296,69824491864126),(1297,572013783028408382),(1298,210015244263479),(1299,4685968447310246903863),(1300,25300713542),(1301,129208187412678),(1302,127558851780647),(1304,4464580486933705687060),(1305,210015244214327),(1306,11437733460926311882802),(1307,74960485221615859760562326),(1308,206716306726967),(1309,25233924161),(1310,1085494518957547686),(1311,8560329705973458780318),(1312,8892344075503443386521),(1313,140202632290487),(1314,1085495067438293168),(1315,139104060399809),(1316,139102986444957),(1317,1878129702909657138),(1318,16107765865),(1319,121510263562434),(1320,1067481769648562348),(1321,1139530566318252226),(1322,1044962122311000227),(1323,139104395894972),(1324,139104395894977),(1325,999920078253891738),(1326,264946674236744959268122492955),(1327,136905372803144),(1328,25502392385),(1329,544992735221399577),(1330,188023401234505),(1331,186922681647129),(1332,22817710105),(1333,8301890620456887042072),(1334,1387175210046152740),(1335,15167840403),(1336,1396151622773956630),(1337,14094366441083625717887),(1338,1540276157235519513),(1339,441397847418920985),(1340,1396151622572630041),(1342,111225344855152483302449200),(1343,111225344864161882050404425),(1344,77078319217912082282799278),(1345,13208440772759567261766),(1348,1044962120432017571),(1349,1040455772025577635),(1350,22817710100),(1351,8560226109437798056007),(1352,9335065933273680584890),(1353,210015244656747),(1354,25503432812),(1355,22817710148),(1356,13577312605488510992449),(1357,188021991727129),(1358,68312352435422232300568732),(1359,206716306792504),(1360,544992736429359177),(1361,193520556580889),(1362,1139547609620979898),(1363,1053968771340230803),(1364,65591974179868388673921171),(1365,2810167),(1366,129758144553162),(1367,4685954937063872184382),(1368,3137847),(1369,4685765759488022167590),(1370,193521630584905),(1371,13208688472388340080738),(1372,66528037576777),(1373,1040445327000658083),(1374,2089023),(1375,1387177409069375524),(1376,15976028816527468150822),(1377,34156102475776039628357682),(1378,3121505),(1379,68725986787360),(1380,563016481123401784),(1381,25569517678),(1382,69827377873004),(1384,38387564232380474274357321),(1385,188573828259913),(1386,71335294236809355748401306),(1387,25502392379),(1388,188022595706905),(1389,8560329705973794463902),(1390,208915598811243),(1391,767553957074780194301421215794),(1392,46733405380633),(1394,855786745484386458),(1395,129207314702514),(1396,228706539601976),(1397,544992735221399620),(1398,3481969),(1399,22952861781),(1400,572023680109363256),(1401,188023401308233),(1402,24093122670),(1403,1085497266528592047),(1404,25301082222),(1405,69827109437544),(1406,8855491124150649929880),(1407,4058752127208774058057),(1408,124258908389563),(1409,8117553791813754970268),(1410,71032767728592055201939643),(1411,562985691710414870),(1412,188022193053721),(1413,23019380846),(1414,124258908332215),(1415,8892375601800682209456),(1416,1135037411111706780),(1417,231452902170649),(1418,13245041498890372005926),(1419,65288783480752204265234568),(1420,9408681751339450286230),(1421,11437553315291949621270),(1422,23576045938027306682605586),(1423,53881573261362),(1424,1139543212782231701),(1425,128656686538949),(1427,1085497267401105584),(1428,23019364411),(1429,12483739699),(1430,63475763668198435427893396),(1431,17114292399),(1432,8560329694978141315230),(1433,1585320400047890501),(1434,11437274092115052650534),(1435,1396172513696243767),(1436,572011034249273399),(1437,1148547112294113455),(1438,112712828297402),(1439,188021991940175),(1440,139103322218668),(1441,139103053717676),(1442,210015244181535),(1443,193520556548125),(1444,230905831235613),(1445,66527366291478),(1446,66525151559702),(1448,128657827389637),(1449,131957302050973),(1450,1040435979809480854),(1451,1720480623255535743),(1452,11585127268431583174682),(1453,37783101322573159686742075),(1454,1085495068646252720),(1456,119860995194963),(1457,122609372348567),(1458,9298240005718479994940),(1459,123156108107928),(1460,1058450378654703779),(1461,210015244607591),(1462,7527140881267734954138),(1463,4685981960860928376880),(1464,855787295844130979),(1466,1121523864054464665),(1467,139104060186811),(1468,188020179755033),(1469,1121520016971964612),(1471,23019364412),(1472,38486598271001),(1474,1085497267535339696),(1476,22951977030),(1477,7158192487895150117023),(1478,25502392349),(1479,1067481766225600674),(1480,9335110951675620638893),(1481,132507057873052),(1483,8154316667875466035357),(1484,207266465587307),(1485,69827109437496),(1486,28253823032),(1487,25569468472),(1488,563016481123041336),(1489,138552223989949),(1491,1085495068512084144),(1492,139104396075196),(1493,69827377479740),(1496,11806353092076257116185),(1497,129208120066218),(1498,127558852403363),(1499,623989487689483388551901577412),(1500,131957099831405),(1501,16643924073),(1502,127558852591811),(1503,122607761547410),(1504,8744603470484557111450),(1505,122605748281490),(1506,129206912049330),(1507,126458804101314),(1508,127008828047506),(1509,15504007314),(1510,1004404981955256466),(1511,1144019870682701883),(1512,122607761555607),(1513,127008828309650),(1514,8338932739496235008195),(1515,1085494518957547718),(1516,8670987650768714547362),(1517,1085496717980811420),(1518,1085496715363246236),(1520,10921017467326362320921),(1521,188021186420761),(1522,34155733437280435375947804),(1523,129205368479907),(1524,96718677547955176495046704),(1525,1062978718233125037),(1526,11437260581316170539046),(1527,105565599555647),(1528,72846340929951188660002991),(1529,22951976982),(1530,32039412254177979615526942),(1531,139103993241793),(1532,155586130198558),(1534,945885326617256920920592293913),(1535,3763473600595984924690),(1536,1765480878152605755),(1537,7140254965627992644642192943710232),(1538,22971951954095916701679640),(1539,16980344941),(1540,1720504262822486143),(1541,1121523865061089433),(1542,136904768413849),(1543,1531278304836460615),(1544,136903694753945),(1545,1270046982970499095),(1546,155585324793874),(1547,229254751731771),(1548,2804229396314603143186),(1549,210562986975282),(1550,1139534415615500477),(1551,136904701575369),(1552,7084387462561212809266),(1553,1548453),(1554,136903493427353),(1555,27505866598602031528951835),(1556,136903694672025),(1557,136903493345433),(1558,8892344074404938457248),(1559,3080313),(1560,1022421581367271574),(1561,13624737991),(1562,72846340934460285912662152),(1563,1441214007528112187),(1564,210022425419889),(1565,240184851173444856839588266012),(1566,102770796199776928974577734),(1567,4685909879624370192409),(1569,8265136760400524181693),(1570,28790497360),(1571,25300836432),(1573,9408839390521487474870),(1574,13208440772759567261751),(1575,11806425167262682415129),(1576,169328750559277),(1577,77077913389544660568547515),(1578,186923084324889),(1579,193520556679241),(1580,572023680512360504),(1581,1878054926790713394),(1582,1878059874593038386),(1583,1139547609620979909),(1584,13422764137),(1585,139103993241788),(1587,1067458677488173212),(1588,12987588775371487125528),(1589,169332911333421),(1590,1139531116543746234),(1591,102266125508775),(1592,139103993036956),(1593,1139527816935088315),(1594,342309858047131666),(1595,210022828949631),(1596,170980635459634),(1597,3800349060048760324114),(1598,1387155418434175005),(1599,231453775011890),(1600,11806353092076055756831),(1601,22951927830),(1602,129758144077987),(1603,1896074272699867186),(1604,871539106912226722057742942232),(1605,136904701452441),(1606,28790497312),(1608,1072120154173813226985646358588),(1610,1720568580225638479),(1612,131957099847791),(1613,7748752016769568739031821857292312),(1614,66526158192659),(1615,69827109044280),(1616,9371810782839703584831),(1617,139103993290945),(1619,27985420347),(1621,1139539913106489500),(1622,188023938105423),(1624,22817710099),(1625,25569517630),(1626,155585995964444),(1627,2629947),(1628,22951452691),(1630,12654934865557425012774),(1631,10403119253),(1632,127556637245542),(1633,4132561623149539852316),(1634,31435871780657390866972694),(1635,1040455772025577647),(1636,1058466322579734674),(1637,990912328639266975),(1638,1022439721631121555),(1639,12101532526851584983065),(1640,25302106220),(1641,8560329705973458854034),(1642,1558295504352665629),(1643,129206710657187),(1644,129206710624419),(1645,1058461374173601938),(1646,111225344864161332294426697),(1647,93696436758871651297673241),(1648,1040456322787778709),(1649,11806353092076257107993),(1650,11806488217657465593881),(1651,10201243703),(1652,1053954476615459010),(1655,117112149917858),(1656,11806780968128066576409),(1657,210015244263483),(1660,2892123),(1661,12027736557651680100423),(1662,22951927878),(1663,131956831412335),(1664,193527469187169),(1665,2810185),(1666,68725986951227),(1667,22951796803),(1669,140202699612353),(1670,3121463),(1671,4685752250888230420500),(1672,1139531116745236628),(1673,138554371817629),(1674,22951829571),(1675,68725986779168),(1676,1144046260976042068),(1677,13624737989),(1678,1612349146718330915),(1679,208915598811181),(1680,1747605571018563643),(1681,15497012487297430003756),(1682,1860047126223708230),(1683,208915598811213),(1684,119997325042002836714872882),(1685,1008928924963709084),(1686,8302034753247350628505),(1688,25300738118),(1689,227055258714186),(1690,209463072669770),(1691,990912328840634522),(1693,188571949088793),(1694,50033483767833),(1695,5704704025),(1696,68726054076475),(1697,563012083076833353),(1700,436895898602577945),(1701,508963389251952713),(1703,1612350796187099209),(1704,11806425149670160818231),(1706,17114603727),(1707,1004406083547381919),(1708,93696436785893249061896230),(1709,25301065793),(1710,68727597441080),(1711,1062978720179380399),(1712,563016481123033144),(1713,1121523865665069209),(1714,186922681475101),(1715,186922681638989),(1716,9334921800491271078058),(1717,544989436686303282),(1718,140202833617055),(1719,188021991727135),(1720,15975132599651529965590),(1721,990912328840544404),(1722,25502916733),(1723,8523413684433464967330),(1725,11364059124102127386674),(1726,1121528811856789657),(1727,188021991923785),(1728,11806479192865823457328),(1729,69827377504318),(1730,96718677547956825762357285),(1732,9408897943914652590238),(1733,8707921675162345595042),(1734,27985420353),(1735,21542969409),(1736,8670825501388973662362),(1737,186923084324884),(1738,210472778962622732014591377426),(1739,3121473),(1741,8486331036855090561174),(1742,210571913494728),(1743,17114292407),(1744,693314129667995653823380537366),(1745,1085497268139466959),(1746,1085497268139327537),(1747,1720444883825385534),(1748,10403119255),(1749,136904701649097),(1750,136904768757961),(1751,136905372737737),(1752,72846304040963891955007624),(1753,1720444884026400799),(1754,129208120033446),(1755,869299193499590805),(1756,139104060448981),(1757,851282594758877330),(1758,119860593516741),(1759,544992736093814834),(1760,8006846305221964112018),(1761,130305551278274),(1762,995399983804268701),(1763,12215058517),(1764,103914050592914),(1765,193520556580893),(1766,1396151622773956646),(1768,17114341551),(1769,132506721845357),(1770,72845307772662675578224799),(1771,8892344075504718618825),(1772,36573843407512661087682610),(1773,139104395952315),(1774,8560226109437932765336),(1775,945889565199456730109268525122),(1776,1062978718233223331),(1777,7010609527556127703207),(1778,572011034853228594),(1779,29621708125840470060711961),(1780,130307363242181),(1781,124808261599429),(1782,990912328102273171),(1784,4058752127208774082633),(1785,11363757335096391516180),(1786,74961665934850261261656211),(1787,986391685037899923),(1788,792354168956826342616841256992),(1789,206716307120201),(1790,1058467972988494019),(1791,11437553318590417354777),(1792,1711436585125814331),(1793,1720444884227645487),(1796,114860719068758944242163794),(1797,1531270608053706825),(1798,1139540462862295213),(1799,188021991792671),(1800,1720563082667376671),(1802,139104396075228),(1803,70730351788228314702299290),(1804,8338730056619799134371),(1805,68726725189702),(1806,572025879535271996),(1807,107212853936277),(1808,8117540287063394943124),(1809,113263121064099),(1810,1396146674501730326),(1811,17114341563),(1812,117580653994370105849659417),(1813,1062978719843836067),(1814,986405429872664729),(1815,15348010855689907126297),(1818,11806479219254303875127),(1819,563009331009093652),(1820,878304192523108507),(1821,89620667891861),(1823,11437553315291949621286),(1824,139102986444987),(1825,7859114700806605160595),(1826,190221619208266),(1827,1080988168939872365),(1828,17114259631),(1829,31133455799755205266300978),(1831,1135012671898615957),(1833,69823805015468935696629918),(1834,102265051635863),(1836,7084410014100092207255),(1837,563009333626552370),(1838,121510263193749),(1839,8670956116225205797063),(1840,1058466322580046023),(1841,1058470171944444074),(1842,69827377504315),(1843,8523323612441722732690),(1844,4685968444562810060850),(1845,1044962122311065775),(1846,105564995961003),(1847,123159329726664),(1849,129758144389290),(1850,8892199941622528843936),(1851,140201558548671),(1852,1135012671696871528),(1853,8302034751047790502041),(1854,8892393620597372346543),(1855,107212988154007),(1857,932356736383549611),(1858,140203505017057),(1859,13208332681418627399735),(1860,210015244656743),(1862,8707921659766834151596),(1863,767559398163359709213340688439),(1864,986405430141468826),(1865,123709890928812),(1866,1139539913508995228),(1867,563016478237351991),(1868,1445724207110955067),(1869,9408974513905283481787),(1870,1035951071812124711),(1872,1067477920552427668),(1874,71032583243129772234465454),(1875,36574175471427834085908539),(1876,121510733455532),(1877,1139543212648120490),(1878,8892371099300230848670),(1879,1085494517682479270),(1880,188023401259081),(1882,15436030057),(1883,1148540515224379579),(1886,1121528264047124633),(1887,7121285486749557342374),(1888,1040455773703495846),(1889,1139532216055341243),(1891,112163139592379),(1892,17114603713),(1893,136904701452472),(1894,140202632208559),(1895,8670969634171584471212),(1896,136905372639433),(1897,136901614297225),(1898,8670987639222433046695),(1899,1042376645943762611114231652402),(1900,28186763326),(1901,17114341535),(1902,8707921659766498508972),(1903,8634080632029593223327),(1904,1035944475950334002),(1905,140202632241335),(1906,9408879910273146044591),(1907,8301994215350193037460),(1908,114912388505794),(1909,27985420396),(1910,129758144454851),(1911,1085495067505328302),(1913,869298094726373530),(1914,113262516986039),(1915,623979815101771830469128028185),(1916,7969952822025031712914),(1917,1148531167496429742),(1918,14351828114618972332050),(1919,932350688801276086),(1920,127007687491747),(1921,614076899472205434715867758754),(1922,105015575634082),(1923,8634067138824910708890),(1924,7121271975400449630368),(1925,1013428677173092512),(1927,12215083159),(1928,842270998262964375),(1930,8892344075504651509961),(1931,123157785346099),(1933,71335294313378246397517979),(1935,17114554575),(1936,25637666878),(1937,8634112159975696490600),(1938,8117553783566612283539),(1939,127007687327907),(1940,69827109388350),(1941,116560715472954),(1943,111613651992722),(1944,614078712860898815216549281940),(1945,1080990367828803655),(1946,11437801014920722399254),(1947,208920095703165),(1948,15705358435),(1949,1144042963648446502),(1950,25234964584),(1951,1878054926186668087),(1952,1053968770869780564),(1954,25233924200),(1955,13208922725546103660648),(1956,128658296529007),(1957,8633941019887630368831),(1960,12214804537),(1961,4464494907544125718553),(1962,7121289991998519263407),(1963,8117553787416043864223),(1965,17047486650),(1966,8670969634170376544442),(1967,8634112164370051965032),(1968,75264192569183745544298681),(1970,441399498229973042),(1972,229261060817021),(1973,1148540515224346782),(1975,12483272765),(1976,208919692550252),(1977,1711499815501119613),(1978,1414166021283471386),(1979,138554573144173),(1980,7084387493899240202298),(1981,12885827633),(1982,23019364417),(1983,127007687401635),(1984,563016481123082296),(1985,12885925949),(1988,864760955832991806),(1989,108207716346633461786214464),(1990,8191340772507579359426),(1991,210018935758913),(1993,210019607298175),(1994,8670960626971926872218),(1995,136352328237113),(1997,72846082657525255842046111),(1998,1139543210836107437),(1999,986394983572717723),(2000,8117553791814291906722),(2001,8707709976289488486562),(2002,1116998269093740605),(2003,113263121064133),(2005,13577668391508474953832),(2007,106663500767381),(2008,12618608884295005782070),(2009,94909827262544455701856282),(2010,8855473085557985108026),(2011,594278926894167677199013445830),(2012,8302021235850794844358),(2013,999919528095088794),(2014,67103500542408131735937186),(2017,102262970982504),(2018,71637525696215513090637978),(2019,8670969634721742938274),(2020,846779546229661850),(2021,1711504210325905528),(2022,1022421581300023446),(2023,1062978718501462174),(2024,102266796236863),(2026,8707921672961711890605),(2027,25502941309),(2028,17114472655),(2030,14094393464880413196415),(2031,1144042963649233000),(2032,1053968765165707368),(2033,188023401234499),(2034,210019607330943),(2035,207270828261503),(2036,864793391560335464),(2037,8117553799512148492474),(2038,8523251546600273993878),(2039,1085480772847411358),(2040,9298240005715526623336),(2041,11585375003244795224090),(2042,7822257256847622438975),(2043,1711499812279394416),(2045,106664641708181),(2046,8707921660866546860178),(2047,71032730830600308826693819),(2048,8707921661966058504338),(2049,11364014071061745647636),(2050,8117553796212875280533),(2051,7859231816388424515733),(2052,25637666926),(2053,1040455772025512107),(2054,1612345298024734775),(2055,918840439406518426),(2056,5050874652527313751881152891879560),(2057,12618626872300135923767),(2058,1139547607875961019),(2059,122608969900226),(2060,67405768890801585246396563),(2061,8302025745497803276447),(2062,139652204838995),(2063,8670969634170376511647),(2066,105561640116283),(2067,1414199006632304682),(2069,7010587004609114611861),(2070,188572821504050),(2071,14094393462681389490235),(2072,927842140230459543),(2073,15033909375),(2074,8634062631925674623125),(2075,16107651199),(2076,17047617722),(2077,8523251547150365376687),(2078,207270828228735),(2079,66499000698574775524999317),(2080,864760955564572776),(2083,186922681647133),(2084,8707921675710759395486),(2086,105561639608375),(2088,105565331120191),(2089,1058450378587398298),(2090,138554573168797),(2092,1490995),(2093,229260389007442),(2095,508965588677836855),(2102,1720507014756221055),(2103,562985691576197140),(2104,139103120875733),(2105,6491133680806319424454144102457390),(2109,139654890127594),(2112,235852828254281),(2113,208915598516293),(2114,229265087398074),(2118,136902688039065),(2119,14020660513089405796424),(2120,129207314702509),(2121,1062978719373877406),(2122,1139531116745236676),(2123,8670956115125022974135),(2125,7527140879617729355936),(2126,1085496716369977517),(2127,1139543211641413805),(2128,116560447037494),(2129,8634067138824910356628),(2130,139104395944149),(2131,15347970323293260890150),(2133,227055728476219),(2135,1085497266528444587),(2136,846779545692692634),(2137,8892389109847899226268),(2138,14020660508690956353560),(2139,71032730672951778725888163),(2140,1035933475532488761),(2141,8117526774615044030617),(2142,9187559539076863951001),(2144,70730278001253668527210645),(2145,1139541013625012411),(2147,66499000712091072300875962),(2148,17114603739),(2149,14020534407901389758560),(2150,140202430939310),(2151,17114554555),(2152,207270828261501),(2153,7084387462562756493368),(2154,17114554561),(2155,129207851303058),(2156,17114448059),(2157,8855392024067187081328),(2159,140202699612347),(2160,1697962625118216300),(2161,9298023806540771590248),(2164,1121523865665396945),(2165,84633072379160258322825236),(2166,8302034753246813757597),(2167,1396221449815777339),(2168,864793391426117736),(2170,188031925125193),(2171,1053955576194228371),(2172,188031925125320),(2174,623982233175199883906933121122),(2175,140202632290479),(2176,71637046152936537535758494),(2177,140202632011931),(2178,7969853728537095381128),(2179,105565599539261),(2181,4787124093170024506216968311046302),(2182,12885893177),(2183,12544740833309256990774),(2184,9335133493865227976861),(2185,693318965814086045400191336470),(2186,1053955576127045789),(2187,136904768757913),(2188,31133455786250454637666354),(2189,139653682085999),(2192,136903493492920),(2193,136904298651801),(2194,11364059124102127386683),(2195,139654083764327),(2198,127006882062499),(2199,12618716960788445118546),(2201,1085497268139172013),(2202,1523763),(2203,136905372541081),(2204,51177002030722407144531023553829814300),(2205,68726054101051),(2206,107214867447987),(2207,1085497268139466953),(2208,1121528811856863385),(2209,1121528814205935817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2266840 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e8c0a48ae50759 0x37c01784a5069e 0x2f2c06f802f1f92 0x1a94047856b017a) (w 0x9404f85b30b6a 0xeb61b081f2817b 0x17e404f85b313ed 0x1e1c53844a5804a)) (q (w 0x7c405e84a48a6b 0xbc2cb804e817b 0xa240468bcb01be 0x163c1e785f9002a) (w 0x1a94351808f0ad6 0x7c605e8025013e 0x291c1828b8f1bed 0x23c2be800d20f6))) (q (q (w 0x27c2d985b70b6a 0x2f601281f1017a 0x7c60128bcb013d 0xbc0a482070d2d) (w 0x43a42b5884103e2 0x9404780bd0bea 0x52419f82b68293 0x9405e85f5011e)) (q (w 0x37c2be83ac8293 0x16dc352808f1796 0x524012809f0b66 0x146c0cf8eae83e3) (w 0x1ae4156857f0afa 0x23c0a481f10d76 0x2f42fa809f0b6e 0x6742ec4149804a)))) (q (q (q (w 0x36b415b83e903e3 0x27c2da808f0ad6 0x52401280bd0bea 0xd7c26786928513) (w 0x3c940f98225045a 0x15f4006848501be 0x16d4352808f0afe 0x17d404f85b30b6e)) (q (w 0x52405e899b004a 0x17d40a489bf0512 0xa1a05ec025017a 0x16cc05e80dd0256) (w 0x23c04f85b50b6e 0x119425c408f804a 0x2f61aa86f4813f 0x2ef20a4c6ed011d))) (q (q (w 0xa26006822587c6 0x5260478f6b0291 0xcfe0058539005d 0x52604783690291) (w 0x3a1a1b4c3e90ba5 0x63414680791026 0x1a6c53a43ad87b6 0x2821e7c3ad07b6)) (q (w 0x372427a44a58c9e 0x13442a786d718be 0x344425284f28973 0x42522a3c6b909a2) (w 0xabc35e454b98be 0x435457e850b0afb 0x441c33a458f86b2 0x9f4595805104c2))))) (q (q (q (q (w 0x163c28786bd0a8e 0x1bbc1aa8359154a 0xec488a4547a1aa 0x134427a900500d6) (w 0x163e87e891c80d7 0x3ce479b85a110b5 0x163e8528f390b1e 0x21d445e83ad111d)) (q (w 0x26c4574597918e 0x166647f887f1132 0x3b445978e490b1d 0xd722a3d0d50a8e) (w 0x163e37686ef0aee 0x151c3a0854721aa 0x3bec1f786f08b43 0x151e78f85470b42))) (q (q (w 0x168668d8de90c55 0x231c45385c30b2d 0x1442878b2b0b32 0x3aa42d084ed09ea) (w 0x83c10580ef0c8a 0x429486a84d10b1e 0x15b476886ef1e3e 0x1bb41f785470dda)) (q (w 0x168431340efa19e 0x2544130458f9a36 0x3be86a80ef154a 0x206c2188eb70dd9) (w 0x262a077c54701de 0x433472486ed06b6 0x3be07782619c92 0x2cac42d877b1be5)))) (q (q (q (w 0x38dc4534431929e 0x1e8444444318862 0x22e446789091146 0x22d41bd80968a8f) (w 0x25e442889f120a 0x13ca1bdcd0d14f1 0x346c7f5459780ca 0x15d474d45c389da)) (q (w 0x3f408084f08baf 0x16e47cf461782b2 0x15d42218fff0a86 0x1a667c18b648c7f) (w 0x41ba31fc4d10c7d 0x91429446bf85f2 0x20dc03290d68d83 0x1b2626884ed09e6))) (q (q (w 0x3fb238ac5cf04ed 0x185c58b474186b2 0x185c88286f48c2f 0x4354268850f002a) (w 0x2c5a30bc4f904c2 0x27b42bb80151a56 0x4354268850f0c2e 0x405a30bc4f904c2)) (q (w 0x1aa2409c5d90b6a 0x206e127800d0b6a 0x223c43a82831c6d 0x13d40288599114e) (w 0xc6488585471d52 0x1bbc1888f770c9e 0x4354268817f154a 0x15d42bb833f04c2)))))) (q (q (q (q (q (w 0x185c86784f901de 0x224471a88a882ff 0x2bb4387822114fa 0x3cdc47f885d10c2) (w 0x230c84088bc89f3 0x244c79b84f910be 0x24ac04b88ca89f3 0x1e0c0bf86ec812f)) (q (w 0x1664462417f81de 0x13d430bc0510b33 0x3dfc86f8fbc9083 0x5fc07786bd09ce) (w 0x2a94252488989a2 0x3bc3c188890d76 0x204c56d417f82fe 0x1bbc2bb835d0422))) (q (q (w 0x1adc1aecf1f0dda 0x5fc13080ef21aa 0x293427c44a5a19e 0x98486a80971eee) (w 0x129484a90cf16f6 0xb4014833e812f 0x5d40b581f70462 0x194188881b1e4e)) (q (w 0x13cc3278ea9012e 0x1344252909509da 0x433c13080ef21aa 0x5ae2fa835c812f) (w 0x3bc86a90cf012e 0x2f2c2e9409784c2 0x139c78f8ded1f4e 0x25c68d817f0d6e)))) (q (q (q (w 0x2842e9417f81de 0x153c6f5864f03ef 0x2f242e942318a9a 0x28462f864e894b) (w 0x8c46f684a489f3 0x3dfc68d85751f4e 0x25c27c84d101de 0x16d447983128463)) (q (w 0x13e411880bd1f1a 0x25c68d80ef09a2 0x5fe077817f1402 0x98407790d506b9) (w 0x5ac04b84f902fe 0x98407790d502fe 0x5ae2ba8368812f 0x18fc006898d1d49))) (q (q (w 0x261c66b8b3b049a 0x33220bfc0ef09a2 0xcfc27a90050086 0x16cc2ba8577106e) (w 0x5fc07784d1130e 0x8446bb4231812e 0x3d741f48db51e02 0xc4e2d986f51896)) (q (w 0x3e9c80585a10c49 0x15d42bb8231005e 0x25c2d9817f0626 0x3bc86a84d104c2) (w 0x142c60f80ee812f 0x153c27a4097812e 0xbe41cb40ef89a2 0x244c7c1900282ff))))) (q (q (q (q (w 0x24e435888450ef2 0x16d435482331222 0x14428e8065001a 0x8c62688d7309da) (w 0x32130cdf509d9 0x180a189c3552032 0x37d46b9435d812e 0x242455c88e0894b)) (q (w 0x215c36384f99256 0x24ba2d0c6ad108a 0x237c48389291a86 0x153c2d0cf770b42) (w 0x16541d090c69027 0x433c268816b0ba6 0x280c377416b86ba 0x16d41f485d91037))) (q (q (w 0xd742ba857702d6 0x153c52685a082d7 0x5ae04b856d02d6 0x38428e80f51e61) (w 0xea4802854109de 0x1bbc5df82110bb6 0x433c2688dd11c92 0x15b42da80090aee)) (q (w 0x344c070435d812e 0x241ae80a11e0e 0x5ac8528577219e 0x433c25283c886bb) (w 0xd7400680970ada 0xf262ba8577067e 0xd741e48dc30141 0x125c61d435d931a)))) (q (q (q (w 0x16142c186650272 0x423c79b8909119e 0x211442688570ffe 0x26340fc8dd11e7a) (w 0x17741ae8ea903b2 0x429404b856d219e 0x3d4059413982d6 0x38478782b10a3a)) (q (w 0x15041d0819d09de 0x16545de85d5200a 0x5426880090b6a 0x370c231869286bb) (w 0x8240ce82310796 0x433c1ae83e90bb2 0x25c2b690a5067e 0x15d409c802f1ba2))) (q (q (w 0x2c3a118c16b0aee 0x8c4754835d844e 0x15dc2ba8139005e 0x4e6376816b0ada) (w 0x27c40b5cf510d61 0x421414d89d48463 0x17ac46b43c99222 0xa8e15186b0894b)) (q (w 0x16cc315820f0ddd 0xfa440d8db48b2b 0x15dc4c68595088a 0x4e637681390aea) (w 0x5ac42288571ee1 0x36c70b416b9226 0x24a4404891a81b7 0x165646f8923120e))))))) (q (q (q (q (q (q (w 0x243c46b8d4f1219 0x1ab4425880f1216 0x1b5a2cacf770b2a 0xa5c4eb45a198e6) (w 0x3e2c40dc23705ce 0x1ab44ac884b101e 0x134463689371222 0x222686f8139012e)) (q (w 0x215c40788651249 0x1ab44ac88451096 0x24dc4448f771222 0x222686f80970272) (w 0x1346dd91111799 0x165649b8594809b 0x1652445cb5318cd 0x25c4448f07009a))) (q (q (w 0x437c2b685770272 0x4e404b89371026 0xbbc48e404d8ada 0x231c74b891c8b2b) (w 0x72c4ce82da9027 0x236a444c24b005e 0x1ac2479c917201a 0x5fa47ac93921a2)) (q (w 0x22bc2f28237052e 0x5fe48588d7118a 0x20431b87371a45 0xcc6b0836f13e2) (w 0x3e0c5a582971476 0x235c47f88c5115e 0x1474048890d1216 0x9740bf805109de)))) (q (q (q (w 0xb0a0bfc91311ea 0x3804532860b0d3e 0x215c3c88a191a4a 0xba435688451086) (w 0x231445783db0bca 0x244c48588d7121a 0x13440bf8f07017e 0x429404b856d0272)) (q (w 0xba0bfd0df009a 0x15d40bf82c397e2 0x25c214856d0aee 0x25c488804d0272) (w 0x3aa41ae898c82ff 0x10a42b6857502fe 0x1bb40268139012e 0x5fe32c890a809b))) (q (q (w 0x22e21aec5e511ad 0x2ca40dc8cf1036 0x32dc5d848f5802a 0x179446e49259f66) (w 0x142469645df8bbe 0x254659d898c929b 0x1fc34d84771295 0x29941fe8d25007a)) (q (w 0x1f041ed8b4b1a2a 0x210c50c884b101e 0x3ff223bc5e50d5a 0x252e032806912aa) (w 0x40c2a08d1b01dd 0x1b4c36b895501f2 0x256602684d10a9e 0xbc4098e491135))))) (q (q (q (q (w 0x392444848139162 0x22f4454802f1d2e 0x2ae47fb489b91c2 0x211442b84f92196) (w 0x204c44d85e50d5a 0x15dc2ba804d12a2 0x13e62b689590272 0x401428e843d1295)) (q (w 0x13440779095100e 0x266458e48138a9e 0x132c087813b0b92 0x140c33185890d36) (w 0x34943fe8a651a2a 0x1ef43e089b11432 0x132e24e85e107b6 0xed44098d05125d))) (q (q (w 0x127445b84cb07fa 0x7e459d83db0bc2 0x241c48d88cd1252 0x13427c88df131a) (w 0x15b409c857507da 0x9846b944cb812e 0x18b4849800d09a2 0x201c268881b21c2)) (q (w 0x242c1ae86ad07da 0x189c0f3869284c3 0x14ac5c984b507db 0x13e62a88ea90a9a) (w 0x42942bb8d8904c1 0x4e404b842909f2 0x1342ba856d0996 0x24748708a3a84c3)))) (q (q (q (w 0xd7487144f9918e 0x198e776862d09f2 0x1c5c3a480cd0ded 0x345462b803103c2) (w 0x28643ff800d14da 0x2d2484987790f22 0x2114421884d13e2 0x165427c8a3b0c5a)) (q (w 0x2364480891d1162 0x2c72066c51f118e 0xff41ff8491012a 0x212c1b780330f82) (w 0xa5c1738237072e 0xf6c5a581f91476 0xbc45c84770bca 0x25648488e1119e))) (q (q (w 0x423a1b7c5e521e1 0x22f451d884510ae 0x198c066809506de 0x4e4852857712a2) (w 0x1342ba856d0996 0x242a04ac261076a 0x25448840cd8272 0x2ad44954095812e)) (q (w 0x21343ff890911c2 0x2ad445a42618d5a 0x1ab442687ff115a 0x1ab4422885715ae) (w 0x1344a88c6d04c2 0x177c46b856d012a 0x10a416140cd819a 0x4e42bb8575019a)))))) (q (q (q (q (q (w 0x33604a80970ada 0x24bc130c49d1a09 0x2cec45b809517ee 0x15b4483804d131a) (w 0x13604b80cd11be 0x134494842917e1 0x4e404b80cd131a 0x1bb404a856d0aea)) (q (w 0x153c3248e0c809b 0x110c4d6863e812b 0xa442728e28819b 0x254540413980f2) (w 0x2567678b3b019a 0x10f40688b931e35 0x3366fe853b0a7a 0x13442768dc11ae5))) (q (q (w 0x19428684ee8523 0x6c1e382908587 0xdbe2fe8ddc8523 0x2c3548e49049d) (w 0x1434802806b0892 0x437c26884ed1ae6 0x1ae2ba804d0522 0x3c0436d89371fe1)) (q (w 0x2f346dd840516a6 0x40d4783800d09e2 0x25c268806b0786 0x93e86f8577009a) (w 0xa466368b3d0db5 0x206c72490e10545 0x275442b8f7287fb 0x3fb41ffc913054a)))) (q (q (q (w 0x1eac7bb83fd0696 0xfc22484610522 0x13446b990050086 0x135400480070aea) (w 0xb1c1b94291809a 0x210c1fec95b1132 0x28da248c2a308ef 0x25c636849106b2)) (q (w 0x169435444cb9b52 0x24dc0f883fe89df 0x105420284cb1fe2 0x40d478384f10096) (w 0x134412784d50522 0x12e86f804d012e 0x160a127c3e30765 0xea45e3429188a6))) (q (q (w 0x114e0bb86a887ff 0x15dc2ba804b005d 0x132e66886b08097 0x93a27ccf770536) (w 0x2f2c52a45959796 0x12c2a784f88bbf 0x3aa422e83128097 0x12c48844f98a5a)) (q (w 0xd4c360404b812e 0x18fe50d88ce8bcb 0x385a025c04b0dd9 0x177a331c4870752) (w 0x340178e67081a 0x43aa206c9870086 0x1ab442687451272 0x1aa430d86d28d83))))) (q (q (q (q (w 0x221a30dccd91ff6 0x22dc46688a10136 0x24dc30d86c1120e 0x1114206805117ee) (w 0x3bc2868951200a 0x25c268854f212a 0x15dc2ba804b009a 0x15d46c4804a8137)) (q (w 0x5c442840ef8aee 0x40140218445001a 0x13442768d73130e 0x3bc02585b3012e) (w 0x143404b836e881b 0xffc22d804d09da 0x3bc2688d73200a 0x1114800436f881a))) (q (q (w 0x6c00c883d0cae 0x4e6197813887ff 0x143441b85bb0d91 0x10c2197c04b009a) (w 0xc641a585471f2e 0x2f4402780510dde 0x16e42dd800d1c92 0x2fac41b862d0d4a)) (q (w 0x3bc02584d1131a 0xdbc295852d1d52 0xdbc19780970136 0xa459d80e08137) (w 0x26e04d86ec81c3 0x177a077c50d0b2d 0x399c4c6800d080e 0x1b4a197c5770aea)))) (q (q (q (w 0x1340258e2d12aa 0x11dc356436f8a9e 0x336c49b8911081b 0x13445fb895106de) (w 0x12c04d83c3065e 0x2442197c097009a 0x3f3c66c862d02d6 0x15dc2ba84d1001a)) (q (w 0x1341e1832f0bae 0x1bb404b804b0136 0x101420a85d282d7 0x261c0218d11065f) (w 0xdbe02684d10b66 0x2284466831b0f41 0x103448388b7110e 0x20044624405926e))) (q (q (w 0x243c47f887f1ef6 0x1012218c2e5081b 0x2fdc26a836f07de 0x26c02680970a9e) (w 0x5ac2bb802f1676 0x3cd21b7c04b0aea 0x1abc18c884312b6 0x22621f7c9390dde)) (q (w 0x1abc421895b04da 0xd2c10981831ea2 0x1c40418b2b07de 0x7bc72189371222) (w 0x70c5f586a50b66 0x7c296852b106e 0x2cec1e38e2d09aa 0x15d40b58577005e)))))))) (q (q (q (q (q (q (q (w 0x25c026809b0096 0x10c19784f08107 0x13442d98987106e 0x4e469041ef809a) (w 0x21fc489889906e6 0x28644ad8b2b121e 0x215c48588af1086 0x24dc48886ad108a)) (q (w 0xdbc04b808303de 0x5ac2bb802f1676 0x392404d804b0aea 0x1bb42ba8577005e) (w 0x342dd83fe8107 0x167204dc02901c2 0x13428289db0236 0xbc041856d0a8a))) (q (q (w 0x15144a98dfd0136 0x15b44ed907109a2 0x1d5a025c04b0106 0x276c282804b0082) (w 0x12e041856d009a 0x32041ceb51cf1 0x26e1278a3d0332 0x244a070ca79110d)) (q (w 0x2ec028827d0cea 0x10242058ef909e6 0xb9426784290d26 0x1a9411985950766) (w 0x14a427c8bbf05be 0x13441aa85e50382 0x14b4852804d012e 0x1ac75482270a56)))) (q (q (q (w 0x2f2c04d40bb8096 0x34ac05d89110106 0x14ac04b8551214a 0x1344026804b00d6) (w 0x2c5a035c98d1ba2 0x65c34982b10826 0x34ac03680a1044e 0x35c0e58b11062e)) (q (w 0x429404b83551112 0x143402585770aea 0xac405b4083809a 0x2de2868bbf0137) (w 0x2d4428680831fd5 0x3c1c02683c3001a 0x215c7eb408380d6 0x244448982a3108a))) (q (q (w 0xd540e5806d032e 0x25c0258575214a 0x65c123827a80db 0x124448840bb86b2) (w 0x20c5e1806d0176 0x1341e1800d012e 0x84a036cdd100d6 0x1172041c359032e)) (q (w 0x384450411b86aa 0x211415188b7119a 0x34ac05b90850f0a 0x6fc041811b1ba2) (w 0x3aa429684eb044e 0x4294006806d0aa2 0x1ac1e180970096 0x2422035c98d009a))))) (q (q (q (q (w 0x215c85a8f370c7e 0x3cda036c2a3108a 0x2334450888706f6 0x1b603688b7125e) (w 0x12bc2308af71745 0x9341aa82dd0892 0x429402680df1bda 0x2a9a041c0090096)) (q (w 0xfc02185990e82 0x15dc0178d7300a2 0x13403582c30aea 0x15dc017808309a2) (w 0xbc6e8857500d6 0x3b9201fc5750aee 0x1b455382490566 0x13404b84d101de))) (q (q (w 0x1c0048313214a 0x15dc035802f007e 0xbc6e8804b0aea 0x1a5a01fc5750aee) (w 0x2d447f5840f082a 0x35400f82270106 0x13401f83c71e0e 0x15d42bb806b005e)) (q (w 0x17dc214403f8096 0xc4c04b83c88087 0x15d42bb802f0012 0x12c852806b000e) (w 0x15dc0178dd1007e 0x2494443403f8aea 0x150a035c8cd1f4a 0x365c671406d8cc6)))) (q (q (q (w 0x24bc46688871f96 0x1bb2041c907116e 0x1ac483403f807e 0x12c629803e80d7) (w 0x13426890ba816f 0x35606a895e81bf 0x134406f8e491081 0x263206fc98d016e)) (q (w 0x37c754852b213a 0x3206fc04b007e 0x38626a8e2d2166 0x1a42077c1cd0c55) (w 0x46e5c9801f044e 0x18ac29b86170211 0x35400685bb039a 0xf0c2bb857502b6))) (q (q (w 0x429405b831101be 0x25c021811b1c92 0x12c01f804d12ae 0xfc4ab811b1c5a) (w 0x12c02680970086 0x3aa4295909c816f 0xfc025898d016e 0x3561158690816f)) (q (w 0x124205bcd0b016d 0x43fc59d802901c2 0x2dc01f8dfd1d9a 0x1aa06fc04d0096) (w 0x2334450831b01c2 0x429404b88b7125e 0x43fc59d8029009a 0xfc6fe804b1d9a)))))) (q (q (q (q (q (w 0x134405b853d017e 0xc447d1406b81be 0x2e4c0e182272126 0x43fc03585511d52) (w 0xfc85280291676 0xba035c0b70096 0x1ac05b804b019a 0x336268803f12a6)) (q (w 0xbc254844307d9 0x33475485511726 0x134025804300d6 0x26a06fc03f012e) (w 0xa8a032c50d00ca 0x3964032854721a2 0x1bd418c811d06b6 0x396403280828137))) (q (q (w 0x1bd418c811d06b6 0x25406f800d0136 0x2dc04b804d214a 0x2e4c642909100d6) (w 0x3aa4025803f0aa2 0x3aa45c980d5019a 0x25c02180cd0aa2 0xfe025803f009a)) (q (w 0x12c01f856d1e29 0x222c369403f809a 0x19743be404b8dae 0x3204628907317ca) (w 0xa6c45788c50f92 0x212c57688450ef2 0x1ab40fc884f0e1e 0x243c47488ff121a)))) (q (q (q (w 0x1342f6890e809b 0x1364888b2f007e 0x14ba032c03f11d1 0x12fc45788990636) (w 0x184c57681aa80d7 0x207c4fe87a70c1a 0xa4c24e831b1aa2 0x23fc7bd889905ce)) (q (w 0x231459588af00d6 0x1762035ce4911ae 0x1a841e9878d146a 0x20e18d827f163e) (w 0x3dec0c182e70fdd 0x12fc04185a50baa 0x2cac46288990636 0x1ac2fc88af1c92))) (q (q (w 0xfc012814900ca 0x136487890d009a 0x2e42a090f7177d 0x3d407e801b0202) (w 0x15dc2ba8b1702b2 0x1ae00a803f0a32 0x24444628f5310fd 0x22bc59582b100d6)) (q (w 0x2cbc724803f11d2 0x15dc2ba833f1302 0x1bbc2d28eac80d7 0x231444c84bf0106) (w 0x20e4748b2b115e 0x6741ac82491e05 0xa240048b2f0106 0xfc0358043176a))))) (q (q (q (q (w 0x242a021c04d0aee 0xa5c6ae406b86ba 0x22c411b8a4a8107 0x42ac4574095908a) (w 0x210c04a84bf0b4e 0x10c59788e9097e 0x1f40c84095807e 0x22cc44e8c830636)) (q (w 0x25450c88c9122e 0x392449c86b11086 0x76c0fc88e9097e 0x10e021803f165e) (w 0x176458784090d2d 0x17d4108820b1402 0x13402180250dde 0x10e6e88575007e))) (q (q (w 0x1bbc1088aef1b69 0x1944218a190086 0x35aa026c911185e 0x1fc63d85ab047e) (w 0x13ec27f828b00fa 0x3cac45388b1111a 0x25e69886ac812b 0xfc0218b3b03b6)) (q (w 0xf7474788988137 0x2544ad890b07be 0x76c35688431432 0xfc0fc80431676) (w 0x22ba04ac8c50136 0x2c7204dc0431676 0x1d6c3818df9021e 0xf7c14b82e7072e)))) (q (q (q (w 0x1c3c0fc89011e2e 0x2864641825d109e 0x1df205bc6ad1086 0x1c0c58e849508fa) (w 0x8dc14a8c81072e 0x7e448c90b905ce 0x213c387884b15da 0x210c50c8c8304ba)) (q (w 0xed440340b98d5a 0xc4381800d1462 0x12fc35688431432 0x320450d8b1c819b) (w 0x33414d825d03f2 0x2ec05b80b907be 0x286459d8c8300e2 0x1ab4427870f1086))) (q (q (w 0x2cec0ed809707a6 0x25e0218095007e 0x21343ff810f0b09 0x1ab44218a191906) (w 0x2dc5318b1c816f 0xf4c03880bb019a 0x12fc67e8c8307be 0x26c04b88c3118e)) (q (w 0x210c50c809504ba 0x1340ed81f90d5a 0x1940218b3b007e 0x10c0d4804d126e) (w 0x215c3b0891280cb 0x2cec03288af108a 0x2cec0ed8a3b0086 0x231401f804d0086))))))) (q (q (q (q (q (q (w 0x17e472f404d9ba2 0x83c56d8db50c56 0x16cc2bb85750422 0x134377803f004a) (w 0x306201fc98d0086 0xfc3764043831e 0x13614588c4807f 0x19648784a51221)) (q (w 0x13fa04acbbb121d 0x19fa04bc6f700fa 0x131204dc21f0c66 0x2de2e6826907ba) (w 0x1bc204bc0970e2d 0x5bc0cf40b99cee 0x33606e8e168177 0x19d206ac7911ee9))) (q (q (w 0x432401f40df8506 0x1fa45168268807f 0xb9c63e913881c3 0x4766aa802e8237) (w 0x4e631a86370e35 0x1a420acc71d214d 0x23120b5c64510b2 0xa2c5ce418f96b6)) (q (w 0x8c4434419190d2 0x24540cbc90d1526 0x666488890f007e 0x1c3c1298d851ab1) (w 0x3b64430877b0f0e 0x6a617c832714c2 0xbe41108d8f06d9 0x6fe2698cee8357)))) (q (q (q (w 0x70636984670b45 0x1592013c03f004d 0xfc2bf41c388da 0x112c48541cb8af6) (w 0x1a9435383b2839b 0x2c7400183e083b7 0x1eec25f8c8309f6 0x4a40e540038e0a)) (q (w 0x22345c0887283df 0x84e17c8d0e8423 0x18f410fc5af0fd1 0x16b431e42278472) (w 0x1b4c1838b408463 0x13046a442498daa 0x2d02144c8f711fe 0x27d214ac6d70c92))) (q (q (w 0xc9c53842b18496 0x21a2161c8c3112e 0xc4651283270a6a 0xb72189c5590b41) (w 0x1a5a197cae51c9e 0x12fc5b0433f82d2 0x32845e78f7886db 0xdee0cf85d886df)) (q (w 0xfa4774802d1ddd 0xf2601f836c8767 0x2de46ff43dfa03a 0x28944348787143a) (w 0x3cda1f7c87f07db 0x7ee462887f03f6 0x21fa0dcc1b9057d 0xfc47b42bf95b2))))) (q (q (q (q (w 0x8b2202c91507ff 0x1d5a205c4b5003a 0x2bd4396440f8a0e 0x1056622886c8827) (w 0x115c65882270ded 0x1fa2214c9c709be 0x208c12884290462 0x3cc22b8717002e)) (q (w 0x1b2c36384df03c6 0x3ce42b89c70982 0x1ab2118c9df0d5d 0x2be449d44298d9e) (w 0x3a645f444498cc2 0x2c3c2058eee8897 0x1bfc2d587e88817 0x13242d687e888b7))) (q (q (w 0x640e48e9488bb 0x11f62ac84f088ef 0x1c4c2ac81f50da5 0x1a40a780b4894b) (w 0x12d62fd8c34829f 0xc9c13f82350425 0x12d628884b48427 0x1e41e78aab1c49)) (q (w 0xf3e0c68281046a 0x2fca262c2352059 0x35408c44d39616 0x31c098831f00ee) (w 0x4664bd829481ab 0x922098c4c1139d 0x440fe41198232 0x1e403e8c7b0dee)))) (q (q (q (w 0x347450c870b04ce 0x9a408b85a90b96 0x179c2e3869d04da 0x634147884b101e) (w 0x30d2008c84312b6 0x3c25141fd8a0a 0xa5614884de84cf 0x23a18fc42109c1)) (q (w 0x11ac49a44218a9e 0x238a26ac4ed09e2 0x24b4493891f1012 0x13e6016836089d7) (w 0x111a28cceff0ddd 0x1894313855d0b72 0x7a42a48d550da6 0x38545a086410daa))) (q (q (w 0xec425584468a57 0x14b631389710d2a 0x14be1738d7b11d1 0xf7c3a88777118a) (w 0x14de2608afe8a6b 0x19f22a3c4c71399 0x17d402c455d893a 0x1b8410186e48adb)) (q (w 0x15de3d688548aeb 0x138a2bdcd3b19f9 0xe4e37d84c30726 0x130e37289bb17e5) (w 0x1bfc2bfc42f0a41 0x3c2120c23f0482 0x28ca078cb450aea 0xd6c377459593a2)))))) (q (q (q (q (q (w 0x16667248597805e 0x7ee47f81fb1225 0x17522e5ca1d09f5 0x3b545d945cd8b66) (w 0x1bb471384891d82 0x263c89745d78b66 0x28022b4c3df0ad2 0xd041c545df8a2a)) (q (w 0x3442a045e59d8e 0x17b62638a2081a3 0x1ab2306c65b1251 0xd0416d406580ca) (w 0x185e2d48c5a8c27 0x42c230dcd350d8d 0x1546ca463f83a2 0x364c26f8e0b00b6))) (q (q (w 0x28246c940558982 0x22ea322c6c700b7 0x247c46888a5166e 0x16c4641465796ae) (w 0x198e41885828b63 0x92c33ec4db1e4d 0x1f8c7f18ade8cff 0x339c47446c18f0a)) (q (w 0x21fc14488c48d93 0x1b3e65a8c128513 0x160c06584730e9d 0x48c1b044738cca) (w 0x34023a0c2e105b6 0x1d16487886d0ffe 0x376a3a7cad315e5 0x13c23adc9790ac2)))) (q (q (q (w 0x36423d0c069020e 0x118422347a7869e 0x219a3d5c6250c56 0x31e45f6416d82da) (w 0xac27c47bd847a 0x1ff60038cd289f3 0x2d8a400cac51569 0x3ba434b48078916)) (q (w 0x3f240ba89729013 0x15cc01741759306 0xe3c105822e9027 0x2aac56c422f8712) (w 0xbd62f782f49037 0x1b52409c5711025 0x19f240fc6d31886 0x1054679417182e2))) (q (q (w 0x19f62b8802e882b 0x70e36b81c30da9 0x160a411c091027d 0xbd2099c5850266) (w 0x168a17acab51062 0x19f2418c1530a26 0x3c2233eca431ada 0xc2c73a48378452)) (q (w 0x392433e48419682 0xd1601483448cfb 0x1a3a428c2090d21 0x44cc00f485988ca) (w 0x1b4c36a810710b2 0x218647a851a90b3 0x404c2b483311b4d 0x15a688788e501ee))))) (q (q (q (q (w 0x1e342b491410cad 0x1a84434870d0ede 0x3ce4595876b0eda 0x44f440485d28ad3) (w 0x2aa400646578d4a 0x20242e986a30b6e 0x1aa41d585d28d43 0x2c3a350c6a10b6a)) (q (w 0x9342e9800d07ce 0x1a9435386571efe 0x1ae435d8c8b0d42 0x17642db8f04849b) (w 0x146c34b840917ae 0x133c12682af0716 0x19345a1864114a2 0x2164505810101f6))) (q (q (w 0x1752126c6bb0d72 0xb841af826f02ee 0x320bbc24505ba 0x4ac3774087810e) (w 0x39243768a45005e 0x294428d8f5b0813 0x5dc60686b91686 0x282c07d86bb049a)) (q (w 0x2164320864d099e 0x93614488e882ef 0x932144cd491101 0x25f452889bf181a) (w 0x2164320864d1686 0x1794522802e849b 0xdb415785692136 0x4044be864b0a2e)))) (q (q (q (w 0x1aec3268b431416 0x3b822b4c6410d72 0x9342b48899046a 0x5dc79c864d1686) (w 0x1bb22b4c8590c82 0x29445874657974e 0x195c42c864d0c82 0xd341c546a18ad2)) (q (w 0x22bc11b8534910f 0x133c44382af140e 0x3ce4505810101f6 0x19345a186df0c82) (w 0x22260e586ec8a6b 0x195c35091370a6a 0x193452881770ad2 0x5de35d88590c82))) (q (q (w 0x14d6377812b0dd9 0x5cc0cf45699112 0x382350c5d90ba6 0x271c3c68a691fea) (w 0x21fc54d87e30fd6 0x405419989151656 0xdb41548379055a 0xdc6d040e184fa)) (q (w 0x1c427d87eb0e8e 0x2f4c1e9804f1552 0x371435186a50b6a 0x82410381690bb2) (w 0x2804070822d0416 0x282c08280fb0f06 0x25f45a1836d02ee 0x2164320864d14a2))))))))) (q (q (q (q (q (q (q (q (w 0x43e40ab8734809f 0xdb43f487e311d2 0x93482c86b91e72 0x19344be8b43009e) (w 0x8b2027c8590c82 0x1bbc35d83790416 0x21643268177009e 0x38628c8568809f)) (q (w 0x2f2a0abc8130de1 0x33c441c4177999a 0x21bc38788ff115e 0x93637282af04ba) (w 0x392411686570815 0x141c285864d122a 0xc3435c850f055e 0x1aec42c8a0b0dae))) (q (q (w 0x2fbc1264333809e 0x376c283850f0666 0x282c02786d7061a 0x93635c86bb10b2) (w 0x20e4199c2370fb9 0xabc12e88e9115e 0x934505830d1bb6 0x13c36b82e510b2)) (q (w 0x3d6a2b4c6bb04fa 0x1ae46ed85690a2a 0x16622b4c04f0dbe 0x146c48a85999aaa) (w 0x38448a4657855e 0x15a432b85150556 0x13c36b830d1bb6 0x1ae435d88591416)))) (q (q (q (w 0x8b4204424d849a 0xabc32689151c92 0xc3435c824d0a2e 0x1aec42c8a0b0dae) (w 0x9346d79033009e 0x23a2027c04f1bb6 0x131c47b424d8982 0x10263ad8a56861b)) (q (w 0x13c2fa90a50049 0x1634694871a8ad3 0x1e3402f8c3d0362 0x271c3bc87c1101e) (w 0x1f8c3f387eb0fc2 0x242c87c828107b6 0x177482c8899118a 0x235c02785fb0bea))) (q (q (w 0x1636474804f0bf6 0x195e3c5876f15e5 0x22bc47b890b21de 0x10242b4804f0bea) (w 0x13c2fd88d70b1a 0x17ec32b88d68b1b 0x17d4485856911ee 0x40544574657809e)) (q (w 0x195c13483190662 0x17d44858281031a 0x2b043f54657809e 0x245452c88e91d62) (w 0x242c0c682810cae 0x17d482c889911ae 0x195e2c6804f0bf6 0x21ec44a83ad11f1))))) (q (q (q (q (w 0x1a7c34d84c711aa 0x1bc62b4830c875b 0x7400c8565213d 0x23e426088ea803b) (w 0x231411b852e8e6b 0x29943f18779115e 0x3d6a3adc90b09ba 0x1634378875b2246)) (q (w 0x251a42cc04f0bea 0x15c54b8c3d105e 0x1de43e083290656 0x287c3e487e1138e) (w 0xf6c3f187e71446 0x231448590f511fe 0x1bc42ee88590abe 0x245402785f509ba))) (q (q (w 0x1f8602785fb11ae 0x13a18dc31b0f79 0x44d458f47bd94be 0x207a417c90b07b6) (w 0x3854320862308be 0x13c2fa85a51e72 0x1634891882f0ad2 0x1374378804f0bea)) (q (w 0x367c2c6482f8f7a 0xaba2c6c7e1105e 0x157c28d86bd1b3e 0x1f8426e804f0bf6) (w 0x17d43ad47e18b1a 0x16343de86f1009e 0x7fc32b458d8fc2 0xdd4593475b8b1a)))) (q (q (q (w 0x15a436a86d3103e 0xe3a1bac58d09ba 0x17ec00a90111642 0x1a242c682a909ba) (w 0x146c505814d009e 0x26f402785fb09ba 0x2bdc13c47e18b1a 0x1b4c40f837508ca)) (q (w 0x15a402785f50fc2 0x1f862c682a909ba 0x2c0d086e71dc1 0x3b742468f3907d6) (w 0x274c34686891346 0x17ec80a8389071a 0x20dc02785f509ba 0xe3a1c4c58d0552))) (q (q (w 0xdd4325868913a6 0x21441b802f0712 0x15e428d87e1014e 0x26f43ad804f0bf6) (w 0x13742c6801d0552 0x274c4fc401d8ad2 0x72053c64b0d12 0x29c36a86d3183a)) (q (w 0x195c2c682a9009e 0x7452c88e8803b 0xf6c65e8a64814f 0x3ce488d8afe86eb) (w 0x177401b85591c2a 0x13c2fa86f10f7a 0xe366aa85968713 0xdac24b82170435)))))) (q (q (q (q (q (w 0x35409d8cd50802 0x231447f800f0532 0x1f3c3e0870f10fe 0x29943f187e70fd6) (w 0x222423886ef0632 0x295c172838d0a6a 0x17741ed83891c92 0x1bc43de86571856)) (q (w 0x13c2fa890b009e 0x74474856911ee 0x1024474404f915e 0x76053801d009e) (w 0x74283873d0d79 0x2f64245912c809f 0x1bb409581cb0a32 0x2202053c5b30dde))) (q (q (w 0x315447d40d594ce 0x2bb4395421b9106 0x3543ec8a148713 0x23ac480873511b2) (w 0xe3646388811232 0x23b447587071125 0x1c1c440438f91de 0x86c47644979106)) (q (w 0x240c82f89048437 0x3bdc4604569912e 0x21d22c6c8bf10ea 0x21d22cbc8bf14ce) (w 0x148a325c2990526 0x16c53045778aee 0x6a614981a880b7 0x195e72083430da1)))) (q (q (q (w 0x143c4bc843f0971 0x10840a4854b0dae 0x10fe5528421807e 0xfc25cc08f1eb5) (w 0x194c0fa86d68d1b 0x1186369801d08c2 0x10fc01f808f0095 0xb3c88046d1803a)) (q (w 0xdc10846e78056 0x174c01783d32036 0x75c0bc81830dce 0xc2c61189bf176a) (w 0x3436b89d308ce 0x2d4c58186a909ae 0xfc04786d1148e 0x10fc0128bcb08c2))) (q (q (w 0x15ac29c4179803a 0x1aa426b8a91056e 0x340bc85f91eb6 0x2d4c58186a909ae) (w 0x11845e586d1148e 0x10fc012803f011e 0x1e4c7f94179803a 0xf043c941d78ed6)) (q (w 0x75c850833116b2 0x75c154827683af 0x75a108c5a50b9e 0x75e2d28211137e) (w 0x8461548715137d 0x84459581d7115d 0x2fc72a86a9122a 0x274c4d185411606))))) (q (q (q (q (w 0x291c5a986d705ca 0x10fc012803f011e 0x1b440bc84d9003a 0xfc21f84b882f3) (w 0x1af4156804a83af 0x23c0bc81d70a2a 0x23e00e843f007e 0x75a0bcc49d0829)) (q (w 0xdea047c08f0a92 0xac06d41d7805a 0x3be206dc4d90012 0x134406d85431e5e) (w 0x2dec2a290c081b7 0xade51289148423 0x24621bdd04d1f11 0xa7c46b841315a2))) (q (q (w 0xf067bb8f3909d6 0x35da20ac12b15b5 0x37446da862b02de 0x12244d6443f8b66) (w 0x14d41aa8e530396 0x1bbc74286ed014e 0x8c33b44618b66 0xc644f340218042)) (q (w 0x3ac1ca89608047 0x188a26bc5230a42 0x136668d88531b86 0x16742d18571096d) (w 0x169c38e883e896f 0x3012275c3db098e 0x35bc62b858505e2 0x28643ff8b490d96)))) (q (q (q (w 0x210c42689f110ae 0x1382178c4c7108a 0x272c35845398d3e 0x12fc4f54571897e) (w 0x12fc51486b08cef 0x41608280b28da3 0x1bbc1ab83550239 0x39241ad811c8dcf)) (q (w 0x299403c8876823b 0x3de07b8fb109fe 0x1bc6034850f0169 0x22f2383ca6f0115) (w 0x24ca38aca7f1532 0x35447545318a62 0x21dc634887c81ab 0x3fc07a863e8e6b))) (q (q (w 0x1b848178fb481eb 0x13041dd8aea8e7b 0x21d461b88728eb7 0x1c04447bd910a) (w 0x1e00380e28113 0x38a045c0090115 0xc400640098012 0x126024800c8063)) (q (w 0x32020c0410019 0x18c0064047808e 0x36069800c80c7 0x1e9a069cca3011d) (w 0x26047de40e3848a 0xa1e06c82868f4f 0x440a3ecc23d19bd 0xa4c0d54125824a))))))) (q (q (q (q (q (q (w 0x19635580648357 0x34a234cc6c50d31 0xd9429747e18d3a 0x46e11b811a8a5f) (w 0x66c3f3c1bf0d51 0x20de2638a76905f 0x6e21f9c3f309bd 0x1bfc37d8727065a)) (q (w 0x16dc7d741b9847a 0x15c12b432d8b6a 0x3cc6c9483f8476 0x4442c240f3938e) (w 0x19a419486e290b3 0x21ee19586e490e7 0x211442b90830ae1 0x66c04345718d62))) (q (q (w 0x222e4e18b44910b 0x284a446c8130dd9 0x22561498235064e 0x128a44dc5171821) (w 0x1f8c28089b500ee 0x1de1ed84c70f7e 0x2252251c71115e5 0x19b403b47118cc2)) (q (w 0x1efe2858c1e8cdb 0x2222f7c5ef0d09 0x141c35c4089824e 0x22562838a008d0b) (w 0x22863778349014d 0x8c2452c2ab104d 0x22b614288a785fe 0x22c635689dd1719)))) (q (q (q (w 0x39ec45bcaf71025 0x52e0a588869173 0x221e02281210011 0x4864438121000d) (w 0x221e2fb84a90d1d 0x21fa45dcfd90d1d 0x446c20948c18532 0xa4c46248c3922a)) (q (w 0x242c0c38374918f 0x18dc38d86ff0b5e 0x382c02f83b7121a 0x61e6c984df1962) (w 0x61c3eb8a1921f1 0x68c01288f706da 0x1d8c474914111ae 0x3ddc14d891104fa))) (q (q (w 0x1e0c48988c1118e 0x9f47bb829b1222 0x23062898c2c830f 0x10d400f894521d9) (w 0x12ac7dc856b0eca 0x231e31b896a886b 0x1dcc0b048d5921a 0x18dc09c86fd0eb2)) (q (w 0x2d2c1fd83f9121a 0xce408b85890a06 0x19e446a811110f6 0x2864425870b1772) (w 0x15d4372884d0ffe 0x58635888431386 0x5821fdc66f1219 0x1ffc5a48c57192a))))) (q (q (q (q (w 0x210c42689f11386 0x87a0b0c8ff0d62 0x8a4348421f847e 0xbbc199423f805e) (w 0x2792199c6c5030e 0x1c444c85898552 0x52447b85b11a7a 0x61c0078333115e)) (q (w 0x1d66474805d0d8a 0x21fc3ac8dab11ad 0x2762361c6c30d0a 0xa7625f829d00ba) (w 0x22ba3accda3047d 0x259c12a47738666 0x1de4177823708ba 0x8d410088d491c3))) (q (q (w 0x3b1c48a8a6b1afe 0x23844578e270682 0x19e425f829d044e 0x2114258810b06ca) (w 0x28644ad89c30e2e 0x61c2f886b31086 0x2ee425988d70d8a 0x18d4073871f1042)) (q (w 0x2532100c90d0c6e 0x21fc284814f0252 0x23a41df855b001e 0x4e43e087b10402) (w 0x7c35980e71096 0x61c00a822b0be2 0x123c48686350d22 0x244425988d70962)))) (q (q (q (w 0x18b45dc87590d86 0x2e2420242018d8a 0x160c250847513f6 0x19e45a480170faa) (w 0x243431a86371772 0x160c247868e844f 0x21343ff8bb90c5a 0xbc214ec6b111fe)) (q (w 0x32e4609808105d2 0x1b2c29187490e6e 0x27c442b87cf1a46 0x43c1fc86ad108a) (w 0x2e2426385850b06 0x61c35842f197e6 0x1b1417887fb13e2 0x4e2178c90d0c6e))) (q (q (w 0xbec3c3880d016e 0x369c70e886910ce 0x61c48688c520a2 0x24443b188e91e72) (w 0x242c3628899031a 0x68c29b40b79e92 0x3d2405b914111ae 0x23dc79c88e91772)) (q (w 0x242c4888763004a 0x416455e8158816f 0x22640c680b7122a 0xdb44858187121a) (w 0x1b144888763004a 0x1f3c3048520816f 0x43e446b87e31be2 0x3ce448686bd0a2e)))))) (q (q (q (q (q (w 0x9447b836d1216 0x68a09cc76311d2 0x4e609c85dd16ea 0x137401280f311ed) (w 0x416a0accbb90cf2 0x56447487630556 0x68c2e441599e72 0x3ce41ed81591016)) (q (w 0x37320acc8d71216 0x68c55b911b157a 0xab41558839118a 0x1e144858f390122) (w 0x4e448843bf9016 0x5621dfc911077e 0x24443b1802506da 0xc3601f830c82b3))) (q (q (w 0x4164791871d122a 0x56415682ab0346 0x2444485890d077e 0x1d4442a8a6082b3) (w 0x245401f8ed106da 0x56446290590f2e 0x226405b818d055a 0x24444858f391772)) (q (w 0x2dc1558138816f 0x16bc04b40b78d56 0x216c50e8c870ed6 0x23fc25f8a610f92) (w 0x174488887f0a2a 0x18dc11a86bf0106 0x14da09cc90d0c6a 0x26cc46b867d2236)))) (q (q (q (w 0x242c79c8bb90552 0x566474802511ee 0x18b41e7914311ad 0xbb444c887f1216) (w 0x68a1dfc0b71772 0x2ee415481591366 0x1f5c6c94159877e 0x1740ac90590ea2)) (q (w 0x23a401288f706da 0x3ce405b887f077e 0x5642fa86c282b3 0x1a341b641599772) (w 0xa1c2da85d4877f 0xa45dc85f5033e 0x2c2db836887f3 0x17d4015834107f2))) (q (q (w 0x378c2ec43699772 0xb4241837906fe 0xda411f868f0d22 0xda65dc85f50c5a) (w 0xaba1fccab11465 0x3b6c44445378122 0x18b42fa80371176 0x1e0c29b81590d1b)) (q (w 0x17640bb8a0282b3 0xecc37686ef0a32 0x28046458037015e 0x16d415a85f50f06) (w 0x974346815910fe 0xd6c242802e82b3 0x392437686ef0d1e 0x226401b81778bea))))) (q (q (q (q (w 0x21fa0acc62d02b2 0x22542ef88e90666 0x74489815982b2 0x3b444df840a8667) (w 0x1f745c088e91132 0x8241e984830306 0x1a3c34885d30baa 0x61c31685f50666)) (q (w 0x2ee436282ef046e 0x14de79c8c208667 0x242c579871d0fc5 0x1a3611b84c7121a) (w 0x3b4443f87dd11d1 0x14dc34688d72282 0x8dc5dc82b5098e 0xfc01b453785de))) (q (q (w 0x345a38fc5810d87 0x17d405b887f0276 0x61c29b47379772 0xccc43f45378d8a) (w 0x160438f88f70a6e 0x14de28786b88667 0x46a199c3330e6e 0xccc47483bf0afe)) (q (w 0x1dec3d6890d0c6a 0x216c42a81e102f6 0x1c7c47b86cb06fa 0x61c17782370b02) (w 0x3b6c11f411b8d8a 0xdc5dc862d1176 0x46e08d88c50b02 0x1a32199c0b710fd)))) (q (q (q (w 0x46c2fd88d70bea 0x1b0c47b411b9772 0x46e2c0811b077f 0xba2bfcf392275) (w 0x18b42ec819d110e 0x21a346cbb90bee 0x17dc544868d177a 0x221413940879772)) (q (w 0xd1c3fa82a9047e 0x1b0e0388b4c8d1b 0x17dc316868d1222 0xf4c36281871772) (w 0x1a3604383e307ca 0x216042846f1055 0x11be0a484d11c2d 0x23dc2638f7d09f9))) (q (q (w 0x7bc08d88af08de 0x24448a1807111fe 0x23140428da90d86 0xf4c1f283e30d1a) (w 0x2ee42fb862d010e 0x1a3a042c6c5030e 0x2ee425985f70c5a 0x23a425f857a810f)) (q (w 0x131c7be84fa83df 0x2ee476881ee88df 0x28643ff822683df 0x210c42689f11386) (w 0x23fc0f789110d62 0x1b140c3887f010e 0x1092043c3d311ae 0x1ce439886fb00c2)))))))) (q (q (q (q (q (q (w 0xf408b80810992 0x1b445a4850309f6 0x23dc01f89150dca 0x1de44e18a191712) (w 0x1ac4422884313e2 0x23fc048825d1222 0xf63628187114a 0x2434457860b204d)) (q (w 0x3cdc70e88550f1e 0x231417c835b122a 0x39f401741ef8632 0x89c1a881ee844f) (w 0x2ee425985f70c5a 0x21c89f803c83df 0x2ee42fb862d07a6 0x9bc2ec403d91ae))) (q (q (w 0x674143802e810f 0x2a243fa808704f6 0x3bd413a40878bee 0x3d6a043c7f5010e) (w 0xd1c0f78b3106b6 0x23120f7cbb90bee 0xaac48880838106 0x1fd40f78275054e)) (q (w 0x2165dc8085010e 0x2a24043c351050d 0x23fa0f7cbb90bee 0x2ee425a88af0236) (w 0x2ee42fb829c844f 0x23a214ec6c5030e 0x244414e81fd0ee6 0x2ee42fb81ef044e)))) (q (q (q (w 0x216042801310fe 0xf404281f1005d 0x8945dc88d70bee 0xf646b8bb90bee) (w 0xf2042c3190dc9 0x2ee431688d7110e 0x6747e68cc6807b 0x7c61fd88d483df)) (q (w 0x1b140c390d1153d 0x89624586ec83fb 0xd4c0bb81fd1221 0x2ee431686ef0692) (w 0xf9c1d94177807a 0x2ee42fa803d07e2 0x7cc18c8d8283fb 0xb40bb89151f3e))) (q (q (w 0x8e42ba8948844f 0x28743b589c31c22 0x29841ea885b10aa 0x89c47b84c708de) (w 0x16943528159115e 0x44b42e98bbd0062 0x245401e847103fa 0x2ee42fa88c502ee)) (q (w 0x22bc043802e83fb 0x174c2ec8159033a 0x21e2fa83e9225a 0x16d45de83ab1619) (w 0x17d401e83f1010e 0x2432043c1fd1772 0xf443d2876b0c0e 0x23a410a84bf1b02))))) (q (q (q (q (w 0xdc11b88950d22 0xbe404388af0642 0x23145dc862d0bea 0x1b140c38177122a) (w 0x122c243853a810f 0x6766ad8a9e82b3 0x24420fec6351219 0x23140c38087033a)) (q (w 0x15d2043c6c5007a 0x67654f88431386 0x21c5dc85f5137d 0x89c0ce8910844f) (w 0xf40c38177122a 0x17c4453419d8d8a 0xf5c4fd8400853b 0x7f4007829d11aa))) (q (q (w 0x270c42587c10be2 0x1e6214eca9f1086 0x654111833b0e76 0x65635583d70dca) (w 0xa740ca88a711a9 0x2a7c42189c31432 0x245412e81fd0be2 0x21c0c3836502ee)) (q (w 0x6560ce86c5007a 0x331c0f7832d1ae5 0x15140508435005e 0x140c47488f707a6) (w 0xc6408b84bf098e 0x28643ac86e51c22 0x654421810b1386 0x89c4888a9f02c2)))) (q (q (q (w 0x5dc48a8087030e 0x2ee431686c5007a 0x22cc0a9909a807b 0x31645fe866f10fe) (w 0x212c3e082291466 0x2ee435788431386 0x2bdc25888ad11aa 0x7f43168161168a)) (q (w 0x17dc46b803d1132 0x1abc42189c303f2 0x1b145dc81870bba 0x23fc62386ae810f) (w 0xf5c03f81b88143 0x13fc48688af0066 0x59412a8d1509f6 0x1de43c88a190eea))) (q (q (w 0x2cac42288430fd2 0xe2c26382e50d66 0x23dc24780a10b22 0xfc3798e2715ee) (w 0x177401e88990c5a 0x17dc46b86c5030e 0x2452019cbb90452 0x2452019c033010e)) (q (w 0xcc18c834b15e2 0xce36281870bba 0xb0203fc31915e1 0x6144638c2705e6) (w 0x31744ad8bed0312 0x8f442288430f22 0x183c29240878c6e 0x1e443e780c7058a)))))) (q (q (q (q (w 0x11c43578845010e 0xfc1a688f7005e 0xc640fe807f122a 0x243444c88af047a) (w 0x1b140c38033007a 0x389c790407f8bba 0x210c4e1831900fe 0x177436281870d5e)) (q (w 0x8c40768a1080ff 0x15d4372833911aa 0x22640fe8157122a 0x270c42287cf007a) (w 0x61c01986af1086 0x1b1447b807f0bba 0x2b64178408788e2 0x286401e88990143))) (q (q (w 0x235c35788f71086 0x17745dc81870bee 0x21e04388ff0d8a 0xcdc37186711219) (w 0x11ec3048bf482c3 0x3b42928523073a 0x31640f881778462 0x21143e781fd0aea)) (q (w 0x61c35788431386 0x42c36288f70bba 0x21e0198087005e 0x24540ab80a111fd) (w 0xf444c88f7010e 0xcc35788431432 0x1b140c385f711ae 0xce03f85dd1772)))) (q (q (w 0x18dc33788ad12d5 0x31643728339121a 0xfc48a816103fa 0x1abc42189c30066) (w 0xf444c85dd030e 0x1c6448640338d8a 0x211442188571116 0xa1448a8b9b0d62)) (w 0x3fc03d1132 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6936836649909437185741271085596696),(2,224854557343762),(3,981874339568910491),(4,981891931754954907),(6,873801142919995547),(8,1697923587354976311),(11,224855228514332),(14,16980582641),(16,13503521126143666995231),(17,27717525631),(18,136904634491092),(19,136355080093915),(24,13020446739),(25,70730757670631780555628653),(27,17047486523),(30,1053969318679650413),(31,2089179),(32,106663500800149),(33,59485244981182858766646842181810511890),(34,106663500800151),(35,106664641708183),(36,116011497177239),(37,9335133493865228009658),(38,105561236906039),(39,1139547610023633048),(42,102762052357510998442393625),(44,16107167803),(45,562999986905161748),(49,873787398689071253),(50,206724293787769),(51,959373384130732181),(53,126457259958377),(54,8634076146023964139674),(58,93696436745360302324047897),(59,69122127668213895931484352960574726152),(63,9371999958759239524461),(65,12885926009),(66,25637150847),(68,105014300442775),(69,107214598766743),(71,139104932937947),(73,12988048112296506105877),(74,16644964457),(75,846775772654704574947863576604),(76,68723436617764),(77,111225344864161332294328365),(79,1080987070704001230),(82,8117526774614708134039),(83,9408897950512930357434),(88,15238154651146542121142),(91,9187532517474267275373),(92,140202632396993),(93,100067236470951),(94,140202632241327),(102,579423041849166354041236054175),(104,8117553796212875059357),(105,139104932815041),(106,12544821914595224240210),(108,873801142920011931),(109,4746633558828592164742293596881048),(111,4611956264644955545620),(112,1148541063168213174),(113,1058448729051619482),(114,76472601789873624123146395),(119,8670987641422529978526),(120,945892580172066501412654604332),(121,1878069771607171157),(122,1058448727709327517),(123,12618608884295006355538),(130,66799940656189649328455816),(136,210015244001311),(140,139103993340091),(141,9187532459746953797691),(142,140202833600695),(144,119857237680279),(146,17114063003),(152,3357690258173146202137),(153,106389641527122481308205081),(155,193520556285977),(156,70730166897393679175524407),(160,9150666051479267770566),(164,136903896236219),(165,9408852893623519674527),(167,68010047306115776165101704),(172,990912328639307975),(180,1044962122311016623),(181,1085496718383661229),(182,210564866211905),(184,1040451374918459555),(186,8080547705979137286298),(187,3858199080636083326332632854731628419056123933),(188,4685981954811332403259),(191,126451421405291),(195,138554169466937),(199,58033051536487866054803515),(200,210564597424183),(203,1053942376886640753),(204,1117024664688484534),(209,15436677225),(210,9371999958214516793416),(212,572025876515315762),(213,68727060570174),(214,139103993340097),(216,169329153163309),(218,69826572197947),(221,1039901975123070872919157989426),(223,14295916706),(224,9335065932173967728800),(225,9335061427474560155804),(227,1085496717980688557),(229,123160269275294),(230,210023768522982),(235,8560329695527897055394),(237,909835989534924979),(238,96725429056287803458338861),(239,72846340934461935582716095),(242,29017208394613598349262876),(249,70729171052474814881349786),(251,8707903658564343349445),(253,1135030264286101656),(254,128651249950797),(255,17114341559),(256,579426064606504804026812440685),(258,130870278536229392593797158),(264,75264266360667489172652181),(265,572025876515315732),(268,13577375657532292988975),(269,12544839932296295546986),(270,14315105791298295660616),(271,1878059873988960291),(274,17114456263),(279,8855306453475109732512),(280,563016480854605880),(287,8892393620597238145182),(288,119998653225586146010390579),(289,11438125340071033815102),(292,139104060448955),(294,14227824723),(295,69823804956933137469309123),(300,131957099847805),(304,563012082338439227),(306,8377521562812139998024433421180951),(307,54500619714577705045194296600331272217),(316,8486358059002946240662),(323,8633950029289935356063),(324,69518842897460079259959361),(328,193520556679237),(330,12988039105096849178701),(335,1080992568865448047),(337,1693459025222631545),(338,100065759666233),(344,846779545894019226),(347,210023767089207),(351,188026689642551),(353,93700016026269975455727638),(355,105565599031351),(359,1044962122311393487),(374,1121520016569147575),(378,508967237542551617),(390,2089043),(392,69823350890518),(393,1139534415078662331),(394,37056611910404247012571990770710708360),(397,29621708139352918277414950),(399,4169401056556961308692),(402,170428664832031),(407,76169411041232687958540437),(409,9187532517472388096024),(410,210015244214303),(415,8892375605650315149487),(418,72846045642422325089788056),(430,109959283810407),(431,579413671530262612657850040474),(433,105565600006207),(436,41376968024641512597122104169402966125),(438,14631469139),(439,1144019870952112191),(440,23019364460),(441,170436517363774),(442,3837386691974779183142),(443,1053939631262097570),(445,864760955832991799),(446,562982942528651300),(448,1121515067424612513),(452,202866472665138),(454,4868347825002361810382250105307238),(455,594281949503887124846892171314),(456,12175729348854992699467),(457,118789505945952442181124114),(459,4464580473188065361940),(470,8486484168588538347603),(476,2454382035424650360955649030078492),(479,15033122875),(480,628949711139100025437410885729),(484,17114497107),(486,210568691777598),(487,56629748228121),(488,69827377872956),(492,93696437056135067039440951),(495,14228111443),(502,69823350890521),(503,83571407069239),(505,12544168821176234745927),(506,1612350796187099191),(507,67103537305263849730162838),(508,170982581428279),(510,1860092211704021144),(511,2089050),(513,12101532530700077006873),(514,1032282),(516,139104395894971),(517,72846340929951188659994798),(518,11806997194242870411324),(519,1121520016971964564),(520,767586904140674781940600422438),(521,4685968447862754525257),(522,8560329705974935437503),(523,572025879401054268),(524,959373384130699413),(525,8560262138234816569415),(527,9187518994583979081924),(528,139104932815035),(532,563016481123401788),(536,11806997194242870714520),(543,77077692010589831262904502),(548,69827109462119),(549,37782916652443498103365680),(553,115460667695267),(556,15200603549482059644996),(557,126045163873535462872596498),(558,229255355588658),(560,1148547113099460790),(567,68725584216129),(569,479135186863207427801725212390036580032530),(571,1139539913509134509),(574,9335065929974743187604),(575,15938482319629830668358),(576,227066198753383),(584,864793395251576953),(587,579425457228504960079600435224),(589,193521630584909),(593,463924094040612896),(594,139103322153133),(598,186927177965650),(603,631421963886746561797303107744),(604,1144051209583943892),(605,1121528813870399686),(609,69825095778326),(610,188572821504055),(613,138546586157112),(614,218259165700130),(615,15906611389),(617,69826371084310),(618,71636972352453842398707867),(619,7017939052736411423867448345141266),(620,76171182131347190133096645),(621,119860996235427),(626,11437233557518980341782),(629,3948067152568141668402),(631,14094319715),(636,1144028117692047542),(652,1148531717319377078),(660,67405768890801585246396594),(661,1148557009375551713),(662,40047780603586881050628545712923951260),(663,11364149196093332611122),(664,9372081002115880681535),(666,2089119),(667,136904768659609),(668,186922681393172),(675,33249297426094277687582770),(677,1139547609621004501),(686,37783101322573159687004233),(687,139104395993275),(692,72544183262010625554645074),(694,1121524415823077435),(696,563016479579676728),(698,25636626479),(699,209463072669722),(700,139653010940122),(702,1121515067357446296),(703,1053968765031194683),(707,235851754373152),(708,1121502422638190742),(709,25502392365),(710,623987674079284936485267570744),(711,129206039650474),(714,572023677089415223),(715,12544740838806815129664),(716,17114603703),(720,1139531666299592891),(728,3136198707855128428552),(737,66499000725603520987332794),(741,28253503558),(742,129208187412646),(747,1148547113099583681),(751,1121528813870391449),(754,7527140879617729233055),(758,69825095843902),(759,13577312604387120062529),(761,8892393620597372362925),(774,9150665994297548857451),(777,7121289991998116544671),(779,1878057675569782834),(781,563009333156790346),(788,855786745887121574),(799,1058449279075770522),(802,563009333156814868),(805,12886147129),(807,138554573168874),(808,8670987632625430446250),(810,13577312605488510984257),(811,1148557009912078523),(817,24763965520),(818,193520556580895),(822,566289343781147804401633722648470021677064),(825,210015244574799),(826,562982942528651284),(827,227057674657871),(830,140202833617079),(831,1040451374918623395),(832,4612095892726682681364),(834,136904768757973),(844,1080992568865980541),(848,1044962120432009390),(863,68723839262740),(864,1029997245550908808365240410162),(868,14228324407),(871,22971730593167032052834327),(872,66526158307384),(878,229254751731747),(883,17114603707),(884,8486457146987082793022),(888,75263491304648328705392776),(891,213859441066002),(892,846779546229620799),(893,216058464321554),(894,216059135492124),(895,218257487577106),(896,222655534088210),(897,22951403539),(898,224855362748446),(899,124257028997271),(900,194071923327032),(901,3481897),(902,3514709),(903,3547457),(904,572019281995767863),(905,139103322153148),(906,911184322289079305327239561313),(907,213310356422684),(908,14020097521898861977630),(909,217708402933788),(910,1878059875398467634),(912,126941195826498353548836900),(913,213860246470686),(914,869299194036461723),(915,217708537167902),(916,14905446649199556313122),(917,233103042428978),(918,13208364209916567371849),(920,3219733),(921,3252501),(922,12987588814960818585624),(926,14094393462681389973631),(927,3350807),(928,628931575333132726761755623594),(929,3449113),(930,210572584484961),(931,3547417),(932,3186971),(933,3219739),(935,508963389252001865),(936,227055728476210),(939,1013430327178862740),(941,4464580490232441970761),(942,68010194893607204887429272),(943,25703718971),(944,208915598417979),(946,1085497266528592045),(948,8855473088856519991360),(949,231453774987314),(950,235302065684530),(951,3514711),(952,1085495065357295713),(954,1387163115082678308),(956,3416373),(957,3449141),(958,13577348635934931419201),(960,3547445),(961,136905372786872),(963,3449143),(966,3547447),(968,3416379),(970,68010268698602297288630432),(973,23576414949485369715179550),(974,113262651236539),(975,1139516821147672730),(976,7969952822024561991833),(979,8191345281054807646370),(981,8670987648019868434602),(982,3383643),(986,2679109),(988,3252551),(990,96722920871119107798843416),(991,136904701550793),(993,3514697),(994,3187019),(995,3219787),(996,53332018733085),(998,3514715),(999,3416411),(1004,11437553315291949621273),(1005,3449173),(1006,382838957433831449),(1008,14648110967041361903671),(1010,190221619208218),(1011,124259109585058),(1012,229254751731762),(1014,3219821),(1015,2398355985748178894886),(1017,4169428067158132744247),(1018,13020618931),(1022,8560329705973458854051),(1023,3514721),(1024,209464549187657),(1026,1058470171944542381),(1027,122608902586519),(1028,8892375588606072864944),(1030,3449191),(1031,3481959),(1033,140202833862830),(1034,23576414872910430543773720),(1035,37783101322572609528234026),(1036,3416427),(1037,170980165476377),(1039,9335115473969026334924),(1041,10626013689978462388252),(1042,3187055),(1043,1121523314298650777),(1044,1022576859977044981695614959646),(1046,139653010636896),(1047,8523413692679869317287),(1048,8302025739450019487897),(1049,170428463505433),(1050,1008921229187940551),(1051,441402795221245977),(1052,136901613240344),(1053,596755109167353903600436232380),(1054,9298240006267967471818),(1055,1387155418232684563),(1056,76473450434700248450793632),(1059,66526963499040),(1060,8892199941622730186912),(1064,1085497268139057319),(1065,9298240006267094999235),(1067,3416445),(1068,1720568580225638431),(1072,554662729647884765131667849364),(1073,3137905),(1074,208915598770235),(1080,12215058489),(1081,1720444884227727407),(1085,210015244263455),(1092,140202766614686),(1094,17114603694),(1098,1121528813870391509),(1101,136902688120985),(1104,9408897950512930308279),(1106,1121523314298642585),(1112,68727597760541),(1115,77077913394049359975940289),(1116,631422266524052353074612150425),(1120,8892344074403931488409),(1121,76775423657640544476872777),(1130,579393721339162456438645964828),(1144,128656149364835),(1145,108207494967673679778693175),(1176,1144050660901601400),(1179,136355549855849),(1182,1693419987928932408),(1183,129758144274627),(1184,4464580494080531169330),(1185,3121461),(1187,215509513912350),(1188,2877989338365145890834),(1190,8302034753247149301913),(1191,208915598770241),(1194,139104127639708),(1197,3383607),(1198,193530154451144),(1204,36574175502958530512158776),(1205,2878034374362090684444),(1206,22952968262),(1210,13020651699),(1211,873801694353637530),(1212,139101912670395),(1213,1139541013624758459),(1216,14698569890),(1218,3137877),(1219,129208120131762),(1220,382840057213935641),(1224,11437445230550160171058),(1225,11437260579666835947545),(1227,2941239),(1230,140201558532283),(1232,14094366420192233250922),(1233,16980222155),(1237,1139539913106489517),(1238,129206173786275),(1239,136904298733721),(1242,188023401308239),(1243,179775386009630),(1244,38387453335714659312222246),(1246,136903694753975),(1247,136904768495799),(1248,3088753),(1249,3383679),(1250,3137913),(1251,3416405),(1252,2793801),(1256,25703686200),(1257,139101912703165),(1260,544982289659396116),(1261,1013431976647631002),(1264,139104060350669),(1265,1085497267669557424),(1266,869297544769233046),(1268,210015244656719),(1269,227057674633295),(1270,972894631594852509),(1271,11363577191111296696349),(1272,3449209),(1273,8117540287063797637321),(1278,19647332235249631397019684),(1279,1720444883825188926),(1280,136905372786904),(1281,113262516822174),(1285,139104396091548),(1286,139654084771951),(1287,8707921653169563066538),(1288,23220412442),(1291,2804229396314603282450),(1292,3383639),(1294,3449175),(1298,210015244263479),(1299,4685968447310246903863),(1301,129208187412678),(1305,210015244214327),(1308,206716306726967),(1309,25233924161),(1311,8560329705973458780318),(1312,8892344075503443386521),(1316,139102986444957),(1318,16107765865),(1319,121510263562434),(1321,1139530566318252226),(1324,139104395894977),(1325,999920078253891738),(1326,264946674236744959268122492955),(1328,25502392385),(1329,544992735221399577),(1330,188023401234505),(1331,186922681647129),(1332,22817710105),(1334,1387175210046152740),(1337,14094366441083625717887),(1338,1540276157235519513),(1343,111225344864161882050404425),(1345,13208440772759567261766),(1349,1040455772025577635),(1350,22817710100),(1351,8560226109437798056007),(1353,210015244656747),(1354,25503432812),(1355,22817710148),(1356,13577312605488510992449),(1358,68312352435422232300568732),(1359,206716306792504),(1360,544992736429359177),(1361,193520556580889),(1365,2810167),(1366,129758144553162),(1367,4685954937063872184382),(1369,4685765759488022167590),(1370,193521630584905),(1373,1040445327000658083),(1374,2089023),(1375,1387177409069375524),(1377,34156102475776039628357682),(1379,68725986787360),(1380,563016481123401784),(1381,25569517678),(1382,69827377873004),(1385,188573828259913),(1386,71335294236809355748401306),(1387,25502392379),(1388,188022595706905),(1390,208915598811243),(1391,767553957074780194301421215794),(1392,46733405380633),(1394,855786745484386458),(1395,129207314702514),(1396,228706539601976),(1398,3481969),(1401,188023401308233),(1404,25301082222),(1405,69827109437544),(1408,124258908389563),(1410,71032767728592055201939643),(1411,562985691710414870),(1412,188022193053721),(1414,124258908332215),(1415,8892375601800682209456),(1416,1135037411111706780),(1417,231452902170649),(1418,13245041498890372005926),(1420,9408681751339450286230),(1421,11437553315291949621270),(1422,23576045938027306682605586),(1423,53881573261362),(1424,1139543212782231701),(1425,128656686538949),(1428,23019364411),(1429,12483739699),(1430,63475763668198435427893396),(1431,17114292399),(1433,1585320400047890501),(1434,11437274092115052650534),(1436,572011034249273399),(1438,112712828297402),(1439,188021991940175),(1440,139103322218668),(1441,139103053717676),(1442,210015244181535),(1443,193520556548125),(1444,230905831235613),(1448,128657827389637),(1449,131957302050973),(1450,1040435979809480854),(1454,1085495068646252720),(1459,123156108107928),(1460,1058450378654703779),(1461,210015244607591),(1462,7527140881267734954138),(1463,4685981960860928376880),(1464,855787295844130979),(1467,139104060186811),(1469,1121520016971964612),(1471,23019364412),(1472,38486598271001),(1474,1085497267535339696),(1476,22951977030),(1477,7158192487895150117023),(1478,25502392349),(1480,9335110951675620638893),(1481,132507057873052),(1483,8154316667875466035357),(1484,207266465587307),(1485,69827109437496),(1487,25569468472),(1488,563016481123041336),(1489,138552223989949),(1492,139104396075196),(1493,69827377479740),(1497,129208120066218),(1499,623989487689483388551901577412),(1500,131957099831405),(1501,16643924073),(1504,8744603470484557111450),(1506,129206912049330),(1512,122607761555607),(1514,8338932739496235008195),(1517,1085496717980811420),(1518,1085496715363246236),(1520,10921017467326362320921),(1521,188021186420761),(1522,34155733437280435375947804),(1523,129205368479907),(1524,96718677547955176495046704),(1527,105565599555647),(1529,22951976982),(1530,32039412254177979615526942),(1531,139103993241793),(1532,155586130198558),(1535,3763473600595984924690),(1536,1765480878152605755),(1537,7140254965627992644642192943710232),(1538,22971951954095916701679640),(1539,16980344941),(1540,1720504262822486143),(1541,1121523865061089433),(1543,1531278304836460615),(1544,136903694753945),(1545,1270046982970499095),(1546,155585324793874),(1547,229254751731771),(1548,2804229396314603143186),(1549,210562986975282),(1553,1548453),(1554,136903493427353),(1555,27505866598602031528951835),(1556,136903694672025),(1557,136903493345433),(1558,8892344074404938457248),(1560,1022421581367271574),(1561,13624737991),(1563,1441214007528112187),(1564,210022425419889),(1567,4685909879624370192409),(1571,25300836432),(1574,13208440772759567261751),(1575,11806425167262682415129),(1578,186923084324889),(1579,193520556679241),(1580,572023680512360504),(1582,1878059874593038386),(1584,13422764137),(1585,139103993241788),(1589,169332911333421),(1591,102266125508775),(1592,139103993036956),(1593,1139527816935088315),(1594,342309858047131666),(1595,210022828949631),(1597,3800349060048760324114),(1598,1387155418434175005),(1599,231453775011890),(1600,11806353092076055756831),(1601,22951927830),(1603,1896074272699867186),(1604,871539106912226722057742942232),(1605,136904701452441),(1606,28790497312),(1608,1072120154173813226985646358588),(1610,1720568580225638479),(1612,131957099847791),(1613,7748752016769568739031821857292312),(1614,66526158192659),(1615,69827109044280),(1619,27985420347),(1621,1139539913106489500),(1622,188023938105423),(1624,22817710099),(1625,25569517630),(1626,155585995964444),(1628,22951452691),(1630,12654934865557425012774),(1631,10403119253),(1632,127556637245542),(1633,4132561623149539852316),(1634,31435871780657390866972694),(1635,1040455772025577647),(1637,990912328639266975),(1639,12101532526851584983065),(1642,1558295504352665629),(1643,129206710657187),(1644,129206710624419),(1646,111225344864161332294426697),(1648,1040456322787778709),(1650,11806488217657465593881),(1652,1053954476615459010),(1657,210015244263483),(1660,2892123),(1661,12027736557651680100423),(1662,22951927878),(1663,131956831412335),(1664,193527469187169),(1665,2810185),(1667,22951796803),(1673,138554371817629),(1674,22951829571),(1676,1144046260976042068),(1678,1612349146718330915),(1679,208915598811181),(1683,208915598811213),(1685,1008928924963709084),(1689,227055258714186),(1690,209463072669770),(1691,990912328840634522),(1694,50033483767833),(1695,5704704025),(1696,68726054076475),(1700,436895898602577945),(1701,508963389251952713),(1706,17114603727),(1707,1004406083547381919),(1709,25301065793),(1711,1062978720179380399),(1713,1121523865665069209),(1714,186922681475101),(1715,186922681638989),(1716,9334921800491271078058),(1719,188021991727135),(1720,15975132599651529965590),(1722,25502916733),(1723,8523413684433464967330),(1726,1121528811856789657),(1727,188021991923785),(1733,8707921675162345595042),(1734,27985420353),(1737,186923084324884),(1741,8486331036855090561174),(1742,210571913494728),(1743,17114292407),(1746,1085497268139327537),(1748,10403119255),(1749,136904701649097),(1751,136905372737737),(1752,72846304040963891955007624),(1753,1720444884026400799),(1754,129208120033446),(1755,869299193499590805),(1756,139104060448981),(1758,119860593516741),(1759,544992736093814834),(1761,130305551278274),(1762,995399983804268701),(1763,12215058517),(1765,193520556580893),(1768,17114341551),(1769,132506721845357),(1770,72845307772662675578224799),(1771,8892344075504718618825),(1772,36573843407512661087682610),(1773,139104395952315),(1775,945889565199456730109268525122),(1776,1062978718233223331),(1777,7010609527556127703207),(1778,572011034853228594),(1779,29621708125840470060711961),(1781,124808261599429),(1789,206716307120201),(1793,1720444884227645487),(1796,114860719068758944242163794),(1797,1531270608053706825),(1799,188021991792671),(1800,1720563082667376671),(1802,139104396075228),(1804,8338730056619799134371),(1805,68726725189702),(1807,107212853936277),(1808,8117540287063394943124),(1809,113263121064099),(1810,1396146674501730326),(1811,17114341563),(1813,1062978719843836067),(1815,15348010855689907126297),(1820,878304192523108507),(1821,89620667891861),(1823,11437553315291949621286),(1824,139102986444987),(1826,190221619208266),(1827,1080988168939872365),(1829,31133455799755205266300978),(1837,563009333626552370),(1838,121510263193749),(1840,1058466322580046023),(1841,1058470171944444074),(1842,69827377504315),(1844,4685968444562810060850),(1845,1044962122311065775),(1846,105564995961003),(1847,123159329726664),(1849,129758144389290),(1855,107212988154007),(1857,932356736383549611),(1858,140203505017057),(1860,210015244656743),(1862,8707921659766834151596),(1864,986405430141468826),(1865,123709890928812),(1866,1139539913508995228),(1870,1035951071812124711),(1872,1067477920552427668),(1875,36574175471427834085908539),(1876,121510733455532),(1877,1139543212648120490),(1882,15436030057),(1886,1121528264047124633),(1887,7121285486749557342374),(1888,1040455773703495846),(1889,1139532216055341243),(1891,112163139592379),(1892,17114603713),(1893,136904701452472),(1895,8670969634171584471212),(1896,136905372639433),(1897,136901614297225),(1899,1042376645943762611114231652402),(1900,28186763326),(1901,17114341535),(1903,8634080632029593223327),(1905,140202632241335),(1907,8301994215350193037460),(1908,114912388505794),(1909,27985420396),(1911,1085495067505328302),(1913,869298094726373530),(1914,113262516986039),(1918,14351828114618972332050),(1919,932350688801276086),(1920,127007687491747),(1922,105015575634082),(1925,1013428677173092512),(1928,842270998262964375),(1931,123157785346099),(1940,69827109388350),(1945,1080990367828803655),(1947,208920095703165),(1948,15705358435),(1949,1144042963648446502),(1951,1878054926186668087),(1952,1053968770869780564),(1954,25233924200),(1955,13208922725546103660648),(1956,128658296529007),(1957,8633941019887630368831),(1960,12214804537),(1962,7121289991998519263407),(1963,8117553787416043864223),(1965,17047486650),(1967,8634112164370051965032),(1968,75264192569183745544298681),(1970,441399498229973042),(1972,229261060817021),(1975,12483272765),(1978,1414166021283471386),(1981,12885827633),(1983,127007687401635),(1984,563016481123082296),(1985,12885925949),(1991,210018935758913),(1993,210019607298175),(1994,8670960626971926872218),(1995,136352328237113),(1997,72846082657525255842046111),(1998,1139543210836107437),(1999,986394983572717723),(2000,8117553791814291906722),(2005,13577668391508474953832),(2007,106663500767381),(2011,594278926894167677199013445830),(2013,999919528095088794),(2017,102262970982504),(2018,71637525696215513090637978),(2019,8670969634721742938274),(2020,846779546229661850),(2024,102266796236863),(2026,8707921672961711890605),(2027,25502941309),(2030,14094393464880413196415),(2031,1144042963649233000),(2032,1053968765165707368),(2034,210019607330943),(2035,207270828261503),(2036,864793391560335464),(2039,1085480772847411358),(2051,7859231816388424515733),(2052,25637666926),(2055,918840439406518426),(2058,1139547607875961019),(2059,122608969900226),(2063,8670969634170376511647),(2066,105561640116283),(2067,1414199006632304682),(2069,7010587004609114611861),(2070,188572821504050),(2072,927842140230459543),(2073,15033909375),(2075,16107651199),(2076,17047617722),(2077,8523251547150365376687),(2078,207270828228735),(2079,66499000698574775524999317),(2080,864760955564572776),(2083,186922681647133),(2084,8707921675710759395486),(2086,105561639608375),(2089,1058450378587398298),(2090,138554573168797),(2092,1490995),(2102,1720507014756221055),(2112,235852828254281),(2118,136902688039065),(2120,129207314702509),(2123,8670956115125022974135),(2129,8634067138824910356628),(2133,227055728476219),(2135,1085497266528444587),(2139,71032730672951778725888163),(2142,9187559539076863951001),(2145,1139541013625012411),(2152,207270828261501),(2153,7084387462562756493368),(2156,17114448059),(2157,8855392024067187081328),(2164,1121523865665396945),(2167,1396221449815777339),(2172,188031925125320),(2175,140202632290479),(2182,12885893177),(2183,12544740833309256990774),(2185,693318965814086045400191336470),(2187,136904768757913),(2188,31133455786250454637666354),(2189,139653682085999),(2192,136903493492920),(2193,136904298651801),(2194,11364059124102127386683),(2195,139654083764327),(2198,127006882062499),(2208,1121528811856863385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2266840 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa043ca33115d 0x311c358407f8dbe 0x1b143478187091e 0x2860198bb90c5a) (w 0x28447f82010d1d 0xce0198bb90c5a 0xcc46290d11471 0x148a050c03d1132)) (q (w 0x131c5f985850d9e 0x23dc36581e305f6 0x1f3c42b81fd007e 0x1ffc4218a19108a) (w 0xcc4628a39109a 0x28415a803d1132 0x28e442189c3056e 0xcc462803d1132))) (q (q (w 0x2fa486c88ae8143 0x1a4434782150956 0x434a0abcbb90c5a 0x1b9c14581570bba) (w 0x1e8a0abc8c511fe 0xf444c81571ed2 0x23fc03f89150dce 0x1f72019c0330142)) (q (w 0x177c3c1887f04fa 0x23a459588af05de 0x244401e88950dce 0x436203fcbb90066) (w 0x22ba050c6ed090a 0x1fc47f80a10236 0x24442fa862d0d1e 0x244203fcbb90066)))) (q (q (q (w 0x2262050c0330236 0x2254474803d1312 0xcc4888bb905de 0x55c2ef887e82af) (w 0x245419880a111fe 0x244401e889900fe 0x1e0a03fcbb90066 0xcc488803d06d2)) (q (w 0x34fc47440a19772 0x226401989110f7e 0xabc3c14157807a 0x2ee40ab80a102c3) (w 0x21fc0198911007a 0x55e2878a008143 0x280415681391189 0x23a401e88990f06))) (q (q (w 0x2ee4019891102ae 0xce03f88af0142 0x253201ec6010d21 0x9446df407f9d26) (w 0x23dc36584c11b26 0x211442b89c71e72 0x286019806b0d5a 0x2454019806b1ebd)) (q (w 0x2ee452080a1007e 0x15bc2b5823e8273 0x1aac019862d004e 0x61c0bb41959772) (w 0x148408a847b11aa 0x1b8437285750fca 0x7f436289c30f5a 0x61c35741778982))))) (q (q (q (q (w 0x22e448a81771086 0x23dc05084b30a26 0x2ee431686c5032a 0x2860198eb50272) (w 0x7c0178129029d 0x54348822b0452 0x12c425984ab0c02 0x1d9474941398a12)) (q (w 0x142435581390b46 0xcc0a980a111d2 0xf209cc62d1772 0xcc3558bb90c5a) (w 0x4e4520807f0456 0xf65dc80a111d2 0x2ee203fc0331215 0x42c4b540a19ba6))) (q (q (w 0x12ac00f802f01ce 0x62c34781e10962 0x8ac1148be1035e 0x3c30080a1042a) (w 0x1aac0fe862d07e2 0x1c2c01e887f1772 0x1fc42189c30ce6 0x61c357884b122a)) (q (w 0x2860198eb50d8a 0x1a3a073ce931bad 0x23a40bb88f7004e 0x210c355862d01ce) (w 0x1b140c386af122a 0x235c25980331d6a 0x12cc3b28bb90142 0x2ee431680a111ae)))) (q (q (q (w 0xbc6ba814a8273 0x298a0a5d0ff13c6 0x39c474814f8982 0x211442b814b0456) (w 0x18b475a81870d5e 0xf443f8bb90066 0x1b1409c803f11ee 0x63433e889881cf)) (q (w 0x8540c3800f035e 0x1ab4425870b0272 0x1b1401e887f11ae 0x39e03f80e706ba) (w 0x4e407389e30171 0x23da05ccbb90c5a 0x1fc01f80e795e6 0x1ab44218a190142))) (q (q (w 0x28603f88d706ba 0x168c7cd81510629 0x5dc4748e930a0a 0x1d94114802711ee) (w 0x1aac48a86950d1e 0x210c01e80130172 0x3ad436281870d5e 0x2ee401980a10966)) (q (w 0x28425988b70c5a 0x9e5dc862d0172 0xec38b82b91df9 0x16143f48523021e) (w 0x1f3c26384ff168e 0x28643ff86cb03c6 0x2114421884d10ae 0xf475a86ac807b)))))) (q (q (q (q (q (w 0x3ce40fe803f11ee 0x9e01388ff0066 0xcc7f080331d69 0x2da013c027122a) (w 0x2614256403d8066 0x1fc48680b716d6 0xcc01288f70982 0x28647480271222)) (q (w 0x15fc05bce27115d 0x28448a88e90066 0x2847688bb88143 0xcca05cc0271222) (w 0x235c03f8033079e 0x24444de88990172 0xf3c43f4139804e 0x244405081390a1e))) (q (q (w 0x1fc05c88d7004e 0x60c65e85028297 0x9e40d1862900e2 0x2264154833d068a) (w 0xf6c08d88af0296 0x4e4283850f11fe 0x244405080b911ae 0xcc79c8bb9004e)) (q (w 0x215c7eb802780fe 0xf6c79c85c91016 0xcc1f881a300fe 0x23dc01f88c28143) (w 0xcc79c813b0946 0x2e601388c500fe 0x1f0c435867304cd 0x2abc408880f0656)))) (q (q (q (w 0x3b8a08dc3db1506 0x8dc4578b2f1026 0x23dc26380770fd2 0x23fc08d8915007e) (w 0x21fc007890d0172 0x68c050818b007a 0xcc79c8bb90cf2 0x1fc1f88027118a)) (q (w 0x9c23788c480ef 0xcca050c07f07b6 0x23dc01f891507da 0xcc03b88990142) (w 0x1d7203bc027118a 0x28600d84b108d2 0x203c01f911b0e59 0x1ab4263884b11ee))) (q (q (w 0x2444035807f1e72 0x2e61f8803300ee 0x24440358aa100fd 0x2e41f8803300ee) (w 0x1de51d88c480d7 0xef203fc0270105 0x5c3d98521072a 0x231402e805a802f)) (q (w 0x137401288f7004e 0x9e03f89110066 0x2ee40358ed111ad 0x9c474807f1222) (w 0x9c01e887e804f 0x104a013c07f1222 0x202c336403d8cd6 0x7fc7ef406b801e))))) (q (q (q (q (w 0x26fc76885dd0bea 0x184472d407f9132 0x1c6205cc4c70c36 0x46e42d8869168a) (w 0x4e654c88630dc1 0x3bd40178f1116a9 0x6fc6f081d11576 0x16cc1228b0d1abe)) (q (w 0x5460c6831a8297 0x21fa0bbcf3f1121 0x29a447441878a2a 0xa0c4c98785138e) (w 0xc6428381871132 0x4743738b2b0dde 0x1fcc485411d8dde 0x243c37388af1132))) (q (q (w 0xcc7bd844a830f 0x1b9c45781871d0a 0x231444c827f1f06 0x382c63a4187921e) (w 0x23a402b805f190e 0x243402588d70ab2 0x43bc4858e851b56 0x22bc173825504a6)) (q (w 0x231444c827f20b2 0x1f6c0c38913061a 0x61e37387870ef6 0x2314186827f02a1) (w 0xdaa0a8c8991216 0x1d547bd82af1046 0x5442d485ab0df6 0x9fc2c08e851216)))) (q (q (q (w 0x47435e890f1132 0x31c06182e70f4a 0x1e4c1b18f750192 0xfc47b88c5030e) (w 0x6ec4864151915e 0xd8c1738151032b 0xc3482c88c5115e 0x1b9c01f88f7030e)) (q (w 0x2b605681c082a3 0x4fc0de821706d5 0x1b343aa87670c6a 0x31c06486fb0dfe) (w 0x3dd40b18c270186 0x1e9455f81b1204e 0x215c3bc87910c2e 0x242c87787850f0e))) (q (q (w 0x16042be8a010122 0x416401f88f7023a 0x3e0c462889904fe 0x22bc0a8801d1226) (w 0x31e2cc86e706c6 0x1bbc063834b1119 0x4760048974818f 0x19741eb842d08fd)) (q (w 0x40c16f413f8926 0x58e063891482a3 0x95a0c3c56d115d 0x265c4c8419d98ea) (w 0x6c63338c58835f 0xf020dcccbf065d 0x1a9c27641bd949a 0x7be244862a8383))))))) (q (q (q (q (q (q (w 0x34dc0178f571609 0x3f1c7cf80e30a82 0x2b9c2688b0d19b2 0x17e40bf41f1848a) (w 0xdd20bfc90f121a 0x196448641f9898e 0x2b720fec90f1216 0x243c06388ff1002)) (q (w 0x244c0bf88d7141a 0x42043d44201921a 0x243c47f88d7186e 0x31c0bf88af118a) (w 0x1bbc1a983490632 0x24640fc88fc82ff 0x5fc50641f991ba 0x2b64555899282ff))) (q (q (w 0xa0c11a8de6842f 0x206c1b94223898e 0x23c47b887f1132 0x28340bf86ef0632) (w 0x17bc46242278402 0x136c3c48c2515da 0x35dc0c18f0104d2 0x12742d2860711e2)) (q (w 0x42043c5423f921a 0x1bec1ea8b1e84a7 0xc9403e8185128e 0x2314129826b04d2) (w 0x25aa129c281098e 0x359417583bb1ade 0x6ec7b287d70ede 0x23a4855876d0ed6)))) (q (q (q (w 0x94c32b8c25115e 0x416432f8281047e 0x89c2458319121a 0x11c4263808f11fe) (w 0x5fc06381cb005a 0x283437785350dda 0x23dc0bf88990402 0x235c4878201011e)) (q (w 0x25e20bfc1fd0bf2 0x1c4c02784f7015a 0x141c35e85590626 0x2c4c42d86c6809f) (w 0x2b62c185850cf6 0x17620ddcf610d75 0x1aec017826f0916 0x1bb437783590256))) (q (q (w 0x8060bf81fd141a 0xb3c2ec85b7033d 0x4ac0e5802d0916 0x283410086ed0dde) (w 0x1fe20bfc17f03fa 0x105437742019b1a 0x72c05e42278dda 0x5fa05ec02d0052)) (q (w 0x24020b1cc9902c6 0x3bd416d423f8ad2 0x99e2a5802484a7 0x1a135cdaf206d) (w 0x38ac0df41238246 0x10642784279961a 0xa764e48402850b 0x341c6588a171835))))) (q (q (q (q (w 0x28743ed8a970936 0xade43687ff10d2 0xed42c1841b19f9 0x2c2444c42c1952e) (w 0x21a4167ca1d10fe 0xbc62dd862485df 0x151406e856f14b5 0x40ec818827485e7)) (q (w 0x3442228b2c85f7 0x3464c081070206 0x318a186d0c30da5 0x2e32189c30d1d86) (w 0x12542c1431590ae 0x94612885388637 0x26043d38b510a81 0xba61748230865b))) (q (q (w 0xcce1de87b507c1 0x67a19dc4890c4d 0x12ac25981691c46 0x1a3c34885d50ba6) (w 0xd162828c2c82d3 0xd1e653829b15d1 0x13b21a5c7250241 0x91475f43598786)) (q (w 0x1fd41e181c086b7 0xd8e0f584d48383 0x2ea21b4c00d003d 0x894113436b860a) (w 0x3402112c5b30ba6 0x287447f82278ff6 0x34f443f437389f6 0x1d021cec89906eb)))) (q (q (q (w 0xece014802b04a6 0x364067843b003d 0x1bba1e0c1d10392 0x82e2fb86970416) (w 0x99e012850704cd 0x78c22880ed1985 0x1b1c36585210a46 0x1e84639830e87ab)) (q (w 0x12942ac871309da 0x17ac53f43ed8a12 0x10060a988c087f7 0x326a201c4c113b1) (w 0xf82209c5751692 0x98c27f44158f76 0x1aca131c69f0dca 0x1eaa20dc6ab012a))) (q (q (w 0xf2a212c62b0912 0x9ca050c4ed0142 0xba2044c2770112 0x6a448942a18542) (w 0x6a644c9059118a 0x35c21f7c3ef1189 0x29d466287eb0d3a 0xf6c0c68079051a)) (q (w 0x44642d38882886b 0x11fe1d683db079e 0x121e48587111189 0x124e487801d1225) (w 0x21e446985e90869 0x3b643c383d8886b 0x1256362849287b3 0x126e48784871229)))))) (q (q (q (q (q (w 0x1fe44338ad90825 0x1fa43b583390fc6 0x104a251c4c71bca 0xbfc03044138ff6) (w 0x1bfc0b2877504ae 0x97c393877b0e66 0x8d437285750826 0x315c644425f80fa)) (q (w 0x215c3ff8b8d0b16 0x35bc12f886710da 0x131c68a8d7f17e6 0x3c212fc2350946) (w 0x1fec43486cb0b16 0x97c3f18a1d10ae 0x142c287887710fa 0x1ffc16040f189ba))) (q (q (w 0x203c132850084bf 0x9964218a191096 0x25e40818ec7062d 0x332c27a8d570872) (w 0xa42688ea903aa 0x34400f42c18016 0xb74572843d20a6 0x183449140d181ba)) (q (w 0xb8c2298286862f 0xac066812b01ba 0x332a066c4d112ea 0x4ac094852901a2) (w 0x346066897509a2 0x106448a83ef1131 0x49c2688cd7165a 0xd0401f80cd06a2)))) (q (q (q (w 0x3444ba8fbb15ca 0x9c36340cd81ba 0x3aa40e48b6c81a3 0x13442228ccb1d22) (w 0xa1e1a080cd01ba 0x244a0dec1bd11fd 0x79c2f243ef81a2 0x374754854d16da)) (q (w 0xe12209c11f0682 0x640f38e1f015e 0x13b41608ec716da 0x332c196843909ea) (w 0x374268811f0826 0xa1c1a080cd0016 0x2a405184f28827 0x1a9409683850e0e))) (q (q (w 0x2c01481f3048a 0x150c5918301019a 0x79c143802b09a2 0x296c2a68b6d1f76) (w 0x28e1a080dd0826 0x2a649788471211 0x1ffc3588585120d 0x34442d885f13e2)) (q (w 0x174c0de40a98152 0x2a428586b70d22 0x36c1c3812f04fa 0x7ac0f380a3028e) (w 0x153c2a6830116da 0x104c52d8fbb00da 0xd0414381f30d4a 0x37401484d1007e))))) (q (q (q (q (w 0x28e066800b05e6 0x1ac442288570e31 0x2a67cb86e11342 0x27440548f8111a1) (w 0x28ea054c9111f2e 0x24cc06dc6e5138a 0x2a20a3c531119e 0x2a64888147004e)) (q (w 0x2a20a3cb9f01a1 0x2a601f80a30216 0x2a4122835103e5 0x33400580dd0052) (w 0x3f540fa8d568153 0x16e46658ea90392 0x334268901f088a 0x3f72054c0a9037b))) (q (q (w 0xfc48a8a730976 0x244c06888551386 0x150c03683b1161a 0x2a405180cd09a2) (w 0x1752036c0dd037a 0x29cc7ee819f0bea 0xfba0f3c03f122a 0x1a940f3886710ae)) (q (w 0x1b40958edf03e6 0x2c06e80290152 0x1b60de80a3019a 0xb044bc864d0db5) (w 0xcb421c8edf0332 0x153c0478ccb14b6 0x2c06e84d100da 0x3162036c1bd019a)))) (q (q (q (w 0x58c18b40a3853e 0x3367cf832c8153 0x4220ccc7091569 0x15844e941bd80d2) (w 0x24020f3c6d30daa 0x16d412742878bd2 0xc8467287bc849f 0x1e416142c1915e)) (q (w 0x2262161c87d112e 0x29fa179c8f7057e 0x2aca180c49d0cc6 0x6bc1fa4317831a) (w 0xcb63778914835f 0x121477743858cc2 0x2221d8c6ed0816 0x33e409b4089848e))) (q (q (w 0x49408e413799aa 0x47601f8b6d05b6 0x91e01680290395 0x97a1f7c1db12e9) (w 0x386212fc7db143a 0x1f9c324819b03a2 0xfd612285b30296 0x3bca205c667128d)) (q (w 0xaa44f2833d0696 0x1b545a981c28697 0x17dc1058eee8827 0xf9425484228417) (w 0x114e35184f08873 0x153c4bc80e50561 0x40aa072c5611686 0xc3a242c19b0632)))))))) (q (q (q (q (q (q (q (w 0x38ec08188310dce 0x119c23584ed037e 0x156408181f5003e 0x179c00886b288d7) (w 0x185c4ad8ade8023 0x482251c8451086 0x91c1d840f981f2 0x2ea1d8c0c70dda)) (q (w 0x145c60540bb841a 0xfe61fc8b1a841b 0x12ae43d8575128d 0x21b2258ca2b02c5) (w 0x40da12fc86904be 0x14442be44b58292 0x41640d788988977 0x144435e827d1216))) (q (q (w 0x289c44e44c99b56 0x242c0b189150992 0x1af413e84bb035a 0x746d58511018e) (w 0x63411a8b148993 0x1324490889f189a 0x6b448585dd122a 0x1ae435e827d0976)) (q (w 0x746d58511018e 0xc6480a8fd08993 0x31c48a84bb0992 0xdb41c48a988977) (w 0x99c124804f0c5a 0x181479c865b0bba 0x245428886b91b56 0x744629037018e)))) (q (q (q (w 0x31c48a8511137a 0x18b47bd8b6e84cf 0x99c11b88af0492 0x1ae42ee80c7122a) (w 0x9aa133c511137a 0x9ae06389150232 0x9ac25d82671219 0x99e489801d121e)) (q (w 0xab448784871071 0x144435e82670122 0x2454489801d1b56 0x18b45b74267818e) (w 0x245408c8249121a 0x42f47bd8187018e 0x445c2ee890f122a 0x1af415680c7003a))) (q (q (w 0x1f5c27041878a2a 0x10ac22c426ba156 0x30021c4c3bb0932 0x1bac27d85af0726) (w 0x2864855870d027e 0x1ddc3bf87811386 0x10ac6998388827f 0x9ac2d68c750c62)) (q (w 0x1cc09f825718fa 0x17400782990b62 0x235c48688e9046e 0x24540c3887f0926) (w 0x23dc00e81ad02c6 0x244c13380c701a6 0x4fe45788c505da 0x2264141881b0fb1))))) (q (q (q (q (w 0x61c48a813f10fe 0x231406380d311ee 0x131c4898267115e 0x244c46280d311ee) (w 0x23dc0c38374827f 0x226402788e90842 0x1084182834a830f 0x4fc0c388c504af)) (q (w 0x293209fc91304ce 0x4e42494187803a 0x740b1813f122a 0x61c124862d0232) (w 0x4e6063891304ce 0x124c48a81b5115d 0x4e609f8139018e 0x370a09fc0fd02b9))) (q (q (w 0x2ab401941879c3e 0x6d602d88f68067 0x6a2099c5750265 0x99e48a82498d8a) (w 0x67c2d9816f0f55 0x18b40138d5f0b9a 0xf4c1f283e31c36 0x1b8413180b884d7)) (q (w 0x28744e1910f0436 0x34442d88550fb6 0xdb41358a2b004e 0xdc457814911ee) (w 0x17e448a84dd2282 0x145c12f40b984ce 0x86e47f85f905de 0x17543d581cf033d)))) (q (q (q (w 0xf941f1821b1812 0x16cc81981491456 0x245426e80b904b2 0x4cc48740b98bf2) (w 0x78417f89c30ff2 0x191433a87d7138e 0x21c402e8a670262 0x226411a84c110fe)) (q (w 0x30145f285868267 0xbfc43683370672 0x1b844dc863b0c72 0x63418b8acd07a2) (w 0x243c140890b0cc2 0x226411a81330122 0x245426e802511ee 0xb7404580468267))) (q (q (w 0x7c01780cf025a 0x2da434784af0952 0x11e36380d10c5a 0xba045c2cf10b5) (w 0x12bc25483831baa 0x18b4172868f008e 0x8a404586c70d96 0x1b9418c87710456)) (q (w 0x450401b88af05de 0x23fc09985fb122a 0x137405c80250af2 0x2ad4661404784ce) (w 0x3e4c48a408b91ae 0x13740a480868173 0x22bc3af89151132 0x342043c4dd0292)))))) (q (q (q (q (q (w 0x243a067c1631596 0x4ce42f87ff1a02 0x22645a28b8d12d5 0x1b1c0f186671a4e) (w 0x15d4099890f0d96 0x4ce48a87450dc2 0x39bc0cf816f0c4d 0x18b42e6868f10a2)) (q (w 0x7862fa86c701a2 0xcfc0cf89ad1eb5 0x17343118643106a 0x86e2fa85b31456) (w 0x184439382410ed5 0x2b342ba882908f6 0x86c0138899168a 0x270c3d68521084e))) (q (q (w 0x19e40f0885b10aa 0x130402385bf0266 0x23fc48a808711ee 0x217c0f186ca8267) (w 0x148430d87cd0c7a 0xedc3e387ed0866 0x382c33984df128e 0x130433c88d71216)) (q (w 0x3d243028b450aea 0x243a0f0c9150dc2 0xb9456a421b8cc2 0x1b840f08cfe8483) (w 0x18b412041e1922a 0x3443658427017e 0x216c29085230d8e 0x7843eb87db0f5a)))) (q (q (q (w 0x1b945198319115e 0x22a0f0c9150982 0x114430280ed03c6 0x34436585210a46) (w 0x215c3e787ff0d8e 0x13040f0886710da 0x23dc099889911fe 0x32a023c047010e)) (q (w 0x1cd2043c03501d6 0x732045c8f718aa 0x26fc02340ed8e8a 0x2c4c2ba88148267) (w 0xd40868a9308e6 0xc6c148839501d6 0x2a5c29085230b0a 0x270c3d687ff151a))) (q (q (w 0x216c42a885f0fb6 0xdb448782b51fae 0x4cc25a903711ee 0x4ce26e88ff122a) (w 0x384455a80ad0005 0x217c4f58a1d0ffe 0x1b842ba885b10aa 0x16fc12e890f1fae)) (q (w 0x40dc0a4874506da 0x24542fc84dd008e 0xbec04540ad91fe 0x217c24687db0ffe) (w 0x188c363846710b6 0x1241d78e47107a 0x15e412285f9161a 0x173c0cd89e50292))))) (q (q (q (q (w 0x2b4154835b0ba2 0x1b1426e8915206e 0x134a045c133008e 0x2794038808b02c6) (w 0x52447b80ad0552 0x24540238133206e 0x32cc7eb408b89ba 0x24540239037067a)) (q (w 0xada045c08b0632 0x21b43ff890f156a 0x23fc18c86e5015b 0xadc4874133922a) (w 0x7860e781a0839b 0x283c5b482a906b6 0x18b417288af0ed2 0x1b1c3658ad714c2))) (q (q (w 0x384474480028483 0x28744f5890f18aa 0x90442d88550fb6 0xfc40e686e10aea) (w 0x245412e80ed019e 0x1374012836d11ee 0x11c47f808b0266 0x45423d879a8007)) (q (w 0x22e2ba85210a46 0x21544e187ad0dca 0xd2c17286cb07a2 0x23dc260825d06ca) (w 0x3b626e88af0292 0x251c3a5808700b5 0x21ec290852308f6 0xf444e187ad0aea)))) (q (q (q (w 0x130453082f910aa 0x1b9404586e08267 0x3012045c9c30f5a 0x3cc2c288670222) (w 0xaac6be88bd1c16 0x11c62a8597171a 0x1f5c26080030cf2 0x137436581e30fee)) (q (w 0x23fc48a88550d8e 0x1304023825d0116 0x215479b40f3922a 0x20a42d586fa8223) (w 0x251c3a88611073e 0x148c23d80c90576 0x1b842ba83350a42 0x4444e187ad0dca))) (q (q (w 0x245426080f3056a 0x23da001c0030cf2 0xe26e80030972 0x4ca064c4dd0971) (w 0xc06488f71cca 0xdc0764003922a 0xe02389150006 0x5ec70584d709bd)) (q (w 0x15c3ed87ad02fa 0x216c42a837d10ee 0x298417c8d4900b6 0x235a023c2370982) (w 0x3e0c206405b8aba 0x130425687df0e1e 0x326001803f11ee 0x192c2fd80470b19))))))) (q (q (q (q (q (q (w 0x137436286b91852 0x22bc01f88f711fe 0x26f40018d9f0006 0x32615580c8808f) (w 0x1b2c42d8a1d17e5 0x3ce13a80ed80e2 0x44667e8c0f0b05 0x8cc1a980c901e5)) (q (w 0x4446a08751115e 0x1ffc42d8a1d0fb6 0x26f4365885510be 0x23dc26088ff008e) (w 0x3e0a023c003007e 0x205a023c047137a 0x21c219865f036e 0x1ebc3a487c50e46))) (q (q (w 0xe5408683bd1832 0xc6c1488ab5006a 0x138426f85210a46 0x217c3ed87ad0ffe) (w 0x1b2c563885b10aa 0x367c7b740c98982 0x2dfc87c40f38006 0x11c28b84dd01e6)) (q (w 0x1b146cf81fa808f 0x11e001804703fe 0x33f443b83d3083d 0x137c1da8a1d1626) (w 0xfc47b84c10fb6 0xc42d8047093a 0x1ffc2c1848f0b0a 0x146a079c8ff10be)))) (q (q (q (w 0x243c2fa86b90416 0x123c023800301e6 0x137442f87ff0b06 0x3b2c28d40f391fe) (w 0x3cc086c2a9137a 0x4347eb84dd008e 0xa079c04709ba 0x58c0c7410d8dde)) (q (w 0x9c3c1890f149a 0xd2445788271142 0x3cc155810d06a6 0x72a023c003008e) (w 0x11ca079c12b1dfe 0xd4227817f0c0a 0x137c38a85231b96 0x2bb43d687ff09c2))) (q (q (w 0x215442f83990fb6 0x1b1c30d885b10ba 0xc01f88f70982 0x18b4019413391fe) (w 0x293446283730266 0xad41aa802f0912 0xfc47b84c101e6 0x4ac64580470006)) (q (w 0x58c02d4033921e 0x122c244843f004e 0xcc0dd88890bba 0x11c47f84dd121e) (w 0xce001812b1916 0x17d43c182ad0761 0x1bb464580030066 0x5c478240338006))))) (q (q (q (q (w 0xce019810c80b7 0xcc023c0471b8d 0x3242d586f68067 0x300c09e82fd0ea6) (w 0x33f41ee805f00ae 0x16143f18bf3021e 0x347c60140578ff2 0x13843ed885b1692)) (q (w 0x13043f187f900ae 0x347c693801680af 0x215c3e7831509be 0x5e2608057138e) (w 0x35043e88749010d 0xa4423c81110942 0x148429185831666 0x1eb43ff8135152e))) (q (q (w 0x217c56387db143a 0x6d4237885b10aa 0x23dc2608a6105f2 0x15e47f8003007e) (w 0x32646b91411189 0x1f8c4628ca7016d 0x23dc064890b15e6 0x243c0198003007e)) (q (w 0x5a02bc057008e 0x5e530890b1a96 0x350404382391829 0x341c088810f0ed6) (w 0x32c45f985230b0a 0x1eb43ff84e1152e 0x215442f87db143a 0x15c260801710b6)))) (q (q (q (w 0x23dc47f80470122 0xe0198003007e 0xbca00bc7ad0fc9 0x33f2019c85b143a) (w 0x11e2c1848f151e 0x74402bc12305c1 0x18e410e40b796d2 0x195433987230d06)) (q (w 0x449c19583290bc6 0x2bb411081ab1216 0x298442a89c310ba 0x682064c8c5121e) (w 0xc0c090905301c6 0xcf41a5827504e6 0x415458840f38552 0x109c05f862305ba))) (q (q (w 0x148429183190b66 0x270c3d686e5019e 0x13043628fd710aa 0x245426e814911ee) (w 0x9241228003018e 0xc06389151b5e 0x36bc1f885810192 0x32600180c7122a)) (q (w 0xc06485111821 0x43e1ce88f6821b 0x43408785111379 0xc26e81490192) (w 0x36bc00180c72072 0x22c3eb40c98006 0x6a448a410d94d2 0xc091c6c5018e)))))) (q (q (q (q (q (w 0x31bc7308bb28267 0x16cc2e68a2b02d6 0xe0c41d859e826b 0x3ba440481df06fe) (w 0x14fa09ed01707d2 0xcfc71c90e90b26 0x2c1d4819f0052 0x17540b48d13027a)) (q (w 0x280409a87830ba6 0x9c43240298bea 0xa42d28c7e827b 0x2cac09a813d10b6) (w 0x940a485f5115e 0x137400181330d8a 0x17d40b440298192 0x115c22a829c827b))) (q (q (w 0x235c43f8cc300aa 0x68c4858b8d0b56 0x32433c85a5027a 0x78c31680d10c0a) (w 0xa447b86c70d96 0x115c7b240558006 0x18145c690591986 0x1b2c0f1805501a2)) (q (w 0x23dc26086790d8e 0x1f6c25640558052 0x130402a813d90b6 0x43a014c02911ee) (w 0x245402c88af0292 0xa400184dd018e 0xa60018133135e 0x15601491230005)))) (q (q (q (w 0x432087c13d1fad 0x43c1b2887f00b2 0x97400180c7122a 0x23dc26080550052) (w 0x31c48a84dd096a 0x1dec89240038006 0x3dbc013886510b6 0x17d445789bf026a)) (q (w 0x32426e80250292 0xe001802900aa 0x298403885891189 0x1f6c3a3885b013a) (w 0x1a046c988af0fbe 0x21fc007805d0532 0x15400188f711ae 0x1a52001c0c90052))) (q (q (w 0x2262014c6251cda 0xc474405584d2 0x14425e84f08193 0x436193821307b2) (w 0x1a62087c1a31e8d 0x216c406810f1b5e 0x31c48a8027129e 0x23dc26383d8821f)) (q (w 0x432099c915064e 0x40fa086c1330a8a 0x2dec20784d103e2 0x15dc53041338a8a) (w 0x2fc7cf88f7098e 0x2b940118854826b 0xcea011ce9314c2 0x105c01781c90c5a))))) (q (q (q (q (w 0xf1c18c8351003e 0x13c42768067065e 0x1b1409a80e30046 0x31c48a82f90a0e) (w 0x4f666b8245178a 0xd4401781550f29 0x13c420c8067065e 0x91436280e30046)) (q (w 0x2e246818cce82ab 0x8c43f84ed076a 0x17fc47b83db1ac6 0x5544ed81a311ae) (w 0x9145e28cd7026a 0x245402c88af021e 0x55606380c90a0e 0x23dc19783190bd9))) (q (q (w 0x235c09984f107b6 0x4d40aa813d0046 0x2f14362850719ae 0x245402c88af048a) (w 0x8e064810f018e 0x74482a8b111539 0x1a8c26881bf04f2 0x22bc06486c50046)) (q (w 0x43c063891500b2 0x8c08688988047 0x31c48a80c90a0e 0xb840f6852c8047) (w 0x2e4c0e484f3197e 0x155c2ad8e931bd6 0x448c2838b0d0142 0x2861228bc50266)))) (q (q (q (w 0x10942ad80f50b3d 0x9e40e88b930d0e 0x2f1405086a3037e 0x4cc73288af048a) (w 0x8c6d786b90246 0x32428380c7122a 0x8e462890b021e 0x32a050c1d105e1)) (q (w 0x148c04386750476 0x12ac393874b099a 0x1b94195857505f2 0x3d653088550f5a) (w 0x954030caa300c1 0xbe407a80010472 0x217c3ff885b0ef6 0x436255873114c2))) (q (q (w 0x12cc6168f9d1681 0x210c4e18858821f 0x1482091c84d0ffe 0x8d427241338856) (w 0x4042878e20826b 0x34ac0ad801b01fa 0xc8c134401b823e 0xb2436a411f8326)) (q (w 0x190437684890c4e 0x4f61ab8355005e 0x38220aacb850dd9 0x16940adc8570f9e) (w 0x11ec07a41698d36 0x148c29083d101d6 0x26412d869f0472 0x29844a182f906fa))))))))) (q (q (q (q (q (q (q (q (w 0x32b432f894681d7 0x48c64a879a81eb 0x401a0b8c84d0ffe 0x6fc27684f1078e) (w 0x270c3728242831f 0x64e42d88550f0e 0x25aa0d4c24b216d 0x1ac442189eb0ae2)) (q (w 0x32b459f89688357 0x4820dac8431432 0x6de16d82e30612 0xda20e6c2650d65) (w 0xf0401784371d06 0xb8a0efc1cf0392 0x3e6122825301f2 0x63e0df8359031d))) (q (q (w 0x27bc02f869f13b1 0xa5c35788450ef2 0x3962b180e480bf 0x78e17e863b0851) (w 0x15842b181eb0239 0xd0c72086d51686 0x8ec37f411d860a 0x4f609e86ee83f7)) (q (w 0x63a105c2f704a9 0x16f43f342139686 0x379210ece3b1c3e 0x293211dc915046a) (w 0x9062ee86b90a16 0x21ac576871511fd 0x13da124c1630487 0x87628587bf043a)))) (q (q (q (w 0x1252125c1632011 0x18b45a9821d0492 0x30ac12286d30b42 0x245412b906d0482) (w 0x1b1409c8d9f003a 0xb841d98008843b 0x1f9c36a85bd03d6 0x2d0c2b180e5060e)) (q (w 0x23c1228257043a 0x2fc50840099b3e 0x15e02b82da843b 0x23244908655122d) (w 0x18b402b81b30c32 0x58c04782450db6 0x2b447f4057803a 0x740b181390dc2))) (q (q (w 0x11a056c0031226 0x28743ff8a97076a 0x1b84434886d0fb6 0x244a120c8ff008f) (w 0x19cc25542498192 0x96e261891484b3 0x16e430e800d05c1 0x251c0c5820484bf)) (q (w 0x1f2c3e38005018a 0x347454c84510866 0x1640688c50442 0x316739897b05c1) (w 0x3140d980050a41 0x11c418c8605017e 0x78431440058cc2 0x3160a48245036e))))) (q (q (q (q (w 0x741a88ebd1cfd 0x62e0a484db0092 0x1074186802b013d 0xaac35b8ed31cfe) (w 0xeac1d2818b018a 0x17fc36281390092 0xae0a484db003a 0x6844aa81cf1b89)) (q (w 0x27e122827b1b16 0x2e241ee8005121d 0x1f3c57680d50a46 0x21ac43787db143a) (w 0x2454372886910ce 0xd441a78353005e 0xaac186809f0632 0x1aa426d802b1b36))) (q (q (w 0xdb412b88f7048a 0x1600e85dd0292 0x159416889a30c4d 0x2cb407d895518e2) (w 0x1712015c30d048a 0x203406a9113070a 0x4e400e87db0e86 0x1e94206409f8d8a)) (q (w 0x1adc20e83d3013e 0x17741b68257018a 0x293c00985a50bfe 0x3af472e802b00e2) (w 0x1a8c2dd85b9003a 0x119463882e5000a 0x1b1409c81490aca 0xd4c12d409f861a)))) (q (q (q (w 0x1c40a488f70632 0xb74184809e818b 0x39740158045018a 0x5241228ebd061a) (w 0x1a8c00e86c50272 0x1600285b90b76 0x49c16e897b0c45 0x3eda015cda91cfe)) (q (w 0x9c431182fb0c8e 0xeac1d7802b1b6a 0xae2d982450092 0x36d443483d30b95) (w 0xd4c13789150dca 0x27e0a4836d0632 0x25e44bd89a30c45 0x49e5cb81c2818b))) (q (q (w 0x1af404f818b818a 0x17e42d981490a36 0x91418686c50272 0x9140c5409f800a) (w 0x4120c5c30d0b66 0xac06281c30202 0xaac0c583530af2 0x136c00a830d013e)) (q (w 0x144c385b30bf2 0x1b1409c801d048a 0xf4c2f640058292 0xc641a989150ba6) (w 0x5242d9800511ee 0x1b841e984b08057 0x1fdc50e89c31712 0x23dc4ae801d0ff6)))))) (q (q (q (q (q (w 0x1b1409c8149003a 0x4b4184815c813f 0xf8c06c804905ba 0x91473585d3147e) (w 0x24542bc809f114a 0x16cc26d802b044a 0x4e412b8245130e 0xae00281490d8a)) (q (w 0x245204fc4db19b1 0x31618c83530dd2 0xe3206ccd9d0dc1 0xaac0fc81058cc2) (w 0x3e432882750b4a 0x60c0d0802d039e 0x243a016c149048a 0xb431482ab020a))) (q (q (w 0x524377891501b2 0x2934362813904ae 0xaac1c6402d803a 0x1c47998d9b0cc2) (w 0x31448a84c30bda 0x914016831906a6 0x95c00e814911ee 0x23a2016c6c50272)) (q (w 0x1f6c06a821b0482 0xd4c48a86e510d2 0x5241b6801d0632 0x31600986c50272) (w 0x11c3b486610511 0x243c00988ff11d2 0x83406286ef122a 0x14015809f005a)))) (q (q (q (w 0x1b1409c8257003a 0x19fa002c14906da 0x2b448a402b8292 0x1647480051b3e) (w 0x304217817b0df5 0x148c29080eb0956 0x270c3d6866f021a 0xbe4149885507a2)) (q (w 0x14124402d94c2 0x11e0b686e0800b 0x41540df8b11016d 0x11c054814b130e) (w 0x1b1400282450d56 0x52c013409f8cf2 0x8a054c0050c5a 0x27a056c00505da))) (q (q (w 0x27e48788c50152 0x1417680ad112a 0x90c12540ad922a 0x27c48a40b782fe) (w 0x3061228986813f 0xb648684c70059 0x23fc01684c70115 0x1426e825d056a)) (q (w 0x2b405486c710aa 0x20ba016c8f7122a 0x17d401685cd0b66 0xb60028245013e) (w 0x30404fc0cf1229 0xd6c3c1819b037e 0xb6002802d0552 0x21fc09d82010b09))))) (q (q (q (q (w 0x1446288ff1856 0x11477940a9815a 0x215436582e516d2 0x33c2638bc50116) (w 0x14122825d056a 0x279419e8365122a 0x11605488f70552 0x97402280f300fd)) (q (w 0x2a40168005048a 0x124c2f1890a805b 0x109c31540459e76 0x1f3c31f80bf0a4e) (w 0x3024312886712f6 0x5bc35484bd008a 0x9140c1819b02e6 0xb448988f7122a))) (q (q (w 0x1b6c5a98056808b 0x9140728257003a 0x1202bcf39000a 0xb448980098012) (w 0x18fc61181a880ff 0x1fe022807f0b76 0x9ea045cc0920d9 0x91418482cb0242)) (q (w 0x16ec0c081a88153 0x39436d80570c92 0x219c40c8005048a 0x6a202bc86b15da) (w 0x2a403f40ad8b76 0x245400e808b00ae 0x116022802d1226 0x2b461189ab0301)))) (q (q (q (w 0x16dc2fc87fc80af 0x301c05b407f808a 0x1fc487801d149a 0x7409c804507ea) (w 0xb448980e504ae 0x22022c005048a 0xb448980050626 0x304c2268cb48013)) (q (w 0x134c2c2858301d2 0x1f3429085230ffe 0xad426386e110da 0x2d0c0ec891511ee) (w 0xfd40b1813911fe 0x244c00e80050012 0x143c142407f805a 0x168427a408b837e))) (q (q (w 0x10c2054c005037e 0x1b84437870f0272 0x58c48a82570116 0x1f9c2da801d07ea) (w 0x2403f8045048a 0x2b60168913000a 0xb8416e81eb06bd 0x2a465f80ad0db6)) (q (w 0xfd42da807f0116 0x244c02287e70012 0x367c0028245005a 0xfc0d18fde8013) (w 0x40ec0f9402d8012 0x32cc0684045848a 0x16d47cf80450632 0xfc48a802d0b6e))))))) (q (q (q (q (q (q (w 0x91400284d10d52 0x4484004808f1226 0x21448a402d800a 0xfc06888551386) (w 0x116004808f1226 0x82435b8771019d 0xe9c0d084f311fe 0x9ec0b98f9f0b6a)) (q (w 0x103c01f89151b52 0xaa415580450372 0x1426886a9005a 0x240478913048a) (w 0x2b9475490a280ff 0xaac02281b900fe 0x914047802d0552 0x21fa016c009000a))) (q (q (w 0x30ac18c82e5187e 0x231447f8ae505c2 0x3aa47cf90970392 0x7c466c85450a9a) (w 0x134448a802d178a 0x9140028009007e 0x5d41728baa800b 0xc4c4898ea92122)) (q (w 0x72a004c03f122a 0x2c042d9802300da 0x2452d8541088a 0xc6400284f906c2) (w 0xc4c489806d007e 0x1a94402400989a2 0x3aa476381c905c2 0x243ce8f950a9a)))) (q (q (q (w 0x21fa004c4d119ae 0x23dc18c84190446 0x2cb4612808c805b 0x25d458085a5005a) (w 0x22640048341037e 0xb4c315402d800a 0x1e745e285b90882 0x8c489402d805a)) (q (w 0x1fe35f88c4808b 0x2cb40388b071189 0x23648981bf1132 0x234054c05100fd) (w 0x25d418989131132 0x2360168319000a 0x64c363862d0c49 0x2b600289130a1e))) (q (q (w 0x267405680a909e5 0x1444c83a30882 0x16e401681bf0632 0x244c0468bc505a6) (w 0x2f1416985b90c56 0x131c290402d811a 0xb6189802c811b 0x2a648984171229)) (q (w 0xc6405484250dd9 0x7442dd800b0012 0x18fc4bd862d05ca 0xb40e882f1005a) (w 0x109437684f88013 0x2f142dd80050f56 0xb5c66b84d105aa 0x219c604402d8012))))) (q (q (q (q (w 0x26b421385270f9e 0x2447b84bd017e 0xb41a184d1122a 0xd0c11d402d99ae) (w 0x23dc18c80051132 0x1f9c2d28bc51f3e 0x2a600482d5005a 0x111c6de845f09e9)) (q (w 0x189c316837a815b 0x22644ce8915015a 0x6fc7cf80411226 0xb5c16a8bc5005a) (w 0x2b605480050012 0x2de27a850b0b1d 0x3a8431340c588a6 0x13e40638567086e))) (q (q (w 0x3140068f9f015a 0x1043f380050152 0xb40df82d5178a 0x26189800905ae) (w 0x2e4406280450acd 0x2f9c0df86a50b66 0x159a016c009003e 0x214c27a84f30a0e)) (q (w 0xb45808e95038e 0x245f381bf003e 0x6fc05b84f0805b 0x13ca022c00917ce) (w 0x141c4ba8b9310a6 0x3b1c2b382db141e 0x2f9c0df802d17ee 0xb600480451b8a)))) (q (q (q (w 0x2a6236845f0c4d 0xcba016c045005a 0x3b1c35285b90082 0x2f9c507862512f2) (w 0x32fc612807e808b 0x7d44aa82df1226 0x3714054801f008a 0x14400480051132)) (q (w 0x32fc0a84045805a 0xe8c276850f1c3e 0x6fc35289750c56 0x114016800917ce) (w 0x2f1402082e2808b 0x245f3802d008a 0x2f147cf82e2805b 0x1a947318974808b))) (q (q (w 0x245f3802d008a 0x3e8416c8ae6805b 0x3aa401784891a6e 0x73c0e4806d1d9e) (w 0x131c26280f6808b 0x22c229850b00ff 0x169402288f71132 0x145e28041005a)) (q (w 0x245f387e70b66 0x142c287807e8153 0x7c054846909e6 0x72444c800d0082) (w 0x6fc5e2804511ee 0x2f9c3f385b30b4a 0x10601680050012 0x106443f823501bd)))))) (q (q (q (q (q (w 0x2f14002889900a2 0x244c02082dd05ca 0x245f381c91686 0x40b427f407f805a) (w 0x3b459640a9898e 0x7245a1891300fe 0x2f14016804511ee 0xb741728be7037e)) (q (w 0x2a203fc0090082 0x226403880a9846a 0x23dc3f380050b4a 0x245f3802d008a) (w 0x140548898815b 0x1e407840b791ee 0x245405b80c58a0e 0x2cb419783651c4e))) (q (q (w 0x16940df8899015a 0x1f9c0028bc50082 0x2f9c016804511ee 0x2b618989130012) (w 0x2de246812d005d 0x1bbc5fb857902ba 0x188402281cf009e 0x13b46f584630082)) (q (w 0x6fc2788faf00ce 0x724056818f07d6 0x1fc5e2808b005a 0x245f387e70b66) (w 0x2dc785857880cf 0x19c5d18e270702 0x37ac2318faf07d6 0x2b427684f1031e)))) (q (q (q (w 0x188402082dd00fe 0x6fc5e287e70b66 0xb402281cf0392 0x36da020c00917ce) (w 0x387c429893f0d12 0x1a1461284ed09e2 0x19e5fb85071d26 0x7c6db86890d71)) (q (w 0x2fdc1e28853127e 0x11b422f862280ff 0xe2a045c4ed176e 0x13c408086b90d12) (w 0x214c49f807f003e 0x1fe5fb808b078a 0x1fec13685831d39 0x3143f58a1d0f1a))) (q (q (w 0xe1c13e84c701ee 0xbc246848f0d16 0x4240cf81450bb6 0xe8c1d0893f003e) (w 0x22641e284e710a6 0xb6411988f7039e 0x244c002891506ca 0x142c713857917ee)) (q (w 0xb34033807f0a1e 0x11402086a512ea 0x2f9c0df802d0392 0xdc407b40ad8012) (w 0xbc05bc3e7098e 0xfbc00f8101025a 0x73c316861f08da 0x2fdc48982d911ee))))) (q (q (q (q (w 0x1c1c2858e270af2 0xb34033807f0a1e 0xb40e4804512ea 0x13d400280410d4a) (w 0x245f381bf015a 0x7c1fb802e818b 0x314311843b0882 0xb640e780ad09ea)) (q (w 0x143c3838e270af2 0x25d4166806700fe 0x6fc01681c9008a 0x104352800917ce) (w 0x18b405b40ad800a 0xbc220862307de 0x13a470f80fd025a 0x142c2878707015a))) (q (q (w 0x244c033857900fe 0x6fc0028bf71c4e 0x11447b81cf0392 0x25d4352800917ce) (w 0xb402082d9059a 0xf4c1b88b8880cf 0x76c274857c80ff 0x23dc5ed806900fe)) (q (w 0x1fe489862d0d4a 0x2b637a837b1229 0x244c03f885317aa 0x1140df80051132) (w 0x25d4352800917ce 0x187c31680670082 0x3eda03fc313005a 0x4e400e86ef0af2)))) (q (q (q (w 0x160c16140b79226 0x1ae43c387ff0a1e 0x123c343885b10be 0x18b42bc848d0d8e) (w 0x3b9c2be40c5922a 0x1bbc06240cf8a0e 0x2dc36284d9019e 0x140ed83c3078a)) (q (w 0x2f9c02281c9037e 0x1044ba86a50012 0x1fc016861f00ce 0x24541bd8912816f) (w 0x122c27a86f51686 0x1444c80b70742 0x7240048be7037e 0x19c0208975005a))) (q (q (w 0xb0a03fc07f0c5a 0x217c3c387ff0b0a 0x1bd448a86c710b6 0x13a4084812f0036) (w 0x6f200dc57d0a0e 0x2b200dc01b0286 0x226400a86f10252 0x6c27381010afa)) (q (w 0xf1400f83131226 0x72400281db0786 0xb6416689750012 0x187c31680670082) (w 0xb40e7807f005e 0x4b437785788037 0x143c0808707015b 0x3a4c236808b003e)))))))) (q (q (q (q (w 0x1140e481bf000a 0xb64352800917ce 0xb40e7807f005e 0x1044ba801b0742) (w 0x1c1c09f80ac8117 0x13d427685070a1e 0x1140df80050116 0xb64352800917ce)) (q (w 0x73c03f802f00ce 0x25d400d83a1005a 0x13d200dc3130082 0x15e4096810101fa) (w 0x141c28787070dde 0x110400f802f13da 0x6c311893f0876 0x73c0e481bf000a))) (q (q (w 0x1a940048be7008a 0xb402082d912ea 0x52426d8cd68013 0x126c44c401b8012) (w 0xf4c82685ec805b 0x23dc01688991aee 0x1a9412f4041922a 0x2ec78282de808b)) (q (w 0x4054377804080cf 0xea431581cf05a6 0x11400e81490bb6 0xc344aa80fb00ce) (w 0x1400d897b0012 0x1104315406792ea 0x25d480a82d30f3a 0xb4c0f7899c80ff)))) (q (q (q (w 0x1fc01686ef0dda 0x11400e800500ce 0x19e4aa801b12f6 0x8bc15683cd0dc9) (w 0x1fe48a831909f2 0x1403f879d0081 0x1dbc08840418292 0x1b043c587fb138e)) (q (w 0x9fc4c88ed71c96 0x416446288ff1216 0x2674238831911d2 0x12f40208e2708c2) (w 0x3ec0a481271f92 0x19c35486490202 0x6c4bd8955008a 0x2264004801d061a))) (q (q (w 0x2af43f7401b800a 0x22644628f7b031a 0x742df802d121e 0x2ddc00286d505ca) (w 0x82c065402d8036 0xe7c37f874d010e 0x148c29080390226 0x219c0b3877b0f9e)) (q (w 0xc4459c8ab310d2 0xe611a827f144a 0x242c55689a3103d 0x6c0048149005a) (w 0x6c00482488037 0xc00488e88037 0x4c01b0272 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,16711131221),(2,16711639223),(3,981874339568910491),(4,16712032443),(6,873801142919995547),(8,544996034964029495),(11,227055258738714),(14,16980582641),(16,13503521126143666995231),(17,1121522766153515133),(18,136904634491092),(19,15704498285),(20,72846488553454369890631854),(21,1121523315036872867),(24,13020446739),(25,209471596314776),(27,17047486523),(28,4685882867372656115767),(30,4685954937063872413769),(31,2089179),(33,59485244981182858766646842181810511890),(35,572025879535648833),(36,116011497177239),(37,9335133493865228009658),(38,105561236906039),(39,1139547610023633083),(42,11437801014920722399270),(43,9335110968168294957219),(44,16107167803),(45,8523377663333631443111),(47,544992735221260317),(48,871593207117507811346397437970),(49,873787398689071253),(50,206724293787769),(53,8437759726030497882925840233734169),(54,120410818961567),(58,93696436745360302324047897),(59,25234505849),(65,12885926009),(66,25637150847),(67,1270046982769172501),(68,828762947891519640),(70,23220412490),(71,139104932937947),(73,12988048112296506105877),(74,16644964457),(75,846775772654704574947863576604),(76,68723436617764),(77,111225344864161332294328365),(79,1144051210657808509),(80,129758144192675),(81,72544183289001987957129272),(82,8117526774614708134039),(83,9408897950512930357434),(84,53882177118230),(88,15238154651146542121142),(92,210023768129718),(93,12215214247),(94,140202766459055),(96,1058472920119468215),(99,17114800353),(100,16711843965),(102,70730278001244872233148578),(104,25503285373),(105,139104932815041),(109,69827109068862),(112,1148541063168213174),(113,1058448729051619482),(115,188031118925897),(119,8670987641422529978526),(122,118487348404147864424038430),(123,12618608884295006355538),(135,76473450434697500208668832),(136,12988048245887706341461),(140,139103993340091),(141,15495837047795626106935),(142,1148557007496159419),(143,93695551342177711003418671),(145,207266465456159),(146,17114063003),(152,3357690258173146202137),(153,1558304301049856077),(154,1396146674501804054),(155,3579078222949680128025),(156,16711950460),(158,1148557009375551675),(160,9150666051479267770566),(163,128651250049080),(164,136903896236219),(167,544992735624077337),(170,1148550411970011312),(171,1121528813870293145),(172,990912328639307975),(173,15385643027639401406546),(176,9187564043224032395416),(177,136905305702511),(180,1878130245619179611),(181,1085496718383661229),(182,210564866211905),(184,7748813913771533008054914541600814),(187,126037896212163589038473275),(188,4685981954811332403259),(195,8744657519176167129237),(200,210564597424183),(202,1039940358517843637395454910514),(203,1053942376886640753),(204,4464621029776719159352),(206,762594036225589374090643406866),(210,9371999958214516793416),(213,21104030033893178147398022843131478044),(214,139103993340097),(215,34156102471249898267664434),(216,4686017992406524878904),(218,933443363796670676404697423928),(221,9187523506980437688513),(223,14295916706),(224,8117540287063193477299),(229,123160269275294),(230,299612925378842683916455182391),(235,8560329695527897055394),(238,96725429056287803458338861),(239,8670884048183659610267),(241,563016481458946093),(242,29017208394613598349262876),(243,139104060350657),(249,70729171052474814881349786),(251,8707903658564343349445),(253,218257487716386),(254,131957100691567),(255,17114341559),(264,75264266360667489172652181),(265,9335025395928023793826),(267,3357586675382052339737),(268,13577375657532292988975),(270,23220936795),(271,1878059873988960291),(274,140203505025255),(275,230910864531553),(280,563016480854605880),(287,72544183289055318364651602),(291,15034212527),(292,16913473748),(294,14227824723),(295,8523341629039725543619),(296,186922681475123),(297,7600905337914900496554),(300,1765621069173809217),(304,563012082338439227),(323,1035951066644742217),(330,12988039105096849178701),(335,1080992568865448047),(336,563016480854646843),(337,1693459025222631545),(338,100065759666233),(344,846779545894019226),(351,188026689642551),(352,792354167776207731092487938113),(355,105565599031351),(372,4612231011161266937912),(374,1121520016569147575),(377,188031119573144),(378,508967237542551617),(384,4169459615997977436233),(393,139103993241787),(394,27985420317),(397,193521630584911),(399,4169401056556961308692),(402,170428664832031),(406,1556606),(409,30830486434561701509111874),(418,8892344074404737130656),(419,68727597760571),(429,869297544769233062),(430,109959283810407),(433,71636972352453842398699675),(437,1139543212648046779),(438,14631469139),(439,1144019870952112191),(443,1053939631262097570),(455,594281949503887124846892171314),(456,12175729348854992699467),(459,4464580473188065361940),(470,8486484168588538347603),(472,9408961006405808619712),(473,76773873942032803291283615),(476,2454382035424650360955649030078492),(479,15033122875),(484,17114497107),(487,56629748228121),(488,69827377872956),(490,114860718573300311793557586),(495,14228111443),(502,9335065928325274271897),(505,12544168821176234745927),(508,571989592027619350),(509,111225640025578960065405001),(510,1860092211704021144),(511,2089050),(512,8892344074403931758745),(513,544985588395606036),(514,1032282),(516,139104395894971),(517,14462819373070820950046),(520,767586904140674781940600422438),(521,76473413581746148623417532),(522,15053002574194771812418),(524,959373384130699413),(525,206724293140536),(538,64080447821808603927035959),(540,72846340961481884079562888),(548,69827109462119),(549,37782916652443498103365680),(553,1022438076189417620),(557,126045163873535462872596498),(558,229255355588658),(565,5172640918228211180420226925174933),(567,68725584216129),(571,1139539913509134509),(574,9335065929974743187604),(575,38884584370719939301339842299134664754),(576,227066198753383),(578,69822218392806166673662015),(584,864793395251576953),(587,579425457228504960079600435224),(593,933437922818690540249880649778),(594,139103322153133),(603,631421963886746561797303107744),(613,138546586157112),(615,15906611389),(629,3948067152568141668402),(631,14094319715),(652,1148531717319377078),(661,1148557009375551713),(663,11364149196093332611122),(666,2089119),(667,136904768659609),(675,33249297426094277687582770),(686,37783101322573159687004233),(687,139104395993275),(696,563016479579676728),(698,25636626479),(711,129206039650474),(714,572023677089415223),(715,12544740838806815129664),(716,17114603703),(720,1139531666299592891),(737,66499000725603520987332794),(747,1148547113099583681),(761,8892393620597372362925),(777,7121289991998116544671),(779,1878057675569782834),(799,1058449279075770522),(805,12886147129),(807,138554573168874),(808,8670987632625430446250),(811,1148557009912078523),(818,193520556580895),(825,210015244574799),(827,227057674657871),(834,136904768757973),(848,1044962120432009390),(868,14228324407),(872,66526158307384),(878,229254751731747),(883,17114603707),(891,213859441066002),(892,846779546229620799),(893,216058464321554),(894,216059135492124),(895,218257487577106),(896,222655534088210),(897,22951403539),(898,224855362748446),(903,3547457),(905,139103322153148),(907,213310356422684),(909,217708402933788),(910,1878059875398467634),(912,126941195826498353548836900),(913,213860246470686),(915,217708537167902),(916,14905446649199556313122),(917,233103042428978),(926,14094393462681389973631),(927,3350807),(929,3449113),(931,3547417),(933,3219739),(935,508963389252001865),(939,1013430327178862740),(941,4464580490232441970761),(944,208915598417979),(949,231453774987314),(956,3416373),(957,3449141),(958,13577348635934931419201),(960,3547445),(961,136905372786872),(963,3449143),(966,3547447),(968,3416379),(973,23576414949485369715179550),(974,113262651236539),(975,1139516821147672730),(981,8670987648019868434602),(982,3383643),(988,3252551),(991,136904701550793),(995,3219787),(996,53332018733085),(999,3416411),(1005,3449173),(1006,382838957433831449),(1008,14648110967041361903671),(1010,190221619208218),(1012,229254751731762),(1023,3514721),(1027,122608902586519),(1031,3481959),(1033,140202833862830),(1042,3187055),(1044,1022576859977044981695614959646),(1046,139653010636896),(1049,170428463505433),(1051,441402795221245977),(1055,1387155418232684563),(1056,76473450434700248450793632),(1060,8892199941622730186912),(1067,3416445),(1072,554662729647884765131667849364),(1081,1720444884227727407),(1085,210015244263455),(1092,140202766614686),(1098,1121528813870391509),(1101,136902688120985),(1106,1121523314298642585),(1112,68727597760541),(1144,128656149364835),(1145,108207494967673679778693175),(1176,1144050660901601400),(1179,136355549855849),(1182,1693419987928932408),(1184,4464580494080531169330),(1187,215509513912350),(1188,2877989338365145890834),(1194,139104127639708),(1197,3383607),(1205,2878034374362090684444),(1206,22952968262),(1210,13020651699),(1211,873801694353637530),(1212,139101912670395),(1213,1139541013624758459),(1216,14698569890),(1219,129208120131762),(1230,140201558532283),(1238,129206173786275),(1242,188023401308239),(1243,179775386009630),(1246,136903694753975),(1247,136904768495799),(1248,3088753),(1249,3383679),(1251,3416405),(1256,25703686200),(1257,139101912703165),(1264,139104060350669),(1268,210015244656719),(1269,227057674633295),(1271,11363577191111296696349),(1272,3449209),(1273,8117540287063797637321),(1278,19647332235249631397019684),(1279,1720444883825188926),(1281,113262516822174),(1285,139104396091548),(1286,139654084771951),(1292,3383639),(1294,3449175),(1309,25233924161),(1316,139102986444957),(1318,16107765865),(1321,1139530566318252226),(1324,139104395894977),(1326,264946674236744959268122492955),(1328,25502392385),(1330,188023401234505),(1334,1387175210046152740),(1349,1040455772025577635),(1353,210015244656747),(1354,25503432812),(1359,206716306792504),(1361,193520556580889),(1370,193521630584905),(1377,34156102475776039628357682),(1379,68725986787360),(1380,563016481123401784),(1385,188573828259913),(1387,25502392379),(1388,188022595706905),(1392,46733405380633),(1396,228706539601976),(1398,3481969),(1401,188023401308233),(1404,25301082222),(1405,69827109437544),(1412,188022193053721),(1414,124258908332215),(1415,8892375601800682209456),(1420,9408681751339450286230),(1421,11437553315291949621270),(1422,23576045938027306682605586),(1424,1139543212782231701),(1428,23019364411),(1429,12483739699),(1434,11437274092115052650534),(1438,112712828297402),(1441,139103053717676),(1442,210015244181535),(1449,131957302050973),(1450,1040435979809480854),(1454,1085495068646252720),(1459,123156108107928),(1460,1058450378654703779),(1462,7527140881267734954138),(1464,855787295844130979),(1469,1121520016971964612),(1472,38486598271001),(1476,22951977030),(1477,7158192487895150117023),(1478,25502392349),(1481,132507057873052),(1484,207266465587307),(1485,69827109437496),(1488,563016481123041336),(1492,139104396075196),(1501,16643924073),(1504,8744603470484557111450),(1512,122607761555607),(1518,1085496715363246236),(1521,188021186420761),(1522,34155733437280435375947804),(1523,129205368479907),(1524,96718677547955176495046704),(1527,105565599555647),(1529,22951976982),(1530,32039412254177979615526942),(1531,139103993241793),(1532,155586130198558),(1535,3763473600595984924690),(1536,1765480878152605755),(1540,1720504262822486143),(1547,229254751731771),(1554,136903493427353),(1555,27505866598602031528951835),(1557,136903493345433),(1560,1022421581367271574),(1561,13624737991),(1563,1441214007528112187),(1564,210022425419889),(1574,13208440772759567261751),(1575,11806425167262682415129),(1578,186923084324889),(1580,572023680512360504),(1582,1878059874593038386),(1584,13422764137),(1585,139103993241788),(1589,169332911333421),(1593,1139527816935088315),(1595,210022828949631),(1597,3800349060048760324114),(1600,11806353092076055756831),(1601,22951927830),(1605,136904701452441),(1606,28790497312),(1608,1072120154173813226985646358588),(1614,66526158192659),(1615,69827109044280),(1619,27985420347),(1621,1139539913106489500),(1622,188023938105423),(1624,22817710099),(1628,22951452691),(1631,10403119253),(1632,127556637245542),(1633,4132561623149539852316),(1635,1040455772025577647),(1646,111225344864161332294426697),(1648,1040456322787778709),(1652,1053954476615459010),(1657,210015244263483),(1661,12027736557651680100423),(1662,22951927878),(1663,131956831412335),(1667,22951796803),(1674,22951829571),(1676,1144046260976042068),(1679,208915598811181),(1683,208915598811213),(1685,1008928924963709084),(1690,209463072669770),(1700,436895898602577945),(1701,508963389251952713),(1706,17114603727),(1709,25301065793),(1711,1062978720179380399),(1715,186922681638989),(1716,9334921800491271078058),(1719,188021991727135),(1743,17114292407),(1746,1085497268139327537),(1748,10403119255),(1751,136905372737737),(1752,72846304040963891955007624),(1753,1720444884026400799),(1754,129208120033446),(1756,139104060448981),(1759,544992736093814834),(1761,130305551278274),(1765,193520556580893),(1768,17114341551),(1772,36573843407512661087682610),(1773,139104395952315),(1775,945889565199456730109268525122),(1776,1062978718233223331),(1777,7010609527556127703207),(1781,124808261599429),(1789,206716307120201),(1793,1720444884227645487),(1799,188021991792671),(1800,1720563082667376671),(1802,139104396075228),(1807,107212853936277),(1810,1396146674501730326),(1811,17114341563),(1815,15348010855689907126297),(1821,89620667891861),(1823,11437553315291949621286),(1826,190221619208266),(1827,1080988168939872365),(1829,31133455799755205266300978),(1844,4685968444562810060850),(1847,123159329726664),(1858,140203505017057),(1862,8707921659766834151596),(1865,123709890928812),(1866,1139539913508995228),(1875,36574175471427834085908539),(1876,121510733455532),(1877,1139543212648120490),(1882,15436030057),(1888,1040455773703495846),(1889,1139532216055341243),(1891,112163139592379),(1892,17114603713),(1896,136905372639433),(1901,17114341535),(1909,27985420396),(1919,932350688801276086),(1931,123157785346099),(1940,69827109388350),(1948,15705358435),(1952,1053968770869780564),(1954,25233924200),(1956,128658296529007),(1957,8633941019887630368831),(1960,12214804537),(1962,7121289991998519263407),(1965,17047486650),(1983,127007687401635),(1985,12885925949),(1991,210018935758913),(1993,210019607298175),(1997,72846082657525255842046111),(1999,986394983572717723),(2005,13577668391508474953832),(2017,102262970982504),(2018,71637525696215513090637978),(2026,8707921672961711890605),(2027,25502941309),(2030,14094393464880413196415),(2034,210019607330943),(2035,207270828261503),(2036,864793391560335464),(2039,1085480772847411358),(2055,918840439406518426),(2058,1139547607875961019),(2066,105561640116283),(2076,17047617722),(2078,207270828228735),(2080,864760955564572776),(2083,186922681647133),(2084,8707921675710759395486),(2092,1490995),(2102,1720507014756221055),(2118,136902688039065),(2133,227055728476219),(2135,1085497266528444587),(2157,8855392024067187081328),(2182,12885893177),(2189,139653682085999),(2198,127006882062499),(2208,1121528811856863385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2266840 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23dc26082b50071 0x1444c89150292 0x104a00dc8c511d2 0x524004801b060a) (w 0xc489801d0272 0x17e4430401b91d2 0x2f4403786bb0d7a 0xc7a016cd2b055e)) (q (w 0x23c405440398982 0x89a020c071100e 0x1762022ccfd143a 0x2cc35b804507a6) (w 0xe40288041016a 0x322c00a88d711fe 0xc24695802d121e 0x1444c819f0826))) (q (q (w 0x2400e814911ee 0x4e401580bd0cae 0x23a400189130dda 0xe840fb40158036) (w 0x3dfc066864f0b6a 0x24268854516f6 0x6e00a8895009e 0x23da015c0471189)) (q (w 0x1b844348a1d057e 0x58c612802a805b 0x4e400a8895122a 0x22640168009018e) (w 0x58c0638915000a 0x6c0048015112a 0xae2ae88fe8037 0x293446b8301121d)))) (q (q (q (w 0x240b187bf11fe 0x52016c01b002a 0xe601685f50a6e 0x287428f800505e5) (w 0x7448986c710b6 0x176201cc039005a 0x378c0178ea902b2 0x8a4115837906fe)) (q (w 0x1b426885f5000a 0x75a020c0150f06 0x10434b8b0f0906 0x3dfc2fa80051da2) (w 0x582020c01509a2 0xb400d804102ae 0xe447b8005002a 0x544f089788037))) (q (q (w 0x6c01389130c5a 0x1b5448940158012 0x6c3168009004e 0x741244015802a) (w 0x2488d86e28037 0xc9c0b686df002a 0x9a016c0051132 0x2432016c02d0012)) (q (w 0x219c26382350e3a 0x23c47b83270dca 0x2264004802d1226 0x54485402d800a) (w 0x9fc725402d805a 0x1bbc18c8f3920b2 0x1444c890b11d2 0xb448a80150012))))) (q (q (q (q (w 0x416413f81ae8073 0x1bbc18c890f121a 0x245400480051132 0x1f8c5794041805a) (w 0x244c01388d71dd6 0x24020801d1da2 0xb448a803f11ee 0x231400a890b0072)) (q (w 0x8c61288e8805b 0xe609c8003002a 0x23ac21a8daf071d 0x8d4004814906da) (w 0xc00a80051132 0x23ca020c0390272 0x203c8368ed1189a 0x3ce43b5872b10d2))) (q (q (w 0x1444c82350012 0x1a142ee80c7122a 0x23dc26380150082 0x1d5a022c0151216) (w 0x10428380450422 0x3d0201cc0390012 0x39a411f8c250222 0x1ffc2638833092e)) (q (w 0x21b43ed8787143a 0xc6448786eb10d2 0x40540b188f7122a 0x2400e808f0cae) (w 0x1444c8235002a 0x27a01cc02d0072 0x244c004802d1c4e 0x69437040418072)))) (q (q (q (w 0x21a41d6803f122a 0x38bc46d87870e3a 0x1e45c083cf04da 0xa0411a80150012) (w 0x3b440028899031a 0x1160168041184a 0x11fc01f803d1229 0x220c43b85a70bd2)) (q (w 0x247688c25008a 0x1444c8235002a 0x104201ec02d0082 0x13ac3c288d32282) (w 0x23dc4768f410fd2 0x63401e814906da 0xb411a80150012 0x10401c89130006))) (q (q (w 0xf600288990502 0x454043842d17f1 0x148404e8833026a 0x1f3c3a3878d0a46) (w 0xeb456c87e30fd6 0x1b82022c07911ee 0x2522023c8690236 0x389403a8135030a)) (q (w 0xf5c3c38281046a 0x2745f18d1500a6 0x24540238743143a 0x3c03c8045007e) (w 0x3b4461288d91102 0xa0401e891711d6 0x140048899056a 0xe44898003002a)))))) (q (q (q (q (q (w 0x384002c02d0082 0x1481c4009818e 0x2254011400f818e 0x4e2007c139001e) (w 0x235a007c00f0192 0x5601f88f70e9e 0xb9c09d8ac71225 0x22bc46e8877003a)) (q (w 0x11bc4894023800a 0x8c1ed890f003a 0x242c01f88f7002a 0x8e00788fe802b) (w 0xec2016c0051eb5 0x2c2443f40398bea 0x10617a88d6807b 0x1ffc0118aa310f1))) (q (q (w 0x22bc45f876110be 0x52022c003000a 0x2401188c51856 0x22ba00ac01b1da2) (w 0x24544898005204a 0xda00ac01d002a 0x11e00288af001e 0x540238ed10071)) (q (w 0x244c15580448073 0x11600a8783003a 0x226459a81a717d1 0x2643c287a3008a) (w 0x22bc01c88bf194e 0x744898003000a 0x5600a878304fa 0x4ec6278c8d0f51)))) (q (q (q (w 0x8c00288af05ce 0x231400a887f121e 0x1dec29740399856 0x5f43904045846e) (w 0x8945f288830c66 0x160c48a831d057a 0xb0461b8c810a46 0x1143d287f10ff6)) (q (w 0xb9c6a487c90442 0x14457864b002a 0x297446440458046 0x1eb411285230a42) (w 0x1f5c48a82eb02f6 0x16409b87dd0262 0xdb402288750b2e 0x8c00a90db0a3e))) (q (q (w 0x1445782370c96 0x11645280390bf2 0x4ec2c28c911005 0x23bc45f887905ce) (w 0x8c00288af008a 0x11601c88a5002a 0x11447b803f008d 0x58c02088c4808b)) (q (w 0x8c0078005014e 0x1140238015121e 0x8c6a4887e801f 0xe4007802506da) (w 0x106462803911d2 0x243c6a5908d11ad 0x242c01180150082 0x2401c88e9001e))))) (q (q (q (q (w 0xa341fc4009808e 0x22bc48a887f00f2 0xcc56b400f800a 0x244c007803f002b) (w 0x3e44c8005115e 0x22bc11e821710fd 0x8e47b8899000a 0x8c18c83310659)) (q (w 0x3c06986bd04fa 0x1445788d70a16 0x22007c8990012 0x26f2007c00f184a) (w 0x3c46b80090a16 0x1b1409c8036801f 0x3c00288af0492 0x2444d86c88047))) (q (q (w 0x7fc004400f801e 0x8c00788990067 0x17fc0dd400f91ae 0x4e426e800f07e2) (w 0x240018913003a 0x329c3f18a648047 0x24045fb84c71226 0x2400288af11ce)) (q (w 0xe601188f7001e 0x4e465387e301cd 0x1060078005115e 0x23ac61282ed01ed) (w 0x329c3f184c70082 0xfc40048005115e 0x4e401188f7001e 0x3a01cc0390083)))) (q (q (q (w 0x329c0354045850e 0x22bc482801d1226 0x114561800f000a 0x309426383db10fa) (w 0x239c4808f171206 0x8c0078009000a 0xe602088f70072 0x1b7c01c85810059)) (q (w 0x131c59480f68073 0x3c1f88005115e 0x23dc4898009184a 0x10601c89150066) (w 0x1445788371101 0x226479c8c2511ee 0x240208bf703fe 0x151a022c039122a))) (q (q (w 0x2cac48780450bc2 0x2fdc0ff81631e72 0xe448a8041003a 0x23dc0078009000a) (w 0x170a011c02311d2 0x134400783f1000a 0xda01cc023004a 0xfc00288af0a0e)) (q (w 0xda020c023004a 0x22bc02080390a8a 0x8c01f8025000a 0x23fc56982f28047) (w 0x4e40698c25137a 0x9600780091226 0x18bc81c80c70055 0x143028163004a))))))) (q (q (q (q (q (q (w 0x9600783f1149a 0xfc61289bd05e5 0x244c65390390fc6 0x22bc012890d17ee) (w 0x3a012c009000a 0x240f3862d0602 0x3c1f88a4d11fe 0x2fdc0b180250a0e)) (q (w 0x98447f402b8012 0x94283802b1226 0x243c0078005115e 0x1400a88ae801f) (w 0x242fa89bf02ae 0x3c00e89130046 0x3c44a83bf0a3e 0x3e0118005115e))) (q (q (w 0x1dac0ca40158036 0x22bc20982e511e2 0xdb40028b2b11ee 0xcc01f805b0632) (w 0x1bbc1a688890916 0x8c3768015001e 0x22242458db50012 0x3c377834d00b6)) (q (w 0x8c3768033007e 0xb400782490012 0x31c00a8d188013 0x2409c800f0006) (w 0x77c3114003800a 0xc48840058c4a 0x3e44c804d0013 0x2ba200ac3db0399)))) (q (q (q (w 0x5600a88a902ee 0x210c2518a191369 0x6e1ae869d0d5a 0xd7400d84c70029) (w 0x23dc00789111132 0x223a007c003007e 0x244a00ac8a30542 0x54462828b05d2)) (q (w 0x22bc2cc8ec90a56 0x112a00acd55133a 0x231431682150516 0x1a5c48988af1132) (w 0x12cc00a85dd0d1e 0x35544ce852b001e 0x24442cc8ec90632 0xea43d5400f8006))) (q (q (w 0x280c1078db50c56 0x16cc376812b1026 0x166477f890b007e 0x1bbc373800f1d92) (w 0x175c76d81ca801f 0x1fa2007c00f0dda 0x215c0b486cb0572 0x211448987cf0a46)) (q (w 0x3ad401f88f70d5a 0xfc47b84c7001e 0x231471388c5115e 0x1bbc22f8e8c801f) (w 0x16e45298eaa802b 0x7b40f481551d2a 0x4f401f8107061e 0x274a00dce150c82))))) (q (q (q (q (w 0x1b5400d830b002a 0x5609e86411c2a 0xc00a800f1221 0x28ec6ad8912801f) (w 0x5400789110037 0xc49b400f8006 0x7600185fc802b 0x1472011c0030c05)) (q (w 0xc46f40258006 0xb600189288057 0x241a019c0031199 0xc15940398006) (w 0x1060018140807f 0x2eea022c0031261 0xc04a40478006 0x1367a880088007))) (q (q (w 0x94a027c1d103bd 0x17dc21c4051848a 0x16e30983b280a7 0x4ca033c5eb0331) (w 0xa3c008406b8982 0x1b623587128023 0x23da037c4d111ed 0x10f447b40759302)) (q (w 0x1fe22288f680f3 0x23da045c44311ed 0x152447b408f8a8a 0x2662b588f6812b) (w 0x23da04ec56f11ed 0x153c47b409f8aa6 0x2a606e88f6814f 0x23da056c0d711ed)))) (q (q (q (w 0x155447b40b38a66 0x2de2a888f6816b 0x23da062c54d11ed 0x14f447b40c79f3e) (w 0x33629d88f68193 0x111a067c54111ed 0x147c00340d38a3e 0x160508004800f)) (q (w 0x36e202fc5eb00bd 0x66c2ea406d80da 0x13040ad40d58b6e 0x20465c852281af) (w 0x131c1f087bb0e7e 0x1224069408188ea 0x1894315800b0c8e 0x9da05dc0bb033e))) (q (q (w 0x322024c0890092 0x27ca044c1f3048e 0x27c4e940d98a1a 0x7a06ec6d50da6) (w 0x2dc41bb40df813e 0xb6c1ad8f55070e 0x5c3eb40e1867a 0x37e05a80de802f)) (q (w 0x33a2072c0750199 0x31c06440e78752 0x39604a80e481d3 0x5e061801709bd) (w 0x38446ef8cad136d 0x30e26386e10aea 0x188a075c0ad019d 0x27041fd40ed8116)))))) (q (q (q (q (q (w 0x1fc06740f19bf6 0x18fc084807500c6 0x18e0a680b5015a 0x270c33b8b45128d) (w 0x188c03c801e81e7 0x3b62d980ec81ef 0x380c5a2840b0dc1 0x3ee334840a81f3)) (q (w 0x1e740178ec71715 0x188c045807f00f2 0x3f66af85b30142 0x3f543ce80b316d9) (w 0x16e431140b38392 0x31a082c07f0203 0x41e056810517ba 0x3ca2084c3c3049d))) (q (q (w 0x40c36d410d949a 0x194c00f8b4309e2 0x1b4c76186d48227 0x13dc1d28dc2822b) (w 0x3d2c54988b48237 0x232a090c6e519e6 0x48609088c91526 0x242a093c9d11fc9)) (q (w 0x210a094c8d715e6 0x1a058c2a30162 0x16e0e282b100b6 0x2e2095cb53030d) (w 0x13435888431386 0x84a096c0090173 0x66655863f0032 0x40c1838e3b0425)))) (q (q (q (w 0x1b6a00cccbf0032 0x25e44ba81131782 0x1564373804a825f 0x14241fe4131825a) (w 0x3fc35784b71086 0x25544bd8647002a 0x1c4c02681311d0a 0x242ac812d0da6)) (q (w 0x16742b980ee8263 0x7c32980d301fe 0x2c1e38c730a32 0x84c03684f708a6) (w 0x1c4c1ff81310a0a 0x4b42ac86d3094a 0x1b42af849080db 0x142408d83ec81a7))) (q (q (w 0x22077c5590da6 0x1b459080ef01a6 0xd142ac86d30e26 0x1b4c0368a0b01fe) (w 0x1b82036c5590e26 0x210c4e18915141a 0x34e1898a4d0d5a 0x24540698a4d1fd1)) (q (w 0xf4c896873c81a7 0x142077c9151712 0x2c32028c6db06c6 0x121437240ff99c2) (w 0x34c004411ba0da 0x6465f812e81a7 0x6627683c3078e 0x39c055801d0845))))) (q (q (q (q (w 0x129c04c80cd0b36 0x4bc089805100b6 0xc4c034841901fe 0x11f40e089790032) (w 0x141427683c3078e 0x443435740198ab2 0x1cf443489f1003b 0x1da028c987002a)) (q (w 0x16e090886913e2 0x5400e405180a2 0x640288914803b 0x1564282806d0382) (w 0x34c00c804501a6 0xfc024401980da 0x28a022c00b0336 0x302414d8045002a))) (q (q (w 0xa6c35888431386 0x34c28281c1122a 0x640df855900da 0x44b420385d4808b) (w 0x66c0e0811b09ee 0x3d142ee80d48093 0x126024886913e2 0x12400a829f2081)) (q (w 0x66c02b40498a0a 0x302443489f1003a 0x1a8c03685590092 0x34c0228915037e) (w 0x2864077401d8032 0xa6c35888431386 0x640df806f00da 0x49a00cc009003a)))) (q (q (q (w 0x157c7f2401da21a 0x1ac442189c30032 0x1664004910d122a 0x40c631401980da) (w 0x13b4369812b12aa 0x11600c802509e2 0x12665f8e1f12ed 0x37ac0048b0d0161)) (q (w 0xc4c0f5804909e6 0x640128979022a 0x1142b085631686 0x22bc0bc8038804b) (w 0xae019802b005a 0x6448a8025003a 0x3f746188b0c804b 0x29448a86e50632))) (q (q (w 0xc4c01284ed015e 0x210c4e185a109ea 0x1be2012d10d0d62 0x3f7437281eb048a) (w 0x210c5a184cf1386 0x2488686b1004a 0x9648a81150626 0x163c39e8cc703a5)) (q (w 0x3ca4421836f1386 0x293448a910d0d62 0x37ac00583a10056 0x255408184f50796) (w 0x318c3698b3d03ea 0x9400c89150096 0xb602d80088017 0x274474a85b30e79)))))))) (q (q (q (q (q (q (q (w 0x318c0f4802b221a 0x2c5a18563005a 0x376c00c8915004a 0x443481e86b08017) (w 0x1e408380ce804b 0x91410e82dc8057 0x1b943e78319004a 0x443435889d1108a)) (q (w 0x2c0538b43060e 0x2400e89150012 0x44b4094400b922a 0x28645c483d3004a) (w 0x1bc88686b11086 0x2454004800b037e 0xb605386d68017 0x13d465f8e3b0111))) (q (q (w 0x25e418483c701b2 0x21418980a7005a 0x210c4e18025048a 0x64005910d0d62) (w 0xb61cc8520804b 0xb46ef85bf1e91 0x383c4f587270f72 0x270c3e784c71712)) (q (w 0x210c42282031432 0x1b9437083130d62 0xfc435888431386 0x24012910d0016) (w 0x17043f44025922a 0x1bec3dc803b07c2 0x2fcc4a38727005a 0x15d43708e111712)))) (q (q (q (w 0x1f3c4e18a1913d6 0x443435888451086 0x1bc0df815f097a 0x9400583f10012) (w 0x1fc084400b922a 0x1ac40058fe6804b 0x2e48a8009221a 0x23fc46b8067121d)) (q (w 0x2400c910d0812 0x424220899c8067 0xe64c386f512ea 0x3042d980bb1b69) (w 0xe605e83ff0072 0xc405f8bff0a4d 0xd4c5aa85b503e6 0x16fc1ff8245161a))) (q (q (w 0x149c3a680ca8063 0x87c62e8bff0dfe 0x226482c832500fa 0x1b7201dc4c70f9e) (w 0xec122803109de 0xe4462890d1b96 0xfc415a85bf017a 0x1ffc4ad88450f9e)) (q (w 0x23fc5f98071109a 0x131c27d83d30066 0x210c50c800b07fe 0xc600c910d0d62) (w 0x8cc82c81831631 0x3ce40fe87e90b8e 0xc4189890b002a 0x212c40788450812))))) (q (q (q (q (w 0x28645f98071098e 0x44341ff86b11086 0xea018c0090016 0x2a2c462890d1b96) (w 0x21141f882b50b7e 0x2fcc42687ff12b6 0x28641ff8b8907a6 0xe688686b11086)) (q (w 0xb8c1848125000d 0xd4c13d816f16e2 0x416438e400787fe 0x1c01dc90b121a) (w 0xcc35386a30072 0x23fc5f98071108a 0x2c1ff84bd037e 0x443435888431432))) (q (q (w 0x1e00480310032 0x109c31f80bf0a4d 0xffc74a89ad0612 0x1ac442287cf03a2) (w 0x12f4351800b221a 0x240038031037e 0x1bdc3978060800f 0x117412a81650e06)) (q (w 0x8dc53682e72156 0x22bc4868dcb098e 0x210c50c88c511fe 0x21143bc884d0ffe) (w 0x2c1ff84dd0d62 0xc60038019221a 0x1c0c1cd87010e51 0x29b412a81651712)))) (q (q (q (w 0x210c3bc87e91432 0xb9c35884c7108a 0x181446288af046e 0x2c1ff85bf0062) (w 0x3a9a019d10d000e 0xc7461b4039898e 0x5945c4870318f6 0x320401c8a6d07fe)) (q (w 0x213c3bc8a190e1e 0x1abc1cb88451086 0xc40078015121e 0x22bc485823705ce) (w 0x443401988c511fe 0x1c00583ff0032 0x8e40fd40078012 0x8dc6d289fc8017))) (q (q (w 0x3a200cc32105ce 0x26c4b5403180ea 0x21ec33b887300be 0x243c4748a0d19ba) (w 0x2bb4462890d11ae 0x245442189c31096 0x1c0048a4d0d5a 0x31740ee80968067)) (q (w 0x21143bc8235043e 0x213c38788431432 0x1c47440398d62 0x1264d680e4808b) (w 0x7c01880ad0c7d 0x12403c807f12f2 0xd3c3284049812a 0x27404c802f039e)))))) (q (q (q (q (q (w 0x12623b82450092 0x3302025c95501ed 0x102011c6050046 0x16cc0248b8907a6) (w 0x106455889311d6 0x2fc00683910a4d 0x18144aa897b05ba 0x188c6198022801b)) (q (w 0x2f9c526875b001a 0x12446b84c1048a 0x16cc485400d8632 0x12400688ae8093) (w 0x3ec3e380411132 0x21143e786610cce 0x3603288431432 0x2be2020c09d005d))) (q (q (w 0xcac0038065001a 0x243c08683270642 0x2448a88c50066 0x2bb40018faa801b) (w 0x283488686b11096 0x1df2019c009121e 0x21cc39187d1093e 0x28343188db30cee)) (q (w 0x270c4258aed121a 0x243c00486b11086 0x443447488c507e2 0x160400680330012) (w 0x3608c8915000e 0xce382802d0829 0x21a44f880030d59 0x240068fe50093)))) (q (q (q (w 0x1ac01c400d922a 0x1de411a89ef0f9e 0xca01cc6b1108a 0x270c33b887b10e6) (w 0x211442186d10f9e 0xce26086b10892 0x322028cd6703c9 0x7202bc0a9013a)) (q (w 0x411a006c00d0abe 0x3448a401d8982 0x270c63b400d8012 0x245488686b11086) (w 0x3447f405b8012 0x18603d872280bf 0x1b62032cf8f1229 0xc2405680eb1f8a))) (q (q (w 0xcc03a804b016a 0x8c23b824507e2 0x33cc1e988af225a 0x210c50c85bf12da) (w 0x44342d980030d5a 0x16c48a800700ca 0x23140248045121e 0x316448a8cff0047)) (q (w 0x8c00a8915221a 0xfc13a40238012 0x210c50c8c8300e2 0x3e4c0c888988067) (w 0x20fc0be83b8807f 0x320c0488b1d0002 0x21143bc825d0066 0x21343ff8dcb1432))))) (q (q (q (q (w 0x270c67988af048a 0xc64337910d1086 0x1b94370857510f6 0x243401f88431386) (w 0x231403b805f008a 0x138404387e48003 0x448a40338f9e 0x271c01940018012)) (q (w 0xd9c35840338982 0xcc3fc88450b0a 0x1b9412c887b0e96 0x10bc005874c807f) (w 0x1f3c26085210066 0x22c05a80ea8017 0xd440e4802f003e 0x18fc16e82e100ea))) (q (q (w 0x12e071824512f2 0x1e40158de100e9 0x1904083804b013e 0x12c5f780da8097) (w 0x245401180010172 0x20a202dc009118a 0x210c09189c3007e 0xe545fa403f8982)) (q (w 0x137c29085750ce6 0x270c41487ff052a 0x213409189c70f9e 0x17e26088451086) (w 0x19e4679803f11d1 0x1ac442189c30c0a 0xfc02f88be807f 0x1ac4302867911fe)))) (q (q (q (w 0x16c0118001221a 0x2448a8007001a 0x341c1f980808003 0x2e245f985830126) (w 0x3633284df09c2 0x443448680391131 0xc6446283ff0982 0x40228e850dde)) (q (w 0x211475a86b28047 0xf7c3738b2b0fd2 0x488686df000e 0x128a01cc0231e72) (w 0x226448582c7136a 0x5435988431432 0xe400781191656 0x8c000910d07fe))) (q (q (w 0x8e00480010b32 0x8d4447800d112d 0x1f3c3f48a190ffe 0x2114421884d138e) (w 0x44447f40398d62 0x271c50c87ff007f 0x1ac44228843109a 0xf7c4748039221a)) (q (w 0x41ff86df000e 0xe62df8023221a 0x4434358803b1089 0x1c36f803907be) (w 0xa5419940398002 0x137c5c48ab51a0e 0x3c487803b8636 0x21343ff88431432))))))) (q (q (q (q (q (q (w 0x271c1ff88ff0b7e 0x443447486b1108a 0x116a02dc3ff049a 0x327439380658c2e) (w 0x242c332831b023e 0x23fc82c8899121e 0x16c47484c1118a 0x210c426895b0ffe)) (q (w 0x44341ff86b1108a 0x40038039001e 0x1ffc00640398046 0x21344e387cf1432) (w 0x23fc35888451086 0x16fc1e48045118a 0x443400083ff000e 0x1e01c825d0046))) (q (q (w 0x341c14a80431639 0x130426f8bf314ca 0x97448780150636 0x210c50c884b101e) (w 0x21343ff86651216 0x271c47f8c55193a 0x361ff86b1108a 0x3ce4855800b0e39)) (q (w 0x1994006800f121a 0x210c01c88ff1216 0x114260884d0ffe 0x443400386b1108a) (w 0x231400083ff0046 0x131c6df40018012 0x270c0d68c76800f 0xa6c00086b11086)))) (q (q (q (w 0x3004162400b922a 0x1bf4613842d0c2a 0x31ac03585af1c8a 0x1f3c60b845d003a) (w 0x8dc4e387790f22 0x8e5fb8000801b 0xe642189c31871 0x23a2012c06f0049)) (q (w 0x210c50c8899007a 0x8e01180030d5a 0xf64868b990d69 0x243c01182a50006) (w 0x3e43a580328047 0x210c4e18845168a 0x418280628087 0x27c059801e808b))) (q (q (w 0x42d986d301da 0x10c474405b92aa 0x42021c2b50626 0x11402d890b0cc2) (w 0xc0118f450086 0x4648781971132 0x44457804d0b29 0x255408040119132)) (q (w 0x35a402780ad018e 0xcf43cf824516d2 0x2fca011c001060a 0x210c3cd8a19022e) (w 0x1ab433486671e52 0xd9415a802315f6 0x44001825d0002 0x2a4a005c00b1eb6))))) (q (q (q (q (w 0x2e005890d0092 0x46000833d1ad1 0x2e48a800b121d 0x2cac474803f0fd1) (w 0x436f83df1c4e 0x286442687ff138e 0x5435788451086 0x2011c00b009a)) (q (w 0x3b04017403f9d92 0xffc2d985350176 0x10e00086ed1ba2 0x1edc07a80f119f5) (w 0x35bc3f4807d0df6 0x87c0da8b8917e6 0xa6c44c890d18ba 0x416442288431432))) (q (q (w 0xc48788ff098e 0xea022c29b0836 0x79c474890f098e 0x10c022862d11fe) (w 0x21344e38a190ffe 0x16fc20d88451086 0x2c14d800107fe 0x45fb80228077)) (q (w 0x2cac00340438076 0x41ff8023023a 0x10c79c800b0006 0x7fc005803f0076) (w 0x24003c00b0002 0x282c06f8a488017 0x8e00080dd0c9a 0xee000830501c1)))) (q (q (q (w 0xcc0b8874b01e5 0x274442288430aea 0xce3588c9f0246 0xfe0008ec91229) (w 0x2c007804b1eb5 0x22ac14d80328087 0xce0008365006e 0x10c1b58915105a)) (q (w 0x40058a59001e 0x7fc7ad40438012 0x8ac0ea40458002 0x9ec424838b02de) (w 0xec1538da916ce 0xcf43cf82450022 0x2c0218045060a 0x10bc4a440118002))) (q (q (w 0x1484091821f006a 0x130420181710fca 0x15d437288450f9e 0x210c4e186e10cde) (w 0x41b288e90d62 0x17c4764035809a 0x1ac40038679006a 0xad41828ba9009a)) (q (w 0x1c00880010066 0x2502019c91511fe 0x15201aceb51e72 0x1fa44ad88f10306) (w 0x177435988451086 0xd340e5848b0d42 0x374437686ef0632 0x389c0078b2b006a)))))) (q (q (q (q (q (w 0x13400084c70066 0x1a008c0070022 0x452c80110046 0x271c26f4011800e) (w 0x4400440338982 0x1e52c80068023 0x1e0403585ad0339 0x1f5c3ef87ad2156)) (q (w 0x36c41da84e3002e 0x2e245f983d300e6 0x53c630800d0fc6 0x130402e8237006a) (w 0xa6c00988e9115e 0x243443f80110abe 0x22bc122803a802f 0x235c54f8845001a))) (q (q (w 0xa9c26088410802 0x243444c88e90536 0x44000801702a6 0x40a9810e801b) (w 0xd6570887e802f 0x1bfa00bc513002d 0x1c6c38b818900c2 0xeec4ff8e3f1636)) (q (w 0x270c4ad801d18d6 0x210c4e387790066 0x16b419886b3108a 0x318446b8dd90b5e) (w 0x441988035002e 0x5c2af88ae802f 0x44486905911d2 0x36006825d009a)))) (q (q (q (w 0x8c006803f0021 0x400881ad0012 0x2400080070016 0x6aa003c9130003) (w 0x210c50c89c31c22 0x2e4c083400b8d62 0x367c457400d815a 0x330a008d059046e)) (q (w 0x1b1c17e86050ae2 0x215c18a86cb01a2 0x19e448986b1108a 0x2414d88e90002) (w 0x14410c800a802f 0x271c42184bf0cee 0x1ac44258aed108a 0x215c5c68d1f0006))) (q (q (w 0xfc42c086b1108a 0x2454000890f1226 0x1b82001c0170536 0x270c25f8e1101f6) (w 0x349c37e88431432 0x37ec42288571a3e 0x293446b88b1121e 0xc0008913002e)) (q (w 0x2312001cec9122a 0x23a400180010036 0x48c2ba896a8007 0x2e42189c313d2) (w 0x16cc00580d70809 0xc5468f8d2701a2 0x243c358884510ae 0xa6c000891311fe))))) (q (q (q (q (w 0xe47480170006 0x192005c4811085 0xffc005401b8982 0x349c128871b0036) (w 0x271c42b8cb10d96 0x1ab40f188b1108a 0x54489890f1216 0x23a400080170006)) (q (w 0x17dc34740038012 0x3fbc5ae40178966 0x10047cd801300a6 0x3a4a009c5f70a0a) (w 0x17dc00984b30be6 0x7626383d48037 0x211442b87cf0c0a 0x448980270d5e))) (q (q (w 0x48c41488428047 0xce26388ff0d62 0xf4441280211051 0x18f45c6881d10aa) (w 0x22ba010c4c71986 0x5f411680191abe 0x6634988c503b2 0x842288d3514c1)) (q (w 0x12cc4628f830032 0x318426380330036 0x9c30280230bba 0x244c2df80030c5a) (w 0x132a00cc001121e 0x245400c801b8002 0x8601680c28033 0x8e31680fd004d)))) (q (q (q (w 0x31841a388af1592 0x4489808f0026 0x38444f5896a8027 0x6a016ca191386) (w 0x4c01b88af0046 0xc00c8913121e 0x10401840138002 0x3b40828d5f0142)) (q (w 0x1a44103822c8037 0xa2011c62502d6 0x8c2fb8e6f215e 0x9c2d986250c46) (w 0x31847e140238c5a 0x18b404780170036 0x8c0008913004e 0x3e0c5d080011226))) (q (q (w 0x640018913121e 0x4122009c0010026 0x10dc807401781da 0xbc44c8e47000a) (w 0x864391810b168a 0x1c5c37e87d3093e 0x19e431686391abe 0x160401c8ac90b66)) (q (w 0x212c57681b107e2 0x347c5c688431386 0x22bc357884510ae 0x211442b80071fae) (w 0x19e402380590d5e 0x18e456440058026 0x131c2ba802c8033 0x347c5c688431386))))))))) (q (q (q (q (w 0x64357884510ae 0x19e40028a4d000e 0x845c440058026 0x210c3e78a19098e) (w 0x19c35889d1108a 0x4c2df800511fe 0x211442b80d0800b 0x2b2200dc0470d5e)) (q (w 0x22bc02b80170c5a 0x6c023867900b2 0x140378013011e 0xf200dc0070006) (w 0x5a010c013008e 0x8c200bc96b0216 0xc6406382dd05ca 0x944ba86e51812))) (q (q (w 0x8e35788431386 0x1b1c3168639002d 0x8c46b849d0432 0x23fc4578b8d13d2) (w 0x270c68f801b0042 0x212c421885715da 0x11c02c86af108a 0x1400986790006)) (q (w 0x244a002c915000e 0x232003c001028e 0x211472387cf084e 0x244c02386af1592) (w 0x3c48785b307fe 0x160008005000e 0x1e06286430055 0x7c03f80b7019d)))) (q (q (q (w 0x2db416e81c912ea 0x74003800d1d8e 0x1b946048319037e 0x1f3c65389c3115e) (w 0x210c7a4866b10ae 0xc3588b9b108a 0x245433c80051216 0x244c04180011226)) (q (w 0x454a40038002 0xffc263876b10b6 0x9c0028f390022 0x44898003001e) (w 0x243c005893c8007 0x1e002890b0006 0x226482c87e11281 0x2e3438d884312b6))) (q (w 0x215c68f80150032 0x243c49e8845098e 0x244c002890b0006 0x367c000800707fe) (w 0x24f44228ca7115e 0x144858003121e 0x2400080071226 0x90536)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h44 h46 h47 h50 h58 h59 h61 h64 h84 h90 h107 h114 h119 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R (R (R Z4041 u50 50) u84 84) u114 114)
  have u26 := (R (R (R Z4056 u50 50) u90 90) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have good : Claims4 f s2266840 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1129 7),(R Z1824 u44 44),(R (R Z2697 u84 84) u114 114)⟩,⟨⟨(R Z495 u3 3),Z4026,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u26 (R u20 Z1377 20) 26),(R u71 Z1988 71),(R Z2883 u64 64)⟩,⟨⟨(R u70 Z674 70),Z4141,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1509,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3325⟩,⟨(R (R (R (R Z897 u66 66) u84 84) u90 90) u114 114),Z1625,Z2435,Z3570⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3816,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u20 Z1181 20),Z1849,Z2745⟩,⟨⟨Z554,Z4074,Z554,Z554⟩,(R u20 Z1393 20),(R Z2034 u8 8),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z723 71),Z4158,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1538,(R (R (R Z2297 u46 46) u47 47) u61 61),Z3380⟩,⟨(R (R Z947 u67 67) u84 84),(R u65 Z1670 65),(R Z2486 u128 128),Z3614⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3854,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1232 57),Z1890,Z2781⟩,⟨⟨Z587,Z4093,Z587,Z587⟩,(R Z1451 u61 61),(R u57 Z2070 57),(R (R Z3103 u123 123) u128 128)⟩,⟨(R Z763 u8 8),Z1563,(R Z2327 u125 125),Z3432⟩,⟨Z1032,Z1720,Z2606,Z3656⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3879,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1330,(R u70 Z1941 70),Z2811⟩,⟨⟨(R Z627 u69 69),Z4111,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1479 u125 125),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R u1 Z795 1),Z1585,Z2372,Z3512⟩,⟨(R u6 Z1076 6),(R Z1769 u3 3),Z2653,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1142 71),Z1830,Z2703⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4030,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1381,(R u71 Z1999 71),Z2898⟩,⟨⟨Z682,Z4145,Z682,Z682⟩,Z1517,Z2262,Z3333⟩,⟨(R u20 Z903 20),(R Z1636 u128 128),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3577⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3824,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1198,Z1857,(R Z2751 u125 125)⟩,⟨⟨Z563,Z4078,Z563,Z563⟩,Z1408,Z2043,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4162,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1543,Z2303,Z3386⟩,⟨(R u20 Z954 20),(R u65 Z1679 65),(R u57 Z2502 57),Z3618⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3861,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1258 121),(R Z1901 u69 69),Z2788⟩,⟨⟨Z599,Z4097,Z599,Z599⟩,Z1456,(R u57 (R u43 Z2078 43) 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z772,Z1567,Z2358,Z3441⟩,⟨Z1039,(R Z1741 u66 66),(R Z2618 u59 59),Z3666⟩⟩,⟨⟨⟨Z460,Z3883,Z460,Z460⟩,(R Z1344 u59 59),(R u70 Z1949 70),Z2815⟩,⟨⟨(R u6 Z635 6),(R (R Z4116 u50 50) u114 114),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1485,Z2158,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨(R u65 Z821 65),Z1595,Z2381,Z3522⟩,⟨(R u70 Z1091 70),(R (R Z1794 u67 67) u107 107),(R u20 Z2657 20),Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3791,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1153 71),Z1837,Z2712⟩,⟨⟨Z527,Z4065,Z527,Z527⟩,Z1385,Z2016,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u7 Z694 7),(R (R Z4150 u50 50) u114 114),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1529 u90 90),Z2266,Z3341⟩,⟨Z913,Z1640,Z2470,Z3591⟩⟩,⟨⟨⟨Z368,Z3829,Z368,Z368⟩,(R (R Z1214 u72 72) u84 84),(R Z1874 u5 5),Z2756⟩,⟨⟨Z570,Z4084,Z570,Z570⟩,(R (R Z1423 u84 84) u90 90),Z2051,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z745,Z4166,Z745,Z745⟩,Z1547,Z2309,Z3413⟩,⟨(R u20 Z977 20),(R u65 Z1685 65),(R Z2511 u50 50),Z3635⟩⟩,⟨⟨⟨Z421,Z3866,Z421,Z421⟩,(R u26 Z1275 26),(R u6 Z1915 6),(R Z2801 u114 114)⟩,⟨⟨Z610,Z4101,Z610,Z610⟩,Z1462,(R u121 Z2096 121),Z3204⟩,⟨Z781,Z1572,Z2362,Z3462⟩,⟨Z1048,(R (R Z1745 u66 66) u114 114),Z2630,Z3689⟩⟩,⟨⟨⟨Z474,Z4017,Z474,Z474⟩,Z1365,Z1958,Z2821⟩,⟨⟨(R u6 Z647 6),Z4120,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1490,(R Z2166 u122 122),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u65 Z832 65),(R Z1613 u64 64),Z2416,Z3545⟩,⟨(R u70 Z1100 70),Z1799,(R u20 Z2667 20),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3803,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u20 Z1170 20),Z1842,(R Z2722 u61 61)⟩,⟨⟨Z538,(R (R Z4070 u50 50) u114 114),Z538,Z538⟩,(R u26 (R u20 Z1389 20) 26),Z2023,(R Z2911 u128 128)⟩,⟨⟨(R Z709 u47 47),Z4154,(R Z709 u47 47),(R Z709 u47 47)⟩,Z1534,(R Z2270 u107 107),Z3373⟩,⟨Z937,(R u1 Z1653 1),(R Z2482 u128 128),Z3609⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3837,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 (R u26 Z1225 26) 57),Z1883,Z2767⟩,⟨⟨Z577,Z4088,Z577,Z577⟩,Z1434,(R Z2061 u72 72),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨Z755,Z1553,Z2320,Z3424⟩,⟨Z1019,Z1698,(R u121 Z2531 121),Z3645⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3875,(R u26 Z433 26),(R u26 Z433 26)⟩,(R (R u26 Z1294 26) u58 58),(R Z1926 u46 46),Z2807⟩,⟨⟨Z618,Z4107,Z618,Z618⟩,Z1471,(R u121 Z2109 121),(R (R Z3208 u125 125) u128 128)⟩,⟨(R Z789 u72 72),Z1578,Z2367,Z3501⟩,⟨Z1057,Z1752,(R (R Z2645 u119 119) u123 123),Z3708⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4021,(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1373 u123 123),(R u7 Z1971 7),Z2859⟩,⟨⟨(R u70 Z667 70),Z4134,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u26 Z1494 26),(R u43 Z2185 43),Z3318⟩,⟨Z840,Z1618,(R Z2429 u107 107),Z3564⟩,⟨Z1110,Z1805,Z2681,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3764,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1130 7),(R Z1825 u44 44),(R (R Z2699 u84 84) u114 114)⟩,⟨⟨Z503,Z4027,Z503,Z503⟩,(R u26 Z1378 26),(R u71 Z1991 71),(R Z2884 u64 64)⟩,⟨⟨(R u70 Z676 70),Z4142,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1510,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3327⟩,⟨Z898,Z1630,(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),Z3572⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3817,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1187 u8 8),Z1850,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z556,Z4075,Z556,Z556⟩,Z1394,(R Z2035 u8 8),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z726 71),Z4159,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1539,(R (R (R Z2299 u46 46) u47 47) u61 61),Z3382⟩,⟨(R (R Z948 u67 67) u84 84),(R u65 Z1673 65),(R Z2487 u128 128),Z3615⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3858,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1234 57),Z1892,Z2782⟩,⟨⟨Z590,Z4094,Z590,Z590⟩,(R Z1453 u61 61),(R u57 Z2072 57),(R (R Z3104 u122 122) u128 128)⟩,⟨Z766,Z1564,(R Z2328 u125 125),Z3434⟩,⟨Z1034,Z1721,Z2607,Z3658⟩⟩,⟨⟨⟨Z448,Z3880,Z448,Z448⟩,Z1334,(R u70 Z1944 70),Z2812⟩,⟨⟨(R Z628 u69 69),Z4112,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1480 u125 125),(R (R Z2141 u44 44) u58 58),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z798 1),Z1586,Z2374,Z3517⟩,⟨(R u6 Z1077 6),Z1775,(R u20 Z2654 20),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1144 71),Z1832,Z2704⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4031,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1382,(R u71 Z2002 71),Z2901⟩,⟨⟨Z686,(R (R Z4147 u50 50) u114 114),Z686,Z686⟩,Z1522,Z2263,Z3335⟩,⟨(R u20 Z905 20),(R Z1637 u128 128),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3578⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3826,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1204,Z1860,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z564,Z4079,Z564,Z564⟩,Z1411,Z2045,Z3052⟩,⟨⟨(R u71 Z732 71),Z4163,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1544,Z2304,Z3388⟩,⟨(R u20 Z964 20),(R u65 Z1681 65),(R u57 Z2503 57),Z3619⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3862,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1260 121),Z1905,Z2793⟩,⟨⟨(R Z601 u5 5),Z4098,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1457,(R u57 (R u43 Z2080 43) 57),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z775,Z1569,Z2359,Z3443⟩,⟨Z1041,(R (R Z1742 u66 66) u114 114),(R Z2619 u59 59),Z3670⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3884,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R Z1345 u59 59),(R u70 Z1950 70),Z2817⟩,⟨⟨(R u6 Z638 6),Z4117,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1486 26),Z2161,(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨(R u65 Z826 65),Z1608,Z2410,Z3530⟩,⟨(R u70 Z1093 70),(R (R Z1796 u67 67) u107 107),Z2664,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3792,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R Z1158 u119 119),Z1838,Z2713⟩,⟨⟨Z528,Z4066,Z528,Z528⟩,(R u26 (R u20 Z1386 20) 26),Z2017,(R Z2908 u119 119)⟩,⟨⟨(R u7 Z697 7),(R (R Z4151 u50 50) u114 114),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1530 u90 90),Z2267,Z3351⟩,⟨Z916,(R u1 Z1644 1),Z2472,Z3593⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3830,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1216,(R Z1875 u5 5),Z2757⟩,⟨⟨Z574,Z4085,Z574,Z574⟩,(R (R Z1427 u84 84) u90 90),Z2054,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z746,Z4167,Z746,Z746⟩,Z1549,Z2311,Z3415⟩,⟨Z1004,Z1687,(R u121 Z2525 121),Z3641⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3868,(R u26 Z424 26),(R u26 Z424 26)⟩,(R (R u26 Z1291 26) u58 58),(R u6 Z1918 6),(R Z2802 u114 114)⟩,⟨⟨Z612,Z4102,Z612,Z612⟩,Z1465,(R u121 Z2098 121),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z784,Z1573,Z2363,Z3469⟩,⟨(R Z1051 u69 69),Z1746,(R (R Z2641 u119 119) u123 123),Z3690⟩⟩,⟨⟨⟨(R u43 Z478 43),Z4018,(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1370 u123 123),(R u7 Z1962 7),Z2823⟩,⟨⟨(R u6 Z650 6),Z4121,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1491,(R Z2167 u122 122),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨(R u65 Z834 65),Z1614,Z2418,Z3546⟩,⟨(R u70 Z1102 70),Z1800,(R Z2668 u50 50),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3806,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u20 Z1174 20),Z1846,Z2732⟩,⟨⟨(R Z550 u44 44),Z4071,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u26 (R u20 Z1390 20) 26),Z2025,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z714 71),Z4155,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1535,(R Z2271 u107 107),Z3375⟩,⟨Z939,(R u1 Z1656 1),Z2483,Z3610⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3839,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 (R u26 Z1226 26) 57),Z1884,Z2768⟩,⟨⟨Z578,Z4089,Z578,Z578⟩,Z1440,(R Z2063 u72 72),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨Z758,Z1555,(R Z2323 u125 125),Z3425⟩,⟨Z1022,Z1704,(R u121 Z2532 121),Z3651⟩⟩,⟨⟨⟨Z434,Z3876,Z434,Z434⟩,(R (R u26 Z1295 26) u58 58),(R u70 Z1935 70),Z2808⟩,⟨⟨Z619,Z4108,Z619,Z619⟩,(R Z1476 u125 125),(R Z2112 u107 107),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z790 u72 72),Z1579,Z2368,Z3505⟩,⟨(R u6 Z1063 6),(R u43 Z1754 43),(R (R Z2646 u119 119) u123 123),Z3710⟩⟩,⟨⟨⟨Z486,Z4023,Z486,Z486⟩,(R Z1374 u123 123),(R u7 Z1974 7),Z2862⟩,⟨⟨(R u70 Z668 70),Z4135,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1497,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3319⟩,⟨(R u26 (R u20 Z847 20) 26),Z1619,(R Z2430 u107 107),Z3566⟩,⟨(R u7 Z1116 7),Z1806,Z2690,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3767,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1132,Z1827,Z2700⟩,⟨⟨Z506,Z4028,Z506,Z506⟩,(R u26 Z1379 26),(R u71 Z1993 71),(R Z2885 u64 64)⟩,⟨⟨(R u70 Z677 70),Z4143,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1511,Z2260,Z3328⟩,⟨(R u20 Z900 20),Z1634,(R (R (R (R Z2458 u44 44) u46 46) u47 47) u64 64),Z3574⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3818,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1191,Z1851,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z557,Z4076,Z557,Z557⟩,(R u20 Z1395 20),Z2039,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z727 71),Z4160,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1540,(R (R (R Z2300 u46 46) u47 47) u61 61),Z3384⟩,⟨(R (R Z949 u67 67) u84 84),(R u65 Z1675 65),Z2488,Z3616⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3859,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1255 121),Z1895,Z2783⟩,⟨⟨Z593,(R (R Z4095 u50 50) u114 114),Z593,Z593⟩,(R Z1454 u61 61),(R u57 Z2074 57),Z3158⟩,⟨Z768,Z1565,Z2356,Z3437⟩,⟨Z1035,Z1724,(R Z2615 u59 59),Z3661⟩⟩,⟨⟨⟨Z451,Z3881,Z451,Z451⟩,Z1336,(R u70 Z1946 70),Z2813⟩,⟨⟨(R Z631 u69 69),Z4114,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1481,(R (R Z2142 u46 46) u58 58),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R u1 Z802 1),Z1587,Z2377,Z3519⟩,⟨Z1079,Z1778,Z2655,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3787,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1148 71),Z1833,Z2707⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4063,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u20 Z1383 20),(R Z2005 u119 119),Z2904⟩,⟨⟨(R u7 Z688 7),(R (R Z4148 u50 50) u114 114),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1523,Z2264,Z3337⟩,⟨(R u20 Z907 20),(R Z1638 u128 128),Z2466,Z3579⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3827,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1210 u72 72) u84 84),Z1866,Z2753⟩,⟨⟨Z565,Z4082,Z565,Z565⟩,Z1420,Z2048,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z735,Z4164,Z735,Z735⟩,Z1545,Z2306,Z3390⟩,⟨(R u20 Z975 20),(R u65 Z1682 65),(R u57 Z2505 57),Z3620⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3863,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1261 121),(R u6 Z1909 6),Z2794⟩,⟨⟨(R Z602 u5 5),Z4099,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1459,(R u57 Z2081 57),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨Z777,Z1570,Z2360,Z3445⟩,⟨Z1043,(R (R Z1743 u66 66) u114 114),(R Z2620 u59 59),Z3671⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3885,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R Z1346 u59 59),(R u70 Z1951 70),Z2819⟩,⟨⟨(R u6 Z641 6),Z4118,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u26 Z1487 26),(R Z2164 u122 122),(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128)⟩,⟨(R u65 Z828 65),(R Z1609 u64 64),Z2411,Z3534⟩,⟨(R u70 Z1097 70),(R (R Z1797 u67 67) u107 107),(R u20 Z2665 20),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3799,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,Z1163,Z1839,Z2719⟩,⟨⟨Z529,Z4068,Z529,Z529⟩,(R u26 Z1387 26),Z2019,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u7 Z700 7),(R (R Z4152 u50 50) u114 114),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1532 u90 90),Z2268,Z3353⟩,⟨(R Z924 u3 3),(R u1 Z1647 1),Z2474,Z3596⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3833,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 (R u26 Z1220 26) 57),Z1880,Z2761⟩,⟨⟨Z575,Z4086,Z575,Z575⟩,Z1428,(R Z2059 u72 72),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨Z749,Z1550,Z2315,Z3417⟩,⟨Z1013,Z1693,(R u121 Z2528 121),Z3642⟩⟩,⟨⟨⟨Z425,Z3873,Z425,Z425⟩,(R (R u26 Z1292 26) u58 58),(R u6 Z1921 6),(R Z2804 u114 114)⟩,⟨⟨Z613,Z4104,Z613,Z613⟩,Z1466,(R u121 Z2100 121),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R Z786 u72 72),Z1575,Z2365,Z3470⟩,⟨(R Z1053 u69 69),(R u43 Z1748 43),(R (R Z2642 u119 119) u123 123),Z3696⟩⟩,⟨⟨⟨Z480,Z4019,Z480,Z480⟩,(R Z1371 u123 123),(R u7 Z1965 7),Z2824⟩,⟨⟨(R u70 Z661 70),Z4122,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u26 Z1492 26),(R Z2168 u122 122),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨(R u65 Z835 65),Z1615,Z2422,Z3550⟩,⟨(R u70 Z1103 70),Z1802,Z2678,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3810,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u20 Z1176 20),Z1847,Z2733⟩,⟨⟨(R Z551 u44 44),Z4072,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u26 Z1391 26),Z2028,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z720 71),Z4156,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1536,(R Z2274 u107 107),Z3376⟩,⟨Z942,(R u1 Z1658 1),(R Z2484 u128 128),Z3611⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3840,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1229 57),Z1886,(R Z2776 u50 50)⟩,⟨⟨Z579,Z4090,Z579,Z579⟩,Z1442,Z2064,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R Z760 u8 8),Z1561,(R Z2325 u125 125),Z3427⟩,⟨(R Z1027 u5 5),(R (R Z1716 u2 2) u50 50),(R Z2537 u114 114),Z3652⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3877,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1322,(R u70 Z1938 70),Z2809⟩,⟨⟨Z622,Z4109,Z622,Z622⟩,(R Z1477 u125 125),Z2117,(R (R Z3210 u122 122) u128 128)⟩,⟨(R Z791 u72 72),Z1581,Z2369,Z3509⟩,⟨(R u6 Z1069 6),(R u43 Z1760 43),Z2647,Z3713⟩⟩,⟨⟨⟨(R u43 Z490 43),Z4024,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1375,(R u7 Z1977 7),(R Z2880 u64 64)⟩,⟨⟨(R u70 Z670 70),Z4136,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u26 Z1499 26),(R (R (R u43 Z2192 43) u44 44) u47 47),Z3320⟩,⟨(R u26 (R u20 Z856 20) 26),Z1621,(R Z2431 u107 107),Z3568⟩,⟨(R u7 Z1118 7),(R Z1820 u44 44),(R (R Z2695 u84 84) u114 114),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3773,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1139 71),Z1828,Z2701⟩,⟨⟨Z512,Z4029,Z512,Z512⟩,(R u20 Z1380 20),(R u71 Z1997 71),Z2897⟩,⟨⟨(R u70 Z679 70),Z4144,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1516,Z2261,Z3331⟩,⟨(R u20 Z902 20),(R Z1635 u128 128),(R (R (R Z2459 u46 46) u47 47) u64 64),Z3575⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3823,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1193,Z1852,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z560,Z4077,Z560,Z560⟩,Z1407,Z2042,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z729 71),Z4161,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1541,(R (R Z2302 u47 47) u61 61),Z3385⟩,⟨(R u20 Z952 20),(R u65 Z1676 65),(R u57 Z2499 57),Z3617⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3860,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1257 121),(R Z1900 u69 69),Z2787⟩,⟨⟨Z596,Z4096,Z596,Z596⟩,Z1455,(R u57 (R u43 Z2076 43) 57),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z771,Z1566,Z2357,Z3439⟩,⟨Z1037,Z1730,(R Z2616 u59 59),Z3663⟩⟩,⟨⟨⟨Z454,Z3882,Z454,Z454⟩,Z1339,(R u70 Z1947 70),Z2814⟩,⟨⟨Z633,Z4115,Z633,Z633⟩,(R u26 Z1482 26),Z2154,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨(R u1 Z808 1),Z1593,Z2379,Z3521⟩,⟨(R u70 Z1086 70),Z1784,(R u20 Z2656 20),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z3789,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u71 Z1150 71),Z1836,Z2710⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4064,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u20 Z1384 20),Z2011,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u7 Z691 7),(R (R Z4149 u50 50) u114 114),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1528 u90 90),Z2265,Z3339⟩,⟨Z911,(R Z1639 u128 128),Z2468,Z3589⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3828,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1212 u72 72) u84 84),Z1869,Z2755⟩,⟨⟨Z569,(R (R Z4083 u50 50) u114 114),Z569,Z569⟩,(R (R Z1422 u84 84) u90 90),Z2049,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z739,Z4165,Z739,Z739⟩,Z1546,Z2307,Z3412⟩,⟨(R u20 Z976 20),(R u65 Z1684 65),(R u57 Z2506 57),Z3632⟩⟩,⟨⟨⟨Z417,Z3864,Z417,Z417⟩,(R Z1263 u90 90),(R u6 Z1912 6),(R Z2800 u114 114)⟩,⟨⟨Z609,Z4100,Z609,Z609⟩,Z1460,(R u57 Z2083 57),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨Z778,Z1571,Z2361,Z3446⟩,⟨Z1045,(R (R Z1744 u66 66) u114 114),Z2624,Z3688⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z3886,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,Z1353,Z1952,Z2820⟩,⟨⟨(R u6 Z644 6),Z4119,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u26 Z1488 26),Z2165,(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128)⟩,⟨(R u65 Z830 65),(R Z1610 u64 64),Z2412,Z3543⟩,⟨(R u70 Z1099 70),(R (R Z1798 u67 67) u107 107),(R u20 Z2666 20),Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3801,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u20 Z1168 20),Z1841,(R Z2721 u61 61)⟩,⟨⟨Z532,Z4069,Z532,Z532⟩,(R u26 Z1388 26),Z2022,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u7 Z703 7),Z4153,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1533 u90 90),Z2269,Z3372⟩,⟨Z935,(R u1 Z1650 1),Z2479,Z3606⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3835,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 (R u26 Z1223 26) 57),Z1881,Z2762⟩,⟨⟨Z576,Z4087,Z576,Z576⟩,Z1431,(R Z2060 u72 72),Z3098⟩,⟨Z752,Z1552,Z2317,Z3422⟩,⟨Z1015,Z1695,(R u121 Z2529 121),Z3644⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3874,(R u26 Z431 26),(R u26 Z431 26)⟩,(R (R u26 Z1293 26) u58 58),(R u6 Z1924 6),(R Z2805 u114 114)⟩,⟨⟨Z616,(R (R Z4106 u50 50) u114 114),Z616,Z616⟩,Z1468,(R u121 Z2107 121),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R Z787 u72 72),Z1576,Z2366,Z3472⟩,⟨(R Z1054 u69 69),(R u43 Z1751 43),(R Z2644 u123 123),Z3707⟩⟩,⟨⟨⟨(R u43 Z481 43),Z4020,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1372 u123 123),(R u7 Z1968 7),Z2829⟩,⟨⟨(R u70 Z664 70),(R (R Z4133 u50 50) u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1493 26),(R Z2169 u122 122),Z3317⟩,⟨(R u65 Z837 65),Z1616,Z2424,Z3563⟩,⟨Z1105,Z1803,Z2679,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3811,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1178,Z1848,Z2736⟩,⟨⟨(R Z552 u44 44),Z4073,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u20 Z1392 20),(R Z2033 u8 8),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z721 71),Z4157,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1537,Z2276,Z3378⟩,⟨(R (R Z945 u67 67) u84 84),(R u1 Z1659 1),(R Z2485 u128 128),Z3613⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3841,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1231 57),Z1889,(R Z2778 u50 50)⟩,⟨⟨Z580,Z4091,Z580,Z580⟩,(R Z1450 u61 61),(R u57 (R u43 Z2067 43) 57),(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z761 u8 8),Z1562,(R Z2326 u125 125),Z3430⟩,⟨Z1031,(R (R Z1718 u2 2) u50 50),Z2594,Z3653⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3878,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1328,(R u70 Z1940 70),Z2810⟩,⟨⟨Z625,Z4110,Z625,Z625⟩,(R Z1478 u125 125),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3211⟩,⟨Z792,Z1584,Z2371,Z3510⟩,⟨(R u6 Z1073 6),(R u43 Z1763 43),Z2652,Z3715⟩⟩,⟨⟨⟨(R u43 Z493 43),(R (R Z4025 u50 50) u114 114),(R u43 Z493 43),(R u43 Z493 43)⟩,(R u26 Z1376 26),(R Z1979 u47 47),(R Z2881 u64 64)⟩,⟨⟨(R u70 Z673 70),(R (R Z4140 u50 50) u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u26 Z1500 26),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3321⟩,⟨(R (R (R (R Z895 u66 66) u84 84) u90 90) u114 114),Z1624,(R Z2433 u107 107),Z3569⟩,⟨(R u7 Z1127 7),(R Z1823 u44 44),(R (R Z2696 u84 84) u114 114),Z3762⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
