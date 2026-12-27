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
private def s2304538 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126458065109076) (lf 286739) (lf 286739)) (lf 132504104607917) (lf 15906513101) (lf 132506990739664)) (node (lf 13745439023113) (lf 34638576115739) (lf 990910679573217428) (lf 3227913)) (node (lf 14966579355) (lf 106115691372703) (lf 140202833862815) (lf 3375437)) (node (lf 15637881009) (lf 5302181955) (lf 136905372803273) (lf 3506559))) (node (node (node (lf 148439304618014) (lf 128657893703776) (lf 148439304618014) (lf 148439304618014)) (lf 12550824083) (lf 14966972615) (lf 206716307046456)) (node (lf 7969822190145161560200) (lf 846779546229620890) (lf 136904298930377) (lf 3162391)) (node (lf 1008894837821505688) (lf 35738356260921) (lf 123709890961617) (lf 3375457)) (node (lf 129204361715875) (lf 12101532530700077023240) (lf 129758144512170) (lf 102266795671606))) (node (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 105015777091751) (lf 123709085556937) (lf 208915598770236)) (node (lf 837756402579759250) (lf 139101174472891) (lf 122610245066907) (lf 3211559)) (node (lf 15235080355) (lf 869298094524989600) (lf 15772475619) (lf 3309935)) (node (lf 15906218155) (lf 8560262138234951729288) (lf 139104127639757) (lf 123157785346106))) (node (node (lf 85772108734610) (lf 8120705081) (lf 6107586627) (lf 17114579134)) (node (lf 14832345237) (lf 35738356211743) (lf 123709890928845) (lf 3277119)) (node (lf 12282355879) (lf 1613893) (lf 127558852821190) (lf 3506553)) (node (lf 12819243183) (lf 129207314768067) (lf 69826572574767) (lf 136352327729216)))) (node (node (node (node (lf 1597587) (lf 138552693194836) (lf 1597587) (lf 1597587)) (lf 450611) (lf 8707854109071898132676) (lf 132506722107568)) (node (lf 10330428900450345598984) (lf 105016045559979) (lf 5570617367) (lf 3260685)) (node (lf 8191210140627843104918) (lf 105015911309487) (lf 1008928926708908190) (lf 3391829)) (node (lf 1044936279761125512) (lf 113812943986883) (lf 1117024664621465800) (lf 105563317338136))) (node (node (node (lf 13825851550) (lf 139653010145376) (lf 13825851550) (lf 13825851550)) (lf 4094058517) (lf 62128917192783) (lf 136904835801273)) (node (lf 50031738707987) (lf 68723839311931) (lf 1008925627771322520) (lf 3375385)) (node (lf 1335331) (lf 35738222010401) (lf 8302034753247350751392) (lf 3490145)) (node (lf 1053937981860438178) (lf 110514274869385) (lf 1941613) (lf 119858981978166))) (node (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 855785096552530070) (lf 1008921229322191048) (lf 139104060407996)) (node (lf 1946378261) (lf 139101174472861) (lf 999920078253801626) (lf 3424565)) (node (lf 1351717) (lf 5033746499) (lf 15772442787) (lf 3359091)) (node (lf 12684992677) (lf 58829979623499) (lf 1135039063399416012) (lf 131953878499386))) (node (node (lf 3691175955) (lf 106115288719513) (lf 14698569923) (lf 3195139)) (node (lf 2214846491) (lf 34638576148511) (lf 139103322218653) (lf 3440961)) (node (lf 127005338427555) (lf 117111478853827) (lf 127008761233574) (lf 3375485)) (node (lf 855780697969082534) (lf 5167996997) (lf 69826438324271) (lf 119860189937736)))) (node (node (node (node (lf 13490135177) (lf 126458467762266) (lf 13490135177) (lf 13490135177)) (lf 3959873587) (lf 5302214727) (lf 679987)) (node (lf 119309428007063) (lf 103916399583387) (lf 22951804950) (lf 3211535)) (node (lf 53330676293661) (lf 140200551866527) (lf 23623114832) (lf 3408215)) (node (lf 32438747488291) (lf 113263121064130) (lf 59930565173323) (lf 123155503644696))) (node (node (node (lf 3422724115) (lf 2031736) (lf 3422724115) (lf 3422724115)) (lf 1387141674337337364) (lf 62128917192777) (lf 136904768684216)) (node (lf 120407194837147) (lf 4362575917) (lf 1558295504352788506) (lf 3195163)) (node (lf 2886000675) (lf 106115557171377) (lf 1013430876934635680) (lf 3359079)) (node (lf 7315234859) (lf 119310502125705) (lf 68726792478797) (lf 128655075131446))) (node (node (node (lf 1946361877) (lf 139654620758136) (lf 1946361877) (lf 1946361877)) (lf 1515577) (lf 1728595) (lf 210015244632126)) (node (lf 10805813403) (lf 1135011022429847708) (lf 123709890977997) (lf 3408183)) (node (lf 1368103) (lf 13624713411) (lf 61029942616135) (lf 3506547)) (node (lf 1433647) (lf 120410416455883) (lf 1135039063399170220) (lf 109964048269376))) (node (node (lf 100615985504407) (lf 136901614297241) (lf 186922681647124) (lf 3326211)) (node (lf 4228112411) (lf 69823216672815) (lf 8265136760400524181660) (lf 3342661)) (node (lf 12416508069) (lf 112163609419970) (lf 66527500755017) (lf 3473789)) (node (lf 11879702701) (lf 7315497029) (lf 1974385) (lf 128656283091016)))) (node (node (node (node (lf 1679517) (lf 138553095848026) (lf 1679517) (lf 1679517)) (lf 12550856883) (lf 14027448519) (lf 1728691)) (node (lf 119309428007061) (lf 102816351084699) (lf 123709622493337) (lf 3326223)) (node (lf 106113677910169) (lf 9371810785588751483038) (lf 193520556703776) (lf 3539287)) (node (lf 102815948431523) (lf 1646665) (lf 130307900334283) (lf 131951596797976))) (node (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 11437260579666835947558) (lf 114912858317001) (lf 25502392428)) (node (lf 102815008776339) (lf 8389107757) (lf 122610379350219) (lf 3277089)) (node (lf 11476967587) (lf 869299194305118384) (lf 6913024035) (lf 3457387)) (node (lf 7315365933) (lf 128106595131529) (lf 13429734148749316948012) (lf 139650191573046))) (node (node (lf 10182981046451145187346) (lf 35737953558553) (lf 5704933395) (lf 210015244632126)) (node (lf 10805813397) (lf 35738356244527) (lf 139103053766869) (lf 3359035)) (node (lf 1324114368627269666) (lf 15235342531) (lf 13208364209916567371846) (lf 3408249)) (node (lf 7449468967) (lf 129207314784459) (lf 69826572574823) (lf 1572928))) (node (node (lf 100066162573463) (lf 16711622809) (lf 119311307415701) (lf 3514795)) (node (lf 12819112095) (lf 106115691405487) (lf 123710025195727) (lf 3375433)) (node (lf 15637880999) (lf 1630279) (lf 16175145191) (lf 3383707)) (node (lf 16174686383) (lf 14832738507) (lf 13577312605488510992432) (lf 139651399532616))))) (node (node (node (node (node (lf 548883) (lf 128657088397396) (lf 548883) (lf 548883)) (lf 16174817457) (lf 14832738501) (lf 132506990739632)) (node (lf 31337759301641) (lf 11584834534455804051498) (lf 972894631594852500) (lf 3178765)) (node (lf 12819095703) (lf 140200686117047) (lf 140202699612367) (lf 3178833)) (node (lf 828759099600830600) (lf 6912794691) (lf 16712081641) (lf 3539327))) (node (node (node (lf 1433759) (lf 131956428636256) (lf 1433759) (lf 1433759)) (lf 837769598262853778) (lf 999913480378728646) (lf 25233924152)) (node (lf 1269787) (lf 855786745484361882) (lf 123709622395033) (lf 3227927)) (node (lf 1008911880453079196) (lf 35738356260913) (lf 123709890961569) (lf 3408225)) (node (lf 129205167055019) (lf 114912455614661) (lf 129758144315562) (lf 105565330604086))) (node (node (node (lf 14161207443) (lf 136355146301546) (lf 14161207443) (lf 14161207443)) (lf 105015777091735) (lf 132505178579145) (lf 16980476124)) (node (lf 981871590655615122) (lf 139100906021037) (lf 122610245001371) (lf 3309863)) (node (lf 12013887651) (lf 1597507) (lf 15504007363) (lf 3375473)) (node (lf 11879686309) (lf 8560262142083443769480) (lf 139104127639725) (lf 1523770))) (node (node (lf 1237015) (lf 8120639513) (lf 14698586323) (lf 17114579134)) (node (lf 14832607389) (lf 69823350956087) (lf 139103322218709) (lf 3350935)) (node (lf 15503581351) (lf 46734143692867) (lf 127558852821158) (lf 3539321)) (node (lf 11745452199) (lf 981897982156300482) (lf 69826438324327) (lf 138551351017536)))) (node (node (node (node (lf 1597603) (lf 139652204838996) (lf 1597603) (lf 1597603)) (lf 483379) (lf 5436465227) (lf 1085497268139327664)) (node (lf 101715094462613) (lf 105016045559963) (lf 22951903302) (lf 3293453)) (node (lf 1318945) (lf 105015911309471) (lf 1144037465621479582) (lf 3424597)) (node (lf 1044936280432230536) (lf 127007083520195) (lf 1925227) (lf 109961363914776))) (node (node (node (lf 1204243) (lf 1884262) (lf 1204243) (lf 1204243)) (lf 1387141674337452068) (lf 53331750395977) (lf 16712007896)) (node (lf 10404224882845128286226) (lf 8389107771) (lf 1117015867454455960) (lf 3490073)) (node (lf 2617548835) (lf 11806208975238779568176) (lf 1013431976714764448) (lf 3514795)) (node (lf 1053944578930204834) (lf 119311039013063) (lf 68727060930667) (lf 123157516910646))) (node (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (lf 828762948696850582) (lf 1080978823360118984) (lf 139104060407996)) (node (lf 4093878299) (lf 864795044787617948) (lf 990912328639266970) (lf 3506485)) (node (lf 160531650748450) (lf 6644359235) (lf 1053968771877191842) (lf 3391859)) (node (lf 15906218149) (lf 58829979607107) (lf 1135039063399415980) (lf 136351925076026))) (node (node (lf 3691241495) (lf 136902151184567) (lf 14698569875) (lf 3219847)) (node (lf 2214846487) (lf 69823216705591) (lf 139103053717709) (lf 3522881)) (node (lf 127005875298467) (lf 117111747289283) (lf 1908841) (lf 3391869)) (node (lf 1450033) (lf 7315497035) (lf 69826438291535) (lf 123158724870216)))) (node (node (node (node (lf 13423018121) (lf 128657491050586) (lf 13423018121) (lf 13423018121)) (lf 3691405347) (lf 7449731147) (lf 203416228479026)) (node (lf 88520954912905) (lf 105015911276715) (lf 188021991850006) (lf 3244303)) (node (lf 53330676293657) (lf 140200551833775) (lf 193520556703776) (lf 3424599)) (node (lf 96218878664867) (lf 126457260597442) (lf 61030076801099) (lf 1245208))) (node (node (node (lf 1812127763) (lf 2064508) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 12396644407632502292552) (lf 136904768684216)) (node (lf 102814874558611) (lf 4362575901) (lf 190221619183642) (lf 3244315)) (node (lf 3422871587) (lf 106115557171361) (lf 1859683) (lf 3424615)) (node (lf 3288703013) (lf 119311039013061) (lf 68726792478765) (lf 131953610063926))) (node (node (node (lf 46731190542357) (lf 139654889193596) (lf 46731190542357) (lf 46731190542357)) (lf 4362543159) (lf 696403) (lf 25636626494)) (node (lf 10537361557) (lf 1135012671898615964) (lf 139103322218715) (lf 3424567)) (node (lf 56628003266595) (lf 14161584323) (lf 61029808365639) (lf 3539315)) (node (lf 3288719399) (lf 129206509478091) (lf 62129856929895) (lf 116561118134336))) (node (node (lf 100615985488019) (lf 12953526425) (lf 1531270608053633044) (lf 3350935)) (node (lf 4228112407) (lf 69823216672799) (lf 9298167940976811344028) (lf 3162439)) (node (lf 15637733541) (lf 116561655931074) (lf 66528037642313) (lf 3506557)) (node (lf 106114751783085) (lf 12249124497688531386436) (lf 62129856946281) (lf 131954818023496)))) (node (node (node (node (lf 1679533) (lf 139652607492186) (lf 1679533) (lf 1679533)) (lf 12282388643) (lf 14966989007) (lf 15168323762)) (node (lf 7969714099905612644488) (lf 855787295844221098) (lf 136903762026697) (lf 3178773)) (node (lf 106113677893785) (lf 9371810785588483047582) (lf 123710025179345) (lf 3359067)) (node (lf 129204227498147) (lf 44535120453701) (lf 130307900137643) (lf 136349643374616))) (node (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 11437260579666835947542) (lf 123709085573321) (lf 208915598770236)) (node (lf 120407194820755) (lf 8389107741) (lf 122610379350171) (lf 3178789)) (node (lf 12013838499) (lf 869299194305118368) (lf 7181459523) (lf 3309933)) (node (lf 11879686315) (lf 8560262142083443769540) (lf 139104396091627) (lf 105565599039546))) (node (node (lf 117108257235091) (lf 66524816023607) (lf 745555) (lf 2089182)) (node (lf 12684894365) (lf 35738356244511) (lf 121510733455517) (lf 3391803)) (node (lf 11745419427) (lf 14161633475) (lf 13208364209916567371814) (lf 3424633)) (node (lf 7449600047) (lf 120410416439491) (lf 62129856897103) (lf 126456722931776))) (node (node (lf 100066162565266) (lf 1116998273120780440) (lf 121510330671253) (lf 3547567)) (node (lf 14966595743) (lf 106115691405471) (lf 140202833862875) (lf 3457353)) (node (lf 12416589989) (lf 4899528771) (lf 136904835915977) (lf 3408255)) (node (lf 132504104607919) (lf 15906480331) (lf 13577312605488242360368) (lf 119860995244116))))) (node (node (node (node (node (lf 141841429446674) (lf 131955623329876) (lf 141841429446674) (lf 141841429446674)) (lf 1080969475564880044) (lf 15906480325) (lf 1085497268139327664)) (node (lf 10330428900450345598996) (lf 11584834534455804051482) (lf 990909030104334484) (lf 3195149)) (node (lf 14966579351) (lf 140200686117039) (lf 140202699612319) (lf 3342673)) (node (lf 1044936280432230564) (lf 6912860231) (lf 16175145161) (lf 100065759117336))) (node (node (node (lf 1695903) (lf 136354475212896) (lf 1695903) (lf 1695903)) (lf 4094107699) (lf 1712209) (lf 206716307046456)) (node (lf 50031738724379) (lf 1548349) (lf 136904298930329) (lf 3277079)) (node (lf 1008911880453079192) (lf 35738356260897) (lf 123709622460577) (lf 3440993)) (node (lf 129205167022243) (lf 119310502125765) (lf 1062978719843958954) (lf 109963377180726))) (node (node (node (lf 12013756563) (lf 138554169589866) (lf 12013756563) (lf 12013756563)) (lf 105015642742935) (lf 132506252353741) (lf 16980476092)) (node (lf 981886983818403986) (lf 139100906021021) (lf 999920078253867210) (lf 3375413)) (node (lf 15235113123) (lf 4765294659) (lf 15504007331) (lf 3457393)) (node (lf 12685025453) (lf 8560262142083443753096) (lf 139104396091597) (lf 126456320278586))) (node (node (lf 30238247673875) (lf 66524816023577) (lf 14295916739) (lf 3162371)) (node (lf 8117414157133615939732) (lf 69823350956079) (lf 123709890928797) (lf 3375425)) (node (lf 15503646887) (lf 46734412161093) (lf 1044962122311188646) (lf 3187075)) (node (lf 12819226795) (lf 1053955576194228418) (lf 61030076833871) (lf 139650862661696)))) (node (node (node (node (lf 13020446866) (lf 123159932829786) (lf 13020446866) (lf 13020446866)) (lf 417827) (lf 5436465223) (lf 811091)) (node (lf 119307280507029) (lf 103916399648939) (lf 22951903254) (lf 3326221)) (node (lf 53330676293663) (lf 140200551866551) (lf 1144037465621381278) (lf 3490133)) (node (lf 1044936280432214152) (lf 127007486189767) (lf 61030211084363) (lf 116558433779736))) (node (node (node (lf 1543675923) (lf 1917034) (lf 1543675923) (lf 1543675923)) (lf 1387141674337452052) (lf 62127843418185) (lf 16712007864)) (node (lf 10404368998033204142098) (lf 68723570860077) (lf 1794139) (lf 3522841)) (node (lf 2885984291) (lf 11806208975238779568160) (lf 1013431976714698912) (lf 3539297)) (node (lf 1417261) (lf 114912455614601) (lf 62129722712141) (lf 1490998))) (node (node (node (lf 1677893651) (lf 139654083887216) (lf 1677893651) (lf 1677893651)) (lf 855785096552431766) (lf 1080987069898670284) (lf 2089087)) (node (lf 4093911069) (lf 1135012671898730668) (lf 999919527894007962) (lf 3522869)) (node (lf 11611185315) (lf 6644392003) (lf 1892455) (lf 3424627)) (node (lf 15906349229) (lf 12175256455500821782594) (lf 1080994218401956012) (lf 138550948364346))) (node (node (lf 10256632915856673923090) (lf 12416639129) (lf 1744981) (lf 3227907)) (node (lf 4228128799) (lf 69823216705583) (lf 139103053717661) (lf 3547567)) (node (lf 127005875364007) (lf 117111747322053) (lf 66528037642343) (lf 3416479)) (node (lf 62126769446959) (lf 5436448837) (lf 69826438291503) (lf 1638472)))) (node (node (node (node (lf 147339658756124) (lf 131956025983066) (lf 147339658756124) (lf 147339658756124)) (lf 3691405331) (lf 7449731143) (lf 1859795)) (node (lf 101715631349909) (lf 105015911276699) (lf 123709622493385) (lf 3260687)) (node (lf 10625612834976808796184) (lf 140200551833759) (lf 23623114784) (lf 3473751)) (node (lf 102816082665643) (lf 126457663258823) (lf 13355938164705535475786) (lf 126454038577176))) (node (node (node (lf 3422740499) (lf 2080894) (lf 3422740499) (lf 3422740499)) (lf 34638441930775) (lf 12396716465226540220488) (lf 136904768684216)) (node (lf 120407060603027) (lf 8389140541) (lf 1558295504352788506) (lf 3277083)) (node (lf 6644097059) (lf 106115288670369) (lf 7181492323) (lf 3457383)) (node (lf 4094009381) (lf 128107132035269) (lf 68727060930637) (lf 136351656640566))) (node (node (lf 5704458261) (lf 3825655833) (lf 6107603027) (lf 210015244632126)) (node (lf 12684861595) (lf 1564735) (lf 123709890977949) (lf 3506487)) (node (lf 56628540137507) (lf 15235326147) (lf 61029808365607) (lf 3252619)) (node (lf 4228259887) (lf 120410282221763) (lf 69826572574827) (lf 119859653066816))) (node (node (lf 86871620378770) (lf 16711688377) (lf 121510599237829) (lf 3416479)) (node (lf 10805829787) (lf 96111964126363120197550110) (lf 9298167940976811278492) (lf 3227975)) (node (lf 12416589991) (lf 116561924366530) (lf 136905372803303) (lf 3539325)) (node (lf 132503030849709) (lf 14027432139) (lf 62129856946225) (lf 136352864600136)))) (node (node (node (node (lf 13691617436) (lf 1835104) (lf 13691617436) (lf 13691617436)) (lf 12282388627) (lf 13893198023) (lf 2039929)) (node (lf 7969822186296669536392) (lf 855787295844221082) (lf 119311307448473) (lf 3227925)) (node (lf 123708011454617) (lf 9371806279240076607646) (lf 123710025179297) (lf 3391835)) (node (lf 129205167038635) (lf 12101532530700077023300) (lf 129207851638955) (lf 138548666662936))) (node (node (node (lf 12013707411) (lf 138553901154406) (lf 12013707411) (lf 12013707411)) (lf 11437233557518980268054) (lf 132505178595529) (lf 25502392380)) (node (lf 120409073901723) (lf 106115557187757) (lf 121510733439131) (lf 3195173)) (node (lf 11476983971) (lf 869299194305052832) (lf 7181459491) (lf 3342701)) (node (lf 11611234469) (lf 7969930299079227113608) (lf 132507057873101) (lf 109963645616186))) (node (node (lf 117108525670547) (lf 66524279136281) (lf 680003) (lf 2089150)) (node (lf 14832378013) (lf 69823350956091) (lf 139103053766861) (lf 3522875)) (node (lf 12282290339) (lf 15235375299) (lf 13208337187768711561254) (lf 3449251)) (node (lf 11879702699) (lf 129206509461699) (lf 62129856897071) (lf 128655746220096))) (node (node (lf 1253401) (lf 1531963) (lf 990910679573217476) (lf 3383707)) (node (lf 10671579287) (lf 140200686117051) (lf 123710025195679) (lf 3162443)) (node (lf 15637880997) (lf 5302198343) (lf 16712016103) (lf 3441023)) (node (lf 12953460909) (lf 14027432133) (lf 132507057856721) (lf 123159530176596))))) (node (node (node (node (node (lf 1335443) (lf 136353669906516) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 15906611405) (lf 132506990543024)) (node (lf 10330428896601853558792) (lf 11584825526706189451290) (lf 990910679573102740) (lf 3244301)) (node (lf 14966841503) (lf 140200686117023) (lf 1144037465621479630) (lf 3375445)) (node (lf 1044931881714614408) (lf 12027736546106405347394) (lf 16712016073) (lf 102264782405656))) (node (node (node (lf 1695919) (lf 138553498501216) (lf 1695919) (lf 1695919)) (lf 3825623061) (lf 53331750412361) (lf 206716307046456)) (node (lf 50031738740763) (lf 4362575931) (lf 136903761928345) (lf 3326231)) (node (lf 1008911880453062808) (lf 35738356228129) (lf 1013431976714764496) (lf 3473761)) (node (lf 837765199746654370) (lf 128106595147973) (lf 129207784521898) (lf 116560447045686))) (node (node (node (lf 14161240211) (lf 139653681234026) (lf 14161240211) (lf 14161240211)) (lf 855785096552530086) (lf 132506252353737) (lf 16980345020)) (node (lf 2214830107) (lf 139101174472877) (lf 999920078253867162) (lf 3391797)) (node (lf 8338730055520019054755) (lf 5033730115) (lf 15772442819) (lf 3482023)) (node (lf 15906250925) (lf 1663051) (lf 139104396091565) (lf 128655343566906))) (node (node (lf 3691192343) (lf 12953526455) (lf 14295916691) (lf 3187075)) (node (lf 1302559) (lf 69823350956063) (lf 139103322218701) (lf 3408193)) (node (lf 100617059360931) (lf 1459208065542299714) (lf 127558852591782) (lf 3219847)) (node (lf 12819226791) (lf 1679437) (lf 69826438324303) (lf 116561655005256)))) (node (node (node (node (lf 17717329929) (lf 1785946) (lf 17717329929) (lf 17717329929)) (lf 417811) (lf 7449747535) (lf 811059)) (node (lf 119307280507017) (lf 103916399648923) (lf 188021991850006) (lf 3162383)) (node (lf 35736342732825) (lf 140200551866543) (lf 1843297) (lf 3359063)) (node (lf 1400875) (lf 127007486173379) (lf 61030211084331) (lf 119856968712216))) (node (node (node (lf 1812111379) (lf 1966192) (lf 1812111379) (lf 1812111379)) (lf 1387139474911428628) (lf 62128917192781) (lf 16711876792)) (node (lf 102815008792731) (lf 68723570860061) (lf 190221619183690) (lf 3162395)) (node (lf 6644080675) (lf 11806208974138999439392) (lf 1013431976446263456) (lf 3309923)) (node (lf 3020251173) (lf 128107668906183) (lf 62129722712109) (lf 126456051843126))) (node (node (node (lf 5704425491) (lf 138555109113976) (lf 5704425491) (lf 5704425491)) (lf 855784546461073558) (lf 1080987069898653896) (lf 25636626542)) (node (lf 4093878293) (lf 1135012671898730652) (lf 123709890978005) (lf 3359031)) (node (lf 11544076450) (lf 13356277955) (lf 61029942616163) (lf 3473779)) (node (lf 8707709976289488486564) (lf 12175328513094859710530) (lf 1135037413930401964) (lf 139650460008506))) (node (node (lf 100615582834835) (lf 16711622839) (lf 186922681647172) (lf 3293443)) (node (lf 2080595991) (lf 69823216705567) (lf 9298167940976811344076) (lf 3178821)) (node (lf 1035927981531652258) (lf 954875284611965122) (lf 62129454243913) (lf 3441021)) (node (lf 62126769446957) (lf 7315529805) (lf 110620845065368920025317422) (lf 126457259802696)))) (node (node (node (node (lf 1417373) (lf 136354072559706) (lf 1417373) (lf 1417373)) (lf 3959840803) (lf 14027448523) (lf 1859763)) (node (lf 119307817394325) (lf 105015911211163) (lf 136904298930389) (lf 3293455)) (node (lf 88521357631641) (lf 7084410014100092207262) (lf 193520556703776) (lf 3490135)) (node (lf 129204361732267) (lf 126457663250626) (lf 13355938164705535475754) (lf 128653061865496))) (node (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 30239992635415) (lf 12396716473473078771788) (lf 2072701)) (node (lf 120409073885339) (lf 68723839311901) (lf 122610379350227) (lf 3178785)) (node (lf 11208532131) (lf 7121298999747529801888) (lf 6913024067) (lf 3359083)) (node (lf 7315234853) (lf 128107668906181) (lf 68727060930605) (lf 138550679928886))) (node (node (lf 5704491029) (lf 8120639543) (lf 5704933443) (lf 210015244632126)) (node (lf 14832345243) (lf 35738356244535) (lf 121510733455565) (lf 3522871)) (node (lf 56628540203047) (lf 13624729795) (lf 56631493189671) (lf 3375481)) (node (lf 4228243495) (lf 129206375243971) (lf 62129856929839) (lf 123158187999296))) (node (node (lf 100065759912082) (lf 136902151184537) (lf 121510599237781) (lf 3449251)) (node (lf 10805829783) (lf 106115691405495) (lf 9298167940976408625308) (lf 3342663)) (node (lf 12416508041) (lf 116561924391109) (lf 132506789404873) (lf 3359103)) (node (lf 12953460911) (lf 13758980293) (lf 13577312605488510992464) (lf 138551887888456)))) (node (node (node (node (lf 647215) (lf 126458870415456) (lf 647215) (lf 647215)) (lf 12550824099) (lf 14966972619) (lf 25233924200)) (node (lf 7969822190145161576584) (lf 855787295844155546) (lf 136903762026649) (lf 3277077)) (node (lf 864779649745649816) (lf 1581121) (lf 123710025113761) (lf 3318163)) (node (lf 102816082649251) (lf 12101532526851584983048) (lf 129758144512202) (lf 139648178307096))) (node (node (node (lf 10403111059) (lf 139653412798566) (lf 10403111059) (lf 10403111059)) (lf 105015777091763) (lf 132506252353743) (lf 208915598770236)) (node (lf 120409073868947) (lf 106115557187741) (lf 121510733373595) (lf 3227941)) (node (lf 12013854883) (lf 869299194036617376) (lf 13060772241828601151522) (lf 3285391)) (node (lf 12684992683) (lf 8560226109437932765320) (lf 132507057873069) (lf 116560715481146))) (node (node (lf 117108525703317) (lf 4362543129) (lf 679955) (lf 17114579134)) (node (lf 12684861589) (lf 35738356211759) (lf 139103053766813) (lf 3162431)) (node (lf 15503515811) (lf 8338874188302428700867) (lf 13208364209366475784230) (lf 3473785)) (node (lf 11879702695) (lf 129207314800843) (lf 69826572574799) (lf 131954281152576))) (node (node (lf 18143619768341) (lf 33539064487963) (lf 8117540287063797563540) (lf 3178761)) (node (lf 12819095707) (lf 106115691372719) (lf 140202833862863) (lf 3195211)) (node (lf 12416589961) (lf 6912811079) (lf 15638257865) (lf 3473791)) (node (lf 16174686381) (lf 14832771277) (lf 132507057856689) (lf 1736788))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ba42ac0d30039 0x215e418882b0ada 0x216612b82610f45 0x159242dc56d0c3d) (w 0x15b4310485d82ca 0x2186136809e90bf 0x218e1aa83510b3d 0x21963a487790ead)) (q (w 0x18e4433c6770edd 0x21ae348802090d3 0x8433487670d21 0x5540ab886d800a) (w 0x21c61ed835e90df 0x1942439c2b50c75 0x185c42e487585d6 0xf7c28184c490bb))) (q (q (w 0x170c2e0801c90ef 0x21ee3ab861e90f3 0x1de4367487d8cfa 0x22063b2866490ff) (w 0x5433287650d05 0x221602b8883800a 0x1692443c5490019 0x12444c54707c2)) (q (w 0x174c2ad488b8cca 0x543358684911b 0x72447c6910cd7 0xfec00e489187b2) (w 0x224e2d085a7039a 0x87c44ac2210019 0x7244cc2a1112f 0x21e244dc2c50586)))) (q (q (q (w 0x137400e489d858a 0x2286234800c913f 0x229626588a388d6 0x186a453c67d0e0d) (w 0x1b1c11648a98a82 0x140c01448ab8cea 0x1c3a457c505115b 0x19c11d48b1914e)) (q (w 0x22d605f84c69167 0x21ba39ac7470e69 0x1d6245bc06b00d2 0xc3c01448b98eda) (w 0x65414f48bb8622 0x22fe05e8028917b 0x230630c828f098d 0x132a461c3fb0c85))) (q (q (w 0x69400648c587f6 0x1de439b48c787c2 0x15f42b247378ed2 0x6942d348c982be) (w 0x1bf43b286ee9197 0xd1c1f483cd06ce 0xcb403f823a879b 0x1b1437286d3045a)) (q (w 0x1ddc3be867d0cee 0xfe446143e98412 0x2336252862e9187 0x8aa467c7790e61) (w 0x1b1a468c20b0556 0xe1424548b99172 0x1d5437a48d388b6 0x1df246ac6930deb))))) (q (q (q (q (w 0x236638988d78eba 0x1b6246dc26b0c5d 0x9ac31646d98cfa 0x1564467875691bb) (w 0x23863bc877691bf 0x1db438448e38eae 0x1b2e39586ca91cb 0x188a473c6790e19)) (q (w 0xb1c00e48e991c6 0x23b63ac862291d7 0x23c638488ef8cea 0x23ce13a82030315) (w 0x131a366c67b0d99 0x23bc36348f5899e 0x23d623188f491df 0x19d633a876b0c79))) (q (q (w 0x1d643b5c76d0ed5 0x190a47cc63d11ef 0x9d431648fb89d6 0x18f247fc57d11fb) (w 0x114c23949018552 0x241621f86069207 0xcfa483c2190491 0x1ddc32949098406)) (q (w 0x177c327490b8cfa 0x122c20a864e921b 0x1ac63b386b0921f 0x24463ad875d0dd1) (w 0x1d6a357c7650d5d 0x1de437249138cee 0xdb423e46e58d9e 0x245e2f1855e922b)))) (q (q (q (w 0x194248cc5810c55 0x235c328491b8bb2 0x1aae39586aa91af 0x1b1a48ec5c70039) (w 0x103c32746c78eda 0x248636386e6923f 0x1dda491c5750c55 0x19e43b948a7914e)) (q (w 0x1c9233cc70d0c7a 0x79c01446778cee 0x249e4708720924b 0x241a494c1650ac5) (w 0x219c385490785ee 0x219e43386c89257 0x193a496c5c51239 0x2fc151492f8bd6))) (q (q (w 0x1c243b687229263 0x24ce30b85a08e13 0x146249ac45b0965 0x19cc34c49378862) (w 0xdfc2ac46738042 0x24e629a856d0d33 0xbd434a873f0dc1 0x1de438746e18042)) (q (w 0x24f6458848a9277 0x122a389c75d0e25 0xdfc32988d991b2 0x25061718652927f) (w 0x122a4a1c8e10ed1 0x92a33ec67d0e1e 0x15042b0470f82a2 0x251e1718650928b)))))) (q (q (q (q (q (w 0x194a4a4c8e50eb1 0x1d1c37d494b85d6 0x1df4489861e8df7 0x253e12d8622929b) (w 0x188a4a8c1f90c11 0x80c19c495384c2 0x374203891c92ab 0x255e2bb8562923b)) (q (w 0x14ba4acc38d0ac1 0xc0c32f495b8946 0x257e20b860892bb 0xb1c44fc4df113d) (w 0x191a4b0c6430c8a 0x227c00e89638592 0x25964b085c70b8a 0xdba4b3c40306e9))) (q (q (w 0x13a42e7436f8806 0xf8a4b4c407003a 0x99c123496b9186 0x25be0b4856292db) (w 0x62a475c2c911d5 0x13b4496497182ca 0x23ea4b9c6470c8a 0x23ee4b988eb0b8a)) (q (w 0xb324bac463098d 0xdd2166c2cf002e 0x1bf2167c35107ee 0xb7432a46fd8eca) (w 0x1a5c38f87408cab 0x8b22f7c0210bde 0xad431e474180aa 0x1d84473847092ef)))) (q (q (q (w 0x25ee1bf848a92f3 0xa6a333c6671115 0x154238488b85aa 0x1d6a4bfc45312fb) (w 0x98c311486990d2 0x1a0e34180149303 0x8aa4c1c57f0ac1 0x2616130820b054e)) (q (w 0x240a43ec87d0e61 0x82411d490380aa 0x6d40d9832e930f 0x262e033848e9313) (w 0x19a2447c88f0041 0x14404246698ece 0x235c3694051821e 0x184a087c2e30472))) (q (q (w 0x1de435448d78422 0x15d431646a98d9e 0x19c16b823a8d9f 0x11c4495863e931b) (w 0x178c2ac463f88a6 0x19ee33d86ea931f 0x1332375c54b0c35 0x44c49b499187ca)) (q (w 0x264e2698646926f 0x18924cac16b0ad1 0x11c2432c61310ca 0x9bc125499788a6) (w 0x266e23580c09333 0x1b124cec5d50c9d 0x114c237499f9276 0x267e4cf822c9343))))) (q (q (q (q (w 0x1d5a4d1c0670919 0x44c28a49a59276 0x24f649e8996934f 0x145433bc6770eb5) (w 0x994089875b8c46 0x1c443b6874a9353 0x1c004854a9357 0x1c5c39586d4935b)) (q (w 0x26c61328622935f 0x18924d9c5410b3d 0x11c24bcc05512f2 0x1d7439948f191e2) (w 0x1b4a4dac77d0e67 0x26de3be86d38eba 0x26e617189410472 0x187a4ddc4310a21))) (q (q (w 0x235401049bd8cee 0x26fe4d6861a91ab 0x12ca192c3250a29 0x26f44dd49c18146) (w 0x14d42ac49bd8ae6 0x1c8a4e2c5d31387 0x145431e89c78ed6 0x272e43486209393)) (q (w 0x18e44e6c9430c9d 0x27464a1863c939f 0x1ddc3a1c7790e85 0x220435b47778bee) (w 0x24ec3904881800a 0x2756155863c93a7 0x19024ebc45b1345 0x1cdc2cb464191ee)))) (q (q (q (w 0x2405f89908b2f 0x26462d586388e6f 0x189a394c72b0e51 0x249c28a49d98cee) (w 0x237e46f861e924f 0x82434c8690c3d 0x22dc11c46938d26 0x236432749db8476)) (q (w 0x18924eec5d906fe 0x1b2c11649df8eb2 0x252423746cb8e1a 0x1d124f0c61f0e1b) (w 0xde424547458e8e 0x279622d897a93c7 0x193a4f3c15f0ac5 0x88c30d49b5936a))) (q (q (w 0x27ae471864e93d3 0x1cd438a49ed8c3e 0x27c6245855913df 0x225c30d49f386fe) (w 0x27de02280c093eb 0x1b5a4fcc59d0545 0x1b4c11d46d78dda 0x25dc12989fb8ede)) (q (w 0x1e0432749fd8412 0x186a4ffc7170e56 0x1d743854a018432 0x280e495846e8e17) (w 0x8641274a058c72 0x282603f8996940f 0x27c050803900f5 0x2836186824e9417))))))) (q (q (q (q (q (q (w 0x1b434a873f0d49 0x26ac2454a0f8042 0x37c4964a118c26 0x205c24d87e89427) (w 0x28561a883e4902f 0x268a347c7650d1d 0x132a46bc8d71356 0xd6c1f249ab81aa)) (q (w 0x27a21adc4c70992 0xa250bc0090016 0x8243d04a19860a 0xc4c0144a1b8416) (w 0x287e187865c943b 0x1442510c9250acd 0x1d2c3094a238736 0x289620084488e97))) (q (q (w 0x289e3e382a90fb9 0x174c2b785ab0bed 0x6c1654a298862 0x13a400e4a2b8032) (w 0x13ac00e4a2d89ce 0x10643024a2f89da 0xbcc3294a318722 0x28d606685149467)) (q (w 0x28de3b787250c7a 0xdfc30f89a50921 0x230c00e4a398ae2 0x28ee26281cd01aa) (w 0x118c26c864712ea 0x6400b85cc947b 0x29060b5824e947f 0x91a521c2dd0f45)))) (q (q (q (w 0x1d943794a4582ca 0x11e02389be8de7 0x17262e4801b0b95 0xa8c14d80d51125) (w 0x224e22386088b97 0x1cc24dfc45b0ff5 0x482398c5f70e86 0x53a3a1c0f501a2)) (q (w 0x69414d4a47826e 0x292e2f1864e9493 0x1e32526c0fb0241 0x129c04f4a4f80ce) (w 0x4f414d4a518022 0x4e40a74a53827e 0x161c253863494ab 0x2966160864494af))) (q (q (w 0xa6a52dc6111345 0x19a400249339266 0x297606e801c8cd3 0x18f452fc76b0e21) (w 0x8f44d7849094c3 0x298e104806704aa 0x1dde21887770c9d 0x299630184010c11)) (q (w 0x18ea533c5250c15 0x2e40064a698b56 0x29ae30c829c8173 0x1a2a536c45b0915) (w 0x8e2345c0150e3e 0x18f20ecc1db03b2 0x6dc1154a6f8576 0x270e1bf89c294e3))))) (q (q (q (q (w 0x82539c1c10351 0x67414d468f8d1e 0x16f42df801c94eb 0x191448e864694ef) (w 0x29e6080829c923b 0x18e42d985b10029 0x8434887670d0a 0xcea342ca6f0bce)) (q (w 0x1d74364469181a2 0x29ee474864e8d93 0x188a53ec0110141 0x2a063b78a7f9226) (w 0x1ce2541c6410c45 0x95445947398e8e 0x2a161ef84228e8f 0x18224d9c3df1365))) (q (q (w 0x46c1a04a878836 0x2a2e2dd86449513 0x6340c581cb148d 0x247648e8340948f) (w 0x27a546c3df0b49 0x6c1694a8f8022 0x2a4e07184f71523 0x2a56089825f0659)) (q (w 0x81254bc2191489 0x1d9435d4a998376 0x14e4002814b0cca 0xfdc50a46658a6e) (w 0x28560de8a548d77 0x25ba464c5451191 0x9e45284a558a8a 0x290610d8a4094a3)))) (q (q (q (w 0x245a52bc27914ad 0x174c49c49178a6a 0x14612f80509273 0x25e239bc46b0e6d) (w 0x114023497984c6 0xfa612a83e8808f 0x12465c5491195 0x19bc002466d8cda)) (q (w 0x1633880048cdf 0x52338c6890029 0x1a3400a46878d0e 0x1a2634a8020802b) (w 0xfca010c6970041 0x1cbc29f43f38e02 0x1a363a786128a7f 0x184a34ac7490c25))) (q (q (w 0x1d4430946978e9a 0x184e3a986128e03 0x1ab238bc72b0e2d 0x1bb436e46ad8dda) (w 0x1bb63bc871a8dbb 0x1b6a34ac7790d29 0x1db438e46db8eda 0x1c763b6874a8e37)) (q (w 0x1a8234bc75d0d2d 0x1d9436f46a18eca 0x1af63b386bc8dbf 0x1a0237fc7670dfd) (w 0x1d5434e46818eaa 0x1a8e3aa86a28d3b 0x19b235fc7550d7d 0x1cfc338466d8eaa)))))) (q (q (q (q (q (w 0x1a2639f86888ce3 0x82337c71f0cdd 0x1b8c35340218e3e 0x1637180048d4f) (w 0x2a6200ac6e30029 0x1b9419546e383ba 0x1cae10e800c8e3f 0x1cbe2cf81c10b4d)) (q (w 0x11f239fc3e106bd 0xf841ec84b906e2 0x1cbc00e474988c6 0x1e4a3a5c4b909b6) (w 0x17423a6c7ad04e2 0x8f23a7c59f0e5e 0x6406044898912 0xd441b5874e8ea3))) (q (q (w 0x1d560dd85a08ea7 0x1d2a3aec2ab0c75 0x38423e474b89ae 0x13d423e47658906) (w 0x16ac41647678eca 0x1de62a185608edb 0xef254cc10500f5 0x41403a43bd86da)) (q (w 0x11942a3861a9537 0x142c0128506953b 0x142e011850c8a0f 0x1e823b6c76d105d) (w 0x3254fc7bb1282 0x302550c5450a86 0x174c2ca4aa38202 0x194c4a58a428b2b)))) (q (q (q (w 0xb7417587a29487 0x290e5218a9e954b 0x3254fc10500f1 0x107c1af4aa78a8a) (w 0x1cbc0d34aa98842 0x2aae013841f0b4e 0x1682556ca770b3d 0x15a2557c1a514ee)) (q (w 0x19c2484ab182d2 0x2ad60d285ca9567 0x2ade16b82a90655 0x2ae620d84210785) (w 0x8e255dc1970b45 0xb743ec4abd8422 0x2b0622d848c957f 0x2b0e43586ff079d))) (q (q (w 0x10441c380050ded 0x1ae633886b8958b 0x1c743bd4ac7822a 0x1a8e35186929593) (w 0x1bcc3338539070d 0x21e2565c3670dde 0x2b3632186470592 0x3ac01980c70155)) (q (w 0x2b3e33686b2818f 0x1c72568c2770c5d 0xfb45654ad38416 0x11c4237804f0736) (w 0x1bc2565c34b081a 0x1442002c367000a 0x2b56394848b1596 0x13ac43c88eb0c89))))) (q (q (q (q (w 0x18aa56bcacd09da 0x127c5684ad98af6 0x2b76138862e95b7 0x185c1244adf893e) (w 0xbbc176888e95c3 0x2b964d187b295c7 0x8ea573c77b0c9d 0x9dc31a4ae985d6)) (q (w 0x2bae33d87828c6b 0x2772576c653152a 0x274c4dd4aef88a6 0x2bce394851095e3) (w 0x1a5a33ec67d0ead 0x1e04385871315aa 0x1bba56ac4530efa 0x10ac28846f38de6))) (q (q (w 0x2bd64f586208857 0x14ec230c4610e39 0x191c276887895ef 0xd444d54af98c8a) (w 0x126c2028371003a 0x118c26c8481090a 0xec55149ab839a 0x7446184cb15f7)) (q (w 0x118c51e89ab01be 0x13643238643039a 0x28f620f86ba9357 0x131a57ec8790c89) (w 0x28ee32386431476 0x10142658afb0909 0x2bee16488eb1186 0x2bfe416899d105d)))) (q (q (q (w 0x1a5a580c0570459 0x4341964b0388a6 0x114c2464b05854e 0x15240cd85a0960f) (w 0x2a54490822c9613 0x14ec34b492180aa 0x2b1c28a445788ae 0x2c3639485149617)) (q (w 0x20b2587c4df12c5 0x1f6a588c82f0baa 0x247c2884b138bb2 0x2c5635b868f123f) (w 0x2c5e22c804f11e1 0x188c58cc90b0ead 0x2c5408a85149637 0x1cae10d872a962b))) (q (q (w 0x1ee2365c6cb132d 0x248258ec7e505ae 0x21e44b04921854e 0xbfc0144b1f961e) (w 0x118c57d8a3a9643 0x2bee26c86430c8e 0x24ba591c76b13a9 0x105424548d991b2)) (q (w 0x1a3639a868c964b 0x116622c804f08e1 0x1a0a485c90b0ed1 0xcc2464b278d5e) (w 0x1cec2dc4b2988be 0x117c246468b8d16 0xdc036473b805a 0x1dca595c4910916)))))))) (q (q (q (q (q (q (q (w 0x242c4ea4b0d961a 0x2cb6591877a9217 0x2cbe07780330159 0x2cc608a868f0d6d) (w 0x1b36366877513a9 0x1fe28a807f1581 0x2cce15481130659 0x3921fac3f50891)) (q (w 0x8445744b3580ba 0xbbc176886a95d3 0x2cde1ab800c85db 0x192a59cc20b1241) (w 0x1b6c3734b3b90f2 0x34c01d8060967b 0x21e0318086967f 0x325a0c16d0ad1))) (q (q (w 0x4042654b4387c2 0x2d1e1b4800c968b 0x86c5a4c5490c35 0x17da5a6c00d1697) (w 0x22ca5a7c42d0b5a 0xa9c54a4b5185d6 0x1ae25aac2dd16a7 0x14440758115085e)) (q (w 0x87430d46b98a2a 0x14cc2ad4b5788d6 0x2d165a284c496b3 0x2d6e1a783a706e1) (w 0x325aecaa30995 0xb743294b5f88ce 0x2d8e229848a96c3 0x20aa59cc25f1671)))) (q (q (q (w 0x1fb25b2c82f0bb2 0x271c2884b679376 0x11742454b6993aa 0x219e433822c96d7) (w 0x278a5b6c76b0da1 0x1b241164b6f88a6 0x118c26c848096e3 0xdee1bd8b6a96e7)) (q (w 0xdc228bc7290a2d 0x2dde1a88b7587ee 0x18ea180c3011641 0x271c31c4b21836e) (w 0x1c2c5048b0696f3 0x16dc31d4b7b8e26 0x1a0a5bfc2ad16fb 0x2e063928a370856))) (q (q (w 0x18e2157c2af0c79 0xabc3418b838b6a 0x183424542af96fe 0x2e161bf8b7f8ab2) (w 0x1c12575caeb0ca5 0x1c72219c433002a 0x17543284b878a6a 0x2e2e27186469713)) (q (w 0x2bf45c6c2c71459 0x17843284afd959a 0x2b342748afc971f 0x2bf624b862e959b) (w 0x193c4ce85d9106d 0x2e4e4ce882c9723 0xe425cac7131709 0x12025cbc357083a))))) (q (q (q (q (w 0xb2a5ccc463099e 0xed42254b9b839a 0x14ac20d83fd0c56 0x2e7627184870a62) (w 0x14aa3a0c25f0e81 0x29402c4b9f823a 0x1b743ba40a58152 0x19f6229867c8dbb)) (q (w 0x1dd63b486ed095d 0x52a5d0c9a50c45 0x22e41164ba3825e 0x2e9622a84b29173) (w 0x236a5d3c92d0c89 0x18844184ba9892e 0x223629a888c9757 0x2eb60b2826f0311))) (q (q (w 0x2ebe11d81d70479 0x2e725d8c20d0e39 0x47a5cec0db01be 0x14c41998bb381f6) (w 0x2e7400e84010a4e 0x138c3218647039a 0x2ed6307822a973b 0xb8c10489fb10e5)) (q (w 0xa740df82a293f7 0x22ae45586d0976f 0x1e7a5dcc1c10541 0x111c2984bbb80ce) (w 0xe5e1a78396977b 0x25f25dfc0b70995 0x101400e4bc188aa 0x191c32182c3058a)))) (q (q (q (w 0x190a5e1c9ab09b2 0x28bc00e8bc5880a 0x2f2636b8612978f 0x2f1e16182c5178d) (w 0x21b61c1838510d9 0x132a5e5c0fb0245 0x22c44be4bcd883e 0x114c5e7c9a31163)) (q (w 0x2f4e34a876897a3 0x26ea5eac5870c61 0x15ec1c84b7996f2 0x2f662b1856917af) (w 0x25fc5edc7090a29 0x16ec2cf4bdd8226 0x114c578897a97bf 0x27407b812297c3))) (q (q (w 0x267c4d140f78142 0x27124cfc45300aa 0x1c5c4c54be386fe 0x2f9e13c862e97cb) (w 0xa7a5f4c4ff0cb5 0x8e25f5c1070202 0x23dc4bb4bed85c6 0x16825f8c62317df)) (q (w 0x7643284bf38346 0xaac54141d985e2 0x2fde067899697eb 0x2c12177c2ef0ca5) (w 0xb0414d4b0585b6 0x2fee34a875697f3 0x23325fec06b0919 0x2f9436a48cd84ee)))))) (q (q (q (q (q (w 0x2ffe231848497cb 0x2df2600c9a5091d 0x179c3474b7d8572 0x300e433863a8bcf) (w 0x2f3a602c5810c65 0x15f43184bcf88aa 0x30264d2897a980f 0xcb21bec37d0915)) (q (w 0x2c02196c6231222 0x1ac11d49118566 0xb86104825305c2 0xa8a580c2b50655) (w 0x25da605c1a3061e 0x68c1514c0d8ed6 0x30462bc8562981f 0x158a609c1af1105))) (q (q (w 0x6cc1954c158a66 0xac6158822b0367 0x11c260bc4310bf5 0x74c1954c1988aa) (w 0x4cc095822a83a7 0x74e0eb81d29837 0xcda60ec3030cb9 0x1b9a60fc269023a)) (q (w 0x7841024c218ed6 0x309607686529847 0x2eb2613c5030cc5 0xc3432e4bad8afa) (w 0x1c3e031870e9853 0x24a2615c5e30ca1 0x3f403a4c2d8af2 0x2fce2a08bf2985f)))) (q (q (q (w 0x18ca366c6cd11a1 0x128460248d18b06 0x25264a484729863 0x18aa619c4a115b1) (w 0x19c0424c358942 0x30de133824c810b 0x30e613382f7152d 0x15a261dc2e70cad)) (q (w 0x3740904c3d8a82 0x30fe06c833c8243 0x190a0dec1bd034d 0x3540604c4189c6) (w 0x994089832c9887 0x311e1fb83e2988b 0x187a624c49d0135 0x12740304c4b97f6))) (q (q (w 0x313e2028370989b 0x314607180d7053d 0x60a1a2c34516d5 0xedc1b74b6b8c52) (w 0x314e06f806086df 0x1442088c1110a29 0x94c11c442f885e 0x1c244cb4c558412)) (q (w 0x25d2384c0570222 0x182a5e6c463179a 0xc1432e4c578406 0x109c066888e98b3) (w 0x33621585110a2a 0xae417a86df0d05 0x58c2b142f58556 0x111c24a85268dbf))))) (q (q (q (q (w 0x190c162892c98b7 0xb0c3224c5d8c8e 0x31742748a2d125a 0x101c071801c89d3) (w 0x233c49d8b7e98bf 0x7560ea8b8e96ff 0x193c2458415070d 0x2e3e0d285a4882b)) (q (w 0x12225bac86316e9 0x9bc31644898c22 0x180a631c58318c3 0xaa43d04c658406) (w 0xf0c1cb83c498cf 0x106020861a872f 0x2b2432940438086 0x22ca634c45b1593))) (q (q (w 0x313a635c71d0da2 0xd541b84c6d86aa 0x31c605f84ca98df 0x27ca639c35506e9) (w 0x16ac5024c7588a6 0x31de15a822c940b 0x187a63cc05b0955 0xaac1164c099812)) (q (w 0x31f605f82a098f7 0x158243ec87d1271 0x27ca0bcc56902f2 0x187a49cc56f0a6a) (w 0xf8426249f38ae6 0x320617188b298ff 0x22d2641c2a90c75 0x238448748b588d6)))) (q (q (q (w 0x99c522490f9276 0x17841788650990b 0x8244558c8085e3 0x321e12c8055056a) (w 0x167a644c4690c35 0x12bc31c83c70b52 0x32361b2846e9917 0x1232647c45313c1)) (q (w 0x324e3298c9181e6 0x250264ac5e10bf5 0x190a64bc7130efa 0x297c31c4c998b76) (w 0x3276229848b1937 0x1d1a64fc00900c1 0x11941b847478412 0x8f2650c4870902))) (q (q (w 0xbf432e4ca38412 0x1a3c1c28ab2994b 0x32a60ae8246994f 0x1202655c1a50b41) (w 0x4fc0b74cad893a 0x122624489a282df 0x300a657c2e318a9 0x2a0431c4cb18556)) (q (w 0x32d600380609967 0x3320eac1d51929 0xb043234c95984a 0x32e602d8048996f) (w 0xa2617c03f185d 0x10641e2495992b2 0x4e40de43c18782 0x6f62a48b8e8273))))))) (q (q (q (q (q (q (w 0x2f8a558c5451561 0x14d44c74b8f8ade 0x2b161a48ac4931f 0x267a3a9c3550ea5) (w 0x94c4fd499f84aa 0x21f62b8887c93f7 0xbd249cc5d31271 0x6427942f58576)) (q (w 0x8244cf44ef89de 0x267e12c8c8089e7 0x2b2a17ac2b505e9 0x440c54acb8c1a) (w 0x287618a8a1c97c7 0x32062d4859f0ed9 0x1972455c8ab1165 0x1b5c4ed4cbb8626))) (q (q (w 0x284430983850706 0x37c1694cbd88a6 0x33060b08246997f 0x2f6e0898bdb12f9) (w 0x13da4e2c68d1389 0x133426280d70806 0x67c14d4cc3859e 0x96416b8b32998b)) (q (w 0x332600b84f6998f 0x18e2665c103062d 0xfe41f24ccd97a6 0x128413a8c04999f) (w 0x334e1f0839099a3 0x12bc0ed84130bdd 0x238437686530c9e 0x335e4a18b6099ab)))) (q (q (q (w 0x249266cc4f90051 0x1dec32c4cdb8842 0x19544a18c8299bb 0x33860b0896c99bf) (w 0x29f2671c41707e9 0xc1c50c4ce584f2 0x33a62c2860a99cf 0x33ae3ac876b1201)) (q (w 0x17da297c11d0a5d 0x16145f145f78852 0x33b610f800c97c7 0x131a677c57d0ac5) (w 0xf6400e84d50162 0x2c1ee81a899e3 0x10741ab83e299e7 0x2e3c4f7849099eb))) (q (q (w 0x9d446849ef86fe 0x33de2ec864e91a3 0x69a67cc7350efe 0x197467dc54903ca) (w 0x276a67ecaad0b46 0x168a67fc2d704b6 0x132a67dc59f19f6 0x139400e4d0189ae)) (q (w 0x41c53c44e189c2 0x29e643c85a089cb 0x2cc2681cceb129d 0x247c3298c2503b6) (w 0x193c537851512f2 0x23843ac876b08a6 0x187c3b087290eae 0x34166108c829663))))) (q (q (q (q (w 0x341e42682e30fbd 0x185420284070909 0x342e28280289a13 0x217a0e4c1c9029d) (w 0x3436105826117f6 0x343e26d84d70039 0x159a688c5bb0b45 0x344e2bb838d871a)) (q (w 0x67468ac0b70039 0x188a68bc29b053a 0x32b25fdc45317f6 0x66414d4d1980b6) (w 0x7407f82c31a37 0x6d40d94d1d8186 0x6d61bf8a108367 0x28ba68fc4210ad1))) (q (q (w 0xfec2e84d218586 0x232c2d0889d039a 0xaf400e4d238c2a 0x13fc50c42bf857e) (w 0x349632d865d020e 0x18b20d0c1a10051 0xc4c3314d278af6 0x25b430b89289a53)) (q (w 0x1dea4b6c1650606 0x34b63288d2b981a 0x149a697c49b1231 0x1e8a5d9c5311766) (w 0x1e12132c26504ba 0x996132878904b6 0x161c24d826f0c61 0x29d61618a749a63)))) (q (q (q (w 0x34b2699c77d0ca5 0x22422aac2e30aaa 0x25d4448c4c5016e 0x22442634d2d88c6) (w 0x194c19385149123 0x244c47087290c46 0x34d63b787690ee6 0xc8419489270ca5)) (q (w 0x1ca419286528643 0x188c3ab876111c2 0xc8669a863d0642 0x187a192c1650495) (w 0x1972194c4531802 0x17a42f34c01860e 0xcec0fe8a5c8bcf 0x284252ec2750672))) (q (q (w 0x4ec0c34d3588a6 0x13f46784d37827e 0x34e620c839099e3 0x1b9a69dc76b0c71) (w 0x2cce1548b330cea 0x167a1a1c343079d 0x1afc3434d3d87c2 0x34fe21286088d7f)) (q (w 0xa726a0c44b0a61 0x99c1924d4385ee 0xc2418580289a8b 0x35262bf838c9a8f) (w 0x21762bf838b10b9 0x236242808d08f9 0x182126c1610499 0xa26a5c4830eca)))))) (q (q (q (q (q (w 0x5841274d4d862a 0x354635780aa9a9f 0x1d7436ec6dd0509 0x6fc0d44d538556) (w 0x40410c82a309ca 0x256e223895a9aab 0x121402588ef0459 0x2f3435d84ca91df)) (q (w 0x1b442444d5788c6 0x14d44e244898e22 0xff42018530938b 0x31fe2348c7e9ab3) (w 0x356e00c801b05a1 0xa8a6aec1e70635 0x2ab26afc10301fa 0x316a556c01d07b2))) (q (q (w 0xe9c2114c5b899e 0x118c1ba837307fa 0x28144164d61898a 0x358e419882f0ffe) (w 0x20d26b2c5030cb5 0x151430d4d678ca6 0x35ae4a686529ad3 0x35be41a8d6d9062)) (q (w 0x35946b8c2d50ad6 0x210c50288069ae7 0x14d44154d759092 0x161c1b94d77905a) (w 0x35ee6b9800b1af3 0x35f641c837f0fe5 0x211441e8cf9171d 0x161c1b84d7f90a6)))) (q (q (q (w 0x2c26283d11b03 0x360e6b98d7b08c6 0x20b44158b8f0fd9 0x20d45c8877d0e66) (w 0x35fc4254b91905e 0x161c5c84d7f8fee 0x35946c1841f037a 0x35cc6bd84631ad2)) (q (w 0xc845984d73843e 0x2cc630f88308643 0x35826bdc77d1226 0x35ec3284d618a06) (w 0x361630f883a9b07 0x361e42889e11015 0xf446c4c58506e1 0x20aa6c5c00b1ac2))) (q (q (w 0x360c6c6c82d0bc6 0x363e6c686509b07 0x35ba6c1cd831069 0x35cc16a856b1b16) (w 0x1fb41bf898e9b17 0x1ccc4c7c82d1056 0x194c6c9c77d1b23 0x160416a856b106a)) (q (w 0xfdc6b081bd0aea 0x2c6c5858106e2 0x35b46c34d739ae6 0x15ac6b084cb08a2) (w 0x358616782d506c2 0x35826c5c5030991 0x2c1ba80190182 0x236c6b98025000e))))) (q (q (q (q (w 0x3046c5831d0632 0xb3c1b98019076e 0x94005800706ea 0x1efa6b0cd73004e) (w 0x114c4024d8b88a6 0x25264a4861e9b2b 0x4fe2b4813f0c35 0x2f326cbc3b70901)) (q (w 0x1c1b880190182 0x946b98d610016 0x366e06980c09b33 0x118c0038bcd0902) (w 0x35846cc83b7004a 0x3fc2644d619ae6 0x2c1b94d73820e 0x11443218d629b33))) (q (q (w 0xa40f084cb0c0e 0x360a6b1c0070182 0x367e16a8d9d8ad6 0x35cc00c859f1ac5) (w 0x2c1b08375059e 0x358e6b08d99076a 0x13126ccc1e50b41 0xdd4167801916ba)) (q (w 0x2c0038d630c2a 0x2ac42c38d9c9ac7 0x132405e8029061e 0x18826cec1bd05aa) (w 0xc3c6b84da184ca 0x161c0838da38052 0xb3c1b983a71b3a 0x358e6b18d610016)))) (q (q (q (w 0xdc26cec3110051 0x366c00c8da59b2e 0x2c0038d570182 0x369e0118d6308c6) (w 0x369c6d4c5491b31 0x36ae15587c29b4f 0x36be3b68dad8c76 0x194c3bd876b1066)) (q (w 0x36ce3b688329b63 0x25d26dac2430c5d 0x27ba6dbc10701fe 0x369c01449ef80ce) (w 0x369e6b08d631b6e 0x2a0a6dcc21f1ad1 0x36dc6d14dbb856a 0x368e6d38d631ac2))) (q (q (w 0x18ec6dec2b50fb1 0x36fe329877b0ed6 0x160c419876d106a 0x192c17c82d51b46) (w 0xa41878d570516 0x369c6b08d631b6e 0x358c6db80291b52 0xd3c1b9428b9ac2)) (q (w 0xff43034d61874e 0xed41fe83769ac7 0xddc00487509b47 0x1db431d475186e6) (w 0x20cc3b686389b4f 0x194c3bd8da98ed6 0x368c3034dc1906a 0x114c6ba4dc383c2))))))))) (q (q (q (q (q (q (q (q (w 0x1d626bac807109e 0x35d46d4c61f1b52 0x1ffa6e2c3610ad6 0x9443d6882b197a) (w 0x371e30d862f040e 0x11c6e383550019 0xc4c6e2857b1aee 0x1d441db88a305aa)) (q (w 0xd5430d4dc58046 0xec6cd4dc9801a 0x8c2bf87509b37 0x161c16a856b1b06) (w 0x132c3a88dc31b8a 0x8c167828b1146 0xdfc69a4d838c86 0x140c45184c49b87))) (q (q (w 0x372e16780291b8b 0x35ba6e6c2cf1149 0x372c6e687510b0e 0xb3c6b982d50ad6) (w 0x2eaa3a8c28b1b06 0x20d4329877d1226 0x1ed412987e09757 0xa546e44d8390b2)) (q (w 0xa2c45184cb017e 0x1d463a88dcb859e 0x132c6e6c0bf0019 0xd446d24dcf9146) (w 0x366c23184c507ee 0x36963a88d5701fe 0x37461da83fd0891 0x1f0c419876d1aa5)))) (q (q (q (w 0x1e4a6e9c0a31436 0x1eb4416882b13de 0x374a4f7c82f0fda 0xb540f083130c0e) (w 0x140c27d8dd10052 0x1d446ab80ff1b4a 0x374e6e886069b4b 0x1d7c39a898f1069)) (q (w 0x1d26eac8310c3e 0x1aec2624dd7807e 0x376e28d86069bb3 0xb542b585831add) (w 0x95c3d64ddd9b4a 0x378601c800c9bbf 0x36946ee8db11069 0x326d2c64305aa))) (q (q (w 0x118c6e44db186a2 0xa2c6ab80bf052a 0xc5a3a8c7511b4a 0x90c0504da5804e) (w 0xa9c14240a18136 0x2e3c3ef4dc98416 0x726eec7d10fb6 0x378e02e82cd039e)) (q (w 0xa163e5820b0509 0x37963e285d90f91 0x212410585ab1aa5 0x108a6f3c7cb1086) (w 0x82c6a94de9889e 0x31c62358c709aa7 0x13126f5c029083e 0x33ea6f6c8b51b62))))) (q (q (q (q (w 0x6c67d4def9576 0x13145558c731be3 0x35cc6f780291146 0x33ac3ec4d73859e) (w 0x20c430f87c31066 0xc14321858719d7 0x5f46f14df38ad6 0x7940f382ff0496)) (q (w 0x1e4a6f1c03903c2 0x18846fac7ad04ba 0x1df46b34df79226 0x378c4188df71acf) (w 0x120432182d50ad6 0x34646f9858708c6 0x185c1ec800d076e 0x36646f7886316ea))) (q (q (w 0xa2c3a88d7308c6 0x2ddc6cd8d969bc7 0x37ce23184c5098e 0x2dd65ba8df106e1) (w 0x30400c8c6f0b3d 0x118c5a38b770996 0xa2c3a88d731b6e 0x366c6cb8b749be3)) (q (w 0x37c40048029179a 0x1d446b98db708c6 0xa25bacde30516 0x11ac2634aab9556) (w 0x326b9c0ff001a 0xa5c2654d9790c6 0x378e2cf85a30c2a 0x326e5cdcb16e9)))) (q (q (q (w 0xa2c6f8cc7f116a 0x14326fbcb750ea2 0x3464240805d1766 0x378c5bb83b7076a) (w 0x9c17c830f1b2e 0x118c5ba87510516 0x365e6fb8dcb1b6e 0xa2c5a38b771bc5)) (q (w 0x37dc6cb8deb0ea2 0xa2e6e58db716ea 0x35e06b80ff0181 0x1dac3a8c6391065) (w 0x35d46d08b478eb2 0x181c04d8dc71b66 0x1ec07080dd1aee 0x13dc2b481e1060a))) (q (q (w 0x13ec4928029143a 0x15ac26681070a06 0x2406b846905aa 0x23846c7883480f7) (w 0x36cc04dc6390ed2 0x2024647884e81c3 0x2406b84cc96eb 0x259c23482cf1aeb)) (q (w 0x38607088329b1f 0x1ec6b785810af6 0xb3c16a83610ad6 0x31cc4b38da31ac2) (w 0x100c1bb83b9076e 0x323c418407b8516 0x28744f44c8f8ffe 0x11a400580090a06)))))) (q (q (q (q (q (w 0xc726b7cd711ac3 0x1434013831911b6 0x41c6b08d6f1b2f 0x35c03d84d3099a) (w 0xddc0048469076e 0x100c167896718e6 0x1aec266407b8516 0x20c206bc02501fe)) (q (w 0x7843038d619b52 0x35be28181070052 0x24005835513d1 0x35bc01483131b02) (w 0x196c08385031ba2 0x133c23184030ad6 0x35be145807b09b2 0x35fa6d0c0270639))) (q (q (w 0x5942b4409b8136 0x36de6b78d709aff 0xdc26e3c0490019 0x35d62318b771aea) (w 0x161c145840300f6 0x365c6db4dcb9b6e 0x11d46b78dcb020e 0x1ee145807b099e)) (q (w 0x35be2018d7506ed 0x35d63e189010fb1 0x122622c2b51889 0x1226cbc617097e) (w 0x40c07f800d043a 0x2a326e5cb4b1b6f 0x2a360cd80290a92 0x37bc0068db51b2d)))) (q (q (q (w 0x2a1458480291b32 0x1f0a6cbcdcb1ae2 0x36d63ac876b13aa 0x1f343db894b10a5) (w 0x2cc43ab88e11b6a 0x365c2c384d90ad6 0x11ec68783690cb6 0xedc1da8d8f08c6)) (q (w 0xa2c2018b5b1ade 0x2c5554b3180f6 0x2aae201896718e6 0x60a6b7c1071159) (w 0x4e40dd8243048a 0x3439585a30092 0xdc41dc8d6f063a 0x11ec25d84b70806))) (q (q (w 0x41c5558d0f151a 0xa2c59884b91bde 0x1ee03d886300f6 0x1fdc41e8b8f1095) (w 0x946d04139908a 0xc7626a801c8487 0x202c3f28bdb0f3d 0x27543e544b79052)) (q (w 0x2a3625c859e908b 0x16821b7c47506dd 0x259c1454aab833a 0x35be6e682a09663) (w 0x358401485031509 0xc44187856b0b0a 0x100c5ad8371076a 0xa2c598807b09b2))))) (q (q (q (q (w 0x35e08380d6876b 0x1f944298c450f3d 0x2846b6882910a2 0x136c16a830b0246) (w 0x2eaa050c4d9099e 0x12403c8a7d04a2 0x2aec0068123097e 0x214616a80e10046)) (q (w 0xc6c08180bd1b8d 0x2aac2a4861710a2 0x118c16a80a101c2 0x13642678d0f09b6) (w 0x152430b8d6e8143 0xb54070819d1556 0x28468782bd09b2 0x15ac1b883b90afe))) (q (q (w 0x362423d836f00f6 0xa2c59883b50806 0xa428184228143 0xdbe187831101c3) (w 0xd441a78da31ae2 0x16921dac07b0142 0x25dc3ec4851833a 0xa420d865a950b)) (q (w 0x35c6cf830f06de 0x1ec1a8834f08d2 0x186a1b7c0a10af2 0xdba555c4cd052a) (w 0xa2c1da8d0f10a2 0x2841aa835100f6 0x2cc618788ac86df 0x323a070c30f01c1)))) (q (q (q (w 0x31161b08b5b8ad6 0xda422780e11b81 0xdbc1da84cf09b2 0xd44145840305aa) (w 0x11a443180d7069e 0xdc2050c07b0142 0x165441540e18b02 0x1dc439c882d105e)) (q (w 0x3604050436f9aee 0x194a1dac28b0806 0x2cc45554d6d93a2 0x161c1bb4aab88d2) (w 0xa2c6b8c4031adf 0x160c0504d818142 0x2aac2be809a9b1f 0x13641b48d8f1b66))) (q (q (w 0x28414582d51b02 0x11a406b835506a2 0x1ee03d83b510c6 0x26e41c85e31081) (w 0x26c2ec85d5106d 0x28616b87d88137 0x1aea06bc07b0cb9 0xa2e2628df3004a)) (q (w 0x181a1dac4cf12cd 0x13644b34aab83f6 0x1f1c16e87dc9b03 0x1d7c39a898e9b1f) (w 0x100c2624d978c3e 0x1f0a6cfcb7706e2 0x36343274abf957e 0x368e3ab88e11b43))))))) (q (q (q (q (q (q (w 0x372e4188dc18c3e 0x23846f1cabf0ca5 0x37ce30f8def8eae 0x15e46e54df79062) (w 0x35c6e5c56b106a 0x37ee0b6824e9bf3 0x1e9a6fec1011b35 0x363c3294dff85d6)) (q (w 0x380e02e800c9c03 0x32702c03d0019 0x37f42654e079612 0x381c00e4e09898a) (w 0x382e701801c9c0f 0x2ee05880bb1c0d 0x9c0fc8ddb1ba5 0x1c2d181a70902))) (q (q (w 0x367c2658e091546 0x6400d83f706e6 0xdce6fc8d890b0a 0xdcc6c4c4031b11) (w 0x15240d085a086e7 0x374e15582869b3f 0x185423182cf0b3d 0x1e821b9cdf906e6)) (q (w 0x33626edc7bb05c6 0x35ec3274cd989fa 0x355c6fe84809af7 0x15ac6b0428b8516) (w 0x26c6bd4df986e6 0x58c2b44d7b906a 0x93c1368dd69bfb 0x20ca6ebc161048e)))) (q (q (q (w 0x187c3ac876b1b5a 0x118c5ad4e0d9b66 0x15045bb859e96b7 0x65c2d04e0f8afe) (w 0x384e4ea87c89c23 0x48a6dacdb50c3d 0x3856624809d04e6 0x214c70bc5d913d9)) (q (w 0x20c46da884b107a 0x367c0064e198ad6 0x168c01381a69c37 0x383c06b8e189c3b) (w 0x1eb21b9c3731bf2 0x20d443ac7c310ea 0xdcc6c086429bf3 0x360616b87d286e7))) (q (q (w 0x3245cc8b90c41 0x1c72707c0291562 0x36043d34e198422 0xcf413987429b03) (w 0x1544a447438672 0x30fe06f8c3e9c3f 0x38863d2897b0f5d 0x72348c0d50d21)) (q (w 0x268c3ca4e119c22 0x27de06a89f69c47 0x73a589cb130fbd 0xf7c2cf41f383e6) (w 0xcec0c0833c9c4b 0x132407a852c8303 0x114c405433b89fa 0x1f1416e87da9c4f))))) (q (q (q (q (w 0x361e7138d869c53 0x3258ecb1d0f9d 0x178c714403f807e 0x200a714c6531b1e) (w 0x26844004e2b9342 0x23843278e2b0bc6 0x38ae3ac875711ca 0x201c2f1853518e9)) (q (w 0x361430f88430fea 0x22c12748079c56 0x2c4c3274c75848e 0x24043ef4d8596c2) (w 0x18e451385ab0f92 0x335c4804a278c7a 0x1aec0128d9a99af 0x366e2318e091aae))) (q (q (w 0xdca715cd7906e5 0x2ddc7044e2d8b0e 0xed42318e2d1c5f 0xdcc71584971732) (w 0x118c7048480876b 0x1c70e80469c63 0x132c5a28aa30a1a 0x6c2018463098a)) (q (w 0x38b45bb83710032 0xed61da8e2b01ae 0xed2285c0270a15 0x13221b9c3730afa) (w 0xa21dac0bd09fa 0xb8c3ec4e1d97e6 0x38b655089f49c57 0x29a2719c1a50545)))) (q (q (q (w 0xb8c3d74e35856a 0x341c3d94e378fb6 0x2d6e1b08b5a9a0f 0x1c7471cc2090f59) (w 0x7a271dc6210eb2 0x165c534417382e6 0x35e45ad45978b56 0x2fc7164a6988c6)) (q (w 0x29a41b98c451aae 0x35e6110861a96b7 0x15045348e2d801a 0xa8a71ecb5b06e6) (w 0x39060148e3f817a 0x2fcc71e821f034a 0xdcc03d8b5b1366 0x131c1fb8d1496b7))) (q (q (w 0x201c6c34d15898a 0x361e51e8dce900f 0x38f61b98a691bda 0x36cc419836f1b4d) (w 0x20cc320862086df 0x5040c182511b66 0x16241dc856b0c36 0xb0c0e28831029a)) (q (w 0x34540cc829b054a 0x26c3274141843e 0x2384721c8350773 0xdb46474e458ed2) (w 0xa9414d8199003a 0xd844198e451b4e 0x16242b58643043e 0x50451e84cb016e)))))) (q (q (q (q (q (w 0x1ec5ad8e3d01ae 0x37520a0c37314d2 0x161406b8b5b0ad6 0x221c2d041418282) (w 0x221e448819d116a 0x2d6e0a08a6906e6 0x88405f8c0b1bd5 0x4140244e3d8a0a)) (q (w 0x38ce10f8e329c8f 0x392626582910b49 0x37c0068e471bd5 0xa8c0ce81a3003a) (w 0x39242618e33112a 0x130c44a829c9bd7 0x292610f8a489c8f 0x27e630b84c313f1))) (q (q (w 0x130c7194e4b9b9e 0x2d6c7238e4d837a 0x373c0a0807b06e6 0xdcc0a08b5b1c9a) (w 0xfdc6f54e4780f6 0x39347238e4b1c92 0x29a41b9807b16b6 0x27e471641418282)) (q (w 0x1ec1b98e4d14d2 0x1ec1b98e4d1b9e 0x221e5348373110e 0x2d6e6c8877d1b41) (w 0x16042ba8da1906a 0x391431c4deb8ad6 0x15a4722cdb31066 0x67c0a280290842)))) (q (q (q (w 0x361c10f8a530536 0x391e51e8b451bd6 0x3410f8cc50051 0x31c45a28e470a06) (w 0x87c68d4cc5947a 0x192c6628ded1a2a 0x504534837300f6 0x37ac0a04cc5910e)) (q (w 0x369c4194d1b910e 0x26c327877b0ed6 0x361c6b48d1b106a 0x28f4265828f054a) (w 0xdcc5348cc5110e 0x193a68dc07b0cba 0x263a6c3c09b1b26 0x364e417883519f2))) (q (q (w 0xdba68dc6431a35 0xfdc6b482c301c2 0x37b468a88c1078e 0x33141528d1b098a) (w 0x5045348373110e 0x5066b1801c81c3 0xa3c14c8173039e 0x6540a0417383f2)) (q (w 0x1f744a087b08283 0x38dc2f188e106df 0x18845d58af50eae 0xfde41a88311b06) (w 0x221e0fc816103d1 0xfdc30383fd057d 0x5cc0a0829b110e 0x2dc03d856b03f2))))) (q (q (q (q (w 0xd542cf84690996 0x13e401480e106a2 0x3841a88469168a 0x5ce20d86068283) (w 0x5cc1b581ff0039 0x15ac2868361100e 0x2d141aa859f016e 0x3841a884690996)) (q (w 0x5062bc85850282 0x20dc1fbc45312f5 0x25043d648039006 0x2384460c7d9100f) (w 0x15ac6bd4a698eae 0x3841a883550b3e 0x6540f94bab8282 0xdbc4ce8d0683e7))) (q (q (w 0x5f419c4cc58ca6 0x1d0c27c802903e6 0x59468f417d83fa 0x187c3ab88e1198a) (w 0x6540f881e883e7 0x20c40f9802902c6 0x1ec2b5817d106a 0x2dc1b5801d06aa)) (q (w 0x23846bf8cc482fb 0xafc31d88350ed2 0xd541a7817d054a 0x323c1b588331b66) (w 0x5045d5856b06c2 0x167c23484cb168a 0x35c070835106aa 0x5f6161864a8283)))) (q (q (q (w 0x187a0f9c8030fe1 0x11a4500883114d2 0x15ac32582c1106a 0x1974070814106aa) (w 0x38a4327414180f6 0x34462181809007 0x20d20c0c0091546 0x1ec0c0856b1bee)) (q (w 0x11a42658141168a 0x1f0a0a0c0e106a2 0x19740a040a18142 0xd4423484c500f6) (w 0x178c1b7414181c2 0x287c01441818c9e 0x15ac6d04bab8a06 0x167c2348b451756))) (q (q (w 0x1604070835106aa 0x2a8a68ac1410aea 0x38c431484cb0d22 0xddc00c8b5c9a37) (w 0x200a5aec5811a36 0x197441a8d910efa 0x2d742ba85810ad6 0x5041aa859f1a2a)) (q (w 0x384004846906a2 0x38d43ec414180f6 0x1dac419882f105a 0x331441a48038ef6) (w 0x2804401c80316bb 0x1ecc27987989a2b 0x17544174d1b900a 0x20b42ea89ce9ac7)))))))) (q (q (q (q (q (q (q (w 0x36cc41a882f1066 0x5041aa859f139f 0x1ec32e80e106a2 0x35ee6ee87dc8283) (w 0x310a6bfc4fd0051 0x132c5a2861b051e 0x5042624d918c96 0x11a41a883551b22)) (q (w 0xa8a070c0e10012 0x2eda0a0c21f0332 0x343c6c8c141112a 0xdcc20183750976) (w 0x218c6d0c0e100f6 0x15ac2bc8dd49b4f 0x36866d083691b4e 0x20c430f88f91065))) (q (q (w 0x22bc0ca829f054a 0x343c26c856b1b42 0x358403d80e10976 0x38426c8da70ad6) (w 0x1dac6ba88329b43 0x37445558cea9bbb 0x15ac6e58503115e 0x38426c8da1099e)) (q (w 0x15ac26c8d611b4e 0x33ae6228da701c2 0x36441b94da18b06 0x168c0ce83729b4f) (w 0x372e07084b910c6 0x38425d807b1b4d 0x364e6c9882a9b4f 0xda46d0856b1b96)))) (q (q (q (w 0x15f40708d0f1b4e 0x3842018d6f19d6 0x26ec4174ceb99d6 0x33ae06b8cea9adf) (w 0x36426d0c2bf053d 0x169668785a5097e 0x185c2a48dcd176d 0x1696687819d0b4a)) (q (w 0x5045db82211b61 0x36240704d91899a 0xda44318dd49b13 0x35826c4c56b1b12) (w 0x16241b483730b4a 0x136403d856b1b12 0x35d206bc0d701c2 0x160c06b45898ed6))) (q (q (w 0x16940ce888881af 0x136403d8e451a1e 0x364a2d2c0e101ae 0xd441aa83690b3e) (w 0x35c2b585a506e6 0x35e675807b0cbe 0x169630c84bd176d 0x1f82552caa51639)) (q (w 0x35c6224d89856a 0x35c6b880e09b27 0x36cc43440d79b26 0x135400e88511062) (w 0x15dc2348cc316ea 0xb3c639837706ea 0x35c67583610ad6 0x35a167c0e10806))))) (q (q (q (q (w 0x21446b043778af2 0xd5455348698ad6 0x133405f837710d2 0x35c67580e11a1e) (w 0x36421aac2cf08c6 0x118c6878355097e 0x384675807b059e 0x15ac2bc8d6080f7)) (q (w 0x35c03d837310c6 0x1ec26c8c4480f7 0x2f4266407b81c2 0x1ea070c4690052) (w 0x332203dc0d70afa 0xf6c01442cf8036 0xdce2f189f086ab 0x32521bbcbb71a1d))) (q (q (w 0x343c31e8515035a 0x6b6329864f03b6 0x11f2434c2b90c79 0x134418e49f1899e) (w 0x2a9e4708650863b 0x13da5bac6190545 0x343c18e80e307f2 0x22d45db829d099a)) (q (w 0xf5400e4c45817e 0x11a426384c5016e 0x31f61108c7c98e7 0x87c15181e9117d) (w 0xa541ed84cc917f 0x325652f897687b7 0x25d2661c0b705a5 0x343c5e64cc99a1e)))) (q (q (q (w 0x350e10c8d4299d7 0x38da6b0c09b0ca1 0x194c3278d070bb2 0x18642cd82a09a0f) (w 0x33b26b8c8910992 0xafc6a14ced98fa 0xe841f684369b23 0xe863398705073e)) (q (w 0x3221bc5370ab1 0x13f41ad455980de 0x136451d4705804a 0x34408f4d9388c6) (w 0x4744ad40d181ea 0x369e5fb863c92b7 0x27c6231849513e1 0x1cfa6d8c3f10c71))) (q (q (w 0x16c006473f8a8e 0xdb426b84089b97 0x10262de83d90886 0xa2696cd0f1a59) (w 0x31126e8c2f905f6 0x87c55a4c458442 0x151c69e4ab58a92 0x375655a800d1a7b)) (q (w 0x37ae3de89010fa1 0x37de2a383e10e5d 0x38a6139811d0681 0x66e0a6819b039d) (w 0x38962a48e251b3d 0x187c3ab893b07ed 0x20ac3f687ff1c8f 0x20c42c2856b1c93)))))) (q (q (q (q (q (w 0x3936231847c9c97 0xbdc68bc2bf1a2d 0x2efc53b4e4f8432 0x1d0a06bc0d716ee) (w 0xf6468085a30522 0x25dc3eb42918b7a 0x39460798a388e87 0x1d0e3a18b810d1e)) (q (w 0xafc19b809717fd 0xa4472684ab04e6 0x25e23185850406 0x2cac0408083045d) (w 0x19b435288b70256 0x117c34486930aba 0x3cc1d0860d0c22 0x24bc4bd837b0bda))) (q (q (w 0x238449d8b7f0ca6 0x1d5c36386fb0e6a 0x28e430f87590ebe 0x1fb4415850f06fe) (w 0x98453888728107 0x1f643a18611056a 0x118c06b809712f6 0x24bc49d86c71226)) (q (w 0x1dac3b08729035a 0x20ac32785ed0eb2 0x1d5c470865305aa 0x392c041881d0c3e) (w 0x15ac2c287ed0be2 0x2cbc6e940979066 0x6c44bd8a390c22 0x2b8c35882ad0c76)))) (q (q (q (w 0x10ac04b87c305da 0x1ca451b8653125e 0x1dac36d88e11276 0x1d643ab87611226) (w 0x20cc041881d0c3e 0x15ac256882b0fda 0x2efa041c5850be2 0x16fc53b83e11a1e)) (q (w 0x2ad42318dd5001a 0x35e10d8ca8812f 0x2d6a041c0831061 0x20e04185850ad6) (w 0x190a079c20b0f81 0x15ac72485bb09b2 0x20e41880830b0a 0x20c2c2856b1b2d))) (q (q (w 0xbe419e40839062 0x29dc55d412b857e 0x6c622987a6835b 0x284c06a8d5717fd) (w 0x25cc64c8643125a 0x266c264429189b2 0x82c34a42ad898a 0xbe60f2829c85db)) (q (w 0x38921d0c21f0541 0xb6c05646a594ee 0x85c0968283050e 0xfd42d140018002) (w 0x20c41a40ad8c0e 0x1e24480879c8107 0x385c415412d8f0e 0x20c418856b105e))))) (q (q (q (q (w 0x85e3978d2c8107 0x32b2041c0831069 0x5740c143f588c6 0x266e24e847c8e87) (w 0xce2538cad315cd 0x1912571c89f03fa 0x31f2573c4dd1136 0x114c5384b2f833a)) (q (w 0x2efe44e864696b7 0x20ba654c87909be 0x98457a4cad99ee 0x1ae45834dd38fb2) (w 0xfd602f83f48d73 0x20c6eac4fb0cb5 0x1f5c48087c09c2f 0x33f61ec8cfc9c93))) (q (q (w 0x392e6138d0b0cbd 0x394e1888d650051 0x19726f5cdeb0fed 0x72729ca1f1ca6) (w 0x16243ac4cfd99fa 0x197272bc6211cab 0x30066008a199432 0x300239fc4690e7d)) (q (w 0x151c0064c019aca 0x396e45d865c9cb3 0x396a72ece530105 0x8ec3d64e5f8a06) (w 0x65c00c8cfc9cc3 0x7e430380ad0892 0x196c28185050052 0x20c72e85851c2e)))) (q (q (q (w 0x33f632d8082815b 0x1d643b588730f75 0x385e3ac876b0eba 0xa272ec61f1066) (w 0x15ac72e4e639976 0x2b605685bb0b52 0x39961878ab50019 0x2b60418e530159)) (q (w 0x20a733c273067d 0x212056c0ad1802 0x395430f4e698226 0x39b6419856b1cd7) (w 0x1f143de8d8b12f5 0x1f9c22982ec9cdf 0x20ac1fb87fe9ce3 0x35dc7378e711ce7))) (q (q (w 0x187c3ab893b015a 0x161473682910ad6 0x1edc734879c9cdb 0x1e4a737c7e3104e) (w 0x1f6440e87ad1cd2 0x157411b86949ceb 0x21be437855c846f 0x1fb21bbc4bb06ed)) (q (w 0x397c7364e779ce6 0x20b2736c08319fa 0xdec45b4e79815a 0x16143f64e7b9472) (w 0x307473d87ac9cfb 0x270c1bf85e50aba 0x1d5c49d875f0e6a 0x20ac2b58e7d0c3e))))))) (q (q (q (q (q (q (w 0x39b40568d771cf2 0x3262056c8310106 0x17960f28d110972 0xdda10bc3df042d) (w 0x25c71e89c38442 0x133204bc8af061e 0x11ac6224e3d87f2 0x39b6188800d188b)) (q (w 0x198a330c3050cc1 0x84467f4e7981fe 0x1cbe1ef872e99ff 0xbb22cac5350b29) (w 0x33c42624e7b8a6a 0x21f43e34cf1863a 0x21f63e287c90f7a 0x369273ec2610fb1))) (q (q (w 0x28fc3254da5804a 0x3a0622987fe9cff 0x1eec3d08e690f0d 0x3a0417647878f82) (w 0x187c3ab8d770f86 0x3a0645987969cd3 0x2102741c01907c9 0x210641c8d951cf6)) (q (w 0xaa464182d70db9 0x363441a46dd8422 0x1fc42f187f89cf7 0x37fe6ff87be9d0b) (w 0x1c02743ccd70fb1 0x129456e4e898e2e 0x3a362c18cfc9d17 0x118c267849708f9)))) (q (q (q (w 0x26c2e988469d1f 0x3a4e24d862e9d23 0x174274ac5d91069 0x3a544174e97880e) (w 0x212c2ec88529d2b 0x1fb457788349d33 0x1df274dc82f0ffe 0x2e563278cf9172a)) (q (w 0x20bc3f688351d2a 0x161c32d8e8d0ad6 0x1a3434c4cf999fa 0x1c7e38f8c548d1b) (w 0x24fa67cccf91055 0x129c56e493f88a6 0x1e4c16e8b3895bb 0x1f0c41a87ff103a))) (q (q (w 0x3e44924b398fb2 0xab2121c3410486 0x23ac46184010676 0xab64c984d3161e) (w 0xd6c26484170a59 0x182a587c0d501b6 0x33e4316460b87fe 0x182e203860a99fb)) (q (w 0x3a364198e871069 0x9e43184e9d8f86 0x3a7413a8cfc9d3f 0x2b4e569877a99fb) (w 0x34ca74ec45316c2 0x97c02a8b7196e2 0x2d6e5ad88529d43 0x1e2267ec65b19f9))))) (q (q (q (q (w 0x299a751c25304aa 0x7240a783410396 0x80c0c5818d026e 0xdfc5f288b2826f) (w 0x128425287ed0f26 0x299e32d88349167 0xeee1bc84250775 0x263610882591319)) (q (w 0x2f96154820b1d41 0x1b74141802f1825 0x1da436c82a905ae 0x129431a46d99906) (w 0x304e372898c8dbb 0x3a963c482d70f09 0x35d2753c0dd0211 0x2bac5aa4a039406))) (q (q (w 0x9e43164aeb85ba 0x15412f86ca96ab 0x2f92365c2a70416 0x16a43014be585ba) (w 0x1dbc1958c8303d6 0x3aa616e82a90dd2 0x1d1a755c4a51d3d 0x37fc3c6894b136e)) (q (w 0x33926ffc80b0f4e 0x9544554ce5894e 0x24ac4bf48ab80aa 0xa9c4554ead93aa) (w 0x1e12757ca4f0f26 0x24863d387ab1242 0x24847578bc90475 0x1e8c5e487469243)))) (q (q (q (w 0x1d1a490c9210f12 0x1df2372cb530dca 0x7fc3014b039606 0x3abe26f889f125a) (w 0x107420b817f077d 0x13241ad84a912be 0x354316862b06ea 0x191c49685c508d2)) (q (w 0x33e475786431476 0x714301417f99fa 0x33e45aa817e882f 0x14b421f835a82ff) (w 0x28ac49680db01aa 0x5fc26989930c86 0x32620bfccfd12ca 0x129c315435b9d5e))) (q (q (w 0x33e41ad817e92bf 0x196c59c417f99fa 0x2b8c12181849d5f 0x72c26e88eb04ea) (w 0x3abc44f8961038e 0x2d5432d8cfd19f2 0x9d4515424399f2 0x191c0e6817f0b9a)) (q (w 0x33f467c862d0c86 0x2c3c16542438486 0x190c0e682ad1456 0x90a156c4d31326) (w 0x33f467c82ad18c2 0x8445e4898c8487 0x1e7c3f28e270f72 0x26343d347cf8f9e)))))) (q (q (q (q (q (w 0x1eba571c7d30f1a 0x2b943cc4b0f9c46 0x35dc38e4ae59b2a 0x90c58f8b389c47) (w 0x33e44af865b19fa 0x1ffc57787ec92bf 0x299c4af882f1056 0xf7c225495f82fe)) (q (w 0x18ac264852d0942 0x28ac43c80d501b6 0x2c7c26989930c86 0x33f40bf824312be) (w 0x17b432b417f99f2 0x176c435424385ca 0x17740a9855a8caf 0x257e086851482a7))) (q (q (w 0xb6e16d810d0659 0xcb61058bd313a9 0x311a533c1cd18bd 0xa3c4fb4bd386a2) (w 0x27de0138cf2851f 0x3932623c4210721 0xc7c7514c5f89b2 0x2a9613e8aa499e7)) (q (w 0x3402557c549155d 0x119c65c4cfd88c6 0x34062a289949973 0x2cc268cc4671a31) (w 0x15347484b31820e 0x6b600b81ac9c9b 0x32c21fac4db07e9 0x41c6b94cb18416)))) (q (q (q (w 0x366e23d8d9a9ae7 0x35520a9c53902a5 0x6946914d558046 0x4fe2a2813e9a47) (w 0x23626ebc0231bad 0x125c5ce48d9870a 0x31668e80c4973b 0x385238fc2530e3d)) (q (w 0x19346624d1d893a 0xa2e145847c998b 0x33d236cc2110db1 0x7942d38d9907f6) (w 0x41c49285690052 0x13ec2a084ff0cba 0x17c47264cf58cb6 0x35560838d549c2b))) (q (q (w 0x312455c2091155 0x4468e40c5800e 0xa2e231828a9a3b 0x3a822f4c5e90d09) (w 0x15c2384685856a 0x3a462ec8a709c9b 0x20c2750c119067d 0x160c301417f82fe)) (q (w 0x3ac6229832c9d5f 0x24825aac58316a9 0xbb436287411d4a 0x94463182a70416) (w 0x24862c084530c5a 0x1e4c38886c70e81 0x82c15389211cee 0xc4c46b87a29243))))) (q (q (q (q (w 0xa43c484530cba 0x2d5428285031242 0x290a490c17f0ffe 0x82c63187cf1606) (w 0x1f8c74e88528f9f 0x24845aa87ce9607 0x31823e7c7c30ffe 0x12a431749218b0e)) (q (w 0x1e4a74ec26f1242 0x1ffc752c7d90d96 0x3ad65f087ec9d67 0x3acc4178a57103a) (w 0x36123e7c7cf0ffe 0x3ec5284ad395a6 0x161c55c850d020a 0x20d2528c4a70022))) (q (q (w 0x1f3c3e14ad395a6 0x140c2828a188f9f 0x37fe6318dfe9d67 0x3ade3cf89a30f71) (w 0x3acc6ff8eb11065 0x41c750496592ca 0x80c2c18a870a1a 0x30126ffc2771d66)) (q (w 0x3a8613b8c05894e 0x82c7588dc30fed 0x1f0c6ff89649b87 0x3ac474c8b5a92cb) (w 0x38545388eb696b7 0x1c743888e9d15ca 0x82c2298b5b163e 0x2b965288dc294e3)))) (q (q (q (w 0xfdc1dc8a510ff1 0x1a5c38e877d0e22 0x82c5388ae5163e 0x1ffc2298eb312ca) (w 0x1f3e0bf87cf0f86 0x20aa4b2ca570fdd 0x16ec54647cf8f9e 0x29c62998d771932)) (q (w 0x300c36683ed0db1 0x2da42d487091406 0x1f643d68d9904a6 0x183c30685331aee) (w 0x1b6615585390a6e 0x280e3048a250c05 0xc4c41986d91039 0x29c43e180290cba))) (q (q (w 0x1b663ff85050a06 0x3a944178a571d69 0x1ffc36c87c3103a 0x289658f8d768db3) (w 0x140c2828a190db1 0x35dc2c1835a8db3 0x3a6a1adc6d91d1a 0x1b641ad8b3914a2)) (q (w 0x3ab43c9435b8f86 0xaac5304a199066 0x29444198e7714e3 0x1f0c36c87ff1432) (w 0x1f3c415835b144a 0x335c404435b82fe 0x3aba36cc7d31016 0x1d043c947cf83f2)))))))))) (q (q (q (q (q (q (w 0x2d843fc4a198fb2 0x111c3004a258fa2 0x16a45128ad30b02 0x1da43bd83f70eba) (w 0x1c0434a871d0e2e 0x2896229820b1606 0x29463f287410f3d 0x2342512ca250db1)) (q (w 0x4de2c18275026e 0x39da546c5830db9 0x114c569c7010e2e 0x28943ff820b19a2) (w 0x35f474887f895cb 0x82c2298a1106fe 0xcfc492818a9423 0x1284009802903ee))) (q (q (w 0x1b7413a86330a3a 0x14742c38a108a3b 0x13ec51287ff15ca 0x5fc1ad84fd09f2) (w 0x1b762508bbc8a3b 0x1f443fc8e850ca9 0x1c7438b877b07ee 0x1ffc36e84530e02)) (q (w 0xb2c06d820b0b76 0x134c3238643039a 0x33944908ae2944b 0x1f9c2b7869895c7) (w 0x1df4369873315c6 0x201416e85d90cb2 0x346a3f3c7d31016 0x24845288aa51236)))) (q (q (q (w 0x1b143bd820b19ca 0x1f9c10586950e3a 0x1f9c50887e708a6 0xb2c06d80df144a) (w 0x190c32381cd054a 0xccc31747e789a6 0x201625085310667 0x1c0438b83f70fd9)) (q (w 0x10043ff880508a6 0x190c32387e711d6 0x13ec105851d09a6 0x14763e1817f06b6) (w 0x20aa3f3c5831d3d 0x15545f6451d8a3a 0x3aa43a686d30aab 0x183c41987d917ca))) (q (q (w 0x1604319883504a2 0x2754419474d8942 0x20d46c2877b0ed6 0x1d3627d86d90e9a) (w 0x20d455f893f0fd9 0x1b6627d86d90e9a 0x20fc3ed8cd71079 0x286236cc4fb0db2)) (q (w 0x19543be86c914ae 0x20d436e8e950fb2 0x1b7664c8d768cab 0x183441789dd0fd9) (w 0x20d43ff86550e9b 0x295c6a046558c1e 0x1b243a08795094a 0x20fc3ed8d850efa))))) (q (q (q (q (w 0x36c36e86551002 0xa940e68a2b0596 0x1b6426989930c86 0x195630784fb09f2) (w 0x1b66250827517a9 0x4de5468013026d 0x20ac41a86d90e9a 0x14743e184fb0caa)) (q (w 0x19720bfc17f06b6 0x5fc418435b8bca 0x1796136824c8a3b 0x3154245815510d9) (w 0x55643f893b05c2 0x263232ac1131619 0x1e4c3d689a3135e 0x140c2828e628dbb))) (q (q (w 0x263435480848e9b 0x197a354c11304b2 0x20166858a1f1b3a 0x246e30e8e530a39) (w 0x202c49fcd2b1281 0x28463e988090f4e 0x2b22512c5471911 0x2ad2528c20905c6)) (q (w 0xeea546c65305aa 0x14441b08581094e 0x1ca44d08e770916 0x1dbc3b9870b0e26) (w 0x20745ed89770f26 0x20cc3ff84530fb2 0x2edc65f80488777 0x2e9a2c0c22109ca)))) (q (q (q (w 0x317426e84df1136 0x187428e83bb1593 0x2b8e1678e968777 0x1db451483cd0b29) (w 0x25da1e6c82f105a 0x20ac3ec8e95139a 0x1cec4364595906a 0xa5c2d14a298916)) (q (w 0x371426682cf1d2e 0x309c1ef88cb1146 0xf842d34ae58a06 0x68c73285471607) (w 0x2d6e1f080e0961b 0x39b25d3c5871d3d 0x300e011850516b6 0x1a5c00f820d1451))) (q (q (w 0x1c4c4158d77079a 0x2f47198c02803f 0x88405f8c0a879b 0x2c360148a29961a) (w 0x7a601c8bb079a 0x1d1439c872912be 0x20b471a87710ee6 0x2b94601401f905e)) (q (w 0x1dbc00f863e8e73 0x1db44168873140a 0x20bc22982b50e72 0x12b43ff87d9103a) (w 0x7e1dd861d0a3a 0x18fe01483110799 0x20ca00fc01f1065 0x7e1dd801f0b2a)))))) (q (q (q (q (q (w 0x17e22cacae70c85 0x26b45ab41ed83da 0x26b65e887928ee3 0x248452b8a058f5a) (w 0x2e3c2b7873095cb 0x1fb2398c5d30862 0x2074417873115ca 0x32a4416882b0ffe)) (q (w 0x187428e85950b52 0x21ca00fc01f0776 0xc4432f43bb8ed6 0x15545284ae58a0a) (w 0x2d622aac20904a6 0xe0c21b4ae782a2 0x2d5e5db81a8886f 0x28a461383cd0051))) (q (q (w 0x2d661068004879b 0xa7a605c56f182d 0x3a5c4624c17897e 0x114c49e48c58ba2) (w 0x309e3898e76927b 0x12a2644cc730019 0x2292668c62b04ee 0x76c17a48a587be)) (q (w 0x14543278653184a 0x1dac392877d0c7a 0x20d458387110e26 0x241c68b806307ce) (w 0x8cc17b821904d6 0x82456a42f5903a 0x1eb441785d90c9e 0x147417a88351056)))) (q (q (q (w 0x20743ff88330c3a 0x2c7c39c801f163e 0xbd600f861d0a3a 0xb5408589271ac1) (w 0x9d416083390682 0x227c0e382f5106a 0x187428e8cb712c2 0xbd4722881d003e)) (q (w 0x7c30e851d194a 0x20d474a864e85eb 0x23f239cc8e107cf 0xbd400f89278b06) (w 0xbd6433863c803f 0x1652433cc1710a1 0x73446249619952 0x305e0e682d2963f))) (q (q (w 0x261a654c5870c55 0xc24660498784a6 0x13742274cc18432 0x131a227c4c50846) (w 0x2f52667c4cd199e 0x9643d34bd584de 0x1d02672c7d30f1a 0x1ff43eb8791054e)) (q (w 0x25dc3db47418f82 0x5437883669a17 0x60471b86529a2f 0x2d2610f8b488303) (w 0xa8233ac2a50ce9 0x5840c542f985f2 0x5c2e84d1b83f2 0x129408f4d2b8032))))) (q (q (w 0x230c2968527076a 0x32dc162889b0802 0x165626989930b2a 0x2d6e011802516b5) (w 0x2f46228e330019 0x94c17a4d4196b6 0x348c1504d618412 0x35f618e88909a47)) (w 0x20ba6ccc3df1195 0x20d441587ed15de 0x22ac3cf4aef8ffe 0x370e2528be69b3b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6369374840932010755901634401034268),(2,2804229396314603143186),(10,224855228514332),(15,1121522766086627540),(16,222656339492894),(31,106663500800151),(32,124258908037267),(33,15167840403),(35,128658296758419),(40,1261043631738003478),(61,129758010237125),(63,12988048112296506105877),(65,1144050660432199899),(66,10330428913095199105044),(67,10330856755609085313032),(70,8117526774614708134039),(75,77077913389544660568547515),(77,1080992568865448047),(80,105565599031351),(82,83419239239165634297397269),(86,1117025214377279707),(92,873801142920011931),(93,71335294313378246397517979),(98,76472601789873624123146395),(99,1270046982970499095),(102,106389051123233978017218590),(104,105563922063512),(107,104465954168995),(112,67103463590368790980288686),(121,123157785346099),(123,554662426678488025538321612936),(135,38387453349225458194333734),(136,193520556580893),(144,1008927823371681944),(149,7527140879617729355936),(150,14020660508690956353560),(155,1121528813467533505),(156,108208159095515029616263292),(159,127007687491747),(160,855786745148760218),(169,13208377720715449065507),(170,1022569605315137979920622665746),(183,1035927981867253927),(185,1085497267535339696),(188,127008761233593),(190,1139540462862295213),(191,9187514497032403763320),(192,14094366441083625717887),(205,8707921652069246017699),(208,1058459173606678686),(214,1085496716369977517),(216,116560447037494),(217,11806208975238511042597),(218,463924643192447026),(222,1062978718233223331),(228,12684927138),(233,11806208974138999431207),(234,115465993148854618477428783),(236,115463853326510728799469615),(246,111225344864161882050142255),(249,12618626915188203913322),(267,71032730830600308826693819),(283,8377521562812139998024433421180951),(289,1720444883556638767),(294,855785096552505494),(306,864791194214801465),(322,94909827262544455701856282),(325,70730757621106484413374650),(327,103915862605979),(328,139104395944149),(342,9335106467319795900602),(343,1747605571018563643),(344,96725429056287803458338861),(351,112163139592379),(358,138551351550138),(359,1135030266232471725),(365,36573585004459797275672607),(368,170428664832031),(374,227055728476219),(375,210015244214303),(376,1720444884227645487),(378,562982942528651284),(380,846779546229661850),(384,113262651236535),(398,123709890977964),(400,4686036011203081019477),(402,1040432681274720406),(404,544992735221301270),(406,68726054076475),(409,1121515067424612513),(413,8302025745497803276447),(417,12175729348854992699467),(418,22951796803),(426,986399931912011934),(429,77078356138430624700260527),(439,14094366420192233250922),(441,38387342844427242813669446),(443,67405768890801585246396594),(445,22951829571),(446,188021991923785),(454,1044962121036144806),(459,70126184012814281074090120),(464,846779545692692634),(474,8302025745497400500383),(476,1720507014756221055),(477,229256563884097),(478,65289853509026811628535944),(480,8560262141533687939208),(486,9408974513905283350715),(493,549711573879897606298606723251),(499,210023768522855),(500,14130498728526183063577),(505,15200603549482059644996),(506,986405429872664729),(507,188023401259081),(516,8892389109851255054537),(522,945889565199456730109268525122),(523,1085497268139172013),(533,193520556679241),(535,193521630584909),(537,29017208394613598349262876),(539,1612349146718330947),(551,42041703699667081944943394715220902086),(555,1896074272699867186),(556,22817710099),(560,1878054926790713394),(580,15348010855689907126297),(603,76775054641742658793357394),(624,123709890928812),(626,1004406083547447455),(628,139104395993275),(631,1135030266232520916),(633,46733271162905),(643,139653010940122),(645,139653010940079),(651,235851754373152),(654,1035948325047058552),(663,8302034751047790502041),(671,14905446649199556313122),(682,93696437056135067039440951),(684,873798943896707223),(704,41875205364559316268780688855344005267),(708,229261060817021),(714,9335174021314206458043),(715,37783101322572609528234026),(722,8154447284909244899501),(740,138554573168874),(741,8670987632625430446250),(754,855784546259640470),(755,1751970081485447198),(756,14020097521898861977630),(759,33854018603831621241389086),(763,111225344864161882050404431),(773,1085495068377850032),(777,237501088940082),(794,1121523865061171353),(799,77078319217912082282799278),(800,207266331328572),(810,209463475183641),(811,14462756321575989264414),(816,140202632290479),(818,463925190397829138),(819,213859441066002),(820,216058464321554),(821,216059135492124),(822,218257487577106),(823,222655534088210),(824,220457182003228),(825,224855362748446),(826,27985944701),(827,3088737),(828,22885146684),(829,3547457),(830,25300738118),(832,3252489),(833,213310356422684),(834,38388006841624610300379161),(835,217708402933788),(836,220457316237342),(837,4132561623149539852316),(838,33249297426094277083602994),(839,213860246470686),(840,869299194036461723),(841,217708537167902),(842,227055728476210),(843,231453774987314),(844,13208364209916567371849),(846,3252501),(848,3186967),(849,153387106943006),(850,8892389109847899226268),(851,3350807),(852,3578961116714716307476),(853,3514649),(854,3547417),(855,3186971),(856,3219739),(860,7140254965627992644642192943710232),(861,128656686538949),(862,3219749),(863,161083554103324),(867,3416373),(868,3449141),(869,46733606739993),(870,68723436617764),(871,136905372786872),(873,3449143),(875,3547447),(876,136904298799297),(877,3416379),(878,819738700568600635),(879,127558852821167),(880,23576414949485369715179550),(881,131954281685163),(882,3578961118364252430361),(885,8634112169872106864802),(886,3383643),(889,2679109),(890,3252551),(893,3481929),(894,3187019),(895,3219787),(896,235302065684530),(898,70730462473201304254800026),(900,53332018733085),(901,3449173),(902,207263646761028),(903,828762948695810071),(905,3449175),(907,3514711),(909,3416411),(910,229254751731762),(911,2398355985748178894886),(916,3514721),(917,13020618931),(919,1058470171944542381),(920,4169450608248899772489),(921,3449191),(922,3481959),(923,70730351788226115544768659),(924,227066198753383),(925,22951403539),(927,1058466322244468931),(928,762638771867976949217731805234),(929,6789226074624954228872),(930,3481969),(931,170428463505433),(932,71032620136623418419798216),(933,8670987650769654341845),(934,140202699612343),(935,9298240006267967471818),(936,25503432812),(937,9298240006267094999235),(938,1062978719843754157),(941,66526963499040),(942,208915598770235),(946,972894631594852509),(947,623989487689483388551901577412),(949,3416445),(950,131957099831405),(952,1053968771340230803),(954,209463072669770),(955,38387564232380474274357321),(956,127558852591811),(963,5679629344195369919104704464748564),(999,136905372827823),(1011,136905372663961),(1025,9372081028507649966262),(1026,1148538315328676014),(1027,210018935758913),(1035,8043757814362546061384),(1056,124830446366334613743075387),(1058,1711504210325905528),(1064,8707921672961711890605),(1066,112161730027669),(1067,136355549855849),(1068,105565331071033),(1069,206716307120231),(1070,1040442027928903859),(1071,1693419987928932408),(1072,7969817686545534206088),(1073,129758144274627),(1074,4464580494080531169330),(1075,39216992801527575382267219979256832170),(1076,25502392365),(1077,215509513912350),(1078,3800349060048760324114),(1079,59485062437019034739545715265859993618),(1080,68312389428000567644946627),(1081,208915598770241),(1082,1720477324451766382),(1083,9408897944465281007823),(1084,139104127639708),(1085,27649843304),(1086,72544183289042124493758522),(1087,3383607),(1088,158883859677202),(1089,2804202360970796040210),(1090,25692477869171840758489106),(1091,1085471976083284138),(1092,1062978719374139562),(1093,846779546229620799),(1094,13208377722364784074790),(1095,2878034374362090684444),(1096,71032583247640519694049452),(1097,1085495068646252720),(1098,106665178718370),(1099,13020651699),(1100,873801694353637530),(1101,139101912670395),(1102,1139541013624758459),(1103,139103053766828),(1104,120410684539026),(1105,14698569890),(1106,8670960626971926872218),(1107,3137877),(1108,129208120131762),(1109,382840057213935641),(1110,1148540515224240286),(1111,140202699612334),(1112,188571949088793),(1113,5050877129914970469388645134950450),(1114,999920078253678739),(1115,3800380596242677555223),(1116,4464580473188065361940),(1117,140201558532283),(1118,7010609527555657932954),(1119,542280003897311731716694786211),(1120,210019607298175),(1121,16980222155),(1122,76171182140350540895584410),(1123,8670956114574864375954),(1124,136904701427875),(1125,129206173786275),(1126,136904298733721),(1127,3383655),(1128,136905372664001),(1129,188023401308239),(1130,179775386009630),(1131,441397847418920985),(1132,69825901248591),(1133,136903694753975),(1134,136904768495799),(1135,4464607518978239905862),(1136,3383679),(1137,3137913),(1138,3416405),(1139,3514709),(1140,25703686200),(1141,139101912703165),(1142,27918278712),(1143,544758000333977082968624529458),(1144,544982289659396116),(1145,9187564043773855187080),(1146,1013431976647631002),(1147,3121529),(1148,25301065788),(1149,139104395894977),(1150,16712007873),(1151,16711999681),(1152,208915598417979),(1153,186922681532441),(1154,1085497267669557424),(1155,869297544769233046),(1156,1085473625820561568),(1157,69827377479739),(1158,210015244656719),(1159,227057674633295),(1160,11363577191111296696349),(1161,3449209),(1162,8117540287063797637321),(1163,13208440772759499882534),(1164,136905372664009),(1165,1148554809613967572),(1166,9335137974922719461552),(1167,1720568580225638479),(1168,16711753911),(1169,136905372786904),(1170,113262516822174),(1171,16712081601),(1172,127558852821175),(1173,3121493),(1174,139104396091548),(1175,210015244574799),(1176,8080529691030267969683),(1177,8707921653169563066538),(1178,23220412442),(1179,12987016787980630630425),(1180,508965588677836873),(1181,3383639),(1182,5704826900),(1183,69827377504311),(1184,210015244263479),(1185,3137917),(1186,129208187412678),(1187,1720444884026400823),(1188,4464580486933705687060),(1189,210015244214327),(1190,25703686248),(1191,206716306726967),(1192,132506722107567),(1193,25233924161),(1194,1085473625820594360),(1195,1085494518957547686),(1196,8560329705973458780318),(1197,8892344075503443386521),(1198,140202632290487),(1199,193520556580895),(1200,139103993290939),(1201,139102986444957),(1202,1121522761320939592),(1203,121510263562434),(1204,1067481769648562348),(1205,1139530566318252226),(1206,1148545463832027319),(1207,1044962122311000227),(1208,8560329682882506653832),(1209,139104395894972),(1210,999920078253891738),(1211,25502392385),(1212,544992735221399577),(1213,188023401234505),(1214,186922681647129),(1215,22817710105),(1216,25233924121),(1217,127008761258182),(1218,1387175210046152740),(1219,1396151622773956630),(1220,11806208971939237896224),(1221,1540276157235519513),(1222,1396151622572630041),(1223,13208922725546103660648),(1224,208915598811243),(1225,139103322202300),(1226,1040455772025577635),(1227,22817710100),(1228,1121496924475932822),(1229,8117526774615044030617),(1230,210015244656747),(1231,11437553318590417354777),(1232,22817710148),(1233,188021991727129),(1234,3088727),(1235,193520556580889),(1236,66526963572761),(1237,1139547609620979898),(1238,10201243703),(1239,2810167),(1240,206716306726937),(1241,1062978720179642575),(1242,24093122670),(1243,3137847),(1244,4685765759488022167590),(1245,193521630584905),(1246,66528037576777),(1247,119860995194963),(1248,190225914224722),(1249,67405768890801585246396563),(1250,34156102475776039628357682),(1251,3121505),(1252,68725986787360),(1253,563016481123401784),(1254,25569517678),(1255,139654890127594),(1256,25703718972),(1257,2892119),(1258,25502392379),(1259,188022595706905),(1260,194071923327032),(1261,767553957074780194301421215794),(1262,572019281995907145),(1263,228706539601976),(1264,544992735221399620),(1265,22952861778),(1266,188023401308233),(1267,127558852821155),(1268,8338874179505261658258),(1269,25301082222),(1270,69827109437544),(1271,8855491124150649929880),(1272,1013430326977437892),(1273,206716307120201),(1274,124258908389563),(1275,932356736383549611),(1276,71032767728592055201939643),(1277,4686036004053637849110),(1278,562985691710414870),(1279,23019380846),(1280,124258908332215),(1281,8892375601800682209456),(1282,12215058517),(1283,855786745819873430),(1284,1531270604764946455),(1285,65288783480752204265234568),(1286,9408681751339450286230),(1287,23576045938027306682605586),(1288,9372081013111668523092),(1289,1139543212782231701),(1290,1400997),(1291,1017928977594400950),(1292,11364059124102127386674),(1293,12483739699),(1294,140201558532279),(1295,17114292399),(1296,8560329694978141315230),(1297,1585320400047890501),(1298,129207314702514),(1299,14020606488585575022717),(1300,1148547112294113455),(1301,112712828297402),(1302,139103322218668),(1303,139103053717676),(1304,72846488539929276753395888),(1305,210015244181535),(1306,193520556548125),(1307,230905831235613),(1308,66527366291478),(1309,1139532766281162962),(1310,128657827389637),(1311,131957302050973),(1312,1040435979809480854),(1313,1720480623255535743),(1314,1040435979876753586),(1315,1067480667385102472),(1316,1058450378654703779),(1317,210015244607591),(1318,1008928922883293336),(1319,954846689523851287),(1320,572011034249273399),(1321,855787295844130979),(1322,127558852403363),(1323,16711753881),(1324,139104060186811),(1325,188020179755033),(1326,9187473956388145184956),(1327,3121495),(1328,23019364412),(1329,38486598271001),(1330,132506722082992),(1331,15906611389),(1332,207270828228735),(1333,950363987597811866),(1334,22951977030),(1335,25502392349),(1336,23019364411),(1337,1067481766225600674),(1338,9335110951675620638893),(1339,132507057873052),(1340,1139539913508995228),(1341,69827109437496),(1342,7969898764533436194964),(1343,28253823032),(1344,25569468472),(1345,563016481123041336),(1346,25502941309),(1347,1085495068512084144),(1348,7121289990348714778777),(1349,139104396075196),(1350,1720504262822486143),(1351,7969898764533436194966),(1352,1135019818925662364),(1353,9298167940976408527037),(1354,11806353092076257116185),(1355,1040435980078088375),(1356,122607761547410),(1357,122605748281490),(1358,129206912049330),(1359,122607761555607),(1360,15504007314),(1361,1004404981955256466),(1362,1144019870682701883),(1363,227057674862654),(1364,8338932739496235008195),(1365,1085497266528592047),(1366,8892389113699948134556),(1367,1085496715363246236),(1368,127006881996963),(1369,188021186420761),(1370,129205368479907),(1371,96718677547955176495046704),(1372,8560293671679284551816),(1373,1062978718233125037),(1374,11437260581316170539046),(1375,105565599555647),(1376,22951976982),(1377,32039412254177979615526942),(1378,3763473600595984924690),(1379,22971951954095916701679640),(1380,139104395944123),(1381,1531278304836460615),(1382,139103993340097),(1383,155585324793874),(1384,136903694753945),(1385,8486457146985136406578),(1386,210562986975282),(1387,139103993241793),(1388,136904701575369),(1389,136903493427353),(1390,136902688039065),(1391,136903493345433),(1392,1022421581367271574),(1393,9298240007367345021140),(1394,140202430914719),(1395,13208891165708055806055),(1396,11437553315291949621270),(1397,572010483352559641),(1398,4685909879624370192409),(1399,1144046262184214728),(1400,188573828259913),(1401,28790497360),(1402,572023680512360504),(1403,1878059874593038386),(1404,139103993241788),(1405,1139531116543746234),(1406,136904298897592),(1407,210022828949631),(1408,11806479192865823457328),(1409,1058470171944444074),(1410,11806353092076055756831),(1411,22951927830),(1412,129758144077987),(1413,871539106912226722057742942232),(1414,9408897943914652590238),(1415,12618608874397388030034),(1416,131957099847791),(1417,8855473088856519991360),(1418,7748752016769568739031821857292312),(1419,66526158192659),(1420,25301082174),(1421,69827109044280),(1422,9371810782839703584831),(1423,76171182140350540895723674),(1424,1711436581904424997),(1425,27985420347),(1426,188023938105423),(1427,155585995964444),(1428,22951452691),(1429,12618824985600273399832),(1430,25703718971),(1431,8670956106328527184019),(1432,1148540515224379579),(1433,37782510824075525962006553),(1434,66498779238544706291056787),(1435,111613786210450),(1436,9371954912322102182040),(1437,1139539913106489500),(1438,2629947),(1439,10403119253),(1440,1040455772025577647),(1441,1058466322579734674),(1442,990912328639266975),(1443,25302106220),(1444,129206710657187),(1445,129206710624419),(1446,1058461374173601938),(1447,111225344864161332294426697),(1448,93696436758871651297673241),(1449,11806353092076257107993),(1450,16712081561),(1451,579413369261873683508621492378),(1452,2804229396314603282450),(1453,8670969634170376511647),(1454,14094456518576549920950),(1455,117112149917858),(1456,210015244263483),(1457,22951927878),(1458,131956831412335),(1459,193527469187169),(1460,68725986951227),(1461,75264229431126902080569480),(1462,3121463),(1463,22952861781),(1464,4685752250888230420500),(1465,1139531116745236628),(1466,950363987530563738),(1467,13624737989),(1468,563012083076833353),(1469,231452902170649),(1470,208915598811181),(1471,1860047126223708230),(1472,15497012487297430003756),(1473,208915598811213),(1474,13209409048328719360073),(1475,1878059875398467634),(1476,1720444884228071486),(1477,139103322153148),(1478,1139534415615500477),(1479,1612350796187099209),(1480,1144046262452797640),(1481,210022425419889),(1482,4685981961960238669897),(1483,13624737991),(1484,1013430327178862740),(1485,1067458677488173212),(1486,76473745650161622579617944),(1487,8302034753247350628505),(1488,23019331640),(1489,160535341793317),(1490,190221619208218),(1491,136903694819481),(1492,1121520016569147575),(1493,1148540515224346782),(1494,1121523313090527368),(1495,11437233557518980341782),(1496,229254751731747),(1497,68010194893607204887429272),(1498,1387163115082678308),(1499,855786745484386458),(1500,8744603470484557111450),(1501,1143997876691984407),(1502,8892344074404938457248),(1503,1139541013625012411),(1504,186923084324889),(1505,1139547609620979909),(1506,139102986543301),(1507,1139527816935088315),(1508,170980635459634),(1509,1008928924963709084),(1510,990912328840634522),(1511,50033483767833),(1512,5704704025),(1513,119860593516741),(1514,136903694819511),(1515,9187528014427953094850),(1516,9187519004479919243430),(1517,436895898602577945),(1518,53332018733081),(1519,1139543212648317130),(1520,508963389251952713),(1521,8892235968219987624089),(1522,4686035991409254162457),(1523,16711876761),(1524,17114603727),(1525,1004406083547381919),(1526,93696436785893249061896230),(1527,25301065793),(1528,68727597441080),(1529,1062978720179380399),(1530,563016481123033144),(1531,186922681475101),(1532,9334921800491271078058),(1533,544989436686303282),(1534,188021991727135),(1535,990912328840544404),(1536,17114554561),(1537,9408974513905283481787),(1538,1121528811856789657),(1539,136904701575352),(1540,544992736429359177),(1541,111225344864159132801376304),(1542,27985420353),(1543,8670825501388973662362),(1544,132506655146150),(1545,1445691218473705497),(1546,127558852329571),(1547,1135037411111706780),(1548,186923084324884),(1549,1387141674337361955),(1550,17114341559),(1551,68009198652322638539915417),(1552,3121473),(1553,1080969476504428716),(1554,210015244001311),(1555,231462634422472),(1556,17114292407),(1557,1720444883825385534),(1558,132506655146167),(1559,10403119255),(1560,1121528813467541688),(1561,136904701649097),(1562,136904768757961),(1563,869299193969426582),(1564,127006546550967),(1565,1720444884026400799),(1566,129208120033446),(1567,869299193499590805),(1568,139104060448981),(1569,851282594758877330),(1570,9298158932676165722259),(1571,122608969900226),(1572,64382716206256697879199880),(1573,544992736093814834),(1574,8006846305221964112018),(1575,130305551278274),(1576,995399983804268701),(1577,103914050592914),(1578,1396151622773956646),(1579,1085497268139327681),(1580,17114341551),(1581,8892344075504651509961),(1582,139104395952315),(1583,1139531116745236676),(1584,16712007863),(1585,16712081591),(1586,132506990739649),(1587,6863008519275973943350),(1588,572011034853228594),(1589,29621708125840470060711961),(1590,130307363242181),(1591,124808261599429),(1592,990912328102273171),(1593,8191345281054673428652),(1594,7010587004609114611861),(1595,11363757335096391516180),(1596,74961665934850261261656211),(1597,11363757331797856632852),(1598,986391685037899923),(1599,1058467972988494019),(1600,1080988168939872365),(1601,1711436585125814331),(1602,1040437629546848434),(1603,4686035991409254129689),(1604,67103500542395485674291346),(1605,114860719068758944242163794),(1606,1531270608053706825),(1607,136353669775428),(1608,188021991792671),(1609,1720563082667376671),(1610,23019364417),(1611,188574767521847),(1612,139104396075228),(1613,23019364460),(1614,68726725189702),(1615,107212853936277),(1616,8117540287063394943124),(1617,1396146674501730326),(1618,17114341563),(1619,117580653994370105849659417),(1620,16711876809),(1621,1062978719843836067),(1622,210022828073063),(1623,1396185707835744294),(1624,563009331009093652),(1625,68727597793336),(1626,89620667891861),(1627,139102986444987),(1628,7859114700806605160595),(1629,17114259631),(1630,31133455799755205266300978),(1631,1135012671898615957),(1632,102816686727343),(1633,76170407174420967644823707),(1634,14094393464880413196415),(1635,96718677692073663307112473),(1636,999919528095088794),(1637,7084410014100092207255),(1638,563009333626552370),(1639,70730351788228314702299290),(1640,75264192569183745544298681),(1641,8670956116225205797063),(1642,1022576859977044981695614959646),(1643,69827377504315),(1644,123710025195694),(1645,1004412131129745566),(1646,228706942304318),(1647,4686036005156035239995),(1648,869299193969524911),(1649,123159329726664),(1650,7822284278447064383545),(1651,140201558548671),(1652,1085497266528657584),(1653,986405430275440794),(1654,8080547705979137319082),(1655,136904701657254),(1656,71032693937112161205977247),(1657,83567246254135),(1658,140203505017057),(1659,210015244656743),(1660,128108541493467),(1661,8707921659766834151596),(1662,986405430141468826),(1663,767559398163359709213340688439),(1664,127006882062499),(1665,563016478237351991),(1666,1445724207110955067),(1667,115461787800176897929166975),(1668,1067477920552427668),(1669,1711506409080234038),(1670,36574175471427834085908539),(1671,121510733455532),(1672,1139543212648120490),(1673,1085494517682479270),(1674,628949711139100023239059439803),(1675,2804229396314603225116),(1676,990909029500002451),(1677,8892375579808905945224),(1678,554661520316047614302900895892),(1679,1040455773703495846),(1680,1139532216055341243),(1681,594282251034253161519287394458),(1682,17114603713),(1683,136904701452472),(1684,140202632208559),(1685,138554573168797),(1686,8670969634171584471212),(1687,136905372639433),(1688,136903493492919),(1689,28186763326),(1690,53881774587954),(1691,1044933531653136520),(1692,114912388505794),(1693,27985420396),(1694,129758144454851),(1695,132506721845329),(1696,76170997605355808047456415),(1697,869298094726373530),(1698,1040437629077045398),(1699,113262516986039),(1700,127007486189734),(1701,7969952822025031712914),(1702,1148531167496429742),(1703,855784546461147286),(1704,14351828114618972332050),(1705,563009331210444826),(1706,8634080632029593223327),(1707,8634067138824910708890),(1708,1013428677173092512),(1709,138552223965370),(1710,9371810785588482990238),(1711,842270998262964375),(1712,562985691576197140),(1713,131949919068267),(1714,17114554575),(1715,28187803710),(1716,127007687327907),(1717,69827109388350),(1718,69827377479740),(1719,193530153410633),(1720,4807512974987410561600737579991194),(1721,8117553787416043864223),(1722,208920095703165),(1723,15705358435),(1724,124258908332179),(1725,108207716346633461786214464),(1726,71032693937112161206100140),(1727,1013432526403387566),(1728,7822284278442500808763),(1729,136352328237113),(1730,14094393462681389490235),(1731,8855491124150649479272),(1732,1116998269093740605),(1733,116560715472954),(1734,128658296529007),(1735,8633941019887630368831),(1736,918840439406518426),(1737,139103120875733),(1738,131955623329875),(1739,8634112164370051965032),(1740,1058466322848374947),(1741,8634062631925674623125),(1742,76772397923227646751637559),(1743,1062978718501462174),(1744,7527140881267734954138),(1745,207273647194239),(1746,932350688801276086),(1747,1711554783766814749),(1748,1135039063197163624),(1749,12483272765),(1750,208919692550252),(1751,1711499815501119613),(1752,208915598516293),(1753,138554573144173),(1754,102262970982504),(1755,63475763726756775992746132),(1756,127007687401635),(1757,563016481123082296),(1758,12885925949),(1759,864760955832991806),(1760,1053968765165707368),(1761,16711950489),(1763,63475763668198435427893396),(1764,1414166021283471386),(1765,959373384130699413),(1766,986394983572717723),(1767,8117553791814291906722),(1768,113262651236539),(1769,864760955564572776),(1770,17114603739),(1771,855784546461147291),(1772,70730351792736862400528581),(1773,7084387493899240202298),(1774,229265087398074),(1775,12214804537),(1776,106663500767381),(1777,210019607330943),(1778,8855473085557985108026),(1779,614090803668639458854739361818),(1780,594278926894167677199013445830),(1781,14020660513089405796424),(1782,67103500542408131735937186),(1783,207270828261503),(1784,8670969634721742938274),(1785,864793391560335464),(1786,100065759666233),(1787,129207314702509),(1788,1720514708115996782),(1789,8523251546600273993878),(1790,127008761233583),(1792,14094366420192501686378),(1793,959373384130732181),(1794,106664641708181),(1795,8707921660866546860178),(1796,8117553796212875280533),(1797,7859231816388424515733),(1798,9298240005715526623336),(1799,8523323612441722732690),(1800,8707921672961846010012),(1801,1711499812279394416),(1803,1697962625118216300),(1804,1878054926186668087),(1805,8707921661966058504338),(1806,8707921675710759395486),(1807,4464580486933705687065),(1808,12618608884295005782070),(1809,1878129702909657138),(1810,1062978719373877406),(1811,139652204838995),(1812,1013416031648350361),(1813,105561639608375),(1814,1017928977527300258),(1815,66499000698574775524999317),(1816,8117553799512148492474),(1817,1058450378587398298),(1818,1711436585461702721),(1820,1490995),(1821,6715159835566370603064),(1822,8191349784655307579546),(1823,8080529691030267969695),(1824,66196289538246061134823594),(1825,1720514711740301542),(1827,544992736429383753),(1828,14020534407901389758560),(1829,140202430939310),(1830,186922681647133),(1831,8670956115125022974135),(1832,544992184660123679),(1833,17114554555),(1834,207270828261501),(1835,7084387462562756493368),(1836,129207851303058),(1837,17114448059),(1838,9298023806540771590248),(1839,140202699612347),(1840,11437801014920722399254),(1843,869299193499615385),(1844,8634112170971081154664),(1845,864793391426117736),(1847,5679698678509197818246021157158932),(1848,15237965477962832216123),(1849,188031925125193),(1850,84633072379160258322825236),(1851,188031925125320),(1852,140202632011931),(1853,139653682085999),(1854,12885893177),(1855,9335133493865227976861),(1856,767593552125670840301001302066),(1857,1053955576127045789),(1859,105561640116283),(1860,188572821504050),(1861,136904298651801),(1863,1121520016971964612),(1865,136903493492920),(1866,139654083764327),(1872,1121528811856863385),(1873,105563317280823),(1875,67103537305263849730162838),(1877,136904768757913),(1880,68726054101051),(1881,140202699612353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2304538,get4 s2304538 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2304538 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d40cf81951911 0x131c06d8a6a9913 0x47e29680d1023e 0x1802535c1e10c11) (w 0x149419d870507f6 0x1dc084862b0a46 0x318c2748c451a82 0xcee05e85831d56)) (q (w 0x148e40488ab0f39 0x22cc3ed86850f29 0x1eb429187ff0412 0x202c6ce87b88a47) (w 0x231c0a345238a46 0xed46b986150c32 0x5d418e8cf1116a 0x18b430181ff02f6))) (q (q (w 0x2d6c00f8aef0b06 0xed600f8aef0676 0xa9431682510a45 0x33c42958d7108a2) (w 0x13a41da85bf063a 0x2f42c18eab18c6 0x2bbc19d80f905aa 0x160c31543b5803e)) (q (w 0x111429087048a4b 0x18240e3831c8d0b 0x1494342852d0c02 0x2f419d80f9076a) (w 0xcee5778583003e 0x305c0c3816f0535 0x7fc30181c10396 0x10fc08f84d5063a)))) (q (q (q (w 0x13a419d831b0052 0x160c755801318c6 0x131a08fc01f15de 0x22f20b7cc8916ea) (w 0x1f3c0b7831d14ce 0x8f4033878882df 0x114c38e86d117da 0x1ffc3d688351aee)) (q (w 0xa6c0f4820702a2 0x305c30485211912 0x5bc05b87cf14ee 0x13a4315862d04a2) (w 0x7c2c18eab18c6 0x5be577811f03f2 0x114415285230c55 0x173c05b88911ae2))) (q (q (w 0x72c128831d003a 0x1f3c53281870316 0x13a40b782d51aba 0x160c755801318c6) (w 0x47c0fc8023003e 0xc74639411f95de 0xcee0e5814e82df 0xed6315851b0c11)) (q (w 0x18aa26ac1f90b06 0x1354014451b8a36 0x7c08f84f909fa 0x1484315411f95de) (w 0x194c4a1863a89ab 0x7c09b811e8a43 0xcd4316411f95de 0xcd6100831d0a5a))))) (q (q (q (q (w 0x47e30e811f02fd 0x2f52291c2211261 0x11045d945cf8942 0x134c32382c51136) (w 0x173c08f46858942 0x295c08f45cf803e 0x1f642aa882a8e0b 0x20cc683877d0da6)) (q (w 0x1ffc41a84530f5a 0x7c2e787050d0a 0x33b417c45cf823e 0x1c16535831a8d0b) (w 0x47c25089190b9d 0x1b6408f45cf803e 0x18740bf85cf003e 0xa8c0e28cc2823f))) (q (q (w 0x5fe10f88bf0536 0x134600d84d11121 0xa42e7c26f1981 0x11c402a87928f9f) (w 0x47e48d811e9017 0x32448c41d0ac1 0x1582455c3911192 0x2d8c3ff48b386ae)) (q (w 0x20d456a8946917b 0x1f643d687ff103a 0x231e1378a96917f 0x186c26288b3112d) (w 0x21e40ce88669193 0x137444d889f09be 0x20b46b1883490cf 0x383c09e8e3e9233)))) (q (q (q (w 0x246e00685698ad2 0x28ec30c84690722 0x3902498c11f116a 0x250e2b18169027a) (w 0x18642348947801a 0x22d4498857b1192 0x246445f48c9823e 0x169430d82071402)) (q (w 0x22fe4648867113e 0x232608f88b51541 0x232426e87371541 0x22fe08f88bf0a82) (w 0x246e08f88971235 0xa42be81630ac9 0x246c23484c7017a 0x246e45f8c45023e))) (q (q (w 0xe441ab84690989 0x225c4a3491b9236 0x246c2bd85610716 0x246e45f8c45023e) (w 0x273c08f8d411c39 0x2a8445f891b15c6 0x22fe08f88bf188a 0x3448dc57d13cd)) (q (w 0x1312498c11f116a 0x9c012846906aa 0x2b8a498c8bf1262 0x113a433c9b310ce) (w 0x186c44b838f06aa 0x9c012889f0b4a 0x24c443389cf023e 0x23021aac8bf023e)))))) (q (q (q (q (q (w 0x113e3ff881d15aa 0x2562087ccf3021d 0x9408f83550af6 0x227a1aac8bf004e) (w 0x2fc62288b5176e 0x185c2a18545001a 0x1fc21aac11f06aa 0xd522d2c7f3133a)) (q (w 0x47a1aac11f11fe 0xe3c43848679542 0x22fe2ba856090e3 0x2cdc2b04931823e) (w 0x77c3054947898a 0x133405b856309ee 0x251c498835701c2 0x47c2ba800d08d2))) (q (q (w 0x250a498cac9188a 0x47c2ba8931043e 0x26ce0fd8a029263 0x1f8c3db8c970915) (w 0x1dbc38988bc9477 0x114441a8a3b0c7a 0x28ee15283790c36 0x28ec30483310c59)) (q (w 0x3410f816b14a6 0x158c2b0838f0832 0x47c2ba8aa11262 0xcc61aa8ac9188a) (w 0x186c14a88b30999 0x35e21aac00d08d2 0x15f41aa441988d6 0x47c198815f0832)))) (q (q (q (w 0x158a0afc11f0ac6 0xec40c34355924a 0x11ae68587a28763 0x348a459ce390471) (w 0x15f40af4931817a 0x38f439b415f823e 0x219c46480bf0e6f 0x47c0af86150a82)) (q (w 0x186c1ed800c90cf 0xcc443388a30832 0x23260cc82a087b7 0x87c26e889f1136) (w 0x29ae20e8d009477 0x9418d816b19dd 0xf6c08f8867004e 0x12f451d4a978662))) (q (q (w 0x87c30d8a97196e 0x35a408f44bd87b6 0x36644e74a3b843e 0xf6e43383db097a) (w 0x11c45888aa70e0d 0x20d43ff84530ffe 0x159c12280490096 0xc6c2be84bd85aa)) (q (w 0x226c63e8a7314b2 0x185c01380250662 0x107445a83f90a82 0x150c00680bf099a) (w 0xf6c30a811f0a8a 0x38c63e433190ce 0xb3c27bc4f70352 0x22d426683f90662))))) (q (q (q (q (w 0x15142a0800d017e 0x9c1ed86150a86 0x20d2198c11f10ce 0xe3c6e643db889e) (w 0x113e4488561099a 0x22d2433c0191521 0x13da39bc0bf0e6e 0x1334167802707a2)) (q (w 0x2a8405f88b50e6e 0x57c30a85450a82 0x57e08f83311592 0x1d3a198cb5b1c59) (w 0x2fca1e8c00d07c2 0x22d4597802914ce 0x13446be833107a2 0x228c08f815f0b2a))) (q (q (w 0xd521e8ca3b0663 0x69410f8ab51262 0x13de455811e89a3 0x47c19884d107a1) (w 0x2c00384f687a3 0x47c19883d10af6 0x58c2b1811e8663 0x1cdc006835701c2)) (q (w 0xcc408f88a30ac2 0x47c48d811f0afa 0x18ac25083908663 0x6742df85a087a3) (w 0x13440b783d089a3 0xcc21e8c575128a 0x182227bc11f117e 0x13562ba81f509aa)))) (q (q (q (w 0x1354070835709ed 0x1cdc006816f128e 0xcc42ba83d11146 0x22aa070c15f023e) (w 0x1c005862b0942 0x47c198857501c2 0xc7426240e182be 0x36641ef872f1146)) (q (w 0x1ffc71c8a1882df 0xf461c785608663 0x47c07088a3089d 0x1ec43889f4889f) (w 0x5bc2ca844f0b92 0x47c07088a302be 0x5bc4f3811e82df 0x1e7a0b7c11f0afa))) (q (q (w 0x1e4a227c7b90e8e 0x34226ac7ad0e8e 0x149c26484a5066a 0x18040e3831d0a5a) (w 0x15d421f88910c12 0x57c08f80e102de 0x386120862c81a3 0xc6c20e857d0ace)) (q (w 0x3405f8c45099a 0x150c30a8025004e 0x165408f80d10a8a 0x1cdc550415f82be) (w 0x3442a0861502be 0x34608f88ff023e 0x47c210857d0ac1 0x23845ae415f81a2))))))) (q (q (q (q (q (q (w 0x77e0ef856282df 0x68c2d385231685 0x13de5ab82a2866b 0x41c2c0452d912e) (w 0x2b8c2cf4581820a 0x160400683e1168a 0x2c7c3424595817a 0x68c2d384c307c2)) (q (w 0x34546bf873797e6 0x1ee608f815f01a2 0x21c60af850d01a1 0x3444388d551005) (w 0x165401448038f72 0x3443dc88030e6e 0x47c6dc811f02be 0x2ac239bc8a30b2b))) (q (q (w 0xd542bd87b98722 0x200e014819f0546 0x41c151813d17b1 0x11a426087371006) (w 0x34408f85950c32 0xf54265446982be 0x134c4c9889b051e 0x106430d800d0a1a)) (q (w 0x3654245428f81a2 0xa3c27e83da8b2b 0x34430d8a01040e 0x1064450846902be) (w 0x250c5eb8568851f 0x35a42608803020e 0x1064147800b043e 0x57e068811f02be)))) (q (q (q (w 0xed2147c4210ac1 0xa3c014850d03be 0x32bc3f143b58aea 0x47c45f815e87b7) (w 0x2a4c0d48bea8833 0x10641ab8b45059e 0x13f405e8581001a 0x2b2406883b50046)) (q (w 0xb3e08f815f1146 0xcd61aa83350051 0xf6a0d8c1b10915 0x1b4438881b1193a) (w 0x18e44a087e2876b 0xed61da876b08d6 0x1dac0d8863907b5 0x1df43bd86d30e26))) (q (q (w 0xb8c3db41b1876a 0x6c450843b58fc6 0x122c52f88728363 0x6c471387e510a6) (w 0x2a4c2d484e50432 0x341f08b450b3e 0x2dc19a84fd0b02 0x158c1bc8aad02a2)) (q (w 0x228c167894509a2 0x57c2ba828f1592 0x250a0d8c11f01a2 0x87c52a8029020e) (w 0x57c2ba828f0362 0x47a0afc0d1023e 0x57e0af81b191fe 0x4aa167c9d10c9d))))) (q (q (q (q (w 0x7ec3048a650a3e 0xcd6011852c8257 0x148a1edc4f30f21 0xa42b3800d03c6) (w 0x30d41c881e39442 0x15142a180d109f2 0xc6a20cc11f02be 0x3405f84f7097a)) (q (w 0x185c30a81e3004e 0x57c2a085450a86 0x108428641e3823e 0x78e068841903c6) (w 0x13da20cc8c318e1 0x15f408f44698636 0x12f6369898688d7 0x78e0d8846b03c5))) (q (q (w 0x11ae08f8aa102bd 0xa429181dd0c11 0x146c27c870508d6 0x47c06881e30aea) (w 0x7740958cd883bb 0x47c0f1857501a2 0x2fc28584688257 0x151430b80d11542)) (q (w 0x4ac08f815f0a82 0x159a095c1e3124e 0x33641c881dd82da 0x150c06884f9186a) (w 0x47c0f1857502be 0x5942b344698256 0x344286842108d7 0x4ac0f1811f0aea)))) (q (q (q (w 0x41c19a412b88d2 0x15142a0812b017a 0x47c068815f0a86 0x4ae187866281a3) (w 0x1de20afc65b01a1 0x57a0f1c00d0716 0xa20afc0d11756 0x57a234c00b0f72)) (q (w 0x32a20afc0d115ca 0x314c24244c18936 0x118c26c86471786 0x13ce5e18c5e89cb) (w 0x142e18984c113dd 0x142c291c49f17cd 0x13ec6ec450b8cba 0x14b623184cf1d1e))) (q (q (w 0x3a0a2b4cc6d00f5 0x1214704806106ba 0x1aa43e1406188c6 0x160640e87930f5a) (w 0x19740f085831405 0x142e296850b1a5e 0x196c32e8505062d 0x142c402850b1802)) (q (w 0x35343a6865e8a5b 0x142e6b2850b0a5a 0x14b65bb8c6d0b4d 0x196a382cb770b46) (w 0xf364b083cd1662 0x32ec32d83151159 0x11f239bccbb1c96 0x14b469b813b16d6)))))) (q (q (q (q (q (w 0x15246cf861b0e96 0x1b2463b413b88c6 0x1de64398a1b0ede 0x1de63bc8cb10f75) (w 0x209c3db86a90f39 0x12c3bc87cd0fc6 0x168c2d4852d0906 0x118c317874904a2)) (q (w 0x151c6e3452d9356 0x12ec3a584770c2e 0x12c2c0447788c6 0x22241b88749890a) (w 0x61c0a781cb0036 0x4c28584630c52 0x72c03d87488037 0x6c3168183029e))) (q (q (w 0x14b423b801308c6 0x784009813b09f6 0x2a7c6d2892503ca 0x142c6008505062e) (w 0x1e7200dcc010fb2 0x1f8c41387b70dca 0x130400d413b8f9a 0x6e32d865d0a46)) (q (w 0x142a23bc9d30a31 0x22bc67c43cd879a 0x6c65d826f0c5a 0x304c663401b879a) (w 0x1e643d988230f92 0x142e5b6898c879b 0x1dac38984891565 0x16c24144898ede)))) (q (q (q (w 0x1d262818c028a5b 0x85c26685471b99 0x85e231850307be 0xdda3d9c2b51ac1) (w 0x16c72c47b98432 0x118c23e84830e96 0x201610d8d689007 0x18b2438c3131bf5)) (q (w 0x150c62348898afa 0x222400d48918ace 0x212c1e687de9143 0x22ae2a18390879b) (w 0x12c2c0c5810fb1 0x1e4a45ac485115b 0x15f431548c38226 0x79c44883549237))) (q (q (w 0x196c32e8505062e 0x6c60086291aca 0x18a672988a10e6e 0x6a39bc1630acd) (w 0x27a2314c6291236 0x2246004800b0a86 0x18a424d8ad90035 0x1fb44de881c8037)) (q (w 0x136424246299062 0xad445c48a188c6 0xf462a183d09263 0x324a1cc7908f9) (w 0x22824a3c30f1386 0x311c1a783571c12 0x25867298dfd08c6 0x264e3e68dc90fc5))))) (q (q (q (q (w 0x264c4398d530f75 0x213a4c9c76b0db6 0x264c3ac86271bce 0xb541828a1d1b06) (w 0xd5c26580a30cba 0x118c6d98dfd0722 0x258400d856b0a06 0x31e45ff49619ca6)) (q (w 0x150c2b4828b001a 0x13ec729801b12c2 0xa4281850508d2 0x1fda145c5030a0a) (w 0x11a64258827137a 0x187c3ac876b0c72 0x21245bc884e8ad3 0x36cc2b487f5104a))) (q (q (w 0x15ac145856989b2 0x1972145c01b09f6 0x22ac2b34961924a 0x264e0b185631157) (w 0x15e4281828b115e 0xa2c4c980288517 0x280a145c5050a06 0xa2c32d49c383ea)) (q (w 0xcdc0b881ce8517 0x377c311417183fa 0x1fb24e8c913139f 0x99431149e98ae6) (w 0x169c0f2865c84cb 0x258461e49ef8a82 0x22bc4f783e10722 0x196c14585030a0a)))) (q (q (q (w 0x1d643b58dac8517 0x20ea4b0c833139e 0x210c41288490e62 0x2e3c41649cf8fea) (w 0x1cd4415882f0fda 0x36cc4e7861f0ebe 0x27be5e38646939f 0x82c153826111dd)) (q (w 0x1d7c39a8d7b1423 0x215c418861f10fa 0xa2c00d846315f6 0x1d7409c4a1d9cbe) (w 0x1d643af876b0e6a 0x36cc418861f10fa 0x6c1458857143a 0x39fc55141399cbe))) (q (q (w 0x273a023c0471886 0x28fc5cd475d90ae 0x355c023875c939f 0x1414145801b0272) (w 0x215c2b48e5f09f6 0x11e27d828b0036 0x20f209cc2ab1079 0x18122b4c7db1a06)) (q (w 0x6360ff818d0396 0x188a3aecb7f10f5 0x24c243dc8591caa 0x1f0c2b8820b04c2) (w 0x24c641587ed0fb2 0x1b42d986a11701 0xb45fa82db1226 0x36f451c826112a6)))))))) (q (q (q (q (q (q (q (w 0x1fb440e87d90f86 0x12ac03e882d1056 0x8cc498804b08fe 0xa1a350c83310f6) (w 0x320c4bd858f0c22 0x1dac36d893b16fe 0xaa430f87590eae 0x1f643e1837f0ae2)) (q (w 0x20cc41587ed105a 0x118c3508d570146 0xa4400d84fb0516 0xa22c7ce5f008e) (w 0x140c2c786a19366 0x6c05684fb0a0a 0x6c41880470516 0x343c4e188ae8b1f))) (q (q (w 0x2b427d85030b1e 0x196c023828b0036 0x163e2b887ec808f 0x21ee3f18a110f99) (w 0xa161428b3d1529 0x24c62b685710fe5 0x22ba4e1c499173d 0x103c4374a119452)) (q (w 0x2dfc01b806b0c1a 0x28e41bd897b073a 0x1d7c39a86fb06fe 0x15c430f87571276) (w 0x17c43c8e06806f 0x2ddc450440f80b6 0x21e406a80df0996 0x118c26c86430c8e)))) (q (q (q (w 0x32ec3d7486f808e 0x15a63e280290ad2 0xa46818cbb0f49 0x28763fb87d10f7a) (w 0x11a472489bd1c25 0x15c430f87590ed6 0x11c5088569143a 0x21bc14585050a06)) (q (w 0xf64207446989f6 0x317c39f8e090956 0x103e26c84631142 0x44c2ae88b7141d) (w 0x1464306845f01d6 0x25ec1bd84910bb6 0x233c49d8b7f0e4e 0x15bc1bf86f90df6))) (q (q (w 0x2da4427455d8862 0x15741ce8361081e 0xdfc2b784310f96 0x1f8442481d11452) (w 0x1fd445788251076 0x140c1ca804708d2 0x103e00d84fb0516 0x34231894317fd)) (q (w 0x21ec70b85a91c4a 0x187c1ca873f08c6 0x18121cac82b0b1e 0x1124234c5a30376) (w 0x343c26b84b914ee 0x2c341ca444989b6 0x2b422482910a0a 0x13ec207828b0036))))) (q (q (q (q (w 0x254a1cac0470a06 0x11263ed883d1c2e 0x16a4224858f1cb9 0x4333455d9a7a) (w 0xac0db86830d5e 0x344c2837b0856 0x1b1c36d893b0e52 0x1d844898a371c4a)) (q (w 0x254c2d487590eae 0x20f43e281390892 0x12b43ed87ef103e 0x109c0408a0e8003) (w 0xb437d839d073e 0x82c45c875f05b6 0x7444a98261054e 0xdc2b8837f1472))) (q (q (w 0x1fdc3f180290f9a 0x15c4735402d904e 0x1d643b58dea806f 0xb401b87d112a6) (w 0x1414508855d0002 0x13ec207828b0522 0xe541b080470a06 0xb6145882a8003)) (q (w 0x600d80011061 0x209c3fb89bb1095 0xde30f87610e52 0x1ca43e089bb0f91) (w 0x1dac4ea861f0ec2 0x2bec01b861f0eb2 0x13ec00080471422 0xb601689310fda)))) (q (q (q (w 0x140c01680ad0d41 0x6c27d828b0a0a 0x10c45b4402d8002 0x456b884f006f) (w 0x11c4578a290f96 0xb43fa84fb104a 0x2b44d940478036 0xb445780471092)) (q (w 0x13ec281828b0036 0x5f2000c65b0002 0x85a016c4d90b86 0x329a023c3df1196) (w 0x206033825d175e 0x28a4023802d0c7d 0x29dc05d402d9a5a 0x131426383d90162))) (q (q (w 0x15fc0c2404798fe 0x11f46268bfe8177 0x127423f413988c6 0xdb409c417d80b6) (w 0x32ec11141858032 0x1841f2800b0c36 0x11f45ff849d1c12 0x40c28e5f08c6)) (q (w 0x215c70640618a06 0xe9451f813f0c96 0x342408aa31886 0x1841b48d9b1aae) (w 0x1414000801b08c6 0x28ac32540619cbe 0x385c132413f95f6 0x36ba10bc87b1976)))))) (q (q (q (q (q (w 0x20cc6fa88ed0ed6 0x85c1828dfb0447 0xfec09f86eb1b66 0x382401e803907ca) (w 0x1c281846317fe 0x4fe0008d190012 0x85e3d680a109a9 0xa2e3ab825d90fe)) (q (w 0xc4c6eb42db84ca 0x1f0a1cacafb05b6 0x14cc30d439d97ea 0x215c0ee8222873f) (w 0xedc1d283951c1a 0x366c6ab8481008a 0x118c0308d19027e 0x11672f80010036))) (q (q (w 0x158a030c38b06bd 0x58c0f1813f8a8a 0xfb428841dd8afe 0x5160a2861a83c7) (w 0x141428180450051 0x88e5a38622808b 0xf142b58b470c3d 0x1821cacdb30022)) (q (w 0x215c6d443ed9542 0xe5624e8394881f 0x25ba213c1dd081d 0x6c21344499542) (w 0xa402284d90002 0x37d2213c5050a06 0x1dbc4898623072a 0xe566d988330c72)))) (q (q (q (w 0x5b412382510445 0x36cc1ca8313043a 0x9441ce4223881e 0x159c1d4818b1066) (w 0x103c6d981f102c6 0xa44a3822300f6 0x6c21380070012 0x113468785050002)) (q (w 0x13642e4850309ae 0x5044a34045808a 0x20c2111c4bb1a1e 0x1ee2022c01b008a) (w 0x26a43f14395861a 0x44c12c8084873b 0x116022865a810b 0x333a12cc273151d))) (q (q (w 0x21d4c41d06ae 0x149a207c04513e2 0x131420786bb0876 0x11426784fb092a) (w 0x1122022c00108c6 0x340148e0f075e 0x39d21d7c8a9007a 0x187c3b086ab10b2)) (q (w 0x186c2cc8642881f 0x1e6a213cb4b1c0a 0x1f2c3f087b50d52 0x215c213840f104a) (w 0xf841d7804b15ae 0x228424e8a111c12 0x6c23184d918be 0x141428180450002))))) (q (q (q (q (w 0x140c5868044875f 0xf40ee44278a0a 0x42318bff1152 0x23146cf41dd808a) (w 0x39ba226c00d002e 0x286c42c878718f6 0x7760ee88ae88ff 0x2ffc59f844d0271)) (q (w 0x1136231847d093a 0x5c41528df511dd 0x286c207830503d2 0xc4c6a7417183e2) (w 0x103c0b88830881f 0x7430d81970b32 0x17401e8039149a 0x14142818857089a))) (q (q (w 0x11f424e801b075e 0xf641f0804b0002 0x109c2318bff1c12 0x5c6457804503ba) (w 0x1d3c2e883e11c35 0x2020eec019002e 0x1524401408185d2 0x114000849d0e96)) (q (w 0x4ec6c1877885d3 0x12c32e82d5060a 0x3465d8a9f0092 0x16a430b85470a92) (w 0x118c4578abb0e96 0x12ec6878427008a 0x6c1d781710972 0x3020b8c17105d2)))) (q (q (q (w 0x196a060c0231452 0x1274296417182e2 0x341d3844885d3 0x14142818e0f115e) (w 0xfd443c8642875f 0x109e26c8001008a 0x20c4145c28b0c3d 0x28442138b4d10ae)) (q (w 0xda41d7846315ae 0x6c000804502e2 0x16a44b08830875f 0x118c0068d9f1696) (w 0xebc3a485050a06 0x1140b8800106d2 0x15821d7c65b0036 0x2dcc1d2c3a5076e))) (q (q (w 0x118c2a088a9007a 0xb5c37244278002 0x1f2c3cd87b50fc2 0x1d3442b828b104a) (w 0x136456b8d19084e 0x28a40b880010036 0x140c1d785050052 0x21fc730428b808a)) (q (w 0x197431082d50eae 0x8f43d6442790b2 0x377c310875710fe 0x109c18281e902a2) (w 0x20c4031806f1436 0x15040e38cb910ae 0x1d2c0cb8abb0c2e 0x346400e84bb0972))))))) (q (q (q (q (q (q (w 0xa4514836d07ea 0x11428183af0a0a 0x109e00d800102e2 0x1d2c01e83a50901) (w 0x423185411152 0x135404082ae874b 0x20bc3c988330f5a 0x1d5c49d887f1436)) (q (w 0x1d643b5882b0f86 0xe9442b88310c3e 0x28a4145801b084e 0x140c1d785050052) (w 0xa465d8171008a 0xe5a040c5030a0a 0x20432d41718022 0x342a481dc8103))) (q (q (w 0x14aa060c0230182 0x424a88f501ea 0xa404084fb099e 0x133c43b8c7f0182) (w 0x13ec47a8d9308c6 0x2e62022c0450102 0x23d424a80450076 0x11604084fb0002)) (q (w 0x2062c08313110d 0x2040fd8305187d 0xf940058a1f0356 0x5c02580d30996) (w 0x4e40c28bff093a 0x140c000846308fa 0x5a40064081808a 0x1e6a060c06112ae)))) (q (q (q (w 0xbd441940d3931a 0x27c025825101eb 0xeac1d68d4b0906 0xa9453380ad0c0a) (w 0x185c10383ed06be 0xddc1118a99053e 0x118c1878395032a 0x12ec14880010036)) (q (w 0x20468781f50972 0x2a840604139808a 0x20cc6de80f48183 0x286c24e84830096) (w 0x4468d40f590b2 0x3d416d416984da 0x185c1d6835e81eb 0x103c0c3800d0c0a))) (q (q (w 0x2a6c50a81930382 0xc4c0b48161110e 0x4e441881f501ea 0x343c26d82911796) (w 0x12e4060801b015a 0x118c00080450102 0x5fa040c8af18b2 0xa44187819f02b6)) (q (w 0x3122060c0450a06 0x4e654c80f58022 0x28f424e80c11c61 0x2040008369001a) (w 0x56e3b58a848183 0x20c441982650eb2 0xc3c0cf817f02ce 0x6c02285030522))))) (q (q (q (q (w 0x59c10d824e82d3 0xb6c418417f8626 0x30454d816902fe 0x41b4800d0036) (w 0x7a2060cc590102 0x5020b3c31302ce 0x34c3da4141861e 0x1d6413287cb0fc2)) (q (w 0x2f2c09c8ddd0da2 0x64c0b3814118b2 0x343c25d847b03ea 0xa4400680c109b6) (w 0x2041b4801b008a 0x209a040c8af0002 0x1dac0968d75073a 0x35d2060c2650eb2))) (q (q (w 0x1f843da879b0a16 0x30606087cb109e 0x219a069c5770acd 0xf9422183fb1556) (w 0x31c4110830f053a 0x1141488001017e 0x21c43b840bf8012 0x12c01c803d0b02)) (q (w 0x140c282802917fe 0x118c000808102fa 0x2042828029017e 0x14140148c590a06) (w 0x28541d840398a06 0x34c6f081e90906 0xc4c207857702da 0xba40608771043a)))) (q (q (q (w 0xa44000801b08c6 0x7d40038009128e 0x20401480391a1e 0x316402285030a0a) (w 0xe628185050052 0x38c41d983b70c11 0x740fa80bf147a 0xe41b68d57016a)) (q (w 0x141404080290002 0x2b201ec0450a06 0x440c340ad8aee 0xe8c30240bf82c6) (w 0x58c05f85670396 0x10468e40d383ea 0x2b423180d30a96 0xe423d80010036))) (q (q (w 0x141401480091a1e 0x11404080070a06 0x1812020c03d09b6 0x159c0f483a30382) (w 0x4189877102da 0x34e0228d0f03ea 0x251c14880410181 0xf406980070012)) (q (w 0x140c28280290072 0x402280ad0102 0x14140148c590036 0x26043c940398a06) (w 0x3624142879a807b 0xea426640418fc2 0x21146108b528103 0x1f2c42787e10f36)))))) (q (q (q (q (q (w 0xe432d40c1904a 0x10602088248073 0x25e02280970071 0x266a02ec05d0909) (w 0x2cd2069c00108c6 0x32ec45a40b5816a 0x22bc04b846301a6 0x12e40d688ae81a7)) (q (w 0x11401c80d31a1e 0xfd4352800c81a7 0x29dc708412d9a32 0x5060d085a68273) (w 0x29dc00e81f50c05 0x130c45680e482cf 0x342a481a10b4e 0x14142818125016a))) (q (q (w 0x25c16680d306d2 0x2b40b38cbb0522 0xe400084090036 0x10240b383f5008a) (w 0x400d80ad0072 0x12e40d64097808a 0x11445780971a1e 0x80430140978072)) (q (w 0x25e7598096816b 0x28a4011812d05b5 0xe463f8d290cc2 0x34e0008045012e) (w 0x1ed416b812d0081 0x6c3e5884f0fc2 0x28a401180010522 0x31fc0228d290cc2)))) (q (q (q (w 0x25c26380a30072 0x11fa020c0d308c6 0x1d8402586c70d56 0x1e413280490eb2) (w 0x27543d040498182 0x1dac43f823b0f6e 0x34e50d87590eae 0x188c3e586cd109d)) (q (w 0x29f4031825101a6 0x12424e805b1972 0xb5416681cf0292 0x185c25f800d0cc6) (w 0x6b40cb81f51c4a 0x29dc09181391bee 0x34a402084db1a1e 0x118c0118a290cc2))) (q (q (w 0x11401c84090522 0x10604b801b0002 0x25c02280470051 0x118c01c88770082) (w 0x10f41ef8468808f 0x343c26d8a770052 0x1140568041008e 0x12601c801b0002)) (q (w 0x99202dc05b01e9 0x332c02d813b1caa 0x198c16a80f9062a 0x332c02d80c081a7) (w 0x198c16a80f9062a 0xb4024800d01a6 0x25c00d80010522 0x29dc5848df70082))))) (q (q (q (q (w 0x343c022803909b6 0x343c53b80b5008e 0x6c056804709b6 0x6e02280390002) (w 0x11400d84fb18b5 0xfdc3f540018002 0x20e200dc81f0ffa 0xb649887ef0ae6)) (q (w 0x190a01cc1c10355 0x1652020c647139e 0x207431487f31446 0x1d5c3b0893b0e52) (w 0x264a022c61f191e 0x140c41880450ad6 0x14d473840458002 0x7cc00d89bd0fde))) (q (q (w 0x187c3ab893b1082 0x11428e802d10fa 0x159a00dc001143e 0x15fc39b402d96de) (w 0x15fc0b1802c808b 0x1ffc30f87571276 0x1d5c60a82ec805b 0x1f644a9845302c6)) (q (w 0xb42b587ff0f86 0x20c450f801b0002 0x54450387ac8037 0xe141c18063116e) (w 0x20ac5b18b07111a 0x24ec3af87350ffe 0x20bc416861f0eae 0x442b8e69061e)))) (q (q (q (w 0x1ffa00dc8310036 0x15f44c9402d8002 0x248450d8d34808f 0x11467783790a66) (w 0x57c016804702c6 0x6c000811f0a06 0x140c2bc89928037 0x72c30140478036)) (q (w 0xe43024049829e 0x9ec1d68313110e 0x12405f81870176 0x29540fc8163008a) (w 0x6c02380ad143e 0x11e2c7882a8073 0x388a02dc26117e1 0x25e3ac87c50416))) (q (q (w 0x114c29a82ed0f85 0x1ffc2298757012e 0x25e0008039143e 0x2c1c16b806902a9) (w 0x1f7441b87c70f62 0x188c3ab80971276 0x1ffc2298cbb10b2 0x450f851d03a2)) (q (w 0xeac30440398072 0x78449185671406 0x47c32e857503ce 0x140c000801b0072) (w 0x36c168401b98b2 0xce419f82bf039a 0x79c5b78c3c8073 0x1d5c49d801b0cba))))))))) (q (q (q (q (q (q (q (q (w 0x15ac36f4097805a 0x6c2a080970c3e 0x84c5fd40979062 0x1a4035886d0a72) (w 0x1e84245848d04b6 0x2b66c587bb0f8a 0x147405ac67d0c3d 0x2fe000801b1452)) (q (w 0xe141c18cff0f59 0x24ec056887f1056 0x28a428e861f0eae 0x2fc00081d10036) (w 0x28a43e140ad8fb2 0x17943a040bf8036 0x18c3ac86c701e6 0x187c3ab893b160e))) (q (q (w 0x1b2c2f287948183 0x1d5c49d8b0700c6 0xd8439f40d38c3e 0xac39d800d1292) (w 0x114c30f87571276 0x2c144d48a0e81eb 0x932091c23303a2 0xe1407a812304a2)) (q (w 0x18c0bf80c101a6 0x1d5c49d8a29160e 0x430f87630cf6 0x147405a83790626) (w 0x6c05680011452 0x1ca40758514816b 0x1d5c49d8b070ec2 0x25e450740c18c3e)))) (q (q (q (w 0x18c0bf80f50182 0x2d8c583838506f2 0x2d43eb87db08a6 0x24ec0568233017e) (w 0x14740e8861f0eae 0x6c5148001012e 0xd6c04b8857005a 0x2404419402d8036)) (q (w 0xb43e187590ed6 0x14744a9801b1452 0x404b801b1452 0x334a016cc590fb2) (w 0xd5461e85a70af6 0x141428181e703ca 0x1974000811f0a82 0x6457801b005a))) (q (q (w 0x196a00dc1530009 0x96c3ec40018002 0x25e4f48830805b 0x15144f340ad905e) (w 0x1f1c16b87b0816b 0x199c034848c817f 0x34e1048bfa8183 0x3d60f785af0bf1)) (q (w 0x1a0a091c4510e39 0x95c06940c18182 0x4b6673865e81a7 0xbd209cc0bd199d) (w 0x464733413b84aa 0x66ea800082a7 0x180a0aacbe90051 0x29fa0b3c5bf0eaa))))) (q (q (q (q (w 0x20d20b4c77d04b6 0x27443be416d8002 0x20d40bec82d133a 0x5fe418882f0002) (w 0xb8c4cf86d31a65 0x1b4c3748a94830b 0x122a0c9c44f0f3e 0x19a4010845d0702)) (q (w 0x860ac86c10d86 0x14c20acc46516bd 0x62a0cac6430802 0x20a0b1c16303ee) (w 0x269458340838002 0x46e08d8a7c832f 0x14320cfc40709e1 0x20aa0d0c5090002))) (q (q (w 0x18641af41ab87ce 0x7f40a741ad8c2e 0xe1a0e7c18b0312 0x2c1c2458a0f0006) (w 0x74633986f708a6 0x37e20eec1050341 0x15f449441e79232 0x2dc20f7c54103d3)) (q (w 0x14f438e41f3856a 0x87610685b903eb 0x28b2110c53b0b71 0x88e32286430586) (w 0x2eea11dc45517b5 0x170c516424d893e 0x87c464427b8c8e 0x1eac1718986843f)))) (q (q (q (w 0x12f43be42858fae 0x27ba145c94105c6 0x32fc14e429189c6 0x114c4df42af976e) (w 0x2c745528dda859b 0xba616a829b05a3 0xd6e3d18c670f6d 0x389c1afc0010599)) (q (w 0x1c4c52d899e86c3 0xe064a0877d0da6 0xe0442943958f26 0xe763ce87e30f6e) (w 0x1f643c986551ae9 0xe964eb87928747 0x20d41d4c001101d 0xebe24b8b988757))) (q (q (w 0x2e521d8c9b50d31 0x1e021d9c5d90ade 0x87433343b795e6 0x239423783f108b2) (w 0x874110871c843b 0x1a0c00a873d0452 0x11bc0dc80cf07e2 0x239422a863d0c72)) (q (w 0x23e431040cf8ed6 0x886320861e843b 0xf9e2ec89eb10b5 0x12c6db8545028d) (w 0x524141822d031e 0xb544c282a70416 0x90411f86db0d8e 0x5266828ab6828f)))))) (q (q (q (q (q (w 0x63e33685390e39 0x1c720cbc1970c45 0x29e211fc45d0a76 0x12021f6c017033a) (w 0x11041de43f189c6 0x138c0e68642877b 0x8240f943f59716 0x23ca0f9c2e304a6)) (q (w 0x82474443f78b06 0x103e22d89dc8813 0x9ea213c9ff1581 0x1614449427b913a) (w 0x16141e144438406 0x9ec11143c3888e 0x11260f1846e84f7 0x193c3ee85411625))) (q (q (w 0x342226c7df133a 0x101442a445d89b2 0x1fe2234c47d0902 0x2134423883f0e62) (w 0x1bd44dd838688f7 0xd2408986b30f32 0x12bc28a840d0156 0x444288895f0966)) (q (w 0x12e6013831a88ff 0x1f0a25dcda50cb9 0xf8a25ec7d90dba 0x16842d184e70a8e) (w 0x6fc2698be90c86 0x326451685bb0c8a 0x130e22d868c897f 0x194a273c2731211)))) (q (q (q (w 0x2b0227dc64f03b6 0x145447387171412 0x2d8a281c7890fa6 0x15ec2b083791162) (w 0x1e04327844d1626 0x1f4c22987890a06 0x1c94385897c889b 0x1f4c2298789089a)) (q (w 0x140e22a8ccc889b 0xf0e25180110785 0x33651984fb0199 0x1972282c8e91295) (w 0x142665d8029062a 0xe8e40e83a31065 0x158a285c7130915 0x1294491450d8a82))) (q (q (w 0x5942bc850c8a3b 0x47425182588a1b 0xafc17d833c84b3 0x2c605884ca8a4f) (w 0x187a296c5d51091 0xbec14d453b815a 0x1e7c2ea87968abb 0x118629b84608ad3)) (q (w 0xe822c0c7750c71 0x24ac60c43a1834a 0x20045e788108b2b 0xafc52e4599823e) (w 0x26ec4b287948b73 0x1e0438587291782 0x20fc41c86530efa 0x19622dfc81f1022))))) (q (q (q (q (w 0x1df441a85c39d2a 0x80c2df8a57184e 0x9d427880dd0682 0xb0452e82d505fa) (w 0x13bc47f8a59080e 0x17463c987ff02be 0xbf46b3870b1781 0x101c1608a5d05aa)) (q (w 0x17440af84ef14b2 0x2f443c745d18ffe 0x1d1460587e914ae 0x20542ec86530efe) (w 0x174440d880d0f52 0xd040f582030b7e 0xb5417b82fd01ba 0x101c52e88ff09e2))) (q (q (w 0x1ffc13a82c114b2 0x1e3a277c15f09de 0x13c63ea880d17b6 0x2e94594847f0915) (w 0x1e04389871b0e52 0x11344a0877d0ef6 0x11345e78790889b 0xb3413e84b709e2)) (q (w 0x259c1df444d82be 0x108420d83d102ee 0xc3c0148d490cb6 0x12a4226865d0622) (w 0x15f4444862b04f2 0x11363ff84ef0a9a 0x20aa23fc9ad0ffd 0x12de3f6882f17c2)))) (q (q (q (w 0x113423f8a57103a 0x12dc3ff444d8ffe 0x1e145ee87a288ff 0x12a225bca571242) (w 0x15f4444862b04f2 0x1ffc27784b708fe 0x1e12226c81d089a 0x12c211dc7a90476)) (q (w 0x1abc34780ab0816 0xe64026800f0cfe 0x1441708baf0a26 0x1c9425480850112) (w 0x18ac38d86ad0dae 0x44c38887190e26 0x1ff43c68a4f1346 0x1e9c5aa82530412))) (q (q (w 0x318c13e87d30ff6 0x13bc22682cd0b06 0x2c9c063404d82be 0x2165aa844c80a3) (w 0x2263d18bd10f11 0x22604489ad0475 0x13bc2268c63010a 0x13640e804d02be)) (q (w 0xa8414d80ff0635 0x1e043948b66810b 0x2bc44f2423b905e 0x226c2758c5c8817) (w 0x17c071848088ff 0x12de1848c0e8963 0x16842d383fb07c5 0xeee1dd877a89df))))))) (q (q (q (q (q (q (w 0x13c61088bc91579 0x26ea25cc0250971 0xcec30245bf938e 0x7e468d80bb075a) (w 0x15e42b38d130052 0x53c0c440bb82ca 0x2ec69c8013031a 0x2a842a2856700de)) (q (w 0x291419281030ac6 0x51a037c1650af2 0x2ee10582510246 0x1a1417c81431129) (w 0x50e28080288247 0x50a0a3c9af13ad 0x41c0d0414389fe 0xbe61db8b60831b))) (q (q (w 0x67e323819f0c89 0xcee08e84a30a61 0x721dbc3ff0c01 0x191407183b7082e) (w 0xbac61543b78c86 0x16662cc8794882f 0x196a039c0730019 0x41c32d45d18342)) (q (w 0x12f22e8c5d10cba 0x9bc49385d5859a 0x25a43168b55009a 0x171c517889f0b76) (w 0x12ec2e845e5876e 0x18a60a1865e8ba3 0x196c0a1851b12a1 0x313c6378a168c7f)))) (q (q (q (w 0x6d43d24641890a 0x18fc2e841b58f5e 0xedc49686470592 0x18fe2f28c5d18c6) (w 0x3a0409f8417161d 0x1b5c38b8151089e 0x184c38084f10efa 0x35dc0da87c30d2e)) (q (w 0x1194233800d016a 0x286c50985c50c82 0x16ec316825116aa 0x3174631863f05a2) (w 0x24b42f286470592 0x18ac5aa84a9076e 0x9743628330816b 0xa9405a849b036b))) (q (q (w 0x31746318b550c56 0x24b42f286470592 0x125c0da40b5876e 0x18ac5aa82a5016a) (w 0x191c1648c5d18c6 0x2d61db892d0bca 0x13e428d89510051 0x125c16682ad09fa)) (q (w 0x179462e83b70b76 0xf920dac0b50c56 0x132c263841f1122 0x35422885d5003e) (w 0x6d405a85bb0b8a 0x191c1648c6316aa 0x179462e83b7125a 0x7c2608640803f))))) (q (q (q (q (w 0x31742e280b508a2 0xedc2f286471426 0x2fa4284401f98c6 0x35622a87fe816b) (w 0x6d625e845b101d 0x7a156c47f12e5 0x116c3d4401f8b06 0x125c5ce862e8663)) (q (w 0x25f43c443b7803e 0x18540f443e58fa6 0x1196175890a882f 0x16e2233c59512ed) (w 0x32dc52c82fd080e 0x14644e989a288ff 0x13c613c8888897b 0x127c44d841909c9))) (q (q (w 0x11740af84f30c8e 0x11764d584198002 0x117400080d10081 0x117408f88ff003e) (w 0x11740688b3889cb 0x9bc60345098002 0x16e65c48e008b2b 0xbe22eac4f1023d)) (q (w 0x11742ea42f98862 0xce407c81208bcb 0x11740d840f98682 0x134c2f285088243) (w 0x1f0a1a0c12109ca 0x20d43ec891919be 0x4068883309cb 0x6c60d883411b66)))) (q (q (q (w 0x5d62b181750c11 0x34459c84a11245 0x14260d8811f0002 0x1f643c98c870f59) (w 0x1e340c287a68bcb 0x286c41985e50fa6 0x70c0a74185906a 0x2eb44b8813f029f)) (q (w 0x4c0c2826f02ca 0x406883410a12 0x25c2068c11f0afa 0x3420a7cbad029e) (w 0x3462ea81b1124e 0x61624f8279180d 0x214c41482b50325 0x26dc65141938fca))) (q (q (w 0x1e240d8c0670c9e 0x441a8209021e 0x97c3d1410f8f5a 0x932284cea30f0a) (w 0x9361048ca317da 0x1df42eac9411069 0x936000824d0da6 0x17a4369877d1465)) (q (w 0x1e2403384891946 0x1eb412687e50fba 0xd041ce8509021e 0x6140a881650002) (w 0x53a087c91b01a2 0x289a0a7c57d04de 0x64c2dc877b0ed6 0x185c04282e9079a)))))) (q (q (q (q (q (w 0xe740f881c50ac6 0x77a0c9c6e30002 0x64c10280271156 0x77e01388aa8327) (w 0x185c0ef808509c9 0x61c50a81c90ac6 0x4fc0098db30326 0x1220c9c001073a)) (q (w 0x34e4300404982f6 0x5ee2b185430ace 0xfec6848b3f19f9 0x1720bdc17b0ac6) (w 0x742b18aa118de 0x7fc687846302f6 0x1240c98013030e 0x4fc0a788890326))) (q (q (w 0x125c2be8341021e 0x61448d849b0026 0x4fc0e7404981a2 0x1eb412a81b080bb) (w 0x20d400087931232 0x1740a889270002 0x614009804904ea 0x15f4068891b0936)) (q (w 0x12413a805d02ca 0x246c24d80130afa 0x36fa024c0d1030a 0x27ec0b6405d9c56) (w 0x20bc1d9882a821f 0x5b60008b90827f 0x1240b6849b0c65 0x43c3ec416d81a2)))) (q (q (q (w 0x9d46d9839d00ce 0x9bc3d682790f26 0x43e1a0800102da 0x1fb41d887771071) (w 0x36cc6bb847b0136 0x41a08e8f103a 0x43c2b5858700f6 0x12406883410b92)) (q (w 0x43e083835480f7 0x12bc06483471105 0x313c2cf416d8966 0x112a0bdcb770ea6) (w 0x61e295853109fe 0x11c20c9c36708e5 0x1c3431141b18c22 0x114c48741c988a6))) (q (q (w 0x7c636f895883bf 0x1e343e98b330ff9 0x5520ffc8090f7e 0x55632e8311061e) (w 0x12344bd80670f15 0x1da102cb0f1c42 0xed442940438086 0x193c6c28de480ef)) (q (w 0xba62b78b84849b 0x27821aac01110c1 0x1d21cec45506ca 0x1c0614075800e) (w 0x2600480c2800f 0x32015c02b0019 0x2cc006403b8076 0x2ce42e872a801b))))) (q (q (q (q (w 0x37b2061c219096d 0x2e419a43b19146 0x8461088b50866b 0x39e21d9c07b0105) (w 0x187429d41018202 0xdce29a8372876b 0x235a1e6c1590c35 0xe6c23743fb88b6)) (q (w 0x150c2a28de08737 0x23940678c188897 0x11ce6128514819f 0xb962f082e50ca1) (w 0x72223dc2e70ca5 0x188c3ac876b1b62 0x14e02988f08393 0x122618182670671))) (q (q (w 0x12de0b280b3049d 0x196a272c8e11465 0x155c11e44ff8286 0x127c318423d8c1e) (w 0x14ee2538ad08a6b 0x1ccc248870f122d 0x1246525877d0e26 0x2b622dcc49f0c69)) (q (w 0x40c03a45c98936 0x184e4e989d680eb 0x248a30dc4970c55 0x4742734633892e) (w 0x187c47b8a6e8c6b 0xfc07e80088c7f 0x190407e80068c83 0x19061668ad281fb)))) (q (q (q (w 0x180a0fac21303e9 0x4da0fdc02903f6 0x1fb232ac76d0732 0x23c232ac6551866) (w 0x1966229826300aa 0x197e2d48c650ed9 0x157a2f3c5e70c9d 0x12bc0b6858d0266)) (q (w 0x239438d87351342 0x24f438887150062 0xdfc4078e770c82 0x1ffc08f87ed08a6) (w 0x16c42d9849f094e 0xc64158d77105a 0xc601887e70ed9 0x115c34b853d0181))) (q (q (w 0x25dc384876f0e26 0x1e4c252881d08a6 0x1ecc02d80551062 0x20b42d885b30412) (w 0x5b62b58c568267 0x115e3b6849711a1 0x1db41358c31026d 0x1a543838c188abf)) (q (w 0xb3402a855f1c72 0x115c3ff811f101e 0x19546bb80310f26 0x157e4db894a88af) (w 0x16a466b8c650fb1 0x1c7a2c6c76d0b06 0x5440f587ad017e 0x16446088603185a)))))))) (q (q (q (q (q (q (w 0x1a5c25785331aee 0x1dbc3b685a908b6 0x203c31e87690dda 0xaac105827d0002) (w 0x1f6205fc76d0b06 0x2fe3b680bf124e 0x2fe05f858d1069 0x3ac22c6c0310f25)) (q (w 0xeb430245919aee 0xa40f08d1b008a 0x15dc52283250206 0x1160b28d130166) (w 0x15dc01481f90c05 0x1f0a0fcc1651a26 0x93c3ac830b0176 0x15142a180730c46))) (q (q (w 0x2cc0b28c2d0a66 0x1f64137883104a2 0x1db40fc804504ce 0x325424540458b52) (w 0x1143f6407388b6 0x2ee02d87d8808b 0x2c020fcc2d50ca5 0xeb60b2824f05aa)) (q (w 0xfc5608081101d 0x159c21083ad00c6 0x151430b861502ca 0x1d5c49d81eb0a86) (w 0x98431187630cf6 0x1db461687d91062 0x15de1378888875b 0x196a235c57908d5)))) (q (q (q (w 0x9bc03745b38842 0x150c5188391075a 0x15e4616846b0c2e 0x1141cc876d0b52) (w 0xeb62d8882c8723 0x80c23585431461 0xe641c88579185a 0x1163b685a9008a)) (q (w 0x20b21c8c5790ed9 0x1d5c3b584e50bd2 0x20d453d86230eb2 0x193402287ad04ae) (w 0x16c62d48c6489cb 0x253a1c8c3910cbd 0x1eb41c887d91caa 0x1442594605808a))) (q (q (w 0xadc22d8ac10a2a 0x4407863d0372 0x1d6438d876b075a 0x1d8439487571276) (w 0x1eb41c887d9129e 0x1754302827d008a 0x1eb44a7875711c2 0x1461c887d9008a)) (q (w 0x1f0a15bc94f0f59 0x7ac21f8ab71cb6 0x1db42d486030c02 0x17542b58e568bab) (w 0x1f6440e815504b6 0x17542c486e68bab 0x20d40aa80450f5a 0xe44028881d09ca))))) (q (q (q (q (w 0x14405f883080a3 0x20c428e876c817f 0x115c3ec439180a2 0x3064385876f12ee) (w 0x203c1c8879300aa 0x1db431987ff02be 0x14441880bf0f86 0x1eb43098510817f)) (q (w 0x1244074391808a 0x207402888310722 0x127c49143918f26 0x9dc09987d888af) (w 0x1143d686cf1246 0x14441884570ffe 0x109405f83910eda 0x20c42ba85a90c02))) (q (q (w 0x2192022c76d00a2 0x13844e1405188b6 0x30641148c4a817f 0x35dc407863d08aa) (w 0x187c3ac876b11ca 0x365a099c045008e 0x441a8045008e 0x9de3b6895b0266)) (q (w 0x20c27e84f903f5 0x1db430e80450b52 0x4cc221876c8107 0x3192041c2770106) (w 0x95c31041338ad6 0x194c3d6877d1226 0x139c0b982d50602 0x1db408e81330406)))) (q (q (q (w 0x139a099c8350b52 0x1db40998143060a 0x95c10e4133823a 0x38a418082a50f5a) (w 0x80421f804709ce 0x4cc4ad80bf0a5e 0x47404187ff0932 0x2c62041c76d008a)) (q (w 0x1f0c023862705d6 0x1db42228447057e 0x181a099c835008a 0x7ee3b682030b52) (w 0x1a62100c0451055 0x1d7c39a882d0bc6 0x111c3f680470c4e 0x8040228d7703f6))) (q (q (w 0x1e4c131876d106a 0x111c67440838106 0x80c3b641fb8406 0x9dc482812c84ef) (w 0x20e3b685a90106 0x4096c9e5101d 0x4cc3d642778402 0xcf419f825104ce)) (q (w 0x1db42d486070a3e 0x238441a865305aa 0x187c3ab893b04ee 0x20c3f682010b1e) (w 0x1db40fd876d0406 0x9fc6a840838b52 0x12cc07580350d06 0x123451a85150e3a)))))) (q (q (q (q (q (w 0x18f40dc871b08b6 0x1d843b5893b0e52 0xce2099c7590eae 0x144467387230cea) (w 0x9441018425087a 0x4cc30f862302da 0x1db42d48001101e 0x20740228d77075a)) (q (w 0x15ac32f416d8106 0x7ee41a80451b82 0x372c04e416d82da 0x4099880e813b) (w 0x1146bb83ad03f6 0x163c041881d0c3e 0xc2041c20102da 0x229c4054133808a))) (q (q (w 0x80441680311496 0x11408f880f08aa 0xc63ff80831062 0x16440b6cca50f85) (w 0xc441a87ff008a 0xc4697876c8063 0x1db20fdc0831062 0x9de041883111a2)) (q (w 0x1db4531815107ed 0xdfc24f80130f26 0x20c418803104ee 0xc610081fb0fda) (w 0x20c40188c630f59 0x1db2018c76d0106 0x1cc3ec408398c6 0x7ee100837f0062)))) (q (q (q (w 0x441a83810b19 0x20c3d681fb101e 0x20e01887d9008a 0x1cd40008e7b0d31) (w 0x187c22d875f101e 0x20c402382011aee 0x7ee1cc80450106 0x20c40238c090401)) (q (w 0x7ec1cc80450106 0x7ee4a987d88107 0xd9a100c0310175 0x5437884af068e) (w 0xbae02a846684ef 0x47c40780310fb2 0x804418804508da 0x20c69787ec8063))) (q (q (w 0x1ffc10088310eda 0x4cc3c940318062 0xc610088310062 0x3332022cadf0f59) (w 0x20e22d85810b26 0x351c0148d5f1481 0x5640de81a514d6 0x150410c8a0117e6)) (q (w 0x80670c87a48267 0x1a5a19fcd250fb1 0x6d21c8c76f08b6 0xeb60aa80011b86) (w 0xeb20cac0950329 0xc1427f43ad816a 0x225a182c65d075a 0x177432b43ad8012))))) (q (q (q (w 0x10f606f829e87ef 0x12f2222c3051069 0x1d72272c1130862 0x24a2273c56f06fe) (w 0x15fc4b844ff8afe 0x147e30c847c8a3b 0x14be15c8b211769 0x2f340148d7313f1)) (q (w 0x37c46e680c30996 0x28942318a011696 0x174c41645898432 0x26422c6c82f1056) (w 0x16322c8c81d0b7e 0x71c07c45bf8afa 0x31aa07cca2f14ce 0x174e22d82550412))) (q (q (w 0x1e4c3d6814709a9 0x197416a8341101e 0x121c0ca889a89ab 0x138c1488b8b076e) (w 0x20ca0cac4970c5e 0x20b460e84d50b22 0x1fb44178b11106a 0x18b2148c5bf0b72)) (q (w 0xa462df829119a2 0x185c12381c31845 0x7a40b2826f12e2 0x9c429a43b7975a) (w 0x904210856689ab 0xc4c083862d0052 0x90648c865b0cba 0x29ac5bf0b1a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2089179),(2,2804229396314603143186),(3,981874339568910491),(4,981891931754954907),(6,873801142919995547),(10,224855228514332),(13,59485244981182858766646842181810511890),(15,16980582641),(16,103366920920028856803639314),(21,13020446739),(22,105561236906039),(24,15704498285),(27,563012082338439227),(28,76171071311253015941808304),(29,106663500800149),(30,25234178169),(31,106663500800151),(32,9335133493865228009658),(33,124257028997271),(34,136903493099574),(35,126457259958377),(36,136904903024859),(38,1121519467350360251),(40,4464580494081135149106),(41,4464494916889773056025),(45,8389599297),(46,864760955832991799),(48,69823804956933137469309123),(55,8892371081706903888050),(57,68725584216129),(58,105014300442775),(59,9372081002115880681535),(61,136905305702619),(63,12988048112296506105877),(64,8634076146023964139674),(65,4612185977366835322930),(66,628931575333132726761755623594),(67,10330856755609085313032),(68,8043645207331579109461),(70,8117526774614708134039),(75,136352864542825),(77,1080992568865448047),(78,534854479429344209761427701896),(80,105565599031351),(82,83419239239165634297397269),(86,136355549610089),(88,8117553796212875059357),(89,127007083389107),(90,17114603703),(92,873801142920011931),(93,12885926009),(95,8302034749397516255385),(96,846775772654704574947863576604),(97,1058448729051619482),(98,76472601789873624123146395),(99,1270046982970499095),(102,945892580172066501412654604332),(103,1878069771607171157),(104,136904902926548),(105,66527030845495),(106,14227824723),(107,104465954168995),(112,1121523863383367847),(121,123157785346099),(122,111225344864161332294328365),(123,554662426678488025538321612936),(124,626469296998351343528028078232),(126,119857237680279),(128,17114063003),(135,8560329705974935437503),(136,193520556580893),(141,65289410719603500363489428),(143,136904634491092),(144,139104932815041),(145,8080547705979137286298),(149,140202632241327),(150,188031118925897),(153,8707921675711229157559),(155,1121528813467533505),(156,579423041849166354041236054175),(157,4611956264644955545620),(159,131956831412297),(160,8670987641422529978526),(161,140202833862830),(162,115460667695267),(163,170980165476377),(164,37782916652443498103365680),(167,1121523313090510984),(169,869299193499607193),(170,17114603707),(172,14295916706),(173,27985969277),(175,136903896236219),(177,8560329687830376079496),(179,1085496718383661229),(180,210564597424183),(182,17114341434),(183,15238154651146542121142),(184,70126184012814281074090137),(185,1085497267535339696),(186,8892375605650315149497),(188,127008761233593),(189,76171182131347190133096645),(190,1053942376886640753),(191,1117024664688484534),(192,14094366441083625717887),(194,136904701550745),(195,631421963886746561797303107744),(198,123160269275327),(199,126045163873535462872596498),(201,841897152841763201380898062356),(202,1139547610023633083),(203,66526158192662),(205,8707921652069246017699),(207,9335061427474560155804),(208,123160269275294),(213,210023768522982),(214,909835989534924979),(216,186922681393172),(217,11806208975238511042597),(218,981890284366774424),(222,1062978718233223331),(228,563016479579676728),(231,8560158546095525609608),(232,6936836649909437185741271085596696),(233,11806208974138999431207),(234,115465993148854618477428783),(236,115463853326510728799469615),(238,123160269275287),(239,227057674657871),(241,193520556679237),(243,14094456518576549871798),(244,136904701657271),(246,111225344864161882050142255),(247,136904970133687),(248,1044962122311213214),(249,572025876515315732),(250,1878059873988960291),(252,25637150847),(253,25234505849),(255,5111721881337973624250612071252024),(256,126037896212163589038473275),(258,12618608884295006355538),(264,11437553315291949621273),(267,1396221450084860056),(270,563016480854605880),(271,846779545894019226),(272,563016481123401788),(273,139104060448955),(283,8377521562812139998024433421180951),(285,210572584484961),(286,93695551495308344738373654),(287,229255355588658),(288,75264487762135918367400047),(289,1720444883556638767),(294,14094393462681389973631),(300,1013420430030217366),(302,1860092211704021144),(306,1693459025222631545),(315,856682013273487724291014623260),(317,139103993340091),(322,93700016026269975455727638),(325,69823350890518),(327,1044962122311393487),(328,75264487762131518240596079),(342,139104395894971),(343,76169411041232687958540437),(344,96725429056287803458338861),(347,206720400826433),(351,112163139592379),(358,14631469139),(359,69827377872956),(360,1144019870952112191),(365,864793395251576953),(368,170428664832031),(370,1720444884227727407),(372,13209409049978389454921),(373,562999986905161753),(374,227055728476219),(375,210015244214303),(376,1720444884227645487),(378,562982942528651284),(380,4685981954811332403259),(384,113262651236535),(386,17114800353),(398,123709890977964),(400,4686036011203081019477),(402,1040432681274720406),(404,544992735221301270),(406,68726054076475),(408,119858981920822),(409,1121515067424612513),(410,8633950029289935356063),(413,8302025739450019487897),(415,17114603584),(416,139104932937947),(417,12175729348854992699467),(418,22951796803),(426,7969898763983680381078),(429,9298023806544864845878),(431,17114497107),(432,14228111443),(439,14094366420192233250922),(441,4685954937063872282694),(443,67405768890801585246396594),(445,22951829571),(446,188021991923785),(448,69823350890521),(454,1044962121036144806),(456,209463542505522),(458,83571407069239),(459,70126184012814281074090120),(461,12544168821176234745927),(462,4464580490232441970761),(463,14094319715),(464,1058449279075770522),(465,1135030264286101656),(466,188026689642551),(468,2089050),(469,1032282),(470,8043622687684577951899),(471,1121520016971964564),(472,8191345281054807646370),(473,1080992569067618523),(474,206724293787769),(475,75264487753128166739599496),(476,1720507014756221055),(477,210564866211905),(478,68010047306142167665787016),(480,8560262141533687939208),(481,1085491218744918169),(486,124259109585058),(488,127558852665539),(493,8264825944947502317623),(498,12544740838806815129664),(499,69827109462119),(500,14130498728526183063577),(502,1139539913509134509),(504,9335065929974743187604),(505,15200603549482059644996),(506,139103322153133),(507,1765473183786131486),(509,441402795221245977),(516,188572821504055),(517,508963389252001865),(519,572019281995980873),(522,945889565199456730109268525122),(523,136904701534391),(524,139104932815035),(531,69826371084310),(533,193520556679241),(535,193521630584909),(537,29017208394613598349262876),(539,1612349146718330947),(542,7010605014608973611157),(545,132506252288193),(546,16711950462),(548,12988039105096849178701),(549,127008827957397),(550,9187559535778060730555),(551,11438125340071033815102),(555,1121528813870293145),(556,22817710099),(558,139104932815061),(560,1878057675569782834),(562,69827377455159),(563,562999986905161748),(564,71636972352453842398707867),(565,132506654916791),(569,1720568580225638431),(571,188572754378784),(573,210015244263455),(575,1148557009912078523),(580,1148524020469522608),(584,55617340012314479574179910),(600,7969952822024561991833),(603,1040442027593359510),(604,1144028117692047542),(605,1148531717319377078),(606,3579037689453253754905),(607,1148557009375551713),(608,16711852233),(609,33249297426094277687582770),(616,1085496717980688557),(618,1121523864859762841),(624,123709890928812),(626,34155733441798879819784217),(627,544997684701618249),(628,139104395993275),(631,8670987648019868434602),(632,16711999641),(633,1139547609621004501),(635,70729171052474814881349786),(637,25636626479),(639,127008761258167),(641,4612172461069321281586),(642,572023677089415223),(643,139653010940122),(644,105565331324985),(645,28253503558),(646,132506923622583),(651,235851754373152),(653,1121523865665396945),(654,8523301086746266435720),(655,990910679573102771),(656,572025879401054268),(657,16711852185),(658,16712081624),(659,7527140879617729233055),(662,9150665994297548857451),(663,14020912673430610313261),(666,1121528264315560047),(669,136902688120985),(671,14905446649199556313122),(682,93696437056135067039440951),(684,873798943896707223),(686,7121289991998116544671),(687,170982581428279),(692,9371999915327724838936),(699,16711999671),(704,563009333156790346),(708,8670960626972329730231),(710,131957100691567),(711,109959283810407),(714,136904701575351),(715,37783101322572609528234026),(716,9187514493180085846071),(722,14094393464880949616712),(728,132506721984621),(729,17114456263),(735,1121528264315969647),(737,14094456518569368543294),(740,136904701550793),(741,8670987632625430446250),(743,136901748514991),(744,1148541063168213174),(745,441402795422572569),(754,7084369463008056811605),(755,1752110270291730462),(756,14020097521898861977630),(759,33854018603831621241389086),(763,111225344864161882050404431),(773,1085495068377850032),(781,136904768757973),(788,140202833592494),(793,1121528813870391509),(794,1085491218207981721),(799,68727597760541),(812,8120868889),(818,463925190397829138),(819,213859441066002),(820,216058464321554),(821,216059135492124),(822,218257487577106),(823,222655534088210),(824,220457182003228),(827,3088737),(828,22885146684),(829,3547457),(832,3252489),(833,213310356422684),(835,217708402933788),(836,220457316237342),(837,4132561623149539852316),(839,213860246470686),(840,869299194036461723),(841,217708537167902),(842,227055728476210),(843,231453774987314),(846,3252501),(849,153387106943006),(851,3350807),(853,3514649),(855,3186971),(856,3219739),(860,7140254965627992644642192943710232),(861,128656686538949),(862,3219749),(863,161083554103324),(867,3416373),(868,3449141),(871,136905372786872),(873,3449143),(875,3547447),(876,136904298799297),(877,3416379),(880,23576414949485369715179550),(886,3383643),(889,2679109),(890,3252551),(894,3187019),(895,3219787),(898,129206039650474),(901,3449173),(905,3449175),(909,3416411),(910,229254751731762),(916,3514721),(917,13020618931),(919,1058470171944542381),(921,3449191),(922,3481959),(924,227066198753383),(925,22951403539),(929,6789226074624954228872),(930,3481969),(931,170428463505433),(936,25503432812),(937,9298240006267094999235),(941,66526963499040),(946,972894631594852509),(947,623989487689483388551901577412),(949,3416445),(985,68723839262740),(999,1121509569463771294),(1011,136905372663961),(1026,127007687368867),(1027,210018935758913),(1035,8043757814362546061384),(1064,8707921672961711890605),(1067,136355549855849),(1071,1693419987928932408),(1073,129758144274627),(1074,4464580494080531169330),(1075,138552223989949),(1076,25502392365),(1077,215509513912350),(1078,3800349060048760324114),(1081,208915598770241),(1082,1720477324451766382),(1084,139104127639708),(1087,3383607),(1088,158883859677202),(1089,2804202360970796040210),(1090,25692477869171840758489106),(1092,16711999672),(1093,846779546229620799),(1095,2878034374362090684444),(1099,13020651699),(1100,873801694353637530),(1101,139101912670395),(1102,1139541013624758459),(1105,14698569890),(1106,8670960626971926872218),(1108,129208120131762),(1113,11437801014920722440230),(1116,4464580473188065361940),(1117,140201558532283),(1118,22952968262),(1119,1121528813870399686),(1120,210019607298175),(1121,83569393803297),(1123,1121523313560477879),(1125,129206173786275),(1126,136904298733721),(1129,188023401308239),(1130,179775386009630),(1132,69825901248591),(1133,136903694753975),(1134,136904768495799),(1135,4464607518978239905862),(1136,3383679),(1137,3137913),(1138,3416405),(1140,25703686200),(1141,139101912703165),(1142,27918278712),(1144,544982289659396116),(1149,139104395894977),(1150,16712007873),(1151,16711999681),(1152,208915598417979),(1153,186922681532441),(1155,869297544769233046),(1157,69827377479739),(1158,210015244656719),(1159,227057674633295),(1160,11363577191111296696349),(1161,3449209),(1162,8117540287063797637321),(1164,139654084771951),(1166,9335137974922719461552),(1167,1720568580225638479),(1168,16711753911),(1170,113262516822174),(1171,16712081601),(1172,127558852821175),(1174,139104396091548),(1175,210015244574799),(1177,8707921653169563066538),(1178,23220412442),(1179,12987016787980630630425),(1180,508965588677836873),(1181,3383639),(1183,69827377504311),(1184,210015244263479),(1186,129208187412678),(1189,210015244214327),(1190,25703686248),(1192,132506722107567),(1193,25233924161),(1194,1085473625820594360),(1197,8892344075503443386521),(1198,140202632290487),(1199,193520556580895),(1201,139102986444957),(1203,121510263562434),(1205,1139530566318252226),(1206,1148545463832027319),(1210,999920078253891738),(1211,25502392385),(1213,188023401234505),(1215,22817710105),(1216,25233924121),(1217,127008761258182),(1218,1387175210046152740),(1219,1396151622773956630),(1220,11806208971939237896224),(1221,1540276157235519513),(1223,13208922725546103660648),(1226,1040455772025577635),(1227,22817710100),(1228,1121496924475932822),(1230,210015244656747),(1232,22817710148),(1234,3088727),(1235,193520556580889),(1240,206716306726937),(1244,4685765759488022167590),(1245,193521630584905),(1246,66528037576777),(1248,190225914224722),(1250,34156102475776039628357682),(1252,68725986787360),(1253,563016481123401784),(1254,25569517678),(1258,25502392379),(1259,188022595706905),(1260,194071923327032),(1261,767553957074780194301421215794),(1263,228706539601976),(1265,22952861778),(1266,188023401308233),(1269,25301082222),(1270,69827109437544),(1271,1139531666299592891),(1273,206716307120201),(1274,124258908389563),(1275,932356736383549611),(1278,562985691710414870),(1280,124258908332215),(1282,12215058517),(1285,65288783480752204265234568),(1286,9408681751339450286230),(1287,23576045938027306682605586),(1289,1139543212782231701),(1292,11364059124102127386674),(1293,12483739699),(1297,1585320400047890501),(1298,129207314702514),(1301,112712828297402),(1302,139103322218668),(1303,139103053717676),(1305,210015244181535),(1307,230905831235613),(1310,128657827389637),(1311,131957302050973),(1312,1040435979809480854),(1313,1720480623255535743),(1314,1040435979876753586),(1315,1067480667385102472),(1316,1058450378654703779),(1320,572011034249273399),(1321,855787295844130979),(1323,16711753881),(1324,139104060186811),(1328,23019364412),(1331,15906611389),(1332,207270828228735),(1334,22951977030),(1335,25502392349),(1336,23019364411),(1337,1067481766225600674),(1338,9335110951675620638893),(1339,132507057873052),(1340,1139539913508995228),(1341,69827109437496),(1344,25569468472),(1345,563016481123041336),(1346,25502941309),(1347,1085495068512084144),(1348,7121289990348714778777),(1349,139104396075196),(1350,1720504262822486143),(1354,11806353092076257116185),(1358,129206912049330),(1364,8338932739496235008195),(1367,1085496715363246236),(1370,129205368479907),(1372,8560293671679284551816),(1374,11437260581316170539046),(1375,105565599555647),(1376,22951976982),(1377,32039412254177979615526942),(1378,3763473600595984924690),(1379,22971951954095916701679640),(1381,1531278304836460615),(1382,139103993340097),(1383,155585324793874),(1384,136903694753945),(1385,8486457146985136406578),(1386,210562986975282),(1387,139103993241793),(1389,136903493427353),(1390,136902688039065),(1391,136903493345433),(1392,1022421581367271574),(1395,13208891165708055806055),(1396,11437553315291949621270),(1397,572010483352559641),(1398,4685909879624370192409),(1402,572023680512360504),(1403,1878059874593038386),(1404,139103993241788),(1406,136904298897592),(1407,210022828949631),(1409,1058470171944444074),(1410,11806353092076055756831),(1413,871539106912226722057742942232),(1416,131957099847791),(1417,8855473088856519991360),(1418,7748752016769568739031821857292312),(1419,66526158192659),(1421,69827109044280),(1425,27985420347),(1426,188023938105423),(1428,22951452691),(1429,12618824985600273399832),(1430,25703718971),(1437,1139539913106489500),(1439,10403119253),(1440,1040455772025577647),(1442,990912328639266975),(1444,129206710657187),(1445,129206710624419),(1447,111225344864161332294426697),(1449,11806353092076257107993),(1452,2804229396314603282450),(1453,8670969634170376511647),(1454,14094456518576549920950),(1456,210015244263483),(1457,22951927878),(1458,131956831412335),(1459,193527469187169),(1464,4685752250888230420500),(1469,231452902170649),(1470,208915598811181),(1471,1860047126223708230),(1473,208915598811213),(1475,1878059875398467634),(1476,1720444884228071486),(1477,139103322153148),(1478,1139534415615500477),(1481,210022425419889),(1483,13624737991),(1488,23019331640),(1489,160535341793317),(1490,190221619208218),(1491,136903694819481),(1492,1121520016569147575),(1496,229254751731747),(1498,1387163115082678308),(1499,855786745484386458),(1500,8744603470484557111450),(1502,8892344074404938457248),(1503,1139541013625012411),(1504,186923084324889),(1506,139102986543301),(1507,1139527816935088315),(1508,170980635459634),(1509,1008928924963709084),(1510,990912328840634522),(1511,50033483767833),(1513,119860593516741),(1514,136903694819511),(1517,436895898602577945),(1519,1139543212648317130),(1520,508963389251952713),(1521,8892235968219987624089),(1522,4686035991409254162457),(1524,17114603727),(1525,1004406083547381919),(1527,25301065793),(1530,563016481123033144),(1531,186922681475101),(1532,9334921800491271078058),(1534,188021991727135),(1538,1121528811856789657),(1539,136904701575352),(1542,27985420353),(1547,1135037411111706780),(1548,186923084324884),(1549,1387141674337361955),(1550,17114341559),(1551,68009198652322638539915417),(1553,1080969476504428716),(1554,210015244001311),(1556,17114292407),(1559,10403119255),(1563,869299193969426582),(1564,127006546550967),(1565,1720444884026400799),(1566,129208120033446),(1567,869299193499590805),(1568,139104060448981),(1573,544992736093814834),(1575,130305551278274),(1576,995399983804268701),(1578,1396151622773956646),(1582,139104395952315),(1584,16712007863),(1585,16712081591),(1586,132506990739649),(1588,572011034853228594),(1591,124808261599429),(1594,7010587004609114611861),(1599,1058467972988494019),(1600,1080988168939872365),(1602,1040437629546848434),(1605,114860719068758944242163794),(1606,1531270608053706825),(1608,188021991792671),(1609,1720563082667376671),(1612,139104396075228),(1613,23019364460),(1615,107212853936277),(1616,8117540287063394943124),(1618,17114341563),(1620,16711876809),(1621,1062978719843836067),(1622,210022828073063),(1625,68727597793336),(1626,89620667891861),(1627,139102986444987),(1630,31133455799755205266300978),(1632,102816686727343),(1634,14094393464880413196415),(1636,999919528095088794),(1642,1022576859977044981695614959646),(1643,69827377504315),(1645,1004412131129745566),(1646,228706942304318),(1648,869299193969524911),(1649,123159329726664),(1650,7822284278447064383545),(1653,986405430275440794),(1655,136904701657254),(1658,140203505017057),(1659,210015244656743),(1661,8707921659766834151596),(1662,986405430141468826),(1664,127006882062499),(1667,115461787800176897929166975),(1668,1067477920552427668),(1670,36574175471427834085908539),(1671,121510733455532),(1672,1139543212648120490),(1675,2804229396314603225116),(1679,1040455773703495846),(1680,1139532216055341243),(1682,17114603713),(1683,136904701452472),(1685,138554573168797),(1686,8670969634171584471212),(1687,136905372639433),(1688,136903493492919),(1689,28186763326),(1690,53881774587954),(1692,114912388505794),(1693,27985420396),(1695,132506721845329),(1697,869298094726373530),(1698,1040437629077045398),(1699,113262516986039),(1706,8634080632029593223327),(1708,1013428677173092512),(1709,138552223965370),(1717,69827109388350),(1718,69827377479740),(1719,193530153410633),(1722,208920095703165),(1723,15705358435),(1728,7822284278442500808763),(1729,136352328237113),(1731,8855491124150649479272),(1734,128658296529007),(1735,8633941019887630368831),(1736,918840439406518426),(1744,7527140881267734954138),(1745,207273647194239),(1746,932350688801276086),(1747,1711554783766814749),(1749,12483272765),(1753,138554573144173),(1754,102262970982504),(1757,563016481123082296),(1758,12885925949),(1761,16711950489),(1763,63475763668198435427893396),(1765,959373384130699413),(1766,986394983572717723),(1767,8117553791814291906722),(1768,113262651236539),(1769,864760955564572776),(1775,12214804537),(1776,106663500767381),(1777,210019607330943),(1780,594278926894167677199013445830),(1783,207270828261503),(1785,864793391560335464),(1787,129207314702509),(1793,959373384130732181),(1797,7859231816388424515733),(1806,8707921675710759395486),(1807,4464580486933705687065),(1812,1013416031648350361),(1815,66499000698574775524999317),(1817,1058450378587398298),(1818,1711436585461702721),(1820,1490995),(1821,6715159835566370603064),(1825,1720514711740301542),(1827,544992736429383753),(1830,186922681647133),(1831,8670956115125022974135),(1832,544992184660123679),(1849,188031925125193),(1851,188031925125320),(1853,139653682085999),(1854,12885893177),(1859,105561640116283),(1860,188572821504050),(1861,136904298651801),(1863,1121520016971964612),(1865,136903493492920),(1866,139654083764327),(1872,1121528811856863385),(1875,67103537305263849730162838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2304538 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a430b808f1331 0x16540f48165076e 0x20342e98790811f 0x270415041e98f56) (w 0x19143918a730e36 0x2a5421882a50a32 0x1d1c3d187a50226 0x1e921dbc67b0dae)) (q (w 0x1c644eb87a3126e 0x31521dbc3b70e5a 0x1e243c282091792 0x1f5427287a88a33) (w 0x12a428c83b7102e 0x24dc3ea43b783d2 0x1ca422d88170f1e 0x184419882390daa))) (q (q (w 0x13c425481e9076e 0x14cc30b854502a2 0x108414784bb0ace 0x18b40d08251004e) (w 0x18ac32e82d5020e 0x7a6000861d0cb6 0x44c71a85170ee5 0x204c21881850f1e)) (q (w 0x20343ea87e91032 0x4588836108b6 0x163448c853503d2 0xa3e14885bf105e) (w 0x26ec198cc0d0e45 0xede41782910fb2 0x84c3898ac50915 0x20c2c0876f042a)))) (q (q (q (w 0x1e943f485ab0c72 0x42a683b70fe2 0x20bc2c689190a6a 0x7a4419881d051e) (w 0x20bc2c689190a6a 0x19720f4c2910b7e 0xdd2087c65b021e 0x12ec1df844d178a)) (q (w 0xf4420d88ff02ee 0x18b40d08421071a 0x18ac32e849b020e 0x7a441989190cb6) (w 0x16fc12085bf0b1a 0x3841c641778b1a 0x197418983150052 0x7a42c685bf01c3))) (q (q (w 0x4aa0f4cb11106a 0x4ae01380230342 0x203c71c80831059 0x7a448c800102ee) (w 0x11140bb86371b66 0x351c14d40839622 0x7a6279811e82ef 0x56207fc0ff000d)) (q (w 0x1202109ca011956 0x2d6456a42159b96 0x2684217834508b2 0x1ca43be87130e16) (w 0x15242d042418f02 0x2f427e8974851f 0xf846e34291899e 0x228c07180df0162))))) (q (q (q (q (w 0xc4e5df86428163 0xc561898d2115f1 0x14421c6c76b14dd 0x8a40d843b78852) (w 0xec451e84ca8453 0xaa410e43b19146 0xd9c37983868553 0xf461bf8490877f)) (q (w 0x106e0db86bf1745 0x2452214c4951779 0x3f2217c01d09c2 0xda423e40fd8d22) (w 0x1cac1b4851e888b 0x11a60e08468889b 0x2f8a248c00d0039 0x7f40a944e584e6))) (q (q (w 0x282c0828103017e 0x44139811d04b2 0x139610184e4817f 0x1f5c279c9271045) (w 0x15842d9810e8a2f 0x193c0ad877a821f 0x14665e7879282b7 0x1614632451f8f5a)) (q (w 0x940bb80848a6b 0xf5c00e40858046 0x6940ce80b9015e 0x1e4c4c587ac815f) (w 0x47c24b81e88173 0xfac065868a83d3 0x18f425784b30372 0x2f1c16545678c72)))) (q (q (q (w 0x138c5c5847d0962 0x29b2258c49907ea 0x28dc58a45819742 0x15040f8459189f6) (w 0x107c27741f18afe 0x1d412345958b4e 0xe043c540758496 0xe543ec42478fa2)) (q (w 0x20bc00f8832872b 0x34cc36985548b57 0x1dec4eb85908aab 0x1a5c17987110e46) (w 0xbce22d8c690e3a 0x1622c8c7250b21 0x4bc5da822f0576 0x1a4c364869d0cda))) (q (q (w 0x194c27d8591046a 0x2c2a117c0690412 0x1ca453788690856 0x8bc3bd87810ed6) (w 0xdec1be8ac117fa 0x8be10482f308b6 0x1df431e88690199 0x1c44389876b0e4a)) (q (w 0x127c3c58791045e 0x1f62066c46d0936 0x8dc247422f8702 0x1d5c49d875f0e6a) (w 0x37c15f82d2846b 0x12145f583d51136 0x118c68781a9168a 0x720d4c00b0046)))))) (q (q (q (q (q (w 0x2edc1ec8e330162 0x210a058c0bd053a 0x51419a42378a5a 0x4e408380bd0546) (w 0x4e62318897004a 0x4141bb80b11689 0x4e444b8463020e 0x20d41ca87ac8163)) (q (w 0x118c5a48dc71b96 0x409c830b0206 0x225c6648bb705f6 0x18e2058c0bd0162) (w 0x6746d041058062 0xf845a28cfd1a1e 0xbec05880bd08c6 0x51608288328273))) (q (q (w 0x135c6d081bb0a4d 0x3ec17d80bd1a1e 0x327c04c833685a7 0xafc6d080170376) (w 0xf54242847d0352 0x3ec1698b450762 0x2c400580bd08c6 0x120a169c13905f6)) (q (w 0xcdc02180910116 0x13dc10c86170212 0xaf4058800b0046 0x9423184cd0d76) (w 0x368466481bb0272 0x2f4169897509ae 0x1d6c413408b85f6 0x14544124091909e)))) (q (q (q (w 0x1dcc48987290c46 0x9d404881050ede 0x22c19c810b04a2 0x135c15e8da10376) (w 0xb4c4ba8cc909b2 0xa4405e82fb0272 0x1d643b585e88117 0x360c327836f0c46)) (q (w 0x2446dd87e48123 0x2464188d8311d2 0x4e632988e312a5 0x1de03b87e310a6) (w 0x20c403b80310121 0x246540810480ef 0x404580e700ed 0x86418584f680ef))) (q (q (w 0x2c05e802300ee 0x7345f540778162 0x2d14687819d10a2 0x118c5ad83e10a8e) (w 0x1de03b81bb8162 0x20d40c088bf1989 0x4143b488e10002 0x2041ae8a011066)) (q (w 0x22c0588463099a 0x20605e81bb00ee 0x441a80490301 0x1dec3b581448303) (w 0x1dc0408d550302 0x6ec04580b10016 0x226c2e3864a80ef 0xf546aa817f0352))))) (q (q (q (q (w 0xd045a289750762 0x2f4231807709b2 0x1de0dd80b10016 0x8da040c09b15e9) (w 0x15b44a6408b8106 0x27644dd40b1933a 0x5fe02f80e4828b 0x12f2030c54300c1)) (q (w 0x60640e87d90226 0x1e443d580670509 0x203c1d287ac8353 0x53c69880128377) (w 0x20742188180829f 0x1d610d80748303 0xdca10dc10719b5 0x4041d6423786fe))) (q (q (w 0xa160008da10536 0x8e01380230341 0x25ea013c1ad112d 0x1c4c174429188ee) (w 0x20140a742bd8e66 0x177c435414f882e 0xbdc07e8d4285a7 0x67a07ec26b120e)) (q (w 0x27a0cfc645147e 0x2ae40ee81a101f6 0xdb421c83c4813f 0x6240e1818a85d3) (w 0x5742ac809c8313 0x741e083690312 0x276008826d05d2 0x31d20e1c07106a9)))) (q (q (q (w 0xdb41e283ff089a 0x7dc0f0801d01ee 0xa40b0818b0312 0x3de008826d013a) (w 0x58613685590495 0x120208dc2730235 0x31410f418b8c2a 0x13ac51784d91136)) (q (w 0x5ac16a8c74818b 0xcec0aa82ca83ef 0x11f40ac8cb501be 0x73400e8401080a) (w 0x46a174c4e301be 0x1764273411b80be 0x118443f89da85e7 0x54a19ac7590eae))) (q (q (w 0x13c4424153860e 0xcde2af8ae8860f 0x21aa19cc577023d 0x32a21aac47b09f6) (w 0xf241f9435d8942 0x20aa1b2c365085a 0x1fb4416823711fe 0xd741828acd106a)) (q (w 0x1f6441988dd0ad6 0x9540a38210846f 0x20d411b87930f5a 0xc14090880f1b86) (w 0x116c41987c30fb2 0x20cc3ec8121101e 0x203c6e185188243 0x1eb40ca87ff0832))))))) (q (q (q (q (q (q (w 0x106416080fc828f 0x4840a387d90423 0x15ac63041219066 0x2224207882a828f) (w 0x20d42d5823784de 0xc144198419101e 0x220a12ac35d0fda 0x1e4c3f6806506ca)) (q (w 0x1154488871d0a7a 0x1dec3ff820915ee 0x19ec36482b111c2 0x1b4c4c382090f06) (w 0x194441682e30efa 0x1eb4284882f05c6 0x20c2d4880f04aa 0x9ec1118419032a))) (q (q (w 0x370c1828835003e 0x48418f883306ba 0x79c11b880e80cb 0x79e41a801f0682) (w 0x85a111c2371181 0x88c40781e903de 0x1b14470887f03ce 0x370c3f687ff1432)) (q (w 0x1f0c153820b063e 0x6d20f3c305106a 0x125c317831f04de 0x370c2d581e708ba) (w 0x484032883306ba 0x48606c812680cb 0x203a0f3cc9f189d 0x179441a41e988ce)))) (q (q (q (w 0x161c47e41ef94ae 0x26ec34541ef83de 0x12cc1f580cb0fda 0x1ca438d8455095e) (w 0x18f431c81b90f02 0x1dec3b581050b16 0x11b40af8d748197 0x88c065880e8447)) (q (w 0x20d2065c77b0ed6 0x207406582239182 0x273408240cb83de 0x2d9c41742378106) (w 0x223a12ac7730e52 0x2e0c3d68a3314de 0x18f431c81b90bbe 0x193c27d8255105e))) (q (q (w 0x7bc49388350476 0x2aa065c81d0196 0x6aa064c02f0192 0x15dc06541ab8476) (w 0x20bc4dd824083df 0xb5432987810e52 0x20ba11dc835103a 0x295c61742418482)) (q (w 0x8641358907053a 0x25dc15287c31626 0x74212ac63d13aa 0x20bc5e08c9319ee) (w 0x1da43858713121e 0x193c27d82550ede 0x8cc0d583990482 0x47c166880f106a))))) (q (q (q (q (w 0x20740f7823b08da 0x104c37041ab8196 0x13ec25784b301e2 0x1ac4064846681e3) (w 0x12bc259841310d6 0x238437684fb08f6 0x25dc15a8769059e 0x3c432741d188aa)) (q (w 0x3c647086ed0ca6 0x14543bd8c25158d 0x30143e88c8d019e 0x2f041f28a6f04e2) (w 0x11540d585f10196 0x18f40dc87210e0e 0x20d43b4863908da 0x32c11980f1103a))) (q (q (w 0x35d20dcc83508aa 0x14e433441ef8ed2 0x1a542c9834d19aa 0x104c054828110d6) (w 0x13ec17784af0966 0x238437686530c9e 0x11540dc827d03de 0x2a60d585f1106a)) (q (w 0x11b40548339101d 0x11b419c40a98196 0x335c0e840cb8196 0x20d405480cb101e) (w 0x2b02054c1ab124e 0x18c31e876f0e26 0x14420d5c2490197 0x6aa0dccb631596)))) (q (q (q (w 0x1f0c103830d04de 0x1c2c0dc832d0d2a 0x1dcc394876f0e26 0x115440e863d0ed2) (w 0x6ae0548001101e 0x6ae0d588db1b79 0xf3c2eb81910b2d 0x1abc37e868f0192)) (q (w 0x3a41b380050dde 0x78c4dd802f068e 0x11bc25784b3076e 0x1c2c376872908e2) (w 0x27243b787690ee6 0x36aa017c4550c7a 0x39da074c0a91852 0x129c23680e914c2))) (q (q (w 0x30a41d140e98356 0x2a40748c1d0c6e 0x14545bd879281d3 0x1e2c2bd80e08323) (w 0x1dbc074843116f6 0x1ca428885150152 0x20ba070c81d0ee6 0x12a2070c0e118c6)) (q (w 0x6ae13588db1a4e 0x11b40d580e11509 0x9c444440e181d2 0x38650280e901c2) (w 0x14e433340e989e2 0x45415c86b7005e 0xe0c02b804f0d72 0x1c4456080eb16c6)))))) (q (q (q (q (q (w 0x1ae2017c7230a2a 0x1c2c3b78a3716fa 0x1c44391802f08e2 0x2e0c13b402f88aa) (w 0x1c6c1c6846f16fa 0x115401788e50ed6 0x1c0c35780c8805f 0x10440dc8435065a)) (q (w 0x12cc2888a2303c6 0x1ca408689a1095e 0x272438587130dda 0x1cc3b787690ee6) (w 0x11544bb82b503d2 0x20740548001101e 0x1fb475087d8809f 0x1f64591816c821b))) (q (q (w 0x43441589e50e22 0x3a40548001101e 0x13e02780e1105e 0x25dc4158be1005d) (w 0x3241068ace805f 0x6e40758697065a 0x2b042598515068a 0x1ca423889a108b2)) (q (w 0x1dcc38587130dda 0x1154017876f0ed2 0x2074070807d009e 0x3a40548001101e) (w 0x1dbc38981ba805f 0x2a646187d8809f 0x29240d280ff0541 0x2e9c4bf879281c3)))) (q (q (q (w 0x1284542876f0e16 0x128456840e9805e 0x203a075c02f01d2 0x128446d40ff8a3e) (w 0x57c07480eb01fe 0xba074c02f08da 0x2f943ec40eb8db2 0x1e4c0178305106a)) (q (w 0x3a407587c3174e 0x1e8a074c02f0942 0x1e12075c2eb179e 0x3ae0758789127e) (w 0x20d407580d1101d 0x346236802f060a 0x34407fc4a50fcd 0x2c440ad40d1805e))) (q (q (w 0xbc182883501a2 0x4360a88cee81a3 0xc1441a80eb101d 0x43411c415b805e) (w 0xb4459186d10f5a 0x57c2a087c31436 0x11b4284815b023e 0x290a086c02f060a)) (q (w 0x56e3e18b230ef6 0x9e44708c071a0d 0x4342528a850ed2 0x3440178305106a) (w 0x3fe01780ff021b 0xc7428d8c7f1a71 0x1b3c4a2816702ea 0x203c08f85410aea))))) (q (q (q (q (w 0x34408680ff01d6 0x11b40178305106a 0xbc09b80d181d2 0x103c2cc40eb81d2) (w 0x1fb43d6880f105e 0x11b407588ff023e 0x3440748305106a 0xbc06888cd005e)) (q (w 0x344745802e81a3 0x1f6415280fc805f 0x27544bb863d0f86 0x15460c870b0ede) (w 0x11b419c880f0f26 0x1ffc017c02f01a2 0x12c228848081a3 0x3a617181f30aaa))) (q (q (w 0x238429283051c85 0x125c01888730ed2 0x116c2aa40eb81a2 0x3f641a82e3101e) (w 0x125c07e84cf01d1 0x38ba074c305106a 0x3a3c1d784630b12 0x2cb412640fd899e)) (q (w 0x176457340ff8f86 0x16a441789990426 0x1dac249863b00c6 0x1df43bd87130e66) (w 0x864407845b06fe 0x15ac07e80ff195a 0x3a43d6826f0c62 0x20d407582b50fda)))) (q (q (q (w 0x34424b8525060a 0xb8c1f485c281d3 0x2f5452b87ad0f26 0x34424b852501d2) (w 0x20ac1828835056a 0x69414740e98fb2 0x1664d3805881d7 0x38a2022c045023d)) (q (w 0x238423940fd8406 0x3fe3b087290eae 0x12ba086c2731511 0x127c65041378792) (w 0x49400c80d901ba 0xcba00cc0fb1796 0x17d41fb832b01da 0x55c16f823881db))) (q (q (w 0xe0018d1681f7 0x107c2d182890c89 0xc3c01485bb0cb6 0x5cc32d41258622) (w 0x1dac38d8c8a82af 0x5b6306853302cf 0x5d648980ff0b21 0x1ca407f891f0dc1)) (q (w 0xdb470541ab8ec2 0x6ee0ac847d0902 0x1b4c4708653089d 0x20ca0e8c76f0ed2) (w 0xc443941e3805e 0x1a5c113899683d3 0x15c430f41ef8e16 0x3dc08c81c283e7)))))))) (q (q (q (q (q (q (q (w 0xcea07bc49d0236 0x8d431241198882 0xf4c4fb84908387 0x68c0ce80af0052) (w 0x84e64985e6815f 0x1c720ecc20903b1 0x11140dd423588be 0x184447841bb82b2)) (q (w 0x1d64363891100ae 0x77211cc2610c42 0x13b406241dd9a3e 0xae42db8220818b) (w 0x75e0eb86e08443 0x13ac27681c10509 0xbf465b8645145e 0x15e4543423b8582))) (q (q (w 0x83c33642418406 0x496092865c84ab 0x8d6436820f0469 0x9de2b685db0bed) (w 0x7b2140c2b30459 0x28bc0dd41ed8bae 0x327c2a583cc850b 0x8246344289996a)) (q (w 0x53c4c742b3906a 0xad63be8733106a 0x126c2e48289090d 0xb3e15e877c8513) (w 0x27bc51f82890569 0x51c56f82190c86 0x30a400f88350772 0xa840428008828f)))) (q (q (q (w 0xf34322854b0382 0x28bc27680c50586 0xd0410c8211028e 0x28c49a40099852) (w 0x1fb452b8190818b 0x1e04394882f1376 0x7c041864f0efa 0x19440e87ff106a)) (q (w 0x34441941478c6e 0x84649783548323 0x1346148313028d 0x51e0c8863700ca) (w 0x382144c3bb0c9d 0x22a46958159182e 0x1874144808b0266 0x17c431b81470432))) (q (q (w 0x16a409980308117 0x2ea407440e1828e 0x3840454133828e 0x4cc319882f0fb2) (w 0x22e41a81471752 0x1e4c08983310a29 0x51c3ec881d15be 0xfc6a1408b8116)) (q (w 0x1da431e82a51492 0x8dc22d8a9d01e2 0x51c10c823304fa 0x241c17b831f106a) (w 0x249c045880f04d6 0x240a3403f8116 0xfc4198147062a 0xfe0c2814e8013))))) (q (q (q (q (w 0x22e0ac849f0429 0x30a40a3803f0011 0x13dc0228c2e8013 0x8cc46380d70492) (w 0x173c13780090432 0x160c2be83b2808b 0x30bc0c48cea81c3 0xf4441640f1848a)) (q (w 0x3c419287ed1056 0x1dc3e784d50026 0x38400088350432 0x51c698826f0012) (w 0x2bb43c94013808a 0xa8456f82d5054a 0x6743ec881d176e 0x135c6878dcd1c9e))) (q (q (w 0x2a742c48b4b099e 0x423188350026 0x2610c81470012 0x37dc09182a51ad9) (w 0x20d418a88331a1e 0x1dc0d040138002 0xf844fa854101d2 0xc6c00989750996)) (q (w 0x416a80090972 0x118c18a883300ee 0xa8430b872e8027 0x135c68782bf033a) (w 0x2d240098dd1114a 0x174c3c9401388c6 0x11640782d51b96 0x1146e38adb00f1)))) (q (q (q (w 0x56444b89f50a66 0x243d6801305f6 0xf7414985a6808b 0x1146e88a9d0a8e) (w 0x1e60748832808b 0x1f62070c7b30fb1 0x1eb46e3806313fa 0x382078c83302b2)) (q (w 0x1eb407881238096 0x2444b83151066 0x1682078c04505aa 0x127c0e886390b52) (w 0x120a099c0091066 0xf7445d81330246 0xb5400487ad06a2 0xa4c2a3804502b2))) (q (q (w 0x169c41980f1153a 0x3c454e82930a8e 0x148441a4045862a 0x165432d40f19066) (w 0x2c00982d501e2 0x16a415281a50a92 0xa3c02283a1113a 0x12e2009c045034a)) (q (w 0x2427785950cb6 0x118c14a8a9d0a92 0x11600982971692 0x12d438d877b1519) (w 0x114405188cb078e 0x118c41a8013101e 0x1165a4804505fa 0x243d682fd0565)))))) (q (q (q (q (q (w 0x2a746e6880f05aa 0xa5402283cd0a66 0xfe424240f18026 0x172091c3e317a6) (w 0x20d409185a30b52 0xec41987ad1176 0x2a7402281591b9a 0x240098297052a)) (q (w 0x126c382412381e2 0x51e0c58133890a 0x13d41e98d090b45 0x373409184b9060a) (w 0x240788147001a 0xa5454e803b079a 0x4c14b804502b2 0x1e427a4013862a))) (q (q (w 0x185c2a08a75028e 0x4c00e8ab502b2 0x120c24b84f4808b 0x29e42688753090a) (w 0x56400e804513ea 0x1202022c013156a 0x4c55a81590266 0x29dc3a9848280f3)) (q (w 0xa6c4998497112e 0x11456b82bf09ea 0x1e46288ab502b2 0xfe42d140458026) (w 0x1e402280f1880e 0x151c01d82ae808b 0x168444d82bf0c2e 0x38203ccab51266)))) (q (q (q (w 0xa7c4198b3f15b6 0x7403c81cd10f2 0x243d68c5101e2 0x1e6022804b0026) (w 0x127c64f8b3f0879 0x225c2d3835108fa 0x4c55a81590c2e 0xa8a03cc079008a)) (q (w 0x11403c8a9d0076 0xa8a022c013156a 0x225a03cca9d1b9a 0x11403c86171606) (w 0x2892022c013156a 0x107c5e68dcf0532 0x1dc6968d0f0052 0x81203bc1a3033a))) (q (q (w 0x126c03cc45b0812 0x203c3d6808b0316 0xec022853300ee 0xf342a08009153a) (w 0x1e2070c013156a 0x100c241849b093e 0x3401d801d01c2 0x1dc407819d0f5a)) (q (w 0x15042998159153a 0x240098ab5079a 0x82409d403b808a 0x1eb40258dcb0f26) (w 0xa741528a9d0012 0x67451788330076 0x1e60228013156a 0x38622d8e890919))))) (q (q (q (q (w 0x20cc03c80cb1b8d 0x1dc407819d145e 0x2ad40ac8a9d008a 0x4c01d829d054a) (w 0x32e10480e080f3 0x2429987ad00c6 0x11403b880f079a 0x1eb2078c013156a)) (q (w 0x32e40780090196 0x33624b80670199 0xc7c65288350196 0x1eb40788dc7055e) (w 0x2a7401d853302b2 0x1dc40783cd0012 0x20cc0098ab5008a 0x42401440cb862a))) (q (q (w 0x141c09380f18846 0x68c0ca865d15ae 0xff401d859d00ee 0x3784701847d18de) (w 0x6ec1c981590902 0x22c022819d0196 0xf342a08079153a 0x141a045c013156a)) (q (w 0x329419980f11ab2 0x37841c9808b10ce 0x12040dd8c6f07fa 0xa7403c80cb08fa) (w 0xf342a0859d0076 0x68c0ce8159153a 0x4c55a804500ee 0x218c2ff8c3e8077)))) (q (q (q (w 0x11f42408c9f0ea6 0x125c270861b15b6 0x17fc315407995ae 0x1d4c431801d187e) (w 0x167a045cad706d6 0x11f43b3840707f2 0x18ac2ff833c8197 0x22c00e848101ba)) (q (w 0x32c1b5875310c6 0x249c3a9408b95ae 0x3c601d889715ae 0xe3c22d8c9b0409) (w 0x37408480290247 0x166c2038027003a 0xa6440781a30b52 0x32942838ad71066))) (q (q (w 0x22c24f80430936 0x1dc44b828d00f2 0xec30b8045033a 0x56407884850012) (w 0xa2093c013156a 0xf5c1ee801d1d4e 0x3c424281270b3e 0x329428382990346)) (q (w 0x1e4045849f0086 0x67403b8897051a 0x4c55a8159008a 0x3c6004803b0c2e) (w 0x167c01385a90245 0x364084802907ba 0x10c0788479193e 0x141c045849b093e))))))) (q (q (q (q (q (q (w 0x2b5c652883300f2 0x68c0ce81590012 0x4c55a8077101e 0xa6414688970c2e) (w 0x29b2013c0450076 0x149203cc3791936 0x203c03c81ad08f2 0x20d203cc8330b52)) (q (w 0x1d4c554866300ba 0x243d6883300f2 0x4c55a807702b2 0x9c01d88970c2e) (w 0xc54022859b0b52 0x19742838de880f3 0x22e4198065003e 0x1ca424f85110351))) (q (q (w 0x1dbc3b9862b0da6 0x108c31c84250bfa 0x3c641a85a90a0e 0x3c2091c4970a49) (w 0x18dc0bd81230cba 0x6b41b4836b0116 0x4c55a80770012 0x9c01d88970c2e)) (q (w 0x20ca045c0450b36 0x198c517883500ba 0x22c1a78421090a 0x2ad40ac80090f5a) (w 0x225c022819d0026 0x1e42d480270076 0x1ca428a81a880bb 0x18e43b787730da6)))) (q (q (q (w 0x42c00c8663106a 0x149424b847901ca 0x6408b817e8033 0x6423a85248033) (w 0x7418a883302f6 0x240d6836906d6 0x225c30b8013033a 0x9c01d8299051a)) (q (w 0x174014859b0b52 0x141a00cc0450346 0x10c03cc1090cba 0x32c00e849f01ba) (w 0x56400484e1080e 0x4c55a8077033a 0x17401482990c2e 0x641a780450346))) (q (q (w 0x1e2045c03b112e 0x125c24f80430242 0x24045848508fa 0x4c55a807702b2) (w 0xa401382990c2e 0xd3c02281a300ba 0xc5401d88970032 0x37406c84848033)) (q (w 0x10c32e85070212 0xa43b28497093e 0x218c1eb83dd003a 0x56400480190b3e) (w 0x2ad403b81a3033a 0xa6444b86170026 0x109a009c0450076 0xa040554019819a))))) (q (q (q (q (w 0xd3433686b30192 0x12cc257803301de 0x1dec09a86c90e36 0xa2c52889b90efa) (w 0x9e10482531282 0xce009804d0625 0xce01980130321 0x19401780130ffd)) (q (w 0x9f401340138066 0x20d40af880f08aa 0x1f643ff80090f5a 0x9c160819e804f) (w 0x7c032815f0026 0x9e3ff802f1066 0xf6c0af80090111 0x1342788647054a))) (q (q (w 0x20cc032802708fe 0x243d687ff005e 0x1e043948d6e804f 0x1eb441a864f048e) (w 0x4c00f80830012 0x384299810e8067 0xd04407879300ce 0x1eb4104857d0026)) (q (w 0xcc01381850012 0x6540c285c9103a 0x13c31c4033804e 0x4c00488330062) (w 0x12401381850066 0x1eb2013c8ff0026 0x20c40780090032 0x203a00cc0131066)))) (q (q (q (w 0x193c3be8713074a 0xee00f81908067 0x9c0098e7b0ca1 0x1eb417183bb0c9a) (w 0x4c01840438012 0x2e1c41640438086 0x194c3bd845b0412 0x20cc1a0880f05c6)) (q (w 0x243d680130086 0x10c013882a8087 0x38e41298cbc8087 0x1ffc32e82d51aee) (w 0x4c00487ad1056 0x1160218835004e 0x148c3f681810f25 0x1eb4417845b0982))) (q (q (w 0x4407831f0012 0x1140218835060a 0x34ec38889e48013 0x34bc41980310fda) (w 0x203c0098009003e 0x11402188350002 0x2bf2004c0271056 0x3a401787ff04ea)) (q (w 0x18ba021c02700ca 0x243ec804584ea 0x1f4422d89388093 0x13e3ee87db0fbe) (w 0x9d465b80f914b1 0x7c1a0880f009e 0x10c00480270026 0x9e024849b093e)))))) (q (q (q (q (q (w 0x329441a807b0031 0x12401387d9124e 0x78a009c0090026 0x4c02687ff196e) (w 0x2600487d90086 0x192009c3050ba2 0xb44485401981d2 0x243e18019007e)) (q (w 0x66182883500ca 0x6600c80d100c9 0x4407840b0fd9 0x44c4e48832804f) (w 0x1fcc3c5801f054e 0x20ca021c0090f86 0xdfc417801f00e6 0x440780270086))) (q (q (w 0x6440e40279056 0x12600481b48087 0x243e18d8103fd 0x136419802f0032) (w 0x13e2ec82cf0499 0x1ca402189a70f19 0x1f0c3e989010ee6 0x339202ec02f0012)) (q (w 0x136419804d005e 0x10c3ec8adf004d 0x4e01d8d2f0026 0x20cc0048e870f85) (w 0x240ad4027906a 0x7c00980268077 0x7c01d88328027 0x9e009803f106a)))) (q (q (q (w 0x1f0c0138cd70fa5 0x7c419802f0012 0x40244027906a 0x318c009802708ae) (w 0x20cc138805c804f 0xee00986cf003e 0x9c01d82790099 0x4e00986cf003e)) (q (w 0x1f42013c03f1055 0x10c027878b15d6 0x243e188350026 0xee013803f1a62) (w 0x116c21880a90521 0xec000880f0fda 0x148c0138d310086 0x23a013c013105e))) (q (q (w 0x6449080130afa 0x2f6c3c94019804e 0x6408f82cd0086 0x1f6401387ff004e) (w 0x2f8456e87ec8077 0x10c009803b105e 0x9c3ff80191056 0x842ec82bc8033)) (q (w 0x74c0988a570fda 0x1c4c36d867b0506 0x1dec3c1806b00d2 0xcdc4dc87930efa) (w 0x286c417822f1296 0x243e182a705ae 0x643d6801304a6 0x1c9452b8b668043))))) (q (q (q (q (w 0x1e4c0218013105e 0x1eb416b86e916a6 0x2402187c30032 0x14cc4f185648027) (w 0x1c4c50d857d0d2e 0x20d4000880f08b6 0x1b4c55e81510042 0x1eb416b82530026)) (q (w 0x9e00487c30032 0x20aa01dce930fd9 0x286c28586970aae 0x20d4000880f08b6) (w 0x4c3698abd0042 0x643d682d704a6 0x1f6401380090f86 0x4c13a803a8027))) (q (q (w 0x14ec28c87fe8033 0x1eb4009811f101e 0x9e47f80128043 0x6649080190042) (w 0x1fb2010cc1d0025 0xe6456940198032 0x64407846d08aa 0x642368e728077)) (q (w 0x45429c8880807f 0x144c1b1882b014e 0x11bc22c8e4d174a 0x1c4c472871b0e4a) (w 0xc7c00487c30e22 0xfc00c84550026 0x243e1820b0076 0xe64254807d101e)))) (q (q (q (w 0xbc02280650032 0x64218846d0026 0xbc419801f105e 0xbe0178065103a) (w 0x20cc591871112f5 0x1ff440f8ad708b6 0x6400980090f86 0x4b201dc02f101e)) (q (w 0x1f0c0328b230e22 0x81201fc0190012 0xfc4008adb1752 0x1f0c591871108b6) (w 0x641cc80130012 0xfe032802f101e 0x15bc28b403b8076 0x207c00c8013063e))) (q (q (w 0x271427980128087 0x208422d837f0086 0x64004881f01e6 0xee01f880f0076) (w 0x243e180371071 0x279201bc03b0032 0x6400487c314e2 0x20cc631880f006e)) (q (w 0x7c56b8d86806f 0x23742b580190732 0xca01bc013006e 0x7c56b8adb0106) (w 0xce01b87ad0026 0x1eb401984651065 0xce00487c3006e 0x1f0c22d8a710409))))))))) (q (q (q (q (q (q (q (q (w 0x2b6c00c83990012 0x8440788330026 0x1e52010c033106a 0x203c00487c307f6) (w 0x30743d68d7715b6 0x20d4009802115ae 0x15bc26140378066 0x35dc50d882f006e)) (q (w 0x7c56b8c1d0106 0x2401988350042 0x1ffc40780190026 0x4fc00c4009805e) (w 0x249c0048001106a 0x167a004c0270026 0x20c2009c5a1015e 0x4404f40198012))) (q (q (w 0x1eb40168018803f 0x9e1bf81c28043 0x9c3de820113bd 0xcd449d88d2804f) (w 0x163c307861f0eae 0xb422d8026805b 0x8441887ad0b1e 0x860048001101e)) (q (w 0x161400884a3072d 0x1edc1ad821d0a12 0xaa44194027888e 0x16140b8402d84b6) (w 0x9c01687d8805f 0x22ec25f80210a9a 0x2d469282d517d2 0x9e5f488bb0f86)))) (q (q (q (w 0x16a40f5825b0291 0x20cc3e187ad0fb2 0x9c2b586010c12 0x22ec25f8021088e) (w 0x2d469282d517d2 0x13ba010c0091062 0x79461e85a706ae 0x196c0838143124a)) (q (w 0x369441580010a82 0x5540108d25016a 0x9fc38e40218cba 0x12cc3b5816d0c7a) (w 0x1d6441980278e36 0xb6000880f0c3e 0x15ac28882031a7d 0x203c013802d0e46))) (q (q (w 0x203c22d88330002 0x20743ec87c30002 0x863ec8ca50042 0x9e32e83f919f5) (w 0x29e42a3896b1a21 0xb2c0e281bf02ae 0x16ec092800101c6 0x9c47540019932)) (q (w 0x32643228001058e 0x20c2000c1250b76 0x8600480010042 0x9e4a98bef1065) (w 0x2400080211062 0x8600488568003 0x12aa016c0090f35 0x243fa40338012))))) (q (q (q (q (w 0xee004884e806f 0x1ed201fc0091091 0x243f040438012 0x1260048824808b) (w 0x2b2026c009012d 0x9843f140098012 0x185c037403b8076 0x15e4235892906b2)) (q (w 0x6246118a44809f 0x1760b280b30a3a 0x2cac2f585ed0d45 0xdfc3ab893b16fe) (w 0x203a032c57103e6 0x15fc02e40678992 0x377c00c405d8022 0x1ce000883480df))) (q (q (w 0x5da03bc4950779 0x127408d40798432 0x20e17f8ce080f7 0x512042c55d0109) (w 0x1cac0b040898ae6 0x23e22a81368117 0x27204bc495085d 0x127405f409d893a)) (q (w 0x29e1748b8a813f 0x203a054c25703b1 0x228c40740ad88c6 0x2fe1ec880e815f) (w 0x203a065c3e1101d 0x133c40740cd87be 0x366269880e81a3 0x203a06ec4f9101d)))) (q (q (q (w 0x137440740e189fa 0x39626c880e81c7 0x203a05ec0bd101d 0x137c40740b7816e) (w 0x3be26d880e81d3 0x203a078c4d7101d 0x131c40740f39b9a 0x41e262880e81f3)) (q (w 0xf8a084c4cb101d 0x12b4003410b895a 0x4e0758012800f 0x3102075c5730471) (w 0xfbc2fd40a7814e 0x5ac2b1410f8bf2 0x2c8c3ce41158a8a 0x59a08bc2630f86))) (q (q (w 0x2ca4259411b88aa 0xe1c37b86a700da 0x3e2036c40d08b6 0x2452011c4f70046) (w 0x38c475411f893a 0x72090c6450c86 0x30a4021412381c6 0x48a021c2090f86)) (q (w 0x2bc083412381d2 0x49e0b28c36824b 0x492096c0f301f1 0x2c9446a412581b2) (w 0x193c27d8c93082a 0x2dc084413188b6 0x33406e81068267 0x4d62da866a820f)))))) (q (q (q (q (q (w 0x43209bc0cd0b3d 0x1614523410d8592 0x434496413b8022 0x28cc435410d8406) (w 0x28b209fc8e103be 0x50e714864903fa 0x193a09bc541026d 0x5161788a3305a6)) (q (w 0x23aa0a3c5e105a5 0x50c5c6833b0882 0x151c07982a08287 0x167a0a4c5a10c2e) (w 0x3ca0a7c0cb0a8e 0x53e05b814f155e 0x35aa030c36900c1 0x37c32541578012))) (q (q (w 0x173400e8a2f0902 0x190c690864482b7 0x40c0f0831882bf 0x57406b824b0306) (w 0x1d60ae807481af 0x40e2438353189d 0x2d846c7899d0f91 0x26743ef415d8ca6)) (q (w 0x378a0aec15d0fba 0x2794415416191d2 0x5bc3ab41678fda 0x214003416d84ca) (w 0x79a042c199043e 0x2384111416f947e 0x5c603786230eae 0x5c14241778032)))) (q (q (q (w 0xa1200bcb3b0742 0x5c06f82c3196a 0x2ee43254017967e 0x5ee44d889702b6) (w 0x5dc27181550081 0x1d5c24c825c82ff 0x8406d8621030e 0x33d443c889d0b82)) (q (w 0x190c5c5806f02fe 0x5fe00c84e302ee 0x36c29585010281 0x12ec00e85cd0216) (w 0x62c005836d178e 0x125414280a7090e 0xfd45c583a902fe 0x29e0bb84e30c86))) (q (q (w 0x42e05384e905b5 0x190c24c81030961 0x42c00c410389c6 0x2e2c0538a130206) (w 0x36c21484e30c86 0x2e2c32180a7125a 0x246432740a789c6 0x187c3ab88e1106a)) (q (w 0x37ca06dc3150012 0x36e41a80db0012 0x29b41bc8d010499 0x11a403c4103906a) (w 0x7dc32940798c96 0x36c00c410b8772 0x5c59f817a81b7 0x5e23e836906da))))) (q (q (q (q (w 0x14a404a80930e85 0x72c0e3843b01ba 0x5ec0ad8079010a 0x5c18a805f1b96) (w 0xfc4226889b0c96 0x125423e836906da 0x39f4310401789c6 0x9343be891300f3)) (q (w 0x24e45480858042 0x5743be891303f5 0x1e2049c093012b 0x24c41a40798042) (w 0x1254053844d002e 0x2dc2049c0db09c6 0xb6025802d04be 0x9b404b814d01ad))) (q (q (w 0xb402f8dcb0022 0x20d410582a705ba 0x5c04987c3008a 0x11341f8847d06d2) (w 0x138c05380db092a 0xb630a84fe802f 0x202025c25100e9 0x2a34025802d0042)) (q (w 0x12c311875711c2 0x56405380db106a 0xe9c2b1402d802e 0x113408584871a02) (w 0x15ac08a405f82d6 0x1884128805c80eb 0x17c3be891300ea 0x8404d8dd280bf)))) (q (q (q (w 0x17202fc49500be 0x244c03c805d84da 0x138c02f8a8d0efa 0x20d40ac8615014e) (w 0xb600b80db005a 0x1d5c470893b0205 0x2b4053804b0c46 0x5e016801702b2)) (q (w 0x5c41a805d0109 0x6406d80a7005a 0xb673e8160802f 0x238400b84e91bc5) (w 0x39f441a86230eae 0x5e05380b50032 0x5bc43c80df15f1 0xcc240847d0c86))) (q (q (w 0x327c44c404b802e 0x28040b6405f967e 0x17c2418c6f0032 0x226c0af83150382) (w 0x13b451780170066 0x122019c04b09d6 0xdc01f87c305f2 0xcc0168037808a)) (q (w 0x2802019c017106a 0x194c16a8cc515c2 0x11f404c808d106a 0x27bc24283150066) (w 0x39f4311875711c2 0x70410c888a8067 0x299c4708cc50ca6 0x188c0198757145e))))))) (q (q (q (q (q (q (w 0x57c18a80191cfa 0x2d040d34033906a 0xb444708705049a 0x39f43118d6b0eae) (w 0xd3c01b8009106a 0x12141b88c6f0016 0x28ac0e6887901be 0x20d40208af90c86)) (q (w 0x62005c033002e 0x1504126403f812a 0xdc73e88e914f2 0x13b401f8af9037e) (w 0x20d4019800b145e 0x188a005cc5d002e 0x422019ce7d14d2 0xa7201bc0bf029e))) (q (q (w 0xb540198219018a 0x23a43ac86530e36 0x28bc1618e7d0c46 0x20d400c800b01ca) (w 0x2e41a8019005a 0xde40198d0102cd 0x188c3ab893b14da 0x2c0ac80ad1cfa)) (q (w 0x191a005c8350032 0x32d4011403f81ca 0xdb408f8485167e 0x39401f889b058a) (w 0xcc10c81f9062a 0x39f4311875711c2 0x12ba011c0170016 0x15346c640338692)))) (q (q (q (w 0x1a4c37a8033082a 0x116c5368c91121e 0x76c49d88e10e36 0xc5431187570eb2) (w 0x1d5c47086530c9e 0x39f400583990c46 0x8e41a80190046 0xd41c385530e39)) (q (w 0x1a4c01986690dea 0x324c5368ac110d6 0x24ec48784fb0c9e 0x1d643ab871b11c2) (w 0x4a42288e7d0c46 0xe6400c80ad02b2 0x2e41a80230016 0x37ba011c0cb00c1))) (q (q (w 0x6473e86230016 0x224417400b906a 0x39f4156881d0fda 0x260a01ac019002e) (w 0x2b1425a403f8a82 0x150c27b802b0146 0x864500830d1482 0x2aa015c54d0752)) (q (w 0x2b1433684b50d66 0xb8403481f515ee 0x116c38d87ad1c72 0xac1cf8bb08083) (w 0x20b408880410432 0x1534095803f0fb2 0x1d6438d839904fa 0x18c3b0872910fe))))) (q (q (q (q (w 0xde401a881d1582 0x2c1d4845b0916 0x39f431187571276 0x544506402b802e) (w 0x1c742ad82071c72 0x20ac0108d770b1a 0x1d64156802b062a 0x18c22d875f0e6a)) (q (w 0x188c3ab893b1582 0x640058e7d0752 0x20b408880408057 0x9f42a689950fb2) (w 0x1ca443f87590732 0x29b41bc8ac10ec2 0x188c3ab893b0752 0x404003403f9cfa))) (q (q (w 0x4f452982a3058a 0x1e1d4830d049e 0x20ac4168e39170d 0x185401f80070083) (w 0x18c3ac80350c32 0x11440ac881d1582 0x1d5c49d800b0752 0xac00b8e7d0c46)) (q (w 0x28c25a40078032 0x232c16283c70742 0x1c6c0d283a914f2 0x2c73e86230eb2) (w 0xac0ac84510c2a 0x162003c019000e 0x4bc39d86670d36 0xa9c176823f045a)))) (q (q (q (w 0x44422d820b130a 0x1f6440e87c3105a 0x1d8439487571276 0x11b431187590d8e) (w 0x5c73e800b0752 0x19bc29f402b800e 0x4bc536873b0696 0x1c7449d8985045a)) (q (w 0x116c3ac87570d8e 0x1f0c10582a70c46 0x1534015858b0fb2 0x39f4003800b0752) (w 0xfe22d8d0c806b 0x1164c2873b0cc9 0xa1c344869f0149 0x6bc16c811304ee))) (q (q (w 0x1140d98989036e 0x19ec4c28b05007e 0x1b1c36d87451276 0x1d643af87570ec6) (w 0x8441786211172 0x82c153802b0002 0x1f6440e87c31056 0x5c2368e7d006a)) (q (w 0x64003800b0752 0x2e1068254800f 0x4b200bc6d1042d 0x3d4447402b815e) (w 0x11ec0ef82e501d6 0x20bc3ff8919169e 0x1d143ec882d0fda 0x20d43ab88e10ebe)))))) (q (q (q (q (q (w 0x1c00c80090c3e 0x2bdc15880c0806b 0x1d64363820903ea 0x1d8c33d87571276) (w 0x1c3ff403f8c46 0x1264658124808b 0xac025c0b70741 0x2fc065889b003a)) (q (w 0x172a015c0d90092 0x37401481a30612 0xfb410c802b01c2 0x12603581968057) (w 0x16641581651879 0x92202fc4330bf5 0x2b041bc806302f2 0x8642a0802b14da))) (q (q (w 0x1863df87a71002 0x28c00683430969 0x162c43c889d053a 0x167c5cb8058801b) (w 0x2ad4004839d001a 0xac3f684550432 0x1504415400d85aa 0xac00687c28057)) (q (w 0x51c37f80610f5a 0x1c6c16a85d90bbe 0xed43ab893b0eb2 0xb9c00383b513d6) (w 0x20bc0ab82e305ba 0x6441a87d9006a 0x3c02a8086801b 0xe6402e8793096e)))) (q (q (q (w 0xb9434982d50d02 0x1aac61d8b5d1712 0x1d5c3b088e103be 0x1ffc48c8e7d0c46) (w 0x20d43ec882f105a 0xc8c60d400f8032 0x237c2ad8e7d046a 0x20ac0f68c3b1712)) (q (w 0x23842fc87d9105a 0x1d5c36387450e6a 0x20bc30f87590ebe 0x20d404d80211aee) (w 0x52a007c00f0032 0x15c35e8231041a 0x223c4358bf71222 0x16b461d81df05ca))) (q (q (w 0x239441689190b5e 0x1d5c47087590d8e 0x1f6441780190c46 0x3c00c8e7d0ffe) (w 0x3e41a8007001a 0x96c3c9805d0f59 0xd613d800e8057 0x194464980d303ad)) (q (w 0x43c02f405588a6 0x96c27f87ac80bb 0x378c3be89130c46 0x1f6474a882b0a82) (w 0x3e01a800f001a 0x26c4311802b0041 0x19443be89130c3e 0x3400787d9157e))))) (q (q (q (q (w 0x150427f400d806a 0x20d40068018801f 0x1c6c047803e801b 0x1d6436382091222) (w 0x38407c402b8c46 0x13a40164035817a 0x39ec327400d801a 0x640068834805b)) (q (w 0x1d5c4708afe801b 0x20d473e803f8c46 0x18648c8a7a80bf 0x24a202fc05f0031) (w 0x201c41a406b8ad6 0x22f41bc805880f3 0x187c3ab893b0a9a 0x1c03c854100d6))) (q (q (w 0x3c15b406b80be 0x1ac3be8913076a 0x2d9402fc7d900be 0x20d473e8af5106a) (w 0x17e00c805f0042 0x24ec5b1837908d5 0x5a43d6406b8eae 0x1ac02f40799182)) (q (w 0x1f640fd804500f2 0x1ae3ec89531b46 0x1c6c23880c91749 0x64035883480f3) (w 0x1154472807880d7 0x1454193862280f3 0x1ac403c87230eb2 0x206329821108f6)))) (q (q (q (w 0x1e41e5800b0d65 0x21638d8455095e 0x7406680e90265 0x2bc185819d0052) (w 0x226c1d0829d0542 0x2ba043c0c30432 0x38c05f8037037a 0x21e2dd814f010e)) (q (w 0x5c40438abf0271 0x1f6441a805f00d6 0x20466a40878032 0x11543ab80ff11c2) (w 0x24bc1a38ac28103 0x112423784af09f6 0x1c6c4708cd50e52 0x1d5c3b080ff11ca))) (q (q (w 0x1ffa046c4550eb2 0x162c2f88b610102 0x206311875711c2 0x2074040808d0fa5) (w 0x39f4311858b0be2 0x34043805f00d6 0x3600c8835000e 0x1fc1a2839b00d9)) (q (w 0x11c45368ac10a22 0x1eb202fc95f08de 0x115473e882d0056 0x197416a87d90752) (w 0xae006804519ea 0x35dc73e80211c75 0x18a4012831680d7 0x128c2238951005e)))))))) (q (q (q (q (q (w 0x5c312856b008e 0x55450d871d0eb2 0x1934003836100d6 0xac6bb800d1cfa) (w 0x2844698334802f 0x1d5c49d87ad1056 0x9ec50d80210c4a 0x39f41d480170002)) (q (w 0x3405a802b001a 0x17c3d540178032 0x24ec39482090f46 0x1d84472871b0e3a) (w 0x9631187590eae 0x1ca4015c1b91039 0x1d5c3b088e51276 0x9473e86230eb2))) (q (q (w 0x193400383610ffe 0x5c73e800d0752 0x1043ac40258a9a 0x941b08e7d0c46) (w 0x9600680070c9a 0x26ec1a28449077d 0x1061db846f14da 0x1d5c49d8001105e)) (q (w 0x20742a687610e52 0x188c3ac88e50752 0xea406a8e7d0ffe 0x1b6230818e80d7) (w 0xedc07d8b170d26 0x1eb4417882b12be 0x11543ec881d1c72 0x21fc394806b0ffe)))) (q (q (q (w 0x188c3ac87570ec2 0x940008e7d0752 0x9600b800d000e 0x1c6c49d872900bd) (w 0x1d643ab876111ca 0x1143ec881d0c46 0xea4003854d06be 0x8cc00b8e7d001a)) (q (w 0x6c5074007804a 0x2b044bd83450892 0x841db845508de 0x1d7c39a8233105e) (w 0x257c41587571276 0x2f0458b87610e52 0x188c3ac88e5103a 0x2145c3401b8752))) (q (q (w 0x44168d7705da 0x2074415895f0036 0x1d843948757004a 0x188c3ac804508aa) (w 0xea400b8e7d000e 0x1e00c87d9001a 0x13fc6a2844b0315 0x2b34003400d889a)) (q (w 0x2b34037803e802f 0x2bfa00dc835000e 0x188c3ab88e1159a 0x6242e64025800e) (w 0x15fc08c80110286 0x1e4c48983b5000e 0x2bfc131877d02ca 0x3640128251002e))))) (q (q (q (q (w 0x2b34030401b8036 0x9641da4025800e 0x1e4c3be80631226 0x2464131864f084e) (w 0x2b3400380250036 0xb200dc835000e 0x8430f875711c2 0x1c56688350036)) (q (w 0x9656b80068037 0xb644b838b1305 0x2fe2011c0ad0045 0x3342cd88971ba2) (w 0x192c59d81330196 0x52201fc0070582 0x740ce81fd0336 0xb0407480e310f2))) (q (q (w 0x12c0574045800e 0x1c160803f1676 0x1ac403c403f808a 0x23843ac8a33028a) (w 0xc543ff86230eae 0x1eb4037803f04fa 0x141201fc82f02fa 0x1eb401f87c300de)) (q (w 0x23840128b92807f 0x963c989810eae 0x943c986590ffd 0xed433b89ba804b) (w 0x11640e800f0fda 0x114025c3e71055 0x2072022c03f0036 0x26f42d2401b8036)))) (q (q (q (w 0x238416a8c850166 0x2384329861f0eae 0x73a02fc61f0eae 0x15ac004801100ea) (w 0x12c134816500be 0x1c01280450036 0x6e41a882f007e 0xea2001c0030009)) (q (w 0x1d5c3d6893b074a 0x96037801b0c46 0xfe3f6806f0111 0xfc2bf849d003d) (w 0x196c40e802504e6 0x7e00d80071a4a 0x8403780510751 0x7c11d8a1b1aee))) (q (q (w 0x7e00d800715ae 0x24ec39480410ffd 0x1d643ab876111ca 0x34941b0881d0c46) (w 0x1c1d4864d0a9a 0x9600f806f0036 0x286c3ff802b0e39 0x1c3268361194a)) (w 0x24ec3b0872911ca 0x8431087590eae 0x15c01b00de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114734827),(1,22972247214609229620199452),(2,2804229396314603143186),(3,2072768),(4,16107765865),(5,26642759731),(6,69823583623031898032840887),(7,129208120058039),(9,1062978719843836059),(10,224855228514332),(11,16980467937),(12,120),(13,139654957236345),(15,9335133482317805199473),(16,16108011625),(17,8671010163268890681434),(18,9335133492213409849457),(19,16912425025),(21,76473413563731749711036537),(22,1040455772226937011),(23,72846267106947196717179033),(24,15704498285),(25,1558295504352763971),(26,8302025740548591312986),(27,596758434229871177646676074586),(28,76171071311253015941808304),(29,138551351017529),(30,25234178169),(33,140195786080307),(35,126457259958377),(36,544982287914557471),(37,126452361011313),(38,13422698601),(39,132506654802103),(41,4464494916889773056025),(42,520008283728179411727948227864998265176103),(44,129205905317990),(45,8389599297),(46,61146779990769587048552854157449855004),(48,9372026982006405406776),(50,38387859348741211426111512),(51,999920077112557658),(54,126045163873540411748663314),(55,1491001),(57,16175161470),(59,8301994212603360493704),(60,15385854622602168320030),(61,959377234501804185),(65,106115154460847),(68,544997683828957240),(69,873798944165216409),(72,128651250049080),(78,70125556782979528468431001),(79,8301994210403800236185),(84,14094708658025691275311),(86,14295916634),(88,572023680713711719),(89,127007083389107),(91,102814874558554),(92,1540331138320056390),(93,12885926009),(99,1270046982970499095),(101,129206240960602),(103,1878069771607171157),(104,123709890928730),(105,66527030845495),(118,7951496880412847521809884244312120),(119,121510330343514),(120,121510330736730),(121,873801142919979098),(123,70125962638370748514099353),(126,1085491218207965337),(127,207266465456159),(130,25503285373),(131,8670983145520021233754),(132,990907380299677786),(134,1139543212782264473),(139,15385719566844646334521),(141,15385643027639401406549),(144,139104060186714),(145,139103053381722),(147,1040437629546848406),(152,115465033918156737394311234),(154,14499703854018851078172),(155,1062978720179544154),(157,8892398107152958750873),(159,15238776085762711937070),(163,1765480880501809182),(167,8892393622245230207066),(169,1148524019664019609),(172,14295916706),(177,8560329687830376079496),(185,1085497267535339696),(186,115466325190254541849231384),(198,123160269275327),(201,841897152841763201380898062356),(208,123160269275294),(213,7748813913771533008054914541600814),(216,186922681393172),(228,563016479579676728),(234,115465993148854618477428783),(238,8523413698729867526295),(239,227057674657871),(244,208922913775681),(247,1896069324897665081),(248,129208120058014),(265,14353287452428698738770),(269,122608902725799),(270,563016480854605880),(272,563016481458946093),(276,186922681475123),(282,126034317165496074863132702),(286,93695551495308344738373654),(288,1085494518756270273),(289,1720444883556638767),(300,1013420430030217366),(351,112163139592379),(376,1720444884227645487),(377,572023680713678921),(378,562982942528651284),(384,113262651236535),(387,3136288802389140717589),(400,4686036011203081019477),(404,544992735221301270),(415,17114603584),(418,22951796803),(426,1765621069173604417),(446,188021991923785),(454,27985420317),(456,209463542505522),(468,2089050),(469,1032282),(474,206724293787769),(481,1085491218744918169),(525,490946790309535772),(539,1612349146718330947),(545,132506252288193),(556,22817710099),(580,1148524020469522608),(626,1085478024068251801),(628,139104395993275),(637,25636626479),(639,127008761258167),(641,4612172461069321281586),(642,572023677089415223),(646,132506923622583),(663,14020912673430610313261),(666,132506990485697),(691,114860718573300311793557586),(692,9371999915327724838936),(704,66526560960568),(728,132506721984621),(759,33854018603831621241389086),(773,1085495068377850032),(794,1085491218207981721),(799,68727597760541),(821,216059135492124),(824,220457182003228),(828,22885146684),(829,3547457),(833,213310356422684),(835,217708402933788),(837,4132561623149539852316),(843,231453774987314),(856,3219739),(867,3416373),(905,3449175),(909,3416411),(910,229254751731762),(916,3514721),(922,3481959),(924,227066198753383),(930,3481969),(936,25503432812),(949,3416445),(1071,1693419987928932408),(1074,4464580494080531169330),(1081,208915598770241),(1082,1720477324451766382),(1087,3383607),(1095,2878034374362090684444),(1099,13020651699),(1113,11437801014920722440230),(1120,210019607298175),(1132,69825901248591),(1136,3383679),(1138,3416405),(1140,25703686200),(1141,139101912703165),(1142,27918278712),(1149,139104395894977),(1153,186922681532441),(1158,210015244656719),(1159,227057674633295),(1166,9335137974922719461552),(1174,139104396091548),(1178,23220412442),(1181,3383639),(1193,25233924161),(1194,1085473625820594360),(1197,8892344075503443386521),(1198,140202632290487),(1201,139102986444957),(1203,121510263562434),(1206,1148545463832027319),(1223,13208922725546103660648),(1234,3088727),(1246,66528037576777),(1253,563016481123401784),(1258,25502392379),(1259,188022595706905),(1266,188023401308233),(1270,69827109437544),(1273,206716307120201),(1282,12215058517),(1287,23576045938027306682605586),(1293,12483739699),(1331,15906611389),(1334,22951977030),(1335,25502392349),(1339,132507057873052),(1341,69827109437496),(1345,563016481123041336),(1349,139104396075196),(1350,1720504262822486143),(1372,8560293671679284551816),(1375,105565599555647),(1376,22951976982),(1386,210562986975282),(1421,69827109044280),(1425,27985420347),(1470,208915598811181),(1473,208915598811213),(1481,210022425419889),(1483,13624737991),(1519,1139543212648317130),(1530,563016481123033144),(1550,17114341559),(1551,68009198652322638539915417),(1556,17114292407),(1564,127006546550967),(1566,129208120033446),(1573,544992736093814834),(1586,132506990739649),(1600,1080988168939872365),(1602,1040437629546848434),(1609,1720563082667376671),(1618,17114341563),(1625,68727597793336),(1632,102816686727343),(1646,228706942304318),(1649,123159329726664),(1672,1139543212648120490),(1682,17114603713),(1690,53881774587954),(1693,27985420396),(1709,138552223965370),(1717,69827109388350),(1723,15705358435),(1734,128658296529007),(1736,918840439406518426),(1744,7527140881267734954138),(1747,1711554783766814749),(1754,102262970982504),(1758,12885925949),(1806,8707921675710759395486),(1807,4464580486933705687065),(1820,1490995),(1827,544992736429383753),(1832,544992184660123679),(1853,139653682085999),(1854,12885893177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2304538 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x6c0158d25000d 0x7e417801f004a 0x7c012cc1d000d 0x258a00dc0190036) (w 0x4842e3892d0246 0x14143e1401f800e 0x15ac4f6402b8f5a 0xb0417b8954807f)) (q (w 0x69a020c00704ce 0x15245458083058e 0x338c5ef8d110c2e 0x1c10186070a6a) (w 0x6c00b85bb0082 0x10648e8006802f 0x23ac2e2860b0c85 0x80c020c0070082))) (q (q (w 0xfc00d800704ce 0x15e4020403f8032 0x10600382670406 0x1043268e7b007d) (w 0x6a00bc01b002e 0xac00c401f803e 0x4fa015c01700de 0x13ec03c81ab0d62)) (q (w 0x3fc47487590eae 0x1ffc40e86231636 0x7c015827d11f6 0x6c003831f00de) (w 0xaa00bc0170032 0x5e00d801709d2 0x9600b80251069 0x14d2015c0171069)))) (q (q (q (w 0x1ffa01fc007021a 0x1c47d803f140a 0x219201fc01b004a 0x632020cd77008e) (w 0x10432d865d0482 0xac6528a1b007e 0x116c003806f0032 0x5c012801f00e6)) (q (w 0x349441a401b8036 0x1e003801b002e 0x99c02740179066 0x1f640f488328037) (w 0x6c037401f800e 0x24ec10986828037 0x1d5c15c82bb11c2 0x114c0e486231506))) (q (q (w 0x5c018882d106a 0xae00d8e7c804b 0x9201fc0cf0eb1 0x223a012c50d0056) (w 0x77c6d3852f0152 0x1dac36388e110fe 0x188c3ac875711ca 0x1eb40e480d30092)) (q (w 0xac00b8025106a 0x16c19f40258ffe 0x9600c8025002e 0x18d2015c03f0c3d) (w 0x256c1e184e50436 0xd14002403f9cfa 0x98c70f81c9000b 0x83430f87571276))))) (q (q (q (q (w 0x114c4198c4b041e 0x283c1944041800e 0x34c30f8759046a 0x114c625820f041a) (w 0x17b402a855a808b 0x236402080450486 0x1cd43ac8b231056 0x24ec4708c930ebe)) (q (w 0x114c419861f0eae 0x14bc0014041800e 0x98c70f81c90007 0x1b1c3b5863f08a6) (w 0x64a022c61f0eb2 0x14bc00a83070de2 0x1143c9803f0392 0x1b1c02085370a72))) (q (q (w 0x18fc3ac88e50ed6 0x20cc41584530c3e 0x1200ac0070732 0x72438e820d041e) (w 0x2394481826308a6 0x1600388330f26 0x1429b85390005 0x1dac363893b1206)) (q (w 0x1d643ab81c911ca 0x1e4c01e826300a6 0xe00384531066 0x19c202814f0f85) (w 0x1dac59180cf003e 0x1d64221896706ea 0xf1420e8ab90712 0x441e1802f0c46)))) (q (q (q (w 0x17c400184a3007e 0x111c1cc88331056 0x9441a80150ad6 0x391c4154003800e) (w 0x53a002c0470fda 0x1200ac0b714ee 0x1f0a001c0250006 0x1671c820b1852)) (q (w 0x35dc41980310a06 0x9400183a90002 0x39446b54003800e 0xe00187fe804b) (w 0xbe15d805705e9 0xf610182730275 0x6201fc20b0085 0x72434540038006))) (q (q (w 0x41431c82b90b16 0x1d643b5838d0c7a 0x1c2f888330c46 0x6c2021c7ff0083) (w 0x11611382250cf2 0x193c2a8854f1a69 0x2074419832115aa 0xf46324049800e)) (q (w 0x39f413185850f26 0x1241d5403d8086 0x13c41580470056 0x9440378833008a) (w 0xc01e85f10082 0xe00c87ff000e 0x45c3cc856919b9 0x321404582d50f3e)))))) (q (q (q (q (q (w 0x59400785450a86 0x98c61c84ff0166 0x1f0a007c00700de 0x188c3ac8b231872) (w 0x4fa015c0071066 0x2df45c182f10cd6 0x1d643ab876b11c2 0xbc31180071066)) (q (w 0x20d401587ad1c72 0xc0078833105e 0x51c327402b800e 0x24ec47084531926) (w 0x2df45c1866b0eae 0x20bc4f987590ed6 0xc00487ed0c7e 0x20d401580071066))) (q (q (w 0x20bc02588348057 0xae69280030056 0x9e00380270fb1 0x13fa015c7ff0056) (w 0x13ec447402f8a66 0x1d5c470890d01fe 0xf408d83aa807b 0x2df45c181050a82)) (q (w 0x188c3ac876b071a 0x1c419881d105e 0x7bc01783b4807b 0x27543ac876f08a6) (w 0x1bc61c87c31646 0x20cc02d87d9007a 0x1ffc00380030056 0xbe39c87568057)))) (q (q (q (w 0xba01ec45500d9 0x8a4343803d0752 0x1dac22c863d1706 0x88431f875911ca) (w 0x20cc417882b0c3e 0x1c001802b0042 0x15fc4b640038ffe 0xe00180188057)) (q (w 0x324c1be81db0bdd 0x238422d86530c9e 0x116c2b3403d9276 0xce01981308083) (w 0xa2021c5790b61 0x27c0b18071013a 0x9cc03d82590022 0x143446040458006))) (q (q (w 0x1d5c3b588e1003e 0x243c44740498eb2 0x12e49d88e11926 0x1c41980431965) (w 0x4dc70e4043905e 0x254a028c035009f 0x10c41787d90092 0x17c40304043906a)) (q (w 0x188c4d289d68093 0x1242a084ff0f5a 0x10c2bf80450f26 0x243409a8354808b) (w 0x23845378b7d0c76 0x188c3ac87570ed6 0x1146de87d90086 0x16d44e54045802e))))) (q (q (q (q (w 0x116c27d804a80a7 0x2df4537875711c2 0x14c31087590ed6 0x17c40228009002e) (w 0xcc53640458086 0x1d5c38d893b08b6 0x22431188e90eb2 0x10c2a68045103a)) (q (w 0x13c2d489ca8067 0x13a022c7c3006a 0x872025c88f01ce 0xb54079829d054a) (w 0x8c44b8653151a 0x8e310875711c2 0x12e2d485b50095 0x13e4748b930085))) (q (q (w 0x18843ac8b230089 0xcc0688017015a 0x21d2022c04f0006 0x19440288abf001a) (w 0x34405685a90be6 0x5a006c04d092a 0xd40f8405197ea 0x15600180d1015a)) (q (w 0x2c8c028877b0019 0x11402680550f86 0xcc0218003009e 0x12c4e5400d802e) (w 0x8c3f6843103aa 0x2df453787c3121a 0x1dac591874511c2 0x18843ac875f0eae)))) (q (q (q (w 0x17cc69d4023903a 0x8c3118a7b0eb2 0xcc00b800d0092 0x3641a80430006) (w 0x8e0f883110cb9 0x23b43b58d25003d 0x22cc3d6401f801a 0x30f402c82d502a2)) (q (w 0x32040118b970cba 0x2c8c43f863b0f86 0x15343ac87570ed6 0x34946de85410002) (w 0x7c31180071066 0x244419401f801a 0xb43f64023800e 0xbf4009829d137a))) (q (q (w 0xaac6de85a90f86 0x207410e89cb054a 0x20bc2a08833003e 0x1c00680230002) (w 0x15841bc85808027 0x8c2a080130ad6 0xda006c00d0752 0x3642009c0f10b7a)) (q (w 0x42200fc013002a 0x225c00e80cb01de 0xafc6d0829d033a 0x5640208013002a) (w 0x1f0c3298a8d05aa 0x1dac38d8b2311c2 0x1d643ab8d8d0bc6 0x20ac001862314f6))))))) (q (q (q (q (q (w 0x20cc41a85f1001a 0x1c41980bb000e 0x1dbc00387508027 0x141d4845b0d2e) (w 0x4018800d1aee 0x1600388330026 0x14417802f10bd 0x24d2009c00d1056)) (q (w 0x20745608515018e 0x1ca43ab893b0e36 0x19c435a8b230ec2 0x1d643b58b7d14de) (w 0xea4029882b10be 0x20bc00680210026 0x560038833000a 0x1fb411e809f0171))) (q (q (w 0x219403689e500d2 0x21fc00187ad1c72 0x29bc34387571276 0x1dac5be802100a6) (w 0x217c3ac801508b6 0x344158005105e 0x1c00983a91066 0x1d6459187c31852)) (q (w 0x20ac002882f10be 0x1c0098833001a 0x219420d822a802b 0x3b422d84370016) (w 0x543ec8dbd10e6 0x14c53786870cd6 0x19ec5be80130752 0x1d8c3b586c70e6a)))) (q (q (q (w 0x8442f87590ebe 0x20cc4158005105e 0x1fda002c007001a 0x1c413400b800e) (w 0x76003883c8027 0x356a011c0071095 0x1c01c402d800e 0x1e003803a805f)) (q (w 0x6200fc0ad003d 0x13ec0d54031800a 0xce3ab88e10ca6 0xde01882630f25) (w 0x19201cc58501ed 0xee3de8025804a 0x7c01989e50fd5 0x24ec18f82330076))) (q (q (w 0x7a019c61f0eae 0xcc3e287ef007a 0x1d5c3ac85f11646 0x2a00fc58b0c3e) (w 0x263a00ec01d004a 0x98c119801d003e 0x11c30f875f0e6a 0xe43c9401d906a)) (q (w 0x39f40378003003a 0x7600c803104c6 0x12642988a670c0d 0x474180843f0006) (w 0xc4037863501fa 0x98c73e87930406 0x7600c801d0062 0x25740a981730341))))) (q (q (q (q (w 0xb401787930406 0x94413182030912 0xc403783031852 0xe4200fc019003a) (w 0x39f40038105007e 0xea40188d77003e 0x72000c01d0002 0x62000c0011a4a)) (q (w 0xc400080079cfa 0xc400380310036 0x23840ba80168003 0x2074010861f0eae) (w 0x441a807d063e 0x40108db4800f 0x1e0038c29002e 0xdc003806f0009))) (q (q (w 0x6e000882e800f 0x7601a81070051 0x7e00d856d1b69 0x2b40688cc10039) (w 0x2c40038003105a 0x1bc00f801b04a2 0x307a00ec3ab000a 0x1dc02e82bf03d6)) (q (w 0x18c2498379070a 0x9640088b7d14de 0x1fb4389876b0e8a 0xbcc3be877b0efe) (w 0xc3c9864f08b6 0x1bc17b80070a1e 0x98c00e801f0bb2 0xe00d856d000a)))) (q (q (q (w 0x7c0018c291069 0x5c415800500de 0x2c8c4de87bc8007 0x400787590036) (w 0xc00a806f1872 0xc000800f076a 0x1d644f94005802a 0x208c3e087eb1646)) (q (w 0xc0078c39000a 0x1600a806f0002 0x196a003c06f0019 0x3214093861703ba) (w 0xc002830302ca 0x3a002c003000e 0xc00080150056 0x344de800a801b))) (q (w 0x1400980010046 0x36d2002c003000e 0x3c61c80010012 0x5403780010006) (w 0x640028d25002e 0x19004e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h44 h46 h47 h50 h58 h59 h61 h64 h84 h90 h107 h114 h119 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u20 := (R u84 Z951 84)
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
  have good : Claims4 f s2304538 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4117,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1204,(R u70 Z1947 70),(R (R Z2906 u119 119) u128 128)⟩,⟨Z529,Z1440,(R Z2166 u122 122),Z3353⟩,⟨(R u71 Z727 71),Z1566,Z2418,Z3671⟩,⟨(R u84 Z995 84),(R u43 Z1757 43),Z2690,Z3885⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4142,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 Z1261 121),(R u71 Z2002 71),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨Z579,(R Z1479 u125 125),Z2266,Z3422⟩,⟨(R Z787 u72 72),Z1588,Z2472,Z3758⟩,⟨Z1043,(R Z1824 u44 44),(R (R Z2748 u119 119) u125 125),Z4063⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4158,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1353,Z2048,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R Z627 u69 69),Z1511,Z2315,Z3500⟩,⟨(R u65 Z834 65),(R Z1639 u128 128),(R u121 Z2525 121),Z3824⟩,⟨(R u70 Z1093 70),Z1849,Z2787,Z4082⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R u26 Z1388 26),(R u57 Z2081 57),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨(R u70 Z677 70),Z1540,Z2366,Z3610⟩,⟨(R u84 Z929 84),Z1693,(R (R Z2641 u119 119) u123 123),Z3863⟩,⟨(R u71 Z1144 71),Z1895,Z2815,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4121,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u26 Z1220 26) 57),Z1952,(R (R Z2910 u119 119) u128 128)⟩,⟨(R Z552 u44 44),Z1456,(R u43 Z2185 43),Z3376⟩,⟨Z735,Z1571,(R Z2430 u107 107),Z3708⟩,⟨(R u84 Z1001 84),Z1773,(R Z2694 u114 114),Z4019⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4146,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u26 Z1275 26),Z2019,Z3098⟩,⟨Z599,Z1485,(R Z2271 u107 107),Z3432⟩,⟨Z792,Z1599,Z2483,Z3762⟩,⟨(R Z1053 u69 69),Z1829,Z2753,Z4068⟩⟩,⟨⟨⟨Z417,Z4162,Z417,Z417⟩,(R Z1371 u123 123),(R Z2059 u72 72),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u6 Z638 6),Z1523,(R Z2326 u125 125),Z3566⟩,⟨Z845,(R u1 Z1653 1),(R u121 Z2532 121),Z3833⟩,⟨(R u70 Z1100 70),Z1860,(R Z2800 u114 114),Z4086⟩⟩,⟨⟨(R u43 Z490 43),Z1407,(R u121 Z2107 121),Z3319⟩,⟨(R u7 Z688 7),Z1546,Z2371,Z3616⟩,⟨Z937,Z1721,(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨(R Z1158 u119 119),(R u6 Z1912 6),Z2821,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u84 Z187 84),Z4134,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u57 Z1229 57),(R u7 Z1971 7),(R u57 Z2928 57)⟩,⟨Z563,Z1462,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3384⟩,⟨Z755,Z1576,(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),Z3718⟩,⟨Z1015,(R (R Z1794 u67 67) u107 107),Z2706,Z4024⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4150 u50 50) u114 114),(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R u26 Z1295 26) u58 58),Z2028,(R (R Z3102 u122 122) u123 123)⟩,⟨Z610,(R u26 Z1492 26),(R (R Z2298 u46 46) u47 47),Z3443⟩,⟨(R u1 Z804 1),Z1624,(R Z2487 u128 128),Z3784⟩,⟨(R u6 Z1067 6),Z1834,Z2761,Z4072⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4166,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1375,Z2064,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u70 Z661 70),(R Z1532 u90 90),Z2357,Z3574⟩,⟨Z898,(R u65 Z1673 65),Z2600,Z3840⟩,⟨Z1110,Z1880,(R Z2805 u114 114),Z4090⟩⟩,⟨⟨Z506,Z1411,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3327⟩,⟨(R u7 Z700 7),Z1552,Z2377,Z3641⟩,⟨(R u84 Z979 84),(R (R Z1742 u66 66) u114 114),Z2655,Z3877⟩,⟨(R u84 Z1190 84),(R u6 Z1924 6),Z2859,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4138,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1255 121),(R u71 Z1991 71),(R u121 Z2944 121)⟩,⟨Z569,Z1471,Z2262,Z3390⟩,⟨Z771,Z1584,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3724⟩,⟨Z1035,Z1799,Z2732,Z4028⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4154,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1344 u59 59),Z2038,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z618,(R u26 Z1499 26),Z2304,Z3472⟩,⟨(R u65 Z824 65),(R Z1635 u128 128),(R u57 Z2503 57),Z3806⟩,⟨(R u6 Z1077 6),Z1841,(R Z2776 u50 50),Z4076⟩⟩,⟨⟨(R Z443 u2 2),Z1381,(R u57 Z2074 57),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨(R u70 Z670 70),Z1536,Z2361,Z3589⟩,⟨(R (R Z921 u3 3) u20 20),(R u65 Z1682 65),(R Z2615 u59 59),Z3859⟩,⟨(R u7 Z1129 7),Z1886,Z2811,(R (R Z4095 u50 50) u114 114)⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R u84 Z1421 84),Z2158,Z3337⟩,⟨(R u71 Z720 71),Z1562,Z2410,Z3652⟩,⟨(R u84 Z986 84),Z1746,(R u84 Z2680 84),Z3881⟩,⟨(R u84 Z1196 84),(R u70 Z1940 70),(R Z2881 u64 64),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4118,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u84 Z1207 84),(R u70 Z1949 70),(R (R Z2907 u119 119) u128 128)⟩,⟨Z535,(R Z1450 u61 61),(R Z2167 u122 122),Z3372⟩,⟨(R u71 Z729 71),Z1567,Z2422,Z3689⟩,⟨(R u84 Z998 84),(R u43 Z1760 43),(R u84 Z2691 84),Z3886⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4143,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1263 u90 90),(R Z2005 u119 119),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z580,(R Z1480 u125 125),Z2267,Z3425⟩,⟨(R Z789 u72 72),Z1589,Z2474,Z3759⟩,⟨Z1045,Z1826,(R (R Z2750 u119 119) u125 125),Z4064⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4159,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1354,Z2049,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R Z628 u69 69),Z1516,Z2317,Z3505⟩,⟨(R u65 Z835 65),Z1640,(R u121 Z2528 121),Z3826⟩,⟨(R u70 Z1095 70),Z1850,Z2788,(R (R Z4083 u50 50) u114 114)⟩⟩,⟨⟨Z474,(R u26 Z1391 26),(R u121 Z2096 121),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨(R u70 Z679 70),Z1541,Z2367,Z3613⟩,⟨(R u84 Z931 84),Z1695,(R (R Z2642 u119 119) u123 123),Z3864⟩,⟨(R u71 Z1148 71),(R Z1900 u69 69),Z2817,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4122,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 (R u26 Z1223 26) 57),(R u7 Z1962 7),(R Z2911 u128 128)⟩,⟨Z556,Z1457,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3378⟩,⟨Z739,Z1572,(R Z2431 u107 107),Z3710⟩,⟨(R u84 Z1002 84),Z1775,Z2700,Z4020⟩⟩,⟨⟨⟨Z368,(R (R Z4147 u50 50) u114 114),Z368,Z368⟩,(R (R u26 Z1291 26) u58 58),Z2022,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨(R Z601 u5 5),(R u26 Z1488 26),(R Z2274 u107 107),Z3437⟩,⟨(R u1 Z795 1),(R Z1609 u64 64),(R Z2484 u128 128),Z3763⟩,⟨(R Z1055 u69 69),Z1830,Z2755,Z4069⟩⟩,⟨⟨⟨Z421,Z4163,Z421,Z421⟩,(R Z1372 u123 123),(R Z2060 u72 72),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u6 Z641 6),(R Z1528 u90 90),(R Z2327 u125 125),Z3569⟩,⟨(R (R (R Z868 u2 2) u20 20) u50 50),(R u1 Z1656 1),(R Z2537 u114 114),Z3835⟩,⟨(R u70 Z1102 70),Z1869,(R Z2801 u114 114),Z4087⟩⟩,⟨⟨(R u43 Z493 43),Z1408,(R u121 Z2109 121),Z3320⟩,⟨(R u7 Z691 7),Z1547,Z2372,Z3619⟩,⟨Z939,Z1724,Z2647,Z3874⟩,⟨Z1163,(R u6 Z1915 6),Z2823,Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4135,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u57 Z1231 57),(R u7 Z1974 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z564,Z1465,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3385⟩,⟨Z758,Z1578,(R (R (R Z2457 u44 44) u46 46) u47 47),Z3719⟩,⟨Z1031,(R (R Z1796 u67 67) u107 107),Z2712,(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z4151 u50 50) u114 114),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1322,(R Z2033 u8 8),(R (R Z3103 u123 123) u128 128)⟩,⟨Z612,(R u26 Z1493 26),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3445⟩,⟨(R u1 Z806 1),Z1625,Z2488,Z3787⟩,⟨(R u6 Z1069 6),Z1836,Z2762,Z4073⟩⟩,⟨⟨⟨Z434,Z4167,Z434,Z434⟩,(R u26 Z1376 26),(R u57 (R u43 Z2067 43) 57),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R u70 Z664 70),(R Z1533 u90 90),Z2358,Z3575⟩,⟨Z911,(R u65 Z1675 65),Z2606,Z3841⟩,⟨(R u7 Z1116 7),Z1881,Z2807,Z4091⟩⟩,⟨⟨Z512,(R u84 Z1418 84),(R (R Z2141 u44 44) u58 58),Z3328⟩,⟨(R u7 Z703 7),Z1553,Z2378,Z3642⟩,⟨(R u84 Z981 84),(R (R Z1743 u66 66) u114 114),Z2664,Z3878⟩,⟨Z1191,(R Z1926 u46 46),Z2860,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4139,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1257 121),(R u71 Z1993 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z575,(R Z1476 u125 125),Z2263,Z3412⟩,⟨Z777,Z1585,Z2466,Z3733⟩,⟨Z1037,Z1800,Z2736,Z4029⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4155,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1345 u59 59),Z2042,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z619,(R u26 Z1500 26),Z2306,Z3488⟩,⟨(R u65 Z826 65),(R Z1636 u128 128),(R u57 Z2505 57),Z3816⟩,⟨(R u70 Z1086 70),Z1846,Z2781,Z4077⟩⟩,⟨⟨Z451,Z1382,(R u57 (R u43 Z2076 43) 57),(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128)⟩,⟨(R u70 Z673 70),Z1537,Z2362,Z3591⟩,⟨(R u84 Z925 84),(R u65 Z1684 65),(R Z2616 u59 59),Z3860⟩,⟨(R u7 Z1130 7),Z1889,Z2812,Z4096⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R Z1424 u90 90),Z2161,Z3339⟩,⟨(R u71 Z721 71),Z1563,Z2411,Z3656⟩,⟨(R u84 Z988 84),(R u43 Z1748 43),Z2681,Z3882⟩,⟨Z1198,(R u70 Z1941 70),(R Z2884 u64 64),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4119,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1213 u72 72),(R u70 Z1950 70),(R Z2908 u119 119)⟩,⟨(R Z550 u44 44),(R Z1451 u61 61),(R Z2168 u122 122),Z3373⟩,⟨(R u71 Z730 71),Z1569,Z2424,Z3696⟩,⟨(R u84 Z999 84),(R u43 Z1763 43),(R u84 Z2692 84),Z4017⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4144,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u26 Z1270 26),Z2011,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨Z590,Z1481,Z2268,Z3427⟩,⟨(R Z790 u72 72),Z1590,Z2479,Z3760⟩,⟨Z1048,Z1827,(R Z2751 u125 125),Z4065⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4160,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1365,Z2051,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R Z631 u69 69),Z1517,(R Z2323 u125 125),Z3563⟩,⟨(R u65 Z837 65),(R u1 Z1644 1),(R u121 Z2529 121),Z3829⟩,⟨(R u70 Z1097 70),Z1851,Z2793,Z4084⟩⟩,⟨⟨Z477,Z1394,(R u121 Z2098 121),Z3317⟩,⟨Z682,Z1543,Z2368,Z3614⟩,⟨(R u84 Z933 84),Z1704,(R Z2644 u123 123),Z3866⟩,⟨(R u71 Z1150 71),(R Z1901 u69 69),Z2818,Z4101⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4132,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 (R u26 Z1225 26) 57),(R u7 Z1965 7),(R u57 Z2926 57)⟩,⟨Z557,Z1459,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3380⟩,⟨Z749,Z1573,(R Z2433 u107 107),Z3713⟩,⟨(R u84 Z1003 84),Z1778,Z2703,Z4021⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4148 u50 50) u114 114),(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u26 Z1292 26) u58 58),Z2023,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨(R Z602 u5 5),Z1490,Z2276,Z3439⟩,⟨(R u1 Z798 1),(R Z1610 u64 64),(R Z2485 u128 128),Z3764⟩,⟨Z1057,Z1832,Z2756,(R (R Z4070 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4164,(R u26 Z424 26),(R u26 Z424 26)⟩,(R Z1373 u123 123),(R Z2061 u72 72),Z3211⟩,⟨(R u6 Z647 6),(R Z1529 u90 90),(R Z2328 u125 125),Z3570⟩,⟨(R u84 Z872 84),(R u1 Z1659 1),Z2594,Z3837⟩,⟨(R u70 Z1103 70),(R Z1874 u5 5),(R Z2802 u114 114),Z4088⟩⟩,⟨⟨(R Z495 u3 3),(R u84 Z1409 84),Z2117,Z3321⟩,⟨(R u7 Z694 7),Z1549,Z2374,Z3620⟩,⟨Z942,Z1730,Z2652,Z3875⟩,⟨Z1172,(R u6 Z1918 6),Z2824,(R (R Z4106 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4136,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1232 57),(R u7 Z1977 7),(R u121 Z2942 121)⟩,⟨Z565,Z1466,Z2260,Z3386⟩,⟨(R Z760 u8 8),Z1579,(R (R (R (R Z2458 u44 44) u46 46) u47 47) u64 64),Z3721⟩,⟨Z1032,(R (R Z1797 u67 67) u107 107),(R Z2721 u61 61),Z4026⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z4152 u50 50) u114 114),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1328,(R Z2034 u8 8),(R (R Z3104 u122 122) u128 128)⟩,⟨Z613,(R u26 Z1494 26),(R (R Z2302 u47 47) u61 61),Z3446⟩,⟨(R u1 Z808 1),Z1630,(R u57 Z2499 57),Z3789⟩,⟨(R u6 Z1074 6),Z1837,Z2767,Z4074⟩⟩,⟨⟨(R u26 Z437 26),(R u26 Z1378 26),(R u57 Z2070 57),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨(R u70 Z667 70),Z1534,Z2359,Z3578⟩,⟨Z913,(R u65 Z1676 65),Z2607,Z3854⟩,⟨(R u7 Z1118 7),Z1883,Z2808,Z4093⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u84 Z1419 84),Z2154,Z3331⟩,⟨(R u71 Z714 71),Z1555,Z2379,Z3645⟩,⟨(R u84 Z982 84),(R (R Z1744 u66 66) u114 114),Z2678,Z3879⟩,⟨Z1193,(R u70 Z1935 70),Z2863,Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4140 u50 50) u114 114),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1258 121),(R u71 Z1997 71),Z3052⟩,⟨Z577,(R Z1477 u125 125),Z2264,Z3415⟩,⟨Z784,Z1586,Z2468,Z3735⟩,⟨Z1039,(R Z1820 u44 44),Z2745,Z4030⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4156,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1346 u59 59),Z2043,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z622,Z1509,Z2309,Z3489⟩,⟨(R u65 Z830 65),(R Z1637 u128 128),(R u57 Z2506 57),Z3817⟩,⟨(R u70 Z1089 70),Z1847,Z2782,Z4078⟩⟩,⟨⟨Z454,Z1385,(R u57 (R u43 Z2078 43) 57),(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128)⟩,⟨(R u70 Z674 70),Z1538,Z2363,Z3596⟩,⟨(R u84 Z926 84),(R u65 Z1685 65),(R Z2618 u59 59),Z3861⟩,⟨(R u71 Z1139 71),Z1890,Z2813,Z4097⟩⟩,⟨⟨Z527,Z1428,(R Z2164 u122 122),Z3341⟩,⟨(R u71 Z723 71),Z1564,Z2412,Z3661⟩,⟨(R u84 Z992 84),(R u43 Z1751 43),(R u84 Z2682 84),Z3883⟩,⟨(R u84 Z1200 84),(R u70 Z1944 70),Z2897,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4120,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1216,(R u70 Z1951 70),(R (R Z2909 u119 119) u128 128)⟩,⟨(R Z551 u44 44),(R Z1453 u61 61),(R Z2169 u122 122),Z3375⟩,⟨(R u71 Z732 71),Z1570,(R Z2429 u107 107),Z3707⟩,⟨(R u84 Z1000 84),(R Z1769 u3 3),(R u84 Z2693 84),Z4018⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4145,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u26 Z1272 26),Z2016,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨Z596,(R u26 Z1482 26),Z2269,Z3430⟩,⟨(R Z791 u72 72),Z1593,(R Z2482 u128 128),Z3761⟩,⟨(R Z1051 u69 69),Z1828,(R (R Z2752 u119 119) u125 125),Z4066⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4161,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1370 u123 123),Z2054,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u6 Z635 6),Z1522,(R Z2325 u125 125),Z3564⟩,⟨Z840,(R u1 Z1647 1),(R u121 Z2531 121),Z3830⟩,⟨(R u70 Z1099 70),Z1852,Z2794,Z4085⟩⟩,⟨⟨(R u43 Z484 43),(R u84 Z1406 84),(R u121 Z2100 121),Z3318⟩,⟨Z686,Z1544,Z2369,Z3615⟩,⟨Z935,(R (R Z1716 u2 2) u50 50),(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨(R u71 Z1153 71),Z1905,Z2820,Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R Z4133 u50 50) u114 114),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,(R u57 (R u26 Z1226 26) 57),(R u7 Z1968 7),(R u57 Z2927 57)⟩,⟨Z562,Z1460,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3382⟩,⟨Z751,Z1575,Z2435,Z3716⟩,⟨Z1004,Z1784,Z2704,Z4023⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4149 u50 50) u114 114),(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u26 Z1293 26) u58 58),Z2025,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨Z609,Z1491,(R (R (R Z2297 u46 46) u47 47) u61 61),Z3441⟩,⟨(R u1 Z802 1),(R Z1613 u64 64),(R Z2486 u128 128),Z3773⟩,⟨(R u6 Z1063 6),Z1833,Z2757,Z4071⟩⟩,⟨⟨⟨(R u26 Z431 26),Z4165,(R u26 Z431 26),(R u26 Z431 26)⟩,(R Z1374 u123 123),(R Z2063 u72 72),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R u6 Z650 6),(R Z1530 u90 90),Z2356,Z3572⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u65 Z1670 65),Z2595,Z3839⟩,⟨Z1105,(R Z1875 u5 5),(R Z2804 u114 114),Z4089⟩⟩,⟨⟨Z503,(R u84 Z1410 84),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3325⟩,⟨(R u7 Z697 7),Z1550,Z2376,Z3632⟩,⟨(R Z950 u67 67),(R Z1741 u66 66),Z2653,Z3876⟩,⟨Z1178,(R u6 Z1921 6),Z2829,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4137,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1234 57),(R u71 Z1988 71),(R u121 Z2943 121)⟩,⟨Z566,Z1468,Z2261,Z3388⟩,⟨Z766,Z1581,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3722⟩,⟨Z1034,(R (R Z1798 u67 67) u107 107),(R Z2722 u61 61),Z4027⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4153,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1336,(R Z2035 u8 8),Z3158⟩,⟨Z616,Z1497,Z2303,Z3469⟩,⟨(R u65 Z821 65),Z1634,(R u57 Z2502 57),Z3801⟩,⟨(R u6 Z1076 6),Z1839,Z2768,Z4075⟩⟩,⟨⟨(R u26 Z440 26),(R u26 Z1379 26),(R u57 Z2072 57),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨(R u70 Z668 70),Z1535,Z2360,Z3579⟩,⟨Z916,(R u65 Z1679 65),Z2610,Z3858⟩,⟨(R u7 Z1127 7),Z1884,Z2810,Z4094⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z1420,Z2156,Z3333⟩,⟨(R u71 Z717 71),Z1561,Z2381,Z3651⟩,⟨(R u84 Z985 84),(R (R Z1745 u66 66) u114 114),Z2679,Z3880⟩,⟨(R u84 Z1194 84),(R u70 Z1938 70),(R Z2880 u64 64),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z4141,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u121 Z1260 121),(R u71 Z1999 71),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z578,(R Z1478 u125 125),Z2265,Z3417⟩,⟨(R Z786 u72 72),Z1587,Z2470,Z3756⟩,⟨Z1041,(R Z1823 u44 44),(R (R Z2747 u119 119) u125 125),Z4031⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4157,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1349,Z2045,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨Z625,Z1510,Z2311,Z3491⟩,⟨(R u65 Z832 65),(R Z1638 u128 128),(R Z2511 u50 50),Z3823⟩,⟨(R u70 Z1091 70),Z1848,Z2783,Z4079⟩⟩,⟨⟨Z460,(R u26 Z1387 26),(R u57 (R u43 Z2080 43) 57),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z676 70),Z1539,Z2365,Z3606⟩,⟨(R u84 Z928 84),Z1687,(R Z2620 u59 59),Z3862⟩,⟨(R u71 Z1142 71),Z1892,Z2814,Z4098⟩⟩,⟨⟨Z528,Z1434,Z2165,Z3351⟩,⟨(R u71 Z726 71),Z1565,Z2416,Z3663⟩,⟨(R u84 Z994 84),(R u43 Z1754 43),(R u84 Z2683 84),Z3884⟩,⟨(R u84 Z1202 84),(R u70 Z1946 70),Z2898,(R (R Z4116 u50 50) u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
