import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 105563317338136) (lf 548883) (lf 548883)) (lf 62126769446957) (lf 14027448523) (lf 62129722712141)) (node (node (lf 18143619768341) (lf 131954818023496) (lf 18143619768341) (lf 18143619768341)) (lf 855787295844155546) (lf 136904298930389) (lf 132507057856721)) (node (lf 14966595743) (lf 35738356228129) (lf 8265136760400524181660) (lf 3178761)) (node (lf 89464347826474012186542088) (lf 12101424440460528091144) (lf 56631493189671) (lf 3490133))) (node (node (node (lf 1679517) (lf 123156577386536) (lf 1679517) (lf 1679517)) (lf 3691405347) (lf 62128917192781) (lf 1080994218401956012)) (node (node (lf 972865490711134356) (lf 128657491050586) (lf 972865490711134356) (lf 972865490711134356)) (lf 12685107357) (lf 12765570287955625000986) (lf 991336)) (node (lf 106113677910173) (lf 1597507) (lf 69825364451407) (lf 3277077)) (node (lf 10994736874783114616866) (lf 8560262138234951729288) (lf 1071983720075411622) (lf 3490145))) (node (node (node (lf 14161191059) (lf 128655075131446) (lf 14161191059) (lf 14161191059)) (lf 11437260579666835849238) (lf 1080987069898670280) (lf 132507192090855)) (node (node (lf 120407194820755) (lf 2080894) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956087) (lf 999919527894007962) (lf 1711436585126035516)) (node (lf 11476967587) (lf 46734412161093) (lf 1585320401457348688) (lf 3473719)) (node (lf 7315365933) (lf 129207314800843) (lf 136904835915945) (lf 3375473))) (node (node (node (lf 14295474325) (lf 109964048269376) (lf 14295474325) (lf 14295474325)) (lf 66524816023577) (lf 1531270608053633044) (lf 9372026984762366017742)) (node (lf 12684894365) (lf 105015911309487) (lf 123709890978005) (lf 17114579134)) (node (lf 56628540137507) (lf 5302181955) (lf 1013430876934635680) (lf 3342663)) (node (lf 11879702699) (lf 15906480331) (lf 13355938164705535475786) (lf 3391869)))) (node (node (node (node (lf 1597603) (lf 1245208) (lf 1597603) (lf 1597603)) (lf 132503030849705) (lf 13893198023) (lf 68727060930637)) (node (node (lf 10330428900450345598996) (lf 119860995244116) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 68723839311931) (lf 136903762026649) (lf 1085498367919587504)) (node (lf 12819095703) (lf 11806208975238779568160) (lf 1826911) (lf 3244301)) (node (lf 128104447402149) (lf 119311039013063) (lf 13208364209916567142438) (lf 3473751))) (node (node (node (lf 1433759) (lf 131952670539816) (lf 1433759) (lf 1433759)) (lf 12684927125) (lf 114912858317001) (lf 62129856929895)) (node (node (lf 1269787) (lf 1835104) (lf 1269787) (lf 1269787)) (lf 12953559213) (lf 122610379350171) (lf 8121024568)) (node (lf 106113677893785) (lf 6644392003) (lf 123710025195727) (lf 3522841)) (node (lf 102815948431523) (lf 58829979623499) (lf 62129454243881) (lf 3408231))) (node (node (node (lf 945840594210685075) (lf 139650191573046) (lf 945840594210685075) (lf 945840594210685075)) (lf 12752183446) (lf 745555) (lf 140203907735783)) (node (node (lf 981871590655615122) (lf 138553901154406) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216705567) (lf 53332555816989) (lf 16980476092)) (node (lf 15235113123) (lf 117111478853827) (lf 123710025212121) (lf 3277117)) (node (lf 15906218155) (lf 1679437) (lf 132506789159081) (lf 3482023))) (node (node (node (lf 3691192343) (lf 1572928) (lf 3691192343) (lf 3691192343)) (lf 34638710399003) (lf 121510330671253) (lf 9372026984762097385646)) (node (lf 14832607389) (lf 140200551866527) (lf 121510733455565) (lf 3187075)) (node (lf 127004935774371) (lf 113812943986883) (lf 6913024035) (lf 3457353)) (node (lf 11745452199) (lf 14832738501) (lf 131407546245291) (lf 3506557)))) (node (node (node (node (lf 145138219417609) (lf 136349643374616) (lf 145138219417609) (lf 145138219417609)) (lf 132504104607917) (lf 16040714439) (lf 132507057873101)) (node (node (lf 88520954929301) (lf 128657088397396) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311901) (lf 136903761928345) (lf 1085497268139327664)) (node (lf 53328528793625) (lf 106115691421857) (lf 6510338127) (lf 3162383)) (node (lf 128104447385737) (lf 128107132035269) (lf 131407277777063) (lf 3391835))) (node (node (node (lf 1204243) (lf 102266795671606) (lf 1204243) (lf 1204243)) (lf 12617810068) (lf 132505178595529) (lf 69826572574799)) (node (node (lf 10404224882845128286226) (lf 136354475212896) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139101174472861) (lf 122610245066955) (lf 16712007896)) (node (lf 1008894837821505688) (lf 13624729795) (lf 140202833862815) (lf 3277089)) (node (lf 129204361715875) (lf 12175328513094859710530) (lf 66528037642313) (lf 3539303))) (node (node (node (lf 1243008891927830546) (lf 123157785346106) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 35737953558569) (lf 14295916739) (lf 140203907735727)) (node (node (lf 4093878293) (lf 138554169589866) (lf 4093878293) (lf 4093878293)) (lf 106115691405487) (lf 68725718605853) (lf 210015244632158)) (node (lf 11342749859) (lf 116561655931074) (lf 123709890961617) (lf 3408193)) (node (lf 12684992677) (lf 6241787981) (lf 1080992019110232232) (lf 3473779))) (node (node (node (lf 87421443301523) (lf 136352327729216) (lf 87421443301523) (lf 87421443301523)) (lf 11584834534455804051498) (lf 990909030104334484) (lf 13577312605488510992464)) (node (lf 4228128799) (lf 9371810785588751548590) (lf 139103053766813) (lf 3326211)) (node (lf 100617059360931) (lf 113263121064130) (lf 15504007363) (lf 3342667)) (node (lf 16040452263) (lf 1695823) (lf 129207851638955) (lf 3408255)))) (node (node (node (node (lf 13423018121) (lf 102265856147496) (lf 13423018121) (lf 13423018121)) (lf 1080969475564880044) (lf 53331750412361) (lf 139104396091597)) (node (node (lf 88520954912905) (lf 139652204838996) (lf 88520954912905) (lf 88520954912905)) (lf 106115557187757) (lf 1117012018828214424) (lf 203416228479026)) (node (lf 53330676293661) (lf 106115624304800) (lf 69825498701855) (lf 3293455)) (node (lf 1044931881915957384) (lf 128106595131529) (lf 1071984270166999238) (lf 3375457))) (node (node (node (lf 1812127763) (lf 119858981978166) (lf 1812127763) (lf 1812127763)) (lf 30239992635415) (lf 132506252353741) (lf 69826438324271)) (node (node (lf 102814874558611) (lf 1917034) (lf 102814874558611) (lf 102814874558611)) (lf 1564735) (lf 999920078253867210) (lf 68726792364093)) (node (lf 1335331) (lf 15235375299) (lf 1008928926708908190) (lf 3162411)) (node (lf 1053937981860438178) (lf 129206375243971) (lf 136905372803303) (lf 3309933))) (node (node (node (lf 117108525670547) (lf 131953878499386) (lf 117108525670547) (lf 117108525670547)) (lf 66524279136297) (lf 981901281160872082) (lf 140203773485263)) (node (node (lf 10537361557) (lf 139654083887216) (lf 10537361557) (lf 10537361557)) (lf 106115691372703) (lf 68725987057741) (lf 1720444884026638398)) (node (lf 1368103) (lf 4899528771) (lf 8302034753247350751392) (lf 3178821)) (node (lf 1433647) (lf 7315628109) (lf 61030211084363) (lf 3449251))) (node (node (node (lf 86871620378770) (lf 123158724870216) (lf 86871620378770) (lf 86871620378770)) (lf 103916399583387) (lf 188021991850006) (lf 13577312604388730732592)) (node (lf 6375596055) (lf 9371806279240076607646) (lf 139103322218701) (lf 3482023)) (node (lf 819750800968704162) (lf 1646665) (lf 1053968771877191842) (lf 3375445)) (node (lf 35737416622121) (lf 6375989323) (lf 1062978719843958954) (lf 3539327))))) (node (node (node (node (node (lf 141841429446674) (lf 109961363914776) (lf 141841429446674) (lf 141841429446674)) (lf 62126769446953) (lf 14027448519) (lf 62129722712109)) (node (node (lf 13745439023113) (lf 136352864600136) (lf 13745439023113) (lf 13745439023113)) (lf 103366643761306) (lf 123709622493337) (lf 132507057856689)) (node (lf 10671579287) (lf 35738356162593) (lf 9298167940976811278492) (lf 3227913)) (node (lf 89464347826477860678582280) (lf 12101532530700077023240) (lf 13208364209916567371846) (lf 3359063))) (node (node (node (lf 1679533) (lf 1376296) (lf 1679533) (lf 1679533)) (lf 3691405331) (lf 62128917192777) (lf 1135037413930401964)) (node (node (lf 972861642219094152) (lf 136354072559706) (lf 972861642219094152) (lf 972861642219094152)) (lf 16980091067) (lf 12765561280206010400794) (lf 8121024568)) (node (lf 106113677910169) (lf 4765294659) (lf 69825364451359) (lf 3277079)) (node (lf 96218878664867) (lf 8560262142083443769480) (lf 1908841) (lf 3514795))) (node (node (node (lf 10403111059) (lf 131953610063926) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 1728595) (lf 140203907735787)) (node (node (lf 120409073901723) (lf 128658296356966) (lf 120409073901723) (lf 120409073901723)) (lf 69823350956063) (lf 1810525) (lf 1711436585126035516)) (node (lf 15235063971) (lf 1459208065542299714) (lf 1585320401457348640) (lf 3506487)) (node (lf 11879686315) (lf 129207314768067) (lf 128108608430249) (lf 3408241))) (node (node (node (lf 954848893111279762) (lf 116561118134336) (lf 954848893111279762) (lf 954848893111279762)) (lf 66524279021593) (lf 121510599237829) (lf 9372026984762366017710)) (node (lf 14832378013) (lf 105015911309471) (lf 123709890977997) (lf 140203706269886)) (node (lf 56628540203047) (lf 6912794691) (lf 1859683) (lf 3375433)) (node (lf 11879702695) (lf 14027432133) (lf 13355938164705535475754) (lf 3416479)))) (node (node (node (node (lf 13020446866) (lf 126454038577176) (lf 13020446866) (lf 13020446866)) (lf 132504104607919) (lf 14966972619) (lf 68727060930605)) (node (node (lf 10330428896601853558792) (lf 123159530176596) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723570860077) (lf 136904298930377) (lf 8892402629997261095088)) (node (lf 14966579351) (lf 11806208975238511067168) (lf 6510338139) (lf 3260685)) (node (lf 97318121824393) (lf 114912455614601) (lf 13208364209366475784230) (lf 3490135))) (node (node (node (lf 1695903) (lf 136350717116456) (lf 1695903) (lf 1695903)) (lf 1540260) (lf 123709085573325) (lf 69826572574827)) (node (node (lf 50031738724379) (lf 126458870415456) (lf 50031738724379) (lf 50031738724379)) (lf 12953559197) (lf 121510733439179) (lf 16712007896)) (node (lf 123708011454621) (lf 13356277955) (lf 140202833862875) (lf 3162395)) (node (lf 129204227498147) (lf 58829979639883) (lf 66527500755017) (lf 3424615))) (node (node (node (lf 1220629) (lf 105565599039546) (lf 1220629) (lf 1220629)) (lf 12282282134) (lf 680003) (lf 132507192058063)) (node (node (lf 1946378261) (lf 139653412798566) (lf 1946378261) (lf 1946378261)) (lf 69823216672799) (lf 68725718605909) (lf 16980345020)) (node (lf 1017906985415508131) (lf 117111747289283) (lf 123710025179345) (lf 3277119)) (node (lf 11879686309) (lf 5167996997) (lf 136904835670185) (lf 3359091))) (node (node (node (lf 3691175955) (lf 126456722931776) (lf 3691175955) (lf 3691175955)) (lf 33539064487979) (lf 990910679573217476) (lf 9372022478413690945710)) (node (lf 8117414157133615939732) (lf 140200551833775) (lf 139103053766869) (lf 3195139)) (node (lf 100617059377319) (lf 127007083520195) (lf 7181459523) (lf 3162443)) (node (lf 12819226795) (lf 15906480325) (lf 130307900334251) (lf 3539325)))) (node (node (node (node (lf 145140366901257) (lf 138548666662936) (lf 145140366901257) (lf 145140366901257)) (lf 132504104607913) (lf 16040845519) (lf 132507057873069)) (node (node (lf 119307280507029) (lf 131955623329876) (lf 119307280507029) (lf 119307280507029)) (lf 11658630518499585654812) (lf 1117015867454554312) (lf 811091)) (node (lf 53330676293663) (lf 106115557105825) (lf 8523620447) (lf 3211535)) (node (lf 792726454291169416) (lf 114912455598217) (lf 131407143526567) (lf 3440987))) (node (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (lf 12617810068) (lf 132506252353743) (lf 69826438324327)) (node (node (lf 10404368998033204142098) (lf 138553498501216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16980091053) (lf 122610245066907) (lf 16712007896)) (node (lf 1008911880453079196) (lf 14161600707) (lf 140202699612367) (lf 3375401)) (node (lf 129205167055019) (lf 120410416455883) (lf 66528037642281) (lf 3391851))) (node (node (node (lf 10268876947) (lf 1523770) (lf 10268876947) (lf 10268876947)) (lf 35737953558553) (lf 14295916691) (lf 140203773485287)) (node (node (lf 6241361941) (lf 139653681234026) (lf 6241361941) (lf 6241361941)) (lf 106115691405471) (lf 53332555767885) (lf 210015244632126)) (node (lf 11611185315) (lf 116561924366530) (lf 123709890961569) (lf 3440961)) (node (lf 15906218149) (lf 7315529805) (lf 1117020816129196200) (lf 3506547))) (node (node (node (lf 100615582834835) (lf 138551351017536) (lf 100615582834835) (lf 100615582834835)) (lf 11584834534455804051482) (lf 990910679573102740) (lf 13577312605488510992432)) (node (lf 2080595991) (lf 9371810785588751548574) (lf 123709890928845) (lf 3350935)) (node (lf 127005338427555) (lf 126457260597442) (lf 15504007331) (lf 3178833)) (node (lf 16040583343) (lf 5436465227) (lf 1071986469458690250) (lf 3441023)))) (node (node (node (node (lf 13423149193) (lf 105564391079976) (lf 13423149193) (lf 13423149193)) (lf 1080969475564880040) (lf 62128917192783) (lf 139104396091565)) (node (node (lf 119307817394325) (lf 123159932829786) (lf 119307817394325) (lf 119307817394325)) (lf 106115557187741) (lf 1117015867454455960) (lf 1859795)) (node (lf 53330676293657) (lf 869299194305052832) (lf 6376087631) (lf 3326223)) (node (lf 1044931881915941000) (lf 8560262142083443769540) (lf 1071984270166999206) (lf 3408225))) (node (node (node (lf 3422740499) (lf 123157516910646) (lf 3422740499) (lf 3422740499)) (lf 11437260579666835947558) (lf 132506252353737) (lf 69826438291535)) (node (node (lf 120407060603027) (lf 1966192) (lf 120407060603027) (lf 120407060603027)) (lf 35738356244535) (lf 999920078253867162) (lf 208915598770268)) (node (lf 3422871587) (lf 8338874188302428700867) (lf 1144037465621479582) (lf 3359031)) (node (lf 1053944579064422562) (lf 129207314784459) (lf 132506789404873) (lf 3342701))) (node (node (node (lf 14295408787) (lf 136351925076026) (lf 14295408787) (lf 14295408787)) (lf 66524279136281) (lf 1744981) (lf 140203773485231)) (node (node (lf 12684861595) (lf 138555109113976) (lf 12684861595) (lf 12684861595)) (lf 140200686117047) (lf 68725987057693) (lf 140203773386943)) (node (lf 56627600613411) (lf 5302198343) (lf 1013431976714764448) (lf 3195205)) (node (lf 3154468903) (lf 14027432139) (lf 59930565173323) (lf 3187075))) (node (node (node (lf 100066162573463) (lf 1638472) (lf 100066162573463) (lf 100066162573463)) (lf 105015911211163) (lf 188022797156374) (lf 132507192107241)) (node (lf 10805829787) (lf 1581121) (lf 139103322218653) (lf 3514795)) (node (lf 1035923583082487970) (lf 44535120453701) (lf 1892455) (lf 3391829)) (node (lf 62126769446959) (lf 7449731147) (lf 1071985919098699946) (lf 92369177608216))))) (node (node (node (node (node (lf 1335443) (lf 116558433779736) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 14966989007) (lf 68726792478797)) (node (node (lf 31337759301653) (lf 138551887888456) (lf 31337759301653) (lf 31337759301653)) (lf 104466155389082) (lf 136903762026697) (lf 132506789224625)) (node (lf 12819095707) (lf 35738222010401) (lf 9298154428528259072156) (lf 3178765)) (node (lf 97318121824421) (lf 119310502125765) (lf 13208364209916567371814) (lf 3408215))) (node (node (node (lf 13691617436) (lf 126455112319016) (lf 13691617436) (lf 13691617436)) (lf 3959840803) (lf 12396644407632502292552) (lf 1135039063399170220)) (node (node (lf 972865490711134344) (lf 138553095848026) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100906021037) (lf 12765570287405265141786) (lf 991288)) (node (lf 123705863954585) (lf 5033730115) (lf 8523604047) (lf 3375385)) (node (lf 102816082665643) (lf 8560262142083443753096) (lf 66528037642343) (lf 3539297))) (node (node (node (lf 14161207443) (lf 136351656640566) (lf 14161207443) (lf 14161207443)) (lf 105015642742935) (lf 696403) (lf 132507192090831)) (node (node (lf 120409073868947) (lf 131956831289446) (lf 120409073868947) (lf 120409073868947)) (lf 69823216705591) (lf 53332555817045) (lf 139104127525053)) (node (lf 11476983971) (lf 1459212463857246274) (lf 1585320401457250336) (lf 3522871)) (node (lf 11611234469) (lf 981897982156300482) (lf 136905372803273) (lf 3441009))) (node (node (node (lf 1237015) (lf 119859653066816) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 121510599237781) (lf 8855513644349823500462)) (node (lf 12684861589) (lf 140200551866551) (lf 139103322218715) (lf 140203706269886)) (node (lf 96218610196643) (lf 6912860231) (lf 7181492323) (lf 3408201)) (node (lf 12819243183) (lf 14832771277) (lf 13355938164155175485482) (lf 3441021)))) (node (node (node (node (lf 1122313) (lf 128653061865496) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 16040714443) (lf 13429734148749316948012)) (node (node (lf 10330428900450345598984) (lf 1736788) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723570860061) (lf 123709622395033) (lf 1085498367919390896)) (node (lf 14966841503) (lf 11806208974138999439392) (lf 69825498701915) (lf 3293453)) (node (lf 128104984289447) (lf 128107668906183) (lf 131407277777123) (lf 3539287))) (node (node (node (lf 1695919) (lf 138549740404776) (lf 1695919) (lf 1695919)) (lf 1540244) (lf 132505178595533) (lf 62129856929839)) (node (node (lf 50031738740763) (lf 128657893703776) (lf 50031738740763) (lf 50031738740763)) (lf 16980123837) (lf 121510733439131) (lf 2040040)) (node (lf 123708011454617) (lf 13624713411) (lf 123710025195679) (lf 3195163)) (node (lf 129205167038635) (lf 58829979607107) (lf 66527500754985) (lf 3457383))) (node (node (node (lf 46730922074131) (lf 109963645616186) (lf 46730922074131) (lf 46730922074131)) (lf 104465886920854) (lf 679955) (lf 132507192058031)) (node (node (lf 4093878299) (lf 131957099724906) (lf 4093878299) (lf 4093878299)) (lf 96111964126363120197550110) (lf 51133398294557) (lf 139104060407996)) (node (lf 1351717) (lf 117111747322053) (lf 123710025179297) (lf 3350935)) (node (lf 12685025453) (lf 7315497035) (lf 1117024664621465800) (lf 3391859))) (node (node (node (lf 3691241495) (lf 128655746220096) (lf 3691241495) (lf 3691241495)) (lf 33539064487963) (lf 990910679573217428) (lf 1974385)) (node (lf 1302559) (lf 140200551833759) (lf 121510733455517) (lf 3219847)) (node (lf 127005338443943) (lf 127007486189767) (lf 7181459491) (lf 3195211)) (node (lf 16040452267) (lf 15906611405) (lf 130307900137643) (lf 3359103)))) (node (node (node (node (lf 110512261243017) (lf 139648178307096) (lf 110512261243017) (lf 110512261243017)) (lf 864788446912544936) (lf 8781650092566125297862) (lf 139104127639757)) (node (node (lf 119307817394327) (lf 136353669906516) (lf 119307817394327) (lf 119307817394327)) (lf 11658900734477227884572) (lf 1008925627771322520) (lf 811059)) (node (lf 35736342732825) (lf 869299194305052832) (lf 6510338079) (lf 3244303)) (node (lf 1044931881915957412) (lf 128107668906181) (lf 127008828350631) (lf 3490139))) (node (node (node (lf 1812111379) (lf 109963377180726) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 123709085556937) (lf 61030076833839)) (node (node (lf 102815008792731) (lf 139653010145376) (lf 102815008792731) (lf 102815008792731)) (lf 16980091037) (lf 122610245001371) (lf 16712007896)) (node (lf 1008911880453079192) (lf 15235342531) (lf 140202699612319) (lf 3408169)) (node (lf 129205167022243) (lf 129206509478091) (lf 62129453998121) (lf 3457387))) (node (node (node (lf 117108257235091) (lf 126456320278586) (lf 117108257235091) (lf 117108257235091)) (lf 66524816023607) (lf 14698569923) (lf 131407411994831)) (node (node (lf 6241624093) (lf 136355548954736) (lf 6241624093) (lf 6241624093)) (lf 140200686117051) (lf 68725987057749) (lf 210015244501054)) (node (lf 11611218085) (lf 116561924391109) (lf 123709622460577) (lf 3522881)) (node (lf 15906349229) (lf 6241755205) (lf 1117024664621220008) (lf 3539315))) (node (node (node (lf 100615985504407) (lf 139650862661696) (lf 100615985504407) (lf 100615985504407)) (lf 105016045559979) (lf 188022797254726) (lf 13577312605488510795824)) (node (lf 4228112411) (lf 9371810785588751483038) (lf 139103322218709) (lf 3416479)) (node (lf 127005875298467) (lf 126457663258823) (lf 15772442819) (lf 3211601)) (node (lf 8781505959783715651750) (lf 6376005711) (lf 1071986469458690218) (lf 3473791)))) (node (node (node (node (lf 147339658756124) (lf 109962437656616) (lf 147339658756124) (lf 147339658756124)) (lf 1080969475564863656) (lf 53331750395977) (lf 1135039063399416012)) (node (node (lf 720660063086346376) (lf 1785946) (lf 720660063086346376) (lf 720660063086346376)) (lf 139101174472891) (lf 1794139) (lf 1851602)) (node (lf 10625612834976808796184) (lf 106115624206496) (lf 8523604059) (lf 3178773)) (node (lf 1400875) (lf 7969930299079227113608) (lf 1044962122311188646) (lf 3440993))) (node (node (node (lf 10134659219) (lf 1490998) (lf 10134659219) (lf 10134659219)) (lf 11437260579666835947542) (lf 1008921229322191048) (lf 69826438291503)) (node (node (lf 120409073885339) (lf 2031736) (lf 120409073885339) (lf 120409073885339)) (lf 69823350956091) (lf 999920078253801626) (lf 208915598770236)) (node (lf 6644129827) (lf 1613893) (lf 1144037465621381278) (lf 3408183)) (node (lf 1417261) (lf 120410416439491) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 10537345173) (lf 138550948364346) (lf 10537345173) (lf 10537345173)) (lf 35737953443865) (lf 1531274456545771588) (lf 140203773452495)) (node (node (lf 14832345243) (lf 139654620758136) (lf 14832345243) (lf 14832345243)) (lf 140200686117039) (lf 68725718556749) (lf 17114710238)) (node (lf 56628003282983) (lf 56630151028807) (lf 1013431976714698912) (lf 3227973)) (node (lf 7449468967) (lf 13758980293) (lf 59930565173291) (lf 3219847))) (node (node (node (lf 100066162565266) (lf 126457259802696) (lf 100066162565266) (lf 100066162565266)) (lf 104466222637226) (lf 1540282755110715414) (lf 132507192107217)) (node (lf 10805829783) (lf 35738356260921) (lf 139103053717709) (lf 3547567)) (node (lf 1035927981531652258) (lf 57729796874311) (lf 57731273482311) (lf 3424597)) (node (lf 35737416605737) (lf 7449731143) (lf 1941613) (lf 100065759117336))))) (node (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 106114751783081) (lf 16040730831) (lf 68726792478765)) (node (node (lf 31338296188951) (lf 139651399532616) (lf 31338296188951) (lf 31338296188951)) (lf 1548349) (lf 119311307448473) (lf 1085498367919587536)) (node (lf 14966579355) (lf 11806208975238779568176) (lf 9298167940976408625308) (lf 3195149)) (node (lf 92919941079177) (lf 128106595147973) (lf 13208337187768711561254) (lf 3424599))) (node (node (node (lf 148439304618014) (lf 128654135607336) (lf 148439304618014) (lf 148439304618014)) (lf 3959840787) (lf 12396716465226540220488) (lf 1957999)) (node (node (lf 972865490711117960) (lf 139652607492186) (lf 972865490711117960) (lf 972865490711117960)) (lf 139100906021021) (lf 122610379350219) (lf 8121024568)) (node (lf 123708011454623) (lf 5033746499) (lf 8523603999) (lf 3408153)) (node (lf 129204361732267) (lf 1663051) (lf 62129454243913) (lf 3359079))) (node (node (node (lf 14161240211) (lf 138550679928886) (lf 14161240211) (lf 14161240211)) (lf 12752183462) (lf 6107603027) (lf 132507192090799)) (node (node (lf 837756402579759250) (lf 136354877866086) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216705583) (lf 68725987057755) (lf 16980476124)) (node (lf 15235080355) (lf 112713432342723) (lf 1585320401323032608) (lf 3391803)) (node (lf 12684992683) (lf 1053955576194228418) (lf 136905372803241) (lf 3457393))) (node (node (node (lf 2080579607) (lf 123158187999296) (lf 2080579607) (lf 2080579607)) (lf 34638710399019) (lf 119311307415701) (lf 9372026984762365821102)) (node (lf 14832345237) (lf 140200551866543) (lf 123709890977949) (lf 3162371)) (node (lf 100616656707747) (lf 12027736546106405347394) (lf 6913024067) (lf 3424585)) (node (lf 16040468655) (lf 15906513101) (lf 131407546245323) (lf 3473789)))) (node (node (node (node (lf 40134926082057) (lf 131951596797976) (lf 40134926082057) (lf 40134926082057)) (lf 132503030833321) (lf 14966972615) (lf 139104396091627)) (node (node (lf 10330428900450345582600) (lf 126458065109076) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723839311917) (lf 136904298930329) (lf 1085498367650955440)) (node (lf 1318945) (lf 106115691421873) (lf 53332690034719) (lf 3326221)) (node (lf 128104984289445) (lf 119311039013061) (lf 128108608643239) (lf 3359067))) (node (node (node (lf 13825851550) (lf 139649252048936) (lf 13825851550) (lf 13825851550)) (lf 1343636) (lf 123709085573321) (lf 69826572574823)) (node (node (lf 50031738707987) (lf 131956428636256) (lf 50031738707987) (lf 50031738707987)) (lf 139101174472877) (lf 121510733373595) (lf 2040024)) (node (lf 864779649745649816) (lf 15235326147) (lf 140202833862863) (lf 3277083)) (node (lf 102816082649251) (lf 12175256455500821782594) (lf 57731273269289) (lf 3506535))) (node (node (node (lf 46731190542357) (lf 116560715481146) (lf 46731190542357) (lf 46731190542357)) (lf 104465886920854) (lf 14698586323) (lf 140203907735759)) (node (node (lf 4093911069) (lf 136355146301546) (lf 4093911069) (lf 4093911069)) (lf 106115691405495) (lf 68725718605901) (lf 2089087)) (node (lf 95119098552483) (lf 112163609419970) (lf 123710025113761) (lf 3375425)) (node (lf 15906250925) (lf 5436448837) (lf 1117024664621465768) (lf 3424627))) (node (node (node (lf 10256632915856673923090) (lf 131954281152576) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 34638576115739) (lf 972894631594852500) (lf 62129856946225)) (node (lf 2214846487) (lf 7084410014100092207262) (lf 139103053766861) (lf 3227907)) (node (lf 127005875314855) (lf 127007486173379) (lf 15772475619) (lf 3260747)) (node (lf 12819226791) (lf 8707854109071898132676) (lf 131407411962027) (lf 3383707)))) (node (node (node (node (lf 11275534473) (lf 100066832859176) (lf 11275534473) (lf 11275534473)) (lf 1080961229026328744) (lf 1712209) (lf 139104127639725)) (node (node (lf 119307280507017) (lf 138552693194836) (lf 119307280507017) (lf 119307280507017)) (lf 12953559227) (lf 1117015867454554264) (lf 679987)) (node (lf 53328528777241) (lf 106115624304816) (lf 69825498701903) (lf 3260687)) (node (lf 1044928033423917192) (lf 119310502109321) (lf 131407143297191) (lf 3318163))) (node (node (node (lf 3422724115) (lf 116560447045686) (lf 3422724115) (lf 3422724115)) (lf 31339772698647) (lf 132505178579145) (lf 69826438324303)) (node (node (lf 120407194837147) (lf 1884262) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401632412) (lf 120410684874907) (lf 2072701)) (node (lf 1008911880453062808) (lf 14161633475) (lf 1144037465621479630) (lf 3457321)) (node (lf 837765199746654370) (lf 120410282221763) (lf 66527500509225) (lf 3195245))) (node (node (node (lf 10537312403) (lf 128655343566906) (lf 10537312403) (lf 10537312403)) (lf 31339772715033) (lf 14698569875) (lf 131407411994799)) (node (node (lf 10805813403) (lf 138554572243056) (lf 10805813403) (lf 10805813403)) (lf 106115691372719) (lf 53332555767837) (lf 1720444884026638398)) (node (lf 94569275629730) (lf 1630279) (lf 1013431976714764496) (lf 3547567)) (node (lf 8707709976289488486564) (lf 7315497029) (lf 1925227) (lf 3252619))) (node (node (node (lf 100615985488019) (lf 116561655005256) (lf 100615985488019) (lf 100615985488019)) (lf 105016045559963) (lf 188022797254678) (lf 13577312605488242360368)) (node (lf 4228112407) (lf 9371810785588483047582) (lf 123709890928797) (lf 3449251)) (node (lf 127005875364007) (lf 126457663250626) (lf 15772442787) (lf 3342673)) (node (lf 1450033) (lf 7449747535) (lf 1071986469458493610) (lf 3506559)))) (node (node (node (node (lf 1417373) (lf 116559507521576) (lf 1417373) (lf 1417373)) (lf 3959873587) (lf 62127843418185) (lf 1135039063399415980)) (node (node (lf 7969714099905612644488) (lf 126458467762266) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107373) (lf 12765570287955625001034) (lf 2039929)) (node (lf 88521357631641) (lf 106115489988768) (lf 6376087583) (lf 3227925)) (node (lf 58827026554915) (lf 8560226109437932765320) (lf 1071984270166769830) (lf 3473761))) (node (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (lf 11437233557518980268054) (lf 1080987069898670284) (lf 110620845065368920025317422)) (node (node (lf 102815008776339) (lf 2064508) (lf 102815008776339) (lf 102815008776339)) (lf 35738356211743) (lf 990912328639266970) (lf 208915598639164)) (node (lf 11208532131) (lf 46734143692867) (lf 1843297) (lf 3424567)) (node (lf 7315234859) (lf 129206509461699) (lf 136904835915977) (lf 3309935))) (node (node (node (lf 14295441557) (lf 139650460008506) (lf 14295441557) (lf 14295441557)) (lf 66524816023593) (lf 1531274456545771540) (lf 140203773452463)) (node (node (lf 10805813397) (lf 139654889193596) (lf 10805813397) (lf 10805813397)) (lf 140200686117023) (lf 68725718556701) (lf 17114710206)) (node (lf 56628540153895) (lf 6912811079) (lf 1013431976446263456) (lf 3342661)) (node (lf 7449600047) (lf 14832738507) (lf 61030076801099) (lf 3375485))) (node (node (node (lf 1253401) (lf 128656283091016) (lf 1253401) (lf 1253401)) (lf 104466222637210) (lf 123709622493385) (lf 132507192074449)) (node (lf 12819112095) (lf 35738356260897) (lf 139103053717661) (lf 3383707)) (node (lf 1384489) (lf 57729796874309) (lf 61029942616135) (lf 3473749)) (node (lf 62125695672361) (lf 7449862223) (lf 68727060930667) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ea470c0d90049 0x238e45e88b70b4a 0x239644785a51125 0x20cc473c25f102d) (w 0x23ae2d286a091d3 0x8ba476c05f08dd 0x23c600588ef82a2 0x1a942d2825510dd)) (q (w 0xcb42f948f38d42 0x1bdc3f248f5865e 0x23de38980268def 0x9c37587dd0e25) (w 0x5840b188f98006 0x23f61de833a91f7 0xb1436948ff86d2 0x240e14b827e9203))) (q (q (w 0x24161e085330971 0x241e30b86150049 0x1dca484c7a70b05 0x1cea485c76b0fb6) (w 0x1f6c382490d8fde 0x243e001801d0dce 0x24462ba83c30bf1 0x1612373c6e70005)) (q (w 0x1bb438349138c52 0x1c1e38986ed803a 0x196c389c659005d 0x245e1dd8024922b) (w 0x9248cc0bd120d 0x17d42fd81d507c2 0xa9c15280249237 0x247e1538906923b)))) (q (q (q (w 0x2a490c4ef0049 0x12fc491c45708aa 0x249e37f8778924b 0x24a637a877b08bd) (w 0xba495c56f0d39 0x24be29a892d8a66 0x21e2493c9270f05 0x24c61af88070922)) (q (w 0x8f2499c15f0475 0x31425d493580d2 0x24e6025845e926f 0x1d043d6c7c90f59) (w 0x1b403588fa9277 0x24f632786dc91f7 0xba449fc2e7005d 0x250e0d282809283))) (q (q (w 0x1b1a4a2c0c3005d 0x1fbc399494787c2 0x18a445547338f4e 0xf840e480249293) (w 0xf0c0da800a9297 0x253e0f9802e929b 0xba4a8c6410bf5 0x17042ce49538c96)) (q (w 0x6d42fd495582d2 0x253e208894e92af 0xd0c3b587db0eb1 0x1d6619283cb075e) (w 0x924a3c3df128d 0x16c23649598552 0x257624786ae92b7 0x1b224afc7ef0f4d))))) (q (q (q (q (w 0xd9423a4961855a 0x1fca4b1c4490a36 0x1b644b2c7870fb2 0x11d41ff858292cf) (w 0x131c35f496986ca 0x25b63f787ec92d7 0x1e024b7c7e30ef5 0xabc01246fb8df6)) (q (w 0x113c27084ba8f03 0x25ce109831e92e3 0x1ea24bac50d0da9 0xb5448149778dea) (w 0x1bd43f086be92f3 0x1f863f187e08deb 0x1ab24bdc6490dbd 0xd2c235497d8b82))) (q (q (w 0x26061e084c092ff 0x1afa37cc6f90e6d 0x84c18e47378512 0x1bfc3f686d49307) (w 0x1cb63ee872c930b 0x1caa4c3c5cb0d61 0x1fbc3a7472b8fb6 0x18cc2c549898e76)) (q (w 0x26362e286aa9317 0x1b424c7c61b0049 0x16e435543f787ee 0x264e0f7802e9323) (w 0x1b724cac96d0f31 0x104434749978cba 0x266e28986d49333 0x166a4cec2e504fd)))) (q (q (q (w 0xb3c124499f82de 0x1bde37b877c9343 0x263a4d1c2db0491 0x18ec368498f8c32) (w 0x269615686ca8c77 0x1e6a4d3c0c50509 0x9223bdc77b0fc6 0x1fbc3b149a98572)) (q (w 0x108c2a247638f4e 0x9c379871a9357 0x1c6e10983148de7 0x924d6c2970455) (w 0xfd41fb49af8c32 0xfde1af858287eb 0x26be15a82b3135d 0x1d2a4d8c42b07dd))) (q (q (w 0x9c16687170f7a 0x1d2e3f78782859b 0x602493c92708e9 0x1e1a399c5870e66) (w 0x259423a47878fb2 0xd7c289899b1367 0x26de16086d4936b 0x1f9435d49b98a26)) (q (w 0x26f632186dc9377 0x1aec4dfc96d0fbd 0x270e0ac824a9383 0x266a4e2c2c10da5) (w 0xd5c2d049c7858a 0x1da63e487689393 0xc5a4e5c2550d49 0x16ec2cd49cd8426)))))) (q (q (q (q (q (w 0x254e3268952939f 0x16624e8c65d005d 0xab411649d386da 0x275e09680a493ab) (w 0x1a3a4ecc2db0dc1 0x24824edc64f0862 0x1b24157892189e2 0xac436549dd8d8e)) (q (w 0x1864490802513bf 0x1a3a4f0c9dd0c36 0x16d441149e38c9a 0xd4a4f2c8bb10f6) (w 0x5cc2cd49e787d2 0xac43c0464d8c9a 0x27a60b781988f03 0x1f7c37f87ed1201))) (q (q (w 0x13fc4c749eb8d7e 0x12ea4f6c6cb0d92 0x4fc11749ef889e 0xcb41ee835293e3) (w 0x1dae3ed876a93e7 0xea61d683a9121d 0x18fc38c87970f7d 0x1bec22f463f804e)) (q (w 0xd7c23a47198fd2 0x1b9e37486e68f7f 0xc2a374c7050039 0xeba15fc113057e) (w 0xebe2f285e3079a 0x19c43e087ef1211 0x11e2382c35f0846 0x1c1c013490980d2)))) (q (q (q (w 0x1bae3ee86ea8e0f 0x1c924fac21f0d31 0x1ab239dc73b0fde 0xaec11e49f78b72) (w 0x112c37349f980d2 0x27f6319858493f7 0x19e24ffc35f0b0d 0x108c3384a018846)) (q (w 0x281610f823c9407 0x135422f86f70d81 0x144c3684a07888a 0x282e31985829413) (w 0x130237ec6fd0ea9 0x46c4d54755878e 0x283627286ca9357 0x117a507c1750b41))) (q (q (w 0x189c36e4a11888a 0x285622b80c69427 0x1a7250bc62b0da1 0x111422e4a198286) (w 0x2876313868a9437 0x11da50fc2030ce5 0x16dc3534a2180d2 0x289608d85429447)) (q (w 0x1e0c37f87990a85 0x1a408d84770dff 0x289e10181828f07 0x1afa493c9271421) (w 0x9843524a29850e 0xcd4197839e9457 0x1e143f187cc945b 0x140038578945f))))) (q (q (q (q (w 0x1e2c3d187429463 0x28d62b785f29467 0x28de3fb86fb08b9 0x1fcc3d5c7d90f55) (w 0x1cfe3ec873e9473 0x26dc11d8a3b8fe6 0x25dc3e64a3d8582 0x25de0af86990b0a)) (q (w 0x161251fc4230a81 0x17bc1424a4182be 0x2916518869c9487 0x1b7a523c05b0461) (w 0x15942c14a498c4e 0x1f843cd4a4b8c52 0x293e2a186bf149b 0x1aec528c9bf0da1))) (q (q (w 0x29564df86be94a7 0x1fb43e0c7ef0f81 0x1f7a52bc6710fdb 0x18bc3684a5992be) (w 0x29763a5879894b7 0x1d5600380c50ea9 0x1e8252fc5ff0d75 0x26542a147a18f46)) (q (w 0x29861be8540932b 0x9a531c5b10d41 0x23ec11d47158e2a 0x2422c4a65847a) (w 0x28cc11e4459800a 0x94c51082c114cf 0x26cc3684a6980d2 0x29b6317835f14d7)))) (q (q (q (w 0x1f1a537c2bd0da5 0x11243df4a718f92 0x29d631386d294e7 0x1b4253bc1690b35) (w 0xa8c1774a799472 0x29f63d6878894f7 0xd7c53fc4750b06 0x2a0e32486dc9503)) (q (w 0x160a542c5f10509 0x1d5c3a24a878f5a 0x2a2602d822c8e8b 0x13023b3c7d90ecd) (w 0x2a1c3fa4a8b8be2 0x2a3632986dc950f 0x11723bec7d90ef9 0x1b0237bc6bb0dee))) (q (q (w 0x80c33c4a8f850e 0x29c01e807c9523 0x1ef43914a93814a 0x1be013806f0e2e) (w 0x1c5e34c8a2f08e9 0xf1a391c0e5131d 0x1f6c3884a95865a 0x27d45178a208e23)) (q (w 0x28be06d84be93eb 0x12ec25e8337078d 0x2a6616e802e952f 0x1b8254dc2eb005d) (w 0xb7c0174a9d85da 0x1a3a550c6e1153f 0x1b7a551c2090ca2 0x2a9e3288aa585ce))))))) (q (q (q (q (q (q (w 0x1a62554c9930b3d 0x171c35647cd8f9a 0x87c15d823a9557 0xab453d4aad84a2) (w 0x2abe1f3843c94f7 0xb64558c0750491 0x2ad607280629567 0x19c255bc22f0456)) (q (w 0x108c31485a70bfe 0x2aee08682f49573 0x2af627c84fb0049 0x2afe27f84fd0049) (w 0x1a2a560c1ed0371 0x2b0e1b884030822 0x2a1e34a8a870da5 0x2b1616585270da9))) (q (q (w 0x136c35f80cf0a85 0x1a82563c7e50f3a 0xa41784ac98b56 0x299c48442f185e6) (w 0x36c4a3802485e7 0x27bc565c4b903aa 0x2b3622784eb0d96 0x2b3e010801f0c41)) (q (w 0x20ca568c175049d 0x24043698ad3857a 0x87c162827295ab 0x2b5e0b7824684e7) (w 0x187a023c0471489 0x1c0230ec61d0046 0x4430fc0270e22 0x9f406d891a8e03)))) (q (q (q (w 0x1f843e14ad9850a 0x2b7633986bd15b7 0x222256fc43b0d1d 0x42c0174ae18892) (w 0xc5c070813095c7 0x1f043d34ae5863a 0xe723e0c6710f4f 0x2242573c357082e)) (q (w 0x6d413e4ae98bfe 0x2bb631986d095d7 0x5860b085690b09 0x9f2577c1010261) (w 0x25945104af1838a 0x2bd6034880495e7 0x29257bc4c70d75 0x9f257cc0150922))) (q (q (w 0x5404e4afb828a 0x2bfe24886b495fb 0xa743644b018b96 0x1dd43ee875a9607) (w 0x2c1634b8a208eb7 0xa3aec7d70eb9 0x26fc52f46eb8dd6 0xfb40718024960f)) (q (w 0x2c2618b8319039e 0x2c2e14e86c90d96 0x2c3635f87e10f09 0x1f1e3e387c90f3d) (w 0x295e2118a571411 0x2c3e34483e70d1d 0x1af2588c4c71111 0x2fc0054b138bfe))))) (q (q (q (q (w 0x14742248474817f 0x743cb870c962b 0x1e5e05f827e8e1b 0x1b5258bc33106e1) (w 0xb2e16585198a32 0x9a58cc1c90371 0x6b413e40278e22 0x184430980248e23)) (q (w 0x191c322802e9637 0x2c7e083827e963b 0x1eca590c0d70631 0x49c01747b38fc6) (w 0x2c96061827e9647 0x29a593c5ed097d 0x1f243da4b29802a 0x1f2600a83a28f6b))) (q (q (w 0xf042b786550be5 0x1a2420386909657 0x2cbe1e085f2965b 0x1262598c7ed0da5) (w 0x2cce2ae8557025a 0x29259ac13f02f9 0x5540dc4b37802a 0xf7454a4b3982a2)) (q (w 0x25562b98954952b 0x19324a8c56f12a1 0x15944c5464d8ae6 0x1d5622b87549317) (w 0xa4abc57712ad 0x1bc400146ef8dde 0x1bc6385801c8007 0x72384c7090039)))) (q (q (q (w 0x1f4434c401d8e1e 0x1c3e3e586988e17 0x1a623e5c7cf0d31 0x1f5434c47cf8fa6) (w 0x1e2e3d1878a8d33 0x1ca23cac7a30f29 0x1fbc3c747298eae 0x1c3e3f7870e8eaf)) (q (w 0x1e423a3c7e30e8d 0x1f8c3e6478f8fc6 0x1e8e3ec87ca8f23 0x1db239cc7db0e71) (w 0x1f743db476d8fba 0x1c0e3eb87028f6f 0x1bba38fc7d70e3d 0x1ef43b746ef8fae))) (q (q (w 0x1bc63de86f08edf 0x72001c74d0005 0x2884009401d8e9a 0x4e128815f0306) (w 0x57c11d8989060d 0x1d3610f82bb04a2 0xc3608d825d0619 0x1ef62f981c90bf5)) (q (w 0xc1a3e5c3c30675 0x1ac23e6c2bb04a2 0x1f4e24287d18b7e 0x8bc11681d102ad) (w 0x923ebc05b0fab 0x1f6625384ed0f7a 0x1f6e2f987bd0c49 0x1f5a3eec021018d)))))) (q (q (q (q (q (w 0xd2c3ed47d7800a 0x17c05047e3865a 0x1f6627487d88fdf 0x227259dc4530d39) (w 0x22e259ec8a9098e 0x9443fe4b3f8bfe 0x94c3fd4b4184ba 0x8aa5a0cb41102e)) (q (w 0x22f25a1c69d0286 0x25244564b458b66 0x2d1e2b885989293 0xe725a4c10b00f9) (w 0x28cc11f4b4b8692 0x2d3e0858078969b 0x11445a8c5750d39 0x14ec015853696a7))) (q (q (w 0x14ee2bb869c8a6f 0x19a45aac0290a79 0xb1436a4b578826 0x2cfe59f88ba96b3) (w 0x2d6e42589b71061 0x15cc5aec5710015 0x2d8608380c696bf 0x21025b1c6290bc1)) (q (w 0x2d965ac8843142e 0x2b4e36a8b5915a5 0x2d9e15e82c51065 0x27f2569cad316b5) (w 0x103c1bb49fd8aca 0x1ffc5ac87fc96b7 0x2dae085807a96d3 0x203c4058ab91005)))) (q (q (q (w 0x103c205833a96db 0x2dc62dd859896df 0x102c2fd87bd036d 0x2c6c2fa4b73805a) (w 0x5cc2d04b75836a 0x7b40f8814a96ef 0x96c12c87fa96f3 0x205c13187fc96f7)) (q (w 0x1a423d481796f6 0x184155822c96f7 0xe3c1ca868a96fb 0x108420d870696ff) (w 0x2b660da8ad88837 0x2e0615d8289060d 0x2e0e202840f0745 0x2e1645884c71145))) (q (q (w 0x229a5c3c1a70bed 0x226a5c4c8b50a16 0x2e265c485130a3a 0x11da5c5c2bd10d1) (w 0x142c4544b8d8892 0x142c4444b8f913a 0x1bc43984b919116 0x2e563c887f09727)) (q (w 0xac44834b9796b2 0x1d7a158c6c70d96 0x1d32001c3430006 0x142c44e475f8406) (w 0x2e6e24886ae9733 0x13f448387810d91 0x1aba5cec2b109fe 0x1941244b9f8912))))) (q (q (q (q (w 0x2e8e10f8b949743 0x2e9616482c70e0d 0x1fe25d3c2c50479 0x297451f4ba98dfa) (w 0x2eb607485009757 0x27f25d7c7a10a81 0x80c1864bb182be 0x2ed610183069767)) (q (w 0x19c220ec41d0a81 0x241a5dbc4230c56 0x13fe36486cb09fe 0x24025dcc3f30761) (w 0x19042cc4bbb8c56 0x941968a2e977b 0x11c424283eb069e 0x75422784eb08da))) (q (q (w 0x12fc01f8b60945f 0x28bc0728025128e 0x1b1c0ea844f159a 0x2a52517c4eb0d96) (w 0x241c3644acd8816 0x1b1c56584ba977f 0xf342f24acb8d96 0x40418d45e58bc6)) (q (w 0x2f0e03487fa9783 0x11da5e2c1130611 0x6ac2fa4bc7888a 0x29c43bf4bc98aee) (w 0x2f2e24887d08eff 0x22e24efc4f113bd 0x21aa5e6c8bb0c56 0x15bc2fa4bcf8c5e)))) (q (q (q (w 0xfd61fa854097a3 0x2f4e43a82bb1091 0x277e4ef890713b9 0x6da5eac2d7005d) (w 0x144c5e34bd7828a 0x23e027808e97b3 0x11d21fac51707e9 0x1eb43854bdb87fa)) (q (w 0x113401c847697bb 0x1c343dc860c97bf 0x6862ee81a08e1b 0x1a422eec4190a89) (w 0x113423b47b98422 0x136420e4be18066 0x1fa43d08542883b 0x3cc01c80b297c7))) (q (q (w 0x2ce4df86d48073 0x2c42079c0e3014d 0x2042a14b1189aa 0x1cc4077811c97cb) (w 0xa2408d830897cf 0x2fa61ed843c8613 0xfd414583d30e0d 0xb2435f86bb0a82)) (q (w 0x2a163c6d5058e 0xaf41844beb8182 0x2e9e10f8ba697db 0xa2c35e81bf04e1) (w 0x2fc60ce85f497df 0x91a5f9c7470ea1 0x5dc2d04bf582e2 0x2fe608384be97ef)))))))) (q (q (q (q (q (q (q (w 0x27225fdc1070091 0xd2400549c982b2 0x2ae05584a097fb 0x19c25ffc657005d) (w 0x24d220fc41f0c02 0x10845c94c01858a 0x150c2a080ef023a 0x2ae26480aa8843)) (q (w 0x12e25c9c4570d39 0x10241e34bf997f2 0x3016229800a9807 0x1e62603c2bd0da9) (w 0x111423a4c098eae 0x303631788b69817 0x28fc43d4c0f9176 0x304e22584749823))) (q (q (w 0x150a09ec13d0341 0x304a069c11901a6 0x1bf43d241a186b2 0x30561af847a86b3) (w 0xd3a60bc7030e11 0x306e1968c1987ba 0xc2a5eac2d917a9 0x1aea185c25d0236)) (q (w 0x2f945e34c1d949a 0x1df43c387a11422 0x1af25f2c7f30fee 0x19e260fc28b0c16) (w 0x1d7438441ff83fe 0xa3435f4345868a 0x182435d467989b6 0x307c33c86e909b2)))) (q (q (q (w 0x1d7612e8bec89b3 0x1096212801d0eed 0x1b4a3bbc5650f21 0xabc55e4bed8c56) (w 0xac427d82b1177e 0x308624086ae855f 0x1b4450b862f1185 0xcc420483709847)) (q (w 0x113c270846c984b 0x1f7c3ab849e984f 0x18c41ad8a6a9853 0x18c622384a086b7) (w 0x1582535c98f0d91 0x147444e4c2b8872 0x30be320859a985b 0x244a290c5210c75))) (q (q (w 0x2df44ac49138aca 0x2ef62b78bbc9863 0x4ba619c2e504f9 0x7ac58c4c358202) (w 0x1d7a61bc27f0506 0x71c1424c398512 0x10ec2b04c3b84fe 0x30fe1958376987b)) (q (w 0x310615982b50049 0x23e61b1836511f1 0x60c04683030481 0x1e3437c87290e8a) (w 0x16bc00789090f12 0x60e0af806906be 0x161a181c7630705 0x1d8e23c872994fa))))) (q (q (q (q (w 0x310e010801f0c45 0x4ca622c05f0459 0x3fc3704c478202 0x4de09b812f0a9a) (w 0x12fa624c1e70639 0x159453f4c4b8816 0x313e0878542989b 0x28fa628c70f0fbd)) (q (w 0xb543704c1d983a 0x16842df837098a7 0x1dec2a14c558b36 0x11145d587be8ef7) (w 0x28c07e813298af 0xd7c5254c59814e 0x317610187cc98b7 0x66a62fc62f15b9))) (q (q (w 0x14bc49e4c618426 0x434083828098c7 0x319e0d985f498cb 0x31a60b582d70499) (w 0x1b82635c50b147d 0x14941ad4c6d8a56 0x3540688a1086b7 0xf3c1e88a1a98df)) (q (w 0xb26164851887a3 0x1466314856512ed 0xa4a4bbc5310dc1 0x8fa149c6f10e92) (w 0x76c013423f8e8a 0x31c626e86ba83b7 0x9fa3a4c6f10e91 0x128415c8c738152)))) (q (q (q (w 0x11c263ac50d0daa 0x18dc0134c77889e 0x31ee0bc85a098f3 0x1f263ec5c10d61) (w 0xb9c1424c7f81fa 0x7cc17b4c818366 0x32160f485f49907 0xa1260bcc170021)) (q (w 0xb9c13e4c878366 0x322e21186769913 0x132c22f4c8d8406 0x132c35f4c8f888e) (w 0x324e19f890e9923 0x1d4264ac2db0dbd 0x7bc0bd4c978fc2 0x326e53e84789933))) (q (q (w 0x1b9210cc1e50431 0x17ca64ec6590a66 0x286a64fc4b90826 0x142c23b4ca189aa) (w 0x147436a4ca38892 0x329e17286de994b 0x11da654c4330d0d 0x1944e14cab8a3a)) (q (w 0x32b631986d29387 0x3212655c4491955 0x78c18e4c8583e2 0x3216642817a995f) (w 0x11d2292c5250c75 0xd7c658c4490a16 0x32d62de899e9967 0x1e233ec67d0ab9)))))) (q (q (q (q (q (w 0x194c36f4cb78206 0x15bc32b8c669973 0x32f62e386b29977 0x1f4265fc48b1319) (w 0x122c3554cc18916 0x22603480889987 0x1682662c5130a81 0x3740644cc78ade)) (q (w 0x332e07181309993 0x31a666c1c5036d 0xf741e24ccf81b6 0x27e243809e99a3) (w 0xd3a669c51d0da1 0x3741404cd587d6 0xc8c6094cd781d2 0x304e10087068647))) (q (q (w 0x33661178041156d 0x8f40af80691015 0x2d3c127423d8476 0x42403c4cdb8dc2) (w 0x150a66ec2470496 0x1cba26bc11909ae 0x27ba397c3b10ede 0x2a3b7c44f1896)) (q (w 0x84c3484c4b86d6 0x197c16e86de99bf 0x338e16f86e099c3 0x150c20c80cf0e0d) (w 0xc5a672c41d0a82 0x4840124ce78422 0x166a090cce70632 0x11fc2ab4ce782da)))) (q (q (q (w 0xad43654ce98876 0xa9c4c74ceb920e 0x1b22676c6cb0d8e 0x13ec55e898f054a) (w 0x8943c84cef99da 0xfb4074802499e3 0x33d600b839e99e7 0x1afc304828d0dd1)) (q (w 0x7540124cf78d76 0xa7c150802499f3 0x33e267ec22b19f7 0x33e6117822b01ca) (w 0x9c267fc1b50bf1 0xaec10f87cd17e6 0x2fce00380628f9b 0x32661258c990491))) (q (q (w 0x9f260cc8f51831 0x84c3444d018546 0xe8c61f83a49a07 0x341e02f846c9a0b) (w 0x3292684cafb02f1 0x24d25cac449172a 0x2f72685c7910e7a 0xcbc66a4d0d843e)) (q (w 0x3446197834e9a1f 0x297a689ca390da5 0x2ae426a87c30fc2 0x345e06284be9a2b) (w 0x297a68cc32f06a5 0x11145404d1b89aa 0x1eb43fa8a089a3b 0x1bde2ff86f69a3f))))) (q (q (q (q (w 0xa0a690c0550935 0xa1c1834d23818a 0x19be2fe866f0d9a 0x2ada692c33506ed) (w 0x2a02693c22f007a 0x12e2694c5a70aca 0xb0449a4d2b8786 0x34be14486bc9a5b)) (q (w 0x2f6a49bc457126d 0x149c23b43ff87fe 0x115434e4bdb80ce 0xbdc0a282849a63) (w 0xe9c2fe85f29a67 0x34de24f86bb1a6b 0x1172609c1fb1825 0x1afa1a0c4dd0682))) (q (q (w 0x11da148c29109be 0x1efa07bc6d501ee 0x2dea69cc4490a3a 0x34ee28989351466) (w 0x34f63c387f31371 0x1b1a69fc4d50e6d 0x14344db4d418c1e 0x35163c38bc69a87)) (q (w 0x4fc0ab4d478fe6 0x177628b85dc9a93 0xd3a6a5c4d50d75 0x3536239846d08a2) (w 0x91a4e7c649139d 0x4fc55b4d4f85b6 0xb5436f4d51800a 0x2ca26aac6431aa7)))) (q (q (q (w 0x28126abc48700be 0x59c1234a058576 0x356e0da85f49ab3 0xa526aec48708d9) (w 0xa8c36642958e92 0x357e0a081568e93 0x8ba3d8c23f0f61 0x145c31d4d6180be)) (q (w 0x18ee1448c5c8a2f 0x32625dbc5b5176d 0x317655b8d27000a 0x266a6b1c13f1931) (w 0x91a6b2c47b12ca 0x144c50b4d6785ca 0xcde19b83c49ad3 0x35ae28684c70a81))) (q (q (w 0x35b6143804b0459 0x1b2a6b7c9a90da9 0x2f6446f4d71853a 0x10c65b4d73912e) (w 0x274e4e9802e996f 0x35d61d084030749 0x2f5a666c1411999 0x6fc09e4bd783d2)) (q (w 0x6fe3298cc6827b 0x2dda663c57719fd 0x169c62d4b778ae6 0x282e2b28a0a98b7) (w 0x1f8a5b9c41316e5 0x18a469447e3865e 0x60e128818299ff 0x1986330802d0cc5))))))) (q (q (q (q (q (q (w 0x1462331c2531a59 0x2c4435d45198b52 0x34b60f8802e9a53 0x66a6bbc0150331) (w 0xbb454d4d79802a 0x35f6084894e9af7 0xd4a6bfcd151171 0x36061d083a307c6)) (q (w 0x7cc3324d8386ee 0x361e32d86de9b0b 0x361a6c4c6590db9 0x1d145324d8b85d6) (w 0x1c5c34c836506c6 0x5ac1234d8d888a 0x36465ee8a4a9b1f 0x364e20083db087d))) (q (q (w 0x3746cac3e50a0d 0x365e6c984c10972 0x2c4444584cb1135 0x2c4632d802e9137) (w 0x366612982bb0611 0x141a6cdc043018d 0x3740634d9d803e 0xbba6cfc4c10972)) (q (w 0x314435d4da18212 0xf1a6d1c44518a3 0xf0c1b84da587be 0x77c1fd863e9b4f) (w 0x1d5c36a86d1093e 0x26fc6034da992da 0xba6d6cd2f1b57 0x5a40cb4daf8a52)))) (q (q (q (w 0x29bc4df8d2e9b63 0x4ac58d868c9b67 0x1c4005454f8a9e 0xb1410f82429b6b) (w 0xb1410f8a669b6f 0x36e60b9802e94cf 0x2a626ddc1090091 0x17243484a9985be)) (q (w 0x36fe2e48d769b7b 0x7cc6e0c10d005d 0x371605e82829b87 0x366a6e3c4cb0d75) (w 0x197c3724d9b8206 0x372e00380789b93 0x17042cd4dcd86e2 0x139c05b84ba9b9f))) (q (q (w 0x6e26e8c3bb004a 0xf126e9c009077e 0x2fea6eac4090662 0x11ea5fdc69b0216) (w 0x29f61af8c5b14fa 0x375e0af85af0b0d 0x1eb43fa862f1411 0xf440e086ec9bb3)) (q (w 0x2b1c35f86bb11ee 0xb2c292863d0a82 0x1e742898a0909aa 0x33ac36345258fe6) (w 0x13c46208bbe99d7 0x7ac0db4ddb89de 0x17cc2fb85771bbb 0x17cc0f681b69bbf))))) (q (q (q (q (w 0x28ac4044de18bf2 0x379616086d69bc7 0x1f526f3c4e9097d 0x37a6002824b007a) (w 0x13de27984f70049 0xd761ae84190705 0x366a20cc10d163d 0x2b6c3384b1f81ba)) (q (w 0x37ae47186a095b7 0x35f42cd4ded8d3e 0x12f26bec24b0b3a 0x9dc01289210776) (w 0x12e26f7c2a7054a 0x11540128921076e 0x37ce02e822c9be3 0x8ca64bcc971a5d))) (q (q (w 0x37de0ea8df583a6 0x7446fcc0e9056d 0x31141178c311bf7 0x37f612a86a29863) (w 0x37fe46c82c110dd 0x1a6c1f583ed08e1 0x380e696824e9c03 0x14243704e058dbe)) (q (w 0x382629a802e9c0f 0x382e6208df50d91 0x3112618c05f1861 0x114c4784e0d81c2) (w 0x13a40124e0f88a2 0xdb42cf4e1189da 0x38562dd864b1c27 0x9fc0d680bd0049)))) (q (q (q (w 0x4146644e1784fa 0xa4a664c28304fa 0x13144514e198382 0x16b445b4e1b9162) (w 0x1546ae4e1d9046 0x387e1528abe9abb 0x247c0ea83e10c49 0x388634d89570bea)) (q (w 0xa6614d82990049 0xba711c65f0dbd 0x5c1ce41b18362 0x25de16f89769c4b) (w 0x193c0174e27805e 0x1e8c13585e29c53 0x9ae3f987f10f66 0x178e36589af0d8d))) (q (q (w 0xc2a715c1510455 0x1f844b54e2d8406 0x18cc53c89fc9c5f 0x38c62df86ac94f3) (w 0x1b1c719c4fd1881 0x12144c64e358d92 0x27b44d78e34931b 0x33740b3800a935f)) (q (w 0x158461a85569c6f 0x98412d88328ac3 0x200412a87fc986b 0x12143584c35986a) (w 0x1c4271dc5cb1c73 0x12442e84711854a 0x2a71ec6ad0d5e 0x1ef45eb4e3f88ae)))))) (q (q (q (q (q (w 0x390e34d85fb1c83 0x1cfc3d1856714c9 0x12e405e891694cb 0x391622789ef122f) (w 0x256248bc9170975 0x132c25149598556 0x266c18085428947 0x1fa44b687a10d4a)) (q (w 0x391e26a85130fbe 0xbf418289951335 0x391c35f86a50a26 0x5bc125499589aa) (w 0x8b402e898e9c8f 0x38a436f46c58d8a 0xb7c36f4e29954e 0x18e631c8c789c93))) (q (q (w 0x17dc2f98149036d 0x111c3178c4c98f3 0x227444688b71182 0x1c5a626c8b91176) (w 0x14b46e84e4b888a 0x393617286e49ba3 0x393e00d84930145 0x39460bb82eb048d)) (q (w 0x85a201c40306e1 0x5dc4e94e538396 0x1f8457b4e558b36 0x396600f81569caf) (w 0x1d4272dcab700c6 0xc2614483091c5e 0x8b2717c2ab0261 0x80c56e4e5d850e)))) (q (q (q (w 0x397e143896a95bb 0x23a730c4170d1d 0x104c6e1408f822a 0x370e0f2868c822b) (w 0x16f4731cd7d15ad 0xb3c13f4e6582de 0xb84171802e9ccf 0x384e32e8e129cd3)) (q (w 0x1b72735c2070325 0x170c7094e6d8a5e 0x11c4049846a9cdf 0x39ce176802e9ce3) (w 0x1b7a73ace1d0d51 0x35ec3704e778ca2 0x39ee4f9839e9cf3 0x305a337c4c30cdd))) (q (q (w 0x8ca60bc1190236 0x5446d84e7d82aa 0xe7c1ed833a9b63 0x2a5425f4e7f868e) (w 0x1b22740c44f0ede 0x66230dc2b30c36 0x3642741c2130b7a 0x3e40464d918aca)) (q (w 0x34aa046c1110a86 0x132c44f40f988aa 0x10c03e41119192 0x40c1424d2b8206) (w 0x33ec6e24e858212 0x17d43088b1b1b8b 0x3a261f685f29d0f 0x33a21e9c3d31c31))))) (q (q (q (q (w 0x4542ab4e8b89c2 0x3a3e15380249d1b 0xd441f183870829 0x3a4625c844f06a6) (w 0x113c25c840d0db9 0x3a56227869c9d27 0x3a5e25e82770d99 0x3a5c1d9891d0d99)) (q (w 0x3a6626a86f69d2f 0x22e274dc4d51151 0x22ec4468e9b0dee 0xe542218e8d117e) (w 0xf8c66384b91d22 0xcf41a989f306a2 0x3a4c00485331d2e 0x144c4544e8d8a66))) (q (q (w 0x1a7274bc8c11d27 0x1a8445e4e9d8ae6 0x22c2750c5a31d3f 0x3a644584ea38a26) (w 0x3a6646a88cf112a 0x3a9645c8565116d 0xd44753c3950d5d 0x2032754cea10012)) (q (w 0x29e44664b6d96da 0x86a53cc8d9118a 0x3aae01681d7135a 0x3ab646c8513115d) (w 0x22ca757c5131155 0x3aaa758c8df0a26 0x942e58a199432 0x2425c83b3069e)))) (q (q (q (w 0x1dbc13b80bd04f6 0x3aae7508ea9089e 0x22e445b8c5b10f5 0x230461187f30f56) (w 0x28640124c239176 0x331c61185cb069a 0x3a3475585090816 0x1dbc13b80bd04f6)) (q (w 0x3a84754844f1d3a 0x3a3610a868c9433 0x3a46299864f1d21 0x2475085c506a1) (w 0x54c67e4eab9432 0x22e431988b69d67 0x21ec1af8a0a9d6b 0x1eac75bc8b9116e))) (q (q (w 0x230436a8eb98fe6 0x171415c85a31d77 0x1fcc36a4ebd8b72 0x14246638ebc9d7f) (w 0xf74748844f0972 0x2475085c5069e 0x223250cceab1432 0x1abc7504e9b9d36)) (q (w 0xd4475ec3951d57 0x3b0e222884e9d83 0x223a762c9590455 0x224a763c8910aca) (w 0x15942c24ec9888a 0x316c3d38ab89d97 0x3b3e1ca846c9d9b 0x27fe46589ff110d))))))))) (q (q (q (q (q (q (q (q (w 0xd3c01080c70edd 0x28647548009000a 0x10343464ed18056 0x3b5606c80c69da7) (w 0x113c002876f08da 0x3aa476883950056 0x41425e4a199432 0xa245894ed1821a)) (q (w 0x22e445f88691176 0x17d276bc7e110a6 0x3aba76cc1f303d6 0x1b543698ead0c5e) (w 0x32b451c8bb09d5b 0x208c45b88b9107a 0x1a8a76dc8c11d5f 0xba40174edd986a))) (q (q (w 0x3b860d7814a9dbf 0x84771cecf069d 0x1474080c71daa 0xa4754844f0012) (w 0x3b9e2bb8ed89dcb 0x2cfc45f4ee59dca 0x3bae5d4875c9dd3 0x27ba776c20310d1)) (q (w 0x29f2777c10d020a 0x3b940174a7d80d2 0x3b9650c8ea91dde 0x171434683e3069d) (w 0x940a981d69de3 0x3bc471585d1069a 0x7cc7508e9d0012 0x113c05e81e503d6)))) (q (q (q (w 0x3bbc0178e8104ee 0x3b9c7728a191d52 0x28647548eef005e 0xe1c19583509433) (w 0x8401182b69d53 0xe441f183549dcb 0xd5400387dc9dcf 0x2cfc35e47dd86a2)) (q (w 0x236c2228e989de3 0xcbc0054e99912a 0xfc76a4ef38d3a 0x14cc49184b89dab) (w 0x3bde4f989249deb 0x3b5474f85cb0fa9 0x3b442d18ef70fba 0x3bca3eeca1913e6))) (q (q (w 0x286449184bf018a 0x244a3eec7dd13e6 0x3140054ef782be 0x3bee49184bf1df3) (w 0x3b8a63dc5c118f5 0x113c25c83dd065a 0x1f7474081051daa 0xe441f1843c9dc7)) (q (w 0xd3c772822c9dfb 0x202277fc46d072a 0x20f445c88b714fa 0x122453ec8bb10f6) (w 0xcbc2d085cd1a9a 0x3bfc19583490696 0x79417582dd0d1a 0x3bf401781051daa))))) (q (q (q (q (w 0x14cc36d852b1326 0x3a040828ee30a12 0xdc26a6c7dd089e 0x3ae47564ee38656) (w 0x2a5425c4efd9182 0x1f74227802d1dff 0x3bae7758c069e03 0x309a2a5c54b0d19)) (q (w 0x14f42a58e811daa 0x7cc0f28f01005a 0x1f747778d4d05ea 0x11b476a8e808a97) (w 0x14f2782c44f1e07 0xe1c7714f07805a 0x391c1ca85d4870f 0x2c76a8043184e))) (q (q (w 0x3b8e2d085711d02 0x11b4784c05b0015 0x17341ca83491e17 0xb41c3844f1dc6) (w 0x341c02d80789dc7 0x3b8c240846d0496 0x7bc780854b1e0e 0x286417a82f103e6)) (q (w 0x35343ee8eef089e 0x152e60d84b885e3 0x3b8e2278ea10b8a 0x1014346830f0459) (w 0x3aac233853d0826 0x35343ee8eef1dc6 0xf40054ee385e2 0x3c167778f049e1b)))) (q (q (q (w 0x3b8c2278ce90a95 0x3bbc16b8daf0fba 0x33a677182f10fba 0x344475d83870b41) (w 0x1a34284839107c6 0x7cc0f781e51e02 0x168c67482f9005a 0x35343ee8eef0572)) (q (w 0x33a622784b8870f 0x306c00585c30fad 0x3aee22784b9065a 0x2c2e5803d1931) (w 0x33a4236832d1836 0xe5477e4ee3889e 0x168c75d8e9f1dc6 0x10042ab4ebb8572))) (q (q (w 0x152a674cce9152a 0x113c75d8ce9072a 0x22a45db88ba99d3 0x29c443d88b91046) (w 0x3ba446086d50fea 0x3aec2e08c229d77 0x168c78283951d3e 0x36bc67485090572)) (q (w 0x33a677782d719d2 0x3bbc6748f0705f1 0x3a842408f029d77 0x33a417c8f011d76) (w 0x28646a682f1070e 0x1b1c3ee8eef089e 0xe1e196800a85e3 0x1732674c44f1de5)))))) (q (q (q (q (q (w 0x3146744d4d8d1a 0x1f741788a191d02 0x33a601682ee85e3 0x21844358c5b10dd) (w 0x234c2ff88d89d77 0xd7c51c8a0a9dc7 0x233c44188c7195a 0x349c1254a0b91ba)) (q (w 0x15943148a7e9de7 0x2364465835f088a 0x8c277ec8d3110e 0x18bc42c4f0192b2) (w 0x115c68b4f0390aa 0x3c16017840b1a2f 0xe1e49b83870971 0x377a656ca391959))) (q (q (w 0x377a783c1f3170e 0x104c68c8f0f8046 0xbc49184b916e6 0x3c464f98ed11e0e) (w 0x3c4e41e825b1011 0x3064005839512b5 0x113c0f98f0711ea 0x256e50c82f11e22)) (q (w 0x12ec60d8ed51d9d 0xd3a783c44f0972 0x378260ccc191e1e 0x31c010801f1a22) (w 0x113c5fe8c1b097e 0x28641788f111dde 0x3b547678c189a23 0x1c017876f0826)))) (q (q (q (w 0x3bbc2278f071a22 0x256c50c82f11e22 0x12e41e0802e92b7 0x2c22b84ba9833) (w 0x115c60c4d11820a 0x7cc47a800a9833 0x1a6c13d84be91eb 0x454767c5f30bee)) (q (w 0x3e449b800a9e1f 0x256c1788a191e23 0x1642b0853c9e2b 0xe541c88d5d08da) (w 0xb9c47a8ecf1836 0x286401681f305a2 0x3bbc227895b05e2 0x3c3a02ccf150fba))) (q (q (w 0xbc450c8bfd1836 0x256c78a80591e0a 0x8c202cc7dd1dde 0x41406342f199f6) (w 0x1aec45f439181ba 0xe4426045618fc2 0x279a47ac0070fbb 0x1641f48d191a62)) (q (w 0x28660f986dc92b7 0xac0828a950981 0x1586774856097fb 0x1644ad84631d55) (w 0x256e01682f880b3 0x34660e581cd0461 0x2a755c0490015 0x23d41a74ecf82a6))))) (q (q (q (q (w 0x370a47ac44f1836 0x25641164dc383e6 0xfa447a83549ddf 0x214c39b886891eb) (w 0x2a78ac7e51e1f 0x2cec0054f178a76 0x3c6e0a5800a9e33 0x22144648c5b11ad)) (q (w 0xac4ad4f1d91a2 0x39c074823092b7 0x3c8627380249e3f 0x115400383c30fb9) (w 0x129c36d85f28fbb 0x17e41e086689e47 0x3c9676c81ad0bea 0x7140a98ef90505))) (q (q (w 0x17da793ccfb05e2 0x3ca60178b1d0782 0x2ff2795c5771d55 0x6b42fc4bfd821a) (w 0x3cbe0aa81d69e5b 0xd3a798c2e71259 0x14a420a4f338b8a 0x3cde1978d309e6b)) (q (w 0x3ce646286331199 0x3ce4317862b1185 0x3cee15d88689e73 0x2a5279ec853107a) (w 0x3cfe25c8f070056 0x21b27a0c4e113cd 0x29ba7a1c857057a 0xfa425c4f458c66)))) (q (q (q (w 0x214a7a3cc1b069e 0x31fc0514b8b9716 0x214a63fc0a70fae 0x3d2e41e8f49858a) (w 0x82c0174f4d8daa 0x3d460838ed49e9f 0x91c0058171005d 0x22b47a1899a9ea7)) (q (w 0x23045c58eda9eab 0x3d5e5e4800a9db7 0x3d6625c8f51097d 0x23027abcf570049) (w 0x28244334f5b94de 0x3047ab4f5d90ea 0x6ac2fc4f57816e 0x6c42fa41ab8aee))) (q (q (w 0x49c61e4f5f8aee 0x212c16088309ec3 0x36be2968dae9ec7 0x8c27b2c157045d) (w 0x103454a4231838e 0x3a047a8846c9ecf 0x5541154f3f9e7e 0x197c0b685a09ed3)) (q (w 0x3db66fe88689ed7 0x5541174f6f907a 0x53e0a7814a9ee3 0x2a7b9cf711c21) (w 0x196c5c34f759ebe 0x17dc01681b69eef 0x21545ac883e9ef3 0x210c5ac88589ef7))))))) (q (q (q (q (q (q (w 0x20f27becf7b0c5e 0x23047bfc8531202 0x17cc0f685f89f03 0x3e1626a88aa9f07) (w 0x20f25b2cb6510a5 0xaec4314f87843e 0x3e2e2228a209f13 0x29a6222821f14d1)) (q (w 0x2a7c6c06b11f1 0x1e427c7c02f16ee 0x3bb44114f91843e 0x20da7c9c6731ddb) (w 0xaec4214f899f12 0x2de44914f9590de 0x22b448988aa96f3 0x223c3df88769f2f))) (q (q (w 0x3e6e0b8824e9f33 0x3e7641a87bf107d 0x2c827cfc35f1bad 0x2dc0124b2181b6) (w 0x207c5d988629f43 0x28844064bb3900a 0x3e8e510880a901b 0x3e9645583f710f1)) (q (w 0x3c6e2fa8d2d1e35 0x3c6a5e7cbcf10dd 0xf0464f4f1b8362 0x3e9e07d855c993f) (w 0x3d745378a0910a1 0x3df67be86d09ebb 0x3e9e2968fa70979 0x12f27d4c4451131)))) (q (q (q (w 0x3a8c46e4fab8206 0x3eae0858faa9d47 0x3eb642a82bd10d5 0x217442884d5109d) (w 0x3ec63d689fe9f5f 0x2a5e9cbd310bd 0x18cc7d64fb38086 0x341a7a1c6d51e86)) (q (w 0x3d144334fb58906 0x1c2a7a2c8ab10a2 0x87c0af85651f62 0x232c41788491f52) (w 0x1b427d8c85f11a6 0xba5e7cc07179e 0x57c5564fb780ea 0x1cdc4df8a6e955b))) (q (q (w 0x36ae6d587369f73 0x22ba7c2cf851191 0x223a7ddc8d709aa 0x1f0c3394fbd9f0a) (w 0x3efe26a88be8ce7 0x3f0643582bb107d 0x1f527e1c53b1e11 0x3f16117869d0286)) (q (w 0x208c4348c391079 0xbc6c380469f8f 0x379c29a853316c2 0x306c1a78f470042) (w 0x3a847608ea7089e 0x163436f4ea780b2 0x16fc1a8844f0d3a 0x163675080591d4e))))) (q (q (q (q (w 0x20bc43a8c391091 0x217e42f88cb11b2 0x3b5269dc2571a75 0x3d647408a950056) (w 0x296452f4ea7889e 0x3bf677e889894b3 0x113c7a08f171d4d 0x3b042408c2700b6)) (q (w 0x5dc1234f419d42 0x217e42f88de9f93 0x3f2e2278f5908d9 0x11a0dbc1b70bed) (w 0x2d8429e80051ef2 0x12e425f8bf916ae 0x3a4c6114f79889e 0xfa47bc4c239182))) (q (q (w 0x306c1a780210046 0x3d04760858d1d7a 0x34ee10f8d3a9d7b 0x6da5aac02d16a9) (w 0x14023802d0c8a 0x12fc5fc8b610a7a 0x8401183e90972 0x3af42e28f331836)) (q (w 0x3a84760844f0b1a 0x3eac03c41b79e82 0x2ede5db88b88b1b 0x3f2c2338e9d0fa9) (w 0xd3c1f485c1089e 0x3b040db85bf1836 0x331c00541b79d42 0x21c41608a0a9d7b)))) (q (q (q (w 0x3b840174a0b908a 0x3b863148adc9d83 0x20bc43a88d31dc6 0x3cce46f88cb11b2) (w 0x12f27a0cf83005d 0xba7bcc0c30a5a 0x5142d04f839976 0x1ea43f08ef09f57)) (q (w 0x7d40ac8585117e 0x3ccc10e8f39116e 0x6bc13e8287052e 0x3a943308f35005e) (w 0x31b47bc800b198e 0x19ca10ecd170e92 0x3a6c31482030ac2 0x22ec41188691172))) (q (q (w 0x158677488b7117e 0x9f4339c1410455 0x3ccc14b85609e67 0x16fc10e800b198e) (w 0x8c75085c50b96 0xd4c1a88ee71d52 0x27cc68b87490b46 0x2ada10ec1b700b2)) (q (w 0x279c10e4353891e 0x9f40d4800a843b 0xd344f3ccfb004a 0x8240c945cd8b9a) (w 0x3aa60a8802f02ca 0x15cc0a881691d81 0x93476e8a0a9dcf 0x174c14b8d4d031a)))))) (q (q (q (q (q (w 0x23042c6822b0b46 0x3aa46638e910826 0x2fe41f185cd02a2 0x12e41a680190ba6) (w 0x18402d89e707ba 0x113c02c8d0708da 0x16c00581b7043a 0x63610e844f08da)) (q (w 0x2a126c2c110d1 0x11b40c6805b1d3a 0x174a0c6c21d089e 0x93441e45cd91e2) (w 0x23c614b8c448ba7 0x1734005844f1d39 0xe542338c1b1a2e 0x6360db821d031a))) (q (q (w 0x20f443482c11d5d 0x636357818c8b9b 0x1a7468b81430015 0xe542338c1b045e) (w 0x87422781b7031a 0x33ec57882f0831b 0xfa42348e1113cf 0x6dc02c821d031a)) (q (w 0x6360da828480b3 0x20fa0dbcfbb1125 0x210a10ec86b0582 0x16fc1a84a0b9bfe) (w 0x21d40c1881495e3 0x232c41788871092 0x37fe79c8a509a9b 0x52a748c5cd1181)))) (q (q (q (w 0x36e47604ea98352 0x104c2d04db98ae6 0x30c1424eaf881e 0x1b4276ec02f1d83) (w 0x9e42fc4fbb9e72 0x2a1625a8a849f9b 0x230475b8dd91151 0x327c7a04dd99176)) (q (w 0x210264fc45517f2 0x1a327a0c86d136e 0x1afa7e7c4050826 0x96440d4fd19d36) (w 0x1efa474c8e904aa 0x3e2c4004fd3888a 0x21a44db883c9fab 0x3d0450b8a0a936f))) (q (q (w 0x69413e4f418daa 0x16679b80589faf 0x1b4279bcf6b0ba9 0x3cec4294f439e86) (w 0x9f40f083169e77 0x3f667a088c09ed7 0x22ea7b5c2971ed5 0x135441b4fdb8c56)) (q (w 0xd7c43d4fdd9076 0x21b27f0ca7f1fbf 0x104c3334ebb9d76 0x3f960bd82469fc7) (w 0x156a7f3c0630fa9 0x87c7254fe98902 0x211c44b835f0a26 0x217444288c91166))))) (q (q (q (q (w 0x3fae667822c9c97 0x30ec7084fed9daa 0xa944a14fef8952 0x20d455688609287) (w 0x3fc6426881d10fa 0x22a27f9ca3f1175 0x2ede411887b176e 0x2314421815f14f1)) (q (w 0x17141aa4a799052 0x3fde2df83549feb 0x3c3a0a7c165029d 0x3fee3f88ff98fc2) (w 0x21da6a6cfa91a99 0x30ea7fec88b0846 0x2d9c5e94fff895a 0x4006620822a96cf))) (q (q (w 0x221c45a8c8b11b1 0xbc06184c09917 0x7ac0dc500388aa 0x3672802c27f0506) (w 0xef40174d9d8046 0x29fe3198a7ea00f 0x11ac238805f0935 0x402e270846aa013)) (q (w 0x40361e086450be5 0x319a790c4e31e41 0x25b43694c678c8e 0x40463f08b12a01f) (w 0x141a47fc8ff0015 0x384479080e907be 0x24dc61d827f0982 0xedc0125013818a)))) (q (q (q (w 0x115425d84b9017a 0x405e7088470a02b 0x19a280cc9c10da5 0x52c1e085f503e2) (w 0x24f280dccc7036a 0x3c1449b501d8a66 0x21dc26a88789e0b 0x408619d800aa03f)) (q (w 0x8aa80fd01f1109 0x38444f75023853e 0x409e708876ea04b 0x872814cf390da5) (w 0x1b543688a0b0c5e 0x12f42f68282843b 0x99c2f28ba48bdb 0x405a133c28b051a))) (q (q (w 0x248c34e45e580c2 0x179622785e4a02f 0x8ca476c44f11d9 0x1cc005502b80ba) (w 0x40be24388eca05b 0x2c4a56ec28915b9 0x99e3f087b304ce 0x40c626f84dd0dd1)) (q (w 0x3d167a185131e89 0x2a5a819c7b50fe9 0x31da54bc02b0a5a 0x18cc42b503580b6) (w 0x9843fd503790aa 0x2f54124503984be 0x23144fe88cca077 0x1fc4135901093fb)))))))) (q (q (q (q (q (q (q (w 0x113c2758aca84d7 0x40f606b812ea023 0x168c350503f81f6 0x357e0e28d5ea083) (w 0x1bb414a8bc511ed 0x113c23f900a852b 0x402e1dd83ee978b 0xfba821c105005d)) (q (w 0x411630883bb09c6 0x1f2a823c9110015 0x144c43347cb8aea 0x184402c9044a093) (w 0x412e67d8e16a08b 0x3a3a826cc410d99 0x2a388ce170e22 0x13a41f7405580aa))) (q (q (w 0x18441dd8437069a 0x39167088e449c2f 0x3a3e16882d3005d 0x3cba56cc57715b1) (w 0x413e14f820f035a 0x400a6e2cdc50049 0x15d41e1900d18ce 0x37141dd85f898cf)) (q (w 0x404c6dd802ea0a3 0x414e07380249b77 0x157282ac3bb198d 0x2f479085ed01c2) (w 0x213439b88608bdb 0x41660938972a0af 0x416e42a873710d5 0x41762ba83c30f79)))) (q (q (q (w 0x1a3282fc12d063d 0x191c7af5061963a 0x39c1164f5f805e 0x15dc8068f5ea0c7) (w 0x419614f8f689ebf 0x4112827c613209d 0x256418b50458872 0x2b2445b50678426)) (q (w 0x164804506990f6 0x3ae675c8aeca0d7 0x18a836c1550325 0x191c5c3506f800a) (w 0x3a0463b50719636 0x1b1c4c7872301b6 0x1c8e27589ed1a82 0x2842120c7450481))) (q (q (w 0x285425e49ed8096 0x191c2a74a158972 0x1641f7454f8416 0x41d60f5827ea0e7) (w 0x41425e0c10d1781 0x41de0ab81430282 0x341a83cc61120a9 0x2fa42fb507b890e)) (q (w 0x10d42ab4be98d1a 0x384116443589c6 0x115c71b507d81be 0x594735507f88aa) (w 0x39ae6fb8e1082cb 0x33aa840c7bd1c89 0x2c9c6e24ddb9bb6 0x24743644b27817a))))) (q (q (q (q (w 0x6b4691508389de 0x1b2a843c00b210b 0x241c278891f923e 0x422e7ac8c76a113) (w 0xa8c62083eb07c2 0x13ac22786cb0d8e 0x6b48429046a11b 0x423e2108bc6a08f)) (q (w 0x2a848c52b0db9 0x3824370509380a6 0x3a6c7875095993a 0x1f2e22a87caa12f) (w 0x426616f85350dc5 0x407e442901f20ad 0x415e02d8b530015 0x348a2f2c01f0bc9))) (q (q (w 0x2a2e34d80c51516 0x327e2ba83c3193d 0x31da7fccff9117d 0x2b64005509b9daa) (w 0x157284fc2e7213b 0x428629584e70256 0x208c4348aad1079 0x1b843288e72a147)) (q (w 0xbac36f50a58dba 0x429680e90a4a14f 0x2232854c61b1241 0x178a855c8b71fa6) (w 0x54c70850a9a152 0x42b663b87d5045e 0x38a2857d0ab10f5 0x17f45f84e2985ca)))) (q (q (q (w 0x1f843a38d2f04e2 0x2c6c8064bf18512 0x23d647a8f06a01b 0x27ba783c3c12101) (w 0x41476a5081a136 0x130284dc9ef18ee 0x3ec76a50b187be 0x42d607d802ea167)) (q (w 0x3e164478f8520b5 0x2c809c4572025 0x24ec6eb505b85d2 0x1b8a49dc35f155a) (w 0x42e632890b785ba 0x42ee01083ed1429 0xc5285ecd2f10dd 0x41437250bf841a))) (q (q (w 0x3a261dd8e88a183 0x3e467648f911085 0x430e07f81090149 0x431648d81c7056d) (w 0xe42863cab1005d 0xe4626084b9008e 0x39ca864c3c10fb5 0x433637090cb83e6)) (q (w 0x2d8a867c3c10f79 0x374425c4b638aca 0x19645974dd19e42 0xac0148664965f) (w 0x10442069020a1a3 0xef406384c0a043 0x1b921dec02b000e 0xbac37250d385da)))))) (q (q (q (q (q (w 0x33a60158ce8a1ab 0x12e42068d850dc1 0x436620684bca1af 0x435e36e84e521ad) (w 0x1b8466790d91b09 0x434486b8457141a 0xf1a86bc4e50dba 0x13546d150d9881a)) (q (w 0x12ac74487da9b47 0x2fac25d50db8d36 0x185c0d550dd81f2 0x13020d5c9210956) (w 0x375a30bc4b9163e 0x256258fc21f17ba 0x196454c4bdd8872 0x20dc49d881ea1bf))) (q (q (w 0x3fc2870c86310ee 0x1eb43a290e387ee 0x3b0a34cc70b0d32 0x1a6634c844521c2) (w 0x3a9434c8f8710a5 0x2a648528627116e 0x40742e385c50b46 0x1a6675086dd0dc2)) (q (w 0x20b4439893b108d 0x438a385c85d110a 0x3c54761c73f0f56 0xb7c45b8ea50e16) (w 0x426c261802f05da 0x194433d80590d32 0x1b8480e86dd0c4e 0x3a842e385c50b46)))) (q (q (q (w 0x138c1d98a148d33 0x2262852c02b0042 0x2302870c8910c66 0x18cc44350e39d6a) (w 0x358c12550e590fe 0x1e2c23c8ec500ca 0x3adc1af84450f5e 0x168c460887b111a)) (q (w 0x256c61085c70b8a 0x22dc34c90a51d42 0x209c58f88409ac7 0x40dc319844506be) (w 0xfda319d0e121ca 0x34345d84b1f9a26 0x21dc4268835088a 0x18cc58f881d10fe))) (q (q (w 0x23d2319cea51f62 0x13844b8909b020a 0x18cc45b484d8b8a 0x21346b182b917aa) (w 0x3a842e285c70d32 0x3d2c7d8484d8b46 0x2e8423c46338c66 0x1ebc3c5888d088a)) (q (w 0x3a941af90e307ee 0x11b2319c63310f6 0x25c42408fe92166 0x22da47ac44f09c2) (w 0x168c42688f50c66 0x1a6475085c70b8a 0x1ea454387908c67 0x3adc5c5844506be))))) (q (q (q (q (w 0x223475288c121c6 0x1a642e285a310f6 0x18ce45b8ea10c66 0x155c235868100b1) (w 0x18cc22784e10902 0x3a4c68e46339d42 0x21ec75288c121c6 0x3a4c75c4681911a)) (q (w 0x17142d188c11172 0x22dc31986991d42 0x32642ba8f0c8c67 0x1a6629d8fc50d3a) (w 0x1e743f98ac7058d 0x42ac3c287870fc2 0x214c4548e9b1d26 0x213675085c510f6))) (q (q (w 0x36aa51cca391bad 0x2c7e74d88691d26 0x33745d8c13f0015 0x2a4c08483189a1b) (w 0x2a4e096848f014a 0x115c22a8d0d18b9 0x1abc34c848f1a1b 0x95c120878c9a27)) (q (w 0x2022120c90900d2 0x57c1208d6392ba 0x208c689883d058a 0x171443d835f0b8e) (w 0x2134429888d088a 0x34ea120cea10c66 0x2e7c41e8809058a 0x208c454835f0d32)))) (q (q (q (w 0x113c2e3887b10a6 0x1714319824111ea 0x122463f42419d42 0x90445f484d80be) (w 0x22dc31989bd1182 0x307c33c84208483 0x1e1c3f087a117b2 0x28243f987f10fee)) (q (w 0x22a474d8e930c5e 0xbec03f88bb111a 0x317409f8cdc8843 0x115c22a800b0842) (w 0x288484744218d32 0x182c14687870f42 0x294c4f587f30fee 0x20f4317844516b2))) (q (q (w 0x22344548e9b1d26 0xa3617d84211176 0x108634c8e3d1a19 0x35a2146c28d163d) (w 0x22e44548e9b160e 0x3a4c62b46339176 0x22ec44688a91d36 0xa3431948f590f6)) (q (w 0x3a8447a85cb10a6 0x1cf455649eb8482 0x20a44218f9110de 0x18945978d7a960f) (w 0x4fc0a98ee5048e 0x2844025822f045a 0x3c3c00587e50efa 0x276434d845708aa))))))) (q (q (q (q (q (q (w 0x437c36e4b2f8d32 0x30e44344c7f8dc2 0x3a6c597883d18fe 0x230445d888d1046) (w 0x2cbe429824113d6 0x20c087809d1011 0x151c025800d00ca 0x1e8422f838308f2)) (q (w 0x1fa43be87670f0e 0x108c63f8f0f0fca 0x22a474d835f088a 0x230443d88bb111a) (w 0x3a842d18b2f0b96 0x22ba041c9eb0482 0x20f22a3c893140e 0x2b7410f886913b2))) (q (q (w 0x208c45486291b46 0x168c45d888d1172 0x23040418ee91d4a 0x22a24f5c24113d6) (w 0x22ec44688b91a2a 0x3a844f585cb10f6 0x20e42980830482 0x3d4c09f807518b9)) (q (w 0x27ae6bd8249048e 0xbd2041c083117d 0x122c3574b2f9db2 0x207c56e88629873) (w 0x2b6e56d86ba9a1b 0xeec2718dd11429 0x9269dc0210046 0x3b14777815500ae)))) (q (q (q (w 0x1a742ba800b1a76 0x34ee4ae907f0a76 0x3a846b4cc390ba1 0x76c1384dd18482) (w 0x1eac3a386e90b12 0x18243f987f109be 0x29bc7dc8a870c16 0x21a45c582891b66)) (q (w 0x16220edc62f10a6 0x1eac5328479046e 0xb1410f87f30f0e 0x76c69d883d1efe) (w 0xd7c536835b0a4e 0x18bc6e885cb10f6 0x22ec75085a31182 0x76e22288530482))) (q (q (w 0x2024034825305e5 0x172c43d895d06be 0x20f410f875f1046 0x196c32c82891ce6) (w 0x31fc36e82b910d2 0x214c22281db18da 0x3a8412088bb111a 0x122c71241db8106)) (q (w 0xe4211bc5d11c7a 0x154c18f42f3a0fe 0x42840128a15041a 0x1abc1798ce912b2) (w 0x101c206823712ba 0x43446c2894f214a 0x8de7508c6d0dba 0xd6c6c88267150d))))) (q (q (q (q (w 0x21ec75b835f0f52 0x438c2228d690b96 0x22ec44688b91182 0x3a9402c823710a6) (w 0x3a842d181db0c3a 0x20e45f80830482 0x244a0edcf0d0fa9 0x9240ac82b9195a)) (q (w 0x26fc6a542378496 0xbce181858284cf 0x224443b8ecd1115 0x40d402d8f728607) (w 0x172c7a3800b06b7 0x113c29d869916a6 0x1384240846a8723 0x168c6ec4583889e))) (q (q (w 0xe4430e80590b06 0x1d7e24286ae8723 0x196473943918722 0x299637086dd1b16) (w 0xce46bd86170491 0x1e2543c69d077a 0x91c11782ed00be 0x15e40a381430496)) (q (w 0x28c402c85e5150e 0xe4434e8a650c3a 0x3a84041844f0482 0x3ce431488d28723) (w 0x9043af85d094cb 0x214a543c0831d42 0x33a46c24cad9f8e 0xdd269dc6e10dba)))) (q (q (q (w 0x3c5a6b4c7cb077a 0x113c2f28d6906b6 0x37da1adcea10b96 0xd2c3128d6988d2) (w 0x306c7a380590972 0x113c120835b1ba3 0x3762712cea10b96 0x389430e80590b06)) (q (w 0x172c04182410b46 0x3742712cea1150e 0x11941194dd1889e 0x55469d86af12b2) (w 0x37441ad84e91c22 0x2a1c7128ea10b96 0xd6e12080830722 0x37441ad909b0dc1))) (q (q (w 0x90454385cb1c4a 0x2302041c0831d42 0xfb4312435b8c5e 0xd6e1ad88ba8723) (w 0x22da543cae91a19 0x94451e40838106 0x3a4c41e821f02be 0x28f643488231182)) (q (w 0x376c0414ae990a6 0x33e40e989209a1b 0x34ee4ee89a507da 0x91c0848e3d00f1) (w 0x27f40ac824b1bd2 0x3ce453787f30f56 0x168c42c88d910de 0x20c69d8d0d2152)))))) (q (q (q (q (q (w 0x1946a24dd19d42 0x41247a282370fe6 0x8de43a886310da 0x1944468bd91151) (w 0x1eac2c281590496 0x168c53787f30f0e 0x214c11b88c11d4a 0x42a45328d3b0b46)) (q (w 0x42a42e88c391ba2 0x8de6868ea10106 0x31022c2c1d30455 0x2ba42458a0d086a) (w 0x42a42e882371a76 0x285211bcea10106 0x11144da44359da2 0xf9c7d390ba95d3))) (q (q (w 0x28343638c4107c2 0x8dc45b4d0d89ca 0x42a46ed8dd8846f 0x8dc2e588b71a8b) (w 0x20c75085a31a1a 0x31040e986c8846f 0x10d26e8c4ef1242 0x10d637086c7159e)) (q (w 0x37662778dd12001 0x376c6c2840d086a 0x20c37086dd2152 0x43642604237846e) (w 0x10d6023800708ae 0x3a840418a2f046d 0x8de50488c08107 0x1a426c2c5af1045)))) (q (q (q (w 0x20c3564e2587ca 0x38961f68e249d73 0x8b2766c5131b55 0x3d1634b89399272) (w 0x3d2e01f80d900c5 0x115466e8bb1156d 0x7440124cdd88ae 0x1e4439e86629ee7)) (q (w 0x2f945044f7f843e 0x13541ad88091d26 0x3ec62d3887a9f4f 0xc727dcd01d1531) (w 0x7c40f7868f0aaa 0x6640cd813f02fa 0x105c1cd4fc78426 0x94c4fc504986ae))) (q (q (w 0x20c35949f9843e 0x4f40b18db6a0ff 0x9cc3d182710072 0x1ad201cc73f043e) (w 0x26244fc413d891e 0x1ad667486e484e7 0x200440a84d51d99 0x80460b4989900e)) (q (w 0x40f425e42019522 0x1343734c178aba 0x284426c85670ad2 0x13544b787e10f22) (w 0x113622689fa89b3 0x27ee44085a91039 0x27ec2d785a71051 0x35167d88d4493f7))))) (q (q (q (q (w 0x1882766c0931931 0x27e441b4fb187c2 0x20fa81ec863100a 0x27e44044fa39f46) (w 0xce42bc508f907a 0x42967a584baa143 0x27e40348bd910cd 0x3e467c887f0a167)) (q (w 0x1c0285dcea50f21 0x1f14645820303f6 0xbcc3d585110a2a 0xd7c62d84231dfa) (w 0x221c31485650b4e 0x234c43a88b511b2 0x1cfc84741fb9196 0x2004859883285e7))) (q (q (w 0x1fcc3c3873f05e6 0x1cfc81e862f15aa 0xbce3178ad50fe6 0x924328864f1f6d) (w 0x24f473c45118dca 0x22d62898aec8e03 0x58e31a81631d95 0x145431ac1130a85)) (q (w 0x322e0ea8cf28a2b 0x374a196c32d19a1 0x103c1b84cd1805a 0x2de634d8b7899e7) (w 0x2dd25b3c26516cd 0x113c6f34b758aee 0x283e2b98a0e9ba7 0x3cc26aec4531ab9)))) (q (q (q (w 0x1f7407c4de7821a 0x29962bd8a648fbb 0x427a765c20d20d9 0x7c8384f318cb6) (w 0x3cae34d8f2a9f6f 0x3a9a688c10d1a21 0x8c4f34ea788d2 0x23fe49188fe93cf)) (q (w 0x382a7b5c2d11ed5 0x6d47104e0b8046 0x17b600f85ec9c43 0x36ea7aec6cf1eb9) (w 0x1b3c7a04dbb818a 0x2c9e59380249e83 0x4a79fcf3f08d5 0xf846ea40138f7e))) (q (q (w 0xbc0f585fb1db2 0x1b7c08689930b42 0x1b74295856f0a5e 0x2af42f1503d8ca6) (w 0x19b4532506d8c36 0x128e22384a294cb 0x3bda795c5751e55 0xaac6f94ef78b52)) (q (w 0x423e6c790c6a0e3 0x33da756c6cf1d59 0x113c79f4cf7983e 0x9ae2ff826a9e7f) (w 0xc7201cc2c50071 0x10ec3e4509f8246 0xd8c38b47c9891a 0xf9c21f444b8896)))))))))) (q (q (q (q (q (q (w 0x43962e28afea1bf 0x1aba873c5cb0d59 0x43ae87390e9892a 0x2802876c6291121) (w 0xe0c2a285fd0402 0x315c26184d30d8e 0x1da4538835f0846 0x3f4c3c3879d0f12)) (q (w 0x42c0808af88403 0x542e58b830a7a 0xb7473b43838922 0x14cc29a8769805e) (w 0x20545108848a1df 0x12fc0238ccea1e3 0x333e16e8d86808f 0x3ebc2ff8be30d75))) (q (q (w 0x214642b885110ba 0x35043078f230dbd 0x21762b18ea50c86 0x2abe3478aaf0d11) (w 0x3b1c791cccf005d 0x43ce79188569f5f 0x23024efc9df1d49 0x221a58fc8bf163e)) (q (w 0x1fc47e98861180e 0x11143e787910f16 0x43de05d80eaa1eb 0x21ec36a89651fa5) (w 0x21ea87cc8c11716 0x43ee34988bb14da 0x1b7a87ecd8f0d31 0xbac73b50ff83e2)))) (q (q (q (w 0x1ab2881c02f2203 0x24ec43d51058b8a 0x2aac4348823107a 0x14d42999103220a) (w 0x3f746d5493b9d72 0x27d4883c8331092 0x204a4c4c989088a 0x237c439884714d2)) (q (w 0x87c88349899312 0x2ba44424a69a1ea 0x2d9c53488b311be 0x24ec8548b1e94d3) (w 0x20043ef8d3e9277 0x87c4fa870f100e 0x46c5f14ae9888a 0x1ff45f1c737163f))) (q (q (w 0x2ba4419883b1fba 0x2c1a574c9870922 0x407a574cae9195a 0x1c3c38b87df06be) (w 0x3f7462b8834995b 0x32b410f883b1086 0x187a574cae9088a 0x1d4c4b48013057e)) (q (w 0x1cfc37c87ad0f16 0x2ab412887410e86 0x22fa009c5a90406 0x1c7402842bf95d2) (w 0x150c373811b0c3f 0xc8c113822509ae 0x1e8c3d08ca11422 0x1f943f4877d0f0e))))) (q (q (q (q (w 0x89e26a84450e6e 0x1f843c88a291e89 0x1be63c2832392de 0xbac124806508ee) (w 0x1d0e22284d5005e 0x3e5a4b4ce9b0e6d 0x363c41085a90d32 0x5644b487e50f56)) (q (w 0xbac5fa82471246 0x1d0c433802f115e 0x3ae429a85330a12 0x3ae4284893b057e) (w 0x244c34c88d08e87 0x16a423b87890f5a 0x248c416815900ca 0x2fd46c782470492))) (q (q (w 0xbc46b844505d6 0x24ec28482bf0e86 0xafe75c85350a66 0x1d0e5108a3313f1) (w 0x1ea45e388fb1225 0x1e4422583650f0a 0x20f443f821f1b22 0x21a422288bb0402)) (q (w 0x80635685a30b96 0x1fec01781d90025 0x1114583883d0e86 0x20243a1883c8027) (w 0x21b410f85188897 0x4c437881b1066 0x11146ed82011c7a 0x2a6c84740139152)))) (q (q (q (w 0x28c455a4201a1d6 0x374434e8fc50d96 0x376c71e8c5d19ba 0x14cc29a80130402) (w 0xbac6c740138a12 0x3ae400982be8403 0xa3445f40139276 0x217c35985a31db6)) (q (w 0x262453483830922 0x24ec0098eb90a12 0x23647c8821c857f 0xe0c17988c08e87) (w 0x14243a18d4505e7 0x223449d8013057e 0x4c51e42bf9d72 0x2f6215fc2bf111a))) (q (q (w 0x1943f987438f0e 0x236412482bd1336 0x27fa42fc86f115e 0x2f3c87388870b4e) (w 0x1e243c387ad0fe6 0x194222850908ee 0x217c123824902b2 0x4c75c8b551576)) (q (w 0x24c357485f9276 0x5ec00289f1169e 0x2aec42f82470492 0xafc75c801316aa) (w 0x14d48814013911a 0x4c42942bf8a66 0x2fc439e4013916e 0x21a479d8643155a)))))) (q (q (q (q (q (w 0x3a9445f883d1046 0x440c55586950ac6 0x3ae4299853510ba 0x22a426a8daa90bb) (w 0x223445f88c110d2 0x3ae4284885d2152 0x145401988f890bb 0x1e845088bc708ea)) (q (w 0x1f943f4877d0f0e 0x1a4c14484d50d7e 0x764017485f8ad2 0x22fc43488a910be) (w 0xf44001485f911a 0x3f4c5e385410066 0x1e1c3d08ca11422 0x1afc3f287e90efa))) (q (q (w 0x15a42b3828909aa 0x288426c87848067 0x14cc284885e87a3 0x3a9226cceb90a6a) (w 0x28f226cc4d91bb6 0x2f64032824905e6 0x26d43f9887b0f0e 0x2e2c43488a9180e)) (q (w 0x142444688bb1182 0x217426c8b551576 0x214c00986931d72 0x43bc75c4013916e) (w 0xc5c2488e2e85e7 0x196c0f38303063a 0x225c44982dd0dbe 0x2022181c6af005e)))) (q (q (q (w 0x20f443d89f50922 0x111426a88bb18ae 0x43fc01744d9917e 0x1c5a42ec2db048e) (w 0x20ec10f89f51262 0x1abc181844509b2 0x43c624430390ba 0x175c16e88510dbe)) (q (w 0xc0c879802f10b2 0x1424299853505e6 0x4032179cd3b1d72 0x2da2181c6990d36) (w 0x2f1c87885430102 0x1e1c4b687a11422 0x1f943ef87e90efa 0x20622284d50d7e))) (q (q (w 0x20441d89f5100d 0x12c38c4081888a 0x6c26a809d0d7e 0x111404090e51152) (w 0x2061098eb90a12 0x392c4fa90e51025 0x20426cc8df108e 0xa1c75c8509088a)) (q (w 0x4041248319063a 0x34ec75c810d0216 0x221a040c88d05e6 0x1bec3ef835f0a4a) (w 0x1f3c38787170f46 0x1714454883d043e 0xbcc75c85090d5a 0x111426c888d088a))))) (q (q (q (q (w 0x3ae4179888d0a12 0xc0c34044d99a76 0x168c2e2849520e2 0x136435686af1556) (w 0xbcc75c80810a7a 0x3e9c460408190a6 0x99a181c88d1152 0xe0c1468fbb1dd2)) (q (w 0x22a446088f50606 0x223469d8eb90a12 0x34ec1798081117e 0x2e8c7bd408190a6) (w 0x22da133c855107e 0xf4440440818102 0x3a6c62b887b0922 0x142441e88bb1152))) (q (q (w 0x14d43b4885d21e6 0xbce3578eb90a66 0x2344181cd87005d 0x14d47d782f31532) (w 0x1a543498eb90a66 0x2022179c56513be 0x21ec3c390e51442 0xb144cd89b50fe6)) (q (w 0xf4641e88c11152 0x57c12b80691699 0x3ae428483d089b3 0x4c04082f30d26) (w 0x2acc806853c87a3 0x3a942e2849520e2 0x214c1e886ad0d5e 0x20417985631d72)))) (q (w 0xe0c7d343d18026 0x2304446828d21f6 0x3ae42848ea51152 0x2041e8885305e6) (w 0x2044ef88bf0026 0x4e45e88b70026 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2804229396314603143186),(9,8486511200633676578936),(14,224855228514332),(19,213860246470686),(25,309516143314092372867127189563),(28,38459263454928991575813666726965389084352397631516),(35,4746653366171562852705984897826974),(42,959373384130699413),(44,129758010237125),(55,23576045938027306682605586),(65,1049465171914481850),(68,10330428913095199105044),(70,871594416043363449824990142472),(71,84627943612281336904228872),(79,64382716206256697879199880),(85,104575662488404121520398365),(89,209465488687166),(95,873801142920011931),(105,12986944728736788094997),(121,8154433744421065490568),(123,14094852773211955413023),(124,1058467972988494019),(136,9298194960917522522197),(138,16040845503),(144,8892249483967611764895),(155,9408816864274932793496),(158,136904768757913),(167,8338716546370672861347),(176,13208364209916567019555),(177,13208350699117684908079),(178,7121231435306416496776),(193,31132865449903300232421401),(198,1058450378587398298),(208,188022797180995),(213,9335110968720198623395),(216,1058459173606678686),(219,9298240000219713241181),(223,1148547113099509926),(237,106663903510679),(253,42207857223901415250879649441475706904),(255,111225344855152482161369129),(256,140200014897321),(268,1080969476504428716),(270,945862965659049147835735859294),(275,37782547861696455387914299),(280,95119232762004),(283,210023767457889),(286,767592343199653063989620260905),(287,15975132599651529965590),(288,76171219015830337924849850),(294,105561639608375),(307,569508639837073862774844276818),(309,948299853193923863182257569851),(313,1445691218473705497),(328,1711436583582310429),(329,2804193363119000879132),(330,3568288027937364153151315850284796706029928476),(332,112163139592379),(343,139103993340097),(344,139103993299137),(351,1148550411097694391),(355,63478344985927296229721284363619360796),(356,1720444883153936415),(357,1720444883153903647),(358,23576414949485369715179550),(376,112162736734356),(385,1148547111421722782),(388,309514329630070912962005499929),(389,96717644530288697490612249),(390,96717644530287597978984473),(401,15385147561309431832658),(406,119860593516741),(411,981900731069595851),(416,12544348966810664149065),(418,3099395315892465532956),(425,9187491977934755102866),(428,2892097),(429,139654083764327),(430,99135754595091017147949064),(449,76775977033006585518301337),(451,67103500542408131735937186),(456,1135039063399309484),(468,32342123319906909152313362),(471,7343049350197241128486661276581930),(478,67103463608385938268831900),(489,4021755034826965467164),(506,14094897809208430526543),(507,13208364209916567371849),(511,188023938105423),(513,114912388505794),(524,122608164495519),(525,34155733437280435375947804),(526,12987070831177568460873),(527,111225344864161332294426697),(528,616566683784301917618782527656),(530,29017208394613598349262876),(538,72241951834150564043260051),(549,6715299441656187068475),(550,26106028066),(556,119860996235427),(593,12765709898993914953754),(619,12986944728738130567197),(620,12654930335566297112601),(635,123709890928812),(639,139103993241788),(648,9408924967160610480281),(650,1585320401322909727),(651,1720444883556900943),(652,34156102471260893316792361),(656,1720444883556851791),(667,139653010940122),(669,15772303523),(675,594278926524863449971533774868),(677,8191345281055680168133),(679,72846451614928575923609761),(688,5111761502069724888019249667571816),(705,1121520016971964612),(706,15906341037),(710,8117553791811473039506),(742,70730646814520908402647144),(745,105565331120191),(750,12987079838375816536096),(753,16980517084),(754,120410819035293),(758,586854611315207362463256764573),(779,8191340772507713486999),(781,16980517037),(782,138554573168874),(783,1747412050193326098),(792,12765570287955625025562),(793,8855491120852919902333),(794,12986944728738600329247),(796,1751970081485447198),(797,96718677764131257345040425),(799,33854018603831621241389086),(806,1085495069048692899),(816,1144046262788374758),(817,11437553318590417354777),(823,6490997504984663010323348110950456),(825,12617867427),(828,1711436584387567645),(830,72846599242925462586622112),(844,1058472370363621544),(858,77077802650524625250238646),(866,1139543212782493849),(883,213859441066002),(884,213310356422684),(885,216058464321554),(886,216059135492124),(887,218257487577106),(888,220457182003228),(889,224855362748446),(890,229256563753020),(891,37783101309053563436679236),(892,12655029438400418193490),(894,3547457),(895,1544788004811014176),(896,140203907596471),(897,3252489),(898,279807698323500495343442468937),(899,2878034374362090684444),(900,217708402933788),(901,5111662454171237448989786793369698),(902,4132561623149539852316),(903,227055728476210),(904,9335110967619680190651),(905,1148549312391004318),(906,217708537167902),(907,441404446032314418),(909,8892199942722308874400),(911,3252501),(913,139104395944149),(916,12654934865557425012774),(917,3186971),(918,3219739),(919,10441334570166161858626),(921,2109625644049131889379999142412296),(923,1711436584052072507),(924,3186987),(925,2547993),(927,3449143),(929,1896085268621598742),(930,3547447),(931,3416379),(932,139104060407995),(933,3383639),(934,31132238202054700417024041),(938,70730351788226115544768659),(939,3383643),(940,405366852450582597),(941,2761029),(942,792320013149539043741066928153),(943,16711852233),(945,31435871780657390866972694),(947,3449161),(949,3187019),(950,3219787),(951,990912328840634522),(955,1878059875398467634),(957,1535780805556273184),(958,3449173),(959,3023189),(960,139101912703165),(961,29319919527916864939679769),(963,3449175),(965,3514711),(967,3416411),(968,229254751731762),(970,3514715),(971,7158192487895150117023),(976,3514721),(977,231453774987314),(979,3023207),(981,3449191),(982,3481959),(984,13245014476742516326422),(985,3416427),(986,3481963),(987,3219821),(988,8892393620597372362925),(990,1071985919098699949),(991,1540287703718445129),(992,13245271212161739063376),(995,3023201),(996,72846340934452039373889689),(997,1058466322244468931),(998,19647258443769187041361961),(999,235302065684530),(1000,136904701575369),(1001,136904701550793),(1002,11275616404),(1003,14295564435),(1004,71939757254721205549359317),(1005,76171182144862937689981130),(1006,8670969634170376544442),(1008,3416445),(1009,76171182144862936817508547),(1014,3137905),(1015,972894628239057046),(1030,103371791337882714293026871),(1035,819747501359702073),(1062,9187437915494820290696),(1101,1008926177526521949),(1114,1720444883825385569),(1136,112161730027669),(1137,136355549855849),(1138,8855473099851233566804),(1139,6715371514092491055158),(1140,864791195288543289),(1141,8121098343),(1142,986407079945732249),(1143,11342733460),(1144,117110941900953),(1145,1080969471806201911),(1146,72543814273095853050667111),(1147,215509513912350),(1150,68312389428000567644946627),(1151,68312389414486470093455506),(1152,1720444884026351671),(1153,106115624296602),(1154,9408897944465281007823),(1155,139104127639708),(1156,1540276157235519513),(1157,2761035),(1158,3383607),(1159,2804202360970796040210),(1160,1062978719374139562),(1161,13208377722364784074790),(1162,140203773485214),(1163,71032583247640519694049452),(1164,9335119983616034562203),(1165,8781708649255677542556),(1166,139101912670395),(1167,1139541013625012411),(1168,139103053766828),(1169,14698569890),(1170,990912328102068378),(1171,3468402263757861470228),(1172,1878051627853299732),(1173,15772475602),(1174,1148540515224240286),(1175,140202699612334),(1177,93695551328666912121307177),(1178,11437260579666835947545),(1179,999920078253678739),(1180,1531327233573691474),(1182,140203907596495),(1183,1148531167496462494),(1184,140201558532283),(1185,9334908288042316177562),(1186,986401580642582683),(1187,16980222155),(1188,8634112177563251892320),(1189,130305752391836),(1190,8670956114574864375954),(1191,131404995747998),(1192,1085496718316355754),(1193,132507192058014),(1194,1121523314097201315),(1195,1071985917487964323),(1196,13691789501),(1197,1144028117624897718),(1198,16711950489),(1199,3383655),(1200,16980476097),(1201,188023401308239),(1202,3137879),(1203,1544804498559189054),(1205,1711436584387829820),(1206,3383679),(1207,3416405),(1208,1013431976647631002),(1209,1085473625686220960),(1210,1720444883154198590),(1211,140202833617055),(1212,140200686084250),(1213,140203907670206),(1214,16711999657),(1215,8117540287063797637315),(1216,8670969634171383308442),(1217,1085473625820438688),(1218,227057674731582),(1219,136903694819497),(1221,13208440772759499882534),(1222,136905372639433),(1223,139104396091548),(1224,136905372786904),(1225,113262516822174),(1226,4686036011202611159105),(1227,140203236507855),(1228,8892375593004656287920),(1229,210015244525630),(1230,1148521271623344282),(1231,8781695141208057634985),(1232,106115422937238),(1233,140200686051478),(1234,16980345025),(1235,986392784549527699),(1236,12282150975),(1237,106389641527148871533731865),(1238,12953542820),(1239,16980517077),(1240,71334925383002021839847620),(1241,210562785624134),(1242,4685936918815662743614),(1243,1720480622986649694),(1244,1720444883153985591),(1245,230905831325788),(1246,140203907703006),(1247,3137917),(1248,210564866211932),(1249,12281241623),(1250,1720444884026400823),(1251,1720444883153936439),(1252,1071983720074371111),(1253,8120705079),(1254,1085473625820594345),(1255,9408924972110828871846),(1256,1148549312122568862),(1257,71939646596776409353797790),(1258,16980123796),(1259,8302007716801951219848),(1260,140202632290487),(1261,9408924972659309617328),(1262,139104060399809),(1264,139104395944129),(1265,8892375605649106927791),(1266,131954818482281),(1267,104466155413652),(1268,8560329682332281020552),(1269,5172583965429916604965661569212562),(1270,186926976696405),(1271,999920078253891738),(1272,11208515732),(1273,14228742341),(1275,16712081639),(1276,1396151622572630041),(1277,1080973873006846055),(1278,886437612311621278815126093862),(1280,111225344855152483302449200),(1281,111225344864161882050404425),(1282,11437274092115052650518),(1283,4612172460519162609684),(1284,210015244632161),(1285,9372026958920352137279),(1286,139103322202300),(1287,1071983718196240547),(1288,186923151433748),(1289,17114579055),(1290,67103500542403732950991004),(1291,1720444884228071518),(1292,140202632274095),(1293,186923151433796),(1294,8892393620597372223599),(1295,111225344864161882050142249),(1296,1540282755110592537),(1297,66525352886313),(1298,12986944728738600329241),(1299,732894659248564768110910160904),(1301,8120705049),(1302,8560311681679344820360),(1303,1139547609620979898),(1304,128658297348243),(1305,2810167),(1306,1071986469458731210),(1307,1724929240522702916),(1308,115758447698772828000542761),(1309,3137847),(1311,12987016787982040137801),(1312,108202919607636519910039593),(1313,8818602137952919707802),(1314,128658297208979),(1315,117110606168211),(1316,17114316911),(1317,13208377722364784074822),(1318,3121505),(1319,4612122919274463854624),(1320,209465488818270),(1321,4686036005156035477596),(1322,210564866080828),(1323,38387564232380474274357321),(1324,1616860993286922332),(1325,1720444884228038750),(1326,2892119),(1327,1711436585461702748),(1328,106389346379243693456040007),(1329,8121098313),(1330,1144042955796766823),(1331,12655038424156780027926),(1333,139104395690140),(1334,4685981958111276712009),(1335,1720444884026400827),(1336,3481969),(1337,1540287703718518857),(1338,210022760964158),(1339,8781695141208057520291),(1340,5152326321277028039691765195538526),(1341,9334912792741924946078),(1342,72544183289042124225577054),(1343,314469112581547973130385506374),(1344,33249297426094277888983113),(1345,140203907670238),(1346,71032767728592055201939643),(1347,38884219222964518018771058982474383419),(1348,14295728275),(1349,71032767724088454567911571),(1350,140203505017054),(1351,1711471770639106140),(1352,111225344855152482161532969),(1353,75263934175141929814270088),(1354,128656686538949),(1355,70730462473201304254800026),(1356,140201558548671),(1358,140202632208543),(1359,1148531167630713006),(1360,1148539964596166830),(1361,9408924972659376513193),(1362,140203705983151),(1363,140203907309743),(1364,71939646596765414036332702),(1365,16712081577),(1366,11437445232199628939305),(1367,72846562326918766200946864),(1368,104465886863513),(1369,106115154305177),(1371,116559239643282),(1372,111225787599529900138831945),(1373,9371950397727291424942),(1374,139103322218668),(1375,139103053717676),(1376,1076488965346123938),(1377,72846488539929276753395888),(1378,210015244181535),(1379,1891580569482674205),(1380,8121016393),(1381,1139532766281162962),(1382,128657827389637),(1383,131957302050973),(1384,1040435979809480854),(1385,14094177265709348806750),(1386,14094177263506634424379),(1387,127006345191593),(1388,1071985916682657955),(1389,37783101322573159686963280),(1390,309519166034519324153791078441),(1391,8892402627797768020144),(1392,119860995194963),(1393,122609372348567),(1394,8265010644215378722968),(1395,7969898771128894758983),(1397,1058450378654703779),(1398,1720444883825385566),(1399,1008928922883293336),(1400,9187528014428355731650),(1401,1724930339832782873),(1402,954846689523851287),(1403,1711436585126076507),(1404,9187383865151929393302),(1405,855787295844130979),(1406,7416352313939464470676),(1407,136904768561305),(1408,136902687924377),(1409,139104060186811),(1410,1540282753298620441),(1412,1067474620675244220),(1413,139101174481083),(1414,188574633525308),(1415,1085498367650930864),(1416,1148549312391266462),(1417,1711436585461702716),(1418,188025011920966),(1419,113263322398919),(1420,1067481766225600674),(1421,132507057873052),(1422,132507192090782),(1423,14056855885013754322969),(1424,106115624050843),(1425,1013423178809458849),(1426,986392784616775839),(1427,586854611130726405979208376492),(1428,7969898756287098986644),(1429,1062978720179642575),(1430,1085497268139319472),(1431,628944875251318076495273345182),(1432,202868419051582),(1433,614086269754247216448298090689),(1434,1035927981531652261),(1435,7969898756287098986646),(1436,1053937981793312933),(1437,15168348307),(1438,123159933067357),(1439,131957099831405),(1440,819747501359243321),(1441,14094401699),(1442,136347026006057),(1443,1071984270166769859),(1444,122607761547410),(1445,65289853509024612403929224),(1447,122605748281490),(1448,15772303555),(1449,15772328131),(1450,139653010940079),(1451,9372026984762097533151),(1452,1720444882952609847),(1453,126458804101314),(1454,127008828047506),(1455,15504007314),(1456,1004404981955256466),(1457,13355951675504417628234),(1458,115461271264297046370148446),(1459,1144019870682701883),(1461,122607761555607),(1462,7464521016093318549077749914148888),(1463,8338932739496235008195),(1464,8892402627248079315142),(1465,8670987650768714547362),(1466,8892402629444485013660),(1467,1071983718196175011),(1468,1076480721626194084),(1469,1540282754305286169),(1470,14295769245),(1471,72846562344929316084162736),(1472,96718677547955176495046704),(1473,8560293671679284551816),(1474,9150593986731625611357),(1475,8781713157803979694253),(1476,139653010899039),(1477,105565599555647),(1478,188022797328406),(1479,15034171487),(1480,1008926177526276180),(1481,15168397459),(1482,572011034853228594),(1483,38387010757986372278476850),(1484,14630527071),(1485,16711753881),(1486,139103993241793),(1487,16711852185),(1488,12752183319),(1490,38386272807148185243189276),(1491,11437553315291949621270),(1492,3137857),(1493,12654975394655268208713),(1494,8265136760400524181693),(1495,1932097572764876880),(1496,106663836426386),(1497,6490896017779829669019916712968252),(1498,96718234826099057001693225),(1499,911194599339529495447329448044),(1500,12175328514744127152194),(1501,14093884491596361588791),(1502,1085496718383702214),(1503,139103993036956),(1504,1004408832393609375),(1505,756688303973269527),(1506,1013430326977437892),(1507,188022797279254),(1508,1071986469458256035),(1509,136904701452441),(1510,131957099847791),(1511,115461271246285942704291899),(1512,1071986469458731178),(1513,9371810782839703584831),(1514,113262651236535),(1515,102266125508775),(1516,1540300898059329558),(1517,1540300897052254233),(1518,1085491219281748157),(1519,188022796804115),(1520,188022796754963),(1521,37782510954696408232845337),(1522,14130642861308592693273),(1523,14757683507487614107671),(1524,4888650045274046749079483991851178),(1525,986394981894971547),(1526,1720444884228071486),(1527,114859537981652103437107245),(1528,8458354135214176801463328211165234),(1529,954870333856481429),(1530,104465886994595),(1531,8781690634857772146863),(1532,990912328639266975),(1533,1022439721631121555),(1534,8634062630276407222431),(1535,1076489519061647518),(1536,93696436758871651297673241),(1537,1053954476615459010),(1538,117112149917858),(1539,1720444882952659003),(1540,2892123),(1541,188022797279302),(1542,126452360945775),(1543,131956831412335),(1544,12987408609945915736156),(1545,34155032438498081972142108),(1546,1540287703718371350),(1547,4564091872698069243798862196621464),(1548,71032583247640517277892755),(1549,13624737989),(1550,37783101313559912447180873),(1551,1711436585461309485),(1552,16711950549),(1553,9372026982013318463688),(1554,13624737991),(1555,1013430327178862740),(1556,14056842373115293614154),(1557,8892344074404938490016),(1558,14630772831),(1559,8892389116999288766630),(1560,9298154425778942984345),(1561,1148521271623344298),(1562,864791194214801465),(1563,8744810636617775857818),(1564,16711950537),(1565,104466155413658),(1566,8892344074404938457248),(1567,126457663250629),(1568,16980213949),(1569,138554371817629),(1570,14295728281),(1571,1008928924963709084),(1573,1040442028197167250),(1574,5152326321277028201845540499734598),(1575,1585355586030780508),(1576,4612172461069388365874),(1577,140202632290491),(1578,75264413961645524434567334),(1579,34155954870293305429237833),(1580,67707815756635976940814472),(1581,1612350796187099209),(1582,8486457137643985862808),(1583,314474553079800153585719148592),(1584,8892375584755768656008),(1585,140203907621071),(1586,1004406083547381919),(1587,72846488553452171605598395),(1588,869295345141883030),(1589,12987016787981905911881),(1590,140202833830078),(1591,186922681475101),(1592,1711436585125978189),(1593,104466222637083),(1594,7748737179928536761279703933476946),(1595,990912328840544404),(1596,71939794188730202393526444),(1597,5050909321196418182810300444950690),(1598,136904701575337),(1599,140203504943297),(1600,1148547110146531482),(1601,9372022455321329320094),(1602,71335294362929935181734050),(1603,1058450378587496602),(1604,1148521271623278762),(1605,15906611389),(1606,911158025127196119508502192169),(1607,1531292598890307604),(1608,1711436583985127484),(1609,210472778962622732014591377426),(1610,140203706032311),(1611,1445724207110955067),(1612,1035928530884771990),(1613,197367840686102),(1614,1148547112294277310),(1615,1062978719441445059),(1616,1531292599292960836),(1617,188022998654998),(1618,210015244476478),(1619,140203705983159),(1620,8892402629997261234383),(1621,188025011920918),(1623,869299193432563872),(1624,188022998655046),(1625,1540287703919845449),(1626,8892402627248079167657),(1627,10403119255),(1628,140203505017022),(1629,1062978720179380399),(1630,136905372663977),(1631,136905372737737),(1632,136904701649097),(1633,136904768757961),(1634,1585336894333091920),(1635,1062978718233223331),(1636,8154442768665032343698),(1637,1008927823371681944),(1638,102266259726501),(1639,140203504705711),(1640,932356736383549611),(1641,210015244632155),(1642,130305551278274),(1643,995399983804268701),(1644,116562393858200),(1645,9408695262137526976658),(1646,986404880788152472),(1647,8892393620597372362921),(1648,140203236270255),(1649,140202632290463),(1650,58488567355925535639224927048329166878),(1651,8781695141208057569449),(1652,932350688801276086),(1653,16980467932),(1654,139104395952315),(1655,139104395993275),(1656,1878054926186668067),(1657,122608969900226),(1658,70125372288515545213763736),(1659,14316384837784073633851),(1660,15906472100),(1661,13691756731),(1662,13691740324),(1663,4169446102449645043785),(1664,139100973129898),(1665,8892402629997260972201),(1666,70126184012814281074090120),(1667,990910679573217433),(1668,57430913249739798144680103),(1669,29621708125840470060711961),(1670,1139534415682822330),(1671,130307363242181),(1672,8117553787416043864223),(1673,616565172442537440597081776296),(1674,37783101309059611555962953),(1675,990912328102273171),(1676,11879686292),(1677,14020088508102268952661),(1678,33249297426094277889007689),(1679,197370860912737),(1680,74961665934850261261656211),(1681,986391685037899923),(1682,126459072594119),(1683,116559239643287),(1684,14020507397294648033377),(1685,12215083159),(1686,131405465313438),(1687,1711436585125814331),(1688,15168397507),(1689,5152207464826607339253062608076954),(1690,1071985919097937995),(1691,63145348102836858871132214381618356306),(1692,1540300898462031945),(1693,16980336833),(1694,1544804497686536247),(1696,139104396075228),(1697,14093884482799194873911),(1699,210562785648662),(1700,94569275646117),(1701,1711436585126076501),(1702,5152301555826043564605080792662142),(1703,140200686051494),(1704,116559441059992),(1705,140203706032315),(1706,1148550411902787771),(1707,959377232891216025),(1708,104465886945443),(1709,8781713157805590405283),(1710,990909029500002451),(1711,11476992165),(1712,14295531673),(1713,16711950360),(1714,4685909895567825682454),(1715,140200283398310),(1716,1067474622017478829),(1717,12987079853770187432016),(1718,499733),(1719,1720475673036841054),(1720,139102986444987),(1721,103372529658063901541802006),(1722,8560262141533687939208),(1723,8560194570494699421849),(1724,8560194570494699405465),(1725,140201558532279),(1726,8560329705972787765414),(1727,70726772642437623360168009),(1728,70125667485961969869537416),(1729,574473699432992604957456220296),(1730,92366024007753),(1732,140203504943311),(1733,140203504623791),(1734,255045270243739620958341095474),(1735,104465886994601),(1737,131956429430987),(1738,9298167940976408666268),(1739,623994323614149800849548394705),(1740,96718677692073663307112473),(1741,102265051635863),(1742,1135030266232471725),(1743,67103463608383188885553298),(1744,7084410014100092207255),(1745,4612172461069723934770),(1746,1053963822665654466),(1747,8670956116225205797063),(1748,68623971425746554798507030023783464990),(1749,4686035996358868475963),(1750,4686036004055584088123),(1751,123710025195694),(1752,1044962118485696648),(1753,4686036005156035239995),(1754,873787398823288983),(1755,11437553315291882373142),(1756,8523323606392395554974),(1757,5111716931694100839933007115747475),(1758,8892393607402762928297),(1759,8892235963821471350937),(1760,122609372487854),(1761,1085497266528575663),(1762,986400481130938538),(1763,1711436585126027349),(1764,1148544913472209071),(1765,107212988154007),(1766,7600959387705820774551),(1767,9187550532427431878822),(1768,139103053766821),(1769,986405430141468826),(1770,119860459299015),(1771,108202661326181395658629161),(1772,16980353243),(1773,16980467931),(1774,860289794953273506),(1775,71939794188730202729169068),(1776,71335294344902343740719266),(1777,10201538625),(1778,14093884489946221781047),(1779,1148540515224379579),(1780,100616589590675),(1781,136355549855865),(1782,16108011641),(1783,76473229060259465408258235),(1784,9335052420823920246940),(1785,12617752729),(1786,130304745775252),(1787,15906218132),(1788,9298154414233064259756),(1789,9298154414233064259749),(1790,66527433334839),(1791,14057499976735543779422),(1792,1067477920552427668),(1793,8818471513222290849942),(1794,9408767323580996501654),(1795,17114316895),(1796,1148540515224502446),(1797,16979959956),(1798,117108794171545),(1799,117112149713044),(1800,121510733455532),(1801,9408884439712907468966),(1802,1085494517682479270),(1803,8892389109851255054537),(1804,4021732516828828614684),(1805,9150593986731289845845),(1806,126455112474729),(1807,1139532216055341243),(1808,72544330885518759822844067),(1809,140203236245679),(1810,1085495068377850032),(1811,1148541613863608494),(1812,1148550408681480350),(1813,12617851043),(1814,96718234970215894479085593),(1815,8265010643664616276120),(1816,16711999689),(1817,139103053717693),(1818,16980476117),(1819,873798944366461074),(1820,136904768659657),(1821,136903493492905),(1822,1121528264047001753),(1823,120410684801186),(1824,71939757254709658328064167),(1825,8781708641010212880551),(1826,8670969634171584471212),(1827,127005875314838),(1828,140203706032287),(1830,1148548761762881719),(1831,614085967153767335131318763668),(1832,140203236188335),(1833,1080961229026295973),(1834,71939646596776409353871518),(1835,1878069771338784859),(1836,92370051023005),(1837,7822176181060891746450),(1838,1212477),(1839,1711471770639016027),(1840,1085498367650693201),(1841,8560329705972250779814),(1842,1085494518957400233),(1843,869298094726373530),(1844,113262516986039),(1845,1067474622420263060),(1846,140203706294479),(1847,9408879922918737649830),(1848,8117526774614708134039),(1849,1148531167496429742),(1850,126455112474680),(1851,140203907334319),(1852,140202632396983),(1853,70125519893996081396629640),(1854,103365704229012),(1855,574472490285780533497394913416),(1856,8634067138824910708890),(1857,8892371081156141301896),(1858,102815747006615),(1859,72846562340430665466994858),(1860,8781708649257825427661),(1861,8892344075504651509961),(1862,596759038729620420015468937384),(1863,113262651236539),(1864,76775423657688928290668648),(1865,15033426015),(1866,15168397525),(1867,17047486559),(1868,623996742056138886410910236740),(1869,123159530414173),(1870,15503868067),(1871,2031720),(1872,2031849),(1873,1144050659827318879),(1874,15705358435),(1875,8634062631925674623125),(1876,8338770589565932830883),(1877,7748506298356499398804),(1878,14094393462683536973886),(1879,1040455773703495846),(1880,1144052858850607199),(1881,112162736808099),(1882,128658296529007),(1883,13208922725546103660648),(1884,1121522765952409786),(1885,108207716346633461786214464),(1886,8707921659767035486354),(1887,230905965428798),(1888,986392784549527711),(1889,573073725256696534730854477771396667465826),(1890,13691789476),(1891,1053968770869780564),(1892,131955623329875),(1893,869289847181066376),(1894,69521241339020269149429909),(1895,106664239079570),(1896,990912328102305951),(1897,8892393607403165802672),(1898,102265185853589),(1899,15385719596536963793082),(1900,1062978719843868847),(1902,8080601750274177351850),(1903,1148531167496462510),(1904,2535581007550282500193285631868969),(1905,9372026982006338330733),(1906,1135019818925662394),(1907,8523323606392731099294),(1908,138554573144173),(1909,314474552489441271388800622617),(1910,105564391481393),(1911,13691789460),(1912,1711499815500619836),(1913,954863737457901720),(1914,9408830389920309264546),(1915,13208377722364716572713),(1916,986394983572717723),(1917,8117553791814291906722),(1918,5152326321277028174817347142221918),(1919,70730351792736862400528581),(1920,112163139387540),(1921,8855473085557985108026),(1922,8117553783566612283539),(1923,589330491430671611160809824443),(1924,117111008805013),(1925,8117540287063797547170),(1926,106663500767381),(1927,1711473424000327772),(1928,8670969634721742938274),(1929,100065759666233),(1930,1891617409095147612),(1931,129206710714514),(1932,124259109716130),(1933,4787230566592168089354169201442962),(1934,108208159095515029616263292),(1935,14832402589),(1936,123709890977964),(1937,1148547111421747358),(1938,42207857228854686786719678552132247725),(1939,8080592745273945858196),(1940,72846488553450519318053022),(1941,1058470717337813140),(1942,8707921672961711890605),(1943,8707709976289488486569),(1944,9408897930169482076306),(1945,104466222637219),(1946,71939388288306286689861830),(1947,5172628539734807906794770336891055),(1948,1080992568865448047),(1950,105565600006207),(1951,70730757621106484413374650),(1952,115461271264300344905031774),(1953,115461049885357062149365854),(1954,1531327233573691443),(1955,8191340772507579359426),(1956,102263104725047),(1957,116558635663509),(1958,1720477324451766366),(1959,1085480772847411358),(1960,122608030015637),(1961,7600932361161931997330),(1962,115461049858335464385142890),(1963,589330793994154389098380648603),(1964,8117553796212875280533),(1965,1720514703014764603),(1966,14094321384196227981422),(1967,8892393622247377756318),(1968,72846082657525255842046111),(1969,7084387493899240202298),(1970,94569275605140),(1971,131407344656581),(1972,12617883817),(1973,12953542831),(1974,105561237291063),(1975,105565331071080),(1976,11611218068),(1977,112162870960284),(1978,71939794188732401953521810),(1979,9408902456310104449197),(1980,8302025745497400500383),(1982,115461271246282647860666462),(1983,38387010703933830901194777),(1984,1720514708115996782),(1985,8707921675710759395486),(1986,7707939640688934316813390674108518),(1987,12214296627),(1988,7822284278442500808763),(1989,1540282755311919129),(1990,31132459540458438559776791),(1991,71939609590682877617750162),(1993,111228259710937055728861288),(1994,8855301946572114747451),(1996,103371644034197779305365586),(1997,855784546259722390),(1998,103371643980144688172253238),(1999,13208332681418627276841),(2000,986400480124199067),(2001,103371643899063402742136914),(2002,886434589628002243432791425120),(2004,139652204838995),(2005,8781690634857772048547),(2006,8486367067297953923135),(2008,1080994218401947820),(2009,106663500800151),(2010,1013430876733325465),(2011,1085496716369977517),(2012,1148550410829045951),(2013,14094393464882962882654),(2014,9298194964223439454301),(2015,138544975421525),(2016,8486367065097252626491),(2017,1058463024514875541),(2018,14094237844),(2019,4888635188179817628680421824077960),(2020,127006345191599),(2021,8117553799512148492474),(2022,71335294344902343942168731),(2023,1085497267535339696),(2024,1711491017931202620),(2025,1540287703718469705),(2026,103370241811373925016797239),(2027,855787295844196525),(2028,115461787800179096952422494),(2029,131949919068267),(2030,8265096208206829166646),(2031,13422616647),(2032,60450349732858667509465170),(2033,9372026984762365960366),(2034,8486358058452586397858),(2035,7822176181061160206482),(2036,9187491980684071444640),(2037,837756402512593042),(2038,102265185853586),(2039,8228243272802927886523),(2040,767592344971126034494074978376),(2041,12987588745134716190793),(2042,9187564044324886380741),(2043,9187528014428355788997),(2044,1878139595965022300),(2045,1724984222882439260),(2046,8265096218101628436561),(2047,8154447284909244899501),(2048,16980213924),(2049,67103463590368790980288686),(2050,8633923006041897058458),(2051,986399931912011934),(2052,74961665948361060815274180),(2053,71335294317890093301997764),(2055,227057674862654),(2056,139103120875733),(2057,9298158932676165722259),(2058,8191345281054673428652),(2059,15168397474),(2060,4686036005156035461182),(2061,42207857228854686786719678551863623843),(2062,140203907571919),(2063,940910600448620948668271771720),(2064,72241656596165144261968018),(2065,12550774948),(2066,999919528095088794),(2067,986405430275440794),(2068,14094393464882962882622),(2069,103365100150937),(2070,873798943896707223),(2071,986405429872984217),(2072,1747465381138309164),(2073,3137899),(2074,990912328840544403),(2075,8634112156673470488634),(2076,756688308402659385),(2077,113262651170966),(2078,140203505017057),(2079,105563922063512),(2080,1908857),(2081,113262516879515),(2082,8892389117548641870029),(2083,71335294313369449834848418),(2084,8560262138234816569415),(2085,1058466322647072955),(2086,139104060408012),(2087,1085496715363328169),(2088,71335294344911689656664234),(2089,121509726486677),(2090,8707921669113622519971),(2091,129206911778965),(2092,8892344059559652171935),(2093,631425590553520425547173478559),(2094,1071985918628880557),(2095,1013416031648350361),(2096,8892393622246639665310),(2097,14832599197),(2098,12550774953),(2099,1085479673335890089),(2100,15436677241),(2101,5030621959832351089438170851983560),(2102,16980517089),(2103,954852741670437013),(2105,71335220530913798463791306),(2106,846779546028302490),(2107,71335294313368899072360613),(2108,8892389109850718036131),(2109,990909030104375449),(2110,1319069),(2111,9187514498682141212858),(2112,67103500542409780936261790),(2113,1139540462929666235),(2114,8670956106328527184019),(2115,71032472450065443151257762),(2116,1139541013625004219),(2117,66499000712091072300875962),(2118,16980336853),(2120,140203706294491),(2121,106663500783765),(2122,1148547112294138030),(2123,14020534418896909189245),(2124,1148548761561604255),(2125,67103500542409780936302778),(2126,8781708631663558746258),(2127,869299193499607193),(2128,1053968771877265570),(2129,11437846116895210397755),(2130,67103500542409232119693461),(2131,140203705950383),(2132,16980517083),(2133,1540357530625753161),(2134,986405429537210516),(2135,1540357530626621534),(2136,8191349784655307579546),(2137,6937351674980158240907821528309785),(2138,113261375922331),(2139,1148548761762930863),(2140,1148550411030372527),(2141,1878129702909657138),(2142,114856808165305007630811195),(2143,7121298999746791547040),(2144,1148548761762652315),(2145,972882533544042632),(2146,623993719557086362710129983644),(2147,927845989125308569),(2148,623994324130717185557332091084),(2149,1148549310444986551),(2150,1148549311518851255),(2151,8781708649257691111597),(2152,1080995317913796767),(2153,1148548761762848927),(2154,1148548761762848943),(2155,5172640919135237649581518840619194),(2156,1076488967493869762),(2157,76171182144862937354559699),(2158,71032583247640519693844639),(2159,1080994217730908366),(2160,9371999948312939389012),(2161,139653682085999),(2162,136905372541081),(2163,16711753897),(2164,1121519466746282136),(2166,8634031051746929598548),(2167,1148550411097694401),(2168,103372529342778942411227218),(2171,66499000599473590805627027),(2172,76774169107951826363990101),(2173,8855337945131960262750),(2174,8671005658019257573551),(2175,140200484659367),(2176,140203907276975),(2178,16712081609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fd40ed892316a1 0x222040cd8f0492 0x46c12989f90e76 0x65c0f1817c8113) (w 0x3ee4370428d8336 0x87c5cb42f3a1de 0x1ab42e290f887a3 0x223475c852b0a12)) (q (w 0x23041e8883c8a4b 0x3ae429588c08d03 0x92c0328bc68df7 0xa24778808103de) (w 0x1fcc3c38869005e 0x22fc5e787f10fc2 0x142429286810df6 0x3ae429585290a5a))) (q (q (w 0x3c6a040c88d088a 0x2c41e869902a2 0x17e401880390962 0x674377872b0e72) (w 0x2fbc13887090dd2 0x1fc464f87e10e8e 0x137426f85fd0fe6 0x36b415e8c070986)) (q (w 0x22fc46082891b56 0x159c2b48ea510d2 0x111404085630d2a 0x14a42968509093a) (w 0xe675c852b111a 0x1b643f98f870f45 0x11a040c44516ce 0x3ae4296895d19ba)))) (q (q (q (w 0x1b2c620894719d6 0x230479c808109ca 0x42a42728ceb1d4a 0x14ac284888d0072) (w 0x36da01cc8b71d72 0x11e349847d0b02 0x2d6201cc03910a5 0x21ec41e8fd312ca)) (q (w 0x9c64ac831e8103 0x14ac28480811181 0x2c3a040ceb9197e 0x153c18f8959208a) (w 0xba23ec20b0c8e 0x2f54123854d195e 0x20444644dd8d5e 0x3ae4296852909ba))) (q (q (w 0x11f475282668103 0x223c01788cb088a 0x137429585090102 0x20675c852d0a52) (w 0x11c2c4806d1f19 0x1cfc3c387ab02be 0x15a43f9882306b6 0x1acc2d183d116b2)) (q (w 0x11e222848b130e 0x111402390fb07a1 0x764460883d111a 0x1424040802f116e) (w 0x14b429484dd0a56 0x3b7c37040479d72 0x2a9c80e8e09154e 0x99e2ba8d308103))))) (q (q (q (q (w 0x1b4415c862715b1 0x1d0c3ce43d18daa 0x13c448e8a6a88fb 0xe4226fcced09de) (w 0x1d645b145259b3a 0x22ec45c8b3f1572 0xe4413d85f68a9b 0x248c77a84c11b3a)) (q (w 0x32741e0865912ae 0xf0c2fd454f8a66 0x196c0d98f310aea 0x16061e190028acf) (w 0x1626014853520b6 0x3202340c0c3031a 0xbc2b3c567018a 0x153c4a086810d67))) (q (q (w 0xbc17486808a9f 0x1bee84186c68db3 0x1f0238cca311725 0x18a42118c5b0b4e) (w 0x45e08b85428e57 0x1ce629a82e90dc1 0x1cee46f8eb11bc9 0x1d0e2118c130ced)) (q (w 0xba3a3cc3b0371 0x1a062b38c9d0d02 0x287a140c4af0501 0x29942d48ef70f4e) (w 0x234c424882f1dc6 0x1da643a88df11b2 0x40123d3c3230fe1 0x2f480247c19e96)))) (q (q (q (w 0x2182428ccfb004a 0x14d482d485d8e56 0x237e133800a90bf 0x23e634e82671c7d) (w 0x12247dcb6f0a79 0x8b204bc053012e 0x9d41dd8931a0a6 0x115c48b90130982)) (q (w 0xeec67d4917818a 0x8ac79290769277 0x38ac14180bd120e 0x25a60da82a31a02) (w 0x1af43ef896d046d 0x320c5758287117e 0x189c5ab84bd0186 0x17f41c883e112ae))) (q (q (w 0x54c21090771b8a 0x25a445481b502a2 0xe4634f801311f2 0x12c4548a07117d) (w 0x17f41158287045e 0x25a41c8901b111a 0xe4634f801311f2 0x24843a48615164d)) (q (w 0x22da4b4c2a3210e 0x439c45f88c111ea 0x55c0e88d2291eb 0x87487849899abe) (w 0x1de4284896d0e96 0x12c1dd8a110982 0x111434d822f19fa 0x38f445f898909aa)))))) (q (q (q (q (q (w 0x223406288f50842 0x15dc4b488a90016 0x4c1c8869b0aea 0x376c2a743918d3e) (w 0xe4634f80130722 0x1086439873b108d 0x153e32381b31d0d 0x1cee02980710091)) (q (w 0x115c0248b6b1b75 0x106448b4969818a 0x1cec4b482291a46 0x245e06284570056) (w 0x25b43f286bf0841 0x108650887790efa 0x20dc44b8a551371 0x277e44588631132))) (q (q (w 0x922493c445124d 0x91a4fac2e300ee 0x3ca43458275030a 0x3c1458e85c71916) (w 0x3141e084c1080a 0x92a4ffc9f5005e 0x17ac786868b030a 0x15d44ff8d23045a)) (q (w 0x13042028b1d0b8e 0xbc062869b0782 0x9d412449ff93ea 0x8bc6458f0d0bee) (w 0x3c141e089ff0456 0x27d458e8575005e 0x27d417090fc93eb 0x1a6c34f80130016)))) (q (q (q (w 0x331445449f58aea 0x18f40138773084e 0x1d2c3cd90f11f46 0x28441fe877912de) (w 0x9e2228421124e 0x94c4c287250115 0x20dc57a88050582 0x142401388631132)) (q (w 0xeec80584c10986 0xa1c00683c90c22 0x12c1bc8437072e 0x1254115828d19fa) (w 0x3b439d891712d2 0x413c34d866d0056 0x237c06285c70d62 0xe4485488f913ea))) (q (q (w 0x22fa006c69f0026 0x11145e387850646 0x158c114804900ca 0x1b43fe408b8d36) (w 0x1d2c8788bc717b6 0xde450880270ef2 0x8bc04b80190096 0x277c222808b051a)) (q (w 0x130c1e48509050e 0x3c14825901304fe 0x1a6c336800d05ee 0x237c06285c70d62) (w 0xe4485488f913ea 0x3712006c69f0026 0x2d540d984c10776 0x413c46f80c5001a))))) (q (q (q (q (w 0x1a6c1c8869f0026 0x24ec260400d91f2 0x1b6062869b1516 0xd7c3bc874b1f45) (w 0x9c22289271422 0xf2468b84c313be 0xa1c67d8a850096 0x1cec20c810d17f6)) (q (w 0x1424062869b01da 0x322c746402780da 0x3c1461d827f080a 0x1b406282f7005e) (w 0x237c3368027163a 0x23e434d800d0d32 0xe4434f80132152 0x23e446f806d16aa))) (q (q (w 0x33ea006c69f0026 0xbc061828320f2 0x6d42a78e870c8a 0x20400640278aee) (w 0x1a7c0098391004e 0x12e447d800a801b 0xfac1f080c31246 0x248442890050e92)) (q (w 0x4c151822b02aa 0x357c67e408b8d3e 0x25e80282830046 0x17321c8cf390dad) (w 0x22ec46088230b52 0x12b434e4397916e 0x8ac0ab81d30e92 0xa8c006808b012e)))) (q (q (q (w 0x22e5c9869f0026 0x1fcc04bc787215d 0xae4210c6d707fb 0x2ce40fd8d011e72) (w 0x14245aa838300fe 0x248480290151e96 0xa8c115822d02aa 0x22c2bc869f0026)) (q (w 0x25b481441fb801a 0x12c50887791182 0x1d24261869b1f8a 0xae4446815703a6) (w 0xa8c1158d5f1a02 0x7ec34f80130116 0x144c10e408b801a 0x357c114828283f7))) (q (q (w 0x1f5471e8d27196e 0x1da446543839932 0x1aec3ef896d03f6 0x23d41c188bf09aa) (w 0x22c77488a9111a 0x22e006869f0026 0x234a0fdce930721 0x7ec46588d91496)) (q (w 0x1e243c387ad0fe6 0x10542d1835708f2 0x19404983e70d62 0xf8415c8e690966) (w 0x3404141824b0e92 0x50409f89211b8a 0x8b42218cdd02a6 0x343308b430456))))))) (q (q (q (q (q (q (w 0x22c34f80130546 0x24840a9822a83f7 0x38ac0fd83968707 0x3434f80130546) (w 0x352c45f408b8116 0x144c36887f10fc2 0x22344608ee91e72 0x22e006808b1152)) (q (w 0xa8c3658dd10455 0x22fc6bf887a83f7 0x22ec1c8c8b71152 0xa1465b8b010c7b) (w 0x4c172824903f6 0x71481146d78d3e 0xb946c786d70372 0x1e0a36bc69f0026))) (q (q (w 0x20245b1854d07f2 0x1f9c2488a710f6a 0x135436186f7130e 0x20f445f88b90722) (w 0x22dc43488a91176 0x1bba1c8c4451dd2 0x405400543f98446 0x127414383908a9b)) (q (w 0x3434f801303f6 0x4cc57c863c8723 0x840618d2b1e96 0x8b40aa8851200a) (w 0x7ec36b83910456 0x3434f80130116 0x1b0e1728d588c7b 0x223431e8e2b0722)))) (q (q (q (w 0xe46045869f0026 0x15822a3c54711ad 0x1e404986b10b46 0x1f540bd803d0052) (w 0x359c1c8800d03f6 0x4c04582e50492 0x101c83945618d3e 0x12b40498e4d0d62)) (q (w 0x33f462e85330766 0x27c44f5869d050a 0x240a2813f028e 0x359c1248561000a) (w 0x22c0fd861d05ca 0xe44006869f0026 0x22e42d48ee08117 0x22dc4348823117e))) (q (q (w 0x3bdc26a8a588ac3 0x20f441188bf1172 0x4c0fd88b71152 0x22c1c8800d0d3e) (w 0x2822045c88d1176 0x22fc87184d50f4e 0x111475288a91182 0x3604590a9001a)) (q (w 0x320fdc739005d 0x22c34f80130102 0x351c576400d911a 0xe461e089248117) (w 0x18f60068d3b117d 0xd6e460835b1411 0x1354508877912da 0xa5c116804b0c7a))))) (q (q (q (q (w 0x2234454869f0026 0x394a31ec8b7001a 0x1ab47b58317031e 0x26b414b863d05aa) (w 0x18f6006869f0026 0x2aac0ab8613208d 0x1b5e14b89ad004e 0x1de44b690e3046d)) (q (w 0x1b5c45f84d51422 0x8b4025863d13c2 0x3434f8013052e 0x9f211bc88d1152) (w 0xb5455586d79abe 0x18f44d68297046e 0x36006869f0026 0x1bea11bc2811e59))) (q (q (w 0x295410e4281a112 0x1bbe1708d8e8c7b 0x208c50b87ed1919 0x22a445d88b910f6) (w 0x1da6434872593ca 0x1dce1d0832f1b01 0x12ea3d3c147049d 0x21f23fec4c11b4a)) (q (w 0x27ec46288250b6a 0x226619c84be90a3 0x237e12589930491 0x218c4028253106d) (w 0xe841f1843e91eb 0xa1c37a48f98746 0x23ee83a82828deb 0x2b4a48bcf851191)))) (q (q (q (w 0x5ac0cc49259476 0x223a4b4c2091277 0x37fc35d4985a1c2 0x8400f862493bf) (w 0x82c16b8ae493c3 0x1a745188e5a93d7 0x158445d49f18faa 0x123c09745619dd2)) (q (w 0x251c2ae85571ef2 0x35c4153891d07ce 0x1bee2728a0d0df6 0x2c4fac145048d) (w 0x30ec8098f21202a 0x27ee06182e3050a 0x27fe2ac83db152d 0x1606014802b0b01))) (q (q (w 0x404c503c18d0015 0xa0a506c5810186 0x12ec688894d1c42 0x160406189371da2) (w 0x2c67d8d22929b 0x14ec514c1ad142f 0x253486d84e31e42 0x3437d8581141a)) (q (w 0x19a601580290cd2 0x253606189ff1ef1 0x25b475d8f391389 0x27163f287df0f56) (w 0x2c339c6730505 0x24dc7bc8a97076e 0x3bc435d82870986 0x19a459f88c1138a)))))) (q (q (q (q (q (w 0x27ec061883d117e 0x281a334c00d0df6 0xf0473449fb9cd2 0x2c06290130982) (w 0x4f24ffc2670a76 0x91c0b38cdd0ba2 0x281e22b800b001a 0x28f61438e2b0ba1)) (q (w 0x1f8466e86bd027a 0x189c46086d30fe2 0xf0475e85fb0bfa 0x6d450382b91cd2) (w 0x27fc34d84570016 0x3437d88bf04ce 0x9244ae8cb693ff 0x292e4288eb6940f))) (q (q (w 0x3419c8a070981 0x2c0a38246940f 0x1a744ff8a45140e 0x12e48038578940f) (w 0x1aec14384c31686 0x1b4c3f887e11de2 0x1a7450382b905c2 0x3ce477488bf0cd2)) (q (w 0x27fc00686fb1182 0x214433889fc940f 0x5640b387ab14e2 0x3bc475487e50fce) (w 0x6a413e828703a2 0x3cd420b842b004a 0x3ce425e80bd1ea6 0x11541b984570d36)))) (q (q (q (w 0x27d64fa82848857 0x27d425b84ad0855 0x4f451e8ef08857 0x1b4c3f88cdd0fc2) (w 0x115c005842b0572 0x230479c8a0708aa 0x19a44ff86611dd2 0x10ae00686fb117e)) (q (w 0x1f6c3e5902106e9 0xf0c07c84e306aa 0x1a721aac00b0aea 0x1b629d835500da) (w 0x1f7c4b6824d0da5 0x3af42fe88c10d7a 0x2bac25b8627050e 0x115c22a818d15b2))) (q (q (w 0x388425b88fa8cc3 0x198464182f70bf6 0x115422b800b036a 0x20f445f806d0d36) (w 0x1a740a190a080db 0xe5a330c4b90456 0x130c33089231c56 0x271477886bb050e)) (q (w 0x20f40368ee91182 0x3437d88bf0856 0xa5c575406d8cd2 0xe5e49b80f90016) (w 0x4b4215cf4b0459 0x255c13b84070aba 0xb4401783c1097a 0x3e4005839705a6))))) (q (q (q (q (w 0xe5e006806d126e 0x42145758fff06a9 0x406446046619e42 0x43242fe86270cd3) (w 0xd524e2c2b91e4a 0xbc4e2869b0aee 0x421433082d305a2 0x130c2718f210532)) (q (w 0x3437d8397117e 0x32dc25d435580da 0x8b40a887c0872f 0xd544d6829702aa) (w 0x1b6006806d12ba 0x1b41aac5d10d59 0x99c25989fa80db 0x1b4294869d1726))) (q (q (w 0x169c77e4661801a 0x1f06465888711b2 0x198454285771df5 0x1b429482671cd2) (w 0x1eac5254661801a 0x39a47dd87f31b1e 0x142433087c1005e 0x34036852d0a52)) (q (w 0x1e1c5108d628cc3 0x111441e821d0fe6 0x1984006888d1182 0x30ea10ec06d0a12) (w 0xa1c47d46619cd2 0x22fc46086610c7a 0x12a42728f21005e 0x14a4284821d0986)))) (q (q (q (w 0x876006806d0a5a 0xba06fc0df063d 0x14b410e863d9ed6 0x1b6006806d0a52) (w 0xe601c804710a5 0x1532023c00d00da 0x1b649b81af034a 0x40fc09780e104fd)) (q (w 0x154454b412f8aba 0x2aac023421d8872 0x154603682848a9b 0x19aa330cf212029) (w 0x9f23e0c02b141a 0x73610a81c3039a 0x155a2f6c5ed1635 0x2a097c12f091e))) (q (q (w 0x50c4f849c59b76 0x344c66e8c5d0d3a 0x8524f8c00d12ba 0x33ec3468c67210e) (w 0x17b601390450bda 0xa84790894b1ef1 0x9fc61d82850d1a 0x3f9a4a5c0c3039a)) (q (w 0x123c3aa8cfd02a6 0x157c27184e71e42 0xac4a580ff0aba 0x27d60e98cfc9297) (w 0x4bc34684e31e42 0x17b44a582f7039a 0x252e6af822a8bdb 0xbc67d80c30506)))))))) (q (q (q (q (q (q (q (w 0x1ab42f684390866 0x11c2a689f11b5e 0x421479045ed801a 0x1f2c2ae8cfb0016) (w 0x19ac07f8027208a 0x19fc01587c106ea 0x33f233dc67b00b2 0x4bc2718cfb0dae)) (q (w 0x17b433f867b05ee 0x33bc6d786ad13e2 0x4be2a68047001a 0x17b656c87cb0015) (w 0xa1233dccb70509 0x17b233fcb1b017a 0x41147fa8285018a 0x26fc35e45ed8366))) (q (q (w 0x1f066c288b68daf 0x19fc4fdc87b0b9a 0x3534347868703c2 0x252e4a5827c8cff) (w 0x33ec21c813d0cfd 0x3a4233fc00d1296 0x3433f85a30bda 0x37122f6c02d06ea)) (q (w 0x19fe587868913ea 0x9c8228575142d 0xf8425e40278a9e 0x153e67d82771916) (w 0x9c4fac5a31d21 0x17b40f581e50cfe 0x34097854d13e2 0x27ec6a64027808e)))) (q (q (q (w 0x9c32389f5027a 0x342a6812f13e2 0x3f1c65e4027808e 0x20f47cf8822825f) (w 0x15363d5887b116e 0x3d2a2f6c7c110f5 0xa5c4818319025a 0x2a4c2e3801a8cff)) (q (w 0x171c097413d827a 0x647a582831abe 0x8b433f82cf027a 0x11c01389ad052e) (w 0x9e0068039001a 0x253201ccfd51065 0x9a023c52d01fe 0xe6a013c00d1872))) (q (q (w 0x1bbc017412f8812 0x19fe2e58d76827b 0x1f9450f8a5f104d 0x5542f6854d0f8a) (w 0x138c79088bb19fa 0x305c43488bf0986 0x10342038ea51dd2 0x314c4ae89410cb2)) (q (w 0x189c63682e905ca 0x14ac75c86fb0dba 0x3ae4040800d004e 0x30e400680270a56) (w 0x10442ce4027801a 0x10242cc44118b36 0x255400547c1881a 0x34b42cc482786e2))))) (q (q (q (q (w 0x3a4c605494d8b3a 0x1a724f8c88d1182 0x24da4fac9211ffe 0x15bc5af875509de) (w 0x1b347e684bc93f7 0x185638886150776 0x166c33380291dcd 0x1a7422a800b02d2)) (q (w 0x9c2e089370c2a 0x241c0d682368e23 0x13bc48e892109e2 0x27ec4fa8710846f) (w 0x3f6c4604711804e 0x5d412349fb9172 0x3e3c0a28ec093fb 0x1b468049ff8b42))) (q (q (w 0x2c4ff8a078cce 0x24dc565845506e2 0x3b7250bc0270c2a 0x28f62cd8173028a) (w 0x1a7422a800b140e 0x24dc30a8a170b7e 0x24744a54615804e 0x185630a871109de)) (q (w 0x1c46013893716bd 0x1c44277875516bd 0x9c30a8a078ade 0x285e5ff8f8e8c2b) (w 0x2ffc56c4a4586e2 0x283407c800b1497 0x3dca52cd013004e 0x2f425b827d07de)))) (q (q (q (w 0x199c2a8806d16f2 0x2c1a8869d13fe 0x404c69884b7804e 0x110430a8a590c3a) (w 0xcc422a84b88aa3 0x199a2a8c55106e2 0x29662ce859903e2 0x15460138e310aa1)) (q (w 0x29960138a0d1f05 0x18ce4608633117d 0x18542a8852514ca 0x9c30a901316be) (w 0x195407c909c8aa3 0x3a4c3924615926e 0x3cca392c8c110d2 0x299649b800b0546))) (q (q (w 0xac22a90070971 0x18543194a69805a 0x29a453280270aa2 0x8dc29246158aa2) (w 0x27d431942379656 0x15440138615046e 0x24dc61d8920846f 0x15cc00580c52026)) (q (w 0x8de01382370ae2 0x23f22a8cb5f004d 0x439455b461586de 0x211c69e847491fb) (w 0x27d675888b310e6 0x8dc532c9f7004d 0x1b3448c8282846f 0x6ae6f781ab036a)))))) (q (q (q (q (q (w 0x17862f090330da5 0x405c0a282a30505 0x29a60f986669233 0x166c4c980c31231) (w 0x405c74e81ab14d2 0x12f248cc237004e 0xa0c48e84ef128e 0x3e3c2d080c3028a)) (q (w 0x29a448c85bf06e2 0x405c0048e9d0356 0x281c11b80271726 0x253c2cd4919804e) (w 0x2712503c94d1326 0x14942838ed901ce 0x130425d83df0786 0x24424e2c919046e))) (q (q (w 0x9ec00580f90a4a 0x246411b89c5018a 0x149648c86331246 0x52c0e8854f20a1) (w 0x30c1418e210b22 0x8dc0da869d148a 0x16fc2928009000a 0x246431980270d5a)) (q (w 0x1d5685887548a4b 0x15bc2a88711018a 0x149601385250d36 0x24742a8c1a90505) (w 0x283a388c4ef1242 0x1c92488c40d0812 0x1c962e085bf13f6 0xac17b81750822)))) (q (q (q (w 0x1a740d58525005a 0x6ae11b9017004e 0x6ac6b884ad0e21 0x255a0d5d0170d3a) (w 0x3a7401349198caa 0x24661e08918938b 0x405c0d580270c66 0x403c3bc41ab8a4a)) (q (w 0x1114446845f179a 0x12402588c1111a 0x291615c859f048a 0x2c6458182f70e4a) (w 0xac11b891d1a46 0xf7c261856f005a 0x1304204840d126e 0x15cc2b8800b018a))) (q (q (w 0x14940d5869b004e 0x6e40748d228e4b 0x1c946ce8a6b8a0e 0x31449b84c107be) (w 0x15c42b9856f0016 0x149401681ab0d36 0xd8437341ab804e 0x7e40fe82950dd2)) (q (w 0x11d4128830700d6 0x20b44398d7309ae 0x3ac44598897108e 0x1f843d086fd1fa2) (w 0x1fc43fb87f90f0e 0x1ae46086d30fe6 0xa0c1438cfb0792 0x25542ce8627028a))))) (q (q (q (q (w 0x4e42dc82650b32 0x140a888fc83f3 0x166c313806a83fb 0x1a2a035c2870272) (w 0x10dc10a806b0b2e 0x33ec14f854f0792 0x7e41b881fd0ce6 0xb4c061869d0886)) (q (w 0xae41328a071cd2 0x193400484df046e 0x9c0d585b9202e 0x4fc4d682f680d7) (w 0x1ac015841102ea 0x16e411b90170c9a 0x24da035c0270356 0x29aa09cc0c50eaa))) (q (q (w 0x13046ce802d0766 0x2d7c06289370272 0x1ac34d85730ade 0x1ae01381ab09be) (w 0x33ea0d5ca0d1495 0x30c141854f20aa 0x405c0d581b5140e 0x7e6013806b0df6)) (q (w 0x52c2a7829f20ed 0x30c1418e210b22 0x170437d81ab036a 0x1ac80b81f91d3a) (w 0x16fc1b88a17004e 0x405c002800903f2 0x27ec36941ab804e 0x7f6661837083f3)))) (q (q (q (w 0x240d5823794b2 0xa56013806b202e 0x7e2183ca6904f9 0x25b433888d91416) (w 0x1af43f387df14e2 0x12dc4fe8417117e 0x1684790862714d2 0x168c002813f03a2)) (q (w 0x1bec0d5861d1dd2 0xa542df837100d6 0xa1c80b8009004e 0xd4c271804683f3) (w 0xa433389ff19f6 0x1ac00281f91b72 0xa542df83710356 0x11e80b8009004e))) (q (q (w 0x4fc0a083070b41 0x199c7d5828283f3 0x7e46dc80290186 0xa542df8371008e) (w 0x405c00481ab004e 0xb4c33389fe808f 0x18f400480050052 0x11c11b85bf06e2)) (q (w 0x9c0d590170012 0x184c2fa404780d6 0x19840fe41ab835a 0x16e43208bbd0356) (w 0x15742718cfa8357 0x514141828501fe 0x122c10e83710b3a 0x193401780c30d56))))))) (q (q (q (q (q (q (w 0x16e40d590170012 0x11e0358027008e 0x433c4918f210971 0x6ae48c83c10caa) (w 0x1f7c4b686d31181 0x7f64e2901683f3 0x330c1a889b119f5 0xa1457d84ad0c3a)) (q (w 0x1f040ba814505ee 0xb401586fb0822 0x9c03580470356 0x8760fe90170012) (w 0xbdc0e881751d51 0x12b40d48fff0506 0xecc4d841a99e42 0x8b40a988e083a3))) (q (q (w 0xbdc48884bd0456 0x6a40e88cfb1296 0x8742e08af10c3a 0x6ac016802b0df6) (w 0x24013806b008e 0x15420d4c1fd202e 0x138c79084ad0532 0x5040a98dc4843b)) (q (w 0x187410e81d1135a 0x7f40d486ad15e2 0x6ac37d90170012 0x27dc013806b008e) (w 0x163c6f44047804e 0x404c17b86ad0b82 0x15c4015802d0016 0x1bec01380470ae6)))) (q (q (q (w 0x4e45af406b80d6 0x11c2b7869b00d6 0x26244d6406b804e 0x1ac4be800b0273) (w 0x9c02385730ae2 0x12cc0ba8d32808f 0x1a74016802b1246 0x1ae02380271d5e)) (q (w 0x5063ef896d1fb1 0x1af20d4c7470509 0x2dda0a0c8bf0282 0x281c0f985bf06e2) (w 0x6ae01781af050a 0x6340a2866718a9 0x6ac014810d050a 0x1a7422a84b3202e))) (q (q (w 0x1ae0358047004e 0x16620e8c3eb1fed 0x27d20fec40f0826 0x1b443f887e11fa2) (w 0xd5c34e84431182 0xa1c0a286270b3a 0x10641428a3d15a2 0x14b4061810d0216)) (q (w 0x7f480b864d005e 0x9c03585b909be 0x18ca035c0470a12 0x12cc00581ab0a52) (w 0x9c34e845508ae 0x31ec0fe421d808e 0xbc7f18711081e 0x35c416782d10952))))) (q (q (q (q (w 0x11c013821d1616 0x357c14141fd80d6 0x14a40d58922843b 0x6ae2598455004e) (w 0x6ac00589190a79 0x7f434e845508ae 0x1b420d5c047004e 0x30c48141fd94aa)) (q (w 0x11c0d5806b021a 0x6ae01481a880d7 0x1ae01389f700d5 0x3f8c0f689a70015) (w 0x2c0f489a6846f 0x8de11b802f0b3e 0x8dc4c98a690b3d 0x14a46618371046f))) (q (q (w 0x15bc2b98571008e 0xbda14ac02700d6 0x3c140d484c3148a 0xb4209800b018a) (w 0x15c434d8047046e 0x9c035856f0ae6 0x23044fd8768846f 0x8dc207853c860f)) (q (w 0x345a11bc047052a 0xa56272891d128e 0xa1c14a8ee90281 0x9c035856f0a12) (w 0x31401788fb008e 0x14a4013806b16be 0x37a45af4141808e 0x8dc2c785c10282)))) (q (q (q (w 0xc1a0a0c02700d6 0x17042b780470a12 0x50401385bf00d6 0x4e45af4141846e) (w 0x9c035857312fa 0x4e601389f70282 0x4e4061810d0355 0x11c03585730ade)) (q (w 0x265c4a04047804e 0x4e61f2843e80d7 0x5064458bb31125 0xba11bc2e71b91) (w 0x9c0238237132e 0x2c1b58b46852b 0x197c55243078cbe 0x14cc013802f06a3))) (q (q (w 0x2dda14ac047052a 0x2401783710cbe 0x11c39c829486a7 0x12e406e83bc852b) (w 0x195c2fd43618982 0xe601c88628833 0x162256ce5b0fa9 0x25320e8c02703a2)) (q (w 0x2532259c7c10662 0x195c67344b786e2 0x149629a8ce289bf 0x95c03487b11bad) (w 0x29f22a7c35f02be 0x1b842c8c5090ebe 0x14945cf802f05ba 0x2d3c701459785e6)))))) (q (q (q (q (q (w 0x14944ec82db0dbe 0x184c79185968c27 0x26022cbc525173e 0x187402c46138a66) (w 0x1b742068d9e8c7b 0x113c2cb853318a6 0x333c51845978a4a 0x165c74a8525005e)) (q (w 0x14cc6298eb88b2f 0x149401745978b2e 0x19862cb8ce10caf 0x1984333c533132d) (w 0x217443345978b2e 0x28c459d466190d6 0x1bee2848a7c8ce7 0x1641ce813908d5))) (q (q (w 0x187437d848511f2 0x4e6692844f002e 0x2c7f68e111131 0x113c0c9814302aa) (w 0x33ea37dc0190052 0xa1425a86ad20e6 0x110437d8fef04fa 0x18743708cdb0272)) (q (w 0x79c0f68673211a 0x38ec01481f31a5a 0x42343708cdb0272 0xa40f98d2d0ce6) (w 0x4e65cf844f0d3a 0x1b7c5cf82eb0b21 0x3bfa09cc1390dba 0x113c27085830a56)))) (q (q (q (w 0x1106687805883cf 0x1f922c8c70b1191 0x3b945a1454d8a9a 0x3d6419c800b078e) (w 0x20fa339c44f08e2 0x202c43588551b32 0x1eac76186fd1f4a 0x3c3a37dc7e50fd6)) (q (w 0x19cc2618ea50a9a 0x3a942c88a310882 0x214a2a6c7230b8e 0x22a4404883d0112) (w 0x113c2a6869c8113 0x194473b81e5155e 0x4e44c68aa72202 0xbba09cc59703ce))) (q (q (w 0x153636e86df0a6a 0x426c26186fb1e1d 0xbc29a86e117fa 0x113c75285ed0b22) (w 0x189c391898d03ce 0x2aac2cb81390a9a 0x153c34b818283cf 0x4e40fd81e68a9f)) (q (w 0x39cc15f86e083cf 0x9020f3c13903ce 0x1aac39181391c12 0x79e04081e70912) (w 0x79c3328e090db9 0x14cc75c41398272 0x153c41441e78272 0x203c466872b1086))))) (q (q (q (q (w 0x164643d88a90e0a 0x1986437866110d9 0x19844288ea50b21 0x2d2a2c8c8b71dd2) (w 0x38f400b8591090a 0x86c0eb81430af2 0x1a7483290110c3a 0x79c172827704f6)) (q (w 0x12e42608e1109c2 0x253c3138407081a 0x14cc80e86e10dba 0x113c09c802b005a) (w 0x343c2fd41398b2e 0x2c6c2f281d79836 0x15340f581e517d2 0x190c36f901d0b2e))) (q (q (w 0x4e44de852b131a 0x20409c89bd057e 0x11946fb85f68103 0x2a0f3ce11094e) (w 0xafe3e5821ba06a 0x75e60d81d70bed 0xbbc0f581e7057e 0x14ec2cb85350db6)) (q (w 0x119479541e7889e 0x368484d869d020a 0x1f7432d8f4705de 0x174435581e70dba) (w 0x20409c8597089e 0xafe2cb8ce906ea 0x17dc6928d690739 0x13a425387d9087e)))) (q (q (q (w 0x1f8c784454d9c22 0x7ac2a6846b08da 0x20c29a86db05de 0x33a415f84850d56) (w 0x14ec51780810b2e 0x2c42040c44f0272 0x1b8436f8c9d0a6a 0xafc5cd801685df)) (q (w 0x20609c82ef0102 0x204240852b20fd 0xafe32c89408103 0xafe15f8de70db9) (w 0x4e404082810d02 0xbbe176892c8103 0xbb417787130db9 0x2046c590951b16))) (q (q (w 0x79c18140818272 0x20c299853506ea 0x4e487386ad0d5e 0xafc09c40818102) (w 0x79e09c82810d02 0x362c356892f0105 0x20609c81e70102 0x22bc42c82731b31)) (q (w 0x1ac209cc80f1086 0x79e24488ed00b2 0x113c683805f1cd6 0x31430942738912) (w 0x159c42f800b005e 0xafe01585888503 0x15d429986591e0d 0x159c2278281005e))))))))) (q (q (q (q (q (q (q (q (w 0xa06227853b057e 0x3c1c26085751df1 0x113c29986590782 0xbbe61f88f8857f) (w 0x39e2181c58f0495 0xba1bac0810cce 0xdd429a85331ca2 0x39cc37043758102)) (q (w 0x16263eb8b5e8a9b 0x7ee11b866703f5 0xd44497458f8102 0x163c309c0810b23) (w 0x19ce2b8869c8b1f 0x106a340c13911ad 0x150c2a081130232 0x3c3c45487e90f42))) (q (q (w 0x218220dc681117e 0x21bc4338873183a 0x130c70881bd0836 0x7bc2d08331097e) (w 0x165c2278ee91c46 0x15c432f81d906ea 0x24bc005908d0102 0x30842f287d716c2)) (q (w 0x25f41a985090b1e 0x20413985330a6a 0x235c09c886e837b 0x7662b883708273) (w 0x1ad220dc65f0db9 0x287c41145a18cba 0x279478787e714e2 0x1b7431388bf0d03)))) (q (q (q (w 0x13ac774813910d2 0xdd41398c210986 0x2044fb81bd0b2e 0x22443441398b1e) (w 0x4e4238804b0113 0x30841ba8597089e 0x2d1a09cc2730b1e 0x4143fe84c10662)) (q (w 0x46c40441bd8dca 0x2044be813886eb 0x3a7430983868273 0x4e404086af08c6) (w 0x28bc31e4387889e 0x2044fb83870d5a 0x71414141398272 0x2d7a0e2c2f1053e))) (q (q (w 0x163e34e838780b6 0x2d722cbc16d0b3d 0x12da309c69d1d3a 0x24aa25bc5330a6a) (w 0x4e4040863d889e 0x1ff40108d9a8273 0x2021e3c617078e 0x20609c84850fa2)) (q (w 0x4e622784eb08e1 0xc5237dc44f2011 0x16440fd470b8246 0x71602d81c483f7) (w 0xcac1988f590271 0x20479b844f19e6 0x1874835413983f6 0x4e4040852b089e))))) (q (q (q (q (w 0x2c6908c768273 0x4e42b884411e7e 0xd4c29581fb0102 0x14d401785330a6a) (w 0x307446d41398a66 0x1a8444188b111aa 0x130c27583539dd2 0x14ac28485a30272)) (q (w 0xcac84541398102 0x113c25b894d0966 0x4e429a853303f6 0x167c4c986de83f7) (w 0x15c41b8892f0cbe 0x4e4299853503f6 0x166c0ec859e83f7 0x24bc0ecc65f02da))) (q (q (w 0x130c275835313ca 0x14cc284813903f6 0x3a8209cc0810a56 0xcac80441fb8102) (w 0x1a2a1a9c44f168e 0x1bec1a78cd507c6 0xd4c1b8859f03c6 0x7ec01780810a56)) (q (w 0x4e429a85330c92 0x12ce12c883c86a7 0xd4c7088205155d 0x14d429981fb005e) (w 0x4e609c86490a56 0x21a20fdd09b0dc9 0x4e436e43539a5e 0x20b450f88728273)))) (q (q (q (w 0xac0de44b791ae 0x16462d8887a837b 0x22f437dce9f1176 0x4e609c86490102) (w 0x32e2388cc350d49 0x1c4e2b7841903d6 0xdc40df89931971 0x14d449787130786)) (q (w 0x194c36e81390a66 0x316c45c41398272 0x1c4e45b88bb10f6 0x21aa392c1d51f61) (w 0x250413e47399396 0x21ea0d7c02f035e 0x4e483447479592 0x1b8209cc081117a))) (q (q (w 0x18a445b475585ce 0x1ec67b386dc8ed3 0x2723e5c5ab10f5 0x105c50e47d18036) (w 0x83c0aa819a8faf 0x83e86890c08337 0x1f762d285ab1101 0x1f8e36e864f1541)) (q (w 0xbc39c8d8b107d 0x17dc0e1868a9053 0x217632d86dc90a3 0x20fa44cc65b216d) (w 0x255c15f48b38e72 0x3d5a15fc6590782 0x12ec1dd80b71636 0x8c2466c0f90972)))))) (q (q (q (q (q (w 0x2c2fb805b199a 0x113c01683c106c2 0x173c67a42319792 0xcee1b5833a86c3) (w 0xf561ea83cf0a81 0x2a2e7c33116b5 0x113c30948ed8672 0x244619c869c91fb)) (q (w 0x37aa48cc1490d39 0x3a0247ec08111fa 0x3812496cea71fd6 0x31046fa493785d6) (w 0x205c3524947a09a 0x25362cf816d1297 0x25344718eef1edd 0x10c1c28395126e))) (q (q (w 0x16c1a68e8108da 0x113c83d88fd206a 0x14d429981390102 0xe5629a8533005e) (w 0x1248538c3116d5 0x113c55288fd00b6 0xe5427584a909d2 0xe5629a8533005e)) (q (w 0x2041ca865f1bd5 0x6be67d81ae872b 0x14d42998395005d 0x41344a38620872b) (w 0x2041ca88bc91fb 0xba40618c3a872b 0x86e275821a926f 0x86c36e885f13a1)))) (q (q (q (w 0x8dc34e85730ae2 0x2504370421b889e 0x12e463b88e10766 0x322211bc44f0976) (w 0x436436e485f80da 0xa7c42f900711c3 0x12ec06182370046 0x8de1ca844f0972)) (q (w 0xd8242fc2e71fad 0xcd436e840720ca 0x40bc01788ff0016 0x2041ca821b0272) (w 0x384414f885f126e 0x3140e2421b846e 0x38442748eb30436 0x238425c41c5846e))) (q (q (w 0x4e41a68349089e 0x38442348f268437 0x7141a4834d0436 0x1ff20e2c3950272) (w 0x1c4211bc4090662 0xbc6718139205e 0xe5420d86dd0cba 0x12ec1079080866b)) (q (w 0x83e0e28395089e 0xcd619a80811bd5 0x1ff41e39043049d 0x106c32e85710b26) (w 0x43622c9c6dd089e 0x43442748d9f0672 0x1a742c9820f0e32 0xe5422783350dba))))) (q (q (q (q (w 0x13ac47e420f838a 0x1ec425c43359d4e 0xbc77785a08f63 0x168406086128b43) (w 0x5e22d0c44f0982 0x384c1d1822f030e 0x12bc54a8e9d046e 0x1ec423185a11b26)) (q (w 0x187402c8ea7089e 0x4e41a683350836 0x8dc2c9869c846f 0x10d46cf4237889e) (w 0x113c36e8f6721a2 0x83c11b8139069a 0x20445e81c5072a 0x7145e28138838b))) (q (q (w 0x2a542178556841f 0x14ac23f84b9041e 0x4e422781c509c2 0x14d429986b3038b) (w 0x8de31e81c4841f 0x3dd219ad0351e2d 0x7c3ed86250786 0x15dc0a743958042)) (q (w 0xd84497800b034e 0x53e0e281390102 0xeec6c985cf004a 0x40d463b8f590786) (w 0x113c11b907b0bca 0x69e10781c50272 0x15d46928a47029d 0x1f6464581d30ade)))) (q (q (q (w 0x3844299865b1eee 0x4e481781c5094e 0x69c274843f005e 0x31a0a7c5330a6a) (w 0xcd2063c0290ace 0x53c0e2844f01f2 0x71415f86d8834f 0xac1e08d9e841f)) (q (w 0x7142b3820e846f 0x3dc41b0420f89d6 0x10be692869c866b 0x10bc1cd84650669) (w 0x83c0418237087e 0x13a47088081089e 0x7140a781a7151a 0x36ea107c139205e))) (q (q (w 0x8de2278567057e 0x3dc215fcc8b1be9 0xddc1b0433580b6 0x19641184361887e) (w 0x8dc15f833506c2 0x40bc107800700b6 0x384427484eb151a 0x4e4040814f034e)) (q (w 0x2a340e2414f838a 0x83e7d09024834f 0x208c776830d10d1 0x8de45d88a91012) (w 0x53c1a4844f1e2d 0x241a1b0c1c50272 0x31046ae813521ee 0x4e42758b9d209a))))))) (q (q (q (q (q (q (w 0xafc5c3413580b6 0x291a217ce11094e 0x2e1c21ac1d503a6 0x12425a80bb004a) (w 0x429c2178d5d16d6 0xd8402d802f0cb6 0x71422785330a6a 0x10be09c814f069a)) (q (w 0x113c27590dd0269 0x10d43124135800a 0x714217885c887f 0x19641188e10896b) (w 0x5a118c02f1832 0x1cec23182ef066a 0xac060820f0976 0x20c21f84b50462))) (q (q (w 0x69c1b081350502 0x113c0a7834d085e 0xe52060c1c50272 0x196c063800b0aee) (w 0x3ec2ad40c78052 0x138409c847f12e2 0x31c01780c10a56 0x113c270890501f2)) (q (w 0x30429589712022 0xfc61340c7838a 0x4e44b8847f018e 0x2042060c0c10a56) (w 0x544b440c793f2 0x53e1758f9a826b 0x5c6175817103e9 0x216c43880c71089)))) (q (q (q (w 0x31e7fc873d0e22 0xb9c12487111179 0x1a740a788ec834f 0x113c0d38f590112) (w 0x4e48178b4f0102 0xc720a7cc770096 0x3040a7820b05ba 0x14d409c902f0262)) (q (w 0xb9c7f7414f8bca 0x31c1758248834f 0xb74154831a838b 0x384410281a7038a) (w 0x304391814f0986 0x40bc0988b4f0102 0x53e2f285350272 0x69e32485bb0b3d))) (q (q (w 0x14d4299814f005d 0x2c0d7892c829f 0x14d409c834d0692 0x27c06341c58a66) (w 0x1a2c6238b490726 0xafc780817100b2 0x384410281530346 0x3a9c0e284c309da)) (q (w 0x204328800b035e 0x14d429980c10e46 0x4e40a7834d0692 0xe24345414f925e) (w 0x1c642dd8177034e 0x12415f820516d6 0x40bc70884a908de 0x4e4227903500b6))))) (q (q (q (q (w 0x14d40a7802f0ca2 0x2dfa0b8c0c10a66 0x2ec0128205086a 0xd347408d171f96) (w 0x81415f868882ef 0x2b3402d81771c22 0x53c017865102e2 0x30475085330a6a)) (q (w 0x4ba0a7c0810272 0x6e4619412f8862 0x5de0b78e1282e3 0x1b920d1c2f30181) (w 0x113c25d80c3127e 0x6be7b48016834f 0x10241cf802519f6 0x3a840d384310766))) (q (q (w 0x41ec25c80810182 0x53c22781390bca 0x15e20d3c14f03f6 0x1a741278339028e) (w 0x193c4a2909b0112 0x32dc0d386490ca2 0x12e40608c770096 0x4e483d814f0976)) (q (w 0x2260a7821b089e 0x69e23281af0749 0xbc415f81cb0d15 0x217c0178431034e) (w 0x217c017864f19f6 0x3047508cfb126e 0x2242748e110102 0x31a0d3c139205e)))) (q (q (q (w 0x4e481780890986 0x2040608723034e 0x54c232822e835f 0x38446cf800b025e) (w 0x4be276844f077a 0x1c6402d81772159 0x1b94176802f025e 0x4be060813921aa)) (q (w 0x4bc328864f0a99 0x2040608ea1035e 0x4be0d38089029e 0xafc10283930d15) (w 0x13b4099802f013e 0xd241e384691c22 0x2ff4372409f889e 0x304750844f013e))) (q (q (w 0xd242348f270102 0x38442748139025e 0x3c9c35a814f0112 0x4e4097834908d2) (w 0x53c0448e1109d2 0x185c85a87ee813f 0x3d9c328864f0982 0x304231844f013e)) (q (w 0x4bc1a484691e4e 0x22470884e90272 0x1c8c26180c7029e 0x11a479380810182) (w 0x13a409c812f0692 0xba04fc0891c22 0x1b943458bfd0862 0x30409c844f21aa)))))) (q (q (q (q (q (w 0x185c6bd87a6818f 0x19247b3864f0af2 0x1a7415f8d19018e 0xd242348f27013e) (w 0x22470884e9025e 0x4e40608ea1089e 0x2260d1814f0102 0x2c6c01282050d11)) (q (w 0x38442538fb6813f 0x941028b7e818f 0x1d34415412f9636 0x216c43888c7108a) (w 0x6fc11682871296 0x1a3c55181f703c6 0x1794236838f070a 0x41ec6c5809f00c2))) (q (q (w 0x3a8470b8643089e 0x159c04081390182 0x22406080c70112 0x333c497409f925e) (w 0x3c5a04fc089013e 0x4204236812f0176 0x113c07c84bb1daa 0x159c01481391c2e)) (q (w 0x27c06080890c86 0x124618807a8177 0x3d7c257800b00b6 0x384458d905d1f6e) (w 0x159c86a80bb09da 0x190c391844f0052 0x4e406080891c2e 0x233401740bb813e)))) (q (q (q (w 0x2ec04f80c10c86 0x31e2278089120a 0x214207cc56f13a5 0x2c6c01784310782) (w 0x31c3218e1109da 0x4e40608ea10176 0x1b92040c0890102 0x3d5c02d80490212)) (q (w 0x385c22780810016 0x2f2482e809f0272 0x22432184ed1636 0x1260638e110182) (w 0x304024852b1d15 0x3f4c43c40498272 0x250a040c8ab1116 0x2312044c9210952))) (q (q (w 0x27e3ee887d0b62 0x223205dc5c30b2d 0xbac56b40c18092 0x158c38b821f107a) (w 0x5b405d859b06ae 0x197c43d882310a6 0x14242d885b3018f 0x30422288bb0b46)) (q (w 0x37ac45e83510d42 0x17040ec412f917a 0x302c2b189c88273 0x1cfc3c387a30476) (w 0x19bc45f414f888a 0x18ec51f8a01191a 0x53c3a9879d0f8a 0x20f412882bb043e))))) (q (q (q (q (w 0x22a443d88231dda 0x197c09c885310d2 0x1114225414f9ca2 0x2f2c0bbc85310d2) (w 0x3047288509029e 0x1240138533052a 0x27920a7c8bb025e 0x5dc44641398272)) (q (w 0xa542848e511796 0x124013814f0272 0x762097c533025e 0x2a9c09741398b7a) (w 0x21ec2db86a0829f 0x22f40d1c82302ef 0x4e609785330272 0x1a2c64583e11a2d))) (q (q (w 0x9fc0f08cfb086e 0x194417380c5134e 0x31c12f86a4818b 0x223445e8869088a) (w 0x3a843268307018a 0x4bc284813906f2 0x79473b40c58092 0x3a843288533155e)) (q (w 0x1f2c45b40c7825e 0x69e854812e8273 0x20dc40f81351009 0x1a944e5825f04c2) (w 0xcc11341af90c6 0x20fc09a8824838b 0x28ac12a825f1016 0x4d441d41d990d6)))) (q (q (q (w 0x211a0f1c821100e 0x7d64168813026a 0x20643ff81351061 0x9540f181f5044e) (w 0x215a0fdc6a51456 0x78c0fa85650066 0x21a4515825503f6 0x1a9435081d90b5a)) (q (w 0x3a8428481a7035e 0x53c00980c7025e 0x278a062c0c50092 0x26442cf8aaf0712) (w 0x39dc2dc81ef03ca 0x4bc32880c5004e 0x3384062c5330092 0x1b2a097cdeb018f))) (q (q (w 0x22616e829d0112 0x31416e8e77025d 0x2d8c1b28758825f 0x1f9c3c387b51816) (w 0x17fc68d8d150fca 0x225445888d51d32 0x22417988cf11b6 0x31c09788c70026)) (q (w 0x3142848049093a 0x22467080268113 0x405a044c049018a 0x1a842d1859b02e6) (w 0x22f4044856f0cb6 0x218c6fe8836818b 0x4be6ed8088818f 0x1cda063c8e5018d)))))))) (q (q (q (q (q (q (w 0x87c6c6414f9fba 0x3e5446b803304aa 0x22bc43788591086 0x20a406386a10b4a) (w 0x272c41b40c79b16 0x272c418417390c6 0x6be4e5883e834f 0x1f8480f814f03e9)) (q (w 0x1e142d585ad04aa 0x302c35086a51456 0x15f40fd87ca829f 0x6bc0a786a10b5a) (w 0x53e0b98869034e 0x363c02580651c9d 0x28445e386a503b2 0x28ac3be87871016))) (q (q (w 0x5ce48b8fbd0fca 0x78c0fa803303f5 0x1a842d687cb1456 0xbac11a817310a6) (w 0x31c75080c1029e 0x14d404485670026 0x31409785090a66 0x22466788690092)) (q (w 0x17ec2df8da68067 0x7bc0f58a07037e 0x15bc32d85350a66 0x9a062c049004e) (w 0xcc06280491972 0x20f2019c92f0112 0xbac45e80899396 0x338443480331b92)))) (q (q (q (w 0x31e6c98e7a818b 0x1b72097c41f0e85 0xcc3aa414f8ca2 0x69e16e86e082e7) (w 0x4c019814f1bd5 0x316062804902e6 0x106a0b9c25511cd 0x22443441af8066)) (q (w 0x78e12a886883b3 0x23ac46b41f5907a 0x3140d7802683f7 0x164445e40c58092) (w 0x2d1441141af9176 0x1042107c8bb040b 0x200a10dc57302d2 0x29dc49142318236))) (q (q (w 0x6f62e181bd0d36 0x39ba11dc1d91179 0x18b4383428182de 0x92403a87fa853b) (w 0x1b9432e802f15ae 0xbb4333802e8577 0x1a94130825f0576 0x21a411d80c50066)) (q (w 0x265c54f423b917a 0xcc11d86e10577 0x19b46f5823b818a 0x1a842d288b2857f) (w 0x21ba179c23b05df 0xc1e35282552152 0xbcc18390a91085 0x434c01742f3917a))))) (q (q (q (q (w 0x24f473943078cca 0x31438083068637 0x24f445d43078066 0xbcc15f8033060e) (w 0x37aa15fc8bd0476 0xafc62980130fc6 0x12406280330476 0x8ee4e588688027)) (q (w 0xafe43789cb1085 0xbce4a08b25005d 0xc1e43989cb108d 0x153219ac2e50dc1) (w 0x4c45f4339932e 0xd962b987d486c3 0xe16434825f1045 0x76406280330671))) (q (q (w 0xe3e1768ab08673 0x21a4515802f1012 0xcc49e88e28727 0x76406286a10726) (w 0xbca19cc8bd0672 0x31436e865d052e 0x274a179c0330672 0xdac6da41bd837a)) (q (w 0x365c091839f15fa 0x36c432e8923005e 0x170c00a804b037a 0x1df441188091422) (w 0x21ec12c825b067a 0x1a9437b85630fca 0x87c6d186bb14c6 0x214c774883d1172)))) (q (q (q (w 0xcc54180c50092 0xbcc454844509aa 0x4c19c80c106c2 0x4e0198a831176) (w 0xce4009803313b1 0xb5401986e08027 0x7ec46440c18672 0x202416f909e837b)) (q (w 0x20f44ed825b005e 0x1a8470e82130f96 0x35e20fdc8b70d4a 0x7ec6f542f3966a) (w 0x3040418339018a 0xcc4ec80130066 0x1b72009c8bd0672 0x31401740c18066))) (q (q (w 0x3043298dea818b 0x4e0098033137a 0x2bf2060c14502f1 0x40c467b41fba126) (w 0x4c45e4339983e 0xd8606187fc8027 0x3b421c9c78b08f1 0xe5636386cb0e4a)) (q (w 0x9c01989970189 0x3232062c0490026 0x21ec4118a110efe 0x168c2e0804b1176) (w 0x21a445486ad0466 0x376456543bd911a 0xacc1c143c78066 0x115c00583951242)))))) (q (q (q (w 0x1b8454183c708aa 0x9c01986dd0ca6 0xe0e06280490026 0x1f0c25b86811175) (w 0x27944348ee91dae 0xf1e5438896872b 0x12dc50f84d51041 0xef44be81568813)) (q (w 0x9c36e86490c4e 0x37e401587fd0012 0x12ec1c185251b3a 0x31401986e1020a) (w 0xef60248013052a 0x115422b88270729 0xa54292802b077a 0x19241c180c50c4e))) (q (q (w 0x4c01380330dba 0x279420443958092 0x3b5c44688270f86 0x6dc25d845508ae) (w 0x41401583950986 0x192477488690c4e 0xcc37080270dba 0xa541c180c50a4a)) (w 0x9c71880490026 0x9c54680130092 0x4e02480130066 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2804229396314603143186),(6,1121522766086627540),(9,17114595547),(14,224855228514332),(19,136904634491092),(28,103370979861329241501843520),(35,1144051209248342203),(36,17114554581),(42,959373384130699413),(44,129758010237125),(53,1148544913472217275),(54,8191345281054136459435),(55,23576045938027306682605586),(64,103371644088247579017216094),(65,1049465171914481850),(68,12214804545),(69,4685954936513512513558),(70,871594416043363449824990142472),(71,84627943612281336904228872),(75,1896141901188890718),(79,1080990367828877417),(85,104575662488404121520398365),(89,209465488687166),(93,8781690621113876734121),(95,873801142920011931),(96,819750801170038951),(99,594281344819616400200514977928),(105,12986944728736788094997),(111,869298093987963029),(121,8154433744421065490568),(123,14094852773211955413023),(124,71939757281747200017547422),(136,9298194960917522522197),(138,16040845503),(139,12986944728738600034329),(144,8892249483967611764895),(151,500914421684391887160533336078880988184604),(154,72846340826355751168843929),(155,9408816864274932793496),(156,126457259958377),(158,927844339857825950),(160,6490965352095059700885056257687612),(167,140203907596463),(176,13208364209916567019555),(177,13208350699117684908079),(178,7121231435306416496776),(184,631420149132809441467375648930),(185,819747499278868537),(187,13422764073),(193,31132865449903300232421401),(198,1058450378587398298),(205,1085495065156329608),(208,188022797180995),(209,13423149177),(211,140202632290479),(212,8633932013241286017178),(213,8633932013240480686234),(215,136355549610089),(216,1058459173606678686),(222,1135039062928752761),(223,1148547113099509926),(226,37782732329137192483430459),(230,7084405511049885106344),(232,1121524415018467525),(235,1071985917353828522),(236,12886392953),(237,106663903510679),(241,105561236906039),(243,1121526064285917337),(250,105565331071033),(252,209474011643966),(253,60755680533533123541147798),(254,4686036005155095937084),(255,111225344855152482161369129),(256,140200014897321),(258,136350717059177),(263,136355549347945),(268,1080969476504428716),(269,1044962121035882659),(270,846779545558491290),(275,37782547861696455387914299),(280,7379382229958327279649),(283,96722921015237595484061756),(285,12885893175),(286,767592343199653063989620260905),(287,15975132599651529965590),(288,76171219015830337924849850),(294,105561639608375),(307,15772377283),(309,948299853193923863182257569851),(312,112163139485856),(313,136903896244377),(320,9408879922918737764521),(326,70126183859670450447859848),(328,1711436583582310429),(329,2804193363119000879132),(330,136903896236219),(332,112163139592379),(334,279808000517944802415974006812),(343,139103993340097),(344,139103993299137),(349,9408879931164538167470),(351,1080969475899990128),(355,63478344985927296229721284363619360796),(356,1720444883153936415),(357,1720444883153903647),(358,23576414949485369715179550),(375,1035933479626285169),(376,112162736734356),(377,4706088541220496656489365472862361),(385,1049465722005545110),(387,1135012671428460665),(388,309514329630070912962005499929),(389,96717644530288697490612249),(390,96717644530287597978984473),(397,9408924967160677589166),(401,15385147561309431832658),(406,119860593516741),(410,140202632241335),(411,981900731069595851),(412,14316384837784073576507),(413,69823804956933137469309123),(416,12544348966810664149065),(418,3099395315892465532956),(424,140203236221103),(425,1711473419906547771),(426,1121528264047263912),(428,2892097),(429,1720514711739228257),(430,99135754595091017147949064),(432,579423041849166354041236054175),(434,127008828096660),(442,83569393803297),(450,105564391546937),(451,127008828465301),(455,140200014766233),(456,8670960626971926872218),(457,235850747658262),(459,8191345281055679774871),(468,32342123319906909152313362),(471,7343049350197241128486661276581930),(483,41875428476016715782306840817668096059),(488,14094370921041806483550),(489,4021755034826965467164),(490,1585320401457225797),(506,14094897809208430526543),(507,13208364209916567371849),(508,1787965339641208866),(510,1725005115348811870),(511,188023938105423),(513,114912388505794),(524,8671010170415783207082),(525,140203236507823),(526,12987070831177568460873),(528,69521056948118182240698430),(530,29017208394613598349262876),(533,116560850280600),(544,1049463522445557957),(549,6715299441656187068475),(550,26106028066),(556,119860996235427),(574,1589840493960405014),(593,12765709898993914953754),(598,954855490852159634),(601,100063678767145),(619,12986944728738130567197),(620,12654930335566297112601),(622,75263934310259814978478238),(623,8671014676765800259753),(635,123709890928812),(639,139103993241788),(648,9408924967160610480281),(650,1585320401322909727),(651,1720444883556900943),(652,34156102471260893316792361),(656,1720444883556851791),(667,139653010940122),(669,15772303523),(675,623994323614104706022422052884),(677,8191345281055680168133),(679,31133455745713658938073113),(680,846779545894019226),(688,76171182126845788119433276),(704,8670969634170376511647),(705,1121520016971964612),(706,15906341037),(708,127008828465320),(710,8117553791811473039506),(711,127007888916629),(742,70730646814520908402647144),(745,105565331120191),(750,12987079838375816536096),(752,38387453542908282603651134),(753,16980517084),(758,126457260343401),(778,69823804997469932564807875),(781,16980517037),(782,138554573168874),(783,1747412050193326098),(792,12765570287955625025562),(793,9372081028507650228436),(794,12986944728738600329247),(796,1751970081485447198),(797,96718677764131257345040425),(799,33854018603831621241389086),(811,1148538315328725166),(816,594281949503941177945273237568),(817,11437553318590417354777),(819,140203236483279),(820,9371508999878261571646),(825,15503868099),(828,1711436584387567645),(829,855786744947343511),(830,72846599242925462586622112),(831,9187383869000824176793),(844,1058472370363621544),(865,1148520721598980259),(866,1139543212782493849),(875,210564866211900),(883,213859441066002),(884,213310356422684),(885,216058464321554),(886,216059135492124),(887,102816619552937),(888,220457182003228),(889,224855362748446),(890,229260858990684),(892,12655029438400418193490),(893,136355549610105),(894,3547457),(895,1544788004811014176),(896,140203907596471),(897,3252489),(898,279807698323500495343442468937),(899,2878034374362090684444),(900,217708402933788),(901,7121298999746992791705),(902,4132561623149539852316),(903,227055728476210),(905,1612420623699329224),(906,217708537167902),(907,441404446032314418),(909,8892199942722308874400),(911,3252501),(913,139104395944149),(916,12654934865557425012774),(917,4169450608248899772489),(918,3219739),(919,10441334570166161858626),(921,2109625644049131889379999142412296),(923,1711436584052072507),(924,1035933475532488759),(927,3449143),(930,3547447),(931,13422764135),(932,139104060407995),(933,3383639),(938,140202632241327),(939,3383643),(941,2761029),(942,792320013149539043741066928153),(943,16711852233),(945,31435871780657390866972694),(947,3449161),(948,126451421405291),(949,3187019),(950,3219787),(951,990912328840634522),(953,70126073332352037504467080),(955,1878059875398467634),(957,1535780805556273184),(958,3449173),(960,139101912703165),(961,29319919527916864939679769),(963,3449175),(965,3514711),(967,3416411),(968,229254751731762),(970,3514715),(971,7158192487895150117023),(976,3514721),(977,231453774987314),(981,3449191),(982,3481959),(985,3416427),(987,3219821),(988,8892393620597372362925),(990,1071985919098699949),(991,1540287703718445129),(992,1044962122311262411),(995,3023201),(996,72846340934452039373889689),(997,109959283810407),(998,19647258443769187041361961),(999,235302065684530),(1000,7379454322192417996948),(1001,136904701550793),(1002,11275616404),(1003,8892393620595224207441),(1005,76171182144862937689981130),(1008,3416445),(1014,3137905),(1030,103371791337882714293026871),(1035,819747501359702073),(1062,9187437915494820290696),(1071,1148521271623278765),(1100,1148547112495489199),(1101,1008926177526521949),(1113,1035933479626285158),(1114,1720444883825385569),(1135,113261979877526),(1137,136355549855849),(1140,864791195288543289),(1141,8121098343),(1143,11342733460),(1144,117110941900953),(1145,1080969471806201911),(1146,7822284278447064383545),(1147,215509513912350),(1148,594281344819634416248291901576),(1149,103366643802266),(1152,1720444884026351671),(1153,106115624296602),(1155,139104127639708),(1156,1540276157235519513),(1157,2761035),(1158,3383607),(1159,2804202360970796040210),(1160,14094524611),(1161,13208377722364784074790),(1162,140203773485214),(1164,14094262435),(1165,8781708649255677542556),(1166,139101912670395),(1167,1139541013625012411),(1168,139103053766828),(1169,14698569890),(1170,11474739607242592477278),(1171,423388948212531220),(1172,1878051627853299732),(1173,15772475602),(1176,121509726617772),(1177,93695551328666912121307177),(1178,11437260579666835947545),(1180,1531327233573691474),(1181,8560113505701809430664),(1182,140203907596495),(1184,140201558532283),(1188,8634112177563251892320),(1192,1085496718316355754),(1193,132507192058014),(1195,1071985917487964323),(1196,13691789501),(1197,1144028117624897718),(1198,16711950489),(1199,3383655),(1200,16980476097),(1201,188023401308239),(1202,3137879),(1203,1544804498559189054),(1204,8892375579258613211272),(1205,1711436584387829820),(1206,3383679),(1207,3416405),(1209,1085473625686220960),(1210,1720444883154198590),(1211,140202833617055),(1212,140200686084250),(1213,140203907670206),(1214,16711999657),(1215,8117540287063797637315),(1217,1085473625820438688),(1218,9371999958215322099796),(1219,136903694819497),(1221,13208440772759499882534),(1222,136905372639433),(1223,139104396091548),(1225,113262516822174),(1226,4686036011202611159105),(1227,140203236507855),(1228,8892375593004656287920),(1229,210015244525630),(1230,1148521271623344282),(1231,8781695141208057634985),(1232,106115422937238),(1233,140200686051478),(1234,16980345025),(1236,12282150975),(1237,106389641527148871533731865),(1238,12953542820),(1239,16980517077),(1241,210562785624134),(1242,4685936918815662743614),(1243,1720480622986649694),(1244,1720444883153985591),(1245,230905831325788),(1246,140203907703006),(1247,3137917),(1248,210564866211932),(1249,12281241623),(1251,1720444883153936439),(1253,8120705079),(1254,1085473625820594345),(1255,9408924972110828871846),(1258,16980123796),(1259,8302007716801951219848),(1260,140202632290487),(1262,139104060399809),(1263,594281949503504287544094998620),(1264,138554573168797),(1266,131954818482281),(1267,104466155413652),(1268,8560329682332281020552),(1269,72846045642421774796963992),(1270,186926976696405),(1271,999920078253891738),(1272,1540370725571559494),(1273,14228742341),(1275,16712081639),(1276,1396151622572630041),(1277,139654084771951),(1278,127006345191587),(1281,111225344864161882050404425),(1282,11437274092115052650518),(1283,8560329705973794463902),(1284,210015244632161),(1287,1071983718196240547),(1288,186923151433748),(1289,17114579055),(1290,67103500542403732950991004),(1292,140202632274095),(1293,186923151433796),(1295,111225344864161882050142249),(1296,1540282755110592537),(1297,66525352886313),(1298,12986944728738600329241),(1299,732894659248564768110910160904),(1300,71032472495104737959846050),(1301,8120705049),(1302,8560311681679344820360),(1303,1139547609620979898),(1305,2810167),(1306,1071986469458731210),(1307,1724929240522702916),(1308,115758447698772828000542761),(1309,3137847),(1311,12987016787982040137801),(1312,108202919607636519910039593),(1313,8818602137952919707802),(1316,17114316911),(1318,3121505),(1319,4612122919274463854624),(1320,209465488818270),(1321,4686036005156035477596),(1323,38387564232380474274357321),(1325,1720444884228038750),(1326,2892119),(1327,1711436585461702748),(1328,106389346379243693456040007),(1330,136905372688596),(1331,12655038424156780027926),(1334,4685981958111276712009),(1335,1720444884026400827),(1336,3481969),(1337,1540287703718518857),(1338,210022760964158),(1340,5152326321277028039691765195538526),(1341,9334912792741924946078),(1343,314469112581547973130385506374),(1344,33249297426094277888983113),(1345,140203907670238),(1346,71032767728592055201939643),(1348,14295728275),(1350,140203505017054),(1351,1711471770639106140),(1352,111225344855152482161532969),(1356,140201558548671),(1358,140202632208543),(1361,9408924972659376513193),(1363,140203907309743),(1364,71939646596765414036332702),(1365,16712081577),(1366,11437445232199628939305),(1367,72846562326918766200946864),(1368,104465886863513),(1369,106115154305177),(1373,9371950397727291424942),(1374,139103322218668),(1375,139103053717676),(1376,1076488965346123938),(1377,72846488539929276753395888),(1378,210015244181535),(1379,1891580569482674205),(1382,128657827389637),(1383,131957302050973),(1385,14094177265709348806750),(1386,14094177263506634424379),(1387,127006345191593),(1388,1071985916682657955),(1389,37783101322573159686963280),(1390,309519166034519324153791078441),(1391,8892402627797768020144),(1392,119860995194963),(1393,122609372348567),(1395,7969898771128894758983),(1397,1058450378654703779),(1398,1720444883825385566),(1399,1008928922883293336),(1401,1724930339832782873),(1403,1711436585126076507),(1405,855787295844130979),(1406,7416352313939464470676),(1407,136904768561305),(1408,136902687924377),(1410,1540282753298620441),(1412,1067474620675244220),(1414,188574633525308),(1415,1085498367650930864),(1417,1711436585461702716),(1418,188025011920966),(1419,113263322398919),(1421,132507057873052),(1422,132507192090782),(1423,14056855885013754322969),(1424,106115624050843),(1425,1013423178809458849),(1428,7969898756287098986644),(1430,1085497268139319472),(1431,628944875251318076495273345182),(1432,202868419051582),(1433,614086269754247216448298090689),(1435,7969898756287098986646),(1438,123159933067357),(1439,131957099831405),(1440,819747501359243321),(1443,1071984270166769859),(1447,122605748281490),(1449,15772328131),(1450,139653010940079),(1452,1720444882952609847),(1455,15504007314),(1458,115461271264297046370148446),(1459,1144019870682701883),(1462,7464521016093318549077749914148888),(1464,8892402627248079315142),(1465,8670987650768714547362),(1466,8892402629444485013660),(1469,1540282754305286169),(1470,14295769245),(1472,96718677547955176495046704),(1473,8560293671679284551816),(1474,9150593986731625611357),(1476,139653010899039),(1477,105565599555647),(1478,188022797328406),(1479,15034171487),(1480,1008926177526276180),(1482,572011034853228594),(1484,14630527071),(1485,16711753881),(1486,139103993241793),(1487,16711852185),(1488,12752183319),(1490,38386272807148185243189276),(1491,11437553315291949621270),(1492,3137857),(1493,12654975394655268208713),(1494,8265136760400524181693),(1495,1932097572764876880),(1496,106663836426386),(1498,96718234826099057001693225),(1499,911194599339529495447329448044),(1500,12175328514744127152194),(1501,14093884491596361588791),(1502,1085496718383702214),(1503,139103993036956),(1504,1004408832393609375),(1505,756688303973269527),(1507,188022797279254),(1509,136904701452441),(1510,131957099847791),(1511,115461271246285942704291899),(1512,1071986469458731178),(1513,9371810782839703584831),(1514,113262651236535),(1515,102266125508775),(1516,1540300898059329558),(1518,1085491219281748157),(1519,188022796804115),(1520,188022796754963),(1521,37782510954696408232845337),(1522,14130642861308592693273),(1523,14757683507487614107671),(1525,986394981894971547),(1526,1720444884228071486),(1528,8458354135214176801463328211165234),(1529,954870333856481429),(1531,8781690634857772146863),(1532,990912328639266975),(1536,93696436758871651297673241),(1537,1053954476615459010),(1538,117112149917858),(1539,1720444882952659003),(1540,2892123),(1541,188022797279302),(1542,126452360945775),(1543,131956831412335),(1544,12987408609945915736156),(1546,1540287703718371350),(1549,13624737989),(1552,16711950549),(1553,9372026982013318463688),(1554,13624737991),(1556,14056842373115293614154),(1557,8892344074404938490016),(1558,14630772831),(1559,8892389116999288766630),(1561,1148521271623344298),(1562,864791194214801465),(1563,8744810636617775857818),(1564,16711950537),(1565,104466155413658),(1566,8892344074404938457248),(1568,16980213949),(1569,138554371817629),(1570,14295728281),(1573,1040442028197167250),(1574,5152326321277028201845540499734598),(1575,1585355586030780508),(1576,4612172461069388365874),(1577,140202632290491),(1579,34155954870293305429237833),(1580,67707815756635976940814472),(1581,1612350796187099209),(1582,8486457137643985862808),(1583,314474553079800153585719148592),(1584,8892375584755768656008),(1585,140203907621071),(1586,1004406083547381919),(1588,869295345141883030),(1589,12987016787981905911881),(1591,186922681475101),(1592,1711436585125978189),(1593,104466222637083),(1594,7748737179928536761279703933476946),(1596,71939794188730202393526444),(1597,5050909321196418182810300444950690),(1598,136904701575337),(1599,140203504943297),(1601,9372022455321329320094),(1602,71335294362929935181734050),(1603,1058450378587496602),(1605,15906611389),(1606,911158025127196119508502192169),(1607,1531292598890307604),(1608,1711436583985127484),(1609,210472778962622732014591377426),(1610,140203706032311),(1611,1445724207110955067),(1612,1035928530884771990),(1613,197367840686102),(1616,1531292599292960836),(1617,188022998654998),(1618,210015244476478),(1619,140203705983159),(1620,8892402629997261234383),(1621,188025011920918),(1624,188022998655046),(1625,1540287703919845449),(1626,8892402627248079167657),(1627,10403119255),(1628,140203505017022),(1629,1062978720179380399),(1630,136905372663977),(1631,136905372737737),(1632,136904701649097),(1634,1585336894333091920),(1635,1062978718233223331),(1636,8154442768665032343698),(1637,1008927823371681944),(1639,140203504705711),(1640,932356736383549611),(1641,210015244632155),(1643,995399983804268701),(1644,116562393858200),(1646,986404880788152472),(1647,8892393620597372362921),(1648,140203236270255),(1650,58488567355925535639224927048329166878),(1652,932350688801276086),(1653,16980467932),(1654,139104395952315),(1656,1878054926186668067),(1657,122608969900226),(1660,15906472100),(1661,13691756731),(1662,13691740324),(1663,4169446102449645043785),(1665,8892402629997260972201),(1666,70126184012814281074090120),(1668,57430913249739798144680103),(1669,29621708125840470060711961),(1670,1139534415682822330),(1672,8117553787416043864223),(1676,11879686292),(1678,33249297426094277889007689),(1679,197370860912737),(1683,116559239643287),(1684,14020507397294648033377),(1686,131405465313438),(1687,1711436585125814331),(1690,1071985919097937995),(1691,63145348102836858871132214381618356306),(1692,1540300898462031945),(1693,16980336833),(1694,1544804497686536247),(1696,139104396075228),(1697,14093884482799194873911),(1700,94569275646117),(1703,140200686051494),(1704,116559441059992),(1705,140203706032315),(1706,1148550411902787771),(1707,959377232891216025),(1708,104465886945443),(1709,8781713157805590405283),(1711,11476992165),(1712,14295531673),(1713,16711950360),(1714,4685909895567825682454),(1715,140200283398310),(1717,12987079853770187432016),(1718,499733),(1719,1720475673036841054),(1722,8560262141533687939208),(1724,8560194570494699405465),(1725,140201558532279),(1726,8560329705972787765414),(1729,574473699432992604957456220296),(1732,140203504943311),(1733,140203504623791),(1735,104465886994601),(1738,9298167940976408666268),(1742,1135030266232471725),(1748,68623971425746554798507030023783464990),(1749,4686035996358868475963),(1750,4686036004055584088123),(1752,1044962118485696648),(1753,4686036005156035239995),(1754,873787398823288983),(1758,8892393607402762928297),(1759,8892235963821471350937),(1760,122609372487854),(1761,1085497266528575663),(1763,1711436585126027349),(1765,107212988154007),(1766,7600959387705820774551),(1767,9187550532427431878822),(1769,986405430141468826),(1770,119860459299015),(1771,108202661326181395658629161),(1773,16980467931),(1774,860289794953273506),(1775,71939794188730202729169068),(1776,71335294344902343740719266),(1777,10201538625),(1780,100616589590675),(1781,136355549855865),(1782,16108011641),(1784,9335052420823920246940),(1785,12617752729),(1787,15906218132),(1789,9298154414233064259749),(1790,66527433334839),(1792,1067477920552427668),(1794,9408767323580996501654),(1795,17114316895),(1797,16979959956),(1798,117108794171545),(1799,117112149713044),(1800,121510733455532),(1802,1085494517682479270),(1804,4021732516828828614684),(1805,9150593986731289845845),(1806,126455112474729),(1807,1139532216055341243),(1809,140203236245679),(1810,1085495068377850032),(1811,1148541613863608494),(1812,1148550408681480350),(1813,12617851043),(1814,96718234970215894479085593),(1815,8265010643664616276120),(1816,16711999689),(1817,139103053717693),(1818,16980476117),(1819,873798944366461074),(1820,136904768659657),(1821,136903493492905),(1822,1121528264047001753),(1824,71939757254709658328064167),(1825,8781708641010212880551),(1826,8670969634171584471212),(1827,127005875314838),(1828,140203706032287),(1830,1148548761762881719),(1833,1080961229026295973),(1834,71939646596776409353871518),(1835,1878069771338784859),(1836,92370051023005),(1838,1212477),(1839,1711471770639016027),(1840,1085498367650693201),(1841,8560329705972250779814),(1842,1085494518957400233),(1843,869298094726373530),(1844,113262516986039),(1846,140203706294479),(1848,8117526774614708134039),(1849,1148531167496429742),(1850,126455112474680),(1854,103365704229012),(1855,574472490285780533497394913416),(1857,8892371081156141301896),(1858,102815747006615),(1860,8781708649257825427661),(1863,113262651236539),(1865,15033426015),(1866,15168397525),(1867,17047486559),(1869,123159530414173),(1870,15503868067),(1871,2031720),(1872,2031849),(1873,1144050659827318879),(1874,15705358435),(1877,7748506298356499398804),(1878,14094393462683536973886),(1879,1040455773703495846),(1882,128658296529007),(1883,13208922725546103660648),(1885,108207716346633461786214464),(1887,230905965428798),(1890,13691789476),(1891,1053968770869780564),(1892,131955623329875),(1893,869289847181066376),(1894,69521241339020269149429909),(1895,106664239079570),(1896,990912328102305951),(1897,8892393607403165802672),(1899,15385719596536963793082),(1906,1135019818925662394),(1908,138554573144173),(1909,314474552489441271388800622617),(1910,105564391481393),(1911,13691789460),(1912,1711499815500619836),(1913,954863737457901720),(1915,13208377722364716572713),(1916,986394983572717723),(1917,8117553791814291906722),(1918,5152326321277028174817347142221918),(1921,8855473085557985108026),(1924,117111008805013),(1925,8117540287063797547170),(1926,106663500767381),(1927,1711473424000327772),(1928,8670969634721742938274),(1929,100065759666233),(1930,1891617409095147612),(1932,124259109716130),(1934,108208159095515029616263292),(1935,14832402589),(1936,123709890977964),(1942,8707921672961711890605),(1943,8707709976289488486569),(1948,1080992568865448047),(1950,105565600006207),(1952,115461271264300344905031774),(1953,115461049885357062149365854),(1954,1531327233573691443),(1956,102263104725047),(1957,116558635663509),(1958,1720477324451766366),(1959,1085480772847411358),(1960,122608030015637),(1962,115461049858335464385142890),(1964,8117553796212875280533),(1965,1720514703014764603),(1966,14094321384196227981422),(1968,72846082657525255842046111),(1969,7084387493899240202298),(1970,94569275605140),(1972,12617883817),(1974,105561237291063),(1982,115461271246282647860666462),(1983,38387010703933830901194777),(1984,1720514708115996782),(1988,7822284278442500808763),(1989,1540282755311919129),(1993,111228259710937055728861288),(1996,103371644034197779305365586),(1998,103371643980144688172253238),(2001,103371643899063402742136914),(2004,139652204838995),(2006,8486367067297953923135),(2008,1080994218401947820),(2009,106663500800151),(2010,1013430876733325465),(2013,14094393464882962882654),(2015,138544975421525),(2016,8486367065097252626491),(2017,1058463024514875541),(2018,14094237844),(2020,127006345191599),(2023,1085497267535339696),(2024,1711491017931202620),(2025,1540287703718469705),(2031,13422616647),(2032,60450349732858667509465170),(2034,8486358058452586397858),(2036,9187491980684071444640),(2039,8228243272802927886523),(2040,767592344971126034494074978376),(2041,12987588745134716190793),(2045,1724984222882439260),(2046,8265096218101628436561),(2048,16980213924),(2050,8633923006041897058458),(2052,74961665948361060815274180),(2059,15168397474),(2060,4686036005156035461182),(2062,140203907571919),(2066,999919528095088794),(2067,986405430275440794),(2069,103365100150937),(2070,873798943896707223),(2075,8634112156673470488634),(2076,756688308402659385),(2077,113262651170966),(2078,140203505017057),(2080,1908857),(2084,8560262138234816569415),(2086,139104060408012),(2091,129206911778965),(2092,8892344059559652171935),(2095,1013416031648350361),(2096,8892393622246639665310),(2097,14832599197),(2099,1085479673335890089),(2100,15436677241),(2102,16980517089),(2103,954852741670437013),(2109,990909030104375449),(2110,1319069),(2118,16980336853),(2120,140203706294491),(2121,106663500783765),(2123,14020534418896909189245),(2124,1148548761561604255),(2129,11437846116895210397755),(2130,67103500542409232119693461),(2131,140203705950383),(2133,1540357530625753161),(2135,1540357530626621534),(2137,6937351674980158240907821528309785),(2140,1148550411030372527),(2141,1878129702909657138),(2142,114856808165305007630811195),(2143,7121298999746791547040),(2145,972882533544042632),(2146,623993719557086362710129983644),(2147,927845989125308569),(2148,623994324130717185557332091084),(2149,1148549310444986551),(2150,1148549311518851255),(2152,1080995317913796767),(2154,1148548761762848943),(2155,5172640919135237649581518840619194),(2159,1080994217730908366),(2161,139653682085999),(2162,136905372541081),(2163,16711753897),(2164,1121519466746282136),(2166,8634031051746929598548),(2175,140200484659367),(2176,140203907276975),(2178,16712081609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210a019c5351539 0x31645988f311d6 0x6de009852b0ea9 0x42440a7865f21ad) (w 0x43521c1c0130a56 0xc1a1cac02d219a 0x236c1ca81bd2172 0x14ac20d81b70706)) (q (w 0x69c06241bd8026 0x4c295841b0cda 0x20fc85c8738834f 0x10ec3a34307918a) (w 0x194437181e50d1e 0x42e445d40c5818a 0x20c0d38307018a 0x4c29581b70836))) (q (q (w 0x81c16e83168107 0x34bc415828710e2 0x87c2ff85191626 0x3140a788d4818b) (w 0x159410f870f0fbe 0x231c422885b088a 0x6dc0418895119e 0xe5420d8049037a)) (q (w 0x31c2041c0130a56 0x98c40040c58c12 0xa046bd41a79036 0x181c38441b795ae) (w 0xcc01741bd8c0a 0x20c71381d88067 0x20e04180330026 0x20c333901d1bd5)))) (q (q (q (w 0x362c0194083917a 0xbbc6678e268067 0x4c2958a8d0066 0xbbe84c802e8503) (w 0xafa140c2810105 0xcc009852b137a 0xbba019c0830502 0xcc44c88bb0c86)) (q (w 0x20c14080130a56 0x20c009852b1b12 0x94c4084033917a 0xa061e388928107) (w 0x3ba476b87c31f25 0x1b7431385a30b82 0xa542958d0d1506 0x4c0198027207a))) (q (q (w 0x2b7441142bf8092 0x22ea183c86905df 0x14ac0138a83057e 0x1ab400980330092) (w 0x106c32b42bf8066 0x14ac02480270cce 0x4e15f80330026 0xf541a240339182)) (q (w 0x2e2426387828093 0x9215fc53f114e 0x8b467e806103a6 0xe0e27c8c40868b) (w 0x29a1cac6c90d8e 0x29e03084891c1a 0x2bf21dec4511809 0x102603883c78246))))) (q (q (q (q (w 0x22fa208c10905f1 0x1c03e441b9136 0x238c74f437786ee 0x10be1f58691083f) (w 0x10d60a88167032d 0x118e005843f80fa 0x1ab4234c213083d 0xb40148376894f)) (q (w 0xda4231437782fa 0x2acc039816b005e 0x6646bc813f06ee 0x92253c015094e) (w 0xf8c254c9591cfa 0x2ca41d183a10252 0x264c18a44af802a 0xb401482070332))) (q (q (w 0xc54122817c896b 0x229225bc4b50332 0x5f2276c89b098a 0x84c345819903e2) (w 0x5441cf83eb083e 0x107c2e48437094e 0x1466248801500e6 0x172421b84a7073d)) (q (w 0x2c1a3841f002a 0x25640a884910a32 0x36fc6bc813f096e 0x25400a82130b92) (w 0x1afa253c491083e 0x328c45445199136 0x14643f28787113a 0x19425f8525917e)))) (q (q (q (w 0x275411689f3050e 0xfa400580450086 0x36c4243848d068e 0x24c25385c3002a) (w 0x14ae214839e808b 0x6142ce453386da 0x2c5af831506d6 0x12d401780710212)) (q (w 0x546d880950466 0x25604984a70b86 0xdac73f84550a49 0x194038800b16be) (w 0x5b410381988a4b 0x5402285328a6b 0xbc77784a70b86 0x129c2e185350126))) (q (q (w 0x14944ac4045802a 0xac04a8287055a 0x129c2e18db1008a 0x11600a848d090e) (w 0xf8c4ac90bf0049 0xdac02e83a30742 0x424091800b1652 0x546d8804500e2)) (q (w 0x267c03e40718b86 0x17c02984070ee6 0xbc1b684af0746 0x542e1853500e2) (w 0x83425b4071808a 0x3c341a38959004a 0x1f4103893a812b 0x2541d08369005e)))))) (q (q (q (q (q (w 0x174048843f1e1a 0x1c4022801500a6 0x5440b5837680fb 0x541038d790332) (w 0x25602284af00e2 0x1cc0be84690331 0xbc1b48463000a 0x1f42578987012a)) (q (w 0x1ce0388045002a 0x8a438d86ad083d 0x1d400a8109051a 0x1cc0918b2900e2) (w 0x246c1407d808a 0xac0918d5700fa 0x1c4022801500e6 0x1c6156822a808b))) (q (q (w 0x13b422f407382a2 0x172c750407d888a 0xdde15686cc812b 0x92022c0950089) (w 0x4a4594443f9d96 0xfb4280446380ba 0x437c1f286cc894f 0xe841ce85c90852)) (q (w 0x554762439d868e 0x275c1ce84af804a 0x118c039800b055a 0x5402280a300a6) (w 0x81c1568316896f 0x2cdc0918369005e 0x28c02980730016 0x3132276c015008a)))) (q (q (q (w 0x2e2433f8bbf11c6 0x275c27682dd1326 0x81c1b58357055a 0x2cdc0918369005e) (w 0x17c23180730016 0x11400a80a300a6 0x3a840aa828c89db 0x2732292c00d1be2)) (q (w 0x14942768dbf03de 0xda4017820718d2 0x48c4eb84b706d6 0x1cc00582ad166e) (w 0x28c029805f08c6 0x14f20f7c015008a 0xda425bc5390026 0x940aa900089db))) (q (q (w 0x2c0f784ed073a 0x118c4eb82ad00e6 0x48c00a80a300a6 0xba0f7c045166e) (w 0x12da0b2c15102ca 0x2cdc091801513ae 0x2545c1439d808a 0x1dea04ac015073a)) (q (w 0x228c70d807d0a16 0x22a41cec6a1112a 0x238c1ce44ed8b46 0xda4005439d9152) (w 0x6646bc83a3027e 0x149600a82130862 0x12c4eb84ed073a 0x54051805300be))))) (q (q (q (q (w 0x7bc0228b37021e 0x8346bc45399602 0x10a4012853d82aa 0x542e1836d0746) (w 0x149420f454d88c6 0x275c29c800d1d42 0x114051805300be 0x3412292c54d002a)) (q (w 0x3475084b91b2a 0x10dc356839c8a73 0x34141468155004a 0xbc634810f0096) (w 0xdac19983310a72 0x149409181650016 0x118c02f81ef012a 0x54051805313ae))) (q (q (w 0x13b2146c045166e 0xcc429c828d0b96 0x275c005836b0666 0x43c02f804b08c6) (w 0x48c292816503de 0x28c0298095166e 0xe7204ac045002a 0x92146c5c90b96)) (q (w 0xe8447c83e30336 0xa3614683a19a0a 0x542e18535005d 0x14940228b370246) (w 0x3475083a089db 0x149404a84ed051a 0x12c02f810f03de 0x28c4eb8463166e)))) (q (q (q (w 0x2a04ac045002a 0x10dc1cf81ef868e 0xf941cf428d802a 0x2c49183470972) (w 0x54750828d018e 0x123425b84870922 0xe742e4828c8743 0x124404d84a90742)) (q (w 0x59404a8487091a 0xa340124165802a 0x35e2146c0150336 0x27410384b50452) (w 0xbc1cec045002a 0x25424881651d42 0x1a2c1f5839e82cb 0x664696841f086e))) (q (q (w 0xbc25482071d42 0x124400a816500a6 0xbcc0cc4165812a 0xb643854207802a) (w 0x35e4103822905e7 0x2542488ea108d2 0x54091809d0052 0x4a457e43a1808a)) (q (w 0xe7a231c04500ba 0x3a842348429085e 0x25424880150952 0x59623183a102ca) (w 0x11a46bc8229063d 0x59404d84911d42 0xbcc0be4165812a 0x3efc22f417d830a))))))) (q (q (q (q (q (q (w 0x11144f8878512de 0x81a179c88d1152 0x84c17989a31546 0xd5c1c68389083e) (w 0x1234248804502ca 0xbca0b2c095090e 0x81a179c487091a 0x142c4934389873a)) (q (w 0x1a8444a88a31c36 0xe762d1838d9152 0xe2410988e30719 0xbcc00989a3073a) (w 0x121c248848d008a 0xbce0b2810f012a 0xa346bc80091761 0x118c10985c91b7e))) (q (q (w 0x12441798357083e 0x43c04e8053012a 0x596022801502ca 0x2bf411983131af1) (w 0x2c3c20f42f3808a 0xc44124820703e2 0x118c25480950922 0xbcc0c2804515fa)) (q (w 0x22a2103c1650096 0xbce3f487a10a86 0xd1c01783690a55 0x254248841e8713) (w 0xe761ad88b6871b 0x84c6df82070459 0x5940258ea1071a 0x1b320b2c0950922)))) (q (q (q (w 0x81e15683e507ce 0x2ec425a817d0711 0xab404a80530136 0x54400a819902ca) (w 0x118c6bc8155004a 0x1a720bec16513aa 0xd1c516839f0666 0x14c039800b040e)) (q (w 0x5f4106802513aa 0x1ce0b28463002a 0xab40bec18f063d 0x275404d82ad0456) (w 0x1ce04a816500e6 0x63e03985c30a79 0x2c1b58347073d 0x36c410389d500a6))) (q (q (w 0x9403980150b86 0x225a103c463031e 0x1df43f0807d0a32 0x151c33a87c50f86) (w 0x7dc6f082871dd2 0x36c46bc89ad0456 0x63c03980150b86 0x121c103848d1152)) (q (w 0x61418f420d812a 0x1674313820d0452 0x15c419d8455168e 0x105c243848d018e) (w 0x1cc2e1839f07ce 0x118c0c78025002a 0xf1c04a809b0096 0x14d4022800b0712))))) (q (q (q (q (w 0x1cc00a85c31b62 0x312c231818f004a 0x542e18db103de 0x118c0c7802500e6) (w 0x7be189822c830b 0x8360c280530459 0x121c32e86550c65 0xbc04a848d040e)) (q (w 0x14d40c280530812 0xc4e00a80730b86 0x230477889bf16c9 0x105428486df117e) (w 0xc445eb83130bee 0x6641068287052e 0x14cc06383eb03de 0xbc57e842906da))) (q (q (w 0x12340c280530812 0x391c00a85c30a6a 0x63c012804500e6 0x254243820708c6) (w 0x192c1f5868a812b 0x2ec20c2c4370a66 0x274029828d06d6 0x35e40c2802f0246)) (q (w 0x9404a82131d06 0x170c29a8db1031e 0x54022846300e6 0x1bc0008366808b) (w 0x1d842228bc708ea 0x42c25b40018de6 0x1ce4fd8f8080a7 0x223444e84c51151)))) (q (q (q (w 0x45e2648116812b 0x920c2c0691945 0x3d8c369418f9ed2 0x33470c41ef95aa) (w 0x1aec35f83cd040f 0x38407d8132841b 0x5ae0b58d4e851b 0x1d408f805d0139)) (q (w 0xc4e2228ae0823f 0x147441c82c110c9 0x22fa199c6d30da2 0x2d9c7b14347991e) (w 0x198c404436797a6 0x1af21c6c7f30e7e 0x4c18943a18bfa 0x259460543c79f52))) (q (q (w 0x8721f3c5131336 0x1b244c78f1f01ba 0x1a7210ecced0546 0x198a204c57108a2) (w 0x1fcc39f8787160a 0x202420fc5131372 0x76c0038b4e885f 0x2aec123824902ea)) (q (w 0xf4256446396aa 0x112415f403d8faa 0x4fc01e42bf914e 0x3c3a256c24908d3) (w 0x12d64348809163e 0x2022264cffb15a5 0x2d4c78c44ed830a 0x149600f85028a33)))))) (q (q (q (q (q (w 0x2304295c0131139 0x14d668f83f68a67 0x14d4289869314d9 0x1fda29cc62f0b4e) (w 0x4c41c453d975e 0x151e289850b1092 0xd43c885db0945 0x1e3c3068051006e)) (q (w 0x25bc223845d07ae 0x1bc400e87210f76 0x11740e080d107ae 0x25bc2238c910d76) (w 0x325c5c040d18fc2 0x9240ba803c8947 0x180c0ff454d848e 0x258456784a683ff))) (q (q (w 0x13d42364567934a 0x153c349818289eb 0x1a469e8bd88307 0x112428e8a6c8a9f) (w 0x84c2e48ade8afb 0x164e1ea845c8b23 0x301a2cbc2b30d91 0x73c10b459d8a1a)) (q (w 0xb7c16e8ccb063e 0x1b840718aee8b43 0x17422d0c5a10632 0x269471e85a10916) (w 0x16864b082ad0d5e 0x16964b6875718e9 0x24c22d5d0c305ed 0x1b2c1f68cc90392)))) (q (q (q (w 0x382a0e4c2a30d92 0x2efc0128c37007e 0x1b2c1f6800520c6 0x11a2d6c2a30d92) (w 0x16b40e4801309d6 0x21f20e4c2a30d96 0x202c46288ab1356 0x232c39588868547)) (q (w 0xbda275c8d911a6 0xfac23545ad805a 0x1b7c20986e088d7 0x112c42945b199d2) (w 0x43b4449444b90d2 0x13e42ba83c48b67 0x318c36385f50bee 0x1b240e384e50c86))) (q (q (w 0x173e6a08abd0c1e 0x13ee36584fb177d 0x2a022edc51d14fd 0x1ab22f2c4470a3a) (w 0x14bc6c445a18b42 0x25dc6678609805e 0x108c2638ada8c27 0x1b440ef86d48c2f)) (q (w 0x18ce3ab87de8c4b 0x219231ecbd70bf5 0x3292326c8750026 0x32aa328c51d1366) (w 0x13d232acca512ca 0x339227ac05f0906 0x195e28682cb0c4a 0x12d2333c1c3042d))))) (q (q (q (q (w 0x19be45488bf171e 0x21ac41f89f91015 0x15bc617467590aa 0x1a061b68b708cff) (w 0x102c7578e4112a1 0x15bc3258a8d1aaa 0x156c21d84988d67 0x16f433f455b8aba)) (q (w 0x2dc25f467f82de 0x1a2c1ed85f2816f 0x1ad6320856f0c22 0x11c236cc1510779) (w 0x8b47778c8b07d6 0x11245798b588de7 0x228c422885b0a3a 0x12ba37bc8dd1022))) (q (q (w 0x102400544af96fa 0x8b4115805b02a2 0x1bde37d86f68813 0x1872388cbd515ad) (w 0x16f463047199256 0x17c11480190e32 0x15c4228833b0de6 0x12bc1f583e10016)) (q (w 0x114c238433b8812 0x84c0ca405b80b6 0x32e437b44518b7a 0x170c00c8193061e) (w 0x1a742278e370b36 0x114430e85e91b9e 0x5442b98d610296 0xa5c19d800902d2)))) (q (q (q (w 0xfac1f6805b0812 0x1124328405b895e 0xcee31588d48297 0x12bc1f689a500b5) (w 0xfae2c2862080b7 0x20f2204cf130d49 0x96c42444539442 0x132c44e4585902a)) (q (w 0x194c31e81be8bd3 0x74c0ab462b8ade 0x194677686768c7b 0x1bce2638c2915ed) (w 0x324a37bc1b50505 0x11741a0804f009a 0x4c2026c447191e 0x4247f24131a0fa))) (q (q (w 0x3e6238ccc990052 0x1df4189808100fa 0x143452940818f0e 0x1c963e385408e43) (w 0xc4c6358a5d0f7d 0x1cae43b88891116 0x3a7239ccacf0d91 0xfcc397473b88b2)) (q (w 0x14542a080b10e5f 0x9f408282f68a2b 0x1e8460847438506 0x12823a6c8bb0fee) (w 0xd0435d8c91040e 0x1df43f0878f117e 0x81e223879d0f36 0x1f841a38d6d1921)))))))) (q (q (q (q (q (q (q (w 0x1d4e3ce879b0efa 0x157464584f907d5 0x19642038acf026e 0x276436e86e12196) (w 0xba09bc395091e 0x4dc29785310402 0x3ce44b342018b8e 0x23021cacefd08ee)) (q (w 0x2af46758395185a 0x92c0aa82b900ca 0x171c2d18ef3048e 0xe562e080270626) (w 0x230479c8c2d0841 0x8ac62084f919d6 0x92412582b90312 0x120410080270b8e))) (q (q (w 0x6241ca43eb8b82 0x123c10083eb1a4e 0x1a464d42018902 0x22e441e835f18b6) (w 0x22ec43d88b71012 0x9c189848f072b 0xe0c27d43eb8902 0x8041f5838399d6)) (q (w 0x32ca100c5c10b8e 0xb417a43eb9756 0x118c85244078056 0x108666e81c91f8a) (w 0x11ba27cc2e1190d 0x2a9c6e0446f87d2 0xf1227dc6dd0dbe 0x1d562fa85fb07c2)))) (q (q (q (w 0x1a6c2fa840d0bf1 0x22fc0fc86bc8eb3 0x189c2fe82870572 0x19f4030841a83f3) (w 0x41426180eb1da2 0xae480c80ff021a 0xbc0fc86270bfa 0x2c6c2f386470c8a)) (q (w 0x190c46086430c1e 0x16b20fcc60f117e 0x293463545ad8056 0xe4e1c987ce8bcf) (w 0x2662323c40f15c5 0xba201c3710806 0x1fb453745318a62 0x79410b467d991a))) (q (q (w 0x12da3b0c319063e 0x1b7c86887738826 0x16d4646477b8dc2 0x14c629785308eff) (w 0x1b2202bc0570015 0x8b23d3c6c7175a 0xab44c7868301be 0x8c6118886081bf)) (q (w 0x315a079c05d01e5 0x299c51046838a16 0x301a3d8c06904ae 0x14bc017453d8a7a) (w 0x1eee29881368f6b 0xab41589063177d 0x1ce615a87388563 0x129e36584a70d91))))) (q (q (q (q (w 0x2024454854f1079 0x10961f984248a9f 0x1dfe63587c70efd 0xaf42ce8ba90615) (w 0x27644bb87b48617 0xa44f547b5a202 0x1f463e884948f8b 0x1b7a03bc0770015)) (q (w 0x12dc0a747d9821a 0x43436e414f805e 0x14c437047dd8dbe 0x1fbe39f8ebe8fc7) (w 0x1ff601580290cd5 0x112c3ffc4491139 0x16e43918026902b 0x28cc3df47238d5a))) (q (q (w 0x214c43d88b72146 0x20743df88249033 0x20a639187fe904f 0x1ab42e2906d0929) (w 0x26d4454482b8d5e 0x23045c5882b12ba 0x20a435685b9116e 0x171443d845b0392)) (q (w 0x432c558482b8d5a 0xf94346864f029e 0x440436282150f4e 0x257439186ad0b8e) (w 0x20623d3c61b0bc6 0x25743d38819971e 0x1ab42e285b90b8e 0x20ac22d88290e46)))) (q (q (q (w 0xc6e18d86e08f4f 0x1b8449e82e9029d 0x171c10e87a69063 0x171c10e47a78d5a) (w 0x14c4874421d8d5a 0x1e9c22d86ad0b8a 0x440418d882b2202 0x41b440c431b9056)) (q (w 0x16e42e3821d0636 0x20a439186ad0b8a 0x37e06f8960843b 0x91c5a7800502f5) (w 0x37c10e431b8492 0x1ca43df40df8d5a 0x26bc446421d86be 0x103c50740df81be))) (q (q (w 0x43425b85b116e6 0x15bc65c8653151a 0x2fdc58b84188e47 0x317a394c56f03d6) (w 0x1c9a305c60b051e 0x23e04784cd1252 0x322266d0e30da1 0x30cc14282a70086)) (q (w 0x43443328e0503da 0xb9419a86df0826 0x1ae03586e08087 0xa9e517908d0529) (w 0xf8431081d50d95 0x112a310c6c701be 0x108445488c10a26 0x4c0238e9d0886)))))) (q (q (q (q (q (w 0x112a210c2a7004e 0x1424294852d11be 0x163422184211a1a 0x188400980471d3a) (w 0x19ca210c2a7004e 0x1084225c00b08aa 0x4132210c2a7004e 0x112a2c6c021159e)) (q (w 0x1634031842111de 0x269406f82a7004e 0xc0e18186ac80c7 0x203c4218ec91efd) (w 0x3f12210c8d910b2 0x1b2c0ea8fb11eb2 0x11c4be84570d8e 0xa9c013801300c6))) (q (q (w 0x19f4411406381be 0x21a445489fb0897 0x214c460887b13ca 0x1084437458d9176) (w 0x18865f68f548843 0x19961538bcb004d 0x22a44fd844b10f5 0x214c4f288bb10d2)) (q (w 0x37c15380470066 0x269400980630cca 0x2574153802712fa 0x108c29e406380c6) (w 0x22a443d88531d26 0x11c46088bb10d2 0x130c06f82a70026 0x112e03184e50cca)))) (q (q (q (w 0x115422b8ecf0455 0x1636009858c88af 0x73c18f809b1bed 0x112c4ee86af0f02) (w 0x26e03184ef1242 0xc7c18b80ff1995 0x27743c0844b839e 0x18c27784e51242)) (q (w 0x1e1c85946658136 0x212c40088330e7e 0x2304310854f0fe6 0x26c1b38421111a) (w 0x1394332869d0ac6 0xacc22b8013008e 0x18c15380df1242 0x165406384c08843))) (q (q (w 0x118c6f48f4b092a 0x2d7c2108fc50d62 0x9c00980470d3a 0x115c33284e501be) (w 0xa9c03189210566 0x163204dc09b002e 0x4c023809b0b7e 0x199427280df004e)) (q (w 0xacc7b482a700c6 0x9a023c0631242 0x151c41d406392fa 0x33cc4a9859e8137) (w 0x31e2b884b917f2 0x1ac2153ca8916bd 0x308a159c0630902 0x25f41598e390026))))) (q (q (q (q (w 0x295c462442180c6 0x13ac79c887b0a6a 0x22a422bcee91d4a 0x16400980470b06) (w 0x187421085a30b96 0x10864be8063008e 0xace21085c70565 0x1742231c05f18b1)) (q (w 0x43450344e58842 0x151e155831489d7 0x17ec2cc814518f5 0x15bc3298ccf037e) (w 0x163615a822c8a9f 0x127c0658325121d 0x2b438345958942 0x18862638720815b))) (q (q (w 0x1ba332c01b1099 0x147c01d823903ba 0x258c23c83f70b0e 0x111c3c287a91fa6) (w 0x150a037c69506be 0x394a067c0cf01aa 0x51c64c41dd83ca 0xfb436441478496)) (q (w 0x1ef43154239934a 0x130c4e043f78ade 0x6c420c462b8daa 0x77418c41b1805e) (w 0x44444741dd863e 0x22ac101830a8223 0x227c412880b10d6 0x222a185c8c510aa)))) (q (q (q (w 0x213c40288630612 0x14c2184c8971112 0x196e37086df0cb6 0x196c17482e70c11) (w 0x21843c188348ce7 0x20ca33ec8791006 0x2d04400881b04ae 0x362c17686088e43)) (q (w 0x1efc03488028c13 0x1e067d18f9d08ee 0x1e0e5018a1f10c1 0x35e07080d70ded) (w 0x3863688bcf1e05 0xa0231ac4c50c69 0xa06447884f0b66 0x32203cc00500f1))) (q (q (w 0x1c0644005800a 0xc6018800a800f 0x2a01fc03f0015 0x2e400540418082) (w 0x2e63298a348017 0x1852064c44f19b9 0x2fc0d5445588aa 0x3e632980f88357)) (q (w 0x3a8230ac21f1801 0x194c1fb44e589ca 0xafe20f82be87ef 0x1c1237dc69f0df5) (w 0x15942ed45a78b4e 0x1c162898d648bb7 0x23a03ec45b00f9 0x4c021404f809e))))))) (q (q (q (q (q (q (w 0x23e35b85608087 0x12da2b0c3bd0d39 0x15cc78647a79842 0x362c3f147bd8ae2) (w 0x344647480f8c12 0xb6c18b40d192de 0x260c07e8e2e9033 0x84c16d89a31032)) (q (w 0xd0c3ad842681fb 0x14c44cb8e268687 0x9ce13980268eb7 0x33aa40cc4890d61) (w 0x32ca414c4ff1c66 0x1bfe263850b0dfe 0x1eac23d89c31315 0x20ae57687f30f0e))) (q (q (w 0x2902341c4c50d05 0x2a4241bc9330d2a 0x42403c48398b6a 0x210e123824b1077) (w 0x210a424c25d144d 0x4246e5484b82ea 0x1992426c2470496 0xb6c391484f9796)) (q (w 0x33843ad48519972 0x215609689828eb7 0xb0e29182c30da9 0x91a291c5bd1a05) (w 0x40c00348579afa 0x40c00248599f66 0x19246a9410390b2 0x2176218868690b3)))) (q (q (q (w 0x101454148878b76 0x1b8a44ac6490d0e 0x84401248998a62 0x256418c83170256) (w 0x91c6a4822a9137 0x208c4048257107a 0x91c6a48c5c914b 0x95c40448a79842)) (q (w 0x1ffc3b148cb9046 0xf2120c35f0482 0x54c0988c991842 0xaa41088ec5063e) (w 0x92a098c9f70046 0x54e0ab8d4900f2 0x11942338ed307dd 0x3b1462e830f085a))) (q (q (w 0x4c40a9822b045e 0xb6401789f70d5e 0xc6c120415385ae 0x229c45287c5052e) (w 0x91c0ac8ea50b46 0x17f40a9824900ca 0x171443d89f7116e 0x3ba4465883d0d5a)) (q (w 0x208c4048263117a 0xaa409081308483 0x17f40a982410046 0x208c13188bd1dd2) (w 0x21a4465883d1012 0x486411880904ba 0x230487185351151 0x2e3c37c87be8263))))) (q (q (q (q (w 0x227418984cb12ba 0x21ec5cf8027111a 0x27dc8728ea5116e 0x208c434825f117a) (w 0x90645f81211dd2 0x1f5212ecb8f215d 0x51c34e430f9d9a 0x51c0498fc4828f)) (q (w 0x2e7c006830f08b2 0x364fb86af12ba 0xc4c3e7878b04b9 0x22dc4b7806e8127) (w 0x87c42982971e8a 0x25744fb80270126 0x2234013889d0996 0x17b4006883d0cca))) (q (q (w 0x43944fb887b1d4a 0x904090807f1dd2 0x149c07b400d917e 0x3de2468c3c80df) (w 0x22f40a3ce1d0d41 0x1b7a18dc00d061f 0x221c0bb43ef8c9e 0x20f4559895317aa)) (q (w 0x208c00688bd04b2 0x3ba4120831b0242 0x41045a341778bfa 0x91c0ba902d06de) (w 0x3f2401789530492 0x3ba4120831b1566 0x96441e812102ee 0x36411800d117a)))) (q (q (q (w 0x48645c86070e0d 0xa4a0bbc6371171 0x181417e81c1174a 0x2b5c47884088483) (w 0x19e46378853111a 0x22dc17e88690482 0x1a8435f87cb1172 0x1e743cd877d0fc2)) (q (w 0x1adc352800d06f2 0x1b440bb86d50572 0x1a2a0bbc8a91d26 0x168c43482418426) (w 0x150c20b83010d42 0x1b4431381770a82 0x22a459f85fd0daa 0x1adc352800d1d26))) (q (q (w 0x1bc40438be682ef 0x70418280cf08f6 0x10742a0854306fa 0x1f843d086a10d7e) (w 0x1fcc3f887f70f0e 0x1a9474988a902ee 0x644f48408810f 0x11340cf83ae82ef)) (q (w 0xdf409084750d26 0x18e408e85450bba 0x743b886e90342 0x7630386f10e62) (w 0x5640b782431079 0xd5c23b859f0d2e 0x15141c080f101de 0x3b44a9868b082e)))))) (q (q (q (q (q (w 0x5dc03f8011003a 0x2cfc2fe88690426 0xf64352800d02fe 0x1ecc3b3873f098e) (w 0x1f2c45b85a30fe2 0x1241bc86b70d42 0x181c3c381a109aa 0x1e8445c81bd0e06)) (q (w 0x21c26d8e930fee 0x31a008c8a90fe6 0x40240b7869d1836 0x22dc0088255107a) (w 0x2cfc35085a30f96 0x1a94006869f06f2 0x131c44e844f0986 0x21c26a888d0d6e))) (q (q (w 0x2b5c41e40119152 0x1ba415c8639158a 0x4426d86d50da2 0x181c4548e93010e) (w 0x16dc41188b90c0a 0x761bc87cb116e 0x1142024cbdd0d21 0x82c34440c782a2)) (q (w 0x2cfa076c953005e 0x32a407640ef93ee 0xcc5c740f192a6 0x4c443d40338a26) (w 0x1e3c2ec849e823b 0x97443d87851a3a 0x1abc2478491171e 0xc4c45b8ea51172)))) (q (q (q (w 0x2234013889d0996 0x2bfc2f64131973e 0x162a098c1310b46 0x127c2ca85d90276) (w 0x25bc3c787ad1942 0x249c3c28789006e 0xd7c44e825d0126 0x9c43d8033088a)) (q (w 0x12444548e9b111a 0x1814303848f0912 0xce45b8ea51172 0x1ffa01bc4cb01a1) (w 0x32f409840938026 0x27dc019c033167e 0x337c70e40d1967e 0x1ed459f41318b46))) (q (q (w 0x230487185e48277 0x2cfc65f887b0276 0x9c44e88b71d4a 0x25bc026413b911a) (w 0xe4c3c2822102ef 0x5fe26580691212 0x20f409d85a30d59 0x32fc43d835f02fe)) (q (w 0x3a9459f88b90c0e 0x22340198809116e 0x30840138313113a 0x28ec4e3413b81de) (w 0xcc404417f8c2a 0x1a24596866a8067 0x3bbc0738506833f 0x12482c41a1895e))))) (q (q (q (q (w 0x272c434801d0426 0x208c41e8b3f0bfa 0x3a0c434401d8b6e 0x2cfc404801904c2) (w 0x391a024c6b7001a 0x340b7804900ea 0x12635b83790d4a 0x25a405d838b0d15)) (q (w 0x424017895303ca 0x38542dd8ad71c8e 0x17f459f80bb82de 0x7964fb88bc837b) (w 0x6f40068b3f0d4a 0x3435241bd8d6e 0x6f60de887a8487 0x391a12cc9531551))) (q (q (w 0x32d44048571205a 0x1adc00682610436 0x22f43528b3f0c96 0x12445e421b90d2) (w 0x27dc59f8953037a 0x18940904049967e 0x16f40b7859e84bb 0xbf620786dc8527)) (q (w 0x15c41b889f70435 0x2cfc2de8cb50526 0x86e02481bd06f2 0x22f218dc6051171) (w 0x208c00680ef1446 0x1adc0de821b01df 0xa4c2b88ac28437 0x3bc2de8cb50426)))) (q (q (q (w 0x6f41bc80490436 0x12659f85fd0d6e 0x1adc59f85bd0485 0xc6c165825c81df) (w 0x1a2c1f28024837b 0x12dc10581a500da 0x136c0de406d805e 0x3a4c45480870022)) (q (w 0x90468441a59182 0x69443d8e150862 0x2f4036802d07e2 0x20f414b890304fa) (w 0x3bc07889530092 0x1b600985fd167e 0x6940dec88710f5 0x1b4168802f07e2))) (q (q (w 0x3c44a98049107a 0x4c2fe8b3f01de 0x96c022880880db 0x1a940d2c87b001a) (w 0x22a441e89c70022 0x214c008c6b71182 0x3c4024801300da 0x1b62fe8b3f01de)) (q (w 0x3bc07886cf0021 0x4602485fd167e 0x2232076c89501d9 0x36fc478887b040e) (w 0x3412d816d1012 0x1a2c20b8d6b0d4a 0xbec024883d0416 0x1b444e850d098e))))))))) (q (q (q (q (q (q (q (q (w 0x3b4460801110a6 0x3bc07888a90d6e 0x4659f89530bfa 0x4401780870379) (w 0x227426380ed1182 0x254c07888a900da 0x460778b3f0bfa 0x17f435b8d030485)) (q (w 0x9c2036c0ef167e 0x7435040878872 0x230400880ef0092 0x69459f806d0c92) (w 0x1adc024883d0d4a 0x761438c728023 0x4443480490111 0x12629886dc8023))) (q (q (w 0x440f2406d954e 0x3be47554011967e 0x3be0c288a881db 0x36f2078c011116d) (w 0x84c3a381a58876 0x6f659f80f10bfa 0x6f40f2c00d1ce9 0x6920dec0110d6e)) (q (w 0x1bd418b41a58426 0x10c42a08a990f36 0x38740988213082e 0x2274263850b0d42) (w 0x4459f85fd0026 0xc72098c1bd1152 0x84c681819f03e6 0x5960b28408833f)))) (q (q (q (w 0x105c2a2810f033d 0x1e842d18b3f0bfa 0x2bb40088e1d0fee 0x22a409888c11d26) (w 0x67e07888b9037a 0x81e09a839718d1 0x81c335840d0971 0x67c34587fd0ee6)) (q (w 0x130c263889d089e 0x168c2fe86bf1fa2 0x1fc43f08b3f0426 0x3a4c45c8aed02ca) (w 0x3c409888c11152 0x1adc00881bd1c3a 0x109c1f88bd4833f 0x1bb40878775062a))) (q (q (w 0x1ae40678cc50a86 0x1e840b2819f050e 0x22e43038aed0fee 0x2cfc3368e1d0426) (w 0xde407880110636 0x4c44608e931152 0x33e35081bd0d6e 0x1d1a098c0550145)) (q (w 0x2e62067c0f1019e 0x4ec45441658026 0x33c45e8165033f 0x33c09d88bc82cb) (w 0x59428988c08277 0x59606788bd033e 0x33c45e9105167d 0x132c7528322833f))))) (q (q (q (q (w 0x44013889d088e 0x6f606788bd111a 0x60441e814d18b9 0x45c090815d02c6) (w 0x1e6c3d4808d06ba 0x6f439387350eca 0x168c411800d001e 0x34440486ad1556)) (q (w 0x22a40cf887b1172 0x9c44e84cb0276 0x3c4008831b111a 0x2cfc35b80cf117a) (w 0x19460a408d82ca 0x17f455581530492 0x22f40b28b3f01e2 0x2dec41e40d1819e))) (q (q (w 0xd7c0b2807f01a2 0x79c44e40d181e2 0x1efc06884491012 0x2340b280f10bfa) (w 0x91a068c0cf117a 0x5640af883d02a6 0x168c2e385871046 0xd7c0088ea50bfa)) (q (w 0x22f40468b9f01e2 0x1eb43568b3f019e 0x33c45e80d10f12 0x3444c6887a81a3) (w 0x23406788bd167e 0x56c3038176811b 0x3f4c10e88b90f0a 0x132c0088ea501e2)))) (q (q (q (w 0x4840ae8732819f 0x13c067851b0a3e 0xc4c62e889d029a 0x1204007888d004e) (w 0x2024411800d0bda 0x1adc4ae8aab0d5e 0x44752831b167e 0xd7c1bc808d10d2)) (q (w 0x142c299404f81e2 0x20ac45c40cf8a26 0x3c41af80131182 0x34602788a9019e) (w 0xc8c4048b9f1119 0x131c37f87850236 0x34444e84491962 0x44752804f1152))) (q (q (w 0x3c41af808d10d2 0x375c5558822809f 0x2cfc65887890f5a 0x3c41af80111d4a) (w 0x2cfa068c04f107a 0x60c6b141179556 0x34445481171046 0x20f4078808d10d2)) (q (w 0x13842a540d1809e 0x1b5445485090b06 0x44013844f1372 0x23443480131182) (w 0x22a420f8032822f 0x1eac6eb88230566 0x23042e981170fe6 0x20f4068889d0026)))))) (q (q (q (q (q (w 0x44752835f009e 0xde4046886901e2 0xcc83488bc8067 0x3ed2019c3790022) (w 0x66c62c84f71c1e 0x355c00a805f1c1a 0x1a941308809090e 0x2cfc35085a31c3a)) (q (w 0x21a4019887b0022 0x40b4051404f811a 0x1f241d2832b2126 0x5421a843b091a) (w 0x28c4ca88a88147 0x272c2d18e1d107a 0x21ec0088b3f0d42 0x223451588090066))) (q (q (w 0x13e0468869009e 0x21a42af81251bc5 0x1a1c327802f011a 0x10ec55185310bfa) (w 0x2cfc019887b0b92 0x378a068c04f1182 0x23443480d1091a 0x21a2068c03310f6)) (q (w 0x20f2078c08d1456 0x3c4404823b071e 0x45e046804f1182 0x20f442982e50a21) (w 0x223406789cb044e 0x21ec0088ea5090e 0x3444548b3f0066 0x234434804f1182)))) (q (q (q (w 0x12dc3b9885c8243 0x17242fe81170242 0x2024019887b167e 0xe8a08bc0d101e2) (w 0x924218902d06d2 0x4d421a8ab1005e 0x2cfc04480150b92 0x3c4404803310f6)) (q (w 0x48608b808d10d2 0x32c209dc08d03b1 0xe8c3c3814d86ae 0x39cc78784310fca) (w 0x172409d813505ca 0xcc43d8015167e 0x22a426380f11012 0x2304009889d01a2))) (q (q (w 0x48408b808d009e 0x147c0338476809f 0x13c0f240678892 0x21ea027c0110d6e) (w 0x22f459f8033220a 0x104c0294033809e 0x13e4d189d9192a 0x346752811d116d)) (q (w 0x26342d185b9009e 0x3c641e8c210d5a 0x45e03583510a61 0x1f8a08ece230fc5) (w 0x381c3c04121954e 0x20f410f87cf0f16 0x15ec42986cf078e 0x12b4123413b8aca))))) (q (q (q (q (w 0x25a43f1415398ba 0x6424081530b8e 0x122c09d848b091e 0x4ee2bd8481091e) (w 0x22e409d897b116d 0x22da09dc8bb0cb6 0x269440a4153823a 0x14c42a481f1048e)) (q (w 0x4c36f86e10a12 0x2e84423415b891e 0xd7c3c5821f08f2 0x22143d487af0eee) (w 0x54c0ad8f1d11a2 0x12041e3848b023a 0x19b4429865b0d9e 0x324445041538276))) (q (q (w 0x1e243f087ad1226 0xa1c23b82810f0a 0x1b8c116850909ba 0x372c01681f11e1a) (w 0x62409f871902f6 0x5642d180651a4e 0x4c12386ad0492 0x1b3c24083c7091e)) (q (w 0x1adc09d866d0cb6 0x1320adc57b02a6 0x56c1ca404d8996 0xf1c245848f0af6) (w 0x19b432d86cf0902 0x624234415b8276 0x91c35682491a4e 0xc74154821682bb)))) (q (q (q (w 0xc1c0b1c1270632 0x189c32f865d005e 0x54c2ff866d10a6 0x5962d1897d0276) (w 0x594371850908a5 0x123c36783c702ba 0x22dc35681658902 0x58c017417782b6)) (q (w 0x21b4371865f0cba 0x25f440689f90a12 0x196c0bb88c31082 0x56c09d866d10a6) (w 0x123c36783c702ba 0x123c404873d0902 0x123c0b2880882ef 0xa2c36041658d5a))) (q (q (w 0x223c4058111009a 0x21f4026c6b7113e 0x87c3c8856d02ca 0x214c245848f0026) (w 0x1b3c24083c702b6 0x17fc0bb87e112de 0x20fa088c13b02a6 0x5740ad811102ca)) (q (w 0x196c45c8481091e 0x1342b68cf08223 0x22e42ff811d10fa 0x4443c2896f0fc2) (w 0xf1c245848f0026 0x214c32d86cf0902 0x1360ad81530276 0xe52088c67b1c09))))))) (q (q (q (q (q (q (w 0x7b408886cf078e 0x1b8486885310a5e 0x13408b86df0242 0x1204245848f0cb6) (w 0x25e04b87e4809b 0x1b3c1e382e50729 0x193c3398481091e 0xb9c01785310dba)) (q (w 0x122c08b804d05d2 0x27e430988688223 0x1e143c690bb0e8a 0x20241af821f1212) (w 0x123c43d88b7107a 0x1b3c24083c70916 0x1cda08bc11110a6 0x1ea4389411d8996))) (q (q (w 0x54e3f083528277 0x122c49e8ed70275 0x14c440782db0222 0x45c17582ed005e) (w 0x37c09b413b809a 0x45c17585310276 0x39645f94117809a 0x1a743ea8cd90082)) (q (w 0x208c3a88bb4826f 0x22fc14488bb02a6 0x1c844348ee910a6 0x45c81e89f712fa) (w 0x123c02682b90222 0x22fc08e88528277 0x4761a3877d0fca 0x3c0a987351091)))) (q (q (q (w 0x21dc4028893103e 0x2794429811d112e 0x564434889d1dd2 0xf43ea824b0096) (w 0x123c009813b1096 0x25f481e81110902 0x3e08b89f70916 0x3c16e85310575)) (q (w 0x1eea007c117009a 0x45c4fb804d05d6 0x158c09b400f801e 0x208c10f82571a16) (w 0x1cec007883d1012 0x444429811712fa 0x123c1e3804d0572 0x1abc00986cf0902))) (q (q (w 0x1b43278940801f 0x364081404d8242 0x44674a829480db 0x45e28585130c99) (w 0x27a208ec9e508ad 0x344454241218b86 0x13e425f876f005e 0x1a7429d8f111df2)) (q (w 0x3f1209dc267089e 0x4c4fd41538b1e 0x22e42df876882b3 0x18a443f415b9176) (w 0x18a445c415d90fa 0x118a0b2c8bb116e 0x297a053c489014e 0x3c45484c70bce))))) (q (q (q (q (w 0x21ec4fd88bb113a 0x5de45c88bf02b6 0x5da0c0c04b0fa9 0x283c1de415982b2) (w 0x1abc24a85d102a6 0x429c017840f001e 0x189c0ad86dd0fba 0x56c2e0816482b7)) (q (w 0x16cc34188a082b7 0x5744a488b70c52 0x5760ac800f008e 0x20e40ff83d70159) (w 0x29c450d80ab0942 0x1e6c3cf877d0f1e 0x208c3168c6b0f3a 0x22e44348095111a))) (q (q (w 0x11c2d1800f0846 0x56431386dd0a12 0x22a443d815d0b82 0x2e7c1e3889d001e) (w 0xfc40ad8b9b1176 0xb6c172802f10a6 0x1f7436f8047214e 0x25631389fb02b2)) (q (w 0x1b2c364844b0ec1 0x1ce453d85b115de 0x2ae016800f0392 0x2b655f8c8b0895) (w 0x170400780ab096d 0x1b7c3ee86dd012a 0x2ae0ac89fb0c4e 0x72433285670b61)))) (q (q (q (w 0x170404a80470156 0x1f7436e84b70b7e 0x27ec007862702b2 0x2e7c056409582ca) (w 0x159c055c9a512c2 0x252056c00f008e 0x32dc7334095979a 0x25435641599342)) (q (w 0x56e2ff8af6812b 0x57636e84eb0dbd 0x9f20b2c84b0fa9 0x10341e241779cd2) (w 0x1bda0c1c5f50bf2 0x62628c81b51236 0x4da0cfc1050009 0x15423641379096))) (q (q (w 0x79672e86be837b 0x79e6488d6d191d 0x35420f8c07903b5 0x7fe1258c990ebe) (w 0xb640ff8dcb03e1 0x7fe6a8803c83e3 0xcf42a090491815 0x277c45f42079436)) (q (w 0x85e5c48ee90836 0x1fcc3be845f1119 0x153210dc41b0626 0xf440c0421d97aa) (w 0x25bc3f9807d1efa 0x20f451087850f0e 0x1f65c488a91182 0x60612381ff0491)))))) (q (q (q (q (q (w 0x296a03ec07d03e2 0x7c65c488b70436 0x1f20ffcb9b1011 0x223410b81ff00fe) (w 0x16fc01383131182 0x1ce4253407d8d5a 0x9c03e82ad0562 0x1f661c86ad0b7e)) (q (w 0x7fe46080271859 0x182c33b8425093d 0x3bb418984cb0b52 0x31444e88b71046) (w 0x1e3c53888bf0522 0x1b443f887f50fc2 0x22340ff88bb181a 0xde4460802710d2))) (q (q (w 0x20f20ffc53f00fa 0x85e61688091f16 0x89e3f9821b8f0e 0x9a0ffccc103fd) (w 0x79445f423b9c62 0x7c408d804b05e6 0x202443488a91176 0x2e243568b9b0b7e)) (q (w 0x8ec20d807d1182 0x15dc0c141e583fe 0x14b44f741f18012 0x431a0ffc4e10186) (w 0xf0c755423b9f92 0x248c07480e5016e 0x90648f86c6816f 0x9061208e1f09fd)))) (q (q (q (w 0x24aa121c50f0c69 0x333c02440c98192 0x20aa024c977163a 0x1964029425d86be) (w 0x2232138c6df1346 0x1dc01742818bd2 0xa4659081028517 0x1c42158c6d91ac1)) (q (w 0x2c01242bb8c96 0xb762798c2a85a3 0x194c2cc82fd02b9 0x30420aec5c10ade) (w 0x11d43c388a90f3a 0xccc14a81ee85e7 0xbf60fe88be83df 0x26e480809b0da1))) (q (q (w 0x16648648b170fb5 0x5dc3a1431b8ade 0x92195c0290056 0x6b405f80b50772) (w 0x1ef411640b5836a 0x5bc56b8e471afa 0xbd40f987288667 0xf464c42f5880e)) (q (w 0x1b521a8c69b026e 0xfe21a9c4a104d2 0x33438642218442 0x127c25081c1079a) (w 0xd762638af70d7e 0x2acc1b4c9531ca9 0xdf65e0855e86e3 0x3da1c0c0451045))))) (q (q (q (q (w 0x73c3b040f7825a 0xe021c5c6c9063e 0x199a1c0c6a50966 0xab41c541e183c2) (w 0x246048822c8717 0xe3e2fd840b0ea9 0x1e21c9c5c90735 0xe56125824705da)) (q (w 0xa141cbc1070ee5 0x257441d439b8dbe 0x22621d7c24b048e 0xee63218d8b0c12) (w 0xf163468dc30429 0x7c666383df03e1 0xf120b9c1730d45 0x45c43343d7822a))) (q (q (w 0x22a42178868822f 0x74e0e98cf887b3 0x8fa1fcc0691011 0x24243b1878d0d2a) (w 0xd7c0af806904ae 0x22ec06f88be82bf 0x57e2d7815e847f 0x128424f8b590419)) (q (w 0x10363c987e50fe6 0x10764af890d106d 0x103220fc6b7047d 0x1a415f8ca30f0e) (w 0x1e8410342bf8892 0x142c00988a2881b 0x92212c8b11d46 0x30ec1dd818d016e)))) (q (q (q (w 0x233a05bc0c304fe 0x24640d5433b8676 0xd8408680c3050a 0x2fe20d5c44f0056) (w 0x4340858fef016e 0x20f205bc1ab089e 0x3aac02a88c107b2 0xb8c084844f0a76)) (q (w 0x30ec16980130356 0x30c05b81ff204a 0x2de01986ba80ab 0x6b479681d518c9) (w 0xf0c2ba8bf91c22 0x6ae02a844f0b02 0x6a408689110981 0x30c02a80090356))) (q (q (w 0xcea02ac44f0052 0x6ae3138bd1012a 0x97c40482b11045 0x81435441ff84c2) (w 0x121c23942058d3e 0x20842da88ae85a7 0x383c83d433b90f2 0x4c5c7436180be)) (q (w 0xbc50c86e0885f 0x13b441e444b896e 0x1c94501444d913a 0x212c1de44538846) (w 0x8c292415382a6 0x464089812e88af 0xa8c3e38a02825f 0x119e15e88c088cb)))))))) (q (q (q (q (q (q (w 0x1582234c2890f99 0x33ec1164475836a 0x3c2438c8dca88ef 0x198c655886488f7) (w 0x12b6034873f0f0e 0x202c4128eeb10d5 0x176a259c8c91156 0x28ec5dd44db86be)) (q (w 0x24ca26ec2570c2a 0x39c2c644e184ae 0x13b622c853a89d7 0xfde205840f07ed) (w 0x13fe0168029096d 0x9c600782db04e1 0xb94714810b0491 0x16a420e874e8a1f))) (q (q (w 0x1032129c2531c5a 0x1f943f4877d0f0e 0x10766b686be881b 0x36400280072125) (w 0x357c141832b1e96 0x399a06cc22d0456 0xa464d082cf0522 0x27dc610895d18b9)) (q (w 0x314c1cb8d528657 0x1e9a1cbc00f12f2 0x174465c82df07ee 0x1ab43578397090a) (w 0x172405142df98fe 0xd3421483a48147 0x65c0e5819887ef 0x59c8168130832f)))) (q (q (q (w 0x946ba8349032e 0xe8a098c01507ee 0x118a0ccc36d0862 0x92a079c01501e6) (w 0x10dc1d241cba05a 0x1a6c23643498b92 0xfde0b78e628747 0x10a63c18a031039)) (q (w 0x2fe2217c42f1d2d 0x3a241dd8a151c86 0x113c34c44638042 0x1b41244511804e) (w 0x8b442982e5133a 0x40a036c2870512 0xe64239451b81b6 0xa417481a88733))) (q (q (w 0x13fe27f86e488e7 0x2b6228fc8e90d49 0xcdc2fc452585ca 0xadc67c8659038e) (w 0x8bc0728ee5218a 0x39634d80130456 0x1dea0e3c13f02f5 0x31fa19bc2db001e)) (q (w 0x302138c33704e2 0xdb41b5875503d2 0x15bc329859b0b32 0x21340ed40c18026) (w 0xb0c31288f6866f 0x154c31e83768a4f 0x208a1bbc38b1096 0x202461687b10402))))) (q (q (q (q (w 0x257400788c1107a 0x1c41bb88b68717 0x22e41c584db0402 0x1ab42d1831310f6) (w 0x230406f8c210d5e 0x34ec44e82af12ba 0x30e44298869001e 0x1c645f81c9117e)) (q (w 0x2022157c1c9117d 0x1fcc41e821f095a 0x214c17d895d03de 0x11c06f80951182) (w 0x19421bbc00f0706 0x1f54025846106f6 0x2c5410085d11096 0x37c04a895d1182))) (q (q (w 0x3c1c18047113a 0x1df435685a30d5e 0x230465287ed0f0e 0x3c1c18047113a) (w 0xbec7ad87f3111a 0x37c04a88c1057a 0xe0c0238313001e 0x6c2100c85306ee)) (q (w 0x15bc294852d0962 0x80443d41b19246 0x1c4157823f1842 0x42038c8bf1872) (w 0xd6471642018172 0x3060ae80c08627 0x57641e82271a85 0x57440082bf1065)))) (q (q (q (w 0x22742868b0109aa 0x10aa0aec8a91182 0x3d3215fc903052e 0xae415f88c10a1a) (w 0x14340ae82270daa 0x22a4460845b113a 0x25947c5415d9602 0x10bc404883d16b2)) (q (w 0x2c040ae829510a6 0x7920aec45b1182 0xda113c45b0d6e 0x1f9215fc5430236) (w 0x441411343778436 0x28fc386415d82ba 0xf34066822790f6 0x111c286849f0942))) (q (q (w 0x7043fb87a10f1e 0x2dc2eb86bf0d76 0x135446087f10fc2 0x116c14a8f0e86f7) (w 0xe0c1bd889c8707 0xdee26a87f10fc2 0xdec460850d136d 0xa541b3899a8707)) (q (w 0x116c1bd8383113a 0xdee0ae88a91182 0xa54429842f16b1 0xe0e460883d08b6) (w 0x27dc45d842f147d 0x21ec1c187f70f42 0x9c0ae88a909aa 0x294405b438388b6)))))) (q (q (q (q (q (w 0x304445d438b812a 0x12b626a874c8857 0x21ec41e87530cad 0x1adc35f86bb0382) (w 0x3d22297c8c109aa 0x28fc05488351206 0x1fa43ab87a10942 0xae445d852f0fbe)) (q (w 0x13544fb84ad0daa 0x574460850d088e 0x22a41c1889d06f6 0x1fa40e086be86f7) (w 0x127c37987950c1a 0xcfc3b687b70762 0xd0428b845d11ee 0x111c336887b116e))) (q (q (w 0x3ad42eb82cb0c4a 0x1354460850d0da2 0x14343688c0f1152 0x1afa165c8c11152) (w 0x1d5c3f284a1003a 0x214c16587790efa 0x135436a8b590572 0x22a4460850d088e)) (q (w 0x3340e08226803b 0x127c25083cd0bae 0x1e8435d80b70d7e 0x1fc43fb87e10f1e) (w 0x143422384d5003a 0xdec41e88a91182 0x760ae8383113a 0x2c601a80cb0161)))) (q (q (q (w 0x22a2065c4ad0739 0x2c044048be5073a 0x10bc45484d50196 0x19423e8a3e8197) (w 0xae4317824910fa 0x1072066cead0da2 0x1fcc3f880810fc2 0x10bc45486b709aa)) (q (w 0x22ea0aec45b004e 0x32c0f2815d019a 0x230435b845b09aa 0x32e00e842f1152) (w 0x212c15c803d0491 0x1d4c6b540cd8daa 0xefc1b78415082e 0x405c816889d0a6e))) (q (q (w 0x91c11d856f02ea 0xae43138bcd0492 0x230406686d50da2 0x32c00e842f1152) (w 0x8b2066c45b0d6e 0x1f8435f828713da 0x3343f987f10efa 0x32c4be88a909aa)) (q (w 0x3d41fd82cc8197 0x1b44312849f0942 0x3364b687570daa 0x1f7c35f82871271) (w 0x135406680f58ef2 0x1434223801d046a 0x3d200ec8a91182 0x1baa07ac8a909aa))))) (q (q (q (w 0x177c1948da90ad2 0x2bc13788f70e1e 0xb2424f84a107f6 0x1d5c36a86d10c4a) (w 0x143400e80f512da 0x22a446084d5088e 0x227200ec0cb0cda 0x32c22d801d14ca)) (q (w 0x32c22d8a64803b 0x135c01a8050815f 0x1e8422f84a1144a 0x1f7c3f4877d0eae) (w 0xafa028c4470fca 0x13543f887f70f42 0x127c2b18d3481eb 0x1e3c19186bb016e))) (q (w 0x143422384d50fc2 0x324438f805082bb 0x150c1fa82ff0e2a 0xb0c313815d0f36) (w 0x3d436a86d10c4a 0x2bc44e850d09aa 0x19b446088a9003a 0x1d8196)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,56826565858343145974355661359375695896),(1,2804229396314603143186),(2,981874339568910491),(3,981891931754954907),(5,873801142919995547),(6,1135035760232996921),(7,17114800353),(8,128658363621485),(9,2089179),(14,1144051209583173717),(19,136904634491092),(24,13020446739),(25,15704498285),(27,15385147569005946118168),(28,103370979861329241501843520),(30,954855490852159639),(31,106663500800149),(32,116011497177237),(33,77078356133926475786576055),(34,110513871986841),(35,139104932937947),(36,1148550411903049921),(38,140203907621051),(39,140202766508215),(40,943393729396104918134455705665),(41,123160269275287),(42,120410818961567),(43,106663500816533),(44,129758010237125),(45,1067480119575584937),(49,136903896236201),(51,188022595510297),(53,140203236507835),(54,9408821362924341174333),(55,1720563082667376671),(56,16711950460),(57,14094456518576549871798),(59,873798943896756375),(60,89620802109591),(62,76775977105058132242473128),(64,8539518434438652831227821796605972),(65,9150269673678358126647),(67,8892344068356080795808),(68,12214804545),(69,4685954936513512513558),(70,128655813484653),(71,72544183289037725239320636),(72,103364898791575),(73,2089043),(74,136905305702511),(75,1715997916094070878),(77,14094321378694710280251),(79,1080990367828877417),(81,8892344063957363138713),(83,9187487472134762209416),(85,1139547609956524225),(86,9408979025202901762241),(88,1270046982769172501),(89,209465488687166),(90,8670884048183659585691),(91,208922913775708),(92,1148547663124029642),(93,8892393620047146705065),(95,873801142920011931),(96,77078208537454788528906422),(98,1711436585461522509),(99,8892371081156141301923),(100,1058472920723415192),(102,8376949631491269743406037684666422),(103,794719),(104,9371999958216128135272),(105,12986944728736788094997),(107,1058448727709327517),(108,76774833280813776695156904),(111,16980582641),(112,115461271246285946663985246),(114,77078319217907683296755876),(118,66196437130213048246780052),(119,1540354223970377753),(120,9187564044874709213238),(121,554663938721336888493671260313),(123,8892344074403931758745),(124,77077692015109374010048670),(126,77077913339988569576775832),(129,119857237680279),(136,136904366055611),(138,16040845503),(139,123158187991104),(142,628949711139100025437411410017),(143,824246153520554120),(144,8523301086196040802440),(151,61146779990770494038151042001816526881),(152,4706053882527096574484179785580697),(154,72846340826355751168843929),(155,8523413692130113421464),(156,126457259958377),(157,8670960626972329730231),(158,927844339857825950),(160,6490965352095059700885056257687612),(163,15436415097),(165,69825095843902),(166,188029843808347),(167,1148550411164696734),(169,1040448624193241240),(172,869298094726373528),(173,14020088508102268952667),(175,3800398614489477750809),(176,13208364209916567019555),(177,72543851081010113146060959),(178,1040432130512060564),(181,1148524020133912745),(184,631420149132809441467375648930),(185,819747499279188033),(187,927844889882189994),(190,8597052036442169319584),(191,4685909876325432614937),(192,954867586889482392),(193,71335294344911141041881258),(194,1540284404982013977),(196,71939757254715705709002906),(198,1058450378587398298),(199,112162803884188),(203,1044930232648515720),(204,72846340961481884079562888),(205,1085495065156329608),(207,981889733067243675),(208,9298167940975871664297),(209,13423149177),(210,8892393616748611903657),(211,7084306412612870471737),(212,8633932013241286017178),(213,72544257080505522325487727),(215,136355549610089),(216,8671010169867437039827),(219,1148544912062865577),(222,66498890031626629506416793),(223,1148547113099509926),(226,37782732329137192483430459),(227,1035923583082487973),(228,16980582587),(229,873798944165216409),(230,7084405511049885106344),(232,1121524415018467525),(233,15906472109),(235,1071985917353828522),(236,12886392953),(237,106663903510679),(238,8855306453474035933344),(240,131953275003048),(241,105561236906039),(242,76776087826070365047169192),(243,1711554783766863957),(247,115461603206614479874809966),(248,71335294322393141763981475),(250,105565331071033),(252,1085498917742534847),(253,60755680533533123541147798),(254,4686036005155095937084),(255,959382727227351097),(256,9408902454111080783981),(258,92367097831480),(259,58492969240490099660547452736063111253),(262,114852564963780600684560411),(263,136355549347945),(267,12618554831201859788885),(268,1080969476504428716),(269,15533140394847968944213),(270,69823288430079726081867928),(272,218257487749171),(280,7379562404181669642273),(283,96722921015237595484061756),(284,139101979812028),(285,1040444776372428953),(286,767592343199653063989620260905),(287,16711123056),(288,139103993241787),(289,12986944727088863125535),(294,105561639608375),(297,2292184663154700357761582435213337),(300,72846340961476385917362334),(302,6752080346961157013577),(307,15772377283),(309,948299853193923863182257569851),(312,9408961005855918530743),(313,136904634491033),(320,119860995530845),(325,7600932357313037353111),(326,1008911882332151963),(328,981890834256847031),(329,8892402627246200119465),(330,136903896236219),(332,112163139592379),(334,279808000517944802415974006812),(337,7140002461225744641751078660718657),(339,127008828465340),(343,16711639164),(344,117112149713049),(345,1121524965176991913),(349,8892407130845491945641),(353,1720444882751332383),(355,63478344985927296229721284363619360796),(360,7527145383217088184475),(361,8117526769666905809044),(366,8892344072205713907872),(367,77078208559974434725175464),(375,415985636301210345525792481339),(376,112162736734356),(377,67707225105007158718251078),(378,5152313940968834061582267374297246),(382,9297731030781738582076),(385,1121523316043473046),(387,475419754582204825652270268475),(388,41875225666782005251897739189076607032),(389,39881505382419347212718566325372313702),(390,96717644530287597978984473),(391,16644882600),(393,106691872982036585170411545),(397,5111761503278835211113860129456328),(405,9187564039924893417636),(406,119860593516741),(409,1044962119760928937),(410,140202632241335),(411,6752265026985432121495),(412,14316384837784073576507),(413,8855446071659553693792),(417,33852911673072115048292418),(418,1067470223366914235),(419,1531362417878671380),(420,72845750548569687986610312),(424,7822369847390814617752),(425,7748737161488986760129612878422075),(426,1121528264047263912),(428,2892097),(429,1720514711739228257),(430,7708172341677884655314751455977554),(432,990909029500133529),(434,127008828096660),(435,1144019870952112191),(436,72846340961487381234901150),(440,596757225156504627076981514393),(442,83569393803297),(443,14057400868951204814933),(446,557138307347395146437201494175),(448,905329640188616825),(450,105564391546937),(451,127008828465301),(452,70125261608049452212535432),(453,75264487762078186892673116),(454,14130890577428227743794),(455,71939757254721205347827882),(456,8670960626971926872218),(457,72845750562080487003160745),(458,1148518521434824856),(459,140204444229819),(460,70428046532839212619825289),(461,9408848406516701028522),(464,208923115102268),(465,1022438076189417620),(468,32342123319906909152313362),(471,1121520014555660451),(476,1148550411903049911),(478,14295916706),(482,596759038729620420016609788072),(483,14228111443),(488,14094370921041806483550),(489,4021755034826965467164),(490,1585320401457225797),(491,596758433787095266785574092968),(492,1008911879848845367),(499,572010484694827070),(501,34155954870293305429286985),(503,140203907473598),(507,1044962122311065769),(508,10200997911),(510,1725005115348811870),(511,188023938105423),(513,8892375588606072864944),(515,1144028117692047546),(516,12215058553),(518,943380435602896134665516318805),(520,9371806279240076607639),(524,8671010170415783207082),(525,1135030266031145053),(527,16980582512),(528,1121528264315855017),(530,136354475212895),(532,7464421968194166824600753199186017),(533,12987588801759766364252),(535,1835103),(538,1044935730206630024),(543,7527140869721453461640),(544,1049463522445557957),(549,140202766614686),(550,1540350931543195745),(552,8892371081156141301924),(553,279807698323500492044639109193),(554,8523413695980014960835),(555,1135030266232520877),(556,119860996235427),(561,589330491430671611160272781479),(562,179610332779213695704908617414486001471973924597735489),(563,139642339319867),(564,37781330205429361757470761),(565,8744747601617900683469),(567,8154433775211216740500),(569,9408893422719886155930),(570,1058470171541725355),(571,13691740308),(573,569516800123434430242888016021),(593,37782916652443498103365680),(595,9335061427474560155804),(596,918840438198337684),(599,117111680147625),(601,41875347376088862118649921357424083003),(602,58035302214913489686478940),(603,123160269275294),(612,58035302350022579898269788),(614,14094456515277746069598),(619,12986944728738130567197),(620,12654930335566297112601),(621,38387342844427242343907401),(622,38387564218842734068572185),(623,8671014676765800259753),(624,93695551328666362029875225),(626,8855491125801930940616),(629,16980353181),(630,129207247732899),(634,1139534415078768793),(635,123709890928812),(636,1058448729051619482),(637,1148550412104220859),(639,1148548761897124015),(647,1148550411097432247),(648,9187537021078324306088),(650,32154218092820564983952037389842081774896660307986),(652,129207784612002),(653,119859452272791),(655,105565331456121),(656,1720444883556851791),(657,8892402629997193863337),(658,9408911463508352622755),(659,118488824206714809048744001),(661,2089050),(664,140202833862830),(667,139653010940122),(668,572019281996030025),(669,15772303523),(670,38386973864503723826880571),(675,869299193499615389),(678,8523350629640702328984),(679,631424684338825108086054199478),(680,846779545894019226),(685,614091105568215151004823584920),(688,15168348322),(702,572019281995980873),(705,1121520016971964612),(706,9371765728147974070329),(708,127008828465320),(710,16979828884),(712,8892402623947866644649),(713,871612549930666696256699121741),(715,16980476077),(718,14093884482799194873915),(720,77078356174462170967842984),(722,1022595298862900288690424864850),(723,34156213174254881469112393),(725,628938829035642381524721148040),(726,1144028117692047542),(728,1148531717319377078),(742,70730646814520908402647144),(743,1148557009375551713),(752,38387453542908282603651134),(753,16980517084),(758,126457260343401),(779,309519166034519324155938824265),(781,16980517037),(782,138554573168874),(783,1747412050193326098),(784,4686036005156035502171),(786,210015244501039),(789,8154032906459023130686),(792,12765570287955625025562),(793,3121499),(797,96718677764131257345040425),(798,130303403532450),(799,33854018603831621241389086),(803,122608902586519),(810,69825095778326),(816,594281949503941177945273237568),(818,9187437925391364587673),(820,9371508999878261571646),(823,76170591758956944252141660),(826,93700237387201062685048934),(830,4543754985268842968018001181950024),(831,1085496718316200105),(832,8892402627248079364297),(833,4169428084752399376457),(844,1058472370363621544),(857,9408924974310187720897),(858,8892389116999288594608),(865,1148520721598980259),(866,1139543212782493849),(875,210564866211900),(883,213859441066002),(887,102816619552937),(889,37782916796577929981739082),(891,1058449279075770522),(893,16107765881),(894,3547457),(896,140203907596471),(898,572010483688128534),(900,217708402933788),(901,7121298999746992791705),(904,1040444776573755561),(907,441404446032314418),(908,1035928530884771999),(909,8892199942722308874400),(912,864791195288797241),(913,9408897950512930357434),(917,4543799557155550246932259436986452),(918,3219739),(919,10441334571815429300290),(923,1711436584052072507),(927,3449143),(930,3547447),(931,13422764135),(932,139104060407995),(933,3383639),(937,1589909215316238421),(938,71939757254718455763452074),(939,3383643),(940,1062978718837366954),(941,140203236532417),(942,792320013149539043741066928153),(943,16711852233),(949,3187019),(951,990912328840634522),(953,131406673731742),(957,9408920470160737566910),(958,3449173),(959,279807697917618075927556137001),(963,3449175),(967,3416411),(968,229254751731762),(971,7158192487895150117023),(976,3514721),(977,231453774987314),(981,3449191),(982,3481959),(984,38386863129977942421348377),(986,1148550411231699127),(988,8892393620597372362925),(990,127008827957397),(992,1044962122311262411),(997,109959283810407),(1000,554662729647884756335574827156),(1001,136904701550793),(1002,11275616404),(1003,8892393620595224207441),(1004,140203706278047),(1008,3416445),(1015,170982581715006),(1034,8043645209532616081502),(1035,819747501359702073),(1036,136904768659609),(1043,103371643980136991590858792),(1044,16980467925),(1048,1148550411164827835),(1057,100616455348376),(1061,127005875265688),(1063,9187518997331482837145),(1064,9408897950512930308279),(1066,8892344059559786389657),(1067,1044962122311065766),(1068,1148550411634352315),(1071,1148521271623278765),(1100,1148548761964232878),(1101,1085491218946203838),(1113,1035933479626285158),(1114,1720444883825385569),(1135,113261979877526),(1137,136355549855849),(1140,864791195288543289),(1144,117110941900953),(1146,7822284278447064383545),(1149,103366643802266),(1153,106115624296602),(1155,139104127639708),(1157,2761035),(1162,140203773485214),(1164,14094262435),(1166,139101912670395),(1169,14698569890),(1170,11474739607242592477278),(1173,15772475602),(1177,93695551328666912121307177),(1178,11437260579666835947545),(1180,1531327233573691474),(1182,140203907596495),(1184,140201558532283),(1193,132507192058014),(1195,1071985917487964323),(1196,13691789501),(1197,1144028117624897718),(1198,16711950489),(1200,16980476097),(1205,1711436584387829820),(1206,3383679),(1207,3416405),(1209,1085473625686220960),(1210,1720444883154198590),(1213,140203907670206),(1214,16711999657),(1215,8117540287063797637315),(1218,9371999958215322099796),(1219,136903694819497),(1222,136905372639433),(1225,113262516822174),(1226,4686036011202611159105),(1229,210015244525630),(1230,1148521271623344282),(1232,106115422937238),(1233,140200686051478),(1234,16980345025),(1236,12282150975),(1238,12953542820),(1239,16980517077),(1242,4685936918815662743614),(1243,1720480622986649694),(1245,230905831325788),(1246,140203907703006),(1254,1085473625820594345),(1255,9408924972110828871846),(1264,138554573168797),(1266,131954818482281),(1267,104466155413652),(1270,186926976696405),(1272,1540370725571559494),(1273,14228742341),(1275,16712081639),(1278,127006345191587),(1282,11437274092115052650518),(1284,210015244632161),(1288,186923151433748),(1289,17114579055),(1290,67103500542403732950991004),(1293,186923151433796),(1295,111225344864161882050142249),(1298,12986944728738600329241),(1300,71032472495104737959846050),(1301,8120705049),(1307,1724929240522702916),(1308,115758447698772828000542761),(1311,12987016787982040137801),(1312,108202919607636519910039593),(1313,8818602137952919707802),(1316,17114316911),(1319,4612122919274463854624),(1328,106389346379243693456040007),(1334,4685981958111276712009),(1336,3481969),(1337,1540287703718518857),(1338,210022760964158),(1340,5152326321277028039691765195538526),(1345,140203907670238),(1350,140203505017054),(1351,1711471770639106140),(1363,140203907309743),(1365,16712081577),(1366,11437445232199628939305),(1367,72846562326918766200946864),(1368,104465886863513),(1369,106115154305177),(1373,9371950397727291424942),(1375,139103053717676),(1376,1076488965346123938),(1379,1891580569482674205),(1382,128657827389637),(1385,14094177265709348806750),(1387,127006345191593),(1388,1071985916682657955),(1391,8892402627797768020144),(1395,7969898771128894758983),(1397,1058450378654703779),(1398,1720444883825385566),(1405,855787295844130979),(1406,7416352313939464470676),(1408,136902687924377),(1412,1067474620675244220),(1414,188574633525308),(1415,1085498367650930864),(1419,113263322398919),(1421,132507057873052),(1422,132507192090782),(1425,1013423178809458849),(1431,628944875251318076495273345182),(1432,202868419051582),(1433,614086269754247216448298090689),(1438,123159933067357),(1443,1071984270166769859),(1449,15772328131),(1452,1720444882952609847),(1462,7464521016093318549077749914148888),(1464,8892402627248079315142),(1465,8670987650768714547362),(1466,8892402629444485013660),(1469,1540282754305286169),(1470,14295769245),(1474,9150593986731625611357),(1476,139653010899039),(1477,105565599555647),(1478,188022797328406),(1479,15034171487),(1480,1008926177526276180),(1482,572011034853228594),(1486,139103993241793),(1487,16711852185),(1488,12752183319),(1491,11437553315291949621270),(1499,911194599339529495447329448044),(1500,12175328514744127152194),(1502,1085496718383702214),(1505,756688303973269527),(1509,136904701452441),(1510,131957099847791),(1514,113262651236535),(1515,102266125508775),(1516,1540300898059329558),(1519,188022796804115),(1520,188022796754963),(1521,37782510954696408232845337),(1525,986394981894971547),(1528,8458354135214176801463328211165234),(1537,1053954476615459010),(1539,1720444882952659003),(1540,2892123),(1541,188022797279302),(1549,13624737989),(1552,16711950549),(1554,13624737991),(1557,8892344074404938490016),(1558,14630772831),(1561,1148521271623344298),(1562,864791194214801465),(1565,104466155413658),(1568,16980213949),(1569,138554371817629),(1570,14295728281),(1575,1585355586030780508),(1576,4612172461069388365874),(1579,34155954870293305429237833),(1582,8486457137643985862808),(1589,12987016787981905911881),(1596,71939794188730202393526444),(1598,136904701575337),(1599,140203504943297),(1601,9372022455321329320094),(1602,71335294362929935181734050),(1605,15906611389),(1607,1531292598890307604),(1608,1711436583985127484),(1610,140203706032311),(1612,1035928530884771990),(1617,188022998654998),(1618,210015244476478),(1619,140203705983159),(1621,188025011920918),(1625,1540287703919845449),(1626,8892402627248079167657),(1627,10403119255),(1628,140203505017022),(1629,1062978720179380399),(1631,136905372737737),(1635,1062978718233223331),(1640,932356736383549611),(1641,210015244632155),(1643,995399983804268701),(1644,116562393858200),(1652,932350688801276086),(1653,16980467932),(1661,13691756731),(1663,4169446102449645043785),(1665,8892402629997260972201),(1666,70126184012814281074090120),(1676,11879686292),(1684,14020507397294648033377),(1691,63145348102836858871132214381618356306),(1692,1540300898462031945),(1693,16980336833),(1700,94569275646117),(1704,116559441059992),(1706,1148550411902787771),(1708,104465886945443),(1709,8781713157805590405283),(1711,11476992165),(1712,14295531673),(1715,140200283398310),(1719,1720475673036841054),(1725,140201558532279),(1726,8560329705972787765414),(1735,104465886994601),(1742,1135030266232471725),(1748,68623971425746554798507030023783464990),(1749,4686035996358868475963),(1750,4686036004055584088123),(1753,4686036005156035239995),(1754,873787398823288983),(1763,1711436585126027349),(1766,7600959387705820774551),(1767,9187550532427431878822),(1769,986405430141468826),(1770,119860459299015),(1773,16980467931),(1774,860289794953273506),(1775,71939794188730202729169068),(1776,71335294344902343740719266),(1777,10201538625),(1782,16108011641),(1785,12617752729),(1787,15906218132),(1789,9298154414233064259749),(1790,66527433334839),(1792,1067477920552427668),(1794,9408767323580996501654),(1795,17114316895),(1800,121510733455532),(1802,1085494517682479270),(1804,4021732516828828614684),(1806,126455112474729),(1810,1085495068377850032),(1813,12617851043),(1814,96718234970215894479085593),(1816,16711999689),(1818,16980476117),(1821,136903493492905),(1822,1121528264047001753),(1826,8670969634171584471212),(1827,127005875314838),(1828,140203706032287),(1830,1148548761762881719),(1835,1878069771338784859),(1838,1212477),(1839,1711471770639016027),(1840,1085498367650693201),(1842,1085494518957400233),(1843,869298094726373530),(1844,113262516986039),(1846,140203706294479),(1848,8117526774614708134039),(1850,126455112474680),(1858,102815747006615),(1863,113262651236539),(1865,15033426015),(1869,123159530414173),(1870,15503868067),(1874,15705358435),(1877,7748506298356499398804),(1878,14094393462683536973886),(1883,13208922725546103660648),(1885,108207716346633461786214464),(1891,1053968770869780564),(1896,990912328102305951),(1906,1135019818925662394),(1908,138554573144173),(1910,105564391481393),(1915,13208377722364716572713),(1916,986394983572717723),(1917,8117553791814291906722),(1924,117111008805013),(1925,8117540287063797547170),(1927,1711473424000327772),(1929,100065759666233),(1930,1891617409095147612),(1936,123709890977964),(1943,8707709976289488486569),(1950,105565600006207),(1952,115461271264300344905031774),(1953,115461049885357062149365854),(1957,116558635663509),(1959,1085480772847411358),(1960,122608030015637),(1966,14094321384196227981422),(1968,72846082657525255842046111),(1970,94569275605140),(1974,105561237291063),(1988,7822284278442500808763),(2006,8486367067297953923135),(2009,106663500800151),(2013,14094393464882962882654),(2016,8486367065097252626491),(2017,1058463024514875541),(2020,127006345191599),(2023,1085497267535339696),(2024,1711491017931202620),(2031,13422616647),(2032,60450349732858667509465170),(2036,9187491980684071444640),(2040,767592344971126034494074978376),(2041,12987588745134716190793),(2046,8265096218101628436561),(2050,8633923006041897058458),(2052,74961665948361060815274180),(2059,15168397474),(2060,4686036005156035461182),(2067,986405430275440794),(2069,103365100150937),(2070,873798943896707223),(2075,8634112156673470488634),(2076,756688308402659385),(2077,113262651170966),(2078,140203505017057),(2080,1908857),(2086,139104060408012),(2091,129206911778965),(2095,1013416031648350361),(2096,8892393622246639665310),(2099,1085479673335890089),(2100,15436677241),(2102,16980517089),(2103,954852741670437013),(2121,106663500783765),(2123,14020534418896909189245),(2129,11437846116895210397755),(2133,1540357530625753161),(2135,1540357530626621534),(2142,114856808165305007630811195),(2161,139653682085999),(2162,136905372541081),(2163,16711753897),(2164,1121519466746282136),(2175,140200484659367),(2178,16712081609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ea057c50f0669 0x1b443440cb8c2e 0x1714138406d8026 0x24418c40f58d5a) (w 0xa2443482db1346 0x24614380af10a6 0x28fc3ce87872155 0x135422d80911176)) (q (w 0x246217801d1152 0x116c0488b0d215d 0x124421788a909aa 0x1abc248887b0d5e) (w 0x125487381808123 0x2be048845b0d5e 0xe540aec3510d31 0x317403681c7011e))) (q (q (w 0x3d487386ad0b8a 0x24422d86af092a 0x1b600e80af05d6 0x23e3578e310929) (w 0x10a2048c45b00da 0x32c45d40af8066 0x27dc04a89e50066 0x22a465c8bcb12fa)) (q (w 0x1b40488013113a 0x25418340f5803a 0x27dc4be88bb13ca 0x214c5e588510066) (w 0x24407a82e505b6 0x12da036c01d00da 0x1452048c10d19d2 0xd41e580950bae)))) (q (q (q (w 0x117421484a109ae 0x29c43ab87a108be 0x1f7c3f483270efa 0x34a437987e50fce) (w 0x227422384d508b6 0xd6454801d0026 0xbcc01a85fd0401 0xbc20589e510d2)) (q (w 0x1354048826505ce 0x74009889d088e 0x14244be8bcb00da 0xd645488bb021a) (w 0x153c01980950195 0x112c2d1840f0816 0x22a445d80350d5a 0x2f2c0368013113a))) (q (q (w 0xd64fb801d021a 0x2a3435685a3015d 0x135478787e714e2 0x2a0c45d8a1300d6) (w 0x745e5897d006a 0x114c43d406b9152 0x10bc2d180918066 0x284c0358c7f0d5a)) (q (w 0x2f2c01a8a831176 0xd600e88a909aa 0x381c52489e50121 0x7426a8cb912fa) (w 0x1ae454866d006a 0x74035897b1175 0x103405b4035806a 0x124403680c109aa))))) (q (q (q (q (w 0x22a400e80350b7e 0x116c0474035885e 0x1ae45b8035806a 0x70c6ee83970789) (w 0x17cc2fb8fcf0aee 0x102c32186df1556 0x8ba047c9bd080a 0x15dc2ba863d00ae)) (q (w 0x12c04089ba80af 0x15c2768b7308ee 0x23c2fe8b1b0c22 0x190c36f810d029e) (w 0x135422d86b7137a 0x2aac01a80131152 0x401202bc42f003a 0x20400387e5151e))) (q (q (w 0x116c35b804b0082 0xa1c802408f8026 0x1f942bc86c1000e 0x12c04780810d3a) (w 0x1adc1e28c431eca 0x4c45484d508b6 0xcc2178aab006a 0x1014086839700ae)) (q (w 0x7441886db09f6 0x2043f280b6800f 0x20622d84d50d6e 0xbc468c863d0d19) (w 0x1c01180810096 0x2aac01a80131152 0x13ec2028057085e 0x1e00e88310db6)))) (q (q (q (w 0x7c14f819f0aa1 0xa1c04b86c08103 0xf5c621819f0506 0x116434e81490102) (w 0x1b6c27d8405000e 0x10bc45484d50d6e 0x15c019803508b6 0x20c41cb8aab0026)) (q (w 0x116448c4007803a 0x1b7c3b981070352 0x20c455380070736 0x15c00e801308b6) (w 0x87c7ef8716800f 0x1c4294081888e 0x15c752883d0102 0x74009889d00d6))) (q (q (w 0x1e0368035085e 0x190c2d887d9029d 0x44140034057937a 0x1f943c3844c800f) (w 0x21a2035c4d5016e 0x145470c408186ea 0x34a464880c517be 0x1f94563849f0942)) (q (w 0x1df43a587570f36 0x116c22f877912de 0x227422388a909aa 0x74132842f0026) (w 0x1f5402590930642 0x1c24888bb130e 0x7400984ed0bae 0xc9428a408f88b6)))))) (q (q (q (q (q (w 0x127c25080d317c2 0x1e8422f845d0072 0x1fa43be87870eae 0x1afc1e487e50fbe) (w 0x111c26a828719f6 0x113201cc45b04ca 0x4c45487790e96 0xe449c806d003a)) (q (w 0x22a426a85d7011e 0x10bc009889d088e 0xe600e839700da 0x194025810f0141) (w 0x1244651845f0a86 0x1df43c387a100d6 0x135405b87e50fd2 0x4c44e84471152))) (q (q (w 0xe4036842f003a 0x13543a9842a8073 0x10bc009889d1152 0xe400386b7003a) (w 0x208c26c844c8073 0x20f445b821f1012 0x214c22d849521ce 0x4c03680350072)) (q (w 0x7600e86af1152 0x124445b8c5710f5 0x22ec26a86af003a 0x22a401a8007085e) (w 0x761d38cc6800f 0x40c0c684f902f5 0xa4412482470536 0x261c0f24035859e)))) (q (q (q (w 0x116c003800f0916 0xe60038cbf0d6e 0x1ae09280750149 0x2302036c3771b8d) (w 0x23e003800f0436 0x1fcc048cc2d136d 0x9c4ae88c1011e 0x1c00789f708b6)) (q (w 0x237c03c803c812f 0x2574555845b012e 0x296014802d000e 0x18f2043c555010d) (w 0x1b4195903b00f2 0x82c043868d0bfa 0x3c46080a50d5e 0x9c44e895d1556))) (q (q (w 0xb422d800713ee 0x25b466940798052 0x2be05b80a58fbe 0xa403c8627163a) (w 0x2274265800f1182 0x1c4fb845b004e 0x92c1d7803c80f3 0x25c060c32b038e)) (q (w 0x257455589f708b6 0x30204bc079000e 0x3064ae8aab13ee 0xc7c28486850ab9) (w 0x214c09580e706a6 0x3c46086f720de 0x1a32062cf4b050e 0x226c04382b914ea))))) (q (q (q (q (w 0xd4a043c0230422 0x55c4d688530a3a 0xa1c043822d018a 0x1e4c3f287f31922) (w 0x1b42fe8033011e 0x25c35686af0182 0x2aac00788c100f2 0x2274265844712ba)) (q (w 0x116c00389f7004e 0x25bc3f081e680db 0x21e03688ba80f3 0x116c460838d03dd) (w 0x23e10f8007001e 0x17046e784630635 0x1c8449a87fa812f 0x18ec36a8509012e))) (q (q (w 0x2fc439e87510fe2 0x1adc460808f0c4e 0x9c043806d0072 0x87c003800f06ce) (w 0x21a422d829510a6 0x36cc434408f907a 0x214c0478033179a 0x1b422d88c1052a)) (q (w 0x1952047c007001e 0x227441e824d07f2 0x1c00788c1011e 0x9fc0c885aa811f) (w 0x2a406c822b11f6 0x1e3c6488631050e 0x25e265845b0fc2 0x132404b87f10121)))) (q (q (q (w 0x1ac400788c10a3a 0x22742658007091e 0x25b40d581ee8123 0x128c3a7819d0bfa) (w 0x3bb4128863b08d2 0x230434f88691046 0xa54429802700da 0x20f422d8007001e)) (q (w 0x123c048802718fa 0x116c0038087011e 0xbd44fe9016810f 0x4dc247806a811f) (w 0x23e00d800f011e 0x27940198bcd05dd 0xa540318853011e 0x3c460845b004e))) (q (q (w 0x21c0368039000e 0x329403c87f080c7 0x23044348063113a 0x1e12031c007001e) (w 0x3c4608cab00f2 0xa545c5408f800e 0x924032808f113a 0x230422d80630572)) (q (w 0x22ec0438007001e 0x3b440b1406380da 0x1a740d88a150052 0x25641558f210776) (w 0x41bc80b40878552 0x8ac0ee812b045a 0x25f414a895d010e 0x12c0b24087804e))))))) (q (q (q (q (q (q (w 0x1df43c38347042e 0x9a4106408f913a 0x18c424f8c91194a 0x23c3c987e50fe6) (w 0xa042be88b712fa 0x3c460889d185a 0x21ec17d86b708b6 0x257403688bb0072)) (q (w 0xce2047c007088a 0x1f842b6856b0dce 0xae436987f104d6 0x212c2a684550062) (w 0x208c26e883d043a 0x25f44298bcd1172 0x9c14a81d1010e 0x22ec4048445011e))) (q (q (w 0x1b422d800f1182 0x1c03186ad12ba 0x1e1461690aa8063 0x9c43d889d00f2) (w 0x116c003800f1182 0x2946e340398072 0x15bc5e6803300c7 0x230403680310072)) (q (w 0xc0a03cc007001e 0x11141358073007a 0xacc42988bb1172 0x2f3403c889d052a) (w 0x116c01c856f0ae6 0x1b4003800f1182 0x1c4ae80310ac6 0x15c48498364800f)))) (q (q (q (w 0x1f0458b40318ae6 0x1b60af88b68073 0x226a039c0071119 0x1e621c843317aa) (w 0x21e0988135005d 0x3fc0958993087d 0x10e4833895912e6 0x40e40d3408f8866)) (q (w 0xa4c2078d7a8123 0x25e541864912f6 0x102c2fb82750d91 0xbc327860f127a) (w 0x24f2060c2e905ce 0x1e3c69b40c59f9e 0x32e34985630fc2 0x1aec35f82c707a5))) (q (q (w 0x1f943f98ac70a82 0xef478540d38f3a 0x39e1228d7c81b3 0x417a07ac51b04f9) (w 0x172404341318426 0x3cc1b04087890e 0x4de02280f3890e 0x120c16e89591889)) (q (w 0xef42354149825a 0x8ac5ea81511f9e 0x53e2578213062e 0x3661de897f01b1) (w 0x155c0a783111ab2 0x12bc27980791856 0x36409f8842829f 0x334416840d9845e))))) (q (q (q (q (w 0x6b405a802f076a 0x146c14240b58366 0x11ca0b1c17702af 0x36c0024165820e) (w 0x5de575818d020e 0x1b7a0c0c2970459 0x63a060c6430182 0x356a0c7cc411be6)) (q (w 0x354464c41918aee 0x37c021419d8496 0x69e03988be8087 0x23020d5c5210a4d) (w 0x6c615c80650caa 0xa0a0e0c4c51119 0x70e2ba85eb0016 0x7464558bd9111d))) (q (q (w 0x30840f2c1c9034d 0x2e7c4be815283cf 0x14341c541ef83ca 0x80645488c1098e) (w 0x82e3f287871955 0x1d6473481630491 0x8360f2869d08ea 0x84612482771d55)) (q (w 0x2c741da842d0829 0x33ec1088077027a 0x1a64116853706e6 0x79c34d85771f86) (w 0x1de0f28b5303de 0x8343088cfb0689 0x1de0f2875f00ee 0xcc72b87f10999)))) (q (q (q (w 0x22a4286889d1182 0x23040f7889d00ee 0x1944d4407783ce 0x1e1c4b68cab1d5a) (w 0x46c2a1879d0f32 0x22a42638b9f1012 0x79403b8b8910d2 0x7bc0f3889d1182)) (q (w 0x2bac7d98e6680ef 0x3343ef86bf050e 0x9941c5844916a6 0xbec46081e5046a) (w 0x22a426389a1059e 0x1dc0f3889d1712 0x2aac01a80f0819b 0x7bc0f28235019a))) (q (q (w 0x16a4411403580ee 0x6f203bc23f116e 0xaba066c3bd0912 0x55c57d4035806a) (w 0xb940a2cd67028a 0xd41728249006a 0x6f6172824882af 0x2b0427f41e7806a)) (q (w 0x7be1428c3b0352 0x3ecc65b832f1ce1 0x15840f383bd03de 0xb9400781e502ae) (w 0x24ac34c41e7806a 0x7be0f281e7077a 0x6d448a8e850491 0xb940f381ef0a4a)))))) (q (q (q (q (q (w 0x24ac0dc41e7806a 0x40c12781e902f6 0xb94619899d01ba 0x5ec49581a883df) (w 0x924081828503d2 0x115c0f780e9048e 0x79c01a82e5001e 0x5ee0f28157077a)) (q (w 0x594152885f005d 0xcd455f82410826 0x79c0ab817b0dbe 0x55e01a82e503ca) (w 0x2b5c0f282410085 0x10e01a82e502ae 0x1afc3f287871719 0x10bc4ce8287167a))) (q (q (w 0x1b0c0078b531f66 0x55c124806503ca 0x10c45f803505ca 0x36c0b84043913a) (w 0x10c0d48103003e 0x55c37786c30492 0x32da01ac03505ca 0x356412481a904e6)) (q (w 0x10e377803515ae 0x55e2e385c109c9 0x91465b8197204d 0x22dc12e88b882cb) (w 0x594723842f10f6 0x15409e88190032 0x1ac424080131182 0x79471d803502ae)))) (q (q (q (w 0x17b406840438086 0x10e01a80130086 0x2da09ecfc90351 0xbc3b784c30166) (w 0x3be409e82b905c2 0x15402185730ae2 0x113c34e80131182 0x11c45f842f03ca)) (q (w 0x11043584043806a 0x1a7402184810b06 0x1d7c0f28035089e 0x28a4708404383ca) (w 0x2d4c09d853b09d2 0x79401a844f0086 0xa640d68282806b 0x3a3c1c884e91c22))) (q (q (w 0x33ec1dd8dd28087 0x10c17b81eb0506 0x4c22780550a76 0xf742384043806a) (w 0x17c41418cfb07be 0x4ee48a8c828167 0xa0c2fb8e0119f5 0x4f413a822c827b)) (q (w 0x3aac08480b30276 0xd429d869d1f86 0xe8445f40b396a6 0x55e2408558827b) (w 0x55c2178b3d093d 0x7c466383a707b6 0x1fc43f0878f027a 0x3fc17488c10da6))))) (q (q (q (q (w 0x62431381150276 0x1bdc1438cfb0542 0x1a6c22183bd08ea 0x22fc15c80350166) (w 0x10e021889d0392 0x8b437b80411f85 0x1065a98043052e 0x1ec244846f0199)) (q (w 0x322c0f84043877a 0x7e44f040b3836a 0x45631088a881ff 0x16b44de824113c1) (w 0xd409d8755071e 0x67c0108183020a 0x14ec2278b530aee 0xf4209dc04104f6))) (q (q (w 0x2e24252878f0fe2 0xe3c1d3840102ae 0x2d4c13d80a912ae 0x35c44e84430aee) (w 0x1040cf8e8f01ba 0x4ec16a844f1182 0x4ec5ce80ff0a76 0x113c0cf80210306)) (q (w 0x2d4c13d853b0aee 0x9dc11640d78082 0x10406b8b53007e 0x11c424281d68083) (w 0x1044f3802481af 0xef406b846c81ff 0x3fa06bc04115b2 0x3fe02080d719ae)))) (q (q (q (w 0x3fc1f683df0bed 0xfc14240d781ae 0x10456c80d716a6 0x102c1338efa81af) (w 0x1547228e11005e 0x8b207fc1b3035a 0x2b645a9803f04f2 0x3aaa09dc0d70082)) (q (w 0xac7e183bd0086 0x941de8b53006a 0x6b409d827f01d2 0xae0208ad901ae) (w 0x10e0208ad920ad 0x1b94460820b0d7d 0x10c755806500a6 0x2afc27b88bf0056))) (q (q (w 0x3fc44e81ad0986 0x2b641de8b5301ae 0x10409d827f050e 0x20f412686548057) (w 0x1b9448188c1006a 0x4ec032807b0216 0xd45a9802b019a 0x2b6406b80ff113a)) (q (w 0x3f0c755402b8082 0x2d4c09d83bd0056 0x1a72015c04115b2 0x10e01580411486) (w 0xe8c240818107b1 0xfc01a883d019a 0x2fc48a88c10d3a 0xac29d804316a6)))))))) (q (q (q (q (q (q (q (w 0x33648e850280a7 0x2e2406684fd05f9 0x33626182871182 0x14c06689e709ed) (w 0x2fc2f7891504fa 0x1a74005803f1df2 0x10429d804316a6 0x3fa2005c02b0c4e)) (q (w 0x1407d80b302ee 0x6342278aeb01b6 0x16020800b077a 0x1e3c09e801d0949) (w 0x230436887f10fc2 0x110c01586270dc2 0x2bac054828702ee 0x227402083bd031a))) (q (q (w 0x14217800b089e 0x160e481a70482 0x15042a184230461 0x760c287fa8017) (w 0xcc72b87850899 0xd44be81e5109e 0x14009889d117e 0x395a015c8a90392)) (q (w 0x14347a087f10066 0xd44fb88c1000a 0xfe0e4802b117e 0x17fc1608b31143d) (w 0x22bc43388210676 0x1ec0764041915a 0x44474e83870ae2 0xfc44e844f00aa)))) (q (q (q (w 0x27dc04a87d30082 0x1441e802b1182 0xd44be81e5109e 0x452015c1c9117e) (w 0x254088889d011a 0xa5c46089f7054e 0x794002802b072e 0x79461081c9117e)) (q (w 0xfe10088be8057 0x106449815b1115 0x69a01fc005007d 0x168c355404381be) (w 0x14c24083d880a7 0xd441e82fb188a 0x1fc43f086bd050e 0x2e54110870880a7))) (q (q (w 0x3b1c2f084cf075a 0xa544c288891122 0x1af406a828f00a6 0x1b3c01580050d76) (w 0x1c01a883d0582 0x1b4a029c7f10fc2 0x1b3c015800521c6 0xac00290e280ab)) (q (w 0x38ec75b407b8d9e 0x1fcc3d5802b0b9a 0x20f4160805500a6 0x23600282fb006a) (w 0x134414782230751 0x1af45ca81610bc2 0x22444478ec70d76 0x1ec04682951112))))) (q (q (q (q (w 0x1c015800500a6 0x1fc43f087f30f56 0xd441e82c100aa 0x14c002803280a7) (w 0x261c4114053855e 0x1ea443d8ef7090a 0x22a445d8e570b4e 0x20f475288b90066)) (q (w 0x1404a802b006a 0x4c44e81c9117e 0x79402988c1001e 0x395c3c28cb280ab) (w 0x22fc01988a910f6 0x1402a80df131a 0x23040078013113a 0xac45b81e500a6))) (q (q (w 0x1416a877a80a7 0x5f40ee40558056 0x22a4242811c80f7 0x1540158005111a) (w 0x1742046c8bf000e 0x2b9c5bd40a98056 0x2024338889d00b2 0x2a4019803f0c3a)) (q (w 0x1e1c41e88f1002e 0x1fcc04687f514e2 0x29e404a88c11f76 0x10bc00280550b46) (w 0xd601a802b117e 0xa5444880411111 0x1ac2020c007000a 0x1f84020808d006a)))) (q (q (q (w 0x1544608fbb0fe2 0x22fc002802b085e 0xfc210889c806b 0x72402a8005006a) (w 0x21a201ac05310d2 0x1714068403f80a6 0x141cb86ad0b46 0x1601a803f0056)) (q (w 0x1c40038c211119 0x33fa002c0050057 0x21ac43788610892 0x15a01ac11710da) (w 0x3782007c00f000a 0x2f0c5d3403f8aea 0x214c41e821f047a 0x1cc0384041800a))) (q (q (w 0x8ac87f81c680a7 0xaf414382471182 0x214c716830d0572 0x22a202ac203000a) (w 0x37ec1cc40578056 0x17c6b0801b045a 0x12240158005014e 0xe5419b401b9032)) (q (w 0x11ec64c40598496 0x281443440718faa 0x14429883d0e42 0x15c651878d0e8a) (w 0x1ce4be8153113a 0x15c06780051029 0x2347238152811b 0x1ce5cf807300ca)))))) (q (q (q (q (q (w 0x1f8453884292179 0x1f4c3f887f513ca 0x3ba404a88bf1eba 0x144298421008e) (w 0xac00988c100ae 0x27dc039844f1256 0x69c6ed804680e7 0x13147fe404780e6)) (q (w 0x1f42046c5450a86 0x1fcc032877d13da 0x14f460386551ffa 0x33ac39184c31182) (w 0x15c067800510a6 0x37c45d8047113a 0x25f4039802b1796 0x1dfc41140a78d5e))) (q (q (w 0x254446887b098a 0x29c39184668153 0x14429810f0152 0x11c44e80570056) (w 0x37c45d8bcb00e6 0x1c8c46040a792fa 0x1e644b6859d0152 0x1442980a7011a)) (q (w 0x11c44e8057019e 0xac5e580df1176 0x236434897d00e6 0x12c0158e5d046d) (w 0x1e943be86fd1422 0x2234262800b0f3a 0x15c067849518fa 0x23406f8047113a)))) (q (q (q (w 0x22ec71880730056 0x25f40a0408d81be 0x1bf463588771796 0x1cdc3f487eb0f42) (w 0x27dc43188930512 0x23445f841b000e 0x214c0398047113a 0x11e02b802b000a)) (q (w 0x144298f890611 0x1ce45f80070056 0x282046c05d0b19 0x194025810f0922) (w 0x195450885431fe2 0x1e8444684c5147e 0x22745c4877d0e7e 0x3ab401387f30fee))) (q (q (w 0x15c06f8b9f1176 0xd9c02388c10056 0x11c71e40a7800a 0x218c20d87368153) (w 0x2a48728665004e 0x10bc56987f10fc2 0x11c05388bf000e 0x1442988c10056)) (q (w 0x1c6d58862814f 0x22fc00d80a98836 0x6e015800510a6 0x321438c8b2f048d) (w 0x1a6427689070d36 0x2e2400d8b9f011a 0xac00280a70a22 0x38200dc8c1008e))))) (q (q (q (q (w 0x2304286800507fa 0x2a445f408d80ae 0x214c5cf808d01be 0x1434580802b000a) (w 0x23040238273113a 0x1caa00dc01b00ae 0x21ea046c88f1722 0x227402b88b707d6)) (q (w 0x4c02380df1176 0x6c0d38ceb0986 0x6c009802b171e 0x29e5808e3c8037) (w 0x2e7c023801b21ca 0x231453988808037 0x1fa43c387a10016 0x102054cf0f0fca))) (q (q (w 0x141b38721124a 0x1d7443040419182 0x112465988271006 0x1fe437e87f30f0e) (w 0x214c015842f0966 0x227402388c1000a 0x34a059c8bf00ae 0x16744308cb30f0e)) (q (w 0x144444e84c70166 0x6c02b84b30082 0x11c460800510a6 0x2ce45f802b085e) (w 0x1e8445d85390545 0x21a4070887b0fee 0x15c46080b31556 0x10bc002801b008e)))) (q (q (q (w 0x2aac05440b38056 0xac2178005008e 0x15c009889d098e 0xfac45d40a9917e) (w 0x33602b84c7017f 0x19f4005835900a9 0x22044018861103a 0x10bc0238449019a)) (q (w 0x22dc02b84c70056 0x22fc009889d008e 0x4fc072400b8152 0x3c34c807100b2) (w 0x1405980a90016 0x2e414801b008e 0x3e015842f0081 0x740c28aad1001))) (q (q (w 0x214c39f87870cea 0x3c5441e8057000a 0x3c009889d098e 0x3e02b8005117e) (w 0x572005c75f0015 0x6c873802709da 0x43a200ec0470016 0x106005801b0056)) (q (w 0x1c47a401d803a 0x428a02ac8bf00e6 0xc2c3f980598e7e 0x23041b3850d0daa) (w 0x214c44e80570056 0x2042a14073800a 0x1442980590f3a 0x289202cc057098a))))))) (q (q (q (q (q (q (w 0x23144058fc10626 0x214c02c886b104a 0x16602b84c5000a 0x202420f82531045) (w 0x284c15c88b710d2 0x1cc02c85091c0e 0x227406f883d00ae 0x74873802700aa)) (q (w 0x11c00580410036 0x2902005c00b111a 0x1adc06f809500ee 0x1d043d6800f1d4a) (w 0x87c00580471266 0x1c840028853107a 0x3e41180051e7a 0x3a00dc75f1119))) (q (q (w 0x3544421400fa1ce 0x3c873819d007a 0x22dc023801b08b6 0x37c1aa400f808e) (w 0x34200dc00f008e 0x11c005800f0056 0x76023800f0bda 0xac002842f0969)) (q (w 0x15c009889d098e 0x6e00d88bf003a 0x3a9406784491fc1 0x21f423288c4803b) (w 0x38d42fe80cf003a 0x1ab435785a3092a 0x4c44e803500ae 0x254023802b001e)))) (q (q (q (w 0x76005801b1556 0x1e6c3e18a2516d9 0x10bc2638ee91cae 0x2aac01a801d117e) (w 0x15c0158013113a 0x6c007800b008e 0xd6015842e803b 0x227443d8d390545)) (q (w 0x3c0158ebb0842 0x1e843f987ab0f0e 0x6c01a8f430fee 0x11c00e80051182) (w 0x36b4434400f8016 0x3c06f88bf0066 0x214c00e88c1006a 0x22ea005c00b000a))) (q (q (w 0x2e7c005400f88a6 0x22dc341808c8037 0x227445d80570056 0x21ec023801b004e) (w 0x6c013889d0382 0x11c053804700ae 0x1e1c659401d8016 0x218c39b889d0fca)) (q (w 0x9c20d888f10ee 0x439445f801b000e 0x11c005801d01be 0x15c015800510a6) (w 0x2e5ce80ac800f 0x1f200dc75f10f5 0x6c00390e7220a 0x17142d081a6803b))))) (q (q (q (q (w 0x6c35685cb0b7e 0x6e43d8007003a 0x43a200ec0ef100d 0x9e029801b06f2) (w 0x129c094807b2055 0x1ab469d802700a6 0x10c00381a7055a 0x20240368822804f)) (q (w 0x3084027883d0892 0x9c00d8b9f1556 0xae44e800713ee 0x1f843c7835d1151) (w 0x19b469c84db0f0a 0x37c45f842f0036 0x1ab42d180271842 0xf601588c1113a))) (q (q (w 0x36a411587df1cbd 0x1e1c4218067027e 0x3c406980710bae 0x22ac3d884c7107a) (w 0x214c01e880b104a 0x2aac33682fb000a 0x37c45f842f173e 0xac460889d1842)) (q (w 0x1124003802713ee 0x1444078402b913a 0x27dc5558027107a 0x138201ec02b000e) (w 0xb14610842f0fde 0x23040028853007a 0x1a5c0158013004e 0xd7c51c899a8083)))) (q (q (q (w 0x2e7c6108041100e 0x14429803d058a 0x4c013801b1182 0x1c12020c6930056) (w 0x1fec410835f00d2 0x2e7c5558c210082 0x14429803d058a 0x4c013801b1182)) (q (w 0x95c0bf40418056 0x214c40588251156 0x2e7c5558c21000a 0x4c01388c113ee) (w 0x6a021c03d0056 0xf4021804102be 0x30844da8806808f 0x214c01e82c5173e))) (q (q (w 0x9c00d88c1000a 0x10c020802b0026 0x11c4da8820809f 0xb140218041009e) (w 0xac00988c1007a 0x6c00288531556 0x6a015c0271842 0x10bc536403d936a)) (q (w 0x9c610803d115e 0x9a01ec01b0056 0x2e003802b0016 0x10bc01580bf0035) (w 0x15c26380271842 0x4c44e800b117e 0x22bc015835a8017 0x3084460801b14da)))))) (q (q (q (q (q (w 0x1fcc217802b004e 0x92403284790f0e 0xf415c82c5107a 0x214c1af800b1182) (w 0x9c610801b000a 0x22a429c88ba8017 0x23040158c210036 0x22ea01ec0270126)) (q (w 0xf400540418056 0x2e7c064400b916e 0x2a01ec0270016 0x10e013844f1256) (w 0xac01384210b11 0x445db40478016 0xde4460800b0842 0x9c61080130036))) (q (q (w 0x1c69d88bf0056 0x2d643fa8a710086 0x230401a8853107a 0x1a72008c0050026) (w 0x113c008803d008e 0x2aa008c041004e 0xf601380071842 0x22fc77484c7001d)) (q (w 0x227401a89e5007a 0x15c01580950022 0x2c4be801b06f2 0x2e7c4258560801f) (w 0x9c007800b0ade 0x6c2638ff2807b 0x1e8445f8011113a 0x214c16286d50fee)))) (q (q (q (w 0x3c5ce8035000a 0x20f40158007004e 0x1fcc3c3801d007a 0x308442982c50daa) (w 0x22740028b9f006a 0xf441e80270022 0x23044be82de800b 0xac005800f000a)) (q (w 0x1412002c007004e 0xe9407183e9010e 0x14c4035855f0aae 0x1724009843b091a) (w 0x2d42f94007802a 0x7c081400b8bea 0x22f2007c1a90372 0x7343454011800a))) (q (q (w 0x3c07a401b90b2 0xb940de81450352 0x7b40b1400f8026 0xb940098ca71c0a) (w 0x3e0078029005a 0x109446d8b85093d 0x14009889d0892 0x7e3218e6c803b)) (q (w 0x30d4422808310e1 0x78c0084027800a 0x1f2c3534029907a 0xae0028029117a) (w 0x172400a848d1a09 0x20cc3518173004e 0xac2bd8f6d0876 0x9e1dc8049003e))))) (q (q (q (q (w 0x17f40fb82550945 0x22fc429883d10d2 0x9c2d186870d1e 0x25042e7802b0876) (w 0x190c1dc8049003e 0x1d5200fc005117a 0x7ac0df84190662 0x2a3408685311326)) (q (w 0x33a445b80130ade 0x7c32180490772 0x22cc463401f809a 0x2b7c3e54027800a) (w 0x39d46fe82090b46 0x9c41e889904aa 0xee4024801f12f6 0x12443480110c86))) (q (q (w 0x1acc72484b6803f 0x9e00f86431506 0x32c4b5826d0f21 0xae3c784a10fc2) (w 0x38742a082131cc1 0xac350879b0b46 0x190c009889d098e 0x4c45f8b8f004e)) (q (w 0x4c44e8449003e 0x7c454886910a6 0x377a013c8691aaa 0x33ac62086df07be) (w 0x304321861b0d92 0x9c45e402b8c1e 0x106a013c0050056 0x22fa01ac6bb0a32)))) (q (q (q (w 0x1945c6403d8056 0xd43f287870492 0xb942928509007a 0x190c009889d1c9a) (w 0x22400f85fd0056 0x70a01ac011004e 0x2c6c01a857719f6 0x4dc44640358c22)) (q (w 0x1f2c5c788a9038a 0x1a8470e88b710a6 0x9c01a88bd117e 0x14009801f0056) (w 0x20442128be2807b 0x1446d885b170a 0xbec263866e8083 0x227401e88bf1152))) (q (q (w 0xac00f80270026 0x7c01a8723006a 0x6fa01ac02705f6 0x2e42b789cf184a) (w 0x18cc39b403d806a 0x236c42d8b85003a 0x168c35080050026 0x2f5c0118dd5177a)) (q (w 0x7c0138013007a 0x190c2b785f50056 0xf601a80b9074e 0x410401cc0390b31) (w 0xd4321856f0172 0xd240fd84968087 0x191c080818b0a32 0x1b9435a83db0036))))))))) (q (q (q (q (q (q (q (q (w 0xdac4a0832d1baa 0x273c2dd8b7101f2 0x15bc00f80130d02 0x32ec32181910172) (w 0x6e0028035007a 0x18cc35f40438086 0x10c46d8b85003a 0x6fc0bc899d050e)) (q (w 0x6c01c8c250b7a 0xe9c015801f0026 0x15bc0058cbb0172 0xd4321803d0322) (w 0x14187400b800a 0xa1c5868cb28037 0x22c409b8c451106 0x3c2472e401d800a))) (q (q (w 0x10408d8191149e 0x10945c2801d1022 0x7600288b111b6 0x2c45b801b1bc6) (w 0x7c0158027006a 0xf6009889d0c86 0x7401e81370e8d 0x22dc01a86430036)) (q (w 0x7c01580270016 0x2e5a98013113a 0x1dac1ea83251771 0x1d5c38e8a1b093e) (w 0x1f943ef80510efa 0x150435283050d7e 0x28ac01b879b0a86 0x22fc44688a9171e)))) (q (q (q (w 0x4c20d889d0cda 0x2c45e86cf078e 0x175c00f802b004e 0x14471400b800a) (w 0x6e00285d48027 0x126a00ec0050931 0x1424b401f800a 0xae0028492804f)) (q (w 0x402201ac0051665 0x140d7403d800a 0x10e002855a8083 0x1a002c005041d) (w 0x2b5a003c5c9026a 0x5bc09081970432 0x126260889c808f 0x11a026c4bd1139))) (q (q (w 0x2302023c0150b86 0xde409c404f8016 0x14e2b784de80a3 0x1a0202ac5c90269) (w 0x322c58440578c96 0x19e156823880b3 0x662034c5c307ed 0xb5c6c7406b8b76)) (q (w 0x1c63da80fc80db 0x42039c3cf0685 0x16ec1b840778812 0x1f6227889c80f7) (w 0x2272040c9231139 0xf0c44e40838776 0x2361d9889c810f 0x2272049c3c11139))))) (q (q (q (q (w 0x139c44e409589c6 0x2a6294889c814f 0x2272055c52d1139 0xedc44e40ad89de) (w 0x2d6255889c8167 0x227205cc4b11139 0x2f444e40bf8186 0x306278889c817b)) (q (w 0x2272061c4e91139 0x2fac44e40c99df2 0x33625d889c8197 0x2272067c4b91139) (w 0x127428040d1897e 0x188c15a833281ab 0x19fc05d8df7004a 0x15cc0ba885681af))) (q (q (w 0x35c30c8ee481b7 0x76c11682e10176 0x4242b887bd005e 0x92c1238e1501ce) (w 0x4ba05dc5bb01b6 0x180c3008119053a 0x40f4653885081af 0xcc45f40df8ca6)) (q (w 0x391c01840e181be 0x38e2b98571205a 0x25ec072c0050d41 0x852073c01115ae) (w 0x25e04b80c50b2e 0x3162a2811301ad 0x21a4411825f0409 0x35e073801105b6)))) (q (q (q (w 0x1e1c538879d0189 0x108c2858ca30f12 0x21ec03288691152 0x35c0db8e470082) (w 0xbac04b83f10a56 0x35ec32e8e6d0bfa 0x22e407080e705b6 0xbac04b88bb01be)) (q (w 0x38407382db1af6 0x37b400840978bfa 0x2ac204bc097018b 0x1a1c32787731af6) (w 0x34206bc6a10b46 0x150a06fc0cf1ea2 0x300a070c49f1812 0x2a42ae40e78662))) (q (q (w 0x49c02140e98866 0x49c4a940438156 0x3b605e80d08157 0x1502077c083019d) (w 0x92078c6d10fae 0x33a07ac5f30106 0xa643cb40f98a12 0x21c0418e8f005e)) (q (w 0x15bc0c885f30126 0x15d42f940fb9976 0x2dd406440fd810e 0x3c22064c0bd01fa) (w 0x172400c40fd9c56 0x128207fc193032a 0x210a080c69704de 0xef4158810382ce)))))) (q (q (q (q (q (w 0x940aa80908217 0x3114116822b00c2 0x2022030c0111882 0x44088c86904c2) (w 0x13d40ff88688227 0x1982089c0110226 0x1d6204bc09703fe 0x23046bd8097120e)) (q (w 0x91c03282b90caa 0x44c010807d0496 0x8c6a48d5f0022 0x1f5400d80db1ac2) (w 0x1a74014806100be 0x358402f87d50286 0x25e1a682d28037 0x1f412581b1048d))) (q (q (w 0x21d412f882e80fb 0x25c4d7801a822b 0x6e03084fd00be 0xa3404e81870395) (w 0x11c41a5902d1d56 0x311400d810b02a2 0x44c0148d6100be 0x44088806109fa)) (q (w 0x34456680cc8037 0x4400d86a48053 0x140db80128037 0x4cc0c3809c8027) (w 0x92412582ed1a92 0x32405f8b1c80c3 0x27604180d1012f 0x4205fcc1b01bd)))) (q (q (q (w 0x3d2020c0410d42 0x11c41e40c9920e 0x1a9451582551012 0x104350800510d2) (w 0x4132002c0c50022 0x10648380c90046 0x12034c56f00d1 0x15c420140c5a0da)) (q (w 0x3d60e980248193 0x3ba089c0c51151 0x38c65a40ef815a 0x4662898112822f) (w 0x38c34e80db0101 0x28ac35088090b46 0x2bf208dc8690112 0xa403280df051a))) (q (q (w 0x1e1c1cf81d113e6 0x3d0c1f387f306ae 0x1d2436680811f5a 0x18640568437086a) (w 0x6c405818f002a 0x1182014c005018a 0x89400186e70c3e 0xec26b885306c6)) (q (w 0x1e8c3d087491816 0x1864056877d0f0e 0x1fdc222808b0792 0x2024576818f0fe6) (w 0x14409c80291172 0x22a435085a31c3a 0x6c44680891456 0x3a9408c8005018a))))) (q (q (q (q (w 0x18c2001c8690236 0xa63c7845f0162 0x1cb43ce879b0efa 0x18dc18085270a86) (w 0x1b4436a82c3180e 0x1ca01dc4c5088e 0x150419283ab06fe 0x1e3c3d0845d093e)) (q (w 0x1fcc3f887f70efa 0x1a9435084470076 0x22a444688b9098a 0x1433680c50036) (w 0x230443480030232 0x22d443540038022 0x131451b403b90ce 0xa2028c44712ea))) (q (q (w 0x1a92014c44712de 0xa43cd85430602 0x25d40d582c30e5a 0x164a014c4c50a1a) (w 0x304076406589a6 0x6b401780250126 0x9fc141808105c6 0x1ce27c891d0dee)) (q (w 0x20c04e8cc70101 0x183c04b8073015a 0x3bc34d804080e7 0x2d4020d04d0042) (w 0x15bc49585f30172 0x2ac2044c60f0c82 0x1040268b1d020a 0x10604180ad0c1e)))) (q (q (q (w 0x1e1c0e88abb1741 0x1b5409c87f300aa 0x63c02085090d42 0x97c13088251016) (w 0x31400d80890d4a 0x1400181d900e6 0x20408380d08113 0x5463c8435163a)) (q (w 0x1a842d1813900aa 0x8c05680830082 0x9844118809031e 0x1cc30786a504be) (w 0x15ec002800303b2 0x7640398b8b0112 0x21a446080050006 0xfec07040418022))) (q (q (w 0x1b4401483010c7e 0x111c16189750c4a 0x2c2014c4c50a1a 0x90c2a083250e5e) (w 0x117c22e849f0c62 0x1df43c787a100ca 0xa43f987f10fee 0xa6262850d088e)) (q (w 0xfcc1d8890b084d 0xdfc3c7849f064a 0x1a8402887f1079e 0xa415e859d0a7a) (w 0x44c223850d098a 0x14336801b111a 0x1a9402080030bae 0xe00888c110d2))))))) (q (q (q (q (q (q (w 0x1bec002c0130d41 0xc83681d90027 0x3541f280d68053 0x28ac40486c509d6) (w 0x4c38085e310d2 0xc295801b03b2 0x2692001c0110052 0x258407a800309d6)) (q (w 0xc72001c00300ce 0x22fa009c12705b2 0x2c6c04b401b8006 0x190407d4029817a) (w 0x1a3c20286dc8083 0x16f43248213155e 0x1ac7a78ade80a3 0x3dc7b0801712a6))) (q (q (w 0x13da00bc5bb08fe 0x16ec00b843b0f72 0xcc3208d0280cb 0xca033c5bd0bfa) (w 0xdf2020c5fd0082 0x73c3478953024e 0x5c03284f703aa 0x5e23f85bb0876)) (q (w 0x188a032c0031059 0xc15b406b8006 0x226001850680e7 0x21ca045c0031025) (w 0xc42340978006 0x2c60018c42815b 0x3ba205ac0031dc9 0xc6ce40b98006)))) (q (q (q (w 0x3060018dfa817b 0x682006c0030019 0xc00340c58006 0x1e167827c8007) (w 0xc7201dc03b10d9 0x222a06ac0e917aa 0xae480c40d7898e 0x3b616d8ad681c3)) (q (w 0x4c2fe90610065 0x3d2c066401380f2 0x226c0748bd480f3 0x86010812b014e) (w 0x1ea03bc38100ed 0x192464a407b81c6 0x5c02d81a4814f 0x16440558972802f))) (q (q (w 0x3360b780ba8157 0x3362074c4c30cd1 0x2da077c08102a2 0x170c19940f59d36) (w 0x190402d852281ef 0x41e320852281f7 0x14206bc4cb01ad 0x191434540518eb6)) (q (w 0x11483441138862 0x2ce05980de8233 0x30c1a6847101fa 0x3c2207ec10b095e) (w 0x8a407f81670166 0x84c1a6847101fa 0x2ce25780c30216 0x7c01e80bf01b1))))) (q (q (q (q (w 0x42c25780c30166 0x43c2898544803f 0x31406f822c817f 0x40ea062c95901de) (w 0x1b603681030516 0x7c06280870126 0x32dc2848d6e810f 0x31607780d1019e)) (q (w 0x1ac024850901e1 0x130c05e808901ba 0x7c0778213018a 0x2f5405f8314817b) (w 0x27cc1c984170862 0x25b43d080bd01ce 0x21c07a87df0fd2 0x7c013821312b2))) (q (q (w 0x1b2043c5c90232 0x18440898103007e 0x8e01185c90426 0x28244c284d5040d) (w 0x1df43c3896d0f42 0x3d43f287df0fd2 0x20c011403f8a26 0x9c2e48087007e)) (q (w 0x23048348119003e 0x208a00fc1471152 0x1c6a011c80904c6 0x1fdc14387a1189e) (w 0x1a2c3138cd303fa 0x84c58d811317aa 0x4046524027898e 0x1f7c81b87f10eae)))) (q (q (q (w 0x2dc62886211cae 0x10dc0138ea50066 0x1a842d181390892 0x2df400f850b098e) (w 0x323c4464027895e 0x1df43c38cab010a 0x131c01380d31012 0xbec35288a90a16)) (q (w 0x51c460801f0232 0x9e1c09068803f 0x12a200fc01f0812 0x234067403f80f2) (w 0x2562036c021007e 0x4b409880d5012a 0x2cc83440798426 0x2a45ea408580f2))) (q (q (w 0x860109067007e 0x1f7c4b680f90da1 0x1e407782870d7a 0x2f54054806c807f) (w 0x841f0803f139a 0x189c0d2807901de 0x38402c40218b22 0x69431380210986)) (q (w 0x4c04290690b22 0x8600f88c10426 0xfe0a7847f20d1 0x2b7c31380631119) (w 0xfc35085a30272 0x8446082130026 0x7cc5914013803e 0x2564833897312b6)))))) (q (q (q (q (q (w 0x3c4c0098026803f 0x6c0a386a50026 0x8608886a48027 0x21aa013c57f13e1) (w 0x9c455888f132a 0x1e1c4b688c11eba 0x1a8484b87e50fbe 0x4e409b8110807f)) (q (w 0xfc00986a50d42 0x207a01fc01b0026 0x16640d8821132a 0x19201fc03f028d) (w 0x41a2031c09704be 0x4c010803f0146 0x841c286a48043 0x4e00981d90026))) (q (q (w 0x322010c07b0345 0x1c4415d82931c2a 0x16f40b78e650426 0x8c0098021007f) (w 0x86009803f0d4a 0x42412c80e31b99 0x2b5c72384071afa 0xfe2de80cd02de)) (q (w 0x16602c825f10d1 0x2ec03e834f0079 0x2d4060800902ea 0x17c6228d610faa) (w 0x18c08a809100b2 0x1a940108013007e 0x189c00690188013 0x130c1b58599177a)))) (q (q (q (w 0xae405085592126 0x8ec0928075021a 0x123402b836901b6 0x68c07185bb0876) (w 0x240488063022a 0x1a940108013007e 0x360b480c68013 0x86056825b0115)) (q (w 0xe0435280091e25 0xf8c01e403f8012 0x256c2a3405987ca 0x164254843d0252) (w 0x3aa02cc2b100be 0x1c2c15c810501d2 0x48c02f89590952 0x29435e40638066))) (q (q (w 0x311475582870196 0x30a02fc05f1b6a 0xd2c01e84c3015e 0x18c460803300be) (w 0x1a2c31389530562 0x16f402d80fb00b2 0xfc00d800d0426 0x104201ec0090026)) (q (w 0x4a42a380a100a6 0x16f40838b1b00ba 0x3cbc01240538426 0x256c0dd871b0252) (w 0x84c345843d005a 0x52c460402d92b2 0xae40868105009a 0xc6417c803906ae))))) (q (q (q (q (w 0x2642b8816d168e 0x5540cd909308a2 0x2c403584a90112 0x342de8959005a) (w 0xfc01e802b00a6 0x2c3a006c0130012 0x3400982130b7a 0xb674d9018801b)) (q (w 0x1f7c4b6809b10a5 0xae438582871fa2 0x343138953005a 0xac02980331182) (w 0xfc00d8213007a 0x2478980090026 0x43401a400d8d4a 0x10e45878e2512a6))) (q (q (w 0x52442a813112b2 0xae10985bd008a 0x254c35e80a50085 0xa1c4ac83ed0c4e) (w 0x2ac0d28591002e 0x74615401780ce 0x7c02d83ed024e 0x23c347869112a6)) (q (w 0x161401080170032 0x16f4109800d0056 0x3600480130d4a 0x205c009c3810345) (w 0x7d400680090d4a 0x1a82004c6a50012 0x37b2006c045013e 0x1b5c00d40178012)))) (q (q (q (w 0xa1c2cf86270da6 0x3dc2e1836d0172 0xae4388816f00d2 0x5c46086fb15ae) (w 0x1bea00cc0770012 0x6600c801d8012 0x39200fc0450df5 0x7200cc0190012)) (q (w 0x640048017008e 0x444352801903ea 0x641c286a50032 0xb6c1f740098d4a) (w 0x5e0b58ab3005e 0x2400b80ed0019 0x3b40388dec801b 0x41a2006c009001a))) (q (q (w 0x1bec022800900a2 0x1a940068f13008a 0x240538147001b 0x34009800d01ca) (w 0x36352800d0046 0xbc218814d073d 0x542e48055023e 0x223422e833d0f0e)) (q (w 0x3484b87e50efa 0x14ac09b844901ae 0xe2481640138012 0x94119806100ea) (w 0x4c454401780e6 0x2234647804b002e 0x14ac84b87e50efa 0x2402a8137001a)))))))) (q (q (q (q (q (w 0x542e4819b086a 0x1600480050036 0x248348649022d 0x1437d80050027) (w 0xc0db8dec800b 0x4c001c009000a 0x340fa80030df6 0xbb411d40038d4a)) (q (w 0x3874018836900ae 0x2447486a10b46 0x68c352800d0006 0x44400180e50006) (w 0xc5a001c6a5001a 0x16109829705aa 0x3a4c43d8a6113e1 0x1fa43c387a11182))) (q (q (w 0x3a6c02086bb0fca 0x1435081391152 0xa5c02288f10262 0x1f7c6e340098006) (w 0x13c08385a50bfa 0x362238003052e 0x2dc46085a50fbd 0x4e40048447001a)) (q (w 0x22343508e9b1152 0x4c400288f1008a 0x1600d8003052e 0x141c0807b028d) (w 0x7c002c0050346 0xc5c0f080068013 0x1bea003c297059e 0x2400180070702)))) (q (q (q (w 0x14240fe4005800a 0x1a1c02484c30c4e 0xa43088083013a 0xa1c67d84370006) (w 0x142431540078006 0x1a1c02480d10bfa 0xbc58e84310126 0x1c13f82b905c6)) (q (w 0xea003c0030052 0x1f7c4b688a9132a 0x3a6c4608007016e 0x15421a8081111a) (w 0x3cc2e48015019a 0x140ec4007800a 0x35f2003c0070013 0x4e456b816f01c6))) (q (q (w 0x4e350800d8b46 0x1e00281d9000e 0x2400380a30025 0x9c00040078036) (w 0x147403783ff03be 0x23042248ca519a6 0x1a8401b87850fe2 0x19b403f8235111a)) (q (w 0x1c00280f306f2 0x600480130012 0x600080a30011 0x14350800d03b1) (w 0x2ac2000c01b0002 0x3874018836905c6 0x147c00186a10b46 0x40d180050002))))) (q (q (w 0xc00780088003 0x37b4000c0010016 0x2e00080e4800f 0x1400080470025) (w 0x6004800b000e 0xe001829702b2 0x1635280010221 0x1400080030811)) (w 0x22 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  intro h44 h50 h58 h59 h61 h64 h89 h90 h92 h107 h114 h122 h123 h125 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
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
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4019,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1178,(R u71 Z1988 71),Z2756⟩,⟨⟨Z528,Z4109,Z528,Z528⟩,(R Z1478 u125 125),Z2261,Z2897⟩,⟨(R u71 Z721 71),Z1593,Z2377,Z3351⟩,⟨Z975,(R Z1821 u44 44),Z2610,Z3713⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4040,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1231 57),Z2025,(R Z2802 u114 114)⟩,⟨⟨(R Z576 u92 92),Z4135,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u90 Z1513 90),(R Z2299 u61 61),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨Z768,Z1640,Z2396,Z3417⟩,⟨(R Z1027 u5 5),Z1849,(R Z2646 u123 123),Z3762⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4072,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1347 u59 59),(R Z2062 u72 72),Z2833⟩,⟨⟨Z619,(R (R Z4152 u50 50) u114 114),Z619,Z619⟩,Z1541,(R Z2328 u125 125),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u65 Z824 65),Z1704,(R (R Z2456 u44 44) u64 64),Z3577⟩,⟨(R u6 Z1077 6),Z1892,Z2682,Z3826⟩⟩,⟨⟨⟨(R u90 Z466 90),Z4090,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1394,(R (R Z2141 u44 44) u58 58),Z2853⟩,⟨(R u70 Z673 70),Z1571,Z2356,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z913,(R u43 Z1757 43),(R Z2487 u128 128),Z3651⟩,⟨(R u71 Z1139 71),(R u70 Z1941 70),(R Z2721 u61 61),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4025 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1196,(R u71 Z1997 71),Z2767⟩,⟨⟨(R Z550 u44 44),Z4114,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1485,Z2265,(R Z2907 u128 128)⟩,⟨(R u71 Z729 71),(R Z1610 u64 64),Z2382,Z3375⟩,⟨Z981,Z1830,(R Z2619 u59 59),Z3721⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4044,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u90 Z1312 90),Z2038,Z2807⟩,⟨⟨Z580,(R (R Z4140 u50 50) u114 114),Z580,Z580⟩,(R u90 Z1518 90),Z2306,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨Z777,(R u1 Z1659 1),Z2410,Z3439⟩,⟨Z1035,Z1860,Z2654,Z3786⟩⟩,⟨⟨⟨(R Z417 u89 89),Z4076,(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R u57 (R u43 Z2076 43) 57),Z2837⟩,⟨⟨(R Z628 u69 69),Z4156,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1550,Z2333,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z837 65),Z1721,Z2462,Z3602⟩,⟨(R u70 Z1093 70),Z1905,Z2692,Z3830⟩⟩,⟨⟨⟨(R u43 Z484 43),(R (R Z4095 u50 50) u114 114),(R u43 Z484 43),(R u43 Z484 43)⟩,Z1431,Z2161,Z2857⟩,⟨(R u70 Z679 70),Z1576,Z2360,Z3318⟩,⟨Z928,Z1773,(R u57 Z2503 57),Z3656⟩,⟨(R u71 Z1148 71),(R u70 Z1949 70),Z2730,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4029,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1204,(R u71 Z2003 71),Z2782⟩,⟨⟨Z554,Z4118,Z554,Z554⟩,Z1497,Z2269,(R Z2911 u128 128)⟩,⟨Z746,Z1616,(R u43 Z2387 43),Z3382⟩,⟨Z993,Z1837,Z2627,Z3735⟩⟩,⟨⟨⟨Z368,Z4063,Z368,Z368⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2043,Z2814⟩,⟨⟨(R Z601 u5 5),Z4144,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1523,Z2313,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R Z787 u72 72),(R u65 Z1679 65),Z2418,Z3472⟩,⟨Z1043,(R Z1875 u5 5),Z2664,Z3792⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z4082,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,Z1380,(R u121 Z2098 121),Z2841⟩,⟨⟨(R u6 Z650 6),Z4160,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1562,Z2339,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u90 Z873 90),(R (R Z1743 u66 66) u114 114),Z2472,Z3615⟩,⟨(R u70 Z1100 70),(R u6 Z1920 6),(R Z2696 u114 114),Z3839⟩⟩,⟨⟨⟨Z501,Z4099,Z501,Z501⟩,(R Z1450 u61 61),(R Z2168 u122 122),(R Z2880 u64 64)⟩,⟨(R u7 Z694 7),Z1582,Z2365,Z3327⟩,⟨Z935,(R (R Z1794 u67 67) u107 107),(R u121 Z2528 121),Z3670⟩,⟨(R u71 Z1155 71),Z1958,Z2745,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4034,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1213 u72 72),Z2016,Z2793⟩,⟨⟨Z564,Z4122,Z564,Z564⟩,Z1509,(R Z2273 u107 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z755,(R (R Z1636 u92 92) u128 128),Z2392,Z3388⟩,⟨(R Z1002 u92 92),Z1841,(R Z2641 u123 123),Z3758⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4068,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1336,Z2051,Z2821⟩,⟨⟨Z612,(R (R Z4148 u50 50) u114 114),Z612,Z612⟩,Z1534,(R Z2323 u125 125),Z3178⟩,⟨Z792,(R u65 Z1685 65),(R Z2430 u107 107),Z3517⟩,⟨(R Z1053 u69 69),Z1884,Z2678,Z3816⟩⟩,⟨⟨⟨Z454,Z4086,Z454,Z454⟩,Z1384,(R Z2112 u107 107),Z2846⟩,⟨⟨(R u70 Z664 70),Z4164,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1566,Z2343,(R (R Z3237 u59 59) u61 61)⟩,⟨Z898,(R u43 Z1748 43),Z2483,Z3632⟩,⟨Z1110,(R u6 Z1925 6),Z2703,Z3861⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),Z4105,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1462,(R (R (R u43 Z2194 43) u44 44) u59 59),(R Z2885 u64 64)⟩,⟨(R u7 Z704 7),Z1586,Z2369,Z3335⟩,⟨(R Z945 u67 67),Z1799,(R Z2537 u114 114),Z3707⟩,⟨Z1168,(R u7 Z1973 7),(R Z2751 u125 125),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4020,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1181,(R u71 Z1991 71),Z2757⟩,⟨⟨Z529,Z4110,Z529,Z529⟩,(R (R Z1479 u89 89) u125 125),Z2262,Z2898⟩,⟨(R u71 Z723 71),Z1595,Z2379,Z3353⟩,⟨Z976,(R Z1824 u44 44),(R Z2615 u59 59),Z3716⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4041 u50 50) u114 114),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1232 57),Z2028,(R Z2804 u114 114)⟩,⟨⟨(R Z577 u92 92),Z4137,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u90 Z1514 90),(R Z2301 u61 61),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨Z771,(R u1 Z1644 1),Z2398,Z3427⟩,⟨Z1031,Z1850,Z2647,Z3763⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4073,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1348 u59 59),Z2064,Z2834⟩,⟨⟨Z622,Z4153,Z622,Z622⟩,Z1544,Z2329,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z828 65),(R (R Z1716 u2 2) u50 50),(R (R Z2458 u44 44) u64 64),Z3578⟩,⟨(R u70 Z1086 70),Z1895,Z2683,Z3827⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4091,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1395,Z2154,Z2854⟩,⟨(R u70 Z674 70),Z1572,Z2357,(R (R Z3261 u125 125) u128 128)⟩,⟨Z916,(R u43 Z1760 43),Z2488,Z3652⟩,⟨(R u71 Z1142 71),(R u70 Z1944 70),(R Z2722 u61 61),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4026,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1198,(R u71 Z1999 71),Z2768⟩,⟨⟨(R Z551 u44 44),Z4115,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1490,Z2266,Z2908⟩,⟨(R u71 Z730 71),(R Z1612 u64 64),(R u43 Z2383 43),Z3376⟩,⟨Z983,Z1832,(R Z2620 u59 59),Z3722⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4045,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R u90 (R Z1317 u89 89) 90) u92 92) u122 122),Z2039,Z2808⟩,⟨⟨Z590,Z4141,Z590,Z590⟩,(R u90 Z1519 90),Z2307,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨Z781,(R u65 Z1670 65),Z2411,Z3441⟩,⟨Z1037,Z1866,Z2655,Z3787⟩⟩,⟨⟨⟨Z421,Z4077,Z421,Z421⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R u57 (R u43 Z2078 43) 57),Z2838⟩,⟨⟨(R u6 Z638 6),Z4157,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1553,Z2335,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R Z840 u89 89),Z1724,Z2466,Z3610⟩,⟨(R u70 Z1095 70),(R u6 Z1912 6),Z2693,Z3833⟩⟩,⟨⟨⟨(R u43 Z490 43),Z4096,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1433,(R Z2164 u122 122),Z2858⟩,⟨Z682,Z1578,Z2361,Z3319⟩,⟨Z929,Z1775,(R u57 Z2505 57),Z3661⟩,⟨(R u71 Z1150 71),(R u70 Z1950 70),Z2733,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4030,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1207,(R u71 Z2004 71),Z2783⟩,⟨⟨Z557,Z4119,Z557,Z557⟩,(R Z1502 u26 26),(R Z2270 u107 107),(R u57 Z2926 57)⟩,⟨Z749,Z1627,(R u43 Z2388 43),Z3384⟩,⟨(R Z998 u92 92),Z1838,Z2633,Z3737⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4064,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R u90 Z1321 90) u92 92) u122 122),Z2045,Z2817⟩,⟨⟨(R Z602 u5 5),Z4145,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u90 Z1525 90),Z2315,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨(R Z789 u72 72),(R u65 Z1681 65),Z2422,Z3508⟩,⟨Z1045,Z1880,Z2665,Z3803⟩⟩,⟨⟨⟨(R u90 Z450 90),(R (R Z4083 u50 50) u114 114),(R u90 Z450 90),(R u90 Z450 90)⟩,Z1381,(R u121 Z2100 121),Z2843⟩,⟨⟨(R u6 Z651 6),Z4161,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1563,Z2340,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u90 Z876 90),(R (R Z1744 u66 66) u114 114),Z2474,Z3616⟩,⟨(R u70 Z1102 70),(R u6 Z1921 6),(R Z2697 u114 114),Z3840⟩⟩,⟨⟨⟨Z503,Z4100,Z503,Z503⟩,(R Z1451 u61 61),(R Z2169 u122 122),(R Z2881 u64 64)⟩,⟨(R u7 Z697 7),Z1583,Z2366,Z3328⟩,⟨Z937,(R (R Z1796 u67 67) u107 107),(R u121 Z2529 121),Z3689⟩,⟨(R u71 Z1156 71),(R u7 Z1962 7),(R Z2747 u125 125),Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4035,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1214 u72 72),Z2019,Z2794⟩,⟨⟨Z566,Z4132,Z566,Z566⟩,Z1510,(R Z2274 u107 107),(R u121 Z2942 121)⟩,⟨Z758,(R Z1637 u128 128),(R u43 Z2393 43),Z3390⟩,⟨(R Z1003 u92 92),Z1846,(R Z2642 u123 123),Z3759⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4069,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1344 u59 59),Z2054,Z2823⟩,⟨⟨Z613,(R (R Z4149 u50 50) u114 114),Z613,Z613⟩,Z1535,(R Z2325 u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z806 1),Z1687,(R Z2431 u107 107),Z3572⟩,⟨(R Z1056 u69 69),Z1886,Z2679,Z3817⟩⟩,⟨⟨⟨(R u90 Z457 90),Z4087,(R u90 Z457 90),(R u90 Z457 90)⟩,Z1385,Z2117,Z2847⟩,⟨⟨(R u70 Z667 70),Z4165,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1567,Z2345,Z3257⟩,⟨Z902,(R u43 Z1751 43),(R Z2484 u128 128),Z3633⟩,⟨(R u7 Z1122 7),(R u70 Z1935 70),Z2706,Z3866⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u107 107),(R (R Z4106 u50 50) u114 114),(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1468,(R (R (R u43 Z2195 43) u44 44) u59 59),Z2886⟩,⟨(R u71 Z714 71),Z1587,Z2371,Z3337⟩,⟨(R Z947 u67 67),Z1800,Z2594,Z3708⟩,⟨Z1172,(R u7 Z1974 7),(R Z2752 u125 125),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1193,(R u71 Z1993 71),Z2761⟩,⟨⟨Z530,Z4111,Z530,Z530⟩,(R (R Z1480 u89 89) u125 125),Z2263,Z2904⟩,⟨(R u71 Z726 71),Z1599,Z2380,Z3372⟩,⟨Z978,Z1827,(R Z2616 u59 59),Z3718⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4042,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1234 57),(R Z2033 u8 8),(R Z2805 u114 114)⟩,⟨⟨(R Z578 u92 92),Z4138,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1516,(R Z2302 u61 61),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨Z772,(R u1 Z1647 1),(R u43 Z2399 43),Z3432⟩,⟨Z1032,Z1851,Z2652,Z3764⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4074,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1365,(R u57 (R u43 Z2067 43) 57),Z2835⟩,⟨⟨Z625,Z4154,Z625,Z625⟩,Z1547,Z2330,Z3204⟩,⟨(R u65 Z830 65),(R (R Z1718 u2 2) u50 50),(R (R Z2460 u44 44) u64 64),Z3579⟩,⟨(R u70 Z1089 70),(R Z1900 u69 69),Z2690,Z3828⟩⟩,⟨⟨⟨Z474,Z4093,Z474,Z474⟩,Z1428,Z2156,Z2855⟩,⟨(R u70 Z676 70),Z1573,Z2358,(R (R Z3263 u123 123) u125 125)⟩,⟨Z925,(R u43 Z1763 43),(R u57 Z2499 57),Z3653⟩,⟨(R u71 Z1144 71),(R u70 Z1946 70),(R Z2726 u61 61),Z3876⟩⟩⟩,⟨⟨⟨⟨Z141,Z4027,Z141,Z141⟩,Z1200,(R u71 Z2000 71),(R Z2776 u50 50)⟩,⟨⟨(R Z552 u44 44),(R (R Z4116 u50 50) u114 114),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1491,Z2267,(R Z2909 u128 128)⟩,⟨(R u71 Z732 71),(R Z1613 u64 64),Z2385,Z3378⟩,⟨Z984,Z1833,Z2621,Z3724⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4046,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R u90 (R Z1318 u89 89) 90) u92 92) u122 122),Z2040,Z2810⟩,⟨⟨Z596,Z4142,Z596,Z596⟩,(R u90 Z1520 90),Z2309,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨Z784,(R u65 Z1673 65),Z2412,Z3443⟩,⟨Z1039,Z1869,Z2656,Z3789⟩⟩,⟨⟨⟨Z425,Z4078,Z425,Z425⟩,(R (R Z1373 u92 92) u123 123),(R u57 (R u43 Z2080 43) 57),Z2839⟩,⟨⟨(R u6 Z641 6),Z4158,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1555,Z2336,(R (R Z3209 u122 122) u125 125)⟩,⟨Z845,Z1730,Z2468,Z3613⟩,⟨(R u70 Z1097 70),(R u6 Z1915 6),(R Z2694 u114 114),Z3835⟩⟩,⟨⟨⟨(R u43 Z493 43),Z4097,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1434,(R Z2166 u122 122),Z2859⟩,⟨Z686,Z1579,Z2362,Z3320⟩,⟨Z931,Z1778,(R u57 Z2506 57),Z3663⟩,⟨(R u71 Z1152 71),(R u70 Z1951 70),Z2736,Z3880⟩⟩⟩,⟨⟨⟨⟨Z187,Z4031,Z187,Z187⟩,(R Z1210 u72 72),Z2005,Z2787⟩,⟨⟨Z560,Z4120,Z560,Z560⟩,(R Z1506 u26 26),(R Z2271 u107 107),(R u57 Z2927 57)⟩,⟨Z751,(R Z1634 u92 92),(R u43 Z2389 43),Z3385⟩,⟨(R Z999 u92 92),Z1839,Z2636,Z3739⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4065,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1322,Z2048,Z2819⟩,⟨⟨Z609,Z4146,Z609,Z609⟩,(R u90 Z1526 90),Z2317,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨(R Z790 u72 72),(R u65 Z1682 65),Z2424,Z3509⟩,⟨Z1048,Z1881,Z2666,Z3806⟩⟩,⟨⟨⟨Z451,Z4084,Z451,Z451⟩,Z1382,(R u121 Z2107 121),Z2844⟩,⟨⟨(R u6 Z653 6),Z4162,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1564,Z2341,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u90 Z882 90),(R (R Z1745 u66 66) u114 114),Z2479,Z3619⟩,⟨(R u70 Z1103 70),(R u6 Z1923 6),(R Z2699 u114 114),Z3841⟩⟩,⟨⟨⟨Z506,Z4101,Z506,Z506⟩,Z1456,(R (R (R u43 Z2191 43) u44 44) u59 59),(R Z2883 u64 64)⟩,⟨(R u7 Z700 7),Z1584,Z2367,Z3331⟩,⟨Z939,(R (R Z1797 u67 67) u107 107),(R u121 Z2531 121),Z3690⟩,⟨Z1158,(R u7 Z1967 7),(R Z2748 u125 125),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4036,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1215 u72 72),Z2022,(R Z2800 u114 114)⟩,⟨⟨(R Z574 u92 92),(R (R Z4133 u50 50) u114 114),(R Z574 u92 92),(R Z574 u92 92)⟩,Z1511,Z2276,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨(R Z760 u8 8),(R (R Z1638 u92 92) u128 128),(R u43 Z2394 43),Z3412⟩,⟨Z1004,Z1847,(R Z2644 u123 123),Z3760⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4070 u50 50) u114 114),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1345 u59 59),(R Z2059 u72 72),Z2824⟩,⟨⟨Z616,(R (R Z4150 u50 50) u114 114),Z616,Z616⟩,Z1538,(R Z2326 u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z811 1),Z1693,(R Z2433 u107 107),Z3574⟩,⟨Z1057,Z1889,Z2680,Z3823⟩⟩,⟨⟨⟨(R u90 Z459 90),Z4088,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1392,(R (R Z2138 u44 44) u58 58),Z2849⟩,⟨⟨(R u70 Z668 70),Z4166,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1569,Z2346,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z905,Z1752,(R Z2485 u128 128),Z3635⟩,⟨(R u7 Z1129 7),(R u70 Z1938 70),Z2707,Z3868⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u107 107),Z4107,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R (R Z1476 u89 89) u125 125),(R (R u43 Z2196 43) u59 59),Z2888⟩,⟨(R u71 Z717 71),Z1588,Z2372,Z3339⟩,⟨(R Z950 u67 67),Z1805,Z2597,Z3710⟩,⟨Z1174,(R u7 Z1977 7),Z2753,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4024,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1194,(R u71 Z1994 71),Z2762⟩,⟨⟨Z533,Z4112,Z533,Z533⟩,Z1481,Z2264,(R Z2906 u128 128)⟩,⟨(R u71 Z727 71),(R Z1609 u64 64),Z2381,Z3373⟩,⟨Z980,Z1828,(R Z2618 u59 59),Z3719⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4043,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1235 57),(R Z2034 u8 8),Z2806⟩,⟨⟨(R Z579 u92 92),Z4139,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1517,Z2304,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨Z775,(R u1 Z1653 1),(R u43 Z2401 43),Z3433⟩,⟨Z1034,Z1852,Z2653,Z3784⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4075,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R u57 Z2070 57),Z2836⟩,⟨⟨(R Z627 u69 69),Z4155,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1549,Z2332,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z834 65),Z1720,(R (R Z2461 u44 44) u64 64),Z3591⟩,⟨(R u70 Z1091 70),(R Z1901 u69 69),Z2691,Z3829⟩⟩,⟨⟨⟨(R u43 Z481 43),Z4094,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1430,Z2158,Z2856⟩,⟨(R u70 Z677 70),Z1575,Z2359,Z3317⟩,⟨Z926,(R Z1769 u3 3),(R u57 Z2502 57),Z3654⟩,⟨(R u71 Z1146 71),(R u70 Z1947 70),Z2729,Z3877⟩⟩⟩,⟨⟨⟨⟨Z161,Z4028,Z161,Z161⟩,Z1202,(R u71 Z2002 71),Z2781⟩,⟨⟨(R Z553 u44 44),Z4117,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1496,Z2268,(R Z2910 u128 128)⟩,⟨Z739,Z1615,Z2386,Z3380⟩,⟨Z990,Z1836,Z2624,Z3733⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4047,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R (R u90 (R Z1319 u89 89) 90) u92 92) u122 122),Z2042,Z2811⟩,⟨⟨Z599,Z4143,Z599,Z599⟩,Z1522,Z2311,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨(R Z786 u72 72),(R u65 Z1676 65),Z2416,Z3446⟩,⟨Z1041,(R Z1874 u5 5),Z2657,Z3791⟩⟩,⟨⟨⟨Z434,Z4079,Z434,Z434⟩,(R (R Z1374 u89 89) u123 123),(R u121 Z2096 121),Z2840⟩,⟨⟨(R u6 Z647 6),Z4159,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1561,Z2337,Z3211⟩,⟨Z872,(R (R Z1742 u66 66) u114 114),Z2470,Z3614⟩,⟨(R u70 Z1099 70),(R u6 Z1918 6),(R Z2695 u114 114),Z3837⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4098,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1440,(R Z2167 u122 122),Z2863⟩,⟨(R u7 Z691 7),Z1581,Z2363,Z3321⟩,⟨Z933,Z1784,(R u121 Z2525 121),Z3666⟩,⟨(R u71 Z1153 71),Z1952,Z2739,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4033,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1212 u72 72),Z2011,Z2788⟩,⟨⟨Z562,Z4121,Z562,Z562⟩,(R u90 Z1508 90),(R Z2272 u107 107),(R u57 Z2928 57)⟩,⟨Z752,(R (R Z1635 u92 92) u128 128),Z2390,Z3386⟩,⟨(R Z1001 u92 92),Z1840,Z2639,Z3756⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4066,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1330,Z2049,Z2820⟩,⟨⟨Z610,(R (R Z4147 u50 50) u114 114),Z610,Z610⟩,Z1531,Z2320,Z3158⟩,⟨(R Z791 u72 72),(R u65 Z1684 65),(R Z2429 u107 107),Z3512⟩,⟨(R Z1051 u69 69),Z1883,Z2667,Z3811⟩⟩,⟨⟨⟨(R u90 Z453 90),Z4085,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1383,(R u121 Z2109 121),Z2845⟩,⟨⟨(R u70 Z661 70),Z4163,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1565,Z2342,(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z894 u66 66) u114 114),Z1746,(R Z2482 u128 128),Z3620⟩,⟨Z1105,(R u6 Z1924 6),Z2700,Z3854⟩⟩,⟨⟨⟨Z512,Z4102,Z512,Z512⟩,Z1457,(R (R (R u43 Z2193 43) u44 44) u59 59),(R Z2884 u64 64)⟩,⟨(R u7 Z703 7),Z1585,Z2368,Z3333⟩,⟨Z942,(R (R Z1798 u67 67) u107 107),(R u121 Z2532 121),Z3696⟩,⟨Z1163,(R u7 Z1968 7),(R Z2750 u125 125),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4037,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1229 57),Z2023,(R Z2801 u114 114)⟩,⟨⟨Z575,Z4134,Z575,Z575⟩,(R u90 Z1512 90),(R Z2297 u61 61),Z3052⟩,⟨Z766,(R (R Z1639 u92 92) u128 128),(R u43 Z2395 43),Z3415⟩,⟨Z1017,Z1848,(R Z2645 u123 123),Z3761⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4071,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1346 u59 59),(R Z2061 u72 72),Z2829⟩,⟨⟨Z618,(R (R Z4151 u50 50) u114 114),Z618,Z618⟩,Z1540,(R Z2327 u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z821 65),Z1695,Z2435,Z3575⟩,⟨(R u6 Z1067 6),Z1890,Z2681,Z3824⟩⟩,⟨⟨⟨(R u90 Z463 90),Z4089,(R u90 Z463 90),(R u90 Z463 90)⟩,Z1393,(R (R Z2140 u44 44) u58 58),Z2850⟩,⟨⟨(R u70 Z670 70),Z4167,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1570,Z2348,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z907,(R u43 Z1754 43),(R Z2486 u128 128),Z3641⟩,⟨(R u7 Z1130 7),(R u70 Z1940 70),Z2712,Z3873⟩⟩,⟨⟨⟨Z527,Z4108,Z527,Z527⟩,(R (R Z1477 u89 89) u125 125),Z2260,Z2891⟩,⟨(R u71 Z720 71),Z1590,Z2374,Z3341⟩,⟨Z951,Z1811,Z2600,Z3712⟩,⟨Z1176,(R u7 Z1978 7),Z2755,Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
