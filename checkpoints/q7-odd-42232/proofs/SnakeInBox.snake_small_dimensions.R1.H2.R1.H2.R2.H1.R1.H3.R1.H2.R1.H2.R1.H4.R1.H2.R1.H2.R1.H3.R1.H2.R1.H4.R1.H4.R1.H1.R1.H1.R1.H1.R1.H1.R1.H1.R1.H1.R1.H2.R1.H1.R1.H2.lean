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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 139650460008506) (lf 548883) (lf 548883)) (lf 11879686309) (lf 15906611405) (lf 1117024664621465768)) (node (lf 10256632915856673923090) (lf 1499302) (lf 1744981) (lf 110621361574202983892762670)) (node (lf 2214846487) (lf 69823350956079) (lf 68725718605901) (lf 139104060407996)) (node (lf 10846928735012546469922) (lf 127007486189767) (lf 123710025179345) (lf 3162439))) (node (node (node (lf 630829) (lf 131954818023496) (lf 630829) (lf 630829)) (lf 11879702695) (lf 13893198023) (lf 131407411962059)) (node (lf 88520954912905) (lf 1531963) (lf 6376022039) (lf 140203773452463)) (node (lf 1318945) (lf 106115557105825) (lf 121510733455517) (lf 3227907)) (node (lf 1035927981531652258) (lf 119311039013063) (lf 7181459523) (lf 3252619))) (node (node (node (lf 1812127763) (lf 139652607492186) (lf 1812127763) (lf 1812127763)) (lf 106114751783085) (lf 12396716473473078771788) (lf 68727060930605)) (node (lf 102814874558611) (lf 35738222026797) (lf 136903761928345) (lf 132507192074417)) (node (lf 123708011454621) (lf 13624713411) (lf 53332690034767) (lf 3326223)) (node (lf 1044931881915941000) (lf 113813212455107) (lf 128108608643239) (lf 100066832859176))) (node (node (node (lf 117108257235091) (lf 138553901154406) (lf 117108257235091) (lf 117108257235091)) (lf 3959840787) (lf 1728595) (lf 69826572574827)) (node (lf 6241394717) (lf 139100906021021) (lf 122610245066907) (lf 1851602)) (node (lf 15235113123) (lf 117111747322053) (lf 140202833862875) (lf 3211559)) (node (lf 837765199746654370) (lf 7315497035) (lf 57731273269289) (lf 1490998)))) (node (node (node (node (lf 1597603) (lf 123158187999296) (lf 1597603) (lf 1597603)) (lf 15906218149) (lf 6376005711) (lf 1925227)) (node (lf 100615985488019) (lf 12282282134) (lf 121510330785989) (lf 132507192090799)) (node (lf 4228112411) (lf 69823216705591) (lf 53332555767837) (lf 8523726910)) (node (lf 100616656707747) (lf 126457663258823) (lf 123709890896033) (lf 3342667))) (node (node (node (lf 1679533) (lf 123159530176596) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 16040714439) (lf 1071986469458690250)) (node (lf 972865490711134356) (lf 33539064487963) (lf 6308904982) (lf 9372026984762365821102)) (node (lf 35736342732825) (lf 106115489988768) (lf 139103322218709) (lf 3211529)) (node (lf 3837174995301750325256) (lf 8560262142083443769540) (lf 15504007331) (lf 100065759117336))) (node (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (lf 132504104607919) (lf 123709085573321) (lf 132507057873069)) (node (lf 120407194820755) (lf 68723570860061) (lf 1794139) (lf 132506789224625)) (node (lf 1008911880453079196) (lf 14161600707) (lf 8523620447) (lf 3326229)) (node (lf 58827831861283) (lf 129206375243971) (lf 1071984270166999238) (lf 123156577386536))) (node (node (node (lf 10537345173) (lf 138554169589866) (lf 10537345173) (lf 10537345173)) (lf 1343636) (lf 5704933395) (lf 62129856897103)) (node (lf 10805813403) (lf 139101174472877) (lf 999920078253867162) (lf 2040024)) (node (lf 95119098552483) (lf 116561924391109) (lf 140202699612367) (lf 3309867)) (node (lf 1417261) (lf 6241755205) (lf 66527500509225) (lf 138550679928886)))) (node (node (node (node (lf 145138219417609) (lf 131954281152576) (lf 145138219417609) (lf 145138219417609)) (lf 3288719399) (lf 7449731147) (lf 61030076801067)) (node (lf 1253401) (lf 31339772715033) (lf 121510599237781) (lf 140203907735759)) (node (lf 6375858207) (lf 69823216672799) (lf 68725718556701) (lf 2089198)) (node (lf 127005875314855) (lf 57729796874311) (lf 1013431976714764448) (lf 3277149))) (node (node (node (lf 148439304618014) (lf 131955623329876) (lf 148439304618014) (lf 148439304618014)) (lf 62125695688745) (lf 53331750412361) (lf 1071985919098699946)) (node (lf 1269787) (lf 279255615845777434) (lf 136904298930389) (lf 62129856946225)) (node (lf 10625756950164884652056) (lf 4765294659) (lf 139103053717709) (lf 3260685)) (node (lf 128104447402149) (lf 8560262142083443769480) (lf 1892455) (lf 116558433779736))) (node (node (node (lf 14161240211) (lf 1884262) (lf 14161240211) (lf 14161240211)) (lf 132504104607913) (lf 132505178579145) (lf 139104396091565)) (node (lf 981871590655615122) (lf 12953559227) (lf 423388948615217178) (lf 1085498367919390896)) (node (lf 2617548835) (lf 8338874188302428700867) (lf 6376087631) (lf 3195163)) (node (lf 129204361732267) (lf 129207314800843) (lf 1071984270166769830) (lf 138549740404776))) (node (node (node (lf 954848893111279762) (lf 139654083887216) (lf 954848893111279762) (lf 954848893111279762)) (lf 34638441930775) (lf 6107586627) (lf 69826438324327)) (node (lf 10805813397) (lf 9298023808194401632412) (lf 1810525) (lf 68726792364093)) (node (lf 94569275629730) (lf 5302198343) (lf 1144037465621479582) (lf 3309881)) (node (lf 7315267629) (lf 13758980293) (lf 136904835915977) (lf 116560715481146)))) (node (node (node (node (lf 13423018121) (lf 123158724870216) (lf 13423018121) (lf 13423018121)) (lf 4228243495) (lf 14027448523) (lf 486447590205374506)) (node (lf 252219172996694024) (lf 66524816023593) (lf 990910679573217428) (lf 131407411994799)) (node (lf 10671579287) (lf 292768064666533936) (lf 139103322218715) (lf 3162371)) (node (lf 127005875364007) (lf 468418346611163144) (lf 1859683) (lf 3342701))) (node (node (node (lf 13825851550) (lf 123159932829786) (lf 13825851550) (lf 13825851550)) (lf 62126769446957) (lf 62128917192781) (lf 62129722712109)) (node (lf 10404224882845128286226) (lf 103366643761306) (lf 136903762026649) (lf 508967238280806448)) (node (lf 123705863954585) (lf 5033746499) (lf 9298154428528259072156) (lf 3211535)) (node (lf 792726454291169416) (lf 58829979639883) (lf 468430992672604198) (lf 128653061865496))) (node (node (node (lf 46731190542357) (lf 2064508) (lf 46731190542357) (lf 46731190542357)) (lf 3959873587) (lf 1080978823360118984) (lf 1135037413930401964)) (node (lf 4093878299) (lf 12685107373) (lf 122610379350171) (lf 811059)) (node (lf 11476967587) (lf 1459208065542299714) (lf 69825364451359) (lf 3277089)) (node (lf 102816082649251) (lf 1053962173398212802) (lf 62129454243913) (lf 109963377180726))) (node (node (lf 2080579607) (lf 279253966913945638) (lf 14295916691) (lf 69826438324271)) (node (lf 14832345237) (lf 69823350956091) (lf 53332555816989) (lf 139104127525053)) (node (lf 56628540153895) (lf 6912860231) (lf 53332622934096) (lf 3178821)) (node (lf 11879686315) (lf 14832771277) (lf 136905372803241) (lf 126456320278586))))) (node (node (node (node (node (lf 141841429446674) (lf 109964048269376) (lf 141841429446674) (lf 141841429446674)) (lf 12685025453) (lf 8707854109071898132676) (lf 1080992019110232232)) (node (lf 87421443301523) (lf 1499286) (lf 50583239802948) (lf 132507192090855)) (node (lf 4228128799) (lf 69823350956063) (lf 68725718605853) (lf 2089087)) (node (lf 10847144907794660253730) (lf 127007486173379) (lf 123710025179297) (lf 3342663))) (node (node (node (lf 147339658756124) (lf 138551887888456) (lf 147339658756124) (lf 147339658756124)) (lf 16040468655) (lf 14966972619) (lf 131407411962027)) (node (lf 119307817394325) (lf 34638710399019) (lf 5570617367) (lf 9372026984762366017742)) (node (lf 35736342749209) (lf 106115489988768) (lf 139103053766861) (lf 3326211)) (node (lf 1384489) (lf 128107132035269) (lf 7181459491) (lf 3187075))) (node (node (node (lf 3422740499) (lf 1835104) (lf 3422740499) (lf 3422740499)) (lf 132503030849709) (lf 114912858317001) (lf 13429734148749316948012)) (node (lf 120407060603027) (lf 35738222026781) (lf 1008925627771322520) (lf 132507191877809)) (node (lf 123708011454617) (lf 14161584323) (lf 69825498701915) (lf 3178773)) (node (lf 1400875) (lf 120410416455883) (lf 131407143526599) (lf 102265856147496))) (node (node (node (lf 10537312403) (lf 139653412798566) (lf 10537312403) (lf 10537312403)) (lf 12684927125) (lf 696403) (lf 62129856929871)) (node (lf 4093878293) (lf 12953559213) (lf 122610245001371) (lf 2039929)) (node (lf 1017906985415508131) (lf 112163609419970) (lf 123710025195679) (lf 3227943)) (node (lf 1053937981860438178) (lf 5436448837) (lf 66528037642313) (lf 126456051843126)))) (node (node (node (node (lf 13020446866) (lf 1572928) (lf 13020446866) (lf 13020446866)) (lf 15906349229) (lf 7449747535) (lf 61030211084363)) (node (lf 86871620378770) (lf 35737953558569) (lf 121510330785941) (lf 140203907735783)) (node (lf 6375596059) (lf 69823216705583) (lf 68725987057741) (lf 8523595838)) (node (lf 127004935774371) (lf 126457663250626) (lf 123709622460577) (lf 3178833))) (node (node (node (lf 13691617436) (lf 1736788) (lf 13691617436) (lf 13691617436)) (lf 1071953480082866342) (lf 16040845519) (lf 1071986469458690218)) (node (lf 972861642219094152) (lf 32439015923739) (lf 5503500310) (lf 9372026984762097385646)) (node (lf 53330676293661) (lf 12953452704) (lf 123709890928797) (lf 3178765)) (node (lf 3837174995301750308872) (lf 7969930299079227113608) (lf 15772442819) (lf 102264782405656))) (node (node (node (lf 10403094675) (lf 136354475212896) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 132505178595529) (lf 139104127639757)) (node (lf 120409073901723) (lf 68723839311917) (lf 52233044189259) (lf 1085498367919587536)) (node (lf 1008911880453079192) (lf 15235342531) (lf 6510338079) (lf 3162391)) (node (lf 10994520702001000833058) (lf 129207314784459) (lf 1071984270166999206) (lf 1376296))) (node (node (node (lf 117108525703317) (lf 139653681234026) (lf 117108525703317) (lf 117108525703317)) (lf 12617810068) (lf 745555) (lf 62129856897071)) (node (lf 10537361557) (lf 139101174472861) (lf 999920078253801626) (lf 16712007896)) (node (lf 11342749859) (lf 1630279) (lf 140202699612319) (lf 3178801)) (node (lf 4094009387) (lf 7315497029) (lf 136905372803303) (lf 139650191573046)))) (node (node (node (node (lf 145140366901257) (lf 138551351017536) (lf 145140366901257) (lf 145140366901257)) (lf 4228259887) (lf 6375989319) (lf 495455339820105802)) (node (lf 18143619768341) (lf 66524279136297) (lf 119311307415701) (lf 140203907735727)) (node (lf 10805829787) (lf 96111964126363120197550110) (lf 105180088500219139439820828) (lf 2089182)) (node (lf 100617059360931) (lf 44535120453641) (lf 1013431976714698912) (lf 3342685))) (node (node (node (lf 1433759) (lf 136353669906516) (lf 1433759) (lf 1433759)) (lf 62126769446959) (lf 62128917192783) (lf 1941613)) (node (lf 50031738724379) (lf 103916399583387) (lf 123709622493337) (lf 62129856913457)) (node (lf 106113677910173) (lf 5033730115) (lf 139103053717661) (lf 3293453)) (node (lf 128104984289447) (lf 8560262142083443753096) (lf 56631493189671) (lf 123155503644696))) (node (node (node (lf 945840594210685075) (lf 1917034) (lf 945840594210685075) (lf 945840594210685075)) (lf 864788446912544936) (lf 132506252353741) (lf 1135039063399416012)) (node (lf 1286173) (lf 106115557187757) (lf 414381199000682522) (lf 1085498367650955440)) (node (lf 2886000675) (lf 1613893) (lf 8523604059) (lf 3277083)) (node (lf 102815948431523) (lf 129207314768067) (lf 1071983720075411622) (lf 139649252048936))) (node (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 34638307680279) (lf 6107586579) (lf 61030076833871)) (node (lf 12684894365) (lf 35738356244535) (lf 53332555817045) (lf 8389492828)) (node (lf 1368103) (lf 56630151028807) (lf 1144037465621381278) (lf 3277117)) (node (lf 4094009381) (lf 14832738507) (lf 136904835915945) (lf 119859250413626)))) (node (node (node (node (lf 13423149193) (lf 1638472) (lf 13423149193) (lf 13423149193)) (lf 7449468967) (lf 14027448519) (lf 495454789460115498)) (node (lf 252219172996677640) (lf 66524816023577) (lf 972894631594852500) (lf 140203773485263)) (node (lf 14966579355) (lf 292768064666533920) (lf 123709890977949) (lf 3187075)) (node (lf 819750800968704162) (lf 468418346611146760) (lf 7181492323) (lf 3285391))) (node (node (node (lf 1543675923) (lf 1785946) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 62128917192777) (lf 68726792478797)) (node (lf 10404368998033204142098) (lf 103366643761306) (lf 136904298930377) (lf 508967238012370992)) (node (lf 123708011454623) (lf 6644359235) (lf 9298167940976408625308) (lf 3244303)) (node (lf 1044931881915957412) (lf 58829979607107) (lf 495453140528185382) (lf 131951596797976))) (node (node (node (lf 1243008891927830546) (lf 2080894) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 3691405347) (lf 1080987069898670284) (lf 1135039063399170220)) (node (lf 6241361947) (lf 12685107357) (lf 121510733439179) (lf 679987)) (node (lf 15235063971) (lf 112713432342723) (lf 8523604047) (lf 3293473)) (node (lf 129204361715875) (lf 1679437) (lf 62129454243881) (lf 116560447045686))) (node (node (lf 3691192343) (lf 279253966913945622) (lf 14698569923) (lf 69826438291535)) (node (lf 14832607389) (lf 35738356211759) (lf 51133398294605) (lf 16980476124)) (node (lf 56628003266595) (lf 12027736546106405347394) (lf 53332622934048) (lf 3195205)) (node (lf 11611234469) (lf 15906513101) (lf 132506789159081) (lf 128655343566906))))) (node (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 1695823) (lf 1117020816129196200)) (node (lf 100615582834835) (lf 12282282134) (lf 50583239802900) (lf 140203907735787)) (node (lf 6375612447) (lf 34638576148527) (lf 53332555767885) (lf 69826438225983)) (node (lf 10847144912193109418018) (lf 113263121064130) (lf 123710025113761) (lf 3162443))) (node (node (node (lf 1417373) (lf 139651399532616) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 16040714443) (lf 131407411765419)) (node (lf 720660063086346376) (lf 34638710399003) (lf 6375923735) (lf 9372026984762366017710)) (node (lf 53328528793625) (lf 12953551024) (lf 139103053766813) (lf 3350935)) (node (lf 3837174995301750325284) (lf 128107668906181) (lf 15772475619) (lf 3219847))) (node (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (lf 106114751783081) (lf 123709085573325) (lf 139104396091627)) (node (lf 120409073885339) (lf 68723839311931) (lf 1117012018828214424) (lf 132507057856721)) (node (lf 864779649745649816) (lf 15235326147) (lf 53332690034719) (lf 3227925)) (node (lf 58827831877675) (lf 129206509478091) (lf 127008828350631) (lf 105564391079976))) (node (node (node (lf 117108525670547) (lf 131957099724906) (lf 117108525670547) (lf 117108525670547)) (lf 1540260) (lf 6107603027) (lf 62129856929839)) (node (lf 6241361941) (lf 12953559197) (lf 120410684874907) (lf 16712007896)) (node (lf 1351717) (lf 116561655931074) (lf 140202833862863) (lf 3309863)) (node (lf 1053944579064430763) (lf 6241787981) (lf 66528037642281) (lf 128655075131446)))) (node (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 5302214727) (lf 61030211084331)) (node (lf 100066162573463) (lf 35737953558553) (lf 117112149942421) (lf 132507192058063)) (node (lf 4228112407) (lf 69823216705567) (lf 68725987057693) (lf 69826371108926)) (node (lf 100617059377319) (lf 1646665) (lf 1013431976714764496) (lf 3211601))) (node (node (node (lf 647199) (lf 126458065109076) (lf 647199) (lf 647199)) (lf 1450033) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (lf 972865490711134344) (lf 279256166205636650) (lf 6308806678) (lf 9372022478413690945710)) (node (lf 53330676293657) (lf 106115489988768) (lf 139103322218701) (lf 3195149)) (node (lf 97318121824421) (lf 8560226109437932765320) (lf 15772442787) (lf 105563317338136))) (node (node (node (lf 14161191059) (lf 138553498501216) (lf 14161191059) (lf 14161191059)) (lf 132503030833321) (lf 132506252353743) (lf 139104127639725)) (node (lf 120409073868947) (lf 68723839311901) (lf 423388948615282762) (lf 1085498367919587504)) (node (lf 1008911880453062808) (lf 14161633475) (lf 69825498701903) (lf 3227927)) (node (lf 10994736874783114616866) (lf 120410416439491) (lf 8781695141208057757862) (lf 126455112319016))) (node (node (node (lf 14295441557) (lf 136355548954736) (lf 14295441557) (lf 14295441557)) (lf 12617810068) (lf 680003) (lf 69826572574799)) (node (lf 12684861595) (lf 16980091053) (lf 990912328639266970) (lf 16712007896)) (node (lf 11611185315) (lf 4899528771) (lf 1144037465621479630) (lf 3211569)) (node (lf 7315234859) (lf 7315628109) (lf 132506789404873) (lf 105565599039546)))) (node (node (node (node (lf 110512261243017) (lf 139650862661696) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 7449731143) (lf 495455339820105770)) (node (lf 252219172996694036) (lf 66524279136281) (lf 121510330671253) (lf 140203773485287)) (node (lf 10805829783) (lf 1581121) (lf 123709890978005) (lf 17114710238)) (node (lf 127005338427555) (lf 468418346611163204) (lf 1013431976446263456) (lf 3318163))) (node (node (node (lf 1695903) (lf 138552693194836) (lf 1695903) (lf 1695903)) (lf 35737416605737) (lf 53331750395977) (lf 68727060930667)) (node (lf 50031738740763) (lf 12617998506) (lf 136903762026697) (lf 508967238281003088)) (node (lf 123705863954589) (lf 5570601027) (lf 8265136760400524181660) (lf 3326221)) (node (lf 97318121808009) (lf 1663051) (lf 495453140528414790) (lf 1245208))) (node (node (node (lf 1220629) (lf 1966192) (lf 1220629) (lf 1220629)) (lf 1080961229026328744) (lf 132506252353737) (lf 1135039063399415980)) (node (lf 2214830107) (lf 106115557187741) (lf 423388398255423514) (lf 1085497268139327664)) (node (lf 6644097059) (lf 46734143692867) (lf 6376087583) (lf 3178785)) (node (lf 129204227498147) (lf 981897982156300482) (lf 1908841) (lf 102266795671606))) (node (node (node (lf 1677910035) (lf 139654889193596) (lf 1677910035) (lf 1677910035)) (lf 30239992635415) (lf 14698586323) (lf 61030076833839)) (node (lf 14832378013) (lf 35738356244527) (lf 53332555817037) (lf 8389492796)) (node (lf 56627600613411) (lf 6912811079) (lf 1144036915530023070) (lf 3277119)) (node (lf 7315234853) (lf 15906480331) (lf 128108608430249) (lf 123157785346106)))) (node (node (node (node (lf 368669) (lf 126457259802696) (lf 368669) (lf 368669)) (lf 7449600047) (lf 14966989007) (lf 131407546245323)) (node (lf 88520954929301) (lf 66524279021593) (lf 990909030104334484) (lf 140203773485231)) (node (lf 14966579351) (lf 292768064398032928) (lf 121510733455565) (lf 3195139)) (node (lf 1035923583082487970) (lf 114912455614661) (lf 6913024067) (lf 3309935))) (node (node (node (lf 1812111379) (lf 131956025983066) (lf 1812111379) (lf 1812111379)) (lf 11215908654132681343016) (lf 12396644407632502292552) (lf 68726792478765)) (node (lf 102815008792731) (lf 12550750362) (lf 123709622395033) (lf 508966138500743216)) (node (lf 106113677893785) (lf 5570650179) (lf 1826911) (lf 3260687)) (node (lf 1044928033423917192) (lf 12175256455500821782594) (lf 495452590436827174) (lf 138548666662936))) (node (node (node (lf 86321931657363) (lf 128658296356966) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 1080987069898670280) (lf 1957999)) (node (lf 2214830101) (lf 16980091067) (lf 121510733439131) (lf 6577340466)) (node (lf 11476983971) (lf 117111478853827) (lf 8523603999) (lf 3195173)) (node (lf 129205167055019) (lf 5167996997) (lf 66527500755017) (lf 119858981978166))) (node (node (lf 3691175955) (lf 252231819058266134) (lf 14698569875) (lf 69826438291503)) (node (lf 8117414157133615939732) (lf 35738356211743) (lf 68725718605909) (lf 16980476092)) (node (lf 56628540137507) (lf 113812943986883) (lf 53332622835744) (lf 3227973)) (node (lf 12684992683) (lf 14832738501) (lf 136904835670185) (lf 131953878499386))))) (node (node (node (node (node (lf 1597587) (lf 119859653066816) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 5436465223) (lf 1117024664621220008)) (node (lf 100615985504407) (lf 12282282134) (lf 46734747664404) (lf 132507192090831)) (node (lf 2080595991) (lf 34638576148511) (lf 68725987057749) (lf 8523726942)) (node (lf 96218610196643) (lf 126457260597442) (lf 123709890961569) (lf 3195211))) (node (node (node (lf 1679517) (lf 119860995244116) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 14966972615) (lf 129207851638955)) (node (lf 7969714099905612644488) (lf 33539064487979) (lf 6308905030) (lf 8855513644349823500462)) (node (lf 53330676293663) (lf 12953551008) (lf 123709890928845) (lf 3178761)) (node (lf 3837174991453258285064) (lf 128107668971721) (lf 15504007363) (lf 92369177608216))) (node (node (node (lf 3025491222364862709779) (lf 128657893703776) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030849705) (lf 132505178595533) (lf 132507057873101)) (node (lf 102815008776339) (lf 68723570860077) (lf 1117015867454455960) (lf 132507057856689)) (node (lf 1008894837821505688) (lf 13624729795) (lf 6510338127) (lf 3277077)) (node (lf 58827831894059) (lf 120410282221763) (lf 131407143297191) (lf 116559507521576))) (node (node (node (lf 14295408787) (lf 136355146301546) (lf 14295408787) (lf 14295408787)) (lf 1540244) (lf 5704933443) (lf 69826572574823)) (node (lf 6241624093) (lf 16980123837) (lf 999920078253867210) (lf 2040040)) (node (lf 160531650748450) (lf 116561924366530) (lf 140202833862815) (lf 3162411)) (node (lf 1053944579064422562) (lf 7315529805) (lf 62129453998121) (lf 131953610063926)))) (node (node (node (node (lf 40134926082057) (lf 128655746220096) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 6375989323) (lf 59930565173323)) (node (lf 100066162565266) (lf 66524816023607) (lf 121510599237829) (lf 132507192058031)) (node (lf 6375596055) (lf 69823216672815) (lf 68725718556749) (lf 17114710238)) (node (lf 127005338443943) (lf 44535120453701) (lf 8302034753247350751392) (lf 3342673))) (node (node (node (lf 647215) (lf 128657088397396) (lf 647215) (lf 647215)) (lf 35737416622121) (lf 1712209) (lf 1062978719843958954)) (node (lf 972865490711117960) (lf 279256166205636634) (lf 123709622493385) (lf 1974385)) (node (lf 10625612834976808796184) (lf 1597507) (lf 139103322218653) (lf 3244301)) (node (lf 92919941079177) (lf 8560262138234951729288) (lf 1053968771877191842) (lf 109961363914776))) (node (node (node (lf 10403111059) (lf 139653010145376) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 123709085556937) (lf 139104396091597)) (node (lf 837756402579759250) (lf 11658630518499585654812) (lf 423388948615282714) (lf 8892402629997261095088)) (node (lf 1335331) (lf 15235375299) (lf 69825498701855) (lf 3162395)) (node (lf 102816082665643) (lf 129206509461699) (lf 1044962122311188646) (lf 128654135607336))) (node (node (node (lf 14295474325) (lf 138554572243056) (lf 14295474325) (lf 14295474325)) (lf 1499191) (lf 679955) (lf 69826572574767)) (node (lf 14832345243) (lf 16980091037) (lf 999919527894007962) (lf 2072701)) (node (lf 11611218085) (lf 56629748359235) (lf 1008928926708908190) (lf 3178809)) (node (lf 4094042157) (lf 14027432139) (lf 132506789404841) (lf 109963645616186)))) (node (node (node (node (lf 11275534473) (lf 116561655005256) (lf 11275534473) (lf 11275534473)) (lf 3154468903) (lf 7449862223) (lf 495455339819909162)) (node (lf 252215324504653832) (lf 35737953443865) (lf 990910679573217476) (lf 131407411994831)) (node (lf 14966595743) (lf 35738356260897) (lf 123709890977997) (lf 17114710238)) (node (lf 127005875298467) (lf 468414498119122952) (lf 1013430876934635680) (lf 3309933))) (node (node (node (lf 1695919) (lf 139652204838996) (lf 1695919) (lf 1695919)) (lf 62125695672361) (lf 62127843418185) (lf 62129722712141)) (node (lf 50031738707987) (lf 12617998490) (lf 119311307448473) (lf 508967238281003056)) (node (lf 106113677910169) (lf 6644342851) (lf 9298167940976811278492) (lf 3162383)) (node (lf 128104984289445) (lf 58829979623499) (lf 495453140528414758) (lf 126454038577176))) (node (node (node (lf 46730922074131) (lf 2031736) (lf 46730922074131) (lf 46730922074131)) (lf 1080969475564863656) (lf 1008921229322191048) (lf 1080994218401956012)) (node (lf 1946378261) (lf 139101174472891) (lf 122610379350219) (lf 811091)) (node (lf 11208532131) (lf 46734412161093) (lf 69825364451407) (lf 3211553)) (node (lf 129205167038635) (lf 1053955576194228418) (lf 66528037642343) (lf 105565330604086))) (node (node (lf 30238650343447) (lf 34638307581975) (lf 14295916739) (lf 69826438324303)) (node (lf 12684861589) (lf 35738356244511) (lf 68725987057755) (lf 8389361724)) (node (lf 56628003282983) (lf 6912794691) (lf 1843297) (lf 3350935)) (node (lf 7315365933) (lf 14027432133) (lf 136905372803273) (lf 1523770)))) (node (node (node (node (lf 630813) (lf 128656283091016) (lf 630813) (lf 630813)) (lf 11879702699) (lf 16040730831) (lf 130307900137643)) (node (lf 119307280507029) (lf 11511056563710617518104) (lf 990910679573102740) (lf 140203773452495)) (node (lf 999887088878043286) (lf 292766964886405152) (lf 139103053766869) (lf 3219847)) (node (lf 1035927981128999074) (lf 128106595147973) (lf 6913024035) (lf 3342703))) (node (node (node (lf 3422724115) (lf 138553095848026) (lf 3422724115) (lf 3422724115)) (lf 11216124835161333678124) (lf 12396716465226540220488) (lf 68727060930637)) (node (lf 120407194837147) (lf 1548349) (lf 136904298930329) (lf 132507192074449)) (node (lf 123705863938201) (lf 13356277955) (lf 6510338139) (lf 3293455)) (node (lf 1044931881915957384) (lf 12175328513094859710530) (lf 131407277777123) (lf 139648178307096))) (node (node (node (lf 10268876947) (lf 131956831289446) (lf 10268876947) (lf 10268876947)) (lf 3959840803) (lf 1080987069898653896) (lf 62129856929895)) (node (lf 4093911069) (lf 139100906021037) (lf 121510733373595) (lf 1859795)) (node (lf 15235080355) (lf 117111747289283) (lf 123710025195727) (lf 3227941)) (node (lf 129205167022243) (lf 6241755211) (lf 66527500754985) (lf 123157516910646))) (node (node (lf 3691241495) (lf 279253966913847318) (lf 981901281160872082) (lf 110620845065368920025317422)) (node (lf 1302559) (lf 69823350956087) (lf 51133398294557) (lf 16980345020)) (node (lf 56628540203047) (lf 127007083520195) (lf 53332488618016) (lf 3342661)) (node (lf 15906218155) (lf 15906480325) (lf 1117024664621465800) (lf 138550948364346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215243bc0eb0055 0x21e642b88510bae 0x21ee3eb82990f81 0x9a243ec06d0935) (w 0x2206005887f82d6 0x1ce2441c7390061 0xc018871d0f4a 0x221e0be817f110b)) (q (w 0x1c22444c3cd06a1 0xb4415b488b8612 0xf442b484e6911b 0x1934325802a911f) (w 0x1cdc3d1878a9123 0x1c643d1872a9127 0x2a44ac0030046 0xa44bc5ab0b5a))) (q (q (w 0x197c2db47198e32 0x1c7e38f872c9133 0x1ce639c889b8046 0x4c439687a50ead) (w 0x1a6c01c472d8046 0xf2c01547578d3a 0x82c1fa802a913b 0xaa44fc62b0c62)) (q (w 0x2242450c2e105be 0x148c01548a385c2 0x11f423d800a914b 0x22a62d286e0914f) (w 0x22ae2b585690071 0x1cdc38d877906b1 0x5e413c48ad8062 0x22c603d827a915f)))) (q (q (q (w 0x1212459c0cd09d1 0x1f444348b580aa 0x73c15c48b780fe 0x22ee1fa86fa9173) (w 0x22f61fa81ff0055 0x18c245fc1df0015 0x1a3401c48c18d06 0x23160ef86309187)) (q (w 0xaa45dc3f31175 0x12fc37448c785c6 0xfcc200862e9193 0x1bf2465c0fb0a6e) (w 0xde425348cd85ce 0x16d2467c46b0aa2 0x23461bc84a7082e 0x16d23b1c7a10ec5))) (q (q (w 0x13dc37b437386e6 0x2356174802a91a7 0x235e23a851509d1 0x1c2a46cc2510659) (w 0x1a2c38848db8a86 0x237e2f986e691bb 0x13ba470c35f092d 0xb1437b48e387a2)) (q (w 0x239e16e82b691cb 0x1c1a474c2510655 0x105438348eb8cda 0x1e943a848ed894e) (w 0x1c2c20b87088ea3 0x1d3e3d1874e91df 0x16f2478c361092d 0x17dc37245bd8ce2))))) (q (q (q (q (w 0x23d6333870891e7 0x1c1a47bc6510055 0x15342be840b8816 0x23ee34f870e91f3) (w 0x172a47ec5490e15 0x193c47b48ff8322 0x240633d870691ef 0x13ba481c2e70dfd)) (q (w 0x14fc2674905819a 0x10ec2be490788d6 0xc439287409213 0x1d0616882648e4b) (w 0x102a485c64f0055 0xdd42da440b8812 0xbbc176890a921b 0x243e22284029217))) (q (q (w 0xc4c39e879b0ee9 0xbfc38543138062 0x1c3a488c5490eeb 0x5cc14249138d0a) (w 0x245e2d285c8922b 0x23f248cc2ff0e11 0x14fc2bd491b8612 0x247e0b985d2923b)) (q (w 0x230a490c2510649 0xe042e448c38d1e 0x249617382669247 0x2b2493c4bd0b29) (w 0x149445249298286 0x24ae007809a914b 0x1bec37e82e91149 0x24b617586fe85d3)))) (q (q (q (w 0x194432788a50056 0x179c3e5492f85d2 0xd9a498c8551036 0x6542e5493387fa) (w 0xbac46a49358d1e 0x24de0c881be91ab 0x1bfc37e853311ed 0x24ee23a84e89273)) (q (w 0xd9a49ec15704d1 0x1e1249fc34107e2 0xedc44a47858f46 0x1e543ce49418776) (w 0x19fe018867f0e7e 0x1c623cec375094d 0x1cac01147198e36 0x246633889188e37))) (q (q (w 0x12aa4a1c43b0d69 0x1ce4018494580f6 0x1c763d2871c8e73 0x1b723b0c0030ec2) (w 0x17ac373494784b2 0x1ec179827a9293 0x253633885b69297 0x12124a7c43b0d79)) (q (w 0x1c1a4a8c4630a0e 0x19c42da49538a92 0x255e1eb84ee92ab 0x1bfa4acc12d1211) (w 0x65c2e7495b8a32 0x257e0cb85d292bb 0x1caa4b0c65d0e0d 0x1cae01183bd0f0a)))))) (q (q (q (q (q (w 0x1212092c1250af9 0x1974387496388c6 0x259e23e80ce92cb 0x120a4b4c6610e0d) (w 0x8ec35b496b88c6 0x25be03d84a892db 0x6a24b8c12d0af5 0x1bda4b9c1790476)) (q (w 0xd141d64975857e 0x1c2d749778696 0x169431445af800a 0x25ee21d857892f3) (w 0xaf24bec1790b6d 0x16bc37046238c46 0xc5e18b857a92ff 0x16d24c0c06704d5))) (q (q (w 0x2ba4c1c65f0b36 0x199c383498580da 0x2626235896e930f 0x255e00380cd12ad) (w 0x12aa4c5c6350de5 0x1cec018498d86ea 0x9ec45b82788e77 0x264613b85ba931f)) (q (w 0x11fe002800908fd 0x1e724c9c2f90e11 0x1974384499588d6 0x26660c585ca932f) (w 0xaf24cdc68b0e1d 0x19c133499d8c4e 0x268631384ee933f 0x1af24d1c6950e1d)))) (q (q (q (w 0x12404749a58476 0x23da4d3c0ad015e 0xd041eb49a981ee 0x1cde3d187369357) (w 0xf5a4d6c0ed09d9 0xd3627484eb069a 0x26be12386930da5 0x1b724d8c6930e21)) (q (w 0x17e437349b388ca 0x9641798278936b 0x1fec162880e936f 0x26ee04382829373) (w 0x9944dec0f700e1 0x101c25349bf84d2 0x151e2a3857d1383 0x270e279854312e1))) (q (q (w 0x2716296852f0055 0x271e29985310055 0x1b3a4e4c22703c5 0x272e1c2841b0852) (w 0x1c2a4aec5a912b9 0x273e18889cd8aba 0x143437b80df0af5 0x274e1ba84ac93a3)) (q (w 0x82c07688bb0055 0x1bfc49d89d589ce 0x195a4ebc4750a3e 0xa224ecc027004a) (w 0xbe43eb49db832e 0x277e445870913bb 0x1e024f0c1910501 0x1444bf47818f46))))) (q (q (q (q (w 0x194c014865480a3 0x1956319862a8ca7 0xaf415a80ed113d 0x278e0398286913f) (w 0x12aa4f2c4550da5 0x11ac41349e78dae 0x27ae08e803893d3 0xcac19280f3028d)) (q (w 0x279e4f385b493db 0x27be08980e9028d 0xad24f8c42b0071 0x224c01849f383be) (w 0x19c43834893887e 0x5f42cf85b693eb 0x27de08b814682fb 0x1bca4fcc1fb0569))) (q (q (w 0x57415a49fb89ee 0x27fe00a80a493fb 0x17f4500c4c10dd9 0x1dee3d2877a9407) (w 0x1df2502c6db12dd 0x1c7c3b6477d8f42 0xa11ec23d0046 0x3d4015471d8e3a)) (q (w 0xc9419382050802 0x1c7e16b86fd0dfe 0x281e36683fb0da5 0x1bd2504c4f7104d) (w 0x31c0054a0b8c6a 0x283623584a6818f 0x1e543994a0f8aa6 0xd1c1c247338046)))) (q (q (q (w 0x284e2a7870a9423 0x86c13c4a158622 0xdd44f34a17843a 0x28660ff81e293cf) (w 0xad239bc7370061 0x19240154a1b83ae 0x75c0154a1d8c8e 0x28863438038943f)) (q (w 0x114c2c94a238d12 0x289e0748326944b 0x2ba514c61f09d9 0xf442164a2b802a) (w 0x28be00a83b0945b 0xf442d286970c51 0x16340a184c49463 0x55c0d04a338b26))) (q (q (w 0x28de1e8862e946b 0x78a51cc0150159 0x26aa51dc16b02de 0x169446049ab87e2) (w 0x24d62d489349183 0x255a2dec59b0b79 0x16b4462495788fa 0x1c863908002918b)) (q (w 0x8a001c7230005 0x1cbc01147238e62 0x8e39a80228e5f 0xc2398c73d0061) (w 0x1e8c3a540318e7e 0x1cf63d187668e6b 0x1e1a39fc7a50eb9 0x1e843a2474b8f4a))))))) (q (q (q (q (q (q (w 0x1d363d0874c8e8b 0x1c823aec7a10ebd 0x1e6c39147218f42 0x1cc63cd87308e47) (w 0xc23adc7950eb5 0x1ddc3a440318f2a 0xe3bb80028e93 0x22ba011c7770045)) (q (w 0x1d7e12c82f30516 0x1d9e0968297063d 0x1dde31481ff0c61 0xc623c3c3d306a1) (w 0x1baa3cac2f30516 0x1e8625a879b8be2 0x9a4133820702e1 0xaa3d2c0670f47))) (q (q (w 0x28f626b85210eee 0x28fe31487770cb5 0x16e4251c4a304f9 0x143d24a418dba) (w 0x290e0fc862a8f4b 0x1b8251ec51d1479 0x13dc41d4a4588f2 0x18d44294a479086)) (q (w 0xa5c14587a89493 0x1f0414687a69497 0x56c1324a4b9496 0x179442b4a4d8dc2) (w 0x29462d385c8949f 0xeaa529c35d0755 0x4740454a5586c2 0x11dc2d586e094af)))) (q (q (q (w 0x15c401a856c94b3 0x15c62d686e08adb 0x10ac35580330ae5 0x2976184870a94b7) (w 0x1f52524ca4910a9 0x2a52fc7ed0eea 0x33a530c5a90b4e 0x197c3094a638236)) (q (w 0x1f9c4b487e494cb 0x29744ee4a6794ba 0xc243eb49dd8e16 0x277452f4a6985f2) (w 0x25362cd894c93bb 0xd4252fc4270715 0x1722535c4270846 0x28743144a6d8bda))) (q (q (w 0x77c50e862a94df 0x29ce0ca85d294e3 0x29d6113822902c5 0x29de14e800f0355) (w 0x29e614a82930f4d 0x29e43e0829d0f51 0x29ee03d84ac94f3 0x29f603782e504cd)) (q (w 0x29fe21c84330e71 0xec2540c1df113d 0x18b2541c41d084e 0x96413c4a8583a2) (w 0x213c29f8840950f 0x15242a988389513 0xbe44054a899512 0x2a3623584a89517))))) (q (q (q (q (w 0x2a3e441874b077d 0x4ba548c7511105 0x14fc4214a938eaa 0x14fc4134a959076) (w 0x1c8c3ac4a979052 0x1cea54dc12f1533 0xbac448474d8e9a 0x2e2175c6fb0dfe)) (q (w 0x356080804101aa 0x1dfa548ca910171 0x20ea001c3590006 0x13043744a9d8a7e) (w 0x224446a86fc953f 0xbae17585330a62 0x2252550c4b90dd1 0x1cc1414aa3816e))) (q (q (w 0xc341858738954b 0x2aa611886ba954f 0xe12555c96f0fcd 0xc2413d4aad8852) (w 0x2ac607d8534955f 0xd6402d87490efd 0x2ace0bc894c8e93 0x61255ac7810ef1)) (q (w 0x5460d581a902a2 0x15e20c2c23b0631 0x10d627a81ab886a 0x168455bc4710db9) (w 0x2aee2f4881a9573 0x1bf437f85331121 0x2af617c870a8a67 0x1aea239c4730e41)))) (q (q (q (w 0x1a0c2e44abf845a 0x2b0e2cf88849583 0xd8c01583411359 0x126424e84b507fe) (w 0x26b610584750a3e 0x22ec276804b14c5 0x275c4d680f70056 0x1bfc37d820b08ea)) (q (w 0x108c4d549ad8a3e 0x2b1644886fc93af 0x1bfc37d89d509d1 0x2b1e007839a93ab) (w 0x2b2630a83e10c35 0xca2565c00f0351 0x1ec3d34acd822e 0x2b4623184a8959f))) (q (q (w 0x2b4e2d681d50c55 0x24b256ac4c10f35 0x1984408492d8a4a 0x19844294ad7901e) (w 0x199c4064ad990aa 0x2b76205857895b7 0x69256fc3370db9 0x1faa570c2150436)) (q (w 0xba2571c81505e6 0x782496c92d1122 0x11a438e4ae582ba 0x1984423446788ce) (w 0x15245684ae79092 0x2bae02c809a95d3 0x240256ec54d15b9 0x10542534aed8ab6)))))) (q (q (q (q (q (w 0x23b62ad88ec95df 0x1c6a308c6110399 0x40c2bd4af18e9e 0x11bc02084a895e7) (w 0x1ccc3cb864295eb 0x142c54d857c8f2f 0x2bde2a68add0816 0x220a57cc24f0da9)) (q (w 0x12a257bc89b15ee 0x202237c03b08de 0x11625684a7008a 0x1e420d5c50b0355) (w 0x2623c8c5130e46 0x2ea04cc10d0206 0x1d5205dc1070082 0x2ba083c12f0e6e))) (q (q (w 0x3745494afb81ea 0x141c5044a938e6e 0x2bf6096831a9413 0xfbc22b4aff858a) (w 0xb1c1f387389603 0x1bdc379857915ba 0x2c0e385830b061a 0x2bfa582c0c90015)) (q (w 0x9645574aff85f2 0x102c20a8398955f 0x2aa63378aa8960f 0xb1c37a81ed0559) (w 0x2c26213803883db 0x2a1a585c1c30c55 0x245c4294b0d82f2 0x64c140491790a2)))) (q (q (q (w 0x2c460cc85d2961f 0x2c1e2f4800f160d 0x2c4e2be83e50af5 0x2c562bd8add020d) (w 0x135258bc11b09d9 0x2cc2674b19877e 0x2c7634c80389637 0x2c862e98b1f8d2e)) (q (w 0x2c8e21b86370d69 0x2a62592c3091161 0x15e4080812f0872 0x13e458d4a998af6) (w 0x73639e81cc9637 0x139a593c47d0dc1 0x11e40054b17962e 0x2cae20d845a9653))) (q (q (w 0x129a19dc33b06f5 0x11b42534b2d88c6 0x11d428f8498965f 0x2cce10981a89663) (w 0x120a1b6c36d165d 0xfc41b14b3588ca 0x5d42db43418682 0x86c0d441758b3e)) (q (w 0x190437a4b37842a 0x1c6a59dc2c71673 0x1af259ec9d10356 0x1bda59fc641046e) (w 0x2d0e2868b418592 0x2d16285863f0de5 0x2d1e59d8b430e36 0x129a32ac6550d79))))) (q (q (q (q (w 0x1e3a5a4c5b50dae 0x2d3621e8b4b8046 0x4a5a7c59b0db9 0x19843844b518e4e) (w 0x2d5629486fe96a7 0xc9a1cac3570729 0x19bc3844b578286 0x10f25adc30b16b3)) (q (w 0x12c43744b5d8f16 0x25a4333885c96bf 0x10841c24b618e0e 0x145424c4b63868e) (w 0x50c2c84b6588ea 0x2da6119831896cf 0x2dae2808503154d 0x1836156860d0e11))) (q (q (w 0x1b425b6c37b0955 0x11942674b6f849e 0x202c5ab87b496e3 0x2dd6229859696e7) (w 0x5425bbc5531075 0x155c3834151847e 0xac5848a5496f3 0x2dee34185ca9613)) (q (w 0x22625bec5571201 0x29f446348998b36 0x9ec10c827c96ff 0x2e0e08888829703) (w 0x2e1e44d8b858826 0x512560c5a51581 0xbf439b4b89822e 0xc7a5c5c27b1702)))) (q (q (q (w 0x72a5c6c2cd0252 0x163a0e5c21702a6 0x7f415e42178226 0x3bc15d4b8f856e) (w 0x2e4e22a85969723 0xec25cac33f0715 0xbbc0154b9788aa 0xde44424b9985da)) (q (w 0xdd44a24b9b86ee 0x9c0128658973b 0x2e860368266973f 0x167413e807d0e41) (w 0x45c0a44ba382f2 0x5342c18712974b 0x2e9e21184ec829b 0x2ea627981210af5))) (q (q (w 0x172c2e985f10709 0xebc59583b29757 0x2eb6231879c9657 0x2bc05581150291) (w 0x2ec61ba8982975f 0x1ada3cac23b0f29 0x8ec0d24bb38cce 0x2ede08d82b8976b)) (q (w 0x1c225dcc1dd0c55 0xa1a5ddc30f142e 0x14fc4bd4bbd831a 0x2f062b08712977f) (w 0x1c1a475c55b11d5 0x258a5e1c66d0a9a 0x258a5e2c0e701c6 0x2f1418d80e101ba)))))))) (q (q (q (q (q (q (q (w 0xf8c1f2896a81bb 0x19b42ad870c978f 0x2f2e23284849793 0x9525e6c30d1425) (w 0xb4415a4bcf8446 0x2f4e2b3871297a3 0xb3e3918773059d 0x2bca3b9c07f0951)) (q (w 0x143c3794af38a96 0x133c05882b697ab 0x12725ecc54317af 0xf405c4bdb88ea) (w 0x9ec087870a97bb 0x19dc39b410f8622 0x2f8627886f697bf 0x129a5f1c115011d))) (q (q (w 0xaf25f2c55b06e2 0x8943154be783ba 0x2fae20985b497d3 0x1aea3b0c7610305) (w 0x12125f6c23b0876 0x1bda5f7c46509fa 0xb741354bf189fa 0x97423486dc97e7)) (q (w 0x864108831888d3 0x40c082870a97eb 0x1a6c2b48716820b 0x139c215862897ef) (w 0x2fee23186dc97f3 0x2ff6235853f0951 0x1ce25ffc5530e15 0x1c9c0084c018606)))) (q (q (q (w 0x1c9e22686ca8023 0x2452601c5530951 0x8b43674c0580e6 0x1c22604c42f180f) (w 0x11ac6014c0b8ce2 0x2fa61148be89807 0x672606c2210655 0x140c37b4be997d2)) (q (w 0x14fc2534c0f859a 0x304e1ba8c1188d6 0x25a260ac5ef11fd 0x4640454c178aa6) (w 0x306e34a87109833 0x2ee62d286991771 0x1e6a60ec4bb11e5 0x12ec372479b8976))) (q (q (w 0x308603d8094983f 0x308e0bb8ae10b6d 0x309625584130951 0x309e22a85ed0759) (w 0x1732614c44f0805 0x15e22e6c5a50d06 0xc0c3864c2b8a92 0x16942e9470d8aba)) (q (w 0x2e0e2048b82985b 0x33a617c1fb03c1 0xa6c57e4c3181da 0x30ce2a9870695fb) (w 0x2e4261ac3ff06c5 0xcc45974b9181f6 0x30de11c8738965f 0x30e6134804d137d))))) (q (q (q (q (w 0x9ec0bc807b0f6d 0x14146154c3b84f2 0x2e9c49d44398872 0x197448f4ba788ea) (w 0x247e184888b04f2 0x1c8261ec3eb0f2d 0x2a234c46904b6 0x8544414c3f86fe)) (q (w 0x310638488ef020a 0x1c42621c2510da9 0x37c39c4c458d42 0x6ac2bc857b0862) (w 0x311e12783248863 0x311c19381330055 0x1154257858c8267 0x224417786fe9893))) (q (q (w 0x1bec17088f69897 0x36c5484c4d8dfe 0x2a4626a84cd0212 0x271447b82df0df9) (w 0x11ca627cc4d0a5e 0x3ec015447188e2 0x5c1d644738802 0x18fc164871a98a3)) (q (w 0x2d62629c6f30dee 0x1c943cf4c558426 0x315e105802a8f3f 0x316616c82db0055) (w 0x3dc62b4c5b84ca 0x18ba62bc26904ca 0x1c0384c5d83be 0x128e36d84a298bf)))) (q (q (q (w 0x1b32630c2dd0569 0xb143ea4c6384a2 0x319e0d6832298cb 0xadc0ae80e902e2) (w 0x941368281056a 0x31a4075888c98d3 0xc43b2818098d3 0xec45ca83b28303)) (q (w 0x31b6036849898d7 0x30d2637c9fd0335 0x3342764c71868a 0x31d6283898a98e7) (w 0x1bca5a5cb4b087d 0x33415d4c778a0e 0x31ee091831a98f3 0x1ac438082bf0631))) (q (q (w 0x7c418c46b18c66 0xd2e1a5838a98fb 0x31fe1348049137d 0x22c2640c3d309cd) (w 0x105c35a4c8385fe 0xb2c18c44098812 0x321e038826a990b 0x1c22644c2c50de9)) (q (w 0x11f44594c8b8cfa 0x2bbe20b8aee9167 0x1c2259cc2cb1671 0x323e3378c8d861e) (w 0xaf2648c47b0dc1 0x18cc3144c9382ba 0x13343798c95876a 0x190411c86b6992f)))))) (q (q (q (q (q (w 0x30de1198c369933 0x143c1abc3570905 0x1bd40f8831e9937 0x144437b4c9d8596) (w 0x4342544c9f859a 0x226a651c70b1943 0x1e72652c5030a02 0x32a62358ca78aa6)) (q (w 0xc6a4c2c4b31309 0x191437d4cab81c2 0x32be2a18774995b 0x15fa658c15702e1) (w 0xc7a659c3ed07ce 0x1a0265ac1f103ee 0x55c4df46818f3e 0x1a14388479f800a))) (q (q (w 0x12dc0368a2a8d0b 0x32e60c48280996f 0x18aa65dc06d04d5 0x12dc24c4cbd83be) (w 0x330616e8700997f 0x692661c15902e1 0x9a2662c1f303de 0x15344804cc780da)) (q (w 0x332e16287949993 0x25a263fcc7f0505 0x13dc2bc4ccd8a92 0x2392668c543199f) (w 0x1541334cd389ee 0x2a1a66bc2bf19ab 0xb5c37f4cd98612 0x30660278c1899b7)))) (q (q (q (w 0x30ba491c9230071 0x8945724c2f82b2 0x337634a8c2c95cb 0x29ca62ec5ad18b9) (w 0x17645d84a738b52 0x25562cd89549763 0x11a253bc5e914ed 0xdc35244698db2)) (q (w 0xa3464146a38d46 0x247e12c891e8d4b 0x6fa641c2290071 0x540e04cdf802a) (w 0xec41fb836699c3 0x33961c58ce3875e 0x1c3a673c69d0e21 0x6341404ce98d36))) (q (q (w 0x3bc1fe853a99d7 0x33b649f84ef09ce 0x33be20c83ef08b5 0x20e2678c3f90a75) (w 0x2826504882909fa 0x33a679c69d0071 0x9429d4cf5809e 0x139c07780ce99ef)) (q (w 0xfcc1eb4cf989de 0x874208867e99f7 0x33f63858707099a 0x172a67fc55f0071) (w 0x62c0de4d018332 0x34160fc82529a07 0x2c02683c0830015 0x65401c4b018832))))) (q (q (q (q (w 0x342e2fd86d49a13 0x134c266810b17b9 0x2fd40a981cc8217 0xfb406d86350e36) (w 0x2cec54382af055a 0xb1412c88e51912 0x54e0a1859481b7 0x337a0e6c2591365)) (q (w 0x31415d49b38bf6 0x2fd6071889a97bb 0x51266fc4fd0de5 0x46467a4d0d81e2) (w 0x343e350871699eb 0xac28d80bf09d1 0xf3c0f14d118796 0x17842dc4d138012))) (q (q (w 0x312c37d4d1582f2 0x14945cc8ac49897 0x312c41d8d178a46 0x18a411381e09a33) (w 0x25c43da4d1b8c5e 0x347e28e84ec9a3b 0x1414280490f45 0x149c295802a9a43)) (q (w 0x127425783629a47 0x89c38b4d258932 0x22443154d27856a 0x34ae03482669a53) (w 0x82c696c20904d9 0x81c07d82f09a5f 0x2e841348b7f1a63 0x36e14780da9a67)))) (q (q (q (w 0x34d668a86d904f9 0x34de43882ff1021 0x1c4469ccc830511 0x34f629e87129a77) (w 0x34ca69fc56b0071 0x11e44404d3380da 0x14740154d4188ee 0xe042e84d438a42)) (q (w 0xaa6a2c5ed0d1a 0xad415b81d7018a 0x35260fb82ce9a8f 0x352e3e585df10a1) (w 0x288265fc061197d 0x225c314862f044e 0x28863448038912f 0x1c44389822713e1))) (q (q (w 0x31f60fb8c7c93e3 0x353638488ef0cfd 0x1ce26a7c2df138d 0xb4c0154d51876e) (w 0x1bc13542d585aa 0x5b4176826a9aa7 0x76e0ed80389aab 0xe206dc2f301b5)) (q (w 0x1a4401c4d5797a6 0x220c6528c529ab3 0x1c2c47785590e6e 0x314a652cb5b1676) (w 0xc3459d8b6b0e6e 0x356e3368b7896d7 0x2dae5ad8ca516d6 0x140c63e889b1881))))))) (q (q (q (q (q (q (w 0x322418d83190a02 0x310616282f911ca 0x2ab62e58aad0b9d 0x329637f890b0df5) (w 0x1b9a6aec16b04c9 0x7f40f24d5f8be2 0x35862988b9883cb 0x23ca6b1c6fd0df6)) (q (w 0x242c6b148f3896a 0x624005490b9272 0x2e242c64d658502 0xa543eb4b898b2e) (w 0xa3c3d44d678536 0x286a6b3cd670f5a 0x13043014d6985be 0x2a6b5c6e70dd2))) (q (q (w 0x1ddc5724d6d88fa 0x22726b7c6df0c62 0x11d449d84e7018a 0x231e17288c6913b) (w 0x23f26b8c4fd09a5 0x152428386f7062e 0x35ce0c88284862f 0x1be4133806911ed)) (q (w 0x35666ac87108df3 0xe526bac4630955 0x19e45ef4395978e 0x18a40b081e097bf) (w 0x91c3674d778c5a 0x34462b18d109af3 0xa026bdc17104d9 0x348c24c4d7d8332)))) (q (q (q (w 0x6644914d7f8966 0x3c0d349238b96 0x3c04b41a7853a 0x940b84097853a) (w 0xefa6c0c9bf00e2 0xb940a3432f865e 0x36161e98d1a9b07 0x94a6c3c2bf11a5)) (q (w 0x362636986cb040a 0xca2575c12915d5 0x4b44274d8b93ee 0x363e12281b89b1b) (w 0x364624e809f092d 0x21226c9c74f0171 0x1f2a6cac7c90bca 0x24fc1d64abb9576))) (q (q (w 0x61614c81849b2f 0x1ac2551c0b31545 0x5bc1364d9989e2 0x249e22a89269b37) (w 0x34aa681c16b1a05 0xd426cec02b118e 0x367e1ad83ad07de 0x11d45d389ab09d9)) (q (w 0xbb432886fc974f 0x9442f781be8ca3 0x368e122832a9b43 0x36961fb83fd0b2d) (w 0x369e0bb86750b6d 0x23a640c47b1901 0xaf26d4c119009e 0x31645ee4dab8232))))) (q (q (q (q (w 0x36b63238a1d17bb 0x35226d7c1f70e71 0x14546244db187ce 0x36d6170802a9b67) (w 0xd941fb839f0859 0x36de273847506ce 0x1c026dcc4750dc1 0x141c4214dbb9142)) (q (w 0x36f44c588529b7b 0x36fe42c88551056 0x120a6e0c70b10b5 0x216441584631b7a) (w 0x37162a488429b87 0x16a43704dc790b6 0x372e28384829b93 0x219c4198c751095))) (q (q (w 0x166c428483390da 0xe94374484b90a6 0x2082436c36510cf 0x21226e6c85f06ea) (w 0x21126e7c8710a92 0x15244264dd18a92 0x2d8442d4dd390ea 0x94c3684b6190aa)) (q (w 0x15a43488db69bab 0x1974384885a9b6f 0x20dc6e5884e9baf 0x19c44284dcb90ea) (w 0x376e3848dd990a6 0x14f46e04ddd90b6 0x206c1ba89549bbf 0x20aa6f0c85310a2)))) (q (q (q (w 0x118c3f84dbd9b7a 0x379646382649bc7 0x379e417894d1059 0x37a6417859b1059) (w 0x16da6f5c4631061 0xe9424c4ded8b36 0x37c607580ce9bdf 0x3794037816d0055)) (q (w 0x37d664488149be7 0x202c42a82c51415 0x282e3fb885310b2 0x1c246e786671ba1) (w 0x7640b14df78e16 0x37ee52488589bf3 0x202a6fec1410055 0x5b41064dff8476))) (q (q (w 0xe7c19f83649c03 0x9c01482f09c07 0xe8c1fb836885e3 0x381e52486f49c0b) (w 0x37c2419c83310e5 0x5e444c48738096 0x3826066800a9be3 0x115a705c8a709da)) (q (w 0x2142706c3a307ee 0x215440d88531762 0x383670686d09c1f 0xe12708cde110b5) (w 0xafc7034e13867e 0x1b4270bc2671c2b 0x21cc5b245818b02 0xe7c7094e19974e)))))) (q (q (q (q (q (w 0x386e033800a9c27 0x1240054e1d8932 0x20345d888109c3f 0x25bc3d54e219006) (w 0x18d44384de39bc6 0x2eb44314e2390d6 0x231c1354e25904a 0x1f7c6f887c89c4f)) (q (w 0x37c64248845108e 0x38a63fc86670ff9 0x31ca5bfcb7f04c9 0xa543da4c7388fa) (w 0x21cc6f74e2b8fc2 0x11d427384e90682 0x38be1e880389c5b 0x2a718c47d09ce))) (q (q (w 0x38d66408e339166 0x216271bcc5904d5 0x25ac4154e398de6 0x38e66fd8e389c77) (w 0x38f6100820304d5 0x265e4cb8e3f8da2 0x2a720c0530015 0x231c1334e4382da)) (q (w 0x391e472880a9c8b 0x15c40054e498fee 0x2916522800a9c97 0x28da726c7a50015) (w 0x28de0ea80390b5a 0x9aa727c07b0f55 0xaa728c0f901f6 0xa4c4574e538a36)))) (q (q (q (w 0x38be717862c9cab 0x28b62b4869b1459 0xd8a72bcc0b1ba1 0x75c3174e598bf6) (w 0x39760b7820c9cb7 0x2a72fc5f706c5 0x157c2164905920a 0x398e1a28c909cc3)) (q (w 0x399642f867110c9 0x3994333866110b9 0x1f84179880a9ccb 0x26c44554e678fee) (w 0x26aa735c7131cd3 0x39b62738e2d006a 0x1b42737c5151265 0x39ce3498e718492))) (q (q (w 0x203a73ac51f1265 0x204a73bc7fb05f2 0x265c72487ff05f2 0x139a4cbc4951a86) (w 0x39e61a0836307fa 0x216c73684f1132d 0x39e467683a31cd6 0x2a2e54587f6932f)) (q (w 0x39ee2738e6d127d 0x16324cbc9971cde 0x99a73ec3a50746 0xd844638e6d092a) (w 0x2aa73fce7919da 0x2f8e05787a517c6 0x39e473f8e6f1cf9 0xc243fb4997932e))))) (q (q (q (q (w 0x216c6e08e7f8fc2 0x3a066ec87069b83 0x154741c463090d 0x3a026f3cde7127a) (w 0x347c53187a50bde 0xd8c1b2885b004e 0xa1a742c53d0682 0x142b98037033a)) (q (w 0x9c5318cf50236 0x24cc1b3893f09da 0x1bc5318ba69d0f 0xa1c0ab8269092a) (w 0x3a263d2800b14ae 0xd847448d3318d9 0x17b42fd8dc11d0e 0x14f47358e85074a))) (q (q (w 0x6641444d33932e 0x13b467a80391d0b 0x33d45de80389d0f 0x158c743860509da) (w 0x39c25dec55f1356 0x2ef46e04e878d1e 0x39bc29e8363004e 0x2ef673589971a66)) (q (w 0x9b2744c2490071 0x34e43684e8b85e2 0x140b88e8b0492 0x298c67a88730072) (w 0xd9c2768029004e 0x39bc2b1855f1356 0x370473785631c32 0x2ef41d283a30bf6)))) (q (q (q (w 0x39ac4cb853d1a66 0x1e942f78050932f 0xd94276802714c6 0x39d473d834106c6) (w 0x46c4394bbd932e 0x2cc65d38b311a67 0x9c53185ed12fd 0x2cc41b3893f09da)) (q (w 0x39d473d8bbd074a 0xc243ed4997932e 0xa040b98de69663 0x64c01c4bbd8016) (w 0x216a0c9c2810016 0x39fc6ee4bbd977a 0x23f25decbbd10b6 0x2ef269cc8471cee))) (q (q (w 0x11d423e83650bda 0xd4c2ea8e6b132e 0x2ef60e88038932f 0x1264032c0650015) (w 0x9aa6eec02706ce 0x13b40b88de790e6 0xd9c49f802905e2 0x39ee34289969c33)) (q (w 0x12c73fcad30015 0xa2243bc4e910ee 0x33d4511862d15ca 0xa427384ed0236) (w 0x33d61b3893f004e 0xd04302868312f1 0x139c69984ec9d17 0x3a3e73f802a9d1b))))))))) (q (q (q (q (q (q (q (q (w 0xaa748c06f00ce 0x18ac0ed8bbd00ca 0xd845108e9080cb 0x33d424c8e8d07a2) (w 0x28864cb8e8b074a 0x20225dec99310b5 0x1fda749c81512a6 0x39f474ace93177a)) (q (w 0x3a5c2b18e949d2f 0x12645108e910cba 0x3a2c1d28cf506c2 0x3862510ce7b132e) (w 0x33d649f86290b5a 0x67c01582430455 0x16b43138ddd0072 0x126474683d100ca))) (q (q (w 0x28841d28cf506c2 0x288c4cb8e8b0bda 0xa46ea4065932e 0x12620cfc03306ce) (w 0x67c1b086279d22 0x265c74583a3074a 0x1884370419f80ca 0x1940cf8b171443)) (q (w 0x3247474065932e 0x1604706419f817e 0x78424c8037048e 0x298c0028a230c5a) (w 0x39e42768e8d162e 0x9c01483f106ca 0x265c0328e590bf6 0x7e41218e2e80cb)))) (q (q (q (w 0x18ba121ca230da2 0x14a2c0c5ad03aa 0x2c06484ef023a 0x90c71f8a210b02) (w 0x12546a183630746 0x265c03283fd1266 0x16b473881e080cb 0x24fc01486290c5a)) (q (w 0x76c315424386ce 0x2dbc6fe45818b5a 0x3a341e885731726 0x90c1b08e2d0932) (w 0xe8c1d280651cf6 0x265c51189971d16 0x13c1418dc08487 0x39e4276853d14c6))) (q (q (w 0x39642fd802707e2 0x24fa121ce7b0486 0xd041d283cb0c4e 0x189e4cb8243162e) (w 0x231c0158e010015 0x2e4a510c06f00ce 0x288424c4cf58276 0xe9431386c10c4a)) (q (w 0x2c5c1e5893f0682 0x90e03289970486 0x231c4998c471a85 0x196032824307fa) (w 0x26fa121c2f104c9 0x76c121832b026e 0x346c360868702b2 0x24fc01486290c5e))))) (q (q (q (q (w 0x1b7c23a847d06ce 0x1f52032c99700ca 0x32b2121c7ed05fe 0x1964cb80651cea) (w 0x33fa312c4f11c71 0x5c413446278ac6 0x13b47468a63000a 0x24fc013802909ce)) (q (w 0x9aa4cbc93306ce 0x10944d549bf83fa 0x2e9c69984989443 0x265c3128c479cda) (w 0x265e0328607074a 0x298a67fce650e0d 0x17d427384ed00a2 0xd9c1b2893f004e))) (q (q (w 0x375670b88589b83 0x37526eec16f04c9 0x18946e08c470926 0x370a4cbc065132e) (w 0x13ac06781130b1e 0x37064b0885a988f 0x157c01c88a714e6 0x14f46e185610ac6)) (q (w 0x11f423a8601188e 0x163c08980ce988f 0x15845b04dd589d6 0x17d46df8dd50a7a) (w 0x380c01383a5188e 0xd9c1b28e05127e 0x265c23a847d1266 0x346a4cbc06506a6)))) (q (q (q (w 0xa43178b1703b6 0x28c44998367127e 0x22a43004c478b4a 0xe26fec99700ca) (w 0x18a468f86990236 0x311c1a083631cf2 0x311e2fa8a310b4a 0x1f8442a80db1015)) (q (w 0x5bc13440db8fee 0x21dc01986aa9c03 0x139c1e884991c5a 0x5a60b4816290ef) (w 0x383624a8e011a85 0x33b41b083a510ee 0x37f462387130bfe 0x18b243bc065132e))) (q (q (w 0x24fc01c869d13e2 0x1a7473f49f18ad6 0x19c037802b0072 0x2a676ce0d0932) (w 0xd846764e0d8b02 0x28b443b856b13e2 0x17fc1d2839f0746 0x1944cb8dfd188e)) (q (w 0x27c634e8a84873f 0x2a16316803703c1 0x298c0028a5b0ae6 0x9c01484ed162e) (w 0x33b64998367127e 0x1f8a70bc70710b5 0x1ff270cc7f914ba 0x386433387e714ba)))))) (q (q (q (q (q (w 0x3a32717ce1710b6 0x7840fe826b092a 0x18a431685ad185e 0x296c2b9803707a2) (w 0x311c43b839f19da 0x7f603289971bfa 0x38ba676cabd0fed 0xe7c0fe811d0506)) (q (w 0x37f462388770a7a 0x38b20fec99700ca 0xe8c49f858f0226 0x39e427384e9074a) (w 0x1f821cfce6f0ac2 0x216c43bc7f71116 0x139c716893e988f 0x174a6fec1fd1cde))) (q (q (w 0x169434c862b044a 0x37f42af8e130072 0x18ba709c99703fa 0x38ba716c629044e) (w 0x180401c853d19d6 0xe7c6fe855f1c26 0x85a1cfc06503fa 0x39e427483a50746)) (q (w 0x7f4737839f0ac6 0x76c21584ea83fb 0x21dc6e54217819e 0x11d423086950502) (w 0x15ac389439f8cba 0xd41cf86ab1b97 0xe7c2b18dd4873f 0x38b468d815d042e)))) (q (q (q (w 0xa41d286290c5e 0xd94702893f004e 0x11d423e893306ce 0xd4c4cb81fd0dbe) (w 0x39d437d406580ca 0x299c3fb406580ca 0x85e12c87e083fb 0x25ba1cfcde30fa9)) (q (w 0x29cc00546ab88c6 0x37fc3e549978072 0x121c072848294cf 0x204417987e694e7) (w 0x29d653a88a69bab 0xaa513c0ed144d 0x7c435a4de3817e 0x25bc3db41f18d76))) (q (q (w 0x37fe52e87e69bfb 0x1fd256dcadb1021 0x38be17c8e138a92 0x8360e882410419) (w 0x164a120c3d117f1 0x1afc2c94bf98226 0x158c49d819f0226 0x264c4a987f4833f)) (q (w 0x2fe42754e399d26 0x118c41b4bf98ac6 0x396608c84ea9c7f 0x3962736c2ff0fd9) (w 0xbe44064e59823a 0x141c3f84e718ff2 0x200273ac7ff0fea 0x13c0054ae395c6))))) (q (q (q (q (w 0x39fe31a86b69cf7 0x1c2c73b86711ce1 0x3a2e2598c6c9ce3 0x2b6e55e8adb0e0d) (w 0x3a3e43785071091 0x386a436c86d00c9 0x56c3d14e918ae2 0x1f82749c2690dc2)) (q (w 0x1d7e3e5880b0ebe 0x298c01c8ce700a1 0x9c68f856b0ad2 0x11d41a083631cf2) (w 0x347e032886d10ce 0x11d437085bf0e21 0x19468f85f106ca 0x347e14888b08b7f))) (q (q (w 0x26ac74ac03510e5 0x3a5e23a8e8d174e 0x3a5a712ce25106d 0x19c23a8e6f1c96) (w 0x19443684b116ca 0x219e43380649cdf 0x3a5e23a8e8d0931 0x14274cc1e10c59)) (q (w 0x298c2b98005150a 0x139c2768b1714b6 0x37145b04a5b88ea 0xff452d4a8590b6) (w 0xd041b180270052 0x39bc43685bf10ce 0x296e12c8d1e90cf 0x14401b86871d31)))) (q (q (q (w 0x2c5c5318573000a 0xa41fe84e709da 0x17dc72f8341004e 0x21b423a85bf10ce) (w 0x22a2dfce6f00ca 0x37243d148679cb2 0x17cc23a8e970926 0x17c41a0836307fa)) (q (w 0x196032886d0b7e 0x16322dfcc5d0015 0x37e401c486d8ac2 0x347e32f896c94c7) (w 0x1f4c40a886b1c46 0x37e643a886310e2 0x20aa711ce2d0071 0x61c01c4e5f9d06))) (q (q (w 0x158c2754e6f94c6 0x1adc69b4e838196 0x216c6ef8e650fc2 0x1d040c984e7045a) (w 0x7640c386df0456 0x1a8c73080391cde 0x2c62e816b1bf6 0x31cc2ea860110da)) (q (w 0x3a0c6608e031c0a 0x25526efc065127e 0x157401f8da71736 0x37640a7870717f6) (w 0x216c00588531cbe 0x212c428882b0f96 0x225c4368c730baa 0x377c1b285fb1c0a))))))) (q (q (q (q (q (q (w 0x19449f8c731d06 0xd4c6608dc306a6 0x2ee401c486d80ca 0xaf427086e0912f) (w 0x2c2d4803903b2 0x31cc7418e7d0abe 0xd944368065127e 0x21b41a98dc290db)) (q (w 0x174a436c0651982 0x5cc2db4dc382ba 0x95c73288510456 0x76415a82d11bf2) (w 0x212c3518e610072 0x2f04741800b18ba 0x20ba115cc731982 0x56413242578a0e))) (q (q (w 0x2c62e8dbe9bbf 0x17dc2fe85f10456 0x3814701802910da 0x33042ea836706ca) (w 0x8ae032893f18e6 0x24cc11583a506c9 0xad40e9800a8457 0xd841b3cc590056)) (q (w 0x91c0dc486d8bfe 0x91e0b58039030e 0x16a40b5818b14c5 0x37e6740885a9267) (w 0x21b41238c5d1b6e 0xd8400c8605162e 0xd9c1f884e70a7a 0x31b424c806f00ce)))) (q (q (q (w 0x2c032822b08ea 0x8ac23a849900ce 0xd9e17f880a848f 0x91c0338dc90015) (w 0x91e11584750932 0x1f82436c8810c09 0xb445d0436786ce 0x2c23a8dc89103)) (q (w 0x124c1a08c7310da 0x1941158247074a 0x202c17f8dda848f 0x1ba4123486d8fc2) (w 0x31cc0ad800a848f 0x124c1a082690dc2 0x11d40328247074a 0x27e471b42478456))) (q (q (w 0x12546a183a598b2 0x194115824707fa 0x8ae0ef82bc80cb 0x1f8a123ce8f1061) (w 0x1f9a249c80d05fe 0x16dc42849f99a6e 0x34de2f8836498e7 0x20943f58b9d0f7d)) (q (w 0x21b442d4db790c6 0x380e0e981629bb7 0x34262d48d0914c5 0x3816213842b0ba5) (w 0xe4737c0cb0579 0x3a5e159862e9d1f 0x388a271c4e31339 0x90623d8b170482))))) (q (q (q (q (w 0x267640787750fc9 0x1f12711cdbd0ded 0x21ee43d828f0526 0x1f82355c6ab0f59) (w 0x3a6e4058e998eea 0x1c2c4ce896913f1 0x3a760e782b4933b 0x1c02032ce6300c9)) (q (w 0x39c43834e6385be 0x3a7e14987da9ce3 0xca2618cc311bcd 0x198442a4de78492) (w 0x95e12b88469d43 0x3a8e3ef85070fb5 0x1642710ce21101d 0x2e3c6a14ea58962))) (q (q (w 0x1bdc42c4ea789b2 0x22e616f88b89d53 0x2002755c5f706d1 0x61c0b44ead858a) (w 0x36de71f8db682d3 0x2b8a757c4dd171d 0x32c2774a6994d2 0xaa758c47b0072)) (q (w 0xa467b4eb396de 0x1cdc3b5823e99ef 0x127403684c6847f 0x145424b476b892e) (w 0xf4434386289d6b 0x394e28b8e529d6f 0x263275cc65d15a5 0xe9c2c84ebb88c6)))) (q (q (q (w 0x27f47014ebd8b26 0x394c75e4ebf85a6 0x3ec1f9853a9d7b 0xadc2778d431ca6) (w 0x3b0606688b3171e 0x139c06283c70055 0x3b1623d8ec389d2 0x2a763cd430939)) (q (w 0x350c49d4ec986a2 0x3b3673287089d97 0x187e275861f0575 0x2a9a45fc8bf0575) (w 0xb1c16482a31592 0x11d428a8e8a9d9f 0xe641f184409da3 0x5dc5994397872e))) (q (q (w 0x6062cf81808883 0xe5e392878f072d 0x3b1a599c0c309d1 0x229c3704ec780de) (w 0x3b1e23a8ec69da7 0x26461ba899113cd 0x9b243ec47510f9 0x21400549e780d2)) (q (w 0x3b5e25b887c9dab 0x3b66288850f0e35 0x3b6e01a85630699 0x1e9a76ec06717b5) (w 0xc9276fc2990536 0x114c3648ee1918e 0x72e0e5861a9dc7 0x3b9623a851f13a9)))))) (q (q (q (q (q (w 0x3b9e08980e90289 0x397c774c50f06b1 0x2164000803f12c6 0x119c36e8b9b1056) (w 0x302c5c281110ef6 0x1c1c4aa8da702ea 0x3bae41586711096 0x3baa776c143124d)) (q (w 0x36cc6e24eeb871a 0x175477587070a7a 0x36ce3e586710c0a 0x186c56483390779) (w 0x2a2c3a58c610386 0x369c6058413170a 0x36cc4978e8112aa 0x212c2ea84c90f96))) (q (q (w 0x1bda0e1c8510ce2 0x104e28883bd978a 0x186e2ae88831136 0x330a338cc9f1801) (w 0x12bc75a495583f6 0x4142be4ac988ea 0x226c3c78883087e 0x70c4294c018046)) (q (w 0x258c77484868387 0x2e6c1bb86dd007e 0x5dc5c2877b08ce 0x4440ba85b70b6a) (w 0xfac379477b8e0a 0x186c2878e3b170b 0x8d4642461b9056 0xac1e58402846b)))) (q (q (q (w 0x3af473e8141143a 0x7a472982351016 0x23bc22a853d0c36 0x20ac3bd87090cfa) (w 0x54a3bdc5d5071a 0xa7440587b5097a 0x14f422a877b0532 0xa6464e477b9b8a)) (q (w 0x4c425e81531016 0xd6424380570f6a 0x1c843ac801d0042 0x1cec398861b0efa) (w 0x15dc415853d071a 0x3adc01c402188aa 0x223463480cb143a 0x1fdc40587e105a2))) (q (q (w 0x1c241858301061e 0x823bec20f0cfa 0x167436b855d15da 0x862cc877d0b3e) (w 0x220c0fb83eb17e9 0x31dc37b8483090a 0x210c6de854d0a9e 0x166436b877d0042)) (q (w 0x8642c882b0ef6 0x1dee6e285191959 0x181442887cb0042 0x32ac37b40218386) (w 0x145c201477d859a 0x321632383cb17eb 0x32ae01581411d79 0x1154655864916dd))))) (q (q (q (q (w 0x330e16686f69957 0x153c441889b0a1a 0x16ac3c3454d8a9a 0x191c0328c848f0f) (w 0x84c10c81a49b67 0x3aca570cae10e12 0x1e2c21f4e3b943a 0x3ad639b8e7d8afa)) (q (w 0xcaa75ecb43154d 0x5042b1855f1d12 0x1c1c32e8e3b1956 0x351a655c4551b66) (w 0x3ba63fb8e3b98b2 0x32ac4054eeb957a 0x32ae22a8db31dd6 0x7dc33e83e71801))) (q (q (w 0x1bdc38389010af2 0x210c6de89d118ee 0x1abc41588591956 0x840e18605071a) (w 0x32ae5cc87009803 0x36d66a38d691b69 0xf2c22885230805 0x36d45454eeb8c8a)) (q (w 0x194775870b125e 0x70c3028c010c8a 0x2a010c8510042 0x1474201406180c2) (w 0x191c1e5845106c2 0x19456486049803 0x3b1c0378dee9dd7 0x3ba26f7cd4308ea)))) (q (q (q (w 0x2164600880b15fe 0x1f2c3da829d1086 0x3bac03286051dae 0x5c257fc1c30042) (w 0x3af45bf8df303d2 0x2c0c278850b17b6 0x24043858e3b0fee 0x300457f8dc513a2)) (q (w 0x216403288510c0a 0x70c0108eeb1086 0x22766a1889c95ff 0x300457f851f1955) (w 0x2bfe30281c30042 0x2bfc3248def1439 0x8630281c30042 0x1e3c441843f0249))) (q (q (w 0x19c2092c0231136 0x16b454041c38602 0x19c65cc86fe887f 0x3972010c02110ad) (w 0x22cc45f4a8183ae 0xac72980c51902 0x2a0245fcc591502 0x316a540c2d9049a)) (q (w 0x321245fc8bf036e 0x19445f8aff88a6 0x1b7c26d8e5a917f 0x2dfe5ee802a89b7) (w 0x2f765bf83cb0c5d 0x3712600c0f90055 0x22fe010853d117e 0x1bd427882bf0c3d)))))))) (q (q (q (q (q (q (q (w 0x31442c86330de6 0x187e29e88bf143a 0xcb245fc13b11b1 0x288c3684c858286) (w 0x38ee09d85891bdf 0x11f4274804b04d1 0x38c40384ebd82de 0x22fc642820d04da)) (q (w 0x9340128029118e 0x21cc692420d82de 0x145446b8c81033e 0x23620cfc4750052) (w 0x13c44ba8e491c76 0x264c75c800a917f 0x3204106880b1d7a 0x67c3fb824d117e))) (q (q (w 0x14f401088591b8a 0x1a242c0419f8c3e 0x1a4134420d8072 0x11f45994581898a) (w 0x242d58d84917f 0x16b475b820c9667 0x4d42c08590841b 0x4d62fd816b041a)) (q (w 0xac09a88bf0015 0x4d60328aff1ca6 0x2fc061820d0015 0x83627383cb0056) (w 0x14f401081351b89 0x4d630f819f1666 0x11d46a1820d1d95 0x14f40cf8b33026a)))) (q (q (q (w 0x4fc26241358c3e 0x67e729858d0b26 0x20ac0cf8c771085 0xd045ed419f90b2) (w 0x350c76584e701d6 0x192450e819f08ea 0x17ec09a86330d8a 0x377209ac53d0042)) (q (w 0x4d46f0419f85b2 0x4d601085fb0baa 0x36ca106c6491501 0x944770458188a6) (w 0x1b165d6882a8c3f 0x274a45fc8511036 0xa1c3f04a81821a 0x16e4143c173116e))) (q (q (w 0x24043ce836d0dae 0x21441ba89d300e6 0x842fd85d51036 0x152440c4135826a) (w 0x191428f86fa95ff 0x1dee3bd81349667 0x842fd8b33117d 0x378209ac77b026a)) (q (w 0x4d401085fb0baa 0x4d60b781b88043 0x2f6a3bdc00500e1 0x23dc4d480ed174e) (w 0x147c49c8cad0df6 0x26a602a89629273 0x259e273896709d5 0xb4c16a8e531449))))) (q (q (q (q (w 0x2cce0328402944b 0x2f725d3c21f0da1 0x2f760b8815b02b2 0x216a656c4b718d9) (w 0x3b0c71940218042 0x36160b7816b1ca6 0x1c1c38483010c35 0x20ac23188ed1932)) (q (w 0x215442c880b0cce 0x99a64cc0210baa 0x21426d9c0f101e6 0xe8c5c44c999932) (w 0x3b445b2849700de 0x3264257851508ea 0x58a1d1c0210bfe 0x142c3794c998b5a))) (q (q (w 0x38ee6e287069c67 0x21544288eb98cce 0xe8e01083a31d7b 0x2b22761c1df02c5) (w 0x8b409a4ee186c2 0x10bc22786bb0056 0x5405783ab00d2 0x359209ac4bd0286)) (q (w 0x363a6b2c47b08fa 0x231c1914d8f830e 0x4d422781b31dd3 0x35d41a9836b0756) (w 0x118c02a8073090e 0x5441580af015a 0x17547688143097a 0x97402b8046815b)))) (q (q (q (w 0xadc6ba8b9b0162 0x1ec0be8c8f05a2 0x118c33387e110ee 0x36147608c86808f) (w 0x186a02bc2d118d2 0x15c3fb8b5b1676 0x14f441580471aca 0x21643da855d0ab6)) (q (w 0x386a023c85110aa 0x2b245b28df306ba 0x2b402384af1dc2 0x214442a86670baa) (w 0x8430085ff0746 0x215442886670e0e 0x11e0108ebd0042 0x227202bcd2f1a85))) (q (q (w 0x11c42d40ad8eee 0x4d668b8c4a808f 0x28aa1d1c5191895 0x186e25e8069027e) (w 0x28a60628a2916fd 0x2dfe452824b0649 0x31a629188a10df9 0x321e00581d718f1)) (q (w 0xbf614782fd131d 0x1f824c7c8a30dfd 0x5cc40589190502 0xb9c4ad49199132) (w 0x17541d188531232 0x11c75e885110aa 0x3a345ed40218042 0xb745cc83ff07ea)))))) (q (q (q (q (q (w 0x147c23a86ff0df6 0xe8e0808130808f 0x2a010c02110b5 0x5c4135891980be) (w 0x345e69f871284d7 0x1e1a69fcdbd1c91 0x2964005478788f6 0x947634d8580ce)) (q (w 0x3344d08c789d7b 0xf4c12049a18dbe 0x21cc5ed42418b56 0x3b1e673803890e7) (w 0x164a770c43f0015 0x4b46104eeb8282 0x3bbe38980209843 0x3bc64058c890fed))) (q (q (w 0x19444524ef38c66 0x1b1636288509deb 0x1ed277acef51949 0x202c42187e11842) (w 0x21a612b88689843 0x290277bc65d0e21 0x2906149817904b2 0x322415686331615)) (q (w 0x287475b4b0b858a 0x2b61e880ac9d6f 0x362e16888811b15 0x3b02439c8731275) (w 0x3bee0058ef988fa 0x259a77ec6930e29 0xc8a77fc0270802 0x251c3f34f018496)))) (q (q (q (w 0x26ec01c4f039bd6 0x3c1e162880a9e0b 0x1dda784c377116d 0x166c5324f0b87a2) (w 0x394c68884e694cb 0xd401986a69a23 0x10a42128ec89e1b 0xf3406784ee9d93)) (q (w 0x2fea787c035000e 0x4b43dc4217842e 0x22c43dc4f11908e 0x320458284e89163) (w 0x3c5622988c69e27 0x384278bcdd910b5 0x3bbc78cc5f70baa 0x2cc43f84f1b8e26))) (q (q (w 0x216c6e28bac9663 0x387a78ec82b1036 0x3a4c37082830b56 0x37143624f1f8ae2) (w 0x3bbc2fb86c59036 0x391e6de8e469e43 0xa04791c1570015 0x3c9623e847b18fe)) (q (w 0x3c9e3748f1f097e 0x1f844a288c90f69 0x206c1ba85f91e4e 0x3c8441584630bee) (w 0x296a790ceef1e36 0x1f843da8a5b8612 0x1fdc3e58f1f1542 0x3c6c79084750bf2))))) (q (q (q (q (w 0x12e45f14f219dde 0x3c8442d4be380da 0x3c6e4288f1b1226 0x1f82790ceb910a9) (w 0x3cae6e28f2994ba 0x21544298ccd1085 0x3cbe78d8f209e5b 0x3cbe797871310b5)) (q (w 0x3cc641889511091 0x1ba2799c1010af5 0x34444b34f358976 0x9c01483cb0a2e) (w 0x5bc031802a92cf 0x2c4b38de51c8a 0x35942b886e10b56 0x259e79a860280c7))) (q (q (w 0x202a688cf1b1dde 0x3cde3fb8d659326 0x18c43b4f398cce 0x216c3338d111e72) (w 0x3cbc5e08f1b10aa 0x259c2fe8de080c7 0x17540318bc110b6 0x18e7978f1b1dde)) (q (w 0x116243bce1f0f45 0x205a22cc41907de 0x125a4b3c82f1762 0x344623a85150962) (w 0xa02777c4b50dd1 0x2604725415f82be 0x3ce6333885a9e5f 0x215279dc4010cb5)))) (q (q (q (w 0x199c43a4f399e72 0x18c4284f3d90de 0x216c6e28e9880c7 0x8244524e999016) (w 0xba4481840118ae 0xfec5fc8efe9e7f 0x256c37d8b9907ea 0x82437e4bf98a32)) (q (w 0x3bfe29188a51732 0x1b9a2f0c5e10f95 0x22d41334f4180c6 0x1c27a1c6db116b) (w 0xaa075c04b01d6 0x3ce44a94f45840e 0x964146894a9e8f 0x1bb625f86ec9297))) (q (q (w 0x3d267168c2f0c5d 0x195a7a5c09f0505 0x37f43f14f4d87ea 0x1eec6e78aaa9bfb) (w 0x3ac2744aab9bd6 0x21c45d888249e9f 0x27d25d8c86310d6 0x5fc6f64f518a92)) (q (w 0x19a4441417f8cea 0x19ac0bd85b68ceb 0x37b6093857a82f7 0x1c6c441817b0e31) (w 0x82c2394f539136 0x344e01b8d1288e7 0x29a253ac6df14e9 0x16b45384a698542))))))) (q (q (q (q (q (q (w 0x257e2d4895e94e3 0x3b8223cc479197d 0x166c6d34cbf8d3a 0xe9601483a49b4f) (w 0x34d20bdc59f02f5 0x1c0c71c4d3582f2 0x2676381899c9c73 0x2902514ca290055)) (q (w 0x27146524a418bbe 0x11946b84f558ca2 0x3d5e1728d2a9ae3 0x3c120d3c5e9034d) (w 0x1c0c6fb4f5999d6 0x26462ee89909bef 0x2e8a629cb3b18a5 0x11545174ba38b3e))) (q (q (w 0x4e42c84a2f897a 0xfec22d4f5b897a 0x28062fb8a009ebb 0x1ba27afc5fd0dcd) (w 0x3d8e7af8f618986 0x262e3ff8e751315 0x1fea6f4cec71bd1 0x391c42c4f659d8e)) (q (w 0x21d44c3886e9c8f 0x30e06180fc9ecf 0x3da642d8a8b0e15 0x1b9a7b5c2290e21) (w 0x3a8c4724f6d8bee 0x251e23189470fae 0x216277acef51c8d 0x25d47a14947928e)))) (q (q (q (w 0x1cc2544f6f8dba 0x3d0429e84630506 0x22624a3c9471ee3 0x25bc3f04f73916e) (w 0x3d8a7bbc7b51eeb 0x16bc4de4f599eb2 0x3bfc3708e930dfe 0x4d46b58c7f1e4a)) (q (w 0x251c2b482171eb2 0x20ac74c8ef51e82 0x26f617c88fc928f 0x1fdc4158f71128d) (w 0x391c09a884a928f 0x3d024a3c7f7128e 0x13046c14e479cd2 0x88c4b3832b064a))) (q (q (w 0xe441887110d3a 0x3dac01c49678dd2 0x85c4b34e998502 0x262c3fe42179d32) (w 0x15ac72382171eca 0x85e79f8f410ad2 0x85c37385f71e39 0x262e7a3885a92cf)) (q (w 0x85c4b38e479086 0x25bc3da421790a2 0x1f845d6881b0982 0x15a42b58e990a7a) (w 0x15ac6f486e91e82 0x259e36b8f410ad2 0x216c6f4c91b1085 0x251c10b89670fc2))))) (q (q (q (q (w 0x26ec75b85729d33 0x212c2fb84c31eae 0x1fdc74c86e70dd2 0x85c4b385991e82) (w 0x259c7234e99928e 0x21444a382171d32 0x8840d0421790ae 0x3da24a3c1c1037a)) (q (w 0x259e7a085610a7a 0xe2723cf2910b5 0x1ba41408583181a 0x386670c8862981b) (w 0x30342b0853d1c8d 0x30367a085630abe 0x10fa723c5ab1921 0x3cea74cc7070cba))) (q (q (w 0xf4c3184cf799ee 0x1a740ee8cbf0b56 0x3ac61e98eb0997f 0x3ade019856b1df6) (w 0x2f9a77ac0cb0456 0xe465fccbf019a 0x3ca65fb8ef51e3b 0x1bea77acef50071)) (q (w 0x8cc35b4c6998d2 0x10ec61b86ba9e77 0x3d1e5c781e29e83 0xada26fc4df0571) (w 0x15ac77d4f5981d6 0x1b847238d6c9ec7 0x300660082669adb 0x31827b2c3cb18b1)))) (q (q (q (w 0x1bd442c4f6983be 0x27cc7b8c2bf1ed7 0x5ac0b68bdd0c66 0x1b8c10b8d6d1ed2) (w 0x210c4a8885897bb 0x20ac134805512a3 0x85c6b68f6917ba 0x192c5144bdd8dc6)) (q (w 0xb7464388a51982 0x3d7c362885a9453 0x5c41038c788d8b 0x26a41344c8792aa) (w 0x1b1442c8c870a0e 0x28a4421800b1056 0x2f7436f85ab0b5a 0x3ca2362c6e3042e))) (q (q (w 0x1b8c10b86c5026a 0x17c04180528d8b 0x26a670f828280a7 0x1b7c4d08f6509dd) (w 0x39944a949a1819a 0x1bfc77f82649453 0x9743904bdd85ba 0x35b6762800a990f)) (q (w 0x36fa762cf3110dd 0x1b8c10b86c517ba 0x214c2ed8d1e97bb 0x176e428880b0f96) (w 0x210c42d8f1712a5 0x2f7473586c51a3f 0x28ee51d89548d8b 0x396a5eec9550569)))))) (q (q (q (q (q (w 0x25a442944df89be 0xd146714dbf90aa 0x33ec2744ce3875e 0x2abc7364cfb89de) (w 0xfdc22d4e6d84f6 0xd6277fc3b1075e 0x6fa794c0230efe 0x9432d4f31831a)) (q (w 0x9244f64f65804e 0x1b842d78d8093db 0x176c42a45af8f46 0x3a0c25f81448bb7) (w 0xfec45d85930b1a 0x31a466d82e11142 0xa02634c51912b6 0xd47584cdb82ba))) (q (q (w 0x8ac0054eb18066 0x3ac40658ef91ed3 0x2c62c8c789ef3 0x31a47bc4c7983ae) (w 0x377c15d4f7b8d8a 0x3a0c76d83c70016 0x1bcc15f84f11166 0x21647bd8a491c0e)) (q (w 0x377e3628c690196 0x3b6e72385711df5 0x62479286030dd9 0x11f400586c50502) (w 0x1b146348e471db6 0xa0c4648c189db7 0xd3e362834f09de 0x25fc1a7815f0015)))) (q (q (q (w 0xad20afc6e11db6 0x111401581d31c2a 0x13ac06281931cc2 0x64e23d838708fa) (w 0x64a0e9ccdb0579 0x2c0e984e509ba 0x1a8c0af847b08fa 0x31a442c8ddf1db6)) (q (w 0x3b241c4415f8d8a 0x145c1b48a3f0f0e 0x2c2d583d31902 0x64c4d086e08327) (w 0x18cc37a41938ae2 0x27cc27282bf0b7e 0x2c23e847b0456 0x21640c9847b08fa))) (q (q (w 0x1b14634815f1bb6 0x64e075826682bf 0xb440e9cf5904cd 0x57e362815f1192) (w 0x3da21a7c6030dcd 0x1b845938e4709c2 0x16b470545bf82be 0x57c72385bf09c6)) (q (w 0x16fc67f8e248b7f 0x394a2dfc15f0a7a 0x57c2df84d9171e 0x3c4196415f8d8a) (w 0x259c60687f68b7f 0x57e362815f0d47 0x22cc0ec81cf1ad9 0x51407982b692cf))))) (q (q (q (q (w 0x57a0a2c5931dce 0x259c15e497f936a 0xd47bc86ac9343 0x7e410182b4964f) (w 0x12fc2c64c0d84a6 0x56c2d74145828a 0x3c9c7928c7f0dc2 0x3a0a2d7c6c51192)) (q (w 0x1b4416d8e53117a 0x303415b8b8f057a 0x82462d48bd8196 0x51436885171ca6) (w 0x99245ec8bd181a 0x32c15d8cdb92aa 0x114c226803918b2 0x57c4bf8627117a))) (q (q (w 0x2f7462d48bd8d8a 0x51428b8d6d98b2 0x1b9c45e86bf164e 0x57c3628c4f0c4e) (w 0x1e1c005414592fe 0x3aac15e80cd087e 0x21422c0c1dd0b02 0x36b443645e18bc2)) (q (w 0x36dc36986cb043e 0x22f666d82b48c4f 0x316422986ed0c4d 0x376a313c6c5117a) (w 0xe2436286270b02 0x5144bf85af006e 0x1a246ed458182be 0x25fc0a285af0b02)))) (q (q (q (w 0x178440d414582be 0xc9c0a180ea82bf 0xb4413382d1111a 0x1b1435186c5028a) (w 0x160635587d6828b 0x5122d7c44f1711 0x18520a2c6c51e6a 0x87c15a45e18b36)) (q (w 0x288c50e862c8c4f 0x1b145e081448d13 0x172c21485ce828b 0x109421085c88d47) (w 0x173c64185c88d57 0x216c6e28b2c8ddb 0x3abc370497f9056 0x148c4594b27914a))) (q (q (w 0x313e2d28a6112ae 0xf2c3808e9709d5 0x24ca325cdb50c96 0x62c2e586a90066) (w 0x192c370847b0016 0x24ce0a285f31166 0x149444881d709bd 0x137e29188a1114a)) (q (w 0x5146278b271265 0x214c750885a9267 0x313e0cb8280964f 0x174c4cb815d1cdd) (w 0x1aa44b38c60932f 0xe1400589971b5b 0x192c45989d508f6 0x57474749d5828a)))))))))) (q (q (q (q (q (q (w 0x36b40cac5cb032a 0x17c4370847b0016 0x514459864b13aa 0x2756573884e8c97) (w 0x24cc29188a11179 0x22cc530464b8c96 0x255c5304933828a 0x192c2d289330a46)) (q (w 0x2c7421f464b828a 0x3de4640800b1267 0x3d124abcef9028a 0x31427282b50806) (w 0x1aa44d0896714ea 0x2c1b286e1132e 0x194c77c8c91028a 0x117622e864b12ae))) (q (q (w 0xe141a3847b09cd 0x8a4354445d88ba 0x1172272c5cf0b92 0x225a22ec1451abe) (w 0x216a4abc1451ef2 0x33dc4ab89979e5a 0x3be4530864b08ba 0x3b8222ec1450c96)) (q (w 0x265c45986971902 0x33da325c14508ba 0x192c4cb8a3109be 0x229222ec45d028a) (w 0x33477c88b3171e 0x11742d385a90016 0xe0c444445d828a 0x192e4a4814489bf)))) (q (q (q (w 0x10844af445d88ba 0x1a5c4624889884a 0x255e6e481449167 0x24ca459c3d11165) (w 0x11746348ed31ef2 0x307c1c24933828a 0x3b4c004893309ca 0x3daa272c14508ba)) (q (w 0x31a449989a19bf6 0xad2518c2bf08ba 0x370c15d415982b2 0x342401980cb0d52) (w 0x17c41c28a3102b2 0x24499814509ca 0x192431541599da6 0x324c2e744e583ae))) (q (q (w 0x32c37284bb070a 0x3b4c00489350072 0x11740a281590bd6 0x229c72984e682b3) (w 0x22cc1e886971e16 0x22ce4ab8ed28dcb 0x307c1b2890f18b1 0xaf44fe84dd0ca6)) (q (w 0x31a435186ab02ba 0x51422e81590dca 0x13764598ed30012 0x243a499ceaf1ca5) (w 0x194c4998d6d0786 0x31a426e85f31a6e 0x51422e81590dca 0x25244598ed30012))))) (q (q (q (q (w 0x169c77d4159828a 0x31a40a281590b52 0x1384649415988ba 0x51470286e1114e) (w 0x3d1c15e445d82b2 0xe40ec82bc89bb 0x5743548baa8dcb 0x1b9401982bd0456)) (q (w 0x1b8423d84e11da6 0x117622e8159028a 0x1386213842b0b91 0x13847698dc10329) (w 0x14f40a2845d0bd6 0x255415d419582b2 0x1386065888c88bb 0x1372354c9350071))) (q (q (w 0x36fc42d46e58066 0x6542d281590a7a 0x5660a28949028a 0x56468788fb0071) (w 0x311401c4195828a 0x5640ca8569028a 0x3c3a0cac1591b96 0x22ce27784e701de)) (q (w 0x243e3fe8a870fcd 0x2012499c6990c61 0x36043d145818b02 0x1aac1a386ec92af) (w 0x39ac7778e0e8ddb 0x238a518cdcb1d8e 0x15a438948e38ad2 0x311468b4a319462)))) (q (q (q (w 0x15a447d4a759462 0x28c65188a7515cf 0x18b41a08c710c61 0x15ac6794a758682) (w 0x1baa58ec71117ee 0x21f625c887d00ca 0x11d4636806d00ae 0x33447140578972)) (q (w 0x32fc7b1800b0072 0x238e01a8eb6819b 0x16ac2b4869b0159 0x32fc23a80cd0072) (w 0x33623a857111c6 0x2b427785ab1c11 0x11d42b4869b07a2 0x238e5ca8efe815b))) (q (q (w 0xe22e0c5c10509 0x1e945304b959afa 0x343c5738d168f4b 0x2eae62288aa95cf) (w 0xe125fbc5a70dc1 0x4b43da4c1f8b4e 0xb640fd82ba98d3 0x19c53041fb9c6e)) (q (w 0x22a2638c6e118db 0x4dc1914c9188ea 0x2b9e5d58ae69927 0x137e2d384df0071) (w 0x63c2e58c1f0ba1 0xa4c3f045cb8d42 0x307e2f1881a9757 0xad2679cae71c1d)))))) (q (q (q (q (q (w 0x33ca0ecc03903b2 0x49c61b4cf39cd2 0x34262ee881a99ef 0x706126816f0381) (w 0x1c4a687cdfb0de5 0x17744104cf399e6 0x12cc5b348218bae 0x345e58e8cf296cf)) (q (w 0x33cc69bc69d0e1d 0x19347314d6d9a2e 0x345c3874d818a3e 0x36b434d8ef49b5b) (w 0x33cc68b889d1b02 0x117c5164d819ada 0xf44459851d070e 0x33cc5738475111e))) (q (q (w 0x231405643879a2e 0x13ba056c69b07a2 0x1b8400586210192 0x11d4387857114b2) (w 0xe1c01c8d1719e6 0x345c4898d811ada 0x39e4439438799e6 0x30bc4df445f9902)) (q (w 0x2c31680670c43 0x11d401b83d11166 0x117c679487395a6 0xe1c23a85151b02) (w 0x324725445f9a2e 0x345c64088d708be 0x11d467983870a2a 0x34ec6b38c20870f)))) (q (q (q (w 0x22ce3008c5088bf 0x15e2489c37f06a1 0x297a1f1c3e907c6 0x58437049bf868e) (w 0x117e6c5845e82c3 0x295c22f832b1415 0x15a45ed8edd00aa 0x3af476b81470446)) (q (w 0xe1c38880470ad6 0x762111c0470c4a 0x1b840ad8c3118b2 0x13b2028c0510016) (w 0xd844eb80510c4a 0x11d4350822306ba 0x1c44023856b0ad2 0x15ac2b48039070e))) (q (q (w 0x1463898a3110ae 0x56e210834719f5 0x7660288ac9070d 0x7644d584490b19) (w 0x14542b084af09ce 0x1461c3847500a2 0x7662b585691e3a 0x392a111cc9100a1)) (q (w 0xf4c706445f9dba 0x9c0128a3f0cb6 0x7442d681688c4b 0x28c445988ab0016) (w 0xac0b4c051070e 0xf4c1e58cef137e 0x3af476e8bdb1d1a 0xe1c23a8223195a))))) (q (q (q (w 0x5a20e8c1d900a2 0x16942d5834b1302 0x27c451e84730412 0x135c6a185690d3a) (w 0xe41c38ed700a2 0x15ac0e8851d08b6 0x32fc06741698ad2 0x320422f40cf8066)) (q (w 0x7460b4805108ea 0x2b602880ad1de9 0x76601a83d119f1 0x147c0288cbf0159) (w 0x88e70088b2815b 0x88a22fc34b0dc1 0x116c22f83a90922 0x11d4056806303b2))) (w 0x268c28e8d431462 0x3b5c028816903a2 0xad870e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2804229396314603143186),(8,213307940339721),(16,1144050660432199899),(17,224855228514332),(24,222656339492894),(34,10256813081834014621720),(35,16980336853),(40,1148549862080078037),(41,945843343258230931),(43,136903896244377),(48,959373384130699413),(49,1049465171914481850),(50,129758010237125),(75,4464440851152175808532),(76,283757564930498568),(86,77077876446514717822320786),(93,1270064574820999191),(97,66499000599473590805627027),(99,873801142920011931),(102,9408974513905283539131),(103,77077691956531789508599954),(106,1270046982970499095),(109,8855301948775836131449),(110,382841706615603229),(117,116558635663509),(130,8523096095),(131,23576414872910430543773720),(133,698225990808482368784529850389),(135,571987942693027871),(146,18611159567476680676047782345984671769),(153,1085479673335873695),(154,16980467931),(162,136904634491092),(166,9408816864274932793496),(168,3390113460851455305293176993968246139669258248),(169,8302034751047790502041),(172,1144051209248342203),(173,70730351788228314501013658),(175,126457260343401),(176,14094262435),(180,77077876446516917248368836),(186,495453140527947811),(189,508963939410108451),(190,495453140528062499),(191,481942341645951023),(192,255045571884759093871313739806),(194,4464621008333893500969),(201,116560850280600),(202,136903896236219),(207,12550774953),(211,4464440851153048338457),(213,563003286044123209),(224,1085495065156329608),(225,314474552046647362073450242092),(229,737845512822170671365331714087),(230,441402796966109239),(232,77077876446515267980927172),(233,116560850542744),(237,1058459173606678686),(242,1053946229137195179),(246,562984042241605677),(248,508967238012370989),(253,918837139931873428),(254,8855491099960185708638),(262,1085496715363328169),(267,8486511200633676578936),(277,129205166956698),(282,4611978786491785912361),(286,22971951976621062603735068),(287,33852800929542432855785502),(288,1062978719441445059),(289,7084387493899240202298),(291,9298240000219713241181),(299,8634085149369223168093),(309,7158183471898527285401),(323,5534487135759867633687),(359,2804193363119000879132),(362,112163139592379),(372,139104060399809),(373,139103993241793),(376,1135019818925662394),(382,299612622224906452038752550943),(393,23576414949485369715179550),(395,572025878663045185),(407,12175729348854992699467),(413,12027736557651680100423),(416,13624737989),(421,126459072594119),(422,70730351792736862132076698),(423,1121528264047263912),(427,414377900465823817),(435,105565331120191),(438,6308831299),(441,4058752127208774033481),(451,140202431127752),(458,468421095658692678),(459,2271887396154256138207128837144584),(463,7822257256849300242490),(465,10625756950164750401559),(466,12550774932),(478,68725651447837),(497,53332622811205),(516,508966138500866127),(517,8523489359),(521,8389304349),(536,2535541389237231457416395994005534),(538,436900847008981065),(540,572019281593278541),(543,130857655820451),(544,31435871623017108714364936),(556,131955422748872),(558,846779545558491290),(563,216059739791394),(564,1787975785739903027),(567,6308405267),(568,218259165700130),(569,15906611389),(572,990909029500002451),(575,119860996235427),(585,8486367065098930667583),(593,373837805493084198),(621,71335294322393693130547373),(622,1053945128820162714),(623,69823546702512806597869726),(624,120409476784287),(625,8670992154369147363515),(626,8892402629447102455981),(665,139103993241788),(675,53331817521184),(678,314474552489445781036144640044),(694,139653010940122),(696,15772303523),(704,7822284278447064465472),(727,557139516568416716589156761752),(734,572015983460925478),(735,869298093987963029),(736,1049465722005545110),(741,77077581330127588162920617),(742,8892389116999288537254),(749,8855491124150112944236),(752,495455339820146730),(774,38387416644891793995292722),(776,90069069184355891866329122),(781,1013420428419637401),(783,132504842936489),(784,837765199813763220),(785,1076489518793056410),(786,41875550234860217828029762950550233234),(787,103366643818671),(805,136905372688596),(808,16980517037),(809,138554573168874),(810,589330491430437365698754379824),(824,16980345036),(826,14462756321575989264414),(831,33854018603831621241389086),(832,38085258972482823352860702),(834,17114734827),(836,8892389100502520152220),(849,1044962122311262374),(850,571992890495352857),(852,8892375605648972603550),(853,1044962122311262411),(856,626464154967945343848308785208),(866,1121522766086627540),(882,1053945128014831770),(886,8560329705973593170078),(892,1139543212782493849),(902,69826370871327),(908,213859441066002),(909,213310356422684),(910,216058464321554),(911,16980123835),(912,218257487577106),(913,220457182003228),(914,224855362748446),(915,8892402629997261234383),(917,27203708975719462916685852),(918,29017023774026831604449304),(919,217708402933788),(920,220457316237342),(921,222656205258780),(922,3186967),(923,213860246470686),(924,2878034374362090684444),(925,217708537167902),(926,3186987),(927,3219749),(928,12953542820),(930,3252501),(932,188188649182078800251909742610),(933,3219787),(934,153387106943006),(935,3186971),(936,3219739),(939,140203773485214),(941,3318049),(942,3252517),(943,864791195288395835),(944,30830043577578349324943378),(945,3252519),(947,3578961117264002490393),(949,74961665948361060815274180),(953,51682549882911),(954,69825297129527),(955,1071985919098699949),(957,954852741670437013),(958,562985691710423069),(960,3187015),(962,3187019),(963,1058466322244468931),(968,29017651170518961221894172),(970,4169256927623446454313),(971,4132561623149539852316),(973,136904701649097),(974,56631157735497),(975,116559441059992),(976,136904701550793),(977,11275616404),(978,127008828465320),(1040,1080973869852729447),(1049,76171477301774766407581816),(1061,15705358435),(1075,8117553791811473039506),(1076,9298212978621948969053),(1078,1053968769528283263),(1081,4827797864400223503522819523166381),(1083,106663903510679),(1084,136355549855849),(1085,864791195288543289),(1086,1121526064285917337),(1087,11342733460),(1088,117110941900953),(1089,215509513912350),(1090,2877989338365145890834),(1091,31132717844420014532444178),(1092,1040445327000658083),(1093,69826370822199),(1094,12953542810),(1095,9408897944465281007823),(1096,139104127639708),(1097,33852911673072115048103966),(1098,2804202360970796040210),(1099,8707921675710759395486),(1100,508965588745117734),(1101,216059135492124),(1102,8670969634171584471212),(1103,1071985919098577066),(1104,139101912670395),(1105,1139541013624758459),(1106,139103053766828),(1107,14698569890),(1108,15772475602),(1109,140202699612334),(1110,23576857711881583510011934),(1111,3800308533151081578537),(1112,70727768735069863544283186),(1113,5030631862445380626379100524970136),(1114,103360267722834),(1115,3800380596242677555223),(1116,1139513521807401114),(1117,16980222155),(1118,12617998504),(1119,126458065911902),(1120,1085496718316355754),(1121,132507192058014),(1122,1071985917487964323),(1123,13691789501),(1124,16711950489),(1125,623992812530671267157087068330),(1126,16980476097),(1127,6912958543),(1128,468430992672702543),(1129,68725987041340),(1130,139101912703165),(1131,1013431976647631002),(1132,1085473625686220960),(1133,69825498669118),(1134,17114734823),(1135,16711999657),(1136,8117540287063797637315),(1137,4868352778576129060271875627196552),(1138,68725651284027),(1139,16980074650),(1140,132504104542368),(1141,8523751503),(1142,8523497551),(1143,8523472958),(1144,8117540287063797637321),(1145,136905372639433),(1146,69826572509246),(1147,139104396091548),(1148,69825498570784),(1149,140203236507855),(1150,8523620414),(1151,8781695141208057634985),(1152,69825901346895),(1153,16980345025),(1154,67103463608383189422661794),(1155,53332488708122),(1156,508960090515644448),(1157,16980517077),(1158,495453140528414793),(1159,72542412185389879429365798),(1160,69825498456119),(1161,69823804956933137469309123),(1162,12282150951),(1163,1071984267951423590),(1164,106663500783765),(1165,69825498406967),(1166,53332488708128),(1167,69823804902848700724215863),(1168,132504104698025),(1169,71939646596776409353871518),(1170,16980123796),(1171,8892344075503443116185),(1172,8302007716801951219848),(1173,2693476858882863341588),(1174,139103993290945),(1175,139104395944129),(1176,131954818482281),(1177,8671010170415783207082),(1178,1085495069048692899),(1179,8560329682332281020552),(1180,139104395944149),(1181,999920078253891738),(1182,11208515732),(1183,14228742341),(1184,32342123319906909152313362),(1185,4169459615997977436233),(1186,45084674809881),(1187,70126183859670450447859848),(1188,16712081639),(1189,35738087776281),(1190,572015983528304678),(1191,4169450606599229481008),(1192,138553498181652),(1193,8523726945),(1194,11476992165),(1195,954855490852159634),(1196,4169401061504159588377),(1197,139103322202300),(1198,1044962120432017571),(1199,1071983718196240547),(1200,16040058974),(1201,6174711828),(1202,17114579055),(1203,8191345281054136459435),(1204,69826572542046),(1205,6174711876),(1206,4169459615997977174057),(1207,51682549882905),(1208,436900847075991577),(1209,279805884750127966435708051464),(1210,12684599388),(1211,8560311681679344820360),(1212,1071986469458731210),(1213,508960090515800137),(1214,4058752127208773836841),(1215,139653010849862),(1216,117110606168211),(1217,508965588745117766),(1218,1013427024885391496),(1219,69826572509278),(1220,51683153862681),(1221,139654083698785),(1222,56630352355350),(1223,1139541013625012411),(1224,4464607518426470539319),(1225,69826370871355),(1226,56631157809225),(1227,139654084772064),(1228,8781695141208057520291),(1229,140203907670238),(1230,8855491103258720591966),(1231,14295728275),(1232,138554573144124),(1233,140203505017054),(1234,4169450606598088564777),(1235,7969813182946242404488),(1236,106664910143637),(1237,128656686538949),(1238,1139547609620979898),(1239,9408924972659376513193),(1240,17114734767),(1241,8892235963821471350937),(1242,16712081577),(1243,292766415130648614),(1244,8633941019887496151101),(1245,12282224793),(1246,69825498456123),(1248,51682550095951),(1249,4685909893919564898329),(1250,139103322218668),(1251,139103053717676),(1252,1076488965346123938),(1253,72846488539929276753395888),(1254,8523333663),(1255,8523276319),(1256,68725987065885),(1257,56631157661718),(1258,9372026982012914884704),(1259,128657827389637),(1260,131957302050973),(1261,127005875265686),(1262,864793395251372126),(1263,864791192536989755),(1264,15503646889),(1265,12282282007),(1266,8892402627797768020144),(1267,103365100150937),(1268,119860995194963),(1269,122609372348567),(1270,8892339555959152296088),(1271,123156108107928),(1273,129205234262179),(1274,69826169856094),(1275,1008928922883293336),(1276,9372026958920352137279),(1277,68726725288027),(1278,103366643736739),(1279,7416352313939464470676),(1280,136905372541081),(1281,136902687924377),(1282,51680737910809),(1283,1085498367650930864),(1284,1008926177526521949),(1286,6308978758),(1287,8523571270),(1288,113263322398919),(1289,69825498431519),(1290,69825498374175),(1291,499930348655099951),(1292,1067481766225600674),(1293,129205234262189),(1294,132507057873052),(1295,1058458075168858268),(1296,131407344656581),(1297,132507192090782),(1298,596755109204247378553447342240),(1299,12953297051),(1300,1080992568865448033),(1301,7969898756287098986644),(1303,72846340934452039373889689),(1304,140204444442837),(1305,614086269754247216448298090689),(1306,1035927981531652261),(1307,71335294313361752313847966),(1308,7969898756287098986646),(1309,128654538793125),(1312,4464575990479360286761),(1313,8781713157805590323373),(1314,124259109716130),(1315,123159933067357),(1316,131957099831405),(1317,819747501359243321),(1318,14094401699),(1319,136347026006057),(1320,1071984270166769859),(1321,65289853509024612403929224),(1322,65289853509026811628535944),(1323,122605748281490),(1324,15772328131),(1325,571989591960395801),(1326,69825297080375),(1327,126458804101314),(1328,15504007314),(1329,68311909709049317496742046),(1330,508966138702258250),(1331,105564391481393),(1332,1144019870682701883),(1333,8338932739496235008195),(1334,8892402627248079315142),(1335,8892402629447102578844),(1336,8892402629444485013660),(1337,46734747664413),(1338,1071985917353828522),(1339,4464440855001540362265),(1340,819747501359702073),(1341,51681744576537),(1342,14295769245),(1343,34155733437280435375947804),(1344,463922443565129759),(1345,8560293671679284551816),(1346,1144046262452797664),(1347,279255616248537126),(1348,139653010899039),(1349,105565599555647),(1350,6308978710),(1351,32039412254177979615526942),(1352,1906771832616264286537480967405586),(1353,23576414872910430543740949),(1354,15034171487),(1355,1008926177526276180),(1356,2292152473993411371787285275279383),(1357,22971951954095916701679640),(1358,14630527071),(1359,16711753881),(1360,16711852185),(1361,27505866598602031528951835),(1362,1499159),(1363,38386272807148185243189276),(1364,4685981958660092715049),(1365,76775644991607210157211760),(1366,8560329705973391835302),(1367,571989592027619350),(1368,8265136760400524181693),(1369,4685954937063872061481),(1370,2679109),(1371,53882177216562),(1372,58829979541554),(1373,109962438058089),(1374,69825297129531),(1375,797199263834374224),(1376,1085496718383702214),(1377,31133492661720353645772818),(1378,139103993036956),(1379,3837283095438514528281),(1381,31434764786843090300485657),(1382,1004408832393609375),(1383,756688303973269527),(1384,6308929558),(1386,136904701452441),(1387,8855491103255029473344),(1388,131957099847791),(1389,8855473088856519852091),(1390,69825498677327),(1391,45084607799346),(1392,4685941399872952672292),(1393,9371810782839703584831),(1394,102266125508775),(1396,69825498619926),(1397,3136239257294674796552),(1398,8523669583),(1399,7449755727),(1400,155585995964444),(1401,53332488478751),(1402,6308454419),(1403,21104029974469335514477812982061695000),(1404,8892393620597372362925),(1405,8154433744421065490568),(1406,4464548950739855573017),(1407,1008916276217372744),(1408,123159329726664),(1409,38388006895683750760767516),(1410,986394981894971547),(1411,38387859384773308255117337),(1412,37056611910404247012571990770710708360),(1413,589330491430234677324424896562),(1414,3800308534800416170025),(1415,12282355875),(1416,8781690634857772146863),(1417,53332622811168),(1418,2576106208444534757723646439161880),(1419,990912328639266975),(1420,6693457640906494178224127781388314),(1421,3579091738697908314141),(1422,140203504951515),(1423,131407411994782),(1424,8671010170415514697886),(1425,4169459615448221458505),(1426,4685738737890257944601),(1427,139654084771951),(1428,117112149917858),(1429,594281344819634415148780257416),(1430,6308929606),(1431,6308798531),(1432,7822257256847622438975),(1433,71335220530913798463791306),(1434,50583642480708),(1435,4095645589514247020552),(1436,68727060570157),(1437,68727060521005),(1438,14315236404484656144428),(1439,4612194982365254492201),(1440,68725651234845),(1441,68725986779165),(1442,68727060832333),(1443,1747465382480584763),(1444,495453140528382022),(1445,33852911673072115048087580),(1446,29017208394613598349262876),(1447,58830784970802),(1448,213310087823369),(1449,69826572542014),(1450,139103322153148),(1451,123708011675801),(1452,69826572173359),(1453,69826572148783),(1454,14315105791298295660616),(1455,16711950549),(1456,1144046262452797534),(1457,13624737991),(1458,1013430327178862740),(1459,8302034753247149301913),(1460,4169256928723025199151),(1461,572025879736836155),(1462,98531217803721369717325846),(1463,8892402629995650359469),(1464,423388948615307290),(1465,123707675115544),(1466,8892344074404938490016),(1467,14630772831),(1468,69826371084367),(1469,8892389116999288766630),(1470,69825901322319),(1471,9335047917224158789801),(1472,252231819058339862),(1473,1765463286167887918),(1474,68725651382341),(1475,28714792440736857998065692),(1476,68010194893607204887429272),(1477,117570913942362951726284822),(1478,4611978783192714027033),(1479,12550774938),(1480,121508585619613),(1481,8892344074404938457248),(1482,127007418933406),(1483,72846340934460285912662152),(1484,16980213949),(1485,3800349060048760324114),(1486,463915846495297561),(1487,138554371817629),(1488,14295728281),(1489,119989688071918282883874857),(1490,1008928924963709084),(1491,8892402629995650212011),(1492,725132872629575765),(1493,100063678767145),(1494,56631157760073),(1495,67707815756635976940814472),(1496,9372026982013318267006),(1497,4685981960860727042096),(1498,34155991619645370628620324),(1499,1004406083547381919),(1500,1062978720179380399),(1501,571987942693027887),(1502,139645359235131),(1503,508960090381574217),(1504,17114603739),(1505,69826572460111),(1506,5704753181),(1507,5704917069),(1508,69826572312638),(1509,50583642480660),(1510,69825498406943),(1511,1080995314088116392),(1512,12953542826),(1513,17114603679),(1514,68726725189709),(1515,6936817996528330956882),(1516,56826413176181623748255826),(1517,990912328840544404),(1518,103366643744933),(1519,1751970081485447198),(1520,14832083004),(1521,9187437915494820290696),(1522,69824491937865),(1523,129205167055002),(1524,71335294362929935181734050),(1525,4058752127208774164559),(1526,34156213156237182746763305),(1527,68725584338964),(1528,68725584339004),(1529,139100771614868),(1530,71334925378498971968291012),(1531,15503868099),(1532,1139534415682822330),(1533,6577365042),(1534,6510305302),(1535,8523571262),(1536,121509726617772),(1537,8523571222),(1538,12281241623),(1539,8892402629997261094961),(1540,8892402629997260054577),(1541,69826169856062),(1542,864793944672026792),(1543,68725584175133),(1544,6510305350),(1545,56631359135817),(1546,8892402627248079167657),(1547,69826572542043),(1548,10403119255),(1549,17114685671),(1550,136905372737737),(1551,109959283875945),(1553,31435871780643095672332324),(1554,5503574038),(1555,72846304040963891955007624),(1556,71334925383000922126885060),(1557,69825498677328),(1558,1071985919434211494),(1559,102266259726501),(1561,8523726939),(1562,130305551278274),(1563,34155032438498081972142108),(1564,116562393858200),(1565,69518842717293552163242025),(1566,4132561623149070090268),(1567,1040442028197167250),(1568,4686035994707789045816),(1569,8892393620597372362921),(1570,17114652847),(1571,139650460467310),(1572,8892344075504718618825),(1573,16980467932),(1574,139104395952315),(1575,15503646883),(1577,1747465382480543803),(1578,69826572066863),(1579,15906472100),(1580,13691756731),(1581,13691740324),(1582,1062978718233223331),(1583,954870333856481429),(1584,16980074666),(1585,8892402629997260972201),(1586,6863008519275973943350),(1587,7121289982101773656224),(1588,83569393803297),(1589,70126184012814281074090120),(1590,127008828465301),(1591,6936818044912346136743),(1592,127007888916629),(1593,1035888394414866470),(1594,563012083009724501),(1595,68726725288021),(1596,71032472495104737959846050),(1597,2398355985748245864473),(1598,490928097672495149),(1599,116560514810008),(1600,1058467972988494019),(1601,131405465313438),(1602,1013416031648350361),(1603,1787965339641208866),(1604,68726725025851),(1605,69825901084719),(1606,69826370789423),(1607,69826572116015),(1609,869298093987979417),(1610,1071985919097937995),(1611,589330491430234693269357027410),(1612,1058439382061842595),(1613,562996688169050185),(1614,562985691307679776),(1615,68725181521949),(1616,51682549948447),(1617,69825297268767),(1618,16980517084),(1619,572013783632461897),(1620,69825901322313),(1621,139104060408012),(1622,990909030104375449),(1623,572010485097439287),(1624,94569275646117),(1625,59929893904416),(1626,490928097269751840),(1627,959377232891216025),(1628,12282306723),(1629,117110606168217),(1630,8781713157805590405283),(1632,139104060407995),(1633,68725651283997),(1634,3837197517698202148902),(1635,14295531673),(1636,69825901371471),(1637,4612194960923368546345),(1638,69826572542049),(1639,563003286044237904),(1640,572025878663094352),(1641,563003285842698299),(1642,1540117),(1643,499733),(1644,571989592027619366),(1645,12617867432),(1646,1148547113099509926),(1647,68726725238869),(1648,8560194570494699405465),(1649,70126073332352037504467080),(1650,574473699432992604957456220296),(1651,17114685615),(1652,140203504943311),(1653,12282355881),(1654,102263104979009),(1655,131956429430987),(1656,9298167940976408666268),(1658,72846082657525255842046111),(1659,279803768207655981692475416604),(1662,2576143350272859847990536810676254),(1663,1080992568865448030),(1664,8781695141208057634991),(1665,1044962118485696648),(1666,864788446912536744),(1667,873787398823288983),(1668,109959283810407),(1669,8892393607402762928297),(1670,864779649745617045),(1671,1135039063197196380),(1672,1121520016971964612),(1673,932356736383549611),(1674,3800470672084522426409),(1676,16980467802),(1677,71335294344902343740719266),(1678,684600475983249473),(1679,139653682086112),(1680,100616589590675),(1681,123709890928812),(1682,68010194880097506322563220),(1683,1148539963388158127),(1684,9335124487216131555484),(1685,12617752729),(1686,130304745775252),(1687,15906218132),(1688,9298154414233064259749),(1689,122608030015637),(1690,31132533394994226776055830),(1691,140203504943279),(1692,8634085138378200703082),(1693,1148531166959354006),(1694,2089055),(1695,1008922877649961085),(1696,117112149713044),(1697,121510733455532),(1698,1085494517682479270),(1699,1058466322647056571),(1700,4021732516828828614684),(1701,126455112474729),(1702,38387527320874626991898654),(1703,1139532216055341243),(1704,264946674347497482404600463388),(1705,117110606168221),(1706,139099832082580),(1707,140202833723566),(1708,140203907203230),(1709,69826572410959),(1710,12617851043),(1711,16711999689),(1712,139103053717693),(1713,16980476117),(1714,105561639993403),(1716,139103993028781),(1717,1121528264047001753),(1719,8781708641010212880551),(1720,562999986905235482),(1721,127005875314838),(1722,5704826902),(1723,71939794188730202393526444),(1724,72846562344937562890952873),(1725,846771299221258388),(1726,15503646895),(1727,8301994215350193037460),(1729,8265010643664616276120),(1730,129206911778965),(1731,103912238227547),(1732,72846562326909969168187560),(1734,9371954865034578108441),(1735,7121231435306416496776),(1736,8117526774614708134039),(1737,14351828114618972332050),(1738,8855446054064213532768),(1739,70125519893996081396629640),(1740,626431816128474660227699425336),(1741,103365704229012),(1742,112163139453081),(1743,574472490285780533497394913416),(1744,8892371081156141301896),(1745,106114617516192),(1746,1013428677173092512),(1747,481942341645885481),(1748,12215083159),(1749,102815747006615),(1751,32946106618881253572853788),(1752,4021755034826965467164),(1753,1319069),(1756,15168397525),(1757,1139540462862434491),(1758,123159530414173),(1762,15033426015),(1763,17047486559),(1764,15503868067),(1766,1080990367828803655),(1767,1144046261780742239),(1768,1035951068121186399),(1769,1144052858850607199),(1770,8855301946572114747451),(1771,17047609406),(1772,128658296529007),(1773,1144042963649167542),(1774,12617883817),(1776,1053968770064703592),(1777,986400480124199067),(1778,13691789476),(1779,1085473625686270112),(1780,123153825620023),(1781,131955623329875),(1782,436900847075991583),(1783,8892393622246639665310),(1784,594281949503941168048057942112),(1785,959378883769294997),(1786,9371810749850529398843),(1787,1080990369439539262),(1788,139653682085982),(1789,138554573144173),(1790,8486322012608304758866),(1791,8855256880339271532603),(1792,11611218068),(1793,8338770589565932830883),(1795,131957099831356),(1796,986394983572717723),(1797,8117553791814291906722),(1799,131957100691656),(1800,1144042963649233000),(1801,1008908579635978298),(1802,131957100355709),(1803,17046552670),(1804,9371981919625543467102),(1805,117111008805013),(1806,8117540287063797547170),(1807,106663500767381),(1808,8855491124150650011712),(1809,123159530414140),(1811,112163139387540),(1812,8855473085557985108026),(1813,100065759666233),(1814,1062978719843958959),(1815,8264979084377934274623),(1816,71032583247640517277892755),(1817,68726725288013),(1818,8670969634721742938274),(1819,112162736734356),(1820,1008911882130546798),(1821,15033426030),(1822,11879686292),(1823,139652204838995),(1824,7748506298356499398804),(1825,106664239079570),(1826,13691789460),(1827,15772377283),(1828,105565599539292),(1829,129206710714514),(1830,117111008854178),(1831,837753097467387927),(1832,14832402589),(1833,123709890977964),(1834,4464575970687882510377),(1835,8486511150049094524990),(1836,990912328102043799),(1837,8707921672961711890605),(1838,8707709976289488486569),(1839,14227636244),(1840,71939388288306286689861830),(1842,1080992568865448047),(1843,105565600006207),(1845,17114734811),(1846,58035302102285563032125462),(1848,8634112159975964926046),(1849,9408924974858399916207),(1850,9298167936026860560442),(1851,8633941019887630368831),(1853,106663500800151),(1854,960675323987496034489292357664),(1855,4612194985665601798192),(1856,128658296528990),(1857,8302025745497400500383),(1858,127005875363990),(1859,8892393620047616549039),(1860,1085480772847411358),(1861,1013430876733325465),(1862,8117553796212875280533),(1864,1058463024514875541),(1865,14094237844),(1866,113811936993429),(1868,1058448727709048926),(1869,105565331120222),(1870,103366643802285),(1871,7822239208911122407465),(1873,8265096208206829166646),(1874,9187491980684071444640),(1875,1004424227637076155),(1876,16912187452),(1878,9371783728252764823613),(1880,8670969634170376511647),(1881,72846562344924368483131548),(1882,2271870064389243246587864055808030),(1884,123153826062439),(1885,56630553681942),(1887,8338797618860748210339),(1888,9298158932677507899539),(1889,8670987630974753603747),(1890,9298240000219713241108),(1893,999919528095088794),(1894,1080992568865447998),(1895,2576175537922991572939750506995771),(1896,123709756711065),(1897,15168397474),(1898,873798943896707223),(1899,986405429872984217),(1900,1747465381138309164),(1903,756688308402659385),(1905,1085495618402132161),(1906,139103120875733),(1907,105563922063512),(1908,112163139485856),(1909,8302034753246813757597),(1910,8892344075503443386521),(1911,16711852233),(1912,105565599539308),(1913,130305014317181),(1915,2089071),(1918,140203907596463),(1919,594281344819634416248291901576),(1920,869298093786734752),(1921,8855392018564662444091),(1922,113261980008601),(1923,105561505374267),(1924,3800380598991456624663),(1926,1080995317913796767),(1928,8634085116382598930465),(1929,71032583247640519693844639),(1930,1085491219281748157),(1931,139653682085999),(1932,9372067518258524004582),(1933,8892380108699918360762),(1935,129206710624424),(1936,131956428759143),(1937,106663836426386),(1938,986404880788152472),(1940,2804229396314603225116),(1941,123157517164603),(1943,8670929096825860751524),(1944,8560113505701809430664),(1945,436900847075713047),(1946,16711950537),(1947,105565599555694),(1948,139654083764327),(1949,4169459615997977174063),(1950,9372081028500267327591),(1951,16980336833),(1952,18777576763039185889032050067512737820),(1953,103360267722803),(1956,8707921672961711882405),(1957,119309293789333),(1958,1080994218401947820),(1959,67103500542409232119693461),(1960,69826169856097),(1961,153824911901540238392472745097629421240338),(1962,16980517089),(1963,12953297049),(1965,8302034753246343717017),(1966,1080994217730908366),(1967,16711753897),(1968,1121519466746282136),(1970,138554573168797),(1971,9372081028500267262046),(1974,16712081609),(1975,563003835665784914),(1976,16912982124),(1977,279806791481557314436214480919),(1978,100061867032601),(1979,100065759445074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34b20ecc4751d81 0x19c700422388e6 0x116c1c588b288bf 0x116c34d887288b7) (w 0x19c0ec822308be 0x268c76b80ad000e 0x7446a1851d0a3e 0x1441c38a3102d2)) (q (w 0x5a64d18050815b 0x202a0e8cde31d95 0x1ed43e58a670ece 0x392a0ecc8551086) (w 0xe1c056835d08ea 0x30c448445b80a2 0x32ac5cc84790296 0x19c1c3851f05d6))) (q (q (w 0x82c10489808187 0xbae58e80508297 0x11d428f8f130185 0x52c32d40c3800a) (w 0x1441758d368297 0x1a6c4398d4288f3 0x5a26bc0391c62 0x14c24788e308be)) (q (w 0xd406481d109d2 0x18c0a5847909ae 0x5a422d80c3019a 0x11d4056836105d6) (w 0x1892029c051070e 0x1a74067800b0b5a 0x44c2c840638066 0x14541c384af11ae)))) (q (q (q (w 0x18c01c80530ac2 0x11d428a888f1902 0x14c2b088d71dca 0x12c5b2405180a2) (w 0xe1c46b84af00a2 0xcaa028c0530ac2 0x78c15a40538492 0x2b60ad84ee80c7)) (q (w 0x1bd2028ce6b00a1 0x258c41440c3857e 0x229426c88b88193 0x20742f1885e819b) (w 0x14441540cf9042 0x253c67b857c8297 0x3dca0adc43b06e2 0x5a63fc87d511a2))) (q (q (w 0x23441bb82871131 0x2cb4231884b10a2 0x14f44158ad100e6 0x2154622887900a2) (w 0x3c2444c41d190a6 0x17cc2e5428791a2 0x2fb46cc885885d7 0xbcc665897b129e)) (q (w 0x1f2c53387e10516 0x1fdc40588431036 0x3dda145cd7d05d6 0xa2c56a838788c6) (w 0x6540a58d7d0a7a 0x74402881450ad2 0xbac498428b90aa 0x2b541c3882a85d7))))) (q (q (q (q (w 0xa2c175853d1afa 0x15a40e88051028a 0x342442841d19362 0xbae16587388517) (w 0xe1e0808093020d 0x33616b80cd0dfd 0x5a63fc837702d1 0xb5e48182e716fd)) (q (w 0x1f8c5cd84f11e65 0x98412c825f1206 0x5a66f881690dba 0x116e2b585691a75) (w 0x83c29e82d702d1 0x116c066884b10f2 0x214c0e88c4500e6 0x52c5688b2d08c6))) (q (q (w 0x3c0c3fe41698a7a 0x33422d816905af 0x52c4258ad100e6 0x14f40e88051188a) (w 0x218414387e882d3 0x21842cd8899122a 0x1cc231884318ea 0x2182143cad1165a)) (q (w 0xa1c2eb884518ea 0xde40808a92850f 0x2b44596857b0126 0x211c42e886912c6) (w 0x15ea049c315050e 0x258c4688ad1070e 0x166c43c846313a2 0x2194123886f10be)))) (q (q (q (w 0x52c0b480931092 0x74418a820f0a7a 0x24e4d88c4500a2 0x85c0668e6b1065) (w 0x7440288c450126 0x24c62281448127 0xe1a028cce700a2 0x2b442bc857b080e)) (q (w 0x141c4e88963165a 0x14602888aa8127 0xc62066c2c11135 0x52e61b889b0582) (w 0x33bc6cb416981ba 0x85e5918f4083a3 0x1c4a143cc830501 0x152c3b9405180a2))) (q (q (w 0x12ac13a85b886f3 0xe1e147880a84eb 0xbcc404445b8fc2 0x215a22fc7f50fbe) (w 0x1f2a23cc855183e 0x135e42a848f949e 0x13662d4818b0d45 0x30922a5c12d0f5d)) (q (w 0x158639b871900fa 0x1e8a2b4c6650e71 0xa643e5456b8b52 0x1f45c045cb9016) (w 0x1cbc38d87210ac2 0x189651a8ce08ac3 0x314a0cdc15d0335 0xbf232dcb3b1db2)))))) (q (q (q (q (q (w 0x16742cf8561005a 0x14217ec46317f6 0x4c418e40519782 0x1b641bb82748263) (w 0x118c39782fd08d2 0x18fc5ea4275993e 0x10244e086b485fb 0x8c6118873688d3)) (q (w 0x15863e2829d0f59 0x1a6e31d863d0e5d 0x175c14782fd04e9 0xfb44b542759672) (w 0x290c366469d87d6 0x341cd46a18c92 0x40c080827a8737 0x1a8e0b985d08207))) (q (q (w 0x316c03782090055 0x14b45cc476784ce 0x1dce37e86fb0a5b 0x16523d7c4771651) (w 0x27fa3f1c41f0856 0x20ce0418821826e 0x23a42eca0910b1 0x6f21c5c38b000e)) (q (w 0x23c0dec16b0312 0xe2a439c00b10cb 0x6860d080370066 0xe2e4638d9b0055) (w 0xec41d7813d07ee 0xc8a447c0151456 0x13cc41f4899848a 0x2ba442d48ab9412)))) (q (q (q (w 0x1cc459c82b1086 0x1bda45cc4b7097a 0x2ff441f48d19412 0xafc17388d1109a) (w 0x14425b84bd00e6 0x282468748b99172 0x27c45c826691a3 0x20ec5fe88429173)) (q (w 0x245622183ac91c7 0x6b42e749818702 0x63c12281be9347 0x231c780802a937f) (w 0xec41d783f71383 0x2c515837f00d2 0x340c45c8083026e 0x23a041c5f5002a))) (q (q (w 0x17c20f8ce311fe 0xe0444783b100da 0x17d44df80830072 0x2702041c8b9002a) (w 0x3cc220fce1f06b6 0xdf401c808f048a 0x219470f841f075e 0x5402f8069013a)) (q (w 0x6340d0408f9172 0x91467081bf02d6 0x22e44478083002a 0xd8438a88b28343) (w 0x2144a3816f0056 0x106c43983b3000a 0xe4541837d0852 0x223c0a1813d0342))))) (q (q (q (q (w 0x1cc00a808f1456 0x2162042c0831172 0xadc7a4870111a2 0x113c1fc83fb1cb2) (w 0xd2c1a3802b11b2 0x251c1d7816f04c6 0x31ac08c8e1f083e 0x20c0438015006a)) (q (w 0x4dc5158069196e 0x3392047c8b9010a 0x4dc65b808f0012 0x22e400a8085006a) (w 0xb9c13240858106 0x12120d0c16b011f 0x209a20dc4631156 0x107e421841b17fa))) (q (q (w 0x20aa432c2e70e01 0x223e1b588739aea 0x238a010c0510041 0xff472248ab8286) (w 0x1b46a0849b195a 0x22ac51548b39172 0x17f401088b900e6 0x107a455c083010a)) (q (w 0x2142fe802100e6 0x22ac02a88b30106 0x9940db83228107 0x223c1d5441f85ce) (w 0x5445c88b300e6 0x22e622789c0911f 0x223c468c3531cbd 0x27420f80831172)))) (q (q (q (w 0x22cc455805500d2 0x4f45154083810a 0x100429a408580d2 0x3d741fc87008a6b) (w 0xebc1d585fb0886 0x5bc6f2488f86b6 0x24a444788ab8056 0x2140d0800b05ce)) (q (w 0x5404180ab00be 0x9141738324911f 0x28e409b837d0072 0x2ac02f81a10016) (w 0x91644780150106 0x15be2b780510ae5 0x363c01c457386fa 0x24a42b7488f82d6))) (q (q (w 0x20c51c8137002a 0x15ec50488349167 0x23441d548b98836 0x1544598427083a) (w 0x20c00a80ab00da 0x209c2528c109167 0x238c42188b90836 0x1b402a89291173)) (q (w 0x28e409080150156 0x3382468c2450106 0xac471c16f0496 0x17d41c083b10886) (w 0xaa4a3c085002a 0x229c1be8ce31b3e 0x33840ab800b02de 0x8402f8085037e))))))) (q (q (q (q (q (q (w 0x24a4055806d0d8a 0x27064a38083002a 0x139c4158461090d 0xf0c1d9835307fa) (w 0x2704125802b0886 0x24a446886c50042 0x2ac0368055010a 0x251c45980150106)) (q (w 0x139c6788c6a87fb 0x22e2221c6c50042 0xd1c221812100aa 0x223c005837f0692) (w 0x91445983fd026e 0x17c494808500da 0x20c51c80150156 0xfdc0e0802a868f))) (q (q (w 0xebe63583af1dfe 0x542fa89bf0071 0xff40418a39026e 0x1b1401083ae87ef) (w 0xff41a383f71172 0x1540368121048a 0x2ac49480851472 0x2a042c083002a)) (q (w 0x11441d6824586b6 0x540e0802b002a 0x5431281be868f 0x1a409e89fe875f) (w 0x6b464943f78106 0x12f44a8882a87fb 0x3382221c085096e 0x20c4ff826d0642)))) (q (q (q (w 0x1fdc48d885a8c4b 0x1c54447c8430fc2 0xebc01b82290ade 0x21425e82d10506) (w 0x6b404189ff026e 0x6b622180550c4a 0x24521d7c57b1085 0xdf61ad803906fa)) (q (w 0x18965048a9d0af5 0x20d441f84f31239 0x8442186251167 0x48431288429173) (w 0x12f404184b713fe 0x18962218055010a 0x144421898b10a1 0x216404284bd0c4a))) (q (q (w 0x26cc0d682668c4b 0x48445c862504a2 0x20c221805513fe 0x21426084b7097a) (w 0xfe41fd8700835b 0xff41be444385ce 0x17c0518f231132 0x6fc0d682e7010a)) (q (w 0x33840b7802b002a 0xff60d6892507ee 0x25dc1d683490dc1 0x684005844306b6) (w 0x92c015892500be 0x6b41fb801507fa 0x92e051841e8343 0xff64288f39188d))))) (q (q (q (q (w 0x6b40d0824b1249 0x17d447141a1810a 0xd6c1d641ad8342 0x249402f800b06fe) (w 0x542fa8d030886 0xfdc0d6802b0342 0x37ec35c8ec48497 0x33843a0822d1a36)) (q (w 0x68400a85f51a06 0x12dc12584bd035a 0x98c633441f810a 0x29442e7865d083e) (w 0x12dc25e81d10b4e 0x17d41d683fb085e 0x6b401580150342 0x214051805507ee))) (q (q (w 0x20c005837d1042 0x542fa8d03137e 0xfdc0d6802b0342 0x17d46818245187e) (w 0x6b401581a1002a 0xc84133424587ee 0x91402f82668643 0x1a7c34b899686fb)) (q (w 0x20cc01c8085097a 0x17d44df824500be 0x26821d6c0150342 0xb4457283ad0c5a) (w 0xc840df837d057e 0xe044c081d107fe 0x17c419803913fe 0x17d44df84bd048a)))) (q (q (q (w 0xac04181a1002a 0x12dc12583f7035a 0xffc3674085810a 0x6fe22889810d1a) (w 0x17c1a3837f1e45 0x6fc01c8137014a 0x2141288da119c2 0x26fc68181ad0056)) (q (w 0x20c1fb81a10bea 0x4742b74083802a 0x6865938c46810b 0x1b720d6cdf51001) (w 0xb7c4e241bf8b46 0x210a122c6fd0df6 0x19344e2424b89e6 0x1ec5fe43218dfe))) (q (q (w 0x277c1218708868f 0xf8406c8d4886fb 0x5221d6c6f30dee 0x20120a4c0f30226) (w 0x27a21fbc81309fa 0xbfc403441f88c6 0x13f441544438fba 0x1c1c2a984428983)) (q (w 0x393c13f44438e12 0x29a412145cf950e 0x31943f4424395c6 0x14420f46258fae) (w 0x118c414464d9c7e 0x3944077845c8d3f 0x313416e86fd11ee 0x1ae6756881488bb)))))) (q (q (q (q (q (w 0x11de2d384770dc1 0x1fa23eeca050d49 0x62c55648219d46 0x1b7c23d847d0016) (w 0x21dc0038a569067 0x21de1408283032e 0x1263d1804912ad 0x1f7c3d9894b0fe9)) (q (w 0x3c4440748999012 0x33616180cc9173 0x2912468c3470f69 0x9429b48e394b2) (w 0x2456028883a8a6f 0x103c1df492990b6 0xf46b88b71128f 0x183c6b849518002))) (q (q (w 0x16c01f803d0dba 0x119424183eb0c86 0x1c8c01187470f32 0x120c0fb80e307d6) (w 0x183e2328bf10de6 0x190e1dc86730c25 0x1540368485106d 0xa0c0cb80488ce7)) (q (w 0x141c43a47478502 0x19ac5614799906e 0x1b724abc5bb0b72 0x255a2cfc7210b3e) (w 0x1b7245bc07d116e 0x34a2236c46d0b42 0x12624abc02503ae 0x113c52a49778a52)))) (q (q (q (w 0x1ac09f80a6932f 0x268629e8a5c80d7 0xc824d9c553130d 0x17bc2e643219146) (w 0x9442fd89e48b9b 0x26342aa88b6937f 0x175c235879d06ea 0x17ec1d8498d919e)) (q (w 0xce41df49c188aa 0x11ac2a98a91094e 0x9161908244894f 0x2e6c38c8b510881) (w 0x5d44c8807b00fa 0x9e4086859d0b76 0x177c2db86d904fa 0x1cea0bac1790526))) (q (q (w 0x9644678a411746 0x5e45438305060e 0x12bc5cb42798526 0xc1e0078396860b) (w 0x1bca190c3e30905 0x2af21f1c50f0c76 0x4b42bf44418a86 0x1c4c07a89f69323)) (q (w 0x12ec30140f5864e 0x1ba44818d6b01ea 0x7fc60040f585ce 0x1bf437f8401056a) (w 0x256440e44bb85ba 0x25663db885f108a 0x35524efc46b099d 0x2b12245c9c70916))))) (q (q (q (q (w 0x329a297c6ff0a5e 0x3d437349e988ca 0xe42b28ce881eb 0xc9a4f8cbd319ce) (w 0x87438549f785ce 0xcc424349ff8e0e 0x201a198c71d08ce 0x32b2233c81500a2)) (q (w 0x12cc4bb48079a86 0x544e0497780da 0x128455749c1897a 0x27fc21844a194ba) (w 0x346a218c543142a 0xd14004802907fe 0x28260fc8254940b 0x29b2505c5a516f5))) (q (q (w 0x154c41f4a2b8702 0x164422a84c4945b 0x17bc5054a318b26 0xb541944a358322) (w 0x191c22986ca85ab 0x2fe05f84ec8653 0x191c36783ef0c51 0x127a51cc6830b4a)) (q (w 0x5ac3d74a3d898e 0x22ae53e88aa947f 0x2a520cbff1075 0x994033816b08ee) (w 0x9440dd406784ce 0x3dc403344778bde 0x22ac20089030c66 0x6cc649803880cf)))) (q (q (q (w 0x6c42e941b3831e 0x6dc4d141b18b92 0x6de09b85a50646 0x9924d1c18b02c5) (w 0x6de34c8039036e 0x174a521c4fd1075 0x16940db85c90366 0x1a5c0d882648367)) (q (w 0x22a20d8c5a50366 0x2a0d8c1b10692 0x99c02f81b11aba 0x6c6104817080bf) (w 0x12620d9ca670d75 0x163a0dbc06f0a56 0xd741d44349822a 0x167455b452b86fe))) (q (q (w 0x1f7c52e87f4948b 0x19f41858708949f 0x29a60ef82ba94ab 0x26420a3cdb3028d) (w 0x2efc41449918876 0x352536c817104e 0x33ac01c4a8395e2 0x14ba549c5650ace)) (q (w 0x383c296cc4b0a5a 0x2102297c5f30bf2 0x21dc7a745f389e6 0x18ba55bcf251d26) (w 0x1632561c62b084a 0x45e35f8597022e 0x1afe00485a91559 0xe24f5c42713d5)))))))) (q (q (q (q (q (q (q (w 0x10ac2b74aad8ace 0x1c4c3888f0d158b 0x2ab62b28aac9593 0x2ac637d8ab10df9) (w 0x23dc36385bf04cd 0x152c40145bf85ce 0x1b1e0348afa8a97 0x1bf2569c53f1759)) (q (w 0x2af229ac6ff0a6a 0x12f42cb4ae38aa6 0x2ab43894ae78286 0x27b2578c9b115d3) (w 0x22400549ed8066 0xe42b78efc8113 0x1bb62d386ec95f7 0x1ab601a80330d59))) (q (q (w 0x3ddc58ec46b1075 0x17ac49c81449647 0x1d7c42849398dce 0x2cc441b475f8fee) (w 0x17dc7aa84c29653 0x210a598c6e90dce 0x2cc44648b5191fa 0x120425d885b1516)) (q (w 0x1a444dd8afa9663 0x94c55883f90da2 0x1b9c2fc89b10df2 0x194465288c91272) (w 0x1b9c2f585f90ebe 0x17e422e8b310902 0x2ab47b0445d8dce 0x117424086e70bee)))) (q (q (q (w 0x2cc43898b311362 0x16fe2df88cc88bb 0xa0452b80050339 0x16fc22e46518506) (w 0x242c415445d8dce 0xee46a8445d88ba 0x16fe21186288773 0x2eca2f9c5f3106d)) (q (w 0x13c06846f98c82 0x89c15a82bd05c2 0x10ac78686a71a76 0x652027c7130e22) (w 0x1bfa023c9ad008e 0x11741fa86570416 0x15247bb43f58df6 0x118455b884310b6))) (q (q (w 0x11c0a280511b92 0x14f41418f768caf 0x219c230865717f2 0xfd402881591b92) (w 0x2fda1fac047028a 0xfd4230c00b08f6 0x32aa1fac047028a 0x118232bc02713b2)) (q (w 0x195c03883f510fe 0x1c622e8047028a 0x3a4a1fac5c10dcd 0x1bfc1058f4d1d1a) (w 0x56446f847d0df6 0x11c0a2805100e2 0x2fb43e5407188ba 0x24c44058843164e))))) (q (q (q (q (w 0x34e2230c8551036 0x2b540a245c196a6 0x117423046a7808e 0x240c02880710d4e) (w 0x2324023814511be 0x371455e407180e2 0x56442d880b0fee 0x1c428c804700a2)) (q (w 0x11f472182648d4f 0x144230447d88f6 0xcb40518d2e88c3 0xba437488d5040a) (w 0x1c429188a50d4e 0x1a9e10283248147 0x148c45282e911aa 0x170442d42e980e2))) (q (q (w 0x1b842cc824305ae 0x1440ac851905d2 0x117445282ed08fa 0x13ba0acc071008e) (w 0x3ac26185c503a2 0x3a4c37588771a42 0x5143708a6102b2 0xbb423e851908ba)) (q (w 0x5c0238071114a 0x17c423040a38146 0x146422e81450146 0x3774023807105d2) (w 0x11e03888a505da 0x2982038c8df0289 0x12c437540a3933e 0x144542415980e2)))) (q (q (q (w 0x2ec20e8c8df02b2 0x14468888431452 0x194c0e885fd00ca 0x1c646f8071008e) (w 0x5620e8c12b0af9 0x2eba038c0710bf2 0xb94191415980da 0x13dc307841a85af)) (q (w 0x20c441e886f1092 0xba6177826685cb 0x2f8a176c0731805 0x14441e441b8036) (w 0x15ec1638a9a88c3 0x274437b8379086a 0x13dc29f847d88d6 0x37c073857a8987))) (q (q (w 0xdac1af83508b83 0x17e650b873a8b8b 0x1b5c36c8ba315de 0x5d469a8d1500fe) (w 0x34bc4e346d78526 0x27fc04946eb9ac6 0x1d543c0837a8127 0x15e4597812f080e)) (q (w 0x101e596896b0af6 0x1bf23afc1071d69 0x373a3c0c9030802 0x11862bb853f08c2) (w 0x886140822115d1 0x219e0a184bd0b1d 0x3d9a43bc46311d9 0xa443eb48a59ba6)))))) (q (q (q (q (q (w 0x235652587ad0f8a 0x29a249cc05517dd 0x38a2074c0f301d2 0x2132079c70715b6) (w 0x34da4cfc83f0a7e 0x26b601b80330ade 0xd5e23284fb06ad 0x2ed2514c4f31bd9)) (q (w 0x140454a4b852e 0x1600280d08117 0x2a003c00701a1 0x134005404b8096) (w 0x17602e800a809b 0x25e2005c0c10015 0x11ec26f40c18d2a 0x11ee23a880681a3))) (q (q (w 0x190a26fc0c70dc9 0x96459246438b36 0x25e62a484ac900f 0x13a52bc6d91745) (w 0x1fc45b404f80a2 0x29863d786e0916f 0x2a162d385a91c3d 0x15ea307c60f17dd)) (q (w 0x1c22558c54f020a 0x2b6e3378ab78602 0x2ada4e6c3031399 0x2f7c3844afb8cfa) (w 0xf8c38d81c3164b 0x2e144b543e3993e 0x1642424b318a1e 0x360a5bdc51100b3)))) (q (q (q (w 0xa0c19288e9022a 0xb41df4b7f84a2 0x133c26689510172 0x85439b402d88ca) (w 0x23ec6ab4215882e 0x50c1954417955a 0x1b642d9827c91f7 0x15e02b81448b67)) (q (w 0x2e062998d611895 0x105a5c2cad50835 0x50c4744417988a 0x1564181870a972f) (w 0x2ebe2f78c629747 0x2faa1b9c67b06e5 0x2c62480c9010cf6 0x11ac2538af50002))) (q (q (w 0x2ec67398aac9633 0x2ece73d8119000d 0x2ece5d981190009 0x2ed62f6844b0d95) (w 0x1a2c365841d1335 0x2f065568714883b 0xc940a0824f0055 0x9925e9c8c7064e)) (q (w 0xa443f082811962 0x31fa5eac7cb0f6a 0x2f8e5af82811962 0x2fae3e582910f69) (w 0xdd478d8b1d0955 0xa0c5af804897db 0x3794196816d028e 0x2fde01482e3049e))))) (q (q (q (q (w 0x27b4168865117d9 0xa0c0398be317aa 0x17dc40d894910a2 0x37ec5f587e10dce) (w 0x1f2c3da829d10ae 0xb8c0998bf68ca3 0x215c6fd86510052 0x1f843da87cb053a)) (q (w 0x1ed414b880b17d6 0x2a543ce41338f96 0x2a840a2841f1192 0x252450088511036) (w 0x1f2c405829910ae 0x9b214bc1331bf6 0x2a5445f46519962 0x27b67a587a2917f))) (q (q (w 0x11fc141809f1d25 0x232455086c513da 0x22fa04fc9490dd2 0x106c4648949028a) (w 0x4cc6fd8a01013e 0x106e2ae8ca2813f 0x3784362c4bd1725 0x32b46f048bf8286)) (q (w 0x20ea4f6c6f709e2 0x32c423a828505da 0x2e8415f82e313da 0x1f2c14987e1198e) (w 0x352c42d8133052e 0xbb642c809f10ae 0x1bdc71184f1117d 0x3b3c60548bf9bf6)))) (q (q (q (w 0x214c4288f171a92 0x1bc45e2896b07d6 0xbb44158877117e 0xa5c18a813310b6) (w 0x27c42b8d4b1096 0x93c32842ed90b2 0x2761938325013a 0x50c3888ac50e25)) (q (w 0x19440298d588ca3 0xa5c4dd8dfb05da 0x27c42b82930fc2 0x20ea176c1330f96) (w 0x1bdc60184f11666 0x237442d46518c66 0x231c22383c10ca2 0x2944039809d057e))) (q (q (w 0xa040cb8ed50706 0x35f401c88c30506 0x37ec14b82ed1376 0x215c14987e10266) (w 0x27642c87cb013e 0x27e0158e531dd5 0x27a099cbf516de 0x39842af8b6f0786)) (q (w 0x13dc421409f889a 0x214c31e8738852f 0x1db40a887ca85db 0x1a6c44d89e10ec6) (w 0xe4442988510c7a 0x1f8425689d30726 0x2734188810d0afa 0x292435782ed020a))))))) (q (q (q (q (q (q (w 0x214a0a8c9ff0e16 0x14340a883918cee 0xe4e6e283ed0e0e 0x6ac1c98add02a1) (w 0x5466e2884313a2 0xbb21c9c2510d9d 0xe440d58af313a2 0x210c38589ff0e0e)) (q (w 0x13f430741ab9b8a 0x11de0b584768783 0x1b320dfc25b037d 0x194646180390492) (w 0xa0a3b1c9491491 0x1c9c328476d9832 0x231c19347279186 0x1c9c52484530276))) (q (q (w 0x130a45fc6331492 0x2bd406a8081058a 0x1bdc267874f0e6a 0x11ac2bd8101167a) (w 0x214c31e84f717fa 0x130e0288b1c8103 0x1cd62ea8c431a95 0x216a4f6caf11491)) (q (w 0x307440d89ed13d2 0x51441d88511492 0x27a63b18b5f1056 0x24ea579cdd912a5) (w 0xa0c4dd8a310232 0x2a9c16486f709e2 0x292454587f70276 0x214c31d863d0dc6)))) (q (q (q (w 0xfbc262858e8233 0x3a0c1a68087022a 0x137446b8e5313b6 0x156c08c80cb171e) (w 0x1c1c29e8b771b8a 0x4661c686e30e12 0x17440cc8bb50071 0x29242f686331186)) (q (w 0xd3671d885a8333 0x300c2788e591075 0x20ac49f835312d6 0x17b41a68305184e) (w 0x1a2c42d80731492 0x22400b8a510cba 0x17b44ae8199010e 0x2d920ccc9e11492))) (q (q (w 0x163c08a86a91c3e 0x20ac41d84af0a2a 0x11542f6846308d6 0x14f442d8dc51492) (w 0x11ac41d84ad00a2 0x215a1a6c0730956 0xdfc1a6493b9292 0xa0c0cc836b0702)) (q (w 0x8bc17641999036 0xbe42ad877d0632 0x1bc440587f7157a 0x35ca1a6ce4907da) (w 0x30543da85a71daa 0x1bbc04e829b09b2 0x20ea49fca490d1a 0x1cc73d8c03015a))))) (q (q (q (q (w 0x6442e884271ae6 0x16a436f8a490d1a 0x30341a640ad8b4e 0xdc056834d8f96) (w 0x2b64058857127e 0xd324aeca0f1075 0x216c4e680ad182a 0x24fc524868d006e)) (q (w 0x215a056c80b10ae 0x1a3432e81990232 0x1a2c42d88c30d1e 0x46652489491492) (w 0xbb21a6c9ff05d9 0x6442e843918722 0x2374524468f8bde 0xe144a480ac927f))) (q (q (w 0x305434785a71396 0xe3452486330bde 0x2b649f81190332 0x11ac28188ed05d9) (w 0x3b443da4a5187da 0x102c1cc882b001e 0xe662f4837110ee 0x20ac768892b0f69)) (q (w 0xbb464f80e101ca 0xfb4528883b0732 0x214a205c9cd02a2 0xe644ae463b8c76) (w 0x330c176439986e2 0xe644e6863b0816 0x3c396440b82a2 0x1c2411a821b0352)))) (q (q (q (w 0x8bc180831d0efa 0x5442bb89cd0816 0x2743b188570bd2 0x18ec40580ad0f96) (w 0x1bbc49f885b0332 0x1a3c2d389ca815b 0x86e2f78c1504a2 0x1ed45b981431449)) (q (w 0x8643fb81a9001e 0x2f7c3848aa70426 0x2b840fa871b10a6 0x27fc29e85531076) (w 0x18ec52485e902a2 0x26a017c02f062a 0xafc02a86f701c2 0x8be007826504d2))) (q (q (w 0x113421080650265 0x26ec01c8727013e 0x59441d822f0f6a 0x27fc570853d0aa6) (w 0x215c01785e902a2 0x24fc42d820f0ec6 0x2b410d809d0f96 0x29240cc838d0232)) (q (w 0x20aa017c6ef0c66 0x164c25984f1077a 0x300a11ac14302a6 0x157c41d83bd954a) (w 0x14c7718039046a 0x5444dd81430e4e 0x1bbc49f885b013a 0x6641c681190436)))))) (q (q (q (q (q (w 0x8d605686331492 0x8bc0b2823f14ed 0xbb400e82350f6a 0xc5431d86af0732) (w 0x216c04e8151005e 0x86c3e586ef127e 0x6641c68119015a 0x2f6a00ec6331492)) (q (w 0xe45888e85150a 0xdac28a8065013e 0x11ac256882b1076 0x1c2c20d810d08c6) (w 0x7407f855d0e4e 0x2743b1885702a2 0x24fc42d80ad0436 0x1bbc0cc838d0232))) (q (q (w 0x54200eca490c66 0x3a1c2298a4917a6 0x17b440d863302a2 0x1bbc52485ef013a) (w 0x2b66678842805f 0x161408cc4531dd1 0x20ec29e842f015a 0x18cc028899b1ce6)) (q (w 0x216a056ca490492 0x1fda017c0ad005e 0x18ec2a782ed1686 0x4ca056c8ef0e16) (w 0x3714226809f0842 0x1bdc06c89de813f 0x1c2c18882ed0a06 0x2f0442d8b7713fe)))) (q (q (q (w 0xbc00e87e10c76 0x292434684051076 0x18ec50a834c8267 0x2064c4808082a3) (w 0x206c41d801d0fc2 0x4cc4218a490bda 0x150c4cd885a8333 0x4cc42181990a7a)) (q (w 0x214a099c83b1492 0xc3c38481998cf2 0x1bdc15f83268437 0x4ec10d82ed0a06) (w 0x216c2a185571086 0x1f8431d853d1336 0x3fc41d8a49003a 0x8be01781330072))) (q (q (w 0xcf4208860b151d 0x1bdc06c84d1099e 0x1c1c1c882358a06 0x3fc41d863b13fe) (w 0x8bc01781330072 0x2f0404088428267 0x8bc099885b0d16 0xbc00e87e11076)) (q (w 0x20652485ed1036 0xf0c5fa89d11085 0x16a475f802b088e 0x255401c80d11c12) (w 0xb4444682b50196 0x18f433b873901a6 0x297418887f710a6 0x19431d87070e16))))) (q (q (q (q (w 0x14442d821b0c66 0x29242f7802f0102 0xe2068c01d0fc2 0x18cc03288c3013e) (w 0xbc040805110b6 0xbe068853d1492 0xc2412c82c90c19 0x14442d84e10fee)) (q (w 0x1942ad82ec80cb 0x86c31d802f01fe 0x1f84040805110b6 0xbe42980d1003a) (w 0x259c36783f90055 0xe42b78249039e 0x6ac286815080cb 0x20642d8dc51086))) (q (q (w 0x3514225839318dd 0xdc20280811036 0x223415a80c500ca 0x230c00e87e105a2) (w 0x18cc524802f0e4e 0x2ed440d406580a2 0x210c5dd80ac8103 0x1f843fb82590612)) (q (w 0x194447409f803a 0xbc393801d00a2 0x1942032c6331492 0x10bc66840ad883a) (w 0x20ec12486cf01a3 0x210c056885b00ca 0x230c319802f0e4e 0x6ac04041339492)))) (q (q (q (w 0x2b442d81330072 0x210c032883b09ee 0x292431988c30e4e 0x2b740a84065805e) (w 0x2062a184f713a2 0x2c5a056c01d0fc2 0x2c0422b83f91066 0x9443da86cf0106)) (q (w 0x2924319809d052a 0xbc377801d0fc2 0x27a099c065006a 0x15dc032813309c2) (w 0x15e2056c0ad1076 0x1b2c29e84f7085e 0x216c028899b1076 0xbc5248633015a))) (q (q (w 0x210c45f86ca815b 0xbc5248633015a 0x1b0c22982d4815b 0x38c17641338276) (w 0x20ac41d8bef0aae 0x93c37b8d231ca6 0x4cc2c986d509e2 0x1c243fb853d061e)) (q (w 0x18ec319888b0e0e 0x4ec524865d01fe 0x2b4524868b10b6 0x743f0802f00ca) (w 0x222c27087f6805f 0x743f080811076 0x1a2c42d865d00ca 0xbc4218a49015a))))))))) (q (q (q (q (q (q (q (q (w 0x27c27b8928805f 0x202c2bb828f1c92 0x19600e87e1005e 0x2ff42bd8a83099d) (w 0x7dc166853f08d6 0x14441d84f70dee 0xa84017880b0c76 0x244442d406580ca)) (q (w 0x202c00e87e100ca 0x27341764065805e 0x202c1b388ef0c76 0x1c240cc801d005e) (w 0x206017801d06ce 0x20204fced11075 0x1f8414783670efa 0x76017880b003a))) (q (q (w 0x292442189b11781 0x19400e885b0d16 0x76524893b1492 0x1b32017ce091c81) (w 0x39cc34984550c0a 0x2066918b6680cb 0x16c42987450d35 0x2fbc36e80e3007e)) (q (w 0x212c41d8bf108ca 0xa2c6f040ad803a 0x14442d801d0267 0x29247768091015a) (w 0x9244b086cc82a3 0x158c2af885b0072 0x7431980510042 0x66629e8a490dc6)))) (q (q (q (w 0x424208823505d9 0x1c2c4ff8b71099a 0x119427e863b0e0e 0x2440cc80ac8357) (w 0x2e5c52440ad82a2 0xe408e806a82a3 0x1b3412782490056 0x115422686050036)) (q (w 0x348a035c4b308a6 0x1974035859716de 0x1b8c42d81510e0e 0x14f4056882b0966) (w 0x18cc524801d0286 0x924474806480d7 0x74319806b155a 0x1960a18a490dc6))) (q (q (w 0x1ae12788c71909 0x20ac03280810052 0x2142032ca49015a 0xc341764081803a) (w 0xdcc52a87090a06 0x17ec41d881b0dee 0x1b4436a865d0042 0xb4422987f70e6a)) (q (w 0x18cc19282bf118e 0x20400e884b0c76 0x2924128885b0dc6 0x54622a8d0a815b) (w 0x1b540ccc45317a5 0x1ce20e7ca490c66 0xac01c80d301fe 0x34e0fa8453089a))))) (q (q (q (q (w 0x34c365865d1219 0x92453b81a902ee 0x18140e7822d049e 0x18ec319838d001e) (w 0x1943da8a490dc6 0x216c04089010f96 0x352c377809d1096 0x348c62440d3803a)) (q (w 0x20ac2318b7a839f 0x214a0faca49039e 0x20431d82ed1b4e 0x197401086ca8437) (w 0x1564384822f9076 0x8d637186330222 0x8d438381ab045d 0x73c41581f50436))) (q (q (w 0x1943da86e30c66 0x216c04089010f96 0x115400e8d4b1096 0x292405680d31036) (w 0x140c5a08312839f 0x20ec11a81770436 0x1c1c38485b712fa 0x2dbc36a865d0042)) (q (w 0x206c22a81cf049e 0x1f2c6a5890101a6 0x212c319885b015a 0x1b8c18a8081003a) (w 0x9440a840ad9492 0x2b64f680ac82a3 0x20402889951075 0x114c30f41cf8a7a)))) (q (q (q (w 0x292431986d103eb 0x216c383865d01a6 0x2b429e881b039e 0x206c0e780d304a2) (w 0x2c22069c0ad1492 0x12bc2cb8cf50282 0x20ec0d5882b1a46 0x1b2c5b782490042)) (q (w 0x216c383865d0da2 0x5c056853d0dc6 0x34c22a815100ca 0x2ec43198a49003a) (w 0x18cc05680d308aa 0xaa46c940659492 0x133c08080430e36 0x12a42e0857b0dba))) (q (q (w 0x13dc37b81f708d6 0x14441d80438a7e 0x74056c84b0c76 0x214a069c0651086) (w 0x3714040810193ea 0x34e03280d310b6 0x2a720d5c01d15e5 0x27a4421422f80a2)) (q (w 0x34c42b822f046b 0x8bc2a4885a845f 0x8be0698857046a 0x119427e884b1edd) (w 0x20ac00e81451076 0x274a11ac0d310ae 0x8bc040828300e6 0x8fc53d87e0847f)))))) (q (q (q (q (q (w 0x8fe0408375045e 0x11ac3da887d1075 0x204319879d047e 0x34c42b8235045e) (w 0x8bc479881a845f 0x8d406988571492 0x8be5d6808081a7 0x155417681770b71)) (q (w 0x20ec575822f0aa2 0x12c4007882b028a 0x1ed43e5809d02be 0x1bbc46489b50dd2) (w 0x74425863b1492 0xdd41c680d31016 0x14fc494422f8102 0x40442d42358a92))) (q (q (w 0x210c11a808100a2 0x304441d4101845e 0xdd411788430202 0xd9c5ff41018102) (w 0x259211fc0d3045f 0x204425890d039e 0x7408088570516 0x4cc42b41cf871a)) (q (w 0x216c1c6801d0202 0x7046bf4101839e 0x206c524801500da 0x3b5405541338202) (w 0x28bc1d9833f1232 0x540de8455097a 0x235c0998ee6839f 0x12bc2c7883b08ea)))) (q (q (q (w 0x1bdc41584f10a06 0x115429e82cd193e 0x2bec4fa854d1086 0x18ec04088530c7a) (w 0x206c52480d31016 0x72c2de41338202 0xbb45c3873d081e 0x264c18181330e36)) (q (w 0x376431e8c0b13ea 0x74425863b10a6 0x204069880b15f6 0x72e1818a128267) (w 0xdac2738a210751 0x197438385b50a7a 0x11d418f822d0d9e 0x140c07084af1076))) (q (q (w 0x327c37b882b09e2 0x2044258633059a 0x210c22a80d31016 0x40440d8a490356) (w 0x4cc6a586ef013a 0x197460342d5803a 0xc0c0828709063a 0x352c16a89010436)) (q (w 0x1bbc09987cb013a 0x20400e884b0c66 0x210c22a80d31016 0x40440d8a490356) (w 0x2e8c607821a820b 0x17ec480883b0f96 0x292408285d50042 0x206c040801d1096))))) (q (q (q (q (w 0x34c40586e30202 0x34c607880a8043 0x8442d80511076 0x11544d78ae8820b) (w 0x206c2fd802110b6 0x2d2a099ca490202 0x25c42a0857f196a 0x2924357829b025a)) (q (w 0x34c40581010c76 0x14441d84f7020a 0x10a0d5c02110b6 0x210c00e884b0c76) (w 0x216c028883b0266 0x2b442d40438042 0x2e82056c01d0042 0x2ab2099c6f7057e))) (q (q (w 0x4cc278858d1362 0x210c080881b08aa 0x8442d8a49015a 0x1ed41e0882b096e) (w 0x40440d8a490d5e 0x8442d80511076 0x155403c84a8815b 0x594132413388d6)) (q (w 0x233c09982ed1846 0x212c31d86f7057e 0x414028883b0102 0x10c6a5809d0f96) (w 0x1bbc010885b003a 0x4cc1764043815a 0x1634556820f119e 0x1154257804309e2)))) (q (q (q (w 0x18ec52481ab1086 0x20ec080881b0102 0x414010885b00a2 0xccc1ac4043815a) (w 0x8c3a7877f0216 0x120c24281f70e36 0x13f42328bf111ca 0x20ec08280431056)) (q (w 0x18ec010885b00a2 0x8608080d31016 0x29240808f6d1035 0x212010c02110ae) (w 0xa0c38987110856 0x17542f58e110087 0x1f845af86e711e6 0x8a41408b228103))) (q (q (w 0x1c44389853d155a 0x21637484bf00a2 0x69a056c66b0ce9 0x65204bc097180a) (w 0x17d447f41019b72 0x14fc2a48466820b 0x1cdc5ef8b78834f 0x2f3c38841ab9746)) (q (w 0x50c47d83270406 0xdc0c38a628407 0x382427184ec830f 0x11d437085711c6a) (w 0x8a679e88608437 0x86a16acdf31c35 0x31c4749421b9c8e 0x214432f885285db))))))) (q (q (q (q (q (q (w 0x1543d1433d90aa 0xd9e77b8b26869b 0x23344e384730d4d 0x306415b43739206) (w 0x386c13343918506 0x1e403a88848727 0x18bc21283d480f3 0x18424c43998c56)) (q (w 0x2fc466b8bee80c3 0x1e141df8d7087f3 0x10763cf80488817 0x1eec408894b0fcd) (w 0x10965448f748843 0x1076140841d0505 0x261c4284425884a 0x1ed2223ca89085f))) (q (q (w 0x2442124467953e 0x17c40a2841f08ce 0x2dda212cf350dce 0x2152233c85b028a) (w 0x1e6c42d8467085e 0x12fe6af814488cf 0x1b9c2f8844710a9 0x111e23384bf10b6)) (q (w 0xe6600485ad0731 0x26e06f80e30135 0x390206fcd7d1e09 0x3ec07b80bf07a6) (w 0x263c37d40bf914e 0x119c6a7853288cf 0x12fe2a28a2888cf 0x10ce21985410af1)))) (q (q (q (w 0x1f4a268c0cb056d 0xdea270c7eb0526 0xf742068359156a 0xdee19b84cd165a) (w 0x2b7a1eec24911f5 0x290c4154335866a 0x138e0448038881b 0x23c2299c4af1725)) (q (w 0x394a2a0c02b1a46 0x16ac1e982411cb6 0x1adc23482308483 0x153e2d28b208463) (w 0x35fa2abc35d092d 0x156e0368cc702de 0x156c2c2ca3f198d 0x1636005802a8ab7))) (q (q (w 0xdf22dcc52716e9 0xaa1bec443032a 0x75c06380bd0792 0x25143f040bd83be) (w 0x2fc43f944438f6a 0xa0a2dec7f10ffe 0xa9438545c18092 0x96c64345eb899e)) (q (w 0xf8406c87968beb 0x1bdc26684cf03ee 0x80a302c4f713f6 0x230c491420395e2) (w 0x250a306c9bb0c17 0x2b342ca463b8bc6 0x197e04187ca8ca3 0x197a33ac1430d89))))) (q (q (q (q (w 0x145c2c7465f9756 0x13cc242468f889e 0xb9c5ab469388ca 0x1a9e59f889a8d37) (w 0xc8a361cbc51a91 0x6a2362c2b5043e 0x8b456885e504ee 0xc8c3e187f10ffa)) (q (w 0xb443fb41a98d8a 0x216c52e870b0352 0x3b443f0865f0106 0x50c4d3800d0a7a) (w 0x158c01c83dd097a 0x6a438542778abe 0x2afc19141a994ba 0x87c32a46e38e0a))) (q (q (w 0x1fec2d28323045a 0x23d45a9865d0ff2 0x1e3c21e86e30e12 0x21dc59885e50e4a) (w 0x1f0c3f887fd139e 0x2ea116c20f0ffe 0x184415682b101b2 0x1b74015815503d2)) (q (w 0x128403487530ed2 0x23bc05487310062 0x222c087806980e6 0x9645578cd90612) (w 0x83c26481a9045a 0xe3442d88c70d8a 0x3bb476885770106 0x340a184bd0d1e)))) (q (q (q (w 0x1f8432f8033134e 0x9dc34788c712b6 0x222a006c4bd0286 0x2eec1848cd900d2) (w 0x132412c885b155e 0x10f420986a680d3 0x179439288830f1e 0x1ff464788771662)) (q (w 0x1ffc40087c30fe2 0x3fc268806980d2 0x136c48240bb918e 0x1941e88a370482) (w 0x13c401c86f30c66 0x36a415d40659ca6 0x6a613680a912aa 0x15403289631069))) (q (q (w 0x11242c784f10352 0x231c4ad80bb0072 0x15dc768868f1dda 0xe34041865f0fc2) (w 0x50c13b84bd001a 0x1a44e7885a801b 0x197c041838d001a 0x3bb476885770fc2)) (q (w 0x9dc34788c712b6 0x1fca006c4bd0286 0x3ca2032caaf1806 0x2cec12c82c9066a) (w 0x13f45f882fd12d6 0x21d441b88711002 0x196c41e40699082 0x2eec2a98a2d0e6e)))))) (q (q (q (q (q (w 0x2ee4e7825914ba 0x2ec3f98bef0ffd 0x2ffc41340bb90ee 0x2a402a80bb1652) (w 0x196034806500e6 0x1cc42c89390151 0x216c415883b1806 0x231c5d0800d0286)) (q (w 0x11fc5264069897a 0x2ee168874102e2 0x20dc41689f5105d 0x20c05d41a992c6) (w 0x2b9c2938029001a 0x2ee34d8069089e 0x8b66bb86c10655 0x1cc42d8aaf0fed))) (q (q (w 0x8b40d480550152 0xa43f0865f0bda 0x14f41f9840109e2 0x149c0a184bd0b2a) (w 0x1a6c034844f15ce 0x24620d4c0bb07ba 0xdfc2e185c702c6 0x58e13181e50d5a)) (q (w 0xd2c52f80091a35 0x15d405481630d06 0x1b2c1d487e313d6 0x36942ca80290352) (w 0xfcc20084bd0286 0x2ec5ab83dd15ce 0x3434d8069089e 0xc9c16880648153)))) (q (q (q (w 0xe3457385270152 0x12f40a187e10cbe 0x1a6c034844f001a 0x1b7c46581fc801b) (w 0x216c1b0849b093e 0x9a44928d9d185e 0x12dc03688811742 0xafc16885bc80cb)) (q (w 0x1a642d8a5d064a 0x1c9421c87891631 0x1fc4188866d0cc2 0x27fc52787fd0fe6) (w 0x2a652e870b0e0e 0x2c6c1bc8279080d 0x17cc41b88010177 0x2a43e9884f1082))) (q (q (w 0x19ca054c41f1512 0x209a0b1c84f0be6 0x31820d4c48517b2 0x1a4054874112aa) (w 0x1a65448091062a 0x10041f98e2d03f9 0xd8424d849f0dbe 0x22040328d9d10b6)) (q (w 0x952032c4b700da 0x2a403482d10c4e 0x24418a838d00ca 0x3454487e10106) (w 0x21740d4884280cb 0x9b4630805502c6 0x2a403481f90402 0xb8c0488315083e))))) (q (q (q (q (w 0xe3403282e31742 0x19600687e10106 0x1fcc3ff823f0de9 0xfcc7a4885b14ba) (w 0x126c24f86df0802 0x249415f88c706c2 0x1b44408ba104d2 0x2c52034c7e1096e)) (q (w 0x20e2054c9ff13a2 0x58e05488290782 0x1a4c45980d7020d 0x20d44268b7111da) (w 0x27fc1888163107e 0x107c544885d0e16 0x1fc45d487f482c7 0x297438f89f70fe6))) (q (q (w 0x7967ab85348353 0x24418a81a902c5 0x1a442d86af1512 0x343f08a8900ca) (w 0x324666883080cb 0x1544924069890a 0x19442d892f00d2 0x33346f54069801a)) (q (w 0x373c38540c98d3e 0x14243af416396a6 0x373c41888770a0a 0xf9421e41a99092) (w 0x21dc11886b50f16 0x333441487c91b2a 0xc3c18881a90cc2 0x13c4380863302c6)))) (q (q (q (w 0xc541c680c900d2 0xb9c3f0885b0122 0x20c032892f001a 0x1a6032892d10a6) (w 0x20d44e785490151 0x2f1c1ac40c99052 0x2fec615896b066e 0x43c56e87370ef2)) (q (w 0xfac1ac41639776 0x36ba0d4c483066a 0x2cc437b86f30826 0x2eec0b1884d10ee) (w 0x7e67a18163821e 0x2db2116c4f10192 0xcd4456407d80fa 0x8c643b89cf1776))) (q (q (w 0x96c441833112fd 0x231471a423f84ba 0x1c2429e83d10cba 0x83c18789ff0072) (w 0x96473a84d1047e 0xe3424383e90462 0x335443b89cf08c6 0xe3418a822d03f2)) (q (w 0x15cc1ad878683f3 0x351c15b8e351c12 0x246c73a84d11d32 0x7e441480c90a92) (w 0x7e618a838d045a 0xabc29e80b109d5 0x39d412c830914ba 0x9643ff420f89e2)))))))) (q (q (q (q (q (q (w 0x83c06486f702c6 0xafc46382d10796 0x7e618a838d03f2 0xafc16886f70ffd) (w 0x9b45ee87f6841f 0x9642428055041e 0xc5406481630db6 0x1d0c02d823e8193)) (q (w 0x244384867917be 0x16c198416384ba 0x1cdc44184ab0e86 0x14440b1830f04e6) (w 0x96c36d89cf0122 0x9cc254416384ba 0x83e36d854911fa 0x83c41481631099))) (q (q (w 0x58e43486db11da 0x1cec3c1807d0e41 0x118c2d1859b0e4a 0x2eec4e78bfb10ee) (w 0x2f7c0838e7c80fb 0x254c286850b0cee 0x20a441a8ccd0a92 0x58c5dd846d00fa)) (q (w 0x7e40648869139e 0xc541c6885b00d2 0x1f8432f80830122 0x2e82006c065001a) (w 0x194006847b05c6 0x13c415f8ea8801b 0x2e844638361093e 0x19603684b7124a)))) (q (q (q (w 0x25aa034c2d1064d 0x1f4441a827906f6 0x13c436e86f7107e 0x54c57382590a7a) (w 0xafc463844f0b7a 0x50c25e8069064e 0x19420f8083071a 0x2ec426407d80a2)) (q (w 0x107c41f87d1106a 0x1bdc4cf80bb90ba 0x20a2064c85d0b7a 0x8c54c877f0352) (w 0x6a20a9c4a90c7e 0x54a0b1c0230efe 0x2ec3798b3b0592 0x32412c885d083e))) (q (q (w 0x58c54b41538542 0x1bcc59d82c90c7e 0x9640648153133e 0x54e42e841f0542) (w 0x1bdc37982fd0d85 0x14442e8315152e 0x28220b1c051133e 0x4841d741a9843e)) (q (w 0xb4415a81a90646 0xb940a981630fee 0x54e028885d062a 0x93c003800504d5) (w 0x1a45138325026e 0x1a602882d1111a 0x15ec414860f1071 0x1c5429e87f70176))))) (q (q (q (q (w 0x4dc12480390d22 0x217419383250242 0x14406482bf0d5e 0x54c03483150122) (w 0x20c048838d00fa 0x1a63f0800d00ca 0x1a4173869b03c9 0x36006805100ca)) (q (w 0x1b5a032c11b1589 0xfcc1cc406986ea 0x74379407d98ba 0x2ee0d38808803b) (w 0x32642189111015 0xaa09bc20918ad 0x295c2fc415383aa 0x58e36c829302ea))) (q (q (w 0x32620d3ced50505 0x19ac79d41d583be 0x8ac05f802a83f3 0x32c15b8b8f0796) (w 0xaf40b084de817f 0x2c5a0b0c4750196 0x11d408e8ea7017e 0x2e3c76540bf82c2)) (q (w 0x1bca05fc0cb017e 0x83e27881618042 0x75c72d820b176d 0xf4c2d58b171a86) (w 0x137405f84751d62 0xcc06580bf0012 0x8b60738790817f 0x1d02118cc59056d)))) (q (q (q (w 0x8444a6423f82d6 0x226a108c6670d6e 0x1bcc07381eb07be 0x199c53285e10dea) (w 0x84447a81111106 0x1c1a108c9690bae 0x175c10886670812 0x9062d6862e8423)) (q (w 0xa643da85850f95 0x6143e542558536 0x9ce25b849e84d7 0x253a13bcd1d1085) (w 0x9e62f1890919ee 0x1afa158c73716b9 0x179c42442e58316 0x244a188c8190f92))) (q (q (w 0x350465643318b4e 0x14454a433580da 0xd2e46887e0866f 0x1a5c31843599076) (w 0xbb462787ae86b7 0xd6e2d2835a86f3 0x1eba1bdc0290a6d 0xd8461443998916)) (q (w 0x4ac09382168753 0xebe55e880c842f 0x29a148c291115d 0xba2053c1391a0e) (w 0x11fc2b842e981f2 0xf9633283b887bb 0x101e01b80330add 0x220a204ca7f1349)))))) (q (q (q (q (q (w 0x232463f44398cda 0x194388444f96be 0x196042888d0e26 0x1ba425a8c1b0c05) (w 0x17ec0e7446d8dce 0xe0422583b0839f 0x5436381588897 0x11ee76a828482b3)) (q (w 0x206a243c6df0931 0xcdc6e3448b9952 0x51423a8f1e866f 0x13460768bb28943) (w 0x1c5a26dc4611091 0x55c0ce44df880e 0x66e112819a8a13 0x220a0eac18903a9))) (q (q (w 0x2252286cba313fe 0x97c1dd83b7038a 0x14d636e86130c2a 0x313c2c381b110c9) (w 0x2ddc4b7453793ee 0x21442d87e10f6a 0x14dc428456f9192 0x15bc653852f011e)) (q (w 0x1ba4373841f1036 0x3cfc41d885b16be 0x216479a880b010a 0x107e25d8858811f) (w 0x21422e83671779 0x23c20f87f70a5a 0xb24553408f90b2 0x1eb41a387d68a5f)))) (q (q (q (w 0x15be24084468a6f 0x15ba2b9c2bf17b1 0x32bc401456f9eda 0x37a43fb45878fb2) (w 0x216c3f08481032a 0x206c21887e08b2b 0x141c37b86f303ee 0x165441d856f10b6)) (q (w 0x35c05c44319086 0x25ec40e40d7807a 0x111c42a87070cce 0x210c42d84810a0e) (w 0x3442164447866e 0x20ec2b683cf0706 0x16940cb8ed31daa 0x2b64141828101be))) (q (q (w 0x216c3a387070cba 0x111c21883371086 0x34622388df0902 0x133c08484110625) (w 0x1c2c38389ff099a 0x344240864a8213 0x13342cc8c9481a3 0x141c7b786f302c2)) (q (w 0x1c1c32e854308ca 0x210c068883b0a86 0x844fd40d190b6 0x10467ab8a6e879f) (w 0x25d2216cc691015 0x210c28388b50a0e 0x344028883b08ca 0x133c3a880b881a3))))) (q (q (q (w 0x2e62a988ed0a1a 0x10c63158d050da1 0x216c223cb771d35 0x2144a48481028a) (w 0x22c02444cf81a2 0x26d424084cf0506 0x22e01980d11192 0x337a08cc58b0231)) (q (w 0x92408c86d10c66 0x51441d808b0dd2 0x22e24080d11292 0xcc0458a2302c1) (w 0x12040a2883b09fa 0x1424140408b9292 0x26d44a484cf089e 0x164a045c08b01a2))) (q (q (w 0x17ac196853d0d92 0x1dec3fb814101f2 0xafc042885b14d2 0xa45e940eb81d6) (w 0x1fdc2a985ea8233 0x99c07581710e82 0x845f882bf0232 0x216c04586e719be)) (q (w 0x119446489b5010a 0x25240a2883b09fa 0x216a045c48101a2 0x344042848106fa) (w 0x3ac32e8b0a81d7 0x96406880850486 0x202c24081950fee 0xeb8fc2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2804229396314603143186),(2,981874339568910491),(3,981891931754954907),(5,873801142919995547),(6,905329640188616825),(8,213307940339721),(14,128658363621468),(16,15704498285),(17,224855228514332),(22,30146615845181663144001649294737274715635636731925),(23,66196437130213048246780052),(24,222656339492894),(33,17114595511),(34,10256813081834014621720),(35,139104932937947),(36,954855490852159639),(37,106663500800149),(38,116011497177237),(39,77078356133926475786576055),(40,2089179),(41,132504104591520),(43,136904634491033),(44,414377900465430553),(46,873787398689071253),(47,8671010152272901775513),(48,66498890031626629506416793),(49,8633923006042031358114),(50,140204444229819),(51,1067480119575584937),(52,544992184660058153),(53,8892344065607301701785),(56,1121524965176991913),(60,2877989338365145849879),(62,71335294322393141763981475),(64,1121528814071619638),(65,110513871986841),(66,17114800353),(68,873798943896756375),(69,136905371918421),(71,16711950460),(73,4686035998008270299200),(75,55312820688220437656838164),(76,283757564930498568),(77,274750365541539848),(78,1135035760232996921),(79,123709353566298),(81,127008828465340),(83,557138306830746684840423358600),(84,314474552489441286232543051800),(86,1765473183786131486),(92,2576093828137078608838648072994834),(93,123158187991104),(94,8670884048183659585691),(95,120410818961567),(96,1148547663124029642),(97,12684599404),(99,873801142920011931),(100,123158188253239),(102,1769956439361036347),(103,1080990367828877417),(104,136904231067733),(105,128655813484653),(106,1270046982970499095),(107,1270046982769172501),(109,8855301948775836131449),(110,382841706615603229),(111,127007418933401),(116,1058448727709327517),(117,616565172294936451564220424277),(121,8855473088860479545438),(122,77078356174462170967842984),(128,136904366055611),(129,252231819058225183),(130,8781690634857973473449),(131,23576414872910430543773720),(132,314465183129858315822903541814),(133,698225990808482368784529850389),(135,571987942693027871),(139,72846599224911063942889631),(146,18611159567476680676047782345984671769),(152,5841571669986556092340422500909080),(153,6107160601),(154,16980467931),(155,15906472109),(162,136904634491092),(163,123156108132504),(164,1008911882332151963),(165,65300617398360823012605413912740085788),(166,9408816864274932793496),(168,8892393616748611903657),(169,1058458074095050908),(172,554663938721336888493671260313),(173,18777536198219979175987012532118757404),(175,126457260343401),(176,15704498268),(177,36573806518520964456980510),(180,65300617415692588431352427145876406302),(186,544996034964021289),(189,508963939410108451),(190,495453140528062499),(191,481942341645951023),(192,255045571884759093871313739806),(194,4464621008333893500969),(195,68311208678732970272776350),(201,116560850280600),(202,136903896236219),(204,132506252353729),(205,100067035119783),(207,12550774953),(208,1144046262452437174),(211,106664910143641),(212,131953275003048),(213,14352138905328686735406),(214,9371810782835945480300),(216,130303403532450),(217,7084306391171655860304),(219,1013428677710069917),(222,1044935730206630024),(223,58829375463459),(224,1085495065156329608),(225,314474552046647362073450242092),(229,69825498456095),(230,441402796966109239),(231,8892344063957363138713),(232,436900846270685213),(233,116560850542744),(234,8670811988390464225443),(236,8855446067261507567676),(237,1058459173606678686),(242,76472823213871597132152985),(246,562984042241605677),(248,508967238012370989),(250,1085491219281748137),(252,4169450606599632068655),(253,918837139931873428),(254,8855491099960185708638),(257,1148541612990988441),(262,1085496715363328169),(263,15705284733),(264,38388007003780588252258407),(266,1751961284318208030),(267,2292184664363884575917228920676385),(269,1058466873409708219),(272,140202833535153),(273,130306960367764),(276,9372081028507380973679),(277,129205166956698),(278,29017651170518961222033452),(279,105565331120219),(280,13691740314),(282,794719),(286,22971951976621062603735068),(287,106115422822563),(288,1062978718233084067),(289,1144019870952112191),(290,139103993340091),(291,9298240000219713241181),(293,123151544180821),(298,959382727227351097),(299,8634085149369223168093),(309,6198651006448090726460),(313,8117526769666905809044),(314,37783396483986387867541559),(315,1008889885723689025),(316,20106865615956433621534990376504926236),(323,131405465444510),(325,126457259958377),(328,3800308532600990146585),(331,123153691680859),(344,29017208394613598349279262),(359,2804193363119000879132),(362,959378883836649621),(363,106114684551325),(370,1044962120566120611),(372,16980353181),(373,309508586679025420711510655004),(374,127007888916648),(376,1135019818925662394),(382,68727060734029),(386,72846340934458636645220488),(387,18611301549295666284192799434626809881),(392,8855446071659553693792),(393,23576414949485369715179550),(395,572025878663045185),(400,3579091739247865643085),(404,8892402629447505420493),(407,12175729348854992699467),(408,8523341629039725543619),(410,990909029500133529),(411,1835103),(413,12027736557651680100423),(414,131957100691567),(416,13624737989),(419,53332421304345),(420,68010268698602297355395223),(421,100065759469659),(422,11275616277),(423,1121528264047263912),(427,50033483948105),(428,119858982486113),(429,1058472919918264490),(435,16108044399),(438,6308831299),(441,16980287681),(444,127007888695464),(445,1135030266232520877),(451,105561236906039),(453,918840438198337684),(456,103366643867800),(457,117111009018018),(458,468421095658692678),(459,2271887396154256138207128837144584),(460,139103053717715),(461,617050328923709508),(463,7822257256849300242490),(465,10625756950164750401559),(466,12550774932),(468,71334925383005320374730953),(470,4612100390829087473691),(471,8486367034860683116603),(476,32342123319908009335046172),(478,12281962587),(480,563011532180070424),(487,128651249852507),(494,129207247732899),(497,314474552858335627613573578782),(498,279808000518003348661374009372),(506,1121523316043473046),(507,9298113881829974696000),(508,8389353557),(510,1144046262184001718),(515,15034212527),(516,18777536198219978105940732323211493404),(517,7890166852870213050042148180213786),(518,119860995530845),(520,72846562340430664326193305),(521,8389304349),(523,17114652897),(525,8523497503),(526,116560514842776),(527,1532028),(528,8855301946574799503419),(530,1144051208778490024),(534,105563317608481),(535,126452360945758),(536,4888650045274046758087782221332648),(537,508960090381574223),(538,436900847008981065),(540,14462819373070820950046),(543,130857655820451),(544,572010485097439291),(545,100065759346758),(547,119859653820543),(549,72846340961481884079562888),(556,131955422748872),(557,105565331071033),(558,16980582641),(559,8265006138417130242111),(560,131948912320607),(563,139103993241787),(564,4169459615997977313359),(566,9408961005856254238888),(567,6308405267),(568,218259165700130),(569,15906611389),(571,8892371081156141301923),(572,136355549610089),(573,873798944165216409),(574,20771155060631400763291955728577126424),(575,119860996235427),(579,1022438076189417620),(581,109959686447195),(583,136350717059177),(585,8486367065098930667583),(592,9187537021078324306088),(593,373837805493084198),(595,54833230954618237788357117338695614482),(605,2072763),(607,436899197338787871),(608,116556621914203),(609,2089043),(616,119859452272791),(619,136355549347945),(620,1044962121035882659),(621,131956428636255),(622,1053945128820162714),(623,140203706286255),(624,9371765736944067092537),(625,7600932357313037353111),(626,8892402629447102455981),(644,1035923583082487973),(646,14462819362624118571073),(661,70126220906305177406480579),(662,16980467937),(663,314474551788383930695167729708),(665,8892344074404737130656),(666,2231332483792551035176003374907410),(667,7084369463006043267136),(672,68010047306144916444643484),(675,53331817521184),(677,7379562404181669642273),(678,314474552489445781036144640044),(679,1058472919313989790),(683,8117540287063797604547),(685,123709353697433),(688,7084306412612870471737),(692,279808000517944802415974006812),(693,127008828096660),(696,15772303523),(697,56521967976878383641018429),(704,7822284278447064465472),(706,117112149713049),(707,60453375350180720883228744),(710,7527145383217088184475),(719,14647178710371409477650),(727,557139516568416716589156761752),(729,3800475174583698645014),(732,8892344072205713907872),(735,8781713157805590700239),(736,954863737592103064),(738,68312168067070583887126599),(741,105564391546937),(742,8892389116447317893286),(743,6862873376651932524582),(749,8855491124150112944236),(752,495455339820146730),(762,218257487749171),(770,37783064411064565773328466),(773,72846340961487381234901150),(774,72846340961487381234901145),(781,1013420428419637401),(783,132504842936489),(784,837765199813763220),(785,1076489518793056410),(786,9298023806544864845878),(797,4464621033075992436809),(801,486447590541058127),(806,14228111443),(808,557138307347395146437201494175),(809,138554573168874),(811,1139542662825345181),(813,1747465382480486459),(824,16980345036),(826,8892344074403931758745),(831,33854018603831621241389086),(832,38085258972482823352860702),(834,17114734827),(836,8892389100502520152220),(841,53332421550100),(846,7315562573),(847,123159530176595),(848,8892402629447505428653),(849,1071984270166769703),(850,571992890495352857),(852,8892375605648972603550),(853,1044962122311262411),(856,626464154967945343848308785208),(860,9371810782835945480253),(882,1053945128014831770),(885,139103053717652),(886,1044962120767660190),(892,38388006967746843094941741),(902,69826370871327),(908,213859441066002),(909,213310356422684),(910,216058464321554),(912,218257487577106),(913,220457182003228),(914,224855362748446),(915,72846488539946320928448670),(917,27203708975719462916685852),(919,217708402933788),(921,222656205258780),(923,213860246470686),(924,2878034374362090684444),(925,217708537167902),(927,3219749),(928,12953542820),(930,3252501),(931,1040448074437427352),(932,188188649182078800251909742610),(933,3219787),(934,153387106943006),(936,3219739),(939,140203773485214),(941,3318049),(942,3252517),(944,30830043577578349324943378),(947,1067470223366914235),(949,74961665948361060815274180),(950,12282192024),(953,16980476129),(954,69825297129527),(955,1071985919098699949),(958,562985691710423069),(960,139101979812028),(970,4169256927623446454313),(971,4132561623149539852316),(972,9372081013107238641757),(976,136904701550793),(977,11275616404),(978,127008828465320),(983,14295916706),(1006,572008834085085209),(1027,571989592027619353),(1040,9298167936026592124982),(1061,15705358435),(1070,1135030266031145053),(1075,68010268698597898839400601),(1078,1053968769528283263),(1081,14227652630),(1083,8523522127),(1084,136355549855849),(1085,864791195288543289),(1087,11342733460),(1088,117110941900953),(1089,215509513912350),(1091,31132717844420014532444178),(1092,1040445327000658083),(1094,12953542810),(1096,139104127639708),(1097,33852911673072115048103966),(1099,8707921675710759395486),(1100,8265006138417130700896),(1101,216059135492124),(1102,8670969634171584471212),(1103,1071985919098577066),(1104,139101912670395),(1105,1139541013624758459),(1106,9372081028506978320487),(1107,14698569890),(1108,15772475602),(1109,117111680147625),(1112,70727768735069863544283186),(1115,279805884750186520928183574551),(1116,8634085138375918829601),(1117,16980222155),(1118,12617998504),(1120,1085496718316355754),(1121,132507192058014),(1122,1071985917487964323),(1123,13691789501),(1124,16711950489),(1126,16980476097),(1127,6912958543),(1129,68725987041340),(1130,864791195288797241),(1132,1085473625686220960),(1133,69825498669118),(1134,17114734823),(1135,16711999657),(1136,8117540287063797637315),(1137,129207784612002),(1138,68725651284027),(1139,16980074650),(1141,8523751503),(1142,8523497551),(1146,69826572509246),(1147,139104396091548),(1148,69825498570784),(1150,8523620414),(1152,572014334193713231),(1153,16980345025),(1155,53332488708122),(1156,508960090515644448),(1157,16980517077),(1158,495453140528414793),(1159,72542412185389879429365798),(1162,2089050),(1163,1071984267951423590),(1164,106663500783765),(1165,69825498406967),(1166,53332488708128),(1167,69823804902848700724215863),(1168,132504104698025),(1171,8892344075503443116185),(1172,1032282),(1173,2693476858882863341588),(1176,131954818482281),(1177,8671010170415783207082),(1178,1085495069048692899),(1179,8560329682332281020552),(1182,11208515732),(1184,32342123319906909152313362),(1185,4169459615997977436233),(1187,12175328522440708546626),(1188,16712081639),(1189,35738087776281),(1192,6693504686254801415542853827993619),(1193,8523726945),(1194,11476992165),(1195,9335124487216131694765),(1196,594280740356652521646208041025),(1199,1071983718196240547),(1201,6174711828),(1204,69826572542046),(1205,6174711876),(1206,4169459615997977174057),(1207,51682549882905),(1208,436900847075991577),(1209,279805884750127966435708051464),(1211,1139534415078768793),(1212,69825498497046),(1213,508960090515800137),(1216,70126220865768382243831944),(1217,508965588745117766),(1218,1013427024885391496),(1219,69826572509278),(1220,51683153862681),(1221,139654083698785),(1222,36574175471423985191239735),(1224,4169401060404647960601),(1225,69826370871355),(1226,56631157809225),(1227,68010047306142167665787016),(1228,8781695141208057520291),(1230,8855491103258720591966),(1232,122604069806135),(1233,8523413669039429681315),(1234,4169450606598088564777),(1236,106664910143637),(1237,128656686538949),(1238,140203504959663),(1240,17114734767),(1241,69826572509275),(1242,16712081577),(1243,292766415130648614),(1244,8633941019887496151101),(1245,12282224793),(1246,69825498456123),(1247,8892402623947866644649),(1248,8892344063958369771673),(1249,4685909893919564898329),(1250,139103322218668),(1251,139103053717676),(1252,1076488965346123938),(1254,8523358239),(1255,8523276319),(1256,68725987065885),(1257,56631157661718),(1258,9372026982012914884704),(1259,128657827389637),(1260,131957302050973),(1261,127005875265686),(1262,864793395251372126),(1264,15503646889),(1265,12282282007),(1266,8892402627797768020144),(1267,103365100150937),(1271,123156108107928),(1272,17114685665),(1273,129205234262179),(1274,69826169856094),(1276,9372026958920352137279),(1277,68726725288027),(1278,103366643736739),(1279,8523595823),(1280,136905372541081),(1281,136902687924377),(1282,8670893063630996660410),(1283,1085498367650930864),(1285,1085496718383702182),(1286,6308978758),(1287,8523571270),(1288,113263322398919),(1291,499930348655099951),(1292,1067481766225600674),(1293,129205234262189),(1294,132507057873052),(1295,1058458075168858268),(1297,132507192090782),(1301,8892402627248079364297),(1304,614091105568215151004823584920),(1305,614086269754247216448298090689),(1306,1085496718316200105),(1308,8892389116999288594608),(1309,128654538793125),(1310,614085967448973804700899147924),(1312,14630772798),(1314,56630956286002),(1315,123159933067357),(1317,34155991619637124090069017),(1321,65289853509024612403929224),(1322,69825901060143),(1324,15772328131),(1325,571989591960395801),(1326,69825297080375),(1327,126458804101314),(1328,15168348322),(1331,105564391481393),(1332,1058449279075770522),(1333,8338932739496235008195),(1334,67707889633708450897428564),(1335,8892402629447102578844),(1336,8892402629444485013660),(1337,46734747664413),(1338,1071985917353828522),(1339,4464440855001540362265),(1340,819747501359702073),(1341,51681744576537),(1342,14295769245),(1344,463922443565129759),(1347,279255616248537126),(1348,139653010899039),(1349,105565599555647),(1350,6308978710),(1352,1906771832616264286537480967405586),(1353,1148541615004377257),(1357,22971951954095916701679640),(1360,16711852185),(1361,27505866598602031528951835),(1362,1499159),(1363,38386272807148185243189276),(1364,4685981958660092715049),(1365,76775644991607210157211760),(1367,571989592027619350),(1368,69825498677279),(1369,4685954937063872061481),(1371,69826370871343),(1372,58829979541554),(1373,109962438058089),(1374,69825297129531),(1376,1085496718383702214),(1377,1062978719843999914),(1378,131406673731742),(1379,3837283095438514528281),(1380,1148549862080168160),(1381,31434764786843090300485657),(1383,756688303973269527),(1384,6308929558),(1385,463924094040711241),(1386,136904701452441),(1387,8855491103255029473344),(1388,131957099847791),(1389,69826572197935),(1390,69825498677327),(1393,69825095802939),(1394,102266125508775),(1398,8523669583),(1399,7449755727),(1400,17114734817),(1403,21104029974469335514477812982061695000),(1404,8892393620597372362925),(1405,69825901109295),(1406,4464548950739855573017),(1407,1008916276217372744),(1408,123159329726664),(1409,38388006895683750760767516),(1410,986394981894971547),(1411,38387859384773308255117337),(1414,3800308534800416170025),(1415,12282355875),(1417,53332622811168),(1421,3579091738697908314141),(1423,131407411994782),(1426,1751970081216643102),(1427,139654084771951),(1429,594281344819634415148780257416),(1430,6308929606),(1431,6308798531),(1432,8389304397),(1434,50583642480708),(1435,4095645589514247020552),(1436,68727060570157),(1437,68727060521005),(1440,68725651234845),(1441,68725986779165),(1442,68727060832333),(1443,1747465382480584763),(1444,495453140528382022),(1446,29017208394613598349262876),(1447,58830784970802),(1448,15033425982),(1449,69826572542014),(1450,139103322153148),(1451,123708011675801),(1452,69826572173359),(1453,69826572148783),(1455,16711950549),(1456,1144046262452797534),(1457,13624737991),(1460,4169256928723025199151),(1461,572025879736836155),(1463,8892402629995650359469),(1464,423388948615307290),(1466,8892344074404938490016),(1467,14630772831),(1470,69825901322319),(1471,8892339555959689257112),(1472,16980467925),(1473,1765463286167887918),(1474,9187518997331482837145),(1476,68010194893607204887429272),(1477,117570913942362951726284822),(1478,4611978783192714027033),(1479,12550774938),(1480,121508585619613),(1482,127007418933406),(1483,1085491218207809689),(1484,16980213949),(1485,3800349060048760324114),(1486,463915846495297561),(1487,138554371817629),(1488,14295728281),(1489,69825095802911),(1490,1008928924963709084),(1491,8892402629995650212011),(1493,100063678767145),(1495,8892402629997193863337),(1497,119857237680279),(1500,1062978720179380399),(1501,571987942693027887),(1503,508960090381574217),(1505,69826572460111),(1506,5704753181),(1507,5704917069),(1508,69826572312638),(1509,50583642480660),(1510,69825498406943),(1512,12953542826),(1513,132506252312769),(1515,6936817996528330956882),(1518,103366643744933),(1519,1751970081485447198),(1520,14832083004),(1522,69824491937865),(1523,129205167055002),(1524,71335294362929935181734050),(1527,68725584338964),(1528,68725584339004),(1529,139100771614868),(1533,6577365042),(1534,6510305302),(1535,8523571262),(1537,8523571222),(1540,8892402629997260054577),(1541,69826169856062),(1544,6510305350),(1545,56631359135817),(1547,69826572542043),(1548,10403119255),(1549,17114685671),(1553,31435871780643095672332324),(1554,5503574038),(1558,1071985919434211494),(1561,8523726939),(1562,130305551278274),(1563,34155032438498081972142108),(1564,116562393858200),(1565,69518842717293552163242025),(1566,4132561623149070090268),(1568,4686035994707789045816),(1571,139650460467310),(1572,8892344075504718618825),(1573,16980467932),(1575,15503646883),(1578,69826572066863),(1580,13691756731),(1581,13691740324),(1583,954870333856481429),(1584,16980074666),(1585,8892402629997260972201),(1589,70126184012814281074090120),(1590,127008828465301),(1593,1035888394414866470),(1595,68726725288021),(1596,71032472495104737959846050),(1597,2398355985748245864473),(1598,490928097672495149),(1602,1013416031648350361),(1604,68726725025851),(1605,69825901084719),(1606,69826370789423),(1607,69826572116015),(1609,869298093987979417),(1611,589330491430234693269357027410),(1613,562996688169050185),(1614,562985691307679776),(1615,68725181521949),(1616,51682549948447),(1618,16980517084),(1620,69825901322313),(1622,990909030104375449),(1624,94569275646117),(1625,59929893904416),(1628,12282306723),(1629,117110606168217),(1630,8781713157805590405283),(1632,139104060407995),(1634,3837197517698202148902),(1635,14295531673),(1636,69825901371471),(1638,69826572542049),(1641,563003285842698299),(1644,571989592027619366),(1645,12617867432),(1646,1148547113099509926),(1647,68726725238869),(1652,140203504943311),(1653,12282355881),(1654,102263104979009),(1658,72846082657525255842046111),(1662,2576143350272859847990536810676254),(1663,1080992568865448030),(1664,8781695141208057634991),(1665,1044962118485696648),(1670,864779649745617045),(1671,1135039063197196380),(1673,932356736383549611),(1676,16980467802),(1677,71335294344902343740719266),(1678,684600475983249473),(1679,139653682086112),(1681,123709890928812),(1682,68010194880097506322563220),(1683,1148539963388158127),(1685,12617752729),(1688,9298154414233064259749),(1689,122608030015637),(1692,8634085138378200703082),(1693,1148531166959354006),(1694,2089055),(1695,1008922877649961085),(1697,121510733455532),(1700,4021732516828828614684),(1701,126455112474729),(1702,38387527320874626991898654),(1705,117110606168221),(1709,69826572410959),(1710,12617851043),(1711,16711999689),(1713,16980476117),(1714,105561639993403),(1716,139103993028781),(1717,1121528264047001753),(1719,8781708641010212880551),(1721,127005875314838),(1722,5704826902),(1723,71939794188730202393526444),(1724,72846562344937562890952873),(1725,846771299221258388),(1726,15503646895),(1730,129206911778965),(1731,103912238227547),(1732,72846562326909969168187560),(1734,9371954865034578108441),(1736,8117526774614708134039),(1741,103365704229012),(1743,574472490285780533497394913416),(1744,8892371081156141301896),(1745,106114617516192),(1747,481942341645885481),(1748,12215083159),(1749,102815747006615),(1752,4021755034826965467164),(1757,1139540462862434491),(1758,123159530414173),(1762,15033426015),(1764,15503868067),(1766,1080990367828803655),(1768,1035951068121186399),(1769,1144052858850607199),(1770,8855301946572114747451),(1771,17047609406),(1772,128658296529007),(1773,1144042963649167542),(1774,12617883817),(1776,1053968770064703592),(1779,1085473625686270112),(1780,123153825620023),(1783,8892393622246639665310),(1787,1080990369439539262),(1788,139653682085982),(1789,138554573144173),(1790,8486322012608304758866),(1791,8855256880339271532603),(1793,8338770589565932830883),(1795,131957099831356),(1796,986394983572717723),(1797,8117553791814291906722),(1800,1144042963649233000),(1801,1008908579635978298),(1802,131957100355709),(1803,17046552670),(1804,9371981919625543467102),(1805,117111008805013),(1806,8117540287063797547170),(1808,8855491124150650011712),(1809,123159530414140),(1811,112163139387540),(1813,100065759666233),(1815,8264979084377934274623),(1817,68726725288013),(1819,112162736734356),(1820,1008911882130546798),(1821,15033426030),(1822,11879686292),(1824,7748506298356499398804),(1827,15772377283),(1828,105565599539292),(1830,117111008854178),(1834,4464575970687882510377),(1835,8486511150049094524990),(1838,8707709976289488486569),(1839,14227636244),(1842,1080992568865448047),(1843,105565600006207),(1846,58035302102285563032125462),(1848,8634112159975964926046),(1850,9298167936026860560442),(1851,8633941019887630368831),(1853,106663500800151),(1855,4612194985665601798192),(1856,128658296528990),(1858,127005875363990),(1860,1085480772847411358),(1861,1013430876733325465),(1864,1058463024514875541),(1866,113811936993429),(1869,105565331120222),(1870,103366643802285),(1871,7822239208911122407465),(1874,9187491980684071444640),(1876,16912187452),(1881,72846562344924368483131548),(1884,123153826062439),(1885,56630553681942),(1889,8670987630974753603747),(1894,1080992568865447998),(1897,15168397474),(1898,873798943896707223),(1903,756688308402659385),(1907,105563922063512),(1909,8302034753246813757597),(1911,16711852233),(1912,105565599539308),(1913,130305014317181),(1922,113261980008601),(1923,105561505374267),(1930,1085491219281748157),(1931,139653682085999),(1932,9372067518258524004582),(1935,129206710624424),(1936,131956428759143),(1941,123157517164603),(1943,8670929096825860751524),(1947,105565599555694),(1948,139654083764327),(1949,4169459615997977174063),(1951,16980336833),(1952,18777576763039185889032050067512737820),(1960,69826169856097),(1961,153824911901540238392472745097629421240338),(1962,16980517089),(1963,12953297049),(1965,8302034753246343717017),(1967,16711753897),(1968,1121519466746282136),(1970,138554573168797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fdc0758ad91ac9 0x22c240885b032a 0x216c22380d1010a 0x9ea075c0d1010a) (w 0x313c769403b8076 0x29040758481028a 0x466068808510b6 0x3440428c0310b5)) (q (w 0x20ec0ca8a8a84f7 0x464141807304f6 0x344042885b0902 0xa941d640eb81d6) (w 0x2dc42668bf117fe 0x216c41d8b77081a 0x118c18a8481010a 0x1d1c3f0411981a2))) (q (q (w 0x237c3fb87cb14b6 0x1ed408c8145032a 0x2324240808510b6 0x1be2075c0d101d6) (w 0xfe441d41198472 0x337a13dc481028a 0x9ec2d282a58042 0x1241fa432d81d6)) (q (w 0x20ec0ca80710342 0x9ec2d285a9065a 0x22c06880850902 0x12606888c901d6) (w 0x16a42d389190ad5 0x22e3558a1080e3 0x3463da88070fc1 0x20aa075cb9d10a1)))) (q (q (q (w 0x13ec26641958092 0xa74565427b876e 0xae660c82b8865b 0x15821bec1f71879) (w 0x1d4406b43ad9dbe 0x1bdc5818db087eb 0xfe64e885790de6 0x220a206c4f712f5)) (q (w 0x14d2223caef0cca 0x2a2227c6dd04c2 0x2b7418940a99562 0x1ebc70e44cf9562) (w 0xd2608e834889f7 0x14d64768b310e71 0xb3a234caef08d1 0x56419a456181c6))) (q (q (w 0xcd60418159896e 0x15ae5ad87370cb5 0x12cc2dc88c71741 0x238427d456d8286) (w 0x162e65c856f8f5e 0xa022cac8ab0a4e 0x9a42b7815782ae 0x51c08a82828b73)) (q (w 0x103c39541158646 0x185430b85a107be 0xf14689858c828f 0x7740eb80bd0072) (w 0x27d40888312817b 0x166c4808ab31816 0xaf2189c5df1b4e 0xf1615a832389a2))))) (q (q (q (q (w 0x2d242568669116d 0x13ea1efc36d06ea 0xe5a207c7af0aae 0xdd4008c7370022) (w 0x24340c085ba872f 0x60633388eb06ea 0x1de09180770129 0x1204ac11b0dc9)) (q (w 0x27cc115811b01da 0x134603989da895b 0x13ee31e82c70de9 0x322a2abc2d104cd) (w 0x16cc255430f861e 0xadc5d982828b1b 0xfc01d459b9a56 0xfe6598e328077))) (q (q (w 0x16f64e88b130e35 0x33722e3c5ad1979 0x199479d45df82e6 0x13e22e804e8bcb) (w 0x14322f3c19510b1 0x2ffc42d45eb96fa 0x17e6279882a8be7 0x2d7c301c4bb0bcd)) (q (w 0x191c62c87668c1f 0x13dc5508d1c8c23 0x180c544880b1086 0x422313c60f1076) (w 0x216c13782a108d6 0x2a2442184f7062a 0x426313860f1076 0x1863d784b900c1)))) (q (q (q (w 0x27f2084c109083d 0x576140815d0646 0x272426f43238506 0x107e15e8b8f09ba) (w 0x39ec60c83451b21 0x298414187af083e 0x42404286030646 0xd143d78f1e868b)) (q (w 0x36ac141441f8c06 0x107c21f81df0eae 0x78a1a2c109068a 0xa24112819d1152) (w 0xad415b80ef1766 0x67445484dc83c7 0xa0c5d982bd044a 0xdec0f180fb0502))) (q (q (w 0x1ebc1a28109010a 0xe207dc6030646 0x10ac04a82df1d3a 0x1c4438989c708ce) (w 0x180c1a2832301f6 0x119c02740958212 0x42404a89e10c06 0xafc52386f6809f)) (q (w 0x21452c8e7b056e 0x25414186031972 0x13e02788590212 0x2ecc01280ed00c5) (w 0xa0c027806389ba 0x13e04a8ceb1972 0xa0c26e80571831 0x33ac02789e11972)))))) (q (q (q (q (q (w 0x2540af8e10812b 0x137204ac04f00a2 0x16a42d38e091afa 0x180c23a86e1012a) (w 0x2563018eef009e 0x15c428e8c791a85 0x11d404a8a590436 0xaea027c603009e)) (q (w 0x11cc03e409583ae 0x27ec421407d83be 0x127425a8a7481f7 0x78e1d2802a8213) (w 0x10fc3d781090931 0x4245c881e28213 0x10041f9862c83c7 0xaf2084c10903c6))) (q (q (w 0x10fc0848a590096 0x108c7238e0a8213 0x2fc44e8d430072 0x99a0f1c1dd03ae) (w 0x10fc52c804b0566 0x271c754421b8212 0xafc08481d709e2 0x8ba112c21b056e)) (q (w 0x1c5c446885b009e 0x18410d808d023a 0x20ec0278a59044a 0x18621f810903c6) (w 0x1ebc0308e911c81 0x18621f8a590436 0x206a084c6230dc1 0x42403041e3977e)))) (q (q (q (w 0x12c42ab80c88213 0x12c02787e1090e 0x31c3ab885b0dc2 0x1842b8810914b2) (w 0x216c54487068193 0x86c1d28d228437 0x382406387570192 0x15c40848a590096)) (q (w 0x3a92025c0610cba 0x14089807d095a 0x8ac23a89f301da 0x385a002c04b0f5e) (w 0x12b4030865d0e26 0xcdc02584750f5e 0x1625d85e7000a 0x15e42bd843b0a95))) (q (q (w 0x20ec1e788588097 0x210c25d800500a2 0x142a1899c80c3 0x184027894910b6) (w 0xc4431a896c80fb 0x211c42488090f92 0x169c046802e8193 0x2fc0808dc918da)) (q (w 0x32403e883b08ea 0x144a483670f42 0x13c46f8603170a 0x3ea017c4bb10b2) (w 0x28c080883b01a6 0x180c002802f05a2 0x180c5af84bb10b2 0x1478b8708805f))))) (q (q (q (q (w 0x1f8417f8703005e 0x214030404f809e 0x2b22027c04f10b6 0xcdc5b0802f000a) (w 0x202a030c005005e 0x3c64373404f809e 0x13c017800500ca 0x2d7c415400580c2)) (q (w 0x14017c08f0092 0x20344ca8802800b 0x16ac68d404f8176 0x30ec5678aae80c3) (w 0x143fb87e104b2 0x1f60ca808e80cb 0x2ff4042c02f1085 0xd64042408d9076))) (q (q (w 0x23c6b98378811f 0x236550808d00e6 0x216c00283671c71 0x11d4454802f00a2) (w 0x11a046c949011a 0x11e04685e7026a 0x20ac40d84f3177d 0x234023883b010a)) (q (w 0x23e22e885515aa 0x8d441584f30095 0x23c023883b010a 0x117442a8d5f011a) (w 0x23e47288048097 0x2fe42c885d0092 0x1fdc04680470096 0x3ca023c02f000a)))) (q (q (q (w 0x21442d8543000a 0x12c22e80be8097 0xbc00287f71542 0x12e02380571076) (w 0x214402bcc131035 0x11c41d8085011b 0x35aa025c04b00a2 0x12c50080bf9406)) (q (w 0x2354032404b808e 0x19642d80050486 0x20ec2208c131005 0x2141d780650942) (w 0x216c00287f70096 0x1960178337008e 0x216c03289b501e5 0xbc19b8005008e))) (q (q (w 0x13dc0028e4880cb 0x32604280511076 0x3bbc5c0806510b2 0x5141ee85c080cb) (w 0x11c032804b1ebe 0x12c0178f6081a7 0x236a069c0d300ca 0x20ec042885b0486)) (q (w 0x10b42bd40f3800a 0x3cc69e808509e6 0x12c06981451076 0x194415804700ca) (w 0x1fdc58687e08097 0x1473388d5000a 0x3bbc41540658f96 0x1967af806481a7))))))) (q (q (q (q (q (q (w 0x12040328f5f0839 0x196023885101a6 0x194023845d069d 0x12c0328e1081a7) (w 0x11c032815f008e 0x32606988590192 0x21411a805712b1 0x194028883b009e)) (q (w 0x3244da8047005e 0x15e0178336809f 0x13c002885b1ce2 0x2152025c04b008e) (w 0x2a84025404f9286 0x21445698a6c80cb 0x20ec42a8085005e 0x206c0238065028a))) (q (q (w 0x1940a2883b0bf2 0x11c05f8047010a 0x2174047404b8096 0x21640328049028a) (w 0x1fdc023804b08ba 0x206a017c02f000a 0x3d7c21240479dde 0x3d42f34049808e)) (q (w 0x1b9c2fe85f10bee 0x206c0178049008e 0x11c1c68f60808f 0x4f4193404980fa) (w 0x12403e81e48097 0xbc2f382e71e7e 0x11ac07587b48093 0x2a845af80430fc2)))) (q (q (q (w 0x20ec4a48049008e 0x20ec654804680cb 0xfe203ec06510b6 0xc5403e884509ee) (w 0x2d7c22e8859066e 0x2524032885b1076 0x202032c02f0092 0x26d402487e10942)) (q (w 0xa4203ec0651292 0x143fb807d0612 0x1b6c032805110b6 0x23e47e87b28103) (w 0xc245508b5f0102 0x216c00287f700fa 0x20603280510092 0x1f241ba807b12f1))) (q (q (w 0x26d45af80810f4e 0x11c42d807d1542 0x20603280510092 0x1fdc3db8a5b0f99) (w 0x252455089b5000a 0x194028804910b6 0x2e7402340bf80fa 0x20603e80bf0102)) (q (w 0xc245508b5f011d 0x216c00287f700fa 0x20403280510092 0x23f475c884880cb) (w 0x1f6032804916be 0x20ec0428c13008d 0x1cc255408180a2 0x1f418487e10506))))) (q (q (q (q (w 0x1fdc1ba808110b6 0x3c8203ec047000a 0x130c42d806516be 0x1f6428807d0092) (w 0xbe0248373005d 0x24c40178dfb009d 0xe34042806506ce 0xbe03e88df008e)) (q (w 0x11e2d28c4f14c1 0x13e024802f00fa 0x1402b8a5d0fed 0x11b2002c04f0fc2) (w 0xbc002885b11be 0x16024806500fa 0x574031402f90ae 0xf12024c0510506))) (q (q (w 0x1443888d3b044e 0x1260248033006e 0x13e42189fb10b1 0xba02bcbfd1099) (w 0x31aa031c7e1070e 0x1962fd8015097a 0x2a3203ec4071aed 0x22c2e4408180e6)) (q (w 0x12746568362810b 0x221c17d827e8117 0x21e2047c3771736 0x1430040bf800a) (w 0x34e00286068193 0x1312075c0050bfd 0x1426340f3800a 0x4060028a3281eb)))) (q (q (q (w 0x123a084c0050ed5 0x1423c4113800a 0x5160028a30826b 0x135a0aec0051479) (w 0x302418f4005800a 0x57e096829b0afa 0x656437898710c1 0x1d320f2c5d70b6d)) (q (w 0x2d24022867b0cfa 0x20ea022c5dd06ea 0x13ac41d421b89de 0x89e342885a844b) (w 0x24ca05ec1df0179 0x12bc4cb42358b4a 0xa261f88a0484ff 0x1e02148c68d1455))) (q (q (w 0xcc0c342b385ce 0xaf62f6844a830f 0x2dfa0fdc02903f5 0x17a456342df95e2) (w 0x1de146807685cf 0xcb2146c29d1255 0x119413d42fb8bd2 0x146028859a84f7)) (q (w 0xba188c4af0a81 0x17b430640db81b6 0xcb6163852e8647 0x343a19bc4fd12a1) (w 0x13f401643458dde 0xd3e35780be805b 0x20ea1acc4751075 0xf2c41d4367914e)))))) (q (q (q (q (q (w 0xde61e9883a86e7 0x20ea1bdc3c31075 0x145441d438787a2 0xf0e28b883a875f) (w 0x20ea1e2c5191075 0x157c41d43cb8a36 0xf462b1883a879f 0x20ea1e9c5231075)) (q (w 0x147c41d43c7878e 0x32e065883a87bb 0x20ea062c0c51075 0x148441d43f18a4a) (w 0x107e28e883a883b 0x20ea1e6c3cd1075 0x2c1441d44239c12 0x10ae274883a884b))) (q (q (w 0x20ea225c4e71075 0x13241ec445d89da 0xf5626483d487b3 0x1a233c4c908fd) (w 0x132429c40078992 0x11ce264857488db 0x84223ac55b0669 0x152404942118c6a)) (q (w 0x4fc1e5858e8127 0x1adc1f386ba88f3 0x58e03f816288ff 0x9ec5b8803d0005) (w 0x168c2d0896312d6 0x9ee2378748807b 0x325a237c4f9186d 0x134a243c4fd08ca)))) (q (q (q (w 0x1b6c36c86190556 0x1a0410e86b08557 0x30441b8815b1e82 0x74448a84350e06) (w 0x49c4bd84f10876 0x85a0adc5e31212 0x18e431b812b0ad2 0x10d627a846e842f)) (q (w 0x74413c86630c75 0x9ac01741d18876 0x35cc03842799016 0x11be2d485a71daa) (w 0x92c415834d0909 0x2454233882b0497 0xd36381864d13c2 0x1c0c326824b1229))) (q (q (w 0x27841a68dc91056 0x27843d782ec8497 0x92e20b8c4f0496 0xa140b9833d18e5) (w 0x212c48a8bfd00e6 0x37ec3b98843017e 0x1422176c24b0c66 0x9a414280a5035e)) (q (w 0x258c254805500e6 0x26ac74a842a84d3 0x34cc22e428593ae 0x64c473433d8896) (w 0x28ec15a419385ba 0xed4225434d8066 0x123e2a183f8876b 0x128631c86370e35))))) (q (q (q (q (w 0x302a254c42308b9 0xd9c22544ad8386 0x12d62358b9c8963 0x330225cc1410b21) (w 0xf3c2c944bb878a 0x4ec0a2444d889a 0x4ec46144c387a2 0xec42148c6a898b)) (q (w 0xf0c1e5802a8763 0xa4012846c8797 0x10a6211842a804b 0x11b62788bcb0789) (w 0x2a2258c3c50961 0x112a054c54309ee 0x13261c384c7879e 0x112a269c3cb06ce))) (q (q (w 0xb943bb83670796 0xe1c31442e5810a 0x1741bc845c89af 0x31453480fd06ce) (w 0xe40ed823480bb 0x21dc4e7888281fb 0x18a41b9802a83b7 0x169434b84d6846b)) (q (w 0x10e6337843889af 0x323c3838b830e11 0x16741b785b489bb 0x1cbc056817d0e42) (w 0x2d405980b71136 0x46c07e417d8bb2 0xdcc68d845d0896 0x108c15d40fd89ae)))) (q (q (q (w 0x16a44cc411b8b56 0xde42d5862886df 0x137c538842289bf 0x32c15b44e7818a) (w 0xb4426b8bb90072 0x13ae1b9862e89d3 0xe4a276cd5d0f5d 0x386a1c9c5ad0b56)) (q (w 0x17ec00c44ef9aba 0xf520dcc1b90376 0x2453888c5004e 0x6ee1c3844a804f) (w 0x3282094c129186d 0xffc33844f58222 0x25dc65681091ac6 0xe6a1eec35907ba))) (q (q (w 0x48424e80a506a6 0x10ec5df857d09e2 0x145616e86fe8737 0xcf228bccb90f5d) (w 0x146637f88bb05ba 0xeb228dc5170dc1 0x994037802b02de 0xbc5cc8ba104ce)) (q (w 0x202c14d87b48a3b 0x202a28fc02f0537 0xbc28f897704aa 0x147e658828084ab) (w 0x18c28e8cc70052 0x9ce1b082728a43 0x148e40a82990fa5 0xa643e489bd0f85)))))))) (q (q (q (q (q (q (q (w 0x2940d7847a8a4b 0xd7c76a8e410292 0x148428b816b093a 0x18c663806d1742) (w 0x18e28e853104aa 0x29629880f50b15 0x18e01780630535 0x2120a4ca591e5d)) (q (w 0xcf2060c0c10d2a 0xd0c61a41af86e6 0x5760ae849904ab 0x572139c06d04e5) (w 0xbfc5a9415d81ea 0x108621087fc88f7 0x12cc4bb8255093d 0x286415a425580da))) (q (q (w 0x2415b80070066 0x39dc60b87fc8a3b 0x14862a98bff157a 0x14844078c171021) (w 0x1c1a297c85b0a43 0x264a29ccabd15ae 0x311a2a0c7f513aa 0x234421454b8cba)) (q (w 0x210c4c88854811b 0x13c43da880b1036 0x14a637f890b0a52 0x1baa2afc0b1120d) (w 0x14a637f852900da 0xd6419e8285092d 0x2ffc71780ba850b 0x154c5eb44979ce2)))) (q (q (q (w 0x324595456388d6 0x11744eb842a8193 0x5c63680c88ad3 0x2d544858ddd0dc2) (w 0x14c41cc84950922 0x99c29486ff138e 0x22241ad40c99742 0x12741ff8d6286b7)) (q (w 0x14641ccc3590a62 0x14c416e852f06b2 0x216a28cc0c91732 0x12bc2d745299d9a) (w 0x15d65cc853105de 0x14622bdc94b1001 0xa1424c45199eaa 0x2bf43df428586b2))) (q (q (w 0x146444c88fd102a 0xb7412182bf005e 0xcf41cc45198192 0x14c416e835906e6) (w 0x15ec3f5458b9732 0x14622bdc8150f7e 0x198c30945199702 0xee438d85a10e6e)) (q (w 0x71c05a80b31546 0xabc45881c9038a 0x3882059c259055a 0x108405982f3082e) (w 0x18cc2ba87f70fc2 0xafc03187731702 0x3245cc83db05ba 0x2ce28c890b122a))))) (q (q (q (q (w 0x210c05ac42d0635 0x7266ea87fc838b 0x245442180b50a6d 0xb7415f80631cce) (w 0x2ce05985190192 0xf1c70d8dc90a51 0xd641cc858b067a 0x2d65cc853105ba)) (q (w 0x2832156cbff10e1 0x356c41283710aa2 0x48e09181288773 0xc6a094cbff0f7d) (w 0x2052091c3190246 0x4a41dc812317fe 0xafc03180b5055a 0x2d60648b9907b6))) (q (q (w 0x388442d82f90fed 0xcf41e38e1b1b92 0xb741ac83990b16 0x4a60648b990a62) (w 0xab643882f90ff9 0x1d2c6018075094d 0xc0c18082f91106 0x1efa210c85b0733)) (q (w 0x1082253c7ab15c6 0x202c15684a70772 0x2d4094852f0c12 0x3245cc83db05ba) (w 0x2d606485751eaa 0xd6414281af0931 0x363418d41298a62 0x276a0d7c4a717fe)))) (q (q (q (w 0x30cc24b87050102 0xdb41b880788103 0xbd429f8c1117fa 0xa164008825109e) (w 0x53c0d784a70102 0x125c2688bfc8103 0x20604088151012 0x30cc1cc8415141d)) (q (w 0xa160d784a7050a 0x2ff4476836d00f1 0x2ec5ff830b08d6 0x20543d688090fda) (w 0x20430482851006 0x3d42b7814f0252 0xf6c16e82bf00c6 0x2cc0648b990a62))) (q (q (w 0x36343df4079816a 0x4a6545885a8103 0x22e40408e571ce1 0x384c73840818636) (w 0x206040885b05f2 0x203c4048f511019 0x386c6e48081102a 0x127419e8373078e)) (q (w 0xb7415f806306b2 0x2e6403c83610a62 0x57a040c0b50192 0x1c142f687f50c9e) (w 0x125c17c85210cba 0x129c5c0885b1866 0xafc0178063035e 0x3245cc807905ba)))))) (q (q (q (q (q (w 0x1e64058081016a 0x164c2b28567050d 0x1c441fd8b89029a 0x2e6429882ef0ee6) (w 0xafc05281d88103 0x1e4040890b1732 0x712052c0c90166 0x1e4059808100c6)) (q (w 0x224a05ac0c9057e 0x24742a3857d086a 0x84c23584f50a7e 0xe341ed82bf063e) (w 0x20405280b51086 0x2e6403c89150166 0x210c21680630192 0x32405980790102))) (q (q (w 0x95437d40799016 0x14c403c82730103 0x1e2052c0c91732 0x90c2f980b387ba) (w 0x1fd205ac0c905ba 0x2ff20a6c84f05f2 0x2cc2f9814d154a 0x32405280b505ba)) (q (w 0x85c0e840a59016 0x206c42a885306e2 0x210c29f8c11024e 0x4d418d891507b6) (w 0x56a059ce6704e6 0x1ff43ea87ef07be 0x373205ac9150a7e 0x5361b5890f0bbe)))) (q (q (q (w 0x8e439c83711035 0x49c608814d0466 0x24541ed88430256 0xc6c18c82dd0166) (w 0x9cc052890b0102 0xbc5cc853100f2 0x49e03180c9057e 0xbcc3ec8c1302b5)) (q (w 0x72448a853f016a 0x2cc304812708be 0x4d404082dd057e 0x1e413980a51216) (w 0x18c0648b990a62 0x285c0f840b3805e 0x40c1b881071536 0x10ec58d890904b2))) (q (q (w 0x2ec3eb846b1822 0x1fb440188111012 0x2441ed82dd0166 0x242c09a8081122a) (w 0x14c403c8273014a 0x10c03180c91732 0x1e413980a50102 0x18e0648b990a62)) (q (w 0x117203cc5690939 0x3b4040c49d0682 0x399461940a581ee 0x17bc0c585d08167) (w 0x3262c38818816b 0x3b627380cb1445 0x18a207bc37308ba 0xcf2081c5ab0792))))) (q (q (q (q (w 0xce454841278682 0x13e448e40018002 0xbd45b4414d8256 0x215423d87e082b7) (w 0x57e405885310b6 0xd9a0d7c3670851 0x71623786e1189e 0x1b8428e84670099)) (q (w 0x64c23781c504ce 0x18c380865702be 0x305c418404d85ba 0x1541d241c5905e) (w 0xf1442d81c508da 0x136031804d138a 0x20aa0e2c1351c22 0x2a2c5a941c980c6))) (q (q (w 0x71442a885b03a3 0x16627f8058838b 0x37425283950295 0x7160e288528297) (w 0x29a20ecc8c50961 0x228401581af018a 0xf140ec837306f2 0x17609f805c83b3)) (q (w 0xf3c01c81dd113d 0x4fe4ab81d907a2 0x2b420f8c8910469 0x1ed203fc55d00fe) (w 0x14f417087dd00ba 0x255c1e281d903e2 0x21443f085a517fe 0x39b202ec6670cba)))) (q (q (q (w 0x96455e828f0296 0x10e43fb881b0fc2 0x176336805d139a 0x34a0a5c55d19d9) (w 0x182448b8c2d0322 0x35bc4f1419190a2 0xdac5b18d750896 0x1fdc55e853d0322)) (q (w 0x16945ff813f078a 0x197409a805d10a2 0x71442a882b0cce 0x18746dd405d80c6) (w 0xe4065822506e6 0x1aea0f8c6990d2e 0x1743844213969a 0x16941de813e80bb))) (q (q (w 0x85e3f887db105a 0x2c4005832f09a9 0x182444888a3056e 0x18a45b181908017) (w 0x119421f83570016 0x2142005c13f1036 0x2c3fb41918b4a 0x1d2c10b87e10322)) (q (w 0x199c33687050872 0xf4401c400b8cba 0x85e5f380388323 0x764269842307a2) (w 0x30cc09f8d690b56 0x6440f8413f887e 0x33020ecc6990d2e 0x21440c0896d0c66))))))) (q (q (q (q (q (q (w 0x35a44e28c3303b2 0x2c3fb881b027e 0xc0417c830300c6 0x215402e813505fe) (w 0x26da005c80b038a 0x2c42d405d851e 0x278466d400b805e 0x8cc158413f98c2)) (q (w 0x1adc3868bc9178e 0x2fc2bb882b0d6a 0x11a415841c59cca 0xf6c41584630d6a) (w 0xc0463081ff0056 0x2fc2bb81c50606 0x215473289d90c66 0x2c031880b071a))) (q (q (w 0x216a0e2c85b009a 0x1340e284bb0166 0x21540e88852809b 0x914026c85b009a) (w 0x71623f82128167 0x17436e81550305 0x299c08287e104b2 0x1a745e386bd134a)) (q (w 0x17642884631016 0x4143f0828f02d1 0x17406681850f96 0xc43b288511016) (w 0x1a941d1831c80bb 0x2fec19d84ab01ba 0x4143f0828f04b2 0x1e0c02e80050d66)))) (q (q (q (w 0x10e439b87250eaa 0x19741c685770296 0x19b43fb8a8b1016 0x214423188550cde) (w 0x20ac79c88510b4a 0x2cc026800b00c6 0x216c01780b31e6e 0x1365e38b4c8017)) (q (w 0x10aa005cf550015 0x10c202ec0cb07a2 0x4dc01540b38bde 0x14544ec8401019b) (w 0x41616e86fc81bb 0x14e43fe40dd81ba 0x150469c8ccd09b6 0x2c06e880b10b6))) (q (q (w 0x556005884281bb 0x1a4c5b883f50a19 0x13c40e584410a86 0x216c3368c4b1a32) (w 0x5540e4885501ba 0x202c005885b1c76 0x5a62a4815481bb 0x2af43fb82dd027d)) (q (w 0x4fe40581691d36 0x4fe09f81691d01 0x35e24280d716e1 0x35a09fc13f10b5) (w 0x17ac5d1875108ca 0xc8206bc4f30a86 0xf4c50f41698a0a 0xb7466082bb07e2))))) (q (q (q (q (w 0xc6a0c1c64501da 0x5520c2c12b0586 0x4fc0c18a8b11fa 0x35a0c1c85b01ba) (w 0x150c2798cfd0882 0x239c278855e81af 0x20a422087f11982 0x119406b81548393)) (q (w 0x2c0318ba30392 0x4fc32286090d5e 0x216c405818301ba 0x27140ff8c608017) (w 0x35e3b982dd0dfe 0x1e5415780b70ec1 0xa05bc25902b6 0x98412f83bb071e))) (q (q (w 0x1ad44c1801f14e6 0x214422786dd0c26 0x119420b884b017e 0x197442a882b10a6) (w 0x18c06b87f70e22 0x1dcc3198f55122a 0x1cea06bc52d0016 0x318206ec5e5097e)) (q (w 0x2dc429e8d271476 0xb745f982b70162 0x13cc232848500aa 0x71c30b40b1922a) (w 0x220c25089410cca 0x2dc38e87190582 0xec12c8b4f1572 0x399c3fb8185150e)))) (q (q (q (w 0x6fc25f84330162 0x1194279828f090a 0x215441588530fc2 0x2454031880b1086) (w 0xada01dc0d70016 0xb7408288f701de 0x237442540b1994a 0x1f8423282590dba)) (q (w 0xec05887f71056 0xee005891500c6 0x18c16e80510325 0x178c06e40518016) (w 0xedc1dd80030e42 0x10cc13082ab04be 0x14fc01e400389e6 0xc36e81e3071a))) (q (q (w 0x1fdc27984650906 0x210c42a882b10a6 0xe48a82ed1016 0x2e9413488dd0015) (w 0x20ac4b887b505d2 0x1934278880b1086 0x1c4c4d8853d194a 0x18c01d80510006)) (q (w 0xe06b800b0e06 0x534597816904f5 0x78c1c6853f068e 0x1194241880b0d26) (w 0x20ac01dc7e109e6 0x2454031884310aa 0x35c00580030d0a 0x14660d800a807b)))))) (q (q (q (q (q (w 0x247413b812104d1 0x202c4d680510a7e 0x245442184f308ca 0xc01e80d71056) (w 0xe01780630016 0x1862005ca450b3d 0x311a01ec61507ca 0x7f2028c85b0cc2)) (q (w 0x112a031c85b0aa6 0x297448f853d16c6 0x1054086867e8163 0x2ffc5968ad1043a) (w 0x2de2a988311866 0xe7a06bc21905f5 0x384c1cf40dd94ba 0x10ac0658038820b))) (q (q (w 0xde410d410d8376 0x1f7c4c487b28243 0x2b0c1ad81b0827f 0x53606f85a512aa) (w 0x240a0aac4af0765 0x2334066800305d2 0xcaa001c0030566 0x33643f040cd8276)) (q (w 0x9442f7893682d3 0x61600188588307 0x32c2618b8f0795 0x3bac22681908327) (w 0x92401583cb0282 0x11544f283290d42 0x6ee34185a50bda 0x6be2258379035d)))) (q (q (q (w 0xe144af83671151 0x14d20dfc4d709be 0x287407641c98836 0x2a0438540ed818a) (w 0x2aa40e441d18aba 0x1362318877009a 0x76610c83750b75 0x22a40f1c9f306cd)) (q (w 0x11542f686ca83e3 0x2f9410e867e8427 0x11ac5ff8c330836 0xaf474489e48433) (w 0x19d467a80171186 0x30ca10ec5ed095e 0x86610c823597be 0x5562f6845502a9))) (q (q (w 0x87422a8af91a45 0x2f7c55b42398bda 0x318a0d5cba30356 0x17bc31980210d06) (w 0x106c4ff867e848b 0x11ac2a98c3311da 0x97e341821284ab 0x1a84366821f04a5)) (q (w 0x2e9c218421f8c56 0x18a410f85ed1602 0x842d286830c56 0x2c0431442618c66) (w 0x135c44b42698d96 0xa162a9898884f7 0xa1e31f85010de5 0x1942155c68b175d))))) (q (q (q (q (w 0x81436988c30276 0x87411c8d230416 0x81625785ed08aa 0x3da10ec53d0435) (w 0x184a07bc41f0c8e 0x8e638386f30996 0xab61ac83af0895 0x61a027c003009d)) (q (w 0x35448341878b5a 0x1ffa06acbfd123a 0xc3e842af8006 0xace00186528563) (w 0x14ea160c0030cb1 0xc41142c38006 0xb86001884c85bb 0x21ba174c00310c1))) (q (q (w 0xc3de42ed8006 0xbce001881285df 0x2e7a17ac0030fd1 0xc17842fb8006) (w 0xc2e0018dfa85e3 0x91a18cc0031ce9 0xc6e942478006 0xc7600188208637)) (q (w 0x189218fc0030f31 0xc1fb43218006 0x8a600182288653 0x272197c0031a61) (w 0xc7b2409d8006 0xcee00188a48673 0x65202bc00300ad 0xc01241958006)))) (q (q (q (w 0x2f7c64687368007 0x9a458080b2804b 0x1a0c2d28bb90c52 0x9a62ac870a8167) (w 0x288c00b827f1d65 0x33d433a8a5f0282 0x12bc62484550a66 0x11cc2138a1d14a6)) (q (w 0x19d46248141002e 0x12bc22a853319ea 0x3b4264821684ff 0x31c720421780ba) (w 0x107420f802a818f 0x236c4ff84ce868f 0x302a1abc54309ee 0x24c157435b954e))) (q (q (w 0x3b415b42af8fe2 0xdc627b848e86db 0x20ba10fc683043d 0x1921c2c7c70626) (w 0x21c08f406588aa 0x2f9c01c83d10272 0x184c27883b4810f 0xcb437b411f8de6)) (q (w 0x13f45988bff15da 0x5dc59b85ba8273 0x20a2183c307001e 0x744022438f89ee) (w 0x74670987ef008b 0xc6c174804505b9 0x2bfc0ec81808637 0x1c1c6e8811109b6))))))))) (q (q (q (q (q (q (q (q (w 0x137435d41119bee 0x1c2a0c0c89b047a 0xe20ecc55d061a 0x60211ec05d0992) (w 0x6062eb8667191e 0x1bd20ebc1d70795 0xe5632086b703de 0x9f21cccceb0479)) (q (w 0x5d436e866902c6 0xa1c39c416382f2 0x2d1444d41759ab6 0x1f6a13ecbc31106) (w 0x13f441443a38126 0x1c2a1d2c9fb0de6 0x251c01640998132 0x1bcc1f482e6805b))) (q (q (w 0x29da173c63f086e 0x190411b86f503e6 0x8de20981c883e7 0xed63dd82850fcd) (w 0x35a04cc55d0131 0x10e4441870918aa 0x3c17380991136 0x394146409991d6)) (q (w 0x26404d86f701c2 0x9a2007c1f3001e 0xcf424e4099861a 0xf3c22488668137) (w 0x38629e811e81af 0x712072c2d31435 0x393208fc00f171a 0x1fec0e2c57114b2)))) (q (q (q (w 0x1fe440087c30626 0x2404285835a83e7 0x210c42982c9058e 0x58437a885110b6) (w 0x352c0e280211096 0xd5c3fa41f383e6 0xdc442142699002 0x153439b85bc851b)) (q (w 0x31042ca880a85a7 0x18cc6f7802085cf 0x2fba066c199019a 0xab2189cbf10ac2) (w 0x9241b9803907a2 0xebc26480cd17a6 0x8da1abc02106b2 0x2d0211bc8290d3e))) (q (q (w 0x1f4225435b8a22 0x1ce40f4802b06e6 0xfe40ec84f10a16 0x376479c8a1d13a2) (w 0x254c32e867b0cfa 0x216c42888431b8a 0xb24289407d8fee 0x2f4c37986f507b6)) (q (w 0xd5e2bb848106ae 0xde41b982d51a49 0x261c429853d055a 0xb561d783590422) (w 0x1e4c16a835710a9 0x295457681d90e4a 0x214418a835900fa 0x1f653e87f710b6))))) (q (q (q (q (w 0x6645b78d2304fd 0x19746ec8f39143a 0x154c53e870705ce 0x206c18a828d095e) (w 0x1f442d88511952 0x3d6c0a2407d8fee 0xa241b283d10276 0xdcc6bb84031446)) (q (w 0x3341248bd30796 0x1bd442981990c66 0x7a416384fb10aa 0x29540ec81c90ad6) (w 0x118c4218aed06b6 0x1f441580930272 0xc54428885b0fee 0x7a66e88e1880fb))) (q (q (w 0x40213fc4af081d 0x29741e184530a7a 0x321441588c70272 0x201c3da856d001a) (w 0x23d43e5885504a2 0x3cac12c83091caa 0x214442d87f70fc2 0x1df203ec18500fa)) (q (w 0xfb43cb413985f2 0x39246448c0b18fa 0x2a2c3fb880b0272 0x1f44288a8b11ea) (w 0xe5203ec18510b6 0xbdc63d41398cce 0xb5677385928513 0x8448a8af101f5)))) (q (q (q (w 0xbde03e82e78d0a 0x8417cc3a51229 0x1f840e6882a86af 0x8477841cd8fee) (w 0x1bcc644832886cb 0xedc66f87f0876f 0xc1e0998306876f 0xee64028cd31051)) (q (w 0xc1e1ba88cf060d 0xee217bc2f70309 0xcd43fb8e4909fa 0xee603e89150106) (w 0xee403e808d1229 0xeee14b8e488773 0xef6036893d0f45 0x67438785ad0b7d))) (q (q (w 0x844d687571e0a 0x26ec1de83a50c66 0x67648a800d0502 0x2321dec3bd0501) (w 0xee448a83bb033a 0xf0441843b980fa 0x15fc2a28a9a878b 0xee61dc818487a7)) (q (w 0xaa41f3800b0e5d 0x241c0208dfd0af2 0x7dc2358bfd0a7e 0x13dc5a189fb11a6) (w 0x210c02189150fee 0x2152005c07d0772 0x2c0c2404185ee 0x88470a83248017)))))) (q (q (q (q (q (w 0x4cc01e42a993e2 0x1b7412c82a70fca 0x1cbc13f814f08e2 0x381c0b082c909e2) (w 0x1ed44f8830b1096 0x2cec48a8287001a 0x2c15480410fee 0x6a01ec07d05ee)) (q (w 0x1b40a180af0ab6 0x12d440d40af8966 0xaa448a87b50fc2 0x2c01e80af05ee) (w 0x331a01ec85100fa 0x6ca0a7c27f02ae 0x4cc46780ad087a 0x32e43da88510f1a))) (q (q (w 0x21543fb8b3b1136 0x140c2808577029e 0x9fc1c6807d122a 0xf405f8e4909e2) (w 0xf406d800b05ee 0xd0c1b140ad85ee 0x2e84745849f05e2 0x1cda0a7c4b300da)) (q (w 0xb1414488cf02b6 0x21443da89151016 0x1043fb8b3b0e36 0x1404278800b029e) (w 0x245401e8e490a06 0x80a01ec0ad00fa 0x1ec2d940418106 0x1ed43f081cd0886)))) (q (q (q (w 0x2b6154864d10a2 0x1f448a87030082 0x10617b803d0016 0x53e0a182210655) (w 0x206c1aa898d10a1 0x20ac27e84830fc2 0x1c0c0a788550c9a 0xf4005807d122a)) (q (w 0x1c0c056804105ee 0xf4005807d122a 0x1304724400b85ee 0x1f448a800b0083) (w 0x1b72005c185007a 0x11bc191403d8b1a 0x5c4100811480fb 0x313c4f08265015b))) (q (q (w 0x1a0c365411580fa 0x1bd422886330042 0x17b408a82bf118e 0xdac35184a2822b) (w 0x1c1c4b78a7b0cba 0x20043d58e130faa 0x1ecc48d87a882af 0x4543f0415b8f7e)) (q (w 0x201c42d41b38016 0x340ab815b0366 0x45600585ed022a 0x55e3f583a30fbd) (w 0x1b40adcc4f0f45 0x126a100c3350367 0x1ebc70d83a1073a 0x34040cb837f1b12))))) (q (q (q (q (w 0x1a0c51a8a0b1582 0x492110c5ed0b4a 0x38e428589ff0cee 0xb1c40a88090176) (w 0x26e407387f71912 0x88472480210dea 0x1abc1c682010f6a 0x45469f81150016)) (q (w 0x200470989dc824b 0x2ec1308c888403 0x80442d800b13ba 0x89c47e88988443) (w 0x494121822102b2 0x2ec3854221822a 0x8840108c89102a 0x45409282430402))) (q (q (w 0x2ec08a8d3e8177 0x8402789148177 0x170205dc0bb0d0a 0x27841028c4f00fa) (w 0x54208ac0bb0016 0x1f6a092c20500ce 0x51441b87f11342 0x1bcc0a084f109fa)) (q (w 0x6ec1098633143a 0x23620a2c1250d06 0x26020a8c9bf098a 0x93c015803907fe) (w 0x1c9c4f282fb0492 0x20da0ddc5ed1186 0x1404417871b046a 0x6ec07f84c309fa)))) (q (q (q (w 0x54400b87f7058e 0x1bd427880e7057e 0x4940a2802102c2 0x2c05d8115001a) (w 0x3fe05d800b082e 0x276a08ac9e10365 0x17b413f86a90692 0x1b3a092c4af08aa)) (q (w 0x38f411186e10b86 0x4946918489092a 0x5c0aa8305057a 0x11542f684af022a) (w 0x3e450e411593c2 0x109412f842b1c82 0xdfc044836707a2 0x65c2d2860b1582))) (q (q (w 0x84a07cc5ed1416 0x3e426086f30c66 0xf8a07cc1150d06 0x71c0a3412590ee) (w 0x118c29a89ff0cf2 0x3224163880503b2 0x51637a80e70fee 0x1bd426089b9035a)) (q (w 0x3e40e3c0211c92 0x3fc00580bb022a 0x20dc57187f081f3 0xe208ac32909fa) (w 0x9fa100c8c31af2 0x386a102c5ed06de 0x7fc1118c6d1346 0x348c0b7824d0d9e))))))) (q (q (q (q (q (q (w 0x3e4623865d040a 0x11542f684af0a56 0x97a0ffc00b0176 0x12bc1ac81b7143a) (w 0xa441ea8d6e840b 0x191c50e81b71416 0x11542f684af0a56 0x81412f86830b4a)) (q (w 0x94c49a827e840b 0x1b42f68e3d1a46 0x84c6eb86ce8427 0x99a109c4550bda) (w 0x1e94370848d0186 0x90c109801702aa 0x3e40ff82050042 0x84e00580bb01fe))) (q (q (w 0x88669182730055 0x884104820b1975 0xd8409b82c08413 0xbec104801702aa) (w 0x2c0ff82050426 0x246405341378176 0x340c15e837f0402 0x17b425e80151382)) (q (w 0x5142bd40a788aa 0x7fe07f813701f2 0x7041d983ff0581 0x80622a84bd002a) (w 0x26e437981450d71 0x71a0a2c0210dea 0x2ec07f825f026e 0x841db41c78016)))) (q (q (q (w 0x14f44ee81ac840b 0x6b650e863308f2 0x6b4104c4c10de5 0x71c25e81450c66) (w 0x115407f80f9026e 0x45437940bb8176 0x18cc09b80ff0176 0x5cc50540bb838e)) (q (w 0xc8412185ed0b9e 0x2c05d80f90dea 0x3e607f81c70c66 0x3e44dc820503fd) (w 0x18cc05d86f50de6 0x237407f8137038e 0x153c70340bb8016 0x331c15f82e31962))) (q (q (w 0xe044dd80831742 0x2dac42d40f981be 0x135c1e280ff8fee 0x45600580910176) (w 0x95c5ad8ccd046d 0x35c09bc85b048e 0x1bcc27887f7058e 0x2ec07c80211c0e)) (q (w 0x35e006800b01be 0x1fdc41b8b6b1061 0x1bcc0d6c4fd028b 0x3e408a802101ae) (w 0x2ec005800d01be 0x4561ac81c481af 0x9a45b583711091 0x162419341c590b6))))) (q (q (q (q (w 0x1254171837f0756 0x9fc3d18d231c36 0x4540e284af189e 0x5c13780bb062a) (w 0x48208ac00b13c2 0xe41b38089023a 0xa046be8c19032e 0x21c201cc4d70506)) (q (w 0x2c2d880ff016e 0x45401c80bb0c12 0x3f205bc00b01ae 0xd642d28029083e) (w 0x4761ac86e081fb 0x71600581218b4a 0x71e1b3816b1871 0x7fe3dd88070fcd))) (q (q (w 0x15ac3ed88070f61 0x216c0ec81ff11d6 0x71405d80b70fee 0xa143ea41ff81ae) (w 0x216c1da8b6b0f56 0x2dc06b82058176 0x2dac42440b783fe 0x7fe42d83710fea)) (q (w 0x13c4132827f0159 0x278470386f3057e 0x8406b80bb189e 0x1f92056c0b70016) (w 0x215402887b9100e 0x2ec056885b0fee 0x582028c0b701ae 0x1343e740ad9b7a)))) (q (q (q (w 0xa8c0a340d7905e 0x35c330896916a6 0x215442d82c701ce 0x1fdc16381370aee) (w 0x58470389e1000a 0x2dc028838d0042 0x68206bc00b0176 0x35e05b80d70176)) (q (w 0x14406b82a50289 0x1fda028c0bb016e 0x22a415940b782d2 0x14405d800b06b2) (w 0x4de0a6826481af 0x6c41368c5f1351 0x1bd415f8137189e 0x2c06b863313c2))) (q (q (w 0x35e05d80510672 0x1fdc09bc0d110b5 0x2ec15980d7001a 0x3e408a40d780a2) (w 0x18cc37984fd028a 0x2ec02882b301ae 0x81406b40518016 0x210a028c051001a)) (q (w 0x3448a84170696 0x14600580510496 0x21c206bc4c102c1 0x3e62d880ff04aa) (w 0x9e207fc0bb10a9 0x1fdc78380ff0252 0x3fe00589e100a2 0x14407f80bb01b5)))))) (q (q (q (q (q (w 0x36a07fc00b0496 0x14607f80bb00a2 0xe601c84d701bd 0xc245dd810f1a99) (w 0x19c5d740bb84b2 0x54c70d40ff8d06 0x137c4aa8e2700de 0x43e2d280fd0c56)) (q (w 0x29d40048de703c1 0x57424e8d250282 0x231c037841d1eae 0x43c3238a1d0c92) (w 0x456341835901fe 0x2c2094c683175d 0x5ac0ab831906ce 0x245400589e7190a))) (q (q (w 0x13c40288251062a 0x2b9404288c08163 0x1bcc05880191b42 0x4a43198a1d0c92) (w 0x9441138a39118e 0x1a0c2d28a350bde 0x2c6028800b022a 0x1ea41868b070cfd)) (q (w 0x1c1c4ff87d90f82 0x2c2d880dd0e16 0x174a06ec051073e 0xe45b181418336) (w 0x1a0c2d286290c56 0x516028800b0162 0x313c6bd80f1064d 0x191c4638649143a)))) (q (q (q (w 0x55c05d810481e3 0x14f425c800b0b62 0x3cc18a86af01ba 0x1bcc278885b00a2) (w 0x287446380f10096 0x2c40a286330c8e 0x1824028800b022a 0x1884572404b922a)) (q (w 0x2d42e68e1b031e 0x18a431584df16c6 0x1732058c6830b4a 0x30d453a833f15ca) (w 0x1924037841d093a 0x1a0c1ac80b1143a 0x277429e82e48163 0x17bc11380b11a7e))) (q (q (w 0x1a0c2d28051146a 0x6fa058c04b0016 0x504005868300a2 0x1694314862b16c6) (w 0x2c05880510d06 0x22aa025c04b1de6 0x2d600580b181fa 0x245405a854b021d)) (q (w 0x1f9a05ac00b0072 0x15ac41540bb8176 0x216c0ec80bb11d6 0xe405a80bb8fee) (w 0x12c304800b0b62 0x278405d4039922a 0x182400585b100ce 0x2d648a804b0072))))) (q (q (q (q (w 0x9b419e861d0109 0x169462783670362 0x2d406981c50176 0x1bd437982bf09e2) (w 0x2c2d880390c66 0x245402580510c12 0x2c4f080da8073 0x202a042c04b0072)) (q (w 0x3c1c42a8a8b04d6 0xe404287f710b6 0xe3a01cc04b122a 0x95442d404b89fa) (w 0x1abc01c86090b62 0x3e2042c00b0d0a 0x21400580390c12 0x216a01cc00b1836))) (q (q (w 0x60c6d08173016e 0x21602880190016 0x206c3e580970f69 0x994133816500aa) (w 0xafc5d08084812f 0x21601c80210dea 0x4da04bcba1012d 0x1fdc15f80971742)) (q (w 0x14401c80210dea 0xafc4904085810a 0xf3c5ca40b58dea 0x2de0cc810107a2) (w 0x36f405b8b5701a1 0xafc005801d09e2 0x216c3fb80210dea 0x2de04280510072)))) (q (q (q (w 0x26440b82190e35 0x216c05b84fd0a02 0x1fdc37a82c9058e 0x14400585b1003a) (w 0x21435780390042 0x7401c8364803b 0x2164f08096803b 0x216c421854903fa)) (q (w 0xe470382bf0016 0x68204cc01d00a2 0x8b41ed88ab012e 0xafc37980990aee) (w 0x381c3fb82c70042 0x120400e803900a2 0x7401c8062812f 0xafc0058097010a))) (q (q (w 0x14400e80391c0e 0x2164f081a080c7 0x1c406f86ab098d 0x313c2e08c4f06ce) (w 0x2c04280d30342 0x2b401086f309e2 0x7401c806300a2 0x743798063035a)) (q (w 0xe41b280390042 0x14603382aa803b 0x2c031c41701f5 0x7448a80390042) (w 0x761da88708017 0x5d201cc4630391 0x2a9c59240719746 0x2c0c240858e36)))))))) (q (q (q (q (q (q (w 0xb1c5e680848017 0x1bd418f82570a16 0x2160108b4302c2 0x86c22580ef14dd) (w 0x1f2414987de812f 0x4241af81a68133 0x331c455816b083e 0x214205bc0830a2e)) (q (w 0x4bc47c873714aa 0x2dc1578bcd1686 0xa7c3b787710eb6 0x9bc18a800b0122) (w 0xf1c19e40b78346 0xd8424e84ef0177 0x34628b88ab083e 0x6e40c480bb1c35))) (q (q (w 0xd8424e80d104c6 0x22ac20f851704a2 0x42409385b88177 0x22ac20f80bb01ea) (w 0x1db422e40bb8a2e 0x3bc10e83f881a3 0x34406dc4f10586 0x332441640d1862a)) (q (w 0x216010808518ee 0x33ac65c84e30505 0x3be1bc838701bb 0x18665c806101b9) (w 0x3460e380ef01a1 0x33ac03086871aed 0x344014864706e6 0x2dc05d87f7010a)))) (q (q (q (w 0x7ca030c84310b6 0x142205dc31506b2 0x112c1368281080e 0x231c18a80db067a) (w 0x34436f841081a3 0x3b52068c9bb1446 0x3c1406dc283161e 0x3460688379070e)) (q (w 0x288c08180db1aed 0xdcc32380291376 0xc54157808501a2 0x21642180610176) (w 0x3463da829d0f95 0x216c0058061010a 0x18418a828c80c3 0x9c44e9406190b6))) (q (q (w 0x384c0e887ef0e16 0xc240f640858016 0xfc14f8af704b2 0x2f3439b81070ede) (w 0x340428b4314aa 0x332418a800b0122 0x38ac005408583d2 0x216042884281b7)) (q (w 0x1840d180db10b6 0x29e45d5808481b7 0x18406d800b09c2 0x94406680b480c3) (w 0xf3c0c8408580c2 0xf0c03583ca816b 0x50c02980b50b26 0x184068806b8332))))) (q (q (q (q (w 0x402066c00b010a 0x2d41e58b571e2a 0xcac2b68249049e 0x1c1c32e8d7681b7) (w 0x18cc04e8bd307e6 0x15b4001814300a6 0x249c29e800b0412 0x216c2b686750286)) (q (w 0xe0668061010a 0x20b440b85530089 0x116357885b0782 0xf044168ca9102d) (w 0x15b4001804480a7 0x18413780cd0122 0x214068800a8007 0x15b402940038006))) (q (q (w 0x29e42708091001a 0x18404280cd0006 0xe0c286af0016 0xcbc0b780a50055) (w 0x5645d08cc705e2 0x2c14d80458a2e 0xa6c00540538006 0x2160018d3e80c3)) (q (w 0x361c5d0405380a6 0x33603080a59086 0x61404280530006 0xd64004808a80a7) (w 0xbc403680cd0f46 0xeb45d08cc7065e 0x24c40240858016 0x2c292808b9012)))) (q (q (q (w 0x1f2418b87c681bb 0x21406e40ef8f8a 0x2c00180530a46 0xbcc14c82b0810b) (w 0x2c029808501bb 0x9340dc40538006 0x6dc0c4816b0622 0x145c2ad84af081e)) (q (w 0x2c2ad829a810b 0xe5a078c0530006 0x206c43b85770296 0x216c4058afb1056) (w 0x2440e7828b10a2 0x68c02980030d5e 0x14e001806101e2 0x2a030c2990f8d))) (q (q (w 0x14e00180530b96 0xc029845b0015 0x1a2404e86f48007 0x1e8c15f89551112) (w 0x26ec0368ba1198e 0x3444f08a7d01be 0xc005818513c2 0x1fdc1968e2280a7)) (q (w 0xf341a8836907b6 0x20a2078c383080a 0x3c207cc3c106e2 0xa0c0cb8ed506ce) (w 0x2d4406f846f0502 0x1abc048807d01f2 0x3440298003062a 0x61400189e10016)))))) (q (q (q (q (q (w 0xf0441540f190b6 0x61407dc6af01f3 0x14c078809100d6 0xc00589e101a2) (w 0x3bc14c880a80a7 0x37429183ad0366 0x2c029800313c2 0xa046b7809680d7)) (q (w 0x1a0c06f83cf070e 0x11bc04880fb06ca 0x1ac1d683bd01ba 0x2c029800313c2) (w 0x1ae0c5847680a7 0x25e17a829505dd 0x37e158829305e9 0x3400580531c55))) (q (q (w 0x30c5d040f180a6 0x3fc080c02101fb 0xb5a07fc003030a 0x9440948a1d027a) (w 0x4f472e802a820b 0x115c01b81e711b2 0xde46382510d9e 0xe2c0e080a1064d)) (q (w 0x231c01b82fb0582 0x3c4082806b0bde 0x17bc50340378006 0xde01b800304a2) (w 0x324c035c2bf1c45 0x94407f80371186 0x14c7158003030a 0x30c0a840378016)))) (q (q (q (w 0x3cc5ba40a1848a 0x187c03384010276 0x7d436986d51186 0xdc5cb80970142) (w 0xc00585ef04a2 0x27407e403780a6 0xc540058371022a 0x37c48d8156812f)) (q (w 0x26404b809909c2 0x37c00187f7062a 0x2c53c800d09c2 0x36a001c03700a6) (w 0x50c06f809101f6 0x29e400680030ada 0x116c029800b006e 0x802001c00b00a6))) (q (q (w 0x17bc30d80a7143a 0xc6c05480b6806f 0x24442d83151086 0xff2029c26f0106) (w 0x14e02980978006 0x2862a183710329 0x26a053c56b10a9 0x145c455836106e6)) (q (w 0xfe404984f11056 0x2842a48cff032a 0xc42d83151086 0x20ac2b788aa8137) (w 0x8a41fc809309e2 0x6f408880f50a92 0x68c18a884301d6 0x33c00c826f10b6))))) (q (q (q (q (w 0x38ac029809b0006 0x2784029c00b00a6 0x19e03380b08137 0x55a050c0030341) (w 0x61442d87f71bd2 0x14c0ff80668153 0x2a40c280030142 0x217a029c3150136)) (q (w 0x764018856b14aa 0x1dc442d818510ee 0x2442ad829f1056 0xc613781a3062a) (w 0xab405a85831b45 0x952033c8ab06e6 0x18240338ca916d6 0x6f42b7881b1bc2))) (q (q (w 0x3ac3fb80310032 0x29f428b80290622 0x22ac02985270016 0x61442d8003017e) (w 0x21dc0ec80a68033 0xa6415818510b6 0x6600187f70032 0x14c005855b1c55)) (q (w 0x278400c80968063 0xa7a018c0310033 0x1ccc44d877103b6 0x2d6c41582fd06b6) (w 0x1fdc42d88551676 0x2440c280030016 0x38ac01881a3062a 0x147a00cc00b0032)))) (q (q (q (w 0x345d08cc705c6 0x640ff80ba8063 0x37fa029c003062a 0x2cec13e406788c2) (w 0x2d0c5e6806716b6 0x14c0ad87f70132 0x64005885b00da 0x56c17440538006)) (q (w 0x1b402980df0676 0x14e00180190016 0x6c02981431309 0x2c06880190062) (w 0x24c0ca40198032 0x216c421882b0a92 0xc01487f68037 0x89200cc0190007))) (q (w 0xa61e183cf06f6 0x112018ce9f0f8d 0x11d442d831b019a 0x9bc04880190ab6) (w 0x6422d89e10006 0x2c00c829b0016 0x11603088048007 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1906771832616264273028881444192302),(1,139650460360825),(2,16107503721),(3,878288799226093659),(5,12483239992),(6,905329640188616825),(7,314474553374970559717624324121),(8,18611301549295666284192799434559701016),(12,139650930262137),(13,9372026979813892456512),(14,9372026953420780732507),(16,15704498285),(17,224855228514332),(18,14352138905327814238238),(19,72846562340419668203036763),(20,1013423729370415194),(22,3680006817038777231828257420580012773830000661),(23,120),(24,7822239234752128909369),(27,8892371098750474854553),(28,4686035991407978971164),(29,7084369441565566525525),(30,3800398605143628988438),(31,68725986926624),(32,954868686602084443),(33,17114595511),(34,7822284270748402614329),(35,129208120156343),(36,140203437547703),(37,1008922873152905307),(38,21104030014091880433114560680037785628),(39,15033270363),(40,9408924972109956391081),(43,123153624555542),(44,409874300838060057),(46,8302025740548591312986),(47,8671010152272901775513),(49,1148544906961977435),(50,72846267147478493516079257),(52,544992184660058153),(53,123159530938493),(56,314474553079723570947751772188),(59,292764214429425684),(60,70730277974230418609832026),(62,1085494517279678617),(63,69824693067807),(64,66498779337645888124387418),(65,110513871986841),(66,72846082657523606574522537),(67,581899828142382884207969116250),(68,873798943896756375),(69,8265096213704521785408),(70,126458871218267),(71,17115392649487009383305373475160637458),(73,572025878663045184),(74,1058449279075852442),(76,8264961092521158246457),(78,128654135631929),(79,123709353566298),(81,127008828465340),(82,1008923424788029531),(86,128657894572157),(87,1013427027570073753),(89,596758434229920724938823041211),(90,123710024826970),(92,2576093828137078608838648072994834),(94,1058457525413044379),(95,16108011625),(96,77077728922108872080769224),(98,102814874558554),(99,63475763708730832409772180),(100,67707225460839910141026376),(101,102815008776282),(104,92369178271801),(105,131957033337000),(106,1270068427407188026),(107,128657088553051),(110,864783495754358841),(112,519972599490492816425648644186),(114,129205569806509),(116,1058448727709327517),(118,1085496715363180634),(119,67707668182689982589149224),(123,72846451560878234374987866),(124,954831847996219416),(126,117108257038444),(128,128657155891325),(129,1071986469458518211),(133,698225990808482368784529850389),(134,71032583247635570348114010),(137,11275214953),(139,72846599224911063942889631),(140,38388006967746843095081005),(141,71032767570948473843105882),(142,15168348250),(143,95044101796695189452270383448132604604876645124612121),(144,129208120156250),(145,279798025736176294664627224601),(146,38388006940714797420085278),(152,5841571669986556092340422500909080),(153,6107160601),(154,16107765865),(156,4686036006805034557485),(159,8264961083723387486299),(164,1058463024514826404),(167,1148541612991111321),(170,72846304040970489226100872),(175,1144046262452486326),(176,15704498268),(177,299615645461864744943402500137),(189,508963939410108451),(190,2292167328366598176369898273734683),(191,481942341645951023),(192,21103948884453162857013613347333275676),(194,124),(195,8670811983992417714339),(201,596755108835195400188396240986),(206,5172583969056509591856965026291833),(207,12550774953),(212,131953275003048),(213,1751970081216880705),(215,71032583247635570348015706),(221,596757829619409930791941292168),(224,1085495065156329608),(225,314474552046647362073450242092),(227,954879130821918810),(228,38388006841633955075424284),(229,69825498456095),(230,954865387798544475),(231,8892344063957363138713),(233,116560850542744),(234,8670811988390464225443),(235,8670983146068233248858),(241,1058461923526795354),(242,4464621033075656900646),(248,1058472918643073114),(252,4169450606599632068655),(253,102815948292244),(257,1148541612990988441),(260,116556622037083),(262,1085496715363328169),(263,15705284733),(264,4686036011203685081191),(266,1751961284318208030),(267,72846451614926927797117018),(271,596758434229925232388485939368),(272,8301994210402390737049),(275,16175161470),(277,129205166956698),(279,105565331120219),(280,13691740314),(283,67707667889932365229047852),(284,38388006954238243504930907),(286,71032693928100012605423706),(287,106115422822563),(288,1062978718233084067),(291,1080987070099226717),(293,17114652855),(298,572018732441583707),(303,8892393622248183570633),(313,990909029768831129),(314,37783396483986387867541559),(315,1008889885723689025),(317,8707921675709484089434),(318,314474553079750582100021198876),(319,1013430876733251746),(322,69825095720985),(323,68727060783181),(325,126457259958377),(331,123153691680859),(333,105563317805113),(338,128651249803349),(340,9408920465210451878013),(345,16108069098),(348,846779545692602519),(350,8892371093803075444872),(359,2804193363119000879132),(361,21104029974469940420195047559049510942),(362,68010268698597898235109528),(366,13422788680),(367,9408924951217222000792),(368,15033401440),(371,17114734717),(373,309508586679025420711510655004),(374,16107143280),(380,1148541064509890668),(382,68727060734029),(387,2271887398270540486385826668027929),(389,16108044397),(391,69825901027375),(392,8301994215352139350172),(393,37782289553226330911752236),(395,572025878663045185),(398,1008922876978110518),(408,8523341629039725543619),(411,817078208771333556521991839763),(416,13624737989),(418,131957099831388),(419,121510330466394),(422,1053945679448416415),(423,15435964521),(427,1148546562874048637),(428,14295916634),(429,68725181472797),(435,14161297498),(438,1085496715430551642),(440,572025878663094336),(441,129206375243866),(446,4132561623149070229532),(450,4746608784610718322241546991697978),(456,103366643867800),(457,129207851720892),(458,563012083211108397),(460,581899828658995303264235626586),(461,289955471955109021017374837743229751484489),(466,1008922873153028187),(468,71334925383005320374730953),(470,864783497633407033),(471,123709890928730),(472,72241878047170969931948168),(477,1008911882130530395),(478,117110270656665),(480,563011532180070424),(481,123709890863194),(482,8855391987228580995096),(483,112713566543962),(485,123709890592858),(489,16118816505612925110376499542468296728),(492,1053955576127045723),(497,314474552858335627613573578782),(516,18777536198219978105940732323211493404),(517,7890166852870213050042148180213786),(518,4612194978517903695945),(519,990910679573143714),(521,8389304349),(523,17114652897),(525,8523497503),(526,121510330343514),(527,121510330736730),(529,873801142919979098),(535,126452360945758),(537,508960090381574223),(543,130857655820451),(545,100065759346758),(547,14462756321576257994782),(549,999920077649821786),(556,131955422748872),(558,990907380299677786),(567,127008828219545),(574,20771155060631400763291955728577126424),(579,71939757254667320955723861),(581,109959686447195),(585,8486367065098930667583),(596,66498668621149352527937626),(598,2576175537016149575729394666184748),(608,116556621914203),(617,8670983138370645147738),(620,1044962121035882659),(621,131956428636255),(626,8892402629447102455981),(628,8707921675709886980186),(629,8707921672961913077850),(630,117112149868713),(631,959373385875660949),(646,14462819362624118571073),(651,117112149827753),(653,124259109626025),(661,70126220906305177406480579),(666,314474552046665359977875750940),(683,12953542804),(685,123709353697433),(689,846779542806429787),(692,8634067133876034289754),(696,15772303523),(697,56521967976878383641018429),(704,7822284278447064465472),(706,117112149713049),(729,3800475174583698645014),(738,68312168067070583887126599),(739,1071986469458370723),(741,105564391546937),(749,8855491124150112944236),(752,495455339820146730),(762,218257487749171),(770,37783064411064565773328466),(776,1085497818096509115),(781,1013420428419637401),(801,486447590541058127),(834,17114734827),(846,7315562573),(847,123159530176595),(886,1044962120767660190),(909,213310356422684),(913,220457182003228),(919,217708402933788),(924,2878034374362090684444),(927,3219749),(928,12953542820),(930,3252501),(933,3219787),(939,140203773485214),(942,3252517),(954,69825297129527),(958,562985691710423069),(971,4132561623149539852316),(977,11275616404),(983,14295916706),(1061,15705358435),(1078,1053968769528283263),(1081,14227652630),(1083,8523522127),(1085,864791195288543289),(1087,11342733460),(1088,117110941900953),(1089,215509513912350),(1094,12953542810),(1101,216059135492124),(1109,117111680147625),(1118,12617998504),(1127,6912958543),(1132,1085473625686220960),(1137,129207784612002),(1142,8523497551),(1148,69825498570784),(1150,8523620414),(1152,572014334193713231),(1155,53332488708122),(1162,2089050),(1172,1032282),(1194,11476992165),(1201,6174711828),(1206,4169459615997977174057),(1207,51682549882905),(1209,279805884750127966435708051464),(1219,69826572509278),(1220,51683153862681),(1221,139654083698785),(1241,69826572509275),(1245,12282224793),(1249,4685909893919564898329),(1254,8523358239),(1255,8523276319),(1261,127005875265686),(1264,15503646889),(1265,12282282007),(1271,123156108107928),(1272,17114685665),(1273,129205234262179),(1274,69826169856094),(1276,9372026958920352137279),(1277,68726725288027),(1279,8523595823),(1287,8523571270),(1293,129205234262189),(1294,132507057873052),(1295,1058458075168858268),(1297,132507192090782),(1306,1085496718316200105),(1309,128654538793125),(1317,34155991619637124090069017),(1324,15772328131),(1331,105564391481393),(1332,1058449279075770522),(1333,8338932739496235008195),(1340,819747501359702073),(1342,14295769245),(1352,1906771832616264286537480967405586),(1353,1148541615004377257),(1365,76775644991607210157211760),(1373,109962438058089),(1378,131406673731742),(1384,6308929558),(1388,131957099847791),(1389,69826572197935),(1398,8523669583),(1400,17114734817),(1405,69825901109295),(1423,131407411994782),(1427,139654084771951),(1432,8389304397),(1434,50583642480708),(1436,68727060570157),(1443,1747465382480584763),(1451,123708011675801),(1452,69826572173359),(1477,117570913942362951726284822),(1478,4611978783192714027033),(1483,1085491218207809689),(1485,3800349060048760324114),(1488,14295728281),(1500,1062978720179380399),(1505,69826572460111),(1506,5704753181),(1512,12953542826),(1518,103366643744933),(1519,1751970081485447198),(1520,14832083004),(1522,69824491937865),(1524,71335294362929935181734050),(1527,68725584338964),(1528,68725584339004),(1535,8523571262),(1537,8523571222),(1548,10403119255),(1549,17114685671),(1553,31435871780643095672332324),(1554,5503574038),(1566,4132561623149070090268),(1580,13691756731),(1581,13691740324),(1590,127008828465301),(1595,68726725288021),(1598,490928097672495149),(1613,562996688169050185),(1614,562985691307679776),(1615,68725181521949),(1620,69825901322313),(1622,990909030104375449),(1629,117110606168217),(1634,3837197517698202148902),(1635,14295531673),(1647,68726725238869),(1652,140203504943311),(1653,12282355881),(1670,864779649745617045),(1679,139653682086112),(1681,123709890928812),(1700,4021732516828828614684),(1701,126455112474729),(1705,117110606168221),(1730,129206911778965),(1741,103365704229012),(1743,574472490285780533497394913416),(1748,12215083159),(1758,123159530414173),(1762,15033426015),(1764,15503868067),(1772,128658296529007),(1773,1144042963649167542),(1774,12617883817),(1787,1080990369439539262),(1788,139653682085982),(1793,8338770589565932830883),(1795,131957099831356),(1800,1144042963649233000),(1805,117111008805013),(1813,100065759666233),(1819,112162736734356),(1828,105565599539292),(1839,14227636244),(1855,4612194985665601798192),(1858,127005875363990),(1869,105565331120222),(1884,123153826062439),(1885,56630553681942),(1889,8670987630974753603747),(1898,873798943896707223),(1907,105563922063512),(1922,113261980008601),(1948,139654083764327),(1961,153824911901540238392472745097629421240338)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2c00c80030b95 0xc0a780428007 0xb7c15480428033 0x660c280030032) (w 0x232021c04b0689 0xc48a80830ab6 0x14e00c800b1c56 0x212426d84f708f9)) (q (w 0x18600189150fce 0x184421853f0819 0xc48a87f71036 0x14fc039839a80c3) (w 0xbb416e82e100ae 0x16142ad813500c2 0x2454048808300da 0x14c0288019062a))) (q (q (w 0x640058e2b0006 0x6141ab800280a3 0x1440018685172e 0x1674219840a80a7) (w 0x206c0e6817d168e 0x190442188510fc2 0xe9441586090c7e 0x21543fb804b0086)) (q (w 0xd12021c003122a 0x10c41584fd13e2 0x14400c8003122a 0xf4a021c08300a6) (w 0x206c21d840d06b6 0x20ac31f86411086 0x1fdc02583c5074a 0x105c02bc003122a)))) (q (q (q (w 0x14418a80030086 0x61404180530122 0x6600580191c56 0x34c1c980c10119) (w 0x1bdc3198685057e 0x26427b89fb02c2 0xef4006800b122a 0x3405780190006)) (q (w 0xa021c019077a 0x2c342809d05f2 0x14600180430032 0x14402b824b0339) (w 0x10c0488019062a 0x1abc1e040518006 0x144006803100ae 0xc5400189150016))) (q (q (w 0x80c02180910032 0x3440c280190006 0x612006c00b0032 0x3400189150776) (w 0x156c02089148033 0x61400680030032 0x341de887a8033 0x3922018c0190016)) (q (w 0x374018804509fa 0xc48a800b0032 0x2c006829b001a 0xc076888c8007) (w 0x1abc05683c10017 0xb44192400d9056 0x2d5c006401984a2 0xc44082d10122))))) (q (q (q (q (w 0xb4402f400d830a 0x2204006801a8063 0x2b40188003062a 0x602020c0031102) (w 0x1f8418780110272 0xdd475d80730506 0x104c20d8c9b10a2 0x206c231885b11da)) (q (w 0x68c18a80910062 0x1042bb81351056 0x20c00680031102 0x2b641ca88548023) (w 0x381c288850f059e 0xa84008885b02c2 0xc440882b062a 0x460068083026a))) (q (q (w 0xf1431f86410625 0x2d5c00182a1074a 0xc540488011122a 0x2204415800d05a2) (w 0xad2008c1850006 0xc16883250352 0xa006c00d0022 0x191c275401186da)) (q (w 0x77c53485ad18b2 0x15a41af84228063 0x316407b841f093a 0x1b42c28ba110fe) (w 0x10e03580108083 0xa2a022c16b03a9 0x10c056405193c2 0x106001804100a7)))) (q (q (q (w 0xc202bc0210de9 0x134c043403181da 0x17e10680ed008a 0x14402f89e11c21) (w 0x1460018041039e 0xecc1a9855b1cbd 0x17ec00a84bd08aa 0xa46d480ab00aa)) (q (w 0x186c0e0802b00ca 0x542fd8037097a 0x8c200ac0510082 0xa61b3845d06e6) (w 0xde07680310796 0x2f941f1405f841a 0x206c4e682cb08c6 0x186415880b10a6))) (q (q (w 0x207c4e788770049 0x2f9401240658fb2 0x214c3f0855d08c6 0x143c38d80651d36) (w 0xb3416581611056 0x156c006880b0dea 0x216c001805f0042 0x6140208051002a)) (q (w 0x9604880f8802b 0x29407c40418d5e 0x14600a86af0122 0x54028855b0081) (w 0x108c0fd4015830a 0xd740158e3702da 0x32b424d841d083e 0x1060368359096e)))))) (q (q (q (q (q (w 0x14a028c0931011 0x9ca032c0030082 0x2e8415f8c5917c2 0x19e35780250006) (w 0x192035c00d045d 0xc402b406580ce 0xc5d087a3057e 0x14c00a806780da)) (q (w 0x13dc654884480a7 0xafc5ee8cba80e7 0x32403986f70107 0x3402983bd0006) (w 0x1ce42d801500ca 0x20243ef82ff17fd 0x2ca043c00d09ee 0x23637981610c66))) (q (q (w 0x23427b8087109d 0x3400183bd00e6 0x3e4029801500ca 0x14e357809100a6) (w 0x1960188367042d 0xa2039c1d70575 0x21b4014c0ed0062 0x2404256403189e2)) (q (w 0x202c42888530596 0x20ac28780879096 0x13c403280210dea 0x42046cd4b0006) (w 0x4637b8161057e 0x1f442d808d811a 0x1040298015001a 0xc4001407d8006)))) (q (q (q (w 0x3b403980288063 0x1bdc0b082bf00e7 0xf8a018c0030062 0x1f94049c877139a) (w 0xb2c03f8124812f 0x20ac40587e110a6 0xa401086f5001a 0x97a04cc00309e2)) (q (w 0x26437981610c66 0x3400180410062 0xc6029807d10b6 0x2e8410382db0441) (w 0xc012807d998e 0xc601880530d5e 0x19401080610de9 0x216c001801109e2))) (q (q (w 0xc4029800d00ce 0x90402b4011802a 0x348c24f834107fe 0x255410382bf18b2) (w 0x12cc6638ba10f46 0x9402bc00300da 0x14c00a86af0022 0x402008c1850062)) (q (w 0x841d280110d0a 0x6140088685122a 0x46a008c01115e2 0xd7c25440158b5a) (w 0x13c427b849d06e6 0x161418588430dee 0x1b400880fd10fe 0xc5d08c59057e))))) (q (q (q (q (w 0x124a018c3bd004b 0x216c6fb89f91d72 0xf843914053922a 0x3643a981f7099a) (w 0x35437b853f08d6 0xa8427b89fb120e 0x14c030c8430006 0x14e00680110062)) (q (w 0x20ac42183171015 0x14e006885b00a6 0x1c4c38889bb1589 0x18448a805280cb) (w 0x1d1419b805a80a7 0x38c011872f0f12 0x14a02dc091090a 0x9ec185406193c2))) (q (q (w 0xb2c20440678c66 0x23f440289ff0606 0x2660068c770a92 0x1a7c56d82cb0391) (w 0x39c04c88091052 0x19c37a86f3048e 0x19442d80ef000a 0x3403080310022)) (q (w 0x18600180531376 0x216c37b85731085 0x11ac025800300ca 0x202018c03100c2) (w 0x12e0fd834706b2 0x32c03380830de9 0x10403680530096 0x29400880250006)))) (q (q (q (w 0x3418b8050804b 0x216c42180251056 0xec1e24041922a 0x20ac018800d0122) (w 0x210c00880250082 0x190402d86f6804b 0x182404883c50c7e 0x20ac27e84650616)) (q (w 0xd9c1cc40318022 0x1546cd403b808a 0xf0c1e5896318b2 0x94001803b09e2) (w 0x154c21783c08077 0x106415809110b6 0x33ac5498ce91e09 0x20ac185803b0082))) (q (q (w 0xee00880250ab6 0x1c8c10a87590261 0x1fc3848c7d0e36 0xa3c3be870b1662) (w 0x1f8442d880b05fe 0x20ac2bb800d0122 0x12e01d80250ab6 0x2142028c0910781)) (q (w 0x14440587e104ea 0x20ac01d804b122a 0xee012800d0ab6 0x21543208adb0a69) (w 0x118c4058c9f139a 0x245404f882b10b6 0x12e012800d0022 0x1c1c32e85c70f45))))))) (q (q (q (q (q (q (w 0x216c020855300da 0x4418586330006 0x15a020c04b0076 0x146012800300fa) (w 0x96c394873f02cd 0x5e40b18013034a 0x1f2c235806912e6 0x299c40587e110a2)) (q (w 0x24443d88550c82 0x12c01d800d0022 0x2fa42d58ed48027 0xa0c4dd87570b8e) (w 0xec02080130502 0x18cc00880030616 0xee00880be8027 0xbaa020c01110a9))) (q (q (w 0x21dc20d804b95b6 0x1bd45e284631016 0x3401d82fd0026 0x156c41580539252) (w 0x82202bc041004a 0x156c009c03b0026 0xee0288057004a 0xec41580530081)) (q (w 0x14c01d801280a7 0xee56d80388027 0x14e012809f1055 0x106c025800d1015) (w 0x1bd443b8bc505fa 0x104029892908c6 0x202c64f803a8097 0x2454415885b0c82)))) (q (q (q (w 0x12c012809f001a 0x156c028400d8082 0x171c4714025804a 0x121a01dc5a50d2a) (w 0xc2c4158b1f0aa6 0x94237800d0022 0x92c42d80131376 0x1ac00640418026)) (q (w 0xec01840418082 0x104319830b10b6 0x3400180110026 0x3600680250412) (w 0x612008c22f10b5 0x3b4118400d801a 0x4e1ac800301ee 0x155a012c02110aa))) (q (q (w 0xc6001823f1b0a 0x348c042403b8042 0x181440d88430083 0x216c23585531952) (w 0x84001820d0c12 0x954431404b804a 0x96c12e808e80a3 0x15442aa803d0956)) (q (w 0x1efc4c4807b08d6 0x12c405822f0fd6 0x1824006803b00a2 0xa6a012c0250042) (w 0x215400680250076 0x943428854804b 0x5ac0c340258042 0x14f41d7823d035e))))) (q (q (q (q (w 0x26cc4c3884306b2 0x84001885b1316 0x171201dc8510d5e 0xe4c2778443017a) (w 0x155c1c88bd109da 0x3416888ab111a 0x12e48a846b0006 0x5cc388865d03c9)) (q (w 0x14e28d82810b32 0x3d4c5cd82331719 0xddc01e825b04ba 0x1f84221807b0b66) (w 0x12c14d880b00a6 0x24542358133119e 0x19043da88510076 0x8400680250c7e))) (q (q (w 0x214c6ec8238804b 0x214a01dc84b10b6 0x2154428885b0422 0x112c29e8df8807b) (w 0x1f82025c41f078e 0x1ed4029c85b050a 0x13c1888e1080af 0x67c45580250096)) (q (w 0x155c27784ed14fa 0x12e018800305a2 0x1c5e880331475 0xc40258915111a) (w 0x1d0453e855709de 0xada018c00305a2 0xd6452c85710846 0x34342c940338006)))) (q (q (q (w 0xe2401a8a6b088a 0xac1af83c906a2 0xe4c13f806f09de 0x145c0228ddd04ce) (w 0x210c029800d0006 0x13c415f803309ee 0x343da86f30dea 0x3842019c031004a)) (q (w 0xc0cf8d1f0082 0xcc6ed803d0066 0x233c39c40338062 0x202c0998b3903f2) (w 0x140c3da885510a2 0x3434286f30a02 0xcc48a8031004a 0x1ce40bf87e0806b))) (q (q (w 0x214c09988cf0596 0x1bd43da88511016 0x12437985010a06 0x940068003006a) (w 0x9601989150062 0x120c0fb83eb0625 0x13f400182a10dee 0x7745e8403188ca)) (q (w 0x214c6ec85e08067 0xb3c0f5885110b6 0x13f401886f2806b 0x8f407283ca8063) (w 0xc40e3800b0036 0x34012882b062a 0xd2005c0030066 0x1bd40b085110a1e)))))) (q (q (q (q (q (w 0xd601080030542 0x9418a882b0016 0x10602f80428017 0x30f4379404b8006) (w 0x2fc464f82cb0906 0x104405846b09fa 0x182400186af1056 0x278a020c00b004a)) (q (w 0x14f411e8ad1031a 0x13c428381af1086 0x14e001804506ce 0x70c01c8b5910a9) (w 0x1a746a481f711da 0xa8437986f710b6 0x20ac20984630006 0xbfc09188548073))) (q (q (w 0x343da885b0de2 0x17d41bb885080b7 0xb2c397871b1716 0x3094405805b0dea) (w 0x14c3f0807b10e6 0x104c01c84fd0a1e 0x1ed414d882b08c6 0x2c012800d0082)) (q (w 0x143c043885a8083 0x9437a81611056 0x2e02080210016 0xb2020c0251055) (w 0x1e243a9810b0666 0x1bcc1f580230e46 0x120c16682cb17de 0xc15080310dee)))) (q (q (q (w 0x104011c46509fa 0xb600589150c12 0x2c01680d71229 0xb4445e400b804a) (w 0x4fc2a9884e804b 0x94001402d801a 0x25540a440318016 0x3dc0768c590576)) (q (w 0x158c42d404186b2 0xc14b86f7057e 0x288c08b83b080a7 0x12bc22a840f0b8e) (w 0x1efc183882480b7 0x17e245800d0fa6 0x16c50e80e90b2d 0x17c2578455081e))) (q (q (w 0x14c2bb801709e2 0x1abc00683ad00a2 0xc400580410c12 0x286c69140618006) (w 0x18cc15f805f00b6 0x5c03086f30dee 0xeb402880530aee 0x10430486af001a)) (q (w 0x10600180310016 0x10a011c0231055 0xb6404a40518082 0x3b402880290796) (w 0x182402080230006 0xfe01f82d28053 0xfc57d8adb10bd 0x4b40e58c9d11f2))))) (q (q (q (q (w 0x343da884310b6 0x255400a40419016 0xd64168811d0292 0x8ec08c811e802b) (w 0x2bb43e588551e72 0xeb4020857700a3 0x1ed400180151016 0x2144014800b001a)) (q (w 0x78c11e401590b6 0xcc168803909e2 0x5418a801b0006 0x3c026401b8052) (w 0x14442f87cd1672 0x343da800b0826 0x202c020857710b6 0x54415801b075a))) (q (q (w 0x3e00680290016 0xefc00f85010171 0x14340008a910e96 0x283c476830100ea) (w 0xa845ff8c030aa6 0x216c099846b0006 0x1ed430480311016 0x27d2000c00f001a)) (q (w 0x216c4298dd901c2 0x3e425802110a2 0x20b200ac00106b2 0xc1508837070a) (w 0x400a8315006a 0x4056401b8016 0x6c0058015011a 0x8401d401590b6)))) (q (q (q (w 0x401e80150002 0x1f840bc8cc48003 0xa8416787cb10a2 0x245437985030a02) (w 0x40248a790dea 0x84005800d0006 0x190c03b8882802b 0x214c3f080551846)) (q (w 0x5943da87cb10a2 0xb2c132889b04ce 0x140c280884b002a 0x1bd415f89150de6) (w 0x34001804914f2 0x434280210016 0x1ebc0b88148802b 0xc16889f301ca))) (q (q (w 0x59c525401b8016 0x1cbc0bd81770eba 0x4cc4678b8d0e72 0x21545338b39050e) (w 0x1ed43e588511016 0xeb400a8001122a 0x8c005800d0036 0x600089150c12)) (q (w 0x401080310bb5 0xa000c00b002a 0xc012800b8032 0x660068056802b) (w 0x28d400dc22f044d 0x7e00a80130002 0xc2f68611043d 0xaf401340258b4a)))))))) (q (q (q (q (q (q (w 0x139469184af04fe 0x316a013c5a50d06 0x1e8c0b88e1b0792 0x184400186290b8e) (w 0x169434184e5003e 0x10a00fc0030002 0x169434184e5006e 0x8c000801f0006)) (q (w 0x95200fc609003e 0x1c6c42d80298356 0x108c03c40318596 0x1b846e48c6d0b4e) (w 0x1bcc278803586b2 0xc000801f0042 0x1c6c0d588528073 0x39c42d880b0596))) (q (q (w 0x1bcc01c85010dea 0xe600f8021002a 0x1bd4165809310a5 0x54405885b0042) (w 0x5600f80391056 0x1c200fc1210001 0x11c00c403995b6 0x316200fc001003e)) (q (w 0xd437080a3083e 0x7c001803b86b2 0x2c9c1ca403d8002 0x58400e8503059e) (w 0xc5445583db0dea 0x5400680030542 0x7c01089e1007a 0x44f0815f0002)))) (q (q (q (w 0xae200ec01f002a 0xb44132828312aa 0xa2020c00d0006 0x4cc22340298072) (w 0x21ac438896d08d6 0x1c6c01487d30f7e 0x140440582cb1136 0x343798e070a06)) (q (w 0x8400a80010b62 0x7e00e803d003e 0x7400f80410031 0x25bc3d94019807a) (w 0x8f434f853d063a 0x1bcc2788507021a 0x3401984e90c66 0x39fc42a401d8006))) (q (q (w 0xb3c0f78853164e 0x62c761401f8a1e 0x36f2014c5a502d6 0x57a019c4f1047a) (w 0x341c8403993c2 0x78a01ec00305a2 0xcc37b404185a2 0xadc11582bf06ce)) (q (w 0x18cc0338bb90196 0x7c2019c0030002 0x401986f5057e 0x8c00c80150006) (w 0xf5a019c0190c12 0xfbc20c83a70dda 0x112c16a859108b2 0x3a1405a40439dce))))) (q (q (q (q (w 0x17415b8c190086 0xf4278800d1b7a 0x30644ed40438006 0x340218367056e) (w 0xa8400f40438006 0x58470380e70006 0xc5441580150066 0xafc021815f0032)) (q (w 0xcc0b080151c0e 0x58426080010032 0x6ea00ac0190066 0x10fc47140198326) (w 0x245200fc5a50d2a 0x400f802100c6 0x8a000c003002a 0x400a89150c12))) (q (q (w 0x5448a800101ae 0xb640394001830a 0x119402c4015806e 0xce1f58d488047) (w 0xadc15a80c5143d 0x4ac13e403798b2 0x8dc5e181cb007e 0x2aac0458adb1672)) (q (w 0x27bc46c403f801a 0xc4400682d1056e 0x29f40cf823f0f5e 0x2fc6a580030516) (w 0x2f8420140438002 0xc62c82bf0792 0x386c04480c68093 0x11443658a230092)))) (q (q (q (w 0xc62c83610c8e 0xec2024c0010baa 0x100c36a8491036a 0xd7408183c908a2) (w 0x1bc70d8a1d0056 0x145c024826504ce 0xc10685d5008a 0x405f8d4b0516)) (q (w 0x1140218010808b 0x11600080bf0026 0xadc1a68007001d 0x9940b58e1b0a2e) (w 0x1bd415f826700de 0xc6a580450042 0x10c0228ddb0002 0x1e00080bf05ce))) (q (q (w 0x46a5800b017d 0x2cc42098796801f 0x1bdc379860903ee 0x20ac1a78dbd02c2) (w 0x10e0c28001000e 0x2fc466f802306f9 0x5427e83c1166a 0xf8a00ac0030c12)) (q (w 0x106c429880b0596 0x8e37a846310ee 0x216c02180150042 0x1c415834f017e) (w 0x3e0078001030a 0x3c48a86850549 0x2fc0c280071056 0x4c01d40078002)))))) (q (q (q (q (q (w 0x6a007c0070006 0x6e0058007008e 0x6c01080310de9 0x16c428185011016) (w 0x3c00586af000e 0xc600687b48017 0x3c005801b02c1 0x3e00e80068017)) (q (w 0xc168800d03a5 0xb61b8802c8037 0x12a01dc00b0035 0x27345ef40438016) (w 0x1264f08006808b 0xbfc384804510a5 0x1c6c024885b012e 0x1bd428785110596))) (q (q (w 0x84405882b02c2 0x10e01d800b0086 0xc44e180151085 0x1abc113880b1056) (w 0x35c021803b0016 0x2e173800b0086 0xcc2018c121000d 0x155c1b08e1b0792)) (q (w 0x1c01487af1156 0x278401880110006 0x1c0058001026a 0x1c1b3801c8023) (w 0x2cd40718032803b 0x2fbc27e8bf10de6 0xc1508315003a 0xc63ba8580803b)))) (q (q (q (w 0x14f40d783c3006d 0x2c1b3803f0062 0x1c4f080030052 0x7442d822f001a) (w 0x27843f080111056 0x4600380030052 0xdfc6cf81b50649 0x155c3d780a31c36)) (q (w 0xb4411f87411156 0x4d400385d50006 0x1240af401d8002 0x6c008800b003a) (w 0x2c00380110072 0xf641d4802a8023 0x62c26c8e031aa6 0x9fc00485a902d6))) (q (q (w 0x1bcc15f84f1009e 0x7c01082b31c0e 0x1c00189150baa 0x2c00081350022) (w 0x58460d80068013 0x2454004882b09fa 0xc5401240098022 0x11c0098027005a)) (q (w 0x216c00680170006 0x40028abb000e 0x104007400b8012 0xc5401e8015005a) (w 0x14001885b0226 0x24000800b1056 0x36f46e28276801f 0x20ac00780150116))))) (q (q (q (w 0x44c002800d0016 0x2e004800110b6 0x1c0018035041e 0xc42007c0530016) (w 0x1bc2468e1b02da 0xd8462c8c5b04ce 0x12bc22a81550a56 0x1c2ea8003001e)) (q (w 0x2aec002800d002e 0x210a007c0090002 0x31dc0b084fd0032 0x2aec00280170006) (w 0x34003800b0042 0x24000800f1056 0x84007882b0046 0x14173885b0016))) (w 0xbc0c280090002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h58 h59 h61 h64 h89 h90 h92 h95 h107 h114 h122 h123 h125 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4089,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1095 70),(R u70 Z1951 70),(R Z2695 u114 114)⟩,⟨(R Z495 u3 3),(R (R (R (R Z1370 u89 89) u92 92) u95 95) u123 123),Z2117,Z2832⟩,⟨(R u7 Z691 7),Z1543,Z2337,(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z919 u3 3),Z1778,Z2466,Z3642⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4109,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1142 71),(R u71 Z1997 71),Z2738⟩,⟨Z564,Z1428,(R u43 Z2183 43),Z2850⟩,⟨Z739,Z1627,Z2362,Z3321⟩,⟨(R Z950 u67 67),Z1830,(R u57 Z2505 57),Z3854⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4139,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1191,(R Z2035 u8 8),Z2768⟩,⟨Z612,Z1483,Z2269,Z2892⟩,⟨Z781,(R u65 Z1673 65),Z2384,Z3390⟩,⟨(R Z1003 u92 92),Z1879,Z2624,Z4033⟩⟩,⟨⟨⟨Z451,Z4156,Z451,Z451⟩,(R u57 Z1235 57),Z2064,Z2808⟩,⟨(R u6 Z648 6),Z1517,Z2315,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨(R u65 Z837 65),Z1730,Z2411,Z3500⟩,⟨(R Z1051 u69 69),(R u6 Z1915 6),Z2657,(R (R Z4070 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4094,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1102 70),(R u7 Z1967 7),Z2700⟩,⟨Z512,(R (R (R Z1374 u89 89) u95 95) u123 123),Z2148,Z2836⟩,⟨(R u7 Z700 7),Z1547,Z2342,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z926,(R (R Z1797 u67 67) u107 107),Z2476,Z3670⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4115,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R u71 Z2003 71),(R Z2747 u125 125)⟩,⟨(R Z576 u92 92),Z1434,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z2856⟩,⟨Z751,(R (R Z1637 u95 95) u128 128),Z2367,Z3352⟩,⟨(R Z976 u148 148),Z1846,(R u121 Z2529 121),Z4017⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4143,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1198,Z2042,Z2783⟩,⟨Z619,Z1491,Z2276,Z2904⟩,⟨(R Z789 u72 72),(R u65 Z1681 65),(R u43 Z2388 43),Z3420⟩,⟨Z1022,Z1884,(R Z2641 u123 123),Z4040⟩⟩,⟨⟨⟨(R u90 Z459 90),Z4160,(R u90 Z459 90),(R u90 Z459 90)⟩,(R (R (R u90 (R Z1319 u89 89) 90) u92 92) u122 122),(R u57 Z2074 57),Z2812⟩,⟨(R u70 Z661 70),Z1522,(R Z2325 u125 125),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨Z872,(R (R Z1745 u66 66) u114 114),Z2422,Z3524⟩,⟨Z1057,(R u6 Z1923 6),Z2667,Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4098,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1116 7),(R u7 Z1974 7),Z2713⟩,⟨Z527,Z1383,Z2156,Z2840⟩,⟨(R u7 Z706 7),Z1553,Z2348,(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128)⟩,⟨Z933,Z1805,(R Z2484 u128 128),Z3746⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4119,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1170,Z2016,(R Z2752 u125 125)⟩,⟨Z580,(R (R Z1454 u61 61) u157 157),Z2261,Z2863⟩,⟨(R Z761 u8 8),(R u1 Z1644 1),Z2372,Z3376⟩,⟨Z981,Z1850,Z2594,Z4021⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z4147 u50 50) u114 114),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1207,Z2049,Z2794⟩,⟨(R Z628 u69 69),(R u90 Z1508 90),(R (R Z2300 u61 61) u173 173),(R Z2909 u128 128)⟩,⟨(R u1 Z795 1),Z1687,(R u43 Z2393 43),Z3443⟩,⟨Z1034,Z1892,(R Z2645 u123 123),Z4046⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4164,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1328,(R u57 Z2081 57),Z2817⟩,⟨(R u70 Z670 70),Z1531,Z2329,Z3178⟩,⟨(R (R Z894 u66 66) u114 114),(R u43 Z1751 43),(R Z2431 u107 107),Z3586⟩,⟨(R u6 Z1073 6),(R u70 Z1938 70),Z2681,Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4105,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),(R u71 Z1988 71),(R (R Z2725 u61 61) u181 181)⟩,⟨(R (R Z552 u44 44) u140 140),Z1393,(R Z2166 u122 122),Z2845⟩,⟨(R u71 Z723 71),(R (R Z1609 u64 64) u160 160),Z2358,Z3317⟩,⟨Z942,(R (R Z1824 u44 44) u164 164),Z2488,Z3817⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4132,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1178,Z2025,Z2757⟩,⟨(R Z601 u5 5),(R (R Z1478 u95 95) u125 125),Z2265,(R (R Z2883 u64 64) u184 184)⟩,⟨Z772,(R u1 Z1653 1),Z2380,Z3384⟩,⟨(R Z998 u92 92),Z1866,(R (R Z2618 u59 59) u179 179),Z4027⟩⟩,⟨⟨⟨Z434,(R (R Z4151 u50 50) u114 114),Z434,Z434⟩,(R u57 Z1229 57),(R Z2060 u72 72),(R Z2804 u114 114)⟩,⟨(R u6 Z641 6),(R u90 Z1512 90),Z2306,(R u57 Z2927 57)⟩,⟨(R u65 Z824 65),(R (R Z1716 u2 2) u50 50),Z2398,Z3472⟩,⟨Z1041,(R Z1904 u69 69),Z2653,Z4065⟩⟩,⟨⟨(R u43 Z481 43),(R (R Z1344 u59 59) u155 155),(R u121 Z2100 121),Z2821⟩,⟨(R u70 Z677 70),Z1538,Z2333,Z3204⟩,⟨Z907,(R u43 Z1763 43),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u70 Z1086 70),(R u70 Z1946 70),Z2691,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4090,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1097 70),Z1952,(R Z2696 u114 114)⟩,⟨Z501,(R (R (R (R Z1371 u89 89) u92 92) u95 95) u123 123),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2833⟩,⟨(R u7 Z694 7),Z1544,Z2339,Z3211⟩,⟨(R Z921 u3 3),Z1784,Z2468,Z3651⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4111,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1146 71),(R u71 Z1999 71),Z2739⟩,⟨Z566,Z1430,(R u43 Z2185 43),Z2853⟩,⟨Z745,(R (R Z1634 u92 92) u95 95),Z2363,Z3327⟩,⟨Z951,Z1837,(R u57 Z2506 57),Z3866⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z4140 u50 50) u114 114),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1193,Z2038,(R Z2776 u50 50)⟩,⟨Z613,Z1484,(R Z2271 u107 107),Z2895⟩,⟨Z784,(R u65 Z1675 65),Z2385,Z3412⟩,⟨Z1004,Z1880,Z2632,Z4034⟩⟩,⟨⟨⟨(R u90 Z453 90),Z4157,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u90 Z1312 90),(R u57 (R u43 Z2067 43) 57),Z2809⟩,⟨(R u6 Z650 6),(R u90 Z1518 90),Z2317,Z3052⟩,⟨(R Z840 u89 89),(R (R Z1742 u66 66) u114 114),Z2412,Z3501⟩,⟨(R Z1053 u69 69),(R u6 Z1918 6),Z2664,Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4095 u50 50) u114 114),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1103 70),(R u7 Z1968 7),Z2703⟩,⟨(R (R Z522 u67 67) u107 107),Z1380,Z2150,Z2837⟩,⟨(R u7 Z701 7),Z1549,Z2343,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z928,(R (R Z1798 u67 67) u107 107),Z2479,Z3689⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4116 u50 50) u114 114),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1158 u95 95),(R u71 Z2004 71),(R Z2748 u125 125)⟩,⟨(R Z577 u92 92),Z1445,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z2857⟩,⟨Z755,(R (R (R Z1638 u92 92) u95 95) u128 128),Z2368,Z3372⟩,⟨(R Z977 u148 148),Z1847,(R u121 Z2531 121),Z4018⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4144,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1200,Z2043,Z2787⟩,⟨Z622,Z1496,Z2278,(R Z2906 u128 128)⟩,⟨(R Z790 u72 72),(R u65 Z1682 65),(R u43 Z2389 43),Z3422⟩,⟨(R Z1025 u5 5),Z1886,(R Z2642 u123 123),(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨⟨Z460,Z4161,Z460,Z460⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u57 (R u43 Z2076 43) 57),Z2813⟩,⟨(R u70 Z664 70),Z1523,(R Z2326 u125 125),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R u90 Z873 90),Z1746,Z2424,Z3545⟩,⟨(R u6 Z1065 6),(R u6 Z1924 6),Z2678,Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4100,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1118 7),(R u7 Z1976 7),(R (R Z2721 u61 61) u181 181)⟩,⟨Z528,Z1384,Z2158,Z2841⟩,⟨(R u71 Z714 71),Z1555,Z2351,(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128)⟩,⟨Z935,Z1806,(R Z2485 u128 128),Z3749⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4120,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1172,Z2019,Z2753⟩,⟨Z590,Z1462,Z2262,Z2866⟩,⟨Z768,(R u1 Z1647 1),Z2374,Z3378⟩,⟨Z984,Z1851,Z2610,Z4024⟩⟩,⟨⟨⟨(R Z417 u89 89),(R (R Z4148 u50 50) u114 114),(R Z417 u89 89),(R Z417 u89 89)⟩,(R Z1210 u72 72),Z2051,(R Z2800 u114 114)⟩,⟨Z633,Z1509,(R (R Z2301 u61 61) u173 173),(R Z2910 u128 128)⟩,⟨(R u1 Z804 1),Z1693,(R u43 Z2394 43),Z3446⟩,⟨Z1035,Z1895,(R Z2646 u123 123),Z4047⟩⟩,⟨⟨⟨Z474,Z4165,Z474,Z474⟩,Z1334,(R u57 Z2083 57),Z2818⟩,⟨(R u70 Z673 70),Z1535,Z2330,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z898,Z1752,(R Z2433 u107 107),Z3602⟩,⟨(R u6 Z1074 6),(R u70 Z1940 70),Z2682,Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4106 u50 50) u114 114),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1129 7),(R u71 Z1991 71),(R (R Z2726 u61 61) u181 181)⟩,⟨(R (R Z553 u44 44) u140 140),Z1394,(R Z2167 u122 122),Z2846⟩,⟨(R u71 Z727 71),(R (R Z1610 u64 64) u160 160),Z2359,Z3318⟩,⟨(R Z945 u67 67),(R (R Z1825 u44 44) u164 164),(R u57 Z2499 57),Z3823⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4133 u50 50) u114 114),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1181,Z2028,Z2761⟩,⟨(R Z602 u5 5),(R (R Z1479 u89 89) u125 125),Z2266,(R (R Z2884 u64 64) u184 184)⟩,⟨Z775,(R u1 Z1656 1),Z2381,Z3385⟩,⟨(R Z999 u92 92),Z1869,(R (R Z2619 u59 59) u179 179),Z4028⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),(R (R Z4152 u50 50) u114 114),(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u57 Z1231 57),(R Z2061 u72 72),(R Z2805 u114 114)⟩,⟨(R u6 Z642 6),(R u90 Z1513 90),Z2307,(R u57 Z2928 57)⟩,⟨(R u65 Z828 65),Z1720,(R u43 Z2399 43),Z3473⟩,⟨Z1043,Z1905,Z2654,Z4066⟩⟩,⟨⟨(R u43 Z484 43),(R (R Z1345 u59 59) u155 155),(R u121 Z2107 121),Z2823⟩,⟨(R u70 Z679 70),Z1539,Z2334,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z911,(R Z1769 u3 3),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3633⟩,⟨(R u70 Z1089 70),(R u70 Z1947 70),Z2692,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1099 70),Z1958,(R Z2697 u114 114)⟩,⟨Z503,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2834⟩,⟨(R u7 Z695 7),Z1545,Z2340,Z3231⟩,⟨(R Z924 u3 3),(R (R Z1794 u67 67) u107 107),Z2470,Z3661⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4112,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R u71 Z2000 71),Z2742⟩,⟨(R Z574 u92 92),Z1431,(R u43 Z2188 43),Z2854⟩,⟨Z746,(R (R (R Z1635 u92 92) u95 95) u128 128),Z2365,Z3328⟩,⟨(R Z973 u148 148),Z1839,(R u121 Z2525 121),Z3868⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4141,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1194,Z2039,Z2781⟩,⟨Z616,Z1485,(R Z2273 u107 107),Z2897⟩,⟨(R Z786 u72 72),(R u65 Z1676 65),Z2386,Z3415⟩,⟨Z1013,Z1881,Z2636,Z4035⟩⟩,⟨⟨⟨Z454,Z4158,Z454,Z454⟩,(R (R (R u90 (R Z1317 u89 89) 90) u92 92) u122 122),(R u57 Z2070 57),Z2810⟩,⟨(R u6 Z651 6),(R u90 Z1519 90),Z2320,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨Z845,(R (R Z1743 u66 66) u114 114),Z2416,Z3505⟩,⟨(R Z1054 u69 69),(R u6 Z1920 6),Z2665,Z4072⟩⟩⟩,⟨⟨⟨⟨Z141,Z4096,Z141,Z141⟩,Z1105,(R u7 Z1971 7),Z2704⟩,⟨(R (R Z525 u67 67) u107 107),Z1381,Z2152,Z2838⟩,⟨(R u7 Z703 7),Z1550,Z2345,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z929,Z1799,(R Z2482 u128 128),Z3690⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4117,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1163,Z2005,(R Z2750 u125 125)⟩,⟨(R Z578 u92 92),(R (R Z1450 u61 61) u157 157),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z2858⟩,⟨Z758,(R (R Z1639 u92 92) u128 128),Z2369,Z3373⟩,⟨Z978,Z1848,(R u121 Z2532 121),Z4019⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4145,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1202,Z2045,Z2788⟩,⟨Z625,Z1497,(R (R Z2297 u61 61) u173 173),(R Z2907 u128 128)⟩,⟨(R Z791 u72 72),(R u65 Z1684 65),Z2390,Z3425⟩,⟨(R Z1027 u5 5),Z1889,Z2643,Z4042⟩⟩,⟨⟨⟨(R u90 Z463 90),Z4162,(R u90 Z463 90),(R u90 Z463 90)⟩,(R (R (R u90 Z1321 90) u92 92) u122 122),(R u57 (R u43 Z2078 43) 57),Z2814⟩,⟨(R u70 Z667 70),(R u90 Z1525 90),(R Z2327 u125 125),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨(R u90 Z876 90),(R u43 Z1748 43),(R Z2429 u107 107),Z3546⟩,⟨(R u6 Z1067 6),(R u6 Z1925 6),Z2679,Z4077⟩⟩⟩,⟨⟨⟨⟨Z187,Z4101,Z187,Z187⟩,(R u7 Z1120 7),(R u7 Z1977 7),(R (R Z2722 u61 61) u181 181)⟩,⟨(R (R Z550 u44 44) u140 140),Z1385,Z2161,Z2843⟩,⟨(R u71 Z717 71),Z1587,Z2356,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨Z937,(R (R Z1820 u44 44) u164 164),(R Z2486 u128 128),Z3756⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4121,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1174,Z2022,Z2755⟩,⟨Z596,(R (R (R Z1476 u89 89) u95 95) u125 125),Z2263,(R (R Z2880 u64 64) u184 184)⟩,⟨Z769,(R u1 Z1649 1),Z2377,Z3380⟩,⟨Z989,Z1852,(R (R Z2615 u59 59) u179 179),(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨Z421,(R (R Z4149 u50 50) u114 114),Z421,Z421⟩,(R Z1212 u72 72),Z2054,(R Z2801 u114 114)⟩,⟨(R u6 Z635 6),Z1510,(R (R Z2302 u61 61) u173 173),(R Z2911 u128 128)⟩,⟨(R u1 Z808 1),Z1695,(R u43 Z2395 43),Z3469⟩,⟨Z1037,(R Z1900 u69 69),Z2647,Z4063⟩⟩,⟨⟨⟨(R u43 Z478 43),Z4167,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1336,(R u121 Z2096 121),Z2819⟩,⟨(R u70 Z674 70),Z1536,Z2331,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z902,(R u43 Z1754 43),(R Z2434 u107 107),Z3610⟩,⟨(R u6 Z1076 6),(R u70 Z1941 70),Z2683,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4107,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1130 7),(R u71 Z1993 71),Z2729⟩,⟨Z554,Z1395,(R Z2168 u122 122),Z2847⟩,⟨(R u71 Z730 71),(R (R Z1612 u64 64) u160 160),Z2360,Z3319⟩,⟨(R Z947 u67 67),Z1826,(R u57 Z2502 57),Z3824⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4136,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1184 u8 8),(R Z2033 u8 8),Z2762⟩,⟨Z609,(R (R (R Z1480 u89 89) u95 95) u125 125),Z2267,(R (R Z2885 u64 64) u184 184)⟩,⟨Z777,(R u1 Z1658 1),Z2382,Z3386⟩,⟨(R Z1001 u92 92),(R Z1874 u5 5),(R (R Z2620 u59 59) u179 179),Z4030⟩⟩,⟨⟨⟨Z448,Z4153,Z448,Z448⟩,(R u57 Z1232 57),(R Z2062 u72 72),Z2806⟩,⟨(R u6 Z644 6),(R u90 Z1514 90),Z2309,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u65 Z830 65),Z1721,(R u43 Z2401 43),Z3489⟩,⟨Z1045,(R u6 Z1912 6),Z2655,Z4068⟩⟩,⟨⟨(R u43 Z490 43),(R (R Z1346 u59 59) u155 155),(R u121 Z2109 121),Z2824⟩,⟨Z682,Z1540,Z2335,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z913,Z1773,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u70 Z1091 70),(R u70 Z1949 70),Z2693,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4093,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1100 70),(R u7 Z1965 7),(R Z2699 u114 114)⟩,⟨Z506,(R (R (R Z1373 u92 92) u95 95) u123 123),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2835⟩,⟨(R u7 Z697 7),Z1546,Z2341,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z925,(R (R Z1796 u67 67) u107 107),Z2474,Z3663⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4114,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),(R u71 Z2002 71),Z2745⟩,⟨Z575,Z1433,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z2855⟩,⟨Z749,(R (R (R Z1636 u92 92) u95 95) u128 128),Z2366,Z3351⟩,⟨(R Z975 u148 148),Z1842,(R u121 Z2528 121),Z4015⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4142,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1196,Z2040,Z2782⟩,⟨Z618,Z1490,(R Z2274 u107 107),Z2898⟩,⟨(R Z787 u72 72),(R u65 Z1679 65),(R u43 Z2387 43),Z3417⟩,⟨Z1019,Z1883,Z2639,Z4037⟩⟩,⟨⟨⟨(R u90 Z457 90),Z4159,(R u90 Z457 90),(R u90 Z457 90)⟩,(R (R (R u90 (R Z1318 u89 89) 90) u92 92) u122 122),(R u57 Z2072 57),Z2811⟩,⟨(R u6 Z653 6),(R u90 Z1520 90),(R Z2323 u125 125),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨(R (R (R Z870 u2 2) u26 26) u50 50),(R (R Z1744 u66 66) u114 114),Z2418,Z3517⟩,⟨(R Z1056 u69 69),(R u6 Z1921 6),Z2666,Z4073⟩⟩⟩,⟨⟨⟨⟨Z161,Z4097,Z161,Z161⟩,Z1110,(R u7 Z1973 7),Z2706⟩,⟨(R (R Z526 u67 67) u107 107),Z1382,Z2154,Z2839⟩,⟨(R u7 Z704 7),Z1552,Z2346,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z931,Z1800,Z2483,Z3696⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4118,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1168,Z2011,(R Z2751 u125 125)⟩,⟨(R Z579 u92 92),(R (R Z1451 u61 61) u157 157),Z2260,Z2859⟩,⟨(R Z760 u8 8),Z1640,Z2371,Z3375⟩,⟨Z980,Z1849,(R Z2537 u114 114),Z4020⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4146,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1204,Z2048,Z2793⟩,⟨(R Z627 u69 69),(R Z1502 u26 26),(R (R Z2299 u61 61) u173 173),Z2908⟩,⟨Z792,(R u65 Z1685 65),Z2392,Z3441⟩,⟨Z1032,Z1890,(R Z2644 u123 123),Z4043⟩⟩,⟨⟨⟨(R u90 Z466 90),Z4163,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1322,(R u57 (R u43 Z2080 43) 57),Z2815⟩,⟨(R u70 Z668 70),(R u90 Z1526 90),(R Z2328 u125 125),Z3158⟩,⟨(R u90 Z882 90),Z1749,(R Z2430 u107 107),Z3581⟩,⟨(R u6 Z1071 6),(R u70 Z1935 70),Z2680,Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4102,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1122 7),(R u7 Z1978 7),(R (R Z2724 u61 61) u181 181)⟩,⟨(R (R Z551 u44 44) u140 140),Z1392,(R Z2164 u122 122),Z2844⟩,⟨(R u71 Z721 71),Z1590,Z2357,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z939,(R (R Z1823 u44 44) u164 164),(R Z2487 u128 128),Z3816⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4122,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1176,Z2023,Z2756⟩,⟨Z599,(R (R (R Z1477 u89 89) u95 95) u125 125),Z2264,(R (R Z2881 u64 64) u184 184)⟩,⟨Z771,(R u1 Z1650 1),Z2379,Z3382⟩,⟨Z990,Z1860,(R (R Z2616 u59 59) u179 179),Z4026⟩⟩,⟨⟨⟨Z425,(R (R Z4150 u50 50) u114 114),Z425,Z425⟩,(R Z1215 u72 72),(R Z2059 u72 72),(R Z2802 u114 114)⟩,⟨(R u6 Z638 6),Z1511,Z2304,(R u57 Z2926 57)⟩,⟨(R u65 Z821 65),Z1704,Z2396,Z3470⟩,⟨Z1039,(R Z1901 u69 69),Z2652,Z4064⟩⟩,⟨⟨Z480,Z1339,(R u121 Z2098 121),Z2820⟩,⟨(R u70 Z676 70),Z1537,Z2332,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z905,(R u43 Z1760 43),Z2435,Z3613⟩,⟨(R u6 Z1077 6),(R u70 Z1944 70),Z2690,(R (R Z4083 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4108,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1139 71),(R u71 Z1994 71),Z2736⟩,⟨Z557,(R Z1396 u26 26),(R Z2169 u122 122),Z2849⟩,⟨(R Z735 u95 95),(R (R Z1613 u64 64) u160 160),Z2361,Z3320⟩,⟨(R Z948 u67 67),Z1828,(R u57 Z2503 57),Z3825⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4138,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1187 u8 8),(R Z2034 u8 8),Z2767⟩,⟨Z610,Z1481,Z2268,Z2891⟩,⟨Z778,(R u65 Z1670 65),(R u43 Z2383 43),Z3388⟩,⟨(R Z1002 u92 92),(R Z1875 u5 5),Z2621,Z4031⟩⟩,⟨⟨⟨(R u90 Z450 90),Z4154,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u57 Z1234 57),(R Z2063 u72 72),Z2807⟩,⟨(R u6 Z647 6),Z1516,Z2311,(R u121 Z2942 121)⟩,⟨(R u65 Z834 65),Z1724,Z2410,Z3491⟩,⟨Z1048,(R u6 Z1914 6),Z2656,Z4069⟩⟩,⟨⟨(R u43 Z493 43),(R (R Z1347 u59 59) u155 155),(R Z2112 u107 107),Z2829⟩,⟨Z686,Z1541,Z2336,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z916,Z1775,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3641⟩,⟨(R u70 Z1093 70),(R u70 Z1950 70),(R Z2694 u114 114),Z4088⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
