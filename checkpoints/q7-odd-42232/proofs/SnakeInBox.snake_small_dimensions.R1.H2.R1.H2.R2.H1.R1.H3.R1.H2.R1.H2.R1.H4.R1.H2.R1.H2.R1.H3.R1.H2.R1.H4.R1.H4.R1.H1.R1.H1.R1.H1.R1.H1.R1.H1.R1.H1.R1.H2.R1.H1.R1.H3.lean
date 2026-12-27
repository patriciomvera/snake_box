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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 123159932829786) (lf 548883) (lf 548883)) (lf 1450159) (lf 1712209) (lf 1071985919098699946)) (node (lf 10256632915856673923090) (lf 32989308665898) (lf 123709622493337) (lf 508967238281003056)) (node (lf 1319071) (lf 106115557105825) (lf 139103322218653) (lf 3244303)) (node (lf 127005875314855) (lf 8560262142083443769540) (lf 1892455) (lf 105564391079976))) (node (node (node (lf 147339658756124) (lf 2064508) (lf 147339658756124) (lf 147339658756124)) (lf 132503030849709) (lf 123709085556937) (lf 139104396091565)) (node (lf 7969714099905612644488) (lf 11658630518499585654812) (lf 423388948615282714) (lf 811059)) (node (lf 10625756950164884652056) (lf 8338874188302428700867) (lf 69825498701855) (lf 3277089)) (node (lf 128104447385737) (lf 129207314784459) (lf 1044962122311188646) (lf 1490998))) (node (node (lf 3422724115) (lf 3959840787) (lf 6107586579) (lf 69826438324327)) (node (lf 120409073868947) (lf 16980091053) (lf 999919527894007962) (lf 8389361724)) (node (lf 2886000675) (lf 56629748359235) (lf 1008928926708908190) (lf 3342663)) (node (lf 129204361715875) (lf 7315628109) (lf 132506789404841) (lf 136351925076026))) (node (node (lf 10268876947) (lf 35737953558553) (lf 119311307415701) (lf 140203907735727)) (node (lf 14832345243) (lf 17114292383) (lf 68725718556749) (lf 3219847)) (node (lf 1368103) (lf 468418346611163204) (lf 1013431976714764448) (lf 3219847)) (node (lf 11611234469) (lf 5302214727) (lf 59930564976683) (lf 1638472)))) (node (node (node (node (lf 1597603) (lf 139652607492186) (lf 1597603) (lf 1597603)) (lf 1433767) (lf 62127843418185) (lf 62129722712109)) (node (lf 100615985488019) (lf 12685107371) (lf 136904298930377) (lf 132507192107241)) (node (lf 14966579355) (lf 5570601027) (lf 9298167940976811278492) (lf 3178773)) (node (lf 819750800968704162) (lf 8560262142083443769480) (lf 495453140528414758) (lf 1376296))) (node (node (node (lf 13691617436) (lf 136354877866086) (lf 13691617436) (lf 13691617436)) (lf 106114751766697) (lf 1008921229322191048) (lf 1135037413930401964)) (node (lf 972865490711117960) (lf 106115557187741) (lf 122610379350219) (lf 1851602)) (node (lf 123705863954585) (lf 46734412161093) (lf 69825364451407) (lf 3309863)) (node (lf 1044931881915957384) (lf 981897982156300482) (lf 66528037642343) (lf 136351656640566))) (node (node (lf 10134659219) (lf 1343636) (lf 14698569923) (lf 69826438324271)) (node (lf 2214830107) (lf 12953542831) (lf 68725987057755) (lf 16980345020)) (node (lf 15235063971) (lf 6912860231) (lf 53332690051153) (lf 3178833)) (node (lf 1053937981860438178) (lf 15906480331) (lf 136905372803273) (lf 116561118134336))) (node (node (lf 14295408787) (lf 66524279136281) (lf 972894631594852500) (lf 140203773485263)) (node (lf 12684861589) (lf 1144019870952046750) (lf 123709890977997) (lf 3350935)) (node (lf 56628540153895) (lf 114912455614661) (lf 1859683) (lf 105563317338136)) (node (lf 12685025453) (lf 7449862223) (lf 495455339819909162) (lf 136352864600136)))) (node (node (node (node (lf 145138219417609) (lf 131956428636256) (lf 145138219417609) (lf 145138219417609)) (lf 35737416622121) (lf 12396716465226540220488) (lf 68727060930605)) (node (lf 1253401) (lf 1548349) (lf 1117015867454554312) (lf 132507057856689)) (node (lf 1318945) (lf 13624713411) (lf 6510338139) (lf 3326229)) (node (lf 3837174995301750325284) (lf 58829979639883) (lf 128108608643239) (lf 136350717116456))) (node (node (node (lf 148439304618014) (lf 136355146301546) (lf 148439304618014) (lf 148439304618014)) (lf 864788446912544936) (lf 696403) (lf 69826572574827)) (node (lf 50031738707987) (lf 16980091067) (lf 121510733373595) (lf 2040024)) (node (lf 123708011454621) (lf 117111747289283) (lf 105785658228184424664121374) (lf 3178809)) (node (lf 58827831894059) (lf 5167996997) (lf 66527500754985) (lf 109963645616186))) (node (node (lf 14161207443) (lf 30239992635415) (lf 50583239802948) (lf 132507192090855)) (node (lf 4093911069) (lf 12953510047) (lf 51133398294557) (lf 8523726942)) (node (lf 1017906985415508131) (lf 127007486189767) (lf 53332622934048) (lf 3318163)) (node (lf 4094009387) (lf 14832738501) (lf 1117024664621465800) (lf 126456722931776))) (node (node (lf 14295474325) (lf 66524279021593) (lf 5570617367) (lf 8855513644349823500462)) (node (lf 1302559) (lf 35738221944865) (lf 139103053766869) (lf 3178765)) (node (lf 56628540203047) (lf 114912455614601) (lf 7181459523) (lf 1245208)) (node (lf 15906349229) (lf 16040730831) (lf 130307900334251) (lf 123159530176596)))) (node (node (node (node (lf 13423018121) (lf 1884262) (lf 13423018121) (lf 13423018121)) (lf 62125695672361) (lf 132505178595533) (lf 132507057873069)) (node (lf 252219172996677640) (lf 68723570860077) (lf 1117015867454455960) (lf 1085498367919390896)) (node (lf 35736342732825) (lf 14161600707) (lf 6510338127) (lf 3244315)) (node (lf 97318121824421) (lf 120410416455883) (lf 131407143297191) (lf 105565330604086))) (node (node (node (lf 13825851550) (lf 138554572243056) (lf 13825851550) (lf 13825851550)) (lf 3959873587) (lf 745555) (lf 62129856897103)) (node (lf 120407060603027) (lf 12953559197) (lf 999920078253867210) (lf 2072701)) (node (lf 1008911880453079196) (lf 116561924366530) (lf 140202833862863) (lf 3178821)) (node (lf 102815948431523) (lf 6241787981) (lf 62129453998121) (lf 1523770))) (node (node (lf 46730922074131) (lf 30790016876566) (lf 121510330785941) (lf 140203907735783)) (node (lf 6241624093) (lf 12550856879) (lf 68725987057749) (lf 17114710238)) (node (lf 11342749859) (lf 126457663258823) (lf 123709890961569) (lf 3285391)) (node (lf 7315267629) (lf 1695823) (lf 1117024664621220008) (lf 138551351017536))) (node (node (lf 2080579607) (lf 33539064487963) (lf 5503500310) (lf 1974385)) (node (lf 6375596059) (lf 292766964886405152) (lf 123709890928845) (lf 3293453)) (node (lf 100616656707747) (lf 128107668906181) (lf 15504007331) (lf 138548666662936)) (node (lf 7449485359) (lf 14966972615) (lf 1071986469458690250) (lf 131955623329876))))) (node (node (node (node (node (lf 141841429446674) (lf 1785946) (lf 141841429446674) (lf 141841429446674)) (lf 11745452199) (lf 53331750412361) (lf 1941613)) (node (lf 87421443301523) (lf 32989308665882) (lf 136903762026697) (lf 508967238280806448)) (node (lf 14966595743) (lf 106115489988768) (lf 139103053717709) (lf 3260687)) (node (lf 127005338427555) (lf 7969930299079227113608) (lf 56631493189671) (lf 109962437656616))) (node (node (node (lf 1417373) (lf 2080894) (lf 1417373) (lf 1417373)) (lf 106114751783081) (lf 132505178579145) (lf 1135039063399416012)) (node (lf 972865490711134356) (lf 11658900734477227884572) (lf 423388948615217178) (lf 679987)) (node (lf 88521357631641) (lf 1613893) (lf 6376087631) (lf 3195173)) (node (lf 792726454291169416) (lf 120410416439491) (lf 1071984270166769830) (lf 126456051843126))) (node (node (lf 1812127763) (lf 12684927125) (lf 14698586323) (lf 61030076833871)) (node (lf 837756402579759250) (lf 16980091037) (lf 1810525) (lf 139104127525053)) (node (lf 6644097059) (lf 5302198343) (lf 1144037465621381278) (lf 3162443)) (node (lf 129205167055019) (lf 14027432139) (lf 136904835915977) (lf 138550948364346))) (node (node (lf 117108257235091) (lf 66524816023607) (lf 121510330671253) (lf 140203773485287)) (node (lf 10805813397) (lf 17114259631) (lf 68725718556701) (lf 3227907)) (node (lf 30239321546787) (lf 468414498119122952) (lf 1013431976714698912) (lf 92369177608216)) (node (lf 12684992683) (lf 6375989323) (lf 61030076801067) (lf 126457259802696)))) (node (node (node (node (lf 13020446866) (lf 1835104) (lf 13020446866) (lf 13020446866)) (lf 16040452263) (lf 62128917192781) (lf 68726792478797)) (node (lf 86871620378770) (lf 12685107355) (lf 123709622395033) (lf 132507192107217)) (node (lf 1302679) (lf 6644342851) (lf 9298154428528259072156) (lf 3195157)) (node (lf 1035923583082487970) (lf 8560262142083443753096) (lf 468430992672604198) (lf 126455112319016))) (node (node (node (lf 385055) (lf 138553901154406) (lf 385055) (lf 385055)) (lf 132503030833321) (lf 1080987069898670284) (lf 1135039063399170220)) (node (lf 1269787) (lf 139101174472891) (lf 122610379350171) (lf 2039929)) (node (lf 123708011454623) (lf 1459208065542299714) (lf 69825364451359) (lf 3162411)) (node (lf 1044931881915941000) (lf 1053955576194228418) (lf 62129454243913) (lf 138550679928886))) (node (node (lf 10403094675) (lf 12617810068) (lf 14698569875) (lf 69826438291535)) (node (lf 4093878299) (lf 12953542815) (lf 53332555816989) (lf 139104060407996)) (node (lf 11476983971) (lf 12027736546106405347394) (lf 53332689952801) (lf 3211601)) (node (lf 1053944579064430763) (lf 14027432133) (lf 136905372803241) (lf 119859653066816))) (node (node (lf 10537345173) (lf 35737953443865) (lf 990909030104334484) (lf 140203773485231)) (node (lf 14832345237) (lf 1144019870683611294) (lf 139103322218715) (lf 3178761)) (node (lf 30239724199971) (lf 119310502125765) (lf 7181492323) (lf 109961363914776)) (node (lf 15906250925) (lf 14027448523) (lf 486447590205374506) (lf 138551887888456)))) (node (node (node (node (lf 145140366901257) (lf 136354475212896) (lf 145140366901257) (lf 145140366901257)) (lf 62125695688745) (lf 12396716473473078771788) (lf 13429734148749316948012)) (node (lf 18143619768329) (lf 35738222026797) (lf 1008925627771322520) (lf 1085498367919587536)) (node (lf 35736342749209) (lf 14161584323) (lf 53332690034767) (lf 3227927)) (node (lf 3837174991453258285064) (lf 58829979607107) (lf 131407277777063) (lf 138549740404776))) (node (node (node (lf 1433759) (lf 138554169589866) (lf 1433759) (lf 1433759)) (lf 1080961229026328744) (lf 6107603027) (lf 62129856929871)) (node (lf 10404224882845128286226) (lf 139100906021037) (lf 122610245066955) (lf 16712007896)) (node (lf 123708011454617) (lf 117111747322053) (lf 123710025195727) (lf 3277117)) (node (lf 58827831861283) (lf 6241755211) (lf 57731273269289) (lf 116560715481146))) (node (node (lf 14161240211) (lf 30790016974886) (lf 50583239802900) (lf 140203907735787)) (node (lf 6241394717) (lf 17114341559) (lf 68725718605901) (lf 1040494)) (node (lf 1351717) (lf 127007486173379) (lf 53332622835744) (lf 3342687)) (node (lf 7315234859) (lf 15906480325) (lf 1117024664621465768) (lf 128655746220096))) (node (node (lf 954848893111279762) (lf 11511056563710617518104) (lf 6375923735) (lf 9372026984762365821102)) (node (lf 2214846487) (lf 35738154893360) (lf 121510733455517) (lf 3195149)) (node (lf 10846928735012546469922) (lf 119311039013061) (lf 7181459491) (lf 126454038577176)) (node (lf 8707709976289488486564) (lf 13893198023) (lf 130307900137643) (lf 1736788)))) (node (node (node (node (lf 13423149193) (lf 1917034) (lf 13423149193) (lf 13423149193)) (lf 62126769446957) (lf 123709085573321) (lf 139104127639757)) (node (lf 119307280507029) (lf 68723570860061) (lf 1794139) (lf 1085498367650955440)) (node (lf 53330676293661) (lf 15235342531) (lf 8523620447) (lf 3277083)) (node (lf 92919941079177) (lf 129206509478091) (lf 1071984270166999238) (lf 109963377180726))) (node (node (node (lf 1204243) (lf 139654083887216) (lf 1204243) (lf 1204243)) (lf 3691405347) (lf 680003) (lf 62129856897071)) (node (lf 120409073885339) (lf 16980123837) (lf 999920078253867162) (lf 68726792364093)) (node (lf 1008911880453079192) (lf 116561924391109) (lf 140202833862815) (lf 3342661)) (node (lf 129204227498147) (lf 7315529805) (lf 66527500509225) (lf 126456320278586))) (node (node (lf 46731190542357) (lf 12282290327) (lf 117112149942421) (lf 132507192058063)) (node (lf 10805813403) (lf 12550856863) (lf 53332555767837) (lf 3162371)) (node (lf 11611185315) (lf 126457663250626) (lf 123709890896033) (lf 3309935)) (node (lf 4094009381) (lf 5436465223) (lf 1925227) (lf 139650862661696))) (node (node (lf 3691192343) (lf 33539064422427) (lf 6308806678) (lf 62129856946225)) (node (lf 6375596055) (lf 12953559217) (lf 139103322218709) (lf 3326221)) (node (lf 127004935774371) (lf 119310502109321) (lf 15772442819) (lf 139648178307096)) (node (lf 7449468967) (lf 16040714439) (lf 1071986469458690218) (lf 136353669906516))))) (node (node (node (node (node (lf 1335443) (lf 131956025983066) (lf 1335443) (lf 1335443)) (lf 1433771) (lf 62128917192783) (lf 68727060930667)) (node (lf 100615582834835) (lf 270248416591036442) (lf 119311307448473) (lf 508967238012370992)) (node (lf 10671579287) (lf 4765294659) (lf 139103053717661) (lf 3293455)) (node (lf 127005875298467) (lf 8560226109437932765320) (lf 61029808136231) (lf 116559507521576))) (node (node (node (lf 1679517) (lf 128658296356966) (lf 1679517) (lf 1679517)) (lf 132503030849705) (lf 132506252353741) (lf 1135039063399415980)) (node (lf 972861642219094152) (lf 12953559227) (lf 414381199000682522) (lf 6577340466)) (node (lf 123705863954589) (lf 46734143692867) (lf 8523604059) (lf 3227941)) (node (lf 1044931881915957412) (lf 129207314800843) (lf 1071983720075411622) (lf 128655075131446))) (node (node (lf 3422740499) (lf 1540260) (lf 14295916739) (lf 61030076833839)) (node (lf 981871590655615122) (lf 9298023808194401632412) (lf 53332555817045) (lf 16980476124)) (node (lf 11208532131) (lf 6912811079) (lf 1144036915530023070) (lf 3244363)) (node (lf 129205167022243) (lf 13758980293) (lf 136904835915945) (lf 139650460008506))) (node (node (lf 10537312403) (lf 31339772715033) (lf 990910679573217476) (lf 131407411994831)) (node (lf 12684894365) (lf 17114259615) (lf 105180088500219139439820828) (lf 3260675)) (node (lf 30239724216359) (lf 468418346611163144) (lf 1013431976446263456) (lf 100065759117336)) (node (lf 15906218155) (lf 6375989319) (lf 495455339820105802) (lf 128656283091016)))) (node (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 1958063) (lf 62128917192777) (lf 68726792478765)) (node (lf 100066162573463) (lf 12550758555) (lf 136904298930329) (lf 132507192074449)) (node (lf 14966579351) (lf 6644359235) (lf 9298167940976408625308) (lf 3227925)) (node (lf 1035927981531652258) (lf 1663051) (lf 495453140528185382) (lf 128654135607336))) (node (node (node (lf 647199) (lf 139653412798566) (lf 647199) (lf 647199)) (lf 132504104607917) (lf 1080987069898653896) (lf 1957999)) (node (lf 50031738724379) (lf 12685107373) (lf 121510733439179) (lf 16712007896)) (node (lf 106113677893785) (lf 112713432342723) (lf 8523604047) (lf 3309867)) (node (lf 1400875) (lf 1053962173398212802) (lf 62129454243881) (lf 139650191573046))) (node (node (lf 14161191059) (lf 12617810068) (lf 981901281160872082) (lf 69826438291503)) (node (lf 6241361947) (lf 17114341563) (lf 51133398294605) (lf 139104060407996)) (node (lf 15235080355) (lf 113812943986883) (lf 53332555735073) (lf 3342673)) (node (lf 1417261) (lf 14832771277) (lf 132506789159081) (lf 123158187999296))) (node (node (lf 117108525703317) (lf 66524816023593) (lf 990910679573102740) (lf 140203773452495)) (node (lf 14832607389) (lf 1144016572148727966) (lf 123709890977949) (lf 3211529)) (node (lf 56628003266595) (lf 128106595147973) (lf 6913024067) (lf 116558433779736)) (node (lf 12684992677) (lf 14027448519) (lf 495454789460115498) (lf 139651399532616)))) (node (node (node (node (lf 110512261243017) (lf 138553498501216) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446959) (lf 114912858317001) (lf 139104396091627)) (node (lf 252219172996694036) (lf 35738222026781) (lf 1117015867454554264) (lf 1085498367919587504)) (node (lf 53328528793625) (lf 15235326147) (lf 69825498701915) (lf 3277079)) (node (lf 3837174995301750325256) (lf 12175256455500821782594) (lf 131407143526599) (lf 139649252048936))) (node (node (node (lf 1695903) (lf 139653681234026) (lf 1695903) (lf 1695903)) (lf 1080969475564880044) (lf 5704933443) (lf 62129856929839)) (node (lf 10404368998033204142098) (lf 139100906021021) (lf 122610245001371) (lf 16712007896)) (node (lf 864779649745649816) (lf 112163609419970) (lf 140202833862875) (lf 3309885)) (node (lf 10994736874783114616866) (lf 7315497035) (lf 66528037642313) (lf 119859250413626))) (node (node (lf 945840594210685075) (lf 30790016974870) (lf 46734747664404) (lf 132507192090831)) (node (lf 4093878293) (lf 17114341551) (lf 68725718605853) (lf 1040478)) (node (lf 160531650748450) (lf 113263121064130) (lf 53332488618016) (lf 3309933)) (node (lf 3288703013) (lf 15906611405) (lf 1080992019110232232) (lf 131954281152576))) (node (node (lf 1237015) (lf 1531963) (lf 6308905030) (lf 9372026984762097385646)) (node (lf 6375612447) (lf 35738154893344) (lf 139103053766861) (lf 3244301)) (node (lf 10847144907794660253730) (lf 128107132035269) (lf 15772475619) (lf 128653061865496)) (node (lf 1433647) (lf 14966972619) (lf 131407411962059) (lf 126458065109076)))) (node (node (node (node (lf 368669) (lf 1966192) (lf 368669) (lf 368669)) (lf 62126769446953) (lf 132505178595529) (lf 139104127639725)) (node (lf 119307817394325) (lf 68723839311917) (lf 52233044189259) (lf 1085497268139327664)) (node (lf 53330676293657) (lf 14161633475) (lf 6510338079) (lf 3178785)) (node (lf 128104447402149) (lf 120410282221763) (lf 1071984270166999206) (lf 116560447045686))) (node (node (node (lf 1543675923) (lf 138555109113976) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 679955) (lf 69826572574799)) (node (lf 120407194820755) (lf 139101174472877) (lf 999920078253801626) (lf 8389492828)) (node (lf 1335331) (lf 1630279) (lf 140202699612367) (lf 3162439)) (node (lf 129205167038635) (lf 6241755205) (lf 136905372803303) (lf 128655343566906))) (node (node (lf 1243008891927830546) (lf 12282282134) (lf 121510599237829) (lf 132507192058031)) (node (lf 10537361557) (lf 17114292407) (lf 68725987057741) (lf 3187075)) (node (lf 11611218085) (lf 1646665) (lf 1013431976714764496) (lf 3252619)) (node (lf 7315365933) (lf 6376005711) (lf 61030211084331) (lf 116561655005256))) (node (node (lf 3691175955) (lf 32439015923739) (lf 123709622493385) (lf 62129856913457)) (node (lf 10805829787) (lf 12953559201) (lf 123709890928797) (lf 3162383)) (node (lf 100617059377319) (lf 128106595131529) (lf 15772442787) (lf 100066832859176)) (node (lf 11879702699) (lf 16040845519) (lf 1071986469458493610) (lf 138552693194836))))) (node (node (node (node (node (lf 1597587) (lf 138553095848026) (lf 1597587) (lf 1597587)) (lf 16040452267) (lf 53331750395977) (lf 62129722712141)) (node (lf 100615985504407) (lf 32438948806682) (lf 136903762026649) (lf 508966138500743216)) (node (lf 1302683) (lf 5033730115) (lf 8265136760400524181660) (lf 3326223)) (node (lf 127005875364007) (lf 8560262138234951729288) (lf 495453140528414790) (lf 123156577386536))) (node (node (node (lf 1679533) (lf 131956831289446) (lf 1679533) (lf 1679533)) (lf 132504104607919) (lf 132506252353737) (lf 1080994218401956012)) (node (lf 972865490711134344) (lf 106115557187757) (lf 423388398255423514) (lf 1859795)) (node (lf 106113677910169) (lf 46734412128323) (lf 6376087583) (lf 3211559)) (node (lf 1044928033423917192) (lf 129207314768067) (lf 1908841) (lf 131953610063926))) (node (node (lf 5570224147) (lf 1540244) (lf 14295916691) (lf 69826438324303)) (node (lf 1286173) (lf 12953542839) (lf 53332555817037) (lf 16980476092)) (node (lf 11476967587) (lf 6912794691) (lf 1843297) (lf 3342667)) (node (lf 837765199746654370) (lf 14832738507) (lf 128108608430249) (lf 109964048269376))) (node (node (lf 117108525670547) (lf 66524279136297) (lf 990910679573217428) (lf 131407411994799)) (node (lf 14832378013) (lf 864793395251757214) (lf 123709890978005) (lf 3326211)) (node (lf 56628003282983) (lf 468418346611146760) (lf 1013430876934635680) (lf 102264782405656)) (node (lf 11879686309) (lf 7449731143) (lf 495455339820105770) (lf 131954818023496)))) (node (node (node (node (lf 40134926082057) (lf 128657893703776) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 12396644407632502292552) (lf 68727060930637)) (node (lf 100066162565266) (lf 103366643761306) (lf 136903761928345) (lf 132507057856721)) (node (lf 1826975) (lf 13356277955) (lf 1826911) (lf 3277077)) (node (lf 1384489) (lf 58829979623499) (lf 495452590436827174) (lf 131952670539816))) (node (node (node (lf 647215) (lf 131957099724906) (lf 647215) (lf 647215)) (lf 132504104607913) (lf 1728595) (lf 62129856929895)) (node (lf 50031738740763) (lf 12685107357) (lf 121510733439131) (lf 2040040)) (node (lf 123705863938201) (lf 117111478853827) (lf 8523603999) (lf 3178801)) (node (lf 58827831877675) (lf 1679437) (lf 66527500755017) (lf 105565599039546))) (node (node (lf 10403111059) (lf 1499191) (lf 1744981) (lf 110620845065368920025317422)) (node (lf 2214830101) (lf 12953510063) (lf 68725718605909) (lf 2089087)) (node (lf 15235113123) (lf 127007083520195) (lf 53332622934096) (lf 3277149)) (node (lf 3288703019) (lf 15906513101) (lf 136904835670185) (lf 1572928))) (node (node (lf 14295441557) (lf 66524816023577) (lf 6376022039) (lf 140203773452463)) (node (lf 8117414157133615939732) (lf 1581121) (lf 121510733455565) (lf 3227913)) (node (lf 56628540137507) (lf 119311039013063) (lf 6913024035) (lf 123155503644696)) (node (lf 15906218149) (lf 14966989007) (lf 131407546245323) (lf 119860995244116)))) (node (node (node (node (lf 11275534473) (lf 139653010145376) (lf 11275534473) (lf 11275534473)) (lf 35737416605737) (lf 123709085573325) (lf 132507057873101)) (node (lf 252215324504653832) (lf 68723839311931) (lf 1117012018828214424) (lf 8892402629997261095088)) (node (lf 53330676293663) (lf 13624729795) (lf 53332690034719) (lf 3162395)) (node (lf 3837174995301750308872) (lf 12175328513094859710530) (lf 127008828350631) (lf 102266795671606))) (node (node (node (lf 1695919) (lf 136355548954736) (lf 1695919) (lf 1695919)) (lf 1080969475564880040) (lf 5704933395) (lf 69826572574823)) (node (lf 120407194837147) (lf 12953559213) (lf 120410684874907) (lf 16712007896)) (node (lf 1008894837821505688) (lf 116561655931074) (lf 123710025195679) (lf 3350935)) (node (lf 129204361732267) (lf 5436448837) (lf 66528037642281) (lf 123157785346106))) (node (node (lf 1220629) (lf 252231819058266134) (lf 121510330785989) (lf 132507192090799)) (node (lf 6241361941) (lf 17114341535) (lf 53332555767885) (lf 17114718431)) (node (lf 95119098552483) (lf 126457260597442) (lf 123709890961617) (lf 3342701)) (node (lf 4094042157) (lf 8707854109071898132676) (lf 1117020816129196200) (lf 136352327729216))) (node (node (lf 30238650343447) (lf 33539064487979) (lf 6308904982) (lf 9372022478413690945710)) (node (lf 2080595991) (lf 35737886392352) (lf 139103053766813) (lf 3260685)) (node (lf 96218610196643) (lf 114912455598217) (lf 15504007363) (lf 131951596797976)) (node (lf 3288719399) (lf 16040714443) (lf 129207851638955) (lf 128657088397396)))) (node (node (node (node (lf 630813) (lf 2031736) (lf 630813) (lf 630813)) (lf 11216124835161333678124) (lf 132506252353743) (lf 139104396091597)) (node (lf 720660063086346376) (lf 68723839311901) (lf 423388948615282762) (lf 811091)) (node (lf 10625612834976808796184) (lf 15235375299) (lf 69825498701903) (lf 3211553)) (node (lf 128104984289445) (lf 129206375243971) (lf 8781695141208057757862) (lf 123157516910646))) (node (node (node (lf 1812111379) (lf 139654889193596) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 6107586627) (lf 69826572574767)) (node (lf 120409073901723) (lf 139101174472861) (lf 990912328639266970) (lf 8389492796)) (node (lf 2617548835) (lf 4899528771) (lf 140202699612319) (lf 3227975)) (node (lf 102816082649251) (lf 7315497029) (lf 132506789404873) (lf 131953878499386))) (node (node (lf 86321931657363) (lf 35737953558569) (lf 121510599237781) (lf 140203907735759)) (node (lf 12684861595) (lf 17114292399) (lf 68725987057693) (lf 3195139)) (node (lf 94569275629730) (lf 44535120453701) (lf 8302034753247350751392) (lf 3187075)) (node (lf 11879686315) (lf 7449747535) (lf 59930565173323) (lf 123158724870216))) (node (node (lf 3691241495) (lf 270248416591036442) (lf 136904298930389) (lf 508967238281003088)) (node (lf 10805829783) (lf 12953460897) (lf 139103322218701) (lf 3211535)) (node (lf 127005338443943) (lf 128107668971721) (lf 1053968771877191842) (lf 102265856147496)) (node (lf 11879702695) (lf 8781650092566125297862) (lf 1062978719843958954) (lf 139652204838996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2072420c0dd0051 0x210e40f88190b52 0x21163fa85a90ff1 0x211e3cc826d0ef9) (w 0x922424c06f08d1 0x2136005884b82b2 0x213e18a83110bf1 0x1bfa428c6ff0061)) (q (w 0xc01886df0ec2 0x21560b7817110a7 0x215e1a683a30641 0x21661d2853d0971) (w 0x216e30e861b0051 0x8436d875f0de1 0xe9c2ff485d8006 0x1b6c001485f8af6))) (q (q (w 0x218631785888db7 0x1b8601086e10de5 0x1d8438f46ff8dfe 0x1bce01081210de6) (w 0x19ac431c6690071 0x219e1d0802890cb 0xa2434c0bb10b5 0x17ec30081f10792)) (q (w 0xad4159802890d7 0x21be15a885a90db 0x2a438c4f50051 0x21d622588738892) (w 0xe243bc5750d51 0x21ee29f88798a7a 0x1bf436e87390655 0x5a4129487d8062)))) (q (q (q (w 0x220603d825490ff 0x114a441c0c10975 0x1f442a488580ae 0x197c36c488780fe) (w 0x222e16f80389113 0xf24362488d85c2 0x2246317880c911f 0xe9c449c1c50015)) (q (w 0x225e1068038912b 0xe244cc6510c01 0x714300489b8cb6 0x225e1fd8896913b) (w 0xa2447c3c7111d 0x1a4233489f856e 0x228e24686b09143 0x11d2452c2bb0d8d))) (q (q (w 0x229e21c85230692 0x161a39fc75d0e7d 0x22a61a4847507d2 0xa2455c4c90d81) (w 0x198401c48ad857a 0x110c27384ba915f 0x22ce11783029163 0x1aba45ac5150da9)) (q (w 0xe9426048b78b8a 0x22ee14b86c09173 0x22f632f841f0d31 0x1b4245fc63d0da1) (w 0x1b4a460c47507ce 0xbaa461c6d507d2 0x1d7c38b48c5821e 0x231e19984648e2f))))) (q (q (q (q (w 0x1b4a464c5c90d59 0x188401448cb8c6e 0x233e1ef86d0919b 0xe2468c51f0aa6) (w 0x19b436c48d38412 0x235e1fd869a91ab 0x167246cc51b0da9 0x187c46648db8302)) (q (w 0x237632586d0919b 0x130246fc2bb0d91 0x144425048e18182 0x10342a948e38872) (w 0xc4374870691cb 0x1c1e15282448dd3 0x233a473c61f0051 0xd142c348cf87ba))) (q (q (w 0x23ae2b585a911d3 0x239e16182c111cd 0x1a0a476c41707ad 0x194c36c48ef8c06) (w 0x23ce0b0825c91e3 0x167247ac5750b35 0x14442a848f782c2 0x23ee0b085a491f3)) (q (w 0x16fc2ce48fd8ad2 0x226e32e889a91ff 0x166a480c66d0071 0xaec123490386a2) (w 0x241e2458564920b 0x21c2484c133014d 0x3c04c487189ee 0x1b1c15e88709217)))) (q (q (q (w 0xafc36442bd8d8a 0x187c4388029121b 0x1a6a487c2bd0c42 0x16e43c449118cba) (w 0xce2489c81d0fc2 0x1404314491587a2 0x167248bc3d50052 0x22b232ec65d0306)) (q (w 0x6040d448ad857e 0x1b1c28288cc9233 0x110c25d491b8d92 0xc441e28338923b) (w 0x1d0e3af8742923f 0x24861c9838f10b9 0x193c38287510eb5 0xd1423a464f8062))) (q (q (w 0x1b6e36e86da8eb7 0x8236ec50f0ac5 0xed41ca49238de2 0x19fa2f6c5ed0bce) (w 0x1ec23c4925881a 0x1bfe37f8030924f 0x1c9c36fc7610dbd 0x8e435249298006)) (q (w 0x24b62de86ae9257 0x1a1a497c43b0db5 0x8e412a4931881a 0x10c426c84529267) (w 0x24de28d86d0926b 0x130249cc6410b0d 0x474472493b8756 0x24fe27586c8927b)))))) (q (q (q (q (q (w 0x16924a0c1850b41 0x18b43684943830a 0xe543a186f0928b 0x10c422943958042) (w 0x251e31686d88de3 0x1b424a4c44b0185 0x10c4228494b8c62 0x253e10e8680929b)) (q (w 0x15424a8c07b08ed 0x8740ca4953823a 0xa44360495582d2 0xc6c18a838492af) (w 0x14003857e92b3 0x25762ba85f892b7 0x16224afc40d0a9d 0x256c354496182d2))) (q (q (w 0x2596034824a92c7 0x18bc4b3c56b0b0d 0x25ae03780a892d3 0x25424b6c6370da1) (w 0x30449d496f8872 0x181435e493b800e 0x25ce316869892e3 0xc24bac34508f1)) (q (w 0x221c12947018e02 0x24226497784aa 0x10e43ad444d800a 0x25ee31686d292f3) (w 0xb9a4bec17b0b39 0x196436c497f8562 0x260e03482469303 0x1b624c2c5f70981)))) (q (q (q (w 0x87434349878cc6 0x2a4024808e9313 0x1d6438a498b814e 0x1c5601880810e06) (w 0xeaa4c6c0e91199 0x1d7c37e498f8622 0x264606f84be8dfb 0x12ec25e831d0755)) (q (w 0x264e16a8038863b 0xe24cac2e30071 0x198434d499785ae 0x234c2d14999844a) (w 0x267621986a49337 0x94a4cfc5cb0d5d 0xaec4bf49a18472 0x268e1e7842892ff))) (q (q (w 0x26963de82970fa5 0x92412280e900e5 0x26a608782e8934f 0x254a4d5c3db08e9) (w 0xa228ac4c50a2a 0xa24d6c4ff0a02 0x1a5a4d7c5050a06 0x26c61aa83ed07f6)) (q (w 0x1b524a0c5791281 0x3442a849b38a5e 0x11ea4dac4df0d82 0x223c01449b7868a) (w 0x26e625c81f101be 0x110c27886c9123a 0x9401186269377 0x1cf63af873c937b))))) (q (q (q (q (w 0x1892029c05312c5 0x1a6a311c623004e 0x10e43f74625884e 0x26fe086803892c7) (w 0x270607e80db026d 0x1b424e1c3fd0071 0x15bc2c449c58c82 0x40c09b49c782de)) (q (w 0x272e26486bc9393 0x1ada4e6c015013d 0x27462e789cf891e 0xa4e9c6a312a1) (w 0xf3c34d46df8dbe 0x13243f749d58d2a 0x276630286be93af 0x14944edc43908e9))) (q (q (w 0x843a886f893bb 0x277e18b83548df3 0x94a4f0c5210da9 0xd144b349e383f6) (w 0x27960f281c892cf 0xc24f3c39b0bf1 0x186401446fd8dfa 0x195401c49e98c2e)) (q (w 0x4ac01c49eb8cae 0x27be2f984be93db 0xffa4f8c0150151 0x541c449f3874a) (w 0x15d433285f893eb 0xfc434e49f7874a 0xfbc34d49f98d2a 0x4cc24b49fb87fa)))) (q (q (q (w 0xe0a4fec5630aba 0xe942ff49ff882a 0x280e00a80a69403 0x28160ac815d0391) (w 0x22624c7c3c5131d 0x15e432e48998aea 0x23ae31788ea8cbb 0x227249dc44b1275)) (q (w 0x1b8c001489d8afa 0x1b9637280028dc7 0x82001c6e70005 0x1bd401046e78dee) (w 0x8637d80208deb 0xc237bc7030061 0x1d7c39540318e0a 0x1c0e3b0870a8df7))) (q (q (w 0x1bba382c7610e45 0x1d7438646ef8eba 0x1c363ae87128e17 0x1b8a389c75d0e49) (w 0x1d6437246e38eba 0x1b9e3ac86e68dcb 0xc237bc7590ded 0x1cdc38840318ea2)) (q (w 0xe39b80028e23 0x21fa010c7370041 0x1802391c23904be 0xc82392c5f903ca) (w 0x97c179472b874e 0x1d462e186b28e6f 0x7b40af47598906 0x1a43aec249048e))))))) (q (q (q (q (q (q (w 0x13cc39280288ebf 0x1c9431547618952 0x11c412b4a078bf2 0x282601280c288e3) (w 0x281a3afc0050ebd 0x17ea505c3110662 0x13bc3b04a0d83be 0x283e22386a88ec3)) (q (w 0x284640584c91005 0x1d92509c6051035 0x1d8a50ac26b04be 0x285650a877d04c2) (w 0x285e35481490489 0x203a50cc5b7103d 0x15dc2cd48919122 0x2876086808e9437))) (q (q (w 0xe0a50fc32f0705 0x15ec3544a218666 0x15f43544a23888a 0x289e0198542944b) (w 0x2072514c3fd0cea 0x15dc0054a139426 0x30a516c5791457 0x18bc2f24a2f8212)) (q (w 0x28ce1fc835a9463 0xc8251ac10d0119 0x166a51bc3f907ea 0x1c940e34a398b7e) (w 0x28ee01b83f50c02 0x17ea51ec9e90bf1 0x169251fc1c513d2 0x3c0cb4a418306)))) (q (q (q (w 0x99c3b14a4384e2 0x9c43b24a4584d2 0x11ea3beca450efa 0xae41234a4580f6) (w 0xde434b4a4780e2 0x6dc2fe4a4986e6 0x205c28888089497 0x146c2928800949b)) (q (w 0x14444054a4d949a 0x14443f74a4f9006 0x1b9c3904a518fe2 0x1c0252ac11f14a7) (w 0xafc42d470d8e1a 0x2ca52bc6c50d92 0x32607980430192 0x1cea52cc6e30e31))) (q (q (w 0x200a52dc32b0006 0x123c3584a5d8a22 0x216c45686c694bf 0x295e52b85050a06) (w 0x1ac2530c70b0de9 0x2c442e4a63890e 0x84e109868494cb 0xd52533c9510f4d)) (q (w 0x100c37f4a6987f6 0x29ae07685068807 0xcac02e87110e75 0x29b639e87388e23) (w 0x153a537c21d05e5 0x1a92263c4c7080e 0x29ce2b88a71887e 0x216a53ac5bb0fc1))))) (q (q (q (q (w 0x141636386c90a0a 0x1b82220c4410dc5 0x166a53bc4db09ae 0x15bc4294a798ca2) (w 0xa4188899094f7 0x11ac24183d3066a 0x7c422184f108ce 0x29f60258a2e9323)) (q (w 0x3a4014888f097e 0x7c422189bb1322 0x264627886c90d8a 0x1b1a4ddc3f5131d) (w 0x26e425d4a7f90b6 0x11aa4dcc6c90d8a 0x223c1e984bf14fa 0xd9a15fc2bf115a))) (q (q (w 0x10c423b48ad801e 0x15f40dd85fa94fb 0x2a0e24787509503 0x206a486c4f71219) (w 0x153a542c81d0c62 0xc9c2284a87919e 0xc2c3524327886a 0x7e40fd81909513)) (q (w 0x243442d82bc9517 0x2a361678038921b 0x1b8c07b87190169 0x2a3e0a581c68e33) (w 0x10d621a84370dbd 0x29f2548c641101d 0xc9c36f4a938a36 0x16c02c8a959246)))) (q (q (q (w 0x16421a845280b3 0x16637e885114ee 0x26e254bc05b0131 0x1b143648443057e) (w 0x2a5442842bf89e2 0x147c5434a958dfa 0x237629688dc950f 0x23021f3c3e708e9)) (q (w 0x178c0da48c18a5a 0x2a6638b89228bc7 0x1be637c87550c25 0x11da3aac22d0d39) (w 0x20254dc03d087a 0x20623d8475008e 0x139627286e70e9d 0x1d3e07b80430169))) (q (q (w 0x2a7608f86fd0e39 0x275a54fc0e70151 0x47417a49d789b2 0x10a2551c2971543) (w 0x2f40054aa58786 0x84e31f8212954f 0xa6435f81d30501 0x6b60d685fa83a7)) (q (w 0x2a554c1691341 0x23d440d4aab8172 0x61c2d248f59032 0x2abe1d3800a955b) (w 0x2ac62a983b90aa1 0x2a559c109097d 0x2b42504ab5865e 0x2ae63338038956f)))))) (q (q (q (q (q (w 0x2af62d28abb8cca 0x2afe20486070cfd 0x10344af80d30aa5 0x47c2058a529583) (w 0x294e2a8854f01e6 0x6d255bc4cb156d 0x112c35441b58df6 0x2ace55984b88df7)) (q (w 0x2b0e187836d0669 0x2a517ca2f097d 0xfb42154ac5888e 0xc36186834a958f) (w 0x1a02564c43108e9 0x11d2565c2190c22 0xcfe19f8acd8876 0x19fa567c43308a1))) (q (q (w 0xd82205c40b077e 0xf1419a4ad1868a 0x119456ac31115a7 0x2b661688a8c95af) (w 0x2b6e135811d05ed 0xa6456ec6110d7d 0x184410c868695bf 0x2b8e14d86c095c3)) (q (w 0x183c35e4ae589be 0x2b944918ae789ba 0x1a7c23a4ae995be 0x2bb61a28aeb8b0e) (w 0x103c577c0210e99 0x2bce2b586a495e3 0x1b2257ac6310da5 0xca41b04af789f6)))) (q (q (q (w 0x2bee31f86d295f3 0x209257ec47f0d61 0x2bfe368894b0c6e 0xd52580c3450fb9) (w 0x214a581c31707e6 0x139c2334b058ae2 0x4cc2b04b078886 0x2c2e10a82f29613)) (q (w 0x2c3614085dd0da5 0x1a62587c34b08f1 0x10940144b11845a 0x2c5621984a09627) (w 0x159a58bc8cd0d8d 0x14944014b19884a 0x14a629486d09637 0x218258ec6510b39))) (q (q (w 0x291c44f48618ad6 0x29e62ba8a78963f 0x2bc2590c1030269 0x1af414f829d0772) (w 0x46417c4b238d7e 0x16dc3424b25853e 0x8144f24b27843a 0x109c2b349e5851e)) (q (w 0x2cae187835a9653 0xa2596c4270711 0x214a597c2c10586 0x249a429c3470692) (w 0x8c3144b31868a 0x1bc1234b33804a 0x95c03e86e2966b 0x4e259bc1690ada))))) (q (q (q (q (w 0x40409a41038206 0x2cee1fa84be9673 0x2b1e1c38ac70715 0x4e259ec4310eb5) (w 0x2cfe05480a501fe 0x1cda5a0c34512d1 0x18dc3404737843a 0x2d1610e81909687)) (q (w 0x22225a3c10b013d 0x70c2fd4b498a72 0x2d364f186d29697 0x22fa5a7c51112bd) (w 0x147c36848bf8a5a 0x3543784b518c7a 0x33c3784b5381b2 0x33e5a982f501a6))) (q (q (w 0x2d561db83b91299 0x2d5e17b80d105e5 0xa825acc43308a5 0x11da150c6e70e66) (w 0x138435e4b5b80fe 0x1cce373873296bb 0x2ca5afc44308d5 0x3ec36a4b61807e)) (q (w 0x191c37e4b6384aa 0x2d9e26186c096cb 0xbaa5b4c0ff011d 0x7541794b6b841a) (w 0x24a6494817483ab 0x2db610e840d0d09 0x2dbe21984cf08a5 0x92a5b8c4cf0d81)))) (q (q (q (w 0xf742084b738562 0x10dc3524b758aaa 0x7dc1794437847a 0x2dde104818a83ef) (w 0x1b5211ac2010469 0xff42fc40f581ea 0x10c43524b798972 0x2df626c894c96f7)) (q (w 0x2dfe21c851108ed 0x425c0c5250da9 0x107c34940118dd6 0x2e0e29284768dd7) (w 0x1b4a479c07511e5 0x10e45c14b858c82 0xa7c26a86c09707 0x10e42888474970f))) (q (q (w 0x236a5c5c3451713 0x1a2c2b14b8d8b82 0x2e3e082808a8d17 0x2e462ba86671695) (w 0x1d425c9c4891191 0x122435647518912 0x2e5e03d8094972b 0x2a2e0b38a8b0b11)) (q (w 0xf9623c83e508ed 0x2e6621385bf0709 0x167a5cdc42107ad 0x153a2cfc5750ca2) (w 0x15d42d24b9d8a36 0x2e860af8244973f 0x4da5d1c0e10189 0xf543134ba581ce)))))))) (q (q (q (q (q (q (q (w 0x2ea60f081c6974f 0x2a825d5c0df0185 0xf141d44aa184de 0x2ebe24280a0975b) (w 0xcd25d8c5250da1 0xc145664bb387a6 0x2ed610d86fe959b 0x2ede124804d134d)) (q (w 0x2ee612e810b0115 0x136e08d84db0aa1 0x2cee2218b3b1239 0x1b4c129862d11f5) (w 0x2eee1df86f891f7 0x2ef621b823b0dc5 0x1eaa5dfc34f0015 0x7e44284bc184a6))) (q (q (w 0x3d636988c301ea 0x15725e1c17f0b39 0x1b225e2c42708fa 0x23325e3c85b0586) (w 0x2f2636486c5056a 0xa221fc43f0881 0xe12220c3d501da 0xa6c4914bcb802e)) (q (w 0x2f3635e86c10c1e 0xa25e7c1f10051 0x9145e8c2ad055e 0x9140748bce97a7) (w 0x7142ff4bcf8492 0x2f5e003807297ab 0x2b4a5bbcb7704b9 0x1a8c2384ad3909e)))) (q (q (q (w 0x2f66117869488e3 0xe2a5edc2970f2d 0x119a5eec3891656 0xc545d94bdf80de) (w 0x2f8e18a833497c3 0xce25f2c0c1097d 0x13644b84be7862a 0x2bbe577841097d3)) (q (w 0x1af25f5c0630931 0x3041474bed89b2 0x2fc608982f497df 0x19ec366829105e5) (w 0x764179467b8c06 0x2fd618d835a97e7 0x2fde1248049134d 0x19fa5fcc3a70971))) (q (q (w 0xbca1eec3dd07d2 0xa5c35f4bfb853a 0x2ffe32686d297fb 0xf9a441c44b1105) (w 0xa7456e43e787d2 0x1ba43a9853095bb 0x1d4e22486a88a63 0x1af41c686030bf1)) (q (w 0x8545da4c01893e 0x1afc0ec82f8976b 0x138c3604c03853a 0x134c3704c05853e) (w 0x14943ad4c0789aa 0x25aa605c4391813 0x34c17a496b8902 0x303e26c88ba981b))))) (q (q (q (q (w 0x57a608c6150d89 0xeec2aa4c13828a 0x77417c4c158782 0x196447f42f983b2) (w 0x140a289a691ff 0x3066037824a982f 0x119a60dc1c50bf5 0x1ccc1514c1d890a)) (q (w 0x307e15886cc8e67 0x642610c14702bd 0x922611c1db03ae 0xa5c39b4c2580de) (w 0x2fdc0028b76984f 0x1a7c2294bf7934e 0x30ae28d894a9853 0xa44616c057048d))) (q (q (w 0xaae15586c8985f 0xe25c7c04f171d 0x51c5d449039206 0x2a3e1018a8e9753) (w 0x2f52618c663173d 0x15e45204bd58afa 0x2d062d58b409483 0x290a49cc56b1271)) (q (w 0xff451d4a438b76 0x282e18a8a0a9477 0x22025dec6a11779 0x8e447d4c3384c2) (w 0x30d6105803891f7 0x265261bc0150355 0x42c44b4c3985ca 0x180c2fc8a129877)))) (q (q (q (w 0xe241e58338987b 0x8343384c3f870e 0x310e33486d89883 0x31161f583c30855) (w 0x2002623c3cd0a19 0x20064eb87f1099e 0x30a4ebc2611545 0x8c2864c49809e)) (q (w 0x12e407080c29897 0x42c1734c4d8982 0x31461e383aa989f 0x234a629c5330071) (w 0x61c2ce4c5587f2 0x31660bd81a698af 0x2a9262dc1df0461 0x60c01c4c5d87d6))) (q (q (w 0x317e08580548307 0x1a72630c2d71325 0x3e45b04c638b9a 0x125207cc4a5093e) (w 0x5040da4b61802a 0x334302892303ee 0x268414182810782 0x8e445d8bfd15be)) (q (w 0x4cc2b240cd852e 0x6d611c899c8283 0x7de106810f0071 0x1af24cec0bb051d) (w 0x38c09a4c65899e 0x31260828c4898cf 0xd54634c0070115 0xfcc18b83a898d7)))))) (q (q (q (q (q (w 0x5a42d9858a98db 0x2f1e5e386c498df 0x13d427b8b2f14fd 0x31ce10281c698e3) (w 0x28f463ac5fd0afa 0x98c4bb4c778ca6 0x31d663a85f898f3 0x17fc2fc8207038d)) (q (w 0x31f64a9877098f7 0x1412e80490eb9 0x13e427e802898ff 0x11ac23e83349903) (w 0x30ec2ce4c8388ce 0x12f261dc25d0b42 0xa2c01488710742 0x12e2642c2b50566))) (q (q (w 0x11240148871073a 0x322642d85fa990f 0x932645c06b048d 0x323e0f88c8d83de) (w 0x32460f680ed0589 0x2c7e59a8249163e 0x2032066c2630199 0x95a649c79f02d2)) (q (w 0x11aa64acc6f0d42 0x325e35383d307aa 0x1b1a64cc53f0071 0x2c7a64dcb2f191a) (w 0x111c4264b1f80de 0x13bc014484d888a 0x2e0441f4c9d89e6 0xd442d14c9f900e)))) (q (q (q (w 0x328e2df865b1943 0x2e8e14781071745 0x2062652c1dd0541 0x3072653c7890b62) (w 0x76c0ea406380c6 0x2fce0ee8bf283ab 0x193e36988c30c9d 0x18aa60ec2b3135d)) (q (w 0x17ec43781f10792 0x1bfa654c6a7113a 0xa9c0144cab871e 0x1c412542a78552) (w 0x56c160824a8553 0x43c29c8992995b 0xe2658c6d9195f 0x5c1c141c18382))) (q (q (w 0x32d632f80389967 0x1bf44288c071799 0x2b7c36a88c30a56 0x18f42944c0795f6) (w 0x2fcc37080f48a53 0xbd417984d309aa 0x3d614b88bb17fa 0x29a62ce8a690b41)) (q (w 0x32de36488e70d89 0x2b6a65cc1590489 0x170c3574adb843a 0x237c0f78ba69977) (w 0x9140f181ca974f 0x140c59741cb82a2 0x32fe36386c5197b 0x32fa464c4831191))))) (q (q (q (q (w 0x2a473c91b11ce 0x1572660cbb902f2 0x1f4a590c5671642 0x1e62661c77504de) (w 0x1d92662c26f04d2 0x1d96662876904c6 0x33162e784830d65 0x1abc358848f0ba9)) (q (w 0x3326225800a998f 0x1804665c725151d 0x2ec4334ccd8d4e 0x110c48e88678972) (w 0x219e43384ba999f 0x129244fc2b9113d 0x60412e4cd1899e 0x91c03588cc99a7))) (q (q (w 0x10c423c46c38d86 0x2be65aa8af899ab 0x71a5b2c64916c9 0x53e2fe85f9029e) (w 0x200c3f9843308e9 0x33660af824c99af 0x336e2408c8108cd 0x8ca66ec3ed06a9)) (q (w 0x61c4814cdf83ce 0x3c0c94ce18b3a 0x3c04b419384e2 0x8c0af409784e2) (w 0x33964d3807319c7 0x1ca65ac6611969 0xe9c63d4ce781d6 0x33ae14888aa99d3)))) (q (q (q (w 0x1a6c34981eb0461 0x2a5e08c8a9699db 0x65e0ea8217032d 0x1a620eac3fd03ed) (w 0x170461d41f78402 0x47440b4cef8302 0xb6416d803899e3 0x32863368ca099e7)) (q (w 0x1b6267ac2230345 0x171c6504cf78a72 0x33e617280389943 0x1e2267dc7170165) (w 0x247c1c24a7594ea 0x29be1368a6e99fb 0x19ea532c0ad14c9 0x5741264cff8986))) (q (q (w 0x16d410e89309a03 0x241e21389069a07 0x322a62cc15918b1 0xc82682c029113e) (w 0x341e19683850786 0x110c59d898f097d 0xb0431086c69a13 0x8bc2e081a88c43)) (q (w 0x2fe62248bf89a17 0x3436082804f011d 0x27a44cecbd11339 0x28f2687c5fb0c2e) (w 0x17e251ec0290742 0x77437f4d1187aa 0x34562738bc49a27 0xffa68bc1d50ab9))))))) (q (q (q (q (q (q (w 0xce419b83cb06da 0x1b6268cc4b90886 0x346e22184b907ee 0x1b3268ec4430d51) (w 0x1b3268fc4bd0516 0x347e68f839910da 0x206a690c4d91015 0x20743f98d2112e2)) (q (w 0xde468b8d239042 0xcdc1e58bd51a32 0x14f468f8339123e 0x345e29e8d1b0012) (w 0x114268dc6d51045 0x1fcc2188d259a42 0xa2c3658d279042 0x34a625c84bf0a66))) (q (q (w 0x208c695c51b1015 0x347c2ae8d269a5b 0xcdc19c83790796 0x1fca68fc3230012) (w 0x14cc36288211a4a 0x247c694842f1a3e 0x15e43544d1f8646 0x349e2878d1a9a4b)) (q (w 0x110c68b8d298972 0x34b468d4d2f9a3e 0xde42ae8d171a63 0xe6425a83eb066a) (w 0x2468f8b3b1a5e 0x34be26c84509a2f 0x1ffa699c7f91022 0x224269ac81716fa)))) (q (q (q (w 0x34cc69a86d311b2 0x20cc61588149a67 0x34ce6998839107e 0x34d640d856b1031) (w 0x34de41383450fcd 0x34e641d851b1021 0x205269dc51b1019 0x208a69ec83f0a36)) (q (w 0x346257fc81d15fe 0x208a68cc53d0cbe 0x35063168d3f8da6 0x20fc3ff8d2f102d) (w 0x350e0ad8bd29a5f 0x2468c83990052 0x20626a2cb3b0176 0x1b4c6a3c81b0c82))) (q (q (w 0x16fc6a5c8231a93 0x12e41cc83a5066a 0x347c6a284430012 0x345c6a28d271a2e) (w 0xd1449c4d179a3e 0x24e640d88190fc2 0x10bc48786d51a5d 0x12f425f850f0a66)) (q (w 0xd41918d1905d2 0x12f268cc91f006e 0x1b146994d1f8a7a 0x1a9c2178c751286) (w 0x12f425f853307fa 0xdb401383231a32 0x30c68f82ed066e 0x140048339004a))))) (q (q (q (q (w 0x345c01b8035123e 0x348669087f29a33 0x10c43d94d2f8d7a 0x351644f82449a67) (w 0x1fe2649cc930f0d 0x15ac2c44d4d8862 0x35461bc84669a9f 0xcd401280c31675)) (q (w 0x345c68c8009000a 0xfdc34c4d53806a 0x355e06e80c29aab 0x110c0028b3b08ce) (w 0x34646a98379006a 0x41c25e4d179a2e 0x2419b4d19821e 0x1a643628d229aa7))) (q (q (w 0xe4100820d0a6a 0x356600280c3097a 0x27626adcbfd0fb5 0x1f3c40e8d5d852e) (w 0x357e3dc881b1042 0x35646b0ca411a95 0x9401c820d0bf2 0x2419c891f1a32)) (q (w 0x345c6a9837506da 0x83410285fa9aa7 0x34e431b8d3a9ab3 0x12e26b1c6d50da6) (w 0xce448f8025145e 0x240028d530d4e 0x354e5c2881a945f 0xe410682df1ac1)))) (q (q (q (w 0x35865ea84bd017e 0x359601c82df1a4d 0xcdc1b68d61021e 0x28bc68b8009123e) (w 0x35861708038945f 0xcd20dfc1bf02a1 0x355c0128d679aa2 0x240028d090186)) (q (w 0x35a60198a2f0886 0x35a46b5c57d1ab1 0x35b650988209ad3 0x24726b7c21d0f9d) (w 0xe26b8c10f020e 0x345c5178d711ad2 0x12e46b88d649ad3 0x28bc2218d17131e))) (q (q (w 0x35c401c8d6b1ad2 0xcda517cd17145e 0xb121b6c36d061e 0xcea68bc025004e) (w 0x28226b2c3750796 0x282619b833b000e 0x1a626b4ca130d7d 0x3596100820d1aca)) (q (w 0x35ae35483150015 0x1d726b9c5351a45 0x35d62bb800b0096 0x16926bbc04b1aad) (w 0x824106836d1aea 0x352c0198a090b8e 0x12fc25c8d651ae6 0x1b1448f8a2f10ea)))))) (q (q (q (q (q (w 0x14f443a84b886db 0x359648f80391413 0x34646b288751a51 0xdb6517836d123e) (w 0x21d425f80c11ad5 0xdb4694c91f145e 0x3596060800a86db 0x12e41e283111acd)) (q (w 0x34240838d770886 0xf2c2144d6786da 0x345c1234d7386ea 0x119c1bc8d75866a) (w 0x206c5a088189af3 0x16946bdc81d0fc2 0x35e4187832f062a 0x35dc10082d50d32))) (q (q (w 0x234c6b98039020e 0x359c29e86d70a6a 0xdb42218d09020e 0x35e649c88229acf) (w 0x12e26b1cd631045 0x1a40054d7d931e 0x12e26c0c4671aff 0x110c2df8d8395aa)) (q (w 0xdb469388231a92 0x1240054d859ace 0x362622184b89b0f 0x2b5400585c70ebd) (w 0x358c22184b90622 0x263c1f5855c9b17 0xde46c14d899b12 0x349c2218d8b1b12)))) (q (q (q (w 0xdb45178d671b0a 0x110c6b54d678d8a 0x359c5178d090182 0xdc173436d86da) (w 0x1f445a087d49acf 0x25443b34d6b8f8e 0x227c1254d839a66 0x362644f89649b0b)) (q (w 0xfd45f2c44b17c9 0x292c63a4d8b8072 0x9c63a4d8d841a 0x28ec1fe8be71b1f) (w 0x363401c88750972 0x1dc26c8c91f1a32 0x22826c9c7a104d2 0x213c569800b06f2))) (q (q (w 0x3644221820d1b1a 0x3542450ca2f06da 0x12e425d8ad51aee 0x363c19a4d958886) (w 0x2f8c63d4ad395a6 0x12fc06180250046 0x35c42218ab515aa 0x2f8e517836d1b22)) (q (w 0xff46bb8d5115a5 0x2f8c00380391676 0x36446b884431b2a 0x22864508a2f06da) (w 0x2b4e25c83a50071 0x12ea5f1ca3b0071 0x363e083800b0896 0x2a569c44b15a5))))) (q (q (q (q (w 0x12fa6c8c20d109e 0x17e42fe86a7051a 0x22820eac1d51b2f 0x220c0054d299a52) (w 0xdb45178d9997f2 0x2c842a14d9b9142 0xdd4031846700ce 0x36446cb8ad506f2)) (q (w 0xdc10682c905be 0x110c450836d145e 0x19e6cd8d291ae2 0x28bc55a8ad503a9) (w 0x366c0338d8b06da 0x19e6948d711142 0x30a0eacbd10495 0x20821b6c0e1020e))) (q (q (w 0xdb426048a18d7a 0x247c55ac007145f 0x2452694c9150892 0x19c1e88be70ea6) (w 0x36464a687f29ae3 0x13026cdc20d0db1 0x367601a8107131e 0x2a843bc4d9f8072)) (q (w 0x368636088150fb2 0x19b41fb895b145d 0x22826d1c6a90db2 0x368c6cf48a19ada) (w 0x35c422180671b36 0x15a42d28d349b37 0x80434c88a09b3f 0x14f436b810f0072)))) (q (q (q (w 0x130c6cd853d1ae6 0x19c6b884f109ce 0x366e01b82ec9ae7 0x368e0f381e90495) (w 0x19c6b884e71a61 0x1540054d719ae6 0x2b5455a83349ae7 0x8340fb4ab58886)) (q (w 0x91a6d2c2e903ef 0x2ad419d4da7913e 0x22ec3e74ab587a2 0x1e4a6d5c7b91b53) (w 0x1f0c3d5882b1552 0x218c4f980389b5b 0x36c617282e31b5f 0x283c6d9ca250015))) (q (q (w 0x36d608384c10bea 0x110c36c820d05ce 0x283e507800a9b6f 0x36ba6d8cdb11b6d) (w 0x2b0c6d882d705aa 0x34a4197837507a2 0x36be0338d71156a 0x36c608581071ae5)) (q (w 0x2a046d88a8d1b49 0x28946d84db793e6 0xe26d2cda51b63 0x195c32a8da505a2) (w 0x1d7c0054da59b6e 0x36e664e8a811b6f 0x36e432b8db505d9 0x327422185cd1b4a))))))))) (q (q (q (q (q (q (q (q (w 0x234c5cf8d629b4b 0x15f45004d6393e6 0x20b2500c1bb0072 0x5842b485890da6) (w 0x7b40f181a30bfe 0x312405289c10606 0xe942e984c10452 0x834174803913ee)) (q (w 0x1ac42d38d630c5a 0xcbc6d78da51b62 0x139c2798463193a 0xdf41ba8d290886) (w 0xf445618ab506f2 0x2f8a1becd7100ce 0xf4448a8be70012 0x17f45d48d889383))) (q (q (w 0x150c174800b07fa 0x280427383d110f6 0x363408789c1193a 0x35c4033837d0952) (w 0x27044e1884e9383 0xdf408784a91b1a 0x20e21bec0671ae2 0x20cc3f5882b1682)) (q (w 0x270603d8766909f 0x92a4e1c0351b35 0xa24fbc0eb01da 0xe9c5174ab589da) (w 0x99c43f4a2f800e 0x28be2248a2e9587 0x2f8e3d286050f4d 0x17ec2ff83a50ce9)))) (q (q (q (w 0x19a5f3cd59037a 0x35941474915922a 0x14f433489f29893 0x7840ad8c4893e7) (w 0x3274624cbd103aa 0x27ac1d285fc9a53 0x15f46b94d638072 0x118c694837c9ae3)) (q (w 0x19e03383d1122a 0x36721becb851a75 0x6f42ff4915821e 0x34ee0ae81f29a53) (w 0x7ca6c6c2df10f1 0x2a6cdc2050402 0x14cc1ff48e191c2 0x19c18a875287ff))) (q (q (w 0x209c320882e80cf 0x18dc31888248c83 0xd44c746418c82 0x36b26cac4b91b2a) (w 0x20f43c987ab04ce 0x198411386989b3b 0xcd41e884b89b4b 0xdd42ae4daf95aa)) (q (w 0x2da4052437586f2 0x1b421bcc0a90ebe 0x10c422a4b699a8e 0x36d611380389b63) (w 0x1faa6dcc1091aed 0x2a6ddc82b0eb6 0x36e425f4dbd9502 0x36f40144dbf8972))))) (q (q (q (q (w 0x17fa6dec0b7017a 0x17ea6e0c57d0376 0x2ca26e1c57d0382 0x130c4504dc58256) (w 0x314e29b8c529b8f 0x263a6e4c1e30495 0x36e42334dcb87ee 0x9126cacd951a12)) (q (w 0x5fc2d24dcd82ba 0x3343e74dcf8cde 0x1ee43d0881d1ba3 0x19ac0db85fa9ba7) (w 0x375e0ae82489bab 0x32720abc15702a1 0x370c0054dd99bae 0x37763358a4a9bb7))) (q (q (w 0x17fa6efc4a90072 0x2032103c5f9040e 0x8e43d04de189b2 0x360e6c187969bc7) (w 0x2a6f2c43112a1 0x1e826f3c0391482 0x35bc3c44de99256 0x115406b84509adf)) (q (w 0x1f5c39187a89bd7 0x1e463e087911052 0x10343cd8ad10f45 0x1e926f6c79b0f3e) (w 0x1e6c3d387a311d6 0x37c605b80289bdf 0x76634281d90cfd 0x1eda6f9c9510ee5)))) (q (q (q (w 0x7040a84df58a36 0x2de61d28b789bef 0x14dc25e80fd0ac5 0x37ee21887fe9bf3) (w 0x41608681050979 0x1f0c3db84d90f65 0x13e027800a9bfb 0x2f7a6ffc0570495)) (q (w 0x22ec3ea4e018902 0x26943028e038f7e 0x381642786c10d7a 0x20aa703c94d0f91) (w 0x13644084de19bc2 0x36fc1234e099072 0x38365128d7e9c17 0x92435481490eb9))) (q (q (w 0x1f3c39187a09c1f 0x9944404e118f12 0x385601a8d769c27 0x110c6df8d09131e) (w 0x110c6df84669c2f 0x208c6958afe9c33 0x384e11c8e1295ff 0x22a513c037144d)) (q (w 0x37bc3d44e1b820a 0x28f63298a3c9bdf 0xe270ec5350ab9 0x81c01c41bf837e) (w 0x36c66d887f29c3f 0x388605f85370979 0x1692711cb910071 0x34844504e258296)))))) (q (q (q (q (q (w 0x38a626c87f69c4f 0x208a715c1470489 0xa9459a4e2d96d2 0x382670487f89c5f) (w 0xcda718c5891031 0x6e40a84e338b86 0x15e40c181be9c6b 0xfe41fe85a48307)) (q (w 0x38e632286fe9c6f 0x38ee3d089610f11 0x11245598b791c3d 0xfbc1fe869896f3) (w 0x38f669086c09c3f 0x211c13182670f01 0x37966f28768908f 0x20726e7cdcf0bb1))) (q (q (w 0x38a440746318c62 0x1e7c26c879c9c53 0x35ae6b587d29c7f 0x2dea720c0730eb9) (w 0x1eac3fe8e438472 0x2eac1234e458f86 0x392636088209c8f 0x1f8c3cd87230f8d)) (q (w 0x1f12725c7b10f06 0x5dc0ab4e4d852e 0x393e597824482af 0x112401c80bf0981) (w 0x394e58880289ca3 0x395614782050391 0x395e26083c717a2 0xe2625c0271895)))) (q (q (q (w 0xe8c0054e598746 0x1bf4397821e9cb7 0x11ac0378498843f 0x139c232472f88ca) (w 0xe9432a85f89cbb 0x2ad62748ab49cbf 0x2a025a5c6571695 0x10c44ba4e618c5a)) (q (w 0x158c1bf85609cc7 0x215e42b800a86ff 0xa2732cab506fd 0x12ec25c80bb073a) (w 0x395c4414e678892 0x32742354e578182 0x39ae20c86989cd3 0x2222736c65f0d31))) (q (q (w 0x396c5044e6f8a7a 0x362e6c588829cb7 0x39c63ee84d90fbd 0x1faa739c3210015) (w 0x327448e4e719ce2 0x39de64e8b3a9ceb 0xa3a73cc6410da5 0xa3a73dc4bd0be6)) (q (w 0x139c70048939126 0xedc2094e7d8886 0x1ba43a6836306ca 0x104e05c84ba86c7) (w 0x1aa2734c0711cd1 0x110c7344e7f90ea 0x212622188489cd3 0x932740c56d0b0d))))) (q (q (q (q (w 0x2140054e8380d6 0x3a1e24288489d0b 0x3a2627184e11245 0xc721bec37d0da9) (w 0x2d7a745c0350a6e 0x9bc3b14e8d80d2 0x107c56c4e8f84da 0x110c27889b89d23)) (q (w 0x3a5606d81349d27 0x4cc4834e9781fa 0x3a6e5a986c09d33 0x21443708e9d89c6) (w 0x7846104e9f8a5e 0x110c23e8e5c9d43 0x3a8e1df86bc9cbb 0x1fcc74f84e11b22))) (q (q (w 0x85e10b8bfa9b23 0xa45fdc3a107ad 0x39941ba813113d2 0x73455a82170f9e) (w 0x230c213850f1b22 0x5021bac6d30c9a 0x9c43e787710916 0x143c213837504da)) (q (w 0x30421bac8211a56 0x41c01c4d9189d6 0x36466c88d2a9ccb 0x175c40c878906ea) (w 0x303436043759a92 0x13a41eb4c0d853e 0x3a9630b83a11d3f 0x1b02753c85f0015)))) (q (q (q (w 0x1b8426f8ea9853e 0x147e28f852110a2 0x1552395c57b0e55 0x19c7524eab8822) (w 0x7f42fe4ead8c2e 0x154c3a484109d5f 0xdd61ba86d49d63 0xf5a759cb2f0d99)) (q (w 0x161a75ac3a10846 0x36f46ab4eb787b6 0x24745fc8e8d16be 0xccc27783d69aaf) (w 0x3ae630b83a10846 0x3aee0338e5d0bad 0x110c73480711aa1 0x34ac36a4d51993a))) (q (q (w 0x3aee1ba8ebb1d7b 0x27a2667cc9d199d 0xdd475d86191aa2 0xe21bac5d71a92) (w 0x3afe1648ebb8596 0x34ea1bac375103d 0x220c4494d3b837a 0xa455a80bb17f2)) (q (w 0x34ea449cbd11a76 0x2f4a69dc2ad0456 0x3a92449c893033e 0x19c4498ea5884a) (w 0x1a9c2568d289127 0x26764ce80289d83 0xe9c72f8b4b1ca1 0xe842ff4b4b8af6))))))) (q (q (q (q (q (q (w 0x317c01c4ec3933a 0x3b1e07580289d8b 0x224e28788931a55 0xdd2764c3a117a9) (w 0x3942b148939126 0x3b2e05d8ab51cf6 0x1afc26182911cf5 0x2ec41086030d7a)) (q (w 0x224e287889313d2 0x1f1a73dc04b0495 0x1c92766c7b11176 0xc0a767c57b074e) (w 0x27ac34c4ed18266 0x156e095855b1da7 0x112c25d804b0491 0x156c4594ed582ba))) (q (q (w 0x156e26189571b56 0x3b543698e610015 0x34ac115855b17f2 0x224c28783751042) (w 0xe432b8dc28ab7 0x922730c00b1b87 0x3b5e24b8ed580d6 0x33a2209c44b0825)) (q (w 0x91a674c0090af6 0x397c6e14ed981d6 0x3b5c2b04dc38afa 0x17340ac8dc3024a) (w 0x494209800a824b 0x19c7528ab50052 0x2e46e1800a824b 0x12e41d08029016e)))) (q (q (q (w 0xdd40928d2a8827 0x224c2ad8ce90a1e 0x32742098e74824b 0x156c67481250886) (w 0x125a092c8930a1e 0x2ad42ae8563025e 0x104c5f6880a8827 0x2d7a209c8210fe6)) (q (w 0x39d425c80dd15aa 0x27a42098443193a 0x494301868f0c32 0x49628783750b9a) (w 0x24e2209c2ad1b99 0xdd42e685a7024a 0x156e30c8d3a824b 0x1fca449c4251d59))) (q (q (w 0x20643f08d3b967a 0x3ab6033872e9d4b 0x1b12092c1250da9 0x49276bc61509e2) (w 0x3b5c7524d919b22 0x364409283750b9a 0x17342d38938824b 0x68a092c12506ea)) (q (w 0x14039437582ba 0x27a432b8a4a9b23 0x37c6848b5e9daf 0x304436288cd131a) (w 0x1bc248dc4f11236 0x252425e498d80ae 0x7f434c49498972 0x1d2c08b8eaa9db7))))) (q (q (q (q (w 0x3aae49186e10dfa 0x57c0a481471d85 0x3b7e30b8ec89dbb 0x2332770c48517bd) (w 0x1b2e3658303025a 0x1d2c20883df1d6d 0x137426f85530dc2 0x17f275bc953023a)) (q (w 0x208a552c699154a 0x232c40e4125824a 0x22ec3bc4125824a 0x91a771c7670ed2) (w 0x2062772c0e301ca 0x15f40a84125824a 0x3ba626e86bc9dcf 0x18dc775cd2b0da1))) (q (q (w 0x3bbe0e281509ddb 0x3306224844b1981 0x327267ac17719e9 0x1c946674ef1991e) (w 0x4960928822999f 0x2672638cc71178d 0x36fa4f7c0bb13de 0x1b1a779c065155e)) (q (w 0x2fba77ac4f510da 0x3be60058ef7837a 0x2d7a77dc86f0d91 0xf4c1e48efd9b7e) (w 0x1b2436282b1165e 0x48277fc4f10886 0x3bdc7534f0181e6 0x14d436c4ea7837a)))) (q (q (q (w 0x3c1609286531e07 0x27da783c0610015 0x1eda784c57d02be 0x31da785c7cd1176) (w 0x3c362868c778742 0x3c3e1708e6f0071 0x14341d085fd0386 0x3b476c4f118ca6)) (q (w 0x1faa788cf111e27 0x36ac4104f159d9a 0x130c0928f111e2f 0x312c7864f119e0a) (w 0x31cc16b8dc29e1b 0x39c4598f090bf6 0x312c1668f0d01da 0x49463886531e22))) (q (q (w 0x2a047534f0d9e0a 0x3ad40148ea797a2 0x19c09286530bae 0xe846cb4f119e1a) (w 0x3c4278cc6530052 0x3c340928f190ab6 0x7146c58aae9e23 0x267416f82e11b2e)) (q (w 0x194c78880250046 0x36aa557cf0d024a 0x36b66d68d979a42 0x15ec00580610eb9) (w 0xe429f84ba9e23 0xe9c005844b1cf6 0x37540f181e11cf7 0x3c6e72f85fb0bf2)))))) (q (q (q (q (q (w 0x3ad40148a811e22 0x194c0338f0d0bae 0x3c1c1244eb5824a 0x78c73d4f118af6) (w 0x397c2fd85f91baa 0x194c540815d1e22 0x1a9c1d08e0a9bab 0x375451e8029058a)) (q (w 0x3c340928c711d6a 0x14fc6c74a3d955e 0xb8c3be8dac9bab 0x15ec42c8dd50072) (w 0x3c145578f0d0d4e 0x4943298a8118e2 0x194c5408f1a9b5b 0x20540b780589c17))) (q (q (w 0x3ec1f487ab0ef2 0x23a459e8d210b16 0x378473883451cc6 0x2a843b640599e2e) (w 0xa4402c87f10f92 0xe40fa82e31b36 0x17340ae81cd1baa 0x1a9c2bd8dad10b2)) (q (w 0x194c5408e0b0ad2 0x3c1451e8aaf1e1a 0x1662d3812518e2 0x49402c8c770051) (w 0x1943ae4059955e 0x8945524a3d8016 0x12fc29f85f70072 0x173400580b90976)))) (q (q (q (w 0x1a9c2be8859147a 0x3c3478281250ca6 0x2abc02c802319d2 0x17ec6108ed4947b) (w 0x8c0928653147a 0x8c6394aa180b2 0x31dc00289a698ef 0x1640118c211542)) (q (w 0x194c51e85fb155e 0x2c043fa4a3d824a 0x143c03a8a7d08f6 0x2c43a84bb00aa) (w 0x1ac4258aa19556 0x2a82555c02319d2 0x269a550c00b00ca 0x2aac550800502b2))) (q (q (w 0x8c6748a3d0b9a 0x1667868aaf00b2 0x3182395c4490e55 0x49402c8a3d9cde) (w 0x2a8616f8f0e80b3 0x29f46998bfd0f91 0x2142878d9d08ee 0x2e402a84bb00ea)) (q (w 0x2aae035800b0896 0x308430084a90db1 0x2abe3298f0913ee 0x15ec1d38c730c01) (w 0xd6a555caab1603 0x2c1c1844b10b2 0x5c24a8b010672 0x12cc3544aab9556))))) (q (q (q (q (w 0x15f461086010db2 0x30867378c389603 0x2c060358b010499 0x12541c18a330db1) (w 0x1afc1488b01002e 0x2419c8c211b3a 0x175c5508aaf1556 0x18644f4868f0c06)) (q (w 0x3c1432980590c2e 0x93219cc12518e2 0x3c4c4f44aab8342 0x1fac7388ecc955f) (w 0x1944398ef29603 0x26dc53e87f490e7 0x2aae55580a49843 0x2e4300857b0015))) (q (q (w 0x2aac09d80ef096a 0x143c29f8c2100ea 0x21ce43986d918e6 0x1b6429f88d31bed) (w 0x5642be835713e6 0x1afc14888730012 0x2a845578b011042 0x180c19c85cd0922)) (q (w 0x16430c89e90d1e 0x4946388f050ca6 0x377a02cc125147a 0xe9c73043398a7e) (w 0x3a346ab8dbf0a7e 0x110c329846b10b2 0x39bc19c468f9d72 0x194c753868f0db2)))) (q (q (q (w 0x1642eb80671d72 0x35440144339824a 0x1642eb8eb90672 0x1a4511800a8673) (w 0x574540824b0d1f 0x2c034824890e7 0x2a0443981e310be 0x21ce014815d0ca6)) (q (w 0xe842778f191df9 0x110c0928873004e 0x8c734487380ce 0x19c19c88731557) (w 0x24639433980b2 0x2f8456a83350c02 0x13cc5558d5113de 0xce44f486190c2e))) (q (q (w 0x49432980590886 0xce629e888c80b3 0x1a9c060898517dd 0x15ec1d38b7890e7) (w 0x2abe6bb8b5e930b 0x13b4580c1310ac5 0x365c4104b798a6a 0x1e9408e8b969843)) (q (w 0x31de3e9880f0eea 0x1dc45fe860d1d6d 0x1f3c3dc880b1036 0x2b543974ce99032) (w 0x36ac2618d518972 0x9b45514d578886 0x1f3c3dc880b0ee2 0x36ac2618ee10f12)))))))) (q (q (q (q (q (q (q (w 0x355e6ab85cd0886 0x1f3c6d6cbfd0f71 0x19c6efc6031bab 0x110c6d584c30e5e) (w 0x130c7708ce89bc3 0x34d433c85a71b56 0x355c287844300b2 0x33e2674cde106ba)) (q (w 0x20826abc6d90cc2 0x35da674cc2119d2 0x2b542358d77820e 0x139c4588d150972) (w 0x49467485350886 0x1b643308e649bc3 0x49467485351cde 0x382e04e82469bef))) (q (q (w 0x345c70e8563092e 0x1b6473783ab0d1a 0x37dc25d84bd0892 0x14d402c8dab0986) (w 0x20846f0812519d2 0x9406d831c9bc3 0x38742458e6f1672 0xc76213853506fe)) (q (w 0x36746abce6f1aad 0x173418e84c31b56 0x49467485351bc2 0x1884438431d80b2) (w 0x34ee69d881899d3 0xc74674cce9196d 0x37867148832863b 0x37de2c582510d49)))) (q (q (q (w 0xc7272fc8550b15 0x22bc36c4e618672 0x49418e82e11cde 0x206a18ec1251cc2) (w 0x14744db48af80b2 0x10ec21e888710aa 0x1e82730c2390d4a 0x162c7308e6985a6)) (q (w 0x39864b383450c86 0x1e84738c2671551 0x1f842e6878905a6 0x1ee2730c5a71cc2) (w 0x202c7308e7b859a 0xb5c65a86d89cc3 0x20647308535196b 0xc7402c8d35115e))) (q (q (w 0x180c0d64059824a 0x6b614b8bfd0502 0x333a02cc059103d 0x2abc48e431d874a) (w 0x24746bb8b5e915f 0x333e1e384c0955f 0x35de01283d51291 0x18bc3df8bfd0fa9)) (q (w 0x398635f89a50bca 0x1e9a688c3a11a21 0x1f3a753cd4d1256 0x8e463c4eb5852e) (w 0x12e4029836c9d6f 0x19a41fb836d8982 0xb946e94ecd8886 0x3b3476ac03905ae))))) (q (q (q (q (w 0x49402c86d9041a 0x389c3348ed49d9b 0x49436c820d1d9a 0xe945034ecd80b2) (w 0x3bce1068cf89dab 0x492766cecd1041 0x36c4a44f058db2 0x130c1bf8d1f1e13)) (q (w 0x19a41fb8d6d0d7a 0x8344cb437f806a 0x3c141bf8ef31ba6 0x49402c85d11d9a) (w 0xe94392437f9042 0x28c62b58a308ba3 0x1efc3d888eb0f79 0xcc3384ecd8f76))) (q (q (w 0xfdc7394f0d806a 0x31c41bf4e7387f6 0x3c4654c874e9e1f 0x1302789c5ef0d89) (w 0xd400383a30186 0x3c661a489688747 0x359a52cca590169 0x378c5bd4d67806a)) (q (w 0x1f4c13187a49bc7 0x21c41608dcc9e37 0xdfe02c85d306fe 0x3c7625c83f71881) (w 0x1647878f0506fe 0x5640bc81ca86ff 0x72e171800b0d4e 0x72c6f4cde90f71)))) (q (q (q (w 0x10bc22584491a6a 0x3c161fb84bc8397 0x3c3c09281cb06fd 0x3c720e5c0590ba6) (w 0x31021bfc6d909d6 0x112c49f8bab1e0a 0x13ac36c8f0d06fe 0x203c08e877486ff)) (q (w 0x3c1644087749757 0x281a787c3f70755 0x344635384ad1a22 0x12ea0e5c1cb103d) (w 0x370278ecbf9154e 0x12b643884ad0c3a 0xe26e0c425113d 0x19a46304f1f9112))) (q (q (w 0x34d44748e4a9e43 0x31846ab862d1032 0x39bc2e585c90b4e 0x1eaa725c1cb0db2) (w 0x1f0c3c987d90e46 0x13a41cc89489e47 0x208a792c035004a 0x169c6bc4f279a8e)) (q (w 0x392c0e585c91e53 0x3cae79388e89c97 0x1f844118d2b1679 0x15ec6c34f2d8fe6) (w 0x289470786a916ee 0x1f846958d3a9e5f 0x3cc60e585c91a77 0x2a6d4cd211b51)))))) (q (q (q (q (q (w 0x3cd65dc8f33828a 0x1234053810b1315 0x3cd45fb4f378266 0x123479ac44b0892) (w 0x1dc279cc6b11e5e 0x3ce43d089271146 0x17243f083450b96 0x392c79887f30862)) (q (w 0x384c3b84f318396 0x1e247978a630f42 0x3cc422185cb0f72 0xde2798c1cb1c96) (w 0x208a1bcc06f090e 0x206472588f11e62 0x3bb6776881c9c97 0x3cc67978cc71e69))) (q (q (w 0x207440d8c2b1015 0x3cee7258eec9e6b 0x36ac790cf210db1 0x3cee79d88231a42) (w 0x3cf63fc89351021 0x20847258f3b1c4d 0x3cee24486b09c4f 0x232c4114f3f8baa)) (q (w 0x3d0e7258f41903a 0x3d161a289270ee1 0x1e242e787e11146 0x19a467c87a10e46) (w 0x3c8436c87cf0cd6 0x1fcc3dc84311e86 0x32ca391ce270396 0x32ce2ea8cc70912)))) (q (q (q (w 0xc0a1b6ccc106d9 0xa44a482290ab2 0xdb46b3889f16f2 0xfdc65988a30d62) (w 0x310444b8f2507e2 0xdb60e586d91e1a 0x208c79f85cf1271 0x1c8c311806706da)) (q (w 0x389c72581cb0b4e 0x15666c3875c86db 0x1c8e74680691bb1 0x288c2e78daf0016) (w 0x2de62218a251e5e 0x110c273847f08c9 0x2de65bc8f289967 0x2de4660c4830d61))) (q (q (w 0xb8c3348cf896f3 0xe8c61c4dd98db2 0xb94037808a9c4f 0x5340a4825d0492) (w 0x19c5558e270afe 0x1aa46ec862312b6 0xdb42218e4b16f2 0x25946d94b798396)) (q (w 0x392c66085d49bb3 0x2a713c36d0396 0x359c6204f2592ca 0xe8c1ac4f298db2) (w 0x1c8c6d94f3f8e56 0x173c2218aab1e7e 0x118c64747238396 0x12e4198862b1e7f))))) (q (q (q (q (w 0x3d1e56a8daf00ce 0x173c2218e4b0e46 0xdb42d38d790396 0x3d260e58e270b9e) (w 0x9327a3c4431e8d 0x3ca4358889f08be 0x1c8c2778c9d02ba 0x3d240e585cf1e8e)) (q (w 0x392c1b68b791c4e 0x389c2e78f47155e 0x72e1b681cb1c96 0x18aa1b6c6371045) (w 0xdb440e472387aa 0x72e0e5881886db 0xf545e781ef10e1 0x1f4a15ec2bd11be))) (q (q (w 0x9125bcc7db06fa 0x34644a44e2783de 0xf3c6fc8d769293 0x24fc3628b2f0792) (w 0x3d0c40c4d7789d6 0x2cbc0f786c69bf3 0x2522725c4f510e2 0x393a794c6c5137a)) (q (w 0x3ca47a1c4f51c96 0x33a46388c4107ee 0x72e6fc81cb0db2 0x1c2258f0f0981) (w 0x16cc3c4405380a6 0x37e61e6869c9883 0x37e2794c1cb0d5d 0x22141234df987aa)))) (q (q (q (w 0x1ca7a3c6a3110b 0x269a06ec04b01ba 0x112c2248bb91e66 0x3d261b689369773) (w 0x6ac0a282090319 0x30ca7a5c22f0352 0x72c35a4f4d8472 0x1ade24686b68d6b)) (q (w 0x3d3e07781010275 0x3a562b18e950979 0x1e0a21ec43d125d 0x1e3a3c1c7e70b5a) (w 0x16ce3c185b30b56 0x1e0e34e89f90851 0x189a497c09b16ed 0x3d343ce4f518792))) (q (q (w 0x1e8a7a9c7c90eda 0x34e45334df39be6 0x12ea533cd4d0eee 0x34d43524d4d81ba) (w 0x20ec5a087ec9eab 0x30e27abc82d106a 0x5c46a74f599112 0x18e44284f5b8c8a)) (q (w 0x18ec0b685889ebb 0x3d7e08b855082db 0x102c1954f618a3a 0x21440b686da8817) (w 0x11027b1c6e11246 0xc445d6444183e2 0x2eb61fc83548623 0x250a51fc57d147d))))))) (q (q (q (q (q (q (w 0x111c03149438af2 0x111e5178bf880c7 0x3b5a1bac22906e9 0x1a9c6b84a2f8046) (w 0x363e0878d8e9ae3 0x215a70bc4631c2d 0x15bc0b6485790ea 0x32560b48c9482db)) (q (w 0x32a264dc0271935 0x16d44984ca9838a 0x3b2e0118eca9daf 0xa2762c0c11d89) (w 0x365423249ef93de 0x35641e48c6c9b2b 0x169401c82050c02 0x15d429c810f11a6))) (q (q (w 0x31b633186d90a6a 0x3d9631089ad196d 0x35c2668c43319a1 0xae46454d718af6) (w 0x64e2dd81929917 0x36525e6cadf1799 0x15bc59b4d958886 0x122c21389f4966f)) (q (w 0x122c094856093eb 0x3da61e7842a9ecf 0x1aba4e7c5c9139d 0x124c3584f6b8b9e) (w 0x14f429f89929edb 0x1a6c4d186949327 0x36a66d488209347 0x3dbe41f896d1071)))) (q (q (q (w 0x1aba7b8c0b901dd 0x255c7a34f738b92 0x14f44ca4f758d4a 0x3de67948f778a7e) (w 0x1dc47bdc9510f41 0x3dfe11c8af29efb 0x14f429f89951bc5 0x378e3f98d311e52)) (q (w 0x1ee27c0ca271351 0x31c469a4de39bc6 0x36a63dc8de31b52 0x3cb24c9c9931e51) (w 0x378e4c986af0b92 0x202c796cf491045 0x36a440c89931bc6 0x7fc0c64993903e))) (q (q (w 0x349a6d4c1ab034e 0x1d4a6f1cf290a6a 0x21b458b47538af6 0x13de5e484f509ee) (w 0x17f258bcc4b0e45 0x13046258723051a 0x19a444e88751412 0x3942504c53d074a)) (q (w 0x28244464e51874e 0x3bd677a86c49413 0x1bea7a4c2150d01 0xd1c7404f8392b6) (w 0x10345da86849d03 0x153447786cc9f0b 0x130c17982f70522 0x23be06e8e548a9b))))) (q (q (q (q (w 0x33227c3c7530015 0x91a664c6a90ea6 0xa241d08ec79d8e 0x30422588670982) (w 0x3e261d08bd090cf 0x216c1228be71db9 0xac465c828f0176 0x1afc4104be7838a)) (q (w 0x2daa7c6c2911f17 0x227451484bd017e 0x3b744ce87230792 0x7140ac815b1e62) (w 0x1aac4c98cc917ce 0x202c49a88208e47 0x1fcc12480571453 0x264c6648be70e46))) (q (q (w 0x186c4f747238d56 0xac477c8871183e 0x3dac69d882293df 0x57c0f68bee97cf) (w 0x26341244c1f9d42 0x2f9c4108c1f09b2 0x27bc405800b0fe6 0x1c8c353857b0afa)) (q (w 0x2822391c6ab1326 0x1aac4c9872318e2 0x195c0e18d0e8e47 0x1840418054931b) (w 0x28262258ec493df 0x90c5f7810f10cd 0x358a433c0351412 0xb6c6c584410512)))) (q (q (q (w 0x1a5c0cc825c97cf 0x2fbc12385f11b0e 0x27ac2e5857b17ce 0x1a9c1d284c107de) (w 0x17c616d80390182 0x91422082890bf9 0xe46c583a50be2 0x2c16c82db13d6)) (q (w 0x17c62bd86ab1326 0x143c37886d50ffd 0xe845fd84c10986 0x15c211837b0c2e) (w 0x28242498da917a6 0x1a9c01a89ef10ce 0x3042e586b30ab6 0x1c8c66485f11f0e))) (q (q (w 0x17c417586ab1326 0x26721bdc7231992 0x289c0e184c10742 0x156c7c380c106f6) (w 0x1a9c39186ab1326 0x3e24260437b9992 0x17c606086a710e6 0x3cbc7c382eb021e)) (q (w 0x264c66486a706f6 0x3e1c2f88a270d56 0xdee35589931992 0x2fc1478edf17a1) (w 0x263468786550072 0xdea433c57d038a 0x264c39188671542 0x56c122437b8d56)))))) (q (q (q (q (q (w 0x190449b472390e2 0x1b2472582448c83 0x8f437148738562 0x289e79e88389413) (w 0x264c1bd88731a45 0x3c9c49b48738d56 0x2a841bd880b1046 0xdee43986ab1326)) (q (w 0x24d41bd82bd1041 0x264c152824700ae 0xdec3f9880b0d56 0x21ce5028ea086f7) (w 0x206a49ac3d30675 0x30fa4a5c81d1296 0x12ea502c387062a 0x1f8a5f3c4c118a2))) (q (q (w 0x16cc413878b0b72 0x2fee469825c8b67 0x1f243b682610f39 0xe1c1e5842a987f) (w 0x1cec1954c518712 0x8141474cc98042 0x348e0be81a89a1f 0x8c3154225844a)) (q (w 0x256c6724d3b804a 0x4d26b1c75d0d52 0x158c2ae8e21091a 0xad443683cf111e) (w 0x13ac49f8ef50556 0xcc01a8e508557 0x2254654828e9b17 0x220c68c84bb1b1e)))) (q (q (q (w 0x2fba44acd8b017e 0x6f4725c00b17a2 0x13a455a8a251ca3 0xaac6c588951a22) (w 0xd4019867506f6 0x2256715828e8ceb 0x3884745839d0016 0x1af414884c31106)) (q (w 0x208433a8a131ad2 0x19d61bd82ab017e 0x30426083a519e5 0x34463a98a250016) (w 0x33cc1d28d410c01 0x1a9c225800b038a 0x208a688c7531a22 0x34466888d8b9cf2))) (q (q (w 0x281c3958e7306b1 0xe9c5fc84e90676 0x1aa219dc00b0af6 0x17c6512833b0be2) (w 0x343a710c6030d7d 0xbac3008ca9096e 0x112c00581c516d6 0x352c2f886a70892)) (q (w 0x19d41bd82ab1a22 0x4cc06e82468be3 0x227414583f10ac6 0xb2401c83a5097a) (w 0x220c5fc800b0596 0x3b5233ac37b0be2 0x15f419d4d119a82 0xb2401c8d110d4e))))) (q (q (q (q (w 0x2ad41538ef70596 0xdec155867509d2 0x564477433b8be2 0x1c1c152815d048e) (w 0xdec2f888a30676 0xcec2ea86ae8677 0x38c181433b9a4e 0xdec19d8de281c7)) (q (w 0x10942ab8e8a8677 0x17c64cf833a8aaf 0x27a233acab51ccd 0x3b1400548ef9d96) (w 0x1aa40a48d629a23 0x228c79c8bb917ee 0x3be41184d6386f6 0x23bc5e886991696))) (q (q (w 0x3902477c8671126 0x123449d8bd302b6 0x159427484ed156a 0x2d2e01a81010ac6) (w 0xbaa715c1ef17a5 0x912477c8ef1696 0x2f4405f828f1d42 0x23bc212841f0072)) (q (w 0x17c46b18c530d5e 0x2ad2477c37b0676 0x158c5e8800b1dee 0x40443388930e56) (w 0x1a3401a83590cee 0x23bc175868900ce 0xdec62986af1ac6 0x20622f8c5f10676)))) (q (q (q (w 0x38ac4ce46779882 0x392a344c9d50d2a 0x263443388930af6 0x11041e484bc8d1b) (w 0x352a433cbd10516 0x81410086890d1a 0x1a2619d837b0be2 0x17c434486571a95)) (q (w 0x19dc3f045f18676 0x3cdc2e5801a8caf 0x172c7a546778d6e 0x6406e828f1d42) (w 0xa9412382c70cee 0xdec19d85f10e0e 0x1e6219dc37b1bc6 0x106c2af45f19bca))) (q (q (w 0x1a262108b208cef 0xcee1bd8f3b0675 0x17f2346c56b0bcd 0xe235bc9eb13d2) (w 0x25c43c6489385b2 0x2f4c0ae8657129e 0x130c2748ab5103a 0x35b474a87cf1042)) (q (w 0x223433483f707e2 0x18b417082cd1146 0x14d479482ab0db2 0x3ca4550837b0676) (w 0x3cec1bd833b0a6a 0xfec2d0433b86f6 0xfcc2cd43fb8b3a 0x30d42cd478d87ee)))))))))) (q (q (q (q (q (q (w 0x34ac56448ef8b42 0x208a4c6c7f31046 0x28b2318c81b0c62 0x28b2590c33b1106) (w 0x15d459084f51276 0x2ae655c8de69697 0x82c3394c3586aa 0x208a105c5a10b36)) (q (w 0x28b419d4c419e6a 0x269e4e789a698a7 0x7143668869051d 0xa3a256cc85095a) (w 0x21a673f814b0562 0x21a2642c20d0ce5 0x32142ce88d3017e 0xcec73f8d25095a))) (q (q (w 0x13d444784bc90d3 0x2fc0a5828f10da 0x170c1aa8de70b4a 0x34942568c8510d2) (w 0xcec37d8e7f0012 0x1672256c33b1696 0x1bee47788d3112e 0x14346ac80eb1a21)) (q (w 0x12ec1e383a7162e 0x217a434c4ad0982 0xa340058bf9162e 0x21d425688690182) (w 0x219c76144ad9882 0x32a42c9815103da 0x1aa461a80bf051e 0x12b40048005038a)))) (q (q (q (w 0x310419d86af0b86 0x217e667893a895b 0x15d46298b210182 0x12b619d84ad0d4e) (w 0x21b4434c1b9051d 0x250a49dc4f510e2 0x12f258bc3f707e6 0x199444e493b9276)) (q (w 0x2d2e692833a9643 0x3104590c3a51641 0x12b62568e7f0676 0x12b419d85751881) (w 0x7240768bee895b 0x35042cd40ed8a1a 0x5644d341c98b7a 0x35042ce49a7800a))) (q (q (w 0x2fbc2cc869697df 0xab443384230462 0xd544d3889517a2 0x1bec16580bf0392) (w 0x16f473f865d0012 0xbaa0e4c33b095a 0xfec0c281450e0e 0x39fc32e81c9006a)) (q (w 0x72619d84ad0b7a 0x1666060885f1105 0x312c01b839901d9 0x30444185990982) (w 0x1a9c2bc8575145a 0xcec25684f70392 0x219c7648bd081db 0x71437d80bf051e))))) (q (q (q (q (w 0x3b720e4c33b1cfe 0x164c0a88867055a 0x71405f828f1952 0x39fc0e48d250b8a) (w 0x170c1aa8ab90676 0x39fc00280090392 0x2e541aa41c98676 0x240e4820b095b)) (q (w 0x82e19d80ed1cfe 0x72427bcd6d1f15 0x164e14880ed0556 0x217e0a28c850b49) (w 0x2fc3398e25051d 0x164c42f81830066 0xcec10585c306aa 0x60e73f80090392))) (q (q (w 0x7260de86190bf5 0x29e40e486750959 0x2f42105c5bd0ca2 0xa3c080856309d2) (w 0x155c1aa85a10296 0xe405f86ad0912 0x82c73f80090cba 0x3b419d81830b7a)) (q (w 0x21d455a84b88307 0x2c841d286650ba2 0x12b65a58e7e8417 0xd41fd818505d5) (w 0x39fc19d8183006e 0x7b40c28e348aaf 0x12bc0dc828f05d6 0xe6447641b9956a)))) (q (q (q (w 0x91c0ad88408b27 0xbac58b84bd048a 0x188c0dc859317a2 0xd415585571c66) (w 0x3b40c1820b006e 0x12b473f80090676 0x12bc15388688373 0x2672153c4e9156a)) (q (w 0x164c383814702b6 0x1abc7198623054e 0x39fc00484ad0372 0x3b40c1820b0556) (w 0x3b619d892d0676 0x1abc2e2859118fd 0xd401b800b05d6 0xcec07685790aee))) (q (q (w 0x51c2cc8a2c828f 0xcec07685750d4e 0x2c60f8706828f 0x15e42bb8147116e) (w 0x2902076c33b01da 0x1bec10685c306aa 0xff42cd41478072 0x14cc620418387f2)) (q (w 0x1124225800b028e 0x6e6076833b0d52 0x21d2105cea1051d 0x112419d8533028e) (w 0x2c5908542828f 0x1aa4224844b028e 0x43c076833b0372 0x197401c414781da)))))) (q (q (q (q (w 0xcec49681468373 0x143c4a58822828f 0xcec0a3857501da 0x168a076c33b125a) (w 0x23544464147830e 0x19b41a9859a854f 0xb7c46a80388557 0x3b46c6833b01da)) (q (w 0xd543378a4087fb 0xff2256c0090072 0xe8a1fec0ed05c2 0xe8e26084b901c2) (w 0x155e3df89a10f4d 0x1f222c8c6670c01 0x33943ae45938be2 0x1e3418b88ee8b33))) (q (q (w 0x17c61aa88ee8ba3 0x31ba333c6671785 0x33046bd4673868a 0x217e29e88b88ceb) (w 0x318429e82cd1e51 0x21a629e88d490cf 0x35f2433c86718c2 0x110c2738cb30a6a)) (q (w 0x22e65f08066912b 0x285a476cf231055 0xc7c00583ab1a2e 0xc7e221846b1b7e) (w 0xc7c4a5c4c31b55 0x172c476895b1172 0x3d343dc431f9236 0x1aa24adc7710f42)))) (q (q (q (w 0x8044d18443063e 0x232416f82e30cc2 0xc7e43388950cea 0x19d636c853f05cd) (w 0x14fc48a894b155d 0x246c22188ed0072 0x35844cf8867063e 0x225618f8cf9063e)) (q (w 0x22543388c990db1 0x14f4794431f863e 0x19cc3c74671863e 0x24944178b410f4e) (w 0x16cc69a87e11016 0x287a339c8191ada 0x331c00b86730906 0x8dc0f981490afe))) (q (w 0x1aa42098e930c46 0x19c416e828b051a 0x12e42608c9d09ce 0x225c31683f107ee) (w 0xdc29e8e6f0db2 0x219c221831f006a 0x3e7 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224854557343762),(8,213307940339721),(16,224855228514332),(24,222656339492894),(39,106663500800151),(41,72241951834150564043260051),(44,1117025214377279707),(49,990909029500002451),(51,129758010237125),(64,10256813081834014621720),(75,4464440851152175808532),(100,1270046982970499095),(102,4612231016109069262903),(103,46733606715421),(110,116558635663509),(113,869298093987963029),(118,1144051209248342203),(122,4686035994707789045816),(124,698225990808482368784529850389),(129,1008928924963709084),(130,990912328102043799),(146,1144050660432199899),(160,8302034751047790502041),(163,8781695141206178586799),(167,71939794188730202393526444),(171,8338716546370672861347),(182,508963939410108451),(193,1044962122311393487),(201,4464440851153048338457),(203,3837215532096711630856),(214,71939757254667319009304626),(218,441402796966109239),(220,8892375605648972603550),(223,68311909709049317496742046),(224,1058459173606678686),(228,8892402629447102455981),(229,1049465171914481850),(233,68723436568621),(234,112162736734356),(236,508967238012370989),(249,9408961002557383860437),(251,132506990543023),(259,1062978719843958959),(261,846779545558491290),(265,4685981958660092715049),(267,562985691307679785),(271,33852800929542432855785502),(274,8892375579258613211272),(282,131954281685164),(336,2804193363119000879132),(339,140203236507835),(340,117110606168221),(341,9408884439714182586563),(350,16980336833),(351,1139531116543746234),(380,490928097269751840),(390,12027736557651680100423),(392,119860593516741),(398,589330491430671611160809824443),(403,50583239761987),(412,140202699612347),(413,136904634491092),(415,6308831299),(433,2271887396154256138207128837144584),(438,139654083764327),(442,869289847181066376),(444,9187437915494820290696),(445,1121522766086627540),(446,126458870620267),(447,5172640919135237649581518840619194),(458,27203708975719462916685852),(465,67103463608385938738667706),(494,508966138500866127),(498,5503574038),(499,7449755727),(509,1044962122311262374),(510,136903896236219),(511,71939388288306286689861830),(513,240184851173444856839588266012),(517,802219301670082655317312184386),(521,12550774953),(538,216059739791394),(539,53881774465043),(542,26106028066),(543,218259165700130),(544,15906611389),(547,1058467972921188538),(550,119860996235427),(568,373837805493084198),(598,9408879922368914677918),(611,436900847008981065),(621,436900846606229533),(626,29017651170518961221894172),(635,138554573144124),(642,139103993241788),(650,4685909893919564898329),(655,314474552489445781036144640044),(660,69826572410959),(664,38084705520614419095470110),(678,626431816091527128884751826992),(683,8855274924974350467110),(684,106663903510679),(685,1085496715363328169),(712,8671010170415783207082),(713,7822284278447064465472),(716,954855490852159634),(719,8892389116999288537254),(729,1080990367829262441),(744,8560329705973593170078),(753,90069069184355891866329122),(758,817073675336435017756311044138),(760,70126220951337324852560030),(784,16980517037),(785,138554573168874),(786,8892402627797768020144),(792,139654084771951),(800,1080992568865448033),(807,4685977456161453359134),(811,126457260343401),(814,1085495069048692899),(819,8671014676765800259753),(826,77077802637005579628232878),(827,68010268698602297288630432),(829,76472675166985515606483000),(836,557139516568416716589156761752),(837,72846599242925462586622112),(838,495455339820146730),(839,129206911778965),(858,9187514498682141212858),(859,8892389100502520152220),(865,1139543212782493849),(869,76473450412166856815542425),(877,213859441066002),(878,1013430876397371487),(879,216058464321554),(880,216059135492124),(881,218257487577106),(882,220456510832658),(883,220457182003228),(884,224855362748446),(885,8892402629997261234383),(887,3252489),(888,6174711828),(889,29017023774026831604449304),(890,217708402933788),(891,220457316237342),(892,4132561623149539852316),(893,1044962122311254174),(894,213860246470686),(895,2878034374362090684444),(896,217708537167902),(897,3219733),(898,3219749),(899,12953542820),(901,3252501),(902,153387106943006),(904,188188649182078800251909742610),(905,3252517),(906,23576045938027306682605586),(907,3186971),(908,27203266064684668397215762),(913,1139532216457986211),(914,1071985919098699949),(917,1058466322244468931),(919,74961665948361060815274180),(921,4575134837390646280220),(923,508942496047751209),(926,3187015),(927,3252551),(929,3187019),(935,1270064574820999191),(936,136904701649097),(937,15772377283),(938,8892393620597372362925),(940,136904701550793),(941,56631157735497),(942,11275616404),(943,14295564435),(944,71939757254721205549359317),(946,864791194214801465),(958,819747501359702073),(961,72846488539942471228522672),(966,1044962122311262411),(968,74961887183174310477234296),(1024,1008926177526521949),(1056,112161730027669),(1057,136355549855849),(1058,8855473099851233566804),(1059,864791195288543289),(1060,986407079945732249),(1061,11342733460),(1062,117112149713044),(1063,9298240005718480060540),(1064,215509513912350),(1065,3800349060048760324114),(1066,31132717844420014532444178),(1067,68312389414486470093455506),(1068,9408897944465281007823),(1069,139104127639708),(1070,2804202360970796040210),(1071,9408897943914921189530),(1072,508965588745117734),(1073,1148549312391004318),(1074,140203773485214),(1075,140204444442817),(1076,140203236483279),(1077,8781708649255677542556),(1078,139101912670395),(1079,1139541013624758459),(1080,139103053766828),(1081,128654538793125),(1082,14698569890),(1083,15772475602),(1084,1148540515224240286),(1085,140202699612334),(1086,23576857711881583510011934),(1087,463901551636135977),(1088,30790016974873),(1089,999920078253678739),(1090,103360267722834),(1091,3800380596242677555223),(1092,140203907596495),(1093,140201558499486),(1094,17114448059),(1095,16980222155),(1096,8634112177563251892320),(1097,113262248517790),(1100,1085496718316355754),(1101,132507192058014),(1102,1071985917487964323),(1103,13691789501),(1104,138554573144156),(1105,16711950489),(1106,16980476097),(1107,6912958543),(1108,468430992672702543),(1109,68725987041340),(1110,3837283095438514528281),(1111,67103500542409780936261790),(1112,1013431976647631002),(1113,1085473625686220960),(1114,8523620443),(1115,16711999657),(1116,1049463522445557957),(1117,68725651284027),(1118,9408924974859540881584),(1119,8523751503),(1120,8523497551),(1121,1040463),(1122,1144036913784996014),(1123,8117540287063797637321),(1124,136905372639433),(1125,8523751527),(1126,139104396091548),(1127,8523489359),(1128,69825498570784),(1129,13825794206),(1130,140203236507855),(1131,8892375593004656287920),(1132,1040481),(1133,8781695141208057634985),(1134,8523669583),(1135,16980345025),(1136,67103463608383189422661794),(1137,53332488708122),(1138,508960090515644448),(1139,16980517077),(1140,495453140528414793),(1141,544997684500291657),(1143,8560329705973794521246),(1144,140203907703006),(1145,12281241623),(1146,1071984267951423590),(1147,1071984270166999079),(1148,53332488708128),(1149,69823804902848700724215863),(1150,1071983718195552295),(1151,9408924972110828871846),(1152,1148549312122568862),(1153,71939646596776409353797790),(1154,16980123796),(1155,8892344075503443116185),(1156,8302007716801951219848),(1157,2693476858882863341588),(1158,139103993290945),(1159,139104395944129),(1160,8892375605649106927791),(1161,131954818482281),(1163,1067481769648562348),(1164,8560329682332281020552),(1165,139104395944149),(1166,999920078253891738),(1167,14228742341),(1168,32342123319906909152313362),(1169,213310356422684),(1170,4169459615997977436233),(1171,45084674809881),(1172,30830043577578349324943378),(1173,53881573171255),(1174,16712081639),(1175,69521241339020269149429909),(1176,4169450606599229481008),(1177,32439351566358),(1178,130306356609221),(1179,8523726945),(1180,1053968770064703592),(1181,76472749431393403960320154),(1182,4169401061504159588377),(1183,139103322202300),(1184,1044962120432017571),(1185,1071983718196240547),(1186,16040058974),(1187,17114579055),(1188,8191345281055143182492),(1189,121508921294973),(1190,6174711876),(1191,4169459615997977174057),(1192,51682549882905),(1193,436900847075991577),(1194,279805884750127966435708051464),(1195,12684599388),(1196,8560311681679344820360),(1197,102266796441665),(1198,1071986469458731210),(1199,508960090515800137),(1200,4058752127208773836841),(1201,119860995194963),(1202,117110606168211),(1203,495454789863006281),(1204,508965588745117766),(1205,1013427024885391496),(1206,69826572509278),(1207,51683153862681),(1208,68727060914268),(1209,1085497266528452719),(1210,56630352355350),(1211,3800380596242744795186),(1212,56631157809225),(1213,1958015),(1214,8781695141208057520291),(1215,1139514621788799134),(1216,140203907670238),(1217,14295728275),(1218,1062978719441445059),(1219,140203505017054),(1220,4169450606598088564777),(1221,7969813182946242404488),(1222,139653010849862),(1223,128656686538949),(1224,1139547609620979898),(1225,8486511200633676578936),(1226,140201558466718),(1227,140201558548654),(1228,9408924972659376513193),(1229,8781695141206715580574),(1231,16712081577),(1232,32439351566374),(1233,72846562326918766200946864),(1234,8633941019887496151101),(1236,1144036913785028782),(1237,51682550095951),(1238,139103322218668),(1239,139103053717676),(1240,72846488539929276753395888),(1241,1040415),(1242,68725987065885),(1243,56631157661718),(1244,1139532766281162962),(1245,128657827389637),(1246,131957302050973),(1247,122609372348567),(1248,837753097467387927),(1249,139651869786294),(1250,69826169856094),(1251,495453140528062499),(1252,1008928922883293336),(1253,68726725288027),(1254,7416352313939464470676),(1255,136905372541081),(1256,136902687924377),(1257,51680737910809),(1258,1085498367650930864),(1259,4612122903329330618393),(1260,68727060914236),(1261,6308978758),(1262,8523571270),(1263,113263322398919),(1264,8523620383),(1265,499930348655099951),(1266,8744810636617775857818),(1267,8781713157805590569165),(1268,132507057873052),(1269,132507192090782),(1270,1013423178809458849),(1271,945843343258230931),(1272,7969898756287098986644),(1273,9408897943914786971846),(1274,72846340934452039373889689),(1275,14832402589),(1276,1085497268139319472),(1277,1085495068512084144),(1278,614086269754247216448298090689),(1279,65289632134584929007206536),(1280,71335294313361752313847966),(1281,7969898756287098986646),(1282,70126073332352037504467080),(1283,76171182144862937689981130),(1284,1787965339641208866),(1285,76171182144862936817508547),(1286,8781713157805590323373),(1287,124259109716130),(1288,123159933067357),(1289,131957099831405),(1290,819747501359243321),(1291,14094401699),(1292,136347026006057),(1293,1071984270166769859),(1294,122607761547410),(1295,65289853509024612403929224),(1296,65289853509026811628535944),(1297,15772328131),(1298,15772303523),(1299,9298240000219713241108),(1300,138553498181652),(1301,127008828047506),(1302,15504007314),(1303,1085496716369977517),(1304,508966138702258250),(1305,126458804101314),(1306,122607761555607),(1307,8338932739496235008195),(1308,8892402627248079315142),(1309,8670987650768714547362),(1310,140203907571905),(1311,8892402629444485013660),(1313,4464440855001540362265),(1314,51681744576537),(1315,14295769245),(1316,72846562344929316084162736),(1317,8781713157803979694253),(1318,139653010899039),(1319,15034171487),(1320,1008926177526276180),(1321,2292152473993411371787285275279383),(1322,22971951954095916701679640),(1323,139103993241793),(1324,27203266064685767975985170),(1325,2804229396314603143186),(1326,14630527071),(1327,16711753881),(1328,152287461081116),(1329,16711852185),(1330,27505866598602031528951835),(1331,76775644991607210157211760),(1332,8560329705973391835302),(1333,8265136760400524181693),(1334,2679109),(1335,544997681681367081),(1336,53882177216562),(1337,58829979541554),(1338,109962438058089),(1339,1769967986112372780),(1340,1085496718383702214),(1341,31133492661720353645772818),(1342,6308929558),(1343,139103993036956),(1344,1071986469458256035),(1345,136904701452441),(1346,131957099847791),(1347,69825498677327),(1348,45084607799346),(1349,31435871780643095672332324),(1350,113262651170974),(1351,102266125508775),(1352,8634085102639039438944),(1353,69825498619926),(1354,1866192156918382974767007470419986),(1355,3136239257294674796552),(1356,155585995964444),(1357,6308405267),(1358,23576414872910430543773720),(1359,8154433744421065490568),(1360,140203907571899),(1361,4612122903329330626585),(1362,4888650045274046749079483991851178),(1363,986394981894971547),(1364,463903200970727465),(1365,120410819035293),(1366,8781690634857772146863),(1367,8191345281055881461946),(1368,53332622811168),(1369,990912328639266975),(1370,123709890977964),(1371,3579091738697908314141),(1373,131407411994782),(1374,8671010170415514697886),(1375,4169459615448221458505),(1376,508960090515644445),(1377,544992183452057641),(1378,117112149917858),(1379,594281344819634415148780257416),(1380,6308929606),(1381,4612194985665399988265),(1382,6308798531),(1383,50583642480708),(1384,468430991464669252),(1385,71032583247640517277892755),(1386,13624737989),(1387,8117540287063797620936),(1388,13826007223),(1389,508960088569225241),(1390,68727060570157),(1391,68727060521005),(1392,4612194982365254492201),(1393,68725651234845),(1394,68725986779165),(1395,68727060832333),(1396,1747465382480584763),(1397,495453140528382022),(1398,495453140528382025),(1399,33852911673072115048087580),(1400,29017208394613598349262876),(1401,58830784970802),(1402,8523751531),(1403,139103322153148),(1404,468421095658692678),(1405,8523751471),(1406,16711950549),(1407,1144046262452797664),(1408,8302034753246813757597),(1409,13624737991),(1410,32342418481323986898894866),(1411,1013430327178862740),(1412,8302034753247350628505),(1413,508942496047759407),(1414,4685963945909508595762),(1415,98531217803721369717325846),(1416,8892402629995650359469),(1417,1085491219281576092),(1418,423388948615307290),(1419,1040445327000658083),(1420,8892344074404938490016),(1421,14630772831),(1422,8892389116999288766630),(1423,9298154425778942984345),(1425,37782916792067182656290881),(1426,4611978783192714027033),(1427,4464621033074113126441),(1428,8892344074404938457248),(1429,126457663250629),(1430,72846340934460285912662152),(1431,16980213949),(1432,463915846495297561),(1433,138554371817629),(1434,14295728281),(1435,119989688071918282883874857),(1436,105563922071704),(1437,990912328840634522),(1438,56631157760073),(1439,67707815756635976940814472),(1440,62129588461641),(1441,4685981960860727042096),(1442,34155991619645370628620324),(1443,720663361822556296),(1444,140203907621071),(1446,571987942693027887),(1447,508960090381574217),(1448,69826572460111),(1449,5704753181),(1450,5704917069),(1451,35737886392349),(1452,50583642480660),(1453,51682549882911),(1454,68726725189709),(1455,990912328840544404),(1456,74961665934849711573115017),(1457,571987942693027871),(1458,1751970081485447198),(1459,14832083004),(1460,128658296528990),(1461,1144045709878018206),(1462,34156213156237182746763305),(1463,68725584338964),(1464,68725584339004),(1465,139100771614868),(1466,831929559901820997195992203296),(1467,1035928530884771990),(1468,9371999958216128069696),(1469,6577365042),(1470,68725986992196),(1471,6510305302),(1472,1040475),(1473,8523571222),(1474,8523702375),(1475,68725584175133),(1476,6510305350),(1477,56631359135817),(1478,8892402627248079167657),(1479,10403119255),(1480,1062978720179380399),(1481,136905372737737),(1483,252231817850200084),(1484,72846304040963891955007624),(1485,71334925383000922126885060),(1486,69825498677328),(1487,1071985919434211494),(1488,103365637111970),(1489,8154442768665032343698),(1490,1008927823371681944),(1491,9335133495515434983589),(1492,102266259726501),(1493,8634085116382598930465),(1494,122608969900226),(1495,64382716206256697879199880),(1496,8523726939),(1497,130305551278274),(1498,34155032438498081972142108),(1499,116562393858200),(1500,986404880788152472),(1501,4132561623149070090268),(1502,1787975785739903027),(1503,1040442028197167250),(1504,9297978736455274872870),(1506,8892344075504718618825),(1507,16980467932),(1508,139104395952315),(1509,70125372288515545213763736),(1510,1747465382480543803),(1511,15906472100),(1512,13691756731),(1513,13691740324),(1514,1062978718233223331),(1515,954870333856481429),(1516,8892402629997260972201),(1517,6863008519275973943350),(1518,70126184012814281074090120),(1519,990910679573217433),(1520,130307363242181),(1521,8855491097757337100342),(1522,990912328102273171),(1523,70730351788228314702299290),(1524,563012083009724501),(1525,74961665934850261261656211),(1526,68726725288021),(1528,292766964886265881),(1529,59927746248749),(1530,126459072594119),(1531,8486457137643985862808),(1532,1058467972988494019),(1533,113261979877526),(1534,68726725025851),(1535,8523669551),(1536,589330491430234693269357027410),(1537,562985691307679776),(1538,68725181521949),(1539,572025879736836155),(1540,572013783632461897),(1541,69825901322313),(1542,68723839270941),(1543,563003285440045115),(1544,139104396075228),(1545,94569275646117),(1546,59929893904416),(1547,116559441059992),(1548,117110606168217),(1549,8781713157805590405283),(1550,1139532216055341243),(1552,1135030265628328122),(1553,3837197517698202148902),(1554,14295531673),(1555,4612194960923368546345),(1556,54432000286740),(1557,69826572542049),(1558,1540117),(1559,499733),(1560,1148547113099509926),(1561,35737819299865),(1563,8560194570494699405465),(1564,17114448055),(1565,1044962122311065766),(1566,8855509136350269907053),(1567,7822284278447064383545),(1568,139654084772064),(1569,140203504943311),(1570,131956429430987),(1571,9298167940976408666268),(1572,8080592745273945858196),(1574,67103463608383188885553298),(1575,864793395251757207),(1576,594281344819634416248291901576),(1578,122608902529182),(1579,8781695141208057634991),(1580,1044962118485696648),(1581,864788446912536744),(1582,123159329726664),(1583,945843343258189971),(1584,17114448065),(1585,8892393607402762928297),(1586,68726725238869),(1587,864779649745617045),(1588,107212988154007),(1589,7600959387705820774551),(1590,140203505017057),(1591,3800470672084522426409),(1592,16980467931),(1593,102266125508770),(1594,8781713157803979784364),(1595,579423645315825850893220642836),(1596,36573806423938775883636786),(1597,71335294344902343740719266),(1598,684600475983249473),(1600,123709890928812),(1601,68010194880097506322563220),(1603,9335052420823920246940),(1604,9335124487216131555484),(1605,12953297049),(1606,130304745775252),(1607,15906218132),(1608,9298154414233064259749),(1609,8486511180289757937703),(1610,31132533394994226776055830),(1611,1067477920552427668),(1613,16979959956),(1614,121510733455532),(1615,139654889947260),(1616,9408879922918737649830),(1617,1085494517682479270),(1618,4021732516828828614684),(1619,126455112474729),(1621,264946674347497482404600463388),(1622,139099832082580),(1623,140202833862849),(1624,140203706294465),(1625,1121520016971964612),(1626,140203907596481),(1627,16980517084),(1628,12617851043),(1629,16711999689),(1630,139103053717693),(1631,16980476117),(1632,16711852233),(1633,8633941001195530043449),(1634,136903493492905),(1635,1121528264047001753),(1636,2804229396314603225116),(1637,71939757254709658328064167),(1638,8781708641010212880551),(1640,562999986905235482),(1641,127005875314838),(1642,5704826902),(1643,119860995276870),(1644,846771299221258388),(1645,8301994215350193037460),(1646,114912388505794),(1647,1080961229026295973),(1648,71939646596776409353871518),(1649,92370051023005),(1651,995412076083191954),(1652,16980517083),(1653,103912238227547),(1654,72846562326909969168187560),(1655,1085494518957400233),(1656,9371954865034578108441),(1657,13825958071),(1658,7121231435306416496776),(1659,140203706294479),(1660,140201558466734),(1661,14351828114618972332050),(1662,70125519893996081396629640),(1663,76468727554745441922326584),(1664,103365704229012),(1665,36574175493945281862967337),(1666,112163139453081),(1667,574472490285780533497394913416),(1668,8634067138824910708890),(1669,8892371081156141301896),(1670,12215083159),(1671,103366643802266),(1673,32946106618881253572853788),(1674,8892344075504651509961),(1675,1135019818925662394),(1676,120960977551519),(1677,2080862),(1678,15168397525),(1679,9408830389920309264538),(1680,123159530414173),(1681,8560113505701809430664),(1682,15503868067),(1683,2080991),(1684,8707921672961711890605),(1685,15033426015),(1686,17047486559),(1687,123159530414188),(1688,2080992),(1689,116560715472954),(1690,15705358435),(1691,1080990367828803655),(1692,1144046261780742239),(1693,138554573168797),(1694,1144052858850607199),(1695,2080878),(1696,2081007),(1697,112162736808099),(1698,13691789476),(1699,128658296529007),(1700,15705358463),(1701,17047568614),(1702,67103500542409232119693461),(1703,495454789863006246),(1704,614085967522792316639630737608),(1705,15704514663),(1706,8892393607403165802672),(1707,1148550411030585527),(1708,129758144512175),(1709,9371810749850529398843),(1710,563012083009462331),(1711,1135039063197745338),(1712,140201558499502),(1714,986394983572717723),(1715,113812339900598),(1716,131957099831356),(1717,8855491124150650011712),(1718,138554573144173),(1719,105564391481393),(1720,1058470717337813140),(1721,7748506298356499398804),(1722,76169706220666913933443220),(1723,1139534415682822330),(1724,1144042963649233000),(1725,131957100691656),(1727,117111008805013),(1728,8117540287063797547170),(1729,7822257256849300242490),(1730,112163139387540),(1731,106663500767381),(1732,959378883769303187),(1733,139654084772070),(1735,990912327565197471),(1736,954852741670437013),(1737,100065759666233),(1738,70730757621106484413374650),(1739,1008922877649961085),(1740,8670969634721742938274),(1741,1062952877897916580),(1742,76171477256712379035877500),(1743,1071985367463542883),(1744,76170591641841359345385532),(1745,11879686292),(1746,9408924974858399916207),(1747,13691789460),(1748,70126183859670450447859848),(1749,105565599539292),(1750,102262970875969),(1751,8191340772507579359426),(1752,14227636244),(1753,129206710714514),(1754,1085480772847411358),(1755,117111008854178),(1756,122608030015637),(1757,9298194951023394275410),(1758,589330793994154389098380648603),(1759,8117553796212875280533),(1760,1085491219281748157),(1761,8892393622247377756318),(1762,72846082657525255842046111),(1763,138554573144285),(1764,95119232762004),(1765,131407344656581),(1766,12617883817),(1767,5172628539734807906794770336891055),(1768,7084112740785926398007),(1769,8855301948775836131449),(1770,105565599539308),(1771,11611218068),(1772,8670929096825860751524),(1773,71939794188732401953521810),(1774,9408902456310104449197),(1775,130305014317181),(1776,9298212978621948969053),(1780,102266795999314),(1781,46734747664413),(1782,569520125296690692432769613878),(1783,74962256307231159481712694),(1784,986400480124199067),(1785,8486322012608304758866),(1786,1008908579635978298),(1787,31435871780657390867111959),(1788,1085495068377850032),(1789,139652204838995),(1790,9298167936026860560442),(1791,12617809941),(1792,1013430876733325465),(1793,8855301948772010819676),(1794,623994323983120700674055553116),(1795,954868680293384256),(1796,9298240000219713241181),(1797,119309629399193),(1798,1058463024514875541),(1799,14094237844),(1800,864791195288395835),(1801,32439284342809),(1802,113811936993429),(1803,8634062631925674623125),(1804,8117553799512148492474),(1805,8117553791811473039506),(1806,9408852908469007352016),(1807,1085497267535339696),(1808,15905824828),(1809,8707921675710759395486),(1811,15906341037),(1812,8634085149369223168093),(1814,139653682085982),(1815,117110941900953),(1816,1035888394414866470),(1818,8338770589565932830883),(1819,1040455773703495846),(1820,274855031287409714097526390812),(1821,6715371508047794724962),(1822,123159530414140),(1823,8265096208206829166646),(1825,53881774497847),(1826,9298113878537412771938),(1827,837756402512593042),(1828,16912187452),(1830,9371783728252764823613),(1831,16980213924),(1832,71032472495104737959846050),(1833,72846562344924368483131548),(1834,8633923006041897058458),(1835,579423041849166343594398990483),(1836,986399931912011934),(1837,9408830389920308936850),(1838,1013430326977437892),(1839,2109625644049427100349318314573842),(1840,4868357718850088553022947400106058),(1841,56630553681942),(1842,13825851547),(1844,17114341430),(1845,8892402629995583348912),(1846,9408924974858400030896),(1847,140203907571919),(1848,544992183720534057),(1850,999919528095088794),(1851,986405430275440794),(1853,17114341434),(1854,123709756711065),(1855,15168397474),(1856,60480119693379),(1857,103365100150937),(1858,873798943896707223),(1859,986405429872984217),(1860,1747465381138309164),(1861,70730462473201304254800026),(1862,990912328840544403),(1863,756688308402659385),(1864,1085491219281748151),(1865,139103120875733),(1866,4564091872698069243798862196621464),(1867,105563922063512),(1868,8892344075503443386521),(1869,68725651447837),(1870,8389304349),(1871,71334925378498971968291012),(1872,11476992165),(1873,68725651382341),(1874,126458065911902),(1875,8855392018564662444091),(1876,68725651283997),(1877,18611159562524920518906271691882987548),(1878,5030621959832351089438170851983560),(1879,8781713157803979710639),(1880,960675323987496034489292357664),(1881,139104060408012),(1882,105561505374267),(1883,36573806423938775883669559),(1884,8892389109851255054537),(1885,113262651203758),(1886,1835135),(1887,13826007227),(1888,71335294322393693130547373),(1890,66196437184256244580515987),(1891,121509726617772),(1894,72544183289042124493758522),(1895,1071985918628880557),(1896,1013416031648350361),(1897,8892393622246639665310),(1899,4464621031975742414896),(1900,14832599197),(1901,8892402629995650212011),(1904,990909030104375449),(1905,9298023806542851833880),(1906,1319069),(1907,1058439382061842595),(1908,68726725288013),(1909,15033426030),(1910,131956428759143),(1911,8670987630974753603747),(1912,1067474622420263060),(1913,140203773247671),(1917,1139541013625012411),(1918,66499000712091072300875962),(1919,16980336853),(1920,10625756950164750401559),(1921,140203706294491),(1922,8633760831917305290802),(1923,106663500783765),(1924,549711876443371380334719647899),(1925,8265006138413305036892),(1926,1080995317913796767),(1927,1076488967493869762),(1928,3320756231030534529047),(1929,1139542113136640203),(1930,9298059838640687382600),(1931,138551351525468),(1932,508965588745117775),(1933,8633941017688204460089),(1934,71032583247640519693844639),(1935,1148550411030216862),(1936,140203504943297),(1938,959373385875620002),(1939,139653682085999),(1941,76775423657640544476872777),(1942,139654083698785),(1943,1058472370363621544),(1945,106663836426386),(1949,16711950537),(1951,1067474622017478829),(1952,17047617639),(1953,16980353243),(1954,684603773712670775),(1955,103360267722803),(1956,4169459615997977174063),(1958,35738087776281),(1959,554663635604325655115828756628),(1960,1080994218401947820),(1961,7822284278447064383547),(1962,128658296160306),(1963,9372026982013318267006),(1964,140203907596471),(1965,481942341645951023),(1966,14462756321575989264414),(1967,436900847075991583),(1968,53332488495135),(1969,153824911901540238392472745097629421240338),(1970,16980517089),(1971,8302034753246343717017),(1972,1080994217730908366),(1973,16711753897),(1974,1121519466746282136),(1975,9372081028500267262046),(1976,66499000599473590805627027),(1977,16712081609),(1978,563003835665784914),(1979,140202699612343),(1980,9408961000357622137015),(1981,100061867032601),(1982,100065759445074),(1983,481941790480883767),(1984,1144037465621266618),(1985,128658297282707),(1986,18777576763039185889032050067512737820),(1990,16912982124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8de56a8be10c01 0x80455289e91556 0x39bc4338675040a 0x23c429a88c90ca6) (w 0x7cc4788f7703e6 0x323c2fe431f9542 0x15fe64e84a908be 0x19c63958e8d0015)) (q (w 0x8de56a82370bf9 0xb9c102857f0ce2 0x2894433853f0dae 0x117c6b8457f8886) (w 0x313c55786a9020e 0x111c3358daf05ce 0x1754356857f0db2 0xc7c0f988670886))) (q (q (w 0x111e4338d6706b2 0x17f45fa8f3f0705 0x13bc25487610856 0x282c6bf4671993a) (w 0x814338846508ce 0x72c29f86d705ce 0x359c22384830d5a 0x28944c8831f10ce)) (q (w 0x5a18fc44303e6 0xc7e18f844714be 0xc7c23f85350d69 0x111e334888c863f) (w 0x111e22383390db1 0x21e218fc1f3063e 0x218c36c467185ca 0xc7c17182e50ce2)))) (q (q (q (w 0xd642bf431f83e6 0x1abc35881cb0a7a 0xc7e18f81f31ed6 0xc7a0f9c44703e5) (w 0x1efa0f9c1f31ef2 0x1ddc3d3881113ae 0x212403386b2863f 0x1bc7788447890e)) (q (w 0x15fe243844317be 0x2c01c80c110bd 0xc72338c2df05c2 0xe42bd853d0cd2) (w 0xb8416f84430ce2 0x3592338c443144a 0xe9418e84c10af6 0xc76221853d0cd2))) (q (q (w 0x209c2d989890f15 0x19ce5958c508b67 0x19d60f988691871 0x3582356c75f1459) (w 0x1b5e16f86b590d2 0x15dc35441f383e6 0x1e3e2618f168ebf 0xc7e41c831f0fa9)) (q (w 0x1b62424c57706a9 0x256c3e7485f8cde 0x7cc33a886710c7 0x4743b841f38afe) (w 0xab40f0828e8ceb 0x1a451641e183aa 0x168a44ac6a910f3 0x3494515489782fe))))) (q (q (q (q (w 0x14fc2f848ed8d52 0x110c43b45f18a7a 0x202c6818788922b 0x11aa4adc81f0fc2) (w 0x1cba4cec44309e2 0x15e472d49a78886 0x15dc15549d78f1a 0x12e444189d68557)) (q (w 0x275e03481e09107 0xc3c18b8dbf1339 0x7cc6e78443175a 0x188c7564a2b8dae) (w 0x28ac0f985350886 0x29065f58b5e9457 0x15dc45c8d950016 0x14d436b81f31456))) (q (q (w 0xe429e853f095a 0x1faa45cc53d0a7e 0x28ae41c881512be 0x130c2788d6d0d7a) (w 0x14d428788b91543 0x17441878efc9173 0x1b5c22185f111de 0x174645c853f0a7a)) (q (w 0xd5443d866f1335 0x14f429f85d10aee 0x21242d145d19172 0x17c6337817f0b3a) (w 0x14d42878aa10ba1 0x7cc29a89a68ba3 0x342459980c29093 0x1b5c003884900ce)))) (q (q (q (w 0x21262e8891b0a7e 0x14d436b8a411b29 0x12b4424800b03e6 0x19a45cc53d0a7e) (w 0x212642488b91766 0x3d8408d84070805 0x20543ec85510a9e 0x7d416a8f151b56)) (q (w 0x130c64e81cd10f6 0x14d428786d71092 0x1cba201c5d11236 0x21262218a1b061e) (w 0xcd45d983cb0d2d 0xd542d181ff134e 0xe40f985351092 0x14fc29e86590806))) (q (q (w 0x99c3d048498ba2 0x268a520c7891173 0x212464e8aa18442 0x14fc29e84030072) (w 0x100e2e886590a6a 0x24943f545d18db2 0x212635e8839102a 0x2aba552cf4d0f55)) (q (w 0x110c55cc4b915aa 0x1f82590c6d70806 0x212440e8b2b8b6a 0x19640f98d6d103e) (w 0x13c426185d10c5a 0x139c55c45d19642 0x100c36b84430ba2 0x17466e788ee8807)))))) (q (q (q (q (q (w 0x1b5e2ba82050b21 0xe9c1aa88d31861 0x14f429f887b0dae 0x100c33186d90806) (w 0x1b5e0f88f508807 0x20aa424c4031af5 0x268a477c7d1019a 0xa1255cc661044e)) (q (w 0x2ff43ad85dd0d46 0xd142d7829715d6 0x1f8440d87cf0f72 0x342405588211032) (w 0x143c20184430e5e 0x212448d81f30a6a 0x2ae401c42858672 0x14fc29e82850bbb))) (q (q (w 0x100c0f980590a6a 0xa160f9881f1092 0x327443d86611541 0x16429a853d050a) (w 0xa16424840303e6 0x2062550c1171769 0xa146a84b218c5e 0x1f825a5c1f30886)) (q (w 0x1af44274b958b5e 0xf6471c4bad9ada 0xe43058f6112ce 0x1af414f87e11016) (w 0x2e5440d87cf0d82 0xb840e688211032 0x3274261840305be 0x259e1668b4b09e2)))) (q (q (q (w 0x155414a84071245 0x2c7c771811d1b42 0x3d8432286430dfa 0x1f6440a84c311d2) (w 0x20cc2b585af0f86 0x259c0e6882b0fd6 0x2d2c64e84ef09e2 0x5740d544078806)) (q (w 0x252c20341ab8456 0x1af2203c9671696 0xfac62648e99ada 0x268e34d89a305ae) (w 0x268c5e1c65f132d 0x8b43c181ef1b12 0x130c2218bad05aa 0x100c14281cb193a))) (q (q (w 0x13bc20384f112ce 0x7cc40f44079696 0x120474b4407880e 0x22c42738e1d0ac6) (w 0xeac16f8e588f07 0x12e43c18425083e 0x22c405f844309ce 0x259e0698b968757)) (q (w 0xa44d1c3991119 0x2ec22184e70972 0x2d2e14284071162 0xbc40ae8dff0129) (w 0x139420486870b66 0x25c44ec807b01b2 0x209c3b985b50c0a 0x5bc21e42f1839a))))) (q (q (q (q (w 0x248c1a289270b16 0x1af44b8860b0eee 0xee4568443d8ad6 0xa7c21e84e5077a) (w 0x139406b89668773 0x1afc36087770c16 0xbc42d783b913b2 0x7346f787651ad6)) (q (w 0x126c5a582ad05ba 0x213c2a381f3089e 0x101c74983ab1cfa 0x2202178c403050a) (w 0xee61a289270d46 0x1dd41dc82dd1bdd 0x7cc17888251986 0xa1420383ab1cfa))) (q (q (w 0x18142f242f18806 0x1f9c3f2856b0c5e 0xeac42782f10fc6 0x12e41c68e930806) (w 0x110c142840709ce 0x1f446ae882685e3 0x10f61378c0c8773 0x18346b5877709ca)) (q (w 0x381473086050c16 0x213c76683b90ad6 0x26946b686be8773 0x2aba1dcc84f0772) (w 0xee43c1841f131e 0x113c24d82f11cfa 0xe3474985470806 0xa1420384e70972)))) (q (q (q (w 0x8e414142f18886 0x355c3e087a9052e 0x1f5c5a088370756 0x1fa44188829107a) (w 0x3a4c20181f305e2 0xa1420388b10156 0x16a42d787e685e3 0xee62408b088757)) (q (w 0x2122203cbc30db1 0xa161788285196a 0x397a178cded0f4d 0x11c03f869f07be) (w 0xcfc3ad836115d6 0x11e2d78345136e 0x267219fc5af05e2 0x37c07484bf15aa))) (q (q (w 0x13c436286c910b6 0x1e8a1efc2850886 0x1eec01c88ef05c6 0xb8c3cd45b3904e) (w 0x1f1c3d88039019a 0xcfa3bac7e70fd6 0x1dd42878323132a 0x14f429f83390b66)) (q (w 0xcfe1ef85350806 0x1cba2d9c06f1ae9 0x14d40f98443067e 0x3c2c4af8e02867f) (w 0x1dd419f84c31456 0x14f428783df0672 0x3c9219fc5350a7e 0x292c0ae857d0882))))))) (q (q (q (q (q (q (w 0x1cbc64e84a90ec2 0xc8c39582e30f22 0xd142d5840d06c2 0x20a441b82df0cd6) (w 0xcfc3f4887b1026 0x14f41ac82850886 0xcfe0f985350806 0xf7e2fe81df0d2d)) (q (w 0x13bc25489e90852 0x269c3bac4f3193a 0x194c20181f300b2 0xa1429e8535067e) (w 0x1e4651182848f07 0x3aba3ebc4031031 0x100402a8697096a 0xd144db836100ea))) (q (q (w 0x370c00580690a1e 0x16419c8dad0c06 0x1f5c41087910ca6 0xcfc48d87830646) (w 0x110c142853f0806 0xb8c3cc47e583e6 0x1e0c19187e5008e 0x12623f2c50f0fae)) (q (w 0x2c03484670b66 0x1ec45fe86031b86 0x1643ba83390f8e 0x1e0c41087910ca6) (w 0x100c29a833f1236 0xa1429e853f03e6 0x16bc3f2433f8886 0x14fc01c87d7067e)))) (q (q (q (w 0xcfe0f9881f0a7a 0x154c07980931539 0x2b04206863906ca 0x20e45768345136e) (w 0xbc2049c8150fd6 0xc8c1d5804705a6 0x6dc30185fc808f 0x130c64e84a90d7a)) (q (w 0x100c22180470e5e 0xb7c15f80930cd6 0x1f5c0fa83ab050a 0x14d40f9833f05de) (w 0x14f401c87e10a1e 0x1642ee40478a7e 0x100c29f853d008e 0x11e19f81f30a6a))) (q (q (w 0xc8c39784c312bd 0xd14287844306c2 0x103420188290b56 0x11c3f485351026) (w 0x16455c409383e6 0x11c43d8093106e 0x14d429e840303e6 0x19ac36c4047867e)) (q (w 0xafe02382850127 0x3582178c0470db1 0xafc14282f10cd2 0x1eec47787a285e3) (w 0x10b44f9433f904e 0xe941d184ef06ae 0xa14201844310b2 0x227418e4357808e))))) (q (q (q (q (w 0x130218ec669074a 0x1aa400585f5017a 0x110c36c8a251446 0xd5c01c8047050a) (w 0x11c47882f1057e 0x36bc45742bf850a 0x27a46de435797f2 0x12e425d83a1016e)) (q (w 0x2ea46e440b797f2 0x2c2fe806906c3 0x110c01b83a50746 0xd5c14243a39502) (w 0xafc22184e705e2 0x2f46d942f1808e 0x11c5fc88b105e2 0x110c14282bf09ce))) (q (q (w 0xa162e98bca808f 0xafe1de83b70a9d 0x23b2178c3171465 0x28c463b43578886) (w 0xb5418f8765067e 0x15c6df838d06ae 0x11c770833916be 0xc7e77f8d6d0886)) (q (w 0xd5e70b8e471a11 0xb8c19c853f063e 0x3acc5978c8c863f 0x20846d38dd28757) (w 0x2e401483ab05c6 0x3a3403483331a12 0xe419c8047063e 0x371a18fc53f0a7a)))) (q (q (q (w 0x7cc40f831f09e2 0xeae4a987d8863f 0x2102201c31f1d25 0x12ec25c8b5f1346) (w 0x3c3c36c442d8886 0x9c16f8e590b67 0x12e425d80bf085a 0xa12216c31f0886)) (q (w 0xc6c36c83f10826 0x3a1c01c88570016 0x7cc18f82a7008e 0x10b464e82df05c2) (w 0xc6c06089d68637 0x10b464e84ef1a86 0x110c2d984b88637 0x10b60238333065e))) (q (q (w 0x10b464e84631891 0x11c18d832f0666 0xc5c5f3431b863e 0xc7c55745b387e6) (w 0x100c45045dd8636 0x2f9a201c5dd0986 0x217c33685771cca 0x110c35486d90886)) (q (w 0x3c340298c4c8bbb 0xccc22186d91b96 0xc7c20185dd008e 0x397402340538636) (w 0x106c2ae431b80a6 0x11f425c831b131e 0x110c02984e70a6a 0xc6e48a8053808e)))))) (q (q (q (q (q (w 0x376a18fce8d1b65 0x8c503862b074e 0x15f40ab4403804a 0xa1443d800b036e) (w 0x55e029804703e6 0xe8462282f10052 0x3a345af8dbf074e 0x110c18d8ee11556)) (q (w 0x6de19c8053008e 0x15ec5fa896502ad 0x1d8422081ef0aea 0x327429e866b1bba) (w 0x11c74380530952 0x6dc277842b0072 0x30a0abc53d0a7e 0xc7a061c03305be))) (q (q (w 0x55c029844317f2 0x14c18e8d60836f 0xd41d28c4c85e3 0xbc616f82f08637) (w 0x1aa218fcdd70509 0x117c18f433997ea 0xc6c21583390702 0x7cc22182f10396)) (q (w 0x6dc4c384ef193a 0x11c743805302ae 0xb7c18e8ec485e3 0x1104646431b8886) (w 0xc7e0348dd6863b 0xa16215835b0509 0xc7c14286690745 0x1c034831b063a)))) (q (q (q (w 0x13bc4c38e8705e2 0x7cc0ab81b7193a 0x14a0abc053008e 0x37c473a41b7930e) (w 0xcbc2218db2850b 0xbc6029804702ae 0x18c09d8f7110b5 0x13c452b8eb3165e)) (q (w 0x292a09dc069008e 0xc6e64e84a9063a 0xce60f881ef12c9 0x12d405c80291496) (w 0xc6c0318a3500aa 0x1a401c866b05c6 0x110c29e853f05e2 0x11c0ab833300a6))) (q (q (w 0x13c478e813a80c7 0x18aa09dc0050886 0x18c049431b8672 0xe8c64e409380a6) (w 0xe8e01c8ad30cd2 0x1174339831f002d 0x2f414284bb13de 0xc6c04983a3006a)) (q (w 0xbc409d86710396 0x55c1998063036e 0x18e02980470886 0x30c005857d0805) (w 0x1582049c0330cd6 0x11c23e88b101fa 0xe4031853509ce 0x139c42c8bf90126))))) (q (q (q (q (w 0x14d44588e930886 0x2c1a029c05300c6 0x22c423e80530096 0x14e0318535008e) (w 0x3a1c16f82e310c5 0x2052031c2d5008e 0x24e7718dab0756 0x2f632c85bf0b45)) (q (w 0x14fc29e80630071 0x14fc446835680c7 0x2ebc04940c38a7a 0x1a5c0818a1d06ee) (w 0xc746c282e300ce 0x13cc64e822102b6 0x223470b80c30986 0x14c48d86610016))) (q (q (w 0xccc197853d0a1e 0x18e43d804700c6 0x61c05e836f0d2d 0x88451a8f830b7e) (w 0x12ac2348055063a 0x3a340348e87193a 0xe433080470886 0x14c29e853f00c6)) (q (w 0x1662df80588127 0xa411083391491 0x34245f28e190172 0xc7434a40b98666) (w 0x1a405c8c9d0442 0xe433080931376 0x16429e853f00c6 0x18e0f9804700a6)))) (q (q (q (w 0x14a049c5b30981 0x2fc44540b9947a 0x5a05ec4430976 0xa45e880c39b9a) (w 0x10741cc83f3070a 0x7cc0298059017a 0x11c5558ee10972 0x18c55780630886)) (q (w 0xe2a031c063085a 0x1a5a05ec45f0186 0x2f40ea831d03ce 0x2f4416f8039083a) (w 0xb8416f80390cbe 0x32740f9805300b2 0x11c743806309de 0x2f43c78062817b))) (q (q (w 0x1e3a05ec0531236 0x118c62480531236 0x13bc02380bd065e 0x18e05c8063193a) (w 0x27a401482210d29 0x32742548a2e8173 0x30e14886be817b 0x7fc61882471b3a)) (q (w 0x1a4c34d89990c06 0x2aac233837306d6 0x110c17180b900e2 0x16475c86531236) (w 0xb7c0f9804700a6 0x14c05e80b980c6 0x23205ec87b00c6 0x2c0348055163e)))))))) (q (q (q (q (q (q (q (w 0x3b3c5178dc30962 0x2e42798c9d13d2 0x110c01982df05c6 0x18c75c86531236) (w 0xe202ac04700a6 0x2f40298653016e 0x110c031885900aa 0x10741d283de816f)) (q (w 0x327427989e90072 0x16402a80b70ca6 0x18c0f9804700a6 0x36f40348c5e80ab) (w 0x3ae422180550016 0x27a45408ecf008e 0x14c031865309e6 0x345202ac0b7193a))) (q (q (w 0x11c02980550a6a 0x14e2e38896808f 0x1fca02ac633164d 0x8e438a4059808e) (w 0x45c08e86a50076 0x17442a98569145a 0x7d41ae840d0686 0x5846cf4063867a)) (q (w 0x9b411c8b7b04a6 0x1f8402987890f42 0x19bc40587b900c6 0xb8c564833d0862) (w 0x143c29f853d14fa 0x18e3e782df00b2 0x98c11c88fd04a5 0xcf417187a71d4e)))) (q (q (q (w 0x1fe43ea87bf1592 0xb7c337850f00c6 0x1e82031c81f008e 0xd1c430888705c6) (w 0x10c469a88191152 0x143c3f98a7d1592 0x20740318843008e 0x1a8c63c40639036)) (q (w 0xd2c5668454816f 0x1c04381873f00ba 0x1fc4a88ac910a2 0x2e6218847700fa) (w 0x1e402e840b08a9 0x1b6c42987090e72 0x10c43528241047e 0x17c205ec3470c5e))) (q (q (w 0x33fc410413b8b8a 0x309c4af893116da 0x1e246b787a104be 0x1ee43e7880b0fc2) (w 0x3df20abc2e30276 0x55c54181b78862 0xff402c82e30a1e 0x18c023833b0a7a)) (q (w 0x4ec4894157903a 0x2a0c0db87f28277 0x55c09d850f05c6 0x14f403180470676) (w 0x11c16f8c2080c7 0x2062031c06319d2 0xa7437f413b972a 0x18e16a806282af))))) (q (q (q (q (w 0x3ada0dbcea70f7d 0x2bac23a86390876 0x5bc03e807f10a6 0x98c11c89a104aa) (w 0x2dea0f9c7c90f3a 0x1fc429856f0476 0x1e5c23a847700fa 0x1e820ffcd330f76)) (q (w 0x8861a483471d6e 0x2082031cc7100c5 0x1643dc880b181e 0xb543e782df00c6) (w 0xedc14e8a6080c7 0x1b0454d854f00ba 0x254c22989b516fa 0x18c43d425f8862))) (q (q (w 0x112418b8c4c80c7 0x367c72187b8850b 0x19bc564833d1862 0xb8c10482df0f42) (w 0xa142d242f180b2 0x2a52142c0070aee 0x26840ba819714ee 0x1ca437780130f72)) (q (w 0x33c01888510e02 0x65e131807d00f6 0x1e8218dc2930dc1 0x169c1ae8cd5032e) (w 0x1bec09e84ad067a 0xcc516800b0b4a 0x824171858103ea 0xbca0cbc0370cde)))) (q (q (q (w 0xc7e5da86e10526 0x1c3c26b805d08a5 0x73c13f43398dee 0x248a0e7c29305e6) (w 0x8e40e78f4d0672 0x1bf438d80b50f72 0x10c413180cf0dee 0xc7a13fc5190a3a)) (q (w 0x9fc3d04339819e 0x7d424d81970076 0x207c28c851d05c6 0xa1402c880b05e2) (w 0x18c104803305be 0xee16a87cf0cde 0xd2405b888708ed 0x311467e40b7868e))) (q (q (w 0x8267408eb6832f 0x29da142cabf1f09 0x102c4a6854903b2 0x147437488510e76) (w 0x11d411081fe85e3 0x1644c982e30862 0x7fe0fa80470076 0x146475b800104fd)) (q (w 0x7fc3dc87a10443 0x264c171880b1032 0x11c01d805905be 0x15201dc49b03ea) (w 0x1c9c4288175080a 0x1fc2b885730dbe 0x94c12a86a500fa 0x2f202ac2630472)))))) (q (q (q (q (q (w 0x3a04178847709b6 0x18bc47589691152 0x2f621885a90ad6 0x3d520ffc6610db1) (w 0xd5e3d1827f8472 0xee01d82d50f9d 0x2d6a1b5c06310bd 0x9442c543738a3a)) (q (w 0x20921d1c47906ef 0x2034413882b17d2 0x20342d488108757 0xc9c14e8eaa876f) (w 0x214436f86c1180a 0x146428e823d0476 0x1f3a12fc25f16f6 0xf7e3d0832784c6))) (q (q (w 0x100e419856b1c89 0x31140cb8b610701 0x3c4412a442b923e 0x1afc305860d0506) (w 0xa5c11c8263181a 0x1ecc3fb87c90f3a 0x365c3e1442d8ffa 0xec1b5833a88bb)) (q (w 0x2cac40f403b808e 0x28643c4436b903a 0x372254c81d08eb 0x9140d082471316) (w 0x9120d0c0bb0272 0x6860d0828f10e6 0x260401d85d90562 0x11c24882e100c6)))) (q (q (q (w 0x15e40bd83fa8957 0x13d40ae8bd2895b 0x21d400588831cae 0x12c603182ab095a) (w 0x62426085b30b45 0x306002844b0182 0x256c49d84af0cf5 0x1f3c3c686a904c6)) (q (w 0x30400585790f42 0xb8401c82ab0962 0x207c03184ab0076 0x12ae0318981103a) (w 0x124401d81a10bb1 0x15320d0c0470562 0x2dcc02b84531ade 0xfec3548f33085e))) (q (q (w 0x12c4060800b0af2 0x202c0d080390556 0x1f3c170803b04c6 0x260425587a10fe6) (w 0x207440f804700c6 0xec48080631302 0x10ac47040c185c2 0xaac1a884ad0d4e)) (q (w 0x11c2e380391206 0xa8a0d0c03b00c6 0x152c39a86870c12 0x2d5c17b80b90062) (w 0xdcc131863514de 0x1e246b783d90862 0x1e8440d880b0f9e 0x9d42c086b90072))))) (q (q (q (q (w 0x11c01d87f306ba 0xb8406081a108ea 0x207440f80631302 0x1cca05cc0631302) (w 0x253c53786070c12 0x1f3c3c48263019e 0x11d440f87a11036 0x11c3f982750d72)) (q (w 0x260417080c10342 0x260440e80b900c6 0xb8401d890100c6 0x30608e876a8173) (w 0x1e7a05cc2dd0171 0xa1a0d0c7b71c86 0x6c40b585710e32 0x94c02a8b7b00fa))) (q (q (w 0x10c4067823904aa 0x126c3dc87a11016 0x98c3d0416b8b02 0x1fcc40d87cf02d6) (w 0x2b2205cc0470172 0x2e440f416b8a32 0x2e60318981103a 0x1bfa151c1811941)) (q (w 0x21a467c42ab8c6a 0xe205cc0b90076 0x23544cb442b90d2 0xec03180b90957) (w 0x12be01d8d608173 0x25a40b882f1016d 0x1e8431788611d02 0xf64405881911d6)))) (q (q (q (w 0x1f3c02387f3095e 0x19e405c88430172 0xbc28c81f2816f 0x1e74422862f0412) (w 0x1fc43fa87b30f92 0x15ac0d0402f8cf2 0xd5c3dd41a1901a 0xbc453e41f38862)) (q (w 0x21844758171110e 0x10c42b588a91d02 0x6c405e42f18c5e 0x8fc37187450bda) (w 0x1e643cb86a50482 0x15ac74088a905e2 0x10c40d081f30c5e 0xa1c03e8a58817b))) (q (q (w 0xac0d88255019e 0x2dec2b8857300aa 0x1f443d1823904c6 0x2f42d483b70f76) (w 0x2dc33c802f0862 0xae05c80470936 0x206a017c34902d5 0x2224446402b8056)) (q (w 0x11c67487f880ab 0x2f61708f1e816f 0x2ef412a416b904e 0x353c7408701110e) (w 0xbc2188373128e 0xd1c5de41f39eb6 0x210a1a4c58f04a6 0x2dc40581f300aa))))))) (q (q (q (q (q (q (w 0xec05c802b02d6 0x33a43ea405580c6 0x156015805504c6 0x18c02a80bd0f4d) (w 0x209a02ac02b0076 0x33a40db40b799d2 0x15405b856b008e 0x207c40d802b0172)) (q (w 0x5ca02ac2dd0057 0x17b40d8827714de 0x1b7c00187270e8e 0x8fc4308e81016f) (w 0x10c42b586a50482 0x1edc40788910f9a 0x2da05ec5a90fe2 0x1ee43528241047e))) (q (q (w 0x15ac31788611d02 0x93c1ec85a90862 0x33e402c881b0936 0x2e402a88190076) (w 0x135c49140b78056 0x102c0d78e071bd6 0x1b6c3a2873b0bda 0x90411f86e30006)) (q (w 0x18bc4758e810d4a 0x2dc3e987af0ad6 0xf6405e80590862 0x126c40c85a919f2) (w 0xac12780470076 0x33e2001c0b900aa 0xec67c40559112 0x2dc444881c816f)))) (q (q (q (w 0x207c015800300c6 0xae0d087f08007 0xac3f982f10f41 0xb344c988191036) (w 0xc16986791086 0x6da015c0470172 0xb3401584071a6a 0x18c05c800305a6)) (q (w 0x12ba001c0470076 0x1e82015c06311aa 0xac22e88211ba2 0x1eaa05cc003008e) (w 0xeac40d8be905e2 0x2e433c880b0fe6 0x211205ec0470006 0x2f433c85a90756))) (q (q (w 0x2e602380030172 0x11c001802b1841 0x5c432283488057 0x2a5205ec60b0dea) (w 0x10dc602823b053a 0x13645798f5b0d82 0x22a440583731036 0xa7405e416b8862)) (q (w 0x1b0412f8c050d7a 0x16bc40d880b1a42 0x11c131882102d6 0x1f3c3d088191a6a) (w 0xac00180b900b2 0x2e62b58e428057 0x2082015c2dd0055 0x15e43ae40bd8006))))) (q (q (q (q (w 0x1f3c136878882d7 0xac0238d9682e7 0x952015c81f017a 0x68637a86e300fa) (w 0x18c4c08d6d17d9 0xc02c80bd1016 0x2f6166802a8007 0x37a20f9c4031055)) (q (w 0x2f402c84311a6a 0xe01582d30006 0xe2015c0630db1 0x310c446403b8076) (w 0x73a05ec00300c6 0x1b940d0871b016a 0x2d611c825500fa 0x5c42c282211591))) (q (q (w 0x98c01789a10412 0x1f3c40c880b0f72 0x2f402c849b0f42 0x23c401586631086) (w 0x2dc630800300c6 0xbc334802a805f 0x52c0c440038006 0x2b7c7448bcc8057)) (q (w 0xe001881e805f 0x1b1436486d71a31 0x18c46a803a80b3 0xee02380030676) (w 0x2de0318f431371 0x16443882c10e45 0x2dc224844b0016 0x18c36c86631302)))) (q (q (q (w 0xec02380030676 0x2de552877880b3 0xec1fe82d71abd 0x18c36c865900b2) (w 0x261c02380030676 0x11c00180630676 0x19fc78c8b228007 0x1fe430288eb0c5e)) (q (w 0x1fdc3fa87c9108a 0x15bc0d0403b8ffa 0x2c8a02ccb7b0ada 0x18bc3d7867f1152) (w 0x2d0411c86050b52 0x18e2b58af3036e 0x20bc3de80cd0fa5 0x2ff2031c43100c6))) (q (q (w 0x18c3cc879717c6 0x18e01d81f3067e 0x3c0c0ff866f06fd 0x100a05ec0030a6a) (w 0x2f4171882b008e 0xc29a885f05be 0x19e416a8062817b 0x2f435c804705be)) (q (w 0xc29a854710be 0x6de71086948343 0xb543e88201052e 0x73e3dd88270cc2) (w 0x398a0f9c2d50859 0x1ec42d7834506ee 0x10c42b58af30472 0x1e645fe879683ff)))))) (q (q (q (q (q (w 0x1a6c301842703fe 0x18c33082010d2a 0x73c16a86b90a8e 0x217c0e581a103e6) (w 0x14d405e86b905be 0x18e24d80470006 0xb544d28201036d 0x684031882f0cc2)) (q (w 0xc29a885f0396 0x1f02031c0bd05be 0x20c441487a90172 0x11c16f80630ff6) (w 0xc29a82e310be 0xc1068f0280c7 0x34644478e8a817b 0x68600184eb020e))) (q (q (w 0x6de0d080630855 0xfdc68f828b127d 0xe400184eb1e06 0xe20e5c1a100c6) (w 0x6dc0e5837f1692 0x68403180030a6a 0x48417b41a19042 0x1a841a383a28243)) (q (w 0x10c437a8059177a 0x183c5ae41b7980a 0xf744d5867e8397 0x1e041388768839f) (w 0x7fe1518c3883e7 0x3a542b18e0b0ab9 0xc29a83f707e2 0x276426182910db2)))) (q (q (q (w 0xb84001853512e2 0x826170803905de 0x1a3406c81d10541 0x18bc4b889d90396) (w 0x19e435c803b0fa2 0x11c10482cd0c0a 0x1ad400182750a8e 0xd1c12884788077)) (q (w 0x8262188bbd0692 0x886305860d0de9 0x1af414e84e10de9 0x94660282210d7e) (w 0x207212fc0631ac1 0x68401d825f1cde 0x72c0db403b80c6 0x206a0dbc5a904c6))) (q (q (w 0x1ae46af403b8076 0x1b6432c82ef04bf 0x68401d80030a6a 0xbc678180028547) (w 0x2bca13fc27f0f75 0x94413f856b0412 0x18b43d0843104c6 0xbbc24d842d05e2)) (q (w 0xa8c67c80470d72 0x8260d0803b00c6 0x94601c82d70f91 0x196401d899704bd) (w 0x18c29a81a10db2 0x2e43cc425f8006 0x9444cb87af0fa2 0x18c104804719f2))))) (q (q (q (q (w 0x209205cc03b04be 0x1b6427080590cb2 0x20bc60688bb03a6 0x14d43e98f1b019a) (w 0x8e402387f70006 0x1ef417282d70f4a 0xec03180b90072 0x3c242b140638342)) (q (w 0xd400185351a3e 0x23a205cc3f107ee 0x1b6473780b90986 0x14d403181a10d72) (w 0xee40f803b0006 0x2532031cadd036d 0x2d405cc3bf0782 0x14c41f383dd1d02))) (q (q (w 0x1fc03e88531592 0x2f0412a817102de 0x10c41318239019e 0x1f643fe87c30b52) (w 0x1b3c6e987ab1056 0x138402c40b58a8e 0x98c60688bb03a6 0x3c4c68c40598472)) (q (w 0xe400184eb1e06 0x33641080bd817a 0x2f461c8c610169 0x14d433c8987111a) (w 0xec24d80470006 0x2f6066803a816b 0x209c3df80590f4d 0x1a5202cc7f90faa)))) (q (q (q (w 0x162066c619141a 0x261c446804711e2 0x30e405e80030a6a 0x310c630803b016a) (w 0x207c01d80030a6a 0x35dc4c08d5e8077 0xcec63683fd0a6a 0xe02380030076)) (q (w 0xea023c94f0f11 0xd9a001c00310ce 0x3cc12a400d801a 0x1660b085a28077) (w 0x1b1405ac4ff165d 0x111456240bd8d8e 0x68609389cc82df 0x42c17640838106))) (q (q (w 0x74e4008820836f 0x8261ad8007011d 0x9460ac8179034d 0x9fe005825f811e) (w 0x63401b80330411 0x227c68080288413 0xe1c09683cb0547 0xbc600a89f10712)) (q (w 0xcc11188d30351 0x96c0c6433f806e 0x201a1a4c33f0352 0x208a1abc801098a) (w 0x1d43f9880b1526 0x1b021adc4850916 0x2dfc40343679002 0xa4415d8367102a))))))))) (q (q (q (q (q (q (q (q (w 0xc242848b00ea 0xd6e04d824706b6 0x200c1b3cb7f1015 0xdfe20a838486ef) (w 0x88c0d443a386a2 0x236c04743ab82fe 0x1bc03083f1140a 0xe41a882f10712)) (q (w 0x542e383ab0216 0x8a41a443b786b6 0xd266c3832d0052 0xe404782231a45) (w 0x361c1a48387069a 0x54030806b04be 0x82212fc3b706b6 0x30dc0d4815902fa))) (q (q (w 0xbc41db80150446 0xbfc0d4417d86b6 0x9fc0028085031a 0xbc40be8039069a) (w 0xd6c00a825f13e2 0x912042c10b076e 0x114a0bec1590576 0x1fba104c43106ae)) (q (w 0x88e405820916fe 0xcf412fccd50fe5 0xbc6001812484ff 0x262c17fc13306ed) (w 0xd6c03a80150216 0xedc04285cf05e2 0x3b841e88da68693 0xd6c037884d08d2)))) (q (q (q (w 0x1d417f89f086af 0x2142e782f106b6 0x1d411142ff876e 0xedc04285cf05e2) (w 0x21617f805706ae 0xcb456c834d13fd 0x9146c3815d0052 0xe0a111c2bb02fa)) (q (w 0xd6c1ab807504fe 0x106c546427f802a 0xf761918db0876f 0x88c04283b704fe) (w 0xd5c17f805700d6 0xd6c00a8349010e 0x88e1ba8028810b 0x9fe035812d13e1))) (q (q (w 0x1b3217fc3d50a0d 0x173420a8f69079a 0xd2619683870706 0xd5e014815d1a89) (w 0x2c15d89090692 0x294030827f02fa 0x335a1adc015010a 0xcf448482d5149a)) (q (w 0x280c093834d0072 0x184037817d0016 0xdd60428015014a 0x321c092815d1b51) (w 0xb3c1ba800306f6 0xd6c1a7834d0072 0x2c50181271212 0x184037827f02fa))))) (q (q (q (q (w 0x49600a8085014a 0xd6e2a080030a85 0x5747274375869a 0x4941ba83490052) (w 0x242415d817d0016 0x54052806104fe 0x4960428a03024e 0xd260ac8cf50071)) (q (w 0x49c00a890906b5 0x1ff21bac0851406 0xede10485511002 0xfe41f783dd0705) (w 0x294037805706ea 0x2e221bac085002a 0xedc10487ef08e6 0x24241bbc3771016))) (q (q (w 0x54052806f00ae 0x4940428a030222 0x5741148c368707 0xe2420a8029076f) (w 0x9fc00a85c706a2 0x2814683802887bb 0x2c0ae8875069a 0x9fc0d48c37028a)) (q (w 0x1bc1bd82f100c2 0x21400a8909014a 0x10bc22a440387ba 0xc8c1e884b90fe6) (w 0xa420a83990716 0xdec17884030452 0x15c13f89090706 0x5404280a500de)))) (q (q (q (w 0x2f721c1c3dd06ea 0xdec17884b9188e 0x44402b837687a3 0xd3c18c831707a2) (w 0xe0c09383490016 0x9fc037812506ea 0x5405280611212 0xa21a4c0851406)) (q (w 0xe1c62883cb0356 0xeac01c437597ba 0x49c00a85c7070f 0xf2e1c180851406) (w 0xddc1bd82f106e9 0x4941c183490796 0x280c02b806f0222 0x54052890904fe))) (q (q (w 0xcb40054125810a 0x54211838504ff 0x6ae00a81ab0052 0x214035812d1399) (w 0x636168818c8693 0x12142458a290fe5 0x23644114375824a 0x21417e89cc86ef)) (q (w 0xdfa1c1c37500ae 0xd361968039069a 0xdd402b8383048d 0xf341e786cc86eb) (w 0x6341a6437f8576 0x6a40308f33067e 0x5740148159002a 0xdd44828349186e)))))) (q (q (q (q (q (w 0xe1418c86a8831b 0x2c1bf832d12b2 0xa4482806102fa 0xd2400a818d0452) (w 0x67c181417d86ea 0xaec12282bb031b 0x3d0440c419f813a 0x5f40cf89048453)) (q (w 0xeda0bec12506ea 0xe120cfc17d0b8e 0x184005834f065a 0x171c62c837f120a) (w 0x67c014817d002a 0x1a0c513432d8692 0x1c1c1078c7b1ada 0x542e38c59186e))) (q (q (w 0xcb4245819f02fa 0xc0a19fc125090a 0x18b419f82430332 0x65c2bb8a1b0b42) (w 0xf3c20084850916 0x540be85c7070a 0x15c1a4819f0052 0xd340d08125013a)) (q (w 0x31641d580850016 0xa40be80150b8e 0x9fc5df8349033e 0x5f400a85c718b2) (w 0x2761a4819f0052 0x91a0ccc301048d 0x31020d0c09d00c2 0x494245866d0cca)))) (q (q (q (w 0x27403080830072 0x540be85c70756 0x90c2fe84f68487 0x68414882a5151e) (w 0x65c1e981990352 0xe44e683510746 0x122c04e80610106 0x5f400a85c70756)) (q (w 0xd240cf8029010a 0x20e0928485065a 0xe8c32d83d30d2d 0xd3c799409d8846) (w 0x49c04f80610356 0x342c61b809d0072 0x67c0148083045e 0x5f42e383ab18b2))) (q (q (w 0x20e00a80850692 0x1f12042c6311a7d 0x15cc352409d9ab6 0x1b1415989ac824b) (w 0x131440541278d8e 0x65e3f9880302fb 0x666364861d1359 0x4e20cfc07b16fd)) (q (w 0x27a07ec0e501fa 0x48e043812300d6 0x6863ec84cf0f91 0x1fca0d5c43112c5) (w 0x270412c4243899e 0x2f6c3d5427f9342 0xc0d542b38f32 0x10c43f843019bf6))))) (q (q (q (q (w 0x27dc070820a865b 0x2f2415886c7119a 0xcfe72687da8417 0xd262bb84450d51) (w 0x1eaa1a6c9d31865 0x5ec53443759c7e 0x1a9c224844b0016 0x1d74024859886ff)) (q (w 0x1dbc7a687b68093 0xe21c1c7cd0f3e 0x2eac3e943ab9946 0xc6e14a831a876f) (w 0x283a1e5c19f0ee1 0x8c28443d19446 0x1006001880287bb 0xf8c1cb44039046))) (q (q (w 0xfc6688b15080f 0x177c66840018002 0x174020803f0d4a 0x10cc22883bf0c26) (w 0x1b9c010870f0eae 0x11440ee80d5077e 0x102e2198b710d7a 0x10561c886430bc9)) (q (w 0x15742b280e70269 0x22944de82fe826b 0x136441f442b91be 0x18ec53d442d8ffe) (w 0x1a9221bc58d0b16 0x10da222c6e30ade 0x1a9221bc07d110e 0x322221dc43b0ae2)))) (q (q (q (w 0x119a22ec023037a 0x108451044af89f6 0x1b409780a08963 0x28628786d480db) (w 0x66226dc52512d9 0x17042cf419990de 0x8bc2e6862489eb 0x25d4293843689ef)) (q (w 0x16a421c875b068a 0x6640934437914e 0x16243508252824f 0x6660b482670b62) (w 0x1142129c47d1659 0x182c35e42bf857e 0xb04363450789c2 0x146608e85548a13))) (q (q (w 0x2e9418181eb0465 0x175228ec2d705aa 0x237c663851d0912 0x147645282bb0d62) (w 0xf545d181e51d8d 0x14c615886c70d92 0xa44f2804b1935 0xf540028ed914fe)) (q (w 0x14d615886c70d92 0x14c400184f101d9 0x13c615886c90a6a 0x209c406893d0fc5) (w 0xdc17545318ee6 0x14f61e984648a6b 0x11664d784591959 0x17f427f857b0751))))))) (q (q (q (q (q (q (w 0x194c5a486c50bf6 0x185436381e309d6 0x29fa0f1cc11135a 0x3022280c6c90a02) (w 0x1474357453f8866 0xe429c8c428a3b 0x150e16b82d50a83 0x11522a4ca8f0c01)) (q (w 0xc1636f8435060a 0x10d63ed80030f95 0x12ba2a5cc9d1dc1 0x622257c06f0902) (w 0x11bc499454d828a 0xf4c63d446f8daa 0xc5618a8009004e 0x28e22b7c5751639))) (q (q (w 0x332c44c458586a2 0x261c16683f51c6e 0x201a2c4c5750cb6 0x109c24b458d8a4a) (w 0x15ba2c7c5630ac2 0x1a4a2ccc1810b82 0x17e22cfc617084a 0x15d430b86970786)) (q (w 0x126423643c38ca2 0x16a60ac816e8b43 0x237a2d8c6bd193d 0x291c1ab45b387aa) (w 0x17465c0880286af 0x1a40ac83490015 0x692034c247048a 0x1a21a4c5c1045e)))) (q (q (q (w 0xf5446f86031f1a 0x389c313406986ae 0x7bc2d980288bbb 0x16ce482824500ca) (w 0x91c0348ce711bd 0x16ce15d85b30576 0x177e15d8ba70489 0x233445980e70d95)) (q (w 0x3412073c2bb045e 0x39c2ef861b0c3a 0x81475d40e78b66 0x6742d245b398e6) (w 0x5ec0a8419d8b36 0x18b43318d3e82a3 0x16c426788028bbf 0x301c3d945b19042))) (q (q (w 0x208c2d887f90fde 0x1cac16582d71042 0x5fc0bd800b0072 0x15d430185df0b4a) (w 0x1a404180e7126a 0x912073c24700c2 0x15d40738665033a 0x39c18c887681cf)) (q (w 0x39c65c800a81cf 0x30c2030c24700c2 0x39e2ba86630a92 0x1a120cec1ef02bd) (w 0x13f423343199ade 0xcbc1c044fd80e2 0x15b45384381869e 0x16c60e2828e8a93))))) (q (q (q (q (w 0x146209bcee5026d 0x2d3c3f84519881a 0x1b1a2efc7dd0fde 0x113469245ed937a) (w 0x17d654c80c88be3 0x184e147810705d5 0x158c22084ff0bb9 0x19a41f889bd1672)) (q (w 0x123416986d91de6 0x2d428043f1817a 0xdc17440b5978e 0x3e046a644ff806a) (w 0x14065dc84f11c1e 0x17ec30083c90751 0x17ec1fb85fe8bbb 0x350230ec6a70c37))) (q (q (w 0xd429a46438ca6 0x242bc8a688a6b 0x19861fc89be8c8b 0x19a61aa8cdd11ad) (w 0x8ca29dc53b0071 0x14ea119c3030402 0x194005453b8a72 0x4fe09f815480cb)) (q (w 0x19ae3628a6b0d8d 0x233434880e3048d 0x43c1ad40e38576 0x30606087c68cdf) (w 0x2cf2338c06b153d 0x14ec1f846738a22 0x17b616185ec8cf7 0xbfe36482ff0d8d)))) (q (q (q (w 0x1a0e099848b0acd 0x1b62044c0890015 0x10e44014691821e 0x246c19d46b59efa) (w 0x2062365c6af0b7a 0x124a366c7b91c22 0x1ac435785c91eca 0x1b5c4518ebc8daf)) (q (w 0x3bca36bc44f1046 0x19ac1e686990cbe 0x172c17186c30462 0x32dc45186cb0d5e) (w 0x16f42e586cd0c42 0x82c36b844f0d5e 0x82a335c6af0b96 0x3db2105c6af0b96))) (q (q (w 0x113c35785c90a76 0x15436b82e30cd6 0x82c36686d705c6 0x15635785bd0b96) (w 0x1abc02a80e31149 0x15447387f280ab 0x28ec1fc894280ab 0x261c087835b1ace)) (q (w 0x1642071c5750cc6 0x15d41028aad13be 0xe461c88caa8417 0xff2335c6111685) (w 0x1b22365c9911dfe 0x1541e4862703e2 0x146c7be43c98d8a 0x10bc280880b1046)))))) (q (q (q (q (q (w 0x1b2c19d80031a4a 0x14dc5fd8f7c8a03 0x14046bb850f0a66 0x3b46928e1b085e) (w 0x1b2c19d83c90006 0x2c224875e8793 0x1b2c19d83c90893 0x944de8eb28793)) (q (w 0xf2442584488a03 0x1b2c19d850100e6 0x383a039c8df00aa 0x1b240f88f511b7e) (w 0x3b445b844b0d8a 0x1b2c19d800300e6 0x2db43c4407380aa 0x244c3e7880b0c62))) (q (q (w 0xcea076c81d0fc2 0x3b21e4c6cb1506 0xc03983c900aa 0x1b2c19d88b711be) (w 0x34c2039c0731146 0x3d0c03940ed8006 0xc0c0808ba480e7 0x22dc19d43c983d6)) (q (w 0x112e44d85a28893 0x1aca280c9831459 0x2bfa313c44908fe 0x189e45b86270006) (w 0x32cc40586411ead 0x189c2e780670006 0x22dc22480730c46 0x190608d85528c4f)))) (q (q (q (w 0x1b2e4068a91102d 0x1752366c06f167d 0x43c37d46278c4e 0x132420582088daf) (w 0x1fe440288391022 0x1b9616182468413 0x2b545058bb30bf1 0xde600d83788ddf)) (q (w 0x295237dc0031009 0xdcc26385510532 0x131e21c89b50d82 0x1c0e06880d90aa1) (w 0xf9c387c9e30e01 0x1fc34f86a1166e 0x99c0cc8c9518de 0x32fc64789ae8e33))) (q (q (w 0x1c9e1008cde8e47 0x53612e814d16ed 0xf6c38e873d0695 0x15442a78acd023e) (w 0x1b1a08fcac9129a 0x39a395c8df07aa 0x34e2073c5750e4a 0x1bee2a385110df6)) (q (w 0x1cce01c86651205 0x1cd6099848b0abd 0x164239ec4311181 0x3dba39fc0390382) (w 0x199c39947459a7a 0x10b621688168e67 0x1fc2393c7270605 0x1ecc3b687c91546))))) (q (q (q (q (w 0xb7c2a047578ffa 0x9943cc475f85c2 0x1d8650a87690f02 0x150617182e50a81) (w 0x1d963e584330f91 0x16c23b5c05716dd 0x205206dc0e501b6 0x3d7a072c8070a22)) (q (w 0x9ac5a24775898a 0x23e002808e8f03 0x312045c0050115 0x1c0624005800a) (w 0x146028800a800f 0x2a025c04b0015 0x17c005404d809a 0x17e331895c8017))) (q (q (w 0x1052062c4430a95 0x8e444044158ad6 0x189e31382f08a97 0x11ea073c66301cd) (w 0x1a8459b47838a36 0x1e4657e835a8f1f 0x17ac31a86331609 0x15e46c347a38bd2)) (q (w 0x102c5b747a98aee 0x1f065b286d28817 0x141e60285071246 0x1f2e2708ea31299) (w 0x138c02dc05b08a5 0x2cc01683968fa7 0x10cc250849f0002 0xfa40fc86fc805b)))) (q (q (q (w 0x7e629d84aa8167 0xfa6350858304ad 0x1aca255c57f0675 0x32f45e34487890e) (w 0x1a844b0457f8a0a 0x22a2c1c5ad10fe 0x6142d6c25d0216 0x1f8e54183788faf)) (q (w 0x7e23f2c2d301c5 0x14ac36a41f985aa 0x1f9e2e08bd88a57 0x14ea3f4c22b18c5) (w 0x107434947fb9b4a 0xfbc4c048018b7e 0x1dc21f7c6590d26 0x122409c78904ca))) (q (q (w 0x56c09b8b7715fa 0xadc1168d450606 0x97209bc92d004e 0x20960af8c130116) (w 0x117c2308d5507ad 0x35145fb82fb0832 0x4dc41282450492 0xb4401c892d0d62)) (q (w 0x35b43018137859e 0x1dc43c48271103e 0x9ac3e788130f42 0x1d6a135c7890ee2) (w 0xcec0d588a3149e 0x273c40c87e114c6 0x1f3c136881f125a 0x10661358d6d0f12)))))))) (q (q (q (q (q (q (w 0x1d72409ca4f1d49 0x5343544825925e 0x53404d8e0e829b 0x298c1bd8825089a) (w 0x26e49686b11146 0x228c496833b1025 0x35b44e7809b06f2 0x122c594409b84d6)) (q (w 0x10641698d4a829b 0x26c40f82670f42 0x2ad44fe437b8f12 0xc0c75e822d083e) (w 0xbec7354825966a 0x4cc69542fb913e 0x1b54401850f104a 0x200416988231702))) (q (q (w 0xb4444d8ad905f6 0x26c40f82670f42 0x10641bd826b0f12 0x2c0204dc6031ada) (w 0x2c44135c029156a 0xe6413542fb9d3e 0x107c1ff85331622 0xdee264880a84d7)) (q (w 0x206c1ccc60d0dfd 0x102e267840a87ff 0x49220cc1590691 0x89c34a41258476) (w 0x284a412c89b0072 0x1bac4124829925a 0x4fc0ca46eb9136 0x206c306800f1486)))) (q (q (q (w 0x1e242dd86b90136 0x1dc40358b46827f 0x1f8400d812b027e 0x8843898a13084e) (w 0x8b4014881b018e 0x10945ec8695041e 0x284c3758829103e 0x2d9449b40c78c06)) (q (w 0x45440180031046 0x206c2a785530992 0x233c5c48402822b 0x1d3408a841107b6) (w 0x19e44da80211246 0x206c305860d1426 0x12342478812822b 0x4fe531833b0d62))) (q (q (w 0x1f84169853f1045 0x200c40c8a131726 0x249c3d087f30676 0x284c5c987e1068a) (w 0x6ac09f87711032 0x4fe4148afd0676 0x89402983710d2d 0x42c01c889b0402)) (q (w 0x60465185bf19a6 0xdc63018a1300a7 0x168c0c388010071 0x284c2df86031136) (w 0xf6e7758822830f 0x2e0c26181051005 0x1fcc48f8323129a 0x16fc1ed82531732))))) (q (q (q (q (w 0x196441180751426 0x22400b8a1b0c5a 0x16fc4a08187010e 0x2c1a082c3711426) (w 0x157c07f81b91b0e 0x1fcc401847d09ce 0x109c2df84310872 0x143c4118d2b1426)) (q (w 0x10e4401847b0006 0x207a07fc07508f2 0xd3c07f4187925a 0x3fe082833d06a2) (w 0x41631686591a7d 0x180c34983719426 0xf6e50984270b7e 0xc4118d2b0229))) (q (q (w 0xf6c4058b891006 0x45619e87e10ee2 0x2e24401800306ed 0x252c2af43db9016) (w 0x234c36b812905b6 0x16fc12e8ad90b2e 0xf6c245842701fe 0x1f8408a8a13067a)) (q (w 0x45644d899a81ff 0x2e04401887517cd 0x43c17281071046 0xf6e50985bf1282) (w 0x1046179821107fd 0x1f3c36a852d181a 0x11ee6d583c10d76 0xf6c44d81470071)))) (q (q (q (w 0x284c3f085bf01fe 0x16fc0828a1a81ff 0x1f8407f8a13069e 0xa3c6b285d081ff) (w 0x41611881e903be 0x3fc0a3c65b1001 0x3fe50986030fc2 0x1dc42bb8e8519a5)) (q (w 0x26c13784ad171a 0x77e509865b0d72 0x13c5c180931005 0x168c1fc8cd300ea) (w 0x1a9c509865b0302 0x11ea027c5770af2 0x13c3c48093820a 0x77c01b85790aee))) (q (q (w 0x200a027c7cf103e 0xd4c049410593ba 0xfec2cd8789030a 0x208c4d9804f171a) (w 0x77c509865b006e 0x168a027c7cf103e 0x1042049c5c10302 0x36ac60686bb0782)) (q (w 0x1aec17a41df8f9e 0x149c23b8dab01e6 0x1ae43c4809b03be 0x1b620efc7cf0872) (w 0xf640ef809307f2 0xb9417182dd0072 0x284c001880305a6 0x24b402741df86e2)))))) (q (q (q (q (q (w 0x24c2bb89b106aa 0x284c30185c1171a 0x77c1b880ff06ba 0x135446083fe809f) (w 0x1dc20f4c3c10872 0xd943f9800f1cfa 0x16ec1a1873d119e 0x39f4485877086cb)) (q (w 0x301406980d70fe6 0x7a4401836507fe 0x7a64d98ebd0782 0x4121edc60b1035) (w 0xffa082c34306ca 0x26cc1ed81e91d52 0x1bca0f4cebd020a 0x85c0fd8195001e))) (q (q (w 0x84417b8c0d0da6 0x3af42a389b303d2 0x26c414881f0b76 0xf6c3e7804f0f12) (w 0x1ae40ef882301fe 0x24c2bb89b0809f 0x7a62e08b8d045e 0x15c36080d30131)) (q (w 0x3c12282490522 0xfcc03382fa8423 0xe4375826b083e 0x143c292880305a2) (w 0x208c0fa8ebd0daa 0x284c1b8804f03be 0x3a6c3f942178c06 0x5042b184810986)))) (q (q (q (w 0x3af474880a10266 0x13c50981df1046 0x54c10f8a4286cb 0x741b287710422) (w 0xf6c33c810507fe 0x26c75e821705de 0x1e2435c81df1046 0xd741b8804f03d2)) (q (w 0x26cc3018a1301fe 0x77c4118829103e 0xffc57287b8803b 0x230c36a83db0a42) (w 0xa6c586864e809f 0x1ee411c8b6307fe 0xb2416a88231186 0x16041ed867903ea))) (q (q (w 0x170404d801d0f42 0xe6207fc6b91426 0x2c344618b4d0536 0x8e436782ed01e2) (w 0x299414d8282820b 0x26840b281630732 0x58e306823914e6 0x3ec35d85e10945)) (q (w 0x2bc12a8283050e 0x200c01c83d902c6 0x414411800305ae 0x1e843dc823907b6) (w 0x26c07f801d1036 0x284c2e087890d72 0x9ac1f982fa81f7 0x180c0338d2b083e))))) (w 0xe444d86d50a1e 0x3ec16688230596 0x1b5458d8a1301fe 0x19e07d82cd1046)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6693504686254801415542853827993619),(1,2089179),(2,981874339568910491),(3,981891931754954907),(5,873787398689071253),(6,617050328923709508),(8,213307940339721),(14,1053969318679650413),(16,224855228514332),(21,819750801170038951),(22,30146615845181663144001649294737274715635636731925),(23,1747465382480486459),(24,222656339492894),(29,252231819058225183),(35,6198614976004690346049),(36,954855490852159639),(37,106663500800149),(38,116011497177237),(39,70729023208277106141962286),(40,116011497177239),(41,8892393620047146705065),(42,16980582641),(44,1071984270166769703),(45,414377900465430553),(47,1148547663124029642),(48,594282856382804851003082743961),(49,37783396483986387867541559),(50,106663500816533),(51,8634125692215793524845),(52,1067480119575584937),(54,68010047306115776165101704),(57,139104932937947),(64,10256813081834014621720),(65,110513871986841),(66,17047617770),(68,873798943896756375),(69,89620802109591),(71,100066498166935),(73,8892402627246200119465),(75,4464440851152175808532),(77,1135035760232996921),(78,9371810782835945480300),(80,1826943),(89,1751961284318208030),(90,16980467937),(91,9297978751853001187387),(92,7315562573),(94,16980476129),(96,7379562404181669642273),(97,12684599404),(98,986405429872787609),(99,4827792911733704065703472618512493),(100,1270046982970499095),(102,8892402629447505428653),(103,46733606715421),(109,1058448727709327517),(110,116558635663509),(113,9408897950512930357434),(114,1135030266030424159),(115,9408897950511454011578),(118,1835227),(122,4686035994707789045816),(124,698225990808482368784529850389),(126,1008911882332151963),(129,1008928924963709084),(138,8892375605648972890270),(143,16949624572749767407328077944182767640),(144,713082479246378746993755521048),(145,824246153520554120),(146,58829375463459),(147,139103993340091),(154,68010268680583499725652120),(155,75264524664609821343154328),(157,126457259958377),(159,9187532514728172560493),(160,8302034751047790502041),(163,1085497268072210633),(166,8892344074403931488409),(167,71939794188730202393526444),(168,8523413669039429681315),(171,309508586679025420711510655004),(181,127008828096660),(182,508963939410108451),(183,14295916706),(185,105564391546937),(190,123151544180821),(193,1044962122311393487),(195,16175128696),(198,8597052036442169319584),(201,4464440851153048338457),(203,123159933780061),(204,544996034964021289),(206,130303403532450),(207,53332421304345),(208,9298113881829974696000),(213,14631469139),(214,71939757254667319009304626),(218,441402796966109239),(219,1144016572148727959),(220,8892375605648972603550),(223,68311909709049317496742046),(224,1058459173606678686),(228,8892402629447102455981),(229,68727060734029),(231,4169459615997977313359),(233,1135030266031145053),(234,112162736734356),(236,508967238012370989),(240,918837139931873428),(241,1148557009375551713),(244,596759038729724007206220128425),(249,7084306412612870471737),(251,132506990543023),(252,140203236532417),(255,1148544912062865577),(259,1062978719843958959),(260,76171182081803196117680152),(261,71939757277229856427794607),(265,4685981958660092715049),(272,1783494179231195164),(273,7527140869721453461640),(274,8892375579258613211272),(276,17047617766),(281,8855306453474304393376),(282,131954281685164),(283,1071985917353828522),(289,116556621914203),(296,1044935730206630024),(297,72846340934458636645220488),(303,14227652630),(319,837753097333170214),(322,18777576770468942445913939318180921372),(336,2804193363119000879132),(337,918840438198337684),(339,140203236507835),(340,117110606168221),(341,279808000517944802415974006812),(345,9298023806544864845878),(350,16980336833),(351,3579091739247865643085),(376,136355080093915),(380,490928097269751840),(383,9335061427474560155804),(384,14228111443),(386,14499523686938978713618),(390,12027736557651680100423),(392,119860593516741),(394,8670893063630996660410),(396,7084306391171655860304),(397,1769956439361036347),(398,130306960367764),(399,7971266772260842652904284846538780),(403,105561236906039),(406,123159530176595),(412,7971266774376536673749075377979422),(413,136904634491092),(415,9371810782835945480253),(420,8892371081156141301924),(422,51681409032217),(427,117111680147625),(429,123160269275294),(432,837765199813763220),(433,2271887396154256138207128837144584),(435,15033131030),(437,136355549610089),(438,139654083764327),(440,1076488969305170029),(441,53331817324575),(442,9298167936026592124982),(443,2080865),(444,9187437925391364587673),(445,123153691680859),(446,126458870620267),(447,8560329702125839384745),(448,70126220906305177406480579),(449,8265006138417130700896),(451,70126220861258183398899848),(456,32342123319908009335046172),(458,27203708975719462916685852),(465,70126220865768382243831944),(469,8892371085554523357342),(475,8634085138375918829601),(476,8302034753247149301913),(481,8892389116999288594608),(484,71637119948913433619308696),(485,83569394016311),(488,129207784612002),(493,128651249950797),(494,9298167940976811278509),(495,105565331071033),(498,5503574038),(499,7449755727),(500,3800475174583698645014),(503,9408924974860010840271),(504,631425893781194101821737214135),(510,136903896236219),(511,579393721339162456438645964828),(512,2089050),(513,1032282),(515,12175328522440708546626),(517,563011532180070424),(521,12550774953),(522,486447590541058127),(524,8892371081156141301923),(533,76473413581746148623417537),(534,9372081019710080008285),(538,105561572720704),(539,36574175471423985191239735),(541,7181197362),(542,563016478237106201),(543,218259165700130),(544,15906611389),(546,14647178710371409477650),(547,1121526064285917337),(548,136903896236201),(549,8892375605648435757214),(550,119860996235427),(556,1139532216055521443),(558,9335124487216131694765),(567,572002786368487479),(568,373837805493084198),(570,136350717059177),(579,136904768659609),(596,136355549347945),(597,136904634491033),(598,1044962121035882659),(599,1139534415078768793),(600,68010047306142167665787016),(611,20771155060631400763291955728577126424),(621,69826572509275),(626,29017651170518961221894172),(632,16980582587),(634,8892389116447317893286),(635,8892402623947866644649),(638,1013428677710069917),(639,139651869835450),(640,127008828465340),(642,139103993241788),(643,38388006940714797420085278),(644,16980476077),(650,4685909893919564898329),(652,4169401060404647960601),(654,77078356174462170967842984),(655,314474552489445781036144640044),(660,69826572410959),(661,8523571231),(664,594280740356652521646208041025),(666,139651869835446),(669,140202833862830),(670,8744747601617900683469),(672,140203504967863),(673,140203504967873),(676,56630956286002),(677,32439351566361),(678,819750800968704165),(683,8855274924974350467110),(684,106663903510679),(685,1085496715363328169),(695,1085496718383702182),(703,16980467925),(705,4169459613245976797225),(706,8892402627248079364297),(708,9408924974310187720897),(710,1135026961388634207),(711,614091105568215151004823584920),(712,8671010170415783207082),(713,7822284278447064465472),(716,1085496718316200105),(719,8892402629447505420493),(720,614085967448973804700899147924),(724,117112149713061),(726,100616455348376),(728,1058449279075770522),(729,927847637654528162),(744,1785983),(750,71939757254718455763452074),(751,67707889633708450897428564),(753,90069069184355891866329122),(758,139104328958109),(760,127008224477347),(762,22971730593167032052834327),(777,76773873942032803559751850),(781,1062978719843999914),(782,1062978718837366954),(784,16980517037),(785,138554573168874),(786,8892402627797768020144),(787,8855491125801930940616),(792,139654084771951),(800,436900846270685213),(801,16175194347),(802,1044962120566096035),(807,4685977456161453359134),(811,126457260343401),(814,1085495069048692899),(816,122608902586519),(819,8671014676765800259753),(820,8892375588606072864944),(821,38388006967746843094941741),(823,15034212558),(824,995414275442024584),(825,463924094040711241),(826,83569393803297),(827,68010268698602297288630432),(829,631425893781194101821401391278),(833,8302025739450019487897),(836,557139516568416716589156761752),(837,72846599242925462586622112),(838,495455339820146730),(839,129206911778965),(840,17114710175),(854,127008828465320),(858,119858982486110),(859,8892389100502520152220),(865,1139543212782493849),(869,9371999958216127406176),(870,67707815851231360526262408),(875,1044962122311393486),(877,213859441066002),(878,1013430876397371487),(879,216058464321554),(880,216059135492124),(881,218257487577106),(882,16979828884),(883,220457182003228),(884,224855362748446),(885,72846488539946320928448670),(887,623994324130717185556929380549),(888,6174711828),(890,217708402933788),(891,220457316237342),(892,4132561623149539852316),(893,131948912320607),(894,213860246470686),(895,2878034374362090684444),(896,217708537167902),(897,53332622680093),(898,3219749),(899,12953542820),(901,3252501),(902,153387106943006),(903,119687751670344212768243742),(904,188188649182078800251909742610),(905,3252517),(906,23576045938027306682605586),(907,3186971),(908,4464575976736203137065),(913,139103053717652),(914,1071985919098699949),(915,8855306453474035933344),(917,139101979812028),(919,74961665948361060815274180),(921,71032952232065437472727198),(922,68010268698597898839400601),(923,508942496047751209),(926,8523522127),(927,71032915316048296867553438),(929,3187019),(930,9372081028506978320487),(935,1270064574820999191),(936,136904701649097),(937,15772377283),(938,8892393620597372362925),(939,623989487468014358429029793848),(940,136904701550793),(941,56631157735497),(942,11275616404),(943,140203504967867),(944,864791195288797241),(946,981901279884894272),(949,81922005622869),(954,3579091738698109689887),(958,819747501359702073),(960,34155991619637124090069017),(961,69825498497046),(966,1044962122311262411),(967,14647178719716587266089),(968,1121518917057626270),(977,279807093823562058353214734354),(980,127008827957397),(992,213863535304734),(997,8389304397),(1001,562996688168656921),(1003,127005875265688),(1009,9187518997331482837145),(1010,9408897950512930308279),(1011,8892402629997193863337),(1012,8892393607402762903721),(1021,77077913394049359975940289),(1042,72846488539946319653380254),(1057,136355549855849),(1059,864791195288543289),(1061,11342733460),(1062,117112149713044),(1064,215509513912350),(1065,3800349060048760324114),(1066,31132717844420014532444178),(1069,139104127639708),(1070,2804202360970796040210),(1074,140203773485214),(1077,8781708649255677542556),(1078,139101912670395),(1081,128654538793125),(1082,14698569890),(1083,15772475602),(1084,127008828465301),(1086,23576857711881583510011934),(1087,463901551636135977),(1090,103360267722834),(1092,140203907596495),(1094,17114448059),(1095,16980222155),(1097,113262248517790),(1098,127007888916629),(1100,1085496718316355754),(1101,132507192058014),(1102,1071985917487964323),(1103,13691789501),(1105,16711950489),(1106,16980476097),(1107,6912958543),(1108,468430992672702543),(1109,68725987041340),(1110,3837283095438514528281),(1113,1085473625686220960),(1114,8523620443),(1115,16711999657),(1116,100063678767145),(1117,68725651284027),(1118,9408924974859540881584),(1119,8523751503),(1120,8523497551),(1121,1040463),(1122,1144036913784996014),(1123,8117540287063797637321),(1124,136905372639433),(1125,8523751527),(1126,139104396091548),(1128,69825498570784),(1129,13825794206),(1132,1040481),(1133,8781695141208057634985),(1134,8523669583),(1135,16980345025),(1136,67103463608383189422661794),(1137,53332488708122),(1138,508960090515644448),(1139,16980517077),(1140,1135039063197196380),(1144,140203907703006),(1145,12281241623),(1146,1071984267951423590),(1147,1071984270166999079),(1148,53332488708128),(1149,69823804902848700724215863),(1151,9408924972110828871846),(1154,16980123796),(1155,8892344075503443116185),(1157,2693476858882863341588),(1158,139103993290945),(1159,139104395944129),(1160,8892375605649106927791),(1161,131954818482281),(1163,1067481769648562348),(1164,8560329682332281020552),(1166,999920078253891738),(1168,32342123319906909152313362),(1169,213310356422684),(1170,4169459615997977436233),(1171,45084674809881),(1172,30830043577578349324943378),(1173,53881573171255),(1174,16712081639),(1176,4169450606599229481008),(1177,32439351566358),(1178,130306356609221),(1179,8523726945),(1180,1053968770064703592),(1183,139103322202300),(1185,1071983718196240547),(1186,16040058974),(1188,8191345281055143182492),(1190,6174711876),(1191,4169459615997977174057),(1192,51682549882905),(1193,436900847075991577),(1194,279805884750127966435708051464),(1195,12684599388),(1199,508960090515800137),(1204,508965588745117766),(1205,1013427024885391496),(1206,69826572509278),(1207,51683153862681),(1208,68727060914268),(1209,1085497266528452719),(1210,56630352355350),(1211,3800380596242744795186),(1212,56631157809225),(1213,1958015),(1214,8781695141208057520291),(1215,1139514621788799134),(1216,140203907670238),(1218,1062978719441445059),(1219,140203505017054),(1220,4169450606598088564777),(1222,139653010849862),(1223,128656686538949),(1227,140201558548654),(1228,9408924972659376513193),(1231,16712081577),(1232,32439351566374),(1234,8633941019887496151101),(1236,1144036913785028782),(1238,139103322218668),(1239,139103053717676),(1241,1040415),(1242,68725987065885),(1245,128657827389637),(1249,139651869786294),(1250,69826169856094),(1251,495453140528062499),(1252,1008928922883293336),(1253,68726725288027),(1255,136905372541081),(1256,136902687924377),(1258,1085498367650930864),(1261,6308978758),(1263,113263322398919),(1264,8523620383),(1265,499930348655099951),(1267,8781713157805590569165),(1268,132507057873052),(1269,132507192090782),(1270,1013423178809458849),(1274,72846340934452039373889689),(1275,14832402589),(1276,1085497268139319472),(1277,1085495068512084144),(1278,614086269754247216448298090689),(1280,71335294313361752313847966),(1283,76171182144862937689981130),(1284,1787965339641208866),(1288,123159933067357),(1289,131957099831405),(1291,14094401699),(1293,1071984270166769859),(1295,65289853509024612403929224),(1297,15772328131),(1298,15772303523),(1305,126458804101314),(1306,122607761555607),(1307,8338932739496235008195),(1311,8892402629444485013660),(1312,100066833408057),(1313,4464440855001540362265),(1314,51681744576537),(1315,14295769245),(1318,139653010899039),(1319,15034171487),(1320,1008926177526276180),(1321,2292152473993411371787285275279383),(1322,22971951954095916701679640),(1323,139103993241793),(1325,2804229396314603143186),(1326,14630527071),(1327,16711753881),(1329,16711852185),(1330,27505866598602031528951835),(1331,76775644991607210157211760),(1334,2679109),(1335,544997681681367081),(1337,58829979541554),(1338,109962438058089),(1340,1085496718383702214),(1342,6308929558),(1345,136904701452441),(1346,131957099847791),(1347,69825498677327),(1348,45084607799346),(1349,31435871780643095672332324),(1351,102266125508775),(1355,3136239257294674796552),(1357,6308405267),(1358,23576414872910430543773720),(1360,279803768207655981692475416604),(1363,986394981894971547),(1364,463903200970727465),(1368,53332622811168),(1369,990912328639266975),(1370,123709890977964),(1371,3579091738697908314141),(1373,131407411994782),(1374,8671010170415514697886),(1377,544992183452057641),(1379,594281344819634415148780257416),(1380,6308929606),(1381,4612194985665399988265),(1382,6308798531),(1383,50583642480708),(1386,13624737989),(1387,8117540287063797620936),(1388,13826007223),(1389,508960088569225241),(1390,68727060570157),(1391,68727060521005),(1392,4612194982365254492201),(1393,68725651234845),(1394,68725986779165),(1395,68727060832333),(1396,1747465382480584763),(1397,495453140528382022),(1399,33852911673072115048087580),(1400,29017208394613598349262876),(1401,58830784970802),(1402,8523751531),(1403,139103322153148),(1404,468421095658692678),(1405,8523751471),(1406,16711950549),(1408,8302034753246813757597),(1409,13624737991),(1413,508942496047759407),(1415,98531217803721369717325846),(1416,8892402629995650359469),(1417,1085491219281576092),(1418,423388948615307290),(1419,1040445327000658083),(1420,8892344074404938490016),(1421,14630772831),(1424,126451421405291),(1426,4611978783192714027033),(1428,8892344074404938457248),(1431,16980213949),(1432,463915846495297561),(1433,138554371817629),(1434,14295728281),(1436,105563922071704),(1437,990912328840634522),(1438,56631157760073),(1446,571987942693027887),(1447,508960090381574217),(1448,69826572460111),(1449,5704753181),(1450,5704917069),(1452,50583642480660),(1457,571987942693027871),(1458,1751970081485447198),(1459,14832083004),(1460,128658296528990),(1461,1144045709878018206),(1463,68725584338964),(1464,68725584339004),(1465,139100771614868),(1466,831929559901820997195992203296),(1467,1035928530884771990),(1468,9371999958216128069696),(1469,6577365042),(1471,6510305302),(1472,1040475),(1473,8523571222),(1474,8523702375),(1475,68725584175133),(1476,6510305350),(1477,56631359135817),(1479,10403119255),(1480,1062978720179380399),(1481,136905372737737),(1482,109959283810407),(1485,71334925383000922126885060),(1486,69825498677328),(1487,1071985919434211494),(1488,103365637111970),(1492,102266259726501),(1496,8523726939),(1497,130305551278274),(1498,34155032438498081972142108),(1499,116562393858200),(1501,4132561623149070090268),(1506,8892344075504718618825),(1507,16980467932),(1511,15906472100),(1512,13691756731),(1514,1062978718233223331),(1515,954870333856481429),(1516,8892402629997260972201),(1526,68726725288021),(1528,292766964886265881),(1529,59927746248749),(1534,68726725025851),(1535,8523669551),(1536,589330491430234693269357027410),(1537,562985691307679776),(1538,68725181521949),(1539,572025879736836155),(1541,69825901322313),(1542,68723839270941),(1545,94569275646117),(1546,59929893904416),(1547,116559441059992),(1548,117110606168217),(1549,8781713157805590405283),(1550,1139532216055341243),(1553,3837197517698202148902),(1554,14295531673),(1556,54432000286740),(1557,69826572542049),(1558,1540117),(1559,499733),(1560,1148547113099509926),(1561,35737819299865),(1564,17114448055),(1565,1044962122311065766),(1566,8855509136350269907053),(1567,7822284278447064383545),(1578,122608902529182),(1579,8781695141208057634991),(1581,864788446912536744),(1582,123159329726664),(1584,17114448065),(1585,8892393607402762928297),(1586,68726725238869),(1587,864779649745617045),(1588,107212988154007),(1589,7600959387705820774551),(1590,140203505017057),(1592,16980467931),(1594,8781713157803979784364),(1597,71335294344902343740719266),(1598,684600475983249473),(1600,123709890928812),(1601,68010194880097506322563220),(1605,12953297049),(1607,15906218132),(1608,9298154414233064259749),(1609,8486511180289757937703),(1611,1067477920552427668),(1614,121510733455532),(1617,1085494517682479270),(1618,4021732516828828614684),(1619,126455112474729),(1623,140202833862849),(1624,140203706294465),(1627,16980517084),(1628,12617851043),(1629,16711999689),(1631,16980476117),(1632,16711852233),(1634,136903493492905),(1635,1121528264047001753),(1636,2804229396314603225116),(1638,8781708641010212880551),(1640,562999986905235482),(1641,127005875314838),(1642,5704826902),(1644,846771299221258388),(1645,8301994215350193037460),(1648,71939646596776409353871518),(1649,92370051023005),(1653,103912238227547),(1654,72846562326909969168187560),(1655,1085494518957400233),(1656,9371954865034578108441),(1657,13825958071),(1659,140203706294479),(1661,14351828114618972332050),(1664,103365704229012),(1669,8892371081156141301896),(1670,12215083159),(1671,103366643802266),(1673,32946106618881253572853788),(1675,1135019818925662394),(1677,2080862),(1678,15168397525),(1680,123159530414173),(1682,15503868067),(1683,2080991),(1684,8707921672961711890605),(1685,15033426015),(1686,17047486559),(1687,123159530414188),(1688,2080992),(1690,15705358435),(1691,1080990367828803655),(1692,1144046261780742239),(1693,138554573168797),(1694,1144052858850607199),(1695,2080878),(1696,2081007),(1699,128658296529007),(1700,15705358463),(1701,17047568614),(1705,15704514663),(1708,129758144512175),(1711,1135039063197745338),(1714,986394983572717723),(1715,113812339900598),(1716,131957099831356),(1717,8855491124150650011712),(1718,138554573144173),(1719,105564391481393),(1721,7748506298356499398804),(1724,1144042963649233000),(1725,131957100691656),(1727,117111008805013),(1728,8117540287063797547170),(1729,7822257256849300242490),(1730,112163139387540),(1731,106663500767381),(1733,139654084772070),(1735,990912327565197471),(1736,954852741670437013),(1737,100065759666233),(1739,1008922877649961085),(1740,8670969634721742938274),(1741,1062952877897916580),(1745,11879686292),(1749,105565599539292),(1754,1085480772847411358),(1755,117111008854178),(1756,122608030015637),(1757,9298194951023394275410),(1760,1085491219281748157),(1762,72846082657525255842046111),(1766,12617883817),(1769,8855301948775836131449),(1770,105565599539308),(1772,8670929096825860751524),(1775,130305014317181),(1776,9298212978621948969053),(1781,46734747664413),(1785,8486322012608304758866),(1786,1008908579635978298),(1787,31435871780657390867111959),(1788,1085495068377850032),(1790,9298167936026860560442),(1792,1013430876733325465),(1796,9298240000219713241181),(1798,1058463024514875541),(1799,14094237844),(1801,32439284342809),(1802,113811936993429),(1807,1085497267535339696),(1809,8707921675710759395486),(1812,8634085149369223168093),(1814,139653682085982),(1815,117110941900953),(1816,1035888394414866470),(1818,8338770589565932830883),(1819,1040455773703495846),(1821,6715371508047794724962),(1822,123159530414140),(1828,16912187452),(1832,71032472495104737959846050),(1833,72846562344924368483131548),(1834,8633923006041897058458),(1844,17114341430),(1846,9408924974858400030896),(1848,544992183720534057),(1851,986405430275440794),(1853,17114341434),(1854,123709756711065),(1855,15168397474),(1857,103365100150937),(1858,873798943896707223),(1863,756688308402659385),(1864,1085491219281748151),(1868,8892344075503443386521),(1870,8389304349),(1872,11476992165),(1880,960675323987496034489292357664),(1882,105561505374267),(1885,113262651203758),(1886,1835135),(1887,13826007227),(1888,71335294322393693130547373),(1896,1013416031648350361),(1897,8892393622246639665310),(1899,4464621031975742414896),(1901,8892402629995650212011),(1904,990909030104375449),(1906,1319069),(1907,1058439382061842595),(1908,68726725288013),(1910,131956428759143),(1911,8670987630974753603747),(1917,1139541013625012411),(1920,10625756950164750401559),(1922,8633760831917305290802),(1923,106663500783765),(1925,8265006138413305036892),(1936,140203504943297),(1939,139653682085999),(1941,76775423657640544476872777),(1942,139654083698785),(1943,1058472370363621544),(1949,16711950537),(1954,684603773712670775),(1955,103360267722803),(1956,4169459615997977174063),(1958,35738087776281),(1959,554663635604325655115828756628),(1961,7822284278447064383547),(1964,140203907596471),(1965,481942341645951023),(1966,14462756321575989264414),(1969,153824911901540238392472745097629421240338),(1970,16980517089),(1971,8302034753246343717017),(1973,16711753897),(1974,1121519466746282136),(1977,16712081609),(1978,563003835665784914),(1981,100061867032601),(1983,481941790480883767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a07dc6491035 0x1ee411c880b169a 0x2092027c01d0f42 0x180c3758d3107de) (w 0x2aca07fc0671426 0x317421483cd06fe 0x8bc3b886970106 0x284c301809b04d2)) (q (w 0x19c35c801d0f42 0x13a082c0ff006a 0x151c07f81050596 0x208a082c8b51006) (w 0x3fe07f810505ae 0x3fc40580c70d25 0xdc40338a130c06 0x13c264840280cf))) (q (q (w 0x1f3c2a382631b56 0x13e00e87a100ce 0x2dfc2a885f50941 0x77414f85110872) (w 0xc40184c90d82 0x9d403387cf07b6 0xffa027c377009e 0x3ec46183db1366)) (q (w 0x39f440140c78da6 0x98c60680c681f7 0x19c3e7801d0f42 0x3fe1318c0c818f) (w 0x41616f853b0db1 0x24cc17a807b1e01 0x1b8438f8dab0d76 0x1ee413183db17e6)))) (q (q (q (w 0x1f3c40580ff020a 0x208c32c801d0f42 0x19c509804f018e 0x35ca00eca13030e) (w 0x32041dc404f9aca 0x206c385822080cf 0x1a9406a804100ba 0x200c5b8843316de)) (q (w 0x24e2063c01d1a6a 0x208c00e80ff8276 0x3a6404880c70006 0x251434a41639426) (w 0x14cc4118039044e 0x180c00182f10a6e 0x143c50986ab003a 0x31e0b18091018e))) (q (q (w 0x43c01c8dc103ed 0x284c1178e1f1da2 0x43403641638c06 0x8b411380290072) (w 0x107c2eb801b0d2a 0x1b62408425084e 0x1b42b38b111901 0x208c0b186d10c5a)) (q (w 0x31c3f984810d56 0x284c00e81330a1e 0x3b42036ccaf0c06 0x9c086c22d113e) (w 0x31c3f9806d00ce 0x7440c40679426 0x31e00e8d4880db 0x109c63141639046))))) (q (q (q (q (w 0x77e6408bc4830f 0x77c3f984310fa5 0x8bc0c342119426 0xb5445e8996830f) (w 0x1e8411c8ca4842f 0x10cc10886a505a6 0x8b40ef87f316e2 0x34d41ed8603042e)) (q (w 0x1dc450982ef003a 0x58c001880300ce 0x6540b48e688423 0x8bc3c4809b001e) (w 0x1f845098163041e 0x2e5435c80670ee2 0x58c10b806d0422 0x200a033ca130c06))) (q (q (w 0x143c036800312f2 0x19c28787e11a36 0x1fec693806682c7 0x180c0338163084e) (w 0x9e467d40679426 0x128407980451246 0x11dc38185510d4a 0x132436081dd0872)) (q (w 0xc40180f38a22 0x740b1cd3507b6 0x206a0cac0671016 0x34ac036820f938a) (w 0x65603381951046 0x202a108c00314b9 0x207c108813f827e 0x146c4114211832a)))) (q (q (q (w 0x65440f813f0422 0x133c69a8f74827f 0x7419d88030866 0x8460ca881f0fe6) (w 0x284c301899f026d 0x1e8209bc195103e 0x4fc0488137148a 0x200a09bc06d068a)) (q (w 0x4dc21c8771088e 0x4fc03686030eb6 0x4de0ca881f0422 0x284c09b88c90fc1) (w 0x4de1088195103e 0x162a0cacb3d00d9 0x148c29383ff02ce 0xcec4018a97032a))) (q (q (w 0x195c23f800f0fe6 0x1ac43b887890136 0x284c35c88a3133e 0x1f3c00e8d3507b6) (w 0x1b41a2835d026e 0x146c2888402832b 0xc10788228423 0x654405821100da)) (q (w 0x83c5c48802841f 0x1b41a281951016 0x200c0018f2a832b 0x4ec0368d350872) (w 0xd7400e8195103e 0x162c0fd8586841f 0xffc21e871483f7 0x1d6c6fb80450a4e)))))) (q (q (q (q (q (w 0x1a9445481fb12ea 0xf6c0018803068a 0x4dc3e7806d1a6a 0x740ca881f0276) (w 0x207a022c20f06ba 0xd7400e819501fe 0x292022c0451046 0xe2c1878f071d0a)) (q (w 0x944213848b13ea 0x2e1c3e740a5802a 0x208c0018803026e 0xb846d540ff818e) (w 0x77c01c87f3099e 0x1fa4349853b0cbe 0x4dc30184271332 0x31c41180031006))) (q (q (w 0x284c02287e10b9a 0x155417c8aee832b 0x9bc08e89530a26 0x1141ed8a130cf2) (w 0x132407f81370f9e 0x31c41180031006 0x34d41ed80f283f7 0x200c0ca880b003a)) (q (w 0x3ce06388230006 0x7406381631045 0x1b041488b3482c7 0x15740fb853a832b) (w 0x109c30181950986 0x58c40580450fc2 0x121406388231426 0x19e43b8840b0fe6)))) (q (q (q (w 0x200c02287e11426 0x58e06388230006 0x10e4293807908ed 0x2a2c0a9824480f3) (w 0xa44453807907fe 0x1b469a83db0d82 0x1e2407f80031006 0x740798ca70136)) (q (w 0x58c35c80c71046 0x229c03c83fe81e7 0x130c2ae853b03ea 0x202c213847d01e6) (w 0x1b41ed8a1303f6 0xc40180450fc2 0x58c07f80c71046 0x3e4183832a80db))) (q (q (w 0x248c01087170e76 0x22ec228845303ba 0x1fcc267843316e2 0xc40180ff00da) (w 0x1f3c1ed80c71046 0x1f82036c045026e 0x207c50980451ee6 0xb4c6bc404580da)) (q (w 0x1abc46485a70b7a 0xb7c29d406d8f42 0x1d7c6bd40c7854e 0xe429d86d90cbe) (w 0x122406382e105be 0x3ce495879a818f 0x1f8440c8f450f41 0x11fc1808489091a))))) (q (q (q (q (w 0x22246af40ff8d9e 0x14ec2a082d3018e 0x3fc17182e50072 0x58c02a83f082c7) (w 0x3fe07f82e30a76 0x2edc0268ce317ad 0x357a0b1c6a90eba 0x31c07f8c6d125a)) (q (w 0x19ea0cac0ff03f2 0x65407f892d05c6 0x1a942b48162832b 0x17c40ca87a10472) (w 0x31c3dc80ff116e 0x1b3c23f848d0602 0x1ad2063c6b10006 0x197c44640ff8a1e))) (q (q (w 0x33dc61c4105820a 0x7ee31d8f5c832b 0x64e04b88f30325 0x236a107cd1d07f9) (w 0x146c21a42178b8e 0x171c48c421f8a22 0xdc0bb81be8443 0x1960328d7282ef)) (q (w 0xb6459d8d8f0071 0x1d4c2218a251aca 0x94644a8e0e837f 0x2c82135c0030c61) (w 0xa9e40e881b0b86 0x207440c862f1035 0x202c264897085e3 0x18c440e8803018e)))) (q (q (q (w 0x1d7217cc81b1042 0x9ac17c42fb80ae 0x9444a1816e84d7 0x31c35884930baa) (w 0x1a44171803907f2 0xa9e31682a70db2 0xa9e15385c505e1 0x1cc0638197169d)) (q (w 0x31c40587e104d6 0x297c40e8a631006 0x18c41358073054e 0x1b1c1e48232832f) (w 0x25fc6b389c90d92 0xdc06384f10bda 0x26bc22083c8854f 0x31c153835a85f3))) (q (q (w 0x1a4436c81970b8a 0xa9e13586310c5a 0x13c41bc842b1acd 0x17140cb8073054e) (w 0x1a4436c835b0b86 0x18c4063862d04d6 0x298c17c419785e2 0x1aba135c8df114a)) (q (w 0x35fc1234197832e 0x17fc1fb83a8854f 0x21ac2d842f98bf6 0x121b2c3d1038a) (w 0x1f5c0b14371820e 0x2dc46178b6e82c7 0x1d0c1cb8cd086ef 0x22e045855886f3))))))) (q (q (q (q (q (q (w 0x9745bb8cc1182d 0xdfc634808a86ff 0x3d343d3408b85a2 0x3dea1bfc7770faa) (w 0x2062045c08b149a 0xe66526839792da 0x22a1dcca5f0ee1 0xcec0d583b90122)) (q (w 0x22e79d86af0b86 0xee6411833b1635 0x208c1dc83971039 0x32ec19d43b98ea2) (w 0x170c1cc881c8793 0xee41e488230d5e 0x34406a80988733 0x2fc29b891c8133))) (q (q (w 0x3bec36243b989ce 0xf2460e85048793 0xf6e28b87748793 0xfbe20285130a9d) (w 0xfc63d682670f29 0xd2e1958a6d0695 0x127c56483b107c2 0x8c28543b18616)) (q (w 0x11040fb43e1804e 0x2a221f9c2271da2 0x27ac65843098612 0x60c36b43f785ae) (w 0xfee3318cb08307 0x1a6c4fd84410d15 0x4cc768841f13f2 0x28c245801a87ff)))) (q (q (q (w 0x11f45944405813e 0xa464088c68823 0x26146948ab48857 0x154221ac57b074e) (w 0x15d455e443d96ea 0x111e19784648883 0x1bc612815d19b5 0x12262d48c2488f7)) (q (w 0x39b2247c65b15b1 0x14ec01c856307aa 0x124e21282d505ae 0x128e1ea89730da5) (w 0x2c6223dc48908f5 0x249c3d0450589f2 0x2dc43da45138ee2 0x91a290c7b30f86))) (q (q (w 0x6046698c3b0f52 0xba4106820a8a5b 0x1245bb420b89fe 0x2442174c6a702c6) (w 0x2822100c5bf0402 0x32c37c453f8476 0x127c25081dd076a 0x162e26489cb0d82)) (q (w 0xb442cbc89b19c1 0x16f62da89248b53 0x1e222b2c10f0ac9 0x4cc0a645d78106) (w 0x270c0878544829b 0x2ca40a083f30a76 0x8ca1f9c48b0266 0x1b1c181c30303d6))))) (q (q (q (q (w 0x175e45c85d68bc3 0x3a622f0cf650bc1 0x13a42af45f1995e 0x131422945f58842) (w 0x4cc2f0460b8866 0x1b822f0c2bb0106 0x2d4c652462f95c2 0x36410c82a08c63)) (q (w 0x180c35e86bf0d0e 0x1eec3de85751ab2 0x1d3420788cb15ea 0x1cf43e585b70dd2) (w 0x1dfc3d987bf1366 0x19ee0fa82ef0f86 0xa0414380cb0e9d 0xa40a181cd0bc6))) (q (q (w 0x1ac38d872d0d4a 0x28c37b803108de 0x2d8c143c0751186 0x8e449989a10da6) (w 0xb240fa849b0cf6 0x151c041835d1046 0x122c2fa8e991cfa 0x24fc3d085d70266)) (q (w 0x4cc69385f5113e 0xa1c369446f8916 0x208c4998b4d1342 0x18ba143c49b0472) (w 0x21443a6840f1d3a 0x1cf43e585b70dd2 0x1dfc3d987bf15f6 0xa1e14387c30f8a)))) (q (q (q (w 0x23822dbc0f10596 0xe9450084351d82 0xe435e860300ce 0xa3a033cab50986) (w 0x9340518ea11a1a 0x19c37887fc886b 0x157c261843500ae 0x24fc2db80390836)) (q (w 0x39f42fa8e99113e 0x20c2eb87a10a8e 0x349c245846f06ba 0x26cc41140678266) (w 0x20c1ae8067050e 0x39f42a387a10bae 0x17d444f893f1d32 0x19e24581331a4e))) (q (q (w 0xa1e4998b830f69 0x8e414d83091991 0x2dc40e5894d15be 0x1ffc41d87c5099e) (w 0x201221ac809107e 0x14942c686fd005e 0x26cc11c86d5169a 0x1ed45b787c288df)) (q (w 0x1fba237c73d08de 0x28c02b846f1702 0xa1e21a828700ea 0x1d4410876b0145) (w 0x208c3f988031706 0x227c59a80670266 0x113450b44358916 0x20c152870702be)))))) (q (q (q (q (q (w 0x1a0c27c802700ce 0xfcc2f084350842 0x19c2f084350842 0x8cc152828687e7) (w 0xd7434184f907e6 0x4cc3d085d70106 0x108401380670916 0x47a033c5e1086a)) (q (w 0x47e55b83731ce2 0x19c143ca4d1a35 0x10d664582fe87e7 0x208c57a8d390da9) (w 0x206c1f9890f00ce 0x1fc2237c3f3121a 0x2d54195458d91b2 0x2dec5ce894d0616))) (q (q (w 0x2d8c54386fd0e72 0xefc195430b969a 0x344a195c4510612 0x1f2c36086bd1d3a) (w 0x2d3418588150e7a 0x16de7a3830b96c6 0x2c3a2f1c4c30b1a 0xc2443e45f580fa)) (q (w 0xc2639e89b3169a 0x8ec42883051319 0x22746cc4305847a 0x1b4c28783a50c5a) (w 0xc140fa86d50072 0xc2411c8dfd0596 0x10c41ae8455077a 0x16dc616873d1366)))) (q (q (q (w 0x7d62c6835d0bc6 0xa0c28780ab0979 0x130c6fe82390daa 0xc2c11c87c28613) (w 0xe84184858d0d82 0x7d4148889f054a 0x4fc35e41f586ba 0xc1209fc6d51a7a)) (q (w 0x19245b2870900ba 0x138c11e80910da6 0x23643f888151366 0xc166f086a31182) (w 0x1c043a085f50dc5 0x10c42b9856b0dd2 0x2d344d98b7b0e7a 0x2d9454e8eb08613))) (q (q (w 0x24dc26f84dd0c8e 0x1fc43fe8c2b0a36 0xc145a6843b0612 0x7d409f8de11366) (w 0xbbc1ae882308de 0x19c3d085d70122 0xadc59a406787e6 0x19e1f98067018a)) (q (w 0x11b426182911c91 0x241459a889f0666 0x1582062c06f090a 0xc0c1f08d9b0a76) (w 0x4fe00182330e4e 0x1ff473883b11299 0x1a9436088070f26 0x1a0c11c850f0986))))) (q (q (q (q (w 0x227c21085210282 0x17c4166813f0522 0x20c1ae81330916 0x4fe00180c50356) (w 0x1e4c3fe811f1029 0x47e0e981ab100e 0x74c29086c101ca 0x1cec19587f08283)) (q (w 0x11dc307802114a6 0x8439d832a83eb 0x2b7c14d81f48467 0x74c0d5811f0d7a) (w 0x47e13a81410472 0xa6c307823314a1 0x47c07286bd15be 0x6ac13a82390282))) (q (q (w 0xbbc1048e7b03a6 0x5c43c5411f8006 0x114c528416582ca 0x1c2454e805d0aa2) (w 0x34421e41718dfa 0x1bf43a48171003e 0x324c1b9807d02ca 0x268412a81611946)) (q (w 0x19e40d5835d0472 0xb5c01c87b907b2 0x47c166814105aa 0xbbc1ae813f03a6) (w 0x31400180830122 0x1f62eb87a100ce 0x1f415d85e10869 0x19e0338003018a)))) (q (q (q (w 0x1f62e385750e65 0x31630083f50bb9 0x1af2068c3450e31 0x87c3e6401d803a) (w 0x4fe0f78bce823f 0x50603d826504b1 0x1ae440e80551041 0x5c60dd802882cb)) (q (w 0x1c3a0d5cdf708f1 0x1a8413381990f1e 0x5747428b768377 0x71477341f582b6) (w 0x87e31d8f488413 0x1af2076c3b901d9 0xb562618233808a 0x139204bc07b012d))) (q (q (w 0x2f44687430381b2 0xc260ac8706860b 0x1e22185c57d0bfd 0x9bc13687710912) (w 0xdce53787888657 0x202a1d8c48508d9 0x2a8449843b998fa 0x19121f0c5b511ca)) (q (w 0x16e440843f382f6 0x3b82210c7df0f0e 0x293a21ac06f109a 0xf2c3d0443b8006) (w 0x180221ec8030797 0x1f5c0b744558cca 0x15d422a425184a2 0xf7601383dc88ab)))))))) (q (q (q (q (q (q (q (w 0x2e6a22cc45902dd 0x45c142446f8666 0x43c62a42858236 0x996132887e89bb) (w 0x289226fc0eb0dc9 0xfe407344e5889a 0x18d41c840e787ea 0x15ae31e88508a43)) (q (w 0x163634c841f1d75 0x175416b80e70f21 0x1abc35882cd0906 0x80467640e79e42) (w 0x292241c5bf0cb2 0x18dc2c140a58b9a 0x69c0f381a88b07 0xd4420e8388834f))) (q (q (w 0x5433886cc8353 0xe26742825c83cf 0x25da2dbc1811875 0x10ec69645b98a92) (w 0xcec2218f2e8877 0x175e37d88108bab 0xaa0a2c1450315 0x5e4104402b8406)) (q (w 0xe3c0d7885c8317 0x17942f3823f0726 0x65c69f42038d4a 0x2d406380550413) (w 0x14dc259873e8bc3 0x12ce43a85750a66 0x1e622f0c5e11041 0x208a2f1c769033e)))) (q (q (q (w 0xba479745f1916a 0x17d602289ca85d3 0x255a317c6750f9d 0x202c26c888509b2) (w 0x34c400188030866 0x191606e85b08c77 0x113c31d80c70731 0x29a1ccc63b1726)) (q (w 0x1a62053c129010e 0x208a323c5fb18b6 0x113c19d86718ba2 0x19d631d80c7125a) (w 0x19ee31d80c71a7d 0x8e433d862d0359 0x1f3c22783fd0f72 0x2a1436941ad8f42))) (q (q (w 0x19d441181ad0cf7 0x208c2e8863b018e 0x9520d6c63b018e 0x1234053403d807a) (w 0x6c063820b02c6 0x114542804682c7 0xff422481631226 0x31c411844f0676)) (q (w 0x6b433a83990c76 0x31c41187cf0ba2 0x11e33a881d0c76 0xe8435484b31291) (w 0xadc44f82b9156a 0x91c6c88e7e82c7 0x58c12287270262 0xcec45b83fd1146))))) (q (q (q (q (w 0x18ec063867082c7 0x6b40b1867a835b 0x19d422780c71046 0x19aa023c63b008e) (w 0xddc40141638436 0x31920d6c44f0676 0x15d40424377808a 0x19d431d80c7035a)) (q (w 0x3c1c0b54047808e 0x277a0b5c5790aee 0x152c3d041ad8f1a 0x2cc440c43998ee2) (w 0x112602387f287fb 0x12361c784cd093d 0x40409888d30445 0x107c212889f1166))) (q (q (w 0x12ce0ee8bba8447 0x30e20f9ce8f03e5 0x260432c809307f2 0x17f414486c6899b) (w 0x197c30a888907ea 0xb7e17082df0072 0x30021face1f1111 0x257a2b4c69f0ad2)) (q (w 0x90410145d18992 0x40444d42038d4a 0x360231dc8b317b2 0x96c61d465f82de) (w 0x23043e586fe8cd7 0x73e1f381ce8ce3 0x3b421f3c0d50541 0x79c21a4675845e)))) (q (q (q (w 0x1a0e04181e7890a 0xbe57d86fd005d 0x2cd2249c493113d 0x4cc2408505113e) (w 0x387c0b7853c8a0b 0x8bc1228ad902b2 0x2c642ae82fd06ae 0xbf61ab84f91d22)) (q (w 0x15c41d983e30729 0x197a1cac5e70bd2 0x120a1d9c16f088e 0x441b143e3884e) (w 0xd8e1a280118dfa 0x1de08980770129 0x25630682990d7d 0x11e2223c2a5048d))) (q (q (w 0x10401e448387d2 0x10660a8ee8807b 0x13e64da8ab11245 0x30c229ec57d1835) (w 0x305c5bb460d82c2 0x18d47a4465f84ba 0x1a4622488208d17 0x1fca34ccb811045)) (q (w 0x279c014469f898a 0x1ac627886908d57 0x17d440546b595fa 0xb7435a82868d9b) (w 0x172c2e28626850f 0x2e3c0d38e768b8b 0x10ec5b4425b84b6 0x121c00c825b19a6)))))) (q (q (q (q (q (w 0xc41180ed1126 0xa1c2e286b308fe 0x35e212dc6b1198a 0xa1c001825b0cae) (w 0xe416a8b3a84b7 0x15e42bb8d6505b2 0x110c35480ed04b6 0xa1c03988210d62)) (q (w 0x327212dc6b11982 0x6fc51284ef1ca2 0xa1c221825b1446 0x6f414741bf8d62) (w 0xf1c1e2846a84b7 0xa1e2fb828f17a2 0x2f42243c86516d5 0x171614785fd192e))) (q (q (w 0x121c2e28289048d 0x38346b9810b050e 0x288c0df8a250d52 0xa2623f855e850f) (w 0x18b424382e11a7d 0x5bc2d882af06ca 0xa1e0df82870d4e 0x91c2d8804d1c19)) (q (w 0x1365118287054a 0x202a143c6431a75 0xf2469d447f9396 0x1774062853511e2) (w 0xbe408381bf090e 0x288c2be8371004a 0x1341468a250886 0xa2452684a68793)))) (q (q (q (w 0x2274062838d07d6 0x15f4511828d0156 0x38406d8803085e 0x110c02683711d7e) (w 0xa1c51283c9059a 0x9417c83c914ae 0x28942be844306e2 0x3160268a23051a)) (q (w 0x288c025828b048d 0x11aa026c04d018a 0x3161d48311078e 0x1a4206dcb4f0fc1) (w 0x302026c4f1009a 0x3062a78551081a 0xc40185f51041 0xa1e40584f1009a))) (q (q (w 0x18144a742898be2 0x20443e687870842 0x234027428b901e 0x83c69288790aee) (w 0xa24401844301da 0x24b40cb87590516 0x22dc35887e3009a 0x13e2788821037e)) (q (w 0x83c401813708fd 0x13402782a50a02 0x2bf427888210d62 0x154348404f8d62) (w 0x13479386d2811b 0xa1a026c6cf009e 0x1360268823018e 0x1fca027c18d0e4d))))) (q (q (q (q (w 0x31e2f0804715fa 0x47c3e889790f8d 0x4de22485e081db 0x2dfc0c6c0c71015) (w 0x10f40c641bf9006 0x83c6698250841f 0x6fe53181bf00ea 0x110c43b80030411)) (q (w 0x1ca0dfc92d037e 0x1ce0df869118e2 0x1fcc3f084c5169d 0x6fc0398803031a) (w 0x82602a881d1506 0x8443f984c50181 0x8240398803031a 0x15440e8cbb037e))) (q (q (w 0x82645d87c88183 0x30441081d3008e 0x1343dc81bf00e6 0x1343ab4073818e) (w 0x3064108047018e 0x12ac40185f10319 0x46c55041bf80e6 0x9465c587e0841f)) (q (w 0x200c0c682879032 0x6fe0df800300e6 0x273c144c9d1198d 0x34c20dfc073037e) (w 0x1346d5428b818e 0x63400188030992 0x15fc1458821051b 0xcec27282e885f3)))) (q (q (q (w 0x1cc17c81bf1ed6 0x6fc0638f6c85d3 0xba6174831185f2 0x20840608047187d) (w 0x59456d87888183 0x5960c687cf0ee2 0x6fc1748f6b0182 0x1e82060c2f90622)) (q (w 0x1d8402687b91552 0x33043f941bf8f12 0x6fe7b581be85d3 0x197c0248c170b59) (w 0xba422781bf1ed6 0x126039881900e6 0x195c03980c11af2 0x208414680730092))) (q (q (w 0x94429840c182ca 0x200c076818d0422 0x1cc06380490006 0x10ea024c0c1133e) (w 0xa2a060c6d5018e 0x249440e40498092 0x596531804881db 0x31c40c86730bbd)) (q (w 0xcec401881d031a 0x1a7c3f0807302ca 0x6340b2833b1006 0x124039828900e6) (w 0xcec0e982088093 0x1544108165008e 0x1343dc80730092 0x33043f04047818e))))))) (q (q (q (q (q (q (w 0x11c7b5808a8093 0x147434840558092 0x1abc2e785c30b92 0x1f8402380550092) (w 0x1241ae8f6c8093 0x13c7414055826e 0x15409b82ff025a 0x1a4415d86af057a)) (q (w 0x1dc2027c08d008e 0xb4c3d0843907fa 0x24b4027804914c6 0x3af202ac803008e) (w 0x13c02a882315fa 0x1e842ea806c80ab 0x11c496899f009e 0x1a8c132806d80aa))) (q (q (w 0x22e46c876e80e7 0x208c5318afd00e6 0x1ce02a8003009e 0x1e1c1a2807b0f05) (w 0x267c57e80730ec6 0x124411806d14c6 0x1ce02a8003009e 0x1ee43b98e130f15)) (q (w 0x24b4531899f009a 0x122026c06d009e 0x1b402680731662 0x298c57e808a809b) (w 0x154001804f1046 0x2bf4776404d809a 0x12202ac04d009e 0xc401818d1716)))) (q (q (q (w 0x1b402a882280db 0x2bf413540559032 0x3b2036c04f008e 0x65c489806d1ada) (w 0x1241ae818d009a 0x39a024c055116e 0x1240608823116e 0x11c027804d00aa)) (q (w 0x2082024c81f008f 0x1ff2026c80b1396 0x127c21987651176 0xc40181d30f72) (w 0x1562888f0a809f 0x1324406875b0fbd 0xc40184391b76 0x1ce5bf881480db))) (q (q (w 0x122046c65319ed 0x6aa060c7a1064e 0x3cc3d840c7868a 0x229c2dc40c7818e) (w 0x10e406340e78d42 0x207c3d08b9501ce 0x11c00188030182 0x1f3c45d8820818f)) (q (w 0x3b61fb87ce81cf 0x4bc29d89e903ed 0x109c24585670aba 0x109c07f855c81e7) (w 0x133c05b40ff8006 0x3cc07f847d1ea6 0x200c07384c301da 0x22340f180c70006))))) (q (q (q (q (w 0x1ee42a083f7011a 0x1772046c08d111a 0x8146188591062e 0x261c087853b11a6) (w 0x359c40c80030aea 0x23432983f70a82 0xb5c1ad408d820a 0x2de04689810b12)) (q (w 0x15a445582790d49 0xc40184c90942 0xc4108a4f0ca6 0xc4018439011a) (w 0xb34046880b0f72 0xf1c63a40c78f9e 0x18843638bc7165e 0x39e30a82df0ca6))) (q (q (w 0x284435e40c7818e 0x180c07380031042 0x2c0c61840ed811a 0x3b402f857511fe) (w 0x13c02a80e481e7 0x3cc0a583d103a6 0x31c17780031006 0x15d42fd80e7011a)) (q (w 0x3b402f838d0ca6 0x3960d6859a809f 0x2c0c61882dd0311 0x2e4402f80e50b82) (w 0x194c027853d0aea 0x161444640f381da 0x3cc02786530aea 0x1de445d8766809f)))) (q (q (q (w 0x3b8419a40f392a6 0x57c1cd83dd08d6 0x17f4353857d018a 0x1bc1228ea10bf6) (w 0x3c2c02a80f2818b 0x14f46db405585de 0x1b0414880c500aa 0x15641080031006)) (q (w 0x154062ca111041 0x144463e40558006 0x215412c40f39016 0x31407940ff868e) (w 0x200c04680e7018e 0x293c03640c58006 0x2cd41488e490006 0x194c02a80c50d06))) (q (q (w 0x39c063804f01da 0x102a027ca23011a 0x1fcc4058a4f12a6 0x74c40186791042) (w 0x39c063804f0006 0x11c4214003811a 0x15602385d2809f 0x125a036c0470bb1)) (q (w 0x11c24c408d808e 0x31e0238494818b 0x27f2073c0470921 0x11c39740ed808e) (w 0x4de023847481e7 0x163a0a5c04706d5 0x11c2d0415f808e 0x11e02384a882cb)))))) (q (q (q (q (q (w 0x60411081a70469 0x192c326870c8313 0x16bc1a28aeb0102 0x63626088028103) (w 0xeaa0cbc66d1871 0x69e2e38189044a 0x6220d5c4bd1005 0x69a0c4c0150b8e)) (q (w 0x122c0538181002a 0xc4114015802a 0x69e2ba8590814f 0x12c20d6c5750ccd) (w 0xf1418a41bf88fa 0x78e32d858483a7 0x5da102c2bb0e55 0x171c2db41778066))) (q (q (w 0x6a62df81a88413 0x22b20f0c02703c1 0x98403b42118b76 0x886138890a80ef) (w 0x10aa112c4330919 0x374c024423588fa 0x9662df85a884a3 0x23a2000c4cf0001)) (q (w 0xf3425142618d72 0xb6267802c84cb 0x200a135c679009d 0x21d440142898886) (w 0xa361d088028517 0x200a15dc3a71005 0x139c40142bd874a 0xb7e274880285af)))) (q (q (q (w 0x200a174c4eb1005 0x14cc40142f989da 0xc4629b880285ff 0x200a18ac39d1005) (w 0x2fc4014317896e 0x2ee05d8802817f 0x200a193c4b51005 0x13bc401433b89e6)) (q (w 0xdae6b2880286b7 0x200a1b8caa71005 0x12e4401439d8976 0xe9625f88028743) (w 0xea21d3c49b0759 0x126c22643a98936 0x1e24d80068757 0x142a002c49b0009))) (q (q (w 0x126c2a243ad8936 0xf2623d8682878b 0x157a1e6c5c10c75 0x14b21eec12f05f2) (w 0x323c01486290586 0x1a121f5c59900a6 0x30ea1fbc6810776 0x345a1fec579030a)) (q (w 0xb6402983eb0c3e 0x1ea401c8559048e 0x328c335810b0aee 0x14e2df83fd04ba) (w 0x296a0ddc07f0375 0x25341128b15007e 0xfe2b985710de2 0x1552112ca9b0e21))))) (q (q (q (q (w 0x9f4252420f841e 0x9f635186a10bd6 0x83e206820f1dad 0x181c08d82ab0509) (w 0x18cc2de42858c12 0xaae206864107c2 0xf863e783730091 0xfae63682dd0fc9)) (q (w 0xfae1f580451041 0x15dc7428cd302d5 0x14412e416b8af2 0xbec22940518b5a) (w 0xc04200817d0fe6 0x1424118417d8d9e 0x5f217dc4cd07ea 0xa4459a87f30756))) (q (q (w 0x1dc40b586a906e6 0x1f3c3c4880b15b6 0x30e43368cf70802 0xd9a0bec04905a6) (w 0x10040be8cd300ea 0x207461c866d19ee 0xb4c61c82e305f6 0x38c20bec60307d6)) (q (w 0x1d412e816105e2 0x13c69a840116fe 0x180c6b680bd1016 0x66c0a2417d82fa) (w 0x1d4124825d013e 0x516378847700ae 0x26ec4c78e150739 0xe846dc83a48493)))) (q (q (q (w 0xa3c687887285e3 0xe361c683a08757 0xfae30486071245 0xe821fac0dd0755) (w 0x10e459844218516 0x10be09885608857 0x10ee20f82ff0ac5 0x10f6188812b02bd)) (q (w 0x226a003c0070095 0xbe4014404b8256 0x8c1d6444385be 0xdac1ce4023804e) (w 0x130c5ac82e88893 0x10861748420889b 0x11d615e82ff0741 0x1c9414584430741))) (q (q (w 0x17e21f9c0e507e6 0xaec1d24477857a 0x16c4077828b0016 0x7040d3400b8176) (w 0x26cc42840ef8072 0xa3401441c18e7a 0x12362fc81c9090f 0x11da248c4870bf1)) (q (w 0x15aa23bc5750cca 0xaf475f44958c7e 0x12662ba85f9092f 0xe414583110741) (w 0x161a103c20717aa 0x271c371856d0682 0x2c437086f503f6 0xd062d580af015a))))))))) (q (q (q (q (q (q (q (q (w 0xe941d0810901dd 0x3be23b828d18f6 0x4262bd836b051d 0x17e224dc57912f9) (w 0xdaa250c2bb0af6 0x128e05d84a1147e 0x17fa253c4771d7d 0x32e40b744a9851a)) (q (w 0x15f42bd82a68957 0x12c665c8d7e854f 0x68c0d285cd0031 0x6962be8ba08347) (w 0x28fc44e80250751 0xaf41d044b58012 0x46608c8bb4896f 0x11ac04f83230019))) (q (q (w 0x2d3c2a984c30222 0x5e42d6400d881a 0x12e60b784890647 0x1b2444782b105e1) (w 0x12f625c86a88977 0x1c4014815d03e5 0x2cbc59a8247048a 0x9bc3b844bf8092)) (q (w 0x1306024826f8f9e 0x1304257832b0f9d 0xcac6b544c18092 0xcac42d861c8657) (w 0xa245c088231872 0x30947508049004a 0x1bc3ae806d07fa 0x52435480c1097e)))) (q (q (q (w 0x96612806f0eba 0xa220a4c3330761 0x9b43ca432b8d32 0x23643c343b18fb6) (w 0x239c01244cd84da 0x12fc281806f0292 0x27c0cd8388804b 0xcc47428d7301fa)) (q (w 0x9425c815908d6 0x304612806f166a 0x9bc25f85030982 0x288c6ec40258092) (w 0x17c33180e48183 0x3f614682f080bf 0x119c1c4c3131765 0x1bc0a4416582ca))) (q (q (w 0x5960628164897f 0x11b21bfc37f0f7d 0x1bc24084af0712 0xa1e143880a8713) (w 0x12be40b86cb0da5 0x1f8440585191039 0x13ec26187710f9e 0x1c8a260c6c911ce)) (q (w 0x130636484c100de 0xa24178824908c9 0x15602a8ac68493 0x11961d289bb0739) (w 0x1aa400b887900a9 0x117c57b88e71b9a 0x26bc281845908c6 0x2cd412384c10d92))))) (q (q (q (q (w 0x116658b845480ab 0x140c23583d3197d 0xa2425d845f8512 0x15459785030d32) (w 0xb0c23e86888977 0x1f12260cb2f0a06 0x92423344e59e9a 0xbc422f42498512)) (q (w 0x140c1588289051a 0x13943d644e7965e 0x1792272c7db0ef6 0x248c2b886fd0c66) (w 0x2bc0568a650722 0x3c140d981af0362 0xdfc11c82810506 0x15fc30187b90f42))) (q (q (w 0xac41488025017a 0x100402a8b2f075e 0xbd2056c4bb11ce 0x6be40580af8c5e) (w 0x100440580af0bc5 0x12ec02a8291004a 0x34946c540ad815a 0x139c17883151afe)) (q (w 0x140c158828908be 0x2e0441d40af965e 0xd0c29189da8367 0x462140c5290fda) (w 0x2e043bd41138226 0xbcc08982f48233 0xdfe5c087da8227 0x6cc08c82810226)))) (q (q (q (w 0xebc1488025015e 0x13047b28055165e 0x3f423340af80aa 0x3f628182890492) (w 0x4645c08cf105e9 0x31407e837f0233 0x2cbc1588291004a 0x1dea07ec0af00aa)) (q (w 0xbd41db837d19e2 0xc546bf8d2516f2 0xa2423582f1051a 0x140c1588291004a) (w 0x15459780fd0666 0x9408c40fd815e 0x3f405780550522 0x14e461c40af8f9e))) (q (q (w 0x2f41e78b390ac6 0x3f659785030586 0x2b407e8025035d 0x1f3c02a8291015e) (w 0x2be1c486c4815b 0x206c1a182850555 0x2e2408b87e1103a 0x10041d7880b0a22)) (q (w 0x3f625f814b05ea 0xcf42ab860d1a6d 0x1bfc1a187e08233 0x2e2408c82150436) (w 0xebc405811b022e 0xbcc15880fd0802 0x12ec47380af05ea 0x2cbc28180ad097e)))))) (q (q (q (q (q (w 0x9402a82910092 0x29544f181d881fb 0x8e401d8343153a 0x2e242068ab711ca) (w 0x1f3408f87990872 0x3f43d787c70faa 0x100404883af0562 0x12ec473814b015e)) (q (w 0x2cbc28180ad097e 0x27a012c02500aa 0xb9460981390336 0xd9c200403b84ba) (w 0x94612803b00ea 0x1bc25f84bb015e 0xb041618503015a 0x11aa012c055165e))) (q (q (w 0x2b5c1d0403b88ca 0x2b541d240558512 0x2b607480df08d6 0x2be2e0817b0b45) (w 0x37e25180bf13d5 0x23e2074c28d074a 0x19ba07ec11b0996 0x112208bc9811ace)) (q (w 0x943f941198516 0x10c07b87a28273 0x16e268805a81ef 0x33c2398af9063d) (w 0x6be44e84208337 0xa408c80bb0b61 0x6bc14682bb10da 0x4bc00541af85d2)))) (q (q (q (w 0xc4417f88928017 0x12420ecc45d035e 0x1fc53e421b90b6 0x2c3b8407f8a5e) (w 0x86c28782b5069a 0x2e0422e82e9035e 0x18b440c87a10aea 0x66c12a400b8c6e)) (q (w 0x1e8411c86d504c6 0x26cc24a87b90fc2 0x82a005c63d0016 0x1b20cdccd30216) (w 0x176c47a8b9f0302 0x1d412e41af9032 0x2c0c66a83a1199a 0x1b5428781af067a))) (q (q (w 0x15d45c081d905d2 0x18b40a5800b1032 0x21440e87f30c6e 0x2bc4342400b804a) (w 0x2e00586d2835f 0x1f3a0ecc3110071 0x98c4d0400b8016 0x12400588228437)) (q (w 0x49e09380848017 0x5d20d7c3f7035d 0x8e410d86a50286 0x26246b782170f42) (w 0x1f3c05c8b550d0e 0xce205cc8190862 0x1e2410b87a104c6 0x1f3c05c831b14de))))) (q (q (q (q (w 0xc601887291032 0x33c6198f0105ed 0x8e45bd830d08f2 0x19f410b87a104c6) (w 0x1c743a08031008e 0x26cc24a86fd0dd2 0x1f3c316835d0a8e 0x207431f863d0f72)) (q (w 0x20642ba88190862 0x2c01287f306da 0x2e3698127010a 0x122018c5750411) (w 0x2bc2005c8230016 0x3d9400540b996aa 0x2fc188839c8017 0x49e2bb8668819f))) (q (q (w 0x1b1a0a1c13f0051 0x2c40541758562 0x2e41186d50a36 0xbd210bc4d7057d) (w 0x1fc2124c11b052a 0x140034281916a 0x79418e828f05c2 0x100415886c9135a)) (q (w 0x2c44944007817a 0x8e458587370506 0x129413d80f68163 0x130c226803d1242) (w 0xa4414a82930d92 0x29cc10d89330162 0x98c11c8af3024a 0x1f3c40e881b0f42)))) (q (q (q (w 0x180c20081390866 0x17b400387b9017a 0x65207bc00b1eca 0xd7c52d4139832e) (w 0x37ac120823f0726 0x179433f8969003e 0x13c40c82030d4a 0x206c21981391a6a)) (q (w 0x654316881d0fe6 0x17b400387b901ee 0x180c7b28401004a 0x1e05a800b017a) (w 0x7e34583db0e01 0x103410782850aa9 0xe4c01e8a5b0b6a 0xeac05584a5071e))) (q (q (w 0x15c40d82b116e6 0xf6c131843308a6 0x2ae20084c507de 0x248431a81b10bd1) (w 0x1b6c149885107d6 0x2bcc53980b10dbe 0x9244d0803d0472 0xf6c1f780ab0f72)) (q (w 0x98c229812508a2 0x206c3d08433098a 0x1f3c405881d0fe6 0x1c0058401004a) (w 0x27dc07083aa807b 0x32dc1588175119a 0x1a9408b8d348157 0x1fcc3d084330472))))))) (q (q (q (q (q (q (w 0x9401e80ab0f72 0xf6003800b0802 0x7a055c2dd0015 0xe4c52d86e30b6a) (w 0x90413e823f071e 0xfa00fc4c507de 0x1a9406d835d0a22 0x13142198451003e)) (q (w 0x20743f9881b0f72 0x10040be87cf1016 0xb8c17d8c38803f 0x137c08181450016) (w 0x1fcc4a987710d86 0xc0426187cf1016 0x3d64171850f196e 0x9401e80ab003e))) (q (q (w 0x7e003800b0d9e 0x3f456682170449 0x36c1ae8511033e 0x10cc22887cf0c16) (w 0x20743f987a1098a 0xc20080251016 0xf6003800b003e 0xfe05580e30015)) (q (w 0x23e41dc81110289 0x1f3c171803f0a22 0x100440584c50866 0x7c01e80070fe6) (w 0x1e02480250016 0x2d3c56682170695 0xfbc22885111712 0x1112005c81d098a)))) (q (q (q (w 0x14842f5401f8a92 0x2c0c1d040258bce 0xf636a88fb0a1e 0x110456c8661096d) (w 0xfe0c08cd3059e 0xe2055cdf51b05 0x2c625b839d017e 0x2d63cf896f0edd)) (q (w 0x2f640c86371c75 0x3a8430d84590339 0x2a206dcad90aea 0xe2a070c12d00d6) (w 0x137c46f40e388fa 0x8144528143000e 0x26843d04007800e 0xb442ca844a81ef))) (q (q (w 0x16fc0c0820909ee 0x8bc2e0891881fb 0x44600388208207 0x4c4580843b03b1) (w 0x33411380290886 0x16fc21386250b3e 0x46208bc6510aea 0x5208cc3a10576)) (q (w 0xa2c43b401581fa 0x11dc25083551286 0x4e64d98670824b 0x14ec0f589170ab9) (w 0x109c100869b0d26 0x196400185bf0916 0x2ec4f480de8287 0x37e32884988177))))) (q (q (q (q (w 0x1cf405c82130271 0x116467940b98862 0x51643b828b038a 0x5d621385bf0d25) (w 0x226c0d48db50c49 0x11f40a68dc5002e 0x2d945d8417d8b7e 0x65e20f8ebe832b)) (q (w 0x38e2df842701c5 0x5f421387551901 0x14ac3e0419f8b7e 0x1143288bd88407) (w 0x112102c5c10c06 0x5d206fc60301be 0x7f4118420f8ca2 0x3362fd80cd0d2a))) (q (q (w 0x16fc62e8edb0c8d 0x19442fd85f9019a 0x33630180450aea 0x25ba0fec4771c45) (w 0x134c35e42138a4a 0x19643f342178c1e 0x1f6170807c8437 0x1a6c44d812b0ac9)) (q (w 0x5f40cf8c8103d6 0x5f623e85bf084e 0x3a20cfc2bd0319 0x1792074c35b0c2e) (w 0x89636886bd093a 0x5da026c0070099 0x32447141778afa 0x1e4a064cb7f11f2)))) (q (q (q (w 0x1c311423f800e 0x926003862a8483 0xb1213dc0070c51 0x1c286427d800e) (w 0xa1600387ea8507 0x20aa149c0071029 0x1c41c4295800e 0xac600387788557)) (q (w 0x1eaa15ac0070fb1 0x1c50342bf800e 0xb0e0038b328583 0x35b2162c0071a2d) (w 0x1c6fe42e5800e 0xbce0038e0885d3 0x357a17ac0071a79 0x1c1ba42f7800e))) (q (q (w 0xace00382b285f7 0x1bba0d0c0070341 0x1c216430d800e 0xc7e0038c908637) (w 0x34ea04dc0070135 0x1c3a24339800e 0x1ce00380728687 0x8a1a5c0070759)) (q (w 0x6fc7294007800e 0x28cc09889eb002e 0x109c2088dc5029a 0x1a6a011c47d178a) (w 0x194411785c1032e 0xdc32a858c832f 0x27a450f8022837f 0x4c400b83c507f2)))))) (q (q (q (q (q (w 0x10446e2814d178a 0x224a011c47d084e 0x1aaa1aac0cf08ea 0x125c0c6435f8392) (w 0x10ec56c43678176 0x1794261838c86eb 0x13243f8437d8d7a 0x2064d9808086ff)) (q (w 0xbd617a8295050a 0x33e06784750071 0x1afa1c4c1bd0885 0xe2e308868103ae) (w 0x1a9431c81bb04ad 0x1b820ccc1690332 0x6ee5a8885115ce 0x272c35e84cf0fe1))) (q (q (w 0xb6203802c84af 0x102435e83bd0421 0x76c52142118c1e 0x86630882190d7e) (w 0x1e9a1c6ce9d0271 0x1b4a1c7c7770426 0x8444d986e1092a 0x34c06b82208423)) (q (w 0x3c10880990d82 0x106c39a400f8432 0x143c1be409985fe 0x35e68780ce81a7) (w 0x6be0078b25035d 0x352c5128a231b6d 0x1f1445a87b68423 0x88645a880a8433)))) (q (q (q (w 0x1bf427c437d9046 0xbf440e43918a3e 0x3d660380f50f9e 0xb443018ed30089) (w 0xf9c5b742fd9d22 0x143c25b439396e2 0xe321d6cad90daa 0x2b8a1c6c7f1065a)) (q (w 0xeb46a943b789c6 0x20641448d3105ae 0x320401143bd9046 0xdb44f48e911622) (w 0x1b4407a862d1a8e 0x88423e8525148e 0x208c40c8c0b0fc2 0x57a011c7b9077a))) (q (q (w 0xcdc188812b1ece 0x53c1eb89eb03a6 0x2c0207ac443051a 0x3d40148ad905fe) (w 0x3a4430182fd044e 0x207422186bf1036 0xbc0e68299012a 0xedc5ff89b30272)) (q (w 0x2e04218880b11ba 0x1ee401187f311b2 0xeca011c8191046 0x143c076409588fa) (w 0x2e0436a82df084a 0x14140338ed1113e 0x2074117854b0ee2 0x8e456188cb0f12))))) (q (q (q (q (w 0x208c3dc87a11d7a 0x8e08880231032 0x2e145f983c10df1 0x1f3c6068dab17fa) (w 0x8c40c88cb0f72 0xe2a011c1111046 0xbe41ba40f58c6e 0x8e42dc41d38262)) (q (w 0x31841ec87b90f42 0x206401182d30802 0x11412b84008443 0x4cc2498674866f) (w 0x6d43f94375845e 0x37520dac7b90f42 0x2ff40d043bd808a 0x31943d941a18d7a))) (q (q (w 0x8841de41a18342 0x88608880230006 0x19a1bdc37b1b55 0xdec14383c185a6) (w 0x1fe21e7c0230802 0x145c52a43d78816 0xf3c08843db8aaa 0xeec00f86f4879f)) (q (w 0x10c6f9854f04f2 0x10e45bf851111c6 0x2b944e588ab03ba 0xb4c20087b90992) (w 0x7e01183cf1016 0x1002021c2211039 0x7c011827986f6 0x1e4012401f8222)))) (q (q (q (w 0x1a9411c82770f4a 0x1bd404a813d087e 0x35a4119829b0986 0x1dc42a182e51a6a) (w 0x2b7c200821700ce 0x7c16980430f72 0x6a012c0230442 0x1bc09980a908f6)) (q (w 0x10ac3f040a98902 0xb4c20087710f42 0x8c00f80250152 0x18746b440259032) (w 0x3a8414882491872 0x380421a84bf03ea 0x2540048c25166a 0x7ec20783188153))) (q (q (w 0x20643a58079114e 0x2b7c37083230ee2 0x151c054881d0f72 0x8c20084d509a6) (w 0x36ac261809506ba 0x7c1108025009e 0x2a6110802504a2 0x11b416283130669)) (q (w 0x12040378b351c02 0x229c58586fc827b 0x10043e7829717e2 0x2b7c49188190ee2) (w 0x7c09e80430f72 0x36ac26a84d30986 0x2a40118401004a 0x144c03d83e8803f)))))))) (q (q (q (q (q (q (q (w 0x20643b887a1036a 0x1b3c1e082d30602 0x9600f80230802 0x1f8419284371031) (w 0x1fcc26784510f42 0x1b3c169881d0602 0x88400f80230802 0x90c6d54025804a)) (q (w 0x8c20080250087 0x1a9200fc111003e 0x5ac12c40238906 0x2a62808258804b) (w 0x180c02286510d25 0xa4444f86bf0846 0x11c2054c5bf0152 0x2914316833d00b2))) (q (q (w 0x37d43cb86d112a2 0x1dea02cc7c50ece 0x2a43d0408b8116 0x164045854b003e) (w 0x7c2df80a900ce 0x1dbc5f6876c8153 0x7ee2ba825883eb 0x14b400b81a915b1)) (q (w 0x16fc02286bf0522 0x960fd8025018e 0x152c063c8d90f3d 0x31c3d642219046) (w 0x164110808a818f 0x16fc054802500ce 0xff43ae4025803e 0x11a2045c06f00b3)))) (q (q (q (w 0x5bc6bf836f06d2 0x315c0c2834f19da 0x19442cc856f14f2 0x1b52054c5bf0aea) (w 0x2ff43ed816f823e 0x2a402287b90443 0x946cb8025003e 0x1f146fa86d48153)) (q (w 0x47c0668bfc84b3 0x964411801f0daa 0x29c46c8382823f 0x94054811f03ce) (w 0x2a402282208153 0x365a054c02504b2 0x1002012c0a9004a 0x940018045009a))) (q (q (w 0x2b640ce8146804b 0xa442df83fd048a 0x3f40fd80450d7e 0x61a054c025003e) (w 0x1ffa07ec17d00d2 0x130c267815f0142 0x180c4f486bd0262 0x3f4328811702ea)) (q (w 0x13dc02588b2822f 0xe41e983a28097 0xb0c113822d0052 0x16fc44d86eb0c4a) (w 0x248c0ca87fe823f 0x10f426784d30fee 0x1ee414c811f01e2 0x364148804b002e))))) (q (q (q (q (w 0x11411986bf0986 0x2a403380fd022e 0x7c0fc801f004a 0x5404540a9804a) (w 0x60402940158b7e 0x4040c1855e80a7 0x16fc04a85790372 0x1a5a045c47d084e)) (q (w 0x368c18e86a90b2a 0x22c640845708c6 0x5c07182530352 0x109c2df847d002a) (w 0x3ac4f4401580a6 0xdc4107839d1ae6 0xd3c044828b0622 0x6142ba859714f2))) (q (q (w 0x5d2044c5bf0ade 0x22412186bd0c06 0xe52044c0150ca2 0x19c436a86490362) (w 0xa643e489b30862 0x1afc06c87b917fa 0x90c4d2809d0117 0x3c60228dab0d7e)) (q (w 0x7c01280150112 0x2e043ff40158152 0x25208bc4cf0113 0x35fa0a3c5bf0936) (w 0x79418e887902a2 0x32040ae822b0d2e 0xe0469f862d028e 0x9421385bf08fa)))) (q (q (q (w 0x27a41074147803e 0x54623e828909fa 0x15bc0f183a91999 0xe0430b89e909fa) (w 0x15d421385bf08fa 0x5460a8820f0ca2 0x3204118865d0129 0x5f603785bf1b46)) (q (w 0x16fc0be8d410d2d 0x30c123417d884e 0x38c35686a908b6 0x544022817d002e) (w 0x7c01280a9028e 0x320425f802882fb 0x7bc0f88c188307 0x4fc13d41878306))) (q (q (w 0x61c00b80e30666 0x51c0a8817d0586 0x1392071c025003e 0x2a407180150116) (w 0x1af4045833e827f 0xf12045c6bf134a 0x22a019c0370066 0x38c0784037808a)) (q (w 0x7c01280a9041e 0x3c602281a08117 0xf7428786d50139 0x1af204ec9e90c06) (w 0x180c04e81478486 0x38c045848b006e 0xde01284270152 0x38c01b81170d79)))))) (q (q (q (q (q (w 0x15ba01bc08b0c06 0xacc2df827f02c2 0x7c01b80150d7e 0x56054808b0c06) (w 0x544d280f1027d 0x180c01b86bf0d7a 0x5605480e30116 0xb9c080891702bd)) (q (w 0x50c29d81eb03be 0x8040ba869b03fe 0x54001865907c6 0x16fc01284270152) (w 0x11046b44015803e 0x309414882b71826 0xd441688083166a 0x301c411402595b2))) (q (q (w 0xf5c045c7b9006f 0x7c048801508ee 0x2bec615838c813b 0x26441182f31c52) (w 0x1af426187b90532 0x5401280451ad2 0x266033801f15b2 0x1ee43ff8c070ff1)) (q (w 0x11404c86bd099e 0x19c56c8025013a 0x2042012c015003e 0x208c10c8c07116a) (w 0x27623b8ad88133 0x54045c08b0365 0x3ba054c01f013a 0xa242ba802706b6)))) (q (q (q (w 0x3be14486a881c7 0x40600f80f18aea 0x45e1458159176d 0x4fe3bb854b0f4d) (w 0xbc3ce854b0ed9 0x208c4d9813f117e 0x40400a80a90f72 0x84c3cb413f804a)) (q (w 0x208c1c78c070ece 0x4fc0548025002a 0x2a66908232804b 0x9601280150109) (w 0x91207bc0f70f71 0x82435f829101b6 0x9400f85750c06 0x19c1cc87b881b7))) (q (q (w 0x9400a824101b6 0x36e1e5880a804b 0xb4c033840103f2 0x8ca012c01f004a) (w 0x5440e413f8486 0x943dc8eb507c2 0x9420a1c01f0062 0x50e0a18015004a)) (q (w 0x50c00a802505ed 0x2d345b1864e802b 0x1a43f340258472 0x5c46bf41438ca2) (w 0x12847508d8500e2 0x5462ba80e30bf6 0x320c11b80090b65 0x322c0b2847508d6))))) (q (q (q (q (w 0x27a430c80710676 0xa240a181510c2e 0x19443f3415f8ca2 0xba4145803c82cb) (w 0x3a0c7688159018e 0x541178401003e 0x39444c403d8986 0xf400c8d0b151e)) (q (w 0x180c4f486190d7a 0x29c1e1889f02ca 0x15d42cc85c1045e 0x5400f815f0ca2) (w 0xae01585a4807b 0x17e42fd809d1606 0x7c01e86510aea 0xa2c1d64171802a))) (q (q (w 0x1af407084c30fae 0x10040e980e71046 0x3864f486030036 0x27c66c810b011d) (w 0x2aa047c12d00d6 0x7c2c080c7004a 0x19e436a850f085e 0x130c4118015011a)) (q (w 0x227c070808f0d7a 0x180c30b89e90c32 0x57c01e801b02e2 0x10042ed8015003e) (w 0x5fc1b08a8e807b 0x2c0c05784f51afe 0x15d42fc85fb0942 0x2a3c27a408f8ca2)))) (q (q (q (w 0x11ac5d98237061e 0x27a430c80710676 0x23e3288289011e 0x365c36a850f07e5) (w 0x542e080a7011e 0xf400f86510aea 0x194400a8124811f 0x17ec581802b003e)) (q (w 0x5432885750bf2 0xf46ef801f011e 0xf606e82a28057 0x23e00f80e306ad) (w 0x10040478d4102a1 0x943d3408f803e 0x22fc01787f2804b 0x1ee441189b3004a))) (q (q (w 0x160404e808f005f 0x100401585db003e 0xbc168803e811f 0x16040348061022e) (w 0x1afc14885db003e 0x23c30186bd0986 0x39201fc4010056 0x67412682f10bde)) (q (w 0xbc2ba83fd0516 0x130c01f806d0202 0x180c35f86bd0522 0x176c00f8581011e) (w 0xbe200802b002a 0xbc00f819b04a1 0xfe0158401002a 0x3ad440e83730f9d))))))) (q (q (w 0xac017803f0f72 0xbe267837e8057 0x2dc01fc6990055 0x301c012408f803e) (w 0x7c2c088230f72 0xc8a012c02b0bb6 0x17f45d481c7184a 0xd5c33280270736)) (q (w 0x9e0348ad9059e 0x7c013808f0049 0x36c2448876804b 0xac013802507f6) (w 0x25803e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,817078208771333556521991839763),(1,17114734827),(2,734173611150237787),(3,121510263365723),(5,8854896575874998116434),(6,289955471955109021017374837743229751484489),(7,314474553374970559717624324121),(8,18611301549295666284192799434559701016),(10,905325788072452152),(14,128658363621468),(15,126456320434232),(16,224855228514332),(17,3800398605143628988438),(18,581896200885304183105841471544),(19,71032915257494353812578473),(21,8670807452901777817656),(22,3680006817038777231828257420580012773830000661),(23,1008922873152905307),(24,1058472919515455657),(25,139652943437915),(27,1143983032412889147),(29,70730277974230418609832026),(30,64080595580445067041792152),(31,9372004437619855269944),(32,68725986926624),(33,954868686602084443),(34,15704498285),(35,16107503721),(36,120),(37,72846304040963891619397801),(38,15033270363),(39,16108011625),(40,950366186285351064),(41,8892371085555731456169),(42,8191345279406614052954),(44,1044962119425261716),(45,409874300838060057),(47,77077728922108872080769224),(48,594282856382804851003082743961),(49,37783396483986387867541559),(50,7748506298356700758166),(51,905329640188616825),(52,1067480119575584937),(54,131957033337000),(57,123153624555542),(59,292764214429425684),(60,6107160601),(62,9408897950511386812585),(63,69824693067807),(64,38387859348752757573468184),(65,110513871986841),(66,17047617770),(68,139652204552276),(69,1144046259230711899),(70,119311240331416),(71,72846451470793042318794808),(73,8892402627246200119465),(74,1013430876733251746),(75,4464440858849830969364),(76,9372026976512806723675),(77,128654135631929),(80,1826943),(82,8892344063957363138713),(83,16175161470),(84,128657894572157),(86,66498779337645890473271386),(88,71032583247635570348114010),(89,1751961284318208030),(90,8264961083723387486299),(92,21104030014091880433114560680037785628),(93,1085496715363180634),(94,69519949999358571793154146),(95,102815008776282),(96,1058463024514826404),(97,12684599404),(98,123159866572952),(99,139653010604086),(100,1270068427407188026),(102,72846304036455342511464557),(103,71032693928100012605423706),(104,544992184660058153),(105,519972599490492816425648644186),(107,581899828658995303814259753050),(110,116558635663509),(111,72846303896841002398097498),(114,8781695141208057798856),(115,123159866671304),(116,72846451560878234374987866),(118,68010268698600098332475585),(119,15168348250),(120,129208120156250),(121,8265132254051983491268),(122,4686036006805034557485),(123,102266795655206),(124,698225990808482368784529850389),(125,123709353566298),(126,8892371098751280423105),(127,255039224765960712182598647826),(129,8892371081157080850568),(130,140203907621051),(132,71032767570948473843105882),(134,8892344065607301701785),(136,124),(137,34155032438498082710552601),(138,8892375605648972890270),(139,954879130821918810),(140,71032583247635570348015706),(143,596757829619409930791941292168),(144,713082479246378746993755521048),(145,824246153520554120),(147,72846340961487930923737264),(154,68010268680583499725652120),(155,11275214953),(156,38388006841633955075424284),(157,126457259958377),(158,68010194880092007959052441),(159,128657088553051),(160,30239321538585),(161,8892389116448324722857),(162,1058472918575931482),(163,116556622037083),(164,8117526771866264608916),(165,16107765865),(166,8892344074403931758745),(167,71939794188730202393526444),(171,309508586679025420711510655004),(177,38388006967746843095081005),(178,8892393622248183308457),(181,127008828219545),(182,508963939410108451),(183,123158188253248),(185,105564391546937),(187,8670811983992417714339),(193,8301994210402390737049),(196,72544072477968894795260057),(197,8670811988390464225443),(198,999914579554418778),(201,55312820688220437656838164),(203,72846451641951273199558825),(204,299615645461864744943402500137),(205,628944572872172126657656053929),(207,8670969629223379222618),(209,8892123369982295048344),(210,1058470719619694760),(211,1058472919582498986),(212,8892371093803075444872),(213,999920077112557658),(214,1058473471284469929),(215,95044101796695189452270383448132604604876645124612121),(217,139654083772507),(218,954865387798544475),(219,1144016572148727959),(221,314474553079750582100021198876),(223,596758434229893693994740179120),(224,215512802566190),(228,8892402629447102455981),(229,68727060734029),(231,508966138500759631),(234,112162736734356),(236,1013432525530710106),(240,102815948292244),(243,8265100722256313917593),(244,596759038729724007206220128425),(249,864783497633407033),(250,8265096191714154872856),(251,132506990543023),(252,140203236532417),(254,8707921675709484089434),(257,213863535304795),(258,8892371081156140965997),(259,4787230566592869182745652837703770),(261,628944572872172126657656053918),(263,8892393622248183570633),(264,1144040763485208744),(265,69825095720985),(267,68727060783181),(269,9408924974859943420073),(271,4169450606599632068655),(273,8892344068356080738440),(274,38388006954238243504930907),(276,17047617766),(281,15704498268),(282,8301994215352139350172),(287,11275305000),(288,16108069098),(292,131957301805228),(296,1080969476168925309),(299,1008922873153028187),(301,1058449279075852442),(303,14227652630),(304,131957099831388),(306,1085489019989917823),(309,15435964521),(311,105563317805113),(316,1148541063168213117),(317,130307833036972),(318,864795044787617948),(320,1008922873287106644),(321,1008927826794610844),(322,13422788680),(323,126458871218267),(324,14295916634),(325,14161297498),(326,129206375243866),(329,15033401440),(330,15436054630),(336,2804193363119000879132),(337,918840438198337684),(339,129207851720892),(340,117110606168221),(341,16107143280),(344,10201563160),(346,12885917760),(349,129206240960602),(350,129206509461594),(351,12214829110),(352,8855509141299683492042),(353,15906717853),(354,112712828297402),(362,15705284733),(363,123709890928730),(367,123709890863194),(370,16108044397),(378,5152301559452820730683103545573400),(380,123709890469978),(381,1008922876978110518),(382,72846082535909922282905709),(383,123710025097306),(384,14228111443),(385,29017651170518961222033452),(386,112162736824474),(388,106115422822563),(389,1062978718233084067),(390,72544330885527007770771653),(392,123710024704090),(394,112713566543962),(395,116012101099610),(397,1144037464882528349),(399,995401083450245285),(401,100616656674968),(403,122609170866266),(405,17047396563),(406,123159530176595),(411,1148546562874048637),(412,16108069021),(413,121510330343514),(416,2292167328366598176369898273734683),(417,1144046261780840551),(420,8892371081156141301924),(421,995412079572910171),(422,51681409032217),(426,71032693928100012605497434),(427,117111680147625),(429,121510330736730),(431,596759038729742035899320328348),(433,18611301566632267184857340650411245592),(434,71939757254715705709002906),(435,72846451601410630216015962),(437,873801142919979098),(438,139654083764327),(442,9408924968810079133849),(443,128651249803349),(444,7890166852870213050042148180213786),(445,1008911882130530395),(446,17047486555),(451,70126220861258183398899848),(452,8670983146068233248858),(453,563012083211108397),(454,67707667889932365229047852),(456,21104029974469940420195047559049510942),(457,37782289553226330911752236),(459,126452360945758),(460,100065759158328),(462,999920077649428570),(464,999920077649821786),(466,990907380299677786),(467,1053955576127045723),(469,1053945679448416410),(472,9371810772940340797497),(473,990910679573143714),(475,68725181472797),(476,1008889885723689025),(478,128655746875517),(484,117111478624409),(486,8892393620046609875113),(488,129207784612002),(491,8855391987228580995096),(493,16118816505612925110376499542468296728),(495,105565331071033),(498,5503574038),(500,3800475174583698645014),(503,508960090381574223),(504,9371765736944067092537),(506,70729982713722604927254677),(509,1148547113099731137),(510,127558852468899),(511,72846340934455337573286041),(512,2089050),(513,1032282),(514,8301791525877895577748),(517,563011532180070424),(521,12550774953),(522,486447590541058127),(524,8892371081156141301923),(541,8892344074404334141530),(542,596755109130428877059203989594),(544,1058472919313989790),(545,123709890592858),(547,12953542804),(554,1058472919918264490),(562,8634067133876034289754),(567,71334925383005320374730953),(570,8670983145520021233754),(571,1062978720179544154),(573,123709353697433),(575,123153691803739),(579,1058457524406288474),(580,117112149713049),(582,596759038729742035897977897050),(583,1085498917339537591),(592,1071986469458436186),(595,8707921675709886980186),(596,8707921672961913077850),(597,117112149868713),(598,1044962121035882659),(599,1144042963649429600),(600,959373385875660949),(601,4132561623149070229532),(602,72846562340419668203036763),(604,117112149827753),(606,124259109626025),(607,990909029768831129),(611,20771155060631400763291955728577126424),(614,8264898019586386436153),(621,69826572509275),(622,14966907047),(635,8892402623947866644649),(638,1013428677710069917),(639,139651869835450),(640,127008828465340),(642,1085491219550183577),(643,38388006940714797420085278),(649,100065759346758),(650,4685909893919564898329),(662,1044962119760928937),(669,140202833862830),(670,1071986469458370723),(671,218257487749171),(673,140203504967873),(678,819750800968704165),(685,1085496715363328169),(705,4685981958108726353961),(709,37783064411064565773328466),(713,7822284278447064465472),(715,72846340961487381234901150),(716,1085496718316200105),(728,1058449279075770522),(744,4612194978517903695945),(747,131956428636255),(777,76773873942032803559751850),(781,1062978719843999914),(786,8892402627797768020144),(792,4021773055822746067002),(802,71032214168626262086713493),(824,314474552046665359977875750940),(826,8892344059559652171929),(827,68010268698602297288630432),(829,16108044415),(837,4169450608248966619183),(838,495455339820146730),(839,129206911778965),(844,2080859),(859,8892389100502520152220),(870,128657893859419),(878,1013430876397371487),(880,216059135492124),(883,220457182003228),(888,6174711828),(890,217708402933788),(892,4132561623149539852316),(893,131948912320607),(894,213860246470686),(895,2878034374362090684444),(898,3219749),(899,12953542820),(901,3252501),(905,3252517),(926,8523522127),(942,11275616404),(958,819747501359702073),(960,34155991619637124090069017),(992,213863535304734),(997,8389304397),(1003,127005875265688),(1059,864791195288543289),(1061,11342733460),(1064,215509513912350),(1065,3800349060048760324114),(1083,15772475602),(1084,127008828465301),(1101,132507192058014),(1102,1071985917487964323),(1103,13691789501),(1107,6912958543),(1113,1085473625686220960),(1114,8523620443),(1120,8523497551),(1122,1144036913784996014),(1125,8523751527),(1128,69825498570784),(1129,13825794206),(1132,1040481),(1134,8523669583),(1137,53332488708122),(1147,1071984270166999079),(1155,8892344075503443116185),(1169,213310356422684),(1178,130306356609221),(1190,6174711876),(1192,51682549882905),(1194,279805884750127966435708051464),(1205,1013427024885391496),(1206,69826572509278),(1207,51683153862681),(1213,1958015),(1236,1144036913785028782),(1241,1040415),(1249,139651869786294),(1250,69826169856094),(1253,68726725288027),(1258,1085498367650930864),(1264,8523620383),(1268,132507057873052),(1270,1013423178809458849),(1293,1071984270166769859),(1297,15772328131),(1298,15772303523),(1306,122607761555607),(1307,8338932739496235008195),(1312,100066833408057),(1313,4464440855001540362265),(1315,14295769245),(1331,76775644991607210157211760),(1338,109962438058089),(1346,131957099847791),(1349,31435871780643095672332324),(1373,131407411994782),(1381,4612194985665399988265),(1383,50583642480708),(1386,13624737989),(1388,13826007223),(1390,68727060570157),(1391,68727060521005),(1394,68725986779165),(1396,1747465382480584763),(1405,8523751471),(1409,13624737991),(1417,1085491219281576092),(1419,1040445327000658083),(1420,8892344074404938490016),(1426,4611978783192714027033),(1434,14295728281),(1448,69826572460111),(1449,5704753181),(1459,14832083004),(1463,68725584338964),(1464,68725584339004),(1472,1040475),(1479,10403119255),(1480,1062978720179380399),(1501,4132561623149070090268),(1512,13691756731),(1526,68726725288021),(1529,59927746248749),(1535,8523669551),(1537,562985691307679776),(1538,68725181521949),(1539,572025879736836155),(1541,69825901322313),(1542,68723839270941),(1553,3837197517698202148902),(1554,14295531673),(1556,54432000286740),(1564,17114448055),(1565,1044962122311065766),(1566,8855509136350269907053),(1586,68726725238869),(1587,864779649745617045),(1588,107212988154007),(1589,7600959387705820774551),(1600,123709890928812),(1607,15906218132),(1617,1085494517682479270),(1618,4021732516828828614684),(1619,126455112474729),(1638,8781708641010212880551),(1641,127005875314838),(1644,846771299221258388),(1645,8301994215350193037460),(1653,103912238227547),(1655,1085494518957400233),(1664,103365704229012),(1669,8892371081156141301896),(1671,103366643802266),(1680,123159530414173),(1682,15503868067),(1683,2080991),(1685,15033426015),(1687,123159530414188),(1688,2080992),(1690,15705358435),(1696,2081007),(1699,128658296529007),(1700,15705358463),(1701,17047568614),(1716,131957099831356),(1719,105564391481393),(1724,1144042963649233000),(1731,106663500767381),(1737,100065759666233),(1739,1008922877649961085),(1741,1062952877897916580),(1749,105565599539292),(1760,1085491219281748157),(1766,12617883817),(1788,1085495068377850032),(1814,139653682085982),(1815,117110941900953),(1818,8338770589565932830883),(1819,1040455773703495846),(1822,123159530414140),(1834,8633923006041897058458),(1864,1085491219281748151),(1870,8389304349),(1872,11476992165),(1887,13826007227),(1896,1013416031648350361),(1904,990909030104375449),(1906,1319069),(1911,8670987630974753603747),(1923,106663500783765),(1942,139654083698785),(1959,554663635604325655115828756628),(1965,481942341645951023),(1969,153824911901540238392472745097629421240338),(1983,481941790480883767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x202a01bc0370365 0xdc1fd87f30016 0x160401284390f72 0x2e047801f0056) (w 0x96047808b0055 0x333416083d501e5 0x17c2ce80e5061a 0x15d4012866307f6)) (q (w 0x54005806d003e 0x180c12b4037811e 0xdc01283fb00be 0x54047800b00da) (w 0x2e015801f0aea 0x942012c003007d 0x7c0058575097a 0x333443b4037804a))) (q (q (w 0xdc036859d01ca 0x198c0128575002a 0x133c3f9803f003e 0x2e015800b1b56) (w 0x40c685816101ed 0x9600a8019003e 0x1f843c481930ee1 0x914123815300ae)) (q (w 0xde24781e88057 0x1afc1488b350049 0xaa012c00b008a 0x2cd41cc402b966a) (w 0x1afc3dc82910056 0x9400a800b008a 0xfe4e18386804b 0x19d445980190256)))) (q (q (q (w 0x10f400c803e80bf 0x8cc2618d210cea 0x5435f82910a5a 0x1704012800b008a) (w 0x30c02f403f803e 0x17e00f85c1002a 0x40c56c83ff0031 0x8bc01f825700be)) (q (w 0x11400a801f0b82 0x2b6201fc0250016 0x3a4402fc0ed05fe 0x3b40358b128117) (w 0xe40858311013e 0x4cc113822d0876 0x22c1cc808f9da2 0x74261801b1a42))) (q (q (w 0x11435f8291003e 0x54005803f0f72 0x564118b81004a 0x5400ec00b0779) (w 0x540058084802b 0x96034821a802b 0x7c01fc1f908fd 0x54200800b008a)) (q (w 0x10c409c400b803a 0x2e0058110802b 0x763c382670f3d 0x1e2200fc2890421) (w 0x1ee2045c77104e2 0x1af435f83030532 0x151c2278357075e 0x13da04ec22f05fa))))) (q (q (q (q (w 0x130c02f409f92f6 0x3a4404e809f0d7a 0x34c4411822f05fa 0x3dfc41a405f8d32) (w 0x20b43e287ad0602 0xbb40fb89e90daa 0x1094076850f0622 0x19d415c889f05be)) (q (w 0x17c69880670a0a 0x270c10689ec813b 0x364a04fc89f1166 0x1a6402f800b013a) (w 0x27617f81d880bf 0x158c16f810d0885 0x3a4409982cf013a 0x17c698808b0157))) (q (q (w 0x370407640af8016 0x8b404e8443011e 0x1b52047c505044e 0x227c13284250dba) (w 0x6c05bc08f1da2 0x1df41f880670266 0x17c698800b015e 0x186c750824c815f)) (q (w 0xd2c0d28ad900d6 0x36e2828007113e 0xf1c368862d029d 0xb3c301809b01b6) (w 0x2c0a38505000e 0x53409989070a1e 0x34c402f88230a0a 0x14940404007815e)))) (q (q (q (w 0x208c20587f50fba 0x302c3ee40818cf2 0x20206dc40b0fea 0x2bc0488505000e) (w 0x2a003cd31049e 0x1e003805f0116 0x244033850501b5 0x2bc003877d07e2)) (q (w 0x19e40058d3100be 0x2b401440078222 0x3094162831f02ba 0x17e25c81e7166a) (w 0x206003800b04de 0x365a056c26f0015 0x20604080af800e 0x36e4058ceb1669))) (q (q (w 0x20400380e1815a 0x5ba040c111015e 0xec400580af899a 0x20600580070102) (w 0x38e15a826d047d 0x56411a822b0345 0x11f41d984fd02f2 0x9ba079c4b908f6)) (q (w 0x204003800b08f6 0x151c4d9836281ef 0x2ffc3f987e10e7a 0x29409d88191046) (w 0x63c04086790122 0x20600380ad01ee 0x109c2af80331351 0xa409e8289025e)))))) (q (q (q (q (q (w 0xb140f6831f19b6 0x1bc59a8c250902 0x29613687848067 0x1c04081730015) (w 0x2041ef800a8103 0x1a401b4007800e 0xde0c08ad91946 0x2c5c35b809b0d7d)) (q (w 0x30943ae82911d42 0x2b64168806f166a 0xdc0458037148e 0xde003800b0222) (w 0x123c0498ca3024d 0x604677822f15b2 0x102c3f940818b82 0x44404dc6790127))) (q (q (w 0xdc69880910156 0x1c00580810116 0x4540b58c6a806f 0x334c27f8c3b0216) (w 0x14e2e080530302 0x1c02980af0761 0x166a040c00b006e 0x28c783834f12f6)) (q (w 0x165c1fe8129010e 0x2ae0b585bf0916 0x27a40c284a11e0d 0x21c091825d080a) (w 0xef4328820b0252 0xec4055801b0136 0x7cc01980e30122 0xdc00380530102)))) (q (q (q (w 0x5ec20c40338016 0xafc13482b0806f 0x8fc13382be80a7 0x2c0198d928103) (w 0x2cd2043c03300ce 0x50c055c0450186 0x6da056c0070222 0x1ac09680a3035a)) (q (w 0x1ae2e0816513d2 0x8bc34b89c30851 0x41c34c81aa8147 0x5fc17680e5021e) (w 0x57478383490aee 0xb0c13d82a30506 0x1ac01b85c10146 0xcc04380ad01ce))) (q (q (w 0x17044ea406b800e 0x1ae0358007045e 0x1aa043c2911c79 0xcc6c9882312f6) (w 0x43c076406b8016 0x10944ea8df91136 0x20c2828675113e 0x12a051c22f0b82)) (q (w 0x2c62056c2050186 0x1a41ea812b011a 0x1a6c34e889b013e 0x14c05680190446) (w 0x1704117806b0146 0x1e01980070016 0x2c00e88d907e1 0x2da029c0070066))))) (q (q (q (q (w 0xfc404080910136 0x14c28281330036 0x2c003877d00ce 0x2c01983df0066) (w 0x632019c229000f 0xaf417c82df007a 0x11ec6c9403d88ea 0x442029cd310016)) (q (w 0x361c12382910d7e 0x9c1918c6905ca 0x334c698800708f6 0x1bf2013c03305a2) (w 0x208c40e8afb1366 0x2441398731000e 0x93c0c782ef0016 0x19ea035cad907b2))) (q (q (w 0x143c40e8c07007a 0x1443dc8ad90daa 0xb446698c690302 0xcc00380271a62) (w 0x14c088882300d6 0xedc37081c0804f 0x2b7c57d87f30396 0x1c3dc8823103a)) (q (w 0x9e01380338222 0x227c0a4869906b5 0x7a029c06f166a 0x7e00380270132) (w 0x6ea035c6fb0da9 0x27840358afb15be 0x1643dc801d15ca 0x208c036806f003e)))) (q (q (q (w 0x1c013800b00a6 0xd0c02c8294803b 0x1b4037801d0102 0x1c013800b00a6) (w 0x74099896a803b 0x22c01380530036 0x7601980270016 0x208c17a80e100bd)) (q (w 0x24400e847b0792 0xef200fc033049e 0x624088801d0336 0xf7c00e8007003e) (w 0x74137800b003a 0x2943e440078016 0x740038172803f 0x7616980078016))) (q (q (w 0xa1a013c02f04c1 0x1c200808308f6 0xce00e800b1b26 0x20442eb84c9098d) (w 0x14e00384010f4e 0x14c40585110ba1 0x1c20087b90fc2 0x144403a800c80a7)) (q (w 0xaac142829300e6 0x122423d814b00a6 0x1004048808300de 0xcc012801d05de) (w 0x740058d93000e 0x44419b8006801b 0x34003800306ea 0x15b41f78378804b))))))) (q (q (q (q (q (q (w 0x1f840da834115d2 0x184440588190f42 0x95c3f985db0c1e 0x20743dc802f004e) (w 0x982013c0070802 0x9c3f984cf0a86 0x3400e80070802 0xf6a013c083004a)) (q (w 0x1f8420685d1076e 0x1fcc30786111016 0x1ee401783d704ae 0x9c0fc80070802) (w 0x24400682ef000e 0x364c0888083004a 0x2902006c00b003a 0x34003800b05a6))) (q (q (w 0x10041bd8110801b 0x100200ec00d000e 0x1c00e847b0086 0x1a00ec111001a) (w 0x19da012c00d04f2 0x94240813d0a76 0x9f41718c391dca 0x2cd43ae815b063e)) (q (w 0x38c003806f184a 0x74005800d108e 0x7c2678daa804b 0x2c00e80e3004a) (w 0x9bc00680070802 0xd9a003c00b001a 0x208c14586d50a1e 0x1c15280bb0b62)))) (q (q (q (w 0x19e4054840b0017 0xb34088800d8fe6 0x38bc15280910cea 0xb1c033401d800e) (w 0x1a64047401f800e 0x7c00d800d1da2 0xb3471782a50122 0x360888007003a)) (q (w 0x6e69080df0d79 0x129a00ec8b5014d 0x4200fc2a500c2 0x20641a28bff1196) (w 0x10c441188c11366 0x63c048801f0fc2 0x34c42a3814b0fe6 0x20c00680071c5e))) (q (q (w 0x2a141c5881c8023 0x35a427184e10542 0x4400fc8230466 0x38bc3f982ef04ea) (w 0x34041814b000e 0xe4c3088c648023 0x9d422887e10652 0x962678433000e)) (q (w 0xbbc048801107ae 0x20c0038e2f0fe6 0x44400382cd001a 0x129c2c188188023) (w 0x23dc40c40278c06 0x3d461181a50c5a 0x1afc15081cd1596 0x1b41528275004e))))) (q (q (q (q (w 0x72c3c48267008e 0x1e840338823103a 0x4416387f309c6 0xbbc0038e2f001a) (w 0x2a141c582a0804f 0x9d427180271ad2 0x20740e58823008e 0x3471782ef0fe6)) (q (w 0x2f2013c011000e 0x329425380d51852 0x1b0435e82330c06 0x208c40e81cb004e) (w 0x38bc17782750fe6 0x1c163800d008e 0x943f940118022 0xb1c033801107ae))) (q (q (w 0x1c71782ef0122 0x1c1668111001a 0xe4287819e801b 0x1c05d82db0daa) (w 0x2f4430b84a88023 0x960e285b10afa 0xaec2f980650919 0xcc41b540278bee)) (q (w 0x3a41ad846b08ca 0x122459a884b17a2 0xb64008402f80de 0x5640c54011800e) (w 0x1c008828b0067 0x1c01788230152 0x10e02286be805f 0x2cd41488bd101d2)))) (q (q (q (w 0x9a029c0070912 0x1b4c0c6810b0c5a 0xa3c68788c505d6 0x1c05d828b010e) (w 0x9605d8024804f 0x2a402cc007004e 0xbc029882300bf 0xa34182402f801a)) (q (w 0x14e14583a5019e 0x18605d80250886 0xa7428340678ab6 0x1f3c035c81b1366) (w 0x206c29787c080db 0x138449180738daa 0xa7c14e82330fe6 0x3403ac7cf0d7e))) (q (q (w 0x1c033804508f6 0xbe088802f1046 0x19e4040c0910125 0x24406d80928107) (w 0x20a043c02f0cf2 0x444017808708f6 0x56c1b581e0805f 0xd6c197802903aa)) (q (w 0x121477084690676 0xa2a041c06f0512 0x1c043c011004a 0x20c047c0a90117) (w 0xb6c2cb4099800e 0x1145f684ae8137 0x34ba04fc7f300b2 0x20c04c809f019a)))))) (q (q (q (q (q (w 0x266006802f000e 0xa445e88b67097d 0x26a051c007166a 0x20204dc5bf02d6) (w 0x208c04c86790146 0xa4401280428133 0x1bc0038b350eba 0x208a052c02f0147)) (q (w 0x208c02f80a5011e 0xc2a02fc00d014a 0x180c022846b15aa 0x1b0435f832b0986) (w 0x2cd43ae8ea10522 0xbc04c806f184a 0x19e4048805f0126 0x23e145835480bf))) (q (q (w 0xe241474093804a 0x2ec01280528133 0x2962618d4900a7 0x1c26180931a91) (w 0x21e0438232815b 0x26c4118007015a 0x1a04dc00700be 0x26402940a5814a)) (q (w 0x8cc14880998176 0x1c05280ad8d82 0xa7403f8506814b 0x1fcc3e787a11036) (w 0x14c02286bf001a 0x83a057c0070986 0x2bc35e82330c06 0x208c0038083014a)))) (q (q (q (w 0x60a041c05f0136 0x309459a81ed055e 0x19e400380810137 0x1a041c08300be) (w 0x11403a4087810e 0x1c04384c30126 0x17c00680a31046 0xc2c0214075805e)) (q (w 0x32042368ad507a6 0x3a840f6829117a2 0x12046128b350eba 0x204021c00700de) (w 0x17c017867900ea 0x2e0407d402f8106 0x2b203ac05f1046 0x19e40408007015e))) (q (q (w 0x208c03a802f00be 0xc055402f8222 0x10040228257005e 0x414088802f0006) (w 0x422017c02f000e 0xed4373405f8afa 0x32c38d81dd093e 0x32436085110872)) (q (w 0x9d426489cb11c6 0x34c203ac80b000e 0x17203ac0750802 0x1bd43a3870b0002) (w 0x24422980d50042 0x180c0fe82e48003 0x184400086c080bb 0x176c04883d70c1e))))) (q (q (q (q (w 0x1fcc267843305ca 0xcc0474001805e 0x2f4402b8d008103 0x130c16f84430de2) (w 0x20603a80070102 0x208c29283970815 0xb74041c7f30122 0x11ec3f982e50102)) (q (w 0x2060178075000e 0x1b9c05987210241 0x1fc3698bf31246 0x98c60686d50f96) (w 0x2443d088230f9e 0x11ec3f98547001a 0x102a03fc08100ea 0x18c40c40878122))) (q (q (w 0x100404387cf0f42 0x11ec3f9808100fe 0x19c2031c075001a 0x26cc40e861115f6) (w 0x208c21887cf180a 0xbc20080fb0fe6 0x1d7203fc075001a 0x1bc368862d0a7a)) (q (w 0x1c41180830a4a 0x18c01782e50c06 0x26c021406f80fe 0x552021c075000e) (w 0x64411d86ed0e0a 0x25540b481990026 0x20643c4843901a2 0x18446b787cf0f42)))) (q (q (q (w 0xbc0488847103a 0xb7403f8063001a 0x13a009c00700de 0xbc40e4063805e) (w 0x1fe57d815680df 0x2d4c3e7873d1366 0x18c0e580130d7e 0x1fcc040c403001a)) (q (w 0x20e037807508f6 0x4e0318013028d 0x10c041807508f6 0x1fcc040806e80c7) (w 0x18c009408180c6 0x2bec00a40138102 0x1d407d87f280c7 0x1fc00687ce8103))) (q (q (w 0x1cf45a981cb1366 0x1bc04084030d7e 0x1f3c602806280ff 0x10043f988230c22) (w 0x1fc03a80fb001a 0x11ec021400d80de 0x14f41e8404380ea 0x32031c5750cc6)) (q (w 0x18c000406f9702 0x1bc30182e51046 0x34003802f0026 0x4440068043028e) (w 0x1c419d8f4e8003 0x2ec5e883570052 0x4033855b01d2 0x2074006c289000e)))))))) (q (q (q (q (q (q (q (w 0x1a3c2234013808a 0x114017c0070612 0x202c64080f28087 0x1494605858b0fc2) (w 0x156c2ed88230872 0x1be0098045000e 0x3fa03acb811059 0x149c0118479047a)) (q (w 0x25bc03d84390a46 0x1bc5c087ad0ef6 0x4e009800100ea 0x4009804304dd) (w 0xc40e4013903a 0x5da009c0450026 0xb5c067811902b2 0x25b440582890a1e))) (q (q (w 0x1c4118f2d09b6 0x10e40c8679008a 0x1a037c2cd000d 0x854592407585ba) (w 0x8ec11e8f6310a6 0x1ec1f483470046 0x1f3c03a87a10a26 0x1e4453806f04de)) (q (w 0x206402184010872 0x4c30786110ee2 0x351c11240138002 0x8e69a88231036) (w 0xc541d0850f1c59 0x84c3d0404386b6 0x1d63b8806f9046 0x10c02682351af1)))) (q (q (q (w 0x291c20983570026 0xa9422384b10956 0x1c166802f000e 0x34c41b580d6805f) (w 0x1c1448a23144a 0x105c63385628087 0xc841ac8035146e 0x12c40148331073e)) (q (w 0x91c153809500e2 0x1c25c80331b9a 0x1324405806f0002 0x1afc26182910086) (w 0x4c00087710d7a 0x1bfa01acd4b005e 0x1e456e821f114e 0x1dc440e88190f9e))) (q (q (w 0xc35e84d309aa 0x100401780130002 0x3d6c3d04043806a 0x1e4453829d0dfe) (w 0x1dc440c87cf1036 0x1af426984d50d7e 0x4003804305ba 0xd4200802f0026)) (q (w 0x7741df83928027 0x1c13a86c108a2 0x6fa017c433099e 0x8bc75f813113d2) (w 0x351c34640359166 0x74440c88231036 0xbc35e40438542 0xf475f402f899e))))) (q (q (q (q (w 0xbc08b8d31013a 0x400987f305de 0x10a01ec0070592 0x1afc11984e309c2) (w 0xf4022800704ea 0xf600982ef0fe6 0x208a021c0271045 0x4c00081170022)) (q (w 0x11445dd86bc80df 0x133c5b88c05053a 0x10a03fc7cf0872 0x1fc033802500de) (w 0x176c00386790fe6 0x202a021c03d0026 0xa2c26184d906aa 0x2072019c0070066))) (q (q (w 0x208c0ee801515f6 0x1fcc74e86bd0d82 0x1aec089881c802b 0x2062037c0010ee2) (w 0x1bd412a853f068e 0x1f3c03786bf053a 0x1e8403d825f07ca 0x5426784e10066)) (q (w 0x9bc3f984311d3a 0x4c00080430ee2 0x1fca019cd4b007a 0xc1c016403d8026) (w 0x1b9c3a3871b01f2 0x2dbc35e83bf0042 0x1b04228829f053a 0x133c0038275005e)))) (q (q (q (w 0x176c01e80218866 0x1002016c0330802 0x4c019802d027e 0x2d429288168027) (w 0x3a84060402d8002 0x3a405d8bd1051e 0x4c34c80338512 0xa043ff403d800e)) (q (w 0x843f940438042 0xf4008809e80df 0xab412d40119046 0x1dec0b4814080f7) (w 0x1b540638795105a 0xd9c163850f013a 0xa2c00080130592 0x4203fc007004a))) (q (q (w 0x1fc00380250516 0x14c03d84428023 0x1bc00380bb0022 0xe42008c5db007a) (w 0x2bec413403d8082 0x300c468803d17fe 0x202c411811d13c2 0x1063e780010ee2)) (q (w 0x3bc0608ea100bd 0x6ba029c289054a 0x20741b6821d02c6 0x151c02fc8dd0f12) (w 0x14c3e781f30082 0x4c0008771000e 0x14e41188190022 0xc5c369862d1139)))))) (q (q (q (q (q (w 0x130c067828b0b62 0x1c16482a5002a 0x208c00880531a62 0x2b7400780b8802b) (w 0x3a7402f88270f16 0x208c00087710026 0x7cc3e780410a8e 0x4c02987f3002a)) (q (w 0x3e34c80010022 0x206c6a380d31389 0x34d402288191046 0x2a2008c00f0512) (w 0x208c00880a5001e 0x3c02280228023 0x308a007c2290022 0x1e2440c87a102d2))) (q (q (w 0x135426982750542 0x1df435f84010d7a 0x4003800f05ba 0x2142008c0450026) (w 0x15c545841500ee 0x1e2440c881b0f42 0x1b8412381530ee2 0x34d4008829d048a)) (q (w 0x100435e84d509a6 0xb743be86bf0522 0x1140098001000e 0x3a008c00f0006) (w 0x1e0200ac007059a 0x5b40b3871302aa 0x229c59286ff0dea 0x35bc56e821700f2)))) (q (q (q (w 0x1e2440c87cf103a 0x4400784010ee2 0x4c000801503e6 0x111c038835e801f) (w 0x1c422340119d7e 0x15d4328801113d2 0xf32008c007001e 0x4e00382a500d2)) (q (w 0x1dc43c480970fc1 0x118412540158f42 0x10741a8854d070a 0x8e2df8ca30352) (w 0x8c0628d2700a9 0xa941638ebf0592 0x8cc2618017000e 0x4400780130002))) (q (q (w 0x400a402386fa 0xe84164809c802b 0x5402b846b15aa 0x5626180070512) (w 0x54020c00100e9 0x8c07e802b0466 0xa9400780110026 0x10c0054011800e)) (q (w 0x222005c5db0022 0x72400580610042 0x1c2ed85750ca2 0x234a005c00f0022) (w 0x15dc50d859d06a6 0x395405f836b1136 0xbc27082a1039a 0x9d42e087f3006e))))) (q (q (q (q (w 0x36400382a505de 0x3c02286bf0466 0x4400580a88027 0x1e2452187e0802b) (w 0x75c0ed811f0ee2 0x10f43f984e10542 0xbbc0038275002a 0x1afc11980d90986)) (q (w 0x4c00b800f008a 0x2e00080110016 0x44005802f0fe5 0x34019400b85de) (w 0x2e04053400d800e 0x6a425a4011801a 0x724640847d012a 0x162009c5750ca2))) (q (q (w 0x29c2cc800700ce 0x2c037800f002b 0x9a010c0110bb6 0x33435e831b0116) (w 0x724005802500c2 0x4400385750ca2 0x440378021001e 0xdac01d40118bb6)) (q (w 0x1aa469288790aee 0x1af426180218512 0x1c0078011008a 0x248c101881a8047) (w 0x36441187cf053a 0x1af401184d30d7e 0x8e00880450016 0x208c022806b0d7d)))) (q (q (q (w 0x8c3f9800b0f9e 0x284058400b8022 0x3a008c0070592 0x1f5c1e8402381e2) (w 0x104012c5750002 0x2f42011c00f0046 0x84354850106b6 0x2c04240278512)) (q (w 0x1a011c0230057 0x25443b74033858e 0x33c196850f05f6 0x1af426184d90162) (w 0x416484a70c06 0x45c00f803b800e 0xbbc3f982c7005e 0x3c011800704ea))) (q (q (w 0x95a00fc00b0002 0xfb461e818d026a 0x2aec71b808d1606 0x2e3c2ba80310882) (w 0x31a402882d90072 0x1c0008cd305b6 0xeac126402f8302 0x361c0178d690522)) (q (w 0xc8c5c782db18d2 0xbe000800719a6 0x15d40ac817b1ddd 0x130c0678d208073) (w 0xaec03282828083 0x6340858443051a 0x184c08781bd0232 0x2fc02086c10522))))))) (q (q (q (q (q (q (w 0xbc301805d1722 0xa2c00f800b0046 0x10e003800f0072 0x14617d834d03e9) (w 0x70c68783270c01 0x164c55d8051019e 0x130c08c850f021e 0x10c35f86bd0522)) (q (w 0x400f802f0516 0xe42ba800b0046 0x176c0378007001e 0x7e00580850046) (w 0x16c418b84551d7d 0xbe152828b038a 0xbc01d80110ffd 0x180c35e84c30066))) (q (q (w 0x1c0078023094e 0x1c0a2800e8023 0xa345e885b08087 0x348402082070516) (w 0x121a020c6030986 0x46466c818d01d6 0x43c2d881bd0516 0x10436082910c26)) (q (w 0x1745c88477017e 0x3c2ba80070c06 0x4400580230086 0x323c124401f803e) (w 0xe8406e8b91051a 0x1c000839d0162 0x343c19381a68083 0x164c02880cf0386)))) (q (q (q (w 0x1c00080410a1e 0x191412340418986 0x1af414880410516 0x44021801f0d7e) (w 0x3c011800b000e 0x8c2ed806f0002 0xb2c08f400b8056 0xc08286cc8023)) (q (w 0x2c2008007003f 0xd9417080048047 0x18c33183d10672 0x1002002c4010aea) (w 0x8c0028045007e 0xae003800b001e 0x73c14e868b0dfd 0x20743e780790872))) (q (q (w 0x35a406c87711036 0x401586bd09a6 0x3c0118005008a 0x3e0058401000e) (w 0x2c20085db00dd 0x1004007813f001e 0xd2005c1110016 0xab404c400f854a)) (q (w 0x10cc02d402380c2 0xd61df8ca48057 0x278401e811b0375 0x2bec56e838d16a2) (w 0xf60008a6702de 0x2c02786990019 0x7c200403f9a96 0x13c003803f003f))))) (q (q (q (q (w 0xefc318403f8016 0x34844a686c10d7a 0x13c0038275001e 0x44401f87f3194e) (w 0x2a2007c2ef0016 0x1892020c111007e 0x169c00780411a82 0x329c027822f0276)) (q (w 0x3e00382cd0016 0x7743e58e9d0df1 0x8cc36086bd0bb6 0xfc3f9826b1a42) (w 0x12ca020c1110016 0x2b3c5b88c650056 0x176c01184cf0816 0x1b435f4023800e))) (q (q (w 0x10401180450057 0x1fcc135804f1046 0x3c0058111007e 0x10040018376801f) (w 0x44401f87f3001e 0x9a001c00b009e 0x1a640018007001a 0x9e0008770801f)) (q (w 0x91a01fc03b0005 0xa94000870707ea 0x3c00d4041800e 0x1c15280030096) (w 0xb645a802c8037 0x6c2678233014e 0x3c3f982a50096 0x6e0038003058e)))) (q (q (q (w 0x28d426e832100c9 0xa3c4f489350be6 0x15d405d816506ce 0x342c01b82c7054a) (w 0x45c00380030032 0x202a00cc0410002 0xc0038197003a 0x6c00c84cf0466)) (q (w 0xa00cc00f0fe6 0x5600c800f002a 0xa7449180731045 0x8cc35f84e109c6) (w 0x5402287cf0fe6 0x202a00ac019001e 0x1fcc01385150046 0x3c33c80a70f9e))) (q (q (w 0x5409f80150032 0x3e003801f001e 0x5634c80f10005 0x66001828b0075) (w 0x1af456780d50069 0x645b784cf16e2 0x66003827505de 0x5743018d9b0c25)) (q (w 0x110c35e8bd1037a 0x143c08c84c305be 0x3c145803d0daa 0xc01880070072) (w 0x1fcc00c88231702 0x1c01c8031002a 0x3c005814b0006 0x540078084802b)))))) (q (q (q (q (w 0xe9c2378028802b 0x5ec2568e350552 0x254004857902b2 0x1af414884c3009a) (w 0x1402282411ad2 0xc00384010b4e 0x3c005814b002a 0xc03e8006800b)) (q (w 0x143f984cf0466 0x1004007800b0296 0x4c0164005802a 0x5c0038025001a) (w 0x29d400188230002 0x26002800b008e 0x8c016802f007d 0x1c41181370066))) (q (q (w 0x243f98003008e 0xee2006c0050016 0x8c0b78d211a56 0x400487f3001a) (w 0x2c4118137008e 0x8416a8009800a 0x1a640048003000e 0x2fb4008880a801b)) (q (w 0x29d40238017000e 0x40018009008a 0x14005800d0fe6 0x11400687f30056) (w 0x11c00f88230012 0x444002800b000e 0x92 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u31 := (R u95 Z1534 95)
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
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4132,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u95 (R u71 Z1144 71) 95),Z2011,(R Z2752 u125 125)⟩,⟨(R Z495 u3 3),(R (R (R Z1450 u31 31) u61 61) u157 157),Z2262,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u95 (R u71 Z720 71) 95),Z1627,Z2371,Z3385⟩,⟨Z933,Z1846,Z2594,Z4035⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4151 u50 50) u114 114),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1193,Z2048,Z2794⟩,⟨Z575,(R Z1502 u26 26),(R (R Z2299 u61 61) u173 173),(R u57 Z2927 57)⟩,⟨(R Z761 u8 8),Z1687,Z2392,Z3472⟩,⟨Z993,Z1886,(R Z2644 u123 123),(R (R Z4070 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z376 1),(R u57 Z1235 57),(R u57 Z2083 57),Z2817⟩,⟨Z625,(R u90 Z1525 90),(R Z2328 u125 125),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z804 1),Z1749,(R Z2430 u107 107),Z3651⟩,⟨Z1043,(R u6 Z1925 6),Z2680,Z4087⟩⟩,⟨⟨(R u90 Z450 90),Z1381,Z2158,Z2841⟩,⟨(R u70 Z668 70),(R u95 Z1576 95),Z2346,Z3320⟩,⟨Z898,(R (R Z1820 u44 44) u164 164),(R Z2484 u128 128),Z3868⟩,⟨(R u70 Z1089 70),(R u7 Z1971 7),Z2710,(R (R Z4106 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4139,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u95 (R u71 Z1153 71) 95),Z2023,Z2757⟩,⟨Z512,(R u95 Z1456 95),Z2266,Z2886⟩,⟨(R u71 Z727 71),(R u1 Z1649 1),Z2379,Z3412⟩,⟨(R Z945 u67 67),Z1850,(R (R Z2616 u59 59) u179 179),(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4155,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1200,(R Z2059 u72 72),(R Z2804 u114 114)⟩,⟨(R Z579 u92 92),Z1510,Z2304,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨Z772,Z1704,Z2396,Z3505⟩,⟨(R Z1002 u92 92),(R Z1900 u69 69),Z2652,Z4074⟩⟩,⟨⟨(R u65 Z396 65),(R (R (R u90 (R Z1319 u89 89) 90) u92 92) u122 122),(R u121 Z2107 121),Z2821⟩,⟨(R u6 Z635 6),(R u95 Z1562 95),Z2332,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z828 65),(R u43 Z1763 43),Z2437,Z3689⟩,⟨(R Z1053 u69 69),(R u70 Z1941 70),Z2690,Z4091⟩⟩,⟨⟨(R u90 Z457 90),Z1385,(R Z2167 u122 122),Z2846⟩,⟨(R u70 Z676 70),(R u95 Z1584 95),Z2357,Z3328⟩,⟨Z907,Z1826,Z2488,Z4019⟩,⟨(R u70 Z1097 70),(R u7 Z1978 7),(R (R Z2724 u61 61) u181 181),Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4143,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1168,(R Z2034 u8 8),Z2768⟩,⟨Z527,Z1481,(R Z2270 u107 107),Z2898⟩,⟨Z739,(R u65 Z1673 65),(R u43 Z2383 43),Z3420⟩,⟨(R Z973 u148 148),Z1866,Z2624,Z4045⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4159,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1210 u72 72),(R u57 (R u43 Z2067 43) 57),Z2808⟩,⟨Z599,(R u90 Z1514 90),Z2311,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨Z781,Z1724,Z2406,Z3581⟩,⟨Z1019,(R u6 Z1912 6),Z2656,Z4078⟩⟩,⟨⟨(R u65 Z409 65),Z1336,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2833⟩,⟨(R u6 Z647 6),(R u95 Z1566 95),Z2336,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z840 u89 89),Z1778,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u6 Z1065 6),(R u70 Z1949 70),(R Z2694 u114 114),Z4096⟩⟩,⟨⟨(R u90 Z466 90),Z1395,(R u43 Z2185 43),Z2855⟩,⟨Z686,Z1601,Z2361,Z3372⟩,⟨Z916,Z1832,(R u57 Z2505 57),(R (R Z4025 u50 50) u114 114)⟩,⟨(R u70 Z1103 70),(R u71 Z1994 71),Z2733,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4147 u50 50) u114 114),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1176,Z2040,Z2783⟩,⟨(R (R Z553 u44 44) u140 140),Z1490,(R Z2274 u107 107),(R Z2909 u128 128)⟩,⟨Z751,(R u65 Z1681 65),(R u43 Z2387 43),Z3445⟩,⟨Z978,Z1880,Z2639,Z4064⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4163,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1229 57),(R u57 (R u43 Z2076 43) 57),Z2812⟩,⟨Z613,(R u90 Z1519 90),(R Z2323 u125 125),Z3158⟩,⟨(R Z789 u72 72),(R (R Z1744 u66 66) u114 114),Z2416,Z3632⟩,⟨Z1035,(R u6 Z1920 6),Z2666,(R (R Z4083 u50 50) u114 114)⟩⟩,⟨⟨Z425,(R (R (R Z1347 u31 31) u59 59) u155 155),Z2150,Z2837⟩,⟨(R u6 Z653 6),(R u95 Z1571 95),Z2341,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u90 Z873 90),(R (R Z1797 u67 67) u107 107),Z2474,Z3823⟩,⟨(R u6 Z1073 6),Z1958,(R Z2699 u114 114),Z4100⟩⟩,⟨⟨(R u43 Z481 43),Z1434,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z2859⟩,⟨(R u7 Z701 7),(R (R Z1613 u64 64) u160 160),Z2366,Z3378⟩,⟨Z926,Z1839,(R u121 Z2529 121),Z4030⟩,⟨(R u7 Z1120 7),(R u71 Z2002 71),(R Z2747 u125 125),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4133 u50 50) u114 114),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1148 71),Z2016,Z2753⟩,⟨Z501,(R (R (R Z1451 u31 31) u61 61) u157 157),Z2263,(R (R Z2883 u64 64) u184 184)⟩,⟨(R u71 Z721 71),(R (R Z1639 u92 92) u128 128),Z2372,Z3386⟩,⟨Z937,Z1847,Z2610,Z4036⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z4152 u50 50) u114 114),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1194,Z2049,(R Z2800 u114 114)⟩,⟨(R Z576 u92 92),(R Z1506 u26 26),(R (R Z2300 u61 61) u173 173),(R u57 Z2928 57)⟩,⟨Z766,Z1693,(R u43 Z2393 43),Z3489⟩,⟨(R Z998 u92 92),Z1889,(R Z2645 u123 123),Z4071⟩⟩,⟨⟨(R u1 Z379 1),(R u90 Z1312 90),(R u121 Z2096 121),Z2818⟩,⟨(R Z627 u69 69),(R u90 Z1526 90),Z2329,Z3204⟩,⟨(R u1 Z808 1),(R u43 Z1751 43),(R Z2433 u107 107),Z3661⟩,⟨Z1045,(R u70 Z1935 70),Z2681,Z4088⟩⟩,⟨⟨Z451,Z1382,Z2161,Z2843⟩,⟨(R u70 Z670 70),(R u95 Z1578 95),Z2348,Z3321⟩,⟨Z900,(R (R Z1823 u44 44) u164 164),(R Z2485 u128 128),Z4015⟩,⟨(R u70 Z1091 70),(R u7 Z1973 7),Z2713,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4140 u50 50) u114 114),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1155 71),Z2025,Z2761⟩,⟨(R (R Z522 u67 67) u107 107),(R u95 Z1457 95),Z2267,Z2888⟩,⟨(R u95 (R u71 Z729 71) 95),(R u1 Z1650 1),Z2380,Z3413⟩,⟨(R Z947 u67 67),Z1851,(R (R Z2618 u59 59) u179 179),Z4042⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4156,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1202,(R Z2061 u72 72),(R Z2805 u114 114)⟩,⟨Z580,Z1511,Z2306,Z3052⟩,⟨Z775,(R (R Z1716 u2 2) u50 50),Z2398,Z3517⟩,⟨(R Z1003 u92 92),(R Z1901 u69 69),Z2653,Z4075⟩⟩,⟨⟨(R u65 Z399 65),(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u121 Z2109 121),Z2823⟩,⟨(R u6 Z641 6),(R u95 Z1563 95),Z2333,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u65 Z830 65),(R Z1769 u3 3),Z2444,Z3690⟩,⟨(R Z1054 u69 69),(R u70 Z1944 70),Z2691,Z4093⟩⟩,⟨⟨(R u90 Z459 90),Z1392,(R Z2168 u122 122),Z2847⟩,⟨(R u70 Z677 70),(R u95 Z1585 95),Z2358,Z3351⟩,⟨Z909,Z1827,(R u57 Z2499 57),Z4020⟩,⟨(R u70 Z1099 70),(R u71 Z1988 71),(R (R Z2725 u61 61) u181 181),Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4144,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1170,(R Z2035 u8 8),(R Z2776 u50 50)⟩,⟨Z532,Z1483,(R Z2271 u107 107),(R Z2906 u128 128)⟩,⟨Z745,(R u65 Z1675 65),Z2384,Z3425⟩,⟨(R Z975 u148 148),Z1869,Z2627,Z4046⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4160,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1212 u72 72),(R u57 Z2070 57),Z2809⟩,⟨(R Z601 u5 5),Z1516,Z2313,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z784,Z1730,Z2410,Z3602⟩,⟨Z1022,(R u6 Z1914 6),Z2657,Z4079⟩⟩,⟨⟨(R u65 Z412 65),(R (R (R Z1344 u31 31) u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2834⟩,⟨(R u6 Z648 6),(R u95 Z1567 95),Z2337,(R (R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64) u191 191)⟩,⟨Z845,Z1784,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3757⟩,⟨(R u6 Z1067 6),(R u70 Z1950 70),(R Z2695 u114 114),Z4097⟩⟩,⟨⟨(R Z469 u66 66),(R Z1396 u26 26),(R u43 Z2188 43),Z2856⟩,⟨(R u7 Z691 7),(R (R (R Z1609 u31 31) u64 64) u160 160),Z2362,Z3373⟩,⟨(R Z919 u3 3),Z1836,(R u57 Z2506 57),Z4026⟩,⟨Z1105,(R u71 Z1997 71),Z2736,(R (R Z4116 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4148 u50 50) u114 114),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1178,Z2042,Z2787⟩,⟨Z557,Z1491,Z2276,(R Z2910 u128 128)⟩,⟨Z755,(R u65 Z1682 65),(R u43 Z2388 43),Z3446⟩,⟨Z980,Z1881,(R Z2641 u123 123),Z4065⟩⟩,⟨⟨⟨Z368,Z4164,Z368,Z368⟩,(R u57 Z1231 57),(R u57 (R u43 Z2078 43) 57),Z2813⟩,⟨Z616,(R u90 Z1520 90),(R Z2325 u125 125),Z3178⟩,⟨(R Z790 u72 72),(R (R Z1745 u66 66) u114 114),Z2418,Z3641⟩,⟨Z1037,(R u6 Z1921 6),Z2667,Z4084⟩⟩,⟨⟨Z434,(R u95 Z1365 95),Z2152,Z2838⟩,⟨(R u70 Z661 70),(R u95 Z1572 95),Z2342,Z3317⟩,⟨(R u90 Z876 90),(R (R Z1798 u67 67) u107 107),Z2476,Z3824⟩,⟨(R u6 Z1074 6),(R u7 Z1965 7),Z2700,Z4101⟩⟩,⟨⟨(R u43 Z484 43),Z1436,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z2863⟩,⟨(R u7 Z704 7),(R u95 Z1615 95),Z2367,Z3380⟩,⟨Z928,Z1840,(R u121 Z2531 121),Z4031⟩,⟨(R u7 Z1129 7),(R u71 Z2003 71),(R Z2748 u125 125),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u95 (R u71 Z1150 71) 95),Z2019,Z2755⟩,⟨Z503,(R (R Z1453 u61 61) u157 157),Z2264,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u71 Z723 71),(R u1 Z1644 1),Z2374,Z3388⟩,⟨Z939,Z1848,Z2613,Z4037⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4153,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1196,Z2051,(R Z2801 u114 114)⟩,⟨(R Z577 u92 92),(R u90 Z1508 90),(R (R Z2301 u61 61) u173 173),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z769,Z1695,(R u43 Z2394 43),Z3491⟩,⟨(R Z999 u92 92),Z1892,(R Z2646 u123 123),Z4072⟩⟩,⟨⟨(R u1 Z382 1),(R (R (R u90 (R Z1317 u89 89) 90) u92 92) u122 122),(R u121 Z2098 121),Z2819⟩,⟨(R Z628 u69 69),Z1531,Z2330,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z821 65),(R u43 Z1754 43),(R Z2434 u107 107),Z3665⟩,⟨Z1048,(R u70 Z1938 70),Z2682,Z4089⟩⟩,⟨⟨(R u90 Z453 90),Z1383,(R Z2164 u122 122),Z2844⟩,⟨(R u70 Z673 70),(R u95 Z1579 95),Z2351,Z3323⟩,⟨Z903,(R (R Z1824 u44 44) u164 164),(R Z2486 u128 128),Z4017⟩,⟨(R u70 Z1093 70),(R u7 Z1976 7),(R (R Z2721 u61 61) u181 181),Z4108⟩⟩⟩,⟨⟨⟨⟨Z141,Z4141,Z141,Z141⟩,(R u95 (R u71 Z1156 71) 95),Z2028,Z2762⟩,⟨(R (R Z525 u67 67) u107 107),(R u95 Z1468 95),Z2268,Z2891⟩,⟨(R u71 Z730 71),(R u1 Z1656 1),Z2381,Z3415⟩,⟨(R Z950 u67 67),Z1852,(R (R Z2619 u59 59) u179 179),Z4043⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4157,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1204,(R Z2063 u72 72),Z2806⟩,⟨Z590,(R u90 Z1512 90),Z2307,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨Z777,Z1720,(R u43 Z2399 43),Z3524⟩,⟨Z1004,(R Z1904 u69 69),Z2654,Z4076⟩⟩,⟨⟨(R u65 Z403 65),(R (R (R u90 Z1321 90) u92 92) u122 122),(R Z2112 u107 107),Z2824⟩,⟨(R u6 Z642 6),(R u95 Z1564 95),Z2334,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z834 65),Z1773,Z2450,Z3696⟩,⟨Z1057,(R u70 Z1946 70),Z2692,Z4094⟩⟩,⟨⟨Z460,Z1393,(R Z2169 u122 122),Z2849⟩,⟨(R u70 Z679 70),(R u95 Z1586 95),Z2359,Z3352⟩,⟨Z911,Z1828,(R u57 Z2502 57),Z4021⟩,⟨(R u70 Z1100 70),(R u71 Z1991 71),(R (R Z2726 u61 61) u181 181),Z4112⟩⟩⟩,⟨⟨⟨⟨Z187,Z4145,Z187,Z187⟩,Z1172,Z2038,Z2781⟩,⟨(R (R Z550 u44 44) u140 140),Z1484,(R Z2272 u107 107),(R Z2907 u128 128)⟩,⟨Z746,(R u65 Z1676 65),Z2385,Z3427⟩,⟨(R Z976 u148 148),(R Z1874 u5 5),Z2632,Z4047⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4161,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1213 u72 72),(R u57 Z2072 57),Z2810⟩,⟨(R Z602 u5 5),Z1517,Z2317,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨(R Z786 u72 72),(R (R Z1742 u66 66) u114 114),Z2411,Z3603⟩,⟨(R Z1027 u5 5),(R u6 Z1915 6),Z2664,Z4081⟩⟩,⟨⟨(R Z417 u89 89),(R (R (R Z1345 u31 31) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2835⟩,⟨(R u6 Z650 6),(R u95 Z1569 95),Z2339,(R (R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64) u191 191)⟩,⟨(R (R (R Z870 u2 2) u26 26) u50 50),(R (R Z1794 u67 67) u107 107),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3816⟩,⟨(R u6 Z1069 6),(R u70 Z1951 70),(R Z2696 u114 114),Z4098⟩⟩,⟨⟨Z474,Z1428,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z2857⟩,⟨(R u7 Z695 7),(R (R (R Z1610 u31 31) u64 64) u160 160),Z2363,Z3375⟩,⟨(R Z921 u3 3),Z1837,(R u121 Z2525 121),Z4027⟩,⟨Z1110,(R u71 Z1999 71),Z2738,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z4149 u50 50) u114 114),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1181,Z2043,Z2788⟩,⟨Z566,Z1496,Z2278,(R Z2911 u128 128)⟩,⟨Z758,(R u65 Z1684 65),(R u43 Z2389 43),Z3469⟩,⟨Z981,Z1883,(R Z2642 u123 123),Z4066⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4165,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1232 57),(R u57 (R u43 Z2080 43) 57),Z2814⟩,⟨Z619,Z1522,(R Z2326 u125 125),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z792,Z1746,Z2422,Z3642⟩,⟨Z1039,(R u6 Z1923 6),Z2678,Z4085⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R (R (R Z1372 u89 89) u92 92) u123 123),Z2154,Z2839⟩,⟨(R u70 Z664 70),(R u95 Z1573 95),Z2343,Z3318⟩,⟨(R u90 Z882 90),Z1799,(R Z2482 u128 128),Z3854⟩,⟨(R u6 Z1077 6),(R u7 Z1967 7),Z2704,Z4102⟩⟩,⟨⟨(R u43 Z490 43),Z1445,Z2260,Z2866⟩,⟨(R u71 Z714 71),(R u95 Z1616 95),Z2368,Z3382⟩,⟨Z929,Z1841,(R u121 Z2532 121),Z4033⟩,⟨(R u71 Z1139 71),(R u71 Z2004 71),(R Z2750 u125 125),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1152 71),Z2022,Z2756⟩,⟨Z506,(R (R (R Z1454 u31 31) u61 61) u157 157),Z2265,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u95 (R u71 Z726 71) 95),(R u1 Z1647 1),Z2377,Z3390⟩,⟨Z942,Z1849,(R (R Z2615 u59 59) u179 179),Z4040⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4154,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1198,Z2054,(R Z2802 u114 114)⟩,⟨(R Z578 u92 92),Z1509,(R (R Z2302 u61 61) u173 173),(R u121 Z2942 121)⟩,⟨Z771,Z1698,(R u43 Z2395 43),Z3500⟩,⟨(R Z1001 u92 92),Z1895,Z2647,Z4073⟩⟩,⟨⟨(R u1 Z383 1),(R (R (R u90 (R Z1318 u89 89) 90) u92 92) u122 122),(R u121 Z2100 121),Z2820⟩,⟨Z633,(R u95 Z1561 95),Z2331,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z824 65),(R u43 Z1760 43),Z2435,Z3670⟩,⟨(R Z1051 u69 69),(R u70 Z1940 70),Z2683,Z4090⟩⟩,⟨⟨Z454,Z1384,(R Z2166 u122 122),Z2845⟩,⟨(R u70 Z674 70),(R u95 Z1581 95),Z2356,Z3327⟩,⟨Z905,(R (R Z1825 u44 44) u164 164),(R Z2487 u128 128),Z4018⟩,⟨(R u70 Z1095 70),(R u7 Z1977 7),(R (R Z2722 u61 61) u181 181),Z4109⟩⟩⟩,⟨⟨⟨⟨Z161,Z4142,Z161,Z161⟩,Z1163,(R Z2033 u8 8),Z2767⟩,⟨(R (R Z526 u67 67) u107 107),(R (R Z1479 u89 89) u125 125),Z2269,Z2897⟩,⟨(R u95 (R u71 Z732 71) 95),(R u65 Z1670 65),Z2382,Z3417⟩,⟨Z951,Z1860,(R (R Z2620 u59 59) u179 179),Z4044⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4158,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1207,Z2064,Z2807⟩,⟨Z596,(R u90 Z1513 90),Z2309,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨Z778,Z1721,(R u43 Z2401 43),Z3545⟩,⟨Z1013,Z1905,Z2655,Z4077⟩⟩,⟨⟨(R u65 Z405 65),Z1322,Z2117,Z2829⟩,⟨(R u6 Z644 6),(R u95 Z1565 95),Z2335,Z3211⟩,⟨(R u65 Z837 65),Z1775,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩,⟨(R u6 Z1060 6),(R u70 Z1947 70),Z2693,(R (R Z4095 u50 50) u114 114)⟩⟩,⟨⟨(R u90 Z463 90),Z1394,(R u43 Z2183 43),Z2850⟩,⟨Z682,Z1587,Z2360,Z3353⟩,⟨Z913,Z1830,(R u57 Z2503 57),Z4024⟩,⟨(R u70 Z1102 70),(R u71 Z1993 71),Z2729,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4146,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1174,Z2039,Z2782⟩,⟨(R (R Z551 u44 44) u140 140),Z1485,(R Z2273 u107 107),Z2908⟩,⟨Z749,(R u65 Z1679 65),Z2386,Z3441⟩,⟨(R Z977 u148 148),(R Z1875 u5 5),Z2636,Z4063⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4162,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1214 u72 72),(R u57 Z2074 57),Z2811⟩,⟨Z610,(R u90 Z1518 90),Z2320,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨(R Z787 u72 72),(R (R Z1743 u66 66) u114 114),Z2412,Z3613⟩,⟨Z1034,(R u6 Z1918 6),Z2665,Z4082⟩⟩,⟨⟨Z421,(R (R Z1346 u59 59) u155 155),Z2148,Z2836⟩,⟨(R u6 Z651 6),(R u95 Z1570 95),Z2340,(R u95 Z3257 95)⟩,⟨Z872,(R (R Z1796 u67 67) u107 107),Z2472,Z3817⟩,⟨(R u6 Z1071 6),Z1952,(R Z2697 u114 114),Z4099⟩⟩,⟨⟨Z480,Z1433,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z2858⟩,⟨(R u7 Z697 7),(R (R (R Z1612 u31 31) u64 64) u160 160),Z2365,Z3376⟩,⟨Z925,Z1838,(R u121 Z2528 121),Z4028⟩,⟨(R u7 Z1116 7),(R u71 Z2000 71),Z2745,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R Z4150 u50 50) u114 114),(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1187 u8 8),Z2045,Z2793⟩,⟨(R Z574 u92 92),Z1497,(R (R Z2297 u61 61) u173 173),(R u57 Z2926 57)⟩,⟨(R Z760 u8 8),(R u65 Z1685 65),Z2390,Z3470⟩,⟨Z990,Z1884,Z2643,Z4069⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4167,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1234 57),(R u57 Z2081 57),Z2815⟩,⟨Z622,Z1523,(R Z2327 u125 125),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z795 1),(R u43 Z1748 43),Z2424,Z3645⟩,⟨Z1041,(R u6 Z1924 6),Z2679,Z4086⟩⟩,⟨⟨Z448,Z1380,Z2156,Z2840⟩,⟨(R u70 Z667 70),(R u95 Z1575 95),Z2345,Z3319⟩,⟨(R (R Z894 u66 66) u114 114),Z1800,Z2483,Z3866⟩,⟨(R u70 Z1086 70),(R u7 Z1968 7),Z2706,Z4105⟩⟩,⟨⟨(R u43 Z493 43),(R (R Z1449 u31 31) u157 157),Z2261,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z717 71),(R u95 Z1621 95),Z2369,Z3384⟩,⟨Z931,Z1842,(R Z2537 u114 114),Z4034⟩,⟨(R u71 Z1142 71),Z2005,(R Z2751 u125 125),Z4122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
