import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457321) (lf 286739) (lf 286739)) (lf 6789194545579406164104) (lf 4899512387) (lf 1153045214162190496)) (node (node (lf 117108525703317) (lf 3424599) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 58829979623499) (lf 13355938164155175485482)) (node (node (lf 102815008776339) (lf 3359103) (lf 102815008776339) (lf 102815008776339)) (lf 101717107957911) (lf 14027432137) (lf 17248936113)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (lf 846779546229620890) (lf 8265118743802991411352) (lf 141304358969569))) (node (node (node (lf 630813) (lf 3359031) (lf 630813) (lf 630813)) (lf 129205167038635) (lf 47833655337027) (lf 15772442787)) (node (node (lf 10256777044239291965458) (lf 3514795) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12282405043) (lf 129207314768067) (lf 7315742797)) (node (node (lf 4093878293) (lf 126454038577176) (lf 4093878293) (lf 4093878293)) (lf 66524279136297) (lf 51132995624981) (lf 679987)) (node (node (lf 3557138469) (lf 2080894) (lf 3557138469) (lf 3557138469)) (lf 139100906021021) (lf 14698496154) (lf 3449251))) (node (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (lf 11879686315) (lf 127008023044291) (lf 1612345298024710182)) (node (node (lf 1253401) (lf 3195245) (lf 1253401) (lf 1253401)) (lf 33538930286613) (lf 15906480331) (lf 69826438324327)) (node (node (lf 2080595991) (lf 136350717116456) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 52232641470535) (lf 140754200232120)) (node (node (lf 10846928735012546469922) (lf 139652204838996) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 11732412989545260630046) (lf 68725718556749) (lf 3244303))) (node (node (node (lf 29138736029715) (lf 3244363) (lf 29138736029715) (lf 29138736029715)) (lf 4228243499) (lf 119311039013063) (lf 128108608430249)) (node (node (lf 7969822190145161576596) (lf 3375481) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163571364) (lf 14027448523) (lf 17114718415)) (node (node (lf 1297054836638056472) (lf 102266795671606) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 11584834534455803985946) (lf 123709622509769) (lf 2089087)) (node (node (lf 1035927981531652258) (lf 136354475212896) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 5570601027) (lf 69825364451359) (lf 3277083)))) (node (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 46734412161093) (lf 876643)) (node (node (lf 954848893111279762) (lf 3359067) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879686313) (lf 12175256455500821782594) (lf 130307900334251)) (node (node (lf 837756402579759250) (lf 3473791) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642841239) (lf 5839167571) (lf 17248886993)) (node (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 1794139) (lf 17249050849))) (node (node (node (lf 1679517) (lf 3506487) (lf 1679517) (lf 1679517)) (lf 129205167022243) (lf 56630687899719) (lf 6644342821)) (node (node (lf 100615985504407) (lf 3457381) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 5436448843) (lf 8389501005)) (node (node (lf 10805813403) (lf 139648178307096) (lf 10805813403) (lf 10805813403)) (lf 66524279119897) (lf 1531274456545771540) (lf 2039929)) (node (node (lf 99517413499043) (lf 123158724870216) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022429913260) (lf 68725987057755) (lf 3383707))) (node (node (node (lf 3422740499) (lf 3342661) (lf 3422740499) (lf 3422740499)) (lf 11879686309) (lf 1035945575462789314) (lf 127008828350631)) (node (node (lf 18143619751945) (lf 3162479) (lf 18143619751945) (lf 18143619751945)) (lf 11363446580124630417428) (lf 1062963875027697860) (lf 69826438324271)) (node (node (lf 6375596055) (lf 102266661453876) (lf 6375596055) (lf 6375596055)) (lf 1116994424628641944) (lf 1540282755446358038) (lf 68726792364093)) (node (node (lf 127004935774371) (lf 128657222615126) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 53332690034775) (lf 3195157))) (node (node (node (lf 29139004497941) (lf 3178833) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 128106595147913) (lf 136904835670185)) (node (node (lf 1269787) (lf 3473785) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 16040714443) (lf 131407411994799)) (node (node (lf 88521290514584) (lf 117659958689846) (lf 88521290514584) (lf 88521290514584)) (lf 105016045559979) (lf 119311441666201) (lf 210015244501054)) (node (node (lf 10920724719606218145828) (lf 136354877866086) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 6644359235) (lf 1843297) (lf 3277089)))) (node (node (node (node (lf 40134926082057) (lf 3211569) (lf 40134926082057) (lf 40134926082057)) (lf 58827831861283) (lf 11953868503918762827842) (lf 6913024067)) (node (node (lf 47830433718291) (lf 3277149) (lf 47830433718291) (lf 47830433718291)) (lf 3959857203) (lf 120410416455883) (lf 129207851638955)) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (lf 828762948696850582) (lf 6107619411) (lf 1153052362330144976)) (node (node (lf 8338730055520019054755) (lf 1736788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570810925) (lf 12765570287955625001034) (lf 3187075))) (node (node (node (lf 647199) (lf 3391803) (lf 647199) (lf 647199)) (lf 3020251173) (lf 12027736546106405347394) (lf 1603340847549022244)) (node (node (lf 118208171532435) (lf 3408231) (lf 118208171532435) (lf 118208171532435)) (lf 12550824083) (lf 5436448837) (lf 15906726093)) (node (node (lf 12684894365) (lf 1376296) (lf 12684894365) (lf 12684894365)) (lf 101717107974297) (lf 119311307415701) (lf 25233924152)) (node (node (lf 98967590576290) (lf 139651399532616) (lf 98967590576290) (lf 98967590576290)) (lf 1564735) (lf 51133398294557) (lf 3178765))) (node (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 40136939708425) (lf 1044962122311188646)) (node (node (lf 101715094462613) (lf 3482023) (lf 101715094462613) (lf 101715094462613)) (lf 101716973740197) (lf 6376005711) (lf 13503584176538449985582)) (node (node (lf 12819112095) (lf 117659824472116) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 14497276102) (lf 1711436585126035516)) (node (node (lf 100617059360931) (lf 123159932829786) (lf 100617059360931) (lf 100617059360931)) (lf 860289795624386718) (lf 53332690001999) (lf 3211543))) (node (node (node (lf 10182836931263069331474) (lf 3375445) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040468655) (lf 119310502109321) (lf 59930565173291)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 30239992635415) (lf 53331750412361) (lf 140203773452463)) (node (node (lf 1335331) (lf 128655075131446) (lf 1335331) (lf 1335331)) (lf 103916399583387) (lf 123709622493337) (lf 140754603065534)) (node (node (lf 97318121824421) (lf 138554169589866) (lf 97318121824421) (lf 97318121824421)) (lf 13624713411) (lf 1585320401457348640) (lf 3227941)))) (node (node (node (node (lf 11275534473) (lf 3424565) (lf 11275534473) (lf 11275534473)) (lf 102816082665643) (lf 112163609419970) (lf 15772475619)) (node (node (lf 47832446984211) (lf 3375457) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 129207314784459) (lf 1062978719843958954)) (node (node (lf 6241361947) (lf 116558433779736) (lf 6241361947) (lf 6241361947)) (lf 31339772813353) (lf 6107586579) (lf 1153052362061512880)) (node (node (lf 3557072931) (lf 1884262) (lf 3557072931) (lf 3557072931)) (lf 103916399665325) (lf 12765570287405265141786) (lf 3293443))) (node (node (node (lf 1695919) (lf 3277117) (lf 1695919) (lf 1695919)) (lf 7315267629) (lf 127007486189767) (lf 61029808365607)) (node (node (lf 963857191877664914) (lf 3359083) (lf 963857191877664914) (lf 963857191877664914)) (lf 33538661834789) (lf 7315497029) (lf 16980484301)) (node (node (lf 2214846491) (lf 119858042454056) (lf 2214846491) (lf 2214846491)) (lf 136901614297241) (lf 118761551593620) (lf 141303956054201)) (node (node (lf 56628003282983) (lf 126458065109076) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 68725987057749) (lf 3293453))) (node (node (node (lf 12013723795) (lf 3457353) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 1477224663142137864) (lf 15638257865)) (node (node (lf 119307280490633) (lf 3473779) (lf 119307280490633) (lf 119307280490633)) (lf 103916265447589) (lf 7449731147) (lf 16040943791)) (node (node (lf 855771900802187414) (lf 128654940913716) (lf 855771900802187414) (lf 855771900802187414)) (lf 34638576115755) (lf 123709622509781) (lf 17181941948)) (node (node (lf 819750800968704162) (lf 138553095848026) (lf 819750800968704162) (lf 819750800968704162)) (lf 1144019320927797406) (lf 69825498701855) (lf 3490073))) (node (node (node (lf 99516339626131) (lf 3490133) (lf 99516339626131) (lf 99516339626131)) (lf 12819226791) (lf 8560262138234951729288) (lf 13355938164705535475786)) (node (node (lf 120407194837147) (lf 3441021) (lf 120407194837147) (lf 120407194837147)) (lf 11437233557518980268054) (lf 114912858317001) (lf 16040960177)) (node (node (lf 2886000675) (lf 1523770) (lf 2886000675) (lf 2886000675)) (lf 102816351084699) (lf 136904298930377) (lf 141304359002361)) (node (node (lf 101716168335497) (lf 139654889193596) (lf 101716168335497) (lf 101716168335497)) (lf 15235375299) (lf 140752589619408) (lf 3309863))))) (node (node (node (node (node (lf 548883) (lf 3522857) (lf 548883) (lf 548883)) (lf 8560118009301034123428) (lf 46734412128323) (lf 1153045214162190496)) (node (node (lf 117110136316053) (lf 3473751) (lf 117110136316053) (lf 117110136316053)) (lf 167129056133164) (lf 50033081278531) (lf 131407546245347)) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (lf 105015777091751) (lf 15101206733) (lf 17248919785)) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (lf 855786745484361882) (lf 9150562459341049888920) (lf 17249067233))) (node (node (node (lf 630829) (lf 3408183) (lf 630829) (lf 630829)) (lf 102816082649251) (lf 56629748359235) (lf 1053968771877191842)) (node (node (lf 87421443301523) (lf 3375461) (lf 87421443301523) (lf 87421443301523)) (lf 12550840499) (lf 981897982156300482) (lf 7315742765)) (node (node (lf 6241361941) (lf 128653061865496) (lf 6241361941) (lf 6241361941)) (lf 66524279136281) (lf 46734814781461) (lf 203416228479026)) (node (node (lf 10773132750418941878306) (lf 116561655005256) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100905971885) (lf 14698496154) (lf 3482023))) (node (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (lf 11611234469) (lf 127008023109831) (lf 1612349146650951718)) (node (node (lf 18143619768341) (lf 3244397) (lf 18143619768341) (lf 18143619768341)) (lf 33538661720085) (lf 14027432133) (lf 61030076833871)) (node (node (lf 4228112411) (lf 138549740404776) (lf 4228112411) (lf 4228112411)) (lf 833265998702641304) (lf 47834326425623) (lf 136904768684216)) (node (node (lf 10847144912193109418018) (lf 119861129461846) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 105015911309487) (lf 68725718556701) (lf 3260687))) (node (node (node (lf 46730922074131) (lf 3260747) (lf 46730922074131) (lf 46730922074131)) (lf 7449468971) (lf 114912455614601) (lf 16712016073)) (node (node (lf 7969822186296669536392) (lf 3408249) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571348) (lf 14027448519) (lf 17114718383)) (node (node (lf 88521357631641) (lf 1490998) (lf 88521357631641) (lf 88521357631641)) (lf 11584825526706189451290) (lf 136904298930391) (lf 69826438225983)) (node (node (lf 1384489) (lf 138553498501216) (lf 1384489) (lf 1384489)) (lf 6644342851) (lf 69825364418639) (lf 3440925)))) (node (node (node (node (lf 1597587) (lf 3260715) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 5167980613) (lf 811075)) (node (node (lf 954862087519248530) (lf 3391835) (lf 954862087519248530) (lf 954862087519248530)) (lf 97318457409704) (lf 12175328513094859710530) (lf 130307900137643)) (node (node (lf 981871590655615122) (lf 3506559) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 6107603027) (lf 17248886961)) (node (node (lf 12013854883) (lf 138550948364346) (lf 12013854883) (lf 12013854883)) (lf 68723570860085) (lf 51133398278219) (lf 17249018081))) (node (node (node (lf 1679533) (lf 3522871) (lf 1679533) (lf 1679533)) (lf 837765199746654370) (lf 56630687883331) (lf 195720318304324)) (node (node (lf 118208171548823) (lf 3506533) (lf 118208171548823) (lf 118208171548823)) (lf 12282388643) (lf 5167996997) (lf 8389500973)) (node (node (lf 10537361557) (lf 98967321215016) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 1531270608053633044) (lf 3080313)) (node (node (lf 99517413531813) (lf 126457259802696) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429913244) (lf 53332555816989) (lf 3178761))) (node (node (node (lf 5570224147) (lf 3162439) (lf 5570224147) (lf 5570224147)) (lf 12685025453) (lf 1035945575865450695) (lf 131407143297191)) (node (node (lf 10330428900450345598996) (lf 3285391) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464594523139899412) (lf 1695823) (lf 69826438291535)) (node (node (lf 6375858207) (lf 1474612) (lf 6375858207) (lf 6375858207)) (lf 1116994424494424216) (lf 1540278906820018198) (lf 208915598770268)) (node (node (lf 100617059377319) (lf 136353804124246) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 53332690034767) (lf 3227925))) (node (node (node (lf 46731190542357) (lf 3211601) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 119311039013061) (lf 1117020816129196200)) (node (node (lf 50031738724379) (lf 3506553) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 16040714439) (lf 140203773485263)) (node (node (lf 123156108132508) (lf 119858981978166) (lf 123156108132508) (lf 123156108132508)) (lf 105016045559963) (lf 136903762043033) (lf 1720444884026638398)) (node (node (lf 10920724715757726105608) (lf 138553901154406) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6644392003) (lf 53332690051105) (lf 3359011)))) (node (node (node (node (lf 145138219417609) (lf 3309873) (lf 145138219417609) (lf 145138219417609)) (lf 10994520702001000833058) (lf 117111478853827) (lf 6913024035)) (node (node (lf 30238650343447) (lf 3342685) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 129206509478091) (lf 1071986469458690250)) (node (node (lf 2214830107) (lf 102264782405656) (lf 2214830107) (lf 2214830107)) (lf 855785096552431766) (lf 5839151171) (lf 1153052362330144944)) (node (node (lf 1351717) (lf 1753174) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 12765570287955625000986) (lf 3195139))) (node (node (node (lf 148439304618014) (lf 3440955) (lf 148439304618014) (lf 148439304618014)) (lf 4094009387) (lf 118210990497987) (lf 195720318058532)) (node (node (lf 118209782145171) (lf 3424615) (lf 118209782145171) (lf 118209782145171)) (lf 6863008549520194945170) (lf 6241787981) (lf 15906726061)) (node (node (lf 12684861589) (lf 109962437656616) (lf 12684861589) (lf 12684861589)) (lf 136901614297269) (lf 14497259716) (lf 25233924152)) (node (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 68725718605901) (lf 3195149))) (node (node (node (lf 10403094675) (lf 3375433) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 1477224663142154308) (lf 1071984270166769830)) (node (node (lf 119307280507029) (lf 3359091) (lf 119307280507029) (lf 119307280507029)) (lf 103915996995749) (lf 7449747535) (lf 16040943847)) (node (node (lf 10671579287) (lf 119858847760436) (lf 10671579287) (lf 10671579287)) (lf 34638710399003) (lf 14497276054) (lf 1711436585126035516)) (node (node (lf 127005338427555) (lf 126458467762266) (lf 127005338427555) (lf 127005338427555)) (lf 1144019321196298414) (lf 69825498701911) (lf 3227927))) (node (node (node (lf 10182981046451145187346) (lf 3391829) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11745452199) (lf 128106595131529) (lf 59930564976683)) (node (node (lf 10404368998033204142098) (lf 3375485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307581975) (lf 53331750395977) (lf 16040960233)) (node (node (lf 2617548835) (lf 136351656640566) (lf 2617548835) (lf 2617548835)) (lf 105015911276715) (lf 136903762026697) (lf 17181958334)) (node (node (lf 92919941079177) (lf 139653681234026) (lf 92919941079177) (lf 92919941079177)) (lf 15235326147) (lf 12986944728738600452128) (lf 3162407)))) (node (node (node (node (lf 13423018121) (lf 3473717) (lf 13423018121) (lf 13423018121)) (lf 129204361732267) (lf 116561924366530) (lf 15504007363)) (node (node (lf 47832447049751) (lf 3408225) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 120410416439491) (lf 1071985919098699946)) (node (node (lf 2214830101) (lf 117657945423896) (lf 2214830101) (lf 2214830101)) (lf 31339772813337) (lf 102157552558725185994768402) (lf 1153051262549885104)) (node (node (lf 29140078370853) (lf 1917034) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 1794250) (lf 3326211))) (node (node (node (lf 13825851550) (lf 3162431) (lf 13825851550) (lf 13825851550)) (lf 4094009381) (lf 127008023060679) (lf 61029808136231)) (node (node (lf 963870386017198226) (lf 3391851) (lf 963870386017198226) (lf 963870386017198226)) (lf 33538661834773) (lf 7315628109) (lf 16980484269)) (node (node (lf 2214846487) (lf 123156577386536) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 14295793812) (lf 136904835801273)) (node (node (lf 56628540153895) (lf 128657088397396) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705567) (lf 53332555767837) (lf 3326221))) (node (node (node (lf 12013756563) (lf 3490121) (lf 12013756563) (lf 12013756563)) (lf 4228259887) (lf 114912455614661) (lf 15638257833)) (node (node (lf 119309428007061) (lf 3506547) (lf 119309428007061) (lf 119309428007061)) (lf 103916265447573) (lf 6375989319) (lf 17114718439)) (node (node (lf 1318945) (lf 136351522422836) (lf 1318945) (lf 1318945)) (lf 34638576115739) (lf 119311441764553) (lf 140754468831420)) (node (node (lf 1035923583082487970) (lf 139652607492186) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1597507) (lf 69825364451415) (lf 3162395))) (node (node (node (lf 117108525670547) (lf 3539285) (lf 117108525670547) (lf 117108525670547)) (lf 16040452263) (lf 8560262142083443769480) (lf 13355938164705535475754)) (node (node (lf 102814874558611) (lf 3473789) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835849238) (lf 14027448525) (lf 17248936169)) (node (node (lf 3422904355) (lf 109963645616186) (lf 3422904355) (lf 3422904355)) (lf 855787295844221098) (lf 123709622395033) (lf 17249067261)) (node (lf 128105521160359) (lf 1017924579749298371) (lf 123709555343520) (lf 3375401))))) (node (node (node (node (node (lf 548899) (lf 3162411) (lf 548899) (lf 548899)) (lf 8560081976655523119240) (lf 5167947843) (lf 1859683)) (node (node (lf 117110136348821) (lf 3490135) (lf 117110136348821) (lf 117110136348821)) (lf 11879702701) (lf 58829979639883) (lf 131407546245323)) (node (node (lf 120409073901723) (lf 3408255) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091735) (lf 15101206729) (lf 15906709713)) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (lf 1548349) (lf 9150593986187843141784) (lf 17249050873))) (node (node (node (lf 147339658756124) (lf 3424567) (lf 147339658756124) (lf 147339658756124)) (lf 129204361715875) (lf 47834058006599) (lf 7315677253)) (node (node (lf 100615582834835) (lf 3391845) (lf 100615582834835) (lf 100615582834835)) (lf 12148170915) (lf 1053955576194228418) (lf 68726792478797)) (node (node (lf 6241624093) (lf 136349643374616) (lf 6241624093) (lf 6241624093)) (lf 31339638497305) (lf 51132995510293) (lf 1859763)) (node (node (lf 95119098552483) (lf 117661166649416) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 53332555817045) (lf 3514795))) (node (node (node (lf 5570207763) (lf 3490115) (lf 5570207763) (lf 5570207763)) (lf 12684992683) (lf 963883583378350274) (lf 13208364209366475784230)) (node (node (lf 18143619768329) (lf 3309933) (lf 18143619768329) (lf 18143619768329)) (lf 11363464596172608782372) (lf 15906513101) (lf 61030076833839)) (node (node (lf 6375596059) (lf 139649252048936) (lf 6375596059) (lf 6375596059)) (lf 1116994424628740264) (lf 52232641372183) (lf 1153058409375531192)) (node (node (lf 96218610196643) (lf 123159664394326) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309471) (lf 105180088500219139439820828) (lf 3293455))) (node (node (node (lf 46731190509587) (lf 3293515) (lf 46731190509587) (lf 46731190509587)) (lf 4228243495) (lf 128107668906183) (lf 16712016041)) (node (node (lf 7969822190145161576584) (lf 3424633) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828761849185206420) (lf 16040730831) (lf 140203773485287)) (node (node (lf 123705863954585) (lf 109963377180726) (lf 123705863954585) (lf 123705863954585)) (lf 11584834533905444192282) (lf 123709622509721) (lf 210015244632158)) (node (node (lf 22542605918217) (lf 139653010145376) (lf 22542605918217) (lf 22542605918217)) (lf 5033746499) (lf 69825364418591) (lf 3178785)))) (node (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 5704851525) (lf 811043)) (node (node (lf 1237015) (lf 3440987) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 12175328519692063703115) (lf 131407411962059)) (node (node (lf 981886983952629915) (lf 92369177608216) (lf 981886983952629915) (lf 981886983952629915)) (lf 855785096552530086) (lf 5704933443) (lf 15638077617)) (node (node (lf 15235080355) (lf 139650460008506) (lf 15235080355) (lf 15235080355)) (lf 68723570860077) (lf 51133398278171) (lf 1157564759124410592))) (node (node (node (lf 13691617436) (lf 3178809) (lf 13691617436) (lf 13691617436)) (lf 1053937981860438178) (lf 56630687948871) (lf 195720318304292)) (node (node (lf 118209782161559) (lf 3539301) (lf 118209782161559) (lf 118209782161559)) (lf 12282388627) (lf 6241755211) (lf 13429788191944845393964)) (node (node (lf 12684861595) (lf 100066832859176) (lf 12684861595) (lf 12684861595)) (lf 11511308765289750265880) (lf 12544200348022960848916) (lf 25233924152)) (node (node (lf 94569275629730) (lf 128656283091016) (lf 94569275629730) (lf 94569275629730)) (lf 1135011022429847708) (lf 51133398294605) (lf 3211529))) (node (node (node (lf 3422773267) (lf 3211591) (lf 3422773267) (lf 3422773267)) (lf 15906250925) (lf 1035945575865442498) (lf 1071984270166999238)) (node (node (lf 10330428900450345598984) (lf 3309935) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608667668) (lf 5436465227) (lf 69826438291503)) (node (node (lf 10805829787) (lf 109963242962996) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 1540282755446259734) (lf 208915598770236)) (node (node (lf 127005338443943) (lf 138552827412566) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833775) (lf 69825498701915) (lf 3277077))) (node (node (node (lf 46732801155093) (lf 3342673) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 128107132035269) (lf 1925227)) (node (node (lf 50031738740763) (lf 3539321) (lf 50031738740763) (lf 50031738740763)) (lf 34638307680295) (lf 1071971074416656582) (lf 140203773485231)) (node (node (lf 123156108132504) (lf 123157516910646) (lf 123156108132504) (lf 123156108132504)) (lf 103916399648939) (lf 123709622493385) (lf 1720444884026638398)) (node (node (lf 10920724719606218145800) (lf 139653412798566) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97322144410151951708749891) (lf 53332555735073) (lf 3522851)))) (node (node (node (node (lf 145140366901257) (lf 3375413) (lf 145140366901257) (lf 145140366901257)) (lf 10994736874783114616866) (lf 117111747289283) (lf 7181459523)) (node (node (lf 47830836387863) (lf 3318163) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 120410282221763) (lf 1071986469458690218)) (node (node (lf 1946378261) (lf 1245208) (lf 1946378261) (lf 1946378261)) (lf 855784546461073558) (lf 5839151123) (lf 1071986469257216176)) (node (node (lf 29139809902627) (lf 1785946) (lf 29139809902627) (lf 29139809902627)) (lf 11658617006051033448476) (lf 12765570287955624935450) (lf 3219847))) (node (node (node (lf 1433759) (lf 3522875) (lf 1433759) (lf 1433759)) (lf 7315234859) (lf 127007083520195) (lf 1892455)) (node (node (lf 118209782210711) (lf 3457383) (lf 118209782210711) (lf 118209782210711)) (lf 1482805) (lf 7315529805) (lf 139104127639757)) (node (node (lf 846764701413228692) (lf 116559507521576) (lf 846764701413228692) (lf 846764701413228692)) (lf 101717107875993) (lf 118761551593620) (lf 141303956185305)) (node (node (lf 30239321546787) (lf 119860995244116) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148511) (lf 68725718605853) (lf 3244301))) (node (node (node (lf 12013707411) (lf 3408201) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488486564) (lf 1477220814650114056) (lf 1071983720075411622)) (node (node (lf 101715094462601) (lf 3391859) (lf 101715094462601) (lf 101715094462601)) (lf 103915996995733) (lf 5302214727) (lf 17114718443)) (node (node (lf 12819095707) (lf 123157382692916) (lf 12819095707) (lf 12819095707)) (lf 33539064487979) (lf 118761685827734) (lf 17181941996)) (node (node (lf 127005875298467) (lf 128657491050586) (lf 127005875298467) (lf 127005875298467)) (lf 1144019321196298398) (lf 53332690001951) (lf 3277079))) (node (node (node (lf 99516071190675) (lf 3424597) (lf 99516071190675) (lf 99516071190675)) (lf 12819226795) (lf 8560262142083443769540) (lf 61030076801099)) (node (node (lf 87421711769747) (lf 3391869) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579666835947558) (lf 1513254010252525640) (lf 17248936173)) (node (node (lf 2885984291) (lf 138550679928886) (lf 2885984291) (lf 2885984291)) (lf 105015911276699) (lf 119311307448473) (lf 140754603065534)) (node (node (lf 128104447402149) (lf 138555109113976) (lf 128104447402149) (lf 128104447402149)) (lf 13624729795) (lf 1585320401457250336) (lf 3211559)))) (node (node (node (node (lf 13423149193) (lf 3506485) (lf 13423149193) (lf 13423149193)) (lf 102815948431523) (lf 116561924391109) (lf 15504007331)) (node (node (lf 10256632915856673923090) (lf 3440993) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3959840803) (lf 129206509461699) (lf 1941613)) (node (node (lf 4093911069) (lf 119856968712216) (lf 4093911069) (lf 4093911069)) (lf 66524279136309) (lf 1744981) (lf 811091)) (node (node (lf 3020234789) (lf 2031736) (lf 3020234789) (lf 3020234789)) (lf 139100906021045) (lf 1794202) (lf 3350935))) (node (node (node (lf 1204243) (lf 3277119) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 118211393151171) (lf 1612349146651181126)) (node (node (lf 963870386419859607) (lf 3457387) (lf 963870386419859607) (lf 963870386419859607)) (lf 29140480991253) (lf 14027432139) (lf 1135037413930401964)) (node (node (lf 4228128799) (lf 126455112319016) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 118761551593620) (lf 140754200363224)) (node (node (lf 56628540137507) (lf 136353669906516) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672815) (lf 68725987057741) (lf 3162383))) (node (node (node (lf 801725406134829203) (lf 3162443) (lf 801725406134829203) (lf 801725406134829203)) (lf 7449485359) (lf 128106595147973) (lf 136904835915977)) (node (node (lf 6789122479188201341064) (lf 3539315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 7449731143) (lf 16040911055)) (node (node (lf 53328528793625) (lf 138550545711156) (lf 53328528793625) (lf 53328528793625)) (lf 11584834534455804051498) (lf 136903762043093) (lf 16980476092)) (node (node (lf 1035927981128999074) (lf 126458870415456) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 4765294659) (lf 52232909938719) (lf 3195163))) (node (node (node (lf 117110136283283) (lf 3359063) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 8560262142083443753096) (lf 13355938164705535279146)) (node (node (lf 120407060603027) (lf 3506557) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579116744491030) (lf 14027448521) (lf 16040927441)) (node (node (lf 6644129827) (lf 116560715481146) (lf 6644129827) (lf 6644129827)) (lf 855787295844221082) (lf 136904298930329) (lf 141304359002337)) (node (lf 128105521160357) (lf 1613893) (lf 140752589619360) (lf 3408169))))) (node (node (node (node (node (lf 141841429446674) (lf 3195179) (lf 141841429446674) (lf 141841429446674)) (lf 8560118005452542083208) (lf 5704818755) (lf 843875)) (node (node (lf 810733705035423890) (lf 3539287) (lf 810733705035423890) (lf 810733705035423890)) (lf 11879702697) (lf 58829979607107) (lf 131407546245291)) (node (node (lf 120409073868947) (lf 3441023) (lf 120409073868947) (lf 120409073868947)) (lf 101717107859607) (lf 1008921229322191048) (lf 17248919761)) (node (node (lf 15235063971) (lf 128655343566906) (lf 15235063971) (lf 15235063971)) (lf 33539064504365) (lf 9150593986187708924056) (lf 141304224751841))) (node (node (node (lf 1417373) (lf 3473719) (lf 1417373) (lf 1417373)) (lf 129205167055019) (lf 56630151028807) (lf 7315677221)) (node (node (lf 118207768879251) (lf 3424613) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 1679437) (lf 68726792478765)) (node (node (lf 85837127663781805736280084) (lf 138548666662936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279119913) (lf 1531274456545771588) (lf 1851570)) (node (node (lf 99517145063587) (lf 119860189937736) (lf 99517145063587) (lf 99517145063587)) (lf 851282596235411612) (lf 53332555817037) (lf 3547567))) (node (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (lf 15906218155) (lf 1035941177416278210) (lf 131407143526567)) (node (node (lf 31338296188951) (lf 3342701) (lf 31338296188951) (lf 31338296188951)) (lf 11363464596172608782356) (lf 15906480325) (lf 69826438324303)) (node (node (lf 4228112407) (lf 100067638165556) (lf 4228112407) (lf 4228112407)) (lf 1116994424628740248) (lf 1540282755446358086) (lf 2072701)) (node (node (lf 100616656707747) (lf 126458199326806) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866551) (lf 105181121531399715726917660) (lf 3326223))) (node (node (node (lf 46732801122323) (lf 3342667) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 119310502125705) (lf 15638012073)) (node (node (lf 7969822190145161560200) (lf 3449251) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846776247694688404) (lf 13893198023) (lf 131407411994831)) (node (node (lf 123705863938201) (lf 116560447045686) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559987) (lf 136903762043081) (lf 210015244632126)) (node (node (lf 89462576903014139050622984) (lf 128658296356966) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5570617411) (lf 105784551419033653416149022) (lf 3211553)))) (node (node (node (node (lf 13020446866) (lf 3178801) (lf 13020446866) (lf 13020446866)) (lf 58827831894059) (lf 5704884293) (lf 7181492323)) (node (node (lf 30238247673875) (lf 3490139) (lf 30238247673875) (lf 30238247673875)) (lf 3691421747) (lf 113813212455107) (lf 131407411962027)) (node (node (lf 981886983818403986) (lf 98966247473176) (lf 981886983818403986) (lf 981886983818403986)) (lf 855785096552530070) (lf 5704933395) (lf 17248690353)) (node (node (lf 15235113123) (lf 1638472) (lf 15235113123) (lf 15235113123)) (lf 68723570860061) (lf 50033349713947) (lf 3162371))) (node (node (node (lf 385055) (lf 3359035) (lf 385055) (lf 385055)) (lf 1417261) (lf 12027664488512367419458) (lf 195719646969892)) (node (node (lf 100615985488019) (lf 3359079) (lf 100615985488019) (lf 100615985488019)) (lf 12550824099) (lf 7315497035) (lf 16980484331)) (node (node (lf 10805813397) (lf 102265856147496) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 1531274456545656852) (lf 25233924152)) (node (node (lf 98967322140834) (lf 138551887888456) (lf 98967322140834) (lf 98967322140834)) (lf 1135011022027194524) (lf 68725718605909) (lf 3227913))) (node (node (node (lf 5570256915) (lf 3227975) (lf 5570256915) (lf 5570256915)) (lf 12684992677) (lf 1646665) (lf 1071984270166999206)) (node (node (lf 10330428900450345582600) (lf 3342703) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103916265447603) (lf 5436465223) (lf 13503516619794991923246)) (node (node (lf 10805829783) (lf 116560312827956) (lf 10805829783) (lf 10805829783)) (lf 34638710399027) (lf 12617996332616565440534) (lf 208915598639164)) (node (node (lf 127005875314855) (lf 139652339056726) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833759) (lf 53332690034719) (lf 3162391))) (node (node (node (lf 46732801187861) (lf 3277139) (lf 46732801187861) (lf 46732801187861)) (lf 12819243183) (lf 128107668906181) (lf 61030211084363)) (node (node (lf 50031738707987) (lf 3187075) (lf 50031738707987) (lf 50031738707987)) (lf 34638307680279) (lf 1712209) (lf 140203773452495)) (node (node (lf 123156108116120) (lf 126456051843126) (lf 123156108116120) (lf 123156108116120)) (lf 103916399648923) (lf 136904298930389) (lf 17181958382)) (node (node (lf 10920724719606218129416) (lf 136355146301546) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13356277955) (lf 1585320401457348688) (lf 3178789)))) (node (node (node (node (lf 110512261243017) (lf 3391797) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318609451) (lf 117111747322053) (lf 7181459491)) (node (node (lf 47832447000599) (lf 3342687) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 129206375243971) (lf 1071986469458493610)) (node (node (lf 4093878299) (lf 109961363914776) (lf 4093878299) (lf 4093878299)) (lf 1515577) (lf 6107586627) (lf 1153052362329948336)) (node (node (lf 2751766563) (lf 1835104) (lf 2751766563) (lf 2751766563)) (lf 11658900734477227884572) (lf 12765561280206010400794) (lf 3227907))) (node (node (node (lf 1695903) (lf 3178813) (lf 1695903) (lf 1695903)) (lf 4094042157) (lf 118211393167559) (lf 61029808365639)) (node (node (lf 819742003801809042) (lf 3539303) (lf 819742003801809042) (lf 819742003801809042)) (lf 31339638579221) (lf 6241755205) (lf 139104127639725)) (node (node (lf 1302559) (lf 117659019165736) (lf 1302559) (lf 1302559)) (lf 136901614297257) (lf 14497259668) (lf 141303956185273)) (node (node (lf 56627600613411) (lf 123159530176596) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705591) (lf 53332555767885) (lf 3260685))) (node (node (node (lf 10403111059) (lf 3424585) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 1477224663142154248) (lf 16712016103)) (node (node (lf 101715094446217) (lf 3424627) (lf 101715094446217) (lf 101715094446217)) (lf 99517816152213) (lf 6375989323) (lf 16040943823)) (node (node (lf 12819095703) (lf 126455917625396) (lf 12819095703) (lf 12819095703)) (lf 33539064487963) (lf 14430027926) (lf 140754468831420)) (node (node (lf 127005875364007) (lf 136354072559706) (lf 127005875364007) (lf 127005875364007)) (lf 1144019321196232862) (lf 69825498701903) (lf 3424537))) (node (node (node (lf 117108257235091) (lf 3473749) (lf 117108257235091) (lf 117108257235091)) (lf 16040452267) (lf 8560226109437932765320) (lf 61030076801067)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835947542) (lf 1513262256791076940) (lf 16040960209)) (node (node (lf 3422855203) (lf 139650191573046) (lf 3422855203) (lf 3422855203)) (lf 105015911211163) (lf 136903762026649) (lf 17114710206)) (node (node (lf 101716705222823) (lf 139654620758136) (lf 101716705222823) (lf 101716705222823)) (lf 15235342531) (lf 1585320401323032608) (lf 3227943)))) (node (node (node (node (lf 368669) (lf 3522869) (lf 368669) (lf 368669)) (lf 129204227498147) (lf 1630279) (lf 15772442819)) (node (node (lf 10256777031044749778962) (lf 3490145) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3959840787) (lf 129207314800843) (lf 8389501035)) (node (node (lf 6241394717) (lf 123155503644696) (lf 6241394717) (lf 6241394717)) (lf 31339772715033) (lf 51132995625029) (lf 811059)) (node (node (lf 3557105701) (lf 2064508) (lf 3557105701) (lf 3557105701)) (lf 139100906021037) (lf 14698496154) (lf 3416479))) (node (node (node (lf 1543675923) (lf 3309887) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 127007486173379) (lf 1612349146651181094)) (node (node (lf 963870386419851410) (lf 3178861) (lf 963870386419851410) (lf 963870386419851410)) (lf 33538930286629) (lf 13758980293) (lf 1957999)) (node (node (lf 6375612447) (lf 128654135607336) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 1761367) (lf 140754200363192)) (node (node (lf 56628540203047) (lf 138552693194836) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672799) (lf 68725987057693) (lf 3211535))) (node (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 110514274869385) (lf 136904835915945)) (node (node (lf 7969714099905612644488) (lf 3252619) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 7449862223) (lf 16040911023)) (node (node (lf 53328528777241) (lf 139650057355316) (lf 53328528777241) (lf 53328528777241)) (lf 11584834534455804051482) (lf 119311441764505) (lf 140754468831420)) (node (node (lf 1035927981531660455) (lf 128657893703776) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 5033730115) (lf 69825364451407) (lf 3244315))) (node (node (node (lf 99516339658901) (lf 3408215) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651750) (lf 1663051) (lf 13355929156955920744490)) (node (node (lf 120409073885339) (lf 3539325) (lf 120409073885339) (lf 120409073885339)) (lf 101717107957927) (lf 15101206735) (lf 17248936145)) (node (node (lf 87650737709102135901454371) (lf 117660227125306) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844155546) (lf 136903761928345) (lf 17249067257)) (node (lf 128104447385737) (lf 46734143692867) (lf 140752589553824) (lf 3424553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x252a4fdc12b0059 0x27fe4b189fd863a 0x1942500c0830a71 0x2b42aa4a03839e) (w 0x281e0e48650940b 0x1a4a504c33501c9 0x2382505c3f307e2 0x1c8c39688d31206)) (q (w 0x283e3d088f8941b 0x1efc0194a118e96 0x1e4c47887be9427 0x6fc50ac0070066) (w 0x126c1fd4a17837a 0x286e21d85509433 0x280a50ec3b70ecd 0x127c2cd4a038e4a))) (q (q (w 0x1adc35a802c943f 0x1ade47788688d6b 0x28863d488e10e55 0x1adc3de4a2390fa) (w 0x28960c9862c8d6f 0x2384513c9031041 0x28ae39882f51453 0x943c788ef0f61)) (q (w 0x1bc517c007145b 0x1a62519c0671463 0x1a51ac61f0942 0x1e543d9478f8f1e) (w 0x28e63df8a37804a 0x1a6c12984c10059 0xe8435a4a3b8d2a 0x1c0d08a2c947b)))) (q (q (q (w 0x28fe3d48870945b 0x21f2520c6190e4d 0x6ec17a4a3f947e 0x291604b82f69487) (w 0x18ac523c7a31151 0x292e083859c9493 0x22d2526c05f0a51 0x29464138a4f91a2)) (q (w 0x294e04d8099142d 0x229452ac8f711c5 0x29663bd876e94af 0xf2401d4a5b8dc2) (w 0x167252fc3cb14bb 0x13043aa436f86de 0x298e48187fa94c3 0x1a02532c4c10b41))) (q (q (w 0x1dfc3b74a678c12 0x29ae13e803a94d3 0x19e245cc9031171 0x1a6a536c6090d3e) (w 0x8a434d4a6f8da6 0x29ae2758a6a94e3 0x1a539c55d0aa5 0x1e563ca87930c16)) (q (w 0x14da53ac50b0e45 0x181c3164a7780fa 0x29ee206862e94f3 0xb1253ec903115d) (w 0x202a53fc2910716 0x1552405c7e11196 0x1cf2540c43b0ace 0x2a1632b8a838f16))))) (q (q (q (q (w 0x2a1e15083330621 0x1cc452aca55102d 0x213e46f884e9513 0x239c4834a8b8f82) (w 0x18f2547c881151b 0x2a46216854709be 0x1cca42dc7a510b5 0x2a563d48a9391c2)) (q (w 0xd74417c7a9105d 0x1fde46f87f6952f 0x18f254cc6070c5d 0x16a43a74a9b884e) (w 0x18bc52b8730953b 0x2a8653e88e0953f 0x240c4804aa38c7a 0x206a553c8e1154b))) (q (q (w 0xcf43a14aa9948e 0x2ab647b88729557 0x228440e4aaf90aa 0xb24559c8791563) (w 0x22a44688876956b 0x21e255cc52b156f 0xcbc1884abb8f4a 0x2a9c3974abd8542)) (q (w 0x2b06371803a957f 0x1e7c561c8e30e5d 0x1e9c40f4ac590e6 0x2b1e54482c4903f) (w 0x1da2564c5590aa5 0x1e7c4584acb8b9a 0x2b3e5138814959b 0x20843d487fb03d5)))) (q (q (q (w 0x20862ae87408ff7 0x1d3a568c55d0e85 0x23d2569c79f11ea 0x2b5e4718ad591ee) (w 0x155a56cc7330e9e 0x1b6c3b84adb8882 0x1ea4480876495bb 0x2b8620a853295bf)) (q (w 0x2002571c49f0b45 0xccc18748018f46 0x14242954ae58542 0x151c26e876495cf) (w 0x1f7647887dc95d3 0x2bae01980f30f7e 0x1d62576c2a306f9 0x137c3b34aef870a))) (q (q (w 0x19a45554af18ed2 0x1e84472872c95e7 0x1f6e47787da95eb 0x14ca57bc7a111c9) (w 0x1b043224af9882e 0x2bf6331873c95f7 0x1f62546ca8d0ecd 0x1aec01647d99142)) (q (w 0x2c0647b88a495ff 0x2afc3b24b0390aa 0x205e47b8816960b 0x1e963d288eb0e5d) (w 0x1d9241bc837072d 0x175c2fa8b0789a6 0x2c2e19987409613 0x17c2586c6570e79)))))) (q (q (q (q (q (w 0x9e401d4b0f8b52 0x2af60e78abc9623 0x1d9c480ca211201 0x2c5621d864c9627) (w 0x1da258bc6ef0edd 0x73c3274b198ba6 0x2c7630386409637 0x21d258fc6070c79)) (q (w 0x283c40c4b21941e 0x2bfe35c8afe9647 0x7aa592cab914f5 0x2a944514b278366) (w 0x1ffe47387fe9653 0x200a595c6cb0ec9 0xccc3a147a78f4e 0x2cb614782c89007))) (q (q (w 0x1162597c3ef088d 0x1c8429545ed8bda 0x2cce1c5835e9663 0x1e76019879d0f8d) (w 0x1ae401647c7912e 0x13462688b06912f 0x2c1e3e788ef0fc9 0x183c59ac4290c79)) (q (w 0xe941d18896966f 0x1f0c465883c912f 0x228a41ec0330782 0x240c43e4b3994fa) (w 0x220647388809677 0x2c6459eca8f0a8d 0x29a259fc4290ba6 0x2a944794b418daa)))) (q (q (q (w 0x18ba5a2c74b1687 0x1e8e43b87a31152 0x238a43bc33f0e81 0xedc58c48a9955a) (w 0x2d260d98654968f 0x2c4a5a5c6dd0c99 0x234442c4b4d8d7e 0x2d4657b872a969f)) (q (w 0x1caa5a9c9010ed1 0x2d5e3cf8b5591c6 0x81a5acc52b10e6 0x295c3954b5b838a) (w 0x2d7e2af855496bb 0x19325b0c71d14f5 0x11842ab4b638872 0x440674b658aa6))) (q (q (w 0x1b7c38c40cf864a 0x194436f81d896cf 0x342208b698c9a 0x2d2e2218b4a96d7) (w 0x74e36f81d30c9d 0xb925b6c1cf0411 0xea2183c181060e 0x106a1d4c3ab004e)) (q (w 0x21721d5c3f1097e 0x2254466485d91de 0x2dbe01986cf0f8a 0x2dc63158ab70a4d) (w 0x2d5c47a4b73881a 0x229a5bac74b16af 0x2de63158b779422 0x1b41634b7b881a))))) (q (q (q (q (w 0x23ac55d852896fb 0x2e0634f874a96ff 0x1e3a5c1c4290a8d 0x2ae4315478f8f22) (w 0x2e165ae862a8f23 0x14a25c3c40d0c55 0x2e2e2848b8980da 0x1cba472ca1111c9)) (q (w 0x1ec40124a118652 0x2e3e330864c971b 0x288631f8a21115d 0xb1a573c06d15cd) (w 0x12bc2444b9180d2 0xbda5c9c6810cf6 0x25c2a54b95851e 0x28e651c8032972f))) (q (q (w 0x20923c9c8f10f25 0x1c8a546c2f5151a 0x1e143aa4b99852e 0x2e7634f874c9737) (w 0x2e7e32b87850e7d 0x1824350840f0c55 0x2e8e0dd86409743 0x1d525d2c5b90e95)) (q (w 0x144c3c74ba78f12 0x100421084549753 0x2eb6205862a9757 0xb825d7c6c10c7d) (w 0x229a5d8c3330542 0x2ece5ce8a0f941e 0x174c3b24bb58c56 0x2ee6360863c976f)))) (q (q (q (w 0x2ae25ddc6230e4d 0xb325decb87081a 0x1dec3aa4bbf9512 0x2f0e252859a9783) (w 0x18b25e2c6090c59 0x1cbc471879f114a 0x2f1e0ea8650914b 0x28325e4c1d50ca9)) (q (w 0x2d743164bcb8a12 0x122442e87b0979b 0x5742fa47b1804a 0x2f462848528979f) (w 0x29ea5e9c33d0e7d 0xcdc1884bd596ba 0x2f661d8876897af 0x18f25edcb3b1029))) (q (q (w 0x14242934bdd8d7e 0x2f8635f871497bf 0xb1a5f1c40d0a4d 0x21f42a44bdb97b6) (w 0x2f9643880970f52 0x1e962a487a51109 0x18b25f3c0970a91 0x2cec4704be98d3a)) (q (w 0x2fb60cf82c897d7 0x21f43d488990be1 0x151c51f852690fb 0x2fbe2848429081a) (w 0x2fc643f88f711a9 0x2fce004800b0c45 0x1ea63d488d30e45 0x20a644288a11051))))))) (q (q (q (q (q (q (w 0x2fd630381bd0c7d 0x1cc25fbc6190d25 0xc743964b7f96fe 0x2fee47388b297f3) (w 0x239c4124bfd920e 0x23525ffc907104b 0x1c8c31f8acd959a 0x300e0dd863e9803)) (q (w 0xca602c06d0591 0x1a743154a8b9516 0x1e7c4398be2980f 0x1d92439c89b0f3f) (w 0x1e8645987a1120e 0x21da459c9010ec9 0x1a3c1c14c098ad6 0x30360cf8a789817))) (q (q (w 0x14e2607cbf30e4d 0x20c1a44c1187fa 0x1f41734c13868a 0x304602f8c10982b) (w 0x1d5a5eec41f17b9 0x18845384c178d3a 0x2bd657a88f894e3 0x1d92472c8e50e59)) (q (w 0x306e3a58c199686 0x234a60ecb430e9d 0x234e39181eb14c6 0x1532531c38b0e9d) (w 0x308620f8c1f811a 0x18aa611c08d05ed 0x227a612c53907fa 0x1b04459489f9142)))) (q (q (q (w 0x30a61508726984f 0x582615c6bf0e2d 0xcc3e188cb0fd2 0x234445a863c985b) (w 0x30c62a38883185f 0x152a551caa30e55 0x1f040194c338852 0xbdc52982f48f83)) (q (w 0xbce179864294a7 0x1e7e395879f11c5 0xb1a61ac429163d 0x149a43cc8791562) (w 0x1152454c72b1152 0x193a42cc8d110b2 0x308c2a94ab18392 0xace15987269847))) (q (q (w 0x111c005800d07ee 0x22be54a88ae986f 0x1dba54aca4f1105 0x30ee3bd8c398db6) (w 0x14ba61ec40d08a5 0x1b943b74c3f881a 0x310e02d81089883 0x17c2415c8431055)) (q (w 0x156c50d4c45823a 0x215e4738856988f 0x2422624c6910b45 0x239c3eb4c2f985e) (w 0x228448587648faf 0x239c4534c4b910a 0x31361548726914f 0x190243ac8e710e9))))) (q (q (q (q (w 0x1de43b74c4f8366 0x314e0618bd098a3 0x149a528ca5105e9 0xa4416247a38f46) (w 0x1f0c46587d498ab 0x232262bc033013a 0x2fc42a348c991de 0x4cc57f4c598e46)) (q (w 0x18f459c862a98b7 0x31761f884a49673 0x2362554caa90589 0x23bc3de4a499492) (w 0x1c8c566863c8f7b 0x2fc45f34acd8852 0x18244f34b999732 0x341594bf18c0e))) (q (q (w 0x30dc2ab42b38016 0x317e0ab8556986f 0x2aa60cf8aa91819 0x29d2630ca5f0ee5) (w 0x14da524c40d1492 0x292449a4a758aba 0x29265f889331272 0x318e148828f12c1)) (q (w 0xe9a632c3cd0075 0x4b40164c678496 0x2bf62b38afc98d3 0x2604635c50b17c5) (w 0x263a636c97d12f6 0x10344c74c6f98d6 0x1b8c1e4877098e3 0x31d6588865298e7)))) (q (q (q (w 0xec63bc1550b39 0x31e63b9876f0dc6 0x18f263dca5b0efe 0x1152528c1bb14a2) (w 0x1034008862b1606 0x259c4b289111607 0x26ac581892098fb 0x292463e8a511372)) (q (w 0x1cfc18b833d17e2 0x292635f869d0de6 0x442938aaf08a9 0x29243aa4a51881a) (w 0x111c1fb8727051a 0x154c2ab856b083e 0x31ec61d8afd186e 0xf3c52d8a5f0762))) (q (q (w 0x1dbc0ab8a731682 0x292652d803b0efe 0x1d62557c8d50e45 0x30de57f8b03874a) (w 0x2dc6206850b16e1 0x292463dc6e30edd 0x29263bf87730efe 0x1c9a63ec66517a5)) (q (w 0x181c5b94c7f851a 0x3206262850696e7 0xb9417081330111 0x32163bf873c9907) (w 0xe9a643c0ad0aa5 0x1c52644c0290056 0x322e22284e309d6 0x1da25e3c61d178d)))))) (q (q (q (q (q (w 0x1d3a646c3bf0bca 0x23e444e85bf188a 0x1cac5f5854c988b 0xd41e94c8f8852) (w 0x55c53943d387aa 0x4b4530802c87ab 0x16742cd825314c3 0x28744b14c918eb2)) (q (w 0xa5c1db835e9927 0x325e0e7830c992b 0x28ea425c8ef1095 0x32661c1837b025a) (w 0x152a64dc6070c7d 0x14444da4c9d8e3a 0x328624e83fa993f 0x154264ecc9d0c79))) (q (q (w 0x17344594ca38866 0x13d435b80329167 0x329636087648d6f 0x1b943bb4ca78b9a) (w 0x23dc47a874c9953 0x32ae5a1874c91eb 0x1d2a656c0971231 0x6241bd4caf8b52)) (q (w 0x107c23d4cb18316 0x5c06e4cb389de 0x32de0c181b0996b 0x32e6334857f0e89) (w 0xdea65dc05f058d 0x237c4234cbd844e 0xf9e1f3842e908f 0x2354303863d0e46)))) (q (q (q (w 0x234445a88e311ee 0x1e4c00348b591d2 0x235656a887e8f27 0xc6c17c88290a99) (w 0x1c6265fc28f012e 0x26d2660c713098a 0x1c743154cc38b52 0x176c2888546998b)) (q (w 0x9444a87b8998f 0x332609182c68f73 0x332e0348393058d 0xefc666c5d90ed1) (w 0x9a413382f4999f 0xe442de802499a3 0x334e3a6874b0726 0x16fc66ac3930e9d))) (q (q (w 0x32762148c9c99af 0xca66cc2470459 0x48c3a747bd8f7a 0x3376110837a99b7) (w 0x337e35886b30059 0x238a670c0610195 0x1a9401248f591ea 0x23c43d98cd30d4e)) (q (w 0x335c36380330f7e 0x1efe47b88ba8f67 0x168240cc8e71031 0x5c07348bb8d16) (w 0x23d647a872e99a7 0x291245ec8d11179 0x5c23d48d18636 0x33960d98a2a99c7))))) (q (q (q (q (w 0x139638984e50e35 0xeba673c4430ca9 0xaa464b4ce98056 0x69c0d5822c99d7) (w 0x317625f8c5c99db 0x29ba65bc243196d 0x18740e94a6f8c32 0x32e61a08cb883a7)) (q (w 0xc1a57dc60f15f5 0x16c60743078556 0x33be39789e0981f 0x1a59cc6071671) (w 0x1e6400347978f2e 0x1e3cd80068f33 0x923cdc7b70049 0x1eec01247b58f6a))) (q (q (w 0x1ede3e18032804b 0x49a019c7c50065 0x1fac0bf41278fc6 0x5fe3f6817e8f77) (w 0x146a1f6c84507d9 0x2364391451b90de 0x1f1646b87228f87 0x1c8a3f1c8db0e45)) (q (w 0x2284442472391ba 0x1fb6450888e8fd7 0x20d21f6c8a107d9 0x210c0bf48359086) (w 0x210e481888882ff 0x20c23ddc9030f75 0x23dc445483191ee 0x21be47b8aae908b)))) (q (q (q (w 0x1f3a3e2c8e70f89 0x23bc3f947cf91de 0x201647788048fe7 0x1f2241dc8ef1075) (w 0x23c440347c991e2 0x217e478885e900f 0x1eba442c8f11181 0x237c3e547af91be)) (q (w 0x1f4e46f87d28f97 0x1e5a3f8c8df0fe1 0x232c431479791be 0x1e6e465879a90c7) (w 0x21923dbc8cb0f6d 0x22543cc4865912a 0xce44a80328f33 0x92003c841000d))) (q (q (w 0x186c5b540259082 0x22260ce8a789083 0x91e34982470d35 0x3a445c4a107f5) (w 0x1d0a447c2ab055a 0x22862b988958cba 0x128424c84190a65 0xb8c12781ac9183)) (q (w 0x235e03e88cb85ca 0xbe246cc19f14fd 0x2c8c3a648db8a86 0x2415388d691bb) (w 0x237e120869491af 0x1c9a473c0b3061d 0x188400748ef854e 0x247404b896a91e3)))))))) (q (q (q (q (q (q (q (w 0x240e30d864c91ef 0x1c9a557c61f0e4d 0x1da25b5c621054a 0x18243154cf1876e) (w 0x33d634f862a99e7 0x33cc4f94cf797e2 0x33ee34f89f299f3 0x33c44b14cf999f2)) (q (w 0x33fe1db896299fb 0x2752680ccfd12f1 0x2eba681c9df0b52 0x19643264baf8c1e) (w 0x1a6c123822a9a0b 0x342666f86929a0f 0x342e1148cdf0d29 0x25cc4c48cf113ed))) (q (q (w 0x27942d489da9313 0xcac00881ee9a1b 0x344634f89709a1f 0x344e19183211219) (w 0x344c496832b1221 0x345604b854c9a27 0x11ae235846f0e29 0x275a64cc2291931)) (q (w 0x1a5a68bc9e10b52 0xa5c17a4d198436 0x273c2e489da9a37 0x174c4e14d1d93ca) (w 0x176c4e24d1f8b9a 0x347668e8d1f13a2 0x347e495831d1259 0x347c1908327128d)))) (q (q (q (w 0x252a690c72d1a3f 0x28e2691c931064e 0x34962f88b090b6e 0x1c2693c5110a91) (w 0x1040618a130f92 0x164c2a484dd0236 0x142c2a385290be2 0x25544a989510b4a)) (q (w 0x183450a4d29929e 0x3b41dc8d289a57 0x2a9444f85930ed2 0x23ac55688451676) (w 0x1cac45988e311c2 0x25544a985a50a16 0x284a694c327129e 0x21d44464d2d8fba))) (q (q (w 0x44c08d85930a52 0x13443db87e902c2 0x142c2d285ef0be2 0x34c63f281609a5f) (w 0x454036878f01da 0x18342c985f10082 0x28ba699c5290c16 0x10408a8d35870e)) (q (w 0x14a416285930c1a 0x2114437840f080e 0x238c4548aad102e 0x1cac2d283270522) (w 0x276c4af819f0a22 0x25144c689cf1382 0x34de68e89f713ca 0x34e648f8d2f1239))))) (q (q (q (q (w 0x271a695c60b1a55 0x277a69dc9c90dca 0x172469ec9dd0dca 0x34fe30386091a76) (w 0x26dc4da85c91365 0x254c2e489509a83 0x21ba6a2c9551a87 0x26e26a3c8e30c0e)) (q (w 0x103c2934d498c0e 0x2e346a6c5b71a97 0x1bc03383870f1e 0xb2462a860b0c1a) (w 0xa44556881710de 0x354634e87549a9f 0x197439f4d538c66 0xc5c20689c7134a))) (q (q (w 0x21bc6a785270c0e 0x21426aac291155a 0x1354003c431000e 0x122c43187e89aaf) (w 0x17c4266886382c2 0x151c59d88990bde 0x1b403380ed1aae 0x1824206840f00de)) (q (w 0x1644303860b0c1a 0x21bc2938bd10b26 0x142c1488aad108a 0x1e6c3f44d598b4a) (w 0x1b41c38d5b82c2 0x2f4462a80eb0952 0x2aec40f85930b22 0x1f143f18723111a)))) (q (q (q (w 0x35760cf850b0522 0x2f442068067000d 0x183430586070a4e 0x3bc2548d34800f) (w 0x164c2c88c5501d6 0x21c443d8843103e 0x3574305860d000e 0x34d6267819f0a16)) (q (w 0x3bc0b08b070139 0x1f12583c13b01d6 0x164c4468875000e 0x34d418c8325160e) (w 0x17bc2f884cf0276 0x21fc44d85470a92 0x142c14885a51ab2 0x2bbe5778c549a6b))) (q (q (w 0x19744d4840d1aa5 0x277457783170e7e 0x2c0440b886f0c0e 0x34d44cb4aef8522) (w 0x24126a9cd1d1326 0x35766788d5990de 0x354e4ca8d531261 0x26426afc7d30f81)) (q (w 0x18346ab4d539aa6 0x1a8c4444d618c0e 0x355c43087b50916 0x3584437829d0f2e) (w 0x252a430cb0109aa 0xce439f4d539aa6 0x11c08980f09ac7 0x103c27a4d658276)))))) (q (q (q (q (q (w 0x21d46368527089e 0x1f846b28593111a 0x9a43ce87b710da 0x1da43b284cf0276) (w 0x151c2a485ef0be2 0x169443f889b120a 0x25f44c189810a16 0xa4c3cb87de9acf)) (q (w 0x35840a0886f01e2 0x3c26b4c5470a92 0x13641348d2d9a5a 0x1da43b285f1027a) (w 0x1fac59d890b1132 0x101c03780671ad2 0x2f442c98591089e 0x2ab44228c6d0a4e))) (q (q (w 0x25fc2d2850b1ace 0x25f44c689491302 0x1dcc68e8d531306 0x24ec0cf8aee9aa7) (w 0x13540034aef93c6 0x151c57785a50b22 0x21d444087c5108a 0xa442848907120a)) (q (w 0x279469a8944800f 0x2182003c0070ed2 0x103c203811b007e 0x15242c885f1081a) (w 0x227c2938bd10a8e 0x242c43a8881108a 0x1da42d28907120a 0x1c4af892b12aa)))) (q (q (q (w 0x2412003c9950a12 0x67c28585a51aaa 0x270c4a889c50ed2 0x347400389cf126e) (w 0x19c6b440079322 0x1644227840700de 0x31b45ef8bd10b26 0x241c55688451102)) (q (w 0x16943b48d670a16 0x26344a4898112fe 0x2bbe68e898312fa 0x24ec4f08d2919dd) (w 0x33be694872c98db 0x21ba694c93913ae 0x35844958d678522 0x33bc49b486190c2))) (q (q (w 0x10344304d699396 0x46c01f83e50956 0x14a42c885270be2 0x26f2430c8450b4a) (w 0x1524430893519de 0x34a46b485110a8e 0x220457b889f18da 0x241c482890b10ea)) (q (w 0x2bbc0038d370ed2 0x182469e40079a3a 0x294c49e4aef8c0e 0xc5c19c865d125a) (w 0x24cc2bf87410e7a 0x1b42068407121a 0x294e28485290a4e 0x182449e86e5127d))))) (q (q (q (q (w 0x133c5294c6d8c0e 0x208c44d8abb0bde 0x31b443787e318b2 0xa4469a894318a2) (w 0x265c4a585a50a12 0x271a529c9950762 0xce432e89691486 0x15fc3a0873d062e)) (q (w 0x1b4206891b134a 0x34ea677c5290a4e 0x21c43d486070c12 0x16946aa882319de) (w 0x31440cf850b0522 0x24dc4e18951138a 0x294e1d88a53139a 0x18244dc86e51375))) (q (q (w 0x294c4c84d298c0e 0x21bc577876e94a7 0xc9c148872f11c6 0x2bbe49d89e112aa) (w 0x31b669a8c6d0edd 0x15242c9831d160d 0x1fb42f8872d1422 0x1f8c44c88e10fd6)) (q (w 0x34d44a08c6d0f52 0x2c1e14885090b4a 0x31b63978d4f11c5 0x275c69ac19f064e) (w 0x14245838d379272 0x151c4308548960f 0x23ac5568b3b113e 0x254c39588e311c2)))) (q (q (q (w 0x14245778b0712b6 0x67c2858c6c90c3 0x270c4a889c5064e 0x218643089cb126e) (w 0x238c4378d290edd 0x144414883270e5e 0x26d44d9894f137a 0x21865298861126a)) (q (w 0x256e4cb85c91329 0x1ea4411887119dd 0x142c2d28d3f1aaa 0x270c4e28c51033e) (w 0xec44ad89cd126e 0x24da4adcd450522 0x2bbc2e489cb1a6a 0x142469b4a538a16))) (q (q (w 0x351452989d11386 0x25e44308d4112b6 0x1e6a983b1000e 0x1afc4cc86570c99) (w 0x268430386050eca 0x10c2430c41f120a 0xee43b284dd1516 0x21fc430854692b7)) (q (w 0xc9462a48618a22 0x2452529c35302c2 0xc5c19287410aee 0x67c3ac838518aa) (w 0x21864cf8861102e 0x315401f832500e5 0x169c5c683870596 0x294a577c2910b56))))))) (q (q (q (q (q (q (w 0x2bbc2c985f101d6 0x1edc3de87cd0fd2 0x51c1dc876509ba 0x294e6a8862c8fd3) (w 0x294a577c7cb0f69 0x2682529c9f9033e 0x1fb448285490fd2 0x316444c88150fd6)) (q (w 0x21843d487e310de 0x67c14885110a3a 0x1e4c3e8809c90c3 0xfc18c832501da) (w 0xe141658c5506be 0x220441885490eb2 0x2c6448389051032 0x182c0cf82910a22))) (q (q (w 0x1f464cf89a10c1a 0x228c482876914a5 0x14443e887a910de 0x1f4649888610522) (w 0x252a430c0ef145d 0xce43a047d18fa2 0x2454583c57714a7 0x1f463e8899698a3)) (q (w 0x31b63a083391229 0x2652677c6570e7d 0x1f4668e89930fa2 0x1da2694c7e90a91) (w 0x227c2a385490fd2 0x205c4228b3b154a 0x1cb447188e111d6 0x14740cf899d064e)))) (q (q (q (w 0x26844ca89310e3a 0x1cb269ac9971a3a 0x34a462c4d3b864e 0x1fac3d488151132) (w 0x24143b487e30fda 0x67c148851110de 0x1c941874d298a3a 0x34a439589409a7b)) (q (w 0xa4428887a911c2 0x27dc69d89449a53 0x14443d488e11a52 0xee451c4d298522) (w 0x34a44ca4d3f8776 0x252c68e89971a6a 0x284c3508a369a53 0x34a44c94d358c5a))) (q (q (w 0x1e1a680070fa2 0x1d923e8c4eb0889 0xedc17b4d29920a 0x1cc3e587de9a8b) (w 0x16942944d5181e6 0x21745c64d5380da 0x145c0768a149aab 0x6ec5d74d698a32)) (q (w 0xe1c0cd82c49ad7 0x35b6056830e870f 0x24f64f48d3b1279 0x169c6b7c4f30bdd) (w 0x6e40db8a149ae3 0x35d628b886e9ae7 0x157c6434d778c2a 0x18bc60882c89af3))))) (q (q (q (q (w 0x1d7a6bdcb01102e 0x18b4162869d070a 0xc9c1488609033e 0x1cb447188171602) (w 0x67c6bd475f864e 0x35ec2ae899c9afb 0x35fe0cf86090522 0x35fc18b88211339)) (q (w 0x2c344cc4d7f8ebe 0x1d94360899d0aba 0x35fe3af8d7f120a 0x274a6c0c55d0e79) (w 0x35ec4588bb9161a 0x15443a0841f062e 0x275c304819f0aba 0xa443af8d7f0b9a))) (q (q (w 0x1d7e4d08007133e 0x24c26bfc3bb0ed1 0x348c396475f8ebe 0x361635787549b07) (w 0x26526c3c99f1336 0x944634d898b9a 0x12e451b4d8b8d5a 0x361a6c6c62f1426)) (q (w 0x14643cb475f8ebe 0x265c3af894a9b0f 0x363e036890c8ebf 0x21bc6c8c50b1321) (w 0x229c60b862c9b27 0x1c746a74c17920e 0xe1460b89051322 0x67c483881918aa)))) (q (q (q (w 0x142c2d28be2982f 0x159c48c891717c7 0xc5c19287410ad6 0x305e4838875182e) (w 0x353e286850f0f1d 0x1f1260bcc171329 0x142c2d285cd1a66 0xa4460b89bd13ae)) (q (w 0x2414422890710ea 0x2e2260bc90b113e 0x340255ac06d156a 0x1d0418b8ab518da) (w 0x36561928ab49a67 0x365469c8873122d 0x67c699856b0ace 0x164c1a982c690e7))) (q (q (w 0x21c443d8843103e 0xa44192806d1712 0x21ca1a9c5a50a16 0xd344c8850b0b4a) (w 0x1da41dc83bb0522 0x305c6c48995133a 0xd4c6974873933e 0x305e3b483b90776)) (q (w 0x148e38e85230c5d 0x67c69b8d2f8592 0x205c58087290522 0x34ce193872f11c6) (w 0x23ac552889f182e 0xc9c4c8872f11c2 0xa441c34c179262 0x28da69bc327070f)))))) (q (q (q (q (q (w 0x26d269cc5bb0b6e 0x21cc60b85cd1a66 0x26843af80071262 0x1b4c3264007932e) (w 0x21ce2d68d4a8ebf 0x1d52003c0071295 0x1046a84c179922 0x2bae1318aea9923)) (q (w 0x1e0038c17133d 0x3152699c19f0c65 0x26726a8c19f1512 0x1b2469a4d95864e) (w 0x1b346c64d358c12 0x36360cf8607181a 0x27aa6cbc01108b1 0x343c4d788b5188e))) (q (q (w 0x21446bc8283124e 0x25d43de879d101e 0x20043b38a1d0772 0x27344708aa511d2) (w 0x11045a481ea90a3 0xab4493800f0022 0x311c4d78d790556 0x2d266688b6e916b)) (q (w 0x186439388b512ea 0x34d46c689f113d6 0x35441c488510d7e 0x20045808291033e) (w 0x34dc4708a2711d2 0xc9c39688e3102e 0x175c2ec894313ea 0xd7a428c5d3139a)))) (q (q (q (w 0x26fa45ac2c7022a 0x1bc163485190a2 0x24326a8c2910712 0x14242a44d99812e) (w 0x188410f86949b37 0x367e2b3847c9b3b 0x27226d0c06d187d 0x10343194da38c12)) (q (w 0x369e074859c9b4b 0x34e46d4c4d10bdd 0x36ae3f287e70f7a 0xbdc6688d5f013d) (w 0x143420185269b5b 0x143c0338b7e8807 0x13cc2b4898e9b5f 0x58405685f70aa6))) (q (q (w 0xb240368db1922a 0x100c6d78797032a 0x284c3f28b8d1a72 0x324c1dc87bd0f82) (w 0x227c55682910ece 0x205c1c38d5111d6 0x1e5a6d9c72f11c6 0x2e3469c84031b5e)) (q (w 0x36d63de87c11426 0x36d21f1c3e310dd 0x36d639788e3155a 0x97612e826703d1) (w 0x2d862068b610a4d 0x79a6dbc1c303d1 0x13cc0bc80150506 0x58407985f706ca))))) (q (q (q (q (w 0x203c5c687dd1a72 0x1ef450987ab0fca 0x17642eb825d1b6a 0x200441887670ed2) (w 0x227c4708aa511d2 0x19c1c38d5111d6 0x238c40b82c900da 0x34926dcc2910e5e)) (q (w 0x14aa692cdab02c2 0x110c01d4dab881a 0x36f620f8b1e9b77 0x294a6dfcdbb0aad) (w 0x14244e74dc18ad6 0x37164118c229b87 0x33a6e3c1890455 0x442068b610bda))) (q (q (w 0x206c5a78a4700da 0x33e40e87d91576 0x1e4a050c0470141 0x277a2f6c50d0a1e) (w 0x174c6cd4dc98d82 0x373630681c29b97 0x1e4a3cac60d0f29 0x18c201cb8d0806)) (q (w 0x17b45bf4dcf80d6 0x1ef45098d391b9e 0x2c5632c8b149b9f 0x1e4a6e8c40d08a9) (w 0x103c2038b8d00ca 0x34e42f68b7f0a4e 0x2562032c7bd1426 0x100c5094dd38c12)))) (q (q (q (w 0x175c6d444038f7a 0x19c201c4031b53 0x35441c382c7032a 0xeec148838b18aa) (w 0x23e440c88750772 0x23f444f88f3154a 0x37566ca85b914c6 0x1854079821506c5)) (q (w 0x1e5c3d487db100a 0x19c2908b8d0f6a 0x354416384bb032a 0x298c3a68d3718aa) (w 0x238456a88171062 0xc9c148838b11c6 0x37544f083270e5a 0x37561dc83bb0b12))) (q (q (w 0x25042dc8b5714c5 0x23626eacdd51276 0x376647c8dd79032 0x37762dc8ddb94c6) (w 0x284c3ca85230f89 0xb2c03388a71b52 0xeec148838b033e 0x2a9447c88190772)) (q (w 0x298c47e889f11e6 0x68420145238b72 0xb1c0338aa50332 0xeec1488c551aa2) (w 0x6642f644038772 0x1b45c482cb1bbf 0x1ef4509882d065a 0x100c39482911b52))))))))) (q (q (q (q (q (q (q (q (w 0x2064552889f0a46 0x23e447988fd10ea 0xeec1c585b914c6 0x2caa196c3b9076e) (w 0x151a201c5e3167a 0x178c574452389ba 0x2ba652787c2905b 0x1c6ea832d132d)) (q (w 0x143c0338528865b 0x14a40ca85ec9bab 0x15ac6434de18596 0x379603782ca9bc7) (w 0xb2c29481750bd9 0x284c3f080f300de 0x21d42c48dd50f6e 0x98c1af88f91032))) (q (q (w 0xe2c148882f06ba 0x1da42eb85d90ece 0x16e453188f3154a 0x37a633b82149bcf) (w 0x20526f5cde31325 0x2a5e1c38235152e 0xb2a6f6c7db1719 0x7c0cd80f300ce)) (q (w 0xd740be8677042a 0x20643e2882f06be 0x66e14888f911e6 0x20ca33bc6ab1719) (w 0xe2c131835d1bae 0x375c4834def8522 0x265a6f9c7691be3 0xcb6003832d1bce)))) (q (q (q (w 0x26826f3c13d0be1 0x5842fa432d865a 0x2a2469b4df589a2 0x1f9c6fa8a129bef) (w 0x146a3f3c907113a 0x28da28dc001000a 0x1f840794df58d56 0xb1c3cd80411bf3)) (q (w 0x36da6fdc291070e 0x3cc1418001033e 0x204450987e11656 0x1fd651b879b0fea) (w 0x28dc50985d70fcd 0x1cbc4718817070e 0x145402385489b6f 0xe1c0ca8a2e9bfb))) (q (q (w 0xeec6db4dff98aa 0x1ecc3b24db78772 0x284c40685d7042a 0x65451b87b906c6) (w 0xe2c62a83871bf6 0x335c1dc83bb0522 0x241c4198a630b7a 0x8d46d383629c03)) (q (w 0xe2c2eb8a13146e 0x380e1dc83bb0522 0x1a5410687f506c5 0x284c595893d0c32) (w 0xeec2c48291146e 0x20cc34e83b9076e 0x1aac48387650d7e 0x380c3b287b313de))))) (q (q (q (q (w 0x335c1dc83bb0e5e 0xe2c3a68a630b7a 0x206c40089071066 0x1624700881f11da) (w 0x38023facdd91bae 0x335c6fa493d91f2 0x298c2de838b0e9a 0xeec70187e71bb3)) (q (w 0x1d3466b88330772 0x23e453185bd0716 0x3cc0508ce09beb 0x1f5451b823506c6) (w 0x17ac3db8a130fc2 0xeec14885d70ba6 0x284a050c3b9076e 0x33861dc83bb1bb2))) (q (q (w 0xff40f48dcd0c5d 0xd8a6e6c55d0a66 0x3cc0f3879702f2 0x151c04880c50a26) (w 0x67c6e689930a9a 0x1f6c3f988130506 0xa445c687b90f6a 0xedc1dd838b0d56)) (q (w 0x13742fa89910772 0x162467084d11656 0x1d3453185bd19ae 0x2843b28b3b0716) (w 0xe2c3a68cd70b12 0x1f646fa8a630b7a 0x205440e8a471002 0x23e4483893d1036)))) (q (q (q (w 0x2862c48833113a 0x17d2062c6710429 0x36a426885bd1ab6 0x15dc48d41e78bae) (w 0x375c05047f38aba 0x35e44e540a18fea 0xfbc00747f58ba6 0xaac1568533103b)) (q (w 0x20ce056830f16be 0x1c1968d950141 0x37360cf82ca96bf 0x79e51b81e71425) (w 0x375e01f85150a91 0x33fa6ecca0f0e99 0x26441928c5198a2 0xcb400380a116be))) (q (q (w 0x174c6bc89368143 0x151c025809c96bf 0x157c4194df58a9a 0x35be2de8d6e9067) (w 0x1ca050c0a11261 0xa4454b4aef95de 0x20c46fd835e952f 0x1d9c48389051032)) (q (w 0x2a5c51b8a131bde 0xe2c531874d0b7a 0x37be2eb85d90522 0xd743b3806115d5) (w 0x20bc55282c706be 0x37bc47c88f31032 0x175c2ec82910716 0x335c5918cca9c07)))))) (q (q (q (q (q (w 0x206441788b49647 0x22d666b88f911e6 0x17d4066801109e9 0x16246f78df29997) (w 0x1f2c70180729be7 0x1042ec80f30fbe 0x2a94163835f0ed2 0x23e44798819105e)) (q (w 0x1624148838b1be6 0x4e466580728fbf 0x21ac3e580310282 0x28dc3da80411bf6) (w 0x20c444f82c706be 0x241448587d71032 0x2a5c6f78769120e 0xe2c531874d0b7a))) (q (q (w 0xe2c45a47d78522 0x1f5e3eb88b58522 0x24923efc8b50fbd 0x1d023fac9730fea) (w 0x1fce2e987f50fe6 0x67c165804100e5 0x16f411a87b50f96 0xe2c5318cd70e9a)) (q (w 0xd7c1ae8ad50522 0x241c48288191062 0xc9c19287f30ed2 0x26443ef83170632) (w 0x24323efc2910716 0x1fce68f832916be 0x1c05087df1261 0x1e6c44840a1865a)))) (q (q (q (w 0x2844cb432d8b8a 0x13c421284568143 0x7b23faca130fbf 0x2844d04a9784b6) (w 0x50402380f28143 0x27dc583892896bf 0xc64193832512ee 0x298c5a187689997)) (q (w 0x37ce2d485cd1bdf 0x46e3de811b1a61 0x2652698cda90be2 0x23fc5318dfb8b52) (w 0x1c702c8d9103e 0x381e49889970142 0x3472661c5b91985 0x12c44314e099b82))) (q (q (w 0x218e29385f10bde 0x136433a83eb01d6 0x142c3e285910b26 0x173443a83bb0522) (w 0x26542e687651322 0x23f44218aa5113e 0x330c53188f911e6 0x38366ca8e069c17)) (q (w 0x383e4b58b071239 0x1c7058c511c19 0x314670383250142 0x1d9426c80ef1a55) (w 0x210c55285910b26 0x298c47c88f30f8a 0x38244db85af0a16 0x25b44f0891f160e))))) (q (q (q (q (w 0xeec1dc8c5113a2 0xc640508291000e 0x31467038325064e 0x37ba695cb4314c5) (w 0x24747078e091986 0x37be6f9896b13ae 0x26dc3b485af1a55 0x278448f8b071c12)) (q (w 0x31446f789d112da 0x1c18c8327064a 0x31464988e070142 0x1f9443186170f1d) (w 0x17c42f78161099a 0x3ac07780ed07d6 0x24a470485910b26 0xc943e2897713ee))) (q (q (w 0x37742858319064e 0x21d44ed89e50522 0x227c479884311f2 0x3b66868a6311fa) (w 0x332c4a28d0d1bb5 0x31444a280ed1382 0x28da003c0070142 0xeec1dc8a130d52)) (q (w 0x3b625e85068143 0x1d32266c1bb1455 0x28ae1c688638d56 0x36a41c684b51471) (w 0xeec3a7874b0bde 0x252a628c7690772 0xa5c6a24007800e 0x34ae35588889997)))) (q (q (q (w 0x351626884dd08ad 0x376e1dd83b91425 0x1ef451b87e51b61 0xee42eb85d91bb6) (w 0x17646d9899c9b63 0x36ce18b87630bae 0x36c62e98db11325 0x26746eec3271bed)) (q (w 0x3a6d8c89d1b62 0x3a42d18def87ea 0x22c06e815b024e 0x44418782ab055a) (w 0x746d980ad0aae 0xec405685530ad2 0x3542045c06f0712 0x49e193872f14aa))) (q (q (w 0x49c492808b1395 0x34ec4ce408b8ba6 0x22c6d8492595ee 0x67c6dc408b924a) (w 0x16244ce8925864e 0x3492045c9910116 0x272e69d88eb113e 0xee41dd8ddd024e)) (q (w 0x26444ce81278ed2 0x22e498808b1a4b 0x205c16481951b9d 0x28446ee88e3155a) (w 0x36c603683250522 0x36ce471881717d9 0x1b419282911422 0x2e426fbc99d1b73))))))) (q (q (q (q (q (q (w 0x26425c8c2910712 0x381e4988df79bee 0x36c4475889f1b51 0xee41dd899d1422) (w 0x22a6d8c9910ed2 0x33fc492408b9c0e 0x2fb2703c589133a 0x289c6d682f7007e)) (q (w 0x238c4708e09902e 0xc9c1db8a1d0e5a 0xa4470389bd12ce 0x37dc2e985d70bb2) (w 0xb240b985ec9c0f 0x33440368b891426 0x205c5138dad1a36 0x36bc47188e1155a))) (q (q (w 0x347c39783b7143a 0x381c4a08935125a 0xa442ec85d70ba6 0x259c6d881269283) (w 0x25046788989125a 0x2492045c34d0116 0x16246ee8d391bb6 0x24c44c8899d0bae)) (q (w 0xeec6ee89ca824f 0x21ba492c7690772 0x24944ce49418f2a 0xe2466449258b76) (w 0x37dc49289909313 0x22e04581271262 0x1da41a98db913ad 0x36244988d251322)))) (q (q (q (w 0x514575408b8116 0xb1c1af835d00ce 0x36cc69d41278522 0x22e045899686a7) (w 0x2454492cd791325 0x275e1db89cb92c6 0x67c69a4aeb8ba6 0x1d74664c6af1336)) (q (w 0x1d9c1af83850712 0x175c2ec829115d6 0x238c4188b011bba 0x1aec3ae4aeb9a76) (w 0x20425f8385005a 0x14dc2998831192a 0x35e42af88e3125a 0x1fcc49b890d0e5e))) (q (q (w 0x166c07485d315d6 0xedc61146bb8b3a 0x157c4708975144e 0x27341938d3b1af2) (w 0xa4435d8943124e 0x382450e46bb8ba6 0x25ac47188e1076e 0x24746bc83271a76)) (q (w 0xa4435d8d1d1272 0x174c2eb85d90b9a 0x1fce14889888d77 0x1d7235dc6bb0115) (w 0xe1425289898d6a 0xfc425f82c7006e 0x17c09580530212 0x14cc29b859d0b36))))) (q (q (q (q (w 0x1cb45148d1a95d7 0x4ac0434a298376 0xff42ab853b0166 0x13cc22b8459083e) (w 0x34fc611c0c10022 0xedc2eb898f12c6 0x174c4c9855b0b3a 0x2e44148834d15d6)) (q (w 0x2d3c2e689950652 0x1cbc471881711d2 0x332268fcddd0652 0x1d7458085d70bb2) (w 0x1674074835f070a 0x205c5c888310522 0x347c3b389950652 0x238c2e6808b1bba))) (q (q (w 0x24c435d83290e5e 0x1aee045851d10a2 0x2672428c12b0a75 0x13cc2fa46bb8d76) (w 0xb1a0b0ca3702c2 0xa441c487f31a62 0xe263b483b90776 0x1ef425b84dd08a5)) (q (w 0x58427987e50bde 0x263c1c48db70fce 0x2d3c44f8aeb0aea 0x23a44758af7102e) (w 0x24543978ddd11c6 0xeec3b28291069a 0x58619387690772 0x446118d451a7d)))) (q (q (q (w 0x21a1c4c55b131e 0x1b3a3f2c12b00a6 0x23340cf8d8d1a6a 0x30c5f647e78066) (w 0x1f9c26e8b090a9a 0x1d9414883891326 0x2c046ee83b90776 0x238459d88e9169e)) (q (w 0xc9c47188171722 0x258c50888eb113e 0x205c5758cf10ed2 0x16740b08a1111c6) (w 0x5861938291069a 0x151c305863712b5 0x1d94148851110de 0x2cec47187690776))) (q (q (w 0xc321c4ca1111c2 0xaac1a5803b03a2 0x10cc05a80b3001e 0x156c2a88553086e) (w 0xec422783891326 0x33c43b489630182 0x35146b88d3e8713 0x26541c4898f0022)) (q (w 0x205c5a7889f1722 0x377447188e911d6 0xc9c3b487651422 0x15240cf87e88713) (w 0x211459d889f0a8e 0x238c47088eb102e 0x275c4ca872f0a22 0x22c28e81610712)))))) (q (q (q (q (q (w 0x22e19386bb0ed2 0x3a0b0c1d70ca9 0x36a461643898942 0x22c49846378be2) (w 0x1aee00884548117 0x2674003808b0f19 0x1f9e07585928117 0xaac3f4c6210e4d)) (q (w 0x22e045899692b7 0x26724ebc3b71489 0x1f9a045c08b1202 0xab439347e78b56) (w 0x22c3a3878c95d7 0x1e144cf408b800e 0x2fb627384a49613 0x29d4611c7e50b39))) (q (q (w 0x1c584808a9993 0x347e1c2875c9613 0x1cdc32782ff0e4d 0xe1c51b42ff8c32) (w 0x286a39bc3251722 0xfa42184b918ace 0x34962f6886e87d3 0x151a44ac57f1129)) (q (w 0x4bc0b54d3b8a12 0x33826c4c0e301ca 0x380440d8b4f1a8a 0x16f433b481b91f2) (w 0xe2c5318cd70e9a 0x351659d88528cef 0x363629b805f1b99 0x266c59582ff1331)))) (q (q (q (w 0x2a9447f87b319c2 0xee41dd8815103e 0x205456f86bf19fe 0x1b2c05042ff91b2) (w 0x195c4cc8aa90d56 0x1fd2050c38b0522 0xc9449e873710ae 0x16f400883b90776)) (q (w 0x2a9440d47f594c6 0xc943fa88151032 0x144c2a347f58022 0x34fc6ff84dd1037) (w 0xb1c1c38d6f00c2 0x23f440c8881113e 0x264c4c787f511f2 0x2843a1855d0ae6))) (q (q (w 0xa441928b230716 0x2846f887648143 0x3814192858905fe 0x2b543eb40a1864a) (w 0x2846f98769120a 0x2caa050c51d064a 0xbfe3658427185e 0x20643178c110595)) (q (w 0x1ef433b88f9114e 0x263c0cf860705fe 0x1d0c32b86631332 0x33fc48a85770672) (w 0xe2c14883bb0772 0x24542bb8d8c870f 0xe1c3b489071032 0x2861c582910142))))) (q (q (q (q (w 0x26544c98d791991 0x1734701438799fe 0x19de14883251646 0xd7a3fac3191395) (w 0x206441782c71922 0x22d43eb88f911e6 0x174c1c386770fea 0x147405085cd0bb2)) (q (w 0xe2c0458291000e 0xc945be40079612 0x34c42e98dea8143 0x24546d48ddb1bc2) (w 0x2064552889f0142 0x23e447988fd10ea 0x264467f85b914c6 0xe2c14883bb0772))) (q (q (w 0x3cc0ca8de48143 0x1f840cd850f0bda 0xcc3db8a13101a 0x98c1af88f91032) (w 0xa44479882f06ba 0x1da45788767028a 0x23cc4178aa506be 0x37cc4c885b914c6)) (q (w 0x22c14880070142 0x265c4988b090716 0x22e0be80c4800f 0x27a050c55f0a6d) (w 0x156c29940c5807e 0x66e210881a82fb 0x14ea1c3c0071341 0x252a33bc59d0fca)))) (q (q (q (w 0x12fc20c4387870e 0x6dc31f47d787e2 0x6ec68d47f58c26 0x24f62b48c86916b) (w 0x220443a8c531b35 0x31146b78b8c9397 0xe3c3a74adf913a 0x1d0a591c5bf1613)) (q (w 0x1c742a34b7d8cae 0x30be2148c118c7a 0x264a50dc5611435 0x321a629c999188e) (w 0x33864c98c918aca 0x21ba698c02510d9 0x9641414d8d8c1e 0x5212cc1ef03d6))) (q (q (w 0x291c3e14daf8f56 0x36ce559852a9b63 0x36aa2f3c7c70bcd 0x37423e3c50900da) (w 0x176c4ca4dab8022 0x17f26dcc9931b6f 0x2aec3f14dcd8f0e 0x20d641a88fe9577)) (q (w 0x23fe47988430b21 0x8523d2c5090f49 0xb1a6e8c1750462 0x28460368a1114aa) (w 0x21a52ac7890eb1 0x142c2c94ddd80a2 0x3796369864e9bc3 0x341a6f5c5df1655)))))))) (q (q (q (q (q (q (q (w 0xcdc1034d078e4a 0x10842a54df1839e 0x99417c44218a26 0x52c5094df385ee) (w 0x18740074df789b6 0x2da700c61b1bff 0x2acc2944e0382a6 0x2ace1c585af058e)) (q (w 0xc32702ca371bed 0x8ec7024e078666 0x21ba704c4b7024a 0x218a705c60d0526) (w 0x18643af48638722 0x28b60cc8a2c8ebf 0x383630682930f89 0x37326d8cdb10c55))) (q (q (w 0x13142fc4dcd8262 0x1d641298dcd005a 0x23042d044c58eaa 0xb12460c5370fca) (w 0x229c40c862d0e3e 0xe0413a8cd89b9b 0x5e41094cd995da 0x9141c1425f84be)) (q (w 0x21bc4114e0f86fa 0x384e2e88d149c23 0x18aa70ac5110f89 0xfbc2264e17914e) (w 0x1b443c852a889b 0x142c6a948798a12 0xe8c1d2802c9aa7 0x10ac2168a149c33)))) (q (q (q (w 0xa401386bc9c37 0x387e04182e29c3b 0x2643cb4e21867e 0x388e0dd861105f2) (w 0x14da5e2c1a11789 0x28fc5c44e258ab2 0x23ca51fc50917ce 0x101c5174e278f52)) (q (w 0x19a43a14e29881e 0x190404a8d729c57 0x38be35786929c5b 0x14240368bdb17cd) (w 0x21e6206887897b7 0x38c63f187eb172d 0xb1a719c8f90e99 0xd043a048dd91ba))) (q (q (w 0x36ca71bc56b1c6b 0x103453d82c90e3a 0x33c1644db3833e 0x18343c740cf833e) (w 0x13bc6154e398c16 0x116431f869d0502 0x2d3c527862b03da 0x208c4138b011002)) (q (w 0x7b630381bb1a36 0xa066a787ef0345 0x22923f7cabf1a01 0x189429348a5833e) (w 0x2c52615caad10de 0x30ac3a54b158da6 0x14445064c2b95aa 0x38f611386949c77))))) (q (q (q (q (w 0x38fe1de8cd10ecd 0x154a720cb570e99 0x4845e84e438ad2 0x1df43b74e45824a) (w 0x33361dd8ccc9c8f 0x2e5a724c7a911c1 0x18143934e4b8852 0x1e6c41c83949c9b)) (q (w 0x393e04d8548872b 0x28326f3c5d51bcd 0x20ac17c4e518c12 0x39565ab874e9ca7) (w 0x3162244c3df0911 0x39662148e578c0e 0xe5e1cb879b1071 0x152a41cc0e906f9))) (q (q (w 0x24c17b4beb97d6 0x12dc3a54093877e 0x39763548d331cb7 0xefc17b81490ed1) (w 0x398626c85989cbf 0x284a731c6c70f79 0x1b40674e658bda 0x2e2c2ed8be4819f)) (q (w 0x19941a14b8b8a16 0x399e2e48be697cb 0x1d0a734c4070f2d 0x53c05f4e6b8cbe) (w 0x178c21285469cdb 0x39be3c1876e884b 0x39c611383c90705 0x18f2739c27d07b1)))) (q (q (q (w 0x89c1c14e7589b6 0x39e62dc8a629cef 0x14a273dc1cd0ca5 0x2c3273ec50b0b5e) (w 0x16bc3a74e7f8f0a 0x3a0e04b8d9a9d03 0x13da1ffc3ff145d 0x143c4374e85899e)) (q (w 0xa544374e878536 0x3a2e13c81da9d13 0x1dca746c3c70eed 0x1da2747c7770df6) (w 0x1dda748c13d027e 0x15942aa4e938dd6 0x197c6f84e95815a 0x127c36b86929be3))) (q (q (w 0x3a662dc8bde9d2f 0x3a6e28885c90a91 0x1da274ec77b0ee5 0x1eac0094e9f8bb6) (w 0x3a8e2ed85489d43 0x1006200860b0c5d 0x29ea752c6c10ecd 0x36ce0cf8db30e3e)) (q (w 0x372a751c5111d45 0x178c5954ea79102 0xe4c03482cc9d53 0x3aae2f0876880d3) (w 0x36aa756c5b50e9d 0x17242a34dab8852 0x3ac62148eaf8a22 0x2ae62068ab91b65)))))) (q (q (q (q (q (w 0x17fa759c65b1635 0x54c05c46f78dee 0x18643748e3c9d6b 0x2ae60368ab89d6f) (w 0x15e439e4eb98a12 0xa4c1644ebb8cc6 0x65c5174ebd8332 0x18fa75fc19d032f)) (q (w 0x28da760c1b904ba 0x35cc50981e90472 0x29e444481969d87 0x152c26d8548832f) (w 0x65c7608ec29d8b 0xfb2761c6071d7e 0xfb6548842b091a 0x123620784071459))) (q (q (w 0x6b2516c5d30bdd 0x3b1e17182e7067a 0x3b2630c86e50ca9 0x2b1e18e828f158d) (w 0x1caa765c12d0211 0x176c3b24e499c92 0x3b3e26384189d9b 0x25fa40dc3dd1035)) (q (w 0x248245ac9c7116a 0xbd417b81bb012e 0xa3c72b48b5916a 0x195432d81d89caf) (w 0xa8c68383f50c9a 0x1864152800f0542 0x47451c4ed1854e 0x35bc2f785f109e2)))) (q (q (q (w 0xf0441d8b8c9da7 0x2eb241dc38b0722 0x7343274bad8d52 0x17e276bc65b1dab) (w 0x1ad276cc5050ada 0x142c5064b039606 0x1d541d08afe941b 0x4646964edb8eb2)) (q (w 0x34b62cc85910286 0x17bc0a182690d6d 0x10346f087691b52 0x2114552889f081e) (w 0x238447588b31152 0x3b762e6872b11c6 0x1e54078829d10dd 0x1f0450987e10f2e))) (q (q (w 0x10408a82690f6e 0x37843b484d90286 0x387a08ac8450b22 0x145c6c34edf8546) (w 0x3b862ae85329b0f 0x21ba771c1030b39 0xcfc00c4ee58c4e 0x2cec6084ee7867a)) (q (w 0x14547164c1194fa 0x1534365871d0a26 0x29f459d8c110a8e 0x3ba632f8aaa9c5b) (w 0x3bae15782b1001d 0x1d942a384dd0861 0x1e744674eed8ba6 0x3bc6129802c9ddf))))) (q (q (q (q (w 0x3bce1cc839b0059 0x3bc277ac2a305c2 0x3bc617282e10266 0xc3a77bc2290d31) (w 0x236a745c3111d16 0xcdc39f48db8e42 0xa844b14ef98cca 0xcc3fc81c09df7)) (q (w 0x3bfe1fa86929dfb 0x113623d844d08f9 0x1c9a780c0830a6d 0x14405f4f038546) (w 0x1c9a782c0e701ca 0x356474f405980b2 0xfcc7674d598a22 0x3c261f984189e0f))) (q (q (w 0x2e0a785c5b916f5 0x174c3d04f0d9676 0x3c462d7874a9e1f 0xb32698cd3109e9) (w 0x205c56a839319b6 0x3c4e2d9874a99b7 0x1c278ac6a90e95 0x1a7c3164f178f96)) (q (w 0x3c6e08383809e33 0x3c763958a570c5d 0x3c7e18a81fb061d 0x17c2790c3f7088d) (w 0x1b45984f2382ba 0x320a508c3291422 0x166a598c2e500a2 0x1b343b34f258942)))) (q (q (q (w 0x2cec552882c9e4f 0x148e26f8522905b 0x3ca604a85e50a91 0x3cae2148e2d10a5) (w 0x149a796c5091151 0x1d3a204c5c10812 0x51c2a44f2f8b86 0x2e0a799c7691e63)) (q (w 0x345279ac5110bb6 0x20a62e98a451052 0x6b279bc3f5088d 0x3cee1868f398302) (w 0x3cf61c2819305c1 0x1a7c3048b9d0c5a 0x381e1508e069e7f 0x3d0625d84b50bed))) (q (q (w 0x1d9a7a1c57716f9 0x33142934f45983a 0x1dae5fe876a998b 0x23427a3c00b010d) (w 0x1fec17c48d1851e 0x3d26580862a8ff7 0x3d2e18881850361 0x3d363b382651935)) (q (w 0x21bc43f4f4f8d9a 0x3d4e14782f89ea3 0xc32709c42d1c25 0x2c046624f55838e) (w 0x20c1734cc5955a 0x3d661c28e409eaf 0xba27adc2290d29 0x15d429b4f5d80be))))))) (q (q (q (q (q (q (w 0x3d861ce875c9ebf 0x3c2a0c1c1830359 0x394c45b4f0b8c0e 0x29d40288a729ca7) (w 0x3d961c5874c9ec7 0xb92503c445140d 0x2caa7b3c0830676 0xc6c1634f698bae)) (q (w 0xe2c46e4f6b80da 0x3db62dc88e491bb 0x320c59880091d15 0x240434b318542) (w 0x2b419883109edf 0x2a3c58c4f718542 0xf1c1864f738a9a 0x6043284f758552))) (q (q (w 0x3de65568bde9eef 0x3dee2e685a90bdd 0x36327bec3b71a35 0xa5c17c4f7f852e) (w 0x3e0e2e885469f03 0xea75ac0571d69 0x1bbc01d4b6396c6 0x11f27c2c3cd079e)) (q (w 0x380a7c3c47909c6 0x139c79b4e0380ae 0x371e1398dc69e6f 0x3bda045c2350115) (w 0x1b7c76b42358c42 0x2ee63078bb89daf 0x355a6b0c3eb1ac1 0xc6c5ed4d5787ca)))) (q (q (q (w 0x229619388a497b7 0x2aca003c761000d 0x181c5bd4ab38522 0x20ee1c9883a96f7) (w 0x2f12473c2ad11cd 0x19b467b4bc58d46 0x2f6e1478bda99ef 0x2aca003c2b5000d)) (q (w 0xc940674ab38a16 0x3bde0748382819f 0x3e2634f86d51391 0xea7c5c0b50aa5) (w 0xf3c6324f8d84f6 0x3e3e3c0876e98cb 0x106a7c8c15714d5 0x3e4e23c847b0986))) (q (q (w 0x1dba7cac6ed0ee1 0xf347ca4f978dd6 0x3e6609983ae9f2b 0x154a7cdc1cb0619) (w 0xeac2cd4f9d8156 0x14340cc8a309f3f 0x26dc2d789d09463 0x181c3154cc39986)) (q (w 0x1dba7d1c9991f43 0x4227d2c7731f22 0x389c3a54fa780ae 0x251a7d4c5091c4f) (w 0x389a7d5c949052e 0x10a459c4fad852e 0x11127d8c40d1f5f 0x33d27d9c49f0942))))) (q (q (q (q (w 0x13645b74cf58c12 0x1da43b2859104d2 0x153a7dacaa51086 0x3ede2f28769028e) (w 0x3ee65c688050425 0x29b20bdc17b0429 0x55401d4fbb88fe 0x306660c8b809f7b)) (q (w 0x2ce27dfc1d70c9d 0x158c2a84fc1881a 0x3f160e482069f87 0x2de630485b916f1) (w 0x2522120c2410515 0x28c0074fc7870e 0xedc14b82fc8147 0x3f2e27080ec9f93))) (q (q (w 0x48421686ab1a61 0x1d2c3a78a2d081e 0x227c5ef8bd10a8e 0x242c43a888115aa) (w 0x2fbc2848907120a 0x1c427e6c5b90ba6 0x3a7e7c69d09de 0x3a7e8c03b03a6)) (q (w 0x1b843b740b18162 0x351e6a3872a9fa7 0x15427eac6c112b1 0x3fc1c04fd7886e) (w 0x17642f085c49fb3 0x1e6c51b88911426 0x18b45d681250476 0x2e7434f8b810d92)))) (q (q (q (w 0x181c5c345c58c12 0x3e9e0a98fa69123 0x3b762d2850b1db9 0x2e27edc6f10eed) (w 0x3f7e2228fdd8016 0x193a7f0c2af001d 0xfd42514fe38cbe 0x2a542a64fe589ce)) (q (w 0x2c0e5818754952b 0x18847f3c2750455 0x342434b87711fd3 0x3fa434b4feb8daa) (w 0x9dc1154fe98d26 0x326a7f6c6990d26 0x15b420c4fef97fa 0x20da7f8c5370a76))) (q (q (w 0x51c11b81210f7a 0x7a416282c909ba 0x190417a82f91d82 0x289c3d3881f1936) (w 0x18bc45188ad14fa 0xc640dd8607033e 0x1e9e02880b6846f 0x3e4432748378aa6)) (q (w 0x1bda760c3110ca2 0x16e45c046f78dea 0x94c12882e89f23 0x3fce55f8e9e85d3) (w 0xbe27fac78b15f9 0x29f45138ba30e3e 0x3fe6263853a9fef 0x3a7fdc69f16f5)))))) (q (q (q (q (q (w 0x182478c4ffd8c36 0x276474f89f89e33 0x400621c86529fff 0xb12801c6590dba) (w 0x40160d08a79047e 0x884803c0ff0059 0x285a804c37b06fa 0xe52805c50d0a1e)) (q (w 0x1dc7af500d847e 0x1b5c36c803aa01f 0x1d9c5788b6ea023 0x40563c48edaa027) (w 0x405e1708c1305cd 0xb280cc77b1db5 0x40761d0901b873e 0xea80fc7090bf9))) (q (q (w 0x1f443284225844a 0x225c3aa47d18c9e 0x69c17048978eb2 0x1b043d08baea043) (w 0xe3c1c68a2e8f43 0xd941b0829d053e 0x15cc3318c84945f 0xc8e1918962a047)) (q (w 0xcdc3a15025922a 0x1dca813c6690ae6 0xe7c66e50298efa 0x40ae2ae855099bb) (w 0x40b619c83370031 0x166c07f84990059 0x16945bf502f8b3a 0x1c0c12a4b7f8a16)))) (q (q (q (w 0x40ce01690318e16 0xea81ac1cf0621 0x2fac39550378dc2 0x1b247314beb8a12) (w 0x40e62848c589cc7 0x6160c581850409 0x14da81dc2870e29 0x138c222503d8ae2)) (q (w 0x193c0eb8b62a07f 0x410656a8cae96c7 0x410e04480270359 0x3a1422c50459906) (w 0x1b8c81b4e8588aa 0x41260eb8dbea08f 0x412e150832f192d 0x1ed27f6c4a11fd9))) (q (q (w 0x934145504d8fe2 0xea126c7190e22 0x155a827c6dd0dbe 0x9bc38b50518166) (w 0x41562208654a0a7 0xea82bcd7b11c5 0x416e1e19059878a 0x267a82ec441001d)) (q (w 0x2ace03689791566 0xf3c82fc0a90625 0x1bbe3779000a0c3 0x400633084351405) (w 0x418e29d80d30a65 0xea832c1cb0625 0x156c7eb5067879e 0x41a6082803a9faf))))) (q (q (q (q (w 0xe2c7b2883506bd 0x41ae3bd8896906b 0x155a075c0eb10c1 0x157c7804861814e) (w 0x41be39282e4a0db 0x3f12838c29f0f51 0x142c4e14fc5834e 0xb1a839cbdf0a4e)) (q (w 0x14ec02f8a899512 0x41de62e85a0a0eb 0x37542978a310a4d 0xed45094a3194f6) (w 0x22bc64d50798766 0x114c42d87e2915f 0x274a229c4290a12 0x36c283dc9eb0b5e))) (q (q (w 0x9e41ec507d8c12 0x55c0a98382a0ff 0x3f667798fd8a103 0xa8c34a86b119be) (w 0xb424c8d08a107 0x421e1d0802ca10b 0x2644844c5b9132d 0x13a43b7508b8e96)) (q (w 0xa3c266508d8b36 0x424630e8726a11f 0xb84173833b0111 0x279474c89c0a127) (w 0x174c4e35095939e 0x174c4f1509793ba 0x8da84cc9f9139a 0x25d44ae8237851e)))) (q (q (q (w 0x408284dc9eb1286 0x6ec3d05021867a 0x33ec452895ea13b 0x427e4fc89f7128a) (w 0x3c143f281a91de9 0xb40b585371826 0x1e0c2fc4f05878e 0x199c2a88f052143)) (q (w 0x138420c846f08e6 0x342cd849109ce 0x3c162ce80ff006e 0x27e43958a5719f1) (w 0x425c3b450a393ee 0x4296552899b1d4a 0x2ca467b50a791c2 0x27bc4f489f51d4a))) (q (q (w 0xc5c85387329653 0x33dc4cd4ef59dea 0x27c475289eaa14f 0x23845808aa5214e) (w 0x3bd45948d8311c6 0x1c5c12490a31652 0x3f5c3ae83b10f1a 0xb4006841907fa)) (q (w 0x348c5f88a9e9deb 0x6a45f8909f1652 0x3bd42fc90330326 0xb423786590cce) (w 0x127c27484e10832 0xec41fe859b0922 0x3c1407f8377001a 0x3e7c2ce836b0eba)))))))))) (q (q (q (q (q (w 0x25640cf893e89c3 0x2a7e5f8862f19ee 0x198c20c84bf0b35 0x138600684e11653) (w 0xeac01481090b3d 0xdc00680090836 0x14244be4ef589c2 0x183c4dc4f0592fe)) (q (w 0x183c31f50339376 0x428e0068418a13f 0x2a7a599c2911665 0x11bc29b50a99602) (w 0x42409590a32157 0x242cd859d0922 0x138677a84e1006e 0xf5a77ac12b0211))) (q (q (w 0x167a851c0370072 0xa5c4b150ad82aa 0x9f413a8694a15f 0x42ce812872ca163) (w 0x106285ac3cb0075 0x188485850b7a156 0x42ee1579090a173 0x42e42708c5d0b35)) (q (w 0x13862708c770076 0x42e6014802b0759 0x42f623684c30839 0x238c5808a9f133d) (w 0x279254fcd230e5a 0x27e44f68cfb1e16 0x1c9a85fc9c11362 0x3bd2860c00f07e6)))) (q (q (q (w 0x10a481c50c380a6 0x43164ff899ca073 0x430608383752181 0x1da2863c107001d) (w 0xfc485b50c9920a 0x42de861859b097e 0x432e7cf859d02aa 0x27aa866c33b05c5)) (q (w 0x1112867c9f10d82 0x1b044cc50d187de 0x4356059800ea1a7 0x3a86bc07d001d) (w 0x154401d80b3087a 0xc744af50d98aa6 0x3f544ab50db92ee 0x43662ac90d89fab))) (q (q (w 0x166a86ec2a105c9 0x438623790df8fae 0x3a85bd0b70b39 0x43042ce50e387e2) (w 0xf42270d0cb09c2 0x3a944cc50c18072 0x2f9c48950cb9336 0x2ee2872cf0512fe)) (q (w 0x10a435d50e797fa 0x15442b58e028d77 0xa4441a50e98aae 0x272435d8922906b) (w 0x1aee4d6893f13ce 0x1cb260ac2a71829 0x166a86dc9f721b6 0x3fa2875ca4b21c6))))) (q (q (q (q (w 0xea7f4c27d1a32 0xddc2d050ed943e 0x3c9400750ef8d2e 0x3a879ca4b21e3) (w 0x104c00750f59496 0x43e677982e6a1ef 0x41da87dc2971b61 0x267a87ec03702aa)) (q (w 0x1cac4718ad50e9e 0x181432a8bf0a1ff 0x440e5ae8cf2a203 0x3a829c27d20a5) (w 0xe2c4a5510580ba 0x23bc5b5800ea20f 0x23be477800ea213 0x55400782ad00b9))) (q (q (w 0xcc486e510b82ae 0x2b165628bdea21b 0x168a887c191001d 0x25c4894c439886) (w 0xa94007511192fe 0x445619790dca227 0x27da88bcea51371 0x2bdc552872b0ece)) (q (w 0x27024fbc8f911e6 0x3a88bc9bb222e 0xea88cc2a5054e 0xa8c87c511b82ae) (w 0x42a685488e2a1f3 0x25744ba88d1124d 0x42a4690511d939a 0x24fc84789709a43)))) (q (q (w 0x3bac393508f93ce 0x447e87e83d8a153 0x1a62890c4ed0075 0x2a9486551238442) (w 0x9d41378254a24b 0x44a63318418a24f 0x3172895cb811335 0x42de2cd90b7006e)) (w 0x2b54896d12b133d 0x44c639588e3225f 0x17e285bd0b71f3d 0x236c46f08da)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1008898684031033397),(18,224855228514332),(25,222656339492894),(44,15167840403),(50,56494644232607026623507984249256165406),(52,93091900048575592447320089),(69,1342132618984276011),(73,93696436745360302324047897),(80,118211795427476),(81,873787398823288983),(88,968380583385489559),(98,10256777031044749778965),(103,29319587400939201322360857),(117,27505866598602031528951835),(118,1008921229322182856),(138,567654461237064957555474871973295283519509),(141,2877899259225504415765),(147,28685404098480700806685072708070102317776863928348),(176,8781690634857772146863),(189,10994736877532027912235),(190,118211795820740),(191,130869835760325128897200163),(193,94569476980901),(194,8560095491302897246344),(203,881445952768691939758376714258),(205,1540282755446284355),(233,127558852403363),(243,520009945263184042463282894520155323465752),(246,42537385134066283817236469635111788552),(274,1058459173606678686),(282,1062978718233223331),(283,37480500743609352773345321),(288,97318457401512),(291,1071985919098699949),(294,9445804950007913496744),(300,91889283015429224472543240),(302,10920972421984172711972),(303,1342104577746755623),(320,25692736060538478311809058),(345,1017920730653180084),(372,1067454278904684692),(377,108202919603114775992000535),(383,4685936919366223913033),(387,6752323574330410852500),(401,100063678767129),(406,29017651170518961221894172),(425,4464364296557258154004),(439,120409208348851),(451,1144037462735388731),(452,1058466322579734674),(458,2804179850670448672796),(459,4575134837390646280220),(468,138551150198964),(469,14228742341),(489,139650796044470),(490,1121514519010992287),(497,1878046129221296178),(499,12027664491261549150279),(500,12027736557651680100423),(502,39190504949886482228739043525603127154102753591363),(511,210472778962622732014591377426),(512,195717969240100),(513,4685936913318104653894),(516,12544348966810664149065),(528,1540278906216013846),(530,12618144951404268740681),(550,574473699433001613256558190728),(553,255045269985485213823152980018),(565,8781713147908308115632),(566,1153049612812624069),(580,12175256455500821782597),(582,3136257270044453732370),(610,1153060609539711192),(614,36573806351875683616440361),(616,210015244394575),(624,1062977619862528191),(626,1153051262549876912),(653,14757800630218742456355),(657,1540292101295194191),(738,63145550652076956963610429326950514761),(755,29017724957496355705962526),(758,216059739791394),(795,63477776521376308217160503456598032408),(827,986405429537308824),(858,139104127639708),(859,2988723862498156331038),(861,6653209775457264192140371097894980),(887,9408884439712907468966),(891,131407546163360),(913,237501088940082),(923,118788325313792732328960025),(943,129208187412678),(949,1616862092597116990),(967,213859441066002),(968,3984938119419493122068),(969,216058464321554),(970,26374594578),(971,218257487577106),(972,222655534088210),(973,220457182003228),(974,224855362748446),(975,544986138151632969),(976,572015983461122086),(977,3615976216347537866788),(978,4464535452037144838166),(979,819742003801809045),(980,227055728476210),(983,3252489),(984,27203708975719462916685852),(985,7707630123940640769769795096002590),(986,217708402933788),(987,220457316237342),(988,222656205258780),(989,124825206662251983023669283),(990,213860246470686),(991,3416427),(992,217708537167902),(993,233103042428978),(994,231453774987314),(995,12544177830024219893785),(996,3219733),(997,3252501),(999,3186967),(1000,70126220951341722899071142),(1001,3252503),(1003,13624737989),(1004,3514649),(1005,3186971),(1006,3219739),(1007,12101501009351378804744),(1009,235302065684530),(1010,98966449619093),(1011,104575662488404121520398365),(1012,15772041379),(1013,3514711),(1014,3514715),(1015,6863008520379243937848),(1016,3252517),(1017,11363613216609780801565),(1018,1612349146650714147),(1019,3252519),(1021,138665908974841367788668502024),(1023,3449129),(1024,3481897),(1025,1121523865061089461),(1026,3186987),(1027,3219755),(1029,2449691),(1035,3416373),(1036,3449141),(1037,1540282755446251587),(1038,109414628737170),(1039,3547445),(1040,1153058408234655928),(1042,3449143),(1044,2576106206328102907657102144454681),(1045,3547447),(1046,1860056470931521615),(1047,3383611),(1048,3416379),(1049,7933059322881691279513),(1050,4612172441275964235802),(1051,7969961813828573528213),(1052,855787295844220955),(1053,309507981736482249234144673822),(1054,2877975834164675854366),(1056,8560329699925742239912),(1057,3383643),(1058,3416411),(1059,3252549),(1061,3187015),(1063,3252551),(1064,117111142981787),(1067,3449161),(1068,1914069978505052168),(1069,3514697),(1070,3187019),(1071,3219787),(1072,118210788794515),(1073,208915598319661),(1074,3318091),(1079,229254751731762),(1081,1531273906789957709),(1082,3449173),(1083,1153058408301502617),(1084,215427259202817860231529644057),(1086,1544788004811014176),(1088,3449175),(1090,3219821),(1092,1603340847884378153),(1093,8670987648569087393987),(1095,13020618931),(1096,1603340847884705865),(1098,1121523314298650777),(1099,17181941941),(1103,3514721),(1104,1121523315104096440),(1106,544994935116832809),(1107,3449189),(1108,544986138151632964),(1111,544996034964029478),(1113,572023680512303195),(1114,51512250320768887432064321741725777961),(1116,3383659),(1117,1067482319001313434),(1118,3481963),(1120,71032472549158379721228440),(1124,3187055),(1125,6789217068525479542932),(1128,11437373172956055117849),(1129,242661032745497172557686931464),(1130,3121495),(1131,959367887847751827),(1132,11363757331797856657449),(1133,93694961127440391994794022),(1134,37782916625420250870333460),(1135,8781713157805590323373),(1138,563016481123303480),(1139,968378385838825619),(1143,124257834541218),(1144,129207851565202),(1146,563016481123041336),(1147,8043600154838470156311),(1151,14056842373115293614154),(1152,3137657),(1153,1071984270166769859),(1170,117110270533718),(1182,118210990366873),(1184,1878217104151691282),(1197,15772082339),(1220,139103993036956),(1253,127242910916704578211946521),(1259,767561210961707746907247755289),(1275,1716011112648785982),(1277,112161730027669),(1278,98964167139383),(1279,100067638714425),(1280,972894630655205529),(1281,8560329690579088072873),(1282,972895730301067417),(1283,4706091024657542326584349174341795),(1284,65288746528717261354745992),(1285,1071986469458452675),(1286,4464553468634677575730),(1287,3121509),(1288,102763159162152673310318617),(1289,215509513912350),(1290,2877989338365145890834),(1291,31132717844420014532444178),(1292,8338914723447854104771),(1293,127008694264009),(1294,1720444884026351671),(1295,15772377295),(1296,544996034964373542),(1297,2809977),(1298,195724143591522),(1299,3383607),(1300,36573806351877332951031849),(1301,208915598368813),(1302,12987079838376689066064),(1303,777464126407284140666438107162),(1304,59157542074358054042238032838201352236),(1305,25692477869176789232009237),(1306,1062978719374139562),(1307,216059135492124),(1308,2878034374362090684444),(1309,8781708649255677542556),(1310,1139541013624758459),(1311,28413151353713248679927833),(1312,15772475570),(1313,93695551328666912121307177),(1314,93694961032856553415655449),(1315,3481957),(1316,140204713124055),(1317,14698373267),(1318,1531305793096949842),(1319,3481959),(1320,27808430166964307958767641),(1321,1153058408301519001),(1322,16980385980),(1323,3088741),(1324,17114833134),(1325,17114833103),(1326,1148531167496462494),(1327,140201558532283),(1328,9445872488058130366619),(1329,1711436584052023349),(1330,130306826412186),(1331,1630363545428901930),(1332,17114800366),(1333,131404995747998),(1334,1630371791967707210),(1335,129208120066218),(1336,1071985917487964323),(1337,136903627808918),(1338,136903627808916),(1339,118761551470739),(1340,195720318345252),(1341,1603335349118509092),(1342,3383655),(1343,11363757331797856657444),(1344,1121523315238314134),(1345,136904768757976),(1346,136904701649112),(1347,1121496924677259414),(1348,4464382312605236477972),(1349,179775386009630),(1350,38387453335714659312222246),(1351,3137879),(1352,108211478892380371997573199),(1353,27649843256),(1354,1616843949111558166),(1355,89462835193463266739535880),(1356,195719982514212),(1357,13208364209366475857993),(1358,1711436584387829820),(1359,76170960747875015693639748),(1360,3088743),(1361,544996034964373574),(1362,3383679),(1363,3137913),(1364,32644797429120939409686569),(1365,1121523865061073065),(1366,3416405),(1367,15772180658),(1368,8781695141208057520291),(1369,76169189234391357053116441),(1370,227806659927695040259314450457),(1371,2924885),(1372,25692699261632521009700889),(1373,187473309876274),(1374,1040432131384615062),(1375,25703686200),(1376,140203773247646),(1377,27918278712),(1378,4464526444837890195512),(1379,544968543952085028),(1380,123709488275606),(1381,1720444883154198590),(1382,33249260510082084213694514),(1383,2548021),(1384,1121523864994226360),(1385,229256563753020),(1386,3416445),(1387,3121529),(1388,563016480049299512),(1389,127008023011478),(1390,140754603008190),(1391,126951526295940548000292908),(1392,118761551667395),(1393,129207314800794),(1394,1121500773102297238),(1395,12544177830023884349465),(1396,197368914526258),(1397,15168102547),(1398,855787295844245658),(1399,25390246315180194898550802),(1400,210015244378174),(1401,1121515067961417897),(1402,25569468472),(1403,3449209),(1404,118761551667401),(1405,13208440772759499882534),(1406,140754200223945),(1407,16980484252),(1408,3416421),(1409,140754468823221),(1410,572023680512278584),(1411,1153058408100192409),(1412,1711436584052023325),(1413,1153058408301519029),(1414,140754200355032),(1415,12987070831177568575520),(1416,113262516822174),(1417,69827109437502),(1418,1058472921193439433),(1419,140754603008207),(1420,1720444883154165822),(1421,8781695141208057634985),(1422,196819494158374),(1423,196819964190790),(1424,3121493),(1425,1711436584387567645),(1426,29621818896386251586568212),(1427,10921224623562902765576),(1428,1121524415018344642),(1429,1720444883556876367),(1430,11363446581224343371796),(1431,1035941177416278213),(1432,569516497928940579173858312344),(1433,11585118262331840045082),(1434,13208364209366475923529),(1435,13208364211565834723401),(1436,495455339551440964),(1437,3383639),(1438,1724930340168548422),(1439,38387195238940658578825278),(1440,17114800363),(1441,3137917),(1442,210564866211932),(1443,14093884482798926389303),(1444,6287821831861036892734946334359582),(1445,1044962122311327951),(1446,131400163336254),(1447,3481929),(1448,3448953),(1449,69827109306430),(1450,3407993),(1451,3121273),(1452,544982289659494420),(1453,70124486727690471777525896),(1454,2924665),(1455,1270064574820999191),(1456,13135613054937746448420),(1457,71939646596776409353871518),(1458,118211527385238),(1459,9445777927860393476271),(1460,70126220951332925597876386),(1461,15772065955),(1462,70126220762173494508462216),(1463,4095654622004349616158),(1464,3984938123268387938377),(1465,3984960641266122113097),(1466,68727597793372),(1467,196271215050844),(1468,4612172466017526259780),(1469,4612172463818167459913),(1470,136904701575352),(1471,4464548965035050205204),(1472,208915598762076),(1473,12618036868861838114889),(1474,66527702040644),(1475,1603340847549161545),(1476,12544200348022960726041),(1477,314464578630037007611051024409),(1478,213310356422684),(1479,8781690634857973596329),(1480,136904701567177),(1481,7343049350197241128486661276581930),(1482,11437260579666835972118),(1483,12617964804669589348377),(1484,29622150960302523693850649),(1485,16980582636),(1486,208915598762044),(1487,139104932913336),(1488,195720251088973),(1489,13208332681418425950249),(1490,1711436585126076501),(1491,16980476129),(1492,1751948089373245458),(1493,1477228511432826888),(1494,1603350193397932105),(1495,1612358492768493606),(1496,1121499673590669476),(1497,196271215042620),(1498,4612172466017593229372),(1499,1720444884026662999),(1500,1612358492768493638),(1501,1053968769662468258),(1502,3984938119419493163028),(1503,4464382312605236363284),(1504,17114833132),(1505,1053962723154034882),(1506,195720250826797),(1507,1044962120432017571),(1508,8781690634857772146851),(1509,4464553466435654320178),(1510,66527702040612),(1511,12986944728737794744345),(1512,1531274456680013844),(1513,1153058409375244457),(1514,544989436686442532),(1515,9187302805307043135638),(1516,210019539738718),(1517,28412966877251568434323481),(1518,1612420071593664610),(1519,1531274456680013892),(1520,1062977069368344687),(1521,1531277205727518793),(1522,9187527989137574887576),(1523,12617996332616565317657),(1524,195728975347748),(1525,544983389372465174),(1526,1053954476615459010),(1527,3800452668132514504777),(1528,15705358435),(1529,128658297348243),(1530,1612349146650828835),(1531,1071986469458731210),(1532,206716306645045),(1533,3449191),(1534,3137895),(1535,3137847),(1536,4058747620859293614118),(1537,13208364209366475661353),(1538,93090424309049696622772249),(1539,195728975347780),(1540,1153058408234393753),(1541,72241988714110318246510746),(1542,1603340847884443689),(1543,128658296758419),(1544,15237506057474258165830),(1545,9150544428997608276117),(1546,959370086870974611),(1547,17181941979),(1548,4686036005155968368732),(1549,4686036005156035477596),(1550,210564866080828),(1551,1540314091997552710),(1552,1540340484101881943),(1553,120408604082325),(1554,13135054675108634132578),(1555,572023680311025758),(1556,15168102581),(1557,15385147558010427162674),(1558,2877899259225504448536),(1559,108211478923908318638039113),(1560,33249260510085932840009798),(1561,12618036865013211799574),(1562,1612349146651091017),(1563,140754468839605),(1564,17181958375),(1565,17114833127),(1566,1477227412391010374),(1567,1531274456545697812),(1568,140754603040999),(1569,8080583733676107612316),(1570,1891580569482674205),(1571,127008023158985),(1572,1058470721700061338),(1573,188574767890526),(1574,15168135351),(1575,1612380482732572742),(1576,63478344985927296229721284363619360796),(1577,117111478075478),(1578,11363464597822077575204),(1579,23576045938027306682605586),(1580,3615985224646304251954),(1581,139104127262869),(1582,128656686538949),(1583,118210789105823),(1584,140754602803387),(1585,102266795630643),(1586,140201558532279),(1587,851282596235452572),(1588,112162871017627),(1589,1531274456948449353),(1590,1153058408301518872),(1591,1531333830643507285),(1592,13422469189),(1593,140754602647727),(1594,71939646596765414036332702),(1595,14698406047),(1596,140754602909902),(1597,17181958319),(1598,140754199945385),(1599,1851443),(1600,1067476271016558792),(1601,64079857656643871470452882),(1602,140204444549336),(1603,118761685704857),(1604,112712626946228),(1605,71335183610393607315931312),(1606,1720444882482815007),(1607,4464575988282216226838),(1608,123709488029849),(1609,1720475121737383995),(1610,11585127268431583174682),(1611,8523251547150365376681),(1612,71939757254703061325463715),(1613,196819964190758),(1614,108211478923908318168162326),(1615,981901272838471763),(1616,8670987641972017627331),(1617,118761685852355),(1618,1720444883825385566),(1619,14093884488297558581339),(1620,140203505017022),(1621,210564866211900),(1622,7822104082230603603991),(1623,1711436585126076507),(1624,855787295844130979),(1625,8560262138230790037575),(1626,60755311598650549368701076),(1627,12080996517),(1628,1153058407294771353),(1629,11363865418738669363250),(1630,8670825501939333480623),(1631,28412966809694825110355993),(1632,1153052362061488304),(1633,1008926177526521949),(1634,1878060424416108612),(1635,1540300897656692806),(1636,9187464955237546492056),(1637,11437553315291949621270),(1638,1720444883153936415),(1639,1720444883153903647),(1640,11437481256048577101871),(1641,65289410679062857581273236),(1642,1711436584051974173),(1643,1711436584387518493),(1644,586854307718535750471763902618),(1645,15385147538217070002205),(1646,9335110951675620638893),(1647,15906726044),(1648,123707340300374),(1649,70125667467947571359850649),(1650,6161757490262521077810),(1651,8781690634858913194150),(1652,1135019818724262044),(1653,8523251548799699968169),(1654,8633891473697612832933),(1655,140754200355000),(1656,1720444882952609847),(1657,195720318378052),(1658,195721459228740),(1659,1603407919570575428),(1660,13135225823437870047300),(1661,1144042956669296749),(1662,1720475121737252923),(1663,100064081469499),(1664,1720477324451766366),(1665,8634085152667758051421),(1666,1071983720075436230),(1667,71939757146614470708412578),(1668,1071985919098699932),(1669,8781708649255543267484),(1670,9371954915616207380573),(1671,89464975092337560468619289),(1672,1053942376752324662),(1673,819747501359702073),(1674,12617996332615760011289),(1675,9150593986731625611357),(1676,8781713157803979694253),(1677,11437260581316170539046),(1678,1144037465285902431),(1679,16980475965),(1680,579425458335611392960905551940),(1681,98967321780281),(1682,15386354526009097076770),(1683,1540282755714834454),(1684,228706942304350),(1685,1603350193733214249),(1686,57491017589530227767376192838092308498),(1687,881506398395621404264207106084),(1688,2988723862498156314652),(1689,1603340845535633449),(1690,7220852289221612606357741884391452),(1691,11363739317399145783337),(1692,1769967986112372780),(1693,1540282755446382662),(1694,1022421581367271574),(1695,38386272807148185243189276),(1696,8265123247402617921620),(1697,8043744285420178628660),(1698,2810185),(1699,66527366365234),(1700,126458065084500),(1701,1531274456545771597),(1702,1531277205324841037),(1703,213860716535842),(1704,11363577187812761837597),(1705,12544222869319833788441),(1706,181974275031068),(1707,3763473600595984924690),(1708,4685914397519326462002),(1709,2804103275731411501080),(1710,38387010757986372278476850),(1711,153387106943006),(1712,445897599628140562),(1713,1153058409375260825),(1714,1270046982970499095),(1715,1878054926186668085),(1716,27506124907062259125338139),(1717,13208440772759499759657),(1718,7932955736791659724953),(1719,12987070831177568460873),(1720,12986944728738533318729),(1721,31132717844412317951049746),(1722,1878054926790713394),(1723,1878059874593038386),(1724,118211795673241),(1725,1032507282617020698194937790500),(1726,1032507282617020698194937790505),(1727,1720444882952609823),(1728,1153058409375523029),(1729,206720266993785),(1730,17181941995),(1731,218259165700130),(1732,67707815720608279433494664),(1733,4575283480918569091100),(1734,1878059875398467634),(1735,6198790602642570936341),(1736,14227824723),(1737,1878117599423455282),(1738,136343267483689),(1739,12101424440460393652249),(1740,6198790603742216781847),(1741,1540282755446382614),(1742,1071986469458256035),(1743,75264192528649149941842056),(1744,12544200348022356746265),(1745,128657222557782),(1746,1603340846676647972),(1747,1794075),(1748,14094897809208430526543),(1749,99135717629538678218235929),(1750,421968579764885573702909716409178833223698),(1751,213310087823369),(1752,486442641329258546),(1753,107597534220988089853354004),(1754,164712784203381060304669810682378391371804),(1755,119855291031639),(1756,119861129764959),(1757,1040449724778659998),(1758,196825936937063),(1759,1040449723100807318),(1760,1153058408234410137),(1761,1144031961552691283),(1762,125736255201669285199405106),(1763,102266125508775),(1764,8634085102639039438944),(1765,12618144956902162472982),(1766,15532644931812305838116),(1767,462804125553516762099777406969906507005977),(1768,1342130966160039973),(1769,128654940856372),(1770,1531274456545533971),(1771,1540282755445858323),(1772,196271215050812),(1773,1765480878152605755),(1774,810733705035440277),(1775,1769961388371255333),(1776,12765570287955625025562),(1777,136903627563161),(1778,1058473471284887718),(1779,12986944727638753140767),(1780,90069069184355891866329122),(1781,1720444883556851791),(1782,155585995964444),(1783,111613786210450),(1784,9187518980837935972488),(1785,11437233557518980341782),(1786,846835010684043062270151082008),(1787,1765463285496799278),(1788,14757800599428658323474),(1789,119855156830301),(1790,1540282755445907475),(1791,127008828309650),(1792,15504007314),(1793,100065961246871),(1794,28714792440736857998065692),(1795,1121500773102297254),(1796,235236717609276733838900707365),(1797,229253677752355),(1798,231452701007907),(1799,855786745484386458),(1800,170980635459634),(1801,103366958043226976517808153),(1802,1896069325300359218),(1803,231454446207044),(1804,139101912670389),(1805,31133049908326391303356434),(1806,138554371817629),(1807,7859159753297432559769),(1808,9187437918794227794073),(1809,65969227092849154427492348360124604450),(1810,123709488275604),(1811,4612172461069388365874),(1812,3136257265096450080786),(1813,1121515067961442473),(1814,1022576859644949536925567754265),(1815,1139541563380875466),(1816,29621892683360896285032473),(1817,230905831325756),(1818,1153058408301404313),(1819,1153058408234295449),(1820,26106159122),(1821,4464553468634811793458),(1822,8781713157805590405295),(1823,115463853326510728799469615),(1824,68727597793340),(1825,118210990121110),(1826,1531271707766530077),(1827,140204713033953),(1828,66527030820914),(1829,103366957998188231062380569),(1830,1458275),(1831,12617996332616565317663),(1832,544994384287301682),(1833,13245014476742516326422),(1834,68727597662268),(1835,31133308234820810900430901),(1836,3800452665383399792690),(1837,1711436585125912645),(1838,14021128846211247677481),(1839,115463853326510728799469599),(1840,104576178997238185388007450),(1841,1751970081485447198),(1842,3136320334183736295454),(1843,103366736655276494440292377),(1844,1787975785941057554),(1845,1121523315305283753),(1846,963870386621178002),(1847,17114710241),(1848,9408897926320587399322),(1849,1144045709810909342),(1850,13208364209366475989071),(1851,8670825501388973662362),(1852,14020088499304699224117),(1853,8781695141206178521257),(1854,1531292598890307604),(1855,139104932913368),(1856,1711436583985127484),(1857,12617996332616766644249),(1858,101561870344128554710106120),(1859,1878054926387961875),(1860,1878054926186618899),(1861,69520023853916902279889046),(1862,140203705983159),(1863,17114669246),(1864,210015244001311),(1865,140203504820414),(1866,1013428126947401881),(1867,1062978719844098255),(1868,12544348973408069525572),(1869,1540284404982276118),(1870,17114833086),(1871,1720444882751512638),(1872,213307940339721),(1873,1540300897656692758),(1874,1720444883825385534),(1875,15532730520548271628310),(1876,1720444883556819023),(1877,1720444882751307807),(1878,1711436583984922653),(1879,1540284404982276166),(1880,12618036870511374032969),(1881,1071983720075288745),(1882,117658147291287),(1883,1062978720179380399),(1884,26297272851904277854363673),(1885,140754200305865),(1886,1387139475112747028),(1887,2804202359321729925138),(1888,574474002033287802400930152614),(1889,3992318001811002084079546990054010034137038866),(1890,1540278906820091926),(1891,75262569062031781549850772),(1892,1148547113099509926),(1893,851282594758877330),(1894,1720444884026613847),(1895,130305551278274),(1896,8781708652003919814830),(1897,58488567355925535639224927048329166878),(1898,8781695141208057569449),(1899,127008761045161),(1900,140752589594825),(1901,17181941947),(1902,572023679639838805),(1903,7859159754946901352601),(1904,136903627808964),(1905,14698143891),(1906,1878060973500547109),(1907,136901614280841),(1908,1121523315305259177),(1909,13020651699),(1910,63477574189989474574855168833714978882),(1911,201765618565150),(1912,8744675526429528965284),(1913,112162871140533),(1914,837756402512601234),(1915,855786745484361755),(1916,140754199961769),(1917,12148170806),(1918,23576045938032805247467550),(1919,8781713157805590503619),(1920,118761551470745),(1921,15168135349),(1922,963886880972759098),(1923,130307363242181),(1924,124808261599429),(1925,4612172463818503004233),(1926,15237474527328594444361),(1927,1616862092597141591),(1928,1711436585126027349),(1929,1711436585126027341),(1930,208915598639181),(1931,14646948997100780822546),(1932,195721459228708),(1933,8080520683831013228691),(1934,66527030706212),(1935,8597038522895112151190),(1936,1035952722691031239),(1937,12986944728738600050713),(1938,15772377283),(1939,1720444883556614191),(1940,12618144951404268347417),(1941,814602933045005650742716211225),(1942,544986138285875268),(1943,1711436583582269469),(1944,12617996332616565383199),(1945,115465033918152339079446559),(1946,12618144960200965808201),(1947,126457461932231),(1948,94569275646117),(1949,57430765657770610801311909),(1950,828761849184362533),(1951,114861087773932101982724203),(1952,1585326998728319008),(1953,1121523315103957145),(1954,4686036005154961473596),(1955,878300893853974677),(1956,229255422951492),(1957,55617340021346421800476822),(1958,14094924830807067254831),(1959,1720571878760570927),(1960,188572821504050),(1961,11437233557519181594646),(1962,7010591510958326489251),(1963,7859159751647963676825),(1964,103912238424172),(1965,8781713157805590405283),(1966,846777897163456533),(1967,117111478493332),(1968,139104060137653),(1969,136903627808915),(1970,1711436585125765173),(1971,7859128224800700661913),(1972,1720444883556900943),(1973,93090424327065194845323289),(1974,4612231013362437890104),(1975,810737553594581141),(1976,968374537346662553),(1977,38386973864500974376697878),(1978,1148520721666203814),(1979,8560329705973257380003),(1980,1878051627987542084),(1981,12987079853770187432016),(1982,11437553315291949621286),(1983,15385066499264246931511),(1984,11437247068867953737750),(1985,12618009843415447625798),(1986,1148549312122708151),(1987,8560262141533687939208),(1988,9408915955558946545750),(1989,118761685704863),(1990,131405465313438),(1991,140204444598497),(1992,1711436585058967637),(1993,70125667485961969869537416),(1994,1153061708111470767),(1995,140754603040975),(1996,1135011022027194517),(1997,7010591510958326538409),(1998,118761685508249),(1999,14698578117),(2000,195720318345284),(2001,195728505667652),(2002,140754602746007),(2003,102265051635863),(2004,37782916801080429829070898),(2005,837769598329061427),(2006,37782916801080429493313591),(2007,4058770141606545268804),(2008,4058770141606545367113),(2009,8670956120623252308167),(2010,8376949635118416150647697652203550),(2011,115465033918148490453106719),(2012,22971730602180279628218396),(2013,1630414673927848043),(2014,113262516879515),(2015,8781695141208057634991),(2016,4058770141606411051078),(2017,136904298913990),(2018,70126220762172394527023240),(2019,9371954898027645567028),(2020,11437553315291882373142),(2021,123159329726664),(2022,115759333264102050484641877),(2023,1153052362060701777),(2024,8560329694977872609426),(2025,17181958351),(2026,8634112153374935605300),(2027,118211795869897),(2028,66196215737755668879589533),(2029,140203236245679),(2030,963877533245440151),(2031,64685132308770366667554967),(2032,106665178718354),(2033,9187550532427431878822),(2034,119860459299015),(2035,860289794953273506),(2036,8707921659766834151599),(2037,633902377843036793124737613980),(2038,584378731273516566066379456674),(2039,210563859537958),(2040,1013427027838517396),(2041,4686017980310755983416),(2042,136904298913993),(2043,1022569604872375585905716805654),(2044,130306423758996),(2045,4612167960218540089417),(2046,127008828047506),(2047,115461787854213491823665214),(2048,8523301092793580413097),(2049,127007486189734),(2050,107605761603952953134563373),(2051,986400481130938523),(2052,71032472495102539003814066),(2053,31132976175410885589000222),(2054,4021732515179359797276),(2055,117111478493331),(2056,16040943774),(2057,115457101723629448165965854),(2058,16980385979),(2059,614082641722238621718240624804),(2060,17114833083),(2061,1139522868595875996),(2062,139101912670395),(2063,1049462422732677280),(2064,9187325324955051434147),(2065,140204444393673),(2066,100065759666233),(2067,1121513418693992617),(2068,140204712927422),(2069,136903627808966),(2070,136901614297225),(2071,129207314636972),(2072,9482675895965591093412),(2073,1053968770869780564),(2074,8523224525002509721750),(2075,140203772985502),(2076,31133455840301347754287154),(2077,8781713156155114905769),(2078,123709353566356),(2079,963885232645791938),(2080,1878069771338784859),(2081,64079267288767121828520082),(2082,4300326452619072284963998948040850),(2083,17114718366),(2084,8523364136590219919510),(2085,1040435979809628329),(2086,161083554103324),(2087,16040911006),(2088,118210789040275),(2089,1153051260939133103),(2090,8781690634858913095846),(2091,933472079474190276203007852580),(2092,927846539149631662),(2093,113262516986039),(2094,1040449724778561682),(2095,7010591510957521100953),(2096,9408668240539762811033),(2097,117111142949015),(2098,7010591510958125162646),(2099,1148531167496429742),(2100,986401580642582683),(2101,17114833077),(2102,118211795656857),(2103,1022418282630906004),(2104,1860040527677186067),(2105,12544767872495180750916),(2106,64382531563124441716531250),(2107,1053962723153977498),(2108,1765453939111059511),(2109,9298194960917522522197),(2110,486447589131583538),(2111,1144019320927740062),(2112,842270998262964375),(2113,71939757254719004244091050),(2114,8781708649257690824860),(2115,1139522868595876012),(2116,123153691680853),(2117,1711491017931202668),(2118,140754602909903),(2119,4746653354684885597598337445855285),(2120,15503605923),(2121,524943402849046212464709173394),(2122,841876001768709347782824009796),(2123,8486511197879192567903),(2124,9372081019710214209631),(2125,623991299749885082857206480954),(2126,4685954936513512267817),(2127,1612349146919657510),(2128,140202833805520),(2129,139651869827258),(2130,124830224987388032318431294),(2131,1603410125640409156),(2132,15168192699),(2133,1049455824656179348),(2134,120410080796831),(2135,12214296627),(2136,1062978719843868847),(2137,206720401080441),(2138,1148531167496462510),(2139,1053970420607787194),(2140,138552223965370),(2141,15503679651),(2142,128107333427397),(2143,628949710917721078856657993854),(2144,932350138709885086),(2145,102265185853589),(2146,136351657132089),(2147,986394983572717723),(2148,228706942173246),(2149,1720503715952058430),(2150,6936791021115222990996),(2151,9298212981914779746415),(2152,963883583378350277),(2153,126452360929387),(2154,968380584794800279),(2155,959373385405841557),(2156,68010010412641923806544030),(2157,13873095594086592053374),(2158,828762948898160788),(2159,14698479813),(2160,128107803254981),(2161,111613651992722),(2162,846815672224806731044580966455),(2163,1724948483452756038),(2164,1121514518004285595),(2165,120409745219746),(2166,129207314530462),(2167,71939794188739549316243643),(2168,129207314432146),(2169,129207314636962),(2170,120409543893154),(2171,959377234770280594),(2172,918837140468826260),(2173,3984938117769286082615),(2174,1053962722549948575),(2175,138546586026044),(2176,1071985367463542883),(2177,66527702114372),(2178,7158138430403755819156),(2179,98964435607611),(2180,129207784456373),(2181,7158196988744320671892),(2182,824258248618221716),(2183,68311466946661350978650258),(2184,7896044216645155479575),(2185,106664776065170),(2186,824258248953856148),(2187,115461787773155301506318398),(2188,13020602547),(2189,113262516879511),(2190,767598994579597709721581092926),(2191,76775423608152081772757166),(2192,8781587038872203018398),(2193,8707921672961711890605),(2194,1860115304400543806),(2195,8707723493685574607012),(2196,1121524414011711682),(2197,208922913775708),(2198,208924122628188),(2199,229265087742044),(2200,138554169565276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c46b8e6d01c5 0x262c1db89749cdb 0x44cc3b58b34a267 0x1dae4d789eb139a) (w 0xc527d5cc631f55 0x86c01d51359f4e 0x1ee03d800ea26f 0x106e014841b0a6e)) (q (w 0x3a3a89cd0d70a6d 0x154007513b89c2 0x367400740558a6e 0x16744fd8053227b) (w 0x19ac3698bf6a27f 0x2cc47851418fae 0xb28a1c5550e4e 0x1ec016513da27a))) (q (q (w 0x1a541129137228b 0x264c5db8996a26f 0x2a948a4c9a1228f 0x452e4ce872b11c2) (w 0x452a8a6c5d31609 0x348c582446d88da 0x1afc37d846ca297 0x14dc4479143227e)) (q (w 0x11742378f9f082e 0x117689d90b72282 0x774016828504fd 0x1884348841b0076) (w 0x14dc2cd849f226e 0x11bc2708f9f082e 0x42dc8a0865908ba 0x14da20dd0b72022)))) (q (q (q (w 0x11bc7cf8417227e 0x21a236d0b72282 0x3e9c0a680e52212 0x304c2ce812b00a6) (w 0x166c1d5868d0a6e 0x11bc22e841b08da 0xeae85b914108e6 0x106e07c81032279)) (q (w 0xeae1d5866721bd 0x89631082250d29 0xd8a22ec051001d 0xe1c4bc446d8716) (w 0x11ce2748c5c88df 0x36c2346c2a52121 0x6ac1704c138a12 0x1ddc239859aa16f))) (q (q (w 0x442630c9108a26f 0x64289dc103001d 0x894007513d834a 0x4506376803aa27f) (w 0x450e34982770d31 0x41928a7c5b913b9 0x43944b05065865e 0x3c7c310845ca1cb)) (q (w 0xa5c4374f1f8e4e 0x2d6409188a8a2a3 0x413682681a2a2a7 0x45564e285b91365) (w 0x26e44d98b831345 0x456604b891ea2af 0x456e4b28b8312dd 0x28528aecb831309))))) (q (q (q (q (w 0xd8c1d983b50422 0x98410a43b386be 0x248a10ac36306be 0x2482130c9c917ce) (w 0x443a490c9c717ce 0xb82887c6951f1a 0x25fa8afc2a1065e 0x14da8b0c9830ba6)) (q (w 0x370c4e051638102 0x45960a9859e9b87 0x262c4c185b912f9 0x45a602b800ea2cf) (w 0x266a8b5c05f05cd 0x15c478050d3a1a6 0x1b045508b34a2db 0xc3406883149543))) (q (q (w 0x45c62848990a2df 0x2a401d51739326 0x45de8838978a2eb 0x3cb44c951798e9e) (w 0x1e043b9517b9322 0xb8419f8088a2fb 0x453c4f5517f85ce 0x45568aa89cca29f)) (q (w 0x435a8c0d14f1371 0x61c465518396d6 0xccc86e91858e4e 0xdc86151878542) (w 0x166c2ce8c5d2313 0x46364838d00a317 0x437a8c7c45d1d15 0x75c18651918cc6)))) (q (q (q (w 0x46564538cf2a327 0x264a1d5d1910755 0x459405c51918ba6 0x46468c88996a2cb) (w 0x28e22cfc1050b3d 0x2ecc67b51979e9e 0x466615190909767 0x2a828cdc5b91375)) (q (w 0x27c44d7872b0c1e 0x27d44fc89eb139a 0xdec10e800e9543 0xa8c20b8ef3005a) (w 0x437c29b807d010a 0x46767cf83ab09c2 0x23d48cfc69f1335 0x4386870919ca343))) (q (q (w 0x248c49f8f2b0d75 0xe0a35dc9ad13ce 0x3f843934f2b8452 0x41c85d800e9fc3) (w 0x468e1d5919d8b3a 0xc6400880970ff5 0x469615887268ff7 0x166c2ce84bf200d)) (q (w 0x469e87583aaa00f 0xdec1cf8a9f1339 0x437c8038667043a 0xabc87084e107fa) (w 0x2a7e8d183ab234e 0x1d92870c6c11335 0x238455291a3a1a6 0x23c488751a78e56)))))) (q (q (q (q (q (w 0x414525836f049e 0x3bac1bd436f8442 0x40bc24f822106de 0xeac270859b0b3a) (w 0xabc795436f953e 0x13861bc86988757 0x31ca478c18f0e4d 0x2ca41b74a9f8efe)) (q (w 0x2ca65fd8b3486df 0x258c795c3211261 0x46a62848b82a21f 0x24528d5c1cb04fd) (w 0x3bcc1bd4e839d06 0x1d7420a901aa35b 0x253c0cf8934a037 0x9cc13b8654a35f))) (q (q (w 0x407e80f85fa8cab 0x27c25dac6091769 0x43843b251b18c12 0x26ec75c8922a367) (w 0x26b449f89c912b2 0x466e8cd89de9d73 0x407a70bcbf11c2d 0x15dc78051b58ade)) (q (w 0xdbc1f8859aa36f 0x46e656a912a86df 0x2a5659b84291529 0x259a59bc4492241) (w 0x45fa8ddc9350376 0x427a8decef30546 0x271c4e489690376 0x33fc4d051bf926e)))) (q (q (q (w 0x46568ca88f8a383 0x266a2cfc59f0075 0x2ee44f751c38c12 0x2a9c75251c593d2) (w 0x472612783aea38f 0x3a8e5c49b0075 0x6dc3dd449b8936 0x30c20cac1950526)) (q (w 0x203c14147bb8d82 0x20c2c2480f8f7a 0x1d3a618c5330a76 0x3cdc2ab51cd8722) (w 0x47461de87bca39f 0x38f265ed0b11979 0x14246194e3d8db2 0x3fc24a802ca3a7))) (q (q (w 0x24528eac59d0b36 0x10cc1fd51d79922 0x2d165a28766a3b3 0x3c6a847d08f12b1) (w 0x126c2cd4f1b8562 0x268c2dc89a88937 0x47760dd82faa3b7 0xe028efd1db135d)) (q (w 0x12c427b51e18d16 0x33222bc45508ae 0x6e454b40cd827e 0xe2c148835c827f) (w 0x3360a480cc952f 0x115e3ce886d08ad 0x14ea8f1c0fd0b39 0xbcc64e51e5810a))))) (q (q (q (q (w 0x11942a942f38852 0x29400744658aae 0x28062ba8a00993b 0x25e28c8d1912345) (w 0x1f429d51e79926 0x26143608986a3d3 0x2cc219800ea3d7 0x1efc7dd859aa3db)) (q (w 0x47be0cf8f189f77 0x21ba8f8c0650bcd 0x3af41e085ed051e 0x284c6a8806f107e) (w 0x52c1328e050066 0x2a945e28ba11d4a 0x238c4708b01102e 0x2ee426d8baf0e5a))) (q (q (w 0x14142b085f8a3e7 0x5340948168a3eb 0x35cc1f28a66a3ef 0xf9a8fcc29f06b2) (w 0x21ba1f3c4db0a82 0x213c1e083e723f2 0x6e401987c1107e 0x52c26d87bf0376)) (q (w 0xf9e5dc8ea50d82 0x3cfe5808ad51e7d 0x293c55283e7175d 0x113c39588e911c2) (w 0xf9e6138b5517e2 0x2ee47a78e091d49 0x3c6467b8b81173a 0x2c0456a8a4f154a)))) (q (q (q (w 0x309e47188e911c2 0x49426a8d550911 0x2e7453684b70476 0x229c60c8f1919ee) (w 0x24143df8ad5120e 0xf9c49844d58eca 0x135c24443e78cd6 0xf9e1f389989aab)) (q (w 0xbec2a2814923e1 0x1aa431545458c82 0x10bc3204e09881e 0x1d3a8f8c005036e) (w 0x1512722c5c31c8a 0x133626681bb0532 0x28da032c5d900c9 0x17942a2ca131c8a))) (q (q (w 0xf9e1f3899aa3f3 0x31448fdd00d0e9d 0x47f65d285b9188a 0x386c41f829d0781) (w 0x1242a382ef0066 0x366c5e58509028e 0x60e121818285df 0xf061fe8c0706dd)) (q (w 0x17d241fc56d0a65 0x21b450984f51d22 0x3c52603c025146e 0x213c8f84f158b7a) (w 0x3cbe1c98f2ea3ff 0x3612900c4990991 0x47e42f352038f12 0x52c31e84db240b))))))) (q (q (q (q (q (q (w 0x3d3c56a8aad0ec6 0x238455288e9149e 0x181c4718b011c12 0x353c7448796a40f) (w 0x1ed4203884d23e2 0x3cbc3178a37171a 0x23a45278ad5033e 0x238c5808e091a56)) (q (w 0x396c7d0484d8c0e 0x396e56a8b010d52 0x3a744c6b12401 0x8846ce8a35946a) (w 0x8940f28be8a3e3 0x2cc320800f019a 0x245420f84370866 0x258c64885510aa6))) (q (q (w 0x238c58086070ac2 0x23ac3ec88e9149e 0x16242668993026e 0x293c4708a27155a) (w 0x2c04695860711d2 0x475c4b140cd91c6 0xc841958993099b 0x1afc8fc9205019a)) (q (w 0x1624903876715e2 0x34ac56a8aad0bd2 0x23a45278f4f1602 0x238c72d88e1154a) (w 0x12ec31540cd9322 0x6e43668c9a97d3 0xf9c066899ea3af 0x1f02066c72b0cd6)))) (q (q (q (w 0x175c2ec806523fe 0x181c4718aad0ba6 0x1964748a4f23ae 0x10dc21980b3227d) (w 0x47fe2a88553227f 0x265a445c61f1115 0x34ac032c44f00ca 0x17da902c8e31602)) (q (w 0x16fc27a874f023a 0x284c3de8a3710d2 0x26dc904c5d70bb2 0x227c56a844f240a) (w 0x23a452791d711d6 0x238c5808d2b1cb6 0x24f44c95205933e 0x265c4b189150ba6))) (q (q (w 0x25b449e891ea417 0x47427a85f6a41b 0x1ef40f3874f10d2 0x483e2eb85d90b72) (w 0x483457891f91389 0x113c2c4920f240e 0x23845528ad5155a 0x238c72d88eb113e)) (q (w 0x174c49e89b2a3f3 0x48364db89671232 0x238c5808d2b23f1 0x47e64748a4f23ae) (w 0x42644ba893d124d 0xc84195920d23f2 0x1cac066866b240a 0x47fc38185f8819b))))) (q (q (q (q (w 0x15842a980b52022 0x33449851f98a0a 0x1ac41b78e88819b 0x96c13281e8a3ff) (w 0x266212dc25d0ece 0x480c03240cd819a 0x21bc02480ca80cb 0x5403185290bd6)) (q (w 0x3b0c3de850f0f56 0x101c4cb85d70bb2 0x67411c8a9903de 0x19400f80231112) (w 0x20045569203089e 0x238c58088eb0fb2 0x23a452791d70c0e 0xcac90540159322))) (q (q (w 0x54396401f8642 0x26644989203003e 0x561f3866b019a 0x7e77982a32011) (w 0x47e44268d011296 0x14148ff844f0a7e 0x2a943b483b11656 0xbbc4c9406591c2)) (q (w 0x2cac3b4899f00ca 0x181c4708b3b154a 0x1cb44748a4f23ae 0xf9c33580151322) (w 0x1243e9809c80cb 0x14240a3886f0f82 0x1da426689931b36 0x2cec8eb89911656)))) (q (q (q (w 0x23a44708a4f154a 0xcac303872b11c6 0x12600a80650642 0x265c72d884d23f9) (w 0x227c56a8af7133e 0x2a943b482ef11d6 0x238c58286cd0d96 0x181c39688e11676)) (q (w 0x2762e18b0880cb 0x8e64c180cd9a7e 0x54335844f00c9 0x47f44cb40658092) (w 0x227c56a8af71cb6 0x238455288e311d6 0x1941938049133e 0x34fa032c72b002a))) (q (q (w 0x2cac603425d9646 0x227c6228d2b23ae 0x2c0472d8a4f154a 0x23a447088eb15ee) (w 0x26fc4db872b11c6 0x54335844f00ca 0x1d72024c9310092 0x337484340659c32)) (q (w 0x140426442efa012 0x12d431544cd8932 0x1ef443484f5081e 0x17ae2f885ef1d22) (w 0x149469182cd1295 0x22240ce823f1532 0x16dc2dd8065180e 0x181c35789970bd6)))))) (q (q (q (q (q (w 0x1abc26642cd9656 0x205c44f82cc909b 0x1cac47188eb1602 0x238455287650d9a) (w 0x2644426844f0e56 0xb3690186af06de 0x24bc01683a10eb9 0x1946038387045e)) (q (w 0x1b342f585b70b76 0x24ec30387651656 0x23ac5808aa5113e 0x24d439588e311c2) (w 0x21342279203059a 0x19ac02486af06de 0x564cc801507ce 0x14d4024c077001d))) (q (q (w 0x5341b78169044a 0x3c9438186fb0252 0x167476c901f143e 0x106c77a40778ada) (w 0x167479291e90a76 0x34ac72d920882d3 0x1dc227899f132e 0x2b5433583e7002a)) (q (w 0x238c58088eb113e 0x1cac4748a4f23ae 0x105c26440779262 0x1ac424c82cd8a02) (w 0x1de03b8998909b 0x20fe1b7883f0cd5 0x34ac4cb825d12f1 0xec44cf801f1cb6)))) (q (q (q (w 0x2b545528b2b0ed2 0x1cac47188e11602 0x39744318c069613 0x265c4a5899f19ae) (w 0x2c0456a8aa5113e 0x238447586cb0d9a 0x2c246c1914b11c6 0x20fc584c931089e)) (q (w 0xf9c00a884d00ee 0x14da41fc9990cd6 0x15b43018c07825e 0x479404290aa8c07) (w 0x2664584866a99bb 0x1c0c3828cdf0c06 0x544268077107e 0x11ba03bc66b07ce))) (q (q (w 0x1e24099802d073e 0xdbc3ae80650a76 0x213403b86af1b0a 0x5633583e7002a) (w 0x1de30f84a123b1 0x5141b0817b06bd 0x1ee451b880d1426 0xf9e58088311a56)) (q (w 0x3824301ca0f1749 0x1aac301483f8d52 0x544ce46039a56 0x284c27a8bce802b) (w 0x1b2c216863c89eb 0x28dc43684f4941f 0xabc64c44f5804a 0x4142ce486d8c42))))) (q (q (q (q (w 0x1d945fe91c49613 0x27a44f786c109aa 0x8840d58254979f 0x3a225fec3990512) (w 0x12d422c4c998a06 0x43144574e898026 0x64435f81b3038e 0x18840d282af1b3a)) (q (w 0xa8c7ec802c9deb 0x3a5c71e859e9fb3 0x402687a861f0942 0x40bc5fe82211dea) (w 0x8d277ac0151332 0x22444df501f8932 0x40ba843c9eb135e 0x3bd677a90ab8d66))) (q (q (w 0x452e153805305cd 0x1b341b281450bcd 0x5d464d876309be 0x20c4527828102e6) (w 0x22a447188e90e42 0x10345ea872b1e5a 0x26bc4df898b0c0e 0x4c22c4f2d93d6)) (q (w 0x1ab40368e88a38b 0x2d3c46187ab0a5e 0x1e5c6a78aad198a 0x238c474850f0a1a) (w 0x2f5439588a90332 0x26fc4ae8607081a 0x9fa461c9eb135e 0x41bc88a81fb07a6)))) (q (q (q (w 0xec808821b0d2a 0x167450f80530206 0x2662744c1ab0512 0x44f435f81b31936) (w 0x188410f82a51b3a 0x293c7928e89001e 0x952744c72b11d2 0xea400781a5043e)) (q (w 0xf4a10fcf250512 0x7d40fe827f0622 0x404410d83a904aa 0x3e9c081805b0076) (w 0x9c10f859d143e 0x3bd400a8e890512 0xfec5ee8d0880b7 0x8920fec61f0942))) (q (q (w 0x264210fc03b0db2 0x8968bd898f081a 0x103429781212019 0x2ab44bd897d1d13) (w 0x3fb289ec6a911c6 0x3d727f6c00d0c3e 0x44f43a74f5d8326 0x260c8b389851e16)) (q (w 0x238c56a897b12fa 0x45ee8a987b8a27b 0x47663108e97043d 0x26628fcc5b91321) (w 0x48263d492058c0e 0x3a905c8631719 0xb407c80fd23b2 0x3fb42ce859b0932)))))))) (q (q (q (q (q (q (q (w 0x12ec0888d8aa41b 0x17a464c8f2d005a 0x2f5411e866d0b12 0x26fc4d789eb0c0e) (w 0x1edc08b8df89933 0x1d8c366836506ba 0xa040b981751936 0x362a140c7210a1e)) (q (w 0x17641408d4d22a6 0x162464c89e30bae 0x2ab4206898b0cda 0x8f44748a4f1062) (w 0x1cac4718b01210e 0x26bc4f5860717aa 0x3bd49064281937e 0x4a42ce405b80b6))) (q (q (w 0x465c4dc4c998bfe 0x175c2ec85b90b7a 0x277444889b69bf3 0x1d2c1c691df1bf2) (w 0x2b54140913d0e9a 0x238455288e9149e 0xa0639588e31602 0x421c3a58f6522cd)) (q (w 0x238c5808ad50502 0x44420e8c990e56 0x10763eb853a8503 0xa042ce859b0256) (w 0x3bd400a866703c6 0x1acc38287030d3a 0x16e02d86b119be 0x26b44dd86a91d11)))) (q (q (q (w 0x2b545c0874b0e9e 0x424a140c2b5155a 0xa8c1cc81ab1496 0xb0c2974891804e) (w 0x26ec4ac8a7b081a 0x2b545c0874f135a 0x3a92161cb01155a 0x25644a78c99a40e)) (q (w 0x3a264708aa512ae 0x1eb443580131d09 0x10342e18a11146e 0x1aa43a489ad1376) (w 0x147c196486b8d3e 0x49415c84b710de 0x21ac3a6862d0c56 0x2b541618b4f1d12))) (q (q (w 0x238c4748b01155a 0x78c2c488910e56 0x179a508c22f17e2 0x3a9413284db0296) (w 0x293c5528baf1772 0x2a8447488e10a7e 0x28444f589f10e56 0x16fc6fc4a118b12)) (q (w 0x17b48a94aa18586 0x5cc7028df71d0b 0x29ec2068ef584ca 0x2ebc5dc8ea51742) (w 0x27ac4f889af137e 0x293c55288911542 0x238c47488e11602 0x8bc5f88a110e56))))) (q (q (q (q (w 0x68c14e835c9123 0x29ec40287f11ba2 0x2e343da92071e9e 0x1d244f389ad130e) (w 0x23a452788310d3e 0x2c0470488e1154a 0x26b2508c5c311c6 0x28445c389ab184e)) (q (w 0x26ea508c8e31602 0x2844796c9b9184e 0x2fc40f188e32372 0x16243959093856a) (w 0x26128a9c5e9045e 0xafc4c3897d23e6 0x21ac3168f650e9a 0x2b541618b4f149e))) (q (q (w 0x23a47448b01155a 0x17a48a9872b11c6 0x8bc5f881e30b12 0x46e45918df8857f) (w 0x8bc15a913d2126 0x23a452788e315aa 0x37e639588e1154a 0x27744ef8c99136d)) (q (w 0x293c5528df91542 0x1cac47188e911c2 0x8bc5f88589057e 0x38147428dda857f) (w 0x2a86132817309b6 0x2e845d78bb91d4a 0x23845808a4f154a 0x103439588e311d2)))) (q (q (q (w 0x26bc4df898b17aa 0x224415f89eb13e2 0x3a15fcbf1045e 0x68c0b88891a3aa) (w 0x2e1c11e87b50fe2 0x382452589ad17aa 0x26aa64cc8e31602 0x37e634f8b87184e)) (q (w 0xd3414085c31932 0xa0615a88e31602 0x309e4ee8c2713bd 0x21aa140c2811e59) (w 0x26b44ac8b8710c6 0xb0e1618df90b72 0x2b545a78f2d0502 0x238c4748b01155a))) (q (q (w 0x2e843518ef48503 0x2ee47528bd5081a 0x26bc4df9087175e 0x293c55289eb13e2) (w 0x23a447082811602 0x199c0f1872b11c6 0xa0602d8bf1002a 0x2f545c3823d2125)) (q (w 0x2c047968bf1135a 0x2842435c5e911c6 0x3c645ce8b810476 0x2fc40f185e910d6) (w 0x238c56a8b011e5a 0x1aac8cb486b856a 0x2c8c7c88ba513ce 0x44f461385d70bb2)))))) (q (q (q (q (q (w 0x293c56a82b510d6 0x38244708aa511d2 0x2fc44718b011e5a 0x2ab456a8b4f0586) (w 0x238c4748f2d1602 0x2a82161cbf103c6 0x2f542068ba10d46 0x421c5d78bb91d4a)) (q (w 0x27c44d789bf1316 0x2c045278aa513d6 0x238c47488e10586 0x162415f82810e56) (w 0x16c5f880150cce 0xafe5ae90868503 0x1b0436385c51355 0x2b54580851d1f76))) (q (q (w 0x1cac33388e31336 0xa06140805b002a 0x97c35182310c59 0x2e4c0bc81c1076e) (w 0x1f04403885f0fee 0x136c6fb84230296 0x2ebc5dc8ea504ca 0x2c043df8a4f154a)) (q (w 0x70647188e911c2 0x27c44d790cf0e56 0x78c2c4828113d6 0x16c5f880150cce) (w 0x8c63598bfc80b7 0x10345808aad1461 0xa06132876684bf 0x97c45889051e99)))) (q (q (q (w 0x3cbc5c687bd0d9a 0x28c2161c60710c6 0x1aac47c88a710ea 0x20fc2dc8f0b0586) (w 0x103430385d70bb2 0x16e02d899c8587 0xa4842861f21e9 0x1afc1d8886d003e)) (q (w 0x238455287650ed2 0x54118805b0e56 0x1fde28191fe8b8b 0x21ae00a8667131d) (w 0x238c56a8e5b0199 0x1da44bc89910e56 0x2404117860705fe 0x1aac69f8978819b))) (q (q (w 0x238c5808e5b170e 0x1da44c886070e56 0x444480860705fe 0x16c3fb80cd005a) (w 0x8e2066c86b0b8a 0x181c5c386ab23fa 0x1da472d8ad51602 0x976515825c8473)) (q (w 0x1da411c89b712fa 0x2b5472d8aa5113e 0x238c47088eb15ee 0x21ac17f80cd0e56) (w 0x171415a805b0c0e 0x14aa066c99f1332 0x353c3d48239857a 0x252c7978199171a))))) (q (q (q (q (w 0x10345ea8b87047a 0x396c56a8aad0c0e 0x23844c789911602 0x1716333872b11c6) (w 0x22fc4628d4f22f5 0x66446184bb0d5a 0x25742068bd50342 0x17144d789bf057e)) (q (w 0x19b433381e30c0e 0x2eb438e8408857f 0x13742698c3c8b8b 0x17145c688c90d9e) (w 0x3cbc3b2876904d2 0x2b545a78aa510c6 0x23a44708b01155a 0x27ac4ab872b11c6))) (q (q (w 0x852269c9ab1372 0x48c08c82cb0332 0x1da46ed8d3f100e 0x396c5528a631456) (w 0x238456a88171062 0x22fe148838b11c6 0x199c06682bf09a5 0x2674336805b002a)) (q (w 0xafe2148d14819b 0x1da41d8886d21e5 0x16c269c7650d7e 0x22fc4bc48c39202) (w 0x3c7a45fcb2b1296 0x22fc150853b155e 0x267c68086070782 0x1da41d8866d1332)))) (q (q (q (w 0x5439588e31602 0x2404461805b019a 0x2eb412e40cd933a 0x3d521e0cb0115aa) (w 0x135487348bf8556 0x13564d686c10eca 0x230e02d80cd234d 0x3344618bcf13e9)) (q (w 0x305a02dc58900b6 0x3c6c00740cd8f12 0x116406480709187 0x842798f410332) (w 0x14bc356850f0bda 0x10345ea8b871152 0x23ac44f8b4f155a 0x1cac47488e31602))) (q (q (w 0x116669c80c98c0e 0x181c5ea8b87047a 0x13ce39588e31602 0x34e43e688c70191) (w 0x8f43db879d1426 0x17644c88bd5170e 0x1d1c26f86cd132e 0x181c4718b010cda)) (q (w 0x22a2064c72b131e 0x8f450985ed1a72 0x10345ea8b8702e6 0x9944c884db0bce) (w 0x1d9c31e8c9b0296 0x1624066898f0192 0x2c044708aa50a7e 0x1cac4748a4f11c6))))))) (q (q (q (q (q (q (w 0x1f92066c9990c0e 0x14ec24c855f00ca 0x3342ce859b0a66 0x221422c40cd8d5e) (w 0x2f546fb81a10f92 0x26441328951138a 0x18f464d8c3500ca 0x3244c784990ece)) (q (w 0x1abc33687470b36 0x238455288e9149e 0x26a2064c72b0c0e 0x255222cc9a50ba6) (w 0x2542462c9830522 0x322463c97f0522 0x3344cc92030cce 0x32633386af06de))) (q (q (w 0x27ec20d839f2185 0x1d5429d84990df6 0x16742cd875d1e4a 0x5406486af06de) (w 0x377c31740c980b6 0x155a066cb0110de 0x2672480c00f00ae 0x21b400740c98192)) (q (w 0x231420680cc9423 0x263a066c9a912aa 0x1f2444280cd09e6 0x238c3a389791bb6) (w 0x2a943b48b2b0c0e 0x2d62066c72b11c2 0xdb43ae44f3857a 0x1d52462c7250d2a)))) (q (q (q (w 0x28c624c84c90e12 0x1afc1d888c505de 0x1abc1b787650ed2 0xbbe39588e1154a) (w 0x1abc032866d0199 0xdbc9018a311322 0x33633382ef0d5e 0x1da468083b11e3d)) (q (w 0xe7c12286950e4a 0x2a940fe9201005a 0x1cac47488e1149e 0x14ec38486fb0266) (w 0x181c066875d0eaa 0x544cc86af06de 0x16e4ce80c900b6 0x1caa064c7ad2389))) (q (q (w 0x16c4cd40cda38e 0x2a940e08ca483fb 0x162439586c111c2 0x2fc40f1886b03fa) (w 0x26744cc805b002a 0x16e5f991a4802b 0x2c0440b8d2f10dd 0x7f628489668383)) (q (w 0xbea177c12d0b39 0xa443d447ad9056 0x231613a837c90d7 0xc646b581c11161) (w 0x28c61478607033e 0xe02550c26b0e2d 0x337c8ec4b5d855e 0x2f3e0d988ae9743))))) (q (q (q (q (w 0x1e3a00ac0151341 0x147c437829f053a 0x1ac480f4bd5880e 0x2ff63628fb897e7) (w 0x309e6a790710f1d 0x2f543c78cf707d9 0x38242e18b8d10ba 0x21bc14e829f1602)) (q (w 0x15d478043ed8c0e 0x30f6022807297ab 0x3266097813105c5 0x642697c6210321) (w 0xc745ca41918452 0x9444985c6972b 0x239c45f800e8b8f 0x68e3f881a29127))) (q (q (w 0x334a123c247205d 0x15ec19d807f02ce 0x3fc45d8fd88fe3 0x334e2ba85329177) (w 0x3c6a694cd671a51 0x308c29b4d398442 0x34a62848d289ad7 0x29e653c848d0c55)) (q (w 0x29e251eca3d0eb1 0x13042cd4a798c0e 0x13063ac87551c32 0x3d7a246c0670919) (w 0x1b547374ddf8102 0x3a702c0151bf3 0x28a44984e8580ea 0x28a64cc896312f2)))) (q (q (q (w 0x2c0a744c0a7001d 0x34e451a4ef58ef6 0x1b546ce82210732 0x19ac266802d002a) (w 0x1c243b84a3586de 0xb424c920121de 0x28d2785c36f0daa 0x28d600a8f0b0462)) (q (w 0x43bc1148a4b0711 0xa4013801f1fb2 0xe2600a86d5146a 0x14248a783ed22cd) (w 0x28a41d88e8e87db 0x1d446583170662 0x54392861f001e 0x3c8a5859c80eb))) (q (q (w 0x9141218a358942 0x1d4121c6950d26 0x13340168d9d0712 0x5436a836f0cd6) (w 0x187c742906e80eb 0x91451a4f1f8676 0x6ac78f86950d26 0x166a51ac6d51b3a)) (q (w 0x28d40168f1f8932 0x5203ac01500ea 0x344c5144a359d1e 0x31dc1d8803b079a) (w 0x541c48a1f146a 0x1b546ce82429453 0x278c0de8dce8487 0x52426f8975124e)))))) (q (q (q (q (q (w 0x2cd48d483ed0c82 0x477c8aa842923a6 0x238c55690ff229e 0x238459d88e9149e) (w 0x264439588eb204a 0x95c1e69127070a 0x8bc2c48c770076 0x3c842c385511d1e)) (q (w 0x28a450f86670356 0x1d41c482430c0a 0x1d600a8ef51c0a 0x126490087091fd5) (w 0xdbc00a8075005a 0x478c00740758712 0x476420d859c8487 0x9c7f6824307db))) (q (q (w 0x1b541c480750052 0x3f9c3b84075802a 0x1d4381876e8487 0x47c203ac0150daa) (w 0x5a21c4cef31a72 0x1b541c4884d0daa 0x1d4335836f109a 0x33740164389802a)) (q (w 0x1d4335884d0712 0xb411881688713 0xdbc00a8f1f0daa 0x1d41b7838923ca) (w 0x1a6c006824282d3 0x22ec78387d70832 0x1acc35891e519ba 0x1d40b4870319be)))) (q (q (q (w 0x3a3a03ac0150daa 0x88434b849f14be 0x43b20b4c0150daa 0x86c118ce8f18ee) (w 0x1b546ce81af2062 0x1dbc00a81690752 0x545e080150daa 0x3a3c5718a5e82d3)) (q (w 0x5478580ff002a 0xd720d7c07502d2 0x3eac8bc9167220e 0x8341d883cf133e) (w 0x476431086951d1e 0x1b543c191e3001e 0x13340168fed1062 0x238c56a816906de))) (q (q (w 0x1d433581af1b06 0x5436a876f002a 0x3c6a0b4c0151782 0x40220d7c1071892) (w 0x5474783cb23b2 0x90e53f894a8437 0x459c1218a7b137d 0x155c12a8193044a)) (q (w 0x431407e8fa7005a 0xf34223859d0c0a 0x3c01c90b104ea 0x205c58083a90462) (w 0x480439588e3131e 0x1c2c792870906de 0x199c10d877b0f06 0xfb400a807502d2))))) (q (q (q (q (w 0xdbc36a92011e4a 0x5474780150e12 0x1d600a86d50ede 0x14ea0b4c6d50edd) (w 0x480420d8225a186 0x5436a8f250b3a 0x86c384807506de 0xea03ac01502d2)) (q (w 0x441c3a6421b850e 0x2b541c4c9790463 0xf2450843ed91c6 0x1d43818168899b) (w 0x11948e74075802a 0x1c2e599897888cb 0x22ee74783b11296 0x22ea508c1551d1d))) (q (q (w 0x20c44cf859d01d2 0x543bd872b11c6 0x47a450881089177 0x1c0c1b791e50b3a) (w 0x265a084c8bb002a 0x44ac8cd89911f22 0x284656a899f1177 0x28d63958a2991c6)) (q (w 0x543bd87830212 0x11942d1410980ea 0x1b8c01d815702aa 0x11963b78fd31d1e) (w 0x1dbc74786e320cd 0x1b8c1e687709893 0x3a3c3718fbc99bb 0x34e62ce8fd30ede)))) (q (q (q (w 0x34e26cec29706bd 0x3122084c0150212 0x466c4f84c499fa6 0x190417887a89a73) (w 0x5d41318fb885e3 0x3eec2cd847f0cfe 0x49434f87bf069a 0x2e745808f190476)) (q (w 0x2e0425b8ad51702 0x267c56a8b0119ee 0x266c00a88e30ef6 0x42403a8bf10e56) (w 0x3f4c560876e80eb 0x1d40848e8f0796 0xec43ba4015802a 0x426371877080eb))) (q (q (w 0x285a00ac0151339 0x5a2131c5150baa 0x127c12341698ef6 0x896112859c848f) (w 0x167429d81552185 0x46ec68d89669b9f 0x5441e84e0592fa 0x3bd637e86e30bfe)) (q (w 0x430a785c12d0759 0x55c0724f1f829a 0x59c2fd4f2d82a2 0x3d3617b89629e83) (w 0x24425f4c4b717d1 0x251e4b389471712 0x31a2405c80b01e5 0xf343bb4c69849e))))))))) (q (q (q (q (q (q (q (q (w 0x3d7e01b90c09eab 0x24527dcc4e90949 0x3ef64c8894b180a 0x12327d4c5b91f51) (w 0xa5c609448d80de 0x26ac4b7869f081a 0x171a609c9b9138e 0x2cd44c745c78246)) (q (w 0x3f9e8b887c3149e 0x3e242068cc51161 0x26944e689b3237e 0x304c4f54cc58d7e) (w 0x304e5f8898513ce 0x25d44b28d111f61 0x3bd27c4c991052e 0x1dbc3b98c490efe))) (q (q (w 0x2dca77ac0150efe 0x262c4bd91670d3e 0x1c847c4898712fa 0x304e6098bf11fce) (w 0x1afc60991551989 0x119433286631892 0x3bd400a877f0ede 0x1dbc379836f1b9e)) (q (w 0x304e00a877f0ee6 0x31264dd86c11381 0x33164d686c11361 0x33e277acfd512bd) (w 0x24243b39117081a 0x2cd44588a4f1602 0x3cdc2cd4fe797e2 0x158c7f6c5511fd7)))) (q (q (q (w 0x171e2e3852aa013 0x15bc8da8f1f0a6d 0x2c05b4f1f8b3a 0x12a443484f6816f) (w 0x268227bcd97184e 0x228c53e84291772 0x266c4c9840d19ee 0x2f7a434c98f1322)) (q (w 0x1a8c4588aad0b8e 0x103459c863d0d42 0x26bc2848429219e 0x21a44e689f913e2) (w 0x40242f48bf11322 0x5460986630b12 0x1c141b745c79332 0x171c2b785f90a66))) (q (q (w 0xf047f345c7802a 0x174c5db82ff120a 0x25f44d189c11892 0x21a65f889b71366) (w 0x312684a8ab719f1 0x3ebc47c91550e95 0x33e634f86c11c2e 0x34e46cbc5d317dd)) (q (w 0x312467c89c913be 0x116460c4c49881a 0x26b44d891db198a 0x247a434c8691892) (w 0x5e449d898309ee 0x29b433d8ba50ad6 0x216c47d8551175e 0x109c2118a7d1172))))) (q (q (q (q (w 0x228c4558a47083e 0x1a7c3608cf71f82 0xc7c0f644f7881a 0x266a0f6c011076e) (w 0x1994434898f09ee 0x198c85f899117e2 0x267c27bc0151826 0x10345bc485b8b8e)) (q (w 0x26e44d589eb0d3e 0x198c42d89dd13ce 0x3b8242dc5c7002a 0x1b0459c886987fa) (w 0x40ac20f899b0d3e 0x116622c84d49157 0x45244838b291325 0x2fc445584590d82))) (q (q (w 0x198c2e38c1310b6 0x1ef226ac589002a 0x2fec2a691d7012a 0x2c645c689071102) (w 0x23cc695825d1646 0x1aec716840b1146 0x174c214893f1246 0xbfc1c391b71392)) (q (w 0x261c4e489df0ba6 0x1624455845909aa 0x304c2e3885b17e2 0x97600a86630cca) (w 0x268222ccfeb2055 0xe1a12ecc1304ba 0x20ac66589751616 0x107c18b8bb9116e)))) (q (q (q (w 0x29cc8158741011a 0x257226ac9f90aba 0x376c2058ae50e6e 0x1db422a87df0762) (w 0x214c04689090022 0x2a545278927102a 0x10a459a8b071822 0x135484c89cd0ed6)) (q (w 0x26bc4a189e3219e 0x9744c589f913e2 0x545f886650cc6 0x266442d85c71826) (w 0x1cd429984f684bb 0x1c0c1b780150f16 0x9764cc899f04ba 0x1c9c745861f08b9))) (q (q (w 0x102e5b582a1230e 0x30b226ad0e90b39 0x1da462280cf027a 0x229c39085f123ae) (w 0xbfc44d88b1120a 0xb0c12f8a7b0f46 0x180c303883f081a 0x102e199840a84bf)) (q (w 0x102c26acfeb09a9 0x2d04332866308de 0x345227bc01504ba 0x365a2e3c4290ba6) (w 0x1aee4c889930b72 0x198c27b898f132e 0x60400744f7802a 0x17c0c98b248e6b)))))) (q (q (q (q (q (w 0x1cde20682e305c2 0x21c453d8f5d0a55 0x1cdc14687a91146 0x228c53d4737881a) (w 0x2434148819f0f52 0x1d8c1f3476b921e 0x475c5c185c30e92 0x2eb43158bdf186a)) (q (w 0x2c045568a7d1676 0x181c6d5885510a6 0x24621f3c509081a 0x46ec4a791af0ff6) (w 0x24aa3efc93512ce 0x1ea41f3887115ce 0x103428484030ed6 0x181c33284290fbe))) (q (q (w 0x1fee2be88768fbf 0x103448a81ed12c5 0x214e14b8e30907f 0x1fec41f892d121a) (w 0x1e2c214899122e2 0x102c4c789930c0e 0x97427b86632012 0x216e4bc80150cca)) (q (w 0x24c243bc57d14a5 0x100c43b876b07ce 0x19b433284290a12 0x17e21f3c6070f16) (w 0x1f7c229857d09de 0x10344c983e71f56 0x2644303878b0cda 0x216c4bc8663131e)))) (q (q (q (w 0x198c12e84f72012 0x1eb444343e7802a 0x13de5cb8097063e 0x2cfc8ad83c110fd) (w 0xa5c201896d0ba6 0xf0621486070e42 0x39b23b5cd7b1161 0x1eb6041833f0aee)) (q (w 0x258c18f8829132d 0x10a467f89150782 0x1eb44c9898f1262 0x25e400e83870816) (w 0x3c7c22c86650cc6 0x545a0866307ce 0x2d044d0899f04ba 0x9764cc801504ba))) (q (q (w 0xb9a1e0c40d21f5 0x26c21f3c2490496 0x232a22cc9c1081a 0x6ec27b47df88ba) (w 0x216e8f4800e89ef 0x166a455c56f0a65 0x15cc29948b787f2 0x1884828800e9173)) (q (w 0x3c942cd87271e6e 0x24ee2068db09213 0x1dcc7ca8f9720cd 0x27c6214898e9307) (w 0x225a529cc35131d 0x1e1c60b4a958f0a 0x13063c384c095cf 0x305a592cabb0a4d))))) (q (q (q (q (w 0x5412e8b298f0a 0x2514067892884bb 0x3a2a59cc95f1362 0x10345924b798166) (w 0x264c7e68b18974b 0x26444cf89a119fe 0x1aee35d898e975b 0x26625d2c6071749)) (q (w 0x11ba609c997175a 0x25e2624c333066e 0x202a609cc491826 0x90c3668dd11aa2) (w 0x1d9c1ae835f1296 0x20bc2878ea5199a 0x23cc40c87c5154a 0x3eac8bc910711f2))) (q (q (w 0x90e4d0899f19fe 0x23e43e285091325 0x2452405c99f22f2 0x21d4624c98f1b42) (w 0x26444cf917911f2 0xcdc3038242998b 0x25e44c88317070e 0xa4440542438b12)) (q (w 0x25e2405c6071296 0x202c4bc4bad975a 0x293652682e29017 0x266a662ccc51295) (w 0xd043a14cf99e32 0x2226d0c56b1b2f 0x3f3a044c0530256 0x30d4229862b0d7e)))) (q (q (q (w 0x181c3e18a47081a 0x1aec4d0412b8a12 0x6ac78546bb8afe 0x22483782e3230e) (w 0x36ae150859d0e4e 0x9743a186bb175a 0x36ac26a46bb933e 0x9743a1856b0ace)) (q (w 0xb9485c8c68975b 0x266a634c08905c6 0x1aea6d5c98f1ff6 0x202a35dc999175a) (w 0x267c35d89910b72 0x15ac662480b9332 0x26443a185b90ace 0x267c40586bb04ba))) (q (q (w 0x202e60986bb932e 0x16742b38e030aa5 0x1356199833f09aa 0x13544c885b90485) (w 0x265c4cf880b0d76 0x426469442439332 0x26ea26ac9f9139a 0x29b44e446bb94da)) (q (w 0x1f1445e86bb0a12 0x168a35dc8f911f6 0xf4435d815508fe 0x168a35dd0671f56) (w 0xec0aa8157239e 0x1aec45d480b8ace 0x202c35f8b4117e2 0x29a4371825d190a))))))) (q (q (q (q (q (q (w 0x90c3bf87731fa6 0x2584601892e8d77 0x381428487a9215e 0x23cc4128bfb1326) (w 0x22f65f888bb11f2 0x25bc34f85091f59 0x26e48c089e7138e 0xcf45f888bd130a)) (q (w 0x1afc5a086bb0666 0x202c39f83170762 0x29a4371825d190a 0x90c3bf87731fa6) (w 0x31a42ce4243933e 0x22f618d89148d77 0x264c48a8879131d 0x4aa47dc291220e))) (q (q (w 0x246c284898595d2 0x1cfa574c607122e 0x300e12e8bad8f16 0x24a44bb842910a5) (w 0x214e6e189b1139e 0x2ba2601cc030485 0x13da574c911052e 0xc9455c44f78852)) (q (w 0x291409589649573 0x181c43788231162 0x1afc7c48c138a12 0x45f45a08a690762) (w 0x24b2662c3170f16 0xa5c19e8965107e 0x214c67f8c131f56 0x181c18b8cc5107f)))) (q (q (q (w 0x1e2c2bc857d15d2 0x300c4c8825d1326 0x14142fc48538486 0x2ba2662c78b1827) (w 0x9746428cc5107e 0x20fe30383170f16 0x22c4662812b131d 0x20fc19f8fab10de)) (q (w 0x26443c5825d0a12 0x300c42989930c0e 0x4ae4bc89990486 0x264418b88fb1295) (w 0x90c2bc83330672 0x97439e8c030256 0x331241fc2430f16 0x2ae44bd88538af2))) (q (q (w 0x3c144a4892f1226 0xccc19b8339107e 0x90c60189910256 0x158c60990088257) (w 0x4ae121878b0256 0x90e20f84ef08e9 0x1cfa41fc25d0e79 0x181c4c248fb8666)) (q (w 0x4ac4cf49858a12 0x2ba61a0873e8257 0x1d12601c3410e89 0x300a609c57d067e) (w 0x14545d44c038afa 0x17b41088b929753 0x1b8c4054cc590be 0x202e3b787731fa6))))) (q (q (q (q (w 0x4aa656ccad1365 0x1394283412b9652 0xbbc1d344e58e36 0x13043ac875504a6) (w 0x13062b5874285df 0x159c2a991ed0aa1 0x2486490896e99ff 0x1672694cbf110dd)) (q (w 0x10410a4db19c06 0x385e2e98ca49c0b 0x38b636281bf213d 0x1222718c12b1339) (w 0xad486244898956 0x12ae2558d549cdb 0x2f22685c6211a15 0xa948104bc98c3a))) (q (q (w 0x3c2e2ac85509aab 0x652236c29108d9 0x1bb426641958c26 0x237614888dc899b) (w 0x3fda66cc2a319b1 0xab45bc4f1f8376 0x100e2168402855b 0xeca262c56f0989)) (q (w 0x1b1c69a43b3852e 0x49e26f812696f3 0x1a69ac789112d 0x241564f5d8bd2) (w 0x13163c384c4855b 0x1eca711c6131c45 0x142c08a47b38d92 0x3e260378528822b)))) (q (q (q (w 0x1be03785bb0a51 0x338e2bd850519c5 0x10ae289842b18b1 0x29e27cac6650e25) (w 0x15fc6424a799baa 0x19945744faf8cc6 0x26144b24ae98f0a 0x4263bf8108930b)) (q (w 0x3f064948be712ed 0x1c64640cc810e25 0x3e561438f949f9f 0x4227f3d0890e95) (w 0x22c45d14109879a 0x2f0661b8bc09fd7 0x1dca61bc2971ab9 0x1dfc54f8d5da16a))) (q (q (w 0x38c47fbc77f1fa6 0xa3c7134ffb8e52 0x27e44bb8cfb0b72 0x40264e089e51b86) (w 0x1d0a80fcb431739 0x40c62bf90218cc6 0xef444e88a30bd5 0x181c14787c50f52)) (q (w 0x174c5f785090806 0x1afc43645eb9632 0x41463b487650762 0xc3c18a833703b5) (w 0x9a42f5883ca0e3 0x100c7e68b19176e 0x22722f5c5090b72 0x2c646f381471d4e)))))) (q (q (q (q (q (w 0x26642dc85eb1f9a 0x1ca4718834d132e 0x264c7fd89a11322 0x3b6a2f5c94b133e) (w 0x38c42f58ea78f0a 0x128434d45eb8e52 0x1bb411384cd0c3e 0x4216250859e899b)) (q (w 0x365e2bf86691b2d 0xeac01a908521e9 0x41c73843ab820a 0x1dca266c4cd0562) (w 0xaa45eb4e71878e 0x57e0af85f097af 0xaa418645bb8b76 0x421e707822ca10b))) (q (q (w 0x133474983ab0075 0x3a4e77786d08757 0x1ca47188f030bd5 0x3bcc24c85a29ddf) (w 0x6be00781af020e 0x17ac777861f0c42 0x2c0a777c7291c62 0x89c84150898ef2)) (q (w 0x2fcc77950938db2 0x1b5c01d81050702 0x188411490932106 0xa6c3cb4bf38546) (w 0x42568cf899ea107 0x2f4402f8a2505c9 0x1d2c47c88a710ea 0x2fc484a899f0b72)))) (q (q (q (w 0x38c41518997212b 0x2a54777833d0e52 0x1dfc63e50998bd6 0x426684c8990a16b) (w 0x65a85fce171335 0x42fc4a2892900d6 0x35345e884070086 0x229c43a8aa51d32)) (q (w 0x3ea43a588f911e6 0x425419f85b9233e 0x267c2848bf1132e 0x1ca471882a31332) (w 0x42642f58a951dde 0x26443948e311fee 0xa6c14c8e688bd7 0x1ca643a87c50a4e))) (q (q (w 0x60a2f5c5eb1325 0x2aec5c44ced99da 0x2b8c58883109577 0x239c08380b3078a) (w 0xcdc5578621001e 0x1d52734c2a9189a 0x94c1d74a3d947a 0x4256334873c9ddf)) (q (w 0xa8c5b58aaf21e9 0x24c484e899aa133 0x28c44cd509d9332 0x28c64cc894b1262) (w 0xf0c7cd50bf92c6 0x1e844cd4f9b8552 0xfcc7c947a19332 0x36c42a9447988f2))))) (q (q (q (q (w 0x257c1488b389b63 0x2ce64c689c113ca 0x2b92860c3371c55 0x410a867ca871622) (w 0x1c9c1569187030e 0xab615083331662 0x410e4b18ccb12f1 0x822873c33f0981)) (q (w 0x1e1477c50ed8e02 0x267c2dc8daaa1df 0x39a487789911b57 0x16e48954e698bd6) (w 0x26647348996a1ff 0x36ae6d589969cd3 0x2b7a3f4c2af0fd1 0x21d43b48b2b23a2))) (q (q (w 0x2dec62482c30d56 0x258c4c7894b199e 0x21d4624894a8587 0x267c2dc82c3120e) (w 0x19946d08ea7132e 0xb0e4cc89910bd6 0x2dee4c88dab1331 0x822161ce690585)) (q (w 0x6bc3934dab850e 0x43a42d141af96d6 0x1d3434f8d38a20f 0xfdc883513d8e9e) (w 0x320c0d3862307f2 0x3684393909900b6 0x39a416182a3067a 0x16e4d086650bd6)))) (q (q (q (w 0x36c2161c69f12b1 0x16c2b38da12182 0x28f202dc5eb0cca 0x103484d4c838f0a) (w 0x97a734c9bf135e 0x263c498894b033e 0x265c4c885b91332 0x16c1a68de31cd2)) (q (w 0x242212fcc830bd6 0x33a484c5eb0552 0x2454498894b051e 0x24244cb8963131e) (w 0x97e02d825f1322 0x268412f8ea716f5 0x9c4145425fa132 0x2dea38dc71b0e22))) (q (q (w 0x33fa12fcea704be 0x367a484c5eb0fd2 0x166c7cf84a5097a 0x242423c84370866) (w 0x198c3a18c4d205a 0x11e62f5825f0ace 0x3e7c2a980771d11 0x11e402d83430fd2)) (q (w 0x97c2b386630e86 0x23141c040778bd6 0x367c2808bc2897b 0x154406a84370866) (w 0x198c3a18f9f0aa6 0x16c1a180770ace 0x17ac2b386630e86 0x6ba02dc47904be)))))))) (q (q (q (q (q (q (q (w 0xcfc6d840778546 0x159c3a1847900b6 0x16e12f86630bd6 0x368206ac7250629) (w 0x2ffc68041af8cca 0x11e60dd893084bf 0x82202dc05b0255 0x2682280c2870396)) (q (w 0x159c71548c59a02 0x2dee18d8c049213 0x1dfc232880b0e79 0x3daa02dc5eb00b6) (w 0x7f44b44465851e 0x88c10c889083fb 0x47dc2ce42199496 0xec27f82238bfe))) (q (q (w 0x1e2c3328c031612 0x3fc8e445eb80b6 0x3e341c1837b040a 0x202e01a803904ee) (w 0x26164b4898512dd 0x14243d488151f79 0x2fc44c98991180b 0x202c102828d0326)) (q (w 0x6c7ca86d91f1a 0x16c3c586651806 0x202e14380350072 0x208c17c80971229) (w 0x2fc44c9850910de 0xa340d98991130a 0x1bdc10c837b04fe 0x47dc4058cdf1dde)))) (q (q (q (w 0x1cfc18b859d01fe 0x19946018ef9202a 0x17ac143805b0f16 0x94481786bc9017) (w 0x41fc7ca8cc1040a 0x3be480a880b1ce6 0x1e2c3328c030036 0x17ac143803500b6)) (q (w 0x6ac52588909017 0xcf4104820b038a 0x6c2f582871016 0x16c3c586651806) (w 0x17ae12881b0838b 0x26644c98fb1131d 0x15f42fc480b9322 0x22463c582238446))) (q (q (w 0xa3c229498580b6 0x320e27f803a88a7 0x2616584805b130a 0x3bba6cfc2512379) (w 0xdec1c1871301fe 0x2e418a827304da 0xaa443b83c31496 0x36c601a90150f16)) (q (w 0x222e436888b001d 0x9fc7778cb103b9 0x3fc01682850e26 0x40543c582190b3a) (w 0x16c44885031b62 0x28c651889909963 0x1c4c6f1c9632156 0x36c44d08cb104de))))) (q (q (q (q (w 0x26140e2805b0f16 0x74445b86229963 0x21dc05c8315189a 0x261401a878b0552) (w 0x2f0a45bc05b1496 0x86413f81dd001a 0x42f444588b70072 0x292c448870d0a06)) (q (w 0xe422581c500b6 0x414a10cccb1130a 0x112e1e189a11bc6 0x26644c984531295) (w 0x18144c8898f081a 0x258c51884ef0d2a 0x9d44d0844b0e0a 0x1e2c65882190786))) (q (q (w 0x8664c281c500b6 0x21dc18a8eb50705 0x32ac3b4444b8552 0x26648cf8fb088a7) (w 0x39a44c789911326 0x9dc13e827b0896 0x1e2c10c86bf0db2 0x71402d9015069a)) (q (w 0x60c8bf4219930a 0x2bb41bd80ff020e 0x140c44841078546 0x41e02d81071de6) (w 0x3f6478d80271b3d 0x112e66087131de6 0x1fdc30f8ef31185 0x2992386d09317e6)))) (q (q (q (w 0x47da3fbcef306d6 0x12f42fc85ff0afa 0x41c82982a30fee 0x261410c81c50f16) (w 0x449445147f780b6 0x2fc44c7899114f6 0x3f6489381931342 0x1fdc28187051de6)) (q (w 0x9bc13a844b0e1a 0x8644c281070762 0x41e02d878b038a 0xdec77985030445) (w 0xa8c083827704fa 0x16c3c589850432 0x3a0c4b141078256 0x1fa4007412b9326))) (q (q (w 0x241c440812a838b 0x88e1ce87588433 0x41a225c1510c01 0x3fb2083c05b10a6) (w 0x16c08385631fea 0x180619b8f9a820f 0x1c163c586651805 0x395a386c6010075)) (q (w 0x3fec08347f78852 0x13a4273864c820f 0x19447c6864c89d3 0x22465258e009117) (w 0x2f6a45bc33719d5 0x252c4b189150ba6 0x26444c989971342 0x251455c89289187)))))) (q (q (q (q (q (w 0x26164e089b112be 0x166a518c28f12c5 0x299601c80372396 0x42425e1cda51359) (w 0x10fc50c4bdb9dd6 0x4146f7888a9433 0x41c32b859b0b3a 0x2c2401d4bf39496)) (q (w 0x195c5f981d31807 0x10fc7f04bf3820e 0x38045f986dd0c9a 0x10fe52581070cae) (w 0x222c5888a6b0c9d 0x103430487909117 0x27cc304900894d7 0xa46744bf392be))) (q (q (w 0x2f0e78c8bc29957 0x32c611086b30d29 0x24a2674c4e90b35 0x273c4af897711a2) (w 0x9cc13b864e91a3 0x9c4136864e9b3f 0x36c6843838284e3 0x43fc4cb4de39dd6)) (q (w 0x307660e87649c57 0x378a734c1d30075 0xf646d84de3806a 0x3bbe1e48fda9d07) (w 0x225264ccc9902d5 0x1ba434d4f1b867e 0x4ae09589909ed7 0xbba7c6d0451195)))) (q (q (q (w 0x3b0464b42ef8f0e 0x3b523c3c1cf066e 0x394c5d146e98dd2 0x10a40dd831f012e) (w 0x3b562b990949ca7 0x258a7cacf0706dd 0x264c4c789311ca6 0x373a7cdc999122a)) (q (w 0x31ec01d877321fa 0x1a6a63dd08d1fee 0x2c727cfc7d71e0e 0x86c7e74fb1949e) (w 0x1f5c7cf86968437 0x3f6686f8dce9f3f 0x1dcc7ec8573107d 0x3f662bb8342907f))) (q (q (w 0xeac3b786eb14bd 0x2bca1d5cc7b107e 0x1f5c2d0483f8ae6 0xeae3bf83aa95e7) (w 0xa3c5d1819f0ed5 0x301c0b5476b8c0e 0x168c30f90c6980f 0x91e375849f048e)) (q (w 0x424263dd18b0a6d 0x2c5c6304fe18556 0x3fee36d8a68962f 0x1112804c77f19dd) (w 0x111432650458c36 0x41fe80483aaa0a7 0x240a843cc770eed 0x1ce458b509387ea))))) (q (q (q (q (w 0x425629983ab20fe 0x41fc39c8dcf0ee5 0x42447fe507fa12a 0x425603e90918e4e) (w 0x41fe86f907f0a65 0x42ec52590f70a65 0x426683f85730756 0x42642b98c7b1171)) (q (w 0x62c02a48b9a0fe 0x2904326864f086a 0x197445c86190dca 0x15683f85730756) (w 0x62e4f7869f13e9 0xeae274861d0935 0x300a45cc59b1496 0x4674777861b1432))) (q (q (w 0x20d44bc4a19a1be 0x41143294835933e 0x31ee3bd8c169807 0x261a822cdcf0eed) (w 0x1d24599907f973a 0x42ae6918a88a133 0x281e7008a07001d 0x1f5c6e786db0eed)) (q (w 0x89250cca190b36 0x267a843d08721be 0x1cac47188310e16 0x82c1288714a17b) (w 0x1a747d150c18512 0x27fc16382c29f47 0x1b8c1e487768587 0x1c5434e8834a1ef)))) (q (q (q (w 0x1ddc1d8826f1296 0x16740748c3121ee 0x166c01c80ed18ba 0x286402a801518f6) (w 0xf3470151078dc6 0x3fb42ab855f0eee 0x3cdc2ce86e3220e 0x2ff2883ca190b36)) (q (w 0x1a7c536867f024a 0x2fa44cc908f173a 0x2c045f8899f2262 0x1cbc47187bf15aa) (w 0x3641024bfd93fe 0x14cc39387e5031a 0x2ff414481a50a76 0x126c0168171045e))) (q (q (w 0xec41ba803b0922 0x11fc8238e8d0eee 0x292c1a68a19002a 0x441c2ce810501fe) (w 0x15463d8c310b36 0xb0a24dc59b0fae 0x2662161c3890e92 0x1ddc0d986bf1442)) (q (w 0x44aa1c4cbf120c2 0x238c56a88170586 0xe244ff8fab0e5e 0x17c3f280db133e) (w 0x1674112853b0a66 0x31ec6188a190936 0x426489542c380aa 0x238c56a8831106a))))))) (q (q (w 0xec44a5899f0e56 0x16740748c310586 0xb0e63d849b00aa 0xb0a1c4c8310e15) (w 0x252a161c59b0fae 0x167407491e5217a 0x3a347d387d70762 0x54c70190470eee)) (w 0xb0c7f685570abe 0x166c2ce8f3718f6 0x2c39432 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1008898684031033397),(10,136355080093915),(15,8670956115124821647541),(18,224855228514332),(25,222656339492894),(36,959373384130699413),(42,140204444442837),(44,15167840403),(45,1121522766086627540),(50,139104060276917),(52,93091900048575592447320089),(55,12544222866021097578525),(58,140754603065407),(59,1058466321975959733),(61,959373384130732181),(68,116558635663509),(69,1342132618984276011),(73,93696436745360302324047897),(78,1711436583582261277),(80,118211795427476),(81,873787398823288983),(88,968380583385489559),(91,878301993499820183),(98,10256777031044749778965),(100,118486831746674119514849304),(102,572023680311025726),(103,29319587400939201322360857),(106,1022421581300023446),(117,27505866598602031528951835),(118,1008921229322182856),(131,136904634491092),(132,140204444147887),(138,69293757475227655951596053707677515797),(141,2877899259225504415765),(147,3501636242490319922691048324254520553920438300),(149,12618536833298038194270),(159,89464310964519309100261384),(175,12986944728738600034329),(176,8781690634857772146863),(180,17114833131),(189,10994736877532027912235),(190,118211795820740),(191,130869835760325128897200163),(193,11476992165),(194,8560095491302897246344),(197,1135043461243666541),(200,71032730672951778725888163),(202,15237474504785585840163),(203,881445952768691939758376714258),(205,1540282755446284355),(209,14646949005897947717666),(215,136903627448473),(224,126034132639500296744484900),(226,129205636915346),(233,127558852403363),(243,520009945263184042463282894520155323465752),(246,5192611326437339501108997495529497),(254,963886880704323638),(266,6369414459848786694579663816376346),(268,14131169830847533269077),(269,633897239760679940965130379422),(271,1062978718501462174),(273,140754468430005),(274,986405429537357982),(280,1711466822836781115),(282,1062978718233223331),(283,37480500743609352773345321),(284,102761830983068566870712357),(288,97318457401512),(289,8560262138234816569415),(291,9408897943914719699106),(294,9445804950007913496744),(300,91889283015429224472543240),(301,115463336817676664395079716),(302,128108541468858),(303,1400721750908461150),(304,846821716927538632809194864695),(305,2089328378258941740597820128682023),(312,1044962122311016623),(320,1720444884026253351),(342,616563660731802033510881231000),(345,1017920730653180084),(351,103366958029716177233043481),(353,77077655085585833307734137),(358,1062966623806767305),(372,1067454278904684692),(375,1139547610023682234),(376,1022646675111050293410137563159),(377,886468435344656942433586110519),(383,4685936919366223913033),(387,6752323574330410852500),(401,100063678767129),(406,29017651170518961221894172),(425,4464364296557258154004),(439,129758010237125),(451,1144037462735388731),(452,15385422295728094879770),(458,2804179850670448672796),(459,4575134837390646280220),(468,138551150198964),(469,8560329702125570973842),(473,6368941558291520307449680810426386),(480,32644613074284487991844919),(489,139650796044470),(490,1121514519010992287),(497,1878046129221296178),(499,815249400968618132),(500,12027736557651680100423),(502,1697959326180679788),(511,210472778962622732014591377426),(512,195717969240100),(513,572013783364026447),(516,12544348966810664149065),(517,9187537021075908370600),(525,589330793994154389098380648603),(526,117111613096084),(528,1540278906216013846),(530,12618144951404268740681),(533,3800470683630535467058),(543,136903896236219),(549,9445746394416664797343),(550,574473699433001613256558190728),(553,4686036004055584063548),(555,812117682868901088191500763144),(556,1144030867007455301),(558,106663500767381),(562,11363577188362450542617),(565,8781713147908308115632),(566,11585118260682169860122),(567,1144037463138140328),(569,131407344656581),(572,92365889396775),(580,1486237360290619461),(582,382843905034723349),(597,1486240109874995269),(606,846779546229661850),(608,1121523864993988761),(610,139104932864213),(614,1148547112294113455),(616,210015244394575),(617,14094370938635603140702),(618,42208100588053018892130434807633502261),(624,71335294344902343807885467),(626,77379960363497330633670832),(628,1044962122311262411),(633,36573142359167619555549221),(634,58487999441024156863161994154395009049),(635,255041945254959779763485745177),(640,8560118013149727498376),(653,14757800630218742456355),(657,1540292101295194191),(674,63145226128560052625094479424172425246),(719,986401581649322158),(733,12986944728738130272281),(738,13135613073079688339529),(739,846789374066439048688975667225),(755,29017724957496355705962526),(757,130304208838818),(758,216059739791394),(768,1121499123834806441),(769,4612149942521025634345),(795,63477776521376308217160503456598032408),(810,1040455772025512107),(827,986405429537308824),(838,15503630499),(858,139104127639708),(859,2988723862498156331038),(861,623987976310712817447232487576),(884,8671014676765800259753),(887,9408884439712907468966),(891,131407546163360),(898,136904298537113),(902,9187406393047214530718),(909,9445795942808658739368),(913,237501088940082),(916,127254089670637592743919671),(922,106663836426386),(923,56826302738912110654931017),(943,129208187412678),(949,534854476071523319708075335721),(963,75264192600716638376313001),(967,213859441066002),(968,3984938119419493122068),(969,216058464321554),(970,26374594578),(971,218257487577106),(972,222655534088210),(973,220457182003228),(974,224855362748446),(975,544986138151632969),(976,1053968765165486118),(977,3615976216347537866788),(978,4464535452037144838166),(979,819742003801809045),(980,227055728476210),(982,616558824954601489610138919048),(983,3252489),(984,27203708975719462916685852),(985,940872817863847750216039440414),(986,217708402933788),(987,220457316237342),(988,222656205258780),(989,314469112544631964785336533062),(990,213860246470686),(991,3416427),(992,217708537167902),(993,233103042428978),(994,231453774987314),(995,12544177830024219893785),(996,3219733),(997,3252501),(999,3186967),(1000,70126220951341722899071142),(1001,3252503),(1003,13624737989),(1004,3514649),(1005,3186971),(1006,3219739),(1007,58639691468378040452792471),(1009,235302065684530),(1010,98966449619093),(1011,104575662488404121520398365),(1012,15772115107),(1013,3514711),(1014,3514715),(1015,6863008520379243937848),(1016,8301940156211544694937),(1017,11363613216609780801565),(1018,1612349146650714147),(1019,31133308234820811101757493),(1021,1153058408905482393),(1023,3449129),(1024,3481897),(1025,1121523865061089461),(1026,3186987),(1027,3219755),(1029,8486466160788306247788),(1031,351307712057147422),(1035,3416373),(1036,3449141),(1037,1540282755446251587),(1038,109414628737170),(1039,3547445),(1040,1153058408234655928),(1042,3449143),(1044,2576106206328102907657102144454681),(1045,3547447),(1046,1860056470931521615),(1047,3383611),(1048,3416379),(1049,7933059322881691279513),(1051,7969961813828573528213),(1052,855787295844220955),(1053,309507981736482249234144673822),(1054,2877975834164675854366),(1055,1121513418693976233),(1056,8560329699925742239912),(1057,3383643),(1058,3416411),(1059,3252549),(1061,3187015),(1062,1058466323251175625),(1063,3252551),(1064,117111142981787),(1065,16711950537),(1067,3449161),(1068,1914069978505052168),(1069,959374485790040226),(1070,3187019),(1071,3219787),(1072,118210788794515),(1073,208915598319661),(1074,3318091),(1076,136903627808837),(1077,1860040527677186101),(1078,1071985916682657955),(1079,229254751731762),(1081,1531273906789957709),(1082,3449173),(1083,1153058408905498777),(1084,215427259202817860231529644057),(1086,1544788004811014176),(1088,3449175),(1090,3219821),(1092,1603340847884378153),(1093,8560329705973794463902),(1095,13020618931),(1096,127008828514491),(1097,7932973754488771240105),(1098,1121523314298650777),(1099,17181941941),(1103,3514721),(1104,1121523315104096440),(1106,544994935116832809),(1107,3449189),(1108,544986138151632964),(1109,136904298897604),(1111,544996034964029478),(1113,572023680512303195),(1114,51512250320768887432064321741725777961),(1115,9187518984687434784937),(1116,1044962121841500347),(1117,1711496516295360637),(1118,83566709366837),(1119,855785096552456355),(1120,71032472549158379721228440),(1121,628941247699032925618868256828),(1122,1720514708115996766),(1123,963872586918969395),(1124,3187055),(1125,6789217068525479542932),(1128,767599599042507517036168462398),(1129,242661032745497172557686931464),(1130,3121495),(1131,959367887847751827),(1132,11363757331797856657449),(1133,93694961127440391994794022),(1134,4612172439626495467540),(1135,8781713157805590323373),(1138,563016481123303480),(1139,968378385838825619),(1143,124257834541218),(1144,11946778787),(1146,563016481123041336),(1147,8043600154838470156311),(1149,1153058409375260853),(1151,14056842373115293614154),(1152,968382784556253339),(1153,1071984270166769859),(1156,1121514518205628585),(1168,846820508001854151458145681490),(1170,117110270533718),(1181,3984938119419493163058),(1182,118210990366873),(1184,1878217104151691282),(1187,841863306497923736609925775414),(1197,15772082339),(1217,140754603040951),(1218,628937620404921124780940181586),(1220,139103993036956),(1253,127242910916704578211946521),(1259,767561210961707746907247755289),(1272,109958075703367),(1275,1716011112648785982),(1277,112161730027669),(1278,98964167139383),(1279,100067638714425),(1280,959377234703327385),(1281,8560329690579088072873),(1282,972895730301067417),(1283,574474001590633507423142617234),(1284,65288746528717261354745992),(1285,1071986469458452675),(1286,4464553468634677575730),(1287,13208440770560141221967),(1288,1878139598783906004),(1289,215509513912350),(1290,2877989338365145890834),(1291,31132717844420014532444178),(1293,127008694264009),(1294,1720444884026351671),(1295,15772377295),(1297,2809977),(1298,195724143591522),(1299,3383607),(1300,1697995613689086164),(1301,208915598368813),(1302,12987079838376689066064),(1303,777464126407284140666438107162),(1304,12214247475),(1305,25692477869176789232009237),(1306,1135035763991937145),(1307,216059135492124),(1308,2878034374362090684444),(1309,8781708649255677542556),(1310,140754468823227),(1311,28413151353713248679927833),(1312,15772475570),(1313,93695551328666912121307177),(1314,93694961032856553415655449),(1315,3481957),(1316,140204713124055),(1317,14698373267),(1318,841856053016797543022994301010),(1319,3481959),(1320,27808430166964307958767641),(1321,1612398625144234071),(1322,16980385980),(1323,3088741),(1324,17114833134),(1325,17114833103),(1326,1148531167496462494),(1327,140201558532283),(1328,9445872488058130366619),(1329,1711436584052023349),(1330,14698537155),(1331,1630363545428901930),(1332,17114800366),(1333,3984978651816139497492),(1334,1630371791967707210),(1335,129208120066218),(1336,1071985917487964323),(1337,136903627808918),(1338,136903627808916),(1339,118761551470739),(1340,881516070650818640474148347932),(1341,1603335349118509092),(1342,3383655),(1343,11363757331797856657444),(1344,1121523315238314134),(1345,136904768757976),(1346,136904701649112),(1347,1121496924677259414),(1348,4464382312605236477972),(1349,179775386009630),(1350,38387453335714659312222246),(1351,3137879),(1352,108211478892380371997573199),(1353,27649843256),(1354,16980582581),(1355,11585118262331840045098),(1356,195719982514212),(1357,13208364209366475857993),(1358,1711436584387829820),(1359,140204444180655),(1360,9445804952206936760491),(1361,544996034964373574),(1362,3383679),(1363,3137913),(1364,32644797429120939409686569),(1365,1121523865061073065),(1366,3416405),(1367,15772180658),(1368,8781695141208057520291),(1369,76169189234391357053116441),(1370,227806659927695040259314450457),(1371,2924885),(1372,3136315827835799674905),(1373,29622077164319029198209049),(1374,1040432131384615062),(1375,25703686200),(1376,140203773247646),(1377,27918278712),(1378,4464526444837890195512),(1379,544968543952085028),(1380,123709488275606),(1381,1720444883154198590),(1382,33249260510082084213694514),(1383,2548021),(1384,1121523864994226360),(1385,229256563753020),(1386,3416445),(1387,3121529),(1388,563016480049299512),(1389,127008023011478),(1390,140754603008190),(1391,126951526295940548000292908),(1392,118761551667395),(1393,129207314800794),(1394,1121500773102297238),(1395,139104932864219),(1396,139104932405401),(1397,15168102547),(1398,855787295844245658),(1399,25390246315180194898550802),(1400,210015244378174),(1401,120409946628250),(1402,25569468472),(1403,3449209),(1404,118761551667401),(1405,13208440772759499882534),(1406,140754200223945),(1407,16980484252),(1408,3416421),(1409,140754468823221),(1410,572023680512278584),(1411,1153058408100192409),(1412,14698373279),(1413,1153058408301519029),(1414,140754200355032),(1415,12987070831177568575520),(1416,113262516822174),(1417,69827109437502),(1418,1058472921193439433),(1419,140754603008187),(1420,1720444883154165822),(1421,8781695141208057634985),(1422,196819494158374),(1423,196819964190790),(1424,3121493),(1425,1711436584387567645),(1426,3615976216347537866802),(1427,10921224623562902765576),(1428,16980582619),(1429,1720444883556876367),(1430,11363446581224343371796),(1431,1035941177416278213),(1432,569516497928940579173858312344),(1433,11585118262331840045082),(1434,13208364209366475923529),(1435,4827783002772374940580312335630494),(1436,5152286700545572113019084727320702),(1437,3383639),(1438,1724930340168548422),(1439,38387195238940658578825278),(1440,17114800363),(1441,3137917),(1442,4686036005156035461182),(1443,14093884482798926389303),(1444,6287821831861036892734946334359582),(1445,1044962122311327951),(1446,131400163336254),(1447,3481929),(1448,3448953),(1449,69827109306430),(1450,3407993),(1451,3121273),(1452,544982289659494420),(1453,70124486727690471777525896),(1454,846779545692692634),(1455,1270064574820999191),(1456,13135613054937746448420),(1457,71939646596776409353871518),(1458,118211527385238),(1459,9445777927860393476271),(1460,70126220951332925597876386),(1461,15772065955),(1462,70126220762173494508462216),(1463,4095654622004349616158),(1464,3984938123268387938377),(1465,3984960641266122113097),(1466,68727597793372),(1467,196271215050844),(1468,881451695461622613919794446364),(1469,93090424304546096995401753),(1470,136904701575352),(1471,4464548965035050205204),(1472,208915598762076),(1473,12618036868861838114889),(1474,66527702040644),(1475,1603340847549161545),(1476,12544200348022960726041),(1477,314464578630037007611051024409),(1478,213310356422684),(1479,8781690634857973596329),(1480,136904701567177),(1481,7343049350197241128486661276581930),(1482,11437526295343385714710),(1483,12617964804669589348377),(1484,29622150960302523693850649),(1485,16980582636),(1486,208915598762044),(1487,139104932913336),(1488,1058466319895347356),(1489,13208332681418425950249),(1490,3800443657084633423922),(1491,16980476129),(1492,213860850753570),(1493,1477228511432826888),(1494,136904768757944),(1495,1612358492768493606),(1496,1121499673590669476),(1497,1035896640953155644),(1498,563009334230417468),(1499,1720444884026662999),(1500,1612358492768493638),(1501,1053968769662468258),(1502,3984938119419493163028),(1503,4464382312605236363284),(1504,140754603188405),(1505,107603031922717144818294820),(1506,195720250826797),(1507,1044962120432017571),(1508,1071983718196240547),(1509,4464553466435654320178),(1510,66527702040612),(1511,752167665607172152),(1512,1531274456680013844),(1513,1153058409375244457),(1514,117111478722713),(1515,9187320822454331687062),(1516,210019539738718),(1517,127006613659811),(1518,1612420071593664610),(1519,1531274456680013892),(1520,1062977069368344687),(1521,1531277205727518793),(1522,9187527989137574887576),(1523,12617996332616565317657),(1524,195719647174733),(1525,544983389372465174),(1526,1053954476615459010),(1527,3800452668132514504777),(1528,15705358435),(1529,5152356031837749672028860289810558),(1530,1612349146650828835),(1531,1071986469458731210),(1532,206716306645045),(1533,3449191),(1535,3137847),(1536,4058747620859293614118),(1537,589329584920796856174912274598),(1538,4300316540331093965830037252227108),(1539,1008925078082298014),(1540,1153058408234393753),(1541,72241988714110318246510746),(1542,1603340847884443689),(1543,128658296758419),(1544,15237506057474258165830),(1545,9445854489604955480217),(1546,959370086870974611),(1547,17181941979),(1548,4686036005155968368732),(1549,4686036005156035477596),(1550,4686036005155095937084),(1551,1540314091997552710),(1552,1540340484101881943),(1553,120408604082325),(1554,13135054675108634132578),(1555,124835942883499305475727394),(1556,15168102581),(1557,15385147558010427162674),(1558,2877899259225504448536),(1559,108211478923908318638039113),(1560,74961665921339462379929781),(1561,12618036865013211799574),(1562,1612349146651091017),(1563,4685914399168258334775),(1564,17181958375),(1565,17114833127),(1566,10182981076687983411221),(1567,1531274456545697812),(1568,140754603040999),(1569,8080583733676107612316),(1570,1891580569482674205),(1571,127008023158985),(1572,12544686773617027620917),(1573,188574767890526),(1574,15168135351),(1575,1612380482732572742),(1576,63478344985927296229721284363619360796),(1577,117111478075478),(1578,11363464597822077575204),(1579,23576045938027306682605586),(1580,3615985224646304251954),(1581,139104127262869),(1582,128656686538949),(1583,118210789105823),(1584,140754602803387),(1585,102266795630643),(1586,140201558532279),(1587,851282596235452572),(1588,623985859731288791164556370072),(1589,1531274456948449353),(1590,1153058408301518872),(1591,1531333830643507285),(1592,13422469189),(1593,140754602647727),(1594,71939646596765414036332702),(1595,14698406047),(1596,140754602909902),(1597,17114833115),(1598,140754199945385),(1599,1851443),(1600,633897239760679942614800728240),(1601,123709085302942),(1602,140204444549336),(1603,118761685704857),(1604,112712626946228),(1605,71335183610393607315931312),(1606,1720444882482815007),(1607,4464575988282216226838),(1608,123709488029849),(1609,1720475121737383995),(1610,11585127268431583174682),(1611,8523251547150365376681),(1612,8264970106871064305822),(1613,196819964190758),(1614,873798943896707223),(1615,981901272838471763),(1616,8670987641972017627331),(1617,118761685852355),(1618,1720444883825385566),(1619,14093884488297558581339),(1620,140203505017022),(1621,138552223965364),(1622,7896161310237211942935),(1623,1711436585126076507),(1624,1071985919098577069),(1625,8560262138230790037575),(1626,60755311598650549368701076),(1627,12080996517),(1628,1153058407294771353),(1629,11363865418738669363250),(1630,71335294344894647226482863),(1631,28412966809694825110355993),(1632,1153052362061488304),(1633,1008926177526521949),(1634,534984030597854537199767975508529161715771),(1635,1540300897656692806),(1636,9187464955237546492056),(1637,11437553315291949621270),(1638,1720444883153936415),(1639,1720444883153903647),(1640,11437481256048577101871),(1641,117111478845593),(1642,1711436584051974173),(1643,1711436584387518493),(1644,71637488735172821102379162),(1645,15385147538217070002205),(1646,140754602614959),(1647,15906726044),(1648,123707340300374),(1649,8560302670631597842585),(1650,6161757490262521077810),(1651,8781690634858913194150),(1652,1044962122311360719),(1653,8523251548799699968169),(1654,1053941830285353125),(1655,140754200355000),(1656,1720444882952609847),(1657,195720318378052),(1658,195721459228740),(1659,1603407919570575428),(1660,195728774242340),(1661,1144042956669296749),(1662,1720475121737252923),(1663,1121514518205620386),(1664,1720477324451766366),(1665,8634085152667758051421),(1666,1071983720075436230),(1667,71939757146614470708412578),(1668,1071985919098699932),(1669,1071985916481134748),(1670,9371954915616207380573),(1671,89464975092337560468619289),(1672,1053942376752324662),(1673,819747501359702073),(1674,12617996332615760011289),(1675,9150593986731625611357),(1676,8781713157803979694253),(1677,11437260581316170539046),(1678,1144037465285902431),(1679,16980475965),(1680,579425458335611392960905551940),(1681,98967321780281),(1682,15386354526009097076770),(1683,1540282755714834454),(1684,1878129702909657138),(1685,1603350193733214249),(1686,57491017589530227767376192838092308498),(1687,8670771448846790983843),(1688,2988723862498156314652),(1689,1603340845535633449),(1690,16980385973),(1691,11363739317399145783337),(1692,9298212978621948969053),(1693,1540282755446382662),(1694,1022421581367271574),(1695,38386272807148185243189276),(1696,8265123247402617921620),(1697,8043744285420178628660),(1698,2810185),(1699,66527366365234),(1700,126458065084500),(1701,1531274456545771597),(1702,1531277205324841037),(1703,213860716535842),(1704,11363577187812761837597),(1705,12544222869319833788441),(1706,1121499673456353443),(1707,3763473600595984924690),(1708,4685914397519326462002),(1709,2804103275731411501080),(1710,1153061706165346478),(1711,153387106943006),(1712,445897599628140562),(1713,1153058409375260825),(1714,1270046982970499095),(1715,1878054926186668085),(1716,27506124907062259125338139),(1717,986407079945601176),(1718,7932955736791659724953),(1719,12987070831177568460873),(1720,12986944728738533318729),(1721,31132717844412317951049746),(1722,1878054926790713394),(1723,1878059874593038386),(1724,118211795673241),(1725,1032507282617020698194937790500),(1726,1032507282617020698194937790505),(1727,1720444882952609823),(1728,1153058409375523029),(1729,206720266993785),(1730,17181941995),(1731,218259165700130),(1732,67707815720608279433494664),(1733,4575283480918569091100),(1734,1878059875398467634),(1735,6198790602642570936341),(1736,14227824723),(1737,1878117599423455282),(1738,136343267483689),(1739,136902687924377),(1740,6198790603742216781847),(1741,1540282755446382614),(1742,11584834534455804092442),(1743,1044962122311000235),(1744,1121523864993865881),(1745,128657222557782),(1746,1603340846676647972),(1747,1794075),(1748,14094897809208430526543),(1749,8560118008751278309512),(1750,421968579764885573702909716409178833223698),(1751,213310087823369),(1752,70729171052474814881349786),(1753,107597534220988089853354004),(1754,164712784203381060304669810682378391371804),(1755,119855291031639),(1756,119861129764959),(1757,1040449724778659998),(1758,196825936937063),(1759,1040449723100807318),(1760,1153058408234410137),(1761,1144031967324389459),(1762,125736255201669285199405106),(1763,102266125508775),(1764,8634085102639039438944),(1765,12618144956902162472982),(1766,15532644931812305838116),(1767,986405429537398970),(1768,1342130966160039973),(1769,128654940856372),(1770,1531274456545533971),(1771,1540282755445858323),(1772,196271215050812),(1773,1765480878152605755),(1774,810733705035440277),(1775,117111478526105),(1776,12765570287955625025562),(1777,70729318639943150436868250),(1778,1058473471284887718),(1779,12986944727638753140767),(1780,90069069184355891866329122),(1781,1720444883556851791),(1782,155585995964444),(1783,111613786210450),(1784,9187518980837935972488),(1785,11437233557518980341782),(1786,846835010684043062270151082008),(1787,1765463285496799278),(1788,17114685665),(1789,119855156830301),(1790,1540282755445907475),(1791,127008828309650),(1792,15504007314),(1793,100065961246871),(1794,52178243255081260601996605983754985491),(1795,1121500773102297254),(1796,1603350193397997645),(1797,229253677752355),(1798,231452701007907),(1799,855786745484386458),(1800,170980635459634),(1801,103366958043226976517808153),(1802,1896069325300359218),(1803,14093884488297558581335),(1804,139101912670389),(1805,31133049908326391303356434),(1806,138554371817629),(1807,7859159753297432559769),(1808,9187437918794227794073),(1809,8052884166607562796324749555679273),(1810,123709488275604),(1811,4612172461069388365874),(1812,3136257265096450080786),(1813,1711496516294647893),(1814,1612347497383387183),(1815,1139541563380875466),(1816,1035948325047058552),(1817,230905831325756),(1818,1153058408301404313),(1819,1153058408234295449),(1820,26106159122),(1821,4464553468634811793458),(1822,1062978719843836079),(1823,115463853326510728799469615),(1824,68727597793340),(1825,118210990121110),(1826,14021056788617881100317),(1827,140204713033953),(1828,66527030820914),(1829,103366957998188231062380569),(1830,1458275),(1831,12617996332616565317663),(1832,544994384287301682),(1833,255045269985431156882185461785),(1834,68727597662268),(1835,31133308234820810900430901),(1836,3800452665383399792690),(1837,229256563843149),(1838,14021128846211247677481),(1839,115463853326510728799469599),(1840,104576178997238185388007450),(1841,1751970081485447198),(1842,3136320334183736295454),(1843,103366736655276494440292377),(1844,1044962120968724638),(1845,1121523315305283753),(1846,136351656124469),(1847,17114710241),(1848,140754602647735),(1849,1144045709810909342),(1850,13208364209366475989071),(1851,8670825501388973662362),(1852,14020088499304699224117),(1853,8781695141206178521257),(1854,1531292598890307604),(1855,139104932913368),(1856,1711436583985127484),(1857,5152311451789907329214400867582106),(1858,873797844385079445),(1859,1878054926387961875),(1860,968380583385440407),(1861,69520023853916902279889046),(1862,140203705983159),(1863,17114669246),(1864,210015244001311),(1865,4649079464412796272670),(1866,1013428126947401881),(1867,1062978719844098255),(1868,12544348973408069525572),(1869,1540284404982276118),(1870,17114833086),(1871,1720444882751512638),(1872,213307940339721),(1873,1540300897656692758),(1874,1720444883825385534),(1875,16980582587),(1876,1720444883556819023),(1877,1720444882751307807),(1878,1711436583984922653),(1879,1540284404982276166),(1880,12618036870511374032969),(1881,1071983720075288745),(1882,117658147291287),(1883,1062978720179380399),(1884,4746613749671752969906445811007544),(1885,140754200305865),(1886,1387139475112747028),(1887,2804202359321729925138),(1888,574474002033287802400930152614),(1889,3992318001811002084079546990054010034137038866),(1890,1540278906820091926),(1891,75262569062031781549850772),(1892,1148547113099509926),(1893,851282594758877330),(1894,1720444884026613847),(1895,130305551278274),(1896,8781708652003919814830),(1897,58488567355925535639224927048329166878),(1898,1153058408100339881),(1899,127008761045161),(1900,140752589594825),(1901,17181941947),(1902,572023679639838805),(1903,7859159754946901352601),(1904,136903627808964),(1905,14698143891),(1906,1878060973500547109),(1907,136901614280841),(1908,1121523315305259177),(1909,13020651699),(1910,63477574189989474574855168833714978882),(1911,140203236221103),(1912,8744675526429528965284),(1913,112162871140533),(1914,9371999958213174616116),(1915,855786745484361755),(1916,140754199961769),(1917,12148170806),(1918,23576045938032805247467550),(1919,8781713157805590503619),(1920,118761551470745),(1921,15168135349),(1922,963886880972759098),(1923,130307363242181),(1924,124808261599429),(1925,123709488275654),(1926,15237474527328594444361),(1927,1616862092597141591),(1928,1711436585126027349),(1929,1711436585126027341),(1930,208915598680141),(1931,14646948997100780822546),(1932,195721459228708),(1933,1121523314298626201),(1934,66527030706212),(1935,124825391219772410388881430),(1936,1035952722691031239),(1937,12986944728738600050713),(1938,15772377283),(1939,1720444883556614191),(1940,12618144951404268347417),(1941,92367097372727),(1942,7969853728537095381128),(1943,1711436583582212125),(1944,12617996332616565383199),(1945,115465033918152339079446559),(1946,12618144960200965808201),(1947,126457461932231),(1948,94569275646117),(1949,57430765657770610801311909),(1950,828761849184362533),(1951,15385413319322950934635),(1952,1013428677374091417),(1953,1121523315103957145),(1954,4686036005154961473596),(1955,878300893853974677),(1956,229255422951492),(1957,55617340021346421800476822),(1958,11437801014920722399254),(1959,1720571878760570927),(1960,188572821504050),(1961,11437233557519181594646),(1962,140203705950383),(1963,7859159751647963676825),(1964,103912238424172),(1965,8781713157805590405283),(1966,756674562896650293),(1967,113812272791734),(1968,139104060137653),(1969,136903627808915),(1970,1711436585125765173),(1971,7859128224800700661913),(1972,1720444883556900943),(1973,8671010170415783207082),(1974,4612231013362437890104),(1975,810737553594581141),(1976,968374537346662553),(1977,38386973864500974376697878),(1978,1148520721666203814),(1979,8560329705973257380003),(1980,1878051627987542084),(1981,12987079853770187432016),(1982,11437553315291949621286),(1983,15385066499264246931511),(1984,11437247068867953737750),(1985,12618009843415447625798),(1986,1148549312122708151),(1987,8560262141533687939208),(1988,12544200348022960726045),(1989,118761685704863),(1990,524942193923226597285644402834),(1991,140204444598497),(1992,1711436585058967637),(1993,70125667485961969869537416),(1994,1049463522445557957),(1995,140754603040975),(1996,1135011022027194517),(1997,569517102982141686099624083506),(1998,118761685508249),(1999,1071985917353828522),(2000,195720318345284),(2001,195728976429124),(2002,140754602746007),(2003,102265051635863),(2004,37782916801083178608140338),(2005,102266796671027),(2006,37782916801080429493313591),(2007,140204444295321),(2008,233653133688870),(2009,8670956120623252308167),(2010,8376949635118416150647697652203550),(2011,115465033918148490453106719),(2012,1076488967493869762),(2013,1878121449526247531),(2014,93095110340545198871167012),(2015,8781695141208057634991),(2016,846827760376045096232773410898),(2017,136904298913990),(2018,70126220762172394527023240),(2019,9371954898027645567028),(2020,11437553315291882373142),(2021,123159329726664),(2022,115759333264102050484641877),(2023,77380034150473625606095024),(2024,8560329694977872609426),(2025,17181958351),(2026,8634112153374935605300),(2027,118211795869897),(2028,75263639117307093741633704),(2029,140203236245679),(2030,963877533245440151),(2031,64685132308770366667554967),(2032,15503646883),(2033,9187550532427431878822),(2034,119860459299015),(2035,1711491012092592213),(2036,8707921659766834151599),(2037,15348154993968733937705),(2039,210563859537958),(2040,1013427027838517396),(2041,4686017980310755983416),(2042,136904298913993),(2043,17114800315),(2044,130306423758996),(2045,17114800359),(2046,127008828047506),(2047,115461787854213491823665214),(2048,8523301092793580413097),(2049,127007486189734),(2050,107605761603952953134563373),(2051,120409745219756),(2052,140204444541112),(2053,31132976175410885589000222),(2054,4021732515179359797276),(2055,117111478493331),(2056,16040943774),(2057,115457101723629448165965854),(2058,16980385979),(2059,614082641722238621718240624804),(2060,17114833083),(2061,76473265913203121821540508),(2062,139101912670395),(2063,210564866203708),(2064,136903694819512),(2065,140204444393673),(2066,100065759666233),(2067,1121513418693992617),(2068,140204712927422),(2069,136903627808966),(2070,136901614297225),(2071,129207314636972),(2072,136902688047257),(2073,1053968770869780564),(2074,8523224525002509721750),(2075,140203772985502),(2076,31133455840301347754287154),(2077,8781713156155114905769),(2078,123709353566356),(2079,963885232645791938),(2080,1878069771338784859),(2081,11437819095294694326294),(2082,9408911454714004537530),(2084,8523364136590219919510),(2085,1040435979809628329),(2086,22971509232241996432949276),(2087,16040911006),(2088,14094370921041806483550),(2089,589329584920792352575284904130),(2090,8781690634858913095846),(2091,933472079474190276203007852580),(2092,927846539149631662),(2093,113262516986039),(2094,1040449724778561682),(2095,7010591510957521100953),(2096,9408668240539762811033),(2097,117111142949015),(2098,7010587006258986164374),(2099,1148531167496429742),(2100,986401580642582683),(2101,17114833077),(2102,118211795656857),(2103,1022418282630906004),(2104,616563659809334222686961025174),(2105,12544767872495180750916),(2106,64382531563124441716531250),(2107,1053962723153977498),(2108,1765453939111059511),(2109,9298194960917522522197),(2110,486447589131583538),(2111,14020579440595034406970),(2112,842270998262964375),(2113,1787965339641208866),(2114,855786745887121574),(2115,9408911454714004570298),(2116,1148557009912422581),(2117,1711491017931202668),(2118,140754602909903),(2120,15503605906),(2121,1071984270166810819),(2122,1040448624059105429),(2123,8486511197879192567903),(2125,623991299749885082857206480954),(2126,8634112146777865699383),(2127,1612349146919657510),(2128,140202833805520),(2129,139651869827258),(2130,124830224987388032318431294),(2131,1603410125640409156),(2132,15168192699),(2133,54407860533635623088963604),(2134,120410080796831),(2135,12214296627),(2136,1062978719843868847),(2137,206720401080441),(2138,140204444131497),(2139,6936804533563976687785),(2140,138552223965370),(2141,15503679651),(2143,70730646769483812617314389),(2144,71939646493170526301003912),(2145,102265185853589),(2146,136351657132089),(2147,986394983572717723),(2148,228706942173246),(2149,1720503715952058430),(2150,6936791021115222990996),(2151,9187406390848056967318),(2152,963883583378350277),(2153,128658296529007),(2154,968380584794800279),(2155,959373385405841557),(2156,68010010412641923806544030),(2157,13873095594086592053374),(2158,828762948898160788),(2159,14698479813),(2160,128651384184935),(2161,111613651992722),(2162,846815672224806747541147992122),(2163,1121523864993964185),(2164,1121514518004285595),(2165,120409745219746),(2166,77682302498843437603012744),(2167,139104932520105),(2168,129207314432146),(2169,129207314636962),(2170,120409543893154),(2171,17114292399),(2172,918837140468826260),(2173,3984938117769286082615),(2174,1053962722549948575),(2175,1711496509650640981),(2176,1071985367463542883),(2177,66527702114372),(2178,7158138430403755819156),(2180,129208120000693),(2181,7158196988744320671892),(2182,824258248618221716),(2183,100066833408057),(2184,7896044216645155479575),(2185,106664776065170),(2186,824258248953856148),(2187,115461787773155301506318398),(2188,13020602547),(2189,113262516879511),(2190,767598994579597709721581092926),(2191,76775423608152081772757166),(2192,8781587038872203018398),(2193,8707921672961711890605),(2196,1121524414011711682),(2197,208922913775708),(2198,208924122628188),(2199,229265087742044),(2201,9297996782744386895935),(2202,57430839444746905236766875),(2203,1148546562538381502),(2204,972894630520987810),(2205,986394981894971547),(2206,114857251076368393546211388),(2207,4827797864399965168033296104538263),(2208,1148549312391266462),(2209,1062978719843958959),(2210,7859231816388424515733),(2211,1720498217320177774),(2214,4686017990756787740728),(2216,1878054926186668087),(2219,846820508001989285834708910162),(2220,8264825944947636494359),(2221,846820507485345285507434299446),(2222,846820506968440130827731935290),(2223,846777347407683748),(2224,8265105217605241397306),(2225,118761551274137),(2226,8080637785665917083794),(2228,106663500800151),(2229,846776247694688277),(2230,123709353795737),(2231,7010587004609114611861),(2233,14363033683),(2234,927842140230459543),(2235,102266662002749),(2236,1711470125062791260),(2238,140204444491966),(2241,1058463023441027221),(2242,6789217068525479567508),(2243,1121496924677275796),(2244,113811936993429),(2245,1053962722549907605),(2246,1891614110291845214),(2247,569511057762752311693304676501),(2248,14094366441085773463679),(2249,8523251547150365376687),(2250,209464213725252),(2251,7748766872050261587590893558546460),(2252,127006143848611),(2254,127008291438779),(2255,15704498285),(2256,1053911040402096184),(2257,1720503715952058462),(2259,1053968765165707358),(2261,71938096854073946102120617),(2262,7527127368819182813354),(2263,954862088324022309),(2264,138554169589859),(2265,1720503709039648862),(2267,136903493329049),(2269,7822239234750920949799),(2272,139650191056955),(2273,1917027),(2277,986399931912011934),(2278,1711436584051974189),(2283,1612358492499599401),(2284,1062978719373877406),(2285,8265096218102433816648),(2286,93695551328666912121233430),(2288,71637525696215513090637978),(2290,117111143178397),(2291,1720477324451766382),(2292,117111143178387),(2293,8634112156673470488634),(2295,1603350194001715241),(2298,140752589611209),(2299,10805797016),(2300,116556621946973),(2301,940872212810556547104778911772),(2305,16980467937),(2306,1884259),(2308,227064586846258),(2309,14316384837781590286364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82a24dc4ef17c1 0x2672385c2890356 0xb0e161883580aa 0x42842ff857123ed) (w 0x1dca50cc7830b3a 0x1dbc37191cb02aa 0x286428184ff094a 0xb0c2cd859d0f06)) (q (w 0x1296198830e8587 0x10aa50cc1b31639 0x30d44e2442b8c22 0x127c53882469443) (w 0x297c3bb42478dd6 0x91e16186d5048e 0x91c16186d5210d 0x3e466f841a848f))) (q (q (w 0x3c942cd859d0932 0x106e33082028587 0x272229ac5750a69 0x10d41fd4a718cfe) (w 0x12dc25885ee97c3 0x3fb6889872697fb 0x19da823c3511489 0x421e1238cd399a6)) (q (w 0x423e89b90fd07a1 0x25e27f6ce011fd9 0x256c00748dd91ba 0xb1c02f8536a133) (w 0x42f600b844ca143 0x140287ec2872355 0xc52883c335002e 0x7461e681d10556)))) (q (q (q (w 0x264c48a8355208d 0x18245ce867f12c6 0x266c4cf89790d3e 0x238456a87bf144e) (w 0x2674859902511c6 0xfb61f6872ca08f 0x81200ac6590029 0x1bba889c1cd002e)) (q (w 0x34844ce5125839e 0x15d423d80172136 0x289c853911c9a43 0x42cc47188e11602) (w 0x348489b83b1133a 0x139c1d584fd1fae 0x542cd8a4b18ba 0x421c1fe805518f6))) (q (q (w 0xeae746834d048e 0x11cc37186e10b3d 0x44da1d5d0870756 0x166c62e83ab1ebe) (w 0xe244a5459fa10e 0x34868928d8311c6 0x2c041c48cf712b1 0x2674690872b11c6)) (q (w 0x167c89b83b1133e 0x166c2ce8c5d01d2 0x91c1fe8055002a 0xe2684383ab18f6) (w 0x16740828a5d0eed 0x3c640d188088757 0x3eec33f86c50426 0x1efc4cf899b1332))))) (q (q (q (q (w 0x267439788e31602 0x78c18b81a38d3a 0x8bc85b828904aa 0x5c40d4821d0032) (w 0x3c23b802d1de6 0x299424888b909ce 0x31ec72683ab09fa 0x11fc15a8055002a)) (q (w 0x47948f48bd50b36 0xe24151834d048e 0x6343114255a08a 0xa84614831507f2) (w 0x41a46e7847f208e 0x95436d86e30dc2 0x15463d817d1d6a 0x91c5ea859d0b36))) (q (q (w 0x68c38a42558712 0x405c18b81e30512 0x5c40d4822f05c2 0x3a3477988b91c9a) (w 0xd3415190eb200e 0x105c23f82b5002a 0x317427e8c7b08e6 0xe24123859b04aa)) (q (w 0xc0c46541a380aa 0x2af437791370542 0xe4239908f1792 0x31747eb8eb509ce) (w 0x16741238bd50b36 0x61c17343aba316 0x438c76582a11852 0xeac89b8c0f07a2)))) (q (q (q (w 0xdc01c81a32316 0x166c2ce825518ba 0xe2402a8247002a 0x377c5d0800e830f) (w 0xa1423541a3a01e 0x89212accdf005a 0x8960c384cd006a 0xe465486191115)) (q (w 0x3e8c8ec4285806a 0x238c07e8b01001e 0x68c29b90b304aa 0xff401a90c3109a) (w 0x3d5400a8285099a 0x16740c38f250daa 0x20d4123822500aa 0x1b54161803a802b))) (q (q (w 0x560c38a1f002a 0x39ea02ac7831db1 0x182443540fd8cc2 0x68e00a8990830f) (w 0x252a112cad71175 0x183c123c97910d6 0xb0e2dc917884ab 0xe2609d80c31859)) (q (w 0x267c14b85b91855 0x14244cb897912c6 0x264439588e31326 0x12465118d3a8757) (w 0x17bc2f884cf0711 0x31145e88d3b1b36 0x2bdc5568b3b113e 0x16e447188e111d6)))))) (q (q (q (q (q (w 0x3b24880886e8713 0x2644a08a12899f 0x151c5f585d50ba2 0x238459d84cf083e) (w 0x258c14b872b11c6 0x14244cb8979133a 0x1bc41e682790346 0x133e12b8fdb1dde)) (q (w 0x393a2cfc6e314b1 0xa5c61545d18baa 0x3d541d545d592c6 0x14fc00a859f0dc6) (w 0x3dfc4b143aba1ee 0x386c7c1467f9336 0x220439485d10f82 0x3ea447c829b0532))) (q (q (w 0x14242dc818b1f22 0x25cc4fa89ef0c1e 0x26f426686e31eaa 0xeac4f089e91c62) (w 0x95c00a859f099e 0x542cf8a348317 0x1cac00a8a2884af 0xa1438190b08537)) (q (w 0x42bc7a642858c32 0x2d9404680a7204a 0x3fa438a90f101da 0x267c7f3869d23b2) (w 0x9bc01a803912f2 0x68c3b7828504ba 0x62c4c987770762 0x167c12b86ed1eaa)))) (q (q (q (w 0x289c4718ad521ee 0x3b64ce872b11c2 0x3b408386f114d1 0xa3c5e540ed802a) (w 0x68e2068b588317 0x1ef43c780991d89 0xa8405484a484af 0xeae52d9066850b)) (q (w 0x37ca252c61d1195 0x2e343cb82570132 0xc740c542578f6a 0x88434b418b8c12) (w 0x6260c481d8899b 0x351a267ce851969 0x14244b18979052e 0x167e4c989991322))) (q (q (w 0xd8a362c6d50eed 0xa6a376c0f302ea 0x3b401d8c771d3a 0x1bbe0558e428537) (w 0xec14d8c770d89 0x28d452d80ed81da 0x26740768a1f002a 0x29143048e1081db)) (q (w 0x3b214dc9931336 0xfd422246c58efe 0x41c3628c388de3 0x563c180ed002a) (w 0x3b6498832b1229 0x54846801518f1 0x1acc46f8712802b 0x245414b829a8657))))) (q (q (q (q (w 0x544d0429b92c6 0x4f409d82f68d67 0x1b162888e668277 0x1c0e6808b4322f1) (w 0x370c4e084590f21 0x1ed46c3832c9013 0x2fa415c839310de 0x2b543048b81173a)) (q (w 0x2c0478c8199178a 0xa5403082c88573 0x71c10348358652 0x3c05f884d834e) (w 0x2fc21b8f92817f 0x340d38b5b0076 0x142c28489c2817f 0xb5e16b8726886f))) (q (q (w 0x32621fdc72507f5 0x7fc18680e71e5a 0x15dc7b3874303ea 0x39e15083390106) (w 0x26fa0fac4690039 0x330c4ec89e30b4a 0x57e2d5815e83ff 0x108e21184271429)) (q (w 0x14da213ce1513b5 0x2cbc81544698f4e 0x29cc2ae8469006e 0x21a234c55d0a66) (w 0xfbc20c80291ec6 0x21e7708a750aa2 0x252c163838b12f1 0x2bcc4ca47a79f56)))) (q (q (q (w 0x22e6769874e9117 0x1e9a043c55d010d 0x29d402f9043159e 0x40323d3ca73011a) (w 0x1d2c3a784af022e 0x14442c98591095f 0x23e44468cf10b52 0x4c40a6816a9283)) (q (w 0x383c7cc837c8263 0x25ce86b82e2829b 0x2aaa4dec33d1aaa 0x1e2c4cb49e18cca) (w 0x1fc06e49e98e7a 0x1cf203fc0a902c6 0xa2a4f7c78b0ac6 0x9c45b34a1f8072))) (q (q (w 0x28d68e08d1a9453 0x29664cf85af1321 0x93252ec437193d 0x140c38d4a658dba) (w 0xb9c87c8399159f 0x275453589a68733 0x29ae4e18a5d136a 0x14ac579c40d135d)) (q (w 0x23dc4e14b2f9cfa 0x276434f89d491ef 0x2d6e67d89f893ab 0xbee68d911105f5) (w 0x262a5d0cd1112e9 0x20c46ce8bc9a0fe 0x2f2e17d882315aa 0x2ed25f5d1c112f1))))))) (q (q (q (q (q (q (w 0x25944ba8ba1081a 0x2f225dac96712e2 0x303e56a8831192a 0x303e607890523cd) (w 0x370c4c68b5b21f5 0x1afc3028c0f08b2 0x2f2c0d986530ca2 0x41f25e5cbb517d6)) (q (w 0x27cc4c68b5b052e 0x479a22cc4591b86 0xbec0d986530d7e 0x1c8c3e2882b120e) (w 0x10da607cbeb052e 0x26ca616c9910b3a 0x303a21bca5d086e 0x3a45b48605185a))) (q (q (w 0x304c39f83171796 0x1d7c47d8bb508b2 0x2f4c39e85790ade 0x3a632b89ef0f16) (w 0x2f2434f840d2329 0x25ec4be898b130e 0x15bc3af857901d2 0x3a632b878b0e7a)) (q (w 0x261c782869f1779 0x29764bd897d1316 0x2ef64c985090535 0x29744c88bc997d6) (w 0x3a41c282e700be 0x15bc2bc89ef1826 0x1d7c39f83170e7a 0x1a345b487250c0a)))) (q (q (q (w 0x195c3c588fb17a6 0x194a074cd351ff6 0x195c36d8a9f03b2 0x9cc66091ac94bb) (w 0x194c0ec826d04f2 0x47dc37b8398953f 0x2a3c3b343998112 0x270465689b51d46)) (q (w 0x29aa4dac9671366 0x2d6c4044a6b93aa 0x2cbc4388aa50ece 0x17402f89b514d6) (w 0x3a0c1d88157001e 0x1afc36f83991b62 0x10fc21b8a5d153e 0x18143928d3501d2))) (q (q (w 0x304c3af868d16d2 0x15e45e988fb13de 0x195c3c5873d0ade 0x40fc01c8a6480bb) (w 0x94438940e9888a 0x18740ec8f3904da 0x2faa136c64d0ca6 0x39ca1ccc3b106f6)) (q (w 0x20261c0837b02aa 0x10343d185af1301 0x26d45e4897b1316 0x166c21b83991012) (w 0xac3028fb91a6a 0x15bc60981ad16d2 0x60c0c9875f062e 0x1afc39f82d105b2))))) (q (q (q (q (w 0x3a402e826d0db6 0x2f4c4f7873d0af2 0x9b632b878b11f6 0x174136861d1eed) (w 0x15e45e989ef01d2 0x17632b878b0e7a 0x186c39f82d10e4d 0x3a602e86570f16)) (q (w 0x445cb8d4508a9 0x25d44df89cd15e6 0x9b64d789271286 0x24e44ea8ebf0c61) (w 0x102483985c30b5e 0x10345808aad1d0e 0x34ec2ed891c85a3 0xb4443f8993172e))) (q (q (w 0x10dc1368991131e 0xe1477d916a84db 0x2e845da840d0f22 0xf6c136896712ca) (w 0x2da420f843701d2 0x15bc02e800d0c36 0x23ec5e9873d0af2 0x1e2c32b8c1313de)) (q (w 0x2ef44bc40e9a386 0x2fac39f831704db 0x304c4f789910ec2 0x15bc47d80e9087e) (w 0x3a632b878b0e7a 0xb466e18015086d 0x193c0ec82790ee9 0xb663c586570db6)))) (q (q (q (w 0x3a44bb8f0308b1 0xb6439e856f0af2 0x2f4c02e800d0c36 0x195c4f7878b11f6) (w 0x7646cf869a81d3 0xfd407486d30c9e 0x174006861b16d2 0x195c3c588fb17a6)) (q (w 0x3a62ed8d3a80bb 0x25a44d28da30781 0x17669a805c85b3 0x174c58c8a8f1a75) (w 0xf064c88beb1342 0x43941308609181d 0x174c58c89071102 0x107c3af896308b2))) (q (q (w 0xc5c4c98beb0782 0x160473f89e916fa 0x262a130c05d0cae 0x258c45d91b1186e) (w 0x2b542a3841f0ebe 0x2c6448389051102 0x264c4cb8beb0ba6 0x98419f8b9f1342)) (q (w 0x4aa130c05d0cae 0x2c641e0c9071102 0x2fac4c989a10ba6 0x18c602e899688b3) (w 0x45cc1308f1b08b2 0x2204483894084c3 0x264c4ca812b08b3 0x18c44cf89631342)))))) (q (q (q (q (q (w 0x17468e82b50182 0x1e46130843f1d4e 0x21c443a8aa51281 0x3c6c4c7840d1d32) (w 0x26844c88993132a 0xad44cf891512c6 0x10fc753805d1a3a 0x1744cb879104c2)) (q (w 0x1e468fc899e84c3 0x143475f47a38c62 0x2d842e2852700d6 0x2a044c7840d187e) (w 0xc7c17b808d011e 0x24544b18931052e 0x209443a88a717d6 0x249e4cf89791322))) (q (q (w 0x442449388f92259 0x439c420843f0f46 0x263a3d1c65704c2 0x210620f843b14a2) (w 0x1ca45528ccf0f81 0x1b2447c88f30d8e 0x266c3048f911832 0x173428588410ebe)) (q (w 0x258c4988991132a 0x7fc32b90e7122a 0x1e8c4cf89a100ba 0x2a54130c2610c62) (w 0x1dfc5e081fe8f47 0x210602e87a3002a 0x139478482710515 0x267a493c71b0986)))) (q (q (q (w 0x14ec42049419bf6 0xac1f384e49287 0xfbc5b44927924e 0x3b3c783800d1303) (w 0xb6c1678943124e 0x15cc02e86570e7e 0x20745b442cf9082 0xb9483782a50a76)) (q (w 0x207416a8726903b 0x2104167873911ae 0x1ce446b8e010cae 0x1f4240ec841059e) (w 0x232c2528f39001a 0x207416f82d3049e 0x157432b82cf0e72 0x2da2167c8410ae6))) (q (q (w 0x60412482511916 0x216a169c7d11e72 0x18740d6802b0832 0xb5c29d42d385a6) (w 0x3430d8b6907de 0x15742b9865705a6 0xa8c84842d39082 0x241c4128cca85af)) (q (w 0x174c16b8d0112f2 0x24c44c9831f012e 0x15742bb891512c6 0xb4c4cb89a1182a) (w 0xb3e02e8841059e 0x3c169c61b1301 0x14dc299868d00fa 0x1bfc23d481d8cae))))) (q (q (q (q (w 0xb3c40e485b8c9a 0x546fd42cf9082 0x2a54167899f132e 0x43b432942cf80ba) (w 0x3f2468a81b3083e 0x2d1c48388251102 0x264c4bc85d3012e 0x6c40ec9151342)) (q (w 0x31f419e90b5107e 0x2e7c4cb87910cae 0x1e4602e82cf067a 0xb5e4ca8a4b05ad) (w 0x265c3c8899f0b52 0x174167833d173e 0x15dc8fc479192c6 0xb3c32b8aab0f22))) (q (q (w 0x2e7c4cf805d132e 0x41723c8c2cf067a 0x167463490e9054e 0x4422420c1ff087e) (w 0x2102493c75f0882 0x15742b3801b1f8a 0x2aac5cf87911b42 0x17432b82cf067a)) (q (w 0x232c0288f8c859f 0x7fc21f86ba80a3 0xb3c19982a1173e 0x16740ff46bb80ba) (w 0x75c0aa83d68f23 0x34c1888ae50f22 0xa841998803230e 0x3802069c1ff087e)))) (q (q (q (w 0x1e1c81a859d00ae 0x1740ff86bb01a6 0x2e7c80482a10cae 0x1532069c2cf0666) (w 0x1aee4e68fff151e 0x340c80f87691a19 0x34741c2841f0d76 0x413c52583810ca6)) (q (w 0x23402b83d7045a 0xec40ab86191c02 0x40d4280870b1f8a 0x1748258787039e) (w 0x15745cf90090542 0x228400d86571006 0xb3c19980d31e86 0x265c2d4899e80af))) (q (q (w 0x45948568ae48f23 0x266c536899e9083 0x15748a389050f7e 0x235c84849439342) (w 0xa8406980571303 0x250a02bc2cf0666 0x402402e86bf0da6 0x34e23f8b7d173e)) (q (w 0x424c6ff84e920a5 0x1574450865701a6 0x762069c8d716fa 0x235c2ae80351082) (w 0x1c9c1518c42859f 0x193c1f791e5059e 0x3fb4006861b1206 0x235c7f642cf91ae)))))))) (q (q (q (q (q (q (q (w 0x1d9c89789049083 0xa8c1508beb1342 0x1b4c420861b0e4e 0x15c06982cf0d7e) (w 0x3d0c32b8b9f2012 0x11645f340d396fa 0x14444cf891512c6 0x26544c98d1d059f)) (q (w 0x265222cc9a1132e 0xec4572808d1d46 0x22644408aa50ed2 0x31442574841913a) (w 0x23e448385910b26 0x3afc59348d7911a 0x23404880c70622 0x215c4408bab1d46))) (q (q (w 0x17c40af88d70ffe 0x444208d6f0a22 0x24c44d0898f132a 0xa8468e899f122a) (w 0x22842ae80d308b2 0x2df48048b9f1e86 0x264c15a805d00ae 0x1744cb8b7d0aba)) (q (w 0x277c80f8e9e818f 0x34e4f289c513a2 0x34c4d08f731325 0x107c2ce8d1d0d76) (w 0xf5c1c08653070a 0x3ad40ab8ced0e02 0xec430c8209011a 0x73c81a85011be2)))) (q (q (q (w 0x174150904b0f0e 0x195c39f8b9f2012 0x228400d8b7d0aba 0x26f2069c0c71e86) (w 0x1d3c4cd8385155e 0x2a9468082a31702 0x15c44d889915aa 0x340416782d688b3)) (q (w 0xd3480642d7856a 0x47425a8963103a 0x241456a874f0e96 0x11642f885ef05ae) (w 0x228400d80c7056a 0x3d0c2ae80d31326 0x40245cf8b7d0e7e 0x267c4d0865700ae))) (q (q (w 0x2682063cb9f2012 0x31c069c9930ba6 0x265c5be855d2012 0x10fc8c640c780ba) (w 0x4ac16789951102 0x14fc15a89971342 0x60402842d785d6 0xb8464b8e0715ca)) (q (w 0x1d3c58c83850762 0x2a9444d8ad50542 0x400c01d44599132 0x1aee354900c896b) (w 0x1e1e3a5874f18a2 0x16ec4e588f9120e 0x26844c884590be2 0x267c15a891512c6))))) (q (q (q (q (w 0x40245cf80c705ae 0x1744cb805d00ae 0x342c6f78d0885af 0x21fa22cc75f0da6) (w 0x264469d840d1ef2 0x44ac3af841f131e 0x15c06382d71e36 0x46c5e845bb8cae)) (q (w 0x9a44c88de70be2 0x227c6d48bb71632 0x23cc47e8875154a 0x265c06085bb11f2) (w 0x17402b80c705ae 0x2e7c4cf90091342 0xb5e21f89948237 0x381c47383071f19))) (q (q (w 0x34041508ae5192e 0x17c3b483b105ae 0x439c293852f0a16 0x44ac82e875e85af) (w 0xe1417182a5054e 0x17c4828ad50e9e 0x159c638852f05ae 0x2df45cf80c7133e)) (q (w 0x46c4c9865700ae 0xa9662287868237 0x21d4552889b11f2 0xad408d8871155a) (w 0x268402b8b9f133e 0x264402e89972012 0x34c4cb411b818e 0x34e804805d0236)))) (q (q (q (w 0x33d208dc657124d 0x229c4c7899b081a 0x159c4c8912b11f2 0x46c02b80c716fa) (w 0x31e5cf899f01a6 0x264c4b1855d1b89 0x2c64857876117d6 0x2fac4798ad5154a)) (q (w 0x3bfc88440d38ec2 0x1a743af86190da6 0x15c32b874b2256 0x46c06989788237) (w 0x98418b805d132e 0xcf419987470ec2 0x47a46ff40d3818e 0x46e781861b21be))) (q (q (w 0xa9e0698ffd1e05 0x264c453855d1849 0x470c5c088f9059e 0x1d1c2e6899b233e) (w 0x186478142cf932a 0xad403e82cf05af 0x1f48cc82a680fb 0x984069811b067e)) (q (w 0xccc19e87470ec2 0x1744cb8057018e 0x1d841308c4700fb 0x31c19e83330e8e) (w 0x28b46598d1481a7 0x220444f89151326 0x23ba08dc8f911fa 0x186443682a7955e)))))) (q (q (q (q (q (w 0x266c1d886bf0546 0xb3e3b487651a02 0xb9c04284591335 0x193c42d84350e6a) (w 0x195c53b82a31c02 0x15cc58680c71dce 0xc1c5f582fa860f 0x1864369864f0366)) (q (w 0xb3c48388251336 0x46c3a78b81070a 0xcfc18b80570cae 0x98403e85731dce) (w 0x34c318833d0e8e 0x258c3b080c70666 0x314a02bc0c70666 0x18c402b86350ba6))) (q (q (w 0xccc3b0826100fa 0x15e3a380c7067a 0x15e02b8ffb1341 0x38ca03ec56f0a6d) (w 0x3c3c59a40d39b9a 0x9860218c2a8237 0x1c415d8e3910dd 0x2e343cd87cd04c2)) (q (w 0x149c11f81210972 0x2ab42858e810e96 0x544ca407195aa 0x1cc452b8f1884c3) (w 0x121436186788577 0x31c19987a2859f 0x101c08a8764860f 0x1b7c64041158a52)))) (q (q (q (w 0x3802138ca2904e2 0x3f4222cc64d10c2 0x27e2242c0ab014e 0x3a297c9c10b72) (w 0xcec05580a7017e 0x1d0a053c569002e 0xcf406340bf8cca 0x144c30a886e8b77)) (q (w 0x19e65538e168c63 0x312a39ac28f1ea1 0x11ea3c3cea30bb6 0x2ad23d1c5050cce) (w 0x2a4a3ffc5a50a16 0x36bc09f481d90d6 0x25c04c8e1b0f1e 0x1fd459d880105e6))) (q (q (w 0xbd40a386110c86 0x293c31f871f05f2 0x289c0dd832111d2 0x136c321413f91c2) (w 0x149a179cb2b0d96 0x8fc1cb44db97fa 0xe5e16482c50242 0x88a31fc0850a6d)) (q (w 0x103448b42238f0a 0x154c2b38f209083 0x216e01c83d890af 0xad44c8819f1809) (w 0x22864c9893110c3 0x1eea46bc7810e79 0x9a43b447bb8bb6 0x449401d48e78eca))))) (q (q (q (q (w 0x14aa477c3cd079e 0xf763c985ed07ba 0x2bba493c2611341 0x475e82c50242) (w 0x10cc05349438332 0x176c59e8e9e814f 0x3a7c5478ea28867 0x26be2858e26934b)) (q (w 0x1e8e2bd80170f45 0x3b4a3bac7830ee9 0xcc46b649b591ce 0x25fc14b8968937b) (w 0x275630c8d089397 0x1d8468e83c11a01 0x27a630c8de48783 0x17fc2fe85050b05))) (q (q (w 0x17fe2be8a848b07 0x28a60e7865b13d1 0x1c42516ccb70409 0x41ca528c6b10a06) (w 0x3e42d04a578b5e 0x297657a8cae81f3 0x10ca532c74b13f1 0x10ec2c344338a22)) (q (w 0x27322c3c5570aa6 0x6b2535c9cf183a 0x11042a84a7784a2 0x10d420984749503) (w 0x18463088d7488eb 0x23fe2d488ff195d 0x2a3e36683b90ecd 0xffa549c22916b9)))) (q (q (q (w 0x149c204806b00c6 0x381a1ffc50b1cfa 0x3a2c01a815703b6 0x39f254fc2a10666) (w 0x2dea553cf111642 0x173460d4ab5851e 0x2bce2e6899695df 0x2aea57acb891229)) (q (w 0x142c4ca4b27851e 0x2c045568a78966b 0x1d5c35791c294f3 0x1ea440f8465070a) (w 0x142c6a9887110f6 0x26544b18915051e 0x38dc87789971296 0x28fc48a44659322))) (q (q (w 0x1d5e4c9894b12c6 0xe041bd815507b1 0x29ec15e852c90f7 0x28fe45388750f8a) (w 0x39da501ca032069 0xb6c29b4b3d8786 0x2d762858ab896b7 0x2242ae840b106d)) (q (w 0x3e5c39c8552906f 0x554701803b16d3 0x2dee1bd838110f6 0x2da601b8b6907b1) (w 0x2da401d885718bd 0x3c22e805306fa 0x8a417387270c3e 0xa8c1998b7b0306))))))) (q (q (q (q (q (q (w 0xe040aa883690af 0xb84171818306f6 0x71241bc2a310ae 0xa8c25e8053155e) (w 0xac2518d18838b 0x6b453b861f00ee 0xe415187e90e4e 0xdec13e81c505ce)) (q (w 0x20da03bc2a3044e 0x1de15180771482 0x109a0d6c6e719cd 0x25dc47c8607051e) (w 0x1d4c535895f13da 0x265c4cf8dfb1e8a 0x7161d883d51a3a 0x2704303828f135d))) (q (q (w 0x257c4f6897713b6 0x27fc58244279e8a 0x27644fa89e30b9a 0x1d9c86d44a393f2) (w 0x23e44798af7154a 0xf4c1cd84a30e9a 0x26fa251c3850762 0x144428589cd1b02)) (q (w 0x262c1cd895c8dcf 0x1b9c4378297051e 0x17343b68607120a 0x27644f189eb12ea) (w 0xe6c1e946e793f2 0x7140ff84268737 0x128c373839b0762 0x27d20e2c3850762)))) (q (q (q (w 0x27dc3a689f91626 0x7141e283a911f6 0xec41c290ad0dee 0x1bd437986bf0d3a) (w 0x21466141c582a2 0x2d1409a90ad0dee 0x55435f869d0762 0x2d0c118439b82a2)) (q (w 0x1a741d8839b0ece 0xe6e4cf89a10d7e 0xe6c1d4c3c512f1 0xa5c7088d1a8737) (w 0x81406b8134884f 0xfea06bc345068e 0x81400d846708e2 0x36c09a43458682))) (q (q (w 0x35c39e83450686 0x345c04090b281af 0x2bdc09a86f703fe 0x1cfc3b38b45120e) (w 0x168c2f5800f01ae 0xe040f082a30562 0x1a741d883d31526 0x1bd437986870d7e)) (q (w 0xe6c0a881550df2 0x1b6436b803b038a 0x1b4c3578cdf0d0a 0x1b544d040d78daa) (w 0xa8c1c040d781ae 0x1abc06b899e838b 0x1e4c2028a3681af 0xac601b885a83ff))))) (q (q (q (q (w 0xd1e0a8814f0629 0x1f421cdc56f1505 0x417a202c00d0c3a 0x17ac38a4467866a) (w 0xa1c280841b08c6 0x196c32990030076 0x6c4103441b839e 0x106c81f801b2182)) (q (w 0x187432980b3014a 0x55c760904f1c02 0x73c32d8c97206a 0x2ce83b8532814b) (w 0x3dca20dc65f1b41 0x3a238c5d3011a 0xbbc4a9407980f2 0x544af44a38bb6))) (q (q (w 0x17ae4a88d430ba6 0x315a36bc8411231 0x178425546e791ce 0x84c40688650066) (w 0x40cc5cc44ab89ae 0x1bde4be89b312ce 0x1d4e4e385db13a5 0x26423e8c33d05c5)) (q (w 0x2bc0074837966a 0x25f455c8912815f 0x2ae44c748418522 0x228242bc9151262) (w 0x1b8c534485b8522 0xf044d048658076 0xa6c4bc43c188ca 0xa6c1d88e9c8537)))) (q (q (q (w 0x11963b08a4905a2 0x14ec7678f090565 0x1abc23290231143 0x2e6c3ac8c5b0d72) (w 0x2ba444b8edb1df2 0x11963c2873f062e 0x225c62d86b91141 0x1e143ac8edb1df2)) (q (w 0x24ec4c748fb9736 0x470c7d5893b9322 0x1abc44b869d11f6 0x2e6c3c28edb1df2) (w 0x159c2b988c291f7 0x1cf444b838511f6 0x1d6477c846515d2 0x2fac14d48c38f0a))) (q (q (w 0xc5c57488c30ac6 0x1194357873d0e7e 0x2e6c3c28edb1df2 0x15bc17784368537) (w 0x1e1439e8edb0ac6 0x16741e0429b8536 0x2ba4232829b025a 0x2e6c57f87591df2)) (q (w 0xa6e3c28edb112e 0x1ae414d8ed51141 0x1d6462d88971db6 0xa6e3c28ef91736) (w 0x67c435881518a9 0x14444a5893112f2 0x26544c9899b0c12 0x3b6c3578c170aba)))))) (q (q (q (q (q (w 0x2e6c3ac8385112e 0x1cf439f83170536 0x2d744c842ef8f0a 0x26521e0c9151296) (w 0x24c41e084658b3a 0x2ae44c843c1931e 0x24aa450c9151296 0x243449a893710f2)) (q (w 0xa4449548799142 0x358c1e048c3925e 0x4b444b8edb17d6 0xa6c5cd8aff0eb2) (w 0xf063b082ef0f0a 0x10940cd86c91429 0x2a9459d876d1e52 0xa7414f862b1146))) (q (q (w 0x252448784a3081a 0x231c4618841129e 0x2b9c2c044a38c12 0x1db617787850e7a) (w 0x263c21b84a310f1 0x3ae42c0876d062e 0xbbc39e8edb0d3a 0x225c14d8b9b0d5e)) (q (w 0x1cfc18b8759070a 0x261a1e0c3c10f0a 0x128e6e98609000e 0x3eac2518c2d1275) (w 0x1a741e0857d0672 0x1cf457f812d1db6 0xa6c5cd86af05de 0x1e1439f8759112e)))) (q (q (q (w 0x25e414880ce8783 0x24c448a894b1322 0x158c4cb856b131e 0xa6c44b8edb0782) (w 0x33e17787850e7a 0xf062b18a491671 0x296c74e8cdd20cd 0xd0c1e082d1130a)) (q (w 0x1b6c40543c18f0a 0x26843c2876f0d7e 0x1a7406783c10ad6 0xa6c5cd88971db6) (w 0xbbc3c2873d0e7e 0x2634304885a819f 0x1ffa1e0c95f13e6 0x25e44ca8291033e))) (q (q (w 0x265c4a589311322 0x1abc1e08015122a 0x159c17783171db6 0x1cf4067857f1d76) (w 0x1e1444b873f1736 0xa4443043c18536 0x252c498899312f2 0x3aec2bf83c10946)) (q (w 0xc5c17780cf0ace 0x225c14d873f0e7a 0x1e145cd86af1db6 0xa6e7d88882819f) (w 0x293c3038fab0f85 0xf06288899485df 0x14443fb42ef85de 0x181c5d189391256))))) (q (q (q (q (w 0x2ca475382ef0852 0x26644b180cf0cca 0x263c4c980cf0cae 0x2a62177c0cf0cc6) (w 0x67c18c81eb08a2 0x24c44b181bb1746 0x20044118b010c0e 0x263c228c827149e)) (q (w 0x252c06786650cc6 0x28d475389788947 0x24c44b181bb0632 0xbbc52484a31296) (w 0x195c4cc80cf0cca 0x394c4e942ef819e 0x269c49c891d12d6 0x128e390871d0a22))) (q (q (w 0x2ca425184691325 0x33c33186570cca 0x29cc06885368edb 0x1fde2bb87850e82) (w 0x274c2a083190ed5 0xbbc49c895312d6 0x1fdc4c987ad0a22 0x7432b876d0aee)) (q (w 0x2ca406786630cca 0x2ca41e089928a83 0x1c9c6448f088783 0xc0653983010eb2) (w 0x2c2c2998ea70e82 0x15743c280cf0cc6 0x2cd44c885410782 0x28d411b43c19652)))) (q (q (q (w 0x10340dd831908a2 0x1d1c49889631296 0x195c4cc80cf0cca 0x176c4c94237819e) (w 0x29ec0f288c288a3 0x181c72c8b1d08aa 0x21fc5808429081a 0x2e0c4418a4f169e)) (q (w 0x19944c985db1332 0x79606786570782 0x3a8c6fe81410dcd 0x378459d8aa5084a) (w 0x103429388711086 0x1e1476d81e48283 0x228c68e8f0c83cb 0x67c48e8a9910ee))) (q (q (w 0x274c4a9840d1572 0x268222ac9c31272 0x19943c2845503ca 0xf0459480cf0cae) (w 0x370445041e5846e 0x14743c2823703ca 0x33c33289310782 0x1eec58189de83cb)) (q (w 0x27744e286070852 0x16940a08992846f 0x21dc68e89a1046e 0x3041e08b2905d6) (w 0x195c3c281e51812 0x176c81c4141819e 0x264c4bc82970c0e 0x8de4b189991342))))))))) (q (q (q (q (q (q (q (q (w 0x195c3c28c090282 0x5060f28223019e 0x1e145858d350b01 0x8dc28e80cf0cc6) (w 0x79411180cf0cae 0x7b448a42378282 0x24c44b1899912f2 0x88c06786570cca)) (q (w 0x5043c281e5081a 0x50411b82ad1342 0x79406786570cca 0x263c59489950a3a) (w 0x263a0a0c0cf0cc6 0x26620f2c0cf0cc6 0x1afc5f88993159a 0x195c7d58a691682))) (q (q (w 0x7b652483c1019e 0x7b466e83ab1d1d 0x5040678785152a 0x25320a0cea703ca) (w 0x444694237974a 0x3eac3328f9a855b 0x195c33184690c0e 0xc9415643ab819e)) (q (w 0x24644a791af2376 0x181c1d589a3126a 0xf0406786630cca 0x27b2156cfab0282) (w 0x11a4177875303da 0x195c15689ab1372 0x50459480cf0cc6 0x1fdc0f6ca951d4e)))) (q (q (q (w 0xeae0a08990855b 0x268453486f30ea9 0x1eb417787850bb6 0x198c00e81ed055a) (w 0x26541d580cf0cca 0xeac15689931652 0x2fc43dd899a83db 0x10a43c289a11b0a)) (q (w 0x195c1e081e51326 0xf3c74e41e5819e 0xab452d8864855b 0x195c4cc81ed03ca) (w 0x7965948995019e 0x15743a083010a65 0x50406786631322 0x3a9c3c281ed03ca))) (q (q (w 0x2c2c2ae8990819f 0x5043c281e5019e 0x1bc47b540cf83da 0x50630c827502c2) (w 0x267c4c882c3132d 0x7b645e894a83cb 0x450213ac5671945 0x2acc4ca42ad8dd6)) (q (w 0xb0e4c889151296 0x1d02177caf51321 0x17e2180c73d17ca 0x77a1d5c44709c6) (w 0x1f5c33b427984f2 0xb7c1d343c18b36 0x240a22ac133049e 0x16ec08345418882))))) (q (q (q (q (w 0x262c26a895c8b03 0x91a26ad1b1137e 0x18244c889930a12 0x267c45d88f31336) (w 0x193c0fb87188dcf 0x1b9c2bc8a848dd7 0x33c2c08107087e 0x258c45e826c8dcf)) (q (w 0x9b64a58beb1322 0x10143a9c2490361 0xcdc0e78df116da 0x10fc373801b04da) (w 0x1604083865f002a 0x37c43a98b6c84db 0x26442dc8c48880b 0x23e443a89971296))) (q (q (w 0x33c4f7899f1176 0x41c2c0826d0cbe 0x9b6083826d1722 0x119a2c0c57d1cd5) (w 0x1352373c1cf18ee 0x479c4828ad51176 0x15ac7ce44d597e6 0x16ec82786e709aa)) (q (w 0x10fc06786bf0e0a 0x13561368107002a 0x3b8c70082b3140d 0x2c644c942b3806e) (w 0x2fac4cb8a11120a 0xd042c0475397e6 0x33c20d87528b03 0x41c13685810b76)))) (q (q (q (w 0x11122c0c015087e 0x3f8c329861b0836 0x106e32f8039039a 0x2c6c1eb8725192d) (w 0x135420d85810dce 0x41c32f8015087e 0xd0444a826d0682 0x39aa136c10704da)) (q (w 0xea20dc5770682 0x4344299444599d2 0x1934222803709ab 0x16067718e00888b) (w 0x266c4a5869f11b9 0x14e402f87e5029a 0x16041ec90df0dcf 0x544cf84450e4a))) (q (q (w 0xc5c0678ee90836 0x9b432f8e6b066e 0x3ba420d8086888b 0x7346018fe28ea7) (w 0x9b43a984450072 0x117c51644458cbe 0x292c1e986e704fe 0x1c94700899f050e)) (q (w 0x540e680fd1fc6 0xc5c774841b019e 0x9b432f8e6b066e 0x160401d427f888a) (w 0xf4e27e847a850f 0x160621c865303f2 0x10d400781030165 0xa1c327864d0392)))))) (q (q (q (q (q (w 0x111413f85810076 0x2ce1368e6b0cbe 0x3c299845f0309 0x413c32887271dc6) (w 0x1cf437f84750e02 0x40e32f826d0166 0x40c0fc864b08f5 0x197c39e8e6b0dfe)) (q (w 0x41415941038166 0x168c8718532830b 0x6160e481851dc6 0x1d4c0c284d50ca1) (w 0x3ba436e904f0206 0x9b432f8e6b066e 0x1b7414341038166 0x2ce05981030dbe))) (q (q (w 0x1012081c1ed12c5 0x194a0c2c65f066e 0x15cc1e041eda09e 0x2ce136841b0166) (w 0x2ca0fccdd90c65 0x157405f40b38b76 0x2ee420f902a84ff 0xace2ae89e0850f)) (q (w 0xf064ee8dc913c9 0x27ea202c5732041 0x14cc29b859d082e 0x117e2d28b70888b) (w 0x5aa26ac56b1e01 0x3940718f2d0102 0xc43674581861e 0x7d42604031805e)))) (q (q (q (w 0xce41548a050b02 0x2ffc52141f5815a 0x475c179880e8983 0x22c448281e91cbe) (w 0xbce0dd87fd1046 0xa3c30383191af9 0x192e2d48aee8b03 0x443236ec5770e85)) (q (w 0x13543d646df8106 0x183c3dd44d5803a 0x3faa373c4290a22 0x1f0237fc60f1b1a) (w 0x1c7c711852319a2 0x3c7c5d1809b0e3a 0x4fc5278a271676 0x4fe19088e911c2))) (q (q (w 0x23841c48aa511cd 0xc440c68e8a8713 0x147c31547018e4a 0x447a28fc71d0e96) (w 0x1d4e00a84bd1526 0x27923b5caeb2131 0x41ec4dc452f8a5e 0x258c27b898e8edb)) (q (w 0x26644c989151262 0x24c418f896289ef 0x25c48b431f922a 0x24848ad85491706) (w 0x16602c80ba8f0b 0x282205dcb2105dd 0x29644ca47ad802e 0x2e600480b88f77))))) (q (q (q (q (w 0x42a004c0090215 0x2c087410b8016 0xf601e800e8017 0x3a029c053001d) (w 0x3d400741018202 0x3e07d800e81eb 0x2fda07dd001111d 0xa844de410f8dca)) (q (w 0x1fde1548b3c8dcb 0x2752183c5bb060d 0x4046f147ff8da6 0xb3e30782ce9017) (w 0x1f7a413c29713ad 0x3416947dfa232 0x21061758a3485a7 0x1e1242dc2b52155))) (q (q (w 0x354409347858a7e 0x3d607a9104824f 0x218630d861d08b9 0x18b4315819903fd) (w 0x1df44c141ff8f2a 0x1c7439081c090cb 0xa5403382c890f3 0x2ab40388e7c912b)) (q (w 0x22862ec8f2280e3 0x234e2ec8e910be1 0x1dcc3b783cf206d 0x465a47dccdd11bb) (w 0x12e43a549039cb6 0x238c56a85c1158a 0x3ec18a490d8e5e 0x21e47054917839e)))) (q (q (q (w 0x46dc08348798332 0x278408187a6923b 0x2fa3d3c55d035e 0x21f47584921866e) (w 0x24be2d4887d8b92 0x3d1a49ad0d514e5 0x55c05c49398aee 0x2a1c0ab8fdc9277)) (q (w 0x252619982a1061a 0x2a123b5c6190ed5 0x239c41e494f8ade 0x25760a3876892a7) (w 0x260e1ca81211cf9 0x397a4c2c6cb1535 0x3cba4c6c31d051e 0x3224d3c72b15ae))) (q (q (w 0x12ec25981ff1a66 0x3b0418640238046 0x2cac3658e748193 0x45a40a9810a83ff) (w 0x12cc0a980088967 0x12ce2f28f3282a7 0x223a4d7cb511889 0x2b450190350882)) (q (w 0x11042218484937b 0x26f619a89bc890b 0x31a4e1c5af00e1 0x142c3cf40c78666) (w 0x118c38a479f8b5e 0x413c137850101fa 0x325c81a81570076 0x73c80180fb0cb2))))))) (q (q (q (q (q (q (w 0x3f68278c7481f7 0x3560eb80d502c1 0x58632d81cf0ca5 0x33ba231c3851071) (w 0x15dc58646538686 0x274e2da8cd49073 0x38a4eac2ed10dd 0x160417949d78092)) (q (w 0x21a2c0c28f033e 0x17e2043c2b3035e 0x3f4c63049d98a06 0x27861988e1e93b7) (w 0x18f24f7cfa50aa1 0x38a4fbc64104ce 0x11f41f78e85193a 0x2134282857b19c6))) (q (q (w 0x2542a440e3802e 0x25422eec5110bba 0x3f1c4af811b03ea 0x15dc77a895512ae) (w 0x25e40fa8992909b 0x268436080070236 0x21344cc899b132e 0x2fc433291b7131e)) (q (w 0x1d0c818877f0f16 0x15dc19c8b071e86 0x2136360811a83eb 0x18aa4fdc1f512c5) (w 0x47ba434cb0110d2 0x333c3d949ff9602 0x31323d9c8f9120e 0x2adc6794a058c32)))) (q (q (q (w 0x281e206869f20e6 0xffa504cbf11731 0x392c4b843ff8b5e 0x281a508c9ad1246) (w 0x1e047e94a2d8b5e 0xf2c1e48a358076 0x2d045f843c9a2fa 0x103414b8b250797)) (q (w 0x26ac4dc896f0eda 0x25e43b082d1002a 0x2e5c009476d819e 0x1bfe21482970dfe) (w 0x1bfc4b38a2d12e9 0x5243e084570f5e 0x152c4fb8a9111ee 0x263c3c286070852))) (q (q (w 0x21fc4588b411422 0x1d84168801510aa 0x45444b246ff819e 0xa5c5a08d288f5f) (w 0x1db437f876105a2 0x15f42bc83c912f2 0x21562f485630ade 0x25ac4ba840d14ad)) (q (w 0x2ab43d7885512ce 0x33c3b686070dfe 0x15e42be80150bd2 0x25e43b0856f05a2) (w 0x28d237fc5630792 0x45f437f83cd079e 0xb0a1e6c5631326 0xf242b7857d002a))))) (q (q (q (q (w 0xf348048317019e 0x109a161c3cd00ba 0x2dc22343c98c0e 0x109e13e911a879b) (w 0x1b8437e844b0075 0x1e0446b877304fa 0xdfa161cf8f0586 0x3bcc03b444b8266)) (q (w 0x1bfe3be8b168dfb 0x1c523b6c5a92399 0x24523b9cd9f0482 0x1e0618b833f104e) (w 0x12642d08f25218d 0x1da482883b1003e 0x294a00fd1a31a02 0x25c8ee45a1882e))) (q (q (w 0x2454498831f0732 0xb47108d55043a 0x87615182eb1de6 0x12fc2d0823521c1) (w 0x1d4c1be45a1898e 0x1684779821d01fe 0xa8c17580151342 0x24542e3898e843b)) (q (w 0x1f42bb8573132e 0x544d080850a6e 0x92c1b7820280fb 0xb84778831f0366) (w 0x25e43c088271f92 0x446486b821d0352 0x15cc209802d0a6e 0x25c15f898f082e)))) (q (q (q (w 0xbac00a89a1122a 0x220403e8bfb104a 0x6a63c58ed880fb 0x285c17e87630c89) (w 0x2e5c38e87210a2a 0x6a44c784290842 0x174c2f185e5132e 0x46dc48a807d012e)) (q (w 0x266400a89a1020e 0x1f65fd8881104a 0x263c15f891d1229 0x6ec46d41a99332) (w 0x20fc1758931063e 0x280448a8d1517ce 0x22ac4cb85d30352 0x2664412888100fa))) (q (q (w 0x1f600a89a1020e 0x7e00a801f1341 0x107c57d80771335 0x198c3a18b5b0aa2) (w 0x24c40dd884112f2 0x264c8db883f063e 0x241c4128bfb00fa 0x544d082eb003e)) (q (w 0x7e08385731332 0x258c03ec6631005 0x7e0838573003e 0x6a603980011c09) (w 0x249a101c5111c91 0x53210ec5c90ba6 0x1e4882436f8fca 0x171e36986948b43)))))) (q (q (q (q (q (w 0x43ca2f1c40d19e5 0x25c751464592b6 0x155686a85548ea7 0x264a3c0c3390db9) (w 0x23bc82547af8a22 0x2540488a149007 0x209e82d837a812b 0x14da420cdb90ec9)) (q (w 0x34453948558092 0x20435a901a81a3 0x1a5235ac5370a66 0x1fdc82c47738ee6) (w 0x11f43f284fd029a 0x3d246bc2a90a72 0x90c69d40f58162 0x90e5ef83fd0bde))) (q (q (w 0x236e3548b771c11 0x4ae4c98db70255 0xb2121c57f0485 0xc3a2bfc24f0266) (w 0x4412477d19322ea 0x3e609980f90942 0x183447bc29d0f51 0x104c7a38538924f)) (q (w 0x28462da8ad89403 0x171a1f1c3e107c5 0xc5c65d45c78c32 0x46ba50ac7430a6e) (w 0x29fc15a88d91b1e 0x28b61c58291058e 0x2b543a387bb14c5 0x264c3e38914946b)))) (q (q (q (w 0x15e42b1857d131e 0x24c438289148af3 0xc5c16388d900da 0x195c3c585790e8a) (w 0xad41a681e51322 0x2ab41c587470522 0x28d4083881715aa 0x15e601780f283cb)) (q (w 0x1ee44068da70429 0x335c41882910332 0x1d3c431866d0976 0x1d1656a8f650716) (w 0x14ec29b857321bd 0xa443a282cb00be 0x467c1c581e5102e 0x2a744ca8ad51eca))) (q (q (w 0x1d164cb8ad50716 0x1c1477c81032141 0x1c163c5856f056a 0xc9418c8c6d12c5) (w 0xa44382893111b2 0x1e2c2b788170716 0xe6a382c74503ca 0x2a744cb439b8cca)) (q (w 0xd8a3a2cad50716 0x25043a747c781d6 0xe2c3a3874513a2 0x11b23a2c01515aa) (w 0x27462c68d8702ea 0x20c46bb86710f8d 0x15644f78ac88ce3 0x13fc0a78ac08f8f))))) (q (q (q (q (w 0xec42fc85fd0eea 0x264c1af85591592 0x1eec4ca85110b1a 0x5441887470522) (w 0xe2c3a787450f06 0x1b6c694414f95aa 0x1a9c33845fd8daa 0x1d41ae46178c2e)) (q (w 0x185c4cd8695041a 0x265443786050bfa 0x1e0c00a88310522 0x3d9425d869d0e8a) (w 0x53c56a838b0e9e 0x53e6e88a9680eb 0x20c414889d11dc9 0x2b541c5874f1eca))) (q (q (w 0x2ccc2bc808a841b 0x21bc0798143152e 0x20c4148852100ce 0x3cbc1c5874f1eca) (w 0x6a410a85af15aa 0x1ee43f087cd101a 0xa444318e0b0f36 0x48c7b284bb1062)) (q (w 0xb2c56a838b0e9e 0x467c33688170716 0x22e1488ad51eca 0x22c0308e392415) (w 0x48c7b284bb10de 0xe2c1658ad50e9e 0x1e6a030c8170522 0x3d9425d87cd10c6)))) (q (q (q (w 0x22e56a838b0e9e 0x22c03983291339 0x1c140308521008a 0x2b543a7812318aa) (w 0x205c148838b0596 0x18686a9104808b 0x374070857b0039 0x16d410687b48117)) (q (w 0x8f41c5874f0976 0x3860228ad51eca 0x203428a85130f31 0x2e74313821510de) (w 0x6a611e883115aa 0x3cc0178143029d 0xa445ce8215009e 0x20343cd87e11062))) (q (q (w 0xe2c3a784bb0f72 0x11456a8f65047a 0x2672079c58d009f 0x5d4079414f8e0a) (w 0x1144188a971666 0x3ce56a838b0e9e 0x38402780010dd9 0x1f8443780f30776)) (q (w 0x20c4148879b0c4e 0x1d3c25d8045047a 0x13e56a8f650716 0x264441981a91325) (w 0x39b41d88175122a 0xd7c23683170652 0xa4402781190fe6 0x3d940228831102e)))))))) (q (q (q (q (q (q (w 0x2b541c587050e9e 0x3cbc0274045829e 0x1d44d08ad5008a 0x13e2118b1c808b) (w 0x108415f8e1304c5 0x289c59d8f53172e 0x1d621480970636 0x10ba070c6191629)) (q (w 0x1fd40db8b1d09ba 0xcac135828a81e7 0x1abc0a7c6950e26 0x27a20d4c6190da6) (w 0x142c728420d8366 0x9ae209853284c7 0x3572165c0451585 0x1e0c7378c730dc2))) (q (q (w 0xd7e2e08d4a8637 0x11fc657869d021d 0xe2e56a88450b22 0x1086420843f23cd) (w 0xb8a211c5eb12a9 0xcbc55e8ec110c2 0x10be15081cf2096 0x428c1eb827d0281)) (q (w 0x2d9c1378adc8283 0x1a7c245427d8cb2 0x420a236c3df10be 0x1b46d944bb8532) (w 0x10ec2b4855080db 0x15a68278b628a43 0xd741b2811716bd 0x15e64e58e5e86bb)))) (q (q (q (w 0x17ae4738c450c6d 0x32541b282331bd1 0x12c023880d10de 0x397c26f8dad0066) (w 0x33c41db8ccb1c7e 0x11e4188297143a 0x25ac4b6845f12c9 0x381c1e780b88097)) (q (w 0x21dc49d4233950e 0x10621b2ca871c0e 0xc321e7c53313b2 0x1dd222fc3111276) (w 0x8744c945fd8dc6 0x7e00f8617932e 0x4132313c2511de1 0x103453d862b047a))) (q (q (w 0x164467884ae847b 0x223447c89070b26 0xb7c16d820a895f 0x241436285ea85b7) (w 0x1f141df887f1136 0x181c2888d5910de 0x22742f54637851e 0x3a6c44084ae8bd7)) (q (w 0x252a338c511012e 0x18de2d489990c6e 0x23a452782f10a95 0x1ed2178c8e11676) (w 0x16642ca8d870b56 0x1a9c3528b8c8dc3 0x1bb61148d2e8dc7 0xdf46d880f9075d))))) (q (q (q (q (w 0x3e608280351c1e 0x1a621d7c1250659 0x105c0be47458c42 0x1e66040813482fb) (w 0x141a3ddc41f0aa1 0x1f3638d84e5143e 0xb323f9c85f1425 0x186c5f042cd8d72)) (q (w 0x614813801a8feb 0x20ce15089e0830b 0x122a420c1a72229 0x2a7c7ee47f38fe6) (w 0xaac22f488da1ae 0x15bc3c58b0a8557 0x24ee35c875a88bf 0x37e0b280a301bd))) (q (q (w 0x1d9a4b5c26f1f9d 0xd0436e49cb9fde 0x6167f081848683 0xbca4e8c95b19fd) (w 0xb1455488170d56 0x27660cf828f0632 0x17422f87fb1661 0x1b24f7c3330f16)) (q (w 0x9f4126406d864a 0x38a192c6590db6 0x13e423e40e38cce 0x92410444f9882e) (w 0x32744eb4209840e 0x3e1c2098209038e 0x5c19a84f9005a 0xf4e21c83d28493)))) (q (q (q (w 0xc4227cd0570e59 0xd4a4ebc335193a 0x10f46504353864e 0x26a451089dc943f) (w 0x288609681529353 0x62251ac18103b5 0x293c6de418984e6 0x2926208862e9487)) (q (w 0x11c2268c4d10d6d 0x6c45438e070762 0x14fc1558209040e 0x2abc49a4471866e) (w 0x25264a487de8d6f 0x292e0838a2904d9 0x38e2376c1c70dd9 0x4545ef4a539bae))) (q (q (w 0x21fc4408aad120e 0x295e067899e822b 0x34fa531c12f02dd 0x185c3ab4a69871e) (w 0x29ae15a89970b72 0x24544b186711325 0x19a42dc8aab0ace 0x26844ca85cd1b2e)) (q (w 0x252a2b3c94b132e 0x14742b38107060e 0x251c12189688acf 0x16e430b8cf103fa) (w 0x226c43f82b50cd2 0x21d428e81e5120a 0x159c4d08e7911f2 0x2e4408341fd932e)))))) (q (q (q (q (q (w 0x7f446285cd132a 0x14744bc81e5120a 0x7962b389971342 0x148407080bb21fd) (w 0x142c2b389970b72 0x14740f2843f132a 0x245459389628177 0x6bc0fec50b0b72)) (q (w 0x26542b389990c0e 0x265c28e81e5087e 0x365c53540bb8176 0x355a05dc0bb0ace) (w 0x2a9c47c80671c1a 0x467c89588ff1296 0x454074841f0ebe 0x1c0c284843f132a))) (q (q (w 0x14742dc83071326 0x265c30b86351342 0x192a033c65d089e 0x2e4403340e9a33e) (w 0x67c43782f280cf 0x258c498828f0632 0x1f1208ac6070722 0x45474088f91462)) (q (w 0x2664303850b1296 0x1474083899521ce 0x252a0d7c6631342 0x1474083899503fa) (w 0x796303899700ce 0x14a4394806b0f69 0x12bc301887506be 0xad44b189151262)))) (q (q (q (w 0x142c2dc860703ca 0x147408389950b9a 0x2ec03381af1342 0x6be0338999132e) (w 0xdf411080891d8d 0x414415183b10732 0x29ac10c894b0ed2 0x16e489581af0b9a)) (q (w 0x265c4d08e81070a 0x14740338107132a 0x252c19f90308113 0x2244d08999022a) (w 0x41c4ca850b1d02 0x22605d80670a3a 0x8408984d10be5 0x1f143ee804d01e2))) (q (q (w 0x13640a186071426 0x239c2c885931332 0x210c44f87650ed2 0x23e447988fd154a) (w 0x113c2dc89790112 0x41c4ca85cd0a16 0x265c03389a10a3a 0x264c7e689988043)) (q (w 0x17340d7802119fa 0x14740338107132a 0x31ba010c9971342 0x1362dc890710ea) (w 0x41c21f830722ed 0x2652033c51d0e9e 0x241456a8067009a 0x8fc4da404d8b72))))) (q (q (q (w 0x17c43a5874f0272 0x210c44d88f90b26 0x31ac4388aad10ea 0x16e428585cd131e) (w 0x22f2044c04d1342 0xe1c4a581271b42 0x258c32b830722ee 0x23e440c8979020e)) (q (w 0x16e403388f3105e 0x1343b4861723ce 0x2244ca843f17d6 0x265c4d0851d0042) (w 0x13645087bc8043 0x164c0a184d91079 0x20f2033c8e70b22 0x239c7b485930286))) (w 0x173455288430ed2 0x1da403387648113 0x33caa51086 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1008898684031033397),(4,981874339568910491),(5,981891933634003099),(7,873801142919995547),(10,2089179),(15,75264118782211299936379061),(16,9372067508909184622677),(17,59157298673058875914757690298940456978),(18,224855228514332),(24,1648378493627318303),(25,222656339492894),(30,13020446739),(34,229256563482677),(35,69293757928318545738027149626932740120),(36,959373384130699413),(37,554663031436536704441036480566),(38,963223740722061835707743584281),(39,886396200661619174766478082066),(40,524942193923226597285644402839),(41,106663500800149),(42,140202833780937),(43,136904701288573),(44,1017931175744962711),(45,1121522766086627540),(46,136904701649077),(48,64986920965243516663054484),(50,139104060276917),(51,1022576859312899138599369785398),(52,93091900048575592447320089),(54,13134464626585258762265),(55,12544222866021097578525),(56,15385147558010829840408),(58,1022569605868639387371025375257),(59,616565171888968467605315977368),(60,873797844385112213),(61,959373384130732181),(62,1121515067961434293),(63,55617340025842873998188680),(67,1121514519011066025),(68,8376949634211537309488239060926518),(69,68008866511834724789567636),(73,93696436745360302324047897),(74,26297014565956549695709207),(78,1711436583582261277),(80,118211795427476),(81,873787398823288983),(82,69822624248208382976475305),(83,4706051406344565178882789412642967),(87,873798943896756375),(88,968380583385489559),(89,1121524965579645097),(91,878301993499820183),(92,963859941059395735),(95,136903694680233),(98,10256777031044749778965),(99,136904701305013),(100,70126220951325229083672742),(102,572023680311025726),(103,2072825),(104,9187446939737646112917),(105,4612172440176251281444),(106,71939609554649681814216854),(107,131407546245311),(111,557138306830746684840423358600),(112,129208120172745),(113,68009493773203471215173785),(115,75263897371723026096529561),(116,8633648252375605715035),(117,27505866598602031528951835),(118,92369178271801),(121,886463599383047497444481114147),(122,64986920942716722231877780),(124,5111709495288304268119366645833878),(125,8707903644818099069097),(126,8560329694978141315230),(128,873801142920011931),(129,100067638968377),(131,136904634491092),(132,140204444147887),(133,981891931754954907),(135,1148547663124029642),(138,450660953870338235794618556469),(141,38387453520385336597471305),(149,103371201321353812506771583),(152,123157987205275),(157,11437233557518980227103),(159,113945723074663232500588585),(160,5152313940969350606445128260706462),(166,76169337240741745947525269),(167,77380034168494073174573224),(169,119857237680279),(175,12986944728738532925465),(176,1071983718196240553),(180,17114833131),(189,10994736877532027912235),(190,118211795853513),(191,130869835760325128897200163),(193,11476992165),(194,75264155626140057963143320),(195,1860045475479511093),(196,100067035119783),(197,4464593998832300646453),(200,71032730672951778725888163),(202,15237474504785585840163),(203,881445952768691939758376714258),(205,1540282755446284355),(209,544982289659535380),(212,9445872505653202575528),(214,8671010170416655884454),(224,126034132639500296744484900),(226,846779546430947482),(232,1148518522038804630),(233,127558852403363),(243,520009945263184042463282894520155323465752),(246,1044962120431878302),(250,1121524964371390617),(252,563009331613106212),(255,14094924830806597451855),(257,544989437089210418),(260,8560118007651766681736),(262,129208187412519),(266,6369414459848786694579663816376346),(269,633897239760679940965130379422),(270,6510338135),(271,1062978718501462174),(273,139104932552885),(274,1697985717413249149),(280,1711466822836781115),(281,631424683563845672661119426712),(282,1062978718233223331),(283,495230421176478425357144719410),(284,102761830983068566870712357),(286,7220780480840172506160538285522972),(288,97318457401512),(291,1860088912765796434),(292,4706053882527096574484179785580697),(294,9445804950007913496744),(298,15237848373378008539218),(299,31243054231885711940260636898297901523169381171228),(300,91889283015429224472543240),(301,115463336817676664395079716),(302,128108541468858),(303,1400721750908461150),(304,2089050),(305,4464594001031323910194),(309,118761551634627),(310,1121524964774281385),(312,633895426335066047969211515055),(314,136903627710659),(316,1035932929870856359),(318,9445881510651823202479),(319,1121514519010934953),(320,1720444884026253351),(322,855784546662342809),(323,108208048302449044889624679),(333,188573156950054),(338,69792218600117498280602912813688258612),(339,1058470169394167970),(341,7896035226495579611288),(342,140203773485214),(344,139651869827254),(345,1121514519010910377),(348,15385147566257502584885),(349,563016481055899684),(351,103366958029716177233043481),(353,17114800353),(357,563016477834674229),(358,1139527817472065737),(359,13355929156956256428111),(360,117661972283475),(361,8560329690030137589928),(363,129208119943349),(364,4746613746044311103971647099125819),(365,70124671222156655263391880),(372,1067454278904684692),(375,12544740816812556042293),(376,113945058969358581625307191),(381,767587508751158529750236323878),(383,4685936919366223913033),(384,9445854480805976768664),(387,1144051210053648565),(397,17114603707),(399,100066833662009),(401,100063678767129),(402,9445881510651823202472),(405,9445804951658791977133),(406,29017651170518961221894172),(416,1121523864859648153),(418,338959789466915542880078902795948510199972),(419,824256599485063327),(425,544964695325745172),(430,777511577262194832877031866391),(431,1531292598487629901),(434,633900564048384415521494581411),(439,76169337240741745947508885),(451,1144037462735388731),(452,113945944534676807986372693),(453,69291181876639309593403442878082670674),(458,2804179850670448672796),(459,6247289200000490015721345511735332),(461,136904298897577),(468,105015642677306),(469,77379738971038850412503234),(471,29017651170518961222033452),(473,6368941558291520307449680810426386),(480,9371999958216127406176),(484,31132865400360405863686182),(485,140204444532835),(486,569514685130579025731924459671),(487,9445746394417000415426),(489,8560329700476303515784),(490,1121514519010992287),(494,118789505945952442181124114),(497,229252805451826),(499,815249400968618132),(500,12027736557651680100423),(502,6862999512080477683768),(509,909835989534924979),(511,841837009003611811611706408985),(512,195717969240100),(513,572013783364026447),(514,136903493492920),(516,12544348966810664149065),(517,9187537021075908370600),(525,1121523315103834265),(526,117111613096084),(528,115461603215632674245828718),(529,1008923976355536948),(530,12618144951404268740681),(531,131405465510039),(533,463922444504686642),(535,8560329685081529950377),(537,572007186294161470),(539,119861130461267),(543,136903896236219),(546,986407079945773228),(549,7010605014608973611157),(550,574473699433001613256558190728),(552,117656267776091),(553,4686036004055584063548),(554,103916332425365),(555,812117682868901088191500763144),(556,8781695141207319560345),(558,106663500767381),(559,1121520016569065653),(561,855786745483468827),(562,1261658),(563,7010586999661312336025),(564,75264118741675603815481496),(565,8781713147908308115632),(566,118781573954090989240541253),(567,1144037463138140328),(568,338959788777231903547399402286945432952902),(569,131407344656581),(570,70126220906305177406480579),(572,92365889396775),(578,8560329699926010437783),(580,1486237360290619461),(582,382843905034723349),(584,544987237797503046),(589,1062977067220328529),(593,569518311907961300728798699603),(594,69823841733316148160954516),(597,2576101250941131395784070798860322),(599,8518926508086080329871888023478324),(601,14094852773211485650975),(602,1040442026519478430),(605,218257487749171),(606,846779546229661850),(608,115758447536633894559694889),(610,139104932864213),(614,8781713157803979792557),(615,4077244706686494667585091468992662),(616,115457101611025164501631006),(617,14094370938635603140702),(618,75263491484806059574755481),(621,871612549930666696256699121741),(624,71335294344902343807885467),(626,77379960363497330633670832),(628,1044962122311262411),(633,36573142359167619555549221),(634,58487999441024156863161994154395009049),(635,569517102982141686099623952446),(636,534854476735732207151051325476),(640,8560118013149727498376),(653,14757800630218742456355),(655,14021128846213328314451),(656,127008023060633),(657,1540292101295194191),(663,9372081019710080008285),(666,959377234703098004),(672,1071984270166909123),(674,63145226128560052625094479424172425246),(682,7969961822627082723490),(692,8560329705973458854046),(700,63476924875601423528929895955445506079),(703,112162870960277),(704,4381527875232691437845193028894761),(705,77380403053824405249720472),(707,74961924220793590903931030),(719,8486466160787367313529),(720,58639580774394002482086038),(733,136904701288617),(738,13135613073079688339529),(739,129758144553130),(744,12618009843415447429151),(746,126037231872668458401022011),(750,1540281106178498585),(753,1603340848153141321),(755,29017724957496355705962526),(757,8519557858111722504271619231563800),(758,216059739791394),(766,140202833592495),(767,136904701649049),(768,1121499123834806441),(776,1878057675569782834),(779,15034138719),(787,8744675526429528965293),(792,1878059874324602930),(795,4665399905642033830090582174392375),(799,118761551470749),(802,129207314636983),(809,77380439974316556099584152),(810,1040455772025512107),(827,986405429537308824),(828,13909417047560463065175),(831,15385638499849041756219),(838,15503630499),(857,1794174),(858,76473229033234569377570969),(859,75264303209116339770114210),(861,4612176944325768675356),(866,12618009845614806229017),(875,954873082366435352),(878,1121523864859771033),(879,959367338091905177),(880,7017953911644213741138536682504218),(881,1747465382212231196),(882,968378385771700377),(883,4685954936513311203401),(884,8671014676765800259753),(885,633897239760711477158175252649),(886,71031291808899631072706723),(887,118210990170265),(888,963883583579685063),(891,38884584360820045912224699618899410969),(894,616565171889040525199353905304),(895,1148557008704381115),(896,8486524692189158899862),(898,1878137942200246325),(901,8560118012050081652872),(902,9187406393047214530718),(909,9445795942808658739368),(913,237501088940082),(916,127254089670637592743919671),(922,1544788553761218613),(923,56826302738912110654931017),(930,1062978718233084067),(937,12618144953603627343897),(939,64684246774956993242955861),(943,129208187412678),(949,129208120000695),(950,14020088499305101828141),(953,589330793994212950739091325096),(954,140203706294462),(960,1121523864859762841),(962,846820507485345317393741307986),(963,572017631923200022),(967,213859441066002),(968,138553498247259),(969,216058464321554),(970,26374594578),(971,218257487577106),(972,7859159740101682217113),(973,220457182003228),(974,224855362748446),(975,563016479982395465),(976,1053968765165486118),(977,1013420430365892761),(978,4464535452037144838166),(979,616559127186074408215764787325),(980,227055728476210),(982,65289410674559257953902742),(983,14362042451),(984,27203708975719462916685852),(985,1039908021006678172207969394741),(986,217708402933788),(987,220457316237342),(988,222656205258780),(989,14497275975),(990,213860246470686),(991,3416427),(992,217708537167902),(993,233103042428978),(994,231453774987314),(995,1153061707440644309),(996,3219733),(997,3252501),(998,633896635297770132551031423144),(999,3186967),(1000,9187325324955051434132),(1001,3252503),(1003,13624737989),(1004,3514649),(1005,3186971),(1007,7158165462447820128407),(1009,235302065684530),(1010,98966449619093),(1011,104575662488404121520398365),(1012,15772115107),(1013,3514711),(1014,3514715),(1015,6863008520379243937848),(1016,8301940156211544694937),(1017,32039412254177979615526942),(1018,1040442578087477443),(1019,1058448729051619482),(1021,1153058408905482393),(1023,129208120066204),(1024,3481897),(1025,77077581330124838243049641),(1026,3186987),(1027,3219755),(1028,76775607935975732257636522),(1029,8633950029289935356063),(1031,351307712057147422),(1035,3416373),(1036,3449141),(1037,1540282755446251587),(1038,4464553463685130420277),(1039,3547445),(1040,1153058408234655928),(1042,3449143),(1043,7600905337914900496554),(1044,2576106206328102907657102144454681),(1045,3547447),(1046,1860056470931521615),(1047,3383611),(1048,3416379),(1049,959370087005331609),(1050,11363739314099469885459),(1051,14631469139),(1052,1153058409308397721),(1053,309507981736482249234144673822),(1054,2877975834164675854366),(1055,1121513418693976233),(1056,824258248953847956),(1057,3383643),(1058,3416411),(1059,3252549),(1061,3187015),(1062,38387342839920894340161609),(1063,3252551),(1064,117111142981787),(1065,16711950537),(1066,972894630520832153),(1067,7379454317789807525941),(1068,1914069978505052168),(1069,6198650977310227185684),(1070,3187019),(1071,3219787),(1072,127008827957397),(1073,208915598319661),(1074,1148557008972816567),(1076,15385706071992776360034),(1077,1860040527677186101),(1078,1071985916682657955),(1079,229254751731762),(1081,1531273906789957709),(1082,3449173),(1083,1153058408905498777),(1084,1878047777616207907),(1085,76773726363573865208463530),(1086,31133418937808200237916192),(1088,3449175),(1090,3219821),(1092,1603340847884378153),(1093,109964384485466),(1094,338959457099096598894094861594618643013781),(1095,13020618931),(1096,127008828514491),(1097,7932973754488771240105),(1098,11363577186163292930067),(1099,17181941941),(1103,3514721),(1104,12987079838376688607257),(1106,544994935116832809),(1107,3449189),(1108,544986138151632964),(1109,136904298897604),(1111,544996034964029478),(1113,572023680512303195),(1114,51512250320768887432064321741725777961),(1115,9187518984687434784937),(1116,63145469517478319091793045436412297246),(1117,1711496516295360637),(1119,855785096552456355),(1120,71032472549158379721228440),(1121,837768498012119080),(1123,963872586918969395),(1124,3187055),(1125,6789217068525479542932),(1128,767599599042507517036168462398),(1129,14094897809208430526495),(1130,3121495),(1131,2810213798991757603649317639480239631193276552),(1132,11363757331797856657449),(1133,563003835665784909),(1134,140754602614958),(1135,8781713157805590323373),(1138,563016481123303480),(1139,210015244501039),(1143,69823066997088299727077529),(1144,11946778787),(1146,563016481123041336),(1147,1860040527677186083),(1149,17181958327),(1152,968382784556253339),(1153,69293758047160790948467864244087668764),(1156,1121514518205628585),(1158,4612231001816760426552),(1163,8523301090044801261718),(1166,1121522765750771865),(1168,136903694672041),(1170,117110270533718),(1171,227054654545955),(1175,37782732329135543350272032),(1178,9187446939738250338466),(1180,75263639117312591165358229),(1181,140754468577468),(1182,118210990366873),(1184,138553095626845),(1185,6247190154822971281194417232568344),(1188,41376562260077937493347080601215369367),(1191,136904701649109),(1193,945824576877142495766067462174),(1197,15772082339),(1198,1720444882952380439),(1205,633897239760679940965130559663),(1209,64382458077957500022702242),(1216,8523355129941660680360),(1217,6896328777757587974243245244186668),(1218,13208440770560141156425),(1220,139103993036956),(1222,115463853326546462927396895),(1234,572007186294095894),(1235,563016479579480093),(1236,108207347366707195227783264),(1239,563016480385122333),(1246,8560329699924936827033),(1249,1878069770197835800),(1253,572017632728301606),(1256,1121525514261569719),(1257,1711436583984865309),(1258,15385025955321453404199),(1259,58639654561374146215035033),(1260,38388006922686654344241193),(1261,17181958331),(1264,7859159752747676745881),(1268,129208187412646),(1271,9187491959240977088676),(1272,109958075703367),(1275,1612345298024710191),(1277,1121524964371144758),(1278,98964167139383),(1279,1878069771271315497),(1280,65289853477496115269173400),(1281,70126220825224439517225110),(1282,129208119943351),(1283,65894352938469621177688137),(1284,579425455088565553939249291289),(1285,1071986469458452675),(1286,4464553468634677575730),(1287,13208440770560141221967),(1288,4612231004014105788445),(1289,215509513912350),(1290,762646328392327404826745282610),(1291,31132717844420014532444178),(1292,196823789396038),(1293,127008694264009),(1294,1720444884026351671),(1295,8670987646370668118211),(1296,119859452272791),(1297,2809977),(1298,195724143591522),(1299,3383607),(1300,129208119910569),(1301,208915598368813),(1302,762635143467024449317326225461),(1303,777464126407284140666438107162),(1304,12214247475),(1305,25692477869176789232009237),(1306,1035923583082487973),(1307,216059135492124),(1308,2878034374362090684444),(1309,8781708649255677542556),(1310,140754468823227),(1311,1042375135155454510495603130421),(1312,15772475570),(1313,233659576467559),(1314,93694961032856553415655449),(1315,3481957),(1316,881511234578519723293373120548),(1317,1121516717967073449),(1318,841856053016797543022994301010),(1319,3481959),(1320,9445804951658791968973),(1321,14353107174850726387733),(1322,16980385980),(1323,2039932),(1324,138552692940891),(1325,17114833103),(1326,4612231013362437939256),(1327,140201558532283),(1328,9445872488058130366619),(1329,123156108083349),(1330,14020669548871533035612),(1331,1630363545428901930),(1332,314474551788383930695167729708),(1334,1630371791967707210),(1335,129208120066218),(1336,896339318498755681022972084266),(1337,136903627808918),(1338,136903627808916),(1340,126034501655466357584994332),(1341,1603335349118509092),(1342,3383655),(1344,127008090284227),(1346,136904701649112),(1347,1121496924677259414),(1348,4464382312605236477972),(1349,179775386009630),(1350,38387453335714659312222246),(1351,1720444883556589615),(1353,1058449279075770522),(1356,195719982514212),(1358,1711436584387829820),(1360,9445804952206936760491),(1361,544996034964373574),(1362,3383679),(1363,563009333156814868),(1366,3416405),(1367,15772180658),(1368,8781695141208057520291),(1370,11363577185613537116185),(1373,29622077164319029198209049),(1374,1040432131384615062),(1375,25703686200),(1377,27918278712),(1379,544968543952085028),(1380,123709488275606),(1381,1720444883154198590),(1383,77379960363497880456364200),(1384,1121523864994226360),(1385,229256563753020),(1386,3416445),(1388,563016480049299512),(1389,127008023011478),(1391,126951526295940548000292908),(1392,118761551667395),(1393,129207314800794),(1394,1121500773102297238),(1398,855787295844245658),(1400,210015244378174),(1401,123153825914971),(1403,3449209),(1404,118761551667401),(1406,140754200223945),(1407,16980484252),(1408,3416421),(1410,572023680512278584),(1412,14698373279),(1413,1153058408301519029),(1415,12987070831177568575520),(1416,113262516822174),(1418,1058472921193439433),(1420,1720444883154165822),(1421,8781695141208057634985),(1422,196819494158374),(1423,196819964190790),(1425,1711436584387567645),(1426,3615976216347537866802),(1429,1720444883556876367),(1430,11363446581224343371796),(1431,102767992727026588422127636),(1433,11585118262331840045082),(1435,4827783002772374940580312335630494),(1437,3383639),(1439,38387195238940658578825278),(1440,17114800363),(1443,14093884482798926389303),(1444,6287821831861036892734946334359582),(1445,1044962122311327951),(1446,131400163336254),(1447,3481929),(1449,69827109306430),(1450,3407993),(1451,3121273),(1452,544982289659494420),(1456,13135613054937746448420),(1458,118211527385238),(1461,15772065955),(1463,4095654622004349616158),(1465,3984960641266122113097),(1466,68727597793372),(1468,881451695461622613919794446364),(1471,4464548965035050205204),(1472,208915598762076),(1473,12618036868861838114889),(1474,66527702040644),(1475,1603340847549161545),(1477,314464578630037007611051024409),(1478,213310356422684),(1479,8781690634857973596329),(1480,136904701567177),(1481,7343049350197241128486661276581930),(1482,11437526295343385714710),(1491,16980476129),(1492,213860850753570),(1494,136904768757944),(1495,1612358492768493606),(1496,1121499673590669476),(1497,1035896640953155644),(1500,1612358492768493638),(1501,1053968769662468258),(1503,4464382312605236363284),(1505,107603031922717144818294820),(1506,195720250826797),(1507,1044962120432017571),(1510,66527702040612),(1511,752167665607172152),(1512,1531274456680013844),(1514,117111478722713),(1515,9187320822454331687062),(1516,210019539738718),(1517,127006613659811),(1518,1612420071593664610),(1519,1531274456680013892),(1521,1531277205727518793),(1523,12617996332616565317657),(1524,195719647174733),(1525,139650460467263),(1526,1053954476615459010),(1527,3800452668132514504777),(1528,15705358435),(1530,1612349146650828835),(1532,206716306645045),(1533,3449191),(1534,1585320401457225797),(1536,4058747620859293614118),(1539,1008925078082298014),(1540,1153058408234393753),(1541,72241988714110318246510746),(1542,1603340847884443689),(1544,15237506057474258165830),(1550,4686036005155095937084),(1551,1540314091997552710),(1552,1540340484101881943),(1553,120408604082325),(1555,124835942883499305475727394),(1556,15168102581),(1557,15385147558010427162674),(1559,108211478923908318638039113),(1560,74961665921339462379929781),(1561,12618036865013211799574),(1562,1612349146651091017),(1564,17181958375),(1565,17114833127),(1566,10182981076687983411221),(1568,140754603040999),(1570,1891580569482674205),(1571,127008023158985),(1572,12544686773617027620917),(1574,15168135351),(1575,1612380482732572742),(1578,11363464597822077575204),(1579,23576045938027306682605586),(1580,3615985224646304251954),(1581,139104127262869),(1582,128656686538949),(1583,118210789105823),(1585,102266795630643),(1586,140201558532279),(1587,851282596235452572),(1589,1531274456948449353),(1590,1153058408301518872),(1598,140754199945385),(1599,1851443),(1601,123709085302942),(1602,140204444549336),(1603,118761685704857),(1604,112712626946228),(1606,1720444882482815007),(1607,4464575988282216226838),(1608,123709488029849),(1609,1720475121737383995),(1613,196819964190758),(1614,873798943896707223),(1618,1720444883825385566),(1619,14093884488297558581339),(1620,140203505017022),(1621,138552223965364),(1623,1711436585126076507),(1624,1071985919098577069),(1628,1153058407294771353),(1630,71335294344894647226482863),(1631,28412966809694825110355993),(1634,534984030597854537199767975508529161715771),(1635,1540300897656692806),(1636,9187464955237546492056),(1637,11437553315291949621270),(1638,1720444883153936415),(1639,1720444883153903647),(1640,11437481256048577101871),(1641,986405429872984244),(1643,1711436584387518493),(1644,71637488735172821102379162),(1645,15385147538217070002205),(1647,15906726044),(1648,123707340300374),(1650,6161757490262521077810),(1653,8523251548799699968169),(1655,140754200355000),(1656,1720444882952609847),(1657,195720318378052),(1660,195728774242340),(1662,1720475121737252923),(1664,1720477324451766366),(1666,1071983720075436230),(1667,71939757146614470708412578),(1668,1071985919098699932),(1669,1071985916481134748),(1671,89464975092337560468619289),(1673,819747501359702073),(1674,12617996332615760011289),(1678,1144037465285902431),(1679,16980475965),(1681,98967321780281),(1682,15386354526009097076770),(1683,1540282755714834454),(1685,1603350193733214249),(1686,57491017589530227767376192838092308498),(1688,2988723862498156314652),(1690,16980385973),(1691,11363739317399145783337),(1692,9298212978621948969053),(1693,1540282755446382662),(1694,1022421581367271574),(1695,38386272807148185243189276),(1696,8265123247402617921620),(1700,126458065084500),(1702,1531277205324841037),(1703,213860716535842),(1704,11363577187812761837597),(1705,12544222869319833788441),(1709,2804103275731411501080),(1711,153387106943006),(1712,445897599628140562),(1714,1270046982970499095),(1715,1878054926186668085),(1716,27506124907062259125338139),(1717,986407079945601176),(1718,7932955736791659724953),(1720,12986944728738533318729),(1721,31132717844412317951049746),(1724,118211795673241),(1725,1032507282617020698194937790500),(1727,1720444882952609823),(1730,17181941995),(1731,218259165700130),(1732,67707815720608279433494664),(1733,4575283480918569091100),(1734,1878059875398467634),(1736,14227824723),(1737,1878117599423455282),(1738,136343267483689),(1739,136902687924377),(1740,6198790603742216781847),(1741,1540282755446382614),(1746,1603340846676647972),(1749,8560118008751278309512),(1750,421968579764885573702909716409178833223698),(1752,70729171052474814881349786),(1754,164712784203381060304669810682378391371804),(1756,119861129764959),(1757,1040449724778659998),(1758,196825936937063),(1759,1040449723100807318),(1762,125736255201669285199405106),(1763,102266125508775),(1765,12618144956902162472982),(1768,1342130966160039973),(1770,1531274456545533971),(1771,1540282755445858323),(1773,1765480878152605755),(1774,810733705035440277),(1781,1720444883556851791),(1782,155585995964444),(1785,11437233557518980341782),(1786,846835010684043062270151082008),(1787,1765463285496799278),(1788,17114685665),(1793,100065961246871),(1795,1121500773102297254),(1796,1603350193397997645),(1797,229253677752355),(1801,103366958043226976517808153),(1803,14093884488297558581335),(1804,139101912670389),(1805,31133049908326391303356434),(1806,138554371817629),(1807,7859159753297432559769),(1810,123709488275604),(1812,3136257265096450080786),(1813,1711496516294647893),(1814,1612347497383387183),(1815,1139541563380875466),(1818,1153058408301404313),(1820,26106159122),(1821,4464553468634811793458),(1822,1062978719843836079),(1823,115463853326510728799469615),(1824,68727597793340),(1826,14021056788617881100317),(1827,140204713033953),(1828,66527030820914),(1834,68727597662268),(1835,31133308234820810900430901),(1837,229256563843149),(1838,14021128846211247677481),(1839,115463853326510728799469599),(1840,104576178997238185388007450),(1841,1751970081485447198),(1842,3136320334183736295454),(1844,1044962120968724638),(1846,136351656124469),(1848,140754602647735),(1849,1144045709810909342),(1854,1531292598890307604),(1856,1711436583985127484),(1858,873797844385079445),(1859,1878054926387961875),(1860,968380583385440407),(1861,69520023853916902279889046),(1862,140203705983159),(1864,210015244001311),(1865,4649079464412796272670),(1866,1013428126947401881),(1867,1062978719844098255),(1869,1540284404982276118),(1870,17114833086),(1871,1720444882751512638),(1872,213307940339721),(1873,1540300897656692758),(1874,1720444883825385534),(1876,1720444883556819023),(1877,1720444882751307807),(1878,1711436583984922653),(1879,1540284404982276166),(1880,12618036870511374032969),(1881,1071983720075288745),(1882,117658147291287),(1883,1062978720179380399),(1884,4746613749671752969906445811007544),(1886,1387139475112747028),(1888,574474002033287802400930152614),(1889,3992318001811002084079546990054010034137038866),(1891,75262569062031781549850772),(1894,1720444884026613847),(1895,130305551278274),(1896,8781708652003919814830),(1897,58488567355925535639224927048329166878),(1899,127008761045161),(1900,140752589594825),(1902,572023679639838805),(1903,7859159754946901352601),(1904,136903627808964),(1909,13020651699),(1910,63477574189989474574855168833714978882),(1913,112162871140533),(1914,9371999958213174616116),(1915,855786745484361755),(1916,140754199961769),(1917,12148170806),(1918,23576045938032805247467550),(1920,118761551470745),(1921,15168135349),(1923,130307363242181),(1924,124808261599429),(1925,123709488275654),(1928,1711436585126027349),(1929,1711436585126027341),(1930,208915598680141),(1931,14646948997100780822546),(1932,195721459228708),(1934,66527030706212),(1936,1035952722691031239),(1938,15772377283),(1939,1720444883556614191),(1941,92367097372727),(1943,1711436583582212125),(1944,12617996332616565383199),(1946,12618144960200965808201),(1947,126457461932231),(1949,57430765657770610801311909),(1950,828761849184362533),(1951,15385413319322950934635),(1952,1013428677374091417),(1955,878300893853974677),(1956,229255422951492),(1957,55617340021346421800476822),(1959,1720571878760570927),(1960,188572821504050),(1961,11437233557519181594646),(1963,7859159751647963676825),(1964,103912238424172),(1965,8781713157805590405283),(1966,756674562896650293),(1968,139104060137653),(1972,1720444883556900943),(1974,4612231013362437890104),(1975,810737553594581141),(1976,968374537346662553),(1978,1148520721666203814),(1981,12987079853770187432016),(1982,11437553315291949621286),(1984,11437247068867953737750),(1986,1148549312122708151),(1988,12544200348022960726045),(1989,118761685704863),(1994,1049463522445557957),(1999,1071985917353828522),(2000,195720318345284),(2003,102265051635863),(2005,102266796671027),(2006,37782916801080429493313591),(2007,140204444295321),(2009,8670956120623252308167),(2010,8376949635118416150647697652203550),(2011,115465033918148490453106719),(2014,93095110340545198871167012),(2015,8781695141208057634991),(2016,846827760376045096232773410898),(2017,136904298913990),(2018,70126220762172394527023240),(2020,11437553315291882373142),(2021,123159329726664),(2023,77380034150473625606095024),(2026,8634112153374935605300),(2027,118211795869897),(2028,75263639117307093741633704),(2030,963877533245440151),(2031,64685132308770366667554967),(2034,119860459299015),(2040,1013427027838517396),(2041,4686017980310755983416),(2042,136904298913993),(2043,17114800315),(2044,130306423758996),(2045,17114800359),(2049,127007486189734),(2050,107605761603952953134563373),(2053,31132976175410885589000222),(2056,16040943774),(2057,115457101723629448165965854),(2058,16980385979),(2059,614082641722238621718240624804),(2060,17114833083),(2062,139101912670395),(2065,140204444393673),(2066,100065759666233),(2067,1121513418693992617),(2068,140204712927422),(2069,136903627808966),(2070,136901614297225),(2071,129207314636972),(2072,136902688047257),(2074,8523224525002509721750),(2077,8781713156155114905769),(2078,123709353566356),(2079,963885232645791938),(2080,1878069771338784859),(2084,8523364136590219919510),(2085,1040435979809628329),(2086,22971509232241996432949276),(2087,16040911006),(2088,14094370921041806483550),(2090,8781690634858913095846),(2096,9408668240539762811033),(2097,117111142949015),(2098,7010587006258986164374),(2101,17114833077),(2102,118211795656857),(2104,616563659809334222686961025174),(2105,12544767872495180750916),(2106,64382531563124441716531250),(2108,1765453939111059511),(2112,842270998262964375),(2114,855786745887121574),(2116,1148557009912422581),(2117,1711491017931202668),(2122,1040448624059105429),(2123,8486511197879192567903),(2126,8634112146777865699383),(2127,1612349146919657510),(2129,139651869827258),(2130,124830224987388032318431294),(2132,15168192699),(2137,206720401080441),(2138,140204444131497),(2140,138552223965370),(2141,15503679651),(2142,4706088545755149215797724698714265),(2143,70730646769483812617314389),(2145,102265185853589),(2146,136351657132089),(2147,986394983572717723),(2148,228706942173246),(2149,1720503715952058430),(2150,6936791021115222990996),(2151,9187406390848056967318),(2152,963883583378350277),(2153,128658296529007),(2154,968380584794800279),(2155,959373385405841557),(2156,68010010412641923806544030),(2158,828762948898160788),(2169,129207314636962),(2170,120409543893154),(2172,918837140468826260),(2174,8781505963632006348969),(2177,66527702114372),(2178,7158138430403755819156),(2179,8560194574343392796825),(2181,7158196988744320671892),(2183,100066833408057),(2185,574474001110883039772300050585),(2187,115461787773155301506318398),(2188,13020602547),(2192,8781587038872203018398),(2193,8707921672961711890605),(2196,1121524414011711682),(2197,208922913775708),(2201,9297996782744386895935),(2202,57430839444746905236766875),(2204,972894630520987810),(2205,986394981894971547),(2206,114857251076368393546211388),(2207,4827797864399965168033296104538263),(2209,1062978719843958959),(2210,7859231816388424515733),(2211,1720498217320177774),(2214,4686017990756787740728),(2216,1878054926186668087),(2219,846820508001989285834708910162),(2220,8264825944947636494359),(2222,846820506968440130827731935290),(2223,846777347407683748),(2224,8265105217605241397306),(2225,118761551274137),(2228,106663500800151),(2230,123709353795737),(2231,7010587004609114611861),(2235,102266662002749),(2236,1711470125062791260),(2241,1058463023441027221),(2242,6789217068525479567508),(2244,113811936993429),(2247,569511057762752311693304676501),(2248,14094366441085773463679),(2254,127008291438779),(2255,15704498285),(2256,1053911040402096184),(2257,1720503715952058462),(2259,1053968765165707358),(2265,1720503709039648862),(2267,136903493329049),(2283,1612358492499599401),(2285,8265096218102433816648),(2288,71637525696215513090637978),(2291,1720477324451766382),(2293,8634112156673470488634),(2295,1603350194001715241),(2298,140752589611209),(2299,10805797016),(2301,940872212810556547104778911772),(2305,16980467937),(2306,1884259),(2308,227064586846258),(2309,14316384837781590286364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c44828e911ab5 0x40c44c7840900e2 0x354c1778cd70672 0x21c42e6850b0042) (w 0x14743a7823f1132 0x16e44d088f30e96 0xccc5264071932e 0xe14038894b0177)) (q (w 0xaa443888f30e9e 0xbac2dc897900ce 0x26842e6850b0042 0xa8405d4071932e) (w 0x23cc3a79179070a 0x844cb85b910e2 0x3ed430987928177 0x284c3d4867507d6))) (q (q (w 0x164c26c80ef06b6 0x1d944738ccd0b22 0x2ec55288430ed2 0x142c2e68071069a) (w 0x1c64cb89a10b72 0xc1c4bc8a4b070d 0x1c44ca8107087e 0x39c2010c0210a3a)) (q (w 0x42446e40718efe 0x2ee010877f0042 0x1d5a077cffb0041 0x185c05d89970b72) (w 0x22540378ec28213 0x207c438840f0ba2 0x1ff443f88b1148e 0x1c8c3d48b25085a)))) (q (q (q (w 0x395c0cf886f0f86 0x1be147842b0c0e 0x255c7d78bef1299 0x258c18c806e824f) (w 0x142c4c78cb91262 0x26643bf8015132a 0x1bc5f7899880df 0x844cb85b9024e)) (q (w 0x42405d80ef0c2e 0x37546b0406f9326 0x3eac11b41099a76 0x255c3bf8ff715fa) (w 0x265428589970b72 0x3bc05d8021002a 0x3ebc4c7406f80de 0x1ea44388c6b122a))) (q (q (w 0x142c4cb85b91576 0x49e0108015132a 0xf2c0938ff718c5 0x1bc07780bb0042) (w 0x49e05d896280df 0x2fc48cf8fad0095 0x265428589970b72 0x25e407780bb002a)) (q (w 0xf2209cc0211fee 0x24c44cc850b0376 0xc7c3b883b1024e 0x30244bc81390daa) (w 0x2ec00a89951fee 0x1bc85a877f01de 0x2d044f341278042 0x265c2dc89ab140e))))) (q (q (q (q (w 0x3bc0108127002a 0x6be5a080208273 0x65a0ddcff70041 0x38245e88dd70fce) (w 0x21c43f587ed1266 0x1ea43f184291146 0xb6414b8c590856 0x7968cf850b0b72)) (q (w 0x12c0f281bb12f1 0x4e40d78bf1233e 0x42d400a8995132e 0x3bc30b802100de) (w 0x2452025c1270176 0x2d044c989631412 0x544ca850b12f2 0x185c7d780ef0176))) (q (q (w 0x843bf804b15fa 0x86010877f13b6 0x77c13c827b10d9 0x214c010404b83ba) (w 0x264c5c5896280df 0x2ee4a589150b5e 0x842b1878b0601 0xd0c32b8bac81df)) (q (w 0x2ec4ca810704da 0x8416189a101de 0x38d485f40ef8a3a 0xb0c4d0878b0bfe) (w 0x3be01080ef0afa 0x263c47c840d147d 0x142c2d781150e9e 0x41c4cc89950c0e)))) (q (q (q (w 0x26842be85ff1c6a 0x252c037851d0586 0x40fa08ac0210f16 0x1d7c1a186eb1e4a) (w 0x186432b8cef0da6 0x158c05d8995020e 0x3bc3c581150602 0x147401082c31342)) (q (w 0x3ecc53740bb80de 0x27a43af832b1b8e 0x21da077c6190da6 0x45605d80210f16) (w 0x2532093c51d1459 0x229c40c81270bc6 0x467c75c823111f2 0x25e42b1831701de))) (q (q (w 0x10fc542865719de 0x454037851d020e 0x2ec010878b1df2 0x142c037885681df) (w 0x1e2c77c8115132a 0x252c07780bb0042 0x39605480e48177 0x90438b40ef82ca)) (q (w 0x281c4f341158d2a 0x49e8cf898f16e6 0x1ac49981971355 0x101c207840d00c6) (w 0x229c43a85270dae 0x14747888aa711f2 0x38a209cc5af0a16 0x1ac3e289650532)))))) (q (q (q (q (q (w 0x189420686ab00c6 0x21d429485270dae 0x16bc285806f0a3a 0x481439b4197932a) (w 0x3a041c2850b131e 0x1fec39d819711f2 0x1e2c28e8107132a 0x8405d805d00de)) (q (w 0x21c459d812a832f 0x26844c7840d20e6 0x41c4ca85af0ff6 0x174037878b0a3a) (w 0x4ae01082c30176 0xccc86780b900a1 0x31f428e812b0542 0x8405d878b0ff6))) (q (q (w 0x154a05cc0350072 0x158c5858fc3079a 0x1e2c3fd806f0172 0xe405d802100ba) (w 0x1e2c2fc40b9806a 0x1b3451c41af8042 0x479c1c78af10d52 0x1dc4bc8beb1332)) (q (w 0x3a048958385047e 0x268447c89071e22 0x16bc3c587fb18fa 0xb0c28e8107132a) (w 0x1de05d802100ba 0x142c4b186070e51 0x147408389950b5e 0x1b3c05d802100ba)))) (q (q (q (w 0x1dc3e0879d119e 0x26620ddd19f0cda 0xb0c4d081bb0d9a 0x479c05d802100ba) (w 0xb0c5f589a115e2 0x175448241bb8042 0x467c37e89790376 0x142c3c587fb18fa)) (q (w 0x147408389950b5e 0x6ee05d802100ba 0xffa0eec2971b89 0x24b44b789271a56) (w 0x263c0ee850b1222 0x31f4037897917d6 0x21d43a083170ff6 0x6ec7888ad511e6))) (q (q (w 0x4dc0958077114e 0x140c05c84ff0076 0x26543c58b0b035e 0x147405d805d020e) (w 0x263a0eec0210586 0x77437e8bf1170e 0x4ac03b88a70376 0x140c27f803b026e)) (q (w 0x1743fd8b0b035e 0x2ec010878b18fa 0x108203bc0b900de 0x2cbc35f8871154a) (w 0x43e4145805f0e26 0x3bcc43d81830442 0x142c63e851d1342 0xac567412b8546))))) (q (q (q (q (w 0x4ac5f584f6835f 0x4e434e8197035e 0x31f40378747024e 0x16bc285878b0ff6) (w 0x158c28e8107132a 0x8416180bb00ba 0x2a1c1b2805080df 0x27bc1508333146a)) (q (w 0x147403b856300de 0x1e2c3fd8c7d00ba 0x8605c80210176 0x1464828f3f1335) (w 0x187430d8e850949 0x1be27486f080bb 0xf3a03bc0211321 0xaa4557878b0ade))) (q (q (w 0x2ee1cd80768173 0xc644ec83910b01 0x258c05d8931024f 0x26844cc80770ade) (w 0x107c78540bb8586 0x29f461a863d1326 0x24c43038c0d1146 0x1e2c77c8853131e)) (q (w 0x7bc4c2880e8257 0xee41dd87fd1162 0x1aac05c89790e0a 0x181c16189a1233e) (w 0x443a08317033e 0x263c498856f18da 0x4e63c58ef910a6 0x34c4cd80b922ed)))) (q (q (q (w 0xad409c812b0d82 0x67c42982c31342 0x1d0418b8ef91262 0x2cca069c56f0f16) (w 0x20bc3d481b71ad2 0x20540f5898523ae 0xa4446c87fd1162 0x2e44ca89790e0a)) (q (w 0xb0c4d082b51182 0x67c303887710a6 0x15bc3c58741062e 0x2ee43dd89928173) (w 0x1b044518a7d186a 0x34c05c899b19f2 0x24c44c7819f0022 0x1e2c77c885318da))) (q (q (w 0x26844cc80770ade 0x22e205cc0bb0586 0x23cc44c83bf10c6 0x10a403a86cd1052) (w 0x181c30b89930236 0x268415a8103010e 0x26443328341122a 0xa3c4cb898f0042)) (q (w 0x2e4490899912c6 0x28e205dc665190a 0x285448383911656 0x205444081bf077e) (w 0x1d415f8cbf1052 0x11a430b89930852 0xa3c05d85bd0b7e 0x248448a810312c6))))))) (q (q (q (q (q (q (w 0x199464283411342 0x266405c8997056a 0x1d64c780211322 0x24c401081271321) (w 0xa1a05dc9991342 0x264c4ff80d39162 0x19144cd86c10236 0x2ec4b18c4d0c0a)) (q (w 0x24c40108991132e 0x26840038979131e 0x49e03a80b91332 0x35e4371804d1229) (w 0x227c4c98393195e 0xbfc08d8c1d15aa 0x258c0dc89051216 0x1e84653860f0d82))) (q (q (w 0x844c8899b213a 0x265c2e689991262 0xaa435b404d8172 0x264405d87e912c6) (w 0x265c4a0804d0042 0x25e44c78127132a 0x2e43a389a1000e 0x475c769400780ea)) (q (w 0x293c44e876d0e9e 0x220c440813d15aa 0x3ac44978b3f10fe 0x173400389930a22) (w 0x268409389951282 0x266405c89970e8e 0x1e03a8931131e 0x258c148807112f1)))) (q (q (q (w 0x14442148e5718b2 0x181c00a89951326 0x3fdc4bc404d9332 0x33e4456881f11b2) (w 0x1d0418b819f1682 0x1d449880070efe 0x185c026898e800f 0x2644003855d0172)) (q (w 0x241c4a9404d8042 0x21fc440815d0e0a 0x24bc31b8b3f0806 0x265c15a85111d62) (w 0x15dc48a898f1332 0x1c2ae89930c2e 0x268405c80211322 0x145462c4075809a))) (q (q (w 0x32fc2158639142e 0x258c081828f1cbe 0x32943b2899b0c8a 0x220441589071656) (w 0x24544cc82b5110e 0x1914426899a8237 0xafc5c189630e3a 0x185c2bb89150236)) (q (w 0x1c2ae89930852 0x263c4cc80211322 0x265c03a89951342 0x341a08dc04d0172) (w 0x22fc187888f0942 0xcdc1d886bf0a02 0x1da48a391a3011a 0x21fc482854d1a02))))) (q (q (q (q (w 0x25e41c387050cca 0x268403a89950236 0x185c4c98429009a 0x1c2bb855d0036) (w 0x264405c82b5131e 0x3402003c9990042 0xe1c3828921120a 0x1364d082b5069a)) (q (w 0x21fc7a9863b1a29 0x482a03ac0971046 0x1d456a8cd71e2a 0x239c3b28ccf0f7a) (w 0x24544b1821d1656 0x145450b40759b2e 0x24c7a98be71c26 0x1d448388251102))) (q (q (w 0x365c48a80970856 0x2ec4b1828f043a 0x265c202831712c6 0x15cc81189991342) (w 0x2e40108991000e 0x2284044889880eb 0x19144ca89410a22 0x1da4652883d1336)) (q (w 0x8744cc8b2b11ce 0x13d208dc2eb12f2 0x1a48eb8a0f1e2a 0x2fec56a889f1a56) (w 0x241448588a71032 0x181c0cf811b120e 0x248419c8931122a 0x265c10e804d00ea)))) (q (q (q (w 0x26644d08573089e 0x1c8118405062e 0x844c887470172 0x1d66b58940809b) (w 0x1d48958ad501a5 0xad419c89d11336 0x1d1c2028573132e 0x844c890231342)) (q (w 0x329c66489948237 0x44ac4d088f3154a 0x844c882b51336 0x4ae1b78536824f) (w 0xe1425e91690aa5 0x371401d8ad50e9e 0x4ac1d882b107aa 0x1e9c77581270fd2))) (q (q (w 0x26844cb834304ea 0x1d1c8118405062e 0x15cc08d8963051e 0x49e15a80211322) (w 0x46c4b190230175 0x1344c980b91332 0x844c880070ae6 0x365c03a81268177)) (q (w 0x15cc02689930176 0x265c4c88999000e 0x2e415a80210e8e 0x3da436389e6809b) (w 0x2ee4fd810680eb 0x227c4708aa511a5 0x16b42c8410791d6 0x2a042aa411b8902)))))) (q (q (q (q (q (w 0x158421d8659178e 0x4e61508a40824f 0x227447c89070549 0x2c744fb8efc82bb) (w 0x446415341978c0e 0x2bdc08385ea835f 0xec02480de8377 0x5c10291130392)) (q (w 0x14dc20b91448393 0x1b4c38a41dd8a66 0x7961858ec083bf 0xe020f5ccd31a39) (w 0x23420f7c7e50afe 0x23cc4128aa50ed2 0xabc0c841fd91f2 0x20b44868a388323))) (q (q (w 0x1e92102c72f11c2 0x86604d82f70296 0x87674e8a5b18c9 0xdea118c77d1ce1) (w 0x7fc48142379442 0x16e472a42418c0e 0x9b657091388487 0x432213ac2f10e61)) (q (w 0x135c3d84279808a 0x19ec33e8615095a 0xa1e1478e3e84f7 0x332c049808f142d) (w 0xa9628a886e8127 0xaa44138a210705 0xbc635a804885b3 0xd2a179c26b2271)))) (q (q (q (w 0xc9217fc04921ae 0x772183c5050f06 0x3a8422b41dd84d6 0x4b4004426b8f7a) (w 0x2b5451589028013 0x2a945918ccd1ed2 0x23a44708ad5149e 0x83c13d430b91c6)) (q (w 0x7b622181ec841f 0x9ee353838d11e9 0x23d42df823b04ad 0x1e4a12bc5d111ca) (w 0x24040e2403f807e 0x188430f869109ce 0xc961de8f268633 0x6b630c8ce50359))) (q (q (w 0x289c5ca808d0aad 0xc43b2432b91c2 0xa543cb40318bb2 0x1d741c290748683) (w 0xd965fe84108687 0x2c7a1ccc0832199 0x2d621e4c9f70da2 0x36b21e5c71d0c52)) (q (w 0x2bc414b80470002 0x43548248314808f 0x290430e861b1016 0xa921e6c2a9189a) (w 0x3d6a152ce1b052a 0x122433e43eb8c42 0x84e402885d0426 0x25fa178c2f10a6d))))) (q (q (q (q (w 0xc543e090d5199a 0x187430d85111b0e 0x1b1c327886f0e4a 0xec44cd86bf0c12) (w 0x173456588e70eca 0x28a40e7865b1342 0xffe4708aa511c6 0x26643658ddb12f1)) (q (w 0x100e2e68acb0eca 0x145c28c87931342 0x238490488e1154a 0x108656589a08813) (w 0x24c420483ff17d6 0x23845528199033e 0x24e429d43ff8e5e 0x1c9c1f984098a66))) (q (q (w 0x10ee21b9156885b 0x154a21fc077133d 0x16944cb4481a1aa 0x4f609e883c8913) (w 0x2e2252c0cf087d 0x2c2c05cc94b129e 0x12b63c584a50ade 0x34a26bca05233d)) (q (w 0x7b401d44e990d2 0x2b441e283c30606 0x15740958657094a 0x129432b87810552) (w 0x13de65789968607 0x16a44c9851100cd 0xc0c30b899700cf 0x13dc47982eb069a)))) (q (q (q (w 0x12b426b80c70e8e 0x4412063c9951342 0xaa4572830386d6 0x13ee27d84ec89af) (w 0x2bc38690110926 0x1f442248ef309ae 0x18848c1840b14ea 0x12941548aaf018e)) (q (w 0x12941998405189a 0xec43448382815f 0x41443b48727001e 0xaa455789a10c2e) (w 0x27447678ee08927 0x13dc4798aa50926 0x12b44ca869d19be 0x124e25282a9155e))) (q (q (w 0x1c547f284cd0515 0x404401d84fd08f6 0x40b409583c50786 0x101481385730f02) (w 0xaa455784192252 0x129405787470926 0xce481688d68257 0x129420285730cc6)) (q (w 0xe04029853a899b 0x13943e6824b0442 0x2abc19b873b0e72 0x92e25285330552) (w 0xa2433281ef0415 0x11740168e8b0442 0x12941548aaf00f6 0x92c2bb801b0a76)))))))) (q (q (q (q (q (q (q (w 0x31c09584cd0a66 0x124c6268621095a 0x4ae25280af0e8e 0x13ea0f7d0112241) (w 0xf1401d86910d1e 0x1f941b787f70702 0x15742bb84490a76 0x31341548aaf018e)) (q (w 0x13340958cab094a 0x12942998747015e 0xf141e181ee8497 0x89c8b4907083df) (w 0x11240f7837b06fa 0x105c3eb84c3126a 0x18840958cab0496 0xaa455780af189a))) (q (q (w 0x2be0638747094a 0x2a943b280670781 0x268417584f711e6 0x19e4ca8617233e) (w 0x467c4ef84e913b9 0x32944cc412b97e2 0x26845c088f3154a 0x17344cd89950b52)) (q (w 0xd3405780670256 0x26840638995094a 0x1fa486a4067895a 0x642057c2a9155e) (w 0x12a46f640c78c42 0x17c42f781131aca 0x16442c9889f0f0e 0x1444766890b0fda)))) (q (q (q (w 0x106c0c2412b8b9a 0x6462bb8854830b 0x19e038806714ad 0xfdc81580bb1d69) (w 0x22fc1878db1218e 0x129439382eb116e 0x180419b80670552 0x2ee75a859c80e3)) (q (w 0x10b48cf8a2522bd 0x167407f90c706d6 0x634067899f0c0a 0x4294451872717ae) (w 0xaa43c080bb206a 0x1d0c2b780151342 0xcdc033866515a2 0x1c603883b1094a))) (q (q (w 0x2ec429d90631845 0x18b4315819307fa 0x429422988a3070a 0x129439386051342) (w 0x5430b919f0552 0x2ee03380cf133e 0x63431181f51fb9 0x1c0405d83b1210a)) (q (w 0xaa425287271612 0x1c9c448807100ce 0x1d0a05dc0670552 0x2ec2b788ab1f2a) (w 0x129403382a90e4e 0x2b447ca8ee08177 0x19c25287270176 0x2ee25284050552))))) (q (q (q (q (w 0x11140138a0121e9 0xce4252857300ce 0x14da0f7c0bb0666 0x111401381ef1ede) (w 0x129419983390ae6 0x1c6a0f7c0670176 0x1064783802b0986 0x10b429d87390e76)) (q (w 0x167407f87e50a6e 0x1c415484a50e4e 0xccc03381ef0672 0xae03386450176) (w 0x71477984bf0a75 0xab473940678d22 0x1a5c7fc8ef280e3 0xda476340bb838a))) (q (q (w 0x19c03880bb0442 0x3c0c8c1910502ae 0xa8c557802b0fd2 0x2ee2b785fa80cf) (w 0x267c0f7c04d1295 0x42a430c806703eb 0xab63bc8a3c8497 0x4aa125c0cf0495)) (q (w 0x252c35f89930eda 0x1a744cb86950b52 0x15dc30b81fd09ee 0x26844cf834d0ade) (w 0x127452f85330056 0x16744ca83b107e2 0x2abc1b9861f00ce 0x35c34c41fd8496)))) (q (q (q (w 0xdcc30f81fd0d36 0x246a06bc24b155e 0x1ed43cb8099011e 0xb1c75e82c90476) (w 0x265c17b894b0b4e 0x4d43cc805f0206 0x15dc0b6408f8222 0x164204cc151180e)) (q (w 0x264a0b6c47f0f5e 0x5b434d86bf0256 0x252c16382c90476 0x17c0818997011e) (w 0xd344c481350f32 0xa3430f83db12c6 0x241c4128819155e 0xac3b48905108a))) (q (q (w 0x26426282ad1342 0x35c26282ad1a3a 0x19c2ce89950762 0x92c557837306ce) (w 0x1a6c1f88ee080cf 0xdcc03383d500e2 0xac1258aaf0c3e 0x14ec2b98f9e80cf)) (q (w 0x14c038808f8a6e 0xddc0aa8aaf0fd2 0x19e015806706ea 0x15dc7a387e50895) (w 0x3bac34d83f10a66 0x23c03387250546 0x2abc02983828133 0x21b4047809901af)))))) (q (q (q (q (q (w 0x884817408f80ce 0x144439a87848133 0x15cc30b89931296 0x258c0c885370ade) (w 0x3b1c3028099132a 0x23c1108a7506e2 0x18640158aaf00a6 0x4ae033886d0e4e)) (q (w 0x15220b6d1830299 0x263a0fec5111ea2 0xef44cc8a4f009e 0x2694441829905da) (w 0x264c288854903fa 0x1ddc4d0802b12c6 0xf404680bd026e 0x15cc55781910c0a))) (q (q (w 0x265439386190056 0x19c436808f0132 0x13e2b7855d0c2e 0x4ac027816d2209) (w 0x33c033886d155e 0x2f60ac803a809f 0x89c262816f09da 0x3c24261812b0d22)) (q (w 0x14dc22e807b0a66 0x13c0ee84690892 0x2abc0c8808f0442 0x21b439386190056) (w 0x7747848cab00ce 0xdf402791390a66 0x88455787270256 0x13e033886d011e)))) (q (q (q (w 0x268466388d509ed 0x107c27187770176 0xc0438384ec80f7 0x264a05dc3fb0a62) (w 0x20409780bb00f6 0x1a7439289951a12 0x19c04c802b133e 0x1a2c0278eeb0546)) (q (w 0x265a03dc0cf011e 0x23f444f80bb9ef6 0x1a7427684f709de 0xc02095c9a1132a) (w 0x5b62b7878b207a 0x5b4095877f0ee1 0x19c04c802b14ae 0x23c345804f0546))) (q (q (w 0xfbc29d412b80f6 0x1ec0278eeb0256 0x227c587899680f7 0x56c27b88fd0257) (w 0x15bc2988617026a 0x14dc097815882db 0x5b64ca805902da 0x267c0b681630f31)) (q (w 0xfec20a802d019e 0x19c04c82210056 0xde41b68eeb0e4a 0xec345869d009e) (w 0x58e047822700f6 0x15dc02c8a6302b1 0xac29d85330ade 0xec1bc872500ce))))) (q (q (q (q (w 0xfbc047822700f6 0x1ee0278eeb02c6 0x1640ac812f0a75 0xb401d85330aee) (w 0x1a4c5058497093a 0x89c110802b00f6 0xde4775872500ce 0x40aa03dc08f009e)) (q (w 0x23e2ae853307de 0x13e0278eeb00f6 0x13c341808f2151 0x3bac1f8912280f7) (w 0x29d406b81638e4a 0x157403382210a66 0x138206bc07b0fd2 0x14c557861f092e))) (q (q (w 0xec0558a7280a7 0xa8c50f91431e8e 0x2abc30f8415092e 0x1ec06b802d14ea) (w 0x3bac60590a88157 0x29d402980ab02db 0x13c03380d7005a 0x5b2029c07b0fd2)) (q (w 0x1fa4029808f001e 0x242a029c04f00ce 0x267c0ad87650256 0x268468e875d026a) (w 0x2654557836d0d7e 0x14dc2b786990132 0x19c027816d0c3e 0x43c0fa407b80a6)))) (q (q (q (w 0x2abc151807b055a 0x1ee033804f02da 0x5b403d83f10a75 0x404203dc067009e) (w 0x204097805902b2 0x187c029802b00f6 0x14e033804f02da 0x187c34c83f10a65)) (q (w 0x884570802c80b3 0xa8c7a3857700b2 0x13c0b68053155e 0x58c016405980ce) (w 0x14c02c853b082a 0x19c027816d155e 0x14cc099893880a7 0xd147ec40598a76))) (q (q (w 0x1bcc29b81e10e7e 0x29bc36c86f50df2 0x105401681b10266 0x1a141bf825300b2) (w 0x2abc15180530d0e 0x13c033802b02da 0x3dc80840538fd2 0x16666f804f00a6)) (q (w 0x1a641f882a30811 0x2abc1bc861f00b2 0x1a641f8885100a6 0x2abc30f837900b2) (w 0x404808405980a6 0x13c3f4805300b2 0x14e2448990809f 0x267c010804f1321))))))) (q (q (q (q (q (q (w 0x8452b404f819e 0x1f14304892280b3 0x26544c985110d8a 0x2712033c28f1102) (w 0x3d4c033c06722b2 0x23e4081894b104a 0x267c4ca919f09ee 0x1ee027802b12c6)) (q (w 0x194420f80670a9d 0x264c28887c50c0a 0x220430b865f051e 0x13dc03d81b311f2) (w 0x267c0278995233e 0x258c252841b019e 0x1b1448740678056 0x2204033895512a2))) (q (q (w 0x26548cf84f711f2 0x258c067899f009e 0x2cc252841b0056 0x253c2524067809e) (w 0x1292033c06700f7 0x16ec0338b91010e 0x264c362891480cf 0x15e02b899e810f)) (q (w 0x16a44cb408f8446 0x1ec06787908133 0x24c48f7894a80f7 0x23e445380671336) (w 0x33c4cf807b0e96 0x194a03dc04f011e 0xb4c29940ab9072 0x2ac32b8739233a)))) (q (q (q (w 0xac2528067011e 0x23c16986768157 0x19c32b80ab0dba 0x1294015807b132a) (w 0x1ec4ca90bb21ea 0x19c8cf8a5680cf 0x1ee0268067809e 0x266a047c0671331)) (q (w 0x19c5f8808f09d2 0x267c8cf8ff71342 0x23e252804f019e 0x3a2055c4bb0f69) (w 0x266c81189a10d82 0x265c0338999009e 0x33c4cf80211322 0x1a9408991fa8167))) (q (q (w 0x2b5442290410b26 0x263c758887d10fe 0x26544a085110166 0x33c4cf8617069a) (w 0x13c4cd808f1326 0x2ce4cb80671332 0x24544838881057d 0x26848db898f2366)) (q (w 0x26440598015003e 0x258c4c989991296 0x84033804f0056 0x23c067899f0c2e) (w 0x1e2c42983ce803f 0xa8c455872707e6 0x844c8856f1296 0x295c03d801f14ae))))) (q (q (q (q (w 0xae1758468803f 0x13544a5404f8182 0x78c175804d122a 0x13652b8993009e) (w 0x157464286651261 0x14dc0688468809f 0x13c4c940678aba 0x13541c3404d809a)) (q (w 0x7c4bc82eb0056 0x253c17580668057 0x13e3c588211fea 0x264a033c0b914ad) (w 0xa5c45a8ccb1b32 0x1ee00f897912c6 0x241c67e825d1b71 0x2fac027807b104a))) (q (q (w 0x19c22f833f12c6 0xe6c39e8741062e 0x26842b7894f0f16 0x264400f89790586) (w 0x267a027ca570042 0x1e4a580cf000e 0xccc4b1804d0055 0x19e003853f009e)) (q (w 0x1dfc027802b12c5 0x21a2015c0671042 0x267c205919f17e2 0x34c205899a811f) (w 0x1dfc4d0802b011e 0x33c00380671042 0x267c01089911332 0x13c4cb4007819e)))) (q (q (q (w 0x19e02289048057 0x23e54382331291 0xa84465888d1d15 0x408c7fd80068167) (w 0x15e06780568173 0x165202ec72500b9 0x2642068c6e10b4e 0x267c010903109aa)) (q (w 0x15c205833f019e 0x13c07384a481a7 0x15ac2bb843a81af 0xcfc4cf80bf0042) (w 0x24744ca85cd1b2e 0x33c01589a100ae 0x35c68089071102 0x34c48e89950b9a))) (q (q (w 0x7c4d080570056 0x2fc844843e817f 0x97c03d40bfa36e 0x1c5f5861700f7) (w 0x13c18b833d0666 0x34e4d0801f00ae 0x7c5f5831f00f5 0x2fc205807b9342)) (q (w 0x35e027861700ae 0x2340d9829b0a99 0xec42148ae51c0e 0x1da44cc8993131e) (w 0x39e02b801f1a02 0x10a44b18a1908e1 0x266448a898f057e 0x1994074c01b0056)))))) (q (q (q (q (q (w 0x39c4838bfb1102 0x13c30b80bf01ae 0x264c3bf89a100ae 0x39c13f800681cf) (w 0x2fc02b877f01a6 0x208419e8006817f 0x35a073c0bf00ae 0x2d0407380bf18fa)) (q (w 0x35e0278616817f 0x2fc2b98b6b05e5 0x34042608930817f 0xac4ca85cd1332) (w 0x25e44b18297063e 0x39e00f8beb1342 0x1ee027861700f5 0x2fc25240f7a046))) (q (q (w 0x3dc05c80e6817f 0x162402b80cf087e 0x10dc6a086f68173 0xcf441f89091232) (w 0x15c027801f0172 0x1f205cc589017e 0x1f605c89910ae6 0x266c36084791519)) (q (w 0xccc4b18beb052e 0x268441f8405062e 0x7c4bc801500b6 0x16e05f8057009e) (w 0x16c4ca805900f9 0x468a02cc0571332 0x1ec150861700a2 0x1c4d0804f01a6)))) (q (q (q (w 0x2fc02c80cf133e 0xf7c075405180ae 0x2ecc25885910b26 0x264c2f785111336) (w 0x8bc0b8861712f2 0x7c86e8085075a 0x23cc4218ad31136 0x6045d883850ea2)) (q (w 0x1dc19980b3011e 0x26542d4804f000e 0x15c02c802b002a 0x33c4cf8051233e) (w 0x19fc43f402b817e 0x185c02684a30f0a 0x258c028801500ee 0x1c015801f12f2))) (q (q (w 0x2fc02c80cf133e 0x15c4cc804f00ae 0x264a015d0b5000f 0x22045fd866501d2) (w 0x268406b91a3120e 0x16405f80570056 0xacc21f402b800e 0x46dc0158007019e)) (q (w 0x1e067899f00ee 0xae067899f03de 0x185c4a5806719f9 0x1c027801f12f2) (w 0x7c067899f0f4e 0xac00381851342 0x33c4cf80211322 0x25e4003804f070e))))) (q (q (q (q (w 0x1e0158ffb003e 0x38a200fc0eb01a1 0x86293852900d6 0xae282857b0bf1) (w 0x13611383c321f9 0xc3c18a8317179d 0x13e00386bf13ea 0xe0a028c3fd1e91)) (q (w 0x26840837b0012 0x36c4116802702a5 0x166003899c80af 0x6340ed86471d19) (w 0xaa41e383150e4e 0x13e02789ea80b7 0x23e457b872d00b1 0x3a34027919f09ee))) (q (q (w 0x73c18b8015132a 0xaa41e3830f062a 0x8da027c05b0636 0x256202bcdb100ae) (w 0x1efc33d893f114a 0x16e5f8872d11c6 0x13c02b88f10011 0x261548015078e)) (q (w 0x5416c82771d19 0x13e0048039078e 0xe0c5dd812d0215 0x74413981d706f6) (w 0x2401a804f062a 0x261e382a9002a 0xdba027d19f09ed 0x267202bc2a922de)))) (q (q (q (w 0x9d2033c007204a 0x199c85e406b8852 0x1ee101899280ef 0x334417e8323013d) (w 0x13743689079005e 0x1e3c0de8bf5163a 0x2e3451b87cf1192 0x293c5138caf0d52)) (q (w 0x238c47488e115aa 0x3954395838f071a 0x145c28c829705d6 0x265c4a0899f0cda) (w 0x25e414b807b0a7e 0x1d8414b8e490c0e 0x181c4bc8015132a 0xd3c4188a2e805f))) (q (q (w 0x103c203835506ae 0x22a41218e4911c6 0xb8a03ec6070e56 0x45dc77d8aaf2306) (w 0x23e18b8e55070a 0x165c1f284830791 0xa7c1ab88c90f1e 0x21bc5278927171a)) (q (w 0xe3c1c686a9108a 0x239447188e911c2 0x2644047872d15b2 0x26543b0866d00fa) (w 0x181c4bc8997002a 0x3cc008825880fb 0xb9c19781931262 0x212c3c7881105c6))))))))) (q (q (q (q (q (q (q (q (w 0x2e3451b89152306 0x200452789e1155e 0xe3c1c68efb0d52 0x2394474838522ee) (w 0x20dc047872d15b2 0x1f428885190a2e 0x267c4ca802f12c6 0x544cb894112f2)) (q (w 0xbe09c89628023 0x165c437860b01d5 0x76203ec845124e 0x110482a865b0caa) (w 0x1a3403d91190a82 0xa5c03e871d1482 0x1a5423f802f05d6 0x32bc34e86a9021e))) (q (q (w 0x265447188e115aa 0x37e44cb89410daa 0x267c1c68619002a 0x238c56a9179153a) (w 0x25e44cf89950e56 0x266400a89971282 0x265a008cdf90022 0x1aec3a7402f9bf2)) (q (w 0x2bdc56a9041188a 0x1f630b872b11c6 0x107c2008a171639 0x263c17384ed0326) (w 0x3f5c01e91830632 0x13bc52f8aaf054e 0x39f42fb87771322 0x293c44f85cb0b9e)))) (q (q (q (w 0x4744d78b01155a 0x238c47488eb0242 0x39543958385072a 0x1a7435486ab07d6) (w 0x250403e894b0546 0x544ca834d133e 0x267c4a0896316ea 0x266203ece8d002a)) (q (w 0x1b544a5807d05ae 0x1f60178df90022 0x2654395838b11c5 0x540178941133e) (w 0x3c423f8594811f 0x39b43ed810f0276 0x2b7c34e85f112c6 0x4104513889f1d1a))) (q (q (w 0x2bdc1c98391108a 0x395447188e111d6 0x264c58a898f0e56 0x23c39085110a32) (w 0x441a686d5132a 0x540178941133e 0x23e003861900fa 0xec452f828f0359)) (q (w 0x3a3465489631cda 0x4436a808f0c2e 0x23e003807d1bf2 0x2c7426e8cd10da1) (w 0x23246c381bd17ea 0x1ed44378a4f144e 0x238c47488e1171a 0x1cb41c983910d52))))) (q (q (q (q (w 0x39b41478ad911ca 0x544ca876112c6 0x3a32059c0070c0e 0x23c4cc80b30daa) (w 0xbc4cf894100fa 0x267400a866d0022 0x1932008c00702d2 0x1864790402f80de)) (q (w 0x1f6003866a80df 0x1e32047c0070b09 0x1c1a540b3800e 0x2fe00383488173) (w 0x405a067c0071b29 0x1c61840d3800e 0x39e003858281af 0x4312074c0070b0d))) (q (q (w 0x1c17f40eb800e 0x186c86a8314800f 0x3ce392861d03ae 0x155c2718b65088d) (w 0xfdc39280a481ef 0x29632d81611636 0xc3a015c7830055 0x1abc74b803b078a)) (q (w 0x1e242fc41038552 0x307c6c4410b8a0a 0x1dc23d8037083e 0x39203bc0170cce) (w 0x13f42fa803b02b6 0x2cec44f807709de 0x185c39588e111d6 0x42c4cb893d1326)))) (q (q (q (w 0x3963339107002e 0x37d436586cd1abd 0x10a44708b3b1822 0x34f4081410b8e56) (w 0x25e470b83c51336 0x23844ca8d67154a 0x181c3958edd11c6 0x3942ba89910a12)) (q (w 0xc5c4d0810b131e 0x4dc01a8d2305d6 0x2a429f8617132e 0x18d40758329122a) (w 0x1afc1468c00806b 0x1dbc18781b30c1e 0x319483085111336 0x544ca81690ef6))) (q (q (w 0x2a401b8317006a 0xd60758329122a 0x554072c43308c9 0xc4c20f89a10762) (w 0x73c32d8a0320c2 0x245405480351332 0x348c07583170652 0x40e2d18994806b)) (q (w 0x43e81a8adb111d 0x44e07580ad0aad 0x47633085010969 0x366c03b85751321) (w 0x13f451186171326 0x18d404680a90076 0x4ae883893d00ef 0x5c10382091e95)))))) (q (q (q (q (q (w 0xc5c0758d230256 0x4ae4a58329122a 0xec41e2827912f1 0x1d3c2318592825f) (w 0x3e44ca89410a22 0x211402289790552 0xea44cf80eb15aa 0x267c39588e3008a)) (q (w 0x185c4c98997006a 0x252c1948915127a 0x348c075812b038e 0x348c07581cb0076) (w 0x2b8c4cd40f98256 0x1ea40b581290c1e 0x17c15b899501ba 0xff45ef852b00a6))) (q (q (w 0x2cec69d841f08ee 0x142447188e1155a 0xdc6c485751322 0x5c30b872b062e) (w 0xca448a893d1326 0x252c69180eb09fa 0x4ac0e5807701f2 0xca448a893d062e)) (q (w 0x199c69180eb1296 0x166c4ca40779a46 0x3e2094c05301f3 0x265c10e89a10b9a) (w 0x245405685571e6e 0x252c30b80eb0652 0x313a095c0770c6a 0xaa429483110e3a)))) (q (q (q (w 0x267c72a91790582 0x107c79b81290256 0x35e405689910aae 0x245407583170c2e) (w 0x2b5455686350652 0x1cac4748a4f11c6 0x22094c94b00ee 0x134c4cd412b8022)) (q (w 0x26840dd8ca51282 0x1d1c02289790256 0x2a94471832901d6 0x252c4cb872b11c2) (w 0x2494029412b8252 0x265c87989951d62 0x2b2c366813c826b 0x43cc4ca413b9166))) (q (q (w 0x17bc2f884f10276 0xbac1a68235026a 0x1abc475889f1676 0x23845528ca51336) (w 0x35b209ac9970e56 0x1afc4c986930e4a 0x33343b283b10216 0x1abc09a89790ed2)) (q (w 0x8744d08ca51336 0xbac18b812b133e 0x2a94194891501d6 0x1dc4c7872b11c2) (w 0x3cdc094894b132e 0x315a095c0770c6a 0x544fb89a112ba 0x2e0c4ca871d0a2a))))) (q (q (q (q (w 0xbac2148c8f1d62 0x23a4527832901d6 0x1cac4708b3b154a 0x252c4cb8077131e) (w 0x44c48a41358252 0x1aca089c94b0652 0x30bc09a89950d96 0x2cec4748a4f1d62)) (q (w 0x1dc4c7872b11c2 0x264a03bc129132e 0x1de09580770226 0x119c01a812f133d) (w 0x413c4c986171342 0x196c05289bd0db6 0x73c1948915062e 0x348c4a580771332))) (q (q (w 0x2b4087403581d6 0x73c00b811c80ef 0x266c432899e821f 0x39244718609008a) (w 0x14444bc82910e56 0x73c00a89951eea 0x265200ac0771326 0x413c05241139e4a)) (q (w 0x47618b80eb1a46 0x196c501841f01c9 0x2a423381550762 0x1dc4c981cf023a) (w 0xca448a80151342 0x3ac69180351296 0x3bc0874015862e 0x2682072c0170af6)))) (q (q (q (w 0xcd403b40ef8022 0x43e30c86e880ef 0x415208ec667220d 0x198440141298c36) (w 0x4be32c83d28257 0x38a09ac2af0dd9 0x12e423640e38662 0x4f644789d68277)) (q (w 0x46a0a9c30903c9 0x15d4124411b8a16 0x56e1c68a6882ab 0x9c20b1c7472279) (w 0xc7414341698072 0x8e25b802282d7 0x26520b6c4991329 0x127c4ca41818942))) (q (q (w 0x63624a8994830b 0x2652082c1051329 0x431c4ca40ff81fe 0x6b689d89948323) (w 0x2a086c5890219 0xcc403f400b8b12 0x54e182815280ff 0xe2209fc429027d)) (q (w 0xa4c4a141b18ba6 0x1e8c4f889928397 0x266a0e8c41f1d2a 0x44288831b04aa) (w 0x462b41d984c2 0x632089f71dfa 0x9ac36682810c85 0x2e0c61984250292))))))) (q (q (q (q (q (q (w 0x17944ae8c8e8293 0x1c740ff89f704d6 0x2cec0ec89a10292 0x23845a78a4f154a) (w 0x33c2f4872b11d2 0x252c194891503a2 0x3ac69180151332 0x59c6844149806a)) (q (w 0x23400087ad0c0a 0x2cec5dc854b1336 0x1cac47488e1149e 0x179448a857b03a2) (w 0x15ec7a081548003 0x2644284800082ab 0x13ac282866702aa 0x132c48a87a309ce))) (q (q (w 0x55424889908003 0x113401589a10002 0x199c00b857b0a0a 0x27f429f8149131e) (w 0xca448a81d1019e 0x348c00a89991296 0x2454670803501d6 0x252c01a80eb0652)) (q (w 0x196c0e781ec8003 0x12406f904e802b 0x72412881a50e2a 0x5c28284750512) (w 0x10ba067c7a30872 0xba401686bd074a 0x5261978a2901f6 0x32630e81d50191)))) (q (q (q (w 0x3ec0a486b92171 0xec3ef82e30786 0x54c0ab861b10c2 0x324188830d2006) (w 0xea07dc6590542 0x144403540a38146 0x5263be8c4080d7 0xcc464e903500b9)) (q (w 0x17630e861b0542 0x16441088517003d 0x15d457c401f8d02 0x187430d804882ab) (w 0x11ac0968c6682cf 0x1f5c239846500ca 0x462423241a5897e 0x84406841c998ba))) (q (q (w 0x211441883630ce6 0x163c2c6801e83a3 0x7e42287bf03a2 0x186c02e90d501d1) (w 0x6640de817e83a3 0x43520bfc6090422 0x2d42138e690252 0x2af432d81cf2146)) (q (w 0x398c3b341d9a096 0x2e4c1f28bb883b7 0x284c42f860914ce 0x5762e6815c83c3) (w 0x1e4478007231d 0x17f20f2c3f517d9 0x23dc61341ed98ca 0x7d63c188fa83df))))) (q (q (q (q (w 0x11920fec69d174d 0x244c542038322 0x148c545420792ea 0x3b3447384b31dda) (w 0x3fc08142098a22 0x8b60b680f88447 0x2a942e685a90375 0x61407c41bb91c2)) (q (w 0x8ce01780f8845f 0x8d62a884850aa5 0x18cc306823b2099 0x126c2f742378c56) (w 0x5b401642438eca 0x1162124c6931962 0x1874558424b8886 0x1b340df89ca84ab))) (q (q (w 0x187c34941bf877a 0x1f4c04f42598302 0x97650b87c11f92 0x3fc12c8d0b0321) (w 0x9ae0b6869884bf 0x1c94310861f12e5 0x3e4530846484e3 0x9ce3aa875904a6)) (q (w 0x2c1213ac4130fe9 0x1f9423242778b9a 0x52e0a58f3084f3 0x3b7a13fc72b00b1) (w 0x185c5a94281873a 0xa663b0828797d6 0x45b418b828100b2 0x2682140c06720da)))) (q (q (q (w 0xf5a140c28120d6 0xc44100815704de 0x9b444981c70403 0x9be1508531082a) (w 0x8060e38201117d 0x1d7414dc08515fd 0xa04150831705c6 0x8040c690d6854f)) (q (w 0xab6150845501f2 0x14ec157c7d701f1 0xe7470c82ad0567 0xc5c836801b054e) (w 0x71c15542ad8502 0x14ec20b8e188557 0x6ac07642b785c6 0xb8c1708085005a))) (q (q (w 0xa8418b8e191066 0x4612042c0590502 0x1b7c1508083062e 0x105c29a42bf8502) (w 0xb0e5118d268583 0x4c406e81f30279 0x14ec20a8c9d220a 0x20c41982bf034e)) (q (w 0xa0415083170dbe 0x14da06ec0851a6a 0x9b2098c2b7011e 0x264a09ec08f0556) (w 0x26820f9c6170586 0x1192155c61716a6 0xa40468fa703e6 0x123c00580bc83e7)))))) (q (q (q (q (q (w 0x435c1668029031a 0x7cc1899065038e 0xa40b782ab0762 0x34d40428131027a) (w 0x16406e80ed0542 0x3d82005c3170502 0x2f6042802915fe 0x1324384870f05b5)) (q (w 0x80413790d707f2 0x432098c2a105be 0x435444991052216 0x4c4420853b082a) (w 0x1c9c15686b9112e 0x3b401482a1054e 0x6c140831700b2 0x21405e800b02fa))) (q (q (w 0xb9a005d06b01ba 0x9b200dcaaf2306 0xb2014c55916d6 0x2abc240408584da) (w 0xb0205ec2a10ab6 0xa6c29d40dd8106 0x238c580862b07fa 0x1d74304869d0e5a)) (q (w 0x4c602c800b1336 0x4f65658e9f1389 0x468a0b7c19d1799 0x1abc3ae41c78b9a) (w 0xf044d441318262 0x17242e689ce83e7 0x2de40af89148403 0x1734083899b0eca)))) (q (q (q (w 0x238455288e31602 0x265a137c8eb113e 0x1cbc4708aa50842 0x155c01b806e8503) (w 0x7242994037821a 0x2bfc3ae406f81f2 0x71e0e38996821b 0x3b343b285cd1389)) (q (w 0x2cec04389968393 0x21e4b1873311c2 0x14da14dc2d52129 0x432c4d0406f80de) (w 0x1cbc4708aa517d6 0x14ec0d280f8854f 0x1bc15381a58536 0x4c41ce8e190d72))) (q (q (w 0x2c140800b00b2 0x4c41ce8beb00b2 0x185c68042819a6a 0x1cbc4708aa51342) (w 0xaae1168e18854f 0x2a944d08e9f1325 0xa45f5873311c2 0x38641ce80590016)) (q (w 0xa609882810556 0xa0614082ab0261 0x23845528acb132d 0xa044d08beb2166) (w 0xa4098839d00b2 0x8b40374029a0d6 0x20b40cd80948503 0x4f41dc85111d36))))) (q (q (q (q (w 0x265c4bc89930c2e 0x2cec4c789a1122a 0xa0439788e1154a 0x2c047826d02e2) (w 0x4c470c839d00b2 0x1ae40d241719a6a 0xe7470c822d0502 0x432c14d82b2834b)) (q (w 0x6cc89a84648503 0x6948698999213e 0x26844cd82810762 0x23845278aa5045a) (w 0x164005872f11d2 0x4c470c83a5073a 0x44120d2c0290542 0x460c39390d5006e))) (q (q (w 0xe941ce895b155e 0x1a8c0b740378542 0x1b1c8258d3f1262 0x173413b83b102be) (w 0x25e430481c71596 0x26844cd8915132e 0x23ac552889f006e 0x5c40d2872f11c2)) (q (w 0x129c1ce80590016 0x34d401481311c32 0x266433c872e8053 0x26844cd89971326) (w 0x5b40c690d70d1a 0x164005853b01f2 0x3864014817d082e 0x166201bcd350262)))) (q (q (q (w 0x1e541f287a906b6 0x3abc74d8091012a 0x20b44228b3b1426 0x144447188e1124e) (w 0x1cbc7f983bb0772 0x265c4bc89930c2e 0x5f401b89a1122a 0x1640058d350052)) (q (w 0x41ac0988e19073a 0x3cea01bd16d0053 0x1b7c19889992096 0x340408583b10542) (w 0x185c58c8ccd168e 0x23845528037132e 0x25e44c9898f0e66 0xe8c1ce800b1342))) (q (q (w 0xa483680dd0182 0x41ac0988e1900b2 0xa607f84648017 0x14da01bc7e50839) (w 0x9c0ee410b84f2 0x772013c9891526 0x9c099839f1ede 0x14ca013c5370fca)) (q (w 0x3c2434c4131855e 0x2c4a5416f8fae 0x5f61e2815882e3 0x4cc096888b0a75) (w 0x4ce13c853a825b 0x223a0c6c1671899 0x2520d2ca410252 0x66c473894b1d7a)))))))) (q (q (q (q (q (w 0x176c751882d131e 0x238c40b8511122a 0x1cbc4708b3b154a 0x316c5d340958002) (w 0x38ea0e3c53b14aa 0x33ca0eec9371186 0x2c04901899b03fa 0x71c1fe872f11c6)) (q (w 0x71e02c800b0002 0x25344a886e712ad 0x11448d141fd92b2 0x8b639788e1154a) (w 0x152204ac0951325 0x28c4163428198ae 0x1cbc47188171296 0xaae02f80350537))) (q (q (w 0x1e8484b87631935 0x42941d883130366 0x418c06d82ab031a 0x23a452788e10a66) (w 0x9e613c80350e5e 0xa544e384b30501 0x266c1638ca50e42 0x205c58288e71dea)) (q (w 0x238459d8aa511c6 0x9e2140c0350e5e 0x4341c2800b055e 0xa615981c70052) (w 0x34b2043c035010d 0x266c163866f0e42 0x2fc40fe80750c56 0xe486880d503e6)))) (q (q (q (w 0x3dbc6ee8db1007a 0xe1480e83a1082a 0xff404382a906fa 0xd3404787e50a66) (w 0x238c42288171602 0x9a435f88e9149e 0x4f41d881c90ec6 0x1cbc4708aa50052)) (q (w 0x17c0e3800b006a 0x7cc03a8280810f 0xe1414d82eb031a 0x21c0608081021a) (w 0x1d8c4748a4f00be 0x2a94014813d0392 0x2c01a872f11c2 0xaf403d4087838e))) (q (q (w 0x1a743ae83850536 0x266c304862f19e6 0x1cbc4718b011296 0x1ee0e3800b006a) (w 0x448206acf071899 0x327418a81d70c92 0xaa4626861d1016 0x38ec65389c6831b)) (q (w 0xa0431782bd1336 0x7cc5f881fd00ea 0x407420a84c3031a 0xbac06a875d070a) (w 0xff43eb80c100f6 0x21c29b853b011e 0x4f435f87630762 0x238c58080290392))))) (w 0x238455288e9149e 0x2c0e380350e5e 0x14c0591342 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12080586809),(3,69521093814615522114027669),(4,1148556459149582519),(5,16980287669),(7,873801142919995547),(8,2089195),(10,8523364149785433284766),(13,8670929084730360348836),(15,312046494615990017063693874590548350118003518405492780),(16,841827035144225535294028587026),(17,7221349935676132313804946601607186),(18,224855228514332),(19,626468692240257595639596482712),(20,76776124651990224471654587),(21,140202833682585),(23,71939646596776410226450632),(24,115465919361874475214446623),(25,222656339492894),(26,123157382897721),(27,7859227316087868842136),(30,13020446739),(31,1769950939722211349),(34,229256563482677),(35,4650225376860451096516206047551847865478529048),(36,959373384130699413),(37,8671005645374336860327),(38,8781708627814798188713),(39,1711496516294647899),(40,229261395722338),(41,123159530152027),(42,140202833780937),(43,76169337240743395349282965),(44,120),(45,4746653354080422687793224968765482),(46,1040456320774742169),(48,64986920965243516663054484),(50,139104060276917),(51,12215058489),(52,93091900048575592447320089),(53,299612622962888817073654792247),(54,13134464626585258762265),(55,1053961074356207706),(56,1076489516377096350),(59,1040449723704877209),(60,873797844385112213),(62,128108541313192),(63,6752323569931961704584),(66,7969952806080502579356),(68,8376949634211537309488239060926518),(69,68008866511834724789567636),(71,1008925627905540248),(73,421971238565678108005770425815823846531097),(74,529898789746635972621468655636),(76,123153691680859),(78,1711436583582261277),(80,118211795427476),(81,7600932352364429648023),(82,8781690611767021306025),(83,4706051406344565178882789412642967),(85,2804202367019250974748),(87,1058464122482909335),(88,968380583385489559),(89,141304291885280),(91,878301993499820183),(92,101716906541208),(93,12987516704035433046096),(94,71032324961688392952094882),(95,101717040758936),(98,10256777031044749778965),(99,1058448727910678691),(100,8560329682882506670243),(102,572023680311025726),(103,4706091024355384690182732456992921),(104,856683827105006559096050303002),(105,64382236690005368275009700),(107,8265105232453548146869),(110,959379434062127257),(111,557138306830746684840423358600),(112,129208120172745),(113,8301940157311861727385),(114,69823768022902696591040665),(115,9445746393317421351064),(116,8523404686582072148118),(117,12215287865),(118,92369178271801),(119,1925246),(121,8523418197379478118575),(122,64986920942716722231877780),(123,1035946125822541974),(124,1654874),(125,8523301086746266476710),(126,8560329694978141315230),(127,102814874558554),(128,873801142920011931),(129,13557252186),(130,102815008776282),(131,1697926885017354271),(132,56831393084210936064440901572470833205),(133,972894629581226074),(134,16980082844),(135,1058473471284469929),(137,15772180570),(138,633897239908303444146361057448),(141,12765628835850292469837),(142,905324142160847001),(147,1040455223410761911),(148,1071983719337189542),(149,9408879919618994905257),(150,959376684477554778),(151,1040450275071565960),(152,118761551626330),(153,959374484850278490),(154,8670811988390464225443),(156,129208119910581),(157,14499703851817747701829),(158,14094321396286896169022),(159,113945723074663232701915177),(160,5152313940969350606445128260706462),(164,1148557008972865761),(165,1540278906819960863),(166,76169337240741745947525269),(167,77380034168494073174573224),(169,8560329705972787765399),(170,117111747322009),(173,38388006810105460289937467),(174,126941897095534071480279092),(175,12986944728738532925465),(176,1071983718196240553),(177,14020579461491594338364),(179,1040456322787778709),(180,77379812785042242183692463),(181,115463853326546462927396911),(182,129206375243866),(183,8707921660866949849258),(184,16980287540),(189,10994736877532027912235),(190,6899906530270782898326),(191,1072088416587109031195374403619),(192,129206240960602),(193,11476992165),(194,129206509461594),(195,1860045475479511093),(196,100067035119783),(197,4464593998832300646453),(200,873801142919979098),(202,15237474504785585840163),(203,886396200846194710691126198302),(205,1540282755446284355),(209,544982289659535380),(210,8781708652006201548966),(212,9445872505653202575528),(214,873787398823305306),(215,1058470170266607778),(216,13909417057455664980053),(221,13909417057455665012760),(223,69825901027375),(224,126034132639500296744484900),(226,846779546430947482),(227,16980386005),(228,14094321396286896324699),(229,762596454446163486473525157912),(232,571996912955218552711338696866),(233,127558852403363),(236,76775312909667193155133609),(237,14353287334229856206878),(238,4340896223283932165843490609496104),(239,8707921676262193103024),(240,492788352830468668895249913766291731464222),(242,128656552321223),(243,520009945263184042463282894520155323465752),(245,628941247699037439664930062431),(246,1148541613863526575),(247,124835942883499306549526587),(250,17114603703),(252,563009331613106212),(255,14094924830806597451855),(256,1144031959606616155),(257,106665178579034),(258,172884214037657868051295385091934167220252),(259,9408974513349151113270),(260,63477573697281782968420278654902796354),(262,129208187412519),(263,492747146377226122766426051674968863113244),(265,4337987688260583427149951919310364642023669794),(266,6369414459848786694579663816376346),(268,767559397573095418553797328927),(269,633897239760679940965130379422),(270,17114833079),(271,1062978718501462174),(273,111063225049178),(274,1697985717413249149),(278,70730646913569860480622648),(279,15772278874),(280,1148557008301416631),(281,71939646596776410226425946),(282,1044962121640239257),(283,881445951772531728233001189404),(284,102761830983068566870712357),(286,7220780480840172506160538285522972),(288,8458710699116307488826641302667292),(289,7748752049717778448878061430227036),(291,1860088912765796434),(292,71939794188743396600021082),(293,8781695141207319634073),(294,9445804950007913496744),(298,1071984270166532259),(299,2096685880863744002895687337231611335483484672820597006370),(300,1071986469458436186),(301,115463336817676664395079716),(302,3456788386330197349772777215360534970057818130),(303,8781713157802972897370),(304,2089050),(305,4464594001031323910194),(309,8707921672961913077850),(310,972894631259185314),(311,7647047822458932363047144886992932),(312,8670992148869508694197),(313,17181941850),(314,1040448625468580035),(315,4686017990756787773496),(317,4612231012810131701805),(318,9445881510651823202479),(319,376),(322,855784546662342809),(323,76775054650746561526489209),(332,8265105217608932647033),(338,8458019849992731988934586936868894),(339,76775054650746561526439992),(343,13423386714),(344,139651869827254),(345,117111411343450),(348,15385147566257502584885),(349,563016481055899684),(357,563016477834674229),(359,13355929156956256428111),(360,117661972283475),(375,12544740816812556042293),(376,76473229033234568840495257),(377,972894630990749858),(381,767587508751158529750236323878),(385,480378468424325676063888949396),(387,1148544913673625768),(389,13909417057456067715131),(397,17114603707),(401,100063678767129),(402,1720444883556556847),(405,113949191490409745657290805),(406,29017651170518961221894172),(416,1787965339506991138),(417,626468994360955429671710138418),(419,824256599485063327),(425,544964695325745172),(430,777511577262194832877031866391),(431,1531292598487629901),(434,871607714227388233341081264194),(451,1144037462735388731),(458,2804179850670448672796),(459,6247289200000490015721345511735332),(460,7859159751647963717785),(469,77379738971038850412503234),(471,29017651170518961222033452),(473,6368941558291520307449680810426386),(485,544989986441961492),(486,1040449724174786743),(494,118789505945952442181124114),(497,229252805451826),(499,815249400968618132),(500,12027736557651680100423),(501,1071986469458370723),(502,6862999512080477683768),(511,5152192589595723570696052462207013),(513,118488824670636150618857563),(529,1008923976355536948),(530,12618144951404268740681),(533,463922444504686642),(535,8560329685081529950377),(552,117656267776091),(555,812117682868901088191500763144),(556,8781695141207319560345),(562,1261658),(567,1144037463138140328),(570,70126220906305177406480579),(582,382843905034723349),(597,2576101250941131395784070798860322),(599,8518926508086080329871888023478324),(601,14094852773211485650975),(606,846779546229661850),(615,4077244706686494667585091468992662),(616,115457101611025164501631006),(621,871612549930666696256699121741),(633,36573142359167619555549221),(634,58487999441024156863161994154395009049),(635,1711491012092592219),(636,534854476735732207151051325476),(653,14757800630218742456355),(655,14021128846213328314451),(656,127008023060633),(657,1540292101295194191),(663,9372081019710080008285),(672,1071984270166909123),(674,63145226128560052625094479424172425246),(692,8560329705973458854046),(700,63476924875601423528929895955445506079),(719,8486466160787367313529),(720,58639580774394002482086038),(738,13135613073079688339529),(739,129758144553130),(750,1540281106178498585),(753,1603340848153141321),(755,29017724957496355705962526),(758,216059739791394),(776,1878057675569782834),(779,15034138719),(787,8744675526429528965293),(792,1878059874324602930),(799,118761551470749),(838,15503630499),(879,959367338091905177),(881,1747465382212231196),(882,968378385771700377),(887,118210990170265),(895,1148557008704381115),(901,8560118012050081652872),(930,1062978718233084067),(937,12618144953603627343897),(943,129208187412678),(949,129208120000695),(953,589330793994212950739091325096),(954,140203706294462),(967,213859441066002),(969,216058464321554),(973,220457182003228),(974,224855362748446),(975,563016479982395465),(977,1013420430365892761),(978,4464535452037144838166),(980,227055728476210),(985,1039908021006678172207969394741),(986,217708402933788),(987,220457316237342),(988,222656205258780),(990,213860246470686),(991,3416427),(992,217708537167902),(995,1153061707440644309),(996,3219733),(997,3252501),(1003,13624737989),(1004,3514649),(1010,98966449619093),(1015,6863008520379243937848),(1016,8301940156211544694937),(1017,32039412254177979615526942),(1019,1058448729051619482),(1023,129208120066204),(1024,3481897),(1027,3219755),(1028,76775607935975732257636522),(1035,3416373),(1037,1540282755446251587),(1038,4464553463685130420277),(1046,1860056470931521615),(1048,3416379),(1049,959370087005331609),(1050,11363739314099469885459),(1053,309507981736482249234144673822),(1054,2877975834164675854366),(1056,824258248953847956),(1058,3416411),(1059,3252549),(1063,3252551),(1068,1914069978505052168),(1069,6198650977310227185684),(1073,208915598319661),(1074,1148557008972816567),(1077,1860040527677186101),(1078,1071985916682657955),(1079,229254751731762),(1081,1531273906789957709),(1084,1878047777616207907),(1085,76773726363573865208463530),(1090,3219821),(1092,1603340847884378153),(1095,13020618931),(1098,11363577186163292930067),(1103,3514721),(1106,544994935116832809),(1108,544986138151632964),(1111,544996034964029478),(1117,1711496516295360637),(1123,963872586918969395),(1124,3187055),(1125,6789217068525479542932),(1133,563003835665784909),(1135,8781713157805590323373),(1138,563016481123303480),(1139,210015244501039),(1143,69823066997088299727077529),(1146,563016481123041336),(1153,69293758047160790948467864244087668764),(1163,8523301090044801261718),(1171,227054654545955),(1181,140754468577468),(1182,118210990366873),(1197,15772082339),(1205,633897239760679940965130559663),(1216,8523355129941660680360),(1217,6896328777757587974243245244186668),(1218,13208440770560141156425),(1222,115463853326546462927396895),(1235,563016479579480093),(1249,1878069770197835800),(1257,1711436583984865309),(1258,15385025955321453404199),(1261,17181958331),(1268,129208187412646),(1282,129208119943351),(1286,4464553468634677575730),(1288,4612231004014105788445),(1289,215509513912350),(1291,31132717844420014532444178),(1293,127008694264009),(1294,1720444884026351671),(1299,3383607),(1300,129208119910569),(1301,208915598368813),(1303,777464126407284140666438107162),(1304,12214247475),(1305,25692477869176789232009237),(1307,216059135492124),(1308,2878034374362090684444),(1309,8781708649255677542556),(1310,140754468823227),(1312,15772475570),(1313,233659576467559),(1314,93694961032856553415655449),(1316,881511234578519723293373120548),(1319,3481959),(1320,9445804951658791968973),(1321,14353107174850726387733),(1324,138552692940891),(1326,4612231013362437939256),(1329,123156108083349),(1330,14020669548871533035612),(1334,1630371791967707210),(1336,896339318498755681022972084266),(1340,126034501655466357584994332),(1341,1603335349118509092),(1344,127008090284227),(1348,4464382312605236477972),(1351,1720444883556589615),(1353,1058449279075770522),(1356,195719982514212),(1360,9445804952206936760491),(1361,544996034964373574),(1362,3383679),(1366,3416405),(1367,15772180658),(1370,11363577185613537116185),(1374,1040432131384615062),(1375,25703686200),(1377,27918278712),(1379,544968543952085028),(1380,123709488275606),(1381,1720444883154198590),(1386,3416445),(1388,563016480049299512),(1389,127008023011478),(1398,855787295844245658),(1400,210015244378174),(1401,123153825914971),(1403,3449209),(1407,16980484252),(1408,3416421),(1410,572023680512278584),(1416,113262516822174),(1420,1720444883154165822),(1422,196819494158374),(1425,1711436584387567645),(1429,1720444883556876367),(1430,11363446581224343371796),(1435,4827783002772374940580312335630494),(1437,3383639),(1444,6287821831861036892734946334359582),(1445,1044962122311327951),(1446,131400163336254),(1447,3481929),(1449,69827109306430),(1450,3407993),(1451,3121273),(1456,13135613054937746448420),(1463,4095654622004349616158),(1468,881451695461622613919794446364),(1471,4464548965035050205204),(1474,66527702040644),(1475,1603340847549161545),(1478,213310356422684),(1479,8781690634857973596329),(1481,7343049350197241128486661276581930),(1482,11437526295343385714710),(1492,213860850753570),(1495,1612358492768493606),(1503,4464382312605236363284),(1505,107603031922717144818294820),(1506,195720250826797),(1510,66527702040612),(1512,1531274456680013844),(1514,117111478722713),(1516,210019539738718),(1517,127006613659811),(1518,1612420071593664610),(1521,1531277205727518793),(1524,195719647174733),(1525,139650460467263),(1528,15705358435),(1532,206716306645045),(1542,1603340847884443689),(1552,1540340484101881943),(1556,15168102581),(1557,15385147558010427162674),(1564,17181958375),(1565,17114833127),(1566,10182981076687983411221),(1571,127008023158985),(1572,12544686773617027620917),(1574,15168135351),(1578,11363464597822077575204),(1579,23576045938027306682605586),(1583,118210789105823),(1587,851282596235452572),(1599,1851443),(1601,123709085302942),(1603,118761685704857),(1604,112712626946228),(1606,1720444882482815007),(1607,4464575988282216226838),(1608,123709488029849),(1609,1720475121737383995),(1618,1720444883825385566),(1623,1711436585126076507),(1630,71335294344894647226482863),(1634,534984030597854537199767975508529161715771),(1635,1540300897656692806),(1637,11437553315291949621270),(1638,1720444883153936415),(1639,1720444883153903647),(1643,1711436584387518493),(1644,71637488735172821102379162),(1645,15385147538217070002205),(1647,15906726044),(1653,8523251548799699968169),(1656,1720444882952609847),(1657,195720318378052),(1664,1720477324451766366),(1666,1071983720075436230),(1671,89464975092337560468619289),(1673,819747501359702073),(1674,12617996332615760011289),(1679,16980475965),(1681,98967321780281),(1682,15386354526009097076770),(1686,57491017589530227767376192838092308498),(1688,2988723862498156314652),(1690,16980385973),(1691,11363739317399145783337),(1692,9298212978621948969053),(1693,1540282755446382662),(1695,38386272807148185243189276),(1700,126458065084500),(1702,1531277205324841037),(1703,213860716535842),(1704,11363577187812761837597),(1715,1878054926186668085),(1716,27506124907062259125338139),(1718,7932955736791659724953),(1720,12986944728738533318729),(1721,31132717844412317951049746),(1725,1032507282617020698194937790500),(1727,1720444882952609823),(1730,17181941995),(1731,218259165700130),(1733,4575283480918569091100),(1734,1878059875398467634),(1736,14227824723),(1737,1878117599423455282),(1741,1540282755446382614),(1746,1603340846676647972),(1749,8560118008751278309512),(1752,70729171052474814881349786),(1754,164712784203381060304669810682378391371804),(1757,1040449724778659998),(1758,196825936937063),(1759,1040449723100807318),(1763,102266125508775),(1765,12618144956902162472982),(1768,1342130966160039973),(1773,1765480878152605755),(1774,810733705035440277),(1781,1720444883556851791),(1785,11437233557518980341782),(1787,1765463285496799278),(1793,100065961246871),(1796,1603350193397997645),(1797,229253677752355),(1805,31133049908326391303356434),(1806,138554371817629),(1807,7859159753297432559769),(1810,123709488275604),(1812,3136257265096450080786),(1813,1711496516294647893),(1814,1612347497383387183),(1815,1139541563380875466),(1820,26106159122),(1822,1062978719843836079),(1823,115463853326510728799469615),(1824,68727597793340),(1826,14021056788617881100317),(1827,140204713033953),(1828,66527030820914),(1834,68727597662268),(1837,229256563843149),(1838,14021128846211247677481),(1839,115463853326510728799469599),(1840,104576178997238185388007450),(1841,1751970081485447198),(1842,3136320334183736295454),(1844,1044962120968724638),(1854,1531292598890307604),(1856,1711436583985127484),(1858,873797844385079445),(1859,1878054926387961875),(1860,968380583385440407),(1864,210015244001311),(1865,4649079464412796272670),(1871,1720444882751512638),(1874,1720444883825385534),(1876,1720444883556819023),(1877,1720444882751307807),(1878,1711436583984922653),(1879,1540284404982276166),(1880,12618036870511374032969),(1881,1071983720075288745),(1883,1062978720179380399),(1886,1387139475112747028),(1888,574474002033287802400930152614),(1894,1720444884026613847),(1896,8781708652003919814830),(1899,127008761045161),(1900,140752589594825),(1909,13020651699),(1913,112162871140533),(1914,9371999958213174616116),(1915,855786745484361755),(1920,118761551470745),(1929,1711436585126027341),(1930,208915598680141),(1931,14646948997100780822546),(1932,195721459228708),(1934,66527030706212),(1936,1035952722691031239),(1941,92367097372727),(1943,1711436583582212125),(1946,12618144960200965808201),(1947,126457461932231),(1950,828761849184362533),(1951,15385413319322950934635),(1952,1013428677374091417),(1955,878300893853974677),(1959,1720571878760570927),(1963,7859159751647963676825),(1964,103912238424172),(1966,756674562896650293),(1968,139104060137653),(1972,1720444883556900943),(1974,4612231013362437890104),(1976,968374537346662553),(1982,11437553315291949621286),(1984,11437247068867953737750),(1986,1148549312122708151),(1988,12544200348022960726045),(1989,118761685704863),(1999,1071985917353828522),(2000,195720318345284),(2005,102266796671027),(2010,8376949635118416150647697652203550),(2011,115465033918148490453106719),(2014,93095110340545198871167012),(2015,8781695141208057634991),(2016,846827760376045096232773410898),(2018,70126220762172394527023240),(2021,123159329726664),(2023,77380034150473625606095024),(2026,8634112153374935605300),(2031,64685132308770366667554967),(2040,1013427027838517396),(2050,107605761603952953134563373),(2053,31132976175410885589000222),(2056,16040943774),(2057,115457101723629448165965854),(2058,16980385979),(2060,17114833083),(2062,139101912670395),(2068,140204712927422),(2077,8781713156155114905769),(2085,1040435979809628329),(2086,22971509232241996432949276),(2087,16040911006),(2088,14094370921041806483550),(2101,17114833077),(2102,118211795656857),(2106,64382531563124441716531250),(2117,1711491017931202668),(2127,1612349146919657510),(2129,139651869827258),(2137,206720401080441),(2140,138552223965370),(2145,102265185853589),(2149,1720503715952058430),(2150,6936791021115222990996),(2154,968380584794800279),(2155,959373385405841557),(2156,68010010412641923806544030),(2177,66527702114372),(2178,7158138430403755819156),(2181,7158196988744320671892),(2183,100066833408057),(2187,115461787773155301506318398),(2188,13020602547),(2197,208922913775708),(2201,9297996782744386895935),(2204,972894630520987810),(2207,4827797864399965168033296104538263),(2211,1720498217320177774),(2214,4686017990756787740728),(2216,1878054926186668087),(2222,846820506968440130827731935290),(2224,8265105217605241397306),(2225,118761551274137),(2230,123709353795737),(2235,102266662002749),(2241,1058463023441027221),(2248,14094366441085773463679),(2255,15704498285),(2256,1053911040402096184),(2257,1720503715952058462),(2259,1053968765165707358),(2265,1720503709039648862),(2285,8265096218102433816648),(2288,71637525696215513090637978),(2291,1720477324451766382),(2293,8634112156673470488634),(2295,1603350194001715241),(2298,140752589611209),(2299,10805797016),(2305,16980467937),(2306,1884259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2451806 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d612f81052021 0x2cda03dc16d0206 0x130c7cf87ff044e 0x377429981590fae) (w 0x23c53187e51e8e 0x187c24b8692810f 0x21b4024808681ab 0x441427680a2810f)) (q (w 0x1ffc11383710892 0x23c3eb84c31f3e 0x3bac04385370a76 0xec435f886d01aa) (w 0x2a9403d813d0392 0x21e01a872f11c2 0x3f043eb80490a75 0x28143ff83eb01aa))) (q (q (w 0x3ac428889ed0da6 0x27944d889cf0402 0x1cbc4708b3b010e 0xe8402c807b006a) (w 0xa4357875d203a 0xd0a014c1c70016 0x21e21191610522 0x252c0b38c7f0685)) (q (w 0x20457f80872346 0x71c01a806f0a62 0x238455282b30016 0x23c00580350e5e) (w 0x1640e3802900de 0x1bec105846e80df 0x36c02486211476 0x3e4047818101b2)))) (q (q (q (w 0x93c0b7853b0a66 0x4b41d38c67048a 0x3614357875d1912 0x12601481c70016) (w 0x126024806f1341 0x1c9c1c2828d10b5 0x2040b3810d1d66 0x72435f805f012a)) (q (w 0x8b44a584511a02 0xd439788e1154a 0x1240e3800b00b2 0xcd4052406f8052) (w 0xff4317819f03ba 0x21e29b853b011e 0x21a04ac12516f1 0x1144680822d00de))) (q (q (w 0x2c0430481c90d7e 0x2a944cd894b11c6 0x16401a872f11c2 0xa40e3800b0092) (w 0xa44520915c80df 0x21e1468721118e 0x21c1ff8d1f0589 0x4f44c78763132e)) (q (w 0x205c5528b3b0392 0x252c39788e311c2 0xa40e3800b006a 0x16403786af0092) (w 0x157c01b40299342 0x2c098846501f2 0x37742ab40378052 0x12f40798f210742))))) (q (q (q (q (w 0xaa43f280390786 0x71c57980368073 0xf1486a8dbe8093 0x31341e6861b0786) (w 0x57c1df8a3880df 0x35c45e2891512c6 0x266c4a5898f0d8e 0x239c44f88e31602)) (q (w 0x238455287650ed2 0x21e01a872f11d6 0xe41c1818f1b61 0x34201cc2a90fca) (w 0x266c337818f1dee 0x18ac31181990342 0x14ec1fe83f31e3a 0xec447188451602))) (q (q (w 0x2a943b286050ed2 0x71c01a872f11c2 0xf3477a80390016 0x265c0438c4d0552) (w 0x2a943b287690762 0x12401a872f11c2 0xa400581c7006e 0x11045ed8e888073)) (q (w 0xb1a043c5510aa6 0x1c9c57f828d1a3e 0x28402f81670102 0x252c39588e3102e) (w 0xa401a80392346 0x2afc02481c70016 0x16400581c7006a 0x362c71c862a8073)))) (q (q (q (w 0x41d40d083fd171a 0x57c4b1828f158e 0x23ac44f88e31602 0xd44a589150e5e) (w 0x3c426c80d08147 0x1e6c5c687e10f7a 0x252c75e8bbf0342 0x17d429d8e9100be)) (q (w 0x1c542d584ef0986 0x2e40fd81f70486 0x28c0578315061e 0x354775803d132e) (w 0x1d741c2901d094e 0x1d9482883b10d7e 0x227c02488e70ed2 0x23ac40b8845154a))) (q (q (w 0x1d1c39788e311c2 0x19b401b834d0052 0x71c01a80390d5e 0x6646c3403d8016) (w 0x23846bd87a90f82 0xa3c30381bf11c6 0x25544b689dd0e5a 0x177c2f08c87010e)) (q (w 0xbc2024c55f0b9a 0x12458286bf07d6 0x2c01a803d0abe 0x71c35780370052) (w 0x1ba01cc0590072 0x268201ecc4d0c3a 0x2bcc3f740398072 0x2541374049806a)))))) (q (q (q (q (q (w 0xffc03b8bc518aa 0x3d7414891a31336 0x238c40b8b0104ee 0x17e1dd88e1154a) (w 0x2f32037c1cf0349 0x221430390050d5a 0x1bc201899907fe 0x1afc6b8805f0cda)) (q (w 0x2c0440b8aa5113e 0x2384475827716a6 0x9fc1488f5d11c6 0x1244a58979131e) (w 0x1d1c01a8af3132e 0xe4014800b038e 0xa64d08059006e 0x43480e841703d5))) (q (q (w 0xde005846501fe 0x265a01cc07b2039 0xe43ae4049838e 0x48416240398d5e) (w 0x3af40cc8d1500e6 0x1f2442787930862 0x18c450987c10a2a 0x258c1478c8d10de)) (q (w 0x266c30486c71326 0x147447387652366 0x238c40b8029089e 0x1cbc4708b3b154a) (w 0x17e0e3800b006a 0x1be08680ff06f9 0x407420b81550265 0x432037c00b00de)))) (q (q (q (w 0x55429b901d0102 0x2f6403740738aea 0x2a940b8805f0552 0xd401b872f11c2) (w 0x71c01480390016 0xdc2ad810a806f 0xde014800b00e6 0xa9201cc4871a59)) (q (w 0xc01c405f8c0e 0x46cc4cd85110412 0x19b402f86ce8007 0x20b401988cd0006) (w 0x1444663814b1c16 0xa4227894b1326 0x2cec4718845069a 0x4f40e482690ec6))) (q (q (w 0xd439788e1154a 0x71c4cb81c70016 0x311c8d14003806e 0xe403980268073) (w 0xa4001855b0016 0x2afc01b80490b9a 0x16400581c7006a 0x308448b40039342)) (q (w 0x25e44c9838702c2 0x468c68083b10d7e 0x2c30b87690eca 0x60413a4027838e) (w 0x1e4a01bca41111e 0x315421585150332 0x264c1488ddb10d6 0x1d741c28b2b12f2))))) (q (q (q (q (w 0xdc4cc86070d5e 0x2cec01387691a02 0x2a9430b894b0052 0x238c40b800311c2) (w 0x2c0e380350e5e 0x181c42783e8804f 0x1444291886f0f82 0x264c14883bb1d5e)) (q (w 0x7244cb826912f2 0x2cec013894b027a 0x1cbc47188e1154a 0xd40018029089e) (w 0x1f92013c00b038e 0x2c23290c30dde 0x9c2ad85370006 0xffc27c40378052))) (q (q (w 0x156c62389990c0e 0x252c4bc8291132e 0x71c01a8027006e 0x16400180290016) (w 0x9e80c80039342 0xa014c1991e39 0x35a41d940379876 0x1a8400f40398a32)) (q (w 0xe42e586c3059e 0x38b43bd8759070a 0x258c4cb899b02fe 0x18443df883111da) (w 0x25e4303886f04c2 0x205c80288e9149e 0x3eac39688e31602 0xd4001894b004e)))) (q (q (q (w 0xdc4cc800b038e 0xc10e80030022 0x3cd44e2400380b2 0x7e14983408017) (w 0x2d22013c0031321 0x26c3d240378432 0x21ca01cc5790bca 0x1fdc01d40498a16)) (q (w 0x5b407f802c80bf 0xfa037c0f908ca 0x66c6cd81a3124e 0x19201fcb3b0a12) (w 0x1ce07c806582da 0x264c4b1818b1295 0xc69a89911336 0x21e08284648103))) (q (q (w 0x26ea04ad1f708c9 0x196c08a409b8c12 0x40742818a510147 0x1abc3c48eb70eb6) (w 0x258a052c6190da6 0x2bc44c88993006e 0x23845528a2723ce 0x20201bcfab01d6)) (q (w 0x159470140b9a406 0x3cdc068c5510aae 0x35607c846523ea 0x34206ccc891275) (w 0x3e423280d903ca 0x61a068c7891a6a 0x26444bc894b0a16 0x289c72f8e3f2026))))))) (q (q (q (q (q (q (w 0x3ac31a88e1154a 0x366075872d1f56 0x3644b3826312e1 0xc69a80eb1f56) (w 0x2fac05c89a101a2 0x45448f540d1a02a 0x2a9488b91e70a16 0x1cb45f588e311c2)) (q (w 0x3563c480d481b3 0x34d40758bf101b1 0x2e406a90150006 0x3344b740b981a2) (w 0x40545f580b912e2 0x404a05cc9a101a2 0x480c05c40cd9c7e 0x1e2413940b980b2))) (q (q (w 0x356304881c81a3 0x252c4bc80010a16 0xc69a89911336 0x3e22068c0d1202a) (w 0x18ba06cc50b0b62 0x36e14a8e290472 0x2d8444a80231b15 0x67c69b806d1b4a)) (q (w 0x252c498898f1aa2 0x2c045568817169e 0x25e439888e311d2 0x28a40d48d230cb2) (w 0x19b43c48747014a 0x2e406880271a6a 0x32448fa8c488047 0x353c5c6899317d2)))) (q (q (q (w 0x359c0d08d510a12 0x2c04556881710f2 0x1ccc14888e30382 0x25e44a580010c0e) (w 0x1e2401190151332 0x16405c80271a6a 0x3ef2036c9970047 0x21e403b8db50342)) (q (w 0x33347ae82911aa2 0x238455288e3102e 0x2964a589910e56 0xe7457f80ff19b1) (w 0x1c9a05cc68d1ec2 0x34634682a103a2 0x3a2075c0230c2d 0x11c04680e98182))) (q (q (w 0x23845528a271996 0x3ce39680f191c6 0x107c474840d10b1 0x43601e89788217) (w 0x116413f810b131d 0x19c009865b0a42 0x3cc19183211e56 0x264435f8e630f56)) (q (w 0x2bdc13f40f392c6 0x2fac0798c93120e 0xc05c80d112f2 0x27a079c99b0046) (w 0x2e54743808d01d2 0x1dc0cc8fbc811b 0x91c7ae82910bda 0x2344b1803d021a))))) (q (q (q (q (w 0x1b243db8a130faa 0x17642eb85d30ec6 0x205c4a5899b0c12 0x1cbc4708a2711c6) (w 0xbe203bc991006a 0x3af40bc8ab5018a 0x14342f68b930332 0x284c43787d510ce)) (q (w 0xef414787b70f3a 0x2363df88170c12 0x91c6ed850d1989 0x2344b1803d021a) (w 0x2a9451380770ece 0x1cbc47188e10f7e 0x182407980351296 0x8c00189911336))) (q (q (w 0x1b42ec85d70ba6 0x402c4ea403d81d6 0xd641088d2480ef 0x37dc03b883d03c2) (w 0x2a9484f90cb04ca 0x23a447087bf149e 0x1b043958aa311c6 0x2fc44c8899b1332)) (q (w 0x1b42eb85d9007a 0xf60118af30006 0x17b2036c19d0c59 0x252c147886f10f2) (w 0x1b1c50980b9006a 0x1d944738d01199e 0x264447188e1154a 0x182401189970006)))) (q (q (q (w 0xf439589631336 0x134406185f480ef 0xa7401f8c5707ba 0x3534509883d053e) (w 0x12cc6e58d3b10de 0x239c59d8aad0a12 0xd4052403f954a 0xfc4c9810d01a2)) (q (w 0x1da43b288e70d8e 0x23844758aa5113e 0xc4c8803d11c6 0x266c3048023132e) (w 0x469c395807705d6 0x41c268403f807a 0x14c08d8be30bde 0x239c4c889971336))) (q (q (w 0x2ab44228aa5113e 0xc47188e111d6 0x1cac01f803d0046 0x1824351806c807b) (w 0x16401e89a0807f 0x1b62db84da807b 0x1b4c30c80651c5d 0x3d82032c03d0d5e)) (q (w 0xc8c7be40778d5e 0x143c513900b04ba 0x175c2e985d90a1a 0x6fc5a98e4911c2) (w 0x26643958607052e 0x2fac4cb896312f2 0xc03280771322 0x80a032c03d0046)))))) (q (q (q (q (q (w 0x1b4c03bc25907d6 0x27e01e86af011b 0x258c4bc85d901e1 0x340401b853f132e) (w 0x18d404f8beb23ce 0x2384552803d0cda 0x8c03280350e5e 0x1afc03b40378006)) (q (w 0x392203bc6af0ece 0x238c7b488791cca 0x181c39788e1154a 0x1dc1de83bf013f) (w 0x258c4a58999051e 0x2a9401e8991132e 0x19401a872f11c2 0x1de01b80030046))) (q (q (w 0x21ac6668f692015 0x25e44cc860705ea 0x26444cb89631296 0xdc03b8beb1f56) (w 0x1cbc4708aa5144e 0x8c0018065006a 0x61411140379342 0xf14110803b005a)) (q (w 0xaa480e837d0702 0x1abc03a807b0fee 0x28a409c838680cb 0x29626f8e9280ef) (w 0x1ce01e86af00e5 0xd44a58291013d 0x2a946668a8f00e6 0x1dc4cc872b11c2)))) (q (q (q (w 0x26444d0899712f2 0x8c001803700ca 0x1fca01bc059007a 0x16444738deb07be) (w 0x3ed444f806d0a4e 0x41c5568845154a 0x142c47188e111d6 0x265c029872b0b9a)) (q (w 0x19b401180031322 0x1644d08037007a 0x391c7c290288047 0xf68358022806f) (w 0x252c00080d51335 0x25e401e82610a16 0x8c01381490dfe 0x1961958966804f))) (q (q (w 0x192036d0190045 0x26e45fc88e91486 0x1b47d58a0d12ce 0x40a43b783b10d7e) (w 0x9840018bf10102 0x8c4a580010efa 0x28f2032c027007a 0x4814437406d8efa)) (q (w 0x1ce39882d111c6 0x142c62f8dbd1371 0x1c435f920510de 0x3eac03990290ede) (w 0x238c4748a4f00da 0x1d8400180650e62 0x8c000877d04c2 0x238a013c027007a))))) (q (q (q (q (w 0x2fc413080031b26 0x8c44bc8291006e 0xf44a5802710ca 0xf400087310046) (w 0x28c4437402780b2 0xb2201bc72f11c6 0x1642032ca330796 0x185c4c98be30212)) (q (w 0x2ab401b899700a6 0x238459d88e3108a 0x14844c740378e5e 0x265c0298be305de) (w 0x1cbc4718aad006e 0x252c1308991006a 0xe5a01bc2611b22 0x181c53c848d10d6))) (q (q (w 0x26645bf8527051e 0x1244cb805312c6 0x364285881711c2 0x1cbc4718aad1322) (w 0xd44a58261006e 0x9c01180030e8e 0x8740114003807a 0x2e3a001c0590006)) (q (w 0xea011ceeb086a 0x9e1178465020a 0x97201ac5dd1079 0x2a3c7248e870a1a) (w 0x11f201bc2970c0e 0x1b1c582403d8ada 0xc4cf40498bae 0x1b619a80e480a7)))) (q (q (q (w 0x1daa038c9c311c5 0x1b4c30c8d05086a 0x1c6038872a80e7 0xa5471484f31e39) (w 0x38245c68d4f1c92 0x2b544318b01134e 0x238c43c872b11c6 0x2542fd40778e66)) (q (w 0x2562b080818a0a 0x27e07f8cdf00e9 0x315c0cf832700d1 0x386c481854b032e) (w 0x382c259828f052a 0x218c59d88171c92 0x3d3c0ff88e315aa 0x23a452788e1154a))) (q (q (w 0x104401440698e56 0x945c688490f1e 0x2b640918a888053 0x145401440b98726) (w 0xf947db40298a26 0x2e344818d2d0f1e 0x21142ed89d31d3e 0x2b544318e5b008a)) (q (w 0x323a061ce0b1e9e 0x3162f28b53028e 0x2e43d583290025 0x240c3de84571ae6) (w 0x145458e8721018a 0x2d3c21480690a26 0x7fc4718ad510c6 0x293c4708aa51e9e)))))))) (q (q (q (q (q (q (q (w 0x1192009c72b11d2 0x4444e98cdf00ea 0x218c79780da80eb 0x2ab456a887910de) (w 0x170446d40d19602 0x182c1af806481ab 0x342032c71d0c1a 0x1cbc471871f0e42)) (q (w 0x344032807681a3 0x2ab440b8ad510c6 0x14c000872f11c6 0x19602c89911296) (w 0x12cc212826916dd 0x2a942888e9f1d9a 0x8ec19640779676 0x346092862d17d2))) (q (q (w 0x36628286590ee5 0x3b3206dc6d30c32 0x39655280771cc6 0x3361db8e5f0199) (w 0x11f420b91630059 0x141432d8017019e 0x141401e40cf8ada 0x343c524403d8cb2)) (q (w 0x70c00281cb0c1a 0x67c12d828303d2 0x361c2ef8fb481d3 0x26340da87491426) (w 0x67c07481e9158e 0x23a440088171602 0x1a7c4708a27154a 0x1ed442387f9146e)))) (q (q (q (w 0x1aa43dc88130506 0x1cb44718ad513a6 0x24c4074816b0d56 0x23a440088171602) (w 0x1fe44708a27154a 0x1ed442387b91026 0x1cb44718ad513a6 0x14c31a86ab0d52)) (q (w 0x3ae4a580650a3a 0x1042ef8e611609 0x38e44c68b2d1426 0x2294074825b0e3a) (w 0x20044228817033e 0x23845138aa511d2 0x204c3fc8b8d146e 0x218c3da88470f72))) (q (q (w 0x238c58085b315aa 0x24c447285b50e5a 0x3ac02986350a3a 0x1064d0894b00ca) (w 0x1444072814b1d3d 0x2dba072cb3b154a 0x3b3441684b311ce 0x2cec55285110bb6)) (q (w 0xae4074c6351326 0x3ae2f480650a3a 0x9546dd80b10aa5 0x2a04369875f021e) (w 0xae44cd40b18cb6 0x3ac2ac80b101e3 0x3ae2f480650a3a 0x2ea079cfcb0d25))))) (q (q (q (q (w 0x1a74369871109de 0x3ac05984f7009e 0x23ac56a889f0cb6 0x1044a588e311c2) (w 0x106396800300a6 0x17a439682b911c5 0x27cc4fc80650a3a 0x2ee001894b01de)) (q (w 0xc4fc8a5d13c9 0x27e4077919f0176 0xd92020c0030082 0x1ed42e988471036) (w 0x2ee09284b7075e 0x2ea412b84b31075 0x453458c82690332 0x18b452982c881d7))) (q (q (w 0x174c0cd801f01d6 0x2c041d78b8d0f6a 0x2cec5138aa5102e 0x1d2c092886311c2) (w 0x1cbc4718ad50e9a 0x426165897881d7 0x42e34e919f011a 0x1d344988e5d075d)) (q (w 0x238c5808ad510c6 0x42c086c72d11ca 0x252c032851d00a6 0x2a8408a410b8bd2) (w 0x1a4c0a786591f96 0x467c30c86d30d2a 0x16f4075410f8d3a 0x79a075c993132e)))) (q (q (q (w 0x232471c8031106a 0x67c8f7825b114a 0x227c1c88931171a 0x2c0440b8801154a) (w 0x23ac47a85bd0b7e 0x239447188e911c2 0x14c087872d021a 0x18d428e810b0166)) (q (w 0xc03280411296 0xf141a381588063 0x4161548105016a 0x206067856d0101) (w 0x8ca058c5590161 0x1b4c05880cf8c32 0x1948bb80812342 0x204032410b8cb6))) (q (q (w 0x1cbc07888e28103 0x17a4032851d01e3 0x337c0178222821b 0x43430c808d0162) (w 0x42c043904f0102 0xbe32d80651296 0x264c4cd80bb19e5 0x2c048cf912b11ea)) (q (w 0x23ac44f88e11676 0x1cbc4718ad510c6 0x3fc1c291e08103 0x1a7466f88f50446) (w 0x18643698023011a 0x238c02289790102 0x14742278c470e5e 0x236084894a8047)))))) (q (q (q (q (q (w 0x467c04080eb11c9 0x413c00a821a8103 0x5632d81cf020a 0x1ecc0cc82131719) (w 0x440c024828f1c7e 0x266c4b18f191e2a 0x2b543df8aa5144e 0x2bdc1c883931602)) (q (w 0x23d407888e311c2 0x467c04080150e5e 0xd3403280230a3a 0x2060798710802b) (w 0x5430c8169004d 0xbc0598023011a 0x252c032865b00a6 0x268400180310082))) (q (q (w 0x21ac1478206802b 0x8e47188e110de 0xae4008831b130d 0x147439688e3008a) (w 0x14c00a894b00ca 0x44027402f8bd2 0x1cb44718ad504c2 0xbc02980150063)) (q (w 0x8e0018022802b 0x29b43b383510955 0x2a947d088890e9a 0x6dc5808ad50f7e) (w 0x16c47188e10372 0x3f5439688af160a 0x257c4ab89591256 0x24fa017d19f002a)))) (q (q (q (w 0x1cb445288e30572 0x1474017919f17e2 0x14c00a85e900ca 0xd601a8e9e805f) (w 0x144443782950185 0xa403440418c0e 0x264c009c6070026 0x1474498819f19b6)) (q (w 0x396c56a88630bd2 0xf0c02b85388053 0xfac0f490d90366 0x204480889630506) (w 0x90451b8137131a 0x1a741fe897900ea 0x2c040cf8c0d1532 0x3d3c56a8863008a))) (q (q (w 0x24c400185591cb6 0x200403289990052 0x289c55288e9149e 0x5439688e311c2) (w 0x2684029894b005e 0x240c69f8eaa8053 0x28ac30381ff1cb6 0xe3c508402f95aa)) (q (w 0x23a452788e3005e 0x13e39688e1154a 0x1aac3a6823b0c59 0x16e00a899880af) (w 0x41444b1804d21b1 0x4dc2f0898d2022 0x274c4cd89931206 0x252c4bc82b90082))))) (q (q (q (q (w 0x289c2f4851d009e 0x2c0456a80571676 0x293c30381ff11c6 0x1cb44708aa511d2) (w 0x1d604f84648083 0x11415c89791336 0x17a428e80411296 0x16c4d0872d11c6)) (q (w 0xa6029802900ca 0x396c56a88630025 0x1a2009c72d11c6 0x4e00980b90e42) (w 0x273428880230e65 0xc008860704c2 0x544a589990f8e 0x8e014878300ca))) (q (q (w 0x8c8cf89db07d9 0x8e01480110f06 0x2712014c1850205 0x1e3a009c6070026) (w 0x65454c883507c2 0x16a40444041833e 0x1a6358807a80b7 0x1c841a980411879)) (q (w 0x16a424585948083 0x534030407b8a2e 0x16c00f809f07b6 0x25e44b182a910de) (w 0x9a00fc003008a 0x10403d8931009a 0x50c10b9051003e 0x25e44b186bf0762)))) (q (q (q (w 0x2c143b48ca51336 0x7fc42288170bb2 0x26345c680451e9e 0x2a944748a4f0482) (w 0x1ed43e588e1144e 0x9443387b9101a 0x181c58080571cb6 0x265c39688e315aa)) (q (w 0x2b5466b8996803f 0x7a012c72d11c6 0x34c200fc0250a3a 0x17642fa8993018a) (w 0x904748801f0026 0x147402b8e5b004a 0x227c4718ad51602 0x293c30381ff11d6))) (q (q (w 0x1cb44708aa511d2 0x26844a58003133e 0x544cc802300ca 0x32bc15c89de8027) (w 0x238c4cf8ad5233e 0x8c032851d0e5a 0x4c008894b04c2 0xc4c540138006)) (q (w 0x7e00186bc802b 0x278a011c00313f1 0xc4f540258006 0x10600189be804f) (w 0x2ca022c00312e9 0xc70e404d8006 0x18600190b880b7 0x34e2032c0032265))))))) (q (q (q (q (q (q (w 0xc52c407b8006 0x2360018a648113 0x22059c0030a5d 0x3f2c05140038006) (w 0x186475b86930102 0x320c2fc40098da6 0x27c117805e8103 0x3c4c5c6405f810e)) (q (w 0x6c44c940878dc6 0x271c5d789c88147 0x2d410f90d48173 0x3e479b81810aae) (w 0x2a40be40b5845e 0x2ee3fb803b02ca 0x21a061c1cd1b55 0x333412040c581ca))) (q (q (w 0x3ab2075cad51646 0xbe01780f1871e 0x26da079c5e51afd 0x3fe657874b0b5e) (w 0x602c80010025 0xc2c3954013856a 0x26644bc89a1132e 0x4262d4815c820b)) (q (w 0x3c72082c10500a5 0x1f841f1835d1ba2 0x1edc0238093101a 0x33347be8ccb0066) (w 0x2b2c3b38af11d4a 0x23844188aa5144e 0xa5c0df872d11c6 0x9402280650c0e)))) (q (q (q (w 0x9601380150046 0xce7c590c308c9 0x45b407c80950fad 0x41400085590a66) (w 0x26840278998808f 0x212023c979008e 0x19600081ab034e 0x14da023c04700a5)) (q (w 0x265a019c5590066 0x23a4527897901d6 0x422c35588e1154a 0x26644d088e315aa) (w 0x21602980470e5a 0x101c5c6851f03dd 0x1d347d0838f075e 0x2b5402b88e111ca))) (q (q (w 0x1cb44718b010c0e 0x249c03180208127 0x8628585af1cfa 0x15442a99011227d) (w 0x1a7405a85611f16 0x1cb44718e5b0126 0x24c8cf804f0bd2 0x238c72d8979009e)) (q (w 0x266404285e90e5a 0x324404a40639342 0x18e0318052810b 0x3a0204ace5f0bcd) (w 0x25205ac0131306 0x270a04ace3f15e2 0x25467840218042 0xedc14b8aa5144e))))) (q (q (q (q (w 0x2384437850b012b 0x17a414b872d11c6 0x9402080450c0e 0x14fc01380150046) (w 0x258a00ac063008e 0x28ac02780eb012a 0x238456a8a4f154a 0x14fc39688e311d2)) (q (w 0x2664031801512f2 0x15b417940159342 0x1b0c05240238002 0x285c70d863d1a2a) (w 0x3e046f983b5037a 0x2cec28a8513148a 0x23844378a4f144e 0x25c39888e311d2))) (q (q (w 0x1d8c2a34025852e 0x5ec70d83610c7a 0x20c4303886f124e 0x5e458e40279676) (w 0x1c842a1821506c6 0x24540658091004e 0x46408f899722da 0x201c1c78ad90246)) (q (w 0x264c0798a130482 0x13c07580930d3e 0x396c418801512f2 0x2b5402b88eb0fb2) (w 0x7fc7a788e31602 0x2a9430388e9149e 0x9e000872d11c2 0x3cc120809d1321)))) (q (q (q (w 0x15c01389791326 0x2c0456a8a4f154a 0x1cb447188e911c2 0x26844cc80150c0e) (w 0x5b48c18ff0802b 0x9e00080f90302 0x42200ac01500a5 0x9ec4b840418026)) (q (w 0x1163b38a1d1a7e 0x4c023c0570729 0x1dd45ee8550809f 0x26447240638ab2) (w 0x541308091a33e 0x2568b680008127 0x964c980251229 0x10f405b81ed0101))) (q (q (w 0x154403183ab02ae 0x18e3c185591592 0x25844bf806b12f5 0x1ac012896280d7) (w 0x293c02a806303ea 0x254130876111d2 0x540088bf10126 0x41b400040258e5a)) (q (w 0x18e04488e480ab 0x467c012801504c2 0x14c4cc80150022 0x2e347318922802b) (w 0x3c545918073229a 0x247c48d80f31456 0x238c56a89291226 0x311c39788e1154a)))))) (q (q (q (q (q (w 0x3244654025802a 0x2035c0830662 0x116c29c407397aa 0x10d412690d708c2) (w 0x27a43af8fbf03aa 0x196430c86d31452 0x1b1c27a40818002 0x185c8a385bd11ce)) (q (w 0x25e41c689a1132e 0x467c3a6899b024a 0x1cc01280812256 0x23ac56a8aa5113e) (w 0x311c39788e311c2 0x960268015089e 0x5407082250e5d 0x1c4c46f828a8103))) (q (q (w 0x18643698a291f7e 0x422c34e88bb0cb2 0x9439788e315aa 0x52012c04d002a) (w 0x20401282a7188e 0x960188025054e 0xa8432c806d00d5 0xcbc07d40318002)) (q (w 0x17ea035c001039e 0x8c0ea8e69068e 0x15b415085050cb2 0xc400c812f0002) (w 0x1192018c06b0ada 0x15a43af8435035a 0x19644f481d50c32 0x1d2c34e80d880db)))) (q (q (q (w 0x1864369806d0112 0x83a036c03100d6 0x142410288e70d92 0xe344c9899101e6) (w 0x238455287bf12f2 0x23d4092872f11c6 0x2244cd80819342 0x49c036919f2256)) (q (w 0xc439788e315aa 0xea018c015004a 0x2682036d04f2076 0x9540114093a3ce) (w 0x2afc04986bf0cb2 0x24e00a80250062 0x15b431f8cdf01b5 0x74c01140978002))) (q (q (w 0x11d488c83e70516 0x20c28286590ada 0x15b42fd40238002 0x8c38a904f02ca) (w 0x2602011c5050cb2 0x11d488c8023017e 0x24c28286590ada 0x400a80250062)) (q (w 0x406e802c8047 0x9441298f56814b 0x7a052c001014a 0x2fc01e84170c4e) (w 0x8c02d80a50032 0x11d488c8093012e 0x141400a86590ada 0x660008031004a))))) (q (q (q (q (w 0x186434a8dc713d1 0x19640ef82890da6 0x8e0128505002a 0x10d40368e8501bd) (w 0x5c3d18fc5025e 0x141432c857b0676 0x286c040403d8002 0x16e00a8019004a)) (q (w 0x266c56a912b0112 0x467c036c72f11c6 0x26ca011c0190046 0x99c8098c8d0072) (w 0x23844b18a2705f6 0x1fc455f872f23ce 0x19b407080ef19be 0x2fac01280150c6a))) (q (q (w 0x401180190062 0x11f4263801e8073 0x15ec19d80170e16 0x1b2049c0010a0a) (w 0x64011869d0072 0x2b54040874a8047 0x467c39788e31336 0x9406d8a1b0073)) (q (w 0x1b600a80190046 0x20656a80892255 0x36c39788e300da 0x540118019004a) (w 0xe47a08cde8047 0x5401185210af6 0x18c01285050032 0xe6011869d0032)))) (q (q (q (w 0x1964070820d05f5 0x289c018896317d6 0x5401c872f11c2 0x266c040805a8063) (w 0x238c56a874b0062 0x64011869d0e5e 0xf440a880e68033 0x4ac01587751db2)) (q (w 0x1e0c183827d1436 0x9428280190db6 0x265a00cc001002a 0xa5c06640239eda) (w 0x1b4c32d80ce804b 0x2c44742910a8063 0x43728f7103aa 0x1a3408981ae8073))) (q (q (w 0x16e00a80010c32 0x1a540d781890251 0x430c868d0272 0xec03c80f480c7) (w 0x2d2c12a85411da2 0x1b4c30c865b1dae 0x26ca036c00119be 0x1de4d189c100ee)) (q (w 0x435c0fb81f105c9 0x15040268fcf2232 0x2c45a589e904aa 0x4436986190cb6) (w 0x1a7403140798002 0x6403c86d309ee 0x1cb44718ad5002a 0x18fc66f80628103))))))))) (q (q (q (q (q (q (q (w 0x6403c80810ab2 0x400a86d300b6 0x25ec3cf897c80c7 0x28ac010899080f3) (w 0x18c03c88e1155a 0x6439688e315aa 0x3a400a402180b6 0x8439688e10cda)) (q (w 0x8600889a100b6 0x25c202dcc290001 0x398c0224025804a 0x2fa46668049171a) (w 0x2c04092860901a2 0x1cb44708aa511c6 0x5431a8025071a 0x1cb44708a27154a))) (q (q (w 0x76a012c021233e 0x1246668b8d02b6 0x239401289a0808b 0x1cb44718ad50e9a) (w 0x964bc8021233e 0x26844cb8f150089 0x23845528979071a 0x2b543a681251336)) (q (w 0x467c472872d11c6 0xcc01240458042 0x35a012c51d008a 0x33cc06883fd0bd2) (w 0x44ac000851d0c12 0x238c4cd8b0115aa 0x64012872f11ea 0x44e2012c021233e)))) (q (q (q (w 0x8404885591502 0x9400080150d1a 0x268406289928067 0x266c4bc838d131e) (w 0x23842da8ad50e9a 0x18d439688e511c6 0x848cf8019002a 0x2642012c033004a)) (q (w 0x266c4c780338bc6 0x2b0c022d19f1602 0x660108019004a 0x8404887831871) (w 0x14c00a801904c2 0x666a480d0802b 0x2642010c04516a9 0x9639589970362))) (q (q (w 0xc5c79f80271335 0x439588e3002a 0x25e2013c0010542 0x2b545278aa5005e) (w 0x1cac47188e911c2 0x26844cc8027005f 0x5145174027820a 0x34fc002817516a6)) (q (w 0x2744c28241047a 0x181c53d85c51456 0x2ab458089791322 0x293c471883115aa) (w 0x1cac4708aa511d2 0x214024c98f0026 0x9c017899903c6 0xbe08289a11332))))) (q (q (q (q (w 0x28ac0798e450481 0x2b544bc89931322 0x23845278aa5155a 0x268439588e311d2) (w 0x14c013802f1332 0x3cc72d8544804f 0x25e44c88a2b151e 0x2a947548ad5155a)) (q (w 0x266439588e311c2 0x32444c9809500a6 0x41401380ed1342 0x1540334027802a) (w 0x289c01b402f802a 0x238408385d7154a 0x1cac2dc8b5311c6 0x25e44cc899712c6))) (q (q (w 0xbc4c880150646 0x154a017c53f00a6 0x1243d18667014e 0x2542b281e31332) (w 0xbc887806700a6 0x2682017c001002a 0x45b40334037850e 0xbc01b859f0002)) (q (w 0x540138beb1342 0x3945158086804f 0x270c4d989a300ee 0x238c4708ad501e2) (w 0x9c31a80790e56 0xde0ec8000805f 0x428c0568adb0071 0xc5c01b80ed1ada)))) (q (q (q (w 0x41508027002a 0x3f402e8fde806f 0x2af48518ec102ae 0x196c03581cf2096) (w 0x35a01cc0010542 0x340ea80fb0832 0x20c41988cb00c2 0x268407682a1004a)) (q (w 0x9c01c80531326 0x401b8015062e 0x15a40b285fa801b 0x17432c85050af6) (w 0x96474240258002 0xc440458cdf03aa 0x5040b280a900fe 0x114369822f11de))) (q (q (w 0x74017872b11c6 0x3044d082a1004a 0x34076809500a6 0xc5c01380370072) (w 0x3fa006c001002a 0x1684000401d96ae 0x22ec34e85c6804b 0x8ac4828ad52116)) (q (w 0x30c7e2870b1a02 0x14845ea80170c2e 0x196c0298067062e 0xde0008015221e) (w 0x7a01cc24b0a0d 0x1c64388828900da 0x433200fc65b0072 0x4464742801f00c2)))))) (q (q (q (q (q (w 0x432d854104aa 0x548878067169a 0x9c0268299006e 0x7e00689a117d6) (w 0x1fc401e8cdf0125 0x8d201bc0010cb6 0x443c033865b0aca 0xc40224039802a)) (q (w 0xc8c017872b11c6 0x19c0298095006e 0x268400f8039221e 0x3600a800d004e) (w 0x47208f3d1799 0x9e5ab84f6803f 0x341308053233e 0xae00680110056))) (q (q (w 0x14c006802704c1 0x4029919f22da 0x14c00680110042 0xc5c00f40218056) (w 0x266c30480670542 0x448cf80150042 0x360298001001a 0x23d45f48125008d)) (q (w 0xd348cf912b17e2 0x238c5808ad5001a 0x2f0a00ac0130e5a 0x2d2010c3950476) (w 0x58a013caad15aa 0x341c28ef300d2 0x439588e315aa 0xf14014803a8057)))) (q (q (q (w 0x4006809f15da 0x2a9401591910053 0x3c5a017c72b11c2 0x2f441af87b50086) (w 0x23472286ab1856 0xbc4e780b305a2 0x1cac4718aad15aa 0x4744c880130182)) (q (w 0x45ea893d00d6 0x45ea8990805f 0x55c0c084ce8063 0x2bb41ec81510206) (w 0xcec151802b097a 0x3404f8bd5005e 0x1ac4135402f8002 0x8a454986211de6))) (q (q (w 0x3404f802f0073 0x238c56a8e2b0002 0x922017c0310e56 0x1a440c0868b004a) (w 0x119420a8190804b 0x20cc4208ef30a76 0xa2018c0010106 0x3404f87f70056)) (q (w 0x40d381348077 0x476c019807a807b 0x238c5808ad52256 0xec019d19f0e56) (w 0xbc00680310077 0x10e8cf8e408063 0x387c1c28ef300d2 0x419d800d0546))))) (q (q (q (q (w 0x55c35f8024808b 0xec41ec87670206 0xac0e284bd15da 0x2a94006809f0546) (w 0x96000872b11c2 0xae000809f0071 0xcc012c00d004a 0xbc01880451342)) (q (w 0x27c11780ba805f 0x26ac0bb8d8c8063 0x2e1c28f904d135a 0x6406a8bcd00ae) (w 0x44ac0928b0117e2 0x390439588e315aa 0x54a00cc013233e 0x196c6758abd00ba))) (q (q (w 0xc400c80010676 0x45b42f481e301c6 0x66000800d005e 0xcec00b870b00dd) (w 0x2e12018c0010cce 0x15ec282847d07fa 0xdc5f88667002e 0x340178031233e)) (q (w 0xc604d80d0802f 0x8ec4b280ab1c91 0x103420385250796 0x49411b851f1786) (w 0xc400985c11c82 0x238c5808ad52256 0x17a40f18e410e56 0x3403a919f22da)))) (q (q (q (w 0xbc00c80170002 0x1c44c8401780a6 0xe1404c8e548033 0xcec00682a31c3e) (w 0x30400c402f8002 0xbe00b802f0067 0x264201bc0711381 0x304038800122da)) (q (w 0x5e0298017005e 0x264449e80a3132d 0xa12017c0730e56 0x8a01cc569078a) (w 0x443c4c88025233e 0xd345f480468047 0x18243a58125001a 0xbc01140258026))) (q (q (w 0x3bca017c01700e6 0x4006883301ba 0x196402e8038808b 0x11602280328073) (w 0x30439681bb132d 0x5c0178045221e 0xac021402f9342 0xcc441988cb070a)) (q (w 0x4041800d0546 0x41b415780d68057 0xec021c02f0002 0x10c4d08023005e) (w 0x1f5c3a24023802e 0x390434e919f0a76 0x20cc4658183070a 0x3415183310dbe))))))) (q (q (q (q (q (q (w 0x277201dc0010106 0x42d4906d0016 0x2024158896a8017 0x3d5c0c1837b10f6) (w 0x263c0058ad9070a 0x2cec026800d0546 0xec887872b11c2 0x5c017807d0046)) (q (w 0x2844e7400b8002 0x26c44f68977027e 0x1cac041800b128a 0x400b802f0076) (w 0x44ac34e80088017 0x2b5400580990e96 0x134006872b11c6 0x8c00c8023005e))) (q (q (w 0xe400040098182 0x1a7406d919e8017 0xd34023401991ca 0x238c5808ad5001a) (w 0x467c7208bf10e56 0x49401885c10026 0x3402f919f1c82 0x1cac4718b010bd2)) (q (w 0x27c3fb80288047 0xa672a912b070a 0x238c56a800d0046 0x1cc004800b0e56) (w 0x944cd400b801a 0x467c47a8023a33e 0x2b54580800d00ea 0x96887872f11c6)))) (q (q (q (w 0x114005c0170016 0x242bd8f00805f 0x4ec50940398002 0x45c2f0852d0b2e) (w 0xc946f584af0242 0x26644b183950a16 0x8fc006834d1322 0x211455686a90026)) (q (w 0x2394552910f15b2 0x22447188e115ee 0x6201dd10f0e5a 0xdc887803b0112) (w 0x304005802f0072 0x32005c009002e 0x1cac4718ad50052 0x341a680208033))) (q (q (w 0x49401885c10026 0x6402f919f0e9a 0x2b5458085e9001a 0x24015872b11c6) (w 0x7e200cc0170016 0x1f5c2638745233e 0xe14779853d07fa 0x20cc46581930306)) (q (w 0xa8c04185710dbe 0xcc0008331001a 0x2c00480170032 0x2604a80088017) (w 0x5c00580330049 0xe62004c0530012 0x400682a31eb2 0x32bc15d89de8017))))) (q (q (q (q (w 0x238c7ab8ad50326 0x443c47a872f070a 0xc13082a30016 0x24008919f001a) (w 0x9848cf801d0002 0xc6c02980090022 0x2004c009001a 0xb74000400b865e)) (q (w 0x6616f8000802f 0x200ec2a30001 0xb8400040219de6 0xa60698000804b) (w 0x4132015c0130729 0x714000402f8026 0xce31f80008063 0x201bc42f0001))) (q (q (w 0x460c00040398d1a 0x10e17980008077 0x2022c26d0001 0x9c40004047a272) (w 0x6e00d80008093 0x8da000c0bd0001 0x1d400640138026 0xc0a02ed19f00ab)) (q (w 0x187c024830f0076 0x2c01e8c4d015e 0xefc3b4403b803a 0x5c00d403d8bc2) (w 0x194012800d003a 0x1044cb85591c4a 0x4442da8ad9070a 0x37ac355803d1206)))) (q (q (q (w 0x238c00e89a112c6 0x2a944748a4f15ee 0x467c01d872d11c2 0x5e02e8999001a) (w 0x26646f58f4f0069 0xd344d089151326 0x264c3a98009001a 0x9600489a1122a)) (q (w 0x293c5528b3b002e 0x17439688e911c2 0x3401d8066802f 0x2cec01240358012) (w 0x23a44708a4f154a 0x5c01a80258e56 0x467c008805d233e 0xd62ac8996802f))) (q (q (w 0x16a400983fd0a66 0x1d3447285b50b66 0x19c4718b0115aa 0x3401d80752166) (w 0xee00b81e30012 0x7401ec00b003d 0x1060068bf1002e 0x1e6c28d817710dd)) (q (w 0x18b402b8be9005e 0x2b543a681251602 0x42cc03388e311ca 0x14740f180090082) (w 0x1065f8853f002e 0x1cb447180510a65 0x3400e801e80a3 0x16a401a400b8016)))))) (q (q (q (q (q (w 0x2c03388e500a2 0x2401d8bf10082 0x9402a400b802e 0x113c208401f8016) (w 0xbc0478847000a 0x4c31680510f6a 0x49428e800900ae 0x265c2de88e50e9a)) (q (w 0x2b5403388e517e2 0x2485988e31602 0x144405c89ce800b 0x1ea400285e901a2) (w 0x18b4017817302ee 0x1d340928be900ae 0x23845808ad5149e 0x42cc47288e311d2))) (q (q (w 0x2fc428e800900ce 0x7400f8bf1007a 0x2c00b81e3001a 0x29c2009c011000b) (w 0x5d43d485110b16 0x18b402b802f02ee 0x2b543df85b50b66 0x239447188e11602)) (q (w 0x2fc400180672166 0x78c004800d0026 0x14130800b002e 0x8fc25c8026800b) (w 0x1cac72a88a911c6 0x142c2d7800d069a 0x238c56a85af0e96 0x1704027400b8e56)))) (q (q (q (w 0x2c0456a912b0b86 0xd343958e4111c6 0x4e5f8919f001a 0x14005c00b1321) (w 0x4c4c8401780aa 0x5ba002c017000a 0x114021802d0442 0x1f407b87108027)) (q (w 0x40466f80012022 0x2abc0039105001e 0x3400e895b015e 0x60c0144001809a) (w 0xe140248cbd10f6 0x744728ad90d3a 0x2405f80ed001a 0x140008099000a))) (q (q (w 0x11a000c00d00ea 0x3400e895b155e 0x38f400c887a800f 0x4c31080c70452) (w 0x1c0258e250a66 0x42ac803319be 0x60068005003a 0x8401881830035)) (q (w 0x9400e8069013e 0x600680050002 0x6000800b00a9 0x1400480ed0029) (w 0xd3402740018002 0x448cf874d001a 0x23942da85b317e2 0x238c56a8b0104c2))))) (q (q (q (w 0x340018d130e5a 0x448cf80050012 0xfc01540018002 0x7452080008007) (w 0x2c040118005801a 0x2485988e315aa 0x39041c28037000f 0x432d8005233e)) (q (w 0xe430d82028017 0x2b543a6800700b6 0x2c076872d11c6 0x4002919f0012) (w 0xc4cd4001801a 0x49400085b31262 0x238c5808ad50e9a 0x2c076872d11ca))) (q (w 0x467c004800d069a 0x2c8053000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h105 h110 h111 h114 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R u1 Z15 1),(R u1 Z15 1)⟩,Z998,(R u50 Z1696 50),(R Z2486 u111 111)⟩,⟨⟨Z460,Z3719,Z460,Z460⟩,Z1163,Z1860,(R Z2726 u61 61)⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,Z1351,(R u120 Z2049 120),(R u120 Z2894 120)⟩,⟨⟨(R u65 Z821 65),Z4081,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1479 u125 125),Z2271,Z3296⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3572,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1039,Z1748,(R u121 Z2532 121)⟩,⟨⟨(R Z500 u3 3),Z3763,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u121 Z1246 121),Z1895,(R u50 Z2759 50)⟩,⟨⟨(R u6 Z650 6),Z4026,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1384,Z2124,(R u57 Z2928 57)⟩,⟨⟨(R u50 Z863 50),(R (R Z4101 u32 32) u96 96),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1517,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3333⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3613,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1086 70),Z1786,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z527,Z3811,Z527,Z527⟩,Z1281,(R u70 Z1941 70),Z2817⟩,⟨⟨(R u7 Z697 7),Z4045,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,Z2181,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z919 u3 3),Z4122,(R Z919 u3 3),(R Z919 u3 3)⟩,(R Z1555 u32 32),Z2346,Z3385⟩⟩,⟨⟨⟨Z424,Z3665,Z424,Z424⟩,(R u7 Z1124 7),Z1830,Z2683⟩,⟨⟨Z576,Z3858,Z576,Z576⟩,(R Z1317 u122 122),(R u71 Z1988 71),(R u120 Z2840 120)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4063,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1452 u61 61),Z2254,Z3211⟩,⟨⟨(R Z950 u67 67),Z4144,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u1 Z1649 1),Z2398,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,Z1704,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R Z469 u66 66),Z3733,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u120 Z1202 120),(R Z1874 u5 5),Z2733⟩,⟨⟨(R Z627 u69 69),Z3884,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1360,(R u57 Z2067 57),(R u120 Z2902 120)⟩,⟨⟨(R u65 Z830 65),Z4087,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,Z2276,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3578,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1048,Z1754,(R u50 Z2551 50)⟩,⟨⟨Z506,Z3780,Z506,Z506⟩,(R u121 Z1255 121),(R u6 Z1909 6),(R u50 Z2770 50)⟩,⟨⟨(R u70 Z661 70),Z4031,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1391,(R (R Z2140 u44 44) u58 58),Z3052⟩,⟨⟨Z876,Z4105,Z876,Z876⟩,(R Z1529 u96 96),Z2332,Z3341⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3641,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1095 70),(R Z1796 u67 67),Z2636⟩,⟨⟨Z538,Z3818,Z538,Z538⟩,(R Z1293 u58 58),(R Z1952 u110 110),Z2821⟩,⟨⟨(R u7 Z704 7),Z4049,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1426 u96 96),(R (R Z2193 u44 44) u59 59),Z3178⟩,⟨⟨Z928,Z4127,Z928,Z928⟩,Z1575,Z2383,Z3413⟩⟩,⟨⟨⟨Z433,Z3689,Z433,Z433⟩,(R u7 Z1130 7),Z1835,Z2693⟩,⟨⟨Z580,Z3862,Z580,Z580⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z2845⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4067,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1456,Z2258,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z973 u52 52),Z4155,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1656 1),Z2435,Z3472⟩⟩⟩,⟨⟨⟨⟨Z161,Z3546,Z161,Z161⟩,Z1022,(R Z1715 u2 2),(R u57 Z2502 57)⟩,⟨⟨Z478,Z3746,Z478,Z478⟩,(R u57 Z1223 57),Z1880,Z2745⟩,⟨⟨Z633,Z4017,Z633,Z633⟩,(R Z1372 u123 123),(R u57 Z2076 57),(R u120 Z2906 120)⟩,⟨⟨Z840,(R (R Z4091 u32 32) u96 96),Z840,Z840⟩,Z1499,(R Z2297 u61 61),Z3318⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3591,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1063 6),(R Z1769 u3 3),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z513,Z3786,Z513,Z513⟩,(R u121 Z1261 121),(R u6 Z1918 6),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z673 70),(R (R Z4035 u32 32) u96 96),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1404,Z2158,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4112,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1534,Z2336,Z3372⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3651,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1102 70),Z1803,(R Z2644 u123 123)⟩,⟨⟨Z556,Z3830,Z556,Z556⟩,Z1297,(R u7 Z1967 7),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z720 71),Z4053,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,(R (R (R Z2217 u105 105) u111 111) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z935,Z4132,Z935,Z935⟩,(R Z1581 u96 96),Z2387,Z3424⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3707,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1146 71),Z1840,Z2707⟩,⟨⟨(R Z601 u5 5),Z3868,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1336,Z2016,Z2850⟩,⟨⟨Z792,Z4072,Z792,Z792⟩,Z1462,Z2262,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z978,Z4160,Z978,Z978⟩,(R u65 Z1673 65),(R (R Z2458 u44 44) u64 64),Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3566,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1032,(R (R Z1742 u66 66) u114 114),(R u121 Z2525 121)⟩,⟨⟨Z490,Z3758,Z490,Z490⟩,(R u57 Z1231 57),Z1886,(R Z2751 u125 125)⟩,⟨⟨(R u6 Z642 6),Z4021,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1377,(R u57 Z2083 57),(R u120 Z2910 120)⟩,⟨⟨(R u50 Z854 50),(R (R Z4096 u32 32) u96 96),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1512,(R Z2302 u61 61),Z3325⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3602,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1073 6),Z1778,Z2607⟩,⟨⟨(R Z522 u67 67),Z3801,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1274,(R u6 Z1924 6),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z688 7),Z4039,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1411,(R (R Z2167 u105 105) u122 122),Z3097⟩,⟨⟨Z905,Z4117,Z905,Z905⟩,Z1549,Z2341,Z3378⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3656,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1116 7),(R (R Z1825 u44 44) u52 52),(R u120 Z2679 120)⟩,⟨⟨Z568,Z3839,Z568,Z568⟩,Z1306,(R u7 Z1974 7),(R u120 Z2836 120)⟩,⟨⟨(R Z735 u111 111),Z4058,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1439,Z2250,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z945 u67 67),Z4138,(R Z945 u67 67),(R Z945 u67 67)⟩,(R Z1585 u96 96),Z2392,Z3437⟩⟩,⟨⟨⟨Z453,Z3713,Z453,Z453⟩,(R u71 Z1153 71),Z1849,(R Z2721 u61 61)⟩,⟨⟨Z610,Z3876,Z610,Z610⟩,(R Z1346 u59 59),Z2038,(R u120 Z2889 120)⟩,⟨⟨(R u1 Z804 1),(R (R Z4077 u32 32) u96 96),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1471,Z2266,Z3291⟩,⟨⟨Z985,Z4167,Z985,Z985⟩,(R u65 Z1685 65),(R (R Z2482 u110 110) u111 111),Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3515,(R u1 Z16 1),(R u1 Z16 1)⟩,Z999,Z1698,(R Z2487 u110 110)⟩,⟨⟨Z463,Z3721,Z463,Z463⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),Z1863,Z2727⟩,⟨⟨Z619,Z3881,Z619,Z619⟩,Z1353,(R u120 Z2051 120),(R u120 Z2896 120)⟩,⟨⟨(R u65 Z824 65),Z4082,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1480 u125 125),Z2273,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3574,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1041,Z1749,(R Z2537 u114 114)⟩,⟨⟨Z501,Z3775,Z501,Z501⟩,(R u121 Z1249 121),(R Z1900 u69 69),(R u50 Z2760 50)⟩,⟨⟨(R u6 Z651 6),Z4027,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1385,Z2126,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z866 u2 2),Z4102,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1525,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3335⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3620,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1089 70),Z1789,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z528,Z3813,Z528,Z528⟩,Z1286,(R u70 Z1944 70),Z2818⟩,⟨⟨(R u7 Z700 7),Z4046,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1422 u96 96),Z2185,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z924 u3 3),Z4123,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1571,Z2348,Z3386⟩⟩,⟨⟨⟨Z425,Z3666,Z425,Z425⟩,(R u7 Z1126 7),Z1832,(R u120 Z2690 120)⟩,⟨⟨Z577,Z3859,Z577,Z577⟩,(R Z1318 u122 122),(R u71 Z1991 71),(R u120 Z2841 120)⟩,⟨⟨Z766,(R (R Z4064 u32 32) u96 96),Z766,Z766⟩,(R Z1453 u61 61),Z2255,Z3231⟩,⟨⟨Z951,Z4145,Z951,Z951⟩,(R u1 Z1650 1),Z2399,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3522,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,(R u50 Z1705 50),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R Z472 u66 66),Z3735,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1210 u72 72) u96 96),(R Z1875 u5 5),Z2736⟩,⟨⟨(R Z628 u69 69),Z3885,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1365,(R u57 Z2070 57),(R u120 Z2903 120)⟩,⟨⟨(R u65 Z832 65),Z4088,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1488,Z2281,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3579,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1051 u69 69),Z1760,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z507,Z3782,Z507,Z507⟩,(R u121 Z1257 121),(R u6 Z1912 6),(R u50 Z2771 50)⟩,⟨⟨(R u70 Z664 70),Z4032,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R (R Z2141 u44 44) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z882,Z4107,Z882,Z882⟩,(R Z1530 u96 96),Z2333,Z3351⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3642,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1097 70),(R Z1797 u67 67),Z2639⟩,⟨⟨(R Z550 u44 44),Z3823,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1294 u58 58),Z1958,Z2823⟩,⟨⟨(R u7 Z706 7),(R (R Z4050 u32 32) u96 96),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1427 u96 96),(R (R Z2194 u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z929,Z4129,Z929,Z929⟩,Z1576,Z2384,Z3415⟩⟩,⟨⟨⟨Z434,Z3690,Z434,Z434⟩,(R u71 Z1139 71),Z1836,(R Z2697 u114 114)⟩,⟨⟨Z590,Z3863,Z590,Z590⟩,Z1322,(R u71 Z2003 71),Z2846⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4068,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1457,Z2259,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z975 u52 52),Z4156,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1659 1),Z2439,Z3477⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3550,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1025 u5 5),Z1721,(R u57 Z2503 57)⟩,⟨⟨Z480,Z3749,Z480,Z480⟩,(R u57 Z1225 57),Z1881,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z635 6),Z4018,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1373 u123 123),(R u57 Z2078 57),(R u120 Z2907 120)⟩,⟨⟨Z845,(R (R Z4092 u32 32) u96 96),Z845,Z845⟩,Z1500,(R Z2299 u61 61),Z3319⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3593,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1065 6),Z1774,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z516,Z3787,Z516,Z516⟩,Z1263,(R u6 Z1920 6),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z676 70),Z4036,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1405,(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z898,Z4113,Z898,Z898⟩,Z1545,Z2337,Z3373⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3652,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1103 70),(R (R Z1820 u44 44) u52 52),(R Z2645 u123 123)⟩,⟨⟨Z557,Z3833,Z557,Z557⟩,Z1300,(R u7 Z1968 7),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z723 71),Z4054,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1431,(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z937,Z4134,Z937,Z937⟩,(R Z1582 u96 96),Z2388,Z3425⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3708,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1148 71),Z1841,Z2710⟩,⟨⟨(R Z602 u5 5),Z3873,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1339,Z2022,(R u120 Z2886 120)⟩,⟨⟨(R u1 Z795 1),Z4074,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1465,Z2263,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z980,Z4161,Z980,Z980⟩,(R u65 Z1676 65),(R Z2459 u64 64),Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3568,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1034,(R (R Z1744 u66 66) u114 114),(R u121 Z2528 121)⟩,⟨⟨Z493,Z3759,Z493,Z493⟩,(R u57 Z1232 57),Z1889,(R Z2752 u125 125)⟩,⟨⟨(R u6 Z644 6),Z4022,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1378,Z2086,(R u120 Z2911 120)⟩,⟨⟨Z856,(R (R Z4097 u32 32) u96 96),Z856,Z856⟩,Z1513,(R (R (R (R Z2323 u105 105) u110 110) u111 111) u125 125),Z3327⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3606,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1074 6),Z1780,Z2613⟩,⟨⟨(R Z524 u67 67),Z3803,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1275,(R u6 Z1925 6),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z691 7),Z4040,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3098⟩,⟨⟨Z907,Z4118,Z907,Z907⟩,Z1550,Z2342,Z3380⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3658,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1118 7),Z1826,(R u120 Z2680 120)⟩,⟨⟨Z569,Z3840,Z569,Z569⟩,Z1307,(R u7 Z1976 7),(R u120 Z2837 120)⟩,⟨⟨Z739,Z4060,Z739,Z739⟩,Z1440,Z2251,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R Z947 u67 67),Z4139,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1640,Z2394,Z3441⟩⟩,⟨⟨⟨Z454,Z3715,Z454,Z454⟩,(R u71 Z1155 71),Z1850,(R Z2722 u61 61)⟩,⟨⟨Z612,Z3877,Z612,Z612⟩,(R Z1347 u59 59),(R u120 Z2040 120),(R u120 Z2890 120)⟩,⟨⟨(R u1 Z809 1),Z4078,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1476 u125 125),Z2267,(R u120 Z3292 120)⟩,⟨Z986,(R Z1687 u105 105),(R (R Z2483 u110 110) u111 111),Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1000,(R u50 Z1699 50),Z2488⟩,⟨⟨Z466,Z3722,Z466,Z466⟩,(R u120 Z1193 120),Z1866,Z2729⟩,⟨⟨Z622,Z3882,Z622,Z622⟩,Z1354,(R u120 Z2054 120),(R u120 Z2897 120)⟩,⟨⟨(R u65 Z826 65),Z4084,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1481,Z2274,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3575,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1043,Z1751,(R u50 Z2547 50)⟩,⟨⟨Z503,Z3776,Z503,Z503⟩,(R u121 Z1251 121),(R Z1901 u69 69),Z2761⟩,⟨⟨(R u6 Z653 6),Z4029,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1389,Z2135,(R u121 Z2943 121)⟩,⟨⟨Z872,Z4103,Z872,Z872⟩,Z1526,Z2330,Z3337⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3629,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1091 70),(R Z1794 u67 67),(R Z2620 u59 59)⟩,⟨⟨Z532,Z3816,Z532,Z532⟩,(R Z1291 u58 58),(R u70 Z1947 70),Z2819⟩,⟨⟨(R u7 Z701 7),Z4047,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1423 u96 96),Z2188,(R Z3103 u123 123)⟩,⟨⟨Z925,Z4124,Z925,Z925⟩,Z1572,Z2351,Z3388⟩⟩,⟨⟨⟨Z428,Z3668,Z428,Z428⟩,(R u7 Z1127 7),Z1833,(R u120 Z2691 120)⟩,⟨⟨Z578,Z3860,Z578,Z578⟩,(R Z1319 u122 122),(R u71 Z1994 71),Z2843⟩,⟨⟨Z772,Z4065,Z772,Z772⟩,(R Z1454 u61 61),Z2256,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z954,Z4146,Z954,Z954⟩,(R u1 Z1653 1),Z2401,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,(R u50 Z1707 50),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z474,Z3737,Z474,Z474⟩,Z1216,(R Z1876 u5 5),Z2738⟩,⟨⟨(R Z630 u69 69),Z4015,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1370 u123 123),(R u57 Z2072 57),(R u120 Z2904 120)⟩,⟨⟨(R u65 Z834 65),Z4089,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1490,Z2283,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3581,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1053 u69 69),Z1763,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z510,Z3783,Z510,Z510⟩,(R u121 Z1258 121),(R u6 Z1914 6),(R Z2777 u56 56)⟩,⟨⟨(R u70 Z667 70),Z4033,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1400 u32 32),(R Z2142 u58 58),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4108,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R Z1531 u96 96),Z2334,Z3352⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3644,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1099 70),(R Z1798 u67 67),(R Z2641 u123 123)⟩,⟨⟨(R Z552 u44 44),Z3824,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1295 u58 58),(R u7 Z1962 7),Z2824⟩,⟨⟨(R u71 Z714 71),Z4051,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,(R (R Z2195 u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z931,Z4130,Z931,Z931⟩,Z1578,Z2385,Z3417⟩⟩,⟨⟨⟨Z437,Z3696,Z437,Z437⟩,(R u71 Z1142 71),Z1837,Z2700⟩,⟨⟨Z596,Z3864,Z596,Z596⟩,Z1333,(R Z2005 u111 111),Z2847⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4069,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1459,Z2260,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z976 u52 52),Z4157,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1661,Z2450,Z3486⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3563,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1027 u5 5),Z1724,(R u57 Z2505 57)⟩,⟨⟨Z481,Z3756,Z481,Z481⟩,(R u57 Z1226 57),Z1883,(R Z2748 u125 125)⟩,⟨⟨(R u6 Z638 6),(R (R Z4019 u32 32) u96 96),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1374 u123 123),(R u57 Z2080 57),(R u120 Z2908 120)⟩,⟨⟨Z847,(R (R Z4093 u32 32) u96 96),Z847,Z847⟩,(R Z1502 u32 32),(R Z2300 u61 61),Z3320⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3596,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1067 6),Z1775,Z2594⟩,⟨⟨Z519,Z3789,Z519,Z519⟩,Z1269,(R u6 Z1921 6),Z2787⟩,⟨⟨(R Z682 u110 110),Z4037,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1409,(R (R Z2165 u105 105) u110 110),Z3095⟩,⟨⟨Z900,Z4114,Z900,Z900⟩,Z1546,Z2339,Z3375⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3653,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1105,(R (R Z1823 u44 44) u52 52),(R Z2646 u123 123)⟩,⟨⟨Z561,Z3835,Z561,Z561⟩,Z1301,(R u7 Z1971 7),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z726 71),Z4055,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1433,(R (R Z2220 u105 105) u123 123),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z939,Z4135,Z939,Z939⟩,(R Z1583 u96 96),Z2389,Z3427⟩⟩,⟨⟨⟨Z450,Z3710,Z450,Z450⟩,(R u71 Z1150 71),Z1846,Z2712⟩,⟨⟨Z607,Z3874,Z607,Z607⟩,(R Z1344 u59 59),(R (R Z2034 u8 8) u56 56),(R u120 Z2887 120)⟩,⟨⟨(R u1 Z798 1),Z4075,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1466,Z2264,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z981,Z4165,Z981,Z981⟩,(R u65 Z1679 65),(R (R Z2460 u44 44) u64 64),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3569,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1035,(R (R Z1745 u66 66) u114 114),(R u121 Z2529 121)⟩,⟨⟨(R Z495 u3 3),Z3760,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1234 57),Z1890,Z2753⟩,⟨⟨(R u6 Z647 6),Z4023,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1379,Z2117,(R u57 Z2926 57)⟩,⟨⟨(R u50 Z858 50),(R (R Z4099 u32 32) u96 96),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1514,(R (R (R (R Z2325 u105 105) u110 110) u111 111) u125 125),Z3328⟩⟩,⟨⟨⟨Z368,Z3610,Z368,Z368⟩,(R u6 Z1076 6),Z1783,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z525 u67 67),Z3806,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1277,(R u70 Z1935 70),(R Z2804 u114 114)⟩,⟨⟨(R u7 Z694 7),Z4042,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,(R (R Z2169 u110 110) u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z913,Z4120,Z913,Z913⟩,Z1552,Z2343,Z3382⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3661,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1120 7),Z1828,Z2681⟩,⟨⟨Z574,Z3841,Z574,Z574⟩,Z1309,(R u7 Z1977 7),(R u120 Z2838 120)⟩,⟨⟨Z746,Z4061,Z746,Z746⟩,(R Z1450 u61 61),Z2252,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z948 u67 67),Z4141,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u1 Z1644 1),Z2395,Z3443⟩⟩,⟨⟨⟨Z457,Z3716,Z457,Z457⟩,(R u71 Z1156 71),Z1851,(R Z2724 u61 61)⟩,⟨⟨Z613,Z3878,Z613,Z613⟩,(R Z1348 u59 59),(R u120 Z2043 120),(R u120 Z2891 120)⟩,⟨⟨(R u1 Z811 1),Z4079,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1477 u125 125),Z2268,Z3293⟩,⟨Z992,Z1693,(R (R Z2484 u110 110) u111 111),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3519,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1001,(R u50 Z1701 50),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R Z468 u66 66),Z3724,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u120 Z1196 120),Z1869,Z2730⟩,⟨⟨Z625,Z3883,Z625,Z625⟩,Z1356,(R Z2059 u72 72),(R u120 Z2899 120)⟩,⟨⟨(R u65 Z828 65),Z4085,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1486,Z2275,Z3302⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3577,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1045,Z1752,(R u50 Z2548 50)⟩,⟨⟨Z504,Z3778,Z504,Z504⟩,(R u121 Z1252 121),Z1905,Z2762⟩,⟨⟨Z656,Z4030,Z656,Z656⟩,Z1390,(R (R Z2138 u44 44) u58 58),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z873,Z4104,Z873,Z873⟩,(R Z1528 u96 96),Z2331,Z3339⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3635,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1093 70),(R Z1795 u67 67),Z2633⟩,⟨⟨Z533,Z3817,Z533,Z533⟩,(R Z1292 u58 58),(R u70 Z1950 70),Z2820⟩,⟨⟨(R u7 Z703 7),Z4048,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1424 u96 96),(R (R Z2191 u44 44) u59 59),Z3158⟩,⟨⟨Z926,Z4126,Z926,Z926⟩,Z1573,Z2353,Z3390⟩⟩,⟨⟨⟨Z431,Z3670,Z431,Z431⟩,(R u7 Z1129 7),Z1834,(R u120 Z2692 120)⟩,⟨⟨Z579,Z3861,Z579,Z579⟩,(R Z1320 u122 122),(R u71 Z1997 71),Z2844⟩,⟨⟨Z778,Z4066,Z778,Z778⟩,Z1455,Z2257,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z972,Z4153,Z972,Z972⟩,(R u1 Z1655 1),Z2404,Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3545,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1019,(R u50 Z1710 50),(R u57 Z2499 57)⟩,⟨⟨Z477,Z3739,Z477,Z477⟩,(R u57 Z1220 57),Z1879,Z2739⟩,⟨⟨(R Z631 u69 69),Z4016,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1371 u123 123),(R u57 Z2074 57),(R u120 Z2905 120)⟩,⟨⟨(R u65 Z837 65),(R (R Z4090 u32 32) u96 96),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1491,Z2294,Z3317⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3589,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1057,(R Z1768 u3 3),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z512,Z3784,Z512,Z512⟩,(R u121 Z1260 121),(R u6 Z1915 6),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z670 70),Z4034,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4111,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,(R Z1533 u96 96),Z2335,Z3353⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3645,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1100 70),Z1799,(R Z2642 u123 123)⟩,⟨⟨(R Z553 u44 44),Z3825,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1296,(R u7 Z1965 7),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z717 71),Z4052,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1429,(R Z2196 u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z933,Z4131,Z933,Z933⟩,Z1579,Z2386,Z3422⟩⟩,⟨⟨⟨Z440,Z3703,Z440,Z440⟩,(R u71 Z1144 71),Z1839,Z2703⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,Z1334,Z2011,Z2849⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4071,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1460,Z2261,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R Z977 u52 52),Z4159,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1670 65),(R (R Z2456 u44 44) u64 64),Z3488⟩⟩⟩,⟨⟨⟨⟨Z187,Z3564,Z187,Z187⟩,(R Z1028 u5 5),Z1730,(R u57 Z2506 57)⟩,⟨⟨Z484,Z3757,Z484,Z484⟩,(R u57 Z1229 57),Z1884,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z641 6),Z4020,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1375,(R u57 Z2081 57),(R u120 Z2909 120)⟩,⟨⟨(R u50 Z849 50),(R (R Z4094 u32 32) u96 96),(R u50 Z849 50),(R u50 Z849 50)⟩,(R Z1505 u32 32),(R Z2301 u61 61),Z3321⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3598,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1071 6),Z1777,Z2606⟩,⟨⟨(R Z521 u67 67),Z3792,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1272,(R u6 Z1923 6),Z2788⟩,⟨⟨Z686,Z4038,Z686,Z686⟩,Z1410,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3096⟩,⟨⟨Z902,Z4115,Z902,Z902⟩,Z1547,Z2340,Z3376⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3654,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,(R (R Z1824 u44 44) u52 52),(R u120 Z2678 120)⟩,⟨⟨Z567,Z3837,Z567,Z567⟩,Z1303,(R u7 Z1973 7),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z729 71),Z4057,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1434,(R (R (R Z2222 u105 105) u111 111) u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z942,Z4137,Z942,Z942⟩,(R Z1584 u96 96),Z2390,Z3434⟩⟩,⟨⟨⟨Z451,Z3712,Z451,Z451⟩,(R u71 Z1152 71),Z1848,Z2713⟩,⟨⟨Z609,Z3875,Z609,Z609⟩,(R Z1345 u59 59),(R (R Z2035 u8 8) u56 56),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z800 1),Z4076,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1468,Z2265,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z982,Z4166,Z982,Z982⟩,(R u65 Z1682 65),(R (R Z2461 u44 44) u64 64),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3570,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1037,Z1746,(R u121 Z2531 121)⟩,⟨⟨(R Z496 u3 3),Z3762,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1235 57),Z1892,(R u50 Z2758 50)⟩,⟨⟨(R u6 Z648 6),Z4024,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1383,Z2122,(R u57 Z2927 57)⟩,⟨⟨(R u50 Z860 50),(R (R Z4100 u32 32) u96 96),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1516,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3331⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3611,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),Z1784,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z526 u67 67),Z3810,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1280,(R u70 Z1938 70),Z2806⟩,⟨⟨(R u7 Z695 7),Z4043,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,Z2170,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z916,Z4121,Z916,Z916⟩,Z1553,Z2345,Z3384⟩⟩,⟨⟨⟨Z421,Z3663,Z421,Z421⟩,(R u7 Z1122 7),Z1829,Z2682⟩,⟨⟨Z575,Z3854,Z575,Z575⟩,Z1312,(R u7 Z1978 7),(R u120 Z2839 120)⟩,⟨⟨Z752,Z4062,Z752,Z752⟩,(R Z1451 u61 61),Z2253,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R Z949 u67 67),Z4142,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u1 Z1647 1),Z2396,Z3445⟩⟩,⟨⟨⟨Z459,Z3718,Z459,Z459⟩,Z1158,Z1852,(R Z2725 u61 61)⟩,⟨⟨Z616,Z3879,Z616,Z616⟩,Z1350,(R u120 Z2045 120),(R u120 Z2893 120)⟩,⟨⟨Z814,Z4080,Z814,Z814⟩,(R Z1478 u125 125),Z2269,(R u120 Z3295 120)⟩,⟨Z993,Z1695,(R (R Z2485 u110 110) u111 111),Z3510⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
