import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2475458 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 101716168335525) (lf 12482936890) (lf 101716168335525) (lf 101716168335525)) (lf 11880144576919061954627) (lf 1925227)) (node (node (lf 1695889) (lf 3424615) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 14832738507) (lf 140203907735783)) (node (node (lf 1269787) (lf 1089626) (lf 1269787) (lf 1269787)) (lf 104465954168998) (lf 1827015) (lf 139104060407996)) (node (node (lf 15100813465) (lf 15033573472) (lf 15100813465) (lf 15100813465)) (lf 103916399665309) (lf 53332690051153) (lf 3211535))) (node (node (node (lf 1220741) (lf 3195205) (lf 1220741) (lf 1220741)) (node (lf 10994736874783114616866) (lf 138551887888456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630151028807) (lf 1941613)) (node (node (lf 1812111379) (lf 3506545) (lf 1812111379) (lf 1812111379)) (lf 11879686313) (lf 6375989319) (lf 9372022478413690945710)) (node (node (lf 4093911069) (lf 1187975) (lf 4093911069) (lf 4093911069)) (lf 12416639129) (lf 52233044189211) (lf 1153061708313116862)) (node (node (lf 2751766563) (lf 102264782405656) (lf 2751766563) (lf 2751766563)) (lf 69823216672815) (lf 123709890896033) (lf 3408153))) (node (node (node (lf 110512261243017) (lf 3342667) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315234859) (lf 17046683738) (lf 7315234859) (lf 7315234859)) (lf 128106595147973) (lf 132507057873069)) (node (node (lf 83418980732527781374738436) (lf 3506557) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 31339638579237) (lf 62127843434569) (lf 132507191877809)) (node (node (lf 1302559) (lf 1106010) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 68725987057749) (lf 17249050865)) (node (node (lf 30239724216359) (lf 11275026472) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866551) (lf 7315677221) (lf 3457315))) (node (node (node (lf 1286277) (lf 3277151) (lf 1286277) (lf 1286277)) (node (lf 15906349229) (lf 16644964464) (lf 15906349229) (lf 15906349229)) (lf 129206509478091) (lf 62129856897103)) (node (node (lf 13745439023113) (lf 1187973) (lf 13745439023113) (lf 13745439023113)) (lf 103366442524836) (lf 132506252353737) (lf 140754200363224)) (node (node (lf 12819095707) (lf 10201735192) (lf 12819095707) (lf 12819095707)) (lf 104466155389082) (lf 53332690034719) (lf 3416479)) (node (node (lf 127005875364007) (lf 131953475846196) (lf 127005875364007) (lf 127005875364007)) (lf 12685025441) (lf 1071984270166769830) (lf 3309867)))) (node (node (node (node (lf 548883) (lf 3440955) (lf 548883) (lf 548883)) (node (lf 6789194545579406164104) (lf 128655343566906) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412128323) (lf 59930565173291)) (node (node (lf 1433759) (lf 3359083) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 15906513101) (lf 140203907735727)) (node (node (lf 50031738724379) (lf 15436128358) (lf 50031738724379) (lf 50031738724379)) (lf 104465886920854) (lf 122060287819926) (lf 210015244632158)) (node (node (lf 2885984291) (lf 15704662122) (lf 2885984291) (lf 2885984291)) (lf 12685058221) (lf 1585320401457348688) (lf 3326223))) (node (node (node (lf 188423) (lf 3227975) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 15435874388) (lf 129205167038635) (lf 129205167038635)) (lf 127007486189767) (lf 7315742797)) (node (node (lf 10109040946669330530323) (lf 3473779) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 8855234388183685070992) (lf 14027448519) (lf 62129856716849)) (node (node (lf 6241624093) (lf 11275395112) (lf 6241624093) (lf 6241624093)) (lf 136901614297241) (lf 1558296054712582170) (lf 141304359002337)) (node (node (lf 3557105701) (lf 123155503644696) (lf 3557105701) (lf 3557105701)) (lf 11732696719070832476190) (lf 9445746397716005191840) (lf 3522841))) (node (node (node (lf 237585) (lf 3342673) (lf 237585) (lf 237585)) (node (lf 4094009381) (lf 16644833376) (lf 4094009381) (lf 4094009381)) (lf 7969930299079227113608) (lf 139104396091565)) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (lf 29140480991253) (lf 62128917192781) (lf 132507057660081)) (node (node (lf 2080595991) (lf 15436144742) (lf 2080595991) (lf 2080595991)) (lf 34638576115755) (lf 68725718556749) (lf 17249018081)) (node (node (lf 56628540203047) (lf 131952670539816) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 195719646969892) (lf 3227943))) (node (node (node (lf 1679517) (lf 3440993) (lf 1679517) (lf 1679517)) (node (lf 3288719399) (lf 17047683198) (lf 3288719399) (lf 3288719399)) (lf 5436448843) (lf 69826438324327)) (node (node (lf 18143619751945) (lf 11275378728) (lf 18143619751945) (lf 18143619751945)) (lf 846777897163456660) (lf 186923151433796) (lf 1153058409375531192)) (node (node (lf 14966841503) (lf 12080783412) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 69825364451359) (lf 3547567)) (node (node (lf 1384489) (lf 102266795671606) (lf 1384489) (lf 1384489)) (lf 17248428193) (lf 132506789404841) (lf 3260721)))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123400) (lf 139650460008506) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5704851525) (lf 13355938164705535475754)) (node (node (lf 139273) (lf 3506539) (lf 139273) (lf 139273)) (lf 1450033) (lf 1695823) (lf 140203773485263)) (node (node (lf 10404368998033204142098) (lf 16107217008) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772715033) (lf 16711885001) (lf 1720444884026638398)) (node (node (lf 6644129827) (lf 2031761) (lf 6644129827) (lf 6644129827)) (lf 16980091037) (lf 1585320401323032608) (lf 3522835))) (node (node (node (lf 1237127) (lf 3424585) (lf 1237127) (lf 1237127)) (node (lf 129205167022243) (lf 16912449620) (lf 129205167022243) (lf 129205167022243)) (lf 1646665) (lf 7584194637)) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (lf 3557187603) (lf 14966972619) (lf 13577312605488510795824)) (node (node (lf 12684861595) (lf 12214919222) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 68725987057755) (lf 17249067257)) (node (node (lf 99517413499043) (lf 16644243480) (lf 99517413499043) (lf 99517413499043)) (lf 17114325179) (lf 843875) (lf 3277083))) (node (node (node (lf 368645) (lf 3473749) (lf 368645) (lf 368645)) (node (lf 11611234469) (lf 131956831289446) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443753096) (lf 1135037413930401964)) (node (node (lf 10256632915856606773254) (lf 3539327) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 33538661720085) (lf 101553901350691461298487312) (lf 9445818464107210014896)) (node (node (lf 6375596055) (lf 16107233392) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051498) (lf 139103322218653) (lf 3195139)) (node (node (lf 100616656707747) (lf 100067638165556) (lf 100616656707747) (lf 100616656707747)) (lf 17248542909) (lf 1612349146651181126) (lf 3424553))) (node (node (node (lf 385041) (lf 3375461) (lf 385041) (lf 385041)) (lf 4228243499) (lf 5436448837) (lf 69826438324271)) (node (node (lf 10330428900450345598984) (lf 12214902838) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 34638307680295) (lf 1531274456545656852) (lf 208915598770236)) (node (node (lf 53328528793625) (lf 12483436602) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810909) (lf 17114603743) (lf 3227913)) (node (node (lf 31338833158153) (lf 123157516910646) (lf 31338833158153) (lf 31338833158153)) (lf 1153025970829394080) (lf 136905372803273) (lf 3424565)))) (node (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 58827831877675) (lf 126457259802696) (lf 58827831877675) (lf 58827831877675)) (lf 13691822212) (lf 130857723322538)) (node (node (lf 1187977) (lf 3408241) (lf 1187977) (lf 1187977)) (lf 11216124826914795126800) (lf 7449747535) (lf 9372026984762366017742)) (node (node (lf 1946378261) (lf 16912523388) (lf 1946378261) (lf 1946378261)) (lf 101717107974313) (lf 123709622395033) (lf 140754603065566)) (node (node (lf 11476983971) (lf 17046839422) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 123710025113761) (lf 3211543))) (node (node (node (lf 40134926082057) (lf 3195211) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 15704342618) (lf 1417261) (lf 1417261)) (lf 1477224663142154308) (lf 8389501005)) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 16040845519) (lf 141303419363565)) (node (node (lf 14832378013) (lf 13422878792) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 51133398294557) (lf 141304224751857)) (node (node (lf 810742502202318980) (lf 100066832859176) (lf 810742502202318980) (lf 810742502202318980)) (lf 17114325167) (lf 7181492323) (lf 3178785))) (node (node (node (lf 9887797121271134814212) (lf 3391835) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12685025453) (lf 131957099724906) (lf 12685025453) (lf 12685025453)) (lf 58829979639883) (lf 69826572574827)) (node (node (lf 12282224791) (lf 1106053) (lf 12282224791) (lf 12282224791)) (lf 11363446580124630417428) (lf 132506252353743) (lf 9445818463007429755056)) (node (node (lf 10805829783) (lf 16912539772) (lf 10805829783) (lf 10805829783)) (lf 104466222637226) (lf 138553297830044) (lf 3285391)) (node (node (lf 127005875314855) (lf 12080332852) (lf 127005875314855) (lf 127005875314855)) (lf 17248542881) (lf 131407277777095) (lf 3162411))) (node (node (node (lf 647215) (lf 3506533) (lf 647215) (lf 647215)) (lf 7449600047) (lf 7315497029) (lf 132507192090855)) (node (node (lf 7969822190145161576596) (lf 13422862408) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437260579666835947558) (lf 1777815) (lf 140754468831452)) (node (node (lf 10805829785) (lf 1187924) (lf 10805829785) (lf 10805829785)) (lf 12685107373) (lf 17114587343) (lf 3260685)) (node (node (lf 10920724715757726105608) (lf 16644489270) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5033730115) (lf 1117024664621465768) (lf 3359031))))) (node (node (node (node (node (lf 286725) (lf 3211577) (lf 286725) (lf 286725)) (node (lf 128104984289447) (lf 12482986042) (lf 128104984289447) (lf 128104984289447)) (lf 1613893) (lf 61030211084387)) (node (node (lf 1302663) (lf 3457383) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 15906480331) (lf 132507192058063)) (node (node (lf 50029859676187) (lf 15033171973) (lf 50029859676187) (lf 50029859676187)) (lf 104465954168982) (lf 1826967) (lf 1153060608667254972)) (node (node (lf 8264866511433774596240) (lf 15435874321) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100906021045) (lf 53332690051105) (lf 3244303))) (node (node (node (lf 1351813) (lf 3293509) (lf 1351813) (lf 1351813)) (node (lf 96218878664867) (lf 139651399532616) (lf 96218878664867) (lf 96218878664867)) (lf 12027628456416746422278) (lf 7584194667)) (node (node (lf 3422724115) (lf 3359091) (lf 3422724115) (lf 3422724115)) (lf 132503030833321) (lf 7449731143) (lf 1974385)) (node (node (lf 6241394717) (lf 10200743943) (lf 6241394717) (lf 6241394717)) (lf 16711622839) (lf 1558297154291458122) (lf 140203706269886)) (node (node (lf 3557072931) (lf 109961363914776) (lf 3557072931) (lf 3557072931)) (lf 69823216672799) (lf 123709622460577) (lf 3424537))) (node (node (node (lf 6198790635083801870468) (lf 3178833) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288703013) (lf 126458870415456) (lf 3288703013) (lf 3288703013)) (lf 128107132035271) (lf 139104127639757)) (node (node (lf 99516339658901) (lf 3539325) (lf 99516339658901) (lf 99516339658901)) (lf 31339638579221) (lf 62128917192783) (lf 132507057856721)) (node (node (lf 2214846491) (lf 15033171975) (lf 2214846491) (lf 2214846491)) (lf 34638710399003) (lf 53332555767837) (lf 17249050849)) (node (node (lf 56628003282983) (lf 123156577386536) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 7315431461) (lf 3195173))) (node (node (node (lf 1417349) (lf 3318163) (lf 1417349) (lf 1417349)) (node (lf 8707709976289488486564) (lf 138554572243056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13826097355) (lf 62129856897071)) (node (node (lf 18143619768329) (lf 10200743941) (lf 18143619768329) (lf 18143619768329)) (lf 103366442524820) (lf 8265082710607389065360) (lf 140754200363192)) (node (node (lf 14966579355) (lf 11274616849) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 69825498701903) (lf 3449251)) (node (node (lf 6715398561535624495238) (lf 16644472884) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 17248526497) (lf 130857387475110) (lf 3457325)))) (node (node (node (node (lf 548899) (lf 3522875) (lf 548899) (lf 548899)) (node (lf 8560118009301034123428) (lf 131953878499386) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5704818755) (lf 61030076801099)) (node (node (lf 1695903) (lf 3391851) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 14832738501) (lf 140203773485287)) (node (node (lf 50031738740763) (lf 15704342533) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 15101272265) (lf 210015244632126)) (node (node (lf 3422855203) (lf 16107044881) (lf 3422855203) (lf 3422855203)) (lf 12685058205) (lf 1585320401457348640) (lf 3358995))) (node (node (node (lf 319495) (lf 3342663) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 15704342612) (lf 102816082649251) (lf 102816082649251)) (lf 15503794375) (lf 7315742765)) (node (node (lf 1220629) (lf 3506547) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 14966989007) (lf 1657386792662171728)) (node (node (lf 85837127663781805736280084) (lf 12080021511) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416622761) (lf 1558297154224209946) (lf 17249067261)) (node (node (lf 3557138469) (lf 126454038577176) (lf 3557138469) (lf 3557138469)) (lf 12819325111) (lf 9445746397716005126304) (lf 3162395))) (node (node (node (lf 368657) (lf 3375445) (lf 368657) (lf 368657)) (node (lf 7315365933) (lf 138553498501216) (lf 7315365933) (lf 7315365933)) (lf 8560226109437932765320) (lf 1135039063399416012)) (node (node (lf 30238247673875) (lf 3441023) (lf 30238247673875) (lf 30238247673875)) (lf 33538930286629) (lf 62128917192777) (lf 141303419314385)) (node (node (lf 4228112411) (lf 15704342535) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 68725718556701) (lf 17248952545)) (node (node (lf 88858040197222780681601030) (lf 16644374568) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371806279240076607646) (lf 1603340847549022244) (lf 3260711))) (node (node (node (lf 1679533) (lf 3473761) (lf 1679533) (lf 1679533)) (node (lf 4228259887) (lf 139654889193596) (lf 4228259887) (lf 4228259887)) (lf 5167996997) (lf 61030076833871)) (node (node (lf 31338296188937) (lf 12080021509) (lf 31338296188937) (lf 31338296188937)) (lf 1499191) (lf 1531274456545656852) (lf 1153058409375531192)) (node (node (lf 8191210140627843104918) (lf 12214255633) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 12913153249393756454942) (lf 3383707)) (node (node (lf 26940786663461) (lf 109963377180726) (lf 26940786663461) (lf 26940786663461)) (lf 855787295642878112) (lf 136904835915977) (lf 3309873)))) (node (node (node (node (lf 10872733828) (lf 3309885) (lf 10872733828) (lf 10872733828)) (node (lf 8560118009301034107016) (lf 13422461000) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5704884293) (lf 131407546245323)) (node (node (lf 270353) (lf 3285391) (lf 270353) (lf 270353)) (lf 62125695688745) (lf 5436465227) (lf 140203773485231)) (node (node (lf 10604478619) (lf 2031621) (lf 10604478619) (lf 10604478619)) (lf 31339638497305) (lf 14564270233) (lf 1720444884026638398)) (node (node (lf 87650737709102135901454371) (lf 16912449553) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971885) (lf 123710025212121) (lf 3195157))) (node (node (node (lf 1368199) (lf 3457353) (lf 1368199) (lf 1368199)) (node (lf 837765199746654370) (lf 17046683732) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453701) (lf 7584194605)) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (lf 3959873587) (lf 16040714443) (lf 1657386792661942320)) (node (node (lf 14832345243) (lf 12482723847) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 53332555816989) (lf 141304358904033)) (node (node (lf 99517413531813) (lf 138548666662936) (lf 99517413531813) (lf 99517413531813)) (lf 12819292335) (lf 876643) (lf 3440925))) (node (node (node (lf 368669) (lf 3490133) (lf 368669) (lf 368669)) (node (lf 12684992683) (lf 16644882534) (lf 12684992683) (lf 12684992683)) (lf 1663051) (lf 1135039063399170220)) (node (node (lf 100615985504407) (lf 57349) (lf 100615985504407) (lf 100615985504407)) (lf 93089501971846011145191444) (lf 114912858317001) (lf 8892402629997261095088)) (node (node (lf 6375858207) (lf 2031623) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051482) (lf 138553499295948) (lf 3219847)) (node (node (lf 127004935774371) (lf 102266661453876) (lf 127004935774371) (lf 127004935774371)) (lf 12819308721) (lf 1612349146651181094) (lf 3457321))) (node (node (node (lf 647185) (lf 3391845) (lf 647185) (lf 647185)) (lf 7449468971) (lf 6241787981) (lf 69826438291535)) (node (node (lf 10330428900450345582600) (lf 12482723845) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 34638307680279) (lf 1531274456545656852) (lf 208915598639164)) (node (node (lf 53328528777241) (lf 13422362641) (lf 53328528777241) (lf 53328528777241)) (lf 11658617006051033448476) (lf 15101321375) (lf 3178765)) (node (node (lf 89462576903014139050622984) (lf 126456051843126) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1153025970560958624) (lf 136905372803241) (lf 3473717)))) (node (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (node (lf 58827831894059) (lf 128656283091016) (lf 58827831894059) (lf 58827831894059)) (lf 112163609419908) (lf 1071986469458493610)) (node (node (lf 1319057) (lf 3441009) (lf 1319057) (lf 1319057)) (lf 11216124826914660876304) (lf 5302214727) (lf 9372026984762366017710)) (node (node (lf 4093878299) (lf 17046683653) (lf 4093878299) (lf 4093878299)) (lf 101717107974297) (lf 136904298930329) (lf 140754603065534)) (node (node (lf 93469629776035) (lf 92369177608216) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705591) (lf 141302345490593) (lf 3227927))) (node (node (node (lf 79790579942186610048679940) (lf 3244363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288703019) (lf 16107044954) (lf 3288703019) (lf 3288703019)) (lf 1477220814650114056) (lf 8389500973)) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 8781650092566125297862) (lf 132507192107217)) (node (node (lf 12684861589) (lf 688135) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 68725718605901) (lf 141304224751841)) (node (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (lf 17114325151) (lf 6913024035) (lf 3211553))) (node (node (node (lf 1286289) (lf 3440987) (lf 1286289) (lf 1286289)) (node (lf 15906250925) (lf 16644915306) (lf 15906250925) (lf 15906250925)) (lf 58829979607107) (lf 62129856929871)) (node (node (lf 819742003801809030) (lf 139269) (lf 819742003801809030) (lf 819742003801809030)) (lf 11363464594523139899412) (lf 123709085556937) (lf 811059)) (node (node (lf 12819112095) (lf 17046683655) (lf 12819112095) (lf 12819112095)) (lf 104466222637210) (lf 1826911) (lf 3293443)) (node (node (lf 100617059360931) (lf 123157382692916) (lf 100617059360931) (lf 100617059360931)) (lf 12685090993) (lf 130857454854342) (lf 3195179))) (node (node (node (lf 9961593105864873607174) (lf 3539301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 7315628109) (lf 140203907735787)) (node (node (lf 7969822186296669536392) (lf 688133) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437260579666835947542) (lf 14967054535) (lf 140754468831420)) (node (node (lf 15100813471) (lf 737297) (lf 15100813471) (lf 15100813471)) (lf 12685107357) (lf 17114587295) (lf 3293453)) (node (node (lf 10920724719606218145800) (lf 138550679928886) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 6644342851) (lf 1080992019110232232) (lf 3408183))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 548869) (lf 548869)) (node (lf 128105521160359) (lf 123157785346106) (lf 128105521160359) (lf 128105521160359)) (lf 46734143692867) (lf 61030211084331)) (node (node (lf 1433735) (lf 3506535) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 14027432133) (lf 132507192058031)) (node (node (lf 32437539397651) (lf 15033475168) (lf 32437539397651) (lf 32437539397651)) (lf 101167352037526) (lf 1630359) (lf 2089087)) (node (node (lf 1335331) (lf 15436226662) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 53332689952801) (lf 3260687))) (node (node (node (lf 1613957) (lf 3162439) (lf 1613957) (lf 1613957)) (node (lf 129204361732267) (lf 737364) (lf 129204361732267) (lf 129204361732267)) (lf 12027736546106338197510) (lf 68727060930667)) (node (node (lf 3422740499) (lf 3391859) (lf 3422740499) (lf 3422740499)) (lf 16174686381) (lf 7449862223) (lf 62129856946257)) (node (node (lf 4093878293) (lf 10201653272) (lf 4093878293) (lf 4093878293)) (lf 101717107875993) (lf 1558297154291458074) (lf 141304359002361)) (node (node (lf 29140078370853) (lf 10201235480) (lf 29140078370853) (lf 29140078370853)) (lf 11732412989545260630046) (lf 9445746397716005191888) (lf 3473689))) (node (node (node (lf 7379382255801213173892) (lf 3211601) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094042157) (lf 128657893703776) (lf 4094042157) (lf 4094042157)) (lf 128107132035269) (lf 139104127639725)) (node (node (lf 85772108734596) (lf 3359103) (lf 85772108734596) (lf 85772108734596)) (lf 33538661834789) (lf 53331750395977) (lf 132507057856689)) (node (node (lf 4228128799) (lf 15033491552) (lf 4228128799) (lf 4228128799)) (lf 33539064487963) (lf 68725987057741) (lf 141303956250849)) (node (node (lf 56628540153895) (lf 126455112319016) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866527) (lf 195720318304324) (lf 3227941))) (node (node (node (lf 1679493) (lf 3375457) (lf 1679493) (lf 1679493)) (node (lf 1433647) (lf 139654083887216) (lf 1433647) (lf 1433647)) (lf 15705145547) (lf 69826572574799)) (node (node (lf 31338296188951) (lf 10201636888) (lf 31338296188951) (lf 31338296188951)) (lf 101167217803412) (lf 8855378520966094717072) (lf 140754200232120)) (node (node (lf 12819095703) (lf 11275477032) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 69825498701855) (lf 3482023)) (node (node (lf 8486285992611741450374) (lf 138550545711156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12416589985) (lf 136905372803303) (lf 3178801)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178813) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560081976655523119240) (lf 16644522042) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734412161093) (lf 61030076801067)) (node (node (lf 1695919) (lf 3441003) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 15906611405) (lf 131407411994831)) (node (node (lf 50031738707987) (lf 15704563818) (lf 50031738707987) (lf 50031738707987)) (lf 31339772813353) (lf 16711950553) (lf 210015244501054)) (node (node (lf 6644080675) (lf 16107315312) (lf 6644080675) (lf 6644080675)) (lf 16980091061) (lf 12986944728738600452128) (lf 3424531))) (node (node (node (lf 581639) (lf 3375433) (lf 581639) (lf 581639)) (node (lf 129204361715875) (lf 16107044948) (lf 129204361715875) (lf 129204361715875)) (lf 15503843527) (lf 68726792478797)) (node (node (lf 29138736029715) (lf 3539315) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 16040730831) (lf 1657386792662171696)) (node (node (lf 10805813403) (lf 12080701492) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 1810525) (lf 141304358969585)) (node (node (lf 88253503491431971867082756) (lf 128653061865496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819325103) (lf 9445746397715736690848) (lf 3195163))) (node (node (node (lf 630801) (lf 3391829) (lf 630801) (lf 630801)) (node (lf 90673421238059478307651620) (lf 139653010145376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8560262138234951729288) (lf 1135039063399415980)) (node (node (lf 30238650343447) (lf 3473791) (lf 30238650343447) (lf 30238650343447)) (lf 33538930286613) (lf 101553310987325458780586000) (lf 132506789224625)) (node (node (lf 6375596059) (lf 15704580202) (lf 6375596059) (lf 6375596059)) (lf 34638576050203) (lf 105180088500219139439820828) (lf 3162371)) (node (node (lf 88859811120685952352403462) (lf 138549740404776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819341489) (lf 195720318058532) (lf 3375401))) (node (node (node (lf 918828892453732484) (lf 3490145) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449485359) (lf 6241755211) (lf 61030076833839)) (node (node (lf 10330428900450345598996) (lf 12080685108) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 34638441930775) (lf 186923151433748) (lf 2072701)) (node (node (lf 1318945) (lf 12215001142) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 12913288357932668928030) (lf 3178761)) (node (node (lf 31339370061861) (lf 12214501430) (lf 31339370061861) (lf 31339370061861)) (lf 1153025970829459632) (lf 136904835915945) (lf 3375413)))) (node (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 13422510152) (lf 1400875) (lf 1400875)) (lf 97926090784102505085681668) (lf 131407546245291)) (node (node (lf 401425) (lf 3309935) (lf 401425) (lf 401425)) (lf 62125695672361) (lf 5436465223) (lf 140203773452495)) (node (node (lf 1286173) (lf 2031749) (lf 1286173) (lf 1286173)) (lf 1405154423445192728) (lf 16711884953) (lf 141304358887615)) (node (node (lf 11208532131) (lf 16912621692) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 141302345490653) (lf 3277077))) (node (node (node (lf 1630343) (lf 3490121) (lf 1630343) (lf 1630343)) (node (lf 1053937981860438178) (lf 15033172058) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 40136939708425) (lf 68727060930637)) (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (lf 3691405347) (lf 14966972615) (lf 1657386792527724592)) (node (node (lf 10805813397) (lf 12483354682) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 51133398294605) (lf 17249067249)) (node (node (lf 774711505958748292) (lf 139648178307096) (lf 774711505958748292) (lf 774711505958748292)) (lf 12819292319) (lf 811075) (lf 3490077))) (node (node (node (lf 630813) (lf 3539285) (lf 630813) (lf 630813)) (node (lf 15906218155) (lf 138553901154406) (lf 15906218155) (lf 15906218155)) (lf 58829040083011) (lf 1957999)) (node (node (lf 10671562903) (lf 1105925) (lf 10671562903) (lf 10671562903)) (lf 11363464596172608782372) (lf 123709085573321) (lf 9445818464107209818288)) (node (node (lf 86441664369572614550798358) (lf 2031751) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584825526706189451290) (lf 123160135041180) (lf 3227907)) (node (node (lf 100617059377319) (lf 109963242962996) (lf 100617059377319) (lf 100617059377319)) (lf 12819308705) (lf 1612345298024710182) (lf 3506473))) (node (node (node (lf 385055) (lf 3424613) (lf 385055) (lf 385055)) (lf 4228243495) (lf 7315529805) (lf 69826438291503)) (node (node (lf 119307817394327) (lf 12483338298) (lf 119307817394327) (lf 119307817394327)) (lf 30239992635415) (lf 1827033) (lf 1711436585126035516)) (node (node (lf 10625473221738958618640) (lf 13422960712) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11658900734477227884572) (lf 140202833862863) (lf 3195149)) (node (node (lf 10920724719606218145828) (lf 128655075131446) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1153024871049330848) (lf 132506789159081) (lf 3506485)))) (node (node (node (node (lf 565253) (lf 3490115) (lf 565253) (lf 565253)) (node (lf 58827831861283) (lf 131954818023496) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 129758144315562)) (node (node (lf 1450129) (lf 3457393) (lf 1450129) (lf 1450129)) (lf 11879702697) (lf 6375989323) (lf 8855513644349823500462)) (node (node (lf 6241361947) (lf 17046741118) (lf 6241361947) (lf 6241361947)) (lf 136901614297269) (lf 136903761928345) (lf 140754602934462)) (node (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 141302345474265) (lf 3277079))) (node (node (node (lf 79791760533807327459983364) (lf 3260747) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3020251173) (lf 2031706) (lf 3020251173) (lf 3020251173)) (lf 1477224663142154248) (lf 139104396091627)) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 1712209) (lf 132507192107185)) (node (node (lf 14832345237) (lf 1106004) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 68725718605853) (lf 17249050873)) (node (node (lf 30239321546787) (lf 109962437656616) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309487) (lf 7181459523) (lf 3244321))) (node (node (node (lf 1417361) (lf 3490139) (lf 1417361) (lf 1417361)) (node (lf 12684992677) (lf 138554169589866) (lf 12684992677) (lf 12684992677)) (lf 12175256455500821782594) (lf 62129856929839)) (node (node (lf 1253401) (lf 1187845) (lf 1253401) (lf 1253401)) (lf 11363464596172608667668) (lf 132505178579145) (lf 24831082546)) (node (node (lf 14966595743) (lf 17046757502) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 53332690034767) (lf 3326211)) (node (node (lf 127005338427555) (lf 126455917625396) (lf 127005338427555) (lf 127005338427555)) (lf 12685090977) (lf 130857454854310) (lf 3244331))) (node (node (node (lf 1302673) (lf 3359079) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 14027432139) (lf 132507192090831)) (node (node (lf 7969822190145161576584) (lf 1089620) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437233557518980268054) (lf 14967054487) (lf 140754468700348)) (node (node (lf 10805813401) (lf 1187930) (lf 10805813401) (lf 10805813401)) (lf 16980091067) (lf 1144037465621381278) (lf 3326221)) (node (node (lf 10920724719606218129416) (lf 139650191573046) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5033746499) (lf 1117020816129196200) (lf 3424567))))) (node (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 128104984289445) (lf 126456320278586) (lf 128104984289445) (lf 128104984289445)) (lf 4899512387) (lf 59930565173323)) (node (node (lf 1695879) (lf 3539303) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 14832771277) (lf 140203907735759)) (node (node (lf 50029725442067) (lf 15435874309) (lf 50029725442067) (lf 50029725442067)) (lf 855785096552431766) (lf 14966907031) (lf 69826438225983)) (node (node (lf 2617548835) (lf 15704342545) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 53332555735073) (lf 3293455))) (node (node (node (lf 73735) (lf 3211591) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 15033172052) (lf 102815948431523) (lf 102815948431523)) (lf 13893181639) (lf 8389501035)) (node (node (lf 3422773267) (lf 3424627) (lf 3422773267) (lf 3422773267)) (lf 16174686377) (lf 14027448523) (lf 62129856946225)) (node (node (lf 6241361941) (lf 11274616839) (lf 6241361941) (lf 6241361941)) (lf 136901614297257) (lf 12765570287955624935450) (lf 141304359002353)) (node (node (lf 3020234789) (lf 10201284632) (lf 3020234789) (lf 3020234789)) (lf 11732696719070832541742) (lf 8302034753247350751392) (lf 3490073))) (node (node (node (lf 7379454313395251101828) (lf 3244369) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315267629) (lf 131956428636256) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443769540) (lf 139104396091597)) (node (node (lf 98966516703364) (lf 3383707) (lf 98966516703364) (lf 98966516703364)) (lf 33538661834773) (lf 62127843418185) (lf 141303419347153)) (node (node (lf 6375612447) (lf 15435874311) (lf 6375612447) (lf 6375612447)) (lf 33539064422427) (lf 68725987057693) (lf 17249018097)) (node (node (lf 56628540137507) (lf 128654135607336) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 195720318304292) (lf 3211559))) (node (node (node (lf 1417373) (lf 3408225) (lf 1417373) (lf 1417373)) (node (lf 3288719403) (lf 16913465468) (lf 3288719403) (lf 3288719403)) (lf 1679437) (lf 69826572574767)) (node (node (lf 31337759301641) (lf 11274616837) (lf 31337759301641) (lf 31337759301641)) (lf 103366241058964) (lf 8855446076609906966672) (lf 136904768684216)) (node (node (lf 14966579351) (lf 12080021521) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 69825364451407) (lf 3514795)) (node (node (lf 8486322024707295297670) (lf 139650057355316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 17248493729) (lf 132506789404873) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3195197) (lf 1335429) (lf 1335429)) (node (lf 8560118005452542083208) (lf 138550948364346) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5167980613) (lf 13355938164705535475786)) (node (node (lf 927837191354318982) (lf 3457387) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 8707854109071898132676) (lf 131407411994799)) (node (node (lf 10404224882845128286226) (lf 16107044869) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813337) (lf 15101272217) (lf 1720444884026638398)) (node (node (lf 3422871587) (lf 2031633) (lf 3422871587) (lf 3422871587)) (lf 16980091053) (lf 1585320401457250336) (lf 3473683))) (node (node (node (lf 1122439) (lf 3408201) (lf 1122439) (lf 1122439)) (node (lf 129205167055019) (lf 2031700) (lf 129205167055019) (lf 129205167055019)) (lf 1035941177416278150) (lf 8389533805)) (node (node (lf 46730922074131) (lf 3252619) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 13893198023) (lf 13577312605488510795824)) (node (node (lf 10537361557) (lf 12214255623) (lf 10537361557) (lf 10537361557)) (lf 16711622837) (lf 53332555817045) (lf 141304358969569)) (node (node (lf 99517145063587) (lf 131951596797976) (lf 99517145063587) (lf 99517145063587)) (lf 12819325087) (lf 9445746396616225063072) (lf 3244315))) (node (node (node (lf 237573) (lf 3424597) (lf 237573) (lf 237573)) (node (lf 11879686315) (lf 128658296356966) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769480) (lf 1080994218401956012)) (node (node (lf 30238650327059) (lf 3506559) (lf 30238650327059) (lf 30238650327059)) (lf 31339638464533) (lf 101553901283135817486237712) (lf 9445818464107210014928)) (node (node (lf 4228112407) (lf 16107044871) (lf 4228112407) (lf 4228112407)) (lf 32439015923739) (lf 139103322218701) (lf 3187075)) (node (node (lf 96218610196643) (lf 139649252048936) (lf 96218610196643) (lf 96218610196643)) (lf 12819341473) (lf 1892455) (lf 3408169))) (node (node (node (lf 253969) (lf 3514795) (lf 253969) (lf 253969)) (lf 3154468903) (lf 7315497035) (lf 69826438324303)) (node (node (lf 10330428896601853558792) (lf 12214255621) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772698647) (lf 186922681532436) (lf 208915598770268)) (node (node (lf 53328528793629) (lf 12482723857) (lf 53328528793629) (lf 53328528793629)) (lf 68723570810925) (lf 15101321423) (lf 3211529)) (node (node (lf 26940786647049) (lf 12214550582) (lf 26940786647049) (lf 26940786647049)) (lf 1153025970829459616) (lf 128108608430249) (lf 3391797)))) (node (node (node (node (lf 73733) (lf 3326271) (lf 73733) (lf 73733)) (node (lf 32438613270563) (lf 123158724870216) (lf 32438613270563) (lf 32438613270563)) (lf 13423386756) (lf 130857723322570)) (node (node (lf 663569) (lf 3375473) (lf 663569) (lf 663569)) (lf 11215841098488869093392) (lf 6376005711) (lf 140203773452463)) (node (node (lf 2214830107) (lf 16912449541) (lf 2214830107) (lf 2214830107)) (lf 12416639157) (lf 136904298930377) (lf 141304358756543)) (node (node (lf 11476967587) (lf 17046683665) (lf 11476967587) (lf 11476967587)) (lf 9298010295745849426076) (lf 123710025212065) (lf 3162391))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (node (lf 1053944579064430763) (lf 15435874394) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120437257) (lf 68727060930605)) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 16040714439) (lf 132507192107241)) (node (node (lf 12684894365) (lf 13422362631) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 68725718605909) (lf 17249067233)) (node (node (lf 810742502000967812) (lf 98967321215016) (lf 810742502000967812) (lf 810742502000967812)) (lf 17114325175) (lf 811043) (lf 3490079))) (node (node (node (lf 630829) (lf 3359067) (lf 630829) (lf 630829)) (node (lf 11879686309) (lf 139653412798566) (lf 11879686309) (lf 11879686309)) (lf 58829979623499) (lf 62129856929895)) (node (node (lf 12282175639) (lf 1089543) (lf 12282175639) (lf 12282175639)) (lf 11363464596172608782356) (lf 132505178595529) (lf 9445818464106941382832)) (node (node (lf 10805829787) (lf 16912449543) (lf 10805829787) (lf 10805829787)) (lf 11584834533905444192282) (lf 138553499295900) (lf 3252619)) (node (node (lf 127005338443943) (lf 12080283700) (lf 127005338443943) (lf 127005338443943)) (lf 17248542905) (lf 1612349146650951718) (lf 3522857))) (node (node (node (lf 647199) (lf 3457381) (lf 647199) (lf 647199)) (lf 7449468967) (lf 6241755205) (lf 110620845065368920025317422)) (node (node (lf 6789122479188201341064) (lf 13422362629) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307581975) (lf 1777863) (lf 139104127525053)) (node (node (lf 10625756950164884652048) (lf 688145) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12685107381) (lf 140202833862815) (lf 3244301)) (node (node (lf 10920688686960707141640) (lf 131953610063926) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 4765294659) (lf 136904835670185) (lf 3522869)))) (node (node (node (node (lf 1122437) (lf 3178821) (lf 1122437) (lf 1122437)) (node (lf 10994520702001000833058) (lf 16644636744) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56629748359235) (lf 130857655943338)) (node (node (lf 1712273) (lf 3482023) (lf 1712273) (lf 1712273)) (lf 16174686383) (lf 7449731147) (lf 9372026984762365821102)) (node (node (lf 2214830101) (lf 139271) (lf 2214830101) (lf 2214830101)) (lf 12416639145) (lf 52233044189259) (lf 1153061708313116862)) (node (node (lf 29139809902627) (lf 100065759117336) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 123709890961569) (lf 3375385))) (node (node (node (lf 79791760605864921497911300) (lf 3293515) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094009387) (lf 16912449626) (lf 4094009387) (lf 4094009387)) (lf 1477224663142137864) (lf 132507057873101)) (node (node (lf 83417800140907063963435012) (lf 3473789) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538930286643) (lf 53331750412361) (lf 132507192074417)) (node (node (lf 14832607389) (lf 737287) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 53332555767885) (lf 141304224686305)) (node (node (lf 56627600613411) (lf 11274977320) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 7315677253) (lf 3277089))) (node (node (node (lf 1679505) (lf 3277149) (lf 1679505) (lf 1679505)) (node (lf 15906218149) (lf 139653681234026) (lf 15906218149) (lf 15906218149)) (lf 12175328513094859710530) (lf 69826572574823)) (node (node (lf 18143619768341) (lf 1089553) (lf 18143619768341) (lf 18143619768341)) (lf 103915996881045) (lf 132506252353741) (lf 141303956185305)) (node (node (lf 10671579287) (lf 10200743953) (lf 10671579287) (lf 10671579287)) (lf 103366643761306) (lf 69825498701915) (lf 3350935)) (node (node (lf 127005875298467) (lf 128654940913716) (lf 127005875298467) (lf 127005875298467)) (lf 17248526521) (lf 127558852591782) (lf 3260715))) (node (node (node (lf 1433745) (lf 3408231) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 13758980293) (lf 132507192090799)) (node (node (lf 7969822190145161560200) (lf 737285) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437260579116744491030) (lf 14564253847) (lf 1153060608667254972)) (node (node (lf 15100813469) (lf 15033171985) (lf 15100813469) (lf 15100813469)) (lf 103916399665325) (lf 1843297) (lf 3162383)) (node (node (lf 97318121824421) (lf 109963645616186) (lf 97318121824421) (lf 97318121824421)) (lf 6644392003) (lf 1117024664621220008) (lf 3473719))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f2536c1d30bbd 0x29c63778a6f8ec6 0x1e02539c78100f5 0x3403d8751116a) (w 0x29de0e381c914eb 0x1c2a53cc411142d 0xddc1ad4a7b8736 0x1914321806c94fb)) (q (w 0x29fe46387f88c87 0x1643a688b30ee5 0x2f4541c00d1503 0x1d340064a85816a) (w 0x2a1e3a780b50e9b 0x1dd2544c6570ba5 0x2a2e02c87758ea6 0x120c0364a8d8f02))) (q (q (w 0x2a3e30c861f04c2 0x2a02548c3870c85 0x212a540c00d0356 0x1d440064a938ed6) (w 0x29e653c8a26952b 0x21da54bc1c505f1 0x2a6e2e28a998eca 0x220a54ec0ab09d9)) (q (w 0x2a863ff8a9f913e 0x2a8e4d480bb13b5 0x2a9634387270e31 0x2a9e1e283c3011d) (w 0x1f32554c4830df1 0x195c5214aab918e 0x2abe3968718955b 0x2222558c28d011d)))) (q (q (q (w 0x189c3074889918e 0x19e430f4ab38b66 0x2ade341808e956b 0x2ae60e985ed0bbd) (w 0x2aee2d986230c21 0x2ac255ec2310c3d 0x99c10f4ab1896e 0x1d442da800c957f)) (q (w 0x12045544ac18ea6 0x2b0e2d885c69553 0x21f2562c4110b91 0x2b263f68ac7918e) (w 0xc340e282d90baa 0xda416a4acb8556 0x224c3ef4acd855a 0x4087821f0f62))) (q (q (w 0x2b3e028804f0006 0x2b4600088d301a1 0x2b4e21585eb0bbd 0x2b5621d8495087d) (w 0x241c4898ad311ee 0x1d844178ad1038a 0x6400b82d30fde 0x6ec072801d0036)) (q (w 0x2b661c686fa95af 0x189448d89170e56 0x196c3558a7b0c42 0x236c0bb82990986) (w 0x231444d8051009e 0x244a56dc76b0ec6 0x2b6c4184add95a6 0xa64261843f105a))))) (q (q (q (q (w 0x236c00e801702ee 0x1b8256dc051009e 0x23da56fc5e50e8a 0x7144838add15b6) (w 0x2b6e3f287b90376 0x244c570c31d0609 0x23ac56d8ad095c7 0x1f7c03d822115ae)) (q (w 0x1d4c3ac87810f32 0x1eac3d687b10e9e 0x14446d800311a6 0xee404747df84de) (w 0x246c39883f30776 0xa64197865b14f6 0x237446a805111b6 0x1dac46284910522))) (q (q (w 0xa64260843f105a 0x14446d801d002e 0x2b5e1c683f495a3 0x14c448d89170e62) (w 0x2b6e19785890e1a 0x1dac3b188c510d2 0x157421f882d1062 0x1d643df8177097e)) (q (w 0x7400b8ad10fd2 0xa440b6804f11b6 0x7400b8ad48fd3 0x12fc2ae8ada95a3) (w 0x1f643a787b902ee 0xb4c47587e90442 0x1d8c46287ef10d2 0x20bc418876b0ec2)))) (q (q (q (w 0x640018ad1105a 0x14402788db0036 0x23ea3f4c29102da 0x7400c858309d6) (w 0xa642658adb09d7 0x21a416988eb02ee 0x1d8c46287ef109a 0x20bc418876b0ec2)) (q (w 0x20a4212843b105a 0x1d3c3ab87b90fca 0x1fa403d877f0f06 0x144698ad311ee) (w 0x7400d8019002e 0x5b4028804f11b6 0x2b3c1a3834f069a 0x71448989070522))) (q (q (w 0x1f7c08881bb01ca 0x9bc567834f068e 0xd3602781490002 0x21dc00e801b0b91) (w 0x23ac16987f30eca 0x7342dc891315c2 0x1d643ed87cb0442 0x3443cc879d0ea6)) (q (w 0x64001800111a6 0x6ec06480510036 0x23aa3efc8ef04de 0x1fb43f4c2d315c6) (w 0x1f7a56ac01b0032 0xd1c1a780e5069a 0xd360a4826f159e 0x1f7e3c188af1051)))))) (q (q (q (q (q (w 0x2b4421d807b084a 0x1d9c41a8add11ee 0x1446981fd0faa 0x236c00e801b002e) (w 0x10ac2ef4add920e 0x2b963a386e295c7 0x39456e4ae7865e 0x1fbc3f44ae98376)) (q (w 0x5c0fe87cf0ec2 0x232a3f4c01b0032 0x9bc5744aeb9162 0x1fa2574c34d0292) (w 0xd1c1a780e50192 0x7144778149159e 0x6ec137834d15d2 0xd1e3b3883484df))) (q (q (w 0x246c48786650e15 0x23aa1a6c7310e8e 0x20d619787e985b2 0x641b1834d07ea) (w 0x2b3e148816d0036 0xd341bb832f07e9 0xd4416988f311d6 0x201446287ef159e)) (q (w 0x20b4417876b0ec2 0x5b400d801915a2 0x2b6c3f442d38522 0x5dc14c84eb0996) (w 0x23143f7884d10d2 0x20c43b587610ec6 0x109421d882d105e 0x1f943d688290222)))) (q (q (q (w 0x1d3c3a987570f72 0x1ec3bf87810f06 0x1400088d305a6 0x7400d8019002e) (w 0x5b4028804f11b6 0x21cc2e440058522 0x2b4c00288f685a7 0x7044838add1226)) (q (w 0x52417a82f7038a 0x1613781bb01ca 0xd8c191834d07e9 0x5b440288c506a2) (w 0x1cf41fa41c18522 0xd8c1b489170646 0xc1a1a6c29102da 0x1dac0e083990646))) (q (q (w 0x9a403d834d15aa 0x23ac15688db11a6 0x1b920e0c1bb15c2 0x6416c434d8646) (w 0x20a615687e98036 0x1d843e781c103f9 0x2b8447588290fde 0x1eb43c1810f1226)) (q (w 0x1e643cd87530eae 0x234c00288ef01a2 0x13c00d80170002 0x6ec07281490192) (w 0x1dac402400584de 0x23aa137c3510383 0x20d437148059052 0x2b4619186e2959f))))) (q (q (q (q (w 0x22bc3e44ad58e7a 0x2b6e2d885c88f93 0x1bca56ec4210ba1 0x231c4624ae98a62) (w 0x2bbe54c87f295db 0x177a578c3330dcd 0x1d84417843b083a 0x6400b82d90fde)) (q (w 0x20b2579c01d0036 0x197c21f870b15da 0x23dc48d890f0996 0x144439887471206) (w 0x5c37386e30a1a 0x22ec4264af5803a 0x13cc57cc82f15ef 0x245c2658541087e))) (q (q (w 0x1cf448188fb15f7 0x23ac57886e30a1a 0x844153890f15e6 0x241c569804511ee) (w 0x5c00a833915ea 0x237446a801d0032 0x21bc3fa48dd81ba 0xb64579c85315a7)) (q (w 0x21dc44f885095fb 0x1724580c4ef15ff 0x1dac45186dc9607 0x1724583c871160b) (w 0x1b92584c01d0036 0x1d841694b0b8e7a 0x2c3621f882f05a7 0x7400d80170996)))) (q (q (q (w 0x2c463b38852961f 0x16c45844b1389de 0x23742f689071613 0x39417a82f71226) (w 0xbd600288e70376 0x246a18cc3190609 0x5dc1db84eb0e1a 0x1dac3b388c510a6)) (q (w 0x20a418387ed0fea 0xc644758913064e 0x1f2c08781cb04ea 0x1d4c3ac87b90f5a) (w 0x1e5c3cc879d0e9e 0x234c17a88ef01a2 0x13c46d80030002 0x6ec07281490192))) (q (q (w 0x1b2001c00511ce 0x1a240474005871e 0xa9c10842f58af6 0x1da43fb43198672) (w 0x1d6633a807a89d7 0xc0a3cec2a707e9 0x17dc21747cb862e 0x16b428484a90dc2)) (q (w 0x2376286872f0ae2 0x174c58ac76110fd 0x172432f8b1790e6 0x23ac57885f3121e) (w 0x246c58486db0556 0x7400d850d11ba 0x23762e7816d11aa 0x243a58cc3b114f9))))))) (q (q (q (q (q (q (w 0x17dc2f988f7161e 0xce458486db15ea 0x1b8a46ec8dd1206 0x29fc3f64af58e62) (w 0xaac16c82f91613 0x10fa58dc01b0032 0x2c764268761105e 0x1d1c39e8afb121d)) (q (w 0x144448188fb11ee 0xccc57886e30a1a 0x5c46e89070bda 0x2c6c475801d0032) (w 0x2bee28886e091bb 0x7e258dc32f0dc5 0x2c7e3fc876b0f9a 0x1f3a590c01b002e))) (q (q (w 0x6c00b81f905a6 0x2c8417c86db003a 0x1b9a169c8dd11ce 0x80c37148dd8672) (w 0x1cc41db830707e6 0x243a101c32702da 0x2c863a2870b0cbe 0x2c8e00e801909dd)) (q (w 0x2b84592c1d10025 0x1d62593c8d5002a 0x1dac46287130ce6 0x23ac15682d90fda) (w 0x246c0bb855f164e 0x6c00c88d30406 0xc12101c04f11b6 0x80c483875983b2)))) (q (q (q (w 0x110c2174203864e 0x16b428484a90dc2 0x110e286872f0ae2 0xc8c593c3b70605) (w 0x7e455588c49653 0x5c18e86e51642 0x1f3c0fc4b218036 0xb64595c7ef0ec2)) (q (w 0x2c84596c8eb055a 0x6c00c80170a1a 0xb941c580c49643 0x7940ca8b2f85c2) (w 0x5457087cb0512 0xa62598c32311aa 0x1c4c0f9865f0cea 0x1dac3b088c50f9e))) (q (q (w 0xab416c87ed0fde 0x240c2af8b3111d6 0x173c594891b1642 0x236c00d8019002e) (w 0x14647380dd00a2 0x5457081df0025 0x1444838b2d11aa 0x6400b820311ce)) (q (w 0xc9c3ac40518036 0x43c028811083e7 0x1ee43f287ad0f06 0x1e6c3a787530eae) (w 0x23bc06887970f32 0x13c00088d305a6 0xc07281490192 0x1d2437040519226))))) (q (q (q (q (w 0x22ec45c42038a1a 0x23dc2d88b0e85a7 0x1d623cbc5f70eb3 0x243c3cb86e90a22) (w 0x5b419c83f3054e 0x2c8c3b488548eb3 0x5c0fc88fb0fae 0x1d643cbc8e70036)) (q (w 0x235422187311206 0x1c22221c5cf02da 0xb643f6876b118a 0x19cc2b18a7d11d6) (w 0x1ee43c0817700f6 0x1eac3d6874f0ea6 0xe6c1d088f3021e 0x446984431236))) (q (q (w 0x13c46d801b0032 0x1b8a221c3990202 0x23562f687598672 0x1e5e3cb8b0f8e62) (w 0x1d1c3848665121d 0x2cb60fc88e69643 0x23143e78b2111aa 0x1ec3b587610ac6)) (q (w 0x1e043f687ef02ee 0x1d3c3a982d90f72 0x29f43d587ad11d6 0xe6c1d088f3021e) (w 0x110c48387971236 0x5c00088d305e6 0x13c46d801b0032 0x3940a481010192)))) (q (q (q (w 0xc0a001c3990006 0x244c00188ef0646 0xe02883990192 0x1b743f688c71145) (w 0x110e3b287d280a3 0x1ab23cbc31d0605 0x2cce462876b112e 0xfca59ac38306b5)) (q (w 0xc5c1f74b37854e 0xdf41ad4b39871a 0x2cf61ef835a9677 0x2b0a59fc5f3121d) (w 0x22d43d64b418c5e 0x2d1627788fa9687 0x2d1e38684a50e15 0x239a5a4c5f715e1))) (q (q (w 0x17942f98907038a 0x1eae45987aa9697 0x1b825a6c42b0a11 0x2bac3854b4f8be2) (w 0x1d844268b4496a3 0x6400b80f30f42 0x1a943774b45803a 0x219c45e870b0b22)) (q (w 0x1dac3b08763118a 0x13cc425884d109e 0x245c48788fb0a82 0x1d2439e87471206) (w 0x2d4e00e80191226 0x244a3d3c86f0f4d 0xc5a9891b0e62 0x2d56324806c96a7)))))) (q (q (q (q (q (w 0x20bc5abc8bb10e5 0x132c2d88b0c96b3 0x241c47b890f1206 0x23542fb85f30a1a) (w 0x239c48986e30dca 0x5c5a2830b0622 0x2d4c001801d0036 0x6441a86e4961b)) (q (w 0x132c48748358036 0x7400b8b4b087e 0x6c00c8ace968b 0x1dac3cf80f2959f) (w 0x1ec2b18b21118a 0x43c3d687530f02 0x240c48d83a10736 0x446987490e62))) (q (q (w 0x13c46d8019002e 0x1e7e45d87ee8f03 0x1b923c0c7811225 0x17dc5964b21865e) (w 0xdd2596c01b002e 0x132c4814375901a 0x17cc372890f0a1a 0x23dc473843f0672)) (q (w 0x20cc5678b2d03f2 0x1d843b287ef0fa6 0x5c07987a10f4a 0x1e9600e801b0032) (w 0x244a3e9c4990e11 0xbdc17987810f4a 0x5244778b0d05da 0xc7437242f38006)))) (q (q (q (w 0x1e962f286e08f03 0x245c2af85310b15 0x1d2439e891b1206 0x14bc279480d876e) (w 0x1e04286890311f6 0x20a44758797101a 0x1d8c3f7884d10d2 0x3cc3d087a30ec2)) (q (w 0x1fbe00e8019002e 0x1c3c332866700f5 0x162c432876b118a 0x246c487855f0a62) (w 0x1cc43a38903122e 0x236c46987490e7a 0x20a6144808e901b 0x246a46dc55f0b15))) (q (q (w 0x1d8443388db164e 0x23ec29784f3109a 0x2034372850d1206 0x7400c87ef0616) (w 0x1d5c3c180030192 0x1eb4088810f0f36 0xbac06887990ea6 0x52400088d305e6)) (q (w 0x1c723abc913009e 0x1e8217ac71b05ea 0x3cc16e879b8f3e 0x1fbe00d8019002e) (w 0x20363848aed10c9 0x157c298865f0b16 0x240c48b891b121e 0x1d2439e87310e8e))))) (q (q (q (q (w 0x132c58e8b2291b7 0x23dc487890311f6 0x1b942fb85f30a1a 0x7cc48388db0dc6) (w 0x1fbc185831311ce 0xe641a1879711d6 0x7400b89130eae 0x44408780030192)) (q (w 0x3443cc87530f5a 0x446982f305d6 0x176a000c04f0292 0x1a5438c40038856) (w 0x1f3a068c579009f 0xeac181414996ae 0x16c432f85d283e7 0x1d5e2d885d485e7))) (q (q (w 0x197c3ccc5b10ba1 0x1fbe537884e8f5b 0x1f2a469ca6f0fe1 0x191c5aa48db876e) (w 0x2c7632386d8961b 0x2c9e00e801b15b5 0x1bca596cb011589 0x2bb44384b4b91a6)) (q (w 0x1f4645887d096a7 0x1f5a5adc6730e11 0xe3437e47698ed2 0x2d7618e86e68faf) (w 0x1bba5afc4cb087d 0x1d8c45e8b618c5e 0x23ec2a084f3109e 0x23fa5b1c01d0032)))) (q (q (q (w 0x2d8c4874b658abe 0x1cf43a38903122e 0x214c5914b638e92 0x20d447d87f50ece) (w 0x23ac1a688ef0556 0x2c4c3fa48359642 0x161c21f4b6785b2 0x20d65b188348b0f)) (q (w 0x1fc41a987631011 0x23ac47982dd055a 0x1bf41b1838d06fa 0x642968541122e) (w 0x2d943864b698036 0x13cc425876b118a 0x23ec00e801916d2 0x23aa5b5c50d1206))) (q (q (w 0x132c59f4b6d8556 0x2d140fc843f11ce 0x1f3c00e801b002e 0xcbc5b64b3f905e) (w 0x2b3e59f86e3159e 0x1fd45678b2911dd 0x213442987610ece 0x7400c8b6909e6)) (q (w 0x14344818b6b1236 0x2ca628888f711f6 0x7cc3cb880511e5 0x1fd456788ef0646) (w 0x213442987610ece 0x23dc59483991646 0x1434288890311f6 0x40648b63106a)))))))) (q (q (q (q (q (q (q (w 0x219c5b2858a8003 0x1504279884d0ec2 0x240c48b891b11f6 0x643a4873d0e62) (w 0xc2c3724767803a 0x20165ac843e8f2f 0x17cc48784cb164e 0x1f5c48b4835920e)) (q (w 0x23ba567c52d0a82 0x17944738b310622 0x10fc265890f0be6 0x13cc4268761105e) (w 0x7400c8017159e 0x23ec286890301ba 0x1b8c3cb851111ee 0x235441a4acf8616))) (q (q (w 0x2b3c475831311ce 0xc2c00e80170dc6 0x144447b850d1206 0x407287670f2e) (w 0x231c41640018192 0xda41a940e590fa 0x1ec3af87888ecf 0x1e261bb82e08ebf)) (q (w 0x1e723cbc29d07d5 0xeec047479d8656 0x1f4e24b87d2905b 0x1bc2000c0011225) (w 0x22d440748358c5e 0x1e144498814901f 0xe9603d83a5102b 0x238a567cac710e1)))) (q (q (q (w 0x21c2594c0010676 0x2d8c4894b31918e 0x145459486e4967f 0x2aba000c00111c6) (w 0x2cfc00048e38cf6 0x145437340019226 0x2ca657688b6955f 0x21dc2e44b3f8dde)) (q (w 0x1b8a5a2c8510eca 0xcd43724b59866a 0x2d960dd85dc96c7 0xc125b4c6271215) (w 0x1a0c2ed4b6b83be 0x2dc6213850896df 0x227c4194b738ade 0x2dd60e883049067))) (q (q (w 0x83a5bbc19505c1 0xa043674b79839e 0x12345aa4b7b8db2 0x1a1455b4b558272) (w 0x2df62b785a4956f 0x16b25bfc38d05c5 0xedc38e4b818a32 0xee434487209707)) (q (w 0x5640b283f08e43 0x2e1e2af8a3c970b 0x2e26189803901e5 0x1b625c5c3910df9) (w 0x17402f809f0ca2 0x260428685ac971b 0x1b5a5c7c09b013e 0x122c20c4b918d0a))))) (q (q (q (q (w 0x14442868a169727 0x1b42a88650972b 0x10b45b74b97891a 0x2e66554846296df) (w 0x2e6e0bf85510b51 0x17725cec31f0601 0x125cfc68503ba 0x76410840058722)) (q (w 0xc2c1b183f49743 0x296a5d1c2d905b6 0x16c42d98a530cf2 0x11fe23f8418974b) (w 0xb6241bc8b3106d 0x2e9e05d81a90626 0x43422d84571505 0x87429285230212))) (q (q (w 0x218c44a4ba98432 0x19de03d86770f0e 0x171444acaff09d1 0x29c443a4bab8822) (w 0x2ebe2088bad8b8a 0x13b25d8c0bb05ad 0x1bba5d9c8c11622 0x1d3c3a64bb58c4e)) (q (w 0x1d3e58085c48e9b 0x13b25dbc4110b89 0x2edc4ba4bb98176 0x1dce3b980589777) (w 0x174a5dec623176d 0x2b453b4bbf8376 0x2f0e1db871a9783 0x25d45e2c41112f1)))) (q (q (q (w 0x2f2605b82d6978f 0x1ea5e5c511178d 0x102c54a4a8d951a 0x22d43a847538ea6) (w 0x2a5631185c48ea3 0x2d443fe4bcd8b66 0xacc36e4b5185f2 0x2f4639c86f8979f)) (q (w 0x13a25e9c6270de1 0x26544c68bd10a5a 0x171431086270c46 0x26242d98bcb12f2) (w 0x17125e8c873109a 0x2f562d986290826 0xb9a5e8cbd11321 0x1d043814bd7871a))) (q (q (w 0x2f662a086ee8e07 0xfd25edc40f0b89 0x19a42e94bdd862e 0xfc41be897097bf) (w 0x1ad25f0c3990736 0x132c3554be38996 0x2f9e18e82e097cb 0x2612537ca6f10e9)) (q (w 0x17cc2f6898d1512 0x26410482130376 0x7ac3564be9813a 0x16cc32b85d317d7) (w 0x2fb64c2862712ca 0x174c1db81c512d9 0x263436a86550d42 0x20403f898517da)))))) (q (q (q (q (q (w 0x26242d9809f013a 0x2f443b0889910fe 0x2fb64c886df12ca 0xacc17c81ed0d59) (w 0xedc385899897df 0xe645f58bef12da 0x26042088b5e97df 0xc444b0851b12f2)) (q (w 0x14344c041f183e2 0x7c417c81eb17c6 0x26641db896d0566 0x26344ba8bef0cb2) (w 0x189c5f685e50bd6 0xe341cc89950ca2 0x17436f83f507e6 0x1fec04e809b00be))) (q (q (w 0x25c44648899105e 0x25940d489690f12 0x1d8443f899117d2 0x26240ce85b317a2) (w 0x132c288897483e3 0x2d7e31186590d56 0x26645af87471319 0x1b8c3a487311302)) (q (w 0x1d844c8889903e2 0x25a20f8c98917a2 0xce419789650352 0x228a0f8c99103e2) (w 0x2a4e36e84ef1526 0x1bd25afca6f17a5 0x21d42e34bd18fde 0x19a42e84be98ec6)))) (q (q (q (w 0x2fbe43885c697db 0x2c025f8c8c50ed6 0x1be25f9cbb70822 0x1c9c37d4bf58e4e) (w 0x2fe62d985c697ef 0x177a5fdcaff09e5 0x77c2f14bfd83be 0x300619986e297ff)) (q (w 0x2642601c7410da9 0x25b2602c9610a2a 0xe643864c078646 0x302e32c87089813) (w 0x13a2584cb0905f5 0x18f436a4c0d8822 0x303e04f809d0cf6 0x30460408b990c2d))) (q (q (w 0x1122609c1a905b1 0x2b6a60ac403083a 0xd8c3794c178352 0x306e1558b049833) (w 0x30762d881c70ba5 0x307e02f805b0ab1 0x2622610c0d701f9 0x114c30586550c2e)) (q (w 0x231429186dd0e12 0x1732611c8571146 0x25840d480bb17f6 0x1044197833b12d2) (w 0x309658884e897f7 0xb543f6876b1845 0x1bec1b18b2112d2 0x1884372830b0b82))))) (q (q (q (q (w 0xb545778ac49847 0x2c844b44c278352 0xd8c1858c23184e 0x25945fd86210df6) (w 0x1b842f589750bda 0x1e044b64c238dca 0x25c415682b312d2 0x2e64009861d0462)) (q (w 0x188431189891846 0x25d44c6896517f6 0x23842f585e50bda 0x1b8437280811242) (w 0x2fee45888809733 0x22c43fe4c239196 0x30542e847fd9196 0x1d8c425888109e2))) (q (q (w 0x1c2446288cb0ed6 0x26419489610176 0x22923b1c65f013e 0x71436e85d3162a) (w 0x25b460ac2ab162b 0x1a8c32f85fb0ec6 0x1d8e0f489850b62 0x2ec4b6832912c1)) (q (w 0x214436e84f10556 0x21dc3b587651146 0x25d42088ac510e2 0x6a43b1898d0be2) (w 0x25923b1c9850b62 0x2c844b487630672 0x264437286e11732 0x14b42c9859512fa)))) (q (q (q (w 0x266460f89790ab6 0x165626585888b27 0xb623b1c1c50ba5 0x144437347658176) (w 0x17ac288844e9733 0x307e04f80990856 0x30323efc7df00f5 0x21364338761109a)) (q (w 0x1552614c65f0e11 0x164c615c05f00b6 0x30b62f286d68b27 0x30be04f809d0e72) (w 0x1552618c51516c5 0x17c02d85930ae2 0x2cc659887f88b27 0x1c6a619c1a91585))) (q (q (w 0x174c1cc8c358caa 0x1fe63fc887d05f2 0x149261bc6210df5 0x16e42e84c398202) (w 0x17b44b24c3b8cae 0x35c19480fc987b 0x1b9a61fc09b0132 0xb4c4334c418646)) (q (w 0x31162c586f31887 0x1c22623c3ab12e1 0x312e3778c499652 0x225a626cb290de5) (w 0x31464628c4f918e 0x13ac16a4c538d56 0x315637981a91186 0x228a62bcac7116d))))))) (q (q (q (q (q (q (w 0x2aae36e81f91556 0x1d863b088b90ddd 0x31664c4867b0da9 0x21f43b588b70ddd) (w 0x2e3604e8b8c8ed7 0xfca62dc3690de5 0x26c1db8c5d8646 0xb5262fc731013a)) (q (w 0x1cc44c84b4b9696 0x318e31286ee98c3 0x2e0a436c86f10d9 0x195436a4c658e56) (w 0x224c3df817498cf 0x1742634c07b0f0a 0x1ea635c89f1106 0x29fc42547838f06))) (q (q (w 0x26c1978ad698db 0x188c5fc4ad7813a 0x26344c481f118df 0xb5a638c6810d16) (w 0x2642569c85315a6 0x30ac2bf859d171e 0x227c44e459d8b26 0x30ae46686b3171f)) (q (w 0x185a639c3990601 0xe40fc4c758caa 0x177263cc1c518ef 0x1d244c84c7b83a6) (w 0x1b4c33c898898fb 0x27c04e86210c4e 0x1c2457588a698ff 0x16c432f8aeb8dba)))) (q (q (q (w 0x27404d8be09903 0x2f8460383f297c3 0x2f8604e809b0732 0x19a436a863d1311) (w 0x301e04f809d0caa 0x320e39386810e31 0x15542ac87430b59 0x26c02d805f0b3a)) (q (w 0x1c2a2cec593013e 0x104421c4c858732 0x10442794c878996 0x16c43178bb69913) (w 0x323634587189917 0x2002647c62f0d55 0x4842c548019036 0x20c645888309923))) (q (q (w 0x1dae317876b0f59 0x1c62649c7471641 0x1d1c3d24c958e62 0x326639886e4992f) (w 0x233264dc7310e39 0x22c43d14c6b98d6 0x327e4588874993b 0x1d8635587611131)) (q (w 0x13a4538ca71109d 0x213a651c4111943 0x18bc651484f9162 0x329639287189947) (w 0x10e4653caf909d1 0x2a8417c4ca98822 0x32b61e083089957 0xb525a2cb4509d1))))) (q (q (q (q (w 0x1cb45334caf855a 0x2b3c2e24cb18e4e 0x2bbc16a4acf8ba2 0x2a6e54d88a89967) (w 0x7e23bfc8b30efd 0x16cc52741498292 0x10845e04cb58b62 0x17442e982d7080e)) (q (w 0x21dc44187ed0b8a 0x22a4451889f118e 0x269450982ad179e 0x14542888a0113da) (w 0x1b841c383c90616 0x1adc586871d0dc6 0x2fd40a0857b0c42 0x24ec47d8a29011e))) (q (q (w 0x28bc49e88fd12ee 0xd8c34486870caa 0x220e340867b196a 0x228e0d48cb31865) (w 0x13b2441ccb11105 0x285440d852f10aa 0x268c05d82d70fee 0x1fe23fbc363172a)) (q (w 0xc9c106899f0376 0x2494472899b008a 0xb5c16a80bb033a 0x21dc463889f0fe6) (w 0x104461385c510e2 0x19ec65a83630fee 0x1b8435e86210d02 0x2fd435b86e30616)))) (q (q (q (w 0x15ec38e47f98e4e 0x23c5e7c3c91783 0x2f02658c93513d2 0x24c2553c08f154e) (w 0x2a9c0188033195a 0xdf437e4cb19962 0x32e6396859d196f 0xc744b28c7912d9)) (q (w 0x1fcc65789690666 0x21dc45d889f0f9e 0x25844ba85cb10e6 0x14542888bcb03e2) (w 0x261437186e10616 0x16cc39686810d6e 0x25b2439c6211312 0xab462f88a3061a))) (q (q (w 0x17cc4b28ad712d2 0x21cc61786d7130a 0x18841b18cb912e2 0x16746078bf50dfa) (w 0x21ce396809d013e 0x1be443bc4870da9 0x23c46c8b0d00da 0xee41c78391079a)) (q (w 0x2a6e54d86dc985f 0xaac4f44c798822 0x15ec6174cb9855a 0x1cb438c871b0af2) (w 0x2b4c2744c2f90e6 0x290c4d5852f0176 0xd8c20887f9146e 0x1bb444187f70d02)))))) (q (q (q (q (q (w 0xab41558cb08fef 0x1d662f987588ff3 0x14343fb48838e5a 0x1b8c370830b0a2a) (w 0x1a243fc8bf50d6e 0x1cb44398c2f0d0e 0x16c41868c268fef 0x24e44988929127a)) (q (w 0x31941dd808f1292 0x1fe434083630e3a 0x1cb443986870d12 0x32c62088b4495a7) (w 0x16e449e8cbb8352 0x252449c8929129a 0x2b4c2bd8cbd811e 0x1a1c33d868110e6))) (q (q (w 0x14b44418c2f0d12 0x14445a747f78fee 0x15ec1dc8cbc9107 0x1adc38c871b0af2) (w 0x21cc3d286e10be6 0x2fdc31e86fd0a5a 0x1ade39688830fee 0x23c49c8c791279)) (q (w 0x15e465a87f915a7 0xee438d4c2f8af6 0x2b4a65fc689197b 0x1c7455287f90776) (w 0x1fe665a8cbf185e 0x1794569c4fb0bb5 0x21cc3fc86811906 0x1fdc5fb863d0c42)))) (q (q (q (w 0x1ade35b872d1106 0x1c6a3fbc5791549 0x22aa3fcc6890786 0x214e42986dd10de) (w 0x320e2088c2f89d2 0x20b2414c0331051 0x20b61dc87f710e6 0xbd2452c8a50db9)) (q (w 0x1fdc439872d105a 0x1fde2f98c0085eb 0x236400881b505cd 0x2fdc3248b0d027a) (w 0x24b43fb838d0dfa 0x21cc35b82f511b2 0x16c45d542f58e5a 0x20b624484e28d6f))) (q (q (w 0x21ce1da80d30605 0x132c32b86250d55 0xf7c1e8830097ef 0x153c2a8806c87bf) (w 0x330e6298a7a9983 0x21a42a38c910de5 0x19c3274c91917a 0x77c1844cc580d2)) (q (w 0xacc1cd8352998f 0x22c444085d29993 0x33360ec83009997 0x171c2e685b50829) (w 0x33460f585c6999f 0x1932412c8b31049 0x2a3a325c64b00d6 0x19361b083590262))))) (q (q (q (q (w 0x334e37882d31131 0x16c42e94cd58d5a 0x1d2c27086d699af 0x336e3178a2c99b3) (w 0x2e6266ec5f70dd1 0x313c43e4cdf8bee 0xc7c592830090fb 0x60a592c93d11fa)) (q (w 0xfba627c157025a 0x337c5174ce186ee 0x33962fb86e699c7 0x1c22673c23106b1) (w 0x1ba2674c55f0cd2 0x33b62fb8ceb8a22 0xfb41f9837b0305 0x15ec2b88aa7053a))) (q (q (w 0x2a9e38d871d0972 0x198c03d88150751 0x17bc5cc43a98cc2 0x33be32a85da902b) (w 0x1bc2678c68b0e45 0x6ec1054cf39652 0x14c43774cf5833a 0x33e60cc835899ef)) (q (w 0x1ba267dc197036d 0x28aa67ec5f70a3a 0xdf437d4cff8c46 0x18843178a311a03) (w 0x208645a88209a07 0x1f9a682c22f06b1 0xa5c3bac0590eea 0x34262988c629a0f)))) (q (q (q (w 0x1fac20a88631045 0x1ab4355829708e2 0x1d463a8800c9047 0xfc2411c3f71045) (w 0xce45174d0b82fe 0x4a671cce31a1b 0x28a42f685dd03a6 0x1d1c5198a2d0cbe)) (q (w 0x195449e88fd0e62 0x197c46a8a289a1f 0x344632a871b1466 0xdec1bc848900d9) (w 0xa9c36883ed0dae 0x343c6888a2d0be6 0xce44bc88fd0caa 0x34462988a249a1f))) (q (q (w 0x226445d88b90dde 0x1d1c516862f0d56 0x1cf45188749144e 0x22c445386dc9a27) (w 0x289c2658d12914f 0x284c3a38749145a 0x1aaa689cd0f19c6 0x14543724d1599a6)) (q (w 0x24f44bc8aa71a2f 0x345a553cd130672 0x81c1f64d198672 0x346e19c83770f12) (w 0xb442c182f701d9 0x1bc4377870b0e12 0x22e446285c705e6 0x231c43a87a31102))))))))) (q (q (q (q (q (q (q (q (w 0x226444b88b11176 0x16c431786ab1136 0x4e403640ed861e 0xfb41f7825b091a) (w 0xb461be86fb0dfa 0x1b92076c4cb01d9 0x3b451382f78a1a 0x17b468d8a2913ae)) (q (w 0xb445188d19134a 0x344c5538a330672 0x2c944f68a131a1e 0x1b8c4bc88fd19c6) (w 0x1b8a076c3391a26 0x3b451682d18be6 0x323a076c3391a26 0x1e8e466889f113a))) (q (q (w 0x231644e889f10d5 0x1bc22d1c5a30db1 0x22e441a4aa78c4a 0x218c3bd4b259176) (w 0x18bc5f1477b80b2 0x2dc1b882d699c7 0x343e2b2870c816f 0x9dc17c4d138746)) (q (w 0xdc43794d1b84f2 0x28ba68fc5471a3b 0x15c438e40ed81da 0x1dfe3bf807a9a43) (w 0xd62691c42d0975 0x190c37d42298452 0x18fc320806c9a4b 0x1bec5aa86fc8c83)))) (q (q (q (w 0x349e26f85aa96ab 0xd6a694c16306b5 0x4b41f7415782ae 0x222e45d888a9a57) (w 0x3fa3f8c8b10fe1 0x142c2234d2d8082 0x227c44744478856 0x9242658822911f)) (q (w 0x72435585c50de2 0x16c43178ac30f5a 0x22e444e865f05e6 0x22ec44f88751102) (w 0x232c46488cd1162 0x28c4513865f0e16 0x1d1c39e8749145a 0xe640f4897711f6))) (q (q (w 0xeac4f683b11466 0x208e5178a2901da 0x1c2a45cc42d19dd 0x284c26588b918a6) (w 0xe6431788151173 0x25e41d683af011e 0x28c441185ed127a 0x1d1c51683d70e7a)) (q (w 0x289c07683b11466 0x1aaa40aca2f0e92 0x17143d688238866 0x227c43a8881113a) (w 0x1c2c46588cd1162 0xec4519865f0732 0x205468185b101da 0x21d46768a1290eb))))) (q (q (q (q (w 0x28b451788150672 0x12b436c48759452 0x12ac36b48818da2 0x2054168489d8972) (w 0x5f41fa42d190ea 0xb461688a2e90eb 0xb42629c63d0df5 0x144445c42d19a1a)) (q (w 0x289a45cca2d0732 0x1ba468188b90a1a 0xeb41d7808f0bda 0xec4519893d12f2) (w 0x28b4168881501da 0x10b42f148b9945e 0x22e668688b899df 0x17a436b84a90bb5))) (q (q (w 0xb4445c82a7156e 0xeb41d7808f102a 0x3b6076893d12f2 0x11fa168c04101f9) (w 0x26c627447f804a 0x6d601181b4902b 0x106a0dbc023036d 0x9420c441b804a)) (q (w 0x79601981e48833 0x6e20f3c03303cd 0xcc0f141b98046 0x36e01880da83c7) (w 0x60a45cc0351561 0x8ec55f41838136 0x11601780448477 0xaa2021c02f0085)))) (q (q (q (w 0x8406342a9813a 0x31601080c4818f 0x139a272c09f09c9 0x27c27144e7813e) (w 0x11e017804689c7 0x10ba20bc025082d 0x945c9442f806a 0x2ade3938c0e9563)) (q (w 0x20b255fc515187d 0x1cf456b482d813e 0x2e4e197878895af 0x33ea607c73d1a01) (w 0x6405f4c3f84a2 0xfe00b803e817f 0x1342267c097099d 0x5c01d44d1812e))) (q (q (w 0xf600b803c8077 0x1052266c0970999 0xb42124415803a 0x108e0168422884b) (w 0x72a0e6c02b0399 0x6c0d641cb8056 0xa5e04a8296835b 0x5da060c0190181)) (q (w 0x24c0ba41778126 0xa6e04a829a82eb 0x2e6a14cc0950531 0x1cd43904b9b8e86) (w 0x21ce19088728e43 0x3042627c33d19f9 0x26c5aa4c118e4a 0x29de0158a7696ab)))))) (q (q (q (q (q (w 0xea2567c5b1159d 0x16cc63c43a98cbe 0x1d563aa800c99f7 0x323adc75b0019) (w 0x1de402c400d8eba 0x1dde3bb80588ebb 0x1ea02cc77d00b1 0x1e1c03d47798f0a)) (q (w 0x1df63c780a880f7 0x2a23c2c78b0151 0x1e3405447878f22 0x1e2e3d9812a8153) (w 0x552095c7b50255 0x1f040c941558f6e 0x9363f1824c8327 0x1b72200c81d0801))) (q (q (w 0x22ac36e478d9152 0x1b7645686dc8f1f 0x9320c9c89f0325 0x21bc42e424d913e) (w 0x4ae437812a8f23 0x10020aac86f02a9 0x206c3d4440190de 0x1ece40d880a8f53)) (q (w 0x215a3c3c81b0f0d 0x231c3c247b5918e 0x1ede45d88068f0b 0x22923e0c8bb10b1) (w 0x22c405447e39176 0x1f6645987d88153 0x1f0a3c9c8b50f25 0x22d43ed47c3916a)))) (q (q (q (w 0x201e45a88388fb7 0x1f123b8c8af0ee1 0x22bc3aa47c5915e 0x202e449883c8eab) (w 0x1de23aec8930eb9 0x218c41f47799126 0x1d6e431875a9037 0x205a03dc86300f5)) (q (w 0x206400648179032 0x16640c8058801b 0x4a018c0310025 0xbc0094087810e) (w 0xce0198012805f 0x4a01ac0350025 0x21400940838106 0x20664908012810b))) (q (q (w 0x4a40ec9410025 0x24a40094839926a 0x20fe4a48012907b 0x4a42bc9250025) (w 0x24e40094859925a 0x218e4a6801290bb 0x4a437c95d0025 0x2514009489392aa)) (q (w 0x22964ac8012913f 0x4a454c9310025 0x254400948ab927a 0x46008808e8027) (w 0xfa047c8d9011d 0x9c01d403f804e 0xf6013803c8077 0xea01fc091007d))))) (q (q (q (q (w 0x24401e403b8122 0x11600f8044807b 0x11a021c01f0085 0x8c61f4047803e) (w 0xbe00f802e915b 0x23a40cc8e11031 0xeac59d408f91c2 0x2076480881c915f)) (q (w 0x20f241cc8f51071 0x242441f483d91d2 0x215e4728856907f 0x217242cc8ed10b1) (w 0x2434431485d91f2 0x21be48e886e90c7 0x227a449c9151125 0x2464452489f920a))) (q (q (w 0x22a647888a8914b 0x4a455c8fd1155 0x231435a40139222 0x69c56148b18b1a) (w 0x28142988a029167 0x185c12a861e916b 0x23162f586e69177 0x6d2463c8b50ddd)) (q (w 0x236617282e304ba 0x178a470c1a91599 0x1bc248cc0350066 0x18bc470892191a6) (w 0x93c30c492586d2 0x2762127c2a904b6 0xda44ed89298a62 0x231e46386ef0de2)))) (q (q (q (w 0x278a496c8e113a1 0x24c64e58a0d124a 0x291249ac099008d 0x841724939955a) (w 0xe6c386493d8046 0x18bc3138a589283 0x25262d985c4928b 0x253665a86270b89)) (q (w 0x183a4a8c94914bd 0x302c4fa49558cae 0x297a4acc94113ee 0x25464a8895d8c4e) (w 0x2ab652285311471 0x267a59dc5b917bd 0x18625efc9a11282 0x29a261fc2310c82))) (q (q (w 0x33f64fc8a0d1282 0x66a681c1dd0bc5 0x60a686c2870516 0x14c45204d2f82ba) (w 0x189c4fa4d31949a 0x2f7e5ef89b49a67 0x34d626484c31519 0x113a326c2310c99)) (q (w 0x28f269bc4ab096a 0x186a69cca490a62 0xacc17c4225844a 0x34f61a185249a77) (w 0x29d269fc80708bd 0x2d0c5394d418b6e 0x16d42d9845e9a87 0x1fb43da8b050a46))))))) (q (q (q (q (q (q (w 0xd8c0028caf08ce 0x5b453983ef100e 0xab42c4858b0fa6 0x3516386839d073e) (w 0x1fc43e08d3d195d 0x1c346a2886910ce 0x3516427885a9a7b 0x45c08f852509da)) (q (w 0x1f4c3bc87bf02ea 0x351e29785890b16 0x42c6a4c7b902e9 0x28408c80bb0e9a) (w 0x16d42db85250b16 0x1f044368d4b89da 0x2324467884f114e 0x351c4d34d4d9196))) (q (q (w 0x353e491895f1352 0x35026a8c0bb1825 0x16c43f14d538b6a 0x117c3aa883a9aab) (w 0x35662d88a289aaf 0x13a26adc5b11629 0x1dcc29f8d5d8826 0x2f405a83650e9a)) (q (w 0xb6465785b50b6e 0xab457b879f0fc6 0x117c40587be9abf 0x1d743df480b82ea) (w 0x188437c4d6182ea 0x35963f188c89ac7 0x6ec0fd4d679282 0x1bf41c886429ad3)))) (q (q (q (w 0x350c0874d6b8df2 0x22245d486109a87 0xcec3724d6d8f6a 0x35c615687e29adf) (w 0x35ce4be80111039 0x35d604b80930b1d 0x10f26bbc5eb0dc1 0x5b41f94d798996)) (q (w 0x35f60868a829af7 0x19a44f085e513b9 0x1b926bfc7091816 0x17943714d818652) (w 0x28ec1918a371b07 0x1c2460589ef0cd2 0x1dd414c4d859282 0x361e0fc81fd04d2))) (q (q (w 0x36261cf839d1519 0x1c226c5c4a909c5 0x19a45754d8d9192 0xe6c17d4aeb8b72) (w 0x1bae19d86ea9b1f 0x34ea6c8c39b152d 0xe6c18681c50ffa 0x14bc2764d939282)) (q (w 0x4fc2aa4d958176 0x250456889d09b2f 0x197c40685949b33 0x216c5d483509b37) (w 0x302c5164d9d9012 0xc8c4f54d9f9456 0x368e0e28b3a9b43 0x36961b281a505a9))))) (q (q (q (q (w 0x16226d3c0d70605 0x6fc53a4da9898a 0x5d42c84dab8386 0x260c4a38a8c9b5b) (w 0x132c32c86aa9b5f 0x29cc23c8a8a9b63 0x9a43bf4db38b92 0x36de05d899a9b6b)) (q (w 0x36ee28a8db989da 0x36ec372833b1b71 0x350624f8d409b73 0x43408583ff073a) (w 0x1494291870d0e12 0x212c3da8aed160a 0x239c4b182ad1b72 0x157c4df852f124e))) (q (q (w 0x35c07c4db99382 0x36e66dc89ca9b77 0x361a6dec5e51451 0x1f44657836706ca) (w 0x16cc3f14d878fe2 0x171a6dfc8c9055a 0x30de4658c9f186e 0x14b451685951425)) (q (w 0x28a46b587a51aee 0x37064bc88fd1456 0x257c6e1c9231abd 0x1b946e080bb0676) (w 0x1fa4467886d1192 0x232c3f882ad05b2 0x13143bb4dc18b62 0x2b429687550b12)))) (q (q (q (w 0x28ac4d28a131ad6 0x35d44bc88fd1276 0x131405d8dc2898b 0x370428a85111aea) (w 0x21b446485b70b6a 0xab416c87e9119e 0x1fc4657836506ce 0x32bc1b18c371196)) (q (w 0x13160d488cb0fe2 0x268c61bc52f1819 0x1b9428a8511134a 0x36fc262830b0626) (w 0x26ba262c8cb109e 0x14546b74dbf8b2a 0x2ee46e1c9a71b83 0x16cc51c8d6b0a5a))) (q (q (w 0x232c42782ad1aca 0x36a26e2c97d1202 0x37145124dc78a7e 0x3712262c4c51b8b) (w 0x117a262c4c50abe 0x5d42c684690926 0x1d4400687bb1082 0x42c1ff85b30b6e)) (q (w 0x148c08487bb821a 0x352c4534dc58a4a 0x254c51e852f0abe 0xab42628a2f1226) (w 0x23243e088cb109e 0x367a262c8cf10da 0x352e30086691b7a 0x1c341cc81a91a79)))))) (q (q (q (q (q (w 0x352c5158d6b0a5a 0x1b9428a89a50626 0x24ec4f68ad10646 0x25044bc88fd12ee) (w 0x2bf45dc4d3d8e12 0xcec5ef4afd8176 0x1b941858afd069a 0x352e1898afc97bf)) (q (w 0x352c6a7884d1345 0x6a45ef85150a22 0x14941a182d697bf 0x212c42a87b509d6) (w 0xab418980bb1772 0x14bc5ef4d4f8a5e 0xe7c156833f1a7a 0xc0a5efc70d073a))) (q (q (w 0x26c469ec0d70642 0x2f7c5178cfd1a9e 0x2f7e3868399067e 0x104416c8af309e5) (w 0x14b418980bb0352 0x14446b589a7142a 0x36143728a390a2a 0x25f451e89ef0646)) (q (w 0x25045ef8a251202 0x35dc51b497d855a 0x2c1450a85b10a22 0xb643d087ed1712) (w 0xab418980bb1abe 0x6a44bd893f11fe 0x2f7e2af85831b86 0x6a45ef8d4b1b85)))) (q (q (q (w 0x289451e855f055a 0x1316262897d0abe 0x245c4ab82ad1a99 0x345a4bec55f0a5e) (w 0x27ec4d98bdf8646 0x25f438689411a9e 0x28c451f8a670abe 0xab46d244c5898a)) (q (w 0x150c29f8a8a92fb 0x13162628db89abf 0x352c6c2cdc11369 0x2a0a6a5c2ad0352) (w 0x42408683ff08d2 0x219c29285230b12 0x212c57b87b5160a 0x2bf45dc819f034a))) (q (q (w 0x273a6cfc52f055a 0x29a4519852f1a96 0x26a2262c4c51482 0xc2c18986e50a2a) (w 0x36966e089a89a97 0x352c15682d90176 0x24146b54d4b8352 0x2ee46d24db99302)) (q (w 0x16cc5228db90a5a 0x1fb43fa8b051622 0x352e4e182ad1a96 0x292a6d2c65914f5) (w 0x352e2628a271a96 0x29226dcc6790bb5 0x355a262c4c51a96 0x1624209810d0926))))) (q (q (q (q (w 0x16dc2d985250a46 0x1f0443684e90b6a 0x2324467884f114e 0x35026a5c52f1196) (w 0x1ed458285230b6a 0x2bc20884e91096 0x1454288899d13aa 0xe744e883230dca)) (q (w 0x1c344a08709073e 0x259c49588eb1a96 0x9326a0c52f0abe 0x133c0d38633052a) (w 0x124c3a688430ee6 0x10441a78109068a 0x148c2c4840b0826 0x1f0443684e90a4a))) (q (q (w 0x232446688cf109e 0xaec15c852f1196 0x13a420889d4849b 0x216c372884f0a22) (w 0x1c341a585250646 0x350415989d1049a 0x157c4b3892b11d6 0x16d422f424d8a5e)) (q (w 0x11a43af8b051082 0x42c24f839d0696 0x35fc38687090b12 0x219c29285231b32) (w 0x212c57b87b515da 0x259c495824d09da 0x276c4ec852f0abe 0x279c4db89e313ae)))) (q (q (q (w 0x6a42e6424d898a 0x13160ba858c869f 0x16c461986751b65 0x13243554d418352) (w 0xe421f4d4b8c62 0xd5405081109aaf 0x35fe5a187db0442 0xb5a6ccc15d07e1)) (q (w 0x36ce1568367017a 0x229a6dec5110dc9 0xa4c69a4dc38b7a 0x23926e4c6ad0d56) (w 0x373605d8dcb9b82 0x17326e7c5111aed 0x37044d64dd18822 0x25b455f89609ba7))) (q (q (w 0x37564338594957f 0x16226ebcdc30441 0x10242744dd98fa6 0x9b413b81f48813) (w 0x376e2d98a5a84ef 0x3776048809503f9 0xca6efc41109dd 0x2c145f74de183be)) (q (w 0x8ce0cc823297df 0x1d543b98d5f0811 0x6f43bf8a730f06 0x30342c38b889abf) (w 0x20cc05d80390822 0x1fd43d38b110fe6 0x291c32c8a448b0f 0x37962db81cc9bc7)))))))) (q (q (q (q (q (q (q (w 0x1d4a560c5b71581 0x2b0458285c90572 0x379e2f380028ea7 0x10263b984090ea1) (w 0x10ea6f4c5b11589 0x19644f04deb8822 0x197c4ee4ded93be 0x16cc4ef4def93c2)) (q (w 0x1dfc2048a729be3 0x37662b18dd88813 0x2d44a9898f0812 0x25f43f482d7033e) (w 0xab41b48caf1b66 0x1fc4427839d073e 0x21b445b8aed117a 0x10262a08c5b1182))) (q (q (w 0x1ee41cb811502e9 0xfbc1f9877f04b2 0x1c242c4816d0932 0x1fc447042598b16) (w 0x316c24cc8bd072f 0x2a0a6f9c5410f73 0x1ba26fac63b0c72 0x16c46134df78be2)) (q (w 0x37ee54f878c9bf3 0x4426fec0b509d9 0xab46d982d7016a 0x380605e82da9bff) (w 0x37fc1a94e038352 0x22f445b87f10382 0x9bc3f64dff855a 0x1dcc137c97d0482)))) (q (q (q (w 0x316c37885490a96 0x1de43bf87b11bfe 0xb6a6ffc2ad06d2 0x6940888e05816a) (w 0x644306822100a6 0x229c0e0835306a2 0xab445e88b70fe2 0xc4c6c28a689c0f)) (q (w 0x1ec40884d859be6 0x25f416b875d0142 0x18341aa4e09855a 0x35fc06080a1114e) (w 0x18363bc8a730f2a 0x882705c0d701f5 0x35842c746098c12 0x158c6ec87d30a8a))) (q (q (w 0x18b42de860e9c1b 0x1d545458d7f08aa 0x158c383878314e6 0xe741cf82ad06d2) (w 0x6960d282da88ab 0x3022dec66914a5 0x1de43068795000e 0x18b60d482da8c1b)) (q (w 0x36a26bfca6f0de1 0xab41374da98a8a 0x347c46980b684df 0x1fa458488ee816f) (w 0x4444940018002 0x2c26008883c8fd3 0x15362a6875d10bd 0xd4c16b87f11011))))) (q (q (q (q (w 0x9bc2a6811d024e 0xda462d86f108f6 0x52c704485f855a 0x127c1ff8a749c13) (w 0x10262048a2e9c1f 0x210402c891f0019 0x14c43dc491f88be 0x1c326f9cdf3144a)) (q (w 0x316c45b8aed170e 0x2ca43864e118a82 0x384e298855f18b6 0x162c3bf811f1a91) (w 0x9326a4cd751bb2 0x14dc3dc4df39be6 0x9346f98a35144e 0x148c0c68e0e8f73))) (q (q (w 0x1c244df80b5114e 0x1ed45768caf05ae 0xe7445e88b70fe2 0x157c7098c5b073e) (w 0x239c49389c10a62 0xda43dc89c312c6 0x16323dcc2ad049a 0x1efc22f817508d2)) (q (w 0x4243af87791082 0x1c2424f860b07fe 0x2bb443685230a4a 0x22dc46088a70f6a) (w 0x263c2af8c5b117a 0xab451e8d3912a6 0x344269cc39d073e 0x2f7c4d34d118a82)))) (q (q (q (w 0x202a70ac9ef1be7 0x13a42c5858908e2 0x127c30583ff0212 0xab445385230a4a) (w 0x202e2af884f073e 0x202c4bb893b04b1 0x21b470a855f0e12 0x22dc46087b515da)) (q (w 0x34e46888c5b117a 0xe7c1cc833f0dda 0xc34185824d073a 0x26a2405c7b90626) (w 0x38564f88a4917be 0x1ee4189830d1016 0x27bc6f98a3c9017 0xc4c4058e151c26))) (q (q (w 0x202e3dc824d061a 0x157c1858bb904b1 0x213c576886d137e 0xe7445e88b71182) (w 0x384c62d8399073e 0x258c49389c10a62 0x1bb43dc880b1386 0x293212cc33f049a)) (q (w 0x9644e78a331b0a 0x4442c4259849a 0x11f427147b992d2 0x127c6a988a69017) (w 0x1494291810d0696 0x354e45e88b70f6a 0x29cc3da88651bb1 0xdb41a18a8b0a4a)))))) (q (q (q (q (q (w 0x231c379824b0c72 0x1c241cf839d1aa6 0x24ac475833f0e1a 0x276c2af854112ce) (w 0x124c2c4434393b2 0x21041ff860708be 0xdb41a28059114e 0x1494291824b08de)) (q (w 0x1f0443688c70de6 0x232c46488cf05a6 0x15044ec855f0686 0x259c47589db067e) (w 0xffe31d86f08687 0x11d4546460786d6 0x1bbc2c48dd906d6 0x1c341ce839f0de6))) (q (q (w 0x36161598d8e918f 0x29ca459c63b1165 0x275a6c7c39f073a 0x93412c89e70686) (w 0x96669a8dac849b 0x16440798c9d10d1 0xd0e04b80930122 0x2f2615683671791)) (q (w 0x148c1fd846b08bd 0x213c45387c109d2 0x201c6a3886910ce 0x302c3328d8f1a8f) (w 0x254c4c7874114c2 0x1c241568a67147a 0x36b6386839d073e 0x36b46f9c52f1479)))) (q (q (q (w 0x353c51e4dad945e 0x272c6d68a2f0e1a 0x15aa6d6c24d170e 0x27c22b5c77910c2) (w 0x34f61cc839b1a7a 0x24da6d6cdad1491 0x35e601680271af2 0x7e270ac1db0601)) (q (w 0x9c0158e178352 0x131669a84c49c33 0x14aa70dc0390875 0x4242924e1d88be) (w 0x1654091858e9c3f 0x14cc70f458f8996 0x14943dd85229c3f 0x38862658d568f77))) (q (q (w 0x14bc6cf87bb0fc5 0xab46d98b87147a 0x23243e088cb0fe2 0x244c4e588cf10da) (w 0x36b4517898f12a6 0x14bc6e287e28f77 0x23243e082ad147a 0x254c48988cf10da)) (q (w 0x1eec1898b87145e 0x1eee5248dad1396 0x272c2048e11145d 0x34e470944099492) (w 0x29242048313147a 0x27ea204c7bb1396 0xd940d247bb8e7a 0x209421141a5855a))))) (q (q (q (q (w 0x12a625484e6904b 0xc4c5e4897d1515 0x34e63da8864970f 0x108a462c51d1189) (w 0x351c5394d9f904e 0xe7c1ce8d4f0cca 0xab438687091816 0x353e2f580029a8f)) (q (w 0x351a6d6c33b1189 0x1d1c531899312ae 0x14bc6a6852f0abe 0x255c1568a3f0abe) (w 0x93439e8a31122e 0x1cf44e64d478812 0x351e204824d1a8e 0x8826a6c3691069))) (q (q (w 0xb6c6e2c355033e 0x14c156811f022e 0x34d604b8d34823f 0x1632708c5951429) (w 0x1152711c0970126 0x1ac222ac0ad033e 0xa5431b87f3171e 0x2e1e6c78d89170e)) (q (w 0xb6a712c3131249 0x1ab2713c0190036 0x2d6a714c2950c6e 0x31ae339842118d6) (w 0x1edc5668e091b89 0x1c2446588c90fe2 0x36243bd86650fc2 0x24ec51686250c6e)))) (q (q (q (w 0x150429888fb12ee 0xda462d86f10a8a 0xab418980b7073a 0x336a24cc3130932) (w 0x371662d86f10a82 0x19945164e0986d2 0x38ae2a285411b12 0x388e4bb85411c45)) (q (w 0x333a715c5471c55 0x47c2c686a50352 0x1efc262859500aa 0x363c3bc87db1042) (w 0xe7c5168c0b0cca 0x1c241568e27073a 0x3834634858a80ab 0x1fc4713839d073e))) (q (q (w 0x15470182ad06d2 0x389c0e08c9f1c56 0xab41b488bd0fe2 0x388c45b8aed0e12) (w 0x15670488c110da 0x1540d28d111a91 0x22f43f8839d073e 0x230443688b715da)) (q (w 0x354a02ac93f1c12 0x1fc4713839d073e 0x2bb438482ad117a 0x353c49b411f916e) (w 0x1eb42ca81a5928e 0x14c408f802d129e 0x1c2432a8e2300aa 0x23045fd8aed10da))))))) (q (q (q (q (q (w 0x126470488bd116e 0x2e1c516405586d2 0x15142a0858111f6 0xc4c05b87070ac6) (w 0x25f422a411f855a 0x7047138acd05ae 0x22fc45b87f1111e 0xda408f8c5b117a)) (q (w 0xab418980b70abe 0x150405d8342816f 0x234c16b411f92ee 0x150405d8c5b0687) (w 0xc4c08f80b71276 0x96205bc369055a 0x1fc471388c110da 0xe743bc87bf117a))) (q (q (w 0xda41cf80bd0ac6 0x13a208fc2ad18b6 0x85c3aa88a707f6 0x2f40888355023e) (w 0x1e0c5a1862d016a 0x158c1ce839f1b1e 0x389c45b81c1109e 0xda462d88bd0fe2)) (q (w 0x24fc2af8a3b055a 0x2dc6888a2512f6 0x1563a380550abe 0x316a05bc3131761) (w 0xb4c6e2411f91a6 0x85e1b4870d1192 0x381a12cce131449 0x1ec3bc87e10f62)))) (q (q (q (w 0x22dc0e0835104e6 0x1c2c49f897b055a 0x150462d88b715da 0x85c2b2856304b2) (w 0x1543a38e1306d2 0x1566a38409049a 0xda410bcb251191 0x26f46a789c484b3)) (q (w 0x1c242ca86550cbe 0xfec2af89c087f7 0x2bb443687471392 0x150462d88b71182) (w 0x9346a38055137e 0x381456040558812 0x115645383fb8352 0x270c7128d3d1351))) (q (q (w 0x15439e8a471496 0x1c3224cc24d0812 0x13161b48217842e 0x29ca316c1910c11) (w 0x7041a9814d08aa 0x353445e88b70fe2 0x1c345a3870b0cce 0x291c24c8a2704b2)) (q (w 0x25fc4818943055a 0x1cf452583691386 0x1d1c02a824d0812 0x29a402ac24d0812) (w 0x11563b887768813 0x934535873d0811 0x21b42c6440980aa 0x24943a38a648933))))) (q (q (q (q (w 0x1632469c9cf14d2 0x2d940fb4b259886 0x1ddc71482950caa 0x1dbc3aa85eb007a) (w 0xfec05e80b51446 0x16dc51984110826 0x171c16d8a570b6a 0x1fc45c78c33069e)) (q (w 0x22f445f8c9f0fa2 0x29940d4862f0de2 0x29a446983130e8e 0x265c4e7840906d2) (w 0xab402a891b12b6 0x234e4f18409849a 0x69c0fa8de50b8d 0x174a5a1c2950c66))) (q (q (w 0x1c2a2ddc5bb037e 0x1cf44694b659856 0x2e1e204824d13ca 0x27742f58de10bb9) (w 0x2ec647686550cbe 0x2d842a3862f1b91 0x23341698b8f1c52 0x27445d887091192)) (q (w 0x24ac475839f0736 0x15045b04bb192ce 0x2fac5614c2b93ae 0x30aa5f5c2f30c5e) (w 0x2ec438688c905a6 0x18dc3784bb193aa 0x1dca667c36b1857 0x34f64348c911b52)))) (q (q (q (w 0x2d842a285471b11 0x259c33288eb199e 0xa5435a4d479256 0x163c6d48d890c6e) (w 0x22fc4608b8f10da 0x259c49588eb1a8e 0x27845d886650996 0x26dc4ed8b8711a6)) (q (w 0x1c222c7c40913ce 0x2ec4265858f0f46 0x276c5c388d313c2 0x163e20489e7136e) (w 0x2ec426589290b11 0x1c34467886d13b6 0x279c4db858f13c2 0x163e5c3840911a6))) (q (w 0x151c3d1c36d0de5 0x199c1498b649253 0x163c2af89d896cb 0x163e20489e713b6) (w 0x163a5c3c5e50dcd 0x93612688d30e8e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6714894096797056516101),(1,130857454854345),(2,1139522868595523716),(6,15089733908562725355524),(8,927837191689978000),(9,16107454576),(23,1327241),(24,10872873092),(25,11208507524),(26,13355991172),(29,145138219417609),(30,145140366901257),(31,145140367032329),(33,92369178460297),(34,109961364504713),(35,109962438246537),(39,1153061707843354831),(40,20737441842),(42,76775054497614274899697717),(44,15089778950057228369924),(61,14942214005766452543494),(65,10872938628),(66,11745378436),(67,13892862084),(71,113261375897733),(84,15532383704339938705427),(91,93090424327064095132295193),(95,10182836931263069331474),(96,10182981046451145187346),(98,10470228117),(99,12080873621),(104,140754603008207),(109,100066162573463),(114,2941257),(118,12550742100),(143,1391681010508718133),(149,129660688624812113319378964),(164,13171227492750291402760),(170,129660762420795607546544150),(171,855787295844081823),(186,1297054836638056472),(187,1297089471455674396),(193,1008894837821505688),(201,128451984121095870547787811),(210,1121527155944652807),(214,10773132750418941878306),(218,94569275629730),(219,98967590576290),(220,98967590600869),(224,3383611),(229,10846928735012546469922),(230,10847144912193109418018),(241,819750800968704162),(242,1035923583082487970),(243,1035927981531652258),(248,128657424261157),(249,102816686727318),(257,16712007905),(267,4686036006804363132988),(274,8781713157803979694253),(276,1058450378654703789),(281,837765199746654375),(285,1342104578082299938),(294,1144037462735388731),(295,8855509141296394911912),(300,1724947384343420981),(311,269889669128291958693260795945),(315,10920972421984172711972),(331,1369121227842879528),(332,1369155862660497452),(333,1369155862660481064),(340,1080961229026328744),(360,65289410679062857581273238),(361,3416445),(377,1612358493171146790),(378,140204713124081),(379,140754200305848),(396,9187564043772244574344),(417,14056689230934203318292),(419,3514697),(422,140754200232119),(423,1603340845535633449),(442,14315231881091403317276),(459,15532721492456215322665),(466,193137688850243785514731831302),(468,279808000370303285935342747654),(495,141299929243814),(509,65304572520229736636910210005596160004),(511,208915598377005),(512,15827747808692906000451),(516,9371954894728304484405),(522,11953868503918762827842),(523,1638597),(524,1671365),(525,13691846853),(529,1468216364308684866),(530,1468229558850871362),(535,126457663258823),(545,3481897),(547,8560329705424172949700),(554,9777116656828877504516),(575,1663173),(588,15827743316089871400992),(596,1080987069898653895),(610,38388006967741342785429557),(614,12396644407632502292552),(615,12396716465226540220488),(616,12396716473473078771788),(625,1008921229322191048),(626,1080978823360118984),(627,1080987069898670284),(629,3547445),(678,1947341606001797778061369811271684),(693,237713202851774099552966148102),(707,93393098616426507457077273),(713,14967087249),(714,12987016787982040137801),(718,1810577),(721,633898146602654643770208157857),(733,1612349146650714147),(734,1117019159948812395),(771,208915598368813),(772,90068995397379597028122658),(774,173205123418111601092545529812324290759693258857489891861448491014),(790,10994750414719189090347),(800,8892398125842777112708),(801,9335119983611806351492),(805,138554573168874),(806,71939757092571823861792900),(827,2271904730338006148787891343589382),(859,486445390779555913),(878,28991832114),(885,1153058409375531161),(897,1139543212715376828),(912,140203907596463),(934,14351864145614343290884),(935,486442641530585108),(936,14499438098204019703812),(937,8377608294776552351912983097556996),(938,14647012050793696116740),(939,196819494158374),(940,140754200436905),(941,14942159955973048942596),(942,14794631044877875544068),(943,15089787958356128956422),(944,4612194985665668808784),(945,13208364209366475661353),(946,93090424309049696622772249),(947,94905288805022433649508378),(948,3547433),(949,4686036006804967358534),(952,3252489),(953,14315015698961427202052),(954,11252856182725641633796),(955,14610163604140780027908),(956,14794640053176776130566),(957,14942204997467551956996),(958,15643064168782196015123),(959,14351918195407746891782),(960,1153058408301519029),(961,14610172612439680614406),(962,15237235799160585879571),(963,15975105562108967944211),(964,102816686710948),(965,126940605530679197676290068),(966,28454961202),(967,28723396658),(968,3514715),(969,3219733),(971,7010609525906390458528),(972,196819964190790),(973,2531609),(974,9445818436615727816864),(975,3416373),(977,1711436584052023325),(978,1153058409979633880),(979,3514649),(980,3547417),(981,3186971),(982,1612358493171146822),(985,3547451),(986,3383643),(987,3416379),(988,927840490963058740),(989,1157562005646704694),(992,3416411),(993,3219749),(994,3252517),(996,3252519),(997,104465887043734),(1000,3449129),(1001,210015244394575),(1003,140754468700341),(1004,3186987),(1005,3219755),(1007,12064521930267762491398),(1009,27985199154),(1012,1117005968963780752),(1015,3121493),(1016,3449141),(1019,1153058409979224233),(1020,1153061708514156719),(1022,3137847),(1024,3547447),(1026,1607829052335882248),(1027,3219787),(1029,1008921229322182856),(1030,194072326029406),(1031,3219773),(1034,123156108107928),(1035,3350847),(1036,1327249),(1037,3318091),(1038,1327194),(1040,3219781),(1041,111225344864161879969816645),(1042,1751943140833026114),(1044,927846537807249552),(1046,1067476271016558792),(1048,3449161),(1049,3481929),(1050,208915598811196),(1051,3187019),(1052,12483575866),(1054,11275616296),(1055,15436365926),(1062,194069977014345),(1063,3449173),(1065,22884925490),(1067,10872881176),(1068,12080922676),(1070,13423099976),(1071,4237311744856840440399504411406688898152267780),(1073,15704801386),(1078,3514721),(1079,17046978686),(1081,12282224793),(1082,9445579743636118282393),(1083,77380144857966263704068272),(1086,3023207),(1088,9445818463007429746864),(1089,140754200436937),(1092,3383659),(1093,3416427),(1095,3481963),(1097,2031778),(1098,196269000269892),(1102,9445818460807802511536),(1103,15033712736),(1105,32644797429120939409686569),(1106,16912760956),(1107,28253634610),(1108,12215140406),(1109,1327188),(1110,12080996517),(1111,139100771770522),(1112,279807093454717276362448961568),(1113,1603350193733214249),(1114,1008908579501744186),(1116,1076469725167599760),(1117,130857655943341),(1122,1121523314298650777),(1123,34897589212001704645165698500718249831840373325828),(1130,140754200354985),(1132,828761848514101396),(1133,140200014946454),(1134,136904768684201),(1136,11363757331797856657449),(1137,1148554810352296158),(1164,130857387180164),(1167,17613853160288775911932482322849480708),(1168,169882935984188),(1170,4612194957624632320041),(1172,1711436584387567645),(1174,762626076965977563893521104937),(1176,74960263815642729077940280),(1178,13423149193),(1180,8634112177563251892320),(1182,12349513861),(1184,1720444882952609847),(1186,131957099831405),(1188,195720318378052),(1190,13135135749246232125508),(1192,13135225823437870047300),(1194,109411956125732189210689610),(1196,115461271264294843655635003),(1198,1144042956669296749),(1214,11363460092572981370921),(1334,1044962120431902883),(1335,3121509),(1336,187475122028636),(1337,14462598659850004201478),(1338,1582191371073917402547305542893572),(1339,2089281327771555914135819929124868),(1340,123158724870213),(1341,1720444884026351671),(1342,104466155479194),(1343,3383607),(1344,12629004730223369785420599748915675140),(1345,1541626551262151142884897198227460),(1346,14124589081768713752801872549542674436),(1347,963143042672901591944499609604),(1348,13208377722364716924966),(1349,14499483139698522718212),(1350,1582216129875072045039775274549252),(1351,71939757088058877915824260),(1352,76473302905766062459060356),(1353,441399497290301460),(1354,1603343596932317252),(1355,93695551328666912121307177),(1356,3481957),(1357,59380205125682),(1358,186926976696405),(1359,3481959),(1360,2941239),(1361,8264952076524132671509),(1362,1148557009375445199),(1363,1711436585461702716),(1364,140754468577483),(1365,29620748841097194157408264),(1366,1053965466496483421),(1367,136904768422041),(1368,1810629),(1369,1630371791967707210),(1370,1085496718316355754),(1371,1148557009375551633),(1372,1121523314097201315),(1373,1630365194897940522),(1374,1071985917487964323),(1375,136898928885784),(1376,1769969080590188548),(1377,195720318345252),(1378,1603335349118509092),(1379,3383655),(1380,2941237),(1381,255045269358160792482652389396),(1382,11363757331797856657444),(1383,495455339551440964),(1384,140754200363191),(1385,1071984270166974681),(1386,139104932921527),(1387,139104932503697),(1388,140754468831413),(1389,195719982514212),(1390,13208364209366475857993),(1391,1121528813870391512),(1392,1121496924677259414),(1393,127558852616358),(1394,136905372795064),(1395,136905372795061),(1396,1711436584387829820),(1397,572015983461122098),(1398,3383679),(1399,2924853),(1400,1121523865061073065),(1401,2793781),(1402,140204444549304),(1403,3416405),(1404,2793801),(1405,140754200363209),(1406,27808430049859721188638745),(1407,2924885),(1408,196268530368532),(1409,441399497290186772),(1410,27716763698),(1411,23958667314),(1412,7600842277073078845480),(1413,139104932790456),(1414,9335137999109827461252),(1415,140204444541097),(1416,3514709),(1417,235850948968468),(1418,4058747620857481674793),(1419,1607845547023810598),(1420,140200283381914),(1421,140754200363189),(1422,77380587593332631719747760),(1423,11474127037969012654088),(1424,140754200232117),(1425,22817710085),(1426,14056855885013754445856),(1427,23891599365),(1428,3137917),(1429,11400340061674174447624),(1430,3615944684552136720404),(1431,828761848245584004),(1432,2924855),(1433,1724940787072729136),(1434,1139515171880214682),(1435,9445818437715440771232),(1436,9445872480910902206624),(1437,1612358492768493606),(1438,1157529570389729434),(1439,210564866211932),(1440,1603350194404778020),(1441,59156650133614336256260639789509091369),(1442,441403346721996836),(1443,210015244378174),(1444,1121515067961417897),(1445,37782326334113491792052260),(1446,1040453574210429078),(1447,1153058409979510985),(1448,38387453335714659312222246),(1449,3137893),(1450,9445872508948784095364),(1451,3416421),(1452,1153058409375244441),(1453,1720444883556876367),(1454,1121523865061089461),(1455,196271215042620),(1456,208915598811228),(1457,1153058408301502617),(1458,4685981945464745222185),(1459,25692182676235614008147988),(1460,128651249950725),(1461,1040432681274597526),(1462,98959737905157),(1463,132506722296015),(1464,999917878425231510),(1465,1013428677307342998),(1466,828762948092846230),(1467,846777897163481251),(1468,70124486727690471777525896),(1469,9445818463007429755055),(1470,9445746396616225063119),(1471,139100570427540),(1472,77379554490082916455153817),(1473,140754602934455),(1474,1153024870512320663),(1475,1121528813870317752),(1476,84627500836372126210662420),(1477,140754468700317),(1478,9445868005352244314257),(1479,3481969),(1480,77380144830941916288123055),(1481,136901748498596),(1482,136903761068104),(1483,71637488901824698408632452),(1484,136904768561336),(1485,1139534415682797725),(1486,104465886945446),(1487,1085495069048692899),(1488,70126220762173494508462216),(1489,762648441946224104631597039636),(1490,136355617038435),(1491,11363577184513824202777),(1492,57491281268285738268900803298793144324),(1493,486442642000486473),(1494,563009333626634308),(1495,4612172461069388390473),(1497,209463139803156),(1498,208915598762076),(1499,1603340847549161545),(1500,1531274456545533977),(1501,13134982580128516423765),(1502,13134590746069543067721),(1503,1612380483202375778),(1504,140754602672287),(1505,140754603065527),(1506,9731383365),(1507,13422960709),(1508,11363460092572981239833),(1509,136903761469509),(1510,195720653922372),(1511,140754602614943),(1512,1535796199658586172),(1513,208915598762044),(1514,195720251088973),(1515,139100368961684),(1516,1711436585126076501),(1517,1603340847549096009),(1518,9445579743086698168480),(1519,140754199961753),(1520,9445872513343944646719),(1521,13577312604388260913200),(1522,13577312605488510935113),(1523,1121499673590669476),(1524,231454446207012),(1525,7464813206811027029998218232258601),(1526,13208440772759500111942),(1527,59380204978212),(1528,210563725279268),(1529,486442641530626068),(1530,1148557009375559900),(1531,111225787599529900138831945),(1532,195720318378020),(1533,3449191),(1534,1044962120432017571),(1535,1071983718196240547),(1536,1153058409375244457),(1537,9335137999664952508592),(1538,14563811352),(1539,77380587593284797527351399),(1540,210019539738718),(1541,1720444884228071518),(1542,186923151433801),(1543,139104932954299),(1544,77078356174461071859212433),(1545,11363446580124630458388),(1546,4058747620857481699369),(1547,1603338096756564009),(1548,208919893876828),(1549,227055728255029),(1550,1612349146650828835),(1551,136904701452433),(1552,7969822202790015082632),(1553,3137895),(1554,235851418869828),(1555,242661940067096226279310377001),(1556,1720444884228038750),(1557,1711436585461317677),(1558,77380440019383342121746608),(1559,441403346721996850),(1560,140754199945369),(1561,1603340847884443689),(1562,140754602672239),(1563,1531277205727518793),(1564,1558330689530331227),(1565,1612350796187099206),(1566,1121524415823224872),(1567,596759038692632340331748262020),(1568,136904768684215),(1569,3121505),(1570,4612122919274463854624),(1571,105015642562618),(1572,209465488818270),(1573,4686036005156035477596),(1574,210564866080828),(1575,1153058407294771353),(1576,3137905),(1577,1153060609002922172),(1578,37782326334113491792052265),(1579,3121511),(1580,633902378027508740759324074090),(1581,1711436584052023349),(1582,9445854466512392683680),(1583,140204444147857),(1584,17249067153),(1585,1711436585461702748),(1586,140204712902839),(1587,9445818463005818880111),(1588,193132549993065123368197554182),(1589,4685936919366223913033),(1590,2793783),(1591,195720653922340),(1592,13135230329793323671697),(1593,101167352037439),(1594,129758144315503),(1595,89463204128341442194341913),(1596,486442641530626098),(1597,1071984270166532259),(1598,17248821393),(1599,8892375605644878651501),(1600,572019281996005426),(1601,441403346722037810),(1602,210019539738734),(1603,12101573072443377524806),(1604,1531274456545697812),(1605,13134644792563941941321),(1606,1153061708111864030),(1607,1657393389933281360),(1608,1891580569482674205),(1609,136905372663989),(1610,140204444598494),(1611,136905372786904),(1612,140204444418232),(1613,140204444467390),(1614,3449113),(1615,3449189),(1616,563009333223923780),(1617,563012082002993225),(1618,1148557009912447198),(1619,180875837481028),(1620,414377900331573318),(1621,13245041498890372005926),(1622,1148520721598955670),(1623,11363464597822077575204),(1624,441403346722037796),(1625,13171245515396144840740),(1626,15705358435),(1627,140754468700347),(1628,102266795630643),(1629,3615976216346933764137),(1630,140754603065519),(1631,140754603090095),(1632,9335065932720770252932),(1633,38387564232380472663433271),(1634,131957302050973),(1635,1040435979809480854),(1636,11585127268431583174682),(1637,1896075923175522342),(1638,1040435979876753577),(1639,1711436585461309485),(1640,13134568223120315195431),(1641,202868284817468),(1642,4612194985665668546608),(1643,196819964190758),(1644,8892402627797768020144),(1645,131949784834132),(1646,9445854480807251869865),(1647,136902688047273),(1648,9445588752485177532576),(1649,13577366650332568428592),(1650,1121515067961442473),(1651,1058450378654703779),(1652,14093884488297558581339),(1653,1153058409375408312),(1654,1153058407294894249),(1655,130857387548838),(1656,1148547113099706558),(1657,210564866211900),(1658,8560118009301033082917),(1659,1711436585126076507),(1660,855787295844130979),(1661,486447589332951090),(1662,14094456522971375124574),(1663,128650444644436),(1664,140754468831419),(1665,1071983718196175011),(1666,1058450378654703791),(1667,188181697009966716149051817988),(1668,14020088508102268952667),(1669,9445746380121671336093),(1670,131403384914083),(1671,1720444883153960991),(1672,8389402717),(1673,1720444883153903647),(1674,4612194985665668710460),(1675,140754199969945),(1676,140754199847065),(1677,11437481256048577101871),(1678,1711436584051974173),(1679,1711436584387518493),(1680,140754602959038),(1681,8781690632659420176586),(1682,77380587566286841209553028),(1683,77380144799411771899748512),(1684,1004407183126257823),(1685,9445588753034933149851),(1686,65289410679062857581273236),(1687,1008928922883293336),(1688,1144037459111157853),(1689,1053942376752324662),(1690,2292152470062705267505270049783812),(1691,8560293671679284551816),(1692,2892123),(1693,11437260581316170539046),(1694,8519572712786697987837128723267588),(1695,14499618266382263214146),(1696,32519827679035182930103067644340899849279394332676),(1697,1582171564033141253508066162376710),(1698,2842965),(1701,1657386792662081613),(1702,1711436585461309493),(1703,136905171460297),(1704,93090424309049696622813209),(1705,4248443061311291762620759438085071892864090116),(1706,27985240114),(1707,12101424440460393652249),(1708,15435849812),(1709,495452587550982185),(1710,186923151433805),(1711,2084266527360022501582810748097318738259442585974062759940),(1712,188180185373013794954013704196),(1713,140754468700269),(1714,25703497778),(1715,4685914399166714798130),(1716,10921224623563372568584),(1717,9445872505652396556420),(1718,4605253625684767295239665572372161529819217924),(1719,140754200232089),(1720,229254751543349),(1721,113261375897690),(1722,193520556818449),(1723,1153058409308422345),(1724,1477290636524396551),(1725,1153025970560958497),(1726,123875410563966681466545386598760192196612),(1727,196271215050812),(1728,1153058408301519001),(1729,1153058409979633848),(1730,11437553315291949621270),(1731,573054116628410585023623133450369450967044),(1732,21103076649220553042591711637287256068),(1733,1008921229187940551),(1734,228706942304350),(1735,118479416146543790858043398),(1736,767561211552003557265953407017),(1737,38387195225414464721821737),(1738,12544222869319833788441),(1739,123160135041213),(1740,9445737372922416595103),(1741,38387564200849228897681481),(1742,4683302148164768178864988335905138314336845828),(1743,1765453939715137602),(1744,1121506270793760822),(1745,13208440772759499759657),(1746,14093884491596361588791),(1747,104465954168985),(1748,12987070831177568460873),(1749,17115392637100354808231985657279463428),(1750,136904701452441),(1751,4665206772184756009858194104090628),(1752,111225861386506745001287753),(1753,11363577187812761837597),(1754,117570913870296010161520646),(1755,6198790602642570936341),(1756,1085496718383702214),(1757,7969822202790015082644),(1758,140754200109240),(1759,871582328814331690534245572632),(1760,17181909145),(1761,231454378844210),(1763,12986944728738130665545),(1764,4103490942438558604681512558470662736918396932),(1765,140754199552024),(1766,9445854435169733615637),(1767,140754200355017),(1768,1603340846676647972),(1769,1153058409508847640),(1770,15348200029416862744649),(1771,1042435580523940392488747229218),(1772,14094897809208430526543),(1773,16644915299),(1774,1333096278779002897),(1775,186922681573396),(1777,8855491120847215517792),(1779,132507124949193),(1780,1603338097897578532),(1781,1477227411921223688),(1782,8855491096657959706676),(1783,8855473082259450224692),(1784,128654940856372),(1785,136345952165973),(1786,2535571091333553544242414296809476),(1787,9445854494552153989304),(1788,255041340459950029028301619241),(1789,24092885042),(1790,1531274456545533971),(1791,93544326683775622432695309501912569732160413071622148),(1792,93090424327064095132254237),(1797,7969822202789545279624),(1799,18445046585771379046158618107393916932),(1800,106392851332676941710590042),(1801,38388006895682099480059957),(1802,855785096552505507),(1803,10920724722354997215240),(1804,1333096279584350215),(1805,12101392913613734617113),(1806,7018530795329408935211165037379610),(1807,12765583799854018551837),(1808,99136086609449551277662233),(1811,1387141674136125445),(1812,13577366650333440614441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475458,get4 s2475458 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475458 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ba2c7c74314cd 0x163c12648d38176 0x2ec62ff85da8b1f 0x604190850f1841) (w 0x4141b383549843 0x16dc5608d890442 0x1a9c1a785c70826 0x10ac2f181bb03ea)) (q (w 0x2a6422181c11686 0x6a416c87f30fda 0x28bc3ed87c90176 0x19945298d8f0f06) (w 0xab432a86590cbe 0x263c4a989130626 0x2d0e1cd839d073e 0x232c3f88d51145d))) (q (q (w 0xab45a187091a8f 0x351c3864b438626 0x2d0e15683131686 0x351e2098631069d) (w 0x36cc16c8a870ee5 0x3802543c2ad12fa 0x16ba6a4c2ad06ce 0x18cc66086b5097a)) (q (w 0x2d926a8c239052a 0x7341cc8079099a 0xa441b181f707de 0xf405a8ba305b6) (w 0x1dbc3e388450e9a 0x35246a88a8b0ee6 0x351c543830b061a 0x6a42da85b10b6e)))) (q (q (q (w 0x245448982ad0afe 0x6044c789531322 0x16442440799362 0x2a3c13d824e8f8f) (w 0xc841f783f30722 0x33f41cc865514b6 0x245438687091816 0x1e4453424f9322)) (q (w 0x1f443f88b8f145e 0x93c46588cd193e 0x2d0c4d881810a32 0x10c4156824d067e) (w 0x1e62c78a6114ce 0xa62127c5b90fc5 0x2d0e0fe81f904d2 0x16b25d1c6590e15))) (q (q (w 0x33026a8c09b013e 0x37166b58d25071e 0x296c2d9862317dd 0x142c5cd81a91b8a) (w 0x298448a899114ce 0xab412680790ab6 0x16dc54340798b1e 0x164c2d74a878b6a)) (q (w 0x164e6a8809b013e 0xb6421d83470fe9 0xc4c01c80bb083a 0x308452989b11762) (w 0x1c2467e86550cbe 0x24d4156824d067e 0x30844fc4bb1943e 0x33f6189830d1362))))) (q (q (q (q (w 0x1fc46a38a871589 0x10445d888cb193e 0x263c4a98913145e 0x24d467e8a1f0352) (w 0x6a46ee4bb1849a 0x37862088bcc9aa3 0xe746f2c6670e15 0x25c04a86b29c03)) (q (w 0x351c5608b069c07 0x36cc16c8a8b016a 0x38160d482ad12fa 0x110c1a786a703e9) (w 0x29cc70287f31532 0x199c52985dd0376 0x244c32a84a50cbe 0x381e0d4898f12a6))) (q (q (w 0x60428784bd0b59 0x29cc6c789b116ca 0xab416c8e050176 0x6a44c789531226) (w 0x424304835496cb 0x29cc6c487db06ce 0x380438585b70c66 0x2bb45828d47069e)) (q (w 0x1fcc3f68a990382 0x15a4703856716ca 0x254c489855b147a 0x287c20882ad131e) (w 0x2ec467e8a2f0bfe 0x163c5308935049a 0x16cc453407980f2 0x2f345a98c0a8b1f)))) (q (q (q (w 0x35ac2a88dc48bff 0x1e603c89ca8c13 0x29446c9834d13ed 0x2d4e3a485171aee) (w 0x16cc6c3840f0b91 0x25644658c9f0352 0x1b9418980390646 0x29646e0850d135e)) (q (w 0x24445a98a1d0c12 0x298c487898b131a 0x197c5274b538e92 0x23c25b2c7091816) (w 0x27d25d8c9091b26 0x171c3118a4f1b26 0x2d9465a88cb193e 0xd340d48bb10c12))) (q (q (w 0x1d2428b8d770b26 0x2ec6286834c96cb 0x25045f0860911e2 0x2a1a5e6c7490e1a) (w 0x23c46a38ac5061a 0x327c3a4834d11fa 0x237c46b80150fe2 0xc4c3b24a878352)) (q (w 0x2a1c28d88e511fa 0x1fc415688f90352 0x258405b8978950f 0x164c37e851b06c6) (w 0x1fc454386090b3a 0x1d241568bcd1196 0x2ec44ac4a8796ca 0x6a463749598e92)))))) (q (q (q (q (q (w 0xb6405d8a2a96cb 0x27d46e981a9061a 0x2d945d8c749069a 0x28aa5e6ca87055a) (w 0x146c5b289ad174e 0x232c64f87f1179a 0x25661568a8712b2 0x26cc543c0bb1461)) (q (w 0x1fc416c86e50676 0x27ec18689411196 0x6a43a482ad069a 0x9345a989590a1a) (w 0x12ac272495980f2 0x28b25a9c5a90b5e 0x14415682d90176 0xab4372833b135e))) (q (q (w 0xc340d485b30e92 0x182452c834d13ee 0x14343a48911131a 0x28e44808608974f) (w 0x16cc5838b649203 0x23c430489f5179b 0x373447e4c6f8b26 0x6a45d882d90c12)) (q (w 0x1d4a5d8c7490b26 0x1d2447e8dcb0196 0x32c3a98a2a9b0f 0x29cc6c386091ba6) (w 0x29fc6ee8e1905f6 0x1fcc3f68a990886 0x6a448085691762 0x380453d8b470cb2)))) (q (q (q (w 0x31bc1cd80010b26 0x61568749069a 0x327c3f88b651761 0xc3415680011196) (w 0x1d24156834d18de 0x240605d8dde8003 0x21c41a088891575 0x2ec664f8b648683)) (q (w 0x65d3850d0001 0x32c53987531461 0xbec7008b4702a2 0x1fb454c8a7f15da) (w 0xe6c54382d90fe6 0x1b944fd89b30616 0x1d24156834d1b82 0x6a448b899312ae))) (q (q (w 0x25640008a630a1a 0x271a000c079049a 0x23a44b286090b1e 0xe6c38588cb0e76) (w 0xd344e389b90cb2 0x23a44b282ad0c12 0x27344e4850d0e76 0x612680790002)) (q (w 0x30203cc3211b75 0x24c22c7c10d0212 0x1ecc4614753867e 0x22dc3da85229263) (w 0x13ac461883492b3 0x27e46d389b0906b 0xe6c3a9830b0626 0xda453082170732))))) (q (q (q (q (w 0x143c4d84a878002 0x2982637c313174f 0x5346ff47538ea6 0x2bb41a98e01168e) (w 0x361e1b482ad0382 0x1ecc53988d11c01 0x14ec29e83531516 0xab462d8ccf0a42)) (q (w 0x14ee2b4856706d2 0x142444984270021 0x35c02383b50766 0x26c44fc8cfd1b4e) (w 0x1d4c1858313061a 0x2e22023c9910ab6 0x26c405d80b70f36 0x142c2878177143e))) (q (q (w 0x28bc2a5875d0f7e 0x316c3788ccf0c6a 0x244c1b482ad0afe 0x2e9a0bbc39f131e) (w 0x1fc45178753816e 0xab40bb879b917a 0x1fb43a9417786d2 0xab42bf885f1b0e)) (q (w 0x263c4a9891306d2 0x361c517475382ee 0x254c4898753116e 0x14ea3a9c177131e) (w 0x244c1b482ad0f36 0x5de0bb898f12a6 0x11c0bb8c6f0ea5 0x41268a8714c2)))) (q (q (q (w 0x5de3a4834c808f 0x1e6e1cd875393ee 0x26bc3dfc7491b81 0x1c3446583970626) (w 0x10dc0fb43978f36 0x15c14a84150d6a 0x1f2405881cd0c1a 0x29cc3c188211582)) (q (w 0xab416d8e270fa2 0x16d42db834f0fe2 0x73664f81a90b8e 0x354c2c784771c39) (w 0x29cc0e68793100e 0x1ed40e088bf171e 0xab416d8e27116e 0x171c2da834f0fe2))) (q (q (w 0x73645e8c9f0352 0x73404b80950d69 0xe7c1b4862f1276 0x2494189839d0736) (w 0x197c60588bf171e 0x22dc57687090cca 0x18bc1fd85c6839b 0xe741cf8a730352)) (q (w 0x22f43f88e27193e 0x1c2433282ad06d2 0x35340e688b715da 0x7343df8922839b) (w 0x7361cb89250626 0x25421bc62f0d69 0x22fc5c781cd012e 0xe5c10b83971a9a))))))) (q (q (q (q (q (q (w 0x1e6a0e6c50d06d2 0x9cc53942178a1a 0xd4c3858b47029a 0x1fb40e08aed06a2) (w 0x152c1378a8b11c2 0xab462d86f10a92 0x1f846eb426f86d2 0x9cc3c1807b0eaa)) (q (w 0x2d1c0cf80b5029a 0x25f41a883530e16 0x7045768acd05ae 0x9bc45e88b70fe2) (w 0x1d4a0cfc369055a 0x253c516819f061a 0x67a137c98b121e 0x146c4d78a2d0626))) (q (q (w 0x243c4c5821704de 0x16920cfc1cd129e 0x2c456042178e92 0x1f4c2388d8f1516) (w 0xd3c71382db0d56 0x1fc45c78aed0b8e 0x22fc45b8295193e 0x18bc3788cd5117a)) (q (w 0x1c1c1b482ad0352 0x67c0e689771276 0x104442284cc8163 0x1aac1a78a8b0fa6) (w 0x35247018d471c52 0x2bb471381a90c5e 0x22dc64f87f1171e 0x2c46a688bd117e)))) (q (q (q (w 0x67c1b482ad0afe 0x1532058c1cd0e0e 0x14ec1a98635023a 0x1edc62d86f1199e) (w 0x9be1b482ad05a6 0x16d40a680a114e9 0xb6c1a883530322 0x327c3f881c10b8e)) (q (w 0x18bc37888bd116e 0x23247008b470352 0xda4156857f04de 0x64647d89771276) (w 0x19540d283fb14e5 0x1c2c5a38411029a 0x17342e383531c02 0x1fc40e08aed1586))) (q (q (w 0x1bc445e88b7193e 0xda415681a90c5e 0x20d471341918322 0x18bc66986b4834b) (w 0x6940c88097012a 0x67c0588369055a 0x41268047039a 0x2c62868176808f)) (q (w 0x6461cd89b91396 0x67e0c4823d0441 0x2b3418587490dc9 0x53403d87e1033e) (w 0x1fc40e0835106a6 0x19646a688bd116e 0x2324700870b168e 0x15fc4e584c504de))))) (q (q (q (q (w 0x239c4b18369055a 0x2b0445341a5924e 0x1f840cf82db016a 0xd4c0a6807b14e6) (w 0x22dc3f881c106a2 0x2d1c32c8d4d117a 0x9643868e010e16 0x258c1b482ad034a)) (q (w 0x272a0d2c92711ce 0x27240c881a50a1a 0x61268001008e 0x25ca0c8c4df0b5d) (w 0x69604b8091087e 0x17720e6c4d916f9 0x159c5ad42598cf2 0x9ce0c080fe84df))) (q (q (w 0x2a221cbc0110061 0xac416b43fb8b72 0xc9c10744c5815a 0x54c539453b83b2) (w 0x36a306c4a10b1f 0x1cdc690475382be 0x1e6e3988dc08f27 0x13b2410c32d0f11)) (q (w 0x14dc41ac2d715e6 0x21f4356485f86d2 0x18bc13a826b05e6 0x914545487d8cbe) (w 0x1bc443e860d0252 0x2bb445f870b0dde 0x10cc2e288711532 0x18bc35586ad098e)))) (q (q (q (w 0x2346016865f0b62 0x226c64f8c8b12ed 0x2a2c3064a879c06 0x103c094887d0c1b) (w 0x1bbc378870b0492 0x2bb456185c5164e 0x226444b8c9f05a6 0x197c2d8862f1136)) (q (w 0x143410b4a89805a 0x22fc37789130a5a 0x132c59389031532 0x2a2435588d1097a) (w 0x2a1c2ad865f0c5e 0x208c2e242178cbe 0x232c4668c9f171e 0x16c431782170e12))) (q (q (w 0x4a468342178cbe 0x1ab4124847704d2 0x2fac37786f11c06 0x2b0c2e28b2705e6) (w 0x327c5fd82d3171e 0x18bc46588c9119a 0x108a411c65f0b62 0x1332468c4a107ee)) (q (w 0x22fc37784730b02 0x20ac46885c51532 0x1aac3bf875f1086 0x54c2d8862f1c06) (w 0x85c016870b10fa 0x197c41187090942 0x11ce016860c842f 0x259c306c31d0601)))))) (q (q (q (q (q (w 0x263c17882c512d6 0x11cc0dd8399114e 0x1bc423b81290492 0x171459382f30dde) (w 0x327c5fd82d31586 0x18bc10b889b1132 0x1c2c43e87090b62 0x24ea10bc65f1046)) (q (w 0x21243bf84cd0822 0x1643b987d30b02 0x380c35581290492 0xb4c44d8ac30de2) (w 0x2fec00e847716ae 0x1744567876b10fe 0x1c240a9887d042e 0x16c432f88230e16))) (q (q (w 0xabc3f141538c5e 0xdbc1ff42178b6e 0x1c2c0dd8c728493 0x68c54042f185e6) (w 0x2604008889e87ff 0x1dae36d82d488e7 0x327c3f888238b8e 0x23465ab889890fb)) (q (w 0xea2540c1c5162d 0x174c17e82f9029e 0x7144388ac714fe 0xea615585b11866) (w 0x2a1e1ad825306c1 0x113a544c7e30ff5 0xe540364acf89c2 0x17c42284af38726)))) (q (q (q (w 0x396072843c962f 0x3da593c1ab17f1 0x8400f817901a6 0x2e9e58288b696fb) (w 0x2a0a5f5c62f0025 0x23e25fcc4130816 0x17c441f883d1bf2 0x31be00785e50be6)) (q (w 0x1142639c68b0e35 0x7c032844d0952 0x1cf43714025804a 0x333e0a9883e8953) (w 0x2422669c51b04e5 0x22f43784cfd8bd6 0x248649082d69aa7 0x361e28a833b0dcd))) (q (q (w 0x364e2da85b71505 0x382a667cccf0025 0x23a6ddc021003e 0x37162bd85790772) (w 0x1b92659ccb3069d 0x305c41e4dcd867a 0x3c2f285f3107e 0x6a42088b669baf)) (q (w 0x6a42c382d896cf 0x16d42db874c8b0f 0x351c6c98ac49bff 0x6a446f88d7002a) (w 0xa4425e8c669a8f 0x7ec21f85d30c42 0x110c4198a9f0b8a 0x34ec3fd87ff16ae))))) (q (q (q (q (w 0x2c82221c5b1038a 0x319e28687ff8e92 0x2a92702c2a70425 0x58c1ae4e078aea) (w 0x8c7024e0982d2 0x16fc2744e05803e 0x379a705caf70fc6 0x382c3774e0d8cf2)) (q (w 0xeec5e04e0b85a6 0x7541d983069c3b 0x38963a186fc9c47 0x13b2713c697011d) (w 0xe7c6874e298a5a 0x38ae2ad87229a1f 0x38b632b85b91629 0x23b4717c37706b1))) (q (q (w 0x3c15982ab1072 0xa4421986ae9c63 0x83c2fb820911f2 0x226c43f83390ba2) (w 0x229c3f18a9b11d2 0x16e400f80231c5a 0x23d415984338c46 0x2454398871d0762)) (q (w 0x4c25c865511e2 0x1a540f3883f0d0e 0x23c348890d001e 0x38c41d888389c67) (w 0xb92718c00f0566 0x8c5eb4e35865e 0xdf41ac4bd78042 0x245271cc3b11c6f)))) (q (q (q (w 0x20fc00988f10866 0x24347188655001e 0xa1c34b828b0d26 0x10ce4788e330d12) (w 0x243601080231c69 0x2f0242fc0bb10bd 0x1c725e0c3bb0e62 0x38c61dd87370aee)) (q (w 0x3c2198bc11125 0x1d7440883728867 0x2f0639888929023 0x38ce219800f0e32) (w 0x117271dc7310e35 0x2f0438d4e3d87f2 0x38cc6e2800f0866 0x3c48688928867))) (q (q (w 0x2164709881c921b 0xe6c0078905121a 0x10cc48e88f511e2 0x239466989149783) (w 0x8400f830b061e 0x8400f82729b8b 0x3c63788aa8043 0x3714159820306d2)) (q (w 0x1b9419c883d008e 0x1d2415e891d001e 0x9ce00788930a1a 0x23b2637c5490ddd) (w 0x23c45e08273121a 0x22aa139c8f50866 0xcec01048ed801e 0x20f45b388f88043)))))))) (q (q (q (q (q (q (q (w 0x16c448488d51aee 0x8442b80bb0e7a 0x23b40078bd710b2 0xd8c71486fc921b) (w 0x2c1458887ed05ae 0x215c05d890d0f1e 0x23b46e2873d0042 0x14340078bd710b2)) (q (w 0x20725e0c8f50566 0x1cf46e54e29801e 0x372e0078273114a 0x346c06680cb1c1d) (w 0x1c4c17d8523031a 0x2bb453f87b5160a 0x14bc5dc8afd1096 0xacc46f88d7002a))) (q (q (w 0x22ac187855f0736 0x2f044828e291b96 0x24744788bd710b2 0x9cc45288f50866) (w 0x6360078893001e 0x14941cc810106b5 0xbea139c55f0e1a 0x30aa5e0c3a3019a)) (q (w 0x11dc3774bd786de 0x1c3223bc639069e 0x30ae1d182fb02a2 0x177268dc66f0efd) (w 0x372e117867903c6 0xaac0d4805105b1 0x383e2d880bb061e 0xce4714c5f31c09)))) (q (q (q (w 0x54c4888e0f11d2 0x38ce29b881c9c1f 0x3c3f888bd0dde 0x390628686e89c7f) (w 0x15044828e438e92 0x39145d986ee9c8b 0x17b470280130c5e 0x391605d800f0672)) (q (w 0x2ec0d48e3f05b1 0x186271fc2ab061e 0x244443186791b96 0x38fc310862f0c4e) (w 0x20f45b3885d0bd6 0x2ec70789091c8a 0xaac219891d061e 0x63448a8b9310b2))) (q (q (w 0x218e478800f0046 0x33f2488c7471bed 0x2444009802502a6 0xcec007851d0042) (w 0x2f405a8df499fb 0x2d9c1a785b70b6a 0x5418681a9158a 0x104415588df11ae)) (q (w 0x8628d8020802b 0x4c6518541120a 0x23e400a88e91c52 0x218c472833b19fa) (w 0x2164219891d11e2 0x8c0c689151726 0x844724015801e 0x24242a08e45120a))))) (q (q (q (q (w 0x4c31781530dde 0x218e00783391c52 0x84482854109d1 0x239467e88f90822) (w 0xc340d482d90176 0x13ac45f8863107a 0x21e443d8a991622 0x247447882ab002a)) (q (w 0x24545c988590866 0x560078023031a 0x3c2f885eb199d 0x3c00a88aa8867) (w 0x161e05d8586802b 0x1bf403080650aa9 0x22941be89150e7a 0x218e0c6800f002a))) (q (q (w 0x2c1441e87ed1825 0x1434372890d0672 0x23b401088570176 0x229439e88631b8a) (w 0x2e4c42c82ab002a 0x3c011818d122a 0x16e43c7401591e2 0x1c345a3856a831b)) (q (w 0x218e20587548ad7 0xd8246bc5ed0dcd 0x389a1e1c22f0786 0x12842e848df8d2a) (w 0x23c605a878691db 0x1bca486c53709d9 0x125c2674c138a6e 0x12542684cfd8b22)))) (q (q (q (w 0x372e15b87e29b8b 0xd8c1be8caf11e9 0xc840c083ea9beb 0x383e14581e49bef) (w 0x3d607a850d0305 0x1c8a713c28903c9 0x35c0f94e3f8782 0x1c32723c3211c8b)) (q (w 0x520a2c145028e 0x157c40e41479b4e 0xe641db891d0e1a 0x14ea40ec015001e) (w 0x5400f80230bda 0x8e16784ee803f 0x1044562893d10b2 0x2d5c18585f711f2))) (q (q (w 0x7c41f85b115ee 0x35c472453b801e 0x15e464d4e498626 0x75418180d9011e) (w 0x326e00a830b0602 0x2292702c30b1c09 0x381400981530952 0x3c666853b107e)) (q (w 0x381600a89150616 0xc0c7028e491079 0xc2c49e8859002a 0x842044e05801e) (w 0x14ec41e831311ca 0x24f442c873d0dc6 0x1026382800f0616 0x10244528e3318b5)))))) (q (q (q (q (q (w 0x216400a83ab11ea 0x3c1858915127a 0x12e404744099c0a 0x1cc40ea871d0e36) (w 0x5418583b70602 0x3c46f8e0e811f 0x1cc45be808f0e36 0x5418583b70602)) (q (w 0x23c0b3871c8a77 0x14ec42b831311d2 0x24741db87310606 0x24f442c80150812) (w 0x23e007830b122a 0x215c1898c9b11d1 0xedc007893d10b2 0x35c204c0150616))) (q (q (w 0x245400a83b70606 0xc2c0a3453b8616 0x207640e8904828f 0x237e00a85151b75) (w 0xbc2472c9150616 0x20fc00982f18cbe 0xc4c474801f1c52 0x14ec48e88e510ae)) (q (w 0x2164047887f1192 0x540078915127a 0xbc448e408f8616 0x38a4204883f0026) (w 0x215c18988e9003e 0x5445b8aed17f6 0x22f448a893d10b2 0xbc6007830b011e)))) (q (q (q (w 0xbc40a380211039 0x23c45b8aed122a 0x22940a9891c8043 0x23e007873d0e62) (w 0x8600780211155 0x10ea0a3c7270e39 0x16d42e442f1883e 0x23c3714409880e)) (q (w 0x38a441f80130a77 0x3d240ec00f003e 0x18437483f302b2 0x327c6e888fc81eb) (w 0x18bc26586ab1136 0x1cf43a488a5120a 0x6a400a830301ea 0x24f442c881d107a))) (q (q (w 0x176a472c655001e 0x239437388e989fe 0x242418081e10552 0x7cc1d580630a76) (w 0x8400989251072 0x24f442c881d107a 0x3c25488a5002a 0x14ee47c891515ca)) (q (w 0x6a45b386db1589 0x23963a482f6903b 0x2c4446f88d310ad 0x3c49e885910f2) (w 0x155437c48df8822 0x322c2e288a50c42 0x4c2d8808f11be 0x19400f8e29107e))))) (q (q (q (q (w 0x186208800f00c2 0x2f405a86331a8d 0x375c40e834f0026 0x1bf2032c411001e) (w 0x1504452873d1bea 0x2c4427584e90a5a 0x6a4032887910f6 0x21642088061107a)) (q (w 0x22ac482800f127a 0x23e4010800f11ca 0x18600788930a76 0x36f2032c3b70f25) (w 0x229403089150e7a 0x1444488408f801e 0x237e03089150a77 0x3d43a485110049))) (q (q (w 0x7cc18081e10552 0x216449288390756 0x242448a893d0866 0x20f446f801302a6) (w 0x8400a8063001e 0x333a010c08f00c2 0x224c007801f1c52 0x7e047800f0042)) (q (w 0x2454010c73119d9 0x9600f891d00c2 0x1c6a031c73119d5 0x18c2f581e50516) (w 0x541db83010e62 0x24740128893001e 0x7e0078061003e 0x5400783231125)))) (q (q (q (w 0xab4451400f803e 0x7e01c82f0802b 0x962088b011039 0x10ea030c6bb0b55) (w 0x18e01c8d571b8a 0x2b32047c7270e35 0x17cc37440f5823e 0xbc628b8910823f)) (q (w 0x35da219c0bb0049 0xc7c18348df8a2e 0x22a4656883891cb 0xcc01882ab055a) (w 0xeac66648f5801e 0x68454148f9863e 0x1d0c30448fd834e 0x70c13b85d28c13))) (q (q (w 0x104c20583fe84ef 0x1826007860887ff 0x241637e813d05c5 0xe54449832f0e7a) (w 0x242600788190c86 0xb8c17383330369 0x197c48c883e922b 0x1a2c2f1491d8caa)) (q (w 0x163e24b858e927b 0x1bec00789051619 0x241640c8741071a 0x60a541c1330225) (w 0xcbc4494ae58272 0x1bea482c9051603 0x4e437e4b678c92 0x2c041fa4b7d871a))))))) (q (q (q (q (q (q (w 0xb82645c38d16fa 0x1bec246864f04be 0x20646458d25120a 0x1bf4007838d1602) (w 0x12343274819871a 0x1f5c37d890904b6 0x206640c8905071a 0x206640c873d1125)) (q (w 0xea2482c00f1239 0x4cc1ae43a9861a 0x1cac37e435d827e 0x2a460078a90923b) (w 0x2a3a321c00f0c85 0x3c0364a8f801e 0x16007800480db 0x2e5a580c00f1619))) (q (q (w 0x3c5974b0d801e 0x19060078640965f 0x2d525cbc00f1981 0x3c48c4b55801e) (w 0xd600780349233 0x21a019c00f0065 0x3c0184087801e 0x20e00780828063)) (q (w 0x1932042c00f0109 0x3c61f464d801e 0x322e0078d6a987f 0xe5a64dc00f1a49) (w 0x3c5794397801e 0x2d5c5e285c4801f 0x16c432a85d310fe 0x118c30f4af38c42)))) (q (q (q (w 0x1c6c1db81e70332 0x193c2f6807f0102 0x1b7c2f9805d00be 0x26142fb897515e6) (w 0x277a579c1bb0bda 0x4442b4bc58cae 0x1d2c2d74cad92c2 0xa9c36c4cc189c2)) (q (w 0x444544ccf8e82 0x1a5c65e4ceb92da 0x1c726a3c72b1a4b 0x38746754d6b8776) (w 0x35de39580d11a8e 0x162c25f81211519 0x2f6a6ddcda90b12 0x1dac2e44bdb8c72))) (q (q (w 0x1bf23b5cc9f0fe2 0x2c026dec643072a 0xe1e37e86f9070e 0x148c0a5811d1a85) (w 0xe1437d411d8a56 0xe1c2a88b971602 0x43c15c87e28a57 0x29cc3d887551582)) (q (w 0x46413c87790f06 0x1c3424f814b0142 0x350e3e085230a4a 0x375e246813f00d9) (w 0x1f8a6fac791119d 0x17b45784e058b82 0x9ae1358de49c1f 0xdfe1bf838100d9))))) (q (q (q (q (w 0x37961828e270605 0x27a45088da31411 0x38ce311860e9c53 0x39262f983270dc5) (w 0x1b42725c3910c85 0x7fc1f54e4d854e 0xd6c0cc812d036a 0xc5c174830106b2)) (q (w 0x29f2096c0670756 0x4b61d5812d025e 0x25b20ffccf903c5 0x311e15582ad188e) (w 0x259419c85f30421 0x27404c81bb038a 0x164e28685929c9f 0x3162728c30d1145))) (q (q (w 0x27c04e86210c4e 0x394e2a08bae98b3 0x104435588d10b89 0xb4c6314e558996) (w 0x395e5fb85411132 0x174272cc54118c5 0x14dc3774e5b97f6 0x32863128ca09cbb)) (q (w 0x133a72fc62f1759 0x18e43774e61908a 0x399631385c69cc7 0x162a733c7410fad) (w 0x2ec5f94e6982e2 0x164e2c989909cd7 0x125e24b84a50d55 0x1c2a666c31f1999)))) (q (q (q (w 0x30b2736c6670742 0x30b604f809d0d02 0x3fa737c3290dcd 0x26c04c805b018e) (w 0x152420684e880b7 0x39c62a586f281ff 0x1be22c9cc7d0b25 0x2efc0cd4c7d8c7a)) (q (w 0x8440ca81b6977f 0x1ce46034e738426 0x1dca603c65f131a 0x6540da4e758c66) (w 0x26342f28c7e9cef 0x394c4ba4c7f8c5e 0x1b5436b86210be2 0x301c4c689950e8e))) (q (q (w 0x27c04e86550cbe 0x301e2d885931302 0xe641b18c4d0e15 0x27404d83f307ea) (w 0x1d945648cd69cf3 0xaac0d48e4f1593 0x1ee44b6896512c2 0xcbc19183390676)) (q (w 0x26343a38e790616 0x1f404081530a82 0x301c2c9898100fe 0xaac6558cd69cf3) (w 0xc2c191896d1c9e 0x309c1898abe9c9f 0x39242f8896512ea 0xdf41e586e305d6)))))) (q (q (q (q (q (w 0xfcc1fa8c4706c6 0x1c1404e809b1c9e 0x1cf45f08c070b62 0x39e44ca8ad70f72) (w 0x2afe040807f00fa 0x17dc4ba8d631ca9 0xdf44b886e30002 0x167404e809b07ea)) (q (w 0x1ee439e8c070b62 0x1f473c899515ae 0x164c4c0808100fe 0x2afe55f898d0e0a) (w 0x71415581a91591 0xcec4b6896512c2 0x2afc18583230672 0x39e44ca8ad70f72))) (q (q (w 0x1fc03e8081180e 0x2b2660f8974957f 0x25b44b082ab0b0e 0x260418583230676) (w 0x44b84be18b26 0x26c5f083f506fa 0x2b5c3dc8705013a 0x2594040807f00fa)) (q (w 0x2afc4c2873d11aa 0x17945f086e2980f 0x23543dc8965180e 0x1f4040873d15ae) (w 0x2f8655f898500fe 0x22f44278c0d1591 0x265463f85410dde 0x260455f898517c2)))) (q (q (q (w 0x1d1c4414abf8b26 0x2afe55f897897c3 0x301e1a68dc101b5 0x264258fcb1f05f9) (w 0x9d466b4abf957e 0x1b8213ac6750e16 0x307c4c84c278e62 0x25945878990983f)) (q (w 0xedc5ce4c478622 0x26541b1891c9ac7 0x2afc4cc88e1195e 0x2ef44bc4e4f8352) (w 0x188c355889b193e 0x26344c484cb0b66 0x260432a86810d16 0x266460f89750b26))) (q (q (w 0x30f44c84bbd957e 0x1774418843d0072 0x6ec5de85e3083a 0x260460f89750996) (w 0x334435a4c3d8b26 0x2d5c4c485b30c46 0x132c01c843d105e 0x33462c98981131a)) (q (w 0x1ad40f58dd112f1 0x164c4c089750996 0x6ec2ee85ed12ca 0x31fc608899483d7) (w 0x7ac55f89990c42 0x10f44178b5719a2 0x17742f689650072 0x6ec5de85e3083a))))) (q (q (q (q (w 0x260460f89750996 0x263461e889b0b26 0x17944c841eb9322 0x6ec5de85dd03d6) (w 0x26443968c2c83d7 0x393a5decabf1332 0x259401c81a91656 0x20456b8b0f0f72)) (q (w 0x7ac2ce807f00fa 0x264462f896d188e 0x34ea56bcabf1332 0x1862608c7ed14fe) (w 0x2c842f181f10466 0x7e421e8969083a 0x167403f80391c9e 0x26044c684cb03d6))) (q (q (w 0x25b462387310b26 0x2afc4cc899118be 0x1745de805f0ca6 0x266202ec97115ae) (w 0x17202fcabf161e 0x327c3e8883118e2 0xfd41b186f1117a 0x393c4b4832f1642)) (q (w 0x25c456b89951822 0x27404d83990762 0x311c39881eb0b3a 0x2afc4cc8c5f12da) (w 0x1764c8805f12ca 0x1ee40d4814916c9 0x31cc1f98989065e 0x26c03f807d0102)))) (q (q (q (w 0x2afc4cc8731013a 0x265204dc05f12ca 0x1744b88c7f15ae 0x259401c809b0762) (w 0x317c4b68c4700be 0x26340f58abf1332 0x397a02ec991177a 0xbf202fc4110a82)) (q (w 0x174564409b8556 0xe3448e405d9322 0x1ee20f5c9690293 0x317c1c6896d061e) (w 0x247603f807d0102 0x1b8c3728af30411 0x1b824b4c09d0132 0x2f1a102c2051796))) (q (q (w 0x27404c820d0bee 0x6744b4820512db 0x30cc56185c512ca 0x1fc03e80810f72) (w 0x26142d88abf1332 0x1be40a4862100ba 0x26642ce89910e4a 0x2f2c5904989957e)) (q (w 0x26244ca862f0b8a 0x2b2602e89850b62 0x25b41028bcb0dc9 0x2b243dc8c3312ca) (w 0x67403f807d0102 0x265431785c51682 0x1744c285b11312 0x31844cc42059322))))))))) (q (q (q (q (q (q (q (q (w 0x816102896d957e 0x27436b867b1719 0x27655f8999013e 0x316404e85f11775) (w 0x26644ca89910e5a 0x1744c285b1157e 0x2764bc8205131a 0x2edc4c4c62117e9)) (q (w 0x27402e89850b62 0x8144c68abf1332 0x26244cc4ac992f2 0x30cc0f54989957e) (w 0x100c22885f512ca 0x262456185c503e2 0x27c04c8ac912ea 0x1744c285b1156e))) (q (q (w 0x263455f8999013a 0x1c6a04cc59d040a 0x19ec39a809d8762 0x7ae715858a813f) (w 0x164c4c0854112f1 0x259419c896883e3 0x32e465788a3033a 0xdf462f87b912e2)) (q (w 0x1fc03e8081071a 0x21ec275805d130a 0x24741b186210132 0x25b42ce86f90dfa) (w 0x1764c88abf1332 0x263203ec62f0751 0x2afc4cc862f18b2 0x22fc0f886ee80ff)))) (q (q (q (w 0x265403f80991532 0x208a02ec96d00ba 0xc0203fcb570f3e 0x8c430c408183a2) (w 0x7460cb81b48133 0x25820f8c05d1809 0x8164c8805d1862 0x1744b0833b00b5)) (q (w 0x16e4c881f1040a 0x16a02ec5b11ca5 0x2afc4cc89910e62 0x7c61b486f080b7) (w 0xb5a102c56316b5 0x24821d4c0bb061e 0x2cac3b2445186d2 0xc6c18245938072))) (q (q (w 0xf04180459d81ae 0x157c29885889047 0xd8c05582e2923b 0x25861cd8d3a9243) (w 0xca4b2c7a910a9 0x16c41449698022 0x16c00889189053 0x16c008883e92db)) (q (w 0x8ce1418232907f 0x388a120c2410c59 0x25c2c7462d863e 0x25c62dc8bec8b1f) (w 0x36ba4bac5b31c65 0x24c6344979920e 0x217e156885e9303 0x1524c2c02b1b55))))) (q (q (q (q (w 0xaf400040558e0a 0xffe00d83fe8003 0x11a00dc01b11f9 0x16c45d740478e0a) (w 0x154c034855691fb 0x1a64046869a8aa7 0x1a663158b268aaf 0x15234dc6011299)) (q (w 0x1c140004055857a 0x161e18985868003 0x1bba023c1e9008d 0x16c4b4494d9a22) (w 0x8424c4c28b12d3 0x104109498d8082 0x26560d48afc9323 0x10624ccc1651171))) (q (q (w 0x2ade226844f090a 0x2afe02d80111149 0xfba564c1810b59 0x1a4c38d4ad78676) (w 0x15e4348871895e7 0x2cae3498cbc964f 0x2622579c3c715e5 0x37ec61d416782ce)) (q (w 0x129c23e84e6971b 0x16c42088e5e975f 0x289c29b8a34976f 0x2f144ee4bbb9a22) (w 0x16c42e24bbd93c2 0xe5e02d8396978b 0x2f1e50080bb1341 0x26e25e5c62f1415)))) (q (q (q (w 0x6a44dd492d925a 0x27a4499807c97db 0x282c4dd8a0712de 0x30165d386ee97eb) (w 0x30464e982b313a1 0xce40218ab1162d 0x145c48885a50676 0x19da58bc05b09c2)) (q (w 0x1c242918279093e 0x19de57687b50e1a 0x387c1b685850255 0x8ec22e810d0166) (w 0x29cc3ed88070ea2 0x8f426182671a6a 0x1aac356840b0312 0x16cc72f8bd50b8e))) (q (q (w 0x22f464f88c10c4e 0x2acc45b87b5171e 0x2ed445f888f1576 0x31245da412b8a82) (w 0x1f8c4648712847b 0x83a559c39b0b0b 0x15045d6420f83a6 0x8543084bad8b66)) (q (w 0x46608c891e983f 0x2e72616c6210d6d 0x190436a4c3d83aa 0x166602d859902fe) (w 0x274a623c15313c1 0xacc17f4c59849a 0x129c40542ff8736 0x22f442784e8894f)))))) (q (q (q (q (q (w 0x2e5c00286fe9017 0x1b4436782a509be 0xa941fa4c5f80b6 0x165e2cb83f098c3) (w 0x17d436c4c698e3a 0x31fe343871898e3 0x3932657c7d90ee5 0x54c4f24cbd8e96)) (q (w 0x26362fa898c99a3 0x169a69ac66913bd 0x1c8a363c5a90d8e 0x17bc5714dab8d2e) (w 0x2cc082878695c7 0x118a082ca8b0ea2 0x1d1c08f4787895e 0x1cf4668411f8672))) (q (q (w 0x279c08f89e10dca 0xce446b89dd1932 0x16c6de86f899a3 0x16c00888389b5f) (w 0x1c446118cd69c47 0x4943bf83749847 0xb64251814f048a 0xbf413b81f505aa)) (q (w 0x13ac66b85d505f2 0x21ec5638a7f0ed2 0x16c40d485c910e2 0x10f20a7c30d038a) (w 0x34a2122c421097e 0x26642ee42f982d2 0xdd602d83050bbe 0x1824ccc05b1611)))) (q (q (q (w 0x15045da40618d72 0x30c19682e28d73 0xdfe02d837e9613 0x1422694c7451105) (w 0x2a8417d4e2b81b6 0x121c2724e339876 0x1fa2727c5a90b5a 0x394e02d857b0af2)) (q (w 0x44a3f4c05b0fd1 0x9740db4e798262 0x39962d98e649cf7 0x25a400880350bc1) (w 0x1cac6804e7d80b6 0xd640b08a829cff 0x92c4084a8386be 0x2a4602d8a909d03))) (q (q (w 0x2a3a321c05b0c85 0x16c0364a8f80b6 0x22e602d88b880db 0x10a022c05b0089) (w 0x16c002404380b6 0x2c0602d8b00800b 0x1902586c05b1619 0x16c5cb464180b6)) (q (w 0x4602d8010972f 0x30fa326c05b0c99 0x16c6454c3f80b6 0x326e02d8c9a9917) (w 0x1822007c05b001d 0x16c1c3460980b6 0x14ae02d852a870f 0x375a6dec05b1b79))))) (q (q (q (q (w 0x16c7254dd780b6 0x37ce6f98a4880b7 0x2a32295c73f0a55 0xde40364e4b88ae) (w 0x1b2c2d44e8386f6 0x3a1634b871a8d97 0x5a42ba83b90021 0x42743c7190e36)) (q (w 0x191c007422d845a 0xb82744c6fd0df2 0xf1c6d54e8b835e 0x2d9457788e09b57) (w 0x358e0ec8d629d1b 0x8a2394c7291a41 0x14742fd4229870a 0x8ca5accb5916c6))) (q (q (w 0x1b2690c61f1176 0x14a21c4c38b0712 0x2dcc4144e8f8a6e 0x167406b8da710e6) (w 0xeec38d48738a32 0x3a4e2f48cce9d23 0x1b268dc6711a35 0xfb41f782a10272)) (q (w 0x4cc1ad4e958672 0x3a5e246825b00da 0x4e4036825506b1 0x123439e8e9707e2) (w 0x3a6613e82a89d2f 0xe5a74dc80d0b19 0xaa274ec6950d2e 0x1ea4461425784ae)))) (q (q (q (w 0x3a861698cf69d3f 0x2cbc06280670369 0x3a9634887229d47 0x10fa753c043089d) (w 0x3126e2c43b1b8a 0x1a546774ea9827a 0x1dda755c1df0022 0x1a341cb47c58f8a)) (q (w 0xe5c1824ead8d1e 0xed441483170766 0x3ac613f86d49d5f 0xd6a759c3751999) (w 0xc41844eb58756 0x3ae606c8e9c9d6f 0xc1a75dc29d0411 0x1a240474ebd83aa))) (q (q (w 0x35c1908306811f 0x7c449883529d7f 0x21c4b6493186d2 0xf1c1e487151d56) (w 0x331c01983088e2b 0x1c543918eb9198f 0x141c68147159706 0x3ae60f083091d6e)) (q (w 0x3b062bd857912d1 0x32826bec1091af9 0xaec5824ec38a6e 0x2e062708b809d8b) (w 0x2d9a107c1af041d 0x17a41084b678726 0xecc1f94ec7854e 0x2e32765c29d1d93))))))) (q (q (q (q (q (q (w 0x1d2c0c84b8d8b72 0x21be008886e8323 0x3c2766c5730ade 0x3b3e0b8858b02a2) (w 0x28da768c74b1591 0x2a6a769ca550a6e 0xd8276ac6230b66 0x31276bc16502be)) (q (w 0xcc617082e70662 0x295c4f3807d13f9 0x3b664cb895b139e 0x27ec4f282ab029d) (w 0x255c4c98a55139a 0x3b6e19982e0829f 0x271a2dec5bd14b5 0x172434d89df0352))) (q (q (w 0xc5c1704edd996a 0x174a770c3891dbf 0x4d40634ee38b72 0x1d9a772c0fb01fa) (w 0x9345074767855a 0x3ba60a98a0a9dcf 0x3b9c1268a11140e 0x3bae3a586d49dcf)) (q (w 0x1862776c04713c5 0x298a777c28d050a 0x3bc64a28a5d0c46 0x2012779c22b0335) (w 0x110420b48058072 0x1114242841a882f 0x11060a98a608837 0x111652e8a9514c5)))) (q (q (q (w 0x17a54ac7b30db9 0x29ac5328a4d0b66 0x3bd65198a5f1446 0x1c3277bc1c507f5) (w 0x34d44ee4ef99192 0x2fb65f689d29a6b 0x3bee50486251415 0x272a6f6cded13cd)) (q (w 0x3bb65068a691dda 0x38a65038e291375 0x185a498c2ad1261 0x11045294efd851a) (w 0x2992220ca6914ce 0xdfc1734ed99db2 0x3bfe1528c0286ff 0xd32780c73d1b81))) (q (q (w 0x178c65a4f038e7a 0x3c1e04683ca9e0b 0x3ac2784c31705c5 0xacc7164eb1851a) (w 0x2b2639b8ac89e17 0xf561ea83d70b59 0xb9a783c08b1e0d 0x277a786c13d027e)) (q (w 0x3c3e62d89e118c6 0x2804519800113ad 0x3c3c77d86ee9e23 0x3c3e3988b209df7) (w 0xb8a789c165072d 0x19a452c4f15865e 0x19645274f1794a2 0x279278bcf170cbe))))) (q (q (q (q (w 0x6a44dc4f198352 0x3c761cd89ec9e37 0xc0401881db072d 0x32e46084f1f8606) (w 0x32e611686189823 0xfc41f6832d15c9 0x3c8e14e83ec9e43 0x2782792c15313ed)) (q (w 0x34b2793ca0b18b6 0x25044f94f2982fa 0x25045054f2b940e 0x3cae795865f13ee) (w 0x2462796c5411485 0x27e248cc96d1a06 0x1f140d64d038566 0x3cbe6ba897e8f8b))) (q (q (w 0x882695c1311a55 0xd561aa835304e2 0x91e35982470d55 0x2396018803311c9) (w 0x66a795cf2b0e11 0x22d4507425384a6 0x282400089de916b 0x3cce31286ac9e63)) (q (w 0x2e0a069c0d3072d 0x31279ac3211a5e 0x3cde17382e1066a 0x291a796cf2d14a9) (w 0x274a79cca630a82 0x146c3ff4bf597ea 0x26dc3b189d09e77 0x7860f083009e7b)))) (q (q (q (w 0x1a6a779cef30021 0x3ce45164b5f96be 0x298c32c8a6a9e7f 0x3c6678c89cc9e83) (w 0x273c4fe82ab1c59 0x3c5c6244f4394ca 0x27dc5b289b89e8b 0x7740084f478556)) (q (w 0x12d425c85e29e93 0x302c32c8b329e97 0x296c5af8a669e9b 0x3d3e78b870896bf) (w 0x1c0a5afc36316bd 0x1cb43fc470386fa 0x3d4e0f18f4a9ea3 0x3d564eb81a9137d))) (q (q (w 0x3d5e14182870bc5 0x188c2d986591ca9 0x169e36585a69eb3 0xfc2365c5b314b9) (w 0x9ec1f64f5b853e 0xd3c4e3427b86b2 0x25244ef4f5d9292 0x12e434f4f5d9eba)) (q (w 0x3d7e43685948d3f 0x3d8601a80310a11 0x3d8e4df81c513d9 0x284a7b2c5a107e1) (w 0x293a7b3ca270996 0x7142c94f69976a 0x27c22c9c30d0556 0x3dae4e18a451b46)))))) (q (q (q (q (q (w 0x3db63bf87e50531 0x3d6a7b7c36f0de5 0x143c7684f5b875a 0x2cfe59f870a9ee3) (w 0xd427b9c6870da9 0x23327bac369055a 0x3abc1814f77911e 0x3dee0d48e649ef3)) (q (w 0x16926a0c6731a81 0x2e027bec4e10a16 0xc025c0c74b0302 0x127471e4f7f862e) (w 0x104c31c85c49c7b 0x74612881d09f03 0x39c2731c5451cc5 0xac2ea4e7186e2))) (q (q (w 0x19d466b4f83805a 0x3abc78f41c38386 0xfc278fc317084e 0x19fc14f83ad0b32) (w 0x1e8e2a587a29f0b 0x3622267c843099d 0x12542e84f879252 0x3e265378bd8892b)) (q (w 0x3e227c5c6391f02 0xfd27c4c8b30c76 0x10fa7c6c3370302 0x1d2c3ce403b8076) (w 0x3e4612487729f1f 0x22d637781f11169 0x3e4e34c8a6f0491 0xcac3a5838907d9)))) (q (q (q (w 0x181c7c34f95854e 0x3e5e16484ee9f0f 0x3e6604b80930b21 0x3e6e50282ad13b5) (w 0xc7c472c08111c9 0x25dc20881a49f3b 0xcac0d982089f3f 0x190433f82248367)) (q (w 0x3e864448870844b 0x166614f867f0b31 0xd6a7d1c2ad1609 0x37ec6d1435b850a) (w 0x36627d2c2ab0b62 0x142c2d64d9982d2 0x3b16762874c9f4f 0x3ea651681531461))) (q (q (w 0x3eae09a813705c5 0x3aea456c8ad0411 0x54c5234ebb839e 0x36366b88d8c9f5b) (w 0x3ebe141819903cd 0x17127d8c7430dfd 0x3ece2d88ac307fe 0x1ab27dac0b507fd)) (q (w 0x2e3c3318cd704d2 0x5fc2d54269953e 0x1a241e3871a953f 0x3ee65568a5c9f6f) (w 0x3942344c6890e35 0x22f2728c2b306d2 0x2f2c3774e5b9cb6 0x3eee15083ea9797))))) (q (q (q (q (w 0x3f25f5c01117d5 0x25520b2c15b02ca 0x22434e49558b72 0x16c44ee4fbd8116) (w 0x27445dc899e9f7f 0x195c4ba4fc193da 0xeec3f44fc39452 0x2f47da4fc58772)) (q (w 0x3f1e18689e29f6b 0x3f2651586691465 0x3f2e50d86691445 0x280269acd3513cd) (w 0xc442214f1d9e3a 0xca221c0390736 0x6745964fcd832a 0x104417182e10156))) (q (q (w 0x3f3e2088442965b 0x3f4658288711589 0x2e0a7e9c51b1b01 0x145c3ff4fd58e62) (w 0x3ba67748a109faf 0x288a7ecc62f0ec1 0x17427edca330822 0x195c52f40e581ca)) (q (w 0x18bc7284fdd9e2e 0x6a405d8aca9fbf 0x298c32f8a6a9597 0x3f8e14481e69fc3) (w 0x3f961868313133d 0x288c4e785871369 0x97c37d4fe793ce 0x3fae31189de9fd3)))) (q (q (q (w 0x3fb624684870db1 0x320a7f7c2b3174d 0x3fce5118ff18b62 0xb8a565c5b11595) (w 0xcf43734ff5953a 0x3127fcc5151fef 0x16c45d34ffb825e 0x290c7d68a4c9ffb)) (q (w 0x24944df4fad9496 0x168a7ffc9d7145a 0x39ec0db83f504be 0xa9c1088213032a) (w 0x400618984328b47 0x400e4dd89a113fe 0x40163a4851b0dd5 0x1b8a803cfa91465))) (q (q (w 0x18843555009867a 0x403619e86e8a017 0xa34350500f8a36 0x1b6444084e2a023) (w 0x40563118e54a027 0x26bc50e85871391 0x213c7fa501793c2 0x32d43f150199196)) (q (w 0x40760508354a037 0x19b633681c91dc5 0x375a4c8c3371321 0x15c47664dd784c2) (w 0x407e18b8b7e9d9b 0x2df271ec46b1c79 0xc7c7654b7d87b2 0x3a1e39b8e869d97)))))))) (q (q (q (q (q (q (q (w 0x3f7277fc6491dfd 0xa840d94fdd8b9e 0x89603382248367 0x317a228c2ad08a1) (w 0xc6c4394c5f8e96 0x16662cd859890e7 0x2c5a023c2bd008d 0x1cdc6344b178e8e)) (q (w 0x1bde37b8e9698d3 0x3cd274bc6971d71 0xeb413d43e787ce 0x3ae604a8f6c84f7) (w 0x37222d1c74b0b45 0x35d46dd4dc99c06 0x350e00c8d429b77 0x1e1a463cd75118d))) (q (q (w 0xa1430f8eef0906 0xa1641485e312da 0x1cfc5b38b971d11 0x1c642bd828492db) (w 0xa163458c7301a2 0x3f72096c3810259 0xac447843818d46 0xe2e1c58b0891e3)) (q (w 0x3a5a37bc6f7181d 0x1c147734b09878e 0x18cc0d58ac296cf 0x2f42a184ec9aeb) (w 0x2c7626e8b1c9d2f 0x4022777c88f0f19 0x3db639c8f358be6 0x21727eec6571455)))) (q (q (q (w 0x195c80a50098022 0x1a263968688a043 0x2ca44a050238772 0xcec28e8910a04b) (w 0x40a67748a0ea04f 0x1b42815cc4f1431 0x2dea416c6d7105a 0x2dee3a285f109c2)) (q (w 0x168e19c85a3023d 0x3af266ec33919b9 0xf1c3444325864a 0x310e62185948d13) (w 0x2bdc1698c191fe9 0x3af681389b29833 0x16c46b3c2b31acd 0x3c9679289fa9feb))) (q (q (w 0x1932816c5b10b09 0x1c3438483990caa 0x14742fb8ff68c9b 0x40be0b9858a9fef) (w 0xf1438e50318a86 0x2a1e5438234a067 0x1d52803d0071451 0xad44315035856e)) (q (w 0x213c45384e9056e 0x273c4ca89b490c7 0x1d663a38758932b 0x1bca81bc8531771) (w 0x4dc0c143438686 0x40ee1f983ed2073 0xce01880330609 0x6e25bac0d716e9))))) (q (q (q (q (w 0x408452f503d84ba 0x295c5268a651446 0x188c4fb5021996a 0x3fac4f0503f93ea) (w 0x40868108a329fd7 0x3f9a820c32719d9 0x28cc52689e7055a 0xc9c67250439422)) (q (w 0x285c6f08a4499cb 0xcd45575045948e 0x113424284e6a08f 0x2ec0794485889e) (w 0x332e66588bc89cf 0x1bcc37886271f71 0x412e06c8396a093 0x2882826c62713bd))) (q (q (w 0x26cc4f289cd2002 0xaac2c3504f9462 0x3dae7b58a428b0f 0x29521adc35b06bd) (w 0x1bdc65b4de99bd2 0x16c472a50518e7a 0x41561878764a0a7 0x227c42b858710b1)) (q (w 0x22ac41e885d1152 0x252c4c38a8c8b0f 0x3f24514483d9216 0x21667a286ee90af) (w 0x194e03480670ca5 0x217614f83b32075 0x27744f38c4713c9 0x22a61d8871c913f)))) (q (q (q (w 0x311e4fe8f2513e5 0x3c964d58153135d 0x279a1d4c2ab0751 0x1b827a1ca5f1e86) (w 0xfd27a2cdcd0bf6 0xce47914135826a 0x40ee12f81b69e47 0x112679ccf30e19)) (q (w 0x1d142f985a3201e 0x71432f8b508b47 0xaac0e28b50a0af 0x416e2dc8610a0b3) (w 0xd7a792cf251365 0x17cc807505d9ff6 0x3f2c50c500f8e8a 0x177425b85de9f97))) (q (q (w 0x177c4c485daa0bf 0x378e6f18a4c9313 0x291a830c6591455 0x40044da5017a02e) (w 0x28cc51189e7139e 0x41966e88a1aa0c7 0x2352833c73d196d 0x3ddc38550698e7a)) (q (w 0x196431185b30c1e 0x20a445c85dc9eef 0x89c1af506b9312 0x12cc2578bfea0db) (w 0x41be5e689bc895f 0x41c650e86591435 0x28b2832ce6520c9 0x400450e5061a0c2)))))) (q (q (q (q (q (w 0x1b82839c9af1392 0x41d62f287450a1a 0x41de14182870bb9 0x41e6140827d0bb9) (w 0x1c22543ca8706c1 0x2e7c0084c4d989a 0x41f63a38ad0a0f7 0x4052468c8d11bc1)) (q (w 0xcd446250158b66 0x26f40d489d4a0ff 0x39f2832cde120ca 0x3a8c46c4e7d8d02) (w 0x3a8e39d86e091b3 0x3ace0ec83271d65 0x34ba73ec5e51cf9 0xa7438e83f3026e))) (q (q (w 0xce439883b91e46 0x3c8e64f8b40826f 0x299a840c59513a9 0x98a841ca5b0c4e) (w 0x80615083eb0402 0x1c7a842c30d13f1 0x112a843c3b90d26 0x282a225c5f90086)) (q (w 0x422653189e106d2 0xfdc20a8825103d 0xb4619b82d0882b 0x29523abcc570ead) (w 0x396c377481f8f32 0x258a412c62f0b62 0xc2262bc9671aa2 0x289a0edc3c703b6)))) (q (q (q (w 0x3d9c5164e5ba08a 0x41162d98fa29ecf 0x3552796cf2d1ed1 0x3cb452a4f69855a) (w 0x422e6f089fe9e5b 0x2822846c411143d 0x72466b508ba116 0x42461288234a11f)) (q (w 0x27cc5038fef1e59 0x6540f34f2d996a 0x7140fd41e79322 0x424e0cc81e29fdf) (w 0x1d82847c663211d 0x3cda84aca2d1ece 0x17b460050979e1a 0x3ffe7ff8a00a133))) (q (q (w 0x31ba84dc6970e31 0xf0438e4c6f8c6a 0x96c13083f0a13b 0x42368468a2ea13f) (w 0x278a850c65912e9 0x13ba228ca0d08a2 0x2f46c950a387fe 0x6a45a28025016a)) (q (w 0x3e2a7800e9b27 0x42961c6873d0df5 0x429e25684b90b59 0x16cc5e982c50fc5) (w 0x42a65ab8e6505a6 0x842855cbbb0de5 0x20a856c1d7053a 0x17bc19b8041041e))))) (q (q (q (q (w 0x113c2568002841f 0x42b410783970852 0x144c19b80410bde 0x442138ab6841f) (w 0x10401881af16f2 0x10a606a8513066e 0x113e0d7838d0661 0x15e47528b5f05c1)) (q (w 0x6bc75d83970882 0x17d419b80410062 0x100c2fb820f01aa 0x6cc03644ad8852) (w 0x134c1c482e08367 0x3aec1cb84270892 0x1112269c031035e 0x11165ab82d32156))) (q (q (w 0x298452983fb14b5 0x10425684d287f7 0x12b606a8513066e 0x2d7e19b80c31e51) (w 0x21fc5df8f2d1451 0xcc432a8363088a 0x15e411b8ac90976 0x1ac1cb84410762)) (q (w 0x105c23f84191d76 0x134c0d784030836 0xcdc0208cb50062 0x83c06b80d50bea) (w 0x144c5af84290bee 0x3a2c018420f895a 0xee41cb8b2707a2 0x3aec41083ca846f)))) (q (q (q (w 0x35c19b8031035e 0xcdc020823701aa 0x83e256820f01aa 0xc211bc48d0aa9) (w 0x144c5af820f089e 0xcc62278818841f 0x17dc449441796be 0x4220cc041156e)) (q (w 0x106420dc1af1d76 0xcdc10782d102f2 0xcdc20d80350082 0x83c16881790082) (w 0x17dc2bc84408833 0x106469b85f50bde 0x2dc220bc4170082 0x3d8220cc417041e))) (q (q (w 0x5e420b84190836 0x83c19b804105a2 0x1040f38210841f 0x144c10741e7866e) (w 0x26440e981b68423 0x84415383371d8e 0x144c0b242d18082 0x97c128825d0402)) (q (w 0x26444b4817905a2 0xcdc85682a71d8e 0x17b475941658082 0x9462f686e28403) (w 0x1bec37c8385172d 0x28c21c2c73b05a3 0x2eec51f8a4b0a5e 0x10667e682e0882f))))))) (q (q (q (q (q (q (w 0x2d3a20dc533205d 0x38416c44298e8e 0x1da4275809b03f2 0xaac438887b14fe) (w 0x107c2108a7481c3 0x295c0d48b40888b 0x18bc43e444f8bd6 0x76457144ad8352)) (q (w 0x14ce06b8ee489a7 0x273c80788d31369 0x327c2d88ac50352 0x2e5a40cca33109e) (w 0x297a449c6fd0c8a 0x327c5198de10c12 0x290429784e891a7 0x13ba571ca33109e))) (q (q (w 0x16dc2da81ab150a 0x3fc31785c50b9a 0x2b8c52688d314d6 0x265c4ad891b14ca) (w 0x3f6c519884f193e 0x401483140ff8862 0x206452b85a30bca 0x3fc2188fdb057a)) (q (w 0x29ac39c8c7c9033 0x13a452f852d0a82 0x3db453548d38b66 0x13a405d8541136a) (w 0x327c5624a8589de 0x3fc40c8a4d11a6 0x213c51984311fb6 0x6a454289ce91a7)))) (q (q (q (w 0x3fc40c8a4d11a6 0x10c47ed8a33109e 0x20663188e7481ff 0x165207fc0ff14d1) (w 0x157c4f748d38abe 0x46c7404a8593e2 0x2b8e37786f308de 0x2d3e5358fe10e11)) (q (w 0x2e42578c5f315e1 0x4f437f4b5fa0f2 0x10445104b71818a 0x2e4648684ef16f3) (w 0x2efe51f86271471 0x27ea4aec95d14d5 0x17945734c7d9a66 0x289c53c84e89a67))) (q (q (w 0x3a2e4188d569ceb 0x2b8a698cd3114d5 0x232c2918525118e 0x28fa752c85b117a) (w 0x354a759ca6b0abe 0x29bc1a74d5390fa 0x127422f4ebb8dde 0x240508e8f0a4a)) (q (w 0x3ca60518e0a9d8f 0x2fc1638dff0fc5 0x1dcc3ae87951e52 0x13a4125812508f2) (w 0xb4c57b8c130dde 0x11e63a38dc0817f 0x3ca63a4851719b9 0x19ae22c866b0c1d))))) (q (q (q (q (w 0x289451f84171945 0x132c4028de09e5b 0x234c4e748058822 0x2bdc41988671aae) (w 0x104426584e910a2 0xd8c60948d38a5e 0x407c1718a211edb 0x350e6a187089f9b)) (q (w 0x2bb427484ed0816 0x21a44338865109e 0x157c49b89730a5e 0xa541498d5ea05f) (w 0x232c3e881fd03f2 0x2bc074801b1a86 0x2bdc27484ed0816 0xc440b8855f0a5e))) (q (q (w 0x27fc1cc8ce081d3 0x3a446489410e1a 0x157c49b897311ee 0x77c46c40e982da) (w 0x3f32670c32f0c1a 0x213c16984ed0156 0xe6438688cb1192 0xcbc07489eb19c2)) (q (w 0x162420d84c90986 0x26f42af902f0b16 0x14bc61889a31446 0x157c6ea40e99b9e) (w 0x234c27489b515ee 0x14bc61880e90822 0x234e05c84ec81d3 0x8da074d09901d1)))) (q (q (q (w 0x350e0a490a5198a 0x2ada6afcb7909d1 0x4fc2ac4dd58856 0x2d362858b4c827f) (w 0x1122629c74118a5 0x17c45674fcd89c2 0xc8c0194acf8a2e 0x14447b040338022)) (q (w 0xd40178acf0afa 0x14547724f618022 0xe5c8008cad0676 0x22ac4cc82bd005e) (w 0x3d867b090090022 0x236218cc5f30631 0x3d843dc832f1862 0x4401783190e8e))) (q (q (w 0x2e4c41c496992d2 0x23d4159819d0f72 0x14dc2088c2f168a 0x35cc17a8abf1156) (w 0x17c4804803319d6 0x39f441f80110b62 0x144455b48f592d2 0x2adc7f89008956f)) (q (w 0xbd44558abf0a6e 0x23d457387b90556 0x25a473e8d73107e 0x33ac0088035005e) (w 0x14b465b402f8066 0x213c48684ed114a 0x438488391196 0x32b43dc83390176)))))) (q (q (q (q (w 0x1d246e08c670dca 0x4c437857d120a 0x14242ad88ab005e 0x446b98035072e) (w 0x2bf40d489989073 0xc2c19c8ceb0556 0x32641a68cad0f72 0x14bc3988dc11642)) (q (w 0x142441c857108e6 0x35cc4558035072e 0xedc18340358022 0xcbc2c343078646) (w 0x145428880110672 0xe5e01a80330a1a 0x14bc2548ca3157d 0x22ac01780131ae6))) (q (q (w 0x11cc28890090022 0x4e1cb80350a1a 0xd8c1c683a90f71 0x215445284eb0df6) (w 0x1adc274862117d6 0x20fc6b9852f0822 0x402428a8cad1156 0x11cc008802f0a22)) (q (w 0x1b7c0198ceb0a1a 0x161a017c0350026 0x4c01785ed11b2 0x14542868033072e) (w 0x4600880350a22 0x3362009ca911125 0x1fa2017c2a70bea 0x14bc57e40338022)))) (q (q (w 0x4e00982d0806b 0x26143c186750ba5 0x1b6c15782b10eaa 0x19cc25085d6872f) (w 0x188c50d447396b6 0xe4e1c986fa8b0f 0x422ebc62f19ed 0x2cac59386df9c3a)) (w 0x96c15447b98e62 0xeec1dc8ae507ea 0xfd3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1080956278068961333),(1,130857454854345),(2,16980213949),(6,15089733908562725355524),(7,1139534415615467701),(8,136903023509662),(9,1153060608600187067),(10,32644797429122588878479401),(13,188186834760201105790816354310),(15,99135717566478937183559705),(16,1148554807667523753),(17,12544168813478042574885),(18,3136275286093304504340),(23,1085498367181136041),(24,1327255),(25,13825851550),(26,240187873819958729394325061657),(29,99141657449598617896943640),(30,145140366901257),(31,145140367032329),(33,11275534473),(34,13423018121),(35,1080933733517140009),(39,1153061707843354831),(40,20737441842),(42,1008898684031033397),(44,15089778950057228369924),(45,139104127639741),(46,4612172463818503004233),(47,4612194979067860787273),(48,72846599242925462586622112),(49,6815701749346197538292087801585689),(50,17114603703),(54,13691617436),(60,972878135564640404),(61,14942214005766452543494),(62,2535581006037317224051904484605958),(63,15385070979222629425188),(64,855785096552456355),(65,1327263),(66,1433762),(67,1695906),(71,1148557009375183023),(76,1071986469458370723),(77,11437233557519181594646),(78,140754603065531),(79,140203907702971),(84,15532383704339938705427),(88,16711950519),(91,93090424327064095132295193),(95,69288544809297669760874730286313684996),(96,10182981046451145187346),(98,10470228117),(99,12080873621),(104,140754603008207),(105,927842140230459543),(109,100066162573463),(112,883906115040616682517260697625),(114,33249260510078235318992904),(116,5192925807338940083696526493966421),(118,12550742100),(122,4612100382032457539620),(127,1896155089556021301),(130,39556270272407705249198692711207071965139292962820),(140,144292685089085652270550895188233391587332),(142,470966416093421721140699818178605127696390),(143,136905372663977),(149,20771479618803674140389415926234136580),(150,102816619602077),(154,9445579743636118282389),(155,9408960997056134324376),(159,138553297830077),(162,210015244001311),(163,1148557009375445182),(164,140204712886453),(167,623991299749885082857206480954),(169,69827377897575),(170,129660762420795607546544150),(171,855787295844081823),(178,72846340961476386118508697),(179,1076482920313839767),(186,1297054836638056472),(187,136904298922167),(193,1008894837821505688),(198,235302669836338),(200,8892344074404938490016),(201,128451984121095870547787811),(207,1342130966160039973),(210,180333329285137),(214,10773132750418941878306),(217,7527086826525925015688),(218,94569275629730),(219,98967590576290),(220,98967590600869),(224,3383611),(225,1612358492499599401),(229,10846928735012546469922),(230,9445818456959310561487),(232,11476992165),(237,1148518522038804630),(240,1040435979876753583),(241,819750800968704162),(242,1035923583082487970),(243,574473698879455158262861996185),(245,106394881037526130674597920),(248,1711436585125765173),(249,102816686727318),(255,57430913249739798144680103),(256,136904701305001),(257,16712007905),(258,1720444883556900943),(263,972888032578707609),(264,110513066680473),(267,27984830499),(274,1085496716369977517),(276,1139539911093215405),(278,1058459173606678686),(281,102266125508775),(283,130307162087580),(285,1342104578082299938),(286,4686036005155968368732),(288,1342132618984276011),(290,12101528036446701166600),(291,1657386792661942317),(292,208915598319661),(294,1144037462735388731),(295,229255355883570),(296,1153058409308160169),(297,851275448470241443),(299,1080961229026295973),(300,1085496718383702182),(308,1914091971288031279),(309,1720444884227596335),(311,1720444883556851791),(313,945890769034245210117151359067),(314,1720571878760570927),(315,886454532439454422123831173156),(317,1153024871250722991),(322,140754603040999),(331,1369121227842879528),(332,1369155862660497452),(333,1369155862660481064),(340,1080961229026328744),(360,1153060608667295931),(361,3416445),(376,1121528813467541688),(377,1612358493171146790),(378,140204713124081),(379,140754200305848),(380,122608164495519),(383,11437553315291882373142),(387,1148554806459416726),(396,1121528809709158536),(402,7010587002960048496790),(408,139100369002652),(416,107900798860221099312390203),(417,37782326334113491792052244),(419,3514697),(422,140754200232119),(423,1603340845535633449),(426,6369414459848786694579663816376346),(429,103366643802266),(430,995399983804268701),(442,8560329686730864517286),(447,918837140468826260),(448,1144042955796766823),(450,1139547610761928891),(451,1153060609002799291),(452,13691756725),(453,12147990681),(457,1153060608666935469),(459,3992006271094770016178314993566865554625576964),(466,193137688850243785514731831302),(468,11363577188362450542617),(481,1148547110146531482),(490,8302034751047790485689),(495,141299929243814),(499,9408848385625510125724),(509,13208985781440727531558),(511,210470662604424519479910858758),(512,15827747808692906000451),(516,195717969240100),(522,3099404326940413845573),(523,16913268829),(524,103366442524839),(525,12986944728738532925465),(529,1468216364308684866),(530,1468229558850871362),(532,136905372664009),(535,126457663258823),(537,3136275286093304504345),(539,1657393389933035568),(544,1144052860462170342),(545,42540184240299690497366575717697265689),(546,17115291237433247915540746219387142148),(547,8560329705424172949700),(549,5030631862445380626379100524970136),(551,59155798161032650777777665744841383977),(552,74960263815619088436625428),(554,9777116656828877504516),(569,14094924830806597296166),(571,14021128846211247677481),(572,16712081561),(575,1663173),(578,594281344819634416248291901576),(586,13208364209366475874383),(587,1657386792527847503),(588,15827743316089871400992),(595,123159329726664),(596,139104932921528),(598,127244054709397895025958953),(599,1040445327000658083),(610,11363464596172608577555),(614,12396644407632502292552),(615,14315177848892333588552),(616,12396716473473078771788),(617,127007083389097),(625,1008921229322191048),(626,1080978823360118984),(627,84627943571747291191779336),(629,3547445),(661,139104395993275),(665,7969822202791357259912),(669,136905372541112),(678,1947341606001797778061369811271684),(681,16913268957),(683,1144046262788374758),(693,7748194934382456952470509958856710),(706,4685968444563615367218),(707,1053952271551668296),(711,14462675240287337824262),(713,255041340459927509380091904025),(714,12987016787982040137801),(715,77379554494593662170136752),(716,8892389113150460780705),(718,100617462005913),(721,9187564039926034366633),(723,72846377827951733141864608),(733,1612349146650714147),(734,1117021365884412015),(747,1711436585461620827),(767,572019282264440900),(771,208915598368813),(772,16980467937),(774,1121500773102297254),(790,100617059377302),(800,132507057873052),(801,139104127639708),(805,138554573168874),(806,14094370921041806483550),(809,138554573168797),(821,109411771653785653128945743),(822,1612347497383387183),(827,562167573919715776909369589954830655422470),(836,1148554810351870127),(844,195720250826797),(845,1603407919570575428),(847,9372026984762365960366),(859,486445390779555913),(860,1711436585058967637),(867,72846525401904322818277536),(869,138554169589859),(878,28991832114),(879,1153061709051183278),(885,1153058409375531161),(891,1139547609755009211),(897,1139543212715376827),(906,140203236507831),(912,140203907596463),(916,140204712927422),(934,14351864145614343290884),(935,486442641530585108),(936,14499438098204019703812),(937,100065961246871),(938,14647012050793696116740),(939,209463877877798),(940,16712081577),(941,14942159955973048942596),(942,14794631044877875544068),(943,15089787958356128956422),(944,4612194985665668808784),(945,13208364209366475661353),(946,93090424309049696622772249),(947,11585118262331840045082),(948,3547433),(949,15532464787827211018276),(952,3252489),(953,14315015698961427202052),(954,11252856182725641633796),(955,14610163604140780027908),(956,14794640053176776130566),(957,14942204997467551956996),(958,15643064168782196015123),(959,14351918195407746891782),(960,1153058408301519029),(961,14610172612439680614406),(962,15237235799160585879571),(963,13691871431),(964,102816686710948),(965,126940605530679197676290068),(966,28454961202),(967,28723396658),(968,3514715),(969,17114603710),(971,7010609525906390458528),(972,196819964190790),(973,17114800281),(974,9445818436615727816864),(975,3416373),(977,1711436583582261277),(978,1153058409979633880),(979,3514649),(980,3547417),(981,3186971),(982,1612358493171146822),(985,3547451),(986,3383643),(987,3416379),(988,17114800363),(989,1157562005646704694),(991,16711950489),(992,3416411),(993,3219749),(994,1541591888941272553707278082113540),(995,12433447803443052937220),(996,3252519),(997,104465887043734),(1000,3449129),(1001,210015244394575),(1003,140754468700341),(1004,3186987),(1005,3219755),(1007,12064521930267762491398),(1009,27985199154),(1012,348491517737771786942966798448528253583512),(1015,3121493),(1016,3449141),(1019,1153058409979224233),(1020,1153061708514156719),(1022,3137847),(1023,136904298922165),(1024,3547447),(1026,34156102444240946027896857),(1027,3219787),(1029,209463139803204),(1030,194072326029406),(1031,3219773),(1032,188185324230183448801647394820),(1034,123156108107928),(1035,3350847),(1036,14315182367881767813124),(1037,3318091),(1038,107597534220988089853354004),(1039,13209003790334295916614),(1040,102816485245081),(1041,1148520721666203814),(1042,4612194985665333264454),(1044,113262516822174),(1046,633898146676441619514552549552),(1048,3449161),(1049,3481929),(1050,27808430067875769167003668),(1051,3187019),(1054,579387977797812130688010534940),(1062,194069977014345),(1063,3449173),(1065,22884925490),(1067,1144042963648503892),(1068,594281949503504287544094998620),(1070,633898146159716590126502232216),(1071,37782289553216984526004249),(1073,1042465502581863159756377604100),(1078,3514721),(1081,1013420429359358105),(1082,9445579743636118282393),(1083,77380144857966263704068272),(1086,15532644931812305838116),(1088,9445818463007429746864),(1089,140754200436937),(1092,3383659),(1093,3416427),(1095,3481963),(1098,196269000269892),(1102,9445818460807802511536),(1103,9372081028507381432372),(1105,32644797429120939409686569),(1107,28253634610),(1108,140754602934459),(1110,55617229322867031479206024),(1111,139100771770522),(1112,279807093454717276362448961568),(1113,1603350193733214249),(1114,114857251031311500712968245),(1116,131404995747998),(1117,130857655943341),(1122,1121523314298650777),(1123,4259959620605676836568078430263458231425744900),(1128,1661890392088027209),(1129,1531274456545337369),(1130,140754200354985),(1131,1121523315305283753),(1132,828761848514101400),(1133,140200014946454),(1134,136904768684201),(1135,1153058409308496073),(1136,11363757331797856657449),(1137,1148554810352296158),(1138,104465954169001),(1140,1071984270166925463),(1142,13208364209366475989071),(1144,15975263202939601338387),(1148,127006143865001),(1150,4612172463818167459913),(1152,1531270607449530393),(1156,1139541013624692898),(1158,1531292598890307604),(1160,1121528812863561912),(1162,9187325324954648723604),(1164,1071983718733234334),(1166,12987079853770187432016),(1167,17613853160288775911932482322849480708),(1168,101167216959509),(1170,4612194957624632320041),(1172,1711436584387567645),(1174,762626076966171254961583095862),(1176,4612172441275964235802),(1178,13423149193),(1180,8634112177563251892320),(1182,1148547113099509926),(1184,1720444882952609847),(1186,131957099831405),(1188,195720318378052),(1190,208915598770273),(1192,13135225823437870047300),(1194,13355951675504417628234),(1196,1715923141249425482),(1198,1144052859521712237),(1200,11437553315291949621286),(1202,2793753),(1206,139104395993269),(1208,1612358492768493638),(1210,1630365194897940554),(1212,569483248557709473859642834972),(1214,11363460092572981370921),(1216,23575750731575332442406918),(1220,1044962120969011358),(1222,72845197051658138817970329),(1224,8560194570494699405465),(1226,5152148033124554314695350099025970),(1334,1044962120431902883),(1335,3121509),(1336,187475122028636),(1337,14462598659850004201478),(1338,1582191371073917402547305542893572),(1339,2089281327771555914135819929124868),(1340,123158724870213),(1341,1720444884026351671),(1342,104466155479194),(1343,3383607),(1344,13171470721219056558121),(1345,121508652867754),(1346,1008906380612722742),(1347,8633932013241286017178),(1348,20871659570),(1349,14499483139698522718212),(1350,1582216129875072045039775274549252),(1351,1071985916615409820),(1352,1139541013624758459),(1353,441399497290301460),(1354,21140095026),(1355,93695551328666912121307177),(1356,3481957),(1357,59380205125682),(1358,186926976696405),(1359,9445746397716005126301),(1360,2941239),(1361,8264952076524132671509),(1362,1148557009375445199),(1363,1711436585461702716),(1364,140754468577483),(1365,29620748841097194157408264),(1366,1053965466496483421),(1367,136904768422041),(1368,1810629),(1369,38387453497865136886964274),(1370,1085496718316355754),(1372,1121523314097201315),(1373,1630365194897940522),(1374,1071985917487964323),(1376,1769969080590188548),(1377,195720318345252),(1378,1603335349118509092),(1379,3383655),(1380,9408852909568317587609),(1381,31132976116851445915263001),(1382,11363757331797856657444),(1383,9187564039926101622920),(1384,140754200363191),(1385,1071984270166974681),(1386,139104932921527),(1387,9445854466512728096921),(1388,140754468831413),(1389,195719982514212),(1390,13208364209366475857993),(1391,1121528813870391512),(1392,1121496924677259414),(1393,7707625162205517230153575222607876),(1394,1008927823371681944),(1395,136905372795061),(1396,1711436584387829820),(1397,572015983461122098),(1398,3383679),(1399,2924853),(1400,1121528812863398057),(1401,1153061708111470767),(1402,140204444549304),(1403,3416405),(1404,2793801),(1405,140754200363209),(1406,27808430049859721188638745),(1407,2924885),(1408,139104396091548),(1409,441399497290186772),(1410,27716763698),(1411,23958667314),(1412,1148544913539260591),(1413,139104932790456),(1414,1067481769648562348),(1415,140204444541097),(1416,3514709),(1417,235850948968468),(1418,4058747620857481674793),(1419,1121528813467713737),(1420,140200283381914),(1421,140754200363189),(1422,77380587593332631518388400),(1423,138665908974841367788668502024),(1424,140754200232117),(1425,22817710085),(1426,14056855885013754445856),(1427,140754603040975),(1428,3137917),(1429,140754603040943),(1430,6936804533558607257673),(1431,101167217803416),(1432,2924855),(1433,1724940787072729136),(1434,1139515171880214682),(1435,9445818437715440771232),(1436,9445872480910902206624),(1437,1612358492768493606),(1438,1157529570389729434),(1439,4686036005156035461182),(1440,1603350194404778020),(1441,752757008528485587979675664392),(1442,441403346721996836),(1443,210015244378174),(1444,1121515067961417897),(1445,37782326334113491792052260),(1446,1040455223880523926),(1447,115461787854225586451701854),(1448,38387453335714659312222246),(1449,633897843965317322347101356192),(1450,1153060609002537121),(1451,3416421),(1452,77380440014875341092094105),(1453,1720444883556876367),(1454,1121523865061089461),(1455,9445818460808339390639),(1456,208915598811228),(1457,1153058408301502617),(1458,1603343596931948585),(1459,623994323835519718789228068991),(1460,128651249950725),(1461,1040432681274597526),(1462,98959737905157),(1463,132506722296015),(1464,9445872506200004952213),(1465,1013428677307342998),(1466,828762948092846233),(1467,846777897163481251),(1468,1135017065582338117),(1469,9187564045975026213039),(1470,1139515721233211549),(1471,139100570427540),(1472,1085491220154228889),(1473,140754602934455),(1474,1153024870512320663),(1475,1121528813870317752),(1476,84627500836372126210662420),(1477,140754468700317),(1478,508965588677738546),(1479,3481969),(1480,12544920987185862844436),(1481,136901748498596),(1482,136903761068104),(1483,139103322218668),(1484,136904768561336),(1485,1139534415682797725),(1486,104465886945446),(1487,1085495069048692899),(1488,70126220762173494508462216),(1489,1720444884228071486),(1490,136355617038435),(1491,25569280050),(1492,57491281268285738268900803298793144324),(1493,486442642000486473),(1494,4612172466017526259780),(1495,131956429430987),(1496,1896077572711030825),(1497,209463139803156),(1498,208915598762076),(1499,4612194981816304312393),(1500,1531274456545533977),(1501,15033409629),(1502,8855491124149307170868),(1503,138554169466970),(1504,93696436745360302324047897),(1505,140754603065527),(1506,195720318345284),(1507,837753097467371541),(1508,11363460092572981239833),(1509,14020606462192798892090),(1510,508965585322131497),(1511,140754602614943),(1512,1535796199658586172),(1513,208915598762044),(1514,195720251088973),(1515,1711436585461260333),(1516,1711436585126076501),(1517,1603350193397932105),(1518,9445579743086698168480),(1519,140754199961753),(1520,16712081609),(1521,13577312604388260913200),(1522,13577312605488510935113),(1523,1121499673590669476),(1524,231454446207012),(1526,837768498012176421),(1527,59380204978212),(1528,210563725279268),(1529,486442641530626068),(1530,594280738954618922648581677114),(1531,111225787599529900138831945),(1532,1724175665335251888982071854546948),(1533,3449191),(1534,1044962120432017571),(1535,1071983718196240547),(1536,1153058409375244457),(1537,9335137999664952508592),(1538,563009333626634290),(1539,1153058408301314199),(1540,210019539738718),(1541,1720444884228071518),(1542,186923151433801),(1543,139104932954299),(1544,102266796671027),(1545,1711436583985127484),(1546,4058747620857481699369),(1547,1603338096756564009),(1548,15385413319319393894485),(1549,227055728255029),(1550,1612349146650828835),(1551,13356212885382383886434),(1552,123707340300424),(1553,4685968447312394436646),(1554,235851418869828),(1555,140204444549336),(1556,1720444884228038750),(1557,115463853326510728799469599),(1558,1067409742710349897),(1559,441403346721996850),(1560,140754199945369),(1561,1603340847884443689),(1562,140754602672239),(1563,1531277205727518793),(1564,1558330689530331227),(1565,1612350796187099206),(1566,104465886994601),(1567,8892402629444485013660),(1568,136904768684215),(1569,14056927944257194131529),(1570,4612122919274463854624),(1571,9372081028507381448758),(1572,209465488818270),(1573,4686036005156035477596),(1574,4686036005155095937084),(1575,1153058407294771353),(1576,3137905),(1577,139104396075196),(1578,37782326334113491792052265),(1579,1333164457022914577),(1580,9371954898027645567028),(1581,1711436584052023349),(1582,9445854466512392683680),(1583,9335137999664952705249),(1584,9445818436615929176224),(1585,1711436585461702748),(1586,140204712902839),(1587,16711950517),(1588,9408852909016816779440),(1589,4685936919366223913033),(1590,2793783),(1591,1711436585461522509),(1592,77380144848943669944123561),(1593,1153061708111863998),(1594,129758144315503),(1595,89463204128341442194341913),(1596,486442641530626098),(1597,1071984270166532259),(1598,1135035761172521014),(1599,1153061708514443471),(1600,572019281996005426),(1601,441403346722037810),(1602,210019539738734),(1603,12101573072443377524806),(1604,1531274456545697812),(1605,140754468823260),(1606,1153061708111864030),(1607,1657393389933281360),(1608,1891580569482674205),(1609,136905372663989),(1610,140204444598494),(1611,136905372786904),(1612,140204444418232),(1613,1153060608599883932),(1614,3449113),(1615,3449189),(1616,4612194984015327567940),(1617,563012082002993225),(1618,1148557009912447198),(1619,180875837481028),(1620,414377900331573318),(1621,13245041498890372005926),(1623,11031495253841127014404),(1624,441403346722037796),(1625,267415602438437107638873694244),(1626,15705358435),(1627,140754468700347),(1628,8781713157804248031390),(1629,3615976216346933764137),(1630,8892402629997261234345),(1631,140754603090095),(1632,8892344074404938457248),(1633,38387564232380472663433271),(1634,131957302050973),(1635,127006345191574),(1636,11585127268431583174682),(1637,1715931938080702502),(1638,127006345191593),(1639,9335137998565172445353),(1640,1121515066552033332),(1641,9187491959788853690504),(1642,4612194985665668546608),(1643,196819964190758),(1645,131949784834132),(1646,1153058408301666473),(1647,136902688047273),(1648,75264155522557266600722584),(1649,13577366650332568428592),(1650,1121515067961434281),(1651,1058450378654703779),(1652,14093884488297558581339),(1654,1153058407294894249),(1655,130857387548838),(1656,1148547113099706558),(1657,4686036004055584063548),(1658,8560118009301033082917),(1659,1711436585126076507),(1660,855787295844130979),(1661,486447589332951090),(1662,7140240110045289810226628444880928),(1663,128650444644436),(1664,140754468831419),(1665,136351656140851),(1666,1058450378654703791),(1667,188181697009966716149051817988),(1668,14020088508102268952667),(1669,9445746380121671336093),(1670,131403384914083),(1671,1720444883153936415),(1672,8389402717),(1673,1720444883153903647),(1674,4612194985665668710460),(1675,140754199969945),(1676,140754199847065),(1677,117572721930475793989894150),(1678,1711436584051974173),(1679,1711436584387518493),(1680,1071985917487956135),(1681,8781690632659420176586),(1682,140754603008175),(1683,77380144799411771899748512),(1684,136905372737737),(1685,1153025970560802971),(1686,65289410679062857581273236),(1687,1008928922883293336),(1688,1144052858850623581),(1689,136905372786869),(1690,9371999958213174616116),(1691,8560293671679284551816),(1692,2892123),(1693,11437260581316170539046),(1694,8519572712786697987837128723267588),(1695,14499618266382263214146),(1696,3969705527225974416872624966460180702058037252),(1697,77078356174462171236532405),(1698,2842965),(1699,140204712976559),(1700,11363577187812560371741),(1701,1657386792662081613),(1702,1711436585461309493),(1703,136905171460297),(1704,1333096279584350225),(1705,4612172440176251281444),(1706,27985240114),(1707,12101424440460393652249),(1708,15435849812),(1709,495452587550982185),(1710,186923151433805),(1711,12544920987188077494357),(1712,188180185373013794954013704196),(1713,140203236188329),(1714,25703497778),(1715,572011035054530615),(1716,10921224623563372568584),(1717,140754602934431),(1718,4605253625684767295239665572372161529819217924),(1719,140754200232089),(1720,229254751543349),(1722,1603343596663513133),(1723,1148557008704028726),(1724,1477290636524396551),(1725,1153025970560958497),(1726,15121510078609214046209153087049875460),(1727,196271215050812),(1728,1153058408301519001),(1729,1153058409979633848),(1730,11437553315291949621270),(1731,16712007833),(1732,21103076649220553042591711637287256068),(1733,1008921229187940551),(1734,4685968444563615342645),(1735,118479416146543790858043398),(1736,767561211552003557265953407017),(1737,1025949987766308527822760212274841585079861252),(1738,12544222869319833788441),(1739,123160135041213),(1740,1153044112771252383),(1741,38387564200849228897681481),(1742,4683302148164768178864988335905138314336845828),(1743,1765453939715137602),(1744,1121506270793760822),(1745,13208440772759499759657),(1746,14093884491596361588791),(1747,104465954168985),(1748,12987070831177568460873),(1749,1148544913472151727),(1750,136904701452441),(1751,1153060608600146101),(1752,111225861386506745001287753),(1753,11363577187812761837597),(1754,117570913870296010161520646),(1755,6198790602642570936341),(1756,1085496718383702214),(1757,3925101312243646365339898694696243487249055748),(1758,9445872506752915439797),(1759,871582328814331690534245572632),(1760,17181909145),(1761,231454378844210),(1762,831994842449487004186045874184),(1763,12986944728738130665545),(1764,500914421684394360923036200985188322295812),(1765,229254751510547),(1766,1153058408301404313),(1767,140754200355017),(1768,1603340846676647972),(1769,1153058409508847640),(1770,1044962121640124552),(1771,15906611389),(1772,14094897809208430526543),(1773,16644915299),(1774,1333096278779002897),(1775,186922681573396),(1776,1603343596932210761),(1777,9372026982012914884704),(1778,8486331036854419472534),(1779,132507124949193),(1780,107603696140611235883851812),(1781,1477227411921223688),(1782,9372026982009962094644),(1783,8855473082259450224692),(1784,128654940856372),(1785,136354474991701),(1786,3137883),(1787,8301890620464873996441),(1788,255041340459950029028301619241),(1789,24092885042),(1790,1531274456545533971),(1791,1751954682080706564),(1792,1720444884227678255),(1793,202317723713553),(1794,229255489667109),(1795,1148557009375469775),(1796,1004406083547381919),(1797,1878069770264944690),(1798,132506923622601),(1799,1121523315305259177),(1800,106392851332676941710590042),(1801,38388006895682099480059957),(1802,855785096552505507),(1803,10920724722354997215240),(1804,1333096279584350215),(1805,12101392913613734617113),(1807,12765583799854018551837),(1808,99136086609449551277662233),(1809,927843789497942074),(1810,139103322210492),(1811,1035932928931324066),(1812,886441843551989962457528729658),(1813,8191327255110419202200),(1814,4169446102447027535913),(1815,104466155479210),(1816,17114603679),(1817,2292177235513468507785855307759638),(1818,136901345706132),(1819,139100973129898),(1820,140204712616106),(1821,140204444598462),(1822,1486240109874995269),(1823,1148548761762881719),(1824,1153058409375604920),(1825,136904768757944),(1826,102816686727321),(1827,12550856857),(1828,1153058409979240617),(1829,145655974592827369775372087065332959723524),(1830,9445818464107210014889),(1831,633897843965326329546490314912),(1832,37782916823580283876319273),(1833,140204377366702),(1834,34156213174252132622835785),(1835,37783101309059611555962953),(1836,14020088508102268952661),(1837,13135162773049664143456),(1838,1711436585126027349),(1839,563012082405703748),(1840,14462751801482010001480),(1841,208915598680141),(1842,195721459228708),(1843,139104395952309),(1844,12986944728738600050713),(1845,3984938119418889019417),(1846,1720444884227645487),(1847,1121523865061089433),(1848,1711436583582212125),(1849,70124486750212318741995656),(1850,1531347032030838876),(1851,94569275646117),(1852,12684869787),(1853,103915929772194),(1855,140204713017531),(1856,269893900405549592242462785540),(1857,13691756731),(1858,1153061707843092655),(1859,140203706294435),(1860,1153060609002799285),(1861,15532518838170370252825),(1862,37783101309035419548426281),(1863,12765709898993914953754),(1864,140754603065503),(1865,9335137998565105336489),(1866,77380439929292655125037225),(1867,1531277205324603421),(1868,1080961228892078247),(1869,38387453493361539474391072),(1870,1148549312122437783),(1871,3121433),(1872,1878069771338784859),(1873,1139547610493493464),(1874,38368343083975356543417007985375913313273840189444),(1875,70125667467947571359842456),(1876,14832304277),(1877,9408879909722786128030),(1878,1076489519061254295),(1879,113262516953269),(1880,9445818463005819003055),(1881,1144052852139499615),(1882,103366643867802),(1883,104465886920866),(1884,33852800861986789043453958),(1885,4612172457769242632233),(1886,9298280541961470312472),(1887,104465886920857),(1888,140202699243687),(1889,4612194984015260459076),(1890,1022656044101540738214270124036),(1891,57495804322383866304505198210952896531),(1892,9445561728687853133984),(1893,1153022121666224288),(1894,123710024827006),(1895,871594416043363449824990142472),(1896,8892344075504450142361),(1897,1135033556780425301),(1898,62129588174898),(1899,102815747006615),(1900,5152326320066331323638861588832314),(1901,1121499673456353444),(1902,107603032057855374236033092),(1903,103366375415972),(1904,112162468438180),(1905,1612349146919657510),(1906,7969822201140277854344),(1907,628949711139082007739427618984),(1908,9372026955617991974970),(1909,8892402629996791333040),(1910,9372063014105919160488),(1911,24361320498),(1912,138554573144173),(1913,7600900822769125843102),(1914,76776087785534670671249534),(1915,13208377722364716572713),(1916,228706942173246),(1917,114856808354489731648561244),(1918,1062978718233256111),(1919,1139543212849496237),(1920,16980582553),(1921,139104932790455),(1922,1071985367463542883),(1923,1144028117624897718),(1924,103366375415956),(1925,4169446102447296012329),(1926,121508182917277),(1927,140204444418229),(1928,9372026955621683494996),(1929,113262516879511),(1930,136901815607444),(1931,1080992568865448047),(1932,1135006073419169829),(1933,819747494782476325),(1934,837769594772553791),(1935,905332938790838430),(1936,633893008114329787857198514334),(1937,1896084170183860260),(1938,9298240003514221715480),(1939,114856808138313647308800092),(1940,136904298799273),(1941,115461271246282647860666462),(1942,1135030258983714889),(1943,193529079644177),(1944,72544183090872744565268586),(1945,13577366650333441122352),(1946,1153058409979125913),(1947,1121499673456312476),(1948,9298240000213002199125),(1949,136904298635417),(1950,886420080894709274208111444020),(1951,1135039062526001245),(1952,9372081028500267327595),(1953,628946084140046037994810884199),(1954,77380440014875343441166489),(1955,107603253202604875472871475),(1956,1040444774828761246),(1957,127008559980710),(1958,4685981960860928294960),(1959,14094393464882962882654),(1960,1148554810351902895),(1961,69823694262946899401441442),(1962,98967321477157),(1963,127006881996971),(1964,4685981960310501318729),(1965,9445818436616130519200),(1966,13135135721761327120452),(1967,15827815375333311086665),(1969,819747498071064615),(1970,77379554485579865845629104),(1971,1080987069293690961),(1972,229255087087669),(1973,886435798775290912924251447392),(1974,1711471770638966869),(1975,1711436584051974189),(1976,1085491220154286233),(1977,77380661380311125581226160),(1978,11585118262331840045098),(1979,572019282264277054),(1980,927842690590482582),(1981,1603350194001715241),(1982,9445818456959444811977),(1983,104465887043750),(1984,1603350193397997645),(1985,196819494387719),(1986,633898146565729629323939766447),(1987,517250301749800934404749589343792422502404),(1988,4612149942521025634345),(1989,563003836001329229),(1990,9445746379021354344601),(1991,8892344056810403340448),(1992,960756323050346804231322861572),(1993,68726657818669),(1994,8892344065607100440745),(1995,12544168813477774123045),(1996,193520556802065),(1997,1008908583192756275),(1998,12752183465),(1999,180333329326097),(2000,2974053),(2001,227055728287797),(2002,4685954936510895005737),(2003,9445746397715199762592),(2004,1135039056016367700),(2005,101167217778845),(2006,9372081028507381792864),(2007,126456052408487),(2008,1139540463198109884),(2009,7220805245081456353340006162628614),(2010,25692219556204164505796614),(2011,1153061708514123951),(2012,1135035763991068765),(2013,7010609525906256240800),(2014,1080995317913796767),(2015,126455917600820),(2016,12544605724220924330038),(2017,13356478599409598890058),(2018,140204377227455),(2019,1116991667460038697),(2020,1144042955662483540),(2021,9371999958214516793416),(2022,72846082639502610794053768),(2023,42540184240299690940110951484863356953),(2024,441399497625845796),(2025,1153058408905498777),(2026,140204444467383),(2027,136904298799285),(2028,563012083211010128),(2029,139651399532613),(2030,1053904442661593172),(2031,37783101291021020971835433),(2032,9372081028500267327591),(2033,1035932929870848162),(2034,819738698890780713),(2035,5152227269751099113076059850580018),(2036,1153060605445644453),(2037,1080992565509857332),(2038,9445818460807668277424),(2039,89464310932993562019962888),(2040,463921344858890290),(2041,76774168810668620486713394),(2042,572013783833600055),(2043,136902687924377),(2044,136904768299161),(2045,10403119253),(2046,25569321010),(2047,72542412176413470728290360),(2048,382846104058011673),(2049,60453153926215184675192885),(2050,136904768757913),(2051,1144052859925217364),(2053,1657454962584436816),(2054,9445854489604351402137),(2055,1121528813467279513),(2056,9372022478413690945727),(2057,633898146602654643219580125360),(2058,4169459615447751761993),(2059,4868332962466933317396797089030194),(2060,14131052738358679404629),(2061,229263879749682),(2062,52178243255081260601996605983754985491),(2063,139100503318676),(2064,76775645036653104854532222),(2065,140204444623023),(2066,1715941283325239351),(2067,136905372541081),(2068,9372081028504428011578),(2069,77380439969805807834153032),(2070,4685968447312394436658),(2072,12986944728738130272281),(2073,1153061707239088287),(2074,119988322814695694584037380),(2075,3615976216345591562265),(2076,1008910231185637528),(2077,130304208838818),(2078,103915929796773),(2079,1080992565644075062),(2080,1153058407294886057),(2081,628941247182406996864372244606),(2082,227056332267573),(2083,136904768397465),(2084,14020660531783250452540),(2085,113261980008599),(2086,1053941277240696884),(2087,9298059832042410147964),(2088,139104932577467),(2089,34156213174254881401905225),(2090,93090424304546096995401753),(2091,314470925933199236249644580905),(2092,314470019238834525277763575849),(2093,13355938164705535516714),(2094,846779545692602517),(2095,127558852665510),(2096,1080992561953103956),(2097,9371846808337248354430),(2098,59155392391506434409802406961273987157),(2099,139104932823227),(2100,139104932913321),(2101,1044962120968954014),(2102,846779545894019226),(2103,60452489595705811741876274),(2104,8855491107653075984456),(2105,72542928631195542101860405),(2106,136905372786913),(2107,127558852403371),(2109,8892375605648972603550),(2110,136905372795063),(2111,1121523314298626201),(2112,871570240589225271613673144372),(2113,138555110015085),(2114,1116992766971650089),(2115,1153061708111790255),(2116,9298239979326844829757),(2117,107603031922750680258486330),(2118,16644636741),(2119,1612350795918270511),(2120,1053937981793280162),(2121,819750801170038951),(2122,594278926082141591102993170516),(2123,1121517815868072100),(2125,1153061707843354799),(2126,1153061707239088311),(2127,1153051809486839968),(2128,1630372891680661578),(2129,6896229731067878753855875250782214),(2130,139104932954293),(2131,9445809449759787311264),(2132,229256563875893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475458 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfbc38e81391a5d 0x1c945ac47e98fd2 0x1fa428b85fa9073 0xe3478781491072) (w 0x526392832f214a 0x16523f4cde113e9 0x20fe2978839909a 0x9ce57687b504e5)) (q (w 0x2452437cd370909 0x1b484b813d032e 0x1bf42468a8304aa 0x95639e83830df6) (w 0x224e17181d120b9 0x268a452c31d05c5 0xcbc58548ab8822 0x24167ee8a2c91eb))) (q (q (w 0x245637e85511935 0x3a8a1e4c3c90065 0x1cbc37049698a1a 0x26163a486e88e5f) (w 0x52458d4999865e 0x2a0e1d890508293 0x2ade26585310ec1 0x1f6c3a8810d06a9)) (q (w 0x2cde19b8b36957f 0x2d662f285ed0001 0x9e638482790e19 0xa4015809b125d) (w 0x15ec2bc80328137 0x32b63da88b697d7 0x472119c2330c3d 0xad415b875508b6)))) (q (q (q (w 0x336613c8dba823b 0x2d42675c55f1a26 0x2d4632a85df0376 0x2b42697c31b1b4d) (w 0x31345344d738e62 0x141f74e1d94ce 0x1a0c0194e7d8e86 0x220c7f946858d0a)) (q (w 0x29343a38a410a5e 0x28cc4fe82b314ae 0x14bc7ed8c2e9ec3 0x29aa7eec5b11482) (w 0x3fce310862f181e 0x402619d85150dd1 0xaac3b28aef1039 0x2bbe05d81a9061a))) (q (q (w 0x40be0ec85e904b1 0x417674183af07e1 0x41e631f84df0d9d 0x18fc369847d0c2d) (w 0x184c2ed50978cf2 0x21c04280328c27 0xa9c10540858106 0x196453040878bd2)) (q (w 0x42ae39e8b1aa133 0x6bc48450ad8bda 0x24261c6832b05c2 0xcac5bf8cc50189) (w 0x27c2484c7411212 0x212857c9ef0a5e 0x3aa417141af835e 0x24241c6832b0fae))))) (q (q (q (q (w 0x1f5c06183308faf 0xcc6195838d05c6 0xca3ebc3af0065 0xd62484c68d0d1e) (w 0x3d9c2c44ea9875e 0x28ec7968a14a163 0x243429b8bd0a167 0x2f465318a3b145a)) (q (w 0x288a7fcc5ed1ff1 0x289a85aca170abe 0x157c81250b78abe 0x120c3c38612a04b) (w 0x1a2c119893c8c27 0x24f612f81b48467 0x26b27a9cf530065 0xca85cc9b50cb2))) (q (q (w 0x2a7a85dc3bb0772 0x256467b4a9f8e96 0x8c41af50bd8a62 0x3eae7d58182a17f) (w 0x430672e87ef1219 0x289c5128f671239 0x2d3c52a50c39466 0x41561559054969f)) (q (w 0x26aa625c55f1895 0x21b46ca85952056 0x1c3446588cf109e 0x277452b8a510abe) (w 0x154a815ca43146e 0x157c81650c59e02 0x267c4da865f0556 0x40ac86289af133a)))) (q (q (q (w 0x155409c83f5054e 0xe641d883ab0672 0x303c246837d1d2a 0x154c12a873d11aa) (w 0x2752816c0ed0a5a 0x1c3c28888cf1ebe 0x279c4f08def19a2 0x3f72387c84f1b2a)) (q (w 0x27f44f382ab19be 0x1c3c465870d1bdf 0x4e41fa82a72056 0xec41d583390aaa) (w 0x12341be8e950732 0x95439e88d5181e 0x3b4816852d0aa6 0x1c3c2af8dee8e1f))) (q (q (w 0x4e41fa82a72056 0xec41d583390aaa 0x12341be8e950732 0x3b439e88d5181e) (w 0x1c3e296855304aa 0x14b466f86b7142d 0x40ac310870f0672 0x155409c83f5054e)) (q (w 0x3a541cc83b10672 0x2354607848d06fa 0x154c12a80ed0e7a 0x414c50a470f8a5a) (w 0x28d451d865f19be 0xa9c815870f1482 0xe641d8813907ea 0x123474a88d50aaa)))))) (q (q (q (q (q (w 0xdf4607873d0c42 0x95429680ed0672 0x17dc57d470f8aa6 0x26b4155818c9bdf) (w 0xca0c6c99f1356 0x34438e8e850af6 0x3a5666286fa9d0b 0x28727afc2ab1fe1)) (q (w 0x20e450c4fdd981a 0xb24278483994a2 0x327c42788a7158a 0x40b67968a3aa057) (w 0x287451081531431 0x43162af90b2a0a7 0x32443778e811825 0x298c7ee884f117a))) (q (q (w 0x16546e38f2f121e 0x431e862902d109a 0x22f4055884f1721 0x27541bb85d705c6) (w 0x431c50e8a151442 0x1c3c8338339067e 0x304a864c33919be 0x213c1698b911242)) (q (w 0x2cb2490c86910ce 0x3c48a50cb871a 0x42c4513400f9b5e 0x2aec5d4823a922b) (w 0x20ec22f86231e9a 0x29c24d87550fba 0x2e3c29285231c06 0x232446687c11116)))) (q (q (q (w 0x229c7c18709031e 0x2fec179865f0f5a 0x16c42058413003a 0xce42fb84a8831f) (w 0x42c62978a408477 0x7ca866c33b1615 0x5a401950cf863e 0x1fe638c871b0ff2)) (q (w 0x276c868d001144d 0x1d644e18be1142e 0x434e3a38dc11352 0x2e4c1bb832f1125) (w 0x187c2418462a1ab 0x1a3467750d78c32 0x1864259861c99df 0xacc5448d3a8967))) (q (q (w 0x30cc5988a968c3b 0x1aaa544c30d0556 0x1bba24ac661092a 0x35c182466192b2) (w 0x6ec0e289fd0652 0x19f433f8032860b 0x256674588688cff 0x3c522bbc5770065)) (q (w 0x9fc1544b31827a 0x2c6a69dc3ef07ea 0x22e42844b1b8e92 0x15d62ba85769173) (w 0x15de37c8d970df5 0x2c04362813505c5 0xb7c5b84135871a 0x2dc66fa852485bf))))) (q (q (q (q (w 0x1214284808b01b5 0x1434397448590de 0x21be5e780328e5f 0x326a5e7cb2715e6) (w 0x1cf41c68c8b1662 0x365e1ca8e949663 0x37d637e82370df5 0x3ec2745c0430909)) (q (w 0x19646614e95871a 0x22ae45589a49987 0x43660c085190b5d 0x31de4df8f5518ed) (w 0xa945808b971d29 0xcb41c683f50716 0x2e0a86dc1810e82 0x8c56250dd8aea))) (q (q (w 0x437e58288711096 0x3182764c29f1d91 0x143c2d7438f871e 0xe3e1c78b9698c3) (w 0x271a870c1531389 0x5647d550e38c4e 0x194259cc3031672 0x4396246825f0c82)) (q (w 0xfd242ec08910b9 0xca873c1810e96 0x43ae38e90e98776 0x344874d0e91d09) (w 0x104476150ed9a4a 0x26fc4e089cd138e 0x226a761c9c9137a 0x15a471e4be997d2)))) (q (q (q (w 0x87c3f0881b00f6 0x37844eb449d893a 0x1cc404e481b93aa 0xbf415a87509c7b) (w 0x13a405780df080a 0x2794752884f09da 0x9e41cc8a7320a2 0x259c3fd88c90e1a)) (q (w 0x12fc20d88eb1256 0x14bc2c581710b12 0x1b4206fc9b70622 0x3fb2877c28b04fa) (w 0x1439c86e307b6 0x3fb639c86f90df6 0x43c64ef8d350c21 0x28ca879cb6f1059))) (q (q (w 0x268a7f3ca4d1fce 0x6a457e89ad19f6 0x266c2d99036a1eb 0x275287ad0f5138e) (w 0x43d487bc9df19f6 0x16cc5f88712a1eb 0x28945158f550abe 0x289a87ccfe721ea)) (q (w 0x43e45228a1719f6 0x195434283af1822 0xe6428882f521e6 0x14b4310900907e2) (w 0x192431e8b0d1bae 0x1b847f68b010272 0x2b9c39c86e30616 0x26564ca89e6a1e7))))))) (q (q (q (q (q (q (w 0x43e650882ad13cd 0xab450090011341 0x1ce456890f2a1f7 0x171c87a8f54a1e7) (w 0x43d665a878d1532 0x28dc50a86b71449 0x285c86889a8a1fb 0x1ce456850d19386)) (q (w 0x440639c8afaa1ff 0x222c7e082ab21e1 0x43c646588c9109e 0xaac4f986b713d9) (w 0x43c43898fcb1a6a 0x32d487a835f042a 0x20b2878c3f10732 0x2a244e0482da022))) (q (q (w 0x434c2af89d9146e 0xe6418590f1150a 0x1b8c1f8882d1e0e 0x43fc880833b20c6) (w 0x2c346eb852d0c42 0x192458081390266 0x43cc57387390dc6 0x1d6417a8fed0c7a)) (q (w 0xcc474816a905b 0x43d20b5c4651a46 0x2b4c0b548e99822 0xa7c1e9905111d2) (w 0xc2c28a83230eb2 0x220c37186e115ce 0x14b432386210e72 0x2c0409c81330c7a)))) (q (q (q (w 0x3fb441686c90d7a 0x23c2ba814682d7 0x26ec15689b6811f 0x143417a904287a7) (w 0x23c7db83c8905b 0x6a401a48e99c0e 0x22c04486a095a7 0x2c040b58b8a9a47)) (q (w 0x27fa0b5c7391fda 0x274c50089bb0866 0x2e2e2978c2e8867 0x27644d38aef1449) (w 0x285a703ca151382 0x3fb657781a9006a 0x28944f78fcf146d 0x28544e089a71406))) (q (q (w 0x381c4f74fcf9482 0x267c80089eaa023 0x410e4e889b913da 0xf840bc867f1805) (w 0x3c7678e8a32a1e3 0x407c09a82df165d 0x42de85b8a2485bf 0xcbc1c681350df5)) (q (w 0x271480089aa826b 0xf3443b50f393ba 0x1ce437d86f90aee 0x145aa83f490ef) (w 0x275287ac6470d8a 0x10444558a151b2a 0x232c42784e921ff 0x44062c287131f36))))) (q (q (q (q (w 0x157c50a90fb13b1 0x29e21e9c3d31f36 0x1e3c6178b1121fe 0x32d488083d321f7) (w 0xed443b86550cfe 0x303c37c852d0732 0x179416f906321ea 0x2f7c17a85f30646)) (q (w 0xb7e0b585f10e72 0x2b9425d86bf07e5 0x13f406c84ff0066 0x2aa424382df0606) (w 0xd345ef885d0aee 0x5ac19190f50df2 0x153c00242df8e72 0x1bec37c82df07a7))) (q (q (w 0xc8c0b5873921ea 0x13fe8798a1885bf 0x4d242ecd450a45 0x43ec09ac16b0e72) (w 0x3daa43bc16b0be2 0x21fc296852f1916 0x404439c87e310ee 0x16c417a906305be)) (q (w 0x17942f8813509fe 0x30b243bc16b0be6 0x419c60789d50a5a 0x410c43b8c110556) (w 0x17c42f285f309fe 0x21de09a82df02d6 0x21da572cff113a9 0x24044cd48779e02)))) (q (q (q (w 0xe6c54b89bd136e 0x1434585830b2086 0x38a4780906309fe 0x1e3c3fd887f1622) (w 0x18246088cb52036 0xb7c09a88770a56 0x17c42f285f305ea 0xaac55542df82d6)) (q (w 0x3d8c2d883130072 0x27b44d289d71eaa 0x17cc50989bf1452 0xb7c0b585f10bca) (w 0x187417a8f1c90ef 0x28047b185b10622 0x17cc4df89ed134a 0x21dc12a82df02d6))) (q (q (w 0x21de1cd861c85eb 0x5ac2f282f51451 0x1e3a17acf0105be 0x1bdc1c34901855a) (w 0x1bde17a87390756 0x2f2414c840f0ee9 0x7f40e185c912fa 0x1f3c43f88710fda)) (q (w 0xab42d88d71160a 0x269441683130072 0xbd439c834d0d46 0x17c4509897711f6) (w 0x275c2f28a29137e 0x4d40b585f31eaa 0x2f7c16f86f71402 0x392a09ac2f50e72)))))) (q (q (q (q (q (w 0x3b0434f416b88b2 0x26846ca89d285bf 0x277217aca031402 0x26ac51b8a431b2a) (w 0x28e46ca89de8d3f 0x214c6ca46f7935a 0x28a471689ec8e73 0x1dd651689bf1456)) (q (w 0x3f52416d0b11465 0x2aae398834d09ea 0x16e47d188711cb5 0x28143438b27148a) (w 0x1c6438e88a92176 0x38b44e14bdf8e62 0x408c09b8a45148e 0xaac5ef8beb1656))) (q (q (w 0x1cc452189db13e2 0x301c45c41379556 0x1e4c28685711d0e 0x22e639880851c62) (w 0x3cf44cd8d951381 0x2c1443f884b0ec6 0x31b454b4bdf8fc6 0x28e44ef83131b2a)) (q (w 0x2f7c2dc89c7135a 0x1bdc5154c2d8eea 0x3f746f089a28def 0x341a636c52f1b2a) (w 0x115c18786af1792 0x3f0c4d28f670d32 0x28b447d897719fe 0x206c4f04c6d98da)))) (q (q (q (w 0x28946f08a149037 0x1bdc40d8c6d1476 0x1fb42e982f50392 0x226444688711096) (w 0x406c4538b0510fe 0x304461681e9196a 0x214454c8de08def 0x28a45278a190d3e)) (q (w 0x22e409b86f714a2 0x1a1c45483990caa 0xee40198b270e32 0x1cc4555871d0776) (w 0x214454c87e88def 0x267c4e889eb1b2a 0x1bdc4fb89ed13de 0xee40198687164e))) (q (q (w 0x1cc438c871d0776 0x1bde45c81371556 0x1d9408083611821 0x1ed4275818d0a4a) (w 0x63642588551622 0x3f042dc82ab17bd 0x636297818d0d3e 0x6344f682ab0ee9)) (q (w 0x304454189e4831b 0x27544e88e2d1cae 0x27744f089b713ae 0x164c4e0418d831a) (w 0x289450a89d913de 0xd22c9c9a7146e 0x277c4fa87758556 0x164c0c68a2b135a))))) (q (q (q (q (w 0x19541438d0d033a 0x2cac1dc90230e36 0x3264019830b0672 0x156c27a857b0af2) (w 0x1cc404281370dee 0x1cc487688b91556 0x6362168e2a826f 0x13d634886930065)) (q (w 0x8b6042822d21ad 0x28c2349c625156d 0x22aa37bc9b31772 0x1fa627684e90176) (w 0x26d2555c57918fd 0x22c0c64bdf9e4a 0xd8473c8358831b 0x31b611583ad185b))) (q (q (w 0x26bc4f0885f1415 0x15cc7274c7f9476 0x277a6a2c08b02f6 0x327c8459065124a) (w 0x3ffc72e8c7f117a 0x3bc48278ec32022 0xcc1168c6d18ff 0x214284818d0bb2)) (q (w 0x1a3c63f4e4b81b6 0x15bc019891918da 0x2142fd8e4b0a02 0xce4185820302ee) (w 0x14343a48d450dca 0x6e481e8fe89233 0x393c1ee8e2498ff 0x3d5c1118501172e)))) (q (q (q (w 0x21401981dd0336 0x15bc0c641dd9a8a 0x24642fd8c7f03ba 0x1b9419c81770406) (w 0x1b520c6c50d0e92 0xf940bf8559091a 0x14242d685a5096e 0x22c2b784d901b6)) (q (w 0x1b3409f8b8481b7 0x5642d385ad09be 0x80c2868509180e 0x3dd209fc1350e92) (w 0x6ec69a819b042a 0x24b41cd861d0e26 0x1b74714880909d6 0x32d443f88c9114e))) (q (q (w 0x214686822d2036 0x26da0cdcc110066 0x2b3449689dd1b22 0x1fec43f84eb1c52) (w 0x89465a901b0dba 0x6740dc806b08c6 0xcc6368c110336 0x10bc09f855b0ae6)) (q (w 0x1794831904f01b6 0xc2c19c818d026a 0x80c3a481770dca 0x36e09b80850a1a) (w 0x31641268bc70685 0x2bbc4d6413f9822 0x19a47e49043138e 0x28a20c6d0631f96)))))))) (q (q (q (q (q (q (q (w 0x10cc4d0419b89fe 0x4fe827813f06d2 0x71457b884d01bd 0x26dc62c855f181a) (w 0x276c4eb89d513a2 0x37e8088417133a 0x418c326818d0e11 0x3d8c63b418d8336)) (q (w 0x1f443f489a51426 0x157c0c688cb109e 0x66c06f813f21a6 0x1e9418590632022) (w 0x4dc042834d0dca 0x1d1c06d8135082e 0xc3c63b40df8eb2 0x1fa44d28a131ec6))) (q (q (w 0x232c42787d11f82 0x173c831855f031a 0x105c09b808521a6 0x1d6480880db026a) (w 0x6e66568524831b 0x404868855f2092 0x66467c836106c6 0x36e44c485df075e)) (q (w 0x6340cd85e516de 0x37c27b8417010a 0x4d4827813720c6 0x6363ac901101b6) (w 0x270c0cdc39b1c25 0x4fc7f289bb1372 0x4dc8318417031a 0x404406d8135209e)))) (q (q (q (w 0x40c4752413f8eb2 0x157c606884d109e 0x26744ed89d713aa 0x4fc4b3892b11d6) (w 0x4dc83184172022 0x36c09a8759209e 0x6368018a00827f 0x6320eed0011385)) (q (w 0xc8c0f98c59049a 0x1d6406d8137027e 0x27f206fc0df09f2 0x28cc52089b50eea) (w 0xaac57e413f949a 0x8962af883e8447 0x3d540d489c91382 0x275411289e6845b))) (q (q (w 0xd0e4f089d913ae 0x1c247a7862118e9 0x157c29788390d6e 0x2ae427b88d687bb) (w 0x197c50e43e5810a 0x14bc41c870907ba 0x148c22983e50abe 0x1fa44258aed0f6a)) (q (w 0xf762af852f0672 0x93450d864d0865 0x268c4de831316ca 0x2a6443390730b2a) (w 0x212c4288af715da 0x193450d44338fd2 0x157c1ee843289ef 0x37c1a180db0a5e))))) (q (q (q (q (w 0x1aca1eec085026e 0x197c17988191b6a 0xce41f28a3721fa 0x158c0b990011382) (w 0x219c2c485910aca 0x214457b8ac7171e 0x24fc47f8bb91096 0x285451d84cb12f6)) (q (w 0x322c7ac8a388867 0x10cc29684170e7a 0xf7451d89a7142a 0x4dc06f834301b6) (w 0x16cc5f486aa87bb 0x2bac51488d5045a 0x1be41568a2b0c42 0x419c39e8a011916))) (q (q (w 0x28b485b852d082e 0x8b44068914845b 0x8b685b8f671426 0x34845008b590bb9) (w 0x1f042918453157a 0x289485b891510ce 0x105c39e8c8a8867 0x197c51484330a5a)) (q (w 0x28b4116865520c2 0x37c1a180db07ba 0x418a116c085026e 0xf7609b873d11aa) (w 0x16241ee8ca31d65 0x20b45118a650996 0x26d46ca8af710ce 0x28cc06f83431482)))) (q (q (q (w 0x1ada1eec137045a 0x295c331877f1032 0x265c4ad891b07ba 0x5cc2c485610aba) (w 0x288c53284cb0b22 0x29046ca8af710ce 0x20b451980df0686 0x10ce09b822d136a)) (q (w 0x1d340718d7d11e1 0x206421f8a11083e 0x3f6c7f98d4b190e 0x246c0c286ab048e) (w 0x2994265899712b6 0x20cc5c788551446 0x5cc5198d9510a2 0x38c1ee8a5681c7))) (q (q (w 0x132c41685910866 0x2bdc4338a2314ca 0xd0c52089b51b2a 0x8b4519808501be) (w 0x303c7cd40e3826e 0x212c3a78b050c42 0x289c53c84ef0b62 0x4dc06f85cf1f5a)) (q (w 0x289c4ed89a90176 0xf9209bc0db01c6 0x290c0ee822d8672 0x289c50b89db026e) (w 0x36e06d80e31352 0x29e4071c62f1d75 0x292c52389db1386 0x3c043a38749082e)))))) (q (q (q (q (q (w 0x14ca09bc0db1b82 0x1c621a1c5150652 0x104407143dd8ae2 0x3fe43a48a4281c7) (w 0x36c28a81371b9a 0xd0c5ba8934826f 0xd0e06d80850652 0x1e6c3a487471f59)) (q (w 0x4dc2e78dc11e02 0x17ec557413781b6 0xf9606d85cf0676 0x15fc20b8ff120a5) (w 0x328c51144338b9e 0x10ca27fca6514d6 0x401c27f8cd10556 0x14542e783e5188e))) (q (q (w 0x4dc2bf84170686 0xf9606d8f010f36 0x28dc52b855f1071 0x105c06d8ff9200e) (w 0x247a280c1370afe 0x148c38484050cca 0x357c72c8c6f17ae 0x2c8c2748e971bfa)) (q (w 0x213c16987c115da 0x1654434886710ca 0xb541248cea8a67 0x2bb42758867117a) (w 0x215457b884f0352 0x3f74155830d1096 0x243c4a789f71392 0x105c863853314c6)))) (q (q (q (w 0x13da299c57f218a 0xaac45b8bcd15da 0x28844f589ff0bae 0x14cc50e89d5137a) (w 0x15fc8628185049a 0x19320c2c57f2166 0x3ffc45b8a2b15da 0xc3415585d7179a)) (q (w 0x275c4df8a3113da 0x6145168a25216e 0x13fc51941858afe 0xf94280818509ef) (w 0x214780879b082e 0x4dc2bf834301b6 0x26dc71689de830b 0x426c1e2803287cb))) (q (q (w 0x273a1e2c71d009e 0x297c4f38a65179a 0x288c40289ce8a03 0x297c5328a4d136a) (w 0x146c6b745339466 0xce42f68e408abb 0x1fa619e88d68b4f 0x404a402c33911ad)) (q (w 0x6de81d81b700d6 0x273a404cd7f0b99 0x17dc532889f089e 0x203619c8cde889f) (w 0x304c0b8836f19b1 0x2bb443388bd0b16 0x36544258af7109e 0x24564a7890f0abe))))) (q (q (q (q (w 0x3cfc4068a1d1476 0x15fc4d784a914c6 0x246619c8a2d14ca 0x2c14155834313ed) (w 0x212c7fc8a510b62 0x28ec29782bd1fba 0x24b619e8cdf145a 0x282c607891514c5)) (q (w 0x2c443a789010c42 0x28ec2088d950a5e 0x17dc5288a1d0b62 0x26bc48c80bb0bda) (w 0x24565168a65125a 0x21248cc52f1755 0x212496c42b17fa 0xca619480d716d6))) (q (q (w 0x15f24c4c3e30831 0x166c0ae8f4b0f36 0xcc0e8828e82bb 0xf640bc83e91e6e) (w 0x142421685d907c6 0x3f4061898902ba 0x1b943738ee501f6 0x231428a8ff9126a)) (q (w 0x3ce47788c4a8187 0x319c5858a4714c6 0x3a74756818514ca 0x3ee5168a3b0caa) (w 0x298c7788bad148d 0x2a3c52c8c671616 0x61420c82e50276 0x3ec2f181950332)))) (q (q (q (w 0x104406180d50a0a 0x21428a88c5143a 0x2d4400140c3945a 0x30a07dc5eb0856) (w 0x1c9437040c38676 0xaac0d48bee82bb 0x16cc5c58a3a830b 0x2bfc1a7428f94b2)) (q (w 0x334c055802487c7 0x10663fe8a9687d3 0x3ca43988915148d 0x5dc7734505989e) (w 0xcec58580d703e6 0x30c28282bd0a3a 0x15f619d8c988a0b 0x369c6f283d116ed))) (q (q (w 0x36047fb80d70b3a 0x30c2be850513c2 0x282a1e8c33b0a3a 0x44a282c8211ace) (w 0x17661af859b9d52 0xe2c28281d106ee 0x16c42af8d671dd2 0x2c2c3ff8a63148e)) (q (w 0xf444fb80c314a2 0x326453289e1041e 0x385a107c33b0a3a 0x3ae2282c1c5061a) (w 0x7d461581c308e6 0x1f3c3fd887f1192 0xdbc3f18473838a 0x272418681a91696))))))) (q (q (q (q (q (q (w 0xaac4a785b11fee 0xf444fb8c9914ca 0xcec28e80c314a2 0x1d245238531041e) (w 0x28ec6e0873d14c6 0xf462988c4a841f 0x291a370c5fb0dd1 0x287415e8c67218e)) (q (w 0x28b45318537041e 0x1ff619f8a651476 0x2724386830d0831 0x299451d89150abe) (w 0x1ff44f081370556 0x27dc061820f14a2 0xd8c7fe8c128833 0x29443a4818107de))) (q (q (w 0x298c51680c31476 0x2fc27649898676 0x26242198a46817f 0x30c516820f14a2) (w 0xaac20c839914ca 0x10663fe89f713c2 0x2fa3fecffd1e4d 0x1c3446588c9109e)) (q (w 0x1ff46338a470abe 0x106450582b30736 0x3744c5894f121e 0x28b4531853714a2) (w 0x27dc53280c31476 0x18ec64887c48833 0x245442782b9168a 0x3e2c208805d03d2)))) (q (q (q (w 0x17ec7ee84330b62 0x14dc528898b121e 0x157c5168a1d14c6 0x5dc5238a651476) (w 0x106406b81f31416 0x15f4061820f0676 0x22f41628c1280bb 0x10447f8902b168a)) (q (w 0x83c50e8a510b62 0x28ec5168a630a6e 0x17482389e10186 0x30c1078f4480bb) (w 0x17628a805d0e7a 0x1bea061c27f04ad 0x8ca107c38d0662 0x96c03642339176))) (q (q (w 0x12341f783ed0272 0xdf465b86fb058b 0x142c5b943318756 0x38041498b328833) (w 0x15f62a08bb88867 0x30e1fa80c307dd 0x1f164d4855f134d 0x423fec7310699)) (q (w 0x1c6438e86910776 0x42348c7311656 0x2d4a45dcbeb2066 0x415c51b498982fe) (w 0x1f146df4aaf9382 0x26ba3e2c9a31352 0x3acc5a74ab980ba 0x1f163e289b495fb))))) (q (q (q (q (w 0x2c8e39b8af321b9 0x1422599cc5117c9 0x19aa5a7c4270a26 0x1a2c119466b8b72) (w 0x12562d884948467 0x4322070c31101c1 0x132c5314b518afe 0x1c9438d4b539496)) (q (w 0x28a402f8a4296e7 0x2ada5bbca1914aa 0xb625c2c6250cb2 0x2fa5c5c2b1016a) (w 0x159473440bf95ee 0x5d60a281749757 0x2eb62b980d51699 0x36641f8828d0065))) (q (q (w 0x2c3454f817f0972 0x1b6431e86491602 0xa9c27085f5005e 0xedc18f83ec961b) (w 0x15e42bd8e22978f 0x157c6338a048af7 0x14942ad88e31422 0x46c276884b0f6a)) (q (w 0x18e45048e81024a 0x25bc37986ef176a 0x2ed629b82bd11e6 0x2d2402185eb1ba9) (w 0x69c6e84bfd8a22 0x9b43bf4c078c66 0x2b24715426d894a 0x2b2645c8a0c894b)))) (q (q (q (w 0x312e0c0832107e5 0x283a628c8bd0bad 0x409c28e8ee91616 0x2fb45a24c598676) (w 0x3ba429b811f1926 0x104428a8b0b141e 0x16c419d8c5913fe 0x3bf42bd4c599406)) (q (w 0x156c38d852308a6 0x28243da88e30cf6 0x13a431086271096 0x27fc2088a070d6e) (w 0x4d450785370e5a 0x28222bdca031402 0x280435b86230f72 0x14bc5648a0491c7))) (q (q (w 0x27fc2bd8a0b11c6 0x15ee5018a01140e 0x82471c51d2199 0x2a645b289bb0672) (w 0x274c47182f510a2 0x281409a8a0b1a86 0x15ec56487b91412 0x33742148bf48043)) (q (w 0x14443988b210ffa 0x862bd8021141e 0x845008c59140d 0x40c45d5810e85eb) (w 0x372c43687af0a4a 0x232446788630f82 0x10a62af852f1196 0x3a942bdcc11206d)))))) (q (q (q (q (q (w 0x21a445e8c91176a 0x1e0c09a8863141e 0x344c13782791e56 0x23cc4b789330852) (w 0x14bc2af8a070b62 0x13b2137c2eb140a 0x15ec4e944299096 0x32c29088f08af7)) (q (w 0x415409a90a31e56 0x232c42587ed141e 0x2c1436e85370a72 0x30442bd80bb114e) (w 0x16c44b7893313a6 0x9bc63382eb140e 0x284417a8a011342 0x3ba2137ca030042))) (q (q (w 0x274c507818d0b46 0x6362868c671616 0x6342bdc51702ed 0xbd40108a070646) (w 0x40a20c6c26f13d2 0x13a23d7cb0b1222 0x23ce465884f031e 0x2fb23d7c5110f5d)) (q (w 0x6743a38e49165e 0x10446cd8b451416 0x16c419187af13fe 0x9bc4f482f5140e) (w 0x28142af8a010a5e 0x280c0108a11031a 0x14bc2af8d9a8043 0x283c29b8a02831b)))) (q (q (q (w 0x281409b85171d46 0x9bc2f5813684df 0x9be5028c670042 0x9be137852f1405) (w 0x283a17acc970041 0x9bc50047af8c12 0x24ce2f585dc84df 0x2ec137884f1911)) (q (w 0x842f28ae713a6 0x9bc6444a079402 0xc4c40e4ac99402 0x282433c8e4d1376) (w 0x2b244288a990d72 0x4d450788b50c42 0x274c05d8747140a 0x280401085e515ce))) (q (q (w 0x26844ff8a07117a 0xbd428885150a1a 0x42ac6518a0e85eb 0xbd45058a0104de) (w 0x12a45e58a0e916b 0x26ec4278339117a 0x274c05d8aef1912 0x280413789ff116a)) (q (w 0x22d66c389a105ea 0x1d2424288050085 0x12162888dcf0856 0xbac17a8021116a) (w 0x3c0450748b59b0e 0x132c6ab89a11796 0x10442f689bb04de 0x213c45e883313fe))))) (q (q (q (q (w 0x282c2f58a0110a2 0x274e01088b505ea 0x274c5028ca30f5d 0x13a44288a992116) (w 0x104417a8a0b04de 0x8445a85eb13fe 0xca44d047af9402 0x13a442888331aae)) (q (w 0x9bc01084110996 0x282c3d789e91402 0x146c0bb426f85ea 0x22d6191898482ef) (w 0x27fc502826f1375 0x27a40588021045a 0x17ac620426f8f5e 0x268639d88de930b))) (q (q (w 0x9bc4ddc5111309 0x8601087af13d2 0x1c72137c74911bd 0x2cda3d7d0bb17d6) (w 0x129a4e9c1810e96 0xa9c72686d30e96 0x19cc56e49e98bd2 0x28160108a0c93ff)) (q (w 0x23b21bac3750601 0x1732476cb5b0ce6 0x281e3b988190356 0x44a151c2a318e1) (w 0x7cc53e8a0982be 0x2b2609683170756 0xfb40bf82a500d9 0x2b763a5838907de)))) (q (q (q (w 0xc4459bc6271359 0xc444d94b5ba1c6 0x23625adcb5b139a 0x6c60358ee10362) (w 0x2cbc73b84f915c1 0x6c63a387810362 0x26cc18989e52106 0x31f41858ef1139a)) (q (w 0x6c477844f996b6 0xc4c82690830616 0x31f427c8b3721c6 0x1d1c61841b196b6) (w 0x23667578d2e89f3 0x2b861d983b50065 0x6c477884792105 0x11e63138a1a8363))) (q (q (w 0x2cb25adc6271455 0x33025dac2f506ee 0x189c5224bcb8a32 0x189c31d883c97db) (w 0x310634286d297eb 0x212243c48709c5 0x93401044e394da 0x31663ac894494db)) (q (w 0x3152636c627149d 0xda41568bbf0a62 0x1bb462c81b121c6 0x1b4444086a08363) (w 0x316639a8f7298ab 0x2514496c5e71259 0x178641485e098eb 0x2cda63acc7508f1))))))))) (q (q (q (q (q (q (q (q (w 0x37a63bd0e32002 0x31d421883291a66 0x37e3769083128a 0xca5ffcbff0109) (w 0x417263ac56f0ae6 0x5ec3a586c109be 0x1c662ba87188d83 0x1bb484185e50e5d)) (q (w 0x2b9c826472f928a 0x1bb484185e50362 0x12ac3fc41b1928a 0xbd21e2c72d078a) (w 0x1cbc5f683c50362 0x1794310872d0d9e 0x6c64a286ed2106 0x251217acd332099))) (q (q (w 0xf16376908320ea 0x21a44278d9516b5 0x2fb43768bbf123a 0x251484182f5166e) (w 0x420a17ac6ed12ba 0xbd437586ed0a2a 0x188436784bd078a 0x6c44a290830bca)) (q (w 0x420c4a287470dda 0x1d1c80441b18dda 0x1bb484189450bca 0x1d942e184f085eb) (w 0xaac5ad80bb0a6e 0x413406f8c7d061e 0x420c4a285e515ce 0xf163f8884f0dda)))) (q (q (q (w 0xe845fa8e7116b5 0x232c384870b0ace 0xbd459b83c5117a 0x18e45df8ae7209a) (w 0x50432a90830bca 0x6c4340895d0d0a 0x1bb406f8c7d128a 0xaac02883a881bf)) (q (w 0x408c55586de8363 0x2a646188edc85eb 0x334c05584f110a2 0x409c19d900f126a) (w 0x136462c43a98822 0x12ae06f8c6c878b 0x31c229ec53d1a39 0x1a063a582a709c2))) (q (q (w 0x393462a828d07e5 0x2dd404246df854e 0x1d1c17a46eb863e 0x1bb44a2908305eb) (w 0x168c1d48c768e5f 0x2c5c6338479209a 0x2efc2af853717da 0x156c397895d16b6)) (q (w 0x1bb4841874701be 0x34dc350472f928a 0x2dec28b8b170d9e 0x400423c85f109c2) (w 0x1d1c3108b370086 0x420c5ad80df128a 0x11e23fcd0e30dda 0x25143a390270752))))) (q (q (q (q (w 0x2d6c06f8bbf0a6e 0x168a1d4c6ed2106 0xea43fc8ae79e52 0x41343769083128a) (w 0x195425e8e9a8753 0x1b7c72686d902da 0x1d1c2f98339054e 0xb1c48646df8e0a)) (q (w 0x3134465884f114e 0x2fa3fcc5370e12 0x21a4433884f1b2a 0x261c25e8537123a) (w 0x195433486cf1296 0x32d45b486210ff2 0x2d6c39789450e8e 0x1bb484180df177e))) (q (q (w 0x32ec23c40bf8956 0x1b7c87180bf0be2 0x188438283a917da 0x14dc3978cb5128a) (w 0x1bb484180df177e 0x251205fd04d16b6 0x420c05f895d05ea 0x420c63380bf8dda)) (q (w 0x7c22f43a98dda 0x162441b90e3097e 0x219c69e87f70a46 0x2bdc42787b51066) (w 0x30346e9884b10a2 0x12ac5b486390822 0x14dc39789450e8e 0x420c05f8b5b177e)))) (q (q (q (w 0x18ec1d48bed0dda 0x251205fc627130e 0xea6376908317c2 0x2fe1d480bf08f1) (w 0x22ea1d4c1a9163d 0x11e63968f511556 0x2892180c3ab0601 0x217a255c9a70176)) (q (w 0x26b44ef89c70626 0x268a25fca391456 0x28544ea8a1310be 0x26fc42f899a8dbf) (w 0x2742397c9b71382 0x1fe67f2899d0622 0x240245dc2ab19f5 0x16c420889019626))) (q (q (w 0x229a589c0bb12bb 0x5ec0194b37996a 0x2da61468f1296b7 0x229c7a382ab13e9) (w 0x14dc72f4b75993e 0x3f6c52085b1177f 0x27825f6ca6b14ae 0x2fd651d8ab91b2a)) (q (w 0x328a54bcaa1152d 0x14c47b74aa18a6e 0x1aa46b485e298ab 0x67456d4c598caa) (w 0x304003901c98db 0xe3406182e0800f 0x30e1b188a48183 0x39d2638c50d1775)))))) (q (q (q (q (q (w 0x144437788bd109e 0x291c317850d18e2 0x243c66c4c778a1a 0x2eac2af8595129e) (w 0x273c7108a6498fb 0x1bcc377824b18fa 0x20cc43388bd0f8a 0x214457b884f15da)) (q (w 0x430a63ec4e91096 0x26947b389bf12b2 0x24087495998fa 0x1eac41b8d8908be) (w 0x1a9412587730e22 0x1bcc3778c6f0926 0x149429185891756 0x1ed443388bd1922))) (q (q (w 0x212c57b884f15da 0x288c50989a309d2 0x287485a88f712e6 0x32004c959126e) (w 0x117c2e388410b6e 0x302c1fc8c51193e 0x148c229848f0c42 0x304c45b8aed0f6a)) (q (w 0xb941b18389033a 0x275405580af114a 0x31444278d95121a 0x12f447b89370806) (w 0x43e2c484c30992 0x284c50e8ca10011 0xbac6d0810e8013 0xb9605580c2821f)))) (q (q (q (w 0x365448686f313aa 0x21a4433884f05a6 0x284c4d18009021e 0x154c50e90b51446) (w 0xb4c2eb40098dda 0x132c48e8867021f 0x244ac8fdb07f3 0x14542868c7118ee)) (q (w 0x1044516448f8a22 0x244ac848f0aa7 0x14542868c7118ee 0x1bb481640098a22) (w 0x242888a150a1a 0x123e20889488013 0x2952009c73b0025 0x195c52e47119fc2))) (q (q (w 0x3c3a3d5ca5514c6 0x3dec5de88a58a22 0x24e42eb88bd193e 0x295c4e288b9146e) (w 0x1eac78b85f70cae 0x22944ef491d8bd6 0x175c45e8c9f1866 0x293c2fb89c71472)) (q (w 0x297c45c89390bd6 0x17ac3d58f17123a 0xedc71d491d9de2 0x2994628c655177b) (w 0x31be48e85eb1e2e 0x8472888a513c1 0x294463789f71c7a 0x3bc448e8a651392))))) (q (q (q (q (w 0x17ac2fb8f170f56 0x31e4516491d8caa 0x38f401082b31de2 0x299452c85b90caa) (w 0x294448e8a1d1e2e 0x3c5c5328c5113ee 0x286432b8a1a98a3 0x295c45c8b7698df)) (q (w 0x17c4824b77996a 0x2ddc1c088b91272 0x31bc3d58f17196a 0x295a02fc91d18a2) (w 0x15843ef43818702 0x24166f08a328fbf 0x14dc2744b7794ca 0x21e45888a331fb6))) (q (q (w 0x24745208a2316ee 0x154e2a9894896ef 0x22fc37785371459 0x287451d85531532) (w 0x3bc448e8b770cb2 0xfdc3ef84248aa7 0x355c6bc85951f32 0x2304418886d087a)) (q (w 0x132c2988c63117a 0xc4c74647df8072 0x32546928bea96ef 0x2ddc4ed4c518e62) (w 0x17c32a8c5096ef 0x246451845538aa6 0x28847a088b91496 0x24742a98a3f0d96)))) (q (q (q (w 0x303451545539de2 0x2ab437788bd109e 0x157c6214c6f9172 0x2912621c5310dde) (w 0x31bc52f8c4318ce 0x310e52c8a391436 0x28aa637c5371455 0x310c4ef8c6f01c6)) (q (w 0x271c52c8a391436 0x17b448e855314ba 0x28ca02fc05f1de2 0x288c5208de31232) (w 0xe042d986230bd6 0x418a071ca5f14ca 0x38c3df850d0ffe 0x29941c085eb0bda))) (q (q (w 0x3041da8faa81c7 0x351c5f545539672 0x24762978fdc8f7f 0x2dcc65283b917d5) (w 0x38c02f86551673 0x310e45c8d4281c7 0x37d2637c05d20e5 0xdf43728cc50a36)) (q (w 0x26b402f833b181e 0x19644e38a1b2002 0x17b42f5906118de 0x3cc263bc0e31e2e) (w 0x38c32c8f170bda 0x31f439e8c7698fb 0x17b402f82bd18de 0x38c8308f170bd6))))))) (q (q (q (q (q (q (w 0x37439e8dd298ef 0x38c02e865900be 0x371429c87c698fb 0x18ac314828f185e) (w 0x31e401c8411105e 0x28ec4e48a1d0fc6 0x16cc487898b1572 0x3c5c2f585ed0cb2)) (q (w 0x2f9a147c0e320c2 0x7dc4fa819d071a 0x3c1462c81bb0622 0x1aa4352841d18f2) (w 0x1f3c417843f0876 0x104402f8a590caa 0x286c63e89ad0072 0x3c5c2f689c70bd6))) (q (q (w 0x14d43bb46a581c6 0x2bc3aa84e90172 0x301c27785b50b6e 0x1a945ab8af70fc6) (w 0x271c50d89ad0822 0x252c48589871472 0x37b463e828f14b2 0x3c5c2f585ed18ee)) (q (w 0xa3e07190610e0a 0x27d4352c31d2195 0x37b412a80210566 0x271c36d805f2002) (w 0x3c5c2f58a1b0bda 0x27da354c0e30e0a 0x17ac83886590d4a 0x8415986db1e2e)))) (q (q (q (w 0x1c1463b8ded04aa 0x38c830828f00be 0x17c35489ac80bf 0x38c830828f18fa) (w 0x28ec32c8a3880bf 0x80c2428fec81c7 0x271c85c82ab20c2 0xc2c19d8ded13ea)) (q (w 0x12a48558ad111aa 0x3c5c382805f0e7a 0x328a147c0e30cb2 0x297483086a59f72) (w 0x41c42bf8659051e 0x1f1e1978b988d53 0x28e2354c6a900be 0x37b405d80df2182))) (q (q (w 0x1c1485c90610d52 0x3c5c32c828f14ba 0x196419c89c681bf 0x37c522805f1c86) (w 0x143452246a98cb2 0x4152485c65901be 0x1bbc0d488bd0fe2 0x1ba41918ef113ea)) (q (w 0x297402f87491216 0x37c52290b9051e 0x37b435490610cb2 0x14dc51c46a98e0a) (w 0x19641478a5d0d52 0x37c5228b1b20c2 0x1a9206fc05f0cb2 0x19546a79071200a))))) (q (q (q (q (w 0xa3c52e8f1700be 0x37e830865901be 0x22fc5ec8203148d 0x3bc402f85c51532) (w 0x104452c85b30dda 0x17478b8bfd20e2 0x1b9a147d06101be 0x3c5c47c800900be)) (q (w 0x2f42352c3230e0a 0x1bb435290891de2 0x1c141478ded0176 0x1a9683080df1572) (w 0x4304486860310a5 0x1a944fb82ab01c6 0xa3c6f680bb14b2 0x418406f8ab90e0a))) (q (q (w 0x298c02f8ad481c7 0x405a147c0df01c6 0x25a402e82b32156 0x9546378dec8c07) (w 0xa3c4fb86031416 0x38c531805f20c2 0x1954001870501be 0x37b2147cf1700be)) (q (w 0x378c14789152156 0x298c382805f12d2 0x2bd206fc0df01c6 0x299402f80e3865e) (w 0x217c516428f81be 0x28ec55c8e3d0042 0x278455c89f7061e 0xa3c32a8b3914c6)))) (q (q (q (w 0x29945de80df14ca 0x3d22147c0df0caa 0x2142ed85dd085a 0x14c432b8a368c07) (w 0x38f2352c939155a 0xa3c06f83810caa 0x304459b88bc8d53 0x1aa40718bbd1df6)) (q (w 0x22e4352805f0caa 0x1a9614780df0702 0xe043528b390f55 0xe0614780df0caa) (w 0x3a4406884fb0bc1 0x5743928ca516e6 0x37c57a8ef482bb 0xc721805f0952))) (q (q (w 0x13ee1c0805f0caa 0x27f44f38aef139d 0x22e451189b51466 0x121419c832f01be) (w 0x13ec19d805f0646 0x1f7c5bb45e18702 0x1a94492899c8d4b 0x1b7c25f865d0cb6)) (q (w 0x38f482780210e5e 0x1954299901102ba 0xc2c2e7828f01be 0xc8c2428339065e) (w 0xe0427d833b00be 0xaac28040df8bc2 0x1bbc29b8a4082bb 0xa3e52f8a650c4a)))))) (q (q (q (q (q (w 0x19c2ac8ecd0b51 0xfbc69d827f00d6 0xce40ae427f87ea 0x2c437289e713fa) (w 0x29ac39d850d18ce 0x238c4da415d851e 0x21e45888bb9051f 0x12fe4e78c330703)) (q (w 0xc7439e88e30aa5 0x17ac52b84bf13ce 0x299431189191446 0x29344168a410b66) (w 0x17b42fb9020897f 0x3c2c12a802089f7 0x288c2f58a571e86 0x273c25f891913fa))) (q (q (w 0x29044a68a6b09f6 0x16cc5328623149a 0x29aa25fca5f02ba 0x13ee5268a651cb2) (w 0x42ac4f3838116c9 0x4054511823b139e 0x297c53280df149a 0x12fc27d8a4d105a)) (q (w 0x60a0aeca5f02ba 0xfb41fa815b16fa 0xe0639e832f071a 0x288a0aec15d1465) (w 0x2f9452644bf920a 0x144447a44fb94ca 0x293451989191446 0x299452085b30c46)))) (q (q (q (w 0x327c25f8fd714be 0x297c532815d117a 0x1ffc28b8fda897f 0x29042b08d6c8a03) (w 0x256c5198d310256 0x16cc31189971236 0x842808a4d14d6 0x39944a8819d1726)) (q (w 0x299406f84bf14d6 0x22dc45e8c9f14be 0x2ec445e44bf82ba 0x279c52f8a6502ba) (w 0x3fdc4da4501897e 0x213c5198a411b2a 0x12fc4f3815d117a 0x140628089cf149a))) (q (q (w 0x37c28084fb1445 0x18940ae88bf171e 0x13ee52f8a6514d6 0x273a280c0ff13cd) (w 0x279c64f8b651e52 0x22f42808a2314ca 0x13ec52f84bf02ba 0x14065b289ce89f7)) (q (w 0x279c0ae80ff1179 0x8ec2804533897e 0x279c27d85331446 0x57445e8c9f097e) (w 0xca0aeca6514be 0x8ee1ac83bf077a 0x29945bd8ecd162d 0x273c7288fdf0c42))))) (q (q (q (q (w 0x5721dec02113fa 0xef453581350c12 0x4d4009815c877b 0x29ac15e8ed8897f) (w 0x28cc20e8aca89f7 0xcfc25f84fb159e 0x27f44e785cf077a 0x2b7a1dec9b50086)) (q (w 0xef44f344bf8a2e 0x145c4cc9005116a 0x13ea1dec26f14ae 0x295c4e78a6b1fbe) (w 0x13ee4fe8a6504de 0x5fc0f98a091d69 0xd8c1b4827f0042 0x28cc52085370dea))) (q (q (w 0x18bc54c8323117e 0x1824535844f09f6 0x574532826f0a2e 0x9fe15e83bd0be2) (w 0x279a0b0c1610225 0x1d2428b827f1642 0xef60bd905c84ff 0x288c5198aa11481)) (q (w 0x1824535444f84fe 0x113e351815d089e 0x27f2061c0c30de5 0x21c47e984fb9836) (w 0x418c0d485b115b6 0x1d1413f89cf1fb6 0x279c2278a6514ae 0x1d1428687a518ce)))) (q (q (q (w 0x279a13fc44f14ca 0x13cc05580bb0186 0x31b2061caf705a6 0x214452b8b2f1532) (w 0x256427487471b06 0x28cc5268a231482 0xc8c13f8d3114d6 0x22f462d8020889f)) (q (w 0x13cc064884f03e6 0xc8c18980bb01de 0x140422789e68a03 0x26d401c80c30f42) (w 0x29ac51989cf1446 0x30e7ed827f1a62 0x113e13f8d3109ed 0x295c7b085b11769))) (q (q (w 0xcbc51187471b06 0x28cc13f89e7089e 0xaac7f3444f8186 0x30c4fe844f057a) (w 0x2be46ab40c384fe 0x20b42658fdb181a 0x28cc061813514ca 0x9fc52689cf136a)) (q (w 0x113e78080c39446 0x11dc124830d1b25 0x34cc54c88bd13ce 0x303427f8851109e) (w 0x246c4ad832913fa 0x29ac51180c3132e 0x9fc2278d311fb6 0xd8c5964477939e)))))))) (q (q (q (q (q (q (w 0x213c19a88bd0de6 0x16c465d8c0d13ce 0x288c061847714ae 0x9fc2278d3114d6) (w 0x1d1c2fd40c3939e 0x30e0618a32889f 0x22dc23bccf71481 0xaec01044f78c5e)) (q (w 0x6844138b930ea2 0x128c5a08423033a 0x175466b840b193e 0x2b1c5828e5f117a) (w 0x13dc519882d129a 0x10c448d895b060a 0x29ac3178a570b62 0x2f84532851111ea))) (q (q (w 0x5c42b08154860b 0x29c05282b7074e 0x1d4440b875f0576 0x2d04413882b0342) (w 0x23041fb8c9f0846 0x34c42eb8e5f117a 0x265c48d895b1482 0x198c53585b1149a)) (q (w 0x273c2ea8cd70946 0x3c8c45e40a58b62 0x2f9c2eb819d014f 0x7144fe83df1482) (w 0x9fc52689cf0376 0x2f845328b2114ae 0x30c28888f514d6 0x21fc169847682ab)))) (q (q (q (w 0x295c2188155014a 0x26d45328a6b0c5e 0x144447a8be1060a 0x273c13f8a4d0186) (w 0x16c46988c04814b 0x299452b8a6b0c5e 0x30c28888f517c2 0x2ff2052c0a504fe)) (q (w 0x29606180a520fe 0x1d1c6d689851d15 0x9fc6e7842b0a22 0x175a0aac0c30bd6) (w 0xc8c09f40a7814e 0x299429d90270616 0x290452b81a9014e 0x1a9c3b1413f949a))) (q (q (w 0x6143e681f510fe 0x13ec15581c50fc6 0x295c2d881a913fa 0x20b44718994860b) (w 0x30c09f8a6b149a 0x279c0aa8a3304fe 0x41421d3c9cf014a 0xe9c87c83df8756)) (q (w 0x29ac09a8a65060a 0x2944f38155027e 0xc164e7827f0186 0x29ac1828313051d) (w 0x2944f380c3027e 0x2960aa827f139e 0x291a061cb291cb9 0x338209fca3b0abe))))) (q (q (q (q (w 0x365c6fa415595c2 0xe3439e8b3104ff 0x3acc0a98a36851f 0x4fe7d6813f0abe) (w 0x2bf42ff818f1195 0x298c52e8a3f14aa 0x3eb48038ef110b2 0x17ac147813f082e)) (q (w 0x462182c0a50f8e 0x69c1fe849b0146 0x13c429285231a96 0x2e3c56d881f0b76) (w 0x2fec453818f0f82 0x23244668c9f109e 0x1c4457e85b11196 0x27345318a3f14aa))) (q (q (w 0x28456040a3922e 0x117a08cce5f09e2 0x201c08c846b0816 0x9e4332814b14e6) (w 0x22f442787090e1a 0x18bc37788b715da 0x22dc3da81198a4a 0x260c4a386ef0cc2)) (q (w 0x54c3178a37120e 0x70c1028a8c874f 0x21fc4648bab0836 0x16c47c58c1910ce) (w 0x2ae451d8a511f12 0x253c487898b1392 0xc1430080a3074e 0x401c7d68417027e)))) (q (q (q (w 0x2943e385eb051e 0x3b4c37740a3865e 0x28a182c1530c5e 0x2b846fb40a39fae) (w 0x27640238a02874f 0x49407940479382 0x34c18141218242 0xae458240d383c2)) (q (w 0x128429143f78b6e 0x369a235c4230936 0x156223bc59d1c4e 0x3ac2250c06b00ce) (w 0x60487383f31bae 0x25ea251c29f0e96 0x13de1698c5b0a6e 0x1c6227dc5e91c99))) (q (q (w 0x13fe718867f1656 0x25da280c153132d 0x352465744f789ee 0x16d42e08d7d06aa) (w 0xda41568d71042e 0x18ec27b87b70f3e 0x28da299c6270c72 0xda47b48a291826)) (q (w 0x105c62d453b85a6 0xc2c12845d58dda 0x12ac05b82d71382 0x28941b482ad134e) (w 0x17946a68a3a8957 0x1e7c16984ab200a 0x353402e44ab8e92 0x1bd22f0d0050bca)))))) (q (q (q (w 0x243c4a785370a66 0x360c1698369145a 0x14ec25587491a9a 0x36dc7aa44ab85a6) (w 0xb5c56682bd11c2 0xce4299c369055a 0xb4c2f084ab0616 0xb4c2ea853b0f3e)) (q (w 0x14cc18989be8957 0x1d40884533934a 0x26e4187899a8a77 0x1ba22eac2bd0ff2) (w 0x1ccc27f45e18672 0x254c4898a7489ff 0x198e71880328c4b 0xf72352c737164e))) (w 0x1a92353c7370d16 0x1a962b88737210e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1080956278068961333),(1,130857454854345),(2,16980213949),(3,3501622658611193589859203467763243903359320085),(4,76775977105060879813378173),(6,15089733908562725355524),(7,1153060608600187061),(8,136903023509662),(9,1139547610694820027),(10,32644797429122588878479401),(13,188186834760201105790816354310),(15,99135717566478937183559705),(16,16711630906),(17,12544168813478042574885),(18,3136275286093304504340),(23,1085498367181136041),(24,1327255),(25,13825851550),(26,240187873819958729394325061657),(29,99141657449598617896943640),(30,145140366901257),(31,145140367032329),(33,11275534473),(34,13423018121),(35,8855274923878597517402),(39,1153061707843354831),(40,20737441842),(42,1008898684031033397),(44,15089778950057228369924),(45,139104127639741),(46,136905305038960),(47,1121528264315969647),(48,72846599242925462586622112),(49,6815701749346197538292087801585689),(50,17114603703),(54,13691617436),(60,972878135564640404),(61,14942214005766452543494),(62,2535581006037317224051904484605958),(63,15385070979222629425188),(64,855785096552456355),(65,1327263),(66,162),(67,8892371076208338976932),(71,1148557009375469758),(76,1071986469458370723),(77,1396215943801511943),(78,140754603065531),(79,140203907702971),(81,9372067517706553172136),(82,139654688211070),(83,4612194981816639905828),(84,15532383704339938705427),(88,16711950519),(91,93090424327064095132295193),(95,15704498285),(96,77380587588802642001068192),(97,1724947384008138837),(98,10470228117),(99,12080873621),(104,140754603008207),(105,8523323608043005337753),(109,136902620905624),(111,136905305702511),(112,107898658781167084682641433),(113,140204444549301),(114,33249260510078235318992904),(116,5192925807338940083696526493966421),(118,12550742100),(122,4612100382032457539620),(125,616563962446365230607137955890),(127,1896155089556021301),(130,39556270272407705249198692711207071965139292962820),(135,1878069771674329179),(140,31606389174760843256802044217106261296802651226116),(142,297102274976553760954261195456652486054482152874098692),(143,136905372663977),(144,10330451431642890444808),(149,20771479618803674140389415926234136580),(150,102816619602077),(154,16980582641),(155,136902620905568),(159,76776087785532471647395935),(162,210015244001311),(163,1148557009375445182),(164,633902378470289162919319347368),(167,623991299749885082857206480954),(169,69827377897575),(170,75264155594614860638650520),(171,855787295844081823),(174,1144051210657808510),(176,12819071131),(178,72846340961476386118508697),(179,1076482920313839767),(181,17780270328602092265278209970992627716),(186,14094609578827983323160),(187,136904298651801),(193,1008894837821505688),(194,486442639517196329),(198,38387564200849228696297545),(199,8539208914063286591853024137355333),(200,8892344074404938490016),(201,128451984121095870547787811),(205,38388006895682099278700597),(207,1342130966160039973),(210,180333329285137),(214,10773132750418941878306),(215,12148088997),(216,3615944677404438863897),(217,7527086826525925015688),(218,94569275629730),(219,5192893615759725761635405052289186),(220,1715923141249425434),(224,3383611),(225,1612358492499599401),(229,10846928735012546469922),(230,9445818456959310561487),(232,11476992165),(237,1148518522038804630),(238,67706044436820298564018201),(240,1040435979876753583),(241,819750800968704162),(242,1035923583082487970),(243,574473698879455158262861996185),(245,106394881037526130674597920),(248,1711436585125765173),(249,102816686727318),(255,57430913249739798144680103),(256,136904701305001),(257,16712007905),(258,1720444883556900943),(263,140754468380841),(264,110513066680473),(267,27984830499),(273,27808430049860820901593113),(274,4685981954812540526665),(276,1139539911093215405),(278,16711999657),(281,9408897950511454011578),(283,130307162087580),(285,927844889882189994),(286,4686036005155968368732),(288,1342132618984276011),(290,12101528036446701166600),(291,1657386792661942317),(292,208915598319661),(294,1144037462735388731),(295,229255355883570),(296,1153058409308160169),(297,851275448470241443),(298,139104932552885),(299,1080961229026295973),(300,1085496718383702182),(308,1914091971288031279),(309,1720444884227596335),(310,117572131562575955409108998),(311,136904701649097),(313,124828527693225132896780379),(314,1720571878760570927),(315,886454532439454422123831173156),(316,210015244501039),(317,1153024871250722991),(319,77380587588830132677607605),(322,140754603040999),(327,1139547611030356149),(331,1369121227842879528),(332,1369155862660497452),(333,1369155862660481064),(337,77380144848943669944098985),(340,1080961229026328744),(354,9445800440359764328632),(360,1153060608667295931),(361,3416445),(367,8855513644349353476263),(370,1121496924676399125),(376,1121528813467541688),(377,1612358493171146790),(378,17114800369),(379,140754200305848),(380,122608164495519),(383,11437553315291882373142),(384,102816686727334),(386,114857251058300662884212821),(387,1148554806459416726),(396,1121528809709158536),(402,7010587002960048496790),(404,136904701304985),(408,1153060605378625719),(416,107900798860221099312390203),(417,136902620930228),(419,3514697),(422,140754200232119),(423,1603340845535633449),(426,6369414459848786694579663816376346),(429,103366643802266),(430,995399983804268701),(442,1044962119492493478),(447,918837140468826260),(448,9335174020761698828440),(450,1139547610761928891),(451,1153060609002799291),(452,13691756725),(453,12147990681),(455,77380587593328784301293728),(457,1153060608666935469),(459,3992006271094770016178314993566865554625576964),(466,193137688850243785514731831302),(467,8301962678058911924377),(468,138665909085562366276973805576),(478,9445746387818185621663),(481,1148547110146531482),(482,9408924974859540881584),(484,1148531167496429742),(488,4686036005156035502171),(489,139103322218685),(490,8302034751047790485689),(494,140754603065569),(495,139104932552887),(497,1535786851125076009),(498,579410346246055599118494367794),(499,9408848385625510125724),(500,41376785366574509057493817764832780329),(507,27716444195),(508,4686036006804564697161),(509,13208985781440727531558),(511,210470662604424519479910858758),(512,15827747808692906000451),(516,195717969240100),(522,3099404326940413845573),(523,16913268829),(524,123708951306390),(525,12986944728738532925465),(529,1468216364308684866),(530,1468229558850871362),(532,226505570033684),(535,126457663258823),(537,38387564232380471254048809),(539,1657393389933035568),(544,1144052860462170342),(545,42540184240299690497366575717697265689),(546,17115291237433247915540746219387142148),(547,8560329705424172949700),(549,5030631862445380626379100524970136),(551,9482747978302466097320),(552,74960263815619088436625428),(554,9777116656828877504516),(565,104584111088182680569307202),(569,566250962322759596926608412179355490615302),(571,69520023853918551547330713),(572,140204444623035),(575,1663173),(578,75264487753128167343571096),(579,1008927826593300680),(583,1603340848153141321),(586,13578415989046484197455),(587,1657386792527847503),(588,15827743316089871400992),(590,172879228499638258845803380607088704225286),(592,16913244333),(593,72846082662024456281907353),(594,631417430304224523698681856158),(595,123159329726664),(596,139104932921528),(597,1878137942200246325),(598,127244054709397895025958953),(599,1040445327000658083),(601,129758144356522),(607,1121528813870391497),(610,11363464596172608577555),(614,12396644407632502292552),(615,14315177848892333588552),(616,12396716473473078771788),(617,127007083389097),(625,127558852591785),(626,1080978823360118984),(627,84627943571747291191779336),(629,3547445),(634,140203773485214),(635,1878069768050090001),(636,136905372377241),(637,9445818464107210006697),(639,140203907703009),(640,1143983032412987409),(642,10920936392637800587272),(661,139104395993275),(665,93093486900951081336397877),(669,10404369007379052978194),(670,1711436583984865309),(678,1947341606001797778061369811271684),(681,5192923328738520177935316545765528),(683,1144046262788374758),(686,140754200305817),(693,7748194934382456952470509958856710),(698,140202833862830),(699,1153060608667287756),(701,136904298799287),(702,12544348973407935045657),(706,4685968444563615367218),(707,1053952271551668296),(711,14462675240287337824262),(713,569512871077681241044713947172),(714,12987016787982040137801),(715,77379554494593662170136752),(716,8892389113150460780705),(717,846779545692635291),(718,100617462005913),(721,9187564039926034366633),(723,1153058409308496041),(733,1612349146650714147),(734,1117021365884412015),(746,819747501359177781),(747,1711436585461620827),(748,103366643761308),(752,1153058409375531177),(767,572019282264440900),(769,130857454854302),(771,208915598368813),(772,16980467937),(774,1121500773102297254),(777,1067482319874220235),(782,3615841094063320653862),(786,614041835974208503625103327248),(790,100617059377302),(800,132507057873052),(801,139104127639708),(805,138554573168874),(806,14094370921041806483550),(809,138554573168797),(816,4612172458870365184074),(817,140202833723566),(821,13355929156956256428111),(822,1612347497383387183),(827,562167573919715776909369589954830655422470),(831,132507192090782),(832,1085497267669508265),(834,132507192058014),(836,1148554810351870127),(840,140204444573918),(841,37783101322572609461379145),(844,195720250826797),(845,1603407919570575428),(847,102767181178422669022642261),(850,17114685665),(851,140203505017057),(859,486445390779555913),(860,1711436585058967637),(864,8892407127548030836895),(867,72846525401904322818277536),(869,138554169589859),(878,28991832114),(880,633900564601858813470036132008),(885,12282306713),(891,12544920960799798427701),(897,1139543212715376827),(903,1121519467350155433),(904,9372081028507380973679),(906,140203236507831),(912,140203907596463),(916,140204712927422),(924,29622261658783013325389849),(934,14351864145614343290884),(935,486442641530585108),(936,14499438098204019703812),(937,100065961246871),(938,14647012050793696116740),(939,209463877877798),(940,16712081577),(941,14942159955973048942596),(942,14794631044877875544068),(943,15089787958356128956422),(944,4612194985665668808784),(945,13208364209366475661353),(946,93090424309049696622772249),(947,11585118262331840045082),(948,3547433),(949,15532464787827211018276),(952,3252489),(953,14315015698961427202052),(954,240187873819958730494038016025),(955,14610163604140780027908),(956,14794640053176776130566),(957,14942204997467551956996),(958,15643064168782196015123),(959,14351918195407746891782),(960,1153058408301519029),(961,14610172612439680614406),(962,15237235799160585879571),(963,13691871431),(964,102816686710948),(965,126940605530679197676290068),(966,28454961202),(967,28723396658),(968,3514715),(969,17114603710),(971,7010609525906390458528),(972,196819964190790),(973,17114800281),(974,9445818436615727816864),(975,3416373),(977,1711436583582261277),(979,3514649),(980,3547417),(982,1612358493171146822),(983,140754602803374),(985,3547451),(986,3383643),(987,3416379),(988,17114800363),(989,1157562005646704694),(991,140204712976607),(992,3416411),(993,3219749),(994,871586563301899314140057141272),(996,3252519),(997,104465887043734),(1000,3449129),(1001,210015244394575),(1003,113262516986030),(1004,3186987),(1005,3219755),(1009,27985199154),(1012,1121523315305160857),(1015,3121493),(1016,3449141),(1019,1153058409979224233),(1022,140204444418231),(1023,136904298922165),(1024,3547447),(1026,136904701575337),(1027,3219787),(1028,563009331613106212),(1029,209463139803204),(1030,16711753897),(1031,3219773),(1032,188185324230183448801647394820),(1034,123156108107928),(1036,14315182367881767813124),(1037,13135162754355012919348),(1038,107597534220988089853354004),(1040,102816485245081),(1041,1148520721666203814),(1042,4612194985665333264454),(1044,113262516822174),(1046,139646433239133),(1048,3449161),(1049,3481929),(1050,27808430067875769167003668),(1051,3187019),(1052,594280739470767423107560603733),(1054,579387977797812130688010534940),(1055,4169401061505367711817),(1062,194069977014345),(1063,3449173),(1067,1144042963648503892),(1070,1535779156154605642),(1073,1042465502581863159756377604100),(1078,3514721),(1079,1153061706165313710),(1081,1013420429359358105),(1082,9445579743636118282393),(1083,4685914379925059985446),(1086,15532644931812305838116),(1088,9445818463007429746864),(1089,140754200436937),(1092,3383659),(1093,3416427),(1095,3481963),(1097,56826413432932987097620632),(1098,196269000269892),(1102,9445818460807802511536),(1103,9372081028507381432372),(1105,32644797429120939409686569),(1106,140204444295349),(1107,28253634610),(1108,140754602934459),(1109,109961363890200),(1110,55617229322867031479206024),(1111,139100771770522),(1112,279807093454717276362448961568),(1113,1603350193733214249),(1116,17114800353),(1117,3984978651815535370293),(1122,1121523314298650777),(1123,4259959620605676836568078430263458231425744900),(1128,1661890392088027209),(1129,1531274456545337369),(1130,140754200354985),(1131,1121523315305283753),(1132,113261980065945),(1133,140200014946454),(1134,136904768684201),(1135,1153058409308496073),(1137,139104932667545),(1138,104465954169001),(1140,9445881522748665897143),(1142,14094924830806597451855),(1144,15975263202939601338387),(1145,948300457656802138152225169493),(1146,139104932790453),(1148,127006143865001),(1150,4612172463818167459913),(1152,3615944681802753810452),(1156,131407411994782),(1158,1531292598890307604),(1160,1121528812863561912),(1164,3984938126017167007817),(1166,102767550005180365070360661),(1167,17613853160288775911932482322849480708),(1168,874061837441640587046236676181),(1172,1711436584387567645),(1174,132506654941367),(1176,4612172441275964235802),(1177,1121527164602753190),(1178,13423149193),(1182,130303403532450),(1184,1720444882952609847),(1186,131957099831405),(1188,195720318378052),(1190,208915598770273),(1194,13355951675504417628234),(1198,3800412125288628396052),(1200,11437553315291949621286),(1202,2793753),(1204,139104932921569),(1206,139104395993269),(1208,1612358492768493638),(1210,1630365194897940554),(1212,569483248557709473859642834972),(1214,11363460092572981370921),(1216,23575750731575332442406918),(1218,1121523315305423031),(1220,633897843965317322347101356189),(1222,72845197051658138817970329),(1224,8560194570494699405465),(1232,1139547610426384585),(1245,136904701452471),(1257,1085491218006483097),(1268,72846562344937012799799465),(1279,13208440770560141156425),(1282,1523770),(1283,7870456373679777930733653311225860),(1284,10470252695),(1334,9372067508909453508776),(1335,3121509),(1336,187475122028636),(1337,14462598659850004201478),(1339,2089281327771555914135819929124868),(1340,123158724870213),(1341,1720444884026351671),(1342,104466155479194),(1343,3383607),(1344,13171470721219056558121),(1345,140204713124027),(1346,1008906380612722742),(1347,8633932013241286017178),(1348,3984960624771434192937),(1349,14499483139698522718212),(1351,1071985916615409820),(1352,1139541013624758459),(1353,441399497290301460),(1354,21140095026),(1355,108504892618946119511457833),(1356,3481957),(1357,59380205125682),(1358,186926976696405),(1359,8892344075504718577821),(1360,563012081935884361),(1361,8264952076524132671509),(1362,1148557009375445199),(1363,1711436585461702716),(1364,140754468577483),(1365,140754603090127),(1367,4665370195080648227563423639461938),(1368,1810629),(1369,38387453497865136886964274),(1370,1085496718316355754),(1371,37783101322573159217193033),(1372,136905304703000),(1373,1630365194897940522),(1374,1071985917487964323),(1375,4382523843778236952872167506971780680318500868),(1376,1769969080590188548),(1377,195720318345252),(1378,1603335349118509092),(1379,3383655),(1380,12550856885),(1385,240187873819958729394325102617),(1386,139104932921527),(1387,9445854466512728096921),(1388,140754468831413),(1389,195719982514212),(1390,8892344065607100465333),(1392,13825990839),(1393,7707625162205517230153575222607876),(1394,60452932272519339032608818),(1395,1121528813467369641),(1396,1711436584387829820),(1397,572015983461122098),(1398,3383679),(1399,3136275285543548690457),(1400,1121528812863398057),(1401,1153061708111470767),(1403,3416405),(1405,140754200363209),(1406,115461787854225593565413473),(1407,2924885),(1408,139104396091548),(1409,441399497290186772),(1410,27716763698),(1411,23958667314),(1412,1148544913539260591),(1413,139104932790456),(1414,77380587593328782959149225),(1415,140204444541097),(1416,3514709),(1417,3800412125288628396057),(1418,4058747620857481674793),(1420,140200283381914),(1421,136904768757941),(1422,77380587593332631518388400),(1423,138665908974841367788668502024),(1424,140754200232117),(1425,140203504967863),(1426,14056855885013754445856),(1427,140754603040975),(1428,3137917),(1429,140754603040943),(1430,6936804533558607257673),(1431,101167217803416),(1433,14130714927699797483593),(1434,1139515171880214682),(1437,1612358492768493606),(1438,1157529570389729434),(1439,4686036005156035461182),(1440,1603350194404778020),(1441,752757008528485587979675664392),(1442,441403346721996836),(1443,210015244378174),(1444,1121515067961417897),(1445,37782326334113491792052260),(1446,1040455223880523926),(1447,999912930219860118),(1448,5050914259051640556586130060517428),(1449,9298240000213807407177),(1450,1153060609002537121),(1451,3416421),(1452,9187528014422650347573),(1453,123708883976353),(1454,1121523865061089461),(1455,9445818460808339390639),(1456,208915598811228),(1457,1153058408301502617),(1458,1603343596931948585),(1459,623994323835519718789228068991),(1460,131405465510039),(1461,1040432681274597526),(1462,98959737905157),(1463,132506722296015),(1464,1724930340504166426),(1465,1148557009912447166),(1466,127248298005537480860516405),(1468,1135017065582338117),(1471,139100570427540),(1472,1085491220154228889),(1473,140754602934455),(1474,38388006967748491960082505),(1475,1121528813870317752),(1476,84627500836372126210662420),(1477,11363577186163292930067),(1478,508965588677738546),(1479,3481969),(1480,12544920987185862844436),(1481,136901748498596),(1482,136903761068104),(1483,139103322218668),(1485,1139534415682797725),(1486,104465886945446),(1487,1085495069048692899),(1488,70126220762173494508462216),(1489,1720444884228071486),(1490,136355617038435),(1491,25569280050),(1492,57491281268285738268900803298793144324),(1493,12987079838376688607257),(1494,1040455222470893721),(1495,131956429430987),(1496,1896077572711030825),(1497,209463139803156),(1499,4612194981816304312393),(1500,1531274456545533977),(1501,15033409629),(1503,4612194979067458134084),(1504,93696436745360302324047897),(1505,140754603065527),(1506,195720318345284),(1507,9445881487010645278889),(1508,11363460092572981239833),(1509,8892344074403931488409),(1510,508965585322131497),(1511,140754603040951),(1513,208915598762044),(1514,195720251088973),(1515,1711436585461260333),(1516,1711436585126076501),(1517,1603350193397932105),(1518,9445579743086698168480),(1519,9372081028507381202968),(1520,16712081609),(1521,13577312604388260913200),(1522,13577312605488510935113),(1524,202867143884836),(1525,17114587310),(1526,76776087740479976122490965),(1527,59380204978212),(1528,210563725279268),(1529,486442641530626068),(1530,102767882226755061339136085),(1531,111225787599529900138831945),(1532,1724175665335251888982071854546948),(1533,3449191),(1535,130857387475127),(1536,1153058409375244457),(1537,9335137999664952508592),(1538,563009333626634290),(1539,13134590733973237112873),(1540,210019539738718),(1541,1720444884228071518),(1542,186923151433801),(1543,139104932954299),(1544,102266796671027),(1545,1711436583985127484),(1546,4058747620857481699369),(1547,1603338096756564009),(1548,15385413319319393894485),(1550,1612349146650828835),(1551,13356212885382383886434),(1552,123707340300424),(1553,4685968447312394436646),(1554,235851418869828),(1555,140204444549336),(1556,1720444884228038750),(1557,115463853326510728799469599),(1558,104466155389086),(1559,441403346721996850),(1560,140754199945369),(1561,1603340847884443689),(1562,140754602672239),(1563,1531277205727518793),(1564,1558330689530331227),(1565,1612350796187099206),(1566,104465886994601),(1567,8892402629444485013660),(1568,72846488539946319787458718),(1569,9408979025202901762229),(1570,4612122919274463854624),(1571,9372081028507381448758),(1572,209465488818270),(1573,9445746380121335791769),(1574,4686036005155095937084),(1575,1153058407294771353),(1576,140204444598503),(1577,139104396075196),(1578,14020088499305101828141),(1579,1333164457022914577),(1582,9445854466512392683680),(1583,9335137999664952705249),(1584,9445746396615687798937),(1585,1711436585461702748),(1586,140204712902839),(1587,16711950517),(1588,9408852909016816779440),(1589,4685936919366223913033),(1592,136903761305693),(1593,1153061708111863998),(1594,15101321390),(1596,486442641530626098),(1597,1071984270166532259),(1600,572019281996005426),(1601,441403346722037810),(1602,210019539738734),(1603,12101573072443377524806),(1604,1531274456545697812),(1605,140754468823260),(1606,1153061708111864030),(1607,1657393389933281360),(1608,1891580569482674205),(1609,136905372663989),(1612,140204444418232),(1613,1153060608599883932),(1614,3449113),(1615,3449189),(1617,563012082002993225),(1618,1148557009912447198),(1619,180875837481028),(1620,414377900331573318),(1621,13245041498890372005926),(1622,3121499),(1624,441403346722037796),(1625,267415602438437107638873694244),(1626,15705358435),(1627,140754468700347),(1628,8781713157804248031390),(1629,3615976216346933764137),(1630,8892402629997261234345),(1631,140754603090095),(1632,8892344074404938457248),(1633,38387564223372723652878391),(1634,131957302050973),(1635,127006345191574),(1636,11585127268431583174682),(1637,1715931938080702502),(1638,127006345191593),(1639,9335137998565172445353),(1642,4612194985665668546608),(1643,196819964190758),(1645,131949784834132),(1647,136902688047273),(1648,75264155522557266600722584),(1649,13577366650332568428592),(1650,1121515067961434281),(1651,1058450378654703779),(1652,14093884488297558581339),(1654,1153058407294894249),(1655,129208120107174),(1656,1148547113099706558),(1657,4686036004055584063548),(1658,8560118009301033082917),(1659,1711436585126076507),(1660,855787295844130979),(1661,486447589332951090),(1662,7140240110045289810226628444880928),(1663,128650444644436),(1664,140754468831419),(1665,136351656140851),(1666,1058450378654703791),(1667,188181697009966716149051817988),(1668,14020088508102268952667),(1669,9445746380121671336093),(1671,1720444883153936415),(1672,8389402717),(1673,1720444883153903647),(1674,4612194985665668710460),(1675,140754199969945),(1676,140754199847065),(1677,117572721930475793989894150),(1679,1711436584387518493),(1680,1071985917487956135),(1681,1144045712696983711),(1683,77380144799411771899748512),(1684,136905372737737),(1685,1153025970560802971),(1686,65289410679062857581273236),(1687,104465887043737),(1688,1144052858850623581),(1689,136905372786869),(1692,2892123),(1693,77380107739269544325480608),(1695,14499618266382263214146),(1696,3969705527225974416872624966460180702058037252),(1699,140204712976559),(1700,11363577187812560371741),(1702,1711436585461309493),(1704,1333096279584350225),(1705,4612172440176251281444),(1706,27985240114),(1707,12101424440460393652249),(1708,15435849812),(1709,495452587550982185),(1710,186923151433805),(1711,12544920987188077494357),(1712,188180185373013794954013704196),(1713,140203236188329),(1714,25703497778),(1715,572011035054530615),(1717,140754602934431),(1718,4605253625684767295239665572372161529819217924),(1720,229254751543349),(1721,140204444549303),(1722,1603343596663513133),(1723,1148557008704028726),(1724,1477290636524396551),(1725,1153025970560958497),(1726,15121510078609214046209153087049875460),(1727,196271215050812),(1728,1153058408301519001),(1729,1153058409979633848),(1730,11437553315291949621270),(1731,16712007833),(1732,21103076649220553042591711637287256068),(1733,1008921229187940551),(1734,4685968444563615342645),(1735,118479416146543790858043398),(1738,12544222869319833788441),(1739,9445872508402115453085),(1740,1153044112771252383),(1741,38387564200849228897681481),(1742,4683302148164768178864988335905138314336845828),(1743,1765453939715137602),(1745,13208440772759499759657),(1746,14093884491596361588791),(1748,12987070831177568460873),(1749,1148544913472151727),(1750,136904701452441),(1751,1153060608600146101),(1752,111225861386506745001287753),(1753,11363577187812761837597),(1756,1085496718383702214),(1757,3925101312243646365339898694696243487249055748),(1758,9445872506752915439797),(1760,17181909145),(1761,231454378844210),(1762,831994842449487004186045874184),(1763,12986944728738130665545),(1764,500914421684394360923036200985188322295812),(1765,229254751510547),(1766,1153058408301404313),(1767,140754200355017),(1768,1603340846676647972),(1771,15906611389),(1772,14094897809208430526543),(1773,16644915299),(1774,1333096278779002897),(1775,186922681573396),(1776,1603343596932210761),(1779,132507124949193),(1780,107603696140611235883851812),(1781,1477227411921223688),(1783,140754200109225),(1784,128654940856372),(1785,136354474991701),(1786,1153060607861686428),(1788,255041340459950029028301619241),(1789,24092885042),(1790,1531274456545533971),(1791,1751954682080706564),(1792,1720444884227678255),(1793,202317723713553),(1794,229255489667109),(1795,7379508369785925353527),(1796,1004406083547381919),(1797,1878069770264944690),(1798,132506923622601),(1799,1121523315305259177),(1800,106392851332676941710590042),(1802,855785096552505507),(1804,1333096279584350215),(1805,12101392913613734617113),(1806,76776087821495289244254268),(1807,12765583799854018551837),(1815,104466155479210),(1817,2292177235513468507785855307759638),(1818,136901345706132),(1819,139100973129898),(1820,140204712616106),(1822,140204444598459),(1823,1148548761762881719),(1824,1153058409375604920),(1826,102816686727321),(1827,12550856857),(1830,9445818464107210014889),(1833,140204377366702),(1834,34156213174252132622835785),(1838,1711436585126027349),(1839,563012082405703748),(1840,14462751801482010001480),(1841,208915598680141),(1842,195721459228708),(1843,139104395952309),(1845,3984938119418889019417),(1846,1720444884227645487),(1847,1121523865061089433),(1848,1711436583582212125),(1849,70124486750212318741995656),(1850,1531347032030838876),(1851,94569275646117),(1853,103915929772194),(1854,9335065923376129704096),(1855,140204713017531),(1856,269893900405549592242462785540),(1857,13691756731),(1858,140754603008190),(1860,1153060609002799285),(1863,12765709898993914953754),(1865,9335137998565105336489),(1866,1139540463198109877),(1867,1531277205324603421),(1868,1080961228892078247),(1869,38387453493361539474391072),(1871,3121433),(1872,1878069771338784859),(1873,1139547610493493464),(1875,70125667467947571359842456),(1876,103366643761311),(1877,9408879909722786128030),(1878,1076489519061254295),(1880,9445818463005819003055),(1881,1144052852139499615),(1882,103366643867802),(1883,104465886920866),(1886,9298280541961470312472),(1887,104465886920857),(1890,1022656044101540738214270124036),(1891,57495804322383866304505198210952896531),(1892,9445818434416838828192),(1893,1153022121666224288),(1895,871594416043363449824990142472),(1896,8892344075504450142361),(1898,62129588174898),(1899,102815747006615),(1901,1121499673456353444),(1903,103366375415972),(1905,1612349146919657510),(1909,8892402629996791333040),(1910,9372063014105919160488),(1911,24361320498),(1912,138554573144173),(1913,7600900822769125843102),(1915,13208377722364716572713),(1916,228706942173246),(1919,1139543212849496237),(1920,16980582553),(1921,139104932790455),(1923,1144028117624897718),(1924,103366375415956),(1925,4169446102447296012329),(1926,121508182917277),(1927,140204444418229),(1928,9372026955621683494996),(1930,136901815607444),(1932,1135006073419169829),(1933,819747494782476325),(1935,905332938790838430),(1936,633893008114329787857198514334),(1940,136904298799273),(1942,1135030258983714889),(1943,193529079644177),(1945,13577366650333441122352),(1946,1153058409979125913),(1949,136904298635417),(1958,4685981960860928294960),(1961,69823694150352510267965598),(1962,98967321477157),(1965,9445818436616130519200),(1966,13135135721761327120452),(1967,3800443657084029296693),(1969,819747498071064615),(1970,77379554485579865845629104),(1971,1080987069293690961),(1974,1711471770638966869),(1976,1085491220154286233),(1978,11585118262331840045098),(1979,572019282264277054),(1980,927842690590482582),(1981,1603350194001715241),(1982,9445818456959444811977),(1983,104465887043750),(1984,1603350193397997645),(1985,196819494387719),(1986,633898146565729629323939766447),(1987,517250301749800934404749589343792422502404),(1988,4612149942521025634345),(1989,563003836001329229),(1990,9445746379021354344601),(1991,8892344056810403340448),(1992,960756323050346804231322861572),(1993,68726657818669),(1994,8892344065607100440745),(1995,12544168813477774123045),(1996,193520556802065),(1998,12752183465),(1999,180333329326097),(2000,2974053),(2001,227055728287797),(2002,4685954936510895005737),(2003,9445746397715199762592),(2004,1135039056016367700),(2005,8264970106869923430552),(2006,9372081028507381792864),(2007,126456052408487),(2008,1139540463198109884),(2009,7220805245081456353340006162628614),(2010,25692219556204164505796614),(2011,1153061708514123951),(2013,7010609525906256240800),(2014,1080995317913796767),(2015,126455917600820),(2016,12544605724220924330038),(2018,140204377227455),(2019,1116991667460038697),(2021,9371999958214516793416),(2022,72846082639502610794053768),(2023,42540448193913255006926041291066376282),(2024,441399497625845796),(2026,140204444467383),(2027,136904298799285),(2028,563012083211010128),(2029,139651399532613),(2033,1035932929870848162),(2037,1080992565509857332),(2039,89464310932993562019962888),(2040,463921344858890290),(2042,572013783833600055),(2045,10403119253),(2047,72542412176413470728290360),(2048,382846104058011673),(2050,136904768757913),(2051,1144052859925217364),(2052,140754200363161),(2053,1657454962584436816),(2054,9445854489604351402137),(2055,1121528813467279513),(2056,7379517383583324110938),(2058,4169459615447751761993),(2060,14131052738358679404629),(2063,139100503318676),(2066,14056990994651775721527),(2070,1135039062525821001),(2071,1085496718316200105),(2074,119988322814695694584037380),(2075,3615976216345591562265),(2076,1008910231185637528),(2079,1080992565644075062),(2080,1153058407294886057),(2081,7379517383583324110902),(2082,227056332267573),(2085,113261980008599),(2087,9298059832042410147964),(2088,139104932577467),(2089,9298240003517442941000),(2090,11363577185613537116185),(2092,314470019238834525277763575849),(2093,13355938164705535516714),(2095,127558852665510),(2099,139104932823227),(2100,139104932913321),(2101,1044962120968954014),(2102,846779545894019226),(2103,60452489595705811741876274),(2107,127558852403371),(2108,77380144857965714686615757),(2109,8892375605648972603550),(2110,136905372795063),(2112,871570240589225271613673144372),(2113,138555110015085),(2114,1116992766971650089),(2118,16644636741),(2119,1612350795918270511),(2120,1053937981793280162),(2121,819750801170038951),(2122,594278926082141591102993170516),(2123,8892389116999288594608),(2124,1117024657506951275),(2126,1153061707239088311),(2127,1153051809486839968),(2128,1630372891680661578),(2130,139104932954293),(2131,9445809449759787311264),(2132,229256563875893),(2133,139104932921525),(2134,1139547610426024105),(2135,1008906378330939446),(2138,9371954905718522077256),(2139,123153825914964),(2141,17114448063),(2142,4612172460519766843466),(2143,1058449279075770522),(2144,563009333156814868),(2145,106394844153063881120391252),(2151,102816619503766),(2154,1121499123700531352),(2156,9445746396615688134809),(2157,1139543211976859801),(2159,29621818855851105423106098),(2160,8486258948471169884200),(2162,9298244510966770606236),(2163,8892344056810604724377),(2164,1153061707843223726),(2165,1153061707239243950),(2167,9445818463007429484711),(2168,626470506366955863571967516825),(2171,70729539955792602800226354),(2172,1144016572014116915)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475458 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c0f882ad1c09 0x1d9c29d82408d53 0x1f8c088814b1eea 0x7c43db82ad016a) (w 0xd5429b82d31ce2 0x1ec43ca87e1000e 0x92410b875d0ef6 0x6427b87b7055a)) (q (w 0x1bcc09381f108f6 0xda416d82d306d2 0x7c405f86010f3e 0x3e42003c2ad05a6) (w 0x1c05689531bfe 0x6425584f70fc6 0x1bcc09381f108f6 0xab41b482db05a6))) (q (q (w 0x375c03040078f3e 0x136444086d7113a 0x1a030c18121ce 0x6540db40078d52) (w 0x17cc18c87f70426 0x44619c8747054e 0x2940888ca314c9 0x28cc6988a6b1446)) (q (w 0x1e2c48f4127808a 0x3ac07387850a52 0x2ec0d182d71afa 0x1bec4f390f906c6) (w 0x18c4319843f214a 0x13ac5088b450c42 0x107c21087b51066 0x1c3c2d886b71952)))) (q (q (q (w 0x212c4288855109e 0x132c3008c8b14ae 0x29940ae88d5181a 0x1cf47ed8a41105a) (w 0x265c4da8127026a 0x2934052891b12b6 0x144428a8a231466 0x3ae052811f01cf)) (q (w 0x2fb2093c11f0149 0x383c1998b491616 0x299407380a513ce 0x29aa0dbca3301d6) (w 0x22f42eb83391616 0x17dc51180ff1482 0x29940738a4d014a 0x292075c1b701d6))) (q (q (w 0x39e07580e711ba 0x28cc073873b17d9 0x3fe2f080a481d7 0x39ac304862f14d5) (w 0xccc19e89e7136a 0x28cc51180e7014a 0x29940ae80eb0dca 0x295c2d8850d024e)) (q (w 0x143407f40eb81ce 0x29407585ed0e92 0x2940738f2901ce 0x39e150806c814b) (w 0xa5a075ccfd0b15 0x36475640ff84d6 0x2bdc6ef8976824f 0x25cc7cf80ab105e))))) (q (q (q (q (w 0x37742f5819d1c6a 0x1954701415d931e 0x226c21e841d0bc6 0x5743ea87d1068e) (w 0x17944c58091012e 0x5764c785eb12e6 0x6de3ea83471f3d 0x2440ae81bb03f6)) (q (w 0x263c2f58973012a 0x5740db8c5682bb 0x263c2f5897303d2 0x20c47cf897282bb) (w 0x262c31786b51136 0x25404b85e50bd6 0x257a0dbc993131e 0xc34189896b0652))) (q (q (w 0x429210bc15d03f7 0xc444af838b0c86 0x37d409e8dbc8483 0xe34852873d203e) (w 0x85c4b3824112d6 0x263c30481b702ba 0x14629415d836e 0x185c367847d036f)) (q (w 0x2b4a10bc6790c7a 0x25ac4b3895f0556 0xcec4bb897f12f6 0x182456a90ab0616) (w 0x9060ae898f0952 0x6a404a809103ed 0x2ad4309861885af 0x25da18cc15d0cf2)))) (q (q (q (w 0x1f3c169897b1826 0xd8c12c81bb05ae 0x259c0ae82411326 0xd566958a08867b) (w 0x263c191874703e6 0x13dc4b783ab1d6a 0x9640dd82d70f9e 0x78c120899302ba)) (q (w 0x7a412c90770332 0xcf418c896702ba 0x6ec1ba896a85af 0x35440fb830b061a) (w 0x254048889b0fa2 0x1ad44b381a902ba 0x25c16b898b0c5e 0xb5e1208993012a))) (q (q (w 0xc664bf8c711f31 0xc644358b8f086d 0x34cc58d86e71316 0x263c04a8097065e) (w 0xb5c120899302ba 0x37c46886b282bb 0x34cc4b989771316 0x25404b8335118a)) (q (w 0x1c4024806f107a 0x263c0258073009a 0x188c358424182ba 0xc6604a809705af) (w 0xd8c1c68bd31325 0xb4c079830b05c2 0x24c44d8899193a 0x1bc0ae883d0122)))))) (q (q (q (q (q (w 0x1cc02680710092 0x9044af80ab0096 0x1a8c06f83188483 0x1c4024806f107a) (w 0xc660258073009a 0x90418c8d331315 0x263c71a898f02ba 0x2bdc486897a8483)) (q (w 0x25dc05d80f30f42 0x244049900512be 0x2ec444d433d8bca 0x262c06f86b106eb) (w 0x25404b833d086f 0x57441e862703f6 0x134038804900de 0x10da19ec04b00e6))) (q (q (w 0x1bc41e8095012e 0x1cc02680710092 0x1bba21bc15d0096 0x2ec2a080f31d3e) (w 0x1d1c804895f12ee 0xcf44bf84370bca 0x244049862703f6 0x1c4024806f107a)) (q (w 0x259c0258073009a 0xc620fdc15d0482 0x124037883d06ea 0x12c039804d00e2) (w 0x262c0ae824112ce 0x263c0fd8993026a 0x264c09a898a83f7 0x2d5c44d8e650d66)))) (q (q (q (w 0x25404b882f1062 0x259c0aa896a8483 0x23144af83130622 0x1954120843d12e6) (w 0x177c2ee905f083a 0x20f40f48091012e 0x1240fd819d02ba 0x134037807100e6)) (q (w 0x7dc0dd830b0096 0x7ec0ce80950122 0x25ec2af899682ab 0x3cbc73289930e4a) (w 0x1f3c3ea8b5710da 0x1b8c3a4897f02aa 0x7ec0ce815d107a 0x1bc03880730092))) (q (q (w 0x556185804b009a 0x37c3118be90d5d 0x25c0aa85e51316 0x16cc0fd819d012a) (w 0x124037815d107a 0x12c039804d00e2 0x262c06f82d682ab 0x226c7328993026a)) (q (w 0x37743e787d116ae 0x1bc41e8095012e 0x1cc02680710092 0x6740aa82418096) (w 0x5564c7815d03f6 0x25ea0aec7471b05 0x25fc4bb8f991242 0xcbc3768c6718e2))))) (q (q (q (q (w 0x7ee5f087471642 0x254048830d1fdd 0x124026815512f2 0x1bc038804b00e6) (w 0x2e244b2890c85af 0x257c4bb80bb12f6 0x259c5f089731b82 0x7ee3a3809303f6)) (q (w 0x5544bc85b11975 0x12c0398049009a 0x139a18cc06f00e2 0x14544af89770626) (w 0x24664e80910126 0x18bc35a810f1131 0x25fc4bd8095012e 0x1402087c1fb1316))) (q (q (w 0x5544bc810f1172 0x12c0398049009a 0x7ec4c5806f00e2 0x6a43048240821f) (w 0x264c39d86e50616 0x259a0fdc517021e 0x264c28b81fb11ea 0x321430641fb821e)) (q (w 0x25bc3108c0e8483 0x9044b380011866 0xbcc3b181bb12d6 0x2fec64f81e90b62) (w 0x380c44b8aed1136 0x264c09a898b0cbe 0x1340aa8979021e 0x1c402580730092)))) (q (q (q (w 0x14bc2c8400180de 0x21b44bb8093012e 0x4d44c58e031142 0x264c4bd81fb12fe) (w 0x2aa430b4241821e 0x22c43108577067b 0x32942ad89770a5e 0x25c120865501be)) (q (w 0x4d44c580950126 0x1c944bd81fb12fe 0x43c4c98001132e 0xb5c6aa87ce8003) (w 0x12402689790556 0x1bc038804b00e6 0xcbc370409382aa 0x3c0c4b5809312ce))) (q (q (w 0x409a815503d2 0x24e08789930e7a 0x262c0c68c6712fd 0x25cc0878993026a) (w 0x25e44bd89770002 0x1cc024804d02aa 0x63603780710096 0x259c048889b0d65)) (q (w 0x25404b8093031a 0x43c4c981351316 0x259c29783188123 0x7a445c814912fe) (w 0x25ec0008973026a 0x264c39e897702aa 0x197c0484001821e 0x5544bc8001132e))))))) (q (q (q (q (q (q (w 0x12c0398049009a 0x4d44c5806f00e2 0x3b7a000c10f1326 0x44c74091871a) (w 0x24e0d78b2e8003 0x1204ac3371319 0x25e3408b0d0c8e 0xca04ac2a70129)) (q (w 0xce44c7410f89b2 0x17b4254800112c6 0x5260008963131e 0x263c000880512c5) (w 0x1d64651898a82ab 0x15040aa851112e6 0x44b1898f12ee 0x25fa0a4c1491326))) (q (q (w 0x258c2f681490406 0x25fa0a4c98f0002 0x25ec2868973044a 0x2c2c66f898b12ee) (w 0x258c4c78339026a 0x54c4bc41558002 0x1cc024804d0292 0x63603780710096)) (q (w 0x402428880450221 0x262c2f9811f0e8e 0x44b1898f031a 0x262a0c6c1551326) (w 0x634286811f02a6 0x44b181551326 0x124026814912f2 0x1bc038804b00e6)))) (q (q (q (w 0x329c0d24049931e 0x25cc4bb84110a5e 0x22e4398897f19da 0xce4024899712f6) (w 0x64c7800112c6 0x400b8455007d 0x1262a48d5c802f 0x28f2025c5a30221)) (q (w 0x85a026ca3b026a 0x294c52d806f8bce 0x1d0409a85b10b66 0x1be3a0806e80e3) (w 0x1e2039c5f51c99 0x26c4055851321e2 0x28bc31e80b705b6 0xdf450682ad06c6))) (q (q (w 0x421400284dd026a 0xd8c58287ed05aa 0x4d41be8a0d055a 0xcf2038c1a900e2) (w 0x143a0863d0cf6 0x272c2fa8cce80f3 0x18f409a84dd00e2 0x363c1a94071800a)) (q (w 0x61c0d58d7d157e 0x17442e985c9083e 0x21fc43887b313fe 0x19546b88b050dba) (w 0x254c03c8c0314d2 0x10442d886011226 0xab4233836314a6 0x28bc31e8ad913c6))))) (q (q (q (q (w 0x1a8c002804d0e82 0x409a837d141a 0x137c6f98c2e80f3 0xab42088a530b62) (w 0x28bc31e8ad913c6 0xdf450680050e82 0x21c460b40ab826a 0x1e41538b051396)) (q (w 0xdf450682ad0156 0x16c431e8ad913c6 0x1d04517841114a6 0x1d0450f86fb026a) (w 0x3da03cc1350c7a 0xcc4d880c701aa 0xa7c1ed83e12002 0xe44230847d0daa))) (q (q (w 0x2b644f18a2f000a 0x4d44e58a1f0e82 0x18f430b89e9126a 0x1d0437d806f0cf2) (w 0xab481b406f8c7a 0x1e403886fa8157 0x1d0456c89e300de 0x212037c63d026a)) (q (w 0xf944ee40718462 0xad481a407993c2 0x6a4562893a816f 0x17c42f98937124e) (w 0x238c4ab40f78b62 0x30cc189862f1246 0x173c49385fb1c32 0x175a07bc0f7129e)))) (q (q (q (w 0x255c4a1894f0eae 0x1c9445c872d127e 0x255a0a4c02b005a 0x5244ad81530e7a) (w 0x5563a3894e8293 0x2faa0a4c9530292 0x61e1bb88a904f6 0x2e0c0c6cfb717d5)) (q (w 0x30c418e8b2e834b 0x6745c98020835f 0xc4417e81f90566 0x1da401580270052) (w 0x254c61889231002 0x2b1449b41fb8292 0x6bc288819d1276 0x249c0fd892f0f02))) (q (q (w 0x21fc5ab88870292 0x7ee4a9892b1f06 0x24dc101cdeb1275 0x9c01681fb1bde) (w 0x22141a389530292 0xb410141fb9f06 0xc9c04d4203804e 0x80c49b409b8616)) (q (w 0x254c0a4809b19da 0x221c4008885068e 0x248a04dc1fb1f06 0x3dc70c83132012) (w 0x1da40fd809b124e 0x3e0c43f888716ae 0x26e2d889530292 0x17ac6d689850909)))))) (q (q (q (q (q (w 0xb4c5ec893a81ef 0x1d244a18d79105e 0x251c07b89570c5e 0x5260aa86a30136) (w 0x24ec2a08ca302a9 0x524288893712ae 0x52639e87491286 0xea20aac5ed2019)) (q (w 0xaac0aa8927061a 0x1454618892f1256 0xac01380290652 0xa604d89470292) (w 0x2d5c49d80bb1039 0x24ac1898e190f9e 0x24dc01489231642 0x26c4a381491b9e))) (q (q (w 0xa14074893e8057 0x2d5c4a78de11296 0x10ec495882f1a66 0x250c49d84112002) (w 0xb4493802b0a1a 0x5246e78937004e 0xa4491809b128e 0x26c4a3814911aa)) (q (w 0x17bc21584e2804f 0x21406c8eaa8053 0xae2b88b4d1b56 0x254a016c7210065) (w 0x6045e54027804e 0x3b442518c748137 0x15c42d4414989c2 0x52466041fb8e6e)))) (q (q (q (w 0x34ea0a4c5190302 0x462101c3f504b6 0x22dc57687b51816 0x14dc31786610dde) (w 0xb208cc001004e 0x2502016c7351556 0x85e4f68a01216e 0x8961c6872b04fd)) (q (w 0x28345298ff513f1 0x14442fd423194d2 0x2832120c6e30dca 0x2de45a2427b9a06) (w 0x2de42e4427f9462 0xb5e7328a310d96 0x29da16dc3771d51 0x45d442fd8002))) (q (q (w 0x43b94319804e 0xd4e0008a8a867b 0x1621bac0010eed 0x43bd40598002) (w 0x9c000807a8753 0x9c000877880f7 0x9c000875e87cb 0x4013877e886f)) (q (w 0x9c00087828877 0x9c0008a72887b 0x1186013874c88ab 0x367223dc0270ea9) (w 0x1d4223ec001004e 0x9c00644a3804e 0x12ae013875a801b 0x260226ec027118d))))) (q (q (q (q (w 0x42a644e3804e 0x40138d8889cf 0x9c0008d8e89ef 0x40138d408a03) (w 0x14ee0138dc88a53 0x1f22a6c0271581 0x163a03ec0270002 0x41ff4571804e)) (q (w 0x400d43ff804e 0x9c6dd401b804e 0x9c0008d6c8aef 0x9c00086768b1f) (w 0x17460008e808b23 0x41601380010209 0x4ae00080270255 0x174e01380011a35))) (q (q (w 0x35f22efc0271bfd 0x20422f0c0270002 0x9c7d946138002 0x9c7da46278002) (w 0x9c7c346318002 0x9c76246338002 0x19ee01388628cef 0x2b8a354c0011a0d)) (q (w 0x45fc46b18002 0x9c1cb46cb804e 0x422243978002 0x440c4445804e) (w 0x4013811c8dbf 0x9c000849c823b 0x9c00083a4893b 0x11ce0138472874b)))) (q (q (q (w 0x9b6000802704d9 0x5ae000802702d5 0x15ae01380010ad5 0x3582370c001140d) (w 0x431246e38002 0x9e01380b68003 0x2b61ba80ad08f5 0xcf205bc43b0679)) (q (w 0x2504358462588c2 0x22f446585250a46 0x3e3410146b190b6 0x80e3a4833b0302) (w 0x27e238ccb550f39 0x5aa390c9cb1f8e 0x9ec582472f9c3e 0x16408384a28e67))) (q (q (w 0x20ac4138d750346 0x1d361558f1a820f 0x296a3a8cbd314cd 0x2fc3774755a132) (w 0x4a609484e68eaf 0x23418f8ae10f2d 0x1d5606f875489cf 0x187a1e3c3c70791)) (q (w 0x32c71943c98d1a 0xdd4413847b0846 0x2ccc674442386a6 0x1d7654b8ef68eb7) (w 0x82217c08b085d 0x81c2a9475f8736 0xc74048873d0702 0x8640b54207826a)))))))) (q (q (q (q (q (q (q (w 0x147d845538436 0x387c69c841a8ecf 0x10f43e481ca8ee7 0x4f41ca82e28397) (w 0x13b4057801a872b 0xcb419589b11396 0x104c561819d05d2 0x2a6c438884b0816)) (q (w 0x9ec51785b10e66 0xba41428a5285d3 0x1bec3108f091632 0x4cc09e81150a5a) (w 0xba639586fd1936 0x3f1425884b50465 0x1cac6468c730762 0x212c6fe86268963))) (q (q (w 0xcdc4d844b590e2 0x27e40c290371396 0xaa23bbca530b62 0xfc43bb8af3063e) (w 0x12d23bbc2ad07de 0x28343bb83b70e66 0x12d652985b1145e 0xec41ae86150e35)) (q (w 0xba44f184b1096a 0x326c32281150272 0x1bf429686fb0c42 0x366438f41158e56) (w 0x2a0461942e99f7a 0xba40c183371396 0x96c84f83e713f2 0x16e43108cc50c9e)))) (q (q (q (w 0x296c5308a530cae 0x60e39582c5091a 0x3ef45f582811e41 0x60c4f1871b0e3a) (w 0x12920c1c7290e56 0x2e3426a841d0a16 0x15d45178c79143e 0xee452d8a610b72)) (q (w 0x9ec52990bb0776 0x37d2140c3b1076e 0xa04162c6fb198a 0x1bf408a86210306) (w 0x1c7208ac72b0df6 0x351c0688e531f8a 0x24ca068c72b022a 0x78c51b8e070d1a))) (q (q (w 0x34ec85f8a890676 0x1c3c09981391382 0xdf409a8c9b0c8a 0xe64310825513b2) (w 0xebc01983ab13de 0x419c6079051075a 0x37bc6e78aae822b 0x13447189a7061e)) (q (w 0x28520c1c2ab147a 0x23345c781831b62 0x27bc08a8a391746 0x188482883990756) (w 0x2a0c60789d9014a 0x28f40268a3504aa 0x13f41458306822b 0x31941a68b7317d6))))) (q (q (q (q (w 0x2d8451d4183876e 0xa0642788bd0eb2 0x68c7008a7b0395 0x17245d5865f05e6) (w 0x842d880a50842 0x45451b87b9190e 0x1cf430488d5146a 0x2b1c576841103d2)) (q (w 0x2bdc43388331096 0x1d6451d8de11472 0x285464488511532 0x28fa0e5c0bb101a) (w 0x285464481cb0502 0x28da0e5c0bb101a 0x2bc47078a3b176e 0x3cb2140c1cb13b2))) (q (q (w 0xa0614086ed0a1a 0xa0614087591475 0xa0450a85111691 0x4292140c1cb13b2) (w 0x10445e282e98c42 0xccc64f8cdf142a 0xa0451f81cb13b2 0xccc66f8e10860f)) (q (w 0x28fc02681cb13b2 0x28dc18388690502 0x4d43488c42860f 0xc1c2ad8281147e) (w 0x3952183c1cb13b2 0xc1c052865f05d2 0x28dc2d88cdf142a 0xa0451f804d0666)))) (q (q (q (w 0x28fc85681cb13b2 0xc1e0e589d90502 0xc1c51a873b05ed 0x27641998281147e) (w 0x1d240aa41cb8396 0x146c51f8153146e 0x403c51d88b9014a 0x37320aac1cb134e)) (q (w 0x269c28d81550e76 0x34644d341558396 0x2852140c73d0396 0xa0451f80291946) (w 0x54c39880a4860f 0xa0451f8307146e 0xcce3a38a3a860f 0x3cd48164307860e))) (q (q (w 0x313c50a81550502 0x28940e589a7060e 0x300421885a282ab 0x54c51d87450be6) (w 0x105c45c80a5147e 0x3ca450a41cb82aa 0x72e0aa84170396 0xce43a48c710dd1)) (q (w 0x105c0e58a370bda 0x1aba0e5c155147e 0x86426585430d52 0x2aec51a846d0436) (w 0x222444c850d0c1e 0x3784311887116ae 0x28e402f8cb5142a 0x322c12885f70042)))))) (q (q (q (q (q (w 0x1cf458584a9196e 0x14b40f488ff0672 0x4d40268a2502aa 0x3c044d3405f8396) (w 0x55602f89c12002 0x55450a85111e05 0x81c254415593b2 0x554780831d0afe)) (q (w 0x28dc0a9833282ab 0x29428a83291b02 0x28542f58a368397 0x2481681530dce) (w 0x28fc052805f1476 0x13cc17286f284a3 0x21e454c8b11117e 0x2764597819d15b6))) (q (q (w 0x285451b84112002 0xc8c1288be102ba 0x269c20b805f1382 0x15fc0aa8a3f0396) (w 0x72e28880f682ab 0x4042128ca15146e 0x17c6e785e52012 0x43547e742818e8e)) (q (w 0x1d1c6e08e071a66 0x5544f7805f17c2 0x54c651825082ab 0x15fc20b81551476) (w 0x4520aac0a5147e 0x15fc02381158e7a 0x2940aa805f026a 0x4d42bf828e84a3)))) (q (q (q (w 0x36bc09c8df4851f 0x1cf4197838d0182 0xa3c1284139826a 0x946512815582aa) (w 0x269a147c66508a9 0x96c4f7820320aa 0xdf48288b970756 0x2d9443d84eb20ce)) (q (w 0x27645128a390352 0x1cec12a82d10026 0x17c4e0804d026a 0x1172101c251146a) (w 0x1f6441b821f0016 0xdc41498493067a 0x2a9c7998c8f08da 0x226455d90a118c6))) (q (q (w 0x2a645ab8889117e 0x19645b28f9310e2 0x29402f89c111fe 0x2e1018a3f067e) (w 0x28948029001134d 0x270425f85e5142a 0xc8c180425b80be 0x368c59d89ef0376)) (q (w 0x2b1c052825b146e 0x2c51d8f7b10e2 0x17c4e08251146a 0x2e51c8203147e) (w 0x2c149cc6713b1 0x224a005c251146a 0xcbc1bb8b931e76 0x94451a805f05a3))))) (q (q (q (q (w 0x94407d813685cb 0xc341558153146e 0x27040528a3b13de 0x28fc17289d900be) (w 0x60456b40fb8406 0x17c80843078e92 0xe6418388df05ca 0x2940a98a3701f6)) (q (w 0x80c51f8a3b0e92 0x3ad207dc251146a 0xc8c0f983ab06aa 0x28d43a480fb060f) (w 0x19e436840fb84a2 0x1d1418343338bca 0xd361288a3501f6 0x136426f83bd0065))) (q (q (w 0x1f8c3e743559dd6 0x6a42d881c503ea 0xd344f7830d0556 0xb944ec805f1382) (w 0x7d41408a3683eb 0x28d43a283550522 0xb9407d834d04a2 0xfc414881f48503)) (q (w 0x19e41d7817b146e 0x3ec3a2800b0cfe 0x34121aec251146a 0x2c1ae8281075a) (w 0x7d412c8a368503 0x7fc1f882910d8a 0x19040bf8f5b00be 0x28d43a2800b0502)))) (q (q (q (w 0x7d61a680fb04a2 0x179425f90051c0d 0x7d41cc8a89146e 0xd344f782810c42) (w 0x28d402f89c101f6 0x3ee17289d904a2 0xeb41e6867f06a9 0x7d6741863f075e)) (q (w 0x31741f9833b0b25 0x1b6433f85f102f6 0x27640d48eeb0666 0x137c3a4805f1382) (w 0x1afc72041ff8c7e 0x18ec23942818e92 0xc3416a88a30f3e 0x27ba199c1a90556))) (q (q (w 0xccc14f81e50602 0x41e461f85e5146e 0x7d40ff83db0502 0x29402f89c10d46) (w 0x27640058203147e 0x28d43a4836305ca 0x3ec1bd8e8304a2 0xeac74c8c4a8017)) (q (w 0xc344d389ef0602 0x18bc6a9830b0626 0x1d241bc800b1476 0x80c51f8251146a) (w 0x270417289d90352 0x2e07d836300be 0x28d207dc6670865 0x1a8c023825118ce))))))) (q (q (q (q (q (q (w 0x11e005805f014a 0x37e41898177134d 0x27bc19182f1142a 0x94451a80a50666) (w 0x17c4e08a251476 0x13451f8369055a 0x2e0058021008e 0x28d4005825b146d)) (q (w 0xa4c0238a3b04a2 0xbd4005c251146a 0x2a6445f894c808f 0x28d402f89c116ca) (w 0x28ec317800b1172 0x61a026c0471472 0x3b3a0bbc32f0e62 0x3ccc4d381ed03de))) (q (q (w 0x2e3c436851d1cca 0x230450a8c9f193a 0x405409588bd117e 0x3c3c5128417129a) (w 0x28d402f89c111fe 0x18bc00588b90dda 0x11c06f8a391476 0x2c3dc804d13b2)) (q (w 0x22e409c8224809b 0xc340c189ee830f 0xab40d4872505aa 0x13ac45c81150042) (w 0x270451c8b6510f6 0x13451f818713b2 0x11c51d805f0016 0x4561b182c480bf)))) (q (q (q (w 0x1c9402388b900be 0x1ee4005804d147e 0x24d461040478016 0x2d405e8624809b) (w 0x4c60988a0880bf 0x27320c3c7db08a9 0x21444198d57161e 0x105c5188d5f16f2)) (q (w 0x1e6c45c89b316a6 0x28c20f6ca551442 0x1ee477884170d6e 0xbd451088b903da) (w 0x6560ca81e483db 0x17dc39883230481 0x7be0f685eb0be2 0x7d6398832f0481))) (q (q (w 0x21fc5ab8b6513ca 0x7bc4fd8a5d1dee 0x29542fb89cd14c6 0x7b42f887b90bd6) (w 0x7fe141909283df 0x307424a84a31b3d 0x80e43f88990f32 0x7b428881ef184d)) (q (w 0x7be28e8e6e83db 0x292c20b8eb30b29 0x105c7598d9a8483 0x292c0f68a6b14aa) (w 0x1f4c21d84ce84a3 0x273457789e484b7 0xa06518811f1926 0x10fc419886b0481))))) (q (q (q (q (w 0x2bbc4f287ff16a6 0x2de40f689cd0072 0x28841408a631462 0x1b943a482508527) (w 0x2a4a128c33911ae 0xb565188a550b62 0xa0453182510525 0xa064fd89b31442)) (q (w 0xcd45b1844f0dcd 0x53c18688768527 0x7a40e2829313ca 0xa0453589fb16f2) (w 0x28c40f68a550b62 0x1eb420f805e829f 0x37a453181ab0346 0x105c29a8871201e))) (q (q (w 0x1f8c7f88b0510fe 0x288448b82ab05aa 0x29542d88a6b16f2 0xa4e51881ed0016) (w 0x2794578825114c5 0x28840a789cd0526 0x27920a7c28113f6 0x213412042518ffe)) (q (w 0x28c41288241882e 0x53c6998a631442 0x28c2128c9e503da 0x7a449a8a2107d2) (w 0x90451842938676 0x7b451082930483 0xa04128830d14c6 0xa0419d8b8713f6)))) (q (q (q (w 0x1fa44e64251829e 0x53e140814f04a2 0x14340a742518a2a 0x9061208a628503) (w 0x94402282810222 0x283a128ca2103da 0x37a4221819d0f12 0x2d4c699874714aa)) (q (w 0x214454c88331aae 0x29ac20b832f181a 0x2bbc4f28b7903da 0x27ec12889cd1366) (w 0x53c2868a211462 0xd0c0a7c14f0a2a 0x9fc058841684a3 0xc742d88b2f033a))) (q (q (w 0x90213fca55029e 0x53c13f8d330162 0xc0213fca2103da 0x12c5314281864e) (w 0x283c14081bb05e6 0x2b1c1008a5512ba 0x413c05d84ef1096 0x26cc022827f13ca)) (q (w 0x53c5bc8a2114d6 0x13e40a7ca3103da 0x3cec120427f84a2 0x28840a7825104fe) (w 0x9062bd814f83da 0x356a128c26f029d 0xaac1288a550e22 0x28c4f2824113f6)))))) (q (q (q (q (q (w 0x3ca40f6814f139a 0x14446724241829e 0x16c46b24251829e 0x9045258a5515fa) (w 0x9444fd82ab03da 0x53c2888b4913ca 0x327c0c78ada84a3 0x105c46580a31e32)) (q (w 0x2bf409f82510016 0x90452580f714aa 0x7b45358a630a22 0x27ea09fc14f1462) (w 0x17c437b82ab03de 0x27920c7c14f027e 0x53c288813f1926 0x52c205839683df))) (q (q (w 0x814386852515b6 0x2bb456387b51532 0x245c0c7884b10a2 0x105c518800b14d6) (w 0x29540f68a4b1d66 0x3af20c7c1ef0352 0x4fc0a7818f206e 0x105c5188a550b62)) (q (w 0x144408f89cd03de 0x4fc694813f029e 0x1d1c6e7418f829e 0x4fe09f818f029e) (w 0x293c0a7c2ab1799 0x27cc4e28a5113ba 0xf5426a8032831f 0x41442ad83ad075e)))) (q (q (q (w 0x1d740e28c111846 0x18240c780df014a 0x1cec372830b11ea 0x145c45c8ea30bee) (w 0x11aa0f6c1351342 0x10dc28f845b1056 0x9dc850866b0ad2 0x1ed43b487130f32)) (q (w 0x21ec5768ac71112 0x27445b281a910e2 0x10c4052862303da 0x63c06f8cb50016) (w 0x1b9418588f50c12 0x22e475185f70e76 0x7b609a89a10a2e 0x428455d866d0939))) (q (q (w 0x108c446887f1b66 0x2f542058b750fc6 0x3d7456181a31eaa 0x2c1443887ed0d32) (w 0x2c21880a50ace 0xc2c0c780df196a 0x268445c873b0dca 0x26dc15588e7026a)) (q (w 0x3a8c2fb86231372 0x266c15585850a2e 0x2940f689b9136e 0x23d430480df196a) (w 0x145c45c8ea30bee 0x277a0f6c1351342 0x7b44e389f520b2 0x18240c780df014a))))) (q (q (q (q (w 0x1cec372830b11ea 0x145c45c8ea30bee 0x32aa0f6c1351342 0x27846d181c50556) (w 0x7b452c89c913ee 0x23d4304818f014a 0x17dc39d86e50616 0x268428b88b91d46)) (q (w 0xd0445141ed826a 0x40fc4e889b91866 0x30441cd89f713ea 0x7b41cc90510042) (w 0x23d430480df031e 0x22e44d080a5026a 0x1b941858ea30bee 0x1f720c7c73b0a2e))) (q (q (w 0x3c0c0c741ed88f6 0x1b9419d813f0a2e 0x7be09f873b0a2e 0x1892120c73b0ab9) (w 0xae422d84570432 0x2224582860f0c22 0x1c4c2b4845484a3 0x9fe15d83490946)) (q (w 0x140422a85690b09 0xd4c29c88d28503 0x9fc582884b0502 0x115c10d821d0432) (w 0x183c308845908b6 0xaec05c82508503 0x206c67d8bf310e2 0x23ac4ef8df11fd6)))) (q (q (q (w 0x25a42fd8b590173 0x4d430480df014a 0x2402128c8b90016 0x235465a80b90176) (w 0x37c39d841104a2 0x22e400581350c12 0x232444782808173 0x235450c824f0f1a)) (q (w 0xab42d9906f11ee 0x28744ea8a1b0b0e 0x37c052873b0172 0x22e400581350c12) (w 0x22ac1568ed48017 0x2c4ce89ad135e 0x2e3048241026a 0x2f344df833905ed))) (q (q (w 0x28ac09a8a2d0e76 0x3d545f740b98c12 0x16cc28686e50672 0x275c5158cff055a) (w 0x8439d800b145a 0x7bc63381350c12 0x2e44eb400b827e 0x235480089c68173)) (q (w 0x31e467d8cb5135a 0x1b92128c2410e76 0x2f344de8339172a 0x4d41288a1d1436) (w 0x1cec1c286210afe 0x43dc12a80130172 0x188400982550172 0x16cc73540b9870a))))))))) (q (q (q (q (q (q (q (q (w 0x27444cf89eb13da 0x14b4612425193ea 0x206c2088cb710f2 0xaac4ea89df13ae) (w 0x90409a82510172 0xe14310801304aa 0xdf418340b98e76 0x7bc39d800b0172)) (q (w 0xdb427b400b827e 0x7be6518a168173 0x90650b8aa1008d 0x7720f7c53703dd) (w 0x1144d48a170222 0x7761208a468223 0xc040f984b902cd 0x38f43988323213a))) (q (q (w 0x44608881dc82cf 0x7c01086771085 0x18e44198b931b8a 0x212c428819d0342) (w 0xe473a8b450d6e 0x290c4e18bbb0b62 0x1a8c699875914f2 0x276c4d48a171206)) (q (w 0x7bc52341118222 0x1d1c6e080470222 0x7765f0811183ba 0x7be0ee81cb0221) (w 0x4102120c1670041 0x327c61989c30e62 0xda4120425193b6 0x276c12888bd0dea)))) (q (q (q (w 0x774523862f0222 0x9465dd80e30483 0x276c0c28def1385 0x9444f880e30e62) (w 0x7bc5218fad0b62 0x291c31781110dda 0x6144f840e383ba 0x291c31789db0482)) (q (w 0x1bb47d685f71386 0x290c2d88bbb03ba 0x7be08880e30bd6 0x1bb47d685f703e9) (w 0x44407185eb03ba 0x2f8407b40e383de 0x170486040f78a22 0x175405d9037006a))) (q (q (w 0x311c155854117be 0x241c08c40358dda 0x227c01a805d02a6 0x11c2af86ed0146) (w 0x203407b8be1014a 0x6a4111403581c6 0x116c01340f78622 0x77633d843c8223)) (q (w 0x7be06f8c490ead 0x213c16985d71239 0x1ac20fac8cb1192 0x247448789f7109e) (w 0x1d7a111c55f0a82 0x165408089eb14fa 0x23043da886d0a4a 0xe6411185d7116e))))) (q (q (q (q (w 0xaf469981f50e1a 0x88e052855f0a82 0x24742ca88f70231 0x22f4460884f10da) (w 0x906052855f0a82 0x27dc4258d130b21 0x180412085d7123a 0x157c2a081f503de)) (q (w 0x186a0f7c5cf014a 0x43bc25381e30332 0x1d6433c82590d9e 0x179437787570c42) (w 0x2af453642418e8e 0x18fc6c58b5f03c6 0x19e46dc82590c2e 0x78e3a385e50eb2))) (q (q (w 0x472128cc0d13d5 0x182c21e88a716da 0x1c3413c8591093e 0x944689894107a2) (w 0x148c22981e3017e 0x22dc4278aed0f6a 0x7bc3518241117a 0xd42a085cf0446)) (q (w 0x38c05280470abe 0x78e6068fca823b 0x28642d8820503b9 0x157c13c8c0d11ee) (w 0x38c2a080a51a26 0x114c310861683bb 0x22f429186ef03df 0x15040f181dd10b6)))) (q (q (q (w 0x38c2af87090caa 0x7bc3ab41dd814a 0x1ed445e85230dde 0x19540ee884b109e) (w 0x2942af85410e12 0xaac1b941dd81c6 0x16c440988a71ace 0x303447b8a190752)) (q (w 0x1494237811b0496 0x1f0437786f30a46 0x232c464884f05a6 0x2942af854103ba) (w 0x52c22a41dd81c6 0xd4c38682790a4a 0x18e431d8aed0f6a 0x212c4278c9118d6))) (q (q (w 0x27cc12885b111fa 0x4740ee88ef13d6 0x2942a080470abe 0x420201ac03501c6) (w 0x2fd43e2855f1b2a 0x337c1a1411d808e 0x30e20eec035064e 0x36544258eb50f6a)) (q (w 0x157c44f8bdf16ce 0x1bcc1b18035008e 0x38c05285410dda 0xd40e5834283c7) (w 0x88e7238a6c83df 0x77401a81ef03c6 0x88c614869e83c7 0x2940238bf50abe)))))) (q (q (q (q (q (w 0x213c0ee803501c6 0x78c45b8aed117a 0x47608e80a483bb 0x7be4ea80bb1345) (w 0x77419481cb0239 0x22f4460884f10da 0xd4071854103c6 0x2942af8154823b)) (q (w 0x3024670415581c6 0x72c0aa804703ea 0x38c05282010652 0x2d720aac035023a) (w 0x2605180090bf6 0x5cc19e863b11f9 0x371c21d890f1572 0xe741cf8d9b0b16))) (q (q (w 0x20e4102870d1242 0x337c010905303ea 0x11c2af800916a2 0x47415e831d02aa) (w 0x38c05286ed0a82 0x127c1d24009806a 0x9e429185250296 0x22dc57687b50e1a)) (q (w 0xc1c1b18c13189a 0x8402382eb0e8e 0x14940a583a48147 0x1ed43868279040a) (w 0x6ba08ec55f15da 0x52e00480350e8e 0xe643868c191191 0x3b240a581950c1a)))) (q (q (q (w 0x1504490858b02da 0x1d643a383230dda 0x1794023855f0be2 0x294004803520fa) (w 0x934051414b81c6 0x1d64023855f0296 0xd407180a50a82 0x13f431640098012)) (q (w 0x35cc7ea85fb17d6 0x21ba01ac0090a22 0x2401a86891556 0x243fe80090e62) (w 0x28e0048715006b 0x28c0a5cb0917d5 0x3a1201ac0350012 0x1a5c87440a38e62))) (q (q (w 0x243988c510d2a 0x158422f90bc82ab 0x80c42084550cae 0x104c00684a3092a) (w 0x2e3c13482b70816 0x301472f818b17f6 0x29c45e88bf05a6 0x15042eb8ca30c5e)) (q (w 0x220c6088ae4801b 0x344f0872d08f2 0x27444ee88eb1f7e 0x2402380e30a82) (w 0x220c5c155006a 0x1ee465a41af85ea 0x2944155862f180a 0x24071854113e6))))) (q (q (q (q (w 0x62c0d78155006a 0x29c3a68c048397 0x26ba053c5b10c5e 0x27dc02e89c901ee) (w 0x11c0718541014e 0x72c0c581af006a 0x3de3da8524814f 0x942053cdef014d)) (q (w 0x77642788a70556 0x175c4fb8f5f1439 0x15042d881dd117a 0x11c07181cb014e) (w 0x1cc40d7818b006a 0x16c400640a78012 0x29c4528008801b 0x286447b800c8317))) (q (q (w 0x328c4f585411946 0x11c07185410316 0x43520c5c155006a 0x67460983631db6) (w 0xacc5a288bd0042 0x3fc42d88411109e 0x29c0238541123a 0xd44fb815514a2)) (q (w 0x6bc50e80e300ba 0x2405388a50316 0x16c402890548013 0x1744d789c90352) (w 0x2f7a01ac2ab14a2 0x22f46e087f120aa 0x438418281a90e92 0x227c0528c47006a)))) (q (q (q (w 0x1bb40048fd71172 0x2413780090162 0x2469480091e52 0xd42bf8136806b) (w 0x16fc27840358012 0x1fb43fa8b051622 0x15bc7b840a785b2 0x22058c03309b2)) (q (w 0x20ea004c03518ce 0xa9c7c6403588f6 0x4de77f8b9681c7 0x6420aac4e11982) (w 0x1d0456c418b8a1e 0x13645708adc835f 0x21d20e5c31709be 0x14d429141dd866e))) (q (q (w 0x1ec3f541e388ae 0x143c0c081fa83eb 0x5fc41481b283f7 0x3e541c4879d02b6) (w 0x6ce26c84df0e96 0x1bcc26e84750ba1 0x232c64885890dde 0x366a100c869117a)) (q (w 0x27c44f990af150a 0x27ec09a89f70016 0x80e4fe89ed0012 0x345c4f680090f75) (w 0x80c4f542058676 0x244f642038bee 0x1adc3dc903e8447 0x12a42fb820313d6))))))) (q (q (q (q (q (q (w 0x27ec09a89f30672 0x27b4004800b215e 0x2483489fa8407 0x27ea101c20313da) (w 0x20fa111c1350446 0x35dc4f589fd150a 0x1cf44f889ef1b9e 0x27b400489fb0016)) (q (w 0x410a111c22313ee 0x80c10285fb2156 0x244fd81350446 0x93408e424193da) (w 0x1ee47e089fd1096 0x27cc101820511ea 0x2c85789f113de 0x27b400489fb0446))) (q (q (w 0x3f0457f8b648447 0x88c4fa88f513a2 0x80c4dc82050a22 0x4d44fb800b215e) (w 0x9044f6800913f6 0x1a5434b86628407 0x81439b83dc840b 0x39340ad8684840b)) (q (w 0x56e15383ed0f3a 0xf1a111c6790da5 0xd620a3c147154a 0x49430942418262) (w 0x92e15390e6824b 0x171c128c2cb0de1 0x3eac0ac8f7884ab 0x56618b8ae107d6)))) (q (q (q (w 0xfb2134c63906a5 0x2da137c2a70656 0xeb43eb42938c6a 0xfb40bf80e685ab) (w 0x39e3a180051cfa 0x4dc37f8a9f1601 0x1b347b242e58e96 0x137c3a58c5f0ece)) (q (w 0x2c043648d0a85e3 0xbc63a582e505e2 0x191c2d583e10da9 0xbc4002854f09be) (w 0x32c17e42f18e96 0x1d9a17bcd851782 0xca180c74b1a4e 0x16ac14681690972))) (q (q (w 0x142a8817f07e2 0x1af43a586471602 0x11c51e43058d76 0x4c60988360808f) (w 0xe34629423b8476 0xfac06c8faa860f 0xc7618b8d2f0f96 0xc9e3a0838d0e31)) (q (w 0xb639a8d6b0059 0x1cd40168cbf17d5 0xcd62e98a7a805b 0xb9c171832b0369) (w 0xf9443041b586ee 0x2c9c59587ae8683 0x33321a4c72b0687 0x7660ec8cef15c2))))) (q (q (q (q (w 0x1cac6a3804f21d5 0xd361d88cf0809f 0x11ea1aec2b108f5 0x11721bcc3750346) (w 0x15e45a74035806a 0xdee69783c701ae 0x29a21c2c3531cc1 0x2f848034397814a)) (q (w 0xe9609f80091376 0x391c1d28ac901b5 0x401a0b3c16707be 0x33e21d2c13f0012) (w 0x419a098c1990262 0x2a4432190bf0266 0x5821d7c085181e 0x7441af8359025e))) (q (q (w 0x3b41bb8b931e2a 0x5861d7813f0012 0x195433c8cdb07a1 0xeee3458e3c8773) (w 0x19343108ea11191 0x11c1dc80850132 0xeec05290b7144e 0xebc09f80091452)) (q (w 0x7fc3c3861e8773 0xdbc3f184728777 0x28b404f80a50666 0x3d54155830d00fa) (w 0xee40b085b113ae 0x4fc00480ed137e 0x59c101833f075e 0x2b1c2948cd6813f)))) (q (q (q (w 0x141458f87cd019a 0xdc41b7803901c2 0xaac1868333134a 0x275c2ae8f551426) (w 0x23ec10182d11a52 0x54c4df81671ec6 0x22e40528fa90e8a 0x27c00580090026)) (q (w 0x176c1dd85dc81c3 0x19e43a285e520f2 0x194c54785d882a7 0x28a40a980130c32) (w 0x2c004816701c2 0x16aa0b0c071013e 0x237c03584a109ca 0x5ec70483f10552))) (q (q (w 0xc346a9836305aa 0x4c10189d71eaa 0x59c0a98a2d0c5e 0x27c0058009137e) (w 0x1a3c03882d10022 0x38451481610d1a 0x1d2404f800b0012 0x2c00480ed013e)) (q (w 0x361c2424011813e 0x4e6e785eb0e8e 0x23346078b8f2015 0x42dc5c28709027e) (w 0x4406f8a2b008e 0x28a04fca27145a 0x3d9c04f40a38762 0x53c4eb409f9426)))))) (q (q (q (q (q (w 0x28ac516809f18ce 0x4c07689bf0022 0x59c10180a3014a 0x2fc2d98184813f) (w 0x4d409f80111456 0x27c1018d3313ae 0x27e0b380ed137e 0x4439e837d0589)) (q (w 0x2409f81350016 0x1c3c833409f813e 0x3b4004813f0016 0x5dc03e89d68147) (w 0x28b48038a29137e 0x80c19f813f0012 0x1f6051809f02ce 0xdf439e800b0589))) (q (q (w 0x1f6008807d0dda 0x3bc420b80092129 0x319c85489d681c3 0xf443b18a2710fe) (w 0x28945158a29137e 0x28c65a820310ae 0x27c0b38479014a 0x4d409f80bf0012)) (q (w 0x87a008c01100fa 0x65c848407d830e 0x28e19c8b0a813f 0x19ac12283471121) (w 0x101c200888481db 0x111417e8c3b08b6 0x7242dc80cb019a 0x2eac2bb40cd838e)))) (q (q (q (w 0x54e2b18c6a829f 0x183a0b0c01114d9 0x266a0b3c6110aa6 0x52c38a41779ab6) (w 0x61e19c80548297 0x116c22b821d0159 0x2aec4be82d91792 0x21ec44484eb12ea)) (q (w 0x293c0d48b6510e2 0x29444d589dd138a 0x37c0088021120e 0x26ec48883a4815b) (w 0x71e28883231e06 0x28c47a818f0499 0x4401083a511c6 0x4e0e380130a22))) (q (q (w 0x47c6498d290499 0x4401085110026 0x28e0048ffe8027 0x4fa0c7c73115f5) (w 0x28aa051c0110146 0x26fc4eb8a2d179a 0x1e40d88176838f 0x28c1628363038e)) (q (w 0x22e4023830b015a 0x17dc00880210566 0x32d439885111642 0x17c43dc80df0bd6) (w 0x144464c8013031e 0x1e6009879b0026 0x1e410185110ff9 0x1cf40c140138026))))) (q (q (q (q (w 0x284c004813f0406 0x45441a40798026 0x1cf44ea81ef061e 0x11c50b852f026a) (w 0x8403c82b3027e 0x2c3cd89a30022 0x1ee40098a130012 0x4d400587b9044a)) (q (w 0x4c5098009027e 0x197c479870880f3 0x29402390b50a5e 0x285c09a8a1d00f2) (w 0x284c004813f0016 0x4e416240ad8026 0xe340568a190bda 0x4d4005873d2156))) (q (q (w 0x4c5098009027e 0x1e4834824c815b 0x284c004800b027e 0x440108013015a) (w 0x197c2d88d8c822b 0x2b44ea81151432 0x11c03c80a5216a 0x4fc0058135143a)) (q (w 0x840098a130012 0x2c4c4f040138022 0x219c2ca8a511572 0x440108c0d15ee) (w 0x14bc004813f026a 0x11c052855f0026 0x32d46088c8280f3 0x4fc39e80110306)))) (q (q (q (w 0x4c023852f0012 0x1e603c87b900f2 0x846e08aa312b9 0x290c00889db0e7a) (w 0x24005813f00f2 0x14429940798026 0xab4516811f1ab2 0x44010800b13ae)) (q (w 0x1a8c1d2405180f2 0x2b600586ed1172 0x1d24056855d00a1 0x14603c8a270a1a) (w 0x294861875900a9 0x219c2bf80130862 0x2b60088021000e 0x1a642628bc906f1))) (q (q (w 0x1fe5ab879f00fe 0xbec07883991af5 0x3b8c35780cd0522 0x1e843fd887f1132) (w 0x3b4072841f00fe 0x4c0088021055a 0x10d454d407f861e 0x4c0088021055a)) (q (w 0x26fc19c807f171a 0x1418784671146 0x60c162820306c6 0x8415688fb008e) (w 0x1cf45148d590022 0x269400984311ece 0x37c515857f1e02 0x1fe09a8a2d19fe)))))))) (q (q (q (q (q (w 0x33fc03f875b0149 0x28a40238a2b01be 0x1fe09a8a2d0026 0x322c052852d1b35) (w 0x1cf4516807f0f72 0x1fe5148013026a 0x275c09f80ad00a1 0xb451640ad80f2)) (q (w 0x2b43dc8a2b17ee 0x1fc09f80071132 0x28a400980110042 0x1e603c805113ae) (w 0x157c1cb879b01b5 0x10c4023805100f2 0x1efc02740518026 0x440c38020809f))) (q (q (w 0x26fc1898b4a80f3 0x26940258c711eaa 0xab40098431008a 0x1ba4008802106d2) (w 0x275c05280790bca 0x4fc00480510e8e 0xb5c515404b826a 0x1fcc0dd8a9904b2)) (q (w 0x10c47aa853303f2 0x4401080070f9e 0x26fc01c89d70626 0x40144d2801315ce) (w 0x4fc00480510bca 0xbd40254079826a 0x1e4028815d0676 0x10c437680e08097)))) (q (q (q (w 0x4fa03cc04b0026 0x31cc61a8079009e 0x1e63988051076e 0x28a03fc04f00a1) (w 0x244eb89bf061a 0x1e4101807f027e 0x1e60258051161e 0x2403c80111e21)) (q (w 0x144116804b027e 0x1e4834816080ff 0x3c4203cc07f00a2 0x12c3a480510b4e) (w 0x1e400580091172 0x12e633800b8022 0x28b451383f9008d 0x1ad2028c04b0026))) (q (q (w 0x85c4668b8f05d2 0x42ac1c082070522 0x2c0088051027e 0x10c40258f67145a) (w 0x310c09f40518026 0x1ee406f8a2b0d26 0x28b40288397008e 0x12c513800b0026)) (q (w 0x2eaa03cc02d00a3 0x1c3422a88cf10da 0x84494863306a6 0x106c27b407f8022) (w 0x2304576886d0e1a 0x22cc0e1807f116e 0x80464f8bfb17b6 0x1e405290b718d6))))) (q (q (w 0x26fc5148bbb008e 0x1fdc699813f1ab2 0x269402881350e8e 0x4401088fb144e) (w 0x4c025800b057a 0x14683481388043 0x12c0058a43148a 0x29440288a5880f3)) (w 0x14609a804b0016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,74956278805445373977673746),(1,130857454854345),(2,16980213949),(3,229256563482677),(4,16711131221),(5,2039988),(6,309519165776215360380472844292),(7,1153060608600187061),(8,2039995),(9,2039880),(10,32644797429122588878479401),(11,2804229382568962916361),(13,2804202359321729925138),(15,99135717566478937183559705),(16,16711352404),(17,12544168813478042574885),(18,3136275286093304504340),(19,1787965339641208836),(20,15503794345),(21,1148544913673625783),(22,2089201),(23,1085498367181136041),(24,1327255),(25,13825851550),(26,222852783929093840212819329028),(29,99141657449598617896943640),(30,145140366901257),(31,145140367032329),(33,11275534473),(34,13423018121),(35,90),(36,186925366026317),(37,2040033),(38,1013419879603437721),(39,17114833127),(40,1139547602439454822),(42,1008898684031033397),(44,1842014031989407748),(45,139104127639741),(46,136905305038960),(47,210472778704296257388619669508),(48,633898146455049156085320908953),(49,6815701749346197538292087801585689),(50,17114603703),(54,13691617436),(55,16980517099),(56,15772115115),(57,9445818464107209760937),(60,1139547602036768864),(61,222656339492894),(62,23576193511987594215571486),(64,855785096552456355),(65,1327263),(66,162),(67,8892371076208338976932),(71,1148557009375469758),(72,139100503318692),(73,101167217844376),(74,1085478022457639065),(75,9445872508951267451049),(76,1071986469458370723),(77,1085491220020011161),(78,140754603065531),(79,128654538793125),(82,17047691390),(83,269898736994262759649197719572),(84,15532383704339938705427),(85,3615976216345994240025),(88,1085491216932651161),(91,23576857594774246886965252),(92,2576175528250441160254814041767940),(95,15704498285),(96,77380587588802642001068192),(97,1724947384008138837),(98,10470228117),(99,12080873621),(104,1148557009845354684),(105,8523323608043005337753),(113,9445818456957162692761),(115,9335065923376129704105),(116,5192925807338940083696526493966421),(117,871611341558262914637089013792),(122,4612100382032457539620),(123,1860038329325281306),(125,4685981960857706684457),(127,115463631965613179963539496),(130,589434359556551355856637548077211856322564),(131,484616424981911408774748528937828031356932),(135,1085491219281592478),(136,119989835609852520901795844),(140,38388006967741344731799556),(142,1022576859644963050474638360630),(144,10330451431642890444808),(146,22971841336692315527487492),(147,1076489519061459095),(148,237712598388891330330898038788),(149,309519166034514816707214950404),(150,102816619602077),(152,855786744746107031),(154,16980582641),(155,9335137999664214417616),(159,16913473660),(162,210015244001311),(163,1148557009375445175),(164,1085491218744803481),(165,17114652855),(167,3925104039154940570281125909441802946197266436),(169,4685936919366425239625),(170,76473450493249244173508768),(171,855787295844081823),(172,67707446803754949526552728),(173,5192893616968946868771200611819689),(178,72846340961476386118508697),(179,60149798141751235799932432834730622980),(181,264946674236686412472698241028),(186,14094609578827983323160),(194,486442639517196329),(197,8892344074404199923865),(198,1153061708514451639),(200,8892344074404938490016),(201,128451984121095870547787811),(202,1035923583082487973),(205,38388006895682099278700597),(207,1342130966160039973),(210,140754603090103),(214,10773132750418941878306),(215,139104396083381),(216,3615944677404438863897),(217,8892344068355275432072),(218,842272647664648340),(219,139104396075212),(220,1715923141249425434),(224,3383611),(225,1612358492499599401),(229,1085491219281666229),(230,9445818456959310561487),(232,11476992165),(236,129208119910569),(237,1148518522038804630),(238,9445579739237602009241),(240,1040435979876753583),(241,12765628835850292469837),(242,1035923583082487970),(243,574473698879455158262861996185),(245,106394881037526130674597920),(246,1346612574749343748),(248,1711436585125765173),(249,102816686727318),(250,167680758104094),(253,140202833838233),(255,100067035119783),(256,1039908021006615114666025058308),(258,17114652897),(263,140754468380841),(264,110513066680473),(267,14094321380897424662612),(273,72846488553457669969150128),(274,9408979020254696702133),(276,1139539911093215405),(280,9372063008608361037918),(281,9408897950511454011578),(283,130307162087580),(285,7600914345114155171991),(286,4686036005155968368732),(288,855786744947368087),(291,1657386792661942317),(292,208915598319661),(293,8892344056810604667033),(295,229255355883570),(296,14020088505350134079525),(297,851275448470241443),(298,114861087508179586424184885),(299,1080961229026295973),(301,945824577541238800366258470942),(308,14499703851815465615364),(309,1720444884227596335),(310,1751961284318208030),(311,9445818437715709305001),(313,124828527693225132896780379),(314,1720571878760570927),(315,886454532439454422123831173156),(316,210015244501039),(317,136351925583923),(319,4259615214640475691227882720300812500637859844),(320,4259935082890376304497749189890512982605242372),(322,140754603040999),(327,14462819373070820950046),(329,2535581007851443782699451441971204),(331,1369121227842879528),(332,1369155862660497452),(333,1369155862660481064),(337,77380144848943669944098985),(361,3416445),(362,13825990843),(365,102816485294239),(367,8855513644349353476263),(370,76473450493249244576219324),(376,9335137999664214425790),(377,1612358493171146790),(379,3456788386330035060783271328283228950782746628),(380,122608164495519),(383,11437553315291882373142),(384,76473450484242045321576608),(386,1139543212916842721),(387,139104396075189),(396,856686849419560108615469981700),(398,8264997132317454934192),(402,7010587002960048496790),(403,139104395632809),(404,136904701304985),(408,1153060605378625719),(410,117582129842010981845622814),(414,1747438439814627332),(416,192969525542942),(417,17181958379),(420,17114833131),(422,1148547113099706555),(423,1603340845535633449),(425,1769956437951479812),(426,633898146676459634461542580398),(429,103366643802266),(430,14647012061241271402500),(442,1783467236833591300),(445,1148528418180472985),(447,918837140468826260),(450,277323052425806766473933455364),(451,1153060609002799291),(452,13691756725),(453,12147990681),(455,77380587593328784301293728),(457,1153060608666935469),(458,1139532214109118621),(459,2080894),(466,1144052860529279206),(467,8301962678058911924377),(468,1823999633479925764),(481,1148547110146531482),(482,9408924974859540881584),(484,1058472919918264490),(488,4686036005156035502171),(489,139103322218685),(497,1535786851125076009),(507,27716444195),(509,13208985781440727531558),(511,3136257270044453732370),(516,195717969240100),(522,3099404326940413845573),(524,123708951306390),(530,1468229558850871362),(532,226505570033684),(535,126457260597407),(539,224855362748446),(541,213860246470686),(542,217708537167902),(544,1144052860462170342),(547,8560329705424172949700),(549,5030631862445380626379100524970136),(552,74960263815619088436625428),(554,215509513912350),(560,1751936541212688388),(565,104584111088182680569307202),(571,69520023853918551547330713),(573,1787965338231652356),(574,69786640229296210093274538754003320836),(575,1663173),(579,1008927826593300680),(583,1603340848153141321),(587,1657386792527847503),(588,15827743316089871400992),(590,2576101250941131395784070798860322),(592,16913244333),(593,1769950939722170372),(597,1823994135250616324),(598,127244054709397895025958953),(599,1040445327000658083),(601,129758144356522),(614,12396644407632502292552),(616,12396716473473078771788),(617,127007083389097),(625,2877899259225504448536),(627,846777347005030560),(629,3547445),(634,140203773485214),(635,314460346836157933512206548996),(636,136905372377241),(637,9445818464107210006697),(639,140203907703009),(661,139104395993275),(669,61146779990770796011112817503074746372),(670,1711436583984865309),(678,216060678782980),(683,1144046262788374758),(693,115457101678586854822494238),(696,1765463286167887918),(702,12544348973407935045657),(706,4685968444563615367218),(711,68623626614880074489707731788935684100),(714,12987016787982040137801),(715,77379554494593662170136752),(716,8892389113150460780705),(717,846779545692635291),(718,100617462005913),(733,1612349146650714147),(734,1117021365884412015),(747,1711436585461620827),(751,213861655527428),(752,225328059175747842285173432324),(767,572019282264440900),(769,130857454854302),(771,208915598368813),(772,16980467937),(782,3615841094063320653862),(787,107598382906339412232339474),(792,382843905034723349),(793,7707630123940124130319797833916420),(800,132507057873052),(801,139104127639708),(805,138554573168874),(809,138554573168797),(816,4612172458870365184074),(821,13355929156956256428111),(831,132507192090782),(832,1085497267669508265),(834,132507192058014),(844,195720250826797),(845,1603407919570575428),(850,17114685665),(851,140203505017057),(852,22971398560786952654913540),(856,8518926508086080329871886211514372),(859,486445390779555913),(860,1711436585058967637),(864,8892407127548030836895),(867,72846525401904322818277536),(869,25692219515670119061798916),(878,28991832114),(879,1747458785141817348),(880,960749069052707266935260413956),(881,22971214034791723016847364),(885,12282306713),(897,1139543212715376827),(912,1116992775226982457),(919,470968576210648948470537901301102757003268),(921,1860122998029598818),(924,29622261658783013325389849),(935,486442641530585108),(936,1711506413509763132),(937,100065961246871),(938,131957099847791),(939,208922913775708),(944,4612194985665668808784),(946,93090424309049696622772249),(949,15532464787827211018276),(952,3252489),(953,3579091738696364564505),(954,240187873819958730494038016025),(958,15643064168782196015123),(964,102816686710948),(966,28454961202),(967,28723396658),(968,3514715),(969,17114603710),(973,17114800281),(974,9445818436615727816864),(977,1711436583582261277),(979,3514649),(980,3547417),(985,3547451),(986,3383643),(988,17114800363),(992,3416411),(993,3219749),(1000,3449129),(1001,210015244394575),(1005,3219755),(1009,27985199154),(1015,3121493),(1016,3449141),(1027,3219787),(1028,563009331613106212),(1029,209463139803204),(1031,3219773),(1034,123156108107928),(1040,102816485245081),(1041,1148520721666203814),(1042,4612194985665333264454),(1049,3481929),(1050,27808430067875769167003668),(1052,594280739470767423107560603733),(1063,3449173),(1070,1535779156154605642),(1078,3514721),(1081,1013420429359358105),(1086,15532644931812305838116),(1088,9445818463007429746864),(1092,3383659),(1093,3416427),(1095,3481963),(1098,196269000269892),(1107,28253634610),(1110,55617229322867031479206024),(1111,139100771770522),(1113,1603350193733214249),(1117,3984978651815535370293),(1132,113261980065945),(1133,140200014946454),(1138,104465954169001),(1140,9445881522748665897143),(1142,14094924830806597451855),(1144,15975263202939601338387),(1148,127006143865001),(1156,131407411994782),(1158,1531292598890307604),(1164,3984938126017167007817),(1172,1711436584387567645),(1174,132506654941367),(1176,4612172441275964235802),(1178,13423149193),(1182,130303403532450),(1184,1720444882952609847),(1186,131957099831405),(1188,195720318378052),(1190,208915598770273),(1194,13355951675504417628234),(1198,3800412125288628396052),(1200,11437553315291949621286),(1206,139104395993269),(1208,1612358492768493638),(1210,1630365194897940554),(1220,633897843965317322347101356189),(1224,8560194570494699405465),(1257,1085491218006483097),(1279,13208440770560141156425),(1282,1523770),(1284,10470252695),(1335,3121509),(1336,187475122028636),(1341,1720444884026351671),(1342,104466155479194),(1343,3383607),(1347,8633932013241286017178),(1351,1071985916615409820),(1353,441399497290301460),(1354,21140095026),(1356,3481957),(1357,59380205125682),(1358,186926976696405),(1359,8892344075504718577821),(1360,563012081935884361),(1368,1810629),(1369,38387453497865136886964274),(1371,37783101322573159217193033),(1373,1630365194897940522),(1377,195720318345252),(1378,1603335349118509092),(1379,3383655),(1392,13825990839),(1396,1711436584387829820),(1397,572015983461122098),(1398,3383679),(1399,3136275285543548690457),(1403,3416405),(1408,139104396091548),(1409,441399497290186772),(1410,27716763698),(1411,23958667314),(1416,3514709),(1418,4058747620857481674793),(1420,140200283381914),(1422,77380587593332631518388400),(1425,140203504967863),(1426,14056855885013754445856),(1428,3137917),(1430,6936804533558607257673),(1431,101167217803416),(1434,1139515171880214682),(1438,1157529570389729434),(1439,4686036005156035461182),(1440,1603350194404778020),(1441,752757008528485587979675664392),(1442,441403346721996836),(1443,210015244378174),(1446,1040455223880523926),(1451,3416421),(1453,123708883976353),(1458,1603343596931948585),(1460,131405465510039),(1461,1040432681274597526),(1463,132506722296015),(1464,1724930340504166426),(1471,139100570427540),(1472,1085491220154228889),(1477,11363577186163292930067),(1478,508965588677738546),(1479,3481969),(1480,12544920987185862844436),(1483,139103322218668),(1485,1139534415682797725),(1486,104465886945446),(1487,1085495069048692899),(1488,70126220762173494508462216),(1489,1720444884228071486),(1490,136355617038435),(1491,25569280050),(1494,1040455222470893721),(1495,131956429430987),(1497,209463139803156),(1500,1531274456545533977),(1503,4612194979067458134084),(1504,93696436745360302324047897),(1505,140754603065527),(1507,9445881487010645278889),(1510,508965585322131497),(1511,140754603040951),(1515,1711436585461260333),(1516,1711436585126076501),(1517,1603350193397932105),(1518,9445579743086698168480),(1521,13577312604388260913200),(1522,13577312605488510935113),(1525,17114587310),(1528,210563725279268),(1529,486442641530626068),(1535,130857387475127),(1538,563009333626634290),(1539,13134590733973237112873),(1541,1720444884228071518),(1545,1711436583985127484),(1546,4058747620857481699369),(1550,1612349146650828835),(1551,13356212885382383886434),(1557,115463853326510728799469599),(1558,104466155389086),(1559,441403346721996850),(1561,1603340847884443689),(1563,1531277205727518793),(1566,104465886994601),(1568,72846488539946319787458718),(1570,4612122919274463854624),(1574,4686036005155095937084),(1578,14020088499305101828141),(1583,9335137999664952705249),(1584,9445746396615687798937),(1586,140204712902839),(1588,9408852909016816779440),(1594,15101321390),(1596,486442641530626098),(1597,1071984270166532259),(1600,572019281996005426),(1607,1657393389933281360),(1615,3449189),(1617,563012082002993225),(1622,3121499),(1624,441403346722037796),(1625,267415602438437107638873694244),(1626,15705358435),(1627,140754468700347),(1628,8781713157804248031390),(1629,3615976216346933764137),(1630,8892402629997261234345),(1633,38387564223372723652878391),(1635,127006345191574),(1636,11585127268431583174682),(1637,1715931938080702502),(1642,4612194985665668546608),(1643,196819964190758),(1649,13577366650332568428592),(1651,1058450378654703779),(1655,129208120107174),(1656,1148547113099706558),(1657,4686036004055584063548),(1658,8560118009301033082917),(1659,1711436585126076507),(1660,855787295844130979),(1661,486447589332951090),(1664,140754468831419),(1666,1058450378654703791),(1668,14020088508102268952667),(1671,1720444883153936415),(1672,8389402717),(1673,1720444883153903647),(1674,4612194985665668710460),(1679,1711436584387518493),(1680,1071985917487956135),(1681,1144045712696983711),(1686,65289410679062857581273236),(1687,104465887043737),(1695,14499618266382263214146),(1700,11363577187812560371741),(1702,1711436585461309493),(1705,4612172440176251281444),(1713,140203236188329),(1714,25703497778),(1715,572011035054530615),(1727,196271215050812),(1733,1008921229187940551),(1734,4685968444563615342645),(1738,12544222869319833788441),(1739,9445872508402115453085),(1745,13208440772759499759657),(1746,14093884491596361588791),(1748,12987070831177568460873),(1753,11363577187812761837597),(1756,1085496718383702214),(1761,231454378844210),(1765,229254751510547),(1768,1603340846676647972),(1771,15906611389),(1772,14094897809208430526543),(1773,16644915299),(1776,1603343596932210761),(1779,132507124949193),(1789,24092885042),(1790,1531274456545533971),(1797,1878069770264944690),(1798,132506923622601),(1802,855785096552505507),(1805,12101392913613734617113),(1806,76776087821495289244254268),(1807,12765583799854018551837),(1815,104466155479210),(1819,139100973129898),(1820,140204712616106),(1823,1148548761762881719),(1826,102816686727321),(1827,12550856857),(1834,34156213174252132622835785),(1838,1711436585126027349),(1839,563012082405703748),(1841,208915598680141),(1842,195721459228708),(1843,139104395952309),(1845,3984938119418889019417),(1846,1720444884227645487),(1848,1711436583582212125),(1849,70124486750212318741995656),(1851,94569275646117),(1853,103915929772194),(1855,140204713017531),(1857,13691756731),(1860,1153060609002799285),(1863,12765709898993914953754),(1865,9335137998565105336489),(1866,1139540463198109877),(1867,1531277205324603421),(1869,38387453493361539474391072),(1872,1878069771338784859),(1875,70125667467947571359842456),(1880,9445818463005819003055),(1883,104465886920866),(1887,104465886920857),(1891,57495804322383866304505198210952896531),(1893,1153022121666224288),(1899,102815747006615),(1903,103366375415972),(1909,8892402629996791333040),(1910,9372063014105919160488),(1911,24361320498),(1913,7600900822769125843102),(1916,228706942173246),(1920,16980582553),(1923,1144028117624897718),(1925,4169446102447296012329),(1926,121508182917277),(1935,905332938790838430),(1945,13577366650333441122352),(1958,4685981960860928294960),(1961,69823694150352510267965598),(1965,9445818436616130519200),(1967,3800443657084029296693),(1974,1711471770638966869),(1976,1085491220154286233),(1978,11585118262331840045098),(1979,572019282264277054),(1980,927842690590482582),(1981,1603350194001715241),(1982,9445818456959444811977),(1983,104465887043750),(1984,1603350193397997645),(1986,633898146565729629323939766447),(1988,4612149942521025634345),(1989,563003836001329229),(1990,9445746379021354344601),(1991,8892344056810403340448),(1993,68726657818669),(1994,8892344065607100440745),(1995,12544168813477774123045),(1998,12752183465),(2000,2974053),(2001,227055728287797),(2002,4685954936510895005737),(2003,9445746397715199762592),(2007,126456052408487),(2013,7010609525906256240800),(2014,1080995317913796767),(2022,72846082639502610794053768),(2024,441399497625845796),(2028,563012083211010128),(2033,1035932929870848162),(2040,463921344858890290),(2045,10403119253),(2048,382846104058011673),(2058,4169459615447751761993),(2060,14131052738358679404629),(2063,139100503318676),(2066,14056990994651775721527),(2071,1085496718316200105),(2075,3615976216345591562265),(2076,1008910231185637528),(2082,227056332267573),(2085,113261980008599),(2090,11363577185613537116185),(2093,13355938164705535516714),(2101,1044962120968954014),(2102,846779545894019226),(2109,8892375605648972603550),(2113,138555110015085),(2118,16644636741),(2119,1612350795918270511),(2123,8892389116999288594608),(2126,1153061707239088311),(2128,1630372891680661578),(2131,9445809449759787311264),(2141,17114448063),(2142,4612172460519766843466),(2143,1058449279075770522),(2144,563009333156814868),(2151,102816619503766),(2156,9445746396615688134809),(2157,1139543211976859801),(2159,29621818855851105423106098),(2162,9298244510966770606236),(2163,8892344056810604724377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475458 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14429780e91071 0x16c42d980790abe 0x1cf409a832f165a 0x11c0098431071a) (w 0x84004813f014a 0x1ee411240138016 0x2409f81350026 0x4e025800b0042)) (q (w 0xca44a68b29042d 0x443cd80a5074a 0x24317804b144e 0x3c04009805d027e) (w 0x2c00984f90026 0x2e76b8c2c8013 0x2a1c11a80671411 0x4e1e08cc68023))) (q (q (w 0x296c5298ccb0ea1 0xd8c0b18e3f0caa 0x66467c8c2d06c2 0x6ec00981e5196a) (w 0x4e00483c10612 0x278c6848a6f1ef5 0x299c52d89cb1492 0x433c00940218012)) (q (w 0x2a1c00882408027 0xf040988b9c8023 0x298439b80208097 0x11c25c8687213a) (w 0x140c71f40518012 0x1a4097837f00a2 0x65c0af8a091de6 0x44098800b0096)))) (q (q (q (w 0x208c59e83c10026 0xf0400980110262 0x2c5f5909c8017 0x8ac1418eb68017) (w 0x2c04683c10476 0x440ed80848023 0x1c5c682400b8016 0x32b4293401197d6)) (q (w 0x186c08086f308a6 0x4411783c306c6 0x1622008c04717d6 0x3a8485e886708d2) (w 0x3645b540138c72 0x83419b80448097 0x17600485fc80a3 0x294a033c0090bf1))) (q (q (w 0x244d840798012 0x28e00489e280ff 0x287a052c009145d 0x2453340ad8012) (w 0x36e0048a60819b 0x296a06fc00913f1 0x2448940e18012 0x3a60048a4881cb)) (q (w 0x2e92076c0091395 0x2477640f18012 0x47e0048440822b 0x112a097c0092105) (w 0x2484641318012 0x4e60048450826b 0x387209fc00907f5 0x246ed415d8012))))) (q (q (q (q (w 0x586004823082bf 0x9ea000c0090001 0x2439941638012 0x34600480d082ef) (w 0x16f20c1c0090e41 0x150465140098012 0x63e06b8324830f 0x23a20cbcb0121c9)) (q (w 0x1d0c04b41c78e4e 0x72614582de812f 0x6920edc3171ef1 0xecc61e41a58e6a) (w 0x7600e86ca83cb 0xe3a0b2c5ef02c9 0xc6c23b41ef8e86 0x6600c805e8407))) (q (q (w 0x18202fc0691311 0xdac05c40618e96 0x2e6731863280d3 0x56a103c5371d8d) (w 0x1514009415b8656 0x26604c80848027 0xa6a0adc5e902b5 0xa2469740ff81fe)) (q (w 0x4ec07c420d8b3a 0x51a07cc33707ea 0x36a09dc727031a 0x720a3c0e10c46) (w 0xae42f040af815e 0x6363e087e30a4a 0x1f040c6845b0a45 0x85e0168146831b)))) (q (q (q (w 0x28a112c1631565 0x148a115c2ad035e 0x216c1ce839f0e5e 0x11c29788a70b0a) (w 0x18840a3822b0012 0x18ac10b8397014a 0x39407080e90b66 0x1d0427d422d825e)) (q (w 0x37c2d98d668463 0x170c6a4423b872e 0x2f442787f109e2 0x32ec49680ac8483) (w 0x387a122c6eb01da 0x906297824110b6 0x9046ca816b10b9 0x11c297824500fe))) (q (q (w 0x3a4072839d073e 0x1612120c62b0b66 0x9041cb824d8b66 0x2b2120c23b072e) (w 0x41144388ac51bce 0x188411880ed0352 0x90612086550b66 0x1ac73b859d0189)) (q (w 0x56c37f813d0aaa 0x1d041c68091203e 0x8b411d82410146 0x51c10b80a50456) (w 0x1ae31080e1025e 0xe5c0adc55f008d 0x1ae10b806b01d2 0x3a4c37f8683090d)))))) (q (q (q (q (q (w 0x85e3a0837d0462 0x8ae074855f15d5 0x3402116cfa501bd 0x51c3108a050e82) (w 0x27a035c12f00d6 0x212a04fc35f06b6 0x2dc438440f781ee 0x157c10042318abe)) (q (w 0x8ee7fd809e8403 0x38ba03ec27100f9 0x1440434241842a 0x100c6174051854e) (w 0x2f0c0e48ebe84b3 0x7263958c65076e 0x229c465860514f5 0x9ee016839684e3))) (q (q (w 0x42ec634427184e2 0x1bfc5cb82a5078a 0xcd41cb42838e96 0x42c1b1833d0506) (w 0x9c41ab83510236 0x18ac31480e50c42 0x229c46586dd0f66 0xe6c04783968237)) (q (w 0x57c023811b0732 0x58c50280df01c2 0x1fa047c06b028e 0x23c097411b861e) (w 0x16847ad8032811f 0x317c36c88810d82 0xdf437f8b97054a 0x1d0c37d42718e86)))) (q (q (q (w 0x334035862106fa 0x87a047c08f017e 0x153c37c428384ca 0xa6e3a58289800a) (w 0xa7c14d85970dfd 0x4bc3a58c750766 0xa6e035808f0c42 0x13643418137025d)) (q (w 0xf4c09742a980d6 0x2b44ae80788567 0xbc428580bb0d0a 0x6041e785a500fe) (w 0x281405184df02f6 0xdf41c680050602 0x1ac3a58621025e 0xace03582b30536))) (q (q (w 0x2ec2dc8fa30851 0x2814154807f00f2 0xeac57080a30642 0x3841f88bdd07ea) (w 0x23c29682b30e96 0x1ac0978b97054a 0x2ac4b680a28553 0x60403f83ab140a)) (q (w 0x5ec34280790b72 0x281408988ae8157 0x2ec0d480a7055a 0xc7c18b80ed0146) (w 0xb9405583ed0616 0x5ec0c085a100fe 0x2e5c2a882a50552 0x23c070852d025e))))) (q (q (q (q (w 0xacc14d806b0e96 0x23c37f812e811f 0xacc310806b0e96 0x974129406b814a) (w 0x1cfc04286fb03be 0x4041af408f972e 0x1f040c68525140a 0x412c18140a781ca)) (q (w 0x3a5405140ab83c2 0x11ec423412f8626 0x51e0358146831b 0x77e3a18b970b5d) (w 0x79a129c5131a59 0xa9c04684d71882 0x1a0c0b2425d8bea 0x17d4153828b03ce))) (q (q (w 0x142ac428b812a 0x143c26f85a901f2 0x41aa07cc2a71ee2 0x3fa044c089011a) (w 0x1acc123826b03ea 0x91e2b285630e0e 0x3e3214dc39103b9 0x1b2130c2a104c2)) (q (w 0x1d0c0ef805f0912 0x12240ef405f972e 0x77e3a182610c9e 0x9565ab82d304a9) (w 0x1e2154c029023d 0xaac2af8c810052 0x36c051804701d2 0xace0c180df072e)))) (q (q (q (w 0x428413581a30939 0x29ec2e386990c22 0x21c444786ad1816 0x1e3454d88991192) (w 0x9ae15587e3160a 0x77e0c081df0c95 0x7745cd829d18e9 0x7763a1864300b6)) (q (w 0xacc28c81df0552 0x1a940ef42b38306 0x16c460242c58a32 0x34b2168c28500f2) (w 0x13d40f540c7818e 0x21b40b6817907b2 0x14c416885d71182 0xaac066804701d2))) (q (q (w 0x144c063416d8146 0x1884329816d018f 0xacc16280df01b6 0xacc1a4830b0306) (w 0x41c47884a282db 0x30742e3882705de 0x104c205846b027e 0x2e3443f88710f22)) (q (w 0x2c143c786dd1536 0xaac072852f049e 0x29406d80790cae 0x384325815f009e) (w 0x11c16280e902da 0x37c0c184310566 0x3a2083c0a30c42 0x33432586a5030e))))))) (q (q (q (q (q (q (w 0xd24070413f81b6 0x1884052813f19f6 0x2b406f80a30556 0x16c070413f820e) (w 0x99c3a18abb1f1a 0x2f9435680e90522 0x2324466888b171e 0x16e31086671cda)) (q (w 0x2d5c57b80231ba1 0x328c29b80468047 0x5b605680db019a 0x29202fc64500bd) (w 0x143c0ef805f02da 0x61c052405f8302 0x36c07480cd02db 0x29409a802283d7))) (q (q (w 0x41c05680a30c42 0x1db409a803a8047 0x2f9468986650876 0x8c41788991192) (w 0x37431081e900b6 0xe5c02f80e90996 0x36c0c180df027e 0x17c0f58107015a)) (q (w 0x8e08380ad0306 0x173201dc1d30109 0x327c02dc2d304a2 0x16a02fc8cb1192) (w 0x46c051405b96ae 0x97c109410781be 0x46e02085f51ce6 0xa9c58087410535)))) (q (q (q (w 0xa9c08d8134827f 0xc2c0c181070046 0x1e42d88a9a8237 0x1b0c27f83cb0112) (w 0x16bc3288e8302d2 0x4fc31081910d8e 0x1d2c13089d30302 0x143c15390e71bae)) (q (w 0x37c05182ab0236 0x41c18581830046 0x15044058bd88113 0x4fc0668621014a) (w 0x46c0c181070046 0x1ca011c08901d2 0x153445340738516 0x53422a856b021a))) (q (q (w 0x1bfc1508b968113 0x97208dc7431f1a 0x338a045c1650116 0x1b8c3f38075052e) (w 0x138a03acda906a6 0x39b468987090cca 0x3740f48074829b 0x36c05680e901ca)) (q (w 0xb4c5c78bd710da 0x53446488cd119e 0x3a406680db01ba 0x18d431b86e280eb) (w 0x138c33383a1167e 0x1d42c185650ac6 0x33406d80e501ba 0x3fc671407581d2))))) (q (q (q (q (w 0x2b42b1807b0fd6 0x37606d8aed1cda 0x185c2298527008d 0x3740ae86550eaa) (w 0x22fc45b8b8f0f6a 0x347c0b78123022e 0x7a403a805306e2 0x2c9203ac0e9019a)) (q (w 0xa4a06ecd1f0a8e 0x2bb45eb86ef1a26 0x2194333866505a6 0x3742c68e9b10ce) (w 0x344c1478708822f 0x199c14741239cda 0x3946888116829b 0x2b407484cb019a))) (q (q (w 0x3a403a815b01b6 0x28c01181070306 0x36a03ac39701be 0x1b8208bc0cd1fb2) (w 0x1fac14b8053026a 0x2e3c03d843b0d5a 0x22fc1d083a3193e 0x18bc3778b3f117a)) (q (w 0x7a408b84c1098e 0x37c05180e50306 0xe5c06680ad01b6 0x6ac09a880880a7) (w 0x45e066862f06de 0x1c2c07f83a303e9 0x335445b8aed1cda 0x15c438540ff8de2)))) (q (q (q (w 0x17a0adce6d0e12 0xdc41a9815b026a 0x1304263811701fe 0x33431780ad01ca) (w 0xbb43be847a80bf 0x1c2c09483750a42 0x102420785b70e12 0x16c12a8aed1ba2)) (q (w 0x226444b8b8f193e 0xb2c1b783711136 0x17c68a86ab059a 0x3940c181e90c5e) (w 0x36c06f80a30556 0x15fc1cb80cd015a 0x1772029c05300ea 0x22445e403b8076))) (q (q (w 0x353449888c919e6 0x28141cd800706d2 0x199c332862f0132 0x15fc02986550eaa) (w 0x394011839700ea 0x36c06f80a30556 0x30dc0524007819a 0x2b402386a701d2)) (q (w 0x18bc0f888bd109e 0x28c50280cd01b6 0x14c0af8fa280a7 0x18bc0f888b7000e) (w 0x28c50280cd01b6 0x1e42d8817680a7 0x18bc0f888b700a6 0x3340518a0501b6)))))) (q (q (q (q (q (w 0x16e1d8879280a7 0x10ec06e81430a49 0x1c8c3f286a90ab6 0x196c14b840f0f6a) (w 0x397c45b86550cba 0x14c42eb8ab717c6 0x226402d80e90996 0x3840af8f9304aa)) (q (w 0x28c072818303d2 0x14c1d88047015a 0x33406d862f000e 0x1c8c2ad801080bf) (w 0x14c455b8655013a 0x33405680db01d2 0x18bc02f86a5008e 0x36c01180530762))) (q (q (w 0x7ea003c007019a 0x41c0c1811b07a6 0x3d7c05140118046 0x3a429780ad01be) (w 0x11c00380a50022 0x37c45d80a28023 0xa140708147015a 0x1e2029c0a50e56)) (q (w 0x4600380530022 0x34fa029c2470e15 0x48c2068405093e 0x13a42918c0b0e12) (w 0x219442787c115da 0x14bc2ca886910ce 0x2b4023805f8abe 0xe5c06d80df00eb)))) (q (q (q (w 0x46a008c0a50022 0x8c3a181830512 0x1c00880e9020e 0x436426d8004800f) (w 0x463a1811b07a6 0x60a04ec0230df1 0x6427640dd8052 0x212c502821d0432)) (q (w 0x3fe22d81470c22 0x3fc73f822b072d 0x229c582888d12aa 0x3840a386570b72) (w 0x37c05182ab0046 0x294023852d08ce 0x157c640411780f2 0xaac73f83970237))) (q (q (w 0x3a406d80df0146 0x41c01180070022 0x157c0b041238306 0x1c00880e9072e) (w 0xd240c181070046 0x36c03c81170246 0x41c01180070022 0xa404e80470306)) (q (w 0x1e204ec183000e 0x11c2af80dd1902 0x36c06f80a30556 0x8c003801101d2) (w 0x1cac1cb8183020e 0x3ebc456409d813a 0x5f409e825281bb 0x1c18580110aaa))))) (q (q (q (q (w 0x2740c181070046 0x8c04e80050e02 0x1c1548182813b 0x31a08bc09d0e0a) (w 0x60469681fb027a 0x3403c40c78a32 0x29406380e90052 0x33408b8397008e)) (q (w 0xc2c06d8007013a 0x37c07281070306 0x2761e88046800f 0x2540f381cf0109) (w 0x8c083808b0bea 0x22e0c18007054e 0xaac063c1351535 0x16e403580df0146))) (q (q (w 0x22c00380e100f2 0x2da42b980f8822f 0x274c65e80610d0a 0xa9c0c0824b0e96) (w 0x157c12640618bd2 0xaac27d8655008e 0x18407480e10146 0x41c0118007022e)) (q (w 0x28141cd830b0306 0x11a07cc0df072e 0x28c3a080cd0336 0x37c50280f901d2) (w 0x1c08b8061072e 0xc2c0c181070046 0x48e342860281f3 0x21a094c1790bd2)))) (q (q (q (w 0xcc1f58e7b03ae 0x17a415382d520f6 0x4f621685da810f 0x4f40438c7b0105) (w 0x45c07c81290bd2 0xc2c0c18107000e 0x20c32a809c8107 0x3a407c8217019a)) (q (w 0xc2c035811700c2 0x1c01181070306 0x88a041c3970116 0x1846dc90971b16) (w 0x2f6a030c2a70bd2 0x229a043ce6314de 0x171a04ec2ab0b62 0x2da07cc63b0356))) (q (q (w 0x232c62a8d1304f2 0x21c0a9809d117a 0x14f2043c55f0b62 0xaac0728087174e) (w 0x3a402385b1019a 0xe5c05680a301be 0x20c030807900de 0x41c01180070116)) (q (w 0x1422043c30b0306 0x19f45b48573085e 0x27628789d30cfe 0x3dd410a84630c35) (w 0xaac54a80a3140a 0x3a0c2d880a30732 0x27477584df09b2 0x1e4043824b13a6)))))))) (q (q (q (q (q (q (q (w 0x20c03780cd00c2 0x37c01181070616 0x22c0c18007054e 0x3012003c007005a) (w 0x17d402240238a6e 0x2e42030c2090416 0x28a041c53714e2 0x1fc06f81070eea)) (q (w 0x22e2408464810f 0xb8c19581d106bd 0x62a04ec37705ce 0x28a05bc1810a9e) (w 0xc8419680df182a 0x28a083c18103de 0x136486d83a7045a 0x41c37f8c610d92))) (q (q (w 0x38c07681810cd2 0x1cfc2dc80b7000a 0xcc28590a6800b 0x2de27083f11d62) (w 0x41e25b8ab10891 0xff413f8e371409 0x16ec307905b0cd6 0x2b1c4448b0512e2)) (q (w 0x674561887115da 0x994146828704c6 0x2dc2cf81070d42 0x4dc15286491a46) (w 0x3940238b9707a6 0x1c1430081470b72 0x3b4270873f0cd2 0x1e400280970086)))) (q (q (q (w 0xd8c00a8a04816f 0x1bfc381812f0146 0x25c076873f1d2a 0x5fc2858154802b) (w 0x2dc00a8b01060a 0x1403f8601028e 0x16e4063400580f2 0x281200ac601028e)) (q (w 0x1c0c05180b7855a 0x14ac50240c79d2a 0x2a7a08bc2ad020f 0x2f740e5829f18ea) (w 0x45c0518cb702c6 0x31c580839102fe 0x29200ac73f002a 0x2b400a852d0d6e))) (q (q (w 0x1e43008147000a 0x18040a386b6800b 0x5605680a50a5a 0x21c44b68c330145) (w 0x16e43008147160a 0x1cfc27082a301da 0x31e00a8b970c92 0x416c10f83fd03d9)) (q (w 0x22240e189710c1e 0xac46198871158e 0xcfc4b680a3055e 0x16e4300814701ca) (w 0xe4c05141178cd2 0x45c50282ad0253 0x138415180ed018e 0x192411c873f002a))))) (q (q (q (q (w 0x23c03c4015972e 0x3b2047cb970c92 0x9c4063c5e9030a 0x57c051808f01be) (w 0x1924300814712da 0x45e00a8079172e 0x59a097c64918bd 0x4bc32a86850282)) (q (w 0xaf406380071b66 0x37c502814701ca 0x2c143f688a7111a 0x2940b1860102be) (w 0x2e5c324873f0252 0x45c00a8079008e 0x45c00a808e822f 0x29435b80ac802b))) (q (q (w 0x37c1128a04811f 0x4a61a58524822f 0x4be113859b20d9 0x15b209bc4af0791) (w 0xabc1ae413d8682 0x1f8c7cb8ac48283 0x2120a1cb5715ee 0x4be1c18b97025e)) (q (w 0x2d320a9c42b17fd 0x178a093c153024e 0x1a3c63a41558856 0x148a093c153024e) (w 0x1fa0adc5670936 0xe0c37d415d9cd6 0x3c34099809e82cb 0x3a241c181651602)))) (q (q (q (w 0x37c155824e813f 0x3bbc308413380f2 0x32dc2a8812e82cb 0x2b84073412f8e86) (w 0x5a618f84d509b6 0x12ea0b7c1e518e9 0x39c57084270116 0x155c0b485a50a9e)) (q (w 0x5bc18f874309a6 0x440ee81de8117 0x39e2a685c48023 0xe343c4823b16fd) (w 0xe2f7800282d3 0x29f41148ffb0369 0x2aea0b7c37d19ce 0x2e8c32c83990482))) (q (q (w 0x5e6297827282ef 0x139c7dd80810469 0xeac45788151c6e 0x38da040c31f06fa) (w 0x12c484417d8756 0x12cc09b893c8097 0x78412b413783a2 0xc5c09b8ae102b2)) (q (w 0x4dc57080d282b3 0x8340ca859c81a7 0x60e13e8256826f 0x562055cae10155) (w 0x2f3a069c31701a6 0x40e45e341598e56 0x1a740c7829d1d96 0x12e402781591f7a)))))) (q (q (q (q (q (w 0x319439583b70e36 0x36c014807482b3 0x37c052839701d2 0x3a408d80468317) (w 0x36c1cb80790556 0x46e05180df0316 0x8c45028101115d 0x197c2af852f1b1a)) (q (w 0x14a0c5c5b101b6 0x40dc2c0889b1196 0x16c432f8c81114e 0x28c0c5804680a7) (w 0x76403c80a501d2 0x7e208dc3970236 0x112442d80370fa2 0x114c5d7847f0a46))) (q (q (w 0x5540dd81ff0c3e 0x339c04240378856 0x144c01b868d05aa 0x17c2978087015a) (w 0x3a406d80470abe 0x1c05180ed0352 0x454052837d01be 0xbca01bc3970236)) (q (w 0x1e40e285b11bf6 0x36c06f82ab006e 0x28c08d80ed072e 0x1fc4258d94806f) (w 0xdf4723804702f2 0x17e1cb80a3022a 0x12e042804b02a5 0x3a401b805f0149)))) (q (q (q (w 0x9ac06f40378236 0x3840af81470146 0x36c1cb80370eaa 0x2814156805280bf) (w 0x1bac03c807f0102 0x7a4051805f09a6 0x3a40529015015a 0xe5c01b875501c2)) (q (w 0x38e407f405381b6 0x854446841312aa 0x5944538b051536 0x51c07480a50a5e) (w 0x28c0ac80df0556 0x38432b80470b72 0x13c03c872b0686 0x1062029c0db00a6))) (q (q (w 0x1fec05682fb0192 0x29409982ab19f6 0x1c06f83992176 0x1943c9814701c2) (w 0x17e051804f0d4a 0xbdc24e807d0b09 0x102c11f866b12aa 0x229c54d81b1111a)) (q (w 0x1fc5e0804702ca 0x33ec056850b0022 0x21fc84782f3183a 0x37c155824f0ff6) (w 0x28c06d80e5000e 0x3840af8755028e 0x1e4029805f072e 0x142c0454011814a))))) (q (q (q (q (w 0x28141568cfb015a 0x294008831f0662 0x3840a387430146 0x2b2008c05300be) (w 0x37c155802918f2 0x440af81470146 0x1bac0ae80ac80fb 0x51c051807d09a6)) (q (w 0x1824052801102be 0x1d0c107401180a6 0x1d406d40538022 0x441c680d1072e) (w 0x37c052805301d2 0x1c2203ac02903b2 0x197c2af852f2032 0x21e03c807d808e))) (q (q (w 0xcac06d80a500ea 0x34402980e9072e 0x369203ac011071a 0x134c06f81631aca) (w 0x8440b48a0501c2 0x1d540528e55015a 0x14c07480db072e 0x51c0af838d01a2)) (q (w 0x21c008832b00ea 0x3a419580db014a 0xe34068839700a6 0x18f427d40118022) (w 0x142029c7410cf2 0x2a640dd85cb033a 0xe6c2f4878d0c3a 0xaac1c38051940a)))) (q (q (q (w 0x25c3a0800701be 0x38400a806b0146 0x13c1cb801100a6 0x1bac0228ba080eb) (w 0x57c03a4087863e 0x25c0438053026a 0x1d600882a70bd2 0x22e1be82d507e1)) (q (w 0x29403f8739008d 0x21c06f82ab01d2 0x25e00882a70bd2 0x25c09f821700a1) (w 0x1ac0af80df0556 0x13c0518397026a 0x21c003807500a6 0x13e00882a70bd2))) (q (q (w 0xffc00b80cb01dd 0x150c27790550356 0x2c443d384eb0a7e 0xaac3c786dd206e) (w 0xaac39c40178176 0x57c06f80e900fe 0x13a028c0a3014a 0xed41f9404f8052)) (q (w 0x14070405382f6 0x1602780110c12 0x1402fc05f072d 0x1d60378010800b) (w 0x2b4052806b02b9 0x13c0088cb50146 0x2c740db409780ea 0x32e15385f50e82))))))) (q (q (q (q (q (q (w 0x14439c8081016d 0x28c05280e900fe 0x25c0658cb5000a 0x13e023804f0022) (w 0x21e45888c37008d 0x29405681351292 0x1ce375807280a3 0x1ac070805101d1)) (q (w 0x1d0409f8073000a 0xc9c03a804f0022 0xe3406840058022 0xb540ab80328023) (w 0x2aea027c37d0116 0x1d540708b651f42 0x4540be8215006e 0x1407680db0146))) (q (q (w 0x1f40524051872e 0x3a406d80d300f2 0x140488317071a 0x3dfa039c39700a2) (w 0x1c2c1cc831d0306 0x1d540a3815f17e2 0xe34048819d00e6 0x146002839700a2)) (q (w 0x72403f8d950149 0x57c2e388791622 0x28c0d48349028e 0x3b402880470022) (w 0x30ca028c0e9000a 0x1ce1568079160e 0x14bc39c824500fd 0x3b41568073014a)))) (q (q (q (w 0x1ae037806b000a 0x2946ca852f01ed 0x22bc723810100fe 0x11c2af806b140a) (w 0xe5a035c05101d2 0x28c0af806b0276 0x171a035c05100de 0xe5411b40738b6e)) (q (w 0x1ac18b8e67035e 0x1af4027405180a2 0x2e7c2ed8d0116de 0x2b43a080850856) (w 0x3e9403c8919018e 0x294051800501da 0x51c074804701be 0x13e02880e102be))) (q (q (w 0x3b41558bcd01b5 0x37f400e406b81c2 0x2c440de836706ca 0x1e3c453861d08fa) (w 0xaac297855f185e 0x13c50280470736 0x1c070815f00d6 0x3a400280ed01ca)) (q (w 0x294051805101be 0x1bc01b404f872e 0x57c0c24037809e 0x37c00280ed028e) (w 0x1cac1a180a300a2 0x1d0404f4037806e 0x6f40c9404f860e 0x43408580010036))))) (q (q (q (q (w 0xc64291852508b6 0x19bc42d81e31c3e 0x45c453878d0ce2 0x14bc2af8163140a) (w 0x39401b8047009e 0x14076805101be 0x29a00dc0a501d2 0xa54209888b183e)) (q (w 0x302c7a685ff1192 0xdc1c6852f0abe 0x294074800501da 0x5da027c01b01b6) (w 0x1ae5f885c71f42 0x2cd41eb8d970189 0x208417082e71ff6 0x1ae1c6806b033a))) (q (q (w 0x370c6e581a10069 0x132446588c917e2 0x330c6d28f770986 0x1ac0b18a050736) (w 0x6c06d8755009e 0x37c0728037072e 0x3a400280ed00a2 0x6e0af80e1028e)) (q (w 0xdc00d802d0021 0x1f041cc8ef88037 0x404196852502de 0x294297809d16fe) (w 0x1bc06883970abe 0x5e44258a9d071a 0xe5c05280e90a5e 0x6c037838d01a2)))) (q (q (q (w 0x14ea01ac047006e 0x53436f86ad052a 0x434085854d0bbe 0x1f045c78e1f0a4a) (w 0x359c4a088c9119a 0x2814023852f0abe 0x36c0688397006a 0xdc1c6801b00de)) (q (w 0x3b402880df01ca 0x6e05280e9000a 0xfba01ac3210291 0xde16a803302f6) (w 0x1d94056809b00fd 0x3e8c43887ed158a 0x37a027c1a9055a 0x13c0834051830a))) (q (q (w 0x14076801b002a 0x71c028404f81c2 0x14600280ed0036 0x2b467d82c317e5) (w 0x13c189807f0136 0x6c0288397002a 0x294051800501da 0x18240af80e1028e)) (q (w 0x5f450240158036 0x21c40c28fa301be 0x85400280ed16ca 0x22240a387551576) (w 0x3b40708b6510e2 0x57c02f80db000a 0x182400a80a30036 0x6c4b680158036)))))) (q (q (q (q (q (w 0x1fc4448280809f 0x171c5f8818110e2 0x24418b819d0182 0x57c070814701ca) (w 0x3c1cb8755000a 0x440978a050e86 0x5402380a5009e 0x2cc27640058036)) (q (w 0x86c0b380010a72 0x212c446840b043a 0x2a6c0b285690ace 0x58c08b8b05114e) (w 0x4bc0528a05000a 0x3840af814701ca 0x441cb8755008e 0x6c3a18015001e))) (q (q (w 0x20c0234005809e 0x2ec00280cd001f 0x1fc052892d0146 0x111c29b82588023) (w 0x562f384e1008e 0xaac00a80bb001d 0x37c05180cd02be 0x1fc05281470022)) (q (w 0x4004076400f800a 0x383405680a3205e 0x562f4803a8023 0x4406f8aef01da) (w 0x3c33c8e0d015a 0x3e05180a500fe 0x465d685e70245 0x32ca00ac6790029)))) (q (q (q (w 0x6e0d4863b06de 0x6431c83e30091 0x136375804c809f 0x3f442db85b5009d) (w 0x6e00d81a9004a 0x4405680a3019a 0x14dc617404f800a 0x3b400a815f008e)) (q (w 0xaac00280cd009e 0x4d4026800701be 0x294051800f0022 0x7540878eea801f) (w 0xc7c02980610cfe 0x31d200ac74b054e 0x13847be85af0b32 0x107c21c404f8a16))) (q (q (w 0x212423084d1080e 0x3b2028c059067a 0x2a6434085c90352 0x14e3a788510c42) (w 0x22f416e85c30de9 0x16642a884f09d6 0xdc42a580bd1069 0x14e02984ee80bf)) (q (w 0x186738854b1765 0x1fc05d8053003a 0xac415780cd006a 0x28c00282ab01be) (w 0x354a029c0790b62 0x1ae31d836f0356 0x1405180cd00a6 0x152c02c84ec80a7))))) (q (q (q (q (w 0x6a401f405986e2 0x1fc05d876501e6 0x51461580df006a 0x3e041a9876f08aa) (w 0x21c43f688ed04ea 0x1e843fd887f1192 0x33407287e3160a 0x17c00284310b62)) (q (w 0x1ac00280cd0146 0x14c00280a3019a 0x202a01ac39700f2 0x39c42a580bd00b2) (w 0x3c01a80a4807f 0xb0c03080cc806b 0x35fc3134053800a 0x2c0c029801d0c76))) (q (q (w 0xabc2d880a5019a 0xafc16182c10562 0x7da029c079000a 0xc540e181bf0532) (w 0x1f9c401801d007a 0xb3c1a985c90ede 0x39405e80bb016a 0x33d466b40598b62)) (q (w 0xa9c31086550b8e 0x3b42fa8681005e 0x16c404d807f0626 0x164276852d0616) (w 0xbac21880a30d46 0x1f8c43f87cf000e 0x2c14425804910e2 0x1406680a50b62)))) (q (q (q (w 0x334582887101f2 0x14c00285b10146 0x1e40518397006a 0x14201ac02d001e) (w 0x1dac2a488bd0492 0x2f416482c71962 0x29406680e50afe 0x1415882af0b62)) (q (w 0xeac4e9801480a7 0x3b43108147033a 0x14c0128bf31606 0x37c1568a050d46) (w 0x21fc4ff882f0556 0x562d880a50286 0x9616082c31605 0x294012801504f5))) (q (q (w 0x68c02840158b62 0x18ec05a89ff158a 0x20bc43f854910e2 0x17c5828a9b1526) (w 0xe5c2d881431fe2 0x334072857f0d46 0xb486f800500f2 0xd40568135002a)) (q (w 0x1e42d880a50146 0x17a4043400f801e 0x5d40754015854e 0x2ee474b87bd108e) (w 0x104c2a08c050282 0x2bb443685cb0816 0x22dc4608c9f109e 0x51c0af8757117a))))))))) (q (q (q (q (q (q (q (w 0x150407286a31c1a 0xe5c21880cd01d2 0x301201ac1a9000a 0x3a42a0814702be) (w 0xaac7068005019a 0xd407684d301be 0x2d1201ac02d0146 0xabc158803f003a)) (q (w 0x11540b8803c807f 0x9dc6ec8b4301d6 0x23243b887e7108a 0xd4c3e7886710fe) (w 0xfc02f87e306ea 0x15047c481a91f16 0xeac472403d8b62 0xfe18f82ad140a))) (q (q (w 0x1504375807f206e 0xe5c01e80ed0b62 0x334074843100f2 0x14600286a301ca) (w 0xbac425811d008d 0x10411c8e7280a7 0x13a474b807f003a 0xabc15880530afa)) (q (w 0x3342a080a3055a 0x1418f82a70bea 0x28c01a805080a7 0x16c400b80e880a3) (w 0x3d41ac8a04802f 0x73c7f1819d1cf6 0xcdc0f3899101ba 0x5c03f8041012a)))) (q (q (q (w 0x17d4153805101be 0x1a8c1cb803d01da 0x3a42a080a301ca 0xd403c8431019a) (w 0x281200bc02d000a 0x5a01ace4700aa 0x1fa00bc0a5001e 0x1548008a051c8e)) (q (w 0x5401ec39701da 0x3b200ac0ad0146 0xaac05681350036 0x6e00280a5019a) (w 0x17a461780f10075 0x5406f82ab0036 0x4d406685410146 0x3c07480a5002e))) (q (q (w 0xfc7f8401b800a 0x3340748541007a 0x3d7c06f403b800a 0x28c00d80790076) (w 0x5c05680cd0a82 0x1400780e9014a 0x39145024017805a 0x3b4189807f00aa)) (q (w 0xe5c18580a309a6 0x5400b8007001e 0x5c00380a5001e 0x3b40299036802b) (w 0x1504051807f0626 0x16c41cb8007019a 0xd200dc00500f2 0x294051801b0dd6))))) (q (q (q (q (w 0xe5c00b800701d2 0x437a007c015001e 0x3c0568135004a 0x28c00a80790b62) (w 0x1c0d28017014a 0x16dc00c400f802e 0x18c443e85c706de 0x213c02484e90816)) (q (w 0x397486088bd193e 0x28c31780470a6e 0x323a00ac005019a 0x5e22a814d0fa6) (w 0x661b781ab10f9 0x6a41a78b8b0039 0x4e447c80ec8037 0x28c1b880bd095a))) (q (q (w 0x7600280cd0c5e 0x294007801501b5 0x18bc72e8046802b 0x1fa012c005019a) (w 0x45418981f301ae 0x1c18580a301da 0x374416784f0806b 0xd426980ad026a)) (q (w 0x327c066862f0a6e 0x1c01288bd109e 0x28c052800f01b6 0x814012c047000a) (w 0x1cc00d4015802a 0x6e3f88c9f0352 0x7400d84d301d9 0x22f400c8187015a)))) (q (q (q (w 0x29407485410dde 0x3c06d862f002a 0x7600280cd0146 0x6400d802901d9) (w 0x1bbc45e8187015a 0x17c31780e90a82 0x1406680df0556 0x3c06d80a3003a)) (q (w 0x9400cc015014a 0x358c02580208037 0xc2c003801b008e 0x3a40c380ad0032) (w 0x3c06d80a5002a 0x292003c005019a 0x140668047121a 0x327c4278b410c62))) (q (q (w 0x28c72f86ef117a 0x14dc03c85b10c5e 0x1406680a5008e 0x1e007800701b6) (w 0x3e27085e70d9d 0x31d200ac29f0065 0x32f200cc74b1f0a 0x17a431080bf0cf2)) (q (w 0x1b4426c80148037 0x563a5867f0d9e 0x33200ec63b04d1 0x1408f4021800a) (w 0xd60028652804b 0x1282005c0050015 0xe142c64005800a 0xd6201dc07702e2)))))) (q (q (q (q (q (w 0x19f41aa403d8756 0x15cc7d3403f811a 0x1060bd874b09c2 0x2e040c08f5b18e9) (w 0xefc18140498e96 0x30c384404b81b2 0x10ac0148ea680a3 0x1bba014c4e10a16)) (q (w 0x289a029c5370372 0x15667b86ef0a6e 0x16631a84c70ec1 0x80202fc2bd000d) (w 0x7422a40618a62 0x7c0c6806280d7 0x494486401f8342 0x182031c05f1826))) (q (q (w 0x21cc026406180be 0x143c07e404d800e 0x1be0038181065a 0x1a039c37b000d) (w 0x179c01440758422 0x1de1c580068053 0x76a008c0110051 0x1a014c0072096)) (q (w 0x3854042407d8126 0x3df40e68c7515c2 0x3f34558850b0e96 0x10c28580411e3e) (w 0x2d6a040c007009a 0x3e547c78f07051a 0x2ffa041c0070712 0x21e0558683085a)))) (q (q (q (w 0x1a045c32d000d 0xddc003408d8656 0x24e02f81ac8123 0x1a04ac05f06e5) (w 0xc5c003409785c2 0x2763ce80068137 0x1a04fc8db000d 0x2cbc00340a3825a)) (q (w 0x2d62ce8006814f 0x1a05bcf8f000d 0x2c6400340bb9e3e 0x2fe46c8006817b) (w 0x1a060c2db000d 0x80c00340c39dbe 0x31e7178006818b 0x1a02fc05f0d61))) (q (q (w 0x9bc00340cb8366 0x1e09b8006819b 0x3462b483a30e19 0x31a069c3ab1f39) (w 0xfa063c3ad045e 0xa9c01b817f0c82 0x744061403f813a 0x30201ec091007a)) (q (w 0x26c043407180e2 0x244046803e810f 0xcf201fc74b018e 0x8407287a30c0e) (w 0x30e7f880ac8183 0xe5c07080090479 0x5cc24c40dd8042 0x96c05c84f71182))))) (q (q (q (q (w 0x18e431d8d0f0e1a 0x1aa05cc02101ca 0xb4c43689290076 0x18e405c88c9119e) (w 0xee01080e50c76 0x1ed438681291609 0x33dc75088b71192 0x842af85310b62)) (q (w 0x1a40b98c4480d7 0x1a6072802109ee 0xb4c436814f15d1 0x1a438688c9119e) (w 0x1ac31d86390076 0x157c29886730cea 0xee0728021140a 0x39461b884f00c1))) (q (q (w 0x124422f40698042 0x18ec41d8029217a 0x102c057847b03ca 0x243427482bb0572) (w 0x1fc42788a70ee6 0x16c403a80610026 0x1a4056855f0a62 0x841cb80e9014a)) (q (w 0x1dc547401381ca 0x31433e80970332 0x26c05a80bf000e 0x229c1a28230800f) (w 0x1fc01d8061189a 0x3a42af85310b62 0x1c0728021140a 0x1a8c50281610026)))) (q (q (q (w 0x157c06e860100f2 0x11c0748531072e 0x18ec03140078042 0x212c45b8bd91cc6) (w 0xcfc04880a502f2 0x11c1cb80e9000e 0x1f2003c02101ca 0x31e2009c08d009a)) (q (w 0xbc22a80ad003a 0x19cc33a81090216 0x281408b85250caa 0x58c453885b0a6e) (w 0x7601080e50b62 0x20a014c0c30149 0xbc3408f7d091a 0x58c00e855b0052))) (q (q (w 0x14dc3a583970026 0x1c03c8021014a 0x20cc00f4013808e 0xaec4288639003b) (w 0xa465884e90d6e 0x134056813500fe 0x16c4351809b0102 0x3b405285370afe)) (q (w 0x7e01080e500f2 0x3240a4893500dd 0xc2c18882ff00fe 0x7143f1861d0ff6) (w 0x7c06f81630736 0x1c03c85b1072e 0x4c0768047140a 0x3df40cb80a68027))))))) (q (q (q (q (q (q (w 0x15bc046874b0d02 0xb540528537011e 0x38c066814702fe 0x1d2c03c803f016e) (w 0x3f3200fc0210122 0x109c0bf806d0916 0x13c01985ad000a 0x2443a580c70032)) (q (w 0x16285804109c2 0xca017c09b0101 0x9c21387dd0506 0x1844201840b0892) (w 0x2d5c44588b30d36 0x368c58a887f056a 0x51c004802f01be 0x142c021800501c2))) (q (q (w 0x16c427080410092 0x1e40768091067e 0x1601080e5014a 0x28c02586410029) (w 0x136401b40098136 0x31c3a5808b1ee2 0x214200ac0910032 0x13a431c82b7003a)) (q (w 0x1fc04780291962 0x1a8c00480df002a 0x1e4076857f0b62 0x4d405680a50a6e) (w 0x2601080e500ba 0x140048147011d 0x1c009801f072e 0x11c052853700f2)))) (q (q (q (w 0x3db41fa40058042 0x2c43fd829f05a6 0x1bc06480d505fe 0x843a5808b0302) (w 0x160168004800f 0x8429b88950d35 0x4e04380048013 0x6602a87ef186d)) (q (w 0x3a40348e0d0159 0xe5c0528047000a 0xc200ec147005a 0x3540dd8cef1972) (w 0x11c052806f000e 0xb41cb801301be 0x28143a5800f126a 0x6c33c86210132))) (q (q (w 0x840a38005003a 0x29ec13680c0800f 0x22f402f81fd1782 0x17043e787fb1192) (w 0x13a46178e0b109e 0x1c03f83110072 0x14dc04c8a0502c6 0x18e406f80a5008e)) (q (w 0x4d4009802d072e 0x3c056801b01da 0x19e4310801d0e96 0x3940108005028e) (w 0x116c6898000800f 0x1984338866f15da 0xf4445b82b7056a 0xe5c35c80230abe))))) (q (q (q (q (w 0x383401680e102be 0x2940238537000a 0x3a4003801301be 0x64056400f8042) (w 0x11c05280e9001e 0x1b5a007c021000e 0x1140bd80cb0d0a 0x234153824b013a)) (q (w 0x663a580050bd2 0xa7c1f780d50795 0x439c0c0806f002a 0x6449a874b0116) (w 0x25200ac0050022 0x6ec4138961101e 0x10740ad85e3084a 0xc4401c8e1b0242))) (q (q (w 0x173c1cb801500fe 0x1ed453f801301be 0x21543d488331096 0x17340d3848f01c2) (w 0x3b42e285b501e2 0x22f437a83630032 0x2a6400380ad109e 0x4409a84e910a2)) (q (w 0x11c29b8005001e 0x3c1028021014a 0x1e06d8005800a 0x3e72007c0050049) (w 0x2b2008c00f076e 0x141c27e8595089a 0x10c27a87230ab6 0x11c29880d701b2)))) (q (q (q (w 0x440338021000e 0x230472f886d0806 0x27c03c85d70b62 0x2c8c0748531076e) (w 0x14010800f008e 0x340524011800e 0x37c02386a501d2 0x3c0728021000e)) (q (w 0x1f2008c0790022 0x1052009c075011a 0x209472f84c30992 0x3a4298800d0ec2) (w 0x360728021000e 0x11c05281350011 0x4c004c01101c2 0x12f42018130802b))) (q (q (w 0x3a429887611cbe 0x195c2dc8945008e 0x1403c801101c2 0x2ec03280070042) (w 0x3c04f807301b2 0x3c2c5024019802a 0x6406f800d00b6 0x251400780470862)) (q (w 0x4407086570b72 0x1c00a80ed00f2 0x2600480050042 0x1c0528135177d) (w 0x18bc010400d8042 0x40942eb400f800e 0x2b2008c0070042 0x29426980159946)))))) (q (q (q (q (q (w 0x6600380210012 0x33241ab836b0441 0x2d1c0a680890fb6 0x29ec4a083f701a2) (w 0x58c1cd80111cda 0x2bb40e0801901be 0x14dc72e88bd116e 0x3c3008a05014a)) (q (w 0x3940108047072e 0x15c1034019800e 0x1f0c40380e70126 0x3400b84f10b6e) (w 0x4c05681351ba2 0x2bb43da8e6d01a2 0x22dc64f884f171e 0x14dc72e88bd117e))) (q (q (w 0x6406980df014a 0x3c0f48601008e 0x1c0728021072e 0x4c34580028027) (w 0x29429b80150012 0xe0108007008e 0x49c074855f0231 0x1c0728021014a)) (q (w 0x114c69040138012 0x22432a8e8f02aa 0x250453d80fb168e 0x37c0b1839b0022) (w 0x281400180ed0026 0x22dc3da8aed117a 0x29431780471cba 0x3940108009072e)))) (q (q (q (w 0x1c1c1ab4011800e 0xcf43f08059033e 0x1ec00080a10166 0x301c6e884f10876) (w 0x213c0e085670ad2 0x16dc08c80fb193e 0x22f445b86db0b6a 0x11c29b8e5d001a)) (q (w 0x29400880ad026a 0xc0768601140a 0x8400383970c5e 0x464052400181ca) (w 0x8407283970abe 0x49c0044011800e 0x1d4c03b81128027 0x2d3404290bf00e2))) (q (q (w 0x24400981190ab6 0x440748001072e 0x8400480a5008e 0x292000c00701ca) (w 0x405680471542 0x22000c021000e 0xf5c04b40118296 0x1b45478cf104be)) (q (w 0x42f401a84830ab6 0x8cc0ff84530c32 0xa14345842b02aa 0x11c07480030022) (w 0x1400480010c5e 0x435380070042 0x5b407440138012 0x1a9c0038021015a))))) (q (q (q (q (w 0x4e00480010026 0xd3417c8ce71ea5 0xc04880c70762 0x4400480130002) (w 0xe07080018002 0xdb442484cd1a29 0x86422b816b086e 0x25d42b4855f0436)) (q (w 0x223c2c78de10c22 0x22f445f88b7193e 0x124405285371cba 0xe5c3aa809b0156) (w 0x1c502804702be 0x24002800f0042 0x46000800301ca 0x4400488f90079))) (q (q (w 0x25d408880228023 0x397445f888f02be 0x2cfc1d08569087a 0x1442b380df0a6e) (w 0x11c0088755014a 0x8400180e5072e 0x140008007001e 0x58a008c705000b)) (q (w 0x14a009c00902a6 0xec408087230ab6 0x11c0078021017a 0x2b432a8013000a) (w 0x327c0af80231bc2 0x29429b8757117a 0xc000800f000e 0x4aa009c0470042)))) (q (q (q (w 0x39400380470ac2 0x41200ac0030042 0x21140a8802b02c6 0x5407484cd027a) (w 0x28142c78497043a 0x11c446188b70862 0x57c72f840b0ec2 0x90c4478abb04ce)) (q (w 0x4c45f8b8f1e66 0x1d5c45e8c9f1cca 0x2407280a50a6e 0x3c0018011000a) (w 0x40108047000e 0x40c05980a88013 0x1ec1d484ab019e 0x37c3f087dd004e))) (q (q (w 0x116419f800b043e 0x99c12180090312 0x39947998abb12ea 0x102c64f8b8f111e) (w 0x397c45e88bf08e2 0x29429b87570ec2 0x394023801302be 0x1c0018001000a)) (q (w 0x57c006800f0042 0x470002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h105 h107 h114 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2475458 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,(R Z4079 u106 106),Z979,Z979⟩,(R Z1661 u41 41),Z2700⟩,⟨⟨(R u71 Z303 71),Z3787,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1146 71),(R u70 Z1940 70),Z2837⟩,⟨⟨Z580,(R Z3922 u109 109),Z580,Z580⟩,(R (R Z1370 u89 89) u123 123),(R u107 (R u105 Z2207 105) 107),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u96 Z784 96),Z4000,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1513,Z2437,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3633,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1027 u5 5),Z4111,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1752,Z2753⟩,⟨⟨(R u1 Z373 1),Z3831,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1200 96),(R u7 Z1976 7),Z2858⟩,⟨⟨(R u6 Z647 6),Z3942,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1407 96),Z2280,(R Z3262 u123 123)⟩,⟨⟨(R u50 Z849 50),Z4018,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1552,Z2476,Z3433⟩⟩,⟨⟨⟨Z187,Z3670,Z187,Z187⟩,⟨(R u6 Z1067 6),(R Z4139 u109 109),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1828,Z2783⟩,⟨⟨Z443,Z3878,Z443,Z443⟩,Z1271,Z2017,Z2895⟩,⟨⟨Z686,(R Z3962 u109 109),Z686,Z686⟩,Z1430,Z2341,(R u96 Z3305 96)⟩,⟨⟨Z903,(R Z4039 u109 109),Z903,Z903⟩,Z1573,(R u50 Z2548 50),Z3483⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3754,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1103 70),(R Z4162 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1881,Z2812⟩,⟨⟨Z529,Z3902,Z529,Z529⟩,(R (R Z1317 u89 89) u122 122),Z2054,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z3980,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1480 u89 89) u125 125),Z2386,Z3331⟩,⟨⟨Z942,Z4059,Z942,Z942⟩,(R u96 Z1627 96),(R Z2645 u123 123),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z998,Z4085,Z998,Z998⟩,Z1698,Z2707⟩,⟨⟨(R u71 Z311 71),Z3801,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R u70 Z1947 70),Z2841⟩,⟨⟨Z590,Z3928,Z590,Z590⟩,(R (R Z1374 u89 89) u123 123),(R (R u107 Z2221 107) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4006,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1518 96),(R (R Z2456 u44 44) u64 64),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1039,(R Z4117 u106 106),Z1039,Z1039⟩,Z1778,(R u50 Z2759 50)⟩,⟨⟨(R Z391 u41 41),Z3839,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1212,(R u71 Z1991 71),Z2869⟩,⟨⟨(R u6 Z653 6),Z3946,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1411,(R (R Z2301 u41 41) u61 61),Z3293⟩,⟨⟨(R u50 Z860 50),Z4024,(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1558 u32 32),Z2484,Z3439⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3696,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1074 6),(R Z4144 u60 60),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1847,Z2794⟩,⟨⟨Z474,Z3882,Z474,Z474⟩,Z1277,Z2025,Z2901⟩,⟨⟨(R u7 Z697 7),Z3968,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1439,Z2346,(R u96 Z3309 96)⟩,⟨⟨Z916,Z4044,Z916,Z916⟩,Z1579,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3760,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1116 7),(R Z4166 u60 60),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1909 6),Z2817⟩,⟨⟨Z538,Z3906,Z538,Z538⟩,(R Z1321 u122 122),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3103 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3984,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,Z2398,Z3339⟩,⟨⟨Z951,Z4063,Z951,Z951⟩,(R u96 Z1633 96),Z2680,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,Z4089,Z1002,Z1002⟩,(R u50 Z1707 50),(R Z2722 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3808,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1163,Z1958,Z2846⟩,⟨⟨(R Z602 u5 5),Z3932,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1383,(R u107 Z2257 107),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z811 1),(R Z4010 u60 60),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1523 96),(R (R Z2461 u44 44) u64 64),Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3654,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1048,(R Z4121 u106 106),Z1048,Z1048⟩,Z1799,(R u50 Z2765 50)⟩,⟨⟨Z427,Z3861,Z427,Z427⟩,(R u57 Z1226 57),(R u71 Z1999 71),(R Z2883 u64 64)⟩,⟨⟨(R u70 Z667 70),Z3950,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2332,(R u96 Z3297 96)⟩,⟨⟨Z876,(R Z4029 u60 60),Z876,Z876⟩,(R u96 Z1564 96),(R u57 (R u50 Z2490 50) 57),Z3446⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3712,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1089 70),Z4154,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1851,(R Z2804 u114 114)⟩,⟨⟨(R Z500 u43 43),Z3886,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1286,Z2035,Z2907⟩,⟨⟨(R u7 Z704 7),Z3972,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u61 61),Z2371,Z3319⟩,⟨⟨Z926,Z4048,Z926,Z926⟩,(R u96 Z1617 96),(R (R Z2615 u52 52) u59 59),Z3510⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3775,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1124 7),(R u6 Z1918 6),Z2821⟩,⟨⟨(R Z552 u44 44),Z3910,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1333,(R (R Z2142 u41 41) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z746,Z3988,Z746,Z746⟩,Z1500,(R u107 Z2414 107),Z3353⟩,⟨⟨Z965,Z4069,Z965,Z965⟩,(R u96 Z1637 96),Z2690,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3613,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1013,Z4107,Z1013,Z1013⟩,(R (R (R Z1744 u97 97) u106 106) u114 114),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3827,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1187 u32 32),(R u7 Z1968 7),Z2853⟩,⟨⟨(R u6 Z638 6),Z3936,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1403,Z2267,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4014,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2470,Z3424⟩⟩,⟨⟨⟨Z161,Z3663,Z161,Z161⟩,⟨Z1057,(R Z4135 u109 109),Z1057,Z1057⟩,(R (R Z1820 u44 44) u52 52),(R u50 Z2770 50)⟩,⟨⟨Z434,Z3874,Z434,Z434⟩,(R u57 Z1234 57),(R u71 Z2004 71),Z2887⟩,⟨⟨(R u70 Z674 70),Z3956,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1419 96),Z2336,Z3301⟩,⟨⟨(R Z897 u114 114),Z4033,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u96 Z1569 96),(R u57 Z2499 57),Z3469⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3735,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1097 70),Z4158,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1866,Z2808⟩,⟨⟨(R u107 Z519 107),Z3898,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1293 u58 58),Z2045,Z2911⟩,⟨⟨(R u71 Z717 71),Z3976,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2380 u106 106) u109 109),Z3324⟩,⟨⟨Z933,(R Z4054 u109 109),Z933,Z933⟩,(R u96 Z1623 96),Z2626,Z3517⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3782,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1130 7),(R u6 Z1924 6),Z2833⟩,⟨⟨Z576,Z3916,Z576,Z576⟩,(R Z1344 u59 59),(R u107 (R u105 Z2200 105) 107),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u96 Z771 96),(R Z3994 u106 106),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1509 96),(R u107 Z2425 107),Z3376⟩,⟨⟨(R Z975 u52 52),(R Z4074 u60 60),(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1647 1),(R Z2695 u114 114),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3582,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z984,(R Z4081 u109 109),Z984,Z984⟩,Z1693,Z2701⟩,⟨⟨(R u71 Z308 71),Z3789,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1148 71),(R u70 Z1941 70),Z2838⟩,⟨⟨Z584,Z3923,Z584,Z584⟩,(R (R Z1371 u89 89) u123 123),(R u107 (R u105 Z2209 105) 107),(R Z3210 u122 122)⟩,⟨⟨Z787,Z4003,Z787,Z787⟩,Z1514,Z2439,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3639,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1031,Z4112,Z1031,Z1031⟩,(R Z1768 u43 43),(R u50 Z2754 50)⟩,⟨⟨(R u1 Z376 1),Z3833,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1202,(R u7 Z1977 7),Z2859⟩,⟨⟨(R u6 Z648 6),Z3943,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1408 96),(R (R Z2297 u41 41) u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u50 Z854 50),Z4020,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1553,Z2479,Z3434⟩⟩,⟨⟨⟨Z188,Z3689,Z188,Z188⟩,⟨(R u6 Z1069 6),Z4141,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1831,Z2787⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,Z1272,Z2019,Z2897⟩,⟨⟨(R u7 Z688 7),Z3963,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1431,Z2342,(R u96 Z3306 96)⟩,⟨⟨Z905,Z4040,Z905,Z905⟩,Z1575,(R u50 Z2560 50),Z3489⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3756,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1105,Z4163,Z1105,Z1105⟩,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2813⟩,⟨⟨Z532,Z3903,Z532,Z532⟩,(R (R Z1318 u89 89) u122 122),Z2059,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3981,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,Z2390,Z3333⟩,⟨⟨Z945,(R Z4060 u60 60),Z945,Z945⟩,(R u96 Z1629 96),(R (R Z2646 u113 113) u123 123),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z999,Z4086,Z999,Z999⟩,(R u50 Z1701 50),Z2712⟩,⟨⟨(R u71 Z312 71),Z3803,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R u70 Z1949 70),Z2843⟩,⟨⟨Z596,Z3929,Z596,Z596⟩,Z1375,(R u107 Z2254 107),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4007,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1519 96),(R (R Z2458 u44 44) u64 64),Z3401⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3651,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,(R Z4118 u106 106),Z1041,Z1041⟩,(R u107 Z1780 107),(R u50 Z2760 50)⟩,⟨⟨Z421,Z3840,Z421,Z421⟩,(R u57 Z1220 57),(R u71 Z1993 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z656,Z3947,Z656,Z656⟩,(R u96 Z1412 96),(R (R Z2302 u41 41) u61 61),(R u96 Z3294 96)⟩,⟨⟨(R u50 Z863 50),Z4026,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u96 Z1561 96),Z2485,Z3441⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3707,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1077 6),Z4145,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1848,(R Z2800 u114 114)⟩,⟨⟨Z477,Z3883,Z477,Z477⟩,Z1280,Z2028,Z2902⟩,⟨⟨(R u7 Z700 7),Z3969,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,Z2348,(R u96 Z3310 96)⟩,⟨⟨Z919,(R Z4045 u60 60),Z919,Z919⟩,Z1586,(R (R u50 Z2566 50) u58 58),Z3503⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3761,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1118 7),Z4167,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1912 6),Z2818⟩,⟨⟨Z544,Z3907,Z544,Z544⟩,Z1322,(R (R Z2139 u41 41) u44 44),(R Z3104 u122 122)⟩,⟨⟨Z735,Z3985,Z735,Z735⟩,Z1490,(R Z2404 u43 43),Z3341⟩,⟨⟨Z952,Z4065,Z952,Z952⟩,(R u96 Z1634 96),Z2681,Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3603,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z1003,(R Z4102 u106 106),Z1003,Z1003⟩,(R u50 Z1710 50),Z2729⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3823,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1170,(R u7 Z1962 7),Z2847⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R Z3933 u60 60),(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1389,(R u107 Z2258 107),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z814,Z4011,Z814,Z814⟩,Z1525,Z2462,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3656,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1051 u69 69),(R Z4122 u106 106),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1800,(R u50 Z2766 50)⟩,⟨⟨Z428,Z3866,Z428,Z428⟩,(R u57 Z1229 57),(R u71 Z2000 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z668 70),Z3951,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,Z2333,Z3298⟩,⟨⟨Z882,Z4030,Z882,Z882⟩,(R u96 Z1565 96),(R u57 (R u50 Z2493 50) 57),Z3454⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3713,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1091 70),(R Z4155 u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1852,(R Z2805 u114 114)⟩,⟨⟨Z506,Z3895,Z506,Z506⟩,Z1290,Z2038,Z2908⟩,⟨⟨(R u7 Z706 7),(R Z3973 u60 60),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u61 61),(R (R Z2376 u106 106) u109 109),Z3320⟩,⟨⟨Z928,Z4049,Z928,Z928⟩,(R u96 Z1618 96),(R (R Z2616 u52 52) u59 59),Z3512⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3776,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1126 7),(R u6 Z1920 6),Z2823⟩,⟨⟨(R Z553 u44 44),Z3911,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1334,(R (R Z2143 u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z752,Z3991,Z752,Z752⟩,(R Z1502 u32 32),(R u107 Z2415 107),Z3372⟩,⟨⟨Z972,Z4071,Z972,Z972⟩,(R u96 Z1638 96),Z2691,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3620,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1019,Z4108,Z1019,Z1019⟩,(R (R Z1745 u106 106) u114 114),(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3828,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1189 u32 32),(R u7 Z1971 7),Z2854⟩,⟨⟨(R u6 Z641 6),Z3937,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1404,Z2268,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4015,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1547,Z2471,Z3425⟩⟩,⟨⟨⟨Z162,Z3665,Z162,Z162⟩,⟨(R u6 Z1060 6),(R Z4136 u109 109),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1823 u44 44) u52 52),(R u50 Z2771 50)⟩,⟨⟨Z437,Z3875,Z437,Z437⟩,(R u57 Z1235 57),Z2005,Z2888⟩,⟨⟨(R u70 Z676 70),(R Z3957 u106 106),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1420 96),Z2337,Z3302⟩,⟨⟨Z898,Z4034,Z898,Z898⟩,(R u96 Z1570 96),(R u57 Z2503 57),Z3470⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3737,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1099 70),(R Z4159 u60 60),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1869,Z2809⟩,⟨⟨(R Z521 u73 73),Z3899,(R Z521 u73 73),(R Z521 u73 73)⟩,(R Z1294 u58 58),Z2048,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z720 71),Z3977,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1477 u89 89) u125 125),Z2382,Z3325⟩,⟨⟨Z935,Z4055,Z935,Z935⟩,(R u96 Z1624 96),(R (R Z2641 u113 113) u123 123),Z3519⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3783,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),(R u6 Z1925 6),Z2834⟩,⟨⟨Z577,(R Z3917 u106 106),Z577,Z577⟩,(R Z1345 u59 59),(R u107 Z2201 107),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u96 Z775 96),(R Z3997 u109 109),(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1510 96),(R u107 Z2427 107),Z3378⟩,⟨⟨(R Z976 u52 52),Z4075,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1650 1),(R Z2696 u114 114),Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z986,Z4082,Z986,Z986⟩,Z1695,Z2704⟩,⟨⟨(R u71 Z309 71),Z3791,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1150 71),(R u70 Z1944 70),Z2839⟩,⟨⟨Z586,Z3924,Z586,Z586⟩,(R (R Z1372 u89 89) u123 123),(R u107 (R u105 Z2211 105) 107),Z3211⟩,⟨⟨Z792,Z4004,Z792,Z792⟩,Z1516,Z2444,Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3642,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1034,(R (R Z4114 u106 106) u109 109),Z1034,Z1034⟩,(R Z1772 u43 43),Z2755⟩,⟨⟨(R u1 Z382 1),Z3835,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u96 Z1204 96),(R u7 Z1978 7),Z2862⟩,⟨⟨(R u6 Z650 6),Z3944,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1409,(R (R Z2299 u41 41) u61 61),Z3291⟩,⟨⟨Z856,(R Z4021 u106 106),Z856,Z856⟩,(R Z1555 u32 32),Z2482,Z3436⟩⟩,⟨⟨⟨Z189,Z3690,Z189,Z189⟩,⟨(R u6 Z1071 6),Z4142,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1837,Z2788⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3880,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,Z1274,Z2022,Z2898⟩,⟨⟨(R u7 Z694 7),Z3964,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1434,Z2343,Z3307⟩,⟨⟨Z907,Z4042,Z907,Z907⟩,Z1576,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3491⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3758,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1110,Z4164,Z1110,Z1110⟩,(R (R (R Z1903 u69 69) u97 97) u109 109),Z2814⟩,⟨⟨Z533,Z3904,Z533,Z533⟩,(R (R Z1319 u89 89) u122 122),Z2060,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3982,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,Z2392,Z3335⟩,⟨⟨Z947,Z4061,Z947,Z947⟩,(R u96 Z1630 96),Z2678,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3598,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1000,(R Z4087 u60 60),Z1000,Z1000⟩,Z1704,Z2713⟩,⟨⟨(R u71 Z313 71),Z3805,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u70 Z1951 70),Z2844⟩,⟨⟨Z599,Z3930,Z599,Z599⟩,Z1377,(R u107 Z2255 107),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4008,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1520 96),(R Z2459 u64 64),Z3405⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3652,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1043,(R Z4119 u106 106),Z1043,Z1043⟩,(R u107 Z1789 107),Z2761⟩,⟨⟨Z424,Z3841,Z424,Z424⟩,(R u57 Z1223 57),(R u71 Z1994 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3948,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1413 96),Z2329,Z3295⟩,⟨⟨Z866,Z4027,Z866,Z866⟩,(R u96 Z1562 96),Z2486,Z3443⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3708,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1079,Z4146,Z1079,Z1079⟩,Z1849,(R Z2801 u114 114)⟩,⟨⟨Z480,Z3884,Z480,Z480⟩,Z1281,Z2033,Z2904⟩,⟨⟨(R u7 Z701 7),Z3970,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1442,Z2351,Z3317⟩,⟨⟨Z924,Z4046,Z924,Z924⟩,(R u96 Z1615 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3508⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3762,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1120 7),(R u6 Z1914 6),Z2819⟩,⟨⟨(R Z550 u44 44),Z3908,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1328,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3158⟩,⟨⟨Z739,Z3986,Z739,Z739⟩,Z1491,(R Z2407 u43 43),Z3351⟩,⟨⟨Z962,(R Z4066 u106 106),Z962,Z962⟩,(R u96 Z1635 96),Z2682,Z3563⟩⟩⟩,⟨⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨Z1004,(R Z4104 u109 109),Z1004,Z1004⟩,Z1715,Z2730⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3824,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1176,(R u7 Z1965 7),Z2849⟩,⟨⟨Z633,(R Z3934 u60 60),Z633,Z633⟩,(R (R Z1400 u32 32) u60 60),(R u107 Z2259 107),Z3246⟩,⟨⟨(R u65 Z821 65),Z4012,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2464,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3658,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1053 u69 69),(R Z4132 u109 109),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1803,Z2767⟩,⟨⟨Z431,Z3868,Z431,Z431⟩,(R u57 Z1231 57),(R u71 Z2002 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z670 70),Z3952,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,Z2334,(R u96 Z3299 96)⟩,⟨⟨(R Z894 u114 114),Z4031,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1566 96),(R u57 (R u50 Z2496 50) 57),Z3456⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3715,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1093 70),Z4156,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1858,Z2806⟩,⟨⟨(R u107 Z507 107),Z3896,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1291 u58 58),Z2042,Z2909⟩,⟨⟨Z709,(R Z3974 u60 60),Z709,Z709⟩,(R Z1453 u61 61),(R (R Z2377 u106 106) u109 109),Z3321⟩,⟨⟨Z929,Z4051,Z929,Z929⟩,(R u96 Z1619 96),(R (R Z2618 u52 52) u59 59),Z3514⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3778,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1127 7),(R u6 Z1921 6),Z2824⟩,⟨⟨Z560,Z3912,Z560,Z560⟩,Z1336,(R u107 (R u105 Z2197 105) 107),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z760 u32 32),Z3992,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1505 u32 32),Z2416,Z3373⟩,⟨⟨(R Z973 u52 52),Z4072,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1639 96),Z2692,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3629,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1022,Z4109,Z1022,Z1022⟩,Z1746,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3829,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1194 96),(R u7 Z1973 7),Z2855⟩,⟨⟨(R u6 Z642 6),Z3938,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1405,Z2269,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z845,Z4016,Z845,Z845⟩,Z1549,Z2473,Z3427⟩⟩,⟨⟨⟨Z163,Z3666,Z163,Z163⟩,⟨(R u6 Z1063 6),(R (R Z4137 u60 60) u109 109),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1824 u44 44) u52 52),Z2781⟩,⟨⟨Z440,Z3876,Z440,Z440⟩,Z1269,Z2011,Z2889⟩,⟨⟨(R u70 Z677 70),(R Z3958 u106 106),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,Z2339,(R u96 Z3303 96)⟩,⟨⟨Z900,Z4036,Z900,Z900⟩,Z1571,(R u57 Z2505 57),Z3471⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3739,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1100 70),Z4160,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1874 u5 5),Z2810⟩,⟨⟨Z527,Z3900,Z527,Z527⟩,(R Z1295 u58 58),Z2049,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z721 71),Z3978,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),Z2384,Z3327⟩,⟨⟨Z937,Z4057,Z937,Z937⟩,(R u96 Z1625 96),(R (R Z2642 u113 113) u123 123),Z3521⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3784,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),(R u70 Z1935 70),Z2835⟩,⟨⟨Z578,(R Z3918 u106 106),Z578,Z578⟩,(R Z1346 u59 59),(R u107 Z2203 107),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u96 Z777 96),(R Z3998 u109 109),(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1511 96),(R Z2432 u109 109),Z3380⟩,⟨⟨(R Z977 u52 52),Z4076,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1653 1),(R Z2697 u114 114),Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z990,Z4084,Z990,Z990⟩,(R u50 Z1696 50),Z2706⟩,⟨⟨(R u71 Z310 71),Z3792,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),(R u70 Z1946 70),Z2840⟩,⟨⟨Z587,Z3927,Z587,Z587⟩,(R Z1373 u123 123),(R u107 Z2214 107),Z3231⟩,⟨⟨(R u1 Z795 1),Z4005,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,Z2450,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1035,(R Z4115 u106 106),Z1035,Z1035⟩,(R u107 Z1777 107),(R u50 Z2758 50)⟩,⟨⟨(R u1 Z385 1),Z3837,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u96 Z1207 96),(R u71 Z1988 71),Z2863⟩,⟨⟨(R u6 Z651 6),Z3945,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1410,(R Z2300 u61 61),Z3292⟩,⟨⟨(R u50 Z858 50),(R Z4023 u109 109),(R u50 Z858 50),(R u50 Z858 50)⟩,(R Z1556 u32 32),Z2483,Z3437⟩⟩,⟨⟨⟨Z190,Z3691,Z190,Z190⟩,⟨(R u6 Z1073 6),Z4143,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1846,Z2793⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3881,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,Z1275,Z2023,Z2899⟩,⟨⟨(R u7 Z695 7),Z3967,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1436,Z2345,(R u96 Z3308 96)⟩,⟨⟨Z913,Z4043,Z913,Z913⟩,Z1578,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3500⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3759,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1113 7),(R Z4165 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1905,Z2815⟩,⟨⟨Z535,Z3905,Z535,Z535⟩,(R (R Z1320 u89 89) u122 122),Z2061,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z730 71),Z3983,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,Z2396,Z3337⟩,⟨⟨Z950,Z4062,Z950,Z950⟩,(R u96 Z1632 96),Z2679,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3599,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,Z4088,Z1001,Z1001⟩,(R u50 Z1705 50),(R Z2721 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3806,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1158,Z1952,Z2845⟩,⟨⟨(R Z601 u5 5),Z3931,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1378,(R u107 Z2256 107),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),(R Z4009 u60 60),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1522 96),(R (R Z2460 u44 44) u64 64),Z3407⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3653,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1045,(R (R Z4120 u60 60) u106 106),Z1045,Z1045⟩,(R Z1795 u97 97),(R u50 Z2764 50)⟩,⟨⟨Z425,Z3854,Z425,Z425⟩,(R u57 Z1225 57),(R u71 Z1997 71),(R Z2882 u52 52)⟩,⟨⟨(R u70 Z664 70),Z3949,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1414 96),Z2330,Z3296⟩,⟨⟨Z873,Z4028,Z873,Z873⟩,(R u96 Z1563 96),Z2487,Z3445⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3710,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1086 70),Z4153,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1850,(R Z2802 u114 114)⟩,⟨⟨Z486,Z3885,Z486,Z486⟩,Z1283,Z2034,Z2906⟩,⟨⟨(R u7 Z703 7),Z3971,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1445,Z2369,Z3318⟩,⟨⟨Z925,Z4047,Z925,Z925⟩,(R u96 Z1616 96),Z2594,Z3509⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3763,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1122 7),(R u6 Z1915 6),Z2820⟩,⟨⟨(R Z551 u44 44),Z3909,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1330,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z743,Z3987,Z743,Z743⟩,Z1499,(R u107 Z2413 107),Z3352⟩,⟨⟨Z963,(R Z4068 u109 109),Z963,Z963⟩,(R u96 Z1636 96),Z2683,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3612,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1009,Z4105,Z1009,Z1009⟩,(R (R (R Z1743 u97 97) u106 106) u114 114),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3826,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1184 u32 32),(R u7 Z1967 7),Z2850⟩,⟨⟨(R u6 Z635 6),Z3935,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1402 96),Z2266,Z3247⟩,⟨⟨(R u65 Z824 65),Z4013,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1532,Z2465,Z3422⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,⟨(R Z1054 u69 69),(R Z4134 u109 109),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1812,Z2768⟩,⟨⟨Z433,Z3873,Z433,Z433⟩,(R u57 Z1232 57),(R u71 Z2003 71),Z2886⟩,⟨⟨(R u70 Z673 70),Z3955,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1418 96),Z2335,(R u96 Z3300 96)⟩,⟨⟨(R Z896 u114 114),Z4032,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1567 96),(R u57 (R u50 Z2497 50) 57),Z3465⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3733,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1095 70),Z4157,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1860,Z2807⟩,⟨⟨(R u107 Z510 107),Z3897,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1292 u58 58),Z2043,Z2910⟩,⟨⟨(R u71 Z714 71),Z3975,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u61 61),(R (R Z2378 u106 106) u109 109),Z3322⟩,⟨⟨Z931,(R Z4052 u106 106),Z931,Z931⟩,(R u96 Z1620 96),(R (R Z2619 u52 52) u59 59),Z3515⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3780,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1129 7),(R u6 Z1923 6),Z2829⟩,⟨⟨Z574,Z3915,Z574,Z574⟩,Z1339,(R u107 (R u105 Z2198 105) 107),Z3204⟩,⟨⟨(R Z763 u32 32),(R Z3993 u106 106),(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1508 96),Z2418,Z3375⟩,⟨⟨(R Z974 u52 52),Z4073,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1644 1),Z2693,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3632,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1025 u5 5),(R Z4110 u60 60),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1749,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3830,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1198 96),(R u7 Z1974 7),Z2856⟩,⟨⟨(R u6 Z644 6),Z3939,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1406 96),Z2278,(R Z3261 u125 125)⟩,⟨⟨Z847,Z4017,Z847,Z847⟩,Z1550,Z2474,Z3432⟩⟩,⟨⟨⟨Z164,Z3668,Z164,Z164⟩,⟨(R u6 Z1065 6),(R Z4138 u109 109),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1825 u44 44) u52 52),Z2782⟩,⟨⟨Z442,Z3877,Z442,Z442⟩,Z1270,Z2016,Z2892⟩,⟨⟨(R u70 Z679 70),(R Z3961 u109 109),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,Z2340,Z3304⟩,⟨⟨Z902,(R Z4037 u106 106),Z902,Z902⟩,Z1572,(R u50 Z2547 50),Z3472⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3746,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1102 70),Z4161,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1875 u5 5),Z2811⟩,⟨⟨Z528,Z3901,Z528,Z528⟩,Z1312,Z2051,Z3095⟩,⟨⟨(R u71 Z723 71),Z3979,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1479 u89 89) u125 125),Z2385,Z3328⟩,⟨⟨Z939,Z4058,Z939,Z939⟩,(R u96 Z1626 96),(R (R Z2644 u113 113) u123 123),Z3522⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3786,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),(R u70 Z1938 70),Z2836⟩,⟨⟨Z579,(R Z3921 u109 109),Z579,Z579⟩,(R Z1348 u59 59),(R u107 Z2205 107),(R Z3208 u125 125)⟩,⟨⟨(R u96 Z781 96),Z3999,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1512,Z2435,Z3382⟩,⟨⟨Z978,Z4078,Z978,Z978⟩,(R u1 Z1659 1),(R Z2699 u114 114),Z3577⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
